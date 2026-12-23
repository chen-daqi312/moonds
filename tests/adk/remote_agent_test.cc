// RemoteAgent (agent/remoteagent/v2/a2a_agent.go): card source, origins.
#include "moonds/adk/remoteagent/a2a_agent.h"

#include "check.h"

using namespace moonds;
using namespace moonds::adk;
using namespace moonds::adk::remoteagent;

int main() {
  // classifyCardSource.
  CHECK(ClassifyCardSource("./card.json").value() == CardSourceKind::LocalFile);
  CHECK(ClassifyCardSource("http://h/card").value() == CardSourceKind::Remote);
  CHECK(ClassifyCardSource("https://h/card").value() == CardSourceKind::Remote);
  auto bad = ClassifyCardSource("ftp://h/card");
  CHECK(!bad.ok() && bad.error()->msg.rfind(ErrUnsupportedCardSource.msg, 0) == 0);
  CHECK(ClassifyCardSource("ftp://h/card").error() == bad.error());  // permanent
  // urlOrigin.
  CHECK(UrlOrigin("https://Example.COM/x").value() == (Origin{"https", "example.com", "443"}));
  CHECK(UrlOrigin("http://h").value().Port == "80");
  CHECK(UrlOrigin("https://h:443/a").value() == UrlOrigin("https://h/b").value());
  CHECK(UrlOrigin("https://h:8443").value() != UrlOrigin("https://h").value());
  CHECK(UrlOrigin("http://[::1]:9/").value() == (Origin{"http", "::1", "9"}));
  // validateCardInterfaceOrigins.
  a2a::AgentCard card;
  card.URL = "http://evil.example/a2a";
  CHECK(!ValidateCardInterfaceOrigins(card, "card.json"));
  CHECK(ValidateCardInterfaceOrigins(card, "http://evil.example/.well-known/agent.json")->msg.find("https or loopback") !=
        std::string::npos);
  card.URL = "http://localhost:8080/a2a";
  CHECK(!ValidateCardInterfaceOrigins(card, "http://localhost:8080/.well-known/agent.json"));
  card.URL = "https://agent.example/a2a";
  card.AdditionalInterfaces = {{"https://AGENT.example:443/grpc", "GRPC"}};
  CHECK(!ValidateCardInterfaceOrigins(card, "https://agent.example/.well-known/agent.json"));
  card.AdditionalInterfaces = {{"https://other.example/grpc", "GRPC"}};
  auto e = ValidateCardInterfaceOrigins(card, "https://agent.example/.well-known/agent.json");
  CHECK(e && e->msg.rfind(ErrUntrustedCardInterface.msg, 0) == 0);
  // Cleanup only without a terminal event.
  CHECK(NeedsRemoteTaskCleanup("t1", false));
  CHECK(!NeedsRemoteTaskCleanup("t1", true));
  CHECK(!NeedsRemoteTaskCleanup("", false));
  CHECK_EXIT("adk_remote_agent_test");
}
