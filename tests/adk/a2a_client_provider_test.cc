// A2AClientProvider (agent/remoteagent/v2/client.go).
#include "moonds/adk/remoteagent/client.h"

#include "check.h"

using namespace moonds;
using namespace moonds::adk;
using namespace moonds::adk::remoteagent;

namespace {
struct NopClient : a2a::Client {
  std::string url;
  Result<a2a::EventStream> SendStreamingMessage(Context&, const a2a::MessageSendParams&) override {
    return Result<a2a::EventStream>::Ok(a2a::EventStream());
  }
  Result<std::shared_ptr<a2a::Task>> CancelTask(Context&, const std::string&) override {
    return Result<std::shared_ptr<a2a::Task>>::Ok(nullptr);
  }
};
struct CountingFactory : ClientFactory {
  int calls = 0;
  bool fail = false;
  A2AClientResult CreateFromCard(Context&, const a2a::AgentCard&) override {
    ++calls;
    if (fail) return A2AClientResult::Fail(GoError{"boom"});
    return A2AClientResult::Ok(std::make_shared<NopClient>());
  }
};
}  // namespace

int main() {
  Context ctx;
  a2a::AgentCard card;
  card.URL = "https://agent.example/a2a";
  // A2AClient is an alias of the internal client type.
  static_assert(std::is_same<A2AClient, a2a::Client>::value, "alias");
  // A2AClientProvider is a function satisfying the interface via CreateClient.
  A2AClientProvider fn = [](Context&, const a2a::AgentCard&) {
    return A2AClientResult::Ok(std::make_shared<NopClient>());
  };
  const IA2AClientProvider& iface = fn;
  CHECK(iface.CreateClient(ctx, card).ok());
  // Non-nil factory: CreateFromCard, lazily, once per call.
  auto f = std::make_shared<CountingFactory>();
  auto p = NewA2AClientProvider(f);
  CHECK(f->calls == 0);
  auto r = p(ctx, card);
  CHECK(r.ok() && r.value() != nullptr);
  p(ctx, card);
  CHECK(f->calls == 2);
  // Factory error propagates as (nil, err).
  f->fail = true;
  auto bad = p(ctx, card);
  CHECK(!bad.ok() && *bad.error() == GoError{"boom"});
  // Nil factory: a2aclient.NewFromCard over the registered transports.
  TransportRegistry reg;
  auto none = NewA2AClientProvider(nullptr, &reg)(ctx, card);
  CHECK(!none.ok() && *none.error() == GoError{"no compatible transports found"});
  std::string seen;
  reg.Register("JSONRPC", [&](Context&, const std::string& url) {
    seen = url;
    return A2AClientResult::Ok(std::make_shared<NopClient>());
  });
  CHECK(NewA2AClientProvider(nullptr, &reg)(ctx, card).ok());
  CHECK(seen == card.URL);
  CHECK_EXIT("adk_a2a_client_provider_test");
}
