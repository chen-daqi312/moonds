// RemoteAgent.Run: card resolution, message, streaming, callbacks, cleanup.
#include "moonds/adk/remoteagent/remote_agent.h"

#include <cstdio>
#include <cstdlib>

#include "check.h"

using namespace moonds;
using namespace moonds::adk;
using namespace moonds::adk::remoteagent;

namespace {
struct FakeClient : a2a::Client {
  std::vector<std::shared_ptr<a2a::Event>> script;
  a2a::MessageSendParams sent;
  std::vector<std::string> cancelled;
  Result<a2a::EventStream> SendStreamingMessage(Context&, const a2a::MessageSendParams& p) override {
    sent = p;
    auto s = script;
    return Result<a2a::EventStream>::Ok([s](const std::function<bool(std::shared_ptr<a2a::Event>, Err)>& y) {
      for (const auto& e : s)
        if (!y(e, std::nullopt)) return;
    });
  }
  Result<std::shared_ptr<a2a::Task>> CancelTask(Context&, const std::string& id) override {
    cancelled.push_back(id);
    return Result<std::shared_ptr<a2a::Task>>::Ok(nullptr);
  }
};
std::shared_ptr<a2a::Event> Art(const std::string& text) {
  a2a::TaskArtifactUpdateEvent u;
  u.TaskID = "task-1";
  u.Artifact.ID = "a";
  u.Artifact.Parts = {a2a::Part::TextPart(text)};
  u.Append = true;
  return std::make_shared<a2a::Event>(u);
}
std::shared_ptr<a2a::Event> Done() {
  a2a::TaskStatusUpdateEvent s;
  s.TaskID = "task-1";
  s.Status.State = a2a::TaskState::Completed;
  s.Final = true;
  return std::make_shared<a2a::Event>(s);
}
}  // namespace

int main() {
  auto client = std::make_shared<FakeClient>();
  client->script = {Art("Hel"), Art("lo"), Done()};
  A2AConfig cfg;
  cfg.Name = "remote";
  cfg.AgentCard = std::make_shared<a2a::AgentCard>();
  cfg.ClientProvider = [client](Context&, const a2a::AgentCard&) {
    return Result<std::shared_ptr<A2AClient>>::Ok(client);
  };
  auto agent = RemoteAgent::New(cfg);
  Context ctx;
  InvocationContext ic;
  ic.InvocationID = "inv";
  ic.UserContent = std::make_shared<genai::Content>(genai::Content{"user", {"question"}});
  auto ev = Drain(agent->Run(ctx, &ic).value());
  CHECK(!ev.second);
  CHECK(client->sent.Message.Parts.size() == 1 && client->sent.Message.Parts[0].Text == "question");
  // two partial chunks, then the aggregate, then the terminal event.
  CHECK(ev.first.size() == 4);
  CHECK(ev.first[0]->LLMResponse->Partial && ev.first[0]->Author == "remote");
  CHECK((ev.first[2]->LLMResponse->Content->parts == std::vector<std::string>{"Hel", "lo"}));
  CHECK(!ev.first[2]->LLMResponse->Partial);
  CHECK(ev.first[3]->LLMResponse->TurnComplete);
  CHECK(client->cancelled.empty());
  // Exit before a terminal event → cleanup cancels the remote task.
  client->script = {Art("x"), Art("y")};
  Drain(agent->Run(ctx, &ic).value());
  CHECK((client->cancelled == std::vector<std::string>{"task-1"}));
  // Consumer stops early → cleanup too.
  client->cancelled.clear();
  client->script = {Art("x"), Art("y"), Done()};
  agent->Run(ctx, &ic).value()([](std::shared_ptr<Event>, Err) { return false; });
  CHECK(client->cancelled.size() == 1);
  // A before-callback result skips the A2A call.
  client->sent = {};
  A2AConfig c2 = cfg;
  c2.BeforeRequestCallbacks = {[](Context&, a2a::MessageSendParams*) {
    auto e = std::make_shared<Event>();
    e->Author = "cached";
    return std::pair<std::shared_ptr<Event>, Err>{e, std::nullopt};
  }};
  auto skipped = Drain(RemoteAgent::New(c2)->Run(ctx, &ic).value());
  CHECK(skipped.first.size() == 1 && skipped.first[0]->Author == "cached");
  CHECK(client->sent.Message.ID.empty());
  // Card source: local file, pinned only for remote; unsupported scheme fails.
  const char* tmp = std::getenv("TMPDIR");
  std::string pathStr = std::string(tmp && *tmp ? tmp : "/tmp") + "/moonds_remote_agent_run_test_card.json";
  const char* path = pathStr.c_str();
  if (FILE* f = std::fopen(path, "w")) {
    std::fputs("{\"name\":\"r\",\"url\":\"http://evil.example/a2a\"}", f);
    std::fclose(f);
  }
  A2AConfig c3;
  c3.Name = "r";
  c3.AgentCardSource = path;
  CHECK(RemoteAgent::New(c3)->ResolveCard(ctx).value().URL == "http://evil.example/a2a");
  std::remove(path);
  c3.AgentCardSource = "https://agent.example/.well-known/agent.json";
  c3.CardFetcher = [](Context&, const std::string&) {
    return Result<std::string>::Ok("{\"name\":\"r\",\"url\":\"https://other.example/a2a\"}");
  };
  auto pinned = RemoteAgent::New(c3)->ResolveCard(ctx);
  CHECK(!pinned.ok() && pinned.error()->msg.rfind(ErrUntrustedCardInterface.msg, 0) == 0);
  c3.AgentCardSource = "ftp://x/card";
  CHECK(!RemoteAgent::New(c3)->ResolveCard(ctx).ok());
  CHECK_EXIT("adk_remote_agent_run_test");
}
