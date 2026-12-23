// Port of agent/remoteagent/v2/a2a_agent.go (part 2): the remote A2A agent.
// Run resolves and pins the agent card, sends the session history the remote
// agent has not seen as one A2A message, and streams the remote events back
// through the run processor; a remote task left non-terminal is cleaned up.
#pragma once

#include <fstream>
#include <functional>
#include <memory>
#include <optional>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

#include "moonds/adk/llm_agent.h"
#include "moonds/adk/remoteagent/run_processor.h"

namespace moonds {
namespace adk {
namespace remoteagent {

// Parses an A2A agent card from its JSON form.
inline Result<a2a::AgentCard> ParseAgentCard(const std::string& json) {
  jsonschema::Value v;
  jsonschema::Error e = jsonschema::Parse(json, &v);
  if (!e.message.empty()) return Result<a2a::AgentCard>::Fail(GoError{"invalid agent card: " + e.message});
  if (!v.is_object()) return Result<a2a::AgentCard>::Fail(GoError{"invalid agent card: not an object"});
  auto str = [](const jsonschema::Value& o, const char* k) {
    const auto* x = o.find(k);
    return x && x->is_string() ? x->as_string() : std::string();
  };
  a2a::AgentCard c;
  c.Name = str(v, "name");
  c.Description = str(v, "description");
  c.URL = str(v, "url");
  if (auto t = str(v, "preferredTransport"); !t.empty()) c.PreferredTransport = t;
  if (const auto* ai = v.find("additionalInterfaces"); ai && ai->is_array())
    for (const auto& i : ai->as_array()) c.AdditionalInterfaces.push_back({str(i, "url"), str(i, "transport")});
  if (const auto* sk = v.find("skills"); sk && sk->is_array())
    for (const auto& s : sk->as_array()) c.Skills.push_back({str(s, "id"), str(s, "name"), str(s, "description"), {}, {}});
  return Result<a2a::AgentCard>::Ok(c);
}

// A2AConfig: how the remote agent is reached and observed.
struct A2AConfig {
  std::string Name;
  std::string Description;
  // Either a resolved card, or the source to resolve it from (a file path or
  // an http(s) URL).
  std::shared_ptr<a2a::AgentCard> AgentCard;
  std::string AgentCardSource;
  // Fetches a remote card's JSON. Required for an http(s) source.
  std::function<Result<std::string>(Context&, const std::string& url)> CardFetcher;
  A2AClientProvider ClientProvider;
  std::vector<BeforeA2ARequestCallback> BeforeRequestCallbacks;
  std::vector<AfterA2ARequestCallback> AfterRequestCallbacks;
  // Defaults to cancelling the remote task.
  A2ARemoteTaskCleanupCallback RemoteTaskCleanupCallback;
  adka2a::GenAIPartConverter GenAIPartConverter;
  adka2a::A2APartConverter A2APartConverter;
  // The session history of the invocation; defaults to the user content.
  std::function<Events(InvocationContext*)> History;
  std::string IsolationScope;
};

class RemoteAgent : public TreeAgent {
 public:
  explicit RemoteAgent(A2AConfig cfg) : TreeAgent(cfg.Name, cfg.Description), cfg_(std::move(cfg)) {
    if (!cfg_.ClientProvider) cfg_.ClientProvider = NewA2AClientProvider(nullptr);
    if (!cfg_.RemoteTaskCleanupCallback)
      cfg_.RemoteTaskCleanupCallback = [](Context& ctx, A2AClient& c, const std::string& taskID) {
        c.CancelTask(ctx, taskID);
      };
  }
  static std::shared_ptr<RemoteAgent> New(A2AConfig cfg) { return std::make_shared<RemoteAgent>(std::move(cfg)); }

  // The card: the configured one, or read from the source and pinned to the
  // source's origin.
  Result<a2a::AgentCard> ResolveCard(Context& ctx) const {
    if (cfg_.AgentCard) return Result<a2a::AgentCard>::Ok(*cfg_.AgentCard);
    const std::string& src = cfg_.AgentCardSource;
    if (src.empty()) return Result<a2a::AgentCard>::Fail(GoError{"either AgentCard or AgentCardSource must be set"});
    auto kind = ClassifyCardSource(src);
    if (!kind.ok()) return Result<a2a::AgentCard>::Fail(*kind.error());
    std::string json;
    if (kind.value() == CardSourceKind::LocalFile) {
      std::ifstream in(src);
      if (!in) return Result<a2a::AgentCard>::Fail(GoError{"failed to read agent card file \"" + src + "\""});
      std::stringstream ss;
      ss << in.rdbuf();
      json = ss.str();
    } else {
      if (!cfg_.CardFetcher)
        return Result<a2a::AgentCard>::Fail(GoError{"no card fetcher configured for \"" + src + "\""});
      auto f = cfg_.CardFetcher(ctx, src);
      if (!f.ok()) return Result<a2a::AgentCard>::Fail(*f.error());
      json = f.value();
    }
    auto card = ParseAgentCard(json);
    if (!card.ok()) return card;
    if (Err e = ValidateCardInterfaceOrigins(card.value(), src)) return Result<a2a::AgentCard>::Fail(*e);
    return card;
  }

  // The parts of the message Run sends.
  std::vector<a2a::Part> MessageParts(const Events& events) const {
    auto parts = ToMissingRemoteSessionParts(events, cfg_.IsolationScope, Name());
    std::optional<std::set<std::string>> ids;
    if (HasIsolationScopeHistory(events, cfg_.IsolationScope))
      ids = CollectRemoteFunctionCallIDs(events, Name(), cfg_.IsolationScope);
    return ConvertParts(parts, ids, cfg_.GenAIPartConverter);
  }

  Result<EventStream> Run(Context& ctx, InvocationContext* ic) override {
    if (ctx.cancelled) return Result<EventStream>::Fail(GoError{"context canceled"});
    Events history;
    if (cfg_.History) {
      history = cfg_.History(ic);
    } else if (ic && ic->UserContent) {
      auto u = std::make_shared<SessionEvent>();
      u->Author = "user";
      u->IsolationScope = cfg_.IsolationScope;
      u->Content = std::make_shared<genai::PartsContent>();
      u->Content->Role = "user";
      for (const auto& t : ic->UserContent->parts) u->Content->Parts.push_back(genai::Part::NewText(t));
      history.push_back(u);
    }
    a2a::MessageSendParams req;
    req.Message.ID = DefaultUuidSource().NewString();
    req.Message.Role = a2a::Role::User;
    req.Message.Parts = MessageParts(history);
    A2AAgentRunProcessor::Config pc{Name(), ic ? ic->InvocationID : "", ic ? ic->Branch : "",
                                    cfg_.BeforeRequestCallbacks, cfg_.AfterRequestCallbacks, cfg_.A2APartConverter};
    auto proc = std::make_shared<A2AAgentRunProcessor>(std::move(pc), std::move(req));
    Context c = ctx;
    const RemoteAgent* self = this;
    return Result<EventStream>::Ok([proc, c, self](const std::function<bool(std::shared_ptr<Event>, Err)>& yield) {
      self->Stream(c, *proc, yield);
    });
  }

 private:
  void Stream(Context ctx, A2AAgentRunProcessor& proc,
              const std::function<bool(std::shared_ptr<Event>, Err)>& yield) const {
    auto before = proc.RunBefore(ctx);
    if (before.first || before.second) {
      yield(proc.AsAdkEvent(before.first), before.second);
      return;
    }
    auto card = ResolveCard(ctx);
    if (!card.ok()) {
      yield(nullptr, card.error());
      return;
    }
    auto client = cfg_.ClientProvider.CreateClient(ctx, card.value());
    if (!client.ok()) {
      yield(nullptr, client.error());
      return;
    }
    auto stream = client.value()->SendStreamingMessage(ctx, proc.Request());
    if (!stream.ok()) {
      auto ev = proc.ConvertToSessionEvent(nullptr, stream.error()).first;
      yield(proc.AsAdkEvent(ev), std::nullopt);
      return;
    }
    std::string taskID;
    bool terminal = false;
    bool stopped = false;
    auto emit = [&](const SessionEventPtr& se) {
      auto after = proc.RunAfter(ctx, se, std::nullopt);
      if (after.first || after.second) return yield(proc.AsAdkEvent(after.first), after.second);
      return yield(proc.AsAdkEvent(se), std::nullopt);
    };
    if (stream.value())
      stream.value()([&](std::shared_ptr<a2a::Event> ev, Err err) {
        if (ev) {
          if (auto* t = std::get_if<a2a::Task>(ev.get())) {
            taskID = t->ID;
            terminal = terminal || a2a::IsTerminal(t->Status.State);
          } else if (auto* s = std::get_if<a2a::TaskStatusUpdateEvent>(ev.get())) {
            taskID = s->TaskID;
            terminal = terminal || s->Final || a2a::EndsTurn(s->Status.State);
          } else if (auto* a = std::get_if<a2a::TaskArtifactUpdateEvent>(ev.get())) {
            taskID = a->TaskID;
          } else if (std::holds_alternative<a2a::Message>(*ev)) {
            terminal = true;
          }
        }
        auto se = proc.ConvertToSessionEvent(ev, err).first;
        std::vector<SessionEventPtr> out = ev ? proc.AggregatePartial(*ev, se) : std::vector<SessionEventPtr>{se};
        for (const auto& o : out)
          if (!emit(o)) {
            stopped = true;
            return false;
          }
        return !err;
      });
    (void)stopped;
    if (NeedsRemoteTaskCleanup(taskID, terminal)) cfg_.RemoteTaskCleanupCallback(ctx, *client.value(), taskID);
  }

  A2AConfig cfg_;
};

}  // namespace remoteagent
}  // namespace adk
}  // namespace moonds
