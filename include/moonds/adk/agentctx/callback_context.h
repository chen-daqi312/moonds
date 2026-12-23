// Port of agent/callback_context.go: the context of before/after-agent
// callbacks. It wraps an invocation and the EventActions the callback's
// changes are recorded in: state writes go to StateDelta (and the session),
// and with artifact tracking every successful save records its version in
// ArtifactDelta.
#pragma once

#include <any>
#include <cstdint>
#include <memory>
#include <mutex>
#include <string>
#include <utility>
#include <vector>

#include "moonds/adk/agentctx/invocation.h"

namespace moonds {
namespace adk {
namespace agentctx {

class CallbackContext;

// callbackContextState: Get reads StateDelta first and falls through to the
// session state; Set writes both; All is the session state alone.
class callbackContextState : public State {
 public:
  callbackContextState(EventActions* actions, agentctx::State* session) : actions_(actions), session_(session) {}
  Result<std::any> Get(const std::string& key) const override {
    auto it = actions_->StateDelta.find(key);
    if (it != actions_->StateDelta.end()) return Result<std::any>::Ok(it->second);
    if (!session_) return Result<std::any>::Fail(ErrStateKeyNotExist);
    return session_->Get(key);
  }
  Err Set(const std::string& key, std::any value) override {
    actions_->StateDelta[key] = value;
    if (session_) return session_->Set(key, std::move(value));
    return std::nullopt;
  }
  std::vector<std::pair<std::string, std::any>> All() const override {
    if (!session_) return {};
    return session_->All();
  }

 private:
  EventActions* actions_;
  agentctx::State* session_;
};

// trackedArtifacts: Save calls the underlying Save and, only on success,
// records name → version in ArtifactDelta (a later save of the same name
// overwrites the earlier version). Loads and lists pass through.
class trackedArtifacts : public Artifacts {
 public:
  trackedArtifacts(agentctx::Artifacts* inner, EventActions* actions) : inner_(inner), actions_(actions) {}
  Result<std::int64_t> Save(const std::string& name, std::string data) override {
    auto r = inner_->Save(name, std::move(data));
    if (!r.ok()) return r;
    std::lock_guard<std::mutex> lk(mu_);
    actions_->ArtifactDelta[name] = r.value();
    return r;
  }
  Result<std::string> Load(const std::string& name) const override { return inner_->Load(name); }
  Result<std::vector<std::string>> List() const override { return inner_->List(); }

 private:
  agentctx::Artifacts* inner_;
  EventActions* actions_;
  std::mutex mu_;
};

// type callbackContext struct; implements CallbackContext.
class CallbackContext {
 public:
  // NewCallbackContext(ctx, ic, actions): nil actions become
  // {StateDelta: {}, ArtifactDelta: {}}; artifacts are the invocation's.
  static std::shared_ptr<CallbackContext> New(std::shared_ptr<InvocationCtx> ic,
                                              std::shared_ptr<EventActions> actions = nullptr) {
    return build(std::move(ic), std::move(actions), false);
  }
  // NewCallbackContextWithArtifactTracking: the same, with saves mirrored
  // into ArtifactDelta.
  static std::shared_ptr<CallbackContext> NewWithArtifactTracking(std::shared_ptr<InvocationCtx> ic,
                                                                  std::shared_ptr<EventActions> actions = nullptr) {
    return build(std::move(ic), std::move(actions), true);
  }

  // AgentName(): invocationContext.Agent().Name().
  std::string AgentName() const {
    if (!ic_->Agent()) GoPanic("callback context: nil agent");
    return ic_->Agent()->Name();
  }
  // ReadonlyState(): the session's state.
  agentctx::ReadonlyState* ReadonlyState() const { return sessionState(); }
  // State(): the delta-overlaid state.
  agentctx::State* State() { return &state_; }
  // Artifacts(): the stored accessor (tracked or plain).
  agentctx::Artifacts* Artifacts() const { return artifacts_; }
  std::string InvocationID() const { return ic_->InvocationID(); }
  std::shared_ptr<genai::Content> UserContent() const { return ic_->UserContent(); }
  std::string AppName() const { return ic_->Session() ? ic_->Session()->AppName : ""; }
  std::string Branch() const { return ic_->Branch(); }
  std::string SessionID() const { return ic_->Session() ? ic_->Session()->ID : ""; }
  std::string UserID() const { return ic_->Session() ? ic_->Session()->UserID : ""; }
  EventActions* Actions() const { return actions_.get(); }
  InvocationCtx* Invocation() const { return ic_.get(); }

 private:
  CallbackContext(std::shared_ptr<InvocationCtx> ic, std::shared_ptr<EventActions> actions)
      : ic_(std::move(ic)), actions_(std::move(actions)), state_(actions_.get(), sessionState()) {}
  static std::shared_ptr<CallbackContext> build(std::shared_ptr<InvocationCtx> ic, std::shared_ptr<EventActions> actions,
                                                bool track) {
    if (!ic) GoPanic("callback context: nil invocation context");
    if (!actions) actions = std::make_shared<EventActions>();
    std::shared_ptr<CallbackContext> c(new CallbackContext(std::move(ic), std::move(actions)));
    if (track && c->ic_->Artifacts()) {
      c->tracked_ = std::make_unique<trackedArtifacts>(c->ic_->Artifacts(), c->actions_.get());
      c->artifacts_ = c->tracked_.get();
    } else {
      c->artifacts_ = c->ic_->Artifacts();
    }
    return c;
  }
  agentctx::State* sessionState() const { return ic_->Session() ? ic_->Session()->State.get() : nullptr; }

  std::shared_ptr<InvocationCtx> ic_;
  std::shared_ptr<EventActions> actions_;
  callbackContextState state_;
  std::unique_ptr<trackedArtifacts> tracked_;
  agentctx::Artifacts* artifacts_ = nullptr;
};

}  // namespace agentctx
}  // namespace adk
}  // namespace moonds
