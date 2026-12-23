// Shared value types of agent/context.go at HEAD: session state views,
// artifacts, memory, event actions, tool confirmations and the log sink the
// context wrappers warn through.
#pragma once

#include <any>
#include <cstdint>
#include <cstdio>
#include <functional>
#include <map>
#include <memory>
#include <mutex>
#include <string>
#include <utility>
#include <vector>

#include "moonds/adk/base.h"

namespace moonds {
namespace adk {
namespace agentctx {

using StateMap = std::map<std::string, std::any>;

inline const GoError ErrStateKeyNotExist{"state key does not exist"};

// type ReadonlyState interface { Get; All }.
class ReadonlyState {
 public:
  virtual ~ReadonlyState() = default;
  virtual Result<std::any> Get(const std::string& key) const = 0;
  virtual std::vector<std::pair<std::string, std::any>> All() const = 0;
};
// type State interface { ReadonlyState; Set }.
class State : public ReadonlyState {
 public:
  virtual Err Set(const std::string& key, std::any value) = 0;
};

// A map-backed session state.
class MapState : public State {
 public:
  Result<std::any> Get(const std::string& key) const override {
    std::lock_guard<std::mutex> lk(mu_);
    auto it = m_.find(key);
    if (it == m_.end()) return Result<std::any>::Fail(ErrStateKeyNotExist);
    return Result<std::any>::Ok(it->second);
  }
  std::vector<std::pair<std::string, std::any>> All() const override {
    std::lock_guard<std::mutex> lk(mu_);
    return {m_.begin(), m_.end()};
  }
  Err Set(const std::string& key, std::any value) override {
    std::lock_guard<std::mutex> lk(mu_);
    m_[key] = std::move(value);
    return std::nullopt;
  }

 private:
  mutable std::mutex mu_;
  StateMap m_;
};

// The session an invocation belongs to, as the contexts see it.
struct SessionView {
  std::string ID;
  std::string AppName;
  std::string UserID;
  std::shared_ptr<agentctx::State> State = std::make_shared<MapState>();
};

// type Artifacts interface: versioned named blobs of the session.
class Artifacts {
 public:
  virtual ~Artifacts() = default;
  // Save stores data under name and returns the new version (0, 1, ...).
  virtual Result<std::int64_t> Save(const std::string& name, std::string data) = 0;
  virtual Result<std::string> Load(const std::string& name) const = 0;
  virtual Result<std::vector<std::string>> List() const = 0;
};

class InMemoryArtifacts : public Artifacts {
 public:
  Result<std::int64_t> Save(const std::string& name, std::string data) override {
    std::lock_guard<std::mutex> lk(mu_);
    auto& v = m_[name];
    v.push_back(std::move(data));
    return Result<std::int64_t>::Ok(static_cast<std::int64_t>(v.size()) - 1);
  }
  Result<std::string> Load(const std::string& name) const override {
    std::lock_guard<std::mutex> lk(mu_);
    auto it = m_.find(name);
    if (it == m_.end() || it->second.empty()) return Result<std::string>::Fail(GoError{"artifact not found"});
    return Result<std::string>::Ok(it->second.back());
  }
  Result<std::vector<std::string>> List() const override {
    std::lock_guard<std::mutex> lk(mu_);
    std::vector<std::string> names;
    for (const auto& kv : m_) names.push_back(kv.first);
    return Result<std::vector<std::string>>::Ok(names);
  }

 private:
  mutable std::mutex mu_;
  std::map<std::string, std::vector<std::string>> m_;
};

// type Memory interface: memory scoped to the current user_id.
class Memory {
 public:
  virtual ~Memory() = default;
  virtual Result<std::vector<std::string>> Search(Context& ctx, const std::string& query) = 0;
};

// session.EventActions as the contexts record them.
struct EventActions {
  StateMap StateDelta;
  std::map<std::string, std::int64_t> ArtifactDelta;
  bool SkipSummarization = false;
  std::string TransferToAgent;
  bool Escalate = false;
};

// toolconfirmation.ToolConfirmation: a decision on a confirmation request.
struct ToolConfirmation {
  std::string Hint;
  bool Confirmed = false;
  std::any Payload;
};

// A confirmation request a tool enqueued (pending, not approved).
struct ConfirmationRequest {
  std::string FunctionCallID;
  std::string Hint;
  std::any Payload;
};

// The scheduler of a dynamic-node activation.
class SubScheduler {
 public:
  virtual ~SubScheduler() = default;
};

// The log the wrappers warn through (Go: log.Printf). Replaceable by tests.
inline std::function<void(const std::string&)>& LogSink() {
  static std::function<void(const std::string&)> sink = [](const std::string& m) {
    std::fprintf(stderr, "%s\n", m.c_str());
  };
  return sink;
}
inline void Logf(const std::string& m) {
  if (LogSink()) LogSink()(m);
}

}  // namespace agentctx
}  // namespace adk
}  // namespace moonds
