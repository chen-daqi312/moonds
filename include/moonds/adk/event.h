// Port of event.go: conversation events.
#pragma once

#include <any>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "moonds/adk/base.h"
#include "moonds/adk/event_action.h"
#include "moonds/adk/llm.h"
#include "moonds/adk/uuid.h"
#include "moonds/iter/iter.h"

namespace moonds {
namespace adk {

// type EventState map[string]any.
class EventState {
 public:
  EventState() = default;
  explicit EventState(std::map<std::string, std::any> kv) : kv_(std::move(kv)) {}

  // Read a key; nullopt when absent.
  std::optional<std::any> Get(const std::string& k) const {
    auto it = kv_.find(k);
    if (it == kv_.end()) return std::nullopt;
    return it->second;
  }
  void Set(const std::string& k, std::any v) { kv_[k] = std::move(v); }
  std::size_t size() const noexcept { return kv_.size(); }
  const std::map<std::string, std::any>& map() const noexcept { return kv_; }

  // Apply a StateDelta: delta bindings win; keys absent from the delta keep
  // their old value; the empty delta changes nothing.
  EventState& ApplyDelta(const std::map<std::string, std::any>& delta) {
    for (const auto& kv : delta) kv_[kv.first] = kv.second;
    return *this;
  }

 private:
  std::map<std::string, std::any> kv_;
};

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

// type Event struct.
struct Event {
  // Set by the session.
  std::string ID;
  adk::Time Time{};
  std::string InvocationID;
  // Set of ids of the long running function calls. Only valid for function
  // call events.
  std::vector<std::string> LongRunningToolIDs;
  // "user" or the name of the agent.
  std::string Author;
  // agent_1.agent_2.agent_3, each segment the parent of the next.
  std::string Branch;
  std::vector<EventAction> Actions;
  std::shared_ptr<adk::LLMResponse> LLMResponse;
};

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

// NewEvent creates a new event with a fresh id, the given invocation id and
// the current time; every other field is its zero value.
inline std::shared_ptr<Event> NewEvent(UuidSource& uuids, Clock& clock, const std::string& invocationID) {
  auto e = std::make_shared<Event>();
  e->ID = uuids.NewString();
  e->Time = clock.Now();
  e->InvocationID = invocationID;
  return e;
}

inline std::shared_ptr<Event> NewEvent(const std::string& invocationID) {
  return NewEvent(DefaultUuidSource(), DefaultClock(), invocationID);
}

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

// type EventStream = iter.Seq2[*Event, error].
using EventStream = iter::Seq2<std::shared_ptr<Event>, Err>;

inline EventStream EventStreamOf(std::vector<std::pair<std::shared_ptr<Event>, Err>> pairs) {
  return iter::FromPairs<std::shared_ptr<Event>, Err>(std::move(pairs));
}

// A consumer ranging over the stream: collects events in order and stops at
// the first error, which it returns. Events after it are never delivered.
inline std::pair<std::vector<std::shared_ptr<Event>>, Err> Drain(const EventStream& s) {
  std::pair<std::vector<std::shared_ptr<Event>>, Err> out;
  if (!s) return out;
  s([&](std::shared_ptr<Event> e, Err err) {
    if (err) {
      out.second = std::move(err);
      return false;
    }
    out.first.push_back(std::move(e));
    return true;
  });
  return out;
}

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

// "Agent client will know from this field about which function call is long
// running": an id is long-running iff it is listed.
inline bool IsLongRunning(const Event& e, const std::string& callID) {
  for (const auto& id : e.LongRunningToolIDs)
    if (id == callID) return true;
  return false;
}

// "Only valid for function call event": a non-empty LongRunningToolIDs
// requires the response to be a function call under the given classifier.
template <class IsFunctionCall>
bool LongRunningWellFormed(IsFunctionCall&& is_function_call, const Event& e) {
  return e.LongRunningToolIDs.empty() || is_function_call(e.LLMResponse.get());
}

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

// Author is "user" or the name of the agent that appended the event.
struct AuthorKind {
  bool is_user = false;
  std::string agent;  // set iff !is_user; equals the author string
};

inline AuthorKind ClassifyAuthor(const std::string& author) {
  if (author == "user") return AuthorKind{true, {}};
  return AuthorKind{false, author};
}

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

// A branch as its agent names, root first: agent_1.agent_2.agent_3.
using BranchPath = std::vector<std::string>;

inline std::string RenderBranch(const BranchPath& b) {
  std::string s;
  for (std::size_t i = 0; i < b.size(); ++i) {
    if (i) s.push_back('.');
    s += b[i];
  }
  return s;
}

inline BranchPath ParseBranch(const std::string& s) {
  BranchPath b;
  if (s.empty()) return b;
  std::string cur;
  for (char c : s) {
    if (c == '.') {
      b.push_back(cur);
      cur.clear();
    } else {
      cur.push_back(c);
    }
  }
  b.push_back(cur);
  return b;
}

// The branch of a sub-agent: the parent's segments followed by its name.
inline BranchPath ChildBranch(BranchPath parent, const std::string& name) {
  parent.push_back(name);
  return parent;
}

// An event on branch eb is visible to an agent on branch ab iff eb is a
// segment prefix of ab: parents' events reach children, peers and children
// do not reach each other / their parent.
inline bool VisibleTo(const BranchPath& eb, const BranchPath& ab) {
  if (eb.size() > ab.size()) return false;
  for (std::size_t i = 0; i < eb.size(); ++i)
    if (eb[i] != ab[i]) return false;
  return true;
}

inline bool VisibleTo(const std::string& eventBranch, const std::string& agentBranch) {
  return VisibleTo(ParseBranch(eventBranch), ParseBranch(agentBranch));
}

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

// "If set, the event transfers to the specified agent": "" means no transfer.
inline std::optional<std::string> TransferTarget(const EventAction& a) {
  if (a.TransferToAgent.empty()) return std::nullopt;
  return a.TransferToAgent;
}

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

// "If true, it won't call model to summarize function response".
inline bool CallsModelToSummarize(const EventAction& a) noexcept { return !a.SkipSummarization; }

// "Only valid for function response event".
inline bool SkipWellFormed(bool isFunctionResponse, const EventAction& a) noexcept {
  return !a.SkipSummarization || isFunctionResponse;
}

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {
// SkipSummarization suppresses the summarizing LLM call after a function
// response: the model is called to summarize iff the event is a function
// response and the flag is unset. The flag is inert on any other event.
inline bool NeedsSummarization(bool isFunctionResponse, const EventAction& a) noexcept {
  return isFunctionResponse && !a.SkipSummarization;
}
// "The agent is escalating to a higher level agent."
inline bool Escalates(const EventAction& a) noexcept { return a.Escalate; }
// The transfer an event requests: the first non-empty TransferToAgent among
// its actions, nullopt if none.
inline std::optional<std::string> TransferOf(const Event& e) {
  for (const auto& a : e.Actions)
    if (auto t = TransferTarget(a)) return t;
  return std::nullopt;
}
}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {
// EventStream = iter.Seq2[*Event, error]: a sequence of (event, error)
// pairs. Events collects the events of every pair in order, skipping
// error-only pairs (nil event) instead of stopping at them, and returns the
// errors seen alongside.
inline std::pair<std::vector<std::shared_ptr<Event>>, std::vector<GoError>> Events(const EventStream& s) {
  std::pair<std::vector<std::shared_ptr<Event>>, std::vector<GoError>> out;
  if (!s) return out;
  s([&](std::shared_ptr<Event> e, Err err) {
    if (err) out.second.push_back(*err);
    if (e) out.first.push_back(std::move(e));
    return true;
  });
  return out;
}
}  // namespace adk
}  // namespace moonds
