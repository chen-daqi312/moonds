// event.go behaviour used by the runner: who takes control after an event,
// how an event's state deltas apply, branch ancestry, and early-stopping
// consumption of an EventStream.
#pragma once
#include <memory>
#include <string>
#include <vector>

#include "moonds/adk/event.h"
#include "moonds/adk/event_action.h"

namespace moonds {
namespace adk {

// The agent in control after e: a non-empty TransferToAgent hands control to
// that agent, Escalate hands it upward to the parent, otherwise it stays.
inline std::string NextController(const Event& e, const std::string& current, const std::string& parent) {
  for (const auto& a : e.Actions)
    if (!a.TransferToAgent.empty()) return a.TransferToAgent;
  for (const auto& a : e.Actions)
    if (a.Escalate) return parent;
  return current;
}

// Applies every StateDelta of e: exactly its keys are overwritten.
inline EventState& ApplyEvent(EventState& s, const Event& e) {
  for (const auto& a : e.Actions) s.ApplyDelta(a.StateDelta);
  return s;
}

// Branch a1.a2.a3: is `ancestor` the event's own branch or one of its parents?
inline bool BranchDescendsFrom(const std::string& branch, const std::string& ancestor) {
  auto b = ParseBranch(branch), a = ParseBranch(ancestor);
  if (a.size() > b.size()) return false;
  for (std::size_t i = 0; i < a.size(); ++i)
    if (a[i] != b[i]) return false;
  return true;
}

// Consumes s and stops after `limit` events (the consumer may stop early);
// what is delivered is always a prefix of what is produced.
inline std::vector<std::shared_ptr<Event>> Consume(const EventStream& s, std::size_t limit) {
  std::vector<std::shared_ptr<Event>> got;
  if (limit == 0) return got;
  s([&](std::shared_ptr<Event> e, Err) {
    got.push_back(std::move(e));
    return got.size() < limit;
  });
  return got;
}

}  // namespace adk
}  // namespace moonds
