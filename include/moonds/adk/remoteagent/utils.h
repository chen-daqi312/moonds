// Port of agent/remoteagent/v2/utils.go: function-call matching, isolation
// scope filtering, session-part conversion and JSON marshalling.
#pragma once

#include <cmath>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "moonds/adk/session_event.h"
#include "moonds/adka2a/parts.h"

namespace moonds {
namespace adk {
namespace remoteagent {

using Events = std::vector<SessionEventPtr>;

// isFunctionCallEvent: false for a nil event, nil content or empty callID;
// a non-empty agentName must equal the author; true when a part's
// FunctionCall.ID == callID.
inline bool IsFunctionCallEvent(const SessionEventPtr& e, const std::string& callID, const std::string& agentName) {
  if (!e || !e->Content || callID.empty()) return false;
  if (!agentName.empty() && e->Author != agentName) return false;
  for (const auto& p : e->Content->Parts)
    if (p && p->FunctionCall && p->FunctionCall->ID == callID) return true;
  return false;
}

// getFunctionResponseCallID: the first FunctionResponse part's ID.
inline std::pair<std::string, bool> GetFunctionResponseCallID(const SessionEventPtr& e) {
  if (!e || !e->Content) return {"", false};
  for (const auto& p : e->Content->Parts)
    if (p && p->FunctionResponse) return {p->FunctionResponse->ID, true};
  return {"", false};
}

// getUserFunctionCallAt: events[index] must be a "user" event carrying a
// FunctionResponse; scans backward for the FunctionCall with the same call ID,
// in the same isolation scope, authored by agentName ("" skips that gate).
inline SessionEventPtr GetUserFunctionCallAt(const Events& events, std::size_t index, const std::string& agentName,
                                             const std::string& scope) {
  if (index >= events.size()) return nullptr;
  const auto& e = events[index];
  if (!e || e->Author != "user") return nullptr;
  auto id = GetFunctionResponseCallID(e);
  if (!id.second) return nullptr;
  for (std::size_t i = index; i-- > 0;) {
    const auto& c = events[i];
    if (!c || c->IsolationScope != scope) continue;
    if (IsFunctionCallEvent(c, id.first, agentName)) return c;
  }
  return nullptr;
}

// collectRemoteFunctionCallIDs: every non-empty FunctionCall ID of the events
// in `scope` authored by agentName ("" skips the author gate).
inline std::set<std::string> CollectRemoteFunctionCallIDs(const Events& events, const std::string& agentName,
                                                          const std::string& scope) {
  std::set<std::string> ids;
  for (const auto& e : events) {
    if (!e || !e->Content || e->IsolationScope != scope) continue;
    if (!agentName.empty() && e->Author != agentName) continue;
    for (const auto& p : e->Content->Parts)
      if (p && p->FunctionCall && !p->FunctionCall->ID.empty()) ids.insert(p->FunctionCall->ID);
  }
  return ids;
}

namespace detail {
inline bool Encodable(const jsonschema::Value& v) {
  switch (v.kind()) {
    case jsonschema::Value::Kind::Number: return std::isfinite(v.as_number());
    case jsonschema::Value::Kind::Array:
      for (const auto& x : v.as_array())
        if (!Encodable(x)) return false;
      return true;
    case jsonschema::Value::Kind::Object:
      for (const auto& kv : v.as_object())
        if (!Encodable(kv.second)) return false;
      return true;
    default: return true;
  }
}
}  // namespace detail

// marshalFunctionResponseJSON: compact JSON without HTML escaping and without
// the encoder's trailing newline; "<unserializable>" when it cannot be
// encoded (a NaN or infinite number).
inline std::string MarshalFunctionResponseJSON(const jsonschema::Value& v) {
  if (!detail::Encodable(v)) return "<unserializable>";
  std::string s = v.dump();
  while (!s.empty() && s.back() == '\n') s.pop_back();
  return s;
}

// unmatchedFunctionResponseText: "Tool NAME returned: JSON", NAME falling
// back to "<unnamed>".
inline std::string UnmatchedFunctionResponseText(const genai::FunctionResponsePart& fr) {
  std::string name = fr.Name.empty() ? "<unnamed>" : fr.Name;
  return "Tool " + name + " returned: " + MarshalFunctionResponseJSON(fr.Response);
}

// hasIsolationScopeHistory: some event is in `scope`.
inline bool HasIsolationScopeHistory(const Events& events, const std::string& scope) {
  for (const auto& e : events)
    if (e && e->IsolationScope == scope) return true;
  return false;
}

// presentAsUserMessage: the event of another agent re-told as user content:
// "For context:" first, thoughts skipped, then "[author] said: ...",
// "[author] called tool N with parameters: ...", "[author] N tool returned
// result: ...". nil when nothing but "For context:" would be sent.
inline std::shared_ptr<genai::PartsContent> PresentAsUserMessage(const SessionEventPtr& e) {
  if (!e || !e->Content) return nullptr;
  auto c = std::make_shared<genai::PartsContent>();
  c->Role = "user";
  c->Parts.push_back(genai::Part::NewText("For context:"));
  const std::string who = "[" + e->Author + "]";
  for (const auto& p : e->Content->Parts) {
    if (!p || p->Thought) continue;
    if (!p->Text.empty()) c->Parts.push_back(genai::Part::NewText(who + " said: " + p->Text));
    else if (p->FunctionCall)
      c->Parts.push_back(genai::Part::NewText(who + " called tool " + p->FunctionCall->Name +
                                              " with parameters: " + MarshalFunctionResponseJSON(p->FunctionCall->Args)));
    else if (p->FunctionResponse)
      c->Parts.push_back(genai::Part::NewText(who + " " + p->FunctionResponse->Name + " tool returned result: " +
                                              MarshalFunctionResponseJSON(p->FunctionResponse->Response)));
  }
  if (c->Parts.size() <= 1) return nullptr;
  return c;
}

// toMissingRemoteSessionParts: the parts the remote agent has not seen yet:
// everything in the current isolation scope after the remote agent's last
// event. Other agents' events are retold as user messages when the remote
// agent has a name; with no name they are sent as they are.
inline std::vector<std::shared_ptr<genai::Part>> ToMissingRemoteSessionParts(const Events& events,
                                                                             const std::string& scope,
                                                                             const std::string& agentName) {
  std::size_t start = 0;
  for (std::size_t i = events.size(); i-- > 0;) {
    const auto& e = events[i];
    if (e && e->IsolationScope == scope && !agentName.empty() && e->Author == agentName) {
      start = i + 1;
      break;
    }
  }
  std::vector<std::shared_ptr<genai::Part>> out;
  for (std::size_t i = start; i < events.size(); ++i) {
    const auto& e = events[i];
    if (!e || !e->Content || e->IsolationScope != scope) continue;
    std::shared_ptr<genai::PartsContent> c = e->Content;
    if (e->Author != "user" && !agentName.empty() && e->Author != agentName) c = PresentAsUserMessage(e);
    if (!c) continue;
    for (const auto& p : c->Parts) out.push_back(p);
  }
  return out;
}

// convertParts: nil parts skipped; with remoteFCIDs set, a FunctionResponse
// whose ID the remote agent never issued is rewritten as text; a custom
// converter is used when set (nil result = skip); otherwise ToA2APart.
inline std::vector<a2a::Part> ConvertParts(const std::vector<std::shared_ptr<genai::Part>>& parts,
                                           const std::optional<std::set<std::string>>& remoteFCIDs,
                                           const adka2a::GenAIPartConverter& conv = nullptr) {
  std::vector<a2a::Part> out;
  for (auto p : parts) {
    if (!p) continue;
    if (remoteFCIDs && p->FunctionResponse && !remoteFCIDs->count(p->FunctionResponse->ID))
      p = genai::Part::NewText(UnmatchedFunctionResponseText(*p->FunctionResponse));
    if (conv) {
      if (auto a = conv(*p)) out.push_back(*a);
      continue;
    }
    out.push_back(adka2a::ToA2APart(*p));
  }
  return out;
}

}  // namespace remoteagent
}  // namespace adk
}  // namespace moonds
