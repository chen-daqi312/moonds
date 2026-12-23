// Port of agent/remoteagent/v2/a2a_agent_run_processor.go: converts streamed
// A2A events to session events, aggregates partial artifact chunks until the
// terminal status, runs the before/after request callbacks and records the
// request/response in the events' custom metadata.
#pragma once

#include <algorithm>
#include <map>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "moonds/adk/remoteagent/a2a_agent.h"
#include "moonds/adk/remoteagent/utils.h"
#include "moonds/adk/session_event.h"

namespace moonds {
namespace adk {
namespace remoteagent {

// Metadata keys.
inline const char* const kMetaPartial = "adk_partial";
inline const char* const kMetaCitation = "adk_citation_metadata";
inline const char* const kMetaGrounding = "adk_grounding_metadata";
inline const char* const kMetaUsage = "adk_usage_metadata";
inline const char* const kMetaCustom = "adk_custom_metadata";
inline const char* const kMetaRequest = "a2a:request";
inline const char* const kMetaResponse = "a2a:response";

// converters.ToMapStructure for the A2A payloads.
inline jsonschema::Value PartToValue(const a2a::Part& p) {
  auto v = jsonschema::Value::object();
  switch (p.kind) {
    case a2a::Part::Kind::Text:
      v.set("kind", jsonschema::Value(std::string("text")));
      v.set("text", jsonschema::Value(p.Text));
      break;
    case a2a::Part::Kind::Data:
      v.set("kind", jsonschema::Value(std::string("data")));
      v.set("data", p.Data);
      break;
    case a2a::Part::Kind::File:
      v.set("kind", jsonschema::Value(std::string("file")));
      v.set("uri", jsonschema::Value(p.FileURI));
      break;
  }
  if (!p.Meta.empty()) {
    auto m = jsonschema::Value::object();
    for (const auto& kv : p.Meta) m.set(kv.first, kv.second);
    v.set("metadata", m);
  }
  return v;
}
inline jsonschema::Value PartsToValue(const std::vector<a2a::Part>& parts) {
  auto a = jsonschema::Value::array();
  for (const auto& p : parts) a.as_array().push_back(PartToValue(p));
  return a;
}
inline jsonschema::Value MessageToValue(const a2a::Message& m) {
  auto v = jsonschema::Value::object();
  v.set("kind", jsonschema::Value(std::string("message")));
  v.set("messageId", jsonschema::Value(m.ID));
  v.set("role", jsonschema::Value(std::string(m.Role == a2a::Role::User ? "user" : "agent")));
  v.set("parts", PartsToValue(m.Parts));
  if (!m.TaskID.empty()) v.set("taskId", jsonschema::Value(m.TaskID));
  if (!m.ContextID.empty()) v.set("contextId", jsonschema::Value(m.ContextID));
  return v;
}
inline jsonschema::Value EventToValue(const a2a::Event& e) {
  struct V {
    jsonschema::Value operator()(const a2a::Message& m) const { return MessageToValue(m); }
    jsonschema::Value operator()(const a2a::Task& t) const {
      auto v = jsonschema::Value::object();
      v.set("kind", jsonschema::Value(std::string("task")));
      v.set("id", jsonschema::Value(t.ID));
      v.set("state", jsonschema::Value(std::string(a2a::ToString(t.Status.State))));
      return v;
    }
    jsonschema::Value operator()(const a2a::TaskStatusUpdateEvent& s) const {
      auto v = jsonschema::Value::object();
      v.set("kind", jsonschema::Value(std::string("status-update")));
      v.set("taskId", jsonschema::Value(s.TaskID));
      v.set("state", jsonschema::Value(std::string(a2a::ToString(s.Status.State))));
      v.set("final", jsonschema::Value(s.Final));
      return v;
    }
    jsonschema::Value operator()(const a2a::TaskArtifactUpdateEvent& a) const {
      auto v = jsonschema::Value::object();
      v.set("kind", jsonschema::Value(std::string("artifact-update")));
      v.set("taskId", jsonschema::Value(a.TaskID));
      v.set("artifactId", jsonschema::Value(a.Artifact.ID));
      v.set("parts", PartsToValue(a.Artifact.Parts));
      v.set("append", jsonschema::Value(a.Append));
      v.set("lastChunk", jsonschema::Value(a.LastChunk));
      return v;
    }
  };
  return std::visit(V{}, e);
}

namespace detail {
inline const jsonschema::Value* MetaGet(const a2a::Metadata& m, const char* k) {
  auto it = m.find(k);
  return it == m.end() ? nullptr : &it->second;
}
inline bool MetaTrue(const a2a::Metadata& m, const char* k) {
  const auto* v = MetaGet(m, k);
  return v && v->is_bool() && v->as_bool();
}
}  // namespace detail

class A2AAgentRunProcessor {
 public:
  struct Config {
    std::string AgentName;
    std::string InvocationID;
    std::string Branch;
    std::vector<BeforeA2ARequestCallback> Before;
    std::vector<AfterA2ARequestCallback> After;
    adka2a::A2APartConverter PartConverter;
  };

  A2AAgentRunProcessor(Config cfg, a2a::MessageSendParams request) : cfg_(std::move(cfg)), req_(std::move(request)) {}

  a2a::MessageSendParams& Request() { return req_; }

  // runBeforeA2ARequestCallbacks: in order; the first non-nil event or error
  // stops the chain and replaces the A2A call.
  std::pair<SessionEventPtr, Err> RunBefore(Context& ctx) {
    for (const auto& cb : cfg_.Before) {
      if (!cb) continue;
      auto r = cb(ctx, &req_);
      if (r.first || r.second) return {ToSession(r.first), r.second};
    }
    return {nullptr, std::nullopt};
  }

  // runAfterA2ARequestCallbacks: skipped when resp and err are both nil; in
  // order, the first non-nil event or error overrides.
  std::pair<SessionEventPtr, Err> RunAfter(Context& ctx, const SessionEventPtr& resp, const Err& err) {
    if (!resp && !err) return {nullptr, std::nullopt};
    auto asEvent = resp ? ToAdk(resp) : nullptr;
    for (const auto& cb : cfg_.After) {
      if (!cb) continue;
      auto r = cb(ctx, req_, asEvent, err);
      if (r.first || r.second) return {ToSession(r.first), r.second};
    }
    return {nullptr, std::nullopt};
  }

  // convertToSessionEvent: an A2A error or a failed conversion becomes an
  // error event (and a nil error); a success gets its custom metadata.
  std::pair<SessionEventPtr, Err> ConvertToSessionEvent(const std::shared_ptr<a2a::Event>& ev, const Err& a2aErr) {
    if (a2aErr) return {ErrorEvent(a2aErr->msg), std::nullopt};
    auto conv = ToSessionEvent(ev);
    if (!conv.ok()) return {ErrorEvent("failed to convert a2aEvent: " + conv.error()->msg), std::nullopt};
    auto se = conv.value();
    UpdateCustomMetadata(se, ev.get());
    return {se, std::nullopt};
  }

  // aggregatePartial: what to emit for one converted A2A event.
  std::vector<SessionEventPtr> AggregatePartial(const a2a::Event& a2aEv, const SessionEventPtr& ev) {
    if (!ev) return {};
    if (auto* au = std::get_if<a2a::TaskArtifactUpdateEvent>(&a2aEv)) {
      if (detail::MetaTrue(au->Meta, kMetaPartial)) return {ev};  // legacy ADK partials pass through
      const std::string& id = au->Artifact.ID;
      if (!au->Append) {
        Remove(id);
        if (au->LastChunk) {
          ev->Partial = false;
          return {ev};
        }
      }
      Accumulate(id, *ev);
      ev->Partial = true;
      return {ev};
    }
    if (std::holds_alternative<a2a::Task>(a2aEv)) {
      Reset();
      return {ev};
    }
    if (auto* su = std::get_if<a2a::TaskStatusUpdateEvent>(&a2aEv)) {
      if (su->Final || a2a::EndsTurn(su->Status.State)) {
        std::vector<SessionEventPtr> out;
        for (const auto& id : order_) out.push_back(Flush(aggs_[id]));
        Reset();
        out.push_back(ev);
        return out;
      }
    }
    return {ev};
  }

  // The number of artifacts being aggregated, and their last-updated order.
  const std::vector<std::string>& AggregationOrder() const noexcept { return order_; }

  // updateCustomMetadata: the request only on the final (TurnComplete) event;
  // the response whenever non-nil; "<key>_codec_error" on a codec failure.
  void UpdateCustomMetadata(const SessionEventPtr& se, const a2a::Event* response) {
    if (!se) return;
    if (se->TurnComplete) Store(se->CustomMetadata, kMetaRequest, MessageToValue(req_.Message));
    if (response) Store(se->CustomMetadata, kMetaResponse, EventToValue(*response));
  }

  // The session event an A2A event converts to.
  Result<SessionEventPtr> ToSessionEvent(const std::shared_ptr<a2a::Event>& ev) const {
    if (!ev) return Result<SessionEventPtr>::Fail(GoError{"nil event"});
    auto se = NewSessionEvent();
    se->Content = std::make_shared<genai::PartsContent>();
    se->Content->Role = "model";
    auto addParts = [&](const std::vector<a2a::Part>& ps) {
      for (const auto& p : ps) {
        auto g = cfg_.PartConverter ? cfg_.PartConverter(p) : adka2a::ToGenAIPart(p);
        if (g) se->Content->Parts.push_back(g);
      }
    };
    auto addMeta = [&](const a2a::Metadata& m) {
      if (auto* v = detail::MetaGet(m, kMetaCitation)) se->CitationMetadata = *v;
      if (auto* v = detail::MetaGet(m, kMetaGrounding)) se->GroundingMetadata = *v;
      if (auto* v = detail::MetaGet(m, kMetaUsage)) se->UsageMetadata = *v;
      if (auto* v = detail::MetaGet(m, kMetaCustom); v && v->is_object())
        for (const auto& kv : v->as_object()) se->CustomMetadata[kv.first] = kv.second;
    };
    auto failed = [&](const a2a::TaskStatus& st) {
      if (st.State != a2a::TaskState::Failed) return;
      se->ErrorCode = "A2A_TASK_FAILED";
      se->ErrorMessage = "remote task failed";
      if (st.Message)
        for (const auto& p : st.Message->Parts)
          if (p.kind == a2a::Part::Kind::Text && !p.Text.empty()) se->ErrorMessage = p.Text;
    };
    if (auto* m = std::get_if<a2a::Message>(ev.get())) {
      addParts(m->Parts);
      addMeta(m->Meta);
      se->TurnComplete = true;
    } else if (auto* t = std::get_if<a2a::Task>(ev.get())) {
      for (const auto& a : t->Artifacts) addParts(a.Parts);
      if (t->Status.Message) addParts(t->Status.Message->Parts);
      addMeta(t->Meta);
      se->TurnComplete = a2a::EndsTurn(t->Status.State);
      failed(t->Status);
      AddLongRunning(*se, t->Status.State);
    } else if (auto* s = std::get_if<a2a::TaskStatusUpdateEvent>(ev.get())) {
      if (s->Status.Message) addParts(s->Status.Message->Parts);
      addMeta(s->Meta);
      se->TurnComplete = s->Final || a2a::EndsTurn(s->Status.State);
      failed(s->Status);
      AddLongRunning(*se, s->Status.State);
    } else if (auto* a = std::get_if<a2a::TaskArtifactUpdateEvent>(ev.get())) {
      addParts(a->Artifact.Parts);
      addMeta(a->Artifact.Meta);
      addMeta(a->Meta);
      se->Partial = detail::MetaTrue(a->Meta, kMetaPartial);
    }
    return Result<SessionEventPtr>::Ok(se);
  }

  SessionEventPtr ErrorEvent(const std::string& msg) const {
    auto se = NewSessionEvent();
    se->ErrorCode = "A2A_ERROR";
    se->ErrorMessage = msg;
    se->TurnComplete = true;
    return se;
  }

  // The adk.Event a session event is delivered as.
  std::shared_ptr<Event> AsAdkEvent(const SessionEventPtr& se) const { return se ? ToAdk(se) : nullptr; }

 private:
  struct Agg {
    std::vector<std::shared_ptr<genai::Part>> parts;
    jsonschema::Value citation, grounding, usage;
    a2a::Metadata custom;
  };

  SessionEventPtr NewSessionEvent() const {
    auto se = std::make_shared<SessionEvent>();
    se->Author = cfg_.AgentName;
    se->InvocationID = cfg_.InvocationID;
    se->Branch = cfg_.Branch;
    return se;
  }
  // Input-required: the function calls of the event are long-running.
  static void AddLongRunning(SessionEvent& se, a2a::TaskState st) {
    if (st != a2a::TaskState::InputRequired || !se.Content) return;
    for (const auto& p : se.Content->Parts)
      if (p && p->FunctionCall && !p->FunctionCall->ID.empty()) se.LongRunningToolIDs.push_back(p->FunctionCall->ID);
  }
  void Remove(const std::string& id) {
    aggs_.erase(id);
    order_.erase(std::remove(order_.begin(), order_.end(), id), order_.end());
  }
  void Reset() {
    aggs_.clear();
    order_.clear();
  }
  void Accumulate(const std::string& id, const SessionEvent& ev) {
    Agg& a = aggs_[id];
    if (ev.Content)
      for (const auto& p : ev.Content->Parts) a.parts.push_back(p);  // parts are appended
    if (!ev.CitationMetadata.is_null()) a.citation = ev.CitationMetadata;     // last wins
    if (!ev.GroundingMetadata.is_null()) a.grounding = ev.GroundingMetadata;  // last wins
    if (!ev.UsageMetadata.is_null()) a.usage = ev.UsageMetadata;              // cumulative: last is the total
    for (const auto& kv : ev.CustomMetadata) a.custom[kv.first] = kv.second;  // maps.Copy
    order_.erase(std::remove(order_.begin(), order_.end(), id), order_.end());
    order_.push_back(id);
  }
  SessionEventPtr Flush(const Agg& a) const {
    auto se = NewSessionEvent();
    se->Content = std::make_shared<genai::PartsContent>();
    se->Content->Role = "model";
    se->Content->Parts = a.parts;
    se->CitationMetadata = a.citation;
    se->GroundingMetadata = a.grounding;
    se->UsageMetadata = a.usage;
    se->CustomMetadata = a.custom;
    return se;
  }
  static void Store(a2a::Metadata& m, const std::string& key, const jsonschema::Value& v) {
    if (detail::Encodable(v)) {
      m[key] = v;
    } else {
      m[key + "_codec_error"] = jsonschema::Value(std::string("json: unsupported value"));
    }
  }
  std::shared_ptr<Event> ToAdk(const SessionEventPtr& se) const {
    auto e = std::make_shared<Event>();
    e->ID = se->ID;
    e->InvocationID = se->InvocationID;
    e->Author = se->Author;
    e->Branch = se->Branch;
    e->Actions = se->Actions;
    e->LongRunningToolIDs = se->LongRunningToolIDs;
    e->LLMResponse = std::make_shared<LLMResponse>();
    e->LLMResponse->Partial = se->Partial;
    e->LLMResponse->TurnComplete = se->TurnComplete;
    e->LLMResponse->ErrorMessage = se->ErrorMessage;
    e->LLMResponse->ErrorCode = se->ErrorCode.empty() ? 0 : 1;
    if (se->Content) {
      e->LLMResponse->Content = std::make_shared<genai::Content>();
      e->LLMResponse->Content->role = se->Content->Role;
      for (const auto& p : se->Content->Parts)
        if (p && !p->Text.empty()) e->LLMResponse->Content->parts.push_back(p->Text);
    }
    return e;
  }
  SessionEventPtr ToSession(const std::shared_ptr<Event>& e) const {
    if (!e) return nullptr;
    auto se = NewSessionEvent();
    if (!e->Author.empty()) se->Author = e->Author;
    se->Actions = e->Actions;
    se->LongRunningToolIDs = e->LongRunningToolIDs;
    if (e->LLMResponse) {
      se->Partial = e->LLMResponse->Partial;
      se->TurnComplete = e->LLMResponse->TurnComplete;
      se->ErrorMessage = e->LLMResponse->ErrorMessage;
      if (e->LLMResponse->ErrorCode) se->ErrorCode = std::to_string(e->LLMResponse->ErrorCode);
      if (e->LLMResponse->Content) {
        se->Content = std::make_shared<genai::PartsContent>();
        se->Content->Role = e->LLMResponse->Content->role;
        for (const auto& t : e->LLMResponse->Content->parts) se->Content->Parts.push_back(genai::Part::NewText(t));
      }
    }
    return se;
  }

  Config cfg_;
  a2a::MessageSendParams req_;
  std::map<std::string, Agg> aggs_;
  std::vector<std::string> order_;
};


}  // namespace remoteagent
}  // namespace adk
}  // namespace moonds
