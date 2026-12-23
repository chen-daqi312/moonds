// A2ARunProcessor (agent/remoteagent/v2/a2a_agent_run_processor.go).
#include "moonds/adk/remoteagent/run_processor.h"

#include <limits>

#include "check.h"

using namespace moonds;
using namespace moonds::adk;
using namespace moonds::adk::remoteagent;

static std::shared_ptr<a2a::Event> Art(std::string id, std::string text, bool append, bool last,
                                       a2a::Metadata meta = {}) {
  a2a::TaskArtifactUpdateEvent u;
  u.TaskID = "t";
  u.Artifact.ID = std::move(id);
  u.Artifact.Parts = {a2a::Part::TextPart(std::move(text))};
  u.Artifact.Meta = std::move(meta);
  u.Append = append;
  u.LastChunk = last;
  return std::make_shared<a2a::Event>(u);
}
static std::shared_ptr<a2a::Event> Status(a2a::TaskState s, bool final) {
  a2a::TaskStatusUpdateEvent u;
  u.TaskID = "t";
  u.Status.State = s;
  u.Final = final;
  return std::make_shared<a2a::Event>(u);
}

int main() {
  Context ctx;
  a2a::MessageSendParams req;
  req.Message.ID = "m1";
  req.Message.Parts = {a2a::Part::TextPart("hi")};
  A2AAgentRunProcessor proc({"remote", "inv", "root", {}, {}, nullptr}, req);
  auto step = [&](const std::shared_ptr<a2a::Event>& a) {
    auto conv = proc.ConvertToSessionEvent(a, std::nullopt);
    return proc.AggregatePartial(*a, conv.first);
  };
  // Append events accumulate; parts appended; citation/usage last wins; meta merged.
  a2a::Metadata m1{{kMetaCitation, jsonschema::Value(std::string("c1"))},
                   {kMetaUsage, jsonschema::Value(static_cast<int64_t>(5))},
                   {kMetaCustom, jsonschema::MustParse("{\"a\":1}")}};
  a2a::Metadata m2{{kMetaCitation, jsonschema::Value(std::string("c2"))},
                   {kMetaUsage, jsonschema::Value(static_cast<int64_t>(9))},
                   {kMetaCustom, jsonschema::MustParse("{\"b\":2}")}};
  auto e1 = step(Art("x", "Hel", true, false, m1));
  CHECK(e1.size() == 1 && e1[0]->Partial);
  step(Art("y", "other", true, false));
  step(Art("x", "lo", true, false, m2));
  CHECK((proc.AggregationOrder() == std::vector<std::string>{"y", "x"}));
  // Terminal status: aggregated events first, then the final one.
  auto fin = step(Status(a2a::TaskState::Completed, true));
  CHECK(fin.size() == 3);
  CHECK(fin[0]->Content->Parts.size() == 1 && fin[0]->Content->Parts[0]->Text == "other");
  CHECK(fin[1]->Content->Parts.size() == 2 && fin[1]->Content->Parts[1]->Text == "lo" && !fin[1]->Partial);
  CHECK(fin[1]->CitationMetadata.as_string() == "c2");
  CHECK(fin[1]->UsageMetadata.as_number() == 9);
  CHECK(fin[1]->CustomMetadata.count("a") && fin[1]->CustomMetadata.count("b"));
  CHECK(fin[2]->TurnComplete);
  CHECK(proc.AggregationOrder().empty());
  // Legacy partial flag passes through, not aggregated.
  auto leg = step(Art("z", "p", true, false, {}));
  (void)leg;
  a2a::TaskArtifactUpdateEvent lp;
  lp.Artifact.ID = "q";
  lp.Meta[kMetaPartial] = jsonschema::Value(true);
  auto lpe = std::make_shared<a2a::Event>(lp);
  auto lpo = step(lpe);
  CHECK(lpo.size() == 1 && lpo[0]->Partial);
  CHECK((proc.AggregationOrder() == std::vector<std::string>{"z"}));
  // Task snapshot resets aggregation.
  a2a::Task task;
  task.Status.State = a2a::TaskState::Working;
  step(std::make_shared<a2a::Event>(task));
  CHECK(proc.AggregationOrder().empty());
  // Non-append resets that artifact; non-append + LastChunk → non-partial now.
  step(Art("w", "a", true, false));
  auto na = step(Art("w", "whole", false, true));
  CHECK(na.size() == 1 && !na[0]->Partial);
  CHECK(proc.AggregationOrder().empty());
  // convertToSessionEvent: errors become error events, nil error.
  auto ee = proc.ConvertToSessionEvent(nullptr, GoError{"down"});
  CHECK(ee.first && ee.first->ErrorMessage == "down" && !ee.second);
  auto ce = proc.ConvertToSessionEvent(nullptr, std::nullopt);
  CHECK(ce.first && ce.first->ErrorMessage.rfind("failed to convert a2aEvent", 0) == 0 && !ce.second);
  // updateCustomMetadata: request only on final; response when non-nil.
  auto mid = proc.ConvertToSessionEvent(Art("k", "x", true, false), std::nullopt).first;
  CHECK(!mid->CustomMetadata.count(kMetaRequest) && mid->CustomMetadata.count(kMetaResponse));
  auto last = proc.ConvertToSessionEvent(Status(a2a::TaskState::Completed, true), std::nullopt).first;
  CHECK(last->CustomMetadata.count(kMetaRequest) == 1);
  a2a::MessageSendParams badReq;
  badReq.Message.Parts = {a2a::Part::DataPart(jsonschema::Value(std::numeric_limits<double>::infinity()))};
  A2AAgentRunProcessor bad({"remote", "", "", {}, {}, nullptr}, badReq);
  auto be = bad.ConvertToSessionEvent(Status(a2a::TaskState::Completed, true), std::nullopt).first;
  CHECK(be->CustomMetadata.count(std::string(kMetaRequest) + "_codec_error") == 1);
  // Before callbacks: first non-nil wins.
  int calls = 0;
  BeforeA2ARequestCallback nil = [&](Context&, a2a::MessageSendParams*) {
    ++calls;
    return std::pair<std::shared_ptr<Event>, Err>{nullptr, std::nullopt};
  };
  BeforeA2ARequestCallback stop = [&](Context&, a2a::MessageSendParams*) {
    ++calls;
    auto e = std::make_shared<Event>();
    e->Author = "cb";
    return std::pair<std::shared_ptr<Event>, Err>{e, std::nullopt};
  };
  A2AAgentRunProcessor cbp({"remote", "", "", {nil, stop, nil}, {}, nullptr}, req);
  auto br = cbp.RunBefore(ctx);
  CHECK(br.first && br.first->Author == "cb" && calls == 2);
  A2AAgentRunProcessor allNil({"remote", "", "", {nil}, {}, nullptr}, req);
  CHECK(!allNil.RunBefore(ctx).first);
  // After callbacks: skipped on (nil, nil); first non-nil wins.
  int after = 0;
  AfterA2ARequestCallback ac = [&](Context&, const a2a::MessageSendParams&, const std::shared_ptr<Event>&, const Err&) {
    ++after;
    return std::pair<std::shared_ptr<Event>, Err>{nullptr, GoError{"override"}};
  };
  A2AAgentRunProcessor ap({"remote", "", "", {}, {ac, ac}, nullptr}, req);
  CHECK(!ap.RunAfter(ctx, nullptr, std::nullopt).second && after == 0);
  auto ar = ap.RunAfter(ctx, ee.first, std::nullopt);
  CHECK(ar.second && ar.second->msg == "override" && after == 1);
  CHECK_EXIT("adk_a2a_run_processor_test");
}
