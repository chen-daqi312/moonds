// RemoteAgentUtils (agent/remoteagent/v2/utils.go): one group per sentence.
#include "moonds/adk/remoteagent/utils.h"

#include <limits>

#include "check.h"

using namespace moonds;
using namespace moonds::adk;
using namespace moonds::adk::remoteagent;

static SessionEventPtr Ev(std::string author, std::string scope, std::vector<std::shared_ptr<genai::Part>> parts) {
  auto e = std::make_shared<SessionEvent>();
  e->Author = std::move(author);
  e->IsolationScope = std::move(scope);
  e->Content = std::make_shared<genai::PartsContent>();
  e->Content->Parts = std::move(parts);
  return e;
}
static std::shared_ptr<genai::Part> FC(std::string id, std::string name) {
  auto p = std::make_shared<genai::Part>();
  p->FunctionCall = std::make_shared<genai::FunctionCallPart>();
  p->FunctionCall->ID = std::move(id);
  p->FunctionCall->Name = std::move(name);
  return p;
}
static std::shared_ptr<genai::Part> FR(std::string id, std::string name) {
  auto p = std::make_shared<genai::Part>();
  p->FunctionResponse = std::make_shared<genai::FunctionResponsePart>();
  p->FunctionResponse->ID = std::move(id);
  p->FunctionResponse->Name = std::move(name);
  p->FunctionResponse->Response.set("ok", jsonschema::Value(std::string("<a&b>")));
  return p;
}

int main() {
  auto call = Ev("remote", "s", {FC("c1", "ask")});
  auto other = Ev("remote", "t", {FC("c1", "ask")});
  auto resp = Ev("user", "s", {FR("c1", "ask")});
  Events evs{call, other, resp};
  // getUserFunctionCallAt.
  CHECK(GetUserFunctionCallAt(evs, 9, "remote", "s") == nullptr);
  CHECK(GetUserFunctionCallAt(evs, 0, "remote", "s") == nullptr);  // author != user
  CHECK(GetUserFunctionCallAt({Ev("user", "s", {genai::Part::NewText("hi")})}, 0, "", "s") == nullptr);
  CHECK(GetUserFunctionCallAt(evs, 2, "remote", "s") == call);
  CHECK(GetUserFunctionCallAt(evs, 2, "", "s") == call);
  CHECK(GetUserFunctionCallAt(evs, 2, "someone", "s") == nullptr);
  // isFunctionCallEvent.
  CHECK(!IsFunctionCallEvent(nullptr, "c1", ""));
  CHECK(!IsFunctionCallEvent(std::make_shared<SessionEvent>(), "c1", ""));
  CHECK(!IsFunctionCallEvent(call, "", ""));
  CHECK(IsFunctionCallEvent(call, "c1", ""));
  CHECK(!IsFunctionCallEvent(call, "c1", "x"));
  CHECK(!IsFunctionCallEvent(call, "c2", "remote"));
  // collectRemoteFunctionCallIDs.
  auto both = Ev("remote", "s", {FC("c2", "a"), FC("", "b")});
  auto ids = CollectRemoteFunctionCallIDs({call, other, both, Ev("x", "s", {FC("c9", "z")})}, "remote", "s");
  CHECK((ids == std::set<std::string>{"c1", "c2"}));
  CHECK(CollectRemoteFunctionCallIDs({call, Ev("x", "s", {FC("c9", "z")})}, "", "s").count("c9") == 1);
  // marshalFunctionResponseJSON.
  auto v = jsonschema::Value::object();
  v.set("html", jsonschema::Value(std::string("<a&b>")));
  CHECK(MarshalFunctionResponseJSON(v) == "{\"html\":\"<a&b>\"}");
  auto nan = jsonschema::Value::object();
  nan.set("x", jsonschema::Value(std::numeric_limits<double>::quiet_NaN()));
  CHECK(MarshalFunctionResponseJSON(nan) == "<unserializable>");
  // unmatchedFunctionResponseText.
  genai::FunctionResponsePart fr;
  CHECK(UnmatchedFunctionResponseText(fr) == "Tool <unnamed> returned: {}");
  // getFunctionResponseCallID: the first FR part.
  CHECK(GetFunctionResponseCallID(Ev("user", "s", {FR("a", ""), FR("b", "")})).first == "a");
  CHECK(!GetFunctionResponseCallID(call).second);
  // hasIsolationScopeHistory.
  CHECK(HasIsolationScopeHistory(evs, "t"));
  CHECK(!HasIsolationScopeHistory(evs, "u"));
  // presentAsUserMessage.
  auto th = genai::Part::NewText("hmm");
  th->Thought = true;
  auto pm = PresentAsUserMessage(Ev("bob", "s", {th, genai::Part::NewText("hello"), FC("c", "f"), FR("c", "f")}));
  CHECK(pm && pm->Role == "user" && pm->Parts.size() == 4);
  CHECK(pm->Parts[0]->Text == "For context:");
  CHECK(pm->Parts[1]->Text == "[bob] said: hello");
  CHECK(pm->Parts[2]->Text == "[bob] called tool f with parameters: {}");
  CHECK(pm->Parts[3]->Text == "[bob] f tool returned result: {\"ok\":\"<a&b>\"}");
  CHECK(PresentAsUserMessage(Ev("bob", "s", {th})) == nullptr);
  // toMissingRemoteSessionParts.
  Events hist{Ev("user", "s", {genai::Part::NewText("old")}), Ev("remote", "s", {genai::Part::NewText("r")}),
              Ev("user", "t", {genai::Part::NewText("other scope")}), Ev("bob", "s", {genai::Part::NewText("b")}),
              Ev("user", "s", {genai::Part::NewText("new")})};
  auto miss = ToMissingRemoteSessionParts(hist, "s", "remote");
  CHECK(miss.size() == 3 && miss[0]->Text == "For context:" && miss[1]->Text == "[bob] said: b" && miss[2]->Text == "new");
  auto raw = ToMissingRemoteSessionParts(hist, "s", "");
  CHECK(raw.size() == 4 && raw[0]->Text == "old" && raw[2]->Text == "b");
  // convertParts.
  auto parts = ConvertParts({nullptr, FR("zz", "t"), FR("c1", "t")}, std::set<std::string>{"c1"});
  CHECK(parts.size() == 2);
  CHECK(parts[0].kind == a2a::Part::Kind::Text && parts[0].Text.rfind("Tool t returned: ", 0) == 0);
  CHECK(parts[1].kind == a2a::Part::Kind::Data);
  CHECK(ConvertParts({FR("zz", "t")}, std::nullopt)[0].kind == a2a::Part::Kind::Data);
  auto dropped = ConvertParts({genai::Part::NewText("x")}, std::nullopt,
                              [](const genai::Part&) { return std::shared_ptr<a2a::Part>(); });
  CHECK(dropped.empty());
  // Round trip of the default converter.
  auto back = adka2a::ToGenAIPart(adka2a::ToA2APart(*FC("id7", "fn")));
  CHECK(back->FunctionCall && back->FunctionCall->ID == "id7" && back->FunctionCall->Name == "fn");
  CHECK(adka2a::ToGenAIPart(adka2a::ToA2APart(*th))->Thought);
  CHECK_EXIT("adk_remote_agent_utils_test");
}
