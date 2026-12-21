#include <any>
#include <string>
#include "moonds/adk/inmemory_session.h"
#include "check.h"
using namespace moonds::adk;

// A store that records the exact request it receives and returns a set error.
struct RecordingStore : SessionService {
  SessionAppendEventRequest last;
  int calls = 0;
  Err next;
  Result<std::shared_ptr<Session>> Create(Context&, const SessionCreateRequest&) override {
    return Result<std::shared_ptr<Session>>::Fail(moonds::GoError{"n/a"});
  }
  Result<std::shared_ptr<Session>> Get(Context&, const SessionGetRequest&) override {
    return Result<std::shared_ptr<Session>>::Fail(moonds::GoError{"n/a"});
  }
  Result<std::vector<std::shared_ptr<Session>>> List(Context&, const SessionListRequest&) override {
    return Result<std::vector<std::shared_ptr<Session>>>::Ok({});
  }
  Err Delete(Context&, const SessionDeleteRequest&) override { return std::nullopt; }
  Err AppendEvent(Context&, const SessionAppendEventRequest& r) override {
    ++calls;
    last = r;
    return next;
  }
};

static Time T(int s) { return Time(std::chrono::seconds(s)); }

int main() {
  Context ctx;
  // Session.AppendEvent delegates exactly and passes the error unchanged.
  RecordingStore st;
  Session s("s1", "app", "u", &st);
  auto ev = NewEvent("inv");
  CHECK(!s.AppendEvent(ctx, ev));
  CHECK(st.calls == 1 && st.last.Session == &s && st.last.Event == ev);
  CHECK(st.last.Key() == std::make_tuple(std::string("app"), std::string("u"), std::string("s1")));
  st.next = MakeErr("disk full");
  auto err = s.AppendEvent(ctx, ev);
  CHECK(err && err->msg == "disk full");
  Session orphan;
  CHECK_PANICS(orphan.AppendEvent(ctx, ev), "session: nil store");
  // CreateRequest rules.
  CHECK(!SessionCreateRequest{"", "u", "", std::nullopt}.Valid());
  CHECK(!SessionCreateRequest{"a", "", "", std::nullopt}.Valid());
  CHECK(SessionCreateRequest{"a", "u", "", std::nullopt}.Valid());
  CHECK(SessionCreateRequest{"a", "u", "", std::nullopt}.ResolveID("fresh") == "fresh");
  CHECK(SessionCreateRequest{"a", "u", "mine", std::nullopt}.ResolveID("fresh") == "mine");
  CHECK(SessionCreateRequest{"a", "u", "", std::nullopt}.InitialState().empty());
  SessionCreateRequest withState{"a", "u", "", std::map<std::string, std::any>{{"k", 1}}};
  CHECK(withState.InitialState().size() == 1);
  // GetRequest Select.
  std::vector<std::shared_ptr<Event>> evs;
  for (int i = 1; i <= 5; ++i) {
    auto e = std::make_shared<Event>();
    e->Time = T(i * 10);
    evs.push_back(e);
  }
  SessionGetRequest g{"a", "u", "s", 0, {}};
  CHECK(g.Select(evs) == evs);
  g.NumRecentEvents = 2;
  auto last2 = g.Select(evs);
  CHECK(last2.size() == 2 && last2[0] == evs[3] && last2[1] == evs[4]);
  g.NumRecentEvents = 0;
  g.After = T(25);
  auto after = g.Select(evs);
  CHECK(after.size() == 3);
  for (auto& e : after) CHECK(e->Time >= g.After);
  g.NumRecentEvents = 10;
  CHECK(g.Select(evs).size() == 3);
  // InMemory service: create/get/list/delete/append.
  CounterUuidSource ids;
  InMemorySessionService mem(ids);
  auto c1 = mem.Create(ctx, withState);
  CHECK(c1.ok() && c1.value()->ID.size() == 36 && c1.value()->store() == &mem);
  CHECK(!mem.Create(ctx, SessionCreateRequest{"", "u", "", std::nullopt}).ok());
  auto c2 = mem.Create(ctx, SessionCreateRequest{"a", "u", "named", std::nullopt});
  CHECK(c2.ok() && c2.value()->ID == "named");
  CHECK(!mem.Create(ctx, SessionCreateRequest{"a", "u", "named", std::nullopt}).ok());
  CHECK(mem.Create(ctx, SessionCreateRequest{"a", "other", "", std::nullopt}).ok());
  CHECK(mem.Create(ctx, SessionCreateRequest{"b", "u", "", std::nullopt}).ok());
  auto got = mem.Get(ctx, SessionGetRequest{"a", "u", "named", 0, {}});
  CHECK(got.ok() && got.value() == c2.value());
  CHECK(!mem.Get(ctx, SessionGetRequest{"a", "u", "missing", 0, {}}).ok());
  auto ls = mem.List(ctx, SessionListRequest{"a", "u"});
  CHECK(ls.ok() && ls.value().size() == 2);
  for (auto& x : ls.value()) CHECK(x->AppName == "a" && x->UserID == "u");
  // Append via the Session applies the action's delta.
  auto e = NewEvent("inv");
  EventAction act;
  act.StateDelta = {{"k", std::any(2)}, {"n", std::any(7)}};
  e->Actions.push_back(act);
  CHECK(!c1.value()->AppendEvent(ctx, e));
  auto& sid = c1.value()->ID;
  CHECK(mem.Events("a", "u", sid).size() == 1);
  auto state = mem.State("a", "u", sid);
  CHECK(std::any_cast<int>(*state.Get("k")) == 2 && std::any_cast<int>(*state.Get("n")) == 7);
  // Delete by unique key.
  SessionDeleteRequest del{"a", "u", "named"};
  CHECK(del.Matches(*c2.value()) && !del.Matches(*c1.value()));
  CHECK(!mem.Delete(ctx, del));
  CHECK(!mem.Delete(ctx, del).has_value());  // already gone: no-op success
  CHECK(mem.List(ctx, SessionListRequest{"a", "u"}).value().size() == 1);
  Context dead{true};
  CHECK(!mem.Create(dead, withState).ok() && mem.AppendEvent(dead, {c1.value().get(), e}).has_value());
  CHECK_EXIT("adk_session_test");
}
