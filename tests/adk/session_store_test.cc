// Unit ub30ffd1448, module SessionStore (session.go): one group per sentence
// of the module's "Source semantics", checked against the in-memory store.
#include <chrono>
#include <string>
#include "check.h"
#include "moonds/adk/inmemory_session.h"
using namespace moonds::adk;

// A store that records the request it receives (delegation check).
struct RecordingStore : SessionService {
  SessionAppendEventRequest last;
  int calls = 0;
  Err reply;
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
    return reply;
  }
};

static Time T(int s) { return Time(std::chrono::seconds(s)); }

int main() {
  Context ctx{false};
  // 1. Session.AppendEvent is exactly store.AppendEvent(ctx, {Session: s, Event: ev}).
  {
    RecordingStore a, b;
    Session s("s1", "app", "u", &a);
    auto ev = std::make_shared<Event>();
    CHECK(!s.AppendEvent(ctx, ev));
    CHECK(a.calls == 1 && b.calls == 0 && a.last.Session == &s && a.last.Event == ev);
    a.reply = MakeErr("store full");
    CHECK(s.AppendEvent(ctx, ev) == MakeErr("store full"));
    Session orphan;
    CHECK_PANICS(orphan.AppendEvent(ctx, ev), "session: nil store");
  }
  // 2. Create: requires AppName and UserID; fresh id when unset; initial state.
  {
    CounterUuidSource ids(100), ref(100);
    InMemorySessionService mem(ids);
    CHECK(!mem.Create(ctx, {"", "u", "", std::nullopt}).ok());
    CHECK(!mem.Create(ctx, {"app", "", "", std::nullopt}).ok());
    CHECK(mem.List(ctx, {"app", "u"}).value().empty());
    auto c = mem.Create(ctx, {"app", "u", "", std::map<std::string, std::any>{{"lang", std::any(std::string("zh"))}}});
    CHECK(c.ok());
    std::string fresh = ref.NewString();
    ref.NewString();
    ref.NewString();
    CHECK(c.value()->ID == fresh && c.value()->AppName == "app" && c.value()->UserID == "u");
    CHECK(std::any_cast<std::string>(*mem.State("app", "u", fresh).Get("lang")) == "zh");
    CHECK(mem.Events("app", "u", fresh).empty());
    auto named = mem.Create(ctx, {"app", "u", "named", std::nullopt});
    CHECK(named.ok() && named.value()->ID == "named");
    auto dup = mem.Create(ctx, {"app", "u", "named", std::nullopt});
    CHECK(!dup.ok() && mem.List(ctx, {"app", "u"}).value().size() == 2);
    CHECK(c.value()->store() == &mem);
  }
  // 3. Get / NumRecentEvents / After (inclusive) / List scope.
  {
    CounterUuidSource ids;
    InMemorySessionService mem(ids);
    auto s = mem.Create(ctx, {"app", "u", "s", std::nullopt}).value();
    for (int i = 1; i <= 5; ++i) {
      auto e = std::make_shared<Event>();
      e->Time = T(i * 10);
      e->ID = "e" + std::to_string(i);
      CHECK(!s->AppendEvent(ctx, e));
    }
    auto all = mem.GetWithEvents(ctx, {"app", "u", "s", 0, {}});
    CHECK(all.ok() && all.value().first == s && all.value().second.size() == 5);
    auto last2 = mem.GetWithEvents(ctx, {"app", "u", "s", 2, {}}).value().second;
    CHECK(last2.size() == 2 && last2[0]->ID == "e4" && last2[1]->ID == "e5");
    auto after = mem.GetWithEvents(ctx, {"app", "u", "s", 0, T(30)}).value().second;
    CHECK(after.size() == 3 && after[0]->ID == "e3");  // inclusive bound
    for (auto& e : after) CHECK(e->Time >= T(30));
    auto both = mem.GetWithEvents(ctx, {"app", "u", "s", 1, T(30)}).value().second;
    CHECK(both.size() == 1 && both[0]->ID == "e5");
    CHECK(!mem.GetWithEvents(ctx, {"app", "u", "missing", 0, {}}).ok());
    CHECK(!mem.Get(ctx, {"app", "other", "s", 0, {}}).ok());
    mem.Create(ctx, {"app", "v", "s", std::nullopt});
    mem.Create(ctx, {"other", "u", "t", std::nullopt});
    auto mine = mem.List(ctx, {"app", "u"}).value();
    CHECK(mine.size() == 1 && mine[0] == s);
    auto vs = mem.List(ctx, {"app", "v"}).value();
    CHECK(vs.size() == 1);
    for (auto& x : vs) CHECK(x->AppName == "app" && x->UserID == "v");
    // Appending to an unknown session fails and changes nothing.
    Session ghost("ghost", "app", "u", &mem);
    CHECK(ghost.AppendEvent(ctx, std::make_shared<Event>()).has_value());
    CHECK(mem.Events("app", "u", "s").size() == 5);
  }
  // 4. Delete removes exactly one session.
  {
    CounterUuidSource ids;
    InMemorySessionService mem(ids);
    mem.Create(ctx, {"app", "u", "a", std::nullopt});
    mem.Create(ctx, {"app", "u", "b", std::nullopt});
    mem.Create(ctx, {"app", "w", "a", std::nullopt});
    CHECK(!mem.Delete(ctx, {"app", "u", "a"}));
    CHECK(!mem.Get(ctx, {"app", "u", "a", 0, {}}).ok());
    CHECK(mem.Get(ctx, {"app", "u", "b", 0, {}}).ok() && mem.Get(ctx, {"app", "w", "a", 0, {}}).ok());
    CHECK(!mem.Delete(ctx, {"app", "u", "a"}));  // missing: no-op success
    CHECK(mem.List(ctx, {"app", "u"}).value().size() == 1);
  }
  CHECK_EXIT("adk_session_store_test");
}
