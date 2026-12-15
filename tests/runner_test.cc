// Tests for RunnerEntryPoint (runner.go): one block per theorem of the theory.
#include <cstdio>
#include <memory>
#include <string>
#include <vector>

#include "moonds/runner.h"

using namespace moonds;

static int failures = 0;
#define CHECK(cond)                                                                    \
  do {                                                                                 \
    if (!(cond)) {                                                                     \
      std::fprintf(stderr, "%s:%d: CHECK failed: %s\n", __FILE__, __LINE__, #cond);   \
      ++failures;                                                                      \
    }                                                                                  \
  } while (0)

using Pairs = std::vector<std::pair<const event::Event*, const Error*>>;

// Events owned by the run function's results; the stream yields pointers into them.
struct Stream {
  std::vector<event::Event> events;
  Error err{"boom"};
};

// A deterministic Run: the stream depends only on (user, session, message, config).
static agent::EventSeq DetRun(const std::string& u, const std::string& s,
                              std::shared_ptr<genai::Content> m,
                              std::shared_ptr<agent::RunConfig> c) {
  auto st = std::make_shared<Stream>();
  st->events.push_back({u + "/" + s, "user"});
  st->events.push_back({m ? m->parts.empty() ? "" : m->parts[0] : "<nil>", "model"});
  st->events.push_back({c ? c->StreamingMode.str() : "<nil>", "model"});
  return [st](const std::function<bool(const event::Event*, const Error*)>& yield) {
    if (!yield(&st->events[0], nullptr)) return;
    if (!yield(&st->events[1], nullptr)) return;
    if (!yield(nullptr, &st->err)) return;
    yield(&st->events[2], nullptr);
  };
}

static std::vector<std::string> Ids(const Pairs& p) {
  std::vector<std::string> out;
  for (auto& kv : p) out.push_back(kv.first ? kv.first->ID : "err:" + kv.second->msg);
  return out;
}
static std::vector<std::string> All(Runner& r, const std::string& u, const std::string& s,
                                    std::shared_ptr<genai::Content> m,
                                    std::shared_ptr<agent::RunConfig> c) {
  return Ids(iter::Deliver(r.Run(u, s, m, c), [](auto, auto) { return true; }));
}

int main() {
  // appName_mk / line_AppName: AppName returns the name the runner was built with.
  auto r = NewRunner("moonds-app", DetRun);
  CHECK(r->AppName() == "moonds-app");
  CHECK(NewRunner("", DetRun)->AppName().empty());

  // run_accepts_nil: nil newMessage and nil runConfig are accepted.
  CHECK((All(*r, "u", "s", nullptr, nullptr) ==
         std::vector<std::string>{"u/s", "<nil>", "err:boom", "<nil>"}));

  // run_congr / line_Run: equal arguments give the same stream.
  auto msg = std::make_shared<genai::Content>(genai::Content{"user", {"hi"}});
  auto msg2 = std::make_shared<genai::Content>(genai::Content{"user", {"hi"}});
  auto cfg = std::make_shared<agent::RunConfig>();
  cfg->StreamingMode = agent::StreamingModeSSE;
  CHECK(All(*r, "u", "s", msg, cfg) == All(*r, "u", "s", msg, cfg));
  CHECK(All(*r, "u", "s", msg, cfg) == All(*r, "u", "s", msg2, cfg));
  CHECK(All(*r, "u", "s", msg, cfg)[2] == "err:boom");
  CHECK(All(*r, "u", "s", msg, cfg)[3] == "sse");

  // runner_ext: same name and same Run make indistinguishable runners.
  auto r2 = NewRunner("moonds-app", DetRun);
  CHECK(r2->AppName() == r->AppName());
  CHECK(All(*r2, "a", "b", msg, nullptr) == All(*r, "a", "b", msg, nullptr));

  // sessionKey_injective: (userID, sessionID) keys distinct conversations.
  CHECK(MakeSessionKey("u", "s") == MakeSessionKey("u", "s"));
  CHECK(MakeSessionKey("u", "s") != MakeSessionKey("s", "u"));
  CHECK(MakeSessionKey("ab", "c") != MakeSessionKey("a", "bc"));
  CHECK(All(*r, "ab", "c", nullptr, nullptr)[0] == All(*r, "ab", "c", nullptr, nullptr)[0]);

  // deliver_all / run_delivers_all: a consumer that never stops gets everything.
  CHECK(All(*r, "u", "s", msg, cfg).size() == 4);

  // deliver_stop: stopping on a pair delivers it and nothing after it.
  for (std::size_t stop = 0; stop < 4; ++stop) {
    std::size_t seen = 0;
    // Keep the stream alive while its pointers are read (they borrow from it).
    agent::EventSeq seq = r->Run("u", "s", msg, cfg);
    auto got = iter::Deliver(seq, [&](auto, auto) { return seen++ != stop; });
    CHECK(got.size() == stop + 1);
    // deliver_prefix / run_delivers_prefix: what was received is a prefix, in order.
    auto all = All(*r, "u", "s", msg, cfg);
    auto ids = Ids(got);
    CHECK(std::equal(ids.begin(), ids.end(), all.begin()));
  }

  // An empty stream and a runner built without a Run function yield nothing.
  CHECK(NewRunner("x", nullptr)->Run("u", "s", nullptr, nullptr) != nullptr);
  CHECK(iter::Deliver(NewRunner("x", nullptr)->Run("u", "s", nullptr, nullptr),
                      [](auto, auto) { return true; }).empty());

  if (failures) {
    std::fprintf(stderr, "runner_test: %d check(s) failed\n", failures);
    return 1;
  }
  std::puts("runner_test: all checks passed");
  return 0;
}
