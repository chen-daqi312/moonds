// unit u468a200690, module AdkContext (internal/adkcontext/adkcontext.go).
// One CHECK group per sentence of the module's semantics.
#include <stdexcept>
#include <string>

#include "check.h"
#include "moonds/adk/adkcontext.h"

using namespace moonds::adk;
using namespace moonds::adk::adkcontext;
using agentctx::Ctx;

namespace {
// A context whose Value panics, as a buggy wrapper might.
class PanickingCtx : public Ctx {
 public:
  PanickingCtx() : Ctx(Ctx::Background()) {}
  std::any Value(const std::any&) const override { GoPanic("boom"); }
};
// Embeds Marker, so it satisfies Source.
struct InTree : Marker {
  int x = 0;
};
struct Outside {};
// A key of another type with the same integer value.
struct ForgedKey {
  int v = 0;
  bool operator==(const ForgedKey& o) const { return v == o.v; }
};
}  // namespace

int main() {
  // IdentityKey is the integer constant 0.
  CHECK(IdentityKey.value() == 0);
  static_assert(IdentityKey.value() == 0, "IdentityKey == 0");
  // Its type is unexported: no default construction, no public int ctor.
  static_assert(!std::is_default_constructible<CtxKey>::value, "no zero key");
  static_assert(!std::is_constructible<CtxKey, int>::value, "cannot forge a key");
  // ...and an int or a look-alike key of another type does not match it.
  auto base = Ctx::Background();
  Identity id{"e-1", "root", "app", "u", "s", "root"};
  auto withId = ToContext(base, id);
  CHECK(!withId->Value(std::any(0)).has_value());
  CHECK(!withId->Value(std::any(ForgedKey{0})).has_value());

  // Recovered: normal read returns (result, true).
  auto r1 = Recovered<int>([] { return 7; });
  CHECK(r1.first == 7 && r1.second);
  // A panic during read returns (zero, false).
  auto r2 = Recovered<int>([]() -> int { GoPanic("x"); });
  CHECK(r2.first == 0 && !r2.second);
  // Runtime throws are not recovered.
  bool thrown = false;
  try {
    Recovered<int>([]() -> int { throw RuntimeThrow{"concurrent map read and map write"}; });
  } catch (const RuntimeThrow&) {
    thrown = true;
  }
  CHECK(thrown);
  // runtime.Goexit is not recovered either.
  bool exited = false;
  try {
    Recovered<int>([]() -> int { GoexitNow(); });
  } catch (const Goexit&) {
    exited = true;
  }
  CHECK(exited);
  // Used in a Value implementation, a panicking lookup fails closed.
  PanickingCtx bad;
  CHECK(FromContext(&bad).IsZero());

  // Source: only types embedding Marker satisfy it; Marker is zero-size.
  CHECK(IsSource<InTree>);
  CHECK(!IsSource<Outside>);
  CHECK(std::is_empty<Marker>::value);

  // ToContext stores the identity; FromContext(ToContext(ctx, id)) == id.
  CHECK(FromContext(withId.get()) == id);
  // FromContext is zero when nothing was stored.
  CHECK(FromContext(base.get()).IsZero());
  CHECK(FromContext(nullptr).IsZero());
  // The identity survives further derivation (it records derivation).
  auto [child, cancel] = Ctx::WithCancel(withId);
  CHECK(FromContext(child.get()) == id);
  cancel();
  CHECK(FromContext(child.get()) == id);
  // A wrapper can read the key and plant a different identity: the payload is
  // exported and nothing prevents substitution (a documented limitation).
  Identity planted = FromContext(child.get());
  planted.AgentName = "impostor";
  auto replanted = ToContext(child, planted);
  CHECK(FromContext(replanted.get()).AgentName == "impostor");
  CHECK(FromContext(child.get()).AgentName == "root");
  CHECK_EXIT("adk_context");
}
