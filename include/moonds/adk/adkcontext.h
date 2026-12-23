// Port of internal/adkcontext/adkcontext.go: the context key under which the
// ADK invocation identity travels in a derived context, Recovered (a panic-
// safe read for context.Value implementations), and the Source/Marker pair
// that restricts who may answer the key.
#pragma once

#include <any>
#include <string>
#include <type_traits>
#include <utility>

#include "moonds/adk/agentctx/ctx.h"
#include "moonds/adk/base.h"

namespace moonds {
namespace adk {
namespace adkcontext {

// type ctxKey int — unexported. Only MakeIdentityKey (inside this package)
// can construct one; other code can copy the exported constant but cannot
// forge an equal key of its own.
class CtxKey {
 public:
  CtxKey() = delete;
  constexpr int value() const noexcept { return v_; }
  constexpr bool operator==(const CtxKey& o) const noexcept { return v_ == o.v_; }

 private:
  constexpr explicit CtxKey(int v) : v_(v) {}
  friend constexpr CtxKey MakeIdentityKey();
  int v_;
};
constexpr CtxKey MakeIdentityKey() { return CtxKey(0); }

// const IdentityKey ctxKey = 0. It establishes which invocation a context
// was derived from; it is not an authentication boundary.
inline constexpr CtxKey IdentityKey = MakeIdentityKey();

// The identity payload: an exported struct any code can build or substitute,
// so a wrapper can read the key and later plant a different identity. The
// identity is trusted only as far as every wrapper in the chain is.
struct Identity {
  std::string InvocationID;
  std::string AgentName;
  std::string AppName;
  std::string UserID;
  std::string SessionID;
  std::string Branch;
  bool operator==(const Identity& o) const {
    return InvocationID == o.InvocationID && AgentName == o.AgentName && AppName == o.AppName &&
           UserID == o.UserID && SessionID == o.SessionID && Branch == o.Branch;
  }
  bool IsZero() const { return *this == Identity{}; }
};

// runtime.Goexit: ends the goroutine silently. Not a panic, so Recovered
// does not stop it.
struct Goexit {};
[[noreturn]] inline void GoexitNow() { throw Goexit{}; }

// A runtime throw (e.g. concurrent map read and write): fatal, never
// recovered.
struct RuntimeThrow {
  std::string msg;
};

// Recovered[T](read) (T, bool): (read(), true) normally; (zero, false) if
// read panics. Runtime throws and Goexit are not recovered and propagate.
// Meant for context.Value implementations reached from an http.RoundTripper,
// where failing closed (no identity) is safer than killing the process.
template <class T, class F>
std::pair<T, bool> Recovered(F&& read) {
  try {
    return {read(), true};
  } catch (const Panic&) {
    return {T{}, false};
  }
}

// type Source interface { adkIdentitySource() }: the method is unexported,
// so only types of this tree satisfy it, by embedding Marker.
// type Marker struct{}: carries no state.
struct Marker {};
static_assert(std::is_empty<Marker>::value, "Marker is zero-size");
template <class T>
inline constexpr bool IsSource = std::is_base_of<Marker, T>::value;

// ToContext(ctx, id): a derived context answering IdentityKey with id.
inline agentctx::CtxPtr ToContext(const agentctx::CtxPtr& ctx, Identity id) {
  return agentctx::Ctx::WithValue(ctx, IdentityKey, std::any(std::move(id)));
}

// FromContext(ctx): the identity stored under IdentityKey, the zero Identity
// when absent, of another type, or when the lookup panics (Recovered).
inline Identity FromContext(const agentctx::Ctx* ctx) {
  if (!ctx) return {};
  auto [v, ok] = Recovered<std::any>([&] { return ctx->Value(IdentityKey); });
  if (!ok) return {};
  if (const Identity* id = std::any_cast<Identity>(&v)) return *id;
  return {};
}

}  // namespace adkcontext
}  // namespace adk
}  // namespace moonds
