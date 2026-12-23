// A Go context.Context for the agent-context port (agent/context.go and
// internal/adkcontext): cancellation with a cause, an optional deadline and
// key/value lookup through the parent chain. Keys are typed values; a lookup
// matches only a key of the same C++ type that compares equal, as Go compares
// interface keys by dynamic type and value.
#pragma once

#include <any>
#include <chrono>
#include <functional>
#include <memory>
#include <mutex>
#include <optional>
#include <string>
#include <utility>

#include "moonds/adk/base.h"

namespace moonds {
namespace adk {
namespace agentctx {

using Clock = std::chrono::steady_clock;
using Duration = Clock::duration;

inline const GoError kCanceled{"context canceled"};
inline const GoError kDeadlineExceeded{"context deadline exceeded"};

class Ctx;
using CtxPtr = std::shared_ptr<Ctx>;
using CancelFunc = std::function<void()>;
using CancelCauseFunc = std::function<void(const Err&)>;

class Ctx : public std::enable_shared_from_this<Ctx> {
 public:
  // context.Background(): never done, no deadline, no values.
  static CtxPtr Background() { return CtxPtr(new Ctx(nullptr)); }

  // context.WithValue(parent, key, val).
  template <class K>
  static CtxPtr WithValue(const CtxPtr& parent, const K& key, std::any val) {
    CtxPtr c(new Ctx(parent));
    c->match_ = [key](const std::any& k) {
      const K* p = std::any_cast<K>(&k);
      return p && *p == key;
    };
    c->val_ = std::move(val);
    return c;
  }

  // context.WithCancelCause(parent).
  static std::pair<CtxPtr, CancelCauseFunc> WithCancelCause(const CtxPtr& parent) {
    CtxPtr c(new Ctx(parent));
    std::weak_ptr<Ctx> w = c;
    return {c, [w](const adk::Err& cause) {
              if (auto s = w.lock()) s->cancel(cause ? *cause : kCanceled, kCanceled);
            }};
  }
  // context.WithCancel(parent).
  static std::pair<CtxPtr, CancelFunc> WithCancel(const CtxPtr& parent) {
    auto [c, f] = WithCancelCause(parent);
    return {c, [f = f]() { f(std::nullopt); }};
  }
  // context.WithTimeout(parent, d): done once d has elapsed (or cancelled).
  static std::pair<CtxPtr, CancelFunc> WithTimeout(const CtxPtr& parent, Duration d) {
    auto [c, f] = WithCancel(parent);
    c->deadline_ = Clock::now() + d;
    return {c, f};
  }

  // ctx.Value(key): this context's binding if the key matches, else the
  // parent's; an empty any (nil) when no context in the chain binds it.
  virtual std::any Value(const std::any& key) const {
    if (match_ && match_(key)) return val_;
    return parent_ ? parent_->Value(key) : std::any{};
  }
  // ctx.Deadline(): the earliest deadline in the chain, if any.
  std::optional<Clock::time_point> Deadline() const {
    std::optional<Clock::time_point> p = parent_ ? parent_->Deadline() : std::nullopt;
    if (deadline_ && (!p || *deadline_ < *p)) return deadline_;
    return p;
  }
  // ctx.Done() is closed.
  bool Done() const { return Err().has_value(); }
  // ctx.Err(): nil while live, context.Canceled or DeadlineExceeded after.
  adk::Err Err() const {
    std::lock_guard<std::mutex> lk(mu_);
    if (err_) return err_;
    if (deadline_ && Clock::now() >= *deadline_) return kDeadlineExceeded;
    if (parent_) return parent_->Err();
    return std::nullopt;
  }
  // context.Cause(ctx): the first cause given to this context's cancel func,
  // else the parent's cause, else Err().
  adk::Err Cause() const {
    {
      std::lock_guard<std::mutex> lk(mu_);
      if (cause_) return cause_;
    }
    if (parent_ && parent_->Err()) return parent_->Cause();
    return Err();
  }
  const CtxPtr& Parent() const noexcept { return parent_; }

  virtual ~Ctx() = default;

 protected:
  explicit Ctx(CtxPtr parent) : parent_(std::move(parent)) {}

 private:
  void cancel(const GoError& cause, const GoError& err) {
    std::lock_guard<std::mutex> lk(mu_);
    if (err_) return;  // the first cancellation wins
    err_ = err;
    cause_ = cause;
  }

  CtxPtr parent_;
  std::function<bool(const std::any&)> match_;
  std::any val_;
  std::optional<Clock::time_point> deadline_;
  mutable std::mutex mu_;
  adk::Err err_;
  adk::Err cause_;
};

}  // namespace agentctx
}  // namespace adk
}  // namespace moonds
