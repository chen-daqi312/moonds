// moonds::adk — shared runtime pieces for the adk port (agent.go, event.go,
// llm.go, session.go, internal/runner/runner.go at reference 9340a979ca22).
#pragma once

#include <optional>
#include <stdexcept>
#include <string>
#include <utility>

#include "moonds/event/event.h"  // GoError, GoContext

namespace moonds {
namespace adk {

// context.Context. Carries only cancellation in this port.
using Context = GoContext;

// Go's error interface: std::nullopt is nil.
using Err = std::optional<GoError>;

inline Err MakeErr(std::string msg) { return GoError{std::move(msg)}; }

// A Go panic(msg). Thrown, never caught inside the library.
class Panic : public std::logic_error {
 public:
  explicit Panic(const std::string& msg) : std::logic_error(msg) {}
};

[[noreturn]] inline void GoPanic(const std::string& msg) { throw Panic(msg); }

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

// A Go (T, error) result: exactly one of value / error is meaningful.
// "every result is either a stream or an error, never both".
template <class T>
class Result {
 public:
  static Result Ok(T v) { return Result(std::move(v), std::nullopt); }
  static Result Fail(GoError e) { return Result(std::nullopt, std::move(e)); }
  bool ok() const noexcept { return !err_.has_value(); }
  const T& value() const {
    if (!value_) throw std::logic_error("Result: value() on error");
    return *value_;
  }
  T& value() {
    if (!value_) throw std::logic_error("Result: value() on error");
    return *value_;
  }
  const Err& error() const noexcept { return err_; }

 private:
  Result(std::optional<T> v, Err e) : value_(std::move(v)), err_(std::move(e)) {}
  std::optional<T> value_;
  Err err_;
};

}  // namespace adk
}  // namespace moonds
