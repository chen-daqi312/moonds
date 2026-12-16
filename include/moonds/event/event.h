// Carriers for event.Event and Go's error as the agent layer streams them.
#pragma once

#include <cstddef>
#include <string>

namespace moonds {

// GoError: Go 'error' interface (non-nil). nil → nullptr in C++.  [§external_payloads]
struct GoError {
  std::string msg;
  bool operator==(const GoError& b) const noexcept { return msg == b.msg; }
  bool operator!=(const GoError& b) const noexcept { return msg != b.msg; }
};

// GoContext: context.Context cancellation flag.  [§external_payloads/import_context]
struct GoContext {
  bool cancelled = false;  // false=live, true=cancelled
  bool operator==(const GoContext& b) const noexcept { return cancelled == b.cancelled; }
  bool operator!=(const GoContext& b) const noexcept { return cancelled != b.cancelled; }
};

namespace event {

struct Event {
  std::string ID;
  std::string Author;
};

}  // namespace event

struct Error {
  std::string msg;
};

}  // namespace moonds
