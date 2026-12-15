// Carriers for event.Event and Go's error as the agent layer streams them.
#pragma once

#include <string>

namespace moonds {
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
