#pragma once
// moonds/AgentMessage.hpp
//
// C++ port of gong-sisi2131/einsteinOS kernel/agent_pipe.go AgentMessage.
// In Go:
//   type AgentMessage struct {
//       From    int32  `json:"from"`
//       To      int32  `json:"to"`
//       Type    string `json:"type"`
//       Payload string `json:"payload"`
//   }
//
// In moonds each AgentMessage is a DDS sample on a typed topic.  The DDS
// layer handles serialisation (CDR) and transport (UDP/TCP/SHM).

#include <cstdint>
#include <string>
#include <vector>

namespace moonds {

/// A single message passed between einsteinOS agents over DDS.
struct AgentMessage {
    int32_t     from;       ///< sender PID / agent ID
    int32_t     to;         ///< receiver PID / agent ID (0 = broadcast)
    std::string type;       ///< message type tag (e.g. "request", "result")
    std::string payload;    ///< JSON-encoded or raw payload bytes as string

    AgentMessage() : from(0), to(0) {}
    AgentMessage(int32_t from, int32_t to,
                 std::string type, std::string payload)
        : from(from), to(to),
          type(std::move(type)), payload(std::move(payload)) {}
};

/// Convenience builder.
inline AgentMessage make_message(int32_t from, int32_t to,
                                  const std::string& type,
                                  const std::string& payload)
{
    return {from, to, type, payload};
}

} // namespace moonds
