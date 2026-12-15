#pragma once
// moonds/AgentSession.hpp
//
// C++ port of gong-sisi2131/einsteinOS kernel/agent_session.go AgentSession.
//
// Go original:
//   type AgentSession struct {
//       ID          string
//       LeaderPid   int64
//       Pgrp        int32
//       ConvID      string
//       Model       string
//       Effort      uint8
//       CreatedAt   time.Time
//       LastActive  time.Time
//       TotalTokens int64
//       TurnCount   int
//       Active      bool
//   }
//
// In moonds an AgentSession wraps a DDS DomainParticipant so that session
// lifecycle (create / heartbeat / destroy) is reflected in DDS discovery.
// A session's leader is the participant whose GUID matches the leader PID.

#include <chrono>
#include <cstdint>
#include <memory>
#include <string>

namespace moonds { namespace detail { struct AgentSessionImpl; } }

namespace moonds {

/// A single agent session backed by a DDS participant.
class AgentSession {
public:
    struct Info {
        std::string id;
        int64_t     leader_pid = 0;
        int32_t     pgrp       = 0;
        std::string conv_id;
        std::string model;
        uint8_t     effort     = 0;
        int64_t     total_tokens = 0;
        int         turn_count   = 0;
        bool        active = false;
        std::chrono::system_clock::time_point created_at;
        std::chrono::system_clock::time_point last_active;
    };

    /// Create a new session and start the underlying DDS participant.
    AgentSession(std::string id, int64_t leader_pid,
                 std::string conv_id, std::string model);

    ~AgentSession();

    AgentSession(const AgentSession&) = delete;
    AgentSession& operator=(const AgentSession&) = delete;

    /// Record one more conversation turn and update last-active.
    void touch(int64_t tokens_used = 0);

    /// Gracefully shut down the DDS participant.
    void deactivate();

    const Info& info() const { return info_; }
    bool active()      const { return info_.active; }

private:
    Info info_;
    std::unique_ptr<detail::AgentSessionImpl> impl_;
};

// ---------------------------------------------------------------------------
// Global session table — mirrors the Go GlobalSessionTable
// ---------------------------------------------------------------------------

class SessionTable {
public:
    static SessionTable& instance();

    std::shared_ptr<AgentSession> create(const std::string& id,
                                          int64_t leader_pid,
                                          const std::string& conv_id,
                                          const std::string& model);

    std::shared_ptr<AgentSession> get(const std::string& id) const;
    std::shared_ptr<AgentSession> get_by_conv_id(const std::string& conv_id) const;

    void remove(const std::string& id);

private:
    SessionTable() = default;
    struct Impl;
    std::unique_ptr<Impl> impl_;
};

} // namespace moonds
