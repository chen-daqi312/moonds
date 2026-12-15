#pragma once
// moonds/AgentPipe.hpp
//
// C++ port of gong-sisi2131/einsteinOS kernel/agent_pipe.go AgentPipe.
//
// Go original:
//   type AgentPipe struct {
//       mu     sync.Mutex
//       buf    []AgentMessage
//       closed bool
//       ready  chan struct{}
//   }
//   func CreateAgentPipe() int64
//   func AgentPipeWrite(pipeID int64, msg AgentMessage) int
//   func AgentPipeRead(pipeID int64) (AgentMessage, bool)
//   func AgentPipeClose(pipeID int64)
//
// In moonds each AgentPipe is backed by a DDS Topic so messages cross process
// boundaries over UDP/TCP.  The pipe ID becomes the DDS topic name so that
// two processes that hold the same pipe ID share one logical channel.
//
// Requires Fast-DDS 2.14.x (commit ebca8835) built as part of the superbuild.
// Include paths come from CMAKE_INSTALL_PREFIX/include after the build.

#include <moonds/AgentMessage.hpp>

#include <atomic>
#include <chrono>
#include <cstdint>
#include <functional>
#include <memory>
#include <mutex>
#include <string>

// Forward-declare the internal implementation so this header does not
// pull in Fast-DDS headers directly (keeping compile times down for callers
// who only need the public interface).
namespace moonds { namespace detail { struct AgentPipeImpl; } }

namespace moonds {

using MessageCallback = std::function<void(AgentMessage)>;

/// DDS-backed typed pipe between einsteinOS agents.
class AgentPipe {
public:
    /// Create a pipe with the given numeric ID.  Uses DDS domain 0.
    explicit AgentPipe(int64_t pipe_id);

    /// Create a pipe with a string topic name.
    explicit AgentPipe(const std::string& topic_name);

    ~AgentPipe();

    // Non-copyable, movable
    AgentPipe(const AgentPipe&) = delete;
    AgentPipe& operator=(const AgentPipe&) = delete;
    AgentPipe(AgentPipe&&) noexcept;
    AgentPipe& operator=(AgentPipe&&) noexcept;

    /// Write a message to the pipe (non-blocking DDS write).
    /// Returns 0 on success, -1 if the pipe is closed or the DDS write fails.
    int write(const AgentMessage& msg);

    /// Read the next message from the pipe.  Blocks up to timeout_ms ms.
    /// Returns true and fills msg if a message arrived; returns false on
    /// timeout or if the pipe is closed.
    bool read(AgentMessage& msg, int timeout_ms = 1000);

    /// Register a callback that is called on the DDS listener thread whenever
    /// a new message arrives.  Replaces any previously registered callback.
    void on_message(MessageCallback cb);

    /// Flush outstanding writes and close the pipe.
    void close();

    bool is_closed() const { return closed_.load(std::memory_order_acquire); }

    int64_t id()           const { return id_; }
    const std::string& topic() const { return topic_name_; }

private:
    int64_t            id_;
    std::string        topic_name_;
    std::atomic<bool>  closed_{false};
    std::unique_ptr<detail::AgentPipeImpl> impl_;
};

// ---------------------------------------------------------------------------
// Global pipe registry — mirrors the Go global agentPipes map
// ---------------------------------------------------------------------------

/// Create a new AgentPipe registered in the process-global table.
/// Returns the pipe ID.
int64_t create_pipe();

/// Write a message to the pipe with the given ID.
int     pipe_write(int64_t pipe_id, const AgentMessage& msg);

/// Read a message from the pipe with the given ID.  Blocks up to timeout_ms.
bool    pipe_read(int64_t pipe_id, AgentMessage& out, int timeout_ms = 1000);

/// Close and unregister the pipe.
void    pipe_close(int64_t pipe_id);

} // namespace moonds
