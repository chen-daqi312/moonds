// The A2A protocol data model the remote-agent and adka2a ports use
// (a2a-go's a2a package: cards, messages, tasks and streaming events).
#pragma once

#include <map>
#include <memory>
#include <string>
#include <utility>
#include <variant>
#include <vector>

#include "moonds/adk/base.h"
#include "moonds/iter/iter.h"
#include "moonds/jsonschema/json.h"

namespace moonds {
namespace a2a {

using adk::Context;
using adk::Err;
using moonds::GoError;
using adk::Result;
using Metadata = std::map<std::string, jsonschema::Value>;

enum class TaskState { Unknown, Submitted, Working, InputRequired, AuthRequired, Completed, Canceled, Failed, Rejected };

inline const char* ToString(TaskState s) {
  switch (s) {
    case TaskState::Submitted: return "submitted";
    case TaskState::Working: return "working";
    case TaskState::InputRequired: return "input-required";
    case TaskState::AuthRequired: return "auth-required";
    case TaskState::Completed: return "completed";
    case TaskState::Canceled: return "canceled";
    case TaskState::Failed: return "failed";
    case TaskState::Rejected: return "rejected";
    case TaskState::Unknown: break;
  }
  return "unknown";
}

// A terminal state ends the task; InputRequired/AuthRequired end the turn.
inline bool IsTerminal(TaskState s) {
  return s == TaskState::Completed || s == TaskState::Canceled || s == TaskState::Failed || s == TaskState::Rejected;
}
inline bool EndsTurn(TaskState s) {
  return IsTerminal(s) || s == TaskState::InputRequired || s == TaskState::AuthRequired;
}

// a2a.Part: TextPart, DataPart or FilePart (by URI).
struct Part {
  enum class Kind { Text, Data, File };
  Kind kind = Kind::Text;
  std::string Text;
  jsonschema::Value Data;
  std::string FileURI;
  std::string MimeType;
  Metadata Meta;

  static Part TextPart(std::string t) {
    Part p;
    p.Text = std::move(t);
    return p;
  }
  static Part DataPart(jsonschema::Value d) {
    Part p;
    p.kind = Kind::Data;
    p.Data = std::move(d);
    return p;
  }
};

enum class Role { User, Agent };

struct Message {
  std::string ID;
  a2a::Role Role = a2a::Role::User;
  std::vector<Part> Parts;
  std::string TaskID;
  std::string ContextID;
  Metadata Meta;
};

struct Artifact {
  std::string ID;
  std::vector<Part> Parts;
  Metadata Meta;
};

struct TaskStatus {
  TaskState State = TaskState::Unknown;
  std::shared_ptr<a2a::Message> Message;
};

struct Task {
  std::string ID;
  std::string ContextID;
  TaskStatus Status;
  std::vector<Artifact> Artifacts;
  std::vector<Message> History;
  Metadata Meta;
};

struct TaskStatusUpdateEvent {
  std::string TaskID;
  std::string ContextID;
  TaskStatus Status;
  bool Final = false;
  Metadata Meta;
};

struct TaskArtifactUpdateEvent {
  std::string TaskID;
  std::string ContextID;
  a2a::Artifact Artifact;
  bool Append = false;
  bool LastChunk = false;
  Metadata Meta;
};

// a2a.Event: one of the four streamed payloads.
using Event = std::variant<Message, Task, TaskStatusUpdateEvent, TaskArtifactUpdateEvent>;
using EventStream = iter::Seq2<std::shared_ptr<Event>, Err>;

struct AgentInterface {
  std::string URL;
  std::string Transport;  // "JSONRPC", "GRPC", "HTTP+JSON"
};

struct AgentSkill {
  std::string ID;
  std::string Name;
  std::string Description;
  std::vector<std::string> Tags;
  std::vector<std::string> Examples;
};

struct AgentCard {
  std::string Name;
  std::string Description;
  std::string URL;
  std::string PreferredTransport = "JSONRPC";
  std::vector<AgentInterface> AdditionalInterfaces;
  std::vector<AgentSkill> Skills;
};

struct MessageSendParams {
  a2a::Message Message;
  Metadata Meta;
};

// The client side of the protocol, as a2aclient.Client exposes it.
class Client {
 public:
  virtual ~Client() = default;
  virtual Result<EventStream> SendStreamingMessage(Context& ctx, const MessageSendParams& params) = 0;
  virtual Result<std::shared_ptr<Task>> CancelTask(Context& ctx, const std::string& taskID) = 0;
};

}  // namespace a2a
}  // namespace moonds
