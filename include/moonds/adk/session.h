// Port of session.go: session storage.
#pragma once

#include <map>
#include <memory>
#include <optional>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

#include "moonds/adk/base.h"
#include "moonds/adk/event.h"

namespace moonds {
namespace adk {

class SessionService;

// type SessionCreateRequest struct.
struct SessionCreateRequest {
  std::string AppName;  // Required.
  std::string UserID;   // Required.
  // If unset, the service will assign a new session ID.
  std::string SessionID;
  // Optional initial state.
  std::optional<std::map<std::string, std::any>> State;

  // AppName and UserID must be non-empty.
  bool Valid() const noexcept { return !AppName.empty() && !UserID.empty(); }
  // An unset SessionID is replaced by fresh; a set one is kept.
  std::string ResolveID(const std::string& fresh) const { return SessionID.empty() ? fresh : SessionID; }
  // Absent State means an empty initial state.
  std::map<std::string, std::any> InitialState() const { return State.value_or(std::map<std::string, std::any>{}); }
};

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

// type SessionGetRequest struct.
struct SessionGetRequest {
  std::string AppName;    // Required.
  std::string UserID;     // Required.
  std::string SessionID;  // Required.
  // Optional: zero means unset; otherwise only the most recent N events.
  int NumRecentEvents = 0;
  // Optional: the zero time means unset; otherwise only events at or after
  // it (inclusive, as adk-python's after_timestamp).
  adk::Time After{};

  // The events Get returns from the session's events in append order:
  // After filters first, then NumRecentEvents keeps the last N.
  std::vector<std::shared_ptr<Event>> Select(const std::vector<std::shared_ptr<Event>>& evs) const {
    std::vector<std::shared_ptr<Event>> kept;
    for (const auto& e : evs)
      if (After == adk::Time{} || (e && e->Time >= After)) kept.push_back(e);
    if (NumRecentEvents > 0 && kept.size() > static_cast<std::size_t>(NumRecentEvents))
      kept.erase(kept.begin(), kept.end() - NumRecentEvents);
    return kept;
  }
};

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

class Session;

// type SessionListRequest struct: app name and user id, required.
struct SessionListRequest {
  std::string AppName;
  std::string UserID;

  bool Matches(const Session& s) const;
};

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

// type SessionDeleteRequest struct: identifies a unique session object.
struct SessionDeleteRequest {
  std::string AppName;
  std::string UserID;
  std::string SessionID;

  std::tuple<std::string, std::string, std::string> Key() const { return {AppName, UserID, SessionID}; }
  bool Matches(const Session& s) const;
};

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

// type SessionAppendEventRequest struct { Session *Session; Event *Event }.
// Carries the whole session; the identifying triple is derived from it.
struct SessionAppendEventRequest {
  adk::Session* Session = nullptr;
  std::shared_ptr<adk::Event> Event;

  std::tuple<std::string, std::string, std::string> Key() const;
};

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

// type SessionService interface: abstracts the session storage
// (e.g. in-memory, vertex ai). Determined by its five operations.
class SessionService {
 public:
  virtual ~SessionService() = default;
  virtual Result<std::shared_ptr<Session>> Create(Context& ctx, const SessionCreateRequest& req) = 0;
  virtual Result<std::shared_ptr<Session>> Get(Context& ctx, const SessionGetRequest& req) = 0;
  virtual Result<std::vector<std::shared_ptr<Session>>> List(Context& ctx, const SessionListRequest& req) = 0;
  virtual Err Delete(Context& ctx, const SessionDeleteRequest& req) = 0;
  virtual Err AppendEvent(Context& ctx, const SessionAppendEventRequest& req) = 0;
};

}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {

// type Session struct { ID, AppName, UserID string; store SessionService }.
class Session {
 public:
  std::string ID;
  std::string AppName;
  std::string UserID;

  Session() = default;
  Session(std::string id, std::string app, std::string user, SessionService* store)
      : ID(std::move(id)), AppName(std::move(app)), UserID(std::move(user)), store_(store) {}

  SessionService* store() const noexcept { return store_; }

  // AppendEvent appends the event to the session: exactly
  // store.AppendEvent(ctx, {Session: s, Event: e}), its error unchanged.
  // Corresponds to python SessionService.append_event.
  Err AppendEvent(Context& ctx, std::shared_ptr<Event> e);

 private:
  SessionService* store_ = nullptr;
};

inline Err Session::AppendEvent(Context& ctx, std::shared_ptr<Event> e) {
  // A nil store panics, as the Go method call on a nil interface does.
  if (!store_) GoPanic("session: nil store");
  return store_->AppendEvent(ctx, SessionAppendEventRequest{this, std::move(e)});
}

inline bool SessionListRequest::Matches(const Session& s) const {
  return s.AppName == AppName && s.UserID == UserID;
}
inline bool SessionDeleteRequest::Matches(const Session& s) const {
  return s.AppName == AppName && s.UserID == UserID && s.ID == SessionID;
}
inline std::tuple<std::string, std::string, std::string> SessionAppendEventRequest::Key() const {
  if (!Session) return {};
  return {Session->AppName, Session->UserID, Session->ID};
}

}  // namespace adk
}  // namespace moonds
