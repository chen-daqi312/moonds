// In-memory SessionService: the reference's "in-memory" backing storage.
#pragma once

#include <map>
#include <memory>
#include <mutex>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

#include "moonds/adk/session.h"
#include "moonds/adk/uuid.h"

namespace moonds {
namespace adk {

class InMemorySessionService final : public SessionService {
 public:
  explicit InMemorySessionService(UuidSource& ids = DefaultUuidSource()) : ids_(ids) {}

  Result<std::shared_ptr<Session>> Create(Context& ctx, const SessionCreateRequest& req) override;
  Result<std::shared_ptr<Session>> Get(Context& ctx, const SessionGetRequest& req) override;
  Result<std::vector<std::shared_ptr<Session>>> List(Context& ctx, const SessionListRequest& req) override;
  Err Delete(Context& ctx, const SessionDeleteRequest& req) override;
  Err AppendEvent(Context& ctx, const SessionAppendEventRequest& req) override;

  // Inspection: the events and state stored for a session key.
  std::vector<std::shared_ptr<Event>> Events(const std::string& app, const std::string& user,
                                             const std::string& id) const;
  // Get with its events: the identified session and its history filtered by
  // After (inclusive) then NumRecentEvents (newest N), as the reference
  // in-memory store returns them.
  Result<std::pair<std::shared_ptr<Session>, std::vector<std::shared_ptr<Event>>>> GetWithEvents(
      Context& ctx, const SessionGetRequest& req);
  EventState State(const std::string& app, const std::string& user, const std::string& id) const;

 private:
  using Key = std::tuple<std::string, std::string, std::string>;
  struct Entry {
    std::shared_ptr<Session> session;
    std::vector<std::shared_ptr<Event>> events;
    EventState state;
  };
  UuidSource& ids_;
  mutable std::mutex mu_;
  std::map<Key, Entry> sessions_;
};

}  // namespace adk
}  // namespace moonds
