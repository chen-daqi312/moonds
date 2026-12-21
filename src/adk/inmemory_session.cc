#include "moonds/adk/inmemory_session.h"

namespace moonds {
namespace adk {

Result<std::shared_ptr<Session>> InMemorySessionService::Create(Context& ctx, const SessionCreateRequest& req) {
  if (ctx.cancelled) return Result<std::shared_ptr<Session>>::Fail(GoError{"context canceled"});
  if (!req.Valid()) return Result<std::shared_ptr<Session>>::Fail(GoError{"app_name and user_id are required"});
  std::lock_guard<std::mutex> lk(mu_);
  std::string id = req.ResolveID(ids_.NewString());
  Key key{req.AppName, req.UserID, id};
  if (sessions_.count(key)) return Result<std::shared_ptr<Session>>::Fail(GoError{"session " + id + " already exists"});
  Entry e;
  e.session = std::make_shared<Session>(id, req.AppName, req.UserID, this);
  e.state = EventState(req.InitialState());
  auto s = e.session;
  sessions_.emplace(std::move(key), std::move(e));
  return Result<std::shared_ptr<Session>>::Ok(s);
}

Result<std::shared_ptr<Session>> InMemorySessionService::Get(Context& ctx, const SessionGetRequest& req) {
  if (ctx.cancelled) return Result<std::shared_ptr<Session>>::Fail(GoError{"context canceled"});
  std::lock_guard<std::mutex> lk(mu_);
  auto it = sessions_.find(Key{req.AppName, req.UserID, req.SessionID});
  if (it == sessions_.end()) return Result<std::shared_ptr<Session>>::Fail(GoError{"session not found"});
  return Result<std::shared_ptr<Session>>::Ok(it->second.session);
}

Result<std::pair<std::shared_ptr<Session>, std::vector<std::shared_ptr<Event>>>> InMemorySessionService::GetWithEvents(
    Context& ctx, const SessionGetRequest& req) {
  using R = Result<std::pair<std::shared_ptr<Session>, std::vector<std::shared_ptr<Event>>>>;
  if (ctx.cancelled) return R::Fail(GoError{"context canceled"});
  std::lock_guard<std::mutex> lk(mu_);
  auto it = sessions_.find(Key{req.AppName, req.UserID, req.SessionID});
  if (it == sessions_.end()) return R::Fail(GoError{"session not found"});
  return R::Ok({it->second.session, req.Select(it->second.events)});
}

Result<std::vector<std::shared_ptr<Session>>> InMemorySessionService::List(Context& ctx, const SessionListRequest& req) {
  using R = Result<std::vector<std::shared_ptr<Session>>>;
  if (ctx.cancelled) return R::Fail(GoError{"context canceled"});
  std::lock_guard<std::mutex> lk(mu_);
  std::vector<std::shared_ptr<Session>> out;
  for (const auto& kv : sessions_)
    if (req.Matches(*kv.second.session)) out.push_back(kv.second.session);
  return R::Ok(std::move(out));
}

Err InMemorySessionService::Delete(Context& ctx, const SessionDeleteRequest& req) {
  if (ctx.cancelled) return MakeErr("context canceled");
  std::lock_guard<std::mutex> lk(mu_);
  // Removes exactly the identified session; deleting a session that does
  // not exist is a no-op success, as in the reference in-memory store.
  sessions_.erase(req.Key());
  return std::nullopt;
}

Err InMemorySessionService::AppendEvent(Context& ctx, const SessionAppendEventRequest& req) {
  if (ctx.cancelled) return MakeErr("context canceled");
  if (!req.Session || !req.Event) return MakeErr("session and event are required");
  std::lock_guard<std::mutex> lk(mu_);
  auto it = sessions_.find(req.Key());
  if (it == sessions_.end()) return MakeErr("session not found");
  for (const auto& a : req.Event->Actions) it->second.state.ApplyDelta(a.StateDelta);
  it->second.events.push_back(req.Event);
  return std::nullopt;
}

std::vector<std::shared_ptr<Event>> InMemorySessionService::Events(const std::string& app, const std::string& user,
                                                                   const std::string& id) const {
  std::lock_guard<std::mutex> lk(mu_);
  auto it = sessions_.find(Key{app, user, id});
  return it == sessions_.end() ? std::vector<std::shared_ptr<Event>>{} : it->second.events;
}

EventState InMemorySessionService::State(const std::string& app, const std::string& user, const std::string& id) const {
  std::lock_guard<std::mutex> lk(mu_);
  auto it = sessions_.find(Key{app, user, id});
  return it == sessions_.end() ? EventState{} : it->second.state;
}

}  // namespace adk
}  // namespace moonds
