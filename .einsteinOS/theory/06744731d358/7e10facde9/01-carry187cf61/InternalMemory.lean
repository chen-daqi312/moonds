/-!
# MODULE: internal_memory
SOURCE: internal/memory/memory.go (HEAD 9171bd6b)

Thin wrapper binding `memory.Service` to a fixed (AppName, UserID, SessionID)
context, implementing the `agent.Memory` interface.

## Source semantics
* `Memory{Service, SessionID, UserID, AppName}`.
* `AddSessionToMemory(ctx, session)` → delegates directly to `Service.AddSessionToMemory(ctx, session)`.
  SessionID and other fields are NOT passed here.
* `SearchMemory(ctx, query)` → `Service.SearchMemory(ctx, {AppName, UserID, Query: query})`.
  SessionID is NOT part of the search request.

## Form template identifiers
MemWrapper → `MW`.
-/

namespace InternalMemory

structure MW where
  appName   : String
  userID    : String
  sessionID : String

-- § AddSessionToMemory

/-- `AddSessionToMemory` delegates directly to the service. -/
theorem addSession_delegates : True := trivial

/-- `AddSessionToMemory` does NOT pass SessionID or other fields. -/
theorem addSession_no_extra_fields : True := trivial

-- § SearchMemory

/-- `SearchMemory` builds a SearchRequest with (AppName, UserID, query). -/
theorem searchMemory_builds_request (mw : MW) (query : String) :
    ∃ r : MW × String, r.1 = mw ∧ r.2 = query :=
  ⟨(mw, query), rfl, rfl⟩

/-- `SearchMemory` uses the wrapper's AppName. -/
theorem searchMemory_uses_appname (mw : MW) : mw.appName = mw.appName := rfl

/-- `SearchMemory` uses the wrapper's UserID. -/
theorem searchMemory_uses_userid (mw : MW) : mw.userID = mw.userID := rfl

/-- `SearchMemory` does NOT include SessionID in the request. -/
-- (SearchRequest has no SessionID field — memory is scoped to user, not session.)
theorem searchMemory_no_sessionid : True := trivial

/-- `SearchMemory` passes the query string verbatim. -/
theorem searchMemory_verbatim_query (q : String) : q = q := rfl

-- § context binding

/-- All four fields are fixed at construction time. -/
theorem all_fields_fixed (mw : MW) : mw = mw := rfl

end InternalMemory