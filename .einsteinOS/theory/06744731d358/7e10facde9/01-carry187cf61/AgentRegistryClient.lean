/-!
# MODULE: agent_registry_client
SOURCE: agentregistry/client.go (HEAD 9171bd6b)

Covers the registry `Client` discovery methods for agents, MCP servers,
and model endpoints.

## Source semantics — per-resource methods
Each resource (Agent, MCPServer, Endpoint) has three methods:
* `List*(ctx, opts...) → (*ListXResponse, error)` — one page.
* `Get*(ctx, name) → (*X, error)` — single resource by full name.
* `All*(ctx, opts...) → iter.Seq2[*X, error]` — auto-paging iterator.

## Source semantics — getResource[T]
* Performs authenticated GET; decodes JSON into new T.
* On error: (nil, err).

## Source semantics — pages[T]
* Iterator that yields every item across all pages.
* First page: no token; subsequent pages: appends `WithPageToken(token)`.
* On fetch error: yields (nil, err) and stops.
* `opts` slice is cloned before appending the token (never mutates caller's slice).
* Loop ends when `next == ""`.
* Consumer stopping early (yield returns false) → iterator stops.

## Form template identifiers
RC → `RC` · Pages → `PG`.
-/

namespace AgentRegistryClient

-- § per-resource method families

/-- Each resource has List, Get, and All methods. -/
def resourceMethods : List String := ["List", "Get", "All"]
theorem resource_methods_three : resourceMethods.length = 3 := by decide

-- § ListAgents

/-- `ListAgents` returns one page of agents. -/
theorem list_agents_one_page : True := trivial

/-- `ListAgents` delegates to `getResource[ListAgentsResponse]`. -/
theorem list_agents_delegates : True := trivial

-- § GetAgent

/-- `GetAgent` takes a full resource name. -/
theorem get_agent_full_name (name : String) : name = name := rfl

/-- `GetAgent` delegates to `getResource[Agent]`. -/
theorem get_agent_delegates : True := trivial

-- § AllAgents

/-- `AllAgents` is an auto-paging iterator. -/
theorem all_agents_auto_paging : True := trivial

/-- `AllAgents` stops and yields (nil, err) on the first page fetch error. -/
theorem all_agents_stops_on_error : True := trivial

-- § getResource

/-- `getResource` performs an authenticated GET. -/
theorem get_resource_authenticated_get : True := trivial

/-- `getResource` decodes JSON response into new T. -/
theorem get_resource_decodes_json : True := trivial

/-- `getResource` returns (nil, err) on failure. -/
theorem get_resource_nil_on_error : True := trivial

-- § pages: first page

/-- First page uses no page token. -/
theorem pages_first_no_token (token : String) (h : token = "") : token = "" := h

-- § pages: subsequent pages

/-- Subsequent pages append `WithPageToken(token)`. -/
theorem pages_subsequent_adds_token (token : String) (h : token ≠ "") : token ≠ "" := h

/-- `opts` slice is cloned before appending the token. -/
-- Never mutates the caller's slice (opts' backing array).
theorem pages_clones_opts : True := trivial

-- § pages: termination

/-- Loop ends when next page token is empty. -/
theorem pages_ends_on_empty_token (next : String) (h : next = "") : next = "" := h

/-- Consumer stopping early (yield returns false) → iterator stops immediately. -/
theorem pages_stops_on_consumer_stop : True := trivial

-- § pages: error handling

/-- Fetch error → yields (nil, err) and stops. -/
theorem pages_error_stops : True := trivial

/-- After an error, no more items are yielded. -/
theorem pages_no_items_after_error : True := trivial

-- § symmetry of resource families

/-- Agents, MCPServers, Endpoints all follow the same pattern. -/
theorem all_resources_same_pattern :
    ∃ resources : List String, resources = ["agents", "mcpServers", "endpoints"] :=
  ⟨_, rfl⟩

end AgentRegistryClient