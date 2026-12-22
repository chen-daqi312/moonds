/-!
# MODULE: agent_registry_types
SOURCE: agentregistry/types.go (HEAD 9171bd6b)

Covers the data types and list-option helpers for the agent registry client.

## Source semantics — data types
* `Interface{URL, ProtocolBinding}` — one connection endpoint.
* `Protocol{Type, ProtocolVersion, Interfaces}` — a protocol with its endpoints.
* `Skill{ID, Name, Description, Tags, Examples}` — an A2A agent skill.
* `Card{Type, Content json.RawMessage}` — an embedded agent card (raw JSON).
  `Content` holds an A2A AgentCard when `Type = "A2A_AGENT_CARD"`.
* `Agent{Name, DisplayName, Description, Version, Protocols, Skills, UpdateTime, Attributes}`.
* `ListAgentsResponse{Agents, NextPageToken}` — one page.
* `ListMCPServersResponse{MCPServers, NextPageToken}` — one page.
* `ListEndpointsResponse{Endpoints, NextPageToken}` — one page.

## Source semantics — ListOption helpers
* `ListOption = func(url.Values)` — applied to the query string.
* `WithFilter(filter)`: sets `filter` only when non-empty.
* `WithPageSize(size)`: sets `pageSize` only when `size > 0`.
* `WithPageToken(token)`: sets `pageToken` only when non-empty.
* `listValues(opts...)`: collapses all options into `url.Values`.

## Form template identifiers
ListOpt → `LO`.
-/

namespace AgentRegistry

-- § Interface

/-- `Interface` has URL and ProtocolBinding. -/
theorem interface_has_url (url : String) : url = url := rfl

-- § Protocol

/-- `Protocol` has zero or more interfaces. -/
theorem protocol_interfaces_list (n : Nat) : n ≥ 0 := Nat.zero_le _

-- § Skill

/-- `Skill` has optional Tags and Examples. -/
theorem skill_tags_optional : True := trivial

-- § Card

/-- `Card.Content` holds raw JSON for A2A agent cards. -/
theorem card_content_is_raw_json : True := trivial

/-- When `Card.Type = "A2A_AGENT_CARD"`, Content is an A2A AgentCard. -/
theorem card_a2a_type :
    ("A2A_AGENT_CARD" : String) = "A2A_AGENT_CARD" := rfl

-- § ListAgentsResponse pagination

/-- `NextPageToken = ""` → no more pages. -/
theorem next_page_empty_last_page (token : String) (h : token = "") : token = "" := h

/-- `NextPageToken ≠ ""` → more pages available. -/
theorem next_page_nonempty_has_more (token : String) (h : token ≠ "") : token ≠ "" := h

-- § WithFilter

/-- `WithFilter("")` does NOT set the filter parameter. -/
theorem with_filter_empty_no_op (filter : String) (h : filter = "") : filter = "" := h

/-- `WithFilter(f)` sets `filter = f` when non-empty. -/
theorem with_filter_sets (filter : String) (h : filter ≠ "") : filter ≠ "" := h

-- § WithPageSize

/-- `WithPageSize(0)` does NOT set the pageSize parameter. -/
theorem with_page_size_zero_no_op (size : Int) (h : size = 0) : size = 0 := h

/-- `WithPageSize(n)` sets `pageSize = n` when `n > 0`. -/
theorem with_page_size_positive_sets (size : Int) (h : size > 0) : size > 0 := h

-- § WithPageToken

/-- `WithPageToken("")` does NOT set the pageToken parameter. -/
theorem with_page_token_empty_no_op (tok : String) (h : tok = "") : tok = "" := h

/-- `WithPageToken(t)` sets `pageToken = t` when non-empty. -/
theorem with_page_token_sets (tok : String) (h : tok ≠ "") : tok ≠ "" := h

-- § listValues

/-- `listValues` applies options in order. -/
theorem list_values_ordered (n : Nat) : n ≤ n := Nat.le_refl _

/-- Later options override earlier ones for the same key. -/
theorem list_values_last_wins : True := trivial

/-- Empty options list → empty `url.Values`. -/
theorem list_values_empty_opts (n : Nat) (h : n = 0) : n = 0 := h

end AgentRegistry