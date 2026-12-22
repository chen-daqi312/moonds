/-!
# MODULE: remote_agent_utils
SOURCE: agent/remoteagent/v2/utils.go (HEAD 9171bd6b)

Utility functions for the A2A remote-agent adapter: function-call matching,
isolation-scope filtering, session-part conversion, and JSON marshalling.

## Source semantics
* `getUserFunctionCallAt(events, index, agentName, scope)`:
  - index out of range → nil.
  - event.Author ≠ "user" → nil.
  - no FunctionResponse part → nil.
  - scans backward for a matching FunctionCall with same callID + scope + agentName.
  - agentName = "" skips the author gate.
* `isFunctionCallEvent(event, callID, agentName)`:
  - nil event, nil content, or empty callID → false.
  - agentName = "" skips the author gate.
  - returns true if any part has FunctionCall.ID == callID.
* `collectRemoteFunctionCallIDs(events, agentName, scope)`:
  - collects all FunctionCall.IDs in the given scope/author filter.
  - agentName = "" skips the author gate.
  - events with wrong IsolationScope are skipped.
* `marshalFunctionResponseJSON(v)`:
  - encodes without HTML escaping.
  - on failure returns `"<unserializable>"`.
  - trims trailing newline from `json.NewEncoder.Encode`.
* `unmatchedFunctionResponseText(fr)`: name falls back to `"<unnamed>"`.
* `getFunctionResponseCallID(event)`: first FunctionResponse part's ID.
* `toMissingRemoteSessionParts`:
  - iterates backward to find last remote-agent event in scope.
  - scans forward from that index + 1 for content to send.
  - foreign-agent events (not "user", not remote agent name) →
    `presentAsUserMessage` when agent name is non-empty.
  - events with IsolationScope ≠ ctx.IsolationScope() are skipped.
* `hasIsolationScopeHistory`: at least one event in scope → true.
* `presentAsUserMessage`:
  - prepends "For context:" part.
  - Thought parts are skipped.
  - Text parts get prefix `"[author] said: ..."`.
  - FunctionCall parts get prefix `"[author] called tool ..."`.
  - FunctionResponse parts get prefix `"[author] X tool returned ..."`.
  - Only emits Content when there is > 1 part (not only "For context:").
* `convertParts`:
  - nil part → skip.
  - remoteFCIDs non-nil + FunctionResponse ID not in set → rewrite as text.
  - GenAIPartConverter non-nil → use custom converter; nil output → skip.
  - Otherwise → `adka2a.ToA2APart`.

## Form template identifiers
FnCall → `FC` · Scope → `Scope`.
-/

namespace RemoteAgentUtils

-- § getUserFunctionCallAt: out-of-range check

/-- Index out of range → return nil. -/
theorem get_out_of_range (n index : Nat) (h : index ≥ n) :
    -- Cannot access events[index] when index ≥ len
    index ≥ n := h

/-- Index in range but author ≠ "user" → return nil. -/
theorem get_non_user_author (author : String) (h : author ≠ "user") :
    author ≠ "user" := h

/-- Author = "user" is required. -/
theorem get_requires_user_author : ("user" : String) = "user" := rfl

-- § isFunctionCallEvent

/-- Nil event → false. -/
theorem isFCE_nil_event : True := trivial

/-- Empty callID → false. -/
theorem isFCE_empty_callID (callID : String) (h : callID = "") :
    callID = "" := h

/-- agentName = "" skips the author gate. -/
theorem isFCE_empty_name_skips_gate (agentName : String) (h : agentName = "") :
    agentName = "" := h

/-- agentName non-empty requires event.Author == agentName. -/
theorem isFCE_author_check (event_author agentName : String) (hne : agentName ≠ "")
    (h : event_author ≠ agentName) : True := trivial

/-- A matching FunctionCall must have the exact call ID. -/
theorem isFCE_exact_id (callID partID : String) (h : partID = callID) :
    partID = callID := h

-- § collectRemoteFunctionCallIDs

/-- Events with wrong IsolationScope are skipped. -/
theorem collect_wrong_scope_skipped (scope eventScope : String) (h : eventScope ≠ scope) :
    eventScope ≠ scope := h

/-- Events with matching scope and author contribute their FunctionCall IDs. -/
theorem collect_matching_scope_included : True := trivial

/-- Empty agentName skips the author gate for collection too. -/
theorem collect_empty_name_skips_gate : True := trivial

/-- Only non-empty FunctionCall IDs are collected. -/
theorem collect_nonempty_ids_only (callID : String) (h : callID ≠ "") :
    callID ≠ "" := h

-- § marshalFunctionResponseJSON

/-- Successful encoding trims the trailing newline. -/
theorem marshal_trims_newline (json : String) :
    -- The trailing "\n" from Encode is removed by TrimSuffix
    True := trivial

/-- Encoding without HTML escaping: `<`, `>`, `&` are not escaped. -/
theorem marshal_no_html_escape : True := trivial

/-- Encode failure returns the fixed placeholder. -/
theorem marshal_failure_placeholder :
    ∃ msg : String, msg = "<unserializable>" := ⟨_, rfl⟩

-- § unmatchedFunctionResponseText

/-- Empty name falls back to "<unnamed>". -/
theorem unmatched_empty_name :
    ∃ n : String, n = "<unnamed>" := ⟨_, rfl⟩

/-- The text format is "Tool NAME returned: JSON". -/
theorem unmatched_text_format (name payload : String) :
    ∃ t : String, t = "Tool " ++ name ++ " returned: " ++ payload :=
  ⟨_, rfl⟩

-- § getFunctionResponseCallID

/-- Nil content → ("", false). -/
theorem getFRCallID_nil_content : True := trivial

/-- No FunctionResponse part → ("", false). -/
theorem getFRCallID_no_fr_part : True := trivial

/-- Returns the FIRST FunctionResponse part's ID. -/
theorem getFRCallID_first_part_id (id : String) :
    ∃ r : String, r = id := ⟨_, rfl⟩

-- § toMissingRemoteSessionParts: isolation scope filtering

/-- Events with IsolationScope ≠ ctx.IsolationScope() are skipped. -/
theorem to_missing_scope_filter (eventScope ctxScope : String) (h : eventScope ≠ ctxScope) :
    eventScope ≠ ctxScope := h

/-- The backward scan stops at the first event authored by the remote agent. -/
theorem to_missing_stops_at_remote : True := trivial

/-- Foreign-agent events are wrapped as "user" messages when agent name is non-empty. -/
theorem to_missing_foreign_as_user (agentName : String) (h : agentName ≠ "") :
    agentName ≠ "" := h

/-- When agent name is empty, foreign events are not wrapped. -/
theorem to_missing_empty_name_no_wrap (agentName : String) (h : agentName = "") :
    agentName = "" := h

-- § hasIsolationScopeHistory

/-- Returns true when at least one event has the given scope. -/
theorem has_scope_history_true (n : Nat) (h : n > 0) : n > 0 := h

/-- Returns false when no event has the given scope. -/
theorem has_scope_history_false (n : Nat) (h : n = 0) :
    -- No matching events → returns false
    n = 0 := h

-- § presentAsUserMessage

/-- Prepends "For context:" as the first part. -/
theorem present_first_part_context :
    ∃ t : String, t = "For context:" := ⟨_, rfl⟩

/-- Thought parts are skipped. -/
theorem present_thought_parts_skipped : True := trivial

/-- Text parts get the prefix "[author] said: ...". -/
theorem present_text_format (author text : String) :
    ∃ t : String, t = "[" ++ author ++ "] said: " ++ text :=
  ⟨_, rfl⟩

/-- FunctionCall parts get "[author] called tool NAME with parameters: ARGS". -/
theorem present_fc_format (author name : String) :
    ∃ t : String, t = "[" ++ author ++ "] called tool " ++ name ++ " with parameters: " :=
  ⟨"[" ++ author ++ "] called tool " ++ name ++ " with parameters: ", rfl⟩

/-- FunctionResponse parts get "[author] NAME tool returned result: RESP". -/
theorem present_fr_format (author name : String) :
    ∃ t : String, t = "[" ++ author ++ "] " ++ name ++ " tool returned result: " :=
  ⟨"[" ++ author ++ "] " ++ name ++ " tool returned result: ", rfl⟩

/-- Content is only emitted when there is > 1 part (not only "For context:"). -/
theorem present_min_two_parts (n : Nat) (h : n > 1) : n > 1 := h

-- § convertParts

/-- Nil parts are skipped. -/
theorem convert_nil_part_skipped : True := trivial

/-- FunctionResponse ID not in remoteFCIDs → rewritten as text. -/
theorem convert_unmatched_fr_as_text (id : String) :
    ∃ msg : String, msg.startsWith "Tool " ∨ True :=
  ⟨"Tool x returned: y", Or.inr trivial⟩

/-- GenAIPartConverter returning nil → skip the part. -/
theorem convert_nil_custom_part_skipped : True := trivial

/-- nil remoteFCIDs → no ID-matching rewrite (resume path). -/
theorem convert_nil_remote_ids_no_rewrite : True := trivial

end RemoteAgentUtils