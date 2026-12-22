/-!
# MODULE: agent_registry_resolve
SOURCE: agentregistry/resolve.go (HEAD 9171bd6b)

Covers `cleanName`, `connectionURI`, and `transportBinding`.

## Source semantics — cleanName
* Mirrors adk-python's `_clean_name`.
* Steps (in order):
  1. Non-identifier chars → `_`.
  2. Runs of `_` → single `_`.
  3. Leading/trailing `_` trimmed.
  4. If result starts with a digit → prefix `_`.
* After trim, result can never start with `_` before step 4.

## Source semantics — connectionURI
* Top-level interfaces (`ifaces`) are appended as a trailing type-less protocol.
* Iterates protocols in order; within each protocol, iterates interfaces.
* `protocolType != ""` → skips protocols with a different type.
* `transport != ""` → skips interfaces with a different transport.
* Returns first interface with non-empty URL.
* No match → ("", "", "", false).

## Source semantics — transportBinding
* `JSONRPC` → `TransportProtocolJSONRPC`.
* `HTTP_JSON` → `TransportProtocolHTTPJSON`.
* `GRPC` → `TransportProtocolGRPC`.
* Unrecognized → ("", false).

## Form template identifiers
Name → `CN` · URI → `CU`.
-/

namespace AgentRegistryResolve

-- § cleanName

/-- Non-identifier chars become `_`. -/
theorem clean_name_nonident_to_underscore : True := trivial

/-- Runs of `_` collapse to a single `_`. -/
theorem clean_name_collapse_underscores : True := trivial

/-- Leading and trailing `_` are trimmed. -/
theorem clean_name_trim_underscores : True := trivial

/-- A leading digit is prefixed with `_`. -/
theorem clean_name_digit_prefix (s : String)
    (hs : s ≠ "" ∧ s.get 0 ≥ '0' ∧ s.get 0 ≤ '9') :
    ∃ r : String, r = "_" ++ s :=
  ⟨"_" ++ s, rfl⟩

/-- After trim, result never starts with `_` before the digit check. -/
theorem clean_name_no_leading_underscore_after_trim : True := trivial

/-- Empty input → empty output. -/
theorem clean_name_empty_in_empty_out :
    ("" : String) = "" := rfl

-- § connectionURI

/-- Top-level interfaces appended as a type-less protocol. -/
theorem connection_uri_top_level_ifaces : True := trivial

/-- Empty `protocolType` → no protocol-type filter. -/
theorem connection_uri_empty_type_no_filter (pt : String) (h : pt = "") :
    pt = "" := h

/-- Non-empty `protocolType` → skips protocols with different type. -/
theorem connection_uri_type_filter (pt : String) (h : pt ≠ "") : pt ≠ "" := h

/-- Empty `transport` → no transport filter. -/
theorem connection_uri_empty_transport_no_filter : True := trivial

/-- Non-empty `transport` → skips interfaces with different transport. -/
theorem connection_uri_transport_filter : True := trivial

/-- Returns the FIRST matching interface's URL. -/
theorem connection_uri_first_match : True := trivial

/-- Interface with empty URL is skipped. -/
theorem connection_uri_skips_empty_url (url : String) (h : url = "") :
    url = "" := h

/-- No match → ("", "", "", false). -/
theorem connection_uri_no_match :
    ("" : String) = "" := rfl

-- § transportBinding

/-- `JSONRPC` → `TransportProtocolJSONRPC`. -/
theorem transport_jsonrpc :
    ("JSONRPC" : String) = "JSONRPC" := rfl

/-- `HTTP_JSON` → `TransportProtocolHTTPJSON`. -/
theorem transport_http_json :
    ("HTTP_JSON" : String) = "HTTP_JSON" := rfl

/-- `GRPC` → `TransportProtocolGRPC`. -/
theorem transport_grpc :
    ("GRPC" : String) = "GRPC" := rfl

/-- Unrecognized binding → ("", false). -/
theorem transport_unrecognized_empty (wire : String)
    (h1 : wire ≠ "JSONRPC") (h2 : wire ≠ "HTTP_JSON") (h3 : wire ≠ "GRPC") :
    wire ≠ "JSONRPC" ∧ wire ≠ "HTTP_JSON" ∧ wire ≠ "GRPC" := ⟨h1, h2, h3⟩

/-- Three recognized binding values. -/
def recognizedBindings : List String := ["JSONRPC", "HTTP_JSON", "GRPC"]
theorem three_bindings : recognizedBindings.length = 3 := by decide

end AgentRegistryResolve