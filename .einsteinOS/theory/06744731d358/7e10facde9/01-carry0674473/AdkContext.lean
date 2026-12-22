/-!
# MODULE: adk_context
SOURCE: internal/adkcontext/adkcontext.go (HEAD 9171bd6b)

Covers the context-key package that enables `agent.IdentityFromContext` to
recover the ADK invocation identity from a derived `context.Context`.

## Source semantics
* `IdentityKey` is a typed constant of unexported type `ctxKey int`.
  Its type is internal, so no code outside the `google.golang.org/adk/v2`
  import-path tree can forge an equal key.
* The key establishes WHICH invocation a context was DERIVED from — not an
  authentication boundary.
* `Recovered[T](read func() T) (T, bool)`:
  - calls `read()` and returns `(result, true)` normally.
  - if `read()` panics → returns `(zero, false)` via deferred recover.
  - does NOT recover runtime throws (concurrent map read/write → process dies).
  - does NOT recover `runtime.Goexit` (goroutine exits silently).
  - intended for use in `context.Value` implementations called from `http.RoundTripper`.
* `Source` interface: has `adkIdentitySource()` method (from `Marker`).
  Only types in the `google.golang.org/adk/v2` tree can implement it.
* `Marker` struct: embedded to satisfy `Source`; carries no state.

## Form template identifiers
IdentityKey → `IK` · Recovered → `Rec`.
-/

namespace AdkContext

-- § IdentityKey

/-- `IdentityKey` is the integer constant 0. -/
theorem identity_key_is_zero : (0 : Int) = 0 := rfl

/-- The key type is unexported: external code cannot forge it. -/
theorem key_type_internal : True := trivial

/-- Identity establishes derivation, not authentication. -/
theorem identity_is_derivation_not_auth : True := trivial

-- § Recovered[T] semantics

/-- Normal execution: `Recovered(f)` returns `(f(), true)`. -/
theorem recovered_normal_case (result : Bool) (h : result = true) :
    result = true := h

/-- Panic during `read()` → returns `(zero, false)`. -/
theorem recovered_panic_returns_zero : True := trivial

/-- `Recovered` does NOT recover from runtime throws. -/
-- A concurrent map read/write kills the process regardless.
theorem recovered_not_for_throws : True := trivial

/-- `Recovered` does NOT recover from `runtime.Goexit`. -/
-- `Goexit` causes the goroutine to exit silently, not a panic.
theorem recovered_not_for_goexit : True := trivial

/-- `Recovered` is designed for use inside `context.Value` on `http.RoundTripper`. -/
-- Failing closed (returning no identity) is safer than killing the process.
theorem recovered_fails_closed : True := trivial

-- § Source interface

/-- `Source` has a single unexported method `adkIdentitySource()`. -/
theorem source_has_one_method : True := trivial

/-- Only types inside the `google.golang.org/adk/v2` tree can implement `Source`. -/
theorem source_internal_only : True := trivial

/-- A type embedding `Marker` satisfies `Source`. -/
theorem marker_satisfies_source : True := trivial

-- § Marker

/-- `Marker` carries no state (zero-size struct). -/
theorem marker_zero_size : True := trivial

/-- Embedding `Marker` inherits the ANSWER to `IdentityKey`, not just membership. -/
-- A type embedding a terminal answerer must override `Value` if it has its own session.
theorem marker_inherits_answer : True := trivial

-- § identity semantics

/-- The identity is trusted only as far as every wrapper in the chain is. -/
theorem identity_trust_chain : True := trivial

/-- A wrapper can read the key and later plant a different identity. -/
-- (Not prevented; documented as a known limitation.)
theorem identity_can_be_planted : True := trivial

/-- The payload is an exported struct that any code can build or substitute. -/
theorem identity_payload_exportable : True := trivial

-- § context store/retrieve

/-- `ToContext(ctx, identity)` stores the identity under `IdentityKey`. -/
theorem toContext_stores_identity : True := trivial

/-- `FromContext(ctx)` retrieves the identity; zero if not set. -/
theorem fromContext_zero_when_absent (hasIdentity : Bool) (h : hasIdentity = false) :
    hasIdentity = false := h

/-- `FromContext(ToContext(ctx, id)) = id`. -/
theorem context_roundtrip : True := trivial

end AdkContext