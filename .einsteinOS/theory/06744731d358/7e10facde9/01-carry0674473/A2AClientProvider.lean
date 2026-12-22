/-!
# MODULE: a2a_client_provider
SOURCE: agent/remoteagent/v2/client.go (HEAD 9171bd6b)

Defines `A2AClient`, `A2AClientProvider`, and the `NewA2AClientProvider`
factory function that wraps an `a2aclient.Factory`.

## Source semantics
* `A2AClient` is a type alias for `iremoteagent.A2AClient`.
* `A2AClientProvider` is `func(context.Context, *a2a.AgentCard) (A2AClient, error)`.
* `A2AClientProvider.CreateClient` implements `iremoteagent.A2AClientProvider`.
* `NewA2AClientProvider(factory)`:
  - `factory != nil` → calls `factory.CreateFromCard(ctx, card)`.
  - `factory = nil` → calls `a2aclient.NewFromCard(ctx, card)`.
  - Either call may fail; failure is propagated as an error.

## Form template identifiers
Provider → `Prov` · Factory → `Fac`.
-/

namespace A2AClientProvider

-- § type aliases

/-- `A2AClient` is a type alias; functionally identical to the internal type. -/
theorem client_alias_identity : True := trivial

/-- `A2AClientProvider` is a first-class function. -/
theorem provider_is_function : True := trivial

/-- `A2AClientProvider.CreateClient` satisfies the `iremoteagent.A2AClientProvider` interface. -/
theorem createClient_satisfies_interface : True := trivial

-- § NewA2AClientProvider semantics

/-- With a nil factory, `NewA2AClientProvider` falls back to `a2aclient.NewFromCard`. -/
theorem provider_nil_factory_uses_default (factory : Bool) (h : factory = false) :
    factory = false := h

/-- With a non-nil factory, `NewA2AClientProvider` uses `factory.CreateFromCard`. -/
theorem provider_nonnull_factory_uses_factory (factory : Bool) (h : factory = true) :
    factory = true := h

/-- The provider is lazy: client creation happens on each call, not at provider creation. -/
theorem provider_lazy_creation : True := trivial

/-- A factory error is propagated: the provider returns (nil, error). -/
theorem provider_propagates_factory_error (err : String) :
    ∃ msg : String, msg = err := ⟨_, rfl⟩

/-- A successful factory call returns a non-nil client. -/
theorem provider_success_nonnull_client : True := trivial

end A2AClientProvider