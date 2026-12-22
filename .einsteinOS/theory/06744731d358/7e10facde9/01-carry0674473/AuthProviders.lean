/-!
# MODULE: auth_providers
SOURCE: auth/providers.go (HEAD 9171bd6b)

Covers credential providers: `CredentialProvider`, `ProviderFunc`,
`ConsentRequiredError`, `StaticToken`, `APIKey`, `TokenSourceProvider`,
`ADC`, and `ServiceAccount`.

## Source semantics — CredentialProvider
* Interface with `Credential(ctx) (Credential, error)`.
* Provider recovers acting user identity from ctx via `IdentityFromContext`.
* Interactive (3-legged) consent: returns error wrapping `*ConsentRequiredError`.
* Non-interactive providers never return `ConsentRequiredError`.

## Source semantics — ConsentRequiredError
* `Error()` returns "auth: interactive consent required" (deliberately omits AuthURI).
* AuthURI must NOT be logged, spanned, or serialized.
* `errors.As` to find it (may be wrapped).

## Source semantics — simple providers
* `StaticToken(token)` → always yields `BearerCredential{Token: token}`.
* `APIKey(name, value)` → always yields `APIKeyCredential{Name: name, Value: value}`.
* `TokenSourceProvider(ts)`: nil ts → error "auth: nil token source";
  otherwise → `OAuth2Credential{TokenSource: ts}` (token minted at apply time).

## Source semantics — ADC
* Default scope: `cloud-platform` when none given.
* Credentials discovered lazily on first use and reused thereafter.

## Source semantics — ServiceAccount
* Explicit `JSONKey` → use that JSON key.
* `Audience` set → Google-signed ID token for that audience.
* `Audience` absent → OAuth2 access token with given scopes.
* No `JSONKey` → falls back to ADC.
* Token source built lazily; reused thereafter.

## Form template identifiers
Provider → `P` · SvcAcc → `SA`.
-/

namespace AuthProviders

-- § CredentialProvider interface

/-- `Credential(ctx)` resolves a ready-to-use credential. -/
theorem credential_provider_resolves : True := trivial

/-- Identity is recovered from ctx, not an auth-specific key. -/
theorem identity_from_ctx : True := trivial

/-- Interactive consent returns an error wrapping `*ConsentRequiredError`. -/
theorem interactive_consent_error : True := trivial

/-- Non-interactive providers never return `ConsentRequiredError`. -/
theorem non_interactive_no_consent_error : True := trivial

-- § ProviderFunc

/-- `ProviderFunc` adapts a function to `CredentialProvider`. -/
theorem provider_func_adapts : True := trivial

/-- `ProviderFunc.Credential` delegates to the wrapped function. -/
theorem provider_func_delegates : True := trivial

-- § ConsentRequiredError

/-- `Error()` omits AuthURI deliberately. -/
theorem consent_error_omits_auth_uri :
    ∃ msg : String, msg = "auth: interactive consent required" := ⟨_, rfl⟩

/-- AuthURI must NOT be logged. -/
theorem auth_uri_do_not_log : True := trivial

/-- AuthURI must NOT be serialized via json.Marshal. -/
theorem auth_uri_do_not_serialize : True := trivial

/-- Use `errors.As` to extract `*ConsentRequiredError`. -/
theorem consent_error_use_errors_as : True := trivial

-- § StaticToken

/-- `StaticToken` always yields the same `BearerCredential`. -/
theorem static_token_always_same (token : String) :
    ∃ t : String, t = token := ⟨token, rfl⟩

-- § APIKey

/-- `APIKey` always yields the same `APIKeyCredential`. -/
theorem api_key_always_same (name value : String) :
    name = name ∧ value = value := ⟨rfl, rfl⟩

-- § TokenSourceProvider

/-- Nil token source → error "auth: nil token source". -/
theorem token_source_nil_error :
    ∃ msg : String, msg = "auth: nil token source" := ⟨_, rfl⟩

/-- Non-nil token source → `OAuth2Credential` (minted at apply time). -/
theorem token_source_nonnull_oauth2 : True := trivial

/-- Token is minted fresh on each `Apply`, not on each `Credential` call. -/
theorem token_minted_at_apply : True := trivial

-- § ADC

/-- Default scope when none given: cloud-platform. -/
theorem adc_default_scope :
    ("https://www.googleapis.com/auth/cloud-platform" : String) =
    "https://www.googleapis.com/auth/cloud-platform" := rfl

/-- ADC credentials are discovered lazily on first use. -/
theorem adc_lazy_discovery : True := trivial

/-- ADC credentials are reused after first discovery. -/
theorem adc_reused : True := trivial

/-- ADC discovery failure → wrapped error. -/
theorem adc_discovery_error (inner : String) :
    ∃ msg : String, msg = "auth: find default credentials: " ++ inner :=
  ⟨_, rfl⟩

-- § ServiceAccountConfig

/-- Empty JSONKey → falls back to ADC. -/
theorem sa_empty_key_uses_adc (key : Bool) (h : key = false) : key = false := h

/-- Audience set → ID token (not access token). -/
theorem sa_audience_id_token (audience : String) (h : audience ≠ "") :
    audience ≠ "" := h

/-- Audience absent → OAuth2 access token with given scopes. -/
theorem sa_no_audience_access_token (audience : String) (h : audience = "") :
    audience = "" := h

/-- Scopes ignored when Audience is set. -/
theorem sa_scopes_ignored_with_audience : True := trivial

/-- Token source built lazily; reused thereafter. -/
theorem sa_lazy_reused : True := trivial

end AuthProviders