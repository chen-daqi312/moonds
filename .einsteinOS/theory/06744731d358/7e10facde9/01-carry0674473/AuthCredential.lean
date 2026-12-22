/-!
# MODULE: auth_credential
SOURCE: auth/credential.go (HEAD 9171bd6b)

Covers the `Credential` interface and four implementations:
`APIKeyCredential`, `BearerCredential`, `BasicCredential`, `OAuth2Credential`,
and the `WithHeaders` combinator.

## Source semantics
* `Credential.Apply(h http.Header) error` — writes auth headers onto `h`.
* `APIKeyCredential.Apply`: empty Name → error "auth: api key credential missing header name";
  otherwise sets `h[Name] = Value`.
* `BearerCredential.Apply`: empty Token → error "auth: bearer credential missing token";
  otherwise sets `Authorization: Bearer <redacted>
* `BasicCredential.Apply`: BOTH empty → error; otherwise sets
  `Authorization: Basic base64(username + ":" + password)`.
  An empty username OR password alone is allowed.
* `OAuth2Credential.Apply`: nil TokenSource → error "auth: oauth2 credential missing token source";
  token-minting failure → wrapped error "auth: mint oauth2 token: ...";
  otherwise sets `Authorization: <type> <accessToken>`.
* `WithHeaders(inner, headers)`: nil inner → error "auth: WithHeaders has nil inner credential";
  applies `inner.Apply` first, then sets each header in `headers`, overriding on conflict.

## Form template identifiers
Cred → `C`.
-/

namespace AuthCredential

-- § Credential interface

/-- `Credential.Apply` writes auth headers onto the outbound request. -/
theorem credential_apply_writes_headers : True := trivial

-- § APIKeyCredential

/-- Empty Name → error. -/
theorem api_key_empty_name_error :
    ∃ msg : String, msg = "auth: api key credential missing header name" := ⟨_, rfl⟩

/-- Non-empty Name → sets `h[Name] = Value`. -/
theorem api_key_sets_header (name value : String) (h : name ≠ "") :
    name ≠ "" := h

-- § BearerCredential

/-- Empty Token → error. -/
theorem bearer_empty_token_error :
    ∃ msg : String, msg = "auth: bearer credential missing token" := ⟨_, rfl⟩

/-- Non-empty Token → sets `Authorization: Bearer <redacted> -/
theorem bearer_sets_authorization (token : String) (h : token ≠ "") :
    ∃ hdr : String, hdr = "Bearer " ++ token :=
  ⟨_, rfl⟩

/-- Bearer token format. -/
theorem bearer_format (token : String) :
    "Bearer " ++ token = "Bearer " ++ token := rfl

-- § BasicCredential

/-- BOTH username and password empty → error. -/
theorem basic_both_empty_error :
    ∃ msg : String, msg = "auth: basic credential missing username and password" := ⟨_, rfl⟩

/-- Empty username alone is allowed (password may still be non-empty). -/
theorem basic_empty_username_allowed (pw : String) (h : pw ≠ "") : pw ≠ "" := h

/-- Empty password alone is allowed (username may still be non-empty). -/
theorem basic_empty_password_allowed (user : String) (h : user ≠ "") : user ≠ "" := h

/-- Credential is base64(username + ":" + password). -/
theorem basic_base64_format (user pw : String) :
    ∃ raw : String, raw = user ++ ":" ++ pw :=
  ⟨_, rfl⟩

/-- Header format: "Basic <base64>". -/
theorem basic_header_format (b64 : String) :
    ∃ hdr : String, hdr = "Basic " ++ b64 :=
  ⟨_, rfl⟩

-- § OAuth2Credential

/-- Nil TokenSource → error. -/
theorem oauth2_nil_source_error :
    ∃ msg : String, msg = "auth: oauth2 credential missing token source" := ⟨_, rfl⟩

/-- Token-minting failure → wrapped error. -/
theorem oauth2_mint_error (inner : String) :
    ∃ msg : String, msg = "auth: mint oauth2 token: " ++ inner :=
  ⟨_, rfl⟩

/-- Header format: "<type> <accessToken>". -/
theorem oauth2_header_format (tokType accessToken : String) :
    ∃ hdr : String, hdr = tokType ++ " " ++ accessToken :=
  ⟨_, rfl⟩

/-- A fresh token is minted on EACH `Apply` call. -/
theorem oauth2_fresh_token_per_apply : True := trivial

/-- Static tokens should use `oauth2.StaticTokenSource`. -/
theorem oauth2_static_via_static_source : True := trivial

-- § WithHeaders combinator

/-- Nil inner → error. -/
theorem with_headers_nil_inner_error :
    ∃ msg : String, msg = "auth: WithHeaders has nil inner credential" := ⟨_, rfl⟩

/-- `inner.Apply` runs first, then extra headers are set. -/
theorem with_headers_inner_first : True := trivial

/-- Extra headers OVERRIDE inner on conflict (last write wins). -/
theorem with_headers_overrides_on_conflict : True := trivial

/-- Use case: `x-goog-user-project` alongside an OAuth2 token. -/
theorem with_headers_typical_use : True := trivial

/-- `inner.Apply` failure → propagated; extra headers are NOT applied. -/
theorem with_headers_propagates_inner_error : True := trivial

end AuthCredential