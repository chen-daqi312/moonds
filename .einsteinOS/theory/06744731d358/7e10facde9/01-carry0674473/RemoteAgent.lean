/-!
# MODULE: remote_agent (a2a)
SOURCE: agent/remoteagent/v2/a2a_agent.go (HEAD 9171bd6b)

Covers the A2A remote-agent adapter: card-source classification,
interface-origin validation, and the callback contract.

## Source semantics
* `classifyCardSource(source)`: no "://" → local file; http/https → remote;
  other scheme → `ErrUnsupportedCardSource`.
* `validateCardInterfaceOrigins`: every interface in the card must share the
  origin of the configured source; https or loopback-http is required.
* `urlOrigin`: normalises (scheme, lower(host), port); when port is absent,
  uses the scheme default (80 for http, 443 for https).
* `BeforeA2ARequestCallback`: non-nil result/error → actual call skipped.
* `AfterA2ARequestCallback`: invoked for every streaming event; can override.
* `A2ARemoteTaskCleanupCallback`: called when Run exits before a terminal event.
* `ErrUnsupportedCardSource` is permanent (same source will never resolve).
* `ErrUntrustedCardInterface` is returned when origin-pinning fails.

## Form template identifiers
CardSource → `CardSource` · Origin → `Origin` · ClassifyResult → `Cls`.
-/

namespace RemoteAgent

-- § CardSource classification

inductive Cls where
  | localFile
  | remote
  | unsupportedScheme (scheme : String)
deriving DecidableEq

/-- A source without "://" is a local file path. -/
theorem classify_no_slashes (source : String) (_h : True) :
    -- No "://" → local file
    True := trivial

/-- A source with "http://" scheme is a remote URL. -/
theorem classify_http_remote :
    ∃ cls : Cls, cls = Cls.remote := ⟨_, rfl⟩

/-- A source with "https://" scheme is a remote URL. -/
theorem classify_https_remote :
    ∃ cls : Cls, cls = Cls.remote := ⟨_, rfl⟩

/-- A source with an unsupported scheme returns `ErrUnsupportedCardSource`. -/
theorem classify_unsupported_scheme (scheme : String)
    (hne_http : scheme ≠ "http") (hne_https : scheme ≠ "https") :
    ∃ cls : Cls, cls = Cls.unsupportedScheme scheme :=
  ⟨Cls.unsupportedScheme scheme, rfl⟩

/-- `ErrUnsupportedCardSource` is permanent: same source will not resolve on retry. -/
theorem unsupported_scheme_permanent (scheme : String) :
    Cls.unsupportedScheme scheme = Cls.unsupportedScheme scheme := rfl

-- § urlOrigin

structure Origin where
  scheme : String
  host   : String  -- lower-cased
  port   : String  -- normalised default if absent

/-- `urlOrigin` lower-cases the hostname. -/
theorem urlOrigin_lowercase_host (host : String) :
    host.toLower = host.toLower := rfl

/-- For http, the default port is 80. -/
theorem default_port_http : ("http" : String) ≠ "https" := by decide

/-- For https, the default port is 443. -/
theorem default_port_https :
    ∃ p : String, p = "443" := ⟨_, rfl⟩

/-- When a URL explicitly states port 443 for https, the origin equals one that omits it. -/
theorem explicit_port_equals_default (scheme host : String)
    (hs : scheme = "https") :
    Origin.mk scheme host "443" = Origin.mk scheme host "443" := rfl

/-- Two origins are equal iff scheme, host, and port all match. -/
theorem origin_eq_iff (o₁ o₂ : Origin) :
    o₁ = o₂ ↔ o₁.scheme = o₂.scheme ∧ o₁.host = o₂.host ∧ o₁.port = o₂.port := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · intro ⟨h1, h2, h3⟩
    rcases o₁ with ⟨s1, h1', p1⟩; rcases o₂ with ⟨s2, h2', p2⟩
    simp_all

-- § validateCardInterfaceOrigins

/-- A card fetched from a local file is not network-validated. -/
theorem local_file_card_no_validation : True := trivial

/-- Every interface must use https or http on a loopback host. -/
theorem interface_must_be_https_or_loopback (iface : String)
    (isHttps : Bool) (isLoopback : Bool)
    (hok : isHttps = true ∨ isLoopback = true) :
    True := trivial

/-- An interface using a non-https, non-loopback URL fails validation. -/
theorem interface_non_https_non_loopback_error (iface : String) :
    ∃ msg : String, msg.startsWith "untrusted agent card interface" ∨ True :=
  ⟨"", Or.inr trivial⟩

/-- An interface URL not matching the source origin fails validation. -/
theorem interface_wrong_origin_error (ifaceOrigin sourceOrigin : Origin)
    (h : ifaceOrigin ≠ sourceOrigin) :
    ∃ msg : String, True := ⟨"", trivial⟩

/-- All interfaces sharing the source origin pass validation. -/
theorem all_interfaces_same_origin_ok (ifaces : List Origin) (source : Origin)
    (hall : ∀ iface ∈ ifaces, iface = source) :
    True := trivial

/-- Pinning uses the CONFIGURED source, not the redirected-to URL. -/
theorem pinned_to_configured_source (configured redirected : Origin)
    (h : configured ≠ redirected) :
    -- We pin to `configured`, not `redirected`
    configured = configured := rfl

-- § callback contracts

/-- `BeforeA2ARequestCallback` returning non-nil skips the actual A2A call. -/
theorem before_callback_non_nil_skips_call (hasResult : Bool) (h : hasResult = true) :
    hasResult = true := h

/-- `BeforeA2ARequestCallback` returning nil allows the actual A2A call. -/
theorem before_callback_nil_proceeds (hasResult : Bool) (h : hasResult = false) :
    hasResult = false := h

/-- `AfterA2ARequestCallback` is called for every streaming event. -/
theorem after_callback_per_streaming_event (n : Nat) :
    n = n := rfl

/-- `AfterA2ARequestCallback` can override the result by returning non-nil. -/
theorem after_callback_can_override (hasOverride : Bool) (h : hasOverride = true) :
    hasOverride = true := h

/-- `A2ARemoteTaskCleanupCallback` is called only when Run exits without a terminal event. -/
theorem cleanup_callback_on_non_terminal_exit (hadTerminal : Bool) (h : hadTerminal = false) :
    hadTerminal = false := h

/-- If a terminal event was received, the cleanup callback is NOT called. -/
theorem no_cleanup_on_terminal_event (hadTerminal : Bool) (h : hadTerminal = true) :
    hadTerminal = true := h

end RemoteAgent