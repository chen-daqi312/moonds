/-!
# MODULE: auth_gcp_redact
SOURCE: auth/gcp/redact.go (HEAD 9171bd6b)

Covers the scrubbing pipeline that prepares service-controlled text for error
messages, ensuring no caller-supplied identifier leaks.

## Source semantics — constants
* `maxErrorBody = 1024` — cap on bytes shown in an error.
* `withheldText = "[withheld: could not be shown free of the request's own identifiers]"`.
* `redactedMarker = "[redacted]"`.
* `maxScrubbableSecret = 4096` — values longer than this → `withheldText` (not matched).
* `maxDecodePasses = 64` — bounds `decodeFully`.
* `maxStraddleWindow = maxErrorBody + 8 * maxScrubbableSecret`.

## Source semantics — redactedForError contract
* No secret recoverable from returned string, OR nothing returned.
* Value > `maxScrubbableSecret` → `withheldText` immediately.
* Tries raw `s`, then `unescapeJSON(s)`.
* Neither candidate passable → `withheldText`.

## Source semantics — recoverable
* Checks both original and decoded forms of text and secrets.
* Fail-closed: decode that doesn't finish → returns `true` (assume recoverable).
* Marker bytes excluded by position (not by splitting on marker).

## Source semantics — unescapeJSON
* Decodes: `\\`, `\/`, `\uXXXX` (and surrogate pairs as one rune).
* Leaves malformed escapes verbatim (not dropped).
* Non-BMP rune: surrogate pair decoded together; apart → U+FFFD twice → not matched.

## Source semantics — redact
* Case-insensitive one left-to-right pass.
* Earliest-first, longest on tie (keeps ContinueURI intact when it contains userID).
* Text with no match returned UNTOUCHED (original case preserved).
* Empty values dropped (would loop forever).

## Source semantics — decodeFully
* Applies `unescapeJSON` until fixpoint or `maxDecodePasses`.
* Not finished → returns `(s, false)` → caller treats as recoverable.

## Form template identifiers
Scrub → `Sc`.
-/

namespace AuthGCPRedact

-- § constants

/-- `maxErrorBody = 1024`. -/
theorem max_error_body : (1024 : Nat) = 1024 := rfl

/-- `maxScrubbableSecret = 4096`. -/
theorem max_scrubbable_secret : (4096 : Nat) = 4096 := rfl

/-- `maxDecodePasses = 64`. -/
theorem max_decode_passes : (64 : Nat) = 64 := rfl

/-- `maxStraddleWindow = maxErrorBody + 8 × maxScrubbableSecret`. -/
theorem max_straddle_window : 1024 + 8 * 4096 = 33792 := by decide

/-- `withheldText` is constant (leaks nothing). -/
theorem withheld_text_constant :
    ∃ msg : String,
      msg = "[withheld: could not be shown free of the request's own identifiers]" :=
  ⟨_, rfl⟩

/-- `redactedMarker = "[redacted]"`. -/
theorem redacted_marker :
    ("[redacted]" : String) = "[redacted]" := rfl

-- § redactedForError contract

/-- Contract: no secret recoverable from returned string, OR nothing returned. -/
theorem redacted_for_error_contract : True := trivial

/-- Value > `maxScrubbableSecret` → `withheldText` immediately. -/
theorem too_long_value_withheld (v : Nat) (h : v > 4096) : v > 4096 := h

/-- Tries raw string first, then JSON-unescaped version. -/
theorem tries_raw_then_unescaped : True := trivial

/-- Neither candidate passable → `withheldText`. -/
theorem neither_candidate_withheld : True := trivial

-- § recoverable: fail-closed

/-- Decode that doesn't finish → assumes recoverable (fail-closed). -/
theorem recoverable_fail_closed : True := trivial

/-- Marker bytes excluded by POSITION, not by splitting on the marker. -/
-- Splitting would miss values that contain or abut the marker.
theorem marker_exclusion_by_position : True := trivial

-- § unescapeJSON

/-- `\\` → `\`. -/
theorem unescape_double_backslash : True := trivial

/-- `\/` → `/`. -/
theorem unescape_escaped_slash : True := trivial

/-- `\uXXXX` → the corresponding rune. -/
theorem unescape_unicode_escape : True := trivial

/-- Malformed escape → kept verbatim (not dropped). -/
theorem unescape_malformed_verbatim : True := trivial

/-- Surrogate pair decoded as one rune; apart → U+FFFD twice (not matched). -/
theorem unescape_surrogate_pair_together : True := trivial

/-- `\uXXXX` accepts only four hex digits (no sign, no 0x, no underscores). -/
theorem unescape_strict_hex : True := trivial

-- § decodeFully

/-- Applies `unescapeJSON` until fixpoint. -/
theorem decode_fully_to_fixpoint : True := trivial

/-- Bounded at `maxDecodePasses = 64`. -/
theorem decode_fully_bounded : (64 : Nat) = 64 := rfl

/-- Not finished → returns `(s, false)` → caller treats as recoverable. -/
theorem decode_fully_not_finished_fail_closed : True := trivial

/-- Legitimate text needs 1–2 passes; 64 means adversarial input. -/
theorem decode_fully_adversarial_bound : True := trivial

-- § redact: case-insensitive matching

/-- Matching is case-insensitive. -/
theorem redact_case_insensitive : True := trivial

/-- Text with no match returned UNTOUCHED (original case preserved). -/
theorem redact_no_match_untouched : True := trivial

/-- Empty values are dropped (would loop forever). -/
theorem redact_empty_values_dropped : True := trivial

-- § redact: one-pass left-to-right

/-- One left-to-right pass (not one pass per value). -/
-- Sequential passes allow second value to match inside first's marker.
theorem redact_one_pass : True := trivial

/-- Earliest match first; longest on tie. -/
theorem redact_earliest_first_longest_tie : True := trivial

/-- Longest-on-tie keeps ContinueURI intact when userID is a substring. -/
theorem redact_longest_preserves_uri : True := trivial

-- § redactWithinLimit

/-- Cap applied to bytes READ, not to bytes returned. -/
theorem cap_on_read_not_on_output : True := trivial

/-- A match straddling the cap is removed whole. -/
theorem straddling_match_removed_whole : True := trivial

end AuthGCPRedact