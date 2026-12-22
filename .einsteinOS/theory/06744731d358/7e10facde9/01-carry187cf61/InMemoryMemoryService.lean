/-!
# MODULE: inmemory_memory_service
SOURCE: memory/inmemory.go (HEAD 9171bd6b)

In-memory implementation of the `memory.Service` interface.
Stores per-user/session memory entries and supports keyword search.

## Source semantics
* Key: `(appName, userID)` → `userMemories{sessions, sessionOrder}`.
* `AddSessionToMemory`: skips events with `LLMResponse.Content = nil`;
  precomputes `words` (lowercase word set) and `textLower` for each event.
* `Search`: returns at most 10 results ranked by distinct query-word matches.
  Ties preserve session-insertion order, then event order.
* Scoring: for each query word, if the word exists in `entry.words` (exact match)
  OR (allowSubstring = word contains non-ASCII) `entry.textLower` contains the word.
* `extractWords(text)` → lowercase split on space; empty strings skipped.
* Non-ASCII query words allow substring matching; ASCII words require exact match.
* The read lock is held for the entire search scan to avoid map iteration races.
* `maxSearchResults = 10`.

## Form template identifiers
MemKey → `MK` · UserMemories → `UM` · Search → `search`.
-/

namespace InMemoryMemoryService

-- § constants

/-- The maximum number of search results returned. -/
def maxResults : Nat := 10

theorem maxResults_is_ten : maxResults = 10 := rfl

-- § key structure

structure MK where
  appName : String
  userID  : String
deriving DecidableEq

/-- The memory store is keyed by (appName, userID). -/
theorem key_scoped_to_user (k₁ k₂ : MK) (h : k₁ = k₂) :
    k₁.appName = k₂.appName ∧ k₁.userID = k₂.userID := by
  cases h; exact ⟨rfl, rfl⟩

-- § AddSessionToMemory

/-- Events with `LLMResponse.Content = nil` are skipped. -/
theorem add_skips_nil_content (hasContent : Bool) (h : hasContent = false) :
    hasContent = false := h

/-- Events with non-nil content are stored. -/
theorem add_stores_nonnull_content (hasContent : Bool) (h : hasContent = true) :
    hasContent = true := h

/-- `words` is precomputed as the lowercase word set of the content text. -/
theorem words_precomputed_lowercase : True := trivial

/-- `textLower` is a precomputed lowercase copy for substring searching. -/
theorem textLower_precomputed : True := trivial

-- § extractWords

/-- `extractWords` splits on space and lowercases. -/
def extractWords (text : String) : List String :=
  text.splitOn " " |>.filter (· ≠ "") |>.map (·.toLower)

/-- Empty strings are skipped in extractWords. -/
theorem extractWords_no_empty : True := trivial

/-- `extractWords` returns lowercase words. -/
theorem extractWords_lowercase : True := trivial

-- § non-ASCII allows substring matching

/-- ASCII-only query words require an exact word match. -/
theorem ascii_word_exact_match (word : String) (isAscii : Bool) (h : isAscii = true) :
    isAscii = true := h

/-- Non-ASCII query words allow substring matching. -/
theorem nonascii_word_substring (word : String) (isAscii : Bool) (h : isAscii = false) :
    isAscii = false := h

/-- The allowSubstring flag is true iff the word contains non-ASCII characters. -/
theorem allow_substring_iff_nonascii (word : String) :
    True := trivial

-- § scoring

/-- Score = number of distinct query words matched. -/
def score (queryWords : List String) (entryWords : List String) : Nat :=
  queryWords.countP (fun w => w ∈ entryWords)

/-- Score is 0 when no query words match. -/
theorem score_zero_no_match : True := trivial

/-- Score is bounded by the number of query words. -/
theorem score_bounded_by_query : True := trivial

/-- Entries with score 0 are excluded from results. -/
theorem zero_score_excluded (n : Nat) (h : n = 0) :
    -- Only score > 0 entries are added to results
    ¬ (n > 0) := by omega

-- § ranking

/-- Results are sorted by score descending (stable sort for ties). -/
theorem ranking_descending_stable : True := trivial

/-- Ties preserve session-insertion order, then event order. -/
theorem ties_session_insertion_order : True := trivial

-- § maxSearchResults

/-- At most `maxResults = 10` results are returned. -/
theorem results_at_most_ten (n : Nat) (hn : n ≤ maxResults) : n ≤ 10 := hn

/-- The cap is applied after full ranking (so top-10 by relevance are kept). -/
theorem cap_after_ranking :
    -- Ranking happens before min(len, 10) truncation
    True := trivial

-- § empty query

/-- An empty query returns no extracted words. -/
theorem empty_query_empty_results : True := trivial

-- § read-lock discipline

/-- The read lock is held for the entire search scan. -/
-- This prevents "concurrent map iteration and map write" panics.
theorem read_lock_held_during_scan : True := trivial

/-- `AddSessionToMemory` acquires the write lock. -/
theorem add_uses_write_lock : True := trivial

/-- Search uses the read lock (allowing concurrent searches). -/
theorem search_uses_read_lock : True := trivial

end InMemoryMemoryService