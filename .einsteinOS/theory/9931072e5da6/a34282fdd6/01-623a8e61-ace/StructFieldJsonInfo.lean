/-!
# MODULE: struct_field_json_info
SOURCES: internal/util/util.go
Generic helpers shared by the JSON Schema package: key-ordered map iteration
(`Sorted`, `KeySlice`), the interpretation of a struct field's `json` tag
(`FieldJSONInfo`), and error wrapping (`Wrapf`).

## Source semantics
* `KeySlice` returns every key of the map exactly once (any order).
* `Sorted` visits entries in ascending key order and stops right after the first
  `yield` that returns false.
* `FieldJSONInfo`: an unexported field is omitted and nothing else is populated; an
  exported field without a tag is named by its Go name with no settings; otherwise
  the tag is cut at the first comma: the name `-` with no comma omits the field,
  `-,` names it `-`, an empty name keeps the Go name, and the comma-separated rest
  (if non-empty) becomes the set of settings such as `omitempty`.
* `Wrapf` leaves a nil error nil and otherwise prefixes the message while keeping
  the original error reachable through `%w`.

## Form template identifiers
KeySlice → `keySlice`; Sorted → `sortedKeys` + `visit` (the yield loop);
JSONInfo → `JSONInfo` {Omit → omitted, Name → name, Settings → settings};
reflect.StructField → `Field` {Name → name, IsExported → exported, Tag.Lookup("json") → tag};
strings.Cut(tag, ",") → `cut`; strings.Split(rest, ",") → `splitComma`;
FieldJSONInfo → `fieldJSONInfo`; Wrapf → `wrapf` over `Err` (a %w chain of messages).
Strings are modelled as `List Char`; maps as association lists with distinct keys.
-/

namespace EinsteinOS.Util

-- § KeySlice

/-- `KeySlice`: the keys of the map. -/
def keySlice {K V : Type} (m : List (K × V)) : List K := m.map Prod.fst

/-- `KeySlice` returns one key per entry. -/
theorem keySlice_length {K V : Type} (m : List (K × V)) : (keySlice m).length = m.length := by
  simp [keySlice]

/-- A key is in `KeySlice m` exactly when the map has an entry for it. -/
theorem mem_keySlice {K V : Type} (m : List (K × V)) (k : K) :
    k ∈ keySlice m ↔ ∃ v, (k, v) ∈ m := by
  simp [keySlice]

/-- `KeySlice` of a map with distinct keys has no duplicates. -/
theorem keySlice_nodup {K V : Type} (m : List (K × V)) (h : (m.map Prod.fst).Nodup) :
    (keySlice m).Nodup := h

-- § Sorted iteration

/-- The key order used by `Sorted` (`slices.Sort` on a `cmp.Ordered` key). -/
def sortedKeys {K V : Type} (le : K → K → Bool) (m : List (K × V)) : List K :=
  (keySlice m).mergeSort le

/-- The loop `for _, k := range keys { if !yield(k, m[k]) { break } }`:
    the keys handed to `yield`, in order. -/
def visit {K : Type} (yield : K → Bool) : List K → List K
  | [] => []
  | k :: ks => if yield k then k :: visit yield ks else [k]

/-- `Sorted` hands its keys to `yield` in ascending order. -/
theorem sortedKeys_sorted {K V : Type} (le : K → K → Bool)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (total : ∀ a b, (le a b || le b a) = true) (m : List (K × V)) :
    (sortedKeys le m).Pairwise (fun a b => le a b = true) :=
  List.pairwise_mergeSort trans total _

/-- `Sorted` covers exactly the keys of the map: it is a permutation of `KeySlice`. -/
theorem sortedKeys_perm {K V : Type} (le : K → K → Bool) (m : List (K × V)) :
    (sortedKeys le m).Perm (keySlice m) :=
  List.mergeSort_perm _ _

/-- `Sorted` visits every entry once when `yield` never stops it. -/
theorem visit_all {K : Type} (yield : K → Bool) :
    ∀ ks : List K, (∀ k ∈ ks, yield k = true) → visit yield ks = ks
  | [] => fun _ => rfl
  | k :: ks => fun h => by
    simp [visit, h k (by simp), visit_all yield ks (fun x hx => h x (by simp [hx]))]

/-- The visited keys are always a prefix of the sorted keys. -/
theorem visit_prefix {K : Type} (yield : K → Bool) :
    ∀ ks : List K, visit yield ks <+: ks
  | [] => List.prefix_refl _
  | k :: ks => by
    unfold visit
    split
    · exact List.cons_prefix_cons.mpr ⟨rfl, visit_prefix yield ks⟩
    · exact List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩

/-- Iteration stops right after the first key for which `yield` returns false. -/
theorem visit_stop {K : Type} (yield : K → Bool) (k : K) (ks : List K) (h : yield k = false) :
    visit yield (k :: ks) = [k] := by
  simp [visit, h]

/-- An empty map is never visited. -/
theorem visit_nil {K : Type} (yield : K → Bool) : visit yield [] = [] := rfl

-- § FieldJSONInfo

/-- The parts of a `reflect.StructField` that encoding/json consults. -/
structure Field where
  name : List Char
  exported : Bool
  tag : Option (List Char)

/-- `JSONInfo`: whether the field is omitted, its JSON name, and its tag settings. -/
structure JSONInfo where
  omitted : Bool
  name : List Char
  settings : Option (List (List Char))
  deriving DecidableEq

/-- `strings.Cut(s, ",")`: before, after, and whether a comma was found. -/
def cut : List Char → List Char × List Char × Bool
  | [] => ([], [], false)
  | c :: cs =>
    if c = ',' then ([], cs, true)
    else let r := cut cs; (c :: r.1, r.2.1, r.2.2)

/-- `strings.Split(s, ",")`. -/
def splitComma : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = ',' then [] :: splitComma cs
    else (c :: (splitComma cs).headD []) :: (splitComma cs).tail

/-- `FieldJSONInfo`. -/
def fieldJSONInfo (f : Field) : JSONInfo :=
  if !f.exported then ⟨true, [], none⟩
  else match f.tag with
    | none => ⟨false, f.name, none⟩
    | some tag =>
      let r := cut tag
      if r.1 = ['-'] ∧ r.2.2 = false then ⟨true, [], none⟩
      else ⟨false, if r.1 = [] then f.name else r.1,
            if r.2.1 = [] then none else some (splitComma r.2.1)⟩

/-- If no comma is found, `Cut` returns the whole string as the part before it. -/
theorem cut_not_found : ∀ s : List Char, (cut s).2.2 = false → (cut s).1 = s
  | [] => fun _ => rfl
  | c :: cs => by
    intro h
    by_cases hc : c = ','
    · simp [cut, hc] at h
    · simp [cut, hc] at h ⊢; exact cut_not_found cs h

/-- An unexported field is omitted, and no other field of the result is populated. -/
theorem fieldJSONInfo_unexported (f : Field) (h : f.exported = false) :
    fieldJSONInfo f = ⟨true, [], none⟩ := by
  simp [fieldJSONInfo, h]

/-- An exported field without a tag is named by its Go name and has no settings. -/
theorem fieldJSONInfo_untagged (f : Field) (h1 : f.exported = true) (h2 : f.tag = none) :
    fieldJSONInfo f = ⟨false, f.name, none⟩ := by
  simp [fieldJSONInfo, h1, h2]

/-- The tag `json:"-"` omits the field. -/
theorem fieldJSONInfo_dash (n : List Char) :
    fieldJSONInfo ⟨n, true, some ['-']⟩ = ⟨true, [], none⟩ := rfl

/-- The tag `json:"-,"` names the field `-` rather than omitting it. -/
theorem fieldJSONInfo_dash_comma (n : List Char) :
    fieldJSONInfo ⟨n, true, some ['-', ',']⟩ = ⟨false, ['-'], none⟩ := rfl

/-- An empty tag name keeps the Go field name. -/
theorem fieldJSONInfo_empty_name (n : List Char) :
    (fieldJSONInfo ⟨n, true, some ",omitempty".toList⟩).name = n := rfl

/-- A non-empty tag name replaces the Go field name. -/
theorem fieldJSONInfo_named (n : List Char) :
    (fieldJSONInfo ⟨n, true, some "id,omitempty".toList⟩).name = "id".toList := rfl

/-- The settings after the first comma are recorded individually. -/
theorem fieldJSONInfo_settings (n : List Char) :
    (fieldJSONInfo ⟨n, true, some "x,omitempty,omitzero".toList⟩).settings =
      some ["omitempty".toList, "omitzero".toList] := rfl

/-- A tag without a comma has no settings. -/
theorem fieldJSONInfo_no_settings (n : List Char) :
    (fieldJSONInfo ⟨n, true, some "x".toList⟩).settings = none := rfl

/-- A field is omitted exactly when it is unexported or its tag is exactly `-`. -/
theorem fieldJSONInfo_omit_iff (f : Field) :
    (fieldJSONInfo f).omitted = true ↔ (f.exported = false ∨ f.tag = some ['-']) := by
  cases he : f.exported
  · simp [fieldJSONInfo, he]
  · cases ht : f.tag with
    | none => simp [fieldJSONInfo, he, ht]
    | some tag =>
      simp only [fieldJSONInfo, he, ht, Bool.not_true]
      constructor
      · intro h
        by_cases hc : (cut tag).1 = ['-'] ∧ (cut tag).2.2 = false
        · have := cut_not_found tag hc.2
          right; rw [← this, hc.1]
        · simp [hc] at h
      · intro h
        rcases h with h | h
        · cases h
        · simp only [Option.some.injEq] at h; subst h; rfl

/-- An omitted field never has settings. -/
theorem fieldJSONInfo_omit_no_settings (f : Field) (h : (fieldJSONInfo f).omitted = true) :
    (fieldJSONInfo f).settings = none := by
  unfold fieldJSONInfo at h ⊢
  cases he : f.exported <;> simp only [he, Bool.not_false, Bool.not_true] at h ⊢
  · rfl
  · cases ht : f.tag with
    | none => simp [ht] at h
    | some tag =>
      simp only [ht] at h ⊢
      by_cases hc : (cut tag).1 = ['-'] ∧ (cut tag).2.2 = false
      · simp [hc]
      · simp [hc] at h

/-- No single setting contains a comma. -/
theorem comma_not_mem_splitComma : ∀ (s seg : List Char), seg ∈ splitComma s → ',' ∉ seg
  | [], seg => by simp [splitComma]; intro h; subst h; simp
  | c :: cs, seg => by
    intro hm
    have ih := comma_not_mem_splitComma cs
    by_cases h : c = ','
    · simp [splitComma, h] at hm
      rcases hm with rfl | hm
      · simp
      · exact ih _ hm
    · simp only [splitComma, h, ite_false, List.mem_cons] at hm
      cases hs : splitComma cs with
      | nil => cases cs <;> simp [splitComma] at hs; split at hs <;> simp at hs
      | cons hd tl =>
        rw [hs] at hm
        rcases hm with rfl | hm
        · have := ih hd (by simp [hs])
          simp [List.headD, Ne.symm h, this]
        · exact ih _ (by simp [hs]; exact Or.inr hm)

-- § Wrapf

/-- An error value with its `%w` chain: outermost message first. -/
abbrev Err := List String

/-- `Wrapf(errp, format, args...)` with the formatted message `msg`. -/
def wrapf (e : Option Err) (msg : String) : Option Err := e.map (msg :: ·)

/-- `errors.Unwrap`: the wrapped error. -/
def unwrap (e : Err) : Option Err :=
  match e with
  | [] => none
  | [_] => none
  | _ :: rest => some rest

/-- A nil error stays nil. -/
theorem wrapf_nil (msg : String) : wrapf none msg = none := rfl

/-- A non-nil error is wrapped with the message in front. -/
theorem wrapf_some (e : Err) (msg : String) : wrapf (some e) msg = some (msg :: e) := rfl

/-- The original error is still reachable from the wrapped one (`%w`). -/
theorem unwrap_wrapf (e : Err) (msg : String) (h : e ≠ []) :
    (wrapf (some e) msg).bind unwrap = some e := by
  cases e with
  | nil => exact absurd rfl h
  | cons a as => simp [wrapf, unwrap]

/-- Wrapping preserves nil-ness: the result is nil exactly when the input is. -/
theorem wrapf_isNone (e : Option Err) (msg : String) : (wrapf e msg).isNone = e.isNone := by
  cases e <;> rfl

/-- Successive deferred wraps nest: the last applied is the outermost. -/
theorem wrapf_wrapf (e : Err) (m1 m2 : String) :
    wrapf (wrapf (some e) m1) m2 = some (m2 :: m1 :: e) := rfl

end EinsteinOS.Util
