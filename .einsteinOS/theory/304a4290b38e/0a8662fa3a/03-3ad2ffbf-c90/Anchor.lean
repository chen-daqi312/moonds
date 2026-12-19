/-!
# MODULE: anchor_resolution
SOURCES: internal/jsonschema/testdata/draft2020-12/anchor.json
JSON Schema `$anchor` keyword: creates a location-independent named anchor within a
schema resource. `$ref: "#name"` resolves to the sub-schema bearing `$anchor: "name"`.

## Source semantics
- $anchor: "name" in a sub-schema → that sub-schema is addressable as "#name"
  within the same resource (§ 8.2.2)
- $ref: "#name" resolves to the sub-schema with that anchor regardless of its
  JSON pointer location (not necessarily #/$defs/…)
- Absolute URIs: $ref: "http://…/bar#foo" resolves within resource bar → $defs.A
- Base URI change: $id on a sub-schema changes the base → nested.json is relative to root
- Same anchor name in different schema resources: each resource has its own scope;
  the anchor lookup is restricted to the target resource identified by the URI part
- child1#my_anchor: within child1's resource, the first $anchor: "my_anchor" NOT
  claimed by a sub-resource (i.e., not inside a schema with its own $id) wins

## Form template identifiers
anchor_resolved → inlined effective validator after anchor resolution
-/

-- § Core JSON value type

inductive J : Type where
  | null : J
  | bool : Bool  → J
  | int  : Int   → J
  | frac : Int   → Nat → J
  | str  : String → J
  | arr  : List J → J
  | obj  : List (String × J) → J


-- § Schema type (only needed: type check)

inductive S : Type where
  | tt   : S
  | ff   : S
  | ty   : String → S


def jv : Nat → S → J → Bool
  | 0, _, _ => false
  | _+1, .tt, _ => true
  | _+1, .ff, _ => false
  | _+1, .ty t, data =>
      match (t, data) with
      | ("integer", .int _)  => true
      | ("string",  .str _)  => true
      | ("number",  .int _)  => true
      | ("number",  .frac _ _) => true
      | _                    => false

-- § Group 1: Location-independent identifier
-- Schema: {$ref: "#foo", $defs: {A: {$anchor: "foo", type: integer}}}
-- Resolution: #foo → $defs.A → {type: integer}
-- Effective schema: {type: integer}

private def sch_g1 : S := S.ty "integer"

/-- match — 1 is an integer -/
theorem anchor_g1_match :
    jv 10 sch_g1 (J.int 1) = true := by decide

/-- mismatch — "a" is not an integer -/
theorem anchor_g1_mismatch :
    jv 10 sch_g1 (J.str "a") = false := by decide

-- § Group 2: Location-independent identifier with absolute URI
-- Schema: {$ref: "http://localhost:1234/draft2020-12/bar#foo",
--           $defs: {A: {$id: "http://localhost:1234/draft2020-12/bar",
--                       $anchor: "foo", type: integer}}}
-- Resolution: http://…/bar identifies $defs.A as the sub-resource;
--             within that resource, #foo → $defs.A itself → {type: integer}
-- Effective schema: {type: integer}

private def sch_g2 : S := S.ty "integer"

/-- match — 1 is an integer -/
theorem anchor_g2_match :
    jv 10 sch_g2 (J.int 1) = true := by decide

/-- mismatch — "a" is not an integer -/
theorem anchor_g2_mismatch :
    jv 10 sch_g2 (J.str "a") = false := by decide

-- § Group 3: Location-independent identifier with base URI change in subschema
-- Schema: {$id: ".../root", $ref: ".../nested.json#foo",
--           $defs: {A: {$id: "nested.json",
--                       $defs: {B: {$anchor: "foo", type: integer}}}}}
-- Resolution: ".../nested.json" → $defs.A; within that, "#foo" → $defs.A/$defs/B
--             → {type: integer}
-- Effective schema: {type: integer}

private def sch_g3 : S := S.ty "integer"

/-- match — 1 is an integer -/
theorem anchor_g3_match :
    jv 10 sch_g3 (J.int 1) = true := by decide

/-- mismatch — "a" is not an integer -/
theorem anchor_g3_mismatch :
    jv 10 sch_g3 (J.str "a") = false := by decide

-- § Group 4: Same $anchor with different base URI
-- Schema: {$id: ".../foobar",
--   $defs: {A: {$id: "child1",
--     allOf: [
--       {$id: "child2", $anchor: "my_anchor", type: number},  -- belongs to child2
--       {$anchor: "my_anchor", type: string}                   -- belongs to child1
--     ]}},
--   $ref: "child1#my_anchor"}
--
-- $ref: "child1#my_anchor" resolves within the child1 resource.
-- Within child1, the anchor "my_anchor" is defined in allOf[1] (not allOf[0] since
-- allOf[0] has $id: "child2" → forms its own resource boundary).
-- Resolution: allOf[1] → {type: string}
-- Effective schema: {type: string}

private def sch_g4 : S := S.ty "string"

/-- $ref resolves to /$defs/A/allOf/1 — "a" is a string → valid -/
theorem anchor_g4_refToAllOf1_valid :
    jv 10 sch_g4 (J.str "a") = true := by decide

/-- $ref does not resolve to /$defs/A/allOf/0 — 1 is a number, not a string → invalid -/
theorem anchor_g4_notAllOf0_invalid :
    jv 10 sch_g4 (J.int 1) = false := by decide
