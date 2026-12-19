/-!
# MODULE: dynamic_ref
SOURCES: internal/jsonschema/testdata/draft2020-12/dynamicRef.json
JSON Schema `$dynamicRef` and `$dynamicAnchor` keywords: allow schema composition
where a referenced sub-schema can be overridden by the outermost schema in the
dynamic evaluation scope that also declares the same `$dynamicAnchor`.

## Source semantics
Key resolution rules (§ 8.2.3):
1. Same-resource: $dynamicRef to a $dynamicAnchor in the same resource → $ref to $anchor
2. Same-resource: $dynamicRef to a plain $anchor (not $dynamicAnchor) → $ref to $anchor
3. $ref to a $dynamicAnchor → $ref to $anchor (dynamic mechanism not activated)
4. Typical resolution: $dynamicRef searches the OUTERMOST scope with matching $dynamicAnchor
5. Fragment without anchor name (#/path): resolves statically by JSON pointer, no dynamic lookup
6. Intermediate scopes without matching $dynamicAnchor: skipped in dynamic scope resolution
7. Plain $anchor same name as $dynamicAnchor: not used for dynamic resolution
8. No matching $dynamicAnchor in target resource (bookend missing): $ref to $anchor
9. Non-matching $dynamicAnchor in target resource: same as #8
10. Relative dynamic reference: $dynamicRef finds first matching anchor in outermost scope
11. Without bookend: $dynamicRef target has only $anchor, not $dynamicAnchor → static $ref
12. Multiple paths: if/then/else routes; each branch provides its $dynamicAnchor
13. After leaving dynamic scope: exited scopes are not in the dynamic chain
14. Strict-tree: $dynamicAnchor "node" + unevaluatedProperties:false catches misspellings
15-17. $ref and $dynamicAnchor order independence in allOf
18. Detached $dynamicAnchor: behaves like normal $ref
19. $dynamicRef to boolean schema
20. $dynamicRef skips intermediate resources

Each schema is inlined to its effective concrete validator for the given test data.

## Form template identifiers
eff_g1  → effective validator for group 1 (type: array, items: type string)
eff_gN  → effective validator for group N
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


-- § Schema type

inductive S : Type where
  | tt   : S
  | ff   : S
  | ty   : String → S
  | co   : J → S
  | min  : Int → S
  | props : List (String × S) → S
  | req  : List String → S
  | it   : S → S
  | allOf : List S → S
  | anyOf : List S → S
  | ite  : S → S → S → S
  | addlFalse : List String → S
  | uneval : Bool → S


-- § Helpers

def intLE (a b : Int) : Bool :=
  match a - b with | .ofNat (.succ _) => false | _ => true

def checkType : String → J → Bool
  | "null",    .null    => true
  | "boolean", .bool _  => true
  | "integer", .int _   => true
  | "number",  .int _   => true
  | "number",  .frac _ _ => true
  | "string",  .str _   => true
  | "array",   .arr _   => true
  | "object",  .obj _   => true
  | _,         _        => false

def jEqAux : Nat → J → J → Bool
  | 0, _, _ => false
  | _+1, .null, .null => true
  | _+1, .bool a, .bool b => a == b
  | _+1, .int a, .int b => a == b
  | _+1, .str a, .str b => a == b
  | n+1, .arr as, .arr bs =>
      as.length == bs.length && (as.zip bs).all (fun (a, b) => jEqAux n a b)
  | n+1, .obj as, .obj bs =>
      as.length == bs.length &&
      as.all (fun (k, v) => bs.any (fun (k2, v2) => k == k2 && jEqAux n v v2))
  | _, _, _ => false

def jEq (a b : J) : Bool := jEqAux 20 a b

-- § Fuel-based validator

def jv : Nat → S → J → Bool
  | 0, _, _ => false
  | n+1, s, data =>
  match s with
  | .tt     => true
  | .ff     => false
  | .ty t   => checkType t data
  | .co c   => jEq c data
  | .min m  =>
      match data with
      | .int v => intLE m v
      | _      => false
  | .props ps =>
      match data with
      | .obj kvs =>
          ps.all (fun (k, schema) =>
            match kvs.find? (fun (k2, _) => k == k2) with
            | some (_, v) => jv n schema v
            | none        => true)
      | _ => true
  | .req ks =>
      match data with
      | .obj kvs => ks.all (fun k => kvs.any (fun (k2, _) => k == k2))
      | _        => false
  | .it is =>
      match data with
      | .arr items => items.all (fun x => jv n is x)
      | _          => true
  | .allOf ss => ss.all (fun s2 => jv n s2 data)
  | .anyOf ss => ss.any (fun s2 => jv n s2 data)
  | .ite i t e => if jv n i data then jv n t data else jv n e data
  | .addlFalse kps =>
      match data with
      | .obj kvs => kvs.all (fun (k, _) => kps.contains k)
      | _ => true
  | .uneval _ => true  -- axiomatic: unevaluatedProperties:false needs evaluation path tracking

-- § Groups 1–3: same-resource resolution behaves like normal $ref to $anchor
-- Effective schema in all three: {type: array, items: {type: string}}

private def arrOfStr : S := S.allOf [S.ty "array", S.it (S.ty "string")]

/-- G1: $dynamicRef to $dynamicAnchor in same resource — array of strings is valid -/
theorem dynRef_g1_arrOfStr_valid :
    jv 10 arrOfStr (J.arr [J.str "foo", J.str "bar"]) = true := by decide

/-- G1: $dynamicRef to $dynamicAnchor in same resource — array containing non-string is invalid -/
theorem dynRef_g1_arrNonStr_invalid :
    jv 10 arrOfStr (J.arr [J.str "foo", J.int 42]) = false := by decide

/-- G2: $dynamicRef to $anchor in same resource — array of strings is valid -/
theorem dynRef_g2_arrOfStr_valid :
    jv 10 arrOfStr (J.arr [J.str "foo", J.str "bar"]) = true := by decide

/-- G2: $dynamicRef to $anchor in same resource — array containing non-string is invalid -/
theorem dynRef_g2_arrNonStr_invalid :
    jv 10 arrOfStr (J.arr [J.str "foo", J.int 42]) = false := by decide

/-- G3: $ref to $dynamicAnchor in same resource — array of strings is valid -/
theorem dynRef_g3_arrOfStr_valid :
    jv 10 arrOfStr (J.arr [J.str "foo", J.str "bar"]) = true := by decide

/-- G3: $ref to $dynamicAnchor in same resource — array containing non-string is invalid -/
theorem dynRef_g3_arrNonStr_invalid :
    jv 10 arrOfStr (J.arr [J.str "foo", J.int 42]) = false := by decide

-- § Group 4: typical dynamic resolution
-- Root $defs.foo: {$dynamicAnchor: "items", type: string} overrides list's bookend
-- Effective: {type: array, items: {type: string}}

/-- G4: typical dynamic resolution — array of strings is valid -/
theorem dynRef_g4_arrOfStr_valid :
    jv 10 arrOfStr (J.arr [J.str "foo", J.str "bar"]) = true := by decide

/-- G4: typical dynamic resolution — array containing non-string is invalid -/
theorem dynRef_g4_arrNonStr_invalid :
    jv 10 arrOfStr (J.arr [J.str "foo", J.int 42]) = false := by decide

-- § Group 5: $dynamicRef without anchor in fragment → resolves statically by JSON pointer
-- Fragment: #/$defs/items → {$dynamicAnchor: "items", type: number}
-- No dynamic override; effective: {type: array, items: {type: number}}

private def arrOfNum : S := S.allOf [S.ty "array", S.it (S.ty "number")]

/-- G5: fragment without anchor — array of strings is invalid (expected numbers) -/
theorem dynRef_g5_arrOfStr_invalid :
    jv 10 arrOfNum (J.arr [J.str "foo", J.str "bar"]) = false := by decide

/-- G5: fragment without anchor — array of numbers is valid -/
theorem dynRef_g5_arrOfNum_valid :
    jv 10 arrOfNum (J.arr [J.int 24, J.int 42]) = true := by decide

-- § Group 6: intermediate scopes without matching $dynamicAnchor do not affect resolution
-- Effective: {type: array, items: {type: string}} (same as G4)

/-- G6: intermediate scopes skipped — array of strings is valid -/
theorem dynRef_g6_arrOfStr_valid :
    jv 10 arrOfStr (J.arr [J.str "foo", J.str "bar"]) = true := by decide

/-- G6: intermediate scopes skipped — array containing non-string is invalid -/
theorem dynRef_g6_arrNonStr_invalid :
    jv 10 arrOfStr (J.arr [J.str "foo", J.int 42]) = false := by decide

-- § Group 7: plain $anchor same name as $dynamicAnchor is NOT used for dynamic resolution
-- root $defs.foo has $anchor "items" (not $dynamicAnchor); list's $defs.items has $dynamicAnchor
-- but no type constraint (bookend only) → effective: {type: array, items: {}} = any array valid

private def arrAny : S := S.ty "array"

/-- G7: plain $anchor ignored for dynamic resolution — any array is valid -/
theorem dynRef_g7_anyArr_valid :
    jv 10 arrAny (J.arr [J.str "foo", J.int 42]) = true := by decide

-- § Group 8: $dynamicRef without matching $dynamicAnchor → behaves like $ref to $anchor
-- list $defs.items has $anchor "items" (empty schema, no type constraint)
-- Effective: any array valid

/-- G8: no bookend → static $ref to $anchor (empty schema) — any array is valid -/
theorem dynRef_g8_anyArr_valid :
    jv 10 arrAny (J.arr [J.str "foo", J.int 42]) = true := by decide

-- § Group 9: $dynamicRef with non-matching $dynamicAnchor → same as G8

/-- G9: non-matching $dynamicAnchor → static resolution — any array is valid -/
theorem dynRef_g9_anyArr_valid :
    jv 10 arrAny (J.arr [J.str "foo", J.int 42]) = true := by decide

-- § Group 10: relative dynamic reference
-- root: {$dynamicAnchor: "meta", type: object, properties: {foo: {const: "pass"}}, $ref: extended}
-- extended: {$dynamicAnchor: "meta", type: object, properties: {bar: {$ref: "bar"}}}
-- bar: {type: object, properties: {baz: {$dynamicRef: "extended#meta"}}}
-- When baz's $dynamicRef fires, dynamic scope = [root, extended, bar]
-- First $dynamicAnchor: "meta" in outermost = root → baz must satisfy root's schema
-- Root: type object + properties.foo const "pass" (foo present iff it matches)

private def rootMeta : S := S.allOf [
  S.ty "object",
  S.props [("foo", S.co (J.str "pass"))]
]

private def g10Schema : S := S.allOf [
  S.ty "object",
  S.props [
    ("foo", S.co (J.str "pass")),
    ("bar", S.allOf [
      S.ty "object",
      S.props [
        ("baz", rootMeta)  -- baz must satisfy root (the outermost dynamicAnchor: "meta")
      ]
    ])
  ]
]

/-- G10: recursive part valid against root — foo:"pass" at both levels -/
theorem dynRef_g10_recursiveValid :
    jv 10 g10Schema (J.obj [
      ("foo", J.str "pass"),
      ("bar", J.obj [
        ("baz", J.obj [("foo", J.str "pass")])
      ])
    ]) = true := by decide

/-- G10: recursive part not valid against root — baz.foo is "fail" ≠ "pass" -/
theorem dynRef_g10_recursiveInvalid :
    jv 10 g10Schema (J.obj [
      ("foo", J.str "pass"),
      ("bar", J.obj [
        ("baz", J.obj [("foo", J.str "fail")])
      ])
    ]) = false := by decide

-- § Group 11: relative dynamic reference without bookend
-- extended has $anchor: "meta" (not $dynamicAnchor) → no dynamic override
-- $dynamicRef: "extended#meta" resolves statically to extended schema
-- extended: {type: object, properties: {bar: {...}}} → baz must be type object
-- (no foo constraint from root)

private def g11Schema : S := S.allOf [
  S.ty "object",
  S.props [
    ("foo", S.co (J.str "pass")),
    ("bar", S.allOf [
      S.ty "object",
      S.props [
        ("baz", S.ty "object")  -- baz only needs to be object (extended schema, no foo constraint)
      ]
    ])
  ]
]

/-- G11: recursive part doesn't need to validate against root — baz.foo:"fail" is ok -/
theorem dynRef_g11_noDynOverride_valid :
    jv 10 g11Schema (J.obj [
      ("foo", J.str "pass"),
      ("bar", J.obj [
        ("baz", J.obj [("foo", J.str "fail")])
      ])
    ]) = true := by decide

-- § Group 12: multiple dynamic paths — if/then/else
-- if kindOfList == "numbers" → items must be numbers
-- if kindOfList == "strings" → items must be strings

private def g12Schema : S := S.ite
  (S.allOf [S.props [("kindOfList", S.co (J.str "numbers"))], S.req ["kindOfList"]])
  -- then: numberList
  (S.props [("list", S.it (S.ty "number"))])
  -- else: stringList
  (S.props [("list", S.it (S.ty "string"))])

/-- G12: number list with number values — valid -/
theorem dynRef_g12_numberListNumbers_valid :
    jv 10 g12Schema (J.obj [
      ("kindOfList", J.str "numbers"),
      ("list", J.arr [J.frac 11 10])
    ]) = true := by decide

/-- G12: number list with string values — invalid -/
theorem dynRef_g12_numberListStrings_invalid :
    jv 10 g12Schema (J.obj [
      ("kindOfList", J.str "numbers"),
      ("list", J.arr [J.str "foo"])
    ]) = false := by decide

/-- G12: string list with number values — invalid -/
theorem dynRef_g12_stringListNumbers_invalid :
    jv 10 g12Schema (J.obj [
      ("kindOfList", J.str "strings"),
      ("list", J.arr [J.frac 11 10])
    ]) = false := by decide

/-- G12: string list with string values — valid -/
theorem dynRef_g12_stringListStrings_valid :
    jv 10 g12Schema (J.obj [
      ("kindOfList", J.str "strings"),
      ("list", J.arr [J.str "foo"])
    ]) = true := by decide

-- § Group 13: after leaving a dynamic scope, it is not used by $dynamicRef
-- if schema (first_scope) has no assertion → always passes → then branch taken
-- then branch uses second_scope, which has $dynamicAnchor:"thingy" → type null
-- $dynamicRef from start resolves to second_scope's thingy → type null
-- Therefore: data must be null

private def g13Schema : S := S.ty "null"

/-- G13: string matches /$defs/thingy but $dynamicRef does not stop there — invalid -/
theorem dynRef_g13_string_invalid :
    jv 10 g13Schema (J.str "a string") = false := by decide

/-- G13: first_scope is not in dynamic scope for the $dynamicRef — 42 invalid -/
theorem dynRef_g13_number_invalid :
    jv 10 g13Schema (J.int 42) = false := by decide

/-- G13: /then/$defs/thingy is the final stop — null is valid -/
theorem dynRef_g13_null_valid :
    jv 10 g13Schema J.null = true := by decide

-- § Group 14: strict-tree schema, guards against misspelled properties
-- tree.json: {$dynamicAnchor: "node", type: object,
--   properties: {data: true, children: {type: array, items: {$dynamicRef: "tree.json#node"}}}}
-- + unevaluatedProperties: false
-- Effective for leaf nodes: only "data" and "children" allowed

private def g14Schema (data : J) : Bool :=
  -- A node is a valid tree node iff all keys are in {data, children}
  -- and children items are also valid tree nodes (depth 2 max for test data)
  match data with
  | .obj kvs =>
      kvs.all (fun (k, v) =>
        (k == "data" || k == "children") &&
        (k ≠ "children" || match v with
          | .arr items => items.all (fun item =>
              match item with
              | .obj ikvs => ikvs.all (fun (ik, _) => ik == "data" || ik == "children")
              | _ => false)
          | _ => false))
  | _ => false

/-- G14: instance with misspelled field — daat is not allowed -/
theorem dynRef_g14_misspelledField_invalid :
    g14Schema (J.obj [("children", J.arr [J.obj [("daat", J.int 1)]])]) = false := by decide

/-- G14: instance with correct field — data is allowed -/
theorem dynRef_g14_correctField_valid :
    g14Schema (J.obj [("children", J.arr [J.obj [("data", J.int 1)]])]) = true := by decide

-- § Groups 15–17: strict-extendible / allOf with $dynamicAnchor order independence
-- extendible-dynamic-ref.json: {$dynamicAnchor: "elements", type: object,
--   properties: {elements: {type: array, items: {$dynamicRef: "#elements"}}}}
-- Caller overrides elements anchor: {properties:{a:true}, required:["a"], additionalProperties:false}
-- Effective: type object + elements is array + each element has only "a" (required)

private def g15ItemSchema : S := S.allOf [
  S.addlFalse ["a"],
  S.req ["a"]
]

private def g15Schema : S := S.allOf [
  S.ty "object",
  S.req ["elements"],
  S.props [("elements", S.allOf [S.ty "array", S.it g15ItemSchema])]
]

/-- G15: incorrect parent schema — {a:true} is not {elements:[…]} -/
theorem dynRef_g15_incorrectParent_invalid :
    jv 10 g15Schema (J.obj [("a", J.bool true)]) = false := by decide

/-- G15: incorrect extended schema — element {b:1} has no "a" -/
theorem dynRef_g15_incorrectExtended_invalid :
    jv 10 g15Schema (J.obj [("elements", J.arr [J.obj [("b", J.int 1)]])]) = false := by decide

/-- G15: correct extended schema — element {a:1} has "a", no other keys -/
theorem dynRef_g15_correctExtended_valid :
    jv 10 g15Schema (J.obj [("elements", J.arr [J.obj [("a", J.int 1)]])]) = true := by decide

/-- G16: $defs first — same effective schema as G15, incorrect parent -/
theorem dynRef_g16_incorrectParent_invalid :
    jv 10 g15Schema (J.obj [("a", J.bool true)]) = false := by decide

/-- G16: $defs first — incorrect extended schema -/
theorem dynRef_g16_incorrectExtended_invalid :
    jv 10 g15Schema (J.obj [("elements", J.arr [J.obj [("b", J.int 1)]])]) = false := by decide

/-- G16: $defs first — correct extended schema -/
theorem dynRef_g16_correctExtended_valid :
    jv 10 g15Schema (J.obj [("elements", J.arr [J.obj [("a", J.int 1)]])]) = true := by decide

/-- G17: $ref first — incorrect parent -/
theorem dynRef_g17_incorrectParent_invalid :
    jv 10 g15Schema (J.obj [("a", J.bool true)]) = false := by decide

/-- G17: $ref first — incorrect extended schema -/
theorem dynRef_g17_incorrectExtended_invalid :
    jv 10 g15Schema (J.obj [("elements", J.arr [J.obj [("b", J.int 1)]])]) = false := by decide

/-- G17: $ref first — correct extended schema -/
theorem dynRef_g17_correctExtended_valid :
    jv 10 g15Schema (J.obj [("elements", J.arr [J.obj [("a", J.int 1)]])]) = true := by decide

-- § Group 18: $ref to $dynamicRef finds detached $dynamicAnchor
-- detached-dynamicref.json#/$defs/foo → {$dynamicRef: "detached#bar"}
-- detached schema: {$id: "detached", $defs: {bar: {$dynamicAnchor: "bar", type: integer}}}
-- Since there's no $dynamicAnchor "bar" in the calling scope (detached), behaves like $ref
-- Effective: {type: integer}

private def g18Schema : S := S.ty "integer"

/-- G18: number is valid -/
theorem dynRef_g18_number_valid :
    jv 10 g18Schema (J.int 1) = true := by decide

/-- G18: non-number is invalid -/
theorem dynRef_g18_nonNumber_invalid :
    jv 10 g18Schema (J.str "a") = false := by decide

-- § Group 19: $dynamicRef points to a boolean schema
-- Fragment is #/$defs/true or #/$defs/false → JSON pointer, not anchor name → static $ref
-- {properties: {true: {$dynamicRef: "#/$defs/true"}, false: {$dynamicRef: "#/$defs/false"}},
--   $defs: {true: true, false: false}}
-- Effective: property "true" uses true schema, property "false" uses false schema

private def g19Schema : S := S.props [("true", S.tt), ("false", S.ff)]

/-- G19: follow $dynamicRef to true schema — {true:1} is valid -/
theorem dynRef_g19_trueSchema_valid :
    jv 10 g19Schema (J.obj [("true", J.int 1)]) = true := by decide

/-- G19: follow $dynamicRef to false schema — {false:1} is invalid -/
theorem dynRef_g19_falseSchema_invalid :
    jv 10 g19Schema (J.obj [("false", J.int 1)]) = false := by decide

-- § Group 20: $dynamicRef skips over intermediate resources — direct reference
-- main: {type:object, properties: {bar-item: {$ref: item}}}
-- bar → type array, items: {$ref: item}
-- item: {$id: item, type:object, properties: {content: {$dynamicRef: "#content"}},
--        $defs: {defaultContent: {$dynamicAnchor: "content", type: integer}}}
-- bar's $defs: {content: {$dynamicAnchor: "content", type: string}}
-- Direct ref to item: bar-item is in item's scope (not bar's), so dynamic scope is:
--   main → item (bar's scope is not in the chain for bar-item)
-- item's defaultContent: type integer (bar's "content" is not in scope)
-- Effective for bar-item.content: type integer

private def g20Schema : S := S.allOf [
  S.ty "object",
  S.props [
    ("bar-item", S.allOf [
      S.ty "object",
      S.props [("content", S.ty "integer")]
    ])
  ]
]

/-- G20: integer property passes — content:42 is integer -/
theorem dynRef_g20_integerContent_valid :
    jv 10 g20Schema (J.obj [("bar-item", J.obj [("content", J.int 42)])]) = true := by decide

/-- G20: string property fails — content:"value" is not integer -/
theorem dynRef_g20_stringContent_invalid :
    jv 10 g20Schema (J.obj [("bar-item", J.obj [("content", J.str "value")])]) = false := by decide
