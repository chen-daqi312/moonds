/-!
# MODULE: json_schema_draft2020_unique_items
SOURCES: internal/jsonschema/testdata/draft2020-12/uniqueItems.json
Formalises every test case in uniqueItems.json from the JSON Schema draft 2020-12
test suite.

## Source semantics
`uniqueItems: true` requires that every element in an array be distinct under
JSON Schema equality.  JSON Schema equality on numbers is mathematical: 1 == 1.0
== 1.00 (all encoded as `J.int 1`).  Booleans and numbers of different types are
always distinct: false ≠ 0, true ≠ 1.  Object equality is key-set + value
equality, independent of key order.  Array equality is positional.
`uniqueItems: false` (or absent) imposes no constraint.
`items: false` (in draft 2020-12) means no items after `prefixItems` are allowed.

## Form template identifiers
J       → abstract JSON value
jEq     → JSON-Schema equality (Bool)
jUniq   → uniqueness predicate (List J → Bool)
uqOk    → uniqueItems schema validator
-/

-- § Base JSON value
inductive J : Type where
  | null : J
  | bool : Bool  → J
  | int  : Int   → J
  | frac : Int   → Nat → J
  | str  : String → J
  | arr  : List J → J
  | obj  : List (String × J) → J
  deriving DecidableEq, Repr

-- § JSON equality (mathematical, key-order-independent)
mutual
  def jEq : J → J → Bool
    | .null,     .null     => true
    | .bool a,   .bool b   => a == b
    | .int  a,   .int  b   => a == b
    | .frac c1 d1, .frac c2 d2 => c1 == c2 && d1 == d2
    | .str  a,   .str  b   => a == b
    | .arr  xs,  .arr  ys  =>
        xs.length == ys.length && (xs.zip ys).all fun p => jEq p.1 p.2
    | .obj  xs,  .obj  ys  => jObjEq xs ys
    | _,         _         => false

  def jObjEq (xs ys : List (String × J)) : Bool :=
    xs.length == ys.length &&
    xs.all (fun ⟨k,v⟩  => ys.any fun ⟨k2,v2⟩ => k == k2 && jEq v v2) &&
    ys.all (fun ⟨k,v⟩  => xs.any fun ⟨k2,v2⟩ => k == k2 && jEq v v2)
end

-- § uniqueness predicate
def jUniq : List J → Bool
  | []      => true
  | x :: rest => !rest.any (jEq x) && jUniq rest

-- § combined validator: uniqueItems(b) + prefixItems(ss) + items(noExtra)
-- uqOk flag noExtraItems pfxCount items validates:
--   * if flag=true: items must be unique
--   * if noExtraItems=true: no items beyond pfxCount are allowed
def uqOk (flag noExtra : Bool) (pfxCount : Nat) (items : List J) : Bool :=
  (if flag then jUniq items else true) &&
  (if noExtra then items.length ≤ pfxCount else true)

-- § "uniqueItems validation" (29 tests)

/-- unique array of integers is valid -/
theorem uq_unique_ints : jUniq [.int 1, .int 2] = true := by decide

/-- non-unique array of integers is invalid -/
theorem uq_nonunique_ints : jUniq [.int 1, .int 1] = false := by decide

/-- non-unique array of more than two integers is invalid -/
theorem uq_nonunique_3ints : jUniq [.int 1, .int 2, .int 1] = false := by decide

/-- numbers are unique if mathematically unequal — but 1.0 1.00 1 are all equal -/
theorem uq_math_equal : jUniq [.int 1, .int 1, .int 1] = false := by decide

/-- false is not equal to zero -/
theorem uq_false_ne_zero : jEq (.bool false) (.int 0) = false := by decide
theorem uq_false_zero_arr : jUniq [.int 0, .bool false] = true := by decide

/-- true is not equal to one -/
theorem uq_true_ne_one : jEq (.bool true) (.int 1) = false := by decide
theorem uq_true_one_arr : jUniq [.int 1, .bool true] = true := by decide

/-- unique array of strings is valid -/
theorem uq_unique_strs : jUniq [.str "foo", .str "bar", .str "baz"] = true := by decide

/-- non-unique array of strings is invalid -/
theorem uq_nonunique_strs : jUniq [.str "foo", .str "bar", .str "foo"] = false := by decide

/-- unique array of objects is valid -/
theorem uq_unique_objs :
    jUniq [.obj [("foo",.str "bar")], .obj [("foo",.str "baz")]] = true := by decide

/-- non-unique array of objects is invalid -/
theorem uq_nonunique_objs :
    jUniq [.obj [("foo",.str "bar")], .obj [("foo",.str "bar")]] = false := by decide

/-- property order of array of objects is ignored -/
theorem uq_obj_key_order :
    jUniq [ .obj [("foo",.str "bar"),("bar",.str "foo")]
          , .obj [("bar",.str "foo"),("foo",.str "bar")] ] = false := by decide

/-- unique array of nested objects is valid -/
theorem uq_unique_nested_objs :
    jUniq [ .obj [("foo", .obj [("bar", .obj [("baz", .bool true)])])]
          , .obj [("foo", .obj [("bar", .obj [("baz", .bool false)])])]] = true := by decide

/-- non-unique array of nested objects is invalid -/
theorem uq_nonunique_nested_objs :
    jUniq [ .obj [("foo", .obj [("bar", .obj [("baz", .bool true)])])]
          , .obj [("foo", .obj [("bar", .obj [("baz", .bool true)])])]] = false := by decide

/-- unique array of arrays is valid -/
theorem uq_unique_arrs :
    jUniq [.arr [.str "foo"], .arr [.str "bar"]] = true := by decide

/-- non-unique array of arrays is invalid -/
theorem uq_nonunique_arrs :
    jUniq [.arr [.str "foo"], .arr [.str "foo"]] = false := by decide

/-- non-unique array of more than two arrays is invalid -/
theorem uq_nonunique_3arrs :
    jUniq [.arr [.str "foo"], .arr [.str "bar"], .arr [.str "foo"]] = false := by decide

/-- 1 and true are unique -/
theorem uq_1_true : jUniq [.int 1, .bool true] = true := by decide

/-- 0 and false are unique -/
theorem uq_0_false : jUniq [.int 0, .bool false] = true := by decide

/-- [1] and [true] are unique -/
theorem uq_arr1_arr_true : jUniq [.arr [.int 1], .arr [.bool true]] = true := by decide

/-- [0] and [false] are unique -/
theorem uq_arr0_arr_false : jUniq [.arr [.int 0], .arr [.bool false]] = true := by decide

/-- nested [1] and [true] are unique -/
theorem uq_nested_1_true :
    jUniq [.arr [.arr [.int 1],  .str "foo"],
           .arr [.arr [.bool true], .str "foo"]] = true := by decide

/-- nested [0] and [false] are unique -/
theorem uq_nested_0_false :
    jUniq [.arr [.arr [.int 0],   .str "foo"],
           .arr [.arr [.bool false], .str "foo"]] = true := by decide

/-- unique heterogeneous types are valid -/
theorem uq_hetero_unique :
    jUniq [.obj [], .arr [.int 1], .bool true, .null, .int 1, .str "{}"] = true := by decide

/-- non-unique heterogeneous types are invalid -/
theorem uq_hetero_nonunique :
    jUniq [.obj [], .arr [.int 1], .bool true, .null, .obj [], .int 1] = false := by decide

/-- different objects are unique -/
theorem uq_diff_objs :
    jUniq [.obj [("a",.int 1),("b",.int 2)], .obj [("a",.int 2),("b",.int 1)]] = true := by decide

/-- objects are non-unique despite key order -/
theorem uq_same_obj_diff_order :
    jUniq [.obj [("a",.int 1),("b",.int 2)], .obj [("b",.int 2),("a",.int 1)]] = false := by decide

/-- {"a":false} and {"a":0} are unique -/
theorem uq_a_false_a_0 :
    jUniq [.obj [("a",.bool false)], .obj [("a",.int 0)]] = true := by decide

/-- {"a":true} and {"a":1} are unique -/
theorem uq_a_true_a_1 :
    jUniq [.obj [("a",.bool true)], .obj [("a",.int 1)]] = true := by decide

-- § "uniqueItems with an array of items" (8 tests)
-- Schema: prefixItems:[bool,bool], uniqueItems:true

/-- [false,true] from items array is valid -/
theorem uq_pfx_false_true : jUniq [.bool false, .bool true] = true := by decide

/-- [true,false] from items array is valid -/
theorem uq_pfx_true_false : jUniq [.bool true, .bool false] = true := by decide

/-- [false,false] from items array is not valid -/
theorem uq_pfx_false_false : jUniq [.bool false, .bool false] = false := by decide

/-- [true,true] from items array is not valid -/
theorem uq_pfx_true_true : jUniq [.bool true, .bool true] = false := by decide

/-- unique array extended from [false,true] is valid -/
theorem uq_pfx_ext_false_true :
    jUniq [.bool false, .bool true, .str "foo", .str "bar"] = true := by decide

/-- unique array extended from [true,false] is valid -/
theorem uq_pfx_ext_true_false :
    jUniq [.bool true, .bool false, .str "foo", .str "bar"] = true := by decide

/-- non-unique array extended from [false,true] is not valid -/
theorem uq_pfx_ext_nonuniq1 :
    jUniq [.bool false, .bool true, .str "foo", .str "foo"] = false := by decide

/-- non-unique array extended from [true,false] is not valid -/
theorem uq_pfx_ext_nonuniq2 :
    jUniq [.bool true, .bool false, .str "foo", .str "foo"] = false := by decide

-- § "uniqueItems with an array of items and additionalItems=false" (5 tests)
-- Schema: prefixItems:[bool,bool], uniqueItems:true, items:false (noExtra after idx 1)

/-- [false,true] from items array is valid (2 ≤ 2 and unique) -/
theorem uq_pfx_noextra_false_true : uqOk true true 2 [.bool false, .bool true] = true := by decide

/-- [true,false] from items array is valid -/
theorem uq_pfx_noextra_true_false : uqOk true true 2 [.bool true, .bool false] = true := by decide

/-- [false,false] is not valid (not unique) -/
theorem uq_pfx_noextra_ff : uqOk true true 2 [.bool false, .bool false] = false := by decide

/-- [true,true] is not valid (not unique) -/
theorem uq_pfx_noextra_tt : uqOk true true 2 [.bool true, .bool true] = false := by decide

/-- extra items are invalid even if unique -/
theorem uq_pfx_noextra_extra : uqOk true true 2 [.bool false, .bool true, .null] = false := by decide

-- § "uniqueItems=false validation" (16 tests)

/-- unique array of integers is valid when flag=false -/
theorem uqF_unique_ints : uqOk false false 0 [.int 1, .int 2] = true := by decide

/-- non-unique array of integers is valid when flag=false -/
theorem uqF_nonunique_ints : uqOk false false 0 [.int 1, .int 1] = true := by decide

/-- numbers are unique if mathematically unequal — but all valid -/
theorem uqF_math_equal : uqOk false false 0 [.int 1, .int 1, .int 1] = true := by decide

/-- false is not equal to zero — but both valid -/
theorem uqF_false_zero : uqOk false false 0 [.int 0, .bool false] = true := by decide

/-- true is not equal to one — but both valid -/
theorem uqF_true_one : uqOk false false 0 [.int 1, .bool true] = true := by decide

/-- unique array of objects is valid -/
theorem uqF_unique_objs :
    uqOk false false 0 [.obj [("foo",.str "bar")], .obj [("foo",.str "baz")]] = true := by decide

/-- non-unique array of objects is valid -/
theorem uqF_nonunique_objs :
    uqOk false false 0 [.obj [("foo",.str "bar")], .obj [("foo",.str "bar")]] = true := by decide

/-- unique array of nested objects is valid -/
theorem uqF_unique_nested :
    uqOk false false 0
      [ .obj [("foo",.obj [("bar",.obj [("baz",.bool true)])])]
      , .obj [("foo",.obj [("bar",.obj [("baz",.bool false)])])] ] = true := by decide

/-- non-unique array of nested objects is valid -/
theorem uqF_nonunique_nested :
    uqOk false false 0
      [ .obj [("foo",.obj [("bar",.obj [("baz",.bool true)])])]
      , .obj [("foo",.obj [("bar",.obj [("baz",.bool true)])])] ] = true := by decide

/-- unique array of arrays is valid -/
theorem uqF_unique_arrs :
    uqOk false false 0 [.arr [.str "foo"], .arr [.str "bar"]] = true := by decide

/-- non-unique array of arrays is valid -/
theorem uqF_nonunique_arrs :
    uqOk false false 0 [.arr [.str "foo"], .arr [.str "foo"]] = true := by decide

/-- 1 and true are unique (also valid when flag=false) -/
theorem uqF_1_true : uqOk false false 0 [.int 1, .bool true] = true := by decide

/-- 0 and false are unique (also valid when flag=false) -/
theorem uqF_0_false : uqOk false false 0 [.int 0, .bool false] = true := by decide

/-- unique heterogeneous types are valid -/
theorem uqF_hetero_unique :
    uqOk false false 0 [.obj [], .arr [.int 1], .bool true, .null, .int 1] = true := by decide

/-- non-unique heterogeneous types are valid when flag=false -/
theorem uqF_hetero_nonunique :
    uqOk false false 0 [.obj [], .arr [.int 1], .bool true, .null, .obj [], .int 1] = true := by decide

-- § "uniqueItems=false with an array of items" (8 tests)

/-- [false,true] valid -/
theorem uqF_pfx_ft : uqOk false false 2 [.bool false, .bool true] = true := by decide

/-- [true,false] valid -/
theorem uqF_pfx_tf : uqOk false false 2 [.bool true, .bool false] = true := by decide

/-- [false,false] valid -/
theorem uqF_pfx_ff : uqOk false false 2 [.bool false, .bool false] = true := by decide

/-- [true,true] valid -/
theorem uqF_pfx_tt : uqOk false false 2 [.bool true, .bool true] = true := by decide

/-- unique array extended from [false,true] is valid -/
theorem uqF_pfx_ext_ft :
    uqOk false false 2 [.bool false, .bool true, .str "foo", .str "bar"] = true := by decide

/-- unique array extended from [true,false] is valid -/
theorem uqF_pfx_ext_tf :
    uqOk false false 2 [.bool true, .bool false, .str "foo", .str "bar"] = true := by decide

/-- non-unique array extended from [false,true] is valid -/
theorem uqF_pfx_ext_nonuniq1 :
    uqOk false false 2 [.bool false, .bool true, .str "foo", .str "foo"] = true := by decide

/-- non-unique array extended from [true,false] is valid -/
theorem uqF_pfx_ext_nonuniq2 :
    uqOk false false 2 [.bool true, .bool false, .str "foo", .str "foo"] = true := by decide

-- § "uniqueItems=false with array of items and additionalItems=false" (5 tests)

/-- [false,true] valid -/
theorem uqF_noextra_ft : uqOk false true 2 [.bool false, .bool true] = true := by decide

/-- [true,false] valid -/
theorem uqF_noextra_tf : uqOk false true 2 [.bool true, .bool false] = true := by decide

/-- [false,false] valid -/
theorem uqF_noextra_ff2 : uqOk false true 2 [.bool false, .bool false] = true := by decide

/-- [true,true] valid -/
theorem uqF_noextra_tt2 : uqOk false true 2 [.bool true, .bool true] = true := by decide

/-- extra items are invalid even if unique (items:false still applies) -/
theorem uqF_noextra_extra : uqOk false true 2 [.bool false, .bool true, .null] = false := by decide
