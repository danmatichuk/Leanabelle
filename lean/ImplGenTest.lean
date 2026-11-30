/-
The generator of `ImplGen.lean` on shapes that the exports do not exercise: parameters, the
auxiliary predicate `below` (indices that are proofs), recursive arguments under binders, and
universe parameters. Lean's kernel checks every generated definition against the declared type.

  LEAN_PATH=. lean ImplGenTest.lean      (no output expected)
-/
import ImplGen
open Lean Meta

inductive Le2 (n : Nat) : Nat → Prop
  | refl : Le2 n n
  | step {m : Nat} : Le2 n m → Le2 n (Nat.succ m)

theorem Le2.trans {n m k : Nat} (h₁ : Le2 n m) : Le2 m k → Le2 n k
  | .refl => h₁
  | .step h => .step (Le2.trans h₁ h)

inductive Reach {α : Sort u} (r : α → α → Prop) (z : α) : α → Prop
  | base : Reach r z z
  | intro (x : α) : (∀ y, r y x → Reach r z y) → Reach r z x
  | two {x y : α} : Reach r z x → Reach r z y → r x y → Reach r z y

run_meta do
  for n in [``Le2, ``Le2.below, ``Reach] do
    unless (← getEnv).contains n do throwError "missing: {n}"
    unless ← ImplGen.isIndPred n do throwError "not an inductive predicate: {n}"
    ImplGen.implIndPred n

/- Nested types (`ImplGen.implNested`): through `List` with a parameter, the children not the
   last field; through `Array`, two constructors with children; and `Lean.Syntax`. -/
inductive Tr (α : Type u) where
  | leaf : α → Tr α
  | node : Nat → List (Tr α) → Bool → Tr α
  | empty : Tr α

inductive Tr2 where
  | a : Array Tr2 → Tr2
  | b : String → Array Tr2 → Tr2

/- Several recursive fields in a constructor (`ImplGen.implMultiRec`): with a parameter, the
   recursive fields not last and not adjacent; and `Lean.ParserDescr`, `Std.Format`. -/
inductive Bin (α : Type u) where
  | tip : Bin α
  | one : α → Bin α → Bin α
  | br : Bin α → Nat → Bin α → α → Bin α
  | three : Bin α → Bin α → Bin α → Bin α

run_meta do
  for n in [``Bin, ``Lean.ParserDescr, ``Std.Format] do
    unless ← ImplGen.isMultiRec n do throwError "not a type with several recursive fields: {n}"
    ImplGen.implMultiRec n

run_meta do
  for n in [``Tr, ``Tr2, ``Lean.Syntax] do
    unless ← ImplGen.isNestedTree n do throwError "not a nested type of that kind: {n}"
    ImplGen.implNested n
