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

/- Families (`ImplGen.implFamily`): several recursive fields in a constructor, with a parameter,
   the recursive fields not last and not adjacent; an indexed family with an index that depends
   on another; a mutual group; a mutual indexed group; and `Lean.ParserDescr`, `Std.Format`,
   `Lean.Name`, and from `Std` `BVExpr` (indexed) and `DTreeMap.Internal.Impl` (in
   `Type (max u v)`).

   Nested groups: through `List` with a parameter, the children not the last field; through
   `Array` (and so `List`), two constructors with children; through `Option` and through
   `List (Nat × I)`; nested fields next to direct ones and two in one constructor; nested in two
   levels (`List (Option I)`); a mutual nested group; through an indexed family (`Vec I n`), with
   the index a field and a constant; through a container that is nested itself; `Lean.Syntax`,
   `Lean.Json` and `Lean.PrefixTreeNode` (through `Std` tree maps, at functions), and
   `Lean.Elab.InfoTree` and `Lean.Widget.MsgEmbed` (through nested containers). -/
inductive Bin (α : Type u) where
  | tip : Bin α
  | one : α → Bin α → Bin α
  | br : Bin α → Nat → Bin α → α → Bin α
  | three : Bin α → Bin α → Bin α → Bin α

inductive Vec (α : Type u) : Nat → Type u
  | nil : Vec α 0
  | cons {n : Nat} : α → Vec α n → Vec α (n + 1)

inductive Fin2 : Nat → Type
  | fz {n : Nat} : Fin2 (n + 1)
  | fs {n : Nat} : Fin2 n → Fin2 (n + 1)

mutual
inductive Ev : Type
  | zero : Ev
  | succ : Od → Ev
inductive Od : Type
  | succ : Ev → Od
end

mutual
inductive FA : Nat → Type
  | a0 : FA 0
  | a1 {n : Nat} : FB n → FA (n + 1)
inductive FB : Nat → Type
  | b {n : Nat} : FA n → FA n → FB n
end

inductive Tr (α : Type u) where
  | leaf : α → Tr α
  | node : Nat → List (Tr α) → Bool → Tr α
  | empty : Tr α

inductive Tr2 where
  | a : Array Tr2 → Tr2
  | b : String → Array Tr2 → Tr2

inductive OT where
  | nd : Option OT → Nat → OT

inductive PT where
  | nd : List (Nat × PT) → PT

inductive Mix where
  | z : Mix
  | m : Mix → List Mix → Option Mix → Mix → Mix

inductive LO where
  | nd : List (Option LO) → LO

inductive VT where
  | nd : (n : Nat) → Vec VT n → VT

inductive VT2 (α : Type u) where
  | lf : α → VT2 α
  | nd : Vec (VT2 α) 2 → List (VT2 α) → VT2 α

inductive RoseC (α : Type u) where
  | nd : α → List (RoseC α) → RoseC α

inductive UR where
  | z : UR
  | mk : RoseC UR → Option UR → UR

mutual
inductive MA where
  | a : List MB → MA
inductive MB where
  | b : MA → Option MB → MB
end

run_meta do
  for n in [``Bin, ``Vec, ``Fin2, ``Ev, ``FA, ``Lean.ParserDescr, ``Std.Format, ``Lean.Name,
      ``Std.Tactic.BVDecide.BVExpr, ``Std.DTreeMap.Internal.Impl,
      ``Tr, ``Tr2, ``OT, ``PT, ``Mix, ``LO, ``MA, ``VT, ``VT2, ``UR, ``Lean.Syntax, ``Lean.Json, ``Lean.PrefixTreeNode,
      ``Lean.Elab.InfoTree, ``Lean.Widget.MsgEmbed] do
    unless ← ImplGen.isFamily n do throwError "not a family of that kind: {n}"
    ImplGen.implFamily n
