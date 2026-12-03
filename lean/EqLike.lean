/-
Families in `Prop` with one constructor whose fields are proofs, which eliminate into every
universe like `Eq` (as `Presieve.singleton` and `AddCircle.EndpointIdent` in Mathlib). Their
implementations are generated (`ImplGen.implEqLike`), and checked by the kernel there.

  LEAN_PATH=. lean EqLike.lean      (writes ../export/eqlike_base.sexp and eqlike_target.sexp)
-/
import ConeExport

/-- one index -/
inductive Sing {α : Type} (a : α) : α → Prop
  | mk : Sing a a

/-- two indices, and a field that is a proof -/
inductive Ends (a b : Nat) : Nat → Nat → Prop
  | mk (h : a ≤ b) : Ends a b a (b + 0)

noncomputable def Sing.transp {a b : Nat} (h : Sing a b) (P : Nat → Type) (v : P a) : P b :=
  Sing.rec (motive := fun b _ => P b) v h

noncomputable def Ends.count {a b x y : Nat} (h : Ends a b x y) : Nat :=
  Ends.rec (motive := fun _ _ _ => Nat) (fun _ => a + b) h

theorem Sing.transp_self (a : Nat) (P : Nat → Type) (v : P a) : Sing.transp Sing.mk P v = v := rfl

theorem Ends.count_mk (a b : Nat) (h : a ≤ b) : Ends.count (Ends.mk h) = a + b := rfl

theorem Ends.le {a b x y : Nat} (h : Ends a b x y) : a ≤ b := by
  cases h with
  | mk h => exact h

#port_cone "C:/Users/user/Documents/Code/CIC/export/eqlike_base.sexp" "C:/Users/user/Documents/Code/CIC/export/eqlike_target.sexp" Sing.transp_self Ends.count_mk Ends.le
