/-
Test cases for the Isabelle checker, positive and negative.

  lean -o Dump.olean Dump.lean
  LEAN_PATH=. lean Tests.lean        (writes ../export/tests.sexp)

A declaration named `pos.*` must be accepted and one named `neg.*` must be rejected. The
positive cases are theorems that Lean itself checks here. A negative case is a well-formed
statement paired with a proof of a different statement, or a raw ill-typed term; none of them
is added to Lean's environment.
-/
import Dump
open Lean Meta Elab Term Command

structure Pt where
  x : Nat
  y : Nat

/-! Positive cases -/

theorem pos.k_rule (h : (0 : Nat) = 0) : @Eq.rec Nat 0 (fun _ _ => Nat) 5 0 h = 5 := rfl
theorem pos.struct_eta (p : Pt) : p = ⟨p.x, p.y⟩ := rfl
theorem pos.unit_eta (a b : Unit) : a = b := rfl
theorem pos.proof_irrel (p : Prop) (h1 h2 : p) : h1 = h2 := rfl
theorem pos.fun_eta (f : Nat → Nat) : (fun x => f x) = f := rfl
theorem pos.nat_lit : (2 : Nat) + 2 = 4 := rfl
theorem pos.proj (a b : Nat) : (Pt.mk a b).y = b := rfl
theorem pos.beta_let (a : Nat) : (let f := fun (x : Nat) => x; f a) = a := rfl
def pos.univ.{u, v} (α : Sort u) (β : Sort v) : Type (imax u v) := PLift (α → β)

/-! Negative cases -/

/-- Statement `ty` with the proof `val`, which proves something else. -/
def mismatch (name : Name) (ty val : TermElabM Syntax) : TermElabM Extra := do
  let ty ← elabType (← ty)
  let val ← elabTerm (← val) none
  synthesizeSyntheticMVarsNoPostponing
  return { name, type := ← instantiateMVars ty, value := ← instantiateMVars val }

elab "#dump_tests" : command => do
  let extras ← liftTermElabM do
    let nat := Lean.mkConst ``Nat
    return [
      -- the K-rule needs the two sides of the equation to be equal
      ← mismatch `neg.k_rule
          `(∀ h : (0 : Nat) = 1, @Eq.rec Nat 0 (fun _ _ => Nat) 5 1 h = 5)
          `(fun (_ : (0 : Nat) = 1) => (rfl : (5 : Nat) = 5)),
      -- structure eta with the fields swapped
      ← mismatch `neg.struct_eta
          `(∀ p : Pt, p = ⟨p.y, p.x⟩)
          `(fun (p : Pt) => (rfl : p = p)),
      -- no eta for a type with two constructors
      ← mismatch `neg.unit_eta
          `(∀ a b : Bool, a = b)
          `(fun (a _ : Bool) => (rfl : a = a)),
      -- proof irrelevance is for proofs only
      ← mismatch `neg.proof_irrel
          `(∀ a b : Nat, a = b)
          `(fun (a _ : Nat) => (rfl : a = a)),
      -- eta does not identify different functions
      ← mismatch `neg.fun_eta
          `(∀ f g : Nat → Nat, (fun x => f x) = g)
          `(fun (f _ : Nat → Nat) => (rfl : f = f)),
      ← mismatch `neg.nat_lit
          `((2 : Nat) + 2 = 5)
          `((rfl : (4 : Nat) = 4)),
      ← mismatch `neg.proj
          `(∀ a b : Nat, (Pt.mk a b).y = a)
          `(fun (a _ : Nat) => (rfl : a = a)),
      -- a proof of the wrong proposition
      ← mismatch `neg.wrong_prop `(False) `(True.intro),
      -- `Type : Type` does not hold
      { name := `neg.type_in_type, type := mkSort 1, value := mkSort 1 },
      -- a function applied to an argument of the wrong type
      { name := `neg.app, type := nat, value := mkApp (Lean.mkConst ``Nat.succ) (Lean.mkConst ``True) },
      -- too many arguments
      { name := `neg.app_arity, type := nat,
        value := mkApp (mkApp (Lean.mkConst ``Nat.succ) (Lean.mkConst ``Nat.zero)) (Lean.mkConst ``Nat.zero) },
      -- the declared type is not a type
      { name := `neg.not_a_type, type := Lean.mkConst ``Nat.zero, value := Lean.mkConst ``Nat.zero },
      -- a wrong number of universe levels
      { name := `neg.levels, type := mkSort 1, value := Lean.mkConst ``Nat [Level.zero] },
      -- a projection that does not exist
      { name := `neg.proj_index, type := mkForall `p .default (Lean.mkConst ``Pt) nat,
        value := mkLambda `p .default (Lean.mkConst ``Pt) (mkProj ``Pt 2 (mkBVar 0)) },
      -- a projection out of something that is not a structure
      { name := `neg.proj_nat, type := mkForall `n .default nat nat,
        value := mkLambda `n .default nat (mkProj ``Nat 0 (mkBVar 0)) },
      -- an unknown constant and a loose bound variable
      { name := `neg.unknown, type := nat, value := Lean.mkConst `no.such.constant },
      { name := `neg.loose_bvar, type := nat, value := mkBVar 0 }
    ]
  let env ← getEnv
  dumpTo env "../export/tests.sexp"
    [``pos.k_rule, ``pos.struct_eta, ``pos.unit_eta, ``pos.proof_irrel, ``pos.fun_eta,
     ``pos.nat_lit, ``pos.proj, ``pos.beta_let, ``pos.univ, ``eq_of_heq]
    extras

#dump_tests
