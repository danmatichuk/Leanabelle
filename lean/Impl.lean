/-
Implementations of inductive types, for the Isabelle side.

There, an inductive type other than `Nat`, `Eq` and structures is not modelled as such. Each of
its constants `c` is given the body of the definition `Impl.c` below, with the prefix removed from
the constants in it, and that body is checked against the type that Lean gives to `c`. Helper
definitions live in `ImplAux`.

Propositions are implemented by their impredicative encodings. Large elimination out of them
goes through a cast along an equation between types, which `Eq.rec` provides. `Bool` is a
subtype of `Nat`.

  lean -o Impl.olean Impl.lean
-/
set_option linter.defProp false

namespace Impl

def True : Prop := ∀ p : Prop, p → p
def True.intro : Impl.True := fun _ h => h

def False : Prop := ∀ p : Prop, p
def False.rec.{u} (motive : Impl.False → Sort u) (t : Impl.False) : motive t :=
  cast (t (PUnit.{u} = motive t)) PUnit.unit

def Iff (a b : Prop) : Prop := ∀ p : Prop, ((a → b) → (b → a) → p) → p
def Iff.intro {a b : Prop} (mp : a → b) (mpr : b → a) : Impl.Iff a b := fun _ k => k mp mpr

end Impl

/-- The numbers below two. -/
def ImplAux.BoolP (n : Nat) : Prop :=
  @Nat.rec (fun _ => Prop) Impl.True
    (fun m _ => @Nat.rec (fun _ => Prop) Impl.True (fun _ _ => Impl.False) m) n

namespace Impl

def Bool : Type := PSigma ImplAux.BoolP
def Bool.false : Impl.Bool := ⟨Nat.zero, Impl.True.intro⟩
def Bool.true : Impl.Bool := ⟨Nat.succ Nat.zero, Impl.True.intro⟩
def Bool.rec.{u} {motive : Impl.Bool → Sort u} (f : motive Impl.Bool.false)
    (t : motive Impl.Bool.true) (b : Impl.Bool) : motive b :=
  @Nat.rec (fun n => (h : ImplAux.BoolP n) → motive ⟨n, h⟩)
    (fun _ => f)
    (fun m _ => @Nat.rec (fun m => (h : ImplAux.BoolP (Nat.succ m)) → motive ⟨Nat.succ m, h⟩)
      (fun _ => t)
      (fun k _ h => Impl.False.rec (fun _ => motive ⟨Nat.succ (Nat.succ k), h⟩) h)
      m)
    b.1 b.2

end Impl

/-- What to export along with the targets. -/
def implRoots : List Lean.Name :=
  [``Impl.True, ``Impl.True.intro, ``Impl.False, ``Impl.False.rec, ``Impl.Iff, ``Impl.Iff.intro,
   ``ImplAux.BoolP, ``Impl.Bool, ``Impl.Bool.false, ``Impl.Bool.true, ``Impl.Bool.rec]
