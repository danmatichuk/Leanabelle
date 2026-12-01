/-
Implementations of inductive types, for the Isabelle side.

There, an inductive type other than `Nat`, `Eq` and structures is not modelled as such. Each of
its constants `c` is given the body of the definition `Impl.c` below, with the prefix removed from
the constants in it, and that body is checked against the type that Lean gives to `c`. Helper
definitions live in `ImplAux`.

Propositions are implemented by their impredicative encodings. Large elimination out of them
goes through a cast along an equation between types, which `Eq.rec` provides. `Bool` is a
subtype of `Nat`.

Other types with several constructors (or none), no indices and no recursion, like `Option`,
`Sum`, `Int` and enumerations, get their implementations from `ImplGen.implSumType`: the number
of the constructor, paired with the fields of that constructor.

  lean -o Impl.olean Impl.lean
-/
set_option linter.defProp false

/-- Dependent pairs, for the implementations of types with several constructors
    (`ImplGen.implSumType`); as `PSigma`, which comes too late in Lean's library for the types
    of `Init.Prelude`. -/
structure ImplAux.DPair.{u, v} {α : Sort u} (β : α → Sort v) : Sort (max 1 u v) where
  fst : α
  snd : β fst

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

def Bool : Type := Subtype ImplAux.BoolP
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

namespace Impl

def True.rec.{u} {motive : Impl.True → Sort u} (intro : motive Impl.True.intro)
    (t : Impl.True) : motive t := intro

def Iff.mp {a b : Prop} (self : Impl.Iff a b) : a → b := self (a → b) (fun x _ => x)
def Iff.mpr {a b : Prop} (self : Impl.Iff a b) : b → a := self (b → a) (fun _ y => y)
def Iff.rec.{u} {a b : Prop} {motive : Impl.Iff a b → Sort u}
    (intro : (mp : a → b) → (mpr : b → a) → motive (Impl.Iff.intro mp mpr))
    (t : Impl.Iff a b) : motive t := intro (Impl.Iff.mp t) (Impl.Iff.mpr t)

def And (a b : Prop) : Prop := ∀ p : Prop, (a → b → p) → p
def And.intro {a b : Prop} (left : a) (right : b) : Impl.And a b := fun _ k => k left right
def And.left {a b : Prop} (self : Impl.And a b) : a := self a (fun x _ => x)
def And.right {a b : Prop} (self : Impl.And a b) : b := self b (fun _ y => y)
def And.rec.{u} {a b : Prop} {motive : Impl.And a b → Sort u}
    (intro : (left : a) → (right : b) → motive (Impl.And.intro left right))
    (t : Impl.And a b) : motive t := intro (Impl.And.left t) (Impl.And.right t)

/- Lean's `casesOn` of a structure uses primitive projections, which are not available for
   a structure in `Prop` that is implemented here. -/
def Iff.casesOn.{u} {a b : Prop} {motive : Impl.Iff a b → Sort u} (t : Impl.Iff a b)
    (intro : (mp : a → b) → (mpr : b → a) → motive (Impl.Iff.intro mp mpr)) : motive t :=
  intro (Impl.Iff.mp t) (Impl.Iff.mpr t)
def And.casesOn.{u} {a b : Prop} {motive : Impl.And a b → Sort u} (t : Impl.And a b)
    (intro : (left : a) → (right : b) → motive (Impl.And.intro left right)) : motive t :=
  intro (Impl.And.left t) (Impl.And.right t)

def Or (a b : Prop) : Prop := ∀ p : Prop, (a → p) → (b → p) → p
def Or.inl {a b : Prop} (h : a) : Impl.Or a b := fun _ f _ => f h
def Or.inr {a b : Prop} (h : b) : Impl.Or a b := fun _ _ g => g h
def Or.rec {a b : Prop} {motive : Impl.Or a b → Prop}
    (inl : ∀ h : a, motive (Impl.Or.inl h)) (inr : ∀ h : b, motive (Impl.Or.inr h))
    (t : Impl.Or a b) : motive t := t (motive t) (fun h => inl h) (fun h => inr h)

def Exists.{u} {α : Sort u} (p : α → Prop) : Prop := ∀ q : Prop, (∀ x, p x → q) → q
def Exists.intro.{u} {α : Sort u} {p : α → Prop} (w : α) (h : p w) : Impl.Exists p :=
  fun _ k => k w h
def Exists.rec.{u} {α : Sort u} {p : α → Prop} {motive : Impl.Exists p → Prop}
    (intro : ∀ (w : α) (h : p w), motive (Impl.Exists.intro w h))
    (t : Impl.Exists p) : motive t := t (motive t) (fun w h => intro w h)

/- Heterogeneous equality: the types are equal, and the values are equal along that equation. -/
def HEq.{u} {α : Sort u} (a : α) {β : Sort u} (b : β) : Prop :=
  ∀ p : Prop, ((h : α = β) → cast h a = b → p) → p
def HEq.refl.{u} {α : Sort u} (a : α) : Impl.HEq a a := fun _ k => k rfl rfl
noncomputable def HEq.rec.{u_1, u} {α : Sort u} {a : α}
    {motive : {β : Sort u} → (b : β) → Impl.HEq a b → Sort u_1}
    (refl : motive a (Impl.HEq.refl a)) {β : Sort u} {b : β} (t : Impl.HEq a b) : motive b t := by
  have h : α = β := t (α = β) (fun h _ => h)
  subst h
  have e : cast rfl a = b := t (cast rfl a = b) (fun _ e => e)
  subst e
  exact refl

/- `Nat.le`, an inductive predicate that eliminates into `Prop` only, by its impredicative
   encoding: the least relation closed under the two constructors. The recursor with a motive
   that depends on the proof goes through the encoded pair of a proof and the motive at it. -/
def Nat.le (n m : Nat) : Prop :=
  ∀ P : Nat → Prop, P n → (∀ m, P m → P (Nat.succ m)) → P m
def Nat.le.refl {n : Nat} : Impl.Nat.le n n := fun _ r _ => r
def Nat.le.step {n m : Nat} (h : Impl.Nat.le n m) : Impl.Nat.le n (Nat.succ m) :=
  fun P r s => s m (h P r s)
def Nat.le.rec {n : Nat} {motive : (a : Nat) → Impl.Nat.le n a → Prop}
    (refl : motive n Impl.Nat.le.refl)
    (step : ∀ {m : Nat} (a : Impl.Nat.le n m), motive m a → motive (Nat.succ m) (Impl.Nat.le.step a))
    {a : Nat} (t : Impl.Nat.le n a) : motive a t :=
  t (fun a => ∀ q : Prop, ((h : Impl.Nat.le n a) → motive a h → q) → q)
    (fun _ k => k Impl.Nat.le.refl refl)
    (fun _ ih _ k => ih _ (fun h mh => k (Impl.Nat.le.step h) (step h mh)))
    (motive a t) (fun _ mh => mh)

/- The auxiliary predicate that Lean derives for structural recursion over `Nat.le`, in the
   same way. -/
def Nat.le.below {n : Nat} {motive : (a : Nat) → Impl.Nat.le n a → Prop} {a : Nat}
    (t : Impl.Nat.le n a) : Prop :=
  ∀ P : (a : Nat) → Impl.Nat.le n a → Prop,
    P n Impl.Nat.le.refl →
    (∀ (m : Nat) (h : Impl.Nat.le n m), P m h → motive m h → P (Nat.succ m) (Impl.Nat.le.step h)) →
    P a t
def Nat.le.below.refl {n : Nat} {motive : (a : Nat) → Impl.Nat.le n a → Prop} :
    @Impl.Nat.le.below n motive n Impl.Nat.le.refl := fun _ r _ => r
def Nat.le.below.step {n : Nat} {motive : (a : Nat) → Impl.Nat.le n a → Prop} {m : Nat}
    (a : Impl.Nat.le n m) (ih : @Impl.Nat.le.below n motive m a) (a_ih : motive m a) :
    @Impl.Nat.le.below n motive (Nat.succ m) (Impl.Nat.le.step a) :=
  fun P r s => s m a (ih P r s) a_ih
def Nat.le.below.rec {n : Nat} {motive : (a : Nat) → Impl.Nat.le n a → Prop}
    {motive_1 : {a : Nat} → (t : Impl.Nat.le n a) → @Impl.Nat.le.below n motive a t → Prop}
    (refl : motive_1 Impl.Nat.le.refl Impl.Nat.le.below.refl)
    (step : ∀ {m : Nat} (a : Impl.Nat.le n m) (ih : @Impl.Nat.le.below n motive m a)
      (a_ih : motive m a),
      motive_1 a ih → motive_1 (Impl.Nat.le.step a) (Impl.Nat.le.below.step a ih a_ih))
    {a : Nat} {t : Impl.Nat.le n a} (x : @Impl.Nat.le.below n motive a t) : motive_1 t x :=
  x (fun a t => ∀ q : Prop, ((b : @Impl.Nat.le.below n motive a t) → motive_1 t b → q) → q)
    (fun _ k => k Impl.Nat.le.below.refl refl)
    (fun _ h ihP mh _ k =>
      ihP _ (fun b mb => k (Impl.Nat.le.below.step h b mh) (step h b mh mb)))
    (motive_1 t x) (fun _ mb => mb)

/- Recursors of structures, by projections. -/

def PUnit.rec.{u_1, u} {motive : _root_.PUnit.{u} → Sort u_1} (unit : motive _root_.PUnit.unit)
    (t : _root_.PUnit.{u}) : motive t := unit

def PProd.rec.{u_1, u, v} {α : Sort u} {β : Sort v} {motive : _root_.PProd α β → Sort u_1}
    (mk : (fst : α) → (snd : β) → motive ⟨fst, snd⟩) (t : _root_.PProd α β) : motive t :=
  mk t.1 t.2

def PSigma.rec.{u_1, u, v} {α : Sort u} {β : α → Sort v} {motive : _root_.PSigma β → Sort u_1}
    (mk : (fst : α) → (snd : β fst) → motive ⟨fst, snd⟩) (t : _root_.PSigma β) : motive t :=
  mk t.1 t.2

def Decidable.rec.{u} {p : Prop} {motive : _root_.Decidable p → Sort u}
    (intro : (decide : _root_.Bool) → (reflects_decide : decide.Reflects p) →
      motive ⟨decide, reflects_decide⟩)
    (t : _root_.Decidable p) : motive t :=
  intro t.1 t.2

end Impl

/-! The equations that determine the operations on natural numbers which Lean's kernel computes
    on literals. The Isabelle side derives from them that the constants are those operations,
    and then computes them on literals too (`s_natop`). They are stated with `Nat.zero` and
    `Nat.succ`, without type classes, and hold by computation. -/
namespace ImplAux.NatOp

theorem add_zero (n : Nat) : Nat.add n Nat.zero = n := rfl
theorem add_succ (n m : Nat) : Nat.add n (Nat.succ m) = Nat.succ (Nat.add n m) := rfl
theorem mul_zero (n : Nat) : Nat.mul n Nat.zero = Nat.zero := rfl
theorem mul_succ (n m : Nat) : Nat.mul n (Nat.succ m) = Nat.add (Nat.mul n m) n := rfl
theorem pred_zero : Nat.pred Nat.zero = Nat.zero := rfl
theorem pred_succ (n : Nat) : Nat.pred (Nat.succ n) = n := rfl
theorem sub_zero (n : Nat) : Nat.sub n Nat.zero = n := rfl
theorem sub_succ (n m : Nat) : Nat.sub n (Nat.succ m) = Nat.pred (Nat.sub n m) := rfl
theorem pow_zero (n : Nat) : Nat.pow n Nat.zero = Nat.succ Nat.zero := rfl
theorem pow_succ (n m : Nat) : Nat.pow n (Nat.succ m) = Nat.mul (Nat.pow n m) n := rfl

/-! Comparisons have a result in `Bool`. They go through a function into `Nat` that the Isabelle
    side takes for an operation, and an equation that the checker rewrites with when both
    arguments are literals. -/
noncomputable def ofBool (b : Bool) : Nat := @Bool.rec (fun _ => Nat) Nat.zero (Nat.succ Nat.zero) b
noncomputable def toBool (n : Nat) : Bool := @Nat.rec (fun _ => Bool) false (fun _ _ => true) n
theorem toBool_ofBool (b : Bool) : toBool (ofBool b) = b :=
  @Bool.rec (fun b => toBool (ofBool b) = b) rfl rfl b

noncomputable def ble (n m : Nat) : Nat := ofBool (Nat.ble n m)
theorem ble_zz : ble Nat.zero Nat.zero = Nat.succ Nat.zero := rfl
theorem ble_zs (m : Nat) : ble Nat.zero (Nat.succ m) = Nat.succ Nat.zero := rfl
theorem ble_sz (n : Nat) : ble (Nat.succ n) Nat.zero = Nat.zero := rfl
theorem ble_ss (n m : Nat) : ble (Nat.succ n) (Nat.succ m) = ble n m := rfl
theorem ble_eq (n m : Nat) : Nat.ble n m = toBool (ble n m) := Eq.symm (toBool_ofBool _)

noncomputable def beq (n m : Nat) : Nat := ofBool (Nat.beq n m)
theorem beq_zz : beq Nat.zero Nat.zero = Nat.succ Nat.zero := rfl
theorem beq_zs (m : Nat) : beq Nat.zero (Nat.succ m) = Nat.zero := rfl
theorem beq_sz (n : Nat) : beq (Nat.succ n) Nat.zero = Nat.zero := rfl
theorem beq_ss (n m : Nat) : beq (Nat.succ n) (Nat.succ m) = beq n m := rfl
theorem beq_eq (n m : Nat) : Nat.beq n m = toBool (beq n m) := Eq.symm (toBool_ofBool _)

/-! Division and remainder, together: what determines them, from the library
    (`Init.Data.Nat.Div.Basic`). They are not proved by computation, so they are exported with
    the module of `Nat.div_add_mod`, not with that of `Nat.div`. -/
theorem div_zero (n : Nat) : Nat.div n Nat.zero = Nat.zero := Nat.div_zero n
theorem div_mod (n m : Nat) : Nat.add (Nat.mul m (Nat.div n m)) (Nat.mod n m) = n :=
  Nat.div_add_mod n m
theorem mod_lt (n m : Nat) : ble (Nat.succ (Nat.mod n (Nat.succ m))) (Nat.succ m) = Nat.succ Nat.zero :=
  congrArg ofBool (Nat.ble_eq.mpr (Nat.mod_lt n (Nat.succ_pos m)))

/-! Bitwise operations (`Init.Data.Nat.Bitwise.Basic`), by their recursion on the halves of the
    arguments; the bit of a step is a function of the two remainders, given by comparisons with
    one. `Nat.bitwise` is defined by well-founded recursion; its unfolding is proved here with
    `WellFounded.Nat.fix_eq`, without the equation lemmas that Lean would generate for it. -/
section
attribute [local semireducible] Nat.bitwise

theorem bitwise_unfold (f : Bool → Bool → Bool) (n m : Nat) :
    Nat.bitwise f n m =
      (if n = 0 then (if f false true = true then m else 0)
       else if m = 0 then (if f true false = true then n else 0)
       else if f (decide (n % 2 = 1)) (decide (m % 2 = 1)) = true
         then Nat.bitwise f (n / 2) (m / 2) + Nat.bitwise f (n / 2) (m / 2) + 1
         else Nat.bitwise f (n / 2) (m / 2) + Nat.bitwise f (n / 2) (m / 2)) := by
  show Nat.bitwise._unary f ⟨n, m⟩ = _
  delta Nat.bitwise._unary
  rw [WellFounded.Nat.fix_eq]
  rfl

theorem decide_eq (a b : Nat) : decide (a = b) = Nat.beq a b := by
  cases h : Nat.beq a b
  · exact decide_eq_false (Nat.ne_of_beq_eq_false h)
  · exact decide_eq_true (Nat.eq_of_beq_eq_true h)

/-- `if` on `Nat.succ n = 0`, for small branches: the step below rewrites with it instead of
    reducing the `if` with its large branches, which the checker does slowly (it checks every
    argument it substitutes). -/
theorem ite_succ_eq_zero (n X Y : Nat) : (if Nat.succ n = 0 then X else Y) = Y := rfl

/-- The step on two bits, with the halves and the bits as variables. -/
theorem bitwise_bit (f : Bool → Bool → Bool) (bit : Nat → Nat → Nat)
    (hb : ∀ x y : Bool, ofBool (f x y) = bit (ofBool x) (ofBool y)) (a b r : Nat) :
    (if f (Nat.beq a 1) (Nat.beq b 1) = true then r + r + 1 else r + r) =
      Nat.add (Nat.add r r) (bit (ofBool (Nat.beq a 1)) (ofBool (Nat.beq b 1))) := by
  rw [← hb]; cases f (Nat.beq a 1) (Nat.beq b 1) <;> rfl

theorem bitwise_unfold_ss (f : Bool → Bool → Bool) (n m : Nat) :
    Nat.bitwise f (Nat.succ n) (Nat.succ m) =
      (if f (Nat.beq (Nat.succ n % 2) 1) (Nat.beq (Nat.succ m % 2) 1) = true
         then Nat.bitwise f (Nat.succ n / 2) (Nat.succ m / 2) + Nat.bitwise f (Nat.succ n / 2) (Nat.succ m / 2) + 1
         else Nat.bitwise f (Nat.succ n / 2) (Nat.succ m / 2) + Nat.bitwise f (Nat.succ n / 2) (Nat.succ m / 2)) := by
  rw [bitwise_unfold, ite_succ_eq_zero, ite_succ_eq_zero, decide_eq, decide_eq]

theorem bitwise_ss (f : Bool → Bool → Bool) (bit : Nat → Nat → Nat)
    (hb : ∀ x y : Bool, ofBool (f x y) = bit (ofBool x) (ofBool y)) (n m : Nat) :
    Nat.bitwise f (Nat.succ n) (Nat.succ m) =
      Nat.add
        (Nat.add (Nat.bitwise f (Nat.div (Nat.succ n) (Nat.succ (Nat.succ Nat.zero)))
                    (Nat.div (Nat.succ m) (Nat.succ (Nat.succ Nat.zero))))
                 (Nat.bitwise f (Nat.div (Nat.succ n) (Nat.succ (Nat.succ Nat.zero)))
                    (Nat.div (Nat.succ m) (Nat.succ (Nat.succ Nat.zero)))))
        (bit (beq (Nat.mod (Nat.succ n) (Nat.succ (Nat.succ Nat.zero))) (Nat.succ Nat.zero))
             (beq (Nat.mod (Nat.succ m) (Nat.succ (Nat.succ Nat.zero))) (Nat.succ Nat.zero))) :=
  (bitwise_unfold_ss f n m).trans (bitwise_bit f bit hb _ _ _)

theorem land_zl (m : Nat) : Nat.land Nat.zero m = Nat.zero := by
  show Nat.bitwise and 0 m = 0; rw [bitwise_unfold]; rfl
theorem land_sz (n : Nat) : Nat.land (Nat.succ n) Nat.zero = Nat.zero := by
  show Nat.bitwise and (Nat.succ n) 0 = 0; rw [bitwise_unfold]; rfl
theorem land_ss (n m : Nat) : Nat.land (Nat.succ n) (Nat.succ m) =
    Nat.add
      (Nat.add (Nat.land (Nat.div (Nat.succ n) (Nat.succ (Nat.succ Nat.zero)))
                  (Nat.div (Nat.succ m) (Nat.succ (Nat.succ Nat.zero))))
               (Nat.land (Nat.div (Nat.succ n) (Nat.succ (Nat.succ Nat.zero)))
                  (Nat.div (Nat.succ m) (Nat.succ (Nat.succ Nat.zero)))))
      (Nat.mul (beq (Nat.mod (Nat.succ n) (Nat.succ (Nat.succ Nat.zero))) (Nat.succ Nat.zero))
               (beq (Nat.mod (Nat.succ m) (Nat.succ (Nat.succ Nat.zero))) (Nat.succ Nat.zero))) :=
  bitwise_ss and Nat.mul (fun x y => by cases x <;> cases y <;> rfl) n m

theorem lor_zl (m : Nat) : Nat.lor Nat.zero m = m := by
  show Nat.bitwise or 0 m = m; rw [bitwise_unfold]; rfl
theorem lor_sz (n : Nat) : Nat.lor (Nat.succ n) Nat.zero = Nat.succ n := by
  show Nat.bitwise or (Nat.succ n) 0 = _; rw [bitwise_unfold]; rfl
theorem lor_ss (n m : Nat) : Nat.lor (Nat.succ n) (Nat.succ m) =
    Nat.add
      (Nat.add (Nat.lor (Nat.div (Nat.succ n) (Nat.succ (Nat.succ Nat.zero)))
                  (Nat.div (Nat.succ m) (Nat.succ (Nat.succ Nat.zero))))
               (Nat.lor (Nat.div (Nat.succ n) (Nat.succ (Nat.succ Nat.zero)))
                  (Nat.div (Nat.succ m) (Nat.succ (Nat.succ Nat.zero)))))
      (Nat.sub
        (Nat.add (beq (Nat.mod (Nat.succ n) (Nat.succ (Nat.succ Nat.zero))) (Nat.succ Nat.zero))
                 (beq (Nat.mod (Nat.succ m) (Nat.succ (Nat.succ Nat.zero))) (Nat.succ Nat.zero)))
        (Nat.mul (beq (Nat.mod (Nat.succ n) (Nat.succ (Nat.succ Nat.zero))) (Nat.succ Nat.zero))
                 (beq (Nat.mod (Nat.succ m) (Nat.succ (Nat.succ Nat.zero))) (Nat.succ Nat.zero)))) :=
  bitwise_ss or (fun a b => Nat.sub (Nat.add a b) (Nat.mul a b))
    (fun x y => by cases x <;> cases y <;> rfl) n m

theorem xor_zl (m : Nat) : Nat.xor Nat.zero m = m := by
  show Nat.bitwise bne 0 m = m; rw [bitwise_unfold]; rfl
theorem xor_sz (n : Nat) : Nat.xor (Nat.succ n) Nat.zero = Nat.succ n := by
  show Nat.bitwise bne (Nat.succ n) 0 = _; rw [bitwise_unfold]; rfl
theorem xor_ss (n m : Nat) : Nat.xor (Nat.succ n) (Nat.succ m) =
    Nat.add
      (Nat.add (Nat.xor (Nat.div (Nat.succ n) (Nat.succ (Nat.succ Nat.zero)))
                  (Nat.div (Nat.succ m) (Nat.succ (Nat.succ Nat.zero))))
               (Nat.xor (Nat.div (Nat.succ n) (Nat.succ (Nat.succ Nat.zero)))
                  (Nat.div (Nat.succ m) (Nat.succ (Nat.succ Nat.zero)))))
      (Nat.sub
        (Nat.add (beq (Nat.mod (Nat.succ n) (Nat.succ (Nat.succ Nat.zero))) (Nat.succ Nat.zero))
                 (beq (Nat.mod (Nat.succ m) (Nat.succ (Nat.succ Nat.zero))) (Nat.succ Nat.zero)))
        (Nat.mul (Nat.succ (Nat.succ Nat.zero))
          (Nat.mul (beq (Nat.mod (Nat.succ n) (Nat.succ (Nat.succ Nat.zero))) (Nat.succ Nat.zero))
                   (beq (Nat.mod (Nat.succ m) (Nat.succ (Nat.succ Nat.zero))) (Nat.succ Nat.zero))))) :=
  bitwise_ss bne (fun a b => Nat.sub (Nat.add a b) (Nat.mul (Nat.succ (Nat.succ Nat.zero)) (Nat.mul a b)))
    (fun x y => by cases x <;> cases y <;> rfl) n m
end

theorem shl_zero (n : Nat) : Nat.shiftLeft n Nat.zero = n := rfl
theorem shl_succ (n m : Nat) :
    Nat.shiftLeft n (Nat.succ m) = Nat.shiftLeft (Nat.mul (Nat.succ (Nat.succ Nat.zero)) n) m := rfl
theorem shr_zero (n : Nat) : Nat.shiftRight n Nat.zero = n := rfl
theorem shr_succ (n m : Nat) :
    Nat.shiftRight n (Nat.succ m) = Nat.div (Nat.shiftRight n m) (Nat.succ (Nat.succ Nat.zero)) := rfl

/-! The greatest common divisor (`Init.Data.Nat.Gcd`), by Euclid's step. `Nat.gcd` is defined by
    well-founded recursion, which does not compute on literals by unfolding in reasonable time
    (`omega` takes it of numbers near `2^31`); Lean's kernel has it among its operations on
    literals. Exported with the module of `Nat.gcd_succ`. -/
theorem gcd_zero (n : Nat) : Nat.gcd Nat.zero n = n := Nat.gcd_zero_left n
theorem gcd_succ (n m : Nat) :
    Nat.gcd (Nat.succ n) m = Nat.gcd (Nat.mod m (Nat.succ n)) (Nat.succ n) := Nat.gcd_succ n m

end ImplAux.NatOp

/-- How `Acc.rec` computes. `Acc` is not implemented: the Isabelle side has it in its model
    (`Model/CIC_Acc.thy`), where this equation holds; it is taken as a rule there (`s_rule`)
    without its proof being checked. -/
theorem ImplAux.Iota.Acc.intro.{u_1, u} {α : Sort u} {r : α → α → Prop}
    {motive : (a : α) → Acc r a → Sort u_1}
    (intro : (x : α) → (h : ∀ (y : α), r y x → Acc r y) →
      ((y : α) → (a : r y x) → motive y (h y a)) → motive x (Acc.intro x h))
    (x : α) (h : ∀ (y : α), r y x → Acc r y) :
    @Acc.rec α r motive intro x (Acc.intro x h) =
      intro x h (fun y a => @Acc.rec α r motive intro y (h y a)) := rfl

/- The auxiliary predicate that Lean derives for structural recursion over `Acc` (`Acc.brecOn`),
   by `Acc.rec` into `Prop`, which computes by the equation above. It eliminates into every
   sort; its recursor is `Acc.rec` too, the fields of a proof of it at `Acc.intro` taken apart
   by `And.left` and `And.right`. -/
def Impl.Acc.below.{u} {α : Sort u} {r : α → α → Prop} {motive : (a : α) → Acc r a → Prop}
    {a : α} (t : Acc r a) : Prop :=
  @Acc.rec α r (fun _ _ => Prop)
    (fun x h ih => ∀ (y : α) (a : r y x), And (ih y a) (motive y (h y a))) a t
def Impl.Acc.below.intro.{u} {α : Sort u} {r : α → α → Prop} {motive : (a : α) → Acc r a → Prop}
    (x : α) (h : ∀ (y : α), r y x → Acc r y)
    (ih : ∀ (y : α) (a : r y x), @Impl.Acc.below α r motive y (h y a))
    (h_ih : ∀ (y : α) (a : r y x), motive y (h y a)) :
    @Impl.Acc.below α r motive x (Acc.intro x h) :=
  fun y a => And.intro (ih y a) (h_ih y a)
def Impl.Acc.below.rec.{u_1, u} {α : Sort u} {r : α → α → Prop}
    {motive : (a : α) → Acc r a → Prop}
    {motive_1 : {a : α} → (t : Acc r a) → @Impl.Acc.below α r motive a t → Sort u_1}
    (intro : (x : α) → (h : ∀ (y : α), r y x → Acc r y) →
      (ih : ∀ (y : α) (a : r y x), @Impl.Acc.below α r motive y (h y a)) →
      (h_ih : ∀ (y : α) (a : r y x), motive y (h y a)) →
      ((y : α) → (a : r y x) → motive_1 (h y a) (ih y a)) →
      motive_1 (Acc.intro x h) (Impl.Acc.below.intro x h ih h_ih))
    {a : α} {t : Acc r a} (t_1 : @Impl.Acc.below α r motive a t) : motive_1 t t_1 :=
  @Acc.rec α r (fun a t => (b : @Impl.Acc.below α r motive a t) → motive_1 t b)
    (fun x h IH b =>
      intro x h (fun y a => And.left (b y a)) (fun y a => And.right (b y a))
        (fun y a => IH y a (And.left (b y a))))
    a t t_1

/-- How `Quot.lift` computes. The quotient constants are not implemented either: the Isabelle
    side has them in its model (`Model/CIC_Quot.thy`), where this equation holds; it is taken
    as a rule there in the same way. -/
theorem ImplAux.Iota.Quot.mk.{u, v} {α : Sort u} {r : α → α → Prop} {β : Sort v}
    (f : α → β) (h : ∀ (a b : α), r a b → f a = f b) (a : α) :
    @Quot.lift α r β f h (Quot.mk r a) = f a := rfl

/-- The equations, with the constant whose module they are exported with. -/
def natOpEqs : List (Lean.Name × List Lean.Name) :=
  [(``Nat.add, [``ImplAux.NatOp.add_zero, ``ImplAux.NatOp.add_succ]),
   (``Nat.mul, [``ImplAux.NatOp.mul_zero, ``ImplAux.NatOp.mul_succ]),
   (``Nat.pred, [``ImplAux.NatOp.pred_zero, ``ImplAux.NatOp.pred_succ]),
   (``Nat.sub, [``ImplAux.NatOp.sub_zero, ``ImplAux.NatOp.sub_succ]),
   (``Nat.pow, [``ImplAux.NatOp.pow_zero, ``ImplAux.NatOp.pow_succ]),
   (``Nat.ble, [``ImplAux.NatOp.ble_zz, ``ImplAux.NatOp.ble_zs, ``ImplAux.NatOp.ble_sz,
      ``ImplAux.NatOp.ble_ss, ``ImplAux.NatOp.ble_eq]),
   (``Nat.beq, [``ImplAux.NatOp.beq_zz, ``ImplAux.NatOp.beq_zs, ``ImplAux.NatOp.beq_sz,
      ``ImplAux.NatOp.beq_ss, ``ImplAux.NatOp.beq_eq]),
   (``Nat.div_add_mod, [``ImplAux.NatOp.div_zero, ``ImplAux.NatOp.div_mod, ``ImplAux.NatOp.mod_lt]),
   (``Nat.land, [``ImplAux.NatOp.land_zl, ``ImplAux.NatOp.land_sz, ``ImplAux.NatOp.land_ss]),
   (``Nat.lor, [``ImplAux.NatOp.lor_zl, ``ImplAux.NatOp.lor_sz, ``ImplAux.NatOp.lor_ss]),
   (``Nat.xor, [``ImplAux.NatOp.xor_zl, ``ImplAux.NatOp.xor_sz, ``ImplAux.NatOp.xor_ss]),
   (``Nat.shiftLeft, [``ImplAux.NatOp.shl_zero, ``ImplAux.NatOp.shl_succ]),
   (``Nat.shiftRight, [``ImplAux.NatOp.shr_zero, ``ImplAux.NatOp.shr_succ]),
   (``Nat.gcd_succ, [``ImplAux.NatOp.gcd_zero, ``ImplAux.NatOp.gcd_succ])]

/-- What to export along with the targets. -/
def implRoots : List Lean.Name :=
  [``Impl.True, ``Impl.True.intro, ``Impl.True.rec, ``Impl.False, ``Impl.False.rec,
   ``Impl.Iff, ``Impl.Iff.intro, ``Impl.Iff.mp, ``Impl.Iff.mpr, ``Impl.Iff.rec,
   ``Impl.And, ``Impl.And.intro, ``Impl.And.left, ``Impl.And.right, ``Impl.And.rec,
   ``Impl.And.casesOn, ``Impl.Iff.casesOn, ``Impl.HEq, ``Impl.HEq.refl, ``Impl.HEq.rec,
   ``Impl.Or, ``Impl.Or.inl, ``Impl.Or.inr, ``Impl.Or.rec,
   ``Impl.Exists, ``Impl.Exists.intro, ``Impl.Exists.rec,
   ``ImplAux.BoolP, ``Impl.Bool, ``Impl.Bool.false, ``Impl.Bool.true, ``Impl.Bool.rec,
   ``Impl.Nat.le, ``Impl.Nat.le.refl, ``Impl.Nat.le.step, ``Impl.Nat.le.rec,
   ``Impl.Nat.le.below, ``Impl.Nat.le.below.refl, ``Impl.Nat.le.below.step,
   ``Impl.Nat.le.below.rec,
   ``Impl.PUnit.rec, ``Impl.PProd.rec, ``Impl.PSigma.rec,
   ``Impl.Decidable.rec]
