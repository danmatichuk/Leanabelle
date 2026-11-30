/-
Trees with lists of children ("rose trees"), for the implementations of nested inductive types
(`ImplGen.implNested`, for example `Lean.Syntax`, whose `node` has an `Array Syntax`).

`Rose L N` has the leaves `leaf (l : L)` and the nodes `node (n : N) (cs : List (Rose L N))`. It
is not an inductive type: a tree is a pair `⟨m, x⟩` of a number and a value `x : T m`, where `T m`
is the type of the trees of height exactly `Nat.succ m`, defined by `Nat.rec` together with `A m`, the
type of the trees of height at most `m`:

* `A 0` is empty, and `A (Nat.succ m)` is the sum of `A m` and `T m`: a tree of height at most `Nat.succ m`
  is either one of height at most `m` or one of height exactly `Nat.succ m`;
* `T 0` is the sum of `L` and `N`: the leaves, and the nodes without children;
* `T (Nat.succ m)` is `N` with a nonempty list of children in `A (Nat.succ m)` of which at least one is of
  height exactly `Nat.succ m` (the right summand), as a subtype.

So every tree has one encoding: its height is determined, a tree of height at most `m` has one
place in `A m`, and the proof in the subtype is irrelevant. There are no other values. `node`
computes the height of its children (the largest of their numbers) and places each of them in
`A`; that is where the encoding is not by computation, and so `rec` at `node` holds by a proof
(`rec_node`), not by `rfl`. `rec` at `leaf` holds by `rfl`.

Only what `Init.Prelude` has is used (no `Eq.mpr`, `rw` or `simp`), since the implementations of
nested types in `Init.Prelude` are checked there.

  lean -o ImplRose.olean ImplRose.lean
-/
import Impl
set_option linter.defProp false
set_option autoImplicit false
set_option linter.unusedVariables false
universe u v
noncomputable section

namespace ImplAux.Rose

/-! Sums of two types, by a tag in `Bool` -/

def Sum2 (A B : Type u) : Type u :=
  ImplAux.DPair (fun b : Bool => @Bool.rec (fun _ => Type u) A B b)

def inl {A B : Type u} (a : A) : Sum2 A B :=
  ImplAux.DPair.mk (β := fun b : Bool => @Bool.rec (fun _ => Type u) A B b) false a
def inr {A B : Type u} (b : B) : Sum2 A B :=
  ImplAux.DPair.mk (β := fun b : Bool => @Bool.rec (fun _ => Type u) A B b) true b

def elim {A B : Type u} {C : Sum2 A B → Sort v} (f : (a : A) → C (inl a)) (g : (b : B) → C (inr b))
    (x : Sum2 A B) : C x :=
  @Bool.rec (fun b => (y : @Bool.rec (fun _ => Type u) A B b) → C ⟨b, y⟩) f g x.1 x.2

/-- Some element of the list is in the right summand. -/
def AnyTop {A B : Type u} (cs : List (Sum2 A B)) : Prop :=
  @List.rec _ (fun _ => Prop) False (fun x _ ih => Or (x.1 = true) ih) cs

/-! The types -/

/-- `(A m, T m)`. -/
def St (L N : Type u) (n : Nat) : Type u × Type u :=
  @Nat.rec (fun _ => Type u × Type u) (PEmpty.{u+1}, Sum2 L N)
    (fun _ s => (Sum2 s.1 s.2, Prod N (Subtype (fun cs : List (Sum2 s.1 s.2) => AnyTop cs)))) n

@[reducible] def A (L N : Type u) (m : Nat) : Type u := (St L N m).1
@[reducible] def T (L N : Type u) (m : Nat) : Type u := (St L N m).2

end ImplAux.Rose

def ImplAux.Rose (L N : Type u) : Type u := ImplAux.DPair (fun m : Nat => ImplAux.Rose.T L N m)

namespace ImplAux.Rose
variable {L N : Type u}

def lmap {α β : Type u} (f : α → β) (l : List α) : List β :=
  @List.rec _ (fun _ => List β) [] (fun a _ r => f a :: r) l

/-- The tree that an element of `A m` stands for. -/
def dec (m : Nat) : A L N m → Rose L N :=
  @Nat.rec (fun m => A L N m → Rose L N) (fun x => PEmpty.rec (fun _ => Rose L N) x)
    (fun m ih x => @elim (A L N m) (T L N m) (fun _ => Rose L N) (fun a => ih a) (fun t => ⟨m, t⟩) x) m

/-! Largest numbers -/

def mx (a b : Nat) : Nat := @Bool.rec (fun _ => Nat) a b (Nat.ble a b)

theorem bcases (b : Bool) : Or (b = false) (b = true) :=
  @Bool.rec (fun b => Or (b = false) (b = true)) (Or.inl rfl) (Or.inr rfl) b

theorem mx_of_true {a b : Nat} (h : Nat.ble a b = true) : mx a b = b :=
  congrArg (fun x => @Bool.rec (fun _ => Nat) a b x) h
theorem mx_of_false {a b : Nat} (h : Nat.ble a b = false) : mx a b = a :=
  congrArg (fun x => @Bool.rec (fun _ => Nat) a b x) h

theorem not_true_of_false {b : Bool} (h : b = false) (h' : b = true) : False :=
  Bool.noConfusion (Eq.trans (Eq.symm h) h')

theorem le_mx_l (a b : Nat) : a ≤ mx a b :=
  Or.elim (bcases (Nat.ble a b))
    (fun h => Eq.subst (motive := fun x => a ≤ x) (Eq.symm (mx_of_false h)) (Nat.le_refl a))
    (fun h => Eq.subst (motive := fun x => a ≤ x) (Eq.symm (mx_of_true h)) (Nat.le_of_ble_eq_true h))

theorem le_mx_r (a b : Nat) : b ≤ mx a b :=
  Or.elim (bcases (Nat.ble a b))
    (fun h => Eq.subst (motive := fun x => b ≤ x) (Eq.symm (mx_of_false h))
      (Nat.le_of_lt (Nat.gt_of_not_le' (fun hab => not_true_of_false h (Nat.ble_eq_true_of_le hab)))))
    (fun h => Eq.subst (motive := fun x => b ≤ x) (Eq.symm (mx_of_true h)) (Nat.le_refl b))
where
  Nat.le_of_lt {n m : Nat} (h : n < m) : n ≤ m := Nat.le_trans (Nat.le_succ n) h
  Nat.gt_of_not_le' {n m : Nat} (h : ¬ n ≤ m) : m < n :=
    Or.elim (Nat.lt_or_ge m n) (fun h' => h') (fun h' => absurd h' h)

theorem mx_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : mx a b ≤ c :=
  Or.elim (bcases (Nat.ble a b))
    (fun h => Eq.subst (motive := fun x => x ≤ c) (Eq.symm (mx_of_false h)) ha)
    (fun h => Eq.subst (motive := fun x => x ≤ c) (Eq.symm (mx_of_true h)) hb)

theorem mx_cases (a b : Nat) : Or (mx a b = a) (mx a b = b) :=
  Or.elim (bcases (Nat.ble a b)) (fun h => Or.inl (mx_of_false h)) (fun h => Or.inr (mx_of_true h))

theorem le0 {n : Nat} (h : n ≤ 0) : n = 0 := Nat.le_antisymm h (Nat.zero_le n)

theorem mx_zero (a : Nat) : mx a 0 = a :=
  Or.elim (bcases (Nat.ble a 0)) (fun h => mx_of_false h)
    (fun h => Eq.trans (mx_of_true h) (Eq.symm (le0 (Nat.le_of_ble_eq_true h))))

/-! Placing trees into `A` -/

def maxIdx (cs : List (Rose L N)) : Nat :=
  @List.rec _ (fun _ => Nat) 0 (fun c _ m => mx c.1 m) cs

def AllLe (M : Nat) (cs : List (Rose L N)) : Prop :=
  @List.rec _ (fun _ => Prop) True (fun c _ ih => And (c.1 ≤ M) ih) cs

def SomeEq (M : Nat) (cs : List (Rose L N)) : Prop :=
  @List.rec _ (fun _ => Prop) False (fun c _ ih => Or (c.1 = M) ih) cs

theorem lt_of_le_of_beq_false {n M : Nat} (h : n ≤ Nat.succ M) (hf : Nat.beq n (Nat.succ M) = false) : n ≤ M :=
  Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h (Nat.ne_of_beq_eq_false hf))

/-- The step of `emb`, by whether the tree is of the height `Nat.succ (Nat.succ M)`. -/
def embS (M : Nat) (ih : (c : Rose L N) → c.1 ≤ M → A L N (Nat.succ M)) (c : Rose L N) (h : c.1 ≤ Nat.succ M)
    (b : Bool) (hb : Nat.beq c.1 (Nat.succ M) = b) : A L N (Nat.succ (Nat.succ M)) :=
  @Bool.rec (fun b => Nat.beq c.1 (Nat.succ M) = b → A L N (Nat.succ (Nat.succ M)))
    (fun hf => @inl (A L N (Nat.succ M)) (T L N (Nat.succ M)) (ih c (lt_of_le_of_beq_false h hf)))
    (fun ht => @inr (A L N (Nat.succ M)) (T L N (Nat.succ M))
      (cast (congrArg (T L N) (Nat.eq_of_beq_eq_true ht)) c.2))
    b hb

/-- A tree of height at most `Nat.succ M` as an element of `A (Nat.succ M)`. -/
def emb (M : Nat) : (c : Rose L N) → c.1 ≤ M → A L N (Nat.succ M) :=
  @Nat.rec (fun M => (c : Rose L N) → c.1 ≤ M → A L N (Nat.succ M))
    (fun c h => @inr (A L N 0) (T L N 0) (cast (congrArg (T L N) (le0 h)) c.2))
    (fun M ih c h => embS M ih c h (Nat.beq c.1 (Nat.succ M)) rfl) M

def pmap (M : Nat) (cs : List (Rose L N)) : AllLe M cs → List (A L N (Nat.succ M)) :=
  @List.rec _ (fun cs => AllLe M cs → List (A L N (Nat.succ M))) (fun _ => [])
    (fun c _ r h => emb M c (And.left h) :: r (And.right h)) cs

/-! Facts about `emb` and `dec` -/

theorem sig_cast (h k : Nat) (e : h = k) (x : T L N h) :
    (⟨k, cast (congrArg (T L N) e) x⟩ : Rose L N) = ⟨h, x⟩ := by
  subst e; rfl

theorem dec_emb (M : Nat) : ∀ (c : Rose L N) (h : c.1 ≤ M), dec (Nat.succ M) (emb M c h) = c := by
  induction M using Nat.rec with
  | zero => intro c h; exact sig_cast c.1 0 (le0 h) c.2
  | succ M ih =>
    intro c h
    show dec (Nat.succ (Nat.succ M)) (embS M (emb M) c h (Nat.beq c.1 (Nat.succ M)) rfl) = c
    have key : ∀ (b : Bool) (hb : Nat.beq c.1 (Nat.succ M) = b),
        dec (Nat.succ (Nat.succ M)) (embS M (emb M) c h b hb) = c := by
      intro b
      cases b with
      | false => intro hb; exact ih c _
      | true => intro hb; exact sig_cast c.1 (Nat.succ M) (Nat.eq_of_beq_eq_true hb) c.2
    exact key _ rfl

theorem idx_dec (m : Nat) : ∀ (a : A L N (Nat.succ m)), (dec (Nat.succ m) a).1 ≤ m := by
  induction m using Nat.rec with
  | zero =>
    exact @elim (A L N 0) (T L N 0) (fun a => (dec 1 a).1 ≤ 0)
      (fun a => PEmpty.rec (fun _ => _) a) (fun _ => Nat.le_refl 0)
  | succ m ih =>
    exact @elim (A L N (Nat.succ m)) (T L N (Nat.succ m)) (fun a => (dec (Nat.succ (Nat.succ m)) a).1 ≤ Nat.succ m)
      (fun a => Nat.le_succ_of_le (ih a)) (fun _ => Nat.le_refl (Nat.succ m))

theorem emb_dec (M : Nat) : ∀ (a : A L N (Nat.succ M)) (h : (dec (Nat.succ M) a).1 ≤ M),
    emb M (dec (Nat.succ M) a) h = a := by
  induction M using Nat.rec with
  | zero =>
    exact @elim (A L N 0) (T L N 0) (fun a => ∀ h, emb 0 (dec 1 a) h = a)
      (fun a => PEmpty.rec (fun _ => _) a) (fun _ _ => rfl)
  | succ M ih =>
    refine @elim (A L N (Nat.succ M)) (T L N (Nat.succ M)) (fun a => ∀ h, emb (Nat.succ M) (dec (Nat.succ (Nat.succ M)) a) h = a) ?_ ?_
    · intro a h
      show embS M (emb M) (dec (Nat.succ M) a) h (Nat.beq (dec (Nat.succ M) a).1 (Nat.succ M)) rfl = inl a
      have key : ∀ (b : Bool) (hb : Nat.beq (dec (Nat.succ M) a).1 (Nat.succ M) = b),
          embS M (emb M) (dec (Nat.succ M) a) h b hb = inl a := by
        intro b
        cases b with
        | false => intro hb; exact congrArg inl (ih a _)
        | true =>
          intro hb
          exact absurd (Eq.subst (motive := fun x => x ≤ M) (Nat.eq_of_beq_eq_true hb) (idx_dec M a))
            (Nat.not_succ_le_self M)
      exact key _ rfl
    · intro t h
      show embS M (emb M) ⟨Nat.succ M, t⟩ h (Nat.beq (Nat.succ M) (Nat.succ M)) rfl = inr t
      have key : ∀ (b : Bool) (hb : Nat.beq (Nat.succ M) (Nat.succ M) = b),
          embS M (emb M) ⟨Nat.succ M, t⟩ h b hb = inr t := by
        intro b
        cases b with
        | false => intro hb; exact absurd rfl (Nat.ne_of_beq_eq_false hb)
        | true => intro _; rfl
      exact key _ rfl

theorem emb_top (M : Nat) (c : Rose L N) (h : c.1 ≤ M) (e : c.1 = M) : (emb M c h).1 = true := by
  cases M using Nat.casesOn with
  | zero => rfl
  | succ M =>
    show (embS M (emb M) c h (Nat.beq c.1 (Nat.succ M)) rfl).1 = true
    have key : ∀ (b : Bool) (hb : Nat.beq c.1 (Nat.succ M) = b), (embS M (emb M) c h b hb).1 = true := by
      intro b
      cases b with
      | false => intro hb; exact absurd e (Nat.ne_of_beq_eq_false hb)
      | true => intro _; rfl
    exact key _ rfl

theorem cons_eq {α : Type u} {a b : α} {l l' : List α} (h : a = b) (h' : l = l') : a :: l = b :: l' :=
  Eq.trans (congrArg (fun x => x :: l) h) (congrArg (fun x => b :: x) h')

theorem dec_pmap (M : Nat) (cs : List (Rose L N)) :
    ∀ h, lmap (dec (Nat.succ M)) (pmap M cs h) = cs := by
  induction cs with
  | nil => intro _; rfl
  | cons c cs ih => intro h; exact cons_eq (dec_emb M c (And.left h)) (ih (And.right h))

theorem pmap_dec (M : Nat) (ys : List (A L N (Nat.succ M))) :
    ∀ h, pmap M (lmap (dec (Nat.succ M)) ys) h = ys := by
  induction ys with
  | nil => intro _; rfl
  | cons y ys ih => intro h; exact cons_eq (emb_dec M y (And.left h)) (ih (And.right h))

theorem allLe_mono {M M' : Nat} (hM : M ≤ M') (cs : List (Rose L N)) : AllLe M cs → AllLe M' cs := by
  induction cs with
  | nil => intro h; exact h
  | cons c cs ih => intro h; exact And.intro (Nat.le_trans (And.left h) hM) (ih (And.right h))

theorem allLe_max (cs : List (Rose L N)) : AllLe (maxIdx cs) cs := by
  induction cs with
  | nil => exact True.intro
  | cons c cs ih => exact And.intro (le_mx_l c.1 (maxIdx cs)) (allLe_mono (le_mx_r c.1 (maxIdx cs)) cs ih)

theorem max_le {M : Nat} (cs : List (Rose L N)) : AllLe M cs → maxIdx cs ≤ M := by
  induction cs with
  | nil => intro _; exact Nat.zero_le M
  | cons c cs ih => intro h; exact mx_le (And.left h) (ih (And.right h))

theorem someEq_le {M : Nat} (cs : List (Rose L N)) : SomeEq M cs → M ≤ maxIdx cs := by
  induction cs with
  | nil => intro h; exact False.elim h
  | cons c cs ih =>
    intro h
    exact Or.elim h
      (fun e => Eq.subst (motive := fun x => x ≤ mx c.1 (maxIdx cs)) e (le_mx_l c.1 (maxIdx cs)))
      (fun h' => Nat.le_trans (ih h') (le_mx_r c.1 (maxIdx cs)))

theorem someEq_max (cs : List (Rose L N)) : ∀ c : Rose L N, SomeEq (maxIdx (c :: cs)) (c :: cs) := by
  induction cs with
  | nil => intro c; exact Or.inl (Eq.symm (mx_zero c.1))
  | cons d ds ih =>
    intro c
    exact Or.elim (mx_cases c.1 (maxIdx (d :: ds)))
      (fun e => Or.inl (Eq.symm e))
      (fun e => Or.inr (Eq.subst (motive := fun x => SomeEq x (d :: ds)) (Eq.symm e) (ih d)))

theorem anyTop_pmap (M : Nat) (cs : List (Rose L N)) : ∀ h, SomeEq M cs → AnyTop (pmap M cs h) := by
  induction cs with
  | nil => intro _ s; exact s
  | cons c cs ih =>
    intro h s
    exact Or.elim s (fun e => Or.inl (emb_top M c (And.left h) e)) (fun s' => Or.inr (ih (And.right h) s'))

theorem allLe_dec (m : Nat) (ys : List (A L N (Nat.succ m))) : AllLe m (lmap (dec (Nat.succ m)) ys) := by
  induction ys with
  | nil => exact True.intro
  | cons y ys ih => exact And.intro (idx_dec m y) ih

theorem idx_top (m : Nat) (y : A L N (Nat.succ m)) : y.1 = true → (dec (Nat.succ m) y).1 = m :=
  @elim (A L N m) (T L N m) (fun y => y.1 = true → (dec (Nat.succ m) y).1 = m)
    (fun _ h => Bool.noConfusion h) (fun _ _ => rfl) y

theorem someEq_dec (m : Nat) (ys : List (A L N (Nat.succ m))) : AnyTop ys → SomeEq m (lmap (dec (Nat.succ m)) ys) := by
  induction ys with
  | nil => intro h; exact h
  | cons y ys ih => intro h; exact Or.elim h (fun e => Or.inl (idx_top m y e)) (fun h' => Or.inr (ih h'))

/-! The constructors -/

def leaf (l : L) : Rose L N := ⟨0, @inl L N l⟩

def node (n : N) (cs : List (Rose L N)) : Rose L N :=
  @List.rec _ (fun _ => Rose L N) ⟨0, @inr L N n⟩
    (fun c cs' _ =>
      ⟨Nat.succ (maxIdx (c :: cs')),
        (n, ⟨pmap (maxIdx (c :: cs')) (c :: cs') (allLe_max (c :: cs')),
          anyTop_pmap _ _ _ (someEq_max cs' c)⟩)⟩) cs

theorem mk_eq (m : Nat) (n : N) (D : List (Rose L N)) (K : Nat) (q : AllLe K D)
    (r : AnyTop (pmap K D q)) (ys : List (A L N (Nat.succ m))) (p : AnyTop ys) (hK : K = m)
    (hy : ∀ q', pmap m D q' = ys) :
    (⟨Nat.succ K, (n, ⟨pmap K D q, r⟩)⟩ : Rose L N) = ⟨Nat.succ m, (n, ⟨ys, p⟩)⟩ := by
  subst hK
  have e := hy q
  subst e
  rfl

/-- Decoding and encoding again gives what there was. -/
theorem encdec (m : Nat) (x : T L N (Nat.succ m)) : node x.1 (lmap (dec (Nat.succ m)) x.2.1) = ⟨Nat.succ m, x⟩ := by
  have key : ∀ (ys : List (A L N (Nat.succ m))) (p : AnyTop ys),
      node x.1 (lmap (dec (Nat.succ m)) ys) = ⟨Nat.succ m, (x.1, ⟨ys, p⟩)⟩ := by
    intro ys
    cases ys with
    | nil => intro p; exact False.elim p
    | cons y ys =>
      intro p
      exact mk_eq m x.1 (lmap (dec (Nat.succ m)) (y :: ys)) _ _ _ (y :: ys) p
        (Nat.le_antisymm (max_le _ (allLe_dec m (y :: ys))) (someEq_le _ (someEq_dec m (y :: ys) p)))
        (pmap_dec m (y :: ys))
  exact key x.2.1 x.2.2

/-! The recursor -/

def Below (M : Rose L N → Sort v) (cs : List (Rose L N)) : Sort (max 1 v) :=
  @List.rec _ (fun _ => Sort (max 1 v)) PUnit (fun c _ ih => PProd (M c) ih) cs

def belowOf {M : Rose L N → Sort v} {k : Nat} (f : (a : A L N k) → M (dec k a)) (ys : List (A L N k)) :
    Below M (lmap (dec k) ys) :=
  @List.rec _ (fun ys => Below M (lmap (dec k) ys)) PUnit.unit (fun y _ r => ⟨f y, r⟩) ys

def Stage (M : Rose L N → Sort v) (k : Nat) : Sort (max 1 (imax (u+1) v)) :=
  PProd ((a : A L N k) → M (dec k a)) ((x : T L N k) → M ⟨k, x⟩)

def recA (M : Rose L N → Sort v) (k : Nat) (ih : Stage M k) (a : A L N (Nat.succ k)) : M (dec (Nat.succ k) a) :=
  @elim (A L N k) (T L N k) (fun a => M (dec (Nat.succ k) a)) (fun a => ih.1 a) (fun t => ih.2 t) a

def stage (M : Rose L N → Sort v) (lf : (l : L) → M (leaf l))
    (nd : (n : N) → (cs : List (Rose L N)) → Below M cs → M (node n cs)) (k : Nat) : Stage M k :=
  @Nat.rec (fun k => Stage M k)
    ⟨fun a => PEmpty.rec (fun _ => _) a,
     fun x => @elim L N (fun x => M ⟨0, x⟩) (fun l => lf l) (fun n => nd n [] PUnit.unit) x⟩
    (fun k ih =>
      ⟨recA M k ih,
       fun x => cast (congrArg M (encdec k x))
         (nd x.1 (lmap (dec (Nat.succ k)) x.2.1) (belowOf (recA M k ih) x.2.1))⟩) k

def rec (M : Rose L N → Sort v) (lf : (l : L) → M (leaf l))
    (nd : (n : N) → (cs : List (Rose L N)) → Below M cs → M (node n cs)) (t : Rose L N) : M t :=
  (stage M lf nd t.1).2 t.2

/-- The recursor at the children. -/
def allRec (M : Rose L N → Sort v) (lf : (l : L) → M (leaf l))
    (nd : (n : N) → (cs : List (Rose L N)) → Below M cs → M (node n cs)) (cs : List (Rose L N)) :
    Below M cs :=
  @List.rec _ (fun cs => Below M cs) PUnit.unit (fun c _ r => ⟨rec M lf nd c, r⟩) cs

section
variable (M : Rose L N → Sort v) (lf : (l : L) → M (leaf l))
    (nd : (n : N) → (cs : List (Rose L N)) → Below M cs → M (node n cs))

theorem rec_leaf (l : L) : rec M lf nd (leaf l) = lf l := rfl

theorem stage_dec (k : Nat) : ∀ a : A L N k, (stage M lf nd k).1 a = rec M lf nd (dec k a) := by
  induction k using Nat.rec with
  | zero => intro a; exact PEmpty.rec (fun _ => _) a
  | succ k ih =>
    exact @elim (A L N k) (T L N k) (fun a => (stage M lf nd (Nat.succ k)).1 a = rec M lf nd (dec (Nat.succ k) a))
      (fun a => ih a) (fun _ => rfl)

theorem below_stage (k : Nat) (ys : List (A L N k)) :
    belowOf (stage M lf nd k).1 ys = allRec M lf nd (lmap (dec k) ys) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    exact Eq.trans (congrArg (fun z => (⟨z, belowOf (stage M lf nd k).1 ys⟩ : PProd _ _)) (stage_dec M lf nd k y))
      (congrArg (fun z => (⟨rec M lf nd (dec k y), z⟩ : PProd _ _)) ih)

theorem cast_nd (n : N) (D : List (Rose L N)) : ∀ (D' : List (Rose L N)) (_ : D' = D)
    (E : M (node n D') = M (node n D)), cast E (nd n D' (allRec M lf nd D')) = nd n D (allRec M lf nd D) := by
  intro D' hD E
  subst hD
  rfl

theorem rec_node (n : N) (cs : List (Rose L N)) : rec M lf nd (node n cs) = nd n cs (allRec M lf nd cs) := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    let D := c :: cs
    let K := maxIdx D
    let ys := pmap K D (allLe_max D)
    show cast (congrArg M (encdec K (n, ⟨ys, _⟩)))
        (nd n (lmap (dec (Nat.succ K)) ys) (belowOf (stage M lf nd (Nat.succ K)).1 ys)) = nd n D (allRec M lf nd D)
    exact Eq.trans
      (congrArg (fun z => cast (congrArg M (encdec K (n, ⟨ys, _⟩))) (nd n (lmap (dec (Nat.succ K)) ys) z))
        (below_stage M lf nd (Nat.succ K) ys))
      (cast_nd M lf nd n D _ (dec_pmap K D _) _)

end

/-! Trees whose nodes have a fixed number of children

For the implementations of types with constructors that have several recursive fields
(`ImplGen.implMultiRec`, for example `Lean.ParserDescr`): every constructor is a node, whose label
`n : N` holds the number of the constructor and its other fields, and whose children are the
recursive fields. `ar n` is the number of recursive fields. The implementation is the subtype of
the trees in which every node has that many children (`Wf`), and no leaves. The recursor is
`rec` at the predicate that the motive holds of every such tree (`recW`); at a node, the list of
children is taken apart by its length (`caseNil`, `caseCons`). -/

def len {α : Type u} (l : List α) : Nat :=
  @List.rec _ (fun _ => Nat) Nat.zero (fun _ _ r => Nat.succ r) l

def IsZ (n : Nat) : Prop := @Nat.rec (fun _ => Prop) True (fun _ _ => False) n

theorem succ_ne_zero' {k : Nat} (h : Nat.succ k = Nat.zero) : False :=
  Eq.subst (motive := IsZ) (Eq.symm h) True.intro

def pr (n : Nat) : Nat := @Nat.rec (fun _ => Nat) Nat.zero (fun m _ => m) n

theorem succ_inj' {a b : Nat} (h : Nat.succ a = Nat.succ b) : a = b := congrArg pr h

def caseNil {α : Type u} (P : List α → Sort v) (x : P []) (cs : List α) (h : len cs = Nat.zero) : P cs :=
  @List.rec α (fun cs => len cs = Nat.zero → P cs) (fun _ => x)
    (fun _ t _ h => False.elim (succ_ne_zero' (k := len t) h)) cs h

def caseCons {α : Type u} (P : List α → Sort v) (k : Nat)
    (f : (a : α) → (t : List α) → len t = k → P (a :: t)) (cs : List α) (h : len cs = Nat.succ k) : P cs :=
  @List.rec α (fun cs => len cs = Nat.succ k → P cs) (fun h => False.elim (succ_ne_zero' (Eq.symm h)))
    (fun a t _ h => f a t (succ_inj' (a := len t) h)) cs h

def AllB (cs : List (Rose L N)) : Below (fun _ => Prop) cs → Prop :=
  @List.rec _ (fun cs => Below (fun _ => Prop) cs → Prop) (fun _ => True) (fun _ _ r b => And b.1 (r b.2)) cs

def lfW (l : L) : Prop := False

def ndW (ar : N → Nat) (n : N) (cs : List (Rose L N)) (b : Below (fun _ => Prop) cs) : Prop :=
  And (len cs = ar n) (AllB cs b)

/-- Every node has as many children as its label says, and there are no leaves. -/
def Wf (ar : N → Nat) (t : Rose L N) : Prop := rec (fun _ => Prop) lfW (ndW ar) t

theorem wf_node (ar : N → Nat) (n : N) (cs : List (Rose L N)) :
    Wf ar (node n cs) = And (len cs = ar n) (AllB cs (allRec (fun _ => Prop) lfW (ndW ar) cs)) :=
  rec_node (fun _ => Prop) lfW (ndW ar) n cs

theorem wf_len (ar : N → Nat) (n : N) (cs : List (Rose L N)) (h : Wf ar (node n cs)) : len cs = ar n :=
  (cast (wf_node ar n cs) h).1

theorem wf_kids (ar : N → Nat) (n : N) (cs : List (Rose L N)) (h : Wf ar (node n cs)) :
    AllB cs (allRec (fun _ => Prop) lfW (ndW ar) cs) :=
  (cast (wf_node ar n cs) h).2

def Sub (ar : N → Nat) : Type u := Subtype (Wf (L := L) ar)

theorem allB_val (ar : N → Nat) (cs : List (Sub (L := L) ar)) :
    AllB (lmap Subtype.val cs) (allRec (fun _ => Prop) lfW (ndW ar) (lmap Subtype.val cs)) :=
  @List.rec _ (fun cs => AllB (lmap Subtype.val cs) (allRec (fun _ => Prop) lfW (ndW ar) (lmap Subtype.val cs)))
    True.intro (fun c _ ih => And.intro c.2 ih) cs

def mkNode (ar : N → Nat) (n : N) (cs : List (Sub (L := L) ar)) (h : len (lmap Subtype.val cs) = ar n) :
    Sub (L := L) ar :=
  ⟨node n (lmap Subtype.val cs), cast (Eq.symm (wf_node ar n _)) (And.intro h (allB_val ar cs))⟩

/-- What the recursor gives at a tree: the motive at every proof that it is one of the subtype. -/
def MW (ar : N → Nat) (M : Sub (L := L) ar → Sort v) (r : Rose L N) : Sort v := (h : Wf ar r) → M ⟨r, h⟩

def lfR (ar : N → Nat) (M : Sub (L := L) ar → Sort v) (l : L) : MW ar M (leaf l) :=
  fun h => False.elim h

def recW (ar : N → Nat) (M : Sub (L := L) ar → Sort v)
    (nd : (n : N) → (cs : List (Rose L N)) → Below (MW ar M) cs → MW ar M (node n cs)) (t : Sub ar) : M t :=
  rec (MW ar M) (lfR ar M) nd t.1 t.2

theorem recW_node (ar : N → Nat) (M : Sub (L := L) ar → Sort v)
    (nd : (n : N) → (cs : List (Rose L N)) → Below (MW ar M) cs → MW ar M (node n cs))
    (n : N) (cs : List (Rose L N)) (h : Wf ar (node n cs)) :
    recW ar M nd ⟨node n cs, h⟩ = nd n cs (allRec (MW ar M) (lfR ar M) nd cs) h :=
  congrArg (fun f => f h) (rec_node (MW ar M) (lfR ar M) nd n cs)

/-! Families of types: indexed and mutual

For the implementations of inductive families and mutual groups of types (`ImplGen.implFamily`):
as above, every constructor is a node whose label holds the number of the constructor and its
other fields, with the recursive fields as its children; there are no leaves. Every node has a
signature `out n : S`: which type of the group it builds and at which indices. The type at
signature `s` is the subtype of the trees in which every node has `ar n` children, the `k`-th
of signature `inp n k`, and whose root has signature `s` (`Fam`). The recursor takes a motive
on signatures (`recI`); at a node, the motive at the node's own signature is carried to the
signature in the subtype along the proof (`atNode`). -/

section Fam
variable {N S : Type u}

def sigOf (out : N → S) (r : Rose PEmpty.{u+1} N) : S :=
  rec (fun _ => S) (fun l => PEmpty.rec (fun _ => S) l) (fun n _ _ => out n) r

theorem sig_node (out : N → S) (n : N) (cs : List (Rose PEmpty.{u+1} N)) :
    sigOf out (node n cs) = out n :=
  rec_node (fun _ => S) (fun l => PEmpty.rec (fun _ => S) l) (fun n _ _ => out n) n cs

/-- The children, counted from `k`: the `i`-th has the signature `f (k + i)`. At `c :: cs` this
    is `And (sigOf out c = f k) (KidsFrom out f cs (Nat.succ k))` by computation. -/
def KidsFrom (out : N → S) (f : Nat → S) (cs : List (Rose PEmpty.{u+1} N)) (k : Nat) : Prop :=
  @List.rec _ (fun _ => Nat → Prop) (fun _ => True)
    (fun c _ r k => And (sigOf out c = f k) (r (Nat.succ k))) cs k

/-- The `k`-th of the children has the signature `f k`. -/
def KidsOk (out : N → S) (f : Nat → S) (cs : List (Rose PEmpty.{u+1} N)) : Prop :=
  KidsFrom out f cs Nat.zero

def ndI (ar : N → Nat) (out : N → S) (inp : N → Nat → S) (n : N) (cs : List (Rose PEmpty.{u+1} N))
    (b : Below (fun _ => Prop) cs) : Prop :=
  And (len cs = ar n) (And (AllB cs b) (KidsOk out (inp n) cs))

def WfI (ar : N → Nat) (out : N → S) (inp : N → Nat → S) (t : Rose PEmpty.{u+1} N) : Prop :=
  rec (fun _ => Prop) lfW (ndI ar out inp) t

theorem wfI_node (ar : N → Nat) (out : N → S) (inp : N → Nat → S) (n : N)
    (cs : List (Rose PEmpty.{u+1} N)) :
    WfI ar out inp (node n cs) =
      ndI ar out inp n cs (allRec (fun _ => Prop) lfW (ndI ar out inp) cs) :=
  rec_node (fun _ => Prop) lfW (ndI ar out inp) n cs

def Fam (ar : N → Nat) (out : N → S) (inp : N → Nat → S) (s : S) : Type u :=
  Subtype (fun r : Rose PEmpty.{u+1} N => And (WfI ar out inp r) (sigOf out r = s))

/-- A node, from the facts about its children; `e` is `rfl` where the signature is that of the
    type. -/
def mkNodeI (ar : N → Nat) (out : N → S) (inp : N → Nat → S) (n : N) (cs : List (Rose PEmpty.{u+1} N))
    (h : ndI ar out inp n cs (allRec (fun _ => Prop) lfW (ndI ar out inp) cs)) (s : S) (e : out n = s) :
    Fam ar out inp s :=
  ⟨node n cs, And.intro (cast (Eq.symm (wfI_node ar out inp n cs)) h) (Eq.trans (sig_node out n cs) e)⟩

theorem wfI_parts (ar : N → Nat) (out : N → S) (inp : N → Nat → S) (n : N)
    (cs : List (Rose PEmpty.{u+1} N)) (h : WfI ar out inp (node n cs)) :
    ndI ar out inp n cs (allRec (fun _ => Prop) lfW (ndI ar out inp) cs) :=
  cast (wfI_node ar out inp n cs) h

/-- What the recursor gives at a tree: the motive at every signature and every proof that the
    tree is of the type there. -/
def MWI (ar : N → Nat) (out : N → S) (inp : N → Nat → S) (M : (s : S) → Fam ar out inp s → Sort v)
    (r : Rose PEmpty.{u+1} N) : Sort (imax (u+1) v) :=
  (s : S) → (h : And (WfI ar out inp r) (sigOf out r = s)) → M s ⟨r, h⟩

def lfRI (ar : N → Nat) (out : N → S) (inp : N → Nat → S) (M : (s : S) → Fam ar out inp s → Sort v)
    (l : PEmpty.{u+1}) : MWI ar out inp M (leaf l) :=
  PEmpty.rec (fun l => MWI ar out inp M (leaf l)) l

def recI (ar : N → Nat) (out : N → S) (inp : N → Nat → S) (M : (s : S) → Fam ar out inp s → Sort v)
    (nd : (n : N) → (cs : List (Rose PEmpty.{u+1} N)) → Below (MWI ar out inp M) cs →
      MWI ar out inp M (node n cs))
    (s : S) (t : Fam ar out inp s) : M s t :=
  rec (MWI ar out inp M) (lfRI ar out inp M) nd t.1 s t.2

theorem recI_node (ar : N → Nat) (out : N → S) (inp : N → Nat → S)
    (M : (s : S) → Fam ar out inp s → Sort v)
    (nd : (n : N) → (cs : List (Rose PEmpty.{u+1} N)) → Below (MWI ar out inp M) cs →
      MWI ar out inp M (node n cs))
    (n : N) (cs : List (Rose PEmpty.{u+1} N)) (s : S)
    (h : And (WfI ar out inp (node n cs)) (sigOf out (node n cs) = s)) :
    recI ar out inp M nd s ⟨node n cs, h⟩ = nd n cs (allRec (MWI ar out inp M) (lfRI ar out inp M) nd cs) s h :=
  congrArg (fun f => f s h) (rec_node (MWI ar out inp M) (lfRI ar out inp M) nd n cs)

/-- At a node: from the motive at its own signature to every signature it is proved to have. -/
def atNode (ar : N → Nat) (out : N → S) (inp : N → Nat → S) (M : (s : S) → Fam ar out inp s → Sort v)
    (n : N) (cs : List (Rose PEmpty.{u+1} N))
    (f : (h : And (WfI ar out inp (node n cs)) (sigOf out (node n cs) = out n)) → M (out n) ⟨node n cs, h⟩) :
    MWI ar out inp M (node n cs) :=
  fun s h =>
    @Eq.rec S (out n)
      (fun s' _ => (h : And (WfI ar out inp (node n cs)) (sigOf out (node n cs) = s')) → M s' ⟨node n cs, h⟩)
      f s (Eq.trans (Eq.symm (sig_node out n cs)) (And.right h)) h

/-- `atNode` at the node's own signature is what it is given. -/
theorem atNode_self (ar : N → Nat) (out : N → S) (inp : N → Nat → S)
    (M : (s : S) → Fam ar out inp s → Sort v) (n : N) (cs : List (Rose PEmpty.{u+1} N))
    (f : (h : And (WfI ar out inp (node n cs)) (sigOf out (node n cs) = out n)) → M (out n) ⟨node n cs, h⟩)
    (h : And (WfI ar out inp (node n cs)) (sigOf out (node n cs) = out n)) :
    atNode ar out inp M n cs f (out n) h = f h := rfl

end Fam

end ImplAux.Rose

end
