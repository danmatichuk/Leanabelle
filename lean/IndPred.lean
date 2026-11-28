/-
An inductive predicate of our own, used inside a proof: the statement that is carried over does
not mention it. Its implementation is generated (`ImplGen.lean`).

  LEAN_PATH=. lean IndPred.lean      (writes ../export/indpred.sexp)
-/
import ImplGen

inductive Ev : Nat → Prop
  | zero : Ev Nat.zero
  | step {n : Nat} : Ev n → Ev (Nat.succ (Nat.succ n))

def dbl : Nat → Nat
  | .zero => .zero
  | .succ n => .succ (.succ (dbl n))

theorem ev_dbl (n : Nat) : Ev (dbl n) := by
  induction n with
  | zero => exact Ev.zero
  | succ n ih => exact Ev.step ih

theorem not_ev_succ_dbl {m : Nat} (h : Ev m) : ∀ k, m = Nat.succ (dbl k) → False := by
  induction h with
  | zero => intro k e; exact Nat.noConfusion e
  | step _ ih =>
    intro k e
    cases k with
    | zero => exact Nat.noConfusion (Nat.succ.inj e)
    | succ j => exact ih j (Nat.succ.inj (Nat.succ.inj e))

theorem dbl_zero : dbl Nat.zero = Nat.zero := rfl
theorem dbl_succ (n : Nat) : dbl (Nat.succ n) = Nat.succ (Nat.succ (dbl n)) := rfl

theorem dbl_ne_succ_dbl (n k : Nat) : dbl n = Nat.succ (dbl k) → False :=
  not_ev_succ_dbl (ev_dbl n) k

#port_dump "../export/indpred.sexp" dbl_zero dbl_succ dbl_ne_succ_dbl
