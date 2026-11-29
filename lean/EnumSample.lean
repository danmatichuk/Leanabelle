/-
Types with many constructors, for looking at what takes time in `noConfusion` and `ctorElim`.

  LEAN_PATH=. lean EnumSample.lean      (writes ../export/enum_sample.sexp)
-/
import ImplGen

inductive EnumSample.E5 where
  | a | b | c | d | e

inductive EnumSample.R4 (α : Type) where
  | a (x : α) | b (x y : α) | c | d (n : Nat)

#port_dump "../export/enum_sample.sexp" EnumSample.E5.noConfusion EnumSample.R4.noConfusion
  EnumSample.E5.ctorElim EnumSample.R4.ctorElim
