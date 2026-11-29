/-
A slice of `Init.Prelude` with `List`, a type that is recursive in one argument
(`ImplGen.implLinearRec`): functions by recursion on lists, and what the equation compiler
derives for them.

  LEAN_PATH=. lean ListSample.lean      (writes ../export/list_sample.sexp)
-/
import ModuleSample

#port_sample "../export/list_sample.sexp" Init.Prelude
  List.casesOn List.noConfusion List.cons.injEq List.length List.append List.concat
  List.lengthTR List.get List.set List.foldl instDecidableEqList List.hasDecEq
