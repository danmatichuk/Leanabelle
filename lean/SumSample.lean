/-
A slice of `Init.Prelude` with types that have several constructors (`ImplGen.implSumType`):
`Option`, `Except`, `EStateM.Result`, `Empty`, with definitions and theorems that compute with
their recursors.

  LEAN_PATH=. lean SumSample.lean      (writes ../export/sum_sample.sexp)
-/
import ModuleSample

#port_sample "../export/sum_sample.sexp" Init.Prelude
  Option.casesOn Option.noConfusion Option.some.injEq Option.some.inj Option.getD
  instInhabitedOption Except.casesOn Except.ok.injEq Empty.elim EStateM.bind EStateM.Result.casesOn
  instDecidableEqEmpty
