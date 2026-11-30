theory Lean_UInt
  imports Lean_Array
begin

text \<open>
  The fixed-width unsigned integers (\<open>Init.Data.UInt.Basic\<close>), with what they import beyond
  the modules before: bitwise operations on \<open>Int\<close> and \<open>Nat\<close>, powers of \<open>Int\<close>, and
  \<open>BitVec\<close>.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module.log"]]

lean_module "../export/mod/Init.Data.Int.Bitwise.Basic.sexp"
lean_module "../export/mod/Init.Data.Int.Pow.sexp"
lean_module "../export/mod/Init.Data.Nat.Bitwise.Lemmas.sexp"
lean_module "../export/mod/Init.Data.BitVec.Basic.sexp"
lean_module "../export/mod/Init.Data.UInt.Basic.sexp"

end
