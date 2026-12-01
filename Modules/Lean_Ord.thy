theory Lean_Ord
  imports Lean_Vector
begin

text \<open>
  Orders (\<open>Init.Data.Ord.Basic\<close>), more lemmas on integers (\<open>Init.Data.Int.LemmasAux\<close>), and
  the start of bit vectors (\<open>Init.Data.BitVec.Bootstrap\<close>).
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module.log"]]

lean_module "../export/mod/Init.Data.Ord.Basic.sexp"
lean_module "../export/mod/Init.Data.Int.LemmasAux.sexp"
lean_module "../export/mod/Init.Data.BitVec.Bootstrap.sexp"

end
