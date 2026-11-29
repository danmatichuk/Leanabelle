theory Lean_Div
  imports Lean_Nat
begin

text \<open>
  Divisibility of natural numbers. \<open>Init.Data.Nat.Dvd\<close> states the theorems; the instance
  \<open>Nat.instDvd\<close> that their statements use is in \<open>Init.Data.Nat.Div.Basic\<close>. \<open>Init.WF\<close> is not
  loaded, so what depends on it in these two modules is left out.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module.log"]]

local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Nat_Div_Basic\<close> "../export/mod/Init.Data.Nat.Div.Basic.sexp" "../plans/Init.Data.Nat.Div.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Nat_Dvd\<close> "../export/mod/Init.Data.Nat.Dvd.sexp" "../plans/Init.Data.Nat.Dvd.plan"\<close>

end
