theory Lean_Nat
  imports Lean_Core
begin

text \<open>
  The basic library of natural numbers, and what it needs.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module.log"]]

local_setup \<open>Lean_Module.load \<^binding>\<open>Init_SimpLemmas\<close> "../export/mod/Init.SimpLemmas.sexp"\<close>
local_setup \<open>Lean_Module.load \<^binding>\<open>Init_Data_Zero\<close> "../export/mod/Init.Data.Zero.sexp"\<close>
local_setup \<open>Lean_Module.load \<^binding>\<open>Init_Data_NeZero\<close> "../export/mod/Init.Data.NeZero.sexp"\<close>
local_setup \<open>Lean_Module.load \<^binding>\<open>Init_Data_Nat_Basic\<close> "../export/mod/Init.Data.Nat.Basic.sexp"\<close>
local_setup \<open>Lean_Module.load \<^binding>\<open>Init_ByCases\<close> "../export/mod/Init.ByCases.sexp"\<close>
local_setup \<open>Lean_Module.load \<^binding>\<open>Init_PropLemmas\<close> "../export/mod/Init.PropLemmas.sexp"\<close>
local_setup \<open>Lean_Module.load \<^binding>\<open>Init_Data_Nat_MinMax\<close> "../export/mod/Init.Data.Nat.MinMax.sexp"\<close>

end
