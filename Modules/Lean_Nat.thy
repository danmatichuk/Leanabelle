theory Lean_Nat
  imports Lean_Core
begin

text \<open>
  The basic library of natural numbers, and what it needs.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module.log"]]

local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_SimpLemmas\<close> "../export/mod/Init.SimpLemmas.sexp" "../plans/Init.SimpLemmas.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Zero\<close> "../export/mod/Init.Data.Zero.sexp" "../plans/Init.Data.Zero.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_NeZero\<close> "../export/mod/Init.Data.NeZero.sexp" "../plans/Init.Data.NeZero.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Grind_Attr\<close> "../export/mod/Init.Grind.Attr.sexp" "../plans/Init.Grind.Attr.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Grind_Interactive\<close> "../export/mod/Init.Grind.Interactive.sexp" "../plans/Init.Grind.Interactive.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Grind_Tactics\<close> "../export/mod/Init.Grind.Tactics.sexp" "../plans/Init.Grind.Tactics.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Nat_Basic\<close> "../export/mod/Init.Data.Nat.Basic.sexp" "../plans/Init.Data.Nat.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_ByCases\<close> "../export/mod/Init.ByCases.sexp" "../plans/Init.ByCases.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_PropLemmas\<close> "../export/mod/Init.PropLemmas.sexp" "../plans/Init.PropLemmas.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Nat_MinMax\<close> "../export/mod/Init.Data.Nat.MinMax.sexp" "../plans/Init.Data.Nat.MinMax.plan"\<close>

end
