theory Lean_Survey
  imports CIC_Port.CIC_Module
begin

text \<open>
  A survey of what the model takes: every module of the chain of \<open>lean/Modules.lean\<close>, without
  proofs (\<open>lean_skip_proofs\<close>), so that only definitions and statements are checked. The
  declarations that are kept are written to \<open>plans/survey/\<close>; \<open>Survey/classify.py\<close> then says
  for what is left out which declarations are the cause.
\<close>

declare [[lean_skip_proofs, lean_module_log = "$ISABELLE_HOME_USER/lean_survey.log"]]

local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Prelude\<close> "../export/mod/Init.Prelude.sexp" "../plans/survey/Init.Prelude.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Coe\<close> "../export/mod/Init.Coe.sexp" "../plans/survey/Init.Coe.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Notation\<close> "../export/mod/Init.Notation.sexp" "../plans/survey/Init.Notation.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Tactics\<close> "../export/mod/Init.Tactics.sexp" "../plans/survey/Init.Tactics.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_SizeOf\<close> "../export/mod/Init.SizeOf.sexp" "../plans/survey/Init.SizeOf.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Core\<close> "../export/mod/Init.Core.sexp" "../plans/survey/Init.Core.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_SimpLemmas\<close> "../export/mod/Init.SimpLemmas.sexp" "../plans/survey/Init.SimpLemmas.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Zero\<close> "../export/mod/Init.Data.Zero.sexp" "../plans/survey/Init.Data.Zero.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_NeZero\<close> "../export/mod/Init.Data.NeZero.sexp" "../plans/survey/Init.Data.NeZero.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Grind_Attr\<close> "../export/mod/Init.Grind.Attr.sexp" "../plans/survey/Init.Grind.Attr.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Grind_Interactive\<close> "../export/mod/Init.Grind.Interactive.sexp" "../plans/survey/Init.Grind.Interactive.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Grind_Tactics\<close> "../export/mod/Init.Grind.Tactics.sexp" "../plans/survey/Init.Grind.Tactics.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Nat_Basic\<close> "../export/mod/Init.Data.Nat.Basic.sexp" "../plans/survey/Init.Data.Nat.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_ByCases\<close> "../export/mod/Init.ByCases.sexp" "../plans/survey/Init.ByCases.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_BinderNameHint\<close> "../export/mod/Init.BinderNameHint.sexp" "../plans/survey/Init.BinderNameHint.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Control_Basic\<close> "../export/mod/Init.Control.Basic.sexp" "../plans/survey/Init.Control.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Control_MonadAttach\<close> "../export/mod/Init.Control.MonadAttach.sexp" "../plans/survey/Init.Control.MonadAttach.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Control_Id\<close> "../export/mod/Init.Control.Id.sexp" "../plans/survey/Init.Control.Id.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Control_Except\<close> "../export/mod/Init.Control.Except.sexp" "../plans/survey/Init.Control.Except.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Option_Basic\<close> "../export/mod/Init.Data.Option.Basic.sexp" "../plans/survey/Init.Data.Option.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Control_Option\<close> "../export/mod/Init.Control.Option.sexp" "../plans/survey/Init.Control.Option.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Control_Do\<close> "../export/mod/Init.Control.Do.sexp" "../plans/survey/Init.Control.Do.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Cast\<close> "../export/mod/Init.Data.Cast.sexp" "../plans/survey/Init.Data.Cast.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Int_Basic\<close> "../export/mod/Init.Data.Int.Basic.sexp" "../plans/survey/Init.Data.Int.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_List_Notation\<close> "../export/mod/Init.Data.List.Notation.sexp" "../plans/survey/Init.Data.List.Notation.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_List_Basic\<close> "../export/mod/Init.Data.List.Basic.sexp" "../plans/survey/Init.Data.List.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_ByteArray_Bootstrap\<close> "../export/mod/Init.Data.ByteArray.Bootstrap.sexp" "../plans/survey/Init.Data.ByteArray.Bootstrap.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_BitVec_BasicAux\<close> "../export/mod/Init.Data.BitVec.BasicAux.sexp" "../plans/survey/Init.Data.BitVec.BasicAux.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_WF\<close> "../export/mod/Init.WF.sexp" "../plans/survey/Init.WF.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_MetaTypes\<close> "../export/mod/Init.MetaTypes.sexp" "../plans/survey/Init.MetaTypes.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_WFTactics\<close> "../export/mod/Init.WFTactics.sexp" "../plans/survey/Init.WFTactics.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Nat_Div_Basic\<close> "../export/mod/Init.Data.Nat.Div.Basic.sexp" "../plans/survey/Init.Data.Nat.Div.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Nat_Bitwise_Basic\<close> "../export/mod/Init.Data.Nat.Bitwise.Basic.sexp" "../plans/survey/Init.Data.Nat.Bitwise.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Fin_Basic\<close> "../export/mod/Init.Data.Fin.Basic.sexp" "../plans/survey/Init.Data.Fin.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_UInt_BasicAux\<close> "../export/mod/Init.Data.UInt.BasicAux.sexp" "../plans/survey/Init.Data.UInt.BasicAux.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Char_Basic\<close> "../export/mod/Init.Data.Char.Basic.sexp" "../plans/survey/Init.Data.Char.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_String_Bootstrap\<close> "../export/mod/Init.Data.String.Bootstrap.sexp" "../plans/survey/Init.Data.String.Bootstrap.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Control_State\<close> "../export/mod/Init.Control.State.sexp" "../plans/survey/Init.Control.State.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Format_Basic\<close> "../export/mod/Init.Data.Format.Basic.sexp" "../plans/survey/Init.Data.Format.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Repr\<close> "../export/mod/Init.Data.Repr.sexp" "../plans/survey/Init.Data.Repr.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_ToString_Basic\<close> "../export/mod/Init.Data.ToString.Basic.sexp" "../plans/survey/Init.Data.ToString.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Util\<close> "../export/mod/Init.Util.sexp" "../plans/survey/Init.Util.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_GetElem\<close> "../export/mod/Init.GetElem.sexp" "../plans/survey/Init.GetElem.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_List_ToArrayImpl\<close> "../export/mod/Init.Data.List.ToArrayImpl.sexp" "../plans/survey/Init.Data.List.ToArrayImpl.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Array_Set\<close> "../export/mod/Init.Data.Array.Set.sexp" "../plans/survey/Init.Data.Array.Set.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Array_Basic\<close> "../export/mod/Init.Data.Array.Basic.sexp" "../plans/survey/Init.Data.Array.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Array_GetLit\<close> "../export/mod/Init.Data.Array.GetLit.sexp" "../plans/survey/Init.Data.Array.GetLit.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Meta_Defs\<close> "../export/mod/Init.Meta.Defs.sexp" "../plans/survey/Init.Meta.Defs.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Syntax\<close> "../export/mod/Init.Syntax.sexp" "../plans/survey/Init.Syntax.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Meta\<close> "../export/mod/Init.Meta.sexp" "../plans/survey/Init.Meta.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Conv\<close> "../export/mod/Init.Conv.sexp" "../plans/survey/Init.Conv.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_NotationExtra\<close> "../export/mod/Init.NotationExtra.sexp" "../plans/survey/Init.NotationExtra.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_PropLemmas\<close> "../export/mod/Init.PropLemmas.sexp" "../plans/survey/Init.PropLemmas.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Nat_MinMax\<close> "../export/mod/Init.Data.Nat.MinMax.sexp" "../plans/survey/Init.Data.Nat.MinMax.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Nat_Dvd\<close> "../export/mod/Init.Data.Nat.Dvd.sexp" "../plans/survey/Init.Data.Nat.Dvd.plan"\<close>

end
