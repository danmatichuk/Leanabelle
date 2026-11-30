theory Lean_Data
  imports Lean_Nat
begin

text \<open>
  More of the library, in the order of the chain of \<open>lean/Modules.lean\<close>: monads, \<open>Option\<close>,
  \<open>Int\<close>, \<open>List\<close>, well-founded recursion (\<open>Init.WF\<close>, with \<open>Acc\<close>), \<open>Fin\<close>, the fixed-width
  integers and \<open>Char\<close>, with division after \<open>Init.WF\<close>, which its definitions by well-founded
  recursion need, and divisibility (\<open>Init.Data.Nat.Dvd\<close>) last. The modules for notation, tactics, syntax and formatting are passed
  over; what depends on them in these modules is left out.
\<close>

declare [[lean_module_log = "$ISABELLE_HOME_USER/lean_module.log"]]

local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_BinderNameHint\<close> "../export/mod/Init.BinderNameHint.sexp" "../plans/Init.BinderNameHint.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Control_Basic\<close> "../export/mod/Init.Control.Basic.sexp" "../plans/Init.Control.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Control_MonadAttach\<close> "../export/mod/Init.Control.MonadAttach.sexp" "../plans/Init.Control.MonadAttach.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Control_Id\<close> "../export/mod/Init.Control.Id.sexp" "../plans/Init.Control.Id.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Control_Except\<close> "../export/mod/Init.Control.Except.sexp" "../plans/Init.Control.Except.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Option_Basic\<close> "../export/mod/Init.Data.Option.Basic.sexp" "../plans/Init.Data.Option.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Control_Option\<close> "../export/mod/Init.Control.Option.sexp" "../plans/Init.Control.Option.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Control_Do\<close> "../export/mod/Init.Control.Do.sexp" "../plans/Init.Control.Do.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Cast\<close> "../export/mod/Init.Data.Cast.sexp" "../plans/Init.Data.Cast.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Int_Basic\<close> "../export/mod/Init.Data.Int.Basic.sexp" "../plans/Init.Data.Int.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_List_Notation\<close> "../export/mod/Init.Data.List.Notation.sexp" "../plans/Init.Data.List.Notation.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_List_Basic\<close> "../export/mod/Init.Data.List.Basic.sexp" "../plans/Init.Data.List.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_ByteArray_Bootstrap\<close> "../export/mod/Init.Data.ByteArray.Bootstrap.sexp" "../plans/Init.Data.ByteArray.Bootstrap.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_BitVec_BasicAux\<close> "../export/mod/Init.Data.BitVec.BasicAux.sexp" "../plans/Init.Data.BitVec.BasicAux.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_WF\<close> "../export/mod/Init.WF.sexp" "../plans/Init.WF.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_MetaTypes\<close> "../export/mod/Init.MetaTypes.sexp" "../plans/Init.MetaTypes.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_WFTactics\<close> "../export/mod/Init.WFTactics.sexp" "../plans/Init.WFTactics.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Nat_Div_Basic\<close> "../export/mod/Init.Data.Nat.Div.Basic.sexp" "../plans/Init.Data.Nat.Div.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Nat_Bitwise_Basic\<close> "../export/mod/Init.Data.Nat.Bitwise.Basic.sexp" "../plans/Init.Data.Nat.Bitwise.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Fin_Basic\<close> "../export/mod/Init.Data.Fin.Basic.sexp" "../plans/Init.Data.Fin.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_UInt_BasicAux\<close> "../export/mod/Init.Data.UInt.BasicAux.sexp" "../plans/Init.Data.UInt.BasicAux.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Char_Basic\<close> "../export/mod/Init.Data.Char.Basic.sexp" "../plans/Init.Data.Char.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_String_Bootstrap\<close> "../export/mod/Init.Data.String.Bootstrap.sexp" "../plans/Init.Data.String.Bootstrap.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Control_State\<close> "../export/mod/Init.Control.State.sexp" "../plans/Init.Control.State.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Format_Basic\<close> "../export/mod/Init.Data.Format.Basic.sexp" "../plans/Init.Data.Format.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Repr\<close> "../export/mod/Init.Data.Repr.sexp" "../plans/Init.Data.Repr.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_ToString_Basic\<close> "../export/mod/Init.Data.ToString.Basic.sexp" "../plans/Init.Data.ToString.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Util\<close> "../export/mod/Init.Util.sexp" "../plans/Init.Util.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_GetElem\<close> "../export/mod/Init.GetElem.sexp" "../plans/Init.GetElem.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_List_ToArrayImpl\<close> "../export/mod/Init.Data.List.ToArrayImpl.sexp" "../plans/Init.Data.List.ToArrayImpl.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Array_Set\<close> "../export/mod/Init.Data.Array.Set.sexp" "../plans/Init.Data.Array.Set.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Array_Basic\<close> "../export/mod/Init.Data.Array.Basic.sexp" "../plans/Init.Data.Array.Basic.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Array_GetLit\<close> "../export/mod/Init.Data.Array.GetLit.sexp" "../plans/Init.Data.Array.GetLit.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Meta_Defs\<close> "../export/mod/Init.Meta.Defs.sexp" "../plans/Init.Meta.Defs.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Syntax\<close> "../export/mod/Init.Syntax.sexp" "../plans/Init.Syntax.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Meta\<close> "../export/mod/Init.Meta.sexp" "../plans/Init.Meta.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Conv\<close> "../export/mod/Init.Conv.sexp" "../plans/Init.Conv.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_NotationExtra\<close> "../export/mod/Init.NotationExtra.sexp" "../plans/Init.NotationExtra.plan"\<close>
local_setup \<open>Lean_Module.load_plan \<^binding>\<open>Init_Data_Nat_Dvd\<close> "../export/mod/Init.Data.Nat.Dvd.sexp" "../plans/Init.Data.Nat.Dvd.plan"\<close>

end
