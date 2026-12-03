import ConeExport
open Lean Meta

inductive RoseC (α : Type u) where
  | nd : α → List (RoseC α) → RoseC α

inductive UR where
  | z : UR
  | mk : RoseC UR → Option UR → UR

run_meta do
  for n in [``RoseC, ``UR] do
    ImplGen.implFamily n

noncomputable def cntUR (t : UR) : Nat :=
  @UR.rec (fun _ => Nat) (fun _ => Nat) (fun _ => Nat) (fun _ => Nat)
    1 (fun _ _ a b => a + b + 1) (fun _ _ a b => a + b) 0 (fun _ a => a) 0 (fun _ _ a b => a + b) t

theorem cntUR_ex : cntUR (.mk (.nd .z [.nd .z [], .nd (.mk (.nd .z []) none) []]) (some .z)) = 6 := rfl

#port_cone "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/ur_base.sexp" "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/ur_target.sexp" RoseC RoseC.rec_1 UR cntUR cntUR_ex ImplAux.Enc.RoseC.rec_1 ImplAux.DecM.UR ImplAux.Arity.UR ImplAux.Node.UR.rec_3.List.cons ImplAux.Arity.RoseC ImplAux.DecEnc.UR.rec_3 ImplAux.Iota.UR.rec_2.Option.some ImplAux.DecM.RoseC ImplAux.Node.UR.UR.z ImplAux.RecM.UR ImplAux.Enc.UR.rec_3 ImplAux.Dec.RoseC ImplAux.Iota.UR.rec_3.List.nil ImplAux.Node.RoseC.rec_1.List.cons ImplAux.ISel.RoseC ImplAux.DecEnc.RoseC.rec_1 UR.rec_2 ImplAux.Iota.UR.rec_2.Option.none ImplAux.Iota.RoseC.rec_1.List.cons ImplAux.Node.RoseC.RoseC.nd ImplAux.Enc.UR.rec_2 ImplAux.Iota.RoseC.nd ImplAux.Node.UR.rec_3.List.nil UR.rec_3 ImplAux.DecNd.UR ImplAux.RecM.RoseC ImplAux.RecNd.UR ImplAux.Iota.UR.mk ImplAux.ISel.UR ImplAux.Iota.RoseC.rec_1.List.nil ImplAux.Label.UR ImplAux.DecEnc.UR.rec_1 ImplAux.Label.RoseC ImplAux.Out.RoseC ImplAux.Enc.UR.rec_1 ImplAux.Node.UR.UR.mk ImplAux.DecNd.RoseC ImplAux.RecNd.RoseC ImplAux.EncDec.RoseC ImplAux.Sig.RoseC ImplAux.Sig.UR ImplAux.Node.UR.rec_2.Option.none ImplAux.EncDec.UR ImplAux.Sel.UR ImplAux.Inp.RoseC ImplAux.Sel.RoseC ImplAux.Inp.UR UR.rec_1 ImplAux.Node.UR.rec_1.RoseC.nd ImplAux.Dec.UR ImplAux.Out.UR ImplAux.Iota.UR.rec_1.RoseC.nd ImplAux.Node.UR.rec_2.Option.some ImplAux.Iota.UR.rec_3.List.cons ImplAux.Node.RoseC.rec_1.List.nil ImplAux.DecEnc.UR.rec_2 ImplAux.Iota.UR.z
