import ConeExport
open Lean Meta

inductive Vec (α : Type u) : Nat → Type u
  | nil : Vec α 0
  | cons {n : Nat} : α → Vec α n → Vec α (n + 1)

inductive VT where
  | nd : (n : Nat) → Vec VT n → VT

inductive VT2 (α : Type u) where
  | lf : α → VT2 α
  | nd : Vec (VT2 α) 2 → List (VT2 α) → VT2 α

run_meta do
  for n in [``Vec, ``VT, ``VT2] do
    ImplGen.implFamily n

noncomputable def cntVT (t : VT) : Nat :=
  @VT.rec (fun _ => Nat) (fun _ _ => Nat) (fun _ _ ih => ih + 1) 0 (fun _ _ a b => a + b) t

theorem cntVT_ex : cntVT (.nd 2 (.cons (.nd 0 .nil) (.cons (.nd 1 (.cons (.nd 0 .nil) .nil)) .nil))) = 4 := rfl

run_meta do
  let ci ← getConstInfo ``ImplAux.EncDec.VT
  addDecl (.defnDecl { name := `TyED, levelParams := [], type := mkSort .zero, value := ci.type, hints := .abbrev, safety := .safe })
  let ci ← getConstInfo ``ImplAux.DecEnc.VT.rec_1
  addDecl (.defnDecl { name := `TyDE, levelParams := [], type := mkSort .zero, value := ci.type, hints := .abbrev, safety := .safe })

#port_cone "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/vec_base.sexp" "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/vec_target.sexp" Vec ImplAux.Iota.Vec.nil ImplAux.Iota.Vec.cons ImplAux.Node.Vec.Vec.nil ImplAux.Node.Vec.Vec.cons ImplAux.Label.Vec ImplAux.Sel.Vec ImplAux.ISel.Vec ImplAux.Sig.Vec ImplAux.Out.Vec ImplAux.Inp.Vec ImplAux.Arity.Vec ImplAux.RecM.Vec ImplAux.RecNd.Vec VT VT2 VT.rec_1 VT2.rec_1 VT2.rec_2 cntVT cntVT_ex TyED TyDE ImplAux.RecNd.VT ImplAux.Node.VT2.rec_2.List.cons ImplAux.Iota.VT2.rec_2.List.cons ImplAux.EncDec.VT2 ImplAux.DecNd.VT ImplAux.Sig.VT2 ImplAux.Node.VT.rec_1.Vec.nil ImplAux.RecNd.VT2 ImplAux.Iota.VT.nd ImplAux.ISel.VT2 ImplAux.Node.VT2.VT2.nd ImplAux.Label.VT ImplAux.Dec.VT2 ImplAux.Out.VT2 ImplAux.Label.VT2 ImplAux.ISel.VT ImplAux.Node.VT2.rec_1.Vec.cons ImplAux.Node.VT.VT.nd ImplAux.Node.VT2.rec_2.List.nil ImplAux.Iota.VT2.rec_2.List.nil ImplAux.RecM.VT ImplAux.Enc.VT2.rec_2 ImplAux.Iota.VT2.lf ImplAux.Node.VT.rec_1.Vec.cons ImplAux.Iota.VT.rec_1.Vec.cons ImplAux.RecM.VT2 ImplAux.Sel.VT2 ImplAux.DecEnc.VT.rec_1 ImplAux.DecEnc.VT2.rec_1 ImplAux.Inp.VT2 ImplAux.Node.VT2.rec_1.Vec.nil ImplAux.Dec.VT ImplAux.Iota.VT2.rec_1.Vec.cons ImplAux.Inp.VT ImplAux.DecM.VT ImplAux.Iota.VT.rec_1.Vec.nil ImplAux.Arity.VT ImplAux.Iota.VT2.nd ImplAux.Enc.VT2.rec_1 ImplAux.Sig.VT ImplAux.DecNd.VT2 ImplAux.EncDec.VT ImplAux.Enc.VT.rec_1 ImplAux.Arity.VT2 ImplAux.DecM.VT2 ImplAux.Out.VT ImplAux.Node.VT2.VT2.lf ImplAux.Iota.VT2.rec_1.Vec.nil ImplAux.DecEnc.VT2.rec_2 ImplAux.Sel.VT 
