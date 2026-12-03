import ConeExport
open Lean Meta

inductive Tr (α : Type u) where
  | leaf : α → Tr α
  | node : Nat → List (Tr α) → Bool → Tr α
  | empty : Tr α

inductive Mix where
  | z : Mix
  | m : Mix → List Mix → Option Mix → Mix → Mix

inductive LO where
  | nd : List (Option LO) → LO

mutual
inductive MA where
  | a : List MB → MA
inductive MB where
  | b : MA → Option MB → MB
end

run_meta do
  for n in [``Tr, ``Mix, ``LO, ``MA] do
    ImplGen.implFamily n

noncomputable def cntTr (t : Tr Nat) : Nat :=
  @Tr.rec Nat (fun _ => Nat) (fun _ => Nat) (fun _ => 1) (fun _ _ _ ih => ih + 1) 0 0
    (fun _ _ a b => a + b) t

theorem cntTr_ex : cntTr (.node 1 [.leaf 2, .empty, .leaf 3] true) = 3 := rfl

noncomputable def synCnt (s : Lean.Syntax) : Nat :=
  @Lean.Syntax.rec (fun _ => Nat) (fun _ => Nat) (fun _ => Nat) 1 (fun _ _ _ ih => ih + 1)
    (fun _ _ => 1) (fun _ _ _ _ => 1) (fun _ ih => ih) 0 (fun _ _ a b => a + b) s

theorem synCnt_ex : synCnt (.node .none .anonymous #[.missing, .missing]) = 3 := rfl

#port_cone "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/nest_base.sexp" "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/nest_target.sexp" Tr Tr.rec_1 Mix Mix.rec_1 Mix.rec_2 LO LO.rec_1 LO.rec_2 MA MB MA.rec_1 MA.rec_2 Lean.Syntax Lean.Syntax.rec_1 Lean.Syntax.rec_2 cntTr_ex synCnt_ex ImplAux.RecM.Tr ImplAux.RecNd.Tr ImplAux.RecM.Mix ImplAux.RecNd.Mix ImplAux.RecM.LO ImplAux.RecNd.LO ImplAux.RecM.MA ImplAux.RecNd.MA ImplAux.RecM.Lean.Syntax ImplAux.RecNd.Lean.Syntax ImplAux.DecM.Tr ImplAux.DecNd.Tr ImplAux.Dec.Tr ImplAux.DecM.Mix ImplAux.DecNd.Mix ImplAux.Dec.Mix ImplAux.DecM.LO ImplAux.DecNd.LO ImplAux.Dec.LO ImplAux.DecM.MA ImplAux.DecNd.MA ImplAux.Dec.MA ImplAux.DecM.Lean.Syntax ImplAux.DecNd.Lean.Syntax ImplAux.Dec.Lean.Syntax ImplAux.Enc.Tr.rec_1 ImplAux.Enc.Mix.rec_1 ImplAux.Enc.Mix.rec_2 ImplAux.Enc.LO.rec_1 ImplAux.Enc.LO.rec_2 ImplAux.Enc.MA.rec_1 ImplAux.Enc.MA.rec_2 ImplAux.Enc.Lean.Syntax.rec_1 ImplAux.Enc.Lean.Syntax.rec_2 cntTr synCnt ImplAux.DecEnc.Mix.rec_2 ImplAux.Iota.Tr.rec_1.List.nil ImplAux.EncDec.Mix ImplAux.Iota.MA.rec_1.List.nil ImplAux.DecEnc.MA.rec_1 ImplAux.Iota.LO.rec_2.Option.some ImplAux.Iota.Mix.rec_1.List.nil ImplAux.DecEnc.LO.rec_1 ImplAux.Iota.Tr.rec_1.List.cons ImplAux.Iota.MA.a ImplAux.Iota.LO.nd ImplAux.Iota.LO.rec_2.Option.none ImplAux.EncDec.MA ImplAux.Iota.Tr.leaf ImplAux.Iota.Mix.rec_1.List.cons ImplAux.Iota.Tr.empty ImplAux.DecEnc.LO.rec_2 ImplAux.Iota.MA.rec_2.Option.none ImplAux.EncDec.Tr ImplAux.Iota.LO.rec_1.List.cons ImplAux.DecEnc.Mix.rec_1 ImplAux.Iota.MA.rec_2.Option.some ImplAux.Iota.Mix.m ImplAux.Iota.Mix.z ImplAux.EncDec.LO ImplAux.Iota.Mix.rec_2.Option.none ImplAux.DecEnc.Tr.rec_1 ImplAux.DecEnc.MA.rec_2 ImplAux.Iota.MA.rec_1.List.cons ImplAux.Iota.Tr.node ImplAux.Iota.LO.rec_1.List.nil ImplAux.Iota.Mix.rec_2.Option.some ImplAux.Iota.MB.b ImplAux.Iota.Lean.Syntax.missing ImplAux.Iota.Lean.Syntax.node ImplAux.Iota.Lean.Syntax.atom ImplAux.Iota.Lean.Syntax.ident ImplAux.Iota.Lean.Syntax.rec_1.Array.mk ImplAux.Iota.Lean.Syntax.rec_2.List.nil ImplAux.Iota.Lean.Syntax.rec_2.List.cons ImplAux.EncDec.Lean.Syntax ImplAux.DecEnc.Lean.Syntax.rec_1 ImplAux.DecEnc.Lean.Syntax.rec_2
