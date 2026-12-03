import ConeExport
open Lean Meta

/- The field types of `LawfulGetElem`, each closed over the parameters and earlier fields, as
   definitions: `LGField.k`, and the same without `autoParam` (`LGFieldPlain.k`). -/
run_meta do
  let ci ← getConstInfo ``LawfulGetElem.mk
  forallTelescope ci.type fun xs _ => do
    for k in [5:xs.size] do
      let T ← inferType xs[k]!
      let mk (nm : Name) (T : Expr) : MetaM Unit := do
        let v ← mkLambdaFVars (xs.extract 0 k) T
        let ty ← inferType v
        addDecl (.defnDecl (← mkDefinitionValInferringUnsafe nm ci.levelParams ty v .abbrev))
      mk (`LGField ++ (Name.mkSimple s!"f{k}")) T
      let plain ← transform T (pre := fun e =>
        if e.isAppOfArity ``autoParam 2 then return .visit e.appFn!.appArg! else return .continue)
      mk (`LGFieldPlain ++ (Name.mkSimple s!"f{k}")) plain

#port_cone "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/syn_base.sexp" "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/syn_target.sexp" LGField.f5 LGField.f6 LGFieldPlain.f5 LGFieldPlain.f6 LawfulGetElem
