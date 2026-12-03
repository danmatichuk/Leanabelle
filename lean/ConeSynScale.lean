import ConeExport

/- Nested types of the shape of `Lean.Syntax`, from small to large, for timing their recursors. -/
inductive SR1 where
  | leaf : SR1
  | node : Array SR1 → SR1

inductive SR2 where
  | leaf : Nat → SR2
  | node : Nat → Array SR2 → SR2

inductive SR3 where
  | missing : SR3
  | node : Nat → Nat → Array SR3 → SR3
  | atom : Nat → String → SR3
  | ident : Nat → Nat → Nat → List Nat → SR3

run_meta do
  for n in [``SR1, ``SR2, ``SR3] do
    ImplGen.implNested n

#port_cone "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/scale_base.sexp" "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/scale_target.sexp" SR1.recOn SR2.recOn SR3.recOn Lean.Syntax.recOn
