(*
  Lean 4's type theory in Isabelle/HOL, in layers. Each of the first three sessions is built as
  an image, so that a change only rebuilds what lies above it:

    isabelle build -d <afp>/thys/ZFC_in_HOL -d . CIC_Tests

  (the images of the sessions below CIC_Tests are built and kept as needed).

  Needs the AFP entry ZFC_in_HOL.
*)

session CIC_Base in Base = HOL +
  description "
    The type theory, an executable type checker with its soundness proof, the set-theoretic
    semantics, and the semantic checker with its soundness proof.
  "
  sessions
    "HOL-Library"
    ZFC_in_HOL
  theories
    CIC_Incr
    CIC_SRun

session CIC_Model in Model = CIC_Base +
  description "
    The model of an environment, built step by step: definitions, structures, axioms.
  "
  theories
    CIC_Struct_Ext
    CIC_Acc
    CIC_Quot
    CIC_PEmpty

session CIC_Port in Port = CIC_Model +
  description "
    Porting checked Lean declarations to HOL: the base environment, the bridge between values of
    the model and HOL terms, the axioms that hold in the model, and the setup of an export.
  "
  theories
    CIC_Axioms
    CIC_Acc_Port
    CIC_Quot_Port
    CIC_PEmpty_Port
    CIC_Module

session Lean_Init in Modules = CIC_Port +
  description "
    Modules of Lean's library, loaded as a chain of environments: every declaration checked
    once, theorems kept by their statements. Needs the module files in export/mod, written by
    lean/Modules.lean.
  "
  theories
    Lean_Nat
    Lean_Targets

session Lean_Frontier in Frontier = Lean_Init +
  description "
    The frontier of the chain: the next modules after those of Lean_Init, checked with their
    proofs on top of it, and searched. Lean_Init can then be built without proofs (isabelle
    build -o lean_skip_proofs -o lean_search Lean_Frontier), by its plans: its modules are known
    to check. A step that is complete moves to Lean_Init.
  "
  options [lean_skip_proofs = false]
  theories
    Lean_Next

session Lean_Survey in Survey = CIC_Port +
  theories
    Lean_Survey

session CIC_Tests in Tests = CIC_Port +
  description "
    Exported Lean environments, checked and ported.
  "
  theories
    Test_Exec
    Test_Init1
    Test_Cases
    Port_Thm
    Test_AddComm
    Test_NatLib
    Test_NatLib2
    Test_NatLib3
    Test_Setup
    Test_IndPred
    Test_Ops
    Test_Module
    Test_Module_Skip
    Test_Sum
    Test_List
