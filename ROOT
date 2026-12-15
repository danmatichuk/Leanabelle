(*
  Lean 4's type theory in Isabelle/HOL, in layers. Each of the first three sessions is built as
  an image, so that a change only rebuilds what lies above it:

    isabelle build -d <afp>/thys/ZFC_in_HOL -d . CIC_Tests

  (the images of the sessions below CIC_Tests are built and kept as needed).

  Each session has a timeout of about twice its time with 8 threads (CIC_Base 0:28, CIC_Model
  0:08, CIC_Port 0:55, Lean_Init 9:41, CIC_Tests 1:00), so that a step that loops ends the build;
  the ROOT's options take precedence over -o timeout. Raise one with the expected time.

  Needs the AFP entry ZFC_in_HOL.
*)

session CIC_Base in Base = HOL +
  description "
    The type theory, the set-theoretic semantics, and the semantic checker with its soundness
    proof and the setup to run it as generated code on environments read from Lean.
  "
  options [timeout = 120]
  sessions
    "HOL-Library"
    ZFC_in_HOL
  theories
    CIC_SRun

session CIC_Model in Model = CIC_Base +
  description "
    The model of an environment, built step by step: definitions, structures, axioms.
  "
  options [timeout = 60]
  theories
    CIC_Struct_Ext
    CIC_Acc
    CIC_Quot
    CIC_PEmpty
    CIC_W

session CIC_Port in Port = CIC_Model +
  description "
    Porting checked Lean declarations to HOL: the base environment, the bridge between values of
    the model and HOL terms, the axioms that hold in the model, and the setup of an export.
  "
  options [timeout = 180]
  theories
    CIC_Axioms
    CIC_Acc_Port
    CIC_Quot_Port
    CIC_PEmpty_Port
    CIC_W_Port
    CIC_Module

session Lean_Init in Modules = CIC_Port +
  description "
    Modules of Lean's library, loaded as a chain of environments: every declaration checked
    once, theorems kept by their statements. Needs the module files in export/mod, written by
    lean/Modules.lean.
  "
  options [timeout = 1300]
  theories
    Lean_Nat
    Lean_Ord
    Lean_Ready1
    Lean_Ready2
    Lean_Ready3
    Lean_Ready4
    Lean_Ready5
    Lean_Targets

session CIC_Tests in Tests = CIC_Port +
  description "
    Exported Lean environments, checked and ported.
  "
  options [timeout = 180]
  theories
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

session CIC_PIDE_Base = ZFC_in_HOL +
  description "
    A base for PIDE sessions on the CIC theories: ZFC_in_HOL with the mappings and code setup that
    the theories of CIC_Base and CIC_Port import from HOL-Library, so that PIDE does not process
    those library theories (red-black trees in particular) from source.
  "
  sessions
    "HOL-Library"
  theories
    "HOL-Library.RBT_Mapping"
    "HOL-Library.AList_Mapping"
    "HOL-Library.Code_Target_Numeral"

session W_Universes in "WTypes/Universes" = CIC_Base +
  description "
    W-types from the other universe axioms: a copy of the trees in U n (W_copy), with
    U_trans, U_step, U_omega, U_Pi and U_Sigma only; carving it out as a subset is not available.
  "
  options [timeout = 400]
  theories
    W_From_Universes

session W_Independence in "WTypes/Independence" = W_Universes +
  description "
    U_W does not follow from the other universe axioms: from a family of universes closed under
    subsets, one that satisfies the other five but not U_W.
  "
  options [timeout = 400]
  theories
    W_Independence

session W_Model in "WTypes/Model" = CIC_Model +
  description "
    A model of W-types without U_W: the trees are represented by their copy in U n (wcopy), in
    place of the set of trees (Model/CIC_W.thy). A candidate replacement for CIC_W.
  "
  options [timeout = 400]
  sessions
    W_Universes
  theories
    W_Model

session W_Port_Check in "WTypes/Port_Check" = CIC_Port +
  description "
    Port/CIC_W_Port.thy on the model of W_Model in place of CIC_W.
  "
  options [timeout = 1200]
  sessions
    W_Model
  theories
    W_Port_Check
