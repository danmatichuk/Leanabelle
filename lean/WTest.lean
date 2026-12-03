/-
W-types (`WType`, as in Mathlib's `Mathlib/Data/W/Basic.lean`): the Isabelle side has them in its
model (`Model/CIC_W.thy`); they are not implemented, only the equation of the recursor is
generated (`ImplGen.primitiveEqs`).

  LEAN_PATH=. lean WTest.lean      (writes ../export/wtest_base.sexp and wtest_target.sexp)
-/
import ConeExport

universe u_1 u_2

/-- as Mathlib's, so that the declarations are the same (`export/w.sexp`, `WDump.lean`) -/
inductive WType {α : Type u_1} (β : α → Type u_2)
  | mk (a : α) (f : β a → WType β) : WType β

/-- binary nodes and leaves -/
def Br : Bool → Type
  | true => Bool
  | false => Empty

abbrev Tree := @WType Bool Br

/-- the number of nodes on the leftmost path -/
noncomputable def WType.depthL (t : Tree) : Nat :=
  WType.rec (motive := fun _ => Nat) (fun a _ ih =>
    match a, ih with
    | true, ih => ih true + 1
    | false, _ => 0) t

def leaf : Tree := WType.mk false (fun e => nomatch (e : Empty))

def node (l r : Tree) : Tree :=
  WType.mk true (fun b => cond (show Bool from b) l r)

theorem WType.depthL_node (l r) : WType.depthL (node l r) = WType.depthL l + 1 := rfl

theorem WType.depthL_leaf : WType.depthL leaf = 0 := rfl

#port_cone "C:/Users/user/Documents/Code/CIC/export/wtest_base.sexp"
  "C:/Users/user/Documents/Code/CIC/export/wtest_target.sexp" WType.depthL_node WType.depthL_leaf
