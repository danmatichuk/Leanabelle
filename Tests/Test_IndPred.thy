theory Test_IndPred
  imports CIC_Port.CIC_Axioms
begin

text \<open>
  A proof that goes through an inductive predicate of its own. \<open>export/indpred.sexp\<close>, written
  by \<open>lean/IndPred.lean\<close>: the predicate \<open>Ev\<close> (being even) is defined there as an inductive
  predicate, and its implementation is generated on the Lean side (\<open>lean/ImplGen.lean\<close>). The
  statement that is carried over does not mention it.
\<close>

local_setup \<open>Lean_Setup.setup \<^binding>\<open>IP\<close> "../export/indpred.sexp"\<close>

local_setup \<open>
  let open Lean_Port in
    port @{thm IP_inv}
     [(Constant, "dbl", \<^binding>\<open>dbl\<close>),
      (Theorem, "dbl_zero", \<^binding>\<open>dbl_zero\<close>), (Theorem, "dbl_succ", \<^binding>\<open>dbl_succ\<close>),
      (Theorem, "dbl_ne_succ_dbl", \<^binding>\<open>dbl_ne_succ_dbl\<close>)]
  end
\<close>

lemma dbl_eq: "dbl n = 2 * n"
  by (induction n) (simp_all add: dbl_zero dbl_succ)

text \<open>An even number is not odd.\<close>
lemmas lean_even_ne_odd = dbl_ne_succ_dbl[unfolded dbl_eq]

thm lean_even_ne_odd

end
