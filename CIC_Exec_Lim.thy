theory CIC_Exec_Lim
  imports CIC_Exec
begin

text \<open>
  The checker's functions without fuel: the result that some amount of fuel computes. More fuel
  never changes a result (\<open>CIC_Exec_Mono.thy\<close>), and these functions satisfy the recursive
  equations of the steps (\<open>CIC_Exec_Fix_Infer.thy\<close>, \<open>CIC_Exec_Fix_Defeq.thy\<close>), which serve as
  code equations.
\<close>

definition w_core_lim :: "cenv \<Rightarrow> expr \<Rightarrow> expr option" where
  "w_core_lim C e \<equiv> (if \<exists>n r. w_core (whnf_fuel n C) e = Some r
     then Some (SOME r. \<exists>n. w_core (whnf_fuel n C) e = Some r) else None)"

definition w_full_lim :: "cenv \<Rightarrow> expr \<Rightarrow> expr option" where
  "w_full_lim C e \<equiv> (if \<exists>n r. w_full (whnf_fuel n C) e = Some r
     then Some (SOME r. \<exists>n. w_full (whnf_fuel n C) e = Some r) else None)"

definition k_infer_lim :: "cenv \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> expr option" where
  "k_infer_lim C \<Gamma> e \<equiv> (if \<exists>n r. k_infer (checker C n) \<Gamma> e = Some r
     then Some (SOME r. \<exists>n. k_infer (checker C n) \<Gamma> e = Some r) else None)"

definition k_isort_lim :: "cenv \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> level option" where
  "k_isort_lim C \<Gamma> e \<equiv> (if \<exists>n r. k_isort (checker C n) \<Gamma> e = Some r
     then Some (SOME r. \<exists>n. k_isort (checker C n) \<Gamma> e = Some r) else None)"

definition k_defeq_lim :: "cenv \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" where
  "k_defeq_lim C \<Gamma> a b \<equiv> \<exists>n. k_defeq (checker C n) \<Gamma> a b"

definition k_whnf_lim :: "cenv \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> expr option" where
  "k_whnf_lim C \<Gamma> e \<equiv> (if \<exists>n r. k_whnf (checker C n) \<Gamma> e = Some r
     then Some (SOME r. \<exists>n. k_whnf (checker C n) \<Gamma> e = Some r) else None)"

definition W_lim :: "cenv \<Rightarrow> whnf_funs" where
  "W_lim C \<equiv> \<lparr>w_core = w_core_lim C, w_full = w_full_lim C\<rparr>"

definition K_lim :: "cenv \<Rightarrow> chk_funs" where
  "K_lim C \<equiv> \<lparr>k_infer = k_infer_lim C, k_isort = k_isort_lim C, k_defeq = k_defeq_lim C,
     k_whnf = k_whnf_lim C\<rparr>"

text \<open>Checking declarations without fuel.\<close>

definition check_type_lim :: "cenv \<Rightarrow> expr \<Rightarrow> bool" where
  "check_type_lim C ty \<equiv> k_isort_lim C [] ty \<noteq> None"

definition check_value_lim :: "cenv \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" where
  "check_value_lim C v ty \<equiv> check_expr (K_lim C) [] v ty"

section \<open>Orders: one family of functions answers at least as often as another\<close>

definition le_opt :: "'a option \<Rightarrow> 'a option \<Rightarrow> bool" where
  "le_opt x y \<equiv> x = None \<or> x = y"

definition whnf_le :: "whnf_funs \<Rightarrow> whnf_funs \<Rightarrow> bool" where
  "whnf_le W W' \<equiv> \<forall>e. le_opt (w_core W e) (w_core W' e) \<and> le_opt (w_full W e) (w_full W' e)"

definition chk_le :: "chk_funs \<Rightarrow> chk_funs \<Rightarrow> bool" where
  "chk_le K K' \<equiv> \<forall>\<Gamma>.
     (\<forall>e. le_opt (k_infer K \<Gamma> e) (k_infer K' \<Gamma> e)) \<and>
     (\<forall>e. le_opt (k_isort K \<Gamma> e) (k_isort K' \<Gamma> e)) \<and>
     (\<forall>a b. k_defeq K \<Gamma> a b \<longrightarrow> k_defeq K' \<Gamma> a b) \<and>
     (\<forall>e. le_opt (k_whnf K \<Gamma> e) (k_whnf K' \<Gamma> e))"

end
