theory CIC_Sem
  imports CIC CIC_Sets
begin

text \<open>
  The interpretation of expressions as sets, relative to an interpretation of the constants.
\<close>

section \<open>Interpretation\<close>

text \<open>
  What a model fixes: the value of each constant at given universe levels, what a projection
  does to a value, and the value of each literal.
\<close>
record model =
  m_const :: "name \<Rightarrow> nat list \<Rightarrow> V"
  m_proj :: "name \<Rightarrow> nat \<Rightarrow> V \<Rightarrow> V"
  m_lit :: "literal \<Rightarrow> V"

text \<open>
  \<open>\<sigma>\<close> gives the universe parameters their values, \<open>\<rho>\<close> the free variables, and the list holds
  the values of the bound variables, innermost first. A bound variable outside the list is
  given the value \<open>0\<close>; it does not occur in the terms the checker handles.
\<close>
primrec interp :: "model \<Rightarrow> (name \<Rightarrow> nat) \<Rightarrow> expr \<Rightarrow> (fvarId \<Rightarrow> V) \<Rightarrow> V list \<Rightarrow> V" where
  "interp M \<sigma> (BVar i) \<rho> stk = (if i < length stk then stk ! i else 0)"
| "interp M \<sigma> (FVar x) \<rho> stk = \<rho> x"
| "interp M \<sigma> (Sort l) \<rho> stk = sortV (evalL \<sigma> l)"
| "interp M \<sigma> (Const c us) \<rho> stk = m_const M c (map (evalL \<sigma>) us)"
| "interp M \<sigma> (App f a) \<rho> stk = aapp (interp M \<sigma> f \<rho> stk) (interp M \<sigma> a \<rho> stk)"
| "interp M \<sigma> (Lam A b) \<rho> stk = alam (interp M \<sigma> A \<rho> stk) (\<lambda>v. interp M \<sigma> b \<rho> (v # stk))"
| "interp M \<sigma> (ForallE A B) \<rho> stk = aPi (interp M \<sigma> A \<rho> stk) (\<lambda>v. interp M \<sigma> B \<rho> (v # stk))"
| "interp M \<sigma> (LetE A v b nd) \<rho> stk = interp M \<sigma> b \<rho> (interp M \<sigma> v \<rho> stk # stk)"
| "interp M \<sigma> (Lit l) \<rho> stk = m_lit M l"
| "interp M \<sigma> (Proj S i e) \<rho> stk = m_proj M S i (interp M \<sigma> e \<rho> stk)"

section \<open>Bound variables\<close>

text \<open>Only the part of the list that the expression can refer to matters.\<close>
lemma interp_lcAt:
  "lcAt k e \<Longrightarrow> take k stk = take k stk' \<Longrightarrow> interp M \<sigma> e \<rho> stk = interp M \<sigma> e \<rho> stk'"
proof (induction e arbitrary: k stk stk')
  case (BVar i)
  then have i: "i < k" by simp
  from BVar(2) have "length (take k stk) = length (take k stk')" by simp
  with i have len: "i < length stk \<longleftrightarrow> i < length stk'" by auto
  from BVar(2) i have "i < length stk \<Longrightarrow> stk ! i = stk' ! i"
    by (metis nth_take)
  with len show ?case by simp
next
  case (App f a)
  from App.IH(1)[of k stk stk'] App.IH(2)[of k stk stk'] App.prems show ?case by simp
next
  case (Lam A b)
  from Lam.IH(1)[of k stk stk'] Lam.IH(2)[of "Suc k" "v # stk" "v # stk'" for v] Lam.prems
  show ?case by simp
next
  case (ForallE A B)
  from ForallE.IH(1)[of k stk stk'] ForallE.IH(2)[of "Suc k" "v # stk" "v # stk'" for v]
    ForallE.prems
  show ?case by simp
next
  case (LetE A v b nd)
  from LetE.IH(2)[of k stk stk'] LetE.IH(3)[of "Suc k" "w # stk" "w # stk'" for w] LetE.prems
  show ?case by simp
next
  case (Proj S i e)
  from Proj.IH[of k stk stk'] Proj.prems show ?case by simp
qed simp_all

lemma interp_closed: "lcAt 0 e \<Longrightarrow> interp M \<sigma> e \<rho> stk = interp M \<sigma> e \<rho> []"
  by (rule interp_lcAt[where k = 0]) simp_all

section \<open>Instantiation\<close>

lemma interp_instB:
  assumes a: "lcAt 0 a"
  shows "k \<le> length stk \<Longrightarrow>
    interp M \<sigma> (instB [a] k e) \<rho> stk =
    interp M \<sigma> e \<rho> (take k stk @ interp M \<sigma> a \<rho> [] # drop k stk)"
proof (induction e arbitrary: k stk)
  case (BVar i)
  show ?case
  proof (cases "i < k")
    case True
    with BVar show ?thesis by (simp add: nth_append)
  next
    case False
    show ?thesis
    proof (cases "i = k")
      case True
      with BVar show ?thesis
        by (simp add: nth_append interp_closed[OF a, of M \<sigma> \<rho> stk])
    next
      case False
      with \<open>\<not> i < k\<close> have "k < i" by simp
      with BVar show ?thesis
        by (cases i) (auto simp: nth_append nth_Cons')
    qed
  qed
next
  case (Lam A b)
  from Lam.IH(1)[OF Lam.prems] Lam.IH(2)[of "Suc k" "v # stk" for v] Lam.prems
  show ?case by simp
next
  case (ForallE A B)
  from ForallE.IH(1)[OF ForallE.prems] ForallE.IH(2)[of "Suc k" "v # stk" for v] ForallE.prems
  show ?case by simp
next
  case (LetE A v b nd)
  from LetE.IH(2)[OF LetE.prems] LetE.IH(3)[of "Suc k" "w # stk" for w] LetE.prems
  show ?case by simp
qed auto

lemma interp_inst0:
  "lcAt 0 a \<Longrightarrow> interp M \<sigma> (inst0 b a) \<rho> stk = interp M \<sigma> b \<rho> (interp M \<sigma> a \<rho> [] # stk)"
  using interp_instB[of a 0 stk M \<sigma> b \<rho>] by (simp add: inst0_def)

section \<open>Free variables\<close>

lemma interp_fvars:
  "(\<And>x. x \<in> fvars e \<Longrightarrow> \<rho> x = \<rho>' x) \<Longrightarrow> interp M \<sigma> e \<rho> stk = interp M \<sigma> e \<rho>' stk"
  by (induction e arbitrary: stk) (auto intro!: alam_cong aPi_cong arg_cong2[where f = aapp])

lemma interp_fresh: "x \<notin> fvars e \<Longrightarrow> interp M \<sigma> e (\<rho>(x := v)) stk = interp M \<sigma> e \<rho> stk"
  by (rule interp_fvars) auto

text \<open>Turning a free variable into a bound one.\<close>
lemma interp_absF:
  "lcAt k e \<Longrightarrow> k < length stk \<Longrightarrow>
   interp M \<sigma> (absF x k e) \<rho> stk = interp M \<sigma> e (\<rho>(x := stk ! k)) stk"
proof (induction e arbitrary: k stk)
  case (Lam A b)
  from Lam.IH(1)[of k stk] Lam.IH(2)[of "Suc k" "v # stk" for v] Lam.prems
  show ?case by simp
next
  case (ForallE A B)
  from ForallE.IH(1)[of k stk] ForallE.IH(2)[of "Suc k" "v # stk" for v] ForallE.prems
  show ?case by simp
next
  case (LetE A v b nd)
  from LetE.IH(2)[of k stk] LetE.IH(3)[of "Suc k" "w # stk" for w] LetE.prems
  show ?case by simp
qed auto

lemma interp_abs0:
  "lcAt 0 e \<Longrightarrow> interp M \<sigma> (abs0 x e) \<rho> [v] = interp M \<sigma> e (\<rho>(x := v)) []"
  using interp_absF[of 0 e "[v]" M \<sigma> x \<rho>] interp_closed[of e M \<sigma> "\<rho>(x := v)" "[v]"]
  by (simp add: abs0_def)

section \<open>Universe levels\<close>

lemma interp_instLE:
  "interp M \<sigma> (instLE ps us e) \<rho> stk =
   interp M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) e \<rho> stk"
  by (induction e arbitrary: stk) (auto simp: evalL_substL comp_def)

section \<open>Contexts\<close>

text \<open>
  A valuation satisfies a context if every variable's value is an element of the
  interpretation of its type. The list is newest first, and a type may mention older variables.
\<close>
fun ctx_sat :: "model \<Rightarrow> (name \<Rightarrow> nat) \<Rightarrow> (fvarId \<Rightarrow> V) \<Rightarrow> (fvarId \<times> expr) list \<Rightarrow> bool" where
  "ctx_sat M \<sigma> \<rho> [] = True"
| "ctx_sat M \<sigma> \<rho> ((x, A) # \<Gamma>) = (ctx_sat M \<sigma> \<rho> \<Gamma> \<and> \<rho> x \<in> elts (interp M \<sigma> A \<rho> []))"

lemma ctx_sat_lookup:
  "ctx_sat M \<sigma> \<rho> \<Gamma> \<Longrightarrow> map_of \<Gamma> x = Some A \<Longrightarrow> \<rho> x \<in> elts (interp M \<sigma> A \<rho> [])"
  by (induction \<Gamma>) (auto split: if_splits)

end
