theory CIC_Level
  imports CIC Code_Name_Literal
begin

text \<open>
  An executable, sound test for equivalence of universe levels.

  Once it is fixed which parameters are zero, every \<open>IMax\<close> is either its second argument's
  \<open>Max\<close> or zero, so a level is a maximum of \<^emph>\<open>atoms\<close>: constants and parameters plus an offset.
  Two such maxima are compared atom by atom. The test tries every choice of zero parameters.
\<close>

section \<open>Parameters and zero levels\<close>

primrec lvl_params :: "level \<Rightarrow> name list" where
  "lvl_params level.Zero = []"
| "lvl_params (level.Succ l) = lvl_params l"
| "lvl_params (level.Max l1 l2) = lvl_params l1 @ lvl_params l2"
| "lvl_params (level.IMax l1 l2) = lvl_params l1 @ lvl_params l2"
| "lvl_params (level.Param p) = [p]"

lemma set_lvl_params [simp]: "set (lvl_params l) = paramsL l"
  by (induction l) auto

text \<open>\<open>zs\<close> are the parameters that are zero; all others are positive.\<close>
definition lvl_agrees :: "(name \<Rightarrow> nat) \<Rightarrow> name list \<Rightarrow> level \<Rightarrow> bool" where
  "lvl_agrees \<sigma> zs l \<equiv> \<forall>p \<in> paramsL l. (\<sigma> p = 0) = (p \<in> set zs)"

lemma lvl_agrees_simps [simp]:
  "lvl_agrees \<sigma> zs level.Zero"
  "lvl_agrees \<sigma> zs (level.Succ l) = lvl_agrees \<sigma> zs l"
  "lvl_agrees \<sigma> zs (level.Max l1 l2) = (lvl_agrees \<sigma> zs l1 \<and> lvl_agrees \<sigma> zs l2)"
  "lvl_agrees \<sigma> zs (level.IMax l1 l2) = (lvl_agrees \<sigma> zs l1 \<and> lvl_agrees \<sigma> zs l2)"
  "lvl_agrees \<sigma> zs (level.Param p) = ((\<sigma> p = 0) = (p \<in> set zs))"
  by (auto simp: lvl_agrees_def)

primrec lvl_is_zero :: "name list \<Rightarrow> level \<Rightarrow> bool" where
  "lvl_is_zero zs level.Zero = True"
| "lvl_is_zero zs (level.Succ l) = False"
| "lvl_is_zero zs (level.Max l1 l2) = (lvl_is_zero zs l1 \<and> lvl_is_zero zs l2)"
| "lvl_is_zero zs (level.IMax l1 l2) = lvl_is_zero zs l2"
| "lvl_is_zero zs (level.Param p) = (p \<in> set zs)"

lemma lvl_is_zero_iff: "lvl_agrees \<sigma> zs l \<Longrightarrow> lvl_is_zero zs l \<longleftrightarrow> evalL \<sigma> l = 0"
  by (induction l) auto

section \<open>Maxima of atoms\<close>

text \<open>\<open>(None, c)\<close> is the constant \<open>c\<close>; \<open>(Some p, k)\<close> is the parameter \<open>p\<close> plus \<open>k\<close>.\<close>
type_synonym atom = "name option \<times> nat"

fun atom_eval :: "(name \<Rightarrow> nat) \<Rightarrow> atom \<Rightarrow> nat" where
  "atom_eval \<sigma> (None, c) = c"
| "atom_eval \<sigma> (Some p, k) = \<sigma> p + k"

definition atoms_val :: "(name \<Rightarrow> nat) \<Rightarrow> atom list \<Rightarrow> nat" where
  "atoms_val \<sigma> as \<equiv> foldr (\<lambda>a m. max (atom_eval \<sigma> a) m) as 0"

lemma atoms_val_simps [simp]:
  "atoms_val \<sigma> [] = 0"
  "atoms_val \<sigma> (a # as) = max (atom_eval \<sigma> a) (atoms_val \<sigma> as)"
  "atoms_val \<sigma> (as @ bs) = max (atoms_val \<sigma> as) (atoms_val \<sigma> bs)"
  by (induction as) (auto simp: atoms_val_def)

lemma mem_le_atoms_val: "b \<in> set bs \<Longrightarrow> atom_eval \<sigma> b \<le> atoms_val \<sigma> bs"
  by (induction bs) auto

definition atom_shift :: "atom \<Rightarrow> atom" where
  "atom_shift a \<equiv> (fst a, Suc (snd a))"

lemma atom_eval_shift [simp]: "atom_eval \<sigma> (atom_shift a) = Suc (atom_eval \<sigma> a)"
  by (cases a; cases "fst a") (auto simp: atom_shift_def)

lemma atoms_val_shift: "max (Suc 0) (atoms_val \<sigma> (map atom_shift as)) = Suc (atoms_val \<sigma> as)"
  by (induction as) auto

primrec lvl_nf :: "name list \<Rightarrow> level \<Rightarrow> atom list" where
  "lvl_nf zs level.Zero = []"
| "lvl_nf zs (level.Succ l) = (None, Suc 0) # map atom_shift (lvl_nf zs l)"
| "lvl_nf zs (level.Max l1 l2) = lvl_nf zs l1 @ lvl_nf zs l2"
| "lvl_nf zs (level.IMax l1 l2) = (if lvl_is_zero zs l2 then [] else lvl_nf zs l1 @ lvl_nf zs l2)"
| "lvl_nf zs (level.Param p) = (if p \<in> set zs then [] else [(Some p, 0)])"

lemma atoms_val_nf: "lvl_agrees \<sigma> zs l \<Longrightarrow> atoms_val \<sigma> (lvl_nf zs l) = evalL \<sigma> l"
  by (induction l) (auto simp: atoms_val_shift lvl_is_zero_iff)

text \<open>The parameters among the atoms are positive.\<close>
definition atoms_pos :: "(name \<Rightarrow> nat) \<Rightarrow> atom list \<Rightarrow> bool" where
  "atoms_pos \<sigma> as \<equiv> \<forall>p k. (Some p, k) \<in> set as \<longrightarrow> 0 < \<sigma> p"

lemma atoms_pos_nf: "lvl_agrees \<sigma> zs l \<Longrightarrow> atoms_pos \<sigma> (lvl_nf zs l)"
  by (induction l) (auto simp: atoms_pos_def atom_shift_def, blast+)

section \<open>Comparing maxima\<close>

text \<open>\<open>atom_le a b\<close>: atom \<open>a\<close> is at most atom \<open>b\<close>, when parameters are positive.\<close>
fun atom_le :: "atom \<Rightarrow> atom \<Rightarrow> bool" where
  "atom_le (None, c) (None, c') = (c \<le> c')"
| "atom_le (None, c) (Some p, k) = (c \<le> Suc k)"
| "atom_le (Some p, k) (Some q, k') = (p = q \<and> k \<le> k')"
| "atom_le (Some p, k) (None, c) = False"

lemma atom_le_sound: "atom_le a b \<Longrightarrow> (\<And>p k. b = (Some p, k) \<Longrightarrow> 0 < \<sigma> p) \<Longrightarrow> atom_eval \<sigma> a \<le> atom_eval \<sigma> b"
  by (induction a b rule: atom_le.induct) (auto simp: Suc_le_eq)

definition le_atoms :: "atom list \<Rightarrow> atom list \<Rightarrow> bool" where
  "le_atoms as bs \<equiv> list_all (\<lambda>a. a = (None, 0) \<or> list_ex (atom_le a) bs) as"

lemma le_atoms_val:
  assumes "le_atoms as bs" "atoms_pos \<sigma> bs"
  shows "atoms_val \<sigma> as \<le> atoms_val \<sigma> bs"
  using assms(1)
proof (induction as)
  case Nil
  then show ?case by simp
next
  case (Cons a as)
  from Cons have rest: "atoms_val \<sigma> as \<le> atoms_val \<sigma> bs"
    by (simp add: le_atoms_def)
  from Cons.prems have "a = (None, 0) \<or> (\<exists>b \<in> set bs. atom_le a b)"
    by (simp add: le_atoms_def list_ex_iff)
  then have "atom_eval \<sigma> a \<le> atoms_val \<sigma> bs"
  proof
    assume "a = (None, 0)"
    then show ?thesis by simp
  next
    assume "\<exists>b \<in> set bs. atom_le a b"
    then obtain b where b: "b \<in> set bs" "atom_le a b" by blast
    with assms(2) have "atom_eval \<sigma> a \<le> atom_eval \<sigma> b"
      by (intro atom_le_sound) (auto simp: atoms_pos_def)
    with mem_le_atoms_val[OF b(1), of \<sigma>] show ?thesis by simp
  qed
  with rest show ?case by simp
qed

section \<open>The test\<close>

definition equivL_dec :: "level \<Rightarrow> level \<Rightarrow> bool" where
  "equivL_dec u v \<equiv> u = v \<or>
     list_all (\<lambda>zs. le_atoms (lvl_nf zs u) (lvl_nf zs v) \<and> le_atoms (lvl_nf zs v) (lvl_nf zs u))
       (subseqs (remdups (lvl_params u @ lvl_params v)))"

lemma equivL_dec_refl [simp]: "equivL_dec u u"
  by (simp add: equivL_dec_def)

theorem equivL_dec_sound:
  assumes "equivL_dec u v"
  shows "u \<approx>\<^sub>L v"
proof (cases "u = v")
  case True
  then show ?thesis by simp
next
  case False
  let ?ps = "remdups (lvl_params u @ lvl_params v)"
  show ?thesis
    unfolding equivL_def
  proof
    fix \<sigma> :: "name \<Rightarrow> nat"
    have "{p \<in> set ?ps. \<sigma> p = 0} \<in> Pow (set ?ps)" by blast
    then obtain zs where zs: "zs \<in> set (subseqs ?ps)" "set zs = {p \<in> set ?ps. \<sigma> p = 0}"
      unfolding subseqs_powset[symmetric] by auto
    from zs(2) have ag: "lvl_agrees \<sigma> zs u" "lvl_agrees \<sigma> zs v"
      by (auto simp: lvl_agrees_def)
    from assms False zs(1)
    have le: "le_atoms (lvl_nf zs u) (lvl_nf zs v)" "le_atoms (lvl_nf zs v) (lvl_nf zs u)"
      by (auto simp: equivL_dec_def list_all_iff)
    from le_atoms_val[OF le(1) atoms_pos_nf[OF ag(2)]] le_atoms_val[OF le(2) atoms_pos_nf[OF ag(1)]]
    show "evalL \<sigma> u = evalL \<sigma> v"
      by (simp add: atoms_val_nf ag)
  qed
qed

section \<open>Examples\<close>

lemma
  "equivL_dec (level.IMax (level.Param (Name STR ''u'')) level.Zero) level.Zero"
  "equivL_dec (level.IMax (level.Param (Name STR ''u'')) (level.Succ (level.Param (Name STR ''v''))))
              (level.Max (level.Param (Name STR ''u'')) (level.Succ (level.Param (Name STR ''v''))))"
  "equivL_dec (level.Max (level.Param (Name STR ''u'')) (level.Param (Name STR ''v'')))
              (level.Max (level.Param (Name STR ''v'')) (level.Param (Name STR ''u'')))"
  "equivL_dec (level.Max (level.Param (Name STR ''u'')) (level.Param (Name STR ''u''))) (level.Param (Name STR ''u''))"
  "equivL_dec (level.Max (level.Succ (level.Param (Name STR ''u''))) (level.Succ (level.Param (Name STR ''v''))))
              (level.Succ (level.Max (level.Param (Name STR ''u'')) (level.Param (Name STR ''v''))))"
  "equivL_dec (level.IMax (level.Succ (level.Param (Name STR ''u'')))
                 (level.IMax (level.Param (Name STR ''u'')) (level.Param (Name STR ''u''))))
              (level.IMax (level.Succ (level.Param (Name STR ''u''))) (level.Param (Name STR ''u'')))"
  "equivL_dec (level.IMax (level.Param (Name STR ''u'')) (level.Param (Name STR ''v'')))
              (level.IMax (level.Param (Name STR ''u'')) (level.IMax (level.Param (Name STR ''u'')) (level.Param (Name STR ''v''))))"
  "equivL_dec (level.Max (level.Succ level.Zero) (level.Succ (level.Param (Name STR ''u''))))
              (level.Succ (level.Param (Name STR ''u'')))"
  "\<not> equivL_dec (level.IMax (level.Param (Name STR ''u'')) (level.Param (Name STR ''v'')))
                (level.Max (level.Param (Name STR ''u'')) (level.Param (Name STR ''v'')))"
  "\<not> equivL_dec (level.Param (Name STR ''u'')) (level.Param (Name STR ''v''))"
  "\<not> equivL_dec (level.Max (level.Succ level.Zero) (level.Param (Name STR ''u''))) (level.Param (Name STR ''u''))"
  by eval+

end
