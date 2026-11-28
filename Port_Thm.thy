theory Port_Thm
  imports Test_Port CIC_Port
begin

text \<open>
  The first ported result: commutativity of the addition that \<open>lean/Port.lean\<close> defines with
  \<open>Nat.rec\<close>, obtained from the Lean proof by running the checker.
\<close>

definition port_ds :: "ddecl list" where
  "port_ds = map (ddecl_of Port) (drop 7 Port_decls)"

definition "port_env = foldl ext1 base_senv port_ds"
definition "port_model = foldl add1 base_model port_ds"

text \<open>The one step that is computed: the eight declarations check, in order.\<close>
lemma port_ok: "ok_all base_senv port_ds"
  by eval

text \<open>A control: with the proof of another theorem in place of the last one, the check fails.\<close>
lemma "\<not> ok_all base_senv (butlast port_ds @
    [case last port_ds of (c, ps, ty, v, h) \<Rightarrow> (c, ps, ty, the_tm Port_val11, h)])"
  by eval

lemma port_inv: "inv port_model port_env"
  unfolding port_model_def port_env_def using port_ok by (rule inv_port)

section \<open>What the declarations mean in the model\<close>

lemma comm_const: "s_const port_env ''myadd_comm'' = Some ([], the_tm Port_ty14)"
  by eval

lemma myadd_defn:
  "map_option (\<lambda>(ps, v, h). (ps, v)) (s_defn port_env ''myadd'') = Some ([], the_tm Port_val7)"
  by eval

abbreviation "MyaddV \<equiv> m_const port_model ''myadd'' []"

lemma bvals:
  "m_const port_model ''Nat'' [] = \<omega>" "m_const port_model ''Nat.succ'' [] = succV"
  "m_const port_model ''Nat.rec'' [u] = natrecV u" "m_const port_model ''Eq'' [u] = eqV u"
  using inv_base_vals[OF port_inv] by (simp_all add: base_vals_def)

text \<open>The value of \<open>myadd\<close> is the value of its body.\<close>
lemma myaddV:
  "MyaddV = alam \<omega> (\<lambda>n. alam \<omega> (\<lambda>m.
     aapp (aapp (aapp (aapp (natrecV (Suc 0)) (alam \<omega> (\<lambda>_. \<omega>))) n)
       (alam \<omega> (\<lambda>k. alam \<omega> (\<lambda>r. aapp succV r)))) m))"
proof -
  from myadd_defn obtain h where "s_defn port_env ''myadd'' = Some ([], the_tm Port_val7, h)"
    by (auto split: prod.splits)
  from inv_defn[OF port_inv this, of "\<lambda>_. 0" "\<lambda>_. 0"] show ?thesis
    by (simp add: sem_rep Rep_the_tm Port_val7_def bvals)
qed

text \<open>The same function in HOL.\<close>
definition myadd :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "myadd n m = rec_nat n (\<lambda>_ r. Suc r) m"

lemma myadd_app: "aapp (aapp MyaddV (ord_of_nat a)) (ord_of_nat b) = ord_of_nat (myadd a b)"
proof -
  let ?mo = "alam \<omega> (\<lambda>_. \<omega>)" and ?s = "alam \<omega> (\<lambda>k::V. alam \<omega> (\<lambda>r. aapp succV r))"
  have mo: "?mo \<in> elts (aPi \<omega> (\<lambda>_. sortV (Suc 0)))"
    by (intro aPi_I) (simp add: sortV_def U_omega)
  have s1: "alam \<omega> (\<lambda>r. aapp succV r) \<in> elts (aPi \<omega> (\<lambda>_. \<omega>))"
    by (rule aPi_I) (auto elim!: omegaE simp del: ord_of_nat.simps)
  have s: "?s \<in> elts (aPi \<omega> (\<lambda>n. aPi (aapp ?mo n) (\<lambda>_. aapp ?mo (aapp succV n))))"
  proof (rule aPi_I)
    fix k assume k: "k \<in> elts \<omega>"
    then have "aapp succV k \<in> elts \<omega>" by (auto elim!: omegaE simp del: ord_of_nat.simps)
    with k s1 show "alam \<omega> (\<lambda>r. aapp succV r) \<in> elts (aPi (aapp ?mo k) (\<lambda>_. aapp ?mo (aapp succV k)))"
      by simp
  qed
  have rec: "nrec (ord_of_nat a) ?s (ord_of_nat b) = ord_of_nat (myadd a b)"
  proof (induction b)
    case 0
    show ?case by (simp add: myadd_def del: ord_of_nat.simps)
  next
    case (Suc b)
    then show ?case by (simp add: myadd_def del: ord_of_nat.simps)
  qed
  have z: "ord_of_nat a \<in> elts (aapp ?mo 0)"
    using ord_in_omega[of 0] by simp
  from natrecV_app[OF mo z s ord_in_omega[of b]] rec show ?thesis
    by (simp add: myaddV del: ord_of_nat.simps)
qed

section \<open>The ported theorem\<close>

theorem myadd_comm: "myadd n m = myadd m n"
proof -
  have nb: "''myadd_comm'' \<notin> base_names" by (simp add: base_names_def)
  from inv_const[OF port_inv comm_const nb, of "\<lambda>_. 0" "\<lambda>_. 0"]
  have "m_const port_model ''myadd_comm'' [] \<in> elts (aPi \<omega> (\<lambda>x. aPi \<omega> (\<lambda>y.
      aapp (aapp (aapp (eqV (Suc 0)) \<omega>) (aapp (aapp MyaddV x) y)) (aapp (aapp MyaddV y) x))))"
    by (simp add: sem_rep Rep_the_tm Port_ty14_def bvals)
  from aPi_D[OF aPi_D[OF this ord_in_omega[of n]] ord_in_omega[of m]]
  have "aapp (aapp (m_const port_model ''myadd_comm'' []) (ord_of_nat n)) (ord_of_nat m)
      \<in> elts (aapp (aapp (aapp (eqV (Suc 0)) \<omega>) (ord_of_nat (myadd n m))) (ord_of_nat (myadd m n)))"
    by (simp add: myadd_app)
  moreover have "\<omega> \<in> elts (sortV (Suc 0))" by (simp add: sortV_def U_omega)
  ultimately have "ord_of_nat (myadd n m) = ord_of_nat (myadd m n)"
    by (simp add: eqV_app split: if_splits)
  then show ?thesis by simp
qed

end
