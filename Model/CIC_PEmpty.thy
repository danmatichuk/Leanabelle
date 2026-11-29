theory CIC_PEmpty
  imports CIC_Model
begin

text \<open>
  The empty type in every sort: the values in the model of Lean's \<open>PEmpty\<close> and of its recursor,
  with their types. \<open>PEmpty\<close> is the empty set in every \<open>sortV u\<close> (at \<open>u = 0\<close> that is the false
  proposition); the recursor is a function on the empty set. There is no equation for the
  recursor, since there is no constructor.
\<close>

lemma empty_sortV: "0 \<in> elts (sortV u)"
proof (cases u)
  case 0
  then show ?thesis by (simp add: sortV_def Props_def)
next
  case (Suc n)
  have "0 \<in> elts (sortV 0)" by (simp add: sortV_def Props_def)
  with Suc show ?thesis using sortV_mono[of 0 u 0] by simp
qed

text \<open>The type of the recursor, with the motive at level \<open>u\<close>.\<close>
definition pemptymoT :: "nat \<Rightarrow> V" where
  "pemptymoT u = aPi 0 (\<lambda>_. sortV u)"

definition pemptyrecT :: "nat \<Rightarrow> V" where
  "pemptyrecT u = aPi (pemptymoT u) (\<lambda>mo. aPi 0 (\<lambda>t. aapp mo t))"

definition pemptyrecV :: "nat \<Rightarrow> V" where
  "pemptyrecV u = alam (pemptymoT u) (\<lambda>mo. alam 0 (\<lambda>_. 0))"

lemma pemptyrecV_mem: "pemptyrecV u \<in> elts (pemptyrecT u)"
  unfolding pemptyrecV_def pemptyrecT_def by (intro aPi_I) simp

end
