theory CIC_Exec_Sound
  imports CIC_Exec_Defeq
begin

text \<open>Soundness of the checker, for environments in which the assumed metatheory holds.\<close>

lemma chk_fuel_sound:
  assumes "well_behaved (env_of C)" "whnf_sound (env_of C) W"
  shows "chk_sound (env_of C) (chk_fuel n C W)"
proof (induction n)
  case 0
  show ?case by (simp add: chk_sound_def)
next
  case (Suc n)
  from assms Suc show ?case
    unfolding chk_fuel.simps Let_def
    by (subst chk_sound_def) 
       (auto intro: infer_step_sound isort_step_sound defeq_step_sound whnf_step_sound)
qed

lemma checker_sound: 
  "well_behaved (env_of C) \<Longrightarrow> chk_sound (env_of C) (checker C n)"
  unfolding checker_def by (rule chk_fuel_sound[OF _ whnf_fuel_sound])

theorem check_type_sound:
  assumes "well_behaved (env_of C)" "check_type C n ty"
  shows "\<exists>u. env_of C;Map.empty \<turnstile> ty : Sort u"
  using assms(2) chk_sound_isort[OF checker_sound[OF assms(1)], of n "[]" ty]
  by (auto simp: check_type_def)

theorem check_value_sound:
  assumes "well_behaved (env_of C)" "check_value C n v ty"
  shows "env_of C;Map.empty \<turnstile> v : ty"
  using check_expr_sound[OF assms(1) checker_sound[OF assms(1)], of n "[]" v ty] assms(2)
  by (simp add: check_value_def)

end
