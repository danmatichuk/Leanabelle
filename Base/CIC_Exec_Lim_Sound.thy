theory CIC_Exec_Lim_Sound
  imports CIC_Exec_Sound CIC_Exec_Fix_Infer CIC_Exec_Fix_Defeq
begin

text \<open>Soundness of the checker without fuel: a success is a success with some fuel.\<close>

theorem check_type_lim_sound:
  assumes "well_behaved (env_of C)" "check_type_lim C ty"
  shows "\<exists>u. env_of C;Map.empty \<turnstile> ty : Sort u"
proof -
  from assms(2) obtain n where "check_type C n ty"
    by (auto simp: check_type_lim_def check_type_def k_isort_lim_iff)
  with assms(1) show ?thesis by (rule check_type_sound)
qed

theorem check_value_lim_sound:
  assumes "well_behaved (env_of C)" "check_value_lim C v ty"
  shows "env_of C;Map.empty \<turnstile> v : ty"
proof -
  from assms(2) obtain n where "check_value C n v ty"
    unfolding check_value_lim_def check_value_def by (blast dest: check_expr_lim_fuel)
  with assms(1) show ?thesis by (rule check_value_sound)
qed

end
