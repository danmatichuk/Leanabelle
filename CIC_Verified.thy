theory CIC_Verified
  imports CIC_Run CIC_Exec_Sound
begin

text \<open>
  From a run of the checker to typing derivations: if no declaration in a list fails, every
  type in it is a type and every value has its declared type.
\<close>

theorem failed_decls_sound:
  assumes wb: "well_behaved (env_of C)"
    and ok: "failed_decls C ds n = []"
    and mem: "(nm, ty, v) \<in> set ds"
  shows "\<exists>u. env_of C;Map.empty \<turnstile> ty : Sort u"
    and "v = Some val \<Longrightarrow> env_of C;Map.empty \<turnstile> val : ty"
proof -
  from ok mem have "check_type C n ty" 
    and "case v of None \<Rightarrow> True | Some val \<Rightarrow> check_value C n val ty"
    by (auto simp: failed_decls_def filter_empty_conv)
  with wb show "\<exists>u. env_of C;Map.empty \<turnstile> ty : Sort u"
    and "v = Some val \<Longrightarrow> env_of C;Map.empty \<turnstile> val : ty"
    by (auto intro: check_type_sound check_value_sound)
qed

end
