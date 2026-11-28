theory CIC_Verified
  imports CIC_Run
begin

text \<open>
  From a run of the checker to typing derivations: if no declaration in a list fails, every
  type in it is a type and every value has its declared type.
\<close>

theorem failed_decls_sound:
  assumes wb: "well_behaved (env_of C)"
    and ok: "failed_decls C ds = []"
    and mem: "(nm, ty, v) \<in> set ds"
  shows "\<exists>u. env_of C;Map.empty \<turnstile> ty : Sort u"
    and "v = Some val \<Longrightarrow> env_of C;Map.empty \<turnstile> val : ty"
proof -
  from ok mem have "decl_ok C (nm, ty, v)"
    by (auto simp: failed_decls_def filter_empty_conv)
  then have "check_type_lim C ty"
    and "case v of None \<Rightarrow> True | Some val \<Rightarrow> check_value_lim C val ty"
    by (auto simp: decl_ok_def)
  with wb show "\<exists>u. env_of C;Map.empty \<turnstile> ty : Sort u"
    and "v = Some val \<Longrightarrow> env_of C;Map.empty \<turnstile> val : ty"
    by (auto intro: check_type_lim_sound check_value_lim_sound)
qed

end
