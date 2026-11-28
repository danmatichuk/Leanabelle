theory CIC_SRun
  imports CIC_Run CIC_SChk_Sound
begin

text \<open>
  Running the checker of \<open>CIC_SChk.thy\<close> on an imported environment. The environment and the
  declarations are those of the importer; they are converted here.
\<close>

text \<open>An expression as a closed term. Imported expressions are closed; others become a dummy.\<close>
definition the_tm :: "expr \<Rightarrow> tm" where
  "the_tm e = (case tm_of e of Some t \<Rightarrow> t | None \<Rightarrow> tSort level.Zero)"

definition senv_of :: "cenv \<Rightarrow> senv" where
  "senv_of C = \<lparr>
     s_const = (\<lambda>c. map_option (\<lambda>(ps, \<tau>). (ps, the_tm \<tau>)) (c_const C c)),
     s_defn = (\<lambda>c. map_option (\<lambda>(ps, v, h). (ps, the_tm v, h)) (c_defn C c)),
     s_rule = c_rule C,
     s_struct = c_struct C,
     s_strict = c_strict C\<rparr>"

text \<open>The recursive equation of the checker is its code equation.\<close>
declare schk.simps [code]

text \<open>With integers for \<open>nat\<close>, an equation that matches on \<open>Suc\<close> is not executable as it stands.\<close>
lemma tproj_type_code [code]:
  "tproj_type S e j n T = (case tview T of
      VPi A B \<Rightarrow> if n = 0 then Some A else tproj_type S e (Suc j) (n - 1) (bopen B (tProj S j e))
    | _ \<Rightarrow> None)"
  by (cases n) (auto split: view.splits)

text \<open>Entry points for the ML driver, by position in the list of declarations.\<close>

definition sdecl_type_ok :: "senv \<Rightarrow> decl list \<Rightarrow> integer \<Rightarrow> bool" where
  "sdecl_type_ok S ds k \<equiv> (case ds ! nat_of_integer k of
     (nm, ty, v) \<Rightarrow> s_type_ok S (the_tm ty))"

definition sdecl_value_ok :: "senv \<Rightarrow> decl list \<Rightarrow> integer \<Rightarrow> bool" where
  "sdecl_value_ok S ds k \<equiv> (case ds ! nat_of_integer k of
     (nm, ty, v) \<Rightarrow> (case v of None \<Rightarrow> True | Some v \<Rightarrow> s_value_ok S (the_tm v) (the_tm ty)))"

end
