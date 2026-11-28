theory Code_Name_Literal
  imports CIC
begin

text \<open>
  Code generation for names: a name is represented by its literal \<open>name_lit\<close>, a string of the
  target language. Nothing here concerns the logic.
\<close>

definition name_of_lit :: "String.literal \<Rightarrow> name" where
  "name_of_lit = Name"

lemma name_of_lit_name_lit [code abstype]: "name_of_lit (name_lit n) = n"
  by (simp add: name_of_lit_def)

lemma name_lit_Name_code [code abstract]: "name_lit (Name l) = l"
  by simp

lemma name_str_code [code]: "name_str n = String.explode (name_lit n)"
  by (metis name_str_Name Name_name_lit)

instantiation name :: equal
begin

definition equal_name :: "name \<Rightarrow> name \<Rightarrow> bool" where
  "equal_name n m \<longleftrightarrow> name_lit n = name_lit m"

instance by standard (simp add: equal_name_def name_eq_iff)

end

text \<open>
  A name that results from evaluation is shown as \<open>Name\<close> of its literal, not through the
  representation, which is not for use in terms.
\<close>
lemma term_of_name_code [code]:
  "Code_Evaluation.term_of (n :: name) =
     Code_Evaluation.App
       (Code_Evaluation.Const (STR ''CIC.Name'') (TYPEREP(String.literal \<Rightarrow> name)))
       (Code_Evaluation.term_of (name_lit n))"
  by (rule term_of_anything[THEN meta_eq_to_obj_eq])

end
