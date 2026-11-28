theory CIC_Run
  imports CIC_Exec "HOL-Library.Code_Target_Numeral"
begin

text \<open>
  Running the checker of \<open>CIC_Exec.thy\<close> as generated code on declarations imported from Lean.
  Natural numbers are target-language integers (\<open>Code_Target_Numeral\<close>); nothing else about
  the code generator setup is changed.
\<close>

text \<open>
  With integers for \<open>nat\<close>, equations that match on \<open>Suc\<close> are not executable as they stand.
\<close>
lemma proj_type_code [code]:
  "proj_type S e j n T = (case T of
      ForallE A B \<Rightarrow> if n = 0 then Some A else proj_type S e (Suc j) (n - 1) (inst0 B (Proj S j e))
    | _ \<Rightarrow> None)"
  by (cases n; cases T) simp_all

lemma lit_unfold_code [code]:
  "lit_unfold (literal.Nat n) =
     (if n = 0 then Const ''Nat.zero'' []
      else App (Const ''Nat.succ'' []) (Lit (literal.Nat (n - 1))))"
  "lit_unfold (literal.String s) =
     App (Const ''String.ofList'' [])
       (foldr (\<lambda>c l. App (App (App (Const ''List.cons'' [level.Zero]) (Const ''Char'' []))
                        (App (Const ''Char.ofNat'' []) (Lit (literal.Nat (of_char c))))) l)
          s (App (Const ''List.nil'' [level.Zero]) (Const ''Char'' [])))"
  by (cases n) simp_all

text \<open>
  Entry points for the generated code. A declaration is a name, a type and possibly a value;
  fuel and position are of type \<open>integer\<close> so that ML can call the code directly.
\<close>
type_synonym decl = "name \<times> expr \<times> expr option"

definition decl_type_ok :: "cenv \<Rightarrow> decl list \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> bool" where
  "decl_type_ok C ds n k \<equiv> (case ds ! nat_of_integer k of
     (nm, ty, v) \<Rightarrow> check_type C (nat_of_integer n) ty)"

definition decl_value_ok :: "cenv \<Rightarrow> decl list \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> bool" where
  "decl_value_ok C ds n k \<equiv> (case ds ! nat_of_integer k of
     (nm, ty, v) \<Rightarrow> (case v of None \<Rightarrow> True | Some v \<Rightarrow> check_value C (nat_of_integer n) v ty))"

text \<open>The names of the declarations that do not check.\<close>
definition failed_decls :: "cenv \<Rightarrow> decl list \<Rightarrow> nat \<Rightarrow> name list" where
  "failed_decls C ds n \<equiv> map fst (filter (\<lambda>(nm, ty, v).
     \<not> (check_type C n ty \<and> (case v of None \<Rightarrow> True | Some v \<Rightarrow> check_value C n v ty))) ds)"

ML_file \<open>lean_exec_import.ML\<close>

end
