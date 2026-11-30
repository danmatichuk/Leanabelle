theory CIC_Import
  imports CIC_Level "HOL-Library.Code_Target_Numeral" Code_Name_Literal
begin

text \<open>
  Environments and declarations as they are read from Lean (\<open>lean_exec_import.ML\<close>), and the
  code generator setup that running a checker on them needs. Natural numbers are
  target-language integers (\<open>Code_Target_Numeral\<close>).
\<close>

section \<open>Environments as read from Lean\<close>

text \<open>
  \<^item> \<open>c_const\<close>: universe parameters and type of each constant;
  \<^item> \<open>c_defn\<close>: definitions that unfold: universe parameters, value, and the height used to
    decide which side of an equation to unfold first;
  \<^item> \<open>c_rule\<close>: for a recursor \<open>r\<close> and a constructor \<open>k\<close>, the computation rule
    \<open>(ps, n, lhs, rhs)\<close> followed by the number of indices of \<open>r\<close> and the number of
    parameters of \<open>k\<close>, which say how the pattern variables are laid out;
  \<^item> \<open>c_struct\<close>, \<open>c_strict\<close>: as \<open>structs\<close> and \<open>strict\<close> in \<open>env\<close>;
  \<^item> \<open>c_krec\<close>: for a recursor with the K-rule its inductive type, that type's constructor and
    the number of parameters.
\<close>
record cenv =
  c_const :: "name \<rightharpoonup> name list \<times> expr"
  c_defn :: "name \<rightharpoonup> name list \<times> expr \<times> nat"
  c_rule :: "name \<times> name \<rightharpoonup> name list \<times> nat \<times> expr \<times> expr \<times> nat \<times> nat"
  c_struct :: "name \<rightharpoonup> name \<times> nat \<times> nat"
  c_strict :: "name \<rightharpoonup> nat"
  c_krec :: "name \<rightharpoonup> name \<times> name \<times> nat"

text \<open>A declaration is a name, a type and possibly a value.\<close>
type_synonym decl = "name \<times> expr \<times> expr option"

section \<open>Equations for integers as natural numbers\<close>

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
     (if n = 0 then Const (Name STR ''Nat.zero'') []
      else App (Const (Name STR ''Nat.succ'') []) (Lit (literal.Nat (n - 1))))"
  "lit_unfold (literal.String s) =
     App (Const (Name STR ''String.ofList'') [])
       (foldr (\<lambda>c l. App (App (App (Const (Name STR ''List.cons'') [level.Zero]) (Const (Name STR ''Char'') []))
                        (App (Const (Name STR ''Char.ofNat'') []) (Lit (literal.Nat (of_char c))))) l)
          s (App (Const (Name STR ''List.nil'') [level.Zero]) (Const (Name STR ''Char'') [])))"
  by (cases n) simp_all

section \<open>Hashes of expressions\<close>

text \<open>Any function will do.\<close>

primrec hash_expr :: "expr \<Rightarrow> integer" where
  "hash_expr (BVar i) = 1 + integer_of_nat i"
| "hash_expr (FVar x) = 2 + 7 * integer_of_nat x"
| "hash_expr (Sort l) = 3"
| "hash_expr (Const c us) =
     5 + fold (\<lambda>ch h. (h * 31 + integer_of_nat (of_char ch)) mod 1000003)
           (String.explode (name_lit c)) 7"
| "hash_expr (App f a) = (hash_expr f * 31 + hash_expr a * 17 + 11) mod 1000003"
| "hash_expr (Lam A b) = (hash_expr A * 37 + hash_expr b * 19 + 13) mod 1000003"
| "hash_expr (ForallE A b) = (hash_expr A * 41 + hash_expr b * 23 + 17) mod 1000003"
| "hash_expr (LetE A v b nd) =
     (hash_expr A * 43 + hash_expr v * 29 + hash_expr b * 3 + 19) mod 1000003"
| "hash_expr (Lit l) = 23"
| "hash_expr (Proj S i e) = (hash_expr e * 47 + integer_of_nat i + 29) mod 1000003"

ML_file \<open>lean_exec_import.ML\<close>

end
