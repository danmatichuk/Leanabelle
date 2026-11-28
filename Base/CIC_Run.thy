theory CIC_Run
  imports CIC_Exec_Lim_Sound "HOL-Library.Code_Target_Numeral" Code_Name_Literal
begin

text \<open>
  Running the checker as generated code on declarations imported from Lean. Everything here is
  code generator setup; the definitions of the checker are not changed.

  \<^item> Natural numbers are target-language integers (\<open>Code_Target_Numeral\<close>).
  \<^item> The code runs the fuel-free functions of \<open>CIC_Exec_Lim.thy\<close> by their recursive equations.
  \<^item> Results of inference, normalisation and equality tests are cached.
\<close>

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

section \<open>Caching\<close>

text \<open>
  \<open>memo t h f k\<close> is \<open>f k\<close>. In the generated code the table \<open>t\<close> is a hash table, \<open>h\<close> is the
  hash of the key \<open>k\<close>, and \<open>f\<close> is only called for a key that is not in the table yet. This is
  the one piece of hand-written code that the results depend on (\<open>Memo\<close> below); it is correct
  as long as a table is only ever used with one function.

  To guarantee that, the tables are not global: \<open>new_tabs\<close> makes a fresh set for each check of
  a type or value, and the functions below receive them as an argument.
\<close>
datatype ('k, 'v) memo_tab = Memo_Tab

definition memo :: "('k, 'v) memo_tab \<Rightarrow> integer \<Rightarrow> ('k \<Rightarrow> 'v) \<Rightarrow> 'k \<Rightarrow> 'v" where
  "memo t h f k = f k"

datatype memo_tabs = Memo_Tabs
  (t_core: "(expr, expr option) memo_tab")
  (t_full: "(expr, expr option) memo_tab")
  (t_infer: "(lctx \<times> expr, expr option) memo_tab")
  (t_isort: "(lctx \<times> expr, level option) memo_tab")
  (t_defeq: "(lctx \<times> expr \<times> expr, bool) memo_tab")
  (t_whnf: "(lctx \<times> expr, expr option) memo_tab")

definition new_tabs :: "unit \<Rightarrow> memo_tabs" where
  "new_tabs u = Memo_Tabs Memo_Tab Memo_Tab Memo_Tab Memo_Tab Memo_Tab Memo_Tab"

code_printing
  code_module Memo \<rightharpoonup> (SML) \<open>
structure Memo =
struct
  val size = 65536;
  type ('k, 'v) tab = ('k * 'v) list array;
  fun new () : ('k, 'v) tab = Array.array (size, []);
  fun memo (tab: (''k, 'v) tab) (h: IntInf.int) (f: ''k -> 'v) (k: ''k) : 'v =
    let
      val i = IntInf.toInt (IntInf.mod (h, IntInf.fromInt size));
      fun find [] = NONE
        | find ((k', v) :: rest) = if k' = k then SOME v else find rest;
    in
      (case find (Array.sub (tab, i)) of
        SOME v => v
      | NONE =>
          let
            val v = f k;
            val _ = Array.update (tab, i, (k, v) :: Array.sub (tab, i));
          in v end)
    end;
end;
\<close>
| type_constructor memo_tab \<rightharpoonup> (SML) "(_, _) Memo.tab"
| constant Memo_Tab \<rightharpoonup> (SML) "(Memo.new ())"
| constant memo \<rightharpoonup> (SML) "Memo.memo"

text \<open>Hashes; any function will do.\<close>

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

definition hash_ctx :: "lctx \<Rightarrow> integer" where
  "hash_ctx \<Gamma> \<equiv> (case \<Gamma> of [] \<Rightarrow> 0 | (x, A) # _ \<Rightarrow> integer_of_nat x + 1)"

section \<open>The cached functions\<close>

text \<open>The fuel-free functions with tables as an extra argument, which they ignore.\<close>

definition w_core_m :: "memo_tabs \<Rightarrow> cenv \<Rightarrow> expr \<Rightarrow> expr option" where
  "w_core_m T C = w_core_lim C"

definition w_full_m :: "memo_tabs \<Rightarrow> cenv \<Rightarrow> expr \<Rightarrow> expr option" where
  "w_full_m T C = w_full_lim C"

definition k_infer_m :: "memo_tabs \<Rightarrow> cenv \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> expr option" where
  "k_infer_m T C = k_infer_lim C"

definition k_isort_m :: "memo_tabs \<Rightarrow> cenv \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> level option" where
  "k_isort_m T C = k_isort_lim C"

definition k_defeq_m :: "memo_tabs \<Rightarrow> cenv \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" where
  "k_defeq_m T C = k_defeq_lim C"

definition k_whnf_m :: "memo_tabs \<Rightarrow> cenv \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> expr option" where
  "k_whnf_m T C = k_whnf_lim C"

definition W_m :: "memo_tabs \<Rightarrow> cenv \<Rightarrow> whnf_funs" where
  "W_m T C = \<lparr>w_core = w_core_m T C, w_full = w_full_m T C\<rparr>"

definition K_m :: "memo_tabs \<Rightarrow> cenv \<Rightarrow> chk_funs" where
  "K_m T C = \<lparr>k_infer = k_infer_m T C, k_isort = k_isort_m T C, k_defeq = k_defeq_m T C,
     k_whnf = k_whnf_m T C\<rparr>"

lemma W_m_eq: "W_m T C = W_lim C"
  by (simp add: W_m_def W_lim_def w_core_m_def w_full_m_def)

lemma K_m_eq: "K_m T C = K_lim C"
  by (simp add: K_m_def K_lim_def k_infer_m_def k_isort_m_def k_defeq_m_def k_whnf_m_def)

lemma w_core_m_code [code]:
  "w_core_m T C e = memo (t_core T) (hash_expr e) (w_core_step C (W_m T C)) e"
  by (simp add: memo_def w_core_m_def W_m_eq w_core_lim_unfold)

lemma w_full_m_code [code]:
  "w_full_m T C e = memo (t_full T) (hash_expr e) (w_full_step C (W_m T C)) e"
  by (simp add: memo_def w_full_m_def W_m_eq w_full_lim_unfold)

lemma k_infer_m_code [code]:
  "k_infer_m T C \<Gamma> e = memo (t_infer T) (hash_ctx \<Gamma> + hash_expr e)
     (\<lambda>(\<Gamma>, e). infer_step C (W_m T C) (K_m T C) \<Gamma> e) (\<Gamma>, e)"
  by (simp add: memo_def k_infer_m_def W_m_eq K_m_eq k_infer_lim_unfold)

lemma k_isort_m_code [code]:
  "k_isort_m T C \<Gamma> e = memo (t_isort T) (hash_ctx \<Gamma> + hash_expr e)
     (\<lambda>(\<Gamma>, e). isort_step C (W_m T C) (K_m T C) \<Gamma> e) (\<Gamma>, e)"
  by (simp add: memo_def k_isort_m_def W_m_eq K_m_eq k_isort_lim_unfold)

lemma k_defeq_m_code [code]:
  "k_defeq_m T C \<Gamma> a b = memo (t_defeq T) (hash_ctx \<Gamma> + hash_expr a * 3 + hash_expr b)
     (\<lambda>(\<Gamma>, a, b). defeq_step C (W_m T C) (K_m T C) \<Gamma> a b) (\<Gamma>, a, b)"
  by (simp add: memo_def k_defeq_m_def W_m_eq K_m_eq k_defeq_lim_unfold)

lemma k_whnf_m_code [code]:
  "k_whnf_m T C \<Gamma> e = memo (t_whnf T) (hash_ctx \<Gamma> + hash_expr e)
     (\<lambda>(\<Gamma>, e). whnf_step C (W_m T C) (K_m T C) \<Gamma> e) (\<Gamma>, e)"
  by (simp add: memo_def k_whnf_m_def W_m_eq K_m_eq k_whnf_lim_unfold)

text \<open>Each check starts with fresh tables.\<close>

lemma check_type_lim_code [code]:
  "check_type_lim C ty = (k_isort_m (new_tabs ()) C [] ty \<noteq> None)"
  by (simp add: check_type_lim_def k_isort_m_def)

lemma check_value_lim_code [code]:
  "check_value_lim C v ty = check_expr (K_m (new_tabs ()) C) [] v ty"
  by (simp add: check_value_lim_def K_m_eq)

section \<open>Declarations\<close>

text \<open>A declaration is a name, a type and possibly a value.\<close>
type_synonym decl = "name \<times> expr \<times> expr option"

definition decl_ok :: "cenv \<Rightarrow> decl \<Rightarrow> bool" where
  "decl_ok C d \<equiv> (case d of (nm, ty, v) \<Rightarrow>
     check_type_lim C ty \<and> (case v of None \<Rightarrow> True | Some v \<Rightarrow> check_value_lim C v ty))"

text \<open>The names of the declarations that do not check.\<close>
definition failed_decls :: "cenv \<Rightarrow> decl list \<Rightarrow> name list" where
  "failed_decls C ds \<equiv> map fst (filter (\<lambda>d. \<not> decl_ok C d) ds)"

text \<open>Entry points for the ML driver, by position in the list.\<close>

definition decl_type_ok :: "cenv \<Rightarrow> decl list \<Rightarrow> integer \<Rightarrow> bool" where
  "decl_type_ok C ds k \<equiv> (case ds ! nat_of_integer k of (nm, ty, v) \<Rightarrow> check_type_lim C ty)"

definition decl_value_ok :: "cenv \<Rightarrow> decl list \<Rightarrow> integer \<Rightarrow> bool" where
  "decl_value_ok C ds k \<equiv> (case ds ! nat_of_integer k of
     (nm, ty, v) \<Rightarrow> (case v of None \<Rightarrow> True | Some v \<Rightarrow> check_value_lim C v ty))"

ML_file \<open>lean_exec_import.ML\<close>

end
