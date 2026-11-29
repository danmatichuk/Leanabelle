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
     s_struct = c_struct C, s_natop = Map.empty, s_rule = Map.empty\<rparr>"

subsection \<open>Caching\<close>

text \<open>
  Answers to requests are cached, as in \<open>CIC_Run\<close>: \<open>smemo t h f k\<close> is \<open>f k\<close>, and in the
  generated code \<open>t\<close> is a hash table that grows (\<open>SMemo\<close> below), \<open>h\<close> the hash of the key, and
  \<open>f\<close> is only called for a key that is not in the table yet. Each call of \<open>schk\<close> from outside
  makes a fresh table, which its recursive calls share (\<open>schk_m\<close>); so a table is only ever
  used with one function and one environment.
\<close>
datatype ('k, 'v) smemo_tab = SMemo_Tab

definition smemo :: "('k, 'v) smemo_tab \<Rightarrow> integer \<Rightarrow> ('k \<Rightarrow> 'v) \<Rightarrow> 'k \<Rightarrow> 'v" where
  "smemo t h f k = f k"

definition new_stab :: "unit \<Rightarrow> (req, resp option) smemo_tab" where
  "new_stab u = SMemo_Tab"

code_printing
  code_module SMemo \<rightharpoonup> (SML) \<open>
structure SMemo =
struct
  (*one-element arrays as mutable cells: the buckets, and the number of entries*)
  type ('k, 'v) tab = {arr: (IntInf.int * 'k * 'v) list array array, count: int array};
  fun new () : ('k, 'v) tab =
    {arr = Array.array (1, Array.array (64, [])), count = Array.array (1, 0)};
  fun slot n h = IntInf.toInt (IntInf.mod (h, IntInf.fromInt n));
  fun grow ({arr, ...}: ('k, 'v) tab) =
    let
      val old = Array.sub (arr, 0);
      val n = 4 * Array.length old;
      val a = Array.array (n, []);
      fun put (e as (h, _, _)) = let val i = slot n h in Array.update (a, i, e :: Array.sub (a, i)) end;
    in Array.app (List.app put) old; Array.update (arr, 0, a) end;
  fun memo (tab as {arr, count}: (''k, 'v) tab) (h: IntInf.int) (f: ''k -> 'v) (k: ''k) : 'v =
    let
      fun find [] = NONE
        | find ((h', k', v) :: rest) = if h' = h andalso k' = k then SOME v else find rest;
      fun bucket () = let val a = Array.sub (arr, 0) in (a, slot (Array.length a) h) end;
    in
      (case find (let val (a, i) = bucket () in Array.sub (a, i) end) of
        SOME v => v
      | NONE =>
          let
            val v = f k;
            val c = Array.sub (count, 0);
            val _ = if c >= 2 * Array.length (Array.sub (arr, 0)) then grow tab else ();
            val (a, i) = bucket ();
            val _ = Array.update (a, i, (h, k, v) :: Array.sub (a, i));
            val _ = Array.update (count, 0, c + 1);
          in v end)
    end;
end;
\<close>
| type_constructor smemo_tab \<rightharpoonup> (SML) "(_, _) SMemo.tab"
| constant SMemo_Tab \<rightharpoonup> (SML) "(SMemo.new ())"
| constant smemo \<rightharpoonup> (SML) "SMemo.memo"

text \<open>Hashes; any function will do. Unlike \<open>hash_expr\<close>, literals are told apart by their value.\<close>

definition hash_name :: "name \<Rightarrow> integer" where
  "hash_name c = fold (\<lambda>ch h. (h * 31 + integer_of_nat (of_char ch)) mod 1000003)
     (String.explode (name_lit c)) 7"

text \<open>
  The hash of a term looks at its top levels only (\<open>hash_depth\<close>): a request is hashed once for
  every lookup, and a hash of the whole term would make that as costly as the term is large.
\<close>
fun hash_sexpr :: "nat \<Rightarrow> expr \<Rightarrow> integer" where
  "hash_sexpr 0 e = 0"
| "hash_sexpr (Suc d) (BVar i) = 1 + integer_of_nat i"
| "hash_sexpr (Suc d) (FVar x) = 2 + 7 * integer_of_nat x"
| "hash_sexpr (Suc d) (Sort l) = 3"
| "hash_sexpr (Suc d) (Const c us) = 5 + hash_name c"
| "hash_sexpr (Suc d) (App f a) = (hash_sexpr d f * 31 + hash_sexpr d a * 17 + 11) mod 1000003"
| "hash_sexpr (Suc d) (Lam A b) = (hash_sexpr d A * 37 + hash_sexpr d b * 19 + 13) mod 1000003"
| "hash_sexpr (Suc d) (ForallE A b) = (hash_sexpr d A * 41 + hash_sexpr d b * 23 + 17) mod 1000003"
| "hash_sexpr (Suc d) (LetE A v b nd) =
     (hash_sexpr d A * 43 + hash_sexpr d v * 29 + hash_sexpr d b * 3 + 19) mod 1000003"
| "hash_sexpr (Suc d) (Lit l) = (case l of
     literal.Nat n \<Rightarrow> (integer_of_nat n * 13 + 23) mod 1000003
   | literal.String s \<Rightarrow> 27 + fold (\<lambda>ch h. (h * 31 + integer_of_nat (of_char ch)) mod 1000003) s 7)"
| "hash_sexpr (Suc d) (Proj S i e) = (hash_sexpr d e * 47 + integer_of_nat i + 29) mod 1000003"

definition hash_depth :: nat where "hash_depth = 8"

lemma hash_sexpr_code [code]:
  "hash_sexpr d e = (if d = 0 then 0 else (case e of
      BVar i \<Rightarrow> 1 + integer_of_nat i
    | FVar x \<Rightarrow> 2 + 7 * integer_of_nat x
    | Sort l \<Rightarrow> 3
    | Const c us \<Rightarrow> 5 + hash_name c
    | App f a \<Rightarrow> (hash_sexpr (d - 1) f * 31 + hash_sexpr (d - 1) a * 17 + 11) mod 1000003
    | Lam A b \<Rightarrow> (hash_sexpr (d - 1) A * 37 + hash_sexpr (d - 1) b * 19 + 13) mod 1000003
    | ForallE A b \<Rightarrow> (hash_sexpr (d - 1) A * 41 + hash_sexpr (d - 1) b * 23 + 17) mod 1000003
    | LetE A v b nd \<Rightarrow>
        (hash_sexpr (d - 1) A * 43 + hash_sexpr (d - 1) v * 29 + hash_sexpr (d - 1) b * 3 + 19) mod 1000003
    | Lit l \<Rightarrow> (case l of
        literal.Nat n \<Rightarrow> (integer_of_nat n * 13 + 23) mod 1000003
      | literal.String s \<Rightarrow> 27 + fold (\<lambda>ch h. (h * 31 + integer_of_nat (of_char ch)) mod 1000003) s 7)
    | Proj S i e \<Rightarrow> (hash_sexpr (d - 1) e * 47 + integer_of_nat i + 29) mod 1000003))"
  by (cases d; cases e) simp_all

lift_definition hash_tm :: "tm \<Rightarrow> integer" is "hash_sexpr hash_depth" .

definition hash_tctx :: "tctx \<Rightarrow> integer" where
  "hash_tctx \<Gamma> = (case \<Gamma> of [] \<Rightarrow> 0 | (x, A) # _ \<Rightarrow> integer_of_nat x + 1)"

fun hash_req :: "req \<Rightarrow> integer" where
  "hash_req (RInfer \<Gamma> t) = hash_tctx \<Gamma> + hash_tm t * 3"
| "hash_req (RSort \<Gamma> t) = hash_tctx \<Gamma> + hash_tm t * 3 + 1"
| "hash_req (RDefeq \<Gamma> a b) = hash_tctx \<Gamma> + hash_tm a * 5 + hash_tm b * 7 + 2"
| "hash_req (RWhnf d \<Gamma> t) = hash_tctx \<Gamma> + hash_tm t * 11 + (if d then 3 else 4)"
| "hash_req (RNat \<Gamma> t) = hash_tctx \<Gamma> + hash_tm t * 13 + 5"

text \<open>The checker with a table, which it ignores.\<close>
definition schk_m :: "(req, resp option) smemo_tab \<Rightarrow> senv \<Rightarrow> req \<Rightarrow> resp option" where
  "schk_m T C = schk C"

lemma schk_m_code [code]: "schk_m T C r = smemo T (hash_req r) (s_step C (schk_m T C)) r"
  unfolding smemo_def schk_m_def by (rule schk.simps)

lemma schk_code [code]: "schk C r = schk_m (new_stab ()) C r"
  by (simp add: schk_m_def)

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
