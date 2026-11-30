theory CIC_SRun
  imports CIC_Import CIC_SChk_Sound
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
  Answers to requests are cached: \<open>smemo t h f k\<close> is \<open>f k\<close>, and in the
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
  (*one-element arrays as mutable cells: the buckets, and the number of entries. An entry holds
    the hash, the keys it was found with (the first is the one it was made for), and the value.*)
  type ('k, 'v) tab = {arr: (IntInf.int * 'k list array * 'v) list array array, count: int array};
  (*the comparison of keys in memo_by, by kind of request (RInfer, RSort, RDefeq, RWhnf, RNat): 0 by
    their parts and then by their structure, 1 by their parts only; set by the loader
    (lean_memo_pointer)*)
  val modes = Array.array (5, 0);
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
  fun bucket ({arr, ...}: ('k, 'v) tab) h =
    let val a = Array.sub (arr, 0) in Array.sub (a, slot (Array.length a) h) end;
  fun add (tab as {arr, count}: ('k, 'v) tab) h k v =
    let
      val c = Array.sub (count, 0);
      val _ = if c >= 2 * Array.length (Array.sub (arr, 0)) then grow tab else ();
      val a = Array.sub (arr, 0);
      val i = slot (Array.length a) h;
    in Array.update (a, i, (h, Array.array (1, [k]), v) :: Array.sub (a, i)); Array.update (count, 0, c + 1) end;
  (*keys compared by their structure*)
  fun memo (tab: (''k, 'v) tab) (h: IntInf.int) (f: ''k -> 'v) (k: ''k) : 'v =
    let
      fun find [] = NONE
        | find ((h', ks, v) :: rest) = if h' = h andalso hd (Array.sub (ks, 0)) = k then SOME v else find rest;
    in
      (case find (bucket tab h) of
        SOME v => v
      | NONE => let val v = f k in add tab h k v; v end)
    end;
  (*Keys compared in two stages: first by their parts (key: a kind, numbers, and terms compared
    as objects in memory), with every key an entry was found with; then by their structure, and
    a key found so is added to the entry, up to max_keys of them. With modes of the
    kind set to 1, by their parts only.*)
  val max_keys = 8;
  fun same_parts (k1, (is1, ts1)) (k2, (is2, ts2)) =
    k1 = k2 andalso is1 = is2 andalso length ts1 = length ts2 andalso
    ListPair.all (fn (a, b) => PolyML.pointerEq (a, b)) (ts1, ts2);
  fun memo_by key (tab: (''k, 'v) tab) (h: IntInf.int) (f: ''k -> 'v) (k: ''k) : 'v =
    let
      val parts = key k;
      val kind = IntInf.toInt (#1 parts);
      val parts_only =
        kind >= 0 andalso kind < Array.length modes andalso
        Array.sub (modes, kind) = 1;
      val es = filter (fn (h', _, _) => h' = h) (bucket tab h);
      fun by_parts [] = NONE
        | by_parts ((_, ks, v) :: rest) =
            if exists (fn k' => same_parts (key k') parts) (Array.sub (ks, 0)) then SOME v else by_parts rest;
      fun by_structure [] = NONE
        | by_structure ((_, ks, v) :: rest) =
            if hd (Array.sub (ks, 0)) = k then
              (if length (Array.sub (ks, 0)) < max_keys then Array.update (ks, 0, Array.sub (ks, 0) @ [k])
               else (); SOME v)
            else by_structure rest;
    in
      (case by_parts es of
        SOME v => v
      | NONE =>
          (case (if parts_only then NONE else by_structure es) of
            SOME v => v
          | NONE => let val v = f k in add tab h k v; v end))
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
  In code, by the codes of the characters of the literal, which the target language gives
  directly: going through \<open>String.explode\<close> builds every character bit by bit.
\<close>
lemma hash_name_code [code]:
  "hash_name c = fold (\<lambda>k h. (h * 31 + k) mod 1000003) (String.asciis_of_literal (name_lit c)) 7"
proof -
  have "String.asciis_of_literal s = map of_char (String.explode s)" for s
    by (simp add: String.asciis_of_literal.rep_eq)
  then show ?thesis
    by (simp add: hash_name_def fold_map comp_def integer_of_nat_eq_of_nat of_nat_of_char)
qed

text \<open>
  The hash of a whole term. In the generated code every compound node keeps its hash
  (\<open>CIC_Tm_Code\<close> in \<open>Port\<close>), so that it is not computed again for every lookup.
\<close>
primrec hash_full :: "expr \<Rightarrow> integer" where
  "hash_full (BVar i) = 1 + integer_of_nat i"
| "hash_full (FVar x) = 2 + 7 * integer_of_nat x"
| "hash_full (Sort l) = 3"
| "hash_full (Const c us) = 5 + hash_name c"
| "hash_full (App f a) = (hash_full f * 31 + hash_full a * 17 + 11) mod 1000003"
| "hash_full (Lam A b) = (hash_full A * 37 + hash_full b * 19 + 13) mod 1000003"
| "hash_full (ForallE A b) = (hash_full A * 41 + hash_full b * 23 + 17) mod 1000003"
| "hash_full (LetE A v b nd) =
     (hash_full A * 43 + hash_full v * 29 + hash_full b * 3 + 19) mod 1000003"
| "hash_full (Lit l) = (case l of
     literal.Nat n \<Rightarrow> (integer_of_nat n * 13 + 23) mod 1000003
   | literal.String s \<Rightarrow> 27 + fold (\<lambda>ch h. (h * 31 + integer_of_nat (of_char ch)) mod 1000003) s 7)"
| "hash_full (Proj S i e) = (hash_full e * 47 + integer_of_nat i + 29) mod 1000003"

lift_definition hash_tm :: "tm \<Rightarrow> integer" is hash_full .

subsection \<open>Free variables\<close>

text \<open>
  The free variables of a term, in order: the lists of the parts, merged. (Through a table, as
  \<open>expr_of_w\<close> is, the hashes of the keys cost more than the walk saves.)
\<close>
fun umerge :: "nat list \<Rightarrow> nat list \<Rightarrow> nat list" where
  "umerge [] ys = ys"
| "umerge xs [] = xs"
| "umerge (x # xs) (y # ys) =
     (if x < y then x # umerge xs (y # ys) else if y < x then y # umerge (x # xs) ys
      else x # umerge xs ys)"

lemma umerge_set: "list.set (umerge xs ys) = list.set xs \<union> list.set ys"
  by (induction xs ys rule: umerge.induct) auto

lemma umerge_sorted: "sorted xs \<Longrightarrow> distinct xs \<Longrightarrow> sorted ys \<Longrightarrow> distinct ys \<Longrightarrow>
    sorted (umerge xs ys) \<and> distinct (umerge xs ys)"
  by (induction xs ys rule: umerge.induct) (auto simp: umerge_set)

lemma finite_fvars [simp]: "finite (fvars e)"
  by (induction e) simp_all

lemma umerge_sorted_list_of_set:
  assumes "finite A" "finite B"
  shows "umerge (sorted_list_of_set A) (sorted_list_of_set B) = sorted_list_of_set (A \<union> B)"
  using assms umerge_sorted[of "sorted_list_of_set A" "sorted_list_of_set B"]
  by (intro sorted_distinct_set_unique) (simp_all add: umerge_set)

definition fvl :: "expr \<Rightarrow> fvarId list" where
  "fvl e = sorted_list_of_set (fvars e)"

lemma fvl_code [code]:
  "fvl e = (case e of
      BVar _ \<Rightarrow> []
    | FVar x \<Rightarrow> [x]
    | Sort _ \<Rightarrow> []
    | Const _ _ \<Rightarrow> []
    | App a b \<Rightarrow> umerge (fvl a) (fvl b)
    | Lam a b \<Rightarrow> umerge (fvl a) (fvl b)
    | ForallE a b \<Rightarrow> umerge (fvl a) (fvl b)
    | LetE a b c _ \<Rightarrow> umerge (fvl a) (umerge (fvl b) (fvl c))
    | Lit _ \<Rightarrow> []
    | Proj _ _ a \<Rightarrow> fvl a)"
  by (cases e) (simp_all add: fvl_def umerge_sorted_list_of_set Un_assoc)

lemma tfvl_code [code]: "tfvl t = fvl (Rep_tm t)"
  by (simp add: tfvl_def fvl_def tfvs.rep_eq)

lemma tfvs_code [code]: "tfvs t = list.set (tfvl t)"
  by (simp add: tfvl_def tfvs.rep_eq)

text \<open>
  The hash of a context looks at every entry, its variable and its type: the same term is asked
  about in many contexts that agree on the newest variable, and a hash of that variable alone
  puts their requests in one bucket.
\<close>
definition hash_tctx :: "tctx \<Rightarrow> integer" where
  "hash_tctx \<Gamma> = fold (\<lambda>x h. (case Mapping.lookup (cmap \<Gamma>) x of
       Some A \<Rightarrow> (h * 31 + integer_of_nat x * 7 + hash_tm A) mod 1000003
     | None \<Rightarrow> h))
     (Mapping.ordered_keys (cmap \<Gamma>)) (integer_of_nat (cbound \<Gamma>) + 1)"

fun hash_req :: "req \<Rightarrow> integer" where
  "hash_req (RInfer \<Gamma> t) = hash_tctx \<Gamma> + hash_tm t * 3"
| "hash_req (RSort \<Gamma> t) = hash_tctx \<Gamma> + hash_tm t * 3 + 1"
| "hash_req (RDefeq \<Gamma> a b) = hash_tctx \<Gamma> + hash_tm a * 5 + hash_tm b * 7 + 2"
| "hash_req (RWhnf d \<Gamma> t) = hash_tctx \<Gamma> + hash_tm t * 11 + (if d then 3 else 4)"
| "hash_req (RNat \<Gamma> t) = hash_tctx \<Gamma> + hash_tm t * 13 + 5"

text \<open>The checker with a table, which it ignores.\<close>
definition schk_m :: "(req, resp option) smemo_tab \<Rightarrow> senv \<Rightarrow> req \<Rightarrow> resp option" where
  "schk_m T C = schk C"

text \<open>
  A request has the answer of the same request in the part of its context that it needs
  (\<open>s_step\<close>): so the cache is consulted with that request, once, and requests in contexts that
  differ only in what they do not need share their answer.
\<close>
definition req_norm :: "req \<Rightarrow> req" where
  "req_norm r = req_with (restrict (req_ctx r) (req_fvs r)) r"

lemma req_with_ctx: "req_with (req_ctx r) r = r"
  by (cases r) simp_all

lemma restrict_same:
  assumes "\<not> shrinks (restrict \<Gamma> S) \<Gamma>"
  shows "restrict \<Gamma> S = \<Gamma>"
proof -
  define P :: "fvarId \<Rightarrow> tm \<Rightarrow> bool" where
    "P = (\<lambda>x _. x \<in> list.set (closeL (cbound \<Gamma>) (\<lambda>x. map_option tfvl (Mapping.lookup (cmap \<Gamma>) x))
       (sorted_list_of_set S) []))"
  obtain b where r: "restrict \<Gamma> S = Ctx (Mapping.filter P (cmap \<Gamma>)) b"
    by (simp add: restrict_def Let_def P_def)
  from assms r have k: "Mapping.keys (cmap \<Gamma>) \<subseteq> Mapping.keys (Mapping.filter P (cmap \<Gamma>))"
    and b: "b = cbound \<Gamma>"
    by (simp_all add: shrinks_def)
  have "Mapping.filter P (cmap \<Gamma>) = cmap \<Gamma>"
  proof (rule mapping_eqI)
    fix x show "Mapping.lookup (Mapping.filter P (cmap \<Gamma>)) x = Mapping.lookup (cmap \<Gamma>) x"
    proof (cases "Mapping.lookup (cmap \<Gamma>) x")
      case (Some v)
      then have "x \<in> Mapping.keys (cmap \<Gamma>)" by (simp add: keys_dom_lookup domI)
      with k have "x \<in> Mapping.keys (Mapping.filter P (cmap \<Gamma>))" by blast
      with Some show ?thesis by (auto simp: keys_dom_lookup lookup_filter split: if_splits)
    qed (simp add: lookup_filter)
  qed
  with r b show ?thesis by simp
qed

lemma schk_norm: "schk C r = schk C (req_norm r)"
proof (cases "shrinks (restrict (req_ctx r) (req_fvs r)) (req_ctx r)")
  case True
  then show ?thesis by (subst schk.simps) (simp add: s_step_def req_norm_def Let_def)
next
  case False
  then have "restrict (req_ctx r) (req_fvs r) = req_ctx r" by (rule restrict_same)
  then show ?thesis by (simp add: req_norm_def req_with_ctx)
qed

text \<open>
  The cache of requests compares keys in two stages (\<open>smemo_by\<close>): first by their parts, its kind,
  its numbers and its terms, the terms as objects in memory, against every key an entry was found
  with, which never walks a term; then by their structure, after which the key is one an entry
  was found with. For a kind of request, the second stage can be left out (\<open>SMemo.modes\<close>), at the
  price of missing equal terms that are not shared. A miss only computes the answer again;
  \<open>smemo_by k t h f r\<close> is \<open>f r\<close> either way.
\<close>
definition ctx_key :: "tctx \<Rightarrow> integer list \<times> tm list" where
  "ctx_key \<Gamma> = (let es = Mapping.ordered_entries (cmap \<Gamma>) in
     (integer_of_nat (cbound \<Gamma>) # map (integer_of_nat \<circ> fst) es, map snd es))"

fun req_key :: "req \<Rightarrow> integer \<times> integer list \<times> tm list" where
  "req_key (RInfer \<Gamma> t) = (case ctx_key \<Gamma> of (is, ts) \<Rightarrow> (0, is, t # ts))"
| "req_key (RSort \<Gamma> t) = (case ctx_key \<Gamma> of (is, ts) \<Rightarrow> (1, is, t # ts))"
| "req_key (RDefeq \<Gamma> a b) = (case ctx_key \<Gamma> of (is, ts) \<Rightarrow> (2, is, a # b # ts))"
| "req_key (RWhnf d \<Gamma> t) = (case ctx_key \<Gamma> of (is, ts) \<Rightarrow> (3, (if d then 1 else 0) # is, t # ts))"
| "req_key (RNat \<Gamma> t) = (case ctx_key \<Gamma> of (is, ts) \<Rightarrow> (4, is, t # ts))"

definition smemo_by ::
    "('k \<Rightarrow> integer \<times> integer list \<times> 'a list) \<Rightarrow> ('k, 'v) smemo_tab \<Rightarrow> integer \<Rightarrow> ('k \<Rightarrow> 'v) \<Rightarrow> 'k \<Rightarrow> 'v" where
  "smemo_by key t h f k = f k"

code_printing constant smemo_by \<rightharpoonup> (SML) "SMemo.memo'_by"

lemma schk_m_code [code]:
  "schk_m T C r = (let r' = req_norm r in smemo_by req_key T (hash_req r') (s_step C (schk_m T C)) r')"
  unfolding smemo_by_def schk_m_def Let_def by (subst schk_norm) (rule schk.simps)

lemma schk_code [code]: "schk C r = schk_m (new_stab ()) C r"
  by (simp add: schk_m_def)

subsection \<open>Substitution\<close>

text \<open>
  \<open>mapE\<close> in the generated code returns a subterm that it does not change as it is (\<open>None\<close>
  below), so that the subterm stays shared with the term it came from, instead of a copy.
\<close>
definition keepE :: "expr \<Rightarrow> expr option \<Rightarrow> expr" where
  "keepE e x = (case x of None \<Rightarrow> e | Some e' \<Rightarrow> e')"

fun mapE1s :: "(nat \<Rightarrow> expr \<Rightarrow> expr option) \<Rightarrow> nat \<Rightarrow> expr \<Rightarrow> expr option" and
  mapEs :: "(nat \<Rightarrow> expr \<Rightarrow> expr option) \<Rightarrow> nat \<Rightarrow> expr \<Rightarrow> expr option" where
  "mapEs f k e = (case f k e of Some e' \<Rightarrow> Some e' | None \<Rightarrow> mapE1s f k e)"
| "mapE1s f k (App e1 e2) = (case (mapEs f k e1, mapEs f k e2) of
     (None, None) \<Rightarrow> None | (a, b) \<Rightarrow> Some (App (keepE e1 a) (keepE e2 b)))"
| "mapE1s f k (Lam e1 e2) = (case (mapEs f k e1, mapEs f (Suc k) e2) of
     (None, None) \<Rightarrow> None | (a, b) \<Rightarrow> Some (Lam (keepE e1 a) (keepE e2 b)))"
| "mapE1s f k (ForallE e1 e2) = (case (mapEs f k e1, mapEs f (Suc k) e2) of
     (None, None) \<Rightarrow> None | (a, b) \<Rightarrow> Some (ForallE (keepE e1 a) (keepE e2 b)))"
| "mapE1s f k (LetE e1 e2 e3 nd) = (case (mapEs f k e1, mapEs f k e2, mapEs f (Suc k) e3) of
     (None, None, None) \<Rightarrow> None
   | (a, b, c) \<Rightarrow> Some (LetE (keepE e1 a) (keepE e2 b) (keepE e3 c) nd))"
| "mapE1s f k (Proj nm n e) = map_option (Proj nm n) (mapEs f k e)"
| "mapE1s _ _ e = None"

lemma mapEs_correct:
  "mapE1 f k e = keepE e (mapE1s f k e)" "mapE f k e = keepE e (mapEs f k e)"
  by (induct f k e and f k e rule: mapE1s_mapEs.induct)
     (auto simp: keepE_def split: option.splits prod.splits)

lemma mapE_code [code]: "mapE f k e = keepE e (mapEs f k e)"
  by (rule mapEs_correct(2))

text \<open>With integers for \<open>nat\<close>, an equation that matches on \<open>Suc\<close> is not executable as it stands.\<close>
lemma closeL_code [code]:
  "closeL f nb todo acc = (if f = 0 then acc else (case todo of
      [] \<Rightarrow> acc
    | x # todo' \<Rightarrow>
        if x \<in> list.set acc then closeL f nb todo' acc
        else (case nb x of None \<Rightarrow> closeL f nb todo' acc | Some V \<Rightarrow> closeL (f - 1) nb (V @ todo') (x # acc))))"
  by (cases "(f, nb, todo, acc)" rule: closeL.cases) (auto split: option.splits)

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
