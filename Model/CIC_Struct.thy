theory CIC_Struct
  imports CIC_Model_Defs
begin

text \<open>
  Structures in the model. A structure with parameters is interpreted by the nested dependent
  pairs of its fields, read off the type of its constructor; the constructor by pairing, and
  the projections by the projections of pairs.
\<close>

section \<open>Telescopes\<close>

text \<open>The type after \<open>n\<close> leading binders, and the type of the first binder.\<close>
fun skip :: "expr \<Rightarrow> nat \<Rightarrow> expr" where
  "skip e 0 = e"
| "skip (ForallE A B) (Suc n) = skip B n"
| "skip e (Suc n) = e"

definition dom :: "expr \<Rightarrow> expr" where
  "dom e = (case e of ForallE A B \<Rightarrow> A | _ \<Rightarrow> e)"

lemma arity_ForallE: "Suc n \<le> arity e \<Longrightarrow> \<exists>A B. e = ForallE A B"
  by (cases e) auto

lemma skip_instB: "n \<le> arity e \<Longrightarrow> skip (instB as k e) n = instB as (k + n) (skip e n)"
proof (induction n arbitrary: e k)
  case (Suc n)
  from arity_ForallE[OF Suc.prems] obtain A B where e: "e = ForallE A B" by blast
  with Suc.IH[of B "Suc k"] Suc.prems show ?case by simp
qed simp

lemma skip_instLE: "skip (instLE ps us e) n = instLE ps us (skip e n)"
proof (induction n arbitrary: e)
  case (Suc n)
  then show ?case by (cases e) simp_all
qed simp

lemma arity_skip: "n \<le> arity e \<Longrightarrow> arity (skip e n) = arity e - n"
proof (induction n arbitrary: e)
  case (Suc n)
  from arity_ForallE[OF Suc.prems] obtain A B where e: "e = ForallE A B" by blast
  with Suc.IH[of B] Suc.prems show ?case by simp
qed simp

lemma dom_instB: "0 < arity e \<Longrightarrow> dom (instB as k e) = instB as k (dom e)"
  by (cases e) (simp_all add: dom_def)

lemma dom_instLE: "0 < arity e \<Longrightarrow> dom (instLE ps us e) = instLE ps us (dom e)"
  by (cases e) (simp_all add: dom_def)

text \<open>A property of the types of the first \<open>n\<close> binders.\<close>
fun tele_all :: "(expr \<Rightarrow> bool) \<Rightarrow> expr \<Rightarrow> nat \<Rightarrow> bool" where
  "tele_all P e 0 = True"
| "tele_all P (ForallE A B) (Suc n) = (P A \<and> tele_all P B n)"
| "tele_all P e (Suc n) = True"

lemma tele_all_mono: "tele_all P e n \<Longrightarrow> (\<And>A. P A \<Longrightarrow> Q A) \<Longrightarrow> tele_all Q e n"
  by (induction P e n rule: tele_all.induct) auto

text \<open>For generated code with integers for \<open>nat\<close>: equations that do not match on \<open>Suc\<close>.\<close>
lemma skip_code [code]:
  "skip e n = (if n = 0 then e else case e of ForallE A B \<Rightarrow> skip B (n - 1) | _ \<Rightarrow> e)"
  by (cases n; cases e) simp_all

lemma tele_all_code [code]:
  "tele_all P e n = (if n = 0 then True else
     case e of ForallE A B \<Rightarrow> P A \<and> tele_all P B (n - 1) | _ \<Rightarrow> True)"
  by (cases n; cases e) simp_all

text \<open>Two interpretations agree on an expression.\<close>
definition agree ::
  "model \<Rightarrow> (name \<Rightarrow> nat) \<Rightarrow> (fvarId \<Rightarrow> V) \<Rightarrow> model \<Rightarrow> (name \<Rightarrow> nat) \<Rightarrow> (fvarId \<Rightarrow> V) \<Rightarrow> expr \<Rightarrow> bool"
where
  "agree M \<sigma> \<rho> M' \<sigma>' \<rho>' e \<equiv> \<forall>stk. interp M \<sigma> e \<rho> stk = interp M' \<sigma>' e \<rho>' stk"

lemma agreeI:
  assumes "m_proj M = m_proj M'" "m_lit M = m_lit M'"
    and "\<And>c. c \<in> list.set (econsts e) \<Longrightarrow> m_const M c = m_const M' c"
    and "\<And>p. p \<in> list.set (eparams e) \<Longrightarrow> \<sigma> p = \<sigma>' p"
    and "nofv e"
  shows "agree M \<sigma> \<rho> M' \<sigma>' \<rho>' e"
  unfolding agree_def
proof
  fix stk
  have "interp M \<sigma> e \<rho> stk = interp M' \<sigma>' e \<rho> stk"
    using assms(1,2) assms(3) assms(4) by (rule interp_cong)
  also have "\<dots> = interp M' \<sigma>' e \<rho>' stk"
    using nofv_fvars[OF assms(5)] by (intro interp_fvars) simp
  finally show "interp M \<sigma> e \<rho> stk = interp M' \<sigma>' e \<rho>' stk" .
qed

section \<open>Values of structures\<close>

text \<open>The type of the tuples of the first \<open>n\<close> binders.\<close>
fun structE :: "model \<Rightarrow> (name \<Rightarrow> nat) \<Rightarrow> (fvarId \<Rightarrow> V) \<Rightarrow> expr \<Rightarrow> V list \<Rightarrow> nat \<Rightarrow> V" where
  "structE M \<sigma> \<rho> e stk 0 = 1"
| "structE M \<sigma> \<rho> e stk (Suc n) = (case e of
      ForallE A B \<Rightarrow> VSigma (interp M \<sigma> A \<rho> stk) (\<lambda>v. structE M \<sigma> \<rho> B (v # stk) n)
    | _ \<Rightarrow> 0)"

fun tupV :: "V list \<Rightarrow> V" where
  "tupV [] = 0"
| "tupV (x # xs) = vpair x (tupV xs)"

definition projV :: "nat \<Rightarrow> V \<Rightarrow> V" where
  "projV i v = vfst ((vsnd ^^ i) v)"

lemma projV_pair [simp]:
  "projV 0 (vpair x w) = x" "projV (Suc i) (vpair x w) = projV i w"
  by (simp_all add: projV_def funpow_swap1)

lemma projV_tupV: "i < length fs \<Longrightarrow> projV i (tupV fs) = fs ! i"
proof (induction fs arbitrary: i)
  case (Cons x fs)
  then show ?case by (cases i) simp_all
qed simp

lemma tupV_mem: "rspine M \<sigma> \<rho> e stk fs \<Longrightarrow> tupV fs \<in> elts (structE M \<sigma> \<rho> e stk (length fs))"
proof (induction fs arbitrary: e stk)
  case (Cons x fs)
  then show ?case by (cases e) auto
qed simp

text \<open>Tuples with the same components are equal.\<close>
lemma tuple_ext:
  "v \<in> elts (structE M \<sigma> \<rho> e stk n) \<Longrightarrow> w \<in> elts (structE M' \<sigma>' \<rho>' e' stk' n) \<Longrightarrow>
   (\<And>i. i < n \<Longrightarrow> projV i v = projV i w) \<Longrightarrow> v = w"
proof (induction n arbitrary: v w e stk e' stk')
  case 0
  then show ?case by simp
next
  case (Suc n)
  from Suc.prems(1) obtain A B where e: "e = ForallE A B" by (cases e) auto
  from Suc.prems(2) obtain A' B' where e': "e' = ForallE A' B'" by (cases e') auto
  from Suc.prems(1) e obtain x v' where v: "v = vpair x v'"
    and v': "v' \<in> elts (structE M \<sigma> \<rho> B (x # stk) n)" by auto
  from Suc.prems(2) e' obtain y w' where w: "w = vpair y w'"
    and w': "w' \<in> elts (structE M' \<sigma>' \<rho>' B' (y # stk') n)" by auto
  from Suc.prems(3)[of 0] have "x = y" by (simp add: v w)
  moreover have "v' = w'"
  proof (rule Suc.IH[OF v' w'])
    fix i assume "i < n"
    with Suc.prems(3)[of "Suc i"] show "projV i v' = projV i w'" by (simp add: v w)
  qed
  ultimately show ?case by (simp add: v w)
qed

text \<open>The earlier fields of a tuple, as the list of bound variables for the type of a later one.\<close>
definition pstk :: "nat \<Rightarrow> V \<Rightarrow> V list" where
  "pstk i v = rev (map (\<lambda>j. projV j v) [0..<i])"

lemma pstk_0 [simp]: "pstk 0 v = []"
  by (simp add: pstk_def)

lemma pstk_pair: "pstk (Suc i) (vpair x w) = pstk i w @ [x]"
  unfolding pstk_def by (simp only: map_upt_Suc) simp

lemma projV_mem:
  "v \<in> elts (structE M \<sigma> \<rho> e stk n) \<Longrightarrow> i < n \<Longrightarrow>
   projV i v \<in> elts (interp M \<sigma> (dom (skip e i)) \<rho> (pstk i v @ stk))"
proof (induction i arbitrary: e stk v n)
  case 0
  then obtain n' where n: "n = Suc n'" by (cases n) auto
  with 0 show ?case by (cases e) (auto simp: dom_def)
next
  case (Suc i)
  then obtain n' where n: "n = Suc n'" by (cases n) auto
  with Suc.prems obtain A B where e: "e = ForallE A B" by (cases e) auto
  with Suc.prems n obtain x w where v: "v = vpair x w"
    and w: "w \<in> elts (structE M \<sigma> \<rho> B (x # stk) n')" by auto
  from Suc.IH[OF w] Suc.prems n show ?case by (simp add: e v pstk_pair)
qed

text \<open>Functions of the first \<open>n\<close> binders.\<close>
fun paramsV ::
  "model \<Rightarrow> (name \<Rightarrow> nat) \<Rightarrow> (fvarId \<Rightarrow> V) \<Rightarrow> expr \<Rightarrow> V list \<Rightarrow> nat \<Rightarrow> (V list \<Rightarrow> V) \<Rightarrow> V"
where
  "paramsV M \<sigma> \<rho> e stk 0 body = body stk"
| "paramsV M \<sigma> \<rho> e stk (Suc n) body = (case e of
      ForallE A B \<Rightarrow> alam (interp M \<sigma> A \<rho> stk) (\<lambda>v. paramsV M \<sigma> \<rho> B (v # stk) n body)
    | _ \<Rightarrow> 0)"

lemma foldl_aapp_zero [simp]: "foldl aapp 0 vs = 0"
  by (induction vs) simp_all

lemma paramsV_apps:
  "length vs = n \<Longrightarrow> n \<le> arity e \<Longrightarrow>
   foldl aapp (paramsV M \<sigma> \<rho> e stk n body) vs =
   (if rspine M \<sigma> \<rho> e stk vs then body (rev vs @ stk) else 0)"
proof (induction vs arbitrary: e stk n)
  case (Cons v vs)
  then obtain n' where n: "n = Suc n'" by (cases n) auto
  with Cons.prems arity_ForallE[of n' e] obtain A B where e: "e = ForallE A B" by auto
  show ?case
  proof (cases "v \<in> elts (interp M \<sigma> A \<rho> stk)")
    case True
    with Cons.IH[of n' B "v # stk"] Cons.prems n e show ?thesis by simp
  next
    case False
    with n e show ?thesis by (simp add: aapp_alam_out)
  qed
qed simp

lemma paramsV_mem:
  "n \<le> arity e \<Longrightarrow>
   (\<And>vs. length vs = n \<Longrightarrow> rspine M \<sigma> \<rho> e stk vs \<Longrightarrow>
      body (rev vs @ stk) \<in> elts (interp M \<sigma> (skip e n) \<rho> (rev vs @ stk))) \<Longrightarrow>
   paramsV M \<sigma> \<rho> e stk n body \<in> elts (interp M \<sigma> e \<rho> stk)"
proof (induction n arbitrary: e stk)
  case 0
  from 0(2)[of "[]"] show ?case by simp
next
  case (Suc n)
  from arity_ForallE[OF Suc.prems(1)] obtain A B where e: "e = ForallE A B" by blast
  have "paramsV M \<sigma> \<rho> B (v # stk) n body \<in> elts (interp M \<sigma> B \<rho> (v # stk))"
    if v: "v \<in> elts (interp M \<sigma> A \<rho> stk)" for v
  proof (rule Suc.IH)
    show "n \<le> arity B" using Suc.prems(1) e by simp
  next
    fix vs assume "length vs = n" "rspine M \<sigma> \<rho> B (v # stk) vs"
    with Suc.prems(2)[of "v # vs"] v e
    show "body (rev vs @ v # stk) \<in> elts (interp M \<sigma> (skip B n) \<rho> (rev vs @ v # stk))"
      by simp
  qed
  then show ?case by (simp add: e aPi_I)
qed

section \<open>What these depend on\<close>

lemma rspine_cong:
  "tele_all (agree M \<sigma> \<rho> M' \<sigma>' \<rho>') e (length vs) \<Longrightarrow>
   rspine M \<sigma> \<rho> e stk vs = rspine M' \<sigma>' \<rho>' e stk vs"
proof (induction vs arbitrary: e stk)
  case (Cons v vs)
  then show ?case by (cases e) (auto simp: agree_def)
qed simp

lemma structE_cong:
  "tele_all (agree M \<sigma> \<rho> M' \<sigma>' \<rho>') e n \<Longrightarrow> structE M \<sigma> \<rho> e stk n = structE M' \<sigma>' \<rho>' e stk n"
proof (induction n arbitrary: e stk)
  case (Suc n)
  then show ?case by (cases e) (auto simp: agree_def)
qed simp

lemma paramsV_cong:
  "tele_all (agree M \<sigma> \<rho> M' \<sigma>' \<rho>') e n \<Longrightarrow>
   paramsV M \<sigma> \<rho> e stk n body = paramsV M' \<sigma>' \<rho>' e stk n body"
proof (induction n arbitrary: e stk)
  case (Suc n)
  then show ?case by (cases e) (auto simp: agree_def)
qed simp

lemma tele_all_skip:
  "tele_all P e (n + k) \<Longrightarrow> n \<le> arity e \<Longrightarrow> tele_all P (skip e n) k"
proof (induction n arbitrary: e)
  case (Suc n)
  from arity_ForallE[OF Suc.prems(2)] obtain A B where e: "e = ForallE A B" by blast
  with Suc show ?case by simp
qed simp

lemma tele_all_le: "tele_all P e n \<Longrightarrow> m \<le> n \<Longrightarrow> tele_all P e m"
proof (induction m arbitrary: e n)
  case (Suc m)
  then obtain n' where "n = Suc n'" by (cases n) auto
  with Suc show ?case by (cases e) auto
qed simp

section \<open>Instantiating a telescope\<close>

lemma structE_instB:
  assumes a: "lcAt 0 a"
  shows "n \<le> arity e \<Longrightarrow> k \<le> length stk \<Longrightarrow>
    structE M \<sigma> \<rho> (instB [a] k e) stk n =
    structE M \<sigma> \<rho> e (take k stk @ interp M \<sigma> a \<rho> [] # drop k stk) n"
proof (induction n arbitrary: e k stk)
  case (Suc n)
  from arity_ForallE[OF Suc.prems(1)] obtain A B where e: "e = ForallE A B" by blast
  from Suc.IH[of B "Suc k" "v # stk" for v] Suc.prems e interp_instB[OF a Suc.prems(2), of M \<sigma> A \<rho>]
  show ?case by simp
qed simp

lemma skip_add: "skip (skip e n) m = skip e (n + m)"
proof (induction n arbitrary: e)
  case (Suc n)
  show ?case
  proof (cases e)
    case (ForallE A B)
    with Suc show ?thesis by simp
  qed (cases m; simp)+
qed simp

text \<open>Instantiating the leading binders with closed expressions, as \<open>tforalls\<close> does.\<close>
fun tele_inst :: "expr list \<Rightarrow> expr \<Rightarrow> expr" where
  "tele_inst [] e = e"
| "tele_inst (a # as) (ForallE A B) = tele_inst as (instB [a] 0 B)"
| "tele_inst (a # as) e = e"

lemma tforalls_rep:
  "tforalls as T = Some T' \<Longrightarrow> Rep_tm T' = tele_inst (map Rep_tm as) (Rep_tm T)"
proof (induction as arbitrary: T)
  case (Cons a as)
  from Cons.prems obtain A B where T: "tview T = VPi A B"
    and rest: "tforalls as (bopen B a) = Some T'"
    by (auto split: view.splits)
  from tview_eqs(6)[OF T] have "Rep_tm T = ForallE (Rep_tm A) (Rep_body B)"
    by (simp add: tPi.rep_eq)
  with Cons.IH[OF rest] show ?case by (simp add: bopen.rep_eq inst0_def)
qed simp

lemma tele_inst_dom:
  "list_all (lcAt 0) as \<Longrightarrow> length as + m < arity e \<Longrightarrow> length stk = m \<Longrightarrow>
   interp M \<sigma> (dom (skip (tele_inst as e) m)) \<rho> stk =
   interp M \<sigma> (dom (skip e (length as + m))) \<rho> (stk @ rev (map (\<lambda>a. interp M \<sigma> a \<rho> []) as))"
proof (induction as arbitrary: e)
  case (Cons a as)
  from Cons.prems(2) arity_ForallE[of "length as + m" e] obtain A B where e: "e = ForallE A B"
    by auto
  let ?k = "length as + m" and ?stk = "stk @ rev (map (\<lambda>a. interp M \<sigma> a \<rho> []) as)"
  from Cons.prems have a: "lcAt 0 a" and as: "list_all (lcAt 0) as" by simp_all
  from Cons.prems(2) e have k: "?k < arity B" by simp
  with arity_instB[of B "[a]" 0] have k': "?k < arity (instB [a] 0 B)" by simp
  have pos: "0 < arity (skip B ?k)" using k by (simp add: arity_skip)
  have "interp M \<sigma> (dom (skip (tele_inst (a # as) e) m)) \<rho> stk =
        interp M \<sigma> (dom (skip (instB [a] 0 B) ?k)) \<rho> ?stk"
    using Cons.IH[OF as k' Cons.prems(3)] e by simp
  also have "\<dots> = interp M \<sigma> (instB [a] ?k (dom (skip B ?k))) \<rho> ?stk"
    using k by (simp add: skip_instB dom_instB[OF pos])
  also have "\<dots> = interp M \<sigma> (dom (skip B ?k)) \<rho> (?stk @ [interp M \<sigma> a \<rho> []])"
    using interp_instB[OF a, of ?k ?stk M \<sigma> "dom (skip B ?k)" \<rho>] Cons.prems(3) by simp
  finally show ?case by (simp add: e)
qed simp

lemma tproj_type_sem:
  "tproj_type S s j i T = Some \<tau> \<Longrightarrow> i < arity (Rep_tm T) \<Longrightarrow>
   sem M \<sigma> \<rho> \<tau> = interp M \<sigma> (dom (skip (Rep_tm T) i)) \<rho>
     (rev (map (\<lambda>k. m_proj M S (j + k) (sem M \<sigma> \<rho> s)) [0..<i]))"
proof (induction i arbitrary: T j)
  case 0
  from 0(1) obtain A B where T: "tview T = VPi A B" and \<tau>: "\<tau> = A"
    by (auto split: view.splits)
  from tview_eqs(6)[OF T] have "Rep_tm T = ForallE (Rep_tm A) (Rep_body B)"
    by (simp add: tPi.rep_eq)
  with \<tau> show ?case by (simp add: dom_def sem_rep)
next
  case (Suc i)
  from Suc.prems(1) obtain A B where T: "tview T = VPi A B"
    and rest: "tproj_type S s (Suc j) i (bopen B (tProj S j s)) = Some \<tau>"
    by (auto split: view.splits)
  from tview_eqs(6)[OF T] have rep: "Rep_tm T = ForallE (Rep_tm A) (Rep_body B)"
    by (simp add: tPi.rep_eq)
  let ?a = "Proj S j (Rep_tm s)" and ?B = "Rep_body B"
  let ?stk = "rev (map (\<lambda>k. m_proj M S (Suc j + k) (sem M \<sigma> \<rho> s)) [0..<i])"
  have a: "lcAt 0 ?a" using Rep_tm[of s] by simp
  have rep': "Rep_tm (bopen B (tProj S j s)) = instB [?a] 0 ?B"
    by (simp add: bopen.rep_eq inst0_def tProj.rep_eq)
  from Suc.prems(2) rep have i: "i < arity ?B" by simp
  with arity_instB[of ?B "[?a]" 0] have i': "i < arity (Rep_tm (bopen B (tProj S j s)))"
    by (simp add: rep')
  have pos: "0 < arity (skip ?B i)" using i by (simp add: arity_skip)
  have "sem M \<sigma> \<rho> \<tau> = interp M \<sigma> (dom (skip (instB [?a] 0 ?B) i)) \<rho> ?stk"
    using Suc.IH[OF rest i'] by (simp add: rep')
  also have "\<dots> = interp M \<sigma> (instB [?a] i (dom (skip ?B i))) \<rho> ?stk"
    using i by (simp add: skip_instB dom_instB[OF pos])
  also have "\<dots> = interp M \<sigma> (dom (skip ?B i)) \<rho> (?stk @ [m_proj M S j (sem M \<sigma> \<rho> s)])"
    using interp_instB[OF a, of i ?stk M \<sigma> "dom (skip ?B i)" \<rho>] by (simp add: sem_rep)
  finally show ?case
    by (simp only: rep skip.simps map_upt_Suc) simp
qed

section \<open>The conditions on a structure, on values\<close>

text \<open>
  Projections are those of pairs. For each structure, the type constant applied to parameters
  is the type of tuples of the fields (if it is inhabited at all), and the constructor applied
  to well-typed arguments is the tuple of the fields.
\<close>
definition structs_ok :: "model \<Rightarrow> senv \<Rightarrow> bool" where
  "structs_ok M C \<equiv>
     (\<forall>S i v. m_proj M S i v = projV i v) \<and>
     (\<forall>S ctor np nf. s_struct C S = Some (ctor, np, nf) \<longrightarrow>
        (\<exists>ps cty. s_const C ctor = Some (ps, cty) \<and> np + nf \<le> arity (Rep_tm cty) \<and>
          (\<forall>us \<sigma> \<rho>. length us = length ps \<longrightarrow>
             (\<forall>pv. length pv = np \<longrightarrow> foldl aapp (m_const M S (map (evalL \<sigma>) us)) pv \<noteq> 0 \<longrightarrow>
                foldl aapp (m_const M S (map (evalL \<sigma>) us)) pv =
                structE M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> (skip (Rep_tm cty) np) (rev pv) nf) \<and>
             (\<forall>vs. length vs = np + nf \<longrightarrow>
                rspine M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> (Rep_tm cty) [] vs \<longrightarrow>
                foldl aapp (m_const M ctor (map (evalL \<sigma>) us)) vs = tupV (drop np vs)))))"

lemma structs_okD:
  assumes "structs_ok M C" "s_struct C S = Some (ctor, np, nf)" "s_const C ctor = Some (ps, cty)"
    and "length us = length ps"
  shows "np + nf \<le> arity (Rep_tm cty)"
    and "length pv = np \<Longrightarrow> foldl aapp (m_const M S (map (evalL \<sigma>) us)) pv \<noteq> 0 \<Longrightarrow>
         foldl aapp (m_const M S (map (evalL \<sigma>) us)) pv =
         structE M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> (skip (Rep_tm cty) np) (rev pv) nf"
    and "length vs = np + nf \<Longrightarrow>
         rspine M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> (Rep_tm cty) [] vs \<Longrightarrow>
         foldl aapp (m_const M ctor (map (evalL \<sigma>) us)) vs = tupV (drop np vs)"
proof -
  from assms(1,2) obtain ps' cty' where c: "s_const C ctor = Some (ps', cty')"
    and ar: "np + nf \<le> arity (Rep_tm cty')"
    and r: "\<And>(us :: level list) \<sigma> \<rho>. length us = length ps' \<Longrightarrow>
       (\<forall>pv. length pv = np \<longrightarrow> foldl aapp (m_const M S (map (evalL \<sigma>) us)) pv \<noteq> 0 \<longrightarrow>
          foldl aapp (m_const M S (map (evalL \<sigma>) us)) pv =
          structE M (\<lambda>p. evalL \<sigma> (inst_params ps' us p)) \<rho> (skip (Rep_tm cty') np) (rev pv) nf) \<and>
       (\<forall>vs. length vs = np + nf \<longrightarrow>
          rspine M (\<lambda>p. evalL \<sigma> (inst_params ps' us p)) \<rho> (Rep_tm cty') [] vs \<longrightarrow>
          foldl aapp (m_const M ctor (map (evalL \<sigma>) us)) vs = tupV (drop np vs))"
    unfolding structs_ok_def by blast
  from c assms(3) have eq: "ps' = ps" "cty' = cty" by simp_all
  from ar eq show "np + nf \<le> arity (Rep_tm cty)" by simp
  from r[of us \<sigma> \<rho>] assms(4) eq
  show "length pv = np \<Longrightarrow> foldl aapp (m_const M S (map (evalL \<sigma>) us)) pv \<noteq> 0 \<Longrightarrow>
         foldl aapp (m_const M S (map (evalL \<sigma>) us)) pv =
         structE M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> (skip (Rep_tm cty) np) (rev pv) nf"
    by simp
  from r[of us \<sigma> \<rho>] assms(4) eq
  show "length vs = np + nf \<Longrightarrow>
         rspine M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> (Rep_tm cty) [] vs \<Longrightarrow>
         foldl aapp (m_const M ctor (map (evalL \<sigma>) us)) vs = tupV (drop np vs)"
    by simp
qed

theorem structs_projs:
  assumes ok: "structs_ok M C"
  shows "projs_ok M C"
  unfolding projs_ok_def
proof (intro conjI allI impI)
  fix S ctor np nf ps cty as i T s \<tau> \<sigma> \<rho> and us :: "level list"
  assume st: "s_struct C S = Some (ctor, np, nf)" and ct: "s_const C ctor = Some (ps, cty)"
    and len: "length us = length ps" and las: "length as = np" and i: "i < nf"
    and T: "tforalls as (tInstL ps us cty) = Some T" and \<tau>: "tproj_type S s 0 i T = Some \<tau>"
    and mem: "sem M \<sigma> \<rho> s \<in> elts (sem M \<sigma> \<rho> (tApps (tConst S us) as))"
  let ?\<sigma> = "\<lambda>p. evalL \<sigma> (inst_params ps us p)" and ?pv = "map (sem M \<sigma> \<rho>) as"
  let ?e = "Rep_tm cty" and ?v = "sem M \<sigma> \<rho> s"
  note D = structs_okD[OF ok st ct len]
  from ok have pr: "\<And>S i v. m_proj M S i v = projV i v" by (simp add: structs_ok_def)
  from mem have ne: "foldl aapp (m_const M S (map (evalL \<sigma>) us)) ?pv \<noteq> 0"
    by (auto simp: sem_tApps)
  from D(2)[OF _ ne, of \<rho>] las mem
  have "?v \<in> elts (structE M ?\<sigma> \<rho> (skip ?e np) (rev ?pv) nf)" by (simp add: sem_tApps)
  from projV_mem[OF this i]
  have 1: "projV i ?v \<in> elts (interp M ?\<sigma> (dom (skip ?e (np + i))) \<rho> (pstk i ?v @ rev ?pv))"
    by (simp add: skip_add)
  have lc: "list_all (lcAt 0) (map Rep_tm as)"
    using Rep_tm by (simp add: list_all_iff)
  have ar: "np + i < arity (instLE ps us ?e)" using D(1) i by simp
  have pos: "0 < arity (skip ?e (np + i))" using D(1) i by (simp add: arity_skip)
  have repT: "Rep_tm T = tele_inst (map Rep_tm as) (instLE ps us ?e)"
    using tforalls_rep[OF T] by (simp add: tInstL.rep_eq)
  have "length as \<le> arity (instLE ps us ?e)" using D(1) las by simp
  have iT: "i < arity (Rep_tm T)"
  proof -
    have "arity (skip (tele_inst xs e) 0) \<ge> arity e - length xs" for xs e
    proof (induction xs arbitrary: e)
      case (Cons a xs)
      show ?case
      proof (cases e)
        case (ForallE A B)
        with Cons[of "instB [a] 0 B"] arity_instB[of B "[a]" 0] show ?thesis by simp
      qed simp_all
    qed simp
    from this[of "instLE ps us ?e" "map Rep_tm as"] ar las show ?thesis by (simp add: repT)
  qed
  have "sem M \<sigma> \<rho> \<tau> = interp M \<sigma> (dom (skip (Rep_tm T) i)) \<rho> (pstk i ?v)"
    using tproj_type_sem[OF \<tau> iT, of M \<sigma> \<rho>] by (simp add: pr pstk_def)
  also have "\<dots> = interp M \<sigma> (dom (skip (instLE ps us ?e) (np + i))) \<rho>
      (pstk i ?v @ rev (map (\<lambda>a. interp M \<sigma> a \<rho> []) (map Rep_tm as)))"
    unfolding repT using tele_inst_dom[OF lc, of i "instLE ps us ?e" "pstk i ?v" M \<sigma> \<rho>] ar las
    by (simp add: pstk_def)
  also have "\<dots> = interp M ?\<sigma> (dom (skip ?e (np + i))) \<rho> (pstk i ?v @ rev ?pv)"
  proof -
    have "(\<lambda>a. interp M \<sigma> (Rep_tm a) \<rho> []) = sem M \<sigma> \<rho>"
      by (rule HOL.ext) (simp add: sem_rep)
    then show ?thesis
      by (simp add: skip_instLE dom_instLE[OF pos] interp_instLE comp_def)
  qed
  finally show "m_proj M S i ?v \<in> elts (sem M \<sigma> \<rho> \<tau>)" using 1 by (simp add: pr)
next
  fix S ctor np nf ps cty as i \<sigma> \<rho> and us :: "level list"
  assume st: "s_struct C S = Some (ctor, np, nf)" and ct: "s_const C ctor = Some (ps, cty)"
    and len: "length us = length ps" and las: "length as = np + nf" and i: "i < nf"
    and sp: "sem_spine M \<sigma> \<rho> (tInstL ps us cty) as"
  note D = structs_okD[OF ok st ct len]
  from ok have pr: "\<And>S i v. m_proj M S i v = projV i v" by (simp add: structs_ok_def)
  have "length as \<le> arity (Rep_tm (tInstL ps us cty))"
    using D(1) las by (simp add: tInstL.rep_eq)
  from sem_spine_rspine[OF sp this]
  have "rspine M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> (Rep_tm cty) [] (map (sem M \<sigma> \<rho>) as)"
    by (simp only: tInstL.rep_eq rspine_instLE)
  from D(3)[OF _ this] las
  have "sem M \<sigma> \<rho> (tApps (tConst ctor us) as) = tupV (drop np (map (sem M \<sigma> \<rho>) as))"
    by (simp add: sem_tApps)
  with las i show "m_proj M S i (sem M \<sigma> \<rho> (tApps (tConst ctor us) as)) = sem M \<sigma> \<rho> (as ! (np + i))"
    by (simp add: pr projV_tupV)
next
  fix S ctor np nf ps cty as as' v w \<sigma> \<rho> and us us' :: "level list"
  assume st: "s_struct C S = Some (ctor, np, nf)" and ct: "s_const C ctor = Some (ps, cty)"
    and len: "length us = length ps" and las: "length as = np"
    and len': "length us' = length ps" and las': "length as' = np"
    and v: "v \<in> elts (sem M \<sigma> \<rho> (tApps (tConst S us) as))"
    and w: "w \<in> elts (sem M \<sigma> \<rho> (tApps (tConst S us') as'))"
    and p: "\<forall>i < nf. m_proj M S i v = m_proj M S i w"
  from ok have pr: "\<And>S i v. m_proj M S i v = projV i v" by (simp add: structs_ok_def)
  from v have ne: "foldl aapp (m_const M S (map (evalL \<sigma>) us)) (map (sem M \<sigma> \<rho>) as) \<noteq> 0"
    by (auto simp: sem_tApps)
  from w have ne': "foldl aapp (m_const M S (map (evalL \<sigma>) us')) (map (sem M \<sigma> \<rho>) as') \<noteq> 0"
    by (auto simp: sem_tApps)
  from structs_okD(2)[OF ok st ct len _ ne, of \<rho>] las v
  have 1: "v \<in> elts (structE M (\<lambda>p. evalL \<sigma> (inst_params ps us p)) \<rho> (skip (Rep_tm cty) np)
      (rev (map (sem M \<sigma> \<rho>) as)) nf)" by (simp add: sem_tApps)
  from structs_okD(2)[OF ok st ct len' _ ne', of \<rho>] las' w
  have 2: "w \<in> elts (structE M (\<lambda>p. evalL \<sigma> (inst_params ps us' p)) \<rho> (skip (Rep_tm cty) np)
      (rev (map (sem M \<sigma> \<rho>) as')) nf)" by (simp add: sem_tApps)
  from 1 2 show "v = w" by (rule tuple_ext) (use p pr in simp)
qed

end
