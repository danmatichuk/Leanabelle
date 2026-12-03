theory CIC_Ctx_Code
  imports CIC_Tm_Code
begin

text \<open>
  Code generation for contexts (\<open>tctx\<close>). Every request is answered in the part of its context
  that its terms need (\<open>restrict\<close>, \<open>s_step\<close>): the variables of the request, the variables of
  their types, and so on (\<open>closeL\<close>). As defined, that closure is computed anew for every
  request, by a walk over the context. In the generated code a context keeps, with the type of
  each variable, the closure of that variable, as a sorted list; the closure of a request is
  then the union of the closures of its variables. A variable is added to a context
  (\<open>cext\<close>) above all that the context holds (\<open>tfresh\<close>), so the closures that are there already
  stay as they are. Nothing here concerns the logic: \<open>tctx\<close> is what it was, with this as its
  code representation.
\<close>

section \<open>Closures\<close>

text \<open>The variables that the variables \<open>S\<close> need, by the types \<open>nb\<close> gives (those that have one).\<close>
inductive_set reach :: "(fvarId \<Rightarrow> fvarId list option) \<Rightarrow> fvarId set \<Rightarrow> fvarId set"
  for nb S where
  start: "x \<in> S \<Longrightarrow> nb x \<noteq> None \<Longrightarrow> x \<in> reach nb S"
| step: "x \<in> reach nb S \<Longrightarrow> nb x = Some V \<Longrightarrow> y \<in> list.set V \<Longrightarrow> nb y \<noteq> None \<Longrightarrow> y \<in> reach nb S"

lemma reach_dom: "x \<in> reach nb S \<Longrightarrow> nb x \<noteq> None"
  by (induction rule: reach.induct) auto

lemma reach_least:
  assumes "\<And>x. x \<in> S \<Longrightarrow> nb x \<noteq> None \<Longrightarrow> x \<in> T"
    and "\<And>x V y. x \<in> T \<Longrightarrow> nb x = Some V \<Longrightarrow> y \<in> list.set V \<Longrightarrow> nb y \<noteq> None \<Longrightarrow> y \<in> T"
  shows "reach nb S \<subseteq> T"
proof
  fix x assume "x \<in> reach nb S"
  then show "x \<in> T" by (induction rule: reach.induct) (use assms in blast)+
qed

lemma reach_mono: "S \<subseteq> S' \<Longrightarrow> reach nb S \<subseteq> reach nb S'"
  by (rule reach_least) (auto intro: reach.intros)

lemma reach_UN: "reach nb S = (\<Union>x\<in>S. reach nb {x})"
proof
  show "reach nb S \<subseteq> (\<Union>x\<in>S. reach nb {x})"
    by (rule reach_least) (auto intro: reach.intros)
  show "(\<Union>x\<in>S. reach nb {x}) \<subseteq> reach nb S"
    using reach_mono[of "{_}" S nb] by blast
qed

text \<open>The closure of one variable: itself, and the closures of the variables of its type.\<close>
lemma reach_single:
  assumes "nb x = Some V"
  shows "reach nb {x} = insert x (reach nb (list.set V))"
proof
  show "reach nb {x} \<subseteq> insert x (reach nb (list.set V))"
    by (rule reach_least) (use assms in \<open>auto intro: reach.intros\<close>)
  have "x \<in> reach nb {x}" using assms by (auto intro: reach.start)
  moreover have "reach nb (list.set V) \<subseteq> reach nb {x}"
    by (rule reach_least) (use assms \<open>x \<in> reach nb {x}\<close> in \<open>auto intro: reach.intros\<close>)
  ultimately show "insert x (reach nb (list.set V)) \<subseteq> reach nb {x}" by blast
qed

text \<open>
  \<open>closeL\<close> finds the closure when its bound is at least the number of variables that have a
  type. The walk keeps: what it has found is in the closure, and so is what is still to be
  looked at, if it has a type; what the variables found need has been found or is still to be
  looked at; and the variables asked about are among those.
\<close>
lemma closeL_reach:
  assumes "finite {x. nb x \<noteq> None}"
    and "distinct acc"
    and "list.set acc \<subseteq> reach nb S0"
    and "\<forall>x\<in>list.set todo. nb x \<noteq> None \<longrightarrow> x \<in> reach nb S0"
    and "\<forall>x\<in>S0. nb x \<noteq> None \<longrightarrow> x \<in> list.set acc \<union> list.set todo"
    and "\<forall>z\<in>list.set acc. \<forall>V. nb z = Some V \<longrightarrow>
           (\<forall>y\<in>list.set V. nb y \<noteq> None \<longrightarrow> y \<in> list.set acc \<union> list.set todo)"
    and "card {x. nb x \<noteq> None} \<le> f + length acc"
  shows "list.set (closeL f nb todo acc) = reach nb S0"
  using assms
proof (induction f nb todo acc rule: closeL.induct)
  case (1 nb todo acc)
  have sub: "list.set acc \<subseteq> {x. nb x \<noteq> None}" using "1.prems"(3) reach_dom by blast
  from "1.prems"(2) have "card (list.set acc) = length acc" by (simp add: distinct_card)
  then have "list.set acc = {x. nb x \<noteq> None}"
    using card_seteq[OF "1.prems"(1) sub] "1.prems"(7) by simp
  with "1.prems"(3) reach_dom show ?case by auto
next
  case (2 f nb acc)
  have "reach nb S0 \<subseteq> list.set acc"
    by (rule reach_least) (use "2.prems" in auto)
  with "2.prems"(3) show ?case by simp
next
  case (3 f nb x todo acc)
  show ?case
  proof (cases "x \<in> list.set acc")
    case True
    have "list.set (closeL (Suc f) nb todo acc) = reach nb S0"
      by (rule "3.IH"(1)[OF True]) (use "3.prems" True in force)+
    with True show ?thesis by simp
  next
    case False
    show ?thesis
    proof (cases "nb x")
      case None
      have "list.set (closeL (Suc f) nb todo acc) = reach nb S0"
        by (rule "3.IH"(2)[OF False None]) (use "3.prems" None in force)+
      with False None show ?thesis by simp
    next
      case (Some V)
      have x: "x \<in> reach nb S0" using "3.prems"(4) Some by simp
      have V: "\<forall>y\<in>list.set V. nb y \<noteq> None \<longrightarrow> y \<in> reach nb S0"
        using x Some by (auto intro: reach.step)
      have "list.set (closeL f nb (V @ todo) (x # acc)) = reach nb S0"
        by (rule "3.IH"(3)[OF False Some]) (use "3.prems" False Some x V in force)+
      with False Some show ?thesis by simp
    qed
  qed
qed

lemma reach_none: "nb x = None \<Longrightarrow> reach nb {x} = {}"
proof -
  assume "nb x = None"
  then have "reach nb {x} \<subseteq> {}" by (intro reach_least) auto
  then show ?thesis by blast
qed

lemma reach_trans: "y \<in> reach nb S \<Longrightarrow> reach nb {y} \<subseteq> reach nb S"
  by (rule reach_least) (auto intro: reach.intros)

text \<open>A context that only keeps a part \<open>D\<close> that holds the closure has the same closure.\<close>
lemma reach_restrict:
  assumes "reach nb S \<subseteq> D"
  shows "reach (\<lambda>z. if z \<in> D then nb z else None) S = reach nb S"
proof
  show sub: "reach (\<lambda>z. if z \<in> D then nb z else None) S \<subseteq> reach nb S"
    by (rule reach_least) (auto intro: reach.intros split: if_splits)
  show "reach nb S \<subseteq> reach (\<lambda>z. if z \<in> D then nb z else None) S"
  proof (rule reach_least)
    fix x assume "x \<in> S" "nb x \<noteq> None"
    moreover from this have "x \<in> D" using assms by (auto intro: reach.start)
    ultimately show "x \<in> reach (\<lambda>z. if z \<in> D then nb z else None) S" by (auto intro: reach.start)
  next
    fix x V y assume x: "x \<in> reach (\<lambda>z. if z \<in> D then nb z else None) S" and xV: "nb x = Some V"
      and y: "y \<in> list.set V" "nb y \<noteq> None"
    have "x \<in> reach nb S" using x sub by blast
    then have "y \<in> reach nb S" using xV y by (auto intro: reach.step)
    then have "y \<in> D" using assms by blast
    moreover have "x \<in> D" using reach_dom[OF x] by (auto split: if_splits)
    ultimately show "y \<in> reach (\<lambda>z. if z \<in> D then nb z else None) S"
      using reach.step[OF x, of V y] xV y by auto
  qed
qed

text \<open>
  A variable \<open>x\<close> added with the variables \<open>V\<close>, where it had no type and no type holds it: the
  closures of the others stay, and its own is itself and the closure of \<open>V\<close>.
\<close>
lemma reach_add_other:
  assumes "nb x = None" "\<forall>z W. nb z = Some W \<longrightarrow> x \<notin> list.set W" "x \<notin> S"
  shows "reach (nb(x \<mapsto> V)) S = reach nb S"
proof
  show "reach (nb(x \<mapsto> V)) S \<subseteq> reach nb S"
  proof (rule reach_least)
    fix z W y assume z: "z \<in> reach nb S" "(nb(x \<mapsto> V)) z = Some W" "y \<in> list.set W"
      "(nb(x \<mapsto> V)) y \<noteq> None"
    from z(1) have "z \<noteq> x" using assms(1) reach_dom by blast
    with z assms(2) show "y \<in> reach nb S" by (auto intro: reach.step split: if_splits)
  qed (use assms in \<open>auto intro: reach.start split: if_splits\<close>)
  show "reach nb S \<subseteq> reach (nb(x \<mapsto> V)) S"
  proof (rule reach_least)
    fix z W y assume z: "z \<in> reach (nb(x \<mapsto> V)) S" "nb z = Some W" "y \<in> list.set W" "nb y \<noteq> None"
    then have "z \<noteq> x" "y \<noteq> x" using assms(1,2) by auto
    with z show "y \<in> reach (nb(x \<mapsto> V)) S" by (auto intro: reach.step)
  qed (use assms in \<open>auto intro: reach.start\<close>)
qed

lemma reach_add_self:
  assumes "nb x = None" "\<forall>z W. nb z = Some W \<longrightarrow> x \<notin> list.set W"
  shows "reach (nb(x \<mapsto> V)) {x} = insert x (reach nb (list.set V))"
proof
  show "reach (nb(x \<mapsto> V)) {x} \<subseteq> insert x (reach nb (list.set V))"
  proof (rule reach_least)
    fix z W y assume z: "z \<in> insert x (reach nb (list.set V))" "(nb(x \<mapsto> V)) z = Some W"
      "y \<in> list.set W" "(nb(x \<mapsto> V)) y \<noteq> None"
    show "y \<in> insert x (reach nb (list.set V))"
    proof (cases "z = x")
      case True
      with z show ?thesis by (auto intro: reach.start split: if_splits)
    next
      case False
      with z have zr: "z \<in> reach nb (list.set V)" "nb z = Some W" by auto
      moreover from this z(3) assms(2) have "y \<noteq> x" by auto
      ultimately show ?thesis using z(3,4) by (auto intro: reach.step)
    qed
  qed auto
  have x: "x \<in> reach (nb(x \<mapsto> V)) {x}" by (auto intro: reach.start)
  have "reach nb (list.set V) \<subseteq> reach (nb(x \<mapsto> V)) {x}"
  proof (rule reach_least)
    fix z assume "z \<in> list.set V" "nb z \<noteq> None"
    moreover from this have "z \<noteq> x" using assms(1) by auto
    ultimately show "z \<in> reach (nb(x \<mapsto> V)) {x}"
      using reach.step[OF x, of V z] by auto
  next
    fix z W y assume z: "z \<in> reach (nb(x \<mapsto> V)) {x}" "nb z = Some W" "y \<in> list.set W" "nb y \<noteq> None"
    then have "z \<noteq> x" "y \<noteq> x" using assms by auto
    with z show "y \<in> reach (nb(x \<mapsto> V)) {x}" by (auto intro: reach.step)
  qed
  with x show "insert x (reach nb (list.set V)) \<subseteq> reach (nb(x \<mapsto> V)) {x}" by blast
qed

section \<open>Contexts with closures\<close>

text \<open>
  The table of a context in code: the type of each variable and its closure. \<open>cwf\<close> says that the
  closures are right, that the number of the variables is \<open>n\<close>, and that the variables, and those
  of their types, are below the bound.
\<close>
type_synonym cmapc = "(fvarId, tm \<times> fvarId list) mapping"

definition cm_ty :: "cmapc \<Rightarrow> (fvarId, tm) mapping" where
  "cm_ty m = Mapping.map_values (\<lambda>_ p. fst p) m"

definition cm_nb :: "cmapc \<Rightarrow> fvarId \<Rightarrow> fvarId list option" where
  "cm_nb m x = map_option (\<lambda>p. tfvl (fst p)) (Mapping.lookup m x)"

definition cwf :: "cmapc \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "cwf m n b \<longleftrightarrow> finite (Mapping.keys m) \<and> n = card (Mapping.keys m) \<and>
     (\<forall>x A L. Mapping.lookup m x = Some (A, L) \<longrightarrow>
        x < b \<and> tMaxFV A < b \<and> sorted L \<and> distinct L \<and> list.set L = reach (cm_nb m) {x})"

lemma lookup_cm_ty: "Mapping.lookup (cm_ty m) x = map_option fst (Mapping.lookup m x)"
  by (simp add: cm_ty_def lookup_map_values)

lemma cm_nb_ty: "map_option tfvl (Mapping.lookup (cm_ty m) x) = cm_nb m x"
  by (simp add: lookup_cm_ty cm_nb_def option.map_comp comp_def)

lemma cm_nb_dom: "cm_nb m x \<noteq> None \<longleftrightarrow> x \<in> Mapping.keys m"
  by (auto simp: cm_nb_def keys_dom_lookup)

lemma tfvl_lt:
  assumes "y \<in> list.set (tfvl A)" "tMaxFV A < b"
  shows "y < b"
proof -
  from assms(1) have "y \<in> fvars (Rep_tm A)" by (simp add: tfvl_def tfvs.rep_eq)
  then have "y \<le> tMaxFV A" by (simp add: fvars_le_mfv tMaxFV.rep_eq)
  then show ?thesis using assms(2) by (rule le_less_trans)
qed

text \<open>
  The union of the closures of the variables \<open>L\<close>, as a sorted list. A variable that is in the
  union already is passed over: its closure is in it too. The variables are taken from the
  largest, whose closures are the largest.
\<close>
definition cl_step :: "cmapc \<Rightarrow> fvarId \<Rightarrow> fvarId list \<Rightarrow> fvarId list" where
  "cl_step m y acc = (if y \<in> list.set acc then acc else
     (case Mapping.lookup m y of Some (_, C) \<Rightarrow> umerge C acc | None \<Rightarrow> acc))"

definition cl_union :: "cmapc \<Rightarrow> fvarId list \<Rightarrow> fvarId list" where
  "cl_union m L = fold (cl_step m) (rev L) []"

definition cl_of :: "cmapc \<Rightarrow> fvarId \<Rightarrow> fvarId set" where
  "cl_of m y = (case Mapping.lookup m y of Some (_, C) \<Rightarrow> list.set C | None \<Rightarrow> {})"

lemma cl_union_gen:
  assumes "\<forall>y A C. Mapping.lookup m y = Some (A, C) \<longrightarrow>
      sorted C \<and> distinct C \<and> (\<forall>z\<in>list.set C. cl_of m z \<subseteq> list.set C)"
    and "sorted acc" "distinct acc" "\<forall>z\<in>list.set acc. cl_of m z \<subseteq> list.set acc"
  shows "list.set (fold (cl_step m) L acc) = list.set acc \<union> (\<Union>y\<in>list.set L. cl_of m y) \<and>
    sorted (fold (cl_step m) L acc) \<and> distinct (fold (cl_step m) L acc) \<and>
    (\<forall>z\<in>list.set (fold (cl_step m) L acc). cl_of m z \<subseteq> list.set (fold (cl_step m) L acc))"
  using assms(2-4)
proof (induction L arbitrary: acc)
  case Nil
  then show ?case by simp
next
  case (Cons y L)
  show ?case
  proof (cases "y \<in> list.set acc")
    case True
    with Cons.prems(3) have sub: "cl_of m y \<subseteq> list.set acc" by blast
    have eq: "fold (cl_step m) (y # L) acc = fold (cl_step m) L acc"
      using True by (simp add: cl_step_def)
    note IH = Cons.IH[OF Cons.prems]
    have h1: "list.set (fold (cl_step m) L acc) = list.set acc \<union> (\<Union>y\<in>list.set L. cl_of m y)"
      and h2: "sorted (fold (cl_step m) L acc)" and h3: "distinct (fold (cl_step m) L acc)"
      and h4: "\<forall>z\<in>list.set (fold (cl_step m) L acc). cl_of m z \<subseteq> list.set (fold (cl_step m) L acc)"
      using IH by blast+
    show ?thesis unfolding eq
    proof (intro conjI)
      show "list.set (fold (cl_step m) L acc) = list.set acc \<union> (\<Union>y\<in>list.set (y # L). cl_of m y)"
        using h1 sub by auto
    qed (fact h2 h3 h4)+
  next
    case False
    show ?thesis
    proof (cases "Mapping.lookup m y")
      case None
      then have e: "cl_of m y = {}" by (simp add: cl_of_def)
      have eq: "fold (cl_step m) (y # L) acc = fold (cl_step m) L acc"
        using False None by (simp add: cl_step_def)
      note IH = Cons.IH[OF Cons.prems]
      have h1: "list.set (fold (cl_step m) L acc) = list.set acc \<union> (\<Union>y\<in>list.set L. cl_of m y)"
        and h2: "sorted (fold (cl_step m) L acc)" and h3: "distinct (fold (cl_step m) L acc)"
        and h4: "\<forall>z\<in>list.set (fold (cl_step m) L acc). cl_of m z \<subseteq> list.set (fold (cl_step m) L acc)"
        using IH by blast+
      show ?thesis unfolding eq
      proof (intro conjI)
        show "list.set (fold (cl_step m) L acc) = list.set acc \<union> (\<Union>y\<in>list.set (y # L). cl_of m y)"
          using h1 e by auto
      qed (fact h2 h3 h4)+
    next
      case (Some p)
      obtain A C where p: "p = (A, C)" by (cases p)
      with Some assms(1) have C: "sorted C" "distinct C" "\<forall>z\<in>list.set C. cl_of m z \<subseteq> list.set C"
        by auto
      with Cons.prems have s: "sorted (umerge C acc)" "distinct (umerge C acc)"
        using umerge_sorted by blast+
      have c: "\<forall>z\<in>list.set (umerge C acc). cl_of m z \<subseteq> list.set (umerge C acc)"
        using C(3) Cons.prems(3) by (auto simp: umerge_set)
      have e: "cl_of m y = list.set C" using Some p by (simp add: cl_of_def)
      have eq: "fold (cl_step m) (y # L) acc = fold (cl_step m) L (umerge C acc)"
        using False Some p by (simp add: cl_step_def)
      note IH = Cons.IH[OF s c]
      have h1: "list.set (fold (cl_step m) L (umerge C acc)) = list.set (umerge C acc) \<union> (\<Union>y\<in>list.set L. cl_of m y)"
        and h2: "sorted (fold (cl_step m) L (umerge C acc))" and h3: "distinct (fold (cl_step m) L (umerge C acc))"
        and h4: "\<forall>z\<in>list.set (fold (cl_step m) L (umerge C acc)). cl_of m z \<subseteq> list.set (fold (cl_step m) L (umerge C acc))"
        using IH by blast+
      show ?thesis unfolding eq
      proof (intro conjI)
        show "list.set (fold (cl_step m) L (umerge C acc)) = list.set acc \<union> (\<Union>y\<in>list.set (y # L). cl_of m y)"
          using h1 e umerge_set by auto
      qed (fact h2 h3 h4)+
    qed
  qed
qed

lemma cl_of_reach: "cwf m n b \<Longrightarrow> cl_of m y = reach (cm_nb m) {y}"
  by (cases "Mapping.lookup m y") (auto simp: cwf_def cl_of_def reach_none cm_nb_def split: prod.splits)

lemma cl_union:
  assumes "cwf m n b"
  shows "list.set (cl_union m L) = reach (cm_nb m) (list.set L) \<and> sorted (cl_union m L) \<and>
    distinct (cl_union m L)"
proof -
  have sd: "\<forall>y A C. Mapping.lookup m y = Some (A, C) \<longrightarrow>
      sorted C \<and> distinct C \<and> (\<forall>z\<in>list.set C. cl_of m z \<subseteq> list.set C)"
  proof (intro allI impI)
    fix y A C assume l: "Mapping.lookup m y = Some (A, C)"
    with assms have "sorted C" "distinct C" "list.set C = reach (cm_nb m) {y}" by (auto simp: cwf_def)
    moreover have "\<forall>z\<in>list.set C. cl_of m z \<subseteq> list.set C"
      using calculation(3) reach_trans[of _ "cm_nb m" "{y}"] cl_of_reach[OF assms] by auto
    ultimately show "sorted C \<and> distinct C \<and> (\<forall>z\<in>list.set C. cl_of m z \<subseteq> list.set C)" by simp
  qed
  have "(\<Union>y\<in>list.set L. cl_of m y) = (\<Union>y\<in>list.set L. reach (cm_nb m) {y})"
    using cl_of_reach[OF assms] by simp
  with cl_union_gen[OF sd, of "[]" "rev L"] show ?thesis
    by (simp add: cl_union_def reach_UN[of _ "list.set L"])
qed

lemma cl_union_keys:
  assumes "cwf m n b"
  shows "list.set (cl_union m L) \<subseteq> Mapping.keys m"
proof
  fix x assume "x \<in> list.set (cl_union m L)"
  with cl_union[OF assms] have "x \<in> reach (cm_nb m) (list.set L)" by simp
  then have "cm_nb m x \<noteq> None" by (rule reach_dom)
  then show "x \<in> Mapping.keys m" using cm_nb_dom by blast
qed

lemma cwf_keys: "cwf m n b \<Longrightarrow> x \<in> Mapping.keys m \<Longrightarrow> x < b"
  by (auto simp: cwf_def keys_dom_lookup)

lemma cwf_types: "cwf m n b \<Longrightarrow> cm_nb m z = Some W \<Longrightarrow> y \<in> list.set W \<Longrightarrow> y < b"
  by (auto simp: cwf_def cm_nb_def intro: tfvl_lt)

lemma cwf_empty: "cwf Mapping.empty 0 b"
  by (simp add: cwf_def)

subsection \<open>Adding a variable above the bound\<close>

definition cm_ext_cl :: "cmapc \<Rightarrow> fvarId \<Rightarrow> tm \<Rightarrow> fvarId list" where
  "cm_ext_cl m x A = umerge (cl_union m (tfvl A)) [x]"

lemma cm_nb_update: "cm_nb (Mapping.update x (A, L) m) = (cm_nb m)(x \<mapsto> tfvl A)"
  by (rule HOL.ext) (simp add: cm_nb_def lookup_update')

lemma cwf_ext:
  assumes c: "cwf m n b" and x: "b \<le> x"
  shows "cwf (Mapping.update x (A, cm_ext_cl m x A) m) (Suc n) (max b (Suc (max x (tMaxFV A))))"
proof -
  let ?nb = "cm_nb m"
  have xk: "x \<notin> Mapping.keys m" using cwf_keys[OF c] x by fastforce
  then have nbx: "?nb x = None" by (simp add: cm_nb_dom[symmetric])
  have nw: "\<forall>z W. ?nb z = Some W \<longrightarrow> x \<notin> list.set W"
    using cwf_types[OF c] x by fastforce
  have u: "list.set (cl_union m (tfvl A)) = reach ?nb (list.set (tfvl A))"
    "sorted (cl_union m (tfvl A))" "distinct (cl_union m (tfvl A))"
    using cl_union[OF c] by auto
  have e: "sorted (cm_ext_cl m x A)" "distinct (cm_ext_cl m x A)"
    "list.set (cm_ext_cl m x A) = insert x (reach ?nb (list.set (tfvl A)))"
    using umerge_sorted[OF u(2,3), of "[x]"] u(1) by (auto simp: cm_ext_cl_def umerge_set)
  from c have fin: "finite (Mapping.keys m)" and n: "n = card (Mapping.keys m)"
    by (simp_all add: cwf_def)
  show ?thesis
    unfolding cwf_def
  proof (intro conjI)
    show "finite (Mapping.keys (Mapping.update x (A, cm_ext_cl m x A) m))" using fin by simp
    show "Suc n = card (Mapping.keys (Mapping.update x (A, cm_ext_cl m x A) m))"
      using fin n xk by simp
  next
    show "\<forall>y A0 L0. Mapping.lookup (Mapping.update x (A, cm_ext_cl m x A) m) y = Some (A0, L0) \<longrightarrow>
        y < max b (Suc (max x (tMaxFV A))) \<and> tMaxFV A0 < max b (Suc (max x (tMaxFV A))) \<and>
        sorted L0 \<and> distinct L0 \<and>
        list.set L0 = reach (cm_nb (Mapping.update x (A, cm_ext_cl m x A) m)) {y}"
    proof (intro allI impI)
    fix y A0 L0
    assume l: "Mapping.lookup (Mapping.update x (A, cm_ext_cl m x A) m) y = Some (A0, L0)"
    show "y < max b (Suc (max x (tMaxFV A))) \<and> tMaxFV A0 < max b (Suc (max x (tMaxFV A))) \<and>
        sorted L0 \<and> distinct L0 \<and>
        list.set L0 = reach (cm_nb (Mapping.update x (A, cm_ext_cl m x A) m)) {y}"
    proof (cases "y = x")
      case True
      from l True have "A0 = A \<and> L0 = cm_ext_cl m x A" by (auto simp: lookup_update')
      with True e show ?thesis
        by (simp add: cm_nb_update reach_add_self[OF nbx nw] less_max_iff_disj less_Suc_eq_le)
    next
      case False
      with l have l0: "Mapping.lookup m y = Some (A0, L0)" by (simp add: lookup_update')
      with c have "y < b" "tMaxFV A0 < b" "sorted L0" "distinct L0" "list.set L0 = reach ?nb {y}"
        by (auto simp: cwf_def)
      with False show ?thesis
        by (simp add: cm_nb_update reach_add_other[OF nbx nw] less_max_iff_disj)
    qed
    qed
  qed
qed

subsection \<open>Restricting to a closure\<close>

text \<open>The table of the variables \<open>K\<close> (sorted), made from its entries at once.\<close>
definition cm_sub :: "cmapc \<Rightarrow> fvarId list \<Rightarrow> cmapc" where
  "cm_sub m K = RBT_Mapping.Mapping (rbt_sorted_of (map (\<lambda>x. (x, the (Mapping.lookup m x))) K))"

lemma lookup_cm_sub:
  assumes "sorted K" "distinct K" "list.set K \<subseteq> Mapping.keys m"
  shows "Mapping.lookup (cm_sub m K) y = (if y \<in> list.set K then Mapping.lookup m y else None)"
proof -
  have "map fst (map (\<lambda>x. (x, the (Mapping.lookup m x))) K) = K" by (induction K) auto
  with assms(1,2) have "RBT.lookup (rbt_sorted_of (map (\<lambda>x. (x, the (Mapping.lookup m x))) K)) =
      map_of (map (\<lambda>x. (x, the (Mapping.lookup m x))) K)"
    by (simp add: lookup_rbt_sorted_of)
  then show ?thesis
    using assms(3) by (auto simp: cm_sub_def map_of_map_restrict restrict_map_def keys_dom_lookup)
qed

lemma cwf_restrict:
  assumes c: "cwf m n b" and K: "K = cl_union m L"
  shows "cwf (cm_sub m K) (length K) (rbound (cm_ty m) K)"
proof -
  let ?nb = "cm_nb m"
  have u: "list.set K = reach ?nb (list.set L)" "sorted K" "distinct K"
    using cl_union[OF c] K by auto
  have kk: "list.set K \<subseteq> Mapping.keys m" using cl_union_keys[OF c] K by simp
  note l = lookup_cm_sub[OF u(2,3) kk]
  have keys: "Mapping.keys (cm_sub m K) = list.set K"
    using kk by (auto simp: keys_dom_lookup l split: if_splits)
  have nb': "cm_nb (cm_sub m K) = (\<lambda>z. if z \<in> list.set K then ?nb z else None)"
    by (rule HOL.ext) (simp add: cm_nb_def l)
  show ?thesis
    unfolding cwf_def
  proof (intro conjI)
    show "finite (Mapping.keys (cm_sub m K))" using keys by simp
    show "length K = card (Mapping.keys (cm_sub m K))" using keys u(3) by (simp add: distinct_card)
  next
    show "\<forall>y A0 L0. Mapping.lookup (cm_sub m K) y = Some (A0, L0) \<longrightarrow>
        y < rbound (cm_ty m) K \<and> tMaxFV A0 < rbound (cm_ty m) K \<and>
        sorted L0 \<and> distinct L0 \<and> list.set L0 = reach (cm_nb (cm_sub m K)) {y}"
    proof (intro allI impI)
    fix y A0 L0 assume "Mapping.lookup (cm_sub m K) y = Some (A0, L0)"
    then have yK: "y \<in> list.set K" and ly: "Mapping.lookup m y = Some (A0, L0)"
      by (simp_all add: l split: if_splits)
    from c ly have "sorted L0" "distinct L0" "list.set L0 = reach ?nb {y}" by (auto simp: cwf_def)
    moreover have "Suc (max y (tMaxFV A0)) \<le> rbound (cm_ty m) K"
      using rbound_fold_mem[OF yK, of "cm_ty m" A0 0] ly by (simp add: rbound_def lookup_cm_ty)
    moreover have "reach ?nb {y} \<subseteq> list.set K"
      using reach_trans[of y ?nb "list.set L"] yK u(1) by simp
    ultimately show "y < rbound (cm_ty m) K \<and> tMaxFV A0 < rbound (cm_ty m) K \<and>
        sorted L0 \<and> distinct L0 \<and> list.set L0 = reach (cm_nb (cm_sub m K)) {y}"
      by (simp add: nb' reach_restrict Suc_le_eq)
    qed
  qed
qed

text \<open>The bound of a restriction depends on the set of the variables kept only.\<close>
lemma rbound_set:
  assumes "list.set K = list.set K'"
  shows "rbound m K = rbound m K'"
proof -
  interpret comp_fun_idem
    "\<lambda>x b. case Mapping.lookup m x of Some A \<Rightarrow> max b (Suc (max x (tMaxFV A))) | None \<Rightarrow> b"
    by unfold_locales (auto simp: fun_eq_iff max.left_commute split: option.splits)
  show ?thesis
    using assms by (simp add: rbound_def fold_set_fold[symmetric])
qed

text \<open>The bound of a restriction, from the table of the context directly.\<close>
definition rbound_c :: "cmapc \<Rightarrow> fvarId list \<Rightarrow> nat" where
  "rbound_c m K = rbound (cm_ty m) K"

lemma rbound_c_code [code]:
  "rbound_c m K = fold (\<lambda>x b. case Mapping.lookup m x of
     Some (A, _) \<Rightarrow> max b (Suc (max x (tMaxFV A))) | None \<Rightarrow> b) K 0"
  unfolding rbound_c_def rbound_def
  by (intro fold_cong refl) (auto simp: fun_eq_iff lookup_cm_ty split: option.splits)

section \<open>The representation of contexts\<close>

datatype crep = CR (cr_map: cmapc) (cr_n: nat) (cr_b: nat) (cr_g: bool)

text \<open>Where \<open>cr_g\<close> holds, the closures are kept (\<open>cwf\<close>); otherwise they are not used.\<close>
typedef ctxr = "{r :: crep. cr_g r \<longrightarrow> cwf (cr_map r) (cr_n r) (cr_b r)}"
  morphisms crep Abs_ctxr
  by (rule exI[of _ "CR Mapping.empty 0 0 False"]) simp

setup_lifting type_definition_ctxr

lift_definition ctxr_bad :: "(fvarId, tm) mapping \<Rightarrow> nat \<Rightarrow> ctxr" is
  "\<lambda>m b. CR (Mapping.map_values (\<lambda>_ A. (A, [])) m) 0 b False"
  by simp

lift_definition ctxr_nil :: ctxr is "CR Mapping.empty 0 0 True"
  by (simp add: cwf_empty)

lift_definition ctxr_ext :: "fvarId \<Rightarrow> tm \<Rightarrow> ctxr \<Rightarrow> ctxr" is
  "\<lambda>x A r. if cr_g r \<and> cr_b r \<le> x
     then CR (Mapping.update x (A, cm_ext_cl (cr_map r) x A) (cr_map r)) (Suc (cr_n r))
       (max (cr_b r) (Suc (max x (tMaxFV A)))) True
     else CR (Mapping.update x (A, []) (cr_map r)) 0 (max (cr_b r) (Suc (max x (tMaxFV A)))) False"
  by (auto intro: cwf_ext)

lift_definition ctxr_restrict :: "fvarId list \<Rightarrow> ctxr \<Rightarrow> ctxr" is
  "\<lambda>L r. if cr_g r then (let K = cl_union (cr_map r) L in
     CR (cm_sub (cr_map r) K) (length K) (rbound_c (cr_map r) K) True) else r"
  by (auto simp: Let_def rbound_c_def intro: cwf_restrict)

definition ctx_of :: "ctxr \<Rightarrow> tctx" where
  "ctx_of r = Ctx (cm_ty (cr_map (crep r))) (cr_b (crep r))"

code_datatype ctx_of

lemma cm_ty_update: "cm_ty (Mapping.update x (A, L) m) = Mapping.update x A (cm_ty m)"
  by (rule mapping_eqI) (simp add: lookup_cm_ty lookup_update')

lemma Ctx_code [code]: "Ctx m b = ctx_of (ctxr_bad m b)"
proof -
  have "cm_ty (Mapping.map_values (\<lambda>_ A. (A, [])) m) = m"
    by (rule mapping_eqI) (simp add: lookup_cm_ty lookup_map_values option.map_comp comp_def option.map_ident)
  then show ?thesis by (simp add: ctx_of_def ctxr_bad.rep_eq)
qed

lemma tctx_sel_code [code]:
  "cmap (ctx_of r) = cm_ty (cr_map (crep r))"
  "cbound (ctx_of r) = cr_b (crep r)"
  by (simp_all add: ctx_of_def)

lemma cnil_code [code]: "cnil = ctx_of ctxr_nil"
proof -
  have "cm_ty Mapping.empty = Mapping.empty" by (rule mapping_eqI) (simp add: lookup_cm_ty)
  then show ?thesis by (simp add: cnil_def ctx_of_def ctxr_nil.rep_eq)
qed

lemma cext_code [code]: "cext x A (ctx_of r) = ctx_of (ctxr_ext x A r)"
  by (simp add: cext_def ctx_of_def ctxr_ext.rep_eq cm_ty_update)

lemma ctx_ty_code [code]:
  "ctx_ty (ctx_of r) x = map_option fst (Mapping.lookup (cr_map (crep r)) x)"
  by (simp add: ctx_ty_def ctx_of_def lookup_cm_ty)

lemma hash_tctx_ctx_code [code]:
  "hash_tctx (ctx_of r) = fold (\<lambda>x h. (case Mapping.lookup (cr_map (crep r)) x of
       Some (A, _) \<Rightarrow> hmod (h * 31 + integer_of_nat x * 7 + hash_tm A)
     | None \<Rightarrow> h))
     (Mapping.ordered_keys (cr_map (crep r))) (integer_of_nat (cr_b (crep r)) + 1)"
proof -
  have k: "Mapping.ordered_keys (cm_ty m) = Mapping.ordered_keys m" for m
    by (simp add: ordered_keys_def cm_ty_def keys_map_values)
  show ?thesis
    unfolding hash_tctx_code ctx_of_def tctx.sel k
    by (intro fold_cong refl) (auto simp: fun_eq_iff lookup_cm_ty split: option.splits)
qed

subsection \<open>Restricting\<close>

text \<open>A restriction, and whether it left something out.\<close>
definition restrict_shr :: "tctx \<Rightarrow> fvarId list \<Rightarrow> tctx \<times> bool" where
  "restrict_shr \<Gamma> L = (let \<Gamma>' = restrict \<Gamma> (list.set L) in (\<Gamma>', shrinks \<Gamma>' \<Gamma>))"

lemma restrict_good:
  assumes c: "cwf m n b"
  shows "restrict (Ctx (cm_ty m) b) (list.set L) =
      Ctx (cm_ty (cm_sub m (cl_union m L))) (rbound (cm_ty m) (cl_union m L)) \<and>
    (shrinks (Ctx (cm_ty (cm_sub m (cl_union m L))) (rbound (cm_ty m) (cl_union m L))) (Ctx (cm_ty m) b) \<longleftrightarrow>
      length (cl_union m L) \<noteq> n \<or> rbound (cm_ty m) (cl_union m L) \<noteq> b)"
proof -
  let ?C = "cl_union m L"
  let ?W = "closeL b (cm_nb m) (sorted_list_of_set (list.set L)) []"
  have dom: "{x. cm_nb m x \<noteq> None} = Mapping.keys m" using cm_nb_dom by blast
  have fin: "finite {x. cm_nb m x \<noteq> None}"
    using c dom by (simp add: cwf_def)
  have "{x. cm_nb m x \<noteq> None} \<subseteq> {..<b}"
    using cwf_keys[OF c] dom by auto
  then have card: "card {x. cm_nb m x \<noteq> None} \<le> b"
    using card_mono[of "{..<b}"] by fastforce
  have K0: "list.set ?W = reach (cm_nb m) (list.set L)"
    by (rule closeL_reach[OF fin]) (use card in \<open>auto intro: reach.start\<close>)
  have u: "list.set ?C = reach (cm_nb m) (list.set L)" "sorted ?C" "distinct ?C"
    using cl_union[OF c] by auto
  have kk: "list.set ?C \<subseteq> Mapping.keys m" using cl_union_keys[OF c] .
  have nb: "(\<lambda>x. map_option tfvl (Mapping.lookup (cm_ty m) x)) = cm_nb m"
    by (rule HOL.ext) (rule cm_nb_ty)
  have f: "Mapping.filter (\<lambda>x _. x \<in> list.set ?C) (cm_ty m) = cm_ty (cm_sub m ?C)"
    by (rule mapping_eqI)
      (auto simp: Mapping.lookup_filter lookup_cm_ty lookup_cm_sub[OF u(2,3) kk] split: option.splits)
  have r: "restrict (Ctx (cm_ty m) b) (list.set L) = Ctx (cm_ty (cm_sub m ?C)) (rbound (cm_ty m) ?C)"
    using K0 u(1) f rbound_set[of ?W ?C "cm_ty m"] by (simp add: restrict_def nb Let_def)
  have keys: "Mapping.keys (cm_ty (cm_sub m ?C)) = list.set ?C"
    using kk by (auto simp: cm_ty_def keys_dom_lookup lookup_map_values lookup_cm_sub[OF u(2,3) kk]
      split: if_splits)
  from c have n: "n = card (Mapping.keys m)" and fk: "finite (Mapping.keys m)" by (simp_all add: cwf_def)
  have "Mapping.keys m \<subseteq> list.set ?C \<longleftrightarrow> length ?C = n"
  proof
    assume "Mapping.keys m \<subseteq> list.set ?C"
    with kk have "Mapping.keys m = list.set ?C" by blast
    with n u(3) show "length ?C = n" by (simp add: distinct_card)
  next
    assume "length ?C = n"
    with n u(3) have "card (list.set ?C) = card (Mapping.keys m)" by (simp add: distinct_card)
    with card_subset_eq[OF fk kk] show "Mapping.keys m \<subseteq> list.set ?C" by simp
  qed
  with r keys show ?thesis
    by (simp add: shrinks_def cm_ty_def keys_map_values)
qed

lemma restrict_shr_code [code]:
  "restrict_shr (ctx_of r) L = (if cr_g (crep r)
     then (let r' = ctxr_restrict L r in
       (ctx_of r', cr_n (crep r') \<noteq> cr_n (crep r) \<or> cr_b (crep r') \<noteq> cr_b (crep r)))
     else (let \<Gamma>' = restrict (ctx_of r) (list.set L) in (\<Gamma>', shrinks \<Gamma>' (ctx_of r))))"
proof (cases "cr_g (crep r)")
  case True
  then have c: "cwf (cr_map (crep r)) (cr_n (crep r)) (cr_b (crep r))"
    using crep[of r] by simp
  show ?thesis
    using True restrict_good[OF c, of L]
    by (simp add: restrict_shr_def ctx_of_def ctxr_restrict.rep_eq Let_def rbound_c_def)
qed (simp add: restrict_shr_def Let_def)

lemma set_req_fvl: "list.set (req_fvl r) = req_fvs r"
  by (cases r) (simp_all add: tfvl_def umerge_set tfvs.rep_eq)

lemma s_step_ctx_code [code]:
  "s_step C k r = (case restrict_shr (req_ctx r) (req_fvl r) of
     (\<Gamma>', s) \<Rightarrow> if s then k (req_with \<Gamma>' r) else s_dispatch C k r)"
  by (simp add: s_step_def restrict_shr_def Let_def set_req_fvl)

lemma req_norm_ctx_code [code]:
  "req_norm r = req_with (fst (restrict_shr (req_ctx r) (req_fvl r))) r"
  by (simp add: req_norm_def restrict_shr_def Let_def set_req_fvl)

subsection \<open>Restricting once\<close>

text \<open>
  A request is restricted before the cache is consulted (\<open>req_norm\<close>), and its answer is
  computed from the restricted request (\<open>s_step\<close>), which restricts it again. Where the
  closures are kept, that second restriction leaves nothing out: the closure of the same
  variables in the restricted context is the same. \<open>restrict_again_ok\<close> says so, and then the
  cache computes the answer by \<open>s_dispatch\<close> directly.
\<close>
definition restrict_again_ok :: "tctx \<Rightarrow> fvarId list \<Rightarrow> bool" where
  "restrict_again_ok \<Gamma> L \<longleftrightarrow> \<not> snd (restrict_shr (fst (restrict_shr \<Gamma> L)) L)"

lemma rbound_agree:
  assumes "\<forall>x\<in>list.set K. Mapping.lookup m1 x = Mapping.lookup m2 x"
  shows "rbound m1 K = rbound m2 K"
  unfolding rbound_def using assms by (intro fold_cong refl) (auto simp: fun_eq_iff)

lemma restrict_again:
  fixes L :: "fvarId list"
  assumes c: "cwf m n b"
  defines "K \<equiv> cl_union m L"
  shows "length (cl_union (cm_sub m K) L) = length K \<and>
    rbound_c (cm_sub m K) (cl_union (cm_sub m K) L) = rbound_c m K"
proof -
  have u: "list.set K = reach (cm_nb m) (list.set L)" "sorted K" "distinct K"
    using cl_union[OF c] by (auto simp: K_def)
  have kk: "list.set K \<subseteq> Mapping.keys m" using cl_union_keys[OF c] by (simp add: K_def)
  have c': "cwf (cm_sub m K) (length K) (rbound (cm_ty m) K)"
    using cwf_restrict[OF c] by (simp add: K_def)
  have nb': "cm_nb (cm_sub m K) = (\<lambda>z. if z \<in> list.set K then cm_nb m z else None)"
    by (rule HOL.ext) (simp add: cm_nb_def lookup_cm_sub[OF u(2,3) kk])
  have u': "list.set (cl_union (cm_sub m K) L) = reach (cm_nb (cm_sub m K)) (list.set L)"
    "distinct (cl_union (cm_sub m K) L)"
    using cl_union[OF c'] by auto
  have same: "list.set (cl_union (cm_sub m K) L) = list.set K"
    using u'(1) u(1) by (simp add: nb' reach_restrict)
  then have "length (cl_union (cm_sub m K) L) = length K"
    using u'(2) u(3) distinct_card by metis
  moreover have "rbound (cm_ty (cm_sub m K)) (cl_union (cm_sub m K) L) = rbound (cm_ty (cm_sub m K)) K"
    using same by (rule rbound_set)
  moreover have "rbound (cm_ty (cm_sub m K)) K = rbound (cm_ty m) K"
    by (rule rbound_agree) (simp add: lookup_cm_ty lookup_cm_sub[OF u(2,3) kk])
  ultimately show ?thesis by (simp add: rbound_c_def)
qed

lemma restrict_again_ok_code [code]:
  "restrict_again_ok (ctx_of r) L =
     (cr_g (crep r) \<or> \<not> snd (restrict_shr (fst (restrict_shr (ctx_of r) L)) L))"
proof (cases "cr_g (crep r)")
  case True
  let ?m = "cr_map (crep r)"
  let ?K = "cl_union ?m L"
  have c: "cwf ?m (cr_n (crep r)) (cr_b (crep r))" using crep[of r] True by simp
  have r1: "crep (ctxr_restrict L r) = CR (cm_sub ?m ?K) (length ?K) (rbound_c ?m ?K) True"
    using True by (simp add: ctxr_restrict.rep_eq Let_def)
  have r2: "crep (ctxr_restrict L (ctxr_restrict L r)) =
      CR (cm_sub (cm_sub ?m ?K) (cl_union (cm_sub ?m ?K) L)) (length (cl_union (cm_sub ?m ?K) L))
        (rbound_c (cm_sub ?m ?K) (cl_union (cm_sub ?m ?K) L)) True"
    using r1 by (simp add: ctxr_restrict.rep_eq Let_def)
  have "\<not> snd (restrict_shr (fst (restrict_shr (ctx_of r) L)) L)"
    using True r1 r2 restrict_again[OF c, of L] by (simp add: restrict_shr_code Let_def)
  with True show ?thesis by (simp add: restrict_again_ok_def)
qed (simp add: restrict_again_ok_def)

lemma req_fvl_with [simp]: "req_fvl (req_with \<Gamma> r) = req_fvl r"
  by (cases r) simp_all

lemma req_ctx_with [simp]: "req_ctx (req_with \<Gamma> r) = \<Gamma>"
  by (cases r) simp_all

lemma schk_m_ctx_eq:
  "schk_m T C r = (case restrict_shr (req_ctx r) (req_fvl r) of (\<Gamma>', _) \<Rightarrow>
     (let r' = req_with \<Gamma>' r; ok = restrict_again_ok (req_ctx r) (req_fvl r) in
      smemo T (hash_req r')
        (\<lambda>_. if ok then s_dispatch C (schk_m T C) r' else s_step C (schk_m T C) r') r'))"
proof -
  obtain \<Gamma>' s where p: "restrict_shr (req_ctx r) (req_fvl r) = (\<Gamma>', s)" by (cases "restrict_shr (req_ctx r) (req_fvl r)")
  let ?r' = "req_with \<Gamma>' r"
  have n: "schk C r = schk C ?r'"
    using schk_norm[of C r] p by (simp add: req_norm_ctx_code)
  also have "\<dots> = s_step C (schk C) ?r'" by (subst schk.simps) (rule refl)
  finally have e: "schk C r = s_step C (schk C) ?r'" .
  have "restrict_again_ok (req_ctx r) (req_fvl r) \<Longrightarrow> s_step C (schk C) ?r' = s_dispatch C (schk C) ?r'"
    using p by (auto simp: restrict_again_ok_def s_step_ctx_code split: prod.splits)
  with e p show ?thesis by (simp add: schk_m_def smemo_def Let_def)
qed

text \<open>
  For measuring (\<open>lean_memo_measure\<close>): \<open>ctx_seen\<close> is the identity; in code it records the hash
  and the size of each context that a request is looked up in (\<open>Lean_Memo.seen_ctx\<close>), both
  computed only when measuring.
\<close>
definition ctx_seen :: "(unit \<Rightarrow> integer \<times> integer) \<Rightarrow> tctx \<Rightarrow> tctx" where
  "ctx_seen f \<Gamma> = \<Gamma>"

code_printing
  constant ctx_seen \<rightharpoonup> (SML) "(fn f => fn c => (Lean'_Memo.seen'_ctx f; c))"

lemma schk_m_ctx_code [code]:
  "schk_m T C r = (case restrict_shr (req_ctx r) (req_fvl r) of (\<Gamma>', _) \<Rightarrow>
     (let r' = req_with (ctx_seen (\<lambda>_. (hash_tctx \<Gamma>', integer_of_nat (Mapping.size (cmap \<Gamma>')))) \<Gamma>') r;
          ok = restrict_again_ok (req_ctx r) (req_fvl r) in
      smemo T (hash_req r')
        (\<lambda>_. if ok then s_dispatch C (schk_m T C) r' else s_step C (schk_m T C) r') r'))"
  unfolding ctx_seen_def by (rule schk_m_ctx_eq)

section \<open>The cache of the requests, by context\<close>

text \<open>
  The cache of the checker keeps an answer for each request, and a request holds its context, made
  anew by the restriction for every request: so every entry held its own copy of a context that
  most other entries share. Here the cache is in two levels (\<open>smemo2\<close>): the contexts, each once,
  and for each of them the requests in it, without their context (\<open>req_with cnil\<close>). In the
  logic \<open>smemo2 T hc c hk k f\<close> is \<open>f ()\<close>.
\<close>
datatype ('c, 'k, 'v) stab2 = STab2

definition smemo2 :: "('c, 'k, 'v) stab2 \<Rightarrow> integer \<Rightarrow> 'c \<Rightarrow> integer \<Rightarrow> 'k \<Rightarrow> (unit \<Rightarrow> 'v) \<Rightarrow> 'v" where
  "smemo2 T hc c hk k f = f ()"

definition new_stab2 :: "unit \<Rightarrow> (tctx, req, resp option) stab2" where
  "new_stab2 u = STab2"

definition schk_m2 :: "(tctx, req, resp option) stab2 \<Rightarrow> senv \<Rightarrow> req \<Rightarrow> resp option" where
  "schk_m2 T C = schk C"

code_printing
  code_module SMemo2 \<rightharpoonup> (SML) \<open>
structure SMemo2 =
struct
  (*a hash table: its buckets, and the number of entries (one-element arrays as mutable cells)*)
  type 'e htab = {arr: (IntInf.int * 'e) list array array, count: int array};
  fun new_htab n : 'e htab = {arr = Array.array (1, Array.array (n, [])), count = Array.array (1, 0)};
  fun slot n h = IntInf.toInt (IntInf.mod (h, IntInf.fromInt n));
  val max_buckets = 2097152;
  fun lookup ({arr, ...}: 'e htab) h (match: 'e -> bool) =
    let
      val a = Array.sub (arr, 0);
      fun find [] = NONE
        | find ((h', e) :: rest) = if h' = h andalso match e then SOME e else find rest;
    in find (Array.sub (a, slot (Array.length a) h)) end;
  fun insert ({arr, count}: 'e htab) h e =
    let
      val c = Array.sub (count, 0);
      val a0 = Array.sub (arr, 0);
      val a =
        (*no more buckets than hashes spread over (they are below about a million), and within
          the arrays that Poly/ML allows*)
        if c < 2 * Array.length a0 orelse Array.length a0 >= max_buckets then a0
        else
          let
            val n = 4 * Array.length a0;
            val a' = Array.array (n, []);
            val _ = Array.app (List.app (fn x as (h', _) =>
              let val i = slot n h' in Array.update (a', i, x :: Array.sub (a', i)) end)) a0;
          in Array.update (arr, 0, a'); a' end;
      val i = slot (Array.length a) h;
    in Array.update (a, i, (h, e) :: Array.sub (a, i)); Array.update (count, 0, c + 1) end;
  (*the entries with the hash for which pred holds are taken out*)
  fun remove ({arr, count}: 'e htab) h (pred: 'e -> bool) =
    let
      val a = Array.sub (arr, 0);
      val i = slot (Array.length a) h;
      val b = Array.sub (a, i);
      val b' = filter_out (fn (h', e) => h' = h andalso pred e) b;
      val d = length b - length b';
    in
      if d > 0 then (Array.update (a, i, b'); Array.update (count, 0, Array.sub (count, 0) - d))
      else ()
    end;

  (*the contexts, each with its table of requests (each answer with a flag: whether it was found
    again); the entries in all; for a request that is not stored yet, how often it was asked (by
    the hashes of context and request, which may coincide for different ones: then they share the
    count); the depth of the requests in progress; and the stored answers that were not found
    again yet, newest first, with their depth and how to take them out (with their number)*)
  type ('c, 'k, 'v) tab =
    {ctxs: ('c * ('k * ('v * bool array)) htab) htab, total: int array, seen: int array htab,
     depth: int array, log: (int * bool array * (unit -> unit)) list array, logn: int array};
  fun new () : ('c, 'k, 'v) tab =
    {ctxs = new_htab 64, total = Array.array (1, 0), seen = new_htab 64,
     depth = Array.array (1, 0), log = Array.array (1, []), logn = Array.array (1, 0)};
  (*Whether a request that is asked again should be stored now: always if Lean_Memo.after is 0
    (lean_memo_after); otherwise once it has been asked that many times before.*)
  fun store_now (seen: int array htab) (hc: IntInf.int) (hk: IntInf.int) =
    let val n = ! Lean_Memo.after in
      n <= 0 orelse
      (let val h = hc * 1000003 + hk in
        (case lookup seen h (K true) of
          SOME a => let val m = Array.sub (a, 0) in
              if m >= n then true else (Array.update (a, 0, m + 1); false) end
        | NONE => (insert seen h (Array.array (1, 1)); n <= 0))
      end)
    end;
  (*Once the answer of a request at depth d is stored, the answers stored while it was computed
    that were not found again and are deeper than d + Lean_Memo.evict (lean_memo_evict) are taken
    out: they were asked for this answer, which is stored now (off if negative). The others wait
    for the requests above; an answer that is found again stays.*)
  fun evict ({log, logn, total, ...}: ('c, 'k, 'v) tab) (s: int) (d: int) =
    let
      val w = ! Lean_Memo.evict;
      val n = Array.sub (logn, 0);
      val newer = take (n - s) (Array.sub (log, 0));
      val older = drop (n - s) (Array.sub (log, 0));
      fun keep (x as (dep, hit, rm)) =
        if Array.sub (hit, 0) then false
        else if w >= 0 andalso dep > d + w then
          (rm (); Array.update (total, 0, Array.sub (total, 0) - 1); false)
        else true;
      val kept = filter keep newer;
    in Array.update (log, 0, kept @ older); Array.update (logn, 0, s + length kept) end;
  fun memo (tab as {ctxs, total, seen, depth, log, logn}: (''c, ''k, 'v) tab)
      (hc: IntInf.int) (c: ''c) (hk: IntInf.int) (k: ''k) (f: unit -> 'v) : 'v =
    let
      (*the context's table, looked up once*)
      val ctab = (case lookup ctxs hc (fn (c', _) => c' = c) of SOME (_, t) => SOME t | NONE => NONE);
      val found =
        (case ctab of
          SOME t => (case lookup t hk (fn (k', _) => k' = k) of SOME (_, vh) => SOME vh | NONE => NONE)
        | NONE => NONE);
    in
      (case found of
        SOME (v, hit) => (Array.update (hit, 0, true); v)
      | NONE =>
          if ! Lean_Memo.after > 0 andalso not (store_now seen hc hk) then f ()
          else
            let
              val d = Array.sub (depth, 0);
              val s = Array.sub (logn, 0);
              val _ = Array.update (depth, 0, d + 1);
              val v = Exn.release (Exn.capture f () before Array.update (depth, 0, d));
              val inner =
                (case (case ctab of SOME t => SOME t | NONE =>
                        (case lookup ctxs hc (fn (c', _) => c' = c) of SOME (_, t) => SOME t | NONE => NONE)) of
                  SOME t => t
                | NONE =>
                    let
                      val t = new_htab 8;
                      val _ = insert ctxs hc (c, t);
                      val n = Array.sub (#count ctxs, 0);
                      val _ = if n > ! Lean_Memo.max_contexts then Lean_Memo.max_contexts := n else ();
                    in t end);
              val hit = Array.array (1, false);
              val _ = insert inner hk (k, (v, hit));
              val n = Array.sub (total, 0) + 1;
              val _ = Array.update (total, 0, n);
              val _ = if n > ! Lean_Memo.max_entries then Lean_Memo.max_entries := n else ();
              val _ = if ! Lean_Memo.evict >= 0 then evict tab s (d + 1) else ();
              val _ =
                if ! Lean_Memo.evict >= 0 then
                  (Array.update (log, 0, (d + 1, hit,
                      fn () => remove inner hk (fn (_, (_, h')) => PolyML.pointerEq (h', hit))) :: Array.sub (log, 0));
                   Array.update (logn, 0, Array.sub (logn, 0) + 1))
                else ();
            in v end)
    end;
end;
\<close>
| type_constructor stab2 \<rightharpoonup> (SML) "(_, _, _) SMemo2.tab"
| constant STab2 \<rightharpoonup> (SML) "(SMemo2.new ())"
| constant new_stab2 \<rightharpoonup> (SML) "SMemo2.new"
| constant smemo2 \<rightharpoonup> (SML) "SMemo2.memo"

text \<open>
  Requests that are answered at once, without a recursive call, and are not worth a place in the
  cache: weak head normal forms of terms that are normal already. (Measured on a proof of Mathlib,
  CommAlgCat.instMonoidalCategory._proof_12: such entries were hardly ever found again, and
  without them it fits in the memory of the 32-bit platform.)
\<close>
definition no_memo :: "req \<Rightarrow> bool" where
  "no_memo r = (case r of
      RWhnf d \<Gamma> e \<Rightarrow> (case tview e of
          VLam A b \<Rightarrow> True | VPi A b \<Rightarrow> True | VSort u \<Rightarrow> True | VLit l \<Rightarrow> True | VFVar x \<Rightarrow> True
        | _ \<Rightarrow> False)
    | _ \<Rightarrow> False)"

lemma schk_m2_code [code]:
  "schk_m2 T C r = (case restrict_shr (req_ctx r) (req_fvl r) of (\<Gamma>', _) \<Rightarrow>
     (let r' = req_with \<Gamma>' r; ok = restrict_again_ok (req_ctx r) (req_fvl r); k = req_with cnil r in
      if no_memo r then (if ok then s_dispatch C (schk_m2 T C) r' else s_step C (schk_m2 T C) r') else
      smemo2 T (hash_tctx \<Gamma>') \<Gamma>' (hash_req k) k
        (\<lambda>_. if ok then s_dispatch C (schk_m2 T C) r' else s_step C (schk_m2 T C) r')))"
proof -
  have "schk C r = (case restrict_shr (req_ctx r) (req_fvl r) of (\<Gamma>', _) \<Rightarrow>
     (let r' = req_with \<Gamma>' r; ok = restrict_again_ok (req_ctx r) (req_fvl r) in
      if ok then s_dispatch C (schk C) r' else s_step C (schk C) r'))"
    using schk_m_ctx_eq[of SMemo_Tab C r, unfolded schk_m_def smemo_def] by simp
  then show ?thesis by (simp add: schk_m2_def smemo2_def Let_def split: prod.splits)
qed

declare [[code drop: schk]]

lemma schk_code2 [code]: "schk C r = schk_m2 (new_stab2 ()) C r"
  by (simp add: schk_m2_def)

end
