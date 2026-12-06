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
  logic \<open>smemo2 T eqc hc c eqk hk k d bad f\<close> is \<open>f ()\<close>; \<open>d\<close> and \<open>bad\<close> are for \<open>Lean_Debug\<close>.
\<close>
datatype ('c, 'k, 'v) stab2 = STab2

text \<open>
  For finding out why a declaration does not check, or what a check that does not end is doing
  (\<open>Lean_Debug\<close>, on with the system option \<open>lean_debug_dir\<close>): a short description of a request,
  its kind and the head constants of its terms, and whether an answer is a failure. They are only
  computed when the debugging is on.
\<close>
primrec xhead :: "cexpr \<Rightarrow> String.literal" where
  "xhead (XBVar _) = STR ''#bvar''"
| "xhead (XFVar _) = STR ''#fvar''"
| "xhead (XSort _) = STR ''#sort''"
| "xhead (XConst c _) = name_lit c"
| "xhead (XApp _ f _) = xhead f"
| "xhead (XLam _ _ _) = STR ''#lam''"
| "xhead (XPi _ _ _) = STR ''#pi''"
| "xhead (XLet _ _ _ _ _) = STR ''#let''"
| "xhead (XLit _) = STR ''#lit''"
| "xhead (XProj _ S i _) = STR ''#proj '' + name_lit S"

definition req_desc :: "req \<Rightarrow> String.literal" where
  "req_desc r = (case r of
      RInfer _ e \<Rightarrow> STR ''infer '' + xhead (ctm e)
    | RSort _ e \<Rightarrow> STR ''sort '' + xhead (ctm e)
    | RDefeq _ a b \<Rightarrow> STR ''defeq '' + xhead (ctm a) + STR '' = '' + xhead (ctm b)
    | RWhnf d _ e \<Rightarrow> (if d then STR ''whnf '' else STR ''whnf0 '') + xhead (ctm e)
    | RNat _ e \<Rightarrow> STR ''nat '' + xhead (ctm e))"

text \<open>The terms of a request in full, down to a depth (what is deeper is \<open>..\<close>), for a snapshot.\<close>
fun nat_lit :: "nat \<Rightarrow> String.literal" where
  "nat_lit n = (if n < 10 then String.implode [char_of (48 + n)]
     else nat_lit (n div 10) + String.implode [char_of (48 + n mod 10)])"

definition xatomic :: "cexpr \<Rightarrow> bool" where
  "xatomic e = (case e of XApp _ _ _ \<Rightarrow> False | XLam _ _ _ \<Rightarrow> False | XPi _ _ _ \<Rightarrow> False
     | XLet _ _ _ _ _ \<Rightarrow> False | _ \<Rightarrow> True)"

definition xpar :: "cexpr \<Rightarrow> String.literal \<Rightarrow> String.literal" where
  "xpar e s = (if xatomic e then s else STR ''('' + s + STR '')'')"

fun xshow :: "nat \<Rightarrow> cexpr \<Rightarrow> String.literal" where
  "xshow 0 e = (if xatomic e then xhead e else STR ''..'')"
| "xshow (Suc n) (XBVar i) = STR ''#'' + nat_lit i"
| "xshow (Suc n) (XFVar x) = STR ''?'' + nat_lit x"
| "xshow (Suc n) (XSort _) = STR ''Sort''"
| "xshow (Suc n) (XConst c _) = name_lit c"
| "xshow (Suc n) (XApp _ f a) = xshow (Suc n) f + STR '' '' + xpar a (xshow n a)"
| "xshow (Suc n) (XLam _ t b) = STR ''fun ('' + xshow n t + STR '') => '' + xshow n b"
| "xshow (Suc n) (XPi _ t b) = STR ''Pi ('' + xshow n t + STR ''), '' + xshow n b"
| "xshow (Suc n) (XLet _ t v b _) = STR ''let ('' + xshow n t + STR '') := '' + xshow n v + STR ''; '' + xshow n b"
| "xshow (Suc n) (XLit _) = STR ''#lit''"
| "xshow (Suc n) (XProj _ S i e) = xpar e (xshow n e) + STR ''.'' + nat_lit i"

text \<open>Numbers are integers in the generated code: no patterns on them.\<close>
lemma xshow_code [code]:
  "xshow n e = (if n = 0 then (if xatomic e then xhead e else STR ''..'')
     else (case e of
         XBVar i \<Rightarrow> STR ''#'' + nat_lit i
       | XFVar x \<Rightarrow> STR ''?'' + nat_lit x
       | XSort _ \<Rightarrow> STR ''Sort''
       | XConst c _ \<Rightarrow> name_lit c
       | XApp _ f a \<Rightarrow> xshow n f + STR '' '' + xpar a (xshow (n - 1) a)
       | XLam _ t b \<Rightarrow> STR ''fun ('' + xshow (n - 1) t + STR '') => '' + xshow (n - 1) b
       | XPi _ t b \<Rightarrow> STR ''Pi ('' + xshow (n - 1) t + STR ''), '' + xshow (n - 1) b
       | XLet _ t v b _ \<Rightarrow> STR ''let ('' + xshow (n - 1) t + STR '') := '' + xshow (n - 1) v + STR ''; '' + xshow (n - 1) b
       | XLit _ \<Rightarrow> STR ''#lit''
       | XProj _ S i e' \<Rightarrow> xpar e' (xshow (n - 1) e') + STR ''.'' + nat_lit i))"
  by (cases n; cases e) simp_all

definition req_show :: "nat \<Rightarrow> req \<Rightarrow> String.literal" where
  "req_show n r = (case r of
      RInfer _ e \<Rightarrow> STR ''infer '' + xshow n (ctm e)
    | RSort _ e \<Rightarrow> STR ''sort '' + xshow n (ctm e)
    | RDefeq _ a b \<Rightarrow> STR ''defeq '' + xshow n (ctm a) + STR ''\<newline>      =?= '' + xshow n (ctm b)
    | RWhnf d _ e \<Rightarrow> (if d then STR ''whnf '' else STR ''whnf0 '') + xshow n (ctm e)
    | RNat _ e \<Rightarrow> STR ''nat '' + xshow n (ctm e))"

text \<open>The description asked for: 0 for the short one, otherwise the terms down to that depth.\<close>
definition req_text :: "req \<Rightarrow> integer \<Rightarrow> String.literal" where
  "req_text r n = (if n = 0 then req_desc r else req_show (nat_of_integer n) r)"

definition resp_failed :: "resp option \<Rightarrow> bool" where
  "resp_failed a = (case a of None \<Rightarrow> True | Some PFail \<Rightarrow> True | Some (PBool False) \<Rightarrow> True | _ \<Rightarrow> False)"

definition smemo2 :: "('c, 'k, 'v) stab2 \<Rightarrow> ('c \<Rightarrow> 'c \<Rightarrow> bool) \<Rightarrow> integer \<Rightarrow> 'c \<Rightarrow>
    ('k \<Rightarrow> 'k \<Rightarrow> bool) \<Rightarrow> integer \<Rightarrow> 'k \<Rightarrow>
    (integer \<Rightarrow> String.literal) \<Rightarrow> ('v \<Rightarrow> bool) \<Rightarrow> (unit \<Rightarrow> 'v) \<Rightarrow> 'v" where
  "smemo2 T eqc hc c eqk hk k d bad f = f ()"

text \<open>
  The contexts of the cache are compared by \<open>eqc\<close>, which must hold of equal contexts only (the
  code takes a context to be equal to itself at once): \<open>ctx_same\<close>, the same bound and the same
  type for every variable, the types compared by the equality that follows their sharing. ML's
  structural equality on contexts walked the types of two equal contexts that are not the same
  objects as trees (\<open>reflectionSum_mul_labelIdem\<close>: 140 of 150 seconds, once the requests were
  compared by \<open>req_same\<close>).
\<close>
definition ctx_same :: "tctx \<Rightarrow> tctx \<Rightarrow> bool" where
  "ctx_same \<Gamma> \<Delta> \<longleftrightarrow> cbound \<Gamma> = cbound \<Delta> \<and>
     (\<forall>x\<in>Mapping.keys (cmap \<Gamma>). Mapping.lookup (cmap \<Gamma>) x = Mapping.lookup (cmap \<Delta>) x) \<and>
     (\<forall>x\<in>Mapping.keys (cmap \<Delta>). x \<in> Mapping.keys (cmap \<Gamma>))"

lemma ctx_same_eq: "ctx_same \<Gamma> \<Delta> \<longleftrightarrow> \<Gamma> = \<Delta>"
proof
  assume c: "ctx_same \<Gamma> \<Delta>"
  have "cmap \<Gamma> = cmap \<Delta>"
  proof (rule mapping_eqI)
    fix x show "Mapping.lookup (cmap \<Gamma>) x = Mapping.lookup (cmap \<Delta>) x"
    proof (cases "x \<in> Mapping.keys (cmap \<Gamma>)")
      case True then show ?thesis using c by (simp add: ctx_same_def)
    next
      case False
      then have "x \<notin> Mapping.keys (cmap \<Delta>)" using c by (auto simp: ctx_same_def)
      with False show ?thesis by (simp add: keys_dom_lookup domIff)
    qed
  qed
  with c show "\<Gamma> = \<Delta>" by (simp add: ctx_same_def tctx.expand)
qed (simp add: ctx_same_def)

lemma keys_cm_ty: "Mapping.keys (cm_ty m) = Mapping.keys m"
  by (auto simp: keys_dom_lookup lookup_cm_ty domIff)

lemma ctx_same_code [code]:
  "ctx_same (ctx_of r) (ctx_of s) \<longleftrightarrow> (let m = cr_map (crep r); n = cr_map (crep s) in
     cr_b (crep r) = cr_b (crep s) \<and>
     (\<forall>x\<in>Mapping.keys m. map_option fst (Mapping.lookup m x) = map_option fst (Mapping.lookup n x)) \<and>
     (\<forall>x\<in>Mapping.keys n. case Mapping.lookup m x of None \<Rightarrow> False | Some _ \<Rightarrow> True))"
proof -
  have k: "(case Mapping.lookup m x of None \<Rightarrow> False | Some _ \<Rightarrow> True) \<longleftrightarrow> x \<in> Mapping.keys m"
    for m :: cmapc and x
    by (auto simp: keys_dom_lookup split: option.splits)
  show ?thesis
    by (simp add: ctx_same_def ctx_of_def keys_cm_ty lookup_cm_ty Let_def k)
qed

text \<open>
  The requests of the cache are compared by \<open>eqk\<close>, which must hold of equal keys only. They are
  requests in the empty context (the context is the other key), so that their terms decide:
  \<open>req_same\<close>, which compares the terms by the equality that follows their sharing (\<open>ceq_m\<close>). ML's
  structural equality on requests walked two equal terms that are not the same object as trees.
\<close>
definition req_same :: "req \<Rightarrow> req \<Rightarrow> bool" where
  "req_same r s = (case r of
      RInfer _ e \<Rightarrow> (case s of RInfer _ e' \<Rightarrow> e = e' | _ \<Rightarrow> False)
    | RSort _ e \<Rightarrow> (case s of RSort _ e' \<Rightarrow> e = e' | _ \<Rightarrow> False)
    | RDefeq _ a b \<Rightarrow> (case s of RDefeq _ a' b' \<Rightarrow> a = a' \<and> b = b' | _ \<Rightarrow> False)
    | RWhnf d _ e \<Rightarrow> (case s of RWhnf d' _ e' \<Rightarrow> d = d' \<and> e = e' | _ \<Rightarrow> False)
    | RNat _ e \<Rightarrow> (case s of RNat _ e' \<Rightarrow> e = e' | _ \<Rightarrow> False))"

lemma req_same_eq: "req_ctx r = req_ctx s \<Longrightarrow> req_same r s \<longleftrightarrow> r = s"
  by (cases r; cases s) (auto simp: req_same_def)

text \<open>
  \<open>Lean_Debug\<close>: for each declaration checked with debugging on, in a file of its own, why it does
  not check or what its check was doing when it was stopped. The checks of a thread run with a state
  of their own (\<open>with_debug\<close>, from \<open>lean_module.ML\<close>): the requests in progress, each with its
  description and when it began; the requests that failed, with their depth; and how often each
  kind of request was computed. A declaration that is answered no (\<open>answered\<close>, from
  \<open>Lean_Progress.mark\<close>) gets \<open><dir>/<name>.rejected.txt\<close>: the failures, the deepest first, and the
  counts. One that is stopped (\<open>snapshot\<close>, from the timer or the heap guard, before the interrupt)
  gets \<open><dir>/<name>.<why>.txt\<close>: the requests in progress, the innermost first, and the counts.
\<close>
ML \<open>
structure Lean_Debug =
struct
  type state =
    {dir: string, names: string list Unsynchronized.ref,
     stack: ((IntInf.int -> string) * Time.time) list Unsynchronized.ref,
     fails: (int * (IntInf.int -> string)) list Unsynchronized.ref,
     counts: int Symtab.table Unsynchronized.ref,
     (*projection chains that the recorded bodies did not resolve: where it stopped, how often*)
     (*for each depth, the latest request there that was answered no*)
     faild: (IntInf.int -> string) Inttab.table Unsynchronized.ref,
     (*the first requests that took long, in the order they ended: depth, time, whether it was
       answered no, request; the first ones are those with nothing slow below them*)
     slow: (int * Time.time * bool * (IntInf.int -> string)) list Unsynchronized.ref,
     (*for the requests in progress, whether one below took long; and by kind, how many took long
       with nothing long below them, and their time*)
     (*who the time goes to: the request being computed (its kind) or the part of the checker
       inside it that is marked (section); for each, its own time, how often it was entered,
       and the requests it made that were found in the table and that were not*)
     own: string Unsynchronized.ref, last: Time.time Unsynchronized.ref,
     prof: (Time.time * int * int * int) Symtab.table Unsynchronized.ref,
     marks: bool Unsynchronized.ref list Unsynchronized.ref,
     (*the requests computed last (depth, time, answered no, request), how many were computed in
       all, and how many traces of slow requests were written*)
     ring: (int * Time.time * bool * (IntInf.int -> string)) list Unsynchronized.ref,
     ncomp: int Unsynchronized.ref, nleaf: int Unsynchronized.ref,
     slowtab: (int * Time.time) Symtab.table Unsynchronized.ref,
     res: int Symtab.table Unsynchronized.ref, res_depth: int Unsynchronized.ref,
     res_seen: bool Unsynchronized.ref,
     (*nodes built by substitutions, by kind: calls, calls that built something, nodes*)
     built: (int * int * int) Symtab.table Unsynchronized.ref,
     (*requests found in the table, by kind and head (as counts for those computed)*)
     hits: int Symtab.table Unsynchronized.ref};
  val var : state Thread_Data.var = Thread_Data.var ();
  (*the states of the threads with debugging on, for a snapshot from another thread*)
  val registry = Synchronized.var "Lean_Debug.registry" ([]: (Isabelle_Thread.T * state) list);
  fun active () = is_some (Thread_Data.get var);
  (*a substitution of the kind l built n nodes (PMemo.built, CIC_Tm_Code)*)
  fun built l n =
    (case Thread_Data.get var of
      NONE => ()
    | SOME (st: state) =>
        #built st := Symtab.map_default (l, (0, 0, 0))
          (fn (c, d, m) => (c + 1, if n > 0 then d + 1 else d, m + n)) (! (#built st)));
  val _ = Lean_Built.hook := built;
  val max_fails = 300;
  (*requests that took at least this long are kept, the first max_slow of them*)
  val slow_time = Unsynchronized.ref (Time.fromMilliseconds 100);
  val max_slow = 60;
  val ring_max = 20000;
  val slow_depth = Unsynchronized.ref 7;
  (*a snapshot shows the terms of the requests in progress down to this depth*)
  val depth = Unsynchronized.ref 4;
  fun safe_name n = String.translate (fn c => if Char.isAlphaNum c orelse c = #"." orelse c = #"_" then str c else "_") n;
  fun current ({names, ...}: state) = (case ! names of n :: _ => n | [] => "(none)");
  fun charge ({own, last, prof, ...}: state) entered =
    let val now = Time.now () in
      prof := Symtab.map_default (! own, (Time.zeroTime, 0, 0, 0))
        (fn (t, n, h, m) => (t + (now - ! last), n, h, m)) (! prof);
      last := now;
      (case entered of
        NONE => ()
      | SOME l =>
          (own := l;
           prof := Symtab.map_default (l, (Time.zeroTime, 0, 0, 0))
             (fn (t, n, h, m) => (t, n + 1, h, m)) (! prof)))
    end;
  fun owned (st: state) l f =
    let
      val old = ! (#own st);
      val _ = charge st (SOME l);
      val v = Exn.capture f ();
      val _ = charge st NONE;
      val _ = #own st := old;
    in Exn.release v end;
  (*a marked part of the checker: under a request it is named by itself, under another part
    by both*)
  fun section l f =
    (case Thread_Data.get var of
      NONE => f ()
    | SOME st =>
        let val old = ! (#own st)
        in owned st (if String.isPrefix "request " old then l else old ^ "/" ^ l) f end);
  (*a request made: found in the table or not*)
  fun asked hit =
    (case Thread_Data.get var of
      NONE => ()
    | SOME ({own, prof, ...}: state) =>
        prof := Symtab.map_default (! own, (Time.zeroTime, 0, 0, 0))
          (fn (t, n, h, m) => if hit then (t, n, h + 1, m) else (t, n, h, m + 1)) (! prof));
  (*a request found in the table: kept among the last requests, for the trace of a slow one*)
  fun found desc no =
    (case Thread_Data.get var of
      NONE => ()
    | SOME (st: state) =>
        (asked true;
         #hits st := Symtab.map_default (desc 0, 0) (fn n => n + 1) (! (#hits st));
         #ncomp st := ! (#ncomp st) + 1;
         #ring st := (length (! (#stack st)), Time.zeroTime, no, fn n => "FOUND " ^ desc n) :: ! (#ring st);
         if ! (#ncomp st) mod ring_max = 0 then #ring st := take ring_max (! (#ring st)) else ()));
  fun kind d = "request " ^ (case space_explode " " d of k :: _ => k | [] => "");
  fun within desc failed f0 =
    (case Thread_Data.get var of
      NONE => f0 ()
    | SOME (state as {stack, fails, faild, counts, slow, marks, slowtab, ...}) =>
        let
          val d = desc 0;
          val f = fn () => owned state (kind d) f0;
          val st = ! stack;
          val t0 = Time.now ();
          val _ = stack := (desc, t0) :: st;
          val n0 = ! (#ncomp state);
          val ms = ! marks;
          val mine = Unsynchronized.ref false;
          val _ = marks := mine :: ms;
          val f = fn () => Exn.release (Exn.capture f () before marks := ms);
          val v = Exn.release (Exn.capture f () before stack := st);
          val dt = Time.now () - t0;
          val sub = ! (#ncomp state) - n0;
          val _ = #ncomp state := ! (#ncomp state) + 1;
          val ring = #ring state;
          val _ = ring := (length st, dt, failed v, desc) :: ! ring;
          val _ =
            if ! (#ncomp state) mod ring_max = 0 then ring := take ring_max (! ring) else ();
          val _ =
            if dt >= ! slow_time andalso not (! mine) andalso ! (#nleaf state) < 3
              andalso sub < ring_max
            then
              let
                val i = ! (#nleaf state);
                val _ = #nleaf state := i + 1;
                val base = length st;
                fun cutto n x = String.substring (x, 0, Int.min (size x, n));
                fun line (dp, t, no, ds) =
                  replicate_string (dp - base) " " ^ Time.toString t ^ (if no then " no " else " ") ^
                    cutto 400 (ds 2);
              in
                File.write (Path.explode (#dir state) + Path.basic (safe_name (current state) ^
                    ".leaf" ^ string_of_int i ^ ".txt"))
                  ("a request that took " ^ Time.toString dt ^ "s with nothing slow below it, " ^
                   string_of_int sub ^ " requests computed below it:\n" ^ cutto 60000 (desc 12) ^
                   "\n\nthe requests computed for it, in the order they ended (indented by depth; " ^
                   "time, request):\n" ^ cat_lines (map line (rev (take (sub + 1) (! ring)))) ^ "\n")
                handle ERROR _ => () | IO.Io _ => ()
              end
            else ();
          val _ =
            if dt >= ! slow_time then
              ((case ms of m :: _ => m := true | [] => ());
               if ! mine then ()
               else
                 (slowtab := Symtab.map_default (d, (0, Time.zeroTime))
                    (fn (n, t) => (n + 1, t + dt)) (! slowtab);
                  if length (! slow) < max_slow then
                    slow := (length st, dt, failed v, desc) :: ! slow
                  else ()))
            else ();
          val _ = counts := Symtab.map_default (d, 0) (fn n => n + 1) (! counts);
          val _ =
            if failed v then
              (fails := take max_fails ((length st, desc) :: ! fails);
               faild := Inttab.update (length st, desc) (! faild))
            else ();
        in v end);
  (*a step of following a projection chain (s_res): a failure is recorded where it begins, the
    innermost step that fails, not for the steps around it*)
  fun note desc failed f =
    (case Thread_Data.get var of
      NONE => f ()
    | SOME {res, res_depth, res_seen, ...} =>
        let
          val d0 = ! res_depth;
          val _ = if d0 = 0 then res_seen := false else ();
          val _ = res_depth := d0 + 1;
          val v = Exn.release (Exn.capture f () before res_depth := d0);
          val _ =
            if failed v andalso not (! res_seen) then
              (res_seen := true; res := Symtab.map_default (desc (), 0) (fn n => n + 1) (! res))
            else ();
        in v end);
  fun write ({dir, ...}: state) name what text =
    (File.write (Path.explode dir + Path.basic (safe_name name ^ "." ^ what ^ ".txt")) text)
      handle ERROR _ => () | IO.Io _ => ();
  fun counts_text ({counts, hits, ...}: state) =
    let
      val top = take 40 (sort (fn ((_, a), (_, b)) => int_ord (b, a)) (Symtab.dest (! counts)));
      val all = Symtab.join (fn _ => fn ((c, _), (_, h)) => (c, h))
        (Symtab.map (fn _ => fn c => (c, 0)) (! counts), Symtab.map (fn _ => fn h => (0, h)) (! hits));
      val topf = take 40 (sort (fn ((_, (_, a)), (_, (_, b))) => int_ord (b, a)) (Symtab.dest all));
    in "requests computed, by kind and head constants (the 40 most frequent):\n" ^
      cat_lines (map (fn (d, n) => "  " ^ string_of_int n ^ "\t" ^ d) top) ^ "\n" ^
      "\nrequests found in the table, by kind and head constants (found, computed; the 40 most found):\n" ^
      cat_lines (map (fn (d, (c, h)) => "  " ^ string_of_int h ^ "\t" ^ string_of_int c ^ "\t" ^ d) topf) ^ "\n" end;
  fun prof_text ({prof, ...}: state) =
    let val rows = sort (fn ((_, (a, _, _, _)), (_, (b, _, _, _))) => Time.compare (b, a)) (Symtab.dest (! prof))
    in "where the time went: own time (without the requests computed below), entered, " ^
      "requests made that were found, that were computed; who\n" ^
      cat_lines (map (fn (l, (t, n, h, m)) => "  " ^ Time.toString t ^ "s\t" ^ string_of_int n ^
        "\t" ^ string_of_int h ^ "\t" ^ string_of_int m ^ "\t" ^ l) rows) ^ "\n\n" end;
  fun built_text ({built, ...}: state) =
    "\nnodes built by substitutions (calls, calls that built something, nodes built; kind):\n" ^
    cat_lines (map (fn (l, (c, d, m)) => "  " ^ string_of_int c ^ "\t" ^ string_of_int d ^ "\t" ^
      string_of_int m ^ "\t" ^ l)
      (sort (fn ((_, (_, _, a)), (_, (_, _, b))) => int_ord (b, a)) (Symtab.dest (! built)))) ^ "\n";
  fun res_text ({res, ...}: state) =
    let val top = take 400 (sort (fn ((_, a), (_, b)) => int_ord (b, a)) (Symtab.dest (! res)))
    in "\nprojection chains not resolved through recorded bodies, by where it stopped " ^
      "(out: in a term, in: in a recorded body; then the chain left; the 400 most frequent):\n" ^
      cat_lines (map (fn (d, n) => "  " ^ string_of_int n ^ "\t" ^ d) top) ^ "\n" end;
  (*the next declaration*)
  fun next (st as {names, fails, counts, ...}: state) =
    (names := (case ! names of _ :: ns => ns | [] => []); fails := []; #faild st := Inttab.empty; #slow st := []; #slowtab st := Symtab.empty;
     #prof st := Symtab.empty; #ring st := []; #nleaf st := 0; #last st := Time.now (); counts := Symtab.empty; #res st := Symtab.empty; #built st := Symtab.empty; #hits st := Symtab.empty);
  (*a declaration answered (Lean_Progress.mark): one answered no gets its failures written*)
  fun answered ok =
    (case Thread_Data.get var of
      NONE => ()
    | SOME (state as {fails, ...}) =>
        (if ok then ()
         else
           write state (current state) "rejected"
             ("rejected: " ^ current state ^ "\n\nrequests that failed, the deepest first (depth, request):\n" ^
              cat_lines (map (fn (d, s) => "  " ^ string_of_int d ^ "\t" ^ s 0)
                (sort (fn ((a, _), (b, _)) => int_ord (b, a)) (! fails))) ^ "\n\n" ^ counts_text state ^ res_text state);
         next state));
  (*what the thread t is doing, written before it is interrupted (why: "timeout", "heap")*)
  fun snapshot t why =
    (case AList.lookup Isabelle_Thread.equal (Synchronized.value registry) t of
      NONE => ()
    | SOME (state as {stack, faild, slow, ...}) =>
        let
          val now = Time.now ();
          val frames = ! stack;
          val lines =
            map (fn (d, t0) => "  " ^ Time.toString (now - t0) ^ "s\t" ^ d 0) (take 300 frames);
          val cut = String.substring o (fn s => (s, 0, Int.min (size s, 3000)));
          val nos =
            map (fn (d, s) => string_of_int d ^ "\n    " ^ cut (s (! depth))) (take 120 (Inttab.dest (! faild)));
          val slows =
            map (fn (d, dt, no, s) => string_of_int d ^ "  " ^ Time.toString dt ^ "s" ^
              (if no then "  (no)" else "") ^ "\n    " ^
              (let val x = s (! slow_depth) in String.substring (x, 0, Int.min (size x, 40000)) end))
              (rev (! slow));
          val tab =
            map (fn (d, (n, t)) => "  " ^ string_of_int n ^ "\t" ^ Time.toString t ^ "s\t" ^ d)
              (take 60 (sort (fn ((_, (_, a)), (_, (_, b))) => Time.compare (b, a))
                (Symtab.dest (! (#slowtab state)))));
          val full =
            map (fn (d, t0) => Time.toString (now - t0) ^ "s\n    " ^ cut (d (! depth))) (take 300 frames);
        in
          write state (current state) why
            (why ^ ": " ^ current state ^ "\n\nrequests in progress, the innermost first (" ^
             string_of_int (length frames) ^ " deep; running for, request):\n" ^ cat_lines lines ^
             (if length frames > 300 then "\n  ..." else "") ^ "\n\n" ^ prof_text state ^ built_text state ^ counts_text state ^ res_text state ^
             "\nrequests that took " ^ Time.toString (! slow_time) ^
             "s or more with nothing that long below them, by kind (how many, their time):\n" ^
             cat_lines tab ^ "\n" ^
             "\nthe first of these, in the order they ended (depth, time; request to depth " ^
             string_of_int (! slow_depth) ^ "):\n" ^ cat_lines slows ^ "\n" ^
             "\nfor each depth, the latest request there answered no or failed (depth; request):\n" ^
             cat_lines nos ^ "\n" ^
             "\nthe same requests with their terms (to depth " ^ string_of_int (! depth) ^
             "; #i bound, ?x free):\n" ^ cat_lines full ^ "\n")
        end);
  (*f () with debugging on in this thread, for the declarations names in order, writing into dir*)
  fun with_debug dir names f =
    let
      val self = Isabelle_Thread.self ();
      val state =
        {dir = dir, names = Unsynchronized.ref names, stack = Unsynchronized.ref [],
         fails = Unsynchronized.ref [], counts = Unsynchronized.ref Symtab.empty,
         faild = Unsynchronized.ref Inttab.empty, slow = Unsynchronized.ref [],
         own = Unsynchronized.ref "outside", last = Unsynchronized.ref (Time.now ()),
         prof = Unsynchronized.ref Symtab.empty,
         ring = Unsynchronized.ref [], ncomp = Unsynchronized.ref 0, nleaf = Unsynchronized.ref 0,
         marks = Unsynchronized.ref [], slowtab = Unsynchronized.ref Symtab.empty,
         res = Unsynchronized.ref Symtab.empty, res_depth = Unsynchronized.ref 0,
         res_seen = Unsynchronized.ref false, built = Unsynchronized.ref Symtab.empty,
         hits = Unsynchronized.ref Symtab.empty};
      val _ = Synchronized.change registry (cons (self, state));
      val res = Exn.capture (Thread_Data.setmp var (SOME state) f) ();
      val _ = Synchronized.change registry (filter_out (fn (t, _) => Isabelle_Thread.equal (t, self)));
    in Exn.release res end;
end;
\<close>

text \<open>
  With debugging on, the steps of \<open>s_res\<close> that fail are recorded (\<open>Lean_Debug.note\<close>): in the logic
  \<open>dnote d bad f\<close> is \<open>f ()\<close>.
\<close>
definition dnote :: "(unit \<Rightarrow> String.literal) \<Rightarrow> ('v \<Rightarrow> bool) \<Rightarrow> (unit \<Rightarrow> 'v) \<Rightarrow> 'v" where
  "dnote d bad f = f ()"

code_printing constant dnote \<rightharpoonup> (SML) "Lean'_Debug.note"

definition res_desc :: "rjob \<Rightarrow> (name \<times> nat) list \<Rightarrow> String.literal" where
  "res_desc j p = (case j of ROut s \<Rightarrow> STR ''out '' + xhead (ctm s) | RIn _ _ _ u \<Rightarrow> STR ''in '' + xhead (ctm u))
     + STR ''  /'' + foldr (\<lambda>(S, i) acc. STR '' '' + name_lit S + STR ''.'' + nat_lit i + acc) p (STR '''')"

lemma s_res_code [code]:
  "s_res C k \<Gamma> f j p = dnote (\<lambda>_. res_desc j p) resp_failed (\<lambda>_.
     if f = 0 then failed else
     (case j of
      ROut s \<Rightarrow>
        if p = [] then Some (PTm s) else
        (case tview s of
          VProj S i s1 \<Rightarrow> s_res C k \<Gamma> (f - 1) (ROut s1) ((S, i) # p)
        | _ \<Rightarrow> (case tspine s of (h, args) \<Rightarrow> (case tview h of
            VConst D us \<Rightarrow> (case s_litdef C D of
                Some (xs, As, t) \<Rightarrow> (case s_defn C D of
                    Some (ps, v, hh) \<Rightarrow>
                      if length us = length ps \<and> length xs \<le> length args then
                        (let n = length xs; sb = map_of (zip xs (take n args)) in
                         andB (s_args k \<Gamma> (take n args) (map (\<lambda>A. tsubst sb (tInstL ps us A)) As))
                           (\<lambda>_. if length args = n then s_res C k \<Gamma> (f - 1) (RIn sb ps us t) p
                             else bindT (k (RWhnf False \<Gamma> (tApps (tsubst sb (tInstL ps us t)) (drop n args))))
                               (\<lambda>s'. s_res C k \<Gamma> (f - 1) (ROut s') p)))
                      else failed
                  | None \<Rightarrow> failed)
              | None \<Rightarrow> failed)
          | _ \<Rightarrow> failed)))
    | RIn sb ps us u \<Rightarrow>
        if p = [] then Some (PTm (tsubst sb (tInstL ps us u))) else
        (case tview u of
          VProj S i u1 \<Rightarrow> s_res C k \<Gamma> (f - 1) (RIn sb ps us u1) ((S, i) # p)
        | VFVar x \<Rightarrow> (case sb x of Some a \<Rightarrow> s_res C k \<Gamma> (f - 1) (ROut a) p | None \<Rightarrow> failed)
        | _ \<Rightarrow> (case p of
            (S, i) # p' \<Rightarrow> (case tspine u of (h, bs) \<Rightarrow> (case tview h of
                VConst c vs \<Rightarrow> (case s_struct C S of
                    Some (c', np, nf) \<Rightarrow>
                      if c = c' \<and> is_ctor C c \<and> length bs = np + nf \<and> i < nf then
                        s_res C k \<Gamma> (f - 1) (RIn sb ps us (bs ! (np + i))) p'
                      else s_res C k \<Gamma> (f - 1) (ROut (tsubst sb (tInstL ps us u))) p
                  | None \<Rightarrow> s_res C k \<Gamma> (f - 1) (ROut (tsubst sb (tInstL ps us u))) p)
              | _ \<Rightarrow> s_res C k \<Gamma> (f - 1) (ROut (tsubst sb (tInstL ps us u))) p))
          | [] \<Rightarrow> failed))))"
  by (cases f) (simp_all only: dnote_def s_res.simps diff_Suc_1 nat.distinct simp_thms if_False if_True)

text \<open>
  Parts of the checker marked for \<open>Lean_Debug\<close> (where the time goes): in the logic \<open>dsec l f\<close> is
  \<open>f ()\<close>. Each part is a copy of the function, which the function is by definition.
\<close>
definition dsec :: "String.literal \<Rightarrow> (unit \<Rightarrow> 'v) \<Rightarrow> 'v" where
  "dsec l f = f ()"

code_printing constant dsec \<rightharpoonup> (SML) "Lean'_Debug.section"

definition s_check_i :: "chk \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> resp option" where "s_check_i = s_check"
definition s_irrel_i :: "chk \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> resp option" where "s_irrel_i = s_irrel"
definition s_spine_i :: "chk \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> tm list \<Rightarrow> resp option" where "s_spine_i = s_spine"
definition s_args_i :: "chk \<Rightarrow> tctx \<Rightarrow> tm list \<Rightarrow> tm list \<Rightarrow> resp option" where "s_args_i = s_args"

lemmas [code] = s_check_def[folded s_check_i_def] s_irrel_def[folded s_irrel_i_def]
  s_spine.simps[folded s_spine_i_def] s_args.simps[folded s_args_i_def]

lemma s_marked_code [code]:
  "s_check k \<Gamma> e A = dsec STR ''check'' (\<lambda>_. s_check_i k \<Gamma> e A)"
  "s_irrel k \<Gamma> a b = dsec STR ''irrel'' (\<lambda>_. s_irrel_i k \<Gamma> a b)"
  "s_spine k \<Gamma> T as = dsec STR ''spine'' (\<lambda>_. s_spine_i k \<Gamma> T as)"
  "s_args k \<Gamma> as Ts = dsec STR ''args'' (\<lambda>_. s_args_i k \<Gamma> as Ts)"
  by (simp_all add: dsec_def s_check_i_def s_irrel_i_def s_spine_i_def s_args_i_def)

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
  fun memo (tab as {ctxs, total, seen, depth, log, logn}: ('c, 'k, 'v) tab)
      (eqc: 'c -> 'c -> bool) (hc: IntInf.int) (c: 'c) (eqk: 'k -> 'k -> bool) (hk: IntInf.int) (k: 'k)
      (desc: IntInf.int -> string)
      (failed: 'v -> bool) (f0: unit -> 'v) : 'v =
    let
      (*with debugging on (Lean_Debug), the request on the thread's stack while it is computed*)
      val f = if Lean_Debug.active () then (fn () => Lean_Debug.within desc failed f0) else f0;
      (*the context's table, looked up once*)
      val ctab =
        Lean_Debug.section "memo context" (fn () =>
          (case lookup ctxs hc (fn (c', _) => PolyML.pointerEq (c', c) orelse eqc c' c) of SOME (_, t) => SOME t | NONE => NONE));
      val found =
        (case ctab of
          SOME t =>
            Lean_Debug.section "memo request" (fn () =>
              (case lookup t hk (fn (k', _) => eqk k' k) of SOME (_, vh) => SOME vh | NONE => NONE))
        | NONE => NONE);
    in
      (case found of
        SOME (v, hit) => (Lean_Debug.found desc (failed v); Array.update (hit, 0, true); v)
      | NONE =>
          (Lean_Debug.asked false;
          if ! Lean_Memo.after > 0 andalso not (store_now seen hc hk) then f ()
          else
            let
              val d = Array.sub (depth, 0);
              val s = Array.sub (logn, 0);
              val _ = Array.update (depth, 0, d + 1);
              val v = Exn.release (Exn.capture f () before Array.update (depth, 0, d));
              val inner =
                (case (case ctab of SOME t => SOME t | NONE =>
                        (case lookup ctxs hc (fn (c', _) => PolyML.pointerEq (c', c) orelse eqc c' c) of SOME (_, t) => SOME t | NONE => NONE)) of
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
            in v end))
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
      smemo2 T ctx_same (hash_tctx \<Gamma>') \<Gamma>' req_same (hash_req k) k (req_text k) resp_failed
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
