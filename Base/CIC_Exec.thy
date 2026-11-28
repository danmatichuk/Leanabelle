theory CIC_Exec
  imports CIC_Check CIC_Level
begin

text \<open>
  A type checker for the theory of \<open>CIC.thy\<close> as HOL functions, after the Lean kernel: type
  inference, weak head normalisation and a test for definitional equality. Its soundness theorem
  (\<open>CIC_Exec_Sound.thy\<close>) turns one run of the generated code into a typing derivation.

  The functions are kept naive; efficiency is a matter of the code generator setup.

  Recursion is bounded by a fuel parameter. Instead of one large mutual recursion, each group of
  functions is a record; one step builds the record for fuel \<open>n + 1\<close> from that for \<open>n\<close>.
\<close>

section \<open>Environments for the checker\<close>

text \<open>
  \<^item> \<open>c_const\<close>: universe parameters and type of each constant;
  \<^item> \<open>c_defn\<close>: definitions that unfold: universe parameters, value, and the height used to
    decide which side of an equation to unfold first;
  \<^item> \<open>c_rule\<close>: for a recursor \<open>r\<close> and a constructor \<open>k\<close>, the computation rule
    \<open>(ps, n, lhs, rhs)\<close> followed by the number of indices of \<open>r\<close> and the number of
    parameters of \<open>k\<close>, which say how the pattern variables are laid out (see \<open>iota_step\<close>);
  \<^item> \<open>c_struct\<close>, \<open>c_strict\<close>: as \<open>structs\<close> and \<open>strict\<close> in \<open>env\<close>;
  \<^item> \<open>c_krec\<close>: for a recursor with the K-rule its inductive type, that type's constructor and
    the number of parameters. This is a hint for the checker and not part of the environment
    of the type theory.
\<close>
record cenv =
  c_const :: "name \<rightharpoonup> name list \<times> expr"
  c_defn :: "name \<rightharpoonup> name list \<times> expr \<times> nat"
  c_rule :: "name \<times> name \<rightharpoonup> name list \<times> nat \<times> expr \<times> expr \<times> nat \<times> nat"
  c_struct :: "name \<rightharpoonup> name \<times> nat \<times> nat"
  c_strict :: "name \<rightharpoonup> nat"
  c_krec :: "name \<rightharpoonup> name \<times> name \<times> nat"

text \<open>The environment of the type theory that a checker environment stands for.\<close>
definition env_of :: "cenv \<Rightarrow> env" where
  "env_of C \<equiv> \<lparr>
     constants = c_const C,
     rules = {(ps, 0, Const c (map level.Param ps), v) | ps c v h. c_defn C c = Some (ps, v, h)} \<union>
             {(ps, n, lhs, rhs) | ps n lhs rhs r k ni nc.
                c_rule C (r, k) = Some (ps, n, lhs, rhs, ni, nc)},
     structs = c_struct C,
     strict = c_strict C\<rparr>"

section \<open>Auxiliary functions\<close>

fun strip_app_aux :: "expr \<Rightarrow> expr list \<Rightarrow> expr \<times> expr list" where
  "strip_app_aux (App f a) as = strip_app_aux f (a # as)"
| "strip_app_aux h as = (h, as)"

text \<open>Head and arguments of an application.\<close>
definition strip_app :: "expr \<Rightarrow> expr \<times> expr list" where
  "strip_app e \<equiv> strip_app_aux e []"

primrec max_fvar :: "expr \<Rightarrow> nat" where
  "max_fvar (BVar _) = 0"
| "max_fvar (FVar x) = x"
| "max_fvar (Sort _) = 0"
| "max_fvar (Const _ _) = 0"
| "max_fvar (App e1 e2) = max (max_fvar e1) (max_fvar e2)"
| "max_fvar (Lam e1 e2) = max (max_fvar e1) (max_fvar e2)"
| "max_fvar (ForallE e1 e2) = max (max_fvar e1) (max_fvar e2)"
| "max_fvar (LetE e1 e2 e3 _) = max (max_fvar e1) (max (max_fvar e2) (max_fvar e3))"
| "max_fvar (Lit _) = 0"
| "max_fvar (Proj _ _ e) = max_fvar e"

text \<open>Local contexts are association lists, newest variable first.\<close>
type_synonym lctx = "(fvarId \<times> expr) list"

text \<open>A variable that occurs neither in the context nor in the given expressions.\<close>
definition fresh :: "lctx \<Rightarrow> expr list \<Rightarrow> fvarId" where
  "fresh \<Gamma> es \<equiv> Suc (max (fold max (map fst \<Gamma>) 0) (fold max (map max_fvar es) 0))"

definition is_lam :: "expr \<Rightarrow> bool" where
  "is_lam e \<equiv> (case e of Lam _ _ \<Rightarrow> True | _ \<Rightarrow> False)"

section \<open>Weak head normalisation\<close>

record whnf_funs =
  w_core :: "expr \<Rightarrow> expr option"   \<comment> \<open>without unfolding definitions\<close>
  w_full :: "expr \<Rightarrow> expr option"

text \<open>A projection applied to a constructor application or a literal.\<close>
definition proj_step :: "cenv \<Rightarrow> name \<Rightarrow> nat \<Rightarrow> expr \<Rightarrow> expr option" where
  "proj_step C S i s \<equiv> (case s of
      Lit l \<Rightarrow> Some (Proj S i (lit_unfold l))
    | _ \<Rightarrow> (case strip_app s of
        (Const c us, as) \<Rightarrow> (case c_struct C S of
            Some (ctor, np, nf) \<Rightarrow>
              if c = ctor \<and> length as = np + nf \<and> i < nf then Some (as ! (np + i)) else None
          | None \<Rightarrow> None)
      | _ \<Rightarrow> None))"

text \<open>
  A recursor applied up to its major premise. The outer \<open>None\<close> means that normalising the major
  premise ran out of fuel, \<open>Some None\<close> that no rule applies.

  For a rule with \<open>ni\<close> indices and \<open>nc\<close> constructor parameters, the pattern variables are: the
  arguments before the indices followed by the constructor's fields, in reverse; then the
  indices; then the constructor's parameters. The rule's universe parameters are those of the
  recursor followed by those of the constructor.
\<close>
definition iota_step :: "cenv \<Rightarrow> (expr \<Rightarrow> expr option) \<Rightarrow> expr \<Rightarrow> expr option option" where
  "iota_step C nrm t \<equiv> (case strip_app t of
      (Const c us, as) \<Rightarrow> (case c_strict C c of
          Some m \<Rightarrow>
            if length as = Suc m then
              (case nrm (as ! m) of
                None \<Rightarrow> None
              | Some mj \<Rightarrow> Some (
                  let mj' = (case mj of Lit l \<Rightarrow> lit_unfold l | _ \<Rightarrow> mj) in
                  (case strip_app mj' of
                    (Const k cus, cargs) \<Rightarrow> (case c_rule C (c, k) of
                        Some (ps, n, lhs, rhs, ni, nc) \<Rightarrow>
                          let vars = rev (take (m - ni) as @ drop nc cargs)
                                       @ drop (m - ni) (take m as) @ take nc cargs;
                              us' = us @ cus
                          in if length us' = length ps \<and> length vars = n \<and>
                                inst_rule ps us' vars lhs = mkApps (Const c us) (as[m := mj'])
                             then Some (inst_rule ps us' vars rhs) else None
                      | None \<Rightarrow> None)
                  | _ \<Rightarrow> None)))
            else Some None
        | None \<Rightarrow> Some None)
    | _ \<Rightarrow> Some None)"

text \<open>Unfolding the definition at the head.\<close>
definition unfold_def :: "cenv \<Rightarrow> expr \<Rightarrow> expr option" where
  "unfold_def C e \<equiv> (case strip_app e of
      (Const c us, as) \<Rightarrow> (case c_defn C c of
          Some (ps, v, h) \<Rightarrow>
            if length us = length ps \<and> distinct ps then Some (mkApps (instLE ps us v) as) else None
        | None \<Rightarrow> None)
    | _ \<Rightarrow> None)"

definition w_core_step :: "cenv \<Rightarrow> whnf_funs \<Rightarrow> expr \<Rightarrow> expr option" where
  "w_core_step C W e \<equiv> (case e of
      App f a \<Rightarrow> (case w_core W f of
          None \<Rightarrow> None
        | Some f' \<Rightarrow> (case f' of
            Lam A b \<Rightarrow> w_core W (inst0 b a)
          | _ \<Rightarrow> (case iota_step C (w_full W) (App f' a) of
              None \<Rightarrow> None
            | Some None \<Rightarrow> Some (App f' a)
            | Some (Some r) \<Rightarrow> w_core W r)))
    | LetE A v b nd \<Rightarrow> w_core W (inst0 b v)
    | Proj S i s \<Rightarrow> (case w_full W s of
          None \<Rightarrow> None
        | Some s' \<Rightarrow> (case proj_step C S i s' of
            Some r \<Rightarrow> w_core W r
          | None \<Rightarrow> Some (Proj S i s')))
    | _ \<Rightarrow> Some e)"

definition w_full_step :: "cenv \<Rightarrow> whnf_funs \<Rightarrow> expr \<Rightarrow> expr option" where
  "w_full_step C W e \<equiv> (case w_core W e of
      None \<Rightarrow> None
    | Some e1 \<Rightarrow> (case unfold_def C e1 of
        None \<Rightarrow> Some e1
      | Some e2 \<Rightarrow> w_full W e2))"

primrec whnf_fuel :: "nat \<Rightarrow> cenv \<Rightarrow> whnf_funs" where
  "whnf_fuel 0 C = \<lparr>w_core = \<lambda>_. None, w_full = \<lambda>_. None\<rparr>"
| "whnf_fuel (Suc n) C =
     (let W = whnf_fuel n C in \<lparr>w_core = w_core_step C W, w_full = w_full_step C W\<rparr>)"

section \<open>Type inference and definitional equality\<close>

text \<open>
  \<^item> \<open>k_infer \<Gamma> e\<close>: a type of \<open>e\<close>;
  \<^item> \<open>k_isort \<Gamma> T\<close>: a level \<open>u\<close> such that \<open>T\<close> has type \<open>Sort u\<close>;
  \<^item> \<open>k_defeq \<Gamma> a b\<close>: \<open>a\<close> and \<open>b\<close>, both of which must be typeable, are definitionally equal;
  \<^item> \<open>k_whnf \<Gamma> e\<close>: a weak head normal form of the typeable term \<open>e\<close>. Unlike \<open>w_full\<close> it may
    use typing, which the K-rule needs.

  Where the kernel relies on a property of the type theory that is not available here (the type
  of a term is itself a type; typing is stable under change of the bound variable's name and
  under conversion of the context), the functions below check the needed typing once more.
\<close>
record chk_funs =
  k_infer :: "lctx \<Rightarrow> expr \<Rightarrow> expr option"
  k_isort :: "lctx \<Rightarrow> expr \<Rightarrow> level option"
  k_defeq :: "lctx \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool"
  k_whnf :: "lctx \<Rightarrow> expr \<Rightarrow> expr option"

text \<open>A type as a sort: if \<open>e\<close> has type \<open>\<tau>\<close>, it has type \<open>Sort u\<close>.\<close>
definition ensure_sort :: "chk_funs \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> level option" where
  "ensure_sort K \<Gamma> \<tau> \<equiv> (case \<tau> of
      Sort u \<Rightarrow> Some u
    | _ \<Rightarrow> (case k_isort K \<Gamma> \<tau> of
        None \<Rightarrow> None
      | Some l \<Rightarrow> (case k_whnf K \<Gamma> \<tau> of
          Some (Sort u) \<Rightarrow> Some u
        | _ \<Rightarrow> None)))"

text \<open>A type as a function type: if \<open>f\<close> has type \<open>F\<close>, it has type \<open>ForallE A B\<close>.\<close>
definition ensure_pi :: "chk_funs \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> (expr \<times> expr) option" where
  "ensure_pi K \<Gamma> F \<equiv> (case F of
      ForallE A B \<Rightarrow> Some (A, B)
    | _ \<Rightarrow> (case k_isort K \<Gamma> F of
        None \<Rightarrow> None
      | Some l \<Rightarrow> (case k_whnf K \<Gamma> F of
          Some (ForallE A B) \<Rightarrow> Some (A, B)
        | _ \<Rightarrow> None)))"

text \<open>\<open>e\<close> has type \<open>A\<close>.\<close>
definition check_expr :: "chk_funs \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" where
  "check_expr K \<Gamma> e A \<equiv> (case k_infer K \<Gamma> e of
      None \<Rightarrow> False
    | Some A' \<Rightarrow> A' = A \<or>
        (k_isort K \<Gamma> A' \<noteq> None \<and> k_infer K \<Gamma> A \<noteq> None \<and> k_defeq K \<Gamma> A' A))"

text \<open>The type is an application of the constant \<open>S\<close>.\<close>
definition is_app_of :: "name \<Rightarrow> expr \<Rightarrow> bool" where
  "is_app_of S T \<equiv> (case fst (strip_app T) of Const c us \<Rightarrow> c = S | _ \<Rightarrow> False)"

definition infer_proj :: "cenv \<Rightarrow> chk_funs \<Rightarrow> lctx \<Rightarrow> name \<Rightarrow> nat \<Rightarrow> expr \<Rightarrow> expr option" where
  "infer_proj C K \<Gamma> S i s \<equiv> (case c_struct C S of
      None \<Rightarrow> None
    | Some (ctor, np, nf) \<Rightarrow> (case c_const C ctor of
        None \<Rightarrow> None
      | Some (ps, cty) \<Rightarrow> (case k_infer K \<Gamma> s of
          None \<Rightarrow> None
        | Some T0' \<Rightarrow>
            (case (if is_app_of S T0' then Some T0'
                   else (case k_isort K \<Gamma> T0' of None \<Rightarrow> None | Some l \<Rightarrow> k_whnf K \<Gamma> T0')) of
              None \<Rightarrow> None
            | Some T0 \<Rightarrow> (case strip_app T0 of
                (Const c us, as) \<Rightarrow>
                  if c = S \<and> length us = length ps \<and> length as = np \<and> i < nf then
                    (case k_isort K \<Gamma> T0 of
                      None \<Rightarrow> None
                    | Some l \<Rightarrow>
                        (case (case inst_foralls as (instLE ps us cty) of
                                 Some T \<Rightarrow> proj_type S s 0 i T | None \<Rightarrow> None) of
                          None \<Rightarrow> None
                        | Some \<tau> \<Rightarrow>
                            if evalL (\<lambda>_. 1) l \<noteq> 0 then Some \<tau>
                            else (case k_isort K \<Gamma> \<tau> of
                              Some l' \<Rightarrow> if equivL_dec l' level.Zero then Some \<tau> else None
                            | None \<Rightarrow> None)))
                  else None
              | _ \<Rightarrow> None)))))"

text \<open>The whnf functions are not used here; the argument keeps the steps uniform.\<close>
definition infer_step :: "cenv \<Rightarrow> whnf_funs \<Rightarrow> chk_funs \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> expr option" where
  "infer_step C W K \<Gamma> e \<equiv> (case e of
      BVar i \<Rightarrow> None
    | FVar x \<Rightarrow> map_of \<Gamma> x
    | Sort u \<Rightarrow> Some (Sort (level.Succ u))
    | Const c us \<Rightarrow> (case c_const C c of
          Some (ps, \<tau>) \<Rightarrow> if length us = length ps then Some (instLE ps us \<tau>) else None
        | None \<Rightarrow> None)
    | App f a \<Rightarrow> (case k_infer K \<Gamma> f of
          None \<Rightarrow> None
        | Some F \<Rightarrow> (case ensure_pi K \<Gamma> F of
            None \<Rightarrow> None
          | Some (A, B) \<Rightarrow> if check_expr K \<Gamma> a A then Some (inst0 B a) else None))
    | Lam A b \<Rightarrow> (case k_isort K \<Gamma> A of
          None \<Rightarrow> None
        | Some u \<Rightarrow>
            (let x = fresh \<Gamma> [b] in
             case k_infer K ((x, A) # \<Gamma>) (inst0 b (FVar x)) of
               None \<Rightarrow> None
             | Some \<tau> \<Rightarrow> Some (ForallE A (abs0 x \<tau>))))
    | ForallE A b \<Rightarrow> (case k_isort K \<Gamma> A of
          None \<Rightarrow> None
        | Some u \<Rightarrow>
            (let x = fresh \<Gamma> [b] in
             case k_isort K ((x, A) # \<Gamma>) (inst0 b (FVar x)) of
               None \<Rightarrow> None
             | Some v \<Rightarrow> Some (Sort (level.IMax u v))))
    | LetE A v b nd \<Rightarrow> (case k_isort K \<Gamma> A of
          None \<Rightarrow> None
        | Some u \<Rightarrow> if check_expr K \<Gamma> v A then k_infer K \<Gamma> (inst0 b v) else None)
    | Lit l \<Rightarrow> (case l of
          literal.Nat n \<Rightarrow> Some (Const (Name STR ''Nat'') [])
        | literal.String s \<Rightarrow> Some (Const (Name STR ''String'') []))
    | Proj S i s \<Rightarrow> infer_proj C K \<Gamma> S i s)"

definition isort_step :: "cenv \<Rightarrow> whnf_funs \<Rightarrow> chk_funs \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> level option" where
  "isort_step C W K \<Gamma> T \<equiv> (case k_infer K \<Gamma> T of
      None \<Rightarrow> None
    | Some \<tau> \<Rightarrow> ensure_sort K \<Gamma> \<tau>)"

subsection \<open>Normalisation that uses typing\<close>

text \<open>
  The K-rule. A recursor \<open>r\<close> listed in \<open>c_krec\<close> belongs to a proposition \<open>I\<close> whose only
  constructor \<open>k\<close> has no fields. If the major premise \<open>mj\<close> has a type \<open>I ps is\<close> and the
  constructor applied to \<open>ps\<close> has that type too, then the two are proofs of the same
  proposition and \<open>mj\<close> may be replaced by the constructor application. The table is only a
  hint: everything needed is checked here.
\<close>
definition major_K :: "cenv \<Rightarrow> chk_funs \<Rightarrow> lctx \<Rightarrow> name \<Rightarrow> expr \<Rightarrow> expr option" where
  "major_K C K \<Gamma> r mj \<equiv> (case c_krec C r of
      None \<Rightarrow> None
    | Some (I, k, np) \<Rightarrow> (case k_infer K \<Gamma> mj of
        None \<Rightarrow> None
      | Some T \<Rightarrow> (case k_isort K \<Gamma> T of
          None \<Rightarrow> None
        | Some l \<Rightarrow> (case k_whnf K \<Gamma> T of
            None \<Rightarrow> None
          | Some T' \<Rightarrow> (case strip_app T' of
              (Const I' ls, targs) \<Rightarrow>
                (let new = mkApps (Const k ls) (take np targs) in
                 if I' = I \<and> new \<noteq> mj \<and> equivL_dec l level.Zero \<and> check_expr K \<Gamma> new T'
                 then Some new else None)
            | _ \<Rightarrow> None)))))"

text \<open>
  A term that \<open>w_full\<close> left stuck on the major premise of a recursor or on the argument of a
  projection. For a recursor with the K-rule, apply that rule to the major premise; otherwise
  normalise the subterm with typing.

  The outer \<open>None\<close> means that a function called here gave no answer, \<open>Some None\<close> that there is
  nothing to do. They are kept apart so that more fuel can only turn a missing answer into an
  answer and never changes one.
\<close>
definition unstick_step :: "cenv \<Rightarrow> chk_funs \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> expr option option" where
  "unstick_step C K \<Gamma> e \<equiv> (case e of
      Proj S i s \<Rightarrow> (case k_whnf K \<Gamma> s of
          None \<Rightarrow> None
        | Some s' \<Rightarrow> Some (if s' \<noteq> s then Some (Proj S i s') else None))
    | _ \<Rightarrow> (case strip_app e of
        (Const r us, as) \<Rightarrow> (case c_strict C r of
            Some m \<Rightarrow>
              if m < length as then
                (case c_krec C r of
                  Some kr \<Rightarrow> (case major_K C K \<Gamma> r (as ! m) of
                      Some new \<Rightarrow> Some (Some (mkApps (Const r us) (as[m := new])))
                    | None \<Rightarrow> None)
                | None \<Rightarrow> (case k_whnf K \<Gamma> (as ! m) of
                    None \<Rightarrow> None
                  | Some mj \<Rightarrow>
                      Some (if mj \<noteq> as ! m then Some (mkApps (Const r us) (as[m := mj]))
                            else None)))
              else Some None
          | None \<Rightarrow> Some None)
      | _ \<Rightarrow> Some None))"

definition whnf_step :: "cenv \<Rightarrow> whnf_funs \<Rightarrow> chk_funs \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> expr option" where
  "whnf_step C W K \<Gamma> e \<equiv> (case w_full W e of
      None \<Rightarrow> None
    | Some e1 \<Rightarrow> (case unstick_step C K \<Gamma> e1 of
        None \<Rightarrow> None
      | Some None \<Rightarrow> Some e1
      | Some (Some e2) \<Rightarrow> k_whnf K \<Gamma> e2))"

subsection \<open>Definitional equality\<close>

definition delta_height :: "cenv \<Rightarrow> expr \<Rightarrow> nat option" where
  "delta_height C e \<equiv> (case fst (strip_app e) of
      Const c us \<Rightarrow> (case c_defn C c of Some (ps, v, h) \<Rightarrow> Some h | None \<Rightarrow> None)
    | _ \<Rightarrow> None)"

text \<open>Equal heads: the same term, or the same constant at equivalent levels.\<close>
definition head_eq :: "expr \<Rightarrow> expr \<Rightarrow> bool" where
  "head_eq h h' \<equiv> h = h' \<or> (case h of
      Const c us \<Rightarrow> (case h' of
          Const c' vs \<Rightarrow> c = c' \<and> list_all2 equivL_dec us vs
        | _ \<Rightarrow> False)
    | _ \<Rightarrow> False)"

text \<open>Applications with equal heads and pairwise equal arguments.\<close>
definition spine_eq :: "chk_funs \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" where
  "spine_eq K \<Gamma> a b \<equiv> (case strip_app a of (h, as) \<Rightarrow> (case strip_app b of (h', bs) \<Rightarrow>
     length as = length bs \<and> (head_eq h h' \<or> (as \<noteq> [] \<and> k_defeq K \<Gamma> h h')) \<and>
     list_all2 (k_defeq K \<Gamma>) as bs))"

text \<open>\<open>e\<close> against a lambda, by eta-expanding \<open>e\<close>.\<close>
definition eta_eq :: "chk_funs \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" where
  "eta_eq K \<Gamma> e lam \<equiv> (case k_infer K \<Gamma> e of
      None \<Rightarrow> False
    | Some F \<Rightarrow> (case ensure_pi K \<Gamma> F of
        None \<Rightarrow> False
      | Some (A, B) \<Rightarrow> k_defeq K \<Gamma> (Lam A (App e (BVar 0))) lam))"

text \<open>
  Eta for structures: \<open>t\<close>, whose type is the structure \<open>S\<close>, equals the constructor of \<open>S\<close>
  applied to the projections of \<open>t\<close>. So \<open>t\<close> equals a constructor application \<open>s\<close> if that
  expansion does; and if \<open>S\<close> has no fields, \<open>t\<close> equals every \<open>s\<close> of the same type. The
  expansion is compared with \<open>s\<close> argument by argument (\<open>spine_eq\<close>) and not with the general
  test, which would try this rule on the same pair again.
\<close>
definition eta_struct :: "cenv \<Rightarrow> chk_funs \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" where
  "eta_struct C K \<Gamma> t s \<equiv> (case k_infer K \<Gamma> t of
      None \<Rightarrow> False
    | Some T' \<Rightarrow> (case k_isort K \<Gamma> T' of
        None \<Rightarrow> False
      | Some l \<Rightarrow> (case k_whnf K \<Gamma> T' of
          None \<Rightarrow> False
        | Some T \<Rightarrow> (case strip_app T of
            (Const S us, as) \<Rightarrow> (case c_struct C S of
                Some (ctor, np, nf) \<Rightarrow>
                  (let ex = mkApps (Const ctor us) (as @ map (\<lambda>i. Proj S i t) [0..<nf]) in
                   length as = np \<and> check_expr K \<Gamma> ex T \<and>
                   (if nf = 0 then check_expr K \<Gamma> s T
                    else (case fst (strip_app s) of
                        Const k vs \<Rightarrow> k = ctor \<and> spine_eq K \<Gamma> ex s
                      | _ \<Rightarrow> False)))
              | None \<Rightarrow> False)
          | _ \<Rightarrow> False))))"

text \<open>A literal against a constructor application, through the literal's constructor form.\<close>
definition lit_eq :: "chk_funs \<Rightarrow> lctx \<Rightarrow> literal \<Rightarrow> expr \<Rightarrow> bool" where
  "lit_eq K \<Gamma> l other \<equiv> (case fst (strip_app other) of
      Const c us \<Rightarrow> k_defeq K \<Gamma> (lit_unfold l) other
    | _ \<Rightarrow> False)"

text \<open>Two binders: equal domains, and equal bodies under a fresh variable.\<close>
definition binder_eq :: "bool \<Rightarrow> chk_funs \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" where
  "binder_eq is_pi K \<Gamma> A t A' t' \<equiv> k_defeq K \<Gamma> A A' \<and>
     (let x = fresh \<Gamma> [t, t'];
          bo = inst0 t (FVar x);
          bo' = inst0 t' (FVar x);
          \<Gamma>' = (x, A) # \<Gamma>
      in (if is_pi then k_isort K \<Gamma>' bo \<noteq> None else k_infer K \<Gamma>' bo \<noteq> None) \<and>
         k_infer K \<Gamma>' bo' \<noteq> None \<and> k_defeq K \<Gamma>' bo bo')"

text \<open>Terms of the same shape, neither a lambda nor a literal.\<close>
definition same_shape :: "chk_funs \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" where
  "same_shape K \<Gamma> a b \<equiv> (case a of
      Sort u \<Rightarrow> (case b of Sort v \<Rightarrow> equivL_dec u v | _ \<Rightarrow> False)
    | Const c us \<Rightarrow> (case b of Const c' vs \<Rightarrow> head_eq a b | _ \<Rightarrow> False)
    | ForallE A t \<Rightarrow> (case b of ForallE A' t' \<Rightarrow> binder_eq True K \<Gamma> A t A' t' | _ \<Rightarrow> False)
    | Proj S i s \<Rightarrow> (case b of
          Proj S' i' s' \<Rightarrow> S = S' \<and> i = i' \<and> k_defeq K \<Gamma> s s'
        | _ \<Rightarrow> False)
    | App f x \<Rightarrow> (case b of App g y \<Rightarrow> spine_eq K \<Gamma> a b | _ \<Rightarrow> False)
    | _ \<Rightarrow> False)"

definition structural :: "cenv \<Rightarrow> chk_funs \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" where
  "structural C K \<Gamma> a b \<equiv>
     (case a of
        Lam A t \<Rightarrow> (case b of
            Lam A' t' \<Rightarrow> binder_eq False K \<Gamma> A t A' t'
          | _ \<Rightarrow> eta_eq K \<Gamma> b a)
      | Lit l \<Rightarrow> (case b of
            Lam A' t' \<Rightarrow> eta_eq K \<Gamma> a b
          | Lit l' \<Rightarrow> False
          | _ \<Rightarrow> lit_eq K \<Gamma> l b)
      | _ \<Rightarrow> (case b of
            Lam A' t' \<Rightarrow> eta_eq K \<Gamma> a b
          | Lit l \<Rightarrow> lit_eq K \<Gamma> l a
          | _ \<Rightarrow> same_shape K \<Gamma> a b \<or> eta_struct C K \<Gamma> a b \<or> eta_struct C K \<Gamma> b a))"

text \<open>Two proofs of the same proposition.\<close>
definition proof_irrel :: "chk_funs \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" where
  "proof_irrel K \<Gamma> a b \<equiv> (case k_infer K \<Gamma> a of
      None \<Rightarrow> False
    | Some P \<Rightarrow> (case k_isort K \<Gamma> P of
        None \<Rightarrow> False
      | Some l \<Rightarrow> equivL_dec l level.Zero \<and> (case k_infer K \<Gamma> b of
          None \<Rightarrow> False
        | Some P' \<Rightarrow> P' = P \<or> (k_isort K \<Gamma> P' \<noteq> None \<and> k_defeq K \<Gamma> P' P))))"

text \<open>
  Both sides are in weak head normal form except for unfolding definitions. The definition of
  greater height is unfolded first; for the same definition on both sides the arguments are
  compared before unfolding. If nothing unfolds and the terms differ in structure, a side that
  is stuck may still make progress with typing (\<open>unstick_step\<close>).
\<close>
definition lazy_delta :: "cenv \<Rightarrow> chk_funs \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" where
  "lazy_delta C K \<Gamma> a b \<equiv> a = b \<or>
     (let left = (case unfold_def C a of Some a' \<Rightarrow> k_defeq K \<Gamma> a' b | None \<Rightarrow> False);
          right = (case unfold_def C b of Some b' \<Rightarrow> k_defeq K \<Gamma> a b' | None \<Rightarrow> False);
          both = (case unfold_def C a of
                    Some a' \<Rightarrow> (case unfold_def C b of
                        Some b' \<Rightarrow> k_defeq K \<Gamma> a' b'
                      | None \<Rightarrow> False)
                  | None \<Rightarrow> False)
      in case delta_height C a of
           None \<Rightarrow> (case delta_height C b of
               None \<Rightarrow> structural C K \<Gamma> a b \<or>
                 (case unstick_step C K \<Gamma> a of
                    Some (Some a') \<Rightarrow> k_defeq K \<Gamma> a' b | _ \<Rightarrow> False) \<or>
                 (case unstick_step C K \<Gamma> b of
                    Some (Some b') \<Rightarrow> k_defeq K \<Gamma> a b' | _ \<Rightarrow> False)
             | Some j \<Rightarrow> right)
         | Some i \<Rightarrow> (case delta_height C b of
               None \<Rightarrow> left
             | Some j \<Rightarrow>
                 (fst (strip_app a) = fst (strip_app b) \<and> spine_eq K \<Gamma> a b) \<or>
                 (if j < i then left else if i < j then right else both)))"

text \<open>
  Proof irrelevance comes first: once two terms are known to be proofs of the same proposition,
  the terms themselves are not looked at.
\<close>
definition defeq_step :: "cenv \<Rightarrow> whnf_funs \<Rightarrow> chk_funs \<Rightarrow> lctx \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" where
  "defeq_step C W K \<Gamma> a b \<equiv> a = b \<or> proof_irrel K \<Gamma> a b \<or> (case w_core W a of
      None \<Rightarrow> False
    | Some a1 \<Rightarrow> (case w_core W b of
        None \<Rightarrow> False
      | Some b1 \<Rightarrow> lazy_delta C K \<Gamma> a1 b1))"

primrec chk_fuel :: "nat \<Rightarrow> cenv \<Rightarrow> whnf_funs \<Rightarrow> chk_funs" where
  "chk_fuel 0 C W = \<lparr>k_infer = \<lambda>_ _. None, k_isort = \<lambda>_ _. None, k_defeq = \<lambda>_ _ _. False,
     k_whnf = \<lambda>_ _. None\<rparr>"
| "chk_fuel (Suc n) C W =
     (let K = chk_fuel n C W in
      \<lparr>k_infer = infer_step C W K, k_isort = isort_step C W K, k_defeq = defeq_step C W K,
       k_whnf = whnf_step C W K\<rparr>)"

section \<open>Checking declarations\<close>

definition checker :: "cenv \<Rightarrow> nat \<Rightarrow> chk_funs" where
  "checker C n \<equiv> chk_fuel n C (whnf_fuel n C)"

text \<open>\<open>ty\<close> is a type.\<close>
definition check_type :: "cenv \<Rightarrow> nat \<Rightarrow> expr \<Rightarrow> bool" where
  "check_type C n ty \<equiv> k_isort (checker C n) [] ty \<noteq> None"

text \<open>\<open>v\<close> has type \<open>ty\<close>.\<close>
definition check_value :: "cenv \<Rightarrow> nat \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" where
  "check_value C n v ty \<equiv> check_expr (checker C n) [] v ty"

section \<open>What soundness means\<close>

definition whnf_sound :: "env \<Rightarrow> whnf_funs \<Rightarrow> bool" where
  "whnf_sound E W \<equiv>
     (\<forall>e e'. w_core W e = Some e' \<longrightarrow> steps E e e') \<and>
     (\<forall>e e'. w_full W e = Some e' \<longrightarrow> steps E e e')"

definition chk_sound :: "env \<Rightarrow> chk_funs \<Rightarrow> bool" where
  "chk_sound E K \<equiv>
     (\<forall>\<Gamma> e \<tau>. k_infer K \<Gamma> e = Some \<tau> \<longrightarrow> E;map_of \<Gamma> \<turnstile> e : \<tau>) \<and>
     (\<forall>\<Gamma> T u. k_isort K \<Gamma> T = Some u \<longrightarrow> E;map_of \<Gamma> \<turnstile> T : Sort u) \<and>
     (\<forall>\<Gamma> a b \<tau>a \<tau>b. k_defeq K \<Gamma> a b \<longrightarrow> E;map_of \<Gamma> \<turnstile> a : \<tau>a \<longrightarrow> E;map_of \<Gamma> \<turnstile> b : \<tau>b \<longrightarrow>
        E;map_of \<Gamma> \<turnstile> a \<equiv> b : \<tau>a) \<and>
     (\<forall>\<Gamma> e e' \<tau>. k_whnf K \<Gamma> e = Some e' \<longrightarrow> E;map_of \<Gamma> \<turnstile> e : \<tau> \<longrightarrow>
        E;map_of \<Gamma> \<turnstile> e \<equiv> e' : \<tau>)"

end
