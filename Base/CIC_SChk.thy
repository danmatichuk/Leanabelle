theory CIC_SChk
  imports CIC_Tm CIC_Subst CIC_Level "HOL-Library.AList_Mapping"
begin

text \<open>
  A type checker whose soundness is proved directly against the set-theoretic interpretation
  (\<open>CIC_SChk_Sound.thy\<close>), without a detour through the typing judgment and its metatheory.

  It follows the kernel, but is stricter where the model needs it: a beta step first checks that
  the argument has the type written on the lambda, and a rule of a recursor or a projection of a
  constructor first checks the arguments against the argument types of the constant. It is also
  restricted: the only recursors that compute are those of \<open>Nat\<close> and \<open>Eq\<close>, there is no eta for
  structures, and strings are not supported.

  The checker is one recursive function on requests, without fuel; a call that does not
  terminate has no result.
\<close>

section \<open>Environments\<close>

text \<open>
  Types of the constants, definitions that unfold (with their height), and structures, as in
  \<open>cenv\<close> but with closed terms. There is no table of computation rules: the rules of the
  recursors of \<open>Nat\<close> and \<open>Eq\<close> are built in.
\<close>
text \<open>
  Operations on natural numbers that are computed on literals, as Lean's kernel does. An
  environment says which of its constants are such operations (\<open>s_natop\<close>); a model has to
  agree (\<open>natop_ok\<close> in \<open>CIC_SChk_Sound\<close>). The comparisons are here as functions into the
  numbers (one for true); Lean's comparisons have a result in \<open>Bool\<close> and are constants of the
  other kind (\<open>FEqn\<close>): on literals they are rewritten with an equation of the environment,
  whose right side is in terms of such a function.
\<close>
unbundle bit_operations_syntax

datatype natop = OAdd | OSub | OMul | ODiv | OMod | OPow | OBle | OBeq
  | OAnd | OOr | OXor | OShl | OShr | OGcd

fun nat_op :: "natop \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "nat_op OAdd m n = m + n"
| "nat_op OSub m n = m - n"
| "nat_op OMul m n = m * n"
| "nat_op ODiv m n = m div n"
| "nat_op OMod m n = m mod n"
| "nat_op OPow m n = m ^ n"
| "nat_op OBle m n = (if m \<le> n then 1 else 0)"
| "nat_op OBeq m n = (if m = n then 1 else 0)"
| "nat_op OAnd m n = m AND n"
| "nat_op OOr m n = m OR n"
| "nat_op OXor m n = m XOR n"
| "nat_op OShl m n = m * 2 ^ n"
| "nat_op OShr m n = m div 2 ^ n"
| "nat_op OGcd m n = gcd m n"

datatype natfn = FOp natop | FEqn name

text \<open>
  Computation rules by equations (\<open>s_rule\<close>). For a constant \<open>R\<close>, like a recursor that is
  implemented by a definition: the number \<open>n\<close> of its arguments before the one that is looked
  at, and for constants \<open>c\<close> that this argument may be an application of (constructors), the
  number of leading arguments of \<open>c\<close> that are passed over (parameters) and the name of a
  theorem \<open>\<forall>xs. R xs\<^sub>1 (c \<dots> xs\<^sub>2) = rhs\<close>. The checker rewrites with it after checking the
  arguments against the statement of the theorem, so that nothing has to be known about what
  is recorded: a rule that does not fit does not apply. A constant with an entry here is not
  unfolded (\<open>s_unf\<close>); the constants \<open>c\<close> get an entry without rules for that, so that an
  application of a constructor stays one.
\<close>
text \<open>
  Definitions recorded with their bodies (\<open>s_litdef\<close>): the parameters as fresh variables \<open>xs\<close>
  with their types \<open>As\<close>, and the body under the \<open>\<lambda>\<close>-binders in terms of the variables. Such a
  body is a structure built from the parameters (an instance, \<open>\<lambda>x\<^sub>1 \<dots> x\<^sub>n. S.mk as\<close>, whose
  fields may be structures again), or a projection of a parameter (a projection function). The
  structures nested in it are checked once, when it is recorded (\<open>s_lit_nodes\<close>); a chain of
  projections of the definition applied to arguments is then followed through the body without
  unfolding it and without checking constructor arguments again (\<open>s_res\<close>), once the arguments
  are checked against the types. What the model has to satisfy for that is \<open>lit_beta_ok\<close> and
  \<open>lit_node_ok\<close> in \<open>CIC_SChk_Sound\<close>.
\<close>
record senv =
  s_const :: "name \<rightharpoonup> name list \<times> tm"
  s_defn :: "name \<rightharpoonup> name list \<times> tm \<times> nat"
  s_struct :: "name \<rightharpoonup> name \<times> nat \<times> nat"
  s_natop :: "name \<rightharpoonup> natfn"
  s_rule :: "name \<rightharpoonup> nat \<times> (name \<times> nat \<times> name) list"
  s_litdef :: "name \<rightharpoonup> fvarId list \<times> tm list \<times> tm"

text \<open>
  A context: the types of the free variables, and a bound above every variable and every free
  variable of their types, from which new variables are taken. That the bound is one is part of
  what a context has to satisfy (\<open>ctxs\<close> in \<open>CIC_SChk_Sound\<close>). The checker uses only the
  operations below; the generated code represents a context differently (\<open>CIC_SRun\<close>).
\<close>
datatype tctx = Ctx (cmap: "(fvarId, tm) mapping") (cbound: nat)

definition cnil :: tctx where "cnil = Ctx Mapping.empty 0"

definition cext :: "fvarId \<Rightarrow> tm \<Rightarrow> tctx \<Rightarrow> tctx" where
  "cext x A \<Gamma> = Ctx (Mapping.update x A (cmap \<Gamma>)) (max (cbound \<Gamma>) (Suc (max x (tMaxFV A))))"

text \<open>The type of a variable.\<close>
definition ctx_ty :: "tctx \<Rightarrow> fvarId \<Rightarrow> tm option" where
  "ctx_ty \<Gamma> x = Mapping.lookup (cmap \<Gamma>) x"

section \<open>Requests and answers\<close>

datatype req =
    RInfer tctx tm         \<comment> \<open>a type of the term\<close>
  | RSort tctx tm          \<comment> \<open>a level \<open>u\<close> such that the term has type \<open>Sort u\<close>\<close>
  | RDefeq tctx tm tm      \<comment> \<open>are the terms definitionally equal?\<close>
  | RWhnf bool tctx tm     \<comment> \<open>weak head normal form, with or without unfolding definitions\<close>
  | RNat tctx tm           \<comment> \<open>the literal of the number that the term normalises to\<close>

datatype resp = PTm tm | PLvl level | PBool bool | PFail

type_synonym chk = "req \<Rightarrow> resp option"

text \<open>Sequencing. An answer of the wrong kind is a failure; for a test, anything but "yes" is "no".\<close>

definition bindT :: "resp option \<Rightarrow> (tm \<Rightarrow> resp option) \<Rightarrow> resp option" where
  "bindT m g = Option.bind m (\<lambda>r. case r of PTm t \<Rightarrow> g t | _ \<Rightarrow> Some PFail)"

definition bindL :: "resp option \<Rightarrow> (level \<Rightarrow> resp option) \<Rightarrow> resp option" where
  "bindL m g = Option.bind m (\<lambda>r. case r of PLvl l \<Rightarrow> g l | _ \<Rightarrow> Some PFail)"

definition andB :: "resp option \<Rightarrow> (unit \<Rightarrow> resp option) \<Rightarrow> resp option" where
  "andB m g = Option.bind m (\<lambda>r. if r = PBool True then g () else Some (PBool False))"

definition orB :: "resp option \<Rightarrow> (unit \<Rightarrow> resp option) \<Rightarrow> resp option" where
  "orB m g = Option.bind m (\<lambda>r. if r = PBool True then Some (PBool True) else g ())"

abbreviation no :: "resp option" where "no \<equiv> Some (PBool False)"
abbreviation yes :: "resp option" where "yes \<equiv> Some (PBool True)"
abbreviation failed :: "resp option" where "failed \<equiv> Some PFail"

lemma bindT_mono [partial_function_mono]:
  assumes "mono_option B" "\<And>y. mono_option (\<lambda>f. C y f)"
  shows "mono_option (\<lambda>f. bindT (B f) (\<lambda>y. C y f))"
  unfolding bindT_def
proof (rule bind_mono[OF assms(1)])
  fix y show "mono_option (\<lambda>f. case y of PTm t \<Rightarrow> C t f | _ \<Rightarrow> failed)"
    by (cases y) (simp_all add: assms(2) partial_function_mono)
qed

lemma bindL_mono [partial_function_mono]:
  assumes "mono_option B" "\<And>y. mono_option (\<lambda>f. C y f)"
  shows "mono_option (\<lambda>f. bindL (B f) (\<lambda>y. C y f))"
  unfolding bindL_def
proof (rule bind_mono[OF assms(1)])
  fix y show "mono_option (\<lambda>f. case y of PLvl l \<Rightarrow> C l f | _ \<Rightarrow> failed)"
    by (cases y) (simp_all add: assms(2) partial_function_mono)
qed

lemma andB_mono [partial_function_mono]:
  assumes "mono_option B" "\<And>y. mono_option (\<lambda>f. C y f)"
  shows "mono_option (\<lambda>f. andB (B f) (\<lambda>y. C y f))"
  unfolding andB_def
  by (rule bind_mono[OF assms(1)]) (auto intro: assms(2) partial_function_mono)

lemma orB_mono [partial_function_mono]:
  assumes "mono_option B" "\<And>y. mono_option (\<lambda>f. C y f)"
  shows "mono_option (\<lambda>f. orB (B f) (\<lambda>y. C y f))"
  unfolding orB_def
  by (rule bind_mono[OF assms(1)]) (auto intro: assms(2) partial_function_mono)

section \<open>Auxiliary functions\<close>

text \<open>A variable above everything in the context and above the given bound.\<close>
definition tfresh :: "tctx \<Rightarrow> nat \<Rightarrow> fvarId" where
  "tfresh \<Gamma> n \<equiv> max (cbound \<Gamma>) (Suc n)"

text \<open>
  The definition of a constant, for unfolding. A constant with rules (\<open>s_rule\<close>) is not unfolded:
  like a recursor, it computes by its rules only, and is stuck otherwise.
\<close>
definition s_unf :: "senv \<Rightarrow> name \<Rightarrow> (name list \<times> tm \<times> nat) option" where
  "s_unf C c = (case s_rule C c of Some r \<Rightarrow> None | None \<Rightarrow> s_defn C c)"

text \<open>The height of the definition at the head, if it unfolds.\<close>
definition theight :: "senv \<Rightarrow> tm \<Rightarrow> nat option" where
  "theight C t \<equiv> (case tview (fst (tspine t)) of
      VConst c us \<Rightarrow> (case s_unf C c of Some (ps, v, h) \<Rightarrow> Some h | None \<Rightarrow> None)
    | _ \<Rightarrow> None)"

text \<open>Unfolding the definition at the head.\<close>
definition tunfold :: "senv \<Rightarrow> tm \<Rightarrow> tm option" where
  "tunfold C t \<equiv> (case tspine t of (h, as) \<Rightarrow> (case tview h of
      VConst c us \<Rightarrow> (case s_unf C c of
          Some (ps, v, hh) \<Rightarrow> if length us = length ps then Some (tApps (tInstL ps us v) as) else None
        | None \<Rightarrow> None)
    | _ \<Rightarrow> None))"

text \<open>The type of field \<open>j + n\<close>, as \<open>proj_type\<close>.\<close>
fun tproj_type :: "name \<Rightarrow> tm \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> tm option" where
  "tproj_type S e j 0 T = (case tview T of VPi A B \<Rightarrow> Some A | _ \<Rightarrow> None)"
| "tproj_type S e j (Suc n) T = (case tview T of
      VPi A B \<Rightarrow> tproj_type S e (Suc j) n (bopen B (tProj S j e))
    | _ \<Rightarrow> None)"

text \<open>Instantiating the leading binders of a type.\<close>
fun tforalls :: "tm list \<Rightarrow> tm \<Rightarrow> tm option" where
  "tforalls [] T = Some T"
| "tforalls (a # as) T = (case tview T of VPi A B \<Rightarrow> tforalls as (bopen B a) | _ \<Rightarrow> None)"

section \<open>The parts of the checker\<close>

text \<open>In all of these, \<open>k\<close> is the checker itself, for the recursive calls.\<close>

text \<open>\<open>e\<close> has type \<open>A\<close>.\<close>
definition s_check :: "chk \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> resp option" where
  "s_check k \<Gamma> e A = bindT (k (RInfer \<Gamma> e)) (\<lambda>A'. if A' = A then yes else k (RDefeq \<Gamma> A' A))"

text \<open>A type as a function type.\<close>
definition s_as_pi :: "chk \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> resp option" where
  "s_as_pi k \<Gamma> F = (case tview F of VPi A B \<Rightarrow> Some (PTm F) | _ \<Rightarrow> k (RWhnf True \<Gamma> F))"

text \<open>The arguments have the argument types of \<open>T\<close>, one after the other.\<close>
fun s_spine :: "chk \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> tm list \<Rightarrow> resp option" where
  "s_spine k \<Gamma> T [] = yes"
| "s_spine k \<Gamma> T (a # as) = (case tview T of
      VPi A B \<Rightarrow> andB (s_check k \<Gamma> a A) (\<lambda>_. s_spine k \<Gamma> (bopen B a) as)
    | _ \<Rightarrow> no)"

text \<open>The arguments have the given types, one by one.\<close>
fun s_args :: "chk \<Rightarrow> tctx \<Rightarrow> tm list \<Rightarrow> tm list \<Rightarrow> resp option" where
  "s_args k \<Gamma> [] [] = yes"
| "s_args k \<Gamma> (a # as) (T # Ts) = andB (s_check k \<Gamma> a T) (\<lambda>_. s_args k \<Gamma> as Ts)"
| "s_args k \<Gamma> _ _ = no"

text \<open>
  Definitions whose value is a structure built from its parameters (\<open>s_litdef\<close>): what is recorded
  for them is found by opening the parameters with fresh variables (\<open>tele\<close>, \<open>lit_data\<close>), and
  checked then (\<open>s_lit_tele\<close>).
\<close>

text \<open>
  The term with up to \<open>f\<close> leading \<open>let\<close>s replaced by their bodies with the bound values in:
  Lean's structure instances (\<open>{ s with \<dots> }\<close>) put \<open>let\<close>s around the constructor application.
\<close>
primrec zeta :: "nat \<Rightarrow> tm \<Rightarrow> tm" where
  "zeta 0 t = t"
| "zeta (Suc f) t = (case tview t of VLet A v b nd \<Rightarrow> zeta f (bopen b v) | _ \<Rightarrow> t)"

text \<open>The term with its leading \<open>\<lambda>\<close>-binders opened with the arguments, as far as there are both.\<close>
fun open_lams :: "tm \<Rightarrow> tm list \<Rightarrow> tm" where
  "open_lams t [] = t"
| "open_lams t (a # as) = (case tview t of VLam A b \<Rightarrow> open_lams (bopen b a) as | _ \<Rightarrow> t)"

text \<open>The context and the fresh variables that the first \<open>n\<close> \<open>\<lambda>\<close>-binders are opened with.\<close>
fun tele :: "tctx \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> tctx \<times> fvarId list" where
  "tele \<Gamma> 0 t = (\<Gamma>, [])"
| "tele \<Gamma> (Suc n) t = (case tview t of
      VLam A b \<Rightarrow>
        (let x = tfresh \<Gamma> (max (tMaxFV A) (bMaxFV b)) in
         (case tele (cext x A \<Gamma>) n (bopen b (tFVar x)) of (\<Gamma>', xs) \<Rightarrow> (\<Gamma>', x # xs)))
    | _ \<Rightarrow> (\<Gamma>, []))"

text \<open>The number of leading \<open>\<lambda>\<close>-binders.\<close>
primrec elams :: "expr \<Rightarrow> nat" where
  "elams (BVar i) = 0"
| "elams (FVar x) = 0"
| "elams (Sort l) = 0"
| "elams (Const c us) = 0"
| "elams (App f a) = 0"
| "elams (Lam A b) = Suc (elams b)"
| "elams (ForallE A b) = 0"
| "elams (LetE A v b nd) = 0"
| "elams (Lit l) = 0"
| "elams (Proj S i e) = 0"

lift_definition tlams :: "tm \<Rightarrow> nat" is elams .

text \<open>
  What is recorded for a definition with the value \<open>v\<close> (\<open>s_litdef\<close>): its \<open>\<lambda>\<close>-binders opened with
  fresh variables, their types, and the body under them, with the leading \<open>let\<close>s replaced.
\<close>
definition lit_data :: "tm \<Rightarrow> (fvarId list \<times> tm list \<times> tm) option" where
  "lit_data v = (case tele cnil (tlams v) v of (\<Gamma>', xs) \<Rightarrow>
     Some (xs, map (\<lambda>x. case ctx_ty \<Gamma>' x of Some A \<Rightarrow> A | None \<Rightarrow> tFVar x) xs,
       zeta 64 (open_lams v (map tFVar xs))))"

text \<open>The head of the result type of a type of a constant.\<close>
primrec eres_head :: "expr \<Rightarrow> name option" where
  "eres_head (BVar i) = None"
| "eres_head (FVar x) = None"
| "eres_head (Sort l) = None"
| "eres_head (Const c us) = Some c"
| "eres_head (App f a) = eres_head f"
| "eres_head (Lam A b) = None"
| "eres_head (ForallE A b) = eres_head b"
| "eres_head (LetE A v b nd) = None"
| "eres_head (Lit l) = None"
| "eres_head (Proj S i e) = None"

lift_definition tres_head :: "tm \<Rightarrow> name option" is eres_head .

text \<open>
  Whether a constant is the constructor of a structure, by the head of its result type: which
  structures a recorded body is looked into for. Nothing depends on what it says, only on its
  being the same when a body is recorded and when it is used.
\<close>
definition is_ctor :: "senv \<Rightarrow> name \<Rightarrow> bool" where
  "is_ctor C c = (case s_const C c of
      Some (ps, cty) \<Rightarrow> (case tres_head cty of
          Some S \<Rightarrow> (case s_struct C S of Some (c', np, nf) \<Rightarrow> c' = c | None \<Rightarrow> False)
        | None \<Rightarrow> False)
    | None \<Rightarrow> False)"

definition s_infer_proj :: "senv \<Rightarrow> chk \<Rightarrow> tctx \<Rightarrow> name \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> resp option" where
  "s_infer_proj C k \<Gamma> S i s =
     bindT (k (RInfer \<Gamma> s)) (\<lambda>T0'. bindT (k (RWhnf True \<Gamma> T0')) (\<lambda>T0.
       (case tspine T0 of (h, as) \<Rightarrow> (case tview h of
          VConst c us \<Rightarrow> (case s_struct C S of
              Some (ctor, np, nf) \<Rightarrow> (case s_const C ctor of
                  Some (ps, cty) \<Rightarrow>
                    if c = S \<and> length us = length ps \<and> length as = np \<and> i < nf then
                      (case tforalls as (tInstL ps us cty) of
                        Some T \<Rightarrow> (case tproj_type S s 0 i T of
                            Some \<tau> \<Rightarrow> Some (PTm \<tau>)
                          | None \<Rightarrow> failed)
                      | None \<Rightarrow> failed)
                    else failed
                | None \<Rightarrow> failed)
            | None \<Rightarrow> failed)
        | _ \<Rightarrow> failed))))"

definition s_infer :: "senv \<Rightarrow> chk \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> resp option" where
  "s_infer C k \<Gamma> e = (case tview e of
      VFVar x \<Rightarrow> (case ctx_ty \<Gamma> x of Some A \<Rightarrow> Some (PTm A) | None \<Rightarrow> failed)
    | VSort u \<Rightarrow> Some (PTm (tSort (level.Succ u)))
    | VConst c us \<Rightarrow> (case s_const C c of
          Some (ps, \<tau>) \<Rightarrow> if length us = length ps then Some (PTm (tInstL ps us \<tau>)) else failed
        | None \<Rightarrow> failed)
    | VApp f a \<Rightarrow>
        bindT (k (RInfer \<Gamma> f)) (\<lambda>F. bindT (s_as_pi k \<Gamma> F) (\<lambda>P.
          (case tview P of
            VPi A B \<Rightarrow>
              bindT (k (RInfer \<Gamma> a)) (\<lambda>A'.
                if A' = A then Some (PTm (bopen B a))
                else Option.bind (k (RDefeq \<Gamma> A' A)) (\<lambda>r.
                  if r = PBool True then Some (PTm (bopen B a)) else failed))
          | _ \<Rightarrow> failed)))
    | VLam A b \<Rightarrow>
        (let x = tfresh \<Gamma> (max (tMaxFV A) (bMaxFV b)) in
         bindT (k (RInfer (cext x A \<Gamma>) (bopen b (tFVar x)))) (\<lambda>\<tau>.
           Some (PTm (tPi A (bclose x \<tau>)))))
    | VPi A b \<Rightarrow>
        bindL (k (RSort \<Gamma> A)) (\<lambda>u.
          (let x = tfresh \<Gamma> (max (tMaxFV A) (bMaxFV b)) in
           bindL (k (RSort (cext x A \<Gamma>) (bopen b (tFVar x)))) (\<lambda>v.
             Some (PTm (tSort (level.IMax u v))))))
    | VLet A v b nd \<Rightarrow> k (RInfer \<Gamma> (bopen b v))
    | VLit l \<Rightarrow> (case l of literal.Nat n \<Rightarrow> Some (PTm (tConst (Name STR ''Nat'') [])) | _ \<Rightarrow> failed)
    | VProj S i s \<Rightarrow> s_infer_proj C k \<Gamma> S i s
    | VBad \<Rightarrow> failed)"

definition s_sort :: "chk \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> resp option" where
  "s_sort k \<Gamma> T = bindT (k (RInfer \<Gamma> T)) (\<lambda>S.
     bindT (case tview S of VSort u \<Rightarrow> Some (PTm S) | _ \<Rightarrow> k (RWhnf True \<Gamma> S)) (\<lambda>S'.
       (case tview S' of VSort u \<Rightarrow> Some (PLvl u) | _ \<Rightarrow> failed)))"

subsection \<open>Normalisation\<close>

text \<open>A natural number literal as a constructor application; other terms unchanged.\<close>
definition lit_ctor :: "tm \<Rightarrow> tm" where
  "lit_ctor t = (case tview t of
      VLit l \<Rightarrow> (case l of literal.Nat n \<Rightarrow> tLitUnfold l | _ \<Rightarrow> t)
    | _ \<Rightarrow> t)"

text \<open>The number that a literal or \<open>Nat.zero\<close> stands for.\<close>
definition nat_lit :: "tm \<Rightarrow> nat option" where
  "nat_lit t = (case tview t of
      VLit l \<Rightarrow> (case l of literal.Nat n \<Rightarrow> Some n | _ \<Rightarrow> None)
    | VConst c us \<Rightarrow> if c = (Name STR ''Nat.zero'') \<and> us = [] then Some 0 else None
    | _ \<Rightarrow> None)"

text \<open>The free variables of a term; and the same in order, for going through them.\<close>
lift_definition tfvs :: "tm \<Rightarrow> fvarId set" is fvars .

definition tfvl :: "tm \<Rightarrow> fvarId list" where
  "tfvl t = sorted_list_of_set (tfvs t)"

text \<open>
  The literal that a term normalises to: its weak head normal form is a literal, \<open>Nat.zero\<close>, or
  \<open>Nat.succ\<close> of a term with a literal. This is not part of normalisation, where a successor
  stays one; it is what the operations on literals ask of their arguments. A term with free
  variables is not taken to be a literal, as in Lean's kernel: \<open>x + 32768\<close> would otherwise
  be normalised through every \<open>Nat.succ\<close> down to \<open>x\<close>, to find that it is none.
\<close>
definition s_nat :: "chk \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> resp option" where
  "s_nat k \<Gamma> e = (if tfvl e \<noteq> [] then failed else bindT (k (RWhnf True \<Gamma> e)) (\<lambda>e'.
     (case nat_lit e' of
       Some n \<Rightarrow> Some (PTm (tLit (literal.Nat n)))
     | None \<Rightarrow> (case tview e' of
           VApp f b \<Rightarrow> (case tview f of
               VConst c us \<Rightarrow>
                 if c = (Name STR ''Nat.succ'') \<and> us = [] then
                   bindT (k (RNat \<Gamma> b)) (\<lambda>l.
                     (case nat_lit l of
                       Some n \<Rightarrow> Some (PTm (tLit (literal.Nat (Suc n))))
                     | None \<Rightarrow> failed))
                 else failed
             | _ \<Rightarrow> failed)
         | _ \<Rightarrow> failed))))"

text \<open>The two sides of an equation.\<close>
definition eq_sides :: "tm \<Rightarrow> (tm \<times> tm) option" where
  "eq_sides t = (case tspine t of (h, as) \<Rightarrow> (case tview h of
      VConst c us \<Rightarrow>
        if c = (Name STR ''Eq'') \<and> length us = 1 \<and> length as = 3 then Some (as ! 1, as ! 2)
        else None
    | _ \<Rightarrow> None))"

text \<open>
  A constant \<open>c\<close> applied to the literals of \<open>m\<close> and \<open>n\<close>, rewritten with the theorem \<open>E\<close> of the
  environment: the literals are checked against the binders of its statement, the instance of
  the left side has to be the term, and the result is the instance of the right side.
\<close>
definition s_nateqn_red :: "senv \<Rightarrow> chk \<Rightarrow> tctx \<Rightarrow> name \<Rightarrow> name \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> resp option" where
  "s_nateqn_red C k \<Gamma> c E m n = (case s_const C E of
      Some (psE, tyE) \<Rightarrow>
        if psE = [] then
          Option.bind (s_spine k \<Gamma> (tInstL psE [] tyE)
              [tLit (literal.Nat m), tLit (literal.Nat n)]) (\<lambda>r.
            if r = PBool True then
              (case tforalls [tLit (literal.Nat m), tLit (literal.Nat n)] (tInstL psE [] tyE) of
                Some body \<Rightarrow> (case eq_sides body of
                    Some (l, rr) \<Rightarrow>
                      Option.bind (k (RDefeq \<Gamma>
                          (tApps (tConst c []) [tLit (literal.Nat m), tLit (literal.Nat n)]) l)) (\<lambda>d.
                        if d = PBool True then Some (PTm rr) else failed)
                  | None \<Rightarrow> failed)
              | None \<Rightarrow> failed)
            else failed)
        else failed
    | None \<Rightarrow> failed)"

text \<open>
  An operation on natural numbers, applied to two arguments (\<open>f\<close> is the operation applied to
  the first) that normalise to literals: the literal of the result, or what the equation of
  the constant gives. The answer is something that is not a term if this does not apply.
\<close>
definition s_natop_red :: "senv \<Rightarrow> chk \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> resp option" where
  "s_natop_red C k \<Gamma> f b = (case tview f of
      VApp g a \<Rightarrow> (case tview g of
          VConst c us \<Rightarrow> (case s_natop C c of
              Some opn \<Rightarrow>
                if us = [] then
                  bindT (k (RNat \<Gamma> a)) (\<lambda>a'. bindT (k (RNat \<Gamma> b)) (\<lambda>b'.
                    (case nat_lit a' of
                      Some m \<Rightarrow> (case nat_lit b' of
                          Some n \<Rightarrow> (case opn of
                              FOp opr \<Rightarrow> Some (PTm (tLit (literal.Nat (nat_op opr m n))))
                            | FEqn E \<Rightarrow> s_nateqn_red C k \<Gamma> c E m n)
                        | None \<Rightarrow> failed)
                    | None \<Rightarrow> failed)))
                else failed
            | None \<Rightarrow> failed)
        | _ \<Rightarrow> failed)
    | _ \<Rightarrow> failed)"

text \<open>
  \<open>Nat.rec\<close> at levels \<open>us\<close> and of type \<open>T\<close>, applied to motive, the two minor premises and a major
  premise that is a constructor application. All arguments are checked against \<open>T\<close>.
\<close>
definition s_nat_rec :: "chk \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> level list \<Rightarrow> tm list \<Rightarrow> resp option" where
  "s_nat_rec k \<Gamma> T us as = (case as of
      [mo, z, s, mj] \<Rightarrow> (case tview mj of
          VConst c vs \<Rightarrow>
            if c = (Name STR ''Nat.zero'') \<and> vs = [] then
              Option.bind (s_spine k \<Gamma> T as) (\<lambda>r. if r = PBool True then Some (PTm z) else failed)
            else failed
        | VApp f n \<Rightarrow> (case tview f of
              VConst c vs \<Rightarrow>
                if c = (Name STR ''Nat.succ'') \<and> vs = [] then
                  Option.bind (s_spine k \<Gamma> T as) (\<lambda>r.
                    if r = PBool True then
                      Option.bind (s_check k \<Gamma> n (tConst (Name STR ''Nat'') [])) (\<lambda>r'.
                        if r' = PBool True then
                          Some (PTm (tApps s [n, tApps (tConst (Name STR ''Nat.rec'') us) [mo, z, s, n]]))
                        else failed)
                    else failed)
                else failed
            | _ \<Rightarrow> failed)
        | _ \<Rightarrow> failed)
    | _ \<Rightarrow> failed)"

text \<open>The terms of every pair are the same, compared where they are not equal as they are.\<close>
fun s_eqs :: "chk \<Rightarrow> tctx \<Rightarrow> (tm \<times> tm) list \<Rightarrow> resp option" where
  "s_eqs k \<Gamma> [] = yes"
| "s_eqs k \<Gamma> ((a, b) # ps) =
     (if a = b then s_eqs k \<Gamma> ps
      else Option.bind (k (RDefeq \<Gamma> a b)) (\<lambda>r. if r = PBool True then s_eqs k \<Gamma> ps else failed))"

text \<open>
  The application of \<open>c\<close> at levels \<open>us\<close> to \<open>ps\<close> and the major premise \<open>mj\<close> is the left side \<open>l\<close>
  of an instance of a rule. If \<open>l\<close> is an application of \<open>c\<close> to as many arguments, they are
  compared one by one, where they differ: the major premises, and the indices of an inductive
  family, which the left side has as terms in the fields of the constructor. Comparing the whole
  terms would put the application in weak head normal form first, which is where the rule is
  tried: that comes back to the same comparison.
\<close>
definition s_rule_lhs :: "chk \<Rightarrow> tctx \<Rightarrow> name \<Rightarrow> level list \<Rightarrow> tm list \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> resp option" where
  "s_rule_lhs k \<Gamma> c us ps mj l = (case tspine l of (h, las) \<Rightarrow>
     if h = tConst c us \<and> length las = Suc (length ps) then s_eqs k \<Gamma> (zip (ps @ [mj]) las)
     else k (RDefeq \<Gamma> (tApps (tConst c us) (ps @ [mj])) l))"

text \<open>
  A constant with rules (\<open>s_rule\<close>) at levels \<open>us\<close>, applied to \<open>as\<close>. The argument that is looked
  at is normalised; for the theorem of its head, the leading other arguments and its own (past
  the parameters) are checked against the binders of the statement; the instance of the left
  side has to be the term, and the result is the instance of the right side. The binders are
  the arguments up to the indices of an inductive family, which the statement has as terms in
  the fields, and the fields: as many of the other arguments as the statement has binders that
  are not fields.
\<close>
definition s_rule_red :: "senv \<Rightarrow> chk \<Rightarrow> tctx \<Rightarrow> name \<Rightarrow> level list \<Rightarrow> tm list \<Rightarrow> resp option" where
  "s_rule_red C k \<Gamma> c us as = (case s_rule C c of
      Some (n, rls) \<Rightarrow>
        if length as = Suc n \<and> rls \<noteq> [] then
          bindT (k (RWhnf True \<Gamma> (as ! n))) (\<lambda>mj. (case tspine mj of (h, cargs) \<Rightarrow> (case tview h of
              VConst cn vs \<Rightarrow> (case map_of rls cn of
                  Some (np, E) \<Rightarrow> (case s_const C E of
                      Some (psE, tyE) \<Rightarrow>
                        if length us = length psE \<and> np \<le> length cargs then
                          Option.bind (s_spine k \<Gamma> (tInstL psE us tyE)
                              (take (tpis tyE - (length cargs - np)) as @ drop np cargs)) (\<lambda>r.
                            if r = PBool True then
                              (case tforalls (take (tpis tyE - (length cargs - np)) as @ drop np cargs)
                                  (tInstL psE us tyE) of
                                Some body \<Rightarrow> (case eq_sides body of
                                    Some (l, rr) \<Rightarrow>
                                      Option.bind (s_rule_lhs k \<Gamma> c us (take n as) mj l) (\<lambda>d.
                                        if d = PBool True then Some (PTm rr) else failed)
                                  | None \<Rightarrow> failed)
                              | None \<Rightarrow> failed)
                            else failed)
                        else failed
                    | None \<Rightarrow> failed)
                | None \<Rightarrow> failed)
            | _ \<Rightarrow> failed)))
        else failed
    | None \<Rightarrow> failed)"

text \<open>The same for a term, if it is such an application.\<close>
definition s_rule_app :: "senv \<Rightarrow> chk \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> resp option" where
  "s_rule_app C k \<Gamma> e = (case tspine e of (h, as) \<Rightarrow> (case tview h of
      VConst c us \<Rightarrow> s_rule_red C k \<Gamma> c us as
    | _ \<Rightarrow> failed))"

text \<open>
  A recursor applied to all its arguments. For \<open>Nat.rec\<close> the major premise is normalised first.
  A well-typed application of \<open>Eq.rec\<close> is its minor premise, whatever the proof of the
  equation is, if the two sides of the equation are definitionally equal, as in the kernel (its
  K-like reduction). Without that condition the result has the type of the minor premise at the
  left side, which is the type of the application only semantically: the terms built on it
  would not have types the checker can infer, and structure eta, which needs them, would fail
  where the kernel compares the terms by it. The answer is the result, or something that is not
  a term if nothing applies.
\<close>
definition s_iota :: "senv \<Rightarrow> chk \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> resp option" where
  "s_iota C k \<Gamma> t = (case tspine t of (h, as) \<Rightarrow> (case tview h of
      VConst c us \<Rightarrow> (case s_const C c of
          Some (ps, cty) \<Rightarrow>
            if length us = length ps then
              (if c = (Name STR ''Nat.rec'') \<and> length as = 4 then
                 bindT (k (RWhnf True \<Gamma> (as ! 3))) (\<lambda>mj.
                   s_nat_rec k \<Gamma> (tInstL ps us cty) us (as[3 := lit_ctor mj]))
               else if c = (Name STR ''Eq.rec'') \<and> length as = 6 then
                 Option.bind (s_spine k \<Gamma> (tInstL ps us cty) as) (\<lambda>r.
                   if r = PBool True then
                     andB (k (RDefeq \<Gamma> (as ! 1) (as ! 4))) (\<lambda>_. Some (PTm (as ! 3)))
                   else failed)
               else failed)
            else failed
        | None \<Rightarrow> failed)
    | _ \<Rightarrow> failed))"

text \<open>All of them are "yes".\<close>
fun all_yes :: "resp option list \<Rightarrow> resp option" where
  "all_yes [] = yes"
| "all_yes (r # rs) = andB r (\<lambda>_. all_yes rs)"

text \<open>
  The structures in a body, as far as \<open>s_res\<close> looks into it: through projections, and through
  the arguments of constructors of structures, at most \<open>f\<close> deep. Each one has a well-typed
  spine.
\<close>
primrec s_lit_nodes :: "senv \<Rightarrow> chk \<Rightarrow> tctx \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> resp option" where
  "s_lit_nodes C k \<Gamma> 0 t = no"
| "s_lit_nodes C k \<Gamma> (Suc f) t = (case tview t of
      VProj S i u \<Rightarrow> s_lit_nodes C k \<Gamma> f u
    | _ \<Rightarrow> (case tspine t of (h, bs) \<Rightarrow> (case tview h of
        VConst c vs \<Rightarrow>
          if is_ctor C c then
            (case s_const C c of
              Some (ps, cty) \<Rightarrow>
                if length vs = length ps then
                  andB (s_spine k \<Gamma> (tInstL ps vs cty) bs) (\<lambda>_. all_yes (map (s_lit_nodes C k \<Gamma> f) bs))
                else no
            | None \<Rightarrow> no)
          else yes
      | _ \<Rightarrow> yes)))"

definition lit_fuel :: nat where "lit_fuel = 256"

text \<open>A projection out of a constructor application \<open>s\<close>, if its arguments are well-typed.\<close>
definition s_proj_red :: "senv \<Rightarrow> chk \<Rightarrow> tctx \<Rightarrow> name \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> resp option" where
  "s_proj_red C k \<Gamma> S i s = (case tspine s of (h, as) \<Rightarrow> (case tview h of
      VConst c us \<Rightarrow> (case s_struct C S of
          Some (ctor, np, nf) \<Rightarrow> (case s_const C ctor of
              Some (ps, cty) \<Rightarrow>
                if c = ctor \<and> length us = length ps \<and> length as = np + nf \<and> i < nf then
                  Option.bind (s_spine k \<Gamma> (tInstL ps us cty) as) (\<lambda>r.
                    if r = PBool True then Some (PTm (as ! (np + i))) else failed)
                else failed
            | None \<Rightarrow> failed)
        | None \<Rightarrow> failed)
    | _ \<Rightarrow> failed))"

text \<open>
  Following a chain of projections \<open>p\<close> (innermost first): in a term (\<open>ROut\<close>), or in the recorded
  body \<open>u\<close> of a definition applied to arguments (\<open>RIn sb ps us u\<close>: the arguments for the
  variables \<open>sb\<close>, the levels \<open>us\<close> for its parameters \<open>ps\<close>). A projection is pushed on the chain;
  a definition applied to arguments that are checked against its parameters' types is entered;
  in a body, a structure gives the field, and a variable continues with its argument outside. The
  result is what the chain gives, once it is used up; otherwise nothing is found.
\<close>
datatype rjob = ROut tm | RIn "fvarId \<Rightarrow> tm option" "name list" "level list" tm

primrec s_res :: "senv \<Rightarrow> chk \<Rightarrow> tctx \<Rightarrow> nat \<Rightarrow> rjob \<Rightarrow> (name \<times> nat) list \<Rightarrow> resp option" where
  "s_res C k \<Gamma> 0 j p = failed"
| "s_res C k \<Gamma> (Suc f) j p = (case j of
      ROut s \<Rightarrow>
        if p = [] then Some (PTm s) else
        (case tview s of
          VProj S i s1 \<Rightarrow> s_res C k \<Gamma> f (ROut s1) ((S, i) # p)
        | _ \<Rightarrow> (case tspine s of (h, args) \<Rightarrow> (case tview h of
            VConst D us \<Rightarrow> (case s_litdef C D of
                Some (xs, As, t) \<Rightarrow> (case s_defn C D of
                    Some (ps, v, hh) \<Rightarrow>
                      if length us = length ps \<and> length xs \<le> length args then
                        (let n = length xs; sb = map_of (zip xs (take n args)) in
                         andB (s_args k \<Gamma> (take n args) (map (\<lambda>A. tsubst sb (tInstL ps us A)) As))
                           (\<lambda>_. if length args = n then s_res C k \<Gamma> f (RIn sb ps us t) p
                             else bindT (k (RWhnf False \<Gamma> (tApps (tsubst sb (tInstL ps us t)) (drop n args))))
                               (\<lambda>s'. s_res C k \<Gamma> f (ROut s') p)))
                      else failed
                  | None \<Rightarrow> failed)
              | None \<Rightarrow> failed)
          | _ \<Rightarrow> failed)))
    | RIn sb ps us u \<Rightarrow>
        if p = [] then Some (PTm (tsubst sb (tInstL ps us u))) else
        (case tview u of
          VProj S i u1 \<Rightarrow> s_res C k \<Gamma> f (RIn sb ps us u1) ((S, i) # p)
        | VFVar x \<Rightarrow> (case sb x of Some a \<Rightarrow> s_res C k \<Gamma> f (ROut a) p | None \<Rightarrow> failed)
        | _ \<Rightarrow> (case p of
            (S, i) # p' \<Rightarrow> (case tspine u of (h, bs) \<Rightarrow> (case tview h of
                VConst c vs \<Rightarrow> (case s_struct C S of
                    Some (c', np, nf) \<Rightarrow>
                      if c = c' \<and> is_ctor C c \<and> length bs = np + nf \<and> i < nf then
                        s_res C k \<Gamma> f (RIn sb ps us (bs ! (np + i))) p'
                      else s_res C k \<Gamma> f (ROut (tsubst sb (tInstL ps us u))) p
                  | None \<Rightarrow> s_res C k \<Gamma> f (ROut (tsubst sb (tInstL ps us u))) p)
              | _ \<Rightarrow> s_res C k \<Gamma> f (ROut (tsubst sb (tInstL ps us u))) p))
          | [] \<Rightarrow> failed)))"

text \<open>
  Weak head normal form. If \<open>delta\<close>, definitions are unfolded. A step that cannot be justified
  (an argument that does not check) leaves the term as it is. An operation on literals is
  computed first, and then a rule of the head is tried (\<open>s_rule\<close>), also without \<open>delta\<close>: the
  definition of the head is not unfolded.

  For an application, the function is normalised without unfolding definitions, as in Lean's
  kernel; if that changes it, the application is normalised again, so that an operation on
  literals or a rule is tried on what the head has become (an instance projection that turns
  into \<open>Nat.mod\<close>, say) before that constant is unfolded. Only when nothing else applies is the
  definition at the head of the application unfolded, one step.

  An application whose head is a variable, a sort, or a constant with no operation on literals, no
  rule and no reduction as a recursor is normal without unfolding definitions, and so are all its
  partial applications: it is taken as it is (or its head unfolded), without normalising each of
  its partial applications in turn.
\<close>
definition stuck_app :: "senv \<Rightarrow> tm \<Rightarrow> bool" where
  "stuck_app C e = (case tview (fst (tspine e)) of
      VConst c us \<Rightarrow> s_natop C c = None \<and> s_rule C c = None \<and>
        c \<noteq> Name STR ''Nat.rec'' \<and> c \<noteq> Name STR ''Eq.rec''
    | VFVar x \<Rightarrow> True
    | VSort u \<Rightarrow> True
    | _ \<Rightarrow> False)"

definition s_whnf :: "senv \<Rightarrow> chk \<Rightarrow> bool \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> resp option" where
  "s_whnf C k delta \<Gamma> e = (case tview e of
      VApp f a \<Rightarrow> if stuck_app C e then
          (if delta then (case tunfold C e of Some t \<Rightarrow> k (RWhnf delta \<Gamma> t) | None \<Rightarrow> Some (PTm e))
           else Some (PTm e))
        else Option.bind (s_natop_red C k \<Gamma> f a) (\<lambda>r0.
        (case r0 of
          PTm t \<Rightarrow> k (RWhnf delta \<Gamma> t)
        | _ \<Rightarrow> Option.bind (s_rule_app C k \<Gamma> e) (\<lambda>r1.
        (case r1 of
          PTm t \<Rightarrow> k (RWhnf delta \<Gamma> t)
        | _ \<Rightarrow> bindT (k (RWhnf False \<Gamma> f)) (\<lambda>f'.
        (case tview f' of
          VLam A b \<Rightarrow> Option.bind (s_check k \<Gamma> a A) (\<lambda>r.
            if r = PBool True then k (RWhnf delta \<Gamma> (bopen b a)) else Some (PTm (tApp f' a)))
        | _ \<Rightarrow>
            if f' \<noteq> f then k (RWhnf delta \<Gamma> (tApp f' a)) else
            Option.bind (s_iota C k \<Gamma> (tApp f' a)) (\<lambda>r.
            (case r of
              PTm t \<Rightarrow> k (RWhnf delta \<Gamma> t)
            | _ \<Rightarrow>
                if delta then
                  (case tunfold C e of Some t \<Rightarrow> k (RWhnf delta \<Gamma> t) | None \<Rightarrow> Some (PTm e))
                else Some (PTm e)))))))))
    | VLet A v b nd \<Rightarrow> k (RWhnf delta \<Gamma> (bopen b v))
    | VProj S i s \<Rightarrow> Option.bind (s_res C k \<Gamma> lit_fuel (ROut s) [(S, i)]) (\<lambda>r0.
        (case r0 of
          PTm t \<Rightarrow> k (RWhnf delta \<Gamma> t)
        | _ \<Rightarrow> bindT (k (RWhnf True \<Gamma> s)) (\<lambda>s'.
            Option.bind (s_proj_red C k \<Gamma> S i s') (\<lambda>r.
              (case r of PTm t \<Rightarrow> k (RWhnf delta \<Gamma> t) | _ \<Rightarrow> Some (PTm (tProj S i s')))))))
    | VConst c us \<Rightarrow>
        (if delta then
           (case s_unf C c of
             Some (ps, v, h) \<Rightarrow>
               if length us = length ps then k (RWhnf delta \<Gamma> (tInstL ps us v)) else Some (PTm e)
           | None \<Rightarrow> Some (PTm e))
         else Some (PTm e))
    | _ \<Rightarrow> Some (PTm e))"

subsection \<open>Definitional equality\<close>

text \<open>Two proofs of the same proposition.\<close>
definition s_irrel :: "chk \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> resp option" where
  "s_irrel k \<Gamma> a b =
     bindT (k (RInfer \<Gamma> a)) (\<lambda>P. bindL (k (RSort \<Gamma> P)) (\<lambda>l.
       if equivL_dec l level.Zero then
         bindT (k (RInfer \<Gamma> b)) (\<lambda>P'. if P' = P then yes else k (RDefeq \<Gamma> P' P))
       else no))"

text \<open>Two binders: equal domains, and equal bodies under a fresh variable.\<close>
definition s_binder :: "chk \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> body \<Rightarrow> tm \<Rightarrow> body \<Rightarrow> resp option" where
  "s_binder k \<Gamma> A t A' t' = andB (k (RDefeq \<Gamma> A A')) (\<lambda>_.
     (let x = tfresh \<Gamma> (max (tMaxFV A) (max (bMaxFV t) (bMaxFV t'))) in
      k (RDefeq (cext x A \<Gamma>) (bopen t (tFVar x)) (bopen t' (tFVar x)))))"

text \<open>\<open>e\<close> against a lambda, by eta-expanding \<open>e\<close>.\<close>
definition s_eta :: "chk \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> resp option" where
  "s_eta k \<Gamma> e lam = bindT (k (RInfer \<Gamma> e)) (\<lambda>F. bindT (s_as_pi k \<Gamma> F) (\<lambda>P.
     (case tview P of
       VPi A B \<Rightarrow>
         (let x = tfresh \<Gamma> (max (tMaxFV A) (tMaxFV e)) in
          k (RDefeq \<Gamma> (tLam A (bclose x (tApp e (tFVar x)))) lam))
     | _ \<Rightarrow> no)))"

text \<open>A literal against a constructor application.\<close>
definition s_lit :: "chk \<Rightarrow> tctx \<Rightarrow> literal \<Rightarrow> tm \<Rightarrow> resp option" where
  "s_lit k \<Gamma> l other = (case l of
      literal.Nat n \<Rightarrow> (case tview (fst (tspine other)) of
          VConst c us \<Rightarrow> k (RDefeq \<Gamma> (tLitUnfold l) other)
        | _ \<Rightarrow> no)
    | _ \<Rightarrow> no)"

text \<open>
  Terms of the same shape, neither a lambda nor a literal. Applications are compared by their
  spines, as in Lean's kernel: the heads and then the arguments, as many on each side. Comparing
  the function parts as terms would compare partial applications as functions, at a new
  variable, under which nothing computes: \<open>Int.add (-2^31)\<close> against \<open>Int.add (-2^31+1)\<close> came
  down to \<open>x - 2^31\<close> against \<open>x - (2^31-1)\<close>, unfolded through every \<open>Nat.succ\<close>. If the
  spines do not match, the caller unfolds the whole applications.
\<close>
definition s_shape :: "chk \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> resp option" where
  "s_shape k \<Gamma> a b = (case tview a of
      VSort u \<Rightarrow> (case tview b of VSort v \<Rightarrow> Some (PBool (equivL_dec u v)) | _ \<Rightarrow> no)
    | VConst c us \<Rightarrow> (case tview b of
          VConst c' vs \<Rightarrow> Some (PBool (c = c' \<and> list_all2 equivL_dec us vs))
        | _ \<Rightarrow> no)
    | VPi A t \<Rightarrow> (case tview b of VPi A' t' \<Rightarrow> s_binder k \<Gamma> A t A' t' | _ \<Rightarrow> no)
    | VProj S i s \<Rightarrow> (case tview b of
          VProj S' i' s' \<Rightarrow> if S = S' \<and> i = i' then k (RDefeq \<Gamma> s s') else no
        | _ \<Rightarrow> no)
    | VApp f x \<Rightarrow> (case tspine a of (h, as) \<Rightarrow> (case tspine b of (h', bs) \<Rightarrow>
          if length as = length bs then andB (k (RDefeq \<Gamma> h h')) (\<lambda>_. s_eqs k \<Gamma> (zip as bs))
          else no))
    | _ \<Rightarrow> no)"

definition s_structural :: "chk \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> resp option" where
  "s_structural k \<Gamma> a b = (case tview a of
      VLam A t \<Rightarrow> (case tview b of
          VLam A' t' \<Rightarrow> s_binder k \<Gamma> A t A' t'
        | _ \<Rightarrow> s_eta k \<Gamma> b a)
    | VLit l \<Rightarrow> (case tview b of
          VLam A' t' \<Rightarrow> s_eta k \<Gamma> a b
        | VLit l' \<Rightarrow> no
        | _ \<Rightarrow> s_lit k \<Gamma> l b)
    | _ \<Rightarrow> (case tview b of
          VLam A' t' \<Rightarrow> s_eta k \<Gamma> a b
        | VLit l \<Rightarrow> s_lit k \<Gamma> l a
        | _ \<Rightarrow> s_shape k \<Gamma> a b))"

text \<open>
  Structure eta. If the type of \<open>e\<close> is a structure applied to its parameters, the head of that
  type.
\<close>
definition s_struct_head :: "senv \<Rightarrow> chk \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> resp option" where
  "s_struct_head C k \<Gamma> e =
     bindT (k (RInfer \<Gamma> e)) (\<lambda>T0. bindT (k (RWhnf True \<Gamma> T0)) (\<lambda>T.
       (case tspine T of (h, as) \<Rightarrow> (case tview h of
          VConst S us \<Rightarrow> (case s_struct C S of
              Some (ctor, np, nf) \<Rightarrow> (case s_const C ctor of
                  Some (ps, cty) \<Rightarrow>
                    if length us = length ps \<and> length as = np then Some (PTm h) else failed
                | None \<Rightarrow> failed)
            | None \<Rightarrow> failed)
        | _ \<Rightarrow> failed))))"

text \<open>The first \<open>n\<close> projections of \<open>a\<close> and \<open>b\<close> agree.\<close>
primrec s_projs :: "chk \<Rightarrow> tctx \<Rightarrow> name \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> nat \<Rightarrow> resp option" where
  "s_projs k \<Gamma> S a b 0 = yes"
| "s_projs k \<Gamma> S a b (Suc n) =
     andB (k (RDefeq \<Gamma> (tProj S n a) (tProj S n b))) (\<lambda>_. s_projs k \<Gamma> S a b n)"

definition is_app_of :: "name \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> bool" where
  "is_app_of c n t = (case tspine t of (h, as) \<Rightarrow>
     length as = n \<and> (case tview h of VConst c' us \<Rightarrow> c' = c | _ \<Rightarrow> False))"

text \<open>
  Two terms of the same structure type are equal if their projections are. As in the kernel,
  this is tried only if one of them is a constructor application, or the structure has no
  fields.
\<close>
definition s_struct_eta :: "senv \<Rightarrow> chk \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> resp option" where
  "s_struct_eta C k \<Gamma> a b =
     bindT (s_struct_head C k \<Gamma> a) (\<lambda>h. case tview h of
        VConst S us \<Rightarrow> (case s_struct C S of
            Some (ctor, np, nf) \<Rightarrow>
              if nf = 0 \<or> is_app_of ctor (np + nf) a \<or> is_app_of ctor (np + nf) b then
                bindT (s_struct_head C k \<Gamma> b) (\<lambda>h'. case tview h' of
                   VConst S' us' \<Rightarrow> if S' = S then s_projs k \<Gamma> S a b nf else no
                 | _ \<Rightarrow> no)
              else no
          | None \<Rightarrow> no)
      | _ \<Rightarrow> no)"

text \<open>
  Both sides are in weak head normal form except for unfolding definitions. The definition of
  greater height is unfolded first; for the same definition on both sides the arguments are
  compared before unfolding. The same definition is the same constant, as in Lean's kernel:
  its levels may be written differently on the two sides (\<open>max u v\<close> and \<open>max v u\<close>), and
  \<open>s_shape\<close> compares them up to equivalence. With the heads compared as terms such a pair was
  unfolded on both sides at once, and so was every pair under it.
\<close>
definition same_head :: "tm \<Rightarrow> tm \<Rightarrow> bool" where
  "same_head a b = (case tview (fst (tspine a)) of
      VConst c us \<Rightarrow> (case tview (fst (tspine b)) of VConst c' vs \<Rightarrow> c = c' | _ \<Rightarrow> False)
    | _ \<Rightarrow> False)"

definition s_lazy :: "senv \<Rightarrow> chk \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> resp option" where
  "s_lazy C k \<Gamma> a b =
     (if a = b then yes else
      (case theight C a of
        None \<Rightarrow> (case theight C b of
            None \<Rightarrow> orB (s_structural k \<Gamma> a b) (\<lambda>_. s_struct_eta C k \<Gamma> a b)
          | Some j \<Rightarrow> (case tunfold C b of Some b' \<Rightarrow> k (RDefeq \<Gamma> a b') | None \<Rightarrow> no))
      | Some i \<Rightarrow> (case theight C b of
            None \<Rightarrow> (case tunfold C a of Some a' \<Rightarrow> k (RDefeq \<Gamma> a' b) | None \<Rightarrow> no)
          | Some j \<Rightarrow>
              orB (if same_head a b then s_shape k \<Gamma> a b else no) (\<lambda>_.
                (case tunfold C a of
                  None \<Rightarrow> no
                | Some a' \<Rightarrow> (case tunfold C b of
                    None \<Rightarrow> no
                  | Some b' \<Rightarrow>
                      if j < i then k (RDefeq \<Gamma> a' b)
                      else if i < j then k (RDefeq \<Gamma> a b')
                      else k (RDefeq \<Gamma> a' b')))))))"

text \<open>
  Proof irrelevance comes first: once two terms are known to be proofs of the same proposition,
  the terms themselves are not looked at.
\<close>
definition s_defeq :: "senv \<Rightarrow> chk \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> resp option" where
  "s_defeq C k \<Gamma> a b =
     (if a = b then yes else
      orB (s_irrel k \<Gamma> a b) (\<lambda>_.
        bindT (k (RWhnf False \<Gamma> a)) (\<lambda>a1. bindT (k (RWhnf False \<Gamma> b)) (\<lambda>b1.
          s_lazy C k \<Gamma> a1 b1))))"

section \<open>The checker\<close>

definition s_dispatch :: "senv \<Rightarrow> chk \<Rightarrow> req \<Rightarrow> resp option" where
  "s_dispatch C k r = (case r of
      RInfer \<Gamma> e \<Rightarrow> s_infer C k \<Gamma> e
    | RSort \<Gamma> T \<Rightarrow> s_sort k \<Gamma> T
    | RDefeq \<Gamma> a b \<Rightarrow> s_defeq C k \<Gamma> a b
    | RWhnf delta \<Gamma> e \<Rightarrow> s_whnf C k delta \<Gamma> e
    | RNat \<Gamma> e \<Rightarrow> s_nat k \<Gamma> e)"

text \<open>
  The variables that the variables \<open>S\<close> need: those that have a type, and the variables of
  their types (\<open>nb\<close>), and so on, at most \<open>f\<close> of them. Whatever it finds, what is kept below is
  part of the context, with a bound computed from it.
\<close>
function closeL :: "nat \<Rightarrow> (fvarId \<Rightarrow> fvarId list option) \<Rightarrow> fvarId list \<Rightarrow> fvarId list \<Rightarrow> fvarId list" where
  "closeL 0 nb todo acc = acc"
| "closeL (Suc f) nb [] acc = acc"
| "closeL (Suc f) nb (x # todo) acc =
     (if x \<in> list.set acc then closeL (Suc f) nb todo acc
      else (case nb x of None \<Rightarrow> closeL (Suc f) nb todo acc | Some V \<Rightarrow> closeL f nb (V @ todo) (x # acc)))"
  by pat_completeness auto
termination by (relation "measures [\<lambda>(f, _, _, _). f, \<lambda>(_, _, todo, _). length todo]") auto

text \<open>A bound above the variables \<open>K\<close> that have a type, and above the variables of their types.\<close>
definition rbound :: "(fvarId, tm) mapping \<Rightarrow> fvarId list \<Rightarrow> nat" where
  "rbound m K = fold (\<lambda>x b. case Mapping.lookup m x of Some A \<Rightarrow> max b (Suc (max x (tMaxFV A))) | None \<Rightarrow> b) K 0"

definition restrict :: "tctx \<Rightarrow> fvarId set \<Rightarrow> tctx" where
  "restrict \<Gamma> S = (let K = closeL (cbound \<Gamma>) (\<lambda>x. map_option tfvl (Mapping.lookup (cmap \<Gamma>) x))
       (sorted_list_of_set S) [] in
     Ctx (Mapping.filter (\<lambda>x _. x \<in> list.set K) (cmap \<Gamma>)) (rbound (cmap \<Gamma>) K))"

text \<open>
  Whether a restriction left something out: a variable that was not kept, or a different bound.
  Either answer is sound; this only decides whether the request is passed on in the smaller
  context.
\<close>
definition shrinks :: "tctx \<Rightarrow> tctx \<Rightarrow> bool" where
  "shrinks \<Gamma>' \<Gamma> = (\<not> Mapping.keys (cmap \<Gamma>) \<subseteq> Mapping.keys (cmap \<Gamma>') \<or> cbound \<Gamma>' \<noteq> cbound \<Gamma>)"

fun req_ctx :: "req \<Rightarrow> tctx" where
  "req_ctx (RInfer \<Gamma> _) = \<Gamma>"
| "req_ctx (RSort \<Gamma> _) = \<Gamma>"
| "req_ctx (RDefeq \<Gamma> _ _) = \<Gamma>"
| "req_ctx (RWhnf _ \<Gamma> _) = \<Gamma>"
| "req_ctx (RNat \<Gamma> _) = \<Gamma>"

text \<open>The free variables of the terms of a request.\<close>
fun req_fvs :: "req \<Rightarrow> fvarId set" where
  "req_fvs (RInfer _ e) = tfvs e"
| "req_fvs (RSort _ T) = tfvs T"
| "req_fvs (RDefeq _ a b) = tfvs a \<union> tfvs b"
| "req_fvs (RWhnf _ _ e) = tfvs e"
| "req_fvs (RNat _ e) = tfvs e"

fun req_with :: "tctx \<Rightarrow> req \<Rightarrow> req" where
  "req_with \<Gamma> (RInfer _ e) = RInfer \<Gamma> e"
| "req_with \<Gamma> (RSort _ T) = RSort \<Gamma> T"
| "req_with \<Gamma> (RDefeq _ a b) = RDefeq \<Gamma> a b"
| "req_with \<Gamma> (RWhnf d _ e) = RWhnf d \<Gamma> e"
| "req_with \<Gamma> (RNat _ e) = RNat \<Gamma> e"

text \<open>
  A request is answered in the part of its context that its terms need (\<open>restrict\<close>): the
  answer holds in the whole context, and the request, with those it makes, is then the same
  whatever else the context holds, so that it is answered once (in the generated code, where
  answers are cached). Fresh variables are chosen against that part too.
\<close>
definition s_step :: "senv \<Rightarrow> chk \<Rightarrow> req \<Rightarrow> resp option" where
  "s_step C k r = (let \<Gamma>' = restrict (req_ctx r) (req_fvs r) in
     if shrinks \<Gamma>' (req_ctx r) then k (req_with \<Gamma>' r) else s_dispatch C k r)"

subsection \<open>Every part is monotone in the recursive calls\<close>

lemma s_check_mono [partial_function_mono]: "mono_option (\<lambda>k. s_check k \<Gamma> e A)"
  unfolding s_check_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_as_pi_mono [partial_function_mono]: "mono_option (\<lambda>k. s_as_pi k \<Gamma> F)"
  unfolding s_as_pi_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_spine_mono [partial_function_mono]: "mono_option (\<lambda>k. s_spine k \<Gamma> T as)"
proof (induction as arbitrary: T)
  case Nil
  show ?case by (simp add: partial_function_mono)
next
  case (Cons a as)
  show ?case
    unfolding s_spine.simps
    by (cases "tview T") (auto intro!: partial_function_mono Cons)
qed

lemma s_args_mono [partial_function_mono]: "mono_option (\<lambda>k. s_args k \<Gamma> as Ts)"
proof (induction as arbitrary: Ts)
  case Nil
  show ?case by (cases Ts) (simp_all add: partial_function_mono)
next
  case (Cons a as)
  show ?case by (cases Ts) (auto intro!: partial_function_mono Cons)
qed

lemma s_res_mono [partial_function_mono]: "mono_option (\<lambda>k. s_res C k \<Gamma> f j p)"
proof (induction f arbitrary: j p)
  case 0
  show ?case unfolding s_res.simps by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)
next
  case (Suc f)
  note Suc.IH[partial_function_mono]
  show ?case unfolding s_res.simps by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)
qed

lemma s_infer_proj_mono [partial_function_mono]: "mono_option (\<lambda>k. s_infer_proj C k \<Gamma> S i s)"
  unfolding s_infer_proj_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_infer_mono [partial_function_mono]: "mono_option (\<lambda>k. s_infer C k \<Gamma> e)"
  unfolding s_infer_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_sort_mono [partial_function_mono]: "mono_option (\<lambda>k. s_sort k \<Gamma> T)"
  unfolding s_sort_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_nat_mono [partial_function_mono]: "mono_option (\<lambda>k. s_nat k \<Gamma> e)"
  unfolding s_nat_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_nat_rec_mono [partial_function_mono]: "mono_option (\<lambda>k. s_nat_rec k \<Gamma> T us as)"
  unfolding s_nat_rec_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_eqs_mono [partial_function_mono]: "mono_option (\<lambda>k. s_eqs k \<Gamma> ps)"
proof (induction ps)
  case Nil
  show ?case by (simp, tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)
next
  case (Cons p ps)
  note Cons.IH[partial_function_mono]
  show ?case by (cases p, simp, tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)
qed

lemma s_rule_lhs_mono [partial_function_mono]: "mono_option (\<lambda>k. s_rule_lhs k \<Gamma> c us ps mj l)"
  unfolding s_rule_lhs_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_rule_red_mono [partial_function_mono]: "mono_option (\<lambda>k. s_rule_red C k \<Gamma> c us as)"
  unfolding s_rule_red_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_rule_app_mono [partial_function_mono]: "mono_option (\<lambda>k. s_rule_app C k \<Gamma> e)"
  unfolding s_rule_app_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_iota_mono [partial_function_mono]: "mono_option (\<lambda>k. s_iota C k \<Gamma> t)"
  unfolding s_iota_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_proj_red_mono [partial_function_mono]: "mono_option (\<lambda>k. s_proj_red C k \<Gamma> S i s)"
  unfolding s_proj_red_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_natop_red_mono [partial_function_mono]: "mono_option (\<lambda>k. s_natop_red C k \<Gamma> f b)"
  unfolding s_natop_red_def s_nateqn_red_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_whnf_mono [partial_function_mono]: "mono_option (\<lambda>k. s_whnf C k delta \<Gamma> e)"
  unfolding s_whnf_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_irrel_mono [partial_function_mono]: "mono_option (\<lambda>k. s_irrel k \<Gamma> a b)"
  unfolding s_irrel_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_binder_mono [partial_function_mono]: "mono_option (\<lambda>k. s_binder k \<Gamma> A t A' t')"
  unfolding s_binder_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_eta_mono [partial_function_mono]: "mono_option (\<lambda>k. s_eta k \<Gamma> e lam)"
  unfolding s_eta_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_lit_mono [partial_function_mono]: "mono_option (\<lambda>k. s_lit k \<Gamma> l other)"
  unfolding s_lit_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_shape_mono [partial_function_mono]: "mono_option (\<lambda>k. s_shape k \<Gamma> a b)"
  unfolding s_shape_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_structural_mono [partial_function_mono]: "mono_option (\<lambda>k. s_structural k \<Gamma> a b)"
  unfolding s_structural_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_struct_head_mono [partial_function_mono]: "mono_option (\<lambda>k. s_struct_head C k \<Gamma> e)"
  unfolding s_struct_head_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_projs_mono [partial_function_mono]: "mono_option (\<lambda>k. s_projs k \<Gamma> S a b n)"
proof (induction n)
  case 0
  show ?case by (simp add: partial_function_mono)
next
  case (Suc n)
  show ?case unfolding s_projs.simps by (intro partial_function_mono Suc)
qed

lemma s_struct_eta_mono [partial_function_mono]: "mono_option (\<lambda>k. s_struct_eta C k \<Gamma> a b)"
  unfolding s_struct_eta_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_lazy_mono [partial_function_mono]: "mono_option (\<lambda>k. s_lazy C k \<Gamma> a b)"
  unfolding s_lazy_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_defeq_mono [partial_function_mono]: "mono_option (\<lambda>k. s_defeq C k \<Gamma> a b)"
  unfolding s_defeq_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_dispatch_mono [partial_function_mono]: "mono_option (\<lambda>k. s_dispatch C k r)"
  unfolding s_dispatch_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

lemma s_step_mono [partial_function_mono]: "mono_option (\<lambda>k. s_step C k r)"
  unfolding s_step_def by (tactic \<open>Partial_Function.mono_tac \<^context> 1\<close>)

subsection \<open>Tying the knot\<close>

context
  fixes C :: senv
begin

partial_function (option) schk :: "req \<Rightarrow> resp option" where
  "schk r = s_step C schk r"

end

text \<open>Checking a declaration: the type is a type, and the value (if any) has that type.\<close>

definition s_type_ok :: "senv \<Rightarrow> tm \<Rightarrow> bool" where
  "s_type_ok C ty \<equiv> (case schk C (RSort cnil ty) of Some (PLvl u) \<Rightarrow> True | _ \<Rightarrow> False)"

definition s_value_ok :: "senv \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" where
  "s_value_ok C v ty \<equiv> (case schk C (RInfer cnil v) of
      Some (PTm T) \<Rightarrow> T = ty \<or> schk C (RDefeq cnil T ty) = yes
    | _ \<Rightarrow> False)"

text \<open>
  A value, for recording it with its body (\<open>s_litdef\<close>): the structures nested in the body under
  its \<open>\<lambda>\<close>-binders have well-typed spines, in the context of the variables for the binders.
\<close>
definition s_lit_ok :: "senv \<Rightarrow> tm \<Rightarrow> bool" where
  "s_lit_ok C v \<equiv> (case tele cnil (tlams v) v of (\<Gamma>', xs) \<Rightarrow>
     s_lit_nodes C (schk C) \<Gamma>' lit_fuel (zeta 64 (open_lams v (map tFVar xs))) = yes)"

end
