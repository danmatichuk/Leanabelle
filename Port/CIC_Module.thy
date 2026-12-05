theory CIC_Module
  imports CIC_Axioms CIC_Wire CIC_Acc_Port CIC_Quot_Port CIC_PEmpty_Port CIC_W_Port Code_Senv_Wire Code_Venv CIC_Ctx_Code
  keywords "lean_plan" "lean_module" :: thy_load
begin

text \<open>Lean modules as a chain of environments, each compiled once (\<open>lean_module.ML\<close>).\<close>

text \<open>
  The checks of a batch on the compiled form of the environment and the entries: compiled once,
  here (\<open>Lean_Checker\<close>), so that an evaluation translates only its own arguments, not the checker
  again.
\<close>
definition ok_entries_w :: "wenv \<Rightarrow> wentry list \<Rightarrow> wexpr list \<Rightarrow> bool" where
  "ok_entries_w W ws ps = ok_entries (senv_of_wenv W) (map entry_of_w ws) (map tm_of_w ps)"

definition ok_stmts_w :: "wenv \<Rightarrow> wentry list \<Rightarrow> bool" where
  "ok_stmts_w W ws = ok_stmts (senv_of_wenv W) (map entry_of_w ws)"

lemma ok_entries_by_w:
  "wenv_ok W \<and> E = senv_of_wenv W \<Longrightarrow> es = map entry_of_w ws \<Longrightarrow> ok_entries_w W ws ps \<Longrightarrow>
   ok_entries E es (map tm_of_w ps)"
  by (simp add: ok_entries_w_def)

lemma ok_stmts_by_w:
  "wenv_ok W \<and> E = senv_of_wenv W \<Longrightarrow> es = map entry_of_w ws \<Longrightarrow> ok_stmts_w W ws \<Longrightarrow>
   ok_stmts E es"
  by (simp add: ok_stmts_w_def)

text \<open>
  For the search (a hint only: what is kept is certified afterwards): which of the entries from
  \<open>a\<close> up to \<open>b\<close> check, after those before \<open>a\<close>. The bounds are integers: only the types of the
  wire terms, lists, booleans and integers are shared with the code of an evaluation.
\<close>
definition accepted_w :: "wenv \<Rightarrow> wentry list \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> wexpr list \<Rightarrow> bool list" where
  "accepted_w W ws a b ps = (let es = map entry_of_w ws; a' = nat_of_integer a; b' = nat_of_integer b in
     accepted (foldl ext_entry (senv_of_wenv W) (take a' es)) (take (b' - a') (drop a' es)) (map tm_of_w ps))"

definition accepted_stmts_w :: "wenv \<Rightarrow> wentry list \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> bool list" where
  "accepted_stmts_w W ws a b = (let es = map entry_of_w ws; a' = nat_of_integer a; b' = nat_of_integer b in
     accepted_stmts (foldl ext_entry (senv_of_wenv W) (take a' es)) (take (b' - a') (drop a' es)))"

lemmas [code] = senv_of_wenv_Senv

text \<open>
  The checks of a run on a compiled environment with versions (\<open>Code_Venv\<close>): every entry in the
  view up to it (\<open>ok_seq\<close>), and for the search, which of the entries from \<open>a\<close> up to \<open>b\<close> check,
  each in the view up to it.
\<close>
definition ok_seq_w :: "venv \<Rightarrow> integer \<Rightarrow> wentry list \<Rightarrow> wexpr list \<Rightarrow> bool" where
  "ok_seq_w V i ws ps = ok_seq V i (map entry_of_w ws) (map tm_of_w ps)"

definition ok_seq_stmts_w :: "venv \<Rightarrow> integer \<Rightarrow> wentry list \<Rightarrow> bool" where
  "ok_seq_stmts_w V i ws = ok_seq_stmts V i (map entry_of_w ws)"

lemma ok_seq_by_w: "ok_seq_w V i ws ps \<Longrightarrow> ok_seq V i (map entry_of_w ws) (map tm_of_w ps)"
  by (simp add: ok_seq_w_def)

lemma ok_seq_stmts_by_w: "ok_seq_stmts_w V i ws \<Longrightarrow> ok_seq_stmts V i (map entry_of_w ws)"
  by (simp add: ok_seq_stmts_w_def)

definition accepted_seq_w :: "venv \<Rightarrow> integer \<Rightarrow> wentry list \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> wexpr list \<Rightarrow> bool list" where
  "accepted_seq_w V i ws a b ps = (let a' = nat_of_integer a; b' = nat_of_integer b in
     accepted_seq V (i + a) (map entry_of_w (take (b' - a') (drop a' ws))) (map tm_of_w ps))"

definition accepted_seq_stmts_w :: "venv \<Rightarrow> integer \<Rightarrow> wentry list \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> bool list" where
  "accepted_seq_stmts_w V i ws a b = (let a' = nat_of_integer a; b' = nat_of_integer b in
     accepted_seq_stmts V (i + a) (map entry_of_w (take (b' - a') (drop a' ws))))"

text \<open>
  Progress of a search. \<open>pmark\<close> is the identity; in code it also records the answer for each
  candidate as it is found, for the thread that runs the evaluation (\<open>Lean_Progress\<close>). If an
  evaluation is stopped (its time is up), the search knows which candidates it has answered
  and which one it was at: the others are not checked again, and that one is tried on its own
  (\<open>lean_module.ML\<close>).
\<close>
ML \<open>
structure Lean_Progress =
struct
  val var : bool list Unsynchronized.ref Thread_Data.var = Thread_Data.var ();
  (*called after each answer: for a time limit per candidate (lean_module.ML, paced)*)
  val hook : (unit -> unit) Thread_Data.var = Thread_Data.var ();
  fun mark b =
    ((case Thread_Data.get var of SOME r => r := b :: ! r | NONE => ());
     Lean_Debug.answered b;
     (case Thread_Data.get hook of SOME f => f () | NONE => ()));
  fun with_hook f g = Thread_Data.setmp hook (SOME f) g ();
  (*the result of f (), and the answers recorded while it ran, in order*)
  fun recording f =
    let val r = Unsynchronized.ref [] in
      (Thread_Data.setmp var (SOME r) (Exn.result f) (), rev (! r))
    end;
end;
\<close>

definition pmark :: "bool \<Rightarrow> bool" where "pmark b = b"

code_printing
  constant pmark \<rightharpoonup> (SML) "(fn b => (Lean'_Progress.mark b; b))"

lemma accepted_mark [code]:
  "accepted C [] ps = []"
  "accepted C (EItem i # es) ps =
     (if pmark (ok_item C i) then True # accepted (ext_item C i) es ps else False # accepted C es ps)"
  "accepted C (EThm d # es) (p # ps) =
     (if pmark (ok_thm C d p) then True # accepted (ext_ax C d) es ps else False # accepted C es ps)"
  "accepted C (EThm d # es) [] = (if pmark False then [] else False # accepted C es [])"
  "accepted C (ERule R n c np E # es) ps =
     (if pmark (s_const C E \<noteq> None) then True # accepted (ext_rule C R n c np E) es ps
      else False # accepted C es ps)"
  by (auto simp: pmark_def split: option.splits)

lemma accepted_stmts_mark [code]:
  "accepted_stmts C [] = []"
  "accepted_stmts C (EItem i # es) =
     (if pmark (ok_item C i) then True # accepted_stmts (ext_item C i) es
      else False # accepted_stmts C es)"
  "accepted_stmts C (EThm d # es) =
     (if pmark (ok_ax C d \<and> s_prop_ok C (snd (snd d))) then True # accepted_stmts (ext_ax C d) es
      else False # accepted_stmts C es)"
  "accepted_stmts C (ERule R n c np E # es) =
     (if pmark (s_const C E \<noteq> None) then True # accepted_stmts (ext_rule C R n c np E) es
      else False # accepted_stmts C es)"
  by (auto simp: pmark_def split: option.splits)

lemma accepted_seq_mark [code]:
  "accepted_seq V i [] ps = []"
  "accepted_seq V i (EItem it # es) ps = pmark (ok_item (senv_upto V i) it) # accepted_seq V (i + 1) es ps"
  "accepted_seq V i (EThm d # es) (p # ps) = pmark (ok_thm (senv_upto V i) d p) # accepted_seq V (i + 1) es ps"
  "accepted_seq V i (EThm d # es) [] = pmark False # accepted_seq V (i + 1) es []"
  "accepted_seq V i (ERule R n c np E # es) ps =
     pmark (s_const (senv_upto V i) E \<noteq> None) # accepted_seq V (i + 1) es ps"
  by (simp_all add: pmark_def)

lemma accepted_seq_stmts_mark [code]:
  "accepted_seq_stmts V i [] = []"
  "accepted_seq_stmts V i (EItem it # es) = pmark (ok_item (senv_upto V i) it) # accepted_seq_stmts V (i + 1) es"
  "accepted_seq_stmts V i (EThm d # es) =
     pmark (ok_ax (senv_upto V i) d \<and> s_prop_ok (senv_upto V i) (snd (snd d))) # accepted_seq_stmts V (i + 1) es"
  "accepted_seq_stmts V i (ERule R n c np E # es) =
     pmark (s_const (senv_upto V i) E \<noteq> None) # accepted_seq_stmts V (i + 1) es"
  by (simp_all add: pmark_def)

text \<open>
  The entries and proofs of \<open>accepted_seq_w\<close> converted one at a time, each when its check comes:
  from its definition the code converts all of them before the first check, so that the first
  check of an evaluation would take the time of all the conversions (the time limits of
  \<open>lean_module.ML\<close> are per entry).
\<close>
fun accepted_seq_ws :: "venv \<Rightarrow> integer \<Rightarrow> wentry list \<Rightarrow> wexpr list \<Rightarrow> bool list" where
  "accepted_seq_ws V i [] ps = []"
| "accepted_seq_ws V i (w # ws) ps =
     (case entry_of_w w of
       EItem it \<Rightarrow> pmark (ok_item (senv_upto V i) it) # accepted_seq_ws V (i + 1) ws ps
     | EThm d \<Rightarrow>
         (case ps of
           p # ps' \<Rightarrow> pmark (ok_thm (senv_upto V i) d (tm_of_w p)) # accepted_seq_ws V (i + 1) ws ps'
         | [] \<Rightarrow> pmark False # accepted_seq_ws V (i + 1) ws [])
     | ERule R n c np E \<Rightarrow> pmark (s_const (senv_upto V i) E \<noteq> None) # accepted_seq_ws V (i + 1) ws ps)"

lemma accepted_seq_ws_eq:
  "accepted_seq_ws V i ws ps = accepted_seq V i (map entry_of_w ws) (map tm_of_w ps)"
  by (induction ws arbitrary: i ps) (auto simp: pmark_def split: entry.splits list.splits)

lemma accepted_seq_w_code [code]:
  "accepted_seq_w V i ws a b ps = (let a' = nat_of_integer a; b' = nat_of_integer b in
     accepted_seq_ws V (i + a) (take (b' - a') (drop a' ws)) ps)"
  by (simp add: accepted_seq_w_def accepted_seq_ws_eq Let_def)

code_reflect Lean_Checker functions ok_entries_w ok_stmts_w accepted_w accepted_stmts_w
  ok_seq_w ok_seq_stmts_w accepted_seq_w accepted_seq_stmts_w

text \<open>
  Evaluations call these through \<open>Lean_Checker\<close>. Without their code equations the code
  generator does not translate the checker again for every evaluation (about 1 s each).
\<close>
setup \<open>fold Code.declare_unimplemented_global
  [\<^const_name>\<open>ok_entries_w\<close>, \<^const_name>\<open>ok_stmts_w\<close>, \<^const_name>\<open>accepted_w\<close>,
   \<^const_name>\<open>accepted_stmts_w\<close>, \<^const_name>\<open>ok_seq_w\<close>, \<^const_name>\<open>ok_seq_stmts_w\<close>,
   \<^const_name>\<open>accepted_seq_w\<close>, \<^const_name>\<open>accepted_seq_stmts_w\<close>]\<close>

text \<open>
  The declarations of a module, and the proofs, as the loader read them: by a key, without a
  definition. In the generated code they are looked up in a table that the loader fills from the
  module file (\<open>Lean_Blob\<close> in \<open>lean_module.ML\<close>), so that they never become HOL terms. What holds of
  the chain does not depend on what they are; that the table holds what the file says is
  trusted, as the code generator is.
\<close>
consts wires_id :: "String.literal \<Rightarrow> wentry list"
consts wexprs_id :: "String.literal \<Rightarrow> wexpr list"

code_printing
  constant wires_id \<rightharpoonup> (SML) "Lean'_Blob.wires"
| constant wexprs_id \<rightharpoonup> (SML) "Lean'_Blob.wexprs"

text \<open>\<open>funext\<close> holds in every model of the base, since functions there are extensional.\<close>
lemma funext_holds_inv:
  assumes "inv M C" "Rep_tm ty = funext_ty"
  shows "0 \<in> elts (sem M \<sigma> \<rho> ty)"
  using funext_holds[OF inv_base_vals[OF assms(1)], of \<sigma> \<rho>] assms(2) by (simp add: sem_rep)

text \<open>
  Operations on natural numbers. A constant of the model that is described by a function of
  HOL, which is one of the operations, is that operation on literals: what \<open>inv_natop\<close> asks
  for. The loader gets the description by porting the constant, and that it is the operation
  from the equations of \<open>lean/Impl.lean\<close> (\<open>ImplAux.NatOp\<close>) with the lemmas of \<open>CIC_Axioms\<close>.
\<close>
lemma some_neq_None: "(case x of None \<Rightarrow> False | Some y \<Rightarrow> True) \<Longrightarrow> x \<noteq> None"
  by (cases x) simp_all

unbundle bit_operations_syntax

lemma nat_op_eqs:
  "(+) = nat_op OAdd" "(-) = nat_op OSub" "(*) = nat_op OMul" "(^) = nat_op OPow"
  "(\<lambda>n m. if n \<le> m then 1 else 0) = nat_op OBle" "(\<lambda>n m. if n = m then 1 else 0) = nat_op OBeq"
  "(div) = nat_op ODiv" "(mod) = nat_op OMod"
  "(\<lambda>n m. n AND m) = nat_op OAnd" "(\<lambda>n m. n OR m) = nat_op OOr" "(\<lambda>n m. n XOR m) = nat_op OXor"
  "(\<lambda>n m. n * 2 ^ m) = nat_op OShl" "(\<lambda>n m. n div 2 ^ m) = nat_op OShr"
  "gcd = nat_op OGcd"
  by (intro HOL.ext; simp)+

lemma natop_emb:
  assumes e: "EMB v (aPi \<omega> (\<lambda>_. aPi \<omega> (\<lambda>_. \<omega>)))
      (efun \<omega> ord_of_nat (efun \<omega> ord_of_nat ord_of_nat)) f"
    and f: "f = g" and g: "g = nat_op opn" and bv: "base_vals M"
  shows "aapp (aapp v (m_lit M (literal.Nat m))) (m_lit M (literal.Nat n)) =
    m_lit M (literal.Nat (nat_op opn m n))"
proof -
  have l: "EMB (m_lit M (literal.Nat k)) \<omega> ord_of_nat k" for k
    using bv by (simp add: EMB_def base_vals_def tyemb_nat)
  from EMB_app[OF EMB_app[OF e l tyemb_fun[OF tyemb_nat tyemb_nat]] l tyemb_nat]
  show ?thesis using bv by (simp add: EMB_def base_vals_def f g)
qed

text \<open>The entries that \<open>ext_acc\<close> adds, for a compiled base (\<open>Code_Senv_Wire\<close>).\<close>
definition acc_wires :: "wexpr \<Rightarrow> wexpr \<Rightarrow> wexpr \<Rightarrow> wexpr \<Rightarrow> wentry list" where
  "acc_wires a b c d =
     [WThm STR ''Acc'' [STR ''u''] a, WThm STR ''Acc.intro'' [STR ''u''] b,
      WThm STR ''Acc.rec'' [STR ''u_1'', STR ''u''] c,
      WThm STR ''ImplAux.Iota.Acc.intro'' [STR ''u_1'', STR ''u''] d]"

lemma wenv_acc:
  "wenv_ok W \<Longrightarrow> E = senv_of_wenv W \<Longrightarrow>
   wenv_ok (foldl wenv_ext W (acc_wires a b c d)) \<and>
   ext_acc E (tm_of_w a) (tm_of_w b) (tm_of_w c) (tm_of_w d) =
     senv_of_wenv (foldl wenv_ext W (acc_wires a b c d))"
  using wenv_exts[of W E "acc_wires a b c d"] by (simp add: acc_wires_def ext_acc_def integer_of_nat_eq_of_nat)

text \<open>The entries that \<open>ext_quot\<close> adds, for a compiled base.\<close>
definition quot_wires :: "wexpr \<Rightarrow> wexpr \<Rightarrow> wexpr \<Rightarrow> wexpr \<Rightarrow> wexpr \<Rightarrow> wexpr \<Rightarrow> wentry list" where
  "quot_wires a b c d e f =
     [WThm STR ''Quot'' [STR ''u''] a, WThm STR ''Quot.mk'' [STR ''u''] b,
      WThm STR ''Quot.lift'' [STR ''u'', STR ''v''] c, WThm STR ''Quot.ind'' [STR ''u''] d,
      WThm STR ''Quot.sound'' [STR ''u''] e,
      WThm STR ''ImplAux.Iota.Quot.mk'' [STR ''u'', STR ''v''] f]"

lemma wenv_quot:
  "wenv_ok W \<Longrightarrow> E = senv_of_wenv W \<Longrightarrow>
   wenv_ok (foldl wenv_ext W (quot_wires a b c d e f)) \<and>
   ext_quot E (tm_of_w a) (tm_of_w b) (tm_of_w c) (tm_of_w d) (tm_of_w e) (tm_of_w f) =
     senv_of_wenv (foldl wenv_ext W (quot_wires a b c d e f))"
  using wenv_exts[of W E "quot_wires a b c d e f"] by (simp add: quot_wires_def ext_quot_def integer_of_nat_eq_of_nat)

text \<open>The entries that \<open>ext_pempty\<close> adds.\<close>
definition pempty_wires :: "wexpr \<Rightarrow> wexpr \<Rightarrow> wentry list" where
  "pempty_wires a b =
     [WThm STR ''PEmpty'' [STR ''u''] a, WThm STR ''PEmpty.rec'' [STR ''u_1'', STR ''u''] b]"

lemma wenv_pempty:
  "wenv_ok W \<Longrightarrow> E = senv_of_wenv W \<Longrightarrow>
   wenv_ok (foldl wenv_ext W (pempty_wires a b)) \<and>
   ext_pempty E (tm_of_w a) (tm_of_w b) = senv_of_wenv (foldl wenv_ext W (pempty_wires a b))"
  using wenv_exts[of W E "pempty_wires a b"] by (simp add: pempty_wires_def ext_pempty_def integer_of_nat_eq_of_nat)

text \<open>The same for a compiled environment with versions.\<close>
lemma veq_acc:
  "veq V i E \<Longrightarrow> veq (vexts V i (acc_wires a b c d)) (i + 4)
     (ext_acc E (tm_of_w a) (tm_of_w b) (tm_of_w c) (tm_of_w d))"
  using veq_exts[of V i E "acc_wires a b c d"] by (simp add: acc_wires_def ext_acc_def integer_of_nat_eq_of_nat)

lemma veq_quot:
  "veq V i E \<Longrightarrow> veq (vexts V i (quot_wires a b c d e f)) (i + 6)
     (ext_quot E (tm_of_w a) (tm_of_w b) (tm_of_w c) (tm_of_w d) (tm_of_w e) (tm_of_w f))"
  using veq_exts[of V i E "quot_wires a b c d e f"] by (simp add: quot_wires_def ext_quot_def integer_of_nat_eq_of_nat)

text \<open>The entries that \<open>ext_w\<close> adds.\<close>
definition w_wires :: "wexpr \<Rightarrow> wexpr \<Rightarrow> wexpr \<Rightarrow> wexpr \<Rightarrow> wentry list" where
  "w_wires a b c d =
     [WThm STR ''WType'' [STR ''u_1'', STR ''u_2''] a, WThm STR ''WType.mk'' [STR ''u_1'', STR ''u_2''] b,
      WThm STR ''WType.rec'' [STR ''u'', STR ''u_1'', STR ''u_2''] c,
      WThm STR ''ImplAux.Iota.WType.mk'' [STR ''u'', STR ''u_1'', STR ''u_2''] d]"

lemma veq_w:
  "veq V i E \<Longrightarrow> veq (vexts V i (w_wires a b c d)) (i + 4)
     (ext_w E (tm_of_w a) (tm_of_w b) (tm_of_w c) (tm_of_w d))"
  using veq_exts[of V i E "w_wires a b c d"] by (simp add: w_wires_def ext_w_def integer_of_nat_eq_of_nat)

lemma veq_pempty:
  "veq V i E \<Longrightarrow> veq (vexts V i (pempty_wires a b)) (i + 2) (ext_pempty E (tm_of_w a) (tm_of_w b))"
  using veq_exts[of V i E "pempty_wires a b"] by (simp add: pempty_wires_def ext_pempty_def integer_of_nat_eq_of_nat)

text \<open>
  For finding out why a declaration is not accepted (\<open>Lean_Module.diagnose\<close>): the path to a
  subterm that has no type while its own subterms have one, with a bound on the depth. A
  binder is entered as the checker does it. Nothing is proved about this.
\<close>
definition diag_self :: "senv \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> nat list option" where
  "diag_self C \<Gamma> t = (case schk C (RInfer \<Gamma> t) of Some (PTm T) \<Rightarrow> None | _ \<Rightarrow> Some [])"

fun diag :: "nat \<Rightarrow> senv \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> nat list option" where
  "diag 0 C \<Gamma> t = None"
| "diag (Suc n) C \<Gamma> t = (case tview t of
      VApp f a \<Rightarrow> (case diag n C \<Gamma> f of
          Some p \<Rightarrow> Some (0 # p)
        | None \<Rightarrow> (case diag n C \<Gamma> a of Some p \<Rightarrow> Some (1 # p) | None \<Rightarrow> diag_self C \<Gamma> t))
    | VLam A b \<Rightarrow> (case diag n C \<Gamma> A of
          Some p \<Rightarrow> Some (0 # p)
        | None \<Rightarrow>
            (case diag n C (cext (tfresh \<Gamma> (max (tMaxFV A) (bMaxFV b))) A \<Gamma>)
                (bopen b (tFVar (tfresh \<Gamma> (max (tMaxFV A) (bMaxFV b))))) of
              Some p \<Rightarrow> Some (1 # p)
            | None \<Rightarrow> diag_self C \<Gamma> t))
    | VPi A b \<Rightarrow> (case diag n C \<Gamma> A of
          Some p \<Rightarrow> Some (0 # p)
        | None \<Rightarrow>
            (case diag n C (cext (tfresh \<Gamma> (max (tMaxFV A) (bMaxFV b))) A \<Gamma>)
                (bopen b (tFVar (tfresh \<Gamma> (max (tMaxFV A) (bMaxFV b))))) of
              Some p \<Rightarrow> Some (1 # p)
            | None \<Rightarrow> diag_self C \<Gamma> t))
    | VLet A v b nd \<Rightarrow> (case diag n C \<Gamma> A of
          Some p \<Rightarrow> Some (0 # p)
        | None \<Rightarrow> (case diag n C \<Gamma> v of
            Some p \<Rightarrow> Some (1 # p)
          | None \<Rightarrow> (case diag n C \<Gamma> (bopen b v) of
              Some p \<Rightarrow> Some (2 # p)
            | None \<Rightarrow> diag_self C \<Gamma> t)))
    | VProj S i s \<Rightarrow> (case diag n C \<Gamma> s of
          Some p \<Rightarrow> Some (0 # p)
        | None \<Rightarrow> diag_self C \<Gamma> t)
    | _ \<Rightarrow> diag_self C \<Gamma> t)"

text \<open>
  The same, with the context at the subterm (\<open>Lean_Module.diagnose_eq\<close>).
\<close>
fun diagc :: "nat \<Rightarrow> senv \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> (tctx \<times> tm) option" where
  "diagc 0 C \<Gamma> t = None"
| "diagc (Suc n) C \<Gamma> t = (let self = (if diag_self C \<Gamma> t = None then None else Some (\<Gamma>, t)) in
    case tview t of
      VApp f a \<Rightarrow> (case diagc n C \<Gamma> f of
          Some r \<Rightarrow> Some r
        | None \<Rightarrow> (case diagc n C \<Gamma> a of Some r \<Rightarrow> Some r | None \<Rightarrow> self))
    | VLam A b \<Rightarrow> (case diagc n C \<Gamma> A of
          Some r \<Rightarrow> Some r
        | None \<Rightarrow>
            (case diagc n C (cext (tfresh \<Gamma> (max (tMaxFV A) (bMaxFV b))) A \<Gamma>)
                (bopen b (tFVar (tfresh \<Gamma> (max (tMaxFV A) (bMaxFV b))))) of
              Some r \<Rightarrow> Some r
            | None \<Rightarrow> self))
    | VPi A b \<Rightarrow> (case diagc n C \<Gamma> A of
          Some r \<Rightarrow> Some r
        | None \<Rightarrow>
            (case diagc n C (cext (tfresh \<Gamma> (max (tMaxFV A) (bMaxFV b))) A \<Gamma>)
                (bopen b (tFVar (tfresh \<Gamma> (max (tMaxFV A) (bMaxFV b))))) of
              Some r \<Rightarrow> Some r
            | None \<Rightarrow> self))
    | VLet A v b nd \<Rightarrow> (case diagc n C \<Gamma> A of
          Some r \<Rightarrow> Some r
        | None \<Rightarrow> (case diagc n C \<Gamma> v of
            Some r \<Rightarrow> Some r
          | None \<Rightarrow> (case diagc n C \<Gamma> (bopen b v) of Some r \<Rightarrow> Some r | None \<Rightarrow> self)))
    | VProj S i s \<Rightarrow> (case diagc n C \<Gamma> s of Some r \<Rightarrow> Some r | None \<Rightarrow> self)
    | _ \<Rightarrow> self)"

definition diag_whnf :: "senv \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> tm" where
  "diag_whnf C \<Gamma> t = (case schk C (RWhnf True \<Gamma> t) of Some (PTm t') \<Rightarrow> t' | _ \<Rightarrow> t)"

definition diag_defeq :: "senv \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" where
  "diag_defeq C \<Gamma> a b = (schk C (RDefeq \<Gamma> a b) = yes)"

text \<open>
  Two terms that are not definitionally equal: the innermost pair of subterms that is not, found
  by comparing heads and arguments, first as they are and then in weak head normal form, and by
  going into binders. Nothing is proved about this.
\<close>
fun diag_eq :: "nat \<Rightarrow> senv \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> (tctx \<times> tm \<times> tm) option" where
  "diag_eq 0 C \<Gamma> a b = Some (\<Gamma>, a, b)"
| "diag_eq (Suc n) C \<Gamma> a b =
    (if diag_defeq C \<Gamma> a b then None else
     let args = (\<lambda>a b. case tspine a of (h, as) \<Rightarrow> (case tspine b of (h', bs) \<Rightarrow>
           if as \<noteq> [] \<and> length as = length bs \<and> h = h' then
             (case find (\<lambda>(x, y). \<not> diag_defeq C \<Gamma> x y) (zip as bs) of
               Some (x, y) \<Rightarrow> Some (diag_eq n C \<Gamma> x y)
             | None \<Rightarrow> None)
           else None));
         binder = (\<lambda>a b. case (tview a, tview b) of
             (VPi A t, VPi A' t') \<Rightarrow> Some (A, t, A', t')
           | (VLam A t, VLam A' t') \<Rightarrow> Some (A, t, A', t')
           | _ \<Rightarrow> None);
         a' = diag_whnf C \<Gamma> a; b' = diag_whnf C \<Gamma> b
     in case args a b of
       Some r \<Rightarrow> r
     | None \<Rightarrow> (case args a' b' of
         Some r \<Rightarrow> r
       | None \<Rightarrow> (case binder a' b' of
           Some (A, t, A', t') \<Rightarrow>
             if \<not> diag_defeq C \<Gamma> A A' then diag_eq n C \<Gamma> A A'
             else (let x = tfresh \<Gamma> (max (max (tMaxFV A) (bMaxFV t)) (bMaxFV t')) in
               diag_eq n C (cext x A \<Gamma>) (bopen t (tFVar x)) (bopen t' (tFVar x)))
         | None \<Rightarrow> Some (\<Gamma>, a', b'))))"

text \<open>
  At an application that has no type while its parts have one: the type of the argument against
  the domain of the function, and where they differ.
\<close>
definition diag_app :: "senv \<Rightarrow> tctx \<Rightarrow> tm \<Rightarrow> (tctx \<times> tm \<times> tm) option" where
  "diag_app C \<Gamma> t = (case tview t of
      VApp f a \<Rightarrow> (case (schk C (RInfer \<Gamma> f), schk C (RInfer \<Gamma> a)) of
          (Some (PTm F), Some (PTm T)) \<Rightarrow> (case tview (diag_whnf C \<Gamma> F) of
              VPi A b \<Rightarrow> diag_eq 40 C \<Gamma> T A
            | _ \<Rightarrow> Some (\<Gamma>, F, F))
        | _ \<Rightarrow> None)
    | _ \<Rightarrow> None)"

text \<open>For a declaration: where its value fails, as terms (\<open>Lean_Module.diagnose_eq\<close>).\<close>
definition diag_eq_top :: "senv \<Rightarrow> tm \<Rightarrow> (expr \<times> expr \<times> expr) option" where
  "diag_eq_top C v = (case diagc 100000 C cnil v of
      Some (\<Gamma>, t) \<Rightarrow> (case diag_app C \<Gamma> t of
          Some (\<Gamma>', a, b) \<Rightarrow> Some (Rep_tm t, Rep_tm a, Rep_tm b)
        | None \<Rightarrow> Some (Rep_tm t, Rep_tm t, Rep_tm t))
    | None \<Rightarrow> None)"

text \<open>Whether a closed term has a type, and whether that is the given one.\<close>
definition diag_top :: "senv \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool \<times> bool" where
  "diag_top C v ty = (case schk C (RInfer cnil v) of
      Some (PTm T) \<Rightarrow> (True, T = ty \<or> schk C (RDefeq cnil T ty) = yes)
    | _ \<Rightarrow> (False, False))"

ML_file \<open>lean_module.ML\<close>

end
