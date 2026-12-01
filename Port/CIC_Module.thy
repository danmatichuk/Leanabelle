theory CIC_Module
  imports CIC_Axioms CIC_Wire CIC_Acc_Port CIC_Quot_Port CIC_PEmpty_Port Code_Senv_Wire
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

code_reflect Lean_Checker functions ok_entries_w ok_stmts_w accepted_w accepted_stmts_w

text \<open>
  Evaluations call these through \<open>Lean_Checker\<close>. Without their code equations the code
  generator does not translate the checker again for every evaluation (about 1 s each).
\<close>
setup \<open>fold Code.declare_unimplemented_global
  [\<^const_name>\<open>ok_entries_w\<close>, \<^const_name>\<open>ok_stmts_w\<close>, \<^const_name>\<open>accepted_w\<close>,
   \<^const_name>\<open>accepted_stmts_w\<close>]\<close>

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
  using wenv_exts[of W E "acc_wires a b c d"] by (simp add: acc_wires_def ext_acc_def)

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
  using wenv_exts[of W E "quot_wires a b c d e f"] by (simp add: quot_wires_def ext_quot_def)

text \<open>The entries that \<open>ext_pempty\<close> adds.\<close>
definition pempty_wires :: "wexpr \<Rightarrow> wexpr \<Rightarrow> wentry list" where
  "pempty_wires a b =
     [WThm STR ''PEmpty'' [STR ''u''] a, WThm STR ''PEmpty.rec'' [STR ''u_1'', STR ''u''] b]"

lemma wenv_pempty:
  "wenv_ok W \<Longrightarrow> E = senv_of_wenv W \<Longrightarrow>
   wenv_ok (foldl wenv_ext W (pempty_wires a b)) \<and>
   ext_pempty E (tm_of_w a) (tm_of_w b) = senv_of_wenv (foldl wenv_ext W (pempty_wires a b))"
  using wenv_exts[of W E "pempty_wires a b"] by (simp add: pempty_wires_def ext_pempty_def)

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

text \<open>Whether a closed term has a type, and whether that is the given one.\<close>
definition diag_top :: "senv \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool \<times> bool" where
  "diag_top C v ty = (case schk C (RInfer cnil v) of
      Some (PTm T) \<Rightarrow> (True, T = ty \<or> schk C (RDefeq cnil T ty) = yes)
    | _ \<Rightarrow> (False, False))"

ML_file \<open>lean_module.ML\<close>

end
