(*  Lean modules, loaded one after the other like theories.

    The environment is a chain: an environment and a model with the theorem that the model is
    valid (CIC_Model_Ext.inv). load b path extends the chain by the module exported at path
    (lean/Modules.lean), under the name b. The declarations of the module are sorted by
    dependency and taken in batches. For a run of batches:
      - all the declarations are written as entries (definitions and structures with their
        bodies, theorems with their statements only), in the form of CIC_Wire, defined as
        constants and compiled into an ML structure (code_reflect), so that later evaluations
        cost no code generation for them. This gives, for every batch, the environment in
        which everything before it is assumed to check;
      - for every batch, in parallel, an evaluation finds which of its declarations check in
        that environment (CIC_Entries.accepted). This is a search only. What refers to a
        declaration that does not check is then left out as well;
      - the entries of a batch are the ones that are kept (CIC_Entries.pick), and the
        environments are the ones built from those;
      - for every batch, in parallel, an evaluation proves that its entries check on top of
        the batches before it, given the proofs of the theorems among them
        (CIC_Entries.ok_entries). From these the model of the chain extended by the batches is
        valid (inv_entries).
    The proof terms occur in the terms of these evaluations and in the theorems that the last
    ones yield, and nowhere else: no constant is defined for them, and the compiled entries do
    not have them. A later proof that uses a theorem refers to it by name, and finds its
    statement in the environment.

    Operations on natural numbers (Nat.add, Nat.mul, Nat.sub, Nat.pow): once the equations
    that determine them have been checked (ImplAux.NatOp in lean/Impl.lean; they are taken
    first in their module), each is recorded in the environment as the operation it is, in a
    link of its own (inv_natop), and from then on the checker computes it on literals. That
    it is the operation is derived by porting the constant and the equations (natop_emb).

    Rules by equations (s_rule): a theorem ImplAux.Iota.<constructor> of the export
    (lean/ImplGen.lean) states how the recursor of an implemented type computes at a
    constructor. After it, a rule with it is recorded, as an entry of its own; the checker
    then rewrites with the equation, and does not unfold the implementation. These theorems
    are taken first in their module, like the equations of the operations.

    Acc, with Acc.intro and Acc.rec, is in the model by itself (CIC_Acc, CIC_Acc_Port): the
    three declarations and the equation for the recursor (ImplAux.Iota.Acc.intro, whose proof
    is not checked: the equation holds in the model) are a link of their own (inv_acc), and
    the equation is then recorded as a rule like the others.

    Compiled environments (Code_Senv_Wire): every link also has a base for its environment in
    a form that is compiled once (wenv, defined from the base before it and the compiled
    entries, by code_reflect), with the theorem that the environment is the one of that base
    (wenv_exts). That theorem is the code equation of the environment; so an evaluation does
    not build the environments of the chain again, and a constant is found in a search tree.

    The axiom propext, and funext (which Lean proves from quotients, that the model does not
    have), are added as axioms, each in a link of its own, with the proof that the statement
    holds in the model (CIC_Axioms).

    A declaration that does not check is left out, and so is then whatever depends on it; that
    is how what the model does not support is passed over, and why modules can be skipped. The
    search of a batch records each answer as it is found; if it takes too long or fails, the
    candidate it was at is tried on its own, and the search goes on after it.

    Without proofs (lean_skip_proofs): only what can be referred to from outside the module is
    taken, that is the declarations with public names and what their statements and bodies
    refer to; and of a theorem only the statement. Definitions and structures are checked as
    before, and statements are checked to be propositions; that the theorems have proofs that
    check is not established but taken from the oracle lean_skip_proofs, which what is ported
    from the chain then depends on. A plan of the full mode is used if there is one, and then
    everything it lists is taken, so that both modes keep the same declarations (and a later
    module can be loaded with its proofs on top); otherwise the plan is <plan>.skip.

    Options, set in the theory that loads (declare [[...]]): lean_batch_size (nodes of a
    batch), lean_max_size (nodes of a declaration; a larger one is left out), lean_batch_seconds (the time for the search of a batch), lean_decl_seconds (the
    time for a candidate on its own, where the search of its batch stopped), lean_skip_proofs, lean_module_log (a file for
    progress), lean_plan_batch_size (nodes of a batch by a plan).
    lean_skip_proofs is also a system option, which gives the default: the repository is an
    Isabelle component for that (isabelle components -u <dir>). So is lean_trust: nothing is
    checked, the modules are taken by their newest plans on an oracle, to get a chain up to a
    module quickly and work on that module checked (lean_trust = false) on top of it.

    load_plan b path plan: the same with a plan, a file that lists the declarations to keep.
    If the file is there, the search is skipped: only the listed declarations are compiled, and
    they are certified as before, so a plan cannot make anything wrong hold; if they do not
    check, that is an error, and the module has to be searched again. If the file is not
    there, or with lean_search (isabelle build -c -o lean_search Lean_Init), the search is done
    and the plan is written; where there is one already, beside it as <plan>.new, which then
    replaces it (a plan must not change while the theory that declares it is loaded).

    The commands, as the theories of the chain use them:

      lean_plan "../plans/Init.Prelude.plan"
      lean_module "../export/mod/Init.Prelude.sexp"

    lean_module loads the module file as load_plan does, named after the file (Init_Prelude),
    by the plan of the lean_plan before it if there is one, and with a search otherwise. Both
    are load commands: their files are files of the theory, so that a new export or plan
    rebuilds what loads it. A module without a plan has no lean_plan until its plan is written.

    current ctxt: the chain so far.
*)

(*The values of wires_id and wexprs_id (CIC_Module): the declarations and proofs of a module, as
  the loader read them, by key. Evaluation is sound only if a key stands for one value throughout:
  a key is given a value once, and giving it another raises.

  The declarations are read once, when the structure that their constants are compiled into is
  made (Code_Runtime.code_reflect); that structure keeps them. Proofs are read by the one
  evaluation that names their key, and are in the table only while it runs (with_wexprs), so that
  a long chain does not keep all of its proofs. Each such evaluation gets a key of its own (a fresh
  serial after the caller's name), and the key stays in use after its proofs are dropped: it can
  never be given a value again.*)
structure Lean_Blob =
struct

val wires_tab = Synchronized.var "Lean_Blob.wires" (Symtab.empty: Lean_Wire.wentry list Symtab.table);
val wexprs_tab = Synchronized.var "Lean_Blob.wexprs" (Symtab.empty: Lean_Wire.wexpr list Symtab.table);
val wexprs_used = Synchronized.var "Lean_Blob.wexprs_used" Symset.empty;

fun put tab k v =
  Synchronized.change tab (fn t =>
    (case Symtab.lookup t k of
      NONE => Symtab.update (k, v) t
    | SOME v' => if v' = v then t else error ("Lean_Blob: another value for " ^ quote k)));

fun get what tab k =
  (case Symtab.lookup (Synchronized.value tab) k of
    SOME v => v
  | NONE => raise Fail ("Lean_Blob: no " ^ what ^ " for " ^ quote k));

val put_wires = put wires_tab;
val wires = get "declarations" wires_tab;
val wexprs = get "proofs" wexprs_tab;

(*f key with the proofs ps under a fresh key (name, then a serial), used for nothing else*)
fun with_wexprs name ps f =
  let
    val k = name ^ "/" ^ serial_string ();
    val _ =
      Synchronized.change wexprs_used (fn used =>
        if Symset.member used k then error ("Lean_Blob: key used before " ^ quote k)
        else Symset.insert k used);
    val _ = put wexprs_tab k ps;
    val res = Exn.result f k;
    val _ = Synchronized.change wexprs_tab (Symtab.delete_safe k);
  in Exn.release res end;

end;

signature LEAN_MODULE =
sig
  type chain = {env: term, model: term, inv: thm, wenv: term, weq: thm}
  val current: Proof.context -> chain
  val batch_size: int Config.T
  val max_size: int Config.T
  val batch_seconds: int Config.T
  val decl_seconds: int Config.T
  val skip_proofs: bool Config.T
  val load: binding -> string -> local_theory -> local_theory
  val load_plan: binding -> string -> string -> local_theory -> local_theory
  val diagnose: string -> string -> int -> Proof.context -> unit
  val diagnose_eq: string -> string -> int -> Proof.context -> unit
  val time_check: string -> string -> Proof.context -> unit
end;

structure Lean_Module: LEAN_MODULE =
struct

(*wenv, weq: the compiled base of the environment, with versions (Code_Venv), and
  "veq wenv i env": env is its view up to i, which is after all of it*)
type chain = {env: term, model: term, inv: thm, wenv: term, weq: thm};

structure Data = Generic_Data
(
  type T = chain option
  val empty = NONE
  fun merge (SOME c, _) = SOME c
    | merge (NONE, c) = c
);

(*the names of the constants of the chain (lean_fast_forward: what was certified before is
  taken as it is only if what it refers to is there): those of the base, and what the modules
  kept*)
structure Chain_Names = Generic_Data
(
  type T = unit Symtab.table
  val empty = Symtab.empty
  val merge = Symtab.merge (K true)
);

val base_const_names =
  let
    fun lits \<^Const_>\<open>Name for s\<close> acc = HOLogic.dest_literal s :: acc
      | lits (t $ u) acc = lits t (lits u acc)
      | lits (Abs (_, _, t)) acc = lits t acc
      | lits _ acc = acc;
  in lits (Thm.prop_of @{thm base_names_def}) [] end;

fun chain_has ctxt n =
  member (op =) base_const_names n orelse Symtab.defined (Chain_Names.get (Context.Proof ctxt)) n;

fun current ctxt =
  (case Data.get (Context.Proof ctxt) of
    SOME c => c
  | NONE =>
      {env = \<^Const>\<open>base_senv\<close>, model = \<^Const>\<open>base_model\<close>, inv = @{thm inv_base},
       wenv = \<^Const>\<open>base_venv\<close>, weq = @{thm base_venv_7}});

(*the size of a batch, in distinct subterms of its declarations (the export counts them, with
  sharing), and the time one evaluation of it may take*)
val batch_size = Attrib.setup_config_int \<^binding>\<open>lean_batch_size\<close> (K 2500);
(*a declaration that is larger than a batch is a batch of its own, up to this size (the largest
  so far is below 20,000)*)
val max_size = Attrib.setup_config_int \<^binding>\<open>lean_max_size\<close> (K 1000000);
val batch_seconds = Attrib.setup_config_int \<^binding>\<open>lean_batch_seconds\<close> (K 12);
(*the time for a candidate of a search on its own: the one that an evaluation of its batch was
  at when the time of the batch was up*)
val decl_seconds = Attrib.setup_config_int \<^binding>\<open>lean_decl_seconds\<close> (K 30);
(*a candidate with no result in that time (a timeout, or an exception of the evaluation) fails the
  module, instead of being left out: for working through the timeouts of a chain in order*)
val timeout_fails = Attrib.setup_config_bool \<^binding>\<open>lean_timeout_fails\<close> (K false);
(*declarations known to be slow, by name, separated by commas: they are exceptions to the time
  limits, which are for catching runaways; each has lean_slow_seconds instead of
  lean_decl_seconds, in a search and in a certification*)
val known_slow = Attrib.setup_config_string \<^binding>\<open>lean_known_slow\<close> (K "");
fun is_known_slow ctxt c =
  member (op =) (map (Symbol.trim_blanks) (space_explode "," (Config.get ctxt known_slow))) c;
(*declarations known not to check for now (a runaway), by name, separated by commas: a check on the
  side records them as failures without checking them*)
val known_fail = Attrib.setup_config_string \<^binding>\<open>lean_known_fail\<close> (K "");
fun is_known_fail ctxt c =
  member (op =) (map (Symbol.trim_blanks) (space_explode "," (Config.get ctxt known_fail))) c;
(*the ML heap, in GB, past which a check on the side (lean_side_proofs) is interrupted, the one
  whose current declaration has run longest first (0 for no limit): a time limit does not stop a
  check that fills the heap first, the interrupt does not get through while the heap is full. A
  system option (isabelle build -o lean_heap_gb=...), off by default: with many checks at once the
  heap is that of all of them, and the one interrupted is often not the one that filled it;
  runaways go into lean_known_fail instead*)
val heap_gb = Attrib.setup_option_int (\<^system_option>\<open>lean_heap_gb\<close>, \<^here>);
(*only a declaration that has run this long is interrupted for the heap: one that just started has
  not made it*)
val heap_min_seconds = Attrib.setup_config_int \<^binding>\<open>lean_heap_min_seconds\<close> (K 20);
(*the time a declaration may take in a check on the side (a known-slow one: lean_slow_seconds); the
  checks on the side share the machine, a declaration is slower there than alone*)
val side_decl_seconds = Attrib.setup_option_int (\<^system_option>\<open>lean_side_decl_seconds\<close>, \<^here>);
(*at most this many checks on the side at once (0 for no limit): each holds its memory while it runs*)
val side_max = Attrib.setup_option_int (\<^system_option>\<open>lean_side_max\<close>, \<^here>);
(*at most this many checks on the side queued or running (0 for no limit): a module waits for room
  before it queues one*)
val side_queue = Attrib.setup_option_int (\<^system_option>\<open>lean_side_queue\<close>, \<^here>);
(*checks on the side: where Lean_Debug writes, for each declaration that does not check or is
  stopped, why (empty: off)*)
val debug_dir = Attrib.setup_option_string (\<^system_option>\<open>lean_debug_dir\<close>, \<^here>);
val slow_seconds = Attrib.setup_config_int \<^binding>\<open>lean_slow_seconds\<close> (K 600);
(*the time a declaration may take*)
fun decl_limit ctxt c =
  Config.get ctxt (if is_known_slow ctxt c then slow_seconds else decl_seconds);
(*the entries of a generation of the table of the checker's requests in an evaluation (Lean_Memo,
  CIC_SRun), 0 for no limit: past it, the older entries are dropped. The tables of the conversions
  have none.*)
val memo_max = Attrib.setup_config_int \<^binding>\<open>lean_memo_max\<close> (K 0);
(*how many times a request has to be asked before its answer is stored in the table of the
  checker's requests (Lean_Memo.after): 0 stores every answer; with n, an answer is stored once its
  request was asked n times before, so that requests asked only once (most of them) take no room*)
val memo_after = Attrib.setup_config_int \<^binding>\<open>lean_memo_after\<close> (K 0);
(*once the answer of a request is stored, the answers stored while it was computed that were not
  found again are taken out, from this many levels below it on (Lean_Memo.evict); negative: never.
  Most answers are only ever asked for by the one request whose answer is then stored.*)
val memo_evict = Attrib.setup_config_int \<^binding>\<open>lean_memo_evict\<close> (K ~1);
(*measure the memo tables of each module (Lean_Memo.observe), for finding out where the memory
  of the evaluations goes; slow, for diagnosis only*)
val memo_measure = Attrib.setup_config_bool \<^binding>\<open>lean_memo_measure\<close> (K false);
(*the time that the certification of a batch may take at least; a batch may also take
  lean_decl_seconds for each of its declarations. Past it, the module ends with the batch named.*)
val certify_seconds = Attrib.setup_config_int \<^binding>\<open>lean_certify_seconds\<close> (K 120);
(*the certifications of the links run as futures, at most this many at once, while the loader goes
  on with the next runs; the module waits for them at its end. 0: each run certifies its links
  before the loader goes on. Not in a search, which needs the results to leave out what does not
  check.*)
val certify_futures = Attrib.setup_config_int \<^binding>\<open>lean_certify_futures\<close> (K 0);
(*with futures: the module waits for its certifications at its end, and fails there naming the
  batches that do not check. Otherwise the next modules of the theory go on while they run, the
  limit counts across them, and the theory waits for them at its end (the facts of the chain are
  future theorems, joined with the theory's other proofs).*)
val certify_wait = Attrib.setup_config_bool \<^binding>\<open>lean_certify_wait\<close> (K false);
(*a module that is loaded without a search (by its plan, or all of it) and does not check (a
  declaration that does not, or a batch out of time) is loaded again with a search, which leaves
  out what does not check and writes its plan, instead of failing the theory. Its failures must
  be known at its end: with lean_certify_futures, also lean_certify_wait.*)
val fallback_search = Attrib.setup_config_bool \<^binding>\<open>lean_fallback_search\<close> (K false);
(*without proofs: the chain takes every link on the word of an oracle (as lean_trust), and each
  link is checked on the side, all of it with the proofs of its theorems, at most
  lean_certify_futures at once, only to record the result (the records of lean_fast_forward,
  .ok and .fail of the full mode). Nothing builds on the results: what does not check is a line
  in .fail, and the theory goes on; what builds on it holds if it is repaired. The theory waits
  for the checks at its end.*)
val side_proofs = Attrib.setup_config_bool \<^binding>\<open>lean_side_proofs\<close> (K false);
(*theorems by their statements only, on the word of an oracle*)
(*the default is the system option of the same name (etc/options), for a whole build:
  isabelle build -o lean_skip_proofs ...*)
val skip_proofs =
  Attrib.setup_option_bool (\<^system_option>\<open>lean_skip_proofs\<close>, \<^here>);
val (_, skip_oracle) =
  Context.>>> (Context.map_theory_result
    (Thm.add_oracle (\<^binding>\<open>lean_skip_proofs\<close>, fn ct: cterm => ct)));
(*Trust the modules: nothing is checked, neither the declarations nor what they depend on. A
  module is taken by its plan (lean_plan, or the newest plan of the module in lean_plan_dir, so
  that the environment is the one a checked load had), or whole if it has none; theorems by
  their statements, as without proofs, and every link's facts on the word of an oracle. For
  getting a chain up to a module quickly, to work on that module checked on top of it (declare
  [[lean_trust = false]] there). The default is the system option of the same name, for a whole
  build: isabelle build -o lean_trust ...*)
val trust =
  Attrib.setup_option_bool (\<^system_option>\<open>lean_trust\<close>, \<^here>);
val (_, trust_oracle) =
  Context.>>> (Context.map_theory_result
    (Thm.add_oracle (\<^binding>\<open>lean_trust\<close>, fn ct: cterm => ct)));
(*Fast forward: what a run before certified is not checked again, but taken on the word of an
  oracle. A module that ends with its results known writes the names of what it certified to
  <lean_plan_dir>/<module>.ok (with proofs) or .ok.skip (without), after the SHA-1 of its module
  file; with lean_fast_forward, a record whose hash is that of the module file now is used (with
  proofs only .ok, without either). The batches are cut where what was certified before begins
  or ends; a batch of it is neither searched nor evaluated. For development: a change elsewhere
  (an earlier module, the checker) does not invalidate a record.*)
(*the default is the system option of the same name, for a whole build (Lean_Init and a chain):
  isabelle build -o lean_fast_forward ...*)
val fast_forward =
  Attrib.setup_option_bool (\<^system_option>\<open>lean_fast_forward\<close>, \<^here>);
val (_, ff_oracle) =
  Context.>>> (Context.map_theory_result
    (Thm.add_oracle (\<^binding>\<open>lean_fast_forward\<close>, fn ct: cterm => ct)));
(*a file to which progress is written, one line per evaluation; none if empty*)
val log_file = Attrib.setup_config_string \<^binding>\<open>lean_module_log\<close> (K "");

(*Without proofs: keep every declaration, also internal ones that nothing public refers to
  (for the dependencies of a cone, lean/ConeExport.lean).*)
val keep_all = Attrib.setup_config_bool \<^binding>\<open>lean_keep_all\<close> (K false);

(*Record the definitions that are structures built from their parameters (CLit, ext_lit), each
  checked once, so that projections of them need not unfold them.*)
val litdefs = Attrib.setup_config_bool \<^binding>\<open>lean_litdefs\<close> (K true);

(*Search also where there is a plan, and write it anew (the default is the system option of the
  same name, for a whole build: isabelle build -c -o lean_search Lean_Init).*)
val search_anew =
  Attrib.setup_option_bool (\<^system_option>\<open>lean_search\<close>, \<^here>);

(*Where lean_module writes the plan of a module that has none, relative to the theory.*)
val plan_dir = Attrib.setup_config_string \<^binding>\<open>lean_plan_dir\<close> (K "../plans");

(*By a plan there is no search, whose evaluations the batch size bounds: the batches, and so
  the links of the chain, are of this size then (each link costs definitions and theorems).*)
val plan_batch_size = Attrib.setup_config_int \<^binding>\<open>lean_plan_batch_size\<close> (K 10000);


(* candidates *)

(*name, universe parameters, type, and: body with height; or constructor with its type and
  the numbers of parameters and fields; or proof; or nothing, for an axiom that is known to
  hold in the model, and for a theorem that is taken without its proof*)
datatype cand =
    CDef of string * string list * term * term * int option
  | CStruct of string * string * string list * term * term * int * int
  | CThm of string * string list * term * term lazy * (unit -> Lean_Exec.rexp) option
  | CAx of string * string list * term
  | CStmt of string * string list * term
  | CAcc of term * term * term * term   (*the types of Acc, Acc.intro, Acc.rec, the equation*)
  | CQuot of term list   (*the types of Quot, Quot.mk, Quot.lift, Quot.ind, Quot.sound, the equation*)
  | CPEmpty of term * term   (*the types of PEmpty, PEmpty.rec*)
  | CW of term * term * term * term   (*the types of WType, WType.mk, WType.rec, the equation*)
  | CRule of string * int * string * int * string * string list
      (*as ERule; and all the equations of the constant: it is not unfolded once it has a
        rule, and the equations are proved by unfolding it*)
  | COps of string list   (*the point at which operations on numbers are recorded, with the
                             equations that are there*)
  | CLit of string;   (*recording a definition that is a structure built from its parameters
                        (s_litdef, ext_lit), checked once*)

fun cand_name (CDef (c, _, _, _, _)) = c
  | cand_name (CStruct (c, _, _, _, _, _, _)) = c
  | cand_name (CThm (c, _, _, _, _)) = c
  | cand_name (CAx (c, _, _)) = c
  | cand_name (CStmt (c, _, _)) = c
  | cand_name (CAcc _) = "Acc"
  | cand_name (CQuot _) = "Quot"
  | cand_name (CPEmpty _) = "PEmpty"
  | cand_name (CW _) = "WType"
  | cand_name (CRule (_, _, _, _, E, _)) = "rule:" ^ E
  | cand_name (COps _) = "(operations on natural numbers)"
  | cand_name (CLit D) = "lit:" ^ D;

fun cand_terms (CDef (_, _, ty, v, _)) = [ty, v]
  | cand_terms (CStruct (_, _, _, ty, cty, _, _)) = [ty, cty]
  | cand_terms (CThm (_, _, ty, v, _)) = [ty, Lazy.force v]
  | cand_terms (CAx (_, _, ty)) = [ty]
  | cand_terms (CStmt (_, _, ty)) = [ty]
  | cand_terms (CAcc (a, b, c, d)) = [a, b, c, d]
  | cand_terms (CQuot ts) = ts
  | cand_terms (CPEmpty (a, b)) = [a, b]
  | cand_terms (CW (a, b, c, d)) = [a, b, c, d]
  | cand_terms (CRule _) = []
  | cand_terms (COps _) = []
  | cand_terms (CLit _) = [];

(*what is a link of its own*)
fun is_axiom (CAx _) = true
  | is_axiom (COps _) = true
  | is_axiom (CAcc _) = true
  | is_axiom (CQuot _) = true
  | is_axiom (CPEmpty _) = true
  | is_axiom (CW _) = true
  | is_axiom _ = false;

(*the names that a candidate refers to apart from those in its terms*)
fun cand_extra (CRule (R, _, c, _, E, Es)) = [R, c, E] @ Es
  | cand_extra (CLit D) = [D]
  | cand_extra _ = [];

val iota_prefix = "ImplAux.Iota.";

fun is_impl c = String.isPrefix "Impl." c;
fun unimpl c = if is_impl c then String.extract (c, 5, NONE) else c;

(*The rule that a theorem of the form  \<forall>xs. R as (c bs) = rhs  gives: R, the number of as, c,
  and the number of the bs that are not among the xs. The xs are the leading as that are bound
  variables (the rest are the indices of an inductive family, terms in the fields) and the
  fields among the bs.*)
fun rule_of name ty =
  let
    fun strip k \<^Const_>\<open>ForallE for _ b\<close> = strip (k + 1) b
      | strip k t = (k, t);
    fun bvar_num \<^Const_>\<open>BVar for m\<close> =
          (case try HOLogic.dest_number m of
            SOME (_, i) => SOME i
          | NONE => try HOLogic.dest_nat m)
      | bvar_num _ = NONE;
    fun spine \<^Const_>\<open>App for f a\<close> acc = spine f (a :: acc)
      | spine t acc = (t, acc);
    (*the equations are stated with the implementations (Impl.c), as c*)
    fun const \<^Const_>\<open>expr.Const for \<^Const_>\<open>Name for l\<close> _\<close> =
          Option.map unimpl (try HOLogic.dest_literal l)
      | const _ = NONE;
    val (nb, body) = strip 0 ty;
  in
    (case spine body [] of
      (eq, [_, lhs, _]) =>
        (case (const eq, spine lhs []) of
          (SOME "Eq", (r, args as _ :: _)) =>
            let val (c, bs) = spine (List.last args) [] in
              (case (const r, const c) of
                (SOME R, SOME c') =>
                  let
                    val n = length args - 1;
                    (*the leading as that are the outermost binders, in order*)
                    fun lead i (a :: rest) =
                          if i < n andalso bvar_num a = SOME (nb - 1 - i) then lead (i + 1) rest else i
                      | lead i [] = i;
                    val k = lead 0 args;
                    val np = length bs - (nb - k);
                  in
                    if np >= 0 then [CRule (R, n, c', np, name, [])] else []
                  end
              | _ => [])
            end
        | _ => [])
    | _ => [])
  end;

val acc_names = ["Acc", "Acc.intro", "Acc.rec", "ImplAux.Iota.Acc.intro"];
val quot_names =
  ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", "Quot.sound", "ImplAux.Iota.Quot.mk"];
val pempty_names = ["PEmpty", "PEmpty.rec"];
val w_names = ["WType", "WType.mk", "WType.rec", "ImplAux.Iota.WType.mk"];

(*the names that a candidate declares*)
fun cand_names (CStruct (c, ctor, _, _, _, _, _)) = [c, ctor]
  | cand_names (CAcc _) = acc_names
  | cand_names (CQuot _) = quot_names
  | cand_names (CPEmpty _) = pempty_names
  | cand_names (CW _) = w_names
  | cand_names c = [cand_name c];

val natop_prefix = "ImplAux.NatOp.";
fun is_natop_eq c = String.isPrefix natop_prefix (cand_name c);
(*what is taken first in a module*)
fun is_early (CRule _) = true
  | is_early c = is_natop_eq c orelse String.isPrefix iota_prefix (cand_name c);

val known_axioms = ["propext", "funext", "Classical.choice"];

(*the number of nodes, counted up to the limit; a name counts as one*)
fun size_upto limit t =
  let
    fun go \<^Const_>\<open>Name for _\<close> n = n + 1
      | go (f $ x) n = if n > limit then n else go x (go f (n + 1))
      | go _ n = n + 1;
  in go t 0 end;

val abbrev_height = 1000000000;

(*As CIC_Port.item_of: a constant with an implementation Impl.c (lean/Impl.lean) is a
  definition with that body; Impl.c itself is passed over if there is a constant c, and goes
  by the name c otherwise. A structure is taken with its constructor. Axioms, and inductive
  types that are not structures, with their constructors and recursors, are passed over.*)
fun candidates (consts: Lean_Exec.const list) =
  let
    val tab = Symtab.make (map (fn c => (#name c, c)) consts);
    fun height Lean_Exec.Opaque = 0
      | height Lean_Exec.Abbrev = abbrev_height
      | height (Lean_Exec.Regular h) = h + 1;
    fun plain name ({lparams, ty, kind, ...}: Lean_Exec.const) =
      (case kind of
        Lean_Exec.Def (v, h) => SOME (CDef (name, lparams, ty, v, SOME (height h)))
      | Lean_Exec.Thm (v, r) => SOME (CThm (name, lparams, ty, v, SOME r))
      | Lean_Exec.Opaq v => SOME (CDef (name, lparams, ty, v, NONE))
      | Lean_Exec.Ind {nparams, nindices = 0, ctors = [ctor], is_rec = false} =>
          (case Symtab.lookup tab ctor of
            SOME {ty = cty, kind = Lean_Exec.Ctor {nfields, ...}, ...} =>
              SOME (CStruct (name, ctor, lparams, ty, cty, nparams, nfields))
          | _ => NONE)
      | _ => NONE);
    fun cand (c as {name, lparams, ty, kind, ...}: Lean_Exec.const) =
      if member (op =) known_axioms name then SOME (CAx (name, lparams, ty))
      else if is_impl name then
        if Symtab.defined tab (unimpl name) then NONE else plain (unimpl name) c
      else
        let
          fun other (v, r) =
            (case kind of
              Lean_Exec.Thm _ => SOME (CThm (name, lparams, ty, v, r))
            | _ => SOME (CDef (name, lparams, ty, Lazy.force v, NONE)));
        in
          (case Option.map #kind (Symtab.lookup tab ("Impl." ^ name)) of
            SOME (Lean_Exec.Def (v, h)) => SOME (CDef (name, lparams, ty, v, SOME (height h)))
          | SOME (Lean_Exec.Thm (v, r)) => other (v, SOME r)
          | SOME (Lean_Exec.Opaq v) => other (Lazy.value v, NONE)
          | _ => plain name c)
        end;
    (*Acc: the four declarations together; the equation is not a theorem to check*)
    val acc =
      (case map (Option.map #ty o Symtab.lookup tab) acc_names of
        [SOME a, SOME b, SOME c, SOME d] => [CAcc (a, b, c, d)]
      | _ => []);
    (*Quot: the six declarations together (CIC_Quot_Port); the equation is not checked either*)
    val quot =
      (case map (Option.map #ty o Symtab.lookup tab) quot_names of
        tys as [SOME _, SOME _, SOME _, SOME _, SOME _, SOME _] => [CQuot (map the tys)]
      | _ => []);
    (*PEmpty: the type and its recursor together*)
    val pempty =
      (case map (Option.map #ty o Symtab.lookup tab) pempty_names of
        [SOME a, SOME b] => [CPEmpty (a, b)]
      | _ => []);
    (*WType: the four declarations together (CIC_W_Port); the equation is not checked either*)
    val w =
      (case map (Option.map #ty o Symtab.lookup tab) w_names of
        [SOME a, SOME b, SOME c, SOME d] => [CW (a, b, c, d)]
      | _ => []);
    val cands0 = map_filter cand consts;
    val skipped =
      (if null acc then [] else [List.last acc_names]) @
      (if null quot then [] else [List.last quot_names]) @
      (if null w then [] else [List.last w_names]);
    val cands =
      acc @ quot @ pempty @ w @ filter_out (fn c => member (op =) skipped (cand_name c)) cands0;
    val rules =
      maps (fn CThm (name, _, ty, _, _) =>
          if String.isPrefix iota_prefix name then rule_of name ty else []
        | _ => []) cands0;
    fun siblings R =
      map_filter (fn CRule (R', _, _, _, E, _) => if R' = R then SOME E else NONE | _ => NONE) rules;
    (*definitions recorded with their bodies (CLit): those whose value, under its lambdas and
      lets, is a projection, as projection functions are, a parameter (inferInstance, id: what
      instances are often wrapped in), or the application of a constant: a
      constructor of a structure, as instances are, or another instance or definition, which a
      chain of projections is followed into (s_res)*)
    fun body \<^Const_>\<open>Lam for _ b\<close> = body b
      | body \<^Const_>\<open>LetE for _ _ b _\<close> = body b
      | body t = t;
    fun head \<^Const_>\<open>App for f _\<close> = head f
      | head \<^Const_>\<open>expr.Const for \<^Const_>\<open>Name for l\<close> _\<close> = try HOLogic.dest_literal l
      | head _ = NONE;
    fun recorded v =
      (case body v of
        \<^Const_>\<open>Proj for _ _ _\<close> => true
      | \<^Const_>\<open>BVar for _\<close> => true
      | t => is_some (head t));
    val lits =
      map_filter (fn CDef (name, _, _, v, SOME _) => if recorded v then SOME (CLit name) else NONE
        | _ => NONE) cands;
  in
    cands @ lits @
      map (fn CRule (R, n, c, np, E, _) => CRule (R, n, c, np, E, siblings R) | x => x) rules
  end;


(*The names that the terms of a candidate mention, from what the reader found for the constants
  they come from (Lean_Exec.const: refs, by constant): the type of the constant, or of Impl.c for
  a constant that is only there as an implementation; the value of Impl.c if there is one; for a
  theorem taken without its proof, the type alone.*)
type refs = (string list * string list lazy) Symtab.table;

fun refs_of (consts: Lean_Exec.const list) : refs =
  Symtab.make (map (fn {name, refs, ...} => (name, refs)) consts);

fun cand_term_refs (refs: refs) c =
  let
    fun get n = Symtab.lookup refs n;
    fun ty_of n =
      (case get n of
        SOME (t, _) => t
      | NONE => (case get ("Impl." ^ n) of SOME (t, _) => t | NONE => []));
    fun val_of n =
      (case get ("Impl." ^ n) of
        SOME (_, v) => Lazy.force v
      | NONE => (case get n of SOME (_, v) => Lazy.force v | NONE => []));
    val names =
      (case c of
        CDef (n, _, _, _, _) => ty_of n @ val_of n
      | CThm (n, _, _, _, _) => ty_of n @ val_of n
      | CStmt (n, _, _) => ty_of n
      | CAx (n, _, _) => ty_of n
      | CStruct (n, ctor, _, _, _, _, _) => ty_of n @ ty_of ctor
      | CAcc _ => maps ty_of acc_names
      | CQuot _ => maps ty_of quot_names
      | CPEmpty _ => maps ty_of pempty_names
      | CW _ => maps ty_of w_names
      | _ => []);
  in Symtab.keys (fold (Symtab.insert_set o unimpl) names Symtab.empty) end;

fun cand_refs refs c = cand_term_refs refs c @ cand_extra c;

(* order *)

(*The candidates in an order in which each comes after the candidates it refers to, as far as
  that is possible; otherwise as given. The export lists declarations by dependency, but an
  implementation may use what the constant it stands in for does not. A declaration that refers
  to a recursor also comes after the rules of that recursor, which its check may compute with
  (the encoding of a nested type by the recursor of its container, ImplGen.implFamily); not the
  equations themselves and the rules, which would wait for each other within a group. The rules
  of a recursor come after every equation of its group (the recursors that equations mention
  together): checked after the rules, an equation of the group no longer sees through them.*)
fun sort_cands refs cands =
  let
    val tab = Symtab.make (maps (fn c => map (rpair c) (cand_names c)) cands);
    val rules_of =
      fold (fn CRule (R, _, _, _, E, _) => Symtab.cons_list (R, "rule:" ^ E) | _ => I) cands
        Symtab.empty;
    fun names_of c = cand_term_refs refs c;
    (*the equations of a group of recursors (those that equations mention together): they are
      checked before the rules of any of them, since with the rules a recursor computes by them
      and is no longer unfolded*)
    val iotas = filter (fn c => String.isPrefix iota_prefix (cand_name c)) cands;
    fun recs_in c = filter (Symtab.defined rules_of) (names_of c);
    fun find reps R = (case Symtab.lookup reps R of SOME R' => if R' = R then R else find reps R' | NONE => R);
    val reps =
      fold (fn c => fn reps =>
          (case recs_in c of
            [] => reps
          | R :: Rs =>
              fold (fn R' => fn reps =>
                let val (a, b) = (find reps R', find reps R)
                in if a = b then reps else Symtab.update (a, b) reps end) Rs
                (Symtab.default (R, R) reps))) iotas Symtab.empty;
    val eqs_of =
      fold (fn c =>
          (case recs_in c of
            [] => I
          | R :: _ => Symtab.cons_list (find reps R, cand_name c))) iotas Symtab.empty;
    fun visit c (seen, acc) =
      if Symtab.defined seen (cand_name c) then (seen, acc)
      else
        let
          val names = names_of c;
          val rules =
            if is_early c then [] else maps (Symtab.lookup_list rules_of) names;
          val eqs =
            (case c of CRule (R, _, _, _, _, _) => Symtab.lookup_list eqs_of (find reps R) | _ => []);
          val deps = names @ cand_extra c @ rules @ eqs;
          val (seen', acc') =
            fold (fn d => (case Symtab.lookup tab d of SOME c' => visit c' | NONE => I)) deps
              (Symtab.insert_set (cand_name c) seen, acc);
        in (seen', c :: acc') end;
  in rev (#2 (fold visit cands (Symtab.empty, []))) end;


(* terms *)

val nameT = \<^typ>\<open>name\<close>;
val natT = HOLogic.natT;
val tmT = \<^typ>\<open>tm\<close>;
val entryT = \<^typ>\<open>entry\<close>;
val litT = \<^typ>\<open>String.literal\<close>;
val intT = \<^typ>\<open>integer\<close>;
val wlevelT = \<^typ>\<open>wlevel\<close>;
val wexprT = \<^typ>\<open>wexpr\<close>;
val wentryT = \<^typ>\<open>wentry\<close>;

fun mk_option T NONE = \<^Const>\<open>None T\<close>
  | mk_option T (SOME t) = \<^Const>\<open>Some T for t\<close>;

fun lit_of_name c =
  (case Lean_Exec.mk_name c of
    _ $ l => l
  | t => raise TERM ("lit_of_name", [t]));

(*a name of the export, without Impl.*)
fun name_of_lit l = unimpl (HOLogic.dest_literal l);

(*expressions with the names of implementations replaced*)
fun rename (t as \<^Const_>\<open>Name for l\<close>) =
      (case try HOLogic.dest_literal l of
        SOME c => if is_impl c then Lean_Exec.mk_name (unimpl c) else t
      | NONE => t)
  | rename (f $ x) = rename f $ rename x
  | rename t = t;

fun tm e = \<^Const>\<open>the_tm for \<open>rename e\<close>\<close>;
fun names ps = HOLogic.mk_list nameT (map Lean_Exec.mk_name ps);
val nat = HOLogic.mk_number natT;

fun entry_tm (CDef (c, ps, ty, v, h)) =
      \<^Const>\<open>EItem for \<^Const>\<open>Def for
        \<open>HOLogic.mk_tuple [Lean_Exec.mk_name c, names ps, tm ty, tm v,
          mk_option natT (Option.map nat h)]\<close>\<close>\<close>
  | entry_tm (CStruct (c, ctor, ps, ty, cty, np, nf)) =
      \<^Const>\<open>EItem for \<^Const>\<open>Struct for
        \<open>HOLogic.mk_tuple [Lean_Exec.mk_name c, Lean_Exec.mk_name ctor, names ps, tm ty, tm cty,
          nat np, nat nf]\<close>\<close>\<close>
  | entry_tm (CThm (c, ps, ty, _, _)) =
      \<^Const>\<open>EThm for \<open>HOLogic.mk_tuple [Lean_Exec.mk_name c, names ps, tm ty]\<close>\<close>
  | entry_tm (CStmt (c, ps, ty)) =
      \<^Const>\<open>EThm for \<open>HOLogic.mk_tuple [Lean_Exec.mk_name c, names ps, tm ty]\<close>\<close>
  | entry_tm (CRule (R, n, c, np, E, _)) =
      \<^Const>\<open>ERule for \<open>Lean_Exec.mk_name R\<close> \<open>nat n\<close> \<open>Lean_Exec.mk_name c\<close> \<open>nat np\<close>
        \<open>Lean_Exec.mk_name E\<close>\<close>
  | entry_tm (CLit D) = \<^Const>\<open>EItem for \<^Const>\<open>LitDef for \<open>Lean_Exec.mk_name D\<close>\<close>\<close>
  | entry_tm c = error ("Lean_Module: not for a batch: " ^ cand_name c);

fun proof_tm (CThm (_, _, _, v, _)) = SOME (tm (Lazy.force v))
  | proof_tm _ = NONE;

(*the same in the types of CIC_Wire*)
fun wint n = HOLogic.mk_number intT (snd (HOLogic.dest_number n));
val int = HOLogic.mk_number intT;
fun wname l = lit_of_name (name_of_lit l);

fun wlevel t =
  (case t of
    \<^Const_>\<open>level.Zero\<close> => \<^Const>\<open>WZero\<close>
  | \<^Const_>\<open>level.Succ for l\<close> => \<^Const>\<open>WSucc for \<open>wlevel l\<close>\<close>
  | \<^Const_>\<open>level.Max for a b\<close> => \<^Const>\<open>WMax for \<open>wlevel a\<close> \<open>wlevel b\<close>\<close>
  | \<^Const_>\<open>level.IMax for a b\<close> => \<^Const>\<open>WIMax for \<open>wlevel a\<close> \<open>wlevel b\<close>\<close>
  | \<^Const_>\<open>level.Param for \<^Const_>\<open>Name for l\<close>\<close> => \<^Const>\<open>WParam for l\<close>
  | _ => raise TERM ("wlevel", [t]));

fun wexpr t =
  (case t of
    \<^Const_>\<open>BVar for n\<close> => \<^Const>\<open>WBVar for \<open>wint n\<close>\<close>
  | \<^Const_>\<open>FVar for n\<close> => \<^Const>\<open>WFVar for \<open>wint n\<close>\<close>
  | \<^Const_>\<open>Sort for l\<close> => \<^Const>\<open>WSort for \<open>wlevel l\<close>\<close>
  | \<^Const_>\<open>expr.Const for \<^Const_>\<open>Name for l\<close> us\<close> =>
      \<^Const>\<open>WConst for \<open>wname l\<close> \<open>HOLogic.mk_list wlevelT (map wlevel (HOLogic.dest_list us))\<close>\<close>
  | \<^Const_>\<open>App for f a\<close> => \<^Const>\<open>WApp for \<open>wexpr f\<close> \<open>wexpr a\<close>\<close>
  | \<^Const_>\<open>Lam for A b\<close> => \<^Const>\<open>WLam for \<open>wexpr A\<close> \<open>wexpr b\<close>\<close>
  | \<^Const_>\<open>ForallE for A b\<close> => \<^Const>\<open>WForallE for \<open>wexpr A\<close> \<open>wexpr b\<close>\<close>
  | \<^Const_>\<open>LetE for A v b nd\<close> => \<^Const>\<open>WLetE for \<open>wexpr A\<close> \<open>wexpr v\<close> \<open>wexpr b\<close> nd\<close>
  | \<^Const_>\<open>Lit for \<^Const_>\<open>literal.Nat for n\<close>\<close> => \<^Const>\<open>WLit for \<^Const>\<open>WNat for \<open>wint n\<close>\<close>\<close>
  | \<^Const_>\<open>Lit for \<^Const_>\<open>literal.String for s\<close>\<close> =>
      \<^Const>\<open>WLit for \<^Const>\<open>WStr for
        \<open>HOLogic.mk_list intT (map (int o Char.ord) (String.explode (HOLogic.dest_string s)))\<close>\<close>\<close>
  | \<^Const_>\<open>Proj for \<^Const_>\<open>Name for l\<close> n e\<close> =>
      \<^Const>\<open>WProj for \<open>wname l\<close> \<open>wint n\<close> \<open>wexpr e\<close>\<close>
  | _ => raise TERM ("wexpr", [t]));

fun lits ps = HOLogic.mk_list litT (map lit_of_name ps);

fun wire_tm (CDef (c, ps, ty, v, h)) =
      \<^Const>\<open>WDef for \<open>lit_of_name c\<close> \<open>lits ps\<close> \<open>wexpr ty\<close> \<open>wexpr v\<close>
        \<open>mk_option intT (Option.map int h)\<close>\<close>
  | wire_tm (CStruct (c, ctor, ps, ty, cty, np, nf)) =
      \<^Const>\<open>WStruct for \<open>lit_of_name c\<close> \<open>lit_of_name ctor\<close> \<open>lits ps\<close> \<open>wexpr ty\<close> \<open>wexpr cty\<close>
        \<open>int np\<close> \<open>int nf\<close>\<close>
  | wire_tm (CThm (c, ps, ty, _, _)) =
      \<^Const>\<open>WThm for \<open>lit_of_name c\<close> \<open>lits ps\<close> \<open>wexpr ty\<close>\<close>
  | wire_tm (CStmt (c, ps, ty)) =
      \<^Const>\<open>WThm for \<open>lit_of_name c\<close> \<open>lits ps\<close> \<open>wexpr ty\<close>\<close>
  | wire_tm (CRule (R, n, c, np, E, _)) =
      \<^Const>\<open>WRule for \<open>lit_of_name R\<close> \<open>int n\<close> \<open>lit_of_name c\<close> \<open>int np\<close> \<open>lit_of_name E\<close>\<close>
  | wire_tm (CLit D) = \<^Const>\<open>WLitDef for \<open>lit_of_name D\<close>\<close>
  | wire_tm c = error ("Lean_Module: not for a batch: " ^ cand_name c);

(*the same as ML values (Lean_Wire), for the table of Lean_Blob: case by case as wexpr and
  wire_tm, so that the value is the one that the term would give*)
val ml_lit = HOLogic.dest_literal;
fun ml_name c = ml_lit (lit_of_name c);
fun ml_wname l = ml_name (name_of_lit l);
fun ml_int n = snd (HOLogic.dest_number n);

fun ml_wlevel t =
  (case t of
    \<^Const_>\<open>level.Zero\<close> => Lean_Wire.WZero
  | \<^Const_>\<open>level.Succ for l\<close> => Lean_Wire.WSucc (ml_wlevel l)
  | \<^Const_>\<open>level.Max for a b\<close> => Lean_Wire.WMax (ml_wlevel a, ml_wlevel b)
  | \<^Const_>\<open>level.IMax for a b\<close> => Lean_Wire.WIMax (ml_wlevel a, ml_wlevel b)
  | \<^Const_>\<open>level.Param for \<^Const_>\<open>Name for l\<close>\<close> => Lean_Wire.WParam (ml_lit l)
  | _ => raise TERM ("ml_wlevel", [t]));

(*A term read from a module file shares its subterms (Lean_Exec.expr_of). Each subterm is
  converted once, and its value shared. A subterm that was seen is found by pointer equality, in a
  table by a hash of its top levels. One that was not is given by its kind and the numbers of the
  wire terms of its parts (and what else it has: a name, a number): another term with these is
  the same term, so that no terms are compared, and every node of the graph costs the same.
  Before, a term not found by pointer was compared with every term of its bucket, and the terms
  of a large value share their top levels: two minutes for a proof of 292,000 nodes.*)
local
  fun thash d t =
    if d = 0 then 0
    else
      (case t of
        f $ x => (thash (d - 1) f * 31 + thash (d - 1) x * 17 + 11) mod 1000003
      | Const (c, _) => (size c * 7 + (if c = "" then 0 else Char.ord (String.sub (c, size c - 1)))) mod 1000003
      | Free (x, _) => size x + 3
      | _ => 5);
  (*the kind of an expression, its parts that are expressions, and the rest of it*)
  fun parts t =
    (case t of
      \<^Const_>\<open>App for f a\<close> => (1, [f, a], [])
    | \<^Const_>\<open>Lam for A b\<close> => (2, [A, b], [])
    | \<^Const_>\<open>ForallE for A b\<close> => (3, [A, b], [])
    | \<^Const_>\<open>LetE for A v b nd\<close> => (4, [A, v, b], [nd])
    | \<^Const_>\<open>Proj for n k e\<close> => (5, [e], [n, k])
    | _ => (0, [], [t]));
in
fun share_conv conv =
  let
    val seen = Unsynchronized.ref Inttab.empty;
    val made = Unsynchronized.ref Inttab.empty;
    val count = Unsynchronized.ref 0;
    fun memo t = #1 (go t)
    and go t =
      let val h = thash 6 t in
        (case find_first (fn (t', _) => pointer_eq (t, t')) (Inttab.lookup_list (! seen) h) of
          SOME (_, r) => r
        | NONE =>
            let
              val (tag, ts, rest) = parts t;
              val key = (tag, map (#2 o go) ts, rest);
              val hk =
                fold (fn i => fn x => (x * 31 + i) mod 1000003) (#2 key)
                  (fold (fn a => fn x => (x * 17 + thash 8 a) mod 1000003) rest tag);
              val r =
                (case find_first (fn (key', _) => key' = key) (Inttab.lookup_list (! made) hk) of
                  SOME (_, r) => r
                | NONE =>
                    let
                      val w = conv memo t;
                      val n = (count := ! count + 1; ! count);
                    in made := Inttab.cons_list (hk, (key, (w, n))) (! made); (w, n) end);
            in seen := Inttab.cons_list (h, (t, r)) (! seen); r end)
      end;
  in memo end;
end;

fun ml_wexpr_step ml_wexpr t =
  (case t of
    \<^Const_>\<open>BVar for n\<close> => Lean_Wire.WBVar (ml_int n)
  | \<^Const_>\<open>FVar for n\<close> => Lean_Wire.WFVar (ml_int n)
  | \<^Const_>\<open>Sort for l\<close> => Lean_Wire.WSort (ml_wlevel l)
  | \<^Const_>\<open>expr.Const for \<^Const_>\<open>Name for l\<close> us\<close> =>
      Lean_Wire.WConst (ml_wname l, map ml_wlevel (HOLogic.dest_list us))
  | \<^Const_>\<open>App for f a\<close> => Lean_Wire.WApp (ml_wexpr f, ml_wexpr a)
  | \<^Const_>\<open>Lam for A b\<close> => Lean_Wire.WLam (ml_wexpr A, ml_wexpr b)
  | \<^Const_>\<open>ForallE for A b\<close> => Lean_Wire.WForallE (ml_wexpr A, ml_wexpr b)
  | \<^Const_>\<open>LetE for A v b nd\<close> =>
      Lean_Wire.WLetE (ml_wexpr A, ml_wexpr v, ml_wexpr b, nd = \<^Const>\<open>True\<close>)
  | \<^Const_>\<open>Lit for \<^Const_>\<open>literal.Nat for n\<close>\<close> => Lean_Wire.WLit (Lean_Wire.WNat (ml_int n))
  | \<^Const_>\<open>Lit for \<^Const_>\<open>literal.String for s\<close>\<close> =>
      Lean_Wire.WLit (Lean_Wire.WStr (map Char.ord (String.explode (HOLogic.dest_string s))))
  | \<^Const_>\<open>Proj for \<^Const_>\<open>Name for l\<close> n e\<close> =>
      Lean_Wire.WProj (ml_wname l, ml_int n, ml_wexpr e)
  | _ => raise TERM ("ml_wexpr", [t]));

fun ml_wexpr t = share_conv ml_wexpr_step t;

fun ml_wire (CDef (c, ps, ty, v, h)) =
      Lean_Wire.WDef (ml_name c, map ml_name ps, ml_wexpr ty, ml_wexpr v, h)
  | ml_wire (CStruct (c, ctor, ps, ty, cty, np, nf)) =
      Lean_Wire.WStruct (ml_name c, ml_name ctor, map ml_name ps, ml_wexpr ty, ml_wexpr cty, np, nf)
  | ml_wire (CThm (c, ps, ty, _, _)) = Lean_Wire.WThm (ml_name c, map ml_name ps, ml_wexpr ty)
  | ml_wire (CStmt (c, ps, ty)) = Lean_Wire.WThm (ml_name c, map ml_name ps, ml_wexpr ty)
  | ml_wire (CRule (R, n, c, np, E, _)) = Lean_Wire.WRule (ml_name R, n, ml_name c, np, ml_name E)
  | ml_wire (CLit D) = Lean_Wire.WLitDef (ml_name D)
  | ml_wire c = error ("Lean_Module: not for a batch: " ^ cand_name c);

(*An expression as the module file has it (Lean_Exec.rexp): each node is converted once, found by
  its number in the file. A proof of 292,000 nodes took two minutes through its HOL term and
  share_conv, whose table by a hash of the top levels compared the terms of a bucket.*)
fun ml_wexpr_r root =
  let
    val tab = Unsynchronized.ref Inttab.empty;
    fun go (Lean_Exec.RE (i, node)) =
      (case Inttab.lookup (! tab) i of
        SOME w => w
      | NONE =>
          let
            val w =
              (case node of
                Lean_Exec.RBVar k => Lean_Wire.WBVar k
              | Lean_Exec.RSort l => Lean_Wire.WSort (ml_wlevel l)
              | Lean_Exec.RConst (l, us) => Lean_Wire.WConst (ml_wname l, map ml_wlevel us)
              | Lean_Exec.RApp (f, a) => Lean_Wire.WApp (go f, go a)
              | Lean_Exec.RLam (A, b) => Lean_Wire.WLam (go A, go b)
              | Lean_Exec.RPi (A, b) => Lean_Wire.WForallE (go A, go b)
              | Lean_Exec.RLet (A, v, b, nd) => Lean_Wire.WLetE (go A, go v, go b, nd)
              | Lean_Exec.RNat n => Lean_Wire.WLit (Lean_Wire.WNat n)
              | Lean_Exec.RStr str =>
                  Lean_Wire.WLit (Lean_Wire.WStr (map Char.ord
                    (String.explode (HOLogic.dest_string (HOLogic.mk_string str)))))
              | Lean_Exec.RProj (l, k, e) => Lean_Wire.WProj (ml_wname l, k, go e));
          in tab := Inttab.update (i, w) (! tab); w end);
  in go root end;

fun ml_proof (CThm (_, _, _, _, SOME r)) = SOME (ml_wexpr_r (r ()))
  | ml_proof (CThm (_, _, _, v, NONE)) = SOME (ml_wexpr (Lazy.force v))
  | ml_proof _ = NONE;

(*the checks under paced that a heap past their limit interrupts: checked once a second, the live
  heap after a full collection when the heap seems past a limit; the one whose current step has run
  longest goes (of those that have run lean_heap_min_seconds), and no other until it has stopped*)
exception HEAP_LIMIT of int;
structure Heap_Guard =
struct
  type entry =
    {thread: Isabelle_Thread.T, step: Time.time Synchronized.var, hit: bool Synchronized.var,
      limit: int, min: Time.time};
  val state = Synchronized.var "Lean_Module.Heap_Guard" (false, Inttab.empty : entry Inttab.table);
  (*no other check is interrupted until the one interrupted last has stopped (rearm): what it
    held is then garbage, and the next full collection tells what the others hold*)
  val armed = Synchronized.var "Lean_Module.Heap_Guard.armed" true;
  fun rearm () = Synchronized.change armed (K true);
  fun used () =
    let val s = PolyML.Statistics.getLocalStats ()
    in (#sizeHeap s - #sizeHeapFreeLastGC s) div (1024 * 1024) end;   (*MB*)
  fun sleep t =
    ignore (Synchronized.timed_access (Synchronized.var "Lean_Module.Heap_Guard.sleep" ())
      (fn () => SOME (Time.now () + t)) (fn () => NONE));
  (*one thread, while there are checks to guard (not an Event_Timer event: those run under the
    timer's lock, and one that requests another deadlocks it)*)
  (*after a full collection: the live heap*)
  fun live () =
    let val s = PolyML.Statistics.getLocalStats ()
    in (#sizeHeap s - #sizeHeapFreeLastFullGC s) div (1024 * 1024) end;   (*MB*)
  fun over u tab =
    let val now = Time.now () in
      filter (fn (_, {limit, min, step, ...}: entry) =>
        limit > 0 andalso u > limit andalso Time.>= (now - Synchronized.value step, min)) (Inttab.dest tab)
    end;
  fun loop () =
    let
      (*the heap since the last collection also holds what an older generation no longer uses: only
        if it is past a limit, a full collection tells what is live*)
      val u0 = used ();
      val u =
        if Synchronized.value armed andalso not (null (over u0 (snd (Synchronized.value state))))
        then (ML_Heap.full_gc (); live ()) else u0;
      val next =
        Synchronized.change_result state (fn (_, tab) =>
          let
            val over = over u tab;
            fun older (a as (_, {step = s1, ...}: entry), b as (_, {step = s2, ...}: entry)) =
              if Time.< (Synchronized.value s2, Synchronized.value s1) then b else a;
            val tab' =
              (case over of
                e :: es =>
                  if Synchronized.value armed then
                    let val (id, {thread, hit, ...}) = fold (fn x => fn y => older (y, x)) es e in
                      Synchronized.change hit (K true);
                      Lean_Debug.snapshot thread "heap";
                      Isabelle_Thread.interrupt_thread thread;
                      Synchronized.change armed (K false);
                      Inttab.delete id tab
                    end
                  else tab
              | [] => tab);
            val go = not (Inttab.is_empty tab');
          in (go, (go, tab')) end);
    in
      if next then (sleep (Time.fromSeconds 1); loop ()) else ()
    end;
  fun register (e: entry) =
    let val id = serial () in
      Synchronized.change state (fn (running, tab) =>
        (if running then ()
         else ignore (Isabelle_Thread.fork (Isabelle_Thread.params "lean_heap_guard") (fn () =>
           (sleep (Time.fromSeconds 1); loop ())));
         (true, Inttab.update (id, e) tab)));
      id
    end;
  (*the thread goes on until it finds the table empty*)
  fun unregister id = Synchronized.change state (fn (running, tab) => (running, Inttab.delete_safe id tab));
end;

(*the checks on the side that are queued or running: the module waits before it queues another one
  while there are max of them (lean_side_queue; 0: no limit), so that what they hold, the
  environments and proofs of the modules they are for, stays within a few modules*)
val side_open = Synchronized.var "Lean_Module.side_open" 0;
fun side_enqueue max =
  if max <= 0 then Synchronized.change side_open (fn n => n + 1)
  else Synchronized.guarded_access side_open (fn n => if n < max then SOME ((), n + 1) else NONE);
fun side_dequeue () = Synchronized.change side_open (fn n => n - 1);

(*f () once fewer than max of the checks on the side run (lean_side_max; 0: at once)*)
val side_slots = Synchronized.var "Lean_Module.side_slots" 0;
fun with_side_slot max f =
  if max <= 0 then f ()
  else
    let
      val _ = Synchronized.guarded_access side_slots (fn n => if n < max then SOME ((), n + 1) else NONE);
      val res = Exn.capture f ();
      val _ = Synchronized.change side_slots (fn n => n - 1);
    in Exn.release res end;

(*f () with a time limit for each step: step k (from 0) gets limit k, starting when step k - 1
  answered (Lean_Progress.mark); Timeout.TIMEOUT if a step did not answer in time. As
  Timeout.apply, with the timer requested again at each answer. With heap > 0, HEAP_LIMIT if the
  ML heap went past that many MB while this was the oldest step of the checks under paced
  (Heap_Guard).*)
fun paced (heap, min) limit f =
  Thread_Attributes.with_attributes Thread_Attributes.no_interrupts (fn orig_atts =>
    let
      val self = Isabelle_Thread.self ();
      val start = Time.now ();
      val fired = Synchronized.var "Lean_Module.paced_fired" false;
      val hit = Synchronized.var "Lean_Module.paced_hit" false;
      val step = Synchronized.var "Lean_Module.paced_step" start;
      fun request k =
        Event_Timer.request {physical = true} (Time.now () + limit k)
          (fn () =>
            (Synchronized.change fired (K true); Lean_Debug.snapshot self "timeout";
             Isabelle_Thread.interrupt_thread self));
      val timer = Synchronized.var "Lean_Module.paced" (0, request 0);
      (*a timer that has gone off stays: its interrupt is on the way*)
      fun answered () =
        (Synchronized.change step (K (Time.now ()));
         Synchronized.change timer (fn (k, r) =>
          if Event_Timer.cancel r then (k + 1, request (k + 1)) else (k, r)));
      val id = Heap_Guard.register {thread = self, step = step, hit = hit, limit = heap, min = min};
      val result =
        Exn.capture_body (fn () =>
          Thread_Attributes.with_attributes orig_atts (fn _ => Lean_Progress.with_hook answered f));
      val stop = Time.now ();
      val _ = Heap_Guard.unregister id;
      val _ = if Synchronized.value hit then Heap_Guard.rearm () else ();
      val _ = Event_Timer.cancel (snd (Synchronized.value timer));
      val test = Isabelle_Thread.expose_interrupt_result ();
      val was_interrupt = Exn.is_interrupt_proper_exn result orelse Exn.is_interrupt_proper_exn test;
    in
      if Synchronized.value hit andalso was_interrupt then raise HEAP_LIMIT heap
      else if Synchronized.value fired andalso was_interrupt then raise Timeout.TIMEOUT (stop - start)
      else (Exn.release test; Exn.release result)
    end);


(* a batch *)

type state =
  {chain: chain, count: int, kept: int, left: string list, lthy: local_theory};

(*lean_fast_forward: what a run before certified, and how to record what this one certifies*)
type ff =
  {verified: string -> bool, add: string list -> unit, fail: string list -> unit,
   side: (string -> Lean_Wire.wexpr option) option};

(*progress, to the file given by lean_module_log: the file with the line added, written to a
  file beside it that then replaces it, so that a session that runs out of store while writing
  leaves the log as it was. (Not File.append: on Windows, Poly/ML's BinIO.openAppend truncates
  the file. Not the lines kept in a variable either, which kept them all in the heap of every
  session of a chain.)*)
val log_lock = Synchronized.var "Lean_Module.log" ();
(*the file p with the given text: written to a file beside it that then replaces it. On Windows
  the replacement is refused while another program has the file open (a virus scanner, the
  search index); then the file is written directly, at once (waiting for the other program made
  every module of a chain take seconds). A log or a record that cannot be written is not an
  error of the module.*)
fun replace_file p text =
  let
    val tmp = Path.ext "tmp" p;
    fun rename () =
      OS.FileSys.rename {old = File.platform_path tmp, new = File.platform_path p}
        handle OS.SysErr _ => File.write p text;
  in
    (case Exn.result (fn () => (File.write tmp text; rename ())) () of
      Exn.Exn exn => if Exn.is_interrupt exn then Exn.reraise exn else ()
    | Exn.Res () => ())
  end;
(*One file per session (<log>.<session>.log beside the file given by lean_module_log), from the
  lines of the session, which the session's process keeps: written anew for each line, but small,
  and nothing read back (Poly/ML has no append on Windows: BinIO.openAppend and TextIO.openAppend
  truncate the file; a single file for a whole chain made every line read and write megabytes).*)
(*The file is written at most every two seconds, and at the end of each module (log_flush): a
  session that dies loses at most the last two seconds of it.*)
val log_state =
  Synchronized.var "Lean_Module.log_lines" ("", []: string list, Time.zeroTime, NONE: Path.T option);
fun log_write (session, lines, _, SOME p) =
      (replace_file p (implode (map (suffix "\n") (rev lines))); (session, lines, Time.now (), SOME p))
  | log_write st = st;
fun log ctxt line =
  if Config.get ctxt log_file = "" then ()
  else
    let
      val session = Long_Name.qualifier (Context.theory_long_name (Proof_Context.theory_of ctxt));
      val (root, ext) = Path.split_ext (Path.explode (Config.get ctxt log_file));
      val p = Path.ext (if ext = "" then "log" else ext) (Path.ext session root);
    in
      Synchronized.change log_state (fn (s, lines, written, _) =>
        let
          val st = if s = session then (session, line :: lines, written, SOME p)
            else (session, [line], Time.zeroTime, SOME p);
        in
          if Time.now () - #3 st >= Time.fromSeconds 2 then log_write st else st
        end)
    end;
fun log_flush () = Synchronized.change log_state log_write;

val reinit = Local_Theory.exit_global #> Named_Target.theory_init;

(*the names that the terms of a candidate refer to*)

(*Without proofs: theorems as statements, and only what can be referred to from outside, that
  is the candidates with public names and what their terms (now without proofs) refer to.*)
fun internal c =
  exists (fn s => String.isPrefix "_" s orelse String.isPrefix "match_" s) (space_explode "." c);

val no_proofs = map (fn CThm (c, ps, ty, _, _) => CStmt (c, ps, ty) | c => c);

(*With keep_all (lean_keep_all), every candidate is kept, internal ones too: for what other
  declarations are checked on top of (lean/ConeExport.lean).*)
fun statements refs keep_all cands =
  let
    val cands' = no_proofs cands;
    val tab = Symtab.make (maps (fn c => map (rpair c) (cand_names c)) cands');
    fun visit c seen =
      if Symtab.defined seen (cand_name c) then seen
      else
        fold (fn d => (case Symtab.lookup tab d of SOME c' => visit c' | NONE => I))
          (cand_refs refs c) (Symtab.insert_set (cand_name c) seen);
    fun root (CLit _) = false
      | root c = not (internal (cand_name c));
    val seen = fold (fn c => if root c then visit c else I) cands' Symtab.empty;
  in if keep_all then cands' else filter (Symtab.defined seen o cand_name) cands' end;

fun elapsed start = Time.toString (#elapsed (Timing.result start)) ^ "s";

(* compiled environments *)

val wenvT = \<^typ>\<open>venv\<close>;
fun wexts i W ws = \<^Const>\<open>vexts for W i ws\<close>;
(*the number of the next entry of the base in "veq V i E"*)
fun veq_id weq =
  (case HOLogic.dest_Trueprop (Thm.concl_of weq) of
    \<^Const_>\<open>veq for _ i _\<close> => i
  | t => raise TERM ("veq_id", [t]));
(*the number of the next entry as a numeral*)
fun norm_veq ctxt =
  Conv.fconv_rule (HOLogic.Trueprop_conv (Conv.fun_conv (Conv.arg_conv (Simplifier.rewrite ctxt))));

(*trusted (lean_trust): without the checks of a definition (Global_Theory.add_def_unchecked)*)
fun add_defs thy0 ds thy =
  let
    val thy1 = Sign.add_consts (map (fn (b, T, _) => (b, T, NoSyn)) ds) thy;
    val add = if Config.get_global thy trust then Global_Theory.add_def_unchecked else Global_Theory.add_def;
  in
    thy1 |> fold_map (fn (b, T, rhs) =>
      add (Thm.def_binding b, Logic.mk_equals (Const (Sign.full_name thy0 b, T), rhs))) ds
  end;

(*constants that are compiled once into the ML structure sname; the main ones are given, the
  others are what they are defined from*)
fun compile sname main ds thy =
  let
    val thy0 = thy;
    val (eqs, thy1) = add_defs thy0 ds thy;
    val cs = map (fn (b, _, _) => Sign.full_name thy0 b) ds;
    val thy2 =
      thy1
      |> Code.declare_default_eqns_global (map (rpair true) eqs)
      |> Code_Runtime.code_reflect [] (map (Sign.full_name thy0) main) sname NONE
      |> fold Code.declare_unimplemented_global cs;
  in (eqs, thy2) end;

(*Trusted (lean_trust), the constants of the links are not compiled one module at a time: they are
  defined, with their definitions as code equations, and wait here; whatever evaluates on the
  environment first compiles all that wait, into one structure (flush), as compile would have.*)
structure Pending_Compile = Theory_Data
(
  type T = string list;   (*full names, the latest first*)
  val empty = [];
  val merge = Library.merge (op =);
);

fun defer ds thy =
  let
    val thy0 = thy;
    val (eqs, thy1) = add_defs thy0 ds thy;
    val cs = map (fn (b, _, _) => Sign.full_name thy0 b) ds;
  in
    (eqs, thy1
      |> Code.declare_default_eqns_global (map (rpair true) eqs)
      |> Pending_Compile.map (fn ps => rev cs @ ps))
  end;

fun flush thy =
  (case Pending_Compile.get thy of
    [] => thy
  | ps =>
      thy
      |> Code_Runtime.code_reflect [] (rev ps) ("Lean_Module_Flush_" ^ serial_string ()) NONE
      |> fold Code.declare_unimplemented_global ps
      |> Pending_Compile.put []);

(*the code equations of environments, from "veq V i E"*)
fun env_code weqs =
  Code.declare_eqns_global (map (fn th => (th RS @{thm veq_code}, true)) weqs);

(*the next base in a chain of them: from the fact weq of the base before, for the entries ws,
  with the definitions of the new base, of the entries and of the new environment, which are
  folded in this order (a later one is stated with the constants of the earlier ones)*)
fun fold_defs ctxt defs th = fold (fn d => Local_Defs.fold ctxt [d]) defs th;

(*a link whose environment is not made of entries of a batch: its base wrhs is compiled, and
  rule (an instance of a fact like wenv_exts) with the definitions gives the fact for it*)
fun wlink sname b wrhs rule defs lthy =
  let
    val thy0 = Proof_Context.theory_of lthy;
    val wenv' = Const (Sign.full_name thy0 b, wenvT);
    val (eqs, lthy1) =
      lthy |> Local_Theory.background_theory_result (compile sname [b] [(b, wenvT, wrhs)]) ||> reinit;
    val weq' =
      norm_veq lthy1 (fold_defs lthy1 (map (Thm.transfer' lthy1) (eqs @ defs)) (Thm.transfer' lthy1 rule));
    val lthy2 = lthy1 |> Local_Theory.background_theory (env_code [weq']) |> reinit;
  in (wenv', Thm.transfer' lthy2 weq', lthy2) end;

(*A run of batches, as the next links of the chain; see above.*)
(*The candidates of a batch that the search kept but that do not check in the environment of
  what was kept before them. The search takes the environment with all candidates of the
  batches before; whatever refers by name to a candidate that is left out is left out as well
  (settle), but some effects are not by name: a rule changes how its constant computes.*)
exception Recheck of string list;
(*a batch whose certification did not finish in time (lean_certify_seconds)*)
exception Slow of string;

(*The certifications that run as futures (lean_certify_futures), by module, the latest first,
  each with what it certifies. A new one waits for the one that many places before it, so that
  at most that many run at once, without a worker thread waiting.*)
structure Certify_Futures =
struct

val tab = Synchronized.var "Lean_Module.Certify_Futures"
  (Symtab.empty: (string * thm future) list Symtab.table);

(*keep: all of them, to be joined (lean_certify_wait); otherwise only the ones a new one may
  wait for*)
fun fork key keep limit what e =
  let
    val prev = the_default [] (Symtab.lookup (Synchronized.value tab) key);
    (*limit <= 0: no limit here; Isabelle's pool of worker threads takes what is ready*)
    val deps =
      if limit <= 0 then []
      else
        (case drop (limit - 1) prev of
          (_, f) :: _ => [Future.task_of f]
        | [] => []);
    val fut =
      singleton (Future.forks {name = "lean_certify", group = NONE, deps = deps, pri = 0,
        interrupts = true}) e;
    val _ =
      Synchronized.change tab (Symtab.map_default (key, []) (fn l =>
        let val l' = (what, fut) :: l in if keep then l' else take (Int.max (1, limit)) l' end));
  in fut end;

fun take key =
  Synchronized.change_result tab (fn t =>
    (rev (the_default [] (Symtab.lookup t key)), Symtab.delete_safe key t));

(*waits for all of a module; what failed, with its message*)
fun join key =
  let
    val fs = take key;
    val rs = Future.join_results (map snd fs);
  in
    map_filter (fn ((what, _), Exn.Exn exn) =>
        if Exn.is_interrupt exn then Exn.reraise exn
        else SOME (what ^ ": " ^ (case exn of ERROR msg => msg | _ => Runtime.exn_message exn))
      | _ => NONE) (fs ~~ rs)
  end;

fun cancel key = List.app (Future.cancel o snd) (take key);

end;

fun commit_batches name refs ({verified, add, fail, side}: ff) skip search seconds (batches: cand list list)
    ({chain = {env, model, inv, wenv, weq}, count, kept, left, lthy}: state) : state =
  let
    val n = length batches;
    val idx = map (fn k => count + k) (0 upto n - 1);
    fun nm i s = name ^ "_" ^ string_of_int i ^ "_" ^ s;
    val thy0 = Proof_Context.theory_of lthy;
    fun const i s T = Const (Sign.full_name thy0 (Binding.name (nm i s)), T);
    val entriesT = HOLogic.listT entryT;
    val wiresT = HOLogic.listT wentryT;
    val senvT = \<^typ>\<open>senv\<close>;
    val modelT = \<^typ>\<open>model\<close>;
    val add_defs = add_defs thy0;
    val i0 = veq_id weq;
    fun int_of t = snd (HOLogic.dest_number t);
    fun nat_t k = HOLogic.mk_number natT k;
    fun int_t k = HOLogic.mk_number intT k;
    fun at a = \<^Const>\<open>plus intT for i0 \<^Const>\<open>integer_of_nat for \<open>nat_t a\<close>\<close>\<close>;
    fun slice W a m =
      \<^Const>\<open>take wentryT for \<open>nat_t m\<close> \<^Const>\<open>drop wentryT for \<open>nat_t a\<close> W\<close>\<close>;
    fun entries_of w = \<^Const>\<open>map wentryT entryT for \<^Const>\<open>entry_of_w\<close> w\<close>;
    fun eval_prove ctxt t =
      Goal.prove ctxt [] [] (HOLogic.mk_Trueprop t) (fn {context = ctxt', ...} => Lean_Port.eval_tac ctxt' 1);
    fun simp_eq ctxt t u =
      Goal.prove ctxt [] [] (HOLogic.mk_Trueprop (HOLogic.mk_eq (t, u)))
        (fn {context = ctxt', ...} => simp_tac ctxt' 1);
    val run = name ^ "/" ^ serial_string ();   (*keys unique per run: a run may be repeated*)
    fun chop_groups _ [] = []
      | chop_groups m xs = take m xs :: chop_groups m (drop m xs);
    (*all of it certified by a run before (lean_fast_forward)*)
    fun all_verified cs = not (null cs) andalso forall (verified o cand_name) cs;

    (*1. the first pass: all candidates of the run, numbered from i0, in one environment with
      versions, compiled; every candidate is checked in the view up to it*)
    val start1 = Timing.start ();
    val allc = flat batches;
    val offsets = fst (fold_map (fn b => fn a => (a, a + length b)) batches 0);
    fun define_base tag wires_rhs lthy =
      let
        val wb = Binding.name (nm count (tag ^ "wires"));
        val vb = Binding.name (nm count (tag ^ "venv"));
        val W = const count (tag ^ "wires") wiresT;
        val V = const count (tag ^ "venv") wenvT;
        val defs = [(wb, wiresT, wires_rhs), (vb, wenvT, wexts i0 wenv W)];
        val sname = "Lean_Module_" ^ name ^ "_" ^ string_of_int count ^ tag;
        fun go thy =
          if Config.get_global thy trust then defer defs thy else compile sname [wb, vb] defs thy;
        val (eqs, lthy1) = lthy |> Local_Theory.background_theory_result go ||> reinit;
      in ((W, V, Thm.transfer' lthy1 (nth eqs 1)), lthy1) end;
    val wkey = run ^ "/wires";
    val _ = Lean_Blob.put_wires wkey (map ml_wire allc);
    val ((W1, V1, vdef1), lthy1) =
      define_base "r" \<^Const>\<open>wires_id for \<open>HOLogic.mk_literal wkey\<close>\<close> lthy;
    val _ =
      log lthy (string_of_int n ^ " batches from " ^ cand_name (hd (hd batches)) ^
        ": compiled (" ^ elapsed start1 ^ ")");

    (*2. which candidates check, each in the view up to it*)
    val start2 = Timing.start ();
    fun find (k, cands) =
      let
        val off = nth offsets k;
        fun eval_range a b seconds =
          let
            val sub = take (b - a) (drop a cands);
            val eval = Timeout.apply seconds (Code_Evaluation.dynamic_value_strict lthy1);
            fun run_eval () =
              if skip then
                eval \<^Const>\<open>accepted_seq_stmts_w for V1 i0 W1 \<open>int (off + a)\<close> \<open>int (off + b)\<close>\<close>
              else
                let val name = run ^ "/" ^ string_of_int k ^ "/" ^ string_of_int a ^ "-" ^ string_of_int b ^ "/proofs"
                in
                  Lean_Blob.with_wexprs name (map_filter ml_proof sub) (fn key =>
                    eval \<^Const>\<open>accepted_seq_w for V1 i0 W1 \<open>int (off + a)\<close> \<open>int (off + b)\<close>
                      \<^Const>\<open>wexprs_id for \<open>HOLogic.mk_literal key\<close>\<close>\<close>)
                end;
          in Lean_Progress.recording run_eval end;
        fun why exn =
          if (case exn of Timeout.TIMEOUT _ => true | _ => false) then ""
          else
            let val m = Runtime.exn_message exn
            in " (" ^ String.extract (m, Int.max (0, size m - 700), NONE) ^ ")" end;
        fun no_result start i exn =
          let val msg = "no result in " ^ elapsed start ^ ": " ^ cand_name (nth cands i) ^ why exn in
            log lthy ("  " ^ msg ^
              (if is_known_slow lthy (cand_name (nth cands i)) then " (known to be slow)" else ""));
            if Config.get lthy timeout_fails then error ("Lean module " ^ name ^ ": " ^ msg) else ();
            false
          end;
        fun range a b seconds =
          if a >= b then []
          else
            let val start = Timing.start () in
              (case eval_range a b seconds of
                (Exn.Res res, _) => map (fn \<^Const_>\<open>True\<close> => true | _ => false) (HOLogic.dest_list res)
              | (Exn.Exn exn, done) =>
                  if Exn.is_interrupt exn then Exn.reraise exn
                  else
                    let
                      val d = Int.min (length done, b - a - 1);
                      val i = a + d;
                      val decl = Time.fromSeconds (decl_limit lthy (cand_name (nth cands i)));
                      val alone =
                        if b - a = 1 andalso seconds >= decl then no_result start i exn
                        else
                          let val start' = Timing.start () in
                            (case eval_range i (i + 1) decl of
                              (Exn.Res res, _) => (case HOLogic.dest_list res of [\<^Const_>\<open>True\<close>] => true | _ => false)
                            | (Exn.Exn exn', _) =>
                                if Exn.is_interrupt exn' then Exn.reraise exn'
                                else no_result start' i exn')
                          end;
                    in take d done @ [alone] @ range (i + 1) b seconds end)
            end;
      in if all_verified cands then map (K true) cands else range 0 (length cands) seconds end;
    val found =
      if search then Par_List.map find (map_index I batches)
      else map (map (K true)) batches;
    val _ = if search then log lthy ("  searched (" ^ elapsed start2 ^ ")") else ();

    (*3. what refers to something that is left out is left out as well*)
    fun settle bad flagss =
      let
        val bad' =
          fold2 (fold2 (fn c => fn ok =>
            if ok then I else fold Symtab.insert_set (cand_names c))) batches flagss bad;
        val flagss' =
          map2 (map2 (fn c => fn ok =>
            ok andalso not (exists (Symtab.defined bad') (cand_refs refs c)))) batches flagss;
      in if flagss' = flagss then flagss else settle bad' flagss' end;
    val flagss = settle Symtab.empty found;
    val no = flat (map2 (fn cands => fn fl =>
      map_filter (fn (c, ok) => if ok then NONE else SOME (cand_name c)) (cands ~~ fl))
      batches flagss);

    (*the environment of what is kept: the one of the first pass, or one of the kept wires*)
    val start3 = Timing.start ();
    val ((W, V, vdef), lthy2) =
      if forall (forall I) flagss then ((W1, V1, vdef1), lthy1)
      else
        define_base "k"
          \<^Const>\<open>pick wentryT for
            \<open>HOLogic.mk_list HOLogic.boolT
              (map (fn true => \<^Const>\<open>True\<close> | false => \<^Const>\<open>False\<close>) (flat flagss))\<close> W1\<close> lthy1;
    val ms = map (length o filter I) flagss;
    val koffs = fst (fold_map (fn m => fn a => (a, a + m)) ms 0);
    val total = fold (curry op +) ms 0;
    val links =
      filter (fn (_, _, _, m) => m > 0)
        (map2 (fn (k, i) => fn (a, m) => (k, i, a, m)) (map_index I idx) (koffs ~~ ms));
  in
    if null links then
      (log lthy ("  0 of " ^ string_of_int (length allc) ^ " kept" ^
         (if null no then "" else "\n  left out: " ^ commas no));
       {chain = {env = env, model = model, inv = inv, wenv = wenv, weq = weq},
        count = count + n, kept = kept, left = rev no @ left, lthy = lthy2})
    else
    let
      (*The environment after the run is the view of its base up to the end, a term with code
        (senv_upto, VSenv); no constants are defined for the links or the environment. The
        model is the one chosen for the environment (SOME M. inv M env'): the chain carries
        only that there is one, so the terms of the models do not grow along the chain.*)
      val i_end = int_t (int_of i0 + total);
      val env' = \<^Const>\<open>senv_upto for V i_end\<close>;
      val model' =
        \<^Const>\<open>Eps modelT for \<open>Abs ("M", modelT, \<^Const>\<open>CIC_Model_Ext.inv for \<open>Bound 0\<close> env'\<close>)\<close>\<close>;
      val lthy3 = lthy2;
      val vdef = Thm.transfer' lthy3 vdef;
      val weq3 = Thm.transfer' lthy3 weq;

      (*4. each link checks, every entry in the view up to it; without proofs, apart from the
        proofs, and the oracle has it that there are proofs*)
      val ok_base = weq3 RS @{thm veq_def[THEN iffD1]};
      val venv_ok = ok_base RS @{thm conjunct1};
      val ids_ok = (ok_base RS @{thm conjunct2}) RS @{thm conjunct1};
      (*what the certification of a link gives*)
      fun ex_stmt a m =
        HOLogic.mk_Trueprop (HOLogic.mk_exists ("ps", HOLogic.listT tmT,
          \<^Const>\<open>ok_seq for V \<open>at a\<close> \<open>entries_of (slice W a m)\<close> \<open>Free ("ps", HOLogic.listT tmT)\<close>\<close>));
      (*what the chain certifies is recorded; with the checks on the side, the chain takes every
        link on the word of an oracle, and the side checks record*)
      fun add_chain names = if is_some side then () else add names;
      fun link_cands (k, _, _, _) =
        map_filter (fn (c, ok) => if ok then SOME c else NONE) (nth batches k ~~ nth flagss k);
      fun certify (link as (k, i, a, m)) =
        let
          val cands = link_cands link;
          val limit =
            Int.max (Config.get lthy3 certify_seconds,
              fold (fn c => fn n => n + decl_limit lthy3 (cand_name c)) cands 0);
          fun prove t =
            if Config.get lthy3 trust orelse is_some side then
              trust_oracle (Thm.cterm_of lthy3 (HOLogic.mk_Trueprop t))
            else
              (Timeout.apply (Time.fromSeconds limit) (fn () => eval_prove lthy3 t) ()
               handle Timeout.TIMEOUT _ =>
                raise Slow ("Lean_Module: the batch from " ^ cand_name (hd (nth batches k)) ^
                  " did not check within " ^ string_of_int limit ^ " s (lean_certify_seconds)"));
          val es = entries_of (slice W a m);
        in
          if all_verified cands then ff_oracle (Thm.cterm_of lthy3 (ex_stmt a m)) else
          (if skip then
            let
              val okw = prove \<^Const>\<open>ok_seq_stmts_w for V \<open>at a\<close> \<open>slice W a m\<close>\<close>;
              val _ = @{thm ok_seq_stmts_by_w} OF [okw];
            in
              skip_oracle (Thm.cterm_of lthy3 (ex_stmt a m))
            end
          else
            let
              val name = run ^ "/" ^ string_of_int i ^ "/kept/proofs";
              val okw =
                Lean_Blob.with_wexprs name (map_filter ml_proof cands) (fn key =>
                  prove \<^Const>\<open>ok_seq_w for V \<open>at a\<close> \<open>slice W a m\<close>
                    \<^Const>\<open>wexprs_id for \<open>HOLogic.mk_literal key\<close>\<close>\<close>);
            in (@{thm ok_seq_by_w} OF [okw]) RS @{thm ok_seq_ex_I} end)
          handle ERROR msg =>
            let
              (*which of them do not check there*)
              val t =
                if skip then \<^Const>\<open>accepted_seq_stmts_w for V i0 W \<open>int a\<close> \<open>int (a + m)\<close>\<close>
                else \<^Const>\<open>accepted_seq for V \<open>at a\<close> es \<open>HOLogic.mk_list tmT (map_filter proof_tm cands)\<close>\<close>;
              val flags =
                (case Exn.result (Timeout.apply seconds (Code_Evaluation.dynamic_value_strict lthy3)) t of
                  Exn.Res res => map (fn \<^Const_>\<open>True\<close> => true | _ => false) (HOLogic.dest_list res)
                | Exn.Exn exn =>
                    if Exn.is_interrupt exn then Exn.reraise exn else map (K false) cands);
              val bad = map_filter (fn (c, ok) => if ok then NONE else SOME (cand_name c)) (cands ~~ flags);
            in
              if null bad then
                error ("Lean_Module: the batch from " ^ cand_name (hd (nth batches k)) ^
                  " does not check in the views of the run\n" ^ msg)
              else raise Recheck bad
            end
        end;
      val start4 = Timing.start ();
      val futures = Config.get lthy3 certify_futures;
      (*Fast forward without a search: a batch that does not check, or not in time, is kept, its
        link on the word of the skip_proofs oracle, and what does not check in it (each
        declaration with its own time, as in a search) is recorded as failed. What builds on it
        is checked as usual, so that it holds if that is repaired.*)
      val keep_failed = Config.get lthy3 fast_forward andalso not search andalso not (Config.get lthy3 trust);
      fun certify_kept (link as (k, _, a, m)) =
        let
          val cands = link_cands link;
          fun kept bad =
            let
              val bad_set = Symtab.make_set bad;
              val ok = filter_out (Symtab.defined bad_set) (map cand_name cands);
            in
              log lthy3 ("  kept on the word of the oracle, as not checking: " ^ commas bad);
              fail bad;
              (skip_oracle (Thm.cterm_of lthy3 (ex_stmt a m)), ok)
            end;
        in
          if not keep_failed then (certify link, map cand_name cands)
          else
            (certify link, map cand_name cands)
              handle Recheck bad => kept bad
                | Slow _ =>
                    kept (map_filter (fn (c, true) => NONE | (c, false) => SOME (cand_name c))
                      (cands ~~ find (k, cands)))
        end;
      fun certify_future (link as (k, _, a, m)) =
        let
          val what = "the batch from " ^ cand_name (hd (nth batches k));
          fun e () =
            let val (th, ok) = certify_kept link
            in add_chain ok; th end
              handle Recheck bad => error ("declarations that do not check: " ^ commas bad)
                | Slow msg => error msg;
        in
          Thm.future
            (Certify_Futures.fork (Context.theory_long_name (Proof_Context.theory_of lthy3))
              (Config.get lthy3 certify_wait) futures (name ^ ", " ^ what) e)
            (Thm.cterm_of lthy3 (ex_stmt a m))
        end;
      val oks =
        if futures > 0 andalso not search andalso not (Config.get lthy3 trust) then
          map certify_future links
        else
        let
          val res = Par_List.map (Exn.result certify_kept) links;
          val _ =
            (case get_first (fn Exn.Exn (Slow msg) => SOME msg | _ => NONE) res of
              SOME msg => error msg
            | NONE => ());
          val bad = maps (fn Exn.Exn (Recheck bad) => bad | _ => []) res;
          val ths_ok = if null bad then map Exn.release res else raise Recheck bad;
          (*the whole run is certified: recorded (lean_fast_forward)*)
          val _ = add_chain (maps snd ths_ok);
        in map fst ths_ok end;
      (*lean_side_proofs: each link checked on the side, all of it (definitions, structures,
        rules, the statements and the proofs of theorems); only the result is recorded (.ok,
        .fail)*)
      fun side_check (link as (k, i, a, m)) =
        let
          val cands = link_cands link;
          (*the proofs as wire terms: converted when their range comes, kept for the ranges that
            a retry makes of it, and given up with the entries that are done*)
          val proof_cache = Unsynchronized.ref (Symtab.empty: Lean_Wire.wexpr Symtab.table);
          fun proof_of n =
            (case Symtab.lookup (! proof_cache) n of
              SOME w => SOME w
            | NONE =>
                (case the side n of
                  SOME w => (proof_cache := Symtab.update (n, w) (! proof_cache); SOME w)
                | NONE => NONE));
        in
          if all_verified cands then ()
          else
            let
              val what = name ^ ": " ^ string_of_int (length cands) ^ " from " ^ cand_name (hd cands);
              val side_start = Timing.start ();
              fun heap () = " (heap " ^ string_of_int (Heap_Guard.used ()) ^ " MB)";
              val _ = log lthy3 ("  on the side, started: " ^ what ^ heap ());
              (*entries s to e - 1 of the link, each in the view up to it, each in its own time
                (lean_side_decl_seconds): one that does not answer in time is not accepted, and the check
                goes on after it*)
              fun eval_range s e =
                let
                  val sub = take (e - s) (drop s cands);
                  val _ =
                    proof_cache :=
                      Symtab.fold (fn (n, w) =>
                          if exists (fn c => cand_name c = n) sub then Symtab.update (n, w) else I)
                        (! proof_cache) Symtab.empty;
                  val proofs =
                    map (fn c => the (proof_of (cand_name c)))
                      (filter (fn CStmt _ => true | _ => false) sub);
                  val name =
                    run ^ "/" ^ string_of_int i ^ "/side/" ^ string_of_int s ^ "-" ^ string_of_int e;
                  val heap =
                    (Config.get lthy3 heap_gb * 1024, Time.fromSeconds (Config.get lthy3 heap_min_seconds));
                  fun limit k =
                    let val c = cand_name (nth sub (Int.min (k, e - s - 1))) in
                      Time.fromSeconds (Config.get lthy3
                        (if is_known_slow lthy3 c then slow_seconds else side_decl_seconds))
                    end;
                  val dir = Config.get lthy3 debug_dir;
                  fun debugging f =
                    if dir = "" then f ()
                    else
                      (Isabelle_System.make_directory (Path.explode dir);
                       Lean_Debug.with_debug dir (map cand_name sub) f);
                in
                  Lean_Progress.recording (fn () =>
                    debugging (fn () =>
                    Lean_Blob.with_wexprs name proofs (fn key =>
                      paced heap limit (fn () =>
                        Code_Evaluation.dynamic_value_strict lthy3
                          \<^Const>\<open>accepted_seq_w for V \<open>at a\<close> \<open>slice W a m\<close> \<open>int s\<close> \<open>int e\<close>
                            \<^Const>\<open>wexprs_id for \<open>HOLogic.mk_literal key\<close>\<close>\<close>))))
                end;
              fun range s e =
                if s >= e then []
                else
                  (case find_index (is_known_fail lthy3 o cand_name) (take (e - s) (drop s cands)) of
                    ~1 => range' s e
                  | d =>
                      (log lthy3 ("  on the side, known to fail, not checked: " ^ cand_name (nth cands (s + d)));
                       range' s (s + d) @ [false] @ range (s + d + 1) e))
              and range' s e =
                if s >= e then []
                else
                  let val start = Timing.start () in
                    (case eval_range s e of
                      (Exn.Res res, _) => map (fn \<^Const_>\<open>True\<close> => true | _ => false) (HOLogic.dest_list res)
                    | (Exn.Exn exn, done) =>
                        if Exn.is_interrupt exn then Exn.reraise exn
                        else
                          let
                            val d = Int.min (length done, e - s - 1);
                            val _ =
                              log lthy3 ("  on the side, no result in " ^ elapsed start ^ ": " ^
                                cand_name (nth cands (s + d)) ^
                                (case exn of Timeout.TIMEOUT _ => "" | HEAP_LIMIT _ => " (the heap went past lean_heap_gb)" | _ =>
                                  let val msg = Runtime.exn_message exn
                                  in " (" ^ String.extract (msg, Int.max (0, size msg - 700), NONE) ^ ")" end));
                          in take d done @ [false] @ range (s + d + 1) e end)
                  end;
              val flags = range 0 (length cands);
            in
              (if forall I flags then add (map cand_name cands)
              else
                let
                  val named = map cand_name cands ~~ flags;
                  val good = map_filter (fn (c, ok) => if ok then SOME c else NONE) named;
                  val bad = map_filter (fn (c, ok) => if ok then NONE else SOME c) named;
                in
                  add good; fail bad;
                  if null bad then ()
                  else (log lthy3 ("  does not check (on the side): " ^ commas bad); log_flush ())
                end);
              (log lthy3 ("  on the side, done in " ^ elapsed side_start ^ ": " ^ what ^ heap () ^
                 " (" ^ string_of_int (length (filter I flags)) ^ " of " ^ string_of_int (length flags) ^ " check)");
               log_flush ())
            end
        end;
      val side_thms =
        if is_none side then []
        else
          map (fn link as (k, _, _, _) =>
            let
              (*one with something to check waits for its turn in the queue (lean_side_queue)*)
              val counted = not (all_verified (link_cands link));
              val _ = if counted then side_enqueue (Config.get lthy3 side_queue) else ();
            in
              Thm.future
                (Certify_Futures.fork (Context.theory_long_name (Proof_Context.theory_of lthy3))
                  (Config.get lthy3 certify_wait) 0
                  (name ^ ", the batch from " ^ cand_name (hd (nth batches k)) ^ " (on the side)")
                  (fn () =>
                    (ignore (Exn.capture (with_side_slot (Config.get lthy3 side_max)) (fn () => side_check link));
                     if counted then side_dequeue () else ();
                     @{thm TrueI})))
                \<^cprop>\<open>True\<close>
            end) links;

      (*5. the model is valid, link by link, in the views of the run*)
      val inv0 = infer_instantiate lthy3 [(("ws", 0), Thm.cterm_of lthy3 W)]
        (@{thm veq_start} OF [weq3, Thm.transfer' lthy3 inv]);
      val len_ok = eval_prove lthy3 (HOLogic.mk_eq ((Const (\<^const_name>\<open>size\<close>, wiresT --> natT) $ W), nat_t total));
      fun simp_prove t =
        Goal.prove lthy3 [] [] (HOLogic.mk_Trueprop t) (fn {context = ctxt', ...} => simp_tac ctxt' 1);
      fun step ((k, i, a, m), ok) invk =
        let
          (*a + m \<le> size W, from size W = total: by arithmetic on numerals, not by evaluation*)
          val am =
            @{thm ord_le_eq_trans} OF
              [simp_prove \<^Const>\<open>less_eq natT for \<^Const>\<open>plus natT for \<open>nat_t a\<close> \<open>nat_t m\<close>\<close> \<open>nat_t total\<close>\<close>,
               len_ok RS @{thm sym}];
          val ok' = Local_Defs.unfold lthy3 [vdef] ok;
          val th = @{thm inv_seq_ex} OF [venv_ok, ids_ok, am, invk, ok'];
          val sum = simp_eq lthy3 \<^Const>\<open>plus natT for \<open>nat_t a\<close> \<open>nat_t m\<close>\<close> (nat_t (a + m));
        in Local_Defs.unfold lthy3 [sum] th end;
      val i_eq = simp_eq lthy3 (at total) i_end;
      (*Every link on the word of an oracle (fast forward, trusted, or the checks on the side):
        the invariant after the run on the word of the same oracle, instead of chained through
        the links, which says no more.*)
      val inv_oracle =
        if Config.get lthy3 fast_forward andalso forall (all_verified o link_cands) links then SOME ff_oracle
        else if Config.get lthy3 trust orelse is_some side then SOME trust_oracle
        else NONE;
      val inv' =
        (case inv_oracle of
          SOME oracle =>
            oracle (Thm.cterm_of lthy3
              (HOLogic.mk_Trueprop \<^Const>\<open>CIC_Model_Ext.inv for model' env'\<close>))
        | NONE =>
            fold2 (fn link => fn ok => fn invk => step (link, ok) invk)
              links oks (Local_Defs.unfold lthy3 [vdef] inv0)
            |> Local_Defs.unfold lthy3 [i_eq] |> Local_Defs.fold lthy3 [vdef]
            |> (fn th => th RS @{thm ex_inv_I})
            |> (fn th => th RS @{thm someI_ex}));
      val weq' =
        (@{thm veq_vexts_all} OF [weq3, len_ok RS @{thm sym}])
        |> Local_Defs.unfold lthy3 [i_eq] |> Local_Defs.fold lthy3 [vdef];
      val lthy4 =
        if null side_thms then lthy3
        else
          lthy3
          |> Local_Theory.background_theory (Thm.register_proofs (Lazy.value side_thms))
          |> reinit;
      val n_kept = total;
      val _ =
        log lthy ("  " ^ string_of_int n_kept ^ " of " ^ string_of_int (length allc) ^
          " kept, certified (" ^ elapsed start3 ^ ", of which evaluations " ^ elapsed start4 ^ ")" ^
          (if null no then "" else "\n  left out: " ^ commas no));
    in
      {chain = {env = env', model = model', inv = Thm.transfer' lthy4 inv', wenv = V,
        weq = Thm.transfer' lthy4 weq'},
       count = count + n, kept = kept + n_kept, left = rev no @ left, lthy = lthy4}
    end
  end;

(*an axiom, as the next link of the chain; NONE if it cannot be justified here*)
fun commit_axiom name (c, ps, ty) ({chain = {env, model, inv, wenv, weq}, count, kept, left, lthy}: state) =
  let
    fun nm s = name ^ "_" ^ string_of_int count ^ "_" ^ s;
    val thy0 = Proof_Context.theory_of lthy;
    fun const s T = Const (Sign.full_name thy0 (Binding.name (nm s)), T);
    val adeclT = \<^typ>\<open>adecl\<close>;
    val ax = const "ax" adeclT;
    val env' = const "env" \<^typ>\<open>senv\<close>;
    val model' = const "model" \<^typ>\<open>model\<close>;
    val defs =
      [(Binding.name (nm "ax"),
        (*in the form of the entry of a compiled base (wenv_ax)*)
        HOLogic.mk_tuple
          [\<^Const>\<open>Name for \<open>lit_of_name c\<close>\<close>, \<^Const>\<open>map litT nameT for \<^Const>\<open>Name\<close> \<open>lits ps\<close>\<close>,
           \<^Const>\<open>tm_of_w for \<open>wexpr ty\<close>\<close>]),
       (Binding.name (nm "env"), \<^Const>\<open>ext_ax for env ax\<close>),
       (Binding.name (nm "model"),
        if c = "Classical.choice" then
          \<^Const>\<open>add_val for model \<^Const>\<open>fst \<^typ>\<open>name\<close> \<^typ>\<open>name list \<times> tm\<close> for ax\<close>
            \<^term>\<open>\<lambda>ns. choiceV (hd ns)\<close>\<close>
        else \<^Const>\<open>add_ax for model ax\<close>)];
    fun define_all thy =
      let
        val thy1 = Sign.add_consts (map (fn (b, rhs) => (b, fastype_of rhs, NoSyn)) defs) thy;
        val (eqs, thy2) = thy1 |> fold_map (fn (b, rhs) =>
          Global_Theory.add_def
            (Thm.def_binding b,
              Logic.mk_equals (Const (Sign.full_name thy0 b, fastype_of rhs), rhs))) defs;
      in (eqs, Code.declare_default_eqns_global (map (rpair true) (take 2 eqs)) thy2) end;
    val (eqs, lthy1) = lthy |> Local_Theory.background_theory_result define_all ||> reinit;
    val [_, env_def, model_def] = map (Thm.transfer' lthy1) eqs;
    fun eval_prove t =
      Goal.prove lthy1 [] [] (HOLogic.mk_Trueprop t)
        (fn {context = ctxt, ...} => Lean_Port.eval_tac ctxt 1);
    val ax_ty = \<^Const>\<open>Rep_tm for \<^Const>\<open>snd \<^typ>\<open>name list\<close> \<^typ>\<open>tm\<close> for
      \<^Const>\<open>snd \<^typ>\<open>name\<close> \<^typ>\<open>name list \<times> tm\<close> for ax\<close>\<close>\<close>;

    val ok = eval_prove \<^Const>\<open>ok_ax for env ax\<close>;
    (*Classical.choice has a value (CIC_Axioms.inv_choice), the others are propositions*)
    fun choice () =
      let
        val nonempty = \<^Const>\<open>defn_expr1 for env \<open>Lean_Exec.mk_name "Nonempty"\<close>\<close>;
        val p =
          (case Code_Evaluation.dynamic_value_strict lthy1
              \<^Const>\<open>map_option \<^typ>\<open>name \<times> expr\<close> \<^typ>\<open>name\<close> for
                \<^Const>\<open>fst \<^typ>\<open>name\<close> \<^typ>\<open>expr\<close>\<close> nonempty\<close> of
            \<^Const_>\<open>Some _ for p\<close> => p
          | _ => error "Nonempty is not a definition with one universe parameter");
        val q = \<^Const>\<open>Name for \<open>lit_of_name (hd ps)\<close>\<close>;
        val ps_eq =
          eval_prove (HOLogic.mk_eq
            (\<^Const>\<open>fst \<^typ>\<open>name list\<close> \<^typ>\<open>tm\<close> for
              \<^Const>\<open>snd \<^typ>\<open>name\<close> \<^typ>\<open>name list \<times> tm\<close> for ax\<close>\<close>,
             HOLogic.mk_list nameT [q]));
        val ne_eq =
          eval_prove (HOLogic.mk_eq (nonempty,
            \<^Const>\<open>Some \<^typ>\<open>name \<times> expr\<close> for
              \<open>HOLogic.mk_prod (p, \<^Const>\<open>nonempty_body for p\<close>)\<close>\<close>));
        val ty_eq = eval_prove (HOLogic.mk_eq (ax_ty, \<^Const>\<open>choice_ty for q\<close>));
      in @{thm inv_choice} OF [inv, ok, ps_eq, ne_eq, ty_eq] end;
    fun holds () =
      if c = "funext" then
        @{thm funext_holds_inv} OF
          [inv, eval_prove (HOLogic.mk_eq (ax_ty, \<^Const>\<open>funext_ty\<close>))]
      else
        let
          (*the statement, and the value of Iff, which has to be the one propext_holds is about*)
          val iff_tm = \<^Const>\<open>defn_expr for env \<open>Lean_Exec.mk_name "Iff"\<close>\<close>;
          val ty_tm = \<^Const>\<open>Some \<^typ>\<open>expr\<close> for ax_ty\<close>;
          val (iff_val, ty_val) =
            Code_Evaluation.dynamic_value_strict lthy1 (HOLogic.mk_prod (iff_tm, ty_tm))
            |> HOLogic.dest_prod;
          val [iff_eq, ty_eq] =
            eval_prove (HOLogic.mk_conj
              (HOLogic.mk_eq (iff_tm, iff_val), HOLogic.mk_eq (ty_tm, ty_val)))
            |> HOLogic.conj_elims;
          val iff = Lean_Port.value_of inv iff_eq lthy1;
          val iffV =
            Goal.prove lthy1 [] []
              (HOLogic.mk_Trueprop (Envir.beta_norm
                (\<^term>\<open>\<lambda>M::model. m_const M (Name STR ''Iff'') [] = iffV\<close> $ model)))
              (fn {context = ctxt, ...} =>
                simp_tac (ctxt |> Simplifier.add_simps [iff, @{thm iffV_def}, @{thm sortV_def}]) 1);
          val ax_ty_eq = ty_eq RS @{lemma "Some a = Some b \<Longrightarrow> a = b" by simp};
        in
          Goal.prove lthy1 ["\<sigma>", "\<rho>"] []
            (HOLogic.mk_Trueprop (Envir.beta_norm
              (\<^term>\<open>\<lambda>(M::model) (a::adecl) \<sigma> \<rho>. 0 \<in> elts (sem M \<sigma> \<rho> (snd (snd a)))\<close> $
                model $ ax $ Free ("\<sigma>", \<^typ>\<open>name \<Rightarrow> nat\<close>) $
                Free ("\<rho>", \<^typ>\<open>fvarId \<Rightarrow> V\<close>))))
            (fn {context = ctxt, ...} =>
              cut_tac @{thm propext_holds} 1 THEN
              asm_full_simp_tac (ctxt |> Simplifier.add_simps
                ([@{thm sem_rep}, ax_ty_eq, iffV, @{thm sortV_def}] @
                 map (fn th => inv RS th) @{thms inv_base_consts})) 1)
        end;
    val inv' =
      Local_Defs.fold lthy1 [env_def, model_def]
        (if c = "Classical.choice" then choice () else @{thm inv_ax'} OF [inv, ok, holds ()]);
    val w = \<^Const>\<open>WThm for \<open>lit_of_name c\<close> \<open>lits ps\<close> \<open>wexpr ty\<close>\<close>;
    val rule =
      infer_instantiate lthy1
        [(("c", 0), Thm.cterm_of lthy1 (lit_of_name c)), (("ps", 0), Thm.cterm_of lthy1 (lits ps)),
         (("ty", 0), Thm.cterm_of lthy1 (wexpr ty))]
        (@{thm veq_ax} OF [Thm.transfer' lthy1 weq]);
    val (wenv', weq', lthy2) =
      wlink ("Lean_Module_" ^ nm "w") (Binding.name (nm "wenv")) \<^Const>\<open>vext for wenv \<open>veq_id weq\<close> w\<close>
        rule (take 2 eqs) lthy1;
  in
    {chain = {env = env', model = model', inv = Thm.transfer' lthy2 inv', wenv = wenv', weq = weq'},
     count = count + 1, kept = kept + 1, left = left, lthy = lthy2}: state
  end;

(*Operations on natural numbers: Lean constant, short name, the operation, the equations
  (ImplAux.NatOp), the rule that concludes which operation of HOL it is, with the variables
  that stand for constants, and the operations that have to be known before. A dependency
  "=s" is only the constant of s, without the fact about it (div and mod are determined
  together, each by the same equations).*)
val natops =
  [("Nat.add", "add", SOME (\<^Const>\<open>OAdd\<close>, @{thm nat_op_eqs(1)}), ["add_zero", "add_succ"],
      @{thm nat_add_char}, ["f"], []),
   ("Nat.mul", "mul", SOME (\<^Const>\<open>OMul\<close>, @{thm nat_op_eqs(3)}), ["mul_zero", "mul_succ"],
      @{thm nat_mul_char}, ["g", "f"], ["add"]),
   ("Nat.pred", "pred", NONE, ["pred_zero", "pred_succ"], @{thm nat_pred_char}, ["p"], []),
   ("Nat.sub", "sub", SOME (\<^Const>\<open>OSub\<close>, @{thm nat_op_eqs(2)}), ["sub_zero", "sub_succ"],
      @{thm nat_sub_char}, ["s", "p"], ["pred"]),
   ("Nat.pow", "pow", SOME (\<^Const>\<open>OPow\<close>, @{thm nat_op_eqs(4)}), ["pow_zero", "pow_succ"],
      @{thm nat_pow_char}, ["w", "g"], ["mul"]),
   ("ImplAux.NatOp.ble", "ble", SOME (\<^Const>\<open>OBle\<close>, @{thm nat_op_eqs(5)}),
      ["ble_zz", "ble_zs", "ble_sz", "ble_ss"], @{thm nat_ble_char}, ["f"], []),
   ("ImplAux.NatOp.beq", "beq", SOME (\<^Const>\<open>OBeq\<close>, @{thm nat_op_eqs(6)}),
      ["beq_zz", "beq_zs", "beq_sz", "beq_ss"], @{thm nat_beq_char}, ["f"], []),
   ("Nat.div", "div", SOME (\<^Const>\<open>ODiv\<close>, @{thm nat_op_eqs(7)}),
      ["div_zero", "div_mod", "mod_lt"], @{thm nat_div_char}, ["f", "g", "a", "w", "b"],
      ["=mod", "add", "mul", "ble"]),
   ("Nat.mod", "mod", SOME (\<^Const>\<open>OMod\<close>, @{thm nat_op_eqs(8)}),
      ["div_zero", "div_mod", "mod_lt"], @{thm nat_mod_char}, ["g", "f", "a", "w", "b"],
      ["=div", "add", "mul", "ble"]),
   ("Nat.land", "land", SOME (\<^Const>\<open>OAnd\<close>, @{thm nat_op_eqs(9)}),
      ["land_zl", "land_sz", "land_ss"], @{thm nat_and_char}, ["f", "a", "g", "b", "d", "r"],
      ["add", "mul", "beq", "div", "mod"]),
   ("Nat.lor", "lor", SOME (\<^Const>\<open>OOr\<close>, @{thm nat_op_eqs(10)}),
      ["lor_zl", "lor_sz", "lor_ss"], @{thm nat_or_char}, ["f", "a", "g", "s", "b", "d", "r"],
      ["add", "mul", "sub", "beq", "div", "mod"]),
   ("Nat.xor", "xor", SOME (\<^Const>\<open>OXor\<close>, @{thm nat_op_eqs(11)}),
      ["xor_zl", "xor_sz", "xor_ss"], @{thm nat_xor_char}, ["f", "a", "g", "s", "b", "d", "r"],
      ["add", "mul", "sub", "beq", "div", "mod"]),
   ("Nat.shiftLeft", "shl", SOME (\<^Const>\<open>OShl\<close>, @{thm nat_op_eqs(12)}),
      ["shl_zero", "shl_succ"], @{thm nat_shl_char}, ["f", "g"], ["mul"]),
   ("Nat.shiftRight", "shr", SOME (\<^Const>\<open>OShr\<close>, @{thm nat_op_eqs(13)}),
      ["shr_zero", "shr_succ"], @{thm nat_shr_char}, ["f", "d"], ["div"]),
   ("Nat.gcd", "gcd", SOME (\<^Const>\<open>OGcd\<close>, @{thm nat_op_eqs(14)}),
      ["gcd_zero", "gcd_succ"], @{thm nat_gcd_char}, ["f", "g"], ["mod"])];

fun const_dep d = String.isPrefix "=" d;
fun dep_name d = if const_dep d then String.extract (d, 1, NONE) else d;

(*Constants that are rewritten on literals with an equation whose right side is in terms of
  one of the operations: Lean constant, short name of the operation, the equation.*)
val nateqns =
  [("Nat.ble", "ble", "ble_eq"), ("Nat.beq", "beq", "beq_eq")];

(*The operations whose equations are there, as the next links of the chain: those with an
  equation in this module (eqs), with the operations they need, whose equations may be from
  an earlier module of the chain. The constants and equations are ported together, once: an
  equation of one operation mentions another.*)
fun commit_natops name eqs (st0 as {chain = {env = env0, inv = inv0, ...}, count = count0, lthy = lthy0, ...}: state) =
  let
    (*the equations of earlier modules, from the environment*)
    val others =
      distinct (op =) (maps #4 natops)
      |> filter_out (fn l => member (op =) eqs (natop_prefix ^ l));
    val earlier =
      if null others then []
      else
        Code_Evaluation.dynamic_value_strict lthy0
          (HOLogic.mk_list HOLogic.boolT (map (fn l =>
            Envir.beta_norm
              (\<^term>\<open>\<lambda>(E::senv) c. s_const E (Name c) \<noteq> None\<close> $ env0 $
                lit_of_name (natop_prefix ^ l))) others))
        |> HOLogic.dest_list
        |> map2 (fn l => fn b => (l, b = \<^Const>\<open>True\<close>)) others
        |> map_filter (fn (l, b) => if b then SOME l else NONE);
    fun present l = member (op =) eqs (natop_prefix ^ l) orelse member (op =) earlier l;
    fun new_here (_, _, _, lemmas, _, _, _) =
      exists (fn l => member (op =) eqs (natop_prefix ^ l)) lemmas;
    (*the operations that have their equations, and what they need*)
    val natops0 =
      fold (fn (e as (_, s, _, lemmas, _, _, deps)) => fn acc =>
        if forall present lemmas andalso
          forall (fn d => const_dep d orelse exists (fn (_, s', _, _, _, _, _) => s' = d) acc) deps
        then acc @ [e] else acc) natops [];
    val natops1 =
      filter (fn (_, _, _, _, _, _, deps) =>
        forall (fn d => not (const_dep d) orelse
          exists (fn (_, s', _, _, _, _, _) => s' = dep_name d) natops0) deps) natops0;
    (*only those with an equation here, and what they need*)
    fun deps_of s =
      maps (fn (_, s', _, _, _, _, deps) => if s' = s then map dep_name deps else []) natops1;
    fun closure ss =
      let val ss' = distinct (op =) (ss @ maps deps_of ss)
      in if length ss' = length ss then ss else closure ss' end;
    val needed = closure (map #2 (filter new_here natops1));
    val natops = filter (fn e => member (op =) needed (#2 e)) natops1;
    val _ = if exists new_here natops then () else error "no operation has its equations here";
    fun pn s = name ^ "_" ^ string_of_int count0 ^ "_" ^ s;
    (*the constants first: an equation may mention an operation that comes later (div, mod)*)
    val specs =
      map (fn (c, s, _, _, _, _, _) => (Lean_Port.Constant, c, Binding.name (pn s))) natops @
      map (fn l => (Lean_Port.Theorem, natop_prefix ^ l, Binding.name (pn l)))
        (distinct (op =) (maps #4 natops));
    (*out of the local theory, so that the ported constants are constants of the theory*)
    val lthy1 = Lean_Port.port inv0 specs lthy0 |> reinit;
    (*which operations of HOL the ported constants are*)
    fun derive (_, s, _, lemmas, rule, vars, deps) done =
      let
        val inst =
          map2 (fn v => fn d => ((v, 0), Thm.cterm_of lthy1 (Syntax.read_term lthy1 (pn d))))
            vars (s :: map dep_name deps);
        val th =
          (infer_instantiate lthy1 inst rule OF
            (map (Proof_Context.get_thm lthy1 o pn) lemmas @
             map (fn d => the (AList.lookup (op =) done d)) (filter_out const_dep deps)))
          |> ALLGOALS (assume_tac lthy1) |> Seq.hd;
      in (s, th) :: done end;
    val chars = fold derive natops [];

    (*one constant, as fn; the fact for the next environment is made by prove*)
    fun link (c, fnt, wfn, prove) ({chain = {env, model, inv, wenv, weq}, count, kept, left, lthy}: state) =
      let
        val thy0 = Proof_Context.theory_of lthy;
        val senvT = \<^typ>\<open>senv\<close>;
        val b = Binding.name (name ^ "_" ^ string_of_int count ^ "_env");
        val env' = Const (Sign.full_name thy0 b, senvT);
        val rhs = \<^Const>\<open>ext_natop for env \<^Const>\<open>Name for \<open>lit_of_name c\<close>\<close> fnt\<close>;
        fun define thy =
          let
            val thy1 = Sign.add_consts [(b, senvT, NoSyn)] thy;
            val (eq, thy2) =
              Global_Theory.add_def (Thm.def_binding b, Logic.mk_equals (env', rhs)) thy1;
          in (eq, Code.declare_default_eqns_global [(eq, true)] thy2) end;
        val (eq, lthy') = lthy |> Local_Theory.background_theory_result define ||> reinit;
        val env_def = Thm.transfer' lthy' eq;
        val inv' = Local_Defs.fold lthy' [env_def] (prove lthy' (Thm.transfer' lthy' inv) env);
        val _ = log lthy ("operation " ^ c);
        val rule =
          infer_instantiate lthy'
            [(("cn", 0), Thm.cterm_of lthy' (lit_of_name c)), (("opn", 0), Thm.cterm_of lthy' wfn)]
            (@{thm veq_natop} OF [Thm.transfer' lthy' weq]);
        val wname = name ^ "_" ^ string_of_int count ^ "_wenv";
        val (wenv', weq', lthy'') =
          wlink ("Lean_Module_" ^ wname) (Binding.name wname)
            \<^Const>\<open>vnatop for wenv \<open>veq_id weq\<close> \<open>lit_of_name c\<close> wfn\<close>
              (Local_Defs.unfold lthy' @{thms natfn_of_w.simps} rule) [eq] lthy';
      in
        {chain = {env = env', model = model, inv = Thm.transfer' lthy'' inv', wenv = wenv', weq = weq'},
         count = count + 1, kept = kept, left = left, lthy = lthy''}: state
      end;
    (*an operation that is computed*)
    fun op_link (c, short, opn, thm_eq) =
      link (c, \<^Const>\<open>FOp for opn\<close>, \<^Const>\<open>WOp for opn\<close>, fn lthy' => fn inv => fn env =>
        let
          val holds =
            @{thm natop_emb} OF
              [Proof_Context.get_thm lthy' (pn short ^ "_emb"),
               Thm.transfer' lthy' (the (AList.lookup (op =) chars short)), thm_eq,
               inv RS @{thm inv_base_vals}];
          val declared =
            Goal.prove lthy' [] []
              (HOLogic.mk_Trueprop (Envir.beta_norm
                (\<^term>\<open>\<lambda>(C::senv) c. (case s_const C c of None \<Rightarrow> False | Some y \<Rightarrow> True)\<close> $
                  env $ Lean_Exec.mk_name c)))
              (fn {context = ctxt, ...} => Lean_Port.eval_tac ctxt 1)
            RS @{thm some_neq_None};
        in @{thm inv_natop} OF [inv, declared, holds] end);
    (*a constant that is rewritten with an equation*)
    fun eqn_link (c, E) =
      link (c, \<^Const>\<open>FEqn for \<^Const>\<open>Name for \<open>lit_of_name E\<close>\<close>\<close>, \<^Const>\<open>WEqn for \<open>lit_of_name E\<close>\<close>,
          fn lthy' => fn inv => fn _ =>
        infer_instantiate lthy'
          [(("c", 0), Thm.cterm_of lthy' \<^Const>\<open>Name for \<open>lit_of_name c\<close>\<close>),
           (("E", 0), Thm.cterm_of lthy' \<^Const>\<open>Name for \<open>lit_of_name E\<close>\<close>)]
          (@{thm inv_nateqn} OF [inv]));
    val eqns =
      filter (fn (_, s, E) =>
        exists (fn (_, s', _, _, _, _, _) => s' = s) natops andalso
        member (op =) eqs (natop_prefix ^ E)) nateqns;
    val {chain, count, kept, left, ...} = st0;
  in
    {chain = chain, count = count, kept = kept, left = left, lthy = lthy1}
    |> fold (fn (e as (c, short, opn, _, _, _, _)) =>
      (case opn of
        SOME (opn, thm_eq) => if new_here e then op_link (c, short, opn, thm_eq) else I
      | NONE => I)) natops
    |> fold (fn (c, _, E) => eqn_link (c, natop_prefix ^ E)) eqns
  end;

(*all of them, or none if that fails*)
fun try_natops name eqs (st as {lthy, ...}: state) =
  (case Exn.result (commit_natops name eqs) st of
    Exn.Res st' => st'
  | Exn.Exn exn =>
      if Exn.is_interrupt exn then Exn.reraise exn
      else
        (log lthy ("operations on natural numbers are not established here: " ^
           (case exn of ERROR msg => msg | _ => Runtime.exn_message exn)); st));

(*What the model has by itself (Acc, PEmpty), as the next link of the chain: the constants
  that extend the environment and the model, what is checked, the theorems that the model stays
  valid and that the environment is the one of the compiled base, and the compiled entries.*)
type model_link =
  {ext: term, add: term, ok: term, inv_ext: thm, wenv_ext: thm, wires: term};

val acc_link: model_link =
  {ext = \<^Const>\<open>ext_acc\<close>, add = \<^Const>\<open>add_acc\<close>, ok = \<^Const>\<open>acc_ok\<close>,
   inv_ext = @{thm inv_acc}, wenv_ext = @{thm veq_acc}, wires = \<^Const>\<open>acc_wires\<close>};

val pempty_link: model_link =
  {ext = \<^Const>\<open>ext_pempty\<close>, add = \<^Const>\<open>add_pempty\<close>, ok = \<^Const>\<open>pempty_ok\<close>,
   inv_ext = @{thm inv_pempty}, wenv_ext = @{thm veq_pempty}, wires = \<^Const>\<open>pempty_wires\<close>};

val w_link: model_link =
  {ext = \<^Const>\<open>ext_w\<close>, add = \<^Const>\<open>add_w\<close>, ok = \<^Const>\<open>w_ok\<close>,
   inv_ext = @{thm inv_w}, wenv_ext = @{thm veq_w}, wires = \<^Const>\<open>w_wires\<close>};

fun commit_model_link ({ext, add, ok = okC, inv_ext, wenv_ext, wires}: model_link) name ts
    ({chain = {env, model, inv, wenv, weq}, count, kept, left, lthy}: state) =
  let
    fun nm s = name ^ "_" ^ string_of_int count ^ "_" ^ s;
    val thy0 = Proof_Context.theory_of lthy;
    val senvT = \<^typ>\<open>senv\<close>;
    val modelT = \<^typ>\<open>model\<close>;
    val env' = Const (Sign.full_name thy0 (Binding.name (nm "env")), senvT);
    val model' = Const (Sign.full_name thy0 (Binding.name (nm "model")), modelT);
    val wargs = map wexpr ts;
    val args = map (fn w => \<^Const>\<open>tm_of_w for w\<close>) wargs;
    val defs =
      [(Binding.name (nm "env"), senvT, list_comb (ext $ env, args)),
       (Binding.name (nm "model"), modelT, add $ model)];
    fun define_all thy =
      let
        val thy1 = Sign.add_consts (map (fn (b, T, _) => (b, T, NoSyn)) defs) thy;
        val (eqs, thy2) = thy1 |> fold_map (fn (b, T, rhs) =>
          Global_Theory.add_def
            (Thm.def_binding b, Logic.mk_equals (Const (Sign.full_name thy0 b, T), rhs))) defs;
      in (eqs, Code.declare_default_eqns_global [(hd eqs, true)] thy2) end;
    val (eqs, lthy1) = lthy |> Local_Theory.background_theory_result define_all ||> reinit;
    val [env_def, model_def] = map (Thm.transfer' lthy1) eqs;
    val ok =
      Goal.prove lthy1 [] []
        (HOLogic.mk_Trueprop (list_comb (okC $ env, args)))
        (fn {context = ctxt, ...} => Lean_Port.eval_tac ctxt 1);
    val inv' = Local_Defs.fold lthy1 [env_def, model_def] (inv_ext OF [inv, ok]);
    val rule =
      infer_instantiate lthy1
        (map2 (fn x => fn w => ((x, 0), Thm.cterm_of lthy1 w)) (take (length wargs) ["a", "b", "c", "d"]) wargs)
        (wenv_ext OF [Thm.transfer' lthy1 weq]);
    val (wenv', weq', lthy2) =
      wlink ("Lean_Module_" ^ nm "w") (Binding.name (nm "wenv"))
        (wexts (veq_id weq) wenv (list_comb (wires, wargs))) rule [hd eqs] lthy1;
  in
    {chain = {env = env', model = model', inv = Thm.transfer' lthy2 inv', wenv = wenv', weq = weq'},
     count = count + 1, kept = kept + 1, left = left, lthy = lthy2}: state
  end;

(*Quot, as the next link of the chain*)
fun commit_quot name ts ({chain = {env, model, inv, wenv, weq}, count, kept, left, lthy}: state) =
  let
    fun nm s = name ^ "_" ^ string_of_int count ^ "_" ^ s;
    val thy0 = Proof_Context.theory_of lthy;
    val senvT = \<^typ>\<open>senv\<close>;
    val modelT = \<^typ>\<open>model\<close>;
    val env' = Const (Sign.full_name thy0 (Binding.name (nm "env")), senvT);
    val model' = Const (Sign.full_name thy0 (Binding.name (nm "model")), modelT);
    val wargs = map wexpr ts;
    val args = map (fn w => \<^Const>\<open>tm_of_w for w\<close>) wargs;
    val defs =
      [(Binding.name (nm "env"), senvT, list_comb (\<^Const>\<open>ext_quot for env\<close>, args)),
       (Binding.name (nm "model"), modelT, \<^Const>\<open>add_quot for model\<close>)];
    fun define_all thy =
      let
        val thy1 = Sign.add_consts (map (fn (b, T, _) => (b, T, NoSyn)) defs) thy;
        val (eqs, thy2) = thy1 |> fold_map (fn (b, T, rhs) =>
          Global_Theory.add_def
            (Thm.def_binding b, Logic.mk_equals (Const (Sign.full_name thy0 b, T), rhs))) defs;
      in (eqs, Code.declare_default_eqns_global [(hd eqs, true)] thy2) end;
    val (eqs, lthy1) = lthy |> Local_Theory.background_theory_result define_all ||> reinit;
    val [env_def, model_def] = map (Thm.transfer' lthy1) eqs;
    val ok =
      Goal.prove lthy1 [] []
        (HOLogic.mk_Trueprop (list_comb (\<^Const>\<open>quot_ok for env\<close>, args)))
        (fn {context = ctxt, ...} => Lean_Port.eval_tac ctxt 1);
    val inv' = Local_Defs.fold lthy1 [env_def, model_def] (@{thm inv_quot} OF [inv, ok]);
    val rule =
      infer_instantiate lthy1
        (map2 (fn x => fn w => ((x, 0), Thm.cterm_of lthy1 w)) ["a", "b", "c", "d", "e", "f"] wargs)
        (@{thm veq_quot} OF [Thm.transfer' lthy1 weq]);
    val (wenv', weq', lthy2) =
      wlink ("Lean_Module_" ^ nm "w") (Binding.name (nm "wenv"))
        (wexts (veq_id weq) wenv (list_comb (\<^Const>\<open>quot_wires\<close>, wargs))) rule [hd eqs] lthy1;
  in
    {chain = {env = env', model = model', inv = Thm.transfer' lthy2 inv', wenv = wenv', weq = weq'},
     count = count + 1, kept = kept + 1, left = left, lthy = lthy2}: state
  end;

(*the batches up to an axiom together, then the axiom*)
fun process name refs ff skip search seconds batches st =
  let
    fun is_ax [CAx _] = true
      | is_ax [COps _] = true
      | is_ax [CAcc _] = true
      | is_ax [CQuot _] = true
      | is_ax [CPEmpty _] = true
      | is_ax [CW _] = true
      | is_ax _ = false;
    fun axiom (ax as (c, _, _)) (st as {chain, count, kept, left, lthy}: state) =
      (case Exn.result (commit_axiom name ax) st of
        Exn.Res st' => (log lthy ("axiom " ^ c); st')
      | Exn.Exn exn =>
          if Exn.is_interrupt exn then Exn.reraise exn
          else
            (log lthy ("axiom " ^ c ^ " cannot be justified here, left out");
             {chain = chain, count = count, kept = kept, left = c :: left, lthy = lthy}));
    fun model_link link c ts (st as {chain, count, kept, left, lthy}: state) =
      (case Exn.result (commit_model_link link name ts) st of
        Exn.Res st' => (log lthy c; st')
      | Exn.Exn exn =>
          if Exn.is_interrupt exn then Exn.reraise exn
          else
            (log lthy (c ^ " is not added: " ^
               (case exn of ERROR msg => msg | _ => Runtime.exn_message exn));
             {chain = chain, count = count, kept = kept, left = c :: left, lthy = lthy}));
    fun quot ts (st as {chain, count, kept, left, lthy}: state) =
      (case Exn.result (commit_quot name ts) st of
        Exn.Res st' => (log lthy "Quot"; st')
      | Exn.Exn exn =>
          if Exn.is_interrupt exn then Exn.reraise exn
          else
            (log lthy ("Quot is not added: " ^
               (case exn of ERROR msg => msg | _ => Runtime.exn_message exn));
             {chain = chain, count = count, kept = kept, left = "Quot" :: left, lthy = lthy}));
    (*the batches; if some of what the search kept does not check where it is certified, again
      without it (each round leaves out more, so this ends)*)
    fun commit_rechecked excluded run (st: state) =
      let
        val run' =
          filter_out null (map (filter_out (fn c => member (op =) excluded (cand_name c))) run);
        fun add_left ({chain, count, kept, left, lthy}: state) =
          {chain = chain, count = count, kept = kept, left = rev excluded @ left, lthy = lthy}: state;
      in
        if null run' then add_left st
        else
          (case Exn.result (commit_batches name refs ff skip search seconds run') st of
            Exn.Res st' => add_left st'
          | Exn.Exn (Recheck bad) =>
              (log (#lthy st) ("  do not check where certified, left out and the batches again: " ^
                 commas bad);
               commit_rechecked (excluded @ bad) run st)
          | Exn.Exn exn => Exn.reraise exn)
      end;
    (*these evaluate on the environment: what waits to be compiled is compiled first*)
    fun flushed ({chain, count, kept, left, lthy}: state) =
      {chain = chain, count = count, kept = kept, left = left,
       lthy = lthy |> Local_Theory.background_theory flush |> reinit}: state;
    fun go [] st = st
      | go ([CAcc (a, b, c, d)] :: rest) st = go rest (model_link acc_link "Acc" [a, b, c, d] (flushed st))
      | go ([CPEmpty (a, b)] :: rest) st = go rest (model_link pempty_link "PEmpty" [a, b] (flushed st))
      | go ([CW (a, b, c, d)] :: rest) st = go rest (model_link w_link "WType" [a, b, c, d] (flushed st))
      | go ([CQuot ts] :: rest) st = go rest (quot ts (flushed st))
      | go ([CAx ax] :: rest) st = go rest (axiom ax (flushed st))
      | go ([COps eqs] :: rest) st = go rest (try_natops name eqs (flushed st))
      | go bs st =
          let val (run, rest) = chop_prefix (not o is_ax) bs
          in go rest (commit_rechecked [] run st) end;
  in go batches st end;


(* a module *)

(*plan: the path of the plan, with its lines where the theory declares it (lean_plan)*)
fun gen_load searching (plan: (string * string list option) option) b path lthy0 =
  let
    (*the whole command, from reading the module file (start0), and its processing (start)*)
    val start0 = Timing.start ();
    val name = Binding.name_of b;
    val master = Resources.master_directory (Proof_Context.theory_of lthy0);
    (*trusted: without proofs and without a search, nothing evaluated (lean_trust)*)
    val trusted = Config.get lthy0 trust;
    (*checked: what trusted modules left to be compiled is compiled first (Pending_Compile)*)
    val lthy0 =
      if trusted orelse null (Pending_Compile.get (Proof_Context.theory_of lthy0)) then lthy0
      else lthy0 |> Local_Theory.background_theory flush |> reinit;
    val skip = Config.get lthy0 skip_proofs orelse trusted;
    (*with a plan that is there: only what it lists, and no search; without proofs, the plan
      of the full mode if there is one, and one of its own otherwise*)
    val full_path = Option.map (fn (p, _) => Path.append master (Path.explode p)) plan;
    val full_lines =
      (case (plan, full_path) of
        (SOME (_, SOME lines), _) => SOME lines
      | (_, SOME p) => if File.exists p then SOME (File.read_lines p) else NONE
      | _ => NONE);
    (*Without proofs and with a plan of the full mode, everything it lists is taken, as
      statements: the environment then has the same constants as in the full mode, also the
      ones that only proofs refer to, and a later module can be loaded with its proofs.*)
    val by_full_plan = is_some full_lines;
    (*the module file, read once (its proofs parsed only where they are checked), with its hash*)
    val {consts, sizes, hash = module_hash, ...} =
      Lean_Exec.read_module (Path.append master (Path.explode path));
    val t_read = #elapsed (Timing.result start0);
    (*what a run before certified, by the record of the module (lean_fast_forward)*)
    fun record ext =
      Path.append master (Path.append (Path.explode (Config.get lthy0 plan_dir))
        (Path.basic (Path.implode (Path.base (#1 (Path.split_ext (Path.explode path)))) ^ ext)));
    val verified_tab =
      if not (Config.get lthy0 fast_forward) orelse trusted then Symtab.empty
      else
        (case get_first (fn ext =>
            let val p = record ext in
              if not (File.exists p) then NONE
              else
                (case File.read_lines p of
                  h :: names => if h = module_hash then SOME (Symtab.make_set names) else NONE
                | [] => NONE)
            end) (if skip andalso not (Config.get lthy0 side_proofs) then [".ok.skip", ".ok"] else [".ok"]) of
          SOME tab => tab
        | NONE => Symtab.empty);
    (*the record of this run: what it certifies is added as it is certified (ff_add), also by a
      certification that runs as a future; a record of another module file is replaced*)
    val writes_record = not trusted;
    (*lean_side_proofs: without proofs in the chain, the proofs checked on the side; the records
      are those of the full mode*)
    val side_proofs = skip andalso not trusted andalso Config.get lthy0 side_proofs;
    val this_record = record (if skip andalso not side_proofs then ".ok.skip" else ".ok");
    val _ =
      if not writes_record then ()
      else
        let
          val same =
            File.exists this_record andalso
              (case File.read_lines this_record of h :: _ => h = module_hash | [] => false);
        in
          if same then ()
          else
            Synchronized.change log_lock (fn () =>
              (Isabelle_System.make_directory (Path.dir this_record);
               replace_file this_record (module_hash ^ "\n")))
        end;
    fun ff_add names =
      if not writes_record orelse null names then ()
      else
        Synchronized.change log_lock (fn () =>
          let
            val old =
              (if File.exists this_record then File.read_lines this_record else [module_hash])
                handle IO.Io _ => [module_hash];
            val have = Symtab.make_set old;
          in
            replace_file this_record
              (implode (map (suffix "\n") (old @ filter_out (Symtab.defined have) names)))
          end);
    (*what does not check, kept on the word of the oracle (lean_fast_forward): <module>.fail*)
    val fail_record = record (if skip andalso not side_proofs then ".fail.skip" else ".fail");
    val _ =
      if writes_record then
        Synchronized.change log_lock (fn () => replace_file fail_record (module_hash ^ "\n"))
      else ();
    fun ff_fail names =
      if not writes_record orelse null names then ()
      else
        Synchronized.change log_lock (fn () =>
          let
            val old =
              (if File.exists fail_record then File.read_lines fail_record else [module_hash])
                handle IO.Io _ => [module_hash];
          in replace_file fail_record (implode (map (suffix "\n") (old @ names))) end);
    val refs = refs_of consts;
    val all_cands =
      candidates consts
      |> not (Config.get lthy0 litdefs) ? filter_out (fn CLit _ => true | _ => false)
      (*without proofs: everything as statements, as a module of the chain is checked in full; in
        a search, what is not needed may be left out (lean_keep_all keeps it, for a cone)*)
      |> skip ? (if by_full_plan orelse not (searching orelse Config.get lthy0 search_anew)
                 then no_proofs else statements refs (Config.get lthy0 keep_all));
    val plan_path =
      (case full_path of
        SOME p => if skip andalso not (File.exists p) then SOME (Path.ext "skip" p) else SOME p
      | NONE => NONE);
    val plan_lines =
      if by_full_plan then full_lines
      else
        (case plan_path of
          SOME p => if File.exists p then SOME (File.read_lines p) else NONE
        | NONE => NONE);
    (*a search where it is asked for (lean_search, or the ML function load); otherwise every
      declaration of the plan, or of the module if there is none, has to check. Without proofs the
      plan of the full mode is not searched anew: it is not this mode's*)
    val search =
      not trusted andalso
      (searching orelse Config.get lthy0 search_anew) andalso not (skip andalso by_full_plan);
    val planned = if search then NONE else Option.map Symtab.make_set plan_lines;
    val cands =
      (case planned of
        (*the fact of a definition (lit:D) with the definition, and the recursor of a type (T.rec,
          by its implementation) with the type, also by a plan written before these were
          candidates*)
        SOME names =>
          let
            fun kept n =
              Symtab.defined names n orelse
              (String.isSuffix ".rec" n andalso
                Symtab.defined names (String.substring (n, 0, size n - 4)));
          in
            (*with the proofs checked on the side (lean_side_proofs), also what the plan does not
              have: a plan without proofs need not have what only a proof uses (a matcher, an
              auxiliary definition), nor what did not check when it was written; a statement that
              does not check now is kept on the oracle and recorded as failed*)
            if side_proofs then all_cands
            else filter (fn CLit d => Symtab.defined names d | c => kept (cand_name c)) all_cands
          end
      | NONE => all_cands);
    val not_planned =
      (case planned of
        SOME names =>
          length (filter (fn CLit d => not (Symtab.defined names d)
            | c => not (Symtab.defined names (cand_name c))) all_cands)
      | NONE => 0);

    (*What a run before certified is taken as it is only if what it refers to is there: in this
      module, loaded now; outside it, a constant of the environment.*)
    val here = Symtab.make_set (maps cand_names cands);
    val recorded = filter (fn c => Symtab.defined verified_tab (cand_name c)) cands;
    val outside =
      distinct (op =) (maps (fn c => filter_out (Symtab.defined here) (cand_refs refs c)) recorded);
    val present = Symtab.make_set (filter (chain_has lthy0) outside);
    val verified_cands =
      Symtab.make_set (map cand_name (filter (fn c =>
        forall (fn r => Symtab.defined here r orelse Symtab.defined present r) (cand_refs refs c))
        recorded));
    val verified = Symtab.defined verified_cands;
    val t_records = #elapsed (Timing.result start0);
    val proofs_tab =
      if not side_proofs then Symtab.empty
      else Symtab.make (map_filter (fn c as CThm (n, _, _, _, _) => SOME (n, c) | _ => NONE) (candidates consts));
    (*a proof is parsed when its side check needs it, in that check, and goes to its wire term by
      the numbers of its nodes in the file (ml_proof), not through its HOL term*)
    val ff =
      {verified = verified, add = ff_add, fail = ff_fail,
       side = if side_proofs then SOME (Option.mapPartial ml_proof o Symtab.lookup proofs_tab) else NONE};
    (*batches of the given size; a candidate that is larger than a batch by itself is left out*)
    val limit = Config.get lthy0 (if search then batch_size else plan_batch_size);
    val max = Config.get lthy0 max_size;
    (*the size with sharing that the export gives (the distinct subterms of the declaration, or of
      its statement alone for a theorem without its proof); for a file without it, the terms are
      counted as trees*)
    fun size_of n =
      (case Symtab.lookup sizes n of
        NONE => Symtab.lookup sizes ("Impl." ^ n)   (*a constant with an implementation (Impl.c)*)
      | some => some);
    fun size c =
      (case map_filter size_of (cand_names c) of
        [] =>
          if null (cand_terms c) then 1
          else fold (fn t => fn n => n + size_upto max t) (cand_terms c) 0
      | ns => fold (fn (all, stmt) => fn n => n + (case c of CStmt _ => stmt | _ => all)) ns 0);
    val sized0 = map (fn c => (c, size c)) cands;
    val too_large =
      map_filter (fn (c, n) => if n > max then SOME (cand_name c) else NONE) sized0;
    val sizes = Symtab.make (map (fn (c, n) => (cand_name c, n)) sized0);
    (*the equations for operations on numbers first, with what they need; after the last of
      them the operations are recorded*)
    val sorted =
      map_filter (fn (c, n) => if n > max then NONE else SOME c) sized0
      |> List.partition is_early |> (op @) |> sort_cands refs;
    val last_eq = find_index is_natop_eq (rev sorted);
    val sorted' =
      if last_eq < 0 then sorted
      else
        let val k = length sorted - last_eq
        in
          take k sorted @ [COps (map cand_name (filter is_natop_eq sorted))] @ drop k sorted
        end;
    val sized =
      map (fn c => (c, the_default 0 (Symtab.lookup sizes (cand_name c)))) sorted';
    fun batches [] [] _ = []
      | batches [] cur _ = [rev cur]
      | batches ((c, n) :: rest) cur total =
          if n > max then batches rest cur total
          else if is_axiom c then
            (if null cur then [] else [rev cur]) @ [c] :: batches rest [] 0
          else if total + n > limit andalso not (null cur) then rev cur :: batches rest [c] n
          else if not (null cur) andalso verified (cand_name c) <> verified (cand_name (hd cur)) then
            rev cur :: batches rest [c] n
          else batches rest (c :: cur) (total + n);

    val bs = batches sized [] 0;
    val _ =
      log lthy0 ("Lean module " ^ name ^ ": " ^ string_of_int (length cands) ^ " candidates in " ^
        string_of_int (length bs) ^ " batches" ^
        (if null too_large then "" else "\n  too large: " ^ commas too_large));
    val seconds = Time.fromSeconds (Config.get lthy0 batch_seconds);
    val _ =
      (Lean_Memo.limit := Config.get lthy0 memo_max;
       Lean_Memo.after := Config.get lthy0 memo_after;
       Lean_Memo.evict := Config.get lthy0 memo_evict;
       Lean_Memo.measure := Config.get lthy0 memo_measure;
       Lean_Memo.reset ());
    val prepared = #elapsed (Timing.result start0);
    val start = Timing.start ();
    val res =
      Exn.result (fn () =>
        process name refs ff skip search seconds bs
          {chain = current lthy0, count = 0, kept = 0, left = [], lthy = reinit lthy0}) ();
    val fkey = Context.theory_long_name (Proof_Context.theory_of lthy0);
    val _ = (case res of Exn.Exn _ => (log_flush (); Certify_Futures.cancel fkey) | Exn.Res _ => ());
    val {chain, kept, left, lthy, count, ...} = Exn.release res;
    (*the certifications that run as futures (lean_certify_futures), if the module waits for them*)
    val _ =
      if not (Config.get lthy0 certify_wait) then ()
      else
        (case Certify_Futures.join fkey of
          [] => ()
        | failed => error ("Lean_Module " ^ name ^ ": certifications that failed:\n" ^ cat_lines failed));
    val _ =
      if search then ()
      else if null left andalso null too_large then ()
      (*with the proofs on the side: one that is too large is recorded as failed and left out (what
        refers to it does not check on the side), the module goes on*)
      else if side_proofs andalso null left then
        (log lthy0 ("  too large, left out and recorded as failed: " ^ commas too_large);
         ff_fail too_large)
      else
        error ("Lean_Module " ^ name ^ ": declarations that do not check: " ^
          commas (too_large @ rev left) ^
          "\nTo leave them out for now, search (lean_search), which writes a plan.");
    val left = too_large @ rev left;
    (*a new plan: what was kept. A plan that is there is a dependency of the theory
      (external_file), which must not change while the theory is loaded: the new one is written
      beside it (<plan>.new), to replace it after the build.*)
    val _ =
      (case (search, plan_path) of
        (true, SOME p) =>
          let
            val gone = Symtab.make_set left;
            val target = if File.exists p then Path.ext "new" p else p;
          in
            Isabelle_System.make_directory (Path.dir p);
            File.write_list target
              (map (suffix "\n") (filter_out (Symtab.defined gone) (map cand_name cands)));
            if target = p then () else log lthy0 ("  new plan: " ^ Path.implode target)
          end
      | _ => ());
    val summary =
      "Lean module " ^ quote name ^
        (if trusted then ", trusted" else if skip then ", without proofs" else "") ^ ": " ^
        string_of_int kept ^ " declarations in " ^
        string_of_int count ^ " links, " ^
        (if search then string_of_int (length left) ^ " left out"
         else if is_some planned andalso side_proofs then
           "by the plan, with " ^ string_of_int not_planned ^ " not in it"
         else if is_some planned then
           "by the plan (" ^ string_of_int (length all_cands - length cands) ^ " not in it)"
         else "all of them") ^
        " (" ^ Time.toString (#elapsed (Timing.result start)) ^ "s)";
    val _ = log lthy0 summary;
    (*the tables of the checker's code that outlast an evaluation are emptied*)
    val _ = Lean_Built.clear ();
    val _ =
      log lthy0 ("  prepared in " ^ Time.toString prepared ^ "s (reading " ^ Time.toString t_read ^
        "s, up to the records " ^ Time.toString t_records ^ "s), in all " ^
        Time.toString (#elapsed (Timing.result start0)) ^ "s");
    val n_verified = length (filter (verified o cand_name) cands);
    val _ =
      if n_verified = 0 then ()
      else log lthy0 ("  certified by a run before (lean_fast_forward): " ^ string_of_int n_verified);

    val _ =
      log lthy0 ("  memo tables: at most " ^ string_of_int (! Lean_Memo.max_entries) ^
        " entries" ^ (if ! Lean_Memo.max_contexts > 0 then " in " ^ string_of_int (! Lean_Memo.max_contexts) ^
          " contexts" else "") ^ ", " ^ string_of_int (! Lean_Memo.dropped) ^ " generations dropped" ^
        implode (map (fn l => "\n    " ^ l) (Lean_Memo.report ())));
    val _ = log_flush ();
    val _ =
      writeln (summary ^
        (if null left then ""
         else ":\n" ^ commas (take 60 left) ^ (if length left > 60 then ", ..." else "")));
  in
    lthy
    |> Local_Theory.note ((Binding.suffix_name "_inv" b, []), [#inv chain]) |> snd
    |> Local_Theory.declaration {syntax = false, pervasive = false, pos = \<^here>}
        (fn _ => Chain_Names.map (fold Symtab.insert_set
          (maps cand_names (filter_out (member (op =) left o cand_name) cands))))
    |> Local_Theory.declaration {syntax = false, pervasive = false, pos = \<^here>}
        (fn phi => Data.put (SOME
          {env = Morphism.term phi (#env chain), model = Morphism.term phi (#model chain),
           inv = Morphism.thm phi (#inv chain), wenv = Morphism.term phi (#wenv chain),
           weq = Morphism.thm phi (#weq chain)}))
  end;

(*Why a declaration of a module file is not accepted in the current chain: a smallest
  subterm of its value that has no type, printed to the given depth; or whether the value has
  a type at all and whether that is the stated one.*)
fun diagnose path cname depth ctxt =
  let
    val {env, ...} = current ctxt;
    val master = Resources.master_directory (Proof_Context.theory_of ctxt);
    val cands = candidates (Lean_Exec.read_consts (Path.append master (Path.explode path)));
    val (ty, v) =
      (case find_first (fn c => cand_name c = cname) cands of
        SOME (CThm (_, _, ty, v, _)) => (ty, Lazy.force v)
      | SOME (CDef (_, _, ty, v, _)) => (ty, v)
      | _ => error ("no definition or theorem " ^ quote cname));
    fun tm t = \<^Const>\<open>tm_of_w for \<open>wexpr t\<close>\<close>;
    fun num t = (HOLogic.dest_nat t handle TERM _ => snd (HOLogic.dest_number t));
    fun show d t =
      if d <= 0 then "_" else
      (case t of
        \<^Const_>\<open>BVar for n\<close> => "#" ^ string_of_int (num n)
      | \<^Const_>\<open>FVar for n\<close> => "?" ^ string_of_int (num n)
      | \<^Const_>\<open>Sort for _\<close> => "Sort"
      | \<^Const_>\<open>expr.Const for \<^Const_>\<open>Name for l\<close> _\<close> => HOLogic.dest_literal l
      | \<^Const_>\<open>App for f a\<close> => "(" ^ show d f ^ " " ^ show (d - 1) a ^ ")"
      | \<^Const_>\<open>Lam for A b\<close> => "(fun " ^ show (d - 1) A ^ " => " ^ show (d - 1) b ^ ")"
      | \<^Const_>\<open>ForallE for A b\<close> => "(Pi " ^ show (d - 1) A ^ ", " ^ show (d - 1) b ^ ")"
      | \<^Const_>\<open>LetE for A v b _\<close> =>
          "(let " ^ show (d - 1) A ^ " := " ^ show (d - 1) v ^ "; " ^ show (d - 1) b ^ ")"
      | \<^Const_>\<open>Lit for _\<close> => "<literal>"
      | \<^Const_>\<open>Proj for \<^Const_>\<open>Name for S\<close> i s\<close> =>
          show d s ^ ".(" ^ HOLogic.dest_literal S ^ " " ^ string_of_int (num i) ^ ")"
      | _ => "<?>");
    (*the subterm at the path, with the binders around it, the innermost first (#0)*)
    fun walk [] t bs = (t, bs)
      | walk (i :: p) t bs =
          (case (i, t) of
            (0, \<^Const_>\<open>App for f _\<close>) => walk p f bs
          | (1, \<^Const_>\<open>App for _ a\<close>) => walk p a bs
          | (0, \<^Const_>\<open>Lam for A _\<close>) => walk p A bs
          | (1, \<^Const_>\<open>Lam for A b\<close>) => walk p b (A :: bs)
          | (0, \<^Const_>\<open>ForallE for A _\<close>) => walk p A bs
          | (1, \<^Const_>\<open>ForallE for A b\<close>) => walk p b (A :: bs)
          | (0, \<^Const_>\<open>LetE for A _ _ _\<close>) => walk p A bs
          | (1, \<^Const_>\<open>LetE for _ v _ _\<close>) => walk p v bs
          | (2, \<^Const_>\<open>LetE for A _ b _\<close>) => walk p b (A :: bs)
          | (0, \<^Const_>\<open>Proj for _ _ s\<close>) => walk p s bs
          | _ => (t, bs));
    fun binders bs =
      map_index (fn (k, A) => "  #" ^ string_of_int k ^ " : " ^ show depth A) (take 4 bs)
      |> cat_lines;
    val res =
      Code_Evaluation.dynamic_value_strict ctxt
        \<^Const>\<open>diag for \<open>HOLogic.mk_number \<^Type>\<open>nat\<close> 100000\<close> env \<^Const>\<open>cnil\<close> \<open>tm v\<close>\<close>;
  in
    (case res of
      \<^Const_>\<open>Some _ for p\<close> =>
        let
          val path = map num (HOLogic.dest_list p);
          val (t, bs) = walk path v [];
        in
          writeln (cname ^ ": no type for the subterm at " ^ commas (map string_of_int path) ^
            "\n" ^ show depth t ^ "\nunder the binders\n" ^ binders bs)
        end
    | _ =>
        let
          val top =
            Code_Evaluation.dynamic_value_strict ctxt \<^Const>\<open>diag_top for env \<open>tm v\<close> \<open>tm ty\<close>\<close>;
        in
          writeln (cname ^ ": every subterm has a type; (value has a type, it is the stated one) = " ^
            Syntax.string_of_term ctxt top)
        end)
  end;

(*Why a declaration is not accepted, one level further than diagnose: at the subterm that has no
  type (an application), the innermost pair of subterms of the type of the argument and the
  domain of the function that are not definitionally equal (diag_eq), printed to the given
  depth.*)
fun diagnose_eq path cname depth ctxt =
  let
    val {env, ...} = current ctxt;
    val master = Resources.master_directory (Proof_Context.theory_of ctxt);
    val cands = candidates (Lean_Exec.read_consts (Path.append master (Path.explode path)));
    val v =
      (case find_first (fn c => cand_name c = cname) cands of
        SOME (CThm (_, _, _, v, _)) => Lazy.force v
      | SOME (CDef (_, _, _, v, _)) => v
      | _ => error ("no definition or theorem " ^ quote cname));
    fun tm t = \<^Const>\<open>tm_of_w for \<open>wexpr t\<close>\<close>;
    fun num t = (HOLogic.dest_nat t handle TERM _ => snd (HOLogic.dest_number t));
    fun show d t =
      if d <= 0 then "_" else
      (case t of
        \<^Const_>\<open>BVar for n\<close> => "#" ^ string_of_int (num n)
      | \<^Const_>\<open>FVar for n\<close> => "?" ^ string_of_int (num n)
      | \<^Const_>\<open>Sort for _\<close> => "Sort"
      | \<^Const_>\<open>expr.Const for \<^Const_>\<open>Name for l\<close> _\<close> => HOLogic.dest_literal l
      | \<^Const_>\<open>App for f a\<close> => "(" ^ show d f ^ " " ^ show (d - 1) a ^ ")"
      | \<^Const_>\<open>Lam for A b\<close> => "(fun " ^ show (d - 1) A ^ " => " ^ show (d - 1) b ^ ")"
      | \<^Const_>\<open>ForallE for A b\<close> => "(Pi " ^ show (d - 1) A ^ ", " ^ show (d - 1) b ^ ")"
      | \<^Const_>\<open>LetE for A v b _\<close> =>
          "(let " ^ show (d - 1) A ^ " := " ^ show (d - 1) v ^ "; " ^ show (d - 1) b ^ ")"
      | \<^Const_>\<open>Lit for _\<close> => "<literal>"
      | \<^Const_>\<open>Proj for \<^Const_>\<open>Name for S\<close> i s\<close> =>
          show d s ^ ".(" ^ HOLogic.dest_literal S ^ " " ^ string_of_int (num i) ^ ")"
      | _ => "<?>");
    val res =
      Code_Evaluation.dynamic_value_strict ctxt \<^Const>\<open>diag_eq_top for env \<open>tm v\<close>\<close>;
  in
    (case res of
      \<^Const_>\<open>Some _ for \<open>\<^Const_>\<open>Pair _ _ for t \<open>\<^Const_>\<open>Pair _ _ for a b\<close>\<close>\<close>\<close>\<close> =>
        writeln (cname ^ ": at\n" ^ show depth t ^ "\nthe type of the argument and the domain differ at\n  " ^
          show depth a ^ "\n  " ^ show depth b)
    | _ => writeln (cname ^ ": every subterm has a type"))
  end;

(*How long the check of a declaration takes in the current environment (for finding out why
  something is slow in one environment and not in another): the value is inferred and compared
  with the type, as by diag_top. The result and the time are printed.*)
fun time_check path cname ctxt =
  let
    val {env, ...} = current ctxt;
    val master = Resources.master_directory (Proof_Context.theory_of ctxt);
    val cands = candidates (Lean_Exec.read_consts (Path.append master (Path.explode path)));
    val (ty, v) =
      (case find_first (fn c => cand_name c = cname) cands of
        SOME (CThm (_, _, ty, v, _)) => (ty, Lazy.force v)
      | SOME (CDef (_, _, ty, v, _)) => (ty, v)
      | _ => error ("no definition or theorem " ^ quote cname));
    fun tm t = \<^Const>\<open>tm_of_w for \<open>wexpr t\<close>\<close>;
    val t = \<^Const>\<open>diag_top for env \<open>tm v\<close> \<open>tm ty\<close>\<close>;
    val start = Timing.start ();
    val res = Code_Evaluation.dynamic_value_strict ctxt t;
    val time = Timing.result start;
  in
    writeln (cname ^ ": " ^ Syntax.string_of_term ctxt res ^ " in " ^
      Time.toString (#elapsed time) ^ "s")
  end;

fun load b path = gen_load true NONE b path;
fun load_plan b path plan = gen_load false (SOME (plan, NONE)) b path;


(* the commands: modules and plans as files of the theory *)

(*The plan declared for the next module (lean_plan): its path and lines.*)
structure Pending_Plan = Theory_Data
(
  type T = (string * string list) option
  val empty = NONE
  fun merge (a, _) = a
);

(*lean_plan "p": the plan of the next lean_module. The file is one of the theory's (a load
  command), so that a change to it is a change to the theory.*)
val _ =
  Outer_Syntax.local_theory \<^command_keyword>\<open>lean_plan\<close> "the plan for the next Lean module"
    (Resources.parse_file >> (fn get_file => fn lthy =>
      let val {src_path, lines, ...}: Token.file = get_file (Proof_Context.theory_of lthy) in
        lthy |> Local_Theory.background_theory
          (Pending_Plan.put (SOME (Path.implode src_path, lines)))
      end));

(*lean_module "m.sexp": the module file m.sexp as the next links of the chain, named m (with
  dots as underscores), by the plan declared before it if there is one; the file is one of the
  theory's, as for lean_plan.*)
val _ =
  Outer_Syntax.local_theory \<^command_keyword>\<open>lean_module\<close> "load a Lean module into the chain"
    (Resources.parse_file >> (fn get_file => fn lthy =>
      let
        val thy = Proof_Context.theory_of lthy;
        val {src_path, ...}: Token.file = get_file thy;
        val name =
          String.translate (fn #"." => "_" | c => String.str c)
            (Path.implode (Path.base (#1 (Path.split_ext src_path))));
        (*without a declared plan: a search writes its plan to the plan directory. Trusted
          (lean_trust), or without a search: the newest plan of the module there, if any, or
          all of the module. Without proofs the plans of that mode first; with proofs those of
          the full mode first, else the plan without proofs: what checks by its statement is
          what has proofs to check.*)
        val base = Path.implode (Path.base (#1 (Path.split_ext src_path)));
        val master = Resources.master_directory thy;
        val skip = Config.get lthy skip_proofs orelse Config.get lthy trust;
        val search_plan =
          SOME (Path.implode (Path.append (Path.explode (Config.get lthy plan_dir))
            (Path.basic (base ^ ".plan"))), NONE);
        val trusted_plan =
          if not (Config.get lthy trust) andalso Config.get lthy search_anew then NONE
          else
            get_first (fn ext =>
              let
                val p = Path.append (Path.explode (Config.get lthy plan_dir)) (Path.basic (base ^ ext));
                val full = Path.append master p;
              in if File.exists full then SOME (Path.implode p, SOME (File.read_lines full)) else NONE end)
            (if skip then [".plan.skip.new", ".plan.skip", ".plan.new", ".plan"]
             else [".plan.new", ".plan", ".plan.skip.new", ".plan.skip"]);
        val declared = Pending_Plan.get thy;
        val plan =
          (case declared of
            SOME (p, lines) => SOME (p, SOME lines)
          | NONE =>
              if is_some trusted_plan then trusted_plan
              else if Config.get lthy search_anew then search_plan
              else NONE);
        val load = gen_load false plan (Binding.name name) (Path.implode src_path);
        (*if the module does not check by its plan (lean_fallback_search): searched instead*)
        fun load_or_search lthy1 =
          if not (Config.get lthy1 fallback_search) orelse Config.get lthy1 search_anew orelse
            Config.get lthy1 trust orelse is_some declared
          then load lthy1
          else
            (case Exn.result load lthy1 of
              Exn.Res lthy2 => lthy2
            | Exn.Exn exn =>
                if Exn.is_interrupt exn then Exn.reraise exn
                else
                  let
                    val msg = (case exn of ERROR msg => msg | _ => Runtime.exn_message exn);
                    val _ =
                      log lthy1 ("Lean module " ^ name ^ " does not check by its plan, searched:\n  " ^
                        String.extract (msg, 0, SOME (Int.min (size msg, 1500))));
                  in gen_load true search_plan (Binding.name name) (Path.implode src_path) lthy1 end);
      in
        lthy
        |> Local_Theory.background_theory (Pending_Plan.put NONE)
        |> load_or_search
      end));

end;
