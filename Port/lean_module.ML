(*  Lean modules, loaded one after the other like theories.

    The environment is a chain: an environment and a model with the theorem that the model is
    valid (CIC_Model_Ext.inv). load b path extends the chain by the module exported at path
    (lean/Modules.lean), under the name b. The declarations of the module are taken in the
    order of the file, in batches. For a batch:
      - one evaluation finds which declarations check, each on top of the chain and of the
        ones before it that do (CIC_Entries.accepted);
      - those become entries: definitions and structures with their bodies, theorems with
        their statements only. The entries are defined as a constant, in the form of CIC_Wire,
        and compiled into an ML structure (code_reflect), so that later evaluations cost no
        code generation for them;
      - one more evaluation proves that the entries check, given the proofs of the theorems
        among them (CIC_Entries.ok_entries), and with that the model extended by the entries
        is valid (inv_entries).
    The proof terms occur in the terms of these two evaluations and in the theorem that the
    second one yields, and nowhere else: no constant is defined for them, and the compiled
    entries do not have them. A later proof that uses a theorem refers to it by name, and
    finds its statement in the environment.

    A declaration that does not check is left out, and so is then whatever depends on it; that
    is how what the model does not support is passed over, and why modules can be skipped. A
    batch whose evaluation fails or takes too long is split, down to single declarations.

    current ctxt: the chain so far.
*)

signature LEAN_MODULE =
sig
  type chain = {env: term, model: term, inv: thm}
  val current: Proof.context -> chain
  val batch_size: int Config.T
  val batch_seconds: int Config.T
  val load: binding -> string -> local_theory -> local_theory
end;

structure Lean_Module: LEAN_MODULE =
struct

type chain = {env: term, model: term, inv: thm};

structure Data = Generic_Data
(
  type T = chain option
  val empty = NONE
  fun merge (SOME c, _) = SOME c
    | merge (NONE, c) = c
);

fun current ctxt =
  (case Data.get (Context.Proof ctxt) of
    SOME c => c
  | NONE => {env = \<^Const>\<open>base_senv\<close>, model = \<^Const>\<open>base_model\<close>, inv = @{thm inv_base}});

(*the size of a batch, in nodes of its terms, and the time one evaluation of it may take*)
val batch_size = Attrib.setup_config_int \<^binding>\<open>lean_batch_size\<close> (K 30000);
val batch_seconds = Attrib.setup_config_int \<^binding>\<open>lean_batch_seconds\<close> (K 30);
(*a file to which progress is written, one line per evaluation; none if empty*)
val log_file = Attrib.setup_config_string \<^binding>\<open>lean_module_log\<close> (K "");


(* candidates *)

(*name, universe parameters, type, and: body with height; or constructor with its type and
  the numbers of parameters and fields; or proof*)
datatype cand =
    CDef of string * string list * term * term * int option
  | CStruct of string * string * string list * term * term * int * int
  | CThm of string * string list * term * term;

fun cand_name (CDef (c, _, _, _, _)) = c
  | cand_name (CStruct (c, _, _, _, _, _, _)) = c
  | cand_name (CThm (c, _, _, _)) = c;

fun cand_terms (CDef (_, _, ty, v, _)) = [ty, v]
  | cand_terms (CStruct (_, _, _, ty, cty, _, _)) = [ty, cty]
  | cand_terms (CThm (_, _, ty, v)) = [ty, v];

(*the number of nodes, counted up to the limit; a name counts as one*)
fun size_upto limit t =
  let
    fun go \<^Const_>\<open>Name for _\<close> n = n + 1
      | go (f $ x) n = if n > limit then n else go x (go f (n + 1))
      | go _ n = n + 1;
  in go t 0 end;

fun is_impl c = String.isPrefix "Impl." c;
fun unimpl c = if is_impl c then String.extract (c, 5, NONE) else c;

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
      | Lean_Exec.Thm v => SOME (CThm (name, lparams, ty, v))
      | Lean_Exec.Opaq v => SOME (CDef (name, lparams, ty, v, NONE))
      | Lean_Exec.Ind {nparams, nindices = 0, ctors = [ctor], is_rec = false} =>
          (case Symtab.lookup tab ctor of
            SOME {ty = cty, kind = Lean_Exec.Ctor {nfields, ...}, ...} =>
              SOME (CStruct (name, ctor, lparams, ty, cty, nparams, nfields))
          | _ => NONE)
      | _ => NONE);
    fun cand (c as {name, lparams, ty, kind, ...}: Lean_Exec.const) =
      if is_impl name then
        if Symtab.defined tab (unimpl name) then NONE else plain (unimpl name) c
      else
        let
          fun other v =
            (case kind of
              Lean_Exec.Thm _ => SOME (CThm (name, lparams, ty, v))
            | _ => SOME (CDef (name, lparams, ty, v, NONE)));
        in
          (case Option.map #kind (Symtab.lookup tab ("Impl." ^ name)) of
            SOME (Lean_Exec.Def (v, h)) => SOME (CDef (name, lparams, ty, v, SOME (height h)))
          | SOME (Lean_Exec.Thm v) => other v
          | SOME (Lean_Exec.Opaq v) => other v
          | _ => plain name c)
        end;
  in map_filter cand consts end;


(* order *)

(*The candidates in an order in which each comes after the candidates it refers to, as far as
  that is possible; otherwise as given. The export lists declarations by dependency, but an
  implementation may use what the constant it stands in for does not.*)
fun sort_cands cands =
  let
    fun add_names \<^Const_>\<open>Name for l\<close> =
          (case try HOLogic.dest_literal l of
            SOME c => Symtab.insert_set (unimpl c)
          | NONE => I)
      | add_names (f $ x) = add_names f #> add_names x
      | add_names _ = I;
    fun own (c as CStruct (name, ctor, _, _, _, _, _)) = [(name, c), (ctor, c)]
      | own c = [(cand_name c, c)];
    val tab = Symtab.make (maps own cands);
    fun visit c (seen, acc) =
      if Symtab.defined seen (cand_name c) then (seen, acc)
      else
        let
          val deps = Symtab.keys (fold add_names (cand_terms c) Symtab.empty);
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
  | entry_tm (CThm (c, ps, ty, _)) =
      \<^Const>\<open>EThm for \<open>HOLogic.mk_tuple [Lean_Exec.mk_name c, names ps, tm ty]\<close>\<close>;

fun proof_tm (CThm (_, _, _, v)) = SOME (tm v)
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
  | wire_tm (CThm (c, ps, ty, _)) =
      \<^Const>\<open>WThm for \<open>lit_of_name c\<close> \<open>lits ps\<close> \<open>wexpr ty\<close>\<close>;


(* a batch *)

type state =
  {chain: chain, count: int, kept: int, left: string list, lthy: local_theory};

(*progress, to the file given by lean_module_log: the lines so far, written anew each time*)
val log_lines = Synchronized.var "Lean_Module.log" ([]: string list);
fun log_reset () = Synchronized.change log_lines (K []);
fun log ctxt line =
  if Config.get ctxt log_file = "" then ()
  else
    Synchronized.change log_lines (fn lines =>
      let
        val lines' = line :: lines;
        val _ =
          File.write_list (Path.explode (Config.get ctxt log_file))
            (map (suffix "\n") (rev lines'));
      in lines' end);

val reinit = Local_Theory.exit_global #> Named_Target.theory_init;

(*which of the candidates check; NONE if that cannot be evaluated in time*)
fun flags seconds lthy env cands =
  let
    val t =
      \<^Const>\<open>accepted for env \<open>HOLogic.mk_list entryT (map entry_tm cands)\<close>
        \<open>HOLogic.mk_list tmT (map_filter proof_tm cands)\<close>\<close>;
  in
    (case Exn.result (Timeout.apply seconds (Code_Evaluation.dynamic_value_strict lthy)) t of
      Exn.Res res =>
        SOME (map (fn \<^Const_>\<open>True\<close> => true | _ => false) (HOLogic.dest_list res))
    | Exn.Exn exn => if Exn.is_interrupt exn then Exn.reraise exn else NONE)
  end;

(*the candidates, which all check, as the next link of the chain*)
fun commit name cands ({chain = {env, model, inv}, count, kept, left, lthy}: state) : state =
  let
    fun nm s = name ^ "_" ^ string_of_int count ^ "_" ^ s;
    val thy0 = Proof_Context.theory_of lthy;
    fun const s T = Const (Sign.full_name thy0 (Binding.name (nm s)), T);

    (*the entries, in the types of CIC_Wire, with repeated expressions as constants of their
      own; compiled, and from then on taken from the compiled structure*)
    val wire = const "wire" (HOLogic.listT wentryT);
    val defs =
      Lean_Exec.share wexprT (Config.get lthy Lean_Exec.share_min)
        (fn k => (Binding.name (nm ("w" ^ string_of_int k)), const ("w" ^ string_of_int k) wexprT))
        [(Binding.name (nm "wire"), HOLogic.listT wentryT,
          HOLogic.mk_list wentryT (map wire_tm cands))];
    val entries = const "entries" (HOLogic.listT entryT);
    val env' = const "env" \<^typ>\<open>senv\<close>;
    val model' = const "model" \<^typ>\<open>model\<close>;
    val defs' =
      [(Binding.name (nm "entries"), \<^Const>\<open>map wentryT entryT for \<^Const>\<open>entry_of_w\<close> wire\<close>),
       (Binding.name (nm "env"), \<^Const>\<open>foldl \<^typ>\<open>senv\<close> entryT for \<^Const>\<open>ext_entry\<close> env entries\<close>),
       (Binding.name (nm "model"),
        \<^Const>\<open>foldl \<^typ>\<open>model\<close> entryT for \<^Const>\<open>add_entry\<close> model entries\<close>)];
    fun add_defs ds thy =
      let
        val thy1 = Sign.add_consts (map (fn (b, T, _) => (b, T, NoSyn)) ds) thy;
      in
        thy1 |> fold_map (fn (b, T, rhs) =>
          Global_Theory.add_def
            (Thm.def_binding b, Logic.mk_equals (Const (Sign.full_name thy0 b, T), rhs))) ds
      end;
    (*everything in one update of the theory; the equations of the last three definitions*)
    fun define_all thy =
      let
        val (eqs, thy1) = add_defs defs thy;
        val cs = map (fn (b, _, _) => Sign.full_name thy0 b) defs;
        val (eqs', thy2) =
          thy1
          |> Code.declare_default_eqns_global (map (rpair true) eqs)
          |> Code_Runtime.code_reflect [] [dest_Const_name wire]
              ("Lean_Module_" ^ name ^ "_" ^ string_of_int count) NONE
          |> fold Code.declare_unimplemented_global cs
          |> add_defs (map (fn (b, rhs) => (b, fastype_of rhs, rhs)) defs');
      in (eqs', Code.declare_default_eqns_global (map (rpair true) (take 2 eqs')) thy2) end;
    val (eqs', lthy1) = lthy |> Local_Theory.background_theory_result define_all ||> reinit;
    val [_, env_def, model_def] = map (Thm.transfer' lthy1) eqs';

    (*the entries check, given the proofs; so the model is valid*)
    val ok =
      Goal.prove lthy1 [] []
        (HOLogic.mk_Trueprop
          \<^Const>\<open>ok_entries for env entries \<open>HOLogic.mk_list tmT (map_filter proof_tm cands)\<close>\<close>)
        (fn {context = ctxt, ...} => Lean_Port.eval_tac ctxt 1);
    val inv' = Local_Defs.fold lthy1 [env_def, model_def] (@{thm inv_entries} OF [inv, ok]);
    val lthy4 = lthy1;
  in
    {chain = {env = env', model = model', inv = inv'}, count = count + 1,
     kept = kept + length cands, left = left, lthy = lthy4}
  end;

(*seconds: the time one evaluation of these candidates may take. If it fails or takes longer,
  the candidates are tried in two halves, each with half the time but at least 3 seconds; a
  single candidate is then left out.*)
fun process _ _ [] st = st
  | process name seconds cands (st as {chain, count, kept, left, lthy}: state) =
      let
        val start = Timing.start ();
        val res = flags seconds lthy (#env chain) cands;
        fun elapsed () = Time.toString (#elapsed (Timing.result start)) ^ "s";
        val here = string_of_int (length cands) ^ " from " ^ cand_name (hd cands);
      in
        (case res of
          SOME fl =>
            let
              val ok = map_filter (fn (c, b) => if b then SOME c else NONE) (cands ~~ fl);
              val no =
                map_filter (fn (c, b) => if b then NONE else SOME (cand_name c)) (cands ~~ fl);
              val st' =
                {chain = chain, count = count, kept = kept, left = rev no @ left, lthy = lthy};
              val t1 = elapsed ();
              val st'' = if null ok then st' else commit name ok st';
              val _ =
                log lthy (here ^ ": " ^ string_of_int (length ok) ^ " check (" ^ t1 ^
                  ", done after " ^ elapsed () ^ ")" ^
                  (if null no then "" else "\n  rejected: " ^ commas no));
            in st'' end
        | NONE =>
            (case cands of
              [c] =>
                (log lthy ("no result in " ^ elapsed () ^ ", left out: " ^ cand_name c);
                 {chain = chain, count = count, kept = kept, left = cand_name c :: left,
                  lthy = lthy})
            | _ =>
                let
                  val _ = log lthy (here ^ ": no result in " ^ elapsed () ^ ", splitting");
                  val (cands1, cands2) = chop (length cands div 2) cands;
                  val seconds' = Time.max (Time.fromSeconds 3, Time.scale 0.5 seconds);
                in st |> process name seconds' cands1 |> process name seconds' cands2 end))
      end;


(* a module *)

fun load b path lthy0 =
  let
    val name = Binding.name_of b;
    val master = Resources.master_directory (Proof_Context.theory_of lthy0);
    val cands = candidates (Lean_Exec.read_consts (Path.append master (Path.explode path)));

    (*batches of the given size; a candidate that is larger than a batch by itself is left out*)
    val limit = Config.get lthy0 batch_size;
    fun size c = fold (fn t => fn n => n + size_upto limit t) (cand_terms c) 0;
    val sized0 = map (fn c => (c, size c)) cands;
    val too_large =
      map_filter (fn (c, n) => if n > limit then SOME (cand_name c) else NONE) sized0;
    val sizes = Symtab.make (map (fn (c, n) => (cand_name c, n)) sized0);
    val sized =
      sort_cands (map_filter (fn (c, n) => if n > limit then NONE else SOME c) sized0)
      |> map (fn c => (c, the (Symtab.lookup sizes (cand_name c))));
    fun batches [] [] _ = []
      | batches [] cur _ = [rev cur]
      | batches ((c, n) :: rest) cur total =
          if n > limit then batches rest cur total
          else if total + n > limit andalso not (null cur) then rev cur :: batches rest [c] n
          else batches rest (c :: cur) (total + n);

    val bs = batches sized [] 0;
    val _ = log_reset ();
    val _ =
      log lthy0 ("Lean module " ^ name ^ ": " ^ string_of_int (length cands) ^ " candidates in " ^
        string_of_int (length bs) ^ " batches" ^
        (if null too_large then "" else "\n  too large: " ^ commas too_large));
    val seconds = Time.fromSeconds (Config.get lthy0 batch_seconds);
    val start = Timing.start ();
    val {chain, kept, left, lthy, count, ...} =
      fold (process name seconds) bs
        {chain = current lthy0, count = 0, kept = 0, left = [], lthy = reinit lthy0};
    val left = too_large @ rev left;
    val summary =
      "Lean module " ^ quote name ^ ": " ^ string_of_int kept ^ " declarations in " ^
        string_of_int count ^ " links, " ^ string_of_int (length left) ^ " left out (" ^
        Time.toString (#elapsed (Timing.result start)) ^ "s)";
    val _ = log lthy0 summary;
    val _ =
      writeln (summary ^
        (if null left then ""
         else ":\n" ^ commas (take 60 left) ^ (if length left > 60 then ", ..." else "")));
  in
    lthy
    |> Local_Theory.note ((Binding.suffix_name "_inv" b, []), [#inv chain]) |> snd
    |> Local_Theory.declaration {syntax = false, pervasive = false, pos = \<^here>}
        (fn phi => Data.put (SOME
          {env = Morphism.term phi (#env chain), model = Morphism.term phi (#model chain),
           inv = Morphism.thm phi (#inv chain)}))
  end;

end;
