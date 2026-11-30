(*  Importer and driver for the executable checker of CIC_Exec.thy.

    "import" reads Lean kernel declarations dumped by lean/Dump.lean (S-expressions, read with
    the SMT-LIB reader of HOL) and defines a constant of type cenv, plus the list of
    declarations to check. Every type, value and rule side gets its own constant.

    "compile" generates code for the checker on that environment once; "check" then runs it,
    declaration by declaration, under a time limit.
*)

signature LEAN_EXEC =
sig
  datatype hint = Opaque | Abbrev | Regular of int
  datatype kind =
      Axiom | Quot
    | Def of term * hint | Thm of term | Opaq of term
    | Ind of {nparams: int, nindices: int, ctors: string list, is_rec: bool}
    | Ctor of {induct: string, nparams: int, nfields: int}
    | Rec of {nparams: int, nindices: int, nmotives: int, nminors: int, k: bool,
        rules: (string * int) list}
  type const = {name: string, lparams: string list, ty: term, kind: kind}
  type env = {name: string, term: term, decls: term, consts: const list}
  val mk_name: string -> term
  val dest_name: term -> string
  val read_consts: Path.T -> const list
  val read_consts_sized: Path.T -> const list * int Symtab.table
  val share_min: int Config.T
  val share: typ -> int -> (int -> binding * term) -> (binding * typ * term) list ->
    (binding * typ * term) list
  val import: binding -> Path.T -> local_theory -> local_theory
  val get: Proof.context -> string -> env
  val register: string -> (int -> bool) * (int -> bool) -> unit
  val compile: Proof.context -> string -> unit
  datatype result = Ok | Failed of string | Timeout
  val check_decl: {seconds: int} -> string -> int -> result * Time.time
  val check: Proof.context -> {seconds: int, verbose: bool} -> string -> string list
end;

structure Lean_Exec : LEAN_EXEC =
struct

datatype hint = Opaque | Abbrev | Regular of int

datatype kind =
    Axiom | Quot
  | Def of term * hint | Thm of term | Opaq of term
  | Ind of {nparams: int, nindices: int, ctors: string list, is_rec: bool}
  | Ctor of {induct: string, nparams: int, nfields: int}
  | Rec of {nparams: int, nindices: int, nmotives: int, nminors: int, k: bool,
      rules: (string * int) list}

type const = {name: string, lparams: string list, ty: term, kind: kind}

type env = {name: string, term: term, decls: term, consts: const list}


(* HOL terms *)

val natT = HOLogic.natT
val nameT = \<^typ>\<open>name\<close>
val levelT = \<^typ>\<open>level\<close>
val exprT = \<^typ>\<open>expr\<close>

(*A name is a string literal, which holds 7-bit characters only: other bytes of a name (UTF-8)
  are written as their codes between two characters that do not occur in Lean names otherwise.*)
val ascii_name =
  String.translate (fn c =>
    if Char.ord c < 128 then String.str c
    else "\^A" ^ Int.toString (Char.ord c) ^ "\^B")
fun mk_name s = \<^Const>\<open>Name for \<open>HOLogic.mk_literal (ascii_name s)\<close>\<close>
fun dest_name \<^Const_>\<open>Name for s\<close> = HOLogic.dest_literal s
  | dest_name t = raise TERM ("dest_name", [t])
val mk_nat = HOLogic.mk_number natT
fun mk_names ns = HOLogic.mk_list nameT (map mk_name ns)
fun mk_levels ls = HOLogic.mk_list levelT ls
fun mk_param p = \<^Const>\<open>level.Param for \<open>mk_name p\<close>\<close>
fun mk_bvar i = \<^Const>\<open>BVar for \<open>mk_nat i\<close>\<close>
fun mk_const c ls = \<^Const>\<open>expr.Const for \<open>mk_name c\<close> \<open>mk_levels ls\<close>\<close>
fun mk_app f a = \<^Const>\<open>App for f a\<close>
fun mk_apps f xs = fold (fn a => fn f => mk_app f a) xs f

fun mk_map_of kT vT kvs =
  let val pT = HOLogic.mk_prodT (kT, vT) in
    Const (\<^const_name>\<open>map_of\<close>, HOLogic.listT pT --> kT --> Type (\<^type_name>\<open>option\<close>, [vT])) $
      HOLogic.mk_list pT (map HOLogic.mk_prod kvs)
  end

fun mk_option T NONE = Const (\<^const_name>\<open>None\<close>, Type (\<^type_name>\<open>option\<close>, [T]))
  | mk_option T (SOME t) = Const (\<^const_name>\<open>Some\<close>, T --> Type (\<^type_name>\<open>option\<close>, [T])) $ t


(* reading the dump *)

fun bad what t = error ("Lean_Exec: bad " ^ what ^ ": " ^ SMTLIB.str_of t)

fun str (SMTLIB.Str s) = s
  | str (t as SMTLIB.S (SMTLIB.Sym "u" :: bs)) =
      String.implode (map (fn SMTLIB.Num b => Char.chr b | _ => bad "string" t) bs)
  | str t = bad "string" t

fun num (SMTLIB.Num n) = n
  | num t = bad "number" t

fun list (SMTLIB.S ts) = ts
  | list t = bad "list" t

type raw =
 {levels: term Inttab.table,
  exprs: term Inttab.table,
  consts: const list,  (*reversed*)
  rhss: term Symtab.table,  (*right-hand sides of recursor rules, by rule key*)
  sizes: int Symtab.table}  (*the sizes of declarations with sharing, as the exporter counts them*)

fun rule_key (r, c) = r ^ "|" ^ c

fun read_item item ({levels, exprs, consts, rhss, sizes}: raw) : raw =
  let
    fun lev i = (case Inttab.lookup levels i of SOME l => l | NONE => bad "level reference" item)
    fun exp i = (case Inttab.lookup exprs i of SOME e => e | NONE => bad "expression reference" item)
    fun add_level i l =
      {levels = Inttab.update (i, l) levels, exprs = exprs, consts = consts, rhss = rhss, sizes = sizes}
    fun add_expr i e =
      {levels = levels, exprs = Inttab.update (i, e) exprs, consts = consts, rhss = rhss, sizes = sizes}
    fun add_const n ps ty kind =
      {levels = levels, exprs = exprs, rhss = rhss, sizes = sizes,
       consts = {name = str n, lparams = map str (list ps), ty = exp (num ty), kind = kind} :: consts}
    open SMTLIB
  in
    (case item of
      S [Sym "L", Num i, Sym "zero"] => add_level i \<^Const>\<open>level.Zero\<close>
    | S [Sym "L", Num i, Sym "succ", Num a] => add_level i \<^Const>\<open>level.Succ for \<open>lev a\<close>\<close>
    | S [Sym "L", Num i, Sym "max", Num a, Num b] =>
        add_level i \<^Const>\<open>level.Max for \<open>lev a\<close> \<open>lev b\<close>\<close>
    | S [Sym "L", Num i, Sym "imax", Num a, Num b] =>
        add_level i \<^Const>\<open>level.IMax for \<open>lev a\<close> \<open>lev b\<close>\<close>
    | S [Sym "L", Num i, Sym "param", p] => add_level i (mk_param (str p))
    | S [Sym "E", Num i, Sym "bvar", Num k] => add_expr i (mk_bvar k)
    | S [Sym "E", Num i, Sym "sort", Num l] => add_expr i \<^Const>\<open>Sort for \<open>lev l\<close>\<close>
    | S [Sym "E", Num i, Sym "const", n, ls] =>
        add_expr i (mk_const (str n) (map (lev o num) (list ls)))
    | S [Sym "E", Num i, Sym "app", Num f, Num a] => add_expr i (mk_app (exp f) (exp a))
    | S [Sym "E", Num i, Sym "lam", Num t, Num b] =>
        add_expr i \<^Const>\<open>Lam for \<open>exp t\<close> \<open>exp b\<close>\<close>
    | S [Sym "E", Num i, Sym "pi", Num t, Num b] =>
        add_expr i \<^Const>\<open>ForallE for \<open>exp t\<close> \<open>exp b\<close>\<close>
    | S [Sym "E", Num i, Sym "let", Num t, Num v, Num b, Num nd] =>
        add_expr i
          \<^Const>\<open>LetE for \<open>exp t\<close> \<open>exp v\<close> \<open>exp b\<close> \<open>if nd = 1 then \<^Const>\<open>True\<close> else \<^Const>\<open>False\<close>\<close>\<close>
    | S [Sym "E", Num i, Sym "natlit", Num n] =>
        add_expr i \<^Const>\<open>Lit for \<^Const>\<open>literal.Nat for \<open>mk_nat n\<close>\<close>\<close>
    | S [Sym "E", Num i, Sym "strlit", s] =>
        add_expr i \<^Const>\<open>Lit for \<^Const>\<open>literal.String for \<open>HOLogic.mk_string (str s)\<close>\<close>\<close>
    | S [Sym "E", Num i, Sym "proj", n, Num k, Num e] =>
        add_expr i \<^Const>\<open>Proj for \<open>mk_name (str n)\<close> \<open>mk_nat k\<close> \<open>exp e\<close>\<close>
    | S [Sym "axiom", n, ps, ty] => add_const n ps ty Axiom
    | S [Sym "quot", n, ps, ty] => add_const n ps ty Quot
    | S [Sym "def", n, ps, ty, Num v, h] =>
        add_const n ps ty
          (Def (exp v,
            (case h of
              Sym "opaque" => Opaque
            | Sym "abbrev" => Abbrev
            | Num k => Regular k
            | _ => bad "hint" item)))
    | S [Sym "thm", n, ps, ty, Num v] => add_const n ps ty (Thm (exp v))
    | S [Sym "opaque", n, ps, ty, Num v] => add_const n ps ty (Opaq (exp v))
    | S [Sym "ind", n, ps, ty, Num np, Num ni, cs, Num r] =>
        add_const n ps ty
          (Ind {nparams = np, nindices = ni, ctors = map str (list cs), is_rec = (r = 1)})
    | S [Sym "ctor", n, ps, ty, ind, Num np, Num nf] =>
        add_const n ps ty (Ctor {induct = str ind, nparams = np, nfields = nf})
    | S [Sym "rec", n, ps, ty, Num np, Num ni, Num nmot, Num nmin, Num k, rs] =>
        let
          val rules =
            list rs |> map (fn S [c, Num nf, Num rhs] => (str c, nf, exp rhs) | _ => bad "rule" item)
          val {levels, exprs, consts, rhss, sizes} =
            add_const n ps ty
              (Rec {nparams = np, nindices = ni, nmotives = nmot, nminors = nmin, k = (k = 1),
                rules = map (fn (c, nf, _) => (c, nf)) rules})
          val rhss' =
            fold (fn (c, _, rhs) => Symtab.update (rule_key (str n, c), rhs)) rules rhss
        in {levels = levels, exprs = exprs, consts = consts, rhss = rhss', sizes = sizes} end
    | S [Sym "size", n, Num k] =>
        {levels = levels, exprs = exprs, consts = consts, rhss = rhss,
         sizes = Symtab.update (str n, k) sizes}
    | _ => bad "item" item)
  end

fun read_dump path =
  (case SMTLIB.parse (File.read_lines path) of
    SMTLIB.S items =>
      let val {consts, rhss, sizes, ...} =
        fold read_item items
          {levels = Inttab.empty, exprs = Inttab.empty, consts = [], rhss = Symtab.empty,
           sizes = Symtab.empty}
      in (rev consts, rhss, sizes) end
  | t => bad "dump" t)


(* computation rules: ((recursor, constructor), level parameters, number of variables, lhs, rhs,
   number of indices, number of constructor parameters).

   With nl = parameters + motives + minor premises + fields, the pattern variables (loose bound
   variables of lhs and rhs) are: 0 .. nl - 1 for the fields, minor premises, motives and
   parameters, last field first, exactly as bound in the dumped right-hand side; then the
   indices; then the constructor's own parameters. This is the order that iota_step builds. *)

fun strip_lams 0 t = t
  | strip_lams n \<^Const_>\<open>Lam for _ b\<close> = strip_lams (n - 1) b
  | strip_lams _ t = raise TERM ("Lean_Exec: recursor rule is not a lambda abstraction", [t])

fun ctor_params ps = map (prefix "c.") ps

fun rec_rules tab rhss ({name, lparams, kind = Rec {nparams = np, nindices = nidx, nmotives = nmot,
      nminors = nmin, rules, ...}, ...}: const) =
      rules |> map (fn (c, nf) =>
        let
          val cps =
            (case Symtab.lookup tab c of
              SOME ({lparams, ...}: const) => ctor_params lparams
            | NONE => error ("Lean_Exec: unknown constructor " ^ quote c))
          val nl = np + nmot + nmin + nf
          val params = map (fn j => mk_bvar (nl - 1 - j)) (0 upto np - 1)
          val motives = map (fn j => mk_bvar (nl - 1 - np - j)) (0 upto nmot - 1)
          val minors = map (fn j => mk_bvar (nl - 1 - np - nmot - j)) (0 upto nmin - 1)
          val fields = map (fn j => mk_bvar (nf - 1 - j)) (0 upto nf - 1)
          val indices = map (fn j => mk_bvar (nl + j)) (0 upto nidx - 1)
          val cparams = map (fn j => mk_bvar (nl + nidx + j)) (0 upto np - 1)
          val major = mk_apps (mk_const c (map mk_param cps)) (cparams @ fields)
          val lhs =
            mk_apps (mk_const name (map mk_param lparams))
              (params @ motives @ minors @ indices @ [major])
          val rhs = strip_lams nl (the (Symtab.lookup rhss (rule_key (name, c))))
        in ((name, c), lparams @ cps, nl + nidx + np, lhs, rhs, nidx, np) end)
  | rec_rules _ _ _ = []

fun quot_rules tab =
  let
    fun lps c = Option.map (#lparams: const -> string list) (Symtab.lookup tab c)
    fun mk q qps mps args_of rhs n =
      let
        val cps = ctor_params mps
        val major = mk_apps (mk_const "Quot.mk" (map mk_param cps)) (map mk_bvar (#2 args_of))
        val lhs = mk_apps (mk_const q (map mk_param qps)) (map mk_bvar (#1 args_of) @ [major])
      in ((q, "Quot.mk"), qps @ cps, n, lhs, rhs, 0, 2) end
  in
    (case (lps "Quot.mk", lps "Quot.lift", lps "Quot.ind") of
      (SOME mps, SOME lift, SOME ind) =>
       [mk "Quot.lift" lift mps ([5, 4, 3, 2, 1], [6, 7, 0]) (mk_app (mk_bvar 2) (mk_bvar 0)) 8,
        mk "Quot.ind" ind mps ([4, 3, 2, 1], [5, 6, 0]) (mk_app (mk_bvar 1) (mk_bvar 0)) 7]
    | _ => [])
  end


(* data *)

structure Data = Generic_Data
(
  type T = env Symtab.table
  val empty = Symtab.empty
  fun merge data = Symtab.merge (K true) data
);

fun get ctxt name =
  (case Symtab.lookup (Data.get (Context.Proof ctxt)) name of
    SOME env => env
  | NONE => error ("Lean_Exec: unknown environment " ^ quote name));


(* sharing *)

(*An export is a graph: an expression that occurs several times is written once. As a HOL term
  it would be repeated at every occurrence, and so would it be in generated code. Instead, an
  expression that occurs more than once and has at least lean_share_min constructors gets a
  constant of its own, and the occurrences refer to that. A definition has a cost too, hence
  the bound; 0 turns sharing off.*)

val share_min = Attrib.setup_config_int \<^binding>\<open>lean_share_min\<close> (K 8)

fun is_node nodeT t =
  (case strip_comb t of
    (Const (_, T), args) => body_type T = nodeT andalso length args = length (binder_types T)
  | _ => false)

(*how often each expression occurs, and how many constructors it has*)
fun count_nodes nodeT t (tab: (int * int) Termtab.table) =
  if is_node nodeT t then
    (case Termtab.lookup tab t of
      SOME (n, size) => Termtab.update (t, (n + 1, size)) tab
    | NONE =>
        let
          val args = filter (is_node nodeT) (snd (strip_comb t))
          val tab' = fold (count_nodes nodeT) args tab
          val size = fold (fn a => fn k => k + #2 (the (Termtab.lookup tab' a))) args 1
        in Termtab.update (t, (1, size)) tab' end)
  else
    (case t of
      f $ x => tab |> count_nodes nodeT f |> count_nodes nodeT x
    | Abs (_, _, b) => count_nodes nodeT b tab
    | _ => tab)

(*nodeT: the type of the expressions; pending: definitions as (binding, type, right-hand side);
  mk_const: a new constant for the k-th shared expression. Returns the definitions for the shared expressions followed by the
  given ones, with the shared expressions replaced.*)
fun share nodeT min mk_const (pending: (binding * typ * term) list) =
  if min <= 0 then pending
  else
    let
      val counts = fold (count_nodes nodeT o #3) pending Termtab.empty
      fun shared t =
        (case Termtab.lookup counts t of
          SOME (n, size) => n >= 2 andalso size >= min
        | NONE => false)
      fun build t (st as (memo, defs)) =
        if is_node nodeT t then
          (case Termtab.lookup memo t of
            SOME c => (c, st)
          | NONE =>
              let
                val (h, args) = strip_comb t
                val (args', (memo', defs')) = fold_map build args st
                val t' = list_comb (h, args')
              in
                if shared t then
                  let val (b', c) = mk_const (length defs')
                  in (c, (Termtab.update (t, c) memo', (b', nodeT, t') :: defs')) end
                else (t', (memo', defs'))
              end)
        else
          (case t of
            f $ x =>
              let
                val (f', st') = build f st
                val (x', st'') = build x st'
              in (f' $ x', st'') end
          | Abs (a, T, b) => let val (b', st') = build b st in (Abs (a, T, b'), st') end
          | _ => (t, st))
      val (pending', (_, defs)) =
        fold_map (fn (b', T, rhs) => fn st =>
          let val (rhs', st') = build rhs st in ((b', T, rhs'), st') end)
          pending (Termtab.empty, [])
    in rev defs @ pending' end


val read_consts = #1 o read_dump
fun read_consts_sized path = let val (cs, _, sizes) = read_dump path in (cs, sizes) end


(* import *)

val abbrev_height = 1000000000

fun import b path lthy =
  let
    val name = Binding.name_of b
    val master = Resources.master_directory (Proof_Context.theory_of lthy)
    val (cs, rhss, _) = read_dump (Path.append master path)
    val tab =
      fold (fn c => fn tab =>
        Symtab.update_new (#name c, c) tab
          handle Symtab.DUP _ => error ("Lean_Exec: duplicate constant " ^ quote (#name c)))
        cs Symtab.empty

    (*A constant with a code equation. The definitions are only collected here and made
      together at the end, at theory level: one Local_Theory.define per constant is slow.*)
    val thy0 = Proof_Context.theory_of lthy
    fun define suffix rhs pending =
      let
        val b' = Binding.suffix_name suffix b
        val T = fastype_of rhs
      in (Const (Sign.full_name thy0 b', T), (b', T, rhs) :: pending) end
    fun define_all pending thy =
      let
        val thy1 = Sign.add_consts (map (fn (b', T, _) => (b', T, NoSyn)) pending) thy
        val (defs, thy2) = thy1 |> fold_map (fn (b', T, rhs) =>
          Global_Theory.add_def
            (Thm.def_binding b', Logic.mk_equals (Const (Sign.full_name thy0 b', T), rhs)))
          pending
      in Code.declare_default_eqns_global (map (rpair true) defs) thy2 end

    (*types and values*)
    val (tys, pending1) = [] |> fold_map (fn (k, c: const) =>
      define ("_ty" ^ string_of_int k) (#ty c)) (map_index I cs)
    fun value_of (c: const) =
      (case #kind c of Def (v, _) => SOME v | Thm v => SOME v | Opaq v => SOME v | _ => NONE)
    val (vals, pending2) = pending1 |> fold_map (fn (k, c) =>
      (case value_of c of
        SOME v => define ("_val" ^ string_of_int k) v #>> SOME
      | NONE => pair NONE)) (map_index I cs)

    (*rules*)
    val rules = maps (rec_rules tab rhss) cs @ quot_rules tab
    val (rule_tms, pending3) = pending2 |> fold_map (fn (k, (_, _, _, lhs, rhs, _, _)) =>
      define ("_lhs" ^ string_of_int k) lhs ##>> define ("_rhs" ^ string_of_int k) rhs)
      (map_index I rules)

    val constT = HOLogic.mk_prodT (HOLogic.listT nameT, exprT)
    val defnT = HOLogic.mk_tupleT [HOLogic.listT nameT, exprT, natT]
    val ruleT = HOLogic.mk_tupleT [HOLogic.listT nameT, natT, exprT, exprT, natT, natT]
    val structT = HOLogic.mk_tupleT [nameT, natT, natT]

    val const_entries = map2 (fn c: const => fn ty =>
      (mk_name (#name c), HOLogic.mk_prod (mk_names (#lparams c), ty))) cs tys
    val defn_entries = (cs ~~ vals) |> map_filter (fn (c: const, v) =>
      (case (#kind c, v) of
        (Def (_, hint), SOME v) =>
          SOME (mk_name (#name c),
            HOLogic.mk_tuple [mk_names (#lparams c), v,
              mk_nat (case hint of Opaque => 0 | Abbrev => abbrev_height | Regular h => h + 1)])
      | _ => NONE))
    val rule_entries = map2 (fn ((r, c), ps, n, _, _, ni, nc) => fn (lhs, rhs) =>
      (HOLogic.mk_prod (mk_name r, mk_name c),
        HOLogic.mk_tuple [mk_names ps, mk_nat n, lhs, rhs, mk_nat ni, mk_nat nc])) rules rule_tms
    val struct_entries = cs |> map_filter (fn c: const =>
      (case #kind c of
        Ind {nparams, nindices = 0, ctors = [ctor], is_rec = false} =>
          (case Option.map #kind (Symtab.lookup tab ctor) of
            SOME (Ctor {nfields, ...}) =>
              SOME (mk_name (#name c),
                HOLogic.mk_tuple [mk_name ctor, mk_nat nparams, mk_nat nfields])
          | _ => error ("Lean_Exec: missing constructor " ^ quote ctor))
      | _ => NONE))
    val strict_entries = cs |> map_filter (fn c: const =>
      (case (#name c, #kind c) of
        (_, Rec {nparams, nindices, nmotives, nminors, ...}) =>
          SOME (mk_name (#name c), mk_nat (nparams + nmotives + nminors + nindices))
      | ("Quot.lift", Quot) => SOME (mk_name "Quot.lift", mk_nat 5)
      | ("Quot.ind", Quot) => SOME (mk_name "Quot.ind", mk_nat 4)
      | _ => NONE))

    (*recursors with the K-rule: inductive type, its constructor, number of parameters*)
    val krec_entries = cs |> map_filter (fn c: const =>
      (case #kind c of
        Rec {nparams, k = true, rules = [(ctor, 0)], ...} =>
          (case Option.map #kind (Symtab.lookup tab ctor) of
            SOME (Ctor {induct, ...}) =>
              SOME (mk_name (#name c),
                HOLogic.mk_tuple [mk_name induct, mk_name ctor, mk_nat nparams])
          | _ => NONE)
      | _ => NONE))

    val mk_cenv =
      \<^term>\<open>\<lambda>a b c d e f.
        \<lparr>c_const = a, c_defn = b, c_rule = c, c_struct = d, c_strict = e, c_krec = f\<rparr>\<close>
    val env_rhs =
      Term.betapplys (mk_cenv,
        [mk_map_of nameT constT const_entries,
         mk_map_of nameT defnT defn_entries,
         mk_map_of (HOLogic.mk_prodT (nameT, nameT)) ruleT rule_entries,
         mk_map_of nameT structT struct_entries,
         mk_map_of nameT natT strict_entries,
         mk_map_of nameT (HOLogic.mk_tupleT [nameT, nameT, natT]) krec_entries])
    val (env_tm, pending4) = define "" env_rhs pending3

    (*the declarations to check: name, type, value*)
    val declT = HOLogic.mk_tupleT [nameT, exprT, Type (\<^type_name>\<open>option\<close>, [exprT])]
    val decl_tms =
      map2 (fn (c: const, ty) => fn v =>
        HOLogic.mk_tuple [mk_name (#name c), ty, mk_option exprT v]) (cs ~~ tys) vals
    val (decls_tm, pending4a) = define "_decls" (HOLogic.mk_list declT decl_tms) pending4

    (*the same declarations in groups, for checking in order: an inductive type with its
      constructors and recursors, or the quotient constants, form one group whose members may
      refer to each other; anything else is a group of its own*)
    datatype phase = Types | Rest | Quots | Single
    fun phase_of (c: const) =
      (case #kind c of
        Ind _ => Types
      | Ctor _ => Rest
      | Rec _ => Rest
      | Quot => Quots
      | _ => Single)
    fun add_decl (c, d) [] = [(phase_of c, [d])]
      | add_decl (c, d) ((ph, ds) :: groups) =
          (case (ph, phase_of c) of
            (Types, Types) => (Types, d :: ds) :: groups
          | (Types, Rest) => (Rest, d :: ds) :: groups
          | (Rest, Rest) => (Rest, d :: ds) :: groups
          | (Quots, Quots) => (Quots, d :: ds) :: groups
          | (_, ph') => (ph', [d]) :: (ph, ds) :: groups)
    val groups = rev (fold add_decl (cs ~~ decl_tms) [])
    val groupT = HOLogic.mk_prodT (HOLogic.boolT, HOLogic.listT declT)
    val groups_rhs =
      HOLogic.mk_list groupT (groups |> map (fn (ph, ds) =>
        HOLogic.mk_prod
          (if ph = Single then \<^Const>\<open>False\<close> else \<^Const>\<open>True\<close>,
           HOLogic.mk_list declT (rev ds))))
    val (_, pending5) = define "_groups" groups_rhs pending4a

    (*entry points for the generated code*)
    val (_, pending6) = pending5
      |> define "_type_ok" \<^Const>\<open>decl_type_ok for env_tm decls_tm\<close>
      ||>> define "_value_ok" \<^Const>\<open>decl_value_ok for env_tm decls_tm\<close>

    val env: env = {name = name, term = env_tm, decls = decls_tm, consts = cs}
  in
    lthy
    |> Local_Theory.background_theory (define_all
        (share exprT (Config.get lthy share_min)
          (fn k =>
            let val b' = Binding.suffix_name ("_e" ^ string_of_int k) b
            in (b', Const (Sign.full_name thy0 b', exprT)) end)
          (rev pending6)))
    |> Local_Theory.declaration {syntax = false, pervasive = false, pos = \<^here>}
      (fn phi => Data.map (Symtab.update (name,
        {name = name, term = Morphism.term phi env_tm, decls = Morphism.term phi decls_tm,
         consts = cs})))
  end


(* generated code *)

val compiled =
  Synchronized.var "Lean_Exec.compiled"
    (Symtab.empty: ((int -> bool) * (int -> bool)) Symtab.table)

fun register name fs = Synchronized.change compiled (Symtab.update (name, fs))

(*the constants are only known now, so the code antiquotations are compiled from text*)
fun compile ctxt name =
  let val _ = get ctxt name in
    ML_Context.eval_source_in (SOME ctxt) ML_Compiler.flags
      (Input.string ("Lean_Exec.register " ^ ML_Syntax.print_string name ^
        " (@{code " ^ name ^ "_type_ok}, @{code " ^ name ^ "_value_ok})"))
  end


(* running the checker *)

datatype result = Ok | Failed of string | Timeout

fun compiled_env name =
  (case Symtab.lookup (Synchronized.value compiled) name of
    SOME fs => fs
  | NONE => error ("Lean_Exec: environment " ^ quote name ^ " has not been compiled"))

(*declaration number k; never runs longer than the time limit*)
fun check_decl {seconds} name k =
  let
    val (type_ok, value_ok) = compiled_env name
    val start = Timing.start ()
    val res =
      (Timeout.apply (Time.fromSeconds seconds) (fn () =>
        if not (type_ok k) then Failed "type"
        else if not (value_ok k) then Failed "value"
        else Ok) ())
      handle Timeout.TIMEOUT _ => Timeout
  in (res, #elapsed (Timing.result start)) end

(*all declarations in order; prints the failures, the slow ones (or all of them if verbose)
  and a summary; returns the failures*)
fun check ctxt {seconds, verbose} name =
  let
    val {consts, ...} = get ctxt name
    val start = Timing.start ()
    fun one (k, c: const) =
      let
        val (res, t) = check_decl {seconds = seconds} name k
        val what =
          (case res of
            Ok => "ok"
          | Failed part => "FAILED (" ^ part ^ ")"
          | Timeout => "TIMEOUT")
        val _ =
          if verbose orelse res <> Ok orelse t >= Time.fromMilliseconds 100
          then writeln (#name c ^ ": " ^ what ^ ", " ^ Time.toString t ^ "s") else ()
      in (case res of Ok => NONE | _ => SOME (#name c)) end
    val failed = map_filter one (map_index I consts)
    val _ =
      writeln (string_of_int (length consts - length failed) ^ " of " ^
        string_of_int (length consts) ^ " declarations check (" ^
        Time.toString (#elapsed (Timing.result start)) ^ "s)")
  in failed end

end;
