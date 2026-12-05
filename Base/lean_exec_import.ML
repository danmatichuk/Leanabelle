(*  Reading Lean kernel declarations dumped by lean/Dump.lean (S-expressions, read with the
    SMT-LIB reader of HOL).

    "import" defines a constant of type cenv (CIC_Import.thy), plus the list of declarations to
    check; every type, value and rule side gets its own constant. "register" and "check_decl"
    run generated code for a checker registered on such an environment (Tests/Test_Port.thy),
    declaration by declaration, under a time limit.
*)

signature LEAN_EXEC =
sig
  datatype hint = Opaque | Abbrev | Regular of int
  datatype rexp = RE of int * rnode
  and rnode =
      RBVar of int | RSort of term | RConst of term * term list | RApp of rexp * rexp
    | RLam of rexp * rexp | RPi of rexp * rexp | RLet of rexp * rexp * rexp * bool
    | RNat of int | RStr of string | RProj of term * int * rexp
  datatype kind =
      Axiom | Quot
    | Def of term * hint | Thm of term lazy * (unit -> rexp) | Opaq of term
    | Ind of {nparams: int, nindices: int, ctors: string list, is_rec: bool}
    | Ctor of {induct: string, nparams: int, nfields: int}
    | Rec of {nparams: int, nindices: int, nmotives: int, nminors: int, k: bool,
        rules: (string * int) list}
  type const = {name: string, lparams: string list, ty: term, kind: kind,
    refs: string list * string list lazy}
  type env = {name: string, term: term, decls: term, consts: const list}
  val mk_name: string -> term
  val dest_name: term -> string
  val read_consts: Path.T -> const list
  val read_consts_sized: Path.T -> const list * (int * int) Symtab.table
  val read_module: Path.T ->
    {consts: const list, rhss: term Symtab.table, sizes: (int * int) Symtab.table, hash: string}
  val share_min: int Config.T
  val share: typ -> int -> (int -> binding * term) -> (binding * typ * term) list ->
    (binding * typ * term) list
  val import: binding -> Path.T -> local_theory -> local_theory
  val get: Proof.context -> string -> env
  val register: string -> (int -> bool) * (int -> bool) -> unit
  datatype result = Ok | Failed of string | Timeout
  val check_decl: {seconds: int} -> string -> int -> result * Time.time
end;

structure Lean_Exec : LEAN_EXEC =
struct

datatype hint = Opaque | Abbrev | Regular of int

(*An expression as the module file has it: every node with its number there, by which what is
  made of it (a wire term, lean_module.ML) is shared, each node once, without hashing or comparing
  terms. A sort keeps its level and a constant or projection its name as the HOL terms that the
  expressions built as HOL terms have (expr_of), so that both are converted alike.*)
datatype rexp = RE of int * rnode
and rnode =
    RBVar of int | RSort of term | RConst of term * term list | RApp of rexp * rexp
  | RLam of rexp * rexp | RPi of rexp * rexp | RLet of rexp * rexp * rexp * bool
  | RNat of int | RStr of string | RProj of term * int * rexp

datatype kind =
    Axiom | Quot
  | Def of term * hint | Thm of term lazy * (unit -> rexp) | Opaq of term
  | Ind of {nparams: int, nindices: int, ctors: string list, is_rec: bool}
  | Ctor of {induct: string, nparams: int, nfields: int}
  | Rec of {nparams: int, nindices: int, nmotives: int, nminors: int, k: bool,
      rules: (string * int) list}

(*refs: the names of the constants and structures that the type and the value (of a definition,
  theorem or opaque constant) mention, as the module file has them; found on its graph of
  expressions, not by a walk over the terms. The proof of a theorem, and the names in a value,
  are lazy: what is not checked is not parsed.*)
type const = {name: string, lparams: string list, ty: term, kind: kind,
  refs: string list * string list lazy}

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

fun rule_key (r, c) = r ^ "|" ^ c

(*The module file has one item per line: levels (L), expressions (E), declarations, sizes. It is
  read once, as one text; the lines of the expressions are indexed by their numbers (where they
  are in the text), and parsed and built only when an expression is needed: a theorem's proof
  that is not checked is never parsed. An expression's parts have smaller numbers than it; what
  is needed is collected first (no recursion along the terms), then built in the order of the
  numbers. Built expressions are kept for the module, in a table that parallel evaluations
  share.*)

fun parse_line line = SMTLIB.parse [line]

fun expr_parts item =
  (case item of
    SMTLIB.S [SMTLIB.Sym "E", _, SMTLIB.Sym "app", SMTLIB.Num f, SMTLIB.Num a] => [f, a]
  | SMTLIB.S [SMTLIB.Sym "E", _, SMTLIB.Sym "lam", SMTLIB.Num t, SMTLIB.Num b] => [t, b]
  | SMTLIB.S [SMTLIB.Sym "E", _, SMTLIB.Sym "pi", SMTLIB.Num t, SMTLIB.Num b] => [t, b]
  | SMTLIB.S [SMTLIB.Sym "E", _, SMTLIB.Sym "let", SMTLIB.Num t, SMTLIB.Num v, SMTLIB.Num b, _] => [t, v, b]
  | SMTLIB.S [SMTLIB.Sym "E", _, SMTLIB.Sym "proj", _, _, SMTLIB.Num e] => [e]
  | _ => [])

fun expr_names item =
  (case item of
    SMTLIB.S [SMTLIB.Sym "E", _, SMTLIB.Sym "const", n, _] => [str n]
  | SMTLIB.S [SMTLIB.Sym "E", _, SMTLIB.Sym "proj", n, _, _] => [str n]
  | _ => [])

type module_file =
  {levels: term Inttab.table,
   text: string,
   lines: (int * int) Inttab.table,  (*where the lines of the expressions are, by number*)
   items: SMTLIB.tree Inttab.table Synchronized.var,  (*parsed*)
   exprs: term Inttab.table Synchronized.var}  (*built*)

(*the parsed expressions reachable from the given numbers, not going below those for which stop
  holds: the numbers, and a lookup of the parsed items*)
(*keep: the lines parsed for it stay in the table of the module file (not for a proof that is
  only converted once: 300,000 parsed lines that nothing asks for again)*)
fun reachable_gen keep ({text, lines, items, ...}: module_file) stop roots =
  let
    val known = Synchronized.value items
    fun item i tab =
      (case Inttab.lookup tab i of
        SOME it => (it, tab)
      | NONE =>
          (case Inttab.lookup known i of
            SOME it => (it, tab)
          | NONE =>
              (case Inttab.lookup lines i of
                SOME (a, n) =>
                  let val it = parse_line (String.substring (text, a, n))
                  in (it, Inttab.update (i, it) tab) end
              | NONE => error ("Lean_Exec: no expression " ^ string_of_int i))))
    fun go [] seen tab = (seen, tab)
      | go (i :: rest) seen tab =
          if Inttab.defined seen i orelse stop i then go rest seen tab
          else
            let val (it, tab') = item i tab
            in go (expr_parts it @ rest) (Inttab.update (i, ()) seen) tab' end
    val (seen, tab) = go roots Inttab.empty Inttab.empty
    val _ =
      if not keep orelse Inttab.is_empty tab then ()
      else Synchronized.change items (fn m => Inttab.fold (fn (i, it) => Inttab.update (i, it)) tab m)
    fun lookup i = (case Inttab.lookup tab i of SOME it => it | NONE => the (Inttab.lookup known i))
  in (seen, lookup) end

fun reachable mf = reachable_gen true mf

(*the names that the expressions reachable from the given numbers mention*)
fun names_of mf roots =
  let val (seen, lookup) = reachable mf (K false) roots
  in
    Symtab.keys (Inttab.fold (fn (i, ()) => fold Symtab.insert_set (expr_names (lookup i)))
      seen Symtab.empty)
  end

(*the expression with the given number, built with what it needs*)
fun expr_of (mf as {levels, exprs, ...}: module_file) root =
  (case Inttab.lookup (Synchronized.value exprs) root of
    SOME e => e
  | NONE =>
      let
        val built0 = Synchronized.value exprs
        val (seen, lookup) = reachable mf (Inttab.defined built0) [root]
        fun lev i = (case Inttab.lookup levels i of SOME l => l | NONE => error "Lean_Exec: level")
        fun build (i, ()) (tab, new) =
          let
            val item = lookup i
            fun exp j =
              (case Inttab.lookup new j of
                SOME e => e
              | NONE =>
                  (case Inttab.lookup tab j of
                    SOME e => e
                  | NONE => error ("Lean_Exec: expression " ^ string_of_int j ^ " before its parts")))
            open SMTLIB
            val e =
              (case item of
                S [Sym "E", _, Sym "bvar", Num k] => mk_bvar k
              | S [Sym "E", _, Sym "sort", Num l] => \<^Const>\<open>Sort for \<open>lev l\<close>\<close>
              | S [Sym "E", _, Sym "const", n, ls] => mk_const (str n) (map (lev o num) (list ls))
              | S [Sym "E", _, Sym "app", Num f, Num a] => mk_app (exp f) (exp a)
              | S [Sym "E", _, Sym "lam", Num t, Num b] => \<^Const>\<open>Lam for \<open>exp t\<close> \<open>exp b\<close>\<close>
              | S [Sym "E", _, Sym "pi", Num t, Num b] => \<^Const>\<open>ForallE for \<open>exp t\<close> \<open>exp b\<close>\<close>
              | S [Sym "E", _, Sym "let", Num t, Num v, Num b, Num nd] =>
                  \<^Const>\<open>LetE for \<open>exp t\<close> \<open>exp v\<close> \<open>exp b\<close>
                    \<open>if nd = 1 then \<^Const>\<open>True\<close> else \<^Const>\<open>False\<close>\<close>\<close>
              | S [Sym "E", _, Sym "natlit", Num n] =>
                  \<^Const>\<open>Lit for \<^Const>\<open>literal.Nat for \<open>mk_nat n\<close>\<close>\<close>
              | S [Sym "E", _, Sym "strlit", s] =>
                  \<^Const>\<open>Lit for \<^Const>\<open>literal.String for \<open>HOLogic.mk_string (str s)\<close>\<close>\<close>
              | S [Sym "E", _, Sym "proj", n, Num k, Num e] =>
                  \<^Const>\<open>Proj for \<open>mk_name (str n)\<close> \<open>mk_nat k\<close> \<open>exp e\<close>\<close>
              | _ => bad "expression" item)
          in (tab, Inttab.update (i, e) new) end
        val (_, new) = Inttab.fold build seen (built0, Inttab.empty)
        val _ =
          Synchronized.change exprs (fn m => Inttab.fold (fn (i, e) => Inttab.update (i, e)) new m)
      in
        (case Inttab.lookup new root of
          SOME e => e
        | NONE => the (Inttab.lookup (Synchronized.value exprs) root))
      end)

(*the expression with the given number as the file has it, each node with its number: for a
  proof, which is not built as a HOL term where it is only checked. Nothing of it is kept here:
  it is made again where it is asked for again (a theorem has it as a function, Thm)*)
fun rexpr_of (mf as {levels, ...}: module_file) root =
  let
    val (seen, lookup) = reachable_gen false mf (K false) [root]
    fun lev i = (case Inttab.lookup levels i of SOME l => l | NONE => error "Lean_Exec: level")
    fun lit n = (case mk_name n of _ $ l => l | t => raise TERM ("Lean_Exec: name", [t]))
    fun build (i, ()) tab =
      let
        fun exp j =
          (case Inttab.lookup tab j of
            SOME e => e
          | NONE => error ("Lean_Exec: expression " ^ string_of_int j ^ " before its parts"))
        val item = lookup i
        open SMTLIB
        val node =
          (case item of
            S [Sym "E", _, Sym "bvar", Num k] => RBVar k
          | S [Sym "E", _, Sym "sort", Num l] => RSort (lev l)
          | S [Sym "E", _, Sym "const", n, ls] => RConst (lit (str n), map (lev o num) (list ls))
          | S [Sym "E", _, Sym "app", Num f, Num a] => RApp (exp f, exp a)
          | S [Sym "E", _, Sym "lam", Num t, Num b] => RLam (exp t, exp b)
          | S [Sym "E", _, Sym "pi", Num t, Num b] => RPi (exp t, exp b)
          | S [Sym "E", _, Sym "let", Num t, Num v, Num b, Num nd] => RLet (exp t, exp v, exp b, nd = 1)
          | S [Sym "E", _, Sym "natlit", Num n] => RNat n
          | S [Sym "E", _, Sym "strlit", s] => RStr (str s)
          | S [Sym "E", _, Sym "proj", n, Num k, Num e] => RProj (lit (str n), k, exp e)
          | _ => bad "expression" item)
      in Inttab.update (i, RE (i, node)) tab end
    val tab = Inttab.fold build seen Inttab.empty
  in
    (case Inttab.lookup tab root of
      SOME e => e
    | NONE => error ("Lean_Exec: no expression " ^ string_of_int root))
  end

(*the lines of the text: where each begins, and its length without the line end*)
fun fold_lines f text acc =
  let
    val n = size text
    fun line_end i = if i < n andalso String.sub (text, i) <> #"\n" then line_end (i + 1) else i
    fun go i acc =
      if i >= n then acc
      else
        let
          val j = line_end i
          val k = if j > i andalso String.sub (text, j - 1) = #"\r" then j - 1 else j
        in go (j + 1) (f (i, k - i) acc) end
  in go 0 acc end

(*the declarations, the right-hand sides of recursor rules, the sizes, and the SHA-1 of the file*)
fun read_module path =
  let
    val text = File.read path
    val hash = Message_Digest.rep (SHA1.digest text)
    fun prefix_at (a, n) pre =
      n >= size pre andalso String.substring (text, a, size pre) = pre
    fun number_at a =
      let
        fun go i v =
          if i < size text andalso Char.isDigit (String.sub (text, i))
          then go (i + 1) (v * 10 + (Char.ord (String.sub (text, i)) - 48))
          else v
      in go a 0 end
    (*levels first: few, and every expression refers to them; the lines of the expressions*)
    fun index (a, n) (levels, lines) =
      if prefix_at (a, n) "(E " then (levels, Inttab.update (number_at (a + 3), (a, n)) lines)
      else if prefix_at (a, n) "(L " then
        let
          fun lev i = (case Inttab.lookup levels i of SOME l => l | NONE => error "Lean_Exec: level")
          open SMTLIB
          val levels' =
            (case parse_line (String.substring (text, a, n)) of
              S [Sym "L", Num i, Sym "zero"] => Inttab.update (i, \<^Const>\<open>level.Zero\<close>) levels
            | S [Sym "L", Num i, Sym "succ", Num b] =>
                Inttab.update (i, \<^Const>\<open>level.Succ for \<open>lev b\<close>\<close>) levels
            | S [Sym "L", Num i, Sym "max", Num b, Num c] =>
                Inttab.update (i, \<^Const>\<open>level.Max for \<open>lev b\<close> \<open>lev c\<close>\<close>) levels
            | S [Sym "L", Num i, Sym "imax", Num b, Num c] =>
                Inttab.update (i, \<^Const>\<open>level.IMax for \<open>lev b\<close> \<open>lev c\<close>\<close>) levels
            | S [Sym "L", Num i, Sym "param", p] => Inttab.update (i, mk_param (str p)) levels
            | t => bad "level" t)
        in (levels', lines) end
      else (levels, lines)
    val (levels, lines) = fold_lines index text (Inttab.empty, Inttab.empty)
    val mf: module_file =
      {levels = levels, text = text, lines = lines,
       items = Synchronized.var "Lean_Exec.items" Inttab.empty,
       exprs = Synchronized.var "Lean_Exec.exprs" Inttab.empty}
    val exp = expr_of mf
    fun add_const n ps ty v kind (consts, rhss, sizes) =
      let
        val refs = (names_of mf [num ty], Lazy.lazy (fn () => names_of mf (the_list v)))
      in
        ({name = str n, lparams = map str (list ps), ty = exp (num ty), kind = kind, refs = refs}
          :: consts, rhss, sizes)
      end
    fun read_item (a, n) (st as (consts, rhss, sizes)) =
      if n < 2 orelse not (prefix_at (a, n) "(") orelse prefix_at (a, n) "(E " orelse
        prefix_at (a, n) "(L "
      then st
      else
        let
          val item = parse_line (String.substring (text, a, n))
          open SMTLIB
        in
          (case item of
            S [Sym "axiom", n, ps, ty] => add_const n ps ty NONE Axiom st
          | S [Sym "quot", n, ps, ty] => add_const n ps ty NONE Quot st
          | S [Sym "def", n, ps, ty, Num v, h] =>
              add_const n ps ty (SOME v)
                (Def (exp v,
                  (case h of
                    Sym "opaque" => Opaque
                  | Sym "abbrev" => Abbrev
                  | Num k => Regular k
                  | _ => bad "hint" item))) st
          | S [Sym "thm", n, ps, ty, Num v] =>
              add_const n ps ty (SOME v)
                (Thm (Lazy.lazy (fn () => exp v), fn () => rexpr_of mf v)) st
          | S [Sym "opaque", n, ps, ty, Num v] => add_const n ps ty (SOME v) (Opaq (exp v)) st
          | S [Sym "ind", n, ps, ty, Num np, Num ni, cs, Num r] =>
              add_const n ps ty NONE
                (Ind {nparams = np, nindices = ni, ctors = map str (list cs), is_rec = (r = 1)}) st
          | S [Sym "ctor", n, ps, ty, ind, Num np, Num nf] =>
              add_const n ps ty NONE (Ctor {induct = str ind, nparams = np, nfields = nf}) st
          | S [Sym "rec", n, ps, ty, Num np, Num ni, Num nmot, Num nmin, Num k, rs] =>
              let
                val rules =
                  list rs |> map (fn S [c, Num nf, Num rhs] => (str c, nf, rhs) | _ => bad "rule" item)
                val (consts', rhss', sizes') =
                  add_const n ps ty NONE
                    (Rec {nparams = np, nindices = ni, nmotives = nmot, nminors = nmin, k = (k = 1),
                      rules = map (fn (c, nf, _) => (c, nf)) rules}) st
                val rhss'' =
                  fold (fn (c, _, rhs) => Symtab.update (rule_key (str n, c), exp rhs)) rules rhss'
              in (consts', rhss'', sizes') end
          | S [Sym "size", n, Num k, Num t] => (consts, rhss, Symtab.update (str n, (k, t)) sizes)
          | _ => bad "item" item)
        end
    val (consts, rhss, sizes) = fold_lines read_item text ([], Symtab.empty, Symtab.empty)
  in {consts = rev consts, rhss = rhss, sizes = sizes, hash = hash} end

fun read_dump path =
  let val {consts, rhss, sizes, ...} = read_module path
  in (consts, rhss, sizes) end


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
      (case #kind c of Def (v, _) => SOME v | Thm (v, _) => SOME (Lazy.force v) | Opaq v => SOME v | _ => NONE)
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

    val env: env = {name = name, term = env_tm, decls = decls_tm, consts = cs}
  in
    lthy
    |> Local_Theory.background_theory (define_all
        (share exprT (Config.get lthy share_min)
          (fn k =>
            let val b' = Binding.suffix_name ("_e" ^ string_of_int k) b
            in (b', Const (Sign.full_name thy0 b', exprT)) end)
          (rev pending5)))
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

end;
