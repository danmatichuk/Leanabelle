(* Reading a module file (the s-expressions of lean/Dump.lean) and checking its declarations.

   The input is de Bruijn (bvar i) and shared (E i ...). An input node is turned into a term in
   the context of the variables of its loose bound variables; each node is checked when it is
   built (checked constructors below), and a node that is already in a table is well typed and
   not checked again. *)

structure Sx =
struct
  datatype sx = A of string | I of int | S of string | Lst of sx list

  (* calls f on each item of the outer list of the file *)
  fun parseFile (path: string) (f: sx -> unit) =
    let
      val ins = TextIO.openIn path
      val s = TextIO.inputAll ins
      val _ = TextIO.closeIn ins
      val n = String.size s
      val pos = ref 0
      fun peek () = if !pos < n then String.sub (s, !pos) else #")"
      fun ws () = while !pos < n andalso Char.isSpace (String.sub (s, !pos)) do pos := !pos + 1
      fun item () =
        (ws ();
         case peek () of
           #"(" =>
             let
               val _ = pos := !pos + 1
               fun loop acc =
                 (ws ();
                  if peek () = #")" then (pos := !pos + 1; Lst (rev acc)) else loop (item () :: acc))
             in loop [] end
         | #"\"" =>
             let
               val st = !pos + 1
               val _ = pos := st
               val _ = while String.sub (s, !pos) <> #"\"" do pos := !pos + 1
               val r = String.substring (s, st, !pos - st)
             in pos := !pos + 1; S r end
         | c =>
             let
               val st = !pos
               val _ = while !pos < n andalso
                             (let val c = String.sub (s, !pos)
                              in not (Char.isSpace c) andalso c <> #"(" andalso c <> #")" end)
                       do pos := !pos + 1
               val tok = String.substring (s, st, !pos - st)
             in
               if Char.isDigit c then
                 I (CharVector.foldl (fn (d, acc) => acc * 10 + (ord d - 48)) 0 tok)
               else A tok
             end)
      val _ = ws ()
      val _ = if peek () = #"(" then pos := !pos + 1 else raise Fail "module file: no ("
      fun loop () =
        (ws ();
         if !pos >= n orelse peek () = #")" then () else (f (item ()); loop ()))
    in loop () end

  fun str (S s) = s
    | str (Lst (A "u" :: bytes)) = String.implode (map (fn I b => chr b | _ => raise Fail "name") bytes)
    | str _ = raise Fail "name expected"
  fun int (I i) = i
    | int _ = raise Fail "number expected"
  fun list (Lst l) = l
    | list _ = raise Fail "list expected"
end

structure Loader =
struct
  open Term TC

  datatype raw =
      RB of int | RS of int | RC of int * int list | RA of int * int | RL of int * int
    | RP of int * int | RLet of int * int * int | RN of int | RJ of int * int * int

  (* per module file *)
  type file = {levels: Level.level GArr.t, raws: raw GArr.t, loose: int GArr.t,
               height: int GArr.t, lparams: int list GArr.t,
               closed: term option GArr.t, openC: (int * int, term) HT.t,
               tempIdx: int list ref}

  fun newFile () : file =
    {levels = GArr.new Level.zero, raws = GArr.new (RB 0), loose = GArr.new 0,
     height = GArr.new 0, lparams = GArr.new [], closed = GArr.new NONE,
     openC = HT.new (fn (i, c) => Util.fin (Util.mix (Util.w i, Util.w c)), op =) 4096,
     tempIdx = ref []}

  (* after the temporary generation is dropped: forget converted nodes that were in it *)
  fun forgetTemp ({closed, openC, tempIdx, ...}: file) =
    (HT.clear openC;
     List.app (fn i =>
       case GArr.get closed i of
         SOME t => if isPerm t then () else GArr.set closed i NONE
       | NONE => ()) (!tempIdx);
     tempIdx := [])

  fun unionS (a, b) = Term.union (a, b)

  fun addLevel (f: file) (i, sx) =
    let
      val lv = GArr.sub (#levels f)
      val l =
        case sx of
          [Sx.A "zero"] => Level.zero
        | [Sx.A "succ", Sx.I a] => Level.succ (lv a)
        | [Sx.A "max", Sx.I a, Sx.I b] => Level.max (lv a, lv b)
        | [Sx.A "imax", Sx.I a, Sx.I b] => Level.imax (lv a, lv b)
        | [Sx.A "param", n] => Level.param (Name.intern (Sx.str n))
        | _ => raise Fail "bad level"
    in GArr.set (#levels f) i l end

  fun addExpr (f: file) (i, sx) =
    let
      val loose = GArr.sub (#loose f)
      val height = GArr.sub (#height f)
      val lpar = GArr.sub (#lparams f)
      fun lvp l = List.foldl (fn (p, acc) => unionS ([p], acc)) [] (Level.params (GArr.sub (#levels f) l))
      val (r, lo, h, ps) =
        case sx of
          [Sx.A "bvar", Sx.I k] => (RB k, k + 1, 0, [])
        | [Sx.A "sort", Sx.I l] => (RS l, 0, 0, lvp l)
        | [Sx.A "const", n, Sx.Lst ls] =>
            let val ls = map Sx.int ls
            in (RC (Name.intern (Sx.str n), ls), 0, 0,
                List.foldl (fn (l, acc) => unionS (lvp l, acc)) [] ls) end
        | [Sx.A "app", Sx.I a, Sx.I b] =>
            (RA (a, b), Int.max (loose a, loose b), Int.max (height a, height b),
             unionS (lpar a, lpar b))
        | [Sx.A "lam", Sx.I a, Sx.I b] =>
            (RL (a, b), Int.max (loose a, loose b - 1), Int.max (height a, height b + 1),
             unionS (lpar a, lpar b))
        | [Sx.A "pi", Sx.I a, Sx.I b] =>
            (RP (a, b), Int.max (loose a, loose b - 1), Int.max (height a, height b + 1),
             unionS (lpar a, lpar b))
        | [Sx.A "let", Sx.I a, Sx.I v, Sx.I b, _] =>
            (RLet (a, v, b), Int.max (Int.max (loose a, loose v), loose b - 1),
             Int.max (Int.max (height a, height v), height b + 1),
             unionS (lpar a, unionS (lpar v, lpar b)))
        | [Sx.A "natlit", Sx.I n] => (RN n, 0, 0, [])
        | [Sx.A "proj", n, Sx.I k, Sx.I e] =>
            (RJ (Name.intern (Sx.str n), k, e), loose e, height e, lpar e)
        | _ => raise Fail "bad expression"
    in
      GArr.set (#raws f) i r; GArr.set (#loose f) i lo; GArr.set (#height f) i h;
      GArr.set (#lparams f) i ps
    end

  (* ---- checked constructors ---- *)
  fun existing n = case lookupNode n of SOME t => SOME t | NONE => NONE
  fun checked n check =
    case existing n of
      SOME t => t
    | NONE => (check (); mk n)

  fun cApp (f, a) =
    checked (App (f, a)) (fn () =>
      case node (whnf (tyOf f)) of
        Pi (v, _) =>
          if defeq (varTy v, tyOf a) then ()
          else err ("argument type mismatch: " ^ toString (!Config.errDepth - 1) a ^ " : " ^
                    toString (!Config.errDepth) (tyOf a) ^ " expected " ^ toString (!Config.errDepth) (varTy v) ^
                    (if !Config.verbose then
                       "\n   whnf of the type: " ^ toString (!Config.errDepth) (whnf (tyOf a)) ^
                       "\n   whnf expected:    " ^ toString (!Config.errDepth) (whnf (varTy v))
                     else ""))
      | _ => err ("application of a non-function: " ^ toString 4 f))

  fun cVar (i, a, vo) =
    checked (Var (i, a, vo)) (fn () =>
      (ignore (sortOf (tyOf a));
       case vo of
         SOME v => if defeq (tyOf v, a) then () else err "let value type mismatch"
       | NONE => ()))

  fun cPi (v, b) = checked (Pi (v, b)) (fn () => ignore (sortOf (tyOf b)))

  fun cProj (s, i, e) =
    checked (Proj (s, i, e)) (fn () =>
      let
        val fty = projType (s, i, e)
        val ety = whnf (tyOf e)
      in
        if isProp ety andalso not (isProp fty) then err "projection of a proof to data" else ()
      end)

  fun cConst (c, ls) =
    let val {lps, ...} = declOf c in
      if length lps <> length ls then err ("wrong number of levels for " ^ Name.name c)
      else mkConst (c, ls)
    end

  (* outside proofs (statements, definitions, inductive types, recursors) the nodes go to the
     permanent generation at once, so that what is cached about them is kept *)
  (* a context of conversion: the variables of the enclosing binders, innermost first, with the
     id of the list as hash-consed cons cells. An open input node depends only on the innermost
     variables, as many as its loose bound variables; it is memoized by (index, id of that
     prefix), so that it is shared under different outer binders. The id of a prefix is computed
     once per (context, length). (A key that listed those variables was as long as the binder
     nesting, for every open node: quadratic under long let chains. A key by the whole context
     lost the sharing, and walking a shared definition as a tree blew up.) *)
  type ctx = term list * int
  val ctxTab : (int * int, int) HT.t =
    HT.new (fn (a, b) => Util.fin (Util.mix (Util.w a, Util.w b)), op =) 4096
  val ctxCells : (int * int) GArr.t = GArr.new (0, 0)       (* id -> (variable nonce, tail id) *)
  val ctxCounter = ref 0
  val prefixTab : (int * int, int) HT.t =
    HT.new (fn (a, b) => Util.fin (Util.mix (Util.w a, Util.w b)), op =) 4096
  val emptyCtx : ctx = ([], 0)
  fun cell (h, t) =
    case HT.find ctxTab (h, t) of
      SOME d => d
    | NONE =>
        (ctxCounter := !ctxCounter + 1;
         HT.insert ctxTab ((h, t), !ctxCounter);
         GArr.set ctxCells (!ctxCounter) (h, t);
         !ctxCounter)
  fun consCtx (v, (l, c): ctx) : ctx = (v :: l, cell (tid v, c))
  fun prefixId (c, 0) = 0
    | prefixId (c, lo) =
        case HT.find prefixTab (c, lo) of
          SOME p => p
        | NONE =>
            let
              val (h, t) = GArr.sub ctxCells c
              val p = cell (h, prefixId (t, lo - 1))
            in HT.insert prefixTab ((c, lo), p); p end

  fun conv (f: file) (i, ctx: ctx) =
    let val lo = GArr.sub (#loose f) i in
      if lo = 0 then
        (case GArr.get (#closed f) i of
           SOME t => (if !Config.inProof then () else promote t; t)
         | NONE =>
             let val t = conv1 f (i, emptyCtx) in
               if !Config.inProof then
                 (if isPerm t then () else #tempIdx f := i :: !(#tempIdx f))
               else promote t;
               GArr.set (#closed f) i (SOME t);
               t
             end)
      else
        let val key = (i, prefixId (#2 ctx, lo)) in
          case HT.find (#openC f) key of
            SOME t => (if !Config.inProof then () else promote t; t)
          | NONE =>
              let val t = conv1 f (i, ctx) in
                if !Config.inProof then () else promote t;
                HT.insert (#openC f) (key, t);
                t
              end
        end
    end

  and conv1 (f: file) (i, ctx) =
    let val h = GArr.sub (#height f) val _ = Config.tick () in
      case GArr.sub (#raws f) i of
        RB k => List.nth (#1 ctx, k)
      | RS l => mkSort (GArr.sub (#levels f) l)
      | RC (c, ls) => cConst (c, map (GArr.sub (#levels f)) ls)
      | RA (a, b) => cApp (conv f (a, ctx), conv f (b, ctx))
      | RL (a, b) =>
          let val v = cVar (h b + 1, conv f (a, ctx), NONE)
          in mkLam (v, conv f (b, consCtx (v, ctx))) end
      | RP (a, b) =>
          let val v = cVar (h b + 1, conv f (a, ctx), NONE)
          in cPi (v, conv f (b, consCtx (v, ctx))) end
      | RLet (a, x, b) =>
          let val v = cVar (h b + 1, conv f (a, ctx), SOME (conv f (x, ctx)))
          in mkLet (v, conv f (b, consCtx (v, ctx))) end
      | RN n => mkLit n
      | RJ (s, k, e) => cProj (s, k, conv f (e, ctx))
    end

  (* ---- declarations ---- *)
  datatype outcome = Ok | Failed of string | TimedOut | Trusted | NoProof | Deferred of int
  val results : (string * string * outcome * real) list ref = ref []   (* module, decl, outcome, seconds *)

  fun checkLps (f: file) (lps, idxs) =
    List.app (fn i =>
      List.app (fn p => if List.exists (fn q => q = p) lps then ()
                        else err ("universe parameter not declared: " ^ Name.name p))
        (GArr.sub (#lparams f) i)) idxs

  fun convType f i =
    let val t = conv f (i, emptyCtx) in ignore (sortOf (tyOf t)); t end

  fun hintHeight (Sx.A "abbrev") = 1000000000
    | hintHeight (Sx.A "opaque") = 0
    | hintHeight (Sx.I h) = h + 1
    | hintHeight _ = 1

  fun lpsOf sx = map (Name.intern o Sx.str) (Sx.list sx)

  (* declarations waiting for a constant that is declared later in the file *)
  val pending : (int * (string * (unit -> unit))) list ref = ref []
  val ready : (unit -> unit) list ref = ref []

  fun add (name, lps, ty, info) =
    (promote ty;
     (case info of
        CDef {value, ...} => promote value
      | CRec {rules, ...} => List.app (fn (_, _, r) => promote r) rules
      | _ => ());
     addDecl (Name.intern name, {lps = lps, ty = ty, info = info});
     let
       val c = Name.intern name
       val (now, later) = List.partition (fn (d, _) => d = c) (!pending)
     in pending := later; ready := !ready @ map (#2 o #2) now end)

  (* mutual blocks of inductive types: consecutive ind lines of a file (for the checks of the
     constructors) *)
  val groupOf : int IHT.t = IHT.new 1024
  val groups : int list IHT.t = IHT.new 1024
  val block : int list ref = ref []

  (* checks of a constructor type: parameters as the inductive's, fields in the universe of
     the inductive (unless it is a Prop), the inductive types of the block only strictly
     positively, the result the inductive applied to the parameters *)
  fun checkCtor (ty, indName, np, nf) =
    let
      val I = Name.intern indName
      val {lps = ilps, ty = ity, info} = declOf I
      val _ = block := (case IHT.find groupOf I of
                          SOME g => (case IHT.find groups g of SOME l => l | NONE => [I])
                        | NONE => [I])
      val (ini, level) = case info of CInd {ni, level, ...} => (ni, level) | _ => err "constructor of a non-inductive"
      val isPropI = Level.isZeroL level
      fun mentions t =
        let
          val seen : bool IHT.t = IHT.new 64
          fun go t =
            case IHT.find seen (tid t) of
              SOME b => b
            | NONE =>
                let
                  val b =
                    case node t of
                      Const (c, _) => List.exists (fn d => d = c) (!block)
                    | _ => List.exists go (children (node t))
                in IHT.insert seen (tid t, b); b end
        in go t end
      fun isBlockApp t =
        case node (headOf t) of Const (c, _) => List.exists (fn d => d = c) (!block) | _ => false
      fun positive t =
        if not (mentions t) then ()
        else
          case node (whnf t) of
            Pi (v, b) =>
              if mentions (varTy v) then err "non-positive occurrence" else positive b
          | _ =>
              let val t' = whnf t in
                if isBlockApp t' then
                  let val (_, args) = spine t' in
                    if List.exists mentions args then err "inductive in an argument of itself" else ()
                  end
                else () (* nested occurrence, e.g. List (I ...): not checked (trusted) *)
              end
      fun walk (t, ity, k, params) =
        case node (whnf t) of
          Pi (v, b) =>
            if k < np then
              (case node (whnf ity) of
                 Pi (w, ib) =>
                   if defeq (varTy v, varTy w) then walk (b, inst1 (ib, w, v), k + 1, params @ [v])
                   else err "constructor parameter differs from the inductive's"
               | _ => err "inductive has fewer parameters")
            else
              let val u = sortOf (tyOf (varTy v)) in
                if not isPropI andalso not (Level.leq (u, level)) then err "field in a too large universe" else ();
                positive (varTy v);
                walk (b, ity, k + 1, params)
              end
        | _ =>
            let
              val r = whnf t
              val (h, args) = spine r
            in
              if k <> np + nf then err "wrong number of fields" else ();
              case node h of
                Const (c, ls) =>
                  if c <> I then err "constructor returns another type"
                  else if not (ListPair.allEq (fn (l, p) => Level.eq (l, Level.param p)) (ls, ilps))
                  then err "constructor result: universe levels"
                  else if length args <> np + ini then err "constructor result: arity"
                  else if not (ListPair.allEq (fn (a, v) => tid a = tid v) (List.take (args, np), params))
                  then err "constructor result: parameters"
                  else if List.exists mentions (List.drop (args, np)) then err "constructor result: index mentions the inductive"
                  else ()
              | _ => err "constructor result is not the inductive"
            end
    in walk (ty, instLevels [] ity, 0, []) end

  fun resultLevel (ty, n) =
    let
      fun go (t, k) =
        case node (whnf t) of
          Pi (_, b) => go (b, k + 1)
        | Sort l => if k = n then l else err "inductive: arity"
        | _ => err "inductive type does not end in a sort"
    in go (ty, 0) end

  (* checking a proof: nodes and cache entries made meanwhile are of the proof tier *)
  fun inProof g =
    (Config.inProof := true;
     (g () before Config.inProof := false) handle e => (Config.inProof := false; raise e))

  fun dropProofTier (f: file) = (clearTemp (); clearCaches (); forgetTemp f)

  (* the block of a recursor: that of X for X.rec and X.rec_k *)
  fun recBlock name =
    let
      val base =
        if String.isSuffix ".rec" name then String.substring (name, 0, size name - 4)
        else
          let
            val (pre, _) = Substring.splitr Char.isDigit (Substring.full name)
            val p = Substring.string pre
          in
            if String.isSuffix ".rec_" p then String.substring (p, 0, size p - 5)
            else err ("recursor name " ^ name)
          end
      val I = Name.intern base
    in
      case IHT.find groupOf I of
        SOME g => (case IHT.find groups g of SOME l => l | NONE => [I])
      | NONE => [I]
    end

  fun decl (f: file) (modName: string) (sx: Sx.sx list) =
    let
      fun run name lps idxs body =
        let
          val t0 = Time.now ()
          val _ = deadline := SOME (Time.+ (t0, !Config.declTime))
          val _ = Config.declNodes := 0
          fun attempt () = (checkLps f (lps, idxs); body ())
                        handle Unknown c => Deferred c
                             | TypeError m => Failed m
                             | TC.Timeout => TimedOut
                             | Subscript => Failed "subscript (malformed input?)"
                             | Interrupt => (print ("    interrupted in " ^ name ^ "\n"); TextIO.flushOut TextIO.stdOut; raise Interrupt)
          val _ = Config.tracing := (name = !Config.traceDecl)
          val _ = Config.profiling := (name = !Config.profileDecl)
          val outcome0 = attempt () before (Config.tracing := false; Config.profiling := false)
          val _ = if name = !Config.profileDecl then
                    let
                      val l = ref []
                      val _ = Array.app (List.app (fn kv => l := kv :: !l)) (!(#tab profile))
                      val top = List.take (ListMergeSortish.sort (!l), Int.min (25, length (!l)))
                    in
                      List.app (fn (k, n) => print ("    [profile] " ^ (if k mod 2 = 0 then "unfold " else "iota ") ^
                                                    Name.name (k div 2) ^ ": " ^ Int.toString n ^ "\n")) top
                    end
                  else ()
          (* a failure is checked again with every cache and the temporary generations dropped:
             a different answer would mean that something cached was wrong *)
          val outcome =
            case outcome0 of
              Failed m =>
                (clearEnvCaches (); clearTemp (); clearCaches (); forgetTemp f;
                 deadline := SOME (Time.+ (Time.now (), !Config.declTime));
                 Config.declNodes := 0;
                 case attempt () of
                   Ok => (Config.retried := !Config.retried + 1;
                          print ("    " ^ name ^ ": failed, then checked after the caches were dropped: " ^
                                 String.substring (m, 0, Int.min (size m, 300)) ^ "\n");
                          Ok)
                 | r => (Config.retryFail := !Config.retryFail + 1; r))
            | r => r
          val dt = Time.toReal (Time.- (Time.now (), t0))
        in
          deadline := NONE;
          case outcome of
            Deferred c => pending := (c, (name, fn () => decl f modName sx)) :: !pending
          | _ => (
          results := (modName, name, outcome, dt) :: !results;
          if !Config.verbose orelse (case outcome of Ok => false | Trusted => false | NoProof => false | _ => true) orelse dt > 2.0
          then print ("    " ^ name ^ ": " ^
                      (case outcome of Ok => "ok" | Trusted => "trusted" | NoProof => "statement only"
                                     | TimedOut => "TIMEOUT" | Failed m => "FAIL " ^ m | Deferred _ => "") ^
                      " (" ^ Real.fmt (StringCvt.FIX (SOME 2)) dt ^ " s)\n") before TextIO.flushOut TextIO.stdOut
          else ())
        end
      (* a declaration whose check fails is still added (by its type, if that converts), so that
         what follows can be checked relative to it *)
      fun addAnyway (name, lps, tyi, info) =
        (add (name, lps, convType f tyi, info) handle TypeError _ => () | TC.Timeout => () | Unknown _ => ())
    in
      case sx of
        [Sx.A "axiom", n, l, Sx.I ty] =>
          let val name = Sx.str n val lps = lpsOf l in
            run name lps [ty] (fn () => (add (name, lps, convType f ty, CAx); Ok))
          end
      | [Sx.A "def", n, l, Sx.I ty, Sx.I v, hint] =>
          let val name = Sx.str n val lps = lpsOf l in
            run name lps [ty, v] (fn () =>
              let
                val t = convType f ty
                val value = conv f (v, emptyCtx)
              in
                if defeq (tyOf value, t) then (add (name, lps, t, CDef {value = value, height = hintHeight hint}); Ok)
                else (add (name, lps, t, CAx); Failed "value does not have the declared type")
              end)
          end
      | [Sx.A "thm", n, l, Sx.I ty, Sx.I v] =>
          let val name = Sx.str n val lps = lpsOf l in
            run name lps (if !Config.skipProofs then [ty] else [ty, v]) (fn () =>
              let val t = convType f ty in
                if not (Level.isZeroL (sortOf (tyOf t))) then (add (name, lps, t, CThm); Failed "theorem statement is not a proposition")
                else
                  if !Config.skipProofs then (add (name, lps, t, CThm); NoProof) else
                  (add (name, lps, t, CThm);
                   case GArr.sub (#raws f) v of
                     RS l =>
                       (* the exporter's placeholder for a proof left out (Sort 0) *)
                       if Level.isZero (GArr.sub (#levels f) l) then NoProof
                       else Failed "proof does not prove the statement"
                   | _ =>
                       if inProof (fn () => defeq (tyOf (conv f (v, emptyCtx)), t)) then Ok
                       else Failed "proof does not prove the statement")
              end handle e as TypeError _ => (addAnyway (name, lps, ty, CThm); raise e)
                       | e as TC.Timeout => (addAnyway (name, lps, ty, CThm); raise e))
          end
      | [Sx.A "opaque", n, l, Sx.I ty, Sx.I v] =>
          let val name = Sx.str n val lps = lpsOf l in
            run name lps [ty, v] (fn () =>
              let val t = convType f ty val value = conv f (v, emptyCtx) in
                add (name, lps, t, COpq);
                if defeq (tyOf value, t) then Ok else Failed "value does not have the declared type"
              end)
          end
      | [Sx.A "quot", n, l, Sx.I ty] =>
          let
            val name = Sx.str n val lps = lpsOf l
            val k = case name of "Quot" => 0 | "Quot.mk" => 1 | "Quot.lift" => 2 | _ => 3
          in run name lps [ty] (fn () => (add (name, lps, convType f ty, CQuot k); Trusted)) end
      | [Sx.A "ind", n, l, Sx.I ty, Sx.I np, Sx.I ni, Sx.Lst ctors, Sx.I isRec] =>
          let val name = Sx.str n val lps = lpsOf l in
            run name lps [ty] (fn () =>
              let
                val t = convType f ty
                val level = resultLevel (t, np + ni)
              in
                add (name, lps, t, CInd {np = np, ni = ni, ctors = map (Name.intern o Sx.str) ctors,
                                         isRec = isRec = 1, level = level});
                block := !block @ [Name.intern name];
                Ok
              end)
          end
      | [Sx.A "ctor", n, l, Sx.I ty, ind, Sx.I np, Sx.I nf] =>
          let val name = Sx.str n val lps = lpsOf l in
            run name lps [ty] (fn () =>
              let val t = convType f ty in
                add (name, lps, t, CCtor {ind = Name.intern (Sx.str ind), np = np, nf = nf});
                checkCtor (t, Sx.str ind, np, nf);
                Ok
              end)
          end
      | [Sx.A "rec", n, l, Sx.I ty, Sx.I np, Sx.I ni, Sx.I nmot, Sx.I nmin, Sx.I k, Sx.Lst rules] =>
          let val name = Sx.str n val lps = lpsOf l in
            run name lps (ty :: map (fn r => case Sx.list r of [_, _, Sx.I x] => x | _ => raise Fail "rule") rules)
              (fn () =>
                let
                  val t = convType f ty
                  val _ = addDecl (Name.intern name, {lps = lps, ty = t, info = CRec {np = np, ni = ni,
                             nmot = nmot, nmin = nmin, k = k = 1, rules = [], ind = NONE}})
                  val rs = map (fn r => case Sx.list r of
                                          [c, Sx.I nf, Sx.I rhs] => (Name.intern (Sx.str c), nf, conv f (rhs, emptyCtx))
                                        | _ => raise Fail "rule") rules
                  val ind = case rs of
                              (c, _, _) :: _ => (case lookup c of SOME {info = CCtor {ind, ...}, ...} => SOME ind | _ => NONE)
                            | [] => NONE
                in
                  add (name, lps, t, CRec {np = np, ni = ni, nmot = nmot, nmin = nmin, k = k = 1,
                                           rules = rs, ind = ind});
                  (* compared with the recursor generated from its block; in the proof tier, which
                     is dropped afterwards (the generation makes terms about undeclared
                     auxiliary types) *)
                  (inProof (fn () =>
                     Ind.checkRec (recBlock name, Name.intern name, lps, t,
                                   {np = np, ni = ni, nmot = nmot, nmin = nmin, k = k = 1, rules = rs}))
                   before dropProofTier f)
                  handle e => (dropProofTier f; raise e);
                  Ok
                end)
          end
      | Sx.A "size" :: _ => ()
      | _ => print ("    unknown declaration form\n")
    end

  (* after a declaration: the proof tier (temporary nodes, proof caches) is dropped once it is
     larger than a batch; the environment caches are emptied (their nodes stay) past their limit *)
  fun maybeClear (f: file) =
    ((if tempCount () > !Config.tempLimit orelse cacheEntries () > !Config.tempLimit then
        (clearTemp (); clearCaches (); forgetTemp f; Config.clears := !Config.clears + 1)
      else ());
     if envEntries () > !Config.envCacheLimit orelse envGenCount () > !Config.envCacheLimit then
       (* type slots of the remaining nodes may hold nodes of that generation: they are only
          dropped from the table, which costs sharing, not correctness *)
       (clearEnvCaches (); clearTemp (); clearCaches (); forgetTemp f; Config.envClears := !Config.envClears + 1)
     else ())

  val groupCounter = ref 0
  fun loadModule (path: string, modName: string) =
    let
      val f = newFile ()
      val _ = (HT.clear ctxTab; HT.clear prefixTab; ctxCounter := 0)
      val prevInd = ref false
      fun sample () =
        (Config.declCount := !Config.declCount + 1;
         if !Config.gcDecls > 0 andalso Int.rem (!Config.declCount, !Config.gcDecls) = 0 then
           print ("    [memory] " ^ modName ^ " after " ^ Int.toString (!Config.declCount) ^
                  " declarations: live heap " ^ Int.toString (Config.liveMB ()) ^ " MB, nodes perm " ^
                  Int.toString (permCount ()) ^ " env-cache " ^ Int.toString (envGenCount ()) ^ " temp " ^ Int.toString (tempCount ()) ^ "\n")
         else ())
      fun drain () =
        case !ready of
          [] => ()
        | r :: rest => (ready := rest; r (); maybeClear f; drain ())
      fun item (Sx.Lst (Sx.A "L" :: Sx.I i :: rest)) = addLevel f (i, rest)
        | item (Sx.Lst (Sx.A "E" :: Sx.I i :: rest)) = addExpr f (i, rest)
        | item (Sx.Lst (l as Sx.A "size" :: _)) = ()
        | item (Sx.Lst (l as Sx.A "ind" :: n :: _)) =
            let val c = Name.intern (Sx.str n) in
              if !prevInd then () else groupCounter := !groupCounter + 1;
              prevInd := true;
              IHT.insert groupOf (c, !groupCounter);
              IHT.insert groups (!groupCounter,
                (case IHT.find groups (!groupCounter) of SOME l => l | NONE => []) @ [c]);
              decl f modName l; maybeClear f; drain ()
            end
        | item (Sx.Lst l) = (prevInd := false; decl f modName l; maybeClear f; drain (); sample ())
        | item _ = raise Fail "bad item"
    in
      Sx.parseFile path item;
      List.app (fn (c, (n, _)) =>
        results := (modName, n, Failed ("unknown constant " ^ Name.name c), 0.0)
                   :: !results) (!pending);
      pending := []
    end
end
