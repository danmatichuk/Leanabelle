(* The environment, weak head normalisation, type inference (the type slot of a node) and
   definitional equality, after Lean 4's kernel (type_checker.cpp, inductive.cpp, quot.cpp),
   on the named terms of Term. All memo tables are keyed by nonces (pairs of nonces for
   definitional equality, a nonce and a variable for instantiation), as SAWCore's Cache. *)

structure TC =
struct
  open Term
  exception TypeError of string
  exception Timeout = Config.Timeout
  exception Unknown of int
  fun err s = raise TypeError s

  datatype cinfo =
      CAx
    | CDef of {value: term, height: int}
    | CThm
    | COpq
    | CInd of {np: int, ni: int, ctors: int list, isRec: bool, level: Level.level}
    | CCtor of {ind: int, np: int, nf: int}
    | CRec of {np: int, ni: int, nmot: int, nmin: int, k: bool,
               rules: (int * int * term) list, ind: int option}
    | CQuot of int
  type cdecl = {lps: int list, ty: term, info: cinfo}

  val env : cdecl IHT.t = IHT.new 65536
  fun lookup c = IHT.find env c
  (* a constant can be added twice (a recursor before and after its rules; a declaration
     checked again after it waited); the newer entry replaces the older *)
  fun addDecl (c, d: cdecl) = IHT.update env (c, d)

  val nNat = Name.intern "Nat"
  val nZero = Name.intern "Nat.zero"
  val nSucc = Name.intern "Nat.succ"
  val nTrue = Name.intern "Bool.true"
  val nFalse = Name.intern "Bool.false"
  val nQuotMk = Name.intern "Quot.mk"
  val natBin =
    map (fn (s, f) => (Name.intern s, f))
      [("Nat.add", fn (a, b) => SOME (a + b)),
       ("Nat.sub", fn (a, b) => SOME (if a > b then a - b else 0)),
       ("Nat.mul", fn (a, b) => SOME (a * b)),
       ("Nat.div", fn (a, b) => SOME (if b = 0 then 0 else a div b)),
       ("Nat.mod", fn (a, b) => SOME (if b = 0 then a else a mod b)),
       ("Nat.gcd", fn (a, b) =>
          let fun g (a, 0) = a | g (a, b) = g (b, a mod b) in SOME (g (a, b)) end),
       ("Nat.pow", fn (a, b) =>
          if b > 16777216 then NONE
          else if a > 1 andalso (IntInf.log2 a + 1) * b > 268435456 then
            (* a result over 2^28 bits (32 MB): stopped as a resource limit *)
            (print ("    [big nat] Nat.pow of a " ^ Int.toString (IntInf.log2 a + 1) ^ "-bit number to the " ^
                    Int.toString b ^ "\n");
             Config.bigNatStops := !Config.bigNatStops + 1; raise Config.Timeout)
          else SOME (IntInf.pow (a, b))),
       ("Nat.land", fn (a, b) => SOME (IntInf.andb (a, b))),
       ("Nat.lor", fn (a, b) => SOME (IntInf.orb (a, b))),
       ("Nat.xor", fn (a, b) => SOME (IntInf.xorb (a, b))),
       ("Nat.shiftLeft", fn (a, b) =>
          if b > 16777216 then NONE else SOME (IntInf.<< (a, Word.fromInt b))),
       ("Nat.shiftRight", fn (a, b) =>
          if b > 16777216 then SOME 0 else SOME (IntInf.~>> (a, Word.fromInt b)))]
  val natPred =
    map (fn (s, f) => (Name.intern s, f))
      [("Nat.beq", fn (a: int, b) => a = b), ("Nat.ble", fn (a, b) => a <= b)]
  val nLog2 = Name.intern "Nat.log2"

  val natConst = ref NONE
  fun natTy () =
    case !natConst of
      SOME t => t
    | NONE => let val t = mkConst (nNat, []) in promote t; natConst := SOME t; t end

  (* Caches in two tiers. The environment tier (...E) holds what was computed while the
     environment was built (statements, definitions and their values, inductive types,
     recursors) about permanent nodes; its results are made permanent and it is kept. The proof
     tier (...C) holds everything computed while a proof is checked, or about temporary nodes; it
     is dropped with the temporary generation after the proof (or a batch of proofs). *)
  val whnfE : term IHT.t = IHT.new 4096
  val whnfCoreE : term IHT.t = IHT.new 4096
  val defeqE : bool IHT.t = IHT.new 4096
  val unfoldE : term IHT.t = IHT.new 4096
  val tyTmp : term IHT.t = IHT.new 4096   (* types of permanent nodes found while checking a proof *)
  val whnfC : term IHT.t = IHT.new 4096
  val whnfCoreC : term IHT.t = IHT.new 4096
  val defeqC : bool IHT.t = IHT.new 4096
  val unfoldC : term IHT.t = IHT.new 4096
  fun newInst () : (int * int * int, term) HT.t =
    HT.new (fn (a, b, c) => Util.fin (Util.mix (Util.mix (Util.w a, Util.w b), Util.w c)),
            op =) 4096
  val instC = newInst ()
  val localsC : int list IHT.t = IHT.new 4096   (* free variables without a value, by nonce *)
  val instE = newInst ()
  fun tfind (e, tm) k = case IHT.find e k of NONE => IHT.find tm k | r => r
  fun envMode keyEnv = keyEnv andalso not (!Config.inProof)
  fun tstore (e, tm) (keyEnv, k, r) =
    if envMode keyEnv then (promoteEnv r; IHT.insert e (k, r)) else IHT.insert tm (k, r)
  fun bstore (e, tm) (keyPerm, k, b: bool) =
    if envMode keyPerm then IHT.insert e (k, b) else IHT.insert tm (k, b)
  val (whnfH, whnfM) = Stats.counter "whnf"
  val (whnfCoreH, whnfCoreM) = Stats.counter "whnf_core"
  val (defeqH, defeqM) = Stats.counter "defeq"
  val (instH, instM) = Stats.counter "instantiate"
  val (unfoldH, unfoldM) = Stats.counter "unfold (level instance of a value)"
  val (tyH, tyM) = Stats.counter "type slot (infer)"
  fun hit r = r := !r + 1

  fun clearCaches () =
    (IHT.clear whnfC; IHT.clear whnfCoreC; IHT.clear defeqC; IHT.clear unfoldC; HT.clear instC;
     IHT.clear localsC;
     IHT.clear tyTmp)
  fun cacheEntries () =
    IHT.count whnfC + IHT.count whnfCoreC + IHT.count defeqC + IHT.count unfoldC + HT.count instC +
    IHT.count tyTmp
  fun clearEnvCaches () =
    (IHT.clear whnfE; IHT.clear whnfCoreE; IHT.clear defeqE; IHT.clear unfoldE; HT.clear instE;
     clearEnvGen ())
  fun envEntries () =
    IHT.count whnfE + IHT.count whnfCoreE + IHT.count defeqE + IHT.count unfoldE + HT.count instE

  (* time limit of a declaration *)
  val deadline = Config.deadline
  val tick = Config.tick

  (* b[v := a], cached by (b, v, a) *)
  fun inst1 (b, v, a) =
    let val i = varId v in
      if not (member (i, fvs b)) then b
      else
        let val key = (tid b, i, tid a) in
          case (case HT.find instE key of NONE => HT.find instC key | r => r) of
            SOME r => (hit instH; r)
          | NONE => (hit instM;
                     let val r = substMany [(i, a)] b in
                       if envMode (isEnv b andalso isEnv a) then (promoteEnv r; HT.insert instE (key, r))
                       else HT.insert instC (key, r);
                       r
                     end)
        end
    end

  (* f applied to args, the lambdas of f taken by the arguments at once *)
  fun beta (f, args) =
    let
      fun peel (f, [], sigma) = (f, [], sigma)
        | peel (f, a :: rest, sigma) =
            (case node f of
               Lam (v, b) => peel (b, rest, (varId v, a) :: sigma)
             | _ => (f, a :: rest, sigma))
    in
      case (node f, args) of
        (Lam (v, b), [a]) => inst1 (b, v, a)
      | _ =>
          let val (body, rest, sigma) = peel (f, args, [])
          in mkApps (substMany sigma body, rest) end
    end

  fun declOf c = case lookup c of SOME d => d | NONE => raise Unknown c

  fun levelSubst (lps, ls) =
    if length lps <> length ls then err "wrong number of universe levels"
    else ListPair.zip (lps, ls)

  fun valueOf f =
    case node f of
      Const (c, ls) =>
        (case lookup c of
           SOME {lps, info = CDef {value, ...}, ...} =>
             (case tfind (unfoldE, unfoldC) (tid f) of
                SOME r => (hit unfoldH; SOME r)
              | NONE =>
                  (hit unfoldM;
                   let val r = instLevels (levelSubst (lps, ls)) value
                   in tstore (unfoldE, unfoldC) (isEnv f, tid f, r); SOME r end))
         | _ => NONE)
    | _ => NONE

  fun deltaHeight t =
    case node (headOf t) of
      Const (c, _) => (case lookup c of SOME {info = CDef {height, ...}, ...} => SOME height | _ => NONE)
    | _ => NONE

  (* profile of one declaration (MLCHECK_PROFILE): unfoldings by constant, iota steps by recursor *)
  val profile : int IHT.t = IHT.new 1024
  val counted = ref 0
  fun count k = if !Config.profiling then
                  (IHT.update profile (k, 1 + (case IHT.find profile k of SOME n => n | NONE => 0));
                   counted := !counted + 1;
                   if Int.rem (!counted, 20000) = 0 then
                     print ("    [profile] " ^ Int.toString (!counted) ^ " steps, stack " ^
                            Int.toString (#sizeStacks (PolyML.Statistics.getLocalStats ()) div 1048576) ^
                            " MB, now " ^ (if k mod 2 = 0 then "unfold " else "iota ") ^ Name.name (k div 2) ^ "\n")
                   else ())
                else ()
  (* the free variables of a term that have no value (not let-bound), sorted; memo by nonce *)
  fun freeLocals t =
    if null (fvs t) then []
    else
      case IHT.find localsC (tid t) of
        SOME r => r
      | NONE =>
          let
            fun bnd (v, b) =
              let val (i, ty, x) = varParts v
              in union (union (freeLocals ty, case x of SOME y => freeLocals y | NONE => []),
                        remove (i, freeLocals b)) end
            val r =
              case node t of
                Var (i, ty, NONE) => union ([i], freeLocals ty)
              | Var (_, ty, SOME v) => union (freeLocals ty, freeLocals v)
              | App (f, a) => union (freeLocals f, freeLocals a)
              | Lam vb => bnd vb
              | Pi vb => bnd vb
              | Let vb => bnd vb
              | Proj (_, _, e) => freeLocals e
              | _ => []
          in IHT.insert localsC (tid t, r); r end

  fun unfold t =
    let val (f, args) = spine t
        val _ = case node f of
                  Const (c, _) =>
                    count (2 * c)
                | _ => ()
    in
      case valueOf f of SOME v => SOME (beta (v, args)) | NONE => NONE
    end

  fun ctorInfo t =
    case node t of
      Const (c, _) => (case lookup c of SOME {info = CCtor x, ...} => SOME x | _ => NONE)
    | _ => NONE
  fun isCtorApp t = isSome (ctorInfo (headOf t))
  fun structLike I =
    case lookup I of
      SOME {info = CInd (x as {ni = 0, ctors = [c], isRec = false, ...}), ...} =>
        (* a constructor not declared yet: the question has no answer yet (a "no" could be
           cached), so the declaration waits for it *)
        (case lookup c of SOME {info = CCtor {nf, ...}, ...} => SOME (x, c, nf) | _ => raise Unknown c)
    | SOME _ => NONE
    | NONE => raise Unknown I

  (* ---- the type slot ---- *)
  fun tyOf t =
    case getTy t of
      SOME u => (hit tyH; u)
    | NONE =>
        (case (if isEnv t then IHT.find tyTmp (tid t) else NONE) of
           SOME u => (hit tyH; u)
         | NONE =>
             (hit tyM;
              let val u = infer t in
                if not (isEnv t) then setTy (t, SOME u)
                else if !Config.inProof andalso gen u < gen t then IHT.insert tyTmp (tid t, u)
                else (promoteEnv u; setTy (t, SOME u));
                u
              end))

  and constType (c, ls) =
    let val {lps, ty, ...} = declOf c in instLevels (levelSubst (lps, ls)) ty end

  and sortOf t =
    case node (whnf t) of
      Sort l => l
    | _ => err ("not a type: " ^ toString 4 t)

  and infer t =
    case node t of
      Sort l => mkSort (Level.succ l)
    | Const (c, ls) => constType (c, ls)
    | Var (_, a, _) => a
    | App (f, a) =>
        (case node (whnf (tyOf f)) of
           Pi (v, b) => inst1 (b, v, a)
         | _ => err "application of a non-function")
    | Lam (v, b) => mkPi (v, tyOf b)
    | Pi (v, b) => mkSort (Level.imax (sortOf (tyOf (varTy v)), sortOf (tyOf b)))
    | Let (v, b) => inst1 (tyOf b, v, varVal v)
    | Lit _ => natTy ()
    | Proj (s, i, e) => projType (s, i, e)

  (* the type of field i of e, a structure s *)
  and projType (s, i, e) =
    let
      val ety = whnf (tyOf e)
      val (h, args) = spine ety
      val (ls, I) = case node h of Const (c, ls) => (ls, c) | _ => err "projection of a non-structure"
      val _ = if I = s then () else err "projection: wrong structure"
      val _ = case lookup I of
                SOME {info = CInd {ctors = [c], ...}, ...} =>
                  if isSome (lookup c) then () else raise Unknown c
              | _ => ()
      val ({np, ...}, ctor, nf) =
        case structLike I of SOME x => x | NONE => err "projection of a non-structure-like type"
      val _ = if i < nf andalso length args = np then () else err "projection: bad index or parameters"
      fun walk (t, k, args) =
        case node (whnf t) of
          Pi (v, b) =>
            (case args of
               a :: rest => walk (inst1 (b, v, a), k, rest)
             | [] => if k = i then varTy v else walk (inst1 (b, v, mkProj (s, k, e)), k + 1, []))
        | _ => err "projection: constructor type"
    in walk (constType (ctor, ls), 0, args) end

  and isProp t = Level.isZeroL (sortOf (tyOf t)) handle TypeError _ => false

  (* ---- weak head normal forms ---- *)
  (* whnf_core as a loop of single steps: only the result for the term asked about is cached
     (caching every intermediate term made the stack as deep as the reduction was long) *)
  and whnfCore t =
    if whnfCoreFinal t then t
    else
      case tfind (whnfCoreE, whnfCoreC) (tid t) of
        SOME r => (hit whnfCoreH; r)
      | NONE =>
          (hit whnfCoreM;
           let
             fun loop u =
               if whnfCoreFinal u then u
               else
                 case (if tid u = tid t then NONE else tfind (whnfCoreE, whnfCoreC) (tid u)) of
                   SOME r => r
                 | NONE => (case whnfStep u of SOME u' => loop u' | NONE => u)
             val r = loop t
           in tstore (whnfCoreE, whnfCoreC) (isEnv t, tid t, r); r end)

  and whnfCoreFinal t =
    case node t of
      Sort _ => true | Pi _ => true | Lam _ => true | Lit _ => true | Const _ => true
    | Var (_, _, NONE) => true
    | _ => false

  (* one step of whnf_core, or NONE when there is none *)
  and whnfStep t =
    (tick ();
     case node t of
       Var (_, _, SOME v) => SOME v
     | Let (v, b) => SOME (inst1 (b, v, varVal v))
     | Proj (_, i, e) => reduceProj (i, e)
     | App _ =>
         let
           val (f0, args) = spine t
           val f = whnfCore f0
         in
           case node f of
             Lam _ => SOME (beta (f, args))
           | _ =>
               if tid f = tid f0 then reduceRec (f, args)
               else SOME (mkApps (f, args))
         end
     | _ => NONE)

  and reduceProj (i, e) =
    let
      val c = whnf e
      val (h, args) = spine c
    in
      case ctorInfo h of
        SOME {np, nf, ...} =>
          if length args = np + nf then SOME (List.nth (args, np + i)) else NONE
      | NONE => NONE
    end

  and reduceRec (f, args) =
    case node f of
      Const (c, ls) =>
        (case lookup c of
           SOME {lps, info = CRec r, ...} => (count (2 * c + 1); iota (r, f, lps, ls, args))
         | SOME {info = CQuot 2, ...} => quotRed (args, 5, 3)
         | SOME {info = CQuot 3, ...} => quotRed (args, 4, 3)
         | _ => NONE)
    | _ => NONE

  and quotRed (args, qi, fi) =
    if length args <= qi then NONE
    else
      let val (h, margs) = spine (whnf (List.nth (args, qi))) in
        case node h of
          Const (c, _) =>
            if c = nQuotMk andalso length margs = 3 then
              SOME (mkApps (mkApp (List.nth (args, fi), List.nth (margs, 2)),
                            List.drop (args, qi + 1)))
            else NONE
        | _ => NONE
      end

  and natLitToCtor n =
    if n = 0 then mkConst (nZero, []) else mkApp (mkConst (nSucc, []), mkLit (n - 1))

  and iota ({np, ni, nmot, nmin, k, rules, ind}, f, lps, ls, args) =
    let val majorIdx = np + nmot + nmin + ni in
      if length args <= majorIdx then NONE
      else
        let
          val major0 = List.nth (args, majorIdx)
          val major1 = if k then toCtorWhenK (ind, rules, major0) else major0
          val major2 = whnf major1
          val major3 = case node major2 of Lit n => natLitToCtor n | _ => major2
          val major =
            case ind of
              SOME I => if isCtorApp major3 then major3 else toCtorWhenStruct (I, major3)
            | NONE => major3
          val (mf, margs) = spine major
        in
          case node mf of
            Const (c, _) =>
              (case List.find (fn (c', _, _) => c' = c) rules of
                 SOME (_, nf, rhs) =>
                   let val nma = length margs in
                     if nma < nf then NONE
                     else
                       let
                         val key = Util.pairKey (tid rhs, tid f)
                         val rhs' =
                           case tfind (unfoldE, unfoldC) key of
                             SOME r => r
                           | NONE =>
                               let val r = instLevels (levelSubst (lps, ls)) rhs
                               in tstore (unfoldE, unfoldC) (isEnv f, key, r); r end
                         val pre = List.take (args, np + nmot + nmin)
                         val fields = List.drop (margs, nma - nf)
                         val rest = List.drop (args, majorIdx + 1)
                       in SOME (mkApps (beta (rhs', pre @ fields), rest)) end
                   end
               | NONE => NONE)
          | _ => NONE
        end
    end

  and toCtorWhenK (SOME I, [(ctor, _, _)], major) =
        let
          val ty = whnf (tyOf major)
          val (h, targs) = spine ty
        in
          case (node h, lookup I) of
            (Const (c, ls), SOME {info = CInd {np, ...}, ...}) =>
              if c <> I orelse length targs < np then major
              else
                let val m = mkApps (mkConst (ctor, ls), List.take (targs, np))
                in if defeq (ty, tyOf m) then m else major end
          | _ => major
        end
    | toCtorWhenK (_, _, major) = major

  and toCtorWhenStruct (I, major) =
    case structLike I of
      NONE => major
    | SOME ({np, ...}, ctor, nf) =>
        let
          val ty = whnf (tyOf major)
          val (h, targs) = spine ty
        in
          case node h of
            Const (c, ls) =>
              if c <> I orelse length targs <> np orelse isProp ty then major
              else
                mkApps (mkConst (ctor, ls),
                        targs @ List.tabulate (nf, fn j => mkProj (I, j, major)))
          | _ => major
        end

  and natValue t =
    case node (whnf t) of
      Lit n => SOME n
    | Const (c, []) => if c = nZero then SOME 0 else NONE
    | _ => NONE

  (* as Lean's reduce_nat: not on terms with free variables (forcing their arguments to whnf
     would evaluate open Nat terms in unary, e.g. toNat x + 2^31). Let-bound variables do not
     count: Lean's kernel substitutes a let value into the body, so there they are no variables *)
  and reduceNat t =
    if not (null (freeLocals t)) then NONE else
    let val (h, args) = spine t in
      case (node h, args) of
        (Const (c, []), [a]) =>
          if c = nSucc then
            (case natValue a of SOME n => SOME (mkLit (n + 1)) | NONE => NONE)
          else if c = nLog2 then
            (case natValue a of
               SOME n => SOME (mkLit (if n <= 0 then 0 else IntInf.log2 n))
             | NONE => NONE)
          else NONE
      | (Const (c, []), [a, b]) =>
          (case List.find (fn (d, _) => d = c) natBin of
             SOME (_, f) =>
               (case natValue a of
                  NONE => NONE
                | SOME x =>
                    (case natValue b of
                       NONE => NONE
                     | SOME y =>
                         (if IntInf.log2 (Int.max (Int.abs x, 1)) > 1048576 orelse IntInf.log2 (Int.max (Int.abs y, 1)) > 1048576
                          then print ("    [big nat] " ^ Name.name c ^ " of " ^ Int.toString (IntInf.log2 (Int.max (x, 1))) ^
                                      " and " ^ Int.toString (IntInf.log2 (Int.max (y, 1))) ^ " bits\n")
                          else ();
                          case f (x, y) of
                            SOME r =>
                              (if r > 0 andalso IntInf.log2 r > 67108864 then
                                 (print ("    [big nat] " ^ Name.name c ^ ": a result of " ^ Int.toString (IntInf.log2 r) ^ " bits\n");
                                  Config.bigNatStops := !Config.bigNatStops + 1; raise Config.Timeout)
                               else SOME (mkLit r))
                          | NONE => NONE)))
           | NONE =>
               (case List.find (fn (d, _) => d = c) natPred of
                  SOME (_, f) =>
                    (case natValue a of
                       NONE => NONE
                     | SOME x =>
                         (case natValue b of
                            NONE => NONE
                          | SOME y => SOME (mkConst (if f (x, y) then nTrue else nFalse, []))))
                | NONE => NONE))
      | _ => NONE
    end

  and whnf t =
    case node t of
      Sort _ => t | Pi _ => t | Lam _ => t | Lit _ => t
    | Var (_, _, NONE) => t
    | _ =>
        (case tfind (whnfE, whnfC) (tid t) of
           SOME r => (hit whnfH; r)
         | NONE =>
             (hit whnfM;
              let
                fun loop t =
                  let val t1 = whnfCore t in
                    case reduceNat t1 of
                      SOME r => loop r
                    | NONE => (case unfold t1 of SOME r => loop r | NONE => t1)
                  end
                val r = loop t
              in tstore (whnfE, whnfC) (isEnv t, tid t, r); r end))

  (* ---- definitional equality ---- *)
  and defeq (t, s) =
    if !Config.tracing then
      (* the calls that take more than 0.3 s, innermost first *)
      let
        val t0 = Time.now ()
        val r = defeq0 (t, s)
        val dt = Time.toReal (Time.- (Time.now (), t0))
      in
        if dt > 0.3 andalso !Config.traceLines < 300 then
          (Config.traceLines := !Config.traceLines + 1;
           print ("  [slow defeq " ^ Real.fmt (StringCvt.FIX (SOME 2)) dt ^ " s -> " ^ Bool.toString r ^ "] " ^
                  toString 8 t ^ "  =?=  " ^ toString 8 s ^ "\n"))
        else ();
        r
      end
    else defeq0 (t, s)
  and defeq0 (t, s) =
    tid t = tid s orelse
    (case (node t, node s) of
       (Sort a, Sort b) => Level.eq (a, b)
     | (Lit n, Lit m) => n = m
     | _ =>
         let val key = Util.pairKey (Int.min (tid t, tid s), Int.max (tid t, tid s)) in
           case tfind (defeqE, defeqC) key of
             SOME b => (hit defeqH; b)
           | NONE =>
               (hit defeqM;
                let val b = defeqCore (t, s)
                in bstore (defeqE, defeqC) (isEnv t andalso isEnv s, key, b); b end)
         end)

  and binderEq (t, v1, b1, s, v2, b2) =
    defeq (varTy v1, varTy v2) andalso
    (if tid v1 = tid v2 then defeq (b1, b2)
     else if not (member (varId v1, fvs s)) then defeq (b1, inst1 (b2, v2, v1))
     else
       let val x = mkVar (freshId (), varTy v1, NONE)
       in defeq (inst1 (b1, v1, x), inst1 (b2, v2, x)) end)

  and quick (t, s) =
    case (node t, node s) of
      (Sort a, Sort b) => SOME (Level.eq (a, b))
    | (Lit n, Lit m) => SOME (n = m)
    | (Lam (v1, b1), Lam (v2, b2)) => SOME (binderEq (t, v1, b1, s, v2, b2))
    | (Pi (v1, b1), Pi (v2, b2)) => SOME (binderEq (t, v1, b1, s, v2, b2))
    | _ => NONE

  and defeqCore (t, s) =
    (tick ();
     case quick (t, s) of
       SOME b => b
     | NONE =>
         let val ty = tyOf t in
           if isProp ty then defeq (ty, tyOf s)
           else
             let
               val t1 = whnfCore t
               val s1 = whnfCore s
             in
               if tid t1 <> tid t orelse tid s1 <> tid s then
                 (tid t1 = tid s1 orelse
                  (case quick (t1, s1) of SOME b => b | NONE => lazyDelta (t1, s1)))
               else lazyDelta (t1, s1)
             end
         end)

  and step (t, s) =
    let
      val t1 = whnfCore t
      val s1 = whnfCore s
    in
      tid t1 = tid s1 orelse (case quick (t1, s1) of SOME b => b | NONE => lazyDelta (t1, s1))
    end

  and sameHeadArgs (t, s) =
    let
      val (f, xs) = spine t
      val (g, ys) = spine s
    in
      case (node f, node g) of
        (Const (c, ls), Const (d, ms)) =>
          c = d andalso length xs = length ys andalso
          ListPair.allEq Level.eq (ls, ms) andalso ListPair.allEq defeq (xs, ys)
      | _ => false
    end

  and lazyDelta (t, s) =
    case reduceNat t of
      SOME t' => defeq (t', s)
    | NONE =>
    case reduceNat s of
      SOME s' => defeq (t, s')
    | NONE =>
        (case (deltaHeight t, deltaHeight s) of
           (NONE, NONE) => stuck (t, s)
         | (SOME _, NONE) => step (valOf (unfold t), s)
         | (NONE, SOME _) => step (t, valOf (unfold s))
         | (SOME ht, SOME hs) =>
             if ht < hs then step (t, valOf (unfold s))
             else if hs < ht then step (valOf (unfold t), s)
             else sameHeadArgs (t, s) orelse step (valOf (unfold t), valOf (unfold s)))

  and stuck (t, s) =
    (case (node t, node s) of
       (Const (c, ls), Const (d, ms)) =>
         c = d andalso ListPair.allEq Level.eq (ls, ms)
     | (Proj (_, i, e), Proj (_, j, f)) => i = j andalso defeq (e, f)
     | _ => false)
    orelse appEq (t, s)
    orelse etaExp (t, s) orelse etaExp (s, t)
    orelse etaStruct (t, s) orelse etaStruct (s, t)
    orelse natSucc (t, s) orelse natSucc (s, t)
    orelse unitLike (t, s)

  and appEq (t, s) =
    case (node t, node s) of
      (App _, App _) =>
        let
          val (f, xs) = spine t
          val (g, ys) = spine s
        in length xs = length ys andalso defeq (f, g) andalso ListPair.allEq defeq (xs, ys) end
    | _ => false

  and etaExp (t, s) =
    case (node t, node s) of
      (Lam (v, b), Lam _) => false
    | (Lam (v, b), _) =>
        (case node (whnf (tyOf s)) of
           Pi (w, _) =>
             defeq (varTy v, varTy w) andalso
             (if not (member (varId v, fvs s)) then defeq (b, mkApp (s, v))
              else
                let val x = mkVar (freshId (), varTy v, NONE)
                in defeq (inst1 (b, v, x), mkApp (s, x)) end)
         | _ => false)
    | _ => false

  and etaStruct (t, s) =
    let val (h, args) = spine s in
      case ctorInfo h of
        SOME {ind, np, nf} =>
          (case structLike ind of
             SOME _ =>
               length args = np + nf andalso defeq (tyOf t, tyOf s) andalso
               List.all (fn j => defeq (mkProj (ind, j, t), List.nth (args, np + j)))
                 (List.tabulate (nf, fn j => j))
           | NONE => false)
      | NONE => false
    end

  and natSucc (t, s) =
    case node t of
      Lit n =>
        let val (h, args) = spine s in
          case (node h, args) of
            (Const (c, []), [x]) => c = nSucc andalso n > 0 andalso defeq (mkLit (n - 1), x)
          | (Const (c, []), []) => c = nZero andalso n = 0
          | _ => false
        end
    | _ => false

  and unitLike (t, s) =
    let val ty = whnf (tyOf t) in
      case node (headOf ty) of
        Const (I, _) =>
          (case structLike I of
             SOME (_, _, 0) => defeq (ty, tyOf s)
           | _ => false)
      | _ => false
    end
end
