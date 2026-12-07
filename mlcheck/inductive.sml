(* Recursors generated from inductive types (after Lean 4's kernel, inductive.cpp), to be compared
   with the declared ones.

   The block of an inductive type is the consecutive ind lines of its file (a mutual block). Nested
   occurrences (an inductive J of another block applied to parameters that mention the block, as
   Array Syntax in Syntax) are replaced, in discovery order, by auxiliary types: J's constructors
   with those parameters, themselves searched for nested occurrences (List Syntax in Array.mk).
   The extended block gets motives, minor premises, recursors and rules as a mutual block; then
   the auxiliary types and constructors are translated back to the nested occurrences. The
   recursor of the k-th auxiliary type is <first type>.rec_k.

   Checked on the way: strict positivity in the extended block (nested parameters must not mention
   field variables); which universes the motives may eliminate into (large elimination); the K
   flag; the counts of the declared recursor.

   All of this runs in the proof tier: the auxiliary types are not declared, so terms that mention
   them are not well typed, and they are dropped (with the rest of the tier) right after the
   comparison. *)

structure Ind =
struct
  open Term TC

  fun fresh ty = mkVar (freshId (), ty, NONE)
  fun pis (vs, body) = List.foldr (fn (v, b) => mkPi (v, b)) body vs
  fun lams (vs, body) = List.foldr (fn (v, b) => mkLam (v, b)) body vs

  fun instPis (t, []) = t
    | instPis (t, a :: rest) =
        (case node (whnf t) of
           Pi (v, b) => instPis (inst1 (b, v, a), rest)
         | _ => err "inductive: telescope too short")

  (* opens n binders with fresh variables (whnf to find them) *)
  fun openPis (t, 0) = ([], t)
    | openPis (t, n) =
        (case node (whnf t) of
           Pi (v, b) =>
             let
               val x = fresh (varTy v)
               val (xs, r) = openPis (inst1 (b, v, x), n - 1)
             in (x :: xs, r) end
         | _ => err "inductive: telescope too short")

  (* opens all binders after whnf *)
  fun openAll t =
    case node (whnf t) of
      Pi (v, b) =>
        let
          val x = fresh (varTy v)
          val (xs, r) = openAll (inst1 (b, v, x))
        in (x :: xs, r) end
    | _ => ([], whnf t)

  fun mentionsAny (names: int list) t =
    let
      val seen : bool IHT.t = IHT.new 64
      fun go t =
        case IHT.find seen (tid t) of
          SOME b => b
        | NONE =>
            let
              val b = case node t of
                        Const (c, _) => List.exists (fn d => d = c) names
                      | n => List.exists go (children n)
            in IHT.insert seen (tid t, b); b end
    in go t end

  (* a type of the extended block *)
  type ityp = {name: int, ni: int, idxTele: term,
               ctors: (int * int * term) list,             (* name, number of fields, type after params *)
               orig: (int * Level.level list * term list) option}   (* auxiliary: J, its levels, its parameters *)

  type generated = {names: int list, recs: (term * (int * int * term) list) list,
                    large: bool, k: bool}

  fun generate (block: int list, recLps: int list) : generated =
    let
      val first = hd block
      val {lps, ty = ty0, info = info0} = declOf first
      val (np, level) =
        case info0 of CInd {np, level, ...} => (np, level) | _ => err "recursor of a non-inductive"
      val lparams = map Level.param lps
      val (params, _) = openPis (ty0, np)
      val paramIds = map varId params
      fun realType I =
        case declOf I of
          {ty, info = CInd {np = np', ni, ctors, ...}, ...} =>
            if np' <> np then err "mutual block: different numbers of parameters"
            else
              {name = I, ni = ni, idxTele = instPis (ty, params),
               ctors = map (fn c =>
                          case declOf c of
                            {ty = cty, info = CCtor {nf, ...}, ...} => (c, nf, instPis (cty, params))
                          | _ => err "constructor expected") ctors,
               orig = NONE} : ityp
        | _ => err "inductive expected"

      (* the extended block, grown by the search for nested occurrences *)
      val types : ityp list ref = ref (map realType block)
      val auxKeys : (int * int) list ref = ref []             (* nonce of J As, auxiliary name *)
      val auxCtors : (int * (int * Level.level list * term list)) list ref = ref []
      fun names () = map #name (!types)
      val counter = ref 0

      fun newAux (J, ls, As) =
        let
          val _ = counter := !counter + 1
          val auxName = Name.intern ("_nested." ^ Name.name first ^ "." ^ Int.toString (!counter))
          val {lps = jlps, ty = jty, info = jinfo} = declOf J
          val (jni, jctors) = case jinfo of CInd {ni, ctors, ...} => (ni, ctors) | _ => err "nested: not inductive"
          val s = levelSubst (jlps, ls)
          val ctors =
            map (fn c =>
              case declOf c of
                {ty = cty, info = CCtor {nf, ...}, ...} =>
                  let val an = Name.intern (Name.name auxName ^ "." ^ Name.name c)
                  in auxCtors := (an, (c, ls, As)) :: !auxCtors;
                     (an, nf, instPis (instLevels s cty, As))
                  end
              | _ => err "constructor expected") jctors
        in
          types := !types @ [{name = auxName, ni = jni, idxTele = instPis (instLevels s jty, As),
                              ctors = ctors, orig = SOME (J, ls, As)}];
          auxName
        end

      (* replaces the nested occurrences in a constructor type *)
      fun replaceNested t0 =
        let
          val memo : term IHT.t = IHT.new 64
          fun go t =
            case IHT.find memo (tid t) of
              SOME r => r
            | NONE => let val r = go1 t in IHT.insert memo (tid t, r); r end
          and go1 t =
            case node t of
              App _ =>
                let val (h, args) = spine t in
                  case node h of
                    Const (J, ls) =>
                      (case lookup J of
                         SOME {info = CInd {np = jnp, ...}, ...} =>
                           if not (List.exists (fn d => d = J) (names ())) andalso length args >= jnp
                              andalso List.exists (mentionsAny (names ())) (List.take (args, jnp))
                           then
                             let
                               val As = List.take (args, jnp)
                               val _ = if List.all (fn a => List.all (fn i => List.exists (fn p => p = i) paramIds) (fvs a)) As
                                       then () else err "nested occurrence: parameters mention local variables"
                               val key = tid (mkApps (h, As))
                               val aux = case List.find (fn (k, _) => k = key) (!auxKeys) of
                                           SOME (_, a) => a
                                         | NONE => let val a = newAux (J, ls, As) in auxKeys := (key, a) :: !auxKeys; a end
                             in mkApps (mkApps (mkConst (aux, lparams), params), map go (List.drop (args, jnp))) end
                           else mkApps (go h, map go args)
                       | _ => mkApps (go h, map go args))
                  | _ => mkApps (go h, map go args)
                end
            | Var (i, ty, v) => mkVar (i, go ty, Option.map go v)
            | Lam (v, b) => mkLam (go v, go b)
            | Pi (v, b) => mkPi (go v, go b)
            | Let (v, b) => mkLet (go v, go b)
            | Proj (s, i, e) => mkProj (s, i, go e)
            | _ => t
        in go t0 end

      (* every constructor of every type, the auxiliary ones as they appear *)
      fun processFrom i =
        if i >= length (!types) then ()
        else
          let
            val ty as {name, ni, idxTele, ctors, orig} = List.nth (!types, i)
            val ctors' = map (fn (c, nf, t) => (c, nf, replaceNested t)) ctors
            val ts = !types
          in
            types := List.take (ts, i) @ [{name = name, ni = ni, idxTele = idxTele, ctors = ctors', orig = orig}] @
                     List.drop (ts, i + 1);
            processFrom (i + 1)
          end
      val _ = processFrom 0
      val tys = !types
      val nms = names ()
      fun indexOf c =
        let fun go (i, []) = NONE | go (i, x :: r) = if x = c then SOME i else go (i + 1, r)
        in go (0, nms) end
      fun tyConst name = mkConst (name, lparams)

      (* constructor telescopes: fields and the indices of the result *)
      fun ctorParts (c, nf, t) =
        let
          val (fs, r) = openPis (t, nf)
          val (h, args) = spine (whnf r)
          val _ = case node h of
                    Const (d, _) => if isSome (indexOf d) then () else err "constructor result not in the block"
                  | _ => err "constructor result not in the block"
          val _ = if length args >= np andalso ListPair.allEq (fn (a, p) => tid a = tid p) (List.take (args, np), params)
                  then () else err "constructor result: parameters"
        in (fs, List.drop (args, np), indexOf' h) end
      and indexOf' h = case node h of Const (d, _) => valOf (indexOf d) | _ => 0

      (* strict positivity in the extended block; the recursive fields: (ys, type index, indices) *)
      fun recursive f =
        let
          val fty = varTy f
        in
          if not (mentionsAny nms fty) then NONE
          else
            let
              val (ys, b) = openAll fty
              val _ = if List.exists (fn y => mentionsAny nms (varTy y)) ys then err "non-positive occurrence" else ()
              val (h, args) = spine b
            in
              case node h of
                Const (d, _) =>
                  (case indexOf d of
                     SOME k =>
                       if length args < np orelse not (ListPair.allEq (fn (a, p) => tid a = tid p) (List.take (args, np), params))
                       then err "recursive occurrence with other parameters"
                       else if List.exists (mentionsAny nms) (List.drop (args, np)) then err "inductive in an index of a recursive occurrence"
                       else SOME (ys, k, List.drop (args, np))
                   | NONE => err "non-positive occurrence")
              | _ => err "non-positive occurrence"
            end
        end

      (* universe of the motives *)
      val nctorsAll = List.foldl (fn ({ctors, ...}, n) => n + length ctors) 0 tys
      val largeOK =
        if Level.leq (Level.succ Level.zero, level) then true
        else if length tys > 1 then false
        else
          case #ctors (hd tys) of
            [] => true
          | [c] =>
              let val (fs, idxs, _) = ctorParts c in
                List.all (fn f =>
                  Level.isZeroL (sortOf (tyOf (varTy f))) orelse List.exists (fn a => tid a = tid f) idxs) fs
              end
          | _ => false
      val large = length recLps = length lps + 1
      val _ = if large andalso not largeOK then err "large elimination declared where only Prop is allowed"
              else if not large andalso largeOK then err "recursor declared without the large elimination it has"
              else if not large andalso length recLps <> length lps then err "recursor: universe parameters"
              else ()
      val elim = if large then Level.param (hd recLps) else Level.zero
      val recLevels = (if large then [Level.param (hd recLps)] else []) @ lparams
      val kflag = length tys = 1 andalso Level.isZero level andalso
                  (case #ctors (hd tys) of [(_, 0, _)] => true | _ => false)

      (* motives *)
      val motiveParts =
        map (fn {name, ni, idxTele, ...} =>
          let
            val (idx, _) = openPis (idxTele, ni)
            val x = fresh (mkApps (tyConst name, params @ idx))
            val C = fresh (pis (idx @ [x], mkSort elim))
          in (C, idx, x) end) tys
      val motives = map #1 motiveParts
      fun motive k = List.nth (motives, k)

      (* minor premises: per type, per constructor *)
      val minorParts =
        map (fn {name, ctors, ...} =>
          map (fn c as (cn, nf, _) =>
            let
              val (fs, idxs, k) = ctorParts c
              val recs = List.mapPartial (fn f => Option.map (fn r => (f, r)) (recursive f)) fs
              val ihs = map (fn (f, (ys, k', idx')) =>
                          fresh (pis (ys, mkApps (motive k', idx' @ [mkApps (f, ys)])))) recs
              val m = fresh (pis (fs @ ihs, mkApps (motive k, idxs @ [mkApps (mkConst (cn, lparams), params @ fs)])))
            in (cn, nf, m, fs, recs) end) ctors) tys
      val minors = List.concat (map (map #3) minorParts)

      fun recName k =
        if k < length block then Name.intern (Name.name (List.nth (block, k)) ^ ".rec")
        else Name.intern (Name.name first ^ ".rec_" ^ Int.toString (k - length block + 1))
      fun recConst k = mkConst (recName k, recLevels)
      val pre = params @ motives @ minors

      val recs =
        ListPair.map (fn ((C, idx, x), mps) =>
          let
            val rty = pis (pre @ idx @ [x], mkApps (C, idx @ [x]))
            val rules =
              map (fn (cn, nf, m, fs, recs) =>
                let
                  val ihv = map (fn (f, (ys, k', idx')) =>
                              lams (ys, mkApps (recConst k', pre @ idx' @ [mkApps (f, ys)]))) recs
                in (cn, nf, lams (pre @ fs, mkApps (m, fs @ ihv))) end) mps
          in (rty, rules) end) (motiveParts, minorParts)

      (* back from the auxiliary types to the nested occurrences *)
      val auxTypes = List.mapPartial (fn {name, orig = SOME o', ...} => SOME (name, o') | _ => NONE) tys
      fun back t0 =
        let
          val memo : term IHT.t = IHT.new 64
          fun orig c =
            case List.find (fn (n, _) => n = c) auxTypes of
              SOME (_, (J, ls, As)) => SOME (mkConst (J, ls), As)
            | NONE =>
                (case List.find (fn (n, _) => n = c) (!auxCtors) of
                   SOME (_, (c', ls, As)) => SOME (mkConst (c', ls), As)
                 | NONE => NONE)
          fun go t =
            case IHT.find memo (tid t) of
              SOME r => r
            | NONE => let val r = go1 t in IHT.insert memo (tid t, r); r end
          and go1 t =
            case node t of
              App _ =>
                let val (h, args) = spine t in
                  case node h of
                    Const (c, _) =>
                      (case orig c of
                         SOME (h', As) =>
                           if length args < np then err "auxiliary type applied to too few parameters"
                           else
                             let
                               val ps = map go (List.take (args, np))
                               val As' = map (substMany (ListPair.zip (paramIds, ps))) As
                             in mkApps (mkApps (h', As'), map go (List.drop (args, np))) end
                       | NONE => mkApps (h, map go args))
                  | _ => mkApps (go h, map go args)
                end
            | Const (c, _) =>
                (case orig c of
                   SOME (h', As) => if np = 0 then mkApps (h', As) else err "auxiliary type without parameters"
                 | NONE => t)
            | Var (i, ty, v) => mkVar (i, go ty, Option.map go v)
            | Lam (v, b) => mkLam (go v, go b)
            | Pi (v, b) => mkPi (go v, go b)
            | Let (v, b) => mkLet (go v, go b)
            | Proj (s, i, e) => mkProj (s, i, go e)
            | _ => t
        in go t0 end
      fun backName c =
        case List.find (fn (n, _) => n = c) (!auxCtors) of SOME (_, (c', _, _)) => c' | NONE => c
    in
      {names = map recName (List.tabulate (length tys, fn i => i)),
       recs = map (fn (ty, rules) => (back ty, map (fn (c, nf, r) => (backName c, nf, back r)) rules)) recs,
       large = large, k = kflag}
    end

  (* checks a declared recursor against the generated one *)
  fun checkRec (block: int list, name: int, recLps: int list, ty: term,
                {np, ni, nmot, nmin, k, rules}: {np: int, ni: int, nmot: int, nmin: int, k: bool,
                                                 rules: (int * int * term) list}) =
    let
      val {names, recs, k = kg, ...} = generate (block, recLps)
      val idx =
        let fun go (i, []) = err "recursor not generated for this block"
              | go (i, n :: r) = if n = name then i else go (i + 1, r)
        in go (0, names) end
      val (gty, grules) = List.nth (recs, idx)
      val gnmin = List.foldl (fn ((_, rs), n) => n + length rs) 0 recs
      val {info = info0, ...} = declOf (hd block)
      val gnp = case info0 of CInd {np, ...} => np | _ => 0
    in
      if gnp <> np then err "recursor: number of parameters"
      else if length recs <> nmot then err "recursor: number of motives"
      else if gnmin <> nmin then err "recursor: number of minor premises"
      else if kg <> k then err "recursor: K flag"
      else if not (defeq (gty, ty)) then err "recursor type differs from the generated one"
      else if length grules <> length rules then err "recursor: number of rules"
      else
        ListPair.app (fn ((gc, gnf, grhs), (c, nf, rhs)) =>
          if gc <> c then err ("recursor rule for " ^ Name.name c ^ ": expected " ^ Name.name gc)
          else if gnf <> nf then err ("recursor rule for " ^ Name.name c ^ ": number of fields")
          else if not (defeq (grhs, rhs)) then err ("recursor rule for " ^ Name.name c ^ " differs from the generated one")
          else ()) (grules, rules)
    end
end
