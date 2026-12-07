(* Universe levels, hash-consed: two levels are the same node iff they are syntactically equal,
   and each node has a nonce. Equivalence (as Lean's kernel decides it) is by a complete
   decision procedure for <=: imax is removed by case splits on parameters (p = 0 or p = q+1),
   after which a level is a max of (parameter + k) and constants. *)

structure Level =
struct
  datatype level = L of {id: int, node: lnode, hp: bool}
  and lnode = Zero | Succ of level | Max of level * level | IMax of level * level | Param of int

  fun lid (L {id, ...}) = id
  fun lnode (L {node, ...}) = node
  fun hasParam (L {hp, ...}) = hp

  fun hashN n =
    let open Util in
      fin (case n of
             Zero => 0w1
           | Succ a => mix (0w2, w (lid a))
           | Max (a, b) => mix (mix (0w3, w (lid a)), w (lid b))
           | IMax (a, b) => mix (mix (0w4, w (lid a)), w (lid b))
           | Param p => mix (0w5, w p))
    end
  fun eqN (Zero, Zero) = true
    | eqN (Succ a, Succ b) = lid a = lid b
    | eqN (Max (a, b), Max (c, d)) = lid a = lid c andalso lid b = lid d
    | eqN (IMax (a, b), IMax (c, d)) = lid a = lid c andalso lid b = lid d
    | eqN (Param p, Param q) = p = q
    | eqN _ = false

  val tab : (lnode, level) HT.t = HT.new (hashN, eqN) 4096
  val counter = ref 0
  fun mk n =
    case HT.find tab n of
      SOME l => l
    | NONE =>
        let
          val hp = case n of
                     Zero => false
                   | Succ a => hasParam a
                   | Max (a, b) => hasParam a orelse hasParam b
                   | IMax (a, b) => hasParam a orelse hasParam b
                   | Param _ => true
          val l = L {id = !counter, node = n, hp = hp}
        in counter := !counter + 1; HT.insert tab (n, l); l end

  val zero = mk Zero
  fun succ l = mk (Succ l)
  fun max (a, b) = mk (Max (a, b))
  fun imax (a, b) = mk (IMax (a, b))
  fun param p = mk (Param p)

  fun inst (s: (int * level) list) l =
    if null s orelse not (hasParam l) then l
    else case lnode l of
           Zero => l
         | Succ a => succ (inst s a)
         | Max (a, b) => max (inst s a, inst s b)
         | IMax (a, b) => imax (inst s a, inst s b)
         | Param p => (case List.find (fn (q, _) => q = p) s of SOME (_, x) => x | NONE => l)

  fun params l =
    case lnode l of
      Zero => []
    | Succ a => params a
    | Max (a, b) => params a @ params b
    | IMax (a, b) => params a @ params b
    | Param p => [p]

  fun isZero l =
    case lnode l of
      Zero => true
    | Succ _ => false
    | Max (a, b) => isZero a andalso isZero b
    | IMax (_, b) => isZero b
    | Param _ => false
  fun isNZ l =
    case lnode l of
      Zero => false
    | Succ _ => true
    | Max (a, b) => isNZ a orelse isNZ b
    | IMax (_, b) => isNZ b
    | Param _ => false
  fun resolved l = isZero l orelse isNZ l

  (* a parameter of l (not zero, not never-zero) whose case split resolves it further *)
  fun unresolvedParam l =
    case lnode l of
      Param p => p
    | Max (x, y) => if isZero x then unresolvedParam y else unresolvedParam x
    | IMax (_, y) => unresolvedParam y
    | _ => raise Fail "unresolvedParam"
  fun splitParam l =
    case lnode l of
      Zero => NONE
    | Param _ => NONE
    | Succ a => splitParam a
    | Max (a, b) => (case splitParam a of NONE => splitParam b | r => r)
    | IMax (a, b) =>
        if resolved b then (case splitParam a of NONE => splitParam b | r => r)
        else SOME (unresolvedParam b)

  (* the level as a max of terms (parameter option, offset); no unresolved imax inside *)
  fun terms l =
    case lnode l of
      Zero => [(NONE, 0)]
    | Param p => [(SOME p, 0)]
    | Succ a => map (fn (p, k) => (p, k + 1)) (terms a)
    | Max (a, b) => terms a @ terms b
    | IMax (a, b) => if isZero b then [(NONE, 0)] else terms a @ terms b

  fun dominated ts (NONE, k) = k = 0 orelse List.exists (fn (_, k') => k' >= k) ts
    | dominated ts (SOME p, k) =
        List.exists (fn (SOME q, k') => q = p andalso k' >= k | _ => false) ts

  fun leq (a, b) =
    case (case splitParam a of NONE => splitParam b | r => r) of
      SOME p =>
        let
          val s0 = [(p, zero)]
          val s1 = [(p, succ (param p))]
        in leq (inst s0 a, inst s0 b) andalso leq (inst s1 a, inst s1 b) end
    | NONE => List.all (dominated (terms b)) (terms a)

  val eqCache : bool IHT.t = IHT.new 4096
  fun eq (a, b) =
    lid a = lid b orelse
    (let val k = Util.pairKey (Int.min (lid a, lid b), Int.max (lid a, lid b)) in
       case IHT.find eqCache k of
         SOME r => r
       | NONE => let val r = leq (a, b) andalso leq (b, a) in IHT.insert eqCache (k, r); r end
     end)
  fun isZeroL l = isZero l orelse leq (l, zero)

  fun toString l =
    case lnode l of
      Zero => "0"
    | Succ a => "(" ^ toString a ^ "+1)"
    | Max (a, b) => "max(" ^ toString a ^ "," ^ toString b ^ ")"
    | IMax (a, b) => "imax(" ^ toString a ^ "," ^ toString b ^ ")"
    | Param p => Name.name p
end
