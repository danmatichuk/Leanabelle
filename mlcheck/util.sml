(* Utilities: hashing, growable arrays, hash tables keyed by integers or by anything with a
   hash function, name interning, counters for cache statistics. *)

structure Util =
struct
  fun w (i: int) = Word.fromInt i
  fun mix (h: word, x: word) = Word.xorb (Word.* (h, 0w1000003), x) + 0w7
  fun fin (h: word) = Word.toInt (Word.andb (h, 0wx3FFFFFFF))
  fun hashInt (i: int) = fin (Word.* (w i, 0w2654435761) + Word.>> (w i, 0w17))
  (* two nonces as one integer key; nonces stay far below 2^31 *)
  fun pairKey (a: int, b: int) = a * 2147483648 + b
end

structure GArr =
struct
  type 'a t = {arr: 'a array ref, len: int ref, dflt: 'a}
  fun new (d: 'a) : 'a t = {arr = ref (Array.array (64, d)), len = ref 0, dflt = d}
  fun set ({arr, len, dflt}: 'a t) i x =
    (if i >= Array.length (!arr) then
       let val n = Array.array (Int.max (2 * Array.length (!arr), i + 1), dflt)
       in Array.copy {src = !arr, dst = n, di = 0}; arr := n end
     else ();
     Array.update (!arr, i, x);
     if i >= !len then len := i + 1 else ())
  fun sub ({arr, len, ...}: 'a t) i =
    if i < !len andalso i >= 0 then Array.sub (!arr, i) else raise Subscript
  fun get ({arr, len, dflt}: 'a t) i = if i < !len andalso i >= 0 then Array.sub (!arr, i) else dflt
  fun length ({len, ...}: 'a t) = !len
end

(* hash table with integer keys; buckets of association lists *)
structure IHT =
struct
  type 'a t = {tab: (int * 'a) list array ref, cnt: int ref}
  fun new n : 'a t = {tab = ref (Array.array (n, [])), cnt = ref 0}
  fun find ({tab, ...}: 'a t) (k: int) =
    let
      fun look [] = NONE
        | look ((k', v) :: r) = if k = k' then SOME v else look r
    in look (Array.sub (!tab, Util.hashInt k mod Array.length (!tab))) end
  fun grow ({tab, ...}: 'a t) =
    let
      val old = !tab
      val n = Array.array (2 * Array.length old, [])
      fun put (kv as (k, _)) =
        let val i = Util.hashInt k mod Array.length n
        in Array.update (n, i, kv :: Array.sub (n, i)) end
    in Array.app (fn l => List.app put (rev l)) old; tab := n end   (* keeps the order of a bucket *)
  fun insert (h as {tab, cnt}: 'a t) (k: int, v: 'a) =
    (if !cnt > 2 * Array.length (!tab) then grow h else ();
     let val i = Util.hashInt k mod Array.length (!tab)
     in Array.update (!tab, i, (k, v) :: Array.sub (!tab, i)); cnt := !cnt + 1 end)
  (* insert, replacing an entry of the same key *)
  fun update (h as {tab, cnt}: 'a t) (k: int, v: 'a) =
    let
      val i = Util.hashInt k mod Array.length (!tab)
      val b = Array.sub (!tab, i)
    in
      if List.exists (fn (k', _) => k' = k) b then
        Array.update (!tab, i, (k, v) :: List.filter (fn (k', _) => k' <> k) b)
      else insert h (k, v)
    end
  fun clear ({tab, cnt}: 'a t) = (tab := Array.array (1024, []); cnt := 0)
  fun count ({cnt, ...}: 'a t) = !cnt
end

(* hash table with any key, given its hash and equality *)
structure HT =
struct
  type ('k, 'v) t =
    {hash: 'k -> int, eq: 'k * 'k -> bool, tab: ('k * 'v) list array ref, cnt: int ref}
  fun new (hash, eq) n : ('k, 'v) t =
    {hash = hash, eq = eq, tab = ref (Array.array (n, [])), cnt = ref 0}
  fun find ({hash, eq, tab, ...}: ('k, 'v) t) k =
    let
      fun look [] = NONE
        | look ((k', v) :: r) = if eq (k, k') then SOME v else look r
    in look (Array.sub (!tab, hash k mod Array.length (!tab))) end
  fun insert (h as {hash, tab, cnt, ...}: ('k, 'v) t) (k, v) =
    (if !cnt > 2 * Array.length (!tab) then
       let
         val old = !tab
         val n = Array.array (2 * Array.length old, [])
         fun put (kv as (k, _)) =
           let val i = hash k mod Array.length n
           in Array.update (n, i, kv :: Array.sub (n, i)) end
       in Array.app (fn l => List.app put (rev l)) old; tab := n end
     else ();
     let val i = hash k mod Array.length (!tab)
     in Array.update (!tab, i, (k, v) :: Array.sub (!tab, i)); cnt := !cnt + 1 end)
  fun clear ({tab, cnt, ...}: ('k, 'v) t) = (tab := Array.array (1024, []); cnt := 0)
  fun count ({cnt, ...}: ('k, 'v) t) = !cnt
end

structure Name =
struct
  val tab : (string, int) HT.t =
    HT.new (fn s => Util.fin (CharVector.foldl (fn (c, h) => Util.mix (h, Word.fromInt (ord c))) 0w0 s),
            op =) 4096
  val names : string GArr.t = GArr.new ""
  fun intern s =
    case HT.find tab s of
      SOME i => i
    | NONE => let val i = GArr.length names in GArr.set names i s; HT.insert tab (s, i); i end
  fun name i = GArr.sub names i
end

(* hit/miss counters of the caches, for the report *)
structure Stats =
struct
  val all : (string * int ref * int ref) list ref = ref []
  fun counter name =
    let val h = ref 0 val m = ref 0 in all := (name, h, m) :: !all; (h, m) end
  fun report () =
    List.app (fn (n, h, m) =>
      let val t = !h + !m
      in if t = 0 then () else
        print ("  cache " ^ n ^ ": " ^ Int.toString (!h) ^ " hits / " ^ Int.toString t ^
               " lookups (" ^ Int.toString (100 * !h div t) ^ "%)\n")
      end) (rev (!all))
end

(* sorting (key, count) pairs by count, descending *)
structure ListMergeSortish =
struct
  fun sort (l: (int * int) list) =
    let
      fun merge ([], b) = b
        | merge (a, []) = a
        | merge (a as x :: xs, b as y :: ys) = if #2 x >= #2 y then x :: merge (xs, b) else y :: merge (a, ys)
      fun go [] = []
        | go [x] = [x]
        | go l = let val k = length l div 2 in merge (go (List.take (l, k)), go (List.drop (l, k))) end
    in go l end
end
