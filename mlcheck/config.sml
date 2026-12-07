(* Run settings (set by the driver from environment variables). *)
structure Config =
struct
  val declTime = ref (Time.fromSeconds 30)   (* time limit of one declaration *)
  val tempLimit = ref 3000000                (* temporary nodes / cache entries before they are dropped *)
  val verbose = ref false
  val clears = ref 0
  val envClears = ref 0
  val traceDecl = ref ""      (* name of a declaration whose defeq calls are printed *)
  val tracing = ref false
  val profileDecl = ref ""    (* name of a declaration whose unfoldings and iota steps are counted *)
  val profiling = ref false
  val traceLines = ref 0
  val retried = ref 0          (* failures that checked after all caches were dropped *)
  val retryFail = ref 0
  val errDepth = ref 6         (* depth of terms in error messages *)
  val gcDecls = ref 0          (* > 0: a full GC and the live heap printed every that many declarations *)
  val declCount = ref 0
  fun liveMB () =
    (PolyML.fullGC ();
     let val s = PolyML.Statistics.getLocalStats ()
     in (#sizeHeap s - #sizeHeapFreeLastFullGC s) div 1048576 end)
  val inProof = ref false     (* checking a proof: what is built and cached is dropped after it *)
  val envCacheLimit = ref 4000000
  val skipProofs = ref false                 (* theorems by their statements only (a base for later modules) *)

  (* time limit of a declaration, counted in whnf, defeq, substitution and level instantiation *)
  exception Timeout
  val deadline : Time.time option ref = ref NONE
  val ticks = ref 0
  (* a declaration whose recursion grows the stack past this is stopped as a timeout: Poly/ML
     keeps stacks in the heap, and a deep enough one ended the whole run with "Run out of store" *)
  val stackLimit = ref (400 * 1048576)
  val stackStops = ref 0
  (* nodes made by the current declaration (Term.mk counts them); past nodeLimit the declaration
     is stopped as a timeout: within one declaration the proof tier is not trimmed, and a few
     declarations made enough nodes in their 20 s to fill the heap *)
  val declNodes = ref 0
  val nodeLimit = ref 6000000
  val nodeStops = ref 0
  val bigNatStops = ref 0
  (* heap in use (since the last GC) past which the declaration is stopped, below the 4G cap *)
  val heapLimit = ref (3200 * 1048576)
  val heapStops = ref 0
  fun tick () =
    (ticks := !ticks + 1;
     if Int.rem (!ticks, 4096) = 0 then
       case !deadline of
         SOME d =>
           if Time.> (Time.now (), d) then raise Timeout
           else if !declNodes > !nodeLimit then (nodeStops := !nodeStops + 1; raise Timeout)
           else
             let val st = PolyML.Statistics.getLocalStats () in
               if #sizeStacks st > !stackLimit then (stackStops := !stackStops + 1; raise Timeout)
               else if #sizeHeap st - #sizeHeapFreeLastGC st > !heapLimit then
                 (* the figure is only as new as the last GC: a full GC, then live data *)
                 (PolyML.fullGC ();
                  let val st' = PolyML.Statistics.getLocalStats () in
                    if #sizeHeap st' - #sizeHeapFreeLastFullGC st' > !heapLimit then
                      (heapStops := !heapStops + 1;
                       print "    [heap limit] declaration stopped\n"; raise Timeout)
                    else ()
                  end)
               else ()
             end
       | NONE => ()
     else ())
end
