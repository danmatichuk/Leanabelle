import ConeExport
set_option autoImplicit false
universe u
namespace RoseT
open ImplAux.Rose
variable {L N : Type u}

theorem pmap_cons (M : Nat) (c : ImplAux.Rose L N) (cs : List (ImplAux.Rose L N)) (h : AllLe M (c :: cs)) :
    pmap M (c :: cs) h = emb M c (And.left h) :: pmap M cs (And.right h) := rfl

theorem anyTop_cons {A B : Type u} (x : Sum2 A B) (xs : List (Sum2 A B)) :
    AnyTop (x :: xs) = Or (x.1 = true) (AnyTop xs) := rfl

theorem anyTop_pmap_cons (M : Nat) (c : ImplAux.Rose L N) (cs : List (ImplAux.Rose L N)) (h : AllLe M (c :: cs)) :
    AnyTop (pmap M (c :: cs) h) = Or ((emb M c (And.left h)).1 = true) (AnyTop (pmap M cs (And.right h))) := rfl

theorem someEq_cons (M : Nat) (c : ImplAux.Rose L N) (cs : List (ImplAux.Rose L N)) :
    SomeEq M (c :: cs) = Or (c.1 = M) (SomeEq M cs) := rfl

/-- anyTop_pmap, with the steps by the lemmas above -/
theorem anyTop_pmap2 (M : Nat) (cs : List (ImplAux.Rose L N)) : ∀ h, SomeEq M cs → AnyTop (pmap M cs h) :=
  @List.rec _ (fun cs => ∀ h, SomeEq M cs → AnyTop (pmap M cs h))
    (fun _ s => s)
    (fun c cs ih h s =>
      Eq.mpr (congrArg (fun p : Prop => p) (anyTop_pmap_cons M c cs h))
        (Or.elim (Eq.mp (someEq_cons M c cs) s)
          (fun e => Or.inl (emb_top M c (And.left h) e))
          (fun s' => Or.inr (ih (And.right h) s'))))
    cs

/-- The tag of an element of `A (Nat.succ M)`, with the types folded. -/
def topOf (M : Nat) (x : A L N (Nat.succ M)) : Bool :=
  @ImplAux.DPair.fst Bool (fun b : Bool => @Bool.rec (fun _ => Type u) (A L N M) (T L N M) b) x

theorem anyTop_pmap_cons' (M : Nat) (c : ImplAux.Rose L N) (cs : List (ImplAux.Rose L N)) (h : AllLe M (c :: cs)) :
    @AnyTop (A L N M) (T L N M) (pmap M (c :: cs) h) =
      Or (topOf M (emb M c (And.left h)) = true) (@AnyTop (A L N M) (T L N M) (pmap M cs (And.right h))) := rfl

theorem emb_top' (M : Nat) (c : ImplAux.Rose L N) (h : c.1 ≤ M) (e : c.1 = M) : topOf M (emb M c h) = true :=
  emb_top M c h e

theorem anyTop_pmap3 (M : Nat) (cs : List (ImplAux.Rose L N)) :
    ∀ h, SomeEq M cs → @AnyTop (A L N M) (T L N M) (pmap M cs h) :=
  @List.rec _ (fun cs => ∀ h, SomeEq M cs → @AnyTop (A L N M) (T L N M) (pmap M cs h))
    (fun _ s => s)
    (fun c cs ih h s =>
      @Eq.mpr _ _ (congrArg (fun p : Prop => p) (anyTop_pmap_cons' M c cs h))
        (@Or.elim (c.1 = M) (SomeEq M cs) _ (Eq.mp (someEq_cons M c cs) s)
          (fun e => @Or.inl _ (@AnyTop (A L N M) (T L N M) (pmap M cs (And.right h))) (emb_top' M c (And.left h) e))
          (fun s' => @Or.inr (topOf M (emb M c (And.left h)) = true) _ (ih (And.right h) s'))))
    cs

end RoseT

#port_cone "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/rose_base.sexp" "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/rose_target.sexp" RoseT.pmap_cons RoseT.anyTop_cons RoseT.anyTop_pmap_cons RoseT.someEq_cons RoseT.anyTop_pmap2 RoseT.topOf RoseT.anyTop_pmap_cons' RoseT.emb_top' RoseT.anyTop_pmap3
#port_cone "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/one_base.sexp" "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/one_target.sexp" RoseT.anyTop_pmap_cons
#port_cone "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/rl_base.sexp" "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/rl_target.sexp" ImplAux.Rose.allLe_dec ImplAux.Rose.pmap_dec ImplAux.Rose.emb_dec ImplAux.Rose.anyTop_pmap ImplAux.Rose.someEq_dec ImplAux.Rose.encdec
#port_cone "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/r_allLe_dec_base.sexp" "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/r_allLe_dec_target.sexp" ImplAux.Rose.allLe_dec
#port_cone "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/r_pmap_dec_base.sexp" "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/r_pmap_dec_target.sexp" ImplAux.Rose.pmap_dec
#port_cone "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/r_emb_dec_base.sexp" "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/r_emb_dec_target.sexp" ImplAux.Rose.emb_dec
#port_cone "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/r_anyTop_pmap_base.sexp" "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/r_anyTop_pmap_target.sexp" ImplAux.Rose.anyTop_pmap
#port_cone "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/r_encdec_base.sexp" "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/r_encdec_target.sexp" ImplAux.Rose.encdec
#port_cone "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/rn_base.sexp" "C:/Users/user/AppData/Local/Temp/claude/1390e6f29ae89f4b/f6a671e9-6930-43bf-9b1f-73da9a40e03b/scratchpad/cone/rn_target.sexp" ImplAux.Rose.rec_node
