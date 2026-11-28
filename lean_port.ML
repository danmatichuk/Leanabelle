(*  Porting checked Lean declarations to HOL.

    For an environment with a valid model (a theorem "inv M C"):
      define: a Lean definition becomes a HOL constant, with a theorem that relates the two;
        the HOL constant is defined by the translated body
      constant: the same for any Lean constant whose type has a HOL counterpart; the HOL
        constant is the one that the Lean constant's value describes, with no equation for it
      theorem: a Lean theorem becomes a HOL theorem; if the export has it restated for porting
        (as Port.c, see lean/ImplGen.lean), that version is taken, and the constants that stand
        for operations are replaced by the operations of HOL (lean_ops)
      port: several of these in the given order; the environment is consulted once for all
      value: the equation that gives the value of a Lean definition in the model
      eval_eq: the equation between a term and the result of evaluating it
    All read the declaration off the environment by evaluation, compute its value in the model
    by rewriting, and describe that value in HOL by resolution with the rules of CIC_Bridge.
*)

signature LEAN_PORT =
sig
  val define: thm -> string -> binding -> local_theory -> local_theory
  val constant: thm -> string -> binding -> local_theory -> local_theory
  val theorem: thm -> string -> binding -> local_theory -> local_theory
  datatype kind = Define | Constant | Theorem
  val port: thm -> (kind * string * binding) list -> local_theory -> local_theory
  val value: thm -> string -> binding -> local_theory -> local_theory
  val eval_eq: binding -> term -> local_theory -> local_theory
  val eval_tac: Proof.context -> int -> tactic
  val values: thm -> string list -> Proof.context -> thm list
  val value_of: thm -> thm -> Proof.context -> thm
end;

structure Lean_Port: LEAN_PORT =
struct

datatype kind = Define | Constant | Theorem;

fun eval_tac ctxt =
  CONVERSION (Conv.params_conv ~1 (Conv.concl_conv ~1 o Code_Runtime.dynamic_holds_conv) ctxt)
  THEN' resolve_tac ctxt @{thms TrueI};

fun dest_inv inv =
  (case HOLogic.dest_Trueprop (Thm.concl_of inv) of
    _ $ M $ C => (M, C)
  | _ => error "Expected a theorem of the form: inv M C");

(*the expressions that the environment holds for names, with the equations that say so:
  the body for a definition, the type otherwise; one evaluation for all. A theorem may have a
  version that is stated for porting, which is preferred. With the names that were taken.*)
fun lookups ctxt inv specs =
  let
    val (_, C) = dest_inv inv;
    fun lhs (Define, c) = \<^Const>\<open>defn_expr for C \<open>HOLogic.mk_string c\<close>\<close>
      | lhs (_, c) = \<^Const>\<open>const_expr for C \<open>HOLogic.mk_string c\<close>\<close>;
    fun candidates (Theorem, c) = [(Theorem, "Port." ^ c), (Theorem, c)]
      | candidates spec = [spec];
    val cands = map candidates specs;
    val vals =
      Code_Evaluation.dynamic_value_strict ctxt
        (HOLogic.mk_list \<^typ>\<open>expr option\<close> (map lhs (flat cands)))
      |> HOLogic.dest_list;
    fun is_some \<^Const_>\<open>Some _ for _\<close> = true
      | is_some _ = false;
    val chosen = map2 (fn (kind, c) => fn cvs =>
        (case find_first (is_some o #2) cvs of
          SOME cv => cv
        | NONE => error ("No " ^ (case kind of Define => "definition" | _ => "constant") ^
            " without universe parameters: " ^ quote c)))
      specs (map2 (curry (op ~~)) cands (unflat cands vals));
    val lhss = HOLogic.mk_list \<^typ>\<open>expr option\<close> (map (lhs o #1) chosen);
    val rhss = HOLogic.mk_list \<^typ>\<open>expr option\<close> (map #2 chosen);
    val eq =
      Goal.prove ctxt [] [] (HOLogic.mk_Trueprop (HOLogic.mk_eq (lhss, rhss)))
        (fn {context = ctxt', ...} => eval_tac ctxt' 1);
    val ss = put_simpset HOL_ss ctxt |> Simplifier.add_simps @{thms list.inject};
    val eqs =
      if length specs = 1 then [Simplifier.simplify ss eq]
      else HOLogic.conj_elims (Simplifier.simplify ss eq);
  in map (#2 o #1) chosen ~~ eqs end;

fun rules ctxt =
  Named_Theorems.get ctxt \<^named_theorems>\<open>lean_emb\<close> @
  @{thms EMB_natrec EMB_zero EMB_succ EMB_lam EMB_app tyemb_nat tyemb_fun omega_sort prop_sort
      fun_sort tyemb_prop PRP_eq_prop PRP_eq PRP_all PRP_imp PRP_emb};

fun solve ctxt what st =
  let val tac = DEPTH_SOLVE (assume_tac ctxt 1 APPEND resolve_tac ctxt (rules ctxt) 1) in
    (case Seq.pull (tac st) of
      SOME (th, _) => th
    | NONE => error ("Cannot describe " ^ what ^ " in HOL:\n" ^
        Syntax.string_of_term ctxt (hd (Thm.prems_of st))))
  end;

fun value_ss ctxt inv =
  ctxt |> Simplifier.add_simps (map (fn th => inv RS th) @{thms inv_base_consts});

fun value_thm eq inv lthy =
  (@{thm inv_defn_expr0} OF [inv, eq])
  |> Conv.fconv_rule (HOLogic.Trueprop_conv (Conv.arg_conv
      (Simplifier.rewrite (value_ss lthy inv))));

fun define_with eq inv c b lthy =
  let
    val value = value_thm eq inv lthy;
    val emb = solve lthy (quote c) (@{thm EMB_eqI} OF [value]) |> Thm.solve_constraints;
    val rhs =
      (case HOLogic.dest_Trueprop (Thm.concl_of emb) of
        _ $ _ $ _ $ _ $ t => t
      | _ => raise THM ("define", 0, [emb]));
    val _ = null (Term.add_vars rhs []) andalso null (Term.add_tvars rhs []) orelse
      error ("Schematic variables in the HOL counterpart of " ^ quote c);
    val ((_, (_, def)), lthy') =
      Local_Theory.define ((b, NoSyn), ((Thm.def_binding b, []), rhs)) lthy;
    val emb' = @{thm EMB_fold} OF [Thm.transfer' lthy' emb, def];
    val (_, lthy'') =
      Local_Theory.note ((Binding.suffix_name "_emb" b, @{attributes [lean_emb]}), [emb']) lthy';
  in lthy'' end;

(*the constant lies in the value of its type*)
fun membership eq inv c lthy =
  let
    val not_base =
      Goal.prove lthy [] []
        (HOLogic.mk_Trueprop (HOLogic.mk_not
          (HOLogic.mk_mem (HOLogic.mk_string c, \<^Const>\<open>base_names\<close>))))
        (fn {context = ctxt, ...} =>
          simp_tac (ctxt |> Simplifier.add_simps @{thms base_names_def}) 1);
  in
    (@{thm inv_const_expr0} OF [inv, eq, not_base])
    |> Conv.fconv_rule (HOLogic.Trueprop_conv (Conv.arg_conv (Conv.arg_conv
        (Simplifier.rewrite (value_ss lthy inv)))))
  end;

fun constant_with eq inv c b lthy =
  let
    val mem = membership eq inv c lthy;
    val emb = solve lthy (quote c) (@{thm EMB_inv} OF [mem]) |> Thm.solve_constraints;
    val rhs =
      (case HOLogic.dest_Trueprop (Thm.concl_of emb) of
        _ $ _ $ _ $ _ $ t => t
      | _ => raise THM ("constant", 0, [emb]));
    val _ = null (Term.add_vars rhs []) andalso null (Term.add_tvars rhs []) orelse
      error ("Schematic variables in the HOL counterpart of " ^ quote c);
    val ((_, (_, def)), lthy') =
      Local_Theory.define ((b, NoSyn), ((Thm.def_binding b, []), rhs)) lthy;
    val emb' = @{thm EMB_fold} OF [Thm.transfer' lthy' emb, def];
    val (_, lthy'') =
      Local_Theory.note ((Binding.suffix_name "_emb" b, @{attributes [lean_emb]}), [emb']) lthy';
  in lthy'' end;

fun theorem_with eq inv c b lthy =
  let
    val ops =
      map (fn th => th RS @{thm eq_reflection}) (Named_Theorems.get lthy \<^named_theorems>\<open>lean_ops\<close>);
    val th =
      solve lthy (quote c) (@{thm PRP_D} OF [membership eq inv c lthy])
      |> Object_Logic.rulify lthy
      |> Raw_Simplifier.rewrite_rule lthy ops;
    val (_, lthy') = Local_Theory.note ((b, []), [th]) lthy;
  in lthy' end;

fun port1 inv ((Define, _, b), (c, eq)) = define_with eq inv c b
  | port1 inv ((Constant, _, b), (c, eq)) = constant_with eq inv c b
  | port1 inv ((Theorem, _, b), (c, eq)) = theorem_with eq inv c b;

fun port _ [] lthy = lthy
  | port inv specs lthy =
  let val eqs = lookups lthy inv (map (fn (kind, c, _) => (kind, c)) specs)
  in fold (port1 inv) (specs ~~ eqs) lthy end;

fun define inv c b = port inv [(Define, c, b)];
fun constant inv c b = port inv [(Constant, c, b)];
fun theorem inv c b = port inv [(Theorem, c, b)];

(*from an equation "defn_expr C c = Some e"*)
fun value_of inv eq ctxt = value_thm eq inv ctxt;

fun values inv cs ctxt =
  map (fn (_, eq) => value_thm eq inv ctxt) (lookups ctxt inv (map (pair Define) cs));

fun value inv c b lthy =
  let val [(_, eq)] = lookups lthy inv [(Define, c)]
  in snd (Local_Theory.note ((b, []), [value_thm eq inv lthy]) lthy) end;

fun eval_eq b t lthy =
  let
    val rhs = Code_Evaluation.dynamic_value_strict lthy t;
    val eq =
      Goal.prove lthy [] [] (HOLogic.mk_Trueprop (HOLogic.mk_eq (t, rhs)))
        (fn {context = ctxt, ...} => eval_tac ctxt 1);
  in snd (Local_Theory.note ((b, []), [eq]) lthy) end;

end;
