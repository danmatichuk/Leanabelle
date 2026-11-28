(*  Porting checked Lean declarations to HOL.

    For an environment with a valid model (a theorem "inv M C"):
      define: a Lean definition becomes a HOL constant, with a theorem that relates the two;
        the HOL constant is defined by the translated body
      constant: the same for any Lean constant whose type has a HOL counterpart; the HOL
        constant is the one that the Lean constant's value describes, with no equation for it
      theorem: a Lean theorem becomes a HOL theorem
    Both read the declaration off the environment by evaluation, compute its value in the model
    by rewriting, and describe that value in HOL by resolution with the rules of CIC_Bridge.
*)

signature LEAN_PORT =
sig
  val define: thm -> string -> binding -> local_theory -> local_theory
  val constant: thm -> string -> binding -> local_theory -> local_theory
  val theorem: thm -> string -> binding -> local_theory -> local_theory
end;

structure Lean_Port: LEAN_PORT =
struct

fun eval_tac ctxt =
  CONVERSION (Conv.params_conv ~1 (Conv.concl_conv ~1 o Code_Runtime.dynamic_holds_conv) ctxt)
  THEN' resolve_tac ctxt @{thms TrueI};

fun dest_inv inv =
  (case HOLogic.dest_Trueprop (Thm.concl_of inv) of
    _ $ M $ C => (M, C)
  | _ => error "Expected a theorem of the form: inv M C");

(*the expression that the environment holds for a name, with the equation that says so*)
fun lookup ctxt mk what c =
  let
    val lhs = mk (HOLogic.mk_string c);
    val rhs = Code_Evaluation.dynamic_value_strict ctxt lhs;
    val _ =
      (case rhs of
        \<^Const_>\<open>Some _ for _\<close> => ()
      | _ => error ("No " ^ what ^ " without universe parameters: " ^ quote c));
  in
    Goal.prove ctxt [] [] (HOLogic.mk_Trueprop (HOLogic.mk_eq (lhs, rhs)))
      (fn {context = ctxt', ...} => eval_tac ctxt' 1)
  end;

fun rules ctxt =
  Named_Theorems.get ctxt \<^named_theorems>\<open>lean_emb\<close> @
  @{thms EMB_natrec EMB_zero EMB_succ EMB_lam EMB_app tyemb_nat tyemb_fun omega_sort fun_sort
      PRP_eq PRP_all PRP_imp};

fun solve ctxt what st =
  let val tac = DEPTH_SOLVE (assume_tac ctxt 1 APPEND resolve_tac ctxt (rules ctxt) 1) in
    (case Seq.pull (tac st) of
      SOME (th, _) => th
    | NONE => error ("Cannot describe " ^ what ^ " in HOL:\n" ^
        Syntax.string_of_term ctxt (hd (Thm.prems_of st))))
  end;

fun value_ss ctxt inv =
  ctxt |> Simplifier.add_simps (map (fn th => inv RS th) @{thms inv_base_consts});

fun define inv c b lthy =
  let
    val (_, C) = dest_inv inv;
    val eq = lookup lthy (fn s => \<^Const>\<open>defn_expr for C s\<close>) "definition" c;
    val value =
      (@{thm inv_defn_expr0} OF [inv, eq])
      |> Conv.fconv_rule (HOLogic.Trueprop_conv (Conv.arg_conv
          (Simplifier.rewrite (value_ss lthy inv))));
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
fun membership inv c lthy =
  let
    val (_, C) = dest_inv inv;
    val eq = lookup lthy (fn s => \<^Const>\<open>const_expr for C s\<close>) "constant" c;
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

fun constant inv c b lthy =
  let
    val mem = membership inv c lthy;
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

fun theorem inv c b lthy =
  let
    val th =
      solve lthy (quote c) (@{thm PRP_D} OF [membership inv c lthy])
      |> Object_Logic.rulify lthy;
    val (_, lthy') = Local_Theory.note ((b, []), [th]) lthy;
  in lthy' end;

end;
