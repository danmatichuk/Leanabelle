(*  Setting up an exported Lean environment for porting, in one step.

    setup b path: for an export at path,
      - imports it under the name b;
      - turns its declarations into items (definitions and structures), sorted by dependency;
      - checks them, by evaluation; if the axiom propext occurs, the items that do not depend on
        it are checked first, the axiom is added with the proof that it holds, and the rest is
        checked on top;
      - provides the theorem b_inv: the model of the whole environment is valid;
      - registers the rules that describe the connectives of this environment in HOL.
    After that, Lean_Port.port with b_inv carries definitions and theorems over.
*)

signature LEAN_SETUP =
sig
  val setup: binding -> string -> local_theory -> local_theory
end;

structure Lean_Setup: LEAN_SETUP =
struct

fun eval_bool ctxt t =
  (case Code_Evaluation.dynamic_value_strict ctxt t of
    \<^Const_>\<open>True\<close> => true
  | \<^Const_>\<open>False\<close> => false
  | t' => raise TERM ("eval_bool", [t']));

fun eval_thm ctxt prop =
  Goal.prove ctxt [] [] (HOLogic.mk_Trueprop prop)
    (fn {context = ctxt', ...} => Lean_Port.eval_tac ctxt' 1);

fun note b ths lthy = snd (Local_Theory.note ((b, []), ths) lthy);

(*the connectives: Lean name, value in the model, its description*)
val connectives =
  [("False", @{thm falseV_def}, @{thm falseV_PRP}),
   ("True", @{thm trueV_def}, @{thm trueV_PRP}),
   ("Or", @{thm orV_def}, @{thm orV_PRP}),
   ("And", @{thm andV_def}, @{thm andV_PRP}),
   ("Iff", @{thm iffV_def}, @{thm iffV_PRP})];

fun setup b path lthy0 =
  let
    val name = Binding.name_of b;
    fun bn s = Binding.suffix_name ("_" ^ s) b;
    fun nm s = name ^ "_" ^ s;

    (*leave and re-enter the theory, so that what was defined is a constant of the theory:
      evaluation needs that*)
    val reinit = Local_Theory.exit_global #> Named_Target.theory_init;

    val lthy1 = reinit (Lean_Exec.import b (Path.explode path) lthy0);

    (*a definition, given as text over the constants defined so far*)
    fun define (s, text) lthy =
      let
        val rhs = Syntax.read_term lthy text;
        val eq = HOLogic.mk_Trueprop (HOLogic.mk_eq (Free (nm s, fastype_of rhs), rhs));
        val (_, lthy') =
          Specification.definition {verbose = false} NONE [] [] ((Binding.empty, []), eq) lthy;
      in reinit lthy' end;
    fun defines specs lthy =
      let val lthy' = fold define specs lthy
      in (map (fn (s, _) => Proof_Context.get_thm lthy' (nm s ^ "_def") RS @{thm eq_reflection}) specs,
          lthy') end;
    fun read lthy text = Syntax.read_term lthy text;
    fun checked lthy text = HOLogic.conj_elims (eval_thm lthy (read lthy text));

    val (_, lthy2) = lthy1 |> defines
      [("all", "items_of " ^ name ^ " " ^ nm "decls"),
       ("sorted1", "sort_items (length " ^ nm "all" ^ ") base_name_list " ^ nm "all"),
       ("items1", "fst " ^ nm "sorted1")];
    val has_ax = eval_bool lthy2 (read lthy2 ("map_of " ^ nm "decls" ^ " ''propext'' \<noteq> None"));

    val (inv, lthy_inv) =
      if not has_ax then
        let
          val ([env_def, model_def], lthy3) = lthy2 |> defines
            [("env", "foldl ext_item base_senv " ^ nm "items1"),
             ("model", "foldl add_item base_model " ^ nm "items1")];
          val [_, ok] = checked lthy3
            ("snd " ^ nm "sorted1" ^ " = [] \<and> ok_items base_senv " ^ nm "items1");
          val inv = Local_Defs.fold lthy3 [env_def, model_def] (@{thm inv_port_items} OF [ok]);
        in (inv, lthy3) end
      else
        let
          val ([_, _, _, env1_def, model1_def, env2_def, model2_def, env_def, model_def], lthy3) =
            lthy2 |> defines
              [("ax", "adecl_of " ^ name ^ " " ^ nm "decls" ^ " ''propext''"),
               ("sorted2", "sort_items (length " ^ nm "all" ^ ") (''propext'' # concat (map item_names " ^
                  nm "items1" ^ ") @ base_name_list) (snd " ^ nm "sorted1" ^ ")"),
               ("items2", "fst " ^ nm "sorted2"),
               ("env1", "foldl ext_item base_senv " ^ nm "items1"),
               ("model1", "foldl add_item base_model " ^ nm "items1"),
               ("env2", "ext_ax " ^ nm "env1" ^ " " ^ nm "ax"),
               ("model2", "add_ax " ^ nm "model1" ^ " " ^ nm "ax"),
               ("env", "foldl ext_item " ^ nm "env2" ^ " " ^ nm "items2"),
               ("model", "foldl add_item " ^ nm "model2" ^ " " ^ nm "items2")];
          (*before the axiom*)
          val [ok1, ok_ax] = checked lthy3
            ("ok_items base_senv " ^ nm "items1" ^ " \<and> ok_ax " ^ nm "env1" ^ " " ^ nm "ax");
          val inv1 =
            Local_Defs.fold lthy3 [env1_def, model1_def] (@{thm inv_port_items} OF [ok1]);
          (*the axiom holds*)
          val [iff] = Lean_Port.values inv1 ["Iff"] lthy3;
          val ax_ty =
            let val t = read lthy3 ("Rep_tm (snd (snd " ^ nm "ax" ^ "))")
            in eval_thm lthy3 (HOLogic.mk_eq (t, Code_Evaluation.dynamic_value_strict lthy3 t)) end;
          val iffV =
            Goal.prove lthy3 [] []
              (HOLogic.mk_Trueprop (read lthy3 ("m_const " ^ nm "model1" ^ " ''Iff'' [] = iffV")))
              (fn {context = ctxt, ...} =>
                simp_tac (ctxt |> Simplifier.add_simps [iff, @{thm iffV_def}, @{thm sortV_def}]) 1);
          val holds =
            Goal.prove lthy3 ["\<sigma>", "\<rho>"] []
              (HOLogic.mk_Trueprop (read lthy3
                ("0 \<in> elts (sem " ^ nm "model1" ^ " \<sigma> \<rho> (snd (snd " ^ nm "ax" ^ ")))")))
              (fn {context = ctxt, ...} =>
                cut_tac @{thm propext_holds} 1 THEN
                asm_full_simp_tac (ctxt |> Simplifier.add_simps
                  ([@{thm sem_rep}, ax_ty, iffV, @{thm sortV_def}] @
                   map (fn th => inv1 RS th) @{thms inv_base_consts})) 1);
          val inv2 =
            Local_Defs.fold lthy3 [env2_def, model2_def] (@{thm inv_ax'} OF [inv1, ok_ax, holds]);
          (*after the axiom*)
          val [_, ok2] = checked lthy3
            ("snd " ^ nm "sorted2" ^ " = [] \<and> ok_items " ^ nm "env2" ^ " " ^ nm "items2");
          val inv = Local_Defs.fold lthy3 [env_def, model_def] (@{thm inv_items} OF [inv2, ok2]);
        in (inv, lthy3) end;

    val lthy4 = note (bn "inv") [inv] lthy_inv;

    (*the connectives that this environment has*)
    val present = connectives |> filter (fn (c, _, _) =>
      eval_bool lthy4 (read lthy4 ("defn_expr " ^ nm "env" ^ " ''" ^ c ^ "'' \<noteq> None")));
    val vals = if null present then [] else Lean_Port.values inv (map #1 present) lthy4;
    val rules = map2 (fn (c, def, rule) => fn value =>
      let
        val eq =
          Goal.prove lthy4 [] []
            (HOLogic.mk_Trueprop (HOLogic.mk_eq
              (HOLogic.dest_Trueprop (Thm.concl_of value) |> HOLogic.dest_eq |> #1,
               HOLogic.dest_Trueprop (Thm.prop_of def) |> HOLogic.dest_eq |> #1)))
            (fn {context = ctxt, ...} =>
              simp_tac (ctxt |> Simplifier.add_simps [value, def, @{thm sortV_zero}]) 1)
          handle THM _ => error ("Unexpected implementation of " ^ quote c)
      in Simplifier.rewrite_rule lthy4 [(eq RS @{thm sym}) RS @{thm eq_reflection}] rule end)
      present vals;
    val has_ex =
      eval_bool lthy4 (read lthy4 ("defn_expr1 " ^ nm "env" ^ " ''Exists'' \<noteq> None"));
    val ex_rules =
      if not has_ex then []
      else
        let
          val t = read lthy4 ("defn_expr1 " ^ nm "env" ^ " ''Exists''");
          val e = eval_thm lthy4 (HOLogic.mk_eq (t, Code_Evaluation.dynamic_value_strict lthy4 t));
          val value = @{thm defn_value1} OF [inv, e];
          val eq =
            Goal.prove lthy4 ["n"] []
              (HOLogic.mk_Trueprop (read lthy4 ("m_const " ^ nm "model" ^ " ''Exists'' [n] = exV n")))
              (fn {context = ctxt, ...} =>
                simp_tac (ctxt |> Simplifier.add_simps [value, @{thm exV_def}, @{thm sortV_zero}]) 1);
        in
          [Simplifier.rewrite_rule lthy4 [(eq RS @{thm sym}) RS @{thm eq_reflection}]
            @{thm exV_PRP}]
        end;
    val (_, lthy5) =
      Local_Theory.note ((bn "connectives", @{attributes [lean_emb]}), rules @ ex_rules) lthy4;
  in lthy5 end;

end;
