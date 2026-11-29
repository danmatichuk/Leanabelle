(*  Setting up an exported Lean environment for porting, in one step.

    setup b path: for an export at path,
      - imports it under the name b;
      - turns its declarations into items (definitions and structures), sorted by dependency;
      - checks them, by evaluation; if the axiom propext occurs, the items that do not depend on
        it are checked first, the axiom is added with the proof that it holds, and the rest is
        checked on top;
      - if funext occurs, it is added first, as an axiom with the proof that it holds in the
        model, in place of Lean's proof from quotients;
      - warns about items that could not be placed because something they depend on is missing;
      - provides the theorem b_inv: the model of the whole environment is valid;
      - registers the rules that describe the connectives of this environment in HOL;
      - if the export has the operations of Nat as plain constants (lean/Ops.lean), ports them
        with the theorems that determine them, and registers that they are the operations of
        HOL (b_ops), so that ported theorems are stated with those.
    After that, Lean_Port.port with b_inv carries definitions and theorems over.

    chain b inv: the last two steps for an environment whose model is valid by the theorem inv,
    however it was built (for the chain of modules of lean_module.ML): the rules for its
    connectives as b_connectives, and its operations of Nat as b_ops.

    setup_port b path specs: the same, and ports specs as Lean_Port.port does. This is faster
    than a separate call: the code generator translates an environment anew in every theory
    that evaluates something, which is most of the time spent, and here all evaluation happens
    before anything is added to the theory.

    Generating code for an environment is what takes time. So everything is defined first; then
    one evaluation reads off all that is needed from the environment, and one more proves all
    that is proved by evaluation, as a single conjunction. That includes what porting the
    operations needs.
*)

signature LEAN_SETUP =
sig
  val setup: binding -> string -> local_theory -> local_theory
  val setup_port: binding -> string -> (Lean_Port.kind * string * binding) list ->
    local_theory -> local_theory
  val chain: binding -> thm -> local_theory -> local_theory
end;

structure Lean_Setup: LEAN_SETUP =
struct

(*the connectives: Lean name, value in the model, its description*)
val connectives =
  [("False", @{thm falseV_def}, @{thm falseV_PRP}),
   ("True", @{thm trueV_def}, @{thm trueV_PRP}),
   ("Or", @{thm orV_def}, @{thm orV_PRP}),
   ("And", @{thm andV_def}, @{thm andV_PRP}),
   ("Iff", @{thm iffV_def}, @{thm iffV_PRP})];

fun is_some_tm \<^Const_>\<open>Some _ for _\<close> = true
  | is_some_tm _ = false;

val some_inject = @{lemma "Some a = Some b \<Longrightarrow> a = b" by simp};

(*the operations of Nat: the constant, the theorems that determine it, the rule that concludes
  which operation it is, with the variables that stand for constants and the operations that
  have to be known before*)
val operations =
  [("nadd", ["nadd_zero", "nadd_succ"], @{thm nat_add_char}, ["f"], []),
   ("nmul", ["nmul_zero", "nmul_succ"], @{thm nat_mul_char}, ["g", "f"], ["nadd"]),
   ("npred", ["npred_zero", "npred_succ"], @{thm nat_pred_char}, ["p"], []),
   ("nsub", ["nsub_zero", "nsub_succ"], @{thm nat_sub_char}, ["s", "p"], ["npred"]),
   ("nle", ["nle_refl", "nle_step", "nle_zero", "nle_succ"], @{thm nat_le_char}, ["l"], []),
   ("nlt", ["nlt_dest", "nlt_intro"], @{thm nat_lt_char}, ["t", "l"], ["nle"]),
   ("npow", ["npow_zero", "npow_succ"], @{thm nat_pow_char}, ["w", "g"], ["nmul"]),
   ("nmin", ["nmin_left", "nmin_right"], @{thm nat_min_char}, ["f", "l"], ["nle"]),
   ("nmax", ["nmax_left", "nmax_right"], @{thm nat_max_char}, ["f", "l"], ["nle"])];

fun present_operations const_names =
  filter (fn (c, _, _, _, _) => member (op =) const_names ("Port." ^ c)) operations;

(*what to port for the operations*)
fun operation_specs const_names b =
  let fun bn s = Binding.suffix_name ("_" ^ s) b in
    maps (fn (c, lemmas, _, _, _) =>
      (Lean_Port.Constant, "Port." ^ c, bn c) ::
      map (fn l => (Lean_Port.Theorem, "Port." ^ l, bn l)) lemmas) (present_operations const_names)
  end;

(*after the constants and theorems of operation_specs have been ported: which operations of
  HOL they are*)
fun derive_operations const_names b lthy' =
  let
    val name = Binding.name_of b;
    fun bn s = Binding.suffix_name ("_" ^ s) b;
    fun nm s = name ^ "_" ^ s;
    val present = present_operations const_names;
    fun derive (c, lemmas, rule, vars, deps) done =
      let
        val consts = c :: deps;
        val inst =
          map2 (fn v => fn c' => ((v, 0), Thm.cterm_of lthy' (Syntax.read_term lthy' (nm c'))))
            vars consts;
        (*a theorem with premises leaves them to be solved by assumption*)
        val th =
          (infer_instantiate lthy' inst rule OF
            (map (Proof_Context.get_thm lthy' o nm) lemmas @
             map (fn d => the (AList.lookup (op =) done d)) deps))
          |> ALLGOALS (assume_tac lthy') |> Seq.hd;
      in (c, th) :: done end;
    val ops = map #2 (fold derive present []);
  in
    if null present then lthy'
    else
      lthy' |> Local_Theory.note ((bn "ops", @{attributes [lean_ops]}), ops) |> snd
  end;

(*eqs: what the environment holds for operation_specs*)
fun port_operations inv const_names b eqs lthy =
  lthy
  |> Lean_Port.port_with inv (operation_specs const_names b) eqs
  |> derive_operations const_names b;

(*the rule for a connective, from the value of its definition in the model*)
fun connective_rule ctxt (c, def, rule) value =
  let
    val eq =
      Goal.prove ctxt [] []
        (HOLogic.mk_Trueprop (HOLogic.mk_eq
          (HOLogic.dest_Trueprop (Thm.concl_of value) |> HOLogic.dest_eq |> #1,
           HOLogic.dest_Trueprop (Thm.prop_of def) |> HOLogic.dest_eq |> #1)))
        (fn {context = ctxt', ...} =>
          simp_tac (ctxt' |> Simplifier.add_simps [value, def, @{thm sortV_zero}]) 1)
      handle ERROR _ => error ("Unexpected implementation of " ^ quote c)
  in Simplifier.rewrite_rule ctxt [(eq RS @{thm sym}) RS @{thm eq_reflection}] rule end;

fun chain b inv lthy =
  let
    fun bn s = Binding.suffix_name ("_" ^ s) b;
    val (M, C) =
      (case HOLogic.dest_Trueprop (Thm.concl_of inv) of
        _ $ M $ C => (M, C)
      | _ => error "Expected a theorem of the form: inv M C");
    val mk = Lean_Exec.mk_name;

    (*what the environment has: one evaluation*)
    val conn_tms = map (fn (c, _, _) => \<^Const>\<open>defn_expr for C \<open>mk c\<close>\<close>) connectives;
    val ex_tm = \<^Const>\<open>defn_expr1 for C \<open>mk "Exists"\<close>\<close>;
    val op_tms =
      map (fn (c, _, _, _, _) => \<^Const>\<open>const_expr for C \<open>mk ("Port." ^ c)\<close>\<close>) operations;
    val (conn_vals, (ex_val, op_vals)) =
      Code_Evaluation.dynamic_value_strict lthy
        (HOLogic.mk_prod (HOLogic.mk_list \<^typ>\<open>expr option\<close> conn_tms,
          HOLogic.mk_prod (ex_tm, HOLogic.mk_list \<^typ>\<open>expr option\<close> op_tms)))
      |> HOLogic.dest_prod |>> HOLogic.dest_list ||> HOLogic.dest_prod ||> apsnd HOLogic.dest_list;
    val present = filter (is_some_tm o #2) (connectives ~~ conn_vals);
    val has_ex = is_some_tm ex_val;
    val const_names =
      map_filter (fn ((c, _, _, _, _), v) => if is_some_tm v then SOME ("Port." ^ c) else NONE)
        (operations ~~ op_vals);

    (*the connectives*)
    val goals =
      map HOLogic.mk_eq
        (filter (is_some_tm o #2) (conn_tms ~~ conn_vals) @
          (if has_ex then [(ex_tm, ex_val)] else []));
    val eqs =
      if null goals then []
      else
        Goal.prove lthy [] [] (HOLogic.mk_Trueprop (foldr1 HOLogic.mk_conj goals))
          (fn {context = ctxt, ...} => Lean_Port.eval_tac ctxt 1)
        |> HOLogic.conj_elims;
    val (conn_eqs, ex_eqs) = chop (length present) eqs;
    val rules =
      map2 (fn (conn, _) => fn eq => connective_rule lthy conn (Lean_Port.value_of inv eq lthy))
        present conn_eqs;
    val ex_rules =
      if not has_ex then []
      else
        let
          val value = @{thm defn_value1} OF [inv, hd ex_eqs];
          val eq =
            Goal.prove lthy ["n"] []
              (HOLogic.mk_Trueprop (Envir.beta_norm
                (\<^term>\<open>\<lambda>(M::model) n. m_const M (Name STR ''Exists'') [n] = exV n\<close> $ M $
                  Free ("n", \<^typ>\<open>nat\<close>))))
              (fn {context = ctxt, ...} =>
                simp_tac (ctxt |> Simplifier.add_simps [value, @{thm exV_def}, @{thm sortV_zero}]) 1);
        in
          [Simplifier.rewrite_rule lthy [(eq RS @{thm sym}) RS @{thm eq_reflection}]
            @{thm exV_PRP}]
        end;
  in
    lthy
    |> Local_Theory.note ((bn "connectives", @{attributes [lean_emb]}), rules @ ex_rules) |> snd
    |> Lean_Port.port inv (operation_specs const_names b)
    |> derive_operations const_names b
  end;

fun setup_port b path ports lthy0 =
  let
    val name = Binding.name_of b;
    fun bn s = Binding.suffix_name ("_" ^ s) b;
    fun nm s = name ^ "_" ^ s;

    (*leave and re-enter the theory, so that what was defined is a constant of the theory:
      evaluation needs that*)
    val reinit = Local_Theory.exit_global #> Named_Target.theory_init;

    val lthy1 = reinit (Lean_Exec.import b (Path.explode path) lthy0);
    val const_names = map #name (#consts (Lean_Exec.get lthy1 name));
    val has_ax = member (op =) const_names "propext";
    val has_fx = member (op =) const_names "funext";
    (*where the items start from*)
    val (env0, model0, names0) =
      if has_fx then (nm "env0", nm "model0", "((Name STR ''funext'') # base_name_list)")
      else ("base_senv", "base_model", "base_name_list");

    (*definitions, given as text over the constants defined so far*)
    fun define (s, text) lthy =
      let
        val rhs = Syntax.read_term lthy text;
        val eq = HOLogic.mk_Trueprop (HOLogic.mk_eq (Free (nm s, fastype_of rhs), rhs));
        val (_, lthy') =
          Specification.definition {verbose = false} NONE [] [] ((Binding.empty, []), eq) lthy;
      in reinit lthy' end;
    val items1 =
      (if has_fx then
        [("fx", "adecl_of " ^ name ^ " " ^ nm "decls" ^ " (Name STR ''funext'')"),
         ("env0", "ext_ax base_senv " ^ nm "fx"),
         ("model0", "add_ax base_model " ^ nm "fx"),
         ("all", "filter (\<lambda>i. item_names i \<noteq> [(Name STR ''funext'')]) (items_of " ^ name ^ " " ^
            nm "decls" ^ ")")]
       else [("all", "items_of " ^ name ^ " " ^ nm "decls")]) @
      [("sorted1", "sort_items (length " ^ nm "all" ^ ") " ^ names0 ^ " " ^ nm "all"),
       ("items1", "fst " ^ nm "sorted1")];
    val specs =
      if not has_ax then
        items1 @
        [("env", "foldl ext_item " ^ env0 ^ " " ^ nm "items1"),
         ("model", "foldl add_item " ^ model0 ^ " " ^ nm "items1")]
      else
        items1 @
        [("ax", "adecl_of " ^ name ^ " " ^ nm "decls" ^ " (Name STR ''propext'')"),
         ("sorted2", "sort_items (length " ^ nm "all" ^ ") ((Name STR ''propext'') # concat (map item_names " ^
            nm "items1" ^ ") @ " ^ names0 ^ ") (snd " ^ nm "sorted1" ^ ")"),
         ("items2", "fst " ^ nm "sorted2"),
         ("env1", "foldl ext_item " ^ env0 ^ " " ^ nm "items1"),
         ("model1", "foldl add_item " ^ model0 ^ " " ^ nm "items1"),
         ("env2", "ext_ax " ^ nm "env1" ^ " " ^ nm "ax"),
         ("model2", "add_ax " ^ nm "model1" ^ " " ^ nm "ax"),
         ("env", "foldl ext_item " ^ nm "env2" ^ " " ^ nm "items2"),
         ("model", "foldl add_item " ^ nm "model2" ^ " " ^ nm "items2")];
    val lthy = fold define specs lthy1;
    fun def s = Proof_Context.get_thm lthy (nm s ^ "_def") RS @{thm eq_reflection};
    val read = Syntax.read_term lthy;

    (*what is read off the environment: one evaluation*)
    val conn_tms =
      map (fn (c, _, _) => read ("defn_expr " ^ nm "env" ^ " (Name STR ''" ^ c ^ "'')")) connectives;
    val ex_tm = read ("defn_expr1 " ^ nm "env" ^ " (Name STR ''Exists'')");
    val ax_tms =
      if has_ax then
        [read ("defn_expr " ^ nm "env1" ^ " (Name STR ''Iff'')"),
         read ("Some (Rep_tm (snd (snd " ^ nm "ax" ^ ")))")]
      else [];
    val env_tm = read (nm "env");
    val n_ops = length (operation_specs const_names b);
    val op_specs = map (fn (kind, c, _) => (kind, c)) (operation_specs const_names b @ ports);
    val op_tms = Lean_Port.lookup_terms env_tm op_specs;
    val lookup_tms = conn_tms @ ax_tms @ op_tms;
    val left_tm =
      read ("map (hd \<circ> item_names) (snd " ^ nm (if has_ax then "sorted2" else "sorted1") ^ ")");
    val (lookup_vals, (ex_val, left_val)) =
      Code_Evaluation.dynamic_value_strict lthy
        (HOLogic.mk_prod (HOLogic.mk_list \<^typ>\<open>expr option\<close> lookup_tms,
          HOLogic.mk_prod (ex_tm, left_tm)))
      |> HOLogic.dest_prod |>> HOLogic.dest_list ||> HOLogic.dest_prod;
    val conn_vals = take (length connectives) lookup_vals;
    val ax_vals = take (length ax_tms) (drop (length connectives) lookup_vals);
    val op_goals =
      Lean_Port.lookup_goals env_tm op_specs
        (drop (length connectives + length ax_tms) lookup_vals);
    val _ =
      (case map Lean_Exec.dest_name (HOLogic.dest_list left_val) of
        [] => ()
      | left => warning ("Not placed, since something they depend on is missing:\n" ^
          commas left));
    val present = filter (is_some_tm o #2) (connectives ~~ conn_vals);
    val has_ex = is_some_tm ex_val;

    (*what is proved by evaluation: one conjunction*)
    val checks =
      (if has_fx then
        [("ok_fx", "ok_ax base_senv " ^ nm "fx"),
         ("ty_fx", "Rep_tm (snd (snd " ^ nm "fx" ^ ")) = funext_ty")]
       else []) @
      (if not has_ax then [("ok1", "ok_items " ^ env0 ^ " " ^ nm "items1")]
       else
        [("ok1", "ok_items " ^ env0 ^ " " ^ nm "items1"),
         ("ok_ax", "ok_ax " ^ nm "env1" ^ " " ^ nm "ax"),
         ("ok2", "ok_items " ^ nm "env2" ^ " " ^ nm "items2")]);
    val lookup_eqs =
      map HOLogic.mk_eq
        (filter (is_some_tm o #2) (conn_tms ~~ conn_vals) @ (ax_tms ~~ ax_vals) @
          (if has_ex then [(ex_tm, ex_val)] else [])) @
      map #2 op_goals;
    val facts =
      Goal.prove lthy [] []
        (HOLogic.mk_Trueprop (foldr1 HOLogic.mk_conj (map (read o #2) checks @ lookup_eqs)))
        (fn {context = ctxt, ...} => Lean_Port.eval_tac ctxt 1)
      |> HOLogic.conj_elims;
    val (check_thms, eq_thms0) = chop (length checks) facts;
    val (eq_thms, op_eqs) = chop (length eq_thms0 - length op_goals) eq_thms0;
    fun check s = the (AList.lookup (op =) (map #1 checks ~~ check_thms) s);
    val (conn_eqs, rest_eqs) = chop (length present) eq_thms;

    (*the model is valid*)
    val inv0 =
      if has_fx then
        Local_Defs.fold lthy [def "env0", def "model0"]
          (@{thm inv_ax'} OF
            [@{thm inv_base}, check "ok_fx", @{thm funext_ax_holds} OF [check "ty_fx"]])
      else @{thm inv_base};
    val (inv, rest_eqs') =
      if not has_ax then
        (Local_Defs.fold lthy [def "env", def "model"] (@{thm inv_items} OF [inv0, check "ok1"]),
         rest_eqs)
      else
        let
          val iff_eq :: ax_ty_some :: rest = rest_eqs;
          val inv1 =
            Local_Defs.fold lthy [def "env1", def "model1"]
              (@{thm inv_items} OF [inv0, check "ok1"]);
          val iff = Lean_Port.value_of inv1 iff_eq lthy;
          val ax_ty = ax_ty_some RS some_inject;
          val iffV =
            Goal.prove lthy [] []
              (HOLogic.mk_Trueprop (read ("m_const " ^ nm "model1" ^ " (Name STR ''Iff'') [] = iffV")))
              (fn {context = ctxt, ...} =>
                simp_tac (ctxt |> Simplifier.add_simps [iff, @{thm iffV_def}, @{thm sortV_def}]) 1);
          val holds =
            Goal.prove lthy ["\<sigma>", "\<rho>"] []
              (HOLogic.mk_Trueprop (read
                ("0 \<in> elts (sem " ^ nm "model1" ^ " \<sigma> \<rho> (snd (snd " ^ nm "ax" ^ ")))")))
              (fn {context = ctxt, ...} =>
                cut_tac @{thm propext_holds} 1 THEN
                asm_full_simp_tac (ctxt |> Simplifier.add_simps
                  ([@{thm sem_rep}, ax_ty, iffV, @{thm sortV_def}] @
                   map (fn th => inv1 RS th) @{thms inv_base_consts})) 1);
          val inv2 =
            Local_Defs.fold lthy [def "env2", def "model2"]
              (@{thm inv_ax'} OF [inv1, check "ok_ax", holds]);
        in
          (Local_Defs.fold lthy [def "env", def "model"] (@{thm inv_items} OF [inv2, check "ok2"]),
           rest)
        end;

    (*the connectives that this environment has*)
    val rules = map2 (fn ((c, def, rule), _) => fn lookup_eq =>
      let
        val value = Lean_Port.value_of inv lookup_eq lthy;
        val eq =
          Goal.prove lthy [] []
            (HOLogic.mk_Trueprop (HOLogic.mk_eq
              (HOLogic.dest_Trueprop (Thm.concl_of value) |> HOLogic.dest_eq |> #1,
               HOLogic.dest_Trueprop (Thm.prop_of def) |> HOLogic.dest_eq |> #1)))
            (fn {context = ctxt, ...} =>
              simp_tac (ctxt |> Simplifier.add_simps [value, def, @{thm sortV_zero}]) 1)
          handle ERROR _ => error ("Unexpected implementation of " ^ quote c)
      in Simplifier.rewrite_rule lthy [(eq RS @{thm sym}) RS @{thm eq_reflection}] rule end)
      present conn_eqs;
    val ex_rules =
      if not has_ex then []
      else
        let
          val value = @{thm defn_value1} OF [inv, hd rest_eqs'];
          val eq =
            Goal.prove lthy ["n"] []
              (HOLogic.mk_Trueprop (read ("m_const " ^ nm "model" ^ " (Name STR ''Exists'') [n] = exV n")))
              (fn {context = ctxt, ...} =>
                simp_tac (ctxt |> Simplifier.add_simps [value, @{thm exV_def}, @{thm sortV_zero}]) 1);
        in
          [Simplifier.rewrite_rule lthy [(eq RS @{thm sym}) RS @{thm eq_reflection}]
            @{thm exV_PRP}]
        end;
  in
    lthy
    |> Local_Theory.note ((bn "inv", []), [inv]) |> snd
    |> Local_Theory.note ((bn "connectives", @{attributes [lean_emb]}), rules @ ex_rules) |> snd
    |> port_operations inv const_names b (take n_ops (map #1 op_goals ~~ op_eqs))
    |> Lean_Port.port_with inv ports (drop n_ops (map #1 op_goals ~~ op_eqs))
  end;

fun setup b path = setup_port b path [];

end;
