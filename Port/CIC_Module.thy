theory CIC_Module
  imports CIC_Axioms CIC_Wire
begin

text \<open>Lean modules as a chain of environments, each compiled once (\<open>lean_module.ML\<close>).\<close>

ML_file \<open>lean_module.ML\<close>

end
