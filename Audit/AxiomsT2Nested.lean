import Bound.T2Nested5
/-! Axiom check for the nested threshold-2 construction (`Bound/T2Nested*.lean`).
    Run: `LEAN_PATH=build lean Audit/AxiomsT2Nested.lean` after `./build.sh`. -/
open T2Build
#print axioms gridG_spec
#print axioms peelStep_spec
#print axioms t3LoopO_spec
#print axioms t3O_spec
#print axioms mapR_spec
#print axioms wv_true
#print axioms or_vlists
#print axioms multi_pre
#print axioms multiF_spec
#print axioms multiT_spec
#print axioms multiStep_spec
#print axioms stepN_spec
#print axioms NB_spec
#print axioms ncost_fuel
#print axioms Nc_step
#print axioms mcost_arith
#print axioms t2_nested_exact
#print axioms t2_nested
#print axioms paper_sub
#print axioms paper_is_nested
#print axioms nested_13
#print axioms feasible_13_32
#print axioms feasible_13_32_step
#print axioms nested_20
#print axioms R_le2
#print axioms G_le_sharp
#print axioms G_le_uniform
#print axioms t2_upper_uniform_sharp
#print axioms two_sub
#print axioms two_part
#print axioms nested_two_level
#print axioms t2_nested_two_level
