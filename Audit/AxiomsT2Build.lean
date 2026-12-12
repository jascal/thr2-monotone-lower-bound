import Bound.T2Build8
import Bound.T2Build10
import Bound.T2Build11
import Bound.T2Build12
/-! Axiom check for the threshold-2 upper-bound construction (`Bound/T2Build*.lean`).
    Run: `LEAN_PATH=build lean Audit/AxiomsT2Build.lean` after `./build.sh`. -/
open T2Build
#print axioms toCirc_spec
#print axioms join_spec
#print axioms mapJ_spec
#print axioms baseLoop_spec
#print axioms sBase_spec
#print axioms dims_spec
#print axioms gridStep_spec
#print axioms S_spec
#print axioms t3Loop_spec
#print axioms t3_spec
#print axioms mapS_spec
#print axioms mapJJ_spec
#print axioms build_spec
#print axioms sem_abs
#print axioms ends_spec
#print axioms sem_thr2
#print axioms t2_build_exact
#print axioms P_base
#print axioms P_grid
#print axioms R_one
#print axioms R_eq
#print axioms TI_eq
#print axioms jcost_total
#print axioms Gs_eq_G
#print axioms t2_upper_exact
#print axioms t2_upper
#print axioms feasible_12_29
#print axioms feasible_20_49
#print axioms feasible_100_grid
#print axioms P_le
#print axioms R_le
#print axioms t2_upper_closed
#print axioms cap_rep
#print axioms t2_upper_uniform
#print axioms t2_upper_sixth
#print axioms t2_upper_all
#print axioms t2_two_sided
#print axioms loc_char
#print axioms used_iff
#print axioms part_length
#print axioms vlists_lengths
#print axioms G_eq_arith
#print axioms t2_upper_arith
#print axioms cap_paper
#print axioms t2_upper_paper_exact
#print axioms t2_upper_paper
#print axioms G_side
