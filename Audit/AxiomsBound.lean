import Bound.Growth
import Bound.Closed
import Bound.Formula9
import Bound.Sums
import Bound.Count
import Bound.General
import Bound.Multipartite
import Bound.GraphFunctions
import Bound.Stability
import Bound.Amo
import Bound.Clique
import Bound.Grid
import Bound.StabilityCor
import Bound.AllN
import Bound.CoverUpper
import Bound.Relevant
import Bound.AmoUp
import Bound.AmoCheck
import Bound.AmoMultipartite
import Bound.AmoLower
/-! Axiom check for the lower bound development: every theorem should depend only on propext, Classical.choice, Quot.sound. -/
#print axioms Thr2Bound.count_final
#print axioms Thr2Bound.propagate
#print axioms Thr2Bound.propagate_free
#print axioms Thr2Bound.lone_block_quiet
#print axioms Thr2Bound.lone_or_values
#print axioms Thr2Bound.lost_unique
#print axioms Thr2Bound.atom_not_feed_out
#print axioms Thr2Bound.atom_not_feed_gate_atom
#print axioms Thr2Bound.atom_blocks_not_subset
#print axioms Thr2Bound.and_atoms_conflict
#print axioms Thr2Bound.forced_le
#print axioms Thr2Bound.forced_eq
#print axioms Thr2Bound.forced_gate_atom_false
#print axioms Thr2Bound.root_root_not_loud
#print axioms Thr2Bound.private_and_pair
#print axioms Thr2Bound.private_fires
#print axioms Thr2Bound.nonprivate_le_two
#print axioms Thr2Bound.private_distinct
#print axioms Thr2Bound.private_other_side_forced
#print axioms Thr2Bound.lsum2_two
#print axioms Thr2Bound.exists_filter
#print axioms Thr2Bound.Fm.count_le
#print axioms Thr2Bound.fanout_identity
#print axioms Thr2Bound.private_count
#print axioms Thr2Bound.loud_acyclic
#print axioms Thr2Bound.cube_le_four
#print axioms Thr2Bound.classify
#print axioms Thr2Bound.count_hn
#print axioms Thr2Bound.count_hk
#print axioms Thr2Bound.count_hT3
#print axioms Thr2Bound.count_hT4
#print axioms Thr2Bound.count_hF
#print axioms Thr2Bound.count_hT1
#print axioms Thr2Bound.count_hT2
#print axioms Thr2Bound.count_hR
#print axioms Thr2Bound.thr2_size_lower_of_ctx
#print axioms Thr2Bound.thr2_size_lower_cond
#print axioms Thr2Bound.replace_lower_computes
#print axioms Thr2Bound.twin_direct
#print axioms Thr2Bound.twin_same_side
#print axioms Thr2Bound.twin_opposite
#print axioms Thr2Bound.no_twin_of_minimal
#print axioms Thr2Bound.thr2_size_lower
#print axioms Thr2Bound.thr2_feasible_lower
#print axioms Thr2Bound.thr2_feasible_sq
#print axioms Thr2Bound.opt_exists
#print axioms Thr2Bound.opt_step
#print axioms Thr2Bound.opt_lower
#print axioms Thr2Bound.plus3_infinitely_often
#print axioms Thr2Bound.optVal_formula
#print axioms Thr2Bound.optVal_lower_sq
#print axioms Thr2Bound.C_growth_bound
#print axioms Thr2Bound.mfeasible_up
#print axioms Thr2Bound.mfeasible_down
#print axioms Thr2Bound.mfeasible_iff
#print axioms Thr2Bound.multipartite_lower
#print axioms Thr2Bound.gfeasible_perm
#print axioms Thr2Bound.gfeasible_up_twin_last
#print axioms Thr2Bound.gfeasible_up_vertex_last
#print axioms Thr2Bound.gfeasible_down_last
#print axioms Thr2Bound.gfeasible_delete
#print axioms Thr2Bound.gfeasible_twin_iff
#print axioms Thr2Bound.count_stability
#print axioms Thr2Bound.thr2_stability_of_ctx
#print axioms Thr2Bound.thr2_stability
#print axioms Amo.pairwise_len
#print axioms Amo.seqCounter_len
#print axioms Amo.product_len
#print axioms Amo.product_aux
#print axioms Amo.chen_rec
#print axioms Amo.chen_amo
#print axioms Amo.chen_len_eq
#print axioms Thr2Bound.clique_transfer
#print axioms Thr2Bound.clique_transfer_lower
#print axioms Thr2Bound.feasible_grid
#print axioms Thr2Bound.grid_upper
#print axioms Thr2Bound.grid_upper_fourth
#print axioms Thr2Bound.stab_arith
#print axioms Thr2Bound.stab_heavy_small
#print axioms Thr2Bound.thr2_heavy_small
#print axioms Thr2Bound.feasible_pad
#print axioms Thr2Bound.upper_pad_square
#print axioms Thr2Bound.upper_all
#print axioms Thr2Bound.feasible_grid_pad
#print axioms Thr2Bound.upper_two_level
#print axioms Thr2Bound.opt_two_sided
#print axioms Thr2Bound.gfeasible_or
#print axioms Thr2Bound.gfeasible_biclique
#print axioms Thr2Bound.gfeasible_biclique_cover
#print axioms Thr2Bound.gfeasible_relevant_lower
#print axioms Thr2Bound.gfeasible_complete_bipartite
#print axioms Amo.derives_sound
#print axioms Amo.pairwise_up
#print axioms Amo.seqCounter_up
#print axioms Amo.product_up
#print axioms Amo.chen_up
#print axioms Amo.up_pair_conflict
#print axioms Amo.propagate_sound
#print axioms Amo.checkEnc_sound
#print axioms Amo.Multipartite.counter_len
#print axioms Amo.Multipartite.counter_iff
#print axioms Amo.Multipartite.exact_counts
#print axioms Amo.multipartite_amo
#print axioms Amo.amo_lower
#print axioms Amo.generalized_lower
#print axioms Amo.regular_bound
#print axioms Amo.linear_bound
#print axioms Amo.regular_or_reduce
#print axioms Amo.edge_distinct
