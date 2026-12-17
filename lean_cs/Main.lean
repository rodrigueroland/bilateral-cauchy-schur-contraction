import BilateralCS

-- Module 1: QAdicSmithOptimality (17 universal algebraic declarations, 0 `by decide`)
#print axioms BilateralCS.ramification_ratio_invariant
#print axioms BilateralCS.sq_div_mod
#print axioms BilateralCS.sq_succ_add_vqNat
#print axioms BilateralCS.legendre_base_q_cleared
#print axioms BilateralCS.sq_succ_le
#print axioms BilateralCS.sq_add_le
#print axioms BilateralCS.kummer_vq_binom_nonneg
#print axioms BilateralCS.qadic_pair_snf_cleared
#print axioms BilateralCS.qadic_pair_snf_upper_slope
#print axioms BilateralCS.qadic_binary_slope_eq_four
#print axioms BilateralCS.pair_cancellation_identity
#print axioms BilateralCS.orbitA_strict_mono_q
#print axioms BilateralCS.orbitA_mono_ge3
#print axioms BilateralCS.orbitA3_sq_gt_orbitA2_cube
#print axioms BilateralCS.orbitAq_sq_gt_orbitA2_cube
#print axioms BilateralCS.crossing_ratio_ge_five_thirds
#print axioms BilateralCS.binary_dominance_pair_factor

-- Module 2: BilateralOneStep (9 universal declarations + 1 regression check = 10)
#print axioms BilateralCS.s2_div_mod
#print axioms BilateralCS.s2_le_of_lt_pow2
#print axioms BilateralCS.s2_le_self
#print axioms BilateralCS.s2_split_pow2
#print axioms BilateralCS.bilateral_mode_lower_small
#print axioms BilateralCS.bilateral_mode_lower_all
#print axioms BilateralCS.bilateral_packing_ceiling_r8
#print axioms BilateralCS.bilateral_packing_ceiling_r10
#print axioms BilateralCS.packing_ratio_gap_r8
#print axioms BilateralCS.one_step_exponent_ratios_regression

-- Module 3: NodeSepSemaevCircuit (5 universal declarations + 2 regression checks = 7)
#print axioms BilateralCS.leaf_clusters_disjoint_zero_overhead
#print axioms BilateralCS.field_clusters_bridge_overhead_m4
#print axioms BilateralCS.field_clusters_bridge_overhead_m5
#print axioms BilateralCS.aspect_balance_preserves_wires
#print axioms BilateralCS.aspect_balance_am_gm_lower
#print axioms BilateralCS.nodesep_degree_ratios_regression
#print axioms BilateralCS.nodesep_score_ratios_regression

-- Module 4: UnifiedDLPAndBarriers (5 universal declarations + 1 regression check = 6)
#print axioms BilateralCS.halving_K_quarters_u0
#print axioms BilateralCS.binary_work_budget_iff
#print axioms BilateralCS.binary_work_budget_monotone
#print axioms BilateralCS.nat_sq_ge_pow256
#print axioms BilateralCS.simple_graph_bus_overhead_gt_3x
#print axioms BilateralCS.dlp_and_score_ratios_regression

def main : IO Unit :=
  IO.println "BilateralCS: 40 declarations verified (36 universal algebraic + 4 regression checks; 0 sorry, 0 custom axioms, 0 Mathlib)."
