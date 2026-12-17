/-!
  BilateralCS.NodeSepSemaevCircuit
  Pure Lean 4.36.0 (zero Mathlib, zero sorry, zero custom axioms).

  Pure arithmetic wire-accounting and AM-GM aspect-ratio identities supporting Section 4,
  plus consolidated regression checks for the six reported finite benchmark instances.
  (Graph construction and tensor acceptance semantics are checked in Python, not in Lean.)
-/

namespace BilateralCS

/-- Disjoint split of 24 leaf-ring registers into 12 + 12 adds zero wires and halves cluster size. -/
theorem leaf_clusters_disjoint_zero_overhead (NL qL R2L : Nat) :
    12 * NL * qL + 12 * NL * qL = 24 * NL * qL ∧
    2 * (12 * R2L * qL) = 24 * R2L * qL := by
  grind

/-- Field-ring cluster wire count for m = 4 (10 + 10 + 10 = 28 + 2 duplicated bridge registers). -/
theorem field_clusters_bridge_overhead_m4 (NF qF : Nat) :
    (10 + 10 + 10) * (NF * qF) = 28 * (NF * qF) + 2 * (NF * qF) := by
  grind

/-- Field-ring cluster wire count for m = 5 (10 + 10 + 10 + 14 = 41 + 3 duplicated bridge registers). -/
theorem field_clusters_bridge_overhead_m5 (NF qF : Nat) :
    (10 + 10 + 10 + 14) * (NF * qF) = 41 * (NF * qF) + 3 * (NF * qF) := by
  grind

/-- Invariance of total bus wires R1 * R2 * qb under any divisor factorization R1 * R2 = N. -/
theorem aspect_balance_preserves_wires (R1 R2 R1' R2' N qb : Nat)
    (h1 : R1 * R2 = N) (h2 : R1' * R2' = N) :
    R1 * R2 * qb = R1' * R2' * qb := by
  rw [h1, h2]

/-- AM-GM lower bound on balanced 2D factorizations: R1 * R2 = N implies c * N <= max(c*R2, R1)^2. -/
theorem aspect_balance_am_gm_lower (c R1 R2 N : Nat) (hN : R1 * R2 = N) :
    c * N ≤ Nat.max (c * R2) R1 * Nat.max (c * R2) R1 := by
  have h1 : c * R2 ≤ Nat.max (c * R2) R1 := Nat.le_max_left _ _
  have h2 : R1 ≤ Nat.max (c * R2) R1 := Nat.le_max_right _ _
  have hmul : (c * R2) * R1 ≤ Nat.max (c * R2) R1 * Nat.max (c * R2) R1 :=
    Nat.mul_le_mul h1 h2
  have heq : (c * R2) * R1 = c * N := by rw [← hN]; grind
  rw [heq] at hmul
  exact hmul

/-- Regression check of reported Table 2 degree and wire ratios across the 6 instances. -/
theorem nodesep_degree_ratios_regression :
    2400 * 5 < 13440 ∧ 80126 * 100 < 77246 * 104 ∧
    4960 * 5 < 27776 ∧ 274469 * 100 < 264549 * 104 ∧
    13434 * 4 < 56196 ∧ 1007359 * 100 < 971233 * 104 ∧
    15000 * 6 < 98280 ∧ 1997565 * 100 < 1894095 * 106 ∧
    5489 * 7 < 40672 ∧ 19694 * 7 < 143910 := by decide

/-- Regression check of reported Table 2 asymptotic model-score ratios (E_score_ceil). -/
theorem nodesep_score_ratios_regression :
    508499 * 100 < 674387 * 76 ∧
    1634648 * 100 < 2033925 * 81 ∧
    5652555 * 100 < 6640634 * 86 ∧
    10775291 * 100 < 12712544 * 85 ∧
    2038486 * 100 < 2688018 * 76 ∧
    13573273 * 100 < 16492711 * 83 := by decide

end BilateralCS
