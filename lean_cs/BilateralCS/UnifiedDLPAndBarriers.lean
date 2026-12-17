/-!
  BilateralCS.UnifiedDLPAndBarriers
  Pure Lean 4.36.0 (zero Mathlib, zero sorry, zero custom axioms).

  Pure arithmetic declarations on `Nat` supporting Section 5:
  1. Homogeneous quadratic scaling implication under K_1 = 2 * K_half (does not certify rounded minima).
  2. Strict integer square-root budget equivalence (A + C*t)^2 < 2^b <=> A + C*t <= Nat.sqrt (2^b - 1)
     and monotonicity in t.
  3. Elementary integer arithmetic inequalities (`nat_sq_ge_pow256`, `simple_graph_bus_overhead_gt_3x`).
  4. One regression check of selected integer comparisons (rounding brackets on the two displayed
     Table 3 same-family pairs, active-depth scaling 966 * 4 = 3864, and two 256-bit score/128
     bounds; checks supplied integer comparisons only and does not certify unrounded Decimal values).
-/

namespace BilateralCS

/-- Quadratic scaling of minimum depth threshold when K is halved (K_1 = 2 * K_half). -/
theorem halving_K_quarters_u0 (K_half fac u_cs : Nat)
    (h : 16 * (K_half * K_half) * fac < u_cs) :
    16 * ((2 * K_half) * (2 * K_half)) * fac < 4 * u_cs := by
  have heq : 16 * ((2 * K_half) * (2 * K_half)) * fac = 4 * (16 * (K_half * K_half) * fac) := by
    grind
  rw [heq]
  omega

/-- Strict integer budget equivalence: (A + C*t)^2 < 2^b iff A + C*t <= floor(sqrt(2^b - 1)). -/
theorem binary_work_budget_iff (A C t b : Nat) :
    (A + C * t) * (A + C * t) < 2 ^ b ↔ A + C * t ≤ Nat.sqrt (2 ^ b - 1) := by
  have hpow : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by omega)
  constructor
  · intro h
    have hle : (A + C * t) * (A + C * t) ≤ 2 ^ b - 1 := by omega
    by_cases hcmp : A + C * t ≤ Nat.sqrt (2 ^ b - 1)
    · exact hcmp
    · have hgt : Nat.sqrt (2 ^ b - 1) + 1 ≤ A + C * t := by omega
      have hsq : (Nat.sqrt (2 ^ b - 1) + 1) * (Nat.sqrt (2 ^ b - 1) + 1) ≤ (A + C * t) * (A + C * t) :=
        Nat.mul_le_mul hgt hgt
      have hsucc : 2 ^ b - 1 < (Nat.sqrt (2 ^ b - 1) + 1) * (Nat.sqrt (2 ^ b - 1) + 1) :=
        Nat.lt_succ_sqrt (2 ^ b - 1)
      omega
  · intro h
    have hsq : (A + C * t) * (A + C * t) ≤ Nat.sqrt (2 ^ b - 1) * Nat.sqrt (2 ^ b - 1) :=
      Nat.mul_le_mul h h
    have hle := Nat.sqrt_le (2 ^ b - 1)
    omega

theorem binary_work_budget_monotone (A C t1 t2 b : Nat) (ht : t1 ≤ t2)
    (h2 : (A + C * t2) * (A + C * t2) < 2 ^ b) :
    (A + C * t1) * (A + C * t1) < 2 ^ b := by
  have hle : A + C * t1 ≤ A + C * t2 := Nat.add_le_add_left (Nat.mul_le_mul_left C ht) A
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hle hle) h2

/-- Elementary integer square bound: q >= 2^128 implies q^2 >= 2^256. -/
theorem nat_sq_ge_pow256 (q : Nat) (hq : 2 ^ 128 ≤ q) :
    2 ^ 256 ≤ q * q := by
  have h1 : 2 ^ 128 * 2 ^ 128 ≤ q * q := Nat.mul_le_mul hq hq
  have h2 : 2 ^ 256 = 2 ^ 128 * 2 ^ 128 := by rw [← Nat.pow_add]
  rw [h2]
  exact h1

/-- Simple-graph bit-splitting bus overhead: (3 + fo) * N * qb > 3 * N * qb for fo, N, qb >= 1. -/
theorem simple_graph_bus_overhead_gt_3x (fo N qb : Nat) (hfo : 1 ≤ fo) (hN : 1 ≤ N) (hqb : 1 ≤ qb) :
    3 * (N * qb) < (3 + fo) * (N * qb) := by
  have hpos : 0 < N * qb := Nat.mul_pos hN hqb
  exact Nat.mul_lt_mul_of_pos_right (by omega : 3 < 3 + fo) hpos

/-- Regression check of selected integer comparisons: rounding brackets [3.965, 3.975) on the
    two displayed Table 3 same-family pairs (24577.06/6197.08 and 24570.05/6190.07), active-depth
    scaling (966 * 4 = 3864), and two 256-bit score/128 bounds. Checks supplied integer comparisons
    only and does not certify unrounded 70-digit Decimal values. -/
theorem dlp_and_score_ratios_regression :
    3965 * 619708 ≤ 1000 * 2457706 ∧ 1000 * 2457706 < 3975 * 619708 ∧
    3965 * 619007 ≤ 1000 * 2457005 ∧ 1000 * 2457005 < 3975 * 619007 ∧
    966 * 4 = 3864 ∧
    3972 * 128 < 508499 ∧ 5268 * 128 < 674387 := by decide

end BilateralCS
