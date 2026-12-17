/-!
  BilateralCS.BilateralOneStep
  Pure Lean 4.36.0 (zero Mathlib, zero sorry, zero custom axioms).

  Formalizes:
  1. Binary digit-sum bounds (`s2_le_of_lt_pow2`, `s2_le_self`, `s2_split_pow2`).
  2. Universal cleared bilateral mode-weight lower bound (Lemma 3.1):
       (4*(2^(c0/2 - 2) + 1) - c0) * 4*(b + 1) <= (c0 + 4*b - 2*s2(b)) * 4*(2^(c0/2 - 2) + 1)
     for ALL c0 >= 14 and ALL b : Nat.
  3. Conditional packing depth bounds (`bilateral_packing_ceiling_r8`, necessary bound
     `bilateral_packing_ceiling_r10`, and conditional ratio implication `packing_ratio_gap_r8`).
  4. Consolidated regression check for the reported one-step exponent ratios.
-/

namespace BilateralCS

def s2 : Nat → Nat
  | 0 => 0
  | n + 1 =>
    have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
    (n + 1) % 2 + s2 ((n + 1) / 2)

theorem s2_div_mod (n : Nat) : s2 n = n % 2 + s2 (n / 2) := by
  cases n with
  | zero => simp [s2]
  | succ k => rw [s2]

theorem s2_le_of_lt_pow2 (k : Nat) : ∀ b : Nat, b < 2 ^ k → s2 b ≤ k := by
  induction k with
  | zero =>
    intro b hb
    have hb0 : b = 0 := by omega
    rw [hb0]; simp [s2]
  | succ k ih =>
    intro b hb
    rw [s2_div_mod]
    have hdiv : b / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have h1 := ih (b / 2) hdiv
    have h2 : b % 2 ≤ 1 := by omega
    omega

theorem s2_le_self (b : Nat) : s2 b ≤ b := by
  induction b using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [s2]
    | succ k =>
      rw [s2_div_mod]
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by omega)
      have h1 := ih ((k + 1) / 2) hlt
      omega

theorem s2_split_pow2 (k : Nat) : ∀ b : Nat, s2 b ≤ k + s2 (b / 2 ^ k) := by
  induction k with
  | zero =>
    intro b; simp
  | succ k ih =>
    intro b
    have h1 := ih (b / 2)
    have hdiv : (b / 2) / 2 ^ k = b / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [hdiv] at h1
    rw [s2_div_mod b]
    have hmod : b % 2 ≤ 1 := by omega
    omega

theorem bilateral_mode_lower_small (c0 b : Nat) (hc0 : c0 ≥ 14)
    (hb : b < 2 ^ (c0 / 2 - 2)) :
    4 * (b + 1) ≤ c0 + 4 * b - 2 * s2 b := by
  have hs := s2_le_of_lt_pow2 (c0 / 2 - 2) b hb
  omega

theorem bilateral_mode_lower_all (c0 b : Nat) (hc0 : c0 ≥ 14) :
    (4 * (2 ^ (c0 / 2 - 2) + 1) - c0) * (4 * (b + 1)) ≤
      (c0 + 4 * b - 2 * s2 b) * (4 * (2 ^ (c0 / 2 - 2) + 1)) := by
  let k := c0 / 2 - 2
  let B := 2 ^ k
  have hBpos : 1 ≤ B := Nat.one_le_pow k 2 (by omega)
  have hk_le : 2 * k ≤ c0 - 4 := by omega
  have hsplit : s2 b ≤ k + s2 (b / B) := s2_split_pow2 k b
  have hq_le : s2 (b / B) ≤ b / B := s2_le_self (b / B)
  have hs2_ub : 2 * s2 b ≤ (c0 - 4) + 2 * (b / B) := by omega
  have hqB : (b / B) * B ≤ b := Nat.div_mul_le_self b B
  have hq_le_b : b / B ≤ b := Nat.div_le_self b B
  have hqB1 : 2 * (b / B) * (B + 1) ≤ 4 * b := by
    have : 2 * (b / B) * (B + 1) = 2 * ((b / B) * B) + 2 * (b / B) := by grind
    omega
  have hc0_le : c0 ≤ 4 * (B + 1) := by
    have hpow_ge : ∀ d : Nat, 2 * (5 + d) + 5 ≤ 4 * (2 ^ (5 + d) + 1) := by
      intro d
      induction d with
      | zero => decide
      | succ t ih =>
        have : 2 ^ (5 + (t + 1)) = 2 * 2 ^ (5 + t) := by
          rw [show 5 + (t + 1) = (5 + t) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        omega
    have hk5 : 5 + (k - 5) = k := by omega
    have h5 := hpow_ge (k - 5)
    rw [hk5] at h5
    omega
  have h2s_le : 2 * s2 b ≤ c0 + 4 * b := by
    have : s2 b ≤ b := s2_le_self b
    omega
  have hkey : (2 * s2 b) * (B + 1) ≤ (c0 - 4) * (B + 1) + c0 * (b + 1) := by
    have h1 : (2 * s2 b) * (B + 1) ≤ ((c0 - 4) + 2 * (b / B)) * (B + 1) :=
      Nat.mul_le_mul_right (B + 1) hs2_ub
    have h2 : ((c0 - 4) + 2 * (b / B)) * (B + 1) =
        (c0 - 4) * (B + 1) + 2 * (b / B) * (B + 1) := Nat.add_mul _ _ _
    have h3 : 4 * b ≤ c0 * (b + 1) := by
      have : 4 * b ≤ 4 * (b + 1) := by omega
      have : 4 * (b + 1) ≤ c0 * (b + 1) := Nat.mul_le_mul_right (b + 1) (by omega)
      omega
    omega
  change (4 * (B + 1) - c0) * (4 * (b + 1)) ≤ (c0 + 4 * b - 2 * s2 b) * (4 * (B + 1))
  have hL : (4 * (B + 1) - c0) * (4 * (b + 1)) + c0 * (4 * (b + 1)) =
      4 * (B + 1) * (4 * (b + 1)) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hc0_le]
  have hR : (c0 + 4 * b - 2 * s2 b) * (4 * (B + 1)) + (2 * s2 b) * (4 * (B + 1)) =
      (c0 + 4 * b) * (4 * (B + 1)) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel h2s_le]
  have hdiff : (c0 + 4 * b) * (4 * (B + 1)) =
      4 * (B + 1) * (4 * (b + 1)) + (c0 - 4) * (4 * (B + 1)) := by
    have hc4 : c0 = (c0 - 4) + 4 := by omega
    conv => lhs; rw [hc4]
    grind
  have hkey4 : (2 * s2 b) * (4 * (B + 1)) ≤ (c0 - 4) * (4 * (B + 1)) + c0 * (4 * (b + 1)) := by
    have := Nat.mul_le_mul_left 4 hkey
    grind
  omega

/-- Exact packing equivalence at r = 8: 8^(2u) <= 2^w iff 6u <= w. -/
theorem bilateral_packing_ceiling_r8 (u w : Nat) :
    8 ^ (2 * u) ≤ 2 ^ w ↔ 6 * u ≤ w := by
  have h8 : 8 ^ (2 * u) = 2 ^ (6 * u) := by
    have : 8 = 2 ^ 3 := rfl
    rw [this, ← Nat.pow_mul]
    congr 1; omega
  rw [h8]
  exact Nat.pow_le_pow_iff_right (by omega : 1 < 2)

/-- Necessary packing bound at r = 10: 10^(2u) <= 2^w implies 13u <= 2w (not sufficient). -/
theorem bilateral_packing_ceiling_r10 (u w : Nat) (h : 10 ^ (2 * u) ≤ 2 ^ w) :
    13 * u ≤ 2 * w := by
  have hsq : (10 ^ (2 * u)) ^ 2 ≤ (2 ^ w) ^ 2 := Nat.pow_le_pow_left h 2
  have hL : 2 ^ (13 * u) ≤ (10 ^ (2 * u)) ^ 2 := by
    have h1 : (10 ^ (2 * u)) ^ 2 = (10 ^ 4) ^ u := by
      rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; omega
    have h2 : 2 ^ (13 * u) = (2 ^ 13) ^ u := by rw [Nat.pow_mul]
    rw [h1, h2]
    exact Nat.pow_le_pow_left (by decide : 2 ^ 13 ≤ 10 ^ 4) u
  have hR : (2 ^ w) ^ 2 = 2 ^ (2 * w) := by rw [← Nat.pow_mul]; congr 1; omega
  rw [hR] at hsq
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (Nat.le_trans hL hsq)

/-- Pure arithmetic implication from 6u <= w and C^2 < 6 K^2 to C^2 u < K^2 w. -/
theorem packing_ratio_gap_r8 (u w K C : Nat)
    (hpack : 6 * u ≤ w) (hw : 1 ≤ w) (hgap : C * C < 6 * (K * K)) :
    C * C * u < K * K * w := by
  have h1 : C * C * (6 * u) ≤ C * C * w := Nat.mul_le_mul_left (C * C) hpack
  have h2 : 6 * (C * C * u) = C * C * (6 * u) := by grind
  have h3 : C * C * w < 6 * (K * K) * w := Nat.mul_lt_mul_of_pos_right hgap hw
  have h4 : 6 * (C * C * u) < 6 * (K * K * w) := by
    have : 6 * (K * K) * w = 6 * (K * K * w) := Nat.mul_assoc 6 (K * K) w
    omega
  omega

/-- Regression check of reported Table 1 exponent ratios (supplied integers). -/
theorem one_step_exponent_ratios_regression :
    425 * 271 < 115299 ∧ 425 * 3 < 1595 ∧
    450 * 512 < 230612 ∧ 450 * 2562 < 1152970 ∧ 450 * 3 < 1606 ∧
    661 * 523 < 345891 ∧ 661 * 3 < 2392 ∧
    2202 * 523 < 1152970 ∧ 2202 * 3 < 7973 := by decide

end BilateralCS
