/-!
  BilateralCS.QAdicSmithOptimality
  Pure Lean 4.36.0 (zero Mathlib, zero sorry, zero custom axioms).

  Pure arithmetic declarations on `Nat` supporting Section 2 (no matrices, Smith normal forms,
  or logarithms appear in the Lean types; those arguments are proved on paper):
  1. Cross-multiplied scale invariance (`ramification_ratio_invariant`).
  2. Base-q digit sum `sq q b` and recursive divisibility-order sum `vqFact q b`.
     Note: `vqFact q b` equals the usual factorial valuation v_q(b!) specifically when q is prime
     (for composite bases, e.g. q = 4, `vqFact 4 6 = 1` whereas 4^2 | 6!).
  3. Base-q digit-sum identity `(q - 1) * vqFact q b + sq q b = b`, digit-sum subadditivity
     `sq_add_le`, and additive factorial inequality `kummer_vq_binom_nonneg`.
  4. Cleared integer rewrites `qadic_pair_snf_cleared`, `qadic_pair_snf_upper_slope`,
     `qadic_binary_slope_eq_four`, and `pair_cancellation_identity`.
  5. Integer polynomial and crossing inequalities (`orbitAq_sq_gt_orbitA2_cube`,
     `crossing_ratio_ge_five_thirds`) and the non-strict integer multiplier bound
     `binary_dominance_pair_factor` (the strict inequality on logarithms in Theorem 2.3
     is derived in the manuscript from `orbitAq_sq_gt_orbitA2_cube`).
-/

namespace BilateralCS

/-! ### 1. Ramification scale invariance -/

theorem ramification_ratio_invariant (e v1 P1 v2 P2 : Nat) (he : 1 ≤ e) :
    (e * v1) * (e * P2) ≤ (e * v2) * (e * P1) ↔ v1 * P2 ≤ v2 * P1 := by
  have he2 : 0 < e * e := Nat.mul_pos he he
  have h1 : (e * v1) * (e * P2) = (e * e) * (v1 * P2) := by grind
  have h2 : (e * v2) * (e * P1) = (e * e) * (v2 * P1) := by grind
  rw [h1, h2]
  exact Nat.mul_le_mul_left_iff he2

/-! ### 2. Base-q digit sum, additive valuation sum, Legendre & Kummer inequalities -/

def sq (q : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if hq : q ≥ 2 then
      have : (n + 1) / q < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
      (n + 1) % q + sq q ((n + 1) / q)
    else 0

def vqNat (q : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if hq : q ≥ 2 then
      if (n + 1) % q = 0 then
        have : (n + 1) / q < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
        1 + vqNat q ((n + 1) / q)
      else 0
    else 0

/-- Sum of `vqNat q k` for k = 1..b. Equals v_q(b!) when q is prime. -/
def vqFact (q : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => vqFact q b + vqNat q (b + 1)

theorem sq_div_mod (q n : Nat) (hq : q ≥ 2) :
    sq q n = n % q + sq q (n / q) := by
  cases n with
  | zero => simp [sq]
  | succ k =>
    rw [sq]
    simp [hq]

theorem sq_succ_add_vqNat (q n : Nat) (hq : q ≥ 2) :
    sq q (n + 1) + (q - 1) * vqNat q (n + 1) = sq q n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hdiv : (n + 1) % q = 0
    · have hqpos : 0 < q := by omega
      let m := (n + 1) / q
      have hmul : q * m = n + 1 := by
        have hdm : q * m + (n + 1) % q = n + 1 := Nat.div_add_mod (n + 1) q
        omega
      have hmpos : 0 < m := by
        by_cases hm0 : m = 0
        · rw [hm0, Nat.mul_zero] at hmul; omega
        · exact Nat.pos_of_ne_zero hm0
      have hn_div : n / q = m - 1 := by
        have h1 : n = q * (m - 1) + (q - 1) := by
          have : q * m = q * (m - 1) + q := by
            conv => lhs; rw [show m = (m - 1) + 1 by omega]
            rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [h1, Nat.mul_add_div hqpos]
        have : (q - 1) / q = 0 := Nat.div_eq_of_lt (by omega)
        omega
      have hn_mod : n % q = q - 1 := by
        have h1 : n = q * (m - 1) + (q - 1) := by
          have : q * m = q * (m - 1) + q := by
            conv => lhs; rw [show m = (m - 1) + 1 by omega]
            rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [h1, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by omega)
      have hsq_succ : sq q (n + 1) = sq q m := by
        rw [sq_div_mod q (n + 1) hq, hdiv, Nat.zero_add]
      have hvq_succ : vqNat q (n + 1) = 1 + vqNat q m := by
        rw [vqNat]
        simp [hq, hdiv, m]
      have hsq_n : sq q n = (q - 1) + sq q (m - 1) := by
        rw [sq_div_mod q n hq, hn_mod, hn_div]
      have hlt : m < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
      have hm_lt : m - 1 < n := by omega
      have hrec := ih (m - 1) hm_lt
      have hm_eq : (m - 1) + 1 = m := by omega
      rw [hm_eq] at hrec
      rw [hsq_succ, hvq_succ, hsq_n, Nat.mul_add, Nat.mul_one]
      omega
    · have hqpos : 0 < q := by omega
      have hn_mod_lt : n % q + 1 < q := by
        have h1 : (n + 1) % q = (n % q + 1) % q := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < q by omega)]
        by_cases hlt : n % q + 1 < q
        · exact hlt
        · have heq : n % q + 1 = q := by
            have := Nat.mod_lt n hqpos
            omega
          rw [heq, Nat.mod_self] at h1
          exact absurd h1 hdiv
      have hmod_succ : (n + 1) % q = n % q + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < q by omega), Nat.mod_eq_of_lt hn_mod_lt]
      have hdiv_succ : (n + 1) / q = n / q := by
        have h1 := Nat.div_add_mod n q
        have h2 := Nat.div_add_mod (n + 1) q
        rw [hmod_succ] at h2
        have hmul : q * ((n + 1) / q) = q * (n / q) := by omega
        exact Nat.eq_of_mul_eq_mul_left hqpos hmul
      have hvq_zero : vqNat q (n + 1) = 0 := by
        rw [vqNat]
        simp [hq, hdiv]
      rw [sq_div_mod q (n + 1) hq, sq_div_mod q n hq, hmod_succ, hdiv_succ, hvq_zero]
      omega

theorem legendre_base_q_cleared (q b : Nat) (hq : q ≥ 2) :
    (q - 1) * vqFact q b + sq q b = b := by
  induction b with
  | zero => simp [vqFact, sq]
  | succ k ih =>
    rw [vqFact, Nat.mul_add]
    have hstep := sq_succ_add_vqNat q k hq
    omega

theorem sq_succ_le (q n : Nat) (hq : q ≥ 2) : sq q (n + 1) ≤ sq q n + 1 := by
  have h := sq_succ_add_vqNat q n hq
  omega

/-- Subadditivity of base-q digit sum: s_q(a + b) <= s_q(a) + s_q(b) for all q >= 2. -/
theorem sq_add_le (q : Nat) (hq : q ≥ 2) (a b : Nat) :
    sq q (a + b) ≤ sq q a + sq q b := by
  have haux : ∀ s : Nat, ∀ a b : Nat, a + b = s → sq q (a + b) ≤ sq q a + sq q b := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro a b hab
      by_cases hs0 : s = 0
      · have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        rw [ha0, hb0]; simp [sq]
      · have hqpos : 0 < q := by omega
        have hda := Nat.div_add_mod a q
        have hdb := Nat.div_add_mod b q
        have hma : a % q < q := Nat.mod_lt a hqpos
        have hmb : b % q < q := Nat.mod_lt b hqpos
        rw [sq_div_mod q (a + b) hq, sq_div_mod q a hq, sq_div_mod q b hq]
        by_cases hcarry : a % q + b % q < q
        · have hmod : (a + b) % q = a % q + b % q := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt hcarry]
          have hdiv : (a + b) / q = a / q + b / q := by
            have hdab := Nat.div_add_mod (a + b) q
            rw [hmod] at hdab
            have hmul : q * ((a + b) / q) = q * (a / q + b / q) := by
              rw [Nat.mul_add]; omega
            exact Nat.eq_of_mul_eq_mul_left hqpos hmul
          have hlt : a / q + b / q < s := by
            have : (a + b) / q < a + b := Nat.div_lt_self (by omega) (by omega)
            omega
          have hrec := ih (a / q + b / q) hlt (a / q) (b / q) rfl
          rw [hmod, hdiv]
          omega
        · have hmod : (a + b) % q = a % q + b % q - q := by
            have hsum : a + b = q * (a / q + b / q + 1) + (a % q + b % q - q) := by
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
            rw [hsum, Nat.mul_add_mod]
            exact Nat.mod_eq_of_lt (by omega)
          have hdiv : (a + b) / q = a / q + b / q + 1 := by
            have hsum : a + b = q * (a / q + b / q + 1) + (a % q + b % q - q) := by
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
            rw [hsum, Nat.mul_add_div hqpos]
            have : (a % q + b % q - q) / q = 0 := Nat.div_eq_of_lt (by omega)
            omega
          have hlt : a / q + b / q < s := by
            have h1 : q * (a / q + b / q) ≤ a + b := by rw [Nat.mul_add]; omega
            have h2 : 2 * (a / q + b / q) ≤ q * (a / q + b / q) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          have hrec := ih (a / q + b / q) hlt (a / q) (b / q) rfl
          have hstep := sq_succ_le q (a / q + b / q) hq
          rw [hmod, hdiv]
          omega
  exact haux (a + b) a b rfl

/-- Base-q Kummer integrality: vqFact q a + vqFact q b <= vqFact q (a + b) for all q >= 2.
    For prime q, this proves v_q(binom(a + b, a)) >= 0, which directly implies Z_q-integrality
    of the unitriangular Cauchy LDU factors U and V in Theorem 2.1. -/
theorem kummer_vq_binom_nonneg (q a b : Nat) (hq : q ≥ 2) :
    vqFact q a + vqFact q b ≤ vqFact q (a + b) := by
  have ha := legendre_base_q_cleared q a hq
  have hb := legendre_base_q_cleared q b hq
  have hab := legendre_base_q_cleared q (a + b) hq
  have hsub := sq_add_le q hq a b
  have hmul : (q - 1) * (vqFact q a + vqFact q b) ≤ (q - 1) * vqFact q (a + b) := by
    rw [Nat.mul_add]
    omega
  exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < q - 1)

/-! ### 3. Bilateral q-adic coset-pair SNF valuation formula & slope bound -/

theorem qadic_pair_snf_cleared (q b : Nat) (hq : q ≥ 2) :
    (q - 1) * (2 * b + 2 * vqFact q b) + 2 * sq q b = 2 * q * b := by
  have hleg := legendre_base_q_cleared q b hq
  have hdist : (q - 1) * (2 * b + 2 * vqFact q b) =
      2 * ((q - 1) * b) + 2 * ((q - 1) * vqFact q b) := by
    rw [Nat.mul_add, Nat.mul_left_comm (q - 1) 2 b, Nat.mul_left_comm (q - 1) 2 (vqFact q b)]
  have hqb : (q - 1) * b + b = q * b := by
    conv => rhs; rw [show q = (q - 1) + 1 by omega]
    rw [Nat.add_mul, Nat.one_mul]
  have h2qb : 2 * q * b = 2 * (q * b) := Nat.mul_assoc 2 q b
  rw [hdist, h2qb]
  omega

theorem qadic_pair_snf_upper_slope (q b : Nat) (hq : q ≥ 2) :
    (q - 1) * (2 * b + 2 * vqFact q b) ≤ 2 * q * b := by
  have h := qadic_pair_snf_cleared q b hq
  omega

theorem qadic_binary_slope_eq_four (b : Nat) :
    2 * b + 2 * vqFact 2 b + 2 * sq 2 b = 4 * b := by
  have h := qadic_pair_snf_cleared 2 b (by omega)
  simpa using h

/-! ### 4. Coset-pair algebraic cancellation & strict binary dominance of J_CS^pair -/

theorem pair_cancellation_identity (q : Nat) :
    (q * (q - 1)) * (2 * (q + 1)) * (q - 1) = (q + 1) * ((q - 1) * (q - 1)) * (2 * q) := by
  grind

def orbitA (q r : Nat) : Nat := q * r ^ q - (q - 1) * r

theorem orbitA_strict_mono_q (q r : Nat) (hq : q ≥ 2) (hr : r ≥ 2) :
    orbitA q r < orbitA (q + 1) r := by
  unfold orbitA
  have hrpow : r ^ q ≥ r := by
    calc r = r ^ 1 := (Nat.pow_one r).symm
    _ ≤ r ^ q := Nat.pow_le_pow_right (by omega) (by omega)
  have hsub1 : (q - 1) * r ≤ q * r ^ q := by
    calc (q - 1) * r ≤ q * r := Nat.mul_le_mul_right r (by omega)
    _ ≤ q * r ^ q := Nat.mul_le_mul_left q hrpow
  have hr_ge : r ^ (q + 1) = r ^ q * r := Nat.pow_succ r q
  have hsub2 : q * r ≤ (q + 1) * r ^ (q + 1) := by
    rw [hr_ge]
    have h2 : r ^ q * r ≥ r := by
      have : r ^ q ≥ 1 := Nat.one_le_pow q r (by omega)
      calc r = 1 * r := (Nat.one_mul r).symm
      _ ≤ r ^ q * r := Nat.mul_le_mul_right r this
    calc q * r ≤ (q + 1) * r := Nat.mul_le_mul_right r (by omega)
    _ ≤ (q + 1) * (r ^ q * r) := Nat.mul_le_mul_left (q + 1) h2
  have hstep : q * r ^ q + r < (q + 1) * r ^ (q + 1) := by
    rw [hr_ge]
    have hmul2 : 2 * r ^ q ≤ r ^ q * r := by
      rw [Nat.mul_comm 2]
      exact Nat.mul_le_mul_left (r ^ q) hr
    have h1 : q * (2 * r ^ q) ≤ q * (r ^ q * r) := Nat.mul_le_mul_left q hmul2
    have h2 : r ^ q * r ≥ 2 * r := by
      have : r ^ q ≥ 2 := by calc 2 ≤ r := hr
                                _ ≤ r ^ q := hrpow
      exact Nat.mul_le_mul_right r this
    have h3 : (q + 1) * (r ^ q * r) = q * (r ^ q * r) + r ^ q * r := by
      rw [Nat.add_mul, Nat.one_mul]
    have h4 : q * (2 * r ^ q) = 2 * (q * r ^ q) := by grind
    omega
  have hq1 : q + 1 - 1 = q := by omega
  rw [hq1]
  have hdiff : (q - 1) * r + r = q * r := by
    conv => rhs; rw [show q = (q - 1) + 1 by omega]
    rw [Nat.add_mul, Nat.one_mul]
  omega

theorem orbitA_mono_ge3 (q r : Nat) (hq : q ≥ 3) (hr : r ≥ 2) :
    orbitA 3 r ≤ orbitA q r := by
  have haux : ∀ d : Nat, orbitA 3 r ≤ orbitA (3 + d) r := by
    intro d
    induction d with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      exact Nat.le_trans ih (Nat.le_of_lt (orbitA_strict_mono_q (3 + k) r (by omega) hr))
  have heq : 3 + (q - 3) = q := by omega
  rw [← heq]
  exact haux (q - 3)

theorem orbitA3_sq_gt_orbitA2_cube (r : Nat) (hr : r ≥ 2) :
    orbitA 2 r ^ 3 < orbitA 3 r ^ 2 := by
  unfold orbitA
  let a := r - 2
  have hra : r = a + 2 := by omega
  have hA2 : 2 * r ^ 2 - (2 - 1) * r = 2 * a * a + 7 * a + 6 := by
    rw [hra]
    have hp : (a + 2) ^ 2 = a * a + 4 * a + 4 := by grind
    rw [hp]; grind
  have hA3 : 3 * r ^ 3 - (3 - 1) * r = 3 * a * a * a + 18 * a * a + 34 * a + 20 := by
    rw [hra]
    have hp : (a + 2) ^ 3 = a * a * a + 6 * a * a + 12 * a + 8 := by grind
    rw [hp]; grind
  rw [hA2, hA3]
  have hl : (2 * a * a + 7 * a + 6) ^ 3 =
      8 * a^6 + 84 * a^5 + 366 * a^4 + 847 * a^3 + 1098 * a^2 + 756 * a + 216 := by grind
  have hrhs : (3 * a * a * a + 18 * a * a + 34 * a + 20) ^ 2 =
      9 * a^6 + 108 * a^5 + 528 * a^4 + 1344 * a^3 + 1876 * a^2 + 1360 * a + 400 := by grind
  rw [hl, hrhs]
  omega

theorem orbitAq_sq_gt_orbitA2_cube (q r : Nat) (hq : q ≥ 3) (hr : r ≥ 2) :
    orbitA 2 r ^ 3 < orbitA q r ^ 2 := by
  have h1 := orbitA3_sq_gt_orbitA2_cube r hr
  have h2 := orbitA_mono_ge3 q r hq hr
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_left h2 2)

theorem crossing_ratio_ge_five_thirds (q r : Nat) (hq : q ≥ 3) (hr : r ≥ 3) :
    5 * r ^ (q - 1) ≤ 3 * (r * (r ^ (q - 1) - (r - 1) ^ (q - 1))) := by
  have hpow_le : (r - 1) ^ (q - 1) ≤ (r - 1) ^ 2 * r ^ (q - 3) := by
    have hsplit : q - 1 = 2 + (q - 3) := by omega
    rw [hsplit, Nat.pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hsplit2 : r ^ (q - 1) = r ^ 2 * r ^ (q - 3) := by
    have hsplit : q - 1 = 2 + (q - 3) := by omega
    rw [hsplit, Nat.pow_add]
  have hdiff_sq : 2 * r - 1 = r ^ 2 - (r - 1) ^ 2 := by
    let a := r - 3
    have hra : r = a + 3 := by omega
    rw [hra]; grind
  have hsub : (2 * r - 1) * r ^ (q - 3) ≤ r ^ (q - 1) - (r - 1) ^ (q - 1) := by
    rw [hsplit2]
    have h1 : (r ^ 2 - (r - 1) ^ 2) * r ^ (q - 3) =
        r ^ 2 * r ^ (q - 3) - (r - 1) ^ 2 * r ^ (q - 3) := Nat.sub_mul _ _ _
    rw [hdiff_sq, h1]
    exact Nat.sub_le_sub_left hpow_le _
  have hmul_r : r * ((2 * r - 1) * r ^ (q - 3)) ≤ r * (r ^ (q - 1) - (r - 1) ^ (q - 1)) :=
    Nat.mul_le_mul_left r hsub
  have h53 : 5 * r ^ 2 ≤ 3 * (r * (2 * r - 1)) := by
    let a := r - 3
    have hra : r = a + 3 := by omega
    rw [hra]; grind
  have hstep : 5 * r ^ (q - 1) ≤ 3 * (r * ((2 * r - 1) * r ^ (q - 3))) := by
    rw [hsplit2]
    have hL : 5 * (r ^ 2 * r ^ (q - 3)) = (5 * r ^ 2) * r ^ (q - 3) := (Nat.mul_assoc _ _ _).symm
    have hR : 3 * (r * ((2 * r - 1) * r ^ (q - 3))) = (3 * (r * (2 * r - 1))) * r ^ (q - 3) := by grind
    rw [hL, hR]
    exact Nat.mul_le_mul_right _ h53
  exact Nat.le_trans hstep (Nat.mul_le_mul_left 3 hmul_r)

theorem binary_dominance_pair_factor (q : Nat) (hq : q ≥ 3) :
    10 * 3 ≤ (q + 1) * 5 * 3 / 2 := by
  omega

end BilateralCS
