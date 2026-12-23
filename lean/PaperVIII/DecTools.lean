import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Paper VIII: interval bounds for `exp`, `log` and `rpow` at rational points

Tools for the numerical values of the roots `α₁*`, `α_{2A}*`, `α_vlo0` and `α₂*` (`Dec1.lean`, `Dec2A.lean`,
`DecVlo.lean`, `Dec2.lean`). Every bound reduces to finitely many inequalities between rational numbers, which
`norm_num` checks.

* `T16` — the Taylor polynomial of `exp` of degree 15. `abs_exp_sub_T16`: for `|y| ≤ 1`,
  `|exp y − T16 y| ≤ y^16 · 17/(16! · 16)` (from `Real.exp_bound`).
* `exp_le_cert`, `le_exp_cert` — `exp r ≤ U` and `L ≤ exp r` from the Taylor bound at `r/k` and
  `exp r = exp(r/k)^k`.
* `rpow_le_of_exp`, `le_rpow_of_exp` — `c^e ≤ U` and `L ≤ c^e` from `c ≤ exp ℓ` (so `log c ≤ ℓ`), resp.
  `exp ℓ ≤ c`, and a bound on `exp(ℓ e)`.
* `half_rpow_le`, `le_half_rpow`, `two_rpow_le`, `le_two_rpow` — bounds on `2^{∓a}` from
  `0.6931471803 < log 2 < 0.6931471808` (`Real.log_two_gt_d9`, `Real.log_two_lt_d9`).
-/

namespace PaperVIII.Dec

open Real

/-- The Taylor polynomial of `exp` of degree 15. -/
noncomputable def T16 (y : ℝ) : ℝ :=
  1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 720 + y ^ 7 / 5040 + y ^ 8 / 40320 +
    y ^ 9 / 362880 + y ^ 10 / 3628800 + y ^ 11 / 39916800 + y ^ 12 / 479001600 + y ^ 13 / 6227020800 +
    y ^ 14 / 87178291200 + y ^ 15 / 1307674368000

/-- `T16 y = ∑_{m < 16} y^m / m!`. -/
theorem T16_sum (y : ℝ) : ∑ m ∈ Finset.range 16, y ^ m / (m.factorial : ℝ) = T16 y := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, T16]
  norm_num [Nat.factorial]

/-- **Taylor bound**: `|exp y − T16 y| ≤ y^16 · 17/(16! · 16)` for `|y| ≤ 1`. -/
theorem abs_exp_sub_T16 {y : ℝ} (h1 : -1 ≤ y) (h2 : y ≤ 1) :
    |exp y - T16 y| ≤ y ^ 16 * (17 / 334764638208000) := by
  have h := Real.exp_bound (x := y) (abs_le.mpr ⟨h1, h2⟩) (n := 16) (by norm_num)
  rw [T16_sum] at h
  refine le_trans h (le_of_eq ?_)
  rw [pow_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ y ^ 16)]
  norm_num [Nat.factorial]

/-- `exp y ≤ T16 y + y^16 · 17/(16! · 16)` for `|y| ≤ 1`. -/
theorem exp_le_T16 {y : ℝ} (h1 : -1 ≤ y) (h2 : y ≤ 1) : exp y ≤ T16 y + y ^ 16 * (17 / 334764638208000) := by
  have h := abs_exp_sub_T16 h1 h2
  have h' := le_abs_self (exp y - T16 y)
  linarith

/-- `T16 y − y^16 · 17/(16! · 16) ≤ exp y` for `|y| ≤ 1`. -/
theorem T16_le_exp {y : ℝ} (h1 : -1 ≤ y) (h2 : y ≤ 1) : T16 y - y ^ 16 * (17 / 334764638208000) ≤ exp y := by
  have h := abs_exp_sub_T16 h1 h2
  have h' := neg_abs_le (exp y - T16 y)
  linarith

/-- `exp r = exp(r/k)^k`. -/
theorem exp_eq_pow {r : ℝ} {k : ℕ} (hk : 0 < k) : exp r = exp (r / k) ^ k := by
  rw [← Real.exp_nat_mul, mul_div_cancel₀ r (Nat.cast_ne_zero.mpr hk.ne')]

/-- **Upper certificate**: `exp r ≤ U` from `T16(r/k) + (r/k)^16 · 17/(16! · 16) ≤ u` and `u^k ≤ U`. -/
theorem exp_le_cert {r u U : ℝ} (k : ℕ) (hk : 0 < k) (h1 : -1 ≤ r / k) (h2 : r / k ≤ 1)
    (hu : T16 (r / k) + (r / k) ^ 16 * (17 / 334764638208000) ≤ u) (hU : u ^ k ≤ U) : exp r ≤ U := by
  have hb : exp (r / k) ≤ u := le_trans (exp_le_T16 h1 h2) hu
  rw [exp_eq_pow hk]
  exact le_trans (pow_le_pow_left₀ (exp_pos _).le hb k) hU

/-- **Lower certificate**: `L ≤ exp r` from `l ≤ T16(r/k) − (r/k)^16 · 17/(16! · 16)`, `0 ≤ l` and
`L ≤ l^k`. -/
theorem le_exp_cert {r l L : ℝ} (k : ℕ) (hk : 0 < k) (h1 : -1 ≤ r / k) (h2 : r / k ≤ 1)
    (hl : l ≤ T16 (r / k) - (r / k) ^ 16 * (17 / 334764638208000)) (hl0 : 0 ≤ l) (hL : L ≤ l ^ k) :
    L ≤ exp r := by
  have hb : l ≤ exp (r / k) := le_trans hl (T16_le_exp h1 h2)
  rw [exp_eq_pow hk]
  exact le_trans hL (pow_le_pow_left₀ hl0 hb k)

/-- `c^e ≤ U` from `c ≤ exp ℓ`, `ℓ e ≤ s` and `exp s ≤ U` (`c > 0`, `e ≥ 0`). -/
theorem rpow_le_of_exp {c e ℓ s U : ℝ} (hc : 0 < c) (he : 0 ≤ e) (hℓ : c ≤ exp ℓ) (hs : ℓ * e ≤ s)
    (hU : exp s ≤ U) : c ^ e ≤ U := by
  rw [rpow_def_of_pos hc]
  have h1 : log c ≤ ℓ := (log_le_iff_le_exp hc).mpr hℓ
  have h2 : log c * e ≤ ℓ * e := mul_le_mul_of_nonneg_right h1 he
  exact le_trans (exp_le_exp.mpr (le_trans h2 hs)) hU

/-- `L ≤ c^e` from `exp ℓ ≤ c`, `s ≤ ℓ e` and `L ≤ exp s` (`c > 0`, `e ≥ 0`). -/
theorem le_rpow_of_exp {c e ℓ s L : ℝ} (hc : 0 < c) (he : 0 ≤ e) (hℓ : exp ℓ ≤ c) (hs : s ≤ ℓ * e)
    (hL : L ≤ exp s) : L ≤ c ^ e := by
  rw [rpow_def_of_pos hc]
  have h1 : ℓ ≤ log c := (le_log_iff_exp_le hc).mpr hℓ
  have h2 : ℓ * e ≤ log c * e := mul_le_mul_of_nonneg_right h1 he
  exact le_trans hL (exp_le_exp.mpr (le_trans hs h2))

/-- `0.6931471803 < log 2 < 0.6931471808`. -/
theorem log_two_bounds : (6931471803 / 10000000000 : ℝ) < log 2 ∧ log 2 < 6931471808 / 10000000000 := by
  constructor
  · have h := Real.log_two_gt_d9
    rw [show (0.6931471803 : ℝ) = 6931471803 / 10000000000 by norm_num] at h
    exact h
  · have h := Real.log_two_lt_d9
    rw [show (0.6931471808 : ℝ) = 6931471808 / 10000000000 by norm_num] at h
    exact h

/-- `log (1/2) = − log 2`. -/
theorem log_half : log (1 / 2 : ℝ) = -log 2 := by rw [one_div, log_inv]

/-- `(1/2)^a ≤ U` from `−0.6931471803 · a ≤ s` and `exp s ≤ U` (`a ≥ 0`). -/
theorem half_rpow_le {a s U : ℝ} (ha : 0 ≤ a) (hs : -(6931471803 / 10000000000) * a ≤ s) (hU : exp s ≤ U) :
    (1 / 2 : ℝ) ^ a ≤ U := by
  rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), log_half]
  have h1 : -log 2 * a ≤ -(6931471803 / 10000000000) * a :=
    mul_le_mul_of_nonneg_right (by linarith [log_two_bounds.1]) ha
  exact le_trans (exp_le_exp.mpr (le_trans h1 hs)) hU

/-- `L ≤ (1/2)^a` from `s ≤ −0.6931471808 · a` and `L ≤ exp s` (`a ≥ 0`). -/
theorem le_half_rpow {a s L : ℝ} (ha : 0 ≤ a) (hs : s ≤ -(6931471808 / 10000000000) * a) (hL : L ≤ exp s) :
    L ≤ (1 / 2 : ℝ) ^ a := by
  rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), log_half]
  have h1 : -(6931471808 / 10000000000) * a ≤ -log 2 * a :=
    mul_le_mul_of_nonneg_right (by linarith [log_two_bounds.2]) ha
  exact le_trans hL (exp_le_exp.mpr (le_trans hs h1))

/-- `2^a ≤ U` from `0.6931471808 · a ≤ s` and `exp s ≤ U` (`a ≥ 0`). -/
theorem two_rpow_le {a s U : ℝ} (ha : 0 ≤ a) (hs : 6931471808 / 10000000000 * a ≤ s) (hU : exp s ≤ U) :
    (2 : ℝ) ^ a ≤ U := by
  rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : log 2 * a ≤ 6931471808 / 10000000000 * a := mul_le_mul_of_nonneg_right log_two_bounds.2.le ha
  exact le_trans (exp_le_exp.mpr (le_trans h1 hs)) hU

/-- `L ≤ 2^a` from `s ≤ 0.6931471803 · a` and `L ≤ exp s` (`a ≥ 0`). -/
theorem le_two_rpow {a s L : ℝ} (ha : 0 ≤ a) (hs : s ≤ 6931471803 / 10000000000 * a) (hL : L ≤ exp s) :
    L ≤ (2 : ℝ) ^ a := by
  rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : 6931471803 / 10000000000 * a ≤ log 2 * a := mul_le_mul_of_nonneg_right log_two_bounds.1.le ha
  exact le_trans hL (exp_le_exp.mpr (le_trans hs h1))

end PaperVIII.Dec
