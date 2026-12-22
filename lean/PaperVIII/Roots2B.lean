import PaperVIII.Alpha2U

/-!
# Paper VIII, Theorem 1.2 (1): the root `α_{2A}*` is unique

Theorem 1.2 (1) says that `f_{2A}(α) = 1/4` has a unique root `α_{2A}*` in `(log₂(6/5), 1/2)`. This module proves
that `f_{2A}` is strictly increasing on `(log₂(6/5), 1/2]` (`f2A_lt_of_lt`), by comparing bases and exponents:

* with `y = 2^α` and `x = 1/y`, the first term of `f_{2A}` is `(x(1 + x)/5)^{1/α} = ((y + 1)/5)^{1/α}/4` (`apow_eq`);
  its base `(y + 1)/5` increases with `α` and stays in `(0, 1]` for `α ≤ 2`, and its exponent decreases, so it
  increases (`apow_lt`);
* the second term `b(α)^{1/α}`, `b = (10 − x − 11x²)/5`, increases on `(log₂(11/10), 1/2]`, where `0 < b ≤ 1`
  (`bpow_lt_full`).

Hence (`alpha2A_spec`) the root `alpha2A` given by `f2A_root` is the only root in `(log₂(6/5), 1/2)`, it lies in
`(3/8, 39/100)`, and `f_{2A}(α) < 1/4` for `log₂(6/5) < α < α_{2A}*`; `thm12_1_final` is the existence claim of
Theorem 1.2 (1) for `α < α_{2A}*`, over an infinite field.
-/

open PaperIII

namespace PaperVIII

/-- The first term of `f_{2A}`: `(x(1 + x)/5)^{1/α} = ((2^α + 1)/5)^{1/α}/4` with `x = (1/2)^α`, for `α > 0`. -/
theorem apow_eq {α : ℝ} (hα : 0 < α) :
    ((1 / 2 : ℝ) ^ α * (1 + (1 / 2 : ℝ) ^ α) / 5) ^ (1 / α) = (((2 : ℝ) ^ α + 1) / 5) ^ (1 / α) / 4 := by
  have hxy : (1 / 2 : ℝ) ^ α * (2 : ℝ) ^ α = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have hy0 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have e1 : (1 / 2 : ℝ) ^ α * (1 + (1 / 2 : ℝ) ^ α) / 5 = ((1 / 2 : ℝ) ^ α) ^ 2 * (((2 : ℝ) ^ α + 1) / 5) := by
    rw [show ((1 / 2 : ℝ) ^ α) ^ 2 * (((2 : ℝ) ^ α + 1) / 5) =
      (1 / 2 : ℝ) ^ α * ((1 / 2 : ℝ) ^ α * (2 : ℝ) ^ α) / 5 + ((1 / 2 : ℝ) ^ α) ^ 2 / 5 by ring, hxy]
    ring
  have hq : ((1 / 2 : ℝ) ^ α) ^ 2 = (1 / 4 : ℝ) ^ α := by
    rw [sq, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h4 : ((1 / 4 : ℝ) ^ α) ^ (1 / α) = 1 / 4 := by
    rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hα.ne', Real.rpow_one]
  rw [e1, Real.mul_rpow (by positivity) (by positivity), hq, h4]
  ring

/-- `((2^α + 1)/5)^{1/α}` is strictly increasing on `(0, 2]`. -/
theorem apow_lt {α β : ℝ} (h0 : 0 < α) (hαβ : α < β) (h2 : β ≤ 2) :
    (((2 : ℝ) ^ α + 1) / 5) ^ (1 / α) < (((2 : ℝ) ^ β + 1) / 5) ^ (1 / β) := by
  have hβ0 : 0 < β := by linarith
  have hya : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hlt : (2 : ℝ) ^ α < (2 : ℝ) ^ β := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hαβ
  have hle : (2 : ℝ) ^ β ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
  have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by rw [Real.rpow_two]; norm_num
  exact rpow_lt_rpow_base_exp (by linarith) (by linarith) (by linarith) (one_div_pos.mpr hβ0)
    (one_div_le_one_div_of_le h0 hαβ.le)

/-- `0 < log₂(11/10)`. -/
theorem logb_1110_pos : 0 < Real.logb 2 (11 / 10) := Real.logb_pos (by norm_num) (by norm_num)

/-- `log₂(11/10) < log₂(6/5)`. -/
theorem logb_1110_lt_65 : Real.logb 2 (11 / 10) < Real.logb 2 (6 / 5) :=
  Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

/-- `x = 2^{−α} < 10/11` for `α > log₂(11/10)`, i.e. `b(α) > 0`. -/
theorem two_rpow_neg_lt_1011 {α : ℝ} (h : Real.logb 2 (11 / 10) < α) : (1 / 2 : ℝ) ^ α < 10 / 11 := by
  have h1 : (2 : ℝ) ^ (Real.logb 2 (11 / 10)) = 11 / 10 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have h2 : (11 / 10 : ℝ) < (2 : ℝ) ^ α := by
    rw [← h1]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h
  have h3 : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  rw [← two_rpow_neg_eq, Real.rpow_neg (by norm_num)]
  have h4 : ((2 : ℝ) ^ α)⁻¹ < (11 / 10 : ℝ)⁻¹ := (inv_lt_inv₀ h3 (by norm_num)).mpr h2
  calc ((2 : ℝ) ^ α)⁻¹ < (11 / 10 : ℝ)⁻¹ := h4
    _ = 10 / 11 := by norm_num

/-- `x = 2^{−α} ≥ 0.7071` for `α ≤ 1/2`. -/
theorem half_rpow_ge_7071 {α : ℝ} (h : α ≤ 1 / 2) : 7071 / 10000 ≤ (1 / 2 : ℝ) ^ α := by
  have a : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ α :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h
  have b : (7071 / 10000 : ℝ) ≤ (1 / 2 : ℝ) ^ (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) :=
    le_rpow_natdiv (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  rw [e] at b
  linarith

/-- `b(α)^{1/α}` is strictly increasing on `(log₂(11/10), 1/2]`, where `0 < b ≤ 1`. -/
theorem bpow_lt_full {α β : ℝ} (h1 : Real.logb 2 (11 / 10) < α) (hαβ : α < β) (h2 : β ≤ 1 / 2) :
    bfun α ^ (1 / α) < bfun β ^ (1 / β) := by
  have hα0 : 0 < α := lt_trans logb_1110_pos h1
  have hβ0 : 0 < β := by linarith
  have hxa1 := two_rpow_neg_lt_1011 h1
  have hxb2 := half_rpow_ge_7071 h2
  have hxa0 : 0 < (1 / 2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hlt : (1 / 2 : ℝ) ^ β < (1 / 2 : ℝ) ^ α := Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hαβ
  rw [bfun_eq, bfun_eq]
  set xa := (1 / 2 : ℝ) ^ α
  set xb := (1 / 2 : ℝ) ^ β
  refine rpow_lt_rpow_base_exp ?_ ?_ ?_ (one_div_pos.mpr hβ0) (one_div_le_one_div_of_le hα0 hαβ.le)
  · nlinarith [mul_pos (by linarith : (0 : ℝ) < 10 - 11 * xa) (by linarith : (0 : ℝ) < 1 + xa)]
  · nlinarith [mul_pos (by linarith : (0 : ℝ) < xa - xb) (by linarith : (0 : ℝ) < 11 * (xa + xb) + 1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hxb2) (by linarith : (0 : ℝ) ≤ xb + 7071 / 10000)]

/-- **`f_{2A}` is strictly increasing on `(log₂(6/5), 1/2]`.** -/
theorem f2A_lt_of_lt {α β : ℝ} (h1 : Real.logb 2 (6 / 5) < α) (hαβ : α < β) (h2 : β ≤ 1 / 2) :
    f2A α < f2A β := by
  have hα0 : 0 < α := lt_trans logb_65_pos h1
  have hβ0 : 0 < β := by linarith
  have ha := apow_lt hα0 hαβ (by linarith)
  have hb := bpow_lt_full (lt_trans logb_1110_lt_65 h1) hαβ h2
  rw [f2A_eq, f2A_eq, apow_eq hα0, apow_eq hβ0, ← bfun_eq, ← bfun_eq]
  linarith

/-- `f_{2A}(α) = 1/4` has at most one root in `(log₂(6/5), 1/2)`. -/
theorem f2A_root_unique {α β : ℝ} (hα : Real.logb 2 (6 / 5) < α) (hα' : α < 1 / 2) (hβ : Real.logb 2 (6 / 5) < β)
    (hβ' : β < 1 / 2) (hfa : f2A α = 1 / 4) (hfb : f2A β = 1 / 4) : α = β := by
  rcases lt_trichotomy α β with h | h | h
  · have := f2A_lt_of_lt hα h hβ'.le
    linarith
  · exact h
  · have := f2A_lt_of_lt hβ h hα'.le
    linarith

/-- `α_{2A}*`: the root of `f_{2A}(α) = 1/4` given by `f2A_root`. -/
noncomputable def alpha2A : ℝ := Classical.choose f2A_root

/-- **`α_{2A}*`** (Theorem 1.2 (1)): `f_{2A}(α_{2A}*) = 1/4`, `3/8 < α_{2A}* < 39/100`, it is the only root of
`f_{2A}(α) = 1/4` in `(log₂(6/5), 1/2)`, and `f_{2A}(α) < 1/4` for `log₂(6/5) < α < α_{2A}*`. -/
theorem alpha2A_spec :
    3 / 8 < alpha2A ∧ alpha2A < 39 / 100 ∧ f2A alpha2A = 1 / 4 ∧
      (∀ a, Real.logb 2 (6 / 5) < a → a < 1 / 2 → f2A a = 1 / 4 → a = alpha2A) ∧
      (∀ a, Real.logb 2 (6 / 5) < a → a < alpha2A → f2A a < 1 / 4) := by
  obtain ⟨h1, h2, h3⟩ : 3 / 8 < alpha2A ∧ alpha2A < 39 / 100 ∧ f2A alpha2A = 1 / 4 :=
    Classical.choose_spec f2A_root
  have hlo : Real.logb 2 (6 / 5) < alpha2A := lt_trans logb_65_lt_38 h1
  refine ⟨h1, h2, h3, fun a ha ha' hfa => f2A_root_unique ha ha' hlo (by linarith) hfa h3, fun a ha hlt => ?_⟩
  have := f2A_lt_of_lt ha hlt (by linarith)
  linarith

/-- **The existence claim of Theorem 1.2 (1) for `α < α_{2A}*`** over an infinite field: for every
`0 < α < α_{2A}*`, `ncrk X ≤ 2r − (1/2) r^α` with `r = crk X`. -/
theorem thm12_1_final {K : Type*} [Field K] [Infinite K] {α : ℝ} (hα0 : 0 < α) (hα : α < alpha2A) {p q : Type}
    [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] (X : Submodule K (Matrix p q K)) :
    (ncrk X : ℝ) + 1 / 2 * (crk X : ℝ) ^ α ≤ 2 * crk X := by
  obtain ⟨h1, h2, h3, -, -⟩ := alpha2A_spec
  exact thm12_1 (lt_trans logb_65_lt_38 h1) (by linarith) h3 hα0 hα X

end PaperVIII
