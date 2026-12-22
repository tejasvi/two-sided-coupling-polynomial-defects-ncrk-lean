import PaperVIII.Exponents
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Paper VIII, Theorem 1.1: the root `α₁*` of `f₁(α) = 1`

`f₁(α) = ((1 − x)/x)^{1/α} + ((2 − x − x²)/x²)^{1/α}` with `x = 2^{−α}` (`f1`, `Exponents.lean`). With `y = 2^α`
the two bases are `y − 1` and `2y² − y − 1 = (2y + 1)(y − 1)`.

* `f1_eq` — `f₁(α) = (y − 1)^{1/α} + (2y² − y − 1)^{1/α}`.
* `f1_lt_of_lt` — if `0 < α < β` and `2y_β² − y_β − 1 ≤ 1` (`y_β = 2^β`), then `f₁(α) < f₁(β)`: both bases
  increase and lie in `(0, 1]`, and the exponent `1/α` decreases. This replaces the paper's derivative argument.
  For the remaining `α > 0`, `2y² − y − 1 > 1` and `f₁(α) > 1` (`one_lt_f1`).
* `f1_root` — **`f₁(α) = 1` has a unique positive root `α₁*`** (Theorem 1.1), and `1/3 < α₁* < 3/8`
  (`f1_root_bounds`, from `f₁(1/3) < 1 < f₁(3/8)`); `f₁(α) < 1` for every `0 < α < α₁*` (`f1_lt_one_of_lt`).
  The existence uses the intermediate value theorem on `[1/3, 3/8]`.
-/

namespace PaperVIII

/-- `f₁(α) = (y − 1)^{1/α} + (2y² − y − 1)^{1/α}` with `y = 2^α`. -/
theorem f1_eq (α : ℝ) :
    f1 α = ((2 : ℝ) ^ α - 1) ^ (1 / α) + (2 * ((2 : ℝ) ^ α) ^ 2 - (2 : ℝ) ^ α - 1) ^ (1 / α) := by
  have hx : (2 : ℝ) ^ (-α) = ((2 : ℝ) ^ α)⁻¹ := Real.rpow_neg (by norm_num) α
  have hy0 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  set y := (2 : ℝ) ^ α with hydef
  have ha : (1 - y⁻¹) / y⁻¹ = y - 1 := by field_simp
  have hb : (2 - y⁻¹ - (y⁻¹) ^ 2) / (y⁻¹) ^ 2 = 2 * y ^ 2 - y - 1 := by field_simp
  unfold f1
  rw [hx, ha, hb]

/-- `b₁^p < b₂^q` for bases `0 < b₁ < b₂ ≤ 1` and exponents `0 < q ≤ p`. -/
theorem rpow_lt_rpow_base_exp {b₁ b₂ p q : ℝ} (hb1 : 0 < b₁) (hb12 : b₁ < b₂) (hb2 : b₂ ≤ 1) (hq : 0 < q)
    (hqp : q ≤ p) : b₁ ^ p < b₂ ^ q := by
  have h1 : b₁ ^ p ≤ b₁ ^ q := Real.rpow_le_rpow_of_exponent_ge hb1 (by linarith) hqp
  have h2 : b₁ ^ q < b₂ ^ q := Real.rpow_lt_rpow hb1.le hb12 hq
  linarith

/-- **`f₁` is strictly increasing** where `2y² − y − 1 ≤ 1`: if `0 < α < β` and `2y_β² − y_β − 1 ≤ 1`, then
`f₁(α) < f₁(β)`. -/
theorem f1_lt_of_lt {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hβ : 2 * ((2 : ℝ) ^ β) ^ 2 - (2 : ℝ) ^ β - 1 ≤ 1) : f1 α < f1 β := by
  rw [f1_eq, f1_eq]
  have hyα : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have hyαβ : (2 : ℝ) ^ α < (2 : ℝ) ^ β := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hαβ
  have hβ0 : 0 < β := by linarith
  have hexp : 1 / β ≤ 1 / α := one_div_le_one_div_of_le hα hαβ.le
  have he : 0 < 1 / β := one_div_pos.mpr hβ0
  set yα := (2 : ℝ) ^ α
  set yβ := (2 : ℝ) ^ β
  have t1 := rpow_lt_rpow_base_exp (b₁ := yα - 1) (b₂ := yβ - 1) (by linarith) (by linarith)
    (by nlinarith [mul_pos (by linarith : (0 : ℝ) < yβ) (by linarith : (0 : ℝ) < yβ - 1)]) he hexp
  have t2 := rpow_lt_rpow_base_exp (b₁ := 2 * yα ^ 2 - yα - 1) (b₂ := 2 * yβ ^ 2 - yβ - 1)
    (by nlinarith [mul_pos (by linarith : (0 : ℝ) < 2 * yα + 1) (by linarith : (0 : ℝ) < yα - 1)])
    (by nlinarith [mul_pos (by linarith : (0 : ℝ) < yβ - yα) (by linarith : (0 : ℝ) < 2 * (yβ + yα) - 1)])
    hβ he hexp
  linarith

/-- `f₁(α) > 1` when `2y² − y − 1 > 1`. -/
theorem one_lt_f1 {α : ℝ} (hα : 0 < α) (h : 1 < 2 * ((2 : ℝ) ^ α) ^ 2 - (2 : ℝ) ^ α - 1) : 1 < f1 α := by
  rw [f1_eq]
  have hyα : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have t1 : 0 < ((2 : ℝ) ^ α - 1) ^ (1 / α) := Real.rpow_pos_of_pos (by linarith) _
  have t2 : 1 < (2 * ((2 : ℝ) ^ α) ^ 2 - (2 : ℝ) ^ α - 1) ^ (1 / α) :=
    Real.one_lt_rpow h (one_div_pos.mpr hα)
  linarith

/-- `f₁(α) = 1` has at most one positive root. -/
theorem f1_root_unique {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (h1 : f1 α = 1) (h2 : f1 β = 1) : α = β := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · by_cases hb : 2 * ((2 : ℝ) ^ β) ^ 2 - (2 : ℝ) ^ β - 1 ≤ 1
    · have := f1_lt_of_lt hα h hb
      linarith
    · have := one_lt_f1 hβ (not_le.mp hb)
      linarith
  · by_cases ha : 2 * ((2 : ℝ) ^ α) ^ 2 - (2 : ℝ) ^ α - 1 ≤ 1
    · have := f1_lt_of_lt hβ h ha
      linarith
    · have := one_lt_f1 hα (not_le.mp ha)
      linarith

/-- `1.2599 < 2^{1/3} < 1.26`. -/
theorem two_rpow_third_bounds : 12599 / 10000 < (2 : ℝ) ^ (1 / 3 : ℝ) ∧ (2 : ℝ) ^ (1 / 3 : ℝ) < 126 / 100 := by
  have hy0 : 0 < (2 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hy3 : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  constructor
  · by_contra h
    have h' := pow_le_pow_left₀ hy0.le (not_lt.mp h) 3
    rw [hy3] at h'
    norm_num at h'
  · by_contra h
    have h' := pow_le_pow_left₀ (by norm_num) (not_lt.mp h) 3
    rw [hy3] at h'
    norm_num at h'

/-- `2y² − y − 1 < 0.9153` for `y = 2^{1/3}`. -/
theorem g2_third_lt : 2 * ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 - (2 : ℝ) ^ (1 / 3 : ℝ) - 1 < 9153 / 10000 := by
  obtain ⟨hlo, hhi⟩ := two_rpow_third_bounds
  nlinarith [mul_pos (by linarith : (0 : ℝ) < 126 / 100 - (2 : ℝ) ^ (1 / 3 : ℝ))
    (by linarith : (0 : ℝ) < 2 * (2 : ℝ) ^ (1 / 3 : ℝ) + 152 / 100)]

/-- `f₁(1/3) < 1`. -/
theorem f1_third : f1 (1 / 3) < 1 := by
  rw [f1_eq]
  have e3 : (1 / (1 / 3 : ℝ)) = ((3 : ℕ) : ℝ) := by norm_num
  rw [e3, Real.rpow_natCast, Real.rpow_natCast]
  obtain ⟨hlo, hhi⟩ := two_rpow_third_bounds
  have hg2 := g2_third_lt
  set y := (2 : ℝ) ^ (1 / 3 : ℝ) with hydef
  have g1lo : 0 < y - 1 := by linarith
  have g1hi : y - 1 < 26 / 100 := by linarith
  have g2lo : 0 < 2 * y ^ 2 - y - 1 := by
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 2 * y + 1) (by linarith : (0 : ℝ) < y - 1)]
  have c1 : (y - 1) ^ 3 < (26 / 100) ^ 3 := pow_lt_pow_left₀ g1hi g1lo.le (by norm_num)
  have c2 : (2 * y ^ 2 - y - 1) ^ 3 < (9153 / 10000) ^ 3 := pow_lt_pow_left₀ hg2 g2lo.le (by norm_num)
  have c3 : (26 / 100 : ℝ) ^ 3 + (9153 / 10000) ^ 3 < 1 := by norm_num
  linarith

/-- `f₁(3/8) > 1`. -/
theorem one_lt_f1_38 : 1 < f1 (3 / 8) := by
  by_contra h
  have := lt_38_of_f1_le_one (by norm_num) (not_lt.mp h)
  norm_num at this

/-- `f₁` is continuous on `[1/3, 3/8]`. -/
theorem f1_continuousOn : ContinuousOn f1 (Set.Icc (1 / 3 : ℝ) (3 / 8)) := by
  have e : Set.EqOn f1 (fun α : ℝ => ((2 : ℝ) ^ α - 1) ^ (1 / α) +
      (2 * ((2 : ℝ) ^ α) ^ 2 - (2 : ℝ) ^ α - 1) ^ (1 / α)) (Set.Icc (1 / 3 : ℝ) (3 / 8)) :=
    fun α _ => f1_eq α
  refine ContinuousOn.congr ?_ e
  have hpos : ∀ α ∈ Set.Icc (1 / 3 : ℝ) (3 / 8), 0 < α := fun α hα => by
    simp only [Set.mem_Icc] at hα
    linarith
  have hy : ContinuousOn (fun α : ℝ => (2 : ℝ) ^ α) (Set.Icc (1 / 3 : ℝ) (3 / 8)) :=
    (continuous_const.rpow continuous_id (fun _ => Or.inl two_ne_zero)).continuousOn
  have hinv : ContinuousOn (fun α : ℝ => 1 / α) (Set.Icc (1 / 3 : ℝ) (3 / 8)) :=
    continuousOn_const.div continuousOn_id (fun α hα => (hpos α hα).ne')
  have t1 : ContinuousOn (fun α : ℝ => ((2 : ℝ) ^ α - 1) ^ (1 / α)) (Set.Icc (1 / 3 : ℝ) (3 / 8)) :=
    (hy.sub continuousOn_const).rpow hinv (fun α hα => Or.inr (one_div_pos.mpr (hpos α hα)))
  have t2 : ContinuousOn (fun α : ℝ => (2 * ((2 : ℝ) ^ α) ^ 2 - (2 : ℝ) ^ α - 1) ^ (1 / α))
      (Set.Icc (1 / 3 : ℝ) (3 / 8)) :=
    (((continuousOn_const.mul (hy.pow 2)).sub hy).sub continuousOn_const).rpow hinv
      (fun α hα => Or.inr (one_div_pos.mpr (hpos α hα)))
  exact t1.add t2

/-- **Theorem 1.1: `f₁(α) = 1` has a unique positive root `α₁*`.** -/
theorem f1_root : ∃! α₁ : ℝ, 0 < α₁ ∧ f1 α₁ = 1 := by
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc (by norm_num : (1 / 3 : ℝ) ≤ 3 / 8) f1_continuousOn
    ⟨f1_third.le, one_lt_f1_38.le⟩
  have hc0 : 0 < c := by linarith [hc.1]
  exact ⟨c, ⟨hc0, hfc⟩, fun β hβ => f1_root_unique hβ.1 hc0 hβ.2 hfc⟩

/-- The positive root of `f₁(α) = 1` satisfies `1/3 < α₁* < 3/8`. -/
theorem f1_root_bounds {α₁ : ℝ} (h0 : 0 < α₁) (h1 : f1 α₁ = 1) : 1 / 3 < α₁ ∧ α₁ < 3 / 8 := by
  refine ⟨?_, lt_38_of_f1_le_one h0 h1.le⟩
  by_contra h
  rcases (not_lt.mp h).lt_or_eq with h' | h'
  · have hb : 2 * ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 - (2 : ℝ) ^ (1 / 3 : ℝ) - 1 ≤ 1 := by
      have := g2_third_lt
      linarith
    have := f1_lt_of_lt h0 h' hb
    have := f1_third
    linarith
  · rw [h'] at h1
    have := f1_third
    linarith

/-- `f₁(α) < 1` for every `0 < α < α₁*`. -/
theorem f1_lt_one_of_lt {α α₁ : ℝ} (hα : 0 < α) (hαα₁ : α < α₁) (h1 : f1 α₁ = 1) : f1 α < 1 := by
  by_cases hb : 2 * ((2 : ℝ) ^ α₁) ^ 2 - (2 : ℝ) ^ α₁ - 1 ≤ 1
  · have := f1_lt_of_lt hα hαα₁ hb
    linarith
  · have := one_lt_f1 (hα.trans hαα₁) (not_le.mp hb)
    linarith

end PaperVIII
