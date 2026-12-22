import PaperVIII.Roots2A

/-!
# Paper VIII, Theorem 1.2 (2): the root `α₂*`

With `x = 2^{−α}`, `b(α) = 1 − x² + t_eff(α)` (`bfun`), `v_lo(α) = 1/4 − b(α)^{1/α}` (`vlo`),
`L(α) = v_lo(α)^α` and `R(α) = 3(1 − x)(1 − x²) + (1 − 3x) t_eff(α)` (`Rfun`), the paper defines `α₂*` as the unique
root of `L = R` in `(1/3, α_vlo0)`. Here `L(α) = max(0, v_lo(α))^α` (`Lfun`), which is the paper's `L` where
`v_lo ≥ 0`.

* `bfun_eq`, `Rfun_eq` — `b = (10 − x − 11x²)/5` and `R = (20 − 31x − 18x² + 33x³)/5`.
* `LR_anti` — `L − R` is strictly decreasing on `[39/100, 2/5]`: `b(α)^{1/α}` increases (its base increases and
  stays in `(0, 1]`, its exponent decreases), so `L` decreases, and `R` increases (`dR/dx < 0` for
  `x ≤ 0.7632`).
* `LR_39`, `LR_395` — `L > R` at `39/100` and `L < R` at `395/1000`.
* `alpha2_spec` — `L = R` has exactly one root `α₂*` (`alpha2`) in `[39/100, 395/1000]`; it lies in
  `(39/100, 395/1000)`, and `L > R` on `[39/100, α₂*)`.
-/

namespace PaperVIII

/-- `b(α) = 1 − x² + t_eff(α)` with `x = 2^{−α}`. -/
noncomputable def bfun (α : ℝ) : ℝ := 1 - ((2 : ℝ) ^ (-α)) ^ 2 + teff α

/-- `v_lo(α) = 1/4 − b(α)^{1/α}`. -/
noncomputable def vlo (α : ℝ) : ℝ := 1 / 4 - bfun α ^ (1 / α)

/-- `L(α) = max(0, v_lo(α))^α`. -/
noncomputable def Lfun (α : ℝ) : ℝ := (max 0 (vlo α)) ^ α

/-- `R(α) = 3(1 − x)(1 − x²) + (1 − 3x) t_eff(α)` with `x = 2^{−α}`. -/
noncomputable def Rfun (α : ℝ) : ℝ :=
  3 * (1 - (2 : ℝ) ^ (-α)) * (1 - ((2 : ℝ) ^ (-α)) ^ 2) + (1 - 3 * (2 : ℝ) ^ (-α)) * teff α

/-- `b = (10 − x − 11x²)/5`. -/
theorem bfun_eq (α : ℝ) : bfun α = (10 - (1 / 2 : ℝ) ^ α - 11 * ((1 / 2 : ℝ) ^ α) ^ 2) / 5 := by
  unfold bfun teff
  rw [two_rpow_neg_eq]
  ring

/-- `R = (20 − 31x − 18x² + 33x³)/5`. -/
theorem Rfun_eq (α : ℝ) :
    Rfun α = (20 - 31 * (1 / 2 : ℝ) ^ α - 18 * ((1 / 2 : ℝ) ^ α) ^ 2 + 33 * ((1 / 2 : ℝ) ^ α) ^ 3) / 5 := by
  unfold Rfun teff
  rw [two_rpow_neg_eq]
  ring

/-- `x^{79/200} ≤ M` from `x^79 ≤ M^200`. -/
theorem rpow395_le {x M : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M) (h : x ^ 79 ≤ M ^ 200) : x ^ (395 / 1000 : ℝ) ≤ M := by
  have e : (395 / 1000 : ℝ) = ((79 : ℕ) : ℝ) / ((200 : ℕ) : ℝ) := by norm_num
  rw [e]; exact rpow_natdiv_le hx hM (by norm_num) h

/-- `L ≤ x^{200/79}` from `L^79 ≤ x^200`. -/
theorem le_rpow200_79 {x L : ℝ} (hx : 0 ≤ x) (hL : 0 ≤ L) (h : L ^ 79 ≤ x ^ 200) :
    L ≤ x ^ (1 / (395 / 1000) : ℝ) := by
  have e : (1 / (395 / 1000) : ℝ) = ((200 : ℕ) : ℝ) / ((79 : ℕ) : ℝ) := by norm_num
  rw [e]; exact le_rpow_natdiv hx hL (by norm_num) h

/-- `0.7578 ≤ x ≤ 0.7632` for `39/100 ≤ α ≤ 2/5`. -/
theorem half_rpow_bounds {α : ℝ} (h1 : 39 / 100 ≤ α) (h2 : α ≤ 2 / 5) :
    7578 / 10000 ≤ (1 / 2 : ℝ) ^ α ∧ (1 / 2 : ℝ) ^ α ≤ 7632 / 10000 := by
  constructor
  · have a : (1 / 2 : ℝ) ^ (2 / 5 : ℝ) ≤ (1 / 2 : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h2
    have b : (7578 / 10000 : ℝ) ≤ (1 / 2 : ℝ) ^ (((2 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) :=
      le_rpow_natdiv (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have e : (((2 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) = 2 / 5 := by norm_num
    rw [e] at b
    linarith
  · have a : (1 / 2 : ℝ) ^ α ≤ (1 / 2 : ℝ) ^ (39 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h1
    have b : (1 / 2 : ℝ) ^ (39 / 100 : ℝ) ≤ 7632 / 10000 := rpow39_le (by norm_num) (by norm_num) (by norm_num)
    linarith

/-- `0 < b(α) ≤ 1` for `39/100 ≤ α ≤ 2/5`. -/
theorem bfun_bounds {α : ℝ} (h1 : 39 / 100 ≤ α) (h2 : α ≤ 2 / 5) : 0 < bfun α ∧ bfun α ≤ 1 := by
  obtain ⟨hx1, hx2⟩ := half_rpow_bounds h1 h2
  rw [bfun_eq]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hx2) (sub_nonneg.2 hx1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hx1) (by linarith : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ α + 7578 / 10000)]

/-- `R(x₀) − R(x) = (x − x₀)(31 + 18(x + x₀) − 33(x² + x x₀ + x₀²))/5`, and the bracket is positive for
`x, x₀ ∈ [0.7578, 0.7632]`. -/
theorem R_bracket_pos {x y : ℝ} (hx1 : 7578 / 10000 ≤ x) (hx2 : x ≤ 7632 / 10000) (hy1 : 7578 / 10000 ≤ y)
    (hy2 : y ≤ 7632 / 10000) : 0 < 31 + 18 * (x + y) - 33 * (x ^ 2 + x * y + y ^ 2) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hx2) (sub_nonneg.2 hx1), mul_nonneg (sub_nonneg.2 hy2) (sub_nonneg.2 hy1),
    mul_nonneg (sub_nonneg.2 hx2) (sub_nonneg.2 hy1)]

/-- `b(α)^{1/α}` is strictly increasing on `[39/100, 2/5]`. -/
theorem bpow_lt {α β : ℝ} (h1 : 39 / 100 ≤ α) (hαβ : α < β) (h2 : β ≤ 2 / 5) :
    bfun α ^ (1 / α) < bfun β ^ (1 / β) := by
  obtain ⟨hxa1, hxa2⟩ := half_rpow_bounds h1 (by linarith)
  obtain ⟨hxb1, hxb2⟩ := half_rpow_bounds (by linarith) h2
  have hlt : (1 / 2 : ℝ) ^ β < (1 / 2 : ℝ) ^ α := Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hαβ
  rw [bfun_eq, bfun_eq]
  set xa := (1 / 2 : ℝ) ^ α
  set xb := (1 / 2 : ℝ) ^ β
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  refine rpow_lt_rpow_base_exp ?_ ?_ ?_ (one_div_pos.mpr hβ0) (one_div_le_one_div_of_le hα0 hαβ.le)
  · nlinarith [mul_nonneg (sub_nonneg.2 hxa2) (sub_nonneg.2 hxa1)]
  · nlinarith [mul_pos (by linarith : (0 : ℝ) < xa - xb) (by linarith : (0 : ℝ) < 11 * (xa + xb) + 1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hxb1) (by linarith : (0 : ℝ) ≤ xb + 7578 / 10000)]

/-- `v_lo(α) ≤ 1/4`. -/
theorem vlo_le (α : ℝ) (h : 0 ≤ bfun α) : vlo α ≤ 1 / 4 := by
  unfold vlo
  have := Real.rpow_nonneg h (1 / α)
  linarith

/-- `L` is nonincreasing on `[39/100, 2/5]`. -/
theorem Lfun_anti {α β : ℝ} (h1 : 39 / 100 ≤ α) (hαβ : α < β) (h2 : β ≤ 2 / 5) : Lfun β ≤ Lfun α := by
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have hb : vlo β < vlo α := by
    unfold vlo
    linarith [bpow_lt h1 hαβ h2]
  have hbβ : 0 ≤ bfun β := (bfun_bounds (by linarith) h2).1.le
  have hmb : max 0 (vlo β) ≤ max 0 (vlo α) := max_le_max le_rfl hb.le
  have hma1 : max 0 (vlo β) ≤ 1 := max_le (by norm_num) (by linarith [vlo_le β hbβ])
  unfold Lfun
  rcases (le_max_left 0 (vlo β)).lt_or_eq with hpos | hzero
  · calc max 0 (vlo β) ^ β ≤ max 0 (vlo β) ^ α := Real.rpow_le_rpow_of_exponent_ge hpos hma1 hαβ.le
      _ ≤ max 0 (vlo α) ^ α := Real.rpow_le_rpow hpos.le hmb hα0.le
  · rw [← hzero, Real.zero_rpow hβ0.ne']
    exact Real.rpow_nonneg (le_max_left _ _) _

/-- `R` is strictly increasing on `[39/100, 2/5]`. -/
theorem Rfun_lt {α β : ℝ} (h1 : 39 / 100 ≤ α) (hαβ : α < β) (h2 : β ≤ 2 / 5) : Rfun α < Rfun β := by
  obtain ⟨hxa1, hxa2⟩ := half_rpow_bounds h1 (by linarith)
  obtain ⟨hxb1, hxb2⟩ := half_rpow_bounds (by linarith) h2
  have hlt : (1 / 2 : ℝ) ^ β < (1 / 2 : ℝ) ^ α := Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hαβ
  rw [Rfun_eq, Rfun_eq]
  set xa := (1 / 2 : ℝ) ^ α
  set xb := (1 / 2 : ℝ) ^ β
  have hq : 31 + 18 * (xa + xb) - 33 * (xa ^ 2 + xa * xb + xb ^ 2) > 0 := R_bracket_pos hxa1 hxa2 hxb1 hxb2
  have key : (20 - 31 * xb - 18 * xb ^ 2 + 33 * xb ^ 3) - (20 - 31 * xa - 18 * xa ^ 2 + 33 * xa ^ 3) =
      (xa - xb) * (31 + 18 * (xa + xb) - 33 * (xa ^ 2 + xa * xb + xb ^ 2)) := by ring
  have : 0 < (xa - xb) * (31 + 18 * (xa + xb) - 33 * (xa ^ 2 + xa * xb + xb ^ 2)) :=
    mul_pos (by linarith) hq
  linarith

/-- **`L − R` is strictly decreasing** on `[39/100, 2/5]`. -/
theorem LR_anti {α β : ℝ} (h1 : 39 / 100 ≤ α) (hαβ : α < β) (h2 : β ≤ 2 / 5) :
    Lfun β - Rfun β < Lfun α - Rfun α := by
  have := Lfun_anti h1 hαβ h2
  have := Rfun_lt h1 hαβ h2
  linarith

/-- `L > R` at `α = 39/100`. -/
theorem LR_39 : Rfun (39 / 100) < Lfun (39 / 100) := by
  obtain ⟨hx1, hx2⟩ := half_rpow_bounds (le_refl (39 / 100 : ℝ)) (by norm_num)
  have hxlo : (7631 / 10000 : ℝ) ≤ (1 / 2 : ℝ) ^ (39 / 100 : ℝ) :=
    le_rpow39 (by norm_num) (by norm_num) (by norm_num)
  -- `R ≤ 0.1053`
  have hR : Rfun (39 / 100) ≤ 1053 / 10000 := by
    rw [Rfun_eq]
    set x := (1 / 2 : ℝ) ^ (39 / 100 : ℝ)
    have key : 20 - 31 * x - 18 * x ^ 2 + 33 * x ^ 3 = (20 - 31 * (7631 / 10000) - 18 * (7631 / 10000) ^ 2 +
        33 * (7631 / 10000) ^ 3) - (x - 7631 / 10000) * (31 + 18 * (x + 7631 / 10000) -
        33 * (x ^ 2 + x * (7631 / 10000) + (7631 / 10000) ^ 2)) := by ring
    have hbr := R_bracket_pos hx1 hx2 (by norm_num : (7578 / 10000 : ℝ) ≤ 7631 / 10000) (by norm_num)
    have hprod := mul_nonneg (sub_nonneg.2 hxlo) hbr.le
    rw [key]
    linarith
  -- `b ≤ 0.5663`, so `b^{100/39} ≤ 0.2328` and `v_lo ≥ 0.0172`
  have hb0 : 0 ≤ bfun (39 / 100) := (bfun_bounds le_rfl (by norm_num)).1.le
  have hb : bfun (39 / 100) ≤ 5663 / 10000 := by
    rw [bfun_eq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (39 / 100 : ℝ) - 7631 / 10000)
      (by linarith : (0 : ℝ) ≤ 11 * (1 / 2 : ℝ) ^ (39 / 100 : ℝ) + 11 * (7631 / 10000) + 1)]
  have hbp : bfun (39 / 100) ^ (1 / (39 / 100) : ℝ) ≤ 2328 / 10000 :=
    calc bfun (39 / 100) ^ (1 / (39 / 100) : ℝ) ≤ (5663 / 10000 : ℝ) ^ (1 / (39 / 100) : ℝ) :=
          Real.rpow_le_rpow hb0 hb (by norm_num)
      _ ≤ 2328 / 10000 := rpow10039_le (by norm_num) (by norm_num) (by norm_num)
  have hv : (172 / 10000 : ℝ) ≤ vlo (39 / 100) := by unfold vlo; linarith
  have hL : (205 / 1000 : ℝ) ≤ Lfun (39 / 100) := by
    unfold Lfun
    calc (205 / 1000 : ℝ) ≤ (172 / 10000 : ℝ) ^ (39 / 100 : ℝ) := le_rpow39 (by norm_num) (by norm_num) (by norm_num)
      _ ≤ (max 0 (vlo (39 / 100))) ^ (39 / 100 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (le_trans hv (le_max_right _ _)) (by norm_num)
  linarith

/-- `L < R` at `α = 395/1000`. -/
theorem LR_395 : Lfun (395 / 1000) < Rfun (395 / 1000) := by
  obtain ⟨hx1, hx2⟩ := half_rpow_bounds (by norm_num : (39 / 100 : ℝ) ≤ 395 / 1000) (by norm_num)
  have hxhi : (1 / 2 : ℝ) ^ (395 / 1000 : ℝ) ≤ 7605 / 10000 :=
    rpow395_le (by norm_num) (by norm_num) (by norm_num)
  -- `R ≥ 0.1057`
  have hR : 1057 / 10000 ≤ Rfun (395 / 1000) := by
    rw [Rfun_eq]
    set x := (1 / 2 : ℝ) ^ (395 / 1000 : ℝ)
    have key : 20 - 31 * x - 18 * x ^ 2 + 33 * x ^ 3 = (20 - 31 * (7605 / 10000) - 18 * (7605 / 10000) ^ 2 +
        33 * (7605 / 10000) ^ 3) + (7605 / 10000 - x) * (31 + 18 * (7605 / 10000 + x) -
        33 * ((7605 / 10000) ^ 2 + (7605 / 10000) * x + x ^ 2)) := by ring
    have hbr := R_bracket_pos (by norm_num : (7578 / 10000 : ℝ) ≤ 7605 / 10000) (by norm_num) hx1 hx2
    have hprod := mul_nonneg (sub_nonneg.2 hxhi) hbr.le
    rw [key]
    linarith
  -- `b ≥ 0.5755`, so `b^{200/79} ≥ 0.2468` and `v_lo ≤ 0.0032`
  have hb : 5755 / 10000 ≤ bfun (395 / 1000) := by
    rw [bfun_eq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 7605 / 10000 - (1 / 2 : ℝ) ^ (395 / 1000 : ℝ))
      (by linarith : (0 : ℝ) ≤ 11 * (1 / 2 : ℝ) ^ (395 / 1000 : ℝ) + 11 * (7605 / 10000) + 1)]
  have hbp : (2468 / 10000 : ℝ) ≤ bfun (395 / 1000) ^ (1 / (395 / 1000) : ℝ) :=
    calc (2468 / 10000 : ℝ) ≤ (5755 / 10000 : ℝ) ^ (1 / (395 / 1000) : ℝ) :=
          le_rpow200_79 (by norm_num) (by norm_num) (by norm_num)
      _ ≤ bfun (395 / 1000) ^ (1 / (395 / 1000) : ℝ) := Real.rpow_le_rpow (by norm_num) hb (by norm_num)
  have hv : vlo (395 / 1000) ≤ 32 / 10000 := by unfold vlo; linarith
  have hL : Lfun (395 / 1000) ≤ 1035 / 10000 := by
    unfold Lfun
    calc (max 0 (vlo (395 / 1000))) ^ (395 / 1000 : ℝ) ≤ (32 / 10000 : ℝ) ^ (395 / 1000 : ℝ) :=
          Real.rpow_le_rpow (le_max_left _ _) (max_le (by norm_num) hv) (by norm_num)
      _ ≤ 1035 / 10000 := rpow395_le (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- `L − R` is continuous on `[39/100, 395/1000]`. -/
theorem LR_continuousOn : ContinuousOn (fun α => Lfun α - Rfun α) (Set.Icc (39 / 100 : ℝ) (395 / 1000)) := by
  have hpos : ∀ α ∈ Set.Icc (39 / 100 : ℝ) (395 / 1000), 0 < α := fun α hα => by
    simp only [Set.mem_Icc] at hα
    linarith
  have hy : ContinuousOn (fun α : ℝ => (1 / 2 : ℝ) ^ α) (Set.Icc (39 / 100 : ℝ) (395 / 1000)) :=
    (continuous_const.rpow continuous_id (fun _ => Or.inl (by norm_num))).continuousOn
  have hinv : ContinuousOn (fun α : ℝ => 1 / α) (Set.Icc (39 / 100 : ℝ) (395 / 1000)) :=
    continuousOn_const.div continuousOn_id (fun α hα => (hpos α hα).ne')
  have hb : ContinuousOn bfun (Set.Icc (39 / 100 : ℝ) (395 / 1000)) := by
    refine ContinuousOn.congr ?_ (fun α _ => bfun_eq α)
    exact ((continuousOn_const.sub hy).sub (continuousOn_const.mul (hy.pow 2))).div_const 5
  have hv : ContinuousOn vlo (Set.Icc (39 / 100 : ℝ) (395 / 1000)) := by
    have : ContinuousOn (fun α => bfun α ^ (1 / α)) (Set.Icc (39 / 100 : ℝ) (395 / 1000)) :=
      hb.rpow hinv (fun α hα => Or.inr (one_div_pos.mpr (hpos α hα)))
    exact continuousOn_const.sub this
  have hL : ContinuousOn Lfun (Set.Icc (39 / 100 : ℝ) (395 / 1000)) :=
    (continuousOn_const.sup hv).rpow continuousOn_id (fun α hα => Or.inr (hpos α hα))
  have hR : ContinuousOn Rfun (Set.Icc (39 / 100 : ℝ) (395 / 1000)) := by
    refine ContinuousOn.congr ?_ (fun α _ => Rfun_eq α)
    exact (((continuousOn_const.sub (continuousOn_const.mul hy)).sub (continuousOn_const.mul (hy.pow 2))).add
      (continuousOn_const.mul (hy.pow 3))).div_const 5
  exact hL.sub hR

/-- **`L = R` has a root `α₂*` in `(39/100, 395/1000)`.** -/
theorem alpha2_exists : ∃ a : ℝ, 39 / 100 < a ∧ a < 395 / 1000 ∧ Lfun a = Rfun a := by
  have h1 := LR_39
  have h2 := LR_395
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' (by norm_num : (39 / 100 : ℝ) ≤ 395 / 1000) LR_continuousOn
    (show (0 : ℝ) ∈ Set.Icc (Lfun (395 / 1000) - Rfun (395 / 1000)) (Lfun (39 / 100) - Rfun (39 / 100)) from
      ⟨by linarith, by linarith⟩)
  have hfc0 : Lfun c - Rfun c = 0 := hfc
  have hfc' : Lfun c = Rfun c := by linarith
  refine ⟨c, ?_, ?_, hfc'⟩
  · rcases hc.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hfc'; linarith
  · rcases hc.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hfc'; linarith

/-- `α₂*`: the root of `L = R` in `(39/100, 395/1000)`. -/
noncomputable def alpha2 : ℝ := Classical.choose alpha2_exists

/-- **`α₂*`**: `39/100 < α₂* < 395/1000`, `L(α₂*) = R(α₂*)`, it is the only root of `L = R` in
`[39/100, 395/1000]`, and `L > R` on `[39/100, α₂*)`. -/
theorem alpha2_spec :
    39 / 100 < alpha2 ∧ alpha2 < 395 / 1000 ∧ Lfun alpha2 = Rfun alpha2 ∧
      (∀ a ∈ Set.Icc (39 / 100 : ℝ) (395 / 1000), Lfun a = Rfun a → a = alpha2) ∧
      (∀ a, 39 / 100 ≤ a → a < alpha2 → Rfun a < Lfun a) := by
  obtain ⟨h1, h2, h3⟩ : 39 / 100 < alpha2 ∧ alpha2 < 395 / 1000 ∧ Lfun alpha2 = Rfun alpha2 :=
    Classical.choose_spec alpha2_exists
  refine ⟨h1, h2, h3, fun a ha hroot => ?_, fun a ha hlt => ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := LR_anti ha.1 h (by linarith)
      linarith
    · have := LR_anti (by linarith) h (by linarith [ha.2])
      linarith
  · have := LR_anti ha hlt (by linarith)
    linarith

end PaperVIII
