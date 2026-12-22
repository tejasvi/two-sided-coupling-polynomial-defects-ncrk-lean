import PaperVIII.Alpha2

/-!
# Paper VIII, Theorem 1.2 (2): `α₂*` is the only root of `L = R` in `(1/3, 1/2]`

The paper defines `α₂*` as the unique root of `L = R` in `(1/3, α_vlo0)`, where `α_vlo0 ≈ 0.396049 < 1/2` is the
zero of `v_lo`. `alpha2_spec` gives uniqueness in `[39/100, 395/1000]`; this module extends it to `(1/3, 1/2]`.

* `half_rpow_wide` — `0.7071 ≤ 2^{−α} ≤ 0.7938` on `[1/3, 1/2]`; `half_rpow_hi` — `2^{−α} ≤ 0.7632` on
  `[39/100, 1/2]`.
* `bpow_lt_wide`, `Lfun_anti_wide` — `b(α)^{1/α}` is strictly increasing and `L` is nonincreasing on `[1/3, 1/2]`.
* `Rfun_lt_wide` — `R` is strictly increasing on `[39/100, 1/2]`.
* `Rfun_le_fifth`, `L39_ge` — `R ≤ 1/5` on `[1/3, 39/100]`, while `L ≥ L(39/100) ≥ 0.205` there.
* `alpha2_unique` — **`α₂*` is the only root of `L = R` in `(1/3, 1/2]`**: there is none in `(1/3, 39/100)`
  (`R ≤ 1/5 < L`) and none in `(395/1000, 1/2]` (`L ≤ L(395/1000) < R(395/1000) < R`).
* `vlo_alpha2_pos` — `v_lo(α₂*) > 0`, so `L(α₂*) = v_lo(α₂*)^{α₂*}` is the paper's left side; since `v_lo` is
  decreasing on `[1/3, 1/2]`, `α₂*` lies below any zero of `v_lo` there (the paper's `α_vlo0`).
-/

namespace PaperVIII

/-- `0.7071 ≤ 2^{−α} = (1/2)^α ≤ 0.7938` for `1/3 ≤ α ≤ 1/2`. -/
theorem half_rpow_wide {α : ℝ} (h1 : 1 / 3 ≤ α) (h2 : α ≤ 1 / 2) :
    7071 / 10000 ≤ (1 / 2 : ℝ) ^ α ∧ (1 / 2 : ℝ) ^ α ≤ 7938 / 10000 := by
  constructor
  · have a : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h2
    have b : (7071 / 10000 : ℝ) ≤ (1 / 2 : ℝ) ^ (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) :=
      le_rpow_natdiv (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have e : (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
    rw [e] at b
    linarith
  · have a : (1 / 2 : ℝ) ^ α ≤ (1 / 2 : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h1
    have b : (1 / 2 : ℝ) ^ (((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) ≤ 7938 / 10000 :=
      rpow_natdiv_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have e : (((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = 1 / 3 := by norm_num
    rw [e] at b
    linarith

/-- `0.7071 ≤ 2^{−α} ≤ 0.7632` for `39/100 ≤ α ≤ 1/2`. -/
theorem half_rpow_hi {α : ℝ} (h1 : 39 / 100 ≤ α) (h2 : α ≤ 1 / 2) :
    7071 / 10000 ≤ (1 / 2 : ℝ) ^ α ∧ (1 / 2 : ℝ) ^ α ≤ 7632 / 10000 := by
  refine ⟨(half_rpow_wide (by linarith) h2).1, ?_⟩
  have a : (1 / 2 : ℝ) ^ α ≤ (1 / 2 : ℝ) ^ (39 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h1
  have b : (1 / 2 : ℝ) ^ (39 / 100 : ℝ) ≤ 7632 / 10000 := rpow39_le (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- `0 < b(α) ≤ 1` for `1/3 ≤ α ≤ 1/2`. -/
theorem bfun_bounds_wide {α : ℝ} (h1 : 1 / 3 ≤ α) (h2 : α ≤ 1 / 2) : 0 < bfun α ∧ bfun α ≤ 1 := by
  obtain ⟨hx1, hx2⟩ := half_rpow_wide h1 h2
  rw [bfun_eq]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hx2) (sub_nonneg.2 hx1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hx1) (by linarith : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ α + 7071 / 10000)]

/-- `b(α)^{1/α}` is strictly increasing on `[1/3, 1/2]`. -/
theorem bpow_lt_wide {α β : ℝ} (h1 : 1 / 3 ≤ α) (hαβ : α < β) (h2 : β ≤ 1 / 2) :
    bfun α ^ (1 / α) < bfun β ^ (1 / β) := by
  obtain ⟨hxa1, hxa2⟩ := half_rpow_wide h1 (by linarith)
  obtain ⟨hxb1, hxb2⟩ := half_rpow_wide (by linarith) h2
  have hlt : (1 / 2 : ℝ) ^ β < (1 / 2 : ℝ) ^ α := Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hαβ
  rw [bfun_eq, bfun_eq]
  set xa := (1 / 2 : ℝ) ^ α
  set xb := (1 / 2 : ℝ) ^ β
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  refine rpow_lt_rpow_base_exp ?_ ?_ ?_ (one_div_pos.mpr hβ0) (one_div_le_one_div_of_le hα0 hαβ.le)
  · nlinarith [mul_nonneg (sub_nonneg.2 hxa2) (sub_nonneg.2 hxa1)]
  · nlinarith [mul_pos (by linarith : (0 : ℝ) < xa - xb) (by linarith : (0 : ℝ) < 11 * (xa + xb) + 1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hxb1) (by linarith : (0 : ℝ) ≤ xb + 7071 / 10000)]

/-- `L` is nonincreasing on `[1/3, 1/2]`. -/
theorem Lfun_anti_wide {α β : ℝ} (h1 : 1 / 3 ≤ α) (hαβ : α < β) (h2 : β ≤ 1 / 2) : Lfun β ≤ Lfun α := by
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have hb : vlo β < vlo α := by
    unfold vlo
    linarith [bpow_lt_wide h1 hαβ h2]
  have hbβ : 0 ≤ bfun β := (bfun_bounds_wide (by linarith) h2).1.le
  have hmb : max 0 (vlo β) ≤ max 0 (vlo α) := max_le_max le_rfl hb.le
  have hma1 : max 0 (vlo β) ≤ 1 := max_le (by norm_num) (by linarith [vlo_le β hbβ])
  unfold Lfun
  rcases (le_max_left 0 (vlo β)).lt_or_eq with hpos | hzero
  · calc max 0 (vlo β) ^ β ≤ max 0 (vlo β) ^ α := Real.rpow_le_rpow_of_exponent_ge hpos hma1 hαβ.le
      _ ≤ max 0 (vlo α) ^ α := Real.rpow_le_rpow hpos.le hmb hα0.le
  · rw [← hzero, Real.zero_rpow hβ0.ne']
    exact Real.rpow_nonneg (le_max_left _ _) _

/-- The bracket of `R_bracket_pos` is positive for `x, y ∈ [0.7071, 0.7632]`. -/
theorem R_bracket_wide {x y : ℝ} (hx1 : 7071 / 10000 ≤ x) (hx2 : x ≤ 7632 / 10000) (hy1 : 7071 / 10000 ≤ y)
    (hy2 : y ≤ 7632 / 10000) : 0 < 31 + 18 * (x + y) - 33 * (x ^ 2 + x * y + y ^ 2) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hx2) (sub_nonneg.2 hx1), mul_nonneg (sub_nonneg.2 hy2) (sub_nonneg.2 hy1),
    mul_nonneg (sub_nonneg.2 hx2) (sub_nonneg.2 hy1)]

/-- `R` is strictly increasing on `[39/100, 1/2]`. -/
theorem Rfun_lt_wide {α β : ℝ} (h1 : 39 / 100 ≤ α) (hαβ : α < β) (h2 : β ≤ 1 / 2) : Rfun α < Rfun β := by
  obtain ⟨hxa1, hxa2⟩ := half_rpow_hi h1 (by linarith)
  obtain ⟨hxb1, hxb2⟩ := half_rpow_hi (by linarith) h2
  have hlt : (1 / 2 : ℝ) ^ β < (1 / 2 : ℝ) ^ α := Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hαβ
  rw [Rfun_eq, Rfun_eq]
  set xa := (1 / 2 : ℝ) ^ α
  set xb := (1 / 2 : ℝ) ^ β
  have hq : 31 + 18 * (xa + xb) - 33 * (xa ^ 2 + xa * xb + xb ^ 2) > 0 := R_bracket_wide hxa1 hxa2 hxb1 hxb2
  have key : (20 - 31 * xb - 18 * xb ^ 2 + 33 * xb ^ 3) - (20 - 31 * xa - 18 * xa ^ 2 + 33 * xa ^ 3) =
      (xa - xb) * (31 + 18 * (xa + xb) - 33 * (xa ^ 2 + xa * xb + xb ^ 2)) := by ring
  have : 0 < (xa - xb) * (31 + 18 * (xa + xb) - 33 * (xa ^ 2 + xa * xb + xb ^ 2)) :=
    mul_pos (by linarith) hq
  linarith

/-- `R ≤ 1/5` on `[1/3, 39/100]`: `20 − 31x − 18x² + 33x³ ≤ 1` for `x ∈ [0.7631, 0.7938]` (the cubic is convex
there, so it lies below its chord). -/
theorem Rfun_le_fifth {α : ℝ} (h1 : 1 / 3 ≤ α) (h2 : α ≤ 39 / 100) : Rfun α ≤ 1 / 5 := by
  have a : (1 / 2 : ℝ) ^ (39 / 100 : ℝ) ≤ (1 / 2 : ℝ) ^ α :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h2
  have b : (7631 / 10000 : ℝ) ≤ (1 / 2 : ℝ) ^ (39 / 100 : ℝ) := le_rpow39 (by norm_num) (by norm_num) (by norm_num)
  have hhi := (half_rpow_wide h1 (by linarith)).2
  rw [Rfun_eq]
  set x := (1 / 2 : ℝ) ^ α
  have hlo : (7631 / 10000 : ℝ) ≤ x := le_trans b a
  nlinarith [mul_nonneg (sub_nonneg.2 hlo) (sub_nonneg.2 hhi),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hlo) (sub_nonneg.2 hhi)) (by linarith : (0 : ℝ) ≤ x)]

/-- `L(39/100) ≥ 0.205` (as in `LR_39`). -/
theorem L39_ge : (205 / 1000 : ℝ) ≤ Lfun (39 / 100) := by
  have hxlo : (7631 / 10000 : ℝ) ≤ (1 / 2 : ℝ) ^ (39 / 100 : ℝ) :=
    le_rpow39 (by norm_num) (by norm_num) (by norm_num)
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
  unfold Lfun
  calc (205 / 1000 : ℝ) ≤ (172 / 10000 : ℝ) ^ (39 / 100 : ℝ) := le_rpow39 (by norm_num) (by norm_num) (by norm_num)
    _ ≤ (max 0 (vlo (39 / 100))) ^ (39 / 100 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (le_trans hv (le_max_right _ _)) (by norm_num)

/-- **`α₂*` is the only root of `L = R` in `(1/3, 1/2]`** (the paper's `(1/3, α_vlo0)` lies inside). -/
theorem alpha2_unique {a : ℝ} (h1 : 1 / 3 < a) (h2 : a ≤ 1 / 2) (hroot : Lfun a = Rfun a) : a = alpha2 := by
  obtain ⟨-, -, -, huniq, -⟩ := alpha2_spec
  rcases lt_or_ge a (39 / 100) with hlo | hlo
  · exfalso
    have hR := Rfun_le_fifth h1.le hlo.le
    have hL := Lfun_anti_wide h1.le hlo (by norm_num)
    have := L39_ge
    linarith
  rcases le_or_gt a (395 / 1000) with hhi | hhi
  · exact huniq a ⟨hlo, hhi⟩ hroot
  · exfalso
    have hL : Lfun a ≤ Lfun (395 / 1000) := Lfun_anti_wide (by norm_num) hhi h2
    have hR : Rfun (395 / 1000) < Rfun a := Rfun_lt_wide (by norm_num) hhi h2
    have := LR_395
    linarith

/-- `v_lo(α₂*) > 0`: otherwise `L(α₂*) = 0 < R(α₂*)`. -/
theorem vlo_alpha2_pos : 0 < vlo alpha2 := by
  obtain ⟨ha1, ha2, hroot, -, -⟩ := alpha2_spec
  have hR : 0 < Rfun alpha2 := by
    obtain ⟨hx1, hx2⟩ := half_rpow_hi ha1.le (by linarith)
    rw [Rfun_eq]
    set x := (1 / 2 : ℝ) ^ alpha2
    have key : 20 - 31 * x - 18 * x ^ 2 + 33 * x ^ 3 = (20 - 31 * (7632 / 10000) - 18 * (7632 / 10000) ^ 2 +
        33 * (7632 / 10000) ^ 3) + (7632 / 10000 - x) * (31 + 18 * (x + 7632 / 10000) -
        33 * (x ^ 2 + x * (7632 / 10000) + (7632 / 10000) ^ 2)) := by ring
    have hbr := R_bracket_wide hx1 hx2 (by norm_num : (7071 / 10000 : ℝ) ≤ 7632 / 10000) le_rfl
    have hprod := mul_nonneg (sub_nonneg.2 hx2) hbr.le
    rw [key]
    linarith
  rcases le_or_gt (vlo alpha2) 0 with hv | hv
  · have hL0 : Lfun alpha2 = 0 := by
      unfold Lfun
      rw [max_eq_left hv, Real.zero_rpow (by linarith : (0 : ℝ) < alpha2).ne']
    linarith
  · exact hv

end PaperVIII
