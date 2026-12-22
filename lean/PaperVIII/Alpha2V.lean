import PaperVIII.Roots2B

/-!
# Paper VIII, Theorem 1.2 (2): the root `α_vlo0`, and `L > R` below `α₂*`

Theorem 1.2 (2) defines `α_vlo0` as the unique root in `(log₂(11/10), 1/2)` of `b(α)^{1/α} = 1/4`, i.e. of
`v_lo(α) = 0`, and its proof uses that `L` is strictly decreasing on `(1/3, α_vlo0]` and that `L > R` on
`(1/3, α₂*)`. This module proves:

* `vlo_lt`: `v_lo` is strictly decreasing on `(log₂(11/10), 1/2]` (from `bpow_lt_full`);
* `vlo_third_pos`, `vlo_half_neg`: `v_lo(1/3) > 0` (`b(1/3)³ ≤ 0.0945`) and `v_lo(1/2) < 0` (`b(1/2)² ≥ 9/16`);
* `alphaVlo0_spec`: **`α_vlo0` (`alphaVlo0`) is the unique root of `v_lo(α) = 0` in `(log₂(11/10), 1/2)`**, and it lies
  in `(1/3, 1/2)` (intermediate value theorem on `[1/3, 1/2]`);
* `alpha2_lt_alphaVlo0`: `α₂* < α_vlo0`;
* `Lfun_lt_of_lt`: `L` is strictly decreasing on `(1/3, α_vlo0]`;
* `LR_gt_of_lt`: `L(α) > R(α)` for every `1/3 < α < α₂*`.
-/

namespace PaperVIII

/-- `v_lo` is strictly decreasing on `(log₂(11/10), 1/2]`. -/
theorem vlo_lt {α β : ℝ} (h1 : Real.logb 2 (11 / 10) < α) (hαβ : α < β) (h2 : β ≤ 1 / 2) : vlo β < vlo α := by
  unfold vlo
  linarith [bpow_lt_full h1 hαβ h2]

/-- `log₂(11/10) < 1/3`. -/
theorem logb_1110_lt_third : Real.logb 2 (11 / 10) < 1 / 3 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  have b : (6 / 5 : ℝ) ≤ (2 : ℝ) ^ (((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) :=
    le_rpow_natdiv (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : (((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = 1 / 3 := by norm_num
  rw [e] at b
  linarith

/-- `v_lo(1/3) > 0`: with `x = 2^{−1/3} ≥ 0.7937`, `b(1/3) ≤ 0.4554` and `b(1/3)³ < 1/4`. -/
theorem vlo_third_pos : 0 < vlo (1 / 3) := by
  have hx : (7937 / 10000 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 3 : ℝ) := by
    have b : (7937 / 10000 : ℝ) ≤ (1 / 2 : ℝ) ^ (((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) :=
      le_rpow_natdiv (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have e : (((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = 1 / 3 := by norm_num
    rwa [e] at b
  have hb0 : 0 ≤ bfun (1 / 3) := (bfun_bounds_wide (le_refl _) (by norm_num)).1.le
  have hb : bfun (1 / 3) ≤ 4554 / 10000 := by
    rw [bfun_eq]
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (by linarith : (0 : ℝ) ≤ 11 * (1 / 2 : ℝ) ^ (1 / 3 : ℝ) +
      11 * (7937 / 10000) + 1)]
  have e3 : (1 / (1 / 3 : ℝ)) = ((3 : ℕ) : ℝ) := by norm_num
  have h3 : bfun (1 / 3) ^ 3 ≤ (4554 / 10000 : ℝ) ^ 3 := pow_le_pow_left₀ hb0 hb 3
  unfold vlo
  rw [e3, Real.rpow_natCast]
  linarith [h3, (by norm_num : (4554 / 10000 : ℝ) ^ 3 < 1 / 4)]

/-- `v_lo(1/2) < 0`: with `x = 2^{−1/2} ≤ 0.7072`, `b(1/2) ≥ 3/4` and `b(1/2)² > 1/4`. -/
theorem vlo_half_neg : vlo (1 / 2) < 0 := by
  have hx : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ 7072 / 10000 := by
    have b : (1 / 2 : ℝ) ^ (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) ≤ 7072 / 10000 :=
      rpow_natdiv_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have e : (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
    rwa [e] at b
  have hx0 : 0 < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hb : 3 / 4 ≤ bfun (1 / 2) := by
    rw [bfun_eq]
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (by linarith : (0 : ℝ) ≤ 11 * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) +
      11 * (7072 / 10000) + 1)]
  have e2 : (1 / (1 / 2 : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
  unfold vlo
  rw [e2, Real.rpow_natCast]
  nlinarith

/-- `v_lo` is continuous on `[1/3, 1/2]`. -/
theorem vlo_continuousOn : ContinuousOn vlo (Set.Icc (1 / 3 : ℝ) (1 / 2)) := by
  have hpos : ∀ α ∈ Set.Icc (1 / 3 : ℝ) (1 / 2), 0 < α := fun α hα => by
    simp only [Set.mem_Icc] at hα
    linarith
  have hy : ContinuousOn (fun α : ℝ => (1 / 2 : ℝ) ^ α) (Set.Icc (1 / 3 : ℝ) (1 / 2)) :=
    (continuous_const.rpow continuous_id (fun _ => Or.inl (by norm_num))).continuousOn
  have hinv : ContinuousOn (fun α : ℝ => 1 / α) (Set.Icc (1 / 3 : ℝ) (1 / 2)) :=
    continuousOn_const.div continuousOn_id (fun α hα => (hpos α hα).ne')
  have hb : ContinuousOn bfun (Set.Icc (1 / 3 : ℝ) (1 / 2)) := by
    refine ContinuousOn.congr ?_ (fun α _ => bfun_eq α)
    exact ((continuousOn_const.sub hy).sub (continuousOn_const.mul (hy.pow 2))).div_const 5
  have : ContinuousOn (fun α => bfun α ^ (1 / α)) (Set.Icc (1 / 3 : ℝ) (1 / 2)) :=
    hb.rpow hinv (fun α hα => Or.inr (one_div_pos.mpr (hpos α hα)))
  exact continuousOn_const.sub this

/-- `v_lo(α) = 0` has a root in `(1/3, 1/2)`. -/
theorem alphaVlo0_exists : ∃ a : ℝ, 1 / 3 < a ∧ a < 1 / 2 ∧ vlo a = 0 := by
  have h1 := vlo_third_pos
  have h2 := vlo_half_neg
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2) vlo_continuousOn
    (show (0 : ℝ) ∈ Set.Icc (vlo (1 / 2)) (vlo (1 / 3)) from ⟨h2.le, h1.le⟩)
  refine ⟨c, ?_, ?_, hfc⟩
  · rcases hc.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hfc; linarith
  · rcases hc.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hfc; linarith

/-- `α_vlo0`: the root of `v_lo(α) = 0` given by `alphaVlo0_exists`. -/
noncomputable def alphaVlo0 : ℝ := Classical.choose alphaVlo0_exists

/-- **`α_vlo0`** (Theorem 1.2 (2)): `v_lo(α_vlo0) = 0`, `1/3 < α_vlo0 < 1/2`, and `α_vlo0` is the only root of
`v_lo(α) = 0`, i.e. of `b(α)^{1/α} = 1/4`, in `(log₂(11/10), 1/2)`. -/
theorem alphaVlo0_spec :
    1 / 3 < alphaVlo0 ∧ alphaVlo0 < 1 / 2 ∧ vlo alphaVlo0 = 0 ∧
      (∀ a, Real.logb 2 (11 / 10) < a → a < 1 / 2 → vlo a = 0 → a = alphaVlo0) := by
  obtain ⟨h1, h2, h3⟩ : 1 / 3 < alphaVlo0 ∧ alphaVlo0 < 1 / 2 ∧ vlo alphaVlo0 = 0 :=
    Classical.choose_spec alphaVlo0_exists
  have hlo : Real.logb 2 (11 / 10) < alphaVlo0 := lt_trans logb_1110_lt_third h1
  refine ⟨h1, h2, h3, fun a ha ha' hva => ?_⟩
  rcases lt_trichotomy a alphaVlo0 with h | h | h
  · have := vlo_lt ha h h2.le
    linarith
  · exact h
  · have := vlo_lt hlo h ha'.le
    linarith

/-- **`α₂* < α_vlo0`**. -/
theorem alpha2_lt_alphaVlo0 : alpha2 < alphaVlo0 := by
  obtain ⟨ha1, ha2, -, -, -⟩ := alpha2_spec
  obtain ⟨h1, h2, h3, -⟩ := alphaVlo0_spec
  have hv := vlo_alpha2_pos
  by_contra hle
  rcases (not_lt.mp hle).lt_or_eq with h | h
  · have := vlo_lt (lt_trans logb_1110_lt_third h1) h (by linarith)
    linarith
  · rw [h] at h3
    linarith

/-- **`L` is strictly decreasing on `(1/3, α_vlo0]`**. -/
theorem Lfun_lt_of_lt {α β : ℝ} (h1 : 1 / 3 < α) (hαβ : α < β) (h2 : β ≤ alphaVlo0) : Lfun β < Lfun α := by
  obtain ⟨hv1, hv2, hv3, -⟩ := alphaVlo0_spec
  have hlo : Real.logb 2 (11 / 10) < α := lt_trans logb_1110_lt_third h1
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have hvab : vlo β < vlo α := vlo_lt hlo hαβ (by linarith)
  have hvb0 : 0 ≤ vlo β := by
    rcases h2.lt_or_eq with h | h
    · have := vlo_lt (by linarith) h hv2.le
      linarith
    · rw [h, hv3]
  have hva0 : 0 < vlo α := by linarith
  have hb1 : vlo β ≤ 1 := by
    have := vlo_le β (bfun_bounds_wide (by linarith) (by linarith)).1.le
    linarith
  unfold Lfun
  rw [max_eq_right hvb0, max_eq_right hva0.le]
  rcases hvb0.lt_or_eq with hpos | hzero
  · calc vlo β ^ β ≤ vlo β ^ α := Real.rpow_le_rpow_of_exponent_ge hpos hb1 hαβ.le
      _ < vlo α ^ α := Real.rpow_lt_rpow hpos.le hvab hα0
  · rw [← hzero, Real.zero_rpow hβ0.ne']
    exact Real.rpow_pos_of_pos hva0 α

/-- **`L(α) > R(α)` for every `1/3 < α < α₂*`**. -/
theorem LR_gt_of_lt {α : ℝ} (h1 : 1 / 3 < α) (h2 : α < alpha2) : Rfun α < Lfun α := by
  obtain ⟨-, -, -, -, hLR⟩ := alpha2_spec
  rcases lt_or_ge α (39 / 100) with h | h
  · have hR := Rfun_le_fifth h1.le h.le
    have hL := Lfun_anti_wide h1.le h (by norm_num)
    have := L39_ge
    linarith
  · exact hLR α h h2

end PaperVIII
