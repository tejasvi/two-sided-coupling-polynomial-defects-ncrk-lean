import PaperVIII.Alpha2
import PaperVIII.FinalGen

/-!
# Paper VIII, Theorem 1.2 (2): the thresholds for `39/100 ≤ α < α₂*`

For `x = 2^{−α}` the quantities of the induction step have the limits (as `u → 0`) `γ → 1 − x`,
`β_R → 1/4`, `A, B → 1 − x²` and `t_cap → t_eff = (5 − x − 6x²)/5`. The paper's limiting conditions
(`lim_conds`, for `0 < α ≤ 395/1000`; `lim_L` for `39/100 ≤ α < α₂*`) are strict, so (`exists_delta`):

* `exists_pack` — for `39/100 ≤ α < α₂*` there is `ε > 0` such that
  `(β̄, Ā, B̄, t̄, X̄) = (1/4 − ε, 1 − x² + ε, 1 − x² + ε, t_eff + ε, ε)` is a `ContraPack`;
* `thrGen` — there are such constants and `u₀ > 0` such that, for every `0 < u ≤ u₀`, the first three
  conditions of (8) hold and `β_R ≥ β̄`, `A ≤ Ā`, `B ≤ B̄`, `0 ≤ B`, `t_cap ≤ t̄` and `(B̄ + t̄) u ≤ X̄`.
-/

open Filter Topology

namespace PaperVIII

/-- A strict inequality between continuous functions at `0` persists near `0`. -/
theorem exists_delta {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : f 0 < g 0) :
    ∃ δ > 0, ∀ e : ℝ, |e| < δ → f e < g e := by
  have hev := (hf.tendsto 0).eventually_lt (hg.tendsto 0) h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  exact ⟨δ, hδ, fun e he => hball (by rwa [Real.dist_eq, sub_zero])⟩

/-- `L ≤ x^{79/200}` from `L^200 ≤ x^79`. -/
theorem le_rpow395 {x L : ℝ} (hx : 0 ≤ x) (hL : 0 ≤ L) (h : L ^ 200 ≤ x ^ 79) : L ≤ x ^ (395 / 1000 : ℝ) := by
  have e : (395 / 1000 : ℝ) = ((79 : ℕ) : ℝ) / ((200 : ℕ) : ℝ) := by norm_num
  rw [e]; exact le_rpow_natdiv hx hL (by norm_num) h

/-- `x^{200/79} ≤ M` from `x^200 ≤ M^79`. -/
theorem rpow200_79_le {x M : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M) (h : x ^ 200 ≤ M ^ 79) :
    x ^ (1 / (395 / 1000) : ℝ) ≤ M := by
  have e : (1 / (395 / 1000) : ℝ) = ((200 : ℕ) : ℝ) / ((79 : ℕ) : ℝ) := by norm_num
  rw [e]; exact rpow_natdiv_le hx hM (by norm_num) h

/-- `x = 2^{−α} ≥ 0.7604` for `α ≤ 395/1000`. -/
theorem half_rpow_ge_7604 {α : ℝ} (h : α ≤ 395 / 1000) : 7604 / 10000 ≤ (1 / 2 : ℝ) ^ α := by
  have a : (1 / 2 : ℝ) ^ (395 / 1000 : ℝ) ≤ (1 / 2 : ℝ) ^ α :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h
  have b : (7604 / 10000 : ℝ) ≤ (1 / 2 : ℝ) ^ (395 / 1000 : ℝ) := le_rpow395 (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- `(1/4)^α = x²`. -/
theorem quarter_rpow (α : ℝ) : (1 / 4 : ℝ) ^ α = ((1 / 2 : ℝ) ^ α) ^ 2 := by
  rw [sq, ← Real.mul_rpow (by norm_num) (by norm_num)]
  norm_num

/-- `(y/2)^α = y^α x` for `y ≥ 0`. -/
theorem half_mul_rpow {y α : ℝ} (hy : 0 ≤ y) : (y / 2) ^ α = y ^ α * (1 / 2 : ℝ) ^ α := by
  rw [div_eq_mul_one_div, Real.mul_rpow hy (by norm_num)]

/-- **The limiting conditions (L1), (L2), (L4)–(L6)** for `0 < α ≤ 395/1000`, with `x = 2^{−α}` and
`w_min = 1/4 − (1 − x²)^{1/α}`. ((L3), `0 < t_eff < 1 − x²`, is not needed; (L7), `L > R`, is `lim_L`.) -/
theorem lim_conds {α : ℝ} (hα0 : 0 < α) (h : α ≤ 395 / 1000) :
    3 / 2 * (1 - (1 / 2 : ℝ) ^ α) ^ (1 / α) < 1 / 4 ∧
    1 < 2 * (1 / 4 - (1 - (1 / 2 : ℝ) ^ α) ^ (1 / α) / 2) ^ α ∧
    0 < 1 / 4 - (1 - ((1 / 2 : ℝ) ^ α) ^ 2) ^ (1 / α) ∧
    (10 - (1 / 2 : ℝ) ^ α - 11 * ((1 / 2 : ℝ) ^ α) ^ 2) / 5 <
      2 * ((1 / 4 - (1 - ((1 / 2 : ℝ) ^ α) ^ 2) ^ (1 / α)) / 2) ^ α ∧
    (30 - 2 * (1 / 2 : ℝ) ^ α - 32 * ((1 / 2 : ℝ) ^ α) ^ 2) / 5 <
      6 * (1 / 2 : ℝ) ^ α * (1 / 4 - (1 - ((1 / 2 : ℝ) ^ α) ^ 2) ^ (1 / α)) ^ α := by
  have hx := half_rpow_ge_7604 h
  have hx1 : (1 / 2 : ℝ) ^ α < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα0
  have hexp : 1 / (395 / 1000 : ℝ) ≤ 1 / α := one_div_le_one_div_of_le hα0 h
  set x := (1 / 2 : ℝ) ^ α with hxdef
  -- `η = (1 − x)^{1/α} ≤ 0.03`
  have hη : (1 - x) ^ (1 / α) ≤ 3 / 100 :=
    calc (1 - x) ^ (1 / α) ≤ (1 - x) ^ (1 / (395 / 1000) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) hexp
      _ ≤ (2396 / 10000 : ℝ) ^ (1 / (395 / 1000) : ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ ≤ 3 / 100 := rpow200_79_le (by norm_num) (by norm_num) (by norm_num)
  have hη0 : 0 ≤ (1 - x) ^ (1 / α) := Real.rpow_nonneg (by linarith) _
  -- `W = (1 − x²)^{1/α} ≤ 0.1125`
  have hx2 : 1 - x ^ 2 ≤ 4218 / 10000 := by nlinarith
  have hx20 : 0 < 1 - x ^ 2 := by nlinarith
  have hW : (1 - x ^ 2) ^ (1 / α) ≤ 1125 / 10000 :=
    calc (1 - x ^ 2) ^ (1 / α) ≤ (1 - x ^ 2) ^ (1 / (395 / 1000) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hx20 (by linarith) hexp
      _ ≤ (4218 / 10000 : ℝ) ^ (1 / (395 / 1000) : ℝ) := Real.rpow_le_rpow hx20.le hx2 (by norm_num)
      _ ≤ 1125 / 10000 := rpow200_79_le (by norm_num) (by norm_num) (by norm_num)
  have hW0 : 0 ≤ (1 - x ^ 2) ^ (1 / α) := Real.rpow_nonneg hx20.le _
  set W := (1 - x ^ 2) ^ (1 / α) with hWdef
  refine ⟨by linarith, ?_, by linarith, ?_, ?_⟩
  · -- (L2)
    have hb1 : (235 / 1000 : ℝ) ≤ 1 / 4 - (1 - x) ^ (1 / α) / 2 := by linarith
    have hb2 : 1 / 4 - (1 - x) ^ (1 / α) / 2 ≤ 1 := by linarith
    have h55 : (55 / 100 : ℝ) ≤ (1 / 4 - (1 - x) ^ (1 / α) / 2) ^ α :=
      calc (55 / 100 : ℝ) ≤ (235 / 1000 : ℝ) ^ (395 / 1000 : ℝ) := le_rpow395 (by norm_num) (by norm_num) (by norm_num)
        _ ≤ (1 / 4 - (1 - x) ^ (1 / α) / 2) ^ (395 / 1000 : ℝ) := Real.rpow_le_rpow (by norm_num) hb1 (by norm_num)
        _ ≤ (1 / 4 - (1 - x) ^ (1 / α) / 2) ^ α :=
            Real.rpow_le_rpow_of_exponent_ge (by linarith) hb2 h
    linarith
  · -- (L5)
    have hb1 : (6875 / 100000 : ℝ) ≤ (1 / 4 - W) / 2 := by linarith
    have hb2 : (1 / 4 - W) / 2 ≤ 1 := by linarith
    have h347 : (347 / 1000 : ℝ) ≤ ((1 / 4 - W) / 2) ^ α :=
      calc (347 / 1000 : ℝ) ≤ (6875 / 100000 : ℝ) ^ (395 / 1000 : ℝ) :=
            le_rpow395 (by norm_num) (by norm_num) (by norm_num)
        _ ≤ ((1 / 4 - W) / 2) ^ (395 / 1000 : ℝ) := Real.rpow_le_rpow (by norm_num) hb1 (by norm_num)
        _ ≤ ((1 / 4 - W) / 2) ^ α := Real.rpow_le_rpow_of_exponent_ge (by linarith) hb2 h
    have hb : (10 - x - 11 * x ^ 2) / 5 ≤ 5759 / 10000 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hx) (by linarith : (0 : ℝ) ≤ 11 * x + 11 * (7604 / 10000) + 1)]
    linarith
  · -- (L6)
    have hb1 : (1375 / 10000 : ℝ) ≤ 1 / 4 - W := by linarith
    have hb2 : 1 / 4 - W ≤ 1 := by linarith
    have h4566 : (4566 / 10000 : ℝ) ≤ (1 / 4 - W) ^ α :=
      calc (4566 / 10000 : ℝ) ≤ (1375 / 10000 : ℝ) ^ (395 / 1000 : ℝ) :=
            le_rpow395 (by norm_num) (by norm_num) (by norm_num)
        _ ≤ (1 / 4 - W) ^ (395 / 1000 : ℝ) := Real.rpow_le_rpow (by norm_num) hb1 (by norm_num)
        _ ≤ (1 / 4 - W) ^ α := Real.rpow_le_rpow_of_exponent_ge (by linarith) hb2 h
    have hprod : 6 * (7604 / 10000) * (4566 / 10000) ≤ 6 * x * (1 / 4 - W) ^ α := by
      have := mul_le_mul hx h4566 (by norm_num) (by linarith)
      linarith
    have hl : (30 - 2 * x - 32 * x ^ 2) / 5 ≤ (30 - 2 * (7604 / 10000) - 32 * (7604 / 10000) ^ 2) / 5 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hx) (by linarith : (0 : ℝ) ≤ 32 * x + 32 * (7604 / 10000) + 2)]
    have hc : (30 - 2 * (7604 / 10000 : ℝ) - 32 * (7604 / 10000) ^ 2) / 5 < 6 * (7604 / 10000) * (4566 / 10000) := by
      norm_num
    linarith

/-- `R(α) > 0` for `39/100 ≤ α ≤ 2/5`. -/
theorem Rfun_pos {α : ℝ} (h1 : 39 / 100 ≤ α) (h2 : α ≤ 2 / 5) : 0 < Rfun α := by
  obtain ⟨hx1, hx2⟩ := half_rpow_bounds h1 h2
  rw [Rfun_eq]
  set x := (1 / 2 : ℝ) ^ α
  have key : 20 - 31 * x - 18 * x ^ 2 + 33 * x ^ 3 = (20 - 31 * (7632 / 10000) - 18 * (7632 / 10000) ^ 2 +
      33 * (7632 / 10000) ^ 3) + (7632 / 10000 - x) * (31 + 18 * (7632 / 10000 + x) -
      33 * ((7632 / 10000) ^ 2 + (7632 / 10000) * x + x ^ 2)) := by ring
  have hbr := R_bracket_pos (by norm_num : (7578 / 10000 : ℝ) ≤ 7632 / 10000) (by norm_num) hx1 hx2
  have hprod := mul_nonneg (sub_nonneg.2 hx2) hbr.le
  rw [key]
  have hc : (0 : ℝ) < 20 - 31 * (7632 / 10000) - 18 * (7632 / 10000) ^ 2 + 33 * (7632 / 10000) ^ 3 := by norm_num
  linarith

/-- (L7): for `39/100 ≤ α < α₂*`, `v_lo(α) > 0` and `R(α) < v_lo(α)^α`. -/
theorem lim_L {α : ℝ} (h1 : 39 / 100 ≤ α) (h2 : α < alpha2) : 0 < vlo α ∧ Rfun α < vlo α ^ α := by
  obtain ⟨ha1, ha2, -, -, hLR⟩ := alpha2_spec
  have hlt := hLR α h1 h2
  have hR := Rfun_pos h1 (by linarith)
  have hα0 : 0 < α := by linarith
  have hv : 0 < vlo α := by
    by_contra hv
    have h0 : max 0 (vlo α) = 0 := max_eq_left (not_lt.mp hv)
    unfold Lfun at hlt
    rw [h0, Real.zero_rpow hα0.ne'] at hlt
    linarith
  refine ⟨hv, ?_⟩
  unfold Lfun at hlt
  rwa [max_eq_right hv.le] at hlt

/-- **The constants of the contradiction** for `39/100 ≤ α < α₂*`. -/
theorem exists_pack {α : ℝ} (h1 : 39 / 100 ≤ α) (h2 : α < alpha2) :
    ∃ ε : ℝ, 0 < ε ∧ ContraPack α (1 / 4 - ε) (1 - ((1 / 2 : ℝ) ^ α) ^ 2 + ε) (1 - ((1 / 2 : ℝ) ^ α) ^ 2 + ε)
      ((5 - (1 / 2 : ℝ) ^ α - 6 * ((1 / 2 : ℝ) ^ α) ^ 2) / 5 + ε) ε := by
  obtain ⟨ha1, ha2, -, -, -⟩ := alpha2_spec
  have hα0 : 0 < α := by linarith
  have hα395 : α ≤ 395 / 1000 := by linarith
  obtain ⟨L1, L2, L4, L5, L6⟩ := lim_conds hα0 hα395
  obtain ⟨hv, hL⟩ := lim_L h1 h2
  have hq : (0 : ℝ) ≤ 1 / α := (one_div_pos.mpr hα0).le
  have hx1 : (1 / 2 : ℝ) ^ α < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα0
  have hx0 : 0 < (1 / 2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  set x := (1 / 2 : ℝ) ^ α with hxdef
  set te := (5 - x - 6 * x ^ 2) / 5 with htedef
  have hx20 : 0 < 1 - x ^ 2 := by nlinarith
  have hb : 1 - x ^ 2 + te = bfun α := by rw [bfun_eq, htedef]; ring
  have hbpos : 0 < bfun α := (bfun_bounds h1 (by linarith)).1
  have hvlo : vlo α = 1 / 4 - (1 - x ^ 2 + te) ^ (1 / α) := by rw [hb]; rfl
  -- the five conditions, as continuous functions of `ε`
  have c1 := exists_delta (f := fun e : ℝ => 0) (g := fun e => (1 / 4 - e) - ((1 - x ^ 2 + e) + (te + e)) ^ (1 / α))
    continuous_const
    ((continuous_const.sub continuous_id).sub (((continuous_const.add continuous_id).add
      (continuous_const.add continuous_id)).rpow_const (fun _ => Or.inr hq)))
    (by simp only [sub_zero, add_zero]; rw [← hvlo]; exact hv)
  have c2 := exists_delta (f := fun e : ℝ => 3 * e) (g := fun e => (1 / 4 - e) - (1 - x ^ 2 + e) ^ (1 / α))
    (continuous_const.mul continuous_id)
    ((continuous_const.sub continuous_id).sub ((continuous_const.add continuous_id).rpow_const (fun _ => Or.inr hq)))
    (by simp only [mul_zero, sub_zero, add_zero]; exact L4)
  have c3 := exists_delta (f := fun e : ℝ => (1 - x ^ 2 + e) + (te + e))
    (g := fun e => 2 * (((1 / 4 - e) - (1 - x ^ 2 + e) ^ (1 / α) - e) / 2) ^ α)
    ((continuous_const.add continuous_id).add (continuous_const.add continuous_id))
    (continuous_const.mul ((((continuous_const.sub continuous_id).sub ((continuous_const.add
      continuous_id).rpow_const (fun _ => Or.inr hq))).sub continuous_id).div_const 2 |>.rpow_const
      (fun _ => Or.inr hα0.le)))
    (by
      simp only [sub_zero, add_zero]
      have e1 : 1 - x ^ 2 + te = (10 - x - 11 * x ^ 2) / 5 := by rw [htedef]; ring
      rw [e1]; exact L5)
  have c4 := exists_delta (f := fun e : ℝ => 2 * (1 - x ^ 2 + e) + 4 * (1 - x ^ 2 + e) + 2 * (te + e))
    (g := fun e => phiGen α (1 / 4 - e) e ((1 / 4 - e) - ((1 - x ^ 2 + e) + (te + e)) ^ (1 / α)))
    (by fun_prop)
    (by
      unfold phiGen
      have hs : Continuous fun e : ℝ => (1 / 4 - e) - ((1 - x ^ 2 + e) + (te + e)) ^ (1 / α) :=
        (continuous_const.sub continuous_id).sub (((continuous_const.add continuous_id).add (continuous_const.add
          continuous_id)).rpow_const (fun _ => Or.inr hq))
      refine ((continuous_const.mul (hs.rpow_const (fun _ => Or.inr hα0.le))).add
        (continuous_const.mul (((((continuous_const.sub continuous_id).sub continuous_id).sub hs).div_const
          2).rpow_const (fun _ => Or.inr hα0.le)))).add
        (((((continuous_const.sub continuous_id).sub (continuous_const.mul continuous_id)).sub hs).div_const
          2).rpow_const (fun _ => Or.inr hα0.le)))
    (by
      simp only [sub_zero, add_zero]
      unfold phiGen
      simp only [sub_zero, mul_zero]
      have hbe : 1 - x ^ 2 + te = bfun α := hb
      rw [hbe]
      have hy : 1 / 4 - (1 / 4 - bfun α ^ (1 / α)) = bfun α ^ (1 / α) := by ring
      rw [hy, half_mul_rpow (Real.rpow_nonneg hbpos.le _), ← Real.rpow_mul hbpos.le,
        one_div_mul_cancel hα0.ne', Real.rpow_one]
      have hv' : 1 / 4 - bfun α ^ (1 / α) = vlo α := rfl
      rw [hv', bfun_eq, ← hxdef, htedef]
      have hR := Rfun_eq α
      rw [← hxdef] at hR
      rw [hR] at hL
      linarith [hL])
  have c5 := exists_delta (f := fun e : ℝ => 2 * (1 - x ^ 2 + e) + 4 * (1 - x ^ 2 + e) + 2 * (te + e))
    (g := fun e => phiGen α (1 / 4 - e) e ((1 - x ^ 2 + e) ^ (1 / α)))
    (by fun_prop)
    (by
      unfold phiGen
      have hs : Continuous fun e : ℝ => (1 - x ^ 2 + e) ^ (1 / α) :=
        (continuous_const.add continuous_id).rpow_const (fun _ => Or.inr hq)
      refine ((continuous_const.mul (hs.rpow_const (fun _ => Or.inr hα0.le))).add
        (continuous_const.mul (((((continuous_const.sub continuous_id).sub continuous_id).sub hs).div_const
          2).rpow_const (fun _ => Or.inr hα0.le)))).add
        (((((continuous_const.sub continuous_id).sub (continuous_const.mul continuous_id)).sub hs).div_const
          2).rpow_const (fun _ => Or.inr hα0.le)))
    (by
      simp only [sub_zero, add_zero]
      unfold phiGen
      simp only [sub_zero, mul_zero]
      rw [← Real.rpow_mul hx20.le, one_div_mul_cancel hα0.ne', Real.rpow_one,
        half_mul_rpow (by linarith : (0 : ℝ) ≤ 1 / 4 - (1 - x ^ 2) ^ (1 / α))]
      rw [← hxdef]
      rw [htedef]
      nlinarith [L6])
  obtain ⟨δ1, hδ1, h1'⟩ := c1
  obtain ⟨δ2, hδ2, h2'⟩ := c2
  obtain ⟨δ3, hδ3, h3'⟩ := c3
  obtain ⟨δ4, hδ4, h4'⟩ := c4
  obtain ⟨δ5, hδ5, h5'⟩ := c5
  set ε := min (min (min δ1 δ2) (min δ3 δ4)) δ5 / 2 with hεdef
  have hε0 : 0 < ε := by
    rw [hεdef]
    exact div_pos (lt_min (lt_min (lt_min hδ1 hδ2) (lt_min hδ3 hδ4)) hδ5) (by norm_num)
  have hεlt : ∀ δ, 0 < δ → min (min (min δ1 δ2) (min δ3 δ4)) δ5 ≤ δ → |ε| < δ := by
    intro δ hδ hm
    rw [abs_of_pos hε0, hεdef]
    have := lt_min (lt_min (lt_min hδ1 hδ2) (lt_min hδ3 hδ4)) hδ5
    linarith
  have m1 : min (min (min δ1 δ2) (min δ3 δ4)) δ5 ≤ δ1 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have m2 : min (min (min δ1 δ2) (min δ3 δ4)) δ5 ≤ δ2 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have m3 : min (min (min δ1 δ2) (min δ3 δ4)) δ5 ≤ δ3 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have m4 : min (min (min δ1 δ2) (min δ3 δ4)) δ5 ≤ δ4 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have m5 : min (min (min δ1 δ2) (min δ3 δ4)) δ5 ≤ δ5 := min_le_right _ _
  refine ⟨ε, hε0, ⟨hε0.le, by linarith, by nlinarith, (h1' ε (hεlt δ1 hδ1 m1)).le, h2' ε (hεlt δ2 hδ2 m2),
    h3' ε (hεlt δ3 hδ3 m3), h4' ε (hεlt δ4 hδ4 m4), h5' ε (hεlt δ5 hδ5 m5)⟩⟩

/-- The conditions used at a given `u` (the first three conditions of (8) for `tcap_bound`, and the bounds for
`finalGen`). -/
def ThrAt (α βb Ab Bb tb Xb u : ℝ) : Prop :=
  u < 1 / 8 ∧ 3 / 2 * (1 - ((1 - u) / 2) ^ α) ^ (1 / α) ≤ (1 / 4 - 3 / 4 * u) - u ∧
    1 < 2 * ((1 / 4 - 3 / 4 * u) - (1 - ((1 - u) / 2) ^ α) ^ (1 / α) / 2) ^ α ∧
    βb ≤ (1 - 3 * u) / 4 ∧ 1 - ((1 - 2 * u) / 4) ^ α ≤ Ab ∧ 1 - ((1 - 3 * u) / 4) ^ α ≤ Bb ∧
    0 ≤ 1 - ((1 - 3 * u) / 4) ^ α ∧
    (4 + (1 - ((1 - u) / 2) ^ α) - 5 * (1 / 4 - 3 / 4 * u) ^ α - ((1 / 4 - 3 / 4 * u) - u) ^ α) / 5 ≤ tb ∧
    (Bb + tb) * u ≤ Xb

/-- **The thresholds for `39/100 ≤ α < α₂*`**: a `ContraPack` and `u₀ > 0` such that the conditions hold for
every `0 < u ≤ u₀`. -/
theorem thrGen {α : ℝ} (h1 : 39 / 100 ≤ α) (h2 : α < alpha2) :
    ∃ βb Ab Bb tb Xb u₀ : ℝ, 0 < u₀ ∧ ContraPack α βb Ab Bb tb Xb ∧
      ∀ u, 0 < u → u ≤ u₀ → ThrAt α βb Ab Bb tb Xb u := by
  obtain ⟨ε, hε, hP⟩ := exists_pack h1 h2
  obtain ⟨ha1, ha2, -, -, -⟩ := alpha2_spec
  have hα0 : 0 < α := by linarith
  have hα395 : α ≤ 395 / 1000 := by linarith
  obtain ⟨L1, L2, -, -, -⟩ := lim_conds hα0 hα395
  have hq : (0 : ℝ) ≤ 1 / α := (one_div_pos.mpr hα0).le
  have hx14 : (1 / 4 : ℝ) ^ α = ((1 / 2 : ℝ) ^ α) ^ 2 := quarter_rpow α
  have hcpow : ∀ {f : ℝ → ℝ}, Continuous f → Continuous fun u => f u ^ α :=
    fun hf => hf.rpow_const (fun _ => Or.inr hα0.le)
  have hcinv : ∀ {f : ℝ → ℝ}, Continuous f → Continuous fun u => f u ^ (1 / α) :=
    fun hf => hf.rpow_const (fun _ => Or.inr hq)
  have d1 := exists_delta (f := fun u : ℝ => 1 - ((1 - 2 * u) / 4) ^ α)
    (g := fun _ => 1 - ((1 / 2 : ℝ) ^ α) ^ 2 + ε)
    (continuous_const.sub (hcpow ((continuous_const.sub (continuous_const.mul continuous_id)).div_const 4)))
    continuous_const (by simp only [mul_zero, sub_zero]; rw [hx14]; linarith)
  have d2 := exists_delta (f := fun u : ℝ => 1 - ((1 - 3 * u) / 4) ^ α)
    (g := fun _ => 1 - ((1 / 2 : ℝ) ^ α) ^ 2 + ε)
    (continuous_const.sub (hcpow ((continuous_const.sub (continuous_const.mul continuous_id)).div_const 4)))
    continuous_const (by simp only [mul_zero, sub_zero]; rw [hx14]; linarith)
  have d3 := exists_delta
    (f := fun u : ℝ => (4 + (1 - ((1 - u) / 2) ^ α) - 5 * (1 / 4 - 3 / 4 * u) ^ α -
      ((1 / 4 - 3 / 4 * u) - u) ^ α) / 5)
    (g := fun _ => (5 - (1 / 2 : ℝ) ^ α - 6 * ((1 / 2 : ℝ) ^ α) ^ 2) / 5 + ε)
    (((((continuous_const.add (continuous_const.sub (hcpow ((continuous_const.sub continuous_id).div_const
      2)))).sub (continuous_const.mul (hcpow (continuous_const.sub (continuous_const.mul
      continuous_id))))).sub (hcpow ((continuous_const.sub (continuous_const.mul continuous_id)).sub
      continuous_id)))).div_const 5)
    continuous_const
    (by
      simp only [mul_zero, sub_zero]
      rw [hx14]
      linarith)
  have d4 := exists_delta (f := fun u : ℝ => 3 / 2 * (1 - ((1 - u) / 2) ^ α) ^ (1 / α))
    (g := fun u => (1 / 4 - 3 / 4 * u) - u)
    (continuous_const.mul (hcinv (continuous_const.sub (hcpow ((continuous_const.sub continuous_id).div_const 2)))))
    ((continuous_const.sub (continuous_const.mul continuous_id)).sub continuous_id)
    (by simp only [mul_zero, sub_zero]; exact L1)
  have d5 := exists_delta (f := fun _ : ℝ => (1 : ℝ))
    (g := fun u => 2 * ((1 / 4 - 3 / 4 * u) - (1 - ((1 - u) / 2) ^ α) ^ (1 / α) / 2) ^ α)
    continuous_const
    (continuous_const.mul (hcpow ((continuous_const.sub (continuous_const.mul continuous_id)).sub
      ((hcinv (continuous_const.sub (hcpow ((continuous_const.sub continuous_id).div_const 2)))).div_const 2))))
    (by simp only [mul_zero, sub_zero]; exact L2)
  obtain ⟨δ1, hδ1, e1⟩ := d1
  obtain ⟨δ2, hδ2, e2⟩ := d2
  obtain ⟨δ3, hδ3, e3⟩ := d3
  obtain ⟨δ4, hδ4, e4⟩ := d4
  obtain ⟨δ5, hδ5, e5⟩ := d5
  have hBt := hP.hBt
  set δ := min (min (min δ1 δ2) (min δ3 δ4)) δ5 with hδdef
  have hδ : 0 < δ := lt_min (lt_min (lt_min hδ1 hδ2) (lt_min hδ3 hδ4)) hδ5
  have m1 : δ ≤ δ1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have m2 : δ ≤ δ2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have m3 : δ ≤ δ3 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have m4 : δ ≤ δ4 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have m5 : δ ≤ δ5 := min_le_right _ _
  set u₀ := min (min (δ / 2) (1 / 9)) (min (4 * ε / 3)
    (ε / (1 - ((1 / 2 : ℝ) ^ α) ^ 2 + ε + ((5 - (1 / 2 : ℝ) ^ α - 6 * ((1 / 2 : ℝ) ^ α) ^ 2) / 5 + ε)))) with hu₀def
  have hu₀ : 0 < u₀ :=
    lt_min (lt_min (by linarith) (by norm_num)) (lt_min (by linarith) (div_pos hε hBt))
  refine ⟨_, _, _, _, _, u₀, hu₀, hP, fun u hu hle => ?_⟩
  have hu1 : u ≤ δ / 2 := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hu2 : u ≤ 1 / 9 := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hu3 : u ≤ 4 * ε / 3 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu4 : u ≤ ε / (1 - ((1 / 2 : ℝ) ^ α) ^ 2 + ε + ((5 - (1 / 2 : ℝ) ^ α - 6 * ((1 / 2 : ℝ) ^ α) ^ 2) / 5 + ε)) :=
    hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have habs : ∀ δ', δ ≤ δ' → |u| < δ' := fun δ' h => by rw [abs_of_pos hu]; linarith
  refine ⟨by linarith, (e4 u (habs δ4 m4)).le, e5 u (habs δ5 m5), by linarith, (e1 u (habs δ1 m1)).le,
    (e2 u (habs δ2 m2)).le, ?_, (e3 u (habs δ3 m3)).le, ?_⟩
  · have : ((1 - 3 * u) / 4) ^ α ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hα0.le
    linarith
  · rw [le_div_iff₀ hBt] at hu4
    nlinarith [hu4]

end PaperVIII
