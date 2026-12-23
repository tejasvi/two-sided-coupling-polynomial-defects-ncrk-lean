import PaperVIII.DecTools
import PaperVIII.Alpha2V

/-!
# Paper VIII, Theorem 1.2 (2): the numerical value `α_vlo0 ≈ 0.396049`

`vlo_lo`, `vlo_hi` — `v_lo(0.3960485) > 0 > v_lo(0.3960495)`, i.e. `b(α)^{1/α}` crosses `1/4` between the two
points, by interval bounds at rational points (`DecTools.lean`). `alphaVlo0_decimal` —
**`0.3960485 < α_vlo0 < 0.3960495`**, so `α_vlo0` rounded to six decimals is `0.396049`.
-/

namespace PaperVIII

/-- Bounds on `x = (1/2)^a = 2^{−a}` at `a = 0.3960485`. -/
theorem xv_lo_bounds : (379968440207968587 / 500000000000000000) ≤ (1 / 2 : ℝ) ^ (3960485 / 10000000 : ℝ) ∧
    (1 / 2 : ℝ) ^ (3960485 / 10000000 : ℝ) ≤ (94992110070802893 / 125000000000000000) :=
  ⟨Dec.le_half_rpow (s := (-85787469135959 / 312500000000000)) (by norm_num) (by norm_num)
      (Dec.le_exp_cert (l := (759936880415937174467447 / 1000000000000000000000000)) 1 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num) (by norm_num)),
   Dec.half_rpow_le (s := (-549039802074089 / 2000000000000000)) (by norm_num) (by norm_num)
      (Dec.exp_le_cert (u := (759936880566423143271003 / 1000000000000000000000000)) 1 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num))⟩

/-- `v_lo(0.3960485) > 0`. -/
theorem vlo_lo : 0 < vlo (3960485 / 10000000 : ℝ) := by
  unfold vlo
  rw [bfun_eq]
  obtain ⟨hxl, hxu⟩ := xv_lo_bounds
  set x := (1 / 2 : ℝ) ^ (3960485 / 10000000 : ℝ)
  have hx0 : 0 ≤ x := le_trans (by norm_num) hxl
  have hx2u : x ^ 2 ≤ (288752031222513037 / 500000000000000000) :=
      le_trans (pow_le_pow_left₀ hx0 hxu 2) (by norm_num)
  have hx2l : (144376015554076599 / 250000000000000000) ≤ x ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hxl 2)
  have hb2 : (10 - x - 11 * x ^ 2) / 5 ≤ (288751843520469247 / 500000000000000000) := by linarith
  have hb2' : 0 < (10 - x - 11 * x ^ 2) / 5 := by linarith
  have t2 : ((10 - x - 11 * x ^ 2) / 5) ^ (1 / (3960485 / 10000000 : ℝ)) ≤
      (249999589798615911 / 1000000000000000000) :=
    le_trans (Real.rpow_le_rpow hb2'.le hb2 (by norm_num))
      (Dec.rpow_le_of_exp (c := (288751843520469247 / 500000000000000000))
          (e := (1 / (3960485 / 10000000 : ℝ))) (ℓ := (-1372601130297739 / 2500000000000000))
          (s := (-13862960019267731 / 10000000000000000)) (by norm_num) (by norm_num)
        (Dec.le_exp_cert (l := (759936633569876011299127 / 1000000000000000000000000)) 2 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num) (by norm_num))
        (by norm_num)
        (Dec.exp_le_cert (u := (141421298226037742043227 / 200000000000000000000000)) 4 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num)))
  linarith

/-- Bounds on `x = (1/2)^a = 2^{−a}` at `a = 0.3960495`. -/
theorem xv_hi_bounds : (151987270733602697 / 200000000000000000) ≤ (1 / 2 : ℝ) ^ (3960495 / 10000000 : ℝ) ∧
    (1 / 2 : ℝ) ^ (3960495 / 10000000 : ℝ) ≤ (75993635381849973 / 100000000000000000) :=
  ⟨Dec.le_half_rpow (s := (-85787685744453 / 312500000000000)) (by norm_num) (by norm_num)
      (Dec.le_exp_cert (l := (379968176834006742577051 / 500000000000000000000000)) 1 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num) (by norm_num)),
   Dec.half_rpow_le (s := (-343150742730281 / 1250000000000000)) (by norm_num) (by norm_num)
      (Dec.exp_le_cert (u := (379968176909249864808473 / 500000000000000000000000)) 1 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num))⟩

/-- `v_lo(0.3960495) < 0`. -/
theorem vlo_hi : vlo (3960495 / 10000000 : ℝ) < 0 := by
  unfold vlo
  rw [bfun_eq]
  obtain ⟨hxl, hxu⟩ := xv_hi_bounds
  set x := (1 / 2 : ℝ) ^ (3960495 / 10000000 : ℝ)
  have hx0 : 0 ≤ x := le_trans (by norm_num) hxl
  have hx2u : x ^ 2 ≤ (57750326185495601 / 100000000000000000) :=
      le_trans (pow_le_pow_left₀ hx0 hxu 2) (by norm_num)
  have hx2l : (72187907703279509 / 125000000000000000) ≤ x ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hxl 2)
  have hb2 : (18047048536106151 / 31250000000000000) ≤ (10 - x - 11 * x ^ 2) / 5 := by linarith
  have t2 : (50000500924039573 / 200000000000000000) ≤
      ((10 - x - 11 * x ^ 2) / 5) ^ (1 / (3960495 / 10000000 : ℝ)) :=
    le_trans
      (Dec.le_rpow_of_exp (c := (18047048536106151 / 31250000000000000)) (e := (1 / (3960495 / 10000000 : ℝ)))
          (ℓ := (-1098074441559839 / 2000000000000000)) (s := (-6931421713446419 / 5000000000000000))
          (by norm_num) (by norm_num)
        (Dec.exp_le_cert (u := (379968930688687790298019 / 500000000000000000000000)) 2 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num))
        (by norm_num)
        (Dec.le_exp_cert (l := (707108552213820119813991 / 1000000000000000000000000)) 4 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num) (by norm_num)))
      (Real.rpow_le_rpow (by norm_num) hb2 (by norm_num))
  linarith

/-- **`α_vlo0 ≈ 0.396049`** (Theorem 1.2 (2)): `0.3960485 < α_vlo0 < 0.3960495`, so `α_vlo0` rounds to
`0.396049`. -/
theorem alphaVlo0_decimal : (3960485 / 10000000 : ℝ) < alphaVlo0 ∧ alphaVlo0 < (3960495 / 10000000 : ℝ) := by
  obtain ⟨h1, h2, h3, -⟩ := alphaVlo0_spec
  have hlo : Real.logb 2 (11 / 10) < alphaVlo0 := lt_trans logb_1110_lt_third h1
  constructor
  · by_contra h
    rcases (not_lt.mp h).lt_or_eq with h' | h'
    · have := vlo_lt hlo h' (by norm_num)
      linarith [vlo_lo]
    · rw [h'] at h3
      linarith [vlo_lo]
  · by_contra h
    rcases (not_lt.mp h).lt_or_eq with h' | h'
    · have := vlo_lt (lt_trans logb_1110_lt_third (by norm_num)) h' h2.le
      linarith [vlo_hi]
    · rw [← h'] at h3
      linarith [vlo_hi]

end PaperVIII
