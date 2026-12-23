import PaperVIII.DecTools
import PaperVIII.Roots2B

/-!
# Paper VIII, Theorem 1.2 (1): the numerical value `α_{2A}* ≈ 0.384359`

`f2A_lo`, `f2A_hi` — `f_{2A}(0.3843585) < 1/4 < f_{2A}(0.3843595)`, by interval bounds at rational points
(`DecTools.lean`). `alpha2A_decimal` — **`0.3843585 < α_{2A}* < 0.3843595`**, so `α_{2A}*`
rounded to six decimals is `0.384359`.
-/

namespace PaperVIII

/-- Bounds on `x = (1/2)^a = 2^{−a}` at `a = 0.3843585`. -/
theorem x2A_lo_bounds : (153223916164455169 / 200000000000000000) ≤ (1 / 2 : ℝ) ^ (3843585 / 10000000 : ℝ) ∧
    (1 / 2 : ℝ) ^ (3843585 / 10000000 : ℝ) ≤ (766119580969508171 / 1000000000000000000) :=
  ⟨Dec.le_half_rpow (s := (-83255315841099 / 312500000000000)) (by norm_num) (by norm_num)
      (Dec.le_exp_cert (l := (3830597904111379227917 / 5000000000000000000000)) 1 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num [Dec.T16]) (by norm_num) (by norm_num)),
   Dec.half_rpow_le (s := (-21313360839947 / 80000000000000)) (by norm_num) (by norm_num)
      (Dec.exp_le_cert (u := (191529895242377042589083 / 250000000000000000000000)) 1 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num))⟩

/-- `f_{2A}(0.3843585) < 1/4`. -/
theorem f2A_lo : f2A (3843585 / 10000000 : ℝ) < 1 / 4 := by
  rw [f2A_eq]
  obtain ⟨hxl, hxu⟩ := x2A_lo_bounds
  set x := (1 / 2 : ℝ) ^ (3843585 / 10000000 : ℝ)
  have hx0 : 0 ≤ x := le_trans (by norm_num) hxl
  have hx2u : x ^ 2 ≤ (586939212344894787 / 1000000000000000000) :=
      le_trans (pow_le_pow_left₀ hx0 hxu 2) (by norm_num)
  have hx2l : (11738784242385993 / 20000000000000000) ≤ x ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hxl 2)
  have hb1 : x * (1 + x) / 5 ≤ (16913234916430037 / 62500000000000000) := by linarith
  have hb1' : 0 < x * (1 + x) / 5 := by linarith
  have hb2 : (10 - x - 11 * x ^ 2) / 5 ≤ (555509817173085601 / 1000000000000000000) := by linarith
  have hb2' : 0 < (10 - x - 11 * x ^ 2) / 5 := by linarith
  have t1 : (x * (1 + x) / 5) ^ (1 / (3843585 / 10000000 : ℝ)) ≤ (33351464887664707 / 1000000000000000000) :=
    le_trans (Real.rpow_le_rpow hb1'.le hb1 (by norm_num))
      (Dec.rpow_le_of_exp (c := (16913234916430037 / 62500000000000000)) (e := (1 / (3843585 / 10000000 : ℝ)))
          (ℓ := (-6535350550749089 / 5000000000000000)) (s := (-34006535829175569 / 10000000000000000))
          (by norm_num) (by norm_num)
        (Dec.le_exp_cert (l := (721251394626485071720783 / 1000000000000000000000000)) 4 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num) (by norm_num))
        (by norm_num)
        (Dec.exp_le_cert (u := (326858187858073770369883 / 500000000000000000000000)) 8 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num)))
  have t2 : ((10 - x - 11 * x ^ 2) / 5) ^ (1 / (3843585 / 10000000 : ℝ)) ≤
      (108324046451273007 / 500000000000000000) :=
    le_trans (Real.rpow_le_rpow hb2'.le hb2 (by norm_num))
      (Dec.rpow_le_of_exp (c := (555509817173085601 / 1000000000000000000))
          (e := (1 / (3843585 / 10000000 : ℝ))) (ℓ := (-5878689973787903 / 10000000000000000))
          (s := (-3823702333750849 / 2500000000000000)) (by norm_num) (by norm_num)
        (Dec.le_exp_cert (l := (372662654814525632788351 / 500000000000000000000000)) 2 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num) (by norm_num))
        (by norm_num)
        (Dec.exp_le_cert (u := (341121208764164292971853 / 500000000000000000000000)) 4 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num)))
  linarith

/-- Bounds on `x = (1/2)^a = 2^{−a}` at `a = 0.3843595`. -/
theorem x2A_hi_bounds : (153223809957766457 / 200000000000000000) ≤ (1 / 2 : ℝ) ^ (3843595 / 10000000 : ℝ) ∧
    (1 / 2 : ℝ) ^ (3843595 / 10000000 : ℝ) ≤ (766119049936064891 / 1000000000000000000) :=
  ⟨Dec.le_half_rpow (s := (-83255532449593 / 312500000000000)) (by norm_num) (by norm_num)
      (Dec.le_exp_cert (l := (76611904978883228513357 / 100000000000000000000000)) 1 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num) (by norm_num)),
   Dec.half_rpow_le (s := (-1332088518232589 / 5000000000000000)) (by norm_num) (by norm_num)
      (Dec.exp_le_cert (u := (95764881242008111364049 / 125000000000000000000000)) 1 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num))⟩

/-- `1/4 < f_{2A}(0.3843595)`. -/
theorem f2A_hi : 1 / 4 < f2A (3843595 / 10000000 : ℝ) := by
  rw [f2A_eq]
  obtain ⟨hxl, hxu⟩ := x2A_hi_bounds
  set x := (1 / 2 : ℝ) ^ (3843595 / 10000000 : ℝ)
  have hx0 : 0 ≤ x := le_trans (by norm_num) hxl
  have hx2u : x ^ 2 ≤ (586938398674938691 / 1000000000000000000) :=
      le_trans (pow_le_pow_left₀ hx0 hxu 2) (by norm_num)
  have hx2l : (586938398449343281 / 1000000000000000000) ≤ x ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hxl 2)
  have hb1 : (270611489647635113 / 1000000000000000000) ≤ x * (1 + x) / 5 := by linarith
  have hb2 : (555511712927921901 / 1000000000000000000) ≤ (10 - x - 11 * x ^ 2) / 5 := by linarith
  have t1 : (16675836854213191 / 500000000000000000) ≤ (x * (1 + x) / 5) ^ (1 / (3843595 / 10000000 : ℝ)) :=
    le_trans
      (Dec.le_rpow_of_exp (c := (270611489647635113 / 1000000000000000000))
          (e := (1 / (3843595 / 10000000 : ℝ))) (ℓ := (-522828441701067 / 400000000000000))
          (s := (-34006473217200759 / 10000000000000000)) (by norm_num) (by norm_num)
        (Dec.exp_le_cert (u := (360625607688495329352777 / 500000000000000000000000)) 4 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num))
        (by norm_num)
        (Dec.le_exp_cert (l := (163429221836815842465787 / 250000000000000000000000)) 8 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num) (by norm_num)))
      (Real.rpow_le_rpow (by norm_num) hb1 (by norm_num))
  have t2 : (846292494499853 / 3906250000000000) ≤
      ((10 - x - 11 * x ^ 2) / 5) ^ (1 / (3843595 / 10000000 : ℝ)) :=
    le_trans
      (Dec.le_rpow_of_exp (c := (555511712927921901 / 1000000000000000000))
          (e := (1 / (3843595 / 10000000 : ℝ))) (ℓ := (-2939327923734743 / 5000000000000000))
          (s := (-15294680754526651 / 10000000000000000)) (by norm_num) (by norm_num)
        (Dec.exp_le_cert (u := (745326581390578311244999 / 1000000000000000000000000)) 2 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num))
        (by norm_num)
        (Dec.le_exp_cert (l := (682244610608235961130291 / 1000000000000000000000000)) 4 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num) (by norm_num)))
      (Real.rpow_le_rpow (by norm_num) hb2 (by norm_num))
  linarith

/-- **`α_{2A}* ≈ 0.384359`** (Theorem 1.2 (1)): `0.3843585 < α_{2A}* < 0.3843595`, so `α_{2A}*` rounds to
`0.384359`. -/
theorem alpha2A_decimal : (3843585 / 10000000 : ℝ) < alpha2A ∧ alpha2A < (3843595 / 10000000 : ℝ) := by
  obtain ⟨h1, -, h3, -, h5⟩ := alpha2A_spec
  have hlo : Real.logb 2 (6 / 5) < alpha2A := lt_trans logb_65_lt_38 h1
  constructor
  · by_contra h
    rcases (not_lt.mp h).lt_or_eq with h' | h'
    · have := f2A_lt_of_lt hlo h' (by norm_num)
      linarith [f2A_lo]
    · rw [h'] at h3
      linarith [f2A_lo]
  · by_contra h
    rcases (not_lt.mp h).lt_or_eq with h' | h'
    · have := h5 _ (lt_trans logb_65_lt_38 (by norm_num)) h'
      linarith [f2A_hi]
    · rw [← h'] at h3
      linarith [f2A_hi]

end PaperVIII
