import PaperVIII.DecTools
import PaperVIII.Alpha2V

/-!
# Paper VIII, Theorem 1.2 (2): the numerical value `α₂* ≈ 0.394886`

`LR_lo`, `LR_hi` — `R(0.3948855) < L(0.3948855)` and `L(0.3948865) < R(0.3948865)`, by interval bounds at
rational points (`DecTools.lean`). `alpha2_decimal` — **`0.3948855 < α₂* < 0.3948865`**, so `α₂*` rounded
to six decimals is `0.394886`.
-/

namespace PaperVIII

/-- Bounds on `x = (1/2)^a = 2^{−a}` at `a = 0.3948855`. -/
theorem x2_lo_bounds : (380274867725390113 / 500000000000000000) ≤ (1 / 2 : ℝ) ^ (3948855 / 10000000 : ℝ) ∧
    (1 / 2 : ℝ) ^ (3948855 / 10000000 : ℝ) ≤ (760549735600945297 / 1000000000000000000) :=
  ⟨Dec.le_half_rpow (s := (-85535553457437 / 312500000000000)) (by norm_num) (by norm_num)
      (Dec.le_exp_cert (l := (760549735450780226814757 / 1000000000000000000000000)) 1 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num) (by norm_num)),
   Dec.half_rpow_le (s := (-684284427165889 / 2500000000000000)) (by norm_num) (by norm_num)
      (Dec.exp_le_cert (u := (152109947120189059227269 / 200000000000000000000000)) 1 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num))⟩

/-- `R(0.3948855) < L(0.3948855)`. -/
theorem LR_lo : Rfun (3948855 / 10000000 : ℝ) < Lfun (3948855 / 10000000 : ℝ) := by
  have hR : Rfun (3948855 / 10000000 : ℝ) ≤ (52877794406177233 / 500000000000000000) := by
    rw [Rfun_eq]
    obtain ⟨hxl, hxu⟩ := x2_lo_bounds
    set x := (1 / 2 : ℝ) ^ (3948855 / 10000000 : ℝ)
    have hx0 : 0 ≤ x := le_trans (by norm_num) hxl
    have hx2u : x ^ 2 ≤ (578435900322667799 / 1000000000000000000) :=
        le_trans (pow_le_pow_left₀ hx0 hxu 2) (by norm_num)
    have hx2l : (144608975023562947 / 250000000000000000) ≤ x ^ 2 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hxl 2)
    have hx3u : x ^ 3 ≤ (439929271052499743 / 1000000000000000000) :=
        le_trans (pow_le_pow_left₀ hx0 hxu 3) (by norm_num)
    have hx3l : (219964635395958569 / 500000000000000000) ≤ x ^ 3 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hxl 3)
    linarith
  have hv : (1692127180319521 / 500000000000000000) ≤ vlo (3948855 / 10000000 : ℝ) := by
    unfold vlo
    rw [bfun_eq]
    obtain ⟨hxl, hxu⟩ := x2_lo_bounds
    set x := (1 / 2 : ℝ) ^ (3948855 / 10000000 : ℝ)
    have hx0 : 0 ≤ x := le_trans (by norm_num) hxl
    have hx2u : x ^ 2 ≤ (578435900322667799 / 1000000000000000000) :=
        le_trans (pow_le_pow_left₀ hx0 hxu 2) (by norm_num)
    have hx2l : (144608975023562947 / 250000000000000000) ≤ x ^ 2 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hxl 2)
    have hx3u : x ^ 3 ≤ (439929271052499743 / 1000000000000000000) :=
        le_trans (pow_le_pow_left₀ hx0 hxu 3) (by norm_num)
    have hx3l : (219964635395958569 / 500000000000000000) ≤ x ^ 3 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hxl 3)
    have hb2 : (10 - x - 11 * x ^ 2) / 5 ≤ (287665536351245011 / 500000000000000000) := by linarith
    have hb2' : 0 < (10 - x - 11 * x ^ 2) / 5 := by linarith
    have t2 : ((10 - x - 11 * x ^ 2) / 5) ^ (1 / (3948855 / 10000000 : ℝ)) ≤
        (123307872819680479 / 500000000000000000) :=
      le_trans (Real.rpow_le_rpow hb2'.le hb2 (by norm_num))
        (Dec.rpow_le_of_exp (c := (287665536351245011 / 500000000000000000))
            (e := (1 / (3948855 / 10000000 : ℝ))) (ℓ := (-5528096252676659 / 10000000000000000))
            (s := (-13999238393601839 / 10000000000000000)) (by norm_num) (by norm_num)
          (Dec.le_exp_cert (l := (379252907933171095531969 / 500000000000000000000000)) 2 (by norm_num)
              (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num) (by norm_num))
          (by norm_num)
          (Dec.exp_le_cert (u := (704701507220394658724511 / 1000000000000000000000000)) 4 (by norm_num)
              (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num)))
    linarith
  have hL : (26446047220038753 / 250000000000000000) ≤ Lfun (3948855 / 10000000 : ℝ) := by
    unfold Lfun
    exact le_trans
      (Dec.le_rpow_of_exp (c := (1692127180319521 / 500000000000000000)) (e := (3948855 / 10000000 : ℝ))
          (ℓ := (-28443108371952411 / 5000000000000000)) (s := (-5615885535506307 / 2500000000000000))
          (by norm_num) (by norm_num)
        (Dec.exp_le_cert (u := (140159142883651480329573 / 200000000000000000000000)) 16 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num))
        (by norm_num)
        (Dec.le_exp_cert (l := (755183678322378617051133 / 1000000000000000000000000)) 8 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num) (by norm_num)))
      (Real.rpow_le_rpow (by norm_num) (le_trans hv (le_max_right _ _)) (by norm_num))
  linarith

/-- Bounds on `x = (1/2)^a = 2^{−a}` at `a = 0.3948865`. -/
theorem x2_hi_bounds : (152109841655611589 / 200000000000000000) ≤ (1 / 2 : ℝ) ^ (3948865 / 10000000 : ℝ) ∧
    (1 / 2 : ℝ) ^ (3948865 / 10000000 : ℝ) ≤ (760549208428223291 / 1000000000000000000) :=
  ⟨Dec.le_half_rpow (s := (-85535770065931 / 312500000000000)) (by norm_num) (by norm_num)
      (Dec.le_exp_cert (l := (152109841655611589016971 / 200000000000000000000000)) 1 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num) (by norm_num)),
   Dec.half_rpow_le (s := (-2737144640135359 / 10000000000000000)) (by norm_num) (by norm_num)
      (Dec.exp_le_cert (u := (190137302107055822648647 / 250000000000000000000000)) 1 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num))⟩

/-- `L(0.3948865) < R(0.3948865)`. -/
theorem LR_hi : Lfun (3948865 / 10000000 : ℝ) < Rfun (3948865 / 10000000 : ℝ) := by
  have hR : (105755702863547681 / 1000000000000000000) ≤ Rfun (3948865 / 10000000 : ℝ) := by
    rw [Rfun_eq]
    obtain ⟨hxl, hxu⟩ := x2_hi_bounds
    set x := (1 / 2 : ℝ) ^ (3948865 / 10000000 : ℝ)
    have hx0 : 0 ≤ x := le_trans (by norm_num) hxl
    have hx2u : x ^ 2 ≤ (289217549220398517 / 500000000000000000) :=
        le_trans (pow_le_pow_left₀ hx0 hxu 2) (by norm_num)
    have hx2l : (578435098212380763 / 1000000000000000000) ≤ x ^ 2 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hxl 2)
    have hx3u : x ^ 3 ≤ (439928356246249601 / 1000000000000000000) :=
        le_trans (pow_le_pow_left₀ hx0 hxu 3) (by norm_num)
    have hx3l : (1374776112455209 / 3125000000000000) ≤ x ^ 3 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hxl 3)
    linarith
  have hv : vlo (3948865 / 10000000 : ℝ) ≤ (211334450880583 / 62500000000000000) := by
    unfold vlo
    rw [bfun_eq]
    obtain ⟨hxl, hxu⟩ := x2_hi_bounds
    set x := (1 / 2 : ℝ) ^ (3948865 / 10000000 : ℝ)
    have hx0 : 0 ≤ x := le_trans (by norm_num) hxl
    have hx2u : x ^ 2 ≤ (289217549220398517 / 500000000000000000) :=
        le_trans (pow_le_pow_left₀ hx0 hxu 2) (by norm_num)
    have hx2l : (578435098212380763 / 1000000000000000000) ≤ x ^ 2 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hxl 2)
    have hx3u : x ^ 3 ≤ (439928356246249601 / 1000000000000000000) :=
        le_trans (pow_le_pow_left₀ hx0 hxu 3) (by norm_num)
    have hx3l : (1374776112455209 / 3125000000000000) ≤ x ^ 3 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hxl 3)
    have hb2 : (575332941744601867 / 1000000000000000000) ≤ (10 - x - 11 * x ^ 2) / 5 := by linarith
    have t2 : (15413665549119417 / 62500000000000000) ≤
        ((10 - x - 11 * x ^ 2) / 5) ^ (1 / (3948865 / 10000000 : ℝ)) :=
      le_trans
        (Dec.le_rpow_of_exp (c := (575332941744601867 / 1000000000000000000))
            (e := (1 / (3948865 / 10000000 : ℝ))) (ℓ := (-5528063766374183 / 10000000000000000))
            (s := (-6999560337431367 / 5000000000000000)) (by norm_num) (by norm_num)
          (Dec.exp_le_cert (u := (2370334524749409419663 / 3125000000000000000000)) 2 (by norm_num)
              (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num))
          (by norm_num)
          (Dec.le_exp_cert (l := (704703581137768278398199 / 1000000000000000000000000)) 4 (by norm_num)
              (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num) (by norm_num)))
        (Real.rpow_le_rpow (by norm_num) hb2 (by norm_num))
    linarith
  have hL : Lfun (3948865 / 10000000 : ℝ) ≤ (52873871853895207 / 500000000000000000) := by
    unfold Lfun
    exact le_trans (Real.rpow_le_rpow (le_max_left _ _) (max_le (by norm_num) hv) (by norm_num))
      (Dec.rpow_le_of_exp (c := (211334450880583 / 62500000000000000)) (e := (3948865 / 10000000 : ℝ))
          (ℓ := (-568947988188989 / 100000000000000)) (s := (-280837349672489 / 125000000000000))
          (by norm_num) (by norm_num)
        (Dec.le_exp_cert (l := (700758126167740953898567 / 1000000000000000000000000)) 16 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num) (by norm_num))
        (by norm_num)
        (Dec.exp_le_cert (u := (47196946942123841259331 / 62500000000000000000000)) 8 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num)))
  linarith

/-- **`α₂* ≈ 0.394886`** (Theorem 1.2 (2)): `0.3948855 < α₂* < 0.3948865`, so `α₂*` rounds to `0.394886`. -/
theorem alpha2_decimal : (3948855 / 10000000 : ℝ) < alpha2 ∧ alpha2 < (3948865 / 10000000 : ℝ) := by
  obtain ⟨h1, -, h3, -, h5⟩ := alpha2_spec
  constructor
  · by_contra h
    rcases (not_lt.mp h).lt_or_eq with h' | h'
    · have := LR_anti h1.le h' (by norm_num)
      linarith [LR_lo]
    · rw [h'] at h3
      linarith [LR_lo]
  · by_contra h
    rcases (not_lt.mp h).lt_or_eq with h' | h'
    · have := h5 _ (by norm_num) h'
      linarith [LR_hi]
    · rw [← h'] at h3
      linarith [LR_hi]

end PaperVIII
