import PaperVIII.DecTools
import PaperVIII.Roots1

/-!
# Paper VIII, Theorem 1.1: the numerical value `α₁* ≈ 0.354366`

`f1_lo`, `f1_hi` — `f₁(0.3543655) < 1 < f₁(0.3543665)`, by interval bounds at rational points
(`DecTools.lean`). `alpha1_decimal` — **every positive root `α₁` of `f₁(α) = 1` satisfies
`0.3543655 < α₁ < 0.3543665`**, so `α₁*` rounded to six decimals is `0.354366` (the root is unique,
`f1_root`).
-/

namespace PaperVIII

/-- Bounds on `y = 2^a` at `a = 0.3543655`. -/
theorem y1_lo_bounds : (639211602282489057 / 500000000000000000) ≤ (2 : ℝ) ^ (3543655 / 10000000 : ℝ) ∧
    (2 : ℝ) ^ (3543655 / 10000000 : ℝ) ≤ (639211602395746359 / 500000000000000000) :=
  ⟨Dec.le_two_rpow (s := (614068617801499 / 2500000000000000)) (by norm_num) (by norm_num)
      (Dec.le_exp_cert (l := (1278423204564978114822701 / 1000000000000000000000000)) 1 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num) (by norm_num)),
   Dec.two_rpow_le (s := (76758577280557 / 312500000000000)) (by norm_num) (by norm_num)
      (Dec.exp_le_cert (u := (1278423204791492717812583 / 1000000000000000000000000)) 1 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num))⟩

/-- `2 y² − y − 1 ≤ 1` at `y = 2^{0.3543655}` (the monotonicity condition of `f1_lt_of_lt`). -/
theorem f1_cond_lo : 2 * ((2 : ℝ) ^ (3543655 / 10000000 : ℝ)) ^ 2 - (2 : ℝ) ^ (3543655 / 10000000 : ℝ) - 1 ≤
    1 := by
  obtain ⟨hyl, hyu⟩ := y1_lo_bounds
  set y := (2 : ℝ) ^ (3543655 / 10000000 : ℝ)
  have hy0 : 0 ≤ y := le_trans (by norm_num) hyl
  have hy2u : y ^ 2 ≤ (163436589054935093 / 100000000000000000) :=
      le_trans (pow_le_pow_left₀ hy0 hyu 2) (by norm_num)
  have hy2l : (1634365889970187877 / 1000000000000000000) ≤ y ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hyl 2)
  linarith

/-- `f₁(0.3543655) < 1`. -/
theorem f1_lo : f1 (3543655 / 10000000 : ℝ) < 1 := by
  rw [f1_eq]
  obtain ⟨hyl, hyu⟩ := y1_lo_bounds
  set y := (2 : ℝ) ^ (3543655 / 10000000 : ℝ)
  have hy0 : 0 ≤ y := le_trans (by norm_num) hyl
  have hy2u : y ^ 2 ≤ (163436589054935093 / 100000000000000000) :=
      le_trans (pow_le_pow_left₀ hy0 hyu 2) (by norm_num)
  have hy2l : (1634365889970187877 / 1000000000000000000) ≤ y ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hyl 2)
  have hb1 : y - 1 ≤ (139211602395746359 / 500000000000000000) := by linarith
  have hb1' : 0 < y - 1 := by linarith
  have hb2 : 2 * y ^ 2 - y - 1 ≤ (495154288266861873 / 500000000000000000) := by linarith
  have hb2' : 0 < 2 * y ^ 2 - y - 1 := by linarith
  have t1 : (y - 1) ^ (1 / (3543655 / 10000000 : ℝ)) ≤ (13550620630023097 / 500000000000000000) :=
    le_trans (Real.rpow_le_rpow hb1'.le hb1 (by norm_num))
      (Dec.rpow_le_of_exp (c := (139211602395746359 / 500000000000000000))
          (e := (1 / (3543655 / 10000000 : ℝ))) (ℓ := (-12786130034501811 / 10000000000000000))
          (s := (-3608175749191671 / 1000000000000000)) (by norm_num) (by norm_num)
        (Dec.le_exp_cert (l := (726400872285257718930551 / 1000000000000000000000000)) 4 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num) (by norm_num))
        (by norm_num)
        (Dec.exp_le_cert (u := (63697684850349233249159 / 100000000000000000000000)) 8 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num)))
  have t2 : (2 * y ^ 2 - y - 1) ^ (1 / (3543655 / 10000000 : ℝ)) ≤
      (486446072135084023 / 500000000000000000) :=
    le_trans (Real.rpow_le_rpow hb2'.le hb2 (by norm_num))
      (Dec.rpow_le_of_exp (c := (495154288266861873 / 500000000000000000))
          (e := (1 / (3543655 / 10000000 : ℝ))) (ℓ := (-97386909504111 / 10000000000000000))
          (s := (-34352564479369 / 1250000000000000)) (by norm_num) (by norm_num)
        (Dec.le_exp_cert (l := (495154288267357044012081 / 500000000000000000000000)) 1 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num) (by norm_num))
        (by norm_num)
        (Dec.exp_le_cert (u := (972892144270168045961713 / 1000000000000000000000000)) 1 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num)))
  linarith

/-- Bounds on `y = 2^a` at `a = 0.3543665`. -/
theorem y1_hi_bounds : (12784240907007247 / 10000000000000000) ≤ (2 : ℝ) ^ (3543665 / 10000000 : ℝ) ∧
    (2 : ℝ) ^ (3543665 / 10000000 : ℝ) ≤ (12784240909272401 / 10000000000000000) :=
  ⟨Dec.le_two_rpow (s := (2456281402677799 / 10000000000000000)) (by norm_num) (by norm_num)
      (Dec.le_exp_cert (l := (255684818140144940067789 / 200000000000000000000000)) 1 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num) (by norm_num)),
   Dec.two_rpow_le (s := (76758793889051 / 312500000000000)) (by norm_num) (by norm_num)
      (Dec.exp_le_cert (u := (255684818185448019909777 / 200000000000000000000000)) 1 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num))⟩

/-- `1 < f₁(0.3543665)`. -/
theorem f1_hi : 1 < f1 (3543665 / 10000000 : ℝ) := by
  rw [f1_eq]
  obtain ⟨hyl, hyu⟩ := y1_hi_bounds
  set y := (2 : ℝ) ^ (3543665 / 10000000 : ℝ)
  have hy0 : 0 ≤ y := le_trans (by norm_num) hyl
  have hy2u : y ^ 2 ≤ (1634368156263140263 / 1000000000000000000) :=
      le_trans (pow_le_pow_left₀ hy0 hyu 2) (by norm_num)
  have hy2l : (817184077841987387 / 500000000000000000) ≤ y ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hyl 2)
  have hb1 : (2784240907007247 / 10000000000000000) ≤ y - 1 := by linarith
  have hb2 : (123789027555088681 / 125000000000000000) ≤ 2 * y ^ 2 - y - 1 := by linarith
  have t1 : (27101760554367581 / 1000000000000000000) ≤ (y - 1) ^ (1 / (3543665 / 10000000 : ℝ)) :=
    le_trans
      (Dec.le_rpow_of_exp (c := (2784240907007247 / 10000000000000000)) (e := (1 / (3543665 / 10000000 : ℝ)))
          (ℓ := (-51144392863089 / 40000000000000)) (s := (-36081565881008081 / 10000000000000000))
          (by norm_num) (by norm_num)
        (Dec.exp_le_cert (u := (726401450114310244208609 / 1000000000000000000000000)) 4 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num))
        (by norm_num)
        (Dec.le_exp_cert (l := (318489187075864183316129 / 500000000000000000000000)) 8 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num) (by norm_num)))
      (Real.rpow_le_rpow (by norm_num) hb1 (by norm_num))
  have t2 : (121612790222824061 / 125000000000000000) ≤
      (2 * y ^ 2 - y - 1) ^ (1 / (3543665 / 10000000 : ℝ)) :=
    le_trans
      (Dec.le_rpow_of_exp (c := (123789027555088681 / 125000000000000000))
          (e := (1 / (3543665 / 10000000 : ℝ))) (ℓ := (-97350113919509 / 10000000000000000))
          (s := (-274715905480651 / 10000000000000000)) (by norm_num) (by norm_num)
        (Dec.exp_le_cert (u := (990312220439719061583911 / 1000000000000000000000000)) 1 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num))
        (by norm_num)
        (Dec.le_exp_cert (l := (60806395111412030523021 / 62500000000000000000000)) 1 (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [Dec.T16]) (by norm_num) (by norm_num)))
      (Real.rpow_le_rpow (by norm_num) hb2 (by norm_num))
  linarith

/-- **`α₁* ≈ 0.354366`** (Theorem 1.1): every positive root `α₁` of `f₁(α) = 1` satisfies
`0.3543655 < α₁ < 0.3543665`, so `α₁` rounds to `0.354366`. -/
theorem alpha1_decimal {α₁ : ℝ} (h0 : 0 < α₁) (h1 : f1 α₁ = 1) : (3543655 / 10000000 : ℝ) < α₁ ∧
    α₁ < (3543665 / 10000000 : ℝ) := by
  constructor
  · by_contra h
    rcases (not_lt.mp h).lt_or_eq with h' | h'
    · have := f1_lt_of_lt h0 h' f1_cond_lo
      linarith [f1_lo]
    · rw [h'] at h1
      linarith [f1_lo]
  · by_contra h
    rcases (not_lt.mp h).lt_or_eq with h' | h'
    · have := f1_lt_one_of_lt (by norm_num) h' h1
      linarith [f1_hi]
    · rw [← h'] at h1
      linarith [f1_hi]

end PaperVIII
