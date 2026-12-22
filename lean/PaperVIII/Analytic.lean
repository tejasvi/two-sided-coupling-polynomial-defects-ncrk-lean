module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Paper VIII, Theorem 1.1 (2): the real-number part of the induction step

`g(x) = (3/4) x^{1/3}`. `step_contra` is the contradiction in the induction step of Theorem 1.1 (2) at
`r ≥ R₀ + 1 = 129`, stated for an abstract predicate `Rz c n` ("a space with `crk = c` and `ncrk ≥ n`")
satisfying the induction hypothesis `n + g(c) ≤ 2c` for `c < r`, and the numbers produced by the
combinatorial core (`core_numbers`). It follows the paper's Steps 1–3 with `α = 1/3`, `c = 3/4`, and checks
the inequality (1) of the paper, uniformly for `r ≥ 129`, with explicit rational bounds on the cube roots:
`u ≤ 0.02941`, `A ≤ 0.3827`, `B ≤ 0.3892`, `γ ≤ 0.2143`, `β_R ≥ (1 − 3·0.02941)/4`.
-/

@[expose] public section

namespace PaperVIII

/-- The real cube root `x^{1/3}`. -/
noncomputable def cbrt (x : ℝ) : ℝ := x ^ ((1 : ℝ) / 3)

/-- `g(x) = (3/4) x^{1/3}`. -/
noncomputable def gfun (x : ℝ) : ℝ := 3 / 4 * cbrt x

theorem cbrt_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cbrt x := Real.rpow_nonneg hx _

theorem cbrt_pow3 {x : ℝ} (hx : 0 ≤ x) : cbrt x ^ 3 = x := by
  have := Real.rpow_inv_natCast_pow hx (n := 3) (by norm_num)
  simpa [cbrt, one_div] using this

theorem cbrt_of_pow3 {y : ℝ} (hy : 0 ≤ y) : cbrt (y ^ 3) = y := by
  have := Real.pow_rpow_inv_natCast hy (n := 3) (by norm_num)
  simpa [cbrt, one_div] using this

theorem lt_cbrt_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : y < cbrt x ↔ y ^ 3 < x := by
  rw [← pow_lt_pow_iff_left₀ hy (cbrt_nonneg hx) (by norm_num : 3 ≠ 0), cbrt_pow3 hx]

theorem cbrt_lt_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : cbrt x < y ↔ x < y ^ 3 := by
  rw [← pow_lt_pow_iff_left₀ (cbrt_nonneg hx) hy (by norm_num : 3 ≠ 0), cbrt_pow3 hx]

theorem le_cbrt_of_pow3_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y ^ 3 ≤ x) : y ≤ cbrt x := by
  rw [← pow_le_pow_iff_left₀ hy (cbrt_nonneg hx) (by norm_num : 3 ≠ 0), cbrt_pow3 hx]
  exact h

theorem cbrt_mul_pow3 {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) : cbrt (β * s ^ 3) = cbrt β * s := by
  rw [cbrt, Real.mul_rpow hβ (pow_nonneg hs 3)]
  rw [show (s ^ 3) ^ ((1 : ℝ) / 3) = cbrt (s ^ 3) from rfl, cbrt_of_pow3 hs]
  rfl

theorem gfun_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gfun x := by
  unfold gfun; have := cbrt_nonneg hx; positivity

/-- **The estimate behind (3), (4):** if `NN + g(m) ≤ 2m` and `NN > 2 β s³`, then
`2m > NN + (3/4) β^{1/3} s`. -/
theorem E_bound {m NN β s : ℝ} (hm0 : 0 ≤ m) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hm : NN + gfun m ≤ 2 * m)
    (hN : 2 * β * s ^ 3 < NN) : NN + 3 / 4 * cbrt β * s < 2 * m := by
  have hg := gfun_nonneg hm0
  have hmβ : β * s ^ 3 < m := by linarith
  have hc : cbrt β * s < cbrt m := by
    rw [← cbrt_mul_pow3 hβ hs]
    exact Real.rpow_lt_rpow (by positivity) hmβ (by norm_num)
  unfold gfun at hm
  nlinarith

/-- `(Ā − t)³ + (B̄ + t)³ ≤ (Ā − γ̄)³ + (B̄ + γ̄)³` for `0 ≤ t ≤ γ̄ ≤ Ā ≤ B̄`. -/
theorem cube_sum_mono {A B γ t : ℝ} (ht0 : 0 ≤ t) (htγ : t ≤ γ) (hγA : γ ≤ A) (hAB : A ≤ B) :
    (A - t) ^ 3 + (B + t) ^ 3 ≤ (A - γ) ^ 3 + (B + γ) ^ 3 := by
  have hd : 0 ≤ γ - t := by linarith
  have hY : 0 ≤ A - γ := by linarith
  have hXY : 0 ≤ (B + t) - (A - γ) := by linarith
  have hXpY : 0 ≤ (B + t) + (A - γ) := by linarith
  nlinarith [mul_nonneg (mul_nonneg hd hXY) hXpY, mul_nonneg (mul_nonneg hd hd) hXY]

/-- `s = r^{1/3} ≥ 5.05`, `25 s ≤ r`, `u = (3/4)/s² ≤ 0.02941` and `u s³ = (3/4) s`, for `r ≥ 129`. -/
theorem s_bounds {r : ℝ} (hr : 129 ≤ r) :
    505 / 100 ≤ cbrt r ∧ cbrt r ^ 3 = r ∧ 25 * cbrt r ≤ r ∧ 3 / 4 / cbrt r ^ 2 ≤ 2941 / 100000 ∧
      3 / 4 / cbrt r ^ 2 * cbrt r ^ 3 = 3 / 4 * cbrt r := by
  have hr0 : 0 ≤ r := by linarith
  have hs0 := cbrt_nonneg hr0
  have hs3 := cbrt_pow3 hr0
  have hs5 : (505 / 100 : ℝ) ≤ cbrt r := by
    rw [← pow_le_pow_iff_left₀ (by norm_num) hs0 (by norm_num : 3 ≠ 0), hs3]; linarith
  have hs2 : (505 / 100 : ℝ) ^ 2 ≤ cbrt r ^ 2 := pow_le_pow_left₀ (by norm_num) hs5 2
  have hspos : 0 < cbrt r := by linarith
  refine ⟨hs5, hs3, ?_, ?_, ?_⟩
  · have h25 : (25 : ℝ) ≤ cbrt r ^ 2 := by linarith
    have := mul_le_mul_of_nonneg_left h25 hs0
    have h3 : cbrt r * cbrt r ^ 2 = cbrt r ^ 3 := by ring
    linarith
  · rw [div_le_iff₀ (by positivity)]; linarith
  · field_simp

/-- Rational bounds on the three cube roots, for `0 ≤ u ≤ 0.02941`. -/
theorem root_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 2941 / 100000) :
    7857 / 10000 ≤ cbrt ((1 - u) / 2) ∧ cbrt ((1 - u) / 2) < 1 ∧
      6173 / 10000 ≤ cbrt ((1 - 2 * u) / 4) ∧ 6108 / 10000 ≤ cbrt ((1 - 3 * u) / 4) ∧
      cbrt ((1 - 3 * u) / 4) < 1 := by
  refine ⟨le_cbrt_of_pow3_le (by linarith) (by norm_num) (by norm_num; linarith),
    (cbrt_lt_iff (by linarith) (by norm_num)).mpr (by norm_num; linarith),
    le_cbrt_of_pow3_le (by linarith) (by norm_num) (by norm_num; linarith),
    le_cbrt_of_pow3_le (by linarith) (by norm_num) (by norm_num; linarith),
    (cbrt_lt_iff (by linarith) (by norm_num)).mpr (by norm_num; linarith)⟩

/-- **The inequality (1), uniformly for `r ≥ 129`:** `(A − t)³ + (B + t)³ < β_R` for `0 ≤ t < γ`. -/
theorem final_T1 {u xQ xR y t : ℝ} (hu : u ≤ 2941 / 100000) (hy : 7857 / 10000 ≤ y)
    (hxQ : 6173 / 10000 ≤ xQ) (hxR : 6108 / 10000 ≤ xR) (ht0 : 0 ≤ t) (ht : t < 1 - y)
    (hA : 0 < (1 - xQ) - t) (hB : 0 < (1 - xR) + t) :
    ((1 - xQ) - t) ^ 3 + ((1 - xR) + t) ^ 3 < (1 - 3 * u) / 4 := by
  have hA3 : ((1 - xQ) - t) ^ 3 ≤ (3827 / 10000 - t) ^ 3 := pow_le_pow_left₀ hA.le (by linarith) 3
  have hB3 : ((1 - xR) + t) ^ 3 ≤ (3892 / 10000 + t) ^ 3 := pow_le_pow_left₀ hB.le (by linarith) 3
  have hconv := cube_sum_mono (A := 3827 / 10000) (B := 3892 / 10000) (γ := 2143 / 10000) ht0
    (by linarith) (by norm_num) (by norm_num)
  norm_num at hconv
  linarith

/-- **The contradiction in the induction step of Theorem 1.1 (2)**, at `r ≥ 129`. -/
theorem step_contra (Rz : ℕ → ℕ → Prop) (r : ℕ) (hr : 129 ≤ r)
    (hIH : ∀ c n : ℕ, Rz c n → c < r → (n : ℝ) + gfun c ≤ 2 * c)
    (rQ rR nQ nR p₁ q₁ u₁ v₁ cQQ c₄ cR21 c₅ nL : ℕ)
    (hQR : rQ ≤ rR) (h1 : rQ + rR ≤ r) (hLQ : nL ≤ r + nQ) (hLR : nL ≤ r + nR)
    (hzQ : Rz rQ nQ) (hzR : Rz rR nR) (hE3 : nQ + rR ≤ r + p₁ + q₁)
    (hzu : Rz u₁ p₁) (hzv : Rz v₁ q₁) (hu₁ : u₁ ≤ rR) (hv₁ : v₁ ≤ q₁) (hq₁ : q₁ ≤ rQ)
    (hzQQ : Rz cQQ (nQ - rQ)) (hz₄ : Rz c₄ (nQ - rQ)) (hE4 : c₄ + cQQ + 2 * v₁ ≤ rQ + q₁)
    (hQQ : cQQ ≤ rQ)
    (hzR21 : Rz cR21 (nR - rR)) (hz₅ : Rz c₅ (nR - rR)) (hE5 : c₅ + cR21 + 2 * u₁ ≤ rR + p₁)
    (hR21 : cR21 ≤ rR)
    (hbad : 2 * (r : ℝ) < nL + gfun r) : False := by
  have hr129 : (129 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨hs5, hs3, hrs, hu_le, hus⟩ := s_bounds hr129
  set s := cbrt r with hsdef
  set u : ℝ := 3 / 4 / s ^ 2 with hudef
  have hs0 : 0 ≤ s := by linarith
  have hu0 : 0 ≤ u := by positivity
  have hgr : gfun r = 3 / 4 * s := rfl
  obtain ⟨hy_lo, hy_lt, hxQ_lo, hxR_lo, hxR_lt⟩ := root_bounds hu0 hu_le
  set y := cbrt ((1 - u) / 2) with hydef
  set xQ := cbrt ((1 - 2 * u) / 4) with hxQdef
  set xR := cbrt ((1 - 3 * u) / 4) with hxRdef
  -- casts
  have hLQ' : (nL : ℝ) ≤ r + nQ := by exact_mod_cast hLQ
  have hLR' : (nL : ℝ) ≤ r + nR := by exact_mod_cast hLR
  have h1' : (rQ : ℝ) + rR ≤ r := by exact_mod_cast h1
  have hQR' : (rQ : ℝ) ≤ rR := by exact_mod_cast hQR
  have hE3' : (nQ : ℝ) + rR ≤ r + p₁ + q₁ := by exact_mod_cast hE3
  have hnQ : (r : ℝ) - 3 / 4 * s < nQ := by rw [hgr] at hbad; linarith
  have hnR : (r : ℝ) - 3 / 4 * s < nR := by rw [hgr] at hbad; linarith
  -- the induction hypothesis on `Q(L)` and `R(L)`
  have hQ' := hIH rQ nQ hzQ (by omega)
  have hgQ := gfun_nonneg (Nat.cast_nonneg (α := ℝ) rQ)
  have hrQ1 : 1 ≤ rQ := by
    have : (0 : ℝ) < rQ := by linarith
    exact_mod_cast this
  have hR' := hIH rR nR hzR (by omega)
  have hgR := gfun_nonneg (Nat.cast_nonneg (α := ℝ) rR)
  -- Step 1
  set T : ℝ := max 0 (2 * (rR : ℝ) - r) with hTdef
  have hT0 : 0 ≤ T := le_max_left _ _
  have hTR : 2 * (rR : ℝ) ≤ r + T := by have := le_max_right (0 : ℝ) (2 * (rR : ℝ) - r); linarith
  have hTQ : 2 * (rQ : ℝ) ≤ r - T := by
    have : T ≤ r - 2 * (rQ : ℝ) := max_le (by linarith) (by linarith)
    linarith
  have hEy := E_bound (Nat.cast_nonneg (α := ℝ) rQ) (by linarith : (0 : ℝ) ≤ (1 - u) / 2) hs0 hQ'
    (by linarith : 2 * ((1 - u) / 2) * s ^ 3 < nQ)
  have hys : 0 ≤ y * s := mul_nonneg (by linarith) hs0
  have hTlt : T < (1 - y) * (3 / 4 * s) := by
    refine max_lt (mul_pos (by linarith) (by positivity)) ?_
    linarith
  have hTs : T < 3 / 4 * s := by linarith
  -- Step 2: (6)
  have hnQrQ : rQ ≤ nQ := by
    have : (rQ : ℝ) ≤ nQ := by linarith
    exact_mod_cast this
  have hNQ : ((nQ - rQ : ℕ) : ℝ) = nQ - rQ := by rw [Nat.cast_sub hnQrQ]
  have hNQlow : 2 * ((1 - 2 * u) / 4) * s ^ 3 < ((nQ - rQ : ℕ) : ℝ) := by rw [hNQ]; linarith
  have hβQ : (0 : ℝ) ≤ (1 - 2 * u) / 4 := by linarith
  have hm2 := E_bound (Nat.cast_nonneg (α := ℝ) cQQ) hβQ hs0 (hIH cQQ _ hzQQ (by omega)) hNQlow
  have hm1 : ((nQ - rQ : ℕ) : ℝ) + 3 / 4 * xQ * s < 2 * ((min c₄ rQ : ℕ) : ℝ) := by
    by_cases hc : c₄ ≤ rQ
    · rw [min_eq_left hc]
      exact E_bound (Nat.cast_nonneg _) hβQ hs0 (hIH c₄ _ hz₄ (by omega)) hNQlow
    · rw [min_eq_right (by omega)]
      refine E_bound (Nat.cast_nonneg _) hβQ hs0 ?_ hNQlow
      rw [hNQ]; linarith
  have hE4' : ((min c₄ rQ : ℕ) : ℝ) + cQQ + 2 * v₁ ≤ rQ + q₁ := by
    have : min c₄ rQ + cQQ + 2 * v₁ ≤ rQ + q₁ := by have := min_le_left c₄ rQ; omega
    exact_mod_cast this
  have hv := hIH v₁ q₁ hzv (by omega)
  rw [hNQ] at hm1 hm2
  have hgv : gfun v₁ < (1 - xQ) * (3 / 4 * s) - T := by linarith
  -- Step 3: (7)
  have hnRrR : rR ≤ nR := by
    have : (rR : ℝ) ≤ nR := by linarith
    exact_mod_cast this
  have hNR : ((nR - rR : ℕ) : ℝ) = nR - rR := by rw [Nat.cast_sub hnRrR]
  have hNRlow : 2 * ((1 - 3 * u) / 4) * s ^ 3 < ((nR - rR : ℕ) : ℝ) := by rw [hNR]; linarith
  have hβR : (0 : ℝ) ≤ (1 - 3 * u) / 4 := by linarith
  have hm2' := E_bound (Nat.cast_nonneg (α := ℝ) cR21) hβR hs0 (hIH cR21 _ hzR21 (by omega)) hNRlow
  have hm1' : ((nR - rR : ℕ) : ℝ) + 3 / 4 * xR * s < 2 * ((min c₅ rR : ℕ) : ℝ) := by
    by_cases hc : c₅ ≤ rR
    · rw [min_eq_left hc]
      exact E_bound (Nat.cast_nonneg _) hβR hs0 (hIH c₅ _ hz₅ (by omega)) hNRlow
    · rw [min_eq_right (by omega)]
      refine E_bound (Nat.cast_nonneg _) hβR hs0 ?_ hNRlow
      rw [hNR]; linarith
  have hE5' : ((min c₅ rR : ℕ) : ℝ) + cR21 + 2 * u₁ ≤ rR + p₁ := by
    have : min c₅ rR + cR21 + 2 * u₁ ≤ rR + p₁ := by have := min_le_left c₅ rR; omega
    exact_mod_cast this
  have hu := hIH u₁ p₁ hzu (by omega)
  rw [hNR] at hm1' hm2'
  have hgu : gfun u₁ < (1 - xR) * (3 / 4 * s) + T := by linarith
  -- Step 4: (5)
  have hgu0 := gfun_nonneg (Nat.cast_nonneg (α := ℝ) u₁)
  have hgv0 := gfun_nonneg (Nat.cast_nonneg (α := ℝ) v₁)
  have hsum : (1 - 3 * u) / 4 * s ^ 3 < (u₁ : ℝ) + v₁ := by linarith
  -- Step 5
  have hcs : 0 < 3 / 4 * s := by positivity
  set t := T / (3 / 4 * s) with htdef
  have ht0 : 0 ≤ t := div_nonneg hT0 hcs.le
  have hTt : T = t * (3 / 4 * s) := by rw [htdef]; field_simp
  have ht : t < 1 - y := by
    rw [hTt] at hTlt; exact (mul_lt_mul_iff_left₀ hcs).mp hTlt
  have hcv : cbrt v₁ < s * ((1 - xQ) - t) := by
    unfold gfun at hgv; rw [hTt] at hgv; linarith
  have hcu : cbrt u₁ < s * ((1 - xR) + t) := by
    unfold gfun at hgu; rw [hTt] at hgu; linarith
  have hspos : 0 < s := by linarith
  have hAt : 0 < (1 - xQ) - t :=
    (mul_pos_iff_of_pos_left hspos).mp (lt_of_le_of_lt (cbrt_nonneg (Nat.cast_nonneg _)) hcv)
  have hBt : 0 < (1 - xR) + t :=
    (mul_pos_iff_of_pos_left hspos).mp (lt_of_le_of_lt (cbrt_nonneg (Nat.cast_nonneg _)) hcu)
  have hv3 : (v₁ : ℝ) < s ^ 3 * ((1 - xQ) - t) ^ 3 := by
    rw [← mul_pow]; exact (cbrt_lt_iff (Nat.cast_nonneg _) (by positivity)).mp hcv
  have hu3 : (u₁ : ℝ) < s ^ 3 * ((1 - xR) + t) ^ 3 := by
    rw [← mul_pow]; exact (cbrt_lt_iff (Nat.cast_nonneg _) (by positivity)).mp hcu
  have hkey : s ^ 3 * ((1 - 3 * u) / 4) < s ^ 3 * (((1 - xQ) - t) ^ 3 + ((1 - xR) + t) ^ 3) := by
    rw [mul_add]; linarith
  have hkey' := (mul_lt_mul_iff_right₀ (by positivity : 0 < s ^ 3)).mp hkey
  -- Step 6: (1)
  have := final_T1 hu_le hy_lo hxQ_lo hxR_lo ht0 ht hAt hBt
  linarith

end PaperVIII

end
