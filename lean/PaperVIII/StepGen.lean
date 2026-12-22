module

public import PaperVIII.Analytic

/-!
# Paper VIII: the induction step of Section 3 for a general exponent

`gpow c α x = c x^α`. `step_gen` is Steps 1–3 of the proof of Theorem 1.1 for an exponent `α > 0` and a
constant `c > 0`, at a rank `r ≥ 1` with `u = c r^{α−1} < 1/6`, stated for an abstract predicate `Rz a n` ("a
space with `crk = a` and `ncrk ≥ n`") satisfying the induction hypothesis `n + c a^α ≤ 2a` for `a < r`, and the
numbers produced by the combinatorial core (`core_numbers`). With `W = c r^α = u r`,
`γ = 1 − ((1 − u)/2)^α`, `A = 1 − ((1 − 2u)/4)^α`, `B = 1 − ((1 − 3u)/4)^α`, `β_R = (1 − 3u)/4`,
`T = max(0, 2 r_R − r)` and `t = T/W`, it gives `T < γ W` (Step 1), `0 < A − t` and
`β_R < (A − t)^{1/α} + (B + t)^{1/α}` (displays (3)–(7)). `step_gen2` is the same argument stopped before the powers
`1/α` are taken, giving `2v₁ − q₁ < AW − T`, `r_Q − (min(c₄', r_Q) + c_{QQ}) < AW − T`, `2u₁ − p₁ < BW + T` and
`β_R r < u₁ + v₁`, as used in Section 4, part (2).
-/

@[expose] public section

namespace PaperVIII

/-- `g(x) = c x^α`. -/
noncomputable def gpow (c α x : ℝ) : ℝ := c * x ^ α

theorem gpow_nonneg {c α x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) : 0 ≤ gpow c α x :=
  mul_nonneg hc (Real.rpow_nonneg hx _)

/-- **The estimate behind (3), (4)** for `g(x) = c x^α`: if `NN + g(m) ≤ 2m` and `NN > 2 β r`, then
`2m > NN + c β^α r^α`. -/
theorem E_bound_gen {c α m NN β r : ℝ} (hc : 0 < c) (hα : 0 < α) (hm0 : 0 ≤ m) (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (hm : NN + gpow c α m ≤ 2 * m) (hN : 2 * β * r < NN) : NN + c * (β ^ α * r ^ α) < 2 * m := by
  have hg : 0 ≤ gpow c α m := gpow_nonneg hc.le hm0
  have hmβ : β * r < m := by linarith
  have h1 : (β * r) ^ α < m ^ α := Real.rpow_lt_rpow (by positivity) hmβ hα
  rw [Real.mul_rpow hβ hr] at h1
  have h2 : c * (β ^ α * r ^ α) < c * m ^ α := mul_lt_mul_of_pos_left h1 hc
  unfold gpow at hm
  linarith

/-- From `c a^α < D c r^α` with `D > 0`: `a < D^{1/α} r`. -/
theorem lt_of_gpow_lt {c α a r D : ℝ} (hc : 0 < c) (hα : 0 < α) (ha : 0 ≤ a) (hr : 0 ≤ r) (hD : 0 < D)
    (h : gpow c α a < D * (c * r ^ α)) : a < D ^ (1 / α) * r := by
  unfold gpow at h
  have h1 : a ^ α < D * r ^ α := by
    have : c * a ^ α < c * (D * r ^ α) := by linarith
    exact lt_of_mul_lt_mul_left this hc.le
  have h2 : (a ^ α) ^ (1 / α) < (D * r ^ α) ^ (1 / α) :=
    Real.rpow_lt_rpow (Real.rpow_nonneg ha _) h1 (by positivity)
  rw [← Real.rpow_mul ha, mul_one_div_cancel hα.ne', Real.rpow_one,
    Real.mul_rpow hD.le (Real.rpow_nonneg hr _), ← Real.rpow_mul hr, mul_one_div_cancel hα.ne',
    Real.rpow_one] at h2
  exact h2

/-- **Steps 1–3 of the proof of Theorem 1.1** for a general exponent (see the module docstring). -/
theorem step_gen (Rz : ℕ → ℕ → Prop) {c α u : ℝ} (hc : 0 < c) (hα0 : 0 < α) (r : ℕ)
    (hr : 1 ≤ r) (hu : c * (r : ℝ) ^ α = u * r) (hu6 : u < 1 / 6)
    (hIH : ∀ a n : ℕ, Rz a n → a < r → (n : ℝ) + gpow c α a ≤ 2 * a)
    (rQ rR nQ nR p₁ q₁ u₁ v₁ cQQ c₄ cR21 c₅ nL : ℕ)
    (hQR : rQ ≤ rR) (h1 : rQ + rR ≤ r) (hLQ : nL ≤ r + nQ) (hLR : nL ≤ r + nR)
    (hzQ : Rz rQ nQ) (hzR : Rz rR nR) (hE3 : nQ + rR ≤ r + p₁ + q₁)
    (hzu : Rz u₁ p₁) (hzv : Rz v₁ q₁) (hu₁ : u₁ ≤ rR) (hv₁ : v₁ ≤ q₁) (hq₁ : q₁ ≤ rQ)
    (hzQQ : Rz cQQ (nQ - rQ)) (hz₄ : Rz c₄ (nQ - rQ)) (hE4 : c₄ + cQQ + 2 * v₁ ≤ rQ + q₁)
    (hQQ : cQQ ≤ rQ)
    (hzR21 : Rz cR21 (nR - rR)) (hz₅ : Rz c₅ (nR - rR)) (hE5 : c₅ + cR21 + 2 * u₁ ≤ rR + p₁)
    (hR21 : cR21 ≤ rR)
    (hbad : 2 * (r : ℝ) < nL + gpow c α r) :
    max 0 (2 * (rR : ℝ) - r) < (1 - ((1 - u) / 2) ^ α) * (u * r) ∧
      0 < (1 - ((1 - 2 * u) / 4) ^ α) - max 0 (2 * (rR : ℝ) - r) / (u * r) ∧
      (1 - 3 * u) / 4 < ((1 - ((1 - 2 * u) / 4) ^ α) - max 0 (2 * (rR : ℝ) - r) / (u * r)) ^ (1 / α) +
        ((1 - ((1 - 3 * u) / 4) ^ α) + max 0 (2 * (rR : ℝ) - r) / (u * r)) ^ (1 / α) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hRa : 0 < (r : ℝ) ^ α := Real.rpow_pos_of_pos hr0 α
  set W : ℝ := u * r with hWdef
  have hW : 0 < W := by rw [← hu]; exact mul_pos hc hRa
  have hu0 : 0 < u := by
    by_contra h
    have : u * (r : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hr0.le
    linarith
  have hgr : gpow c α r = W := by rw [gpow, hu]
  have hgW : ∀ β : ℝ, c * (β ^ α * (r : ℝ) ^ α) = β ^ α * W := fun β => by rw [← hu]; ring
  have hW6 : 6 * W < r := by rw [hWdef]; nlinarith
  set y := ((1 - u) / 2) ^ α with hydef
  set xQ := ((1 - 2 * u) / 4) ^ α with hxQdef
  set xR := ((1 - 3 * u) / 4) ^ α with hxRdef
  have hy0 : 0 ≤ y := Real.rpow_nonneg (by linarith) _
  have hy1 : y < 1 := Real.rpow_lt_one (by linarith) (by linarith) hα0
  have hxQ0 : 0 ≤ xQ := Real.rpow_nonneg (by linarith) _
  have hxR0 : 0 ≤ xR := Real.rpow_nonneg (by linarith) _
  have hxR1 : xR < 1 := Real.rpow_lt_one (by linarith) (by linarith) hα0
  have hxQ1 : xQ < 1 := Real.rpow_lt_one (by linarith) (by linarith) hα0
  -- casts
  have hLQ' : (nL : ℝ) ≤ r + nQ := by exact_mod_cast hLQ
  have hLR' : (nL : ℝ) ≤ r + nR := by exact_mod_cast hLR
  have h1' : (rQ : ℝ) + rR ≤ r := by exact_mod_cast h1
  have hQR' : (rQ : ℝ) ≤ rR := by exact_mod_cast hQR
  have hE3' : (nQ : ℝ) + rR ≤ r + p₁ + q₁ := by exact_mod_cast hE3
  have hnQ : (r : ℝ) - W < nQ := by rw [hgr] at hbad; linarith
  have hnR : (r : ℝ) - W < nR := by rw [hgr] at hbad; linarith
  -- the induction hypothesis on `Q(L)` and `R(L)`
  have hQ' := hIH rQ nQ hzQ (by omega)
  have hgQ := gpow_nonneg (α := α) hc.le (Nat.cast_nonneg (α := ℝ) rQ)
  have hrQ1 : 1 ≤ rQ := by
    have : (0 : ℝ) < rQ := by linarith
    exact_mod_cast this
  have hR' := hIH rR nR hzR (by omega)
  have hgR := gpow_nonneg (α := α) hc.le (Nat.cast_nonneg (α := ℝ) rR)
  -- Step 1
  set T : ℝ := max 0 (2 * (rR : ℝ) - r) with hTdef
  have hT0 : 0 ≤ T := le_max_left _ _
  have hTR : 2 * (rR : ℝ) ≤ r + T := by have := le_max_right (0 : ℝ) (2 * (rR : ℝ) - r); linarith
  have hTQ : 2 * (rQ : ℝ) ≤ r - T := by
    have : T ≤ r - 2 * (rQ : ℝ) := max_le (by linarith) (by linarith)
    linarith
  have e1 : 2 * ((1 - u) / 2) * (r : ℝ) = r - W := by rw [hWdef]; ring
  have hEy := E_bound_gen hc hα0 (Nat.cast_nonneg (α := ℝ) rQ) (by linarith : (0 : ℝ) ≤ (1 - u) / 2)
    hr0.le hQ' (by rw [e1]; exact hnQ)
  rw [hgW ((1 - u) / 2), ← hydef] at hEy
  have hyW : 0 ≤ y * W := mul_nonneg hy0 hW.le
  have hTlt : T < (1 - y) * W := by
    refine max_lt (mul_pos (by linarith) hW) ?_
    linarith
  -- Step 2: (6)
  have hnQrQ : rQ ≤ nQ := by
    have : (rQ : ℝ) ≤ nQ := by linarith
    exact_mod_cast this
  have hNQ : ((nQ - rQ : ℕ) : ℝ) = nQ - rQ := by rw [Nat.cast_sub hnQrQ]
  have e2 : 2 * ((1 - 2 * u) / 4) * (r : ℝ) = r / 2 - W := by rw [hWdef]; ring
  have hNQlow : 2 * ((1 - 2 * u) / 4) * (r : ℝ) < ((nQ - rQ : ℕ) : ℝ) := by
    rw [hNQ, e2]; linarith
  have hβQ : (0 : ℝ) ≤ (1 - 2 * u) / 4 := by linarith
  have hm2 := E_bound_gen hc hα0 (Nat.cast_nonneg (α := ℝ) cQQ) hβQ hr0.le
    (hIH cQQ _ hzQQ (by omega)) hNQlow
  have hm1 : ((nQ - rQ : ℕ) : ℝ) + c * (((1 - 2 * u) / 4) ^ α * (r : ℝ) ^ α) <
      2 * ((min c₄ rQ : ℕ) : ℝ) := by
    by_cases hc4 : c₄ ≤ rQ
    · rw [min_eq_left hc4]
      exact E_bound_gen hc hα0 (Nat.cast_nonneg _) hβQ hr0.le (hIH c₄ _ hz₄ (by omega)) hNQlow
    · rw [min_eq_right (by omega)]
      refine E_bound_gen hc hα0 (Nat.cast_nonneg _) hβQ hr0.le ?_ hNQlow
      rw [hNQ]; linarith
  rw [hgW ((1 - 2 * u) / 4), ← hxQdef] at hm1 hm2
  have hE4' : ((min c₄ rQ : ℕ) : ℝ) + cQQ + 2 * v₁ ≤ rQ + q₁ := by
    have : min c₄ rQ + cQQ + 2 * v₁ ≤ rQ + q₁ := by have := min_le_left c₄ rQ; omega
    exact_mod_cast this
  have hv := hIH v₁ q₁ hzv (by omega)
  rw [hNQ] at hm1 hm2
  have hgv : gpow c α v₁ < (1 - xQ) * W - T := by linarith
  -- Step 3: (7)
  have hnRrR : rR ≤ nR := by
    have : (rR : ℝ) ≤ nR := by linarith
    exact_mod_cast this
  have hNR : ((nR - rR : ℕ) : ℝ) = nR - rR := by rw [Nat.cast_sub hnRrR]
  have e3 : 2 * ((1 - 3 * u) / 4) * (r : ℝ) = r / 2 - 3 / 2 * W := by rw [hWdef]; ring
  have hNRlow : 2 * ((1 - 3 * u) / 4) * (r : ℝ) < ((nR - rR : ℕ) : ℝ) := by
    rw [hNR, e3]; linarith
  have hβR : (0 : ℝ) ≤ (1 - 3 * u) / 4 := by linarith
  have hm2' := E_bound_gen hc hα0 (Nat.cast_nonneg (α := ℝ) cR21) hβR hr0.le
    (hIH cR21 _ hzR21 (by omega)) hNRlow
  have hm1' : ((nR - rR : ℕ) : ℝ) + c * (((1 - 3 * u) / 4) ^ α * (r : ℝ) ^ α) <
      2 * ((min c₅ rR : ℕ) : ℝ) := by
    by_cases hc5 : c₅ ≤ rR
    · rw [min_eq_left hc5]
      exact E_bound_gen hc hα0 (Nat.cast_nonneg _) hβR hr0.le (hIH c₅ _ hz₅ (by omega)) hNRlow
    · rw [min_eq_right (by omega)]
      refine E_bound_gen hc hα0 (Nat.cast_nonneg _) hβR hr0.le ?_ hNRlow
      rw [hNR]; linarith
  rw [hgW ((1 - 3 * u) / 4), ← hxRdef] at hm1' hm2'
  have hE5' : ((min c₅ rR : ℕ) : ℝ) + cR21 + 2 * u₁ ≤ rR + p₁ := by
    have : min c₅ rR + cR21 + 2 * u₁ ≤ rR + p₁ := by have := min_le_left c₅ rR; omega
    exact_mod_cast this
  have hu1 := hIH u₁ p₁ hzu (by omega)
  rw [hNR] at hm1' hm2'
  have hgu : gpow c α u₁ < (1 - xR) * W + T := by linarith
  -- Step 4: (5)
  have hgu0 := gpow_nonneg (α := α) hc.le (Nat.cast_nonneg (α := ℝ) u₁)
  have hgv0 := gpow_nonneg (α := α) hc.le (Nat.cast_nonneg (α := ℝ) v₁)
  have e4 : (1 - 3 * u) / 4 * (r : ℝ) = r / 4 - 3 / 4 * W := by rw [hWdef]; ring
  have hsum : (1 - 3 * u) / 4 * (r : ℝ) < (u₁ : ℝ) + v₁ := by rw [e4]; linarith
  -- Step 5: raising to the power `1/α`
  set t := T / W with htdef
  have ht0 : 0 ≤ t := div_nonneg hT0 hW.le
  have hTt : T = t * W := by rw [htdef]; field_simp
  have hcW : W = c * (r : ℝ) ^ α := hu.symm
  have hAt : 0 < (1 - xQ) - t := by
    have : 0 < ((1 - xQ) - t) * W := by rw [sub_mul, ← hTt]; linarith
    exact (mul_pos_iff_of_pos_right hW).mp this
  have hBt : 0 < (1 - xR) + t := by positivity
  have hv' : (v₁ : ℝ) < ((1 - xQ) - t) ^ (1 / α) * r := by
    refine lt_of_gpow_lt hc hα0 (Nat.cast_nonneg _) hr0.le hAt ?_
    rw [← hcW, sub_mul, ← hTt]; linarith
  have hu' : (u₁ : ℝ) < ((1 - xR) + t) ^ (1 / α) * r := by
    refine lt_of_gpow_lt hc hα0 (Nat.cast_nonneg _) hr0.le hBt ?_
    rw [← hcW, add_mul, ← hTt]; linarith
  refine ⟨hTlt, hAt, ?_⟩
  have hkey : (1 - 3 * u) / 4 * (r : ℝ) < (((1 - xQ) - t) ^ (1 / α) + ((1 - xR) + t) ^ (1 / α)) * r := by
    rw [add_mul]; linarith
  exact lt_of_mul_lt_mul_right hkey hr0.le

/-- **Steps 1–3 of the proof of Theorem 1.1, with the intermediate bounds** used in Section 4, part (2): with
`W = u r` and `T = max(0, 2 r_R − r)`, `T < γ W`, `2v₁ − q₁ < A W − T`, `r_Q − (min(c₄', r_Q) + c_{QQ}) < A W − T`
(for the residual `c₄'` of the lift), `2u₁ − p₁ < B W + T` and `β_R r < u₁ + v₁`. -/
theorem step_gen2 (Rz : ℕ → ℕ → Prop) {c α u : ℝ} (hc : 0 < c) (hα0 : 0 < α) (r : ℕ)
    (hr : 1 ≤ r) (hu : c * (r : ℝ) ^ α = u * r) (hu6 : u < 1 / 6)
    (hIH : ∀ a n : ℕ, Rz a n → a < r → (n : ℝ) + gpow c α a ≤ 2 * a)
    (rQ rR nQ nR p₁ q₁ u₁ v₁ cQQ c₄ cR21 c₅ nL : ℕ)
    (hQR : rQ ≤ rR) (h1 : rQ + rR ≤ r) (hLQ : nL ≤ r + nQ) (hLR : nL ≤ r + nR)
    (hzQ : Rz rQ nQ) (hzR : Rz rR nR) (hE3 : nQ + rR ≤ r + p₁ + q₁)
    (hzu : Rz u₁ p₁) (hzv : Rz v₁ q₁) (hu₁ : u₁ ≤ rR) (hv₁ : v₁ ≤ q₁) (hq₁ : q₁ ≤ rQ)
    (hzQQ : Rz cQQ (nQ - rQ)) (hz₄ : Rz c₄ (nQ - rQ)) (hE4 : c₄ + cQQ + 2 * v₁ ≤ rQ + q₁)
    (hQQ : cQQ ≤ rQ)
    (hzR21 : Rz cR21 (nR - rR)) (hz₅ : Rz c₅ (nR - rR)) (hE5 : c₅ + cR21 + 2 * u₁ ≤ rR + p₁)
    (hR21 : cR21 ≤ rR) (c₄' : ℕ) (hz₄' : Rz c₄' (nQ - rQ))
    (hbad : 2 * (r : ℝ) < nL + gpow c α r) :
    max 0 (2 * (rR : ℝ) - r) < (1 - ((1 - u) / 2) ^ α) * (u * r) ∧
      2 * (v₁ : ℝ) - q₁ < (1 - ((1 - 2 * u) / 4) ^ α) * (u * r) - max 0 (2 * (rR : ℝ) - r) ∧
      (rQ : ℝ) - (((min c₄' rQ : ℕ) : ℝ) + cQQ) <
        (1 - ((1 - 2 * u) / 4) ^ α) * (u * r) - max 0 (2 * (rR : ℝ) - r) ∧
      2 * (u₁ : ℝ) - p₁ < (1 - ((1 - 3 * u) / 4) ^ α) * (u * r) + max 0 (2 * (rR : ℝ) - r) ∧
      (1 - 3 * u) / 4 * (r : ℝ) < u₁ + v₁ := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hRa : 0 < (r : ℝ) ^ α := Real.rpow_pos_of_pos hr0 α
  set W : ℝ := u * r with hWdef
  have hW : 0 < W := by rw [← hu]; exact mul_pos hc hRa
  have hu0 : 0 < u := by
    by_contra h
    have : u * (r : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hr0.le
    linarith
  have hgr : gpow c α r = W := by rw [gpow, hu]
  have hgW : ∀ β : ℝ, c * (β ^ α * (r : ℝ) ^ α) = β ^ α * W := fun β => by rw [← hu]; ring
  have hW6 : 6 * W < r := by rw [hWdef]; nlinarith
  set y := ((1 - u) / 2) ^ α with hydef
  set xQ := ((1 - 2 * u) / 4) ^ α with hxQdef
  set xR := ((1 - 3 * u) / 4) ^ α with hxRdef
  have hy0 : 0 ≤ y := Real.rpow_nonneg (by linarith) _
  have hy1 : y < 1 := Real.rpow_lt_one (by linarith) (by linarith) hα0
  have hxQ0 : 0 ≤ xQ := Real.rpow_nonneg (by linarith) _
  have hxR0 : 0 ≤ xR := Real.rpow_nonneg (by linarith) _
  have hxR1 : xR < 1 := Real.rpow_lt_one (by linarith) (by linarith) hα0
  have hxQ1 : xQ < 1 := Real.rpow_lt_one (by linarith) (by linarith) hα0
  -- casts
  have hLQ' : (nL : ℝ) ≤ r + nQ := by exact_mod_cast hLQ
  have hLR' : (nL : ℝ) ≤ r + nR := by exact_mod_cast hLR
  have h1' : (rQ : ℝ) + rR ≤ r := by exact_mod_cast h1
  have hQR' : (rQ : ℝ) ≤ rR := by exact_mod_cast hQR
  have hE3' : (nQ : ℝ) + rR ≤ r + p₁ + q₁ := by exact_mod_cast hE3
  have hnQ : (r : ℝ) - W < nQ := by rw [hgr] at hbad; linarith
  have hnR : (r : ℝ) - W < nR := by rw [hgr] at hbad; linarith
  -- the induction hypothesis on `Q(L)` and `R(L)`
  have hQ' := hIH rQ nQ hzQ (by omega)
  have hgQ := gpow_nonneg (α := α) hc.le (Nat.cast_nonneg (α := ℝ) rQ)
  have hrQ1 : 1 ≤ rQ := by
    have : (0 : ℝ) < rQ := by linarith
    exact_mod_cast this
  have hR' := hIH rR nR hzR (by omega)
  have hgR := gpow_nonneg (α := α) hc.le (Nat.cast_nonneg (α := ℝ) rR)
  -- Step 1
  set T : ℝ := max 0 (2 * (rR : ℝ) - r) with hTdef
  have hT0 : 0 ≤ T := le_max_left _ _
  have hTR : 2 * (rR : ℝ) ≤ r + T := by have := le_max_right (0 : ℝ) (2 * (rR : ℝ) - r); linarith
  have hTQ : 2 * (rQ : ℝ) ≤ r - T := by
    have : T ≤ r - 2 * (rQ : ℝ) := max_le (by linarith) (by linarith)
    linarith
  have e1 : 2 * ((1 - u) / 2) * (r : ℝ) = r - W := by rw [hWdef]; ring
  have hEy := E_bound_gen hc hα0 (Nat.cast_nonneg (α := ℝ) rQ) (by linarith : (0 : ℝ) ≤ (1 - u) / 2)
    hr0.le hQ' (by rw [e1]; exact hnQ)
  rw [hgW ((1 - u) / 2), ← hydef] at hEy
  have hyW : 0 ≤ y * W := mul_nonneg hy0 hW.le
  have hTlt : T < (1 - y) * W := by
    refine max_lt (mul_pos (by linarith) hW) ?_
    linarith
  -- Step 2: (6)
  have hnQrQ : rQ ≤ nQ := by
    have : (rQ : ℝ) ≤ nQ := by linarith
    exact_mod_cast this
  have hNQ : ((nQ - rQ : ℕ) : ℝ) = nQ - rQ := by rw [Nat.cast_sub hnQrQ]
  have e2 : 2 * ((1 - 2 * u) / 4) * (r : ℝ) = r / 2 - W := by rw [hWdef]; ring
  have hNQlow : 2 * ((1 - 2 * u) / 4) * (r : ℝ) < ((nQ - rQ : ℕ) : ℝ) := by
    rw [hNQ, e2]; linarith
  have hβQ : (0 : ℝ) ≤ (1 - 2 * u) / 4 := by linarith
  have hm2 := E_bound_gen hc hα0 (Nat.cast_nonneg (α := ℝ) cQQ) hβQ hr0.le
    (hIH cQQ _ hzQQ (by omega)) hNQlow
  have hm1 : ((nQ - rQ : ℕ) : ℝ) + c * (((1 - 2 * u) / 4) ^ α * (r : ℝ) ^ α) <
      2 * ((min c₄ rQ : ℕ) : ℝ) := by
    by_cases hc4 : c₄ ≤ rQ
    · rw [min_eq_left hc4]
      exact E_bound_gen hc hα0 (Nat.cast_nonneg _) hβQ hr0.le (hIH c₄ _ hz₄ (by omega)) hNQlow
    · rw [min_eq_right (by omega)]
      refine E_bound_gen hc hα0 (Nat.cast_nonneg _) hβQ hr0.le ?_ hNQlow
      rw [hNQ]; linarith
  rw [hgW ((1 - 2 * u) / 4), ← hxQdef] at hm1 hm2
  have hE4' : ((min c₄ rQ : ℕ) : ℝ) + cQQ + 2 * v₁ ≤ rQ + q₁ := by
    have : min c₄ rQ + cQQ + 2 * v₁ ≤ rQ + q₁ := by have := min_le_left c₄ rQ; omega
    exact_mod_cast this
  have hv := hIH v₁ q₁ hzv (by omega)
  have hm1'' : ((nQ - rQ : ℕ) : ℝ) + c * (((1 - 2 * u) / 4) ^ α * (r : ℝ) ^ α) <
      2 * ((min c₄' rQ : ℕ) : ℝ) := by
    by_cases hc4 : c₄' ≤ rQ
    · rw [min_eq_left hc4]
      exact E_bound_gen hc hα0 (Nat.cast_nonneg _) hβQ hr0.le (hIH c₄' _ hz₄' (by omega)) hNQlow
    · rw [min_eq_right (by omega)]
      refine E_bound_gen hc hα0 (Nat.cast_nonneg _) hβQ hr0.le ?_ hNQlow
      rw [hNQ]; linarith
  rw [hgW ((1 - 2 * u) / 4), ← hxQdef] at hm1''
  rw [hNQ] at hm1 hm2 hm1''
  have hgv : gpow c α v₁ < (1 - xQ) * W - T := by linarith
  -- Step 3: (7)
  have hnRrR : rR ≤ nR := by
    have : (rR : ℝ) ≤ nR := by linarith
    exact_mod_cast this
  have hNR : ((nR - rR : ℕ) : ℝ) = nR - rR := by rw [Nat.cast_sub hnRrR]
  have e3 : 2 * ((1 - 3 * u) / 4) * (r : ℝ) = r / 2 - 3 / 2 * W := by rw [hWdef]; ring
  have hNRlow : 2 * ((1 - 3 * u) / 4) * (r : ℝ) < ((nR - rR : ℕ) : ℝ) := by
    rw [hNR, e3]; linarith
  have hβR : (0 : ℝ) ≤ (1 - 3 * u) / 4 := by linarith
  have hm2' := E_bound_gen hc hα0 (Nat.cast_nonneg (α := ℝ) cR21) hβR hr0.le
    (hIH cR21 _ hzR21 (by omega)) hNRlow
  have hm1' : ((nR - rR : ℕ) : ℝ) + c * (((1 - 3 * u) / 4) ^ α * (r : ℝ) ^ α) <
      2 * ((min c₅ rR : ℕ) : ℝ) := by
    by_cases hc5 : c₅ ≤ rR
    · rw [min_eq_left hc5]
      exact E_bound_gen hc hα0 (Nat.cast_nonneg _) hβR hr0.le (hIH c₅ _ hz₅ (by omega)) hNRlow
    · rw [min_eq_right (by omega)]
      refine E_bound_gen hc hα0 (Nat.cast_nonneg _) hβR hr0.le ?_ hNRlow
      rw [hNR]; linarith
  rw [hgW ((1 - 3 * u) / 4), ← hxRdef] at hm1' hm2'
  have hE5' : ((min c₅ rR : ℕ) : ℝ) + cR21 + 2 * u₁ ≤ rR + p₁ := by
    have : min c₅ rR + cR21 + 2 * u₁ ≤ rR + p₁ := by have := min_le_left c₅ rR; omega
    exact_mod_cast this
  have hu1 := hIH u₁ p₁ hzu (by omega)
  rw [hNR] at hm1' hm2'
  have hgu : gpow c α u₁ < (1 - xR) * W + T := by linarith
  -- Step 4: (5)
  have hgu0 := gpow_nonneg (α := α) hc.le (Nat.cast_nonneg (α := ℝ) u₁)
  have hgv0 := gpow_nonneg (α := α) hc.le (Nat.cast_nonneg (α := ℝ) v₁)
  have e4 : (1 - 3 * u) / 4 * (r : ℝ) = r / 4 - 3 / 4 * W := by rw [hWdef]; ring
  have hsum : (1 - 3 * u) / 4 * (r : ℝ) < (u₁ : ℝ) + v₁ := by rw [e4]; linarith
  refine ⟨hTlt, by linarith, ?_, by linarith, hsum⟩
  have hmin : ((min c₄' rQ : ℕ) : ℝ) ≤ rQ := by exact_mod_cast min_le_right c₄' rQ
  linarith

end PaperVIII

end
