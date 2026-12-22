/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.Step2
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Theorem 1.1: the real-analytic induction step

`gF c α t = c t^α`. `poly_contra` is the contradiction at the end of Step 3 of the proof of Theorem 1.1. Write
`u = c r^{α−1}`, `γ = 1 − ((1 − u)/2)^α`, `η = γ^{1/α}` and `β = 1/4 − (3/4)u`, and assume the threshold
inequalities (Threshold) and (Sign) at `r`. Then the data of the master step are inconsistent with
`ncrk L > 2r − c r^α`, provided every smaller `(crk, ncrk)` pair satisfies `ncrk ≤ 2 crk − c crk^α`. The
argument follows the paper step for step; `h(θ) ≥ h(0)` uses subadditivity of `t ↦ t^α` instead of a derivative.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV PaperVI

namespace PaperVII

/-- `G(t) = c t^α`. -/
noncomputable def gF (c α : ℝ) (t : ℕ) : ℝ := c * (t : ℝ) ^ α

section Real

variable {α c : ℝ}

lemma gF_nonneg (hc : 0 ≤ c) (t : ℕ) : 0 ≤ gF c α t :=
  mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- `t ↦ 2t − c t^α` is monotone on `ℕ` for `0 < α ≤ 1`, `0 ≤ c ≤ 1`. -/
lemma F_mono (hα0 : 0 < α) (hα1 : α ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {s t : ℕ} (hst : s ≤ t) :
    2 * (s : ℝ) - gF c α s ≤ 2 * (t : ℝ) - gF c α t := by
  unfold gF
  have h1 : ((t : ℕ) : ℝ) ^ α ≤ (s : ℝ) ^ α + ((t - s : ℕ) : ℝ) ^ α := by
    have := Real.rpow_add_le_add_rpow (Nat.cast_nonneg s) (Nat.cast_nonneg (t - s)) hα0.le hα1
    rwa [← Nat.cast_add, Nat.add_sub_cancel' hst] at this
  have h2 : ((t - s : ℕ) : ℝ) ^ α ≤ ((t - s : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (t - s) with h | h
    · rw [h]; simp [Real.zero_rpow hα0.ne']
    · exact Real.rpow_le_self_of_one_le (by exact_mod_cast h) hα1
  have h3 : ((t - s : ℕ) : ℝ) = (t : ℝ) - s := by push_cast [hst]; ring
  have h4 : 0 ≤ ((t - s : ℕ) : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h5 : c * ((t : ℝ) ^ α) ≤ c * ((s : ℝ) ^ α) + ((t : ℝ) - s) := by
    calc c * ((t : ℝ) ^ α) ≤ c * ((s : ℝ) ^ α + ((t - s : ℕ) : ℝ) ^ α) := mul_le_mul_of_nonneg_left h1 hc0
      _ = c * ((s : ℝ) ^ α) + c * (((t - s : ℕ) : ℝ) ^ α) := by ring
      _ ≤ c * ((s : ℝ) ^ α) + 1 * (((t - s : ℕ) : ℝ) ^ α) := by gcongr
      _ ≤ c * ((s : ℝ) ^ α) + ((t : ℝ) - s) := by rw [one_mul, ← h3]; linarith
  have : (s : ℝ) ≤ t := by exact_mod_cast hst
  linarith

/-- `G(m) ≥ x^α · c r^α` whenever `x r ≤ m`, `x ≥ 0`. -/
lemma g_ge (hα0 : 0 < α) (hc0 : 0 ≤ c) {r m : ℕ} {x : ℝ} (hx : 0 ≤ x) (hm : x * r ≤ m) :
    x ^ α * (c * (r : ℝ) ^ α) ≤ gF c α m := by
  unfold gF
  have h1 : (x * r) ^ α ≤ (m : ℝ) ^ α :=
    Real.rpow_le_rpow (mul_nonneg hx (Nat.cast_nonneg _)) hm hα0.le
  rw [Real.mul_rpow hx (Nat.cast_nonneg _)] at h1
  nlinarith [Real.rpow_nonneg hx α]

lemma g_eq {r m : ℕ} (hr : 0 < r) :
    gF c α m = ((m : ℝ) / r) ^ α * (c * (r : ℝ) ^ α) := by
  unfold gF
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [Real.div_rpow (Nat.cast_nonneg _) hr'.le]
  have : (0 : ℝ) < (r : ℝ) ^ α := Real.rpow_pos_of_pos hr' α
  field_simp

end Real


/-- **The contradiction of Step 3 of the proof of Theorem 1.1.** -/
theorem poly_contra {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc0 : 0 < c) {r : ℕ} (hr : 1 ≤ r)
    {u γ η β : ℝ} (hu : c * (r : ℝ) ^ α = u * r) (hγ : γ = 1 - ((1 - u) / 2) ^ α) (hη : η = γ ^ (1 / α))
    (hβ : β = 1 / 4 - 3 / 4 * u)
    (T1 : u < 1 / 8) (T2 : 3 / 2 * η ≤ β - u) (T3 : 1 < 2 * (β - η / 2) ^ α)
    (T4 : 4 + γ - 5 * β ^ α - (β - u) ^ α < 0)
    {N rmin rQ rR p c12 k qs : ℕ}
    (hN : (r : ℝ) - u * r < N) (hrQR : rQ + rR ≤ r) (hQR : rQ ≤ rR)
    (hR : (N : ℝ) ≤ 2 * rR - gF c α rR) (hmin : (N : ℝ) ≤ 2 * rmin - gF c α rmin)
    (hQ : N ≤ p + qs) (huc : rmin + 2 * c12 + rR ≤ r + p) (hck : c12 + k ≤ rQ)
    (hp : (p : ℝ) ≤ 2 * c12 - gF c α c12) (hk : (qs : ℝ) ≤ 2 * k - gF c α k)
    (hcond : 1 ≤ k → k < qs → ∃ (rQQ a b σ c12' c21' pc qc nB : ℕ),
      ((qs - k : ℕ) : ℝ) ≤ 2 * rQQ - gF c α rQQ ∧ rQQ ≤ k ∧
      ((a + b : ℕ) : ℝ) ≤ 2 * ((k - rQQ : ℕ) : ℝ) - gF c α (k - rQQ) ∧ qs - k < a + b ∧ b ≤ k ∧ σ ≤ rQQ ∧
      (pc : ℝ) ≤ 2 * c12' - gF c α c12' ∧ c12' + c21' ≤ σ ∧ qs - k ≤ (k - b) + pc + qc ∧ qc ≤ 2 * c21' ∧
      rQQ ≤ (k - b) + σ + c21' ∧
      (nB : ℝ) ≤ 2 * (((k - b) + σ + c21' - rQQ : ℕ) : ℝ) - gF c α ((k - b) + σ + c21' - rQQ) ∧
      (0 < (k - b) + pc → qs < k + pc + nB) ∧
      rmin + 2 * (c12 + ((k - b) + σ)) + rR ≤ r + (p + (k + a))) : False := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hR0 : 0 < (r : ℝ) ^ α := Real.rpow_pos_of_pos hr0 α
  set W : ℝ := u * (r : ℝ) with hWdef
  have hW : 0 < W := by rw [← hu]; exact mul_pos hc0 hR0
  have hu0 : 0 < u := by
    by_contra h
    push Not at h
    have : u * (r : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hr0.le
    linarith
  have hG0 : ∀ t, 0 ≤ gF c α t := fun t => gF_nonneg hc0.le t
  have hA : ((1 - u) / 2) ^ α = 1 - γ := by rw [hγ]; ring
  have hA0 : 0 ≤ (1 - u) / 2 := by linarith
  have hγ0 : 0 < γ := by
    rw [hγ]
    have := Real.rpow_lt_one hA0 (by linarith) hα0
    linarith
  -- Step 1
  have half : ∀ m : ℕ, (N : ℝ) ≤ 2 * m - gF c α m → (r : ℝ) - γ * W < 2 * m := by
    intro m hm
    have e1 : (1 - u) / 2 * (r : ℝ) = (r : ℝ) / 2 - W / 2 := by rw [hWdef]; ring
    have hm2 : (1 - u) / 2 * (r : ℝ) ≤ m := by rw [e1]; linarith [hG0 m]
    have hg := g_ge hα0 hc0.le hA0 hm2
    rw [hA, hu] at hg
    have e2 : (1 - γ) * W = W - γ * W := by ring
    linarith
  have hR1 := half rR hR
  have hmin1 := half rmin hmin
  have hγW : 0 < γ * W := mul_pos hγ0 hW
  -- Step 2
  set φ : ℝ := max 0 ((r : ℝ) / 2 - rR) with hφ
  have hφ0 : 0 ≤ φ := le_max_left _ _
  have hφ1 : (r : ℝ) / 2 - rR ≤ φ := le_max_right _ _
  have hφlt : φ < γ * W / 2 := max_lt (by linarith) (by linarith)
  have hrQR' : (rQ : ℝ) + rR ≤ r := by exact_mod_cast hrQR
  have hQR' : (rQ : ℝ) ≤ rR := by exact_mod_cast hQR
  have hrQ : (rQ : ℝ) ≤ (r : ℝ) / 2 - φ := by
    rw [hφ]
    rcases le_total 0 ((r : ℝ) / 2 - rR) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  -- Step 3
  have huc' : (rmin : ℝ) + 2 * c12 + rR ≤ r + p := by exact_mod_cast huc
  set θ : ℝ := (c12 : ℝ) / r with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (Nat.cast_nonneg _) hr0.le
  have hGc12 : gF c α c12 = θ ^ α * W := by
    rw [g_eq (r := r) (m := c12) (by omega), hu]
  have hGlt : gF c α c12 < γ * W := by linarith
  have hθγ : θ ^ α < γ := by
    have : θ ^ α * W < γ * W := by rw [← hGc12]; exact hGlt
    exact lt_of_mul_lt_mul_right this hW.le
  have hθη : θ < η := by
    have h1 : θ = (θ ^ α) ^ (1 / α) := by
      rw [← Real.rpow_mul hθ0, mul_one_div_cancel hα0.ne', Real.rpow_one]
    rw [h1, hη]
    exact Real.rpow_lt_rpow (Real.rpow_nonneg hθ0 _) hθγ (by positivity)
  have hη0 : 0 ≤ η := by rw [hη]; exact Real.rpow_nonneg hγ0.le _
  -- Step 4
  have hQ' : (N : ℝ) ≤ p + qs := by exact_mod_cast hQ
  have hck' : (c12 : ℝ) + k ≤ rQ := by exact_mod_cast hck
  have hk2 : (qs : ℝ) ≤ 2 * k := by have := hG0 k; linarith
  have hc12r : (c12 : ℝ) = θ * r := by rw [hθ]; field_simp
  have hβr : (β - θ / 2) * (r : ℝ) = (r : ℝ) / 4 - 3 / 4 * W - c12 / 2 := by
    rw [hβ, hWdef, hc12r]; ring
  have hβur : (β - u - θ / 2) * (r : ℝ) = (r : ℝ) / 4 - 7 / 4 * W - c12 / 2 := by
    rw [hβ, hWdef, hc12r]; ring
  have hβη : 0 < β - η / 2 := by linarith
  have hβθ : 0 ≤ β - θ / 2 := by linarith
  have hβu : 0 ≤ β - u - θ / 2 := by linarith
  have hgq : 2 * (k : ℝ) - qs < W := by linarith [hG0 c12]
  have hqk : (r : ℝ) / 2 - 3 / 2 * W - c12 < (qs : ℝ) - k := by linarith [hG0 c12]
  have hkq : k < qs := by
    have : (k : ℝ) < qs := by
      have h1 : 0 < (β - θ / 2) * (r : ℝ) := by
        have : 0 < β - θ / 2 := by linarith
        positivity
      linarith
    exact_mod_cast this
  have hk1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0] at hk hkq
    have h0 := hG0 0
    have : (0 : ℝ) < qs := by exact_mod_cast hkq
    simp only [Nat.cast_zero, mul_zero, zero_sub] at hk
    linarith
  obtain ⟨rQQ, a, b, σ, c12', c21', pc, qc, nB, hA1, hrQQk, hB1, hB2, hbk, hσ, hpc, hF, hcov, hqc, harg,
    hnB, hD, hlift⟩ := hcond hk1 hkq
  have hqsk : ((qs - k : ℕ) : ℝ) = qs - k := by rw [Nat.cast_sub hkq.le]
  have hkr : ((k - rQQ : ℕ) : ℝ) = k - rQQ := by rw [Nat.cast_sub hrQQk]
  have hkb : ((k - b : ℕ) : ℝ) = k - b := by rw [Nat.cast_sub hbk]
  set arg : ℕ := (k - b) + σ + c21' - rQQ with hargdef
  have hargr : (arg : ℝ) = (k : ℝ) - b + σ + c21' - rQQ := by
    rw [hargdef, Nat.cast_sub harg]; push_cast [hbk]; ring
  rw [hqsk] at hA1
  rw [hkr] at hB1
  push_cast at hB1
  have hab : (qs : ℝ) - k < a + b := by
    have h1 : ((qs - k : ℕ) : ℝ) < ((a + b : ℕ) : ℝ) := by exact_mod_cast hB2
    rw [hqsk] at h1; push_cast at h1; exact h1
  -- Step 5
  have hr1 : (β - θ / 2) * (r : ℝ) ≤ rQQ := by rw [hβr]; linarith [hG0 rQQ]
  have hr2 : (β - θ / 2) * (r : ℝ) ≤ ((k - rQQ : ℕ) : ℝ) := by
    rw [hβr, hkr]; linarith [hG0 (k - rQQ)]
  have hG1 := g_ge hα0 hc0.le hβθ hr1
  have hG2 := g_ge hα0 hc0.le hβθ hr2
  rw [hu] at hG1 hG2
  have hBθ : (β - η / 2) ^ α * W ≤ (β - θ / 2) ^ α * W :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hβη.le (by linarith) hα0.le) hW.le
  have T3W : W < 2 * ((β - η / 2) ^ α * W) := by
    have h := mul_lt_mul_of_pos_right T3 hW
    rw [one_mul, mul_assoc] at h
    exact h
  -- Step 6: `b < k`
  have hbk' : 0 < k - b := by
    have h1 : (b : ℝ) < k := by linarith [hG0 (k - rQQ), (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    have : b < k := by exact_mod_cast h1
    omega
  -- Steps 7–8
  have hlift' : (rmin : ℝ) + 2 * (c12 + (((k - b : ℕ) : ℝ) + σ)) + rR ≤ r + (p + (k + a)) := by
    exact_mod_cast hlift
  rw [hkb] at hlift'
  have hcov' : (qs : ℝ) - k ≤ ((k : ℝ) - b) + pc + qc := by
    have h1 : ((qs - k : ℕ) : ℝ) ≤ ((k - b + pc + qc : ℕ) : ℝ) := by exact_mod_cast hcov
    rw [hqsk] at h1; push_cast [hbk] at h1; exact h1
  have hqc' : (qc : ℝ) ≤ 2 * c21' := by exact_mod_cast hqc
  have hF' : (c12' : ℝ) + c21' ≤ σ := by exact_mod_cast hF
  have hσ' : (σ : ℝ) ≤ rQQ := by exact_mod_cast hσ
  have hsum : (β - u - θ / 2) * (r : ℝ) ≤ ((c12' + arg : ℕ) : ℝ) := by
    push_cast; rw [hargr, hβur]; linarith [hG0 c12']
  have hG3 := g_ge hα0 hc0.le hβu hsum
  rw [hu] at hG3
  have hsub : gF c α (c12' + arg) ≤ gF c α c12' + gF c α arg := by
    unfold gF; push_cast
    have := Real.rpow_add_le_add_rpow (Nat.cast_nonneg c12') (Nat.cast_nonneg arg) hα0.le hα1.le
    have h2 := mul_le_mul_of_nonneg_left this hc0.le
    rw [mul_add] at h2
    exact h2
  -- Step 9
  have hD' : (qs : ℝ) < k + pc + nB := by exact_mod_cast hD (by omega)
  rw [hargr] at hnB
  have hθ2 : 0 ≤ θ / 2 := by positivity
  have hs1 : β ^ α * W ≤ (β - θ / 2) ^ α * W + (θ / 2) ^ α * W := by
    have := Real.rpow_add_le_add_rpow hβθ hθ2 hα0.le hα1.le
    rw [sub_add_cancel] at this
    have h2 := mul_le_mul_of_nonneg_right this hW.le
    rw [add_mul] at h2
    exact h2
  have hs2 : (β - u) ^ α * W ≤ (β - u - θ / 2) ^ α * W + (θ / 2) ^ α * W := by
    have := Real.rpow_add_le_add_rpow hβu hθ2 hα0.le hα1.le
    rw [sub_add_cancel] at this
    have h2 := mul_le_mul_of_nonneg_right this hW.le
    rw [add_mul] at h2
    exact h2
  have hs3 : (θ / 2) ^ α * W ≤ θ ^ α * W :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hθ2 (by linarith) hα0.le) hW.le
  have T4W : 4 * W + γ * W - 5 * (β ^ α * W) - (β - u) ^ α * W < 0 := by
    have h := mul_neg_of_neg_of_pos T4 hW
    have e : (4 + γ - 5 * β ^ α - (β - u) ^ α) * W =
        4 * W + γ * W - 5 * (β ^ α * W) - (β - u) ^ α * W := by ring
    rw [← e]
    exact h
  linarith [hG0 c12', hG0 arg, (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]

end PaperVII
