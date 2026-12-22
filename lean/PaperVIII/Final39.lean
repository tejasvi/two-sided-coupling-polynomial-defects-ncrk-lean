import PaperVIII.Chain2
import PaperVIII.Thr39
import PaperVIII.StepGen
import PaperVIII.Core2

/-!
# Paper VIII, Theorem 1.2 (2): the contradiction in the induction step

`final39` is the end of the proof of Theorem 1.2 (2) at `α = 39/100` for a minimal counterexample at rank
`r > 4096` (Section 4, part (2)). Its inputs are the induction hypothesis (for the predicates `Realizes` and
`PaperVII.Realized`), the bounds of Steps 1–3 for the maximal-`q₁` compression (`step_gen2`: `2v₁ − q₁ < AW − T`,
`r_Q − (min(c₄', r_Q) + c_{QQ}) < AW − T`, `2u₁ − p₁ < BW + T`, `β_R r < u₁ + v₁`, with `W = u r`), the imbalance
cap (`tcap_bound`, display (10)) and the data of Proposition 2.2 for `Q₀` with the lifted inequality
(`core_numbers2`).

* `fin39_pre` — with `v = v₁/r`, `w = u₁/r` and `t = T/W`: `t ≤ 0.152`, `v < 0.1076`, `w < 0.2386` and
  `v + w > β_R`.
* `fin39_bounds` — with `X = (B + t)u`: `g(r_{QQ}), g(u₁ − r_{QQ}) ≥ ((w − X)/2)^α W`,
  `g(c₁₂' + arg) ≥ ((w − 3X)/2)^α W` and `b < u₁`, from the data of Proposition 2.2 and `g(m) ≥ x^α W` for
  `m ≥ x r`.
* `final39` — the chain `chain4` then gives `2v^α + 5((w − X)/2)^α + ((w − 3X)/2)^α < 2A + 4B + 2t`, which
  `contra39` refutes.
-/

open PaperIII

namespace PaperVIII

variable {K : Type*} [Field K]

/-- `(v₁/r)^α · c r^α = c v₁^α`. -/
theorem gpow_div {c α : ℝ} {v r : ℝ} (hv : 0 ≤ v) (hr : 0 < r) :
    (v / r) ^ α * (c * r ^ α) = gpow c α v := by
  rw [Real.div_rpow hv hr.le, gpow]
  have : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  field_simp

/-- **Steps 1–3 at `α = 39/100`, in the scale `r`** (see the module docstring), with `T = max(0, 2 r_R − r)`
and `W = u r`. -/
theorem fin39_pre {c u : ℝ} (hu0 : 0 < u) (hu : u ≤ 313 / 100000) {r : ℕ} (hr : 1 ≤ r)
    (hW : c * (r : ℝ) ^ (39 / 100 : ℝ) = u * r) {rR p₁ q₁ u₁ v₁ : ℕ}
    (hv : (q₁ : ℝ) + gpow c (39 / 100) v₁ ≤ 2 * v₁) (hu1 : (p₁ : ℝ) + gpow c (39 / 100) u₁ ≤ 2 * u₁)
    (hc2 : 2 * (v₁ : ℝ) - q₁ <
      (1 - ((1 - 2 * u) / 4) ^ (39 / 100 : ℝ)) * (u * r) - max 0 (2 * (rR : ℝ) - r))
    (hc4 : 2 * (u₁ : ℝ) - p₁ < (1 - ((1 - 3 * u) / 4) ^ (39 / 100 : ℝ)) * (u * r) + max 0 (2 * (rR : ℝ) - r))
    (hc5 : (1 - 3 * u) / 4 * (r : ℝ) < u₁ + v₁)
    (hcap : 5 * max 0 (2 * (rR : ℝ) - r) + 6 * max 0 ((r : ℝ) / 2 - rR) <
      (4 + (1 - ((1 - u) / 2) ^ (39 / 100 : ℝ)) - 5 * (1 / 4 - 3 / 4 * u) ^ (39 / 100 : ℝ) -
        ((1 / 4 - 3 / 4 * u) - u) ^ (39 / 100 : ℝ)) * (u * r)) :
    max 0 (2 * (rR : ℝ) - r) / (u * r) ≤ 152 / 1000 ∧ (v₁ : ℝ) / r < 1076 / 10000 ∧
      (u₁ : ℝ) / r < 2386 / 10000 ∧ (1 - 3 * u) / 4 < (v₁ : ℝ) / r + (u₁ : ℝ) / r := by
  obtain ⟨-, -, -, hγ, hh0, hA, hB, -⟩ := thr39 hu0 hu
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hWpos : 0 < u * (r : ℝ) := mul_pos hu0 hr0
  have hT0 : 0 ≤ max 0 (2 * (rR : ℝ) - r) := le_max_left _ _
  have hφ0 : 0 ≤ max 0 ((r : ℝ) / 2 - rR) := le_max_left _ _
  -- `T ≤ 0.152 W` from the imbalance cap
  have hT : max 0 (2 * (rR : ℝ) - r) ≤ 152 / 1000 * (u * r) := by
    have h6 : (4 + (1 - ((1 - u) / 2) ^ (39 / 100 : ℝ)) - 5 * (1 / 4 - 3 / 4 * u) ^ (39 / 100 : ℝ) -
        ((1 / 4 - 3 / 4 * u) - u) ^ (39 / 100 : ℝ)) ≤ 7596 / 10000 := by linarith
    have h7 := mul_le_mul_of_nonneg_right h6 hWpos.le
    linarith
  -- `v^α < A` and `w^α < B + 0.152`
  have hgv : ((v₁ : ℝ) / r) ^ (39 / 100 : ℝ) * (u * r) = gpow c (39 / 100) v₁ := by
    rw [← hW]; exact gpow_div (Nat.cast_nonneg _) hr0
  have hgu : ((u₁ : ℝ) / r) ^ (39 / 100 : ℝ) * (u * r) = gpow c (39 / 100) u₁ := by
    rw [← hW]; exact gpow_div (Nat.cast_nonneg _) hr0
  have hv' : ((v₁ : ℝ) / r) ^ (39 / 100 : ℝ) < 4191 / 10000 := by
    have h1 := mul_le_mul_of_nonneg_right hA hWpos.le
    have h2 : ((v₁ : ℝ) / r) ^ (39 / 100 : ℝ) * (u * r) < 4191 / 10000 * (u * r) := by linarith
    exact lt_of_mul_lt_mul_right h2 hWpos.le
  have hw' : ((u₁ : ℝ) / r) ^ (39 / 100 : ℝ) < 5718 / 10000 := by
    have h1 := mul_le_mul_of_nonneg_right hB hWpos.le
    have h2 : ((u₁ : ℝ) / r) ^ (39 / 100 : ℝ) * (u * r) < 5718 / 10000 * (u * r) := by linarith
    exact lt_of_mul_lt_mul_right h2 hWpos.le
  refine ⟨by rw [div_le_iff₀ hWpos]; exact hT, v_lt_39 hv', w_lt_39 hw', ?_⟩
  rw [← add_div, lt_div_iff₀ hr0]
  linarith

/-- **The lower bounds of item 4** at `α = 39/100` (see the module docstring), with `W = u r`. -/
theorem fin39_bounds {c u B t w : ℝ} (hc0 : 0 < c) (hu0 : 0 < u) (hu : u ≤ 313 / 100000) {r : ℕ}
    (hr : 1 ≤ r) (hW : c * (r : ℝ) ^ (39 / 100 : ℝ) = u * r) (hB : B ≤ 4198 / 10000) (hB0 : 0 ≤ B)
    (ht0 : 0 ≤ t) (ht : t ≤ 152 / 1000) {u₁ p₁ rQQ a b σ c12' c21' pc qc : ℕ}
    (hw : (u₁ : ℝ) = w * r) (hwlow : 14 / 100 < w)
    (hgp : 2 * (u₁ : ℝ) - p₁ < (B + t) * (u * r)) (hup : u₁ < p₁) (hrQQ : rQQ ≤ u₁)
    (hA1 : ((p₁ - u₁ : ℕ) : ℝ) ≤ 2 * rQQ - PaperVII.gF c (39 / 100) rQQ)
    (hB1 : ((a + b : ℕ) : ℝ) ≤ 2 * ((u₁ - rQQ : ℕ) : ℝ) - PaperVII.gF c (39 / 100) (u₁ - rQQ))
    (g5 : p₁ - u₁ < a + b) (g6 : b ≤ u₁) (g10 : c12' + c21' ≤ σ) (g12 : p₁ - u₁ ≤ (u₁ - b) + pc + qc)
    (g14 : rQQ ≤ (u₁ - b) + σ + c21')
    (hpc : (pc : ℝ) ≤ 2 * c12' - PaperVII.gF c (39 / 100) c12') (hqc : (qc : ℝ) ≤ 2 * c21') :
    ((w - (B + t) * u) / 2) ^ (39 / 100 : ℝ) * (u * r) ≤ PaperVII.gF c (39 / 100) rQQ ∧
    ((w - (B + t) * u) / 2) ^ (39 / 100 : ℝ) * (u * r) ≤ PaperVII.gF c (39 / 100) (u₁ - rQQ) ∧
    ((w - 3 * ((B + t) * u)) / 2) ^ (39 / 100 : ℝ) * (u * r) ≤
      PaperVII.gF c (39 / 100) (c12' + ((u₁ - b) + σ + c21' - rQQ)) ∧ b < u₁ := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hX0 : 0 ≤ (B + t) * u := mul_nonneg (by linarith) hu0.le
  have hX : (B + t) * u ≤ 18 / 10000 := by
    have h1 : (B + t) * u ≤ (4198 / 10000 + 152 / 1000) * (313 / 100000) :=
      mul_le_mul (by linarith) hu hu0.le (by norm_num)
    linarith
  have hXr : (B + t) * (u * r) = (B + t) * u * r := by ring
  have hq : ((p₁ - u₁ : ℕ) : ℝ) = p₁ - u₁ := Nat.cast_sub hup.le
  have hkr : ((u₁ - rQQ : ℕ) : ℝ) = u₁ - rQQ := Nat.cast_sub hrQQ
  have hab : ((a + b : ℕ) : ℝ) = a + b := Nat.cast_add a b
  have h5 : (p₁ : ℝ) - u₁ < a + b := by
    have : ((p₁ - u₁ : ℕ) : ℝ) < ((a + b : ℕ) : ℝ) := by exact_mod_cast g5
    rw [hq, hab] at this
    exact this
  rw [hq] at hA1
  rw [hkr, hab] at hB1
  have hG0 := PaperVII.gF_nonneg (α := 39 / 100) hc0.le rQQ
  have hG0' := PaperVII.gF_nonneg (α := 39 / 100) hc0.le (u₁ - rQQ)
  -- `r_{QQ} ≥ (w − X) r/2` and `u₁ − r_{QQ} ≥ (w − X) r/2`
  have hlow1 : (w - (B + t) * u) / 2 * (r : ℝ) ≤ rQQ := by
    have e2 : (w - (B + t) * u) / 2 * (r : ℝ) = (w * r - (B + t) * u * r) / 2 := by ring
    rw [e2, ← hw, ← hXr]
    linarith
  have hlow2 : (w - (B + t) * u) / 2 * (r : ℝ) ≤ ((u₁ - rQQ : ℕ) : ℝ) := by
    rw [hkr]
    have e2 : (w - (B + t) * u) / 2 * (r : ℝ) = (w * r - (B + t) * u * r) / 2 := by ring
    rw [e2, ← hw, ← hXr]
    linarith
  have hx1 : 0 ≤ (w - (B + t) * u) / 2 := by linarith
  have hG1 := PaperVII.g_ge (α := 39 / 100) (by norm_num) hc0.le hx1 hlow1
  have hG2 := PaperVII.g_ge (α := 39 / 100) (by norm_num) hc0.le hx1 hlow2
  rw [hW] at hG1 hG2
  -- `b < u₁`
  have haux : B + t < 2 * ((w - (B + t) * u) / 2) ^ (39 / 100 : ℝ) := by
    have h1 : ((138 / 1000 : ℝ) / 2) ^ (39 / 100 : ℝ) ≤ ((w - (B + t) * u) / 2) ^ (39 / 100 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    have h2 : (352 / 1000 : ℝ) ≤ ((138 / 1000 : ℝ) / 2) ^ (39 / 100 : ℝ) :=
      le_rpow39 (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hbu : b < u₁ := by
    have k1 : (B + t) * (u * r) < (((w - (B + t) * u) / 2) ^ (39 / 100 : ℝ) +
        ((w - (B + t) * u) / 2) ^ (39 / 100 : ℝ)) * (u * r) := by
      have := mul_lt_mul_of_pos_right haux (mul_pos hu0 hr0)
      linarith
    have hab' : (a : ℝ) + b < u₁ := by linarith
    have : (b : ℝ) < u₁ := by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    exact_mod_cast this
  -- `c₁₂' + arg ≥ (w − 3X) r/2`
  have harglow : (w - 3 * ((B + t) * u)) / 2 * (r : ℝ) ≤
      ((c12' + ((u₁ - b) + σ + c21' - rQQ) : ℕ) : ℝ) := by
    have hub : ((u₁ - b : ℕ) : ℝ) = u₁ - b := Nat.cast_sub g6
    have h12 : ((p₁ - u₁ : ℕ) : ℝ) ≤ (((u₁ - b) + pc + qc : ℕ) : ℝ) := by exact_mod_cast g12
    have e1 : (((u₁ - b) + pc + qc : ℕ) : ℝ) = (u₁ : ℝ) - b + pc + qc := by
      push_cast [hub]
      try ring
    have e2 : ((c12' + ((u₁ - b) + σ + c21' - rQQ) : ℕ) : ℝ) =
        (c12' : ℝ) + ((u₁ : ℝ) - b + σ + c21' - rQQ) := by
      rw [Nat.cast_add, Nat.cast_sub g14]
      push_cast [hub]
      try ring
    rw [hq, e1] at h12
    rw [e2]
    have hF' : (c12' : ℝ) + c21' ≤ σ := by exact_mod_cast g10
    have hpc' : (pc : ℝ) ≤ 2 * c12' := by
      have := PaperVII.gF_nonneg (α := 39 / 100) hc0.le c12'
      linarith
    have e3 : (w - 3 * ((B + t) * u)) / 2 * (r : ℝ) =
        (w * r - (B + t) * u * r) / 2 - (B + t) * u * r := by ring
    rw [e3, ← hw, ← hXr]
    rw [hkr] at hlow2
    have e4 : (w - (B + t) * u) / 2 * (r : ℝ) = (w * r - (B + t) * u * r) / 2 := by ring
    rw [e4, ← hw, ← hXr] at hlow2
    linarith
  have hx3 : 0 ≤ (w - 3 * ((B + t) * u)) / 2 := by linarith
  have hG3 := PaperVII.g_ge (α := 39 / 100) (by norm_num) hc0.le hx3 harglow
  rw [hW] at hG3
  exact ⟨hG1, hG2, hG3, hbu⟩

/-- **The contradiction in the induction step of Theorem 1.2 (2)** (see the module docstring). -/
theorem final39 {c u : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hu0 : 0 < u) (hu : u ≤ 313 / 100000) {r : ℕ}
    (hr : 1 ≤ r) (hW : c * (r : ℝ) ^ (39 / 100 : ℝ) = u * r)
    (hIH : ∀ a n : ℕ, Realizes K a n → a < r → (n : ℝ) + gpow c (39 / 100) a ≤ 2 * a)
    (hIH7 : ∀ t s : ℕ, t < r → PaperVII.Realized K t s → (s : ℝ) ≤ 2 * t - PaperVII.gF c (39 / 100) t)
    {rR rQ nQ p₁ q₁ u₁ v₁ cQQ : ℕ}
    (hzu : Realizes K u₁ p₁) (hzv : Realizes K v₁ q₁) (hu₁r : u₁ < r) (hv₁r : v₁ < r)
    (hc2 : 2 * (v₁ : ℝ) - q₁ <
      (1 - ((1 - 2 * u) / 4) ^ (39 / 100 : ℝ)) * (u * r) - max 0 (2 * (rR : ℝ) - r))
    (hc4 : 2 * (u₁ : ℝ) - p₁ < (1 - ((1 - 3 * u) / 4) ^ (39 / 100 : ℝ)) * (u * r) + max 0 (2 * (rR : ℝ) - r))
    (hc5 : (1 - 3 * u) / 4 * (r : ℝ) < u₁ + v₁)
    (hcap : 5 * max 0 (2 * (rR : ℝ) - r) + 6 * max 0 ((r : ℝ) / 2 - rR) <
      (4 + (1 - ((1 - u) / 2) ^ (39 / 100 : ℝ)) - 5 * (1 / 4 - 3 / 4 * u) ^ (39 / 100 : ℝ) -
        ((1 / 4 - 3 / 4 * u) - u) ^ (39 / 100 : ℝ)) * (u * r))
    (hlift3 : ∀ c₄' : ℕ, Realizes K c₄' (nQ - rQ) →
      (rQ : ℝ) - (((min c₄' rQ : ℕ) : ℝ) + cQQ) <
        (1 - ((1 - 2 * u) / 4) ^ (39 / 100 : ℝ)) * (u * r) - max 0 (2 * (rR : ℝ) - r))
    (hextra : 1 ≤ u₁ → u₁ < p₁ → ∃ (rQQ a b σ c12' c21' pc qc cR cB nB c₄' : ℕ),
        PaperVII.Realized K rQQ (p₁ - u₁) ∧ 1 ≤ rQQ ∧ PaperVII.Realized K cR (a + b) ∧ cR + rQQ ≤ u₁ ∧
        p₁ - u₁ < a + b ∧ b ≤ u₁ ∧ σ ≤ rQQ ∧ PaperVII.Realized K c12' pc ∧ PaperVII.Realized K c21' qc ∧
        c12' + c21' ≤ σ ∧ c12' + c21' ≤ b ∧ p₁ - u₁ ≤ (u₁ - b) + pc + qc ∧ PaperVII.Realized K cB nB ∧
        cB + rQQ ≤ (u₁ - b) + σ + c21' ∧ (0 < (u₁ - b) + pc → p₁ < u₁ + pc + nB) ∧
        Realizes K c₄' (nQ - rQ) ∧ c₄' + cQQ + 2 * (v₁ + ((u₁ - b) + σ)) ≤ rQ + (q₁ + (u₁ + a))) :
    False := by
  obtain ⟨-, -, -, -, -, hA, hB, hβ⟩ := thr39 hu0 hu
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hWpos : 0 < u * (r : ℝ) := mul_pos hu0 hr0
  have hv := hIH v₁ q₁ hzv hv₁r
  have hu1 := hIH u₁ p₁ hzu hu₁r
  obtain ⟨ht, hvlt, hwlt, hvw⟩ := fin39_pre hu0 hu hr hW hv hu1 hc2 hc4 hc5 hcap
  have hgvW : ((v₁ : ℝ) / r) ^ (39 / 100 : ℝ) * (u * r) = gpow c (39 / 100) v₁ := by
    rw [← hW]; exact gpow_div (Nat.cast_nonneg _) hr0
  have hw : (u₁ : ℝ) = (u₁ : ℝ) / r * r := (div_mul_cancel₀ _ hr0.ne').symm
  have hTt : max 0 (2 * (rR : ℝ) - r) = max 0 (2 * (rR : ℝ) - r) / (u * r) * (u * r) :=
    (div_mul_cancel₀ _ hWpos.ne').symm
  have hT0 : 0 ≤ max 0 (2 * (rR : ℝ) - r) := le_max_left _ _
  set T := max 0 (2 * (rR : ℝ) - r) with hTdef
  set A := 1 - ((1 - 2 * u) / 4) ^ (39 / 100 : ℝ) with hAdef
  set B := 1 - ((1 - 3 * u) / 4) ^ (39 / 100 : ℝ) with hBdef
  set t := T / (u * r) with htdef
  set v := (v₁ : ℝ) / r with hvdef
  set w := (u₁ : ℝ) / r with hwdef
  have ht0 : 0 ≤ t := div_nonneg hT0 hWpos.le
  have hB0 : 0 ≤ B := by
    have := Real.rpow_le_one (x := (1 - 3 * u) / 4) (by linarith) (by linarith)
      (by norm_num : (0 : ℝ) ≤ 39 / 100)
    linarith
  have hwlow : 14 / 100 < w := by linarith
  have hgp : 2 * (u₁ : ℝ) - p₁ < (B + t) * (u * r) := by rw [add_mul, ← hTt]; exact hc4
  have hX : (B + t) * u ≤ 18 / 10000 := by
    have h1 : (B + t) * u ≤ (4198 / 10000 + 152 / 1000) * (313 / 100000) :=
      mul_le_mul (by linarith) hu hu0.le (by norm_num)
    linarith
  -- `1 ≤ u₁ < p₁`
  have hu1pos : 1 ≤ u₁ := by
    have : (0 : ℝ) < u₁ := by rw [hw]; exact mul_pos (by linarith) hr0
    exact_mod_cast this
  have hup : u₁ < p₁ := by
    have h1 : (B + t) * u * r ≤ 18 / 10000 * r := mul_le_mul_of_nonneg_right hX hr0.le
    have h2 : 14 / 100 * (r : ℝ) < w * r := mul_lt_mul_of_pos_right hwlow hr0
    have e : (B + t) * (u * r) = (B + t) * u * r := by ring
    have : (u₁ : ℝ) < p₁ := by linarith
    exact_mod_cast this
  -- the data of Proposition 2.2 for `Q₀`, through the induction hypothesis
  obtain ⟨rQQ, a, b, σ, c12', c21', pc, qc, cR, cB, nB, c₄', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12,
    g13, g14, g15, g16, g17⟩ := hextra hu1pos hup
  have hA1 := hIH7 _ _ (by omega) g1
  have hB1 : ((a + b : ℕ) : ℝ) ≤ 2 * ((u₁ - rQQ : ℕ) : ℝ) - PaperVII.gF c (39 / 100) (u₁ - rQQ) :=
    (hIH7 _ _ (by omega) g3).trans (PaperVII.F_mono (by norm_num) (by norm_num) hc0.le hc1 (by omega))
  have hpc := hIH7 _ _ (by omega) g8
  have hqc : (qc : ℝ) ≤ 2 * c21' := by
    have := hIH7 _ _ (by omega) g9
    have h0 := PaperVII.gF_nonneg (α := 39 / 100) hc0.le c21'
    linarith
  have hnB : (nB : ℝ) ≤ 2 * (((u₁ - b) + σ + c21' - rQQ : ℕ) : ℝ) -
      PaperVII.gF c (39 / 100) ((u₁ - b) + σ + c21' - rQQ) :=
    (hIH7 _ _ (by omega) g13).trans (PaperVII.F_mono (by norm_num) (by norm_num) hc0.le hc1 (by omega))
  obtain ⟨hG1, hG2, hG3, hbu⟩ := fin39_bounds hc0 hu0 hu hr hW hB hB0 ht0 ht hw hwlow hgp hup (by omega)
    hA1 hB1 g5 g6 g10 g12 (by omega) hpc hqc
  -- the lifted inequality in the form of `chain4`, and the chain
  set D : ℝ := ((rQ : ℝ) - (((min c₄' rQ : ℕ) : ℝ) + cQQ)) - (2 * (v₁ : ℝ) - q₁) with hDdef
  have hlift : 2 * (((u₁ - b : ℕ) : ℝ) + σ) ≤ u₁ + a + D := by
    have hm : ((min c₄' rQ : ℕ) : ℝ) ≤ c₄' := by exact_mod_cast min_le_left c₄' rQ
    have h17 : (c₄' : ℝ) + cQQ + 2 * (v₁ + (((u₁ - b : ℕ) : ℝ) + σ)) ≤ rQ + (q₁ + (u₁ + a)) := by
      exact_mod_cast g17
    rw [hDdef]
    linarith
  have hch := chain4 (α := 39 / 100) (c := c) (by norm_num) (by norm_num) hc0.le (k := u₁) (qs := p₁)
    (rQQ := rQQ) (a := a) (b := b) (σ := σ) (c12' := c12') (c21' := c21') (pc := pc) (nB := nB) (D := D)
    hA1 hB1 hup (by omega) g6 hpc g10 (by omega) hnB (g15 (by omega)) hlift
  -- the final inequality, divided by `W = u r`
  have hl3 := hlift3 c₄' g16
  have hfin : 2 * v ^ (39 / 100 : ℝ) + 5 * ((w - (B + t) * u) / 2) ^ (39 / 100 : ℝ) +
      ((w - 3 * ((B + t) * u)) / 2) ^ (39 / 100 : ℝ) < 2 * A + 4 * B + 2 * t := by
    have key : (2 * v ^ (39 / 100 : ℝ) + 5 * ((w - (B + t) * u) / 2) ^ (39 / 100 : ℝ) +
        ((w - 3 * ((B + t) * u)) / 2) ^ (39 / 100 : ℝ)) * (u * r) < (2 * A + 4 * B + 2 * t) * (u * r) := by
      linarith
    exact lt_of_mul_lt_mul_right key hWpos.le
  exact contra39 hu0 hu hA hB hβ ht hvlt hwlt hvw (by linarith) hfin

end PaperVIII
