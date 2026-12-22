import PaperVIII.Final39

/-!
# Paper VIII, Theorem 1.2 (2): the contradiction in the induction step for a general exponent

The argument of `Final39.lean` with the explicit numbers replaced by a package of constants
`β̄, Ā, B̄, t̄, X̄` (`ContraPack`): with `φ̄(s) = 2s^α + 5((β̄ − X̄ − s)/2)^α + ((β̄ − 3X̄ − s)/2)^α` (`phiGen`),
`v_hi = Ā^{1/α}`, `v_lo = β̄ − (B̄ + t̄)^{1/α}` and `w_lo = β̄ − v_hi`, the package requires `0 ≤ v_lo`,
`3X̄ < w_lo`, `B̄ + t̄ < 2((w_lo − X̄)/2)^α` and `2Ā + 4B̄ + 2t̄ < φ̄(v_lo), φ̄(v_hi)` (the explicit forms of the
paper's (11) and (12), with `v_lo ≥ 0` in place of `max(0, ·)`).

* `contraGen` — the concavity argument: `φ̄(v) < 2Ā + 4B̄ + 2t̄` is impossible for `v_lo < v < v_hi`.
* `finGen_pre`, `finGen_bounds`, `finalGen` — `fin39_pre`, `fin39_bounds` and `final39` for a general exponent
  `0 < α < 1`, given the package and, at the given `u`, the bounds `β_R ≥ β̄`, `A ≤ Ā`, `B ≤ B̄`, `0 ≤ B`,
  `t_cap ≤ t̄` and `(B̄ + t̄) u ≤ X̄`.
-/

open PaperIII

namespace PaperVIII

variable {K : Type*} [Field K]

/-- `φ̄(s) = 2s^α + 5((β − X − s)/2)^α + ((β − 3X − s)/2)^α`. -/
noncomputable def phiGen (α β X s : ℝ) : ℝ :=
  2 * s ^ α + 5 * ((β - X - s) / 2) ^ α + ((β - 3 * X - s) / 2) ^ α

/-- The constants of the contradiction (the explicit forms of the paper's (11) and (12), with `v_lo ≥ 0` in place
of `max(0, ·)`). -/
structure ContraPack (α β A B t X : ℝ) : Prop where
  hX : 0 ≤ X
  hA : 0 < A
  hBt : 0 < B + t
  hvlo : 0 ≤ β - (B + t) ^ (1 / α)
  hw : 3 * X < β - A ^ (1 / α)
  haux : B + t < 2 * ((β - A ^ (1 / α) - X) / 2) ^ α
  hlo : 2 * A + 4 * B + 2 * t < phiGen α β X (β - (B + t) ^ (1 / α))
  hhi : 2 * A + 4 * B + 2 * t < phiGen α β X (A ^ (1 / α))

/-- `x^α < M` with `x ≥ 0` gives `x < M^{1/α}`. -/
theorem lt_rpow_one_div {x M α : ℝ} (hx : 0 ≤ x) (hα : 0 < α) (h : x ^ α < M) : x < M ^ (1 / α) := by
  have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hx α) h (one_div_pos.mpr hα)
  rwa [← Real.rpow_mul hx, mul_one_div_cancel hα.ne', Real.rpow_one] at h2

/-- **The concavity argument** (see the module docstring). -/
theorem contraGen {α β A B t X v w X' : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hP : ContraPack α β A B t X)
    (hvlo : β - (B + t) ^ (1 / α) < v) (hvhi : v < A ^ (1 / α)) (hw : β - v < w) (hX0 : 0 ≤ X') (hXX : X' ≤ X)
    (hchain : 2 * v ^ α + 5 * ((w - X') / 2) ^ α + ((w - 3 * X') / 2) ^ α < 2 * A + 4 * B + 2 * t) : False := by
  have hα0' : 0 ≤ α := hα0.le
  have hXn := hP.hX
  have hwP := hP.hw
  have hm1 : ((β - X - v) / 2) ^ α ≤ ((w - X') / 2) ^ α :=
    Real.rpow_le_rpow (by linarith) (by linarith) hα0'
  have hm2 : ((β - 3 * X - v) / 2) ^ α ≤ ((w - 3 * X') / 2) ^ α :=
    Real.rpow_le_rpow (by linarith) (by linarith) hα0'
  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) (β - 3 * X)) (phiGen α β X) := by
    have c1 : ConcaveOn ℝ (Set.Icc (0 : ℝ) (β - 3 * X)) (fun s : ℝ => (2 : ℝ) • s ^ α) :=
      ((Real.concaveOn_rpow hα0' hα1).subset Set.Icc_subset_Ici_self (convex_Icc _ _)).smul
        (show (0 : ℝ) ≤ 2 by norm_num)
    have c2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) (β - 3 * X)) (fun s : ℝ => (5 : ℝ) • ((β - X - s) / 2) ^ α) :=
      ((concaveOn_rpow_half_sub (c := β - X) hα0' hα1).subset
        (fun s hs => by simp only [Set.mem_Icc, Set.mem_Iic] at hs ⊢; linarith) (convex_Icc _ _)).smul
        (show (0 : ℝ) ≤ 5 by norm_num)
    have c3 : ConcaveOn ℝ (Set.Icc (0 : ℝ) (β - 3 * X)) (fun s : ℝ => ((β - 3 * X - s) / 2) ^ α) :=
      (concaveOn_rpow_half_sub (c := β - 3 * X) hα0' hα1).subset
        (fun s hs => by simp only [Set.mem_Icc, Set.mem_Iic] at hs ⊢; linarith) (convex_Icc _ _)
    refine ((c1.add c2).add c3).congr ?_
    intro s _
    simp only [phiGen, Pi.add_apply, smul_eq_mul]
  have hlo_mem : β - (B + t) ^ (1 / α) ∈ Set.Icc (0 : ℝ) (β - 3 * X) := ⟨hP.hvlo, by linarith⟩
  have hhi_mem : A ^ (1 / α) ∈ Set.Icc (0 : ℝ) (β - 3 * X) :=
    ⟨Real.rpow_nonneg hP.hA.le _, by linarith⟩
  have hmin := hconc.min_le_of_mem_Icc hlo_mem hhi_mem ⟨hvlo.le, hvhi.le⟩
  have hφv : 2 * A + 4 * B + 2 * t < phiGen α β X v := lt_of_lt_of_le (lt_min hP.hlo hP.hhi) hmin
  unfold phiGen at hφv
  linarith

/-- Steps 1–3 for a general exponent, in the scale `r` (the analogue of `fin39_pre`). -/
theorem finGen_pre {c u α Ab Bb tb : ℝ} (hα0 : 0 < α) (hu0 : 0 < u) {r : ℕ} (hr : 1 ≤ r)
    (hW : c * (r : ℝ) ^ α = u * r) {rR p₁ q₁ u₁ v₁ : ℕ}
    (hv : (q₁ : ℝ) + gpow c α v₁ ≤ 2 * v₁) (hu1 : (p₁ : ℝ) + gpow c α u₁ ≤ 2 * u₁)
    (hc2 : 2 * (v₁ : ℝ) - q₁ < (1 - ((1 - 2 * u) / 4) ^ α) * (u * r) - max 0 (2 * (rR : ℝ) - r))
    (hc4 : 2 * (u₁ : ℝ) - p₁ < (1 - ((1 - 3 * u) / 4) ^ α) * (u * r) + max 0 (2 * (rR : ℝ) - r))
    (hcap : 5 * max 0 (2 * (rR : ℝ) - r) + 6 * max 0 ((r : ℝ) / 2 - rR) <
      (4 + (1 - ((1 - u) / 2) ^ α) - 5 * (1 / 4 - 3 / 4 * u) ^ α - ((1 / 4 - 3 / 4 * u) - u) ^ α) * (u * r))
    (hA : 1 - ((1 - 2 * u) / 4) ^ α ≤ Ab) (hB : 1 - ((1 - 3 * u) / 4) ^ α ≤ Bb)
    (ht : (4 + (1 - ((1 - u) / 2) ^ α) - 5 * (1 / 4 - 3 / 4 * u) ^ α - ((1 / 4 - 3 / 4 * u) - u) ^ α) / 5 ≤ tb) :
    max 0 (2 * (rR : ℝ) - r) / (u * r) ≤ tb ∧ (v₁ : ℝ) / r < Ab ^ (1 / α) ∧
      (u₁ : ℝ) / r < (Bb + tb) ^ (1 / α) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hWpos : 0 < u * (r : ℝ) := mul_pos hu0 hr0
  have hT0 : 0 ≤ max 0 (2 * (rR : ℝ) - r) := le_max_left _ _
  have hφ0 : 0 ≤ max 0 ((r : ℝ) / 2 - rR) := le_max_left _ _
  have hT : max 0 (2 * (rR : ℝ) - r) ≤ tb * (u * r) := by
    have h7 := mul_le_mul_of_nonneg_right ht hWpos.le
    have e : (4 + (1 - ((1 - u) / 2) ^ α) - 5 * (1 / 4 - 3 / 4 * u) ^ α - ((1 / 4 - 3 / 4 * u) - u) ^ α) / 5 *
        (u * r) = (4 + (1 - ((1 - u) / 2) ^ α) - 5 * (1 / 4 - 3 / 4 * u) ^ α - ((1 / 4 - 3 / 4 * u) - u) ^ α) *
        (u * r) / 5 := by ring
    rw [e] at h7
    linarith
  have hgv : ((v₁ : ℝ) / r) ^ α * (u * r) = gpow c α v₁ := by
    rw [← hW]; exact gpow_div (Nat.cast_nonneg _) hr0
  have hgu : ((u₁ : ℝ) / r) ^ α * (u * r) = gpow c α u₁ := by
    rw [← hW]; exact gpow_div (Nat.cast_nonneg _) hr0
  have hv' : ((v₁ : ℝ) / r) ^ α < Ab := by
    have h1 := mul_le_mul_of_nonneg_right hA hWpos.le
    have h2 : ((v₁ : ℝ) / r) ^ α * (u * r) < Ab * (u * r) := by linarith
    exact lt_of_mul_lt_mul_right h2 hWpos.le
  have hw' : ((u₁ : ℝ) / r) ^ α < Bb + tb := by
    have h1 := mul_le_mul_of_nonneg_right hB hWpos.le
    have h2 : ((u₁ : ℝ) / r) ^ α * (u * r) < (Bb + tb) * (u * r) := by linarith
    exact lt_of_mul_lt_mul_right h2 hWpos.le
  refine ⟨by rw [div_le_iff₀ hWpos]; exact hT, lt_rpow_one_div (by positivity) hα0 hv',
    lt_rpow_one_div (by positivity) hα0 hw'⟩

/-- The lower bounds of item 4 for a general exponent (the analogue of `fin39_bounds`). -/
theorem finGen_bounds {c u α B t w : ℝ} (hc0 : 0 < c) (hα0 : 0 < α) (hu0 : 0 < u) {r : ℕ}
    (hr : 1 ≤ r) (hW : c * (r : ℝ) ^ α = u * r) (hB0 : 0 ≤ B) (ht0 : 0 ≤ t)
    {u₁ p₁ rQQ a b σ c12' c21' pc qc : ℕ}
    (hw : (u₁ : ℝ) = w * r) (hwX : 3 * ((B + t) * u) < w) (haux : B + t < 2 * ((w - (B + t) * u) / 2) ^ α)
    (hgp : 2 * (u₁ : ℝ) - p₁ < (B + t) * (u * r)) (hup : u₁ < p₁) (hrQQ : rQQ ≤ u₁)
    (hA1 : ((p₁ - u₁ : ℕ) : ℝ) ≤ 2 * rQQ - PaperVII.gF c α rQQ)
    (hB1 : ((a + b : ℕ) : ℝ) ≤ 2 * ((u₁ - rQQ : ℕ) : ℝ) - PaperVII.gF c α (u₁ - rQQ))
    (g5 : p₁ - u₁ < a + b) (g6 : b ≤ u₁) (g10 : c12' + c21' ≤ σ) (g12 : p₁ - u₁ ≤ (u₁ - b) + pc + qc)
    (g14 : rQQ ≤ (u₁ - b) + σ + c21')
    (hpc : (pc : ℝ) ≤ 2 * c12' - PaperVII.gF c α c12') (hqc : (qc : ℝ) ≤ 2 * c21') :
    ((w - (B + t) * u) / 2) ^ α * (u * r) ≤ PaperVII.gF c α rQQ ∧
    ((w - (B + t) * u) / 2) ^ α * (u * r) ≤ PaperVII.gF c α (u₁ - rQQ) ∧
    ((w - 3 * ((B + t) * u)) / 2) ^ α * (u * r) ≤
      PaperVII.gF c α (c12' + ((u₁ - b) + σ + c21' - rQQ)) ∧ b < u₁ := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hX0 : 0 ≤ (B + t) * u := mul_nonneg (by linarith) hu0.le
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
  have hG0 := PaperVII.gF_nonneg (α := α) hc0.le rQQ
  have hG0' := PaperVII.gF_nonneg (α := α) hc0.le (u₁ - rQQ)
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
  have hG1 := PaperVII.g_ge (α := α) hα0 hc0.le hx1 hlow1
  have hG2 := PaperVII.g_ge (α := α) hα0 hc0.le hx1 hlow2
  rw [hW] at hG1 hG2
  have hbu : b < u₁ := by
    have k1 : (B + t) * (u * r) < (((w - (B + t) * u) / 2) ^ α + ((w - (B + t) * u) / 2) ^ α) * (u * r) := by
      have := mul_lt_mul_of_pos_right haux (mul_pos hu0 hr0)
      linarith
    have hab' : (a : ℝ) + b < u₁ := by linarith
    have : (b : ℝ) < u₁ := by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    exact_mod_cast this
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
      have := PaperVII.gF_nonneg (α := α) hc0.le c12'
      linarith
    have e3 : (w - 3 * ((B + t) * u)) / 2 * (r : ℝ) =
        (w * r - (B + t) * u * r) / 2 - (B + t) * u * r := by ring
    rw [e3, ← hw, ← hXr]
    rw [hkr] at hlow2
    have e4 : (w - (B + t) * u) / 2 * (r : ℝ) = (w * r - (B + t) * u * r) / 2 := by ring
    rw [e4, ← hw, ← hXr] at hlow2
    linarith
  have hx3 : 0 ≤ (w - 3 * ((B + t) * u)) / 2 := by linarith
  have hG3 := PaperVII.g_ge (α := α) hα0 hc0.le hx3 harglow
  rw [hW] at hG3
  exact ⟨hG1, hG2, hG3, hbu⟩

/-- **The contradiction in the induction step of Theorem 1.2 (2) for a general exponent** (see the module
docstring). -/
theorem finalGen {c u α βb Ab Bb tb Xb : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hu0 : 0 < u)
    {r : ℕ} (hr : 1 ≤ r) (hW : c * (r : ℝ) ^ α = u * r) (hP : ContraPack α βb Ab Bb tb Xb)
    (hβ : βb ≤ (1 - 3 * u) / 4) (hA : 1 - ((1 - 2 * u) / 4) ^ α ≤ Ab) (hB : 1 - ((1 - 3 * u) / 4) ^ α ≤ Bb)
    (hB0 : 0 ≤ 1 - ((1 - 3 * u) / 4) ^ α)
    (ht : (4 + (1 - ((1 - u) / 2) ^ α) - 5 * (1 / 4 - 3 / 4 * u) ^ α - ((1 / 4 - 3 / 4 * u) - u) ^ α) / 5 ≤ tb)
    (hXu : (Bb + tb) * u ≤ Xb)
    (hIH : ∀ a n : ℕ, Realizes K a n → a < r → (n : ℝ) + gpow c α a ≤ 2 * a)
    (hIH7 : ∀ t s : ℕ, t < r → PaperVII.Realized K t s → (s : ℝ) ≤ 2 * t - PaperVII.gF c α t)
    {rR rQ nQ p₁ q₁ u₁ v₁ cQQ : ℕ}
    (hzu : Realizes K u₁ p₁) (hzv : Realizes K v₁ q₁) (hu₁r : u₁ < r) (hv₁r : v₁ < r)
    (hc2 : 2 * (v₁ : ℝ) - q₁ < (1 - ((1 - 2 * u) / 4) ^ α) * (u * r) - max 0 (2 * (rR : ℝ) - r))
    (hc4 : 2 * (u₁ : ℝ) - p₁ < (1 - ((1 - 3 * u) / 4) ^ α) * (u * r) + max 0 (2 * (rR : ℝ) - r))
    (hc5 : (1 - 3 * u) / 4 * (r : ℝ) < u₁ + v₁)
    (hcap : 5 * max 0 (2 * (rR : ℝ) - r) + 6 * max 0 ((r : ℝ) / 2 - rR) <
      (4 + (1 - ((1 - u) / 2) ^ α) - 5 * (1 / 4 - 3 / 4 * u) ^ α - ((1 / 4 - 3 / 4 * u) - u) ^ α) * (u * r))
    (hlift3 : ∀ c₄' : ℕ, Realizes K c₄' (nQ - rQ) →
      (rQ : ℝ) - (((min c₄' rQ : ℕ) : ℝ) + cQQ) < (1 - ((1 - 2 * u) / 4) ^ α) * (u * r) - max 0 (2 * (rR : ℝ) - r))
    (hextra : 1 ≤ u₁ → u₁ < p₁ → ∃ (rQQ a b σ c12' c21' pc qc cR cB nB c₄' : ℕ),
        PaperVII.Realized K rQQ (p₁ - u₁) ∧ 1 ≤ rQQ ∧ PaperVII.Realized K cR (a + b) ∧ cR + rQQ ≤ u₁ ∧
        p₁ - u₁ < a + b ∧ b ≤ u₁ ∧ σ ≤ rQQ ∧ PaperVII.Realized K c12' pc ∧ PaperVII.Realized K c21' qc ∧
        c12' + c21' ≤ σ ∧ c12' + c21' ≤ b ∧ p₁ - u₁ ≤ (u₁ - b) + pc + qc ∧ PaperVII.Realized K cB nB ∧
        cB + rQQ ≤ (u₁ - b) + σ + c21' ∧ (0 < (u₁ - b) + pc → p₁ < u₁ + pc + nB) ∧
        Realizes K c₄' (nQ - rQ) ∧ c₄' + cQQ + 2 * (v₁ + ((u₁ - b) + σ)) ≤ rQ + (q₁ + (u₁ + a))) :
    False := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hWpos : 0 < u * (r : ℝ) := mul_pos hu0 hr0
  have hv := hIH v₁ q₁ hzv hv₁r
  have hu1 := hIH u₁ p₁ hzu hu₁r
  obtain ⟨ht', hvlt, hwlt⟩ := finGen_pre hα0 hu0 hr hW hv hu1 hc2 hc4 hcap hA hB ht
  have hgvW : ((v₁ : ℝ) / r) ^ α * (u * r) = gpow c α v₁ := by
    rw [← hW]; exact gpow_div (Nat.cast_nonneg _) hr0
  have hw : (u₁ : ℝ) = (u₁ : ℝ) / r * r := (div_mul_cancel₀ _ hr0.ne').symm
  have hvr : (v₁ : ℝ) = (v₁ : ℝ) / r * r := (div_mul_cancel₀ _ hr0.ne').symm
  have hTt : max 0 (2 * (rR : ℝ) - r) = max 0 (2 * (rR : ℝ) - r) / (u * r) * (u * r) :=
    (div_mul_cancel₀ _ hWpos.ne').symm
  have hT0 : 0 ≤ max 0 (2 * (rR : ℝ) - r) := le_max_left _ _
  set T := max 0 (2 * (rR : ℝ) - r) with hTdef
  set A := 1 - ((1 - 2 * u) / 4) ^ α with hAdef
  set B := 1 - ((1 - 3 * u) / 4) ^ α with hBdef
  set t := T / (u * r) with htdef
  set v := (v₁ : ℝ) / r with hvdef
  set w := (u₁ : ℝ) / r with hwdef
  have ht0 : 0 ≤ t := div_nonneg hT0 hWpos.le
  have hv0 : 0 ≤ v := div_nonneg (Nat.cast_nonneg _) hr0.le
  have hvw : βb < v + w := by
    have h1 : (1 - 3 * u) / 4 * (r : ℝ) < (v + w) * r := by
      have e : (v + w) * r = v * r + w * r := by ring
      rw [e, ← hw, ← hvr]
      linarith
    have h2 : (1 - 3 * u) / 4 < v + w := lt_of_mul_lt_mul_right h1 hr0.le
    linarith
  have hXX : (B + t) * u ≤ Xb := by
    have h1 : (B + t) * u ≤ (Bb + tb) * u := mul_le_mul_of_nonneg_right (by linarith) hu0.le
    linarith
  have hX0 : 0 ≤ (B + t) * u := mul_nonneg (by linarith) hu0.le
  have hwlo : βb - Ab ^ (1 / α) < w := by linarith
  have hwX : 3 * ((B + t) * u) < w := by linarith [hP.hw]
  have haux : B + t < 2 * ((w - (B + t) * u) / 2) ^ α := by
    have h1 : ((βb - Ab ^ (1 / α) - Xb) / 2) ^ α ≤ ((w - (B + t) * u) / 2) ^ α :=
      Real.rpow_le_rpow (by linarith [hP.hw, hP.hX]) (by linarith) hα0.le
    linarith [hP.haux]
  have hgp : 2 * (u₁ : ℝ) - p₁ < (B + t) * (u * r) := by rw [add_mul, ← hTt]; exact hc4
  have hu1pos : 1 ≤ u₁ := by
    have : (0 : ℝ) < u₁ := by rw [hw]; exact mul_pos (by linarith) hr0
    exact_mod_cast this
  have hup : u₁ < p₁ := by
    have h1 : (B + t) * u * r < w * r := mul_lt_mul_of_pos_right (by linarith) hr0
    have e : (B + t) * (u * r) = (B + t) * u * r := by ring
    have : (u₁ : ℝ) < p₁ := by linarith
    exact_mod_cast this
  obtain ⟨rQQ, a, b, σ, c12', c21', pc, qc, cR, cB, nB, c₄', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12,
    g13, g14, g15, g16, g17⟩ := hextra hu1pos hup
  have hA1 := hIH7 _ _ (by omega) g1
  have hB1 : ((a + b : ℕ) : ℝ) ≤ 2 * ((u₁ - rQQ : ℕ) : ℝ) - PaperVII.gF c α (u₁ - rQQ) :=
    (hIH7 _ _ (by omega) g3).trans (PaperVII.F_mono hα0 hα1.le hc0.le hc1 (by omega))
  have hpc := hIH7 _ _ (by omega) g8
  have hqc : (qc : ℝ) ≤ 2 * c21' := by
    have := hIH7 _ _ (by omega) g9
    have h0 := PaperVII.gF_nonneg (α := α) hc0.le c21'
    linarith
  have hnB : (nB : ℝ) ≤ 2 * (((u₁ - b) + σ + c21' - rQQ : ℕ) : ℝ) -
      PaperVII.gF c α ((u₁ - b) + σ + c21' - rQQ) :=
    (hIH7 _ _ (by omega) g13).trans (PaperVII.F_mono hα0 hα1.le hc0.le hc1 (by omega))
  obtain ⟨hG1, hG2, hG3, hbu⟩ := finGen_bounds hc0 hα0 hu0 hr hW hB0 ht0 hw hwX haux hgp hup (by omega)
    hA1 hB1 g5 g6 g10 g12 (by omega) hpc hqc
  set D : ℝ := ((rQ : ℝ) - (((min c₄' rQ : ℕ) : ℝ) + cQQ)) - (2 * (v₁ : ℝ) - q₁) with hDdef
  have hlift : 2 * (((u₁ - b : ℕ) : ℝ) + σ) ≤ u₁ + a + D := by
    have hm : ((min c₄' rQ : ℕ) : ℝ) ≤ c₄' := by exact_mod_cast min_le_left c₄' rQ
    have h17 : (c₄' : ℝ) + cQQ + 2 * (v₁ + (((u₁ - b : ℕ) : ℝ) + σ)) ≤ rQ + (q₁ + (u₁ + a)) := by
      exact_mod_cast g17
    rw [hDdef]
    linarith
  have hch := chain4 (α := α) (c := c) hα0 hα1 hc0.le (k := u₁) (qs := p₁)
    (rQQ := rQQ) (a := a) (b := b) (σ := σ) (c12' := c12') (c21' := c21') (pc := pc) (nB := nB) (D := D)
    hA1 hB1 hup (by omega) g6 hpc g10 (by omega) hnB (g15 (by omega)) hlift
  have hl3 := hlift3 c₄' g16
  have hfin : 2 * v ^ α + 5 * ((w - (B + t) * u) / 2) ^ α + ((w - 3 * ((B + t) * u)) / 2) ^ α <
      2 * A + 4 * B + 2 * t := by
    have key : (2 * v ^ α + 5 * ((w - (B + t) * u) / 2) ^ α + ((w - 3 * ((B + t) * u)) / 2) ^ α) * (u * r) <
        (2 * A + 4 * B + 2 * t) * (u * r) := by
      linarith
    exact lt_of_mul_lt_mul_right key hWpos.le
  have hvlo : βb - (Bb + tb) ^ (1 / α) < v := by linarith
  exact contraGen (w := w) hα0 hα1.le hP hvlo hvlt (by linarith) hX0 hXX (by linarith)

end PaperVIII
