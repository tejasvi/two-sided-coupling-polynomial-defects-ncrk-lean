module

public import PaperVIII.Core
public import PaperVIII.Analytic

/-!
# Paper VIII, Theorem 1.1 (2): the cube-root defect `M(r) ≤ 2r − (3/4) r^{1/3}`

* `base_bound` — `ncrk X + (3/4) r^{1/3} ≤ 2r` for `r = crk X ≤ 128`, from the bounds of Paper III,
  Theorem 1.2 (1)–(2) (`Δ(1..2) ≥ 1`, `Δ(3..6) ≥ 2`, `Δ(7..63) ≥ 3`, `Δ(64..128) ≥ 4`).
* `cubeRoot_bound` — **Theorem 1.1 (2)** over an infinite field, for every `r ≥ 0`, by strong induction on
  `r`: the step at `r ≥ 129` puts `X` (or `Xᵀ`, so that `r_Q ≤ r_R`) in normal form and combines the
  combinatorial core `core_numbers` with the real inequalities of `step_contra`.
* `cubeRoot_bound_anyField`, `sliceRank_cubeRoot` — the same over every field `F`, with `crk` over `F̄`,
  and for the slice rank of an order-3 tensor.
-/

@[expose] public section

namespace PaperVIII

open PaperIII Module Matrix

variable {K : Type*} [Field K]

theorem cbrt_le_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : cbrt x ≤ y ↔ x ≤ y ^ 3 := by
  rw [← pow_le_pow_iff_left₀ (cbrt_nonneg hx) hy (by norm_num : 3 ≠ 0), cbrt_pow3 hx]

/-- `g(r) ≤ D` when `27 r ≤ 64 D³`. -/
theorem gfun_le_of {r D : ℕ} (h : 27 * r ≤ 64 * D ^ 3) : gfun r ≤ D := by
  have h' : (27 : ℝ) * r ≤ 64 * (D : ℝ) ^ 3 := by exact_mod_cast h
  have hc : cbrt r ≤ 4 / 3 * D :=
    (cbrt_le_iff (Nat.cast_nonneg _) (by positivity)).mpr (by nlinarith)
  unfold gfun; linarith

theorem gfun_zero : gfun 0 = 0 := by
  simp [gfun, cbrt]

variable [Infinite K]

/-- **The base cases** `r ≤ 128` (Paper III, Theorem 1.2 (1)–(2)). -/
theorem base_bound {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (X : Submodule K (Matrix p q K)) (hr : crk X ≤ 128) :
    (ncrk X : ℝ) + gfun (crk X) ≤ 2 * crk X := by
  rcases Nat.eq_zero_or_pos (crk X) with h0 | hpos
  · rw [h0, ncrk_eq_zero_of_crk_eq_zero X h0]; simp [gfun_zero]
  -- a defect `D` with `ncrk X + D ≤ 2 crk X` and `27 crk X ≤ 64 D³`
  obtain ⟨D, hD, hDg⟩ : ∃ D : ℕ, ncrk X + D ≤ 2 * crk X ∧ 27 * crk X ≤ 64 * D ^ 3 := by
    have hH := ncrk_le_H12_final (K := K) (crk X) p q X rfl
    by_cases h6 : crk X ≤ 6
    · refine ⟨2 * crk X - H12 (crk X), ?_, ?_⟩
      · have hv : H12 1 = 1 ∧ H12 2 = 3 ∧ H12 3 = 4 ∧ H12 4 = 6 ∧ H12 5 = 7 ∧ H12 6 = 10 := by decide
        interval_cases h : crk X <;> omega
      · interval_cases h : crk X <;> decide
    by_cases h63 : crk X ≤ 63
    · refine ⟨3, ?_, by omega⟩
      have := ncrk_le_two_mul_sub_three_final X (by omega)
      omega
    · refine ⟨4, ?_, by omega⟩
      have hlog := ncrk_log_bound_final X hpos
      have h6' : 6 ≤ Nat.log 2 (crk X) := Nat.le_log_of_pow_le (by norm_num) (by omega)
      have h7 : 7 ≤ crk X := by omega
      simp only [h7, ↓reduceIte] at hlog
      omega
  have hg := gfun_le_of hDg
  have hD' : (ncrk X : ℝ) + D ≤ 2 * crk X := by exact_mod_cast hD
  linarith

/-- **Theorem 1.1 (2)** over an infinite field: every matrix space `X` with `crk X = r` has
`ncrk X ≤ 2r − (3/4) r^{1/3}`. -/
theorem cubeRoot_bound_fin : ∀ (r p q : ℕ) (X : Submodule K (Matrix (Fin p) (Fin q) K)), crk X = r →
    (ncrk X : ℝ) + gfun r ≤ 2 * r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro p q X hX
  subst hX
  by_cases hr : crk X ≤ 128
  · exact base_bound X hr
  by_contra hbad
  rw [not_le] at hbad
  have hr' : 129 ≤ crk X := by omega
  have hIH : ∀ c n : ℕ, Realizes K c n → c < crk X → (n : ℝ) + gfun c ≤ 2 * c := by
    rintro c n ⟨p', q', Y, hY, hn⟩ hc
    have := ih c hc p' q' Y hY
    have hn' : (n : ℝ) ≤ ncrk Y := by exact_mod_cast hn
    linarith
  obtain ⟨a, b, L, hA, hcrk, hncrk, -⟩ := exists_normal_form X
  rw [← hncrk] at hbad
  by_cases hQR : crk (L.map blkQ) ≤ crk (L.map blkR)
  · obtain ⟨rQ, rR, nQ, nR, p₁, q₁, u₁, v₁, cQQ, c₄, cR21, c₅, hrQ, hrR, h1, hLQ, hLR, hzQ, hzR, hE3, hzu,
      hzv, hu₁, hv₁, hq₁, hzQQ, hz₄, hE4, hQQ, hzR21, hz₅, hE5, hR21⟩ := core_numbers L hA hcrk
    exact step_contra (Realizes K) (crk X) hr' hIH rQ rR nQ nR p₁ q₁ u₁ v₁ cQQ c₄ cR21 c₅ (ncrk L)
      (by rw [hrQ, hrR]; exact hQR) h1 hLQ hLR hzQ hzR hE3 hzu hzv hu₁ hv₁ hq₁ hzQQ hz₄ hE4 hQQ hzR21 hz₅
      hE5 hR21 hbad
  · -- transpose, so that `r_Q ≤ r_R`
    have hA' : Matrix.fromBlocks 1 0 0 0 ∈ L.map (tr _ _) := ⟨_, hA, fromBlocks_one_tr⟩
    have hcrk' : crk (L.map (tr _ _)) = crk X := by rw [crk_map_tr, hcrk]
    have hQ' : crk ((L.map (tr _ _)).map blkQ) = crk (L.map blkR) := by
      rw [map_blkQ_transpose, crk_map_tr]
    have hR' : crk ((L.map (tr _ _)).map blkR) = crk (L.map blkQ) := by
      rw [map_blkR_transpose, crk_map_tr]
    obtain ⟨rQ, rR, nQ, nR, p₁, q₁, u₁, v₁, cQQ, c₄, cR21, c₅, hrQ, hrR, h1, hLQ, hLR, hzQ, hzR, hE3, hzu,
      hzv, hu₁, hv₁, hq₁, hzQQ, hz₄, hE4, hQQ, hzR21, hz₅, hE5, hR21⟩ := core_numbers _ hA' hcrk'
    refine step_contra (Realizes K) (crk X) hr' hIH rQ rR nQ nR p₁ q₁ u₁ v₁ cQQ c₄ cR21 c₅ (ncrk L)
      (by rw [hrQ, hrR, hQ', hR']; omega) h1 (by rwa [ncrk_map_tr] at hLQ) (by rwa [ncrk_map_tr] at hLR)
      hzQ hzR hE3 hzu hzv hu₁ hv₁ hq₁ hzQQ hz₄ hE4 hQQ hzR21 hz₅ hE5 hR21 hbad

/-- **Theorem 1.1 (2)** over an infinite field: `ncrk X ≤ 2r − (3/4) r^{1/3}` with `r = crk X`. -/
theorem cubeRoot_bound {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (X : Submodule K (Matrix p q K)) :
    (ncrk X : ℝ) + 3 / 4 * (crk X : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * crk X := by
  obtain ⟨p', q', Y, hY, hn⟩ := realizes_mat X
  have := cubeRoot_bound_fin (crk X) p' q' Y hY
  have hn' : (ncrk X : ℝ) ≤ ncrk Y := by exact_mod_cast hn
  unfold gfun cbrt at this
  linarith

/-- **Theorem 1.1 (2)** over every field `F`: with `r = crk(L_{F̄})`, `ncrk_F(L) ≤ 2r − (3/4) r^{1/3}`. -/
theorem cubeRoot_bound_anyField (F : Type*) [Field F] {p q : Type} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] (L : Submodule F (Matrix p q F)) :
    (ncrk L : ℝ) + 3 / 4 * (crk (bc (AlgebraicClosure F) L) : ℝ) ^ ((1 : ℝ) / 3) ≤
      2 * crk (bc (AlgebraicClosure F) L) := by
  have h := cubeRoot_bound (K := AlgebraicClosure F) (bc (AlgebraicClosure F) L)
  have h2 : (ncrk L : ℝ) ≤ ncrk (bc (AlgebraicClosure F) L) := by exact_mod_cast ncrk_le_ncrk_bc L
  linarith

/-- **Theorem 1.1 (2) for slice rank** over every field `F`: with `r = max_{x ∈ F̄^a} rank M(x)`,
`SR_F(T) ≤ 2r − (3/4) r^{1/3}`. -/
theorem sliceRank_cubeRoot (F : Type*) [Field F] {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq b] [DecidableEq c] (T : a → b → c → F) :
    (sliceRank T : ℝ) + 3 / 4 * (genRank (AlgebraicClosure F) T : ℝ) ^ ((1 : ℝ) / 3) ≤
      2 * genRank (AlgebraicClosure F) T := by
  rw [genRank_eq_crk]
  have h := cubeRoot_bound_anyField F (pencil T)
  have h2 : (sliceRank T : ℝ) ≤ ncrk (pencil T) := by exact_mod_cast sliceRank_le_ncrk T
  linarith

end PaperVIII

end
