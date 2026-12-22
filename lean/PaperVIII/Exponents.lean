import PaperVIII.Coupled

/-!
# Paper VIII, Theorem 1.1 (1): every exponent below `α₁*`

`f₁(α) = ((1 − x)/x)^{1/α} + ((2 − x − x²)/x²)^{1/α}` with `x = 2^{−α}`; the paper's `α₁* ≈ 0.354366` is the
unique positive root of `f₁(α) = 1`.

* `lt_38_of_f1_le_one` — `f₁(α) ≤ 1` with `α > 0` forces `α < 3/8`: for `α ≥ 3/8`, `y = 2^α ≥ 1.29` and the
  second term of `f₁` has base `2y² − y − 1 ≥ 1`.
* `defect_le38` — `ncrk X ≤ 2r − (1/2) r^α` for every `0 < α ≤ 3/8`, from `coupled38_half`.
* `thm11_1` — **Theorem 1.1 (1)**: for every positive root `α₁` of `f₁(α) = 1` (in particular `α₁*`) and every
  `0 < α < α₁`, `ncrk X ≤ 2r − c r^α` with `c = 1/2`, for every space over an infinite field; and the forms over
  every field and for slice rank. The constant `c(α) = 1/2` does not depend on `α`.
-/

open PaperIII

namespace PaperVIII

variable {K : Type*} [Field K]

/-- `f₁(α)` of Theorem 1.1, with `x = 2^{−α}`. -/
noncomputable def f1 (α : ℝ) : ℝ :=
  ((1 - (2 : ℝ) ^ (-α)) / (2 : ℝ) ^ (-α)) ^ (1 / α) +
    ((2 - (2 : ℝ) ^ (-α) - ((2 : ℝ) ^ (-α)) ^ 2) / ((2 : ℝ) ^ (-α)) ^ 2) ^ (1 / α)

/-- `f₁(α) ≤ 1` with `α > 0` forces `α < 3/8`; in particular `α₁* < 3/8`. -/
theorem lt_38_of_f1_le_one {α : ℝ} (hα : 0 < α) (h : f1 α ≤ 1) : α < 3 / 8 := by
  by_contra hge
  rw [not_lt] at hge
  have hy : (129 / 100 : ℝ) ≤ (2 : ℝ) ^ α := by
    have h1 : (2 : ℝ) ^ (3 / 8 : ℝ) ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le (by norm_num) hge
    have h2 : (129 / 100 : ℝ) ≤ (2 : ℝ) ^ (3 / 8 : ℝ) := le_rpow38 (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hx : (2 : ℝ) ^ (-α) = ((2 : ℝ) ^ α)⁻¹ := Real.rpow_neg (by norm_num) α
  set y := (2 : ℝ) ^ α with hydef
  have hy0 : 0 < y := by linarith
  have ha : (1 - y⁻¹) / y⁻¹ = y - 1 := by field_simp
  have hb : (2 - y⁻¹ - (y⁻¹) ^ 2) / (y⁻¹) ^ 2 = 2 * y ^ 2 - y - 1 := by field_simp
  have hb1 : 1 ≤ 2 * y ^ 2 - y - 1 := by nlinarith
  have t1 : 0 < (y - 1) ^ (1 / α) := Real.rpow_pos_of_pos (by linarith) _
  have t2 : 1 ≤ (2 * y ^ 2 - y - 1) ^ (1 / α) := Real.one_le_rpow hb1 (by positivity)
  unfold f1 at h
  rw [hx, ha, hb] at h
  linarith

/-- `ncrk X ≤ 2r − (1/2) r^α` (`r = crk X`) for every `0 < α ≤ 3/8`, over an infinite field. -/
theorem defect_le38 [Infinite K] {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 3 / 8) {p q : Type} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (X : Submodule K (Matrix p q K)) :
    (ncrk X : ℝ) + 1 / 2 * (crk X : ℝ) ^ α ≤ 2 * crk X := by
  have h := coupled38_half X
  rcases Nat.eq_zero_or_pos (crk X) with h0 | hpos
  · have e1 : ((crk X : ℕ) : ℝ) ^ α = 0 := by rw [h0, Nat.cast_zero, Real.zero_rpow hα0.ne']
    have e2 : ((crk X : ℕ) : ℝ) ^ (3 / 8 : ℝ) = 0 := by
      rw [h0, Nat.cast_zero, Real.zero_rpow (by norm_num)]
    rw [e2] at h
    rw [e1]
    linarith
  · have h1 : (1 : ℝ) ≤ crk X := by exact_mod_cast hpos
    have : (crk X : ℝ) ^ α ≤ (crk X : ℝ) ^ (3 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hα
    linarith

/-- **Theorem 1.1 (1)** over an infinite field: for a positive root `α₁` of `f₁(α) = 1` and `0 < α < α₁`,
`ncrk X ≤ 2r − (1/2) r^α` with `r = crk X`. -/
theorem thm11_1 [Infinite K] {α₁ : ℝ} (h₁ : 0 < α₁) (hf : f1 α₁ = 1) {α : ℝ} (hα0 : 0 < α) (hα : α < α₁)
    {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] (X : Submodule K (Matrix p q K)) :
    (ncrk X : ℝ) + 1 / 2 * (crk X : ℝ) ^ α ≤ 2 * crk X :=
  defect_le38 hα0 (by have := lt_38_of_f1_le_one h₁ hf.le; linarith) X

/-- **Theorem 1.1 (1)** over every field `F`: `ncrk_F(L) ≤ 2r − (1/2) r^α` with `r = crk(L_{F̄})`. -/
theorem thm11_1_anyField (F : Type*) [Field F] {α₁ : ℝ} (h₁ : 0 < α₁) (hf : f1 α₁ = 1) {α : ℝ} (hα0 : 0 < α)
    (hα : α < α₁) {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (L : Submodule F (Matrix p q F)) :
    (ncrk L : ℝ) + 1 / 2 * (crk (bc (AlgebraicClosure F) L) : ℝ) ^ α ≤ 2 * crk (bc (AlgebraicClosure F) L) := by
  have h := thm11_1 (K := AlgebraicClosure F) h₁ hf hα0 hα (bc (AlgebraicClosure F) L)
  have h2 : (ncrk L : ℝ) ≤ ncrk (bc (AlgebraicClosure F) L) := by exact_mod_cast ncrk_le_ncrk_bc L
  linarith

/-- **Theorem 1.1 (1) for slice rank** over every field `F`: `SR_F(T) ≤ 2r − (1/2) r^α` with
`r = max_{x ∈ F̄^a} rank M(x)`. -/
theorem thm11_1_sliceRank (F : Type*) [Field F] {α₁ : ℝ} (h₁ : 0 < α₁) (hf : f1 α₁ = 1) {α : ℝ}
    (hα0 : 0 < α) (hα : α < α₁) {a b c : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq b]
    [DecidableEq c] (T : a → b → c → F) :
    (sliceRank T : ℝ) + 1 / 2 * (genRank (AlgebraicClosure F) T : ℝ) ^ α ≤ 2 * genRank (AlgebraicClosure F) T := by
  rw [genRank_eq_crk]
  have h := thm11_1_anyField F h₁ hf hα0 hα (pencil T)
  have h2 : (sliceRank T : ℝ) ≤ ncrk (pencil T) := by exact_mod_cast sliceRank_le_ncrk T
  linarith

end PaperVIII
