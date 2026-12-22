import PaperVIII.Partition
import PaperVIII.Coupled39

/-!
# Paper VIII, Theorem 1.2 (2)–(3) for exponents up to `39/100`

* `defect_le39` — `ncrk X ≤ 2r − (1/2) r^α` (`r = crk X`) over an infinite field for every `0 < α ≤ 39/100`, from
  `coupled39`; `defect_le39_anyField` and `sliceRank_le39` — the same over every field (`r = crk(L_{F̄})`) and for
  slice rank. These give the existence claims of Theorem 1.2 (1)–(2) for every `0 < α ≤ 39/100`, with
  `c(α) = 1/2`.
* `deltaM39` — **`δ_M(r) ≥ (1/2) r^{39/100}`** for `r ≥ 2`, and `deltaM_half39` — `δ_M(r) ≥ (1/2) r^α` for
  `0 < α ≤ 39/100`: the first claim of Theorem 1.2 (3) for these exponents.
* `pr39` — **the partition-rank bounds of Theorem 1.2 (3) with exponent `39/100`**, for an `𝓜_d`-matrix `M` over a
  finite field `F` with `r = CR(M) ≥ 2` and `MRk_F(M) = r`: `PR_F(M) ≤ 4r − (1/2) r^{39/100}` (`d = 2`) and
  `PR_F(M) ≤ 2^d r − (1/2) d r^{39/100}` (`d ≥ 3`), from Paper III, Theorem 1.3 (2) as proved in the Paper VII Lean
  record (`MLNCBridge.PaperIII_Thm13_holds`), for `F, a, b : Type`.
-/

open PaperIII

namespace PaperVIII

variable {K : Type*} [Field K]

/-- `ncrk X ≤ 2r − (1/2) r^α` (`r = crk X`) over an infinite field for every `0 < α ≤ 39/100`, with no named
input. -/
theorem defect_le39 [Infinite K] {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 39 / 100) {p q : Type} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (X : Submodule K (Matrix p q K)) :
    (ncrk X : ℝ) + 1 / 2 * (crk X : ℝ) ^ α ≤ 2 * crk X := by
  have h := coupled39 X
  rcases Nat.eq_zero_or_pos (crk X) with h0 | hpos
  · have e1 : ((crk X : ℕ) : ℝ) ^ α = 0 := by rw [h0, Nat.cast_zero, Real.zero_rpow hα0.ne']
    have e2 : ((crk X : ℕ) : ℝ) ^ (39 / 100 : ℝ) = 0 := by
      rw [h0, Nat.cast_zero, Real.zero_rpow (by norm_num)]
    rw [e2] at h
    rw [e1]
    linarith
  · have h1 : (1 : ℝ) ≤ crk X := by exact_mod_cast hpos
    have : (crk X : ℝ) ^ α ≤ (crk X : ℝ) ^ (39 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hα
    linarith

/-- `ncrk_F(L) ≤ 2r − (1/2) r^α` over every field `F`, with `r = crk(L_{F̄})`, for every `0 < α ≤ 39/100`, with no
named input. -/
theorem defect_le39_anyField (F : Type*) [Field F] {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 39 / 100) {p q : Type}
    [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] (L : Submodule F (Matrix p q F)) :
    (ncrk L : ℝ) + 1 / 2 * (crk (bc (AlgebraicClosure F) L) : ℝ) ^ α ≤ 2 * crk (bc (AlgebraicClosure F) L) := by
  have h := defect_le39 (K := AlgebraicClosure F) hα0 hα (bc (AlgebraicClosure F) L)
  have h2 : (ncrk L : ℝ) ≤ ncrk (bc (AlgebraicClosure F) L) := by exact_mod_cast ncrk_le_ncrk_bc L
  linarith

/-- `SR_F(T) ≤ 2r − (1/2) r^α` over every field `F`, with `r = max_{x ∈ F̄^a} rank M(x)`, for every
`0 < α ≤ 39/100`, with no named input. -/
theorem sliceRank_le39 (F : Type*) [Field F] {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 39 / 100) {a b c : Type}
    [Fintype a] [Fintype b] [Fintype c] [DecidableEq b] [DecidableEq c] (T : a → b → c → F) :
    (sliceRank T : ℝ) + 1 / 2 * (genRank (AlgebraicClosure F) T : ℝ) ^ α ≤
      2 * genRank (AlgebraicClosure F) T := by
  rw [genRank_eq_crk]
  have h := defect_le39_anyField F hα0 hα (pencil T)
  have h2 : (sliceRank T : ℝ) ≤ ncrk (pencil T) := by exact_mod_cast sliceRank_le_ncrk T
  linarith

/-- **Theorem 1.2 (3), first claim, at `α = 39/100`**: `δ_M(r) ≥ (1/2) r^{39/100}` for `r ≥ 2`, with no named
input. -/
theorem deltaM39 {r : ℕ} (hr : 2 ≤ r) : 1 / 2 * (r : ℝ) ^ (39 / 100 : ℝ) ≤ (PaperIV.deltaM r : ℝ) := by
  refine deltaM_ge_of_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun t ht => ?_) hr
  refine mmax_le_of_bound (by norm_num) (by norm_num) (by norm_num) ?_ ht
  intro K _ _ p q _ _ _ _ X
  exact coupled39 X

/-- **Theorem 1.2 (3), first claim, for `0 < α ≤ 39/100`**: `δ_M(r) ≥ (1/2) r^α` for `r ≥ 2`, with no named
input. -/
theorem deltaM_half39 {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 39 / 100) {r : ℕ} (hr : 2 ≤ r) :
    1 / 2 * (r : ℝ) ^ α ≤ (PaperIV.deltaM r : ℝ) := by
  refine deltaM_ge_of_bound (by norm_num) (by norm_num) hα0 (by linarith) (fun t ht => ?_) hr
  refine mmax_le_of_bound (by norm_num) (by norm_num) (by linarith) ?_ ht
  intro K _ _ p q _ _ _ _ X
  exact defect_le39 hα0 hα X

/-- **Theorem 1.2 (3), the partition-rank bounds with exponent `39/100`**, over a finite field `F`, for an
`𝓜_d`-matrix `M` (`F, a, b : Type`) with `r = CR(M) ≥ 2` and `MRk_F(M) = r`: `PR_F(M) ≤ 4r − (1/2) r^{39/100}`
(`d = 2`) and `PR_F(M) ≤ 2^d r − (1/2) d r^{39/100}` (`d ≥ 3`), with no named input. -/
theorem pr39 (F : Type) [Field F] [Fintype F] [DecidableEq F] {d : ℕ} (n : Fin d → ℕ) (a b : Type)
    [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (M : Matrix a b (MvPolynomial (PaperIV.Var n) F)) (hM : PaperIV.IsMdMatrix M) (hk : 2 ≤ PaperIV.CR M)
    (hmrk : PaperIV.MRk M = PaperIV.CR M) :
    (d = 2 → (PaperIV.PR M : ℝ) ≤ 4 * (PaperIV.CR M : ℝ) - 1 / 2 * (PaperIV.CR M : ℝ) ^ (39 / 100 : ℝ)) ∧
    (3 ≤ d → (PaperIV.PR M : ℝ) ≤
      2 ^ d * (PaperIV.CR M : ℝ) - 1 / 2 * (d : ℝ) * (PaperIV.CR M : ℝ) ^ (39 / 100 : ℝ)) := by
  have hδ := deltaM39 hk
  have hle := deltaM_le_two_mul' (PaperIV.CR M)
  obtain ⟨-, h2⟩ := MLNCBridge.PaperIII_Thm13_holds F n a b M hM
  obtain ⟨hd2, hd3⟩ := h2 hk hmrk
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · have h : (PaperIV.PR M : ℝ) ≤ ((4 * PaperIV.CR M - PaperIV.deltaM (PaperIV.CR M) : ℕ) : ℝ) := by
      exact_mod_cast hd2 hd
    rw [Nat.cast_sub (by omega)] at h
    push_cast at h
    linarith
  · have h2d : 2 * d ≤ 2 ^ d := (PaperVII.two_mul_lt_two_pow hd).le
    have hdd : d * PaperIV.deltaM (PaperIV.CR M) ≤ 2 ^ d * PaperIV.CR M :=
      calc d * PaperIV.deltaM (PaperIV.CR M) ≤ d * (2 * PaperIV.CR M) := Nat.mul_le_mul_left d hle
        _ = (2 * d) * PaperIV.CR M := by ring
        _ ≤ 2 ^ d * PaperIV.CR M := Nat.mul_le_mul_right _ h2d
    have h : (PaperIV.PR M : ℝ) ≤ ((2 ^ d * PaperIV.CR M - d * PaperIV.deltaM (PaperIV.CR M) : ℕ) : ℝ) := by
      exact_mod_cast hd3 hd
    rw [Nat.cast_sub hdd] at h
    push_cast at h
    have hm := mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg (α := ℝ) d)
    have key : (1 / 2 : ℝ) * (d : ℝ) * (PaperIV.CR M : ℝ) ^ (39 / 100 : ℝ) =
        (d : ℝ) * (1 / 2 * (PaperIV.CR M : ℝ) ^ (39 / 100 : ℝ)) := by ring
    rw [key]
    linarith

end PaperVIII
