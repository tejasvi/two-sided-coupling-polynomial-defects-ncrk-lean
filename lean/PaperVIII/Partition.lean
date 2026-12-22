import PaperVIII.Exponents
import Bridge.Main

/-!
# Paper VIII, Theorem 1.2 (3): `δ_M` and the partition-rank bounds with exponent `3/8`

`PaperIV.Mmax r` is the supremum of `ncrk` over matrix spaces of commutative rank `r` over all algebraically closed
fields `K : Type` (its identification with Paper III's `M(r)` over all fields is a remark of the included Paper IV
module, not formalized; `pr38` does not depend on it). `PaperIV.deltaM` is the defect function `δ_M` of Paper III,
Theorem 1.3 (2).

* `mmax_le_of_bound` — `M(r) ≤ 2r − c r^α` from the bound for every space over every algebraically closed field.
* `deltaM_ge_of_bound` — `δ_M(r) ≥ c r^α` for `r ≥ 2`, from `M(t) ≤ 2t − c t^α` (`t ≥ 1`), by the subadditivity
  of `t ↦ t^α`, as in the paper, and the monotonicity of `t ↦ 2t − c t^α` (`PaperVII.F_mono`) in place of the
  paper's derivative argument. The proof is adapted from `PaperVII.deltaM_ge_of_mmax` of the Paper VII Lean record
  (in its module `PaperVII/PolyGeneral.lean`, which is not included here).
* `deltaM38` — **`δ_M(r) ≥ (2/3) r^{3/8}`** for `r ≥ 2`, and `deltaM_half` — `δ_M(r) ≥ (1/2) r^α` for
  `0 < α ≤ 3/8`, the first claim of Theorem 1.2 (3) for these exponents.
* `pr38` — **the partition-rank bounds of Theorem 1.2 (3)** with exponent `3/8`, for an `𝓜_d`-matrix `M` over a
  finite field `F` (with `F, a, b : Type`) with `r = CR(M) ≥ 2` and `MRk_F(M) = r`: `PR_F(M) ≤ 4r − (2/3) r^{3/8}`
  (`d = 2`) and `PR_F(M) ≤ 2^d r − (2/3) d r^{3/8}` (`d ≥ 3`), from Paper III, Theorem 1.3 (2) as proved in the
  Paper VII Lean record (`MLNCBridge.PaperIII_Thm13_holds`).
-/

open PaperIII

namespace PaperVIII

/-- `M(r) ≤ 2r − c r^α` (`r ≥ 1`) for `M(r) = PaperIV.Mmax r`, from the bound for every space over every
algebraically closed field `K : Type`. -/
theorem mmax_le_of_bound {c α : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hα1 : α ≤ 1)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] {p q : Type} [Fintype p] [Fintype q] [DecidableEq p]
      [DecidableEq q] (X : Submodule K (Matrix p q K)), (ncrk X : ℝ) + c * (crk X : ℝ) ^ α ≤ 2 * crk X)
    {r : ℕ} (hr : 1 ≤ r) : (PaperIV.Mmax r : ℝ) ≤ 2 * r - c * (r : ℝ) ^ α := by
  classical
  have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hB : (0 : ℝ) ≤ 2 * r - c * (r : ℝ) ^ α := by
    have := Real.rpow_le_self_of_one_le hr0 hα1
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ r by linarith) α
    nlinarith
  have hle : PaperIV.Mmax r ≤ ⌊2 * (r : ℝ) - c * (r : ℝ) ^ α⌋₊ := by
    refine csSup_le' fun s hs => ?_
    obtain ⟨K, _, _, m, n, _, _, L, hcrk, rfl⟩ := hs
    have hL := h K L
    rw [crk_eq_tr, ncrk_eq_tr, hcrk] at hL
    exact Nat.le_floor (by linarith)
  calc (PaperIV.Mmax r : ℝ) ≤ ⌊2 * (r : ℝ) - c * (r : ℝ) ^ α⌋₊ := by exact_mod_cast hle
    _ ≤ 2 * r - c * (r : ℝ) ^ α := Nat.floor_le hB

/-- **`δ_M(r) ≥ c r^α`** for `r ≥ 2`, from `M(t) ≤ 2t − c t^α` (`t ≥ 1`). The proof is that of
`PaperVII.deltaM_ge_of_mmax` in the Paper VII Lean record (module `PaperVII/PolyGeneral.lean`, not included here),
with the hypothesis stated directly. -/
theorem deltaM_ge_of_bound {c α : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hM : ∀ t : ℕ, 1 ≤ t → (PaperIV.Mmax t : ℝ) ≤ 2 * (t : ℝ) - c * (t : ℝ) ^ α) {r : ℕ} (hr : 2 ≤ r) :
    c * (r : ℝ) ^ α ≤ (PaperIV.deltaM r : ℝ) := by
  classical
  set B : ℝ := 2 * r - c * (r : ℝ) ^ α with hBdef
  have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hB0 : 0 ≤ B := by
    have := Real.rpow_le_self_of_one_le hr0 hα1
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ r by linarith) α
    rw [hBdef]; nlinarith
  have hB2 : B ≤ 2 * r := by
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ r by linarith) α
    rw [hBdef]; nlinarith
  have hMg : ∀ t : ℕ, (PaperIV.Mmax t : ℝ) ≤ 2 * t - PaperVII.gF c α t := by
    intro t
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp [PaperIV.Mmax_zero, PaperVII.gF, Real.zero_rpow hα0.ne']
    · exact hM t h
  have hterm : ∀ xy ∈ (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter (fun xy => xy.1 + xy.2 ≤ r),
      min r (PaperIV.Mmax xy.1) + min r (PaperIV.Mmax xy.2) ≤ ⌊B⌋₊ := by
    rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter] at hxy
    dsimp only
    refine Nat.le_floor ?_
    have h1 : ((min r (PaperIV.Mmax x) + min r (PaperIV.Mmax y) : ℕ) : ℝ) ≤
        (PaperIV.Mmax x : ℝ) + PaperIV.Mmax y := by
      exact_mod_cast Nat.add_le_add (min_le_right r (PaperIV.Mmax x)) (min_le_right r (PaperIV.Mmax y))
    have h2 : ((x : ℝ) + y) ^ α ≤ (x : ℝ) ^ α + (y : ℝ) ^ α :=
      Real.rpow_add_le_add_rpow (Nat.cast_nonneg x) (Nat.cast_nonneg y) hα0.le hα1
    have h2c := mul_le_mul_of_nonneg_left h2 hc0
    have h3 := PaperVII.F_mono hα0 hα1 hc0 hc1 (show x + y ≤ r from hxy.2)
    unfold PaperVII.gF at h3
    have hx := hMg x
    have hy := hMg y
    unfold PaperVII.gF at hx hy
    push_cast at h3
    rw [hBdef]
    linarith
  have hsup := Finset.sup_le hterm
  have hfl : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le hB0
  have hfl2 : ⌊B⌋₊ ≤ 2 * r := by
    have : (⌊B⌋₊ : ℝ) ≤ 2 * r := hfl.trans hB2
    exact_mod_cast this
  unfold PaperIV.deltaM
  set S : ℕ := ((Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter (fun xy => xy.1 + xy.2 ≤ r)).sup
      (fun xy => min r (PaperIV.Mmax xy.1) + min r (PaperIV.Mmax xy.2)) with hS
  have hS' : (S : ℝ) ≤ ⌊B⌋₊ := by exact_mod_cast hsup
  rw [Nat.cast_sub (le_trans hsup hfl2)]
  push_cast
  linarith

/-- `δ_M(k) ≤ 2k`. -/
theorem deltaM_le_two_mul' (k : ℕ) : PaperIV.deltaM k ≤ 2 * k := by
  unfold PaperIV.deltaM
  omega

/-- **Theorem 1.2 (3), first claim, at `α = 3/8`**: `δ_M(r) ≥ (2/3) r^{3/8}` for `r ≥ 2`, with no named input. -/
theorem deltaM38 {r : ℕ} (hr : 2 ≤ r) : 2 / 3 * (r : ℝ) ^ (3 / 8 : ℝ) ≤ (PaperIV.deltaM r : ℝ) := by
  refine deltaM_ge_of_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun t ht => ?_) hr
  refine mmax_le_of_bound (by norm_num) (by norm_num) (by norm_num) ?_ ht
  intro K _ _ p q _ _ _ _ X
  exact coupled38 X

/-- **Theorem 1.2 (3), first claim, for `0 < α ≤ 3/8`**: `δ_M(r) ≥ (1/2) r^α` for `r ≥ 2`, with no named input. -/
theorem deltaM_half {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 3 / 8) {r : ℕ} (hr : 2 ≤ r) :
    1 / 2 * (r : ℝ) ^ α ≤ (PaperIV.deltaM r : ℝ) := by
  refine deltaM_ge_of_bound (by norm_num) (by norm_num) hα0 (by linarith) (fun t ht => ?_) hr
  refine mmax_le_of_bound (by norm_num) (by norm_num) (by linarith) ?_ ht
  intro K _ _ p q _ _ _ _ X
  exact defect_le38 hα0 hα X

/-- **Theorem 1.2 (3), the partition-rank bounds with exponent `3/8`**, over a finite field `F`, for an
`𝓜_d`-matrix `M` (`F, a, b : Type`) with `r = CR(M) ≥ 2` and `MRk_F(M) = r`: `PR_F(M) ≤ 4r − (2/3) r^{3/8}`
(`d = 2`) and `PR_F(M) ≤ 2^d r − (2/3) d r^{3/8}` (`d ≥ 3`), with no named input. -/
theorem pr38 (F : Type) [Field F] [Fintype F] [DecidableEq F] {d : ℕ} (n : Fin d → ℕ) (a b : Type)
    [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (M : Matrix a b (MvPolynomial (PaperIV.Var n) F)) (hM : PaperIV.IsMdMatrix M) (hk : 2 ≤ PaperIV.CR M)
    (hmrk : PaperIV.MRk M = PaperIV.CR M) :
    (d = 2 → (PaperIV.PR M : ℝ) ≤ 4 * (PaperIV.CR M : ℝ) - 2 / 3 * (PaperIV.CR M : ℝ) ^ (3 / 8 : ℝ)) ∧
    (3 ≤ d → (PaperIV.PR M : ℝ) ≤
      2 ^ d * (PaperIV.CR M : ℝ) - 2 / 3 * (d : ℝ) * (PaperIV.CR M : ℝ) ^ (3 / 8 : ℝ)) := by
  have hδ := deltaM38 hk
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
    have key : (2 / 3 : ℝ) * (d : ℝ) * (PaperIV.CR M : ℝ) ^ (3 / 8 : ℝ) =
        (d : ℝ) * (2 / 3 * (PaperIV.CR M : ℝ) ^ (3 / 8 : ℝ)) := by ring
    rw [key]
    linarith

end PaperVIII
