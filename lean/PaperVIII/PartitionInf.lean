import PaperVIII.Partition39

/-!
# Paper VIII, Theorem 1.2 (3): the partition-rank bounds under the paper's hypothesis

The included MLNC modules of the Paper VII Lean record prove Paper III, Theorem 1.3 (2) for an `𝓜_d`-matrix `M`
over a field `F` with `CR(M) ≥ 2` when `F` is infinite or `MRk_F(M) = CR(M)` (`MLNC.thm_pr_ub`). They use the MLNC
encoding of `𝓜_d`-matrices (`MLNC.MdMatrix`, with `MLNC.commRank`, `MLNC.maxRank` and `MLNC.partitionRank` for
`CR`, `MRk_F` and `PR_F`). Their defect `MLNC.deltaM` is at least `PaperIV.deltaM` (`MLNCBridge.deltaM_le` with
`MLNCBridge.mmax_le`), so the bounds of `Partition.lean` and `Partition39.lean` on `δ_M` give:

* `deltaM_mlnc_le` — `δ_M(r) ≤ 2r` for the defect of the MLNC modules;
* `pr_any_of` — the partition-rank bounds with defect `c r^α`, from `δ_M(r) ≥ c r^α` (`r ≥ 2`) for
  `PaperIV.deltaM`;
* `pr38_any`, `pr39_any` — **Theorem 1.2 (3), the partition-rank bounds**, under the paper's hypothesis (`F`
  infinite, or `MRk_F(M) = r`): `PR_F(M) ≤ 4r − (2/3) r^{3/8}` (`d = 2`), `PR_F(M) ≤ 2^d r − (2/3) d r^{3/8}`
  (`d ≥ 3`), and the same with `(1/2) r^{39/100}`.
-/

namespace PaperVIII

/-- `δ_M(r) ≤ 2r` for the defect of the MLNC modules. -/
theorem deltaM_mlnc_le (r : ℕ) : MLNC.deltaM r ≤ 2 * r := Nat.sub_le _ _

/-- The partition-rank bounds of Paper III, Theorem 1.3 (2), with the defect `c r^α`, for an `𝓜_d`-matrix `M`
with `CR(M) ≥ 2` over a field `F` that is infinite or has `MRk_F(M) = CR(M)`, from the hypothesis
`δ_M(r) ≥ c r^α` (`r ≥ 2`) on `PaperIV.deltaM`. -/
theorem pr_any_of {c α : ℝ} (hδ : ∀ r : ℕ, 2 ≤ r → c * (r : ℝ) ^ α ≤ (PaperIV.deltaM r : ℝ))
    (F : Type) [Field F] {d : ℕ} (n : Fin d → ℕ) (a b : Type) [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (M : MLNC.MdMatrix F n a b) (hk : 2 ≤ MLNC.commRank M)
    (hF : Infinite F ∨ MLNC.maxRank M = MLNC.commRank M) :
    (d = 2 → (MLNC.partitionRank M : ℝ) ≤ 4 * (MLNC.commRank M : ℝ) - c * (MLNC.commRank M : ℝ) ^ α) ∧
    (3 ≤ d → (MLNC.partitionRank M : ℝ) ≤
      2 ^ d * (MLNC.commRank M : ℝ) - c * (d : ℝ) * (MLNC.commRank M : ℝ) ^ α) := by
  obtain ⟨h2, h3⟩ := MLNC.thm_pr_ub F d n a b M hk hF
  have hle := MLNCBridge.deltaM_le MLNCBridge.mmax_le (MLNC.commRank M)
  have hδ' : c * (MLNC.commRank M : ℝ) ^ α ≤ (MLNC.deltaM (MLNC.commRank M) : ℝ) :=
    (hδ _ hk).trans (by exact_mod_cast hle)
  have h2r := deltaM_mlnc_le (MLNC.commRank M)
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · have h : (MLNC.partitionRank M : ℝ) ≤
        ((4 * MLNC.commRank M - MLNC.deltaM (MLNC.commRank M) : ℕ) : ℝ) := by
      exact_mod_cast h2 hd
    rw [Nat.cast_sub (by omega)] at h
    push_cast at h
    linarith
  · have h2d : 2 * d ≤ 2 ^ d := (PaperVII.two_mul_lt_two_pow hd).le
    have hdd : d * MLNC.deltaM (MLNC.commRank M) ≤ 2 ^ d * MLNC.commRank M :=
      calc d * MLNC.deltaM (MLNC.commRank M) ≤ d * (2 * MLNC.commRank M) := Nat.mul_le_mul_left d h2r
        _ = (2 * d) * MLNC.commRank M := by ring
        _ ≤ 2 ^ d * MLNC.commRank M := Nat.mul_le_mul_right _ h2d
    have h : (MLNC.partitionRank M : ℝ) ≤
        ((2 ^ d * MLNC.commRank M - d * MLNC.deltaM (MLNC.commRank M) : ℕ) : ℝ) := by
      exact_mod_cast h3 hd
    rw [Nat.cast_sub hdd] at h
    push_cast at h
    have hm := mul_le_mul_of_nonneg_left hδ' (Nat.cast_nonneg (α := ℝ) d)
    have key : c * (d : ℝ) * (MLNC.commRank M : ℝ) ^ α = (d : ℝ) * (c * (MLNC.commRank M : ℝ) ^ α) := by ring
    rw [key]
    linarith

/-- **Theorem 1.2 (3), the partition-rank bounds with exponent `3/8`**, for an `𝓜_d`-matrix `M` over a field `F`
(`F, a, b : Type`) with `r = CR(M) ≥ 2`, when `F` is infinite or `MRk_F(M) = r`: `PR_F(M) ≤ 4r − (2/3) r^{3/8}`
(`d = 2`) and `PR_F(M) ≤ 2^d r − (2/3) d r^{3/8}` (`d ≥ 3`), with no named input. -/
theorem pr38_any (F : Type) [Field F] {d : ℕ} (n : Fin d → ℕ) (a b : Type) [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (M : MLNC.MdMatrix F n a b) (hk : 2 ≤ MLNC.commRank M)
    (hF : Infinite F ∨ MLNC.maxRank M = MLNC.commRank M) :
    (d = 2 → (MLNC.partitionRank M : ℝ) ≤
      4 * (MLNC.commRank M : ℝ) - 2 / 3 * (MLNC.commRank M : ℝ) ^ (3 / 8 : ℝ)) ∧
    (3 ≤ d → (MLNC.partitionRank M : ℝ) ≤
      2 ^ d * (MLNC.commRank M : ℝ) - 2 / 3 * (d : ℝ) * (MLNC.commRank M : ℝ) ^ (3 / 8 : ℝ)) :=
  pr_any_of (fun _ hr => deltaM38 hr) F n a b M hk hF

/-- **Theorem 1.2 (3), the partition-rank bounds with exponent `39/100`**, for an `𝓜_d`-matrix `M` over a field
`F` (`F, a, b : Type`) with `r = CR(M) ≥ 2`, when `F` is infinite or `MRk_F(M) = r`:
`PR_F(M) ≤ 4r − (1/2) r^{39/100}` (`d = 2`) and `PR_F(M) ≤ 2^d r − (1/2) d r^{39/100}` (`d ≥ 3`), with no named
input. -/
theorem pr39_any (F : Type) [Field F] {d : ℕ} (n : Fin d → ℕ) (a b : Type) [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (M : MLNC.MdMatrix F n a b) (hk : 2 ≤ MLNC.commRank M)
    (hF : Infinite F ∨ MLNC.maxRank M = MLNC.commRank M) :
    (d = 2 → (MLNC.partitionRank M : ℝ) ≤
      4 * (MLNC.commRank M : ℝ) - 1 / 2 * (MLNC.commRank M : ℝ) ^ (39 / 100 : ℝ)) ∧
    (3 ≤ d → (MLNC.partitionRank M : ℝ) ≤
      2 ^ d * (MLNC.commRank M : ℝ) - 1 / 2 * (d : ℝ) * (MLNC.commRank M : ℝ) ^ (39 / 100 : ℝ)) :=
  pr_any_of (fun _ hr => deltaM39 hr) F n a b M hk hF

end PaperVIII
