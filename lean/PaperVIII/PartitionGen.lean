import PaperVIII.CoupledGen
import PaperVIII.PartitionInf

/-!
# Paper VIII, Theorem 1.2 (3) for every `α < α₂*`

* `thm12_3_deltaM` — **Theorem 1.2 (3), first claim**: for every `0 < α < α₂*` there is `c ∈ (0, 1]` with
  `δ_M(r) ≥ c r^α` for every `r ≥ 2` (from `thm12_2` by `mmax_le_of_bound` and `deltaM_ge_of_bound`).
* `thm12_3_pr` — the partition-rank bounds with defect `c r^α` for every `0 < α < α₂*`, for an `𝓜_d`-matrix over a
  field that is infinite or has `MRk_F(M) = r` (from `thm12_3_deltaM` by `pr_any_of`); the paper states them for
  the exponents `3/8` and `39/100` (`pr38_any`, `pr39_any`).
-/

namespace PaperVIII

/-- **Theorem 1.2 (3), first claim, for every `0 < α < α₂*`**: there is `c ∈ (0, 1]` with `δ_M(r) ≥ c r^α` for
every `r ≥ 2`, with no named input. -/
theorem thm12_3_deltaM {α : ℝ} (hα0 : 0 < α) (hα : α < alpha2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ r : ℕ, 2 ≤ r → c * (r : ℝ) ^ α ≤ (PaperIV.deltaM r : ℝ) := by
  obtain ⟨c, hc0, hc1, h⟩ := thm12_2.{0} hα0 hα
  have hα1 : α ≤ 1 := by linarith [alpha2_spec.2.1]
  refine ⟨c, hc0, hc1, fun r hr => ?_⟩
  refine deltaM_ge_of_bound hc0.le hc1 hα0 hα1 (fun t ht => ?_) hr
  refine mmax_le_of_bound hc0.le hc1 hα1 ?_ ht
  intro K _ _ p q _ _ _ _ X
  exact h K X

/-- **The partition-rank bounds for every `0 < α < α₂*`**: there is `c ∈ (0, 1]` such that every `𝓜_d`-matrix
`M` (`F, a, b : Type`) with `r = CR(M) ≥ 2` over a field `F` that is infinite or has `MRk_F(M) = r` satisfies
`PR_F(M) ≤ 4r − c r^α` (`d = 2`) and `PR_F(M) ≤ 2^d r − c d r^α` (`d ≥ 3`), with no named input. -/
theorem thm12_3_pr {α : ℝ} (hα0 : 0 < α) (hα : α < alpha2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (F : Type) [Field F] {d : ℕ} (n : Fin d → ℕ) (a b : Type) [Fintype a]
      [Fintype b] [DecidableEq a] [DecidableEq b] (M : MLNC.MdMatrix F n a b), 2 ≤ MLNC.commRank M →
      (Infinite F ∨ MLNC.maxRank M = MLNC.commRank M) →
      (d = 2 → (MLNC.partitionRank M : ℝ) ≤ 4 * (MLNC.commRank M : ℝ) - c * (MLNC.commRank M : ℝ) ^ α) ∧
      (3 ≤ d → (MLNC.partitionRank M : ℝ) ≤
        2 ^ d * (MLNC.commRank M : ℝ) - c * (d : ℝ) * (MLNC.commRank M : ℝ) ^ α) := by
  obtain ⟨c, hc0, hc1, hδ⟩ := thm12_3_deltaM hα0 hα
  exact ⟨c, hc0, hc1, fun F _ d n a b _ _ _ _ M hk hF => pr_any_of hδ F n a b M hk hF⟩

end PaperVIII
