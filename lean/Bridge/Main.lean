import Bridge.Iface
import Bridge.Mmax
import Bridge.Encode
import MLNC.Main

/-!
# Bridge: `PaperIV.PaperIII_Thm13` from Theorem 1.3 of the MLNC library
-/

namespace MLNCBridge

/-- `δ_M` of Paper IV is at most `δ_M` of the MLNC library. -/
theorem deltaM_le (hle : stmt_mmax_le) (r : ℕ) : PaperIV.deltaM r ≤ MLNC.deltaM r := by
  unfold PaperIV.deltaM MLNC.deltaM
  apply Nat.sub_le_sub_left
  apply Finset.sup_mono_fun
  intro xy _
  exact Nat.add_le_add (min_le_min_left _ (hle _)) (min_le_min_left _ (hle _))

/-- **[Tom26c, Theorem 1.3(1)–(2)]** in the encoding of the Paper IV formalization, for `F a b : Type`. -/
theorem PaperIII_Thm13_of (henc : stmt_encode) (hle : stmt_mmax_le) (F : Type) [Field F] [Fintype F]
    [DecidableEq F] {d : ℕ} (n : Fin d → ℕ) (a b : Type) [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] : PaperIV.PaperIII_Thm13 F n a b := by
  intro M hM
  obtain ⟨A, hCR, hMRk, hPR⟩ := henc F d n a b M hM
  have hPRle : PaperIV.PR M ≤ MLNC.partitionRank A := Nat.sInf_le hPR
  refine ⟨fun h1 => ?_, fun h2 hmr => ?_⟩
  · have hA : MLNC.partitionRank A = 1 := MLNC.thm_cr_one F d n a b A (hCR ▸ h1)
    refine le_antisymm (hA ▸ hPRle) ?_
    rcases Nat.eq_zero_or_pos (PaperIV.PR M) with h0 | h0
    · exfalso
      have hmem : PaperIV.HasPRDecomp M (PaperIV.PR M) :=
        Nat.sInf_mem (s := {R | PaperIV.HasPRDecomp M R}) ⟨_, hPR⟩
      rw [h0] at hmem
      obtain ⟨S, u, v, -, -, hM0⟩ := hmem
      have hz : M = 0 := by rw [hM0]; simp
      have hc : PaperIV.CR M = 0 := by
        rw [hz]
        unfold PaperIV.CR
        simp
      omega
    · exact h0
  · have hr : 2 ≤ MLNC.commRank A := hCR ▸ h2
    have hmr' : MLNC.maxRank A = MLNC.commRank A := by rw [← hMRk, ← hCR]; exact hmr
    obtain ⟨h2', h3'⟩ := MLNC.thm_pr_ub F d n a b A hr (Or.inr hmr')
    have hδ := deltaM_le hle (MLNC.commRank A)
    refine ⟨fun hd => ?_, fun hd => ?_⟩
    · rw [hCR]
      calc PaperIV.PR M ≤ MLNC.partitionRank A := hPRle
        _ ≤ 4 * MLNC.commRank A - MLNC.deltaM (MLNC.commRank A) := h2' hd
        _ ≤ 4 * MLNC.commRank A - PaperIV.deltaM (MLNC.commRank A) := Nat.sub_le_sub_left hδ _
    · rw [hCR]
      calc PaperIV.PR M ≤ MLNC.partitionRank A := hPRle
        _ ≤ 2 ^ d * MLNC.commRank A - d * MLNC.deltaM (MLNC.commRank A) := h3' hd
        _ ≤ 2 ^ d * MLNC.commRank A - d * PaperIV.deltaM (MLNC.commRank A) :=
          Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hδ) _

/-- **[Tom26c, Theorem 1.3(1)–(2)]**, the named hypothesis `PaperIV.PaperIII_Thm13` of the Paper IV
formalization, proved for `F a b : Type`. -/
theorem PaperIII_Thm13_holds (F : Type) [Field F] [Fintype F] [DecidableEq F] {d : ℕ} (n : Fin d → ℕ)
    (a b : Type) [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] : PaperIV.PaperIII_Thm13 F n a b :=
  PaperIII_Thm13_of encode mmax_le F n a b

end MLNCBridge
