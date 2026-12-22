/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.LogBound
import PaperVII.SmallRanks

/-!
# Theorem 1.2(1): `M(r) ≤ 2r − ⌊log₂ r⌋` for `r ≥ 16`

* `ncrk_le_Ulog`: over an infinite field `K`, with no named hypothesis, every space satisfies
  `ncrk L ≤ Ulog(crk L)`. The proof is a strong induction on `crk L`:
  - `crk L ≤ 31`: the table `smallBound` (`ncrk_le_smallBound`, `smallBound_le_Ulog`).
  - odd `crk L`: doubling, through the master step with `r_min = 0`.
  - even `crk L = 2k`: the master step with `r_min = k`, then `even_contra`.
* `logBound : LogBound K` and `mmaxLogBound : MmaxLogBound`, which is **Theorem 1.2(1)**.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV PaperVI

namespace PaperVII

variable {K : Type*} [Field K]

theorem ncrk_le_Ulog_aux [Infinite K] : ∀ (r : ℕ) (m n : Type) [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)), crk L = r → ncrk L ≤ Ulog r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro m n _ _ L hr
  classical
  by_cases hr31 : r ≤ 31
  · rw [← hr]; exact (ncrk_le_smallBound L (by omega)).trans (smallBound_le_Ulog (by omega))
  by_contra hcon
  push Not at hcon
  have hIH : ∀ c s, c < r → Realized K c s → s ≤ Ulog c := by
    rintro c s hc ⟨p, q, _, _, M, hMc, hMs⟩
    rw [← hMs]; exact ih c hc p q M hMc
  have hUr : r ≤ Ulog r := by
    rw [Ulog_of_ge (by omega)]; have := log_lt_self (t := r) (by omega); omega
  have hN : crk L + (ncrk L - r) ≤ ncrk L := by omega
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' r
  · -- even `r = 2k`
    have hk16 : 16 ≤ k := by omega
    have hUd := Ulog_double hk16
    rw [← hk] at hUd
    have hNk : Ulog k ≤ ncrk L - r := by omega
    have hmin : ∀ (p q : Type) [Fintype p] [Fintype q] (M : Submodule K (Matrix p q K)),
        ncrk L - r ≤ ncrk M → k ≤ crk M := by
      intro p q _ _ M hM
      by_contra hlt
      push Not at hlt
      have h1 := ih (crk M) (by omega) p q M rfl
      have h2 : Ulog (crk M) < Ulog k := Ulog_lt_iff.mpr hlt
      omega
    obtain ⟨rQ, rR, nQ, nR, p, c12, k2, qs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
      master_step L hN hmin
    rw [hr] at h1 h11 h12
    have hQ := hIH _ _ (by omega) h3
    have hrQ : k ≤ rQ := Ulog_le_iff.mp (by omega)
    have hrQe : rQ = k := by omega
    have hrRe : rR = k := by omega
    have hp := hIH _ _ (by omega) h9
    have hc12 : c12 = 0 := by
      by_contra hc
      have := Ulog_def_small.1 (show 1 ≤ c12 by omega)
      omega
    have hp0 : p = 0 := by
      rw [hc12, Ulog_small.1] at hp; omega
    have hqs : qs = Ulog k := by
      rw [hrQe] at hQ; omega
    have hk2 := hIH _ _ (by omega) h10
    have hk2e : k2 = k := by
      have := Ulog_le_iff.mp (show Ulog k ≤ Ulog k2 by omega)
      omega
    have hUk : Ulog k = 2 * k - Nat.log 2 k := Ulog_of_ge hk16
    have hlk : Nat.log 2 k < k := log_lt_self (by omega)
    obtain ⟨rQQ, a, b, σ, c12', c21', pc, qc, cR, cB, nB, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12,
      g13, g14, g15, g16⟩ := h12 (by omega) (by omega)
    rw [hk2e] at g1 g4 g5 g6 g12 g14 g15 g16
    have e1 := hIH _ _ (by omega) g1
    have e3 := hIH _ _ (by omega) g3
    have e3' : Ulog cR ≤ Ulog (k - rQQ) := Ulog_le_iff.mpr (by omega)
    have e8 := hIH _ _ (by omega) g8
    have e13 := hIH _ _ (by omega) g13
    have e13' : Ulog cB ≤ Ulog ((k - b) + σ + c21' - rQQ) := Ulog_le_iff.mpr (by omega)
    refine even_contra (k := k) (rQQ := rQQ) (a := a) (b := b) (σ := σ) (c12' := c12') (c21' := c21') hk16
      (by omega) (by omega) (by omega) (by omega) (by omega) g6 g10 g7 (by omega) ?_
    intro hb
    have := g15 (by omega)
    omega
  · -- odd `r = 2k + 1`
    have hk16 : 16 ≤ k := by omega
    have hUd := Ulog_double_succ hk16
    rw [← hk] at hUd
    obtain ⟨rQ, rR, nQ, nR, p, c12, k2, qs, h1, h2, h3, h4, h5, h6, -⟩ :=
      master_step L hN (rmin := 0) (fun _ _ _ _ _ _ => Nat.zero_le _)
    rw [hr] at h1
    have hQ := hIH _ _ (by omega) h3
    have : Ulog rQ ≤ Ulog k := Ulog_le_iff.mpr (by omega)
    omega

/-- `ncrk L ≤ Ulog(crk L)` over an infinite field, with no named hypothesis. -/
theorem ncrk_le_Ulog [Infinite K] {m n : Type} [Fintype m] [Fintype n]
    (L : Submodule K (Matrix m n K)) : ncrk L ≤ Ulog (crk L) :=
  ncrk_le_Ulog_aux _ m n L rfl

/-- **Theorem 1.2(1)** over an infinite field `K`, with no named hypothesis. -/
theorem logBound [Infinite K] : LogBound K := by
  intro m n _ _ L h16
  have h := ncrk_le_Ulog L
  rw [Ulog_of_ge h16] at h
  have := log_lt_self (t := crk L) (by omega)
  omega

/-- **Theorem 1.2(1)** for Paper III's `M(r)`, with no named hypothesis. -/
theorem mmaxLogBound : MmaxLogBound := by
  intro r hr
  have h : Mmax r ≤ 2 * r - Nat.log 2 r := by
    refine csSup_le' fun s hs => ?_
    obtain ⟨K, _, _, m, n, _, _, L, hc, rfl⟩ := hs
    have := ncrk_le_Ulog L
    rwa [hc, Ulog_of_ge hr] at this
  have := log_lt_self (t := r) (by omega)
  omega

end PaperVII
