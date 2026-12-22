import PaperVII.PolyStep

/-!
# Paper VIII, Theorem 1.2 (2): the chain of Paper VII, Section 3, Step 3, for `Q₀`

`chain4` is the four-line chain of Paper VII, Section 3, Step 3, applied (as in Section 4, part (2), item 4) to the
data of Proposition 2.2 for a space `Q₀` with commutative rank `k` and minimal compression size `qs`, with the
lifted inequality `2((k − b) + σ) ≤ k + a + D` in place of Paper VII's lifted inequality. It gives
`0 < 4(2k − qs) + 2D − 3g(r_{QQ}) − 2g(k − r_{QQ}) − g(c₁₂' + arg)`, with `g(t) = c t^α` (`PaperVII.gF`) and
`arg = (k − b) + σ + c₂₁' − r_{QQ}`; here `2k − qs` is the paper's `g_{p₁'}` and `D` its `Δ''`.
-/

namespace PaperVIII

open PaperVII

/-- **The chain of Paper VII, Section 3, Step 3** (see the module docstring). -/
theorem chain4 {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc0 : 0 ≤ c)
    {k qs rQQ a b σ c12' c21' pc nB : ℕ} {D : ℝ}
    (hA1 : ((qs - k : ℕ) : ℝ) ≤ 2 * rQQ - gF c α rQQ)
    (hB1 : ((a + b : ℕ) : ℝ) ≤ 2 * ((k - rQQ : ℕ) : ℝ) - gF c α (k - rQQ))
    (hkq : k < qs) (hrQQk : rQQ ≤ k) (hbk : b ≤ k)
    (hpc : (pc : ℝ) ≤ 2 * c12' - gF c α c12') (hF : c12' + c21' ≤ σ) (harg : rQQ ≤ (k - b) + σ + c21')
    (hnB : (nB : ℝ) ≤ 2 * (((k - b) + σ + c21' - rQQ : ℕ) : ℝ) - gF c α ((k - b) + σ + c21' - rQQ))
    (hD : qs < k + pc + nB) (hlift : 2 * (((k - b : ℕ) : ℝ) + σ) ≤ k + a + D) :
    0 < 4 * (2 * (k : ℝ) - qs) + 2 * D - 3 * gF c α rQQ - 2 * gF c α (k - rQQ) -
      gF c α (c12' + ((k - b) + σ + c21' - rQQ)) := by
  set A := (k - b) + σ + c21' - rQQ with hA
  have hqsk : ((qs - k : ℕ) : ℝ) = qs - k := by rw [Nat.cast_sub hkq.le]
  have hkr : ((k - rQQ : ℕ) : ℝ) = k - rQQ := by rw [Nat.cast_sub hrQQk]
  have hkb : ((k - b : ℕ) : ℝ) = k - b := by rw [Nat.cast_sub hbk]
  have hAr : (A : ℝ) = (k : ℝ) - b + σ + c21' - rQQ := by
    rw [hA, Nat.cast_sub harg]
    push_cast [hbk]
    ring
  rw [hqsk] at hA1
  rw [hkr] at hB1
  push_cast at hB1
  rw [hAr] at hnB
  rw [hkb] at hlift
  have hD' : (qs : ℝ) < k + pc + nB := by exact_mod_cast hD
  have hF' : (c12' : ℝ) + c21' ≤ σ := by exact_mod_cast hF
  have hsub : gF c α (c12' + A) ≤ gF c α c12' + gF c α A := by
    unfold gF
    push_cast
    have h := Real.rpow_add_le_add_rpow (Nat.cast_nonneg (α := ℝ) c12') (Nat.cast_nonneg (α := ℝ) A) hα0.le
      hα1.le
    have h2 := mul_le_mul_of_nonneg_left h hc0
    rw [mul_add] at h2
    exact h2
  linarith

end PaperVIII
