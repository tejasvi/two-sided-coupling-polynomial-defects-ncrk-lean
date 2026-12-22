module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Paper VIII, Theorem 1.2 (1): the threshold conditions at `α = 3/8`

`Thr2A α u` collects what the induction step of Theorem 1.2 (1) needs at `u = c r^{α−1}`: the first three
conditions of (8) (in the form of Paper VII's thresholds, with `β = 1/4 − (3/4)u` and `η = γ^{1/α}`), and the
inequality (9) for every `t` allowed by Step 1 (`t < γ`) and by (10) (`5t < 4 + γ − h₀`):
`(A − t)^{1/α} + (B + t)^{1/α} ≤ β_R`, with `γ = 1 − ((1 − u)/2)^α`, `A = 1 − ((1 − 2u)/4)^α`,
`B = 1 − ((1 − 3u)/4)^α` and `β_R = (1 − 3u)/4`.

* `thr38` — `Thr2A (3/8) u` for every `0 < u ≤ 0.00877`, by explicit rational bounds on the powers (each compared
  through its 8th or 3rd power) and the convexity of `x ↦ x^{8/3}` (`rpow_pair_le`). This replaces the paper's
  comparison with `r₀ = 1025`.
* `u_le_38` — `u = c r^{−5/8} ≤ 0.00877` for `c ≤ 2/3` and `r > 1024`.
-/

@[expose] public section

namespace PaperVIII

/-- The threshold conditions of the induction step of Theorem 1.2 (1) at `u` (see the module docstring). -/
def Thr2A (α u : ℝ) : Prop :=
  u < 1 / 8 ∧ 3 / 2 * (1 - ((1 - u) / 2) ^ α) ^ (1 / α) ≤ (1 / 4 - 3 / 4 * u) - u ∧
    1 < 2 * ((1 / 4 - 3 / 4 * u) - (1 - ((1 - u) / 2) ^ α) ^ (1 / α) / 2) ^ α ∧
    ∀ t : ℝ, 0 ≤ t → t < 1 - ((1 - u) / 2) ^ α →
      5 * t < 4 + (1 - ((1 - u) / 2) ^ α) - 5 * (1 / 4 - 3 / 4 * u) ^ α - ((1 / 4 - 3 / 4 * u) - u) ^ α →
      0 < (1 - ((1 - 2 * u) / 4) ^ α) - t →
      ((1 - ((1 - 2 * u) / 4) ^ α) - t) ^ (1 / α) + ((1 - ((1 - 3 * u) / 4) ^ α) + t) ^ (1 / α) ≤
        (1 - 3 * u) / 4

theorem rpow_natdiv_pow {x : ℝ} (hx : 0 ≤ x) (m n : ℕ) (hn : n ≠ 0) :
    (x ^ ((m : ℝ) / n)) ^ n = x ^ m := by
  rw [← Real.rpow_mul_natCast hx, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn), Real.rpow_natCast]

theorem le_rpow_natdiv {x L : ℝ} (hx : 0 ≤ x) (hL : 0 ≤ L) {m n : ℕ} (hn : n ≠ 0) (h : L ^ n ≤ x ^ m) :
    L ≤ x ^ ((m : ℝ) / n) := by
  rw [← pow_le_pow_iff_left₀ hL (Real.rpow_nonneg hx _) hn, rpow_natdiv_pow hx m n hn]
  exact h

theorem rpow_natdiv_le {x M : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M) {m n : ℕ} (hn : n ≠ 0) (h : x ^ m ≤ M ^ n) :
    x ^ ((m : ℝ) / n) ≤ M := by
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg hx _) hM hn, rpow_natdiv_pow hx m n hn]
  exact h

/-- For `f` convex on `[0, ∞)` and `0 ≤ x₁ ≤ z ≤ x₂`: `f z + f (x₁ + x₂ − z) ≤ f x₁ + f x₂`. -/
theorem convex_pair {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) {x₁ x₂ z : ℝ} (h0 : 0 ≤ x₁) (h1 : x₁ ≤ z)
    (h2 : z ≤ x₂) : f z + f (x₁ + x₂ - z) ≤ f x₁ + f x₂ := by
  rcases eq_or_lt_of_le (h1.trans h2) with h | h
  · have hz : z = x₁ := le_antisymm (h ▸ h2) h1
    have hz' : x₁ + x₂ - z = x₂ := by rw [hz]; ring
    rw [hz', hz]
  · have hd : 0 < x₂ - x₁ := by linarith
    have ha : 0 ≤ (x₂ - z) / (x₂ - x₁) := div_nonneg (by linarith) hd.le
    have hb : 0 ≤ (z - x₁) / (x₂ - x₁) := div_nonneg (by linarith) hd.le
    have hab : (x₂ - z) / (x₂ - x₁) + (z - x₁) / (x₂ - x₁) = 1 := by field_simp; ring
    have hba : (z - x₁) / (x₂ - x₁) + (x₂ - z) / (x₂ - x₁) = 1 := by rw [add_comm]; exact hab
    have hx1 : x₁ ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr h0
    have hx2 : x₂ ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
    have k1 := hf.2 hx1 hx2 ha hb hab
    have k2 := hf.2 hx1 hx2 hb ha hba
    have e1 : ((x₂ - z) / (x₂ - x₁)) • x₁ + ((z - x₁) / (x₂ - x₁)) • x₂ = z := by
      simp only [smul_eq_mul]; field_simp; ring
    have e2 : ((z - x₁) / (x₂ - x₁)) • x₁ + ((x₂ - z) / (x₂ - x₁)) • x₂ = x₁ + x₂ - z := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [e1] at k1
    rw [e2] at k2
    simp only [smul_eq_mul] at k1 k2
    have e3 : (x₂ - z) / (x₂ - x₁) * f x₁ + (z - x₁) / (x₂ - x₁) * f x₂ +
        ((z - x₁) / (x₂ - x₁) * f x₁ + (x₂ - z) / (x₂ - x₁) * f x₂) = f x₁ + f x₂ := by
      have h3 : (z - x₁) / (x₂ - x₁) = 1 - (x₂ - z) / (x₂ - x₁) := by linarith
      rw [h3]; ring
    linarith

/-- For `p ≥ 1`, `0 ≤ s ≤ T ≤ a ≤ b`: `(a − s)^p + (b + s)^p ≤ (a − T)^p + (b + T)^p`. -/
theorem rpow_pair_le {p a b s T : ℝ} (hp : 1 ≤ p) (hs0 : 0 ≤ s) (hsT : s ≤ T) (hTa : T ≤ a) (hab : a ≤ b) :
    (a - s) ^ p + (b + s) ^ p ≤ (a - T) ^ p + (b + T) ^ p := by
  have h := convex_pair (convexOn_rpow hp) (x₁ := a - T) (x₂ := b + T) (z := a - s) (by linarith)
    (by linarith) (by linarith)
  have e : a - T + (b + T) - (a - s) = b + s := by ring
  simp only [e] at h
  exact h

theorem e38 : (3 / 8 : ℝ) = ((3 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) := by norm_num

theorem e83 : (1 / (3 / 8) : ℝ) = ((8 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) := by norm_num

/-- `L ≤ x^{3/8}` from `L^8 ≤ x^3`. -/
theorem le_rpow38 {x L : ℝ} (hx : 0 ≤ x) (hL : 0 ≤ L) (h : L ^ 8 ≤ x ^ 3) : L ≤ x ^ (3 / 8 : ℝ) := by
  rw [e38]; exact le_rpow_natdiv hx hL (by norm_num) h

/-- `x^{8/3} ≤ M` from `x^8 ≤ M^3`. -/
theorem rpow83_le {x M : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M) (h : x ^ 8 ≤ M ^ 3) : x ^ (1 / (3 / 8) : ℝ) ≤ M := by
  rw [e83]; exact rpow_natdiv_le hx hM (by norm_num) h

/-- **The thresholds at `α = 3/8`** for every `0 < u ≤ 0.00877`. -/
theorem thr38 {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 877 / 100000) : Thr2A (3 / 8) u := by
  -- `((1 − u)/2)^{3/8} ≥ 0.7685`, so `γ ≤ 0.2315`
  have hx1 : (0 : ℝ) ≤ (1 - u) / 2 := by linarith
  have hy : 7685 / 10000 ≤ ((1 - u) / 2) ^ (3 / 8 : ℝ) := by
    refine le_rpow38 hx1 (by norm_num) ?_
    calc (7685 / 10000 : ℝ) ^ 8 ≤ (495615 / 1000000) ^ 3 := by norm_num
      _ ≤ ((1 - u) / 2) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hy1 : ((1 - u) / 2) ^ (3 / 8 : ℝ) ≤ 1 := Real.rpow_le_one hx1 (by linarith) (by norm_num)
  have hγ0 : 0 ≤ 1 - ((1 - u) / 2) ^ (3 / 8 : ℝ) := by linarith
  -- `η = γ^{8/3} ≤ 0.0203`
  have hη : (1 - ((1 - u) / 2) ^ (3 / 8 : ℝ)) ^ (1 / (3 / 8) : ℝ) ≤ 203 / 10000 := by
    refine rpow83_le hγ0 (by norm_num) ?_
    calc (1 - ((1 - u) / 2) ^ (3 / 8 : ℝ)) ^ 8 ≤ (2315 / 10000) ^ 8 :=
          pow_le_pow_left₀ hγ0 (by linarith) 8
      _ ≤ (203 / 10000) ^ 3 := by norm_num
  have hη0 : 0 ≤ (1 - ((1 - u) / 2) ^ (3 / 8 : ℝ)) ^ (1 / (3 / 8) : ℝ) := Real.rpow_nonneg hγ0 _
  -- `β^{3/8} ≥ 0.5886`, `(β − u)^{3/8} ≥ 0.5806`, `((1 − 2u)/4)^{3/8} ≥ 0.5906`
  have hβ : 5886 / 10000 ≤ (1 / 4 - 3 / 4 * u) ^ (3 / 8 : ℝ) := by
    refine le_rpow38 (by linarith) (by norm_num) ?_
    calc (5886 / 10000 : ℝ) ^ 8 ≤ (2434225 / 10000000) ^ 3 := by norm_num
      _ ≤ (1 / 4 - 3 / 4 * u) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hβu : 5806 / 10000 ≤ ((1 / 4 - 3 / 4 * u) - u) ^ (3 / 8 : ℝ) := by
    refine le_rpow38 (by linarith) (by norm_num) ?_
    calc (5806 / 10000 : ℝ) ^ 8 ≤ (2346525 / 10000000) ^ 3 := by norm_num
      _ ≤ ((1 / 4 - 3 / 4 * u) - u) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hxA : 5906 / 10000 ≤ ((1 - 2 * u) / 4) ^ (3 / 8 : ℝ) := by
    refine le_rpow38 (by linarith) (by norm_num) ?_
    calc (5906 / 10000 : ℝ) ^ 8 ≤ (245615 / 1000000) ^ 3 := by norm_num
      _ ≤ ((1 - 2 * u) / 4) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hxB : 5886 / 10000 ≤ ((1 - 3 * u) / 4) ^ (3 / 8 : ℝ) := by
    have e : (1 - 3 * u) / 4 = 1 / 4 - 3 / 4 * u := by ring
    rw [e]; exact hβ
  unfold Thr2A
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · -- `2 (β − η/2)^{3/8} > 1`
    have h0 : (0 : ℝ) ≤ (1 / 4 - 3 / 4 * u) - (1 - ((1 - u) / 2) ^ (3 / 8 : ℝ)) ^ (1 / (3 / 8) : ℝ) / 2 := by
      linarith
    have h1 : (51 / 100 : ℝ) ≤
        ((1 / 4 - 3 / 4 * u) - (1 - ((1 - u) / 2) ^ (3 / 8 : ℝ)) ^ (1 / (3 / 8) : ℝ) / 2) ^ (3 / 8 : ℝ) := by
      refine le_rpow38 h0 (by norm_num) ?_
      calc (51 / 100 : ℝ) ^ 8 ≤ (2332 / 10000) ^ 3 := by norm_num
        _ ≤ ((1 / 4 - 3 / 4 * u) - (1 - ((1 - u) / 2) ^ (3 / 8 : ℝ)) ^ (1 / (3 / 8) : ℝ) / 2) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) (by linarith) 3
    linarith
  · intro t ht0 _ ht5 hAt
    have htT : t ≤ 14158 / 100000 := by linarith
    have hA : 1 - ((1 - 2 * u) / 4) ^ (3 / 8 : ℝ) ≤ 4094 / 10000 := by linarith
    have hB : 1 - ((1 - 3 * u) / 4) ^ (3 / 8 : ℝ) ≤ 4114 / 10000 := by linarith
    have hB0 : 0 ≤ 1 - ((1 - 3 * u) / 4) ^ (3 / 8 : ℝ) + t := by
      have : ((1 - 3 * u) / 4) ^ (3 / 8 : ℝ) ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
      linarith
    have hp0 : (0 : ℝ) ≤ 1 / (3 / 8) := by norm_num
    have k1 : ((1 - ((1 - 2 * u) / 4) ^ (3 / 8 : ℝ)) - t) ^ (1 / (3 / 8) : ℝ) ≤
        (4094 / 10000 - t) ^ (1 / (3 / 8) : ℝ) :=
      Real.rpow_le_rpow hAt.le (by linarith) hp0
    have k2 : ((1 - ((1 - 3 * u) / 4) ^ (3 / 8 : ℝ)) + t) ^ (1 / (3 / 8) : ℝ) ≤
        (4114 / 10000 + t) ^ (1 / (3 / 8) : ℝ) :=
      Real.rpow_le_rpow hB0 (by linarith) hp0
    have k3 := rpow_pair_le (p := 1 / (3 / 8)) (a := 4094 / 10000) (b := 4114 / 10000) (s := t)
      (T := 14158 / 100000) (by norm_num) ht0 htT (by norm_num) (by norm_num)
    have k4 : (4094 / 10000 - 14158 / 100000 : ℝ) ^ (1 / (3 / 8) : ℝ) ≤ 299 / 10000 :=
      rpow83_le (by norm_num) (by norm_num) (by norm_num)
    have k5 : (4114 / 10000 + 14158 / 100000 : ℝ) ^ (1 / (3 / 8) : ℝ) ≤ 2061 / 10000 :=
      rpow83_le (by norm_num) (by norm_num) (by norm_num)
    linarith

/-- `u = c r^{−5/8} ≤ 0.00877` for `0 < c ≤ 2/3` and `r > 1024` (with `c r^{3/8} = u r`), and `u > 0`. -/
theorem u_le_38 {c u : ℝ} {r : ℕ} (hc0 : 0 < c) (hc : c ≤ 2 / 3) (hr : 1024 < r)
    (hu : c * (r : ℝ) ^ (3 / 8 : ℝ) = u * r) : 0 < u ∧ u ≤ 877 / 100000 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr1 : (1024 : ℝ) ≤ r := by exact_mod_cast hr.le
  have hR : 0 < (r : ℝ) ^ (3 / 8 : ℝ) := Real.rpow_pos_of_pos hr0 _
  have hu0 : 0 < u := by
    have : 0 < u * r := by rw [← hu]; positivity
    exact (mul_pos_iff_of_pos_right hr0).mp this
  refine ⟨hu0, ?_⟩
  have h8 : ((r : ℝ) ^ (3 / 8 : ℝ)) ^ 8 = (r : ℝ) ^ 3 := by rw [e38]; exact rpow_natdiv_pow hr0.le 3 8 (by norm_num)
  have key8 : (c * (r : ℝ) ^ (3 / 8 : ℝ)) ^ 8 ≤ (877 / 100000 * (r : ℝ)) ^ 8 := by
    rw [mul_pow, h8, mul_pow]
    have hc8 : c ^ 8 ≤ (2 / 3) ^ 8 := pow_le_pow_left₀ hc0.le hc 8
    have hr5 : (1024 : ℝ) ^ 5 ≤ (r : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hr1 5
    have hr3 : 0 ≤ (r : ℝ) ^ 3 := by positivity
    have key : (2 / 3 : ℝ) ^ 8 ≤ (877 / 100000) ^ 8 * 1024 ^ 5 := by norm_num
    calc c ^ 8 * (r : ℝ) ^ 3 ≤ (2 / 3) ^ 8 * (r : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hc8 hr3
      _ ≤ (877 / 100000) ^ 8 * 1024 ^ 5 * (r : ℝ) ^ 3 := mul_le_mul_of_nonneg_right key hr3
      _ ≤ (877 / 100000) ^ 8 * (r : ℝ) ^ 5 * (r : ℝ) ^ 3 := by gcongr
      _ = (877 / 100000) ^ 8 * (r : ℝ) ^ 8 := by ring
  have hur : c * (r : ℝ) ^ (3 / 8 : ℝ) ≤ 877 / 100000 * r :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (8 : ℕ) ≠ 0)).mp key8
  rw [hu] at hur
  exact le_of_mul_le_mul_right hur hr0

end PaperVIII

end
