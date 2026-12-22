module

public import PaperIII.DeltaM
public import PaperIII.Thm12Three

/-!
# Theorem 1.3 (2): the remaining lower bounds on `δ_M`

Same setting as `DeltaM.lean`: `M` is an abstract monotone function. `deltaM_pow` assumes `M ≤ H₁₂`;
`deltaM_superlog` assumes only `M(t) ≤ 2t`.

* `deltaM_pow` — (c) `δ_M(2^k) ≥ 6` for every `k ≥ 4`.
* `deltaM_superlog` — (e) `δ_M(r) ≥ c_K ∏_{j=1}^{K} log₂^{(j)} r` for every `K ≥ 1` and `r ≥ 4 R_K`, from
  Theorem 1.2 (3) for `Δ_M(t) = 2t − M(t)` and `M(t) ≤ 2t`.

For (c), the paper evaluates `H ≥ H₁₂` case by case along the lowest `1`-bit of `x`. Here, with
`F(t) = 2t − H₁₂(t)`:
- `F(2z) ≥ F(z)`;
- for odd `x`, `y` with `x + y = 2^k`, `s₂(x) + s₂(y) ≥ k + 1`.

By induction on `k`, these give `F(x) + F(2^k − x) ≥ 6` for `k ≥ 6` and `0 < x < 2^k`. The cases
`k = 4, 5` are checked directly, using `min(r, ·)`.
-/

@[expose] public section

namespace PaperIII

open Real

/-! ### (c) `δ_M(2^k) ≥ 6` -/

/-- `H₁₂(2z) ≤ 2z + H₁₂(z)`, i.e. `F(2z) ≥ F(z)`. -/
theorem H12_double_le (z : ℕ) : H12 (2 * z) ≤ 2 * z + H12 z := by
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · simp [H12_zero]
  by_cases h : z = 2 ∨ z = 4 ∨ z = 6
  · rcases h with rfl | rfl | rfl <;> decide
  · simp only [not_or] at h
    rw [H12_rec (by omega) (by omega) (by omega) (by omega) (by omega),
      show 2 * z / 2 = z by omega]

/-- `s₂(2^j − 1) = j`. -/
theorem s2_two_pow_sub_one : ∀ j, s2 (2 ^ j - 1) = j
  | 0 => by simp [s2]
  | j + 1 => by
    have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    rw [s2_rec, show (2 ^ (j + 1) - 1) / 2 = 2 ^ j - 1 by rw [pow_succ]; omega,
      show (2 ^ (j + 1) - 1) % 2 = 1 by rw [pow_succ]; omega, s2_two_pow_sub_one j]

theorem s2_odd (a : ℕ) : s2 (2 * a + 1) = s2 a + 1 := by
  rw [s2_rec, show (2 * a + 1) / 2 = a by omega, show (2 * a + 1) % 2 = 1 by omega]

theorem H12_pair_sixtyfour : ∀ x < 64, 1 ≤ x → H12 x + H12 (64 - x) + 6 ≤ 128 := by
  decide +kernel

/-- `H₁₂(x) + H₁₂(2^k − x) + 6 ≤ 2^{k+1}` for `k ≥ 6` and `0 < x < 2^k`. -/
theorem H12_pow_pair : ∀ k, 6 ≤ k → ∀ x, 1 ≤ x → x < 2 ^ k →
    H12 x + H12 (2 ^ k - x) + 6 ≤ 2 * 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro x hx1 hx
    have h64 : (2 : ℕ) ^ 6 = 64 := by norm_num
    rw [h64] at hx ⊢
    exact H12_pair_sixtyfour x hx hx1
  | succ k hk ih =>
    intro x hx1 hxk
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    rw [hp] at hxk ⊢
    rcases Nat.even_or_odd' x with ⟨a, rfl | rfl⟩
    · -- `x = 2a`, `2^{k+1} − x = 2 (2^k − a)`
      have ha1 : 1 ≤ a := by omega
      have ha2 : a < 2 ^ k := by omega
      rw [show 2 * 2 ^ k - 2 * a = 2 * (2 ^ k - a) by omega]
      have h1 := H12_double_le a
      have h2 := H12_double_le (2 ^ k - a)
      have := ih a ha1 ha2
      omega
    · -- `x = 2a + 1`, `2^{k+1} − x = 2b + 1` with `a + b = 2^k − 1`
      have hpk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hk6 : 6 ≤ k := hk
      rw [show 2 * 2 ^ k - (2 * a + 1) = 2 * (2 ^ k - 1 - a) + 1 by omega]
      have hs1 := H12_add_s2_le (2 * a + 1)
      have hs2 := H12_add_s2_le (2 * (2 ^ k - 1 - a) + 1)
      rw [s2_odd] at hs1 hs2
      have hsub := s2_add_le (a + (2 ^ k - 1 - a)) a (2 ^ k - 1 - a) rfl
      rw [show a + (2 ^ k - 1 - a) = 2 ^ k - 1 by omega, s2_two_pow_sub_one] at hsub
      omega

theorem H12_pair_sixteen : ∀ x ≤ 16, min 16 (H12 x) + min 16 (H12 (16 - x)) + 6 ≤ 32 := by
  decide +kernel

theorem H12_pair_thirtytwo : ∀ x ≤ 32, min 32 (H12 x) + min 32 (H12 (32 - x)) + 6 ≤ 64 := by
  decide +kernel

variable (M : ℕ → ℕ)

/-- **(c)** `δ_M(2^k) ≥ 6` for every `k ≥ 4`. -/
theorem deltaM_pow (hmono : Monotone M) (hH : ∀ t, M t ≤ H12 t) {k : ℕ} (hk : 4 ≤ k) :
    6 ≤ deltaM M (2 ^ k) := by
  rw [le_deltaM_iff]
  intro x y hxy
  have hyr : M y ≤ M (2 ^ k - x) := hmono (by omega)
  have h1 : min (2 ^ k) (M x) ≤ min (2 ^ k) (H12 x) := min_le_min_left _ (hH x)
  have h2 : min (2 ^ k) (M y) ≤ min (2 ^ k) (H12 (2 ^ k - x)) :=
    min_le_min_left _ (hyr.trans (hH _))
  have hx : x ≤ 2 ^ k := by omega
  suffices H : min (2 ^ k) (H12 x) + min (2 ^ k) (H12 (2 ^ k - x)) + 6 ≤ 2 * 2 ^ k by omega
  rcases Nat.lt_or_ge k 6 with hk6 | hk6
  · interval_cases k
    · have e : (2 : ℕ) ^ 4 = 16 := by norm_num
      rw [e] at hx ⊢
      exact H12_pair_sixteen x hx
    · have e : (2 : ℕ) ^ 5 = 32 := by norm_num
      rw [e] at hx ⊢
      exact H12_pair_thirtytwo x hx
  · have h64 : 64 ≤ 2 ^ k := by
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk6
    have m1 := min_le_left (2 ^ k) (H12 x)
    have m2 := min_le_left (2 ^ k) (H12 (2 ^ k - x))
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · rw [H12_zero]; omega
    rcases Nat.lt_or_ge x (2 ^ k) with hxr | hxr
    · have := H12_pow_pair k hk6 x hx0 hxr
      have := min_le_right (2 ^ k) (H12 x)
      have := min_le_right (2 ^ k) (H12 (2 ^ k - x))
      omega
    · rw [show 2 ^ k - x = 0 by omega, H12_zero]; omega

/-! ### (e) the super-logarithmic bound -/

/-- `(n + 1)² ≤ 2ⁿ` for `n ≥ 6`. -/
theorem succ_sq_le_two_pow : ∀ n, 6 ≤ n → (n + 1) ^ 2 ≤ 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ 2 n]; nlinarith

/-- `s² ≤ 2^s` for real `s ≥ 6`. -/
theorem sq_le_rpow {s : ℝ} (hs : 6 ≤ s) : s ^ 2 ≤ (2 : ℝ) ^ s := by
  set n := ⌊s⌋₊ with hn
  have hn6 : 6 ≤ n := Nat.le_floor (by exact_mod_cast hs)
  have hsn : s < n + 1 := Nat.lt_floor_add_one s
  have h1 : (2 : ℝ) ^ (n : ℝ) ≤ (2 : ℝ) ^ s :=
    rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by linarith))
  have h2 : ((n : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ (n : ℝ) := by
    rw [rpow_natCast]; exact_mod_cast succ_sq_le_two_pow n hn6
  have h3 : s ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by linarith) hsn.le 2
  linarith

/-- For `x ≥ 2^66`: `log₂ x ≥ 66` and `(log₂ x)² ≤ x`. -/
theorem logb_sq_le {x : ℝ} (hx : (2 : ℝ) ^ (66 : ℕ) ≤ x) : 66 ≤ logb 2 x ∧ (logb 2 x) ^ 2 ≤ x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h66 : (66 : ℝ) ≤ logb 2 x := by
    have := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hx
    rw [logb_two_pow] at this
    exact_mod_cast this
  refine ⟨h66, ?_⟩
  have := sq_le_rpow (s := logb 2 x) (by linarith)
  rwa [rpow_logb (by norm_num) (by norm_num) hx0] at this

/-- `∏_{j=1}^{K} log₂^{(j)} x ≤ x/2` for `x ≥ 4 R_K`. -/
theorem prod_ilog_le : ∀ K, 1 ≤ K → ∀ x : ℝ, 4 * (Rseq K : ℝ) ≤ x →
    ∏ j ∈ Finset.range K, ilog (j + 1) x ≤ x / 2 := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    intro x hx
    have hR : (Rseq 1 : ℝ) = 2 ^ 64 := by norm_num [Rseq]
    have h66 : (2 : ℝ) ^ (66 : ℕ) ≤ x := by
      rw [hR] at hx
      have : (2 : ℝ) ^ (66 : ℕ) = 4 * 2 ^ 64 := by norm_num
      linarith
    obtain ⟨h1, h2⟩ := logb_sq_le h66
    rw [Finset.prod_range_one, show ilog (0 + 1) x = logb 2 x from rfl]
    nlinarith
  | succ K hK ih =>
    intro x hx
    have hRK : 2 ≤ Rseq K := le_trans (by norm_num) (two_pow_le_Rseq K)
    have hRs : (Rseq (K + 1) : ℝ) = (2 : ℝ) ^ (32 * Rseq K) := by
      rw [Rseq_succ hK, Nat.cast_pow, Nat.cast_ofNat]
    rw [hRs] at hx
    have hpow : (2 : ℝ) ^ (64 : ℕ) ≤ (2 : ℝ) ^ (32 * Rseq K) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hx66 : (2 : ℝ) ^ (66 : ℕ) ≤ x := by
      have : (2 : ℝ) ^ (66 : ℕ) = 4 * 2 ^ (64 : ℕ) := by norm_num
      linarith
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx66
    obtain ⟨h1, h2⟩ := logb_sq_le hx66
    have hs1 : 4 * (Rseq K : ℝ) ≤ logb 2 x := by
      have h4 : logb 2 (4 * (2 : ℝ) ^ (32 * Rseq K)) = 2 + ((32 * Rseq K : ℕ) : ℝ) := by
        rw [logb_mul (by norm_num) (by positivity), logb_two_pow,
          show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, logb_two_pow]
        norm_num
      have := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hx
      rw [h4] at this
      push_cast at this
      have : (2 : ℝ) ≤ Rseq K := by exact_mod_cast hRK
      linarith
    rw [Finset.prod_range_succ']
    have e : ∀ j ∈ Finset.range K, ilog (j + 1 + 1) x = ilog (j + 1) (logb 2 x) :=
      fun j _ => ilog_succ' (j + 1) x
    rw [Finset.prod_congr rfl e, show ilog (0 + 1) x = logb 2 x from rfl]
    have := mul_le_mul_of_nonneg_right (ih (logb 2 x) hs1) (by linarith : (0 : ℝ) ≤ logb 2 x)
    nlinarith

/-- `log₂^{(i)} z ≥ 64` for `i ≤ K` and `z ≥ R_K`. -/
theorem ilog_ge_sixtyfour {K : ℕ} (hK : 1 ≤ K) {z : ℝ} (hz : (Rseq K : ℝ) ≤ z) :
    ∀ i ≤ K, 64 ≤ ilog i z := by
  intro i hi
  have hbase : 64 ≤ ilog i (Rseq K) := by
    rcases (show K = 1 ∨ 2 ≤ K by omega) with rfl | hK2
    · have h1 : (Rseq 1 : ℝ) = 2 ^ 64 := by norm_num [Rseq]
      interval_cases i
      · rw [ilog_zero, h1]; norm_num
      · rw [ilog_succ, ilog_zero, h1, logb_two_pow]; norm_num
    · obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
      have := ilog_Rseq K' (by omega) i hi
      linarith
  have hm := (ilog_mono hz i fun i' hi' => ilog_Rseq_ge_one K hK i' (by omega)).1
  linarith

/-- The chain `log₂^{(K−m)} z ≥ 64 · 2^m`. -/
theorem ilog_chain {K : ℕ} {z : ℝ} (h64 : ∀ i ≤ K, 64 ≤ ilog i z) :
    ∀ m, m + 1 ≤ K → 64 * 2 ^ m ≤ ilog (K - m) z := by
  intro m hm
  induction m with
  | zero => simpa using h64 K le_rfl
  | succ m ih =>
    have ih := ih (by omega)
    have hpos : 0 < ilog (K - (m + 1)) z := by
      have := h64 (K - (m + 1)) (by omega); linarith
    have hrec : ilog (K - m) z = logb 2 (ilog (K - (m + 1)) z) := by
      rw [show K - m = (K - (m + 1)) + 1 by omega, ilog_succ]
    have e : ilog (K - (m + 1)) z = (2 : ℝ) ^ ilog (K - m) z := by
      rw [hrec, rpow_logb (by norm_num) (by norm_num) hpos]
    have h1m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have hb := forty_eight_mul_le_rpow (x := ilog (K - m) z) (by nlinarith)
    rw [e, pow_succ]
    nlinarith

theorem geom_half_le : ∀ n, ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j ≤ 2 - 2 * (1 / 2) ^ n
  | 0 => by norm_num
  | n + 1 => by
    rw [Finset.sum_range_succ, pow_succ]
    have := geom_half_le n
    linarith

/-- `∑_{j=1}^{K} 2 / log₂^{(j)} z ≤ 1/16` when `log₂^{(i)} z ≥ 64` for `i ≤ K`. -/
theorem sum_two_div_ilog_le {K : ℕ} {z : ℝ} (h64 : ∀ i ≤ K, 64 ≤ ilog i z) :
    ∑ j ∈ Finset.range K, 2 / ilog (j + 1) z ≤ 1 / 16 := by
  have hterm : ∀ j ∈ Finset.range K,
      2 / ilog (j + 1) z ≤ (1 / 32) * (1 / 2 : ℝ) ^ (K - 1 - j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hc := ilog_chain h64 (K - 1 - j) (by omega)
    rw [show K - (K - 1 - j) = j + 1 by omega] at hc
    calc 2 / ilog (j + 1) z ≤ 2 / (64 * 2 ^ (K - 1 - j)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hc
      _ = (1 / 32) * (1 / 2 : ℝ) ^ (K - 1 - j) := by
          rw [one_div_pow]; field_simp; ring
  calc ∑ j ∈ Finset.range K, 2 / ilog (j + 1) z
      ≤ ∑ j ∈ Finset.range K, (1 / 32) * (1 / 2 : ℝ) ^ (K - 1 - j) := Finset.sum_le_sum hterm
    _ = (1 / 32) * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j := by
        rw [← Finset.mul_sum, Finset.sum_range_reflect (fun j => (1 / 2 : ℝ) ^ j) K]
    _ ≤ 1 / 16 := by
        have := geom_half_le K
        have : (0 : ℝ) ≤ 2 * (1 / 2) ^ K := by positivity
        linarith

/-- `∏ (uⱼ − 2) ≥ (1/2) ∏ uⱼ` for `uⱼ = log₂^{(j)} z`, `1 ≤ j ≤ K`. -/
theorem half_prod_le_prod_sub_two {K : ℕ} {z : ℝ} (h64 : ∀ i ≤ K, 64 ≤ ilog i z) :
    (1 / 2) * ∏ j ∈ Finset.range K, ilog (j + 1) z ≤
      ∏ j ∈ Finset.range K, (ilog (j + 1) z - 2) := by
  have hu : ∀ j ∈ Finset.range K, 0 < ilog (j + 1) z := fun j hj => by
    have := h64 (j + 1) (by simp at hj; omega); linarith
  have e : ∏ j ∈ Finset.range K, (ilog (j + 1) z - 2) =
      (∏ j ∈ Finset.range K, ilog (j + 1) z) * ∏ j ∈ Finset.range K, (1 - 2 / ilog (j + 1) z) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne := (hu j hj).ne'
    field_simp
  obtain ⟨hW, -⟩ := one_sub_sum_le_prod (fun j => 1 - 2 / ilog (j + 1) z) K fun j hj => by
    have := h64 (j + 1) (by omega)
    have h2 : 0 ≤ 2 / ilog (j + 1) z := div_nonneg (by norm_num) (by linarith)
    have h3 : 2 / ilog (j + 1) z ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    show 0 ≤ 1 - 2 / ilog (j + 1) z ∧ 1 - 2 / ilog (j + 1) z ≤ 1
    constructor <;> linarith
  have hs := sum_two_div_ilog_le h64
  simp only [sub_sub_cancel] at hW
  have hP : 0 ≤ ∏ j ∈ Finset.range K, ilog (j + 1) z :=
    Finset.prod_nonneg fun j hj => (hu j hj).le
  rw [e]
  have : (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.range K, (1 - 2 / ilog (j + 1) z) := by linarith
  nlinarith

/-- `log₂^{(i)}(z/4) ≥ log₂^{(i)}(z) − 2` for `1 ≤ i ≤ K` when `log₂^{(i)} z ≥ 64` for `i ≤ K`. -/
theorem ilog_quarter {K : ℕ} {z : ℝ} (hz : 0 < z) (h64 : ∀ i ≤ K, 64 ≤ ilog i z) :
    ∀ i, 1 ≤ i → i ≤ K → ilog i z - 2 ≤ ilog i (z / 4) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro _
    have h4 : logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, logb_two_pow]; norm_num
    rw [ilog_succ, ilog_zero, ilog_succ, ilog_zero, logb_div hz.ne' (by norm_num), h4]
  | succ i hi ih =>
    intro hiK
    have ih := ih (by omega)
    have hu := h64 i (by omega)
    have h := logb_ge_logb_sub_one (x := ilog i (z / 4)) (u := ilog i z) (by linarith) (by linarith)
    rw [ilog_succ, ilog_succ]
    linarith

/-- **(e)** `δ_M(r) ≥ c_K ∏_{j=1}^{K} log₂^{(j)} r` for `r ≥ 4 R_K`, from Theorem 1.2 (3) for
`Δ_M(t) = 2t − M(t)` (for `t ≥ R_K`) and `M(t) ≤ 2t`. -/
theorem deltaM_superlog (hmono : Monotone M) (hM2 : ∀ t, M t ≤ 2 * t) {K : ℕ} (hK : 1 ≤ K)
    (hsl : ∀ t : ℕ, Rseq K ≤ t →
      cK K * ∏ j ∈ Finset.range K, ilog (j + 1) (t : ℝ) ≤ ((2 * t - M t : ℕ) : ℝ))
    {r : ℕ} (hr : 4 * Rseq K ≤ r) :
    cK K * ∏ j ∈ Finset.range K, ilog (j + 1) (r : ℝ) ≤ deltaM M r := by
  set c := cK K * ∏ j ∈ Finset.range K, ilog (j + 1) (r : ℝ) with hc
  have hcK : 0 < cK K := cK_pos K
  have hcK1 : cK K ≤ 1 := by
    unfold cK
    rw [div_div, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ 48 ^ (K - 1) := one_le_pow₀ (by norm_num)
    linarith
  have hrR : 4 * (Rseq K : ℝ) ≤ r := by exact_mod_cast hr
  have hR64 : (2 : ℝ) ^ 64 ≤ Rseq K := by exact_mod_cast two_pow_le_Rseq K
  have hRpos : (0 : ℝ) < Rseq K := lt_of_lt_of_le (by positivity) hR64
  have hr0 : (0 : ℝ) < r := by linarith
  have h64r : ∀ i ≤ K, 64 ≤ ilog i (r : ℝ) := ilog_ge_sixtyfour hK (by linarith)
  have h64q : ∀ i ≤ K, 64 ≤ ilog i ((r : ℝ) / 4) := ilog_ge_sixtyfour hK (by linarith)
  have hPu0 : 0 ≤ ∏ j ∈ Finset.range K, ilog (j + 1) (r : ℝ) :=
    Finset.prod_nonneg fun j hj => by
      have := h64r (j + 1) (by simp at hj; omega); linarith
  -- `c ≤ r/2`
  have hc2 : c ≤ (r : ℝ) / 2 := by
    have hP := prod_ilog_le K hK r hrR
    have := mul_le_mul_of_nonneg_right hcK1 hPu0
    linarith
  -- `c ≤ 2 c_K ∏ log₂^{(j)}(r/4)`
  have hv : c ≤ 2 * (cK K * ∏ j ∈ Finset.range K, ilog (j + 1) ((r : ℝ) / 4)) := by
    have h1 := half_prod_le_prod_sub_two h64r
    have h2 : ∏ j ∈ Finset.range K, (ilog (j + 1) (r : ℝ) - 2) ≤
        ∏ j ∈ Finset.range K, ilog (j + 1) ((r : ℝ) / 4) := by
      refine Finset.prod_le_prod₀ (fun j hj => ?_) (fun j hj => ?_)
      · have := h64r (j + 1) (by simp at hj; omega); linarith
      · exact ilog_quarter hr0 h64r (j + 1) (by omega) (by simp at hj; omega)
    have := mul_le_mul_of_nonneg_left (h1.trans h2) hcK.le
    rw [hc]; nlinarith
  -- monotonicity: `∏ log₂^{(j)}(r/4) ≤ ∏ log₂^{(j)} t` for `t ≥ r/4`
  have hmonoP : ∀ t : ℝ, (r : ℝ) / 4 ≤ t →
      ∏ j ∈ Finset.range K, ilog (j + 1) ((r : ℝ) / 4) ≤ ∏ j ∈ Finset.range K, ilog (j + 1) t := by
    intro t ht
    refine Finset.prod_le_prod₀ (fun j hj => ?_) (fun j hj => ?_)
    · have := h64q (j + 1) (by simp at hj; omega); linarith
    · refine (ilog_mono ht (j + 1) fun i hi => ?_).1
      have := h64q i (by simp at hj; omega); linarith
  -- the pointwise bound, assuming `x ≤ y`
  have H : ∀ x y, x ≤ y → x + y ≤ r →
      ((min r (M x) + min r (M y) : ℕ) : ℝ) + c ≤ 2 * r := by
    intro x y hxy hsum
    have hyr : M y ≤ M (r - x) := hmono (by omega)
    rcases Nat.lt_or_ge r (4 * x) with h4 | h4
    · -- `x > r/4`: Theorem 1.2 (3) at `x` and at `r − x`
      have hxR : Rseq K ≤ x := by omega
      have hyR : Rseq K ≤ r - x := by omega
      have hx := hsl x hxR
      have hy := hsl (r - x) hyR
      have hxq : (r : ℝ) / 4 ≤ (x : ℝ) := by
        have : (r : ℝ) < 4 * x := by exact_mod_cast h4
        linarith
      have hyq : (r : ℝ) / 4 ≤ ((r - x : ℕ) : ℝ) := by
        have : r < 4 * (r - x) := by omega
        have : (r : ℝ) < 4 * ((r - x : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have px := mul_le_mul_of_nonneg_left (hmonoP x hxq) hcK.le
      have py := mul_le_mul_of_nonneg_left (hmonoP _ hyq) hcK.le
      have hnat : min r (M x) + min r (M y) + (2 * x - M x) + (2 * (r - x) - M (r - x)) ≤ 2 * r := by
        have := hM2 x; have := hM2 (r - x)
        have := min_le_right r (M x); have := min_le_right r (M y)
        omega
      have hcast : ((min r (M x) + min r (M y) : ℕ) : ℝ) + ((2 * x - M x : ℕ) : ℝ) +
          ((2 * (r - x) - M (r - x) : ℕ) : ℝ) ≤ 2 * r := by exact_mod_cast hnat
      linarith
    · -- `x ≤ r/4`: the sum is at most `2x + r ≤ 2r − r/2`
      have hs : min r (M x) + min r (M y) ≤ 2 * x + r := by
        have := hM2 x
        have := min_le_right r (M x); have := min_le_left r (M y)
        omega
      have hs' : ((min r (M x) + min r (M y) : ℕ) : ℝ) ≤ 2 * x + r := by exact_mod_cast hs
      have hx4 : 4 * (x : ℝ) ≤ r := by exact_mod_cast h4
      linarith
  have hceil : ⌈c⌉₊ ≤ deltaM M r := by
    rw [le_deltaM_iff]
    intro x y hxy
    have h1 : ((min r (M x) + min r (M y) : ℕ) : ℝ) + c ≤ 2 * r := by
      rcases le_total x y with h | h
      · exact H x y h hxy
      · have := H y x h (by omega)
        rw [add_comm (min r (M y))] at this
        exact this
    have hle : min r (M x) + min r (M y) ≤ 2 * r := by
      have := min_le_left r (M x); have := min_le_left r (M y); omega
    have h2 : ⌈c⌉₊ ≤ 2 * r - (min r (M x) + min r (M y)) := by
      rw [Nat.ceil_le, Nat.cast_sub hle]
      push_cast at h1 ⊢
      linarith
    omega
  exact Nat.ceil_le.mp hceil

end PaperIII

end
