import PaperVIII.Partition39
import PaperVIII.Roots1

/-!
# Paper VIII, Theorem 1.2 (1): roots of `f_{2A}(α) = 1/4`

With `x = 2^{−α}` and `t_eff(α) = (5 − x − 6x²)/5` (`teff`),
`f_{2A}(α) = (1 − x² − t_eff(α))^{1/α} + (1 − x² + t_eff(α))^{1/α}` (`f2A`). The two bases are `x(1 + x)/5` and
`(10 − x − 11x²)/5` (`f2A_eq`).

* `f2A_bases_pos` — both bases are positive for every `α > log₂(6/5)`.
* `f2A_lt_quarter`, `quarter_lt_f2A` — `f_{2A}(α) < 1/4` for `log₂(6/5) < α ≤ 3/8`, and `f_{2A}(α) > 1/4` for
  `39/100 ≤ α < 1/2`.
* `f2A_root` — `f_{2A}(α) = 1/4` has a root in `(3/8, 39/100)` (intermediate value theorem), and every root in
  `(log₂(6/5), 1/2)` lies in `(3/8, 39/100)` (`f2A_root_bounds`). Uniqueness is not proved; the bound does not
  need it.
* `thm12_1`, `thm12_1_anyField`, `thm12_1_sliceRank` — **the existence claim of Theorem 1.2 (1)**: for every root
  `α_{2A}` of `f_{2A}(α) = 1/4` in `(log₂(6/5), 1/2)` and every `0 < α < α_{2A}`,
  `M(r), SR_F(T) ≤ 2r − (1/2) r^α`.
-/

open PaperIII

namespace PaperVIII

variable {K : Type*} [Field K]

/-- `t_eff(α) = (5 − x − 6x²)/5` with `x = 2^{−α}`. -/
noncomputable def teff (α : ℝ) : ℝ := (5 - (2 : ℝ) ^ (-α) - 6 * ((2 : ℝ) ^ (-α)) ^ 2) / 5

/-- `f_{2A}(α) = (1 − x² − t_eff(α))^{1/α} + (1 − x² + t_eff(α))^{1/α}` with `x = 2^{−α}`. -/
noncomputable def f2A (α : ℝ) : ℝ :=
  (1 - ((2 : ℝ) ^ (-α)) ^ 2 - teff α) ^ (1 / α) + (1 - ((2 : ℝ) ^ (-α)) ^ 2 + teff α) ^ (1 / α)

/-- `2^{−α} = (1/2)^α`. -/
theorem two_rpow_neg_eq (α : ℝ) : (2 : ℝ) ^ (-α) = (1 / 2 : ℝ) ^ α := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), one_div]

/-- The bases of `f_{2A}`, with `x = (1/2)^α`: `1 − x² − t_eff = x(1 + x)/5` and
`1 − x² + t_eff = (10 − x − 11x²)/5`. -/
theorem f2A_eq (α : ℝ) : f2A α =
    ((1 / 2 : ℝ) ^ α * (1 + (1 / 2 : ℝ) ^ α) / 5) ^ (1 / α) +
      ((10 - (1 / 2 : ℝ) ^ α - 11 * ((1 / 2 : ℝ) ^ α) ^ 2) / 5) ^ (1 / α) := by
  have e1 : 1 - ((2 : ℝ) ^ (-α)) ^ 2 - teff α = (2 : ℝ) ^ (-α) * (1 + (2 : ℝ) ^ (-α)) / 5 := by
    unfold teff; ring
  have e2 : 1 - ((2 : ℝ) ^ (-α)) ^ 2 + teff α = (10 - (2 : ℝ) ^ (-α) - 11 * ((2 : ℝ) ^ (-α)) ^ 2) / 5 := by
    unfold teff; ring
  unfold f2A
  rw [e1, e2, two_rpow_neg_eq]

/-- `x^{39/100} ≤ M` from `x^39 ≤ M^100`. -/
theorem rpow39_le {x M : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M) (h : x ^ 39 ≤ M ^ 100) : x ^ (39 / 100 : ℝ) ≤ M := by
  rw [e39]; exact rpow_natdiv_le hx hM (by norm_num) h

/-- `L ≤ x^{100/39}` from `L^39 ≤ x^100`. -/
theorem le_rpow10039 {x L : ℝ} (hx : 0 ≤ x) (hL : 0 ≤ L) (h : L ^ 39 ≤ x ^ 100) :
    L ≤ x ^ (1 / (39 / 100) : ℝ) := by
  rw [e10039]; exact le_rpow_natdiv hx hL (by norm_num) h

/-- `x = 2^{−α} < 5/6` for `α > log₂(6/5)`. -/
theorem two_rpow_neg_lt_56 {α : ℝ} (h : Real.logb 2 (6 / 5) < α) : (1 / 2 : ℝ) ^ α < 5 / 6 := by
  have h1 : (2 : ℝ) ^ (Real.logb 2 (6 / 5)) = 6 / 5 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have h2 : (6 / 5 : ℝ) < (2 : ℝ) ^ α := by
    rw [← h1]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h
  have h3 : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  rw [← two_rpow_neg_eq, Real.rpow_neg (by norm_num)]
  have h4 : ((2 : ℝ) ^ α)⁻¹ < (6 / 5 : ℝ)⁻¹ := (inv_lt_inv₀ h3 (by norm_num)).mpr h2
  calc ((2 : ℝ) ^ α)⁻¹ < (6 / 5 : ℝ)⁻¹ := h4
    _ = 5 / 6 := by norm_num

/-- `0 < log₂(6/5)`. -/
theorem logb_65_pos : 0 < Real.logb 2 (6 / 5) := Real.logb_pos (by norm_num) (by norm_num)

/-- `log₂(6/5) < 3/8`. -/
theorem logb_65_lt_38 : Real.logb 2 (6 / 5) < 3 / 8 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  have h : (129 / 100 : ℝ) ≤ (2 : ℝ) ^ (3 / 8 : ℝ) := le_rpow38 (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- **Both bases of `f_{2A}` are positive** for `α > log₂(6/5)`. -/
theorem f2A_bases_pos {α : ℝ} (h : Real.logb 2 (6 / 5) < α) :
    0 < 1 - ((2 : ℝ) ^ (-α)) ^ 2 - teff α ∧ 0 < 1 - ((2 : ℝ) ^ (-α)) ^ 2 + teff α := by
  have hx56 := two_rpow_neg_lt_56 h
  have hx0 : 0 < (1 / 2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  unfold teff
  rw [two_rpow_neg_eq]
  constructor
  · nlinarith [mul_pos hx0 hx0]
  · nlinarith [mul_pos (by linarith : (0 : ℝ) < 5 / 6 - (1 / 2 : ℝ) ^ α)
      (by linarith : (0 : ℝ) < 5 / 6 + (1 / 2 : ℝ) ^ α)]

/-- `f_{2A}(α) < 1/4` for `log₂(6/5) < α ≤ 3/8`. -/
theorem f2A_lt_quarter {α : ℝ} (hlo : Real.logb 2 (6 / 5) < α) (hhi : α ≤ 3 / 8) : f2A α < 1 / 4 := by
  have hα : 0 < α := lt_trans logb_65_pos hlo
  have hx56 := two_rpow_neg_lt_56 hlo
  have hxlo : (7711 / 10000 : ℝ) ≤ (1 / 2 : ℝ) ^ α := by
    have h1 : (1 / 2 : ℝ) ^ (3 / 8 : ℝ) ≤ (1 / 2 : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hhi
    have h2 : (7711 / 10000 : ℝ) ≤ (1 / 2 : ℝ) ^ (3 / 8 : ℝ) := le_rpow38 (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hexp : 1 / (3 / 8 : ℝ) ≤ 1 / α := one_div_le_one_div_of_le hα hhi
  rw [f2A_eq]
  set x := (1 / 2 : ℝ) ^ α with hxdef
  have b1pos : 0 < x * (1 + x) / 5 := by nlinarith
  have b1le : x * (1 + x) / 5 ≤ 11 / 36 := by
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 5 / 6 - x) (by linarith : (0 : ℝ) < x + 11 / 6)]
  have b2pos : 0 < (10 - x - 11 * x ^ 2) / 5 := by
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 5 / 6 - x) (by linarith : (0 : ℝ) < 5 / 6 + x)]
  have b2le : (10 - x - 11 * x ^ 2) / 5 ≤ 5377 / 10000 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x - 7711 / 10000)
      (by linarith : (0 : ℝ) ≤ 11 * x + 11 * (7711 / 10000) + 1)]
  have t1 : (x * (1 + x) / 5) ^ (1 / α) ≤ 425 / 10000 :=
    calc (x * (1 + x) / 5) ^ (1 / α) ≤ (x * (1 + x) / 5) ^ (1 / (3 / 8) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge b1pos (by linarith) hexp
      _ ≤ (11 / 36 : ℝ) ^ (1 / (3 / 8) : ℝ) := Real.rpow_le_rpow b1pos.le b1le (by norm_num)
      _ ≤ 425 / 10000 := rpow83_le (by norm_num) (by norm_num) (by norm_num)
  have t2 : ((10 - x - 11 * x ^ 2) / 5) ^ (1 / α) ≤ 192 / 1000 :=
    calc ((10 - x - 11 * x ^ 2) / 5) ^ (1 / α) ≤ ((10 - x - 11 * x ^ 2) / 5) ^ (1 / (3 / 8) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge b2pos (by linarith) hexp
      _ ≤ (5377 / 10000 : ℝ) ^ (1 / (3 / 8) : ℝ) := Real.rpow_le_rpow b2pos.le b2le (by norm_num)
      _ ≤ 192 / 1000 := rpow83_le (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- `f_{2A}(α) > 1/4` for `39/100 ≤ α < 1/2`. -/
theorem quarter_lt_f2A {α : ℝ} (hlo : 39 / 100 ≤ α) (hhi : α < 1 / 2) : 1 / 4 < f2A α := by
  have hα : 0 < α := by linarith
  have hxhi : (1 / 2 : ℝ) ^ α ≤ 7632 / 10000 := by
    have h1 : (1 / 2 : ℝ) ^ α ≤ (1 / 2 : ℝ) ^ (39 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hlo
    have h2 : (1 / 2 : ℝ) ^ (39 / 100 : ℝ) ≤ 7632 / 10000 := rpow39_le (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hxlo : (7071 / 10000 : ℝ) ≤ (1 / 2 : ℝ) ^ α := by
    have h1 : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hhi.le
    have h2 : (7071 / 10000 : ℝ) ≤ (1 / 2 : ℝ) ^ (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) :=
      le_rpow_natdiv (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have e : (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
    rw [e] at h2
    linarith
  have hexp : 1 / α ≤ 1 / (39 / 100 : ℝ) := one_div_le_one_div_of_le (by norm_num) hlo
  rw [f2A_eq]
  set x := (1 / 2 : ℝ) ^ α with hxdef
  have b1pos : 0 < x * (1 + x) / 5 := by nlinarith
  have b1ge : 2414 / 10000 ≤ x * (1 + x) / 5 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x - 7071 / 10000)
      (by linarith : (0 : ℝ) ≤ x + 1 + 7071 / 10000)]
  have b1le1 : x * (1 + x) / 5 ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 7632 / 10000 - x) (by linarith : (0 : ℝ) ≤ x)]
  have b2ge : 5659 / 10000 ≤ (10 - x - 11 * x ^ 2) / 5 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 7632 / 10000 - x)
      (by linarith : (0 : ℝ) ≤ 11 * x + 11 * (7632 / 10000) + 1)]
  have b2le1 : (10 - x - 11 * x ^ 2) / 5 ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x - 7071 / 10000) (by linarith : (0 : ℝ) ≤ x + 7071 / 10000)]
  have b2pos : 0 < (10 - x - 11 * x ^ 2) / 5 := by linarith
  have t1 : 26 / 1000 ≤ (x * (1 + x) / 5) ^ (1 / α) :=
    calc (26 / 1000 : ℝ) ≤ (2414 / 10000 : ℝ) ^ (1 / (39 / 100) : ℝ) :=
          le_rpow10039 (by norm_num) (by norm_num) (by norm_num)
      _ ≤ (x * (1 + x) / 5) ^ (1 / (39 / 100) : ℝ) := Real.rpow_le_rpow (by norm_num) b1ge (by norm_num)
      _ ≤ (x * (1 + x) / 5) ^ (1 / α) := Real.rpow_le_rpow_of_exponent_ge b1pos b1le1 hexp
  have t2 : 232 / 1000 ≤ ((10 - x - 11 * x ^ 2) / 5) ^ (1 / α) :=
    calc (232 / 1000 : ℝ) ≤ (5659 / 10000 : ℝ) ^ (1 / (39 / 100) : ℝ) :=
          le_rpow10039 (by norm_num) (by norm_num) (by norm_num)
      _ ≤ ((10 - x - 11 * x ^ 2) / 5) ^ (1 / (39 / 100) : ℝ) := Real.rpow_le_rpow (by norm_num) b2ge (by norm_num)
      _ ≤ ((10 - x - 11 * x ^ 2) / 5) ^ (1 / α) := Real.rpow_le_rpow_of_exponent_ge b2pos b2le1 hexp
  linarith

/-- `f_{2A}` is continuous on `[3/8, 39/100]`. -/
theorem f2A_continuousOn : ContinuousOn f2A (Set.Icc (3 / 8 : ℝ) (39 / 100)) := by
  have e : Set.EqOn f2A (fun α : ℝ => ((1 / 2 : ℝ) ^ α * (1 + (1 / 2 : ℝ) ^ α) / 5) ^ (1 / α) +
      ((10 - (1 / 2 : ℝ) ^ α - 11 * ((1 / 2 : ℝ) ^ α) ^ 2) / 5) ^ (1 / α)) (Set.Icc (3 / 8 : ℝ) (39 / 100)) :=
    fun α _ => f2A_eq α
  refine ContinuousOn.congr ?_ e
  have hpos : ∀ α ∈ Set.Icc (3 / 8 : ℝ) (39 / 100), 0 < α := fun α hα => by
    simp only [Set.mem_Icc] at hα
    linarith
  have hy : ContinuousOn (fun α : ℝ => (1 / 2 : ℝ) ^ α) (Set.Icc (3 / 8 : ℝ) (39 / 100)) :=
    (continuous_const.rpow continuous_id (fun _ => Or.inl (by norm_num))).continuousOn
  have hinv : ContinuousOn (fun α : ℝ => 1 / α) (Set.Icc (3 / 8 : ℝ) (39 / 100)) :=
    continuousOn_const.div continuousOn_id (fun α hα => (hpos α hα).ne')
  have t1 : ContinuousOn (fun α : ℝ => ((1 / 2 : ℝ) ^ α * (1 + (1 / 2 : ℝ) ^ α) / 5) ^ (1 / α))
      (Set.Icc (3 / 8 : ℝ) (39 / 100)) :=
    ((hy.mul (continuousOn_const.add hy)).div_const 5).rpow hinv
      (fun α hα => Or.inr (one_div_pos.mpr (hpos α hα)))
  have t2 : ContinuousOn (fun α : ℝ => ((10 - (1 / 2 : ℝ) ^ α - 11 * ((1 / 2 : ℝ) ^ α) ^ 2) / 5) ^ (1 / α))
      (Set.Icc (3 / 8 : ℝ) (39 / 100)) :=
    (((continuousOn_const.sub hy).sub (continuousOn_const.mul (hy.pow 2))).div_const 5).rpow hinv
      (fun α hα => Or.inr (one_div_pos.mpr (hpos α hα)))
  exact t1.add t2

/-- Every root of `f_{2A}(α) = 1/4` in `(log₂(6/5), 1/2)` lies in `(3/8, 39/100)`. -/
theorem f2A_root_bounds {α : ℝ} (hlo : Real.logb 2 (6 / 5) < α) (hhi : α < 1 / 2) (h : f2A α = 1 / 4) :
    3 / 8 < α ∧ α < 39 / 100 := by
  constructor
  · by_contra h'
    have := f2A_lt_quarter hlo (not_lt.mp h')
    linarith
  · by_contra h'
    have := quarter_lt_f2A (not_lt.mp h') hhi
    linarith

/-- **`f_{2A}(α) = 1/4` has a root in `(3/8, 39/100)`.** -/
theorem f2A_root : ∃ α : ℝ, 3 / 8 < α ∧ α < 39 / 100 ∧ f2A α = 1 / 4 := by
  have h38 : f2A (3 / 8) < 1 / 4 := f2A_lt_quarter logb_65_lt_38 le_rfl
  have h39 : 1 / 4 < f2A (39 / 100) := quarter_lt_f2A le_rfl (by norm_num)
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc (by norm_num : (3 / 8 : ℝ) ≤ 39 / 100) f2A_continuousOn
    ⟨h38.le, h39.le⟩
  have hlo : Real.logb 2 (6 / 5) < c := lt_of_lt_of_le logb_65_lt_38 hc.1
  have hhi : c < 1 / 2 := by linarith [hc.2]
  obtain ⟨h1, h2⟩ := f2A_root_bounds hlo hhi hfc
  exact ⟨c, h1, h2, hfc⟩

/-- **The existence claim of Theorem 1.2 (1)** over an infinite field: for every root `α_{2A}` of
`f_{2A}(α) = 1/4` in `(log₂(6/5), 1/2)` and every `0 < α < α_{2A}`, `ncrk X ≤ 2r − (1/2) r^α` (`r = crk X`). -/
theorem thm12_1 [Infinite K] {α₂A α : ℝ} (hlo : Real.logb 2 (6 / 5) < α₂A) (hhi : α₂A < 1 / 2)
    (hroot : f2A α₂A = 1 / 4) (hα0 : 0 < α) (hα : α < α₂A) {p q : Type} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (X : Submodule K (Matrix p q K)) :
    (ncrk X : ℝ) + 1 / 2 * (crk X : ℝ) ^ α ≤ 2 * crk X :=
  defect_le39 hα0 (by linarith [(f2A_root_bounds hlo hhi hroot).2]) X

/-- **The existence claim of Theorem 1.2 (1)** over every field `F`, with `r = crk(L_{F̄})`. -/
theorem thm12_1_anyField (F : Type*) [Field F] {α₂A α : ℝ} (hlo : Real.logb 2 (6 / 5) < α₂A)
    (hhi : α₂A < 1 / 2) (hroot : f2A α₂A = 1 / 4) (hα0 : 0 < α) (hα : α < α₂A) {p q : Type} [Fintype p]
    [Fintype q] [DecidableEq p] [DecidableEq q] (L : Submodule F (Matrix p q F)) :
    (ncrk L : ℝ) + 1 / 2 * (crk (bc (AlgebraicClosure F) L) : ℝ) ^ α ≤ 2 * crk (bc (AlgebraicClosure F) L) :=
  defect_le39_anyField F hα0 (by linarith [(f2A_root_bounds hlo hhi hroot).2]) L

/-- **The existence claim of Theorem 1.2 (1) for slice rank** over every field `F`, with
`r = max_{x ∈ F̄^a} rank M(x)`. -/
theorem thm12_1_sliceRank (F : Type*) [Field F] {α₂A α : ℝ} (hlo : Real.logb 2 (6 / 5) < α₂A)
    (hhi : α₂A < 1 / 2) (hroot : f2A α₂A = 1 / 4) (hα0 : 0 < α) (hα : α < α₂A) {a b c : Type} [Fintype a]
    [Fintype b] [Fintype c] [DecidableEq b] [DecidableEq c] (T : a → b → c → F) :
    (sliceRank T : ℝ) + 1 / 2 * (genRank (AlgebraicClosure F) T : ℝ) ^ α ≤
      2 * genRank (AlgebraicClosure F) T :=
  sliceRank_le39 F hα0 (by linarith [(f2A_root_bounds hlo hhi hroot).2]) T

end PaperVIII
