module

public import PaperVIII.Thr38
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.Jensen

/-!
# Paper VIII, Theorem 1.2 (2): the threshold conditions at `α = 39/100`

* `thr39` — for every `0 < u ≤ 0.00313`, with `γ = 1 − ((1 − u)/2)^α`, `β = (1 − 3u)/4`, `η = γ^{1/α}`: the first
  three conditions of (8) (`u < 1/8`, `(3/2) η ≤ β − u`, `2(β − η/2)^α > 1`), `γ ≤ 0.2379`,
  `h₀ = 5β^α + (β − u)^α ≥ 3.4783`, `A ≤ 0.4191`, `B ≤ 0.4198` and `β ≥ 0.2476`.
* `v_lt_39`, `w_lt_39` — `x^α < 0.4191 ⇒ x < 0.1076` and `x^α < 0.5718 ⇒ x < 0.2386`.
* `contra39` — the contradiction of item 4 of the proof: with `X = (B + t) u`, the inequality
  `2v^α + 5((w − X)/2)^α + ((w − 3X)/2)^α < 2A + 4B + 2t` is impossible for `v < 0.1076`, `w < 0.2386`,
  `v + w > β ≥ 0.2476`, `t ≤ 0.152`, `A ≤ 0.4191`, `B ≤ 0.4198`, `u ≤ 0.00313`. The left side is at least
  `φ(v) = 2v^α + 5((β₀ − X₀ − v)/2)^α + ((β₀ − 3X₀ − v)/2)^α` (`β₀ = 0.2476`, `X₀ = 0.0018`), which is concave in
  `v`, and `φ ≥ 2.925` at both ends of `[0.0090, 0.1076]`, while the right side is at most `2.8214` (display (12)).
* `u_le_39` — `u = c r^{−61/100} ≤ 0.00313` for `c ≤ 1/2` and `r > 4096`.
-/

@[expose] public section

namespace PaperVIII

theorem e39 : (39 / 100 : ℝ) = ((39 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) := by norm_num

theorem e10039 : (1 / (39 / 100) : ℝ) = ((100 : ℕ) : ℝ) / ((39 : ℕ) : ℝ) := by norm_num

/-- `L ≤ x^{39/100}` from `L^100 ≤ x^39`. -/
theorem le_rpow39 {x L : ℝ} (hx : 0 ≤ x) (hL : 0 ≤ L) (h : L ^ 100 ≤ x ^ 39) : L ≤ x ^ (39 / 100 : ℝ) := by
  rw [e39]; exact le_rpow_natdiv hx hL (by norm_num) h

/-- `x^{100/39} ≤ M` from `x^100 ≤ M^39`. -/
theorem rpow10039_le {x M : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M) (h : x ^ 100 ≤ M ^ 39) :
    x ^ (1 / (39 / 100) : ℝ) ≤ M := by
  rw [e10039]; exact rpow_natdiv_le hx hM (by norm_num) h

/-- **The thresholds at `α = 39/100`** for every `0 < u ≤ 0.00313` (see the module docstring). -/
theorem thr39 {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 313 / 100000) :
    u < 1 / 8 ∧
    3 / 2 * (1 - ((1 - u) / 2) ^ (39 / 100 : ℝ)) ^ (1 / (39 / 100) : ℝ) ≤ (1 / 4 - 3 / 4 * u) - u ∧
    1 < 2 * ((1 / 4 - 3 / 4 * u) - (1 - ((1 - u) / 2) ^ (39 / 100 : ℝ)) ^ (1 / (39 / 100) : ℝ) / 2) ^
      (39 / 100 : ℝ) ∧
    1 - ((1 - u) / 2) ^ (39 / 100 : ℝ) ≤ 2379 / 10000 ∧
    34783 / 10000 ≤ 5 * (1 / 4 - 3 / 4 * u) ^ (39 / 100 : ℝ) + ((1 / 4 - 3 / 4 * u) - u) ^ (39 / 100 : ℝ) ∧
    1 - ((1 - 2 * u) / 4) ^ (39 / 100 : ℝ) ≤ 4191 / 10000 ∧
    1 - ((1 - 3 * u) / 4) ^ (39 / 100 : ℝ) ≤ 4198 / 10000 ∧
    2476 / 10000 ≤ (1 - 3 * u) / 4 := by
  have hx1 : (0 : ℝ) ≤ (1 - u) / 2 := by linarith
  have hy : 7621 / 10000 ≤ ((1 - u) / 2) ^ (39 / 100 : ℝ) := by
    refine le_rpow39 hx1 (by norm_num) ?_
    calc (7621 / 10000 : ℝ) ^ 100 ≤ (498435 / 1000000) ^ 39 := by norm_num
      _ ≤ ((1 - u) / 2) ^ 39 := pow_le_pow_left₀ (by norm_num) (by linarith) 39
  have hy1 : ((1 - u) / 2) ^ (39 / 100 : ℝ) ≤ 1 := Real.rpow_le_one hx1 (by linarith) (by norm_num)
  have hγ0 : 0 ≤ 1 - ((1 - u) / 2) ^ (39 / 100 : ℝ) := by linarith
  have hη : (1 - ((1 - u) / 2) ^ (39 / 100 : ℝ)) ^ (1 / (39 / 100) : ℝ) ≤ 252 / 10000 := by
    refine rpow10039_le hγ0 (by norm_num) ?_
    calc (1 - ((1 - u) / 2) ^ (39 / 100 : ℝ)) ^ 100 ≤ (2379 / 10000) ^ 100 :=
          pow_le_pow_left₀ hγ0 (by linarith) 100
      _ ≤ (252 / 10000) ^ 39 := by norm_num
  have hη0 : 0 ≤ (1 - ((1 - u) / 2) ^ (39 / 100 : ℝ)) ^ (1 / (39 / 100) : ℝ) := Real.rpow_nonneg hγ0 _
  have hβ : 5802 / 10000 ≤ (1 / 4 - 3 / 4 * u) ^ (39 / 100 : ℝ) := by
    refine le_rpow39 (by linarith) (by norm_num) ?_
    calc (5802 / 10000 : ℝ) ^ 100 ≤ (2476525 / 10000000) ^ 39 := by norm_num
      _ ≤ (1 / 4 - 3 / 4 * u) ^ 39 := pow_le_pow_left₀ (by norm_num) (by linarith) 39
  have hβu : 5773 / 10000 ≤ ((1 / 4 - 3 / 4 * u) - u) ^ (39 / 100 : ℝ) := by
    refine le_rpow39 (by linarith) (by norm_num) ?_
    calc (5773 / 10000 : ℝ) ^ 100 ≤ (2445225 / 10000000) ^ 39 := by norm_num
      _ ≤ ((1 / 4 - 3 / 4 * u) - u) ^ 39 := pow_le_pow_left₀ (by norm_num) (by linarith) 39
  have hxA : 5809 / 10000 ≤ ((1 - 2 * u) / 4) ^ (39 / 100 : ℝ) := by
    refine le_rpow39 (by linarith) (by norm_num) ?_
    calc (5809 / 10000 : ℝ) ^ 100 ≤ (248435 / 1000000) ^ 39 := by norm_num
      _ ≤ ((1 - 2 * u) / 4) ^ 39 := pow_le_pow_left₀ (by norm_num) (by linarith) 39
  have hxB : 5802 / 10000 ≤ ((1 - 3 * u) / 4) ^ (39 / 100 : ℝ) := by
    have e : (1 - 3 * u) / 4 = 1 / 4 - 3 / 4 * u := by ring
    rw [e]; exact hβ
  refine ⟨by linarith, by linarith, ?_, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have h0 : (0 : ℝ) ≤ (1 / 4 - 3 / 4 * u) - (1 - ((1 - u) / 2) ^ (39 / 100 : ℝ)) ^ (1 / (39 / 100) : ℝ) / 2 := by
    linarith
  have h1 : (55 / 100 : ℝ) ≤
      ((1 / 4 - 3 / 4 * u) - (1 - ((1 - u) / 2) ^ (39 / 100 : ℝ)) ^ (1 / (39 / 100) : ℝ) / 2) ^
        (39 / 100 : ℝ) := by
    refine le_rpow39 h0 (by norm_num) ?_
    calc (55 / 100 : ℝ) ^ 100 ≤ (235 / 1000) ^ 39 := by norm_num
      _ ≤ ((1 / 4 - 3 / 4 * u) - (1 - ((1 - u) / 2) ^ (39 / 100 : ℝ)) ^ (1 / (39 / 100) : ℝ) / 2) ^ 39 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 39
  linarith

/-- `x^{39/100} < 0.4191` forces `x < 0.1076`. -/
theorem v_lt_39 {x : ℝ} (h : x ^ (39 / 100 : ℝ) < 4191 / 10000) : x < 1076 / 10000 := by
  by_contra hge
  rw [not_lt] at hge
  have h1 : (1076 / 10000 : ℝ) ^ (39 / 100 : ℝ) ≤ x ^ (39 / 100 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) hge (by norm_num)
  have h2 : (4191 / 10000 : ℝ) ≤ (1076 / 10000 : ℝ) ^ (39 / 100 : ℝ) :=
    le_rpow39 (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- `x^{39/100} < 0.5718` forces `x < 0.2386`. -/
theorem w_lt_39 {x : ℝ} (h : x ^ (39 / 100 : ℝ) < 5718 / 10000) : x < 2386 / 10000 := by
  by_contra hge
  rw [not_lt] at hge
  have h1 : (2386 / 10000 : ℝ) ^ (39 / 100 : ℝ) ≤ x ^ (39 / 100 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) hge (by norm_num)
  have h2 : (5718 / 10000 : ℝ) ≤ (2386 / 10000 : ℝ) ^ (39 / 100 : ℝ) :=
    le_rpow39 (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- `x ↦ ((c − x)/2)^α` is concave on `(-∞, c]` for `0 ≤ α ≤ 1`. -/
theorem concaveOn_rpow_half_sub {α c : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ConcaveOn ℝ (Set.Iic c) fun x : ℝ => ((c - x) / 2) ^ α := by
  refine ⟨convex_Iic c, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : (c - x) / 2 ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici, Set.mem_Iic] at hx ⊢; linarith
  have hy' : (c - y) / 2 ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici, Set.mem_Iic] at hy ⊢; linarith
  have h := (Real.concaveOn_rpow hα0 hα1).2 hx' hy' ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have e : (c - (a * x + b * y)) / 2 = a * ((c - x) / 2) + b * ((c - y) / 2) := by
    have hb' : b = 1 - a := by linarith
    rw [hb']; ring
  rw [e]
  exact h

/-- **The contradiction of item 4** of the proof of Theorem 1.2 (2) at `α = 39/100` (see the module docstring). -/
theorem contra39 {u t v w A B βR : ℝ} (hu0 : 0 < u) (hu : u ≤ 313 / 100000)
    (hA : A ≤ 4191 / 10000) (hB : B ≤ 4198 / 10000) (hβ : 2476 / 10000 ≤ βR)
    (ht : t ≤ 152 / 1000) (hv : v < 1076 / 10000) (hw : w < 2386 / 10000)
    (hvw : βR < v + w) (hBt : 0 ≤ B + t)
    (hchain : 2 * v ^ (39 / 100 : ℝ) + 5 * ((w - (B + t) * u) / 2) ^ (39 / 100 : ℝ) +
      ((w - 3 * ((B + t) * u)) / 2) ^ (39 / 100 : ℝ) < 2 * A + 4 * B + 2 * t) : False := by
  have hX0 : 0 ≤ (B + t) * u := mul_nonneg hBt hu0.le
  have hX : (B + t) * u ≤ 18 / 10000 := by
    have h1 : (B + t) * u ≤ (4198 / 10000 + 152 / 1000) * (313 / 100000) :=
      mul_le_mul (by linarith) hu hu0.le (by norm_num)
    linarith
  have hα0 : (0 : ℝ) ≤ 39 / 100 := by norm_num
  have hα1 : (39 / 100 : ℝ) ≤ 1 := by norm_num
  -- the two decreasing terms are at least their values at `w = β₀ − v`, `X = X₀`
  have hm1 : ((2476 / 10000 - 18 / 10000 - v) / 2) ^ (39 / 100 : ℝ) ≤ ((w - (B + t) * u) / 2) ^ (39 / 100 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (by linarith) hα0
  have hm2 : ((2476 / 10000 - 3 * (18 / 10000) - v) / 2) ^ (39 / 100 : ℝ) ≤
      ((w - 3 * ((B + t) * u)) / 2) ^ (39 / 100 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (by linarith) hα0
  -- `φ` is concave and large at both ends of `[0.0090, 0.1076]`
  set φ : ℝ → ℝ := fun x => 2 * x ^ (39 / 100 : ℝ) + 5 * ((2476 / 10000 - 18 / 10000 - x) / 2) ^ (39 / 100 : ℝ) +
    ((2476 / 10000 - 3 * (18 / 10000) - x) / 2) ^ (39 / 100 : ℝ) with hφ
  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) (2476 / 10000 - 3 * (18 / 10000))) φ := by
    have c1 : ConcaveOn ℝ (Set.Icc (0 : ℝ) (2476 / 10000 - 3 * (18 / 10000)))
        (fun x : ℝ => (2 : ℝ) • x ^ (39 / 100 : ℝ)) :=
      ((Real.concaveOn_rpow hα0 hα1).subset Set.Icc_subset_Ici_self (convex_Icc _ _)).smul
        (show (0 : ℝ) ≤ 2 by norm_num)
    have c2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) (2476 / 10000 - 3 * (18 / 10000)))
        (fun x : ℝ => (5 : ℝ) • ((2476 / 10000 - 18 / 10000 - x) / 2) ^ (39 / 100 : ℝ)) :=
      ((concaveOn_rpow_half_sub (c := 2476 / 10000 - 18 / 10000) hα0 hα1).subset
        (fun x hx => by simp only [Set.mem_Icc, Set.mem_Iic] at hx ⊢; linarith) (convex_Icc _ _)).smul
        (show (0 : ℝ) ≤ 5 by norm_num)
    have c3 : ConcaveOn ℝ (Set.Icc (0 : ℝ) (2476 / 10000 - 3 * (18 / 10000)))
        (fun x : ℝ => ((2476 / 10000 - 3 * (18 / 10000) - x) / 2) ^ (39 / 100 : ℝ)) :=
      (concaveOn_rpow_half_sub (c := 2476 / 10000 - 3 * (18 / 10000)) hα0 hα1).subset
        (fun x hx => by simp only [Set.mem_Icc, Set.mem_Iic] at hx ⊢; linarith) (convex_Icc _ _)
    refine ((c1.add c2).add c3).congr ?_
    intro x _
    simp only [hφ, Pi.add_apply, smul_eq_mul]
  have hlo : (2925 / 1000 : ℝ) ≤ φ (90 / 10000) := by
    have a1 : (159 / 1000 : ℝ) ≤ (90 / 10000 : ℝ) ^ (39 / 100 : ℝ) :=
      le_rpow39 (by norm_num) (by norm_num) (by norm_num)
    have a2 : (435 / 1000 : ℝ) ≤ ((2476 / 10000 - 18 / 10000 - 90 / 10000) / 2 : ℝ) ^ (39 / 100 : ℝ) :=
      le_rpow39 (by norm_num) (by norm_num) (by norm_num)
    have a3 : (432 / 1000 : ℝ) ≤ ((2476 / 10000 - 3 * (18 / 10000) - 90 / 10000) / 2 : ℝ) ^ (39 / 100 : ℝ) :=
      le_rpow39 (by norm_num) (by norm_num) (by norm_num)
    simp only [hφ]
    linarith
  have hhi : (2947 / 1000 : ℝ) ≤ φ (1076 / 10000) := by
    have a1 : (419 / 1000 : ℝ) ≤ (1076 / 10000 : ℝ) ^ (39 / 100 : ℝ) :=
      le_rpow39 (by norm_num) (by norm_num) (by norm_num)
    have a2 : (352 / 1000 : ℝ) ≤ ((2476 / 10000 - 18 / 10000 - 1076 / 10000) / 2 : ℝ) ^ (39 / 100 : ℝ) :=
      le_rpow39 (by norm_num) (by norm_num) (by norm_num)
    have a3 : (349 / 1000 : ℝ) ≤ ((2476 / 10000 - 3 * (18 / 10000) - 1076 / 10000) / 2 : ℝ) ^ (39 / 100 : ℝ) :=
      le_rpow39 (by norm_num) (by norm_num) (by norm_num)
    simp only [hφ]
    linarith
  have hvlo : 90 / 10000 ≤ v := by linarith
  have hmin := hconc.min_le_of_mem_Icc (x := 90 / 10000) (y := 1076 / 10000) (z := v)
    (by constructor <;> norm_num) (by constructor <;> norm_num) ⟨hvlo, hv.le⟩
  have hφv : 2925 / 1000 ≤ φ v := le_trans (le_min hlo (by linarith)) hmin
  simp only [hφ] at hφv
  linarith

/-- `u = c r^{−61/100} ≤ 0.00313` for `0 < c ≤ 1/2` and `r > 4096` (with `c r^{39/100} = u r`), and `u > 0`. -/
theorem u_le_39 {c u : ℝ} {r : ℕ} (hc0 : 0 < c) (hc : c ≤ 1 / 2) (hr : 4096 < r)
    (hu : c * (r : ℝ) ^ (39 / 100 : ℝ) = u * r) : 0 < u ∧ u ≤ 313 / 100000 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr1 : (4096 : ℝ) ≤ r := by exact_mod_cast hr.le
  have hR : 0 < (r : ℝ) ^ (39 / 100 : ℝ) := Real.rpow_pos_of_pos hr0 _
  have hu0 : 0 < u := by
    have : 0 < u * r := by rw [← hu]; positivity
    exact (mul_pos_iff_of_pos_right hr0).mp this
  refine ⟨hu0, ?_⟩
  have h100 : ((r : ℝ) ^ (39 / 100 : ℝ)) ^ 100 = (r : ℝ) ^ 39 := by
    rw [e39]; exact rpow_natdiv_pow hr0.le 39 100 (by norm_num)
  have key : (c * (r : ℝ) ^ (39 / 100 : ℝ)) ^ 100 ≤ (313 / 100000 * (r : ℝ)) ^ 100 := by
    rw [mul_pow, h100, mul_pow]
    have hc100 : c ^ 100 ≤ (1 / 2) ^ 100 := pow_le_pow_left₀ hc0.le hc 100
    have hr61 : (4096 : ℝ) ^ 61 ≤ (r : ℝ) ^ 61 := pow_le_pow_left₀ (by norm_num) hr1 61
    have hr39 : 0 ≤ (r : ℝ) ^ 39 := by positivity
    have k : (1 / 2 : ℝ) ^ 100 ≤ (313 / 100000) ^ 100 * 4096 ^ 61 := by norm_num
    calc c ^ 100 * (r : ℝ) ^ 39 ≤ (1 / 2) ^ 100 * (r : ℝ) ^ 39 := mul_le_mul_of_nonneg_right hc100 hr39
      _ ≤ (313 / 100000) ^ 100 * 4096 ^ 61 * (r : ℝ) ^ 39 := mul_le_mul_of_nonneg_right k hr39
      _ ≤ (313 / 100000) ^ 100 * (r : ℝ) ^ 61 * (r : ℝ) ^ 39 := by gcongr
      _ = (313 / 100000) ^ 100 * (r : ℝ) ^ 100 := by ring
  have hur : c * (r : ℝ) ^ (39 / 100 : ℝ) ≤ 313 / 100000 * r :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (100 : ℕ) ≠ 0)).mp key
  rw [hu] at hur
  exact le_of_mul_le_mul_right hur hr0

end PaperVIII

end
