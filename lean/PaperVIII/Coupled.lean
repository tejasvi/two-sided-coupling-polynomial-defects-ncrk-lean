import PaperVIII.StepLink
import PaperVIII.TCap
import PaperVIII.StepGen
import PaperVIII.Thr38
import PaperVIII.CubeRoot
import PaperVII.LogMain

/-!
# Paper VIII, Theorem 1.2 (1): the induction and the bounds with exponent `3/8`

* `coupled_step` — the induction step of Theorem 1.2 (1) at rank `r`, for a space `L` in normal form with
  `crk Q(L) ≤ crk R(L)` and `ncrk L > 2r − c r^α`: the master step of Paper VII (`core_normalized_link`) gives the
  imbalance cap `5T + 6φ < (4 + γ − h₀) c r^α` (`tcap_bound`, display (10)), the combinatorial core
  (`core_numbers`) for the same normal form gives `β_R < (A − t)^{1/α} + (B + t)^{1/α}` with `t = T/(c r^α) < γ`
  (`step_gen`), and the two contradict the thresholds `Thr2A α u`.
* `coupled_bound` — `ncrk X ≤ 2r − c r^α` for every space over an infinite field, from a base range `r ≤ R₀`
  and the thresholds for every `r > R₀` (strong induction on `r`, transposing so that `r_Q ≤ r_R`).
* `coupled38_half` — **`ncrk X ≤ 2r − (1/2) r^{3/8}`** for every space over an infinite field, with no named
  input: the base range `r ≤ 1024` comes from Theorem 1.1 (2).
* `coupled38` — **Theorem 1.2 (1), `ncrk X ≤ 2r − (2/3) r^{3/8}`**, over an infinite field `K`, with no named
  input: the base range `16 ≤ r ≤ 1024` comes from Theorem 1.2 (1) of Paper VII (`PaperVII.logBound`), as in the
  paper.
-/

open scoped BigOperators Matrix
open Module PaperIII

namespace PaperVIII

variable {K : Type*} [Field K]

theorem crk_eq_tr {m n : Type*} [Fintype n] (L : Submodule K (Matrix m n K)) :
    PaperIII.crk L = TensorRanksII.crk L := rfl

theorem ncrk_eq_tr {m n : Type*} [Fintype n] (L : Submodule K (Matrix m n K)) :
    PaperIII.ncrk L = TensorRanksII.ncrk L := rfl

/-- **The induction step of Theorem 1.2 (1)** (see the module docstring). -/
theorem coupled_step [Infinite K] {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc0 : 0 < c) (hc1 : c ≤ 1)
    {r : ℕ} (hr1 : 1 ≤ r) (hthr : ∀ u : ℝ, c * (r : ℝ) ^ α = u * r → Thr2A α u)
    (hIH : ∀ a n : ℕ, Realizes K a n → a < r → (n : ℝ) + gpow c α a ≤ 2 * a)
    {m' n' : Type} [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n']
    (L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)) (hA : Matrix.fromBlocks 1 0 0 0 ∈ L)
    (hcrk : crk L = r) (hQR : crk (L.map blkQ) ≤ crk (L.map blkR))
    (hbad : 2 * (r : ℝ) < ncrk L + gpow c α r) : False := by
  classical
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hRa : 0 < (r : ℝ) ^ α := Real.rpow_pos_of_pos hr0 α
  set u : ℝ := gpow c α r / r with hudef
  have hur : u * (r : ℝ) = gpow c α r := by rw [hudef]; field_simp
  have hu : c * (r : ℝ) ^ α = u * r := by rw [hur]; rfl
  obtain ⟨T1, T2, T3, Tfin⟩ := hthr u hu
  have hgp : ∀ t : ℕ, PaperVII.gF c α t = gpow c α t := fun t => rfl
  have hG0 : ∀ t : ℕ, 0 ≤ PaperVII.gF c α t := fun t => PaperVII.gF_nonneg hc0.le t
  -- the induction hypothesis for the `Realized` pairs of the Paper VII record
  have hIH7 : ∀ t s : ℕ, t < r → PaperVII.Realized K t s → (s : ℝ) ≤ 2 * t - PaperVII.gF c α t := by
    rintro t s ht ⟨p', q', _, _, M, hMc, hMs⟩
    have h := hIH _ _ (realizes_mat M) (by rw [crk_eq_tr, hMc]; exact ht)
    rw [crk_eq_tr, hMc, ncrk_eq_tr, hMs] at h
    rw [hgp]; linarith
  -- `N = ncrk L − r` and `r_min`
  have hgr : gpow c α r < r := by rw [← hur]; nlinarith
  have hrn : r ≤ ncrk L := by
    have : (r : ℝ) < ncrk L := by linarith
    exact_mod_cast this.le
  have hn2 : ncrk L ≤ 2 * r := by
    have h := cubeRoot_bound L
    rw [hcrk] at h
    have h0 : 0 ≤ 3 / 4 * (r : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    have : (ncrk L : ℝ) ≤ 2 * r := by linarith
    exact_mod_cast this
  set N := ncrk L - r with hNdef
  have hNcast : (N : ℝ) = ncrk L - r := by rw [hNdef, Nat.cast_sub hrn]
  have hNr : (r : ℝ) - u * r < N := by rw [hNcast, hur]; linarith
  have hN1 : 1 ≤ N := by
    have : (0 : ℝ) < N := by
      have : u * (r : ℝ) < r := by nlinarith
      linarith
    exact_mod_cast this
  have hNle : N ≤ r := by omega
  have hgle : ∀ mm : ℕ, 1 ≤ mm → PaperVII.gF c α mm ≤ mm := by
    intro mm hmm
    unfold PaperVII.gF
    have h1 : (mm : ℝ) ^ α ≤ mm := Real.rpow_le_self_of_one_le (by exact_mod_cast hmm) hα1.le
    have h2 : 0 ≤ (mm : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg _) _
    nlinarith
  have hex : ∃ mm : ℕ, (N : ℝ) ≤ 2 * mm - PaperVII.gF c α mm := ⟨N, by have := hgle N hN1; linarith⟩
  set rmin := Nat.find hex with hrmindef
  have hminspec : (N : ℝ) ≤ 2 * rmin - PaperVII.gF c α rmin := Nat.find_spec hex
  have hminle : ∀ mm : ℕ, (N : ℝ) ≤ 2 * mm - PaperVII.gF c α mm → rmin ≤ mm :=
    fun mm h => Nat.find_min' hex h
  have hrminN : rmin ≤ N := hminle N (by have := hgle N hN1; linarith)
  have hmin : ∀ (p q : Type) [Fintype p] [Fintype q] (M : Submodule K (Matrix p q K)),
      N ≤ TensorRanksII.ncrk M → rmin ≤ TensorRanksII.crk M := by
    intro p q _ _ M hM
    by_cases hlt : TensorRanksII.crk M < r
    · exact hminle _ ((by exact_mod_cast hM : (N : ℝ) ≤ TensorRanksII.ncrk M).trans
        (hIH7 _ _ hlt ⟨p, q, inferInstance, inferInstance, M, rfl, rfl⟩))
    · omega
  -- the master step of Paper VII for `L`, with the block ranks recorded
  obtain ⟨rQ, rR, nQ, nR, p, c12, k, qs, hrQ, hrR, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    core_normalized_link L hA (le_of_eq hcrk) (N := N) (rmin := rmin) (by rw [← ncrk_eq_tr]; omega) hmin hQR
  have hrQ1 : 1 ≤ rQ := by
    by_contra hq
    have h0 : rQ = 0 := by omega
    rw [h0] at h3
    have h := hIH7 0 nQ (by omega) h3
    have hG00 : PaperVII.gF c α 0 = 0 := by simp [PaperVII.gF, Real.zero_rpow hα0.ne']
    rw [hG00] at h
    have h5' : (N : ℝ) ≤ nQ := by exact_mod_cast h5
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    norm_num at h
    linarith
  have hR : (N : ℝ) ≤ 2 * rR - PaperVII.gF c α rR := by
    have h6' : (N : ℝ) ≤ nR := by exact_mod_cast h6
    exact h6'.trans (hIH7 rR nR (by omega) h4)
  have hp := hIH7 c12 p (by omega) h9
  have hk := hIH7 k qs (by omega) h10
  have hcap := tcap_bound hα0 hα1 hc0 (r := r) hr1 hu rfl rfl rfl T1 T2 T3 hNr h1 h2 hR hminspec
    (by omega) h11 h8 hp hk (by
      intro hk1 hkq
      obtain ⟨rQQ, a, b, σ, c12', c21', pc, qc, cR, cB, nB, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11,
        g12, g13, g14, g15, g16⟩ := h12 hk1 hkq
      refine ⟨rQQ, a, b, σ, c12', c21', pc, qc, nB, hIH7 _ _ (by omega) g1, by omega, ?_, g5, g6, g7,
        hIH7 _ _ (by omega) g8, g10, g12, ?_, by omega, ?_, g15, g16⟩
      · have := hIH7 _ _ (by omega) g3
        push_cast at this ⊢
        exact this.trans (PaperVII.F_mono hα0 hα1.le hc0.le hc1 (by omega))
      · have := hIH7 _ _ (by omega) g9
        have h0 := hG0 c21'
        have : (qc : ℝ) ≤ 2 * c21' := by linarith
        exact_mod_cast this
      · have := hIH7 _ _ (by omega) g13
        exact this.trans (PaperVII.F_mono hα0 hα1.le hc0.le hc1 (by omega)))
  -- the combinatorial core for the same normal form, and Steps 1–3
  obtain ⟨rQ', rR', nQ', nR', p₁, q₁, u₁, v₁, cQQ, c₄, cR21, c₅, hrQ', hrR', h1', hLQ, hLR, hzQ, hzR, hE3,
    hzu, hzv, hu₁, hv₁, hq₁, hzQQ, hz₄, hE4, hQQ, hzR21, hz₅, hE5, hR21⟩ := core_numbers L hA hcrk
  have hRR : rR' = rR := hrR'.trans hrR.symm
  obtain ⟨hT, hAt, hkey⟩ := step_gen (Realizes K) hc0 hα0 r hr1 hu (by linarith) hIH rQ' rR' nQ' nR' p₁ q₁
    u₁ v₁ cQQ c₄ cR21 c₅ (ncrk L) (by rw [hrQ', hrR']; exact hQR) h1' hLQ hLR hzQ hzR hE3 hzu hzv hu₁ hv₁ hq₁
    hzQQ hz₄ hE4 hQQ hzR21 hz₅ hE5 hR21 hbad
  rw [hRR] at hT hAt hkey
  -- `t = T/W` satisfies Step 1 and (10); (9) then contradicts Steps 1–3
  set W := u * (r : ℝ) with hWdef
  have hW : 0 < W := by rw [hur]; unfold gpow; positivity
  set T := max 0 (2 * (rR : ℝ) - r) with hTdef
  have hT0 : 0 ≤ T := le_max_left _ _
  have hφ0 : 0 ≤ max 0 ((r : ℝ) / 2 - rR) := le_max_left _ _
  set t := T / W with htdef
  have ht0 : 0 ≤ t := div_nonneg hT0 hW.le
  have htγ : t < 1 - ((1 - u) / 2) ^ α := by rw [htdef, div_lt_iff₀ hW]; exact hT
  have ht5 : 5 * t < 4 + (1 - ((1 - u) / 2) ^ α) - 5 * (1 / 4 - 3 / 4 * u) ^ α -
      ((1 / 4 - 3 / 4 * u) - u) ^ α := by
    have h5T : 5 * T < (4 + (1 - ((1 - u) / 2) ^ α) - 5 * (1 / 4 - 3 / 4 * u) ^ α -
        ((1 / 4 - 3 / 4 * u) - u) ^ α) * W := by linarith
    rw [htdef, mul_div_assoc', div_lt_iff₀ hW]
    exact h5T
  have hfin := Tfin t ht0 htγ ht5 hAt
  linarith

/-- **The induction of Theorem 1.2 (1)**, for spaces of `Fin p × Fin q` matrices. -/
theorem coupled_bound_fin [Infinite K] {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (R0 : ℕ)
    (hbase : ∀ (p q : ℕ) (X : Submodule K (Matrix (Fin p) (Fin q) K)), 1 ≤ crk X → crk X ≤ R0 →
      (ncrk X : ℝ) + gpow c α (crk X) ≤ 2 * crk X)
    (hthr : ∀ (r : ℕ) (u : ℝ), R0 < r → c * (r : ℝ) ^ α = u * r → Thr2A α u) :
    ∀ (r p q : ℕ) (X : Submodule K (Matrix (Fin p) (Fin q) K)), crk X = r →
      (ncrk X : ℝ) + gpow c α r ≤ 2 * r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro p q X hX
  subst hX
  rcases Nat.eq_zero_or_pos (crk X) with h0 | hpos
  · rw [h0, ncrk_eq_zero_of_crk_eq_zero X h0]
    simp [gpow, Real.zero_rpow hα0.ne']
  by_cases hr : crk X ≤ R0
  · exact hbase p q X hpos hr
  by_contra hbad
  rw [not_le] at hbad
  have hIH : ∀ a n : ℕ, Realizes K a n → a < crk X → (n : ℝ) + gpow c α a ≤ 2 * a := by
    rintro a n ⟨p', q', Y, hY, hn⟩ ha
    have := ih a ha p' q' Y hY
    have hn' : (n : ℝ) ≤ ncrk Y := by exact_mod_cast hn
    linarith
  have hthr' : ∀ u : ℝ, c * ((crk X : ℕ) : ℝ) ^ α = u * (crk X : ℕ) → Thr2A α u :=
    fun u hu => hthr _ u (by omega) hu
  obtain ⟨a, b, L, hA, hcrk, hncrk, -⟩ := exists_normal_form X
  rw [← hncrk] at hbad
  by_cases hQR : crk (L.map blkQ) ≤ crk (L.map blkR)
  · exact coupled_step hα0 hα1 hc0 hc1 hpos hthr' hIH L hA hcrk hQR hbad
  · have hA' : Matrix.fromBlocks 1 0 0 0 ∈ L.map (tr _ _) := ⟨_, hA, fromBlocks_one_tr⟩
    have hcrk' : crk (L.map (tr _ _)) = crk X := by rw [crk_map_tr, hcrk]
    have hQ' : crk ((L.map (tr _ _)).map blkQ) = crk (L.map blkR) := by
      rw [map_blkQ_transpose, crk_map_tr]
    have hR' : crk ((L.map (tr _ _)).map blkR) = crk (L.map blkQ) := by
      rw [map_blkR_transpose, crk_map_tr]
    exact coupled_step hα0 hα1 hc0 hc1 hpos hthr' hIH (L.map (tr _ _)) hA' hcrk'
      (by rw [hQ', hR']; omega) (by rwa [ncrk_map_tr])

/-- **The induction of Theorem 1.2 (1)**: from a base range and the thresholds, `ncrk X ≤ 2r − c r^α` with
`r = crk X`, for every space over an infinite field. -/
theorem coupled_bound [Infinite K] {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (R0 : ℕ)
    (hbase : ∀ (p q : ℕ) (X : Submodule K (Matrix (Fin p) (Fin q) K)), 1 ≤ crk X → crk X ≤ R0 →
      (ncrk X : ℝ) + gpow c α (crk X) ≤ 2 * crk X)
    (hthr : ∀ (r : ℕ) (u : ℝ), R0 < r → c * (r : ℝ) ^ α = u * r → Thr2A α u)
    {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] (X : Submodule K (Matrix p q K)) :
    (ncrk X : ℝ) + c * (crk X : ℝ) ^ α ≤ 2 * crk X := by
  obtain ⟨p', q', Y, hY, hn⟩ := realizes_mat X
  have := coupled_bound_fin hα0 hα1 hc0 hc1 R0 hbase hthr (crk X) p' q' Y hY
  have hn' : (ncrk X : ℝ) ≤ ncrk Y := by exact_mod_cast hn
  unfold gpow at this
  linarith

/-- `(1/2) t^{3/8} ≤ (3/4) t^{1/3}` for `0 ≤ t ≤ 1024`. -/
theorem half38_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1024) :
    1 / 2 * t ^ (3 / 8 : ℝ) ≤ 3 / 4 * t ^ ((1 : ℝ) / 3) := by
  have e : t ^ (3 / 8 : ℝ) = t ^ ((1 : ℝ) / 3) * t ^ ((1 : ℕ) / ((24 : ℕ) : ℝ)) := by
    rw [← Real.rpow_add' ht0 (by norm_num)]; norm_num
  have h24 : t ^ ((1 : ℕ) / ((24 : ℕ) : ℝ)) ≤ 3 / 2 :=
    rpow_natdiv_le ht0 (by norm_num) (by norm_num) (by rw [pow_one]; linarith [show (1024 : ℝ) ≤ (3 / 2) ^ 24 by norm_num])
  have h3 : 0 ≤ t ^ ((1 : ℝ) / 3) := Real.rpow_nonneg ht0 _
  rw [e]
  nlinarith

/-- **`ncrk X ≤ 2r − (1/2) r^{3/8}`** (`r = crk X`) for every space over an infinite field, with no named
input. -/
theorem coupled38_half [Infinite K] {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (X : Submodule K (Matrix p q K)) :
    (ncrk X : ℝ) + 1 / 2 * (crk X : ℝ) ^ (3 / 8 : ℝ) ≤ 2 * crk X := by
  refine coupled_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1024 ?_ ?_ X
  · intro p' q' Y _ hY
    have h := cubeRoot_bound Y
    have h2 := half38_le (Nat.cast_nonneg (crk Y)) (by exact_mod_cast hY)
    unfold gpow
    linarith
  · intro r u hr hu
    obtain ⟨hu0, hu1⟩ := u_le_38 (by norm_num) (by norm_num) hr hu
    exact thr38 hu0 hu1

/-- A defect `D` with `ncrk X + D ≤ 2 crk X` and `256 (crk X)³ ≤ 6561 D⁸` for `1 ≤ crk X ≤ 1024`, from
Paper III, Theorem 1.2 (1) (`r ≤ 15`) and Paper VII, Theorem 1.2 (1) (`16 ≤ r ≤ 1024`; `PaperVII.logBound`). -/
theorem base38_defect [Infinite K] {p q : Type} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (X : Submodule K (Matrix p q K)) (h1 : 1 ≤ crk X) (hr : crk X ≤ 1024) :
    ∃ D : ℕ, ncrk X + D ≤ 2 * crk X ∧ 256 * crk X ^ 3 ≤ 6561 * D ^ 8 := by
  have hH := ncrk_le_H12_final (K := K) (crk X) p q X rfl
  by_cases h6 : crk X ≤ 6
  · refine ⟨2 * crk X - H12 (crk X), ?_, ?_⟩
    · have hv : H12 1 = 1 ∧ H12 2 = 3 ∧ H12 3 = 4 ∧ H12 4 = 6 ∧ H12 5 = 7 ∧ H12 6 = 10 := by decide
      interval_cases h : crk X <;> omega
    · interval_cases h : crk X <;> decide
  by_cases h15 : crk X ≤ 15
  · refine ⟨3, ?_, ?_⟩
    · have := ncrk_le_two_mul_sub_three_final X (by omega)
      omega
    · have : crk X ^ 3 ≤ 15 ^ 3 := Nat.pow_le_pow_left h15 3
      omega
  · refine ⟨Nat.log 2 (crk X), ?_, ?_⟩
    · have := PaperVII.logBound p q X (by rw [← crk_eq_tr]; omega)
      exact this
    · have hk4 : 4 ≤ Nat.log 2 (crk X) := Nat.le_log_of_pow_le (by norm_num) (by omega)
      have hk10 : Nat.log 2 (crk X) ≤ 10 := by
        have := Nat.log_mono_right (b := 2) hr
        have e : Nat.log 2 1024 = 10 := by decide
        omega
      have hlt : crk X < 2 ^ (Nat.log 2 (crk X) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      generalize Nat.log 2 (crk X) = k at hk4 hk10 hlt ⊢
      interval_cases k
      · have : crk X ^ 3 ≤ 31 ^ 3 := Nat.pow_le_pow_left (by omega) 3
        omega
      · have : crk X ^ 3 ≤ 63 ^ 3 := Nat.pow_le_pow_left (by omega) 3
        omega
      · have : crk X ^ 3 ≤ 127 ^ 3 := Nat.pow_le_pow_left (by omega) 3
        omega
      · have : crk X ^ 3 ≤ 255 ^ 3 := Nat.pow_le_pow_left (by omega) 3
        omega
      · have : crk X ^ 3 ≤ 511 ^ 3 := Nat.pow_le_pow_left (by omega) 3
        omega
      · have : crk X ^ 3 ≤ 1023 ^ 3 := Nat.pow_le_pow_left (by omega) 3
        omega
      · have : crk X ^ 3 ≤ 1024 ^ 3 := Nat.pow_le_pow_left hr 3
        omega

/-- `(2/3) t^{3/8} ≤ D` when `256 t³ ≤ 6561 D⁸`. -/
theorem twothirds38_le {t D : ℕ} (h : 256 * t ^ 3 ≤ 6561 * D ^ 8) : 2 / 3 * (t : ℝ) ^ (3 / 8 : ℝ) ≤ D := by
  have h' : (256 : ℝ) * (t : ℝ) ^ 3 ≤ 6561 * (D : ℝ) ^ 8 := by exact_mod_cast h
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hp : (0 : ℝ) ≤ 2 / 3 * (t : ℝ) ^ (3 / 8 : ℝ) := by positivity
  rw [← pow_le_pow_iff_left₀ hp (Nat.cast_nonneg D) (by norm_num : (8 : ℕ) ≠ 0), mul_pow, e38,
    rpow_natdiv_pow ht 3 8 (by norm_num)]
  nlinarith

/-- **Theorem 1.2 (1), `ncrk X ≤ 2r − (2/3) r^{3/8}`** (`r = crk X`) over an infinite field `K`, with no named
input. -/
theorem coupled38 [Infinite K] {p q : Type} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] (X : Submodule K (Matrix p q K)) :
    (ncrk X : ℝ) + 2 / 3 * (crk X : ℝ) ^ (3 / 8 : ℝ) ≤ 2 * crk X := by
  refine coupled_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1024 ?_ ?_ X
  · intro p' q' Y h1 hY
    obtain ⟨D, hD, hDg⟩ := base38_defect Y h1 hY
    have hg := twothirds38_le hDg
    have hD' : (ncrk Y : ℝ) + D ≤ 2 * crk Y := by exact_mod_cast hD
    unfold gpow
    linarith
  · intro r u hr hu
    obtain ⟨hu0, hu1⟩ := u_le_38 (by norm_num) (by norm_num) hr hu
    exact thr38 hu0 hu1

/-- `ncrk_F(L) ≤ 2r − (1/2) r^{3/8}` over every field `F`, with `r = crk(L_{F̄})`, with no named input. -/
theorem coupled38_half_anyField (F : Type*) [Field F] {p q : Type} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] (L : Submodule F (Matrix p q F)) :
    (ncrk L : ℝ) + 1 / 2 * (crk (bc (AlgebraicClosure F) L) : ℝ) ^ (3 / 8 : ℝ) ≤
      2 * crk (bc (AlgebraicClosure F) L) := by
  have h := coupled38_half (K := AlgebraicClosure F) (bc (AlgebraicClosure F) L)
  have h2 : (ncrk L : ℝ) ≤ ncrk (bc (AlgebraicClosure F) L) := by exact_mod_cast ncrk_le_ncrk_bc L
  linarith

/-- `SR_F(T) ≤ 2r − (1/2) r^{3/8}` over every field `F`, with `r = max_{x ∈ F̄^a} rank M(x)`, with no named
input. -/
theorem sliceRank38_half (F : Type*) [Field F] {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq b] [DecidableEq c] (T : a → b → c → F) :
    (sliceRank T : ℝ) + 1 / 2 * (genRank (AlgebraicClosure F) T : ℝ) ^ (3 / 8 : ℝ) ≤
      2 * genRank (AlgebraicClosure F) T := by
  rw [genRank_eq_crk]
  have h := coupled38_half_anyField F (pencil T)
  have h2 : (sliceRank T : ℝ) ≤ ncrk (pencil T) := by exact_mod_cast sliceRank_le_ncrk T
  linarith

/-- **Theorem 1.2 (1)** over every field `F`: `ncrk_F(L) ≤ 2r − (2/3) r^{3/8}` with `r = crk(L_{F̄})`, with no
named input. -/
theorem coupled38_anyField (F : Type*) [Field F] {p q : Type}
    [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] (L : Submodule F (Matrix p q F)) :
    (ncrk L : ℝ) + 2 / 3 * (crk (bc (AlgebraicClosure F) L) : ℝ) ^ (3 / 8 : ℝ) ≤
      2 * crk (bc (AlgebraicClosure F) L) := by
  have h := coupled38 (K := AlgebraicClosure F) (bc (AlgebraicClosure F) L)
  have h2 : (ncrk L : ℝ) ≤ ncrk (bc (AlgebraicClosure F) L) := by exact_mod_cast ncrk_le_ncrk_bc L
  linarith

/-- **Theorem 1.2 (1) for slice rank** over every field `F`: `SR_F(T) ≤ 2r − (2/3) r^{3/8}` with
`r = max_{x ∈ F̄^a} rank M(x)`, with no named input. -/
theorem sliceRank38 (F : Type*) [Field F] {a b c : Type}
    [Fintype a] [Fintype b] [Fintype c] [DecidableEq b] [DecidableEq c] (T : a → b → c → F) :
    (sliceRank T : ℝ) + 2 / 3 * (genRank (AlgebraicClosure F) T : ℝ) ^ (3 / 8 : ℝ) ≤
      2 * genRank (AlgebraicClosure F) T := by
  rw [genRank_eq_crk]
  have h := coupled38_anyField F (pencil T)
  have h2 : (sliceRank T : ℝ) ≤ ncrk (pencil T) := by exact_mod_cast sliceRank_le_ncrk T
  linarith

end PaperVIII
