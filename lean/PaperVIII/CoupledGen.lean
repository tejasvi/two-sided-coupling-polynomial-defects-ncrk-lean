import PaperVIII.Coupled39
import PaperVIII.ThrGen

/-!
# Paper VIII, Theorem 1.2 (2): `c(α)` for every `α < α₂*`

* `coupledGen_step` — the induction step at a rank `r` with `u = c r^{α−1} ≤ u₀`, for a `ContraPack` and `u₀`
  as in `thrGen`: `coupled39_step` with `finalGen` in place of `final39`.
* `coupledGen_fin` — the induction from a base range `1 ≤ r ≤ R₀` when every `r > R₀` has `u ≤ u₀`.
* `thm12_2` — **the existence claim of Theorem 1.2 (2)**: for every `0 < α < α₂*` there is `c > 0` with
  `ncrk X ≤ 2r − c r^α` (`r = crk X`) for every space `X` over every infinite field; for `α ≤ 39/100` with
  `c = 1/2`, and for `39/100 < α < α₂*` with `c = (3/4) (R₀ + 1)^{−α}`, where `R₀` is such that `u ≤ u₀` for every
  `r > R₀`; the base range comes from Theorem 1.1 (2). `thm12_2_anyField` and `thm12_2_sliceRank` are the forms
  over every field and for slice rank.
-/

open scoped BigOperators Matrix
open Module PaperIII

namespace PaperVIII

variable {K : Type*} [Field K]

/-- **The induction step for a general exponent** (see the module docstring). -/
theorem coupledGen_step [Infinite K] {α c βb Ab Bb tb Xb u₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc0 : 0 < c)
    (hc1 : c ≤ 1) (hP : ContraPack α βb Ab Bb tb Xb) (hthr : ∀ u, 0 < u → u ≤ u₀ → ThrAt α βb Ab Bb tb Xb u)
    {r : ℕ} (hr1 : 1 ≤ r) (hur : c * (r : ℝ) ^ α ≤ u₀ * r)
    (hIH : ∀ a n : ℕ, Realizes K a n → a < r → (n : ℝ) + gpow c α a ≤ 2 * a)
    {m' n' : Type} [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n']
    (L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)) (hA : Matrix.fromBlocks 1 0 0 0 ∈ L)
    (hcrk : crk L = r) (hQR : crk (L.map blkQ) ≤ crk (L.map blkR))
    (hbad : 2 * (r : ℝ) < ncrk L + gpow c α r) : False := by
  classical
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  set u : ℝ := gpow c α r / r with hudef
  have hur' : u * (r : ℝ) = gpow c α r := by rw [hudef]; field_simp
  have hu : c * (r : ℝ) ^ α = u * r := by rw [hur']; rfl
  have hu0 : 0 < u := by
    have : 0 < u * r := by rw [hur']; unfold gpow; exact mul_pos hc0 (Real.rpow_pos_of_pos hr0 α)
    exact (mul_pos_iff_of_pos_right hr0).mp this
  have hu1 : u ≤ u₀ := by
    have : u * r ≤ u₀ * r := by rw [← hu]; exact hur
    exact le_of_mul_le_mul_right this hr0
  obtain ⟨T1, T2, T3, hβ, hAu, hBu, hB0, htu, hXu⟩ := hthr u hu0 hu1
  have hgp : ∀ t : ℕ, PaperVII.gF c α t = gpow c α t := fun t => rfl
  have hG0 : ∀ t : ℕ, 0 ≤ PaperVII.gF c α t := fun t => PaperVII.gF_nonneg hc0.le t
  have hIH7 : ∀ t s : ℕ, t < r → PaperVII.Realized K t s → (s : ℝ) ≤ 2 * t - PaperVII.gF c α t := by
    rintro t s ht ⟨p', q', _, _, M, hMc, hMs⟩
    have h := hIH _ _ (realizes_mat M) (by rw [crk_eq_tr, hMc]; exact ht)
    rw [crk_eq_tr, hMc, ncrk_eq_tr, hMs] at h
    rw [hgp]; linarith
  have hgr : gpow c α r < r := by rw [← hur']; nlinarith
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
  have hNr : (r : ℝ) - u * r < N := by rw [hNcast, hur']; linarith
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
  obtain ⟨rQ', rR', nQ', nR', p₁, q₁, u₁, v₁, cQQ, c₄, cR21, c₅, hrQ', hrR', h1', hLQ, hLR, hzQ, hzR, hE3,
    hzu, hzv, hu₁, hv₁, hq₁, hzQQ, hz₄, hE4, hQQ, hzR21, hz₅, hE5, hR21, hextra⟩ := core_numbers2 L hA hcrk
  have hRR : rR' = rR := hrR'.trans hrR.symm
  rw [← hRR] at hcap
  have hsg := fun (c₄' : ℕ) (hz₄' : Realizes K c₄' (nQ' - rQ')) =>
    step_gen2 (Realizes K) hc0 hα0 r hr1 hu (by linarith) hIH rQ' rR' nQ' nR' p₁ q₁ u₁ v₁ cQQ c₄ cR21 c₅
      (ncrk L) (by rw [hrQ', hrR']; exact hQR) h1' hLQ hLR hzQ hzR hE3 hzu hzv hu₁ hv₁ hq₁ hzQQ hz₄ hE4 hQQ
      hzR21 hz₅ hE5 hR21 c₄' hz₄' hbad
  obtain ⟨-, hc2, -, hc4, hc5⟩ := hsg c₄ hz₄
  exact finalGen hc0 hc1 hα0 hα1 hu0 hr1 hu hP hβ hAu hBu hB0 htu hXu hIH hIH7 hzu hzv (by omega) (by omega)
    hc2 hc4 hc5 hcap (fun c₄' hz => (hsg c₄' hz).2.2.1) hextra

/-- **The induction for a general exponent**, for spaces of `Fin p × Fin q` matrices, from a base range
`1 ≤ r ≤ R₀` when every `r > R₀` has `c r^α ≤ u₀ r`. -/
theorem coupledGen_fin [Infinite K] {α c βb Ab Bb tb Xb u₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc0 : 0 < c)
    (hc1 : c ≤ 1) (hP : ContraPack α βb Ab Bb tb Xb) (hthr : ∀ u, 0 < u → u ≤ u₀ → ThrAt α βb Ab Bb tb Xb u)
    (R0 : ℕ) (hR0 : ∀ r : ℕ, R0 < r → c * (r : ℝ) ^ α ≤ u₀ * r)
    (hbase : ∀ (p q : ℕ) (X : Submodule K (Matrix (Fin p) (Fin q) K)), 1 ≤ crk X → crk X ≤ R0 →
      (ncrk X : ℝ) + gpow c α (crk X) ≤ 2 * crk X) :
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
  obtain ⟨a, b, L, hA, hcrk, hncrk, -⟩ := exists_normal_form X
  rw [← hncrk] at hbad
  have hur := hR0 (crk X) (by omega)
  by_cases hQR : crk (L.map blkQ) ≤ crk (L.map blkR)
  · exact coupledGen_step hα0 hα1 hc0 hc1 hP hthr hpos hur hIH L hA hcrk hQR hbad
  · have hA' : Matrix.fromBlocks 1 0 0 0 ∈ L.map (tr _ _) := ⟨_, hA, fromBlocks_one_tr⟩
    have hcrk' : crk (L.map (tr _ _)) = crk X := by rw [crk_map_tr, hcrk]
    have hQ' : crk ((L.map (tr _ _)).map blkQ) = crk (L.map blkR) := by
      rw [map_blkQ_transpose, crk_map_tr]
    have hR' : crk ((L.map (tr _ _)).map blkR) = crk (L.map blkQ) := by
      rw [map_blkR_transpose, crk_map_tr]
    exact coupledGen_step hα0 hα1 hc0 hc1 hP hthr hpos hur hIH (L.map (tr _ _)) hA' hcrk'
      (by rw [hQ', hR']; omega) (by rwa [ncrk_map_tr])

universe u

/-- `R₀` with `r^α ≤ u₀ r` for every `r > R₀` (`α < 1`, `u₀ > 0`). -/
theorem exists_R0 {α u₀ : ℝ} (hα1 : α < 1) (hu₀ : 0 < u₀) :
    ∃ R0 : ℕ, ∀ r : ℕ, R0 < r → (r : ℝ) ^ α ≤ u₀ * r := by
  refine ⟨⌈(1 / u₀) ^ (1 / (1 - α))⌉₊, fun r hr => ?_⟩
  have h1α : 0 < 1 - α := by linarith
  have hr0 : (0 : ℝ) < r := by
    have : 0 < r := lt_of_le_of_lt (Nat.zero_le _) hr
    exact_mod_cast this
  have hge : (1 / u₀) ^ (1 / (1 - α)) ≤ (r : ℝ) := by
    have := Nat.le_ceil ((1 / u₀) ^ (1 / (1 - α)))
    have h2 : (⌈(1 / u₀) ^ (1 / (1 - α))⌉₊ : ℝ) ≤ r := by exact_mod_cast hr.le
    linarith
  have hpow : 1 / u₀ ≤ (r : ℝ) ^ (1 - α) := by
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg (one_div_pos.mpr hu₀).le _) hge h1α.le
    rwa [← Real.rpow_mul (one_div_pos.mpr hu₀).le, one_div_mul_cancel h1α.ne', Real.rpow_one] at h3
  have hsplit : (r : ℝ) ^ α * (r : ℝ) ^ (1 - α) = r := by
    rw [← Real.rpow_add hr0]; norm_num
  have hpos : 0 < (r : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hr0 _
  have key : (r : ℝ) ^ α * (1 / u₀) ≤ (r : ℝ) ^ α * (r : ℝ) ^ (1 - α) :=
    mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hr0.le _)
  rw [hsplit] at key
  have : (r : ℝ) ^ α ≤ u₀ * r := by
    rw [mul_one_div] at key
    rwa [div_le_iff₀ hu₀, mul_comm] at key
  exact this

/-- **The existence claim of Theorem 1.2 (2)** over an infinite field: for every `0 < α < α₂*` there is `c > 0`
such that `ncrk X ≤ 2r − c r^α` (`r = crk X`) for every matrix space `X` over every infinite field. -/
theorem thm12_2 {α : ℝ} (hα0 : 0 < α) (hα : α < alpha2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (K : Type u) [Field K] [Infinite K] {p q : Type} [Fintype p] [Fintype q] [DecidableEq p]
      [DecidableEq q] (X : Submodule K (Matrix p q K)), (ncrk X : ℝ) + c * (crk X : ℝ) ^ α ≤ 2 * crk X := by
  obtain ⟨ha1, ha2, -, -, -⟩ := alpha2_spec
  by_cases hsmall : α ≤ 39 / 100
  · exact ⟨1 / 2, by norm_num, by norm_num, fun K _ _ p q _ _ _ _ X => defect_le39 hα0 hsmall X⟩
  have h1 : 39 / 100 ≤ α := (not_le.mp hsmall).le
  have hα1 : α < 1 := by linarith
  obtain ⟨βb, Ab, Bb, tb, Xb, u₀, hu₀, hP, hthr⟩ := thrGen h1 hα
  obtain ⟨R0, hR0⟩ := exists_R0 hα1 hu₀
  have hR1 : (1 : ℝ) ≤ ((R0 : ℝ) + 1) ^ α := Real.one_le_rpow (by linarith [(Nat.cast_nonneg R0 : (0 : ℝ) ≤ R0)])
    hα0.le
  set c := 3 / 4 / ((R0 : ℝ) + 1) ^ α with hcdef
  have hc0 : 0 < c := div_pos (by norm_num) (by linarith)
  have hc1 : c ≤ 1 := by
    rw [hcdef, div_le_iff₀ (by linarith)]
    linarith
  refine ⟨c, hc0, hc1, fun K _ _ p q _ _ _ _ X => ?_⟩
  have hfin := coupledGen_fin (K := K) hα0 hα1 hc0 hc1 hP hthr R0
    (fun r hr => le_trans (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc1) (hR0 r hr))
    (fun p' q' Y h1 hY => by
      have hcube := cubeRoot_bound Y
      have hY1 : (1 : ℝ) ≤ crk Y := by exact_mod_cast h1
      have hYR : (crk Y : ℝ) ≤ R0 := by exact_mod_cast hY
      have hcr : c * (crk Y : ℝ) ^ α ≤ 3 / 4 := by
        have hle : (crk Y : ℝ) ^ α ≤ ((R0 : ℝ) + 1) ^ α :=
          Real.rpow_le_rpow (by linarith) (by linarith) hα0.le
        have := mul_le_mul_of_nonneg_left hle hc0.le
        have e : c * ((R0 : ℝ) + 1) ^ α = 3 / 4 := by
          rw [hcdef]; exact div_mul_cancel₀ _ (ne_of_gt (by linarith : (0 : ℝ) < ((R0 : ℝ) + 1) ^ α))
        linarith
      have h13 : (1 : ℝ) ≤ (crk Y : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hY1 (by norm_num)
      unfold gpow
      linarith)
  obtain ⟨p', q', Y, hY, hn⟩ := realizes_mat X
  have h := hfin (crk X) p' q' Y hY
  have hn' : (ncrk X : ℝ) ≤ ncrk Y := by exact_mod_cast hn
  unfold gpow at h
  linarith

/-- **The existence claim of Theorem 1.2 (2)** over every field `F`, with `r = crk(L_{F̄})`. -/
theorem thm12_2_anyField {α : ℝ} (hα0 : 0 < α) (hα : α < alpha2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (F : Type u) [Field F] {p q : Type} [Fintype p] [Fintype q] [DecidableEq p]
      [DecidableEq q] (L : Submodule F (Matrix p q F)),
      (ncrk L : ℝ) + c * (crk (bc (AlgebraicClosure F) L) : ℝ) ^ α ≤ 2 * crk (bc (AlgebraicClosure F) L) := by
  obtain ⟨c, hc, hc1, h⟩ := thm12_2.{u} hα0 hα
  refine ⟨c, hc, hc1, fun F _ p q _ _ _ _ L => ?_⟩
  have h1 := h (AlgebraicClosure F) (bc (AlgebraicClosure F) L)
  have h2 : (ncrk L : ℝ) ≤ ncrk (bc (AlgebraicClosure F) L) := by exact_mod_cast ncrk_le_ncrk_bc L
  linarith

/-- **The existence claim of Theorem 1.2 (2) for slice rank** over every field `F`, with
`r = max_{x ∈ F̄^a} rank M(x)`. -/
theorem thm12_2_sliceRank {α : ℝ} (hα0 : 0 < α) (hα : α < alpha2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (F : Type u) [Field F] {a b d : Type} [Fintype a] [Fintype b] [Fintype d] [DecidableEq b]
      [DecidableEq d] (T : a → b → d → F),
      (sliceRank T : ℝ) + c * (genRank (AlgebraicClosure F) T : ℝ) ^ α ≤ 2 * genRank (AlgebraicClosure F) T := by
  obtain ⟨c, hc, hc1, h⟩ := thm12_2_anyField.{u} hα0 hα
  refine ⟨c, hc, hc1, fun F _ a b d _ _ _ _ _ T => ?_⟩
  rw [genRank_eq_crk]
  have h1 := h F (pencil T)
  have h2 : (sliceRank T : ℝ) ≤ ncrk (pencil T) := by exact_mod_cast sliceRank_le_ncrk T
  linarith

end PaperVIII
