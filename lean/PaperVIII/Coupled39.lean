import PaperVIII.Coupled
import PaperVIII.Final39

/-!
# Paper VIII, Theorem 1.2 (2): the bound with exponent `39/100`

* `coupled39_step` — the induction step of Theorem 1.2 (2) at a rank `r > 4096`, for `0 < c ≤ 1/2` and a space
  `L` in normal form with `crk Q(L) ≤ crk R(L)` and `ncrk L > 2r − c r^{39/100}`: the master step of Paper VII
  (`core_normalized_link`) gives the imbalance cap (`tcap_bound`, display (10)); the combinatorial core for a
  minimal compression of the shared block with `q₁` maximal (`core_numbers2`) gives Steps 1–3 (`step_gen2`) and the
  data of Proposition 2.2 for `Q₀` with the lifted inequality; `final39` derives the contradiction.
* `coupled39_fin` — the induction (strong induction on `r`, transposing so that `r_Q ≤ r_R`), from the base range
  `1 ≤ r ≤ 4096`.
* `coupled39` — **Theorem 1.2 (2), `ncrk X ≤ 2r − (1/2) r^{39/100}`**, over an infinite field, with no named
  input: the base range comes from Theorem 1.2 (1) (`coupled38`), since `(1/2) t^{39/100} ≤ (2/3) t^{3/8}` for
  `0 ≤ t ≤ 4096` (`half39_le`), as in the paper.
* `coupled39_anyField`, `sliceRank39` — Theorem 1.2 (2) over every field `F`, for `ncrk_F(L)` with
  `r = crk(L_{F̄})` and for the slice rank `SR_F(T)`.
-/

open scoped BigOperators Matrix
open Module PaperIII

namespace PaperVIII

variable {K : Type*} [Field K]

/-- **The induction step of Theorem 1.2 (2)** (see the module docstring). -/
theorem coupled39_step [Infinite K] {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) {r : ℕ} (hr : 4096 < r)
    (hIH : ∀ a n : ℕ, Realizes K a n → a < r → (n : ℝ) + gpow c (39 / 100) a ≤ 2 * a)
    {m' n' : Type} [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n']
    (L : Submodule K (Matrix (Fin r ⊕ m') (Fin r ⊕ n') K)) (hA : Matrix.fromBlocks 1 0 0 0 ∈ L)
    (hcrk : crk L = r) (hQR : crk (L.map blkQ) ≤ crk (L.map blkR))
    (hbad : 2 * (r : ℝ) < ncrk L + gpow c (39 / 100) r) : False := by
  classical
  have hr1 : 1 ≤ r := by omega
  have hα0 : (0 : ℝ) < 39 / 100 := by norm_num
  have hα1 : (39 / 100 : ℝ) < 1 := by norm_num
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  set u : ℝ := gpow c (39 / 100) r / r with hudef
  have hur : u * (r : ℝ) = gpow c (39 / 100) r := by rw [hudef]; field_simp
  have hu : c * (r : ℝ) ^ (39 / 100 : ℝ) = u * r := by rw [hur]; rfl
  obtain ⟨hu0, hu1⟩ := u_le_39 hc0 hc1 hr hu
  obtain ⟨T1, T2, T3, -⟩ := thr39 hu0 hu1
  have hgp : ∀ t : ℕ, PaperVII.gF c (39 / 100) t = gpow c (39 / 100) t := fun t => rfl
  have hG0 : ∀ t : ℕ, 0 ≤ PaperVII.gF c (39 / 100) t := fun t => PaperVII.gF_nonneg hc0.le t
  -- the induction hypothesis for the `Realized` pairs of the Paper VII record
  have hIH7 : ∀ t s : ℕ, t < r → PaperVII.Realized K t s → (s : ℝ) ≤ 2 * t - PaperVII.gF c (39 / 100) t := by
    rintro t s ht ⟨p', q', _, _, M, hMc, hMs⟩
    have h := hIH _ _ (realizes_mat M) (by rw [crk_eq_tr, hMc]; exact ht)
    rw [crk_eq_tr, hMc, ncrk_eq_tr, hMs] at h
    rw [hgp]; linarith
  -- `N = ncrk L − r` and `r_min`
  have hgr : gpow c (39 / 100) r < r := by rw [← hur]; nlinarith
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
  have hgle : ∀ mm : ℕ, 1 ≤ mm → PaperVII.gF c (39 / 100) mm ≤ mm := by
    intro mm hmm
    unfold PaperVII.gF
    have h1 : (mm : ℝ) ^ (39 / 100 : ℝ) ≤ mm := Real.rpow_le_self_of_one_le (by exact_mod_cast hmm) hα1.le
    have h2 : 0 ≤ (mm : ℝ) ^ (39 / 100 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    nlinarith
  have hex : ∃ mm : ℕ, (N : ℝ) ≤ 2 * mm - PaperVII.gF c (39 / 100) mm :=
    ⟨N, by have := hgle N hN1; linarith⟩
  set rmin := Nat.find hex with hrmindef
  have hminspec : (N : ℝ) ≤ 2 * rmin - PaperVII.gF c (39 / 100) rmin := Nat.find_spec hex
  have hminle : ∀ mm : ℕ, (N : ℝ) ≤ 2 * mm - PaperVII.gF c (39 / 100) mm → rmin ≤ mm :=
    fun mm h => Nat.find_min' hex h
  have hrminN : rmin ≤ N := hminle N (by have := hgle N hN1; linarith)
  have hmin : ∀ (p q : Type) [Fintype p] [Fintype q] (M : Submodule K (Matrix p q K)),
      N ≤ TensorRanksII.ncrk M → rmin ≤ TensorRanksII.crk M := by
    intro p q _ _ M hM
    by_cases hlt : TensorRanksII.crk M < r
    · exact hminle _ ((by exact_mod_cast hM : (N : ℝ) ≤ TensorRanksII.ncrk M).trans
        (hIH7 _ _ hlt ⟨p, q, inferInstance, inferInstance, M, rfl, rfl⟩))
    · omega
  -- the master step of Paper VII for `L`: the imbalance cap (10)
  obtain ⟨rQ, rR, nQ, nR, p, c12, k, qs, hrQ, hrR, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    core_normalized_link L hA (le_of_eq hcrk) (N := N) (rmin := rmin) (by rw [← ncrk_eq_tr]; omega) hmin hQR
  have hrQ1 : 1 ≤ rQ := by
    by_contra hq
    have h0 : rQ = 0 := by omega
    rw [h0] at h3
    have h := hIH7 0 nQ (by omega) h3
    have hG00 : PaperVII.gF c (39 / 100) 0 = 0 := by simp [PaperVII.gF, Real.zero_rpow hα0.ne']
    rw [hG00] at h
    have h5' : (N : ℝ) ≤ nQ := by exact_mod_cast h5
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    norm_num at h
    linarith
  have hR : (N : ℝ) ≤ 2 * rR - PaperVII.gF c (39 / 100) rR := by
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
        exact this.trans (PaperVII.F_mono hα0 hα1.le hc0.le (by linarith) (by omega))
      · have := hIH7 _ _ (by omega) g9
        have h0 := hG0 c21'
        have : (qc : ℝ) ≤ 2 * c21' := by linarith
        exact_mod_cast this
      · have := hIH7 _ _ (by omega) g13
        exact this.trans (PaperVII.F_mono hα0 hα1.le hc0.le (by linarith) (by omega)))
  -- the combinatorial core for a minimal compression with `q₁` maximal, and Steps 1–3
  obtain ⟨rQ', rR', nQ', nR', p₁, q₁, u₁, v₁, cQQ, c₄, cR21, c₅, hrQ', hrR', h1', hLQ, hLR, hzQ, hzR, hE3,
    hzu, hzv, hu₁, hv₁, hq₁, hzQQ, hz₄, hE4, hQQ, hzR21, hz₅, hE5, hR21, hextra⟩ := core_numbers2 L hA hcrk
  have hRR : rR' = rR := hrR'.trans hrR.symm
  rw [← hRR] at hcap
  have hsg := fun (c₄' : ℕ) (hz₄' : Realizes K c₄' (nQ' - rQ')) =>
    step_gen2 (Realizes K) hc0 hα0 r hr1 hu (by linarith) hIH rQ' rR' nQ' nR' p₁ q₁ u₁ v₁ cQQ c₄ cR21 c₅
      (ncrk L) (by rw [hrQ', hrR']; exact hQR) h1' hLQ hLR hzQ hzR hE3 hzu hzv hu₁ hv₁ hq₁ hzQQ hz₄ hE4 hQQ
      hzR21 hz₅ hE5 hR21 c₄' hz₄' hbad
  obtain ⟨-, hc2, -, hc4, hc5⟩ := hsg c₄ hz₄
  exact final39 hc0 (by linarith) hu0 hu1 hr1 hu hIH hIH7 hzu hzv (by omega) (by omega) hc2 hc4 hc5 hcap
    (fun c₄' hz => (hsg c₄' hz).2.2.1) hextra

/-- **The induction of Theorem 1.2 (2)**, for spaces of `Fin p × Fin q` matrices and `0 < c ≤ 1/2`, from the
base range `1 ≤ r ≤ 4096`. -/
theorem coupled39_fin [Infinite K] {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2)
    (hbase : ∀ (p q : ℕ) (X : Submodule K (Matrix (Fin p) (Fin q) K)), 1 ≤ crk X → crk X ≤ 4096 →
      (ncrk X : ℝ) + gpow c (39 / 100) (crk X) ≤ 2 * crk X) :
    ∀ (r p q : ℕ) (X : Submodule K (Matrix (Fin p) (Fin q) K)), crk X = r →
      (ncrk X : ℝ) + gpow c (39 / 100) r ≤ 2 * r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro p q X hX
  subst hX
  rcases Nat.eq_zero_or_pos (crk X) with h0 | hpos
  · rw [h0, ncrk_eq_zero_of_crk_eq_zero X h0]
    simp [gpow, Real.zero_rpow (by norm_num : (39 / 100 : ℝ) ≠ 0)]
  by_cases hr : crk X ≤ 4096
  · exact hbase p q X hpos hr
  by_contra hbad
  rw [not_le] at hbad
  have hIH : ∀ a n : ℕ, Realizes K a n → a < crk X → (n : ℝ) + gpow c (39 / 100) a ≤ 2 * a := by
    rintro a n ⟨p', q', Y, hY, hn⟩ ha
    have := ih a ha p' q' Y hY
    have hn' : (n : ℝ) ≤ ncrk Y := by exact_mod_cast hn
    linarith
  obtain ⟨a, b, L, hA, hcrk, hncrk, -⟩ := exists_normal_form X
  rw [← hncrk] at hbad
  by_cases hQR : crk (L.map blkQ) ≤ crk (L.map blkR)
  · exact coupled39_step hc0 hc1 (by omega) hIH L hA hcrk hQR hbad
  · have hA' : Matrix.fromBlocks 1 0 0 0 ∈ L.map (tr _ _) := ⟨_, hA, fromBlocks_one_tr⟩
    have hcrk' : crk (L.map (tr _ _)) = crk X := by rw [crk_map_tr, hcrk]
    have hQ' : crk ((L.map (tr _ _)).map blkQ) = crk (L.map blkR) := by
      rw [map_blkQ_transpose, crk_map_tr]
    have hR' : crk ((L.map (tr _ _)).map blkR) = crk (L.map blkQ) := by
      rw [map_blkR_transpose, crk_map_tr]
    exact coupled39_step hc0 hc1 (by omega) hIH (L.map (tr _ _)) hA' hcrk'
      (by rw [hQ', hR']; omega) (by rwa [ncrk_map_tr])

/-- `(1/2) t^{39/100} ≤ (2/3) t^{3/8}` for `0 ≤ t ≤ 4096`. -/
theorem half39_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 4096) :
    1 / 2 * t ^ (39 / 100 : ℝ) ≤ 2 / 3 * t ^ (3 / 8 : ℝ) := by
  have e : t ^ (39 / 100 : ℝ) = t ^ (3 / 8 : ℝ) * t ^ ((3 : ℕ) / ((200 : ℕ) : ℝ)) := by
    rw [← Real.rpow_add' ht0 (by norm_num)]; norm_num
  have h200 : t ^ ((3 : ℕ) / ((200 : ℕ) : ℝ)) ≤ 4 / 3 :=
    rpow_natdiv_le ht0 (by norm_num) (by norm_num)
      (calc t ^ 3 ≤ 4096 ^ 3 := pow_le_pow_left₀ ht0 ht 3
        _ ≤ (4 / 3) ^ 200 := by norm_num)
  have h3 : 0 ≤ t ^ (3 / 8 : ℝ) := Real.rpow_nonneg ht0 _
  rw [e]
  nlinarith

/-- **Theorem 1.2 (2), `ncrk X ≤ 2r − (1/2) r^{39/100}`** (`r = crk X`) over an infinite field `K`, with no
named input. -/
theorem coupled39 [Infinite K] {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (X : Submodule K (Matrix p q K)) :
    (ncrk X : ℝ) + 1 / 2 * (crk X : ℝ) ^ (39 / 100 : ℝ) ≤ 2 * crk X := by
  obtain ⟨p', q', Y, hY, hn⟩ := realizes_mat X
  have h := coupled39_fin (K := K) (c := 1 / 2) (by norm_num) le_rfl (fun p₀ q₀ Z _ hZ => by
    have h38 := coupled38 Z
    have h2 := half39_le (Nat.cast_nonneg (crk Z)) (by exact_mod_cast hZ)
    unfold gpow
    linarith) (crk X) p' q' Y hY
  have hn' : (ncrk X : ℝ) ≤ ncrk Y := by exact_mod_cast hn
  unfold gpow at h
  linarith

/-- **Theorem 1.2 (2)** over every field `F`: `ncrk_F(L) ≤ 2r − (1/2) r^{39/100}` with `r = crk(L_{F̄})`, with
no named input. -/
theorem coupled39_anyField (F : Type*) [Field F] {p q : Type}
    [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] (L : Submodule F (Matrix p q F)) :
    (ncrk L : ℝ) + 1 / 2 * (crk (bc (AlgebraicClosure F) L) : ℝ) ^ (39 / 100 : ℝ) ≤
      2 * crk (bc (AlgebraicClosure F) L) := by
  have h := coupled39 (K := AlgebraicClosure F) (bc (AlgebraicClosure F) L)
  have h2 : (ncrk L : ℝ) ≤ ncrk (bc (AlgebraicClosure F) L) := by exact_mod_cast ncrk_le_ncrk_bc L
  linarith

/-- **Theorem 1.2 (2) for slice rank** over every field `F`: `SR_F(T) ≤ 2r − (1/2) r^{39/100}` with
`r = max_{x ∈ F̄^a} rank M(x)`, with no named input. -/
theorem sliceRank39 (F : Type*) [Field F] {a b c : Type}
    [Fintype a] [Fintype b] [Fintype c] [DecidableEq b] [DecidableEq c] (T : a → b → c → F) :
    (sliceRank T : ℝ) + 1 / 2 * (genRank (AlgebraicClosure F) T : ℝ) ^ (39 / 100 : ℝ) ≤
      2 * genRank (AlgebraicClosure F) T := by
  rw [genRank_eq_crk]
  have h := coupled39_anyField F (pencil T)
  have h2 : (sliceRank T : ℝ) ≤ ncrk (pencil T) := by exact_mod_cast sliceRank_le_ncrk T
  linarith

end PaperVIII
