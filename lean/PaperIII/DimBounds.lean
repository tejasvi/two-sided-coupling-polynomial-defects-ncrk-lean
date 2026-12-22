module

public import PaperIII.AnyField

/-!
# Paper III, Theorem 1.4 (1) and the upper bound of Theorem 1.4 (2): spaces of dimension at most 3

* `krylov P Q` — the smallest `P`-invariant subspace containing the image of `Q`.
* `ncrk_le_of_pencil` — a matrix space in normal form (`diag(I_r, 0) ∈ L`, `crk L = r`) spanned by
  `diag(I_r, 0)` and one more matrix `B₀` has `ncrk L ≤ r`: by Lemma 3.1 (`R Pᵏ Q ≡ 0`, `S ≡ 0`), the Krylov
  space `W` of `P` on the image of `Q` is killed by `R`, and `(W ⊕ K^{b−r}, W ⊕ 0)` is a compression of size `r`.
  This replaces the paper's use of the Kronecker canonical form.
* `ncrk_eq_crk_of_finrank_le_two` — **Theorem 1.4 (1)** over an infinite field: `dim L ≤ 2` gives
  `ncrk L = crk L`.
* `ncrk_le_of_finrank_le_three` — **Theorem 1.4 (2), upper bound,** over an infinite field: `dim L ≤ 3` gives
  `ncrk L ≤ ⌊3 crk L / 2⌋`.
* `ncrk_eq_crk_of_finrank_le_two_anyField`, `ncrk_le_of_finrank_le_three_anyField` — the same over every
  field `F`, with `crk` taken over `F̄`.
-/

@[expose] public section

namespace PaperIII

open Module Matrix

section Krylov

variable {K : Type*} [Field K] {r : ℕ} {m n : Type} [Fintype m] [Fintype n]

/-- The Krylov space of `P` on the image of `Q`: the span of the images of all `Pᵏ Q`. -/
noncomputable def krylov (P : Matrix (Fin r) (Fin r) K) (Q : Matrix (Fin r) n K) : Submodule K (Fin r → K) :=
  ⨆ k : ℕ, LinearMap.range (Matrix.mulVecLin (P ^ k * Q))

theorem mulVec_mem_krylov (P : Matrix (Fin r) (Fin r) K) (Q : Matrix (Fin r) n K) (v : n → K) :
    Q *ᵥ v ∈ krylov P Q :=
  Submodule.mem_iSup_of_mem 0 ⟨v, by simp⟩

theorem krylov_invariant (P : Matrix (Fin r) (Fin r) K) (Q : Matrix (Fin r) n K) {w : Fin r → K}
    (hw : w ∈ krylov P Q) : P *ᵥ w ∈ krylov P Q := by
  refine Submodule.iSup_induction _ (motive := fun w => P *ᵥ w ∈ krylov P Q) hw ?_ ?_ ?_
  · rintro k _ ⟨v, rfl⟩
    refine Submodule.mem_iSup_of_mem (k + 1) ⟨v, ?_⟩
    simp [Matrix.mulVec_mulVec, pow_succ', Matrix.mul_assoc]
  · rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  · intro x y hx hy; rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy

omit [Fintype m] in
theorem krylov_ker (P : Matrix (Fin r) (Fin r) K) (Q : Matrix (Fin r) n K) (R : Matrix m (Fin r) K)
    (h : ∀ k : ℕ, R * P ^ k * Q = 0) {w : Fin r → K} (hw : w ∈ krylov P Q) : R *ᵥ w = 0 := by
  refine Submodule.iSup_induction _ (motive := fun w => R *ᵥ w = 0) hw ?_ ?_ ?_
  · rintro k _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h k, Matrix.zero_mulVec]
  · exact Matrix.mulVec_zero _
  · intro x y hx hy; rw [Matrix.mulVec_add, hx, hy, add_zero]

end Krylov

section Pencil

variable {K : Type*} [Field K]

/-- A subspace of dimension at most 2 containing `A ≠ 0` is spanned by `A` and one more vector. -/
theorem exists_pencil {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (L : Submodule K M) {A : M} (hA : A ∈ L) (hA0 : A ≠ 0) (hL : finrank K L ≤ 2) :
    ∃ B₀ ∈ L, ∀ B ∈ L, ∃ s t : K, B = s • A + t • B₀ := by
  classical
  by_cases hle : ∀ B ∈ L, B ∈ Submodule.span K {A}
  · refine ⟨0, L.zero_mem, fun B hB => ?_⟩
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hle B hB)
    exact ⟨s, 0, by rw [← hs, smul_zero, add_zero]⟩
  · obtain ⟨B₀, hB₀, hnot⟩ : ∃ B₀ ∈ L, B₀ ∉ Submodule.span K {A} := by
      by_contra h
      exact hle fun B hB => by_contra fun h' => h ⟨B, hB, h'⟩
    refine ⟨B₀, hB₀, fun B hB => ?_⟩
    have hli : LinearIndependent K ![A, B₀] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      by_cases ht : t = 0
      · subst ht
        rw [zero_smul, add_zero] at hst
        exact ⟨(smul_eq_zero.mp hst).resolve_right hA0, rfl⟩
      · exfalso
        apply hnot
        rw [Submodule.mem_span_singleton]
        refine ⟨-(s / t), ?_⟩
        have h' : t • B₀ = -(s • A) := by
          rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hst
        rw [neg_smul, div_eq_inv_mul, ← smul_smul, ← smul_neg, ← h', smul_smul, inv_mul_cancel₀ ht,
          one_smul]
    have hT : finrank K (Submodule.span K (Set.range ![A, B₀])) = 2 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hTL : Submodule.span K (Set.range ![A, B₀]) ≤ L :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr (Fin.forall_fin_two.mpr
        ⟨by simpa using hA, by simpa using hB₀⟩))
    have hTeq := Submodule.eq_of_le_of_finrank_le hTL (by omega)
    rw [← hTeq] at hB
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hB
    rw [Fin.sum_univ_two] at hc
    exact ⟨c 0, c 1, by rw [← hc]; simp⟩

variable {r : ℕ} {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- **A pencil in normal form has `ncrk ≤ crk`:** if `diag(I_r, 0) ∈ L`, `crk L = r` and every member of `L`
is a combination of `diag(I_r, 0)` and `B₀`, then `ncrk L ≤ r`. With `P, Q, R` the blocks of `B₀` and `W` the
Krylov space of `P` on the image of `Q`, `(W ⊕ K^{b−r}, W ⊕ 0)` is a compression, since `S ≡ 0` and
`R Pᵏ Q ≡ 0` (Lemma 3.1). -/
theorem ncrk_le_of_pencil [Infinite K] (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) {B₀ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K}
    (hB₀ : B₀ ∈ L) (hspan : ∀ B ∈ L, ∃ s t : K, B = s • Matrix.fromBlocks 1 0 0 0 + t • B₀) :
    ncrk L ≤ r := by
  classical
  obtain ⟨hS, hRPQ⟩ := higher_id L hA hcrk hB₀
  let W := krylov B₀.toBlocks₁₁ B₀.toBlocks₁₂
  let f : (Fin r ⊕ n → K) →ₗ[K] (Fin r → K) := LinearMap.funLeft K K Sum.inl
  let f' : (Fin r ⊕ m → K) →ₗ[K] (Fin r → K) := LinearMap.funLeft K K Sum.inl
  let g : (Fin r ⊕ m → K) →ₗ[K] (m → K) := LinearMap.funLeft K K Sum.inr
  let U : Submodule K (Fin r ⊕ n → K) := W.comap f
  let Y : Submodule K (Fin r ⊕ m → K) := W.comap f' ⊓ LinearMap.ker g
  -- the action of `B₀` in blocks
  have hB₀mul : ∀ x : Fin r ⊕ n → K, B₀ *ᵥ x = Sum.elim
      (B₀.toBlocks₁₁ *ᵥ (x ∘ Sum.inl) + B₀.toBlocks₁₂ *ᵥ (x ∘ Sum.inr)) (B₀.toBlocks₂₁ *ᵥ (x ∘ Sum.inl)) := by
    intro x
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks B₀]
    rw [Matrix.fromBlocks_mulVec, hS, Matrix.zero_mulVec, add_zero]
  -- `(U, Y)` is a compression
  have hc : IsCompression L U Y := by
    intro B hB x hx
    obtain ⟨s, t, rfl⟩ := hspan B hB
    have hxW : x ∘ Sum.inl ∈ W := hx
    have h1 : ((s • Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 0 + t • B₀) *ᵥ x) ∘ Sum.inl =
        s • (x ∘ Sum.inl) + t • (B₀.toBlocks₁₁ *ᵥ (x ∘ Sum.inl) + B₀.toBlocks₁₂ *ᵥ (x ∘ Sum.inr)) := by
      funext i
      simp [Matrix.add_mulVec, Matrix.smul_mulVec, hB₀mul, Matrix.fromBlocks_mulVec, mul_add]
    have h2 : ((s • Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 0 + t • B₀) *ᵥ x) ∘ Sum.inr =
        t • (B₀.toBlocks₂₁ *ᵥ (x ∘ Sum.inl)) := by
      funext j
      simp [Matrix.add_mulVec, Matrix.smul_mulVec, hB₀mul, Matrix.fromBlocks_mulVec]
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · show ((s • Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 0 + t • B₀) *ᵥ x) ∘ Sum.inl ∈ W
      rw [h1]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hxW) (Submodule.smul_mem _ _
        (Submodule.add_mem _ (krylov_invariant _ _ hxW) (mulVec_mem_krylov _ _ _)))
    · show ((s • Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 0 + t • B₀) *ᵥ x) ∘ Sum.inr = 0
      rw [h2, krylov_ker _ _ _ hRPQ hxW, smul_zero]
  -- dimensions
  have hfs : Function.Surjective f :=
    LinearMap.funLeft_surjective_of_injective (R := K) (M := K) Sum.inl Sum.inl_injective
  have hkerf : finrank K (LinearMap.ker f) = Fintype.card n := by
    have h := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr hfs, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h
    omega
  have hU : finrank K U = finrank K W + Fintype.card n := by
    have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict U)
    rw [LinearMap.range_domRestrict, Submodule.map_comap_eq_of_surjective hfs, LinearMap.ker_domRestrict] at h
    have h2 : finrank K ((LinearMap.ker f).comap U.subtype) = finrank K (LinearMap.ker f) := by
      rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype,
        inf_eq_right.mpr (LinearMap.ker_le_comap f)]
    omega
  have hY : finrank K Y ≤ finrank K W := by
    have hle : Y ≤ W.map (inlExt K r m) := by
      intro y hy
      refine ⟨y ∘ Sum.inl, (Submodule.mem_inf.mp hy).1, ?_⟩
      have h0 : y ∘ Sum.inr = 0 := (Submodule.mem_inf.mp hy).2
      funext i
      cases i with
      | inl i => rfl
      | inr j => exact (congrFun h0 j).symm
    exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)
  have hW : finrank K W ≤ r := by
    have := Submodule.finrank_le W; simpa using this
  have hle : ncrk L ≤ finrank K Y + (Fintype.card (Fin r ⊕ n) - finrank K U) :=
    Nat.sInf_le ⟨U, Y, hc, rfl⟩
  rw [Fintype.card_sum, Fintype.card_fin] at hle
  omega

end Pencil

section InfiniteField

variable {K : Type*} [Field K]

/-- The normal form, recording also that the dimension is preserved. -/
theorem exists_normal_form_dim {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (X : Submodule K (Matrix p q K)) :
    ∃ (a b : ℕ) (L : Submodule K (Matrix (Fin (crk X) ⊕ Fin b) (Fin (crk X) ⊕ Fin a) K)),
      Matrix.fromBlocks 1 0 0 0 ∈ L ∧ crk L = crk X ∧ ncrk L = ncrk X ∧ finrank K L = finrank K X := by
  obtain ⟨a, b, eV, eW, hmem⟩ := exists_normal_form_lin (toLinSp X) (crk X) (crk_eq_lcrk X).symm
  set Y := (toLinSp X).map (conj eV.symm eW).toLinearMap with hY
  refine ⟨a, b, Y.map (Matrix.toLin' : Matrix (Fin (crk X) ⊕ Fin b) (Fin (crk X) ⊕ Fin a) K ≃ₗ[K] _).symm.toLinearMap,
    ⟨_, hmem, by simp⟩, ?_, ?_, ?_⟩
  · rw [crk_eq_lcrk, toLinSp_map_toLin'_symm, hY, lcrk_map_arrowCongr, ← crk_eq_lcrk]
  · rw [ncrk_eq_lncrk, toLinSp_map_toLin'_symm, hY, lncrk_map_arrowCongr, ← ncrk_eq_lncrk]
  · rw [LinearEquiv.finrank_map_eq, hY, LinearEquiv.finrank_map_eq]
    exact LinearEquiv.finrank_map_eq _ _

/-- `fromBlocks 1 0 0 0 ≠ 0` when the identity block is nonempty. -/
theorem fromBlocks_one_ne_zero {r : ℕ} {m n : Type} (hr : 0 < r) :
    (Matrix.fromBlocks 1 0 0 0 : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K) ≠ 0 := by
  intro h
  have := congrFun (congrFun h (Sum.inl ⟨0, hr⟩)) (Sum.inl ⟨0, hr⟩)
  simp at this

variable [Infinite K] {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- **Theorem 1.4 (1)** over an infinite field: a matrix space of dimension at most 2 has `ncrk = crk`. -/
theorem ncrk_eq_crk_of_finrank_le_two (X : Submodule K (Matrix p q K)) (hX : finrank K X ≤ 2) :
    ncrk X = crk X := by
  refine le_antisymm ?_ (crk_le_ncrk X)
  rcases Nat.eq_zero_or_pos (crk X) with h0 | hpos
  · have := ncrk_add_s2_le (crk X) p q X rfl
    omega
  · obtain ⟨a, b, L, hA, hcrk, hncrk, hdim⟩ := exists_normal_form_dim X
    obtain ⟨B₀, hB₀, hspan⟩ := exists_pencil L hA (fromBlocks_one_ne_zero hpos) (hdim.le.trans hX)
    rw [← hncrk]
    exact ncrk_le_of_pencil L hA hcrk hB₀ hspan

omit [Infinite K] in
/-- A linear map that kills a nonzero member of `L` lowers the dimension. -/
theorem finrank_map_add_one_le {M N : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] (L : Submodule K M) (φ : M →ₗ[K] N) {A : M} (hA : A ∈ L) (hA0 : A ≠ 0)
    (hφ : φ A = 0) : finrank K (L.map φ) + 1 ≤ finrank K L := by
  have h := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict L)
  rw [LinearMap.range_domRestrict] at h
  have hker : LinearMap.ker (φ.domRestrict L) ≠ ⊥ := by
    intro hbot
    have hmem : (⟨A, hA⟩ : L) ∈ LinearMap.ker (φ.domRestrict L) := by
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply]; exact hφ
    rw [hbot, Submodule.mem_bot] at hmem
    exact hA0 (congrArg Subtype.val hmem)
  have h1 : 1 ≤ finrank K (LinearMap.ker (φ.domRestrict L)) := by
    rcases Nat.eq_zero_or_pos (finrank K (LinearMap.ker (φ.domRestrict L))) with h0 | h0
    · exact absurd (Submodule.finrank_eq_zero.mp h0) hker
    · exact h0
  omega

/-- **Theorem 1.4 (2), upper bound,** over an infinite field: a matrix space of dimension at most 3 has
`ncrk ≤ ⌊3 crk / 2⌋`. -/
theorem ncrk_le_of_finrank_le_three (X : Submodule K (Matrix p q K)) (hX : finrank K X ≤ 3) :
    ncrk X ≤ crk X + crk X / 2 := by
  rcases Nat.eq_zero_or_pos (crk X) with h0 | hpos
  · have := ncrk_add_s2_le (crk X) p q X rfl
    omega
  obtain ⟨a, b, L, hA, hcrk, hncrk, hdim⟩ := exists_normal_form_dim X
  -- the blocks `Q(L)`, `R(L)` have dimension at most 2, since they vanish at `diag(I_r, 0) ≠ 0`
  have hA0 := fromBlocks_one_ne_zero (K := K) (m := Fin b) (n := Fin a) hpos
  have hQ0 : blkQ (Matrix.fromBlocks (1 : Matrix (Fin (crk X)) (Fin (crk X)) K) 0 0
      (0 : Matrix (Fin b) (Fin a) K)) = 0 := Matrix.toBlocks_fromBlocks₁₂ _ _ _ _
  have hR0 : blkR (Matrix.fromBlocks (1 : Matrix (Fin (crk X)) (Fin (crk X)) K) 0 0
      (0 : Matrix (Fin b) (Fin a) K)) = 0 := Matrix.toBlocks_fromBlocks₂₁ _ _ _ _
  have hQd := finrank_map_add_one_le L blkQ hA hA0 hQ0
  have hRd := finrank_map_add_one_le L blkR hA hA0 hR0
  have hQ := ncrk_eq_crk_of_finrank_le_two (L.map blkQ) (by omega)
  have hR := ncrk_eq_crk_of_finrank_le_two (L.map blkR) (by omega)
  have hsum := crk_blkQ_add_crk_blkR_le L hA hcrk
  have hnQ := ncrk_le_add_ncrk_blkQ L hA hcrk
  have hnR := ncrk_le_add_ncrk_blkR L hA hcrk
  rw [hncrk] at hnQ hnR
  omega

end InfiniteField

section AnyField

variable (F : Type*) [Field F] {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

omit [DecidableEq p] [DecidableEq q] in
/-- Base change does not increase the dimension: `dim_K L_K ≤ dim_F L`. -/
theorem finrank_bc_le (K : Type*) [Field K] [Algebra F K] (L : Submodule F (Matrix p q F)) :
    finrank K (bc K L) ≤ finrank F L := by
  classical
  let bL := Module.finBasis F L
  have hle : bc K L ≤ Submodule.span K (Set.range fun i => (bL i : Matrix p q F).map (algebraMap F K)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨A, hA, rfl⟩
    have hA' : A = ∑ l, bL.repr ⟨A, hA⟩ l • (bL l : Matrix p q F) := by
      have := congrArg Subtype.val (bL.sum_repr ⟨A, hA⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    have hmap : A.map (algebraMap F K) =
        ∑ l, algebraMap F K (bL.repr ⟨A, hA⟩ l) • (bL l : Matrix p q F).map (algebraMap F K) := by
      conv_lhs => rw [hA']
      refine Matrix.ext fun r s => ?_
      simp [Matrix.sum_apply, map_sum, Algebra.smul_def]
    rw [SetLike.mem_coe]
    show A.map (algebraMap F K) ∈ _
    rw [hmap]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  exact (Submodule.finrank_mono hle).trans ((finrank_range_le_card (R := K) _).trans_eq (by simp))

/-- **Theorem 1.4 (1)** over every field `F`: if `dim_F L ≤ 2`, then `ncrk_F(L) = ncrk(L) = crk(L)`, with `ncrk`
and `crk` over `F̄`. -/
theorem ncrk_eq_crk_of_finrank_le_two_anyField (L : Submodule F (Matrix p q F)) (hL : finrank F L ≤ 2) :
    ncrk L = crk (bc (AlgebraicClosure F) L) ∧
      ncrk (bc (AlgebraicClosure F) L) = crk (bc (AlgebraicClosure F) L) := by
  have h := ncrk_eq_crk_of_finrank_le_two (bc (AlgebraicClosure F) L)
    ((finrank_bc_le F (AlgebraicClosure F) L).trans hL)
  exact ⟨(ncrk_bc_eq L).symm.trans h, h⟩

/-- **Theorem 1.4 (2), upper bound,** over every field `F`: if `dim_F L ≤ 3` and `r = crk(L)` (over `F̄`), then
`ncrk_F(L) ≤ ⌊3r/2⌋`. -/
theorem ncrk_le_of_finrank_le_three_anyField (L : Submodule F (Matrix p q F)) (hL : finrank F L ≤ 3) :
    ncrk L ≤ crk (bc (AlgebraicClosure F) L) + crk (bc (AlgebraicClosure F) L) / 2 := by
  have h := ncrk_le_of_finrank_le_three (bc (AlgebraicClosure F) L)
    ((finrank_bc_le F (AlgebraicClosure F) L).trans hL)
  rw [ncrk_bc_eq] at h
  exact h

end AnyField

end PaperIII

end
