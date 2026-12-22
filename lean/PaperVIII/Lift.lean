module

public import PaperVIII.Core

/-!
# Paper VIII: linear algebra for the lift of Section 4, part (2)

* `mulVec_perp_of_tr` — if `Nᵀ(U) ⊆ Y` then `N(perp Y) ⊆ perp U` (`perp` is the orthogonal complement for the
  dot product, `PaperIII/Transpose.lean`).
* `finrank_restrict_perp` — if `Nᵀ(U) ⊆ Y` and `C` is a complement of `perp Y`, then the map `C → K^p ⧸ perp U`,
  `c ↦ [N c]`, has rank `dim Nᵀ(U)`.
* `finrank_map_sup_ge` — for `f(C₂) ⊆ Z₀`: `dim f(C₁ ⊔ C₂) ≥ dim [f(C₁)]_{Z₀} + dim f(C₂)` (block-triangular rank
  bound).
* `isCompl_lift` — `jU(S) ⊕ (C₁ ⊔ jU(T)) = V` when `S ⊕ T` is the domain of an injective `jU` with range `U₁`
  and `U₁ ⊕ C₁ = V`.
-/

@[expose] public section

namespace PaperVIII

open PaperIII Module Matrix

variable {K : Type*} [Field K]

/-- **Transposing a compression:** if `Nᵀ(U) ⊆ Y`, then `N(perp Y) ⊆ perp U`. -/
theorem mulVec_perp_of_tr {p d : Type*} [Fintype p] [Fintype d] (N : Matrix p d K) {U : Submodule K (p → K)}
    {Y : Submodule K (d → K)} (h : ∀ u ∈ U, Nᵀ *ᵥ u ∈ Y) {y : d → K} (hy : y ∈ perp Y) : N *ᵥ y ∈ perp U := by
  rw [mem_perp] at hy ⊢
  intro u hu
  have e : y ⬝ᵥ (Nᵀ *ᵥ u) = (N *ᵥ y) ⬝ᵥ u := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [← e]
  exact hy _ (h u hu)

/-- The orthogonal complement is antitone. -/
theorem perp_anti {d : Type*} [Fintype d] {Z Y : Submodule K (d → K)} (h : Z ≤ Y) : perp Y ≤ perp Z := by
  intro y hy
  rw [mem_perp] at hy ⊢
  exact fun u hu => hy u (h hu)

/-- `finrank` of `S.comap C.subtype` is that of `C ⊓ S`. -/
theorem finrank_comap_subtype {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (C S : Submodule K V) : finrank K (S.comap C.subtype) = finrank K (C ⊓ S : Submodule K V) := by
  rw [← Submodule.map_comap_subtype, finrank_map_of_injective C.injective_subtype]

/-- **The rank of `C → K^p ⧸ perp U`, `c ↦ [N c]`** is `dim Nᵀ(U)`, when `Nᵀ(U) ⊆ Y` and `C` is a complement of
`perp Y`. -/
theorem finrank_restrict_perp {p d : Type*} [Fintype p] [Fintype d] [DecidableEq d] (N : Matrix p d K)
    {U : Submodule K (p → K)} {Y : Submodule K (d → K)} (h : ∀ u ∈ U, Nᵀ *ᵥ u ∈ Y)
    {C : Submodule K (d → K)} (hC : IsCompl (perp Y) C) :
    finrank K (LinearMap.range ((perp U).mkQ ∘ₗ N.mulVecLin ∘ₗ C.subtype)) =
      finrank K (U.map Nᵀ.mulVecLin) := by
  classical
  set Z := U.map Nᵀ.mulVecLin with hZ
  have hZY : Z ≤ Y := by
    rintro _ ⟨u, hu, rfl⟩
    exact h u hu
  -- the kernel is `C ⊓ perp Z`
  have hker : LinearMap.ker ((perp U).mkQ ∘ₗ N.mulVecLin ∘ₗ C.subtype) = (perp Z).comap C.subtype := by
    ext ⟨c, hc⟩
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Matrix.mulVecLin_apply]
    rw [mem_perp, mem_perp]
    constructor
    · rintro hN _ ⟨u, hu, rfl⟩
      have e : c ⬝ᵥ (Nᵀ *ᵥ u) = (N *ᵥ c) ⬝ᵥ u := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [Matrix.mulVecLin_apply]
      rw [e]
      exact hN u hu
    · intro hz u hu
      have e : c ⬝ᵥ (Nᵀ *ᵥ u) = (N *ᵥ c) ⬝ᵥ u := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [← e]
      exact hz _ ⟨u, hu, rfl⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker ((perp U).mkQ ∘ₗ N.mulVecLin ∘ₗ C.subtype)
  rw [hker, finrank_comap_subtype] at h1
  -- `C ⊔ perp Z = ⊤`
  have hsup : C ⊔ perp Z = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← hC.sup_eq_top, sup_comm]
    exact sup_le_sup_left (perp_anti hZY) C
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq C (perp Z)
  rw [hsup, finrank_top] at h2
  have h3 := finrank_perp Z
  have h4 : finrank K (d → K) = Fintype.card d := Module.finrank_fintype_fun_eq_card K
  omega

/-- **Block-triangular rank bound:** if `f(C₂) ⊆ Z₀`, then `dim f(C₁ ⊔ C₂) ≥ dim [f(C₁)]_{Z₀} + dim f(C₂)`. -/
theorem finrank_map_sup_ge {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (f : V →ₗ[K] W) (C₁ C₂ : Submodule K V) (Z₀ : Submodule K W)
    (h : C₂.map f ≤ Z₀) :
    finrank K ((C₁.map f).map Z₀.mkQ) + finrank K (C₂.map f) ≤ finrank K ((C₁ ⊔ C₂).map f) := by
  set S := (C₁ ⊔ C₂).map f with hS
  have hS' : S = C₁.map f ⊔ C₂.map f := Submodule.map_sup C₁ C₂ f
  have h1 := finrank_map_mkQ_add S Z₀
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq S Z₀
  have h3 : finrank K ((C₁.map f).map Z₀.mkQ) ≤ finrank K (S.map Z₀.mkQ) :=
    Submodule.finrank_mono (Submodule.map_mono (by rw [hS']; exact le_sup_left))
  have h4 : finrank K (C₂.map f) ≤ finrank K (S ⊓ Z₀ : Submodule K W) :=
    Submodule.finrank_mono (le_inf (by rw [hS']; exact le_sup_right) h)
  omega

/-- **The complement of the lifted compression:** if `jU` is injective with range `U₁`, `IsCompl U₁ C₁` and
`IsCompl S T` in the domain of `jU`, then `IsCompl (S.map jU) (C₁ ⊔ T.map jU)`. -/
theorem isCompl_lift {D V : Type*} [AddCommGroup D] [Module K D] [AddCommGroup V] [Module K V]
    (jU : D →ₗ[K] V) (hjU : Function.Injective jU) {U₁ C₁ : Submodule K V} (hU₁ : LinearMap.range jU = U₁)
    (hUC : IsCompl U₁ C₁) {S T : Submodule K D} (hST : IsCompl S T) :
    IsCompl (S.map jU) (C₁ ⊔ T.map jU) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxS hxC
    obtain ⟨s, hs, rfl⟩ := hxS
    obtain ⟨c, hc, y, ⟨t, ht, rfl⟩, hcy⟩ := Submodule.mem_sup.mp hxC
    -- `c = jU (s - t)` lies in `U₁ ⊓ C₁ = ⊥`
    have hc0 : c = jU (s - t) := by rw [map_sub, ← hcy]; abel
    have hcU : c ∈ U₁ := by rw [hc0, ← hU₁]; exact LinearMap.mem_range_self jU _
    have hcz : c = 0 := (Submodule.disjoint_def.mp hUC.disjoint) c hcU hc
    rw [hcz] at hc0
    have hst : s - t = 0 := hjU (by rw [← hc0, map_zero])
    have hst' : s = t := sub_eq_zero.mp hst
    have hs0 : s = 0 := (Submodule.disjoint_def.mp hST.disjoint) s hs (hst' ▸ ht)
    rw [hs0, map_zero]
  · rw [codisjoint_iff]
    have hU : S.map jU ⊔ T.map jU = U₁ := by
      rw [← Submodule.map_sup, hST.sup_eq_top, Submodule.map_top, hU₁]
    calc S.map jU ⊔ (C₁ ⊔ T.map jU) = (S.map jU ⊔ T.map jU) ⊔ C₁ := by
          rw [sup_comm C₁, ← sup_assoc]
      _ = ⊤ := by rw [hU, hUC.sup_eq_top]

end PaperVIII

end
