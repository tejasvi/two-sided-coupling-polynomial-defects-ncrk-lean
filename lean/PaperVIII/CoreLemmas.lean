module

public import PaperVIII.TwoSided

/-!
# Paper VIII: auxiliary facts for the proof of Theorem 1.1

* `Realizes K c n` — some matrix space over `K` has `crk = c` and `ncrk ≥ n`.
* `exists_param` — an injective parametrization `K^{dim S} → V` of a subspace `S`.
* `lcrk_map_eq_of_rank_eq` — two linear families with equal ranks at every point of `L` have the same `crk`.
* `lncrk_restrict_ge`, `lncrk_quot_ge` — the blocks of a minimal compression `(U, Y)` of `X`: `X|_U` has
  `ncrk ≥ dim Y`, and `X|_C mod Y` (`C` a complement of `U`) has `ncrk ≥ codim U`.
-/

@[expose] public section

namespace PaperVIII

open PaperIII Module Matrix

variable {K : Type*} [Field K]

/-- Some matrix space over `K` has commutative rank `c` and non-commutative rank at least `n`. -/
def Realizes (K : Type*) [Field K] (c n : ℕ) : Prop :=
  ∃ (p q : ℕ) (X : Submodule K (Matrix (Fin p) (Fin q) K)), crk X = c ∧ n ≤ ncrk X

theorem Realizes.mono {c n n' : ℕ} (h : Realizes K c n) (hn : n' ≤ n) : Realizes K c n' := by
  obtain ⟨p, q, X, h1, h2⟩ := h
  exact ⟨p, q, X, h1, hn.trans h2⟩

theorem realizes_lin {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (X : Submodule K (V →ₗ[K] W)) :
    Realizes K (lcrk X) (lncrk X) :=
  ⟨_, _, toMatSp X, crk_toMatSp X, (ncrk_toMatSp X).ge⟩

theorem realizes_mat {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q] (X : Submodule K (Matrix p q K)) :
    Realizes K (crk X) (ncrk X) := by
  have := realizes_lin (toLinSp X)
  rwa [← crk_eq_lcrk, ← ncrk_eq_lncrk] at this

section Lin

variable {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

omit [FiniteDimensional K V] in
theorem lcrk_le_finrank_cod (X : Submodule K (V →ₗ[K] W)) : lcrk X ≤ finrank K W := by
  obtain ⟨f, -, hf⟩ := exists_rank_eq_lcrk X
  rw [← hf]; exact Submodule.finrank_le _

omit [FiniteDimensional K W] in
/-- An injective parametrization `K^{dim S} → V` of a subspace `S`. -/
theorem exists_param (S : Submodule K V) :
    ∃ j : (Fin (finrank K S) → K) →ₗ[K] V, Function.Injective j ∧ LinearMap.range j = S := by
  refine ⟨S.subtype ∘ₗ (Module.finBasis K S).equivFun.symm.toLinearMap, ?_, ?_⟩
  · exact S.injective_subtype.comp (Module.finBasis K S).equivFun.symm.injective
  · rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]

omit [FiniteDimensional K V] [FiniteDimensional K W] in
/-- `dim f(Z) = dim g(Z)` when `ker f = ker g`. -/
theorem finrank_map_eq_of_ker_eq {W' : Type*} [AddCommGroup W'] [Module K W'] (f : V →ₗ[K] W)
    (g : V →ₗ[K] W') (h : LinearMap.ker f = LinearMap.ker g) (Z : Submodule K V) [FiniteDimensional K Z] :
    finrank K (Z.map f) = finrank K (Z.map g) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict Z)
  have h2 := LinearMap.finrank_range_add_finrank_ker (g.domRestrict Z)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1 h2
  rw [h] at h1
  omega

omit [FiniteDimensional K W] in
/-- **The restricted block of a minimal compression:** for a minimal compression `(U, Y)` of `X` and an
injective `j` with image `U`, `ncrk (X ∘ j) ≥ dim Y`. -/
theorem lncrk_restrict_ge (X : Submodule K (V →ₗ[K] W)) {U : Submodule K V} {Y : Submodule K W}
    (hmin : finrank K Y + (finrank K V - finrank K U) = lncrk X) {d : ℕ}
    (j : (Fin d → K) →ₗ[K] V) (hj : Function.Injective j) (hjU : LinearMap.range j = U) :
    finrank K Y ≤ lncrk (X.map (LinearMap.lcomp K W j)) := by
  obtain ⟨U', Y', hc', hsz⟩ := exists_min_comp (X.map (LinearMap.lcomp K W j))
  have hcX : LIsComp X (U'.map j) Y' := by
    rintro f hf _ ⟨u, hu, rfl⟩
    exact hc' _ ⟨f, hf, rfl⟩ u hu
  have hle := lncrk_le hcX
  rw [finrank_map_of_injective hj] at hle
  have hdU : finrank K U = d := by rw [← hjU, LinearMap.finrank_range_of_inj hj, Module.finrank_fin_fun]
  have hUV : finrank K U ≤ finrank K V := Submodule.finrank_le U
  have hU'd : finrank K U' ≤ d := by
    have := Submodule.finrank_le U'; rwa [Module.finrank_fin_fun] at this
  rw [Module.finrank_fin_fun] at hsz
  omega

/-- **The quotient block of a minimal compression:** for a minimal compression `(U, Y)` of `X` and an
injective `j` whose image is a complement of `U`, `ncrk (Y.mkQ ∘ X ∘ j) ≥ codim U`. -/
theorem lncrk_quot_ge (X : Submodule K (V →ₗ[K] W)) {U : Submodule K V} {Y : Submodule K W}
    (hc : LIsComp X U Y) (hmin : finrank K Y + (finrank K V - finrank K U) = lncrk X) {d : ℕ}
    (j : (Fin d → K) →ₗ[K] V) (hj : Function.Injective j) (hjC : IsCompl U (LinearMap.range j)) :
    finrank K V - finrank K U ≤
      lncrk ((X.map (LinearMap.lcomp K W j)).map (LinearMap.llcomp K (Fin d → K) W (W ⧸ Y) Y.mkQ)) := by
  set X'' := (X.map (LinearMap.lcomp K W j)).map (LinearMap.llcomp K (Fin d → K) W (W ⧸ Y) Y.mkQ)
  obtain ⟨U', Y', hc', hsz⟩ := exists_min_comp X''
  have hcX : LIsComp X (U ⊔ U'.map j) (Y'.comap Y.mkQ) := by
    intro f hf x hx
    obtain ⟨u, hu, c, ⟨u', hu', rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
    rw [Submodule.mem_comap, map_add, map_add]
    refine Y'.add_mem ?_ ?_
    · rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Y).mpr (hc f hf u hu)]; exact Y'.zero_mem
    · exact hc' _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩ u' hu'
  have hle := lncrk_le hcX
  have hdC : finrank K (LinearMap.range j) = d := by
    rw [LinearMap.finrank_range_of_inj hj, Module.finrank_fin_fun]
  have hsup : finrank K (U ⊔ U'.map j : Submodule K V) = finrank K U + finrank K U' := by
    have := Submodule.finrank_sup_add_finrank_inf_eq U (U'.map j)
    have hinf : U ⊓ U'.map j = ⊥ := by
      refine eq_bot_iff.mpr fun x hx => ?_
      have hx' : x ∈ U ⊓ LinearMap.range j :=
        Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp hx).1, LinearMap.map_le_range (Submodule.mem_inf.mp hx).2⟩
      rwa [hjC.inf_eq_bot] at hx'
    rw [hinf, finrank_bot, add_zero, finrank_map_of_injective hj] at this
    exact this
  have hYc : finrank K (Y'.comap Y.mkQ) = finrank K Y' + finrank K Y := by
    have h := LinearMap.finrank_range_add_finrank_ker (Y.mkQ.domRestrict (Y'.comap Y.mkQ))
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
      Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective Y)] at h
    have h2 : finrank K (Y.comap (Y'.comap Y.mkQ).subtype) = finrank K Y := by
      rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_eq_right.mpr]
      intro y hy
      rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Y).mpr hy]
      exact Y'.zero_mem
    omega
  have hUC : finrank K U + d = finrank K V := by
    rw [← hdC, Submodule.finrank_add_eq_of_isCompl hjC]
  have hU'd : finrank K U' ≤ d := by
    have := Submodule.finrank_le U'; rwa [Module.finrank_fin_fun] at this
  rw [Module.finrank_fin_fun] at hsz
  omega

end Lin

/-- Equal ranks at every point of `L` give equal commutative ranks. -/
theorem lcrk_map_eq_of_rank_eq {E V₁ W₁ V₂ W₂ : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup W₁] [Module K W₁] [FiniteDimensional K W₁]
    [AddCommGroup V₂] [Module K V₂] [AddCommGroup W₂] [Module K W₂] [FiniteDimensional K W₂]
    (L : Submodule K E) (Φ₁ : E →ₗ[K] (V₁ →ₗ[K] W₁)) (Φ₂ : E →ₗ[K] (V₂ →ₗ[K] W₂))
    (h : ∀ B ∈ L, finrank K (LinearMap.range (Φ₁ B)) = finrank K (LinearMap.range (Φ₂ B))) :
    lcrk (L.map Φ₁) = lcrk (L.map Φ₂) := by
  apply le_antisymm
  · obtain ⟨B, hB, hr⟩ := exists_rank_eq_lcrk_map L Φ₁
    rw [← hr, h B hB]; exact rank_le_lcrk_map Φ₂ hB
  · obtain ⟨B, hB, hr⟩ := exists_rank_eq_lcrk_map L Φ₂
    rw [← hr, ← h B hB]; exact rank_le_lcrk_map Φ₁ hB

end PaperVIII

end
