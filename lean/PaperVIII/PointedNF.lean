module

public import PaperVIII.ResidualBound

/-!
# Paper VIII: the normal form of a space of linear maps at a given point

* `exists_normal_form_at` — for a linear map `A` of rank `k` there are bases in which `A = diag(I_k, 0)`.
* `nfLin Φ eV eW` — `B ↦` the matrix of `eW ∘ Φ(B) ∘ eV`; for a space `Φ(L)` with `rank Φ(B₀) = crk Φ(L)` and
  bases putting `Φ(B₀)` in normal form, `L.map (nfLin Φ eV eW)` is a matrix space in normal form with the same
  `crk` and `ncrk` as `Φ(L)` (`nfLin_crk`, `nfLin_ncrk`), and its blocks are read off from `Φ(B)`
  (`Qlin_nfLin`, `Rlin_nfLin`).
-/

@[expose] public section

namespace PaperVIII

open PaperIII Module Matrix

variable {K : Type*} [Field K]

/-- **Normal form at a given map:** if `rank A = k`, there are bases in which `A = diag(I_k, 0)`. -/
theorem exists_normal_form_at {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (A : V →ₗ[K] W) (k : ℕ)
    (hrank : finrank K (LinearMap.range A) = k) :
    ∃ (a b : ℕ) (eV : (Fin k ⊕ Fin a → K) ≃ₗ[K] V) (eW : W ≃ₗ[K] (Fin k ⊕ Fin b → K)),
      conj eV.symm eW A = Matrix.toLin' (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) K) 0 0 0 :
        Matrix (Fin k ⊕ Fin b) (Fin k ⊕ Fin a) K) := by
  obtain ⟨C, hKC⟩ := Submodule.exists_isCompl (LinearMap.ker A)
  obtain ⟨W', hRW⟩ := Submodule.exists_isCompl (LinearMap.range A)
  have hdimC : finrank K C = k := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hKC
    have h2 := LinearMap.finrank_range_add_finrank_ker A
    omega
  obtain ⟨fC, hfC⟩ : ∃ f : C →ₗ[K] LinearMap.range A, ∀ c : C, (f c : W) = A c :=
    ⟨LinearMap.codRestrict (LinearMap.range A) (A ∘ₗ C.subtype)
      (fun c => LinearMap.mem_range_self A c), fun c => rfl⟩
  have hinj : Function.Injective fC := by
    intro c c' h
    have h' : A ((c : V) - c') = 0 := by
      have := congrArg Subtype.val h
      rw [hfC, hfC] at this
      rw [map_sub, this, sub_self]
    have hmem : (c : V) - c' ∈ LinearMap.ker A ⊓ C :=
      Submodule.mem_inf.mpr ⟨h', C.sub_mem c.2 c'.2⟩
    rw [hKC.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
    exact Subtype.ext hmem
  have hsurj : Function.Surjective fC := by
    intro y
    obtain ⟨v, hv'⟩ := LinearMap.mem_range.mp y.2
    have hv : v ∈ LinearMap.ker A ⊔ C := by rw [hKC.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨k', hk, c, hc, rfl⟩ := Submodule.mem_sup.mp hv
    refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
    rw [hfC, ← hv', map_add, LinearMap.mem_ker.mp hk, zero_add]
  obtain ⟨eCR, heCR⟩ : ∃ e : C ≃ₗ[K] LinearMap.range A, ∀ c, e c = fC c :=
    ⟨LinearEquiv.ofBijective fC ⟨hinj, hsurj⟩, fun c => rfl⟩
  obtain ⟨eC⟩ : Nonempty (C ≃ₗ[K] (Fin k → K)) :=
    ⟨LinearEquiv.ofFinrankEq _ _ (by rw [hdimC, Module.finrank_fin_fun])⟩
  obtain ⟨eKer⟩ : Nonempty (LinearMap.ker A ≃ₗ[K] (Fin (finrank K (LinearMap.ker A)) → K)) :=
    ⟨LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun])⟩
  obtain ⟨eW'⟩ : Nonempty (W' ≃ₗ[K] (Fin (finrank K W') → K)) :=
    ⟨LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun])⟩
  obtain ⟨eV, heV⟩ : ∃ e : (Fin k ⊕ Fin (finrank K (LinearMap.ker A)) → K) ≃ₗ[K] V,
      ∀ x, e x = (eC.symm (x ∘ Sum.inl) : V) + (eKer.symm (x ∘ Sum.inr) : V) :=
    ⟨(LinearEquiv.sumArrowLequivProdArrow _ _ K K).trans
      ((eC.symm.prodCongr eKer.symm).trans (Submodule.prodEquivOfIsCompl C _ hKC.symm)),
      fun x => rfl⟩
  obtain ⟨eWinv, heWinv⟩ : ∃ e : (Fin k ⊕ Fin (finrank K W') → K) ≃ₗ[K] W,
      ∀ y, e y = (eCR (eC.symm (y ∘ Sum.inl)) : W) + (eW'.symm (y ∘ Sum.inr) : W) :=
    ⟨(LinearEquiv.sumArrowLequivProdArrow _ _ K K).trans
      (((eC.symm.trans eCR).prodCongr eW'.symm).trans (Submodule.prodEquivOfIsCompl _ _ hRW)),
      fun y => rfl⟩
  refine ⟨_, _, eV, eWinv.symm, LinearMap.ext fun x => ?_⟩
  have hAeV : A (eV x) = A (eC.symm (x ∘ Sum.inl)) := by
    rw [heV, map_add, LinearMap.mem_ker.mp (eKer.symm (x ∘ Sum.inr)).2, add_zero]
  have hW : eWinv (Sum.elim (x ∘ Sum.inl) 0) = A (eC.symm (x ∘ Sum.inl)) := by
    rw [heWinv, Sum.elim_comp_inl, Sum.elim_comp_inr, map_zero, Submodule.coe_zero, add_zero,
      heCR, hfC]
  have hlhs : conj eV.symm eWinv.symm A x = eWinv.symm (A (eV x)) := rfl
  rw [hlhs, hAeV, ← hW, LinearEquiv.symm_apply_apply, Matrix.toLin'_apply, Matrix.fromBlocks_mulVec]
  ext (i | i) <;> simp

section NF

variable {a b : Type*} {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] {k p q : ℕ}

/-- `B ↦` the matrix of `eW ∘ Φ(B) ∘ eV`. -/
@[irreducible] noncomputable def nfLin (Φ : Matrix a b K →ₗ[K] (V →ₗ[K] W)) (eV : (Fin k ⊕ Fin p → K) ≃ₗ[K] V)
    (eW : W ≃ₗ[K] (Fin k ⊕ Fin q → K)) :
    Matrix a b K →ₗ[K] Matrix (Fin k ⊕ Fin q) (Fin k ⊕ Fin p) K :=
  (Matrix.toLin' : Matrix (Fin k ⊕ Fin q) (Fin k ⊕ Fin p) K ≃ₗ[K] _).symm.toLinearMap ∘ₗ
    ((conj eV.symm eW).toLinearMap ∘ₗ Φ)

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem nfLin_mulVec (Φ : Matrix a b K →ₗ[K] (V →ₗ[K] W)) (eV : (Fin k ⊕ Fin p → K) ≃ₗ[K] V)
    (eW : W ≃ₗ[K] (Fin k ⊕ Fin q → K)) (B : Matrix a b K) (x : Fin k ⊕ Fin p → K) :
    nfLin Φ eV eW B *ᵥ x = eW (Φ B (eV x)) := by
  rw [← Matrix.toLin'_apply]
  simp only [nfLin, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem toLinSp_map_nfLin (Φ : Matrix a b K →ₗ[K] (V →ₗ[K] W)) (eV : (Fin k ⊕ Fin p → K) ≃ₗ[K] V)
    (eW : W ≃ₗ[K] (Fin k ⊕ Fin q → K)) (L : Submodule K (Matrix a b K)) :
    toLinSp (L.map (nfLin Φ eV eW)) = (L.map Φ).map (conj eV.symm eW).toLinearMap := by
  rw [nfLin, Submodule.map_comp, Submodule.map_comp]
  exact toLinSp_map_toLin'_symm _

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem nfLin_crk (Φ : Matrix a b K →ₗ[K] (V →ₗ[K] W)) (eV : (Fin k ⊕ Fin p → K) ≃ₗ[K] V)
    (eW : W ≃ₗ[K] (Fin k ⊕ Fin q → K)) (L : Submodule K (Matrix a b K)) :
    crk (L.map (nfLin Φ eV eW)) = lcrk (L.map Φ) := by
  rw [crk_eq_lcrk, toLinSp_map_nfLin, lcrk_map_arrowCongr]

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem nfLin_ncrk (Φ : Matrix a b K →ₗ[K] (V →ₗ[K] W)) (eV : (Fin k ⊕ Fin p → K) ≃ₗ[K] V)
    (eW : W ≃ₗ[K] (Fin k ⊕ Fin q → K)) (L : Submodule K (Matrix a b K)) :
    ncrk (L.map (nfLin Φ eV eW)) = lncrk (L.map Φ) := by
  rw [ncrk_eq_lncrk, toLinSp_map_nfLin, lncrk_map_arrowCongr]

omit [FiniteDimensional K V] [FiniteDimensional K W] in
/-- The `Q` block of the normal form: `Q(B) z = (eW Φ(B) eV (0, z))₁`. -/
theorem Qlin_nfLin (Φ : Matrix a b K →ₗ[K] (V →ₗ[K] W)) (eV : (Fin k ⊕ Fin p → K) ≃ₗ[K] V)
    (eW : W ≃ₗ[K] (Fin k ⊕ Fin q → K)) (B : Matrix a b K) (z : Fin p → K) :
    Qlin (nfLin Φ eV eW B) z = (eW (Φ B (eV (Sum.elim 0 z)))) ∘ Sum.inl := by
  rw [← nfLin_mulVec, mulVec_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, map_zero, zero_add]

omit [FiniteDimensional K V] [FiniteDimensional K W] in
/-- The `R` block of the normal form: `R(B) x = (eW Φ(B) eV (x, 0))₂`, when `S ≡ 0`. -/
theorem Rlin_nfLin (Φ : Matrix a b K →ₗ[K] (V →ₗ[K] W)) (eV : (Fin k ⊕ Fin p → K) ≃ₗ[K] V)
    (eW : W ≃ₗ[K] (Fin k ⊕ Fin q → K)) (B : Matrix a b K) (hS : (nfLin Φ eV eW B).toBlocks₂₂ = 0)
    (x : Fin k → K) :
    Rlin (nfLin Φ eV eW B) x = (eW (Φ B (eV (Sum.elim x 0)))) ∘ Sum.inr := by
  rw [← nfLin_mulVec, mulVec_inr _ hS, Sum.elim_comp_inl]

omit [FiniteDimensional K V] [FiniteDimensional K W] in
/-- At the base point: `eW Φ(B₀) eV x = (x₁, 0)`. -/
theorem nfLin_base (Φ : Matrix a b K →ₗ[K] (V →ₗ[K] W)) (eV : (Fin k ⊕ Fin p → K) ≃ₗ[K] V)
    (eW : W ≃ₗ[K] (Fin k ⊕ Fin q → K)) {B₀ : Matrix a b K}
    (h : conj eV.symm eW (Φ B₀) = Matrix.toLin' (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) K) 0 0 0 :
      Matrix (Fin k ⊕ Fin q) (Fin k ⊕ Fin p) K)) (x : Fin k ⊕ Fin p → K) :
    eW (Φ B₀ (eV x)) = Sum.elim (x ∘ Sum.inl) 0 := by
  have := LinearMap.congr_fun h x
  rw [conj_apply, LinearEquiv.symm_symm, Matrix.toLin'_apply, Matrix.fromBlocks_mulVec] at this
  rw [this]
  ext (i | i) <;> simp

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem nfLin_base_mem (Φ : Matrix a b K →ₗ[K] (V →ₗ[K] W)) (eV : (Fin k ⊕ Fin p → K) ≃ₗ[K] V)
    (eW : W ≃ₗ[K] (Fin k ⊕ Fin q → K)) {B₀ : Matrix a b K}
    (h : conj eV.symm eW (Φ B₀) = Matrix.toLin' (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) K) 0 0 0 :
      Matrix (Fin k ⊕ Fin q) (Fin k ⊕ Fin p) K)) :
    nfLin Φ eV eW B₀ = Matrix.fromBlocks 1 0 0 0 := by
  apply Matrix.toLin'.injective
  simp only [nfLin, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact h

end NF

end PaperVIII

end
