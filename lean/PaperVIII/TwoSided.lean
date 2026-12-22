module

public import PaperVIII.PointedNF

/-!
# Paper VIII, Lemma 2.1: the simultaneous two-sided canonical form

For a matrix space `L` in normal form (`diag(I_r, 0) ∈ L`, `crk L = r`) over an infinite field, with
`r_Q = crk Q(L)` and `r_R = crk R(L)`:

* a point `B₀ ∈ L` where both `Q` and `R` attain their commutative ranks (Lemma 2.1 (1));
* normal forms `ψ_Q(L)` of `Q(L)` and `ψ_R(L)` of `R(L)` at `B₀` (Lemma 2.1 (2));
* the shared block: maps `τ` (injective) and `σ` (surjective) with `σ ∘ R(ψ_Q B) = Q(ψ_R B) ∘ τ` for every
  `B ∈ L` (`twoSided_setup`). In the paper's coordinates this is the block `R_{Q,1}`, which appears in
  `Q̃` and, with a sign, in `R̃`; it comes from the polarization `R(B₀) Q(B) + R(B) Q(B₀) = 0` of
  `R Q ≡ 0`.
-/

@[expose] public section

namespace PaperVIII

open PaperIII Module Matrix

variable {K : Type*} [Field K] {r : ℕ} {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype m] [DecidableEq m] in
/-- **Polarization of `R Q ≡ 0`:** `R(B₀) Q(B) + R(B) Q(B₀) = 0`. -/
theorem polarize [Infinite K] (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) {B₀ B : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K}
    (hB₀ : B₀ ∈ L) (hB : B ∈ L) (w : n → K) :
    Rlin B₀ (Qlin B w) + Rlin B (Qlin B₀ w) = 0 := by
  have hRQ : ∀ C ∈ L, ∀ v, Rlin C (Qlin C v) = 0 := fun C hC v => by
    have := (higher_id L hA hcrk hC).2 0
    rw [pow_zero, Matrix.mul_one] at this
    rw [Rlin_apply, Qlin_apply, Matrix.mulVec_mulVec, this, Matrix.zero_mulVec]
  have h := hRQ _ (L.add_mem hB₀ hB) w
  have h0 := hRQ B₀ hB₀
  have h1 := hRQ B hB
  simp only [map_add, LinearMap.add_apply, h0, h1, zero_add, add_zero] at h
  rw [add_comm]; exact h

section Data

variable {rQ rR a b a' b' : ℕ}

/-- `τ u = (eV'⁻¹ Q(B₀) eV (u, 0))₂`: the identification of the identity block of `Q̃` with columns of `R̃`. -/
noncomputable def tauOf (eV : (Fin rQ ⊕ Fin a → K) ≃ₗ[K] (n → K)) (eV' : (Fin rR ⊕ Fin a' → K) ≃ₗ[K] (Fin r → K))
    (B₀ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K) : (Fin rQ → K) →ₗ[K] (Fin a' → K) :=
  LinearMap.funLeft K K Sum.inr ∘ₗ eV'.symm.toLinearMap ∘ₗ Qlin B₀ ∘ₗ eV.toLinearMap ∘ₗ inlExt K rQ (Fin a)

omit [Fintype m] [DecidableEq m] in
theorem tauOf_apply (eV : (Fin rQ ⊕ Fin a → K) ≃ₗ[K] (n → K))
    (eV' : (Fin rR ⊕ Fin a' → K) ≃ₗ[K] (Fin r → K)) (B₀ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K) (u : Fin rQ → K) :
    tauOf eV eV' B₀ u = (eV'.symm (Qlin B₀ (eV (Sum.elim u 0)))) ∘ Sum.inr := rfl

/-- `σ y = −(eW' R(B₀) eW⁻¹ (0, y))₁`: the identification of rows of `Q̃` with the identity block of `R̃`. -/
noncomputable def sigmaOf (eW : (Fin r → K) ≃ₗ[K] (Fin rQ ⊕ Fin b → K)) (eW' : (m → K) ≃ₗ[K] (Fin rR ⊕ Fin b' → K))
    (B₀ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K) : (Fin b → K) →ₗ[K] (Fin rR → K) :=
  -(LinearMap.funLeft K K Sum.inl ∘ₗ eW'.toLinearMap ∘ₗ Rlin B₀ ∘ₗ eW.symm.toLinearMap ∘ₗ inrExt K rQ (Fin b))

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem sigmaOf_apply (eW : (Fin r → K) ≃ₗ[K] (Fin rQ ⊕ Fin b → K))
    (eW' : (m → K) ≃ₗ[K] (Fin rR ⊕ Fin b' → K)) (B₀ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K) (y : Fin b → K) :
    sigmaOf eW eW' B₀ y = -((eW' (Rlin B₀ (eW.symm (Sum.elim 0 y)))) ∘ Sum.inl) := rfl

variable [Infinite K] (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
  (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) {B₀ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K}
  (hB₀ : B₀ ∈ L) (eV : (Fin rQ ⊕ Fin a → K) ≃ₗ[K] (n → K)) (eW : (Fin r → K) ≃ₗ[K] (Fin rQ ⊕ Fin b → K))
  (eV' : (Fin rR ⊕ Fin a' → K) ≃ₗ[K] (Fin r → K)) (eW' : (m → K) ≃ₗ[K] (Fin rR ⊕ Fin b' → K))
  (hQnf : conj eV.symm eW (Qlin B₀) = Matrix.toLin' (Matrix.fromBlocks (1 : Matrix (Fin rQ) (Fin rQ) K) 0 0 0 :
    Matrix (Fin rQ ⊕ Fin b) (Fin rQ ⊕ Fin a) K))
  (hRnf : conj eV'.symm eW' (Rlin B₀) = Matrix.toLin' (Matrix.fromBlocks (1 : Matrix (Fin rR) (Fin rR) K) 0 0 0 :
    Matrix (Fin rR ⊕ Fin b') (Fin rR ⊕ Fin a') K))

include hA hcrk hB₀ in
omit [Fintype m] [DecidableEq m] in
theorem RQ_base : ∀ v, Rlin B₀ (Qlin B₀ v) = 0 := fun v => by
  have := (higher_id L hA hcrk hB₀).2 0
  rw [pow_zero, Matrix.mul_one] at this
  rw [Rlin_apply, Qlin_apply, Matrix.mulVec_mulVec, this, Matrix.zero_mulVec]

include hA hcrk hB₀ hQnf in
omit [Fintype m] [DecidableEq m] in
/-- `R(B₀) eW⁻¹ (0, (eW v)₂) = R(B₀) v`. -/
theorem R_split (v : Fin r → K) :
    Rlin B₀ (eW.symm (Sum.elim 0 ((eW v) ∘ Sum.inr))) = Rlin B₀ v := by
  have hbQ := nfLin_base Qlin eV eW hQnf
  have hW0 : ∀ x : Fin rQ → K, eW.symm (Sum.elim x 0) = Qlin B₀ (eV (Sum.elim x 0)) := fun x => by
    apply eW.injective
    rw [LinearEquiv.apply_symm_apply, hbQ, Sum.elim_comp_inl]
  have hv : eW.symm (Sum.elim 0 ((eW v) ∘ Sum.inr)) = v - eW.symm (Sum.elim ((eW v) ∘ Sum.inl) 0) := by
    apply eW.injective
    rw [LinearEquiv.apply_symm_apply, map_sub, LinearEquiv.apply_symm_apply]
    funext i
    cases i <;> simp
  rw [hv, map_sub, hW0, RQ_base L hA hcrk hB₀, sub_zero]

include hA hcrk hB₀ hRnf in
omit [Fintype m] [DecidableEq m] in
/-- `Q(B₀) w ∈ ker R(B₀) = eV'(0 ⊕ K^{a'})`. -/
theorem V_split (w : n → K) :
    Sum.elim (0 : Fin rR → K) ((eV'.symm (Qlin B₀ w)) ∘ Sum.inr) = eV'.symm (Qlin B₀ w) := by
  have h := nfLin_base Rlin eV' eW' hRnf (eV'.symm (Qlin B₀ w))
  rw [LinearEquiv.apply_symm_apply, RQ_base L hA hcrk hB₀, map_zero] at h
  funext i
  cases i with
  | inl i =>
    have := congrFun h (Sum.inl i)
    simp only [Pi.zero_apply, Sum.elim_inl, Function.comp_apply] at this
    rw [Sum.elim_inl, Pi.zero_apply]
    exact this
  | inr j => rfl

include hA hcrk hB₀ hQnf hRnf in
omit [Fintype m] [DecidableEq m] in
/-- **The shared block** (Lemma 2.1 (2)): `σ ∘ R(ψ_Q B) = Q(ψ_R B) ∘ τ` for `B ∈ L`. -/
theorem shared_block {B : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K} (hB : B ∈ L)
    (hS : (nfLin Qlin eV eW B).toBlocks₂₂ = 0) :
    sigmaOf eW eW' B₀ ∘ₗ Rlin (nfLin Qlin eV eW B) = Qlin (nfLin Rlin eV' eW' B) ∘ₗ tauOf eV eV' B₀ := by
  refine LinearMap.ext fun u => ?_
  have e1 : Rlin (nfLin Qlin eV eW B) u = (eW (Qlin B (eV (Sum.elim u 0)))) ∘ Sum.inr :=
    Rlin_nfLin Qlin eV eW B hS u
  have e2 : Qlin (nfLin Rlin eV' eW' B) (tauOf eV eV' B₀ u) =
      (eW' (Rlin B (Qlin B₀ (eV (Sum.elim u 0))))) ∘ Sum.inl := by
    rw [Qlin_nfLin Rlin eV' eW' B, tauOf_apply, V_split L hA hcrk hB₀ eV' eW' hRnf,
      LinearEquiv.apply_symm_apply]
  have e3 : sigmaOf eW eW' B₀ ((eW (Qlin B (eV (Sum.elim u 0)))) ∘ Sum.inr) =
      -((eW' (Rlin B₀ (Qlin B (eV (Sum.elim u 0))))) ∘ Sum.inl) := by
    rw [sigmaOf_apply, R_split L hA hcrk hB₀ eV eW hQnf]
  have e4 : Rlin B₀ (Qlin B (eV (Sum.elim u 0))) = -(Rlin B (Qlin B₀ (eV (Sum.elim u 0)))) :=
    eq_neg_of_add_eq_zero_left (polarize L hA hcrk hB₀ hB _)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, e1, e3, e2, e4, map_neg]
  funext i
  simp

include hA hcrk hB₀ hQnf hRnf in
omit [Fintype m] [DecidableEq m] in
theorem tauOf_injective : Function.Injective (tauOf eV eV' B₀) := by
  refine LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun u hu => ?_)
  rw [LinearMap.mem_ker, tauOf_apply] at hu
  have h0 : eV'.symm (Qlin B₀ (eV (Sum.elim u 0))) = 0 := by
    rw [← V_split L hA hcrk hB₀ eV' eW' hRnf, hu]; funext i; cases i <;> rfl
  have h1 : Qlin B₀ (eV (Sum.elim u 0)) = 0 := by
    rw [← LinearEquiv.apply_symm_apply eV' (Qlin B₀ (eV (Sum.elim u 0))), h0, map_zero]
  have h2 := nfLin_base Qlin eV eW hQnf (Sum.elim u 0)
  rw [h1, map_zero, Sum.elim_comp_inl] at h2
  funext i
  have := congrFun h2 (Sum.inl i)
  simpa using this.symm

include hA hcrk hB₀ hQnf hRnf in
omit [Fintype m] [DecidableEq m] in
theorem sigmaOf_surjective : Function.Surjective (sigmaOf eW eW' B₀) := by
  intro z
  refine ⟨(eW (eV' (Sum.elim (-z) 0))) ∘ Sum.inr, ?_⟩
  rw [sigmaOf_apply, R_split L hA hcrk hB₀ eV eW hQnf, nfLin_base Rlin eV' eW' hRnf, Sum.elim_comp_inl]
  funext i
  simp

end Data

omit [DecidableEq m] in
/-- **Lemma 2.1, the simultaneous two-sided canonical form.** -/
theorem twoSided_setup [Infinite K] (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) :
    ∃ (a b a' b' : ℕ)
      (ψQ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K]
        Matrix (Fin (crk (L.map blkQ)) ⊕ Fin b) (Fin (crk (L.map blkQ)) ⊕ Fin a) K)
      (ψR : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K]
        Matrix (Fin (crk (L.map blkR)) ⊕ Fin b') (Fin (crk (L.map blkR)) ⊕ Fin a') K)
      (τ : (Fin (crk (L.map blkQ)) → K) →ₗ[K] (Fin a' → K))
      (σ : (Fin b → K) →ₗ[K] (Fin (crk (L.map blkR)) → K)),
      Matrix.fromBlocks 1 0 0 0 ∈ L.map ψQ ∧ crk (L.map ψQ) = crk (L.map blkQ) ∧
      ncrk (L.map ψQ) = ncrk (L.map blkQ) ∧
      Matrix.fromBlocks 1 0 0 0 ∈ L.map ψR ∧ crk (L.map ψR) = crk (L.map blkR) ∧
      ncrk (L.map ψR) = ncrk (L.map blkR) ∧
      (∀ B ∈ L, σ ∘ₗ Rlin (ψQ B) = Qlin (ψR B) ∘ₗ τ) ∧
      Function.Injective τ ∧ Function.Surjective σ ∧
      crk (L.map blkQ) + b = r ∧ crk (L.map blkR) + a' = r := by
  have hQl : lcrk (L.map Qlin) = crk (L.map blkQ) := by rw [crk_eq_lcrk, toLinSp_map_blkQ]
  have hRl : lcrk (L.map Rlin) = crk (L.map blkR) := lcrk_Rlin L
  obtain ⟨B₀, hB₀, hQ₀, hR₀⟩ := exists_generic_lin2 L Qlin Rlin
  rw [hQl] at hQ₀
  rw [hRl] at hR₀
  obtain ⟨a, b, eV, eW, hQnf⟩ := exists_normal_form_at (Qlin B₀) _ hQ₀
  obtain ⟨a', b', eV', eW', hRnf⟩ := exists_normal_form_at (Rlin B₀) _ hR₀
  have hAQ : Matrix.fromBlocks 1 0 0 0 ∈ L.map (nfLin Qlin eV eW) := ⟨B₀, hB₀, nfLin_base_mem Qlin eV eW hQnf⟩
  have hcQ : crk (L.map (nfLin Qlin eV eW)) = crk (L.map blkQ) := by rw [nfLin_crk, hQl]
  have hnQ : ncrk (L.map (nfLin Qlin eV eW)) = ncrk (L.map blkQ) := by
    rw [nfLin_ncrk, ncrk_eq_lncrk, toLinSp_map_blkQ]
  have hAR : Matrix.fromBlocks 1 0 0 0 ∈ L.map (nfLin Rlin eV' eW') :=
    ⟨B₀, hB₀, nfLin_base_mem Rlin eV' eW' hRnf⟩
  have hcR : crk (L.map (nfLin Rlin eV' eW')) = crk (L.map blkR) := by rw [nfLin_crk, hRl]
  have hnR : ncrk (L.map (nfLin Rlin eV' eW')) = ncrk (L.map blkR) := by
    rw [nfLin_ncrk, ncrk_eq_lncrk, toLinSp_map_blkR]
  have hsh : ∀ B ∈ L, sigmaOf eW eW' B₀ ∘ₗ Rlin (nfLin Qlin eV eW B) =
      Qlin (nfLin Rlin eV' eW' B) ∘ₗ tauOf eV eV' B₀ := fun B hB =>
    shared_block L hA hcrk hB₀ eV eW eV' eW' hQnf hRnf hB
      (higher_id (L.map (nfLin Qlin eV eW)) hAQ hcQ ⟨B, hB, rfl⟩).1
  have hτ := tauOf_injective L hA hcrk hB₀ eV eW eV' eW' hQnf hRnf
  have hσ := sigmaOf_surjective L hA hcrk hB₀ eV eW eV' eW' hQnf hRnf
  exact ⟨a, b, a', b', nfLin Qlin eV eW, nfLin Rlin eV' eW', tauOf eV eV' B₀, sigmaOf eW eW' B₀,
    hAQ, hcQ, hnQ, hAR, hcR, hnR, hsh, hτ, hσ, card_add_of_equiv eW, card_add_of_equiv eV'.symm⟩

end PaperVIII

end
