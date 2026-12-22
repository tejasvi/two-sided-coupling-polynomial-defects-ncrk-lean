module

public import PaperVIII.CoreLemmas

/-!
# Paper VIII, Theorem 1.1: the combinatorial core

For a matrix space `L` in normal form (`diag(I_r, 0) ∈ L`, `crk L = r`) over an infinite field, the
two-sided canonical form (Lemma 2.1), a minimal compression `(p₁, q₁)` of the shared block `R_{Q,1}`, and
the residual bounds (the first inequality of Paper VI, Lemma 3.1 (1), in residual form) on `Q̃` and on `R̃` give matrix spaces with the following
commutative ranks and lower bounds on the non-commutative ranks (`core_numbers`), with `n_Q = ncrk Q(L)`,
`n_R = ncrk R(L)`:

* `Q(L)`: `(r_Q, n_Q)`; `R(L)`: `(r_R, n_R)`; `r_Q + r_R ≤ r`, `ncrk L ≤ r + n_Q`, `ncrk L ≤ r + n_R`;
* covering `Q̃`: `n_Q + r_R ≤ r + p₁ + q₁`;
* the two blocks of the minimal compression of `R_{Q,1}`: `(u₁, p₁)` and `(v₁, q₁)`;
* inside `Q̃` (display (6)): `(c_{QQ}, n_Q − r_Q)` and the residual `(c₄, n_Q − r_Q)` with
  `c₄ + c_{QQ} + 2 v₁ ≤ r_Q + q₁`;
* inside `R̃` (display (7)): `(c_{R21}, n_R − r_R)` and the residual `(c₅, n_R − r_R)` with
  `c₅ + c_{R21} + 2 u₁ ≤ r_R + p₁`.
-/

@[expose] public section

namespace PaperVIII

open PaperIII Module Matrix

variable {K : Type*} [Field K]

theorem lcrk_le_finrank_dom {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (X : Submodule K (V →ₗ[K] W)) :
    lcrk X ≤ finrank K V := by
  obtain ⟨f, -, hf⟩ := exists_rank_eq_lcrk X
  rw [← hf]; exact LinearMap.finrank_range_le f

theorem crk_le_rows {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q] (X : Submodule K (Matrix p q K)) :
    crk X ≤ Fintype.card p := by
  rw [crk_eq_lcrk]
  exact (lcrk_le_finrank_cod _).trans_eq (Module.finrank_fintype_fun_eq_card K)

theorem crk_le_cols {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q] (X : Submodule K (Matrix p q K)) :
    crk X ≤ Fintype.card q := by
  rw [crk_eq_lcrk]
  exact (lcrk_le_finrank_dom _).trans_eq (Module.finrank_fintype_fun_eq_card K)

/-- `dim σ⁻¹(Y) = dim Y + dim ker σ` for surjective `σ`. -/
theorem finrank_comap_of_surjective {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] (σ : V →ₗ[K] W) (hσ : Function.Surjective σ) (Y : Submodule K W) :
    finrank K (Y.comap σ) = finrank K Y + finrank K (LinearMap.ker σ) := by
  have h := LinearMap.finrank_range_add_finrank_ker (σ.domRestrict (Y.comap σ))
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.map_comap_eq_of_surjective hσ] at h
  have h2 : finrank K ((LinearMap.ker σ).comap (Y.comap σ).subtype) = finrank K (LinearMap.ker σ) := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_eq_right.mpr]
    intro x hx
    rw [Submodule.mem_comap, LinearMap.mem_ker.mp hx]
    exact Y.zero_mem
  omega

variable [Infinite K] {r : ℕ} {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **The combinatorial core of Theorem 1.1** (see the module docstring). -/
theorem core_numbers (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) :
    ∃ (rQ rR nQ nR p₁ q₁ u₁ v₁ cQQ c₄ cR21 c₅ : ℕ),
      rQ = crk (L.map blkQ) ∧ rR = crk (L.map blkR) ∧ rQ + rR ≤ r ∧ ncrk L ≤ r + nQ ∧ ncrk L ≤ r + nR ∧
      Realizes K rQ nQ ∧ Realizes K rR nR ∧
      nQ + rR ≤ r + p₁ + q₁ ∧
      Realizes K u₁ p₁ ∧ Realizes K v₁ q₁ ∧ u₁ ≤ rR ∧ v₁ ≤ q₁ ∧ q₁ ≤ rQ ∧
      Realizes K cQQ (nQ - rQ) ∧ Realizes K c₄ (nQ - rQ) ∧ c₄ + cQQ + 2 * v₁ ≤ rQ + q₁ ∧ cQQ ≤ rQ ∧
      Realizes K cR21 (nR - rR) ∧ Realizes K c₅ (nR - rR) ∧ c₅ + cR21 + 2 * u₁ ≤ rR + p₁ ∧
        cR21 ≤ rR := by
  classical
  obtain ⟨a, b, a', b', ψQ, ψR, τ, σ, hAQ, hcQ, hnQ, hAR, hcR, hnR, hsh, hτ, hσ, hb, ha'⟩ :=
    twoSided_setup L hA hcrk
  -- the shared block `sh(B) = Q(ψ_R B) ∘ τ = σ ∘ R(ψ_Q B)`
  let sh := precompLin (Qlin ∘ₗ ψR) τ
  have hshL : ∀ B ∈ L, σ ∘ₗ Rlin (ψQ B) = sh B := fun B hB => hsh B hB
  -- a minimal compression `(U₁, Y₁)` of the shared block, a complement `C₁`, parametrizations
  obtain ⟨U₁, Y₁, hc₁, hmin₁⟩ := exists_min_comp (L.map sh)
  obtain ⟨C₁, hUC₁⟩ := Submodule.exists_isCompl U₁
  obtain ⟨jU, hjU, hjUr⟩ := exists_param U₁
  obtain ⟨jC, hjC, hjCr⟩ := exists_param C₁
  obtain ⟨jY, hjY, hjYr⟩ := exists_param Y₁
  have hdimV : finrank K (Fin (crk (L.map blkQ)) → K) = crk (L.map blkQ) := Module.finrank_fin_fun K
  have hUC : finrank K U₁ + finrank K C₁ = crk (L.map blkQ) := by
    rw [Submodule.finrank_add_eq_of_isCompl hUC₁, hdimV]
  -- the two blocks of the minimal compression
  have hp₁ := lncrk_restrict_ge (L.map sh) hmin₁ jU hjU hjUr
  have hq₁ := lncrk_quot_ge (L.map sh) hc₁ hmin₁ jC hjC (by rw [hjCr]; exact hUC₁)
  rw [hdimV] at hq₁
  have hu₁R : lcrk ((L.map sh).map (LinearMap.lcomp K (Fin (crk (L.map blkR)) → K) jU)) ≤
      crk (L.map blkR) := (lcrk_le_finrank_cod _).trans_eq (Module.finrank_fin_fun K)
  have hv₁q : lcrk (((L.map sh).map (LinearMap.lcomp K (Fin (crk (L.map blkR)) → K) jC)).map
      (LinearMap.llcomp K (Fin (finrank K C₁) → K) (Fin (crk (L.map blkR)) → K)
        ((Fin (crk (L.map blkR)) → K) ⧸ Y₁) Y₁.mkQ)) ≤ crk (L.map blkQ) - finrank K U₁ := by
    refine (lcrk_le_finrank_dom _).trans ?_
    rw [Module.finrank_fin_fun]; omega
  -- (5): covering `Q̃`
  set Y := Y₁.comap σ with hYdef
  have hσker : finrank K (LinearMap.ker σ) + crk (L.map blkR) = b := by
    have h := LinearMap.finrank_range_add_finrank_ker σ
    rw [LinearMap.range_eq_top.mpr hσ, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
    omega
  have hYdim : finrank K Y = finrank K Y₁ + finrank K (LinearMap.ker σ) :=
    finrank_comap_of_surjective σ hσ Y₁
  have hRY : ∀ X ∈ L.map ψQ, ∀ u ∈ U₁, Rlin X u ∈ Y := by
    rintro _ ⟨B, hB, rfl⟩ u hu
    show σ (Rlin (ψQ B) u) ∈ Y₁
    rw [← LinearMap.comp_apply, hshL B hB]
    exact hc₁ _ ⟨B, hB, rfl⟩ u hu
  have hE3 : ncrk (L.map blkQ) + crk (L.map blkR) ≤ r + finrank K Y₁ + (crk (L.map blkQ) - finrank K U₁) := by
    have h1 := ncrk_le_add_ncrk_blkR (L.map ψQ) hAQ hcQ
    have h2 : ncrk ((L.map ψQ).map blkR) = lncrk ((L.map ψQ).map Rlin) := by
      rw [ncrk_eq_lncrk, toLinSp_map_blkR]
    have h3 : lncrk ((L.map ψQ).map Rlin) ≤ finrank K Y + (crk (L.map blkQ) - finrank K U₁) := by
      have := lncrk_le (X := (L.map ψQ).map Rlin) (U := U₁) (Y := Y) (by
        rintro _ ⟨X, hX, rfl⟩ u hu; exact hRY X hX u hu)
      rwa [hdimV] at this
    rw [hnQ] at h1
    omega
  -- (6): the residual of `R_Q` inside `Q̃`
  have hRU : ∀ X ∈ L.map ψQ, ∀ u ∈ LinearMap.range jU, Rlin X u ∈ Y := by
    intro X hX u hu; rw [hjUr] at hu; exact hRY X hX u hu
  have hE4 := lcrk_resR_le (L.map ψQ) hAQ hcQ jU hRU (C := C₁) (by rw [hjUr]; exact hUC₁)
  have hcov4 := ncrk_le_add_lncrk_resR (L.map ψQ) hAQ hcQ jU hjU
  have hQQ := ncrk_le_add_ncrk_blkQ (L.map ψQ) hAQ hcQ
  rw [hnQ] at hcov4 hQQ
  have hv₁ : lcrk ((L.map ψQ).map (postcompLin (precompLin Rlin C₁.subtype) Y.mkQ)) =
      lcrk (((L.map sh).map (LinearMap.lcomp K (Fin (crk (L.map blkR)) → K) jC)).map
        (LinearMap.llcomp K (Fin (finrank K C₁) → K) (Fin (crk (L.map blkR)) → K)
          ((Fin (crk (L.map blkR)) → K) ⧸ Y₁) Y₁.mkQ)) := by
    rw [← Submodule.map_comp, ← Submodule.map_comp, ← Submodule.map_comp]
    refine lcrk_map_eq_of_rank_eq L _ _ fun B hB => ?_
    simp only [LinearMap.comp_apply, postcompLin_apply, precompLin_apply, LinearMap.lcomp_apply',
      LinearMap.llcomp_apply']
    have e1 : LinearMap.range (Y.mkQ ∘ₗ Rlin (ψQ B) ∘ₗ C₁.subtype) = (C₁.map (Rlin (ψQ B))).map Y.mkQ := by
      simp only [LinearMap.range_comp, Submodule.range_subtype]
    have e2 : LinearMap.range (Y₁.mkQ ∘ₗ sh B ∘ₗ jC) = (C₁.map (Rlin (ψQ B))).map (Y₁.mkQ ∘ₗ σ) := by
      rw [← hshL B hB]
      simp only [LinearMap.range_comp, hjCr, Submodule.map_comp]
    have hker : LinearMap.ker Y.mkQ = LinearMap.ker (Y₁.mkQ ∘ₗ σ) := by
      rw [Submodule.ker_mkQ, LinearMap.ker_comp, Submodule.ker_mkQ, hYdef]
    calc finrank K (LinearMap.range (Y.mkQ ∘ₗ Rlin (ψQ B) ∘ₗ C₁.subtype))
        = finrank K ((C₁.map (Rlin (ψQ B))).map Y.mkQ) := (LinearEquiv.ofEq _ _ e1).finrank_eq
      _ = finrank K ((C₁.map (Rlin (ψQ B))).map (Y₁.mkQ ∘ₗ σ)) := finrank_map_eq_of_ker_eq _ _ hker _
      _ = finrank K (LinearMap.range (Y₁.mkQ ∘ₗ sh B ∘ₗ jC)) := (LinearEquiv.ofEq _ _ e2).finrank_eq.symm
  -- (7): the residual of `Q_R` inside `R̃`
  obtain ⟨C₂, hUC₂⟩ := Submodule.exists_isCompl (U₁.map τ)
  obtain ⟨jC₂, hjC₂, hjC₂r⟩ := exists_param C₂
  have hQY : ∀ X ∈ L.map ψR, ∀ u ∈ U₁.map τ, Qlin X u ∈ LinearMap.range jY := by
    rintro _ ⟨B, hB, rfl⟩ _ ⟨u, hu, rfl⟩
    rw [hjYr]
    exact hc₁ _ ⟨B, hB, rfl⟩ u hu
  have hE5 := lcrk_resQ_le (L.map ψR) hAR hcR jY jC₂ hjY (by rw [hjC₂r]; exact hUC₂) hQY
  have hcov5 := ncrk_le_add_lncrk_resQ (L.map ψR) hAR hcR jY jC₂ hjY hjC₂ (by rw [hjC₂r]; exact hUC₂) hQY
  have hR21 := ncrk_le_add_ncrk_blkR (L.map ψR) hAR hcR
  rw [hnR] at hcov5 hR21
  rw [Module.finrank_fin_fun] at hE5
  have hu₁ : lcrk ((L.map ψR).map (precompLin Qlin (U₁.map τ).subtype)) =
      lcrk ((L.map sh).map (LinearMap.lcomp K (Fin (crk (L.map blkR)) → K) jU)) := by
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    refine lcrk_map_eq_of_rank_eq L _ _ fun B _ => ?_
    simp only [LinearMap.comp_apply, precompLin_apply, LinearMap.lcomp_apply']
    have e : LinearMap.range (Qlin (ψR B) ∘ₗ (U₁.map τ).subtype) = LinearMap.range (sh B ∘ₗ jU) := by
      simp only [sh, precompLin_apply, LinearMap.comp_apply, LinearMap.range_comp, Submodule.range_subtype, hjUr,
        Submodule.map_comp]
    exact (LinearEquiv.ofEq _ _ e).finrank_eq
  -- assemble
  refine ⟨crk (L.map blkQ), crk (L.map blkR), ncrk (L.map blkQ), ncrk (L.map blkR), finrank K Y₁,
    crk (L.map blkQ) - finrank K U₁,
    lcrk ((L.map sh).map (LinearMap.lcomp K (Fin (crk (L.map blkR)) → K) jU)),
    lcrk (((L.map sh).map (LinearMap.lcomp K (Fin (crk (L.map blkR)) → K) jC)).map
      (LinearMap.llcomp K (Fin (finrank K C₁) → K) (Fin (crk (L.map blkR)) → K)
        ((Fin (crk (L.map blkR)) → K) ⧸ Y₁) Y₁.mkQ)),
    crk ((L.map ψQ).map blkQ), lcrk ((L.map ψQ).map (resLin jU (LinearMap.id : (Fin a → K) →ₗ[K] (Fin a → K)))),
    crk ((L.map ψR).map blkR), lcrk ((L.map ψR).map (resLin jY jC₂)),
    rfl, rfl, crk_blkQ_add_crk_blkR_le L hA hcrk, ncrk_le_add_ncrk_blkQ L hA hcrk, ncrk_le_add_ncrk_blkR L hA hcrk,
    realizes_mat _, realizes_mat _, by omega,
    (realizes_lin _).mono hp₁, (realizes_lin _).mono hq₁, hu₁R, hv₁q, by omega,
    (realizes_mat _).mono (by omega), (realizes_lin _).mono (by omega), ?_,
    (crk_le_rows _).trans_eq (by simp), (realizes_mat _).mono (by omega), (realizes_lin _).mono (by omega),
    ?_, (crk_le_cols _).trans_eq (by simp)⟩
  · rw [← hv₁]
    have : finrank K C₁ = crk (L.map blkQ) - finrank K U₁ := by omega
    rw [this] at hE4
    exact hE4
  · rw [← hu₁]
    exact hE5

end PaperVIII

end
