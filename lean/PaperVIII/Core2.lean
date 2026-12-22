import PaperVIII.Coupled
import PaperVIII.Lift
import PaperVII.MasterAbs

/-!
# Paper VIII, Theorem 1.2 (2): the combinatorial core with the lift

* `lift_bound` — for the data of the two-sided canonical form and a minimal compression `(U₁, Y₁)` of the shared
  block with `q₁ = codim U₁` maximal: the data of Paper VII's Proposition 2.2 for the transposed block
  `Q₀ = R'₁ᵤᵀ` (`PaperVII.master_abstract`, whose uniqueness hypothesis comes from the maximality of `q₁`), and the
  lifted residual inequality (the paper's inequality in `Q̃ᵀ`, proved as a residual bound for the `R` block of `Q̃`),
  `c₄' + c_{QQ} + 2 (v₁ + ((u₁ − b) + σ)) ≤ r_Q + (q₁ + (u₁ + a))`, where
  `c₄'` is the commutative rank of the residual of the lifted compression (a space with `ncrk ≥ n_Q − r_Q`).
* `core_numbers2` — `core_numbers` (`Core.lean`) for such a compression, together with these data.
-/

open PaperIII Module Matrix

namespace PaperVIII

variable {K : Type*} [Field K] [Infinite K] {r : ℕ} {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

omit [Infinite K] in
/-- A minimal compression `(U, Y)` of `X` with `codim U` as large as possible among minimal compressions. -/
theorem exists_max_min_comp {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (X : Submodule K (V →ₗ[K] W)) :
    ∃ (U : Submodule K V) (Y : Submodule K W), LIsComp X U Y ∧
      finrank K Y + (finrank K V - finrank K U) = lncrk X ∧
      ∀ (U' : Submodule K V) (Y' : Submodule K W), LIsComp X U' Y' →
        finrank K Y' + (finrank K V - finrank K U') = lncrk X →
        finrank K V - finrank K U' ≤ finrank K V - finrank K U := by
  obtain ⟨S, hS⟩ : ∃ S : Set ℕ, S = {q | ∃ (U : Submodule K V) (Y : Submodule K W), LIsComp X U Y ∧
      finrank K Y + (finrank K V - finrank K U) = lncrk X ∧ finrank K V - finrank K U = q} := ⟨_, rfl⟩
  have hne : S.Nonempty := by
    obtain ⟨U, Y, hc, hs⟩ := exists_min_comp X
    exact ⟨_, by rw [hS]; exact ⟨U, Y, hc, hs, rfl⟩⟩
  have hbdd : BddAbove S := ⟨finrank K V, by
    rw [hS]
    rintro _ ⟨U, Y, -, -, rfl⟩
    omega⟩
  subst hS
  obtain ⟨U, Y, hc, hs, hq⟩ := Nat.sSup_mem hne hbdd
  refine ⟨U, Y, hc, hs, fun U' Y' hc' hs' => ?_⟩
  rw [hq]
  exact le_csSup hbdd ⟨U', Y', hc', hs', rfl⟩

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- **The lift of Section 4, part (2)** (see the module docstring), for the data of the two-sided canonical form
and a minimal compression `(U₁, Y₁)` of the shared block with maximal `q₁`. -/
theorem lift_bound (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K)) {kQ kR a b : ℕ}
    (ψQ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K] Matrix (Fin kQ ⊕ Fin b) (Fin kQ ⊕ Fin a) K)
    (hAQ : Matrix.fromBlocks 1 0 0 0 ∈ L.map ψQ) (hcQ : crk (L.map ψQ) = kQ)
    (σ : (Fin b → K) →ₗ[K] (Fin kR → K))
    (sh : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K] ((Fin kQ → K) →ₗ[K] (Fin kR → K)))
    (hshL : ∀ B ∈ L, σ ∘ₗ Rlin (ψQ B) = sh B)
    (U₁ : Submodule K (Fin kQ → K)) (Y₁ : Submodule K (Fin kR → K)) (hc₁ : LIsComp (L.map sh) U₁ Y₁)
    (hmin₁ : finrank K Y₁ + (finrank K (Fin kQ → K) - finrank K U₁) = lncrk (L.map sh))
    (hmax : ∀ (U : Submodule K (Fin kQ → K)) (Y : Submodule K (Fin kR → K)), LIsComp (L.map sh) U Y →
      finrank K Y + (finrank K (Fin kQ → K) - finrank K U) = lncrk (L.map sh) →
      finrank K (Fin kQ → K) - finrank K U ≤ finrank K (Fin kQ → K) - finrank K U₁)
    (C₁ : Submodule K (Fin kQ → K)) (hUC₁ : IsCompl U₁ C₁)
    (jU : (Fin (finrank K U₁) → K) →ₗ[K] (Fin kQ → K)) (hjU : Function.Injective jU)
    (hjUr : LinearMap.range jU = U₁)
    (jY : (Fin (finrank K Y₁) → K) →ₗ[K] (Fin kR → K)) (hjY : Function.Injective jY)
    (hjYr : LinearMap.range jY = Y₁) (nQ : ℕ) (hnQ : ncrk (L.map ψQ) = nQ) (v₁ : ℕ)
    (hv₁ : lcrk ((L.map ψQ).map (postcompLin (precompLin Rlin C₁.subtype) (Y₁.comap σ).mkQ)) = v₁) :
    1 ≤ lcrk ((L.map sh).map (LinearMap.lcomp K (Fin kR → K) jU)) →
    lcrk ((L.map sh).map (LinearMap.lcomp K (Fin kR → K) jU)) < finrank K Y₁ →
    ∃ (rQQ aM bM sg c12' c21' pc qc cR cB nB c₄' : ℕ),
      PaperVII.Realized K rQQ (finrank K Y₁ - lcrk ((L.map sh).map (LinearMap.lcomp K (Fin kR → K) jU))) ∧
      1 ≤ rQQ ∧ PaperVII.Realized K cR (aM + bM) ∧
      cR + rQQ ≤ lcrk ((L.map sh).map (LinearMap.lcomp K (Fin kR → K) jU)) ∧
      finrank K Y₁ - lcrk ((L.map sh).map (LinearMap.lcomp K (Fin kR → K) jU)) < aM + bM ∧
      bM ≤ lcrk ((L.map sh).map (LinearMap.lcomp K (Fin kR → K) jU)) ∧ sg ≤ rQQ ∧
      PaperVII.Realized K c12' pc ∧ PaperVII.Realized K c21' qc ∧ c12' + c21' ≤ sg ∧ c12' + c21' ≤ bM ∧
      finrank K Y₁ - lcrk ((L.map sh).map (LinearMap.lcomp K (Fin kR → K) jU)) ≤
        (lcrk ((L.map sh).map (LinearMap.lcomp K (Fin kR → K) jU)) - bM) + pc + qc ∧
      PaperVII.Realized K cB nB ∧
      cB + rQQ ≤ (lcrk ((L.map sh).map (LinearMap.lcomp K (Fin kR → K) jU)) - bM) + sg + c21' ∧
      (0 < (lcrk ((L.map sh).map (LinearMap.lcomp K (Fin kR → K) jU)) - bM) + pc →
        finrank K Y₁ < lcrk ((L.map sh).map (LinearMap.lcomp K (Fin kR → K) jU)) + pc + nB) ∧
      Realizes K c₄' (nQ - kQ) ∧
      c₄' + crk ((L.map ψQ).map blkQ) +
        2 * (v₁ + ((lcrk ((L.map sh).map (LinearMap.lcomp K (Fin kR → K) jU)) - bM) + sg)) ≤
        kQ + ((kQ - finrank K U₁) + (lcrk ((L.map sh).map (LinearMap.lcomp K (Fin kR → K) jU)) + aM)) := by
  intro hu1 hup
  classical
  set u₁e := lcrk ((L.map sh).map (LinearMap.lcomp K (Fin kR → K) jU)) with hu₁e
  set Yc := Y₁.comap σ with hYc
  have hp₁ := lncrk_restrict_ge (L.map sh) hmin₁ jU hjU hjUr
  have hRY : ∀ X ∈ L.map ψQ, ∀ u ∈ U₁, Rlin X u ∈ Yc := by
    rintro _ ⟨B, hB, rfl⟩ u hu
    show σ (Rlin (ψQ B) u) ∈ Y₁
    rw [← LinearMap.comp_apply σ, hshL B hB]
    exact hc₁ _ ⟨B, hB, rfl⟩ u hu
  have hU₁le : finrank K U₁ ≤ kQ := by
    have := Submodule.finrank_le U₁; rwa [Module.finrank_fin_fun] at this
  have hjUmem : ∀ x, jU x ∈ U₁ := fun x => by
    have h := LinearMap.mem_range_self jU x
    rwa [hjUr] at h
  have hjYmem : ∀ y, jY y ∈ Y₁ := fun y => by
    have h := LinearMap.mem_range_self jY y
    rwa [hjYr] at h
  -- a left inverse of `jY`
  obtain ⟨jYinv, hjYinv⟩ := LinearMap.exists_leftInverse_of_injective jY (LinearMap.ker_eq_bot.mpr hjY)
  -- `R'₁ᵤ(B) = jYinv ∘ sh B ∘ jU`
  let Rp : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K →ₗ[K]
      ((Fin (finrank K U₁) → K) →ₗ[K] (Fin (finrank K Y₁) → K)) :=
    (LinearMap.llcomp K (Fin (finrank K U₁) → K) (Fin (kR) → K) (Fin (finrank K Y₁) → K)
      jYinv) ∘ₗ (LinearMap.lcomp K (Fin (kR) → K) jU) ∘ₗ sh
  have hRp_apply : ∀ B x, Rp B x = jYinv (sh B (jU x)) := fun B x => rfl
  have hRp : ∀ B ∈ L, ∀ x, jY (Rp B x) = sh B (jU x) := by
    intro B hB x
    obtain ⟨y, hy⟩ : sh B (jU x) ∈ LinearMap.range jY := by
      rw [hjYr]
      exact hc₁ _ ⟨B, hB, rfl⟩ _ (hjUmem x)
    rw [hRp_apply, ← hy, ← LinearMap.comp_apply jYinv jY, hjYinv, LinearMap.id_apply]
  -- its commutative rank is `u₁` and its minimal compression size is `p₁`
  have hrank : ∀ B ∈ L, finrank K (LinearMap.range (Rp B)) =
      finrank K (LinearMap.range (((LinearMap.lcomp K (Fin (kR) → K) jU) ∘ₗ sh) B)) := by
    intro B hB
    have e : LinearMap.range (((LinearMap.lcomp K (Fin (kR) → K) jU) ∘ₗ sh) B) =
        (LinearMap.range (Rp B)).map jY := by
      ext z
      simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearMap.lcomp_apply', Submodule.mem_map]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨Rp B x, ⟨x, rfl⟩, hRp B hB x⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, (hRp B hB x).symm⟩
    rw [e, finrank_map_of_injective hjY]
  have hcrkRp : lcrk (L.map Rp) = u₁e := by
    rw [hu₁e, ← Submodule.map_comp]
    exact lcrk_map_eq_of_rank_eq L _ _ hrank
  have hncrkRp : lncrk (L.map Rp) = finrank K Y₁ := by
    apply le_antisymm
    · have := lncrk_le (X := L.map Rp) (U := ⊤) (Y := ⊤) (fun _ _ _ _ => Submodule.mem_top)
      simpa [finrank_top, Module.finrank_fin_fun] using this
    · refine hp₁.trans ?_
      obtain ⟨UQ', YQ', hc', hsz⟩ := exists_min_comp (L.map Rp)
      have hc'' : LIsComp ((L.map sh).map (LinearMap.lcomp K (Fin (kR) → K) jU)) UQ'
          (YQ'.map jY) := by
        rintro _ ⟨_, ⟨B, hB, rfl⟩, rfl⟩ u hu
        show sh B (jU u) ∈ YQ'.map jY
        rw [← hRp B hB u]
        exact Submodule.mem_map_of_mem (hc' _ ⟨B, hB, rfl⟩ u hu)
      have h1 := lncrk_le hc''
      rw [finrank_map_of_injective hjY] at h1
      omega
  -- `Q₀ = R'₁ᵤᵀ` as a space of matrices in the standard bases
  obtain ⟨M1, hM1def⟩ : ∃ M : Submodule K (Matrix (Fin (finrank K Y₁)) (Fin (finrank K U₁)) K),
      M = (L.map Rp).map (LinearMap.toMatrix' :
        ((Fin (finrank K U₁) → K) →ₗ[K] (Fin (finrank K Y₁) → K)) ≃ₗ[K] _).toLinearMap := ⟨_, rfl⟩
  have hM1 : toLinSp M1 = L.map Rp := by
    rw [hM1def]
    unfold toLinSp
    rw [← Submodule.map_comp]
    conv_rhs => rw [← Submodule.map_id (L.map Rp)]
    congr 1
    ext f x
    simp
  have hcrkM1 : crk M1 = u₁e := by rw [crk_eq_lcrk, hM1, hcrkRp]
  have hncrkM1 : ncrk M1 = finrank K Y₁ := by rw [ncrk_eq_lncrk, hM1, hncrkRp]
  obtain ⟨Q0, hQ0def⟩ : ∃ Q : Submodule K (Matrix (Fin (finrank K U₁)) (Fin (finrank K Y₁)) K),
      Q = M1.map (tr (Fin (finrank K Y₁)) (Fin (finrank K U₁))) := ⟨_, rfl⟩
  have hcrkQ0 : crk Q0 = u₁e := by rw [hQ0def, crk_map_tr, hcrkM1]
  have hncrkQ0 : ncrk Q0 = finrank K Y₁ := by rw [hQ0def, ncrk_map_tr, hncrkM1]
  have hQ0mem : ∀ X ∈ Q0, ∃ B ∈ L, X = (LinearMap.toMatrix' (Rp B))ᵀ := by
    rw [hQ0def, hM1def]
    rintro _ ⟨_, ⟨_, ⟨B, hB, rfl⟩, rfl⟩, rfl⟩
    exact ⟨B, hB, rfl⟩
  have hQ0of : ∀ B ∈ L, (LinearMap.toMatrix' (Rp B))ᵀ ∈ Q0 := by
    intro B hB
    rw [hQ0def, hM1def]
    exact ⟨_, ⟨_, ⟨B, hB, rfl⟩, rfl⟩, rfl⟩
  -- the uniqueness hypothesis of Proposition 2.2 for `Q₀`, from the maximality of `q₁`
  have huniq : ∀ (UQ : Submodule K (Fin (finrank K Y₁) → K)) (YQ : Submodule K (Fin (finrank K U₁) → K)),
      TensorRanksII.IsCompression Q0 UQ YQ → 1 ≤ finrank K YQ →
      TensorRanksII.ncrk Q0 < finrank K YQ + (Fintype.card (Fin (finrank K Y₁)) - finrank K UQ) := by
    intro UQ YQ hc hY1
    rw [← ncrk_eq_tr, hncrkQ0, Fintype.card_fin]
    by_contra hcon
    rw [not_lt] at hcon
    have hperp : ∀ B ∈ L, ∀ y ∈ perp YQ, Rp B y ∈ perp UQ := by
      intro B hB y hy
      have h := mulVec_perp_of_tr (LinearMap.toMatrix' (Rp B)) (U := UQ) (Y := YQ)
        (fun u hu => hc _ (hQ0of B hB) u hu) hy
      rwa [LinearMap.toMatrix'_mulVec] at h
    have hcomp : LIsComp (L.map sh) ((perp YQ).map jU) ((perp UQ).map jY) := by
      rintro _ ⟨B, hB, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [← hRp B hB y]
      exact Submodule.mem_map_of_mem (hperp B hB y hy)
    have hsize := lncrk_le hcomp
    rw [finrank_map_of_injective hjY, finrank_map_of_injective hjU, Module.finrank_fin_fun] at hsize
    have h1 := finrank_perp UQ
    have h2 := finrank_perp YQ
    simp only [Fintype.card_fin] at h1 h2
    have hmin₁' := hmin₁
    rw [Module.finrank_fin_fun] at hmin₁'
    have hmin' : finrank K ((perp UQ).map jY) +
        (finrank K (Fin (kQ) → K) - finrank K ((perp YQ).map jU)) = lncrk (L.map sh) := by
      rw [finrank_map_of_injective hjY, finrank_map_of_injective hjU, Module.finrank_fin_fun]
      omega
    have hm := hmax _ _ hcomp hmin'
    rw [finrank_map_of_injective hjU, Module.finrank_fin_fun] at hm
    omega
  -- Proposition 2.2 for `Q₀`
  obtain ⟨rQQ, aM, bM, sg, c12', c21', pc, qc, cR, cB, nB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15, UQ, YQ, hcUY, hYdim, hUdim, X, hXQ, hXd⟩ :=
    PaperVII.master_abstract Q0 (by rw [← crk_eq_tr, hcrkQ0]; exact hu1)
      (by rw [← crk_eq_tr, ← ncrk_eq_tr, hcrkQ0, hncrkQ0]; exact hup)
      (by rw [Fintype.card_fin, ← ncrk_eq_tr, hncrkQ0]) huniq
  simp only [← crk_eq_tr, ← ncrk_eq_tr, hcrkQ0, hncrkQ0] at h1 h4 h5 h6 h12 h14 h15 hYdim hXd
  -- the lift of the compression `(UQ, YQ)` of `Q₀` inside `Q̃ᵀ`
  have hQ0c : ∀ B ∈ L, ∀ u ∈ UQ, (LinearMap.toMatrix' (Rp B))ᵀ *ᵥ u ∈ YQ :=
    fun B hB u hu => hcUY _ (hQ0of B hB) u hu
  have hperp : ∀ B ∈ L, ∀ y ∈ perp YQ, Rp B y ∈ perp UQ := by
    intro B hB y hy
    have h := mulVec_perp_of_tr (LinearMap.toMatrix' (Rp B)) (hQ0c B hB) hy
    rwa [LinearMap.toMatrix'_mulVec] at h
  obtain ⟨CY, hCY⟩ := Submodule.exists_isCompl (perp YQ)
  have hUC' : IsCompl ((perp YQ).map jU) (C₁ ⊔ CY.map jU) := isCompl_lift jU hjU hjUr hUC₁ hCY
  obtain ⟨jU', hjU', hjU'r⟩ := exists_param ((perp YQ).map jU)
  have hRU' : ∀ X ∈ L.map ψQ, ∀ u ∈ LinearMap.range jU', Rlin X u ∈ ((perp UQ).map jY).comap σ := by
    rintro _ ⟨B, hB, rfl⟩ u hu
    rw [hjU'r] at hu
    obtain ⟨y, hy, rfl⟩ := hu
    show σ (Rlin (ψQ B) (jU y)) ∈ (perp UQ).map jY
    rw [← LinearMap.comp_apply σ, hshL B hB, ← hRp B hB y]
    exact Submodule.mem_map_of_mem (hperp B hB y hy)
  have hE4' := lcrk_resR_le (L.map ψQ) hAQ hcQ jU' hRU' (C := C₁ ⊔ CY.map jU) (by rw [hjU'r]; exact hUC')
  have hcov4' := ncrk_le_add_lncrk_resR (L.map ψQ) hAQ hcQ jU' hjU'
  rw [hnQ] at hcov4'
  -- `dim C' = q₁ + (u₁ + a)`
  have hdimC' : finrank K (C₁ ⊔ CY.map jU : Submodule K (Fin (kQ) → K)) =
      (kQ - finrank K U₁) + (u₁e + aM) := by
    have e1 := Submodule.finrank_add_eq_of_isCompl hUC'
    rw [Module.finrank_fin_fun, finrank_map_of_injective hjU] at e1
    have e2 := finrank_perp YQ
    rw [Fintype.card_fin] at e2
    have hYle : finrank K YQ ≤ finrank K U₁ := by
      have := Submodule.finrank_le YQ; rwa [Module.finrank_fin_fun] at this
    omega
  -- the lower bound on the commutative rank of `[R|_{C'}]_{YQ'}`
  have hYY : ((perp UQ).map jY).comap σ ≤ Yc := by
    intro x hx
    obtain ⟨z, -, hz⟩ := (show σ x ∈ (perp UQ).map jY from hx)
    show σ x ∈ Y₁
    rw [← hz]
    exact hjYmem z
  have hlow : lcrk ((L.map ψQ).map (postcompLin (precompLin Rlin C₁.subtype) Yc.mkQ)) + ((u₁e - bM) + sg) ≤
      lcrk ((L.map ψQ).map
      (postcompLin (precompLin Rlin (C₁ ⊔ CY.map jU).subtype) (((perp UQ).map jY).comap σ).mkQ)) := by
    let φ₁ := (postcompLin (precompLin Rlin C₁.subtype) Yc.mkQ) ∘ₗ ψQ
    let φ₂ := (LinearMap.lcomp K (Fin (finrank K U₁) → K) UQ.subtype) ∘ₗ
      (Matrix.toLin' : Matrix (Fin (finrank K U₁)) (Fin (finrank K Y₁)) K ≃ₗ[K] _).toLinearMap ∘ₗ
      (tr (Fin (finrank K Y₁)) (Fin (finrank K U₁))) ∘ₗ
      (LinearMap.toMatrix' : ((Fin (finrank K U₁) → K) →ₗ[K] (Fin (finrank K Y₁) → K)) ≃ₗ[K] _).toLinearMap ∘ₗ
        Rp
    have hφ₂B : ∀ B, LinearMap.range (φ₂ B) = UQ.map (LinearMap.toMatrix' (Rp B))ᵀ.mulVecLin := by
      intro B
      show LinearMap.range ((Matrix.toLin' (LinearMap.toMatrix' (Rp B))ᵀ) ∘ₗ UQ.subtype) = _
      rw [LinearMap.range_comp, Submodule.range_subtype, Matrix.toLin'_apply']
    obtain ⟨B, hB, hB1, hB2⟩ := exists_generic_lin2 L φ₁ φ₂
    have hφ₁ : lcrk (L.map φ₁) = lcrk ((L.map ψQ).map (postcompLin (precompLin Rlin C₁.subtype) Yc.mkQ)) := by
      rw [Submodule.map_comp]
    have hφ₂ : (u₁e - bM) + sg ≤ lcrk (L.map φ₂) := by
      obtain ⟨BX, hBX, rfl⟩ := hQ0mem X hXQ
      refine hXd.trans ?_
      have := rank_le_lcrk_map φ₂ hBX
      rwa [hφ₂B] at this
    -- the block-triangular bound at `B`
    have hC2 : (CY.map jU).map ((((perp UQ).map jY).comap σ).mkQ ∘ₗ Rlin (ψQ B)) ≤
        Yc.map (((perp UQ).map jY).comap σ).mkQ := by
      rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      refine Submodule.mem_map_of_mem ?_
      exact hRY _ ⟨B, hB, rfl⟩ (jU c) (hjUmem c)
    have hblock := finrank_map_sup_ge ((((perp UQ).map jY).comap σ).mkQ ∘ₗ Rlin (ψQ B)) C₁ (CY.map jU)
      (Yc.map (((perp UQ).map jY).comap σ).mkQ) hC2
    have ht1 : finrank K ((C₁.map ((((perp UQ).map jY).comap σ).mkQ ∘ₗ Rlin (ψQ B))).map
        (Yc.map (((perp UQ).map jY).comap σ).mkQ).mkQ) = finrank K (LinearMap.range (φ₁ B)) := by
      rw [← Submodule.map_comp]
      have hker : LinearMap.ker ((Yc.map (((perp UQ).map jY).comap σ).mkQ).mkQ ∘ₗ
          ((((perp UQ).map jY).comap σ).mkQ ∘ₗ Rlin (ψQ B))) = LinearMap.ker (Yc.mkQ ∘ₗ Rlin (ψQ B)) := by
        rw [LinearMap.ker_comp ((((perp UQ).map jY).comap σ).mkQ ∘ₗ Rlin (ψQ B)), Submodule.ker_mkQ,
          LinearMap.ker_comp (Rlin (ψQ B)) Yc.mkQ, Submodule.ker_mkQ, Submodule.comap_comp,
          Submodule.comap_map_mkQ, sup_eq_right.mpr hYY]
      rw [finrank_map_eq_of_ker_eq _ _ hker]
      show _ = finrank K (LinearMap.range (Yc.mkQ ∘ₗ Rlin (ψQ B) ∘ₗ C₁.subtype))
      rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype, ← Submodule.map_comp]
    have ht2 : finrank K ((CY.map jU).map ((((perp UQ).map jY).comap σ).mkQ ∘ₗ Rlin (ψQ B))) =
        finrank K (LinearMap.range (φ₂ B)) := by
      rw [← Submodule.map_comp]
      have hker : LinearMap.ker (((((perp UQ).map jY).comap σ).mkQ ∘ₗ Rlin (ψQ B)) ∘ₗ jU) =
          LinearMap.ker ((perp UQ).mkQ ∘ₗ Rp B) := by
        ext x
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
        rw [← LinearMap.comp_apply σ, hshL B hB, ← hRp B hB x]
        constructor
        · rintro ⟨z, hz, hzx⟩
          rwa [hjY hzx] at hz
        · intro hx
          exact Submodule.mem_map_of_mem hx
      rw [finrank_map_eq_of_ker_eq _ _ hker, hφ₂B]
      have hR : Rp B = (LinearMap.toMatrix' (Rp B)).mulVecLin := (Matrix.toLin'_toMatrix' (Rp B)).symm
      have := finrank_restrict_perp (LinearMap.toMatrix' (Rp B)) (hQ0c B hB) hCY
      rw [← hR] at this
      rw [← this, LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype, ← Submodule.map_comp]
    have hrk := rank_le_lcrk_map (postcompLin (precompLin Rlin (C₁ ⊔ CY.map jU).subtype)
      (((perp UQ).map jY).comap σ).mkQ) (L := L.map ψQ) ⟨B, hB, rfl⟩
    have e : LinearMap.range ((postcompLin (precompLin Rlin (C₁ ⊔ CY.map jU).subtype)
        (((perp UQ).map jY).comap σ).mkQ) (ψQ B)) =
        (C₁ ⊔ CY.map jU).map ((((perp UQ).map jY).comap σ).mkQ ∘ₗ Rlin (ψQ B)) := by
      simp only [postcompLin_apply, precompLin_apply]
      rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype, ← Submodule.map_comp]
    rw [e] at hrk
    rw [ht1, hB1, hφ₁] at hblock
    rw [ht2, hB2] at hblock
    omega
  refine ⟨rQQ, aM, bM, sg, c12', c21', pc, qc, cR, cB, nB,
    lcrk ((L.map ψQ).map (resLin jU' (LinearMap.id : (Fin a → K) →ₗ[K] (Fin a → K)))),
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, (realizes_lin _).mono (by omega), ?_⟩
  rw [hdimC'] at hE4'
  rw [hv₁] at hlow
  omega

/-- **The combinatorial core of Theorem 1.2 (2)** (see the module docstring). -/
theorem core_numbers2 (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) :
    ∃ (rQ rR nQ nR p₁ q₁ u₁ v₁ cQQ c₄ cR21 c₅ : ℕ),
      rQ = crk (L.map blkQ) ∧ rR = crk (L.map blkR) ∧ rQ + rR ≤ r ∧ ncrk L ≤ r + nQ ∧ ncrk L ≤ r + nR ∧
      Realizes K rQ nQ ∧ Realizes K rR nR ∧
      nQ + rR ≤ r + p₁ + q₁ ∧
      Realizes K u₁ p₁ ∧ Realizes K v₁ q₁ ∧ u₁ ≤ rR ∧ v₁ ≤ q₁ ∧ q₁ ≤ rQ ∧
      Realizes K cQQ (nQ - rQ) ∧ Realizes K c₄ (nQ - rQ) ∧ c₄ + cQQ + 2 * v₁ ≤ rQ + q₁ ∧ cQQ ≤ rQ ∧
      Realizes K cR21 (nR - rR) ∧ Realizes K c₅ (nR - rR) ∧ c₅ + cR21 + 2 * u₁ ≤ rR + p₁ ∧
        cR21 ≤ rR ∧
      (1 ≤ u₁ → u₁ < p₁ → ∃ (rQQ a b σ c12' c21' pc qc cR cB nB c₄' : ℕ),
        PaperVII.Realized K rQQ (p₁ - u₁) ∧ 1 ≤ rQQ ∧ PaperVII.Realized K cR (a + b) ∧ cR + rQQ ≤ u₁ ∧
        p₁ - u₁ < a + b ∧ b ≤ u₁ ∧ σ ≤ rQQ ∧ PaperVII.Realized K c12' pc ∧ PaperVII.Realized K c21' qc ∧
        c12' + c21' ≤ σ ∧ c12' + c21' ≤ b ∧ p₁ - u₁ ≤ (u₁ - b) + pc + qc ∧ PaperVII.Realized K cB nB ∧
        cB + rQQ ≤ (u₁ - b) + σ + c21' ∧ (0 < (u₁ - b) + pc → p₁ < u₁ + pc + nB) ∧
        Realizes K c₄' (nQ - rQ) ∧ c₄' + cQQ + 2 * (v₁ + ((u₁ - b) + σ)) ≤ rQ + (q₁ + (u₁ + a))) := by
  classical
  obtain ⟨a, b, a', b', ψQ, ψR, τ, σ, hAQ, hcQ, hnQ, hAR, hcR, hnR, hsh, hτ, hσ, hb, ha'⟩ :=
    twoSided_setup L hA hcrk
  -- the shared block `sh(B) = Q(ψ_R B) ∘ τ = σ ∘ R(ψ_Q B)`
  let sh := precompLin (Qlin ∘ₗ ψR) τ
  have hshL : ∀ B ∈ L, σ ∘ₗ Rlin (ψQ B) = sh B := fun B hB => hsh B hB
  -- a minimal compression `(U₁, Y₁)` of the shared block, a complement `C₁`, parametrizations
  -- a minimal compression with `q₁ = codim U₁` as large as possible
  obtain ⟨U₁, Y₁, hc₁, hmin₁, hmax⟩ := exists_max_min_comp (L.map sh)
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
    ?_, (crk_le_cols _).trans_eq (by simp),
    lift_bound L ψQ hAQ hcQ σ sh hshL U₁ Y₁ hc₁ hmin₁ hmax C₁ hUC₁ jU hjU hjUr jY hjY hjYr _ hnQ _ hv₁⟩
  · rw [← hv₁]
    have : finrank K C₁ = crk (L.map blkQ) - finrank K U₁ := by omega
    rw [this] at hE4
    exact hE4
  · rw [← hu₁]
    exact hE5
end PaperVIII
