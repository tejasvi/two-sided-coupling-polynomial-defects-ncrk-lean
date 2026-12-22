module

public import PaperIII.Main

/-!
# Paper VIII: the residual block of a compression

For linear maps `P : V → V`, `Q : N → V`, `R : V → M` (the blocks of a matrix space in normal form, with
`S ≡ 0`) and linear maps `jS : A → V`, `jD : D → N` (parametrizing, for a compression `(U, Y)` of `Q(L)`,
its covered rows `S = Y = im jS` and a complement `im jD` of `U`):

* `fullMap P Q R : V × N → V × M`, `(v, n) ↦ (P v + Q n, R v)`, the matrix `[[P, Q], [R, 0]]`;
* `resMap P Q R jS jD : A × D → (V ⧸ S) × M`, `(a, d) ↦ ([P jS(a) + Q jD(d)]_S, R jS(a))`, the residual block;
* `finrank_range_resMap_add_le` — `rank(resMap) + rank Q + rank R ≤ rank(R jS) + rank([Q jD]_S) +
  rank [[P, Q], [R, 0]]` when `im Q ⊆ S + im(Q jD)`.

For a matrix space `L` in normal form (`diag(I_k, 0) ∈ L`, `crk L = k`):

* `ncrk_le_add_lncrk_resQ` — for a compression `(U, im jY)` of `Q(L)` and `im jC` a complement of `U`,
  `ncrk L ≤ k + ncrk(resMap(·, jY, jC))`;
* `ncrk_le_add_lncrk_resR` — for `jU : A → K^k`, `ncrk L ≤ k + ncrk(resMap(·, jU, id))`.
-/

@[expose] public section

namespace PaperVIII

open PaperIII Module Matrix

variable {K : Type*} [Field K]

section LA

variable {V N M A D : Type*} [AddCommGroup V] [Module K V] [AddCommGroup N] [Module K N]
  [AddCommGroup M] [Module K M] [AddCommGroup A] [Module K A] [AddCommGroup D] [Module K D]

/-- The map `(v, n) ↦ (P v + Q n, R v)`. -/
def fullMap (P : V →ₗ[K] V) (Q : N →ₗ[K] V) (R : V →ₗ[K] M) : V × N →ₗ[K] V × M :=
  LinearMap.prod (P ∘ₗ LinearMap.fst K V N + Q ∘ₗ LinearMap.snd K V N) (R ∘ₗ LinearMap.fst K V N)

@[simp] theorem fullMap_apply (P : V →ₗ[K] V) (Q : N →ₗ[K] V) (R : V →ₗ[K] M) (x : V × N) :
    fullMap P Q R x = (P x.1 + Q x.2, R x.1) := rfl

/-- The residual `(a, d) ↦ ([P jS(a) + Q jD(d)]_S, R jS(a))`, `S = im jS`. -/
def resMap (P : V →ₗ[K] V) (Q : N →ₗ[K] V) (R : V →ₗ[K] M) (jS : A →ₗ[K] V) (jD : D →ₗ[K] N) :
    A × D →ₗ[K] (V ⧸ LinearMap.range jS) × M :=
  LinearMap.prod ((LinearMap.range jS).mkQ ∘ₗ
      (P ∘ₗ jS ∘ₗ LinearMap.fst K A D + Q ∘ₗ jD ∘ₗ LinearMap.snd K A D))
    (R ∘ₗ jS ∘ₗ LinearMap.fst K A D)

@[simp] theorem resMap_apply (P : V →ₗ[K] V) (Q : N →ₗ[K] V) (R : V →ₗ[K] M) (jS : A →ₗ[K] V)
    (jD : D →ₗ[K] N) (x : A × D) :
    resMap P Q R jS jD x = ((LinearMap.range jS).mkQ (P (jS x.1) + Q (jD x.2)), R (jS x.1)) := rfl

/-- An injective linear map preserves dimensions of subspaces. -/
theorem finrank_map_of_injective {f : V →ₗ[K] N} (hf : Function.Injective f) (p : Submodule K V) :
    finrank K (p.map f) = finrank K p :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hf p)).symm

variable [FiniteDimensional K V] [FiniteDimensional K N] [FiniteDimensional K M] [FiniteDimensional K A]
  [FiniteDimensional K D]

omit [FiniteDimensional K N] [FiniteDimensional K M] [FiniteDimensional K A] [FiniteDimensional K D] in
/-- `dim (Z mod S) + dim S = dim (Z + S)`. -/
theorem finrank_map_mkQ_add (Z S : Submodule K V) :
    finrank K (Z.map S.mkQ) + finrank K S = finrank K (Z ⊔ S : Submodule K V) := by
  have h := LinearMap.finrank_range_add_finrank_ker (S.mkQ.domRestrict Z)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at h
  have h2 : finrank K (S.comap Z.subtype) = finrank K (Z ⊓ S : Submodule K V) := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq Z S
  omega

omit [FiniteDimensional K N] [FiniteDimensional K A] [FiniteDimensional K D] in
/-- **Lower bound for `[[P, Q], [R, 0]]`:** `rank R + dim(P(ker R) + im Q) ≤ rank`. -/
theorem finrank_range_fullMap_ge (P : V →ₗ[K] V) (Q : N →ₗ[K] V) (R : V →ₗ[K] M) :
    finrank K (LinearMap.range R) +
        finrank K ((LinearMap.ker R).map P ⊔ LinearMap.range Q : Submodule K V) ≤
      finrank K (LinearMap.range (fullMap P Q R)) := by
  set F := fullMap P Q R
  set H : Submodule K V := (LinearMap.ker R).map P ⊔ LinearMap.range Q
  have h := LinearMap.finrank_range_add_finrank_ker ((LinearMap.snd K V M).domRestrict (LinearMap.range F))
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have hsnd : (LinearMap.range F).map (LinearMap.snd K V M) = LinearMap.range R := by
    rw [← LinearMap.range_comp]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; exact ⟨x.1, rfl⟩
    · rintro _ ⟨v, rfl⟩; exact ⟨(v, 0), rfl⟩
  have hker : finrank K H ≤
      finrank K ((LinearMap.ker (LinearMap.snd K V M)).comap (LinearMap.range F).subtype) := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
    have hle : H.map (LinearMap.inl K V M) ≤ LinearMap.range F ⊓ LinearMap.ker (LinearMap.snd K V M) := by
      rintro _ ⟨h, hh, rfl⟩
      refine Submodule.mem_inf.mpr ⟨?_, by simp⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hh
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨n, rfl⟩ := hb
      have hx' : R x = 0 := hx
      refine ⟨(x, n), ?_⟩
      simp [F, hx']
    have := Submodule.finrank_mono hle
    rwa [finrank_map_of_injective LinearMap.inl_injective] at this
  rw [hsnd] at h
  omega

omit [FiniteDimensional K N] [FiniteDimensional K M] in
/-- **Upper bound for the residual:** `rank(resMap) + rank Q ≤ rank(R jS) + rank([Q jD]_S) +
dim(P(ker R) + im Q)`, when `im Q ⊆ S + im(Q jD)`. -/
theorem finrank_range_resMap_le (P : V →ₗ[K] V) (Q : N →ₗ[K] V) (R : V →ₗ[K] M) (jS : A →ₗ[K] V)
    (jD : D →ₗ[K] N) (hD : LinearMap.range Q ≤ LinearMap.range jS ⊔ LinearMap.range (Q ∘ₗ jD)) :
    finrank K (LinearMap.range (resMap P Q R jS jD)) + finrank K (LinearMap.range Q) ≤
      finrank K (LinearMap.range (R ∘ₗ jS)) +
        finrank K (LinearMap.range ((LinearMap.range jS).mkQ ∘ₗ Q ∘ₗ jD)) +
        finrank K ((LinearMap.ker R).map P ⊔ LinearMap.range Q : Submodule K V) := by
  set X1 : Submodule K V := (LinearMap.range jS ⊓ LinearMap.ker R).map P
  set X2 : Submodule K V := (LinearMap.ker R).map P
  set DQ : Submodule K V := LinearMap.range (Q ∘ₗ jD)
  set Z : Submodule K V := X1 ⊔ DQ
  have h := LinearMap.finrank_range_add_finrank_ker
    ((LinearMap.snd K (V ⧸ LinearMap.range jS) M).domRestrict (LinearMap.range (resMap P Q R jS jD)))
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have hsnd : (LinearMap.range (resMap P Q R jS jD)).map (LinearMap.snd K (V ⧸ LinearMap.range jS) M) = LinearMap.range (R ∘ₗ jS) := by
    rw [← LinearMap.range_comp]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; exact ⟨x.1, rfl⟩
    · rintro _ ⟨a, rfl⟩; exact ⟨(a, 0), rfl⟩
  have hker : finrank K ((LinearMap.ker (LinearMap.snd K (V ⧸ LinearMap.range jS) M)).comap (LinearMap.range (resMap P Q R jS jD)).subtype) ≤
      finrank K (Z.map (LinearMap.range jS).mkQ) := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
    have hle : LinearMap.range (resMap P Q R jS jD) ⊓ LinearMap.ker (LinearMap.snd K (V ⧸ LinearMap.range jS) M) ≤
        (Z.map (LinearMap.range jS).mkQ).map (LinearMap.inl K (V ⧸ LinearMap.range jS) M) := by
      rintro _ ⟨⟨x, rfl⟩, hx⟩
      have hR : R (jS x.1) = 0 := by simpa using hx
      refine ⟨(LinearMap.range jS).mkQ (P (jS x.1) + Q (jD x.2)), ⟨P (jS x.1) + Q (jD x.2), ?_, rfl⟩, ?_⟩
      · exact Submodule.add_mem_sup ⟨jS x.1, Submodule.mem_inf.mpr ⟨⟨x.1, rfl⟩, hR⟩, rfl⟩ ⟨x.2, rfl⟩
      · simp [hR]
    have := Submodule.finrank_mono hle
    rwa [finrank_map_of_injective LinearMap.inl_injective] at this
  rw [hsnd] at h
  have hZ := finrank_map_mkQ_add Z (LinearMap.range jS)
  have hQD : finrank K (LinearMap.range ((LinearMap.range jS).mkQ ∘ₗ Q ∘ₗ jD)) + finrank K (LinearMap.range jS) =
      finrank K (DQ ⊔ LinearMap.range jS : Submodule K V) := by
    have : LinearMap.range ((LinearMap.range jS).mkQ ∘ₗ Q ∘ₗ jD) = DQ.map (LinearMap.range jS).mkQ := by
      rw [LinearMap.range_comp]
    rw [this]; exact finrank_map_mkQ_add _ _
  have hsupQ : (DQ ⊔ LinearMap.range jS : Submodule K V) = LinearMap.range Q ⊔ LinearMap.range jS := by
    apply le_antisymm
    · exact sup_le_sup_right (LinearMap.range_comp_le_range _ _) _
    · exact sup_le (hD.trans (by rw [sup_comm])) le_sup_right
  have hZS : (Z ⊔ LinearMap.range jS : Submodule K V) = X1 ⊔ (LinearMap.range Q ⊔ LinearMap.range jS) := by
    rw [← hsupQ, sup_assoc]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq X1 (LinearMap.range Q ⊔ LinearMap.range jS)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq X1 (LinearMap.range Q)
  have h3 : finrank K (X1 ⊓ LinearMap.range Q : Submodule K V) ≤
      finrank K (X1 ⊓ (LinearMap.range Q ⊔ LinearMap.range jS) : Submodule K V) :=
    Submodule.finrank_mono (inf_le_inf_left _ le_sup_left)
  have h4 : finrank K (X1 ⊔ LinearMap.range Q : Submodule K V) ≤
      finrank K (X2 ⊔ LinearMap.range Q : Submodule K V) :=
    Submodule.finrank_mono (sup_le_sup_right (Submodule.map_mono inf_le_right) _)
  rw [hZS] at hZ
  rw [hsupQ] at hQD
  omega

omit [FiniteDimensional K N] in
/-- **The residual bound:** `rank(resMap) + rank Q + rank R ≤ rank(R jS) + rank([Q jD]_S) +
rank [[P, Q], [R, 0]]`, when `im Q ⊆ S + im(Q jD)`. -/
theorem finrank_range_resMap_add_le (P : V →ₗ[K] V) (Q : N →ₗ[K] V) (R : V →ₗ[K] M) (jS : A →ₗ[K] V)
    (jD : D →ₗ[K] N) (hD : LinearMap.range Q ≤ LinearMap.range jS ⊔ LinearMap.range (Q ∘ₗ jD)) :
    finrank K (LinearMap.range (resMap P Q R jS jD)) + finrank K (LinearMap.range Q) +
        finrank K (LinearMap.range R) ≤
      finrank K (LinearMap.range (R ∘ₗ jS)) +
        finrank K (LinearMap.range ((LinearMap.range jS).mkQ ∘ₗ Q ∘ₗ jD)) +
        finrank K (LinearMap.range (fullMap P Q R)) := by
  have h1 := finrank_range_resMap_le P Q R jS jD hD
  have h2 := finrank_range_fullMap_ge P Q R
  omega

end LA

section NF

variable {k : ℕ} {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype m] [DecidableEq m] in
/-- In normal form, `B` acts on `x = (x₁, x₂)` with first component `P x₁ + Q x₂`. -/
theorem mulVec_inl (B : Matrix (Fin k ⊕ m) (Fin k ⊕ n) K) (x : Fin k ⊕ n → K) :
    (B *ᵥ x) ∘ Sum.inl = Plin B (x ∘ Sum.inl) + Qlin B (x ∘ Sum.inr) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Plin_apply, Qlin_apply]

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- In normal form (`S ≡ 0`), `B` acts on `x = (x₁, x₂)` with second component `R x₁`. -/
theorem mulVec_inr (B : Matrix (Fin k ⊕ m) (Fin k ⊕ n) K) (hS : B.toBlocks₂₂ = 0) (x : Fin k ⊕ n → K) :
    (B *ᵥ x) ∘ Sum.inr = Rlin B (x ∘ Sum.inl) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inr, hS, Matrix.zero_mulVec, add_zero, Rlin_apply]

variable {A D : Type*} [AddCommGroup A] [Module K A] [AddCommGroup D] [Module K D]

/-- `B ↦ resMap (P B) (Q B) (R B) jS jD`, linear in `B`. -/
noncomputable def resLin (jS : A →ₗ[K] (Fin k → K)) (jD : D →ₗ[K] (n → K)) :
    Matrix (Fin k ⊕ m) (Fin k ⊕ n) K →ₗ[K]
      (A × D →ₗ[K] ((Fin k → K) ⧸ LinearMap.range jS) × (m → K)) where
  toFun B := resMap (Plin B) (Qlin B) (Rlin B) jS jD
  map_add' B B' := by
    ext x <;> simp [map_add]
  map_smul' c B := by
    ext x <;> simp

omit [Fintype m] [DecidableEq m] in
@[simp] theorem resLin_apply (jS : A →ₗ[K] (Fin k → K)) (jD : D →ₗ[K] (n → K))
    (B : Matrix (Fin k ⊕ m) (Fin k ⊕ n) K) :
    resLin (m := m) jS jD B = resMap (Plin B) (Qlin B) (Rlin B) jS jD := rfl

omit [Fintype m] [DecidableEq m] in
/-- In normal form, `[[P, Q], [R, 0]]` has rank at most `crk L`. -/
theorem finrank_range_fullMap_le (L : Submodule K (Matrix (Fin k ⊕ m) (Fin k ⊕ n) K))
    {B : Matrix (Fin k ⊕ m) (Fin k ⊕ n) K} (hB : B ∈ L) (hS : B.toBlocks₂₂ = 0) :
    finrank K (LinearMap.range (fullMap (Plin B) (Qlin B) (Rlin B))) ≤ crk L := by
  have heq : fullMap (Plin B) (Qlin B) (Rlin B) =
      conj (LinearEquiv.sumArrowLequivProdArrow (Fin k) n K K)
        (LinearEquiv.sumArrowLequivProdArrow (Fin k) m K K) (Matrix.toLin' B) := by
    refine LinearMap.ext fun x => Prod.ext ?_ ?_
    · show Plin B x.1 + Qlin B x.2 = (B *ᵥ Sum.elim x.1 x.2) ∘ Sum.inl
      rw [mulVec_inl]; rfl
    · show Rlin B x.1 = (B *ᵥ Sum.elim x.1 x.2) ∘ Sum.inr
      rw [mulVec_inr B hS]; rfl
  rw [heq, finrank_range_arrowCongr]
  exact rank_le_crk L hB

/-- `x ↦ Sum.elim (f x) (g x)`. -/
noncomputable def sumLin {X : Type*} [AddCommGroup X] [Module K X] (f : X →ₗ[K] (Fin k → K))
    (g : X →ₗ[K] (n → K)) : X →ₗ[K] (Fin k ⊕ n → K) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin k) n K K).symm.toLinearMap ∘ₗ LinearMap.prod f g

omit [Fintype n] [DecidableEq n] in
@[simp] theorem sumLin_apply {X : Type*} [AddCommGroup X] [Module K X] (f : X →ₗ[K] (Fin k → K))
    (g : X →ₗ[K] (n → K)) (x : X) : sumLin f g x = Sum.elim (f x) (g x) := rfl

omit [Fintype n] [DecidableEq n] in
theorem sumLin_injective {X : Type*} [AddCommGroup X] [Module K X] (f : X →ₗ[K] (Fin k → K))
    (g : X →ₗ[K] (n → K)) (h : ∀ x, f x = 0 → g x = 0 → x = 0) : Function.Injective (sumLin f g) := by
  refine LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun x hx => ?_)
  rw [LinearMap.mem_ker, sumLin_apply] at hx
  refine h x ?_ ?_
  · funext i; have := congrFun hx (Sum.inl i); simpa using this
  · funext j; have := congrFun hx (Sum.inr j); simpa using this

/-- `w ↦ ([w₁]_S, w₂)`. -/
noncomputable def projLin (S : Submodule K (Fin k → K)) :
    (Fin k ⊕ m → K) →ₗ[K] ((Fin k → K) ⧸ S) × (m → K) :=
  LinearMap.prod (S.mkQ ∘ₗ LinearMap.funLeft K K Sum.inl) (LinearMap.funLeft K K Sum.inr)

omit [Fintype m] [DecidableEq m] in
@[simp] theorem projLin_apply (S : Submodule K (Fin k → K)) (w : Fin k ⊕ m → K) :
    projLin S w = (S.mkQ (w ∘ Sum.inl), w ∘ Sum.inr) := rfl

omit [DecidableEq m] in
/-- `dim (projLin S)⁻¹(Y') ≤ dim Y' + dim S`. -/
theorem finrank_comap_projLin_le (S : Submodule K (Fin k → K))
    (Y' : Submodule K (((Fin k → K) ⧸ S) × (m → K))) :
    finrank K (Y'.comap (projLin S)) ≤ finrank K Y' + finrank K S := by
  set Yt := Y'.comap (projLin S)
  have h := LinearMap.finrank_range_add_finrank_ker ((projLin S).domRestrict Yt)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have h1 : finrank K (Yt.map (projLin S)) ≤ finrank K Y' :=
    Submodule.finrank_mono (Submodule.map_comap_le _ _)
  have h2 : finrank K ((LinearMap.ker (projLin S)).comap Yt.subtype) ≤ finrank K S := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
    have hle : Yt ⊓ LinearMap.ker (projLin S) ≤ S.map (inlExt K k m) := by
      intro w hw
      have hw2 := (Submodule.mem_inf.mp hw).2
      rw [LinearMap.mem_ker, projLin_apply, Prod.mk_eq_zero] at hw2
      refine ⟨w ∘ Sum.inl, (Submodule.Quotient.mk_eq_zero S).mp hw2.1, ?_⟩
      funext i
      cases i with
      | inl i => rfl
      | inr j => exact (congrFun hw2.2 j).symm
    exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)
  omega

variable [Infinite K] [FiniteDimensional K A] [FiniteDimensional K D]

omit [DecidableEq m] in
/-- **Covering by the residual (a compression `(U, im jY)` of `Q(L)`):** if `Q(L)(U) ⊆ im jY` and `im jC` is
a complement of `U` (`jY`, `jC` injective), then `ncrk L ≤ k + ncrk(resMap(·, jY, jC))`. -/
theorem ncrk_le_add_lncrk_resQ (L : Submodule K (Matrix (Fin k ⊕ m) (Fin k ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = k) (jY : A →ₗ[K] (Fin k → K))
    (jC : D →ₗ[K] (n → K)) (hjY : Function.Injective jY) (hjC : Function.Injective jC)
    {U : Submodule K (n → K)} (hUC : IsCompl U (LinearMap.range jC))
    (hQ : ∀ B ∈ L, ∀ u ∈ U, Qlin B u ∈ LinearMap.range jY) :
    ncrk L ≤ k + lncrk (L.map (resLin (m := m) jY jC)) := by
  classical
  obtain ⟨U', Y', hc', hsz⟩ := exists_min_comp (L.map (resLin (m := m) jY jC))
  set φ : (U' × U) →ₗ[K] (Fin k ⊕ n → K) :=
    sumLin (jY ∘ₗ LinearMap.fst K A D ∘ₗ U'.subtype ∘ₗ LinearMap.fst K U' U)
      (jC ∘ₗ LinearMap.snd K A D ∘ₗ U'.subtype ∘ₗ LinearMap.fst K U' U + U.subtype ∘ₗ LinearMap.snd K U' U)
    with hφdef
  have hφ : ∀ z : U' × U, φ z = Sum.elim (jY (z.1 : A × D).1) (jC (z.1 : A × D).2 + (z.2 : n → K)) :=
    fun z => rfl
  have hφinj : Function.Injective φ := by
    refine sumLin_injective _ _ fun z h1 h2 => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      Submodule.subtype_apply] at h1 h2
    have hc0 : jC (z.1 : A × D).2 ∈ U ⊓ LinearMap.range jC := by
      refine Submodule.mem_inf.mpr ⟨?_, ⟨_, rfl⟩⟩
      rw [eq_neg_of_add_eq_zero_left h2]; exact U.neg_mem z.2.2
    rw [hUC.inf_eq_bot, Submodule.mem_bot] at hc0
    have hu0 : (z.2 : n → K) = 0 := by rw [hc0, zero_add] at h2; exact h2
    have hy0 : (z.1 : A × D).1 = 0 := hjY (by rw [map_zero]; exact h1)
    have hd0 : (z.1 : A × D).2 = 0 := hjC (by rw [map_zero]; exact hc0)
    exact Prod.ext (Subtype.ext (Prod.ext hy0 hd0)) (Subtype.ext hu0)
  have hc : IsCompression L (LinearMap.range φ) (Y'.comap (projLin (LinearMap.range jY))) := by
    rintro B hB _ ⟨z, rfl⟩
    have hS := (higher_id L hA hcrk hB).1
    rw [Submodule.mem_comap, projLin_apply, mulVec_inl, mulVec_inr B hS, hφ, Sum.elim_comp_inl,
      Sum.elim_comp_inr]
    have hmem := hc' _ ⟨B, hB, rfl⟩ (z.1 : A × D) z.1.2
    rw [resLin_apply, resMap_apply] at hmem
    have heq : (LinearMap.range jY).mkQ (Plin B (jY (z.1 : A × D).1) + Qlin B (jC (z.1 : A × D).2 + z.2)) =
        (LinearMap.range jY).mkQ (Plin B (jY (z.1 : A × D).1) + Qlin B (jC (z.1 : A × D).2)) := by
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, map_add (Qlin B), ← add_assoc,
        add_sub_cancel_left]
      exact hQ B hB _ z.2.2
    rw [heq]
    exact hmem
  have hUt : finrank K (LinearMap.range φ) = finrank K U' + finrank K U := by
    rw [LinearMap.finrank_range_of_inj hφinj, Module.finrank_prod]
  have hYt := finrank_comap_projLin_le (m := m) (LinearMap.range jY) Y'
  have hjYr : finrank K (LinearMap.range jY) = finrank K A := LinearMap.finrank_range_of_inj hjY
  have hAk : finrank K A ≤ k := by
    have := Submodule.finrank_le (LinearMap.range jY)
    rwa [hjYr, Module.finrank_fin_fun] at this
  have hjCr : finrank K (LinearMap.range jC) = finrank K D := LinearMap.finrank_range_of_inj hjC
  have hle : ncrk L ≤ finrank K (Y'.comap (projLin (LinearMap.range jY))) +
      (Fintype.card (Fin k ⊕ n) - finrank K (LinearMap.range φ)) :=
    Nat.sInf_le ⟨_, _, hc, rfl⟩
  have hUC' : finrank K U + finrank K (LinearMap.range jC) = Fintype.card n := by
    rw [Submodule.finrank_add_eq_of_isCompl hUC, Module.finrank_fintype_fun_eq_card]
  have hU'le : finrank K U' ≤ finrank K A + finrank K D := by
    have := Submodule.finrank_le U'; rwa [Module.finrank_prod] at this
  rw [Module.finrank_prod] at hsz
  rw [Fintype.card_sum, Fintype.card_fin] at hle
  omega

omit [DecidableEq m] in
/-- **Covering by the residual:** for every injective `jU`, `ncrk L ≤ k + ncrk(resMap(·, jU, id))`. It is
applied with `U = im jU` for a compression `(U, Y)` of `R(L)` (`R(B)(U) ⊆ Y` for `B ∈ L`). -/
theorem ncrk_le_add_lncrk_resR (L : Submodule K (Matrix (Fin k ⊕ m) (Fin k ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = k) (jU : A →ₗ[K] (Fin k → K))
    (hjU : Function.Injective jU) :
    ncrk L ≤ k + lncrk (L.map (resLin (m := m) jU (LinearMap.id : (n → K) →ₗ[K] (n → K)))) := by
  classical
  obtain ⟨U', Y', hc', hsz⟩ :=
    exists_min_comp (L.map (resLin (m := m) jU (LinearMap.id : (n → K) →ₗ[K] (n → K))))
  set φ : U' →ₗ[K] (Fin k ⊕ n → K) :=
    sumLin (jU ∘ₗ LinearMap.fst K A (n → K) ∘ₗ U'.subtype) (LinearMap.snd K A (n → K) ∘ₗ U'.subtype)
    with hφdef
  have hφ : ∀ z : U', φ z = Sum.elim (jU (z : A × (n → K)).1) (z : A × (n → K)).2 := fun z => rfl
  have hφinj : Function.Injective φ := by
    refine sumLin_injective _ _ fun z h1 h2 => ?_
    simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      Submodule.subtype_apply] at h1 h2
    have hy0 : (z : A × (n → K)).1 = 0 := hjU (by rw [map_zero]; exact h1)
    exact Subtype.ext (Prod.ext hy0 h2)
  have hc : IsCompression L (LinearMap.range φ) (Y'.comap (projLin (LinearMap.range jU))) := by
    rintro B hB _ ⟨z, rfl⟩
    have hS := (higher_id L hA hcrk hB).1
    rw [Submodule.mem_comap, projLin_apply, mulVec_inl, mulVec_inr B hS, hφ, Sum.elim_comp_inl,
      Sum.elim_comp_inr]
    have hmem := hc' _ ⟨B, hB, rfl⟩ (z : A × (n → K)) z.2
    rw [resLin_apply, resMap_apply] at hmem
    exact hmem
  have hUt : finrank K (LinearMap.range φ) = finrank K U' := LinearMap.finrank_range_of_inj hφinj
  have hYt := finrank_comap_projLin_le (m := m) (LinearMap.range jU) Y'
  have hjUr : finrank K (LinearMap.range jU) = finrank K A := LinearMap.finrank_range_of_inj hjU
  have hAk : finrank K A ≤ k := by
    have := Submodule.finrank_le (LinearMap.range jU)
    rwa [hjUr, Module.finrank_fin_fun] at this
  have hle : ncrk L ≤ finrank K (Y'.comap (projLin (LinearMap.range jU))) +
      (Fintype.card (Fin k ⊕ n) - finrank K (LinearMap.range φ)) :=
    Nat.sInf_le ⟨_, _, hc, rfl⟩
  have hU'le : finrank K U' ≤ finrank K A + Fintype.card n := by
    have := Submodule.finrank_le U'
    rwa [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at this
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at hsz
  rw [Fintype.card_sum, Fintype.card_fin] at hle
  omega

end NF

end PaperVIII

end
