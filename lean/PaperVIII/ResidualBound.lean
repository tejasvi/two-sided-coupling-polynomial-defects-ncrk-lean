module

public import PaperVIII.Residual

/-!
# Paper VIII: commutative rank of the residual block (first inequality of Paper VI, Lemma 3.1 (1))

For a matrix space `L` in normal form (`diag(I_k, 0) ∈ L`, `crk L = k`) over an infinite field:

* `lcrk_resQ_le` — for a compression `(U, Y)` of `Q(L)` (`Y = im jY`, `im jC` a complement of `U`):
  `crk(res) + crk R(L) + 2 crk(Q(L)|_U) ≤ k + dim Y`;
* `lcrk_resR_le` — for a compression `(U, Y)` of `R(L)` (`U = im jU`, `C` a complement of `U`):
  `crk(res) + crk Q(L) + 2 crk([R(L)|_C]_Y) ≤ k + dim C`.

With `ncrk L ≤ k + ncrk(res)` (`Residual.lean`) these give the first inequality of Paper VI, Lemma 3.1 (1), in residual form, and its transpose: the
residual has `ncrk ≥ ncrk L − k`, and its commutative rank is bounded as above, at a common generic point
(using `rank [[P, Q], [R, 0]] ≤ k`, `R Q = 0` and `R(U) ⊆ Y` or `Q(U) ⊆ Y`).
-/

@[expose] public section

namespace PaperVIII

open PaperIII Module Matrix

variable {K : Type*} [Field K]

section Comp

variable {a b : Type*} {X X' Y Y' : Type*} [AddCommGroup X] [Module K X] [AddCommGroup X'] [Module K X']
  [AddCommGroup Y] [Module K Y] [AddCommGroup Y'] [Module K Y']

/-- `B ↦ Φ(B) ∘ g`. -/
def precompLin (Φ : Matrix a b K →ₗ[K] (X →ₗ[K] Y)) (g : X' →ₗ[K] X) : Matrix a b K →ₗ[K] (X' →ₗ[K] Y) where
  toFun B := Φ B ∘ₗ g
  map_add' B B' := by ext; simp
  map_smul' c B := by ext; simp

@[simp] theorem precompLin_apply (Φ : Matrix a b K →ₗ[K] (X →ₗ[K] Y)) (g : X' →ₗ[K] X) (B : Matrix a b K) :
    precompLin Φ g B = Φ B ∘ₗ g := rfl

/-- `B ↦ h ∘ Φ(B)`. -/
def postcompLin (Φ : Matrix a b K →ₗ[K] (X →ₗ[K] Y)) (h : Y →ₗ[K] Y') : Matrix a b K →ₗ[K] (X →ₗ[K] Y') where
  toFun B := h ∘ₗ Φ B
  map_add' B B' := by ext; simp
  map_smul' c B := by ext; simp

@[simp] theorem postcompLin_apply (Φ : Matrix a b K →ₗ[K] (X →ₗ[K] Y)) (h : Y →ₗ[K] Y') (B : Matrix a b K) :
    postcompLin Φ h B = h ∘ₗ Φ B := rfl

end Comp

variable {k : ℕ} {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {A D : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A] [AddCommGroup D] [Module K D]
  [FiniteDimensional K D] [Infinite K]

omit [DecidableEq m] in
/-- **The residual of a compression of `Q(L)` (first inequality of Paper VI, Lemma 3.1 (1), residual form):** for `Q(L)(U) ⊆ im jY` and `im jC` a
complement of `U`, `crk(res) + crk R(L) + 2 crk(Q(L)|_U) ≤ k + dim Y`. -/
theorem lcrk_resQ_le (L : Submodule K (Matrix (Fin k ⊕ m) (Fin k ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = k) (jY : A →ₗ[K] (Fin k → K))
    (jC : D →ₗ[K] (n → K)) (hjY : Function.Injective jY) {U : Submodule K (n → K)}
    (hUC : IsCompl U (LinearMap.range jC)) (hQ : ∀ B ∈ L, ∀ u ∈ U, Qlin B u ∈ LinearMap.range jY) :
    lcrk (L.map (resLin (m := m) jY jC)) + crk (L.map blkR) +
        2 * lcrk (L.map (precompLin Qlin U.subtype)) ≤ k + finrank K A := by
  obtain ⟨B, hB, h1, h2, h3⟩ := exists_generic_lin3 L (resLin (m := m) jY jC) Rlin (precompLin Qlin U.subtype)
  have hRl := lcrk_Rlin L
  have h1' : finrank K (LinearMap.range (resMap (Plin B) (Qlin B) (Rlin B) jY jC)) =
      lcrk (L.map (resLin (m := m) jY jC)) := h1
  have h3' : finrank K (LinearMap.range (Qlin B ∘ₗ U.subtype)) =
      lcrk (L.map (precompLin Qlin U.subtype)) := h3
  obtain ⟨hS, hRPQ⟩ := higher_id L hA hcrk hB
  have hRQ : ∀ v, Rlin B (Qlin B v) = 0 := fun v => by
    have := hRPQ 0
    rw [pow_zero, Matrix.mul_one] at this
    rw [Rlin_apply, Qlin_apply, Matrix.mulVec_mulVec, this, Matrix.zero_mulVec]
  have hQB : ∀ u ∈ U, Qlin B u ∈ LinearMap.range jY := hQ B hB
  -- `im Q ⊆ im jY + im(Q jC)`
  have hD : LinearMap.range (Qlin B) ≤ LinearMap.range jY ⊔ LinearMap.range (Qlin B ∘ₗ jC) := by
    rintro _ ⟨v, rfl⟩
    have hv : v ∈ U ⊔ LinearMap.range jC := by rw [hUC.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨u, hu, c, ⟨d, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add]
    exact Submodule.add_mem_sup (hQB u hu) ⟨d, rfl⟩
  have hres := finrank_range_resMap_add_le (Plin B) (Qlin B) (Rlin B) jY jC hD
  have hfull := finrank_range_fullMap_le L hB hS
  rw [hcrk] at hfull
  -- `rank (Q jC mod Y) + rank Q|_U ≤ rank Q`
  have hblk := rank_quot_add_rank_le (Qlin B) U (LinearMap.range jY) (LinearMap.range jC) hQB
  have hrng : LinearMap.range ((LinearMap.range jY).mkQ ∘ₗ Qlin B ∘ₗ jC) =
      LinearMap.range ((LinearMap.range jY).mkQ ∘ₗ Qlin B ∘ₗ (LinearMap.range jC).subtype) := by
    simp only [LinearMap.range_comp, Submodule.range_subtype]
  -- `rank R jY + rank Q|_U ≤ dim A`
  have hRjY : finrank K (LinearMap.range (Rlin B ∘ₗ jY)) +
      finrank K (LinearMap.range (Qlin B ∘ₗ U.subtype)) ≤ finrank K A := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Rlin B ∘ₗ jY)
    have hle : (LinearMap.range (Qlin B ∘ₗ U.subtype)).comap jY ≤ LinearMap.ker (Rlin B ∘ₗ jY) := by
      intro x hx
      obtain ⟨u, hu⟩ := hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, ← hu, LinearMap.comp_apply, hRQ]
    have hcm : finrank K ((LinearMap.range (Qlin B ∘ₗ U.subtype)).comap jY) =
        finrank K (LinearMap.range (Qlin B ∘ₗ U.subtype)) := by
      rw [← finrank_map_of_injective hjY, Submodule.map_comap_eq, inf_eq_right.mpr]
      rintro _ ⟨u, rfl⟩
      exact hQB u u.2
    have := Submodule.finrank_mono hle
    omega
  rw [hrng] at hres
  omega

omit [DecidableEq m] in
/-- **The residual of a compression of `R(L)` (first inequality of Paper VI, Lemma 3.1 (1), residual form, transposed):** for `R(L)(im jU) ⊆ Y`
and `C` a complement of `im jU`, `crk(res) + crk Q(L) + 2 crk([R(L)|_C]_Y) ≤ k + dim C`. -/
theorem lcrk_resR_le (L : Submodule K (Matrix (Fin k ⊕ m) (Fin k ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = k) (jU : A →ₗ[K] (Fin k → K))
    {Y : Submodule K (m → K)} (hR : ∀ B ∈ L, ∀ u ∈ LinearMap.range jU, Rlin B u ∈ Y)
    {C : Submodule K (Fin k → K)} (hUC : IsCompl (LinearMap.range jU) C) :
    lcrk (L.map (resLin (m := m) jU (LinearMap.id : (n → K) →ₗ[K] (n → K)))) + crk (L.map blkQ) +
        2 * lcrk (L.map (postcompLin (precompLin Rlin C.subtype) Y.mkQ)) ≤ k + finrank K C := by
  obtain ⟨B, hB, h1, h2, h3⟩ := exists_generic_lin3 L
    (resLin (m := m) jU (LinearMap.id : (n → K) →ₗ[K] (n → K))) Qlin
    (postcompLin (precompLin Rlin C.subtype) Y.mkQ)
  have hQl : lcrk (L.map Qlin) = crk (L.map blkQ) := by rw [crk_eq_lcrk, toLinSp_map_blkQ]
  have h1' : finrank K (LinearMap.range (resMap (Plin B) (Qlin B) (Rlin B) jU LinearMap.id)) =
      lcrk (L.map (resLin (m := m) jU (LinearMap.id : (n → K) →ₗ[K] (n → K)))) := h1
  have h3' : finrank K (LinearMap.range (Y.mkQ ∘ₗ Rlin B ∘ₗ C.subtype)) =
      lcrk (L.map (postcompLin (precompLin Rlin C.subtype) Y.mkQ)) := h3
  obtain ⟨hS, hRPQ⟩ := higher_id L hA hcrk hB
  have hRQ : ∀ v, Rlin B (Qlin B v) = 0 := fun v => by
    have := hRPQ 0
    rw [pow_zero, Matrix.mul_one] at this
    rw [Rlin_apply, Qlin_apply, Matrix.mulVec_mulVec, this, Matrix.zero_mulVec]
  have hRB : ∀ u ∈ LinearMap.range jU, Rlin B u ∈ Y := hR B hB
  have hD : LinearMap.range (Qlin B) ≤ LinearMap.range jU ⊔ LinearMap.range (Qlin B ∘ₗ LinearMap.id) := by
    rw [LinearMap.comp_id]; exact le_sup_right
  have hres := finrank_range_resMap_add_le (Plin B) (Qlin B) (Rlin B) jU LinearMap.id hD
  have hfull := finrank_range_fullMap_le L hB hS
  rw [hcrk] at hfull
  -- `rank R|_U + rank (R|_C mod Y) ≤ rank R`
  have hblk := rank_quot_add_rank_le (Rlin B) (LinearMap.range jU) Y C hRB
  have hRU : LinearMap.range (Rlin B ∘ₗ jU) = LinearMap.range (Rlin B ∘ₗ (LinearMap.range jU).subtype) := by
    rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype]
  -- `rank (Q mod U) + rank (R|_C mod Y) ≤ dim C`
  have hQU : finrank K (LinearMap.range ((LinearMap.range jU).mkQ ∘ₗ Qlin B ∘ₗ LinearMap.id)) +
      finrank K (LinearMap.range (Y.mkQ ∘ₗ Rlin B ∘ₗ C.subtype)) ≤ finrank K C := by
    rw [LinearMap.comp_id]
    have hk : finrank K (LinearMap.range jU) + finrank K C = k := by
      rw [Submodule.finrank_add_eq_of_isCompl hUC, Module.finrank_fin_fun]
    have hmk := finrank_map_mkQ_add (LinearMap.range (Qlin B)) (LinearMap.range jU)
    have hmk' : (LinearMap.range (Qlin B)).map (LinearMap.range jU).mkQ =
        LinearMap.range ((LinearMap.range jU).mkQ ∘ₗ Qlin B) := (LinearMap.range_comp _ _).symm
    rw [hmk'] at hmk
    -- `Y.mkQ ∘ R` kills `im Q + U`
    have hker : (LinearMap.range (Qlin B) ⊔ LinearMap.range jU : Submodule K (Fin k → K)) ≤
        LinearMap.ker (Y.mkQ ∘ₗ Rlin B) := by
      refine sup_le ?_ ?_
      · rintro _ ⟨v, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, hRQ, map_zero]
      · intro u hu
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact hRB u hu
    have hrn := LinearMap.finrank_range_add_finrank_ker (Y.mkQ ∘ₗ Rlin B)
    rw [Module.finrank_fin_fun] at hrn
    have h1' := Submodule.finrank_mono hker
    have h2' : finrank K (LinearMap.range (Y.mkQ ∘ₗ Rlin B ∘ₗ C.subtype)) ≤
        finrank K (LinearMap.range (Y.mkQ ∘ₗ Rlin B)) := by
      rw [← LinearMap.comp_assoc]
      exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
    omega
  rw [hRU] at hres
  omega

end PaperVIII

end
