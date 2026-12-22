module

public import PaperIII.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Lower bounds for the table of `M(r)`: general tools

* `crk`: `crk_le_of`, `crk_eq_of`, `exists_rank_eq_crk`.
* `ncrk`: every compression bounds `ncrk` (`ncrk_le_of_comp`), `ncrk` is attained (`exists_comp_ncrk`), and
  `ncrk L ≤ #columns` (`ncrk_le_card`); if `1 ∈ L` then `ncrk L = #columns` (`ncrk_eq_card_of_one_mem`).
* The blow-up bound: if `(U, Y)` is a compression of `L` and `A_i ∈ L`, then `B = ∑ A_i ⊗ T_i` maps
  `{z : z(·, j) ∈ U ∀ j}` into `{z : z(·, j) ∈ Y ∀ j}`, so `rank B ≤ s · ncrk L` for `s × s` matrices `T_i`
  (`rank_blowup_le`). Hence `ncrk L = #columns` once `rank B = s · #columns` (`ncrk_eq_card_of_blowup`).
* Reindexing rows and columns preserves `crk` and `ncrk` (`crk_reindex`, `ncrk_reindex`).
* Direct sums in independent variables, `dsum L₁ L₂ = {diag(X, Y) : X ∈ L₁, Y ∈ L₂}`: `crk` is additive
  (`crk_dsum`), and `ncrk = #columns` for both summands gives `ncrk = #columns` for the sum (`full_dsum`): a
  compression `(U, Y)` of the sum restricts to the compressions `(π₁ U, Y ∩ (K^{m₁} ⊕ 0))` and
  `(π₂ U, Y ∩ (0 ⊕ K^{m₂}))` of the summands.
* `Full K r w`: a space of `p × w` matrices over `K` with `crk = r` and `ncrk = w`; closed under direct sums
  (`Full.add`); `Full K 0 0`, `Full K 1 1`.
-/

@[expose] public section

namespace PaperIII

namespace TableLower

open Matrix Module

variable {K : Type*} [Field K]

/-! ### `crk` -/

section Crk

variable {m n : Type*} [Fintype n]

theorem crk_le_of {L : Submodule K (Matrix m n K)} {r : ℕ} (h : ∀ A ∈ L, A.rank ≤ r) : crk L ≤ r := by
  unfold crk
  exact csSup_le ⟨_, 0, L.zero_mem, rfl⟩ (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)

theorem crk_eq_of {L : Submodule K (Matrix m n K)} {r : ℕ} (h : ∀ A ∈ L, A.rank ≤ r) {A : Matrix m n K}
    (hA : A ∈ L) (hr : r ≤ A.rank) : crk L = r :=
  le_antisymm (crk_le_of h) (hr.trans (rank_le_crk L hA))

theorem exists_rank_eq_crk (L : Submodule K (Matrix m n K)) : ∃ A ∈ L, A.rank = crk L := by
  have h := Nat.sSup_mem (s := (fun A : Matrix m n K => A.rank) '' (L : Set (Matrix m n K)))
    ⟨_, 0, L.zero_mem, rfl⟩ ⟨Fintype.card n, by rintro _ ⟨B, -, rfl⟩; exact B.rank_le_card_width⟩
  obtain ⟨A, hA, e⟩ := h
  exact ⟨A, hA, e⟩

end Crk

/-! ### `ncrk` -/

section Ncrk

variable {m n : Type*} [Fintype m] [Fintype n]

theorem finrank_le_card' (W : Submodule K (n → K)) : finrank K W ≤ Fintype.card n := by
  have h := Submodule.finrank_le W
  rwa [Module.finrank_fintype_fun_eq_card] at h

omit [Fintype m] in
theorem ncrk_le_of_comp {L : Submodule K (Matrix m n K)} {U : Submodule K (n → K)} {Y : Submodule K (m → K)}
    (h : IsCompression L U Y) : ncrk L ≤ finrank K Y + (Fintype.card n - finrank K U) :=
  Nat.sInf_le ⟨U, Y, h, rfl⟩

omit [Fintype m] in
theorem isCompression_bot (L : Submodule K (Matrix m n K)) : IsCompression L ⊥ ⊥ := by
  intro A _ u hu
  rw [Submodule.mem_bot] at hu ⊢
  rw [hu, Matrix.mulVec_zero]

omit [Fintype m] in
theorem exists_comp_ncrk (L : Submodule K (Matrix m n K)) :
    ∃ U Y, IsCompression L U Y ∧ finrank K Y + (Fintype.card n - finrank K U) = ncrk L := by
  have h := Nat.sInf_mem (s := {k | ∃ U Y, IsCompression L U Y ∧
    finrank K Y + (Fintype.card n - finrank K U) = k}) ⟨_, ⊥, ⊥, isCompression_bot L, rfl⟩
  exact h

omit [Fintype m] in
theorem ncrk_le_card (L : Submodule K (Matrix m n K)) : ncrk L ≤ Fintype.card n := by
  have h := ncrk_le_of_comp (isCompression_bot L)
  rwa [finrank_bot, finrank_bot, zero_add, Nat.sub_zero] at h

theorem ncrk_eq_card_of_one_mem [DecidableEq n] (L : Submodule K (Matrix n n K)) (h1 : (1 : Matrix n n K) ∈ L) :
    ncrk L = Fintype.card n := by
  refine le_antisymm (ncrk_le_card L) ?_
  obtain ⟨U, Y, hc, hv⟩ := exists_comp_ncrk L
  have hUY : U ≤ Y := fun u hu => by simpa using hc 1 h1 u hu
  have h2 := Submodule.finrank_mono hUY
  have h3 := finrank_le_card' U
  omega

/-- `dim (W.comap f) ≤ dim (W ∩ im f) + dim ker f`. -/
theorem finrank_comap_le {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [FiniteDimensional K M₁] [FiniteDimensional K M₂] (f : M₁ →ₗ[K] M₂) (W : Submodule K M₂) :
    finrank K (W.comap f) ≤ finrank K (W ⊓ LinearMap.range f : Submodule K M₂) + finrank K (LinearMap.ker f) := by
  have hc : W.comap f = (W ⊓ LinearMap.range f).comap f := by
    ext x
    simp [Submodule.mem_comap]
  have H := LinearMap.lift_rank_comap_le (f := f) (W ⊓ LinearMap.range f)
  rw [← hc] at H
  simp only [← Submodule.finrank_eq_rank, Cardinal.lift_natCast] at H
  exact_mod_cast H

/-- If `M` maps `U₀` into `Y`, then `rank M + dim U₀ ≤ dim Y + #columns`. -/
theorem rank_le_of_maps (M : Matrix m n K) (U₀ : Submodule K (n → K)) (Y : Submodule K (m → K))
    (h : ∀ u ∈ U₀, M *ᵥ u ∈ Y) : M.rank + finrank K U₀ ≤ finrank K Y + Fintype.card n := by
  have h1 := finrank_comap_le M.mulVecLin Y
  have h2 : U₀ ≤ Y.comap M.mulVecLin := fun u hu => h u hu
  have h3 := Submodule.finrank_mono h2
  have h4 := Submodule.finrank_mono (inf_le_left : Y ⊓ LinearMap.range M.mulVecLin ≤ Y)
  have h5 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h5
  have e : M.rank = finrank K (LinearMap.range M.mulVecLin) := rfl
  omega

theorem card_le_rank_of_mul_eq_one [DecidableEq m] (A : Matrix m n K) (B : Matrix n m K) (h : A * B = 1) :
    Fintype.card m ≤ A.rank := by
  have h' := Matrix.rank_mul_le_left A B
  rwa [h, Matrix.rank_one] at h'

end Ncrk

/-! ### The blow-up bound -/

section Blowup

variable {m n s : Type*} [Fintype m] [Fintype n] [Fintype s]

/-- `{z : z(·, j) ∈ U for every j}`. -/
def colSub (s : Type*) (U : Submodule K (n → K)) : Submodule K (n × s → K) :=
  ⨅ j : s, U.comap (LinearMap.funLeft K K fun i : n => (i, j))

omit [Fintype n] [Fintype s] in
theorem mem_colSub {U : Submodule K (n → K)} {z : n × s → K} :
    z ∈ colSub s U ↔ ∀ j, (fun i => z (i, j)) ∈ U := by
  simp only [colSub, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

/-- `colSub s U ≅ (s → U)`. -/
def colSubEquiv (U : Submodule K (n → K)) : colSub s U ≃ₗ[K] (s → U) where
  toFun z j := ⟨fun i => z.1 (i, j), mem_colSub.mp z.2 j⟩
  invFun f := ⟨fun x => (f x.2).1 x.1, mem_colSub.mpr fun j => (f j).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_colSub (U : Submodule K (n → K)) :
    finrank K (colSub s U) = Fintype.card s * finrank K U := by
  rw [(colSubEquiv (s := s) U).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]

omit [Fintype m] in
theorem blowup_mem {L : Submodule K (Matrix m n K)} {U : Submodule K (n → K)} {Y : Submodule K (m → K)}
    (hc : IsCompression L U Y) {ι : Type*} [Fintype ι] (A : ι → Matrix m n K) (hA : ∀ i, A i ∈ L)
    (T : ι → Matrix s s K) {z : n × s → K} (hz : z ∈ colSub s U) :
    (∑ i, kroneckerMap (· * ·) (A i) (T i)) *ᵥ z ∈ colSub s Y := by
  rw [mem_colSub] at hz ⊢
  intro j
  have e : ∀ a, ((∑ i, kroneckerMap (· * ·) (A i) (T i)) *ᵥ z) (a, j) =
      ∑ i, ∑ k, T i j k * (A i *ᵥ fun b => z (b, k)) a := by
    intro a
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, kroneckerMap_apply, Fintype.sum_prod_type,
      Finset.sum_mul, Finset.mul_sum]
    calc ∑ b, ∑ k, ∑ i, A i a b * T i j k * z (b, k) = ∑ b, ∑ i, ∑ k, A i a b * T i j k * z (b, k) :=
          Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ i, ∑ b, ∑ k, A i a b * T i j k * z (b, k) := Finset.sum_comm
      _ = ∑ i, ∑ k, ∑ b, A i a b * T i j k * z (b, k) := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ k, ∑ b, T i j k * (A i a b * z (b, k)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
  have e' : (fun a => ((∑ i, kroneckerMap (· * ·) (A i) (T i)) *ᵥ z) (a, j)) =
      ∑ i, ∑ k, T i j k • (A i *ᵥ fun b => z (b, k)) := by
    funext a
    rw [e a]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [e']
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (hc _ (hA i) _ (hz k))

/-- **The blow-up bound**: `rank (∑ A_i ⊗ T_i) ≤ s · ncrk L`. -/
theorem rank_blowup_le (L : Submodule K (Matrix m n K)) {ι : Type*} [Fintype ι] (A : ι → Matrix m n K)
    (hA : ∀ i, A i ∈ L) (T : ι → Matrix s s K) :
    (∑ i, kroneckerMap (· * ·) (A i) (T i)).rank ≤ Fintype.card s * ncrk L := by
  obtain ⟨U, Y, hc, hv⟩ := exists_comp_ncrk L
  have h := rank_le_of_maps _ (colSub s U) (colSub s Y) fun z hz => blowup_mem hc A hA T hz
  rw [finrank_colSub, finrank_colSub, Fintype.card_prod] at h
  have hU := finrank_le_card' U
  rw [← hv]
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card n = finrank K U + d := ⟨Fintype.card n - finrank K U, by omega⟩
  rw [hd, Nat.add_sub_cancel_left]
  rw [hd] at h
  nlinarith

theorem ncrk_eq_card_of_blowup (L : Submodule K (Matrix m n K)) {ι : Type*} [Fintype ι] (A : ι → Matrix m n K)
    (hA : ∀ i, A i ∈ L) (T : ι → Matrix s s K) (hs : 0 < Fintype.card s)
    (hr : Fintype.card s * Fintype.card n ≤ (∑ i, kroneckerMap (· * ·) (A i) (T i)).rank) :
    ncrk L = Fintype.card n :=
  le_antisymm (ncrk_le_card L) (Nat.le_of_mul_le_mul_left (hr.trans (rank_blowup_le L A hA T)) hs)

end Blowup

/-! ### Reindexing -/

section Reindex

variable {m n m' n' : Type*} [Fintype n] [Fintype n']

theorem crk_reindex (e₁ : m ≃ m') (e₂ : n ≃ n') (L : Submodule K (Matrix m n K)) :
    crk (L.map (reindexLinearEquiv K K e₁ e₂).toLinearMap) = crk L := by
  unfold crk
  rw [Submodule.map_coe, Set.image_image]
  congr 1
  refine Set.image_congr fun A _ => ?_
  simp only [LinearEquiv.coe_coe, coe_reindexLinearEquiv, rank_reindex]

theorem ncrk_reindex_le (e₁ : m ≃ m') (e₂ : n ≃ n') (L : Submodule K (Matrix m n K)) :
    ncrk (L.map (reindexLinearEquiv K K e₁ e₂).toLinearMap) ≤ ncrk L := by
  obtain ⟨U, Y, hc, hv⟩ := exists_comp_ncrk L
  have hc' : IsCompression (L.map (reindexLinearEquiv K K e₁ e₂).toLinearMap)
      (U.map (LinearEquiv.funCongrLeft K K e₂.symm).toLinearMap)
      (Y.map (LinearEquiv.funCongrLeft K K e₁.symm).toLinearMap) := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨u, hu, rfl⟩
    refine ⟨A *ᵥ u, hc A hA u hu, ?_⟩
    have hu' : (fun x => u (e₂.symm (e₂ x))) = u := funext fun x => by rw [Equiv.symm_apply_apply]
    funext i
    simp only [LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply, coe_reindexLinearEquiv, reindex_apply,
      submatrix_mulVec_equiv, Equiv.symm_symm]
    exact congrArg (fun v => (A *ᵥ v) (e₁.symm i)) hu'.symm
  have h := ncrk_le_of_comp hc'
  rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq, ← Fintype.card_congr e₂, hv] at h
  exact h

theorem ncrk_reindex (e₁ : m ≃ m') (e₂ : n ≃ n') (L : Submodule K (Matrix m n K)) :
    ncrk (L.map (reindexLinearEquiv K K e₁ e₂).toLinearMap) = ncrk L := by
  refine le_antisymm (ncrk_reindex_le e₁ e₂ L) ?_
  have h := ncrk_reindex_le e₁.symm e₂.symm (L.map (reindexLinearEquiv K K e₁ e₂).toLinearMap)
  have e : (reindexLinearEquiv K K e₁.symm e₂.symm).toLinearMap ∘ₗ
      (reindexLinearEquiv K K e₁ e₂).toLinearMap = LinearMap.id := by
    refine LinearMap.ext fun A => ?_
    show reindex e₁.symm e₂.symm (reindex e₁ e₂ A) = A
    rw [← reindex_symm]
    exact (reindex e₁ e₂).symm_apply_apply A
  rwa [← Submodule.map_comp, e, Submodule.map_id] at h

end Reindex

/-! ### Direct sums in independent variables -/

section DirSum

/-- `z ↦ z ∘ inl`. -/
def projL (a b : Type*) : (a ⊕ b → K) →ₗ[K] (a → K) := LinearMap.funLeft K K Sum.inl

/-- `z ↦ z ∘ inr`. -/
def projR (a b : Type*) : (a ⊕ b → K) →ₗ[K] (b → K) := LinearMap.funLeft K K Sum.inr

/-- `w ↦ (w, 0)`. -/
def inclL (a b : Type*) : (a → K) →ₗ[K] (a ⊕ b → K) where
  toFun w := Sum.elim w (0 : b → K)
  map_add' x y := by
    funext i
    rcases i with i | i <;> simp
  map_smul' c x := by
    funext i
    rcases i with i | i <;> simp

/-- `w ↦ (0, w)`. -/
def inclR (a b : Type*) : (b → K) →ₗ[K] (a ⊕ b → K) where
  toFun w := Sum.elim (0 : a → K) w
  map_add' x y := by
    funext i
    rcases i with i | i <;> simp
  map_smul' c x := by
    funext i
    rcases i with i | i <;> simp

variable {a b : Type*} [Fintype a] [Fintype b]

/-- `dim {z : z ∘ inl ∈ W₁, z ∘ inr ∈ W₂} = dim W₁ + dim W₂`. -/
theorem finrank_prodSub (W₁ : Submodule K (a → K)) (W₂ : Submodule K (b → K)) :
    finrank K (W₁.comap (projL a b) ⊓ W₂.comap (projR a b) : Submodule K (a ⊕ b → K)) =
      finrank K W₁ + finrank K W₂ := by
  apply le_antisymm
  · let f : (W₁.comap (projL a b) ⊓ W₂.comap (projR a b) : Submodule K (a ⊕ b → K)) →ₗ[K] W₁ × W₂ :=
      ((projL a b).restrict fun z hz => (Submodule.mem_inf.mp hz).1).prod
        ((projR a b).restrict fun z hz => (Submodule.mem_inf.mp hz).2)
    have hf : Function.Injective f := by
      intro x y hxy
      have h1 : projL a b (x : a ⊕ b → K) = projL a b y := congrArg (fun p : W₁ × W₂ => (p.1 : a → K)) hxy
      have h2 : projR a b (x : a ⊕ b → K) = projR a b y := congrArg (fun p : W₁ × W₂ => (p.2 : b → K)) hxy
      apply Subtype.ext
      funext i
      rcases i with i | i
      · exact congrFun h1 i
      · exact congrFun h2 i
    have h := LinearMap.finrank_le_finrank_of_injective hf
    rwa [Module.finrank_prod] at h
  · let g : W₁ × W₂ →ₗ[K] (W₁.comap (projL a b) ⊓ W₂.comap (projR a b) : Submodule K (a ⊕ b → K)) :=
      ((inclL a b).restrict fun w hw => Submodule.mem_inf.mpr
          ⟨show (Sum.elim w (0 : b → K)) ∘ Sum.inl ∈ W₁ from hw,
            show (Sum.elim w (0 : b → K)) ∘ Sum.inr ∈ W₂ from W₂.zero_mem⟩).coprod
        ((inclR a b).restrict fun w hw => Submodule.mem_inf.mpr
          ⟨show (Sum.elim (0 : a → K) w) ∘ Sum.inl ∈ W₁ from W₁.zero_mem,
            show (Sum.elim (0 : a → K) w) ∘ Sum.inr ∈ W₂ from hw⟩)
    have hg : Function.Injective g := by
      intro p q hpq
      have h : Sum.elim (p.1 : a → K) (0 : b → K) + Sum.elim (0 : a → K) (p.2 : b → K) =
          Sum.elim (q.1 : a → K) (0 : b → K) + Sum.elim (0 : a → K) (q.2 : b → K) := congrArg Subtype.val hpq
      refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext (funext fun i => ?_))
      · simpa using congrFun h (Sum.inl i)
      · simpa using congrFun h (Sum.inr i)
    have h := LinearMap.finrank_le_finrank_of_injective hg
    rwa [Module.finrank_prod] at h

variable {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]

omit [Fintype m₁] [Fintype m₂] in
theorem blk1_mulVec (X : Matrix m₁ n₁ K) (u : n₁ ⊕ n₂ → K) :
    fromBlocks X 0 0 (0 : Matrix m₂ n₂ K) *ᵥ u = Sum.elim (X *ᵥ (u ∘ Sum.inl)) 0 := by
  funext i
  rcases i with i | i <;> simp [Matrix.fromBlocks_mulVec]

omit [Fintype m₁] [Fintype m₂] in
theorem blk2_mulVec (Y : Matrix m₂ n₂ K) (u : n₁ ⊕ n₂ → K) :
    fromBlocks (0 : Matrix m₁ n₁ K) 0 0 Y *ᵥ u = Sum.elim (0 : m₁ → K) (Y *ᵥ (u ∘ Sum.inr)) := by
  funext i
  rcases i with i | i <;> simp [Matrix.fromBlocks_mulVec]

/-- `rank diag(X, Y) = rank X + rank Y`. -/
theorem rank_blk (X : Matrix m₁ n₁ K) (Y : Matrix m₂ n₂ K) : (fromBlocks X 0 0 Y).rank = X.rank + Y.rank := by
  have h : LinearMap.range (fromBlocks X 0 0 Y).mulVecLin =
      (LinearMap.range X.mulVecLin).comap (projL m₁ m₂) ⊓ (LinearMap.range Y.mulVecLin).comap (projR m₁ m₂) := by
    ext z
    simp only [Submodule.mem_inf, Submodule.mem_comap, LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨⟨v ∘ Sum.inl, by funext i; simp [projL, Matrix.fromBlocks_mulVec]⟩,
        ⟨v ∘ Sum.inr, by funext i; simp [projR, Matrix.fromBlocks_mulVec]⟩⟩
    · rintro ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩
      refine ⟨Sum.elim v₁ v₂, ?_⟩
      funext i
      rcases i with i | i
      · simpa [projL, Matrix.fromBlocks_mulVec] using congrFun hv₁ i
      · simpa [projR, Matrix.fromBlocks_mulVec] using congrFun hv₂ i
  unfold Matrix.rank
  rw [h, finrank_prodSub]

/-- `(X, Y) ↦ diag(X, Y)`. -/
def blkLin (m₁ n₁ m₂ n₂ : Type*) : Matrix m₁ n₁ K × Matrix m₂ n₂ K →ₗ[K] Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) K where
  toFun p := fromBlocks p.1 0 0 p.2
  map_add' p q := by simp [fromBlocks_add]
  map_smul' c p := by simp [fromBlocks_smul]

/-- The direct sum `{diag(X, Y) : X ∈ L₁, Y ∈ L₂}`. -/
def dsum (L₁ : Submodule K (Matrix m₁ n₁ K)) (L₂ : Submodule K (Matrix m₂ n₂ K)) :
    Submodule K (Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) K) :=
  (L₁.prod L₂).map (blkLin m₁ n₁ m₂ n₂)

variable {L₁ : Submodule K (Matrix m₁ n₁ K)} {L₂ : Submodule K (Matrix m₂ n₂ K)}

omit [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂] in
theorem fromBlocks_mem_dsum {X : Matrix m₁ n₁ K} {Y : Matrix m₂ n₂ K} (hX : X ∈ L₁) (hY : Y ∈ L₂) :
    fromBlocks X 0 0 Y ∈ dsum L₁ L₂ :=
  ⟨(X, Y), ⟨hX, hY⟩, rfl⟩

theorem crk_dsum (L₁ : Submodule K (Matrix m₁ n₁ K)) (L₂ : Submodule K (Matrix m₂ n₂ K)) :
    crk (dsum L₁ L₂) = crk L₁ + crk L₂ := by
  obtain ⟨X₀, hX₀, e₁⟩ := exists_rank_eq_crk L₁
  obtain ⟨Y₀, hY₀, e₂⟩ := exists_rank_eq_crk L₂
  refine crk_eq_of (fun Z hZ => ?_) (fromBlocks_mem_dsum hX₀ hY₀) (by rw [rank_blk, e₁, e₂])
  obtain ⟨⟨X, Y⟩, ⟨hX, hY⟩, rfl⟩ := hZ
  show (fromBlocks X 0 0 Y).rank ≤ _
  rw [rank_blk]
  exact Nat.add_le_add (rank_le_crk L₁ hX) (rank_le_crk L₂ hY)

theorem full_dsum (h₁ : ncrk L₁ = Fintype.card n₁) (h₂ : ncrk L₂ = Fintype.card n₂) :
    ncrk (dsum L₁ L₂) = Fintype.card (n₁ ⊕ n₂) := by
  refine le_antisymm (ncrk_le_card _) ?_
  obtain ⟨U, Y, hc, hv⟩ := exists_comp_ncrk (dsum L₁ L₂)
  have c₁ : IsCompression L₁ (U.map (projL n₁ n₂)) (Y.comap (inclL m₁ m₂)) := by
    rintro X hX _ ⟨u, hu, rfl⟩
    have h := hc _ (fromBlocks_mem_dsum hX L₂.zero_mem) u hu
    rw [blk1_mulVec] at h
    exact h
  have c₂ : IsCompression L₂ (U.map (projR n₁ n₂)) (Y.comap (inclR m₁ m₂)) := by
    rintro X hX _ ⟨u, hu, rfl⟩
    have h := hc _ (fromBlocks_mem_dsum L₁.zero_mem hX) u hu
    rw [blk2_mulVec] at h
    exact h
  have k₁ := ncrk_le_of_comp c₁
  have k₂ := ncrk_le_of_comp c₂
  have hY : finrank K (Y.comap (inclL m₁ m₂)) + finrank K (Y.comap (inclR m₁ m₂)) ≤ finrank K Y := by
    rw [← finrank_prodSub]
    refine Submodule.finrank_mono fun z hz => ?_
    have e1 : Sum.elim (z ∘ Sum.inl) (0 : m₂ → K) ∈ Y := (Submodule.mem_inf.mp hz).1
    have e2 : Sum.elim (0 : m₁ → K) (z ∘ Sum.inr) ∈ Y := (Submodule.mem_inf.mp hz).2
    have e : z = Sum.elim (z ∘ Sum.inl) (0 : m₂ → K) + Sum.elim (0 : m₁ → K) (z ∘ Sum.inr) := by
      funext i
      rcases i with i | i <;> simp
    rw [e]
    exact Y.add_mem e1 e2
  have hU : finrank K U ≤ finrank K (U.map (projL n₁ n₂)) + finrank K (U.map (projR n₁ n₂)) := by
    rw [← finrank_prodSub]
    exact Submodule.finrank_mono fun u hu =>
      Submodule.mem_inf.mpr ⟨Submodule.mem_map_of_mem hu, Submodule.mem_map_of_mem hu⟩
  have hU₁ := finrank_le_card' (U.map (projL n₁ n₂))
  have hU₂ := finrank_le_card' (U.map (projR n₁ n₂))
  rw [Fintype.card_sum] at hv ⊢
  omega

end DirSum

/-! ### Spaces with `crk = r` and `ncrk = #columns = w` -/

/-- A space of `p × w` matrices over `K` with `crk = r` and `ncrk = w`. -/
def Full (K : Type*) [Field K] (r w : ℕ) : Prop :=
  ∃ (p : ℕ) (L : Submodule K (Matrix (Fin p) (Fin w) K)), crk L = r ∧ ncrk L = w

theorem Full.of {m n : Type*} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)) {r : ℕ} (hr : crk L = r)
    (hw : ncrk L = Fintype.card n) : Full K r (Fintype.card n) :=
  ⟨Fintype.card m, L.map (reindexLinearEquiv K K (Fintype.equivFin m) (Fintype.equivFin n)).toLinearMap,
    by rw [crk_reindex, hr], by rw [ncrk_reindex, hw]⟩

theorem Full.add {r₁ w₁ r₂ w₂ : ℕ} (h₁ : Full K r₁ w₁) (h₂ : Full K r₂ w₂) : Full K (r₁ + r₂) (w₁ + w₂) := by
  obtain ⟨p₁, L₁, hr₁, hw₁⟩ := h₁
  obtain ⟨p₂, L₂, hr₂, hw₂⟩ := h₂
  have h := Full.of (dsum L₁ L₂) (crk_dsum L₁ L₂)
    (full_dsum (by rw [hw₁, Fintype.card_fin]) (by rw [hw₂, Fintype.card_fin]))
  rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hr₁, hr₂] at h

theorem full_zero : Full K 0 0 :=
  ⟨0, ⊥, Nat.le_zero.mp (crk_le_of fun A _ => by simpa using A.rank_le_card_width),
    Nat.le_zero.mp (by simpa using ncrk_le_card (⊥ : Submodule K (Matrix (Fin 0) (Fin 0) K)))⟩

theorem full_one : Full K 1 1 :=
  ⟨1, ⊤, crk_eq_of (fun A _ => by simpa using A.rank_le_card_width) (A := 1) Submodule.mem_top
      (by rw [Matrix.rank_one, Fintype.card_fin]),
    by rw [ncrk_eq_card_of_one_mem ⊤ Submodule.mem_top, Fintype.card_fin]⟩

end TableLower

end PaperIII

end
