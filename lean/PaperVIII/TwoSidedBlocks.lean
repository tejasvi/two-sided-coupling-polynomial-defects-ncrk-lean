import PaperVIII.TwoSided
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Paper VIII, Lemma 2.1 (2)–(3): the explicit block matrices

`TwoSided.lean` proves Lemma 2.1 (1)–(2) in coordinate-free form. This module proves the paper's explicit form. Let
`L` be a matrix space in normal form (`diag(I_r, 0) ∈ L`, `crk L = r`) over an infinite field, with `r_Q = crk Q(L)`
and `r_R = crk R(L)`, and let `B₀ ∈ L` be a point at which `Q` and `R` attain these ranks (one exists:
`exists_twoSided_point`, Lemma 2.1 (1)).

* `twoSided_blocks` — **Lemma 2.1 (2)–(3)**. There are `ε` with `r_Q + r_R + ε = r` and coordinate changes `U` of
  `K^r` (coordinates split as `r_Q | r_R | ε`), `V_Q` of `K^n` and `W_R` of `K^m` such that
  `U Q(B₀) V_Q = [[I, 0], [0, 0], [0, 0]]` and `W_R R(B₀) U⁻¹ = [[0, I, 0], [0, 0, 0]]`, and for every `B ∈ L`
  `U Q(B) V_Q = [[P_Q, Q_Q], [R_{Q,1}, 0], [R_{Q,2}, 0]]` and `W_R R(B) U⁻¹ = [[−R_{Q,1}, R₁₁, R₁₂], [0, R₂₁, 0]]`
  (Lemma 2.1 (2)); and `R_{Q,1} Q_Q = 0`, `R_{Q,2} Q_Q = 0`, `R₂₁ R_{Q,1} = 0` and `R₂₁ R₁₂ = 0`
  (Lemma 2.1 (3)). Here `nfMat Φ e₁ e₂ B` is the matrix of `e₂ ∘ Φ(B) ∘ e₁`, and the blocks are read off by
  `blkPQ`, `blkQQ`, `blkRQ1`, `blkRQ2`, `blkR11`, `blkR12`, `blkR21`.

The construction is the paper's: `U = diag(I, U₂) U₁`, where `U₁` and `V_Q` put `Q(B₀)` in normal form, and `U₂` and
`W_R` put `R(B₀)`, restricted to the last `r − r_Q` coordinates of `U₁`, in normal form. The zero blocks and (3)
come from `higher_id` (Paper III, Lemma 3.1 (1)) applied to the two re-normalized spaces, `U Q(L) V_Q` and
`W_R R(L) U⁻¹` with its first two column blocks swapped, and the shared block `−R_{Q,1}` comes from the polarization
`R(B₀) Q(B) + R(B) Q(B₀) = 0` (`polarize`).

Parts: `coordU` (the matrix `U`; its argument `U2` maps the new coordinates to the old ones, so the paper's `U₂` is
`U2⁻¹`), `blocks_QB0` and `blocks_RB0` (the normal forms at `B₀`), `blocks_shared` (the shared block),
`blocks_Q` and `blocks_R` (the two sides of (2)–(3) for `B ∈ L`), and the matrix lemmas `blockForm_Q`, `blockForm_R`.
-/

namespace PaperVIII

open PaperIII Module Matrix

variable {K : Type*} [Field K]

section Tools

variable {α β γ δ ζ : Type*}

/-- `(x₁, x₂) ↦ (x₁, e x₂)` on `α ⊕ β → K`. -/
noncomputable def sumMapRight (e : (β → K) ≃ₗ[K] (γ → K)) : (α ⊕ β → K) ≃ₗ[K] (α ⊕ γ → K) where
  toFun x := Sum.elim (x ∘ Sum.inl) (e (x ∘ Sum.inr))
  invFun y := Sum.elim (y ∘ Sum.inl) (e.symm (y ∘ Sum.inr))
  map_add' x y := by
    have h : (x + y) ∘ Sum.inr = x ∘ Sum.inr + y ∘ Sum.inr := rfl
    ext (i | i) <;> simp [h]
  map_smul' c x := by
    have h : (c • x) ∘ Sum.inr = c • (x ∘ Sum.inr) := rfl
    ext (i | i) <;> simp [h]
  left_inv x := by ext (i | i) <;> simp
  right_inv y := by ext (i | i) <;> simp

theorem sumMapRight_apply (e : (β → K) ≃ₗ[K] (γ → K)) (x : α ⊕ β → K) :
    sumMapRight e x = Sum.elim (x ∘ Sum.inl) (e (x ∘ Sum.inr)) := rfl

theorem sumMapRight_symm_apply (e : (β → K) ≃ₗ[K] (γ → K)) (y : α ⊕ γ → K) :
    (sumMapRight e).symm y = Sum.elim (y ∘ Sum.inl) (e.symm (y ∘ Sum.inr)) := rfl

/-- `α ⊕ (β ⊕ γ) ≃ β ⊕ (α ⊕ γ)`: swaps the first two blocks. -/
def swapEquiv (α β γ : Type*) : α ⊕ (β ⊕ γ) ≃ β ⊕ (α ⊕ γ) where
  toFun := Sum.elim (fun x => Sum.inr (Sum.inl x)) (Sum.elim Sum.inl (fun z => Sum.inr (Sum.inr z)))
  invFun := Sum.elim (fun y => Sum.inr (Sum.inl y)) (Sum.elim Sum.inl (fun z => Sum.inr (Sum.inr z)))
  left_inv := by rintro (x | y | z) <;> rfl
  right_inv := by rintro (y | x | z) <;> rfl

@[simp] theorem swapEquiv_symm_inl (y : β) : (swapEquiv α β γ).symm (Sum.inl y) = Sum.inr (Sum.inl y) := rfl

@[simp] theorem swapEquiv_symm_inr_inl (x : α) : (swapEquiv α β γ).symm (Sum.inr (Sum.inl x)) = Sum.inl x := rfl

@[simp] theorem swapEquiv_symm_inr_inr (z : γ) :
    (swapEquiv α β γ).symm (Sum.inr (Sum.inr z)) = Sum.inr (Sum.inr z) := rfl

/-- The block `P_Q` of `U Q V_Q` (rows `r_Q`, columns `r_Q`). -/
def blkPQ (M : Matrix (α ⊕ (β ⊕ γ)) (α ⊕ δ) K) : Matrix α α K := M.submatrix Sum.inl Sum.inl

/-- The block `Q_Q` of `U Q V_Q` (rows `r_Q`, the remaining columns). -/
def blkQQ (M : Matrix (α ⊕ (β ⊕ γ)) (α ⊕ δ) K) : Matrix α δ K := M.submatrix Sum.inl Sum.inr

/-- The block `R_{Q,1}` of `U Q V_Q` (rows `r_R`, columns `r_Q`). -/
def blkRQ1 (M : Matrix (α ⊕ (β ⊕ γ)) (α ⊕ δ) K) : Matrix β α K :=
  M.submatrix (fun i => Sum.inr (Sum.inl i)) Sum.inl

/-- The block `R_{Q,2}` of `U Q V_Q` (rows `ε`, columns `r_Q`). -/
def blkRQ2 (M : Matrix (α ⊕ (β ⊕ γ)) (α ⊕ δ) K) : Matrix γ α K :=
  M.submatrix (fun i => Sum.inr (Sum.inr i)) Sum.inl

/-- The block `R₁₁` of `W_R R U⁻¹` (rows `r_R`, columns `r_R`). -/
def blkR11 (N : Matrix (β ⊕ ζ) (α ⊕ (β ⊕ γ)) K) : Matrix β β K :=
  N.submatrix Sum.inl (fun j => Sum.inr (Sum.inl j))

/-- The block `R₁₂` of `W_R R U⁻¹` (rows `r_R`, columns `ε`). -/
def blkR12 (N : Matrix (β ⊕ ζ) (α ⊕ (β ⊕ γ)) K) : Matrix β γ K :=
  N.submatrix Sum.inl (fun j => Sum.inr (Sum.inr j))

/-- The block `R₂₁` of `W_R R U⁻¹` (the remaining rows, columns `r_R`). -/
def blkR21 (N : Matrix (β ⊕ ζ) (α ⊕ (β ⊕ γ)) K) : Matrix ζ β K :=
  N.submatrix Sum.inr (fun j => Sum.inr (Sum.inl j))

variable {a b V W ι κ : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Fintype ι] [DecidableEq ι]

/-- `B ↦` the matrix of `eW ∘ Φ(B) ∘ eV`. -/
@[irreducible] noncomputable def nfMat (Φ : Matrix a b K →ₗ[K] (V →ₗ[K] W)) (eV : (ι → K) ≃ₗ[K] V)
    (eW : W ≃ₗ[K] (κ → K)) : Matrix a b K →ₗ[K] Matrix κ ι K :=
  (Matrix.toLin' : Matrix κ ι K ≃ₗ[K] _).symm.toLinearMap ∘ₗ ((conj eV.symm eW).toLinearMap ∘ₗ Φ)

theorem nfMat_mulVec (Φ : Matrix a b K →ₗ[K] (V →ₗ[K] W)) (eV : (ι → K) ≃ₗ[K] V) (eW : W ≃ₗ[K] (κ → K))
    (B : Matrix a b K) (x : ι → K) : nfMat Φ eV eW B *ᵥ x = eW (Φ B (eV x)) := by
  rw [← Matrix.toLin'_apply]
  simp only [nfMat, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

/-- `crk` of `nfMat Φ eV eW (L)` is the commutative rank of `Φ(L)`. -/
theorem nfMat_crk (Φ : Matrix a b K →ₗ[K] (V →ₗ[K] W)) (eV : (ι → K) ≃ₗ[K] V) (eW : W ≃ₗ[K] (κ → K))
    (L : Submodule K (Matrix a b K)) : crk (L.map (nfMat Φ eV eW)) = lcrk (L.map Φ) := by
  have h : toLinSp (L.map (nfMat Φ eV eW)) = (L.map Φ).map (conj eV.symm eW).toLinearMap := by
    rw [nfMat, Submodule.map_comp, Submodule.map_comp]
    exact toLinSp_map_toLin'_symm _
  rw [crk_eq_lcrk, h, lcrk_map_arrowCongr]

/-- At a map in normal form: `eW (A (eV x)) = (x₁, 0)`. -/
theorem nf_base {k p q : ℕ} (A : V →ₗ[K] W) (eV : (Fin k ⊕ Fin p → K) ≃ₗ[K] V)
    (eW : W ≃ₗ[K] (Fin k ⊕ Fin q → K))
    (h : conj eV.symm eW A = Matrix.toLin' (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) K) 0 0 0 :
      Matrix (Fin k ⊕ Fin q) (Fin k ⊕ Fin p) K)) (x : Fin k ⊕ Fin p → K) :
    eW (A (eV x)) = Sum.elim (x ∘ Sum.inl) 0 := by
  have := LinearMap.congr_fun h x
  rw [conj_apply, LinearEquiv.symm_symm, Matrix.toLin'_apply, Matrix.fromBlocks_mulVec] at this
  rw [this]
  ext (i | i) <;> simp

/-- **The block form of `U Q V_Q`**: a matrix `M` (rows `α ⊕ (β ⊕ γ)`, columns `α ⊕ δ`) with `M₂₂ = 0` and
`M₂₁ M₁₂ = 0` is `[[P_Q, Q_Q], [R_{Q,1}, 0], [R_{Q,2}, 0]]`, and `R_{Q,1} Q_Q = 0`, `R_{Q,2} Q_Q = 0`. -/
theorem blockForm_Q [Fintype α] (M : Matrix (α ⊕ (β ⊕ γ)) (α ⊕ δ) K) (hS : M.toBlocks₂₂ = 0)
    (hRQ : M.toBlocks₂₁ * M.toBlocks₁₂ = 0) :
    M = Matrix.fromBlocks (blkPQ M) (blkQQ M) (Matrix.fromRows (blkRQ1 M) (blkRQ2 M)) 0 ∧
      blkRQ1 M * blkQQ M = 0 ∧ blkRQ2 M * blkQQ M = 0 := by
  have e21 : M.toBlocks₂₁ = Matrix.fromRows (blkRQ1 M) (blkRQ2 M) := by
    ext (i | i) j <;> rfl
  rw [e21, Matrix.fromRows_mul] at hRQ
  obtain ⟨h1, h2⟩ := (Matrix.fromRows_ext_iff _ _ 0 0).mp (hRQ.trans Matrix.fromRows_zero.symm)
  refine ⟨?_, h1, h2⟩
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
  rw [hS, e21]
  rfl

/-- **The block form of `W_R R U⁻¹`**: let `N` have rows `β ⊕ ζ` and columns `α ⊕ (β ⊕ γ)`, let its `(β, α)` block be
`−P`, and let the matrix `N'` obtained by swapping its first two column blocks have `N'₂₂ = 0` and `N'₂₁ N'₁₂ = 0`.
Then `N = [[−P, R₁₁, R₁₂], [0, R₂₁, 0]]`, `R₂₁ P = 0` and `R₂₁ R₁₂ = 0`. -/
theorem blockForm_R [Fintype β] (N : Matrix (β ⊕ ζ) (α ⊕ (β ⊕ γ)) K) (P : Matrix β α K)
    (hsh : ∀ i j, N (Sum.inl i) (Sum.inl j) = -P i j)
    (hS : (N.submatrix id (swapEquiv α β γ).symm).toBlocks₂₂ = 0)
    (hRQ : (N.submatrix id (swapEquiv α β γ).symm).toBlocks₂₁ *
      (N.submatrix id (swapEquiv α β γ).symm).toBlocks₁₂ = 0) :
    N = Matrix.fromBlocks (-P) (Matrix.fromCols (blkR11 N) (blkR12 N)) 0 (Matrix.fromCols (blkR21 N) 0) ∧
      blkR21 N * P = 0 ∧ blkR21 N * blkR12 N = 0 := by
  have h21 : (N.submatrix id (swapEquiv α β γ).symm).toBlocks₂₁ = blkR21 N := by
    ext i k
    rfl
  have h12 : (N.submatrix id (swapEquiv α β γ).symm).toBlocks₁₂ = Matrix.fromCols (-P) (blkR12 N) := by
    ext i (k | k)
    · exact hsh i k
    · rfl
  have hz1 : ∀ i (k : α), N (Sum.inr i) (Sum.inl k) = 0 := fun i k => congrFun (congrFun hS i) (Sum.inl k)
  have hz2 : ∀ i (k : γ), N (Sum.inr i) (Sum.inr (Sum.inr k)) = 0 := fun i k => congrFun (congrFun hS i) (Sum.inr k)
  rw [h21, h12, Matrix.mul_fromCols] at hRQ
  obtain ⟨h1, h2⟩ := (Matrix.fromCols_ext_iff _ _ 0 0).mp (hRQ.trans Matrix.fromCols_zero.symm)
  rw [Matrix.mul_neg, neg_eq_zero] at h1
  refine ⟨?_, h1, h2⟩
  ext (i | i) (j | j | j)
  · exact hsh i j
  · rfl
  · rfl
  · exact hz1 i j
  · rfl
  · exact hz2 i j

end Tools

section Coords

variable {r rQ rR b ε : ℕ}

/-- The coordinate change `U` of `K^r`: `U v = ((eW₀ v)₁, U2⁻¹ (eW₀ v)₂)`, i.e. the paper's `U = diag(I, U₂) U₁` with
`U₁ = eW₀` and `U₂ = U2⁻¹`. -/
noncomputable def coordU (eW₀ : (Fin r → K) ≃ₗ[K] (Fin rQ ⊕ Fin b → K))
    (U2 : (Fin rR ⊕ Fin ε → K) ≃ₗ[K] (Fin b → K)) : (Fin r → K) ≃ₗ[K] (Fin rQ ⊕ (Fin rR ⊕ Fin ε) → K) :=
  eW₀.trans (sumMapRight U2.symm)

theorem coordU_apply (eW₀ : (Fin r → K) ≃ₗ[K] (Fin rQ ⊕ Fin b → K)) (U2 : (Fin rR ⊕ Fin ε → K) ≃ₗ[K] (Fin b → K))
    (v : Fin r → K) : coordU eW₀ U2 v = Sum.elim ((eW₀ v) ∘ Sum.inl) (U2.symm ((eW₀ v) ∘ Sum.inr)) := rfl

theorem coordU_symm_apply (eW₀ : (Fin r → K) ≃ₗ[K] (Fin rQ ⊕ Fin b → K))
    (U2 : (Fin rR ⊕ Fin ε → K) ≃ₗ[K] (Fin b → K)) (y : Fin rQ ⊕ (Fin rR ⊕ Fin ε) → K) :
    (coordU eW₀ U2).symm y = eW₀.symm (Sum.elim (y ∘ Sum.inl) (U2 (y ∘ Sum.inr))) := rfl

/-- `U⁻¹` with the first two coordinate blocks swapped (`r_R | r_Q | ε`). -/
noncomputable def coordUswap (eW₀ : (Fin r → K) ≃ₗ[K] (Fin rQ ⊕ Fin b → K))
    (U2 : (Fin rR ⊕ Fin ε → K) ≃ₗ[K] (Fin b → K)) : (Fin rR ⊕ (Fin rQ ⊕ Fin ε) → K) ≃ₗ[K] (Fin r → K) :=
  (LinearEquiv.funCongrLeft K K (swapEquiv (Fin rQ) (Fin rR) (Fin ε))).trans (coordU eW₀ U2).symm

theorem coordUswap_apply (eW₀ : (Fin r → K) ≃ₗ[K] (Fin rQ ⊕ Fin b → K))
    (U2 : (Fin rR ⊕ Fin ε → K) ≃ₗ[K] (Fin b → K)) (x : Fin rR ⊕ (Fin rQ ⊕ Fin ε) → K) :
    coordUswap eW₀ U2 x = (coordU eW₀ U2).symm (x ∘ swapEquiv (Fin rQ) (Fin rR) (Fin ε)) := rfl

end Coords

section Blocks

variable {r : ℕ} {m n : Type} [Fintype n] [DecidableEq n] {rQ rR a b ε b' : ℕ}
  (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K)) (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r)
  {B₀ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K} (hB₀ : B₀ ∈ L)
  (VQ : (Fin rQ ⊕ Fin a → K) ≃ₗ[K] (n → K)) (eW₀ : (Fin r → K) ≃ₗ[K] (Fin rQ ⊕ Fin b → K))
  (U2 : (Fin rR ⊕ Fin ε → K) ≃ₗ[K] (Fin b → K)) (WR : (m → K) ≃ₗ[K] (Fin rR ⊕ Fin b' → K))
  (hQnf : conj VQ.symm eW₀ (Qlin B₀) = Matrix.toLin' (Matrix.fromBlocks (1 : Matrix (Fin rQ) (Fin rQ) K) 0 0 0 :
    Matrix (Fin rQ ⊕ Fin b) (Fin rQ ⊕ Fin a) K))
  (hMnf : conj U2.symm WR (Rlin B₀ ∘ₗ eW₀.symm.toLinearMap ∘ₗ inrExt K rQ (Fin b)) =
    Matrix.toLin' (Matrix.fromBlocks (1 : Matrix (Fin rR) (Fin rR) K) 0 0 0 :
      Matrix (Fin rR ⊕ Fin b') (Fin rR ⊕ Fin ε) K))

include hQnf in
/-- `U Q(B₀) V_Q x = (x₁, 0)`. -/
theorem blocks_Q0v (x : Fin rQ ⊕ Fin a → K) : coordU eW₀ U2 (Qlin B₀ (VQ x)) = Sum.elim (x ∘ Sum.inl) 0 := by
  rw [coordU_apply, nfLin_base Qlin VQ eW₀ hQnf]
  ext (i | i) <;> simp

include hA hcrk hB₀ hQnf hMnf in
/-- `W_R R(B₀) U⁻¹ y = (y_{r_R}, 0)`, where `y_{r_R}` is the middle block of `y`. -/
theorem blocks_R0v [Infinite K] (y : Fin rQ ⊕ (Fin rR ⊕ Fin ε) → K) :
    WR (Rlin B₀ ((coordU eW₀ U2).symm y)) = Sum.elim ((y ∘ Sum.inr) ∘ Sum.inl) 0 := by
  have hW0 : ∀ u : Fin rQ → K, eW₀.symm (Sum.elim u 0) = Qlin B₀ (VQ (Sum.elim u 0)) := fun u => by
    apply eW₀.injective
    rw [LinearEquiv.apply_symm_apply, nfLin_base Qlin VQ eW₀ hQnf, Sum.elim_comp_inl]
  have e : Sum.elim (y ∘ Sum.inl) (U2 (y ∘ Sum.inr)) =
      Sum.elim (y ∘ Sum.inl) 0 + Sum.elim (0 : Fin rQ → K) (U2 (y ∘ Sum.inr)) := by
    ext (i | i) <;> simp
  rw [coordU_symm_apply, e, map_add, map_add, hW0, RQ_base L hA hcrk hB₀, zero_add]
  exact nf_base _ U2 WR hMnf (y ∘ Sum.inr)

include hQnf in
/-- `Q̃(B₀) = U Q(B₀) V_Q = [[I, 0], [0, 0], [0, 0]]`. -/
theorem blocks_QB0 : nfMat Qlin VQ (coordU eW₀ U2) B₀ = Matrix.fromBlocks 1 0 0 0 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun x => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, nfMat_mulVec, blocks_Q0v VQ eW₀ U2 hQnf, Matrix.fromBlocks_mulVec]
  ext (i | i) <;> simp

include hA hcrk hB₀ hQnf hMnf in
/-- `R̃(B₀) = W_R R(B₀) U⁻¹ = [[0, I, 0], [0, 0, 0]]`. -/
theorem blocks_RB0 [Infinite K] :
    nfMat Rlin (coordU eW₀ U2).symm WR B₀ = Matrix.fromBlocks 0 (Matrix.fromCols 1 0) 0 0 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun y => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, nfMat_mulVec, blocks_R0v L hA hcrk hB₀ VQ eW₀ U2 WR hQnf hMnf,
    Matrix.fromBlocks_mulVec]
  ext (i | i) <;> simp

omit [Fintype n] [DecidableEq n] in
/-- `R̃` with its first two column blocks swapped. -/
theorem blocks_swap (B : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K) :
    nfMat Rlin (coordUswap eW₀ U2) WR B =
      (nfMat Rlin (coordU eW₀ U2).symm WR B).submatrix id (swapEquiv (Fin rQ) (Fin rR) (Fin ε)).symm := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun x => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, nfMat_mulVec,
    nfMat_mulVec, coordUswap_apply]
  rfl

include hA hcrk hB₀ hQnf hMnf in
/-- The swapped `R̃(B₀)` is in normal form: `[[I, 0], [0, 0]]`. -/
theorem blocks_RB0' [Infinite K] : nfMat Rlin (coordUswap eW₀ U2) WR B₀ = Matrix.fromBlocks 1 0 0 0 := by
  rw [blocks_swap, blocks_RB0 L hA hcrk hB₀ VQ eW₀ U2 WR hQnf hMnf]
  ext (i | i) (j | j | j) <;> simp

include hA hcrk hB₀ hQnf hMnf in
/-- **The shared block** `−R_{Q,1}`: `R̃(B)_{r_R, r_Q} = −Q̃(B)_{r_R, r_Q}` for `B ∈ L`, from the polarization
`R(B₀) Q(B) + R(B) Q(B₀) = 0`. -/
theorem blocks_shared [Infinite K] {B : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K} (hB : B ∈ L) (i : Fin rR) (j : Fin rQ) :
    nfMat Rlin (coordU eW₀ U2).symm WR B (Sum.inl i) (Sum.inl j) =
      -nfMat Qlin VQ (coordU eW₀ U2) B (Sum.inr (Sum.inl i)) (Sum.inl j) := by
  have hvec : ∀ u : Fin rQ → K, nfMat Rlin (coordU eW₀ U2).symm WR B *ᵥ Sum.elim u 0 =
      -Sum.elim (((nfMat Qlin VQ (coordU eW₀ U2) B *ᵥ Sum.elim u 0) ∘ Sum.inr) ∘ Sum.inl) 0 := fun u => by
    have h1 : Qlin B₀ (VQ (Sum.elim u 0)) = (coordU eW₀ U2).symm (Sum.elim u 0) := by
      apply (coordU eW₀ U2).injective
      rw [LinearEquiv.apply_symm_apply, blocks_Q0v VQ eW₀ U2 hQnf, Sum.elim_comp_inl]
    have h2 : Qlin B (VQ (Sum.elim u 0)) =
        (coordU eW₀ U2).symm (nfMat Qlin VQ (coordU eW₀ U2) B *ᵥ Sum.elim u 0) := by
      rw [nfMat_mulVec, LinearEquiv.symm_apply_apply]
    have h3 := polarize L hA hcrk hB₀ hB (VQ (Sum.elim u 0))
    rw [h1, h2] at h3
    rw [nfMat_mulVec Rlin (coordU eW₀ U2).symm WR B, eq_neg_of_add_eq_zero_right h3, map_neg,
      blocks_R0v L hA hcrk hB₀ VQ eW₀ U2 WR hQnf hMnf]
  have hsQ : (Sum.elim (Pi.single j (1 : K)) 0 : Fin rQ ⊕ Fin a → K) = Pi.single (Sum.inl j) 1 := by
    ext (k | k) <;> simp [Pi.single_apply]
  have hsR : (Sum.elim (Pi.single j (1 : K)) 0 : Fin rQ ⊕ (Fin rR ⊕ Fin ε) → K) = Pi.single (Sum.inl j) 1 := by
    ext (k | k) <;> simp [Pi.single_apply]
  have h := congrFun (hvec (Pi.single j 1)) (Sum.inl i)
  rw [hsR, hsQ, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
  simpa [Matrix.col_apply] using h

include hB₀ hQnf in
/-- **The `Q` side of Lemma 2.1 (2)–(3)**: `Q̃(B) = [[P_Q, Q_Q], [R_{Q,1}, 0], [R_{Q,2}, 0]]`, `R_{Q,1} Q_Q = 0` and
`R_{Q,2} Q_Q = 0` for `B ∈ L` (Paper III, Lemma 3.1 (1), for `Q̃(L)`). -/
theorem blocks_Q [Infinite K] (hQl : lcrk (L.map Qlin) = rQ) {B : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K} (hB : B ∈ L) :
    nfMat Qlin VQ (coordU eW₀ U2) B =
        Matrix.fromBlocks (blkPQ (nfMat Qlin VQ (coordU eW₀ U2) B)) (blkQQ (nfMat Qlin VQ (coordU eW₀ U2) B))
          (Matrix.fromRows (blkRQ1 (nfMat Qlin VQ (coordU eW₀ U2) B)) (blkRQ2 (nfMat Qlin VQ (coordU eW₀ U2) B)))
          0 ∧
      blkRQ1 (nfMat Qlin VQ (coordU eW₀ U2) B) * blkQQ (nfMat Qlin VQ (coordU eW₀ U2) B) = 0 ∧
      blkRQ2 (nfMat Qlin VQ (coordU eW₀ U2) B) * blkQQ (nfMat Qlin VQ (coordU eW₀ U2) B) = 0 := by
  obtain ⟨hQS, hQk⟩ := higher_id (L.map (nfMat Qlin VQ (coordU eW₀ U2))) ⟨B₀, hB₀, blocks_QB0 VQ eW₀ U2 hQnf⟩
    (by rw [nfMat_crk, hQl]) (Submodule.mem_map_of_mem hB)
  have hQRQ := hQk 0
  rw [pow_zero, Matrix.mul_one] at hQRQ
  exact blockForm_Q _ hQS hQRQ

include hA hcrk hB₀ hQnf hMnf in
/-- **The `R` side of Lemma 2.1 (2)–(3)**: `R̃(B) = [[−R_{Q,1}, R₁₁, R₁₂], [0, R₂₁, 0]]`, `R₂₁ R_{Q,1} = 0` and
`R₂₁ R₁₂ = 0` for `B ∈ L` (Paper III, Lemma 3.1 (1), for the swapped `R̃(L)`). -/
theorem blocks_R [Infinite K] (hRl : lcrk (L.map Rlin) = rR) {B : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K} (hB : B ∈ L) :
    nfMat Rlin (coordU eW₀ U2).symm WR B =
        Matrix.fromBlocks (-blkRQ1 (nfMat Qlin VQ (coordU eW₀ U2) B))
          (Matrix.fromCols (blkR11 (nfMat Rlin (coordU eW₀ U2).symm WR B))
            (blkR12 (nfMat Rlin (coordU eW₀ U2).symm WR B))) 0
          (Matrix.fromCols (blkR21 (nfMat Rlin (coordU eW₀ U2).symm WR B)) 0) ∧
      blkR21 (nfMat Rlin (coordU eW₀ U2).symm WR B) * blkRQ1 (nfMat Qlin VQ (coordU eW₀ U2) B) = 0 ∧
      blkR21 (nfMat Rlin (coordU eW₀ U2).symm WR B) * blkR12 (nfMat Rlin (coordU eW₀ U2).symm WR B) = 0 := by
  obtain ⟨hRS, hRk⟩ := higher_id (L.map (nfMat Rlin (coordUswap eW₀ U2) WR))
    ⟨B₀, hB₀, blocks_RB0' L hA hcrk hB₀ VQ eW₀ U2 WR hQnf hMnf⟩ (by rw [nfMat_crk, hRl])
    (Submodule.mem_map_of_mem hB)
  have hRRQ := hRk 0
  rw [pow_zero, Matrix.mul_one] at hRRQ
  rw [blocks_swap] at hRS hRRQ
  have hsh : ∀ i j, nfMat Rlin (coordU eW₀ U2).symm WR B (Sum.inl i) (Sum.inl j) =
      -blkRQ1 (nfMat Qlin VQ (coordU eW₀ U2) B) i j := fun i j =>
    blocks_shared L hA hcrk hB₀ VQ eW₀ U2 WR hQnf hMnf hB i j
  exact blockForm_R _ _ hsh hRS hRRQ

end Blocks

section Main

variable {r : ℕ} {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Lemma 2.1 (1)** in matrix form: a point `B₀ ∈ L` with `rank Q(B₀) = crk Q(L)` and `rank R(B₀) = crk R(L)`. -/
theorem exists_twoSided_point [Infinite K] (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K)) :
    ∃ B₀ ∈ L, B₀.toBlocks₁₂.rank = crk (L.map blkQ) ∧ B₀.toBlocks₂₁.rank = crk (L.map blkR) := by
  obtain ⟨B₀, hB₀, h1, h2⟩ := exists_generic_lin2 L Qlin Rlin
  refine ⟨B₀, hB₀, ?_, ?_⟩
  · have e : Qlin B₀ = (B₀.toBlocks₁₂).mulVecLin := by rw [← Matrix.toLin'_apply']; rfl
    rw [Matrix.rank, ← e, h1, crk_eq_lcrk, toLinSp_map_blkQ]
  · have e : Rlin B₀ = (B₀.toBlocks₂₁).mulVecLin := by rw [← Matrix.toLin'_apply']; rfl
    rw [Matrix.rank, ← e, h2, lcrk_Rlin]

/-- **Lemma 2.1 (2)–(3), the explicit block matrices.** For a matrix space `L` in normal form over an infinite field,
with `r_Q = crk Q(L)`, `r_R = crk R(L)`, and a point `B₀ ∈ L` with `rank Q(B₀) = r_Q` and `rank R(B₀) = r_R`, there
are `ε` with `r_Q + r_R + ε = r` and coordinate changes `U` of `K^r` (split as `r_Q | r_R | ε`), `V_Q` of `K^n` and
`W_R` of `K^m` such that, writing `Q̃(B) = U Q(B) V_Q` and `R̃(B) = W_R R(B) U⁻¹` (`nfMat`):
`Q̃(B₀) = [[I, 0], [0, 0], [0, 0]]`, `R̃(B₀) = [[0, I, 0], [0, 0, 0]]`, and for every `B ∈ L`,
`Q̃(B) = [[P_Q, Q_Q], [R_{Q,1}, 0], [R_{Q,2}, 0]]`, `R̃(B) = [[−R_{Q,1}, R₁₁, R₁₂], [0, R₂₁, 0]]`, and
`R_{Q,1} Q_Q = 0`, `R_{Q,2} Q_Q = 0`, `R₂₁ R_{Q,1} = 0`, `R₂₁ R₁₂ = 0`. -/
theorem twoSided_blocks [Infinite K] (L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K))
    (hA : Matrix.fromBlocks 1 0 0 0 ∈ L) (hcrk : crk L = r) {rQ rR : ℕ} (hrQ : crk (L.map blkQ) = rQ)
    (hrR : crk (L.map blkR) = rR) {B₀ : Matrix (Fin r ⊕ m) (Fin r ⊕ n) K} (hB₀ : B₀ ∈ L)
    (hQ₀ : B₀.toBlocks₁₂.rank = rQ) (hR₀ : B₀.toBlocks₂₁.rank = rR) :
    ∃ (ε a b' : ℕ) (U : (Fin r → K) ≃ₗ[K] (Fin rQ ⊕ (Fin rR ⊕ Fin ε) → K))
      (VQ : (Fin rQ ⊕ Fin a → K) ≃ₗ[K] (n → K)) (WR : (m → K) ≃ₗ[K] (Fin rR ⊕ Fin b' → K)),
      rQ + rR + ε = r ∧
      nfMat Qlin VQ U B₀ = Matrix.fromBlocks 1 0 0 0 ∧
      nfMat Rlin U.symm WR B₀ = Matrix.fromBlocks 0 (Matrix.fromCols 1 0) 0 0 ∧
      ∀ B ∈ L,
        nfMat Qlin VQ U B = Matrix.fromBlocks (blkPQ (nfMat Qlin VQ U B)) (blkQQ (nfMat Qlin VQ U B))
          (Matrix.fromRows (blkRQ1 (nfMat Qlin VQ U B)) (blkRQ2 (nfMat Qlin VQ U B))) 0 ∧
        nfMat Rlin U.symm WR B = Matrix.fromBlocks (-blkRQ1 (nfMat Qlin VQ U B))
          (Matrix.fromCols (blkR11 (nfMat Rlin U.symm WR B)) (blkR12 (nfMat Rlin U.symm WR B))) 0
          (Matrix.fromCols (blkR21 (nfMat Rlin U.symm WR B)) 0) ∧
        blkRQ1 (nfMat Qlin VQ U B) * blkQQ (nfMat Qlin VQ U B) = 0 ∧
        blkRQ2 (nfMat Qlin VQ U B) * blkQQ (nfMat Qlin VQ U B) = 0 ∧
        blkR21 (nfMat Rlin U.symm WR B) * blkRQ1 (nfMat Qlin VQ U B) = 0 ∧
        blkR21 (nfMat Rlin U.symm WR B) * blkR12 (nfMat Rlin U.symm WR B) = 0 := by
  have hQl : lcrk (L.map Qlin) = rQ := by rw [← hrQ, crk_eq_lcrk, toLinSp_map_blkQ]
  have hRl : lcrk (L.map Rlin) = rR := by rw [← hrR, lcrk_Rlin]
  have hQ0 : finrank K (LinearMap.range (Qlin B₀)) = rQ := by
    have e : Qlin B₀ = (B₀.toBlocks₁₂).mulVecLin := by rw [← Matrix.toLin'_apply']; rfl
    rw [e]; exact hQ₀
  have hR0 : finrank K (LinearMap.range (Rlin B₀)) = rR := by
    have e : Rlin B₀ = (B₀.toBlocks₂₁).mulVecLin := by rw [← Matrix.toLin'_apply']; rfl
    rw [e]; exact hR₀
  -- `U₁ = eW₀` and `V_Q` put `Q(B₀)` in normal form
  obtain ⟨a, b, VQ, eW₀, hQnf⟩ := exists_normal_form_at (Qlin B₀) rQ hQ0
  -- `U₂` and `W_R` put `R(B₀)`, on the last `b` coordinates of `eW₀`, in normal form
  have hM0 : finrank K (LinearMap.range (Rlin B₀ ∘ₗ eW₀.symm.toLinearMap ∘ₗ inrExt K rQ (Fin b))) = rR := by
    have e : LinearMap.range (Rlin B₀ ∘ₗ eW₀.symm.toLinearMap ∘ₗ inrExt K rQ (Fin b)) =
        LinearMap.range (Rlin B₀) := by
      apply le_antisymm (LinearMap.range_comp_le_range _ _)
      rintro _ ⟨v, rfl⟩
      exact LinearMap.mem_range.mpr ⟨(eW₀ v) ∘ Sum.inr, R_split L hA hcrk hB₀ VQ eW₀ hQnf v⟩
    rw [e, hR0]
  obtain ⟨ε, b', U2, WR, hMnf⟩ := exists_normal_form_at _ rR hM0
  refine ⟨ε, a, b', coordU eW₀ U2, VQ, WR, ?_, blocks_QB0 VQ eW₀ U2 hQnf,
    blocks_RB0 L hA hcrk hB₀ VQ eW₀ U2 WR hQnf hMnf, fun B hB => ?_⟩
  · have h1 := card_add_of_equiv eW₀
    have h2 := card_add_of_equiv U2.symm
    omega
  · obtain ⟨q1, q2, q3⟩ := blocks_Q L hB₀ VQ eW₀ U2 hQnf hQl hB
    obtain ⟨r1, r2, r3⟩ := blocks_R L hA hcrk hB₀ VQ eW₀ U2 WR hQnf hMnf hRl hB
    exact ⟨q1, r1, q2, q3, r2, r3⟩

end Main

end PaperVIII
