module

public import PaperIII.TableLowerA
public import PaperIII.TableLowerB
public import Mathlib.Tactic.LinearCombination

/-!
# Lower bounds for the table of `M(r)`: the witnesses and `thm12_1_lower`

The witnesses are direct sums in independent variables (`Full.add`) of three spaces with `ncrk = #columns`:

* `E = (x)` (`1 × 1`): `crk = 1`, `ncrk = 1` (`full_one`);
* `Alt₃ = [[0, u, s], [−u, 0, t], [−s, −t, 0]]` (`altSp`): `crk = 2` (every member has the kernel vector
  `(t, −s, u)`, and `rank Alt₃(1, 0, 0) = 2`), `ncrk = 3` (the blow-up by `(I₂, S₋₁, S₁)` is a `6 × 6` integer matrix
  with an integer inverse) (`full_alt`);
* `X(2, 5) = (w ∧ ·) : Λ² K⁵ → Λ³ K⁵` (`xSp`): `crk = 6` (`rank (w ∧ ·) = C(4, 2)` for `w ≠ 0`: the rows `T ∋ a`
  and columns `S ∌ a` give a nonsingular diagonal submatrix when `w_a ≠ 0`, and `(w ∧ ·) ∘ (w ∧ ·) = 0`), and
  `ncrk = 10` (the blow-up by the `3 × 3` shifts is `B₂`, of rank `30` over every field, `rank_toeplitzB`)
  (`full_X`).

Then `M(0..8) ≥ 0, 1, 3, 4, 6, 7, 10, 11, 13` via `0`, `E`, `Alt₃`, `E ⊕ Alt₃`, `Alt₃²`, `E ⊕ Alt₃²`, `X`, `E ⊕ X`,
`Alt₃ ⊕ X`, with `crk` over the points of the space itself (every field, finite or not).
-/

@[expose] public section

namespace PaperIII

namespace TableLower

open Matrix Finset Module

/-! ### Exterior multiplication by a vector -/

/-- The coefficient of `e_u ∧ e_S` on `e_T` for arbitrary subsets `S, T ⊆ [m]`. -/
def gwc {m : ℕ} (u : Fin m) (T S : Finset (Fin m)) : ℤ :=
  if u ∉ S ∧ T = insert u S then (-1) ^ (S.filter (· < u)).card else 0

/-- The matrix of `w ∧ · : Λ^k K^m → Λ^{k+1} K^m`. -/
def Xk (K : Type*) [Field K] (m k : ℕ) (w : Fin m → K) :
    Matrix {T : Finset (Fin m) // T.card = k + 1} {S : Finset (Fin m) // S.card = k} K :=
  Matrix.of fun T S => ∑ u, (gwc u T.1 S.1 : K) * w u

theorem Xk_zero (K : Type*) [Field K] (m k : ℕ) : Xk K m k 0 = 0 := by
  ext T S
  simp [Xk]

theorem gwc_insert_self {m : ℕ} {a : Fin m} {S : Finset (Fin m)} (ha : a ∉ S) :
    gwc a (insert a S) S = (-1) ^ (S.filter (· < a)).card := by
  simp [gwc, ha]

theorem gwc_ne_zero {m : ℕ} {u : Fin m} {T S : Finset (Fin m)} (h : gwc u T S ≠ 0) :
    u ∉ S ∧ T = insert u S := by
  unfold gwc at h
  split_ifs at h with hc
  · exact hc
  · exact absurd rfl h

theorem gwc_insert_ne_zero {m : ℕ} {a u : Fin m} {S S' : Finset (Fin m)} (ha : a ∉ S) (ha' : a ∉ S')
    (h : gwc u (insert a S) S' ≠ 0) : u = a ∧ S = S' := by
  obtain ⟨-, he⟩ := gwc_ne_zero h
  have hau : a = u := by
    have hmem : a ∈ insert u S' := he ▸ Finset.mem_insert_self a S
    rcases Finset.mem_insert.1 hmem with h' | h'
    · exact h'
    · exact absurd h' ha'
  refine ⟨hau.symm, ?_⟩
  rw [← Finset.erase_insert ha, he, ← hau, Finset.erase_insert ha']

/-- The `k`-subsets avoiding `a`. -/
abbrev Idx (m k : ℕ) (a : Fin m) := {S : Finset (Fin m) // S.card = k ∧ a ∉ S}

/-- `S ↦ S ∪ {a}`. -/
def idxRow {m k : ℕ} {a : Fin m} (S : Idx m k a) : {T : Finset (Fin m) // T.card = k + 1} :=
  ⟨insert a S.1, by rw [Finset.card_insert_of_notMem S.2.2, S.2.1]⟩

/-- `S ↦ S`. -/
def idxCol {m k : ℕ} {a : Fin m} (S : Idx m k a) : {S : Finset (Fin m) // S.card = k} := ⟨S.1, S.2.1⟩

theorem card_Idx (m k : ℕ) (a : Fin m) : Fintype.card (Idx m k a) = (m - 1).choose k := by
  rw [Fintype.card_subtype]
  have h : (Finset.univ.filter fun S : Finset (Fin m) => S.card = k ∧ a ∉ S) =
      Finset.powersetCard k (Finset.univ.erase a) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hk, ha⟩
      refine ⟨fun x hx => Finset.mem_erase.2 ⟨fun hxa => ha (hxa ▸ hx), Finset.mem_univ x⟩, hk⟩
    · rintro ⟨hs, hk⟩
      exact ⟨hk, fun ha => (Finset.mem_erase.1 (hs ha)).1 rfl⟩
  rw [h, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
    Fintype.card_fin]

theorem choose_le_rank_Xk (K : Type*) [Field K] (m k : ℕ) (w : Fin m → K) (a : Fin m) (hw : w a ≠ 0) :
    (m - 1).choose k ≤ (Xk K m k w).rank := by
  classical
  have hsub : (Xk K m k w).submatrix (idxRow (a := a)) idxCol =
      diagonal fun S : Idx m k a => ((gwc a (insert a S.1) S.1 : ℤ) : K) * w a := by
    ext S1 S2
    simp only [submatrix_apply, Xk, of_apply, diagonal_apply, idxRow, idxCol]
    split_ifs with h
    · subst h
      rw [Finset.sum_eq_single a]
      · intro u _ hu
        have : gwc u (insert a S1.1) S1.1 = 0 := by
          by_contra hne
          exact hu (gwc_insert_ne_zero S1.2.2 S1.2.2 hne).1
        simp [this]
      · intro h
        exact absurd (Finset.mem_univ a) h
    · refine Finset.sum_eq_zero fun u _ => ?_
      have : gwc u (insert a S1.1) S2.1 = 0 := by
        by_contra hne
        exact h (Subtype.ext (gwc_insert_ne_zero S1.2.2 S2.2.2 hne).2)
      simp [this]
  have hnz : ∀ S : Idx m k a, ((gwc a (insert a S.1) S.1 : ℤ) : K) * w a ≠ 0 := by
    intro S
    rw [gwc_insert_self S.2.2]
    push_cast
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hw
  have hdiag : (diagonal fun S : Idx m k a => ((gwc a (insert a S.1) S.1 : ℤ) : K) * w a).rank =
      Fintype.card (Idx m k a) := by
    rw [rank_diagonal]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv hnz)
  calc (m - 1).choose k = Fintype.card (Idx m k a) := (card_Idx m k a).symm
    _ = ((Xk K m k w).submatrix (idxRow (a := a)) idxCol).rank := by rw [hsub, hdiag]
    _ ≤ (Xk K m k w).rank := rank_submatrix_le _ _ _

/-! ### `(w ∧ ·) ∘ (w ∧ ·) = 0` -/

theorem card_filter_insert {m : ℕ} {u v : Fin m} {U : Finset (Fin m)} (hv : v ∉ U) :
    ((insert v U).filter (· < u)).card = (U.filter (· < u)).card + if v < u then 1 else 0 := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem fun hm => hv (Finset.mem_filter.1 hm).1]
  · rw [add_zero]

/-- The coefficient of `e_u ∧ e_v ∧ e_U` on `e_T`, summed over the intermediate `(k+1)`-sets. -/
def cc {m k : ℕ} (T : Finset (Fin m)) (U : {U : Finset (Fin m) // U.card = k}) (u v : Fin m) : ℤ :=
  ∑ S : {S : Finset (Fin m) // S.card = k + 1}, gwc u T S.1 * gwc v S.1 U.1

theorem cc_eq {m k : ℕ} (T : Finset (Fin m)) (U : {U : Finset (Fin m) // U.card = k}) (u v : Fin m) :
    cc T U u v = if v ∉ U.1 ∧ u ∉ insert v U.1 ∧ T = insert u (insert v U.1) then
      (-1) ^ ((insert v U.1).filter (· < u)).card * (-1) ^ (U.1.filter (· < v)).card else 0 := by
  unfold cc
  by_cases hv : v ∉ U.1
  · have hcard : (insert v U.1).card = k + 1 := by rw [Finset.card_insert_of_notMem hv, U.2]
    rw [Finset.sum_eq_single ⟨insert v U.1, hcard⟩]
    · simp only [gwc, hv, not_false_eq_true, true_and]
      split_ifs <;> simp_all
    · intro S _ hS
      have : gwc v S.1 U.1 = 0 := by
        by_contra hne
        exact hS (Subtype.ext (gwc_ne_zero hne).2)
      rw [this, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right (fun h => hv h.1)]
    refine Finset.sum_eq_zero fun S _ => ?_
    have : gwc v S.1 U.1 = 0 := by
      by_contra hne
      exact hv (gwc_ne_zero hne).1
    rw [this, mul_zero]

theorem cc_self {m k : ℕ} (T : Finset (Fin m)) (U : {U : Finset (Fin m) // U.card = k}) (u : Fin m) :
    cc T U u u = 0 := by
  rw [cc_eq, ite_eq_right]
  rintro ⟨-, h, -⟩
  exact h (Finset.mem_insert_self u _)

theorem cc_antisymm {m k : ℕ} (T : Finset (Fin m)) (U : {U : Finset (Fin m) // U.card = k}) (u v : Fin m) :
    cc T U u v + cc T U v u = 0 := by
  by_cases huv : u = v
  · subst huv
    rw [cc_self, add_zero]
  rw [cc_eq, cc_eq]
  have hiff : (v ∉ U.1 ∧ u ∉ insert v U.1 ∧ T = insert u (insert v U.1)) ↔
      (u ∉ U.1 ∧ v ∉ insert u U.1 ∧ T = insert v (insert u U.1)) := by
    rw [Finset.insert_comm u v]
    simp only [Finset.mem_insert, not_or]
    constructor
    · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
      exact ⟨h3, ⟨Ne.symm h2, h1⟩, h4⟩
    · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
      exact ⟨h3, ⟨Ne.symm h2, h1⟩, h4⟩
  by_cases hc : v ∉ U.1 ∧ u ∉ insert v U.1 ∧ T = insert u (insert v U.1)
  · rw [ite_eq_left hc, ite_eq_left (hiff.1 hc), card_filter_insert hc.1, card_filter_insert (hiff.1 hc).1]
    rcases lt_or_gt_of_ne huv with h | h
    · simp only [h, not_lt_of_gt h, ite_true, ite_false, add_zero, pow_succ]
      ring
    · simp only [h, not_lt_of_gt h, ite_true, ite_false, add_zero, pow_succ]
      ring
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.2 h)), add_zero]

theorem Xk_comp (K : Type*) [Field K] (m k : ℕ) (w : Fin m → K) : Xk K m (k + 1) w * Xk K m k w = 0 := by
  ext T U
  simp only [mul_apply, Xk, of_apply, Matrix.zero_apply]
  have h1 : ∑ S : {S : Finset (Fin m) // S.card = k + 1},
      (∑ u, (gwc u T.1 S.1 : K) * w u) * (∑ v, (gwc v S.1 U.1 : K) * w v) =
      ∑ u, ∑ v, ((cc T.1 U u v : ℤ) : K) * (w u * w v) := by
    calc ∑ S : {S : Finset (Fin m) // S.card = k + 1},
          (∑ u, (gwc u T.1 S.1 : K) * w u) * (∑ v, (gwc v S.1 U.1 : K) * w v)
        = ∑ S : {S : Finset (Fin m) // S.card = k + 1}, ∑ u, ∑ v,
            ((gwc u T.1 S.1 : K) * gwc v S.1 U.1) * (w u * w v) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ u, ∑ S : {S : Finset (Fin m) // S.card = k + 1}, ∑ v,
            ((gwc u T.1 S.1 : K) * gwc v S.1 U.1) * (w u * w v) := Finset.sum_comm
      _ = ∑ u, ∑ v, ∑ S : {S : Finset (Fin m) // S.card = k + 1},
            ((gwc u T.1 S.1 : K) * gwc v S.1 U.1) * (w u * w v) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ u, ∑ v, ((cc T.1 U u v : ℤ) : K) * (w u * w v) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.sum_mul]
          simp only [cc, Int.cast_sum, Int.cast_mul]
  rw [h1, ← Finset.sum_product']
  refine Finset.sum_involution (fun x _ => (x.2, x.1)) ?_ ?_ (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl)
  · intro x _
    dsimp only
    have := cc_antisymm T.1 U x.1 x.2
    have hc : ((cc T.1 U x.1 x.2 : ℤ) : K) + ((cc T.1 U x.2 x.1 : ℤ) : K) = 0 := by
      rw [← Int.cast_add, this, Int.cast_zero]
    linear_combination (w x.1 * w x.2) * hc
  · intro x _ hx heq
    apply hx
    have h12 : x.1 = x.2 := (Prod.ext_iff.1 heq).2
    rw [h12, cc_self, Int.cast_zero, zero_mul]

/-! ### The rank of `X(p, 2p+1)(w)` -/

theorem rank_Xk (K : Type*) [Field K] (p : ℕ) (hp : 1 ≤ p) (w : Fin (2 * p + 1) → K) (hw : w ≠ 0) :
    (Xk K (2 * p + 1) p w).rank = (2 * p).choose p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  obtain ⟨a, ha⟩ : ∃ a, w a ≠ 0 := by
    by_contra h
    exact hw (funext fun a => not_not.1 fun h' => h ⟨a, h'⟩)
  have h1 := choose_le_rank_Xk K (2 * (q + 1) + 1) (q + 1) w a ha
  have h2 := choose_le_rank_Xk K (2 * (q + 1) + 1) q w a ha
  have h3 := Matrix.rank_mul_ge (Xk K (2 * (q + 1) + 1) (q + 1) w) (Xk K (2 * (q + 1) + 1) q w)
  rw [Xk_comp, rank_zero, zero_add, Fintype.card_finset_len, Fintype.card_fin, Nat.choose_succ_succ'] at h3
  simp only [Nat.add_sub_cancel] at h1 h2
  omega

theorem rank_Xk_le (K : Type*) [Field K] (p : ℕ) (hp : 1 ≤ p) (w : Fin (2 * p + 1) → K) :
    (Xk K (2 * p + 1) p w).rank ≤ (2 * p).choose p := by
  by_cases hw : w = 0
  · rw [hw, Xk_zero, rank_zero]; exact Nat.zero_le _
  · exact (rank_Xk K p hp w hw).le


theorem wedgeCoef_eq (p : ℕ) (v : Fin (2 * p + 1)) (T : {T : Finset (Fin (2 * p + 1)) // T.card = p + 1})
    (S : {S : Finset (Fin (2 * p + 1)) // S.card = p}) : wedgeCoef p v T S = gwc v T.1 S.1 := rfl

/-! ### `Alt₃` -/

/-- The coefficient of `x_{1,v}` in the entry `(x, y)` of `Alt_3(x_{1,0}, x_{1,1}, x_{1,2})`. -/
def altZ : Fin 3 → Fin 3 → Fin 3 → ℤ :=
  ![![![0, 0, 0], ![1, 0, 0], ![0, 1, 0]], ![![-1, 0, 0], ![0, 0, 0], ![0, 0, 1]],
    ![![0, -1, 0], ![0, 0, -1], ![0, 0, 0]]]

/-- The matrices `T_{1,v}`: `I_2`, `S_{−1}`, `S_1`. -/
def TZ : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![![![1, 0], ![0, 1]], ![![0, 1], ![0, 0]], ![![0, 0], ![1, 0]]]

/-- The blow-up `B = ∑_v Alt_3^{(v)} ⊗ T_{1,v}` of `Alt_3`. -/
def BZ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℤ := fun xr yc => ∑ v, altZ xr.1 yc.1 v * TZ v xr.2 yc.2

/-- The inverse of `B`. -/
def binv : Fin 3 → Fin 2 → Fin 3 → Fin 2 → ℤ :=
  ![![![![0, 0], ![-1, 0], ![0, 0]], ![![0, 0], ![0, 0], ![-1, 0]]],
    ![![![0, 0], ![0, 0], ![0, -1]], ![![0, 1], ![0, 0], ![0, 0]]],
    ![![![0, 0], ![0, 1], ![-1, 0]], ![![1, 0], ![0, 0], ![0, 1]]]]

/-- The inverse of `B` as a matrix. -/
def BinvZ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℤ := fun xr yc => binv xr.1 xr.2 yc.1 yc.2

theorem BZ_mul : BZ * BinvZ = 1 := by decide


variable {K : Type*} [Field K]

/-- The coefficient matrices of `Alt₃`. -/
def altM (K : Type*) [Field K] (v : Fin 3) : Matrix (Fin 3) (Fin 3) K := Matrix.of fun x y => (altZ x y v : K)

/-- The space `Alt₃ = span(altM)`. -/
def altSp (K : Type*) [Field K] : Submodule K (Matrix (Fin 3) (Fin 3) K) := Submodule.span K (Set.range (altM K))

theorem sum_altM (c : Fin 3 → K) : ∑ v, c v • altM K v = !![0, c 0, c 1; -c 0, 0, c 2; -c 1, -c 2, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [altM, altZ, Fin.sum_univ_three]

theorem rank_add_one_le {n : Type*} [Fintype n] (M : Matrix n n K) {v : n → K} (hv : v ≠ 0) (h : M *ᵥ v = 0) :
    M.rank + 1 ≤ Fintype.card n := by
  have h1 : K ∙ v ≤ LinearMap.ker M.mulVecLin := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact h
  have h2 := Submodule.finrank_mono h1
  rw [finrank_span_singleton hv] at h2
  have h3 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h3
  have e : M.rank = finrank K (LinearMap.range M.mulVecLin) := rfl
  omega

theorem rank_altM_le (c : Fin 3 → K) : (∑ v, c v • altM K v).rank ≤ 2 := by
  rw [sum_altM]
  by_cases hc : c = 0
  · subst hc
    have h0 : !![(0 : K), (0 : Fin 3 → K) 0, (0 : Fin 3 → K) 1; -(0 : Fin 3 → K) 0, 0, (0 : Fin 3 → K) 2;
        -(0 : Fin 3 → K) 1, -(0 : Fin 3 → K) 2, 0] = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [h0, Matrix.rank_zero]
    exact Nat.zero_le _
  · have hv : ![c 2, -c 1, c 0] ≠ 0 := by
      intro h
      apply hc
      funext i
      fin_cases i
      · simpa using congrFun h 2
      · simpa using congrFun h 1
      · simpa using congrFun h 0
    have hker : !![0, c 0, c 1; -c 0, 0, c 2; -c 1, -c 2, 0] *ᵥ ![c 2, -c 1, c 0] = 0 := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    have h := rank_add_one_le _ hv hker
    rw [Fintype.card_fin] at h
    omega

theorem two_le_rank_altM : 2 ≤ (altM K 0).rank := by
  have hs : (altM K 0).submatrix ![0, 1] ![0, 1] = !![0, 1; -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [altM, altZ]
  have h : (altM K 0).submatrix ![0, 1] ![0, 1] * !![0, -1; 1, 0] = 1 := by
    rw [hs, Matrix.one_fin_two, Matrix.mul_fin_two]
    norm_num
  have h1 := card_le_rank_of_mul_eq_one _ _ h
  rw [Fintype.card_fin] at h1
  exact h1.trans (rank_submatrix_le _ _ _)

theorem crk_altSp : crk (altSp K) = 2 := by
  refine crk_eq_of (fun A hA => ?_) (Submodule.subset_span ⟨0, rfl⟩) two_le_rank_altM
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hA
  exact rank_altM_le c

theorem blowup_altM : ∑ v, kroneckerMap (· * ·) (altM K v) ((TZ v).map (Int.cast : ℤ → K)) =
    BZ.map (Int.castRingHom K) := by
  ext xr yc
  simp [altM, BZ, kroneckerMap_apply, Matrix.sum_apply]

theorem ncrk_altSp : ncrk (altSp K) = 3 := by
  have hB : BZ.map (Int.castRingHom K) * BinvZ.map (Int.castRingHom K) = 1 := by
    rw [← Matrix.map_mul, BZ_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have h6 := card_le_rank_of_mul_eq_one _ _ hB
  rw [← blowup_altM] at h6
  have h := ncrk_eq_card_of_blowup (altSp K) (altM K) (fun v => Submodule.subset_span ⟨v, rfl⟩)
    (fun v => (TZ v).map (Int.cast : ℤ → K)) (by simp) (by simpa [Fintype.card_prod, mul_comm] using h6)
  rwa [Fintype.card_fin] at h

theorem full_alt : Full K 2 3 := by
  have h := Full.of (altSp K) crk_altSp (by rw [ncrk_altSp, Fintype.card_fin])
  rwa [Fintype.card_fin] at h

/-! ### `X(2, 5)` -/

/-- The coefficient matrices of `X(2, 5)`. -/
def xM (K : Type*) [Field K] (v : Fin (2 * 2 + 1)) :
    Matrix {T : Finset (Fin (2 * 2 + 1)) // T.card = 2 + 1} {S : Finset (Fin (2 * 2 + 1)) // S.card = 2} K :=
  Matrix.of fun T S => (wedgeCoef 2 v T S : K)

/-- The space `X(2, 5) = span(xM)`. -/
def xSp (K : Type*) [Field K] :
    Submodule K (Matrix {T : Finset (Fin (2 * 2 + 1)) // T.card = 2 + 1}
      {S : Finset (Fin (2 * 2 + 1)) // S.card = 2} K) :=
  Submodule.span K (Set.range (xM K))

theorem sum_xM (c : Fin (2 * 2 + 1) → K) : ∑ v, c v • xM K v = Xk K (2 * 2 + 1) 2 c := by
  ext T S
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, xM, Xk, Matrix.of_apply, wedgeCoef_eq]
  exact Finset.sum_congr rfl fun v _ => mul_comm _ _

theorem crk_xSp : crk (xSp K) = 6 := by
  have hmem : Xk K (2 * 2 + 1) 2 (Pi.single 0 1) ∈ xSp K := by
    rw [← sum_xM]
    exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  have hne : (Pi.single 0 1 : Fin (2 * 2 + 1) → K) ≠ 0 := by
    intro h
    simpa using congrFun h 0
  refine crk_eq_of (fun A hA => ?_) hmem (by rw [rank_Xk K 2 (by norm_num) _ hne]; decide)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hA
  rw [sum_xM]
  exact (rank_Xk_le K 2 (by norm_num) c).trans (by decide)

/-- The shifts `(S_{v−2})_{j,c} = [j − c = v − 2]`. -/
def xT (K : Type*) [Field K] (v : Fin (2 * 2 + 1)) : Matrix (Fin (2 + 1)) (Fin (2 + 1)) K :=
  Matrix.of fun j c => if (j : ℤ) - c = (v : ℤ) - ((2 : ℕ) : ℤ) then 1 else 0

theorem blowup_xM : ∑ v, kroneckerMap (· * ·) (xM K v) (xT K v) = (toeplitzB 2).map (Int.cast : ℤ → K) := by
  ext Tj Sc
  simp only [Matrix.sum_apply, kroneckerMap_apply, xM, xT, Matrix.of_apply, Matrix.map_apply, toeplitzB,
    Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero]

theorem ncrk_xSp : ncrk (xSp K) = Fintype.card {S : Finset (Fin (2 * 2 + 1)) // S.card = 2} := by
  refine ncrk_eq_card_of_blowup (xSp K) (xM K) (fun v => Submodule.subset_span ⟨v, rfl⟩) (xT K) (by simp) ?_
  rw [blowup_xM, rank_toeplitzB, Fintype.card_fin, Fintype.card_finset_len, Fintype.card_fin]

theorem full_X : Full K 6 10 := by
  have h := Full.of (xSp K) crk_xSp ncrk_xSp
  rwa [Fintype.card_finset_len, Fintype.card_fin, show Nat.choose (2 * 2 + 1) 2 = 10 by decide] at h

/-! ### The table -/

theorem exists_of_full {r w : ℕ} (h : Full K r w) :
    ∃ (p q : ℕ) (L : Submodule K (Matrix (Fin p) (Fin q) K)), crk L = r ∧ ncrk L = w := by
  obtain ⟨p, L, h1, h2⟩ := h
  exact ⟨p, w, L, h1, h2⟩

theorem full_four : Full K 4 6 := full_alt.add full_alt

theorem full_six : Full K 6 10 := full_X

end TableLower

open TableLower

/-- The values `M(0), …, M(8)`. -/
def Mtable : Fin 9 → ℕ := ![0, 1, 3, 4, 6, 7, 10, 11, 13]

/-- **Lower bounds for `M(r)`, `r ≤ 8`**: over every field `K` there are matrix spaces with `crk = r` and
`ncrk = M(r)`. -/
theorem thm12_1_lower (K : Type*) [Field K] (r : Fin 9) :
    ∃ (p q : ℕ) (L : Submodule K (Matrix (Fin p) (Fin q) K)), crk L = r ∧ ncrk L = Mtable r := by
  fin_cases r
  · exact exists_of_full full_zero
  · exact exists_of_full full_one
  · exact exists_of_full full_alt
  · exact exists_of_full (full_one.add full_alt)
  · exact exists_of_full full_four
  · exact exists_of_full (full_one.add full_four)
  · exact exists_of_full full_six
  · exact exists_of_full (full_one.add full_six)
  · exact exists_of_full (full_alt.add full_six)

end PaperIII

end
