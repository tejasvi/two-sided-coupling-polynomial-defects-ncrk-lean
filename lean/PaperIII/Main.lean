module

public import PaperIII.HigherId
public import PaperIII.Thm12One
public import PaperIII.Thm12Two
public import PaperIII.Thm12Three
public import PaperIII.Alt3
public import PaperIII.Lemma41Two
public import PaperIII.DeltaMTwo
public import PaperIII.LogGap
public import PaperIII.SuperLogSpaces
public import PaperIII.Prop33
public import PaperIII.Prop35
public import PaperIII.Prop35Eight
public import PaperIII.MFour
public import PaperIII.TowerBounds
public import PaperIII.FinalForms
public import PaperIII.AnyField
public import PaperIII.SliceRank
public import PaperIII.TableLowerC
public import PaperIII.DimBounds
public import PaperIII.ExactTable

/-!
# Paper III, Sections 3–4 (with parts of Sections 2 and 5): summary

Formalized (no hypotheses beyond the stated ones):

* Lemma 3.1 (1) — `block_S_RPkQ`, `higher_id`: `S ≡ 0` and `R Pᵏ Q ≡ 0` for all `k ≥ 0`.
* Lemma 3.2 — `alt3_row_syzygy`, `alt3_col_syzygy` (over every field).
* Theorem 1.2 (1), arithmetic — `H12_closed`, `H12_strictMono`, `le_H12`, `H12_add_three_le`; for
  matrix spaces `ncrk_le_H12_of`, `ncrk_le_two_mul_sub_three_of`, from Lemma 3.1 (2) (`BlockStep`) and the
  base cases `r = 4` (earlier paper), `r = 5` (Proposition 3.3), `r = 8, 12` (Proposition 3.5).
* Theorem 1.2 (2), second part — `defect_ge_of_threshold`, `defect_ge_log`, `defect_ge_log_all`,
  `r0seq_le`, for an abstract `Δ`, from the first assertion of Theorem 1.2 (2) (`R_next`; an input of these
  abstract-`Δ` results, proved for matrix spaces over an infinite field by `spaceBound_step`), `Δ(t) ≥ 3` for
  `t ≥ 7` and, for `defect_ge_log_all`, `Δ ≥ 1`.
* Theorem 1.2 (3), main display — `defect_superlog` from Lemma 4.2's conclusion (`Bootstrap`), `Δ(t) ≤ t` and
  Theorem 1.2 (2); `defect_superlog_of` below combines it with the second part of Theorem 1.2 (2).
* Lemma 4.1 (1) — `lemma41_part1` (numerical core), `lemma41_part1_space`, and `lemma41_part1_normal` (normal
  form over an infinite field; `crk Q + crk R ≤ r` is proved via `crk_blkQ_add_crk_blkR_le`);
  Lemma 4.1 (2) — `lemma41_dR`, `lemma41_dQ`.
* Theorem 1.3 (2), bounds on `δ_M` — `deltaM_ge_s2` (a), `deltaM_eight` (b), `deltaM_pow` (c),
  `deltaM_ge_log` (d), `deltaM_superlog` (e); `deltaM_superlog_of` below derives (e) from the inputs of
  `defect_superlog_of`.
* Generic points — `exists_common`.
* Lemma 4.1 (3) — `lemma41_part3_min_comp` (every minimal compression of `R(L)` is `(r − D, 0)`),
  `lemma41_part3` (`R(L)` maps into a subspace of dimension `r − D`) and `finrank_lcol_add_le` (the images of
  `L` span at most `2r − D` dimensions), over an infinite field, from `Δ ≥ 1` and `Δ(t) ≥ D` for `t ≥ r₀` on
  all matrix spaces.
* Normal form and Lemma 3.1 (2) — `exists_normal_form`, `ncrk_le_add_ncrk_blkQ`, `ncrk_le_add_ncrk_blkR`,
  `blockStep`; hence `ncrk_add_s2_le` (`ncrk ≤ 2r − s₂(r)`) and `spaceBound_one` (`Δ ≥ 1`), over an
  infinite field.
* Theorem 1.2 (1) for matrix spaces over an infinite field from the base cases only — `ncrk_le_H12_inf`.
* Theorem 1.2 (2) for matrix spaces over an infinite field — `spaceBound_step` (the first assertion, with no
  further input), `spaceBound_three` (`Δ ≥ 3` for `crk ≥ 7`) and `ncrk_log_bound`, `ncrk_log_bound_all`
  (`ncrk(L) ≤ 2r − ⌊(log₂ r)/3⌋ − 1 − 1_{r ≥ 7}`), from the base cases `r = 4, 5, 8, 12` of Theorem 1.2 (1)
  only.
* Lemma 4.2 for matrix spaces over an infinite field — `spaceBound_bootstrap` (from `lemma42_core`; the
  blocks of a minimal compression are `compBlocks`), and its `Bootstrap` form `bootstrap_defectK` for the
  least defect `defectK K`.
* Theorem 1.2 (3) for matrix spaces over an infinite field — `ncrk_superlog`, from the base cases
  `r = 4, 5, 8, 12` of Theorem 1.2 (1) only. Also `crk_le_ncrk`.
* Proposition 3.3 (`M(5) ≤ 7`) over an infinite field — `ncrkBound_five`, from the classification of matrix
  spaces of commutative rank at most 2 in the form `Alt3Classification K` (a space with `crk = 2`,
  `ncrk = 3` is the full `Alt₃` in a `3 × 3` block; `alt3Type_full` checks that the full `Alt₃` has this
  form). Cases `prop33_case1`, `prop33_case2`; the third case is
  the transpose (`ncrk_map_tr`, `crk_map_tr`). Tools: `alt3_left_outer` (from Lemma 3.2),
  `bilin_vanish_of_generic`. Corollaries with the base case `r = 5` replaced by `Alt3Classification K`:
  `ncrk_le_H12_alt3`, `ncrk_log_bound_alt3`, `ncrk_superlog_alt3`.
* Proposition 3.5, case `r = 12` (`M(12) ≤ 21`) over an infinite field — `ncrkBound_twelve`, from
  `Alt3Classification K` and `M(4) ≤ 6`. Lemma 4.1 (1)–(2) with `D = 2` give `crk Q = 6`, `ncrk Q = 10` and
  `d_Q = 12`; the second level `lcol_le_ten` (via `level2_kerR`, `level2_colSpanQ`, `level2_comp`,
  `level2_lcol`) shows that a space with `crk = 6` and `ncrk = 10` has images spanning at most `10`
  dimensions. Tools: `spaceBound_two_three` (`Δ(t) ≥ 2` for `t ≥ 3`), `proj_kerR` (the projection step of
  Lemma 4.1 (2)), `kerR_tr` (transposition), `lcol_three` (from the classification, the images of a space of
  linear maps with `lcrk = 2` and `lncrk = 3` span at most `3` dimensions). Corollaries with
  the base cases `r = 5` and `r = 12` replaced by `Alt3Classification K`: `ncrk_le_H12_cl`,
  `ncrk_le_two_mul_sub_three_cl`, `ncrk_log_bound_cl`, `ncrk_superlog_cl`.
* Lemma 3.4 over an infinite field — `lemma34` (matrix form), `lemma34_lin` (form for spaces of linear
  maps), `lemma34_core` (normal form), from `Alt3Classification K`: a space with `6` columns, `crk = 4` and
  `ncrk = 6` has images spanning at most `7` dimensions. Tools: `exists_generic_lin3`, `exists_normal_form'`.
* Proposition 3.5, case `r = 8` (`M(8) ≤ 13`) over an infinite field — `ncrkBound_eight`, from
  `Alt3Classification K` and `M(4) ≤ 6`: `top8_kerR`, `top8_colSpanQ` (`d_R = d_Q = 8`), `top8_core`,
  `top8_comp` (the images of `R(L)` lie in a subspace of dimension at most `6`; a minimal compression of
  `R(L)` is `(6, 0)`), then `top8_comp` for the transpose, and Lemma 3.4 for the restriction of `Q(L)` to a
  complement of a subspace of codimension at most `6` on which every `Q(B)` vanishes. Corollaries from
  `Alt3Classification K` and `M(4) ≤ 6` only:
  `ncrk_le_H12_cls`, `ncrk_le_two_mul_sub_three_cls`, `ncrk_log_bound_cls`, `ncrk_superlog_cls`.
* The base case `r = 4` (`M(4) ≤ 6`) over an infinite field — `ncrkBound_four`, from `Alt3Classification K`:
  `ncrk = 7` would make both blocks of type `Alt₃`, which `alt3_blocks_false` (the argument of Proposition 3.3,
  case `(2, 2)`, for every `r ≤ 5`) excludes. Corollaries from `Alt3Classification K` only, with all four base
  cases derived: `ncrk_le_H12_classif`, `ncrk_le_two_mul_sub_three_classif`, `ncrk_log_bound_classif`,
  `ncrk_superlog_classif`.
* Theorem 1.2 (3) beyond its main display — the tower `tower` (`T_0 = 1`, `T_{k+1} = 2^{T_k}`) and `logstar`
  (`log₂*`); `Rseq_add_le_tower` (`32 R_K + 6 ≤ T_{K+4}`). For an abstract `Δ` with the inputs of
  `defect_superlog`: `defect_superlog_tower` (the bound for every `r ≥ T_{K+4}`), `defect_div_log_tendsto`
  (`Δ(r)/log r → ∞`) and `defect_logstar` (for `r > T_5`, the bound with `K = log₂* r − 5` and every factor
  `log₂^{(j)}(r)/48 > 1365`). For matrix spaces over an infinite field, from `Alt3Classification K` only:
  `ncrk_superlog_tower`, `defectK_div_log_tendsto`, `ncrk_logstar`.
* The classification of matrix spaces of commutative rank 2 and non-commutative rank 3, over every infinite
  field — `alt3Classification : Alt3Classification K` (`Alt3Class.lean`), following the self-contained proof
  of the earlier paper: a normal form with explicit changes of basis (`exists_normal_form_mat`,
  `Alt3Type.of_map`); the cases where `R(L)` kills a line or `Q(L)` maps into a line give `ncrk ≤ 2`
  (`ncrk_le_two_of_kill_line`, `ncrk_le_two_of_Q_line`); `alt3_normal` is the case analysis in normal form,
  and in the remaining case `alt3_normal_core` finds the `Alt₃` structure, using the two-term syzygy
  `koszul2`.
* Hence, over every infinite field with no named input (`FinalForms.lean`): the base cases
  `ncrkBound_four_final`, `ncrkBound_five_final`, `ncrkBound_eight_final`, `ncrkBound_twelve_final`, Lemma 3.4
  (`lemma34_final`), and Theorem 1.2 (1)–(3) for matrix spaces: `ncrk_le_H12_final`,
  `ncrk_le_two_mul_sub_three_final`, `ncrk_log_bound_final`, `ncrk_superlog_final`,
  `ncrk_superlog_tower_final`, `defectK_div_log_tendsto_final`, `ncrk_logstar_final`.
* Lemma 2.1 without `PR_F` (`AnyField.lean`): for an algebraic extension `K/F`, `ncrk_K(L_K) = ncrk_F(L)`
  (`ncrk_bc_eq`; `ncrk_bc_le` for every extension, and the descent `ncrk_le_ncrk_bc` via the filtration
  argument `blowup`). Hence the bounds of Theorem 1.2 (1)–(3) for matrix spaces over every field `F`, finite or
  infinite,
  with no named input and with `crk` taken over the algebraic closure: `ncrk_le_H12_anyField`,
  `ncrk_le_two_mul_sub_three_anyField`, `ncrk_log_bound_anyField`, `ncrk_superlog_anyField`,
  `ncrk_superlog_tower_anyField`, `ncrk_logstar_anyField`.
* Theorem 1.2 (4), order-3 slice rank over every field `F` (`SliceRank.lean`): `sliceRank_le_ncrk`
  (`SR_F(T) ≤ ncrk_F` of the slice pencil, via a minimal compression), `genRank_eq_crk` (`r` is the
  commutative rank of the pencil over `F̄`), and `sliceRank_le_H12`, `sliceRank_le_two_mul_sub_three`,
  `sliceRank_log_bound`, `sliceRank_superlog`, `sliceRank_superlog_tower`, `sliceRank_logstar`. The slice rank
  is attained (`sliceRank_spec`) and no decomposition is shorter (`sliceRank_le_card`).
* Theorem 1.2 (1), the lower bounds behind the exact table (`TableLowerA.lean`, `TableLowerB.lean`,
  `TableLowerC.lean`): `thm12_1_lower`, over every field `K` and for each `r ≤ 8`, a matrix space with
  `crk = r` and `ncrk = Mtable r`, where `Mtable = (0, 1, 3, 4, 6, 7, 10, 11, 13)`. With the upper bound
  `ncrk ≤ H₁₂(crk)` and `H12_eq_Mtable` this is the exact table `M(0..8)` (`exact_table`, `ExactTable.lean`); in
  particular `Δ(6) = 2`, so the threshold `r = 7` of Theorem 1.2 (1) is exact.
* Theorem 1.4 (1) and the upper bound of Theorem 1.4 (2) (`DimBounds.lean`): `ncrk_eq_crk_of_finrank_le_two`
  (`dim L ≤ 2` gives `ncrk L = crk L`) and `ncrk_le_of_finrank_le_three` (`dim L ≤ 3` gives
  `ncrk L ≤ ⌊3 crk L / 2⌋`) over an infinite field, via `ncrk_le_of_pencil` (a Krylov-space compression in
  normal form, in place of the Kronecker canonical form); over every field `F`, with `crk` over `F̄`:
  `ncrk_eq_crk_of_finrank_le_two_anyField`, `ncrk_le_of_finrank_le_three_anyField`.
* Spaces of linear maps — `lncrk_map_arrowCongr` (invariance of `ncrk` under changes of basis) and
  `SpaceBound.lin` (transfer of bounds from matrix spaces to spaces of linear maps).
-/

@[expose] public section

namespace PaperIII

/-- **Theorem 1.2 (2) and (3) together**, from the base `Δ(t) ≥ 3` for `t ≥ 7` (Theorem 1.2 (1)), `Δ(t) ≤ t`,
the first assertion of Theorem 1.2 (2) (`hstep`) and Lemma 4.2's conclusion (`Bootstrap`): `Δ(r) ≥ c_K ∏_{j=1}^K log₂^{(j)} r` for `r ≥ R_K`. -/
theorem defect_superlog_of (Δ : ℕ → ℕ) (hle : ∀ t, 1 ≤ t → Δ t ≤ t) (hbase : ∀ t, 7 ≤ t → 3 ≤ Δ t)
    (hstep : ∀ D r₀, 1 ≤ D → 1 ≤ r₀ → (∀ t, r₀ ≤ t → D ≤ Δ t) → ∀ r, rnext D r₀ ≤ r → D + 1 ≤ Δ r)
    (hboot : Bootstrap Δ) :
    ∀ K, 1 ≤ K → ∀ r : ℕ, Rseq K ≤ r →
      cK K * ∏ j ∈ Finset.range K, ilog (j + 1) (r : ℝ) ≤ Δ r :=
  defect_superlog Δ hle (fun t ht => defect_ge_log Δ hbase hstep t ht) hboot

/-- **Theorem 1.3 (2), the super-logarithmic bound on `δ_M`**, from `M` monotone, `t ≤ M(t) ≤ H₁₂(t)`, and
the first assertion of Theorem 1.2 (2) and Lemma 4.2's conclusion for `Δ_M(t) = 2t − M(t)`: `δ_M(r) ≥ c_K ∏_{j=1}^K log₂^{(j)} r` for
`r ≥ 4 R_K`. -/
theorem deltaM_superlog_of (M : ℕ → ℕ) (hmono : Monotone M) (hH : ∀ t, M t ≤ H12 t)
    (hge : ∀ t, t ≤ M t)
    (hstep : ∀ D r₀, 1 ≤ D → 1 ≤ r₀ → (∀ t, r₀ ≤ t → D ≤ 2 * t - M t) →
      ∀ r, rnext D r₀ ≤ r → D + 1 ≤ 2 * r - M r)
    (hboot : Bootstrap fun t => 2 * t - M t) :
    ∀ K, 1 ≤ K → ∀ r : ℕ, 4 * Rseq K ≤ r →
      cK K * ∏ j ∈ Finset.range K, ilog (j + 1) (r : ℝ) ≤ deltaM M r := by
  intro K hK r hr
  have hM2 : ∀ t, M t ≤ 2 * t := fun t => (hH t).trans (by have := H12_add_s2_le t; omega)
  refine deltaM_superlog M hmono hM2 hK (fun t ht => ?_) hr
  exact defect_superlog_of (fun t => 2 * t - M t) (fun t _ => by have := hge t; omega)
    (fun t ht => by have := H12_add_three_le t ht; have := hH t; omega) hstep hboot K hK t ht

/-- **Theorem 1.2 (1) for matrix spaces over an infinite field**, from the base cases `r = 4` (earlier
paper), `r = 5` (Proposition 3.3), `r = 8, 12` (Proposition 3.5): `ncrk L ≤ H₁₂(crk L)`. -/
theorem ncrk_le_H12_inf {K : Type*} [Field K] [Infinite K] (h4 : NcrkBound K 4 6)
    (h5 : NcrkBound K 5 7) (h8 : NcrkBound K 8 13) (h12 : NcrkBound K 12 21) :
    ∀ r, NcrkBound K r (H12 r) :=
  ncrk_le_H12_of blockStep h4 h5 h8 h12

/-- **Theorem 1.2 (3) for matrix spaces over an infinite field**, with the base case `r = 5` derived from
the classification of spaces of commutative rank at most 2. -/
theorem ncrk_superlog_alt3 {K : Type*} [Field K] [Infinite K] (hcl : Alt3Classification K)
    (h4 : NcrkBound K 4 6) (h8 : NcrkBound K 8 13) (h12 : NcrkBound K 12 21) (κ : ℕ) (hκ : 1 ≤ κ)
    {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] (X : Submodule K (Matrix p q K))
    (hX : Rseq κ ≤ crk X) :
    cK κ * ∏ j ∈ Finset.range κ, ilog (j + 1) (crk X : ℝ) ≤ ((2 * crk X - ncrk X : ℕ) : ℝ) :=
  ncrk_superlog h4 (ncrkBound_five hcl) h8 h12 κ hκ X hX

/-- **Theorem 1.2 (3) for matrix spaces over an infinite field**, with the base cases `r = 5` and `r = 12`
derived from the classification of spaces of commutative rank at most 2. -/
theorem ncrk_superlog_cl {K : Type*} [Field K] [Infinite K] (hcl : Alt3Classification K)
    (h4 : NcrkBound K 4 6) (h8 : NcrkBound K 8 13) (κ : ℕ) (hκ : 1 ≤ κ)
    {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] (X : Submodule K (Matrix p q K))
    (hX : Rseq κ ≤ crk X) :
    cK κ * ∏ j ∈ Finset.range κ, ilog (j + 1) (crk X : ℝ) ≤ ((2 * crk X - ncrk X : ℕ) : ℝ) :=
  ncrk_superlog h4 (ncrkBound_five hcl) h8 (ncrkBound_twelve hcl h4) κ hκ X hX

/-- **Theorem 1.2 (3) for matrix spaces over an infinite field**, with the base cases `r = 5, 8, 12` derived
from the classification of spaces of commutative rank at most 2: the only other input is `M(4) ≤ 6`. -/
theorem ncrk_superlog_cls {K : Type*} [Field K] [Infinite K] (hcl : Alt3Classification K)
    (h4 : NcrkBound K 4 6) (κ : ℕ) (hκ : 1 ≤ κ)
    {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] (X : Submodule K (Matrix p q K))
    (hX : Rseq κ ≤ crk X) :
    cK κ * ∏ j ∈ Finset.range κ, ilog (j + 1) (crk X : ℝ) ≤ ((2 * crk X - ncrk X : ℕ) : ℝ) :=
  ncrk_superlog h4 (ncrkBound_five hcl) (ncrkBound_eight hcl h4) (ncrkBound_twelve hcl h4) κ hκ X hX

/-- **Theorem 1.2 (3) for matrix spaces over an infinite field** from the classification of spaces of
commutative rank at most 2 only: all four base cases `r = 4, 5, 8, 12` are derived from it. -/
theorem ncrk_superlog_classif {K : Type*} [Field K] [Infinite K] (hcl : Alt3Classification K) (κ : ℕ)
    (hκ : 1 ≤ κ) {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (X : Submodule K (Matrix p q K)) (hX : Rseq κ ≤ crk X) :
    cK κ * ∏ j ∈ Finset.range κ, ilog (j + 1) (crk X : ℝ) ≤ ((2 * crk X - ncrk X : ℕ) : ℝ) :=
  ncrk_superlog_cls hcl (ncrkBound_four hcl) κ hκ X hX

end PaperIII

end
