module

public import PaperVIII.CubeRoot

/-!
# Paper VIII: summary

Theorem, lemma and display numbers refer to the paper (Zenodo `10.5281/zenodo.25503975`).

Formalized, with no named input (the results of Paper III, Sections 2–4, are proved in this package):

* The first inequality of Paper VI, Lemma 3.1 (1), in residual form, and its transpose, for a matrix space
  in normal form (`Residual.lean`, `ResidualBound.lean`): a compression of `Q(L)` (resp. `R(L)`) gives a residual space with
  `ncrk L ≤ k + ncrk(res)` (`ncrk_le_add_lncrk_resQ`, `ncrk_le_add_lncrk_resR`) and
  `crk(res) + crk R(L) + 2 crk(Q(L)|_U) ≤ k + dim Y` (`lcrk_resQ_le`), resp.
  `crk(res) + crk Q(L) + 2 crk([R(L)|_C]_Y) ≤ k + codim U` (`lcrk_resR_le`). The rank bound comes from the
  pointwise inequality `finrank_range_resMap_add_le` and `rank [[P, Q], [R, 0]] ≤ k`.
* Lemma 2.1 (1)–(2), the simultaneous two-sided canonical form (`TwoSided.lean`): a point `B₀` where `Q` and `R`
  attain their commutative ranks, normal forms of `Q(L)` and `R(L)` at `B₀` (`exists_normal_form_at`,
  `nfLin`), and the shared block `σ ∘ R(ψ_Q B) = Q(ψ_R B) ∘ τ` (`twoSided_setup`, `shared_block`), from the
  polarization `R(B₀) Q(B) + R(B) Q(B₀) = 0` (`polarize`).
* The combinatorial core of the proof of Theorem 1.1 (`Core.lean`): `core_numbers`.
* **Theorem 1.1 (2)** (`CubeRoot.lean`): for every matrix space `X`, `ncrk X ≤ 2r − (3/4) r^{1/3}` with
  `r = crk X`, over an infinite field (`cubeRoot_bound`, from `cubeRoot_bound_fin` for spaces of
  `Fin p × Fin q` matrices); over every field `F` with `r = crk(L_{F̄})`
  (`cubeRoot_bound_anyField`); and for the slice rank of an order-3 tensor over every field
  (`sliceRank_cubeRoot`). The induction step is `step_contra` (`Analytic.lean`), with the inequality (1)
  checked by explicit rational bounds, uniformly for `r ≥ 129`; the base cases `r ≤ 128` are `base_bound`.

The explicit bound of Theorem 1.2 (1) and Theorem 1.1 (1) are in the modules `Coupled.lean` and `Exponents.lean`,
which are not imported here: they also use the master step and the chain of Steps 2–3 of Paper VII, Section 3, from the
modules of the Paper VII Lean record included in this package (`StepLink.lean`, `TCap.lean`), and Steps 1–3 of
Section 3 for a general exponent (`StepGen.lean`) with the thresholds at `α = 3/8` (`Thr38.lean`):

* **The explicit bound of Theorem 1.2 (1)** (`coupled38`), with no named input: `ncrk X ≤ 2r − (2/3) r^{3/8}`
  (the base range `16 ≤ r ≤ 1024` comes from Paper VII, Theorem 1.2 (1), in the included modules of its Lean
  record); and
  `ncrk X ≤ 2r − (1/2) r^{3/8}` (`coupled38_half`, with the base range from Theorem 1.1 (2)); over every field and
  for slice rank (`coupled38_anyField`, `sliceRank38`, `coupled38_half_anyField`, `sliceRank38_half`).
* **Theorem 1.1 (1)** (`thm11_1`, `thm11_1_anyField`, `thm11_1_sliceRank`), with no named input: for every
  positive root `α₁` of `f₁(α) = 1` and every `0 < α < α₁`, the bound `2r − (1/2) r^α`.

The explicit bounds of Theorem 1.2 (2)–(3) are in the modules `Coupled39.lean`, `Partition.lean`,
`Partition39.lean` and `PartitionInf.lean`, which are not imported here either. They add the combinatorial core of
Section 4, part (2), with the lift (`Core2.lean`, `Lift.lean`), Steps 1–3 with the intermediate bounds
(`step_gen2`), the chain of Paper VII, Section 3, Step 3, for the block `Q₀` (`Chain2.lean`), and the thresholds and
the final contradiction at `α = 39/100` (`Thr39.lean`, `Final39.lean`):

* **The explicit bound of Theorem 1.2 (2)** (`coupled39`), with no named input: `ncrk X ≤ 2r − (1/2) r^{39/100}`
  (the base range `r ≤ 4096` comes from Theorem 1.2 (1)); over every field and for slice rank (`coupled39_anyField`,
  `sliceRank39`); and `ncrk X ≤ 2r − (1/2) r^α` for every `0 < α ≤ 39/100` (`defect_le39`).
* **Theorem 1.2 (3) for the exponents `3/8` and `39/100`**, with no named input: `δ_M(r) ≥ (2/3) r^{3/8}` and
  `δ_M(r) ≥ (1/2) r^{39/100}` for `r ≥ 2` (`deltaM38`, `deltaM39`; `deltaM_half`, `deltaM_half39` for smaller
  exponents), and the partition-rank bounds
  for an `𝓜_d`-matrix over a finite field with `MRk_F(M) = r` (`pr38`, `pr39`); under the paper's hypothesis
  (`F` infinite, or `MRk_F(M) = r`), in the encoding of the included MLNC modules (`pr38_any`, `pr39_any`,
  `PartitionInf.lean`).

The roots of Theorems 1.1 and 1.2 (1) are treated in `Roots1.lean` and `Roots2A.lean`, which are not imported
here either. `f₁(α) = 1` has a unique positive root `α₁*`, it lies in `(1/3, 3/8)`, and `f₁(α) < 1` for
`0 < α < α₁*` (`f1_root`, `f1_root_bounds`, `f1_lt_one_of_lt`). Every root of `f_{2A}(α) = 1/4` in
`(log₂(6/5), 1/2)` lies in `(3/8, 39/100)`, and one exists (`f2A_root_bounds`, `f2A_root`); both bases of `f_{2A}`
are positive for `α > log₂(6/5)` (`f2A_bases_pos`). With `defect_le39` this gives, for every such root `α_{2A}` and
every `0 < α < α_{2A}`, the bound `2r − (1/2) r^α`: the existence claim of Theorem 1.2 (1) (`thm12_1`,
`thm12_1_anyField`, `thm12_1_sliceRank`); the root is unique (`Roots2B.lean`, below).

Theorem 1.2 (2)–(3) for every exponent below `α₂*` are in `Alpha2.lean`, `Alpha2U.lean`, `FinalGen.lean`,
`ThrGen.lean`, `CoupledGen.lean` and `PartitionGen.lean`, which are not imported here either. With
`L = max(0, v_lo)^α` (the paper's `L` where `v_lo ≥ 0`), `L = R` has a unique root `α₂*` (`alpha2`) in `(1/3, 1/2]`;
it lies in `(39/100, 395/1000)`, and `v_lo(α₂*) > 0` (`alpha2_spec`, `alpha2_unique`, `vlo_alpha2_pos`). With no
named input, for every `0 < α < α₂*` there is `c ∈ (0, 1]` with `ncrk X ≤ 2r − c r^α` (`thm12_2`,
`thm12_2_anyField`, `thm12_2_sliceRank`), `δ_M(r) ≥ c r^α` for `r ≥ 2` (`thm12_3_deltaM`) and the partition-rank
bounds with defect `c r^α` (`thm12_3_pr`). For `39/100 < α < α₂*` the thresholds come from the limiting conditions
at `u = 0` by continuity (`thrGen`), and the final contradiction from the concavity of `φ` (`contraGen`,
`finalGen`).

The remaining analytic statements of Theorem 1.2 are in `Roots2B.lean` and `Alpha2V.lean`, which are not imported
here either: `f_{2A}` is strictly increasing on `(log₂(6/5), 1/2]`, so `f_{2A}(α) = 1/4` has a unique root `α_{2A}*`
(`alpha2A`) in `(log₂(6/5), 1/2)`, in `(3/8, 39/100)` (`f2A_lt_of_lt`, `alpha2A_spec`, `thm12_1_final`); `v_lo(α) = 0`
has a unique root `α_vlo0` (`alphaVlo0`) in `(log₂(11/10), 1/2)`, in `(1/3, 1/2)`, and `α₂* < α_vlo0`
(`alphaVlo0_spec`, `alpha2_lt_alphaVlo0`); `L` is strictly decreasing on `(1/3, α_vlo0]` and `L > R` on `(1/3, α₂*)`
(`Lfun_lt_of_lt`, `LR_gt_of_lt`).
-/
