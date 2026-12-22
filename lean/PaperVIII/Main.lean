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
-/
