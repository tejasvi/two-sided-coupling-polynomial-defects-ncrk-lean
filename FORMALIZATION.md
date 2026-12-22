# Lean formalization: Paper VIII, Lemma 2.1, Theorem 1.1 and Theorem 1.2 (explicit bounds)

Source: Paper VIII, T. S. Tomar, *Simultaneous Two-Sided Coupling and Improved Polynomial Defects Below `2r`
for Non-Commutative Rank, Slice Rank, and Partition Rank* (2026), Zenodo `10.5281/zenodo.25503975`, aiXiv
`2612.08232v1`: Section 2 (Lemma 2.1), Section 3 (Theorem 1.1) and Section 4 (Theorem 1.2).
Theorem, lemma and display numbers refer to that paper. Toolchain: Lean 4.35.0, Mathlib `56a00585`. The package
is standalone and depends only on Mathlib. It consists of three parts:

- `PaperIII/`, the Lean formalization of results of Paper III (Sections 3–4, with parts of Sections 2 and 5),
  included byte-identically from version 6 of the Paper III Lean record (Zenodo `10.5281/zenodo.25500860`),
  where it is documented and audited. It
  provides `crk`, `ncrk`, compressions, the base change `bc K L` and Paper III, Lemma 2.1 (`ncrk_bc_eq`; the direction
  `ncrk_le_ncrk_bc` is the one used), slice rank
  (`sliceRank`, `genRank`, `sliceRank_le_ncrk`), Paper III, Lemma 3.1 (`higher_id`), the normal form and the bounds of
  Paper III, Theorem 1.2 (1)–(2) used for the base cases.
- The modules of the Paper VII Lean record (version 1, Zenodo `10.5281/zenodo.25508796`) that Theorem 1.2
  uses: `PaperVII/` (18 modules) and the parts of the packages it builds on, `TensorRanksII/` (10), `MLNC/` (37),
  `PaperIV/` (21), `PaperVI/` (14) and `Bridge/` (4), 104 modules in all, included byte-identically. (Through
  `PaperIII.FinalForms` they also use 29 modules of the Paper III part, which that record includes in the same
  version.) They provide the lemmas of the master step of
  Paper VII (Proposition 2.2 as `PaperVII.master_abstract`, `univ_comp`, `comp_blocks`, `quot_block`), the
  real-number lemmas of its Section 3 (`gF`, `g_ge`, `g_eq`, `F_mono`), the originals `PaperVII.core_normalized`
  and `PaperVII.poly_contra` of the two adapted copies (notes 8–9), its Theorem 1.2 (1)
  (`PaperVII.logBound`, proved there with no named input), and Paper III, Theorem 1.3 as proved there: (1)–(2)
  for finite fields in the encoding of the Paper IV modules (`MLNCBridge.PaperIII_Thm13_holds`), and (2) under the
  paper's hypothesis in the encoding of the MLNC modules (`MLNC.thm_pr_ub`); these give the partition-rank bounds.
  Their definitions of `crk` and `ncrk` (`TensorRanksII`) are the same as those of the Paper III part, so statements
  transfer by `rfl` (`crk_eq_tr`, `ncrk_eq_tr` in `Coupled.lean`).
- `PaperVIII/`, 26 modules for the results below.

`AxiomsCheck/PaperVIIIAxioms.lean` prints the axioms of 72 declarations: the 16 of version 1, all named in
`PaperVIII/Main.lean`, and the 56 added in versions 2 and 3, all named in the statements table.
Each depends only on `propext`, `Classical.choice` and `Quot.sound`. The `PaperIII` and `PaperVIII` sources
contain no `sorry`, no `axiom`, no `native_decide` and no `set_option`. The included modules of the Paper VII
record contain no `sorry`, `axiom` or `native_decide`, and one linter option
(`set_option linter.unusedSectionVars false` in `MLNC/TightSup.lean`).

## Statements

`gfun x = (3/4) x^{1/3}`, `cbrt x = x^{1/3}` and `gpow c α x = c x^α` (`Real.rpow`).

| Paper | Lean | Inputs taken as arguments |
|---|---|---|
| Theorem 1.1 (2) over an infinite field: every matrix space `X` with `crk X = r` has `ncrk X ≤ 2r − (3/4) r^{1/3}`, for every `r ≥ 0` | `cubeRoot_bound` (`CubeRoot.lean`) | none (infinite field) |
| Theorem 1.1 (2) over every field `F`: `ncrk_F(L) ≤ 2r − (3/4) r^{1/3}` with `r = crk(L_{F̄})`, the commutative rank over the algebraic closure; hence `M(r) ≤ 2r − (3/4) r^{1/3}` | `cubeRoot_bound_anyField` (`CubeRoot.lean`) | none |
| Theorem 1.1 (2) for slice rank over every field: `SR_F(T) ≤ 2r − (3/4) r^{1/3}` with `r = max_{x ∈ F̄^a} rank M(x)` | `sliceRank_cubeRoot` (`CubeRoot.lean`) | none |
| Lemma 2.1 (1)–(2), the simultaneous two-sided canonical form, in coordinate-free form (see Differences); (1) is the common generic point `exists_generic_lin2` of the Paper III part | `twoSided_setup` (which states `ψ_Q`, `ψ_R` existentially; their link to `Q`, `R` and the point `B₀` is in `shared_block`, the `nfLin` lemmas and `exists_normal_form_at`), `shared_block`, `polarize`, `exists_normal_form_at` (`TwoSided.lean`, `PointedNF.lean`) | none (infinite field) |
| Paper VI, Lemma 3.1 (1), first inequality, in residual form (`crk(res)` in place of `r_min`; this form implies `p ≥ 2 crk(Q₁₂) − Δ_Q`), for a compression of `Q(L)`, and its transpose for a compression of `R(L)` | `ncrk_le_add_lncrk_resQ`, `lcrk_resQ_le`; `ncrk_le_add_lncrk_resR`, `lcrk_resR_le` (`Residual.lean`, `ResidualBound.lean`) | none (infinite field) |
| The combinatorial core of the proof of Theorem 1.1: display (5) and the combinatorial inequalities behind displays (6), (7), in terms of commutative and non-commutative ranks of explicit matrix spaces | `core_numbers` (`Core.lean`) | none (infinite field) |
| The induction step of Theorem 1.1 (2) at `r ≥ R₀ + 1 = 129`: the real inequalities (3), (4), (6), (7) and (1) | `step_contra` (`Analytic.lean`) | the induction hypothesis, as a hypothesis on an abstract predicate, and the numbers of `core_numbers` |
| The base cases `r ≤ R₀ = 128` | `base_bound` (`CubeRoot.lean`) | none (infinite field) |
| **Theorem 1.2 (1)**, explicit bound, over an infinite field: `ncrk X ≤ 2r − (2/3) r^{3/8}` with `r = crk X`, for every `r ≥ 0` | `coupled38` (`Coupled.lean`) | none (its base range `16 ≤ r ≤ 1024` uses Paper VII, Theorem 1.2 (1), `PaperVII.logBound`, from the included modules) |
| Theorem 1.2 (1), explicit bound, over every field and for slice rank | `coupled38_anyField`, `sliceRank38` (`Coupled.lean`) | none |
| The bound `ncrk X ≤ 2r − (1/2) r^{3/8}` (Theorem 1.2 (1) with the constant `1/2`), over an infinite field, over every field and for slice rank | `coupled38_half`, `coupled38_half_anyField`, `sliceRank38_half` (`Coupled.lean`) | none |
| **Theorem 1.1 (1)**: for every positive root `α₁` of `f₁(α) = 1` (the paper's `α₁* ≈ 0.354366`) and every `0 < α < α₁`, `ncrk ≤ 2r − c r^α` with `c = 1/2`; over an infinite field, over every field and for slice rank | `thm11_1`, `thm11_1_anyField`, `thm11_1_sliceRank` (`Exponents.lean`), from `defect_le38` (every `0 < α ≤ 3/8`) and `lt_38_of_f1_le_one` | none |
| **Theorem 1.1, the root `α₁*`**: `f₁(α) = 1` has a unique positive root `α₁*`, it satisfies `1/3 < α₁* < 3/8`, and `f₁(α) < 1` for every `0 < α < α₁*` | `f1_root`, `f1_root_bounds`, `f1_lt_one_of_lt` (`Roots1.lean`) | none |
| **Theorem 1.2 (1), the existence claim**: for every root `α_{2A}` of `f_{2A}(α) = 1/4` in `(log₂(6/5), 1/2)` and every `0 < α < α_{2A}`, `M(r), SR_F(T) ≤ 2r − (1/2) r^α`; over an infinite field, over every field and for slice rank | `thm12_1`, `thm12_1_anyField`, `thm12_1_sliceRank` (`Roots2A.lean`) | none |
| Theorem 1.2 (1), analytic statements on `f_{2A}`: both bases `1 − x² ∓ t_eff` of `f_{2A}` are positive for every `α > log₂(6/5)`; `f_{2A}(α) = 1/4` has a root in `(3/8, 39/100)`, and every root in `(log₂(6/5), 1/2)` lies in `(3/8, 39/100)` | `f2A_bases_pos`, `f2A_root`, `f2A_root_bounds` (`Roots2A.lean`) | none |
| The induction of Theorem 1.2 (1) for given `(α, c, R₀)`: base range `r ≤ R₀` and thresholds for `r > R₀` imply the bound | `coupled_bound` (`Coupled.lean`), with the step `coupled_step` | `0 < α < 1`, `0 < c ≤ 1`, the base range and `Thr2A α u` for every `r > R₀`, as hypotheses |
| Steps 1–3 of the proof of Theorem 1.1 for a general exponent: `T < γ c r^α`, `0 < A − t` and `β_R < (A − t)^{1/α} + (B + t)^{1/α}` with `t = T/(c r^α)`, displays (2)–(7) | `step_gen` (`StepGen.lean`) | the induction hypothesis on an abstract predicate, and the numbers of `core_numbers` |
| The master step of Paper VII for a space in normal form, with the commutative ranks of the blocks recorded | `core_normalized_link` (`StepLink.lean`) | none (infinite field) |
| Display (10), the imbalance cap, in the form `5T + 6φ < (4 + γ − 5β^α − (β − u)^α) c r^α` | `tcap_bound` (`TCap.lean`) | the data of the master step with the induction hypothesis, and the first three conditions of (8) |
| The conditions (8) (first three) and (9) at `α = 3/8` for every `0 < u ≤ 0.00877`, i.e. for every `r > 1024` when `c ≤ 2/3` | `thr38`, `u_le_38` (`Thr38.lean`) | none |
| The base range `1 ≤ r ≤ 1024` for `c = 2/3` | `base38_defect` (`Coupled.lean`) | none |
| **Theorem 1.2 (2)**, explicit bound, over an infinite field: `ncrk X ≤ 2r − (1/2) r^{39/100}` with `r = crk X`, for every `r ≥ 0` | `coupled39` (`Coupled39.lean`) | none (its base range `r ≤ 4096` uses Theorem 1.2 (1), `coupled38`, as in the paper) |
| Theorem 1.2 (2), explicit bound, over every field and for slice rank | `coupled39_anyField`, `sliceRank39` (`Coupled39.lean`) | none |
| The bound `2r − (1/2) r^α` for every `0 < α ≤ 39/100`, over an infinite field, over every field and for slice rank (the existence claims of Theorem 1.2 (1)–(2) for these `α`, with `c(α) = 1/2`) | `defect_le39`, `defect_le39_anyField`, `sliceRank_le39` (`Partition39.lean`) | none |
| The induction of Theorem 1.2 (2) for `0 < c ≤ 1/2`: the base range `1 ≤ r ≤ 4096` implies the bound `2r − c r^{39/100}`; the step at `r > 4096` | `coupled39_fin`, `coupled39_step` (`Coupled39.lean`) | the base range, resp. the induction hypothesis, as hypotheses |
| The base range of Theorem 1.2 (2): `(1/2) t^{39/100} ≤ (2/3) t^{3/8}` for `0 ≤ t ≤ 4096` | `half39_le` (`Coupled39.lean`) | none |
| The combinatorial core of Section 4, part (2) (items 1–3): a minimal compression of the shared block with `q₁` maximal, the numbers of `core_numbers` for it and, when `1 ≤ u₁ < p₁`, the data of Proposition 2.2 for the transposed block `Q₀` together with the lifted inequality | `core_numbers2`, `lift_bound` (`Core2.lean`, with `Lift.lean`) | none (infinite field) |
| Steps 1–3 with the intermediate bounds `2v₁ − q₁ < A W − T`, `r_Q − (min(c₄', r_Q) + c_{QQ}) < A W − T`, `2u₁ − p₁ < B W + T` and `β_R r < u₁ + v₁` (`W = c r^α`) | `step_gen2` (`StepGen.lean`) | the induction hypothesis on an abstract predicate, and the numbers of `core_numbers2` |
| The four-line chain of Paper VII, Section 3, Step 3, for `Q₀` (item 4) | `chain4` (`Chain2.lean`) | the data of Proposition 2.2 with the induction hypothesis, and the lifted inequality, as hypotheses |
| The thresholds of Theorem 1.2 (2) at `α = 39/100` for every `0 < u ≤ 0.00313`, i.e. for every `r > 4096` when `c ≤ 1/2`; the contradiction with display (12) | `thr39`, `u_le_39`, `contra39` (`Thr39.lean`) | none |
| The end of the induction step of Theorem 1.2 (2): the outputs of `step_gen2`, `tcap_bound` and `core_numbers2` with the induction hypothesis are contradictory | `final39` (`Final39.lean`) | these outputs and the induction hypothesis, as hypotheses |
| **Theorem 1.2 (3)**, first claim: `δ_M(r) ≥ (2/3) r^{3/8}`, `δ_M(r) ≥ (1/2) r^{39/100}`, and `δ_M(r) ≥ (1/2) r^α` for every `0 < α ≤ 39/100`, for `r ≥ 2` | `deltaM38` (`Partition.lean`); `deltaM39`, `deltaM_half39` (`Partition39.lean`); `deltaM_half` (`Partition.lean`, `0 < α ≤ 3/8`) | none |
| **Theorem 1.2 (3)**, the partition-rank bounds for an `𝓜_d`-matrix `M` over a finite field `F` with `r = CR(M) ≥ 2` and `MRk_F(M) = r`: `PR_F(M) ≤ 4r − (2/3) r^{3/8}` (`d = 2`) and `PR_F(M) ≤ 2^d r − (2/3) d r^{3/8}` (`d ≥ 3`), and the same with `(1/2) r^{39/100}` | `pr38` (`Partition.lean`), `pr39` (`Partition39.lean`) | none (Paper III, Theorem 1.3 (2) from the included modules) |
| `M(r) ≤ 2r − c r^α` (`r ≥ 1`) from the bound for every space over every algebraically closed field; `δ_M(r) ≥ c r^α` (`r ≥ 2`) from `M(t) ≤ 2t − c t^α` (`t ≥ 1`) | `mmax_le_of_bound`, `deltaM_ge_of_bound` (`Partition.lean`) | the bound, as a hypothesis, and `0 ≤ c ≤ 1`, `α ≤ 1` (for `deltaM_ge_of_bound` also `0 < α`) |
| **Theorem 1.2 (3)**, the partition-rank bounds under the paper's hypothesis, for an `𝓜_d`-matrix `M` in the encoding of the MLNC modules (`MLNC.MdMatrix`) over a field `F` that is infinite or has `MRk_F(M) = r`, with `r = CR(M) ≥ 2`: `PR_F(M) ≤ 4r − (2/3) r^{3/8}` (`d = 2`), `PR_F(M) ≤ 2^d r − (2/3) d r^{3/8}` (`d ≥ 3`), and the same with `(1/2) r^{39/100}`; and the general form with defect `c r^α` from `δ_M(r) ≥ c r^α` (`r ≥ 2`) | `pr38_any`, `pr39_any`, `pr_any_of` (`PartitionInf.lean`) | none (Paper III, Theorem 1.3 (2) from the included modules, `MLNC.thm_pr_ub`); for `pr_any_of`, the bound on `δ_M` as a hypothesis |

## Proofs: notes

1. **The residual block (Paper VI, Lemma 3.1 (1)).** For a matrix space `L` in normal form
   (`diag(I_k, 0) ∈ L`, `crk L = k`, blocks `P, Q, R` and `S ≡ 0`) and a compression `(U, Y)` of `Q(L)`
   with a complement `C` of `U`, the residual is `resMap(B) : Y × C → (K^k ⧸ Y) × K^m`,
   `(y, c) ↦ ([P y + Q c]_Y, R y)`, the paper's `[[P₂₁, Q₂₁], [R₁, 0]]`.
   - Covering (`ncrk_le_add_lncrk_resQ`): a compression of the residual and the compression `(U, Y)` give a
     compression of `L`, so `ncrk L ≤ k + ncrk(res)`, as in the paper.
   - Rank (`lcrk_resQ_le`): at a common generic point, `crk(res) + r_R + 2 crk(Q|_U) ≤ k + dim Y`. This is
     the paper's `crk(𝓜) ≤ r − r_R + p − 2 crk(Q₁₂)`. The proof is a pointwise inequality
     (`finrank_range_resMap_add_le`): `rank(res) + rank Q + rank R ≤ rank(R|_Y) + rank([Q|_C]_Y) +
     rank [[P, Q], [R, 0]]`, from `rank [[P, Q], [R, 0]] ≥ rank R + dim(P(ker R) + im Q)`. With
     `rank [[P, Q], [R, 0]] ≤ k`, `R Q = 0` and the block-triangular rank inequality it gives the bound.
     The paper argues with the quotient by `im R₁` instead.
   - The transposed form (a compression `(U, Y)` of `R(L)`, residual `(u, n) ↦ ([P u + Q n]_U, R u)`,
     `crk(res) + r_Q + 2 crk([R|_C]_Y) ≤ k + codim U`) follows from the same pointwise inequality, without
     transposing `L`.
   - The paper's `r_min` (defined through `M`) is not used. The residual space itself is the space to which
     the induction hypothesis is applied (see Differences, item 2).
2. **Lemma 2.1** (`TwoSided.lean`).
   - (1) A point `B₀ ∈ L` where `Q` and `R` attain their commutative ranks (`exists_generic_lin2`, the
     common generic point of the Paper III package).
   - (2) Normal forms of `Q(L)` and of `R(L)` at `B₀`: `exists_normal_form_at` gives bases in which
     `Q(B₀) = diag(I_{r_Q}, 0)`, resp. `R(B₀) = diag(I_{r_R}, 0)`, and `nfLin` carries `L` to the matrix spaces
     `ψ_Q(L)`, `ψ_R(L)`, in normal form with the same `crk` and `ncrk` as `Q(L)`, `R(L)`.
   - The shared block `R_{Q,1}`: maps `τ` (injective) and `σ` (surjective) with
     `σ ∘ R(ψ_Q B) = Q(ψ_R B) ∘ τ` for every `B ∈ L` (`shared_block`). The proof uses the polarization
     `R(B₀) Q(B) + R(B) Q(B₀) = 0` (`polarize`) of `R Q ≡ 0`, as in the paper. `τ` identifies the identity
     block of `Q̃` with columns of `R̃` (inside `ker R(B₀)`). `σ` maps the rows of `Q̃` outside `im Q(B₀)`
     onto the identity block of `R̃`, with kernel of dimension `ε = r − r_Q − r_R`.
3. **The combinatorial core** (`core_numbers`). Take a minimal compression `(U₁, Y₁)` of the shared block
   (`p₁ = dim Y₁`, `q₁ = codim U₁`) and a complement `C₁` of `U₁`.
   - The blocks `R_{1,u}` (`R_{Q,1}` restricted to `U₁`) and `R_{2,c}` (`R_{Q,1}` on `C₁` modulo `Y₁`) have
     `ncrk ≥ p₁` and `ncrk ≥ q₁` by minimality (`lncrk_restrict_ge`, `lncrk_quot_ge`); their commutative
     ranks are `u₁` and `v₁`.
   - Display (5): `Y = σ⁻¹(Y₁)` (of dimension `ε + p₁`) and `U₁` form a compression of the `R` block of `Q̃`, so
     `n_Q ≤ r_Q + ε + p₁ + q₁` by Paper III, Lemma 3.1 (2).
   - Display (6): the transposed residual bound in `Q̃` for this compression, with `crk([R|_{C₁}]_Y) = v₁` (the
     kernels of `Y.mkQ` and `Y₁.mkQ ∘ σ` coincide).
   - Display (7): the residual bound in `R̃` for the compression `(τ(U₁), Y₁)` of its `Q` block, with
     `crk(Q|_{τ(U₁)}) = u₁`.
4. **The induction** (`cubeRoot_bound_fin`): strong induction on `r`.
   - For `r ≤ 128`, `base_bound`: `Δ(t) ≥ 1, 2, 3, 4` on `1..2, 3..6, 7..63, 64..128` from Paper III,
     Theorem 1.2 (1)–(2), and `27 t ≤ 64 Δ(t)³`.
   - For `r ≥ 129`: a normal form of `X`, transposed if necessary so that `r_Q ≤ r_R`, the core, and
     `step_contra`.
5. **The real inequalities** (`step_contra`) follow the paper's Steps 1–3 with `α = 1/3`, `c = 3/4`,
   `s = r^{1/3}` and `u = (3/4)/s²`.
   - Step 1 (display (2)): `T = max(0, 2r_R − r) < (1 − y)(3/4) s`, `y = ((1 − u)/2)^{1/3}` (the paper's `t c r^α` and
     `γ`).
   - Displays (6), (7): `g(v₁) < (1 − x_Q)(3/4) s − T` and `g(u₁) < (1 − x_R)(3/4) s + T`, with
     `x_Q = ((1 − 2u)/4)^{1/3}`, `x_R = ((1 − 3u)/4)^{1/3}` (`E_bound`); in each, the two values `m` are
     `min(crk(res), r_Q)` (resp. `r_R`) and `crk` of the block `Q_Q` (resp. `R₂₁`); both satisfy
     `N_Q + g(m) ≤ 2m` with `N_Q = n_Q − r_Q` (resp. `N_R + g(m) ≤ 2m` with `N_R = n_R − r_R`), and their sum
     is bounded by the residual inequality.
   - Display (5): `u₁ + v₁ > β_R r`.
   - Display (1) (`final_T1`): for every `r ≥ 129`, `s ≥ 5.05`, `u ≤ 0.02941`, and the cube roots are bounded by
     `x_Q ≥ 0.6173`, `x_R ≥ 0.6108`, `y ≥ 0.7857` (`root_bounds`). With `t = T/((3/4) s) < 1 − y`,
     `(A − t)³ + (B + t)³ ≤ (0.3827 − 0.2143)³ + (0.3892 + 0.2143)³ < 0.2246 < (1 − 3 · 0.02941)/4 ≤ β_R`
     (`cube_sum_mono`).
6. **Every field.** `cubeRoot_bound_anyField` applies `cubeRoot_bound` to `L_{F̄}` and Paper III,
   Lemma 2.1 (`ncrk_F(L) ≤ ncrk(L_{F̄})`). `sliceRank_cubeRoot` adds `SR_F(T) ≤ ncrk_F` of the slice pencil.
   The forms of Theorems 1.1 (1) and 1.2 (1)–(2) over every field and for slice rank are obtained in the same
   way.
7. **Steps 1–3 for a general exponent** (`step_gen`). With `g(x) = c x^α`, `W = c r^α = u r` and
   `u = c r^{α−1} < 1/6`, the argument of note 5 with `α`-th powers in place of cube roots gives
   `T = max(0, 2 r_R − r) < γ W` (display (2)), `g(v₁) < (A − t) W` and `g(u₁) < (B + t) W` (displays (6), (7)),
   `u₁ + v₁ > β_R r` (display (5)), and, raising to the power `1/α`, `β_R < (A − t)^{1/α} + (B + t)^{1/α}` with
   `t = T/W` and `A − t > 0`.
8. **The master step of Paper VII with the block ranks** (`core_normalized_link`). For a space `L` in normal
   form with `crk Q(L) ≤ crk R(L)`, `PaperVII.core_normalized` gives the data of Steps 1–3 of Paper VII,
   Section 3 (a maximal-`p*` minimal compression of `Q`, Proposition 2.2 for `Q₂₁`, the lifted inequality),
   but its conclusion does not record which `r_Q`, `r_R` it uses. `core_normalized_link` has the same statement
   with the two equalities `r_Q = crk Q(L)`, `r_R = crk R(L)` added, and the same proof (copied from the Paper VII
   record, with the two equalities supplied by `rfl`). So the data of Paper VII and those of `core_numbers` refer
   to the same normal form, as in the paper, where both are taken for the same minimal counterexample.
9. **The imbalance cap** (`tcap_bound`, display (10)). The chain of Steps 2–3 of Paper VII, Section 3
   (`PaperVII.poly_contra`) is applied with the identity `r_R = r/2 + T/2 − φ` (`T = max(0, 2r_R − r)`,
   `φ = max(0, r/2 − r_R)`) and the bound `r_Q ≤ r/2 − φ − T/2`, and its final step proves
   `5T + 6φ < (4 + γ − 5β^α − (β − u)^α) W` in place of a contradiction (`β = β_R = (1 − 3u)/4`,
   `h₀ = 5β^α + (β − u)^α`). The rest of the statement and proof is that of `PaperVII.poly_contra`, with its
   fourth threshold dropped. As in the Paper VII record, `h(θ) ≥ h₀` comes from the subadditivity of `t ↦ t^α`.
10. **The induction for Theorem 1.2 (1)** (`coupled_step`, `coupled_bound`). For a minimal counterexample at
   rank `r > R₀`, put `L` in normal form (transposed if necessary so that `r_Q ≤ r_R`), take `N = ncrk L − r` and
   the least `r_min` with `N ≤ 2 r_min − c r_min^α`. Notes 8 and 9 give `5t < 4 + γ − h₀` for `t = T/W`, and note 7
   gives `t < γ`, `A − t > 0` and `β_R < (A − t)^{1/α} + (B + t)^{1/α}`. The thresholds `Thr2A α u` (the first three
   conditions of (8), which `tcap_bound` uses, and (9) for every such `t`) give the contradiction.
11. **The thresholds at `α = 3/8`** (`thr38`). For every `0 < u ≤ 0.00877`, with explicit rational bounds:
   `((1 − u)/2)^{3/8} ≥ 0.7685`, so `γ ≤ 0.2315` and `η = γ^{8/3} ≤ 0.0203`; `β^{3/8} ≥ 0.5886`,
   `(β − u)^{3/8} ≥ 0.5806` and `((1 − 2u)/4)^{3/8} ≥ 0.5906`, so `h₀ ≥ 3.5236`, `t < 0.14158`, `A ≤ 0.4094`,
   `B ≤ 0.4114`. Each power is compared through its 8th or 3rd power. By the convexity of `x ↦ x^{8/3}`
   (`rpow_pair_le`), `(A − t)^{8/3} + (B + t)^{8/3} ≤ 0.26782^{8/3} + 0.55298^{8/3} < 0.0299 + 0.2061 < 0.2434 ≤ β_R`.
   `u_le_38` gives `u = c r^{−5/8} ≤ 0.00877` for `c ≤ 2/3` and `r > 1024`.
12. **The base ranges** (`r ≤ R₀ = 1024`). For `c = 2/3` (`base38_defect`): a defect `D` with
   `ncrk X + D ≤ 2 crk X` and `256 r³ ≤ 6561 D⁸` (which gives `(2/3) r^{3/8} ≤ D`), with `D` from Paper III,
   Theorem 1.2 (1) for `r ≤ 15` (`Δ ≥ 1, 2, 3` on `1..2, 3..6, 7..15`) and `D = ⌊log₂ r⌋` from Paper VII,
   Theorem 1.2 (1) for `16 ≤ r ≤ 1024` (`PaperVII.logBound`, with no named input in the Paper VII Lean record),
   checked on each dyadic block. For `c = 1/2`:
   Theorem 1.1 (2) and `(1/2) r^{3/8} ≤ (3/4) r^{1/3}` for `r ≤ 1024` (since `r^{1/24} ≤ 3/2`).
13. **Theorem 1.1 (1)** (`thm11_1`). If `α > 0` and `f₁(α) ≤ 1`, then `α < 3/8` (`lt_38_of_f1_le_one`: for
   `α ≥ 3/8`, `y = 2^α ≥ 1.29` and the second term of `f₁` has base `2y² − y − 1 ≥ 1`). So every
   `0 < α < α₁`, for a positive root `α₁` of `f₁ = 1`, satisfies `α < 3/8`, and the bound `2r − (1/2) r^{3/8}` gives
   `2r − (1/2) r^α` (`defect_le38`, since `r^α ≤ r^{3/8}` for `r ≥ 1`).
14. **The combinatorial core of Theorem 1.2 (2)** (`core_numbers2`, `lift_bound`). The minimal compression
   `(U₁, Y₁)` of the shared block is chosen with `q₁ = codim U₁` largest among minimal compressions
   (`exists_max_min_comp`), and `core_numbers` is repeated for it.
   - `Q₀` is the transpose of the block `R'_{1,u}` (the shared block restricted to `U₁`, into `Y₁`), written as a
     space of `(dim U₁) × p₁` matrices through bases of `U₁` and `Y₁`. Its commutative rank is `u₁` and its
     minimal compression size is `p₁`, attained by `(0, p₁)`.
   - Item 1: every minimal compression of `Q₀` is `(0, p₁)`. A minimal compression with rows would give, with
     `C₁`, a minimal compression of the shared block with larger `codim U₁`. This is the uniqueness hypothesis
     of Proposition 2.2 (`PaperVII.master_abstract`), which then gives its data for `Q₀` when `1 ≤ u₁ < p₁`.
   - Item 3 (the lift): see Differences, item 8.
15. **Steps 1–3 with the intermediate bounds** (`step_gen2`). The proof of `step_gen` (note 7), stopped before
   the powers `1/α` are taken: `2v₁ − q₁ < A W − T` and `2u₁ − p₁ < B W + T` (from the induction hypothesis on
   `(v₁, q₁)`, `(u₁, p₁)` and displays (6), (7)), and `β_R r < u₁ + v₁`. The same estimate as for (6) also gives
   `r_Q − (min(c₄', r_Q) + c_{QQ}) < A W − T` for every `c₄'` realized with `ncrk ≥ n_Q − r_Q`; it is applied
   to the residual of the lift.
16. **The chain** (`chain4`). This is the four-line chain of Paper VII, Section 3, Step 3, as in item 4, with
   `g_{p₁'} = 2u₁ − p₁` in place of `g_{q*}` and `D = (r_Q − (min(c₄', r_Q) + c_{QQ})) − (2v₁ − q₁)` (the paper's
   `Δ''`) in place of `Δ'`. From the data of Proposition 2.2 with the induction hypothesis and the lifted
   inequality `2((u₁ − b) + σ) ≤ u₁ + a + D`, it gives `0 < 4(2u₁ − p₁) + 2D − 3g(r_{QQ}) − 2g(u₁ − r_{QQ}) −
   g(c₁₂' + arg)`. The last step uses the subadditivity of `t ↦ t^α`.
17. **The contradiction** (`fin39_pre`, `fin39_bounds`, `final39`), with `v = v₁/r`, `w = u₁/r`, `t = T/W` and
   `X = (B + t) u`.
   - Display (10) with `γ ≤ 0.2379` and `h₀ ≥ 3.4783` (`thr39`) gives `t ≤ 0.152`.
   - Displays (6), (7) give `v^α < A − t ≤ 0.4191` and `w^α < B + t ≤ 0.5718`, so `v < 0.1076` and
     `w < 0.2386`. Display (5) gives `v + w > β_R ≥ 0.2476`, so `w > 0.14`. Also `X ≤ 0.0018`, and
     `2u₁ − p₁ < X r < u₁` gives `1 ≤ u₁ < p₁`, so the data of note 14 exist.
   - From those data with the induction hypothesis: `r_{QQ} ≥ (w − X) r/2`, `u₁ − r_{QQ} ≥ (w − X) r/2`,
     `b < u₁` (using `2((w − X)/2)^α ≥ 2 · 0.069^α > B + t`, the explicit form of (11)) and
     `c₁₂' + arg ≥ (w − 3X) r/2`.
   - With `D < (A − t − v^α) W` and `g(m) ≥ x^α W` for `m ≥ x r` (`PaperVII.g_ge`), the chain becomes
     `2v^α + 5((w − X)/2)^α + ((w − 3X)/2)^α < 2A + 4B + 2t`, which `contra39` refutes (Differences, item 9).
18. **The induction for Theorem 1.2 (2)** (`coupled39_step`, `coupled39_fin`). As in note 10, with `α = 39/100`,
   `0 < c ≤ 1/2` and `R₀ = 4096`:
   - `u_le_39` gives `u = c r^{−61/100} ≤ 0.00313`, and `thr39` the first three conditions of (8) for
     `tcap_bound`;
   - `core_numbers2` and `step_gen2` are applied to the same normal form, and `final39` gives the
     contradiction.
   For `c = 1/2`, the base range `1 ≤ r ≤ 4096` comes from Theorem 1.2 (1) (`coupled38`) and
   `(1/2) t^{39/100} ≤ (2/3) t^{3/8}` (`half39_le`: `t^{3/200} ≤ 4/3` since `t³ ≤ (4/3)^{200}`), as in the paper.
19. **Theorem 1.2 (3)** (`Partition.lean`, `Partition39.lean`, `PartitionInf.lean`). `M(r)` is taken as
   `PaperIV.Mmax r`, the supremum of `ncrk` over matrix spaces of commutative rank `r` over all algebraically
   closed fields `K : Type`. Its identification with Paper III's `M(r)` over all fields is a remark of the included
   Paper IV module and is not formalized; `pr38`, `pr39`, `pr38_any` and `pr39_any` do not depend on it.
   - `mmax_le_of_bound` gives `M(r) ≤ 2r − c r^α` for `r ≥ 1` from the bound for every space.
   - `deltaM_ge_of_bound` gives `δ_M(r) ≥ c r^α` for `r ≥ 2`, using the subadditivity of `t ↦ t^α`, as in the
     paper, and the monotonicity of `t ↦ 2t − c t^α` (`PaperVII.F_mono`) in place of the paper's derivative
     argument. Its proof is adapted from `PaperVII.deltaM_ge_of_mmax` of the Paper VII record, which is in the
     record's module `PaperVII/PolyGeneral.lean`, not among the included modules.
   - `pr38_any` and `pr39_any` combine these bounds on `δ_M` with Paper III, Theorem 1.3 (2) as proved in the
     included MLNC modules (`MLNC.thm_pr_ub`). That theorem covers an `𝓜_d`-matrix over a field `F` that is
     infinite or has `MRk_F(M) = CR(M)`, the paper's hypothesis, in the MLNC encoding (`MLNC.MdMatrix`,
     `MLNC.commRank`, `MLNC.maxRank`, `MLNC.partitionRank`). Its defect `MLNC.deltaM` is at least `PaperIV.deltaM`
     (`MLNCBridge.deltaM_le` with `MLNCBridge.mmax_le`), so the bounds on `δ_M` above apply.
   - `pr38` and `pr39` combine them with Paper III, Theorem 1.3 (2) (`MLNCBridge.PaperIII_Thm13_holds`), which
     gives `PR_F(M) ≤ 4r − δ_M(r)` (`d = 2`) and `PR_F(M) ≤ 2^d r − d δ_M(r)` (`d ≥ 3`) for a finite field
     `F : Type` with `MRk_F(M) = r`.
20. **The root `α₁*`** (`Roots1.lean`). With `y = 2^α`, `f₁(α) = (y − 1)^{1/α} + (2y² − y − 1)^{1/α}` (`f1_eq`).
   - If `0 < α < β` and `2y_β² − y_β − 1 ≤ 1`, then from `α` to `β` both bases increase and stay in `(0, 1]`, and
     the exponent decreases from `1/α` to `1/β`, so `f₁(α) < f₁(β)` (`f1_lt_of_lt`). If `2y² − y − 1 > 1`, then
     `f₁(α) > 1` (`one_lt_f1`). Hence `f₁(α) = 1` has at most one positive root (`f1_root_unique`).
   - `f₁(1/3) < 1` (with `y³ = 2` and `1.2599 < y < 1.26`), `f₁(3/8) > 1` (`lt_38_of_f1_le_one`), and `f₁` is
     continuous on `[1/3, 3/8]`, so a root exists by the intermediate value theorem (`f1_root`). It lies in
     `(1/3, 3/8)` (`f1_root_bounds`), and `f₁(α) < 1` for `0 < α < α₁*` (`f1_lt_one_of_lt`).
21. **The root `α_{2A}*`** (`Roots2A.lean`). With `x = 2^{−α}`, the bases of `f_{2A}` are `x(1 + x)/5` and
   `(10 − x − 11x²)/5` (`f2A_eq`); both are positive when `x < 5/6`, i.e. `α > log₂(6/5)` (`f2A_bases_pos`), and
   both are at most `1` on the ranges below, which the comparisons of exponents use.
   - For `log₂(6/5) < α ≤ 3/8`: both bases are below `1` and the exponent is `1/α ≥ 8/3`, so
     `f_{2A}(α) ≤ (11/36)^{8/3} + 0.5377^{8/3} ≤ 0.0425 + 0.192 < 1/4`, using `x < 5/6` and `x ≥ 2^{−3/8} ≥ 0.7711`
     (`f2A_lt_quarter`).
   - For `39/100 ≤ α < 1/2`: the exponent is `1/α ≤ 100/39`, and `0.7071 ≤ x ≤ 0.7632`, so
     `f_{2A}(α) ≥ 0.2414^{100/39} + 0.5659^{100/39} ≥ 0.026 + 0.232 > 1/4` (`quarter_lt_f2A`).
   - Hence every root in `(log₂(6/5), 1/2)` lies in `(3/8, 39/100)` (`f2A_root_bounds`), and a root exists there by
     the intermediate value theorem (`f2A_root`). For `0 < α < α_{2A}` this gives `α < 39/100`, and `defect_le39`
     and its two variants give the existence claim of Theorem 1.2 (1) with `c(α) = 1/2` (`thm12_1`).

## Differences from the paper

1. **Lemma 2.1** is formalized in coordinate-free form. In place of the explicit block matrices of
   Lemma 2.1 (2), the Lean has the normal forms `ψ_Q(L)`, `ψ_R(L)` at the common point `B₀` and the
   shared-block identity `σ ∘ R(ψ_Q B) = Q(ψ_R B) ∘ τ`. This is the content of the paper's statement that
   the block `R_{Q,1}` of `Q̃` appears as `−R_{Q,1}` in `R̃`, which is what the proof of Theorem 1.1 uses.
   Lemma 2.1 (3) is not formalized separately; it is not used in the proof of Theorem 1.1.
2. **`r_min`.** The paper's quantities `r_{min,Q}`, `r_{min,R}` are defined through `M`. The Lean uses
   `min(crk(res), r_Q)` (resp. `r_R`) in their place: it satisfies the same two properties used in Steps 2 and 3
   (the induction hypothesis applies to it, and Paper VI's inequality holds with it).
3. **`M(r)`.** The paper's `M(r)` is the largest `ncrk` over `F̄` for commutative rank `r`. The Lean proves
   the bound for every matrix space over each infinite field (`cubeRoot_bound`), and over every field with
   the commutative rank taken over `F̄` (`cubeRoot_bound_anyField`), which gives the bound on `M(r)`.
4. **Display (1)** is checked with explicit rational bounds, uniformly for every `r ≥ 129` (the bounds `s ≥ 5.05`
   and `u ≤ 0.02941` hold for all such `r`). This replaces the paper's comparison with `r₀ = 129` (the
   monotonicity of `F_{r₀}` and `u(r) ≤ u(r₀)`) and its decimal values.
5. **Displays (8)–(9) at `α = 3/8`** are checked in the same way, for every `0 < u ≤ 0.00877` (every `r > 1024`
   when `c ≤ 2/3`), in place of the paper's comparison with `r₀ = 1025`; the monotonicity of `F_{r₀}` is replaced
   by the convexity of `x ↦ x^{8/3}`. The fourth condition of (8) (`0 < t_eff < A`) is used in the form
   `0 < A − t`, which follows from display (6).
6. **The constant `1/2`.** Besides the paper's bound `2r − (2/3) r^{3/8}`, whose base range uses Paper VII,
   Theorem 1.2 (1), the Lean also proves `2r − (1/2) r^{3/8}` by a second route, with the base range from
   Theorem 1.1 (2), which does not use Paper VII, Theorem 1.2 (1).
7. **Theorem 1.1 (1)** is derived from the bound with exponent `3/8`, with the constant `c(α) = 1/2` for every
   `α`, in place of the paper's `c(α) = R₀^{−α}` from its limit argument. The statement is made for every
   positive root `α₁` of `f₁(α) = 1`; the existence and uniqueness of the positive root are proved separately
   (`f1_root`, note 20), and the bound does not need them, since `defect_le38` covers every `0 < α ≤ 3/8`. The Lean
   proof of Theorem 1.1 (1) thus goes through Theorem 1.2 (1) with `c = 1/2`, and so uses the master step and
   Proposition 2.2 of Paper VII (through the included modules and the adapted copies), which the paper's proof of
   Theorem 1.1 does not.
8. **The lift (item 3 of Section 4, part (2))** is formalized coordinate-free, as a residual inequality in `Q̃`
   (`lift_bound`). Let `(U_Q, Y_Q)` be the compression of `Q₀` given by Proposition 2.2.
   - In place of the paper's lifted compression of `R_Qᵀ` and Paper VI, Lemma 3.1 (1) on `Q̃ᵀ`, the Lean uses the
     compression `(jU(perp Y_Q), σ⁻¹(jY(perp U_Q)))` of the `R` block of `Q̃`. Here `jU`, `jY` parametrize `U₁`,
     `Y₁`, and `perp` is the orthogonal complement for the dot product. It applies the transposed residual bound
     (`lcrk_resR_le`) with the complement `C₁ ⊔ jU(C_Y)` (`isCompl_lift`), of dimension `q₁ + u₁ + a`.
   - The commutative rank of the top-right block is at least `v₁ + crk(Q_{0,12})`. This is the block-triangular
     bound `finrank_map_sup_ge` at a common generic point, with `finrank_restrict_perp` for the second block.
   - The result is `c₄' + c_{QQ} + 2(v₁ + (u₁ − b) + σ) ≤ r_Q + q₁ + u₁ + a`, where `c₄'` is the commutative rank of
     the residual (a space with `ncrk ≥ n_Q − r_Q`, so `step_gen2` applies to it). This is the paper's
     `u ≥ 2 crk(Q_{0,12}) − Δ''` in the form used by the chain, `2((u₁ − b) + σ) ≤ u₁ + a + D` (note 16).
     `D < (A − t − v^α) W` follows from `step_gen2` and the induction hypothesis on `(v₁, q₁)`.
9. **Display (12) at `α = 39/100`** is checked with explicit rational bounds, uniformly for every
   `0 < u ≤ 0.00313` (every `r > 4096` when `c ≤ 1/2`). This replaces the paper's comparison with `r₀ = 4097`.
   - Since `w > β_R − v`, `β_R ≥ 0.2476` and `X ≤ 0.0018`, the left side is at least
     `φ(v) = 2v^α + 5((0.2476 − 0.0018 − v)/2)^α + ((0.2476 − 0.0054 − v)/2)^α`.
   - `φ` is concave (a sum of concave powers), with `φ(0.0090) ≥ 2.925` and `φ(0.1076) ≥ 2.947`; here
     `v ≥ 0.0090` because `v + w > 0.2476` and `w < 0.2386`.
   - The right side is at most `2 · 0.4191 + 4 · 0.4198 + 2 · 0.152 = 2.8214`.
   - The paper's conditions (8) and (11) at `r₀` are replaced by bounds valid for every `0 < u ≤ 0.00313`: the
     first three conditions of (8) (`thr39`); `t ≤ 0.152` (from (10)); `v < 0.1076` and `w < 0.2386` (from (6),
     (7); hence `v ≥ 0.0090` and `w − 3X > 0`); and `2 · 0.069^α > B + t` (the third condition of (11)).
10. **Theorem 1.2 (3)** (with `F, a, b : Type`). Its partition-rank bounds are formalized in two encodings of
   `𝓜_d`-matrices, both from Paper III, Theorem 1.3 (2) as proved in the Paper VII record:
   - under the paper's hypothesis (`F` infinite, or `MRk_F(M) = r`), in the encoding of the MLNC modules
     (`pr38_any`, `pr39_any`);
   - for a finite field with `MRk_F(M) = r`, in the encoding of the Paper IV modules, matrices over
     `MvPolynomial` (`pr38`, `pr39`).
   The first claim (`δ_M(r) ≥ c(α) r^α`) is proved for `α = 3/8` with `c = 2/3`, and for every `0 < α ≤ 39/100`
   with `c = 1/2`.
11. **The existence claims of Theorem 1.2 (1)–(2).** `defect_le39`, `defect_le39_anyField` and `sliceRank_le39`
   give `M(r), SR_F(T) ≤ 2r − (1/2) r^α` for every `0 < α ≤ 39/100`. Every root `α_{2A}` of `f_{2A}(α) = 1/4` in
   `(log₂(6/5), 1/2)` is below `39/100` (`f2A_root_bounds`), so this contains the existence claim of
   Theorem 1.2 (1), with `c(α) = 1/2` in place of the paper's `c(α) = R₀^{−α}` (`thm12_1`, stated for every such
   root; note 21). As for Theorem 1.1 (1) (item 7), the Lean route goes through an explicit bound, here that of
   Theorem 1.2 (2). For Theorem 1.2 (2) itself it gives the claim for `α ≤ 39/100` only.
12. **The root `α₁*`.** The paper shows that `f₁` increases where `2y² − y − 1 ≤ 1` (`y = 2^α`) by differentiating
   `log b(y)/log y` for each base `b` of `f₁`; the Lean compares the bases and the exponents directly
   (`f1_lt_of_lt`). The existence of the root comes from the intermediate value theorem on `[1/3, 3/8]`, and the
   Lean locates the root in `(1/3, 3/8)` in place of the paper's numerical value `α₁* ≈ 0.354366`.
13. **The root `α_{2A}*`.** The paper proves that `f_{2A}` is increasing on `(log₂(11/10), 1/2]` and that its root
   is unique, with `α_{2A}* ≈ 0.384359`. The Lean proves that a root exists and that every root in
   `(log₂(6/5), 1/2)` lies in `(3/8, 39/100)`, by bounds on `f_{2A}` on `(log₂(6/5), 3/8]` and `[39/100, 1/2)`, and
   states Theorem 1.2 (1) for every such root. Uniqueness is not needed for the existence claim.

## Not formalized

- The analytic statements of Theorem 1.2 (1)–(2): the uniqueness of `α_{2A}*` and its value `α_{2A}* ≈ 0.384359`
  (its existence, the positivity of `1 − x² ± t_eff` and the location `3/8 < α_{2A}* < 39/100` are proved), and the
  existence and uniqueness of the roots `α_vlo0` and `α₂*`.
- The numerical value `α₁* ≈ 0.354366` (the Lean proves `1/3 < α₁* < 3/8`).
- The analytic limits of the proofs of Theorems 1.1 and 1.2 (they are not needed for the explicit bounds).
- In Theorem 1.2 (2), the existence of `c(α)` for `39/100 < α < α₂* ≈ 0.394886`, and in Theorem 1.2 (3) the
  first claim for these `α` (for `α ≤ 39/100` both follow from the explicit bound, with `c(α) = 1/2`).
- Lemma 2.1 (3), and the explicit block matrices of Lemma 2.1 (2) (see Differences, item 1).
- From Paper VI, Lemma 3.1 (1): the second inequality `p + 2q ≥ 2 r_Q − Δ_Q`, the "in particular" clause, and
  the statement in its `r_min`/`M` form. None of these is needed in the Lean proofs.

## Build

Clean from-scratch build of 170 modules: 38 under `PaperIII/`, 26 under `PaperVIII/`, the 104 modules of the
Paper VII record, and the axiom checks `AxiomsCheck/PaperIIIAxioms.lean` and `AxiomsCheck/PaperVIIIAxioms.lean`.
All compile without error and with no compiler messages, apart from the `#print axioms` output (`logs/`).
