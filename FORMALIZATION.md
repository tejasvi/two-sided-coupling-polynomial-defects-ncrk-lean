# Lean formalization: Paper VIII, Lemma 2.1 and Theorem 1.1 (2)

Source: Paper VIII, T. S. Tomar, *Simultaneous Two-Sided Coupling and Improved Polynomial Defects Below `2r`
for Non-Commutative Rank, Slice Rank, and Partition Rank* (2026), Zenodo `10.5281/zenodo.25503975`, aiXiv
`2612.08232v1`: Section 2 (Lemma 2.1) and Section 3 (Theorem 1.1). Theorem, lemma and display numbers refer
to that paper. Toolchain: Lean 4.35.0, Mathlib
`56a00585`. The package is standalone and depends only on Mathlib. It consists of two parts:

- `PaperIII/`, the Lean formalization of results of Paper III (Sections 3–4, with parts of Sections 2 and 5),
  included byte-identically from version 6 of the Paper III Lean record (Zenodo `10.5281/zenodo.25500860`),
  where it is documented and audited. It
  provides `crk`, `ncrk`, compressions, the base change `bc K L` and Paper III, Lemma 2.1 (`ncrk_bc_eq`; the direction
  `ncrk_le_ncrk_bc` is the one used), slice rank
  (`sliceRank`, `genRank`, `sliceRank_le_ncrk`), Paper III, Lemma 3.1 (`higher_id`), the normal form and the bounds of
  Paper III, Theorem 1.2 (1)–(2) used for the base cases.
- `PaperVIII/`, nine modules for the results below.

`AxiomsCheck/PaperVIIIAxioms.lean` prints the axioms of 16 declarations, all named in `PaperVIII/Main.lean`.
Each depends only on `propext`, `Classical.choice` and `Quot.sound`. The sources contain no `sorry`, no
`axiom`, no `native_decide` and no `set_option`.

## Statements

`gfun x = (3/4) x^{1/3}` and `cbrt x = x^{1/3}` (`Real.rpow`).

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

## Not formalized

- Theorem 1.1 (1) for general `0 < α < α₁* ≈ 0.3544`, with the constant `c(α)`, and the uniqueness of `α₁*`.
- Theorem 1.2 (the bounds with exponents `3/8` and `39/100`, and the partition-rank consequences), which
  use Paper VII (Zenodo `10.5281/zenodo.25496967`).
- Lemma 2.1 (3), and the explicit block matrices of Lemma 2.1 (2) (see Differences, item 1).
- From Paper VI, Lemma 3.1 (1): the second inequality `p + 2q ≥ 2 r_Q − Δ_Q`, the "in particular" clause, and
  the statement in its `r_min`/`M` form. None of these is needed in the Lean proof of Theorem 1.1.

## Build

Clean from-scratch build of 49 modules: 38 under `PaperIII/`, 9 under `PaperVIII/`, and the axiom checks
`AxiomsCheck/PaperIIIAxioms.lean` and `AxiomsCheck/PaperVIIIAxioms.lean`. All compile without error and with
no compiler messages, apart from the `#print axioms` output (`logs/`).
