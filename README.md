# Lean 4 formalization of Paper VIII, Lemma 2.1, Theorem 1.1 and Theorem 1.2 — version 7

**License:** Apache-2.0 (see `LICENSE`).

This record contains a Lean 4 formalization of results of the paper

> Tejasvi Singh Tomar, *Simultaneous Two-Sided Coupling and Improved Polynomial Defects Below 2r for
> Non-Commutative Rank, Slice Rank, and Partition Rank* (2026). Zenodo `10.5281/zenodo.25503975`, aiXiv
> `2612.08232v1`.

Theorem, lemma and display numbers refer to that paper. "Paper III" is T. S. Tomar, *Super-Logarithmic Gaps for
Non-Commutative Rank, Dimension-Dependent Bounds, and Tightness of the Multilinear Partition-Rank Constant 2^d*
(Zenodo `10.5281/zenodo.25458155`), "Paper IV" is Zenodo `10.5281/zenodo.25468760`, "Paper VI" is Zenodo
`10.5281/zenodo.25489400` and "Paper VII" is Zenodo `10.5281/zenodo.25496967`.

The package depends only on Mathlib. It consists of:
- the library `PaperVIII` (namespace `PaperVIII`): 40 modules, 8,079 lines;
- the library `PaperIII` (namespace `PaperIII`): 38 modules. These, together with
  `AxiomsCheck/PaperIIIAxioms.lean`, are included byte-identically from version 6 of the Paper III Lean record
  (Zenodo `10.5281/zenodo.25500860`), whose documentation and audits cover them;
- 104 modules of the Paper VII Lean record, version 1 (Zenodo `10.5281/zenodo.25508796`), included byte-identically:
  `PaperVII` (18 modules) and the parts of the libraries it builds on, `TensorRanksII` (10), `MLNC` (37),
  `PaperIV` (21), `PaperVI` (14) and `Bridge` (4). That record's documentation and audits cover them;
- four axiom-check files: `AxiomsCheck/PaperVIIIAxioms.lean`, `AxiomsCheck/PaperVIIIDecAxioms.lean` and
  `AxiomsCheck/PaperVIIIBlocksAxioms.lean` print the axioms of 106, 36 and 24 declarations of `PaperVIII`, and
  `AxiomsCheck/PaperIIIAxioms.lean` those of 161 declarations of `PaperIII`.

In total there are 39,962 lines of Lean. Every printed declaration depends only on `propext`,
`Classical.choice` and `Quot.sound`. The `PaperIII` and `PaperVIII` sources contain no `sorry`, no `axiom`
declaration, no `native_decide` and no `set_option`; the included Paper VII record modules contain no `sorry`,
`axiom` or `native_decide`, and one linter option (`MLNC/TightSup.lean`).

## What is new in version 7

Versions 1–6 of this record are Zenodo `10.5281/zenodo.25510861`, `10.5281/zenodo.25518595`,
`10.5281/zenodo.25522257`, `10.5281/zenodo.25525402`, `10.5281/zenodo.25541182` and
`10.5281/zenodo.25558891`. Version 7 proves, with no named input, Lemma 2.1 in the paper's explicit form:

- **Lemma 2.1 (1)**: a point `B₀ ∈ L` at which `Q` and `R` attain their commutative ranks `r_Q` and `r_R`
  (`exists_twoSided_point`).
- **Lemma 2.1 (2)**: for every such `B₀` there are `ε` with `r_Q + r_R + ε = r` and coordinate changes `U`, `V_Q`,
  `W_R` with `U Q(B₀) V_Q = [[I, 0], [0, 0], [0, 0]]`, `W_R R(B₀) U⁻¹ = [[0, I, 0], [0, 0, 0]]`, and, for every
  `B ∈ L`, `U Q(B) V_Q = [[P_Q, Q_Q], [R_{Q,1}, 0], [R_{Q,2}, 0]]` and
  `W_R R(B) U⁻¹ = [[−R_{Q,1}, R₁₁, R₁₂], [0, R₂₁, 0]]` (`twoSided_blocks`).
- **Lemma 2.1 (3)**: `R_{Q,1} Q_Q = 0`, `R_{Q,2} Q_Q = 0`, `R₂₁ R_{Q,1} = 0` and `R₂₁ R₁₂ = 0` (`twoSided_blocks`).
- The module `TwoSidedBlocks` and the axiom-check file `AxiomsCheck/PaperVIIIBlocksAxioms.lean`.

All source files of version 6 are unchanged except `DEPS.txt` (new entries).

## What version 6 added

Version 6 proved, with no named input, the paper's numerical values of the four roots: each root lies within
`5 · 10⁻⁷` of the printed value, so it rounds to the printed six decimals:

- **`α₁* ≈ 0.354366`**: every positive root `α₁` of `f₁(α) = 1` satisfies `0.3543655 < α₁ < 0.3543665`
  (`alpha1_decimal`).
- **`α_{2A}* ≈ 0.384359`**: `0.3843585 < α_{2A}* < 0.3843595` (`alpha2A_decimal`).
- **`α_vlo0 ≈ 0.396049`**: `0.3960485 < α_vlo0 < 0.3960495` (`alphaVlo0_decimal`).
- **`α₂* ≈ 0.394886`**: `0.3948855 < α₂* < 0.3948865` (`alpha2_decimal`).
- The modules `DecTools` (bounds on `exp`, `2^{±a}` and real powers at rational points, from Mathlib's Taylor
  bound for `exp` and its bounds on `log 2`), `Dec1`, `Dec2A`, `DecVlo` and `Dec2`, and the axiom-check file
  `AxiomsCheck/PaperVIIIDecAxioms.lean`.

The rational witnesses of these bounds were computed outside Lean; Lean checks every inequality between them
(`FORMALIZATION.md`, note 30). Apart from these, version 6 changed only `DEPS.txt`.

## What version 5 added

Version 5 added, with no named input, the remaining analytic statements of Theorem 1.2:

- **The root `α_{2A}*` is unique**: `f_{2A}` is strictly increasing on `(log₂(6/5), 1/2]`, so `f_{2A}(α) = 1/4` has a
  unique root `α_{2A}*` (`alpha2A`) in `(log₂(6/5), 1/2)`, which lies in `(3/8, 39/100)`, and `f_{2A}(α) < 1/4` for
  `log₂(6/5) < α < α_{2A}*` (`f2A_lt_of_lt`, `alpha2A_spec`); the existence claim of Theorem 1.2 (1) for
  `0 < α < α_{2A}*`, over an infinite field (`thm12_1_final`).
- **The root `α_vlo0`**: `v_lo(α) = 0`, i.e. `b(α)^{1/α} = 1/4`, has a unique root `α_vlo0` (`alphaVlo0`) in
  `(log₂(11/10), 1/2)`, which lies in `(1/3, 1/2)`, and `α₂* < α_vlo0` (`alphaVlo0_spec`, `alpha2_lt_alphaVlo0`).
- **`L` and `R`**: `L` is strictly decreasing on `(1/3, α_vlo0]`, and `L(α) > R(α)` for every `1/3 < α < α₂*`
  (`Lfun_lt_of_lt`, `LR_gt_of_lt`).
- The modules `Roots2B` and `Alpha2V`.

All other source files of version 4 are unchanged except `PaperVIII/Main.lean` (docstring),
`AxiomsCheck/PaperVIIIAxioms.lean` and `DEPS.txt` (new entries, and new dependencies of the axiom-check entry).

## What version 4 added

Version 4 added, with no named input:

- **The existence claim of Theorem 1.2 (2)**: for every `0 < α < α₂*` there is `c(α) ∈ (0, 1]` such that
  `M(r), SR_F(T) ≤ 2r − c(α) r^α` (`thm12_2`, `thm12_2_anyField`, `thm12_2_sliceRank`). For `39/100 < α < α₂*`,
  the induction of Section 4, part (2), runs with comparison constants obtained from the paper's limiting
  auxiliary inequalities by continuity (`lim_conds`, `lim_L`, `exists_pack`, `thrGen`), and the final
  contradiction uses the concavity of `φ` (`contraGen`, `finalGen`). Here `c(α) = (3/4)(R₀ + 1)^{−α}` for an `R₀`
  shown to exist, and the base range comes from Theorem 1.1 (2). For `α ≤ 39/100`, `c(α) = 1/2`, as in version 2.
- **The root `α₂*`**: with `L = max(0, v_lo)^α` (the paper's `L` where `v_lo ≥ 0`), `L = R` has a root `α₂*`
  (`alpha2`) in `(39/100, 395/1000)`; it is the only root in `(1/3, 1/2]`, and `v_lo(α₂*) > 0` (`alpha2_spec`,
  `alpha2_unique`, `vlo_alpha2_pos`).
- **Theorem 1.2 (3), first claim, for every `0 < α < α₂*`**: `δ_M(r) ≥ c(α) r^α` for `r ≥ 2` (`thm12_3_deltaM`),
  and the partition-rank bounds with defect `c(α) r^α` under the paper's hypothesis (`thm12_3_pr`).
- The modules `Alpha2`, `Alpha2U`, `FinalGen`, `ThrGen`, `CoupledGen` and `PartitionGen`.

Apart from these, version 4 changed only `PaperVIII/Main.lean` and `PaperVIII/Roots2A.lean` (docstrings),
`AxiomsCheck/PaperVIIIAxioms.lean` and `DEPS.txt`.

## What version 3 added

Version 3 added, with no named input:

- **The partition-rank bounds of Theorem 1.2 (3) under the paper's hypothesis**: for an `𝓜_d`-matrix `M` over a
  field `F` that is infinite or has `MRk_F(M) = r`, with `r = CR(M) ≥ 2` and `F, a, b : Type`,
  `PR_F(M) ≤ 4r − (2/3) r^{3/8}` (`d = 2`), `PR_F(M) ≤ 2^d r − (2/3) d r^{3/8}` (`d ≥ 3`), and the same with
  `(1/2) r^{39/100}` (`pr38_any`, `pr39_any`; the general form `pr_any_of` takes a bound on `δ_M` as a
  hypothesis). They are stated in the encoding of `𝓜_d`-matrices of the included MLNC modules, whose proof of
  Paper III, Theorem 1.3 (2) covers this hypothesis (`MLNC.thm_pr_ub`). Version 2 had these bounds for a finite
  field with `MRk_F(M) = r`, in the encoding of the Paper IV modules (`pr38`, `pr39`).
- **The root `α₁*` of Theorem 1.1**: `f₁(α) = 1` has a unique positive root `α₁*`, it lies in `(1/3, 3/8)`, and
  `f₁(α) < 1` for every `0 < α < α₁*` (`f1_root`, `f1_root_bounds`, `f1_lt_one_of_lt`). So the bound of
  Theorem 1.1 (1), proved in version 2 for every positive root of `f₁ = 1`, holds for `α < α₁*`.
- **The location of the root `α_{2A}*` of Theorem 1.2 (1)**, proved in Lean: `f_{2A}(α) = 1/4` has a root, and
  every root in `(log₂(6/5), 1/2)` lies in `(3/8, 39/100)` (`f2A_root`, `f2A_root_bounds`); both bases of `f_{2A}`
  are positive for `α > log₂(6/5)` (`f2A_bases_pos`). Version 2 derived the existence claim of Theorem 1.2 (1)
  from `defect_le39` using the paper's value of `α_{2A}*`; version 3 states it for every such root
  (`thm12_1`, `thm12_1_anyField`, `thm12_1_sliceRank`: `M(r), SR_F(T) ≤ 2r − (1/2) r^α` for `0 < α < α_{2A}`).
- The modules `PartitionInf`, `Roots1` and `Roots2A`.

All other source files of version 2 are unchanged except `PaperVIII/Main.lean` (docstring),
`AxiomsCheck/PaperVIIIAxioms.lean` and `DEPS.txt` (new entries, and new dependencies of the axiom-check entry).

## What version 2 added

Version 2 added, with no named input:

- **Theorem 1.2 (1), the explicit bound** `M(r), SR_F(T) ≤ 2r − (2/3) r^{3/8}` (`coupled38`,
  `coupled38_anyField`, `sliceRank38`). As in the paper, its base range `16 ≤ r ≤ 1024` uses Paper VII,
  Theorem 1.2 (1), which the Paper VII Lean record proves with no named input.
- **Theorem 1.2 (2), the explicit bound** `M(r), SR_F(T) ≤ 2r − (1/2) r^{39/100}` (`coupled39`,
  `coupled39_anyField`, `sliceRank39`), with its base range `r ≤ 4096` from Theorem 1.2 (1), as in the paper; and
  `M(r), SR_F(T) ≤ 2r − (1/2) r^α` for every `0 < α ≤ 39/100` (`defect_le39`, `defect_le39_anyField`,
  `sliceRank_le39`).
- **Theorem 1.2 (3)** for the exponents `3/8` and `39/100`: `δ_M(r) ≥ (2/3) r^{3/8}` and
  `δ_M(r) ≥ (1/2) r^{39/100}` for `r ≥ 2` (`deltaM38`, `deltaM39`), and the partition-rank bounds
  `PR_F(M) ≤ 4r − (2/3) r^{3/8}` (`d = 2`), `PR_F(M) ≤ 2^d r − (2/3) d r^{3/8}` (`d ≥ 3`) and the same with
  `(1/2) r^{39/100}`, for an `𝓜_d`-matrix over a finite field with `MRk_F(M) = r` (`pr38`, `pr39`; for
  `F, a, b : Type`).
- **The bound `M(r), SR_F(T) ≤ 2r − (1/2) r^{3/8}`** by a second route (`coupled38_half`,
  `coupled38_half_anyField`, `sliceRank38_half`), with the base range from Theorem 1.1 (2).
- **Theorem 1.1 (1)** (`thm11_1`, `thm11_1_anyField`, `thm11_1_sliceRank`): for every positive root `α₁` of
  `f₁(α) = 1` and every `0 < α < α₁`, the bound `2r − (1/2) r^α`.
- The modules `StepGen`, `StepLink`, `TCap`, `Thr38`, `Coupled`, `Exponents`, `Partition`, `Lift`, `Core2`,
  `Chain2`, `Thr39`, `Final39`, `Coupled39` and `Partition39`, and the 104 modules of the Paper VII Lean record
  listed above. `StepLink` and `TCap` contain adapted copies of two proofs of that record (the master step
  `PaperVII.core_normalized` with the block ranks recorded, and the chain `PaperVII.poly_contra` with the
  imbalance cap as conclusion); see `FORMALIZATION.md`, notes 8–9.

All other source files of version 1 are unchanged except `PaperVIII/Main.lean` (docstring),
`AxiomsCheck/PaperVIIIAxioms.lean` and `DEPS.txt` (new entries, and new dependencies of the axiom-check
entry).

## What is formalized

The full inventory, with the inputs of every theorem, is **`FORMALIZATION.md`**. In summary, with no named
input:

- **Theorem 1.2 (2), existence claim**: for every `0 < α < α₂*` there is `c(α) ∈ (0, 1]` with
  `M(r), SR_F(T) ≤ 2r − c(α) r^α` over every field (`thm12_2`, `thm12_2_anyField`, `thm12_2_sliceRank`). Here
  `α₂*` (`alpha2`) is the only root of `L = R` in `(1/3, 1/2]`, with `L = max(0, v_lo)^α` (the paper's `L` where
  `v_lo ≥ 0`), and it lies in `(39/100, 395/1000)` (`alpha2_spec`, `alpha2_unique`).
- **Theorem 1.2 (2), explicit bound**: `M(r), SR_F(T) ≤ 2r − (1/2) r^{39/100}` over every field (`coupled39`,
  `coupled39_anyField`, `sliceRank39`). The induction (`coupled39_fin`) follows Section 4, part (2): for a minimal
  compression of the shared block with `q₁` maximal, the transposed block `Q₀` satisfies the hypotheses of
  Proposition 2.2 of Paper VII, a compression of `Q₀` lifts to a residual bound in `Q̃` (`Core2.lean`,
  `Lift.lean`), and the chain of Paper VII, Section 3, Step 3, gives the inequality of item 4 of the proof, which
  display (12) refutes; (12) is checked with explicit rational bounds, uniformly for every `r > 4096`
  (`Thr39.lean`, `Final39.lean`).
- **Theorem 1.2 (3)** for the exponents `3/8` and `39/100`: `δ_M(r) ≥ (2/3) r^{3/8}`, `δ_M(r) ≥ (1/2) r^{39/100}`
  (`deltaM38`, `deltaM39`), and the partition-rank bounds over a field that is infinite or has `MRk_F(M) = r`
  (`pr38_any`, `pr39_any`; over a finite field with `MRk_F(M) = r` also in a second encoding, `pr38`, `pr39`), from
  Paper III, Theorem 1.3 (2) as proved in the Paper VII Lean record.
- **Theorem 1.2 (3) for every `0 < α < α₂*`**: `δ_M(r) ≥ c(α) r^α` for `r ≥ 2` (`thm12_3_deltaM`), and the
  partition-rank bounds with defect `c(α) r^α` over a field that is infinite or has `MRk_F(M) = r` (`thm12_3_pr`).
- **Theorem 1.2 (1), explicit bound**: `M(r), SR_F(T) ≤ 2r − (2/3) r^{3/8}` over every field (`coupled38`,
  `coupled38_anyField`, `sliceRank38`); and, by a second route, `M(r), SR_F(T) ≤ 2r − (1/2) r^{3/8}`
  (`coupled38_half`, `coupled38_half_anyField`, `sliceRank38_half`).
  The induction (`coupled_bound`) combines the master step of Paper VII with the two-sided bounds of Section 3;
  the thresholds at `α = 3/8` are checked by explicit rational bounds, uniformly for every `r > 1024`.
- **Theorem 1.2 (1), existence claim**: for every root `α_{2A}` of `f_{2A}(α) = 1/4` in `(log₂(6/5), 1/2)` and
  every `0 < α < α_{2A}`, `M(r), SR_F(T) ≤ 2r − (1/2) r^α` (`thm12_1`, `thm12_1_anyField`, `thm12_1_sliceRank`);
  every such root lies in `(3/8, 39/100)`, and one exists (`f2A_root_bounds`, `f2A_root`); the root is unique,
  `α_{2A}*` (`alpha2A_spec`, `thm12_1_final`).
- **The roots of Theorem 1.2 (2)**: `v_lo(α) = 0` has a unique root `α_vlo0` in `(log₂(11/10), 1/2)`, and
  `α₂* < α_vlo0` (`alphaVlo0_spec`, `alpha2_lt_alphaVlo0`); `L` is strictly decreasing on `(1/3, α_vlo0]` and
  `L > R` on `(1/3, α₂*)` (`Lfun_lt_of_lt`, `LR_gt_of_lt`).
- **The root `α₁*` of Theorem 1.1**: `f₁(α) = 1` has a unique positive root `α₁*`, with `1/3 < α₁* < 3/8`
  (`f1_root`, `f1_root_bounds`).
- **The numerical values of the four roots**, rounded to six decimals: `α₁* ≈ 0.354366`,
  `α_{2A}* ≈ 0.384359`, `α_vlo0 ≈ 0.396049` and `α₂* ≈ 0.394886` (`alpha1_decimal`, `alpha2A_decimal`,
  `alphaVlo0_decimal`, `alpha2_decimal`).
- **Theorem 1.1 (1)**: for every positive root `α₁` of `f₁(α) = 1` (the paper's `α₁* ≈ 0.354366`) and every
  `0 < α < α₁`, `M(r), SR_F(T) ≤ 2r − (1/2) r^α` (`thm11_1`, `thm11_1_anyField`, `thm11_1_sliceRank`). The proof
  goes through the bound with exponent `3/8` (every such `α` is below `3/8`), and so uses the master step and
  Proposition 2.2 of Paper VII, which the paper's proof of Theorem 1.1 does not.
- **Theorem 1.1 (2), the cube-root defect bound, over every field** (`CubeRoot.lean`). For a matrix space `L`
  over a field `F` with `r = crk(L_{F̄})`, the commutative rank over the algebraic closure,
  `ncrk_F(L) ≤ 2r − (3/4) r^{1/3}` (`cubeRoot_bound_anyField`); the same over an infinite field with
  `r = crk(L)` (`cubeRoot_bound`); and, for an order-3 tensor `T` over `F` whose slice pencil has commutative
  rank `r` over `F̄`, `SR_F(T) ≤ 2r − (3/4) r^{1/3}` (`sliceRank_cubeRoot`). Here `r^{1/3}` is the real power
  (`Real.rpow`), and the bounds hold for every `r ≥ 0`.
- **Lemma 2.1 (1)–(2), the simultaneous two-sided canonical form**, in coordinate-free form (`TwoSided.lean`):
  a common point `B₀` at which `Q` and `R` attain their commutative ranks, normal forms of `Q(L)` and `R(L)` at
  `B₀`, and the shared block `R_{Q,1}` obtained by polarizing `R(B) Q(B) = 0` (`twoSided_setup`,
  `shared_block`, `polarize`); and **Lemma 2.1 (1)–(3) in the paper's explicit form**, with the block matrices of
  (2) and the identities of (3) (`exists_twoSided_point`, `twoSided_blocks`, `TwoSidedBlocks.lean`).
- **The first inequality of Paper VI, Lemma 3.1 (1)**, in a residual form that implies it, in both orientations
  (`Residual.lean`, `ResidualBound.lean`).
- **The combinatorial core and the induction step** of the proof of Theorem 1.1 (2) (`core_numbers`,
  `step_contra`), with display (1) checked by explicit rational bounds, uniformly for every `r ≥ 129`.

Not formalized are, in particular:
- the limit arguments of the proofs of Theorem 1.1 (1) and Theorem 1.2 (1) (the Lean derives these existence
  claims from explicit bounds);
- the second inequality and the "in particular" clause of Paper VI, Lemma 3.1 (1), and its statement in terms of
  `r_min`.

## Layout

- `paper8_lean.tar.gz` contains:
  - `lean/PaperVIII/*.lean`, the 40 modules of this record;
  - `lean/PaperIII/*.lean`, the 38 modules of the Paper III record;
  - `lean/{PaperVII,TensorRanksII,MLNC,PaperIV,PaperVI,Bridge}/*.lean`, the 104 modules of the Paper VII record;
  - `lean/AxiomsCheck/PaperVIIIAxioms.lean`, `lean/AxiomsCheck/PaperVIIIDecAxioms.lean`,
    `lean/AxiomsCheck/PaperVIIIBlocksAxioms.lean` and `lean/AxiomsCheck/PaperIIIAxioms.lean`;
  - `lean/DEPS.txt`, the import graph.
- `logs/full/` holds the logs of the recorded clean build: per-module exit codes, compiler output, timings
  and the axiom outputs.
- `FORMALIZATION.md`, `NOVELTY.md`, `AUDIT.md` and `AUDIT_RESOLUTION.md` are the documentation, the novelty
  check, the independent audits (of versions 1–7) and the responses to them.
- `lean-toolchain` and `lakefile.toml` are provided for building with Lake.

## Build and verify

- **Toolchain:** Lean 4 `v4.35.0` (`lean-toolchain`) and Mathlib at commit
  `56a005855ea17e0b0958f73ec801ae140b0a1679` (`lakefile.toml`).
- **Build with Lake:**
  ```
  tar xzf paper8_lean.tar.gz
  cp lean-toolchain lakefile.toml lean/
  cd lean
  lake exe cache get && lake build
  ```
- **Verify:** `lake env lean AxiomsCheck/PaperVIIIAxioms.lean` (and `AxiomsCheck/PaperVIIIDecAxioms.lean`,
  `AxiomsCheck/PaperVIIIBlocksAxioms.lean`, `AxiomsCheck/PaperIIIAxioms.lean`) prints the axioms of each theorem.
- **How this release was checked:**
  - every module was compiled from source with `lean`, in the dependency order of `DEPS.txt`, against a
    prebuilt Mathlib at the commit above;
  - the options were `-DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false --threads=1`, from
    an empty output directory;
  - the four axiom-check files were compiled in the same way, which prints the axioms of each declaration;
  - `lake` itself was not run in that check.
- **Checksums:** `sha256sum -c SHA256SUMS`.

## Acknowledgement

Generative AI tools were used to write code, run analyses and draft text; the author directed the work and
takes full responsibility for its content. The audit reports in `AUDIT.md` are independent readings of the
Lean sources against the paper by AI agents that did not write the code.
