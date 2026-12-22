# Lean 4 formalization of Paper VIII, Lemma 2.1, Theorem 1.1 and Theorem 1.2 (explicit bounds) — version 3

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
- the library `PaperVIII` (namespace `PaperVIII`): 26 modules, 5,236 lines;
- the library `PaperIII` (namespace `PaperIII`): 38 modules. These, together with
  `AxiomsCheck/PaperIIIAxioms.lean`, are included byte-identically from version 6 of the Paper III Lean record
  (Zenodo `10.5281/zenodo.25500860`), whose documentation and audits cover them;
- 104 modules of the Paper VII Lean record, version 1 (Zenodo `10.5281/zenodo.25508796`), included byte-identically:
  `PaperVII` (18 modules) and the parts of the libraries it builds on, `TensorRanksII` (10), `MLNC` (37),
  `PaperIV` (21), `PaperVI` (14) and `Bridge` (4). That record's documentation and audits cover them;
- two axiom-check files: `AxiomsCheck/PaperVIIIAxioms.lean` prints the axioms of 72 declarations of `PaperVIII`
  and `AxiomsCheck/PaperIIIAxioms.lean` those of 161 declarations of `PaperIII`.

In total there are 37,012 lines of Lean. Every printed declaration depends only on `propext`,
`Classical.choice` and `Quot.sound`. The `PaperIII` and `PaperVIII` sources contain no `sorry`, no `axiom`
declaration, no `native_decide` and no `set_option`; the included Paper VII record modules contain no `sorry`,
`axiom` or `native_decide`, and one linter option (`MLNC/TightSup.lean`).

## What is new in version 3

Version 1 of this record is Zenodo `10.5281/zenodo.25510861`, and version 2 is Zenodo `10.5281/zenodo.25518595`.
Version 3 adds, with no named input:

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
- **Theorem 1.2 (1), explicit bound**: `M(r), SR_F(T) ≤ 2r − (2/3) r^{3/8}` over every field (`coupled38`,
  `coupled38_anyField`, `sliceRank38`); and, by a second route, `M(r), SR_F(T) ≤ 2r − (1/2) r^{3/8}`
  (`coupled38_half`, `coupled38_half_anyField`, `sliceRank38_half`).
  The induction (`coupled_bound`) combines the master step of Paper VII with the two-sided bounds of Section 3;
  the thresholds at `α = 3/8` are checked by explicit rational bounds, uniformly for every `r > 1024`.
- **Theorem 1.2 (1), existence claim**: for every root `α_{2A}` of `f_{2A}(α) = 1/4` in `(log₂(6/5), 1/2)` and
  every `0 < α < α_{2A}`, `M(r), SR_F(T) ≤ 2r − (1/2) r^α` (`thm12_1`, `thm12_1_anyField`, `thm12_1_sliceRank`);
  every such root lies in `(3/8, 39/100)`, and one exists (`f2A_root_bounds`, `f2A_root`).
- **The root `α₁*` of Theorem 1.1**: `f₁(α) = 1` has a unique positive root `α₁*`, with `1/3 < α₁* < 3/8`
  (`f1_root`, `f1_root_bounds`).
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
  `shared_block`, `polarize`).
- **The first inequality of Paper VI, Lemma 3.1 (1)**, in a residual form that implies it, in both orientations
  (`Residual.lean`, `ResidualBound.lean`).
- **The combinatorial core and the induction step** of the proof of Theorem 1.1 (2) (`core_numbers`,
  `step_contra`), with display (1) checked by explicit rational bounds, uniformly for every `r ≥ 129`.

Not formalized are, in particular:
- in Theorem 1.1, the numerical value `α₁* ≈ 0.354366` (the Lean proves that the root exists, is unique and lies
  in `(1/3, 3/8)`);
- the uniqueness and the value of `α_{2A}*`, the analytic statements on `α_vlo0` and `α₂*`, and the analytic
  limits of the proofs of Theorems 1.1 and 1.2. The existence of `c(α)` is proved for every `0 < α ≤ 39/100`
  (`defect_le39`, `defect_le39_anyField`, `sliceRank_le39`, with `c(α) = 1/2`); this covers Theorem 1.2 (1)
  (`thm12_1`), but not `39/100 < α < α₂*` in Theorem 1.2 (2) and (3);
- Lemma 2.1 (3) and the explicit block matrices of Lemma 2.1 (2) (the coordinate-free form proves what the
  proof of Theorem 1.1 uses);
- the second inequality and the "in particular" clause of Paper VI, Lemma 3.1 (1), and its statement in terms of
  `r_min`.

## Layout

- `paper8_lean.tar.gz` contains:
  - `lean/PaperVIII/*.lean`, the 26 modules of this record;
  - `lean/PaperIII/*.lean`, the 38 modules of the Paper III record;
  - `lean/{PaperVII,TensorRanksII,MLNC,PaperIV,PaperVI,Bridge}/*.lean`, the 104 modules of the Paper VII record;
  - `lean/AxiomsCheck/PaperVIIIAxioms.lean` and `lean/AxiomsCheck/PaperIIIAxioms.lean`;
  - `lean/DEPS.txt`, the import graph.
- `logs/full/` holds the logs of the recorded clean build: per-module exit codes, compiler output, timings
  and the axiom outputs.
- `FORMALIZATION.md`, `NOVELTY.md`, `AUDIT.md` and `AUDIT_RESOLUTION.md` are the documentation, the novelty
  check, the independent audits (of versions 1, 2 and 3) and the responses to them.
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
- **Verify:** `lake env lean AxiomsCheck/PaperVIIIAxioms.lean` (and `AxiomsCheck/PaperIIIAxioms.lean`) prints
  the axioms of each theorem.
- **How this release was checked:**
  - every module was compiled from source with `lean`, in the dependency order of `DEPS.txt`, against a
    prebuilt Mathlib at the commit above;
  - the options were `-DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false --threads=1`, from
    an empty output directory;
  - the two axiom-check files were compiled in the same way, which prints the axioms of each declaration;
  - `lake` itself was not run in that check.
- **Checksums:** `sha256sum -c SHA256SUMS`.

## Acknowledgement

Generative AI tools were used to write code, run analyses and draft text; the author directed the work and
takes full responsibility for its content. The audit reports in `AUDIT.md` are independent readings of the
Lean sources against the paper by AI agents that did not write the code.
