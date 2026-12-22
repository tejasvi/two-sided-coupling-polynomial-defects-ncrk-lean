# Lean 4 formalization of Paper VIII, Lemma 2.1 and Theorem 1.1 (2) — version 1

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
- the new library `PaperVIII` (namespace `PaperVIII`): 9 modules, 1,702 lines;
- the library `PaperIII` (namespace `PaperIII`): 38 modules. These, together with
  `AxiomsCheck/PaperIIIAxioms.lean`, are included byte-identically from version 6 of the Paper III Lean record
  (Zenodo `10.5281/zenodo.25500860`), whose documentation and audits cover them;
- two axiom-check files: `AxiomsCheck/PaperVIIIAxioms.lean` prints the axioms of 16 declarations of `PaperVIII`
  and `AxiomsCheck/PaperIIIAxioms.lean` those of 161 declarations of `PaperIII`.

In total there are 12,647 lines of Lean. Every printed declaration depends only on `propext`,
`Classical.choice` and `Quot.sound`. The sources contain no `sorry`, no `axiom` declaration, no `native_decide`
and no `set_option`.

## What is formalized

The full inventory, with the inputs of every theorem, is **`FORMALIZATION.md`**. In summary, with no named
input:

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
- Theorem 1.1 (1) (the bound for every exponent `α < α₁*`);
- Theorem 1.2;
- Lemma 2.1 (3) and the explicit block matrices of Lemma 2.1 (2) (the coordinate-free form proves what the
  proof of Theorem 1.1 uses);
- the second inequality and the "in particular" clause of Paper VI, Lemma 3.1 (1), and its statement in terms of
  `r_min`.

## Layout

- `paper8_lean.tar.gz` contains:
  - `lean/PaperVIII/*.lean`, the 9 new modules;
  - `lean/PaperIII/*.lean`, the 38 modules of the Paper III record;
  - `lean/AxiomsCheck/PaperVIIIAxioms.lean` and `lean/AxiomsCheck/PaperIIIAxioms.lean`;
  - `lean/DEPS.txt`, the import graph.
- `logs/full/` holds the logs of the recorded clean build: per-module exit codes, compiler output, timings
  and the axiom outputs.
- `FORMALIZATION.md`, `NOVELTY.md`, `AUDIT.md` and `AUDIT_RESOLUTION.md` are the documentation, the novelty
  check, the independent audit and the responses to it.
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
  - the options were `-DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false`, from an empty
    output directory;
  - both axiom-check files were then run;
  - `lake` itself was not run in that check.
- **Checksums:** `sha256sum -c SHA256SUMS`.

## Acknowledgement

Generative AI tools were used to write code, run analyses and draft text; the author directed the work and
takes full responsibility for its content. The audit reports in `AUDIT.md` are independent readings of the
Lean sources against the paper by AI agents that did not write the code.
