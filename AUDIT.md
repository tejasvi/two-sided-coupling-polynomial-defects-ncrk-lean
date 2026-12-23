# Audits of the Lean record of Paper VIII

This file contains the independent audits of this record, each followed by its re-verifications or final
checks, where there were any:
- Part 1, version 1: Lemma 2.1, Theorem 1.1 (2) and the residual form of Paper VI, Lemma 3.1 (1);
- Part 2, version 2, first stage: Theorem 1.2 (1) (explicit bound) and Theorem 1.1 (1);
- Part 3, version 2, second stage: Theorem 1.2 (2) (explicit bound) and Theorem 1.2 (3) for the exponents
  `3/8` and `39/100`;
- Part 4, version 3, first stage: the partition-rank bounds of Theorem 1.2 (3) under the paper's
  hypothesis;
- Part 5, version 3, second stage: the root `α₁*` of Theorem 1.1, and the fixes made after Part 4 (its
  "final sources" are those of the second stage, and the pack checked there was superseded);
- Part 6, version 3, final sources: the existence claim of Theorem 1.2 (1) and the root `α_{2A}*`, and the
  fixes made after Part 5;
- Part 7, version 4: the existence claim of Theorem 1.2 (2) for every `α < α₂*`, the root `α₂*`, and
  Theorem 1.2 (3) for these `α`;
- Part 8, version 5: the uniqueness of `α_{2A}*`, the root `α_vlo0`, and the claims on `L` and `R`.
- Part 9, version 6: the numerical values of the roots `α₁*`, `α_{2A}*`, `α_vlo0` and `α₂*`.
- Part 10, version 7: Lemma 2.1 in the paper's explicit form.

Each part refers to the files and logs as they were at the time of its checks. In Part 1, `logs/full/` means
the logs shipped with version 1, in Parts 2 and 3 those of version 2 (in Part 2, the logs of the final
clean build of its first stage, which was not released on its own), and in Parts 4–6 those of version 3 (the
clean builds checked in Parts 4 and 5 belong to earlier stages of version 3, which were not released on
their own), in Part 7 those of version 4, in Part 8 those of version 5, and in Part 9 those of version 6. The
logs shipped with this version, in `logs/full/`, are those of the clean build of the final sources of
version 7. The audit in Part 10 checked the builds of the audited sources; the final sources differ from them
in comments, docstrings and line breaks only (see the resolution of Part 10), and their build is checked in the
final check of Part 10. The shipped logs are sanitized, and the internal checksum
list of the build and the list of source hashes recorded with it are not shipped.

---

# Part 1: version 1

# Audit: Paper VIII, Lemma 2.1 and Theorem 1.1 (2)

*Note on references.* The audit and its first re-verification were carried out against the pre-publication
version of the paper, called "the note" below. Its Sections 1 and 2 are Sections 2 and 3 of the published
paper. It numbered Lemma 2.1 as Lemma 30.1, Theorem 1.1 as Theorem 30.1 and Theorem 1.2 as Theorem 30.2,
and labelled the displays (1) and (3)–(7) of the published paper as (T1) and (E1)–(E5); the statements
used here are the same (see the second re-verification). The documents and the Lean docstrings were later
switched to the published numbering. File and line references are to the files as they were at the time
of each check. Three clean builds are mentioned: the first and the second (not shipped), and the final
one, whose logs are in `logs/full/`.

Scope:
- the new modules `src/PaperVIII/*.lean` (9 files, 1,697 lines);
- `src/AxiomsCheck/PaperVIIIAxioms.lean` and the new lines of `src/DEPS.txt`;
- the unchanged part `src/PaperIII/`;
- the logs of the first clean build;
- the documents `FORMALIZATION.md` and `NOVELTY.md`.

I compared the work with the following sources:
- the Paper VIII note, read as text:
  - Section 1 (Lemma 30.1 and its proof);
  - Section 2 (Theorem 30.1, the setup, (T1), Steps 1–3 and the explicit check at `α = 1/3`, `c = 3/4`,
    `R₀ = 128`);
- the Paper VI source (`main.tex`, lines 253–285, Lemma 3.1 and its proof);
- the Paper IV source (`main.tex`, lines 174–243, Lemma 2.1 and its proof).

I read the Mathlib source as text. I built nothing. I re-derived every mathematical step below by hand, and
checked the numbers with a few lines of exact rational and floating-point arithmetic.

**`PaperIII/` is unchanged.**
- `src/PaperIII` is identical to the sources of version 6 of the Paper III Lean record (`diff -r` is empty).
  Both trees have 38 files.
- `src/AxiomsCheck/PaperIIIAxioms.lean` is byte-identical to the copy in version 6 of that record.
- `src/DEPS.txt` minus its `PaperVIII` lines is byte-identical to the dependency list of version 6 of that
  record.

**`DEPS.txt`.** The ten new lines match the `import` lines of the nine `PaperVIII` files and of
`PaperVIIIAxioms.lean`. `Analytic.lean` imports only Mathlib. `Residual.lean` imports `PaperIII.Main`.
The chain is linear:

`ResidualBound` → `PointedNF` → `TwoSided` → `CoreLemmas` → `Core` → `CubeRoot` (+ `Analytic`) → `Main`.

---

## (a) Statements: PASS with nits

### The three final theorems (`src/PaperVIII/CubeRoot.lean`)

**`cubeRoot_bound`** (`CubeRoot.lean:110-112`):

`[Field K] [Infinite K]`, `X : Submodule K (Matrix p q K)` ⊢
`(ncrk X : ℝ) + 3/4 * (crk X : ℝ) ^ ((1:ℝ)/3) ≤ 2 * crk X`.

- The exponent is `(1 : ℝ) / 3`, so `^` is `Real.rpow` with exponent 1/3. It is not natural-number division.
- The base `(crk X : ℝ)` is nonnegative.
- The only hypotheses are the type-class assumptions: `Fintype` and `DecidableEq` on the index types, and
  `Infinite K`. `DecidableEq` is harmless.
- `crk` and `ncrk` are the audited `PaperIII/Defs.lean:28,37` definitions:
  - `crk` is the `sSup` of the ranks over the `K`-points of `X`;
  - `ncrk` is the `sInf` of `dim Y + codim U` over compressions.
- The rearrangement `ncrk ≤ 2r − (3/4) r^{1/3}` is exact.
- At `r = 0` the statement reads `ncrk X ≤ 0`, since `0 ^ (1/3) = 0` for `rpow`. This is true, and no
  hypothesis is lost. So "for every `r ≥ 0`" is a faithful extension of the note's "for all `r ≥ 1`".
- Over `K = F̄` this is exactly `M(r) ≤ 2r − (3/4) r^{1/3}`, with the note's `M(r) = M_{F̄}(r)`, for every
  matrix format.

**`cubeRoot_bound_anyField`** (`CubeRoot.lean:120-123`):

`ncrk_F(L) + (3/4) r^{1/3} ≤ 2r` with `r = crk (bc (AlgebraicClosure F) L)`.

- `crk` is taken over `F̄`, as required. `bc` is the span of the image of `L` (`PaperIII/AnyField.lean:39-41`).
- There are no hypotheses on `F`.
- This is the reading under which the note's claim `M_F(r) ≤ M_{F̄}(r)` (note, Section 1, preamble) holds for
  finite `F`. It is the convention of the whole series: `crk` and `ncrk` are over `F̄`.

**`sliceRank_cubeRoot`** (`CubeRoot.lean:130-133`):

`SR_F(T) + (3/4) r^{1/3} ≤ 2r` with `r = genRank (AlgebraicClosure F) T`.

- `genRank` is `max_{x ∈ F̄^a} rank(Σ x_i T_i)` (`PaperIII/SliceRank.lean:52-53`).
- `sliceRank` is the standard slice rank: the least number of rank-one slices along any of the three modes
  (`SliceRank.lean:42-49`).
- This is Theorem 30.1 (2) for tensors whose slice pencil has commutative rank `r` over `F̄`. No hidden
  hypotheses.

Minor point: the index types in the three theorems are in `Type` (universe 0). This is harmless, because
finite index types can always be re-indexed by `Fin n`.

### Intermediate statements

**Residual lemmas.**
- `finrank_range_resMap_add_le` (`Residual.lean:167-174`) is the pointwise inequality
  `rank(res) + rank Q + rank R ≤ rank(R jS) + rank([Q jD]_S) + rank [[P,Q],[R,0]]`. Its hypothesis is
  `im Q ⊆ S + im(Q jD)`. This is exactly what the docs say (`FORMALIZATION.md:41-44`).
- `ncrk_le_add_lncrk_resQ` (`Residual.lean:287-294`) is `ncrk L ≤ k + ncrk(res)` for a compression
  `(U, im jY)` of `Q(L)` and a complement `im jC` of `U`. This is the covering step of Paper IV, Lemma 2.1.
- `ncrk_le_add_lncrk_resR` (`Residual.lean:348-352`) is the same for the transposed residual. It holds for
  every injective `jU`; no compression hypothesis is needed. This is correct, and slightly more general.
- `lcrk_resQ_le` (`ResidualBound.lean:60-65`) is `crk(res) + crk R(L) + 2 crk(Q(L)|_U) ≤ k + dim Y`. This is
  Paper VI's `crk(𝓜) ≤ (r − r_R) + p − 2 crk(Q₁₂)`, since `Q(U) ⊆ Y` makes `crk(Q|_U) = crk(Q₁₂)`.
- `lcrk_resR_le` (`ResidualBound.lean:114-119`) is `crk(res) + crk Q(L) + 2 crk([R|_C]_Y) ≤ k + dim C`. This is
  the same statement applied to `Lᵀ`:
  - `R(L)` plays the role of `Q(Lᵀ)`;
  - `(Y^⊥, U^⊥)` is the transposed compression;
  - `dim U^⊥ = dim C`.

  Transposing the Lean residual `(u, n) ↦ ([P u + Q n]_U, R u)` gives Paper IV's residual for `Lᵀ`. The
  codomain `K^m` in place of `Y` does not change `crk` or `ncrk`.
- *Nit (statement vs. label).* These lemmas are the residual form. Paper VI, Lemma 3.1 (1) itself is stated
  through `r_min` and `Δ_Q`: `p ≥ 2 crk(Q₁₂) − Δ_Q`. That form follows at once from `ncrk(res) ≥ N` and the
  definition of `r_min`, but it is not stated in Lean, and `M` is not defined. Two further parts of Paper VI,
  Lemma 3.1 (1) are not formalized:
  - the second inequality `p + 2q ≥ 2 r_Q − Δ_Q`;
  - the "in particular" clause (`Δ_Q = 0 ⇒ p = 0`).

  None of these is used in Theorem 30.1. See (d) for the doc fix.

**`twoSided_setup`** (`TwoSided.lean:165-180`).
- Its conclusion gives:
  - linear maps `ψ_Q`, `ψ_R` with `diag(I,0) ∈ ψ_Q(L)`, `ψ_R(L)`;
  - `crk` and `ncrk` of `ψ_Q(L)`, `ψ_R(L)` equal to those of `Q(L)`, `R(L)`;
  - `τ` injective and `σ` surjective with `σ ∘ R(ψ_Q B) = Q(ψ_R B) ∘ τ` for all `B ∈ L`;
  - `r_Q + b = r` and `r_R + a' = r`.
- This is exactly what `core_numbers` consumes.
- *Nit.* As stated, `ψ_Q` and `ψ_R` are existential. The statement alone does not say that `ψ_Q(B)` is
  `Q(B)` in new bases, or that one point `B₀` gives the identity block of both. That concrete content is in:
  - `shared_block` (`TwoSided.lean:118-120`), stated for the concrete `nfLin Qlin eV eW` and
    `nfLin Rlin eV' eW'` at a common `B₀`;
  - `exists_normal_form_at` (`PointedNF.lean:24-29`);
  - `nfLin_crk`, `nfLin_ncrk`, `Qlin_nfLin`, `Rlin_nfLin` (`PointedNF.lean:112-136`);
  - `exists_generic_lin2` (`PaperIII/Lemma41Three.lean:120-127`), which is Lemma 30.1 (1).

  So the full coordinate-free Lemma 30.1 (1)–(2) is present, but spread over these declarations rather than
  in `twoSided_setup`.

**Is the coordinate-free Lemma 30.1 a faithful replacement?** Yes, for what Theorem 30.1 uses. The proof of
Theorem 30.1 uses four things:
1. `Q̃`, `R̃` in normal form with the same `crk` and `ncrk` as `Q`, `R`.
2. Their inner blocks `Q_Q`, `R₂₁`, which are the `Q` block of `ψ_Q(L)` and the `R` block of `ψ_R(L)`.
3. The shared block: `R_{Q,1}` in `Q̃` and `−R_{Q,1}` in `R̃`.
4. The dimension count `ε = r − r_Q − r_R`.

In Lean the shared block is `sh = σ ∘ R_Q = Q_R ∘ τ`, and `dim ker σ = b − r_R = ε`. A compression `(U₁, Y₁)`
of `sh` gives the paper's two compressions exactly:
- `(U₁, σ⁻¹(Y₁))` of the `R` block of `Q̃`, of size `q₁ + p₁ + ε`. This is the paper's
  `(q₁, p₁ + ε)`-compression of `R_Qᵀ`.
- `(τ(U₁), Y₁)` of the `Q` block of `R̃`, of size `p₁ + (q₁ + ε)`.

The zero blocks in the paper's display (`R_top,2 = 0`, `R₂₂ = 0`, and the zero block of `Q̃`) are the
`S ≡ 0` of the two normal forms. They follow from `higher_id` (Paper III, Lemma 3.1 (1)) applied to `ψ_Q(L)`
and `ψ_R(L)`, which the proof uses where needed (`TwoSided.lean:200`, `Residual.lean:315,367`). Two things are
not formalized, and the docs say so:
- the explicit matrices of Lemma 30.1 (2);
- Lemma 30.1 (3).

The paper's hypotheses `b₁, c₁ > r` and `r_Q, r_R ≥ 1` are not needed in Lean, which is more general.

**`core_numbers`** (`Core.lean:63-72`). It returns twelve naturals with explicit witnesses
(`Core.lean:170-183`):
- `r_Q`, `r_R`, `n_Q`, `n_R` are `crk`/`ncrk` of `Q(L)`, `R(L)`;
- `p₁ = dim Y₁` and `q₁ = codim U₁`;
- `u₁` and `v₁` are the `crk` of `R_{1,u}` and `R_{2,c}`;
- `c_QQ` and `c_R21` are the `crk` of the inner blocks;
- `c₄` and `c₅` are the `crk` of the two residuals.

Every conjunct is a true statement of the meaning the docs give (`Core.lean:14-20`). In particular, (E3) is
`n_Q + r_R ≤ r + p₁ + q₁`, which is the note's `N ≤ ncrk(Q) ≤ r_Q + ε + p₁ + q₁`.

*Nit.* The docs call `core_numbers` "the inequalities (E1)–(E5)" (`FORMALIZATION.md:28`). More
precisely:
- it supplies (E3) and the combinatorial inequalities behind (E4) and (E5): `c₄ + c_QQ + 2v₁ ≤ r_Q + q₁` and
  `c₅ + c_R21 + 2u₁ ≤ r_R + p₁`;
- the real inequalities (E1), (E2), (E4) and (E5) are derived in `step_contra`.

**`step_contra`** (`Analytic.lean:118-128`).
- It is stated for an abstract predicate `Rz`, with the induction hypothesis `hIH` and the numbers of
  `core_numbers` as hypotheses. Its conclusion is `False` from `2r < n_L + g(r)`.
- It is used only with `Rz = Realizes K` (`CoreLemmas.lean:24-25`: some `Fin`-indexed space with `crk = c` and
  `ncrk ≥ n`). In `cubeRoot_bound_fin`, `hIH` is discharged from the strong-induction hypothesis
  (`CubeRoot.lean:83-87`).
- Nothing is vacuous. Every hypothesis of `step_contra` is discharged at the call sites (`CubeRoot.lean:93-95`,
  `105-107`), and the final theorem has no leftover hypotheses.
- *Nit.* The docs list only "the induction hypothesis" as its input (`FORMALIZATION.md:29`). It also takes
  the core numbers as hypotheses.

---

## (b) Proofs: PASS

**Axioms and tactics.**
- `grep` over all 49 source files finds none of:
  - `sorry`, `admit`, `native_decide`;
  - `set_option`, `axiom`;
  - `implemented_by`, `extern`, `unsafe`, `opaque`.
- The two `decide` calls (`CubeRoot.lean:52,54`) are kernel `decide` on `H12 1..6` and on
  `27·t ≤ 64·(2t − H12 t)³` for `t ≤ 6`.
- The `-D` options in the build command (`autoImplicit=false`, `Elab.async=false`) are elaboration settings,
  not source `set_option`s.

**`@[irreducible]` on `nfLin`** (`PointedNF.lean:90`). This is harmless:
- the attribute only stops the elaborator from unfolding definitions;
- it adds no axiom and does not change what `nfLin` denotes;
- the kernel still checks proofs against the unchanged body;
- every use goes through the equation lemma (`rw [nfLin]`, `simp only [nfLin]`) at `PointedNF.lean:101,108,157`;
- the `#print axioms` output for all 16 declarations is the standard three.

**The pointwise residual inequality** (`Residual.lean:76-174`). I re-derived it.
1. Lower bound for the full matrix (`finrank_range_fullMap_ge`):
   - the second-coordinate image of `(v, n) ↦ (P v + Q n, R v)` is `im R`;
   - its kernel inside the range contains `(P(ker R) + im Q) × 0`;
   - so `rank ≥ rank R + dim(P(ker R) + im Q)`.
2. Upper bound for the residual (`finrank_range_resMap_le`):
   - the second-coordinate image of the residual is `im(R jS)`;
   - its kernel part lies in `(Z mod S) × 0`, where `Z = P(S ∩ ker R) + im(Q jD)`;
   - so `rank(res) ≤ rank(R jS) + dim(Z + S) − dim S`;
   - by `hD`, `im(Q jD) + S = im Q + S`.
3. Combining the two: what remains is `dim(X₁ ∩ im Q) ≤ dim(X₁ ∩ (im Q + S))`, together with
   `X₁ = P(S ∩ ker R) ⊆ P(ker R)`. Both are trivial.

The inequality is correct as stated. The Lean then uses `rank B ≤ k` at the point. This is a valid
alternative to Paper IV's quotient by `im R₁` and does not use `R P Q ≡ 0`. The docs record the difference
(`FORMALIZATION.md:45`).

**Residual rank bounds** (`ResidualBound.lean`).
- `lcrk_resQ_le`: `rank Q` cancels between the pointwise inequality and the block-triangular bound
  `rank([Q|_C]_Y) + rank(Q|_U) ≤ rank Q` (`rank_quot_add_rank_le`). Then two facts give the bound:
  - `rank(R jY) + rank(Q|_U) ≤ dim Y`, from `R Q = 0` and `Q(U) ⊆ Y`;
  - `rank(full) ≤ k`.

  A common generic point is needed only for three families (`res`, `R`, `Q|_U`), and it is supplied by
  `exists_generic_lin3`. Correct.
- `lcrk_resR_le`: here `hD` is trivial (`jD = id`). The key fact is
  `rank([Q]_U) + rank([R|_C]_Y) ≤ dim C`:
  - `Y.mkQ ∘ R` kills `im Q + U`, so `rank(Y.mkQ ∘ R) ≤ k − dim(im Q + U)`;
  - and `rank([Q]_U) = dim(im Q + U) − dim U`.

  Correct.
- Covering (`Residual.lean:287-388`). The compression of `L` is:
  - columns `φ(U' × U)`, where `φ((a, d), u) = (jY a, jC d + u)`;
  - rows `projLin⁻¹(Y')`.

  `[Q u]_Y = 0` because `Q(U) ⊆ Y`. The size is at most
  `dim Y' + dim A + k + dim D − dim U' = k + ncrk(res)`. The `resR` version is the same with `U = 0`.
  Correct.

**The shared-block identity** (`TwoSided.lean:118-135`). I re-derived it. Write `w = eV(u, 0)`.
- LHS: `σ((eW Q(B) w)₂) = −(eW' R(B₀) Q(B) w)₁`. This uses `R_split`: the part
  `eW⁻¹((eW v)₁, 0) = Q(B₀) eV(·, 0)` lies in `im Q(B₀) ⊆ ker R(B₀)`.
- RHS: `Q_R(B)(τ u) = (eW' R(B) Q(B₀) w)₁`. This uses `V_split`: `eV'⁻¹ Q(B₀) w` has first component 0,
  because `R(B₀) Q(B₀) = 0` and `R̃(B₀) = diag(I, 0)`.
- They agree by the polarization `R(B₀) Q(B) + R(B) Q(B₀) = 0` (`polarize`, `TwoSided.lean:29-41`). This is
  obtained from `R Q ≡ 0` at `B₀`, `B` and `B₀ + B`, in every characteristic, as in the note.

Two further facts:
- `τ` is injective (`TwoSided.lean:139-150`): `τ u = 0` forces `Q(B₀) eV(u, 0) = 0`, hence `u = 0`.
- `σ` is surjective (`TwoSided.lean:154-159`): the preimage of `z` is `(eW eV'(−z, 0))₂`.

All of this matches the docs (`FORMALIZATION.md:57-61`).

**The core** (`Core.lean`).
- (E3), `Core.lean:112-121`: combines
  - Paper III, Lemma 3.1 (2) for `ψ_Q(L)`;
  - the compression `(U₁, σ⁻¹ Y₁)` of its `R` block;
  - `dim σ⁻¹(Y₁) = p₁ + dim ker σ`;
  - `dim ker σ + r_R = b` and `r_Q + b = r`.
- (E4), `Core.lean:125-147`: this is `lcrk_resR_le` on `ψ_Q(L)`, with:
  - `k = r_Q`;
  - `crk` of its `Q` block equal to `c_QQ`;
  - `dim C₁ = q₁`.

  `crk([R|_{C₁}]_Y) = v₁` holds because `ker Y.mkQ = ker(Y₁.mkQ ∘ σ)`, so the two images have equal
  dimension at every `B`.
- (E5), `Core.lean:149-168`: this is `lcrk_resQ_le` on `ψ_R(L)`, with `U = τ(U₁)` and `Y = Y₁`.
  `crk(Q|_{τ U₁}) = u₁` holds because the ranges are equal.
- The `ncrk` lower bounds:
  - `ncrk(R_{1,u}) ≥ p₁` and `ncrk(R_{2,c}) ≥ q₁` come from the minimality of `(U₁, Y₁)`
    (`CoreLemmas.lean:73-133`), as in the note;
  - `ncrk(res) ≥ n − k` comes from the covering lemmas;
  - `ncrk(Q_Q) ≥ n_Q − r_Q` and `ncrk(R₂₁) ≥ n_R − r_R` come from Paper III, Lemma 3.1 (2).

**Replacement of `r_min` by `min(crk(res), r_Q)`** (`Analytic.lean:178-190`, `199-211`). This is correct.
- The note uses `m = r_min,Q` for two properties:
  - (i) `m ≤ r_Q < r` and `N_Q + g(m) ≤ 2m`;
  - (ii) `m + crk(Q_Q) + 2v₁ ≤ r_Q + q₁` (Paper VI).
- With `m = min(c₄, r_Q)`, (ii) follows from `c₄ + c_QQ + 2v₁ ≤ r_Q + q₁` and `m ≤ c₄`.
- For (i), split on `c₄`:
  - if `c₄ ≤ r_Q`, the induction hypothesis applies to the residual (`c₄ < r`, `ncrk ≥ N_Q`);
  - if `c₄ > r_Q`, then `m = r_Q`, and `N_Q + g(r_Q) ≤ n_Q + g(r_Q) ≤ 2r_Q` by the induction hypothesis on
    `Q(L)`.
- The `min` is needed because `c₄` may exceed `r_Q`, and even reach `r`. The same holds for `R` with `c₅`.
- This makes the Lean independent of the attainment of `M`. It is a sound simplification.

**`step_contra`.** I checked each step against the note with `s = r^{1/3}`, `u = (3/4)/s²`, so that
`g(r) = u r`.
- Step 1 (`T < (1 − y)(3/4)s`, i.e. `t < γ`):
  - `E_bound` with `β = (1 − u)/2` gives `n_Q + (3/4) y s < 2 r_Q`, using `n_Q > r − (3/4)s = (1 − u) s³`;
  - with `2r_Q ≤ r − T`, this is the note's bound.
- (E4): summing `hm1` and `hm2` gives `N_Q + (3/4) x_Q s < m + c_QQ`. Then
  `g(v₁) ≤ 2v₁ − q₁ ≤ r_Q − c_QQ − m < 2r_Q − n_Q − (3/4) x_Q s < (1 − x_Q)(3/4)s − T`.
  This is the note's (E1) and (E4) with `A = 1 − x_Q`. The bound is slightly tighter, since `N_Q` is used
  directly.
- (E5): the same, with `x_R` and `+T`. This is the note's (E2) and (E5).
- (E3): `p₁ + q₁ ≥ n_Q + r_R − r > r_R − (3/4)s` and `2 r_R > r − (3/4)s`. These give
  `u₁ + v₁ > r/4 − (9/16)s = β_R s³`.
- Finish:
  - from the bounds on `g(v₁)` and `g(u₁)`: `v₁ < s³ (A − t)³` and `u₁ < s³ (B + t)³`;
  - hence `β_R < (A − t)³ + (B + t)³`;
  - `final_T1` contradicts this.

**Numerical check of (T1)** (`Analytic.lean:76-115`). All rational inequalities hold, and I recomputed them
exactly.
- For every `r ≥ 129`:
  - `s ≥ 5.05`, since `5.05³ = 128.79 ≤ 129`;
  - `u ≤ 0.75/5.05² = 0.0294089 ≤ 0.02941`.
- `root_bounds` at `u = 0.02941`:
  - `0.7857³ ≤ (1 − u)/2`;
  - `0.6173³ ≤ (1 − 2u)/4`;
  - `0.6108³ ≤ (1 − 3u)/4`.
- Hence `A ≤ 0.3827`, `B ≤ 0.3892` and `t < 0.2143`.
- `cube_sum_mono`: `f(t) = (A − t)³ + (B + t)³` is nondecreasing on `[0, γ]` when `0 ≤ γ ≤ A ≤ B`, because
  `f' = 3((B + t)² − (A − t)²) ≥ 0`. This is correct.
- `(0.1684)³ + (0.6035)³ = 0.224578 < 0.2246 < 0.2279425 = (1 − 3·0.02941)/4 ≤ β_R`.
- For comparison, at `r = 129` itself:
  - `F₁₂₉(γ) = 0.224329`;
  - `β_R(129) = 0.227968`.

  This confirms the note's values `< 0.2244` and `> 0.2279`.
- The Lean checks (T1) uniformly for all `r ≥ 129`, rather than at `r₀` followed by the note's monotone
  comparison. This is stronger and needs no monotonicity argument.

**Base cases** (`CubeRoot.lean:42-67`). These are correct, and I checked all `t = 1..128`.
- `D = 2t − H12(t)` for `t ≤ 6`:
  - `H12(1..6) = 1, 3, 4, 6, 7, 10`, so `D = 1, 1, 2, 2, 3, 2`;
  - these are the note's `Δ` values.
- `D = 3` for `7 ≤ t ≤ 63`, from `ncrk_le_two_mul_sub_three_final`.
- `D = 4` for `64 ≤ t ≤ 128`, from `ncrk_log_bound_final`: `⌊log₂ t⌋/3 + 1 + 1 = 4`.
- `27t ≤ 64 D³` holds throughout. The tightest cases are:
  - `t = 2`: `54 ≤ 64`;
  - `t = 63`: `1701 ≤ 1728`;
  - `t = 128`: `3456 ≤ 4096`.
- This gives `(3/4) t^{1/3} ≤ D` by `gfun_le_of`.

**The induction** (`CubeRoot.lean:71-107`). This is a strong induction on `r` over `Fin`-indexed spaces.
- It takes the normal form from `exists_normal_form`.
- It transposes `L` when `r_Q > r_R`. The four transposition facts used are:
  - `diag(I,0)` is preserved;
  - `crk` is preserved;
  - `blkQ ↔ blkRᵀ`;
  - `ncrk_map_tr`.
- `cubeRoot_bound` reduces arbitrary index types to `Fin` through `realizes_mat`.

The every-field forms use:
- `ncrk_le_ncrk_bc`;
- `sliceRank_le_ncrk`;
- `genRank_eq_crk`.

These are all audited Paper III results.

---

## (c) Build: PASS

- The results file of the first clean build has 49 `rc=0` lines and `ALLDONE`. They cover:
  - 38 `PaperIII` modules;
  - 9 `PaperVIII` modules;
  - the two axiom files.
- All 47 module `.out` files are empty (0 bytes).
- The two non-empty outputs are the axiom files:
  - `AxiomsCheck_PaperIIIAxioms.out`: 161 lines;
  - `AxiomsCheck_PaperVIIIAxioms.out`: 16 lines.

  Every line is `depends on axioms:` with a subset of `[propext, Classical.choice, Quot.sound]`. No line
  contains `sorryAx`, `ofReduceBool` or `trustCompiler`.
- The 16 `PaperVIII` declarations printed are exactly the 16 `#print axioms` lines of
  `src/AxiomsCheck/PaperVIIIAxioms.lean`. Each has `[propext, Classical.choice, Quot.sound]`.
- **Hashes.**
  - the sources match the source hashes of the first clean build on all 50 entries;
  - the entry set equals the file set of `src/` (49 `.lean` files and `DEPS.txt`);
  - the dependency list recorded with the first clean build is identical to `src/DEPS.txt`;

  So the build compiled exactly the current `src/`.
- The build command (`.time` files) is `lean v4.35.0` with `-DautoImplicit=false -DElab.async=false
  --threads=1`.
- *Note for packaging, not a defect of the build.* The raw `.time` files and the `RESULTS.txt` header contain
  absolute paths and a machine name. Previous delivery packs sanitized these (to `lean ...` and
  `host build-machine`). The same is needed here if `logs/` is shipped.

---

## (d) Documents: PASS with nits

**Accuracy.** The statements table, notes 1–6 and "Differences" agree with the Lean, apart from the items
below. I found no overstatement of what is proved: Theorem 30.1 (2) is fully proved over every field,
including slice rank.

**Fixes** (`FORMALIZATION.md` unless stated):

1. **Paper VI label** (`:27`). The row says "Paper VI, Lemma 3.1 (1)". The Lean proves the first inequality
   of that lemma in residual form. With `crk(res)` in place of `r_min`, this form implies the lemma's
   `p ≥ 2 crk(Q₁₂) − Δ_Q`. Suggested wording: "Paper VI, Lemma 3.1 (1), first inequality, in residual form
   (`crk(res)` in place of `r_min`)".
2. **"Not formalized" is incomplete** (`:108-113`). Add the following from Paper VI, Lemma 3.1 (1):
   - the second inequality `p + 2q ≥ 2 r_Q − Δ_Q`;
   - the "in particular" clause;
   - the statement in its `r_min`/`M` form.

   None of these is used by Theorem 30.1. Optionally also list the explicit block matrices of Lemma 30.1 (2).
   They are already mentioned under Differences 1.
3. **`NOVELTY.md:8-9`.** "The cited Paper VI, Lemma 3.1 (1) and the residual argument of Paper IV,
   Lemma 2.1 behind it are also proved here" overstates on two counts:
   - only the first inequality is proved, in residual form;
   - the rank bound uses a different argument from Paper IV (no quotient by `im R₁`), and only the covering
     step is Paper IV's.

   Suggested wording: "The first inequality of the cited Paper VI, Lemma 3.1 (1), in a residual form that
   implies it, is also proved here."
4. **Garbled sentence** (`:83-84`). "in each, the larger of the two values is `min(crk(res), r_Q)` or `crk` of
   the block" is not what the proof does. The two values are both bounded below and then summed. Suggested
   wording: "in each, the two values `m` are `min(crk(res), r_Q)` (resp. `r_R`) and `crk` of the block
   `Q_Q` (resp. `R₂₁`); both satisfy `N + g(m) ≤ 2m`, and their sum is bounded by the residual inequality".
5. **"listed in `PaperVIII/Main.lean`"** (`:13`). `polarize` and `cubeRoot_bound_fin` are among the 16 checked
   declarations but are not named in `Main.lean`. Either say "listed in `AxiomsCheck/PaperVIIIAxioms.lean`" or
   add the two names to `Main.lean`'s docstring.
6. **Lemma 30.1 row** (`:26`). Add that `twoSided_setup` states `ψ_Q` and `ψ_R` existentially. The link to
   `Q`, `R` and the common point `B₀` are in `shared_block`, `nfLin_*` and `exists_normal_form_at`.
   Lemma 30.1 (1) is `exists_generic_lin2` from the Paper III part.
7. **`core_numbers` row** (`:28`). It provides (E3) and the combinatorial inequalities behind (E4) and (E5).
   The real inequalities (E1), (E2), (E4) and (E5) are in `step_contra`.
8. **`step_contra` row** (`:29`). Its inputs also include the numbers of `core_numbers`, as hypotheses.
9. **(T1)** (`:86`, `:106`). The check is not only "at `r₀ = 129`". The bounds `s ≥ 5.05` and `u ≤ 0.02941`
   hold for every `r ≥ 129`, so the Lean checks the inequality uniformly. This replaces the note's comparison
   with `r₀` (the monotonicity of `F_{r₀}` and `u(r) ≤ u(r₀)`). Say so in Differences 4.
10. **Lemma 2.1** (`:8`). Paper III, Lemma 2.1 (the equality) is `ncrk_bc_eq`. `ncrk_le_ncrk_bc` is the
    direction used. Cite both, or say "the direction ≤ of Lemma 2.1".
11. *Optional, Lean docstrings.* Two docstrings call the parametrized spaces "uncovered":
    - `Residual.lean:8-9`;
    - `Residual.lean:347`.

    For a compression `(U, Y)` of `Q`, `im jS = Y` and `im jD = C` are its covered rows and columns. In the
    covering of `L`, the rows `im jU` are covered. Suggested wording: "the covered rows `Y = im jS` and
    covered columns `im jD` of the compression of `Q(L)`".

**Public wording rules.** I grepped both documents and all `PaperVIII` sources. The result:
- no claims beyond what is proved;
- no internal project names;
- no absolute paths;
- no infrastructure jargon.

"No named input" (`Main.lean:8`) is acceptable wording.

**Novelty.** One keyword-only web search (Lean 4, Mathlib, non-commutative rank, commutative rank, matrix
spaces) found nothing that contradicts `NOVELTY.md:10-14`. Mathlib has `Matrix.rank` and `Real.rpow`, but
no commutative rank, compressions or slice rank.

---

## Overall verdict: PASS with nits

Verdicts by part:

| Part | Verdict |
|---|---|
| (a) Statements | PASS with nits |
| (b) Proofs | PASS |
| (c) Build | PASS |
| (d) Documents | PASS with nits |

- `cubeRoot_bound`, `cubeRoot_bound_anyField` and `sliceRank_cubeRoot` state exactly Theorem 30.1 (2):
  - `Real.rpow` with exponent `1/3`;
  - `crk` over `F̄` in the every-field forms;
  - no hidden or vacuous hypotheses.

  They are proved with only `propext`, `Classical.choice` and `Quot.sound`.
- The four points of special attention are all correct:
  - the `r_min` → `min(crk(res), r_Q)` replacement;
  - the pointwise residual inequality;
  - the shared-block identity;
  - (T1) and the base cases.
- `PaperIII/` is byte-identical to version 6 of the Paper III Lean record. The build matches the current sources.
- No blocking issue. The documents need small corrections, mainly items 1–4 of (d):
  - the scope of the Paper VI label and the "Not formalized" list;
  - the novelty sentence;
  - the garbled sentence at `:83-84`.

  Items 5–11 are cosmetic. When `logs/` is packaged, sanitize the paths and the machine name as in earlier
  packs.

## Re-verification

Scope:
- the 11 fixes of (d);
- the two changed Lean files;
- the second clean build;
- the public wording.

I read every changed text against the Lean statements, the note and the Paper VI source (Lemma 3.1). I built
nothing. I used `diff`, `sha256sum`, `grep` and a few lines of Python for comment stripping, counting and exact
rational checks. Line numbers below are those of the current files.

### Fixes

| Fix | Result |
|---|---|
| 1 | Applied (`FORMALIZATION.md:28`), accurate. Use Paper VI's `Δ_Q = (r − r_R) − r_min`, `p = dim Y`, and `crk(Q₁₂)` equal to the `crk` of `Q` restricted to `U`. Then the residual form, `ncrk(res) ≥ ncrk L − k` and the definition of `r_min` give `p ≥ 2 crk(Q₁₂) − Δ_Q`, as the row says. |
| 2 | Applied (`:117-119`), accurate. The second inequality `p + 2q ≥ 2 r_Q − Δ_Q`, the "in particular" clause and the `r_min`/`M` form are exactly the rest of Paper VI, Lemma 3.1 (1). Minor: "None of these is used in the proof of Theorem 30.1" is true of the Lean proof. The note's own proof does use the first inequality in its `r_min` form (Step 3, (E4) and (E5)). "None of these is needed in the Lean proof" would be exact. |
| 3 | Applied (`NOVELTY.md:8-9`), accurate. It is the suggested wording, and the claim about Paper IV is gone. |
| 4 | Applied (`:83-86`), with one notational slip. The structure is now right. In `step_contra` the two values are `min(c₄, r_Q)` and `c_QQ` (resp. `min(c₅, r_R)` and `c_R21`). Each satisfies the induction bound. Their sum is bounded by `c₄ + c_QQ + 2v₁ ≤ r_Q + q₁` (resp. `c₅ + c_R21 + 2u₁ ≤ r_R + p₁`). The slip: the bound is `(n_Q − r_Q) + g(m) ≤ 2m` (resp. `n_R − r_R`), i.e. it uses the note's `N_Q` (resp. `N_R`). `N` is not defined in the document. In the note `N = ncrk(L) − r`, and `N + g(m) ≤ 2m` for that `N` is not what is proved. Write `N_Q = n_Q − r_Q` (resp. `N_R = n_R − r_R`) in place of `N`. |
| 5 | Applied, accurate. `Main.lean` now names `polarize` (`:19`) and `cubeRoot_bound_fin` (`:22`). All 16 declarations of `PaperVIIIAxioms.lean` occur in `Main.lean`, so `FORMALIZATION.md:14` is true. The added phrases are correct. `shared_block` uses `polarize` (`TwoSided.lean:132`), whose statement is `R(B₀) Q(B) w + R(B) Q(B₀) w = 0` for `B₀, B ∈ L`. `cubeRoot_bound_fin` is stated for `X : Submodule K (Matrix (Fin p) (Fin q) K)`, and `cubeRoot_bound` follows from it through `realizes_mat`. |
| 6 | Applied (`:27`), accurate. `twoSided_setup` is existential in `ψ_Q`, `ψ_R`, `τ`, `σ`, and `B₀` does not occur in it. `exists_generic_lin2` gives one point where both families attain their commutative rank; this is Lemma 30.1 (1). |
| 7 | Applied (`:29`), accurate (`Core.lean:63-72`). (E3) is `n_Q + r_R ≤ r + p₁ + q₁`. The combinatorial inequalities behind (E4) and (E5) are `c₄ + c_QQ + 2v₁ ≤ r_Q + q₁` and `c₅ + c_R21 + 2u₁ ≤ r_R + p₁`. |
| 8 | Applied (`:30`), accurate. `step_contra` takes as hypotheses `129 ≤ r`, the induction hypothesis on `Rz`, and the twelve numbers with the conjuncts of `core_numbers`. |
| 9 | Applied (`:88-91`, `:108-110`), accurate. `s_bounds` gives `s ≥ 5.05` and `u ≤ 0.02941` for every `r ≥ 129`. I rechecked the constants with exact rationals: `0.1684³ + 0.6035³ = 0.224578 < 0.2246 < 0.2279425 = (1 − 3·0.02941)/4`. |
| 10 | Applied (`:8-9`), accurate. `ncrk_bc_eq` (`PaperIII/AnyField.lean:343`) is the equality for algebraic extensions. `ncrk_le_ncrk_bc` (`:227`) is the direction used by `cubeRoot_bound_anyField`. |
| 11 | Applied, accurate; "uncovered" no longer occurs. Details below. |

**Fix 11 in detail.**
- `Residual.lean:9-10` now says that, for a compression `(U, Y)` of `Q(L)`, `jS` parametrizes its covered rows
  `S = Y = im jS`, and `jD` parametrizes a complement `im jD` of `U`. This matches the statements:
  - `resMap` takes the quotient by `range jS`;
  - `ncrk_le_add_lncrk_resQ` assumes `Qlin B u ∈ range jY` for `u ∈ U` and `IsCompl U (range jC)`, and uses
    `resMap(·, jY, jC)`.

  So `im jS = Y` is the row side of the compression of `Q(L)`, i.e. its covered rows. `im jD` is a complement
  of its column side `U`, i.e. its covered columns.
- `Residual.lean:347-348` now reads "for a compression `(im jU, Y)` of `R(L)`". The orientation is right:
  `im jU ⊆ K^k` is the column side `U` of the compression. This is how `lcrk_resR_le` (`R(B)(im jU) ⊆ Y`) and
  its use at `Core.lean:123-126` read it.
  - Minor: `ncrk_le_add_lncrk_resR` (`:349-352`) itself has no compression hypothesis and no `Y`. It holds for
    every injective `jU`, as the module docstring (`:21`) says. The parenthetical describes the use, not a
    hypothesis.
- `:347` became two lines. So the `Residual.lean` line numbers above 347 cited in (a) and (b) are now one higher.
  For example, `ncrk_le_add_lncrk_resR` is at `:349-352` and the second `higher_id` call is at `:368`.

**Older wording still in the Lean docstrings** (optional). This wording was there at the first audit; the fixes
did not introduce it. Fixes 1 and 9 corrected two points in the documents, but the docstrings still carry them:
- the bare label "Paper VI, Lemma 3.1 (1)" for the residual form, at `Main.lean:10`,
  `ResidualBound.lean:6,15,58,112` and `Core.lean:10`. Each is followed by the exact inequalities, so nothing
  false is stated. Still, "first inequality, in residual form" would match `FORMALIZATION.md:28`;
- "(T1) at `r₀ = 129`", at `Main.lean:25-26` and `Analytic.lean:11-12,105`. The check holds for every
  `r ≥ 129` (`FORMALIZATION.md:108-110`).

A change to `ResidualBound.lean`, `Core.lean` or `Analytic.lean` would need another build, even if it only
touches comments.

### Check 2: the source changes are comments only

- `diff -r` between the sources of the first clean build and `src/`:
  - both trees have the same 50 files;
  - only `PaperVIII/Residual.lean` and `PaperVIII/Main.lean` differ;
  - the hunks are at `Residual.lean:9-10` and `:347`, and at `Main.lean:18` and `:21` (old numbering).
- All four hunks lie inside `/-! … -/` or `/-- … -/` blocks. I removed all comments from both versions of each
  file: nested block comments, docstrings and line comments. What remains is byte-identical to the version in
  the sources of the first clean build.
- The source hashes of the first and the second clean builds differ in exactly two entries:
  `./PaperVIII/Main.lean` and `./PaperVIII/Residual.lean`.
- The source hashes of the first clean build check OK on all 50 entries against its sources.

### Check 3: the second clean build

- `RESULTS.txt` has 49 `rc=0` lines, no other `rc=` line, and `ALLDONE`. The 49 lines are:
  - 38 `PaperIII` modules;
  - 9 `PaperVIII` modules;
  - the two axiom files.
- All 49 `.time` files show:
  - `Exit status: 0`;
  - `lean v4.35.0`;
  - the same options as the first clean build.
- The 47 module `.out` files are empty. The two non-empty ones are:
  - `AxiomsCheck_PaperIIIAxioms.out`: 161 lines;
  - `AxiomsCheck_PaperVIIIAxioms.out`: 16 lines.
- Every line of these two files is `depends on axioms:` with a subset of
  `[propext, Classical.choice, Quot.sound]`:
  - 172 lines have all three;
  - 5 `PaperIII` lines have `[propext, Quot.sound]`.

  No line contains `sorryAx`, `ofReduceBool` or `trustCompiler`. The 16 `PaperVIII` names are the 16
  `#print axioms` lines.
- Both axiom outputs are byte-identical to those of the first clean build.
- **Hashes.**
  - the sources match the source hashes of the second clean build on all 50 entries;
  - the entry set equals the file set of `src/` (49 `.lean` files and `DEPS.txt`);
  - the dependency list recorded with the second clean build is identical to `src/DEPS.txt`;

  So the second clean build compiled exactly the current `src/`.
- The packaging note of (c) still applies. The `RESULTS.txt` header names the build machine, and the `.time`
  files contain absolute paths.

### Check 4: public wording

I grepped `FORMALIZATION.md`, `NOVELTY.md`, `src/PaperVIII/*.lean` and
`src/AxiomsCheck/PaperVIIIAxioms.lean`. The result:
- neither of the two qualifiers banned by the public wording rules of (d);
- no absolute paths;
- no build-round, agent, session or other internal names;
- no infrastructure jargon.

"No named input" (`Main.lean:8`) is unchanged.

### Summary

- All 11 fixes are applied. Ten are accurate as written.
- Fix 4 has one notational slip: `N` stands for `N_Q` (resp. `N_R`) at `FORMALIZATION.md:86`. I recommend
  correcting it before publication.
- The other points above are optional:
  - the wording of fix 2 (`:119`);
  - the parenthetical of fix 11 (`Residual.lean:347`);
  - the older docstring wording.
- The Lean changes are comment-only.
- The second clean build:
  - is complete and sorry-free;
  - uses only the standard axioms;
  - matches the current sources.

Re-verification verdict: PASS

## Second re-verification (published numbering)

Scope:
- the switch of the documents and of the Lean docstrings and comments to the numbering of the published paper;
- the three fixes recommended by the first re-verification, and the rewritten docstrings;
- the comment-only changes to the Lean sources;
- the final clean build (`logs/full/`);
- `AUDIT_RESOLUTION.md`, the release description and the public wording.

I compared the work with:
- the published paper, read as LaTeX source and, for the printed numbers, as the text of its PDF;
- the note, Sections 1 and 2;
- the sources of the second clean build;
- the version-6 sources of the Paper III package.

I built nothing. I used `diff`, `sha256sum`, `grep`, `pdftotext` and a few lines of Python for comment
stripping, counting and a text comparison of the displays. Files are named as in the release
(`FORMALIZATION.md`, `NOVELTY.md`, `AUDIT_RESOLUTION.md`), and line numbers are those of the current files.
Here "the final clean build" is the build of the current sources, whose logs are in `logs/full/`.

### Check 1: numbering

**The published paper against the note.**
- Sections. The printed Sections 2 and 3 are "Simultaneous Two-Sided Canonical Form" (Lemma 2.1) and "Proof of
  Theorem 1.1". They are the note's Sections 1 and 2. Section 4 (Theorem 1.2) is the note's Section 3; no
  document cites it by number.
- Lemma 30.1 and Lemma 2.1 have the same hypotheses (`r ≥ 1`, `b₁, c₁ > r`, `r_Q, r_R ≥ 1`,
  `ε = r − r_Q − r_R`) and the same parts (1)–(3), with the same matrices and block sizes. Only the wording
  differs: the published version drops the parenthetical reason for `ε ≥ 0` and rephrases the boundary cases.
- Theorem 30.1 (2) and Theorem 1.1 (2) state the same bound `M(r), SR_F(T) ≤ 2r − (3/4) r^{1/3}` for every
  integer `r ≥ 1`, from the base bounds of Paper III, Theorem 1.2 (1)–(2). The published Theorem 1.1 (1)
  defines the commutative rank of the slice pencil explicitly as `max_{x ∈ F̄^{n₁}} rank M(x)`. This is
  `genRank (AlgebraicClosure F) T` in `sliceRank_cubeRoot`.
- Displays. I compared the LaTeX of (T1) and (E1)–(E5) with the numbered equations of Section 3:
  - (T1), (E1), (E2), (E3), (E4), (E5) are, in this order, the published displays (1), (3), (4), (5), (6), (7);
  - they agree symbol for symbol, except that in (5) the published text adds a thin space and writes ", so"
    for "⟹";
  - the PDF prints these numbers;
  - display (2) is the conclusion of Step 1 (`0 ≤ t < γ(r)`, `2r_Q ≤ r − t c r^α`, `2r_R ≤ r + t c r^α`),
    which the note did not label.
- The rest is unchanged as well:
  - Steps 1–3;
  - the choice `α = 1/3`, `c = 3/4`, `R₀ = 128` and the base values of `Δ(t)`;
  - the check at `r₀ = 129` (`u₀ < 0.0294`, `F₁₂₉(γ(129)) < 0.2244 < 0.2279 < β_R(129)`).

So the table at `AUDIT_RESOLUTION.md:52-59` is correct for every item used. The statements read by the audit
and by the first re-verification are those of the published paper, so their conclusions carry over.

**References in the documents and docstrings.** I listed every theorem, lemma, display, section and step
reference in `FORMALIZATION.md`, `NOVELTY.md`, `AUDIT_RESOLUTION.md`, the release description and the comments
and docstrings of `src/PaperVIII/*.lean`.
- Each points to the right published item:
  - Lemma 2.1 (1)–(3), Theorem 1.1 (1)–(2), Theorem 1.2, Sections 2 and 3, Steps 1–3;
  - display (1) for the threshold inequality (`final_T1`, `Analytic.lean:105`);
  - displays (3), (4) for the estimate of `E_bound` (`Analytic.lean:54`);
  - display (5) for the covering of `Q̃` and the lower bound on `u₁ + v₁`;
  - displays (6), (7) for the bounds on `g(v₁)` and `g(u₁)`, inside `Q̃` and `R̃` (`Core.lean:17,19,122,148`,
    `Analytic.lean:170,191`).
- Results of Paper III carry the prefix "Paper III":
  - Lemma 2.1 (`FORMALIZATION.md:11,96-97`, `AUDIT_RESOLUTION.md:36`);
  - Lemma 3.1 (`FORMALIZATION.md:13`) and Lemma 3.1 (2) (`:72`);
  - Theorem 1.2 (1)–(2) (`FORMALIZATION.md:14,79`, `CubeRoot.lean:9-10,41`).

  No unprefixed reference to a result of Paper III remains. This also matters for Theorem 1.2, which both
  papers have.
- "Paper VI, Lemma 3.1 (1)" is the lemma that the published Step 3 cites from Paper VI. The lemmas of
  Paper III and Paper VI have the same numbers as in the note.
- No pre-publication label remains, apart from the brackets and the correspondence table of
  `AUDIT_RESOLUTION.md`. The Lean names `hE3`, `hE4`, `hE5`, `E_bound` and `final_T1` keep the old labels; their
  docstrings and the documents give the published numbers.

Minor points (text only; none affects a statement):
1. `FORMALIZATION.md:107`: "the same two properties used in Step 2". The second property, Paper VI's
   inequality, is used in Step 3, in the note as in the published proof. Suggested wording: "used in Steps 2
   and 3".
2. `FORMALIZATION.md:32-33`: display (5) is split between the two rows. `core_numbers` gives its covering
   inequality `n_Q + r_R ≤ r + p₁ + q₁`, and `step_contra` derives `u₁ + v₁ > β_R r` (proof note 5, `:91`). The
   `step_contra` row does not list (5). Optional: "the covering inequality behind display (5)" in the first
   row, and (5) in the second.
3. `FORMALIZATION.md:84`: the bound of Step 1 is now display (2) and could be cited. Optional.
4. `FORMALIZATION.md:41-53` (proof note 1): "the paper" there means Paper VI (and, for the quotient by
   `im R₁`, the Paper IV argument behind it), while `:5-6` now says that numbers refer to Paper VIII. The
   heading at `:38` keeps the bare label of Paper VI, Lemma 3.1 (1). Optional: write "Paper VI", and use the
   qualified label of `:31`.
5. "Paper III, Sections 2–4" (`FORMALIZATION.md:9`, `NOVELTY.md:11`, `Main.lean:10`): the Paper III record
   describes its own scope as Sections 3–4 (part), with parts of Sections 2 and 5. Optional.
6. `NOVELTY.md:7`: "Lemma 2.1" could read "Lemma 2.1 (1)–(2)", as in `FORMALIZATION.md:30`. Optional.
7. `Analytic.lean:156-239`: the comments "Step 1" to "Step 6" number the steps of the Lean proof, not the
   paper's Steps 1–3. For example, "Step 2: (6)" is a bound that the paper derives in its Step 3. Optional, for
   a later source revision, since it needs a new build.

### Check 2: the three fixes of the first re-verification

| Fix | Result |
|---|---|
| `N_Q`, `N_R` in proof note 5 | Applied (`FORMALIZATION.md:86-90`), accurate. In `step_contra` both values `m = min(c₄, r_Q)` and `m = c_QQ` satisfy `(n_Q − r_Q) + g(m) ≤ 2m` (`Analytic.lean:177-184`); for `c₄ > r_Q` this follows from `n_Q + g(r_Q) ≤ 2r_Q`. The natural subtraction is exact, since `r_Q ≤ n_Q` (`:174`). The sum is bounded by `min(c₄, r_Q) + c_QQ + 2v₁ ≤ r_Q + q₁` (`:185`). The same holds for `R`, with `c₅`, `c_R21`, `u₁` and `p₁` (`:198-206`). The published Step 2 defines `N_Q := ncrk(Q) − r_Q` and `N_R := ncrk(R) − r_R`, so the notation is the paper's. |
| "needed in the Lean proof" | Applied (`FORMALIZATION.md:122-123`), accurate. |
| Docstring of `ncrk_le_add_lncrk_resR` | Applied (`Residual.lean:347-348`), accurate. The theorem (`:349-352`) assumes only the normal form (`diag(I_k, 0) ∈ L`, `crk L = k`) and an injective `jU`; it has no compression hypothesis. Its only use (`Core.lean:126`) has `range jU = U₁` and `R(B)(range jU) ⊆ Y` for `B ∈ ψ_Q(L)` (`hRU`, `:123-124`). That is a compression `(U, Y)` of `R` with `U = im jU`, as the docstring says. |

The older docstring wording is also gone:
- "(T1) at `r₀ = 129`" now reads "(1)", "uniformly for `r ≥ 129`" (`Main.lean:27-28`, `Analytic.lean:12,105`);
- the bare Paper VI label now names the first inequality (`Main.lean:12`, `Core.lean:10`,
  `ResidualBound.lean:6,15,58,112`). The title line `ResidualBound.lean:6` has no "residual form", and `:58`,
  `:112` say "residual form". Nothing false is stated.

### Check 3: the source changes are comments only

- `diff -r` between the sources of the second clean build and `src/`:
  - both trees have the same 50 files;
  - eight files differ: `Analytic`, `Core`, `CoreLemmas`, `CubeRoot`, `Main`, `Residual`, `ResidualBound` and
    `TwoSided` under `PaperVIII/`;
  - `PointedNF.lean` and all files outside `PaperVIII/` are unchanged.
- Every hunk lies in a `/-! … -/` or `/-- … -/` block or in a `--` comment. I removed all comments from both
  versions of each of the eight files: nested block comments, docstrings and line comments. What remains is
  byte-identical to the version in the sources of the second clean build, and also to the version in the
  sources of the first clean build.
- `Main.lean` gained two lines (the sentence on the numbering and a blank line). No other file changed its
  number of lines.
- The `SOURCES.sha256` of the second clean build and that of the final clean build differ in exactly these
  eight entries. The former checks OK on all 50 entries against the sources of the second clean build.
- `src/PaperIII/` (38 files) is identical to the version-6 sources of the Paper III package (`diff -r` is
  empty), and `src/AxiomsCheck/PaperIIIAxioms.lean` is byte-identical to the copy there. Both also agree with
  the source archive of version 6. `src/DEPS.txt` minus its `PaperVIII` lines equals the dependency list of
  version 6.

### Check 4: the final clean build (`logs/full/`)

- `RESULTS.txt` has a start line, 49 `rc=0` lines, no other `rc=` line, and `ALLDONE`. The 49 lines are:
  - 38 `PaperIII` modules;
  - 9 `PaperVIII` modules;
  - the two axiom files.

  Every module started after the modules it depends on (by `DEPS.txt`) had finished.
- All 49 `.time` files show `Exit status: 0`, `lean v4.35.0` and the options
  `-DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false --threads=1`.
- The 47 module `.out` files are empty. The two non-empty ones are:
  - `AxiomsCheck_PaperIIIAxioms.out`: 161 lines;
  - `AxiomsCheck_PaperVIIIAxioms.out`: 16 lines.
- Every line of these two files is `depends on axioms:` with a subset of
  `[propext, Classical.choice, Quot.sound]`:
  - 172 lines have all three;
  - 5 `PaperIII` lines have `[propext, Quot.sound]`.

  No line contains `sorryAx`, `ofReduceBool` or `trustCompiler`. The names are, in order, those of the 161 and
  16 `#print axioms` lines. Both outputs are byte-identical to those of the second clean build.
- **Hashes.**
  - `sha256sum -c` of the build's `SOURCES.sha256`, run in `src/`, gives OK on all 50 entries;
  - the entry set equals the file set of `src/` (49 `.lean` files and `DEPS.txt`);
  - the source hashes recorded when the sources were copied for the build are the same 50 entries;
  - the build's `DEPS.txt` is identical to `src/DEPS.txt`, and its lines match the imports of all 49 files.

  So the final clean build compiled exactly the current `src/`.
- The packaging note of (c) applies here too. I replayed on a copy the sanitizing of the logs described in
  `AUDIT_RESOLUTION.md:45-46`. It gives `lean` for the compiler, relative output paths and
  `host build-machine`, and leaves no absolute path.

### Check 5: `AUDIT_RESOLUTION.md`

Two statements need a correction (marked below); the others are accurate.
- Items 1–11 agree with the current files: `FORMALIZATION.md:31`, `:121-123`, `:86-90`, `:30`, `:32`, `:33`,
  `:92-95`, `:112-114` and `:11-12`; `NOVELTY.md:8-9`; `Main.lean`; `Residual.lean:9-10,347-348`. The
  parenthetical of item 2 is right: the published Step 3 uses Paper VI's inequality with `r_min`.
- `:5-7`. The note on references that it cites is added at the head of the public copy of this audit. The
  brackets are given for the displays and for "30.1 (3)", but not for Lemma 2.1 and Theorem 1.1 elsewhere
  (items 2 and 6). Optional: "with the audit's labels of the displays in brackets; the full correspondence is
  in the table below".
- `:43-45` (correction). The quoted wording "first inequality of Paper VI, Lemma 3.1 (1), in residual form"
  occurs at `Main.lean:12`, `Core.lean:10` and `ResidualBound.lean:15`. `ResidualBound.lean:6` reads "first
  inequality of Paper VI, Lemma 3.1 (1)", and `:58`, `:112` read "…, residual form". Suggested wording: "now
  names the first inequality of Paper VI, Lemma 3.1 (1), and its residual form".
- `:45-46` (the logs): accurate (Check 4).
- `:61` (correction). The paper is cited by its title, Zenodo DOI and aiXiv number in `FORMALIZATION.md:3-5`
  and in the release description. `NOVELTY.md:7` and `Main.lean:8` give only the Zenodo DOI. Suggested fix:
  name the two documents, or add the title to `NOVELTY.md`.
- `:62-63`: accurate (Check 1). Optional: add that `final_T1` refers to display (1) and `E_bound` to
  displays (3), (4).
- `:67-70`: accurate (Checks 3 and 4). The last clause refers to this section.

### Check 6: the release description

- **Claims.** Each agrees with the Lean statements:
  - `cubeRoot_bound_anyField` has `r = crk (bc (AlgebraicClosure F) L)` and no hypothesis on `F`;
  - `cubeRoot_bound` has `[Infinite K]` (`CubeRoot.lean:39`) and `r = crk X`;
  - `sliceRank_cubeRoot` has `r = genRank (AlgebraicClosure F) T`;
  - the power is `Real.rpow` with exponent `1/3`, and the bounds hold at `r = 0`;
  - the three final theorems have only type-class hypotheses, so "with no named input" is right.

  Lemma 2.1 (1)–(2), the residual form in both orientations, `core_numbers` and `step_contra` are described
  as in `FORMALIZATION.md`. Minor: the common point `B₀` comes from `exists_generic_lin2` of the Paper III part
  and the normal forms from `exists_normal_form_at` (`PointedNF.lean`), while `:39` cites only `TwoSided.lean`;
  `FORMALIZATION.md:30` has the details.
- **Counts.**
  - `PaperVIII`: 9 modules, 1,702 lines (1,700 in the second clean build, plus the two comment lines of
    `Main.lean`);
  - `PaperIII`: 38 modules, 10,764 lines;
  - the axiom files: 163 and 18 lines;
  - in total 12,647 lines;
  - 16 and 161 `#print axioms` lines.

  The sources import only Mathlib, `PaperIII` and `PaperVIII`. They contain no `sorry`, no `axiom`
  declaration, no `native_decide` and no `set_option`.
- **"Not formalized"** (`:48-54`) agrees with `FORMALIZATION.md:116-123`. "In particular" covers the items it
  leaves out (the constant `c(α)` and the uniqueness of `α₁*`).
- **DOIs and titles.**
  - The title and author of Paper VIII are those of the published source. Zenodo `10.5281/zenodo.25503975`
    and aiXiv `2612.08232v1` are those of its publication record.
  - Paper III (title and `10.5281/zenodo.25458155`), Paper IV (`10.5281/zenodo.25468760`) and Paper VI
    (`10.5281/zenodo.25489400`) agree with the bibliography of the published paper.
  - Version 6 of the Paper III record is `10.5281/zenodo.25500860`.
  - Optional: `FORMALIZATION.md:120` names Paper VII, which the release description does not identify. It is
    `10.5281/zenodo.25496967` in the same bibliography.
- **Build.** The options agree with the `.time` files. The logs record neither the Mathlib commit nor whether
  the output directory was empty at the start. They do show that all 49 modules were compiled in this build,
  in dependency order.

### Check 7: public wording

I grepped the four documents, `src/PaperVIII/*.lean` and `src/AxiomsCheck/PaperVIIIAxioms.lean`. The result:
- neither of the two qualifiers banned by the public wording rules of (d);
- no absolute paths;
- no generic, unnamed reference to AI developers; the acknowledgement in the release description is the
  standard one of the earlier records;
- no build-round, agent, session or other internal names;
- no infrastructure jargon.

The file name of the note does not occur.

### Summary

- Every theorem, lemma, display, section and step reference points to the right item of the published paper.
  The correspondence table is correct, and the statements it maps agree with those the audit read.
- The three fixes of the first re-verification are applied and accurate.
- The Lean changes are comment-only. The final clean build:
  - is complete and sorry-free;
  - uses only the standard axioms, with the same axiom output as before;
  - matches the current sources.
- Before publication, I recommend two text corrections in `AUDIT_RESOLUTION.md` (`:43-45`, `:61`) and one in
  `FORMALIZATION.md` (`:107`). None needs a new build. The other points above are optional.

Second re-verification verdict: PASS


---

# Part 2: version 2, first stage

# Audit of version 2: Paper VIII, Theorem 1.2 (1) and Theorem 1.1 (1)

Scope:
- the six new modules `src/PaperVIII/{StepGen,StepLink,TCap,Thr38,Coupled,Exponents}.lean`;
- the changed files `src/PaperVIII/Main.lean`, `src/AxiomsCheck/PaperVIIIAxioms.lean` and `src/DEPS.txt`;
- the 100 included modules of the Paper VII Lean record, version 1;
- the unchanged parts (`src/PaperIII/`, `src/AxiomsCheck/PaperIIIAxioms.lean`, the nine version-1 `PaperVIII`
  modules);
- the first clean build of this version;
- the documents `FORMALIZATION.md`, `NOVELTY.md` and the release description (draft).

Sources and method:
- Paper VIII, read as text (`main.tex`), with the printed numbering taken from `pdftotext` of `main.pdf`. The
  displays are: (1) the threshold of Theorem 1.1; (2) the Step 1 bounds on `t`; (3), (4) the bounds on `Δ_{R'}`,
  `Δ_{Q_R}`; (5) `(u₁ + v₁)/r > β_R`; (6), (7) the bounds on `g(v₁)`, `g(u₁)`; (8) the four auxiliary
  conditions; (9) the threshold of Theorem 1.2 (1); (10) `t < t_cap(r)`; (11), (12) belong to part (2).
- The Paper VII Lean record (its description, audits and `SHA256SUMS`), read as text.
- The version-1 sources and the version-1 audit.
- I built nothing and ran no Lean. I re-derived every mathematical step below by hand. I checked every numeric
  bound with exact rational arithmetic (Python `fractions`) and the real values with 50-digit `decimal`
  arithmetic. For the fact that the Lean steps compile I rely on the clean build.

---

## (a) Statements: PASS with nits

### The final bounds (`src/PaperVIII/Coupled.lean`, `src/PaperVIII/Exponents.lean`)

| Lean | Statement (with `r = crk`) | Inputs |
|---|---|---|
| `coupled38` (`Coupled.lean:297-299`) | `ncrk X + (2/3) r^{3/8} ≤ 2r`, every `X` over an infinite field `K` | `hB : PaperVI.H17Base' K` |
| `coupled38_anyField` (`:333-336`) | `ncrk_F(L) + (2/3) r^{3/8} ≤ 2r`, `r = crk(bc F̄ L)` | `PaperVI.H17Base' F̄` |
| `sliceRank38` (`:343-346`) | `SR_F(T) + (2/3) r^{3/8} ≤ 2r`, `r = genRank F̄ T` | `PaperVI.H17Base' F̄` |
| `coupled38_half` (`:229-231`), `coupled38_half_anyField` (`:312-315`), `sliceRank38_half` (`:322-325`) | the same three with `1/2` in place of `2/3` | none |
| `thm11_1` (`Exponents.lean:66-68`), `thm11_1_anyField` (`:72-75`), `thm11_1_sliceRank` (`:82-85`) | for `α₁ > 0` with `f1 α₁ = 1` and `0 < α < α₁`: the same three with `(1/2) r^α` | none |

- The exponents are `Real.rpow` (`(3 / 8 : ℝ)`, a real variable `α`). At `r = 0` each statement reads
  `ncrk ≤ 0` (resp. `SR ≤ 0`), which is true, so "every `r ≥ 0`" extends the paper's "every `r ≥ 1`" faithfully.
- The every-field forms take `crk` over `F̄` (`bc (AlgebraicClosure F) L`) and the slice-rank forms take
  `genRank (AlgebraicClosure F) T`, as the paper's `crk(L)` and `r := max_{x ∈ F̄^{n₁}} rank M(x)` require.
  The other hypotheses are type classes (`Infinite K`, `Fintype`, `DecidableEq`).
- So `coupled38` and its two forms state exactly the explicit bound of Theorem 1.2 (1), given the named
  hypothesis. The `_half` forms state the same with the constant `1/2` and no named input.

### `f1` and Theorem 1.1 (1)

- `f1` (`Exponents.lean:24-26`) is the paper's `f₁` verbatim: `((1 − x)/x)^{1/α} + ((2 − x − x²)/x²)^{1/α}` with
  `x = 2^{−α}`. For `α > 0` both bases are positive (`y − 1` and `(2y + 1)(y − 1)` with `y = 2^α > 1`), so
  `Real.rpow` has its usual meaning there.
- Numerically, the positive root of `f₁ = 1` is `α₁* = 0.35436611831…` (bisection at 50 digits), matching the
  paper's `0.354366`; `f₁(1/3) ≈ 0.7833`, `f₁(0.35) ≈ 0.9536`, `f₁(3/8) ≈ 1.2272`.
- `thm11_1` covers Theorem 1.1 (1): for every positive root `α₁` (so for the paper's `α₁*`) and every
  `0 < α < α₁`, the bound holds with the explicit constant `c(α) = 1/2 ∈ (0, 1]`, for spaces over an infinite
  field, over every field with `crk` over `F̄`, and for slice rank. The content is carried by `defect_le38`
  (`Exponents.lean:49-51`, every `0 < α ≤ 3/8`) and `lt_38_of_f1_le_one` (`:29`, every positive `α` with
  `f₁(α) ≤ 1` is `< 3/8`). Since the paper's range is `(0, α₁*)` with `α₁* < 3/8`, `defect_le38` alone already
  contains the paper's statement.

### The intermediate statements

- `step_gen` (`StepGen.lean:54-69`): for `0 < c`, `0 < α`, `r ≥ 1`, `c r^α = u r`, `u < 1/6`, an abstract
  predicate with the induction hypothesis `n + c a^α ≤ 2a` for `a < r`, the numbers of `core_numbers` (the
  hypothesis list matches the conclusion of `core_numbers`, `Core.lean:65-72`, term by term) and
  `2r < ncrk L + c r^α`, it concludes `T < γW`, `0 < A − T/W` and
  `β_R < (A − T/W)^{1/α} + (B + T/W)^{1/α}` with `W = ur`, `T = max(0, 2r_R − r)`, `γ = 1 − ((1 − u)/2)^α`,
  `A = 1 − ((1 − 2u)/4)^α`, `B = 1 − ((1 − 3u)/4)^α`, `β_R = (1 − 3u)/4`. These are the paper's `t < γ(r)` of
  (2), `A(r) − t > 0` and the unnumbered display after (7).
- `tcap_bound` (`TCap.lean:23-41`): the hypotheses of `PaperVII.poly_contra` without its fourth threshold; the
  conclusion `5T + 6φ < (4 + γ − 5β^α − (β − u)^α)(ur)` with `β = 1/4 − (3/4)u = β_R`, `φ = max(0, r/2 − r_R)`.
  Dropping `6φ ≥ 0` and dividing by `W` gives (10), `t < t_cap(r)`, so the Lean form is slightly stronger.
- `Thr2A` (`Thr38.lean:25-32`) and `thr38` (`:99`): see below. `u_le_38` (`:166-167`): `0 < c ≤ 2/3`,
  `r > 1024`, `c r^{3/8} = ur` give `0 < u ≤ 0.00877`.
- `coupled_bound` (`Coupled.lean:203-209`): for `0 < α < 1`, `0 < c ≤ 1`, a base range
  (`1 ≤ crk ≤ R₀` on `Fin p × Fin q` spaces) and `Thr2A α u` for every `r > R₀` with `c r^α = ur`, it gives
  `ncrk X + c r^α ≤ 2r` for every space over an infinite field. The hypotheses are satisfiable: both
  `coupled38` and `coupled38_half` discharge them.

**Is `Thr2A` what (8)/(9) require, in the form the proof uses?** Yes.
- Its first three conjuncts are the first three conditions of (8), `u < 1/8`, `β_R − u − (3/2)η ≥ 0` and
  `2(β_R − η/2)^α > 1` with `η = γ^{1/α}` (the paper's `β₀ = β_R`, `η₁`), taken at the current `u = u(r)`. The
  second is non-strict, which only weakens the hypothesis.
- The fourth conjunct is (9) in the form the contradiction needs: `F(t) = (A − t)^{1/α} + (B + t)^{1/α} ≤ β_R`
  for every `t ≥ 0` with `t < γ` (from (2)), `5t < 4 + γ − h₀` (from (10)) and `0 < A − t` (from (6)). The
  paper obtains exactly this at each `r > R₀` from (9) at `r₀`, the monotonicity of `F_{r₀}` on
  `[0, t_eff(r₀)]` and `u(r) ≤ u₀`. The fourth condition of (8), `0 < t_eff < A`, is replaced by the hypothesis
  `0 < A − t`, which `step_gen` supplies.
- `coupled_step` uses precisely these four conjuncts (`Coupled.lean:52,119,158`).

**Is the named hypothesis only an argument?** Yes.
- `PaperVI.H17Base' K` (`src/PaperVI/Exact1213.lean:63-66`) is a `Prop`-valued `def`: for every space over `K`,
  `crk = 5, 8, 10, 14, 16, 17` imply `ncrk ≤ 7, 13, 16, 24, 28, 29`. It is not an axiom, a class or an instance.
- It is an explicit argument of `coupled38`, `coupled38_anyField`, `sliceRank38` and `base38_defect`, and is used
  only in `base38_defect` (`Coupled.lean:261`), through `PaperVII.logBound`, whose `LogBound K`
  (`src/PaperVII/Statements.lean:214-216`) is `ncrk L + ⌊log₂ crk L⌋ ≤ 2 crk L` for `crk L ≥ 16`.
- The proof chains of `coupled38_half` and `thm11_1` (`coupled_bound`, `coupled_step`, `core_normalized_link`,
  `tcap_bound`, `core_numbers`, `step_gen`, `cubeRoot_bound`, `half38_le`, `u_le_38`, `thr38`) do not mention it.
  The axiom check prints only `propext`, `Classical.choice` and `Quot.sound` for all of them.

**Are the transfer lemmas legitimate?** Yes.
- `crk_eq_tr` and `ncrk_eq_tr` (`Coupled.lean:32-36`) are `rfl`. The two definitions are textually identical:
  `crk` is the `sSup` of the ranks of the elements, `IsCompression` is `A(U) ⊆ Y` for all `A ∈ L`, and `ncrk` is
  the `sInf` of `dim Y + codim U` (`src/PaperIII/Defs.lean:28-38` and `src/TensorRanksII/NcrkDefs.lean:35-49`).
- The block maps also agree: `blkQ` is `toBlocks₁₂` and `blkR` is `toBlocks₂₁` in both
  (`src/PaperIII/Lemma41.lean:49-58`, `src/TensorRanksII/NcrkRec.lean:67-77`). This is why `hQR` can be passed
  to `core_normalized_link` and why `hrR'.trans hrR.symm` (`Coupled.lean:138`) type-checks.
- The conversion `hIH7` (`Coupled.lean:56-60`) from Paper VII's `Realized` (equalities) to the induction
  hypothesis on `Realizes` (`n ≤ ncrk`) is correct.

### Findings

1. **The existence of a positive root of `f₁ = 1` is not formalized** (`src/PaperVIII/Exponents.lean:66`).
   `thm11_1` quantifies over the roots. On its own it says nothing unless a root exists, and the Lean does not
   prove that one does. Mathematically this is harmless: the paper proves that `α₁*` exists, and `defect_le38`
   is non-vacuous and covers `(0, 3/8] ⊃ (0, α₁*)`. Suggested fix: add a lemma
   `∃ α₁, 0 < α₁ ∧ f1 α₁ = 1`. It follows from the intermediate value theorem on `[3/10, 3/8]` (`f₁(3/10) ≈ 0.483`,
   `f₁(3/8) ≈ 1.227`, `f1` continuous there). Otherwise, say in the documents that existence is not formalized
   (see (e), finding 2).
2. **Observation (optional): two conjuncts of the named hypothesis are proved in this package.** `M(5) ≤ 7` and
   `M(8) ≤ 13` are `ncrkBound_five_final` and `ncrkBound_eight_final` of the included Paper III part
   (`src/PaperIII/FinalForms.lean:33,36`), over every infinite field. With the transfer lemmas, `coupled38`
   in effect assumes only `M(10) ≤ 16`, `M(14) ≤ 24`, `M(16) ≤ 28` and `M(17) ≤ 29`. Suggested fix (optional):
   say so in `FORMALIZATION.md:45` and the release description, lines 37–39. Alternatively, give `coupled38` the
   four remaining base cases as its hypothesis and derive `H17Base'` from them.
3. **Informational: no fix needed.** The second conjunct of `Thr2A` is non-strict (`Thr38.lean:26`), where (8)
   has `> 0`; this weakens the hypothesis. The fourth conjunct is the per-`r` form of (9) described above.
   `FORMALIZATION.md`, Differences, item 5, documents the change.

---

## (b) Proofs: PASS

### `step_gen` (displays (2)–(7) for general `α`)

Write `W = c r^α = ur > 0`, so `u > 0`, `6W < r` and `g(r) = W`. From `2r < n_L + W`, `n_L ≤ r + n_Q` and
`n_L ≤ r + n_R`: `n_Q, n_R > r − W`.
- **Step 1, (2).** `n_Q + g(r_Q) ≤ 2r_Q` (induction hypothesis; `r_Q < r`) and `n_Q > r − W = 2·((1 − u)/2)·r`.
  So `E_bound_gen` gives `n_Q + yW < 2r_Q` with `y = ((1 − u)/2)^α`. Since `r_R ≤ r − r_Q`:
  `2r_R − r ≤ r − 2r_Q < r − n_Q − yW < (1 − y)W`, and `(1 − y)W > 0`. Hence `T < γW`. Also `2r_R ≤ r + T` and
  `2r_Q ≤ r − T`; the latter holds because `r − 2r_Q ≥ 0` and `r − 2r_Q ≥ 2r_R − r`. `r_Q ≥ 1` follows from
  `2r_Q ≥ n_Q > 0`, and then `r_R < r`.
- **(6).** `N_Q = n_Q − r_Q > r − W − r/2 = 2β_Q r` with `β_Q = (1 − 2u)/4` (using `2r_Q ≤ r`). Both values `m`
  satisfy `N_Q + g(m) ≤ 2m`: these are `crk(Q_Q)`, and `min(c₄, r_Q)`, where the case `c₄ > r_Q` uses
  `n_Q + g(r_Q) ≤ 2r_Q`. So `N_Q + x_Q W < 2m` with `x_Q = β_Q^α`. Summing, and using
  `c₄ + c_QQ + 2v₁ ≤ r_Q + q₁` and `q₁ + g(v₁) ≤ 2v₁`:
  `g(v₁) ≤ 2v₁ − q₁ < 2r_Q − n_Q − x_Q W < 2r_Q − r + (1 − x_Q)W ≤ (A − t)W`. This is (3) and (6).
- **(7).** `N_R > r − W − (r + T)/2 > r/2 − (3/2)W = 2β_R r` (using `T < (1 − y)W ≤ W`). The same computation
  gives `g(u₁) < 2r_R − r + (1 − x_R)W ≤ (B + t)W`. This is (4) and (7).
- **(5).** `p₁ + q₁ ≥ n_Q + r_R − r > r_R − W`, `2(u₁ + v₁) ≥ p₁ + q₁` and `2r_R ≥ n_R > r − W`, so
  `u₁ + v₁ > r/4 − (3/4)W = β_R r`.
- **Powers `1/α`.** `0 ≤ g(v₁) < (A − t)W` gives `A − t > 0`, and `B + t > 0`. `lt_of_gpow_lt`
  (`c a^α < D c r^α ⇒ a < D^{1/α} r`, valid for `a, r ≥ 0`, `D > 0`) gives `v₁ < (A − t)^{1/α} r` and
  `u₁ < (B + t)^{1/α} r`. Adding these and comparing with (5) gives the conclusion.

This is the paper's argument with `α`-th powers in place of cube roots. It agrees with the version-1
`step_contra`, which the version-1 audit checked.

### The imbalance cap (`tcap_bound`)

The two added facts hold by cases. If `2r_R ≤ r`, then `T = 0`, `φ = r/2 − r_R` and `r_Q ≤ r_R`. If
`2r_R ≥ r`, then `φ = 0`, `T = 2r_R − r` and `r_Q ≤ r − r_R`. In both cases `r_R = r/2 + T/2 − φ` and
`r_Q ≤ r/2 − φ − T/2`.

I re-derived the final `linarith` step as an explicit nonnegative combination. Put `δ₁ = 2c₁₂ − p ≥ g(c₁₂) = θ^α W`,
`g_q = 2k − q*` and `Δ' = r − r_R − r_min − δ₁`.
1. From `0 < k + p_c + n_B − q*`, with `n_B ≤ 2·arg − g(arg)`, `p_c ≤ 2c₁₂' − g(c₁₂')`,
   `c₁₂' + c₂₁' ≤ σ` (×2), the lifted inequality (×2), `a + b ≤ 2(k − r_QQ) − g(k − r_QQ)` (×2) and
   `q* − k ≤ 2r_QQ − g(r_QQ)` (×3):
   `0 < 4g_q + 2Δ' − 3g(r_QQ) − 2g(k − r_QQ) − g(c₁₂') − g(arg)`. This is the paper's four-line chain;
   `σ ≤ r_QQ` is not needed.
2. `g_q ≤ 2r_Q − N − δ₁ < W − T − 2φ − δ₁`, from `c₁₂ + k ≤ r_Q`, `N ≤ p + q*`, `N > r − W` and
   `r_Q ≤ r/2 − φ − T/2`. And `Δ' < (γW − T)/2 + φ − δ₁`, from `2r_min > r − γW` and
   `r_R = r/2 + T/2 − φ`. These are the paper's bounds on `g_{q*}` and `Δ'`.
3. Hence `0 < (4 + γ)W − 5T − 6φ − 6δ₁ − 3g(r_QQ) − 2g(k − r_QQ) − g(c₁₂') − g(arg)`.
4. Then `g(r_QQ), g(k − r_QQ) ≥ (β − θ/2)^α W`, `g(c₁₂') + g(arg) ≥ g(c₁₂' + arg) ≥ (β − u − θ/2)^α W` and
   `6δ₁ ≥ 6θ^α W`. Finally `5β^α + (β − u)^α ≤ 5(β − θ/2)^α + (β − u − θ/2)^α + 6θ^α`, by subadditivity of
   `s ↦ s^α` and `(θ/2)^α ≤ θ^α`. This is `h(θ) ≥ h₀`.
5. Result: `5T + 6φ < (4 + γ − h₀)W`.

The multipliers, by the names of the facts in `TCap.lean`, are:
- `hD'`, `hnB`, `hpc`, `hG3`, `hsub`, `hmin1`, `hs2`: 1;
- `hF'`, `hlift'`, `hB1`, `hrRT`, `hG2`: 2;
- `hA1`, `hG1`: 3;
- `hQ'`, `hN`: 4;
- `hs1`: 5;
- `hp`, `hGc12`, `hs3`: 6;
- `hck'`, `hrQT`: 8.

Together with the negated goal they sum to `0 < 0`, and every one of these facts is in context at the final
`linarith` (`TCap.lean:216`).

This matches Section 4, part (1) of the paper:
`0 < k + p_c + M(arg) − q* ≤ 4g_{q*} − 3g(r_QQ) − 2g(k − r_QQ) + 2Δ' − g(c'₁₂) − g(arg) < (4 + γ − 5t − h(θ)) c r^α − 6φ`.
The only difference is that `h(θ) ≥ h(0) = h₀` comes from subadditivity rather than from `h' > 0`. So the
second and third conditions of (8) are used only inside Paper VII's chain: for `k < q*`, for `b < k`, and for
the nonnegativity of `β − θ/2` and `β − u − θ/2`. Display (10) follows.

### The induction (`coupled_step`, `coupled_bound`)

- **The same normal form.** `core_normalized_link` and `core_numbers` are applied to the same `L`
  (`Coupled.lean:101-102,136-137`). The `r_R` of the Paper VII data and that of `core_numbers` are both
  `crk (L.map blkR)` (`hRR`, `:138`). So `T = max(0, 2r_R − r)` and `t = T/W` are the same numbers in
  `tcap_bound` and `step_gen`.
- **`N` and `r_min`.** `N = ncrk L − r ≥ 1`. `r_min` is the least `m` with `N ≤ 2m − c m^α`. It has the two
  properties Paper VII's chain uses:
  - `N ≤ 2r_min − g(r_min)`;
  - every space with `ncrk ≥ N` has `crk ≥ r_min`: by the induction hypothesis if `crk < r`, and otherwise by
    `r_min ≤ N ≤ r` (from `g(N) ≤ N` and `ncrk L ≤ 2r`).
- **The data of Proposition 2.2.** The translation (`:121-134`) is correct:
  - the bounds on `a + b` and on `n_B` use the induction hypothesis at `c_R ≤ k − r_QQ` and
    `c_B ≤ (k − b) + σ + c₂₁' − r_QQ`, then `F_mono` (monotonicity of `t ↦ 2t − c t^α`, which needs
    `0 < α ≤ 1` and `0 ≤ c ≤ 1`; hence the hypothesis `c ≤ 1`);
  - `q_c ≤ 2c₂₁'` drops `g ≥ 0`;
  - every index fed to the induction hypothesis is `< r`, via `1 ≤ r_Q`, `r_Q + r_R ≤ r` and
    `c₁₂' + c₂₁' ≤ b`.
- **The contradiction.** `t < γ` and `0 < A − t` come from `step_gen`, and `5t < 4 + γ − h₀` from `tcap_bound`
  with `φ ≥ 0`. The fourth conjunct of `Thr2A` then gives `F(t) ≤ β_R`, against `β_R < F(t)`.
- **`coupled_bound_fin`.** Strong induction on `crk`:
  - `crk = 0` gives `ncrk = 0`, and `0^α = 0`;
  - `crk ≤ R₀` is the base range;
  - otherwise it takes a normal form (`exists_normal_form`), transposes if `crk Q > crk R`, and applies
    `coupled_step`.

  `coupled_bound` transfers the result to arbitrary finite index types via `realizes_mat`.

### The thresholds at `α = 3/8` (`thr38`), checked exactly

| Bound | Exact check |
|---|---|
| `(1 − u)/2 ≥ 0.495615`, `β_R ≥ 0.2434225`, `β_R − u ≥ 0.2346525`, `(1 − 2u)/4 ≥ 0.245615` | equalities at `u = 0.00877` |
| `0.7685⁸ ≤ 0.495615³` (so `γ ≤ 0.2315`) | `0.1216609 ≤ 0.1217400` |
| `0.2315⁸ ≤ 0.0203³` (so `η = γ^{8/3} ≤ 0.0203`) | `8.2491·10⁻⁶ ≤ 8.3654·10⁻⁶` |
| `0.5886⁸ ≤ 0.2434225³` (`β_R^{3/8}`, also `((1 − 3u)/4)^{3/8}`) | `0.0144066 ≤ 0.0144239` |
| `0.5806⁸ ≤ 0.2346525³` (`(β_R − u)^{3/8}`) | `0.0129127 ≤ 0.0129204` |
| `0.5906⁸ ≤ 0.245615³` (`((1 − 2u)/4)^{3/8}`) | `0.0148029 ≤ 0.0148171` |
| second conjunct: `(3/2)·0.0203 = 0.03045 ≤ 0.2346525` | true |
| third conjunct: `β_R − η/2 ≥ 0.2332725 ≥ 0.2332`, `0.51⁸ ≤ 0.2332³`, `2·0.51 > 1` | `0.0045768 ≤ 0.0126819` |
| `5t < 4 + 0.2315 − 5·0.5886 − 0.5806 = 0.7079`, so `t ≤ 0.14158` | `7079/50000` exactly |
| `A ≤ 1 − 0.5906 = 0.4094`, `B ≤ 1 − 0.5886 = 0.4114` | true |
| `rpow_pair_le` at `a = 0.4094 ≤ b = 0.4114`, `0 ≤ t ≤ 0.14158 ≤ a` | hypotheses hold |
| `0.26782⁸ ≤ 0.0299³` | `2.64694·10⁻⁵ ≤ 2.67309·10⁻⁵` |
| `0.55298⁸ ≤ 0.2061³` | `0.00874330 ≤ 0.00875455` |
| `0.0299 + 0.2061 = 0.236 ≤ 0.2434225 ≤ β_R` | true |

- `convex_pair` is the standard two-point majorization for a convex `f` on `[0, ∞)`. `rpow_pair_le` applies it
  with `x₁ = a − T`, `x₂ = b + T`, `z = a − s`, and `x₁ + x₂ − z = b + s`.
- `le_rpow38` and `rpow83_le` compare through 8th and 3rd powers, which is correct for nonnegative bases.
- True values at the worst case `u = 0.00877`: `γ = 0.2314375`, `η = 0.0201910`, `t_cap = 0.1414707`,
  `A = 0.4093291`, `B = 0.4113119`, `F(t_cap) = 0.2356292 < β_R = 0.2434225`.
- The paper's decimals at `r₀ = 1025` are also right: `u₀ = 0.0087540 < 0.00876`,
  `t_eff = t_cap = 0.1414537 < 0.14146`, `F = 0.2356044 < 0.23561`, `β_R = 0.2434345 > 0.24343`. The second and
  third conditions of (8) have margins `0.2044` and `0.1588`.

### `u_le_38`, base ranges, `lt_38_of_f1_le_one`

- **`u_le_38`.** `(c r^{3/8})⁸ = c⁸ r³ ≤ (2/3)⁸ r³ ≤ 0.00877⁸·1024⁵·r³ ≤ (0.00877 r)⁸`. The key numeric fact is
  `(2/3)⁸ = 0.0390184 ≤ 0.00877⁸·1024⁵ = 0.0394000`. The true value at `c = 2/3`, `r = 1024` is
  `u = 0.0087593 ≤ 0.00877`.
- **`base38_defect`, `twothirds38_le`.** `((2/3) r^{3/8})⁸ = (256/6561) r³`. The defects used are:
  - `D = 2r − H₁₂(r) = 1, 1, 2, 2, 3, 2` for `r = 1..6`, from `H₁₂ = 1, 3, 4, 6, 7, 10`; this agrees with the
    paper's `Δ` values and the Lean `H12aux`;
  - `D = 3` for `7..15`;
  - `D = ⌊log₂ r⌋` for `16..1024`.

  I checked `256 r³ ≤ 6561 D⁸` for every `r ≤ 1024`. The smallest ratio is `1.0305`, at `r = 1023` (`D = 9`),
  which is the paper's "`(2/3)·1023^{3/8} < 8.967 < 9`".
- **`half38_le`.** `t^{3/8} = t^{1/3} t^{1/24}` and `t^{1/24} ≤ 3/2`, because `(3/2)^{24} = 16834.1 ≥ 1024`.
- **`lt_38_of_f1_le_one`.** For `α ≥ 3/8`: `2^α ≥ 2^{3/8} ≥ 1.29` (`1.29⁸ = 7.669 ≤ 8`), so the second term of
  `f₁` has base `2y² − y − 1 ≥ 1.0382 ≥ 1`. That term is then `≥ 1`, the first term is `> 0`, and so
  `f₁(α) > 1`.

### Findings

No finding. The Lean route to Theorem 1.1 (1) differs from the paper's; that is a documentation point, (e),
finding 3.

---

## (c) Adapted copies and included modules: PASS

### `StepLink.lean` against `PaperVII/Step2.lean`

I compared `StepLink.lean:22-157` with `PaperVII/Step2.lean:29-163` (`StepConcl` and `core_normalized`) using
`diff`. The only differences are:
- the definition is renamed `StepConclLink`, takes two more parameters `rQ0 rR0`, and has the conjuncts
  `rQ = rQ0 ∧ rR = rR0` added at the front;
- the theorem is renamed `core_normalized_link`, has a new docstring, and has the conclusion
  `StepConclLink K r N rmin (crk (L.map blkQ)) (crk (L.map blkR))`;
- `rfl, rfl` is inserted in the final `refine` (`:131-133`).

Everything else is identical, character for character: the hypotheses and the rest of the 116-line proof,
including the use of `master_abstract`. The header differs only in `import PaperVII.Step2`, `open … PaperVII` and
`namespace PaperVIII`. This is exactly the claimed adaptation.

### `TCap.lean` against `PaperVII/PolyStep.lean`

I compared `TCap.lean:21-216` with `PaperVII/PolyStep.lean:74-254` (`poly_contra`). The only differences are:
- the theorem is renamed `tcap_bound`, with a new docstring;
- the hypothesis `T4 : 4 + γ − 5β^α − (β − u)^α < 0` is removed;
- the conclusion `False` is replaced by `5·max 0 (2r_R − r) + 6·max 0 (r/2 − r_R) < (4 + γ − 5β^α − (β − u)^α)(ur)`;
- 16 lines are inserted after Step 2 (`:62-77`): `set T`, `hT0`, the identity `hrRT : r_R = r/2 + T/2 − φ` and
  the bound `hrQT : r_Q ≤ r/2 − φ − T/2`;
- the six lines deriving `T4W` from `T4` are replaced by the identity `e` and `rw [e]` (`:213-215`) before the
  unchanged final `linarith`.

All other lines are identical. This is exactly the claimed adaptation: the fourth threshold is dropped, the two
facts about `T` and `φ` are added, and the conclusion is the imbalance cap.

### The 100 included modules

- The 100 files are 16 under `PaperVII/`, 10 under `TensorRanksII/`, 37 under `MLNC/`, 21 under `PaperIV/`,
  14 under `PaperVI/` and the 2 interface modules. `cmp` shows that each is byte-identical to the file of the
  same path in the Paper VII Lean record.
- That record's `SHA256SUMS` lists its `lean/` files. All 100 included files appear there, with equal SHA-256
  hashes. `sha256sum -c SHA256SUMS` in that record passes for all 235 entries.
- The 11 Lean files of that record that are not included are `PaperIV/{Cdq,Table2,Thm13Part2}.lean`,
  `PaperVI/{InstCert,Instanton}.lean`, `PaperVII/{PRBound,PolyExplicit,PolyGeneral,PolyMain}.lean` and its two
  axiom-check files.
- All 100 included modules are in the import closure of the `PaperVIII` modules. So the included set is exactly
  what the new modules need.
- No metaprogramming occurs anywhere in `src/` (no `macro`, `elab`, `syntax`, `run_cmd`, `#eval`, `import Lean`).
  Apart from the one documented linter option (`src/MLNC/TightSup.lean:14`), no `sorry`, `axiom`,
  `native_decide`, `set_option`, `opaque`, `implemented_by` or `extern` appears.

### `DEPS.txt`

- `src/DEPS.txt` has 155 entries, one per source file and no others.
- For every file, the entry equals its list of local `import` lines, in order.
- Against version 1: lines 1–48 are unchanged. Line 49, the `PaperVIIIAxioms` entry, gains
  `PaperVIII/Coupled.lean PaperVIII/Exponents.lean`. Lines 50–155 are new: 100 included modules and 6 new
  `PaperVIII` modules.
- The file is an adjacency list, not a build order: its lines are not in dependency order. This matches its
  description as "the import graph".
- the file `DEPS.txt` of the first clean build of this version is byte-identical to `src/DEPS.txt`.

### Unchanged parts

- `diff -rq` of `src/PaperIII/` (38 files) against the version-1 copy is empty. `src/AxiomsCheck/PaperIIIAxioms.lean`
  is byte-identical to the version-1 copy.
- Of the nine version-1 `PaperVIII` modules, eight are byte-identical: `Analytic`, `Core`, `CoreLemmas`,
  `CubeRoot`, `PointedNF`, `Residual`, `ResidualBound` and `TwoSided`. `Main.lean` differs only by 12 added
  docstring lines (`:29-40`).
- `src/AxiomsCheck/PaperVIIIAxioms.lean` adds two imports and 19 `#print axioms` lines, for 35 `#print axioms`
  lines in all.

### Findings

No finding.

---

## (d) Build: PASS with nits

- **`RESULTS.txt`.** It has 157 lines: `START`, 155 lines with `rc=0` and `ALLDONE`. The 155 names are
  exactly the 155 source modules, each once. The build ran from 23:56:46 to 00:03:54 UTC.
- **Per-module files.** There is one `.out` and one `.time` file per module. Only
  `AxiomsCheck_PaperIIIAxioms.out` and `AxiomsCheck_PaperVIIIAxioms.out` are non-empty.
- **Compiler runs.** All 155 `.time` files report `Exit status: 0`. Each runs the same Lean `v4.35.0` with
  `-DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false --threads=1`, writing into a fresh output
  directory of this run. Every module was compiled in this run; none was reused.
- **Axiom output.** `AxiomsCheck_PaperVIIIAxioms.out` has 35 lines and `AxiomsCheck_PaperIIIAxioms.out` has 161.
  - Every line has the form `'…' depends on axioms: [propext, Classical.choice, Quot.sound]`, a subset of the
    allowed three.
  - No line contains `sorryAx`.
  - In both files the printed names match the `#print axioms` lines one-to-one and in order.
  - The 35 `PaperVIII` names include all the theorems of part (a).
- **Sources.** The sources match the source hashes recorded with the build for all 156 entries (155 `.lean`
  files and `DEPS.txt`), and the entry set equals the file set of `src/`. So the first clean build of this
  version was run on exactly the audited sources.

### Findings

1. **The raw logs are not yet sanitized for release** (the `.time` files, line 1; `RESULTS.txt:1`;
   the internal checksum list of the build). The `.time` files contain absolute
   paths of the toolchain and of the output directory. `RESULTS.txt` names the build machine. The internal checksum
   list names internal job files. The release description says the release ships these logs as `logs/full/`
   (line 97). Suggested fix: when packaging, sanitize them as was done for version 1 (bare `lean`, relative
   `build/…` paths, a generic machine name), and leave out the internal checksum list. Check the packaged `logs/full/`.

---

## (e) Documents: PASS with nits

### What I checked

- **Statements and notes.** The statement table, proof notes 7–13 and Differences, items 5–7, of
  `FORMALIZATION.md` describe the Lean correctly. This covers:
  - the inputs of every new theorem;
  - the named hypothesis and its six base cases;
  - `Thr2A` as the first three conditions of (8) plus (9) for every admissible `t`;
  - every number of note 11 (`0.7685`, `0.2315`, `0.0203`, `0.5886`, `0.5806`, `0.5906`, `3.5236`, `0.14158`,
    `0.4094`, `0.4114`, `0.26782`, `0.55298`, `0.0299`, `0.2061`, `0.2434`, `0.00877`);
  - the base ranges of note 12;
  - the argument of note 13.
- **Counts.** 155 modules = 38 + 15 + 100 + 2. The 100 are 16/10/37/21/14/2. There are 35 and 161 axiom-check
  declarations.
- **The adapted copies.** The description of the two copies, and the statement that all other version-1 sources
  are unchanged except `Main.lean`, the axiom check and `DEPS.txt`, are correct.
- **Numbering.** Every reference agrees with the printed numbering of the paper: displays (1)–(10), Theorem 1.1
  (1)–(2), Theorem 1.2 (1)–(3), Lemma 2.1, and the cited Paper VII Theorem 1.2 (1) and Proposition 2.2, Paper VII
  Section 3 Steps 2–3, Paper III Theorem 1.2 (1) and Paper VI Lemma 3.1 (1).
- **Identifiers.** The Zenodo identifiers of Papers III, IV, VI and VII agree with `refs.bib` and with the
  description of the Paper VII Lean record. The identifier of Paper VIII is the one used in version 1.
- **Public wording.** None of the three documents uses the words the wording rules exclude; they consistently say
  "no named input". They contain no absolute path, no internal name and no generic reference to AI developers.
- **Placeholders.** The claims around the placeholders are correct: 15 `PaperVIII` modules, 100 included
  modules, 35 and 161 printed declarations. For convenience, `wc -l` currently gives 2,927 lines for
  `PaperVIII/` and 33,949 lines for all 155 files.
- **Novelty.**
  - I ran two keyword-only web searches. The first used Lean 4, Mathlib, non-commutative rank, commutative rank,
    polynomial defect and matrix spaces. The second used Lean 4, formalization, slice rank, tensor and Mathlib.
  - They returned only the earlier records of this series, Mathlib's `Matrix.rank`, and slice-rank work in
    projects outside Mathlib. Nothing contradicts `NOVELTY.md`.
  - A local copy of Mathlib at exactly commit `56a00585…` contains no definition of slice rank, commutative rank,
    compression or `ncrk`; a text search finds only the matroid `cRk`. So the Mathlib sentence (`NOVELTY.md:17-18`)
    is correct.

### Findings

1. **False claim about `Main.lean`** (`FORMALIZATION.md:25`). "prints the axioms of 35 declarations, all named
   in `PaperVIII/Main.lean`". Ten of the 35 are not named in `src/PaperVIII/Main.lean`:
   - `step_gen`, `core_normalized_link`, `tcap_bound`, `thr38`, `u_le_38`;
   - `coupled_step`, `coupled_bound`, `base38_defect`, `lt_38_of_f1_le_one`, `defect_le38`.

   All 35 are named in `FORMALIZATION.md`. Suggested fix: name the ten in the docstring of `Main.lean`
   (`:30-40`), as version 1 did for its 16 declarations. Otherwise reword the sentence, for example "all named in
   `FORMALIZATION.md`".
2. **The existence of `α₁*` is not listed as not formalized** (`FORMALIZATION.md:183`, `:187-188`; the release
   description, lines 81–82). These lines say that only the uniqueness of the root is not needed or not
   formalized. The existence of a positive root of `f₁ = 1` is not formalized either, and `thm11_1` relies on it
   to be non-vacuous (see (a), finding 1). Suggested fix: write "the existence and uniqueness of the roots …" in
   both lists, and in Differences, item 7, "neither the existence nor the uniqueness of a root is proved; the
   bound is proved for every positive root, and `defect_le38` covers every `0 < α ≤ 3/8`". If the existence
   lemma of (a), finding 1, is added, drop "existence".
3. **The proof route of Theorem 1.1 (1) is not stated** (`FORMALIZATION.md:181-183`, Differences, item 7; the
   release description, lines 42–43).
   - The Lean derives Theorem 1.1 (1) from `coupled38_half`, that is, from the induction of Theorem 1.2 (1). That
     induction uses Paper VII's master step and Proposition 2.2 (through `core_normalized_link`, `tcap_bound` and
     the included modules).
   - The paper's proof of Theorem 1.1 uses neither the Laurent-series rank lemma nor the Schur-complement bound
     of Paper VII (the paragraph after Theorem 1.1).
   - Suggested fix: add to item 7 "so the Lean proof of Theorem 1.1 (1) uses the master step and Proposition 2.2
     of Paper VII, which the paper's proof of Theorem 1.1 avoids". In the release description add "through the
     induction of Theorem 1.2 (1)".
4. **"Provide"/"taken from" overstates what the included modules contribute** (`FORMALIZATION.md:18-20`;
   `NOVELTY.md:12-13`).
   - The `PaperVIII` proofs never call `PaperVII.core_normalized` or `PaperVII.poly_contra`. These names occur
     only in docstrings (`StepLink.lean:6,9`, `TCap.lean:11`). The proofs use the adapted copies
     `core_normalized_link` and `tcap_bound`.
   - The copies and `coupled_step` call the included lemmas (`master_abstract`, `univ_comp`, `comp_blocks`,
     `quot_block`, `gF`, `g_ge`, `g_eq`, `F_mono`, `Realized`), and `base38_defect` calls `PaperVII.logBound`.
   - Suggested fix for `FORMALIZATION.md`: "They provide the lemmas of the master step (Proposition 2.2 as
     `PaperVII.master_abstract`, `univ_comp`, …), the originals `PaperVII.core_normalized` and
     `PaperVII.poly_contra` of the two adapted copies (notes 8–9), and Theorem 1.2 (1) (`PaperVII.logBound`, …)".
   - Suggested fix for `NOVELTY.md`: "The master step and the chain of Steps 2–3 of Paper VII are adapted copies
     of proofs of the Paper VII Lean record, whose modules are included".
5. **The titles do not qualify "Theorem 1.2 (1)"** (`FORMALIZATION.md:1`, `NOVELTY.md:1`, the release
   description, line 1).
   - Only part of Theorem 1.2 (1) is formalized:
     - the explicit bound `2r − (2/3) r^{3/8}`, with a named input;
     - the bound `2r − (1/2) r^{3/8}`, with no named input;
     - `c(α)` for `α ≤ 3/8`.
   - The existence of `c(α)` for `3/8 < α < α_{2A}*` is not formalized.
   - Version 1 named the part in its titles ("Theorem 1.1 (2)").
   - Suggested fix (optional; the inventory states the scope exactly): "Theorem 1.2 (1) (explicit bound)".
6. **The "Not formalized" bullet of the release description groups the roots wrongly** (lines 80–82).
   - "in Theorem 1.2 (1), …, and the uniqueness of the roots `α₁*`, `α_{2A}*`" places `α₁*`, which belongs to
     Theorem 1.1, under Theorem 1.2 (1).
   - The bullet also omits the analytic limits that `FORMALIZATION.md:187-188` lists.
   - Suggested fix: use two bullets.
     - "in Theorem 1.1 (1), the existence and uniqueness of `α₁*` (the Lean statement is made for every positive
       root of `f₁ = 1`)";
     - "in Theorem 1.2 (1), the existence of `c(α)` for `3/8 < α < α_{2A}*` and the analytic statements on
       `f_{2A}` and `α_{2A}*`; the analytic limits of both proofs".
7. **A blank line splits a list** (the release description, line 64). The blank line inside "What is formalized"
   splits the bullet list in two. Suggested fix: remove it.
8. **Lake configuration for the included libraries** (the release description, line 101).
   - The version-1 `lakefile.toml` declares only the libraries `PaperIII`, `PaperVIII` and `AxiomsCheck`.
   - With it, the included modules belong to no declared library, so `lake build` cannot resolve
     `import PaperVII.Step2`, `import PaperVII.PolyStep`, `import PaperVII.LogMain` and their dependencies.
   - The version-2 `lakefile.toml` is not in the audited tree.
   - Suggested fix:
     - before release, declare `lean_lib` entries for the six included libraries, as in the Paper VII Lean
       record's own lakefile;
     - keep `Elab.async = false`;
     - add them to `defaultTargets` if `lake build` is meant to build them.

     `lake` itself was not run in the recorded check, which the release description already says. Check
     the packaged `lakefile.toml`.
9. **Cosmetic: the description of the changed files** (the release description, lines 49–50). "`DEPS.txt` (new
   entries)": the existing axiom-check entry of `DEPS.txt` was also extended. Suggested fix: "(new entries, and
   two new dependencies of the axiom-check entry)".
10. **Cosmetic: the `coupled_bound` row** (`FORMALIZATION.md:49`). It lists as inputs the base range and
    `Thr2A`. The theorem also assumes `0 < α < 1` and `0 < c ≤ 1`; `c ≤ 1` is needed for `F_mono`. Suggested fix
    (optional): add them.

---

## Overall verdict: PASS with nits

| Part | Verdict |
|---|---|
| (a) Statements | PASS with nits |
| (b) Proofs | PASS |
| (c) Adapted copies and included modules | PASS |
| (d) Build | PASS with nits |
| (e) Documents | PASS with nits |

- **Statements.** The statements are what is claimed.
  - `coupled38` and its every-field and slice-rank forms state the explicit bound `2r − (2/3) r^{3/8}` of
    Theorem 1.2 (1). Their only non-class input is `PaperVI.H17Base'`, an explicit `Prop` argument used only for
    the base range `16 ≤ r ≤ 1024`.
  - The `_half` forms and `thm11_1` with its forms have no named input.
  - `f1` is the paper's `f₁`.
  - `Thr2A` is (8), first three conditions, and (9), in the per-`r` form that the contradiction uses.
  - The transfer lemmas are `rfl` between textually identical definitions.
- **Proofs.** I re-derived the mathematics:
  - `step_gen` (displays (2)–(7));
  - the imbalance cap `5T + 6φ < (4 + γ − h₀)W`, with an explicit linear combination matching the paper's chain
    and display (10);
  - the induction, which combines both for the same normal form;
  - every threshold of `thr38` and `u_le_38`, exactly;
  - the base ranges and `lt_38_of_f1_le_one`.
- **Included modules and adapted copies.**
  - The two adapted copies differ from the Paper VII Lean record exactly as claimed.
  - The 100 included modules are byte-identical to it and match its `SHA256SUMS`.
  - `DEPS.txt` matches the imports.
  - `PaperIII/` and the version-1 `PaperVIII` files are unchanged except the `Main.lean` docstring.
- **Build.** The clean build (the file `` of the first clean build of this version) compiles all 155 modules with no messages. All 35 + 161 axiom
  lines are within `propext`, `Classical.choice`, `Quot.sound`. It ran on exactly the audited sources.

No blocking issue. Fixes needed before release:
1. `FORMALIZATION.md:25`: the claim that all 35 declarations are named in `Main.lean` is false. Name the ten
   missing declarations in `src/PaperVIII/Main.lean:30-40`, or reword ((e) 1).
2. `FORMALIZATION.md:183,187-188`; the release description, lines 81–82: add that the existence of `α₁*` is not
   formalized. Alternatively add an existence lemma next to `src/PaperVIII/Exponents.lean:66` ((a) 1, (e) 2).
3. `FORMALIZATION.md:181-183`; the release description, lines 42–43: state that the Lean proof of Theorem 1.1 (1)
   goes through Theorem 1.2 (1), and so uses Paper VII's master step and Proposition 2.2 ((e) 3).
4. `FORMALIZATION.md:18-20`, `NOVELTY.md:12-13`: say that the master step and the chain are adapted copies, and
   that the included modules provide the lemmas they call ((e) 4).
5. The release description, lines 80–82 and 64: regroup the "Not formalized" bullet and remove the stray blank
   line ((e) 6, 7).
6. The release description, line 101: confirm that the packaged `lakefile.toml` declares the six included
   libraries ((e) 8).
7. The `.time` files, `RESULTS.txt:1` and the internal checksum list of the build: confirm that the packaged
   logs are sanitized, and that the list is omitted ((d) 1).

Optional:
- the titles ((e) 5);
- the description of the changed files ((e) 9) and the `coupled_bound` row ((e) 10);
- the observation that two conjuncts of the named hypothesis are proved in the included Paper III part
  ((a) 2).

## Re-verification

Scope:
- the seven fixes and the optional points listed above, as applied to `FORMALIZATION.md`, `NOVELTY.md`, the
  release description (draft) and the resolution (`AUDIT_RESOLUTION.md`);
- the `lakefile.toml` that the release tooling writes, and the log sanitization of the packaging
  tool, both read as text;
- the sources.

Method:
- I built nothing, ran no Lean or Lake, and ran neither tool.
- To check the sanitization, I applied its four substitutions to the raw logs in a separate read-only tool.
- Line numbers refer to the current files.

### 1. The fixes

1. **Fix 1: applied, by rewording.** `FORMALIZATION.md:26-27` now says that the 35 declarations are "the 16 of
   version 1, all named in `PaperVIII/Main.lean`, and the 19 new ones of the statements table".
   - Each of the 16 is named in `src/PaperVIII/Main.lean:12-28`.
   - Each of the 19 is in the Lean column of the statements table (`:47-56`).
   - So the sentence is correct. `Main.lean` itself is unchanged.
2. **Fix 2: applied, with one weak phrase.**
   - Both "Not formalized" lists now include the existence of `α₁*`: `FORMALIZATION.md:192-194` and the release
     description, lines 84-85 (the suggested text). No existence lemma was added.
   - Differences, item 7 (`FORMALIZATION.md:185`) now says "the existence and uniqueness of the root are not
     needed". This is true of the proof, since `thm11_1` quantifies over the roots, but it is not the suggested
     "not proved". On its own it reads as if existence did not matter, while `thm11_1` alone says nothing unless a
     root exists.
   - Suggested: "the existence and uniqueness of a root are not proved; the bound itself holds for every
     `0 < α ≤ 3/8` (`defect_le38`)".
   - Not blocking: the list and the table (`:50`, which names `defect_le38`) give the full picture.
3. **Fix 3: applied.**
   - Differences, item 7 (`FORMALIZATION.md:185-188`) now says that the Lean proof goes through Theorem 1.2 (1)
     with `c = 1/2`, and so uses the master step and Proposition 2.2 of Paper VII, which the paper's proof of
     Theorem 1.1 does not.
   - This matches the Lean: `thm11_1` rests on `defect_le38` and, through `coupled38_half` and `coupled_bound`,
     on `coupled_step`, which uses `core_normalized_link` (calling `PaperVII.master_abstract`) and `tcap_bound`.
   - It also matches the paragraph after Theorem 1.1 in the paper, which excludes the Schur-complement
     compression bound of Paper VII, that is, its Proposition 2.2.
   - In the release description the sentence was added to the summary bullet (lines 65-67: "goes through the
     bound with exponent `3/8` …, and so uses the master step of Paper VII"), not to the bullet under "What is
     new" (lines 43-44). This is acceptable.
4. **Fix 4: applied.**
   - Every lemma named in `FORMALIZATION.md:18-22` exists in the included modules and is called by the adapted
     copies or by `Coupled.lean`: `master_abstract` (`StepLink.lean:136`), `univ_comp`, `comp_blocks`,
     `quot_block`, `gF`, `g_ge`, `g_eq`, `F_mono` and `PaperVII.logBound` (`Coupled.lean:261`).
   - `univ_comp` and `comp_blocks` come from `PaperVI/CompIneq.lean`, an included module.
   - The originals `PaperVII.core_normalized` and `PaperVII.poly_contra` are said to be provided, not called.
     That is correct: they occur only in docstrings.
   - `NOVELTY.md:12-14` uses the suggested sentence.
5. **Fix 5: applied.**
   - The release description, lines 83-93, has separate bullets for Theorem 1.1 (1) and Theorem 1.2 (1), as
     suggested.
   - The added remark that for `α ≤ 3/8` the bound follows from the bound with constant `1/2` is correct
     (`defect_le38`).
   - A tool check finds no blank line inside any list of the four documents.
6. **Fix 6: applied.**
   - The `lakefile.toml` written by the release tooling (lines 28-78) declares nine `lean_lib` entries:
     `PaperIII`, `PaperVIII`, `AxiomsCheck` and the six libraries of the included modules.
   - Each has the glob `<name>.+`. In the Lake source of v4.35.0, this glob selects all submodules but not the
     module `<name>` itself, which is right here since there are no root files.
   - Together they cover the nine source folders. The packaging tooling copies the same nine folders and compares
     the file set with `src/`.
   - `Elab.async = false` is kept under `[leanOptions]`. Lake flattens the dotted key to the option `Elab.async`.
   - The six included libraries are in `defaultTargets`. `AxiomsCheck` is not, as in the lakefile of version 6 of
     the Paper III record; the release description runs it with `lake env lean`.
   - The header comment of the tool (line 3) still lists three libraries. It is internal and not shipped.
7. **Fix 7: applied.**
   - The Python block of the packaging tooling does not ship the internal checksum list of the build or
     `SOURCES.sha256`.
   - It shortens the toolchain path to `lean`, makes the output paths relative (`build/…`) and replaces the host
     name by `build-machine`. It then asserts that no internal string remains.
   - I applied the same four substitutions to the raw logs of the first clean build of this version. This gives 312
     files: 155 `.out`, 155 `.time`, `RESULTS.txt` and `DEPS.txt`. No assertion fails.
   - The first line of `RESULTS.txt` becomes `START 2026-12-21T23:56:46Z host build-machine`.
   - A typical command line becomes `nice -n 19 lean -DElab.async=false -DautoImplicit=false
     -DrelaxedAutoImplicit=false --threads=1 -o build/PaperVIII/Main.olean -i build/PaperVIII/Main.ilean
     PaperVIII/Main.lean`.
   - No home directory, user name, machine name or internal folder name is left.

Optional points:
- **Titles ((e) 5): applied.** The three titles say "Theorem 1.2 (1) (explicit bound)". The title of
  `CITATION.cff`, written by the release tooling (line 82), still lacks "(explicit bound)". This is
  optional.
- **Changed files ((e) 9): applied.** The release description, lines 50-52, uses the suggested text.
- **`coupled_bound` row ((e) 10): applied.** `FORMALIZATION.md:51` adds `0 < α < 1` and `0 < c ≤ 1`. These are
  exactly the hypotheses at `Coupled.lean:203`.
- **Named hypothesis ((a) 2): applied.** `FORMALIZATION.md:47` and the release description, lines 38-40, say that
  `M(5) ≤ 7` and `M(8) ≤ 13` are proved in the Paper III part. That is correct:
  - `ncrkBound_five_final : NcrkBound K 5 7` and `ncrkBound_eight_final : NcrkBound K 8 13`
    (`src/PaperIII/FinalForms.lean:33,36`) hold over every infinite field;
  - they give the first two conjuncts of `H17Base' K`, up to `DecidableEq` instances and the `rfl` transfer.

Apart from the phrase in fix 2, no new text overstates the Lean or the paper.

### 2. The resolution

- Items 1, 4, 5, 6, 8 and 9 are accurate.
- **Item 7 is inaccurate.** It calls all nine libraries "built by default", but `AxiomsCheck` is not in
  `defaultTargets` (release tooling, line 30). Either say that the eight libraries other than
  `AxiomsCheck` are default targets, or add `AxiomsCheck` to `defaultTargets`.
- **Item 3 credits the release description with more than it says.** The release description (lines 65-67) says
  only that the proof "uses the master step of Paper VII". It names neither Proposition 2.2 nor the contrast with
  the paper's proof; only Differences, item 7, does.
- **Item 2 is right in substance but loosely worded.**
  - The release description names the existence and uniqueness of `α₁*` only (lines 84-85).
  - It covers `α_{2A}*` through "the analytic statements on `f_{2A}` and `α_{2A}*`", and `α_vlo0` and `α₂*` only
    through "Theorem 1.2 (2) and (3)".
  - Item 2 also does not mention the "not needed" wording of Differences, item 7.
- **The opening sentence is generous.** It says that the audit "found no problem in the Lean statements … or
  build" and that its fixes "were to the documents". But parts (a) and (d) had nits ((a) 1, (d) 1), and fixes 6
  and 7 concern the packaging. "No blocking problem" would be accurate.

### 3. Sources

- Checking `src/` with `sha256sum -c --quiet` against `SOURCES.sha256` of the first clean build of this version
  prints nothing and exits with code 0, for all 156 entries.
- The file set of `src/` equals the entry set, and no file in `src/` is newer than the list.
- So the sources are those audited above and compiled in that build. "Applied without a source change" is
  correct.

### 4. Public wording

`FORMALIZATION.md`, `NOVELTY.md`, the release description and the resolution contain:
- no word excluded by the wording rules;
- no absolute path;
- no internal name (machine, user, folder, tool or job name);
- no generic reference to AI developers.

The only placeholders are the four to be filled in later.

### Other observations (outside the fixes)

- **Filling in `DOI_P8V1` breaks the markup.** The release tooling substitutes the DOI with backticks
  (line 21), then removes one doubled backtick (line 24). The release description already puts backticks around
  the placeholder (line 34), so the result has one opening and two closing backticks around the DOI. Fix: drop
  the backticks around the placeholder in line 34, or adjust line 24.
- **Two input files are missing.** The packaging tooling copies `AUDIT.public.md` and `AUDIT_RESOLUTION.public.md`
  (lines 23, 26), and neither is in the work folder yet.

Re-verification verdict: FAIL (the resolution is inaccurate: item 7 says all nine libraries are built by default, but `AxiomsCheck` is not a default target, and item 3 credits the release description with wording that only `FORMALIZATION.md` has; the fixes, the sources, the lakefile libraries and the log sanitization are in order)

## Second re-verification

Scope:
- the corrections of problems 1–6 left by the re-verification above, in `FORMALIZATION.md`, the release
  description (draft), the resolution (`AUDIT_RESOLUTION.md`) and the release tooling (read as text);
- every statement of the resolution, including its new final section;
- the sources, and the public wording of the changed files.

The problems are numbered in the order of the re-verification above:
1. the phrase "not needed" in Differences, item 7;
2. item 7 of the resolution;
3. item 3 of the resolution;
4. item 2 of the resolution;
5. the opening sentence of the resolution;
6. the markup of the filled-in `DOI_P8V1`;
7. the two missing input files of the packaging tooling. This one is expected, since those files are written in
   the packaging step.

Method:
- I built nothing, ran no Lean or Lake, and ran none of the tools.
- For problem 6, I applied the four placeholder substitutions of the release tooling (lines 22-24) to a
  copy of the release description, with test values. I took the generated `lakefile.toml` and `CITATION.cff`
  from the text of the tool.
- Line numbers refer to the current files.

### 1. The corrections

1. **Problem 1: corrected.** Differences, item 7 (`FORMALIZATION.md:183-189`) now says that "the existence and
   uniqueness of the root are not proved here (they are not needed, since `defect_le38` covers every
   `0 < α ≤ 3/8`)". This is accurate.
   - `thm11_1` (`Exponents.lean:66-69`) takes a root `α₁` with `f1 α₁ = 1` as an argument. Its proof uses
     `lt_38_of_f1_le_one` (`:29`), which puts every such root below `3/8`, and `defect_le38` (`:49-51`), which
     holds for every `0 < α ≤ 3/8`. No existence statement is used.
   - The paper proves that the positive root exists and is unique (Section 3); the Lean does not.
   - The rest of the item also checks: the paper's constant is `c(α) = R₀^{−α}`, from its limit argument, and the
     Lean proof goes through Theorem 1.2 (1) with `c = 1/2`.
2. **Problem 2: corrected.** Item 7 of the resolution (lines 29-32) now says that all libraries but `AxiomsCheck`
   are built by default.
   - The tool declares nine `lean_lib` entries (lines 43-77). Its `defaultTargets` (line 30) are the eight
     other than `AxiomsCheck`. `Elab.async = false` is kept (line 36).
   - The lakefile of version 6 of the Paper III record also leaves `AxiomsCheck` out of its default targets, so
     the comparison in item 7 is right.
3. **Problem 3: corrected.** The release description, lines 65-67, now says that the proof "goes through the
   bound with exponent `3/8` …, and so uses the master step and Proposition 2.2 of Paper VII, which the paper's
   proof of Theorem 1.1 does not". So item 3 of the resolution (lines 14-16) now matches both documents. The
   claim itself is accurate:
   - In the Lean, `thm11_1` rests on `defect_le38`, `coupled38_half`, `coupled_bound` and `coupled_step`.
     `coupled_step` uses `core_normalized_link` and `tcap_bound` (`Coupled.lean:102,119`).
     `core_normalized_link` calls `master_abstract` (`StepLink.lean:136`), which is Proposition 2.2 of Paper VII
     in basis-free form (`PaperVII/MasterAbs.lean:207-208`).
   - The paragraph after Theorem 1.1 in the paper says that Theorem 1.1 does not use the Schur-complement
     compression bound of Paper VII, that is, its Proposition 2.2.
4. **Problem 4: corrected.** Item 2 of the resolution (lines 9-13) now says what each document lists. Each part
   checks:
   - "Not formalized" in `FORMALIZATION.md:193-195` names the four roots;
   - the release description, lines 84-88, names `α₁*` and the analytic statements on `f_{2A}` and `α_{2A}*`;
   - both say that the Lean statement is made for every positive root of `f₁ = 1`;
   - Differences, item 7, says "not proved here".
5. **Problem 5: only partly corrected.**
   - The opening sentence (line 3) now says "no blocking problem". This is accurate.
   - The next sentence (line 4) still says "Its recommended fixes were to the documents". The re-verification
     above objected to this as well: fixes 6 and 7 concern the packaging, namely the `lakefile.toml` written by
     the release tooling and the sanitization of the shipped logs. Items 7 and 8 of the resolution
     describe exactly these two.
   - Suggested: "Its recommended fixes were to the documents, the `lakefile.toml` and the shipped logs; all were
     applied without a source change."
6. **Problem 6: corrected.**
   - The tool now substitutes the bare DOI for `DOI_P8V1` (line 22), and the line that removed a doubled
     backtick is gone. The release description keeps the backticks around the placeholder (line 34).
   - With test values, line 34 reads "Version 1 of this record is Zenodo", then the DOI between single
     backticks. No line outside the code block has an odd number of backticks, no doubled backtick occurs, and
     no placeholder is left. The substitution of `DOI_P7LEAN` (the release description, line 21) is also
     balanced.
   - The generated release description, `CITATION.cff` and `lakefile.toml` contain none of the strings that the
     tool rejects (lines 123-128).
   - The title of `CITATION.cff` (line 82) now ends with "(explicit bound)". The header comment of the tool
     (lines 3-4) now names all nine libraries.

### 2. The resolution

- Items 1–9 are accurate. For items 1 and 9 I checked again the facts they add: the axiom-check file has 35
  `#print axioms` lines, and its entry in `DEPS.txt` now also depends on `Coupled.lean` and `Exponents.lean`.
- **The opening is not fully accurate.** Line 4 says that the recommended fixes were to the documents
  (problem 5).
- The new final section (lines 41-51):
  - It is right that the first re-verification found four statements inexact. Its account of the changes to
    items 2, 3 and 7, to Differences, item 7, and to the title of `CITATION.cff` is accurate.
  - "The opening sentence now says 'no blocking problem'" is true. But the sentence after it keeps the clause
    that the re-verification above also objected to, so "They are corrected above" holds only in part.
  - "The release-description template now fills in the DOI of version 1 without doubled backticks" (line 50)
    describes the right result. But the change is in the release tooling (line 22); the template line
    is unchanged. Suggested: "The release tooling now fills in …". This is not blocking.

### 3. Sources

- Checking `src/` with `sha256sum -c --quiet` against `SOURCES.sha256` of the first clean build of this version
  prints nothing and exits with code 0, for all 156 entries.
- The file set of `src/` equals the entry set, and no file in `src/` is newer than the list.
- So the sources are those audited above and compiled in that build.

### 4. Public wording

`FORMALIZATION.md`, the release description, the resolution and the generated `CITATION.cff` and
`lakefile.toml` contain:
- no word excluded by the wording rules;
- no absolute path;
- no internal name (machine, user, folder, tool or job name). The release tooling itself contains
  internal paths, but it is not shipped;
- no generic reference to AI developers.

### Other observation (outside checks 1–4)

- At present, composing the public audit from this file would stop. Fix 7 of the re-verification above (first
  bullet) names the internal checksum list of the build by a word that the composing step rejects. None of the
  substitutions of that step covers this bullet; they cover only the matching passages of part (d) and of the
  list of fixes. So the two files of problem 7 would not be written until this bullet is substituted too. This
  does not affect the verdict.

Second re-verification verdict: FAIL (the second sentence of the resolution still says that the recommended fixes were to the documents, although fixes 6 and 7 concern the `lakefile.toml` and the shipped logs; problems 1–4 and 6 are corrected, and the sources and the wording are in order)

## Update audit (published Paper VII Lean record)

Scope:
- the included modules taken again from the published Paper VII Lean record: four changed files
  (`PaperVII/{LogArith,LogBound,LogMain,Statements}.lean`), two new files (`PaperVII/{PaperIIIBase,SmallRanks}.lean`)
  and `src/DEPS.txt`;
- the removal of the named hypothesis from `src/PaperVIII/Coupled.lean`, and the docstring of
  `src/PaperVIII/Main.lean`;
- the final clean build (`logs/full/`);
- `FORMALIZATION.md`, `NOVELTY.md`, the release description (draft) and the resolution (`AUDIT_RESOLUTION.md`),
  including its new final section.

Method:
- I built nothing, ran no Lean or Lake, and ran none of the project's tools. All checks are read-only: `cmp`,
  `diff`, `sha256sum`, and small Python checks of my own, with scratch files in a separate folder.
- I read the published Paper VII Lean record as text: its `lean/` folder, `SHA256SUMS`, description and audits. I
  did not download the published asset; that the local copy matches it was checked separately.
- Line numbers refer to the current files. The documents and `src/` did not change during this audit (same
  SHA-256 hashes at its start and end).

### (a) The included modules: PASS

- **Byte identity.** The six included folders hold 102 files: 18 under `PaperVII/`, 10 under `TensorRanksII/`,
  37 under `MLNC/`, 21 under `PaperIV/`, 14 under `PaperVI/` and the 2 interface modules. `cmp` shows that each is
  byte-identical to the file of the same path under `lean/` of the published Paper VII Lean record. All 102
  SHA-256 hashes appear, equal, in its `SHA256SUMS`, and `sha256sum -c` of that list passes for all 327 entries
  (159 of them under `lean/`).
- **Exactly the import closure.** I computed the import closure of `PaperVII.Step2`, `PaperVII.PolyStep` and
  `PaperVII.LogMain` in the published `lean/` tree, reading both `import` and `public import` lines.
  - It has 131 modules: the 102 included files and 29 `PaperIII` modules. Without the `PaperIII` modules it equals
    the included set exactly.
  - These three are the only included modules that `PaperVIII` imports directly (`StepLink.lean:1`,
    `TCap.lean:1`, `Coupled.lean:6`).
  - Not included are 14 Lean files of the published record:
    - `PaperVII/{Final,PRBound,PolyExplicit,PolyGeneral,PolyMain}.lean`;
    - `PaperIV/{Cdq,Table2,Thm13Part2}.lean` and `PaperVI/{InstCert,Instanton}.lean`;
    - two further modules (`Encode.lean`, `Main.lean`) in the folder of the interface modules;
    - the axiom-check files of Papers VI and VII.
- **The Paper III modules.** All 38 files under `lean/PaperIII/` of the published record, among them the 29 of the
  closure, are byte-identical to `src/PaperIII/` (`diff -rq` is empty), and its `AxiomsCheck/PaperIIIAxioms.lean`
  is byte-identical to the one in `src/`. Its description says that it includes version 6 of the Paper III Lean
  record, the version included here. Among the included modules, only `PaperVII/PaperIIIBase.lean:6` imports a
  Paper III module directly (`PaperIII.FinalForms`); `SmallRanks.lean` reaches the Paper III part through it.
- **`DEPS.txt`.**
  - `src/DEPS.txt` has 157 entries, one per `.lean` file and no others. Each entry equals the list of local
    `import` lines of its file, in order.
  - Against the copy in the first clean build of this version, the only changes are the new dependency
    `PaperVII/SmallRanks.lean` of the `LogMain` entry and two new entries: `PaperVII/PaperIIIBase.lean`
    (`Statements`, `PaperIII/FinalForms`) and `PaperVII/SmallRanks.lean` (`LogArith`, `PaperIIIBase`).
  - Lines 1–48 still equal version 1. Line 49 differs from it only by the two added dependencies of the
    axiom-check entry.
- **The adapted copies.** `PaperVII/Step2.lean` and `PaperVII/PolyStep.lean` are byte-identical in the
  development version, in the published record and in `src/`, with the same hashes in the source hash lists of
  both builds. `StepLink.lean` and `TCap.lean` also have the same hashes in both lists. So the `diff` comparison of
  part (c) above still holds.
- Over the 102 paths, the development version and the published record differ in exactly `LogArith`, `LogBound`,
  `LogMain` and `Statements`, and exactly `PaperIIIBase` and `SmallRanks` are new. This is the change claimed.

### (b) The source change: PASS

- **Between the two builds.** The source hash list of the first clean build of this version has 156 entries, that of
  the final clean build (`logs/full/`) 158.
  - No entry was removed. The two added entries are `PaperVII/PaperIIIBase.lean` and `PaperVII/SmallRanks.lean`.
  - Exactly seven hashes differ: `DEPS.txt`, the four changed included files, `PaperVIII/Coupled.lean` and
    `PaperVIII/Main.lean`.
  - Every other source is byte-identical to the one compiled in the clean build.
- **The four replaced files.** The old copies, kept outside the audited tree, have exactly the hashes recorded for
  the clean build, and they equal the development version. Their diffs against the new files are the published
  record's own changes:
  - the named hypothesis `H17Base'` is gone from `ncrk_le_Ulog_aux`, `ncrk_le_Ulog`, `logBound` and
    `mmaxLogBound` (`LogMain.lean`);
  - the base case `crk ≤ 31` now comes from `ncrk_le_smallBound` and `smallBound_le_Ulog` (`SmallRanks.lean`);
  - below rank 16, `Ulog` now uses `Usmall`, which has `17` and `18` at ranks 10 and 11 (`LogArith.lean`), with
    the matching case split in `LogBound.lean`;
  - `Statements.lean` changes only docstrings; `def LogBound` (`:224-226`) is unchanged.

  No `H17Base'` remains in `src/PaperVII/`.
- **`PaperVII.logBound` takes no named hypothesis.** It is `theorem logBound [Infinite K] : LogBound K`
  (`LogMain.lean:110`). The only section variables are `{K : Type*} [Field K]` (`:24`), and the file has no
  `include`. So it assumes only `[Field K]` and `[Infinite K]`. `LogBound K` is
  `16 ≤ crk L → ncrk L + ⌊log₂ crk L⌋ ≤ 2 crk L` for every space over `K`.
- **`Main.lean`.** Against version 1, the current file still differs only by the 12 docstring lines `:29-40`,
  inside the module docstring. The audit above found the same for the file of the clean build. So the change
  between the builds lies in these docstring lines. The only code in the file is `module` and
  `public import PaperVIII.CubeRoot`; the rest is the module docstring.
- **`Coupled.lean`.** The old text is not kept, so I compared the current file with what the audit above records
  about it.
  - `hB` no longer occurs in `Coupled.lean`, nor `H17Base'` in `src/PaperVIII/`. `base38_defect` calls
    `PaperVII.logBound p q X …` (`:260`; the audit above cites `:261`), `coupled38` calls `base38_defect Y h1 hY`
    (`:301`), `coupled38_anyField` calls `coupled38` at `AlgebraicClosure F` (`:336`), and `sliceRank38` calls
    `coupled38_anyField` (`:347`). This is the chain along which the hypothesis was passed.
  - Every line that the audit above cites up to line 231 still reads as described there: `crk_eq_tr`,
    `ncrk_eq_tr` (`:32-36`), the conjuncts of `Thr2A` (`:52,119,158`), `hIH7` (`:56-60`), the two normal-form
    calls (`:101-102,136-137`), `hrR'.trans hrR.symm` (`:138`), `coupled_bound` (`:203-209`) and
    `coupled38_half` (`:229-231`).
  - Every cited line after line 231 comes one line earlier: the call of `PaperVII.logBound` (`:260`), `coupled38`
    at `:296-298` (was `:297-299`), `coupled38_half_anyField` at `:311-314`, `sliceRank38_half` at `:321-324`,
    `coupled38_anyField` at `:332-335` and `sliceRank38` at `:342-345`. So the lost line lies between lines 231
    and 260: in the proof of `coupled38_half` (`:232-240`, which still takes its base range from `cubeRoot_bound`
    and `half38_le` and its thresholds from `u_le_38` and `thr38`), or in `base38_defect` before that call.
  - The first lines of `coupled38`, `coupled38_anyField` and `sliceRank38` (`:296`, `:332`, `:342`; 83, 61 and 56
    characters) stop early, while those of the `_half` forms, which never had the argument, run on (104, 106 and
    97 characters). This is the layout that deleting an inline argument leaves.
  - Line counts agree. `PaperVIII/` now has 2,926 lines, against 2,927 in the audit above, and `Main.lean` has
    41 lines in both builds (29 lines of version 1 and the 12 docstring lines). So `Coupled.lean` lost exactly one
    line (it now has 351). All 157 files have 34,341 lines, which is 33,949 + 393 − 1: the two new files have 393
    lines, and the four replaced files have 702 lines in all, before and after.
  - The docstrings of the module (`:19-22`), of `base38_defect` (`:242-243`) and of the three theorems
    (`:294-295`, `:330-331`, `:340-341`) now say "with no named input" or cite `PaperVII.logBound`.
  - So, as far as can be checked without the old text, the only Lean code change is the removal of `hB` and of
    its uses. The final clean build compiles the result with no messages.
- **The statements.**
  - `coupled38` (`:296-298`) takes the space `X`, the index types and type classes (`Field`, `Infinite`,
    `Fintype`, `DecidableEq`).
  - `coupled38_anyField` (`:332-335`) takes `F`, the space `L` and type classes. `sliceRank38` (`:342-345`) takes
    `F`, the tensor `T` and type classes.
  - None of the three has a `Prop`-valued argument.
  - `base38_defect` (`:244-246`) has, besides the space and type classes, only the conditions `1 ≤ crk X` and
    `crk X ≤ 1024`. They delimit its base range and are part of what it states.
  - None of the four takes a named hypothesis.

### (c) The final clean build: PASS

- **`RESULTS.txt`.** It has 159 lines: `START`, 157 lines with `rc=0` and `ALLDONE`. The 157 names are exactly
  the 157 source modules, each once. The build ran from 01:09:46 to 01:16:52 UTC, and no module started before
  all the modules it imports had finished.
- **Per-module files.** There is one `.out` and one `.time` file per module.
  - All 157 `.time` files report `Exit status: 0`. All run the same Lean `v4.35.0` with
    `-DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false --threads=1`, writing into an output
    folder of this run, not that of the clean build.
  - Only `AxiomsCheck_PaperIIIAxioms.out` and `AxiomsCheck_PaperVIIIAxioms.out` are non-empty.
- **Axiom output.**
  - The `PaperVIII` output has 35 lines, each `[propext, Classical.choice, Quot.sound]`.
  - The `PaperIII` output has 161 lines: 156 with these three and 5 with `[propext, Quot.sound]` (`H12_strictMono`,
    `le_H12`, `H12_add_three_le`, `r0seq_le`, `defect_ge_of_threshold`).
  - No line contains `sorryAx`, and no other axiom occurs.
  - In both files the printed names match the `#print axioms` lines one-to-one and in order. The 35 are those of
    `src/AxiomsCheck/PaperVIIIAxioms.lean:5-39`, among them `base38_defect`, `coupled38`, `coupled38_anyField`
    and `sliceRank38`.
  - Both outputs are byte-identical to those of the first clean build of this version.
- **Sources.**
  - Checking `src/` with `sha256sum -c --quiet` against the source hash list (`SOURCES.sha256`) recorded with
    the final clean build (`logs/full/`) prints nothing and exits with code 0.
  - The list has 158 entries (157 `.lean` files and `DEPS.txt`). They equal the file set of `src/`, and no file in
    `src/` is newer than the list. The source hashes in the internal checksum list of the build agree with it.
  - So the final clean build ran on exactly the sources audited here.
- **`DEPS.txt`.** Its copy in the final clean build (`logs/full/`) is byte-identical to `src/DEPS.txt`, which
  matches the imports (see (a)).
- **Sanitization.** As in the clean build, the raw logs give absolute paths and name the build machine.
  - I applied the four substitutions of the packaging tooling to them in a separate read-only check. None of the
    316 files that it would ship keeps an internal string.
  - The packaging tooling checks the sources against the hash list of the build it is given. So it would refuse
    to pack the logs of the first clean build of this version with the current sources.

### (d) Documents: FAIL (one statement of the resolution)

Checked and accurate:
- **No named input is left.** No document mentions a named hypothesis as an input of `coupled38` and its forms.
  `H17Base'` occurs only in the resolution, as the hypothesis that was removed (line 65).
  - `FORMALIZATION.md:48-49,57` give "none" as the input of `coupled38`, its two forms and `base38_defect`.
  - Note 12 (`:151-156`) cites `PaperVII.logBound` "with no named input in the Paper VII Lean record".
    Differences, item 6 (`:182-184`) mentions no named input.
  - The release description (lines 36-38 and 54-59) and `NOVELTY.md:10` say "no named input". This matches the
    Lean of (b).
  - The note on `M(5) ≤ 7` and `M(8) ≤ 13`, no longer needed, is gone.
- **As in the paper.** In the proof of Theorem 1.2 (1) (`main.tex`, the sentence beginning "For the explicit bound
  at `α = 3/8`"), the paper takes the base range `1 ≤ t ≤ 15` from Paper III, Theorem 1.2 (1), and
  `16 ≤ t ≤ 1024` from Paper VII, Theorem 1.2 (1). `base38_defect` does the same, so "as in the paper" (the release
  description, line 37) is right. `LogMain.lean` and the description of the published Paper VII Lean record both
  call `logBound` Theorem 1.2 (1) and say that it has no named hypothesis.
- **Counts.** 102 = 18 + 10 + 37 + 21 + 14 + 2 (`FORMALIZATION.md:17-18`; the release description, lines 21-23
  and 98). 157 = 38 + 15 + 102 + 2 (`FORMALIZATION.md:208-209`). 29 Paper III modules (`FORMALIZATION.md:19`),
  counted over the whole import closure. 35 and 161 printed declarations.
- **DOIs.** `10.5281/zenodo.25508796` (`FORMALIZATION.md:16`; the resolution, line 56) is the DOI of version 1 of
  the published Paper VII Lean record; its concept DOI is `10.5281/zenodo.25508795`. The release description cites
  it through the placeholder `DOI_P7LEAN` (line 21). The release tooling fills that in as "Zenodo" followed by the
  DOI in backticks, so the backticks stay balanced. The other identifiers are unchanged.
- **Other statements.**
  - The sentence on `sorry`, `axiom`, `native_decide` and `set_option` (`FORMALIZATION.md:29-32`; the release
    description, lines 28-30) still holds with the six new or changed files. The only `set_option` in `src/` is
    `MLNC/TightSup.lean:14`, and there is no metaprogramming.
  - The 16 declarations of version 1 are named in `Main.lean:12-28`, and the 19 new ones are in the statements
    table (`FORMALIZATION.md:38-57`).
  - Against version 1, only `Main.lean`, `AxiomsCheck/PaperVIIIAxioms.lean` and `DEPS.txt` changed (the release
    description, lines 48-50).
  - The audits of the published record cover its new modules `PaperIIIBase` and `SmallRanks` (the release
    description, line 23).
  - No list contains a blank line.
- **The second re-verification.**
  - Its remaining problem is fixed. Lines 4-5 of the resolution now say that the fixes were to "the documents, the
    `lakefile.toml` and the shipped logs", as suggested.
  - Its minor point is fixed too. Line 51 now credits "the release tooling", which is where the DOI is filled in
    (it puts the bare DOI in place of `DOI_P8V1`), and no longer a template. The title of `CITATION.cff` ends with
    "(explicit bound)".
- **The rest of the resolution.** I checked again the parts that the update touches: the opening (lines 3-5),
  item 9 (line 39) and lines 43-52. They are accurate. "Applied without a source change" (line 5) refers to the
  fixes of the audit, which is right; the later source change is the subject of the last section.
- **The final section (lines 54-73), apart from the findings below.** These statements are accurate:
  - the publication and the DOI;
  - that the published `logBound` has no named input;
  - the four changed and two added files, byte-identical to the published ones;
  - that `Step2.lean` and `PolyStep.lean` are unchanged and the two copies unaffected;
  - the removal from the four theorems and the docstring updates;
  - the rebuild: 157 modules, no messages besides the axiom output, and the 35 declarations within the three
    axioms.

Findings:
1. **The final section of the resolution credits `NOVELTY.md` with content it does not have**
   (`AUDIT_RESOLUTION.md:68-69`).
   - It says that `FORMALIZATION.md`, `NOVELTY.md` and the release description "now state Theorem 1.2 (1) with no
     named input, count 102 included modules of the Paper VII record, and cite its DOI".
   - `NOVELTY.md` does the first ("all with no named input", line 10). It gives no module count and no DOI of the
     Paper VII Lean record.
   - Suggested: "`FORMALIZATION.md` and the release description now state Theorem 1.2 (1) with no named input,
     count 102 included modules of the Paper VII record and cite its DOI (the release description through a
     placeholder filled in at release); `NOVELTY.md` now says that all the formalized results have no named
     input." Alternatively, add the count and the DOI to `NOVELTY.md:12-14`.
2. **Minor: "the two new files import modules of the Paper III part"** (`AUDIT_RESOLUTION.md:61-62`). Only
   `PaperIIIBase.lean` imports one directly (`PaperIII.FinalForms`, line 6); `SmallRanks.lean` imports
   `PaperIIIBase`. Suggested: "the new file `PaperIIIBase.lean` imports `PaperIII.FinalForms`, from the Paper III
   part, which …". Not blocking.
3. **Minor: "which now call `PaperVII.logBound` without it"** (`AUDIT_RESOLUTION.md:65-66`). Only
   `base38_defect` calls it (`Coupled.lean:260`); the other three reach it through `base38_defect`. Suggested:
   "… and `sliceRank38`; `base38_defect` now calls `PaperVII.logBound` without it". Not blocking.
4. **Optional: "import 29 modules"** (`FORMALIZATION.md:18-19`). The included modules import one Paper III module
   directly, and 29 is the size of its import closure. "depend, through `PaperIII.FinalForms`, on 29 modules of
   the Paper III part" would be exact.

### (e) Public wording: PASS

`FORMALIZATION.md`, `NOVELTY.md`, the release description and the resolution contain:
- no word excluded by the wording rules;
- no absolute path;
- no internal name (machine, user, folder, tool or job name);
- no generic reference to AI developers.

The only placeholders are the four to be filled in later.

### Other observations

- **A correction to part (d) of the audit above.** It says that every axiom line lists all three axioms. In fact 5
  of the 161 `PaperIII` lines list only `propext` and `Quot.sound`, in both builds (see (c)). The conclusion, that
  every line stays within the allowed three, is unchanged.
- **Optional.** The section "Re-verification" of the resolution (lines 41-52) describes the corrections asked for
  by both re-verifications, but it names only the first. A sentence such as "The second re-verification found the
  second sentence of the opening still inexact; it is now corrected as suggested" would help a reader match it
  with the audit.

Update audit verdict: FAIL (the final section of the resolution, lines 68-69, says that `NOVELTY.md` counts the 102 included modules and cites the DOI of the published Paper VII Lean record, but it does neither; the included modules, the source change, the final clean build, the other statements of the documents and the wording are in order)

## Final check

Scope:
- the corrections of the four findings and of the optional observation of the update audit above, made in the
  resolution (`AUDIT_RESOLUTION.md`) and in `FORMALIZATION.md` (lines 16-20), checked against `NOVELTY.md`,
  `FORMALIZATION.md`, the release description (draft), `PaperVIII/Coupled.lean`, `PaperVII/PaperIIIBase.lean` and
  `PaperVII/SmallRanks.lean`;
- every statement of the resolution, and its final section against the final clean build (`logs/full/`) and
  the sources;
- the sources, and the public wording of the resolution and of `FORMALIZATION.md`.

Method:
- I built nothing, ran no Lean or Lake, and ran none of the project's tools. All checks are read-only: `cmp`,
  `diff`, `grep`, `sha256sum`, and small Python checks of my own, with scratch files in a separate folder.
- The composed public copy of the resolution (`AUDIT_RESOLUTION.public.md`) still holds the text that the update
  audit checked: its line references match that text. Against it, the resolution changed only in the new
  paragraph at lines 54-56 and in lines 65-67, 71-75 and 79-81 of the final section.
- No earlier copy of `FORMALIZATION.md` is kept. The references of the update audit to lines after 20 now point
  exactly one line further down (for example, the statements table is now at lines 39-58, and the module count of
  the build paragraph at lines 209-210), and those to earlier lines are unchanged. This fits the claim that only
  lines 16-20 changed, with one line added.
- Line numbers refer to the current files. The documents checked and `src/` did not change during this check
  (same SHA-256 hashes at its start and end).

### 1. The findings: all corrected

1. **The FAIL, on `NOVELTY.md`: corrected.** The resolution (lines 73-75) now says that `FORMALIZATION.md`,
   `NOVELTY.md` and the release description state Theorem 1.2 (1) with no named input, and that
   `FORMALIZATION.md` and the release description count 102 included modules of the Paper VII record and cite its
   DOI. It no longer credits `NOVELTY.md` with the count or the DOI. Each part checks:
   - `NOVELTY.md:7-10` lists the explicit bound of Theorem 1.2 (1) among the results, "all with no named input".
     It gives no module count and no DOI of the Paper VII Lean record.
   - `FORMALIZATION.md:49-50,58` give "none" as the input of `coupled38`, its two forms and `base38_defect`. Line
     18 counts "102 modules in all", and line 16 cites `10.5281/zenodo.25508796`.
   - The release description says "with no named input" (lines 36-38 and 54-59) and counts 102 modules (lines 21,
     43 and 98). It cites the DOI through the placeholder `DOI_P7LEAN` (line 21), which the release tooling
     replaces by "Zenodo" and the DOI in backticks. So the statement holds for the released description.
   - This follows the suggestion of the update audit, without its remark on the placeholder.
2. **Minor, the imports of the two new files: corrected.** The resolution (lines 66-67) now says that
   `PaperIIIBase.lean` imports `PaperIII.FinalForms` "(and through it 29 modules of the Paper III part)".
   - `PaperIIIBase.lean:5-6` imports `PaperVII.Statements` and `PaperIII.FinalForms`. `SmallRanks.lean:5-6`
     imports `PaperVII.LogArith` and `PaperVII.PaperIIIBase`, and no Paper III module.
   - Of the 102 included modules, only `PaperIIIBase.lean` imports a Paper III module directly.
   - The import closure of `PaperIII.FinalForms` in `src/`, read from `import` and `public import` lines and
     counting the module itself, has 29 modules, all under `PaperIII/`. It is exactly the Paper III part of the
     closure of `PaperVII.Step2`, `PaperVII.PolyStep` and `PaperVII.LogMain`, which has 131 = 102 + 29 modules.
   - That the published record includes this Paper III part in the same version was checked by the update audit.
     I repeated it: all 38 files under `PaperIII/`, the six new or changed files, `Step2.lean` and `PolyStep.lean`
     are byte-identical to those of the local copy of the published record, whose `SHA256SUMS` check passes for
     all 327 entries.
3. **Minor, which theorems call `PaperVII.logBound`: corrected.** The resolution (lines 70-72) now says that
   `base38_defect` calls `PaperVII.logBound` without the hypothesis, and that the other three use `base38_defect`.
   - `base38_defect` (`Coupled.lean:244`) is the only caller: `PaperVII.logBound p q X …` (`:260`), with no
     hypothesis argument.
   - `coupled38` calls `base38_defect` (`:301`), `coupled38_anyField` calls `coupled38` (`:336`), and
     `sliceRank38` calls `coupled38_anyField` (`:347`). So the last two use `base38_defect` through `coupled38`;
     "use" is right in that sense.
   - `hB` does not occur in `Coupled.lean`. In `src/`, `H17Base'` occurs only in the unchanged included modules of
     Paper VI: it is defined in the namespace `PaperVI` (`PaperVI/Exact1213.lean:30,63`) and named in a docstring
     of `PaperVI/H17.lean`. So `PaperVI.H17Base'` is the right name.
4. **Optional, "import 29 modules": corrected.** `FORMALIZATION.md:18-20` now says "(Through
   `PaperIII.FinalForms` they also use 29 modules of the Paper III part, which that record includes in the same
   version.)". With the count of item 2, this is exact. It is the suggested wording, with "use" in place of
   "depend on".
5. **Optional, naming the second re-verification: done.** The resolution (lines 54-56) now says that the second
   re-verification (verdict FAIL) found that the opening still said that the fixes were only to the documents,
   and that the sentence on the DOI credited the template rather than the release tooling, and that both are
   corrected above. This matches its problem 5 and the last point of its part 2. The update audit found both
   corrections made (lines 4-5 and 51).
   - Nit, not blocking: line 54 says "the opening sentence". The second re-verification found the opening
     sentence (line 3) accurate and placed the problem in the next sentence; "the second sentence of the opening"
     would match it exactly. Line 44 uses "the opening sentence" in the same loose sense for both sentences, which
     the update audit accepted.

### 2. The resolution: accurate, apart from the nit of item 5

- **Lines 1-53** are unchanged since the update audit, and the earlier checks found them accurate. I checked again,
  in the current files, the facts that they cite:
  - the 35 declarations (`FORMALIZATION.md:28-29`);
  - the two lists "Not formalized" (`FORMALIZATION.md:196-205`; the release description, lines 81-91);
  - Differences, item 7 (`FORMALIZATION.md:186-192`);
  - what the included modules provide (`FORMALIZATION.md:20-24`) and `NOVELTY.md:12-14`;
  - the three titles;
  - the `coupled_bound` row (`FORMALIZATION.md:53`; the hypotheses are at `Coupled.lean:203`);
  - the two new dependencies of the axiom-check entry (the release description, lines 48-50);
  - in the release tooling, the bare DOI in place of `DOI_P8V1` and the title of `CITATION.cff`.

  They still hold. No note on `M(5) ≤ 7` and `M(8) ≤ 13` is left in the documents, as item 9 says.
- **Lines 54-56:** see item 5 of part 1.
- **The final section (lines 58-81)** is accurate:
  - The publication and the DOI (line 60) are unchanged since the update audit, which checked them. A local note
    on the publication also gives `10.5281/zenodo.25508796` for version 1.
  - `PaperVII.logBound` has no named input (lines 61-62). It is `theorem logBound [Infinite K] : LogBound K`
    (`LogMain.lean:110`). The only section variables are `{K : Type*} [Field K]` (`:24`), and there is no
    `include`.
  - The changed files (lines 64-65). Against the source hash list of the first clean build of this version, that of
    the final clean build (`logs/full/`) changes, among the included modules, exactly `LogArith`, `LogBound`,
    `LogMain` and `Statements`, and adds exactly `PaperIIIBase` and `SmallRanks`. The only other changes are
    `DEPS.txt`, `Coupled.lean` and `Main.lean`, and no entry is removed. For the byte identity, see item 2 of
    part 1.
  - Lines 66-67: see item 2 of part 1.
  - Lines 68-69: `Step2.lean`, `PolyStep.lean`, `StepLink.lean` and `TCap.lean` have the same hashes in both
    lists.
  - Lines 70-72: see item 3 of part 1. The docstrings of the module (`Coupled.lean:20-22`), of `base38_defect`
    (`:242-243`) and of the three theorems (`:294-295`, `:330-331`, `:340-341`) cite `PaperVII.logBound` or say
    "with no named input".
  - Lines 73-75: see item 1 of part 1.
  - The rebuild (lines 77-78):
    - `RESULTS.txt` has 159 lines: `START`, 157 lines with `rc=0` and `ALLDONE`. The 157 names are exactly the
      157 `.lean` files of `src/`.
    - All 157 `.time` files report `Exit status: 0`, and all write into the output folder of this build.
    - Only the two axiom-check outputs are non-empty, and each of their lines is a `#print axioms` result.
    - The `PaperVIII` output has 35 lines. They match the `#print axioms` lines of
      `AxiomsCheck/PaperVIIIAxioms.lean` one-to-one and in order, among them `base38_defect`, `coupled38`,
      `coupled38_anyField` and `sliceRank38`. Each is `[propext, Classical.choice, Quot.sound]`.
    - The `PaperIII` output has 161 lines: 156 with these three axioms and 5 with `propext` and `Quot.sound`. No
      line contains `sorryAx`.
    - So "157 modules, no compiler messages apart from the `#print axioms` output" and "the 35 checked
      declarations depend only on `propext`, `Classical.choice` and `Quot.sound`" are right.
  - The account of the update audit (lines 78-81) is right. It found one inexact statement in that section
    (finding 1, on `NOVELTY.md`) and three looser ones (findings 2-4, the last of them on `FORMALIZATION.md`).
    All four are corrected (part 1).

### 3. Sources: PASS

- Checking `src/` with `sha256sum -c --quiet` against the source hash list (`SOURCES.sha256`) recorded with the
  final clean build (`logs/full/`) prints nothing and exits with code 0.
- The list has 158 entries (157 `.lean` files and `DEPS.txt`). They equal the file set of `src/`, and no file in
  `src/` is newer than the list.
- So the sources are those checked by the update audit and compiled in the final clean build.

### 4. Public wording: PASS

The resolution and `FORMALIZATION.md` contain:
- no word excluded by the wording rules;
- no absolute path;
- no internal name (machine, user, folder, tool or job name);
- no generic reference to AI developers.

They also contain none of the strings that the composing and packaging steps reject.

### Other observations

- **The public copies must be composed again.** The composed public audit and resolution (`AUDIT.public.md`,
  `AUDIT_RESOLUTION.public.md`) predate the update audit and these corrections. The public resolution still has
  the old final section, with the statement on `NOVELTY.md`. The packaging tooling ships these two files, so they
  must be composed again before packaging.
- Applying the substitutions and checks of the composing step, in memory, to a copy of this file that includes
  this section fails no check.

Final check verdict: PASS


---

# Part 3: version 2, second stage

# Audit of version 2, second stage: Paper VIII, Theorem 1.2 (2)–(3)

Scope:
- the eight new modules `src/PaperVIII/{Partition,Lift,Core2,Chain2,Thr39,Final39,Coupled39,Partition39}.lean`;
- the new theorem `step_gen2` in `src/PaperVIII/StepGen.lean` (`:198-339`; the rest of the file is byte-identical
  to the audited candidate);
- the changed files `src/PaperVIII/Main.lean` (docstring), `src/AxiomsCheck/PaperVIIIAxioms.lean` and
  `src/DEPS.txt`;
- the two newly vendored modules `src/Bridge/{Encode,Main}.lean`, and the byte identity of all 104 included
  modules of the Paper VII Lean record and of the 38 `PaperIII` modules;
- the first clean build of this stage (its logs are not shipped);
- the documents `FORMALIZATION.md`, `NOVELTY.md` and the release description, in their pre-release form.

Everything audited in Part 2 (the first stage of version 2) was checked only for being unchanged.

Sources and method:
- Paper VIII, `main.tex`, read as text. The printed display numbers were taken from `pdftotext` of `main.pdf`:
  (1) the threshold of Theorem 1.1; (2) the bounds on `t`; (3), (4) the bounds on `Δ_{R'}`, `Δ_{Q_R}`; (5) the lower
  bound on `u₁ + v₁`; (6), (7) the bounds on `g(v₁)`, `g(u₁)`; (8) the four auxiliary conditions; (9) the threshold
  of part (1); (10) `t < t_cap(r)`; (11) the three conditions of part (2); (12) the two endpoint inequalities.
- Paper III, `main.tex`, lines 65, 72–79 and 171–189, for `M(r)`, `MRk`, `CR`, `PR`, `δ_M` and its Theorem 1.3.
- The published Paper VII Lean record (local read-only copy): its `lean/` tree, `SHA256SUMS` and description.
- The version-1 sources of this record (the version-1 tarball, extracted into a scratch folder) and the audited
  sources of the first stage of version 2.
- I built nothing and ran no Lean or Lake. All checks are read-only: `diff`, `cmp`, `sha256sum`, `grep`, and Python
  tools of my own, kept in a scratch folder outside the source tree:
  - exact rational arithmetic (`fractions`) for every numeric inequality;
  - 60-digit `decimal` arithmetic for real values;
  - a `DEPS.txt`/import checker, an import-closure computation and a log checker.
- I re-derived every mathematical step listed in part (b) by hand. That the Lean steps compile I take from the
  clean build, which I checked (part (d)).

---

## (a) Statements: PASS

### The final theorems and all their hypotheses

| Lean | Conclusion | Every hypothesis |
|---|---|---|
| `coupled39` (`Coupled39.lean:193-195`) | `ncrk X + (1/2) (crk X)^{39/100} ≤ 2 crk X` | `K : Type*`, `[Field K]`, `[Infinite K]`; `p q : Type` with `Fintype`, `DecidableEq`; `X : Submodule K (Matrix p q K)` |
| `coupled39_anyField` (`:208-211`) | `ncrk L + (1/2) r^{39/100} ≤ 2r`, `r = crk (bc (AlgebraicClosure F) L)` | `F : Type*`, `[Field F]`; `p q : Type` with `Fintype`, `DecidableEq`; `L : Submodule F (Matrix p q F)` |
| `sliceRank39` (`:218-221`) | `sliceRank T + (1/2) r^{39/100} ≤ 2r`, `r = genRank (AlgebraicClosure F) T` | `F : Type*`, `[Field F]`; `a b c : Type` with `Fintype`; `DecidableEq b`, `DecidableEq c`; `T : a → b → c → F` |
| `defect_le39` (`Partition39.lean:25-27`) | `ncrk X + (1/2) (crk X)^α ≤ 2 crk X` | `[Infinite K]`, `0 < α`, `α ≤ 39/100`, `X` as for `coupled39` |
| `deltaM39` (`Partition39.lean:42`) | `(1/2) r^{39/100} ≤ PaperIV.deltaM r` | `r : ℕ`, `2 ≤ r` |
| `deltaM_half39` (`:50-51`) | `(1/2) r^α ≤ PaperIV.deltaM r` | `0 < α`, `α ≤ 39/100`, `2 ≤ r` |
| `pr39` (`:60-66`) | `(d = 2 → PR M ≤ 4 CR M − (1/2) (CR M)^{39/100}) ∧ (3 ≤ d → PR M ≤ 2^d CR M − (1/2) d (CR M)^{39/100})` | `F : Type`, `[Field F]`, `[Fintype F]`, `[DecidableEq F]`; `d : ℕ`, `n : Fin d → ℕ`; `a b : Type` with `Fintype`, `DecidableEq`; `M : Matrix a b (MvPolynomial (PaperIV.Var n) F)`; `IsMdMatrix M`; `2 ≤ CR M`; `MRk M = CR M` |
| `deltaM38` (`Partition.lean:105`) | `(2/3) r^{3/8} ≤ PaperIV.deltaM r` | `2 ≤ r` |
| `deltaM_half` (`:112-113`) | `(1/2) r^α ≤ PaperIV.deltaM r` | `0 < α`, `α ≤ 3/8`, `2 ≤ r` |
| `pr38` (`:122-128`) | as `pr39`, with `2/3` and `3/8` | as `pr39` |

- No theorem takes a `Prop`-valued argument besides the conditions listed, which are part of what it states. The
  type-class arguments are `Field`, `Infinite`, `Fintype` and `DecidableEq`. This is what the documents claim
  ("none" in the inputs column of `FORMALIZATION.md:60-72`).
- The exponents are `Real.rpow`. At `crk = 0` the bounds read `ncrk ≤ 0` (resp. `SR ≤ 0`), which is true, so
  "every `r ≥ 0`" faithfully extends the paper's "every `r ≥ 1`".

### Comparison with Theorem 1.2 (2)–(3) (`main.tex:107-125`)

- **(2), explicit bound.** `coupled39` at `K = F̄` bounds every space with `crk = r` over `F̄`, hence `M(r)`.
  - `coupled39_anyField` uses `crk` over `F̄`, as the paper's `crk(L)` requires. Its `ncrk L` is the minimal
    compression size over `F`. That is at least the size over `F̄` (and equal to it by Paper III, Lemma 2.1), so the
    Lean form implies the paper's.
  - `sliceRank39` uses `r = max_{x ∈ F̄^a} rank M(x)`, as in `main.tex:83`.
- **(2), existence of `c(α)`.** `defect_le39` gives `c(α) = 1/2` for every `α ∈ (0, 39/100]`, over every infinite
  field. This covers the `M(r)` part of the existence claim of (1), since `α_{2A}* = 0.3843586… < 0.39` (bisection
  at 50 digits), and that of (2) on `(0, 39/100]`. It does not cover `39/100 < α < α₂* = 0.3948863…`, and the
  slice-rank and every-field forms are not stated for general `α` (see (e), finding 3).
- **(3), first claim.** `deltaM38` (`c = 2/3` at `α = 3/8`) and `deltaM39` (`c = 1/2` at `α = 39/100`) are the
  instances the paper substitutes into Paper III, Theorem 1.3 (2) (`main.tex:435`). `deltaM_half` and
  `deltaM_half39` give `c = 1/2` for smaller `α`. All are for `r ≥ 2`, as in the paper.
- **(3), partition-rank bounds.** `pr38` and `pr39` state exactly the four displayed bounds (`main.tex:121-124`), for
  `d = 2` and `d ≥ 3`, `r = CR(M) ≥ 2`, over a finite field with `MRk_F(M) = r`.
  - The case of an infinite field is not formalized. The documents say so.
  - The theorems are for `F, a, b : Type`. The documents mention only `F : Type` (see (e), finding 6).

### The definitions

- `crk`, `ncrk`, compressions (`PaperIII/Defs.lean:28-38`) are textually identical to `TensorRanksII`'s
  (`NcrkDefs.lean:35-49`). The `rfl` transfer lemmas audited for the previous candidate still apply.
  - `bc` is the `K`-span of the images (`PaperIII/AnyField.lean:39-41`).
  - `pencil`, `sliceRank` and `genRank` (`PaperIII/SliceRank.lean:38-53`) are unchanged since version 1.
  - `IsSlice` covers the three modes. `genRank K T` is `sSup` over `x : a → K` of `rank (Σ xᵢ Tᵢ)` over `K`.
- `PaperIV.Mmax r` (`PaperIV/Thm13PR.lean:40-43`) is the `sSup` of `TensorRanksII.ncrk L` over algebraically closed
  `K : Type`, finite index types `m n : Type` and spaces `L` with `crk L = r`.
  - The set is non-empty and bounded (`ncrk ≤ 2 crk`), so this is a maximum.
  - Upper bounds on it go through `csSup_le'`, which needs neither property.
  - Paper III's `M(r)` (line 65) is the maximum over all fields. The module docstring (`Thm13PR.lean:15-28`)
    explains why algebraically closed `K : Type` suffice, and states that this identification is a remark and is
    not formalized.
- `PaperIV.deltaM k` (`Thm13PR.lean:46-48`) is `2k − sup_{(x,y) ∈ [0,k]², x+y ≤ k} (min(k, M x) + min(k, M y))`.
  The natural subtraction is exact, since the supremum is at most `2k`. This is Paper VIII, line 117, and Paper III,
  line 180.
- The other definitions of `PaperIV/MultilinDefs.lean` are Paper III's (lines 72, 76–78):
  - `IsMdMatrix` (`:50-51`): every entry is weighted-homogeneous of degree 1 for each mode weight;
  - `CR` (`:187-188`): the rank over `FractionRing F[x]`;
  - `MRk` (`:196-198`): `max_p rank_F M(p)` over finite `F`;
  - `PR` (`:204-217`): the least `R` with `M = Σ u_t v_tᵀ`, `u_t` multilinear in `S_t ⊆ [d]`, `v_t` in
    `[d] ∖ S_t`.
- `gpow c α x = c x^α` (`StepGen.lean:22`) and `PaperVII.gF c α t = c t^α` (`PaperVII/PolyStep.lean:24`).
- `Realizes K c n` means that some space of `Fin p × Fin q` matrices has `crk = c` and `ncrk ≥ n`
  (`CoreLemmas.lean:24-25`). `PaperVII.Realized K c s` means that some space has `crk = c` and `ncrk = s`
  (`PaperVII/MasterAbs1.lean:26-27`).

### Findings

No finding.

Informational: `deltaM38`, `deltaM39`, `deltaM_half` and `deltaM_half39` are statements about `PaperIV.deltaM`, that
is about the supremum over algebraically closed fields in `Type`. Its identification with Paper III's `M(r)`, over
all fields, is the unformalized remark of the included Paper IV module.
- The partition-rank bounds `pr38` and `pr39` do not depend on it: they are stated with `PR` and `CR` directly.
- The bound behind the `δ_M` statements (`coupled38`, `coupled39`) holds over every infinite field in every universe.
- For the wording, see (e), finding 5.

---

## (b) Proofs: PASS

### The lift and the uniqueness hypothesis (`lift_bound`, `Core2.lean:50-327`)

**Setting.**
- `ψ_Q(L)` is `Q̃ = [[P_Q, Q_Q], [R_Q, 0]]` in normal form, with `k_Q = r_Q`.
- `σ ∘ R_Q(ψ_Q B) = sh B`, where `sh B : K^{r_Q} → K^{r_R}` is the shared block `R_{Q,1}`. `σ` is surjective, and
  its kernel corresponds to the `ε` rows of `R_{Q,2}`.
- `(U₁, Y₁)` is a minimal compression of `L.map sh` with `q₁ = codim U₁` largest (`exists_max_min_comp`, `:25`).
  The set of codimensions of minimal compressions is non-empty and bounded by `dim`, so its `sSup` is attained.
- `R'_{1,u} = jY⁻¹ ∘ sh ∘ jU : K^{dim U₁} → K^{p₁}` with `p₁ = dim Y₁`.
  - Its `crk` is `u₁`, because `jY` is injective (`hrank`).
  - Its `ncrk` is `p₁`: `≤` by the compression `(⊤, ⊤)`; `≥` by `lncrk_restrict_ge` and carrying a compression
    through `jY`.
  - `Q₀` is its transpose, a space of `dim U₁ × p₁` matrices, with `crk Q₀ = u₁` and `ncrk Q₀ = p₁ =` the number of
    columns.

**Uniqueness (`huniq`, `:177-206`).**
- Let `(U_Q, Y_Q)` be a compression of `Q₀` with `dim Y_Q ≥ 1` and size `dim Y_Q + (p₁ − dim U_Q) ≤ p₁`.
- `mulVec_perp_of_tr` gives `R'_{1,u}(perp Y_Q) ⊆ perp U_Q`. Hence `(jU(perp Y_Q), jY(perp U_Q))` is a compression
  of the shared block.
- Its size is `(p₁ − dim U_Q) + q₁ + dim Y_Q ≤ p₁ + q₁ = lncrk`, so it is minimal. Its codimension is
  `q₁ + dim Y_Q > q₁`, which contradicts the maximality of `q₁`.
- This is item (i) of the paper (`main.tex:400`) in subspace form. So all four hypotheses of
  `PaperVII.master_abstract` hold for `1 ≤ u₁ < p₁`: `1 ≤ crk`, `crk < ncrk`, `card n = ncrk` and `huniq`.

**Which compression is lifted.**
- It is the compression `(U_Q, Y_Q)` in the last conjunct of `master_abstract`: `dim Y_Q = u₁ + a`,
  `p₁ − dim U_Q = b`, and some `X ∈ Q₀` has `(u₁ − b) + σ ≤ dim X(U_Q)`. This is the `(k + a, b)`-compression of
  Proposition 2.2 (2) that the four-line chain uses.
- It becomes the compression `(jU(perp Y_Q), σ⁻¹(jY(perp U_Q)))` of the `R` block of `Q̃` (`hRU'`, `:224`).
  - The complement is `C' = C₁ ⊔ jU(C_Y)` (`isCompl_lift`), with `dim C' = q₁ + u₁ + a` (`hdimC'`, `:235`).
  - `σ⁻¹(…)` contains `ker σ`, so all `ε` rows of `R_{Q,2}` are covered, as in the paper.

**The bound.**
- `lcrk_resR_le` gives `c₄' + crk(Q_Q) + 2 crk([R|_{C'}]_{Y''}) ≤ r_Q + dim C'`, where `c₄'` is the `crk` of the
  residual. `ncrk_le_add_lncrk_resR` gives `n_Q − r_Q ≤ ncrk(res)`. Both lemmas were audited for the previous
  candidate.
- `hlow` (`:251-320`): take a point `B` that is generic both for `φ₁` (`C₁ → K^b/σ⁻¹(Y₁)`, of `crk v₁`) and for
  `φ₂` (`B ↦ Q₀(B)|_{U_Q}`), by `exists_generic_lin2`. Apply `finrank_map_sup_ge` with `Z₀` the image of
  `σ⁻¹(Y₁)`; `R_Q(U₁) ⊆ σ⁻¹(Y₁)` gives `f(jU(C_Y)) ⊆ Z₀`.
  - The `C₁` part modulo `Z₀` has the rank of `φ₁(B)`: the kernels agree because `Y'' ⊆ σ⁻¹(Y₁)`.
  - The `jU(C_Y)` part has the rank of `C_Y → K^{p₁}/perp U_Q`. `finrank_restrict_perp` identifies this with
    `dim Q₀(B)(U_Q)`.
  - So `crk([R|_{C'}]_{Y''}) ≥ v₁ + (u₁ − b) + σ`.
- The conclusion is `c₄' + c_{QQ} + 2(v₁ + (u₁ − b) + σ) ≤ r_Q + (q₁ + (u₁ + a))`.
  - This is item (iii), `q₁' + u ≥ 2(v₁' + crk Q_{0,12}) − Δ_{R'}`, with `u = u₁ + a` covered rows.
  - `c₄'` takes the place of `r_{min,Q}`, as documented in Differences, item 2.

**The four lemmas of `Lift.lean`** are correct:
- `:27`: `(N y)·u = y·(Nᵀ u)`;
- `:49`: the kernel is `C ∩ perp Z` with `Z = Nᵀ(U) ⊆ Y`. Since `C + perp Z = V`, its dimension is `dim C − dim Z`;
- `:91`: `[f(C₁)] ⊆ S/Z₀` and `f(C₂) ⊆ S ∩ Z₀`;
- `:107`: the standard complement argument.

**`core_numbers2` (`:329`).**
- The first part of its conclusion equals that of `core_numbers` (`Core.lean:65-72`) line by line; the last line
  ends in `∧` instead of `:= by`. So `step_gen2` receives the same numbers as `step_gen`.
- The added conjunct is `lift_bound`, applied with the same `jU`, `jY`, `σ` and `sh`. `hv₁` shows that the two
  expressions of `v₁` agree.

### `step_gen2` (`StepGen.lean:198-339`)

With `W = c r^α = u r` and `2r < n_L + W`:
1. `n_Q, n_R > r − W`.
2. **Step 1** is as in `step_gen`: `n_Q + yW < 2r_Q` (`E_bound_gen`, `y = ((1 − u)/2)^α`). Hence
   `T ≤ r − 2r_Q < (1 − y)W`, `2r_Q ≤ r − T` and `2r_R ≤ r + T`.
3. **Display (6).**
   - `N_Q = n_Q − r_Q > r/2 − W = 2β_Q r`.
   - Both `c_{QQ}` and `min(c₄, r_Q)` satisfy `N_Q + x_Q W < 2m`. For `min(c₄, r_Q) = r_Q` this uses
     `n_Q + g(r_Q) ≤ 2r_Q`.
   - With `q₁ + g(v₁) ≤ 2v₁` and `min(c₄, r_Q) + c_{QQ} + 2v₁ ≤ r_Q + q₁`:
     `2v₁ − q₁ ≤ r_Q − min − c_{QQ} < 2r_Q − n_Q − x_Q W < (1 − x_Q)W − T = AW − T`.
   - The same estimate with `c₄'` in place of `c₄` gives the third conjunct.
4. **Display (7).** `N_R > r/2 − (3/2)W` (using `T < W`), and in the same way `2u₁ − p₁ < BW + T`.
5. **Display (5).** `u₁ + v₁ ≥ (p₁ + q₁)/2 > (r_R − W)/2 > r/4 − (3/4)W = β_R r`.

All five conclusions are correct. The induction hypothesis is applied only at indices `< r`.

### `chain4` (`Chain2.lean:18-27`)

Put `A = (k − b) + σ + c₂₁' − r_{QQ}`. Then the nonnegative combination
- `hD`, `hpc`, `hnB`, `hsub`: 1;
- `hF`, `hlift`, `hB1`: 2;
- `hA1`: 3;

together with the negated goal sums to `0 < 0`. Explicitly:
`0 < k + p_c + n_B − q_s ≤ 5k − q_s − 6r_{QQ} + 2D − 2g(k − r_{QQ}) − g(c₁₂' + A)
≤ 4(2k − q_s) + 2D − 3g(r_{QQ}) − 2g(k − r_{QQ}) − g(c₁₂' + A)`.
This is Paper VII's four-line chain, with the lifted inequality `2((k − b) + σ) ≤ k + a + D` and the subadditivity
step copied from `PaperVII/PolyStep.lean:224-226`.

### `fin39_pre`, `fin39_bounds`, `final39` (`Final39.lean:40`, `:81`, `:174`)

**`fin39_pre`.**
- From (10): `5T < (4 + γ − h₀)W ≤ 0.7596 W`, so `T ≤ 0.15192 W ≤ 0.152 W`.
- `v^α W = g(v₁) ≤ 2v₁ − q₁ < AW − T ≤ 0.4191 W`, so `v < 0.1076`.
- `w^α W = g(u₁) ≤ 2u₁ − p₁ < (B + t)W ≤ 0.5718 W`, so `w < 0.2386`.
- `v + w > β_R` is (5).

**`fin39_bounds`.** Put `X = (B + t)u ≤ (0.4198 + 0.152)(0.00313) = 0.0017897 ≤ 0.0018`.
- `2r_{QQ} ≥ p₁ − u₁ = u₁ − (2u₁ − p₁) > (w − X)r`. Likewise `2(u₁ − r_{QQ}) ≥ a + b > p₁ − u₁ > (w − X)r`.
- `w − X > 0.14 − 0.0018 = 0.1382`, so `((w − X)/2)^α ≥ 0.069^α ≥ 0.352`, and `2 · 0.352 = 0.704 > 0.5718 ≥ B + t`.
  With `a + b ≤ 3u₁ − p₁ − g(r_{QQ}) − g(u₁ − r_{QQ})` this gives `a + b < u₁`, so `b < u₁`.
- `c₁₂' + arg ≥ 2c₁₂' + 2c₂₁' + (u₁ − b) − r_{QQ} ≥ p_c + q_c + (u₁ − b) − r_{QQ} ≥ p₁ − u₁ − r_{QQ} > (w − 3X)r/2`.
- `PaperVII.g_ge` turns each lower bound `m ≥ x r` into `g(m) ≥ x^α W`.

This is item (iv), `main.tex:411-415`.

**`final39`.**
- `1 ≤ u₁` holds since `w > 0.14`, and `u₁ < p₁` since `2u₁ − p₁ < Xr < u₁`.
- The data of Proposition 2.2 pass through the induction hypothesis (`F_mono` for `a + b` and `n_B`, which needs
  `c ≤ 1`). Every index fed to the hypothesis is `< r`.
- `D = (r_Q − (min(c₄', r_Q) + c_{QQ})) − (2v₁ − q₁)`.
  - The lifted inequality gives `2((u₁ − b) + σ) ≤ u₁ + a + D`, using `min ≤ c₄'`.
  - `D < AW − T − g(v₁) = (A − t − v^α)W`.
- `chain4` then gives `2v^α + 5((w − X)/2)^α + ((w − 3X)/2)^α < 2A + 4B + 2t`, the unnumbered display at
  `main.tex:421`.

### `contra39`, `thr39`, `v_lt_39`, `w_lt_39`, `u_le_39`, `half39_le` (`Thr39.lean`, `Coupled39.lean:179`)

**`contra39`.**
- `v > 0.2476 − 0.2386 = 0.0090`. The two decreasing terms are at least their values at `w = 0.2476 − v` and
  `X = 0.0018` (`Real.rpow_le_rpow`; both bases are nonnegative since `v < 0.1076`).
- `φ(x) = 2x^α + 5((0.2458 − x)/2)^α + ((0.2422 − x)/2)^α` is concave on `[0, 0.2422]`:
  `Real.concaveOn_rpow`, and `concaveOn_rpow_half_sub` (concavity of `t^α` composed with an affine map).
- `[0.0090, 0.1076]` lies inside `[0, 0.2422]`, so `ConcaveOn.min_le_of_mem_Icc` gives
  `φ(v) ≥ min(φ(0.0090), φ(0.1076)) ≥ 2.925`.
- The right side is at most `2.8214`. The Lean margins are `0.1036` and `0.1256`. The true values of this `φ` are
  `2.92667` and `2.95092`.

**`u_le_39`.** `(c r^{39/100})^{100} = c^{100} r^{39} ≤ 2^{−100} r^{39} ≤ 0.00313^{100} · 4096^{61} · r^{39} ≤ (0.00313 r)^{100}`.
The key fact holds exactly, with ratio `0.00313 · 4096^{0.61}/0.5 = 1.000262`. The true value at `r = 4097`,
`c = 1/2` is `u = 0.0031287`.

**`half39_le`.** `t^{39/100} = t^{3/8} t^{3/200}` (`3/8 + 3/200 = 39/100`), and `t^{3/200} ≤ 4/3` because
`4096³ ≤ (4/3)^{200}`. The paper's bound `(4/3)^{200/3} = 2.134 · 10⁸` is also right.

**Every numeric inequality**, checked exactly:

| Lean fact | Exact check | True value |
|---|---|---|
| `0.7621^100 ≤ 0.498435^39` (`((1 − u)/2)^α`, so `γ ≤ 0.2379`) | true | `0.7621972` |
| `0.2379^100 ≤ 0.0252^39` (`η = γ^{100/39} ≤ 0.0252`) | true | `0.0251774` |
| `0.5802^100 ≤ 0.2476525^39` (`β^α`, also `((1 − 3u)/4)^α`) | true | `0.5802280` |
| `0.5773^100 ≤ 0.2445225^39` (`(β − u)^α`) | true | `0.5773569` |
| `0.5809^100 ≤ 0.248435^39` (`((1 − 2u)/4)^α`) | true | `0.5809423` |
| `0.55^100 ≤ 0.235^39`, with `β − η/2 ≥ 0.2350525`; `2 · 0.55 > 1` | true | `0.5684817` |
| second condition of (8): `1.5 · 0.0252 = 0.0378 ≤ 0.2445225` | true | |
| `h₀ ≥ 5 · 0.5802 + 0.5773 = 3.4783`; `A ≤ 0.4191`; `B ≤ 0.4198`; `β ≥ 0.2476` | equalities, and `0.2476525 ≥ 0.2476` | |
| `0.4191^100 ≤ 0.1076^39` (`v_lt_39`) | true | `0.4191860` |
| `0.5718^100 ≤ 0.2386^39` (`w_lt_39`) | true | `0.5718623` |
| `0.352^100 ≤ 0.069^39` (`fin39_bounds`; also `contra39` at `0.0691`) | true | `0.3524935`, `0.3526927` |
| `0.159^100 ≤ 0.009^39`, `0.435^100 ≤ 0.1184^39`, `0.432^100 ≤ 0.1166^39` | true | `0.1592776`, `0.4351181`, `0.4325262` |
| `0.419^100 ≤ 0.1076^39`, `0.349^100 ≤ 0.0673^39` | true | `0.4191860`, `0.3490807` |
| `φ(0.0090) ≥ 2(0.159) + 5(0.435) + 0.432 = 2.925` | `117/40` | |
| `φ(0.1076) ≥ 2(0.419) + 5(0.352) + 0.349 = 2.947` | `2947/1000` | |
| right side `≤ 2(0.4191) + 4(0.4198) + 2(0.152) = 2.8214` | `14107/5000` | |
| `(1/2)^100 ≤ 0.00313^100 · 4096^61` (`u_le_39`), `4096³ ≤ (4/3)^200` (`half39_le`) | true | |

The bounds are uniform in `u`:
- `γ`, `A` and `B` increase with `u`, while `h₀` and `β` decrease with `u`.
- So their values at `u = 0.00313` are the worst case: `γ = 0.2378028`, `h₀ = 3.4784967`, `A = 0.4190577`,
  `B = 0.4197720`, `t_cap = 0.1518612`.
- The Lean compares through `pow_le_pow_left₀` at that endpoint, which is valid for every smaller `u`.

### The induction (`coupled39_step`, `coupled39_fin`, `coupled39`)

- **`coupled39_step` (`Coupled39.lean:29`).**
  - It sets `u = c r^{39/100}/r`, takes `u ≤ 0.00313` from `u_le_39` and the first three conditions of (8) from
    `thr39`.
  - `N = ncrk L − r` and `r_min` (`Nat.find`) have the two properties used by Paper VII's chain, by the argument
    audited for `coupled_step`.
  - `core_normalized_link` and `tcap_bound` give (10) (`:94`, `:112`). `core_numbers2` is applied to the same `L`
    (`:130`), and `hRR` (`:131`) identifies the two values of `r_R`, so `T` is the same number in (10) and in
    `step_gen2`.
  - `step_gen2` is applied once with `c₄` and once for every `c₄'`; `final39` closes the step (`:138`).
- **`coupled39_fin` (`:143`).** Strong induction on `crk`:
  - `crk = 0` gives `ncrk = 0` and `0^{39/100} = 0`;
  - `crk ≤ 4096` is the base range;
  - otherwise it takes `exists_normal_form`, transposes if `crk Q > crk R`, and applies `coupled39_step`.
- **`coupled39` (`:193`).** The base range comes from `coupled38` and `half39_le`, and `realizes_mat` transfers the
  result to arbitrary finite index types. `coupled39_anyField` adds `ncrk_le_ncrk_bc`, and `sliceRank39` adds
  `genRank_eq_crk` and `sliceRank_le_ncrk`, as for the bounds with exponent `3/8`.

### Paper and Lean: agreement and documented differences

- **The paper's decimals at `r₀ = 4097`, `c = 1/2`** (`main.tex:426`) are correct:
  - `u₀ = 0.0031287`, `t_eff = t_cap = 0.1518599`, `A = 0.4190571`, `B = 0.4197711`, `β_R = 0.2476535`;
  - `v_lo,0 = 0.0093008`, `v_hi,0 = 0.1075152`, `w_min = 0.1401383`;
  - (11): `w_min − 3(B + t_eff)u₀ = 0.1347729 > 0.134` and `2((w_min − (B + t_eff)u₀)/2)^α − (B + t_eff) = 0.1340524 > 0.134`;
  - (12): margins `0.1088653 > 0.1088` and `0.1306598 > 0.1306`;
  - (8): `β₀ − u₀ − 1.5η₁ = 0.2068`, `2(β₀ − η₁/2)^α − 1 = 0.1371`, `0 < t_eff < A`.

  The roots are `α_{2A}* = 0.3843586`, `α_vlo0 = 0.3960486` and `α₂* = 0.3948863`.
- **Uniform interval.** The Lean interval `[0.0090, 0.1076]` contains the paper's `[v_lo,0, v_hi,0]`.
- **Differences, items 8–9**, are accurate:
  - the lift is the residual inequality for the `R` block of `Q̃`, with the complement and the generic-point
    rank bound described above;
  - display (12) is replaced by the uniform `φ` with `β₀ = 0.2476` and `X₀ = 0.0018`, valid for every
    `u ≤ 0.00313`, in place of the comparison with `r₀ = 4097`.
- **Notes 14–19** describe the code correctly; see (e) for wording.

### Findings

No finding.

---

## (c) Vendored and included modules: PASS

**Byte identity.**
- `sha256sum -c SHA256SUMS` in the Paper VII record passes for all 327 entries.
- All 104 included modules match the files of the same paths under `lean/` of that record, by `cmp` and by their
  `SHA256SUMS` hashes. I checked every one, not a sample.
- The 104 are 18 in `PaperVII/`, 10 in `TensorRanksII/`, 37 in `MLNC/`, 21 in `PaperIV/`, 14 in `PaperVI/` and 4
  in `Bridge/`.
- The new `Bridge/Encode.lean` (`2d41010e…`) and `Bridge/Main.lean` (`94b80f20…`) have the record's hashes.
- The 38 `PaperIII` modules and `AxiomsCheck/PaperIIIAxioms.lean` are byte-identical to the record's copies.

**Exactly what is needed.**
- All 104 included modules are in the import closure of the 23 `PaperVIII` modules.
- `PaperVIII` imports five of them directly: `PaperVII/{Step2,PolyStep,LogMain,MasterAbs}` and `Bridge/Main`.
- Only `PaperVII/PaperIIIBase.lean` imports a Paper III module, and the closure of `PaperIII.FinalForms` is 29
  modules, so "29 modules of the Paper III part" (`FORMALIZATION.md:19`) still holds.
- The 12 record files not included are:
  - `PaperIV/{Cdq,Table2,Thm13Part2}`, `PaperVI/{InstCert,Instanton}`;
  - `PaperVII/{Final,PRBound,PolyExplicit,PolyGeneral,PolyMain}`;
  - the two axiom checks of Papers VI and VII.

**`DEPS.txt`.**
- It has 167 entries, one per `.lean` file. For each file, the entry equals its list of local `import` lines, in
  order (`import` and `public import` both read). Every listed dependency exists.
- The new lines are correct. For example, `PaperVIII/Final39.lean` lists `Chain2`, `Thr39`, `StepGen`, `Core2`, and
  `PaperVIII/Partition.lean` lists `Exponents`, `Bridge/Main`.
- Against the version-1 tarball, lines 1–48 are unchanged; line 49 (the axiom-check entry) gains five
  dependencies over version 1, three of them new in this candidate.

**Unchanged parts.**
- Against the audited candidate, the only changes are:
  - the eight new modules and the two `Bridge` files;
  - `StepGen.lean` (only `step_gen2` appended, `:198-339`);
  - `Main.lean` (docstring lines 41–53);
  - the axiom check (3 imports and 23 `#print axioms` lines, 58 in all);
  - `DEPS.txt`.
- Against the version-1 tarball (50 files), only `Main.lean` (25 docstring lines, `:29-53`), the axiom check and
  `DEPS.txt` differ.

### Findings

No finding.

---

## (d) Hygiene and build: PASS with nits

### Hygiene

- `grep -w` for `sorry`, `axiom`, `native_decide`, `set_option`, `admit`, `opaque`, `implemented_by`, `extern`,
  `macro`, `elab`, `syntax`, `run_cmd` and `#eval` finds nothing in `PaperIII/`, `PaperVIII/` or `AxiomsCheck/`
  (apart from the `#print axioms` lines).
- In the included modules the only hit is `set_option linter.unusedSectionVars false` (`MLNC/TightSup.lean:14`).
- All imports are local or `Mathlib`.
- The new files have lines of at most 116 characters, no tabs and no trailing whitespace. The one longer line,
  `Main.lean:13` (124 characters), is from version 1.
- The module docstrings of the new files describe their contents correctly, apart from the nits below.

### Clean build (the first clean build of this stage)

- **`RESULTS.txt`.**
  - It has 169 lines: `START`, 167 lines with `rc=0` and `ALLDONE`. The build ran from 05:23:51 to 05:36:35 UTC.
  - The 167 names are exactly the 167 source modules, each once.
  - No module started before every module it imports had finished.
- **Per-module files.**
  - There are 167 `.out` and 167 `.time` files. All `.time` files report `Exit status: 0`.
  - All runs use Lean `v4.35.0` with `-DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false
    --threads=1`.
  - Only `AxiomsCheck_PaperIIIAxioms.out` and `AxiomsCheck_PaperVIIIAxioms.out` are non-empty. No output contains
    `warning`, `error`, `sorry` or `sorryAx`.
- **Axiom lines.**
  - `PaperVIII`: 58 lines, each `[propext, Classical.choice, Quot.sound]`, matching the 58 `#print axioms` lines
    one-to-one and in order.
  - `PaperIII`: 161 lines, 156 with these three axioms and 5 with `[propext, Quot.sound]`, matching its axiom check
    in order.
- **Sources.**
  - `SOURCES.sha256` has 168 entries (167 `.lean` files and `DEPS.txt`). Every hash matches the current `src/`, the
    entry set equals the file set, and no source file is newer than the list.
  - The source hashes in the internal checksum list of the build agree with it, and `DEPS.txt` in the log
    folder equals `src/DEPS.txt`.
  - So the clean build ran on exactly the audited sources.
- **Release copy.** The raw logs contain absolute paths and the build machine's name. I applied the four
  substitutions of the packaging tool to them in memory: none of the 336 files it would ship keeps an internal
  string.

### Findings

1. **NIT, `StepGen.lean:5-14`.** The module docstring still describes only `step_gen`. Fix: add one sentence on
   `step_gen2`: "the same steps stopped before the powers `1/α`, giving `2v₁ − q₁ < AW − T`,
   `r_Q − (min(c₄', r_Q) + c_{QQ}) < AW − T`, `2u₁ − p₁ < BW + T` and `β_R r < u₁ + v₁`, used in Section 4, part (2)".
2. **NIT, `Lift.lean:14`.** "`jU(perp-side S)`": `isCompl_lift` holds for any complementary `S`, `T`; `perp` enters
   only at the call site. Fix: "`jU(S) ⊕ (C₁ ⊔ jU(T)) = V`".
3. **NIT, `Core2.lean:9`.** "the lifted residual inequality inside `Q̃ᵀ`". The Lean proves it for the `R` block of
   `Q̃` (`lcrk_resR_le`), as Differences, item 8, says. Fix: "the lifted residual inequality (the paper's inequality
   in `Q̃ᵀ`, proved as a residual bound for the `R` block of `Q̃`)".

---

## (e) Documents: PASS with nits

### What I checked

- **Counts.**
  - Modules: 38 `PaperIII`, 23 `PaperVIII` and 104 included (18/10/37/21/14/4), plus 2 axiom checks, 167 in all.
  - Axiom checks: 58 declarations = the 16 of version 1, all named in `Main.lean`, plus 42 new, all in the Lean
    column of the statements table. The `PaperIII` check has 161.
  - For the placeholders: `wc -l` gives 4,696 lines for `PaperVIII/` and 36,455 for all 167 files.
- **The statements table** (`FORMALIZATION.md:60-72`) and notes 14–19 name the right theorems, files and
  inputs. Each number in notes 17–18 and Differences, item 9, is the Lean's:
  `0.2379`, `3.4783`, `0.152`, `0.4191`, `0.5718`, `0.1076`, `0.2386`, `0.2476`, `0.14`, `0.0018`, `0.069`,
  `2.925`, `2.947`, `2.8214`, `0.0090`, `0.00313`, `−61/100`, `3/200`, `(4/3)^{200}`.
- **The `Main.lean` docstring** (`:41-53`) is accurate:
  - the modules named are those listed;
  - `coupled39` takes its base range from `coupled38`;
  - `deltaM_half` and `deltaM_half39` cover the smaller exponents;
  - the partition-rank bounds are over a finite field with `MRk_F(M) = r`;
  - `Coupled39`, `Partition` and `Partition39` are indeed not imported by `Main.lean`.
- **"Unchanged except"** (the release description, lines 56–58) is correct against the version-1 tarball.
- **Numbering.** Apart from finding 1, every display reference matches the printed numbering, for example
  (5), (6), (7), (8), (10), (11) and (12) in note 17, note 18 and Differences, item 9.
- **Adaptation claims.**
  - `deltaM_ge_of_bound` and `mmax_le_of_bound` are adaptations of `PaperVII.deltaM_ge_of_mmax` and
    `mmax_le_of_defect` (`PaperVII/PolyGeneral.lean:170-237` of the record).
  - `chain4` adapts the chain of `PaperVII.poly_contra`.
  - `NOVELTY.md:17-18` and note 19 are therefore right in substance.
- **Public wording.**
  - None of the three documents, `Main.lean` or the new module docstrings contains a generic reference to AI
    developers, an absolute path, an internal name of a work folder, agent, session or build, or build-machine
    jargon, and none describes a result as holding without hypotheses in place of "no named input".
  - "No named input" is used throughout.
  - The release description, line 151, says "AI agents", in the acknowledgement unchanged since the audited candidate. That is not
    a phrase the rules exclude.
  - None of the strings that the packaging tool rejects occurs.
- **Placeholders.** `NLINES8`, `NLINESALL`, `DOI_P7LEAN` and `DOI_P8V1` occur only in the release description. The DOIs
  written out agree with those of the audited candidate.

### Findings

1. **MINOR, `FORMALIZATION.md:274-275`: LaTeX labels in place of display numbers.**
   - "The paper's (AUX) and (AUX2) at `r₀`" uses source labels. The printed paper numbers these displays (8) and
     (11), and line 6 says that display numbers refer to the paper.
   - The sentence also ascribes `t ≤ 0.152`, `v < 0.1076` and `w < 0.2386` to them. These come from (10) (with the
     first three conditions of (8)), (6) and (7).
   - Fix: "The paper's conditions (8) and (11) at `r₀` are replaced by bounds valid for every `0 < u ≤ 0.00313`: the
     first three conditions of (8) (`thr39`); `t ≤ 0.152` (from (10)); `v < 0.1076` and `w < 0.2386` (from (6),
     (7); hence `v ≥ 0.0090` and `w − 3X > 0`); and `2 · 0.069^α > B + t` (the third condition of (11))."
2. **MINOR, the release description, lines 68–70: wrong display.**
   - "the chain of Paper VII, Section 3, Step 3, gives display (12), which is refuted with explicit rational
     bounds". The chain gives the unnumbered inequality of item (iv), `φ_{r₀}(v) < RHS(r₀)` (`main.tex:421-423`).
   - Display (12) is the pair of endpoint inequalities that refutes it, and that is what the Lean checks with
     rational bounds (`contra39`).
   - Fix: "…and the chain of Paper VII, Section 3, Step 3, gives the inequality of item (iv), which display (12)
     refutes; (12) is checked with explicit rational bounds, uniformly for every `r > 4096`…".
3. **MINOR, `FORMALIZATION.md:62` and `:279-282`, the release description, lines 102–103: the existence claims are overstated.**
   - "the existence claims of Theorem 1.2 (1)–(2) for these `α`", "this contains the existence claim of
     Theorem 1.2 (1)" and "this covers Theorem 1.2 (1)" all rest on `defect_le39`.
   - `defect_le39` is only the bound for matrix spaces over an infinite field, which gives the `M(r)` part. The
     paper's claims are for `M(r)` and `SR_F(T)`.
   - No Lean theorem states `SR_F(T) ≤ 2r − (1/2) r^α`, or the every-field form, for general `α ≤ 39/100`. For
     Theorem 1.1 (1), the candidate has all three forms (`thm11_1_anyField`, `thm11_1_sliceRank`).
   - Fix, either:
     - add `defect_le39_anyField` and `sliceRank_le39`, five lines each from `coupled39_anyField` and `sliceRank39`
       with `r^α ≤ r^{39/100}` as in `defect_le39`; or
     - write "the `M(r)` part of the existence claims… (the slice-rank and every-field forms follow from
       `sliceRank39` and `coupled39_anyField`, since `r^α ≤ r^{39/100}`, but are not stated)".
4. **NIT, `FORMALIZATION.md:72`.** The row for `mmax_le_of_bound` and `deltaM_ge_of_bound` lists only "the bound"
   as input. Both also assume `0 ≤ c ≤ 1` and `α ≤ 1` (`deltaM_ge_of_bound` also `0 < α`; `Partition.lean:27`,
   `:48`). Fix: add them.
5. **NIT, `FORMALIZATION.md:215-220` (note 19) and `Partition.lean:7-8`.**
   - "`PaperIV.Mmax r` is `M(r)`": it is Paper III's `M(r)` (the maximum over all fields) only by the remark of the
     included Paper IV module, which is not formalized.
   - "(subadditivity of `t ↦ t^α`) in place of the paper's derivative argument": the paper uses subadditivity too;
     what replaces its derivative argument is the monotonicity of `t ↦ 2t − c t^α` (`F_mono`).
   - Fix: "…over all algebraically closed fields `K : Type` (its identification with Paper III's `M(r)` over all
     fields is a remark of the included Paper IV module, not formalized; `pr38` and `pr39` do not depend on it)"
     and "(subadditivity of `t ↦ t^α`, as in the paper, and `F_mono` in place of the paper's derivative argument)".
6. **NIT, `FORMALIZATION.md:71` and `:276`, the release description, lines 45 and 72.** The partition-rank bounds are proved
   for `F, a, b : Type`. The documents mention `F : Type` in Differences, item 10, only. Fix: write
   "`F, a, b : Type`" in Differences, item 10 (and optionally in the table row).
7. **NIT, `NOVELTY.md:17-18`; `Partition.lean:12`, `:46-47`; `FORMALIZATION.md:218-219`.** The original of the
   adapted `δ_M` proof, `PaperVII.deltaM_ge_of_mmax`, is in `PaperVII/PolyGeneral.lean`, which is not among the
   included modules. "…of the Paper VII Lean record, whose modules are included" can be read as if it were. Fix: add
   "(the originals of the master step and of the chain are in the included modules; that of the `δ_M` proof is in
   `PaperVII/PolyGeneral.lean` of that record)".
8. **NIT, `FORMALIZATION.md:136` (note 6).** "The forms of Theorems 1.1 (1) and 1.2 (1) over every field and for
   slice rank are obtained in the same way" omits Theorem 1.2 (2) (`coupled39_anyField`, `sliceRank39`). Fix:
   "Theorems 1.1 (1) and 1.2 (1)–(2)".
9. **NIT, `FORMALIZATION.md:25` and `:299`.** Two lines of 175 and 147 characters, where the rest of the document
   wraps at about 118. Fix: rewrap.
10. **NIT (optional; the text was already in the audited candidate), `FORMALIZATION.md:286-288`.** "Not
    formalized" omits the analytic statements of Theorem 1.2 (1), for example the positivity of `1 − x² ± t_eff` on
    `(log₂(6/5), 1/2)`. The release description, line 101, lists them ("the analytic statements on `f_{2A}`, …"). Fix: add the same
    words.

---

## Overall verdict: PASS with nits

| Part | Verdict |
|---|---|
| (a) Statements | PASS |
| (b) Proofs | PASS |
| (c) Vendored and included modules | PASS |
| (d) Hygiene and build | PASS with nits |
| (e) Documents | PASS with nits |

- **Statements.** `coupled39`, `coupled39_anyField` and `sliceRank39` state the explicit bound `2r − (1/2) r^{39/100}`
  of Theorem 1.2 (2).
  - `defect_le39` gives `c(α) = 1/2` on `(0, 39/100]`.
  - `deltaM38`, `deltaM39`, `deltaM_half` and `deltaM_half39` give the first claim of Theorem 1.2 (3) at these
    exponents.
  - `pr38` and `pr39` give its partition-rank bounds over a finite field `F : Type` with `MRk_F(M) = r`.
  - All have no named input, and the definitions are the paper's.
- **Proofs.** I re-derived all of these by hand:
  - the lift, including the uniqueness hypothesis from the maximality of `q₁`, and which compression is lifted;
  - `step_gen2`, `chain4` (explicit multipliers), `fin39_pre`, `fin39_bounds` and `final39`;
  - `contra39`: concavity and both endpoints;
  - `thr39`, `u_le_39`, `half39_le` and the induction.

  Every numeric constant holds in exact arithmetic, and the paper's decimals at `r₀ = 4097` are correct.
- **Modules.** All 104 included modules and the 38 `PaperIII` modules are byte-identical to the published Paper VII
  record, and `DEPS.txt` matches the imports.
- **Build.** The first clean build of this stage compiled all 167 modules with `rc=0` and no messages. All 58 + 161
  axiom lines are within `propext`, `Classical.choice`, `Quot.sound`. It ran on exactly the audited sources.

No BLOCKER and no MAJOR finding.

Fixes needed before release (MINOR, documents only):
1. `FORMALIZATION.md:274-275`: replace "(AUX) and (AUX2)" by displays (8) and (11), and attribute the explicit
   bounds correctly ((e) 1).
2. the release description, lines 68–70: the chain gives the inequality of item (iv), and display (12) refutes it ((e) 2).
3. `FORMALIZATION.md:62`, `:279-282`, the release description, lines 102–103: either add the every-field and slice-rank forms
   of `defect_le39`, or restrict the claim to the `M(r)` part ((e) 3).

Optional (NIT):
- `StepGen.lean:5-14`, `Lift.lean:14`, `Core2.lean:9`: docstrings ((d) 1–3);
- `FORMALIZATION.md:72`: side conditions in the table row ((e) 4);
- `FORMALIZATION.md:215-220`, `Partition.lean:7-8`: `Mmax` and `F_mono` wording ((e) 5);
- `F, a, b : Type` ((e) 6);
- `NOVELTY.md:17-18`, `Partition.lean:12`, `:46-47`, `FORMALIZATION.md:218-219`: the `δ_M` original is not
  included ((e) 7);
- `FORMALIZATION.md:136`: note 6 ((e) 8);
- `FORMALIZATION.md:25`, `:299`: long lines ((e) 9);
- `FORMALIZATION.md:286-288`: analytic statements ((e) 10).

Observation: the raw logs must be shipped sanitized, as the packaging tool does (checked in memory, (d)), and
without the internal checksum list of the build.

---

## Re-verification

Scope: the fixes listed in `AUDIT_RESOLUTION.md` for the findings of parts (d) and (e), checked against the
files after the fixes, the pre-fix copies of the six changed Lean files and of the three documents, the paper
(`main.tex`, and the printed numbering from `pdftotext` of `main.pdf`) and the new clean build (the final clean build). As
before, I built nothing and ran no Lean or Lake. All checks are read-only (`diff`, `cmp`, `sha256sum`, `grep`, and
Python checks of my own, kept in a scratch folder outside the source tree).

### The findings of the audit

- **(e) 1, MINOR: RESOLVED.** Differences, item 9 (`FORMALIZATION.md:279-281`), now refers to the paper's
  conditions (8) and (11) and attributes each explicit bound to its source: the first three conditions of (8) to
  `thr39`; `t ≤ 0.152` to (10); `v < 0.1076` and `w < 0.2386` to (6), (7); `2 · 0.069^α > B + t` to the third
  condition of (11).
  - Paper: (8) is the display of the four auxiliary conditions (`main.tex:332-337`, the fourth being
    `0 < t_eff < A`), (10) is `t < t_cap(r)` (`:345-347`), (11) is the display of the three conditions
    `v_lo,0 < v_hi,0`, `w_min > 3(B + t_eff)u₀` and `2((w_min − (B + t_eff)u₀)/2)^α > B + t_eff` (`:377-383`), and
    (12) the two endpoint inequalities (`:385-387`). The printed numbers in `main.pdf` are (8), (10), (11), (12).
  - The bounds are those of the Lean (`fin39_pre`, `fin39_bounds`, `contra39`; part (b)). No source label of a
    display remains in the three documents.
- **(e) 2, MINOR: RESOLVED.** The chain now "gives the inequality of item 4 of the proof, which display (12)
  refutes; (12) is checked with explicit rational bounds, uniformly for every `r > 4096`"
  (the release description, lines 71–73).
  - This is the paper's order: the chain gives `2v^α + 5(…)^α + (…)^α < 2A(r) + 4B(r) + 2t`, hence
    `φ_{r₀}(v) < RHS(r₀)` (item (iv), `main.tex:411-424`), which concavity and (12) refute.
  - The Lean checks the uniform form of (12) of Differences, item 9 (`contra39`). For "item 4", see new finding 2.
- **(e) 3, MINOR: RESOLVED.**
  - **Statements.** `defect_le39_anyField` (`Partition39.lean:44-46`) concludes
    `ncrk L + (1/2) r^α ≤ 2r` with `r = crk (bc (AlgebraicClosure F) L)`. `sliceRank_le39` (`:53-56`) concludes
    `sliceRank T + (1/2) r^α ≤ 2r` with `r = genRank (AlgebraicClosure F) T`. Both assume `0 < α ≤ 39/100`.
    - The binders (`F : Type*`, `[Field F]`; `p q : Type` with `Fintype` and `DecidableEq`, resp. `a b c : Type`
      with `Fintype` and `DecidableEq b`, `DecidableEq c`) and the conclusions are those of `coupled39_anyField`
      (`Coupled39.lean:208-211`) and `sliceRank39` (`:218-221`), with `α` in place of `39/100`.
    - They are also those of `thm11_1_anyField` (`Exponents.lean:72-75`) and `thm11_1_sliceRank` (`:82-85`), with
      `α ≤ 39/100` in place of `0 < α₁`, `f₁(α₁) = 1` and `α < α₁`.
  - **Proofs** (`:47-49`, `:57-60`). They are those of `thm11_1_anyField` and `thm11_1_sliceRank`, line by line,
    with `defect_le39` in place of `thm11_1`:
    - `defect_le39` at `K = AlgebraicClosure F` (the instances used by `coupled39_anyField`), `ncrk_le_ncrk_bc`
      and `linarith`;
    - `genRank_eq_crk`, `defect_le39_anyField` for `pencil T`, `sliceRank_le_ncrk` and `linarith`.

    Both are sound. They compile without messages and use only the three standard axioms (see below).
  - **Documents.** They now claim exactly this. `M(r), SR_F(T) ≤ 2r − (1/2) r^α` for `0 < α ≤ 39/100`, with all
    three theorems named, is stated in:
    - the statements table (`FORMALIZATION.md:63`) and Differences, item 11 (`:285-289`);
    - the release description, lines 41–42 and 105–107;
    - the docstrings `Partition39.lean:7-10`, `:42-43` and `:51-52`.

    The value of `α_{2A}*` is still said to be taken from the paper. The range `39/100 < α < α₂*` is still listed
    as not formalized (`FORMALIZATION.md:297-298`, the release description, line 107).
- **(d) 1, NIT: RESOLVED.** `StepGen.lean:14-16` describes `step_gen2` as the same argument stopped before the powers
  `1/α`, with the four bounds that are the last four conjuncts of its statement (`:216-220`). The first conjunct,
  `T < γW` (`:215`), is that of `step_gen`.
- **(d) 2, NIT: RESOLVED.** `Lift.lean:14-15` reads `jU(S) ⊕ (C₁ ⊔ jU(T)) = V` for complementary `S`, `T`, which is
  the statement of `isCompl_lift` (`:107-110`).
- **(d) 3, NIT: RESOLVED.** `Core2.lean:11-12`: "the lifted residual inequality (the paper's inequality in `Q̃ᵀ`,
  proved as a residual bound for the `R` block of `Q̃`)". This agrees with `lcrk_resR_le` and with Differences,
  item 8.
- **(e) 4, NIT: RESOLVED.** `FORMALIZATION.md:73` adds `0 ≤ c ≤ 1`, `α ≤ 1` and, for `deltaM_ge_of_bound`,
  `0 < α`, as in `Partition.lean:31` and `:53`. The hypothesis `1 ≤ r` of `mmax_le_of_bound` is still not shown
  (new finding 1).
- **(e) 5, NIT: RESOLVED.**
  - Note 19 (`FORMALIZATION.md:217-220`) and `Partition.lean:7-10` take `M(r)` as `PaperIV.Mmax r`. They say
    that its identification with Paper III's `M(r)` is the remark of the included Paper IV module, which is not
    formalized (`PaperIV/Thm13PR.lean:25-27`), and that the partition-rank bounds do not depend on it.
  - `Partition.lean:29` writes `M(r) = PaperIV.Mmax r`.
  - Note 19 (`:222-224`) and `Partition.lean:13-15` now credit the subadditivity of `t ↦ t^α` to the paper, and
    name `F_mono` as the replacement of its derivative argument. `F_mono` is the monotonicity of `t ↦ 2t − c t^α`
    (`PaperVII/PolyStep.lean:33-35`).
  - This matches the paper's part (3) (`main.tex:429-435`) and the proof of `deltaM_ge_of_bound`, which uses
    `Real.rpow_add_le_add_rpow` and `PaperVII.F_mono` (`Partition.lean:80-83`).
- **(e) 6, NIT: RESOLVED.** `F, a, b : Type` is now stated in:
  - Differences, item 10 (`FORMALIZATION.md:282`) and the release description, lines 46–47;
  - the docstrings `Partition.lean:20`, `:124-126`, `Partition39.lean:16` and `:79-81`.

  This is what `pr38` (`Partition.lean:127-128`), `pr39` (`Partition39.lean:82-83`) and
  `MLNCBridge.PaperIII_Thm13_holds` (`Bridge/Main.lean:60-61`) assume. The table row (`FORMALIZATION.md:72`,
  optional in the audit) is unchanged.
- **(e) 7, NIT: RESOLVED.** `NOVELTY.md:17-20`, note 19 (`FORMALIZATION.md:224-225`), `Partition.lean:15-16`
  and `:51` say that the original of the `δ_M` proof, `PaperVII.deltaM_ge_of_mmax`, is in
  `PaperVII/PolyGeneral.lean` of the Paper VII record, which is not included.
  - `PaperVII.deltaM_ge_of_mmax` is at `PaperVII/PolyGeneral.lean:188` of the record copy whose files match all
    104 included modules, and `src/PaperVII/` has no such file.
  - The originals of the master step and of the chains are included: `PaperVII.core_normalized`
    (`PaperVII/Step2.lean:43`) and `PaperVII.poly_contra` (`PaperVII/PolyStep.lean:75`).
- **(e) 8, NIT: RESOLVED.** Note 6 (`FORMALIZATION.md:137-138`) now reads "Theorems 1.1 (1) and 1.2 (1)–(2)".
- **(e) 9, NIT: RESOLVED.** `FORMALIZATION.md:25-27` and `:307-308` are rewrapped. No line outside a table in
  the three documents is longer than 120 characters (the longest is 118, `FORMALIZATION.md:166`).
- **(e) 10, NIT: RESOLVED.** "Not formalized" (`FORMALIZATION.md:293-296`) now lists the analytic statements
  of Theorems 1.1 (1) and 1.2 (1)–(2): the positivity of `1 − x² ± t_eff` on `(log₂(6/5), 1/2)` (`main.tex:99`)
  and the existence and uniqueness of the four roots. This is consistent with the release description, line 104.

### The Lean changes

- **Changed files.** I diffed the six changed files against their pre-fix copies, and compared them again with all
  comments and docstrings removed (nested `/- … -/` blocks and `--` lines).
  - `StepGen.lean`, `Lift.lean`, `Core2.lean`, `Partition.lean`: the code is identical.
    - The changes are in the module docstrings: `StepGen.lean:14-16`, `Lift.lean:14-15`, `Core2.lean:11-12`,
      `Partition.lean:7-10`, `:14-16` and `:20-22`.
    - The declaration docstrings of `mmax_le_of_bound`, `deltaM_ge_of_bound` and `pr38` also changed
      (`Partition.lean:29`, `:51-52`, `:124-126`).
  - `Partition39.lean`: the code differs only by `defect_le39_anyField` and `sliceRank_le39` (`:44-49`, `:53-60`).
    The other changes are docstrings (`:8-10`, `:14`, `:16`, `:42-43`, `:51-52`, `:79-81`).
  - `AxiomsCheck/PaperVIIIAxioms.lean`: only the two lines `:63-64` are added, after `defect_le39`. The file has
    60 `#print axioms` lines (`:8-67`), all distinct.
- **Pre-fix copies.** They have exactly the hashes that the first clean build's `SOURCES.sha256` records for these
  six files.
- **The rest of `src/`.** The `SOURCES.sha256` lists of the first clean build and of the final clean build have the same
  168 entries and differ in exactly these six files.
  - So the other 161 `.lean` files and `DEPS.txt` are unchanged, including the 104 included modules and the 38
    `PaperIII` modules checked in part (c).
  - Against the version-1 tarball (50 files), still only `PaperVIII/Main.lean`, the axiom check and `DEPS.txt`
    differ, so the sentence on unchanged files (the release description, lines 58–60) still holds.
- **Hygiene.**
  - `grep -w` for the words of part (d) (`sorry`, `axiom`, `native_decide`, `set_option`, …) finds nothing in
    `PaperIII/`, `PaperVIII/` or `AxiomsCheck/`, apart from the `#print axioms` lines.
  - The changed files have no tabs and no trailing whitespace. Their longest line is now `Core2.lean:11`, with
    117 characters.

### The new clean build (the final clean build)

- **`RESULTS.txt`.**
  - It has 169 lines: `START`, 167 lines with `rc=0` and `ALLDONE`. The build ran from 05:53:00 to 06:05:55 UTC.
  - The 167 names are exactly the source modules, each once. No module started before every module it imports
    (by `DEPS.txt`) had finished.
  - `DEPS.txt` still equals the list of local `import` lines of every file.
- **Per-module files.**
  - There are 167 `.out` and 167 `.time` files. All `.time` files report `Exit status: 0`, for Lean `v4.35.0`
    with `-DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false --threads=1`.
  - Only `AxiomsCheck_PaperIIIAxioms.out` and `AxiomsCheck_PaperVIIIAxioms.out` are non-empty.
  - No file of the log folder contains `warning`, `error` or `sorry` (case-insensitive), so none contains
    `sorryAx` either.
- **Axiom lines.**
  - `PaperVIII`: 60 lines, each `[propext, Classical.choice, Quot.sound]`, in the order of the 60 `#print axioms`
    lines. Against the first build, the only change is the two new lines for `defect_le39_anyField` and
    `sliceRank_le39`.
  - `PaperIII`: the output is byte-identical to that of the first build: 161 lines, 156 with these three axioms and
    5 with `[propext, Quot.sound]`, in the order of its axiom check.
- **Sources.**
  - `SOURCES.sha256` has 168 entries. Its entry set equals the file set of `src/`, and every hash matches the
    current file.
  - The newest source file (`Partition39.lean`, 05:52:26 UTC) is older than the start of the build.
  - The source hashes in the internal checksum list of the build agree with all 168 entries, and `DEPS.txt` in the log folder equals
    `src/DEPS.txt`.
  - So the build ran on exactly the current sources.
- **Release copy.** I applied the four substitutions of the packaging tool in memory to the 336 files it would
  ship: none keeps an internal string (resolution, item 12).

### The documents after the fixes

- **Counts.**
  - 60 declarations = 16 + 44. The first 16 `#print axioms` lines (`:8-23`) are the version-1 theorems, each named
    in `Main.lean`.
  - Each of the other 44 occurs in the Lean column of the statements table (`FORMALIZATION.md:43-73`), and
    every identifier in that column is declared in `src/`.
  - Modules: 38 + 23 + 104 (18/10/37/21/14/4) + 2 = 167.
  - `FORMALIZATION.md:30-31`, `:306-308` and the release description, lines 17–25 agree with these counts.
- **The two new corollaries.** Every claim about them, listed under (e) 3, matches their Lean statements, and so
  does item 3 of `AUDIT_RESOLUTION.md`.
- **Wording.**
  - None of the three documents contains an absolute path, an internal name of a work folder, agent, session or
    build, a generic reference to AI developers, or either of the two words excluded for results stated without
    hypotheses.
  - "No named input" is used (`FORMALIZATION.md:24`, `:171`; the release description, lines 34, 38 and 64–65;
    `NOVELTY.md:15`).
  - The only match for "agent" is the acknowledgement, which is unchanged (the release description, line 154;
    see (e)).
  - None of the strings or words that the packaging tool rejects occurs.
- **Lines.** No line outside a table is longer than 120 characters (the longest are 118, 114 and 112 characters),
  and there are no tabs and no trailing whitespace.

### New findings

1. **NIT (also before the fixes), `FORMALIZATION.md:73` and `:221`.** `mmax_le_of_bound` also assumes `1 ≤ r`
   (`Partition.lean:34`). The table row and note 19 state `M(r) ≤ 2r − c r^α` without it. The hypothesis is
   needed: for `r = 0`, `α = 0` and `c > 0` the bound fails. Fix: "`M(r) ≤ 2r − c r^α` (`r ≥ 1`)".
2. **NIT (optional), the release description, line 71.** "Item 4 of the proof" is item (iv) of Section 4, part (2)
   (`main.tex:399-424`), whose items are printed (i)–(iv). `FORMALIZATION.md` already numbers them 1–4
   (`:66`, `:68`, `:184`, `:187`, `:193`, `:260`), so the documents agree with each other. Fix (optional): write
   "item (iv)", or state the convention once.
3. **NIT (optional), `Main.lean:48-50`.** The summary docstring names only `defect_le39` for the bound with
   `0 < α ≤ 39/100`. The sentence is accurate as it stands, since it states the infinite-field form. Fix
   (optional): add "over every field and for slice rank (`defect_le39_anyField`, `sliceRank_le39`)" the next time
   `Main.lean` changes.

The fixes introduced no other problem.

### Verdict: PASS with nits

- All three MINOR findings and all ten nits are resolved.
- The Lean changes are exactly those stated:
  - docstrings;
  - the two corollaries, which are correct and have the form of the existing every-field and slice-rank theorems;
  - two `#print axioms` lines.
- **Build.** The new clean build compiled all 167 modules with `rc=0` and no messages. All 60 + 161 axiom lines are
  within `propext`, `Classical.choice`, `Quot.sound`. It ran on exactly the current sources.
- No BLOCKER, MAJOR or MINOR finding remains. The three new nits need no change before release.

Observation: the release must use the logs of the final clean build. The packaging tool checks the sources against the
`SOURCES.sha256` of the log folder it is given, and the first build's list differs in six files.

---

## Final check

Scope: the release as it is to be published:
- the pack: `paper8_lean.tar.gz`, `FORMALIZATION.md`, `NOVELTY.md`, `AUDIT.md`, `AUDIT_RESOLUTION.md`, `logs/full/`
  and `SHA256SUMS`;
- the wrappers: the release description, `CITATION.cff`, `LICENSE`, `lakefile.toml`, `lean-toolchain` and
  `SHA256SUMS`.

I compared them with their origins: the source tree, the raw logs of the final clean build, the document templates
and the three inputs of the public audit files. I did not prepare the release. I built nothing and ran no Lean or
Lake, and I changed no file except this one, to add this section. All checks are read-only: `sha256sum`, `cmp`,
`diff`, `tar` (listing, and extraction into a scratch folder outside the release), and Python checks of my own.

### 1. Integrity: PASS

- **Checksums.** `sha256sum -c SHA256SUMS` passes in both folders:
  - the pack lists 341 entries: the four documents, the tarball and the 336 log files;
  - the wrappers list 5.

  In both, the entry set equals the file set and has no duplicate. The pack's list writes its paths with a leading
  `./`.
- **The tarball.** It has 178 members, all under `lean/`: 10 folders, 167 `.lean` files and `DEPS.txt`.
  - I extracted it into a scratch folder. By `diff -r`, its `lean/` tree equals the source tree, with the same file
    set.
  - `sha256sum -c` of the final clean build's `SOURCES.sha256` (168 entries) passes on the extracted tree, and its
    entry set equals the extracted file set.
- **Per folder:** `PaperIII` 38, `PaperVIII` 23, `PaperVII` 18, `TensorRanksII` 10, `MLNC` 37, `PaperIV` 21,
  `PaperVI` 14, `Bridge` 4, `AxiomsCheck` 2. So there are 38 + 23 + 104 + 2 = 167 files.
- **Determinism.**
  - The tarball is in GNU tar format. Every member has uid and gid 0, empty owner names and mtime
    2026-12-21 00:00:00 UTC. The members are sorted by name, and there are no pax headers.
  - The gzip header stores no file name and mtime 0.
  - I re-created the archive from the extracted tree with the packaging command (`tar --sort=name --owner=0
    --group=0 --numeric-owner --mtime=…`, then `gzip -n`), piped into `sha256sum` without writing a file. It gives
    the hash of the shipped tarball (`dec43219…`), and the uncompressed streams agree as well.
  - The file modes (0664; folders 0775) are those of the source tree.
- **Included files.**
  - The 38 `PaperIII` modules and `AxiomsCheck/PaperIIIAxioms.lean` are byte-identical to those in the tarball of
    version 6 of the Paper III Lean record.
  - The 104 included modules are byte-identical to the files of the same paths in the local copy of the published
    Paper VII Lean record, version 1. (Version 2 of that record differs in `PaperVII/Statements.lean`.)
  - Against the version-1 tarball of this record (50 files), only three files differ: `PaperVIII/Main.lean`
    (lines 29–53 added inside the module docstring), the axiom check and `DEPS.txt`. The rest is new: 14
    `PaperVIII` modules and the six included libraries.

### 2. Logs: PASS

- **The files.** `logs/full/` has 336 files: the 338 raw log files without `SOURCES.sha256` and the internal
  checksum list of the build.
- **The substitutions.** Applied to the raw logs, exactly three substitutions give the shipped files byte for byte:
  - the compiler path becomes `lean`;
  - the absolute output prefix is removed, so outputs read `build/…`;
  - the host name becomes `build-machine`.

  168 files change (the 167 `.time` files and `RESULTS.txt`), and 168 are unchanged (the 167 `.out` files and
  `DEPS.txt`). No absolute path, and no internal user, folder, build or machine name, remains.
- **`RESULTS.txt`.** It has `START`, 167 lines with `rc=0` (each source module once) and `ALLDONE`.
  - All 167 `.time` files report `Exit status: 0`, with the same command and options.
  - No module started before every module it imports (by `DEPS.txt`) had finished.
  - `DEPS.txt` equals the local `import` lines of the sources.
- **Axiom output.** Only `AxiomsCheck_PaperIIIAxioms.out` and `AxiomsCheck_PaperVIIIAxioms.out` are non-empty.
  - `PaperVIII`: 60 lines, each `[propext, Classical.choice, Quot.sound]`, one per `#print axioms` line, in order.
  - `PaperIII`: 161 lines, one per `#print axioms` line, in order: 156 with these three axioms and 5 with
    `[propext, Quot.sound]`.
- **Hygiene.** The sources contain no `sorry`, no `axiom` declaration and no `native_decide`. The only
  `set_option` is the linter option in `MLNC/TightSup.lean`, as the release description and `FORMALIZATION.md`
  say.

### 3. Documents: PASS (one nit)

- **Copies.** `FORMALIZATION.md` and `NOVELTY.md` are byte-identical to their origins. `AUDIT.md` and
  `AUDIT_RESOLUTION.md` are byte-identical to the composed public audit files.
- **The release description.** It differs from its template in exactly the four placeholder lines:

  | Line | Filled in |
  |---|---|
  | 17 | `4,726` |
  | 21 | Zenodo `10.5281/zenodo.25508796` |
  | 27 | `36,487` |
  | 34 | `10.5281/zenodo.25510861` |

  I recounted: the 23 `PaperVIII` modules have 4,726 lines and the 167 `.lean` files 36,487 lines. Every file ends
  with a newline. No placeholder remains.
- **`lakefile.toml`.** It parses as TOML.
  - It declares nine libraries, `PaperIII`, `PaperVIII`, `TensorRanksII`, `MLNC`, `PaperIV`, `Bridge`, `PaperVI`,
    `PaperVII` and `AxiomsCheck`, each with the glob of its own name. These are exactly the nine top-level folders
    of `lean/`.
  - Mathlib is required at rev `56a005855ea17e0b0958f73ec801ae140b0a1679`.
  - `[leanOptions]` sets `autoImplicit = false`, `relaxedAutoImplicit = false` and `Elab.async = false`, the
    options of the recorded build. The dotted key is written as in the published lakefiles of version 1 and of the
    Paper III record.
  - The default targets are the eight libraries other than `AxiomsCheck`. The release description's verification
    step elaborates `AxiomsCheck` separately.
- **`CITATION.cff`.** It parses as YAML: version `"2"`, released 2026-12-22, Apache-2.0. It references:
  - the paper (`10.5281/zenodo.25503975`);
  - version 6 of the Paper III Lean record (`10.5281/zenodo.25500860`);
  - version 1 of the Paper VII Lean record (`10.5281/zenodo.25508796`).
- **`LICENSE` and `lean-toolchain`** (`leanprover/lean4:v4.35.0`) are byte-identical to those of the wrappers of
  version 6 of the Paper III Lean record, and to those of version 1 of this record.
- **Claims checked against the sources:** the release description's sentence on files unchanged since version 1,
  its hygiene sentence, its layout and the counts 60 and 161.
- Nit: finding 1.

### 4. Public audit files: PASS (nits)

- **Structure of `AUDIT.md`.** It consists of the new header (lines 1–13), Parts 1–2, a separator and Part 3.
  - Parts 1–2 are exactly the previous stage's public audit from `# Part 1: version 1` on. That file is itself
    identical to the `AUDIT.md` of that stage's pack.
  - The only change is the heading `# Part 2: version 2`, which becomes `# Part 2: version 2, first stage`.
- **Part 3 against the internal audit** (as it stood before this section). Both have 777 lines, matched line by
  line. 61 hunks differ, all from the composition tool's renames:
  - internal file names become the shipped names, and the template becomes "the release description";
  - the raw log folders become "the first clean build of this stage (its logs are not shipped)", or `logs/full/`;
  - the previous internal audit and sources become Part 2 and "the audited sources of the first stage of
    version 2";
  - the internal names of the build's checksum list and of the packaging program become "the internal checksum
    list of the build" and "the packaging tool";
  - one verb in the description of `ncrk` of `Q₀` is replaced by a synonym ("carrying a compression through
    `jY`"), with the same mathematical meaning;
  - in the wording check, the list of excluded words is replaced by a description of them, and the examples of
    rejected strings are dropped.

  Each changed line keeps its meaning. Findings 2, 4 and 5 are wording problems only.
- **Numbers and verdicts.** Over the whole of Part 3, the numbers agree except in three places: the shortened
  title, the dropped list of internal names, and the new references to Part 2 and version 2. The counts of `PASS`
  (12), `FAIL` (0), `BLOCKER` (2), `MAJOR` (2), `MINOR` (9), `NIT` (24) and `RESOLVED` (13) are equal. No finding,
  verdict or number is altered or lost.
- **The header** describes the three parts correctly, with the titles and scopes of Parts 1–3. It correctly says
  that the shipped logs are those of the final clean build of version 2, checked in Part 3. Its wording on the logs
  of Part 2 is imprecise (finding 3).
- **`AUDIT_RESOLUTION.md`** consists of its header, Parts 1–2 of the previous stage's public resolution (with the
  same single heading change), a separator, and the internal resolution of this stage verbatim. That resolution
  already uses the shipped names.
- **Resolutions, spot-checked.** I checked items 1–12 and the three items of the resolution's re-verification
  section against:
  - `FORMALIZATION.md`: notes 6 and 19, "Differences", items 9–11, "Not formalized" and the statements table;
  - `NOVELTY.md:17-20`;
  - the release description, lines 41–47, 71–73 and 104–107;
  - the docstrings of `StepGen.lean`, `Lift.lean`, `Core2.lean`, `Partition.lean` and `Partition39.lean`;
  - the statements of `defect_le39_anyField` and `sliceRank_le39`;
  - `PaperVII.deltaM_ge_of_mmax`, at `PaperVII/PolyGeneral.lean:188` of the Paper VII record, a file not included
    here.

  All are accurate.
- **The last fix.** The fix of the re-verification's new finding 1 was made after the re-verification. Against the
  saved copy of `FORMALIZATION.md` from before that fix, exactly lines 73 and 221 changed, in place: "(`r ≥ 1`)"
  and "for `r ≥ 1`" are added.
  - This matches `mmax_le_of_bound` (`hr : 1 ≤ r`, `Partition.lean:34`).
  - No line moved. I checked every reference of Part 3 to a line of `FORMALIZATION.md`, and each still points to
    the text it describes.

### 5. Public-record wording: PASS

I checked `AUDIT.md`, `AUDIT_RESOLUTION.md`, `FORMALIZATION.md`, `NOVELTY.md`, the release description,
`CITATION.cff`, `lakefile.toml` and `lean-toolchain`. They contain:
- no absolute path, and no internal name of a work folder, build run, session, agent or machine;
- no internal handoff term. (`Bridge` and `MLNCBridge` are Lean names.)
- no generic reference to AI developers. ("AI agents" in the acknowledgement is allowed.)
- neither of the two words excluded for results stated without hypotheses; "no named input" is used;
- no unshipped tool named.

The remaining matches are generic:
- `build-machine`, the sanitized host name;
- the words "agent" and "session" inside the descriptions of the wording checks;
- "the packaging tool", "the internal checksum list of the build" and "scratch folder".

No text file has a byte-order mark, a carriage return or a control character. The Lean sources and the shipped logs
contain no absolute path or internal name either.

### 6. Consistency: PASS

- **Modules.** 38/23/104 (18/10/37/21/14/4)/2 = 167. The release description (lines 17–25 and 116–121),
  `FORMALIZATION.md` (lines 16–18, 28 and 306–307), Part 3 and the tarball agree.
- **Declarations.** The axiom checks print 60 declarations of `PaperVIII` and 161 of `PaperIII`.
  - The 60 are the 16 of version 1 (the same list as the version-1 axiom check, each named in `Main.lean`) and 44
    new ones, each in the Lean column of the statements table.
  - The release description (lines 24–25), `FORMALIZATION.md` (line 30), resolution item 3, the axiom checks and the
    logs agree.
- **Statements named.** Every Lean identifier in backticks in the release description and in `FORMALIZATION.md` is
  declared in the sources. Every theorem these documents present as a result is among the 60 printed declarations:
  - the bounds with exponents `3/8` and `39/100`, with their every-field and slice-rank forms;
  - the `defect_le39` family;
  - `deltaM38`, `deltaM39`, `pr38` and `pr39`;
  - the `thm11_1` and `cubeRoot` families.
- **Versions.** This record is version 2: in the title of the release description, as version `"2"` in
  `CITATION.cff`, and as `0.2.0` in `lakefile.toml`. The Paper III record is cited as version 6 and the Paper VII
  record as version 1, in all three places.
- **DOIs.** They are consistent:
  - the paper: `10.5281/zenodo.25503975`, in four files;
  - version 6 of the Paper III record: `10.5281/zenodo.25500860`, in three files;
  - version 1 of the Paper VII record: `10.5281/zenodo.25508796`, in three files;
  - version 1 of this record: `10.5281/zenodo.25510861`, in the release description.

  The papers cited in the release description have the same DOIs as in version 1.

### Findings

1. **NIT, the release description, line 21.** Once the DOI of the Paper VII record is filled in, the line has 131
   characters. Every other line outside a table has at most 114.
   - Part 3 says that no line outside a table in the three documents exceeds 120 characters (`AUDIT.md:2762-2763`,
     `:2844`). That holds for the template, not for the shipped file.
   - Fix (optional): break the template's line 21 before the placeholder and regenerate the wrappers. No rebuild is
     needed.
2. **NIT, `AUDIT.md:2783`, also `:2815` and `:2874-2875`.** Renaming the raw log folder to `logs/full/` makes Part 3
   say that the final build's `SOURCES.sha256` is in `logs/full/`. That folder does not contain it.
   - Resolution item 12 (`AUDIT_RESOLUTION.md:228-232`) names only the internal checksum list as left out.
   - The checks themselves are unchanged: 168 entries, six files differ, and every hash matches.
   - Fix (optional): write "the `SOURCES.sha256` of the final clean build (not shipped)", and name the file in
     item 12.
3. **NIT, `AUDIT.md:9-11`.** "In Parts 1 and 2, `logs/full/` means the logs shipped with the version or stage
   audited there." The first stage of version 2 was not released on its own: by the release description, version 2
   follows version 1 directly. So the logs of Part 2 were never shipped.
   - Fix (optional): "the logs of the final clean build of the version or stage audited there (only those of
     version 1 were released)".
4. **NIT, `AUDIT.md:2110-2111`.** After the rename the scope line is circular: "the documents `FORMALIZATION.md`,
   the release description and `NOVELTY.md` (shipped as `FORMALIZATION.md`, the release description and
   `NOVELTY.md`)".
   - Fix: drop the parenthesis.
5. **NIT, `AUDIT.md:2556`, `:2602`, `:2617`, `:2721`, `:2839`.** These are rendering artifacts of the generic
   rename, and the meaning is intact:
   - an item or a sentence begins with a lower-case "the release description, line …" (`:2556`, `:2617`);
   - some references are mixed, such as "the release description, line 45 and `:72`".
6. **NIT (optional; the same sentence is in version 1), the release description, line 146.** "Both axiom-check files
   were then run": in fact the Paper III axiom check was compiled during the build, as soon as its imports were
   built (line 103 of `RESULTS.txt`), not after all modules.

### Verdict: PASS with nits

- Integrity, logs, documents, public audit files, wording and consistency are in order.
- The tarball reproduces byte for byte. The shipped logs are the raw logs of the final clean build with exactly the
  three substitutions.
- No finding, verdict or number of the audits is altered or lost.
- There is no BLOCKER, MAJOR or MINOR finding. The six nits need no change before publication. Findings 1–5, if
  fixed, need only the wrappers and the public audit files regenerated, not a new build.


---

# Part 4: version 3, first stage

# Audit of version 3: Paper VIII, Theorem 1.2 (3), the partition-rank bounds under the paper's hypothesis

Scope:
- the new module `src/PaperVIII/PartitionInf.lean` (84 lines), with `deltaM_mlnc_le`, `pr_any_of`, `pr38_any` and
  `pr39_any`;
- the changed files `src/AxiomsCheck/PaperVIIIAxioms.lean` (one new import and three new `#print axioms` lines) and
  `src/DEPS.txt` (a new entry, and a new dependency of the axiom-check entry);
- the claim that nothing else changed between version 2 and version 3;
- the clean build of version 3;
- the documents `FORMALIZATION.md`, `NOVELTY.md` and the release description, in their pre-release form, against
  those of version 2.

Everything audited for version 2 (in the audit of version 2) was checked only for being unchanged.

Sources and method:
- Paper VIII, `main.tex`, read as text:
  - the definitions of `M_F̄(r)` and `M(r) := M_F̄(r)` (lines 56–62);
  - Theorem 1.2 (lines 96–126), with part (3) at lines 115–124 and its field hypothesis at line 119;
  - the proof of part (3) (lines 429–435).
- Paper III, `main.tex`, read as text:
  - `𝓜_d`-matrices, `MRk_F`, `CR` and `PR_F` (lines 72–80);
  - `M(r)`, the maximum over all fields and matrix formats (lines 131–133);
  - Theorem 1.3 (lines 173–191: `δ_M` at line 179, the hypothesis at line 181, the bounds at line 183) and the
    partition-rank part of its proof (lines 636–637).
- The included modules used by the new module:
  - `MLNC/Spec.lean`, `Spec2.lean`, `Spec5.lean`, `Spec9.lean` and `MLNC/Main.lean`;
  - `Bridge/Iface.lean`, `Bridge/Main.lean` and `Bridge/Mmax.lean`;
  - `PaperIV/Thm13PR.lean` and `PaperVII/LogArith.lean`;
  - `PaperVIII/Partition.lean`, `Partition39.lean` and `Main.lean`.
- The version-2 tree and documents.
  - By `diff -r`, the version-2 tree equals the `lean/` tree of the tarball shipped with version 2.
  - The version-2 `FORMALIZATION.md` and `NOVELTY.md` are byte-identical to the shipped ones.
  - The template of the version-2 release description differs from the shipped one only in its placeholders.
- I built nothing and ran no Lean or Lake. All checks are read-only: `diff`, `cmp`, `sha256sum`, `grep`, `tar`
  (extraction into a scratch folder outside the source tree), and Python checks of my own, run outside the source
  tree:
  - an import checker for `DEPS.txt` that understands both `import` and `public import`;
  - a log checker (names, exit codes, dependency order, commands);
  - a parser for the axiom lines;
  - line-length, wording and byte scans;
  - an in-memory run of the log sanitization of the packaging tool.
- I re-derived every step of the new proofs by hand. That the Lean steps compile I take from the clean build, which
  I checked (part (c)).

---

## (a) Statements: PASS

### The new theorems and all their hypotheses

Below, `PR`, `CR`, `MRk` are `MLNC.partitionRank M`, `MLNC.commRank M`, `MLNC.maxRank M`, cast to `ℝ`. The powers
are `Real.rpow`. The numerals in `2 / 3` and `1 / 2` elaborate in `ℝ`, and `c * d * x` parses as `(c · d) · x`.

| Lean (`PartitionInf.lean`) | Conclusion | Every hypothesis |
|---|---|---|
| `deltaM_mlnc_le` (`:21`) | `MLNC.deltaM r ≤ 2r` | `r : ℕ` |
| `pr_any_of` (`:25-31`) | `(d = 2 → PR ≤ 4 CR − c CR^α) ∧ (3 ≤ d → PR ≤ 2^d CR − c d CR^α)` | `c α : ℝ`; `hδ : ∀ r : ℕ, 2 ≤ r → c r^α ≤ PaperIV.deltaM r`; `F : Type`, `[Field F]`; `d : ℕ` (implicit), `n : Fin d → ℕ`; `a b : Type` with `Fintype` and `DecidableEq`; `M : MLNC.MdMatrix F n a b`; `hk : 2 ≤ CR`; `hF : Infinite F ∨ MRk = CR` |
| `pr38_any` (`:62-68`) | as `pr_any_of`, with `c = 2/3`, `α = 3/8` | as `pr_any_of`, without `c`, `α` and `hδ` |
| `pr39_any` (`:75-81`) | as `pr_any_of`, with `c = 1/2`, `α = 39/100` | as `pr38_any` |

- No theorem takes a `Prop`-valued argument besides those listed. The type-class arguments are `Field`, `Fintype`
  and `DecidableEq`.
  - `DecidableEq a`, `DecidableEq b` are harmless. The definitions in the conclusions do not use them
    (`Matrix.rank` needs only `Fintype`), and they always exist classically.
  - So `pr38_any` and `pr39_any` have no named input, as the documents say. `pr_any_of` has one, the bound on
    `δ_M`, as the statements table says.
- The theorems are not vacuous. By `MLNC.thm_tight_ranks`, the matrix `kronX F 1 2` has `MRk = CR = 4` and
  `PR = 9` over every field `F`, so `hk` and `hF` hold for it. Its bound is `16 − (2/3) 4^{3/8} ≈ 14.88`. In the
  same way `kronX F 1 d` has `MRk = CR = 2^d` for every `d ≥ 3`.

### Comparison with Theorem 1.2 (3) (`main.tex:115-124`)

- **Conclusions.** The two conjuncts of `pr38_any` and `pr39_any` are the four displayed bounds (lines 120–124),
  for `d = 2` and `d ≥ 3`. For `d ≤ 1` both conjuncts are vacuous, and the paper assumes `d ≥ 2`.
- **`r`.** `hk` is the paper's `r := CR(M) ≥ 2`.
- **The field hypothesis.** The paper assumes "either that `F` is infinite or that `F` is finite with
  `MRk_F(M) = r`" (line 119); Paper III says `MRk_F(M) = CR(M) = r` (line 181). The Lean assumes
  `Infinite F ∨ maxRank M = commRank M`.
  - These are equivalent: `I ∨ (¬I ∧ P)` is equivalent to `I ∨ P`, and in Lean `¬ Infinite F` is `Finite F`
    (`not_infinite_iff_finite`).
  - Since `r` is `commRank M`, `P` is the paper's `MRk_F(M) = r`. The Lean hypothesis is neither stronger nor
    weaker.
- **Universe.** The theorems are for `F, a, b : Type`.
  - The index types are arbitrary finite types, which covers the paper's `a × b` matrices (`Fin a`, `Fin b`).
  - The field is restricted to universe 0, so fields in higher universes are not covered. This is the restriction
    of `MLNC.thm_pr_ub` itself (`stmt_thm_pr_ub` quantifies over `F α β : Type`, `MLNC/Spec9.lean:28`), and of
    `pr38`, `pr39` in version 2.
  - It is disclosed in the docstrings (`PartitionInf.lean:60`, `:72`) and in Differences, item 10. The new section
    of the release description does not repeat it ((e), finding 6).
- **The derivation.** The paper substitutes the pairs `(2/3, 3/8)` and `(1/2, 39/100)` into Paper III,
  Theorem 1.3 (2) (line 435). The Lean does the same, with `MLNC.thm_pr_ub` as Theorem 1.3 (2).
- **Which `M(r)`.**
  - The paper's `δ_M` is built from `M = M_F̄` (line 62).
  - Paper III's Theorem 1.3 (2) uses the maximum over all fields (lines 131–133).
  - The substitution is valid because the bound on `M_F̄` holds for every `F`. The Lean makes this step explicit
    (part (b)): `PaperIV.Mmax` is the supremum over all algebraically closed `K : Type`, and it dominates
    `MLNC.Mmax`.

### The definitions (the MLNC encoding)

- **`MdMatrix`** (`MLNC/Spec.lean:21`). `MdMatrix F n a b := a → b → ((i : Fin d) → Fin (n i)) → F`: `M a b j` is
  the coefficient of `∏_i x_{i, j_i}` in entry `(a, b)`.
  - These monomials form a basis of `𝓜_d` (polynomials individually linear in each `x_i`).
  - So the encoding is a bijection with the paper's `𝓜_d`-matrices (Paper III, lines 72–74).
- **`partitionRank`** (`:23-32`). `IsPR1 P` asks for `S ⊆ [d]`, `u : a → (∏_{i ∈ S} Fin (n i)) → F` and
  `v : b → (∏_{i ∉ S} Fin (n i)) → F` with `P a b j = u a (j|_S) · v b (j|_{[d] ∖ S})`.
  - This is exactly `P = u vᵀ` with `u ∈ 𝓜_S^a` and `v ∈ 𝓜_{[d] ∖ S}^b`, for any `S`, including `∅` (`𝓜_∅ = F`)
    and `[d]`.
  - `partitionRank M` is the `sInf` of the `R` for which `M` is a sum of `R` such terms: Paper III, line 78.
  - The set is non-empty: `M` is the sum over the rows `α` of `e_α · (row α of M)`, `|a|` terms of this form with
    `S = ∅`. So `sInf` is the minimum. This matters, because the theorems are upper bounds on `PR`: an empty set
    would give `sInf = 0` and make them trivial.
- **`maxRank`** (`:38-40`). It is the `sSup` over `x ∈ ∏_i F^{n_i}` of `rank_F M(x)`, where
  `evalAt M x = Σ_j M a b j ∏_i x_i(j_i)`.
  - The set is non-empty and bounded by the number of columns, so this is the maximum.
  - This is `MRk_F` (Paper III, line 76), over `F` and not over `F̄`.
- **`commRank`** (`:43-49`). It is the rank of `generic M` over
  `FractionRing (MvPolynomial ((i : Fin d) × Fin (n i)) F)`, that is over `F(x)`, with entries the images of the
  polynomials `Σ_j M a b j ∏_i x_{i, j_i}`. The map into the fraction field is injective, so this is `CR`
  (Paper III, line 77).
- **`MLNC.Mmax`** (`MLNC/Spec9.lean:15-17`). It is the `sSup`, over all fields `K : Type` and all `𝓜_1`-matrices
  `L` over `K` (formats `Fin c × Fin b`) with `commRank L = r`, of the minimal compression size of the coefficient
  matrices over `AlgebraicClosure K`.
  - This is Paper III's `M(r)` (lines 131–133; `ncrk(L) := ncrk_F̄(L)`, line 80), restricted to `Type`.
- **`PaperIV.Mmax`** (`PaperIV/Thm13PR.lean:40-43`). It is the `sSup`, over algebraically closed `K : Type` and
  spaces `L ⊆ Mat_{m×n}(K)` with `crk L = r`, of `ncrk L`. This set is bounded by `2r`.
- **The two defects.** `MLNC.deltaM` (`Spec9.lean:20-22`) and `PaperIV.deltaM` (`Thm13PR.lean:46-48`) are the same
  formula `2r − max_{x+y ≤ r} (min(r, M x) + min(r, M y))`, applied to the respective `Mmax`. The maximum is at most
  `2r`, so the subtraction is exact.
- **What the statements depend on.**
  - `pr38_any` and `pr39_any` mention neither `Mmax` nor `deltaM`. Their faithfulness rests only on `MdMatrix`,
    `partitionRank`, `commRank` and `maxRank`, which are the paper's notions.
  - The hypothesis of `pr_any_of` bounds `PaperIV.deltaM`, the same `δ_M` as `deltaM38`, `deltaM39` of version 2.
    Reading it as Paper III's `δ_M` uses the unformalized remark of the included Paper IV module, as in version 2.

### Findings

No finding.

Informational: `pr_any_of` assumes a bound on `PaperIV.deltaM`, which is at most `MLNC.deltaM`. With a hypothesis on
`MLNC.deltaM` it would be formally slightly more general. That is not needed for `pr38_any` and `pr39_any`.

---

## (b) Proofs: PASS

### `deltaM_mlnc_le` (`PartitionInf.lean:21`)

`MLNC.deltaM r` unfolds to `2r − S` in `ℕ`, and `Nat.sub_le` gives `2r − S ≤ 2r`.

### The transfer of the defect (`MLNCBridge.mmax_le`, `MLNCBridge.deltaM_le`)

- **`mmax_le`** (`Bridge/Mmax.lean:142-156`): `MLNC.Mmax r ≤ PaperIV.Mmax r`. Let `s` be a member of the MLNC set,
  the minimal compression size over `K̄ = AlgebraicClosure K` of the coefficient matrices of `L`, with
  `commRank L = r`. Then `s` is a member of the Paper IV set.
  - The witness is the `K̄`-span of the images of the coefficient matrices; `K̄ : Type` is algebraically closed.
  - `ncrk_span_eq`: a spanning set and its span have the same compressions, so `ncrk` of the span is `s`.
  - `crk_span_eq` (`K̄` is infinite): the members of the span are the evaluations of the base change; over an
    infinite field their maximal rank is the generic rank; and `commRank` is unchanged by base change
    (`commRank_bc`). So `crk` of the span is `r`.

  The Paper IV set is bounded by `2r`, so `le_csSup` applies, and `csSup_le'` gives the claim. In `ℕ` this also
  holds if the MLNC set is empty.
- **`deltaM_le`** (`Bridge/Main.lean:13-18`): `PaperIV.deltaM r ≤ MLNC.deltaM r`.
  - From `mmax_le`, `min(r, MLNC.Mmax x) ≤ min(r, PaperIV.Mmax x)` pointwise.
  - So the MLNC maximum is at most the Paper IV maximum (`Finset.sup_mono_fun`).
  - Then `Nat.sub_le_sub_left` gives the claim.
- **Why this is the right direction.**
  - `δ_M` is antitone in `M`. `MLNC.Mmax` is the smaller function, so `MLNC.deltaM` is the larger defect.
  - `MLNC.thm_pr_ub` bounds `PR` by `4r − MLNC.deltaM r` and `2^d r − d · MLNC.deltaM r`, so a lower bound on
    `MLNC.deltaM` is what is needed.
  - `deltaM38` and `deltaM39` bound the smaller defect `PaperIV.deltaM` from below, and a lower bound on the smaller
    defect is one on the larger. The opposite inequality would be of no use here.
  - The lower bound is available for `PaperIV.deltaM` because `coupled38` and `coupled39` bound every space over
    every infinite field, hence the larger supremum over all algebraically closed `K : Type`.

### `pr_any_of`, case `d = 2` (`PartitionInf.lean:32-43`)

Write `r = CR(M)`, `δ = MLNC.deltaM r` and `δ' = PaperIV.deltaM r`.
1. `MLNC.thm_pr_ub` gives `PR ≤ 4r − δ` in `ℕ`.
2. `δ ≤ 2r ≤ 4r` (`deltaM_mlnc_le`, then `omega`), so `Nat.cast_sub` gives `((4r − δ : ℕ) : ℝ) = 4r − δ`. The
   natural subtraction does not truncate, and the real bound is exactly the natural one.
3. `c r^α ≤ δ' ≤ δ`: `hδ` at `r`, allowed by `hk : 2 ≤ r`, then the cast of `deltaM_le`.
4. Hence `PR ≤ 4r − δ ≤ 4r − c r^α`, by `linarith`.

### Case `d ≥ 3` (`:44-57`)

1. `2d < 2^d` for `d ≥ 3` (`PaperVII.two_mul_lt_two_pow`, `PaperVII/LogArith.lean:133`), so `2d ≤ 2^d`.
2. `dδ ≤ d · 2r = 2d · r ≤ 2^d r`. So `Nat.cast_sub` gives `((2^d r − dδ : ℕ) : ℝ) = 2^d r − dδ`, again without
   truncation. The cast normalization turns `((2^d r : ℕ) : ℝ)` into `2^d · r` and `((dδ : ℕ) : ℝ)` into `d · δ`.
3. Since `d ≥ 0`, `d · (c r^α) ≤ d · δ` (`mul_le_mul_of_nonneg_left`).
4. `c · d · r^α = d · (c r^α)` (`ring`), and `PR ≤ 2^d r − dδ ≤ 2^d r − c d r^α`.

No sign condition on `c` or `α` is needed: `c r^α` enters only through the inequality `c r^α ≤ δ` (step 3 of the
case `d = 2`), which in the case `d ≥ 3` is multiplied by `d ≥ 0`.

### `pr38_any`, `pr39_any` (`:69`, `:82`)

Both apply `pr_any_of` with `hδ := fun _ hr => deltaM38 hr`, resp. `deltaM39 hr`.
- `deltaM38 : 2 ≤ r → (2/3) r^{3/8} ≤ PaperIV.deltaM r` (`Partition.lean:110`), so `c = 2/3` and `α = 3/8`.
- `deltaM39 : 2 ≤ r → (1/2) r^{39/100} ≤ PaperIV.deltaM r` (`Partition39.lean:64`), so `c = 1/2` and
  `α = 39/100`.
- The conclusion of `pr_any_of` is then literally that of `pr38_any`, resp. `pr39_any`.
- Both lower bounds hold for `r ≥ 2`, the range that `hδ` requires and that the paper uses.
- `deltaM38` and `deltaM39` are those of version 2 (audited there), and they are unchanged.

### Paper and Lean

The Lean proof is the paper's (line 435), with two additional steps:
- the comparison of the two `δ_M` (`deltaM_le`), which the paper leaves implicit (its `δ_M` uses `M_F̄`, Paper III's
  uses the maximum over all fields);
- the side conditions of the natural-number subtractions. The paper works in `ℝ` and does not need them.

### Findings

No finding.

---

## (c) Build: PASS

- **Changes.** `diff -rq` of the version-2 and version-3 trees reports exactly three differences:
  - the new file `PaperVIII/PartitionInf.lean`;
  - `AxiomsCheck/PaperVIIIAxioms.lean`: the import at line 7 and the `#print axioms` lines 69–71 for `pr_any_of`,
    `pr38_any` and `pr39_any`;
  - `DEPS.txt`: `PaperVIII/PartitionInf.lean` is added to the axiom-check entry (line 49), and there is the new
    entry `PaperVIII/PartitionInf.lean PaperVIII/Partition39.lean` (line 168).

  There are no symbolic links. The 38 `PaperIII` modules, the 104 included modules and the other 23 `PaperVIII`
  modules are byte-identical to version 2.
- **`RESULTS.txt`.**
  - It has 170 lines: `START`, 168 lines with `rc=0` and `ALLDONE`. The build ran from 07:03:18 to 07:16:20 UTC.
  - The 168 names are exactly the 168 source modules, each once.
  - No module started before every module it imports (by `DEPS.txt`) had finished. `PartitionInf` was compiled
    after `Partition39`, and the axiom check after `PartitionInf`.
- **Per-module files.**
  - There are 168 `.out` and 168 `.time` files. All `.time` files report `Exit status: 0`, and each compiles the
    source file of its name.
  - All runs use the same Lean `v4.35.0` binary with `-DElab.async=false -DautoImplicit=false
    -DrelaxedAutoImplicit=false --threads=1`.
  - Only `AxiomsCheck_PaperIIIAxioms.out` and `AxiomsCheck_PaperVIIIAxioms.out` are non-empty. No output contains
    `warning`, `error` or `sorry`.
- **Axiom lines.**
  - `PaperVIII`: 63 lines, each `[propext, Classical.choice, Quot.sound]`, matching the 63 `#print axioms` lines
    one-to-one and in order. The last three are `pr_any_of`, `pr38_any` and `pr39_any`.
  - `deltaM_mlnc_le` is not printed. It is used by `pr_any_of`, so its axioms are part of that line.
  - `PaperIII`: 161 lines, matching its axiom check in order. 156 have the three axioms above, and 5 have
    `[propext, Quot.sound]` (`H12_strictMono`, `le_H12`, `H12_add_three_le`, `r0seq_le`, `defect_ge_of_threshold`),
    as in version 2.
- **Sources.**
  - `SOURCES.sha256` has 169 entries: the 168 `.lean` files and `DEPS.txt`. Every hash matches the version-3 tree,
    and the entry set equals its file set. No source file is newer than the list.
  - The 169 source hashes in the internal checksum list of the build agree with it. `DEPS.txt` in the log folder
    equals `src/DEPS.txt`.
  - So the clean build ran on exactly the audited sources.
- **`DEPS.txt`.** For all 168 modules, the entry equals the local imports, read from both `import` and
  `public import` lines. The only external root is `Mathlib`. The new module has one import,
  `PaperVIII.Partition39`, which is what line 168 lists.
- **Release copy.** I applied the four substitutions of the packaging tool in memory to the 338 files it would
  ship (all except `SOURCES.sha256` and the internal checksum list).
  - 169 files change: the 168 `.time` files and `RESULTS.txt`.
  - None keeps an absolute path, or a user, folder, build-run or machine name.

### Findings

No finding.

---

## (d) Hygiene: PASS with nits

- **Forbidden constructs.**
  - In the new module, `grep` finds none of `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `opaque`,
    `implemented_by`, `extern`, `macro`, `elab`, `syntax`, `unsafe`, `instance`, `attribute`, `variable` or `open`.
    There is no `open`: names outside the namespace `PaperVIII` are written in full.
  - In `PaperIII/`, `PaperVIII/` and `AxiomsCheck/`, `grep -w` finds none of `sorry`, `axiom`, `native_decide`,
    `set_option`, `admit`, `opaque`, `implemented_by`, `extern`, `macro`, `elab`, `syntax`, `run_cmd`, `#eval` or
    `unsafe`, apart from the `#print axioms` lines.
  - In the included modules the only hit is still `set_option linter.unusedSectionVars false`
    (`MLNC/TightSup.lean:14`).
- **Layout.**
  - The new module has lines of at most 114 characters (15 lines over 100, none over 120), no tabs and no trailing
    whitespace, and it ends with a newline.
  - Like `Partition.lean` and `Partition39.lean`, it uses plain `import`, without a `module` header.
- **Docstrings.** The module docstring (`:3-16`) is accurate:
  - `MLNC.thm_pr_ub` covers `CR(M) ≥ 2` with `F` infinite or `MRk_F(M) = CR(M)`;
  - `MLNC.deltaM` is at least `PaperIV.deltaM`, by `deltaM_le` with `mmax_le`;
  - the three bullets describe the three theorems.

  The docstrings of `deltaM_mlnc_le`, `pr38_any` and `pr39_any` state their conclusions and hypotheses correctly,
  including `F, a, b : Type` and "no named input". For `pr_any_of`, see finding 1.

### Findings

1. **NIT, `PartitionInf.lean:3-16` and `:23-24`.**
   - The module docstring does not list `deltaM_mlnc_le`.
   - It writes `δ_M` both for the defect of the MLNC modules (`:20`) and for `PaperIV.deltaM` (`:10`, `:12`, `:24`).
   - The docstring of `pr_any_of` does not mention `CR(M) ≥ 2` (`hk`), and does not say which `δ_M` its hypothesis
     bounds.
   - Fix (optional; the module and the axiom check would have to be compiled again):
     - in `:23-24`, write "…from `PaperIV.deltaM r ≥ c r^α` for `r ≥ 2`, for an `𝓜_d`-matrix with `CR(M) ≥ 2`
       over a field `F` that is infinite or has `MRk_F(M) = CR(M)`";
     - in the module docstring, add "`deltaM_mlnc_le` — `MLNC.deltaM r ≤ 2r`, for the natural-number
       subtractions".
2. **NIT, `PaperVIII/Main.lean:42-53` (unchanged since version 2).** The library summary is now incomplete.
   - It says that Theorem 1.2 (2)–(3) are in `Coupled39.lean`, `Partition.lean` and `Partition39.lean`.
   - It lists the partition-rank bounds only "over a finite field with `MRk_F(M) = r` (`pr38`, `pr39`)".
   - Nothing it says is false, but it does not mention `PartitionInf.lean`, `pr38_any` or `pr39_any`.
   - Fix, either:
     - add "and, under the paper's hypothesis (`F` infinite or `MRk_F(M) = r`), in the encoding of the MLNC
       modules (`pr38_any`, `pr39_any`, `PartitionInf.lean`)". This needs a new clean build, since the axiom check
       imports `Main.lean`; or
     - leave `Main.lean` as it is, and say in `FORMALIZATION.md` that its summary describes versions 1 and 2.

---

## (e) Documents: PASS with nits

### What I checked

- **Counts.**
  - Modules: 38 `PaperIII`, 24 `PaperVIII` and 104 included (18/10/37/21/14/4), plus 2 axiom checks, 168 in all.
    So `FORMALIZATION.md:28` and `:316-317` are right, as are the release description, line 17 and the release description, line 129.
  - Axiom check: 63 declarations = 16 + 47.
    - The first 16 printed are those of version 1, all named in `Main.lean`.
    - The other 47 (the 44 of version 2 and the 3 new ones) are all in the Lean column of the statements table.
    - So `FORMALIZATION.md:30-31` and the release description, line 24 are right. The `PaperIII` check has 161.
- **Placeholders.** `NLINES8`, `NLINESALL`, `DOI_P7LEAN`, `DOI_P8V1` and `DOI_P8V2` each occur once, all in
  the release description (lines 17, 27, 21, 34 and 34), and nowhere in the other two documents.
  - For packing: the 24 `PaperVIII` modules have 4,810 lines (version 2: 4,726, plus 84).
  - All 168 files have 36,575 lines (version 2: 36,487, plus 84 for the new module and 4 for the axiom check).
  - The DOI of version 1 of this record is `10.5281/zenodo.25510861`, as in the version-2 release description.
- **The new table row** (`FORMALIZATION.md:74`) names the right theorems, file, conclusions, field hypothesis
  and inputs. For nits, see finding 4.
- **The new bullet of note 19** (`FORMALIZATION.md:227-231`) is right in every claim:
  - `MLNC.thm_pr_ub` covers the paper's hypothesis;
  - the four names of the MLNC encoding are correct;
  - `MLNC.deltaM ≥ PaperIV.deltaM`, by `MLNCBridge.deltaM_le` with `MLNCBridge.mmax_le`.

  For nits, see finding 3.
- **Differences, item 10** (`FORMALIZATION.md:288-295`) is right:
  - the two encodings, with the theorems in each;
  - `F, a, b : Type`, which holds for both;
  - the unchanged sentence on the first claim.
- **"Not formalized"** (`FORMALIZATION.md:302-312`).
  - The line "In Theorem 1.2 (3), the partition-rank bounds over an infinite field" is removed. That is correct,
    since `pr38_any` and `pr39_any` cover every infinite field.
  - The remaining items are still accurate. For Theorem 1.2 (3), only the first claim for `39/100 < α < α₂*` is
    missing, since the paper states partition-rank bounds only for the two explicit pairs.
- **The Build section** (`FORMALIZATION.md:314-318`) gives 168 modules, correctly.
- **The section "What is new in version 3"** (the release description, lines 32–42) is right:
  - the bounds, the names, the module and the encoding;
  - `MLNC.thm_pr_ub`;
  - the comparison with version 2;
  - the list of changed files, by `diff -rq`.

  For nits, see findings 5–7.
- **The section "What version 2 added"** (the release description, lines 44–72) is the version-2 section "What is new in version 2"
  with only the heading and the first sentence changed. Its DOI sentence moved to line 34.
  - It is accurate as a record of version 2.
  - Its closing sentence on the files of version 1 still holds in version 3, since `Main.lean` is unchanged.
- **The summaries.** "What is formalized" (the release description, lines 86–89) and "Not formalized" (the release description, lines 114–124)
  are updated consistently with `FORMALIZATION.md`.
- **`NOVELTY.md:12-13`** is right. The rest is unchanged. I did not repeat the web searches that its date line
  says were repeated for this version.
- **Public wording.**
  - The three documents, the new module and the changed axiom check contain none of the following:
    - an absolute path;
    - an internal name of a work folder, agent, session or build run;
    - a generic reference to AI developers;
    - either of the two words excluded for results stated without hypotheses;
    - build-machine jargon.
  - "No named input" is used throughout.
  - The remaining matches are generic:
    - "from-scratch" (`FORMALIZATION.md:316`);
    - "AI agents" in the acknowledgement (the release description, line 166), unchanged, and accepted in the audit of version 2;
    - the name of a cast tactic inside the Lean proof.
  - None of the strings that the packaging tool rejects occurs.
  - No document has a byte-order mark, a carriage return, a tab or a control character.

### Findings

1. **MINOR, the release description, lines 136–137.** The Layout says that `AUDIT.md` and `AUDIT_RESOLUTION.md` contain "the
   independent audits (of versions 1 and 2) and the responses to them". Once this audit is shipped in `AUDIT.md`,
   as intended, that is wrong. Fix: "(of versions 1, 2 and 3)", or "(of each version)".
2. **NIT, `FORMALIZATION.md:24-25`.**
   - The list of what the included modules provide still ends with "Paper III, Theorem 1.3 (1)–(2) for finite
     fields as proved there (`MLNCBridge.PaperIII_Thm13_holds`, used for the partition-rank bounds)".
   - The partition-rank bounds of version 3 use `MLNC.thm_pr_ub`, over every field under the paper's hypothesis,
     with `MLNCBridge.deltaM_le` and `MLNCBridge.mmax_le`.
   - Fix: "…and Paper III, Theorem 1.3 (2) as proved there: in the MLNC encoding under the paper's hypothesis
     (`MLNC.thm_pr_ub`, used for `pr38_any`, `pr39_any`), and for finite fields in the Paper IV encoding
     (`MLNCBridge.PaperIII_Thm13_holds`, used for `pr38`, `pr39`)".
3. **NIT, `FORMALIZATION.md:218-234` (note 19).**
   - The heading (`:218`) names only `Partition.lean` and `Partition39.lean`. Add `PartitionInf.lean`.
   - Line 221 says "`pr38` and `pr39` do not depend on it" (the identification of `PaperIV.Mmax` with Paper III's
     `M(r)`). Neither do `pr38_any` and `pr39_any`, which are stated with `PR`, `CR` and `MRk`. Reading the
     hypothesis of `pr_any_of`, a bound on `PaperIV.deltaM`, as a bound on Paper III's `δ_M` does. Fix: "`pr38`,
     `pr39`, `pr38_any` and `pr39_any` do not depend on it; the hypothesis of `pr_any_of` is a bound on
     `PaperIV.deltaM`".
   - The new bullet says "combine it" (`:227`), referring back over the previous bullet. The old bullet, which now
     follows it, says "`pr38` and `pr39` combine this" (`:232`), where "this" now reads as the new bullet. Fix:
     "combine these bounds on `δ_M` with" in both bullets, or move the new bullet after the old one.
4. **NIT, `FORMALIZATION.md:74`.**
   - "from `δ_M(r) ≥ c r^α`" omits the range `r ≥ 2` of the hypothesis of `pr_any_of` (`PartitionInf.lean:25`).
     The neighbouring row (`:73`) gives such ranges.
   - Fix: "from `δ_M(r) ≥ c r^α` (`r ≥ 2`)".
   - Optionally, add "in the encoding of the Paper IV modules" to row `:72`, to set it apart from row `:74`.
5. **NIT, the release description, line 34.** The line has 111 characters now, and 141 once the two 23-character DOIs replace
   `DOI_P8V1` and `DOI_P8V2`. Every other line outside a table stays within 120 after filling. Fix: break the line
   after "version 2 is Zenodo `DOI_P8V2`.".
6. **NIT, the release description, lines 35–40.**
   - The new section does not say that `pr38_any` and `pr39_any` are for `F, a, b : Type`.
   - The version-2 bullet (the release description, lines 58–59) and Differences, item 10, both do. The audit of version 2, (e),
     finding 6, asked for this wording.
   - The section also does not mention the general form `pr_any_of`.
   - Fix: "(`pr38_any`, `pr39_any`, for `F, a, b : Type`, with the general form `pr_any_of`, in the new module
     `PartitionInf`)".
7. **NIT, the release description, lines 41–42.**
   - "(new entries)" is incomplete. `DEPS.txt` also gains a dependency in its existing axiom-check entry (line 49),
     and the axiom check gains an import.
   - The version-2 wording was "(new entries, and new dependencies of the axiom-check entry)".
   - Fix: "(new entries, and a new dependency of the axiom-check entry)".

---

## Overall verdict: PASS with nits

| Part | Verdict |
|---|---|
| (a) Statements | PASS |
| (b) Proofs | PASS |
| (c) Build | PASS |
| (d) Hygiene | PASS with nits |
| (e) Documents | PASS with nits |

- **Statements.** `pr38_any` and `pr39_any` state the four partition-rank bounds of Theorem 1.2 (3) under the
  paper's hypothesis.
  - `Infinite F ∨ MRk_F(M) = CR(M)` is equivalent to the paper's "infinite, or finite with `MRk_F(M) = r`".
  - They require `r = CR(M) ≥ 2` and `F, a, b : Type`.
  - They have no named input.
  - The MLNC definitions of `𝓜_d`-matrices, `PR_F`, `CR` and `MRk_F` are the paper's.
  - `pr_any_of` gives the same bounds with defect `c r^α` from `PaperIV.deltaM r ≥ c r^α` (`r ≥ 2`).
- **Proofs.** I re-derived the steps by hand:
  - the direction of `MLNCBridge.deltaM_le`: `MLNC.Mmax ≤ PaperIV.Mmax`, hence `PaperIV.deltaM ≤ MLNC.deltaM`, so
    the lower bounds on `PaperIV.deltaM` pass to the defect in `MLNC.thm_pr_ub`;
  - the two natural-number subtractions, which do not truncate (`δ ≤ 2r ≤ 4r`, `dδ ≤ 2dr ≤ 2^d r`);
  - the use of `deltaM38` and `deltaM39` at `r = CR(M) ≥ 2`.
- **Build.** The clean build of version 3 compiled all 168 modules with `rc=0` and no messages.
  - All 63 + 161 axiom lines are within `propext`, `Classical.choice` and `Quot.sound`.
  - `SOURCES.sha256` matches the version-3 tree exactly.
  - `DEPS.txt` matches the imports.
  - Apart from the new module, the axiom check and `DEPS.txt`, the tree is identical to version 2.

No BLOCKER and no MAJOR finding.

Fix needed before release (MINOR, documents only, no new build):
- the release description, lines 136–137: the audits shipped are those of versions 1–3 ((e) 1).

Optional (NIT):
- documents, no new build:
  - `FORMALIZATION.md:24-25`: the included modules also provide `MLNC.thm_pr_ub` ((e) 2);
  - `FORMALIZATION.md:218-234`: note 19, heading, dependence sentence and back-references ((e) 3);
  - `FORMALIZATION.md:74`: the range `r ≥ 2` ((e) 4);
  - the release description, line 34: line length after filling ((e) 5);
  - the release description, lines 35–40: `F, a, b : Type` and `pr_any_of` ((e) 6);
  - the release description, lines 41–42: the change to the axiom-check entry ((e) 7);
- Lean docstrings, which would need a new clean build:
  - `PartitionInf.lean:3-16`, `:23-24` ((d) 1);
  - `Main.lean:42-53` ((d) 2), or a sentence in `FORMALIZATION.md` instead.

Observation: the logs must be shipped sanitized, as the packaging tool does (checked in memory, (c)), and without
`SOURCES.sha256` and the internal checksum list of the build.


---

# Part 5: version 3, second stage

# Audit of version 3, final sources: Paper VIII, the root `α₁*` of Theorem 1.1, and the first-stage fixes

Scope:
- the new module `PaperVIII/Roots1.lean` (179 lines): `f1_eq`, `rpow_lt_rpow_base_exp`, `f1_lt_of_lt`, `one_lt_f1`,
  `f1_root_unique`, `two_rpow_third_bounds`, `g2_third_lt`, `f1_third`, `one_lt_f1_38`, `f1_continuousOn`,
  `f1_root`, `f1_root_bounds` and `f1_lt_one_of_lt`, together with what it uses from `PaperVIII/Exponents.lean`
  (unchanged since version 2): the definition `f1` and `lt_38_of_f1_le_one`;
- the nine responses to the audit of the first stage of version 3 (1 MINOR, 8 NITs), checked against the files;
- the source changes from the first stage of version 3 to the final sources of version 3;
- the clean build of the final sources of version 3 (shipped as `logs/full/`);
- the passages of `FORMALIZATION.md`, `NOVELTY.md` and the release description that changed after the first stage,
  the counts they give, and the public wording of all three documents and of `AUDIT_RESOLUTION.md`.

Everything audited in the first stage of version 3 and in earlier audits was checked only for being unchanged.

Sources and method:
- Paper VIII, `main.tex`, read as text:
  - Theorem 1.1 (lines 72–92): `x := 2^{−α}`, "`α₁* ≈ 0.354366 > 1/3` the unique positive root of `f₁(α) = 1`"
    (line 73), the definition of `f₁` (line 75), part (1) for every `0 < α < α₁*` (line 79);
  - the proof of the claims on `α₁*` (lines 195–200), and the use of `f₁(α) < 1` at line 213;
  - the abstract (line 47).
- The sources and documents of the first stage of version 3, and the version-2 tree. By `diff -r`, the version-2
  tree equals the `lean/` tree of the tarball shipped with version 2 (extracted into a scratch folder).
- The documents in their pre-release form. `FORMALIZATION.md` and `NOVELTY.md` are copied verbatim by the
  packaging tool; in the release description the placeholders are filled in within their lines. So all line
  numbers below are those of the shipped files.
- I built nothing and ran no Lean or Lake. All checks are read-only: `diff`, `cmp`, `sha256sum`, `grep`, and
  Python checks of my own, run outside the source tree:
  - exact rational arithmetic (`fractions`) for every numerical bound of the new module, and a floating-point
    bisection for the value of `α₁*`;
  - a log checker (names, exit codes, dependency order, commands, outputs, axiom lines, source hashes);
  - an import checker for `DEPS.txt` (`import` and `public import`);
  - a comment stripper, to compare code with comments removed;
  - line-length (after filling the placeholders), wording and byte scans;
  - an in-memory run of the log sanitization of the packaging tool.
- I re-derived every step of the new proofs by hand. That the Lean steps compile I take from the clean build,
  which I checked (part (d)).

---

## (a) Statements: PASS

### The definition (`Exponents.lean:23-26`)

`f1 α = ((1 − 2^{−α}) / 2^{−α})^{1/α} + ((2 − 2^{−α} − (2^{−α})²) / (2^{−α})²)^{1/α}`, where `2^{−α}` and the
outer powers are `Real.rpow` and `(·)²` is the natural square. With `x = 2^{−α}` this is literally the paper's
`f₁(α) = ((1 − x)/x)^{1/α} + ((2 − x − x²)/x²)^{1/α}` (`main.tex:73-75`). The name `f1` is defined only once in
the tree. No module of the package declares notation or macros, and its only instance declaration
(`PaperIII/Generic.lean:147`, for the `Fintype` and `DecidableEq` fields of a structure) cannot change the meaning
of `^` or `/` on `ℝ`.

### The new theorems and all their hypotheses

All numerals are in `ℝ`. `y_γ` stands for `(2 : ℝ) ^ γ` and `g₂(y) = 2y² − y − 1` (written out in the Lean).

| Lean (`Roots1.lean`) | Conclusion | Every hypothesis |
|---|---|---|
| `f1_eq` (`:22-23`) | `f1 α = (y_α − 1)^{1/α} + (2y_α² − y_α − 1)^{1/α}` | `α : ℝ` (any) |
| `rpow_lt_rpow_base_exp` (`:33-34`) | `b₁^p < b₂^q` | `0 < b₁ < b₂ ≤ 1`, `0 < q ≤ p` |
| `f1_lt_of_lt` (`:41-42`) | `f1 α < f1 β` | `0 < α < β`, `g₂(y_β) ≤ 1` |
| `one_lt_f1` (`:60`) | `1 < f1 α` | `0 < α`, `1 < g₂(y_α)` |
| `f1_root_unique` (`:69`) | `α = β` | `0 < α`, `0 < β`, `f1 α = 1`, `f1 β = 1` |
| `two_rpow_third_bounds` (`:84`) | `12599/10000 < 2^{1/3} ∧ 2^{1/3} < 126/100` | none |
| `g2_third_lt` (`:100`) | `g₂(2^{1/3}) < 9153/10000` | none |
| `f1_third` (`:106`) | `f1 (1/3) < 1` | none |
| `one_lt_f1_38` (`:123`) | `1 < f1 (3/8)` | none |
| `f1_continuousOn` (`:129`) | `ContinuousOn f1 (Set.Icc (1/3) (3/8))` | none |
| `f1_root` (`:150`) | `∃! α₁ : ℝ, 0 < α₁ ∧ f1 α₁ = 1` | none |
| `f1_root_bounds` (`:157`) | `1/3 < α₁ ∧ α₁ < 3/8` | `0 < α₁`, `f1 α₁ = 1` |
| `f1_lt_one_of_lt` (`:172`) | `f1 α < 1` | `0 < α < α₁`, `f1 α₁ = 1` |

- No theorem takes a type-class or `Prop` argument besides those listed. `f1_root` has no hypothesis at all, so
  it is a genuine existence and uniqueness statement, not a conditional one.
- `f1_root_bounds` and `f1_lt_one_of_lt` are stated for an arbitrary root rather than for a named constant. By
  `f1_root` there is exactly one positive root, so they are statements about `α₁*`. In `f1_lt_one_of_lt` the
  root need not be assumed positive: `0 < α < α₁` forces it.
- The three theorems printed by the axiom check (`f1_root`, `f1_root_bounds`, `f1_lt_one_of_lt`) say exactly what
  the documents claim: the positive root of `f₁(α) = 1` exists and is unique, it satisfies `1/3 < α₁* < 3/8`, and
  `f₁(α) < 1` for every `0 < α < α₁*`.

### Comparison with the paper (`main.tex:73`, `:195-200`)

| Claim of the paper | Lean |
|---|---|
| `f₁(α) = 1` has a unique positive root `α₁*` (line 73; proof, line 200) | `f1_root` |
| `α₁* > 1/3` (line 73) | `f1_root_bounds` (first conjunct) |
| `α₁* ≈ 0.354366` (lines 73, 200) | not formalized; the Lean has `1/3 < α₁* < 3/8`, as the documents say |
| `f₁(α) < 1` for every `0 < α < α₁*` (line 200) | `f1_lt_one_of_lt` |
| `f₁` strictly increasing on `(0, α₀]`, `α₀ = log₂((1 + √17)/4)` (lines 196–200) | `f1_lt_of_lt`, in an equivalent form (below) |
| `f₁(α) > 1` for `α > α₀` (line 200) | `one_lt_f1`, in an equivalent form (below) |
| `lim_{α→0⁺} f₁(α) = 0` and `α₁* < α₀ ≈ 0.3570` (proof only) | not formalized and not needed; the Lean's `3/8` is weaker than `α₀` |

- **The hypothesis of `f1_lt_of_lt`.** For `y > 1`, `2y² − y − 1 ≤ 1` is `2y² − y − 2 ≤ 0`, that is
  `y ≤ y₀ = (1 + √17)/4`, that is `β ≤ α₀`. So `f1_lt_of_lt` is exactly the paper's monotonicity on `(0, α₀]`,
  and the hypothesis of `one_lt_f1` is exactly the paper's `α > α₀`; the Lean avoids naming `y₀` and `α₀`.
- **The value.** Independently of the Lean, a bisection of `f₁(α) = 1` on `[1/3, 3/8]` gives
  `α₁* = 0.3543661…`, which agrees with the paper's `0.354366` and lies in the Lean interval `(1/3, 3/8)`. Also
  `α₀ = 0.3570186…`, as in the paper.
- **Theorem 1.1 (1).** `thm11_1` (version 2) holds for every positive root `α₁` and every `0 < α < α₁`. With
  `f1_root` this gives the bound for every `0 < α < α₁*`, as the documents say. The combination is a direct
  instantiation; it is not stated as one Lean theorem, and the documents do not claim that it is.

### Findings

No finding.

Observation on the paper (not on the record): the abstract (`main.tex:47`) gives `α₁* ≈ 0.3543` and
`α₂* ≈ 0.3948`, while Theorems 1.1 and 1.2 give `0.354366` and `0.394886`, which round to `0.3544` and `0.3949`.
The abstract truncates. The record quotes only the values of the theorems.

---

## (b) Proofs: PASS

Write `y = 2^α`, `g₁(y) = y − 1` and `g₂(y) = 2y² − y − 1 = (2y + 1)(y − 1)`.

### `f1_eq` (`Roots1.lean:22-30`)

`2^{−α} = y⁻¹` (`Real.rpow_neg`, base `2 ≥ 0`), and `y > 0` for every real `α`. Then
`(1 − y⁻¹)/y⁻¹ = y − 1` and `(2 − y⁻¹ − y⁻²)/y⁻² = 2y² − y − 1` (`field_simp`). So the identity holds for every
`α`, not only for `α > 0`.

### `rpow_lt_rpow_base_exp` (`:33-37`)

`b₁ < b₂ ≤ 1` gives `b₁ < 1`, so `b₁^p ≤ b₁^q` for `q ≤ p` (`Real.rpow_le_rpow_of_exponent_ge`, which needs
`0 < b₁ ≤ 1`). Then `b₁^q < b₂^q` for `0 ≤ b₁ < b₂` and `q > 0` (`Real.rpow_lt_rpow`).

### `f1_lt_of_lt` (`:41-57`)

From `0 < α < β`: `1 < y_α < y_β` and `0 < 1/β ≤ 1/α`. The lemma above is applied twice, with `p = 1/α` and
`q = 1/β`, so the exponent decreases from `1/α` to `1/β` while the base increases.
- **First base.** `0 < y_α − 1 < y_β − 1`. For `y_β − 1 ≤ 1`, the hypothesis gives `2y_β² − y_β − 2 ≤ 0`, and the
  supplied product `y_β (y_β − 1) > 0` gives `−2y_β² + 2y_β < 0`. Their sum is `y_β − 2 < 0`. So the single
  hypothesis on `g₂(y_β)` also bounds the first base (in fact `g₁ ≤ g₂/3 ≤ 1/3` for `y ≥ 1`).
- **Second base.** `g₂(y_α) = (2y_α + 1)(y_α − 1) > 0`;
  `g₂(y_β) − g₂(y_α) = (y_β − y_α)(2(y_β + y_α) − 1) > 0` (both products are the hints given to `nlinarith`, and
  expand to exactly the required quantities); and `g₂(y_β) ≤ 1` is the hypothesis.
- Adding the two strict inequalities gives `f₁(α) < f₁(β)`.

So both bases increase and stay in `(0, 1]`, and the hypothesis `2y_β² − y_β − 1 ≤ 1` suffices for both.

### `one_lt_f1`, `f1_root_unique` (`:60-81`)

- `one_lt_f1`: `(y − 1)^{1/α} > 0` since `y > 1`, and `g₂(y)^{1/α} > 1` since `g₂(y) > 1` and `1/α > 0`
  (`Real.one_lt_rpow`).
- `f1_root_unique`: for `α < β`, either `g₂(y_β) ≤ 1` and `f₁(α) < f₁(β)`, or `g₂(y_β) > 1` and `f₁(β) > 1`; both
  contradict `f₁(α) = f₁(β) = 1`. The case `β < α` is symmetric.

### The numerical bounds (`:84-126`), checked with exact fractions

- **`two_rpow_third_bounds`.** `(2^{1/3})³ = 2` (`Real.rpow_natCast`, `Real.rpow_mul`). Cubing is monotone on
  `[0, ∞)`, and `1.2599³ = 1999899757799/10¹² = 1.999899757799 < 2 < 2.000376 = 250047/125000 = 1.26³`.
- **`g2_third_lt`.** `(1.26 − y)(2y + 1.52) = −2y² + y + 1197/625 > 0` for `y < 1.26`, so
  `g₂(y) < 1197/625 − 1 = 572/625 = 0.9152 < 0.9153`. (The true value is `g₂(2^{1/3}) = 0.914881…`.)
- **`f1_third`.** The exponent `1/(1/3)` is rewritten to the natural number `3`. Then `0 < y − 1 < 0.26`,
  `0 < g₂(y) < 0.9153` (positivity from `(2y + 1)(y − 1) > 0`), and
  `0.26³ + 0.9153³ = 2197/125000 + 766814624577/10¹² = 784390624577/10¹² = 0.784390… < 1`.
  (The true value is `f₁(1/3) = 0.78332…`.)
- **`one_lt_f1_38`** is `lt_38_of_f1_le_one` at `α = 3/8` (`Exponents.lean:29-46`). There, `le_rpow38`
  (`Thr38.lean:91`) gives `2^{3/8} ≥ 1.29` from `1.29⁸ = 76686282021340161/10¹⁶ = 7.6686… ≤ 8 = 2³`; for
  `y ≥ 1.29`, `g₂(y) ≥ g₂(1.29) = 5191/5000 = 1.0382 ≥ 1`; so `f₁(α) ≥ (y − 1)^{1/α} + 1 > 1` for every
  `α ≥ 3/8`. (The true value is `f₁(3/8) = 1.2272…`.)

### `f1_continuousOn` (`:129-147`)

`f1` agrees on `[1/3, 3/8]` with the form of `f1_eq` (`ContinuousOn.congr`). `α ↦ 2^α` is continuous (base
`2 ≠ 0`); `α ↦ 1/α` is continuous on the interval, where `α ≥ 1/3 > 0`; and `(u, v) ↦ u^v` is continuous wherever
`v > 0`, which `ContinuousOn.rpow` accepts through its second alternative. Sums, products and the square follow.
No positivity of the bases is needed.

### `f1_root`, `f1_root_bounds`, `f1_lt_one_of_lt` (`:150-177`)

- **Existence.** `intermediate_value_Icc` on `[1/3, 3/8]` with `f₁(1/3) < 1 < f₁(3/8)` gives `c ∈ [1/3, 3/8]` with
  `f₁(c) = 1`; `c ≥ 1/3 > 0`. **Uniqueness** is `f1_root_unique`. The result has the shape of `∃!`.
- **`f1_root_bounds`.** Upper bound: `lt_38_of_f1_le_one`. Lower bound: if `α₁ < 1/3`, then `g₂(2^{1/3}) < 0.9153`
  allows `f1_lt_of_lt` with `β = 1/3`, so `1 = f₁(α₁) < f₁(1/3) < 1`; if `α₁ = 1/3`, then `f₁(1/3) < 1`
  contradicts `f₁(α₁) = 1`.
- **`f1_lt_one_of_lt`.** If `g₂(y_{α₁}) ≤ 1`, then `f₁(α) < f₁(α₁) = 1`; otherwise `f₁(α₁) > 1`, which contradicts
  `f₁(α₁) = 1`.

### Paper and Lean

- The paper proves the monotonicity by differentiating `log g_j(y)/log y` on `(1, y₀]` (lines 196–199). The Lean
  compares bases and exponents directly; the two routes give the same interval (part (a)).
- The paper obtains the root from `lim_{α→0⁺} f₁(α) = 0` and `f₁(α₀) > 1` (line 200). The Lean uses the
  intermediate value theorem on `[1/3, 3/8]`, with the two numerical bounds above.
- Informational: the module docstring (`Roots1.lean:14-15`) derives `1/3 < α₁* < 3/8` "from
  `f₁(1/3) < 1 < f₁(3/8)`". The Lean proof of the upper bound uses the stronger `lt_38_of_f1_le_one` directly.
  With the intermediate value theorem and uniqueness, the stated reason is also valid, so nothing needs to change.

### Findings

No finding.

---

## (c) First-stage fixes: PASS with nits

The response (`AUDIT_RESOLUTION.md`) numbers the points 1–9 in the order of the overall verdict of the first-stage
audit: 1 is the MINOR finding (e) 1, points 2–7 are the NITs (e) 2–(e) 7, and points 8–9 are the NITs (d) 1–(d) 2.

| Point | First-stage finding | Evidence in the final sources and documents | Status |
|---|---|---|---|
| 1 | (e) 1, MINOR: the audits listed in the Layout | release description `:144-145`: "the independent audits (of versions 1, 2 and 3)" | present, correct, complete |
| 2 | (e) 2: the sources of the partition-rank bounds | `FORMALIZATION.md:24-26` names `MLNCBridge.PaperIII_Thm13_holds` (finite fields, Paper IV encoding) and `MLNC.thm_pr_ub` (the paper's hypothesis, MLNC encoding) | present; see finding 2 |
| 3 | (e) 3: note 19 | heading names `PartitionInf.lean` (`FORMALIZATION.md:220`); "`pr38`, `pr39`, `pr38_any` and `pr39_any` do not depend on it" (`:223`); "combine these bounds on `δ_M`" (`:229`) and "combine them" (`:234`), right after "the bounds on `δ_M` above" (`:233`) | present, correct |
| 4 | (e) 4: `r ≥ 2` in the table | `FORMALIZATION.md:76`: "from `δ_M(r) ≥ c r^α` (`r ≥ 2`)" | present, correct, complete |
| 5 | (e) 5: a long line | release description `:34` now ends after the second DOI: 112 characters once both 23-character DOIs are filled in | present, correct, complete |
| 6 | (e) 6: `F, a, b : Type` and `pr_any_of` | release description `:38` ("`F, a, b : Type`") and `:40` (`pr_any_of`) | present; see (e), finding 2 |
| 7 | (e) 7: the dependencies | release description `:50`: "(new entries, and new dependencies of the axiom-check entry)" | present, correct, complete |
| 8 | (d) 1: docstrings of `PartitionInf.lean` | `:12` lists `deltaM_mlnc_le`; `:13-14` and `:25-27` say that the hypothesis of `pr_any_of` is on `PaperIV.deltaM`; `:25-26` state `CR(M) ≥ 2` | present, correct, complete |
| 9 | (d) 2: the summary of `Main.lean` | `Main.lean:53-55` (`pr38_any`, `pr39_any`, `PartitionInf.lean`), `:57-58` (`Roots1.lean`); release description `:49` lists `PaperVIII/Main.lean` (docstring) | present; see finding 1 |

- **Point 7 is exact.** Relative to version 2, `DEPS.txt` gains the entries of `PartitionInf.lean` and
  `Roots1.lean` (lines 168–169), and the axiom-check entry (line 49) gains both as dependencies. The axiom check
  gains two imports (lines 7–8) and six `#print axioms` lines (70–75).
- **Point 8 is accurate.** In `pr_any_of`, `hk : 2 ≤ MLNC.commRank M` is `CR(M) ≥ 2`, and `hδ` bounds
  `PaperIV.deltaM r`; `deltaM_mlnc_le` is `MLNC.deltaM r ≤ 2 * r`.
- **Points 8 and 9 change only docstrings.** With comments and docstrings removed, `PartitionInf.lean` and
  `Main.lean` have the same token streams as in the first stage (671 and 4 tokens).
- **Point 3, informational.** The first-stage audit also suggested adding "the hypothesis of `pr_any_of` is a bound
  on `PaperIV.deltaM`" to note 19. This was not done, and the response does not claim it. The convention of note 19
  (`M(r)` is `PaperIV.Mmax r`), the table row `:76` and the docstrings of `PartitionInf.lean` cover it.
- **The general claims of the response** are right: one MINOR point and eight NITs, all applied. The docstring
  changes were followed by a new clean build, the one of part (d), which the packaging tool ships as `logs/full/`.

### Findings

1. **NIT, `PaperVIII/Main.lean:42`.** The lead sentence "Theorem 1.2 (2)–(3) are in the modules `Coupled39.lean`,
   `Partition.lean` and `Partition39.lean`, which are not imported here either" still omits `PartitionInf.lean`,
   which the bullet at `:53-55` now names. The sentence at `:57-58` cites `f1_lt_one_of_lt` without stating it.
   - Fix (optional): "…, `Partition39.lean` and `PartitionInf.lean`, …", and at `:58` "…, it lies in
     `(1/3, 3/8)`, and `f₁(α) < 1` below it (…)".
   - A docstring change in `Main.lean` needs a new clean build, since the axiom check imports it. The bullet
     already makes the summary complete, so this can wait for the next change of the Lean sources.
2. **NIT, `FORMALIZATION.md:24-26`.** The text says "Paper III, Theorem 1.3 as proved there", for both
   theorems. `MLNCBridge.PaperIII_Thm13_holds` is Theorem 1.3 (1)–(2) (`Bridge/Main.lean:58-62`). But
   `MLNC.thm_pr_ub` is only Theorem 1.3 (2), the partition-rank bound (`MLNC/Main.lean:40-41`,
   `MLNC/Spec9.lean:24-31`). The first-stage text said "(1)–(2)".
   - Fix: "Paper III, Theorem 1.3 as proved there: parts (1)–(2) for finite fields in the encoding of the Paper IV
     modules (`MLNCBridge.PaperIII_Thm13_holds`), and part (2) with the paper's hypothesis in the encoding of the
     MLNC modules (`MLNC.thm_pr_ub`); these give the partition-rank bounds."
3. **NIT, `AUDIT_RESOLUTION.md`, points 2–9.** The labels "nit 2" to "nit 9" are not those of the first-stage
   audit, which labels its findings (d) 1–2 and (e) 1–7 and has no global numbering of nits ("nit 8" is (d) 1).
   Readers of the published files would need the key given above.
   - Fix: cite the audit's labels, e.g. "(minor, (e) 1)", "(nit, (e) 2)", …, "(nit, (d) 2)".

---

## (d) Build and hygiene: PASS

- **Changes from the first stage.** `diff -rq` reports exactly five differences:
  - the new file `PaperVIII/Roots1.lean`;
  - `PaperVIII/PartitionInf.lean` (lines 12–14 and 25–27) and `PaperVIII/Main.lean` (lines 53–58): docstrings
    only. With comments and docstrings removed, the code is unchanged (part (c));
  - `AxiomsCheck/PaperVIIIAxioms.lean`: the import at line 8 and the `#print axioms` lines 73–75 for `f1_root`,
    `f1_root_bounds` and `f1_lt_one_of_lt`. With comments removed, the files differ by exactly these 11 tokens;
  - `DEPS.txt`: `PaperVIII/Roots1.lean` is added to the axiom-check entry (line 49), and there is the new entry
    `PaperVIII/Roots1.lean PaperVIII/Exponents.lean` (line 169).

  There are no symbolic links. The other 165 modules are byte-identical to the first stage. The first-stage tree
  still matches the source list of its own clean build (169 hashes), so the comparison is with the audited first
  stage.
- **Changes from version 2.** Against the version-2 tree, `diff -rq` reports the two new modules
  `PartitionInf.lean` and `Roots1.lean`, and changes to `Main.lean`, the axiom check and `DEPS.txt` only. That is
  the list in the release description (lines 47–50).
- **`RESULTS.txt`.**
  - It has 171 lines: `START`, 169 lines with `rc=0` and `ALLDONE`. The build ran on 2026-12-22 from 07:45:15 to
    07:53:39 UTC.
  - The 169 names are exactly the 169 source modules, each once.
  - No module started before every module it imports (by `DEPS.txt`) had finished. `Roots1` ran from 07:52:23
    (when `Exponents` finished) to 07:52:30, and the `PaperVIII` axiom check ran last (07:53:36–07:53:39).
- **Per-module files.**
  - There are 169 `.out` and 169 `.time` files. All `.time` files report `Exit status: 0`, and each compiles the
    source file of its name.
  - All runs use the same Lean `v4.35.0` binary with `-DElab.async=false -DautoImplicit=false
    -DrelaxedAutoImplicit=false --threads=1`.
  - Only `AxiomsCheck_PaperIIIAxioms.out` and `AxiomsCheck_PaperVIIIAxioms.out` are non-empty. No output contains
    `warning`, `error` or `sorry`.
- **Axiom lines.**
  - `PaperVIII`: 66 lines, each `[propext, Classical.choice, Quot.sound]`, matching the 66 `#print axioms` lines
    one-to-one and in order. The last three are `f1_root`, `f1_root_bounds` and `f1_lt_one_of_lt`.
  - The ten other theorems of `Roots1.lean` are not printed. Each is used, directly or indirectly, by `f1_root` or
    `f1_root_bounds`, so its axioms are part of those lines.
  - `PaperIII`: 161 lines, matching its axiom check in order. 156 have the three axioms above, and 5 have
    `[propext, Quot.sound]` (`H12_strictMono`, `le_H12`, `H12_add_three_le`, `r0seq_le`,
    `defect_ge_of_threshold`), as before.
- **Sources.**
  - `SOURCES.sha256` has 170 entries: the 169 `.lean` files and `DEPS.txt`. Every hash matches the final sources,
    and the entry set equals their file set. The newest source file (07:39:44 UTC) predates the build.
  - The 170 source hashes in the internal checksum list of the build agree with it. `DEPS.txt` in the log folder
    equals the source `DEPS.txt`.
  - So the clean build ran on exactly the audited sources.
- **`DEPS.txt`.** For all 169 modules, the entry equals the local imports, read from both `import` and
  `public import` lines. The only external root is `Mathlib`. `Roots1.lean` imports `PaperVIII.Exponents` and
  `Mathlib.Analysis.SpecialFunctions.Pow.Continuity`, and line 169 lists `PaperVIII/Exponents.lean`.
- **Release copy.** I applied the four substitutions of the packaging tool in memory to the 340 log files it
  would ship (all except `SOURCES.sha256` and the internal checksum list). 170 change (the 169 `.time` files and
  `RESULTS.txt`), and none keeps an absolute path, or a user, folder, build-run or machine name.
- **Hygiene.**
  - In `Roots1.lean`, `grep -w` finds none of `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `opaque`,
    `implemented_by`, `extern`, `macro`, `elab`, `syntax`, `unsafe`, `instance`, `attribute`, `variable`, `open`,
    `def` or `noncomputable`. The module adds 13 theorems and nothing else, and writes names outside its namespace
    in full.
  - It has 179 lines of at most 112 characters, no tabs, no trailing whitespace, no carriage return or byte-order
    mark, and a final newline. Like `Exponents.lean`, it uses plain `import`, without a `module` header.
  - Its docstrings (module docstring `:4-17` and the 13 theorem docstrings) state the conclusions and hypotheses
    correctly.
  - In `PaperIII/`, `PaperVIII/` and `AxiomsCheck/`, `grep -w` finds none of `sorry`, `axiom`, `native_decide`,
    `set_option`, `admit`, `opaque`, `implemented_by`, `extern`, `macro`, `elab`, `syntax`, `run_cmd`, `#eval` or
    `unsafe`, apart from the `#print axioms` lines. In the included modules the only hit is still
    `set_option linter.unusedSectionVars false` (`MLNC/TightSup.lean:14`).
  - Informational: `Main.lean:13` has 124 characters; it is unchanged since version 1.

### Findings

No finding.

---

## (e) Documents: PASS with nits

### What I checked

- **Counts.**
  - Modules: 38 `PaperIII`, 25 `PaperVIII` and 104 included (18/10/37/21/14/4), plus 2 axiom checks, 169 in all.
    So `FORMALIZATION.md:29` and `:328` are right, as are the release description `:17` and `:137`. So are the
    count 104 at `FORMALIZATION.md:18`, and the counts 38 and 104 at the release description `:18`, `:21`,
    `:138-139`.
  - Axiom check: 66 declarations = 16 + 50.
    - The first 16 printed (lines 10–25) are those of version 1, all named in `Main.lean`.
    - The other 50 (44 of version 2, 3 of the first stage of version 3 and the 3 new ones) all occur in the Lean
      column of the statements table (checked mechanically).
    - So `FORMALIZATION.md:31-32` and the release description `:24-25` are right. The `PaperIII` check has 161.
- **Placeholders.** `NLINES8`, `NLINESALL`, `DOI_P7LEAN`, `DOI_P8V1` and `DOI_P8V2` each occur once, all in the
  release description (lines 17, 27, 21, 34 and 34), and nowhere in the other documents.
  - For packing: the 25 `PaperVIII` modules have 4,997 lines (first stage: 4,810, plus 179 for `Roots1.lean`, 3 for
    `PartitionInf.lean` and 5 for `Main.lean`).
  - All 169 files have 36,766 lines (first stage: 36,575, plus 187, plus 4 for the axiom check). The packaging
    tool computes both numbers itself.
- **Line length.** Once the placeholders are filled in (two 23-character DOIs, and "Zenodo `…`" for
  `DOI_P7LEAN`), the longest line outside tables of the release description has 116 characters (line 21; line 34
  has 112). `FORMALIZATION.md` has at most 118, `NOVELTY.md` 112 and `AUDIT_RESOLUTION.md` 115. All are within
  120.
- **The changed passages**, found by `diff` with the first stage:
  - `FORMALIZATION.md:24-28` (point 2), `:29` and `:31-32` (counts), `:56` (new row), `:76` (point 4), `:220-223`,
    `:229` and `:234` (point 3), `:237-243` (note 20), `:270-271` (Differences, item 7), `:310-312` (Differences,
    item 12), `:316-319` ("Not formalized") and `:328` (Build);
  - the release description: `:17` and `:24` (counts), `:34-50` ("What is new in version 3"), `:123-124` ("Not
    formalized"), `:137` (count) and `:145` (point 1);
  - `NOVELTY.md:9-10`.
- **The new row** (`FORMALIZATION.md:56`) names the right theorems and file and states exactly their conclusions.
  "None" in the input column is right: the hypotheses of `f1_root_bounds` and `f1_lt_one_of_lt` only identify the
  root.
- **Note 20** (`:237-243`) matches the code in every claim:
  - `f1_eq`;
  - `f1_lt_of_lt`, with its hypothesis and the direction of the exponent;
  - `one_lt_f1` and `f1_root_unique`;
  - `f₁(1/3) < 1` from `y³ = 2` and `1.2599 < y < 1.26`, and `f₁(3/8) > 1` from `lt_38_of_f1_le_one` (the Lean
    statement is `one_lt_f1_38`);
  - continuity on `[1/3, 3/8]`, the intermediate value theorem, and the last two claims.
- **Differences, item 7** (`:268-274`) is right: the bound needs neither the existence nor the uniqueness of the
  root, since `lt_38_of_f1_le_one` puts every positive root below `3/8` and `defect_le38` covers `0 < α ≤ 3/8`.
- **Differences, item 12** (`:310-312`) is right. For nits, see finding 3.
- **"Not formalized"** (`:316-319`). The removal of "the existence and uniqueness of the roots `α₁*`" and of the
  parenthesis on the Lean statement is right, and the numerical value is listed. For nits, see finding 4.
- **"What is new in version 3"** (release description `:32-50`) is right:
  - the partition-rank bullet, with point 6;
  - the root bullet: the theorems, the interval, and the consequence for Theorem 1.1 (1);
  - the modules;
  - the changed files relative to version 2, by `diff -rq` against the version-2 tree.

  For a nit, see finding 2.
- **"Not formalized"** in the release description (`:123-124`) is right.
- **`NOVELTY.md:9-10`** is right: the paper proves the existence and uniqueness of `α₁*` by hand (lines 195–200),
  and they are formalized here with no named input. The date line says that the searches were repeated for this
  version. I did not repeat them; this audit makes no web searches.
- **No stale text.** No passage of the three documents or of the Lean docstrings still says that the existence or
  uniqueness of `α₁*` is not proved.
- **Public wording.**
  - The three documents, `AUDIT_RESOLUTION.md` and the new and changed Lean files contain none of the following:
    - an absolute path;
    - an internal name of a work folder, agent, session or build run;
    - a generic reference to AI developers;
    - either of the two words excluded for results stated without hypotheses;
    - build-machine jargon.
  - "No named input" is used throughout.
  - The remaining matches are generic: "from-scratch" (`FORMALIZATION.md:328`), and "AI agents" in the
    acknowledgement of the release description (`:174`), unchanged and accepted in earlier audits.
  - None of the strings that the packaging tool rejects occurs.
  - No document has a byte-order mark, a carriage return, a tab, a control character or trailing whitespace.

### Findings

1. **NIT, release description `:82-120` ("What is formalized").**
   - The summary has no item for the new result. Its item on Theorem 1.1 (1) (`:103-106`) still reads "for every
     positive root `α₁` of `f₁(α) = 1` (the paper's `α₁* ≈ 0.354366`)", as in version 2.
   - The result is stated in "What is new in version 3" (`:44-46`), in a parenthesis of "Not formalized"
     (`:123-124`) and in `FORMALIZATION.md`.
   - Fix: append to the item at `:103-106`: "`f₁(α) = 1` has a unique positive root `α₁*`, with
     `1/3 < α₁* < 3/8`, and `f₁(α) < 1` for `0 < α < α₁*` (`f1_root`, `f1_root_bounds`, `f1_lt_one_of_lt`)."
2. **NIT, release description `:35-40`.** `pr_any_of` is named inside the list introduced by "Version 3 adds, with
   no named input:", but it takes the bound `δ_M(r) ≥ c r^α` (`r ≥ 2`) as a hypothesis, as
   `FORMALIZATION.md:76` says.
   - Fix: "(…; the general form with defect `c r^α`, from the hypothesis `δ_M(r) ≥ c r^α` for `r ≥ 2`, is
     `pr_any_of`)".
3. **NIT, `FORMALIZATION.md:310-312` (Differences, item 12), and `:270`.**
   - Item 12 uses the paper's `α₀` and `g_j` without defining them.
   - It does not mention the second difference of the proof: the Lean obtains the root by the intermediate value
     theorem on `[1/3, 3/8]`, where the paper uses `lim_{α→0⁺} f₁(α) = 0` and `f₁(α₀) > 1`.
   - Fix: "The paper shows that `f₁` increases on `(0, α₀]`, with `α₀ = log₂((1 + √17)/4) ≈ 0.3570` (where
     `2y² − y − 1 = 1`), by differentiating `log g_j(y)/log y` (`g₁(y) = y − 1`, `g₂(y) = 2y² − y − 1`); the Lean
     compares the bases and the exponents directly (`f1_lt_of_lt`, whose hypothesis is equivalent to `β ≤ α₀`).
     The paper obtains the root from the limit at `0` and the value at `α₀`; the Lean uses the intermediate value
     theorem on `[1/3, 3/8]`. It locates the root in `(1/3, 3/8)` …".
   - In item 7 (`:270`), "the existence and uniqueness of that root" follows "every positive root `α₁`"; "of the
     positive root" reads better.
4. **NIT, `FORMALIZATION.md:316-319` ("Not formalized", first item).** The item opens with "The analytic
   statements of Theorem 1.2 (1)–(2):", and the numerical value of `α₁*`, which belongs to Theorem 1.1, now
   appears in the list after that colon.
   - Fix: split it into "The analytic statements of Theorem 1.2 (1)–(2): …, and the existence and uniqueness of
     the roots `α_{2A}*`, `α_vlo0` and `α₂*`." and "In Theorem 1.1, the numerical value `α₁* ≈ 0.354366` (the Lean
     proves `1/3 < α₁* < 3/8`). The analytic limits of the proofs of Theorems 1.1 and 1.2 (…)."

---

## Overall verdict: PASS with nits

| Part | Verdict |
|---|---|
| (a) Statements | PASS |
| (b) Proofs | PASS |
| (c) First-stage fixes | PASS with nits |
| (d) Build and hygiene | PASS |
| (e) Documents | PASS with nits |

- **Statements.** `f1` is the paper's `f₁`.
  - `f1_root` states, with no hypothesis, that `f₁(α) = 1` has exactly one positive root.
  - `f1_root_bounds` puts it in `(1/3, 3/8)`, which contains the paper's claim `α₁* > 1/3`.
  - `f1_lt_one_of_lt` gives `f₁(α) < 1` for every `0 < α < α₁*`.
  - Only the decimal value `α₁* ≈ 0.354366` is not formalized, as the documents say. A bisection gives
    `0.3543661…`.
- **Proofs.** I re-derived every step by hand.
  - The hypothesis `2y_β² − y_β − 1 ≤ 1` bounds both bases (the first through `y_β < 2`) and is equivalent to the
    paper's `β ≤ α₀`.
  - All numerical bounds hold in exact arithmetic: `1.2599³ < 2 < 1.26³`, `g₂(2^{1/3}) < 0.9152`,
    `0.26³ + 0.9153³ < 0.7844`, `1.29⁸ < 8` and `g₂(1.29) = 1.0382`.
- **First-stage fixes.** All nine are present and correct at the places the response gives. The code of
  `PartitionInf.lean` and `Main.lean` is unchanged.
- **Build.** The clean build of the final sources of version 3 compiled all 169 modules with `rc=0` and no
  messages.
  - All 66 + 161 axiom lines are within `propext`, `Classical.choice` and `Quot.sound`.
  - `SOURCES.sha256` matches the final sources exactly, and `DEPS.txt` matches the imports.
  - The only changes from the first stage are the expected ones.
- **Documents.** The counts are right. The new row, note 20, Differences, items 7 and 12, "Not formalized" and
  "What is new in version 3" are accurate. The wording rules hold, and all lines stay within 120 characters after
  filling.

No BLOCKER, no MAJOR and no MINOR finding.

Optional (NIT):
- documents, no new build:
  - release description `:82-120`: the root in "What is formalized" ((e) 1);
  - release description `:35-40`: the hypothesis of `pr_any_of` ((e) 2);
  - `FORMALIZATION.md:310-312` and `:270`: Differences, items 12 and 7 ((e) 3);
  - `FORMALIZATION.md:316-319`: the structure of "Not formalized" ((e) 4);
  - `FORMALIZATION.md:24-26`: parts (1)–(2) and (2) of Paper III, Theorem 1.3 ((c) 2);
  - `AUDIT_RESOLUTION.md`: the labels of the first-stage findings ((c) 3);
- Lean docstring, which would need a new clean build: `Main.lean:42` and `:57-58` ((c) 1). This can wait for the
  next change of the Lean sources.

Observation: the logs must be shipped sanitized, as the packaging tool does (checked in memory, (d)), and without
`SOURCES.sha256` and the internal checksum list of the build.

---

## Final check

Scope: the release as it is to be published:
- the pack: `paper8_lean.tar.gz`, `FORMALIZATION.md`, `NOVELTY.md`, `AUDIT.md`, `AUDIT_RESOLUTION.md`, `logs/full/`
  and `SHA256SUMS`;
- the wrappers: the release description, `CITATION.cff`, `LICENSE`, `lakefile.toml`, `lean-toolchain` and
  `SHA256SUMS`, with the DOI of version 2 still a placeholder.

I compared them with their origins: the final sources, the raw logs of the final clean build, the document
templates, the inputs of the public audit files, and the pack and the wrappers of version 2. I did not prepare the
release. I built nothing and ran no Lean or Lake, and I changed no file except this one, to add this section. All
checks are read-only: `sha256sum`, `cmp`, `diff`, `grep`, `tar` (extraction into a scratch folder outside the
release folders), and Python checks of my own, run outside the release folders.

### 1. Integrity: PASS

- **Checksums.** `sha256sum -c` passes for the pack (345 entries: the four documents, the tarball and 340 log files)
  and for the wrappers (5 entries). In both, the entry set equals the file set, and there are no hidden files,
  empty folders or symbolic links. The pack's list writes its paths with a leading `./`, as in version 2.
- **Tarball and final sources.** The tarball (`00b6f90e…`) holds 170 files under `lean/`: the 169 `.lean` files and
  `DEPS.txt`. `diff -r` between the extracted tree and the final sources is empty. The `SOURCES.sha256` of the final
  clean build (170 entries) matches the extracted tree, and its entry set equals the file set.
- **Determinism.** The gzip header has MTIME 0 and no file name. The 180 tar members (10 folders, 170 files) are in
  name order, with one fixed time (2026-12-21 00:00:00 UTC), owner and group 0 with empty names, modes 0664 and
  0775, and no extended headers. The 175 members whose content is unchanged since version 2 have byte-identical tar
  headers in both tarballs.
- **Against version 2.** The checksums of the version-2 pack pass. `diff -r` with its extracted tree reports
  exactly:
  - the new modules `PaperVIII/PartitionInf.lean` (87 lines) and `PaperVIII/Roots1.lean` (179 lines);
  - `PaperVIII/Main.lean`: lines 53–58, all inside the module docstring;
  - `AxiomsCheck/PaperVIIIAxioms.lean`: two imports and six `#print axioms` lines;
  - `DEPS.txt`: the entries of the two new modules, and both as dependencies of the axiom-check entry. They match
    the imports (`PaperVIII.Partition39`; `PaperVIII.Exponents` and one Mathlib module).

### 2. Logs: PASS

- **File set.** The raw logs have 342 files and `logs/full/` 340: all except `SOURCES.sha256` and the internal
  checksum list of the build.
- **Substitutions.** I compared every shipped file with its raw counterpart, token by token. 170 files are
  byte-identical (the 169 `.out` files and `DEPS.txt`). The other 170 (the 169 `.time` files and `RESULTS.txt`)
  differ only by:
  - the compiler path, replaced by `lean` (169 times);
  - absolute output paths, made relative (`build/…`, 338 times);
  - the host name, replaced by `build-machine` (once, `RESULTS.txt:1`).

  No other difference occurs, and no absolute path or user, folder, build-run or machine name remains.
- **Results.** `RESULTS.txt` has `START`, 169 module lines and `ALLDONE`. The 169 names are the 169 source modules,
  each once, all with `rc=0`, and no module started before every module it imports had finished. All `.time` files
  report `Exit status: 0`, with the options `-DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false
  --threads=1`. `logs/full/DEPS.txt` equals `lean/DEPS.txt`.
- **Outputs.** Only `AxiomsCheck_PaperIIIAxioms.out` and `AxiomsCheck_PaperVIIIAxioms.out` are non-empty.
  - `PaperVIII`: 66 lines, equal in order to the 66 `#print axioms` lines, each
    `[propext, Classical.choice, Quot.sound]`.
  - `PaperIII`: 161 lines, equal in order to its 161, 156 with these three axioms and 5 with `[propext, Quot.sound]`.

### 3. Documents and wrappers: PASS

- **Copied documents.** `FORMALIZATION.md` and `NOVELTY.md` are byte-identical to their origins.
- **Release description.** It equals its template except the five placeholders, each filled once within its line
  (lines 17, 21, 27 and 34).
  - Recomputed: the 25 `PaperVIII` modules have 4,997 lines, and all 169 `.lean` files 36,766 (the newline count
    and Python's line split agree, and every file ends with a newline). These are the values filled in.
  - `10.5281/zenodo.0000000` (line 34) is the only placeholder left. Placeholder names occur only where the audits
    discuss the template, and no file has another zero DOI or a to-do marker.
- **`lakefile.toml`** parses as TOML and differs from version 2's only in `version = "0.3.0"`. It has nine
  `[[lean_lib]]` entries, requires Mathlib at rev `56a005855ea17e0b0958f73ec801ae140b0a1679` and sets
  `Elab.async = false` in `[leanOptions]`. The default targets are the eight libraries other than `AxiomsCheck`, as
  in version 2.
- **`CITATION.cff`** parses as YAML and differs from version 2's only in `version: "3"`. It references the paper,
  version 6 of the Paper III Lean record and version 1 of the Paper VII Lean record.
- **`LICENSE` and `lean-toolchain`** (`leanprover/lean4:v4.35.0`) are byte-identical to version 2's.
- **Claims checked against the sources:**
  - the hygiene sentences: no `sorry`, `axiom`, `native_decide` or `set_option` in `PaperIII`, `PaperVIII` and
    `AxiomsCheck`, and in the included modules only `set_option linter.unusedSectionVars false`
    (`MLNC/TightSup.lean:14`);
  - the list of files changed since version 2;
  - the statements of `pr38_any`, `pr39_any`, `pr_any_of`, `f1_root`, `f1_root_bounds` and `f1_lt_one_of_lt`, as
    the release description, `FORMALIZATION.md` (table rows at lines 56 and 76, notes 19–20) and `Main.lean` give
    them.

### 4. Public audit files: PASS (nits)

- **Composition.** Composing both files again in memory from the current inputs reproduces the shipped `AUDIT.md`
  and `AUDIT_RESOLUTION.md` byte for byte.
  - `AUDIT.md` is the new header (lines 1–19), then the version-2 `AUDIT.md` from `# Part 1: version 1` on,
    byte-identical, then Parts 4 and 5.
  - `AUDIT_RESOLUTION.md` is its header, the version-2 file from `# Part 1: version 1` on, and Parts 4 and 5.
- **Part 4** differs from the internal audit of the first stage in 34 lines, and only in file names: the first-stage
  names of `FORMALIZATION.md` and `NOVELTY.md` become the shipped names, and the template of the release description
  becomes "the release description" or "the release description, line(s) …". Every change keeps its meaning. All
  findings (one MINOR, eight NITs), severities, verdicts, line numbers and counts are unchanged. For line lengths,
  see finding 1.
- **Part 5** and the two new responses are their internal originals, verbatim.
- **Header.** The descriptions of the five parts match their headings and scopes, and the paragraph on `logs/full/`
  is accurate (section 2). For Part 4, see finding 5.
- **Resolutions, spot-checked in the final files.**
  - Part 4, points 1–9: the Layout lists the audits of versions 1, 2 and 3 (release description, lines 147–148);
    `FORMALIZATION.md:24-26` names both forms of Paper III, Theorem 1.3; note 19 (heading, line 223, bullets); the
    table row at line 76 (`r ≥ 2`); line 34 of the release description (111 characters, 112 with the DOI); its
    lines 38 and 40–41 (`F, a, b : Type`, `pr_any_of`) and 51 (dependencies); the docstrings of
    `PartitionInf.lean` (lines 12–14 and 25–27) and of `Main.lean` (lines 53–58). All are present.
  - Part 5, items 2–7: `FORMALIZATION.md:24-26`; the labels (e) 1–7 and (d) 1–2 in the response to Part 4; the item
    on the root (release description, lines 104–105); the hypothesis of `pr_any_of` (lines 40–41); Differences,
    items 7 (line 270) and 12 (lines 310–313); the separate item for the value of `α₁*` (line 319). All are present.
  - Part 5, item 1 (left for the next source change): `Main.lean` is as compiled in the final clean build. For the
    wording of the item, see finding 4.

### 5. Public-record wording: PASS (nits)

I scanned the four documents of the pack, both checksum lists, the wrappers, the 340 log files, and the 169 Lean
sources and `DEPS.txt` of the tarball. They contain:
- no absolute path, and no internal name of a work folder, agent, session, build run or machine;
- no internal handoff term;
- no generic reference to AI developers;
- neither of the two words excluded for results stated without hypotheses; "no named input" is used;
- no name of an unshipped tool.

The remaining matches are generic or frozen:
- `build-machine`, the sanitized host name; "agent" and "session" inside the descriptions of wording checks; "AI
  agents" in the acknowledgement (release description, line 177);
- the Lean names `Bridge` and `MLNCBridge`, and the lower-case form of that library name in the docstring of the
  included module `Bridge/Iface.lean:8`, unchanged since version 2;
- the file name of the release description, only in the wrappers' `SHA256SUMS`;
- the internal names of the composed public copies in Part 2 (`AUDIT.md:1572`, `:1961`, `:2090-2091`), shipped so
  with version 2.

No text file has a byte-order mark, a carriage return, a tab, a control character or trailing whitespace.

Lines over 120 characters outside tables:
- the release description: none (the longest is line 21, with 116; line 34 has 111, and 112 once the DOI is
  filled in); `FORMALIZATION.md`: none (118); `NOVELTY.md`: none (112); `lakefile.toml`, `lean-toolchain`: none;
- `CITATION.cff`: 2 (finding 7);
- `AUDIT.md`: 22, of which 15 are in Parts 2–3, shipped so with version 2, and 7 in Part 4 (finding 1);
- `AUDIT_RESOLUTION.md`: 1, line 51 (206 characters, in Part 1, shipped so with versions 1 and 2; finding 2).

The logs are machine output. In the Lean sources, 36 lines exceed 120 characters, none of them new: 35 are in
modules unchanged since version 2, and `Main.lean:13` (124) is unchanged since version 1. The new modules have at
most 114 characters per line.

### 6. Consistency: PASS

- **Modules.** 38/25/104 (18/10/37/21/14/4)/2 = 169 in the tarball, `RESULTS.txt`, the release description (lines
  17–25 and 140–142), `FORMALIZATION.md` (lines 17–18, 29 and 329) and Part 5.
- **Declarations.** 66 are printed for `PaperVIII`: the 16 of version 1, each named in `Main.lean`, and 50 more
  (44 of version 2, and `pr_any_of`, `pr38_any`, `pr39_any`, `f1_root`, `f1_root_bounds`, `f1_lt_one_of_lt`), each
  in the Lean column of the statements table; and 161 for `PaperIII`. The release description (lines 24–25),
  `FORMALIZATION.md` (lines 31–32), the axiom checks, the logs and Part 5 agree.
- **Statement names.** Every backticked identifier of the release description, `FORMALIZATION.md` and `NOVELTY.md`
  that names a declaration of the package is declared in the sources. The other matches are library, namespace and
  Mathlib names and notation; `PaperVII.deltaM_ge_of_mmax` is, as the text says, in a module of the Paper VII record
  that is not included. Every theorem presented as a result of version 3 is among the 66 printed declarations.
- **Versions.** Version 3 in the title of the release description, `"3"` in `CITATION.cff` and `0.3.0` in
  `lakefile.toml`. The Paper III record is cited as version 6 and the Paper VII record as version 1 throughout.
- **DOIs.**
  - The paper: `10.5281/zenodo.25503975` (release description, `CITATION.cff`, `FORMALIZATION.md`, `NOVELTY.md`,
    `Main.lean`).
  - Version 6 of the Paper III record, `10.5281/zenodo.25500860`, and version 1 of the Paper VII record,
    `10.5281/zenodo.25508796`: each in the release description, `CITATION.cff` and `FORMALIZATION.md`.
  - Version 1 of this record: `10.5281/zenodo.25510861` (release description); version 2: the placeholder.
  - Papers III, IV, VI and VII keep the DOIs of version 2.
- **Toolchain.** Lean `v4.35.0` and Mathlib `56a00585…` agree across the release description, `lakefile.toml`,
  `lean-toolchain`, `FORMALIZATION.md`, `NOVELTY.md` and the compiler path in the raw logs.

### Findings

1. **NIT, `AUDIT.md:3445`, `:3480`, `:3484`, `:3498`, `:3505`, `:3531`, `:3536` (Part 4).** These lines have 124 to
   142 characters. The composition lengthened each of them when it replaced the template name of the release
   description, with its line numbers, by "the release description, line(s) …". The meaning is kept.
   - Fix (optional): use the shorter form of Part 5 ("release description `:17`"), or re-wrap these lines when
     composing. Parts 2–3 have 15 such lines, which stay as shipped with version 2.
2. **NIT, `AUDIT.md:3942-3945` (Part 5, (e), line length), and `AUDIT_RESOLUTION.md:51`.** Part 5 says that
   `AUDIT_RESOLUTION.md` has at most 115 characters per line, and that all lines are within 120. That holds for the
   new response to Part 5, not for the composed file: line 51 (Part 1, shipped so with versions 1 and 2) has 206
   characters, and lines 114, 115, 206, 213 and 280 have 116.
   - Fix: none in the files, since Part 1 must stay as shipped; this note corrects the statement.
3. **NIT, `AUDIT.md:3625-3627` (Part 5, method).** "So all line numbers below are those of the shipped files." The
   six document fixes made after Part 5 moved lines.
   - In the release description, the passages that Part 5 cites at lines 41–102 are now one line lower, and those
     at line 103 or later three lines lower (`:137` is now 140, `:144-145` is now 147–148, `:174` is now 177).
   - In `FORMALIZATION.md`, the passages cited at line 313 or later are one line lower (`:328` is now 329).
   - Apart from the passages that the fixes changed, only the positions moved, and the header says that each part
     refers to the files as they were at the time of its checks. Fix: none needed.
4. **NIT, `AUDIT_RESOLUTION.md:312-314` (Part 5, item 1).** "Its bullets name `pr38_any`, `pr39_any`
   (`PartitionInf.lean`) and `f1_lt_one_of_lt`". `f1_lt_one_of_lt` is named in the closing sentence of the
   docstring (`Main.lean:57-58`), not in a bullet.
   - Fix (optional): "Its bullets name `pr38_any` and `pr39_any` (`PartitionInf.lean`), and its closing sentence
     names `f1_lt_one_of_lt` without restating it."
5. **NIT, `AUDIT.md:12-16` (header).** The header says which logs Parts 1–3 and 5 refer to, and for Part 2 that
   they are those of a first stage that was not released on its own. It says nothing of the kind for Part 4, whose
   "clean build of version 3" (`AUDIT.md:3131`, `:3571`, with 168 modules) is the build of the first stage of
   version 3, likewise not released on its own.
   - Fix (optional): add "in Part 4, the clean build of the first stage of version 3, which was not released on its
     own".
6. **NIT, release description, lines 40–42.** The edit for Part 5, (e) 2 left line 41 as "  hypothesis). They are"
   (23 characters). The rendered text is unaffected.
   - Fix (optional): re-wrap lines 40–42 of the template.
7. **NIT, `CITATION.cff:4` and `:21`.** The two titles have 176 and 142 characters, as in version 2.
   - Fix (optional): YAML folded scalars (`title: >-`) keep the lines within 120 without changing the parsed values.

Observations (no finding):
- When the DOI of version 2 replaces the placeholder, line 34 of the release description grows to 112 characters,
  and the entry of the release description in the wrappers' `SHA256SUMS` must be regenerated.
- Once this section is added, `AUDIT.md` (and `AUDIT_RESOLUTION.md`, if a response is added) must be composed
  again and the pack's `SHA256SUMS` regenerated; no other file of the pack changes.
- `CITATION.cff` gives `date-released: "2026-12-22"`, as in version 2; it needs updating if version 3 is published
  later.
- `NOVELTY.md:3` says that the searches were repeated for this version. I made no web searches and cannot confirm
  it.

### Verdict: PASS with nits

The pack and the wrappers are complete and consistent. The tarball holds exactly the audited final sources and is
deterministic. The shipped logs are the raw logs of the final clean build after the three sanitizing substitutions
only. The documents, the public audit files and the wrappers are as intended, with one placeholder, the DOI of
version 2. No BLOCKER, no MAJOR and no MINOR finding. The seven NITs need no change of the Lean sources and no new
build.


---

# Part 6: version 3, final sources

# Audit of version 3, final sources: Paper VIII, the existence claim of Theorem 1.2 (1) and the root `α_{2A}*`

Scope:
- the new module `PaperVIII/Roots2A.lean` (235 lines): the definitions `teff` and `f2A` and all sixteen theorems
  (`two_rpow_neg_eq`, `f2A_eq`, `rpow39_le`, `le_rpow10039`, `two_rpow_neg_lt_56`, `logb_65_pos`, `logb_65_lt_38`,
  `f2A_bases_pos`, `f2A_lt_quarter`, `quarter_lt_f2A`, `f2A_continuousOn`, `f2A_root_bounds`, `f2A_root`,
  `thm12_1`, `thm12_1_anyField`, `thm12_1_sliceRank`), together with what it uses from modules unchanged since
  version 2: `defect_le39`, `defect_le39_anyField`, `sliceRank_le39` (`Partition39.lean`), `le_rpow_natdiv`,
  `rpow_natdiv_le`, `le_rpow38`, `rpow83_le` (`Thr38.lean`), `e39`, `e10039` (`Thr39.lean`);
- the other source changes from the second stage of version 3 to the final sources of version 3 (the summary
  docstring of `PaperVIII/Main.lean`, the Paper VIII axiom check, `DEPS.txt`), and the deferred finding (c) 1 of
  the audit of the second stage of version 3;
- the clean build of the final sources of version 3 (shipped as `logs/full/`);
- the passages of `FORMALIZATION.md`, `NOVELTY.md` and the release description that changed after the second
  stage, the counts they give, their public wording and their line lengths after filling.

Everything audited in earlier stages and in earlier audits was checked only for being unchanged.

Sources and method:
- Paper VIII, `main.tex`, read as text:
  - Theorem 1.2 (line 96), with `x := 2^{−α}` and `t_eff(α) := (5 − x − 6x²)/5` (line 97);
  - part (1) (lines 99–106): positivity of the two bases on `(log₂(6/5), 1/2)` (line 99), the definition of
    `f_{2A}` (line 101), "has a unique root `α_{2A}* ≈ 0.384359 > 3/8`", the existence of `c(α)` and the explicit
    bound (lines 103–106);
  - the proof of the root facts (lines 301–308: `a(y)`, `b(y)` at lines 305–306, monotonicity, endpoint values
    and the root at line 308), the constant `c(α) = R₀^{−α}` of the proof of part (1) (line 342), and the use of
    part (1) in the proof of part (2) (line 363).
- The sources and documents of the second stage of version 3, and the version-2 tree. By `diff -r`, the version-2
  tree equals the `lean/` tree of the tarball shipped with version 2 (extracted into a scratch folder).
- The documents in their pre-release form. `FORMALIZATION.md` and `NOVELTY.md` are copied verbatim by the
  packaging tool; in the release description the five placeholders are filled in within their lines. I filled them
  in memory as the tool does: `5,236` and `37,012` lines of Lean (computed from the final sources), and the DOIs
  `10.5281/zenodo.25510861` (version 1), `10.5281/zenodo.25518595` (version 2) and `10.5281/zenodo.25508796` (the
  Paper VII Lean record). All line numbers below are those of the shipped files.
- I built nothing and ran no Lean or Lake. All checks are read-only: `diff`, `cmp`, `sha256sum`, `grep`, and
  Python checks of my own, run outside the source tree:
  - exact rational arithmetic (`fractions`) for every numerical bound of the new module, and a floating-point
    bisection for the value of `α_{2A}*`;
  - a log checker (names, exit codes, commands and options, dependency order, outputs, axiom lines, source hashes,
    the internal checksum list of the build);
  - an import checker for `DEPS.txt` (`import` and `public import`);
  - a comment stripper, to compare code with comments removed;
  - line-length (after filling the placeholders), wording and character scans of the documents;
  - an in-memory run of the log sanitization of the packaging tool.
- I re-derived every step of the new proofs by hand. That the Lean steps compile I take from the clean build,
  which I checked (part (d)). The logs of that build appeared while I was working; all checks of part (d) were run
  on the complete logs.

---

## (a) Statements: PASS with nits

### The definitions (`Roots2A.lean:27-32`)

- `teff α = (5 − 2^{−α} − 6 (2^{−α})²)/5`, with `2^{−α}` written `(2 : ℝ) ^ (-α)`: the paper's
  `t_eff(α) = (5 − x − 6x²)/5`, `x = 2^{−α}` (`main.tex:97`).
- `f2A α = (1 − (2^{−α})² − teff α)^{1/α} + (1 − (2^{−α})² + teff α)^{1/α}` with the real power `Real.rpow`: the
  paper's `f_{2A}` (`main.tex:101`), term by term and in the same order.
- The bases in `f2A_eq` (`:40-48`) are `x(1 + x)/5` and `(10 − x − 11x²)/5` with `x = (1/2)^α`. Expanding,
  `1 − x² − (5 − x − 6x²)/5 = (x + x²)/5` and `1 − x² + (5 − x − 6x²)/5 = (10 − x − 11x²)/5`. With `y = 1/x` these
  are the paper's `a(y) = (y + 1)/(5y²)` and `b(y) = (10y − 11)(y + 1)/(5y²)` (`main.tex:305-306`).
- For a negative base, `Real.rpow` takes Lean's conventional value. Every statement about the values of `f2A`
  concerns `α > log₂(6/5)`, where both bases are positive (`f2A_eq` is an identity, valid for every `α`), so the
  convention plays no role.

### The theorems and all their hypotheses

`log₂` is `Real.logb 2`; `x = (1/2)^α`.

| Lean (`Roots2A.lean`) | Statement |
|---|---|
| `two_rpow_neg_eq` (`:35`) | `2^{−α} = (1/2)^α` for every `α` |
| `f2A_eq` (`:40`) | `f2A α` with the two bases `x(1 + x)/5` and `(10 − x − 11x²)/5`, for every `α` |
| `rpow39_le` (`:51`) | `0 ≤ x`, `0 ≤ M`, `x^39 ≤ M^100` imply `x^{39/100} ≤ M` |
| `le_rpow10039` (`:55`) | `0 ≤ x`, `0 ≤ L`, `L^39 ≤ x^100` imply `L ≤ x^{1/(39/100)}` |
| `two_rpow_neg_lt_56` (`:60`) | `log₂(6/5) < α` implies `(1/2)^α < 5/6` |
| `logb_65_pos`, `logb_65_lt_38` (`:71`, `:74`) | `0 < log₂(6/5)` and `log₂(6/5) < 3/8` |
| `f2A_bases_pos` (`:80`) | `log₂(6/5) < α` implies `0 < 1 − x² − teff α` and `0 < 1 − x² + teff α` (as in the definition) |
| `f2A_lt_quarter` (`:92`) | `log₂(6/5) < α ≤ 3/8` implies `f2A α < 1/4` |
| `quarter_lt_f2A` (`:124`) | `39/100 ≤ α < 1/2` implies `1/4 < f2A α` |
| `f2A_continuousOn` (`:167`) | `f2A` is continuous on `[3/8, 39/100]` |
| `f2A_root_bounds` (`:190`) | `log₂(6/5) < α < 1/2` and `f2A α = 1/4` imply `3/8 < α < 39/100` |
| `f2A_root` (`:201`) | no hypothesis: `∃ α, 3/8 < α ∧ α < 39/100 ∧ f2A α = 1/4` |
| `thm12_1` (`:213`) | `K` infinite; `log₂(6/5) < α₂A < 1/2`, `f2A α₂A = 1/4`, `0 < α < α₂A`; every `X : Submodule K (Matrix p q K)`: `ncrk X + (1/2) (crk X)^α ≤ 2 crk X` |
| `thm12_1_anyField` (`:220`) | every field `F`, the same hypotheses: `ncrk L + (1/2) r^α ≤ 2r` with `r = crk (bc (AlgebraicClosure F) L)` |
| `thm12_1_sliceRank` (`:228`) | every field `F`, the same hypotheses: `sliceRank T + (1/2) r^α ≤ 2r` with `r = genRank (AlgebraicClosure F) T` |

- The conclusions of the three `thm12_1` theorems are, symbol for symbol, those of `defect_le39`,
  `defect_le39_anyField` and `sliceRank_le39` (`Partition39.lean:27-30`, `:44-47`, `:53-57`), with the same
  binders (`p q : Type`, resp. `a b c : Type`, finite, with decidable equality where those require it). The only
  added hypotheses are those on `α₂A`, and `f2A_root` shows that they can be met.
- No hypothesis stands for an unproved result, so "no named input", as the documents say, is right.

### Comparison with Theorem 1.2 (1) (`main.tex:99-106`)

- **Positivity.** The paper states it on `(log₂(6/5), 1/2)`; `f2A_bases_pos` proves it for every `α > log₂(6/5)`,
  which contains the paper's claim.
- **"The equation `f_{2A}(α) = 1/4` has a unique root `α_{2A}* ≈ 0.384359 > 3/8`."**
  - Existence: `f2A_root` gives a root in `(3/8, 39/100)`, a subset of `(log₂(6/5), 1/2)`.
  - "`> 3/8`": `f2A_root_bounds` holds for every root in `(log₂(6/5), 1/2)`, so for the paper's `α_{2A}*`; it
    also gives `α_{2A}* < 39/100`.
  - Not formalized: the uniqueness, and the decimal value beyond the enclosure `(3/8, 39/100)`. A bisection gives
    `α_{2A}* = 0.3843586…`, inside the enclosure and as in the paper. The paper's endpoint values
    `f_{2A}(log₂(6/5)) ≈ 0.0221` and `f_{2A}(1/2) ≈ 0.6337` (`main.tex:308`) agree with mine (`0.02205`, `0.63373`).
- **The existence of `c(α)`.** `thm12_1` and its two variants give the bound with `c(α) = 1/2 ∈ (0, 1]` for every
  `0 < α < α₂A`, for every root `α₂A` in `(log₂(6/5), 1/2)`. The paper's unique root is such a root, so the claim
  holds without uniqueness, as the documents say. The bound holds for every `r ≥ 0`, which contains "for all
  `r ≥ 1`". `M(r)` is covered by the bound for every matrix space over every infinite field (`FORMALIZATION.md`,
  Differences, item 3), and `SR_F(T)` by `thm12_1_sliceRank`.
- **"In particular, `2r − (2/3) r^{3/8}`"** is `coupled38` with its variants, unchanged since version 2.
- The documents state what is not formalized: `FORMALIZATION.md:333-335` (uniqueness and value), Differences,
  item 13 (`:326-329`), and the release description, lines 134–137.

### Docstrings

- The module docstring (`:4-19`) describes the definitions, `f2A_eq`, `f2A_bases_pos`, the two bounds, the root
  and `thm12_1` exactly as stated: "has a root in `(3/8, 39/100)`", "every root in `(log₂(6/5), 1/2)` lies in
  `(3/8, 39/100)`", and the existence claim "for every root `α_{2A}` … and every `0 < α < α_{2A}`".
- The docstrings of the theorems match their statements; the directions of `rpow39_le` and `le_rpow10039` are
  stated correctly ("`x^{39/100} ≤ M` from `x^39 ≤ M^100`", "`L ≤ x^{100/39}` from `L^39 ≤ x^100`").

### Findings

1. **NIT, `PaperVIII/Roots2A.lean:5` and `:14-15`.** The title speaks of "the root `α_{2A}*`", the paper's name for
   the unique root, and the module docstring nowhere says that uniqueness is not proved; only the documents say
   so. The statements themselves are worded correctly ("a root", "every root").
   - Fix (at the next change of the Lean sources, since it needs a new clean build): "roots of `f_{2A}(α) = 1/4`"
     in the title, and at `:15` "Uniqueness is not proved; the bound does not need it."

---

## (b) Proofs: PASS

I re-derived every step.

### `two_rpow_neg_eq`, `f2A_eq` (`:35-48`)

- `2^{−α} = (2^α)⁻¹ = (2⁻¹)^α` (`Real.rpow_neg`, `Real.inv_rpow`, base `2 ≥ 0`), and `2⁻¹ = 1/2`.
- After unfolding `teff`, the two base identities are polynomial identities in `2^{−α}` (`ring`), computed in
  part (a); then `two_rpow_neg_eq` rewrites `2^{−α}` as `(1/2)^α`.

### `rpow39_le`, `le_rpow10039` (`:51-57`)

- `e39` and `e10039` (`Thr39.lean:26`, `:28`) write `39/100` and `1/(39/100)` as quotients of natural numbers.
  `rpow_natdiv_le` and `le_rpow_natdiv` (`Thr38.lean:38-46`) give, for `x, M, L ≥ 0` and `n ≠ 0`,
  `x^{m/n} ≤ M` from `x^m ≤ M^n` and `L ≤ x^{m/n}` from `L^n ≤ x^m` (the `n`-th power is monotone on
  `[0, ∞)`). With `(m, n) = (39, 100)` and `(100, 39)` these are the two lemmas.
- They are the converse directions of `le_rpow39` and `rpow10039_le` in `Thr39.lean`; the names do not clash.

### `two_rpow_neg_lt_56`, `logb_65_pos`, `logb_65_lt_38` (`:60-77`)

- `2^{log₂(6/5)} = 6/5` (`Real.rpow_logb`), so `log₂(6/5) < α` gives `6/5 < 2^α` (base `2 > 1`), and
  `(1/2)^α = (2^α)⁻¹ < (6/5)⁻¹ = 5/6`.
- `log₂(6/5) > 0` since `6/5 > 1`.
- `log₂(6/5) < 3/8` is `6/5 < 2^{3/8}` (`Real.logb_lt_iff_lt_rpow`). `le_rpow38` gives `1.29 ≤ 2^{3/8}` from
  `1.29⁸ = 7.6686… ≤ 8 = 2³`, and `6/5 < 1.29`.

### `f2A_bases_pos` (`:80-89`)

- `0 < x < 5/6`. The first base `x(1 + x)/5` is positive.
- The hint `(5/6 − x)(5/6 + x) > 0` gives `x² < 25/36`, so `10 − x − 11x² > 10 − 5/6 − 275/36 = 55/36 > 0`.
  (The second base vanishes at `x = 10/11`, i.e. `α = log₂(11/10)`, as in the paper.)

### `f2A_lt_quarter` (`:92-121`), for `log₂(6/5) < α ≤ 3/8`

- `x ≥ (1/2)^{3/8}` (exponent `α ≤ 3/8`, base `1/2 < 1`), and `(1/2)^{3/8} ≥ 0.7711`; also `x < 5/6`.
- First base: the hint `(5/6 − x)(x + 11/6) > 0` is `55/36 − x − x² > 0`, so `x(1 + x)/5 < 11/36`, the value
  at `x = 5/6`.
- Second base: the hint `(x − 0.7711)(11x + 11 · 0.7711 + 1) ≥ 0` is `11x² + x ≥ 11 · 0.7711² + 0.7711`, so the
  base is at most its value at `x = 0.7711`, `0.537670538 ≤ 0.5377`. It is positive as in `f2A_bases_pos`.
- `1/α ≥ 8/3` (`α ≤ 3/8`), and for a base in `(0, 1]` a larger exponent gives a smaller power
  (`Real.rpow_le_rpow_of_exponent_ge`); then monotonicity in the base (`Real.rpow_le_rpow`) and `rpow83_le`:
  `f2A α ≤ (11/36)^{8/3} + 0.5377^{8/3} ≤ 0.0425 + 0.192 = 0.2345 < 1/4`.

### `quarter_lt_f2A` (`:124-164`), for `39/100 ≤ α < 1/2`

- `x ≤ (1/2)^{39/100} ≤ 0.7632` (`rpow39_le`) and `x ≥ (1/2)^{1/2} ≥ 0.7071` (`le_rpow_natdiv` with
  `(m, n) = (1, 2)`; the statement is rewritten from `((1 : ℕ) : ℝ)/((2 : ℕ) : ℝ)` to `1/2`).
- First base: hint `(x − 0.7071)(x + 1 + 0.7071) ≥ 0`, i.e. `x + x² ≥ 0.7071 + 0.7071²`, so the base is at least
  `0.241418082 ≥ 0.2414`; and at most `0.269134848 ≤ 1` (value at `0.7632`).
- Second base: hint `(0.7632 − x)(11x + 11 · 0.7632 + 1) ≥ 0`, so the base is at least `0.565916672 ≥ 0.5659`; and
  with `x² ≥ 0.7071²` it is at most `0.758601098 ≤ 1`.
- `1/α ≤ 100/39`, and for a base in `(0, 1]` the smaller exponent gives the smaller power; with `le_rpow10039`:
  `f2A α ≥ 0.2414^{100/39} + 0.5659^{100/39} ≥ 0.026 + 0.232 = 0.258 > 1/4`.

### The numerical bounds, checked with exact fractions

| Bound | Lean check | Exact comparison | Ratio left/right |
|---|---|---|---|
| `2^{−3/8} ≥ 0.7711` | `le_rpow38` | `0.7711⁸ ≤ (1/2)³` | `0.999944` |
| `2^{3/8} ≥ 1.29` | `le_rpow38` | `1.29⁸ ≤ 2³` | `0.9586` |
| `(11/36)^{8/3} ≤ 0.0425` | `rpow83_le` | `(11/36)⁸ ≤ 0.0425³` | `0.9898` |
| `0.5377^{8/3} ≤ 0.192` | `rpow83_le` | `0.5377⁸ ≤ 0.192³` | `0.9872` |
| `2^{−39/100} ≤ 0.7632` | `rpow39_le` | `(1/2)³⁹ ≤ 0.7632¹⁰⁰` | `0.9908` |
| `2^{−1/2} ≥ 0.7071` | `le_rpow_natdiv` | `0.7071² ≤ 1/2` | `0.99998` |
| `0.2414^{100/39} ≥ 0.026` | `le_rpow10039` | `0.026³⁹ ≤ 0.2414¹⁰⁰` | `0.8133` |
| `0.5659^{100/39} ≥ 0.232` | `le_rpow10039` | `0.232³⁹ ≤ 0.5659¹⁰⁰` | `0.9551` |

- All eight hold. The tightest is `2^{−3/8} = 0.7711054… ≥ 0.7711`.
- The base bounds hold in exact arithmetic: `x(1 + x)/5 = 11/36` at `x = 5/6`; `(10 − x − 11x²)/5` is
  `0.537670538` at `0.7711`, `0.565916672` at `0.7632`, `0.758601098` at `0.7071`, and `11/36` at `5/6`;
  `x(1 + x)/5` is `0.241418082` at `0.7071` and `0.269134848` at `0.7632`.
- The two sums, `0.2345 < 1/4 < 0.258`, bound `f_{2A}` on the whole of each range. For comparison, in floating
  point `f_{2A}(3/8) = 0.2225` and `f_{2A}(39/100) = 0.2671`.

### `f2A_continuousOn` (`:167-187`)

- On `[3/8, 39/100]`, `f2A` agrees with the form of `f2A_eq` (`Set.EqOn`, `ContinuousOn.congr`).
- `α ↦ (1/2)^α` is continuous (base `≠ 0`), and `α ↦ 1/α` is continuous on the interval (`α ≥ 3/8 > 0`). A power
  `b(α)^{e(α)}` is continuous where `e(α) > 0` (the second case of the continuity lemma for `rpow`), so no sign
  condition on the bases is needed.

### `f2A_root_bounds`, `f2A_root` (`:190-209`)

- If `α ≤ 3/8`, then `f2A α < 1/4` (`f2A_lt_quarter`); if `α ≥ 39/100`, then `f2A α > 1/4` (`quarter_lt_f2A`).
  Either contradicts `f2A α = 1/4`.
- `f2A(3/8) < 1/4 < f2A(39/100)` (the two lemmas, using `log₂(6/5) < 3/8` and `39/100 < 1/2`), and the
  intermediate value theorem on `[3/8, 39/100]` (`intermediate_value_Icc`) gives `c` with `f2A c = 1/4`. Since
  `c ∈ [3/8, 39/100]` lies in `(log₂(6/5), 1/2)`, `f2A_root_bounds` puts it in the open interval.

### `thm12_1`, `thm12_1_anyField`, `thm12_1_sliceRank` (`:213-233`)

- `f2A_root_bounds` gives `α₂A < 39/100`, so `α < 39/100`, and `defect_le39` (resp. its variants) applies with
  `hα0`.
- `defect_le39` (`Partition39.lean:27-41`, unchanged since version 2) treats `crk X = 0` (`0^α = 0` for `α > 0`)
  and `crk X ≥ 1` (`r^α ≤ r^{39/100}`) from `coupled39`.

### Paper and Lean

- The paper gets uniqueness and location from the monotonicity of both terms on `(log₂(11/10), 1/2]` (derivative
  of `log a(y)/log y` and `log b(y)/log y`) and from the endpoint values (`main.tex:308`). The Lean avoids
  monotonicity: uniform bounds on `(log₂(6/5), 3/8]` and `[39/100, 1/2)` and the intermediate value theorem. This
  gives existence and location but not uniqueness, as the documents say.
- The Lean bound for `α < α₂A` comes from the explicit bound of Theorem 1.2 (2) (`coupled39`, through
  `defect_le39`) with `c = 1/2`. The paper proves part (1) from Section 4, part (1), with `c(α) = R₀^{−α}`
  (`main.tex:342`), and conversely uses part (1) for `α < α_{2A}*` in part (2) (`main.tex:363`). There is no
  circularity in the Lean: `coupled39` uses only the explicit bound `coupled38` of part (1), for its base range.

### Findings

None.

---

## (c) Changes and the deferred finding: PASS with nits

### Changes from the second stage

- **`diff -rq`** between the sources of the second stage of version 3 and the final sources of version 3 lists
  exactly four paths: `AxiomsCheck/PaperVIIIAxioms.lean`, `DEPS.txt` and `PaperVIII/Main.lean` differ, and
  `PaperVIII/Roots2A.lean` is new (171 files against 170).
- **`Main.lean`.** The two hunks (`:42-46` and `:57-62`) lie inside the docstring `/-! … -/` (`:5-63`). With
  comments and docstrings removed, the code is the same four tokens (`module`, `public import PaperVIII.CubeRoot`)
  as in the second stage and in version 2.
- **The axiom check.** One import (`import PaperVIII.Roots2A`, `:9`) and six lines `#print axioms` (`:77-82`), for
  `f2A_bases_pos`, `f2A_root`, `f2A_root_bounds`, `thm12_1`, `thm12_1_anyField` and `thm12_1_sliceRank`, the
  declarations of the two new rows of the statements table. The other lines are unchanged.
- **`DEPS.txt`.** The axiom-check entry (`:49`) gains `PaperVIII/Roots2A.lean`, and the new entry
  `PaperVIII/Roots2A.lean PaperVIII/Partition39.lean PaperVIII/Roots1.lean` (`:170`) matches the imports
  (`Roots2A.lean:1-2`). No declaration of `Roots1.lean` is used; the import brings in the continuity lemmas for
  `rpow` that `Roots1.lean` imports from Mathlib. This is harmless.
- **Relative to version 2**, by `diff -rq` against the shipped version-2 tree: `Main.lean`, the axiom check and
  `DEPS.txt` changed, and `PartitionInf.lean`, `Roots1.lean` and `Roots2A.lean` are new. This is what the release
  description says (lines 51–54).

### The deferred finding (c) 1 of the audit of the second stage

That finding had two parts. Both are resolved.

| Part | Then | Now |
|---|---|---|
| lead sentence of Theorem 1.2 (2)–(3) | named `Coupled39.lean`, `Partition.lean` and `Partition39.lean` only | `:42-43`: "…, `Partition39.lean` and `PartitionInf.lean`, which are not imported here either" |
| closing sentence on `α₁*` | cited `f1_lt_one_of_lt` without stating it | `:58-59`: "and `f₁(α) < 1` for `0 < α < α₁*` (`f1_root`, `f1_root_bounds`, `f1_lt_one_of_lt`)" |

- The wording follows the fix proposed then. As proposed, the change waited for the next change of the Lean
  sources, and it is covered by the clean build of part (d).

### The new sentence (`:59-62`)

- "Every root of `f_{2A}(α) = 1/4` in `(log₂(6/5), 1/2)` lies in `(3/8, 39/100)`, and one exists
  (`f2A_root_bounds`, `f2A_root`)" is right and claims no uniqueness.
- "with the bound for `α ≤ 39/100` this gives the existence claim of Theorem 1.2 (1) (`thm12_1`,
  `thm12_1_anyField`, `thm12_1_sliceRank`)" is right; that bound is `defect_le39`, named at `:50`.
- The summary is accurate. Two points of completeness remain (findings 1–2).

### Findings

1. **NIT, `PaperVIII/Main.lean:59-62`.** The sentence does not name `f2A_bases_pos`, the positivity claim of
   Theorem 1.2 (1), which the axiom check prints. It cites the existence claim without its form (`c = 1/2`, for
   every root), which is the pattern of the second part of the deferred finding.
   - Fix (optional): "…, and one exists (`f2A_root_bounds`, `f2A_root`); both bases of `f_{2A}` are positive for
     `α > log₂(6/5)` (`f2A_bases_pos`). With `defect_le39` this gives, for every such root `α_{2A}` and every
     `0 < α < α_{2A}`, the bound `2r − (1/2) r^α`: the existence claim of Theorem 1.2 (1) (…). The uniqueness of
     the root is not proved."
2. **NIT, `PaperVIII/Main.lean:30` and `:35`.** "Theorem 1.2 (1) and Theorem 1.1 (1) are in the modules
   `Coupled.lean` and `Exponents.lean`" and the bullet "**Theorem 1.2 (1)** (`coupled38`)" are unqualified, while
   `:61` now places "the existence claim of Theorem 1.2 (1)" in `Roots2A.lean`. The wording is unchanged since
   version 2.
   - Fix (optional): "the explicit bound of Theorem 1.2 (1)" at both places, as `FORMALIZATION.md:52` has it.

Both changes need a new clean build and can wait for the next change of the Lean sources; `FORMALIZATION.md`
lists every module and statement.

Observation: `Main.lean:13` has 124 characters (unchanged since version 2). The 120-character rule is one for the
documents only.

---

## (d) Build and hygiene: PASS with nits

- **Modules and exit codes.** The results file has its start and end lines and 170 entries, one for each `.lean`
  file of the final sources, each with `rc=0`. Every timing file ends with "Exit status: 0", and every command
  compiles the file of its entry into the build directory of the run.
- **Commands.** All 170 read `nice -n 19 lean -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false
  --threads=1 -o … -i … <file>`, with the toolchain `v4.35.0`.
- **Order.** Every module started after all the modules it imports had finished (by `DEPS.txt`); there is no
  violation. `PaperVIII/Roots2A.lean` compiled in 12.55 s, followed by the Paper VIII axiom check.
- **Outputs.** 168 outputs are empty; only the two axiom-check outputs are not.
- **Axiom lines.**
  - Paper VIII: 72 lines, with the names in the order of the `#print axioms` lines, each
    `[propext, Classical.choice, Quot.sound]`. The first 66 lines are byte-identical to those of the second stage;
    the six new ones follow.
  - Paper III: 161 lines, byte-identical to the second stage: 156 with the three axioms and five with `propext`
    and `Quot.sound` only (`H12_strictMono`, `le_H12`, `H12_add_three_le`, `r0seq_le`,
    `defect_ge_of_threshold`).
  - All 233 lines are within `propext`, `Classical.choice` and `Quot.sound`.
- **Sources.** `SOURCES.sha256` has 171 entries (170 `.lean` files and `DEPS.txt`) and equals the hashes of the
  final sources exactly. The internal checksum list of the build, made when the sources were sent to the build
  machine (whereas `SOURCES.sha256` is made when the logs are saved), lists the same 171 files with the same
  hashes; so the tree that was built is the final sources. The build started after the last change of the sources.
- **`DEPS.txt`.** The copy in the logs is byte-identical to that of the sources; its 170 entries equal the
  `import` and `public import` lines of their files, in order.
- **Hygiene.** No `sorry`, `axiom`, `native_decide` or `set_option` in `PaperIII/` and `PaperVIII/`; in the
  modules of the Paper VII record only the linter option of `MLNC/TightSup.lean:14`. Module counts: 38 under
  `PaperIII/`, 26 under `PaperVIII/`, 104 of the Paper VII record (18 + 10 + 37 + 21 + 14 + 4) and two axiom
  checks, 170 in all.
- **Sanitization.** Run in memory on all 342 log files that would be shipped, the sanitization of the packaging
  tool leaves none of the internal strings it checks for; the commands then read `nice -n 19 lean … -o
  build/PaperVIII/Roots2A.olean …`, and the start line names a generic build machine.

### Findings

1. **NIT (unchanged since version 2), the release description, line 173.** "the options were
   `-DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false`": the recorded commands also pass
   `--threads=1` (and run under `nice -n 19`), as the shipped logs show. Neither affects the result.
   - Fix (optional): "…`-DrelaxedAutoImplicit=false` (and `--threads=1`), from an empty output directory".

Observation: the logs do not record the commit of the prebuilt Mathlib (the release description, lines 159–160
and 171–172), so I could not check it.

---

## (e) Documents: PASS with nits

### What I checked

- **Counts.** `PaperVIII/`: 26 modules (`FORMALIZATION.md:29`; the release description, lines 17 and 146);
  170 modules in all (`FORMALIZATION.md:346`); 72 declarations in the axiom check, "the 16 of version 1, all named
  in `PaperVIII/Main.lean`, and the 56 added in versions 2 and 3, all named in the statements table"
  (`FORMALIZATION.md:31-32`; the release description, line 24). Compared by name: the first 16 names of the axiom
  check all occur in `Main.lean`, and the 56 others all occur, in backquotes, in the table.
  The filled line counts are consistent: `5,236 = 4,997 + 235 + 4` (the new module and the four new docstring
  lines) and `37,012 = 36,766 + 235 + 4 + 7` (with the seven new lines of the axiom check).
- **The two new rows** (`FORMALIZATION.md:57-58`). Row 57 states `thm12_1` and its variants as proved, with
  "none" as inputs. Row 58 states `f2A_bases_pos` (for every `α > log₂(6/5)`), `f2A_root` and `f2A_root_bounds`
  as proved (but see finding 1).
- **Note 21** (`FORMALIZATION.md:246-255`). The bases, the condition `x < 5/6`, the two ranges, all constants and
  the logic match the proofs of part (b) (but see finding 2).
- **Differences, item 11** (`:317-321`): right; "stated for every such root" matches the Lean (but see
  finding 3). **Item 13** (`:326-329`): the paper's monotonicity range `(log₂(11/10), 1/2]` and its uniqueness
  claim are rendered correctly (`main.tex:308`), and so is what the Lean proves; "Uniqueness is not needed for the
  existence claim" is right.
- **"Not formalized"** (`:333-335`): the uniqueness and the value of `α_{2A}*`, with the proved parts (existence,
  positivity, location) listed in parentheses, and the roots `α_vlo0`, `α₂*`. Correct and complete. The other
  items are unchanged and still correct.
- **The release description.** "What is new in version 3" (lines 47–51) and "What is formalized" (lines
  107–109) state `thm12_1` and its variants, `f2A_root`, `f2A_root_bounds` and (in "What is new")
  `f2A_bases_pos` correctly. "Not formalized" (lines 134–137) names the uniqueness and the value of `α_{2A}*`, and
  says that the existence of `c(α)` for `α ≤ 39/100` covers Theorem 1.2 (1) (`thm12_1`). The sentence on unchanged
  files (lines 53–54) is exact (part (c)).
- **`NOVELTY.md:11-13`**: "and the existence claim of Theorem 1.2 (1), with the location of the root `α_{2A}*`" is
  right. The date line ("repeated for this version") is unchanged; I could not check the searches, as I may not
  search.
- **Wording.** In the three documents, after filling: no absolute path; no internal name of a work folder, agent,
  session or build run; none of the terms that the public-record rules exclude (results without inputs are
  described as having "no named input"); no server or machine jargon; none of the placeholder names left. The
  acknowledgement of the release description speaks of "AI agents" in general (unchanged since version 2), which
  is not an internal name.
- **Line lengths after filling.** No line other than a table row exceeds 120 characters: the longest are 116
  (the release description, line 21), 118 (`FORMALIZATION.md`) and 112 (`NOVELTY.md`). Line 34 of the release
  description has 112 characters with both DOIs filled in.

### Findings

1. **NIT, `FORMALIZATION.md:58`.** The row is headed "Theorem 1.2 (1), the analytic statements used". No Lean proof
   uses `f2A_bases_pos`, and `thm12_1` does not use `f2A_root` (it only shows that the hypotheses of `thm12_1` can
   be met).
   - Fix: "Theorem 1.2 (1), the analytic statements:".
2. **NIT, `FORMALIZATION.md:251-252`** (note 21, second bullet). It does not say that both bases are at most `1`,
   which is what makes the smaller exponent `1/α ≤ 100/39` give a lower bound (the Lean proves both facts); the
   first bullet says so for its case.
   - Fix: "the exponent is `1/α ≤ 100/39`, both bases lie in `(0, 1]`, and `0.7071 ≤ x ≤ 0.7632`, so …".
3. **NIT, `FORMALIZATION.md:317-321`** (Differences, item 11). Unlike item 7 for Theorem 1.1 (1), the item does not
   say that `c(α) = 1/2` replaces the paper's `c(α) = R₀^{−α}` (`main.tex:342`), nor that the Lean route to the
   existence claim of Theorem 1.2 (1) goes through the explicit bound of Theorem 1.2 (2) (`coupled39`, with the lift,
   the chain and the thresholds at `39/100`), while the paper proves part (1) from Section 4, part (1), alone.
   - Fix: add "This replaces the paper's `c(α) = R₀^{−α}`. The Lean proof thus uses the proof of Theorem 1.2 (2)
     (Section 4, part (2)), which the paper's proof of part (1) does not."
4. **NIT, the release description, lines 47–50.** The item presents the existence claim of Theorem 1.2 (1) as new.
   Version 2 already derived that claim from `defect_le39`, using the paper's value `α_{2A}* ≈ 0.384359` (version 2,
   `FORMALIZATION.md`, Differences, item 11, and its release description, "Not formalized"). What version 3 adds is
   the Lean statement in terms of `f_{2A}` with the location of the root, which removes that dependence. The item
   on `α₁*` (lines 44–46) makes the corresponding link to version 2.
   - Fix: append "Version 2 derived this claim from `defect_le39` with the paper's value of `α_{2A}*`; it now rests
     on the location of the root proved in Lean."

---

## Overall verdict: PASS with nits

| Part | Verdict |
|---|---|
| (a) Statements | PASS with nits |
| (b) Proofs | PASS |
| (c) Changes and the deferred finding | PASS with nits |
| (d) Build and hygiene | PASS with nits |
| (e) Documents | PASS with nits |

- **Statements.** `teff` and `f2A` are the paper's `t_eff` and `f_{2A}`.
  - `f2A_bases_pos` proves the positivity of both bases for every `α > log₂(6/5)`, which contains the paper's
    interval.
  - `f2A_root` and `f2A_root_bounds` prove that a root exists and that every root in `(log₂(6/5), 1/2)` lies in
    `(3/8, 39/100)`; so the paper's `α_{2A}* > 3/8`.
  - `thm12_1` and its two variants give the existence claim of Theorem 1.2 (1) with `c(α) = 1/2`, for every such
    root, with no named input.
  - The uniqueness and the decimal value of `α_{2A}*` are not formalized, as the documents say. A bisection gives
    `0.3843586…`.
- **Proofs.** I re-derived every step by hand. All eight numerical bounds hold in exact arithmetic (the tightest
  is `0.7711⁸ ≤ 1/8`, ratio `0.99994`), and so do all base bounds. The uniform bounds `0.2345 < 1/4 < 0.258`
  locate every root, and the intermediate value theorem gives one.
- **Changes.** Exactly the four expected paths changed. `Main.lean` changed in its docstring only, and the deferred
  finding (c) 1 of the audit of the second stage is resolved in both its parts.
- **Build.** The clean build of the final sources compiled all 170 modules with `rc=0` and no messages.
  - All 72 + 161 axiom lines are within `propext`, `Classical.choice` and `Quot.sound`.
  - `SOURCES.sha256` and the internal checksum list of the build match the final sources exactly, and `DEPS.txt`
    matches the imports.
- **Documents.** The counts are right. The new rows, note 21, Differences, items 11 and 13, "Not formalized",
  "What is new in version 3" and "What is formalized" are accurate. The wording rules hold, and all lines stay
  within 120 characters after filling.

No BLOCKER, no MAJOR and no MINOR finding.

Optional (NIT):
- documents, no new build:
  - `FORMALIZATION.md:58`: "the analytic statements used" ((e) 1);
  - `FORMALIZATION.md:251-252`: note 21, the bases are at most `1` ((e) 2);
  - `FORMALIZATION.md:317-321`: Differences, item 11, the constant and the route ((e) 3);
  - the release description, lines 47–50: the link to version 2 ((e) 4);
  - the release description, line 173: `--threads=1` ((d) 1, unchanged since version 2);
- Lean docstrings, which would need a new clean build:
  - `Roots2A.lean:5`, `:14-15`: the title and the missing remark on uniqueness ((a) 1);
  - `Main.lean:59-62`: `f2A_bases_pos` and the form of the claim ((c) 1);
  - `Main.lean:30`, `:35`: "the explicit bound of Theorem 1.2 (1)" ((c) 2).

  These can wait for the next change of the Lean sources.

Observation: in the published audit file, the audit of the second stage calls its tree "the final sources of
version 3", the name this audit uses for the present tree. The header of that file could say that Part 5's final
sources are those of the second stage.

---

## Final check

Scope: the release as it is to be published:
- the pack: `paper8_lean.tar.gz`, `FORMALIZATION.md`, `NOVELTY.md`, `AUDIT.md`, `AUDIT_RESOLUTION.md`, `logs/full/`
  and `SHA256SUMS`;
- the wrappers: the release description, `CITATION.cff`, `LICENSE`, `lakefile.toml`, `lean-toolchain` and
  `SHA256SUMS`, with all placeholders filled.

I compared them with their origins: the final sources, the raw logs of the final clean build, the document
templates, the inputs of the public audit files, and the pack and the wrappers of version 2; for the included parts
also with the tarball of version 1, version 6 of the Paper III Lean record and a local copy of version 1 of the
Paper VII Lean record. I did not prepare the release. I built nothing and ran no Lean or Lake, and I changed no file
except this one, to add this section. All checks are read-only: `sha256sum`, `cmp`, `diff`, `tar` (extraction into
a scratch folder outside the release folders), and Python checks of my own. The first `sha256sum -c` was run from
inside the two release folders; it writes nothing, and I repeated the verification from outside. All other checks
ran outside the release folders.

### 1. Integrity: PASS

- **Checksums.** `sha256sum -c` passes for the pack (347 entries: the four documents, the tarball and 342 log
  files) and for the wrappers (5 entries). In both, the entry set equals the file set, and there are no hidden
  files, empty folders or symbolic links. The pack's list writes its paths with a leading `./`, as in version 2.
- **Tarball and final sources.** The tarball (`f8781ed5…`) holds 171 files under `lean/`: the 170 `.lean` files and
  `DEPS.txt`. `diff -r` between the extracted tree and the final sources is empty. The `SOURCES.sha256` of the final
  clean build (171 entries) matches the extracted tree, with equal entry and file sets, and the internal checksum
  list of the build lists the same 171 files with the same hashes. The last change of the sources precedes the
  start of the build.
- **Determinism.** The gzip header has MTIME 0 and no file name. The 181 tar members (10 folders, 171 files) are in
  name order, with one fixed time (2026-12-21 00:00:00 UTC), owner and group 0 with empty names, modes 0664 and
  0775, and no extended headers. Rebuilt in memory from the extracted files with these fields, the uncompressed tar
  stream equals the shipped one byte for byte (and likewise for version 2). The 175 members whose content is
  unchanged since version 2 have byte-identical tar headers in both tarballs.
- **Against version 2.** The checksums of the version-2 pack and wrappers pass. `diff -r` with the extracted
  version-2 tree reports exactly:
  - the new modules `PaperVIII/PartitionInf.lean` (87 lines), `PaperVIII/Roots1.lean` (179) and
    `PaperVIII/Roots2A.lean` (235);
  - `PaperVIII/Main.lean`: lines 42–46 and 53–62, all inside the module docstring (lines 5–63); the code
    (`module`, `public import PaperVIII.CubeRoot`) is unchanged;
  - `AxiomsCheck/PaperVIIIAxioms.lean`: three imports and twelve `#print axioms` lines (60 to 72);
  - `DEPS.txt`: the entries of the three new modules, and the three as dependencies of the axiom-check entry. All
    170 entries equal the in-package imports of their files.

### 2. Logs: PASS

- **File set.** The raw logs have 344 files and `logs/full/` 342: all except `SOURCES.sha256` and the internal
  checksum list of the build.
- **Substitutions.** I compared every shipped file with its raw counterpart, character by character. 171 files are
  byte-identical (the 170 `.out` files and `DEPS.txt`). The other 171 (the 170 `.time` files and `RESULTS.txt`)
  have the same number of lines and differ only by:
  - the compiler path, replaced by `lean` (170 times);
  - absolute output paths, made relative (`build/…`, 340 times);
  - the host name, replaced by `build-machine` (once, `RESULTS.txt:1`).

  No other difference occurs, and no absolute path or user, folder, build-run or machine name remains.
- **Results.** `RESULTS.txt` has `START`, 170 module lines and `ALLDONE`. The 170 names are the 170 source modules,
  each once, all with `rc=0`, and no module started before every module it imports had finished. All `.time` files
  report `Exit status: 0`; each compiles its own file into `build/` with `nice -n 19 lean -DElab.async=false
  -DautoImplicit=false -DrelaxedAutoImplicit=false --threads=1`. `logs/full/DEPS.txt` equals `lean/DEPS.txt`.
- **Outputs.** Only `AxiomsCheck_PaperIIIAxioms.out` and `AxiomsCheck_PaperVIIIAxioms.out` are non-empty.
  - `PaperVIII`: 72 lines, equal in order to the 72 `#print axioms` lines, each
    `[propext, Classical.choice, Quot.sound]`.
  - `PaperIII`: 161 lines, equal in order to its 161, 156 with these three axioms and 5 with `[propext, Quot.sound]`.

### 3. Documents and wrappers: PASS

- **Copied documents.** `FORMALIZATION.md` and `NOVELTY.md` are byte-identical to their origins, and `AUDIT.md` and
  `AUDIT_RESOLUTION.md` to the composed public files (section 4).
- **Release description.** It equals its template except the five placeholders, each filled once within its line
  (lines 17, 21, 27 and 34):
  - recomputed from the final sources, the 26 `PaperVIII` modules have 5,236 lines and all 170 `.lean` files
    37,012 (the newline count and Python's line split agree, and every file ends with a newline);
  - the DOIs are `10.5281/zenodo.25510861` (version 1) and `10.5281/zenodo.25518595` (version 2), both on line 34,
    and `10.5281/zenodo.25508796` (the Paper VII Lean record, line 21), each in backquotes after "Zenodo";
  - no placeholder, zero DOI or to-do marker is left in the wrappers, `FORMALIZATION.md`, `NOVELTY.md` or the Lean
    sources; the audits mention placeholder names and a zero DOI only where they discuss the template.
- **`lakefile.toml`** parses as TOML and differs from version 2's only in `version = "0.3.0"`. It has nine
  `[[lean_lib]]` entries, each with the glob of its own name, requires Mathlib at rev
  `56a005855ea17e0b0958f73ec801ae140b0a1679` and sets `Elab.async = false` in `[leanOptions]`. The default targets
  are the eight libraries other than `AxiomsCheck`, as in version 2.
- **`CITATION.cff`** parses as YAML and differs from version 2's only in `version: "3"`. It references the paper,
  version 6 of the Paper III Lean record and version 1 of the Paper VII Lean record.
- **`LICENSE` and `lean-toolchain`** (`leanprover/lean4:v4.35.0`) are byte-identical to version 2's.
- **Claims checked against the sources:**
  - the hygiene sentences: no `sorry`, `admit`, `axiom` declaration, `native_decide` or `set_option` in `PaperIII`,
    `PaperVIII` and `AxiomsCheck`, and in the included modules only `set_option linter.unusedSectionVars false`
    (`MLNC/TightSup.lean:14`);
  - the list of files changed since version 2 (release description, lines 52–55);
  - the statements of the twelve new declarations (`pr_any_of`, `pr38_any`, `pr39_any`, `f1_root`,
    `f1_root_bounds`, `f1_lt_one_of_lt`, `f2A_bases_pos`, `f2A_root`, `f2A_root_bounds`, `thm12_1`,
    `thm12_1_anyField`, `thm12_1_sliceRank`), as the release description, `FORMALIZATION.md` (rows at lines 56–58
    and 78, notes 19–21) and `Main.lean` give them; the constants of note 21 are those of `Roots2A.lean`;
  - the included parts: the 38 `PaperIII` modules and `AxiomsCheck/PaperIIIAxioms.lean` are byte-identical to
    version 6 of the Paper III Lean record, and the 104 modules of the Paper VII record to the local copy of its
    version 1, which holds the same 38 `PaperIII` modules; by `DEPS.txt`, the 104 reach 29 `PaperIII` modules, all
    through `PaperIII.FinalForms` (`FORMALIZATION.md:18-20`).

### 4. Public audit files: PASS (nits)

- **Composition.** Composing both files again in memory from the current inputs reproduces the shipped `AUDIT.md`
  and `AUDIT_RESOLUTION.md` byte for byte.
  - `AUDIT.md` is the new header (lines 1–24), then the version-2 `AUDIT.md` from `# Part 1: version 1` on,
    byte-identical, then Parts 4–6 (from lines 3126, 3605 and 4303).
  - `AUDIT_RESOLUTION.md` is its header, as in version 2, then the version-2 file from `# Part 1: version 1` on,
    byte-identical, then Parts 4–6 (from lines 271, 303 and 351).
- **Part 4** differs from the internal audit of the first stage in 34 lines, and only in file names: the first-stage
  names of `FORMALIZATION.md` and `NOVELTY.md` become the shipped names, and the template of the release description
  becomes "the release description" or "the release description, line(s) …", with an en dash in ranges. I read all
  34 pairs: every change keeps its meaning, and all findings (one MINOR, eight NITs), severities, verdicts, line
  numbers and counts are unchanged. Seven of the changed lines now exceed 120 characters (finding 3).
- **Parts 5 and 6** and the three new responses are their internal originals, verbatim; no substitution applies.
- **Header.** The descriptions of the six parts match their headings and scopes, including the note on the "final
  sources" and the superseded pack of Part 5. The paragraph on `logs/full/` is accurate: the shipped logs are those
  of the build checked in Part 6, part (d) (170 modules; `Roots2A.lean` in 12.55 s in both), sanitized and without
  the two hash lists, and the builds of Parts 4 and 5 (168 and 169 modules) belong to earlier stages. For the
  opening sentence, see finding 1.
- **Resolutions, spot-checked in the final files.**
  - Part 4, points 1–9: the audits of versions 1, 2 and 3 in the Layout (release description, line 155);
    `FORMALIZATION.md:24-26`; note 19 (lines 222–225 and its bullets); the row at line 78 (`r ≥ 2`); line 34 of the
    release description (112 characters); its lines 38 and 40–41 (`F, a, b : Type`, `pr_any_of`) and 54–55
    (dependencies); the docstrings of `PartitionInf.lean` and `Main.lean`. All are present.
  - Part 5, items 1–7 and the seven points on its final check: the lead sentence of the `Main.lean` summary now
    names `PartitionInf.lean` (lines 42–43, fixed in the final sources and checked in Part 6); the item on the root
    `α₁*` in "What is formalized" (release description, lines 111–112); Differences, items 7 and 12; the separate
    item for the value of `α₁*` (`FORMALIZATION.md:338`); the re-wrapped lines 40–42. The long lines of Part 4 and
    the titles of `CITATION.cff` are kept, as decided there.
  - Part 6, items 3–8: `--threads=1` (release description, line 174); "analytic statements on `f_{2A}`"
    (`FORMALIZATION.md:58`); "at most `1`" in note 21 (line 248); Differences, item 11, with `c(α) = R₀^{−α}` and
    the route through Theorem 1.2 (2) (lines 318–323); the link to version 2 (release description, lines 49–51);
    the header sentence on Part 5. All are present.
  - Part 6, items 1–2 (Lean docstrings, left for the next change of the sources): `Roots2A.lean` and `Main.lean`
    are as compiled in the final clean build, and `FORMALIZATION.md` states what they omit (that the uniqueness of
    `α_{2A}*` is not proved, in "Not formalized" and Differences, item 13; `f2A_bases_pos`; "explicit bound" for
    `coupled38`).

### 5. Public-record wording: PASS (nits)

I scanned the four documents of the pack, both checksum lists, the wrappers, the 342 log files, and the 170 Lean
sources and `DEPS.txt` of the tarball. They contain:
- no absolute path, and no internal name of a work folder, agent, session, build run or machine;
- no internal handoff term;
- no generic reference to AI developers;
- neither of the two words excluded for results stated without hypotheses; "no named input" is used;
- no name of an unshipped tool; the audits name only standard tools and describe their own checkers generically.

The remaining matches are generic or frozen:
- `build-machine`, the sanitized host name; "agent" and "session" inside the descriptions of wording checks; "AI
  agents" in the acknowledgement (release description, line 184), unchanged since version 2;
- the Lean names `Bridge` and `MLNCBridge`, and the lower-case form of that library name in the docstring of the
  included module `Bridge/Iface.lean:8`, unchanged since version 2;
- the file name of the release description, only in the wrappers' `SHA256SUMS`;
- the placeholder names of the template, only where the audits discuss it, and the internal names of the composed
  public copies in Part 2 (`AUDIT.md:1577`, `:1966`, `:2095-2096`), shipped so with version 2;
- Lean variable names such as `D1` and `d2` in included modules.

No document, wrapper or Lean source has a byte-order mark, a carriage return, a tab, a control character or
trailing whitespace; the timing logs keep the tabs of their machine format.

Lines over 120 characters outside tables:
- the release description: none (the longest is line 21, with 116; line 34 has 112); `FORMALIZATION.md`: none
  (118); `NOVELTY.md`: none (112); `lakefile.toml`, `lean-toolchain` and `LICENSE`: none;
- `CITATION.cff`: 2 (finding 3);
- `AUDIT.md`: 22, of which 15 are in Parts 2–3, shipped so with version 2, and 7 in Part 4 (finding 3); none in the
  header, Part 5 or Part 6;
- `AUDIT_RESOLUTION.md`: 1, line 51 (206 characters, in Part 1, shipped so with versions 1 and 2).

### 6. Consistency: PASS

- **Modules.** 38/26/104 (18/10/37/21/14/4)/2 = 170 in the tarball, `RESULTS.txt`, `DEPS.txt`, the release
  description (lines 17–25 and 147–150), `FORMALIZATION.md` (lines 16–18, 29 and 348) and Part 6.
- **Declarations.** 72 are printed for `PaperVIII`: the 16 of version 1 (as in the axiom check of the version-1
  tarball), each named in `Main.lean`, and 56 more (44 of version 2 and 12 of version 3), each in the Lean column of
  the statements table; all 72 are declared in `PaperVIII/`. 161 are printed for `PaperIII`. The release description
  (lines 24–25), `FORMALIZATION.md` (lines 31–32), the axiom checks, the logs and Part 6 agree.
- **Statement names.** Every backquoted identifier of the release description, `FORMALIZATION.md` and `NOVELTY.md`
  that names a declaration is declared in the sources; the other matches are library, module and Mathlib names,
  notation and variables. `PaperVII.deltaM_ge_of_mmax` is, as the text says, in a module of the Paper VII record
  that is not included. Every theorem presented as new in version 3 is among the 72 printed declarations.
- **Versions.** Version 3 in the title of the release description, `"3"` in `CITATION.cff` and `0.3.0` in
  `lakefile.toml`. The Paper III record is cited as version 6 and the Paper VII record as version 1 throughout.
- **DOIs.**
  - The paper: `10.5281/zenodo.25503975` (release description, `CITATION.cff`, `FORMALIZATION.md`, `NOVELTY.md`,
    `Main.lean`).
  - Version 6 of the Paper III record, `10.5281/zenodo.25500860`, and version 1 of the Paper VII record,
    `10.5281/zenodo.25508796`: each in the release description, `CITATION.cff` and `FORMALIZATION.md`.
  - Versions 1 and 2 of this record: `10.5281/zenodo.25510861` and `10.5281/zenodo.25518595` (release description,
    line 34).
  - Papers III, IV, VI and VII keep the DOIs of version 2 (release description, lines 11–14).
- **Toolchain.** Lean `v4.35.0` and Mathlib `56a00585…` agree across the release description, `lakefile.toml`,
  `lean-toolchain`, `FORMALIZATION.md`, `NOVELTY.md` and the compiler path in the raw logs.

### Findings

1. **NIT, `AUDIT.md:3` (header).** "the independent audits of this record, each followed by its re-verifications".
   Parts 1–3 have re-verifications, Part 5 has its final check and Part 6 this one, but Part 4 has none of its own:
   its fixes were checked in Part 5, part (c).
   - Fix (optional): "…, each followed by its re-verifications (for Part 4, part (c) of Part 5)".
2. **NIT, `AUDIT.md:4338` (Part 6, method).** "All line numbers below are those of the shipped files." The five
   document fixes made after Part 6 moved lines:
   - in the release description, the passages that Part 6 cites at line 51 or later are one line lower (`:173` is
     now 174, `:107-109` now 108–110, `:134-137` now 135–138, `:146` now 147);
   - in `FORMALIZATION.md`, the passages cited from the second bullet of note 21 up to Differences, item 11, are one
     line lower (item 11 itself grew by a line), and those after item 11 two lines lower (`:251-252` is now 252–253,
     `:317-321` now 318–323, `:326-329` now 328–331, `:333-335` now 335–337, `:346` now 348).
   - Apart from the passages that the fixes changed, only the positions moved, and the header says that each part
     refers to the files as they were at the time of its checks. Fix: none needed, as for Part 5.
3. **NIT, line lengths (carried over).** `AUDIT.md:3450`, `:3485`, `:3489`, `:3503`, `:3510`, `:3536` and `:3541`
   (Part 4) have 124 to 142 characters, while their originals have at most 117: the composition lengthened them when
   it replaced the template name of the release description, with its line numbers, by "the release description,
   line(s) …". `CITATION.cff:4` and `:21` have 176 and 142 characters, as in version 2. Both were raised in the
   final check of Part 5 and kept by decision; the meaning is unaffected.
   - Fix (optional): as proposed there (re-wrap when composing; YAML folded scalars).

Observations (no finding):
- `CITATION.cff` gives `date-released: "2026-12-22"`, as in version 2; it is right if version 3 is published on that
  date.
- The titles of the release description, `CITATION.cff`, `FORMALIZATION.md` and `NOVELTY.md` qualify Theorem 1.2
  with "(explicit bounds)", as in version 2. They agree with each other, and since the existence claims of
  Theorem 1.2 (2)–(3) for `α > 39/100` remain unformalized, the qualifier is still fair.
- The packaging tool fixes the names, order, owner, group and time of the tar members, but not their modes, which
  come from the umask of the run (0664 and 0775 here, as in version 2). A run under another umask would give other
  bytes; the shipped tarball is not affected.
- The logs do not record the commit of the prebuilt Mathlib (release description, lines 172–173), as Part 6 noted.
- `NOVELTY.md:3` says that the searches were repeated for this version. I made no web searches and cannot confirm
  it.
- Once this section is added, `AUDIT.md` must be composed again and the pack's `SHA256SUMS` regenerated (and
  `AUDIT_RESOLUTION.md` too, if a response is added); no other file of the pack and no wrapper changes.

### Verdict: PASS with nits

The pack and the wrappers are complete and consistent. The tarball holds exactly the audited final sources and is
deterministic, and its changes from version 2 are exactly the three new modules, the docstring of `Main.lean`, the
Paper VIII axiom check and `DEPS.txt`. The shipped logs are the raw logs of the final clean build after the three
sanitizing substitutions only: all 170 modules have `rc=0`, and all 72 + 161 axiom lines are within `propext`,
`Classical.choice` and `Quot.sound`. The documents, the public audit files and the wrappers are as intended, with
every placeholder correctly filled. No BLOCKER, no MAJOR and no MINOR finding. The three NITs need no change of the
Lean sources and no new build, and none is required before publication.


---

# Part 7: version 4

# Audit of version 4: Paper VIII, Theorem 1.2 (2)–(3) for every exponent below `α₂*`, and the root `α₂*`

Scope:
- the six new modules of `PaperVIII/`:
  - `Alpha2.lean` (280 lines): the definitions `bfun`, `vlo`, `Lfun`, `Rfun`, `alpha2` and the theorems `bfun_eq`,
    `Rfun_eq`, `rpow395_le`, `le_rpow200_79`, `half_rpow_bounds`, `bfun_bounds`, `R_bracket_pos`, `bpow_lt`,
    `vlo_le`, `Lfun_anti`, `Rfun_lt`, `LR_anti`, `LR_39`, `LR_395`, `LR_continuousOn`, `alpha2_exists`,
    `alpha2_spec`;
  - `Alpha2U.lean` (181): `half_rpow_wide`, `half_rpow_hi`, `bfun_bounds_wide`, `bpow_lt_wide`, `Lfun_anti_wide`,
    `R_bracket_wide`, `Rfun_lt_wide`, `Rfun_le_fifth`, `L39_ge`, `alpha2_unique`, `vlo_alpha2_pos`;
  - `FinalGen.lean` (301): `phiGen`, `ContraPack`, `lt_rpow_one_div`, `contraGen`, `finGen_pre`, `finGen_bounds`,
    `finalGen`;
  - `ThrGen.lean` (356): `exists_delta`, `le_rpow395`, `rpow200_79_le`, `half_rpow_ge_7604`, `quarter_rpow`,
    `half_mul_rpow`, `lim_conds`, `Rfun_pos`, `lim_L`, `exists_pack`, `ThrAt`, `thrGen`;
  - `CoupledGen.lean` (270): `coupledGen_step`, `coupledGen_fin`, `exists_R0`, `thm12_2`, `thm12_2_anyField`,
    `thm12_2_sliceRank`;
  - `PartitionGen.lean` (41): `thm12_3_deltaM`, `thm12_3_pr`;

  together with what they use from modules unchanged since version 3 (`final39`, `fin39_pre`, `fin39_bounds`,
  `coupled39_step`, `coupled39_fin`, `tcap_bound`, `step_gen2`, `core_numbers2`, `chain4`,
  `concaveOn_rpow_half_sub`, `le_rpow_natdiv`, `rpow_natdiv_le`, `le_rpow39`, `rpow10039_le`, `rpow39_le`,
  `rpow_lt_rpow_base_exp`, `defect_le39`, `cubeRoot_bound`, `mmax_le_of_bound`, `deltaM_ge_of_bound`, `pr_any_of`);
- the other source changes (`PaperVIII/Main.lean`, `AxiomsCheck/PaperVIIIAxioms.lean`, `DEPS.txt`), and the
  byte-identity of every other file with version 3;
- the clean build of the version-4 sources (to be shipped as `logs/full/`);
- `FORMALIZATION.md`, `NOVELTY.md` and the release description in their pre-release form: the passages new in
  version 4, the counts, the public wording and the line lengths after filling.

Sources and method:
- Paper VIII, `main.tex`, read as text: Theorem 1.2 (lines 96–126; part (2) at 107–114, part (3) at 115–125); the
  setup of Section 3 (`u`, `γ`, `β_Q`, `β_R`, `A`, `B`, lines 203–227) and displays (5)–(7) (lines 271–284); the
  root analysis and the limiting auxiliary inequalities (302–318); the proof of part (1) with displays (8)–(10)
  (321–361); the proof of part (2) (363–424). The display numbers were read off the compiled paper: (8) is the four
  auxiliary conditions (LaTeX label `AUX`), (9) the threshold inequality of part (1), (10) `t < t_cap(r)`, (11) the
  three conditions on `v_{lo,0}` and `w_min` (label `AUX2`) and (12) the two endpoint inequalities (label `T2B`).
- Version 3: its source tree, which equals the `lean/` tree of the shipped version-3 tarball (171 files, compared in
  memory), its audit, the resolution of that audit, and its clean-build logs.
- The documents in their pre-release form. `FORMALIZATION.md` and `NOVELTY.md` are copied verbatim by the packaging
  tool; in the release description the placeholders are filled in within their lines. I filled them in memory:
  `6,674` lines for the 32 `PaperVIII` modules and `38,473` for all 176 `.lean` files (newline count and Python's
  line split agree, and every file ends with a newline), the DOIs `10.5281/zenodo.25510861` (version 1),
  `10.5281/zenodo.25518595` (version 2) and `10.5281/zenodo.25508796` (the Paper VII Lean record), and stand-ins of
  23 and 24 characters for the DOI of version 3. Line numbers below are those of the shipped files.
- I built nothing and ran no Lean or Lake. All checks are read-only: `diff`, `cmp`, `sha256sum`, `grep`, and Python
  checks of my own, run with `python3 -I` outside the source tree:
  - exact rational arithmetic (`fractions`) for every numerical bound of the new modules (52 comparisons), and a
    floating-point bisection for the roots `α₂*`, `α_vlo0` and `α_{R min}`;
  - a tree comparison (byte by byte), a comment stripper and an import checker (`import` and `public import`);
  - a log checker (names, exit codes, commands and options, dependency order, outputs, axiom lines, source hashes,
    the internal checksum list of the build) and an in-memory run of the log sanitization of the packaging tool;
  - name coverage, placeholder filling, line-length, wording and character scans of the documents.
- I re-derived every step of the new proofs by hand. That the Lean steps compile I take from the clean build, which
  I checked (part (d)). Its logs appeared while I was working; all checks of part (d) were run on the complete logs.

---

## (a) Statements: PASS with nits

### The definitions (`Alpha2.lean:22-33`)

`x = 2^{−α}` is written `(2 : ℝ) ^ (-α)`, and `teff` is the `t_eff` of version 3 (`Roots2A.lean`).

| Lean | Definition | Paper |
|---|---|---|
| `bfun α` (`:23`) | `1 − x² + t_eff(α)` | `b(2^α) = 1 − x² + t_eff(α)` (`main.tex:107`, `:306`) |
| `vlo α` (`:26`) | `1/4 − bfun(α)^{1/α}` | `v_lo(α)` (`main.tex:312`) |
| `Lfun α` (`:29`) | `max(0, vlo α)^α` | `L(α) = v_lo(α)^α`, defined on `(1/3, α_vlo0]` (`main.tex:310-313`) |
| `Rfun α` (`:32-33`) | `3(1 − x)(1 − x²) + (1 − 3x) t_eff(α)` | `R(α)`, the right side of the equation of part (2) (`main.tex:109`, `:314`) |

- `bfun_eq` and `Rfun_eq` give `b = (10 − x − 11x²)/5` and `R = (20 − 31x − 18x² + 33x³)/5` with `x = (1/2)^α`;
  I expanded both, and the second is the paper's closed form (`main.tex:314`).
- **The equation.** `Lfun = Rfun` is the paper's equation `(1/4 − (1 − x² + t_eff)^{1/α})^α = 3(1 − x)(1 − x²) +
  (1 − 3x) t_eff` wherever `v_lo ≥ 0`, which is the case on the paper's interval `(1/3, α_vlo0)` (`main.tex:312`:
  `v_lo ∈ [0, 1/4)` there). Where `v_lo < 0`, `Lfun = 0` (for `α > 0`) rather than Lean's value of a real power of a
  negative base. So `Lfun` extends the paper's `L` by `0`, and the statements on roots in `(1/3, 1/2]` are about this
  extension. On `[1/3, 1/2]` the base of `vlo` is positive (`bfun_bounds_wide`).

### The new theorems and their hypotheses

| Lean | Statement |
|---|---|
| `alpha2` (`Alpha2.lean:260`) | `Classical.choose alpha2_exists`: a root of `Lfun = Rfun` in `(39/100, 395/1000)` |
| `alpha2_spec` (`:264`) | `39/100 < α₂* < 395/1000`, `L(α₂*) = R(α₂*)`, every root in `[39/100, 395/1000]` equals `α₂*`, and `R(a) < L(a)` for `39/100 ≤ a < α₂*` |
| `LR_anti` (`:145`) | `L − R` is strictly decreasing on `[39/100, 2/5]` |
| `Lfun_anti_wide`, `Rfun_lt_wide` (`Alpha2U.lean:74`, `:97`) | `L` is nonincreasing on `[1/3, 1/2]`; `R` is strictly increasing on `[39/100, 1/2]` |
| `alpha2_unique` (`:144`) | `1/3 < a ≤ 1/2` and `L(a) = R(a)` imply `a = α₂*` |
| `vlo_alpha2_pos` (`:161`) | `0 < v_lo(α₂*)` |
| `lim_conds` (`ThrGen.lean:57`) | `0 < α ≤ 395/1000`, `x = (1/2)^α`: `(3/2)(1 − x)^{1/α} < 1/4`; `1 < 2(1/4 − (1 − x)^{1/α}/2)^α`; `0 < w_min = 1/4 − (1 − x²)^{1/α}`; `(10 − x − 11x²)/5 < 2(w_min/2)^α`; `(30 − 2x − 32x²)/5 < 6x w_min^α` |
| `lim_L` (`:139`) | `39/100 ≤ α < α₂*`: `0 < v_lo(α)` and `R(α) < v_lo(α)^α` |
| `ContraPack α β A B t X` (`FinalGen.lean:29`) | `0 ≤ X`, `0 < A`, `0 < B + t`, `0 ≤ β − (B + t)^{1/α}`, `3X < β − A^{1/α}`, `B + t < 2((β − A^{1/α} − X)/2)^α`, and `2A + 4B + 2t < φ̄(s)` for `s = β − (B + t)^{1/α}` and `s = A^{1/α}`, with `φ̄(s) = 2s^α + 5((β − X − s)/2)^α + ((β − 3X − s)/2)^α` (`phiGen`) |
| `contraGen` (`:45`) | `0 < α ≤ 1`, a `ContraPack`, `β − (B + t)^{1/α} < v < A^{1/α}`, `β − v < w`, `0 ≤ X' ≤ X` and `2v^α + 5((w − X')/2)^α + ((w − 3X')/2)^α < 2A + 4B + 2t` give `False` |
| `finalGen` (`:196`) | the hypotheses of `final39` for `0 < α < 1` and `0 < c ≤ 1`, with a `ContraPack` and, at the given `u`, `β̄ ≤ β_R`, `A ≤ Ā`, `B ≤ B̄`, `0 ≤ B`, `t_cap ≤ t̄`, `(B̄ + t̄) u ≤ X̄` in place of `u ≤ 0.00313`, give `False` |
| `exists_pack` (`ThrGen.lean:155`) | `39/100 ≤ α < α₂*`: there is `ε > 0` with `ContraPack α (1/4 − ε) (1 − x² + ε) (1 − x² + ε) (t_eff + ε) ε` |
| `ThrAt α β̄ Ā B̄ t̄ X̄ u` (`:269`) | `u < 1/8`; `(3/2)η ≤ β_R − u` and `1 < 2(β_R − η/2)^α` with `η = (1 − ((1 − u)/2)^α)^{1/α}`, `β_R = 1/4 − 3u/4`; `β̄ ≤ β_R`; `A(u) ≤ Ā`; `B(u) ≤ B̄`; `0 ≤ B(u)`; `t_cap(u) ≤ t̄`; `(B̄ + t̄) u ≤ X̄` |
| `thrGen` (`:279`) | `39/100 ≤ α < α₂*`: there are constants, a `ContraPack` for them and `u₀ > 0` with `ThrAt` at every `0 < u ≤ u₀` |
| `coupledGen_step` (`CoupledGen.lean:25`) | the hypotheses of `coupled39_step` at any rank `r ≥ 1` with `c r^α ≤ u₀ r`, for `0 < α < 1`, `0 < c ≤ 1`, a `ContraPack` and `ThrAt` on `(0, u₀]`, give `False` |
| `coupledGen_fin` (`:138`) | the same data, `c r^α ≤ u₀ r` for every `r > R₀`, and the bound for `1 ≤ crk ≤ R₀` give `ncrk X + c r^α ≤ 2r` for every space of `Fin p × Fin q` matrices |
| `exists_R0` (`:179`) | `α < 1`, `u₀ > 0`: there is `R₀ : ℕ` with `r^α ≤ u₀ r` for every `r > R₀` |
| `thm12_2` (`:206`) | `0 < α < α₂*`: `∃ c, 0 < c ∧ c ≤ 1 ∧ ∀ (K : Type u) [Field K] [Infinite K] {p q : Type} … (X : Submodule K (Matrix p q K)), ncrk X + c (crk X)^α ≤ 2 crk X` |
| `thm12_2_anyField` (`:247`) | the same `∃ c` before `∀ (F : Type u) [Field F] … (L : Submodule F (Matrix p q F))`, with `r = crk (bc (AlgebraicClosure F) L)` |
| `thm12_2_sliceRank` (`:259`) | the same `∃ c` before `∀ (F : Type u) [Field F] {a b d : Type} … T`: `sliceRank T + c r^α ≤ 2r`, `r = genRank (AlgebraicClosure F) T` |
| `thm12_3_deltaM` (`PartitionGen.lean:18`) | `0 < α < α₂*`: `∃ c, 0 < c ∧ c ≤ 1 ∧ ∀ r ≥ 2, c r^α ≤ δ_M(r)` (`PaperIV.deltaM`) |
| `thm12_3_pr` (`:31`) | `0 < α < α₂*`: `∃ c ∈ (0, 1]` such that for every field `F : Type` and every `𝓜_d`-matrix `M` (MLNC encoding, `a b : Type`) with `CR(M) ≥ 2` and `F` infinite or `MRk_F(M) = CR(M)`: `PR_F(M) ≤ 4r − c r^α` (`d = 2`) and `PR_F(M) ≤ 2^d r − c d r^α` (`d ≥ 3`) |

### `alpha2` is the paper's `α₂*`

- The paper defines `α₂*` as the unique root of `L = R` in `(1/3, α_vlo0)`, where `α_vlo0` is the unique root of
  `b(2^α)^{1/α} = 1/4` in `(log₂(11/10), 1/2)` (`main.tex:107-109`, `:310`). `alpha2_unique` proves that `alpha2` is
  the only root of `Lfun = Rfun` in `(1/3, 1/2]`, which contains `(1/3, α_vlo0)`, and `Lfun` is the paper's `L`
  there. So the paper's `α₂*`, a root in `(1/3, α_vlo0)`, is `alpha2`.
- Conversely, `alpha2 ∈ (39/100, 395/1000)` and `v_lo(alpha2) > 0`, so `Lfun(alpha2) = v_lo(alpha2)^{alpha2}`, the
  paper's left side. `α_vlo0` is not defined in Lean, and `alpha2 < α_vlo0` is not a Lean statement; it follows from
  the paper's characterization of `α_vlo0` (finding 1).
- A floating-point bisection gives the root `0.3948863` (the paper: `0.394886`), `α_vlo0 = 0.3960486` (`0.396049`)
  and `α_{R min} = 0.3767013` (`0.376701`); `L − R` changes sign exactly once on a grid of 200,000 points of
  `(1/3, 1/2]`. I also reproduced the paper's `L(α_{R min}) ≈ 0.3338`, `R(1/3) ≈ 0.1112`, `R(α_vlo0) ≈ 0.1059`
  (`main.tex:316`) and the five limiting quantities at `2/5`: `0.20672`, `0.12171`, `0.13180`, `0.08901`, `0.00060`
  (the paper: above `0.206`, `0.121`, `0.131`, `0.089`, `0.00059`; `main.tex:318`).
- Nothing makes a claim weaker than stated: `alpha2` is pinned down by `alpha2_unique`, it exceeds `39/100`, so the
  new range `(39/100, α₂*)` is not empty, and the final theorems have no hypothesis beyond `0 < α < alpha2`.

### Comparison with Theorem 1.2 (2) (`main.tex:107-114`)

- **"has a unique root `α₂* ≈ 0.394886 > 39/100`".** Existence and `α₂* > 39/100` (`alpha2_spec`); uniqueness on
  `(1/3, 1/2]`, which contains the paper's interval (`alpha2_unique`); the enclosure `α₂* < 395/1000` in place of the
  decimal value. `α_vlo0` is not formalized.
- **"For every `0 < α < α₂*`, there exists an explicit constant `c(α) ∈ (0, 1]` such that `M(r), SR_F(T) ≤ 2r −
  c(α) r^α` for all `r ≥ 1`."** `thm12_2` and its two variants.
  - Quantifier order: `c` is chosen after `α` and before the field (in any universe `u`) and the space, so it
    depends on `α` only, uniformly over all fields and sizes; `0 < c ≤ 1`.
  - The bound holds for every `r ≥ 0`. `M(r)` is covered because the bound holds for every space over every infinite
    field, in particular over `F̄` (as for `coupled39`, `FORMALIZATION.md`, Differences, item 3); `SR_F(T)` by
    `thm12_2_sliceRank`, over every field with `r` taken over `F̄`. The index types are in `Type`, as in all earlier
    statements.
  - "Explicit": for `39/100 < α < α₂*` the Lean's constant is `c(α) = (3/4)(R₀ + 1)^{−α}` with
    `R₀ = ⌈u₀^{−1/(1−α)}⌉₊` and `u₀` obtained by continuity, so no numerical value is computed. The paper's `R₀` is
    also obtained from limits; `FORMALIZATION.md` (Differences, item 14) says this. For `α ≤ 39/100`, `c = 1/2`
    (`defect_le39`, unchanged since version 2).

### Comparison with Theorem 1.2 (3) (`main.tex:115-125`)

- **"For every `0 < α < α₂*` and every integer `r ≥ 2`, `δ_M(r) ≥ c(α) r^α`."** `thm12_3_deltaM`, with
  `c ∈ (0, 1]` chosen before `r`. It applies `thm12_2` in universe `0`, as `δ_M` (`PaperIV.deltaM`) is defined
  through `M(r)` over algebraically closed fields `K : Type` (`FORMALIZATION.md`, note 19).
- **The partition-rank bounds.** The paper states them for `3/8` and `39/100` (`pr38_any`, `pr39_any`, version 3).
  `thm12_3_pr` states them with defect `c(α) r^α` for every `0 < α < α₂*`, which goes beyond the paper's statement
  and is presented as such. The hypothesis "`F` infinite, or `F` finite with `MRk_F(M) = r`" is formalized as
  `Infinite F ∨ maxRank M = commRank M`, which contains it; `F, a, b : Type`, as in version 3.

### The intermediate statements

- The fields of `ContraPack` are the explicit forms of (11) and (12) for comparison constants, with `0 ≤ X`, `0 < A`,
  `0 < B + t` and `0 ≤ v_lo`. The paper's `v_{lo,0}` has `max(0, ·)`; requiring `v_lo ≥ 0` is stronger, but it holds
  near `ε = 0` by `lim_L`, and `FORMALIZATION.md` (Differences, item 14) says so. The paper's `v_{lo,0} < v_{hi,0}`
  is not required: if it fails, the hypotheses `v_lo < v < v_hi` of `contraGen` are already contradictory.
- `ThrAt` contains the first three conditions of (8) in the form of `tcap_bound` (the second one non-strict, as in
  version 3) and the comparison bounds at `u`.
- The statements-table rows `FORMALIZATION.md:79-89` and notes 22–27 describe all of these correctly, up to the nits
  of part (e). The docstrings of the new modules match their statements, except findings 1–2.

### Findings

1. **NIT, `PaperVIII/Alpha2U.lean:16`.** "`vlo_alpha2_pos` — `v_lo(α₂*) > 0`, so … and `α₂* < α_vlo0`." `α_vlo0` is
   not defined in Lean, and the Lean statements do not give this: `v_lo` is shown to be decreasing only on
   `[1/3, 1/2]` (`bpow_lt_wide`), and neither a zero of `v_lo` in `[1/3, 1/2]` nor the absence of one in
   `(log₂(11/10), 1/3)` is proved. With the paper's uniqueness of `α_vlo0` the conclusion holds. `FORMALIZATION.md`
   (Differences, item 16) words it correctly ("places `α₂*` below the zero of `v_lo` in that interval").
   - Fix (at the next change of the Lean sources): "…is the paper's left side; since `v_lo` is decreasing on
     `[1/3, 1/2]`, `α₂*` lies below any zero of `v_lo` there (the paper's `α_vlo0`)."
2. **NIT, `PaperVIII/FinalGen.lean:9-10` and `:28`.** Both docstrings call the conditions of `ContraPack` "the
   explicit forms of the paper's (8), (11) and (12)". None comes from (8): the conditions of (8) that the Lean uses
   are in `ThrAt` (`ThrGen.lean:269-275`) and go to `tcap_bound`; `FORMALIZATION.md:83` says "(AUX2) and (T2B)",
   i.e. (11) and (12). Also, `:13-15` lists the bounds that `finalGen` takes at `u` without `0 ≤ B` (`hB0`, `:199`).
   - Fix (at the next change of the Lean sources): "(the explicit forms of the paper's (11) and (12), with
     `v_lo ≥ 0` in place of `max(0, ·)`)", and "`0 ≤ B`" added at `:14`.

---

## (b) Proofs: PASS

I re-derived every step. `p(x) = 20 − 31x − 18x² + 33x³ = 5R` and `bracket(x, y) = 31 + 18(x + y) −
33(x² + xy + y²)`, so that `p(x) − p(y) = −(x − y)·bracket(x, y)`.

### `Alpha2.lean`

- `bfun_eq`, `Rfun_eq`: unfold, `2^{−α} = (1/2)^α` (`two_rpow_neg_eq`), `ring`; the identities
  `1 − x² + (5 − x − 6x²)/5 = (10 − x − 11x²)/5` and `3(1 − x)(1 − x²) + (1 − 3x)(5 − x − 6x²)/5 =
  (20 − 31x − 18x² + 33x³)/5` hold.
- `half_rpow_bounds`: on `[39/100, 2/5]`, `0.7578 ≤ x ≤ 0.7632` (base `1/2 < 1`, so `x` decreases in `α`).
- `bfun_bounds`: `b` decreases in `x > 0`; `b(0.7632) > 0` and `b(0.7578) ≤ 1`.
- `R_bracket_pos`: for `x, y ∈ [0.7578, 0.7632]` the bracket decreases in each variable (`18 − 33(2x + y) < 0`), so
  its minimum is `0.81025…` at `(0.7632, 0.7632)`.
- `bpow_lt`: for `39/100 ≤ α < β ≤ 2/5`, `x_β < x_α`, `b(β) − b(α) = (x_α − x_β)(1 + 11(x_α + x_β))/5 > 0`,
  `0 < b(α)`, `b(β) ≤ 1` and `1/β ≤ 1/α`; so `b(α)^{1/α} ≤ b(α)^{1/β} < b(β)^{1/β}` (`rpow_lt_rpow_base_exp`).
- `Lfun_anti`: `v_lo(β) < v_lo(α)` and `v_lo ≤ 1/4`. If `max(0, v_lo(β)) > 0`, it is at most `1`, so its `β`-th power
  is at most its `α`-th power, which is at most `max(0, v_lo(α))^α`; if it is `0`, `0^β = 0`.
- `Rfun_lt`: `R(β) − R(α) = (x_α − x_β)·bracket/5 > 0`. `LR_anti`: `L` nonincreasing and `R` strictly increasing.
- `LR_39`: `x ≥ 0.7631`, and the identity at `y = 0.7631` gives `R ≤ p(0.7631)/5 = 0.1052616… ≤ 0.1053`; `b ≤
  b(0.7631) = 0.5662724… ≤ 0.5663`, `b^{100/39} ≤ 0.5663^{100/39} ≤ 0.2328`, `v_lo ≥ 0.0172` and
  `L ≥ 0.0172^{39/100} ≥ 0.205`. So `R < L`.
- `LR_395`: `x ≤ 0.7605`, so `R ≥ p(0.7605)/5 = 0.1057667… ≥ 0.1057`; `b ≥ b(0.7605) = 0.5755074… ≥ 0.5755`,
  `b^{200/79} ≥ 0.2468`, `v_lo ≤ 0.0032` and `L ≤ 0.0032^{395/1000} ≤ 0.1035` (also when `v_lo ≤ 0`). So `L < R`.
- `LR_continuousOn`: `(1/2)^α` is continuous, `1/α` is continuous on the interval, `b^{1/α}` is continuous where the
  exponent is positive (no sign condition on the base), then `max(0, ·)`, the power `α > 0`, and `R` as a polynomial
  in `x` (via `Set.EqOn` with the closed forms).
- `alpha2_exists`: the intermediate value theorem for a decreasing function (`intermediate_value_Icc'`) on
  `[39/100, 395/1000]`; the endpoints are excluded by `LR_39` and `LR_395`.
- `alpha2_spec`: uniqueness and `L > R` on `[39/100, α₂*)` from `LR_anti`, applied with `α₂* < 395/1000 ≤ 2/5`.

### `Alpha2U.lean`

- `half_rpow_wide`: `0.7071 ≤ x ≤ 0.7938` on `[1/3, 1/2]`; `half_rpow_hi` adds `x ≤ 0.7632` for `α ≥ 39/100`.
- `bfun_bounds_wide`, `bpow_lt_wide`, `Lfun_anti_wide`: as in `Alpha2.lean` with `x ∈ [0.7071, 0.7938]`
  (`b(0.7938) > 0`, `b(0.7071) = 0.7586… ≤ 1`).
- `R_bracket_wide`, `Rfun_lt_wide`: on `[0.7071, 0.7632]²` the bracket still decreases in each variable
  (`18 − 99 · 0.7071 < 0`), minimum `0.81025…`.
- `Rfun_le_fifth`: on `[1/3, 39/100]`, `x ∈ [0.7631, 0.7938]`; `p'' = 198x − 36 > 0` there, so `p` lies below its
  chord, and `p(0.7631) = 0.526308…`, `p(0.7938) = 0.556272…` are at most `1`. I also checked a certificate of the
  form that `nlinarith` uses: `1 − p(x) = 33x(x − a)(b − x) + λ(x − a)(b − x) + ℓ(x)` with `a = 0.7631`,
  `b = 0.7938`, `λ = 33(a + b) − 18 = 33.3777 > 0` and `ℓ` linear with `ℓ(a) = 0.47369…`, `ℓ(b) = 0.44372…`.
- `alpha2_unique`: for `a < 39/100`, `L(a) ≥ L(39/100) ≥ 0.205 > 1/5 ≥ R(a)` (`Lfun_anti_wide`, `L39_ge`,
  `Rfun_le_fifth`); for `39/100 ≤ a ≤ 395/1000`, `alpha2_spec`; for `a > 395/1000`,
  `L(a) ≤ L(395/1000) < R(395/1000) < R(a)`.
- `vlo_alpha2_pos`: `x ≤ 0.7632` at `α₂* > 39/100`, so `R(α₂*) ≥ p(0.7632)/5 = 0.105245… > 0`; if `v_lo ≤ 0`, then
  `L = 0 < R`, contradicting `L = R`.

### `ThrGen.lean`

- `exists_delta`: the eventual inequality between the limits of two continuous functions at `0`, then the ball form of
  the neighbourhood.
- `half_rpow_ge_7604`: `x ≥ 0.7604` for `α ≤ 395/1000` (`2^{−0.395} = 0.7604893…`).
- `lim_conds`, for `0 < α ≤ 395/1000` (`x ≥ 0.7604`, `x < 1`, `1/α ≥ 200/79`):
  - `η_∞ = (1 − x)^{1/α} ≤ (1 − x)^{200/79} ≤ 0.2396^{200/79} ≤ 0.03` (a base in `(0, 1]` has the smaller power at the
    larger exponent); `1 − x² ≤ 0.4218` and `W = (1 − x²)^{1/α} ≤ 0.4218^{200/79} ≤ 0.1125`.
  - (L1) `(3/2)η_∞ ≤ 0.045 < 1/4`; (L4) `1/4 − W ≥ 0.1375 > 0`.
  - (L2) `1/4 − η_∞/2 ∈ [0.235, 1]`, so its `α`-th power is at least its `0.395`-th power, at least
    `0.235^{0.395} ≥ 0.55`, and `2 · 0.55 > 1`.
  - (L5) `(1/4 − W)/2 ≥ 0.06875`, its power is at least `0.347`, and `b ≤ b(0.7604) = 0.575862… ≤ 0.5759 < 0.694`.
  - (L6) `(1/4 − W)^α ≥ 0.1375^{0.395} ≥ 0.4566`; `(30 − 2x − 32x²)/5` decreases in `x > 0` and is at most
    `1.995307…` at `0.7604`, while `6x(1/4 − W)^α ≥ 6 · 0.7604 · 0.4566 = 2.083191…`.

  These hold uniformly on `(0, 395/1000]`, which contains `[39/100, α₂*)`.
- `Rfun_pos`: `R ≥ 0.105245… > 0` on `[39/100, 2/5]`. `lim_L`: by `alpha2_spec`, `R < L` on `[39/100, α₂*)`; if
  `v_lo ≤ 0`, then `L = 0 < R`; so `v_lo > 0` and `L = v_lo^α > R`.
- `exists_pack`. The fields of the `ContraPack` at `ε = 0`, with `t = t_eff` and `b = 1 − x² + t_eff`:

  | Field | At `ε = 0` | From |
  |---|---|---|
  | `0 ≤ X`, `0 < A`, `0 < B + t` | `0 ≤ ε`, `0 < 1 − x² + ε`, `0 < b + 2ε` | `ε > 0`, `x < 1`, `b > 0` (for every `ε > 0`) |
  | `0 ≤ v_lo` | `1/4 − b^{1/α} = v_lo(α) > 0` | `lim_L` |
  | `3X < w_lo` | `0 < 1/4 − (1 − x²)^{1/α} = w_min` | (L4) |
  | `B + t < 2((w_lo − X)/2)^α` | `b < 2(w_min/2)^α` | (L5) |
  | `2A + 4B + 2t < φ̄(v_lo)` | `φ̄(v_lo) − RHS = 2(v_lo^α − R) > 0` | `lim_L` |
  | `2A + 4B + 2t < φ̄(v_hi)` | `φ̄(v_hi) − RHS = 6x w_min^α − (30 − 2x − 32x²)/5 > 0` | (L6) |

  At `ε = 0`, `(b^{1/α}/2)^α = b·x` (`half_mul_rpow`, `Real.rpow_mul` with `b > 0`), so `φ̄(v_lo) = 2v_lo^α + 6xb`,
  and `6(1 − x²) + 2t_eff − 6xb = 2R` identically (I expanded it); likewise `φ̄(v_hi) = 2(1 − x²) + 6x w_min^α` and
  `4(1 − x²) + 2t_eff = (30 − 2x − 32x²)/5`. These are the paper's identities at `u₀ = 0` (`main.tex:372-376`). The
  five non-trivial conditions are strict inequalities between functions of `ε` that are continuous on `ℝ` (powers
  with exponents `α, 1/α ≥ 0`), so `exists_delta` gives `δ₁, …, δ₅`, and `ε = min δᵢ/2` satisfies all of them.
- `thrGen`. With `ε` fixed: `A(0) = B(0) = 1 − (1/4)^α = 1 − x² < 1 − x² + ε` (`quarter_rpow`),
  `t_cap(0) = (4 + (1 − x) − 5x² − x²)/5 = t_eff < t_eff + ε`, and the second and third conditions of (8) at `u = 0`
  are (L1) and (L2); all five are continuous in `u`, which gives `δ₁, …, δ₅`. With `δ = min δᵢ` and
  `u₀ = min(δ/2, 1/9, 4ε/3, ε/(B̄ + t̄))`, every `0 < u ≤ u₀` has `|u| < δᵢ`, `u < 1/8`, `β̄ = 1/4 − ε ≤ (1 − 3u)/4`
  (as `u ≤ 4ε/3`), `0 ≤ B(u)` (as `(1 − 3u)/4 ∈ [0, 1]`) and `(B̄ + t̄) u ≤ ε = X̄` (as `B̄ + t̄ > 0`). The choice of
  `u₀` is right.

### `FinalGen.lean`

- `contraGen`: `v_lo < v < v_hi < β − 3X` (field `hw`), and `v_lo ≥ 0`, so both endpoints lie in `[0, β − 3X]`. There
  `φ̄` is concave: `2s^α`, and `((c − s)/2)^α` on `(−∞, c]` for `c = β − X` and `c = β − 3X`
  (`concaveOn_rpow_half_sub`, `0 < α ≤ 1`). A concave function on an interval is at least the minimum of its endpoint
  values, so `φ̄(v) > 2A + 4B + 2t`. Since `β − v < w` and `X' ≤ X`, `0 ≤ β − X − v ≤ w − X'` and
  `0 ≤ β − 3X − v ≤ w − 3X'`, so `φ̄(v)` is at most the left side of the hypothesis: a contradiction.
- `finGen_pre`: display (10) gives `5T < 5 t_cap W ≤ 5 t̄ W`; display (6) gives `g(v₁) ≤ 2v₁ − q₁ < AW − T ≤ ĀW`, so
  `(v₁/r)^α < Ā` and `v₁/r < Ā^{1/α}` (`lt_rpow_one_div`); display (7) gives `(u₁/r)^α < B̄ + t̄` in the same way.
- `finGen_bounds`: `fin39_bounds` with its numerical inputs (`X ≤ 0.0018`, `w > 0.14`, `0.069^{39/100} ≥ 0.352`)
  replaced by the hypotheses `3X < w` and `B + t < 2((w − X)/2)^α`.
- `finalGen`: display (5) gives `v + w > β_R ≥ β̄`, so `v > v_lo` and `w > w_lo > 3X̄ ≥ 3X`; `2u₁ − p₁ < X r < u₁`
  gives `1 ≤ u₁ < p₁`; the auxiliary inequality at `w` follows from that of the pack, since `w − X ≥ w_lo − X̄`; the
  data of Proposition 2.2, `chain4` and the lifted inequality then give `2v^α + 5((w − X)/2)^α + ((w − 3X)/2)^α <
  2A + 4B + 2t ≤ 2Ā + 4B̄ + 2t̄`, which `contraGen` refutes.

### `finalGen` and `coupledGen_step` against version 3

I compared the two pairs line by line, with the exponent `39/100` of version 3 written `α`.
- **`finalGen` and `final39`** differ only in: the hypotheses (the pack and the bounds at `u`, in place of
  `u ≤ 0.00313` and `thr39`); `v + w > β̄`, computed in `finalGen` (in `fin39_pre` before); `3X < w` and the auxiliary
  inequality, derived from the pack (in place of `X ≤ 0.0018`, `w > 0.14` and `0.069^{39/100} ≥ 0.352`); `0 < α` and
  `α < 1` passed to `F_mono`, `g_ge` and `chain4` (in place of `norm_num`); and `contraGen` in place of `contra39`.
  The data of Proposition 2.2, the induction hypothesis, the lifted inequality, the chain and the division by `W` are
  unchanged.
- **`coupledGen_step` and `coupled39_step`** differ only in: the hypotheses (`α`, the pack, `ThrAt` on `(0, u₀]`,
  `1 ≤ r` and `c r^α ≤ u₀ r`, in place of `4096 < r` and `c ≤ 1/2`); `0 < u ≤ u₀` from `u = c r^α / r` (in place of
  `u_le_39`); the bounds at `u` from `ThrAt` (in place of `thr39`); `c ≤ 1` passed to `F_mono`; and `finalGen` in
  place of `final39`. The condition `u < 1/6` of `step_gen2` comes from `u < 1/8` in `ThrAt`.
- **`coupledGen_fin`** is `coupled39_fin` with the base range `R₀` and the step condition `c r^α ≤ u₀ r`.

### `CoupledGen.lean`, the rest, and `PartitionGen.lean`

- `exists_R0`: `r > R₀ ≥ u₀^{−1/(1−α)}` gives `r^{1−α} ≥ 1/u₀`, so `r^α/u₀ ≤ r^α r^{1−α} = r`.
- `thm12_2`: for `α ≤ 39/100`, `defect_le39` with `c = 1/2`. Otherwise `39/100 < α < α₂* < 395/1000 < 1`: `thrGen`,
  `exists_R0`, `c = (3/4)/(R₀ + 1)^α ∈ (0, 3/4]`, `c r^α ≤ r^α ≤ u₀ r` for `r > R₀`; for `1 ≤ crk Y ≤ R₀`,
  `c (crk Y)^α ≤ c (R₀ + 1)^α = 3/4 ≤ (3/4)(crk Y)^{1/3}`, so `cubeRoot_bound` gives the base range; then
  `coupledGen_fin` and `realizes_mat` for arbitrary index types.
- `thm12_2_anyField`: `K = AlgebraicClosure F` (same universe) and `ncrk L ≤ ncrk L_{F̄}` (`ncrk_le_ncrk_bc`).
  `thm12_2_sliceRank`: `genRank_eq_crk` and `sliceRank_le_ncrk`.
- `thm12_3_deltaM`: `thm12_2` in universe `0`; `mmax_le_of_bound` asks for the bound over algebraically closed
  `K : Type`, which are infinite; `deltaM_ge_of_bound` with `α ≤ 1`. `thm12_3_pr`: `pr_any_of`.

### The numerical bounds, checked with exact fractions

Each power with a rational exponent is reduced in the Lean to integer powers (`le_rpow_natdiv`, `rpow_natdiv_le` and
their wrappers); the ratio is left side over right side of the reduced inequality.

| Bound | Lean check | Exact comparison | Ratio |
|---|---|---|---|
| `2^{−2/5} ≥ 0.7578` | `le_rpow_natdiv` | `0.7578⁵ ≤ (1/2)²` | `0.999616` |
| `2^{−39/100} ≤ 0.7632` | `rpow39_le` | `(1/2)³⁹ ≤ 0.7632¹⁰⁰` | `0.990818` |
| `2^{−39/100} ≥ 0.7631` | `le_rpow39` | `0.7631¹⁰⁰ ≤ (1/2)³⁹` | `0.996128` |
| `0.5663^{100/39} ≤ 0.2328` | `rpow10039_le` | `0.5663¹⁰⁰ ≤ 0.2328³⁹` | `0.982472` |
| `0.0172^{39/100} ≥ 0.205` | `le_rpow39` | `0.205¹⁰⁰ ≤ 0.0172³⁹` | `0.976735` |
| `2^{−395/1000} ≤ 0.7605` | `rpow395_le` | `(1/2)⁷⁹ ≤ 0.7605²⁰⁰` | `0.997210` |
| `0.5755^{200/79} ≥ 0.2468` | `le_rpow200_79` | `0.2468⁷⁹ ≤ 0.5755²⁰⁰` | `0.968728` |
| `0.0032^{395/1000} ≤ 0.1035` | `rpow395_le` | `0.0032⁷⁹ ≤ 0.1035²⁰⁰` | `0.829427` |
| `2^{−1/2} ≥ 0.7071` | `le_rpow_natdiv` | `0.7071² ≤ 1/2` | `0.999981` |
| `2^{−1/3} ≤ 0.7938` | `rpow_natdiv_le` | `1/2 ≤ 0.7938³` | `0.999624` |
| `2^{−395/1000} ≥ 0.7604` | `le_rpow395` | `0.7604²⁰⁰ ≤ (1/2)⁷⁹` | `0.976768` |
| `0.2396^{200/79} ≤ 0.03` | `rpow200_79_le` | `0.2396²⁰⁰ ≤ 0.03⁷⁹` | `0.000160` |
| `0.4218^{200/79} ≤ 0.1125` | `rpow200_79_le` | `0.4218²⁰⁰ ≤ 0.1125⁷⁹` | `0.955577` |
| `0.235^{395/1000} ≥ 0.55` | `le_rpow395` | `0.55²⁰⁰ ≤ 0.235⁷⁹` | `0.005730` |
| `0.06875^{395/1000} ≥ 0.347` | `le_rpow395` | `0.347²⁰⁰ ≤ 0.06875⁷⁹` | `0.834356` |
| `0.1375^{395/1000} ≥ 0.4566` | `le_rpow395` | `0.4566²⁰⁰ ≤ 0.1375⁷⁹` | `0.957786` |

- All sixteen hold. The polynomial bounds hold in exact arithmetic as well: `p(0.7631)/5 = 0.1052616… ≤ 0.1053`,
  `b(0.7631) = 0.5662724… ≤ 0.5663`, `p(0.7605)/5 = 0.1057667… ≥ 0.1057`, `b(0.7605) = 0.5755074… ≥ 0.5755`,
  `p(0.7632)/5 = 0.105245… > 0`, `bracket(0.7632, 0.7632) = 0.81025… > 0`, `p ≤ 0.556272… ≤ 1` on
  `[0.7631, 0.7938]`, `1 − 0.7604² = 0.42179184 ≤ 0.4218`, `b(0.7604) = 0.575862… ≤ 0.5759` and
  `1.995307… < 2.083191…`; the remaining steps (`0.1053 < 0.205`, `0.1035 < 0.1057`, `1/5 < 0.205`,
  `(3/2) · 0.03 < 1/4`, `2 · 0.55 > 1`, `0.5759 < 2 · 0.347`) are immediate. 52 comparisons in all, no failure.
- The tightest are `2^{−2/5} = 0.7578582… ≥ 0.7578`, `b(0.7605) = 0.5755074… ≥ 0.5755` and `0.7071² ≤ 1/2`.
- In floating point, `L(39/100) = 0.206185`, `R(39/100) = 0.105257`, `L(395/1000) = 0.101483` and
  `R(395/1000) = 0.105769`, inside the bounds used.

### Vacuity and hygiene

- `ContraPack` is inhabited (`exists_pack`), `ThrAt` holds on `(0, u₀]` (`thrGen`), and `(39/100, α₂*)` is not
  empty. The hypotheses of `contraGen`, `finalGen` and `coupledGen_step` describe a minimal counterexample, which is
  why they are contradictory; `coupledGen_fin` discharges them by strong induction, and the final theorems keep only
  `0 < α < α₂*`. None of the theorems is true for a trivial reason: for `crk X = 0` the bound says `ncrk X = 0`, and
  for `crk X ≥ 1` it is a genuine defect.
- No `sorry`, `admit`, `axiom`, `native_decide` or `set_option` in `PaperIII/`, `PaperVIII/` and `AxiomsCheck/`
  (`grep`, and a scan with comments removed); the `decide` calls are kernel `decide`, in unchanged modules. In the
  modules of the Paper VII record, only the linter option of `MLNC/TightSup.lean:14`.

### Findings

None.

---

## (c) Unchanged parts: PASS with nits

- **Tree.** The version-4 tree has 177 files (176 `.lean` files and `DEPS.txt`), version 3 has 171. By byte
  comparison, 168 files are identical, the six new modules are added, and three files changed:
  `AxiomsCheck/PaperVIIIAxioms.lean`, `DEPS.txt` and `PaperVIII/Main.lean`. No file is removed, and there is no
  symbolic link or hidden file. Since the version-3 tree equals the `lean/` tree of the shipped version-3 tarball,
  the 168 files are those released with version 3; in particular the 38 `PaperIII` modules,
  `AxiomsCheck/PaperIIIAxioms.lean` and the 104 modules of the Paper VII record are still the included ones.
- **`Main.lean`.** Nine lines (`:63-71`) are inserted at the end of the module docstring (`/-!` at `:5`, `-/` now at
  `:72`); lines 1–62 are unchanged. With comments and docstrings removed, the code is still the four tokens `module`,
  `public import PaperVIII.CubeRoot`. The new paragraph is accurate: it names the modules, the statements of
  `alpha2_spec`, `alpha2_unique`, `vlo_alpha2_pos`, `thm12_2` and its variants, `thm12_3_deltaM`, `thm12_3_pr`,
  and the route (`thrGen`, `contraGen`, `finalGen`), and claims nothing about `α_vlo0` (but see (e) 4).
- **The axiom check.** Three imports (`:10-12`: `CoupledGen`, `Alpha2U`, `PartitionGen`) and 20 lines
  `#print axioms` (`:86-105`) are added; the other 82 lines are unchanged; 92 declarations in all.
- **`DEPS.txt`.** The axiom-check entry (`:49`) gains the same three modules, and six entries are new (`:171-176`).
  All 176 entries equal the `import` and `public import` lines of their files, in order; there is no cycle, and the
  only external imports are Mathlib's.

### Findings

1. **NIT (carried over), `PaperVIII/Roots2A.lean:5`, `:14-15`, and `PaperVIII/Main.lean:30`, `:35`, `:59-62`.** The
   resolution of the audit of version 3 left its three docstring nits ((a) 1, (c) 1, (c) 2) "for the next source
   change". This version changes the Lean sources, including the docstring of `Main.lean`, but applies none of them:
   `Roots2A.lean` is byte-identical and lines 1–62 of `Main.lean` are unchanged. `FORMALIZATION.md` still states
   what these docstrings omit.
   - Fix: apply the two `Main.lean` fixes now (they need a new clean build), or record in the resolution of this
     audit that the three stay deferred (keeping the version-3 files byte-identical is a reason for `Roots2A.lean`).

---

## (d) Build: PASS

- **Files.** 356: `RESULTS.txt`, 176 compiler outputs, 176 timing files, `DEPS.txt`, `SOURCES.sha256` and the
  internal checksum list of the build.
- **Modules and exit codes.** `RESULTS.txt` has its start line, 176 module lines and its end line. The names are
  exactly the 176 modules of the tree, each once, all with `rc=0`. Every timing file ends with "Exit status: 0" and
  records `nice -n 19 lean -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false --threads=1 -o
  build/<module>.olean -i build/<module>.ilean <module>.lean`, with the toolchain `v4.35.0` and one output directory
  for the whole run.
- **Order.** No module started before every module it imports (by `DEPS.txt`) had finished. The new modules took
  31.1 s (`FinalGen`), 21.2 s (`Alpha2`), 10.8 s (`Alpha2U`), 36.6 s (`ThrGen`), 31.6 s (`CoupledGen`) and 4.1 s
  (`PartitionGen`), then 4.2 s for the Paper VIII axiom check. The build took 17 min 8 s and started about two
  minutes after the last change of a source file.
- **Outputs.** 174 outputs are empty; only the two axiom-check outputs are not. So there is no warning or other
  compiler message.
- **Axiom lines.**
  - Paper VIII: 92 lines, with the names in the order of the `#print axioms` lines, each
    `[propext, Classical.choice, Quot.sound]`. The first 72 are byte-identical to those of version 3; the 20 new ones
    are those of the new declarations.
  - Paper III: 161 lines, byte-identical to version 3: 156 with the three axioms and five with `propext` and
    `Quot.sound` only (`H12_strictMono`, `le_H12`, `H12_add_three_le`, `r0seq_le`, `defect_ge_of_threshold`).
  - All 253 lines are within `propext`, `Classical.choice` and `Quot.sound`.
- **Sources.** `SOURCES.sha256` has 177 entries and equals the hashes of the current version-4 tree (and a snapshot
  of the tree that I took before the logs appeared). The internal checksum list of the build lists the same 177
  files with the same hashes, besides 11 entries for the build's own tools (identical to those of the version-3
  build). So the tree that was built is the audited tree.
- **`DEPS.txt`.** The copy in the logs is byte-identical to that of the sources.
- **Sanitization.** Run in memory on the 354 log files that would be shipped, the sanitization of the packaging tool
  leaves none of the internal strings it checks for.

### Findings

None. Observation: as before, the logs do not record the commit of the prebuilt Mathlib.

---

## (e) Documents: PASS with nits

### What I checked

- **Counts.** `PaperVIII/`: 32 modules (`FORMALIZATION.md:29`; the release description, lines 17 and 172). The axiom
  check: 92 declarations, "the 16 of version 1, all named in `PaperVIII/Main.lean`, and the 76 added in versions 2–4,
  all named in the statements table" (`FORMALIZATION.md:31-32`; the release description, lines 24–25, with the 161 of
  Paper III). Compared by name: the first 16 printed names all occur in `Main.lean`, and the other 76 all occur, in
  backquotes, in the table. The build: 176 modules = 38 + 32 + 104 + 2 (`FORMALIZATION.md:440`). The filled line
  counts are consistent: `6,674 = 5,236 + 1,429 + 9` (the six new modules and the new lines of `Main.lean`) and
  `38,473 = 37,012 + 1,429 + 9 + 23` (with the new lines of the axiom check).
- **The new rows** (`FORMALIZATION.md:79-89`) state the theorems as in part (a), with the right inputs: "none" for
  `thm12_2` and its variants, `alpha2_spec`, `alpha2_unique`, `vlo_alpha2_pos`, the monotonicity lemmas, `lim_conds`,
  `lim_L`, `exists_pack`, `thrGen`, `exists_R0`, `thm12_3_deltaM` and `thm12_3_pr`, and the hypotheses of
  `contraGen`, `finalGen`, `coupledGen_step` and `coupledGen_fin` (see findings 1–4).
- **Notes 22–27** (`FORMALIZATION.md:269-318`). The constants, identities and logic match part (b): note 22 (the
  monotonicity, `0.205 > 0.1053`, `0.1035 < 0.1057`, `R ≤ 1/5` by convexity, `L ≥ 0.205`, `v_lo(α₂*) > 0`), note 23
  (`0.7604`, `200/79`, `0.03`, `0.1125`), note 24 (the identities `2(L − R)` and `6x w_min^α − (30 − 2x − 32x²)/5`,
  `exists_delta`, `u₀`), note 25 (the argument of note 17 with the pack), note 26 (`R₀ = ⌈u₀^{−1/(1−α)}⌉₊`,
  `c(α) = (3/4)(R₀ + 1)^{−α}`, the base range from Theorem 1.1 (2)) and note 27 (but see findings 2–3).
- **Differences.** Items 10 and 11 (`:372-387`) are updated correctly. Item 14 (`:397-411`) renders the paper's route
  (`α ∈ [α_{2A}*, α₂*)`, `R₀` at `c = 1`, `c(α) = R₀^{−α}`, lowering `c`; `main.tex:363-388`) and the Lean's (the
  `ε`-constants, `u₀`, no monotonicity in `c` or `r`, `v_lo` without `max(0, ·)`, `c(α) = (3/4)(R₀ + 1)^{−α}`, no
  numerical `R₀`) correctly. Item 15 (`:412-416`) is right: the paper argues by monotonicity on `(0, 2/5]`
  (`main.tex:318`), the Lean uniformly on `(0, 395/1000]`. Item 16 (`:417-423`) is right and careful about `α_vlo0`.
- **"Not formalized"** (`:425-436`): the uniqueness and value of `α_{2A}*`, the root `α_vlo0`, the value of `α₂*`, the
  value of `α₁*` and the limit arguments of Theorems 1.1 (1) and 1.2 (1) — correct and complete for the statements of
  the paper. The version-3 item on `c(α)` for `39/100 < α < α₂*` is rightly removed. Nothing about `α_vlo0` is claimed
  as proved in any of the three documents.
- **Build** (`:438-442`): as found in part (d).
- **The release description.** "What is new in version 4" (lines 32–50) is correct, and its sentence on unchanged
  files (lines 49–50) is exact (part (c)). "What is formalized" (lines 111–114, 126–127), "Not formalized"
  (lines 157–167), "Layout" and "Build and verify" (lines 169–203) agree with the sources and the logs; the options
  now include `--threads=1`. The titles of the three documents drop "(explicit bounds)", which is now fair: the
  existence claims of Theorem 1.2 (1)–(3) are formalized, and the analytic statements that are not are listed.
- **`NOVELTY.md:14-18`** is correct. Its date line says that the searches were repeated for version 4; I made no web
  searches and cannot confirm it.
- **Wording.** After filling, the three documents contain no absolute path, no host or machine name, no build-run
  tag, no internal name of a work folder or version, none of the terms excluded by the packaging tool or by the
  public-record rules (results without hypotheses are described as having "no named input"), and no placeholder.
  The remaining matches are the Lean names of one included library of the Paper VII record and of a namespace built
  on it (`FORMALIZATION.md:18`, `:25`, `:246-247`; the release description, lines 23 and 174), and "AI agents" in the
  acknowledgement (line 209), all unchanged since version 2. No byte-order mark, carriage return, tab, control
  character or trailing whitespace.
- **Line lengths after filling.** No line other than a table row exceeds 120 characters: the longest are 119
  (`FORMALIZATION.md:284`), 115 (the release description, line 124) and 112 (`NOVELTY.md:23`); lines 21, 34 and 35
  of the release description have 107, 102 and at most 64 characters. 43 table rows of `FORMALIZATION.md` are longer
  (33 in version 3), as table rows always were.

### Findings

1. **NIT, `FORMALIZATION.md:83`, `:398`, `:404`, `:409`.** "(AUX)", "(AUX2)" and "(T2B)" are labels of the paper's
   LaTeX source. The published paper numbers these displays (8), (11) and (12), and the rest of `FORMALIZATION.md`
   (including row `:83` itself, "the first three conditions of (8)") and the Lean docstrings use the numbers. A reader
   of the paper cannot find "(AUX2)".
   - Fix: write (8), (11) and (12).
2. **NIT, `FORMALIZATION.md:82`, `:286-287`, `:292-293`, `:296`, `:413`.** "(L1), (L2), (L4)–(L6)" are labels of the
   document (and of the docstrings of `ThrGen.lean`), defined only in note 23, after the row that uses them. "(L3)"
   is never defined, so the range reads as a gap, and "(L7)" occurs only in the docstring of `lim_L`.
   - Fix: in note 23, "(the numbering of the Lean docstrings: (L3), `0 < t_eff < 1 − x²`, is not needed, see
     Differences, item 15; (L7) is `L > R`)", or renumber at the next change of the Lean sources.
3. **NIT, `FORMALIZATION.md:295-297` (note 24) and `:83`.** "the conditions of `ThrAt` that are not linear in `u`
   (the first three conditions of (8), …) are strict at `u = 0` … and continuous in `u`; the others hold for
   `u ≤ min(1/9, 4ε/3, ε/(B̄ + t̄))`". The first condition of (8), `u < 1/8`, is linear and comes from `u ≤ 1/9`; the
   condition `0 ≤ B` of `ThrAt`, which is not linear, is in neither group (it holds for `u ≤ 1/3`), and row `:83`
   omits it from its list of the conditions of `ThrAt`.
   - Fix: "(the second and third conditions of (8), …)", "the others (`u < 1/8`, `β_R ≥ β̄`, `0 ≤ B`,
     `(B̄ + t̄) u ≤ X̄`) hold for …", and "`0 ≤ B`" in the row.
4. **NIT, the release description, lines 43–44, 112–114 and 160–161** (likewise `FORMALIZATION.md:80` and
   `PaperVIII/Main.lean:65-66`). "the only root of `L = R` in `(1/3, 1/2]`": the paper's `L` is defined only on
   `(1/3, α_vlo0]`, where `v_lo ≥ 0`; on `(α_vlo0, 1/2]` the claim is about the Lean's extension
   `L = max(0, v_lo)^α`, which the release description never mentions (`FORMALIZATION.md` explains it in note 22 and
   Differences, item 16, but not in the row).
   - Fix: add once "(with `L = max(0, v_lo)^α`, the paper's `L` where `v_lo ≥ 0`)"; for `Main.lean`, at the next
     change of the Lean sources.
5. **NIT (cosmetic), `FORMALIZATION.md:268` and `:396`.** New blank lines before note 22 and before Differences,
   item 14; version 3 has none inside these lists. In CommonMark they make both lists loose, so all 27 notes and
   all 16 items are rendered as spaced paragraphs.
   - Fix: delete the two blank lines.

---

## Overall verdict: PASS with nits

| Part | Verdict |
|---|---|
| (a) Statements | PASS with nits |
| (b) Proofs | PASS |
| (c) Unchanged parts | PASS with nits |
| (d) Build | PASS |
| (e) Documents | PASS with nits |

- **Statements.** `bfun`, `vlo`, `Rfun` are the paper's `b`, `v_lo`, `R`, and `Lfun = max(0, v_lo)^α` is the paper's
  `L` wherever `v_lo ≥ 0`, so `Lfun = Rfun` is the paper's equation on its interval. `alpha2` is the only root in
  `(1/3, 1/2]`, which contains `(1/3, α_vlo0)`, so it is the paper's `α₂*`; it lies in `(39/100, 395/1000)` and has
  `v_lo(α₂*) > 0` (a bisection gives `0.3948863`). `thm12_2` and its variants state the existence claim of
  Theorem 1.2 (2) for every `0 < α < α₂*`, with `c ∈ (0, 1]` chosen before the field (any universe) and the space;
  `thm12_3_deltaM` states the first claim of part (3), and `thm12_3_pr` the partition-rank bounds for every such `α`.
  All have no named input. `α_vlo0` and the decimal value of `α₂*` are not formalized, as the documents say.
- **Proofs.** I re-derived every step. All 52 numerical comparisons hold in exact arithmetic; the continuity
  arguments (`exists_delta`, `exists_pack` at `ε = 0`, the choice of `u₀`) are right; `finalGen` and
  `coupledGen_step` are `final39` and `coupled39_step` with the general constants in place of the explicit ones; no
  vacuity.
- **Unchanged parts.** Exactly the six new modules and the three expected files differ from version 3; `Main.lean`
  changed in its docstring only, and `DEPS.txt` matches the imports.
- **Build.** All 176 modules compiled with `rc=0` and no messages; all 92 + 161 axiom lines are within `propext`,
  `Classical.choice` and `Quot.sound`; `SOURCES.sha256` and the internal checksum list match the audited tree; the
  order respects the imports.
- **Documents.** The counts, the new rows, notes 22–27, Differences, items 10, 11 and 14–16, "Not formalized", the
  release description and `NOVELTY.md` are accurate; every printed declaration is named; the wording rules hold, and
  no line other than a table row exceeds 120 characters after filling.

No BLOCKER, no MAJOR and no MINOR finding.

Optional (NIT):
- documents, no new build:
  - `FORMALIZATION.md:83`, `:398`, `:404`, `:409`: display numbers in place of LaTeX labels ((e) 1);
  - `FORMALIZATION.md:82`, `:286-296`, `:413`: the labels (L1)–(L7) ((e) 2);
  - `FORMALIZATION.md:295-297`, `:83`: the conditions of `ThrAt` in note 24 and the row ((e) 3);
  - the release description, lines 43–44, 112–114, 160–161, and `FORMALIZATION.md:80`: the extension of `L` ((e) 4);
  - `FORMALIZATION.md:268`, `:396`: two blank lines ((e) 5);
  - the resolution of this audit: the deferred docstring nits of version 3 ((c) 1);
- Lean docstrings, which would need a new clean build:
  - `PaperVIII/Alpha2U.lean:16`: `α₂* < α_vlo0` ((a) 1);
  - `PaperVIII/FinalGen.lean:9-10`, `:13-15`, `:28`: "(8)" and `0 ≤ B` ((a) 2);
  - `PaperVIII/Main.lean:65-66`: the extension of `L` ((e) 4);
  - `PaperVIII/Roots2A.lean:5`, `:14-15`, `PaperVIII/Main.lean:30`, `:35`, `:59-62`: the deferred nits of
    version 3 ((c) 1).

  None is required before publication.

---

## Final check

Scope:
- the delivery pack of version 4: `SHA256SUMS`, `paper8_lean.tar.gz`, `logs/full/`, `FORMALIZATION.md`,
  `NOVELTY.md`, `AUDIT.md` and `AUDIT_RESOLUTION.md`;
- the changes made to the Lean sources after the audit of Part 7, and the clean build of the final sources;
- the release files: the release description, `CITATION.cff`, `lakefile.toml`, `LICENSE`, `lean-toolchain` and
  their `SHA256SUMS`;
- spot checks of `thm12_2`, `alpha2_unique`, `thm12_3_deltaM` and `thm12_3_pr` against Theorem 1.2 of the paper
  (`main.tex`, lines 96–126).

Sources and method:
- Besides the pack and the release files I used the final source tree; the unsanitized logs of the final clean
  build, with the list of source hashes recorded with it and the internal checksum list of the build; a copy of the
  audited sources, whose 177 hashes I matched against the list recorded with the audited build; the source tree and
  the shipped tarball of version 3; and the documents in their pre-release form.
- I built nothing and ran no Lean or Lake. All checks are read-only: `sha256sum`, `cmp`, `diff`, GNU `tar` and
  `gzip`, and Python checks of my own, run with `python3 -I` outside the source tree:
  - a tree comparison (byte by byte), a Lean comment stripper (nested block comments, docstrings and line comments
    removed, string literals kept) and an import checker (`import` and `public import`);
  - a log checker (names, exit codes, commands and options, dependency order, outputs, axiom lines, source hashes)
    and an in-memory rerun of the log sanitization of the packaging tool;
  - name coverage, placeholder, line-length, wording and character scans of the documents and the release files.
- I unpacked the tarball, with Python's safe extraction filter, into a fresh scratch folder. There I also rebuilt it
  from a copy of the final sources with the archive recipe of the packaging tool, and regenerated the audited form
  of `FORMALIZATION.md` with the generator tool of the record, writing only to scratch.
- Line numbers below are those of the shipped files.

### 1. The delivery pack: PASS

- **`SHA256SUMS`.** 359 entries, sorted: the four documents, the tarball and the 354 files of `logs/full/`;
  together they are exactly the files of the pack other than `SHA256SUMS` itself. All 359 hashes match. There is
  no symbolic link, hidden file or extra file.
- **`paper8_lean.tar.gz`.**
  - It is deterministic: the gzip header has no file name and time 0, and the 187 members (10 directories and 177
    regular files) are sorted by name, all under `lean/`, with owner and group 0, empty owner and group names, the
    modification time 2026-12-21 00:00 UTC and the modes 0775 and 0664.
  - It unpacks to exactly the 177 files of the final source tree (176 `.lean` files and `DEPS.txt`, in the same
    nine folders), byte-identical.
  - Rebuilt from a copy of the final sources with the recipe of the packaging tool (names sorted, numeric owner and
    group 0, fixed time, `gzip -n`), the archive is byte-identical to the shipped one (SHA-256 `c3c3cde2…1556`).
- **`logs/full/`.** 354 files: `RESULTS.txt`, `DEPS.txt`, and one compiler output and one timing file for each of
  the 176 modules.
  - `RESULTS.txt` has its start line, 176 module lines and its end line. The names are exactly the 176 modules of
    the tree, each once, all with `rc=0`. Every timing file ends with exit status 0 and records
    `nice -n 19 lean -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false --threads=1 -o
    build/<module>.olean -i build/<module>.ilean <module>.lean`.
  - 174 outputs are empty. The only non-empty ones are those of `AxiomsCheck/PaperIIIAxioms.lean` and
    `AxiomsCheck/PaperVIIIAxioms.lean`, and they contain axiom lines only.
  - Axiom lines: 92 for Paper VIII, each `[propext, Classical.choice, Quot.sound]`, and 161 for Paper III, 156 with
    these three axioms and 5 with `propext` and `Quot.sound` only. Their names and order are those of the
    `#print axioms` lines of the two files. Both outputs are byte-identical to those of the audited build.
  - Order: `DEPS.txt` equals `lean/DEPS.txt`, and each of its 176 entries lists exactly the `import` and
    `public import` lines of its file that refer to the tree (no cycle; all other imports are Mathlib's). No module
    started before every module it imports had finished (at the one-second resolution of the log). The build ran
    on 2026-12-22 from 11:06:48 to 11:20:11 UTC, starting about 40 s after the last change of a source file.
  - Sanitization: applying the substitutions of the packaging tool to the unsanitized logs of the final build
    reproduces all 354 shipped files byte for byte. The shipped files contain no absolute path, no user, host or
    machine name, no internal folder name and no build-round tag; all paths are relative (`build/…`,
    `PaperVIII/…`), and the host field is the generic placeholder of the sanitization. The unsanitized timing files
    show one toolchain (Lean `v4.35.0`) and one output directory for the whole run.
- **The built tree.** The list of source hashes recorded with the final build (177 entries) equals the hashes of
  the final source tree, and so do the 177 source entries of the internal checksum list of the build; its 11
  entries for the build's own tools are identical to those of the audited build.

### 2. The changes after the audit: PASS with nits

- **Which files.** The audited sources and the final sources have the same 177 paths. 172 files are byte-identical,
  and exactly five differ: `lean/PaperVIII/Alpha2U.lean`, `FinalGen.lean`, `Main.lean`, `Roots2A.lean` and
  `ThrGen.lean`. `DEPS.txt` and both axiom-check files are unchanged.
- **Comments only.** With comments and docstrings removed, each of the five files is identical to its audited
  version, both as a token sequence and line by line with indentation kept (blank lines dropped). Every changed line
  lies in a module docstring or in a declaration docstring (`ContraPack`, `lim_conds`). The fixes add six lines
  (`Alpha2U.lean` 1, `FinalGen.lean` 1, `Main.lean` 3, `Roots2A.lean` 1), which is why the line counts of the
  release description, 6,680 and 38,479, exceed those of Part 7 (6,674 and 38,473) by six. No changed line exceeds
  120 characters.
- **The new docstrings** are accurate and implement the resolution:
  - item 1, `Alpha2U.lean:16-17`: `bpow_lt_wide` makes `b^{1/α}` strictly increasing, hence `v_lo` strictly
    decreasing, on `[1/3, 1/2]`; with `vlo_alpha2_pos`, every zero `z` of `v_lo` in `[1/3, 1/2]` has `α₂* < z`, and
    the paper's `α_vlo0 ≈ 0.396049` is such a zero;
  - item 2, `FinalGen.lean:9-10`, `:14-15`, `:28-29`: in the paper's numbering of displays, (8), (11) and (12) are
    the four auxiliary conditions, the three conditions on `v_{lo,0}` and `w_min`, and the two endpoint
    inequalities (`main.tex:332`, `:377`, `:385`). The fields `hvlo`, `hw`, `haux`, `hlo` and `hhi` of `ContraPack`
    are the explicit forms of (11) and (12) for the comparison constants, with `0 ≤ v_lo` in place of `max(0, ·)`
    (the condition `v_{lo,0} < v_{hi,0}` is not needed, as Differences, item 15, says), and `0 ≤ B` is the
    hypothesis `hB0` of `finalGen` (`:200`);
  - item 3, `Roots2A.lean:5`, `:15-16`, and `Main.lean:30-31`, `:35-37`, `:61-64`: the title speaks of roots of
    `f_{2A}(α) = 1/4`, the module docstring says that uniqueness is not proved, and the summary says "the explicit
    bound of Theorem 1.2 (1)" at both places, names `f2A_bases_pos`, states the existence claim of Theorem 1.2 (1)
    for every root with `c = 1/2`, and says that the uniqueness of the root is not proved; these are the three nits
    deferred in version 3, applied as proposed there;
  - item 5, `ThrGen.lean:56`: `lim_L` states `0 < v_lo` and `R < v_lo^α`, that is `L > R`, and the general route
    has no hypothesis of the form `0 < t_eff < 1 − x²`;
  - item 7, `Main.lean:67-68`: `L = max(0, v_lo)^α` is `Lfun`, the paper's `L` where `v_lo ≥ 0`.
- One nit concerns passages of the summary that the fixes left as they were (finding 2).

### 3. The documents in the pack: PASS with nits

- **The fixes.** Regenerated from the version-3 document by the generator tool, the audited form of
  `FORMALIZATION.md` has exactly the hash recorded during the audit, and it differs from the shipped file only by
  resolution items 4–8: rows 80, 82 and 83 (the extension of `L`, the reference to note 23, (11) and (12), `0 ≤ B`),
  note 23 (lines 288–290), note 24 (lines 296–298), Differences, item 14 (lines 398, 404 and 409), and the two
  blank lines (both numbered lists now have blank lines only next to their headings). No LaTeX label remains. The
  new grouping of note 24 is right: `u < 1/8` holds for `u ≤ 1/9`, `β_R = 1/4 − 3u/4 ≥ 1/4 − ε` for `u ≤ 4ε/3`,
  `0 ≤ B` for `u ≤ 1/3`, and `(B̄ + t̄) u ≤ ε` for `u ≤ ε/(B̄ + t̄)`, as in `thrGen` (`ThrGen.lean:338-354`).
  `NOVELTY.md` is unchanged since the audit.
- **Counts and names.** `lean/` has 38 `PaperIII` modules, 32 `PaperVIII` modules, the 104 modules of the Paper VII
  record (18, 10, 37, 21, 14 and 4) and the two axiom checks, 176 in all, as `FORMALIZATION.md:29`, `:440-441` and
  the release description (lines 17–25 and 174–177) say. Of the 92 printed declarations, the first 16 are named in
  `Main.lean` and the other 76 in the statements table, as `FORMALIZATION.md:31-32` says, and all 92 are declared in
  `PaperVIII/`. Every backquoted identifier of `FORMALIZATION.md`, `NOVELTY.md` and the release description that
  names a declaration or a module of the record exists in the sources; the only exception is the documented
  reference to a module of the Paper VII record that is not included.
- **Hygiene claims.** With comments removed, the `PaperIII`, `PaperVIII` and axiom-check sources contain no `sorry`,
  `admit`, `axiom`, `native_decide` or `set_option`, and the included modules of the Paper VII record contain no
  `sorry`, `axiom` or `native_decide` and only the linter option of `MLNC/TightSup.lean:14`, as both
  `FORMALIZATION.md` and the release description say.
- **`AUDIT.md`.** It consists of the header and seven parts: Parts 1–6 are byte-identical to the body of the
  `AUDIT.md` of version 3, and Part 7 is the audit of version 4, verbatim (parts (a)–(e) and the overall verdict).
  The header lists the seven parts and describes the shipped logs correctly: `logs/full/` is the sanitized log set
  of the clean build of the final sources, which differ from the audited sources in comments and docstrings only
  (part 2 above), and neither the internal checksum list of the build nor the list of source hashes is in the pack.
  `AUDIT_RESOLUTION.md` has the same structure, with the resolution of Part 7 verbatim; its statements (eight nits,
  all applied; comments and docstrings only; a rebuild of 176 modules with `rc=0` and axiom outputs byte-identical
  to those of the audited build) are right.
- **Wording.** None of the terms excluded from the public record occurs in the four documents: there is no absolute
  path, host or machine name, build-round tag or internal name of a work folder or version, and results without
  hypotheses are described as having "no named input". The remaining matches are the Lean names of an included
  library of the Paper VII record and of a namespace built on it, the name of the preprint server and the
  acknowledgement, all unchanged since version 2, and, in Part 2 of `AUDIT.md`, the names of the template
  placeholders and of the input files of the packaging tool, shipped so since version 2. No document has a
  byte-order mark, a carriage return, a tab, a control character or trailing whitespace.
- **Line lengths.** Outside tables, `FORMALIZATION.md` has at most 119 characters (43 table rows are longer, as
  before) and `NOVELTY.md` 112; `AUDIT.md` and `AUDIT_RESOLUTION.md` have the 23 long lines of version 3 (finding 3)
  and no other.

### 4. The release files: PASS with nits (finding 1 is MINOR)

- **`SHA256SUMS`** lists the five other files of the release folder, and all five hashes match.
- **The release description.**
  - Placeholders: compared with its template, only lines 17, 21, 27, 34 and 35 differ, and no placeholder remains.
    The DOIs are `10.5281/zenodo.25510861` (version 1), `10.5281/zenodo.25518595` (version 2) and
    `10.5281/zenodo.25522257` (version 3) on lines 34–35, and `10.5281/zenodo.25508796` (the Paper VII Lean record)
    on line 21. The line counts, 6,680 for `lean/PaperVIII/*.lean` (line 17) and 38,479 for all 176
    `lean/*/*.lean` (line 27), equal the newline counts of the shipped sources (every file ends with a newline).
  - Changes since the audit: the template without the three edits of resolution item 7 has exactly the hash
    recorded during the audit, so these edits (in lines 43–45, 114–115 and 162–163) are its only changes.
  - The counts (32; 38; 104 = 18 + 10 + 37 + 21 + 14 + 4; 92; 161), the options of the recorded build (with
    `--threads=1`), the toolchain, the Mathlib commit and the DOIs of the paper and of version 6 of the Paper III
    record agree with the sources, the logs, `FORMALIZATION.md` and `CITATION.cff`.
  - Lines 50–51 are no longer exact (finding 1).
- **Version metadata.**
  - `CITATION.cff`: version `"4"`, release date 2026-12-22, a title that, like those of the documents, no longer
    has "(explicit bounds)", and references to the paper (`10.5281/zenodo.25503975`), to version 6 of the Paper III
    record (`10.5281/zenodo.25500860`) and to the Paper VII Lean record (`10.5281/zenodo.25508796`). It differs
    from version 3 only in its title and version.
  - `lakefile.toml`: version `0.4.0`; nine libraries (`PaperIII`, `PaperVIII`, the six libraries of the Paper VII
    record and `AxiomsCheck`, with the first eight as default targets); Mathlib at
    `56a005855ea17e0b0958f73ec801ae140b0a1679`; the options `autoImplicit = false`, `relaxedAutoImplicit = false`
    and `Elab.async = false`. It differs from version 3 only in its version.
  - `LICENSE` (the Apache-2.0 text) and `lean-toolchain` (`leanprover/lean4:v4.35.0`) are byte-identical to those
    of version 3.
- **Wording and widths.** The release files follow the wording rules; the only matches are the file name of the
  release description in `SHA256SUMS`, the Lean library names in `lakefile.toml` and the acknowledgement, as in
  version 3. The release description has at most 116 characters per line, `lakefile.toml` 111 and `LICENSE` 77;
  `CITATION.cff`, which is exempt, has two longer lines (4 and 21), as before.

### 5. Statement sanity: PASS

- **Definitions** (`lean/PaperVIII/Alpha2.lean:23-33`, with `teff` at `Roots2A.lean:29`): `bfun`, `vlo` and `Rfun`
  are the paper's `b(2^α) = 1 − x² + t_eff`, `v_lo` and `R` (`main.tex:97`, `:107-109`, `:306-314`), and
  `Lfun = max(0, vlo)^α` is the paper's `L` where `v_lo ≥ 0`.
- **`alpha2_unique`** (`Alpha2U.lean:145`): `1/3 < a ≤ 1/2` and `Lfun a = Rfun a` imply `a = alpha2`. With
  `alpha2_spec` (`Alpha2.lean:264`: a root with `39/100 < α₂* < 395/1000`) and `vlo_alpha2_pos`, this is what the
  release description (lines 43–45 and 113–115) and `FORMALIZATION.md` (row 80) say. Since `(1/3, α_vlo0)` lies in
  `(1/3, 1/2]` and `Lfun` is the paper's `L` there, `alpha2` is the paper's unique root `α₂*`. In floating point the
  root is `0.3948863` (the paper: `0.394886`), `α_vlo0 = 0.3960486`, and `L − R` changes sign once on a grid of
  100,000 points of `(1/3, 1/2]`.
- **`thm12_2`** (`CoupledGen.lean:206`): for `0 < α < alpha2` there is `c` with `0 < c ≤ 1` such that for every
  infinite field `K : Type u`, all finite index types `p q : Type` and every `X : Submodule K (Matrix p q K)`,
  `ncrk X + c (crk X)^α ≤ 2 crk X`. The constant is chosen before the field and the space, like the paper's
  `c(α) ∈ (0, 1]` (`main.tex:111`), and the bound holds for every `r ≥ 0`, hence for `M(r)` through the bound over
  `F̄`. `thm12_2_anyField` (`:247`) and `thm12_2_sliceRank` (`:259`) keep this order of quantifiers, with `r` taken
  over the algebraic closure. This is what the release description (lines 37–38 and 112–113) and
  `FORMALIZATION.md` (row 79) say.
- **`thm12_3_deltaM`** (`PartitionGen.lean:18`): there is `c ∈ (0, 1]`, chosen before `r`, with
  `c r^α ≤ PaperIV.deltaM r` for every `r ≥ 2`; `PaperIV.deltaM` (`lean/PaperIV/Thm13PR.lean:46`) is the paper's
  `δ_M` (`main.tex:115-119`). This is the first claim of part (3), as the release description (lines 46 and 127)
  and row 88 say.
- **`thm12_3_pr`** (`:31`): there is `c ∈ (0, 1]` such that for every field `F : Type` and every `𝓜_d`-matrix `M`
  in the encoding of the MLNC modules (`a b : Type`) with `CR(M) ≥ 2` and `Infinite F ∨ MRk_F(M) = CR(M)`,
  `PR_F(M) ≤ 4r − c r^α` (`d = 2`) and `PR_F(M) ≤ 2^d r − c d r^α` (`d ≥ 3`). The hypothesis contains the paper's
  ("`F` infinite, or finite with `MRk_F(M) = r`"). The paper states these bounds for `3/8` and `39/100`
  (`main.tex:119-124`); the general form is presented as going beyond it, in row 89 and in the release description
  (lines 46–47 and 127–128).

### Findings

1. **MINOR, the release description, lines 50–51.** "All other source files of version 3 are unchanged except
   `PaperVIII/Main.lean` (docstring), `AxiomsCheck/PaperVIIIAxioms.lean` and `DEPS.txt` (…)." Resolution item 3
   changed the title and the module docstring of `PaperVIII/Roots2A.lean`, a file of version 3. Comparing the
   `lean/` tree of the version-3 tarball with that of `paper8_lean.tar.gz`: 167 files are identical, the six new
   modules are added, and four files changed, `AxiomsCheck/PaperVIIIAxioms.lean`, `DEPS.txt`,
   `PaperVIII/Main.lean` and `PaperVIII/Roots2A.lean` (the last two in docstrings only, by the comment stripper).
   The sentence was exact for the audited sources (Part 7, (c)), and the resolution did not update it; a reader who
   checks it finds a change that it does not mention.
   - Fix (before publication; the release description and the release `SHA256SUMS` only, with no new build and no
     change to the pack): "…unchanged except `PaperVIII/Main.lean` and `PaperVIII/Roots2A.lean` (docstrings),
     `AxiomsCheck/PaperVIIIAxioms.lean` and `DEPS.txt` (…)".
2. **NIT, `lean/PaperVIII/Main.lean:43`, `:49`, `:52`.** After resolution item 3 the summary calls `coupled38` "the
   explicit bound of Theorem 1.2 (1)" (`:30`, `:35`), but the parallel passages on parts (2)–(3) stay unqualified:
   "Theorem 1.2 (2)–(3) are in the modules `Coupled39.lean`, `Partition.lean`, `Partition39.lean` and
   `PartitionInf.lean`" (`:43`), "**Theorem 1.2 (2)** (`coupled39`)" (`:49`) and "**Theorem 1.2 (3)**" with the
   bounds for `3/8` and `39/100` (`:52`), while `:66` places "Theorem 1.2 (2)–(3) for every exponent below `α₂*`"
   in the new modules. This is the pattern of nit (c) 2 of Part 6 (version 3). `FORMALIZATION.md` (rows 65–66 and
   75–76) and the release description (lines 116 and 123) give these statements in their explicit form. The
   passages are as in the audited sources.
   - Fix (at the next change of the Lean sources, since it needs a new clean build): "The explicit bounds of
     Theorem 1.2 (2)–(3)" at `:43`, "**The explicit bound of Theorem 1.2 (2)**" at `:49`, and "**Theorem 1.2 (3)**
     for the exponents `3/8` and `39/100`" at `:52`.
3. **NIT (carried over), line lengths in `AUDIT.md` and `AUDIT_RESOLUTION.md`.** 22 lines of `AUDIT.md` outside
   tables have 122 to 343 characters: `:1084`, `:1420`, `:1585`, `:1705` and `:1955` (Part 2); `:2362`, `:2421`,
   `:2570`, `:2593`, `:2616`, `:2631`, `:2670`, `:2671`, `:2694` and `:2832` (Part 3); `:3455`, `:3490`, `:3494`,
   `:3508`, `:3515`, `:3541` and `:3546` (Part 4). `AUDIT_RESOLUTION.md:51` has 206 (Part 1). They are
   byte-identical to lines of version 3, shipped so since versions 1–3 and kept by decision after Part 5; the
   header and Part 7 have none.
   - Fix: none required; optionally re-wrap them when composing.

Observations (no finding):
- When this section is added, `AUDIT.md` (and `AUDIT_RESOLUTION.md`, if a response is added) must be composed again
  and the pack's `SHA256SUMS` regenerated; the reference of the header to "the final check of Part 7" anticipates
  this section. The fix of finding 1 changes only the release description and the release `SHA256SUMS`. The tarball
  and the logs are not affected.
- Resolution item 7 says that the release description gives the extension of `L` in its three places. Lines 43 and
  114–115 give "`L = max(0, v_lo)^α` (the paper's `L` where `v_lo ≥ 0`)", and lines 162–163 give
  `L = max(0, v_lo)^α` alone, which suffices after the first two.
- `NOVELTY.md:3` says that the searches were repeated for version 4. I made no web searches and cannot confirm it.
- As noted since Part 6, the logs do not record the commit of the prebuilt Mathlib.
- The modes of the tar members come from the umask of the packaging run (0664 and 0775 here, as before); my
  reproduction of the tarball used the same.
- `CITATION.cff` gives the release date 2026-12-22, which is right if version 4 is published on that date.

### Verdict

The pack is complete and consistent. The tarball holds exactly the final sources and is deterministic and
reproducible. The final sources differ from the audited ones in exactly five Lean files, in comments and docstrings
only, and the new docstrings implement the resolution accurately. The shipped logs are those of the clean build of
the final sources, changed only by the sanitizing substitutions: all 176 modules have `rc=0`, the only outputs are
those of the two axiom checks, and all 92 + 161 axiom lines are within `propext`, `Classical.choice` and
`Quot.sound`. The documents carry the fixes of the resolution and agree with the sources, and the release files are
filled in correctly. The four main statements state what the release description and `FORMALIZATION.md` say. There
is no BLOCKER and no MAJOR finding. Finding 1 (MINOR) is one sentence of the release description, to be corrected
before publication without a new build; the two NITs are not required before publication.

Final check verdict: PASS with nits


---

# Part 8: version 5

# Audit of version 5: Paper VIII, the uniqueness of `α_{2A}*`, the root `α_vlo0`, and the claims on `L` and `R`

Scope:
- the two new modules of `PaperVIII/`:
  - `Roots2B.lean` (141 lines): `apow_eq`, `apow_lt`, `logb_1110_pos`, `logb_1110_lt_65`, `two_rpow_neg_lt_1011`,
    `half_rpow_ge_7071`, `bpow_lt_full`, `f2A_lt_of_lt`, `f2A_root_unique`, the definition `alpha2A`,
    `alpha2A_spec`, `thm12_1_final`;
  - `Alpha2V.lean` (165): `vlo_lt`, `logb_1110_lt_third`, `vlo_third_pos`, `vlo_half_neg`, `vlo_continuousOn`,
    `alphaVlo0_exists`, the definition `alphaVlo0`, `alphaVlo0_spec`, `alpha2_lt_alphaVlo0`, `Lfun_lt_of_lt`,
    `LR_gt_of_lt`;

  together with what they use from modules unchanged since version 4: `teff`, `f2A`, `two_rpow_neg_eq`, `f2A_eq`,
  `logb_65_pos`, `logb_65_lt_38`, `f2A_root`, `thm12_1` (`Roots2A.lean`); `bfun`, `vlo`, `Lfun`, `Rfun`, `bfun_eq`,
  `vlo_le`, `alpha2`, `alpha2_spec` (`Alpha2.lean`); `bfun_bounds_wide`, `Lfun_anti_wide`, `Rfun_le_fifth`,
  `L39_ge`, `vlo_alpha2_pos` (`Alpha2U.lean`); `rpow_lt_rpow_base_exp` (`Roots1.lean`); `le_rpow_natdiv`,
  `rpow_natdiv_le` (`Thr38.lean`);
- the other source changes (`PaperVIII/Main.lean`, `AxiomsCheck/PaperVIIIAxioms.lean`, `DEPS.txt`), and the
  byte identity of every other file with version 4;
- the clean build of the version-5 sources (to be shipped as `logs/full/`);
- `FORMALIZATION.md`, `NOVELTY.md` and the release description in their pre-release form: the passages new in
  version 5, the counts, the name coverage, the public wording and the line lengths after filling.

Sources and method:
- Paper VIII, `main.tex`, read as text: Theorem 1.2 (lines 96–126; part (1) at 99–106, the definition of
  `α_vlo0` at 107, the root `α₂*` at 111), and the root analysis at the start of the proof of Theorem 1.2
  (302–316): `a(y)` and `b(y)` at 303–307; the monotonicity of the two terms of `f_{2A}`, the root `α_{2A}*` and
  `f_{2A} < 1/4` on `(log₂(6/5), α_{2A}*)` at 308; the root `α_vlo0` at 310; `v_lo`, `L` and `R` at 311–315; the
  monotonicity of `L` and `L > R` at 316.
- Version 4: its source tree, which equals the `lean/` tree of the shipped version-4 tarball (177 files, compared
  in memory); its `FORMALIZATION.md` and `NOVELTY.md`, which equal the shipped ones; its audit, the resolution of
  that audit, and its final check.
- The documents in their pre-release form. `FORMALIZATION.md` and `NOVELTY.md` are copied verbatim by the
  packaging tool; in the release description the placeholders are filled in within their lines. I filled them in
  memory, in the format of version 4:
  - `6,993` lines for the 34 `PaperVIII` modules and `38,808` for all 178 `.lean` files (newline count and
    Python's line split agree, and every file ends with a newline). Version 4 shipped `6,680` and `38,479`; the
    differences, 313 = 141 + 165 + 7 and 329 = 313 + 16, are the two new modules and the lines inserted in
    `Main.lean` and in the axiom check.
  - The DOIs of versions 1–4 as given (`10.5281/zenodo.25510861`, `…25518595`, `…25522257`, `…25525402`), and the
    DOI of the Paper VII Lean record as "Zenodo `10.5281/zenodo.25508796`", as in version 4 (the bare DOI gives the
    same line-length result).

  Line numbers below are those of the shipped files.
- I built nothing and ran no Lean or Lake. All checks are read-only: `diff`, `cmp`, `grep`, and Python checks of my
  own, run with `python3 -I` outside the source tree:
  - exact rational arithmetic (`fractions`) for every numerical bound of the new modules and for the version-4
    bounds they rely on (22 checks), and exact polynomial identities, with their slack, for every `nlinarith` step
    of the new modules;
  - a floating-point bisection for `α_{2A}*`, `α_vlo0` and `α₂*`, and grid checks of the monotonicity statements
    and of `L > R`;
  - a tree comparison by hash (also against the shipped version-4 tarball), a comment stripper, an import checker
    and a name-clash check;
  - a log checker (names, exit codes, commands and options, dependency order, outputs, axiom lines, source hashes)
    and an in-memory run of the log sanitization of the packaging tool;
  - name coverage, placeholder filling, line-length, wording and blank-line scans of the documents.
- I re-derived every step of the new proofs by hand. That the Lean steps compile I take from the clean build,
  which I checked (part (d)). The logs were complete when I started.

---

## (a) Statements: PASS with nits

### The definitions

- `teff α = (5 − x − 6x²)/5` and `f2A α = (1 − x² − teff α)^{1/α} + (1 − x² + teff α)^{1/α}` with `x = 2^{−α}`
  (`Roots2A.lean:29`, `:32-33`) are the paper's `t_eff` and `f_{2A}` (`main.tex:97`, `:101`). `bfun = 1 − x² + teff`
  and `vlo = 1/4 − bfun^{1/α}` (`Alpha2.lean:23`, `:26`) are the paper's `b(2^α)` and `v_lo` (`main.tex:306`,
  `:312`), so `vlo α = 0` is exactly the paper's equation `(1 − x² + t_eff(α))^{1/α} = 1/4` (`main.tex:107`).
  `Lfun = max(0, vlo)^α` (`Alpha2.lean:29`) is the paper's `L = v_lo^α` (`main.tex:313`) wherever `v_lo ≥ 0`, in
  particular on `(1/3, α_vlo0]`, and `Rfun` is the paper's `R` (`main.tex:314`). All are unchanged since version 4.
- New: `alpha2A := Classical.choose f2A_root` (`Roots2B.lean:118`), where `f2A_root` (version 3) gives a root of
  `f2A = 1/4` in `(3/8, 39/100)`; and `alphaVlo0 := Classical.choose alphaVlo0_exists` (`Alpha2V.lean:101`), where
  `alphaVlo0_exists` gives a zero of `vlo` in `(1/3, 1/2)`. Both existentials are proved.

### The new theorems against the paper

| Lean | Statement | Paper (`main.tex`) |
|---|---|---|
| `f2A_lt_of_lt` | `log₂(6/5) < α < β ≤ 1/2 → f2A α < f2A β` | `:308`: both terms of `f_{2A}` strictly increase on `(log₂(11/10), 1/2]`; here on `(log₂(6/5), 1/2]` |
| `f2A_root_unique` | two roots of `f2A = 1/4` in `(log₂(6/5), 1/2)` are equal | the uniqueness at `:103`, `:308` |
| `alpha2A_spec` | `3/8 < alpha2A < 39/100`, `f2A alpha2A = 1/4`, every root in `(log₂(6/5), 1/2)` equals `alpha2A`, and `f2A a < 1/4` for `log₂(6/5) < a < alpha2A` | `:103` ("a unique root `α_{2A}* ≈ 0.384359 > 3/8`"), `:308` (the root in `(log₂(6/5), 1/2)`, and `f_{2A} < 1/4` on `(log₂(6/5), α_{2A}*)`) |
| `thm12_1_final` | over an infinite field, `0 < α < alpha2A → ncrk X + (1/2) (crk X)^α ≤ 2 crk X` | the existence claim at `:103`, with `c(α) = 1/2`, for `ncrk` over an infinite field |
| `vlo_lt` | `log₂(11/10) < α < β ≤ 1/2 → vlo β < vlo α` | `:310`: `b(2^α)^{1/α}` strictly increases on `(log₂(11/10), 1/2]` |
| `alphaVlo0_spec` | `1/3 < alphaVlo0 < 1/2`, `vlo alphaVlo0 = 0`, and every zero of `vlo` in `(log₂(11/10), 1/2)` equals `alphaVlo0` | the definition of `α_vlo0` at `:107`, and `:310` |
| `alpha2_lt_alphaVlo0` | `alpha2 < alphaVlo0` | `α₂*` is defined as a root in `(1/3, α_vlo0)` (`:107-111`, `:316`) |
| `Lfun_lt_of_lt` | `1/3 < α < β ≤ alphaVlo0 → Lfun β < Lfun α` | `:316`: "`L(α)` is strictly decreasing on `(1/3, α_vlo0]`" |
| `LR_gt_of_lt` | `1/3 < α < alpha2 → Rfun α < Lfun α` | `:316`: "`L(α) > R(α)` holds throughout `(1/3, α₂*)`" |

- **`alpha2A` is the paper's `α_{2A}*`.** The paper's root is the unique root in `(log₂(6/5), 1/2)`
  (`main.tex:308`; in the statement, `:99-103`, the interval opens the sentence that contains the equation).
  `alpha2A` is a root, it lies in `(3/8, 39/100)`, which is inside that interval (`logb_65_lt_38`:
  `log₂(6/5) ≈ 0.2630 < 3/8`), and it is the only root there. The paper's "`> 3/8`" is the first clause of
  `alpha2A_spec`; the value `0.384359` is not formalized, as the documents say.
- **`alphaVlo0` is the paper's `α_vlo0`.** It is a zero of `vlo` in `(1/3, 1/2)`, inside `(log₂(11/10), 1/2)`
  (`logb_1110_lt_third`: `log₂(11/10) ≈ 0.1375 < 1/3`), and it is the only one there; `vlo a = 0` is the paper's
  equation (above). The value `0.396049` is not formalized, as the documents say.
- **Intervals.** The uniqueness statements use the paper's open intervals `(log₂(6/5), 1/2)` and
  `(log₂(11/10), 1/2)`, written `Real.logb 2 (6 / 5)` and `Real.logb 2 (11 / 10)`; the monotonicity statements use
  the half-open intervals ending at `1/2`. The first term of `f_{2A}` is treated on `(0, 2]` (`apow_eq`, `apow_lt`;
  the paper's `y ∈ (1, 4)`), the second on the paper's `(log₂(11/10), 1/2]` (`bpow_lt_full`, `vlo_lt`).
  `f2A_lt_of_lt` is stated on `(log₂(6/5), 1/2]`, a part of the interval on which the paper's two monotonicity
  claims give it; that part is all the root claim needs, and `FORMALIZATION.md` (Differences, item 13) says what is
  proved.
- **`α₂*`.** With `alpha2_unique` (version 4: the only root of `L = R` in `(1/3, 1/2]`), `alpha2_lt_alphaVlo0` now
  gives the paper's definition of `α₂*` in the paper's own terms: `alpha2` is the unique root in `(1/3, α_vlo0)`,
  where `v_lo > 0` (by `vlo_lt` and `vlo alphaVlo0 = 0`), so that `Lfun` is the paper's `L` there.
- **Hypotheses and vacuity.** No theorem takes an input beyond its own statement, so "none" in the inputs column of
  `FORMALIZATION.md` is right. The new files have no section variables; `thm12_1_final` declares
  `{K : Type*} [Field K] [Infinite K]` and `{p q : Type}` as `thm12_1` does. Every hypothesis set is satisfiable
  (`alpha2A > 3/8 > 0`, `alphaVlo0 > 1/3`, `alpha2 > 39/100 > 1/3`), and the universal clauses of the two `_spec`
  theorems range over nonempty intervals that contain the root itself.
- **What the documents claim.** Rows 90–92 of `FORMALIZATION.md`, the new paragraph of `Main.lean` (`:76-81`) and the
  version-5 passages of the release description and of `NOVELTY.md` state what these theorems prove, apart from
  findings 1 and 2. The existence claim of Theorem 1.2 (1) for `α_{2A}*` over every field and for slice rank follows
  in one step from `thm12_1_anyField` and `thm12_1_sliceRank` (version 3, stated for every root in
  `(log₂(6/5), 1/2)`) with `alpha2A_spec`, but `thm12_1_final` itself is the infinite-field form only.
- Observation: by `alpha2_spec` and `alpha2_lt_alphaVlo0`, `α_vlo0 > α₂* > 39/100`, so the Lean in fact locates
  `α_vlo0` in `(39/100, 1/2)`; the documents give `(1/3, 1/2)`, which is correct.

### Findings

1. **NIT, `PaperVIII/Roots2B.lean:16-17`; `FORMALIZATION.md:90` (row) and `:417`; the release description,
   lines 39–40.** `thm12_1_final` is called "the existence claim of Theorem 1.2 (1) for `0 < α < α_{2A}*`" (at
   `:417`, "Theorem 1.2 (1) is stated … for `α_{2A}*`") without the qualifier of its own docstring
   (`Roots2B.lean:133`, "over an infinite field"). The paper's claim is for `M(r)` and `SR_F(T)` over every field;
   `thm12_1_final` gives `ncrk X` over an infinite field.
   - Fix: in the documents, "over an infinite field (`thm12_1_final`); over every field and for slice rank it
     follows from `thm12_1_anyField` and `thm12_1_sliceRank` with `alpha2A_spec`"; in `Roots2B.lean:17`, add "over
     an infinite field" with the next change of the Lean sources (for example together with (c) 1).
2. **NIT, the release description, lines 38–39.** "and `f_{2A}(α) < 1/4` below it": the Lean (`alpha2A_spec`,
   last clause) proves this for `log₂(6/5) < α < α_{2A}*` only, as the paper states it (`main.tex:308`) and as
   `FORMALIZATION.md:90` has it. Below `log₂(6/5)` nothing is proved, and for `α ≤ 0` the Lean's `f2A` is not
   below `1/4` (`f2A 0 = 2`, since `1/0 = 0`).
   - Fix: "and `f_{2A}(α) < 1/4` for `log₂(6/5) < α < α_{2A}*`".

---

## (b) Proofs: PASS

### `Roots2B.lean`

- **`apow_eq`** (`:25-39`). With `x = (1/2)^α` and `y = 2^α`, `xy = 1` (`mul_rpow`), so
  `x(1 + x)/5 − x²(y + 1)/5 = x(1 − xy)/5 = 0`; `x² = (1/4)^α` and `((1/4)^α)^{1/α} = (1/4)^{α · (1/α)} = 1/4`
  (`rpow_mul` with base `1/4 ≥ 0`, and `α ≠ 0`); `mul_rpow` splits the power of the product of the two nonnegative
  factors. Hence `(x(1 + x)/5)^{1/α} = ((y + 1)/5)^{1/α}/4`. Exponentiating the paper's
  `log a(y)/log y = −2 + log((y + 1)/5)/log y` (`main.tex:308`) gives the same identity.
- **`apow_lt`** (`:42-50`). For `0 < α < β ≤ 2`: `2^α < 2^β ≤ 2^2 = 4`, so `0 < (2^α + 1)/5 < (2^β + 1)/5 ≤ 1`,
  and `0 < 1/β ≤ 1/α`. `rpow_lt_rpow_base_exp` (`Roots1.lean:33-38`) gives `b₁^p ≤ b₁^q < b₂^q` from `b₁ ≤ 1`,
  `q ≤ p`, then `b₁ < b₂`, `q > 0`; its proof is the two Mathlib monotonicity lemmas for real powers.
- **`logb_1110_pos`, `logb_1110_lt_65`, `two_rpow_neg_lt_1011`, `half_rpow_ge_7071`** (`:53-78`). `11/10 > 1` and
  `11/10 < 6/5`; `2^{log₂(11/10)} = 11/10 < 2^α` for `α > log₂(11/10)`, so `x = (2^α)⁻¹ < (11/10)⁻¹ = 10/11`;
  `x ≥ 2^{−1/2} ≥ 0.7071` for `α ≤ 1/2`, from `0.7071² ≤ 1/2` (`le_rpow_natdiv`).
- **`bpow_lt_full`** (`:81-95`), the bounds `0 < b ≤ 1` on `(log₂(11/10), 1/2]`. With `b(x) = (10 − x − 11x²)/5`
  and `x_α = (1/2)^α > x_β = (1/2)^β`:
  - `5 b(x_α) = (10 − 11x_α)(1 + x_α) > 0` from `x_α < 10/11` (the hint is this product);
  - `5(b(x_β) − b(x_α)) = (x_α − x_β)(11(x_α + x_β) + 1) > 0` (the hint);
  - `5(1 − b(x_β)) = 11(x_β − c)(x_β + c) + (x_β − c) + (11c² + c − 5)` with `c = 0.7071` and
    `11c² + c − 5 = 1.20699451 > 0`, so `b(x_β) ≤ 1` from `x_β ≥ c` (the hint is `(x_β − c)(x_β + c) ≥ 0`).

  Then `rpow_lt_rpow_base_exp` with the exponents `1/α ≥ 1/β > 0`. Since `b` increases with `α`, both bounds hold
  on the whole interval.
- **`f2A_lt_of_lt`** (`:98-105`). `log₂(6/5) > 0` gives `α > 0`; `β ≤ 1/2 ≤ 2` for `apow_lt`;
  `log₂(11/10) < log₂(6/5) < α` for `bpow_lt_full`. After `f2A_eq`, `apow_eq` and `bfun_eq` (backwards),
  `f2A = A/4 + B` with `A` and `B` both strictly increasing.
- **`f2A_root_unique`, `alpha2A_spec`, `thm12_1_final`** (`:108-139`). Trichotomy and `f2A_lt_of_lt`, using that the
  larger root is below `1/2`. In `alpha2A_spec`, `alpha2A > 3/8 > log₂(6/5)` and `alpha2A < 39/100 < 1/2`, and the
  last clause is `f2A a < f2A alpha2A = 1/4`. `thm12_1_final` applies `thm12_1` with `α₂A = alpha2A`.

### `Alpha2V.lean`

- **`vlo_lt`** (`:22-24`): `bpow_lt_full`.
- **`logb_1110_lt_third`** (`:27-33`): `log₂(11/10) < 1/3` iff `11/10 < 2^{1/3}`, and `2^{1/3} ≥ 6/5` from
  `(6/5)³ = 1.728 ≤ 2`.
- **`vlo_third_pos`** (`:36-51`). `x = 2^{−1/3} ≥ 0.7937` from `0.7937³ = 0.499999005953 ≤ 1/2`.
  `5(0.4554 − b(x)) = (x − c)(11x + 11c + 1) + 0.00025659` with `c = 0.7937`, so `b(1/3) ≤ 0.4554`; `b(1/3) ≥ 0`
  (`bfun_bounds_wide`); the exponent `1/(1/3)` is rewritten to the natural number `3`, and
  `0.4554³ = 0.094445023464 < 1/4`. (True values: `b(1/3) ≈ 0.45535`, `v_lo(1/3) ≈ 0.1556`.)
- **`vlo_half_neg`** (`:54-68`). `x = 2^{−1/2} ≤ 0.7072` from `1/2 ≤ 0.7072² = 0.50013184`.
  `5(b(x) − 3/4) = (d − x)(11x + 11d + 1) + 0.04134976` with `d = 0.7072`, so `b(1/2) ≥ 3/4`; the exponent is `2`,
  and `B² − 1/4 = (B − 3/4)² + (3/2)(B − 3/4) + 5/16 > 0` for `B ≥ 3/4`. (The paper's value is
  `b(√2)² = (83 − 18√2)/100 ≈ 0.5754`.)
- **`vlo_continuousOn`, `alphaVlo0_exists`** (`:71-98`). `bfun` agrees with a polynomial in `(1/2)^α`, which is
  continuous; `α ↦ 1/α` is continuous on `[1/3, 1/2]`, and the power is continuous since its exponent is positive.
  `intermediate_value_Icc'` (the decreasing form) on `[1/3, 1/2]`, with `vlo(1/2) < 0 < vlo(1/3)`, gives a zero in
  `[1/3, 1/2]`, and the strict signs exclude both endpoints.
- **`alphaVlo0_spec`** (`:105-117`). As for `α_{2A}*`, with `vlo_lt` on `(log₂(11/10), 1/2]` and
  `alphaVlo0 < 1/2`.
- **`alpha2_lt_alphaVlo0`** (`:120-129`). If `alphaVlo0 < alpha2` (`< 395/1000 ≤ 1/2`), then
  `vlo alpha2 < vlo alphaVlo0 = 0`; if they are equal, `vlo alpha2 = 0`. Both contradict `vlo_alpha2_pos`
  (version 4).
- **`Lfun_lt_of_lt`** (`:132-153`). For `1/3 < α < β ≤ alphaVlo0`: `vlo β < vlo α`; `vlo β ≥ 0` (by `vlo_lt` up to
  `alphaVlo0`, or `vlo alphaVlo0 = 0`); `vlo β ≤ 1/4 ≤ 1` (`vlo_le`, with `b(β) ≥ 0` from `bfun_bounds_wide`, as
  `β < 1/2`). If `vlo β > 0`, then `vlo β^β ≤ vlo β^α < vlo α^α` (a base in `(0, 1]` with `α ≤ β`, then a larger
  base with `α > 0`); if `vlo β = 0`, then `0^β = 0 < vlo α^α`. Strict in both cases.
- **`LR_gt_of_lt`** (`:156-163`). For `α < 39/100`: `R(α) ≤ 1/5` (`Rfun_le_fifth`),
  `L(α) ≥ L(39/100) ≥ 0.205` (`Lfun_anti_wide`, `L39_ge`), and `1/5 < 0.205`. For `39/100 ≤ α < α₂*`: the last
  clause of `alpha2_spec`.

### The numerical bounds, checked with exact fractions

| Bound | Exact value | Used in |
|---|---|---|
| `0.7071² ≤ 1/2` | `0.49999041` | `half_rpow_ge_7071` |
| `11 · 0.7071² + 0.7071 − 5 > 0` | `1.20699451` | `bpow_lt_full` (`b ≤ 1`) |
| `(11/10)⁻¹ = 10/11`, `11/10 > 1`, `11/10 < 6/5`, `2² = 4` | exact | `two_rpow_neg_lt_1011`, `logb_1110_pos`, `logb_1110_lt_65`, `apow_lt` |
| `(10 − 11x)(1 + x) = 10 − x − 11x²` | identity | `bpow_lt_full` (`b > 0`) |
| `(6/5)³ ≤ 2` | `1.728` | `logb_1110_lt_third` |
| `0.7937³ ≤ 1/2` | `0.499999005953` | `vlo_third_pos` |
| `b(0.7937) ≤ 0.4554` | `0.455348682` | `vlo_third_pos` |
| `0.4554³ < 1/4`, and `≤ 0.0945` as in the docstring and note 29 | `0.094445023464` | `vlo_third_pos` |
| `1/2 ≤ 0.7072²` | `0.50013184` | `vlo_half_neg` |
| `b(0.7072) ≥ 3/4` | `0.758269952` | `vlo_half_neg` |
| `(3/4)² = 9/16 > 1/4` | exact | `vlo_half_neg` |
| `1/5 < 0.205`; `39/100, 395/1000 < 1/2`; `1/3 < 1/2` | exact | `LR_gt_of_lt`, `alpha2_lt_alphaVlo0`, `alphaVlo0_exists` |
| version 4: `0.7938³ ≥ 1/2`; `b(0.7938) > 0`; `b(0.7071) ≤ 1`; `1.29⁸ ≤ 2³`; `6/5 < 1.29` | `0.500188017672`; `0.454979432`; exact | `bfun_bounds_wide`, `logb_65_lt_38` |

All 22 checks pass, and the slack of every `nlinarith` certificate above is positive.

### Cross-checks and hygiene

- Floating point: `α_{2A}* = 0.384359`, `α_vlo0 = 0.396049`, `α₂* = 0.394886`, `f_{2A}(log₂(6/5)) = 0.0221` and
  `f_{2A}(1/2) = 0.6337`, as in the paper. On grids of 20,000 points, `f_{2A}` increases on `(log₂(6/5), 1/2]`,
  `b^{1/α}` increases and `0 < b ≤ 1` on `(log₂(11/10), 1/2]`, `L` decreases on `(1/3, α_vlo0]`, and `L > R` on
  `(1/3, α₂*)`.
- The new files contain no `sorry`, `admit`, `axiom`, `native_decide` or `set_option`, and none of `unsafe`,
  `implemented_by`, `extern`, `opaque`, `macro`, `elab`, `syntax`, `notation`, `instance`, `attribute`, `#eval` or
  `#exit`. Each of the 23 new names is declared once in the tree. `Roots2B.lean` opens `PaperIII`; of the two
  names declared in both `PaperIII` and `PaperVIII`, neither occurs in it.

### Findings

None.

---

## (c) Unchanged parts: PASS with nits (finding 1 is MINOR)

- **Tree.** The version-5 tree has 179 files (178 `.lean` files and `DEPS.txt`), version 4 has 177. By hash
  comparison, 174 files are identical, the two new modules are added, and three files changed:
  `AxiomsCheck/PaperVIIIAxioms.lean`, `DEPS.txt` and `PaperVIII/Main.lean`. No file is removed, and there is no
  symbolic link, hidden file or file with more than one link. Since the version-4 tree equals the `lean/` tree of
  the shipped version-4 tarball, the 174 files are those released with version 4; in particular the 38 `PaperIII`
  modules, `AxiomsCheck/PaperIIIAxioms.lean` and the 104 included modules of the Paper VII record are unchanged.
- **`Main.lean`.** Seven lines (`:75-81`, a blank line and one paragraph) are inserted at the end of the module
  docstring (`/-!` at `:5`, `-/` now at `:82`); lines 1–74 are unchanged. With comments and docstrings removed, the
  code of both versions is the four tokens `module`, `public import PaperVIII.CubeRoot`. The new paragraph is
  accurate, but see finding 1.
- **The axiom check.** Two imports (`:13-14`: `Roots2B`, `Alpha2V`) and 14 lines `#print axioms` (`:108-121`) are
  added; the other 104 lines are unchanged; 106 declarations in all, with no duplicate.
- **`DEPS.txt`.** The axiom-check entry (`:49`) gains `Roots2B` and `Alpha2V`, and two entries are new (`:177-178`:
  `Roots2B` on `Alpha2U`, `Alpha2V` on `Roots2B`). All 178 entries equal the `import` and `public import` lines of
  their files, in order, and there is no cycle.

### Findings

1. **MINOR, `PaperVIII/Main.lean:64`.** The paragraph on `Roots1.lean` and `Roots2A.lean` (`:58-64`), unchanged
   since version 4, still ends "The uniqueness of the root is not proved.", while the new paragraph (`:76-78`) says
   that `f_{2A}(α) = 1/4` has a unique root `α_{2A}*` (`alpha2A_spec`). The summary of the record now contradicts
   itself about what is proved. (`Roots2A.lean:15-16`, "Uniqueness is not proved; the bound does not need it.", is
   true of that module, which stays byte-identical; `FORMALIZATION.md` and the release description describe the
   record correctly.)
   - Fix: replace the sentence by "Its uniqueness is proved in `Roots2B.lean` (below)." This changes a docstring
     only, but it needs a clean build of the final sources, as in the resolution of version 4.
2. **NIT (carried over), `PaperVIII/Main.lean:43`, `:49`, `:52`.** The final check of version 4 (its finding 2)
   asked for "The explicit bounds of Theorem 1.2 (2)–(3)" at `:43`, "**The explicit bound of Theorem 1.2 (2)**" at
   `:49` and "**Theorem 1.2 (3)** for the exponents `3/8` and `39/100`" at `:52`, and its resolution left this "for
   the next change of the Lean sources". This version changes the Lean sources, including the docstring of
   `Main.lean`, but these three lines are unchanged.
   - Fix: apply it together with finding 1, or record in the resolution of this audit that it stays deferred.

---

## (d) Build: PASS

- `RESULTS.txt` has a start line, 178 module lines and an end line. Every module has `rc=0`, and the module names
  are exactly the 178 `.lean` files of the tree (34 under `PaperVIII/`). No module started before all its
  dependencies in `DEPS.txt` had finished (the timestamps have a resolution of one second).
- There are 178 `.out` and 178 `.time` files, one of each per module. Every `.time` file records exit status 0, and
  all record the same options, `-DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false --threads=1`,
  with the Lean `v4.35.0` toolchain, as the release description says.
- The only non-empty outputs are those of the two axiom checks: 161 lines for `AxiomsCheck/PaperIIIAxioms.lean` and
  106 for `AxiomsCheck/PaperVIIIAxioms.lean`. Every line has the form "`'<name>' depends on axioms: [...]`", the names
  and their order equal the `#print axioms` lines of the two files, and every axiom list is within
  `[propext, Classical.choice, Quot.sound]`: all 106 `PaperVIII` declarations, the 14 new ones included, use exactly
  these three; of the `PaperIII` declarations, 156 use the three and 5 use `propext` and `Quot.sound` only.
- `SOURCES.sha256` has 179 entries, exactly the 179 files of the version-5 tree, and every hash matches; the
  `DEPS.txt` of the log equals that of the tree.
- An in-memory run of the log sanitization of the packaging tool on these logs ships 358 files (`DEPS.txt`,
  `RESULTS.txt`, 178 `.out` and 178 `.time` files), with no absolute path, host name or build tag left; the list of
  source hashes and the internal checksum list of the build are not shipped.

### Findings

None. Observation: as before, the logs do not record the commit of the prebuilt Mathlib.

---

## (e) Documents: PASS with nits

### What I checked

- **Statements table (`FORMALIZATION.md:90-92`).** The three new rows state `f2A_lt_of_lt`, `alpha2A_spec` (with
  `f2A_root_unique`), `alphaVlo0_spec` (with `vlo_lt`, `vlo_third_pos`, `vlo_half_neg`), `alpha2_lt_alphaVlo0`,
  `Lfun_lt_of_lt` and `LR_gt_of_lt` correctly, with the right modules and "none" as inputs; for `thm12_1_final` see
  (a) 1.
- **Notes 28–29 (`:324-338`).** They match the proofs of part (b): the identity `x(1 + x)/5 = x²(y + 1)/5`, the
  comparison of bases and exponents, `x < 10/11` and `x ≥ 0.7071` for `0 < b ≤ 1`, the bounds at `1/3` and `1/2`
  (`0.4554`, `0.0945`, `3/4`, `9/16`), the intermediate value theorem on `[1/3, 1/2]`, `α₂* < α_vlo0` from
  `v_lo(α₂*) > 0`, `0 ≤ v_lo ≤ 1/4` on `(1/3, α_vlo0]`, and the split of `L > R` at `39/100`.
- **Differences, items 13 and 16 (`:412-418`, `:439-445`).** Accurate: the paper's derivative argument against the
  Lean's direct comparison, the uniqueness of `α_{2A}*` in version 5, `α_vlo0` formalized and located in
  `(1/3, 1/2)` in place of its value, and `α₂* < α_vlo0`; but see (a) 1 and finding 3.
- **Not formalized (`:447-457`).** The three numerical values, each with what the Lean proves in its place. The other
  claims of `main.tex:302-316` are proved, or replaced by the arguments that Differences, items 13, 15 and 16,
  describe, or are numerical evaluations that the notes replace by explicit bounds; the paper's
  `v_lo ∈ [0, 1/4)` (`main.tex:312`) appears as `0 ≤ v_lo ≤ 1/4`, which is all that `Lfun_lt_of_lt` uses. Nothing
  else is missing.
- **Counts.** 34 `PaperVIII` modules (`:29`; the release description, lines 17 and 195), 106 declarations, the 16 of
  version 1 and the 90 of versions 2–5 (`:31-32`; the release description, line 24), 178 modules = 38 + 34 + 104 + 2
  (`:461`), and 161 `PaperIII` declarations: all agree with the tree and the log. The placeholder values are `6,993`
  and `38,808`.
- **Name coverage.** The first 16 printed declarations are all named in `Main.lean`, and the other 90 are all named in
  the statements table, so every printed declaration is named in one of them.
- **The release description.** The version-5 section (lines 32–48), the renamed section "What version 4 added" with
  its reworded last sentence (lines 50–68; by comparison of the version-3 and version-4 trees, the version-4 change
  set is as stated), the new bullets of "What is formalized" (lines 151–157), "Not formalized" (lines 182–184), the
  module count of the layout (line 195) and "versions 1–5" (line 203) are accurate, apart from (a) 1, (a) 2 and
  finding 1. The hygiene statements (lines 27–30, and `FORMALIZATION.md:33-36`) are true of the tree: no `sorry`,
  `admit`, `axiom`, `native_decide` or `set_option` occurs in `PaperIII` and `PaperVIII`, and in the included modules
  of the Paper VII record only `set_option linter.unusedSectionVars false` (`MLNC/TightSup.lean:14`).
- **`NOVELTY.md`.** The new bullet (lines 16–17) describes the new results correctly. I could not check the repeated
  searches (line 3), since this audit uses no web searches.
- **Wording.** The new text says "with no named input", uses only repo-relative names, and contains no internal
  name, absolute path, host name, build tag or term excluded by the wording rules of the record.
- **Line lengths and characters.** After filling, every non-table line of `NOVELTY.md` has at most 120 characters,
  and so does every non-table line of the other two documents except the two of finding 1. There is no trailing
  whitespace, tab or invisible character in the three documents.

### Findings

1. **NIT, `FORMALIZATION.md:325` and the release description, line 34.** Two non-table lines exceed 120 characters
   after filling: `:325` (note 28) has 121, and line 34 of the release description has 122 once the DOIs of
   versions 1–3 are filled in.
   - Fix: end `:325` after "(`apow_eq`)." and start the next line with "From `α`" (112 and 114 characters,
     re-wrapping the rest of note 28). In the release description, break after the second DOI: "Versions 1–4 of
     this record are Zenodo `DOI_P8V1`, `DOI_P8V2`," / "`DOI_P8V3` and `DOI_P8V4`. Version 5 adds, with no named
     input, the remaining analytic" / "statements of Theorem 1.2:" (92, 116 and 26 characters after filling).
2. **NIT (cosmetic), `FORMALIZATION.md:323`.** A blank line separates notes 27 and 28. Version 4 has none inside its
   numbered lists (the resolution of version 4, item 8, removed two such lines); in CommonMark this one makes the
   list loose, so all 29 notes are rendered as spaced paragraphs.
   - Fix: delete the line.
3. **NIT, `FORMALIZATION.md:412-413` (Differences, item 13).** "by differentiating `log b(y)/log y` for each base":
   here `b` is also the name of the second base (`b(α)` in note 28, the paper's `b(y)` at `main.tex:306`), so the
   phrase reads as if only `b` were differentiated. Item 12 avoids this with "for each base `b` of `f₁`".
   - Fix: "by differentiating `log a(y)/log y` and `log b(y)/log y`".

---

## Overall verdict: PASS with nits

| Part | Verdict |
|---|---|
| (a) Statements | PASS with nits |
| (b) Proofs | PASS |
| (c) Unchanged parts | PASS with nits (finding 1 is MINOR) |
| (d) Build | PASS |
| (e) Documents | PASS with nits |

The nine theorems state the paper's claims. `alpha2A` is the paper's `α_{2A}*` and `alphaVlo0` the paper's
`α_vlo0`, each the unique root in the paper's interval; `f_{2A}` and `v_lo` are strictly monotone where the paper
says; `α₂* < α_vlo0`, `L` is strictly decreasing on `(1/3, α_vlo0]`, and `L > R` on `(1/3, α₂*)`. Every proof step
and numerical bound checks out, nothing is vacuous, and the build is clean, with only `propext`, `Classical.choice`
and `Quot.sound`. Recommended before release: (c) 1 (the summary in `Main.lean` contradicts itself on the uniqueness
of `α_{2A}*`; a docstring change, then a clean build) and (e) 1 (two lines over 120 characters). The other findings
are optional nits.

---

## Final check

Scope:
- the delivery pack of version 5: `SHA256SUMS`, `paper8_lean.tar.gz`, `logs/full/`, `FORMALIZATION.md`,
  `NOVELTY.md`, `AUDIT.md` and `AUDIT_RESOLUTION.md`;
- the changes made to the Lean sources after the audit of Part 8, and the clean build of the final sources;
- the release files: the release description, `CITATION.cff`, `lakefile.toml`, `LICENSE`, `lean-toolchain` and
  their `SHA256SUMS`;
- spot checks of `alpha2A_spec`, `alphaVlo0_spec`, `alpha2_lt_alphaVlo0`, `Lfun_lt_of_lt` and `LR_gt_of_lt`
  against Theorem 1.2 of the paper (`main.tex`, lines 96–126) and the root analysis of its proof (lines 302–316).

Sources and method:
- Besides the pack and the release files I used the final source tree; the unsanitized logs of the final clean
  build, with the list of source hashes recorded with it and the internal checksum list of the build; a copy of the
  audited sources, whose 179 hashes I matched against the list recorded with the audited build; the pack and the
  release files of version 4; and the documents in their pre-release form.
- I built nothing and ran no Lean or Lake. All checks are read-only: `sha256sum`, `cmp`, `diff`, GNU `tar` and
  `gzip`, and Python checks of my own, run with `python3 -I` outside the source tree:
  - a tree comparison (byte by byte, and against the recorded hash lists), a Lean comment stripper (nested block
    comments, docstrings and line comments removed, string literals kept), a word-level comparison of the changed
    docstrings and an import checker (`import` and `public import`);
  - a log checker (names, exit codes, commands and options, dependency order, outputs, axiom lines, source hashes)
    and an in-memory rerun of the log sanitization of the packaging tool;
  - name coverage, placeholder, line-length, wording and character scans of the documents and the release files;
  - a floating-point bisection for the three roots, with grid checks of the monotonicity statements.
- I unpacked the tarball, with Python's safe extraction filter, into a fresh scratch folder. There I also rebuilt it
  from a copy of the final sources with the archive recipe of the packaging tool, and regenerated the audited form
  of `FORMALIZATION.md` from the `FORMALIZATION.md` of version 4 with the generator tool of the record, writing
  only to scratch.
- Line numbers below are those of the shipped files.

### 1. The delivery pack: PASS

- **`SHA256SUMS`.** 363 entries, sorted: the four documents, the tarball and the 358 files of `logs/full/`;
  together they are exactly the files of the pack other than `SHA256SUMS` itself. All 363 hashes match. There is
  no symbolic link, hidden file, extra file or file with more than one link.
- **`paper8_lean.tar.gz`.**
  - It is deterministic: the gzip header has no file name and time 0, and the 189 members (10 directories and 179
    regular files) are sorted by name, all under `lean/`, with owner and group 0, empty owner and group names, the
    modification time 2026-12-21 00:00 UTC, the modes 0775 and 0664, and no extended headers.
  - It unpacks to exactly the 179 files of the final source tree (178 `.lean` files and `DEPS.txt`, in the same
    nine folders), byte-identical.
  - Rebuilt from a copy of the final sources with the recipe of the packaging tool (names sorted, numeric owner and
    group 0, fixed time, `gzip -n`), the archive is byte-identical to the shipped one (SHA-256 `042f52cd…f8ffa`).
- **`logs/full/`.** 358 files: `RESULTS.txt`, `DEPS.txt`, and one compiler output and one timing file for each of
  the 178 modules.
  - `RESULTS.txt` has its start line, 178 module lines and its end line. The names are exactly the 178 modules of
    the tree (34 of them under `PaperVIII/`), each once, all with `rc=0`. Every timing file ends with exit status 0
    and records `nice -n 19 lean -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false --threads=1
    -o build/<module>.olean -i build/<module>.ilean <module>.lean`.
  - 176 outputs are empty. The only non-empty ones are those of `AxiomsCheck/PaperIIIAxioms.lean` and
    `AxiomsCheck/PaperVIIIAxioms.lean`, and they contain axiom lines only.
  - Axiom lines: 106 for Paper VIII, each `[propext, Classical.choice, Quot.sound]` (the 14 declarations new in
    version 5 included), and 161 for Paper III, 156 with these three axioms and 5 with `propext` and `Quot.sound`
    only. Their names and order are those of the `#print axioms` lines of the two files, with no duplicate. Both
    outputs are byte-identical to those of the audited build, as the resolution of Part 8 says.
  - Order: `DEPS.txt` equals `lean/DEPS.txt`, and each of its 178 entries lists exactly the `import` and
    `public import` lines of its file that refer to the tree (all other imports are Mathlib's). No module started
    before every module it imports had finished (at the one-second resolution of the log), and the line of each
    module in `RESULTS.txt` follows those of its imports. The build ran on 2026-12-22 from 16:30:46 to 17:00:04
    UTC; no source file changed after 16:30:43 UTC.
  - Sanitization: applying the substitutions of the packaging tool to the unsanitized logs of the final build
    reproduces all 358 shipped files byte for byte. The shipped files contain no absolute path, no user, host or
    machine name, no internal folder name and no build-round tag; all paths are relative (`build/…`,
    `PaperVIII/…`), and the host field is the generic placeholder of the sanitization. The unsanitized timing files
    show one toolchain (Lean `v4.35.0`) and one output directory for the whole run.
- **The built tree.** The list of source hashes recorded with the final build (179 entries) equals the hashes of
  the final source tree, and so do the 179 source entries of the internal checksum list of the build. Its 11
  entries for the build's own tools are identical to those of the audited build, and its source entries differ
  from those of the audited build only for `PaperVIII/Main.lean` and `PaperVIII/Roots2B.lean`.

### 2. The changes after the audit: PASS

- **Which files.** The audited sources and the final sources have the same 179 paths. 177 files are byte-identical,
  and exactly two differ: `lean/PaperVIII/Main.lean` and `lean/PaperVIII/Roots2B.lean`. `DEPS.txt` and both
  axiom-check files are unchanged.
- **Comments only.** With comments and docstrings removed, each of the 178 `.lean` files is identical to its
  audited version as a token sequence, and the two changed files also line by line with indentation kept (blank
  lines dropped); the code of `Main.lean` is still `module` and `public import PaperVIII.CubeRoot`. Every changed
  line lies in a module docstring (`Main.lean:5-83`, `Roots2B.lean:3-18`). The fixes add one line, to `Main.lean`
  (now 83 lines; `Roots2B.lean` keeps its 141), which is why the line counts of the release description, 6,994 and
  38,809, exceed those of Part 8 (6,993 and 38,808) by one. No changed line exceeds 116 characters.
- **The new docstrings** are accurate and implement the resolution. The word-level comparison shows exactly the
  following edits; everything else in the two passages of `Main.lean` is only re-wrapped:
  - item 1, `Roots2B.lean:16-17`: `thm12_1_final` "is the existence claim of Theorem 1.2 (1) for `α < α_{2A}*`, over
    an infinite field", which is what it states (`:135-137`: `[Infinite K]`, `0 < α < alpha2A`, and
    `ncrk X + (1/2) (crk X)^α ≤ 2 crk X`);
  - item 3, `Main.lean:65`: the paragraph on `Roots1.lean` and `Roots2A.lean` now ends "the root is unique
    (`Roots2B.lean`, below)" in place of "The uniqueness of the root is not proved.". The root meant is that of
    `f_{2A}(α) = 1/4` in `(log₂(6/5), 1/2)` of the same paragraph, whose uniqueness `alpha2A_spec` proves, and the
    paragraph on `Roots2B.lean` and `Alpha2V.lean` follows at `:77-82`. The summary no longer contradicts itself;
  - item 4, `Main.lean:43`, `:49`, `:52` (re-wrapped through `:47`, `:50`, `:54`): "The explicit bounds of
    Theorem 1.2 (2)–(3)", "**The explicit bound of Theorem 1.2 (2)**" and "**Theorem 1.2 (3) for the exponents
    `3/8` and `39/100`**", as proposed in finding 2 of the final check of Part 7 and in Part 8, (c) 2. They now
    set these bounds apart from the claims for every exponent below `α₂*` (`:67-75`).

### 3. The documents in the pack: PASS with nits

- **Composition.** The four documents are byte-identical to their pre-release forms. `AUDIT.md` (6,219 lines)
  consists of the header and eight parts: Parts 1–7 are byte-identical to the body of the `AUDIT.md` of version 4
  (Part 7 with its final check), and Part 8 is the audit of version 5, verbatim (scope, method, parts (a)–(e) and
  the overall verdict). `AUDIT_RESOLUTION.md` has the same structure, with Parts 1–7 byte-identical to those of
  version 4 and the resolution of Part 8 verbatim; its statements (seven findings, all applied; comments and
  docstrings only; a rebuild of 178 modules with `rc=0` and axiom outputs byte-identical to those of the audited
  build) are right. `NOVELTY.md` is unchanged since the audit.
- **The fixes.** Regenerated from the `FORMALIZATION.md` of version 4 by the generator tool, the audited form of
  `FORMALIZATION.md` agrees with the citations of Part 8 (a blank line at its line 323, a line of 121 characters
  at 325), and it differs from the shipped file only by resolution items 1, 5, 6 and 7:
  - item 1: row 90 of the statements table ends "the existence claim of Theorem 1.2 (1) for `0 < α < α_{2A}*`,
    over an infinite field", and Differences, item 13 (lines 411–418), says "for `α_{2A}*` over an infinite field
    (`thm12_1_final`)";
  - item 5: note 28 is re-wrapped as proposed (lines 324–326: 112, 114 and 119 characters);
  - item 6: the blank line between notes 27 and 28 is gone; both numbered lists (29 notes, 16 differences) are
    numbered consecutively and have no blank line inside;
  - item 7: Differences, item 13, names `log a(y)/log y` and `log b(y)/log y` for the two bases, as in the paper's
    proof (`main.tex:308`: the derivative of `log a(y)/log y`, then "the same quotient rule" for
    `log b(y)/log y`).

  Items 1, 2 and 5, as far as they concern the release description, are checked in part 4, and items 3 and 4 in
  part 2. Apart from these fixes the passages new in version 5 are as audited; I re-read rows 90–92, notes 28–29 (lines
  323–337), Differences, items 13 and 16 (lines 411–418 and 439–445), "Not formalized" (lines 447–457) and "Build"
  (lines 459–463) against the sources and found them accurate.
- **Counts and names.** `lean/` has 38 `PaperIII` modules, 34 `PaperVIII` modules, the 104 modules of the Paper VII
  record (18, 10, 37, 21, 14 and 4) and the two axiom checks, 178 in all, as `FORMALIZATION.md` (lines 16–29 and
  461–463) and the release description (lines 17–25 and 195–200) say. Of the 106 printed declarations, the first
  16 are named in `Main.lean` and the other 90 in the statements table, as `FORMALIZATION.md:31-32` says, and all
  106 are declared in `PaperVIII/`. Every backquoted identifier of `FORMALIZATION.md`, `NOVELTY.md` and the release
  description that names a declaration or a module of the record exists in the sources; the only exception is the
  documented reference to a module of the Paper VII record that is not included.
- **Hygiene claims.** With comments removed, the `PaperIII`, `PaperVIII` and axiom-check sources contain no
  `sorry`, `admit`, `axiom`, `native_decide` or `set_option`, and the included modules of the Paper VII record
  contain no `sorry`, `axiom` or `native_decide` and only the linter option of `MLNC/TightSup.lean:14`, as
  `FORMALIZATION.md:33-36` and the release description (lines 27–30) say.
- **The header of `AUDIT.md`.** It lists the eight parts (lines 3–17), Part 8 being the audit of version 5, and
  says that `logs/full/` holds the sanitized logs of the clean build of the final sources of version 5 and that
  neither the internal checksum list of the build nor the list of source hashes is shipped (lines 23–25). All of
  this is true (part 1 above). Its "checked in Part 8" anticipates this section, and it no longer says which build
  the audits of Parts 7 and 8 checked (finding 1).
- **Wording.** None of the terms excluded from the public record occurs in the four documents: there is no absolute
  path, host or machine name, build-round tag or internal name of a work folder or version, and results without
  hypotheses are described as having "no named input". The remaining matches are the Lean names of an included
  library of the Paper VII record and of a namespace built on it (in `FORMALIZATION.md` at lines 18, 25 and
  249–250, in Parts 3–6 of `AUDIT.md` and in Parts 2, 4 and 5 of `AUDIT_RESOLUTION.md`; none in Part 8), and the
  names of the placeholders of the release description in Parts 2–5 of `AUDIT.md` and in one suggested fix of
  Part 8 (line 6190), as shipped since version 2. No document has a byte-order mark, a carriage return, a tab, a
  control character or trailing whitespace.
- **Line lengths.** Outside tables, `FORMALIZATION.md` has at most 119 characters (46 table rows are longer, as
  before, three of them new) and `NOVELTY.md` 112; `AUDIT.md` and `AUDIT_RESOLUTION.md` have the 23 long lines of
  earlier versions (finding 2) and no other.

### 4. The release files: PASS

- **`SHA256SUMS`** lists the five other files of the release folder, and all five hashes match.
- **The release description.**
  - Placeholders: compared with its pre-release form, only lines 17, 21, 27, 34 and 35 differ, and no placeholder
    remains. The DOIs are `10.5281/zenodo.25510861` (version 1), `10.5281/zenodo.25518595` (version 2),
    `10.5281/zenodo.25522257` (version 3) and `10.5281/zenodo.25525402` (version 4) on lines 34–35, and
    `10.5281/zenodo.25508796` (the Paper VII Lean record) on line 21. The line counts, 6,994 for
    `lean/PaperVIII/*.lean` (line 17) and 38,809 for all 178 `lean/*/*.lean` (line 27), equal the newline counts of
    the shipped sources (every file ends with a newline).
  - Resolution items 1, 2 and 5: lines 40–41 give "the existence claim of Theorem 1.2 (1) for `0 < α < α_{2A}*`,
    over an infinite field (`thm12_1_final`)", lines 39–40 "`f_{2A}(α) < 1/4` for `log₂(6/5) < α < α_{2A}*`", and
    lines 34–36 are re-wrapped (92, 107 and 35 characters after filling).
  - Changes since version 4: apart from the filled lines, the title, the counts (34 modules, 106 declarations), the
    section "What is new in version 5" (lines 32–49), the renamed section "What version 4 added" with its reworded
    last sentence (lines 51–69), the new text of "What is formalized" (lines 154–158), "Not formalized" (lines
    183–185), the layout (line 196) and "versions 1–5" (line 204). Compared with the `lean/` tree of the version-4
    tarball, `paper8_lean.tar.gz` has 174 identical files, the two new modules, and three changed files:
    `AxiomsCheck/PaperVIIIAxioms.lean` (two imports and 14 `#print axioms` lines added), `DEPS.txt` (two new
    entries, and the two new dependencies of the axiom-check entry) and `PaperVIII/Main.lean` (docstring only, by
    the comment stripper), exactly as lines 48–49 say.
  - The counts (34; 38; 104 = 18 + 10 + 37 + 21 + 14 + 4; 106; 161), the options of the recorded build (with
    `--threads=1`), the toolchain, the Mathlib commit and the DOIs of the paper and of version 6 of the Paper III
    record agree with the sources, the logs, `FORMALIZATION.md` and `CITATION.cff`.
- **Version metadata.**
  - `CITATION.cff`: version `"5"`, release date 2026-12-22, and references to the paper
    (`10.5281/zenodo.25503975`), to version 6 of the Paper III record (`10.5281/zenodo.25500860`) and to the
    Paper VII Lean record (`10.5281/zenodo.25508796`). It differs from version 4 only in its version.
  - `lakefile.toml`: version `0.5.0`; nine libraries (`PaperIII`, `PaperVIII`, the six libraries of the Paper VII
    record and `AxiomsCheck`, with the first eight as default targets); Mathlib at
    `56a005855ea17e0b0958f73ec801ae140b0a1679`; the options `autoImplicit = false`, `relaxedAutoImplicit = false`
    and `Elab.async = false`, as in the recorded build. It differs from version 4 only in its version.
  - `LICENSE` (the Apache-2.0 text) and `lean-toolchain` (`leanprover/lean4:v4.35.0`) are byte-identical to those
    of version 4.
- **Wording and widths.** The release files follow the wording rules; the only matches are the file name of the
  release description in `SHA256SUMS` and the Lean name of an included library in `lakefile.toml` and in the
  release description, as in version 4. The release description has at most 117 characters per line,
  `lakefile.toml` 111 and `LICENSE` 77; `CITATION.cff`, which is exempt, has two longer lines (4 and 21), as
  before. No release file has a byte-order mark, a carriage return, a tab or trailing whitespace.

### 5. Statement sanity: PASS

- **Definitions** (unchanged since version 4): `teff` and `f2A` (`lean/PaperVIII/Roots2A.lean:29`, `:32-33`) are
  the paper's `t_eff` and `f_{2A}` with `x = 2^{−α}` (`main.tex:97`, `:101`); `bfun`, `vlo`, `Lfun` and `Rfun`
  (`Alpha2.lean:23`, `:26`, `:29`, `:32-33`) are `b(2^α) = 1 − x² + t_eff`, `v_lo = 1/4 − b^{1/α}`,
  `max(0, v_lo)^α` and `R` (`main.tex:306`, `:312-314`). So `vlo α = 0` is the paper's equation
  `(1 − x² + t_eff(α))^{1/α} = 1/4` (`:107`), and `Lfun` is the paper's `L` where `v_lo ≥ 0`. `alpha2A`
  (`Roots2B.lean:118`) and `alphaVlo0` (`Alpha2V.lean:101`) are chosen from the proved existentials `f2A_root` (a
  root in `(3/8, 39/100)`) and `alphaVlo0_exists` (a zero in `(1/3, 1/2)`).
- **`alpha2A_spec`** (`Roots2B.lean:122-125`): `3/8 < alpha2A < 39/100`, `f2A alpha2A = 1/4`, every `a` with
  `log₂(6/5) < a < 1/2` and `f2A a = 1/4` equals `alpha2A`, and `f2A a < 1/4` for `log₂(6/5) < a < alpha2A`. As
  `log₂(6/5) < 3/8` (`logb_65_lt_38`), `alpha2A` lies in `(log₂(6/5), 1/2)` and is the only root there: the paper's
  `α_{2A}*` (`main.tex:99-103`, `:308`). This is what the release description (lines 38–40 and 152–155) and
  `FORMALIZATION.md` (row 90, note 28) say.
- **`alphaVlo0_spec`** (`Alpha2V.lean:105-107`): `1/3 < alphaVlo0 < 1/2`, `vlo alphaVlo0 = 0`, and every zero of
  `vlo` in `(log₂(11/10), 1/2)` equals `alphaVlo0`. As `log₂(11/10) < 1/3` (`logb_1110_lt_third`), this is the
  paper's `α_vlo0`, the unique root in `(log₂(11/10), 1/2)` (`main.tex:107`, `:310`), as the release description
  (lines 42–43 and 156) and row 91 say.
- **`alpha2_lt_alphaVlo0`** (`:120`): `alpha2 < alphaVlo0`. With `alpha2_unique` (version 4: the only root of
  `L = R` in `(1/3, 1/2]`) this makes `alpha2` the unique root in `(1/3, α_vlo0)`, where the paper defines `α₂*`
  (`main.tex:107-111`), as the release description (line 43) and row 91 say.
- **`Lfun_lt_of_lt`** (`:132`): `1/3 < α < β ≤ alphaVlo0` implies `Lfun β < Lfun α`, that is, `L` is strictly
  decreasing on `(1/3, α_vlo0]` (`main.tex:316`); there `v_lo ≥ 0`, by `vlo_lt` and `vlo alphaVlo0 = 0`, so `Lfun`
  is the paper's `L`.
- **`LR_gt_of_lt`** (`:156`): `1/3 < α < alpha2` implies `Rfun α < Lfun α`, that is, `L(α) > R(α)` throughout
  `(1/3, α₂*)` (`main.tex:316`). These two are the claims of the release description (lines 44–45 and 157–158)
  and of row 92, whose inputs column says "none"; neither has a hypothesis beyond its interval.
- In floating point the roots are `α_{2A}* = 0.3843586`, `α_vlo0 = 0.3960486` and `α₂* = 0.3948863` (the paper:
  `0.384359`, `0.396049`, `0.394886`). On grids of 20,000 points `f_{2A}` increases on `(log₂(6/5), 1/2]` and is
  below `1/4` before `α_{2A}*`, `b^{1/α}` increases on `(log₂(11/10), 1/2]`, `L` decreases on `(1/3, α_vlo0]`, and
  `L > R` on `(1/3, α₂*)`.

### Findings

1. **NIT, `AUDIT.md:19-25` (the header).** "…and in Part 7 those of version 4. The logs shipped with this version,
   in `logs/full/`, are those of the clean build of the final sources of version 5, checked in Part 8." The audit
   in Part 8 checked the clean build of the audited sources (its scope, line 5863, "to be shipped as
   `logs/full/`", and its part (d)), not the rebuild of the final sources that is shipped; in Part 7, likewise, the
   audit checked the build of the audited sources of version 4 and its final check the build shipped with
   version 4. The header of version 4 said so explicitly ("The audit in Part 7 checked the clean build of the
   audited sources; the final sources differ from them in comments and docstrings only (see the resolution of
   Part 7), and their build is checked in the final check of Part 7"); the new header drops this, and its "checked
   in Part 8" becomes true only when this section is added to Part 8. Every fact that Part 8, (d), reports also
   holds for the shipped logs (part 1 above), so nothing in the record is wrong; the header is only less precise
   than that of version 4.
   - Fix (when this section is added): replace ", checked in Part 8." by ". The audit in Part 8 checked the clean
     build of the audited sources; the final sources differ from them in comments and docstrings only (see the
     resolution of Part 8), and their build is checked in the final check of Part 8."; optionally make the same
     distinction for Part 7.
2. **NIT (carried over), line lengths in `AUDIT.md` and `AUDIT_RESOLUTION.md`.** 22 lines of `AUDIT.md` outside
   tables have 122 to 343 characters: `:1083`, `:1419`, `:1584`, `:1704` and `:1954` (Part 2); `:2361`, `:2420`,
   `:2569`, `:2592`, `:2615`, `:2630`, `:2669`, `:2670`, `:2693` and `:2831` (Part 3); `:3454`, `:3489`, `:3493`,
   `:3507`, `:3514`, `:3540` and `:3545` (Part 4). `AUDIT_RESOLUTION.md:51` has 206 (Part 1). They are
   byte-identical to lines of version 4 (in `AUDIT.md` one line earlier, as the header is one line shorter),
   shipped so since versions 1–3 and kept by decision; the header and Part 8 have none.
   - Fix: none required; optionally re-wrap them when composing.

Observations (no finding):
- When this section is added, `AUDIT.md` (and `AUDIT_RESOLUTION.md`, if a response is added) must be composed again
  and the pack's `SHA256SUMS` regenerated. The tarball, the logs and the release files are not affected.
- Two re-wrapped passages leave short lines, `FORMALIZATION.md:416` ("(`alpha2A`).") and
  `lean/PaperVIII/Main.lean:54`, and `AUDIT_RESOLUTION.md` has three blank lines before the separator of Part 8
  (lines 444–446). None of this shows when the Markdown is rendered.
- `NOVELTY.md:3` says that the searches were repeated for version 5. I made no web searches and cannot confirm it.
- As noted since Part 6, the logs do not record the commit of the prebuilt Mathlib.
- The modes of the tar members come from the umask of the packaging run (0664 and 0775, as before); my
  reproduction of the tarball used the same.
- `CITATION.cff` gives the release date 2026-12-22, which is right if version 5 is published on that date.

### Verdict

The pack is complete and consistent. The tarball holds exactly the final sources and is deterministic and
reproducible. The final sources differ from the audited ones in exactly two Lean files, `Main.lean` and
`Roots2B.lean`, in docstrings only, and the new docstrings implement resolution items 1, 3 and 4 accurately. The
shipped logs are those of the clean build of the final sources, changed only by the sanitizing substitutions: all
178 modules have `rc=0`, the only outputs are those of the two axiom checks, and all 106 + 161 axiom lines are
within `propext`, `Classical.choice` and `Quot.sound`. The documents carry the fixes of the resolution and agree
with the sources, and the release files are filled in correctly. The five main statements state what the release
description and `FORMALIZATION.md` say. There is no BLOCKER, MAJOR or MINOR finding; the two NITs are not required
before publication.

Final check verdict: PASS with nits

---

# Part 9: version 6

**Verdict: PASS with nits.** No BLOCKER, no MINOR. Four NITs (F1–F4), none of which affects the statements or the
proofs.

# Audit of version 6: Paper VIII, the numerical values of the roots `α₁*`, `α_{2A}*`, `α_vlo0` and `α₂*`

How the audit was done: I am an independent auditor and read every file as text only. I did not build, run or `lake`
anything. The build machine was busy when I started (over the agreed load limit), so I ran no numerical cross-check.
All numbers below are pen-and-paper checks against the certificate log of the tool that generated the
rational witnesses. The file-level checks (sha256, grep, line lengths) used standard text tools
only; I ran no Lean and none of the record's tools. Date (UTC): 2026-12-23.

## Files audited and provenance

* The audited sources are `PaperVIII/{DecTools,Dec1,Dec2A,DecVlo,Dec2}.lean` and
  `AxiomsCheck/PaperVIIIDecAxioms.lean`. Their sha256 values equal the source hashes recorded with the builds
  of the new modules and of the check module (`d60c97e0…` for the check module). The four `Dec*.lean` files are
  the unedited output of the generating tool, and the copy in the version 6 tree is byte-identical.
* Apart from the six new files and the new `DEPS.txt` lines, the version 6 tree equals the sources of version 5.
  The record modules used here (Exponents, Roots1, Roots2A, Roots2B, Alpha2, Alpha2U, Alpha2V) have the same
  sha256 as in the clean build of version 5 (its recorded source hashes). The record is unchanged.

## 1. Statements: PASS

| theorem | statement | printed value | rounding interval |
|---|---|---|---|
| `alpha1_decimal` (Dec1.lean:91) | `0 < α₁ → f1 α₁ = 1 → 3543655/10⁷ < α₁ ∧ α₁ < 3543665/10⁷` | `α₁* ≈ 0.354366` (Thm 1.1) | (0.3543655, 0.3543665) |
| `alpha2A_decimal` (Dec2A.lean:81) | `3843585/10⁷ < alpha2A ∧ alpha2A < 3843595/10⁷` | `α_{2A}* ≈ 0.384359` (Thm 1.2 (1)) | (0.3843585, 0.3843595) |
| `alphaVlo0_decimal` (DecVlo.lean:67) | `3960485/10⁷ < alphaVlo0 ∧ alphaVlo0 < 3960495/10⁷` | `α_vlo0 ≈ 0.396049` (Thm 1.2 (2)) | (0.3960485, 0.3960495) |
| `alpha2_decimal` (Dec2.lean:110) | `3948855/10⁷ < alpha2 ∧ alpha2 < 3948865/10⁷` | `α₂* ≈ 0.394886` (Thm 1.2 (2)) | (0.3948855, 0.3948865) |

* **Endpoints.** Each pair of endpoints is printed value ± 5·10⁻⁷, with the 10⁷ denominators checked digit by digit.
  Both inequalities are strict, so each theorem says exactly that the root rounds to the printed six decimals. The
  printed values are the ones in the release description of version 5 (lines 181–185) and in `FORMALIZATION.md`
  of version 5 (lines 410, 413, 444–445, 449–452).
* **The record's own definitions are used.**
  * The new files contain no `def` other than `PaperVIII.Dec.T16`. There is no `attribute`, `local`, `notation` or
    `open … in`.
  * None of the 36 new names (or `T16`) occurs anywhere in the sources of version 5. A clash with an imported name would
    in any case stop compilation.
  * `f1` (Exponents.lean:24), `f2A`/`teff` (Roots2A.lean:32/29), `alpha2A` (Roots2B.lean:118),
    `bfun`/`vlo`/`Lfun`/`Rfun` (Alpha2.lean:23/26/29/32), `alphaVlo0` (Alpha2V.lean:101) and `alpha2` (Alpha2.lean:260)
    are the record's declarations. They are reached only through the record's rewriting lemmas `f1_eq`, `f2A_eq`,
    `bfun_eq` and `Rfun_eq`.
* **The constants are the paper's roots.**
  * `alpha2A` is the unique root in `(log₂(6/5), 1/2)` (`alpha2A_spec`, Roots2B.lean:122).
  * `alphaVlo0` is the unique zero of `v_lo` in `(log₂(11/10), 1/2)` (`alphaVlo0_spec`, Alpha2V.lean:105).
  * `alpha2` is the unique root of `L = R` in `(1/3, 1/2]` (`alpha2_unique`, Alpha2U.lean:145), and
    `alpha2 < alphaVlo0` (Alpha2V.lean:120). So it is the paper's α₂* on `(1/3, α_vlo0)`.
  * At both evaluation points of `Dec2`, `v_lo > 0`. Line 33 gives `v_lo(0.3948855) ≥ 0.00338`. And
    `v_lo(0.3948865) > 0`, because `0.3948865 < α_vlo0` and `v_lo` is decreasing (`vlo_lt`). So
    `Lfun = max(0, v_lo)^α` is the paper's `L` there.
* **α₁\*.** Stating the result for every positive root is adequate. The hypotheses `0 < α₁ ∧ f1 α₁ = 1` are exactly the
  predicate of `f1_root : ∃! α₁, 0 < α₁ ∧ f1 α₁ = 1` (Roots1.lean:150). So the theorem applies to the paper's unique
  root, and `f1_root` supplies the existence, so the statement is not vacuous. It also matches the record's style for
  α₁ (`thm11_1`, Exponents.lean:66, is quantified the same way).
* **Consistency.** The four intervals give `α_{2A}* < α₂* < α_vlo0`, which agrees with `alpha2_lt_alphaVlo0`. Each
  interval lies inside the record's coarse interval: `(1/3, 3/8)`, `(3/8, 39/100)`, `(1/3, 1/2)` and
  `(39/100, 395/1000)`.

## 2. Soundness: PASS

* **Forbidden tokens.** None of `sorry`, `admit`, `axiom`, `native_decide`, `decide`, `set_option`, `unsafe`,
  `implemented_by`, `extern`, `opaque` or `@[…]` occurs in the five new modules. In the check module, `axiom` occurs
  only as `#print axioms`.
* **Compilation.** The results of the build of the new modules (lines 2–6) show all five modules at rc=0, and each
  `.time` says `Exit status: 0`. All five `.out` files are 0 bytes, so there were no messages and no warnings. The flags
  were `-DautoImplicit=false -DrelaxedAutoImplicit=false -DElab.async=false`.
* **Axiom check.** The results of the build of the check module (line 2) show it at rc=0. Its `.out` has exactly 36
  lines, each `[propext, Classical.choice, Quot.sound]`. The 36 names agree in set and order with the 36 `theorem`
  declarations of the new files (15 + 6 + 5 + 5 + 5), so none is missing.

## 3. The toolkit (`DecTools.lean`): PASS

* **Taylor polynomial.** `T16` (lines 26–29) is `∑_{m<16} y^m/m!`. All 16 factorials are correct, and `T16_sum`
  (line 32) proves the identity.
* **Remainder constant.**
  * `abs_exp_sub_T16` (lines 37–43) is Mathlib's `Real.exp_bound` (Exponential.lean:517–518,
    `|x|^n * (n.succ/(n! * n))`) with n = 16.
  * 16! = 20922789888000 and 16!·16 = 334764638208000, so the constant `17/334764638208000` equals `17/(16!·16)`.
  * The statement writes `y^16` for `|y|^16`, which is equal because 16 is even. The hypothesis `−1 ≤ y ≤ 1` is
    `|y| ≤ 1`.
* **The certificates.** `exp_eq_pow` (line 58) is `exp r = exp(r/k)^k` for `0 < k`. `exp_le_cert` and `le_exp_cert`
  (lines 62–75) take the side conditions `|r/k| ≤ 1`, `0 < k`, and `0 ≤ l` for the lower certificate. Monotonicity of
  `x ↦ x^k` is applied on the correct side in each.
* **`log`/`exp` directions.**
  * `rpow_le_of_exp` (78–83) uses `c ≤ exp ℓ ⇒ log c ≤ ℓ`.
  * `le_rpow_of_exp` (86–91) uses `exp ℓ ≤ c ⇒ ℓ ≤ log c`.
  * Both use `e ≥ 0` to keep the direction, then monotonicity of `exp`, with `c^e = exp(log c · e)` for `c > 0`.
* **The 9-digit `log 2` bounds** (Mathlib ExponentialBounds.lean:83, 86) are used in the right direction in each lemma:
  * `half_rpow_le` (upper bound on 2^{−a}) uses the lower bound (line 111).
  * `le_half_rpow` uses the upper bound (line 119).
  * `two_rpow_le` (upper bound on 2^a) uses the upper bound (line 126).
  * `le_two_rpow` uses the lower bound (line 133).
* **Docstrings.** Every docstring states its lemma's statement. No lemma is weaker than or different from what its
  docstring says.

## 4. The final steps: PASS

Every `*_decimal` proof is a two-sided `by_contra` with an `lt_or_eq` split. Each use of the record's facts is correct:

* **`alpha1_decimal`**
  * Below: `f1_lt_of_lt h0 h' f1_cond_lo` (Dec1.lean:95). Its monotonicity premise at β = 0.3543655 is exactly
    `f1_cond_lo` (line 22).
  * Above: `f1_lt_one_of_lt` (line 101), which is Roots1.lean:172.
* **`alpha2A_decimal`**
  * Below: `f2A_lt_of_lt` with `log₂(6/5) < alpha2A` from `alpha2A_spec.1` and `logb_65_lt_38`, and `0.3843585 ≤ 1/2`
    (Dec2A.lean:83, 87).
  * Above: clause 5 of `alpha2A_spec`, `f2A < 1/4` below the root (line 93).
* **`alphaVlo0_decimal`**
  * Both sides use `vlo_lt` (DecVlo.lean:73, 79), with the bounds `1/3 < alphaVlo0 < 1/2` from `alphaVlo0_spec`.
    The uniqueness clause is not needed, because `alphaVlo0` is a fixed constant.
* **`alpha2_decimal`**
  * Below: `LR_anti` on `[39/100, 2/5]` from `39/100 < alpha2` (Dec2.lean:115).
  * Above: clause 5 of `alpha2_spec`, `R < L` on `[39/100, α₂*)` (line 121).

Theorem names and docstrings match what is proved.

**Numerical check (pen and paper).** The margins in the certificate log agree with the Lean literals I spot-checked.
Some examples: `2^{0.3543655} ∈ [1.2784232045, 1.2784232048]`, `2^{−0.3843585} ≈ 0.7661196`, and
`f1(lo) ≤ 0.9999933855 < 1 < 1.0000040823 ≤ f1(hi)`. The margins at the two endpoints are:

* `f2A`: 4.42·10⁻⁷ and 2.55·10⁻⁶.
* `b^{1/α}` against `1/4`: 4.10·10⁻⁷ and 2.51·10⁻⁶.
* `L − R`: 2.86·10⁻⁵ and 7.96·10⁻⁶.

All are positive, as the kernel-checked proofs require.

## 5. Docstrings and wording: PASS (see F2, F3)

* The module and theorem docstrings are accurate. Theorem numbering matches the record's release description: Theorem
  1.1 for α₁*, Theorem 1.2 (1) for α_{2A}*, Theorem 1.2 (2) for α_vlo0 and α₂*.
* No Lean file contains wording that the record avoids, a name of a machine or tool used to build it, or an absolute
  path.
* There are no TODO markers, tabs or trailing whitespace, and every file ends with a newline.

## 6. Other: see F1, F4

Nothing else to flag. The decimals add new declarations only and do not touch any record theorem.

## Findings

**F1 (NIT, build provenance).** The two builds checked here compiled only the new files.
* The dependency list of the first lists `DecTools` as the only dependency (lines 2–5). The record imports
  (`Roots1`, `Roots2B`, `Alpha2V`) are absent there but present in `DEPS.txt` of the version 6 tree
  (lines 180–183).
* The recorded source hashes and the internal checksum list of the build pin only the new sources. Neither the
  record `.olean`s nor, for the build of the check module, the `.olean`s of the first build are recorded.
* This does not threaten correctness. The proofs use names that exist only from record version 5 on
  (`alphaVlo0_spec`, `vlo_lt`, `f2A_lt_of_lt`, the five-part `alpha2A_spec`), so the compile could only succeed against
  a version 5-level build. The record sources are byte-identical to the version 5 full build (see Provenance).

Recommendation: before delivery, build the whole version 6 tree once (184 modules, check modules included), as
was done for version 5.

**F2 (NIT, wording "to six decimals").** The module docstrings say "so `α₁* = 0.354366` to six decimals"
(Dec1.lean:9), and the same for α_{2A}* (Dec2A.lean:8–9), α_vlo0 (DecVlo.lean:9) and α₂* (Dec2.lean:8–9).
* The theorems prove the rounding reading, which is the right one. However, linear interpolation of the margins in the
  certificate log puts α_{2A}* ≈ 0.38435865 and α_vlo0 ≈ 0.39604864, only about 1.5·10⁻⁷ above the lower endpoints. By
  this estimate, their truncated six decimals would be 0.384358 and 0.396048. The paper's values are correctly rounded,
  not truncated.
* For the other two roots, α₁* ≈ 0.3543661 and α₂* ≈ 0.3948863, the two readings agree.
* This is an estimate only: it is not proved in Lean and not needed.

Suggestion (optional): write "rounds to 0.384359 (six decimal places)", or similar, in the docstrings and in the version
6 release description, so that nobody reads the claim as truncation.

**F3 (NIT, style).** The four generated files have 89 lines longer than 120 characters: Dec1 22, Dec2 33, Dec2A 20,
DecVlo 14. The longest is 237 characters (Dec2.lean:47; Dec1.lean:44 has 234). The PaperVIII record modules have 8 such
lines, with a maximum of 148, and `DecTools.lean` has none. Optional: wrap the certificate terms in the generating tool.

**F4 (NIT, integration; not a defect of the new files).** The record documents still list the four values as not
formalized: the release description of version 5 (lines 180–185) and its `FORMALIZATION.md` (lines 410, 418,
444–445, 449–452). The version 6 documents
should:
* move the four values to the formalized list, citing `alpha1_decimal` together with `f1_root`, `alpha2A_decimal`,
  `alphaVlo0_decimal` and `alpha2_decimal`;
* update the module count ("the 34 modules of this record"; 39 PaperVIII modules in version 6);
* list `AxiomsCheck/PaperVIIIDecAxioms.lean`;
* keep `α_{R min} ≈ 0.376701` (`FORMALIZATION.md` of version 5, line 439) described as not needed by the Lean proof.

## Final check

Scope:
- the delivery pack of version 6: `SHA256SUMS`, `paper8_lean.tar.gz`, `logs/full/`, `FORMALIZATION.md`,
  `NOVELTY.md`, `AUDIT.md` and `AUDIT_RESOLUTION.md`;
- the changes made to the Lean sources after the audit of Part 9, and the clean build of the final sources;
- the release files: the release description, `CITATION.cff`, `lakefile.toml`, `LICENSE`, `lean-toolchain` and
  their `SHA256SUMS`;
- the public wording of all of these;
- spot checks of `alpha1_decimal`, `alpha2A_decimal`, `alphaVlo0_decimal` and `alpha2_decimal` against the printed
  values of Theorem 1.1 and Theorem 1.2 (1)–(2), as the documents describe them.

Sources and method:
- Besides the pack and the release files I used the final source tree; the unsanitized logs of the clean build of
  the final sources, with the list of source hashes recorded with it; the logs of the earlier clean build of the
  audited version 6 tree; the audited sources; the audit of Part 9 and its response in their pre-release form; the
  certificate log of the tool that generated the rational witnesses; and the pack, the release files and the
  clean-build logs of version 5.
- I built nothing, ran no Lean or Lake and none of the record's tools, and made no web searches. All checks are
  read-only: `sha256sum`, `cmp`, `diff`, GNU `tar`, `grep`, and short Python checks of my own, run with
  `python3 -I` outside the source tree: a Lean comment stripper and tokenizer, a word-level comparison of
  documents, a log and dependency-order checker, wording and line-width scans, a count of the rational witnesses
  and of the ranges of the `exp` certificates, and a 40-digit evaluation of the four defining functions with
  Python's `decimal` module.
- I unpacked the tarballs of versions 5 and 6 into a fresh scratch folder. Line numbers are those of the shipped
  files unless stated otherwise.

### 1. The delivery pack: PASS

- **`SHA256SUMS`.** 375 entries: the four documents, the tarball and the 370 files of `logs/full/`. They are exactly
  the files of the pack other than `SHA256SUMS` itself, and all 375 hashes match.
- **The tarball.** `paper8_lean.tar.gz` holds `lean/` with 10 directories and 185 files: the 184 Lean files and
  `DEPS.txt`. Compared byte by byte they are exactly the final source tree, and their 185 hashes equal the list of
  source hashes recorded with the clean build of the final sources. The archive is deterministic: owner 0/0, every
  member dated 2026-12-23 00:00, members in sorted order, gzip header time 0.
- **Against version 5.** All 179 files of the version 5 tarball are byte-identical in version 6 except
  `lean/DEPS.txt`. Its 178 lines of version 5 are an exact prefix of the 184 lines of version 6, and the six new
  lines (179–184) list the six new files with exactly their local imports: `DecTools` for each `Dec*` module, plus
  `Roots1` (`Dec1`), `Roots2B` (`Dec2A`) and `Alpha2V` (`DecVlo`, `Dec2`), and the five new modules for the check
  file. The only other differences are the six new files `lean/PaperVIII/{DecTools,Dec1,Dec2A,DecVlo,Dec2}.lean`
  and `lean/AxiomsCheck/PaperVIIIDecAxioms.lean`.
- **`logs/full/`.** 370 files: 184 `.out`, 184 `.time`, `DEPS.txt` and `RESULTS.txt`. It is the log set of the clean
  build of the final sources, sanitized. The 184 `.out` files and `DEPS.txt` are byte-identical to the unsanitized
  logs. Each `.time` file differs only in its first line, where the path of the compiler and the output folder are
  reduced to `lean` and `build/`. `RESULTS.txt` differs only in the host name on line 1 (`build-machine`). The
  internal checksum list and the list of source hashes are not shipped, as the header of `AUDIT.md` says.
  - `RESULTS.txt` lists the 184 modules of the tree, each with `rc=0`. Every `.time` file ends with
    `Exit status: 0` and shows the same options (`-DElab.async=false -DautoImplicit=false
    -DrelaxedAutoImplicit=false --threads=1`, output to `build/`). No module starts before a module that it
    imports (by `DEPS.txt`) has finished.
  - Only three `.out` files are non-empty, those of the three axiom checks. `AxiomsCheck_PaperIIIAxioms.out`
    (161 lines) and `AxiomsCheck_PaperVIIIAxioms.out` (106 lines) are byte-identical to those of version 5.
    `AxiomsCheck_PaperVIIIDecAxioms.out` has 36 lines, each ending `depends on axioms: [propext, Classical.choice,
    Quot.sound]`. The 36 names are, in order, those of the 36 `#print axioms` lines of
    `lean/AxiomsCheck/PaperVIIIDecAxioms.lean` (lines 7–42) and of the 36 theorems of the new modules (15 in
    `DecTools.lean`, 6 in `Dec1.lean`, 5 each in `Dec2A.lean`, `DecVlo.lean` and `Dec2.lean`). All 303 axiom lines
    of the three checks are within `propext`, `Classical.choice` and `Quot.sound`.
  - `RESULTS.txt:187`, after the `ALLDONE` line, is a second end-of-job marker of the build harness, which the log
    set of version 5 does not have (finding 5).

### 2. The changes after the audit: PASS

- The final tree differs from the audited version 6 tree in exactly four files: `Dec1.lean`, `Dec2A.lean`,
  `DecVlo.lean` and `Dec2.lean`. `DecTools.lean` and `lean/AxiomsCheck/PaperVIIIDecAxioms.lean` are byte-identical
  to the audited ones, and the 178 Lean files of version 5 are unchanged (part 1).
- With nested block comments, docstrings and line comments removed, each of the four files equals the audited one,
  both with all whitespace removed and as a sequence of tokens (1661, 1613, 1176 and 2027 tokens), so no space
  between two names or numbers was lost or added. The rewrap took the files from 106, 98, 84 and 126 lines to 139,
  127, 105 and 166 lines. Lines over 120 characters went from 22, 20, 14 and 33 to none; the longest line now has
  110 characters (the resolution says at most 111).
- In each of the four files exactly two comments changed, the module docstring and the docstring of the
  `*_decimal` theorem:
  - the module docstrings now say that the root "rounded to six decimals is" the printed value (`Dec1.lean:9`,
    `Dec2A.lean:8–9`, `DecVlo.lean:9`, `Dec2.lean:8–9`), in place of "= … to six decimals";
  - the theorem docstrings add "so … rounds to" the printed value (`Dec1.lean:121–122`, `Dec2A.lean:108–109`,
    `DecVlo.lean:86–87`, `Dec2.lean:149`).

  Both say what the theorems prove. Each theorem gives strict bounds at the printed value ± 5 · 10⁻⁷, which is
  the rounding reading asked for in finding F2 of Part 9. The docstring of `alpha1_decimal` keeps "every positive
  root", matching its statement.
- The final sources compiled in the shipped clean build with `rc=0` and no messages (part 1).

### 3. The documents in the pack: PASS with nits

`FORMALIZATION.md`
- Against version 5, exactly these parts changed: the module count (line 29), the new check file (lines 33–34),
  the new row of the statements table (line 94), note 30 (lines 340–358), Differences items 12, 13 and 16
  (lines 428–432, 433–441 and 462–469), "Not formalized", which loses its two items on the numerical values
  (lines 471–477), and the build section (lines 481–483).
- Counts: `lean/PaperVIII/` has 39 modules, and the build has 184 = 38 (`PaperIII/`) + 39 (`PaperVIII/`) + 104 (the
  Paper VII record: 18 + 10 + 37 + 21 + 14 + 4) + 3 axiom checks. The check files print 106 and 36 declarations
  (lines 31–34), as their `#print axioms` lines show.
- Row 94 states the four theorems exactly: the one on `α₁` for every positive root of `f₁(α) = 1`, the other three
  for the record's constants `alpha2A`, `alphaVlo0` and `alpha2`. It also gives their files and the eight endpoint
  bounds: `f1_lo` (`Dec1.lean:38`), `f1_hi` (`:85`), `f2A_lo` (`Dec2A.lean:25`), `f2A_hi` (`:72`), `vlo_lo`
  (`DecVlo.lean:25`), `vlo_hi` (`:61`), `LR_lo` (`Dec2.lean:25`) and `LR_hi` (`:93`). Its inputs column says
  "none", which is right: three of the theorems have no arguments, and the only arguments of `alpha1_decimal`,
  `0 < α₁` and `f1 α₁ = 1`, define the roots that its statement is about.
- Note 30 matches the Lean:
  - the Taylor bound is `abs_exp_sub_T16` (`DecTools.lean:37`), degree 15, with constant `17/(16! · 16)`;
  - the bounds on `log 2` are those of `log_two_bounds` (`DecTools.lean:94`);
  - the bases are the record's rewritten forms (`f1_eq`, `f2A_eq`, `bfun_eq`, `Rfun_eq`): `x(1 + x)/5`,
    `(10 − x − 11x²)/5`, `(20 − 31x − 18x² + 33x³)/5`, `y − 1` and `2y² − y − 1`. I re-derived the first three from
    `t_eff = (5 − x − 6x²)/5`;
  - "`|r/k| ≤ 1/2`": the 44 uses of `exp_le_cert` and `le_exp_cert` have `k` in `{1, 2, 4, 8, 16}`, and the
    largest `|r/k|` is 0.451 (in `Dec1.lean`, `r ≈ −3.608`, `k = 8`), while the lemmas allow `|r/k| ≤ 1`;
  - "156 fractions, with numerators and denominators of up to 25 digits": summed over the 17 bound theorems of the
    four files, the number of distinct witness fractions (all fractions other than the endpoints, `1/2` and `1/4`)
    is 156 (154 distinct in all, 178 occurrences), and the longest numerators and denominators have 25 digits;
  - "at least `4 · 10⁻⁷` … (for `f_{2A}` and `v_lo` at the lower endpoint)": the certified margins (the sums of
    the bounds in the Lean files) are 4.42 · 10⁻⁷ and 4.10 · 10⁻⁷ there, and at least 2.5 · 10⁻⁶ at the other six
    points;
  - "the evaluation errors … are below `10⁻⁸`": against my 40-digit values, the certified margins fall short of the
    true ones by at most 5.5 · 10⁻⁹ for `L − R`, 2.1 · 10⁻⁹ for `f₁` and 3.1 · 10⁻¹⁰ for `f_{2A}` and `v_lo`;
  - "versions 3–5": `f1_lt_of_lt` and `f1_lt_one_of_lt` come with the root `α₁*` in version 3, `LR_anti` and
    `alpha2_spec` with `α₂*` in version 4, and `f2A_lt_of_lt`, the five-part `alpha2A_spec`, `vlo_lt` and
    `alphaVlo0_spec` with version 5 (Parts 5, 7 and 8 of `AUDIT.md`).

  One phrase is wrong: line 341 says that the two rational points are "ten millionths apart". They are one
  millionth (10⁻⁶) apart, at the printed value ± 5 · 10⁻⁷ (finding 1).
- Differences items 12, 13 and 16 now state the six-decimal intervals and the rounding, with the theorem names,
  where version 5 located the roots "in place of" the numerical values; the rest of their text is that of
  version 5. "Not formalized" keeps its three other items unchanged. Item 16 still describes the paper's split at
  `α_{R min} ≈ 0.376701` as replaced by the Lean's split.
- Line 34 is a new line of 138 characters (finding 4).

`NOVELTY.md`
- The new bullet (lines 28–33) is accurate as far as the package goes: `DecTools.lean` imports only two Mathlib
  modules, `lakefile.toml` requires only Mathlib, and the values are the paper's. I made no web searches and cannot
  confirm the cited external packages.
- Line 3 still reads "Date: 2026-12-22 (repeated for this version, version 5)", and its keyword list has none of
  the terms behind the new bullet (finding 2).

`AUDIT.md`
- Parts 1–8, with the final check of Part 8, are byte-identical to `AUDIT.md` of version 5. The header adds Part 9
  to the list (line 18) and updates the paragraph on the logs (lines 22–28) correctly. The shipped logs are those
  of the clean build of the final sources, the audit checked the builds of the audited sources, and the final
  sources differ from them in comments, docstrings and line breaks only (part 2). Its reference to "the final check
  of Part 9" anticipates this section. Line 27 has 146 characters (finding 4).
- Part 9 (lines 6501–6681) is a faithful public rendering of the audit. A word-level comparison with its pre-release
  form shows 60 edits, all of one kind:
  - internal paths, folder names, build names and the names of the generating tool and of its certificate file are
    replaced by descriptions ("the source hashes recorded with the builds of the new modules", "the certificate
    log", "the version 6 tree", "the release description of version 5", and so on);
  - the title names version 6;
  - the load figures of the build machine are summarized as "over the agreed load limit".

  The verdict, the six sections, all numbers, all Lean line references and findings F1–F4 with their
  recommendations are unchanged. Its references to the release description of version 5 (lines 180–185 and
  181–185) and to `FORMALIZATION.md` of version 5 (lines 410, 413, 418, 439, 444–445 and 449–452) are correct for
  the published files.
- As the header says, Part 9 describes the files at the time of the audit. Its line numbers in the four `Dec*`
  files are those before the rewrap: for example, it gives `alpha1_decimal` at `Dec1.lean:91`, while in the shipped
  files the four theorems are at `Dec1.lean:123`, `Dec2A.lean:110`, `DecVlo.lean:88` and `Dec2.lean:150`. Likewise,
  "the copy in the version 6 tree" means the tree at the time of the audit. `DecTools.lean` is unchanged, so its
  line numbers hold.

`AUDIT_RESOLUTION.md`
- Parts 1–8 are byte-identical to version 5. Part 9 (lines 493–521) is the response to the audit, with the title and
  first words adapted. Each item matches what was done:
  1. A clean build of the audited version 6 tree (its recorded source hashes match that tree) compiled 184 of 184
     modules with `rc=0`. Only the three axiom checks print, the Paper III and Paper VIII outputs are
     byte-identical to those of version 5, and the new output lists the 36 declarations, within the three axioms.
     The final sources were built again from scratch, and that build is the one shipped (part 1).
  2. The docstrings are as described (part 2). The release description says "within `5 · 10⁻⁷` of the printed
     value, so it rounds to the printed six decimals" (lines 37–38), and `FORMALIZATION.md` uses "rounded to six
     decimals" in row 94 and in items 12, 13 and 16.
  3. The rewrap changed only whitespace, the longest line has 110 characters, and the rewrapped files compiled with
     no messages (part 2).
  4. The documents are updated as stated (this part and part 4).

### 4. The release files: PASS with nits

- `SHA256SUMS` has five entries, one per release file, and all match.
- The release description is that of version 6 (title, line 1). Lines 35–36 give the DOIs of versions 1–4 exactly
  as in the description of version 5 (`10.5281/zenodo.25510861`, `10.5281/zenodo.25518595`,
  `10.5281/zenodo.25522257` and `10.5281/zenodo.25525402`) and version 5 as `10.5281/zenodo.25541182`. No
  placeholder is left.
- The counts agree with the tree: `PaperVIII` has 39 modules and 7,667 lines (line 17), and there are 39,524 lines
  of Lean in all (line 28). The check files print 106, 36 and 161 declarations (lines 24–26). The included modules
  number 38 and 104, with the counts per library (lines 18–23). The layout (lines 212–216) and the build notes
  (lines 235–243) name the three check files.
- "What is new in version 6" (lines 33–50) states the four theorems with the same intervals as the Lean and names
  the new modules and the check file. It says correctly that all files of version 5 are unchanged except
  `DEPS.txt`. The former section is renamed "What version 5 added". The summary has a new item (lines 179–181).
  "Not formalized" (lines 201–207) no longer lists the four values, and its other three items are unchanged. The
  audits are now "of versions 1–6" (line 221).
- The statements on the sources (lines 28–31) hold for the tree. `PaperIII` and `PaperVIII` contain no `sorry`, no
  `axiom` declaration, no `native_decide` and no `set_option`. The included Paper VII record modules contain one
  linter option, in `MLNC/TightSup.lean:14`.
- `CITATION.cff` differs from version 5 only in `version: "6"` and `date-released: "2026-12-23"`. `lakefile.toml`
  differs only in `version = "0.6.0"`. Its nine libraries are unchanged, and the globs `PaperVIII.+` and
  `AxiomsCheck.+` cover the new modules. `LICENSE` and `lean-toolchain` (`leanprover/lean4:v4.35.0`) are
  byte-identical to those of version 5.
- Line 36 of the release description has 134 characters (finding 4).

### 5. Public wording: PASS with nits

I scanned every file of the pack (the four documents, the 370 log files and the 185 files of the tarball) and the
six release files, with line breaks normalized.
- None of the terms excluded from the public record occurs, apart from the phrase of finding 3. Results without
  inputs are described as having "no named input", and there is no generic reference to AI developers. There is no
  absolute path, no host or machine name (the logs give `build-machine`), no build tag and no internal name of a
  work folder or version.
- The words "agent" and "session" occur only as generic words, never as names: in Parts 1 and 3–7 of `AUDIT.md`,
  where earlier checks describe this same scan, and in the acknowledgement of the release description, unchanged
  since version 2.
- The fourth excluded phrase ("as" followed by "hypotheses") occurs 12 times, all inherited verbatim from version 5.
  Seven are in the inputs column of the statements table (`FORMALIZATION.md:60, 69, 73, 75, 85, 86, 87`), four in
  Part 1 of `AUDIT.md` (lines 210, 217, 462 and 544) and one in the docstring of an included Paper III module
  (`lean/PaperIII/Lemma41.lean:9`). None is in text that is new in version 6 (finding 3).
- The marker line of part 1 (finding 5).

### 6. Statement sanity: PASS

| Theorem (shipped file) | Statement | Printed value |
|---|---|---|
| `alpha1_decimal` (`Dec1.lean:123–124`) | `0 < α₁ → f1 α₁ = 1 → 3543655/10⁷ < α₁ ∧ α₁ < 3543665/10⁷` | `α₁* ≈ 0.354366` (Theorem 1.1) |
| `alpha2A_decimal` (`Dec2A.lean:110`) | `3843585/10⁷ < alpha2A ∧ alpha2A < 3843595/10⁷` | `α_{2A}* ≈ 0.384359` (Theorem 1.2 (1)) |
| `alphaVlo0_decimal` (`DecVlo.lean:88`) | `3960485/10⁷ < alphaVlo0 ∧ alphaVlo0 < 3960495/10⁷` | `α_vlo0 ≈ 0.396049` (Theorem 1.2 (2)) |
| `alpha2_decimal` (`Dec2.lean:150`) | `3948855/10⁷ < alpha2 ∧ alpha2 < 3948865/10⁷` | `α₂* ≈ 0.394886` (Theorem 1.2 (2)) |

- Each pair of endpoints is the printed value ± 5 · 10⁻⁷, with strict inequalities. So each root rounds to the
  printed six decimals, as the release description (lines 37–44), row 94 and Differences items 12, 13 and 16 of
  `FORMALIZATION.md` say.
- The constants are the record's:
  - `f1` (`Exponents.lean:23`) has a unique positive root (`f1_root`, `Roots1.lean:150`), so `alpha1_decimal` is
    about the paper's `α₁*` and is not vacuous;
  - `alpha2A` (`Roots2B.lean:118`) is the unique root of `f_{2A} = 1/4` in `(log₂(6/5), 1/2)` (`alpha2A_spec`);
  - `alphaVlo0` (`Alpha2V.lean:101`) is the unique zero of `v_lo` in `(log₂(11/10), 1/2)` (`alphaVlo0_spec`);
  - `alpha2` (`Alpha2.lean:260`) is the unique root of `L = R` in `(1/3, 1/2]` (`alpha2_unique`,
    `Alpha2U.lean:145`).

  The new modules add no definition other than the Taylor polynomial `T16`.
- The four intervals give `α_{2A}* < α₂* < α_vlo0`, in agreement with `alpha2_lt_alphaVlo0`, and each lies inside the
  record's earlier interval for the same root.
- My 40-digit evaluation gives the roots `α₁* ≈ 0.3543661`, `α_{2A}* ≈ 0.3843586`, `α_vlo0 ≈ 0.3960486` and
  `α₂* ≈ 0.3948863`, each of which rounds to the printed value. At the endpoints the functions have the signs that
  `f1_lo`, `f1_hi`, `f2A_lo`, `f2A_hi`, `vlo_lo`, `vlo_hi`, `LR_lo` and `LR_hi` state, with margins that agree with
  the certificates. As the audit noted, `α_{2A}*` and `α_vlo0` lie only about 1.5 · 10⁻⁷ above the lower
  endpoints, so the rounding wording, rather than truncation, is the right one.

### Findings

1. **MINOR, `FORMALIZATION.md:341` (note 30).** "Each root is placed between two rational points `a < b`, ten
   millionths apart": the points are one millionth apart (`b − a = 10/10⁷ = 10⁻⁶`, the printed value ± 5 · 10⁻⁷),
   while "ten millionths" is `10⁻⁵`. The statements table and the Differences items give the exact intervals, so
   no result is misstated, but the sentence is wrong as written.
   - Fix: "one millionth apart (the printed value ± 5 · 10⁻⁷)".
2. **MINOR, `NOVELTY.md:3`.** "Date: 2026-12-22 (repeated for this version, version 5)". In the version 6 pack
   "this version" is version 6. This line and the keyword list after it describe the searches for version 5, while
   the new bullet (lines 28–33) reports a search made for version 6, on certified bounds for `exp`, `log` and real
   powers.
   - Fix: say "version 6" and give the date and the keywords of the search for version 6 (for example: Lean 4,
     Mathlib, certified numerical bounds, exp, log, real power, interval arithmetic), keeping the earlier searches
     as they are.
3. **NIT (carried over), the excluded phrase of part 5.** It occurs 12 times, all byte-identical to version 5:
   `FORMALIZATION.md:60, 69, 73, 75, 85, 86, 87`, `AUDIT.md:210, 217, 462, 544` (Part 1) and
   `lean/PaperIII/Lemma41.lean:9`. Each occurrence describes arguments of an intermediate lemma (an induction
   hypothesis, a base range, the outputs of earlier steps), not an external input, and the results themselves are
   described as having "no named input". The Lean file belongs to the included Paper III record and must stay
   byte-identical, and Part 1 is the record of an earlier audit.
   - Fix: none required for this version. Optionally reword the seven table cells (for example "as arguments") in
     a later version.
4. **NIT, line widths.** Three new lines exceed 120 characters: `FORMALIZATION.md:34` (138), `AUDIT.md:27` (146)
   and line 36 of the release description (134). In version 5, `FORMALIZATION.md` (outside tables) and the release
   description had no such line. Nothing shows when the Markdown is rendered.
   - Fix: optionally re-wrap them when the documents are composed again.
5. **NIT, `logs/full/RESULTS.txt:187`.** After `ALLDONE` comes a second end-of-job marker of the build harness,
   with the same time, which the log set of version 5 does not have. It names no host, folder or build and adds no
   information.
   - Fix: optionally drop it in the sanitization.

Observations (no finding):
- When this section is added to Part 9, `AUDIT.md` (and `AUDIT_RESOLUTION.md`, if a response is added) must be
  composed again and the pack's `SHA256SUMS` regenerated. The same holds if findings 1 and 2 are fixed. The tarball,
  the logs and the release files are not affected.
- The tar members now have modes 0644 and 0755 (version 5: 0664 and 0775). This changes nothing in the extracted
  sources.
- `CITATION.cff` gives the release date 2026-12-23, which is right if version 6 is published on that date.
- Not all of the 36 new declarations are named in the documents (for example `T16_sum`, `exp_eq_pow`, `log_half`
  and the bounds on `2^{±a}` at the endpoints). `FORMALIZATION.md` does not claim that they are, and all 36 are in
  the check output.
- As noted since Part 6, the logs do not record the commit of the prebuilt Mathlib.

### Verdict

The pack is complete and consistent:
- `SHA256SUMS` covers every file and matches.
- The tarball holds exactly the final sources, whose hashes are those recorded with the shipped build, and it
  contains version 5 byte for byte, apart from the six lines appended to `DEPS.txt`.
- The shipped logs are those of the clean build of the final sources, changed only by the sanitizing
  substitutions. All 184 modules have `rc=0`, only the three axiom checks print, the Paper III and Paper VIII
  outputs equal those of version 5, and all 36 new declarations depend only on `propext`, `Classical.choice` and
  `Quot.sound`.
- After the audit, the four `Dec*` files changed in docstrings and line breaks only, and the new docstrings state
  the rounding reading.
- The documents and the release files agree with the sources, and the four statements say what the release
  description and `FORMALIZATION.md` claim.

There is no BLOCKER. The two MINOR findings are one-line corrections in `FORMALIZATION.md` and `NOVELTY.md`. I
recommend making them before publication and then regenerating `SHA256SUMS`. The three NITs are not required.

Final check verdict: PASS with nits

---

# Part 10: version 7

**Verdict: PASS with nits.** `PaperVIII/TwoSidedBlocks.lean` states and proves Lemma 2.1 (1)–(3) of the paper,
with the explicit block matrices of (2), as a faithful generalization (any infinite field, empty blocks allowed). No
blocker; one MINOR finding (the documents still list these parts as not formalized) and five NITs.

# Audit: Paper VIII, Lemma 2.1 (2)–(3) as explicit block matrices (`PaperVIII/TwoSidedBlocks.lean`)

Scope:
- the new module `PaperVIII/TwoSidedBlocks.lean` (411 lines);
- `AxiomsCheck/PaperVIIIBlocksAxioms.lean`;
- the compile logs `RESULTS.txt`, `PaperVIII_TwoSidedBlocks.out`, `AxiomsCheck_PaperVIIIBlocksAxioms.out` and the
  two `.time` files;
- for section 5, the version 6 documents `FORMALIZATION.md`, `NOVELTY.md` and the release description.

I compared the work with:
- the paper, read as text: Lemma 2.1 (`main.tex`, lines 137–158) and its proof (lines 160–189);
- the record's definitions and lemmas that the module uses: `PaperIII/Lemma41.lean` (`blkQ`, `blkR`),
  `PaperIII/Blocks.lean` (`Qlin`, `Rlin`, `inrExt`), `PaperIII/Defs.lean` (`crk`), `PaperIII/LinSpace.lean`
  (`conj`, `lcrk`, `crk_eq_lcrk`, `lcrk_map_arrowCongr`), `PaperIII/HigherId.lean` (`higher_id`),
  `PaperIII/Lemma41Three.lean` (`exists_generic_lin2`), `PaperIII/Lemma42.lean` (`lcrk_Rlin`, `card_add_of_equiv`),
  `PaperIII/NormalForm.lean` (`toLinSp_map_toLin'_symm`), `PaperVIII/PointedNF.lean` (`exists_normal_form_at`,
  `nfLin`, `nfLin_base`), `PaperVIII/TwoSided.lean` (`polarize`, `RQ_base`, `R_split`, `twoSided_setup`);
- the Mathlib definitions of `Matrix.fromBlocks`, `Matrix.toBlocks₁₂`, `toBlocks₂₁`, `toBlocks₂₂`,
  `Matrix.fromRows`, `Matrix.fromCols` and `Matrix.rank`.

I read all files as text and built nothing. Apart from reading, I only compared files byte for byte and listed
`import` lines. Line numbers without a file name refer to `PaperVIII/TwoSidedBlocks.lean`.

## 1. Statement fidelity: PASS

**Correspondence.**

| Paper, Lemma 2.1 | `PaperVIII/TwoSidedBlocks.lean` |
|---|---|
| `L ⊆ Mat_{c₁×b₁}(F̄)`, `A = diag(I_r, 0) ∈ L`, `r = crk(L) ≥ 1`, `b₁, c₁ > r` (`main.tex:138`) | `L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K)` with `[Infinite K]`, `hA : fromBlocks 1 0 0 0 ∈ L`, `hcrk : crk L = r` (`:362-363`); `c₁ − r = card m`, `b₁ − r = card n` |
| `r_Q = crk(Q) ≥ 1`, `r_R = crk(R) ≥ 1`, `ε = r − r_Q − r_R ≥ 0` (`main.tex:142`) | `hrQ : crk (L.map blkQ) = rQ`, `hrR : crk (L.map blkR) = rR` (`:363-364`); `ε : ℕ` with `rQ + rR + ε = r` in the conclusion (`:366`, `:368`) |
| (1): some `B₀ ∈ L` has `rank Q(B₀) = r_Q` and `rank R(B₀) = r_R` (`main.tex:144`) | `exists_twoSided_point` (`:346-347`) |
| (2): "for any such `B₀`" (`main.tex:145`) | `hB₀`, `hQ₀ : B₀.toBlocks₁₂.rank = rQ`, `hR₀ : B₀.toBlocks₂₁.rank = rR` (`:364-365`) |
| `U ∈ GL_r`, `V_Q ∈ GL_{b₁−r}`, `W_R ∈ GL_{c₁−r}`; partition of `{1, …, r}` of sizes `(r_Q, r_R, ε)` (`main.tex:145`) | `U : (Fin r → K) ≃ₗ[K] (Fin rQ ⊕ (Fin rR ⊕ Fin ε) → K)`, `VQ : (Fin rQ ⊕ Fin a → K) ≃ₗ[K] (n → K)`, `WR : (m → K) ≃ₗ[K] (Fin rR ⊕ Fin b' → K)` (`:366-367`) |
| `U Q(B₀) V_Q = [[I, 0], [0, 0], [0, 0]]` (`main.tex:147`) | `nfMat Qlin VQ U B₀ = fromBlocks 1 0 0 0` (`:369`) |
| `W_R R(B₀) U⁻¹ = [[0, I, 0], [0, 0, 0]]` (`main.tex:148`) | `nfMat Rlin U.symm WR B₀ = fromBlocks 0 (fromCols 1 0) 0 0` (`:370`) |
| `U Q(B) V_Q = [[P_Q, Q_Q], [R_{Q,1}, 0], [R_{Q,2}, 0]]` for `B ∈ L` (`main.tex:152`) | `:371-373` |
| `W_R R(B) U⁻¹ = [[−R_{Q,1}, R₁₁, R₁₂], [0, R₂₁, 0]]` for `B ∈ L` (`main.tex:153`) | `:374-376` |
| (3): `R_{Q,1} Q_Q = 0`, `R_{Q,2} Q_Q = 0`, `R₂₁ R_{Q,1} = 0`, `R₂₁ R₁₂ = 0` (`main.tex:156`) | `:377-380`, same factors in the same order |

**Direction of `nfMat`.** The record's `conj e₁ e₂ f` is `e₂ ∘ f ∘ e₁⁻¹` (`PaperIII/LinSpace.lean:116-121`). So
`nfMat Φ eV eW B = toLin'⁻¹ (conj eV⁻¹ eW (Φ B))` (`:104-106`) is the matrix of `eW ∘ Φ(B) ∘ eV`. This is what
`nfMat_mulVec` states (`:108-109`).

In the theorem, `U` and `WR` go from the old to the new coordinates, and `VQ` from the new to the old ones. Write
`[U]`, `[V_Q]`, `[W_R]` for their matrices, identifying `Fin rQ ⊕ (Fin rR ⊕ Fin ε)` with `{1, …, r}` block by
block. Then:
- `nfMat Qlin VQ U B = [U] Q(B) [V_Q]`;
- `nfMat Rlin U.symm WR B = [W_R] R(B) [U]⁻¹`.

These are the paper's `U Q V_Q` and `W_R R U⁻¹`, not `U⁻¹ Q V_Q⁻¹`. The same `U` serves `Q` and `R`. `U`, `V_Q` and
`W_R` are chosen before `∀ B ∈ L` (`:366-371`), as in the paper.

**Block readers** (`:74-98`). They are typed `M : Matrix (α ⊕ (β ⊕ γ)) (α ⊕ δ) K` and
`N : Matrix (β ⊕ ζ) (α ⊕ (β ⊕ γ)) K`. In the theorem this forces `α = Fin rQ`, `β = Fin rR`, `γ = Fin ε`,
`δ = Fin a` and `ζ = Fin b'`. Write `V₁, V₂, V₃` for the three coordinate blocks of `U`. Then:

- `blkPQ`: rows `V₁`, the first `r_Q` columns; this is `P_Q` (`r_Q × r_Q`);
- `blkQQ`: rows `V₁`, the other columns; `Q_Q` (`r_Q × (b₁ − r − r_Q)`);
- `blkRQ1`: rows `V₂`, the first `r_Q` columns; `R_{Q,1}` (`r_R × r_Q`);
- `blkRQ2`: rows `V₃`, the first `r_Q` columns; `R_{Q,2}` (`ε × r_Q`);
- `blkR11`: the first `r_R` rows, columns `V₂`; `R₁₁` (`r_R × r_R`);
- `blkR12`: the first `r_R` rows, columns `V₃`; `R₁₂` (`r_R × ε`);
- `blkR21`: the other rows, columns `V₂`; `R₂₁` (`(c₁ − r − r_R) × r_R`).

All seven are the paper's blocks. The paper's sizes hold because `VQ` and `WR` are equivalences: they force
`a = card n − r_Q` and `b' = card m − r_R`. When `a = 0` or `b' = 0`, `Q_Q` has no columns or `R₂₁` has no rows,
as in `main.tex:155`.

**Displays.** In the paper, `P_Q, …, R₂₁` are names for blocks. So the two displays for `B ∈ L` say three things:

- the block of `Q̃(B)` in rows `V₂ ∪ V₃` and the last `b₁ − r − r_Q` columns vanishes;
- the block of `R̃(B)` in the first `r_R` rows and columns `V₁` equals `−R_{Q,1}(B)`, entry by entry and not
  transposed;
- the blocks of `R̃(B)` in the last `c₁ − r − r_R` rows and columns `V₁`, resp. `V₃`, vanish.

The Lean states exactly this, in the form `M = fromBlocks (readers of M) … 0`:
- The `(1,1)` block of `R̃(B)` is `-blkRQ1 (nfMat Qlin VQ U B)`, read from `Q̃(B)` (`:374`). Its sign and
  position are the paper's.
- The zero blocks are where the paper puts them (`:373`, `:375-376`).
- The displays at `B₀` (`:369-370`) are the paper's, including `I_{r_R}` in columns `V₂`.

**Generalization.** It is faithful:

- Over an infinite field, the record's `crk` (the largest rank of a member, `PaperIII/Defs.lean:27-29`) is the
  generic rank, i.e. the commutative rank over the algebraic closure. So the hypotheses say what the paper's say.
  For `K = F̄` the theorem is the paper's statement. For any other infinite `K` it gives the coordinate changes over
  `K` itself.
- Dropping `r ≥ 1`, `r_Q, r_R ≥ 1` and `b₁, c₁ > r` only adds cases in which some blocks have no rows or columns
  (`Fin 0`). The paper treats its boundary cases the same way (`main.tex:155-156`), and its proof does not use these
  conditions.
- The zero block `S(B) = 0` in the paper's decomposition `B = [[P, Q], [R, 0]]` is not assumed. It follows from
  `hA` and `hcrk` (`higher_id`).
- `exists_twoSided_point` needs only an infinite field, with no normal-form hypothesis. It is stronger than (1).

**Proof structure.** The proof follows the paper:
- `U₁ = eW₀` and `V_Q` put `Q(B₀)` in normal form (`:390`).
- `W_R` and `U2` put into normal form `R(B₀) U₁⁻¹` restricted to the last `r − r_Q` coordinates (`:392-399`). That
  map has rank `r_R` by `R_split`, which is the paper's `R_top(B₀) = 0` (`main.tex:165`).
- `U = coordU eW₀ U2` is `diag(I, U2⁻¹) U₁`, i.e. the paper's `diag(I_{r_Q}, U₂) U₁` with `U₂ = U2⁻¹`
  (`main.tex:167`).
- The zero blocks and (3) come from `higher_id` with `k = 0`, applied to `Q̃(L)` (`blocks_Q`) and to `R̃(L)` with
  its first two column blocks swapped (`blocks_R`).
- The shared block comes from `polarize` (`blocks_shared`).

There is one harmless difference. The paper gets `R_top,2(B) = 0` from the polarization (`main.tex:184`) and then
applies Paper III, Lemma 3.1 (1) to `(0 | R₂₂(B))` (`main.tex:186`). The Lean gets the whole block
`(R_top,2 | R₂₂)` from `higher_id` at once (`blockForm_R`, `:165-166`).

## 2. Soundness: PASS

- **Forbidden constructs.** A text search of both new files finds no `sorry`, `admit`, `axiom`, `native_decide`,
  `set_option` or `unsafe`. It also finds no `attribute`, `instance`, `opaque`, `extern`, `implemented_by`, `macro`,
  `elab` or `#eval`.
- **Exit codes and messages.**
  - `RESULTS.txt` records rc=0 for the module and for the axiom check.
  - `PaperVIII_TwoSidedBlocks.out` is empty (0 bytes): no errors, warnings or linter messages.
  - The `.time` files report exit status 0.
- **Options.** The compile used Lean 4.35.0 with `autoImplicit = false`, `relaxedAutoImplicit = false` and
  `Elab.async = false`, the options in the record's `lakefile.toml`.
- **Sources.** The compiled sources are byte-identical to the audited `PaperVIII/TwoSidedBlocks.lean` and
  `AxiomsCheck/PaperVIIIBlocksAxioms.lean`.
- **Axioms.** `AxiomsCheck_PaperVIIIBlocksAxioms.out` has 24 lines, one for each of the module's 24 theorems. Each
  lists a subset of `propext`, `Classical.choice`, `Quot.sound`. `exists_twoSided_point` and `twoSided_blocks` use
  all three. The definitions are not listed, but their axioms would show up in the theorems that use them.
- **Version 5 build.** The module was compiled against a build of the version 5 tree. The import closure of
  `PaperVIII.TwoSided` is 42 record modules: all 38 of `PaperIII/`, and `PaperVIII/{Residual, ResidualBound,
  PointedNF, TwoSided}.lean`. All 42 are byte-identical in the version 5 and version 6 trees, so the result holds
  for version 6.

## 3. Definitions: PASS

- **`nfMat`** (`:103-106`) has the body of the record's `nfLin` (`PaperVIII/PointedNF.lean:90-94`), with
  arbitrary index types `ι`, `κ` in place of `Fin k ⊕ Fin p` and `Fin k ⊕ Fin q`. Like `nfLin`, it is
  `@[irreducible]`. It is the matrix of `eW ∘ Φ(B) ∘ eV` (section 1).
- **`coordU`.** `coordU eW₀ U2 = eW₀.trans (sumMapRight U2.symm)` (`:186-188`) sends `v` to
  `((eW₀ v)₁, U2⁻¹ (eW₀ v)₂)`. So it is `diag(I, U2⁻¹) U₁`. `U2` goes from the new to the old coordinates: `hMnf`
  (`:217-219`) says `W_R ∘ M₀ ∘ U2 = diag(I, 0)`. Hence the paper's `U₂` is `U2⁻¹`, as the module docstring says
  (`:26-27`). See F2 for the docstring of `coordU`.
- **`coordUswap`** (`:197-200`) is `U⁻¹` precomposed with the reindexing by `swapEquiv`. Its input coordinates are
  in the order `r_R | r_Q | ε` (`coordUswap_apply`, proved by `rfl`).
- **`sumMapRight e`** (`:41-52`) is `(x₁, x₂) ↦ (x₁, e x₂)`.
- **`swapEquiv`** (`:60-65`) sends `inl x ↦ inr (inl x)`, `inr (inl y) ↦ inl y` and `inr (inr z) ↦ inr (inr z)`.
  It swaps the first two blocks.
- **The block readers** are what their docstrings say (section 1).

## 4. Docstrings and wording: PASS with nits

- The module and theorem docstrings match the declarations, apart from F2 and F3.
- There is no wording that the record avoids, no internal names (of work units, sessions or machines) and no
  absolute path.
- Lines are at most 120 characters, with no tabs and no trailing spaces.

## 5. Other points

The documents need updating (F1). So yes: once the module is part of the record, Lemma 2.1 (3) and the explicit
block matrices of (2) should come out of "Not formalized".

The module is a leaf: no record module imports it. The proofs of Theorems 1.1 and 1.2, and their logs, are
unaffected. The documents should still say that the later proofs use the coordinate-free form.

## Findings

**F1 (MINOR): the documents.** The version 6 documents still describe Lemma 2.1 as formalized only in
coordinate-free form. Before or with the release that adds the module, update:

- **`FORMALIZATION.md:48`** (statements table). Add a row for Lemma 2.1 (1) in matrix form and Lemma 2.1 (2)–(3)
  with the explicit block matrices. Point it to `exists_twoSided_point` and `twoSided_blocks`
  (`TwoSidedBlocks.lean`), with inputs "none (infinite field)", and name `nfMat` and the readers `blkPQ`, …,
  `blkR21`.
- **`FORMALIZATION.md:115-125`** (notes, item 2). Add the explicit form:
  - the construction `U = diag(I, U₂) U₁`;
  - the zero blocks and (3) come from `higher_id` on `Q̃(L)` and on the column-swapped `R̃(L)`;
  - the shared block comes from `polarize`;
  - `R_top,2 = 0` comes from `higher_id`, not from the polarization.
- **`FORMALIZATION.md:362-366`** (Differences, item 1). Keep the sentence that the proof of Theorem 1.1 uses the
  coordinate-free form. Replace "In place of the explicit block matrices …" and "Lemma 2.1 (3) is not formalized
  separately" with a description of `twoSided_blocks`:
  - it holds over any infinite field;
  - it needs no `r ≥ 1`, `r_Q, r_R ≥ 1` or `b₁, c₁ > r`;
  - the coordinate changes are linear equivalences, with the partition `r_Q | r_R | ε` built into the index type
    `Fin r_Q ⊕ (Fin r_R ⊕ Fin ε)`;
  - the blocks are read off by the readers.
- **`FORMALIZATION.md:475`** (Not formalized). Delete the Lemma 2.1 item.
- **Counts and file lists in `FORMALIZATION.md`:**
  - `:29`: "39 modules" becomes 40;
  - `:31-35`: add `AxiomsCheck/PaperVIIIBlocksAxioms.lean` (24 declarations);
  - Build, `:481-484`: 184 modules becomes 186 (40 under `PaperVIII/` and a fourth axiom check).
- **The release description.** Update:
  - the Lemma 2.1 item ("(1)–(2) … in coordinate-free form");
  - the second item of the "Not formalized" list;
  - the module count ("39 modules", which appears twice);
  - "three axiom-check files", and the lists of axiom-check files in the build and verify instructions.
- **`NOVELTY.md:9`.** "Lemma 2.1 (1)–(2)" becomes "Lemma 2.1 (1)–(3)".

**F2 (NIT): the `coordU` docstring** (`:185`). It reads "The coordinate change `U = diag(I, U₂⁻¹) U₁` …, from
`U₁ = eW₀` and `U₂`", using `U₂` for the argument `U2`. The module docstring uses `U₂` for the paper's matrix:
`U = diag(I, U₂) U₁` (`:20`), and says that the paper's `U₂` is `U2⁻¹` (`:26-27`). Read with the module's
convention, `:185` gives the wrong formula. Suggested: "The coordinate change `U = diag(I, U2⁻¹) U₁` of `K^r`,
from `U₁ = eW₀` and the argument `U2` (the paper's `U₂` is `U2⁻¹`)."

**F3 (NIT): the module docstring** (`:7`). It says "`TwoSided.lean` proves Lemma 2.1 in coordinate-free form".
`TwoSided.lean` proves (1)–(2) in that form, and not (3) (`FORMALIZATION.md:48`, `:362-366`). Suggested: "…
proves Lemma 2.1 (1)–(2) in coordinate-free form."

**F4 (NIT): the build record.** The logs come from compiling the module alone against the version 5 build. Its
imports are unchanged in version 6 (section 2), so the result stands. Still, the release's clean from-scratch
build (`FORMALIZATION.md:479-484`) should include `PaperVIII/TwoSidedBlocks.lean` and
`AxiomsCheck/PaperVIIIBlocksAxioms.lean`, and the shipped `DEPS.txt` needs lines for both.

**F5 (NIT, optional): the sizes.** The conclusion states `rQ + rR + ε = r` (`:368`), which the type of `U` also
implies. It does not state `rQ + a = card n` and `rR + b' = card m`, which are implied by `VQ` and `WR` and give
the paper's sizes `b₁ − r − r_Q` and `c₁ − r − r_R`. Consider adding them, or a sentence in the docstring, so
that the sizes of `main.tex:155` can be read off the statement.

**F6 (NIT, optional): duplication and names.**
- `nfMat`, `nfMat_mulVec` and `nf_base` repeat, with general index types, the record's `nfLin`, `nfLin_mulVec`
  and `nfLin_base` (`PaperVIII/PointedNF.lean`) and `psiOf` (`PaperIII/Lemma42.lean:118-122`). A cross-reference
  in the docstring of `nfMat` ("`nfLin` with arbitrary index types") would help readers.
- `blkQQ` also names a different object in the included Paper VII modules (`PaperVII.blkQQ`,
  `PaperVII/Statements.lean:115`). There is no clash, because the namespaces differ. But a file that opens both
  namespaces outside `namespace PaperVIII` would see an ambiguous `blkQQ`.

## Final check

Scope:
- the delivery pack of version 7: `SHA256SUMS`, `paper8_lean.tar.gz`, `logs/full/`, `FORMALIZATION.md`,
  `NOVELTY.md`, `AUDIT.md` and `AUDIT_RESOLUTION.md`;
- the changes made to the Lean sources after the audit of Part 10, and the clean build of the final sources;
- the release description of version 7, as a draft with placeholders, and the tool that fills them and writes the
  release files (`CITATION.cff`, `lakefile.toml`, `LICENSE`, `lean-toolchain` and their `SHA256SUMS`), read as text;
- the public wording of the pack and of the draft;
- spot checks of `exists_twoSided_point` and `twoSided_blocks` against Lemma 2.1 of the paper (`main.tex`,
  lines 137–158), as the documents describe them.

Sources and method:
- Besides the pack and the draft I used the final source tree; the unsanitized logs of the clean build of the final
  sources, with the list of source hashes recorded with it; the logs and source hashes of the earlier clean build of
  the version 7 tree with the audited module; the audited sources; the audit of Part 10 and its response in their
  pre-release form; the pack and the release files of version 6, and the tool that wrote the latter.
- I built nothing, ran no Lean or Lake and none of the record's tools, and made no web searches. All checks are
  read-only: `sha256sum`, `cmp`, `diff`, GNU `tar`, `grep`, and short Python checks of my own, run with
  `python3 -I` outside the source tree: a Lean comment and docstring stripper, a dependency-order checker for the
  logs, a line counter with the tool's counting rule, a reader of tar and gzip headers, and wording, tag and
  line-width scans.
- I unpacked the tarballs of versions 6 and 7 into a fresh scratch folder. Line numbers are those of the shipped
  files, and for the release description those of the draft, unless stated otherwise.

### 1. The delivery pack: PASS

- **`SHA256SUMS`.** 379 entries: the four documents, the tarball and the 374 files of `logs/full/`. They are exactly
  the files of the pack other than `SHA256SUMS` itself, and all 379 hashes match.
- **The tarball.** `paper8_lean.tar.gz` holds `lean/` with 10 directories and 187 files: the 186 Lean files and
  `DEPS.txt`. Compared byte by byte they are exactly the final source tree, and their 187 hashes equal the list of
  source hashes recorded with the clean build of the final sources. The archive is deterministic, as in version 6:
  owner 0/0 with empty user and group names, every member dated 2026-12-23 00:00, gzip header time 0 and no file
  name.
- **Against version 6.** All 185 files of the version 6 tarball are byte-identical in version 7 except `DEPS.txt`.
  Its 184 lines are unchanged, and two lines are appended (lines 185–186):
  `PaperVIII/TwoSidedBlocks.lean PaperVIII/TwoSided.lean` and
  `AxiomsCheck/PaperVIIIBlocksAxioms.lean PaperVIII/TwoSidedBlocks.lean`. They match the record imports of the two
  new files (`TwoSidedBlocks.lean:1`, `PaperVIIIBlocksAxioms.lean:1`; the second import of `TwoSidedBlocks.lean` is
  a Mathlib module). No other file is new.
- **`logs/full/`.** 374 files: `RESULTS.txt`, `DEPS.txt` (identical to the tarball's), and a `.out` and a `.time`
  file for each of the 186 modules. `RESULTS.txt` has 186 module lines, all with `rc=0`, whose names are exactly the
  modules of the tree, each once, between `START` (line 1) and `ALLDONE` (line 188). Every `.time` file reports exit
  status 0. The order respects `DEPS.txt`: for each of its 310 dependencies, the imported module ends no later than
  the importing one starts; `PaperVIII_TwoSidedBlocks` (line 123) starts as `PaperVIII_TwoSided` (line 119) ends,
  and the new check (line 126) as `PaperVIII_TwoSidedBlocks` ends.
- **Sanitizing.** Against the unsanitized logs of the same build, the `.out` files are byte-identical; each `.time`
  file differs only in its first line, where the command line now gives `lean` and relative build paths in place of
  absolute ones; `RESULTS.txt` differs only in the host label (`build-machine`, line 1) and in the end-of-job marker
  of the build harness after `ALLDONE`, which is now dropped (as finding 5 of the final check of Part 9 suggested).
  No absolute path, host name or build name is left.
- **Outputs.** Only the four axiom checks print. `AxiomsCheck_PaperIIIAxioms.out` (161 lines),
  `AxiomsCheck_PaperVIIIAxioms.out` (106) and `AxiomsCheck_PaperVIIIDecAxioms.out` (36) are byte-identical to those
  of version 6. `AxiomsCheck_PaperVIIIBlocksAxioms.out` has 24 lines, with the names and in the order of the 24
  `#print axioms` lines of `AxiomsCheck/PaperVIIIBlocksAxioms.lean` (lines 3–26). Each lists a subset of `propext`,
  `Classical.choice`, `Quot.sound`: all three for 16 of them, including `exists_twoSided_point` and
  `twoSided_blocks`, and fewer for the eight `rfl` lemmas on `sumMapRight`, `swapEquiv`, `coordU` and
  `coordUswap`. No output mentions `sorryAx`.

### 2. The changes after the audit: PASS

- The final `TwoSidedBlocks.lean` (412 lines) differs from the audited one (411 lines) in two places only: the module
  docstring (lines 7–9, re-wrapped) and the docstring of `coordU` (line 185 of the audited file, lines 185–186 now).
  With comments, docstrings and whitespace removed, the two files are identical (13,369 characters each).
  `AxiomsCheck/PaperVIIIBlocksAxioms.lean` is byte-identical to the audited file. Neither file contains `sorry`,
  `admit`, `axiom`, `native_decide`, `set_option`, `unsafe`, `opaque`, `extern`, `implemented_by`, `macro` or
  `elab`.
- The two new docstrings are accurate:
  - `coordU` (lines 185–186): "`U v = ((eW₀ v)₁, U2⁻¹ (eW₀ v)₂)`, i.e. the paper's `U = diag(I, U₂) U₁` with
    `U₁ = eW₀` and `U₂ = U2⁻¹`". The definition is `eW₀.trans (sumMapRight U2.symm)` (line 189), and `coordU_apply`
    (lines 191–192, by `rfl`) is exactly this formula. `U2` maps the new coordinates to the old ones (`hMnf`,
    lines 218–220, puts `W_R ∘ M₀ ∘ U2` in normal form), so the paper's `U₂` is `U2⁻¹`, in agreement with the
    module docstring (lines 20 and 26–27). This settles F2.
  - The module docstring (line 7): "`TwoSided.lean` proves Lemma 2.1 (1)–(2) in coordinate-free form".
    `TwoSided.lean` labels its results (1) and (2) (its lines 11–12 and 117) and has no part of (3). This settles
    F3.
- The resolution's account of the builds holds: the earlier clean build of the version 7 tree, whose sources are the
  final tree with the audited module, has 186 of 186 modules with `rc=0`, only the four axiom checks print, and the
  three existing outputs are byte-identical to version 6's; the shipped build is that of the final sources (part 1).

### 3. The documents in the pack: PASS with nits

A diff of each document against its version 6 form shows only the changes discussed here.

`FORMALIZATION.md`
- The counts are right: 40 modules under `PaperVIII/` (line 29); the fourth axiom check (lines 34–35); and the
  build of 186 modules (lines 501–503): 38 under `PaperIII/`, 40 under `PaperVIII/`, the 104 of the Paper VII record
  (`PaperVII` 18, `TensorRanksII` 10, `MLNC` 37, `PaperIV` 21, `PaperVI` 14, `Bridge` 4) and the four axiom checks,
  as in the tree. Line 504 (no compiler messages apart from the axiom output) holds (part 1), and the claim of
  line 36 on the sources holds for the new file. On "the 24 declarations added in version 7" (line 34), see
  finding 2.
- The new row of the statements table (line 50) states (1)–(3) as `exists_twoSided_point` and `twoSided_blocks`
  prove them: the point with both ranks; for every such point, `ε`, `U`, `V_Q`, `W_R` with `r_Q + r_R + ε = r`; the
  two displays at `B₀`; the two block forms for every `B ∈ L`; the four identities, with the factors in the paper's
  order. "none (infinite field)" is right: the theorems take only the hypotheses of the lemma itself. The supporting
  lemmas it names exist. It does not name `nfMat` (finding 1).
- Notes, item 2 (line 128) points to note 31. Note 31 (lines 362–376) follows the proof in the module:
  `exists_normal_form_at` for `Q(B₀)` (`TwoSidedBlocks.lean:391`); `R(B₀)` vanishes on the first `r_Q`
  coordinates of `U₁` (`blocks_R0v`, through `RQ_base`); the second normal form (lines 393–400);
  `U = diag(I, U₂) U₁` (`coordU`); `higher_id` on `U Q(L) V_Q` (`blocks_Q`, lines 312–316) and on the
  column-swapped `W_R R(L) U⁻¹` (`blocks_R`, lines 329–338); the shared block from `polarize` (`blocks_shared`,
  line 290); and the zero blocks below `−R_{Q,1}` and to the right of `R₂₁`, the paper's `R_top,2` and `R₂₂`
  (`main.tex`, lines 184 and 186), from `higher_id` (`blockForm_R`, lines 165–166). The block names are the
  paper's.
- Differences, item 1 (lines 380–387) keeps the coordinate-free form as the one the proof of Theorem 1.1 uses, and
  describes `twoSided_blocks` as the audit asked: every infinite field, none of `r ≥ 1`, `r_Q, r_R ≥ 1`,
  `b₁, c₁ > r`, linear equivalences, the partition built into `Fin r_Q ⊕ (Fin r_R ⊕ Fin ε)`, the readers
  `blkPQ`, …, `blkR21`.
- "Not formalized" (lines 492–497) no longer lists Lemma 2.1; its two remaining items are unchanged.

`NOVELTY.md`
- Line 9 now says "Lemma 2.1 (1)–(3)", and the new bullet (lines 35–37) claims no new mathematics. Both are
  accurate. The dates in line 3 are unchanged (see the observations).

`AUDIT.md`
- Against version 6's `AUDIT.md` there are three changes: the new line 19 in the list of parts, the paragraph on the
  logs (lines 25–29), and Part 10, appended (lines 6990–7219). Parts 1–9, with their final checks, are otherwise
  byte-identical (one line further down). The new paragraph is right: the shipped logs are those of the clean build
  of the final sources, the audit checked the builds of the audited sources, and these differ in comments,
  docstrings and line breaks only (part 2). Its reference to "the final check of Part 10" anticipates this section.
- Part 10 is a faithful public rendering of the audit. Compared line by line with its pre-release form, it is the
  same text, apart from three substitutions: the file name of the release description becomes "the release
  description" (lines 7005 and 7186),
  and the two excluded terms that section 4 of the audit names become "wording that the record avoids"
  (line 7147). Its line references are to the audited module, as the header says for every part (line 21).

`AUDIT_RESOLUTION.md`
- Parts 1–9 (lines 1–539) are byte-identical to version 6's. Part 10 (lines 540–575) is the response in its
  pre-release form, apart from its title and the reference to the audit in its first sentence.
- It matches what was done: F2 and F3 as quoted (part 2); F4 (parts 1 and 2); the changes listed under F1, in
  `FORMALIZATION.md` and `NOVELTY.md` (above) and in the release description (part 4); F5, whose sizes do follow
  from the types of `VQ` and `WR`. Two details are off: F1 is called applied (line 548), but the row does not name
  `nfMat` (finding 1), and the reason given for F6 does not fit `nf_base` (finding 3).

### 4. The release description draft: PASS

- The title says version 7 (line 1). The counts and lists are right: 40 modules (lines 17 and 226); four axiom-check
  files printing the axioms of 106, 36 and 24 declarations of `PaperVIII` and 161 of `PaperIII` (lines 24–26), as
  the outputs show; the four files in Layout (lines 229–230) and Verify (lines 249–250), and "the four axiom-check
  files" (line 256); "the independent audits (of versions 1–7)" (line 235).
- "What is new in version 7" (lines 33–48) states (1), (2) and (3) as the Lean proves them, names
  `exists_twoSided_point`, `twoSided_blocks`, the module and the check file, and says that the version 6 sources
  are unchanged except `DEPS.txt` (true, part 1).
- "What version 6 added" (lines 50–65) is version 6's section in the past tense; its last sentence now reads "Apart
  from these, version 6 changed only `DEPS.txt`", like the older sections. Nothing else in it changed.
- The Lemma 2.1 item of "What is formalized" (lines 207–211) adds the explicit form, and "Not formalized"
  (lines 217–221) no longer lists Lemma 2.1, in agreement with `FORMALIZATION.md`. A diff against the release
  description of version 6 shows no other change.
- **Placeholders.** There are exactly nine, each once: `NLINES8` (line 17), `DOI_P7LEAN` (line 21), `NLINESALL`
  (line 28) and `DOI_P8V1`…`DOI_P8V6` (lines 35–37). These are exactly the strings the tool replaces, and it
  requires each to occur once. It inserts the DOIs of versions 1–6 bare (the draft supplies the backticks) and the
  Paper VII DOI as "Zenodo `…`", as for version 6. Its counting rule gives 8,079 lines for `PaperVIII` and 39,962
  in all on the final tree, and version 6's 7,667 and 39,524 on version 6's final tree. Filled in, no line exceeds
  120 characters, and the draft contains none of the strings that the tool's final scan rejects.
- **Release files.** The tool is version 6's, with the version 6 DOI and the new version numbers added. Its
  templates differ from version 6's files only in `version = "0.7.0"` (`lakefile.toml`) and `version: "7"`
  (`CITATION.cff`). It copies `LICENSE` and `lean-toolchain` from the same source as for version 6
  (byte-identical to version 6's files; `leanprover/lean4:v4.35.0`). The nine libraries of `lakefile.toml` cover
  the nine directories, so the new files are covered by the globs `PaperVIII.+` and `AxiomsCheck.+`.

### 5. Public wording: PASS

I scanned every file of the pack (the four documents, the 374 log files and the 187 files of the tarball) and the
draft.
- None of the terms excluded from the public record occurs, apart from one excluded phrase in Part 1 of `AUDIT.md`
  (lines 212, 219, 464 and 546) and in the docstring of the included Paper III module
  (`lean/PaperIII/Lemma41.lean:9`). These are exactly the occurrences of version 6 (there lines 211, 218, 463 and
  545 of `AUDIT.md`), byte-identical. None is in text that is new in version 7; Part 10 describes the two terms that
  the audit named instead of quoting them.
- There is no absolute path, no host or machine name (the logs give `build-machine`, as in version 6), no build tag
  and no internal name of a work folder, version, agent or session. The words "agent", "session", "round" and
  "host" occur only as generic words, as often as in version 6, plus the generic list "work units, sessions or
  machines" of Part 10 (line 7147); in the release description only in the acknowledgement and in "rounds to", as in
  version 6. The tar headers carry no user or group name.

### 6. Statement sanity: PASS

| Paper, Lemma 2.1 (`main.tex`) | `TwoSidedBlocks.lean` |
|---|---|
| `L ⊆ Mat_{c₁×b₁}(F̄)`, `A = diag(I_r, 0) ∈ L`, `r = crk(L)`, `r_Q = crk(Q)`, `r_R = crk(R)` (lines 138–142) | `L : Submodule K (Matrix (Fin r ⊕ m) (Fin r ⊕ n) K)`, `[Infinite K]`, `hA`, `hcrk`, `hrQ`, `hrR` (lines 363–365), with `blkQ B = B.toBlocks₁₂` and `blkR B = B.toBlocks₂₁` (`PaperIII/Lemma41.lean:49–58`) |
| (1), a point attaining both ranks (line 144) | `exists_twoSided_point` (lines 347–348), with no normal-form hypothesis |
| (2), "for any such `B₀`" (line 145) | `hB₀`, `hQ₀`, `hR₀` (lines 365–366) |
| `U`, `V_Q`, `W_R` and the partition of sizes `(r_Q, r_R, ε)` (line 145) | `∃ ε a b' U VQ WR` with `U : (Fin r → K) ≃ₗ[K] (Fin rQ ⊕ (Fin rR ⊕ Fin ε) → K)` and `rQ + rR + ε = r` (lines 367–369), chosen before `∀ B ∈ L` (line 372) |
| the displays at `B₀` (lines 146–149) | lines 370–371 |
| the displays for `B ∈ L` (lines 150–154) | lines 373–377; the block `−R_{Q,1}` of `W_R R(B) U⁻¹` is read from `U Q(B) V_Q` (line 375) |
| (3) (line 156) | lines 378–381, with the same factors in the same order |

- `nfMat Φ e₁ e₂ B` is the matrix of `e₂ ∘ Φ(B) ∘ e₁` (`nfMat_mulVec`, lines 108–109, a proved theorem). So
  `nfMat Qlin VQ U B` is `U Q(B) V_Q` and `nfMat Rlin U.symm WR B` is `W_R R(B) U⁻¹`, with `Qlin` and `Rlin` the
  maps of `Q(B)` and `R(B)` (`PaperIII/Blocks.lean:99–104`). The readers (lines 74–98) select the paper's blocks;
  their sizes are the paper's because `VQ` and `WR` are linear equivalences.
- The documents state the lemma as the Lean proves it (`FORMALIZATION.md:50`; the release description,
  lines 39–45) and describe the generalization correctly (`FORMALIZATION.md`, lines 374–376 and 383–387): any
  infinite field, where the record's `crk` (the largest rank of a member, `PaperIII/Defs.lean:28–29`) is the generic
  rank; none of the paper's size conditions, so blocks may be empty, as in the paper's boundary cases (line 155).
  In addition, the zero block of the decomposition (line 140) is not assumed: it follows from `hA` and `hcrk`.

### Findings

1. **NIT, `FORMALIZATION.md:50` and note 31 (lines 362–376): `nfMat` is not named.** `twoSided_blocks` writes
   `U Q(B) V_Q` and `W_R R(B) U⁻¹` as `nfMat Qlin VQ U B` and `nfMat Rlin U.symm WR B`, and F1 of the audit asked
   the new row to name `nfMat` and the readers. The readers are named in Differences, item 1 (line 387), but `nfMat`
   is named neither in `FORMALIZATION.md` nor in the release description; it is explained only in the module
   docstring (`TwoSidedBlocks.lean:17`) and in Part 10 of `AUDIT.md`.
   `AUDIT_RESOLUTION.md:548` calls F1 applied; its item 1 (lines 552–562) describes the row correctly, without
   these names.
   - Fix: add to the row or to note 31 a clause such as "the matrices are `nfMat Qlin VQ U B` and
     `nfMat Rlin U.symm WR B`, where `nfMat Φ e₁ e₂ B` is the matrix of `e₂ ∘ Φ(B) ∘ e₁`".
2. **NIT, `FORMALIZATION.md:34`.** "those of the 24 declarations added in version 7". `TwoSidedBlocks.lean` adds
   36 declarations: the 24 theorems, all of which the check prints, and 12 definitions (`sumMapRight`, `swapEquiv`,
   the seven readers, `nfMat`, `coordU`, `coordUswap`), whose axioms show up in the theorems that use them.
   Version 6's sentence had the same form, for 36 theorems and one definition.
   - Fix (optional): "those of the 24 theorems added in version 7".
3. **NIT, `AUDIT_RESOLUTION.md:573–575` (F6).** "`nfMat` and `nf_base` are needed for index types that are not of
   the form `Fin k ⊕ Fin p`". This holds for `nfMat` (and `nfMat_mulVec`), whose index types in the theorem are not
   of the form that `nfLin` requires. It does not hold for `nf_base` (`TwoSidedBlocks.lean:123–131`), which is
   stated for `Fin k ⊕ Fin p` and `Fin k ⊕ Fin q`, as `nfLin_base` is (`PointedNF.lean:140–144`). What `nf_base`
   adds is that it applies to a single linear map rather than to a value `Φ(B₀)`; it is used once, for the
   restriction of `R(B₀) U₁⁻¹` to the last `r − r_Q` coordinates (`TwoSidedBlocks.lean:239`).
   - Fix (optional): "`nfMat` is needed for index types that are not of the form `Fin k ⊕ Fin p`, which the
     record's `nfLin` requires; `nf_base` is `nfLin_base` for a single linear map, used for the restriction of
     `R(B₀)`".

Observations (no finding):
- When this section is added to Part 10, `AUDIT.md` (and `AUDIT_RESOLUTION.md`, if a response is added) must be
  composed again and the pack's `SHA256SUMS` regenerated. The same holds if findings 1–3 are fixed. The tarball, the
  logs and the release files are not affected.
- `CITATION.cff` will give the release date 2026-12-23, as for version 6. Version 7 can only be published after
  version 6 has its DOI; if that happens on a later day, the date must be changed.
- `NOVELTY.md:3` names searches up to version 6. No search is claimed for version 7, and the new bullet claims no
  novelty, so nothing rests on one. I made no web searches.

### Verdict

The pack is complete and consistent:
- `SHA256SUMS` covers every file and matches.
- The tarball holds exactly the final sources, whose hashes are those recorded with the shipped build, and it
  contains version 6 byte for byte, apart from the two lines appended to `DEPS.txt`.
- The shipped logs are those of the clean build of the final sources, changed only by sanitizing. All 186 modules
  have `rc=0`, only the four axiom checks print, the three existing outputs equal version 6's, and the 24 new
  theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
- After the audit, `TwoSidedBlocks.lean` changed in two docstrings only, and both are now accurate.
- The documents and the release description agree with the sources, the placeholders are exactly those the tool
  fills, and `exists_twoSided_point` and `twoSided_blocks` state Lemma 2.1 of the paper as the documents say.

There is no BLOCKER and no MINOR finding. Finding 1 is a one-clause addition that I recommend; findings 2 and 3 are
optional. None is required for publication.

Final check verdict: PASS with nits
