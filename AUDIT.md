# Audits of the Lean record of Paper VIII

This file contains the independent audits of this record, each followed by its re-verifications:
- Part 1, version 1: Lemma 2.1, Theorem 1.1 (2) and the residual form of Paper VI, Lemma 3.1 (1);
- Part 2, version 2, first stage: Theorem 1.2 (1) (explicit bound) and Theorem 1.1 (1);
- Part 3, version 2, second stage: Theorem 1.2 (2) (explicit bound) and Theorem 1.2 (3) for the exponents
  `3/8` and `39/100`.

Each part refers to the files and logs as they were at the time of its checks. In Part 1, `logs/full/` means
the logs shipped with version 1. In Part 2, it means the logs of the final clean build of the first stage of
version 2, which was not released on its own. The logs shipped with this version, in `logs/full/`, are those
of the final clean build of version 2, checked in Part 3. They are sanitized, and the internal checksum list
of the build and the list of source hashes recorded with it are not shipped.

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
