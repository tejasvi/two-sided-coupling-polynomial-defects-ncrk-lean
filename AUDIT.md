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
