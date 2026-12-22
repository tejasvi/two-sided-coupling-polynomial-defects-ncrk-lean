# Audit resolutions of the Lean record of Paper VIII

---

# Part 1: version 1

# Audit resolution: Paper VIII, Lemma 2.1 and Theorem 1.1 (2)

The audit (`AUDIT.md`) found no problem in the Lean statements, proofs or build (verdict PASS with nits). Its
recommended fixes were to the documentation and the docstrings. All were applied, and a re-verification
(appended to the audit) confirmed them. The audit and its first re-verification use the numbering of the
pre-publication version of the paper (see the note at the head of `AUDIT.md`); below, the published numbering
is used, with the audit's label in brackets where it differs.

## Fixes of the audit, part (d)

1. **Label of the residual lemmas.** The statements table now reads "Paper VI, Lemma 3.1 (1), first
   inequality, in residual form (`crk(res)` in place of `r_min`; this form implies `p ≥ 2 crk(Q₁₂) − Δ_Q`)".
2. **"Not formalized".** It now lists the second inequality `p + 2q ≥ 2 r_Q − Δ_Q`, the "in particular" clause
   and the `r_min`/`M` form of Paper VI, Lemma 3.1 (1), and Lemma 2.1 (3) [30.1 (3)] with the explicit block
   matrices of Lemma 2.1 (2). Following the re-verification, the closing sentence says that none of these is
   needed in the Lean proof of Theorem 1.1 (the paper's own proof uses the first inequality in its `r_min`
   form).
3. **Novelty note.** It now says: "The first inequality of the cited Paper VI, Lemma 3.1 (1), in a residual form
   that implies it, is also proved here."
4. **The sentence on the two values `m`** (proof note 5). It now says that the two values are
   `min(crk(res), r_Q)` (resp. `r_R`) and `crk` of the block `Q_Q` (resp. `R₂₁`), that both satisfy
   `N_Q + g(m) ≤ 2m` with `N_Q = n_Q − r_Q` (resp. `N_R = n_R − r_R`), and that their sum is bounded by the
   residual inequality. The notation `N_Q`, `N_R` replaces an undefined `N`, as the re-verification
   recommended.
5. **`Main.lean`.** Its docstring now names `polarize` and `cubeRoot_bound_fin`, so all 16 declarations of the
   axiom check are named there.
6. **Lemma 2.1 row.** It now says that `twoSided_setup` states `ψ_Q`, `ψ_R` existentially, that their link to
   `Q`, `R` and `B₀` is in `shared_block`, the `nfLin` lemmas and `exists_normal_form_at`, and that Lemma 2.1 (1)
   is `exists_generic_lin2` of the Paper III part.
7. **`core_numbers` row.** It now says that `core_numbers` gives display (5) [(E3)] and the combinatorial
   inequalities behind displays (6), (7) [(E4), (E5)].
8. **`step_contra` row.** Its inputs now include the numbers of `core_numbers`.
9. **Display (1) [(T1)].** Proof note 5 and "Differences", item 4, now say that the inequality is checked
   uniformly for every `r ≥ 129`, which replaces the paper's comparison with `r₀`. The docstrings of `Main.lean`
   and `Analytic.lean`, which still said "at `r₀ = 129`", were corrected in the same way.
10. **Paper III, Lemma 2.1.** The equality is cited as `ncrk_bc_eq`, and `ncrk_le_ncrk_bc` as the direction
    used.
11. **Docstrings of `Residual.lean`.** The module docstring now describes `jS`, `jD` as parametrizing, for a
    compression `(U, Y)` of `Q(L)`, its covered rows `Y = im jS` and a complement `im jD` of `U`. The docstring of
    `ncrk_le_add_lncrk_resR` now states the lemma for every injective `jU`, and says that it is applied with
    `U = im jU` for a compression `(U, Y)` of `R(L)`, as the re-verification suggested.

The bare label "Paper VI, Lemma 3.1 (1)" in the docstrings of `Main.lean`, `ResidualBound.lean` and `Core.lean`
(noted as optional by the re-verification) now names the first inequality of Paper VI, Lemma 3.1 (1), and,
in `Main.lean`, `Core.lean` and the docstrings of `lcrk_resQ_le` and `lcrk_resR_le`, its residual form. The logs shipped in `logs/full/` are sanitized: the compiler path is shortened to `lean`, output paths
are relative, and the machine name is replaced by `build-machine`.

## Switch to the published numbering

The documents and the Lean docstrings and comments now use the numbering of the published paper:

| Pre-publication version | Published paper |
|---|---|
| Lemma 30.1 | Lemma 2.1 |
| Theorem 30.1 | Theorem 1.1 |
| Theorem 30.2 | Theorem 1.2 |
| (T1) | display (1) |
| (E1)–(E5) | displays (3)–(7) |
| Sections 1, 2 | Sections 2, 3 |

`FORMALIZATION.md` now cites the paper by its title, Zenodo DOI `10.5281/zenodo.25503975` and aiXiv identifier
`2612.08232v1`; the novelty note and the summary docstring of `Main.lean` give its Zenodo DOI.
Mentions of Lemma 2.1 and Lemma 3.1 of Paper III now carry the prefix "Paper III" to avoid confusion with
Lemma 2.1 of Paper VIII. Lean hypothesis names such as `hE3` are unchanged; they refer to displays (5)–(7).

## Rebuild

All Lean changes are in docstrings and comments: with comments removed, every changed file is byte-identical
to its version in the first clean build. The sources were then rebuilt from scratch (49 modules, no compiler
messages apart from the `#print axioms` output, the same axiom output as before), and a second re-verification,
appended to the audit, checked the renumbering and the final build.

## Second re-verification

The second re-verification (PASS) recommended three text corrections, all applied without a source change:
`AUDIT_RESOLUTION.md` now describes the rewritten docstrings and the citations of the paper exactly, and
"Differences", item 2, of `FORMALIZATION.md` now says "Steps 2 and 3". Of its optional points, the following were
also taken: proof note 5 cites display (2) for Step 1; the scope of the Paper III package is described as in its
own record ("Sections 3–4, with parts of Sections 2 and 5"); the novelty note says "Lemma 2.1 (1)–(2)"; and the
release description and `FORMALIZATION.md` identify Paper VII by its Zenodo DOI. The optional points that would
change Lean comments (the step numbering of the comments in `Analytic.lean`, the title of `ResidualBound.lean`
and "Sections 2–4" in `Main.lean`) are left for a later source revision.


---

# Part 2: version 2, first stage

# Audit resolution: Paper VIII, version 2 (Theorem 1.2 (1) and Theorem 1.1 (1))

The audit of version 2 found no blocking problem in the Lean statements, proofs, included modules or build
(verdict PASS with nits). Its recommended fixes were to the documents, the `lakefile.toml` and the shipped logs;
all were applied without a source change.

1. **Declarations named in `Main.lean`** ((e) 1). `FORMALIZATION.md` now says that the axiom check prints 35
   declarations: the 16 of version 1, all named in `PaperVIII/Main.lean`, and the 19 new ones of the statements
   table.
2. **The existence of `α₁*`** ((a) 1, (e) 2). "Not formalized" in `FORMALIZATION.md` now lists the existence and
   uniqueness of the roots `α₁*`, `α_{2A}*`, `α_vlo0` and `α₂*`; the release description lists the existence and
   uniqueness of `α₁*` and the analytic statements on `f_{2A}` and `α_{2A}*`. Both say that the Lean statement of
   Theorem 1.1 (1) is made for every positive root of `f₁ = 1`, and "Differences", item 7, says that the existence
   and uniqueness of the root are not proved here.
3. **The proof route of Theorem 1.1 (1)** ((e) 3). "Differences", item 7, and the release description now say that
   the Lean proof of Theorem 1.1 (1) goes through the bound with exponent `3/8` of Theorem 1.2 (1), and so uses the
   master step and Proposition 2.2 of Paper VII, which the paper's proof of Theorem 1.1 does not.
4. **What the included modules provide** ((e) 4). `FORMALIZATION.md` now says that they provide the lemmas of the
   master step of Paper VII (Proposition 2.2 as `PaperVII.master_abstract`, `univ_comp`, `comp_blocks`,
   `quot_block`), the real-number lemmas of its Section 3 (`gF`, `g_ge`, `g_eq`, `F_mono`), the originals of the two
   adapted copies, and its Theorem 1.2 (1) (`PaperVII.logBound`). `NOVELTY.md` now says that the master step and the
   chain of Steps 2–3 of Paper VII are adapted copies of proofs of the Paper VII Lean record, whose modules are
   included.
5. **Titles** ((e) 5). The titles of `FORMALIZATION.md`, `NOVELTY.md` and the release description now say
   "Theorem 1.2 (1) (explicit bound)".
6. **"Not formalized" in the release description** ((e) 6, 7). It now has separate bullets for Theorem 1.1 (1)
   (the existence and uniqueness of `α₁*`) and Theorem 1.2 (1) (the existence of `c(α)` for
   `3/8 < α < α_{2A}*`, the analytic statements on `f_{2A}` and `α_{2A}*`, and the analytic limits of both proofs).
   The blank line that split the summary list is removed.
7. **Lake configuration** ((e) 8). The `lakefile.toml` of version 2 declares the libraries `PaperIII`,
   `PaperVIII`, `TensorRanksII`, `MLNC`, `PaperIV`, `Bridge`, `PaperVI`, `PaperVII` and `AxiomsCheck`; all but
   `AxiomsCheck` are built by default (as in version 6 of the Paper III record), and it keeps
   `Elab.async = false`.
8. **Logs** ((d) 1). The shipped logs (`logs/full/`) are sanitized: the compiler path is shortened to `lean`, the
   output paths are relative, the machine name is replaced by `build-machine`, and the internal checksum list of
   the build is not shipped.
9. **Cosmetic points** ((e) 9, 10; (a) 2). The release description now says that the axiom-check entry of
   `DEPS.txt` gained two dependencies. The `coupled_bound` row lists `0 < α < 1` and `0 < c ≤ 1` among its inputs.
   The note on the named hypothesis of `coupled38` was later made unnecessary: see the last section.

## Re-verification

The first re-verification found the fixes applied and the sources unchanged, but four statements of this
resolution inexact (verdict FAIL). They are corrected above: the opening sentence now says "no blocking problem"
and that the fixes concerned the documents, the `lakefile.toml` and the shipped logs;
item 2 now distinguishes what `FORMALIZATION.md` and the release description list; item 3 is now matched by the
release description, which says that the proof of Theorem 1.1 (1) uses the master step and Proposition 2.2 of
Paper VII, which the paper's proof of Theorem 1.1 does not; and item 7 now says that `AxiomsCheck` is not among the
default targets. As it recommended, "Differences", item 7, of `FORMALIZATION.md` now says that the existence and
uniqueness of the root of `f₁ = 1` are not proved here, and that they are not needed since `defect_le38` covers
every `0 < α ≤ 3/8`. The release tooling now fills in the DOI of version 1 in the release description
without doubled backticks, and the title in `CITATION.cff` says "(explicit bound)".

The second re-verification (verdict FAIL) found that the opening sentence still said that the fixes were only to
the documents, and that the sentence on the DOI attributed the change to the template rather than to the release
tooling. Both are corrected above.

## Update: the published Paper VII Lean record

After these checks, version 1 of the Paper VII Lean record was published (Zenodo `10.5281/zenodo.25508796`). Its
content differs from the development version whose modules had been included: its Theorem 1.2 (1)
(`PaperVII.logBound`) has no named input. The included modules were therefore taken again from the published
version:
- four included files changed (`PaperVII/LogArith.lean`, `LogBound.lean`, `LogMain.lean`, `Statements.lean`) and
  two were added (`PaperVII/PaperIIIBase.lean`, `SmallRanks.lean`), byte-identical to the published files;
  `PaperIIIBase.lean` imports `PaperIII.FinalForms` (and through it 29 modules of the Paper III part), which the
  published record includes in the same version as this record;
- `PaperVII/Step2.lean` and `PaperVII/PolyStep.lean` are unchanged, so the two adapted copies (`StepLink.lean`,
  `TCap.lean`) are unaffected;
- in `Coupled.lean`, the named hypothesis `PaperVI.H17Base'` was removed from `base38_defect`, `coupled38`,
  `coupled38_anyField` and `sliceRank38`: `base38_defect` now calls `PaperVII.logBound` without it, and the other
  three use `base38_defect`; their docstrings and the summary docstring of `Main.lean` were updated;
- `FORMALIZATION.md`, `NOVELTY.md` and the release description now state Theorem 1.2 (1) with no named input;
  `FORMALIZATION.md` and the release description count 102 included modules of the Paper VII record and cite its
  DOI.

The sources were rebuilt from scratch (157 modules, no compiler messages apart from the `#print axioms` output;
the 35 checked declarations depend only on `propext`, `Classical.choice` and `Quot.sound`), and a further audit,
appended to `AUDIT.md`, checked the update. It found one inexact statement in this section (on `NOVELTY.md`) and
three looser ones (on the imports of the two new files, on which theorems call `PaperVII.logBound`, and on the
"29 modules" of `FORMALIZATION.md`); they are corrected above and in `FORMALIZATION.md`.


---

# Part 3: version 2, second stage

# Audit resolution: Paper VIII, version 2, Theorem 1.2 (2)–(3)

The audit of the additions for Theorem 1.2 (2)–(3) found no blocking or major problem in the Lean statements,
proofs, included modules or build (verdict PASS with nits). It raised three minor points and ten nits. All were
applied. Two new corollaries and docstring edits required a new clean build, whose logs are the shipped
`logs/full/`.

1. **Display numbers** ((e) 1). "Differences", item 9, of `FORMALIZATION.md` now refers to the printed displays
   (8) and (11) in place of their source labels. It attributes each explicit bound to its source:
   - the first three conditions of (8) (`thr39`);
   - `t ≤ 0.152` from (10);
   - `v < 0.1076` and `w < 0.2386` from (6), (7), hence `v ≥ 0.0090` and `w − 3X > 0`;
   - `2 · 0.069^α > B + t` as the third condition of (11).
2. **The role of display (12)** ((e) 2). The release description now says that the chain gives the inequality of
   item 4 of the proof, which display (12) refutes, and that (12) is checked with explicit rational bounds.
3. **The existence claims of Theorem 1.2 (1)–(2)** ((e) 3). The two corollaries are added in
   `Partition39.lean` and in the axiom check, which now prints 60 declarations:
   - `defect_le39_anyField`: `ncrk_F(L) ≤ 2r − (1/2) r^α` over every field, with `r = crk(L_{F̄})`;
   - `sliceRank_le39`: `SR_F(T) ≤ 2r − (1/2) r^α`.

   Both hold for every `0 < α ≤ 39/100`. The statements table, "Differences", item 11, and the release
   description now name all three theorems for the existence claims.
4. **Side conditions** ((e) 4). The row of `mmax_le_of_bound` and `deltaM_ge_of_bound` now lists `0 ≤ c ≤ 1`,
   `α ≤ 1` and, for `deltaM_ge_of_bound`, `0 < α`.
5. **`M(r)` and the derivative argument** ((e) 5). Note 19 and the docstring of `Partition.lean` now say that `M(r)`
   is taken as `PaperIV.Mmax r`. Its identification with Paper III's `M(r)` over all fields is a remark of the
   included Paper IV module and is not formalized; `pr38` and `pr39` do not depend on it. They also say that the
   proof of `deltaM_ge_of_bound` uses the subadditivity of `t ↦ t^α`, as in the paper, and `F_mono` in place of the
   paper's derivative argument. The docstring of `mmax_le_of_bound` now says `M(r) = PaperIV.Mmax r`.
6. **Universes** ((e) 6). "Differences", item 10, the release description and the docstrings of `pr38`, `pr39`
   now say `F, a, b : Type`.
7. **The original of the `δ_M` proof** ((e) 7). `NOVELTY.md`, note 19 and the docstrings of `Partition.lean` now say
   that the original, `PaperVII.deltaM_ge_of_mmax`, is in the module `PaperVII/PolyGeneral.lean` of the Paper VII
   record, which is not among the included modules. The originals of the master step and of the chains are in the
   included modules.
8. **Note 6** ((e) 8). It now covers the forms of Theorems 1.1 (1) and 1.2 (1)–(2) over every field and for slice
   rank.
9. **Line lengths** ((e) 9). The two long lines of `FORMALIZATION.md` are rewrapped.
10. **Analytic statements** ((e) 10). "Not formalized" in `FORMALIZATION.md` now lists the analytic statements of
    Theorems 1.1 (1) and 1.2 (1)–(2): the positivity of `1 − x² ± t_eff` on `(log₂(6/5), 1/2)` and the existence
    and uniqueness of the roots.
11. **Docstrings** ((d) 1–3). Three module docstrings are updated:
    - `StepGen.lean` now describes `step_gen2`;
    - `Lift.lean` states `isCompl_lift` for any complementary `S`, `T`;
    - `Core2.lean` says that the lifted inequality (the paper's inequality in `Q̃ᵀ`) is proved as a residual bound
      for the `R` block of `Q̃`.
12. **Logs** (observation in (d)). As for the earlier parts of this record, the shipped logs are sanitized:
    - the compiler path is shortened to `lean`;
    - output paths are relative;
    - the machine name is replaced by `build-machine`;
    - neither the internal checksum list of the build nor the list of source hashes recorded with it is shipped.

## Re-verification

The re-verification found all thirteen points resolved (verdict PASS with nits) and raised three nits, two of them
optional.

1. **`1 ≤ r` in `mmax_le_of_bound`** (new finding 1). The statements table and note 19 of `FORMALIZATION.md` now
   state `M(r) ≤ 2r − c r^α` for `r ≥ 1`.
2. **"Item 4"** (new finding 2). Kept: both documents number the items of Section 4, part (2), 1–4, in the order
   of the paper's printed items (i)–(iv).
3. **The summary docstring of `Main.lean`** (new finding 3). It is accurate as it stands and is left unchanged, so
   that the sources stay those of the final clean build. The two new corollaries are named in `FORMALIZATION.md`,
   the release description and the docstring of `Partition39.lean`.

## Final check

The final check of the pack and the release files found all checks passed (verdict PASS with nits) and raised six
nits, none of them required before publication. The first five concern the release description and the public
audit files and were applied; the release files were then regenerated, without a change to the sources or the
logs.

1. **A long line of the release description** (nit 1). The line on the included Paper VII modules is rewrapped so
   that it stays within 120 characters once the DOI is filled in.
2. **The source-hash list** (nit 2). In Part 3 of `AUDIT.md`, the re-verification now refers to the logs of the
   final clean build, not to `logs/full/`; the list of source hashes recorded with that build is not shipped
   (item 12 above).
3. **The header of `AUDIT.md`** (nit 3). It now says that the logs of Part 2 are those of the final clean build of
   the first stage of version 2, which was not released on its own.
4. **The scope line of Part 3** (nit 4) now reads "the documents `FORMALIZATION.md`, `NOVELTY.md` and the release
   description, in their pre-release form".
5. **References to the release description** (nit 5). Sentences that start with such a reference are capitalized,
   and references to several of its lines are written as "lines …".
6. **The axiom checks in the release description** (nit 6). It now says that the two axiom-check files were
   compiled in the same way as the other modules, which prints the axioms of each declaration.
