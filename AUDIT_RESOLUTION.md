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


---

# Part 4: version 3, first stage

# Audit resolution: Paper VIII, version 3, first stage (partition-rank bounds under the paper's hypothesis)

The audit of the first stage of version 3 found no blocking or major problem in the Lean statements, proofs or
build (verdict PASS with nits). It raised one minor point and eight nits. All were applied in the final sources and
documents of version 3, which also add the root of Theorem 1.1 (second stage, audited separately). The docstring
changes required a new clean build, whose logs are the shipped `logs/full/`.

1. **Audits listed in the release description** ((e) 1, minor). It now says that `AUDIT.md` contains the independent
   audits of versions 1, 2 and 3.
2. **Sources of the partition-rank bounds** ((e) 2). The introduction of `FORMALIZATION.md` now names both forms
   of Paper III, Theorem 1.3 provided by the included modules: `MLNCBridge.PaperIII_Thm13_holds` (finite fields,
   encoding of the Paper IV modules) and `MLNC.thm_pr_ub` (the paper's hypothesis, encoding of the MLNC modules).
3. **Note 19** ((e) 3). Its heading names `PartitionInf.lean`. It says that `pr38`, `pr39`, `pr38_any` and
   `pr39_any` do not depend on the identification of `M(r)`. Its bullets refer explicitly to the bounds on `δ_M`.
4. **`r ≥ 2` in the statements table** ((e) 4). The row of `pr_any_of` now reads `δ_M(r) ≥ c r^α` (`r ≥ 2`).
5. **A long line of the release description** ((e) 5). The line with the two DOIs is broken so that it stays
   within 120 characters once they are filled in.
6. **Universes and `pr_any_of`** ((e) 6). The new section of the release description says `F, a, b : Type` and
   names `pr_any_of`.
7. **Dependencies** ((e) 7). The release description now says that `DEPS.txt` has new entries and new
   dependencies of the axiom-check entry.
8. **Docstrings of `PartitionInf.lean`** ((d) 1). The module docstring lists `deltaM_mlnc_le`. The docstring of
   `pr_any_of` states `CR(M) ≥ 2`, and says that its hypothesis is a bound on `PaperIV.deltaM`.
9. **The summary of `PaperVIII/Main.lean`** ((d) 2). It now mentions `pr38_any`, `pr39_any` (`PartitionInf.lean`)
   and the root of Theorem 1.1 (`Roots1.lean`). The release description lists `PaperVIII/Main.lean` (docstring)
   among the changed files.


---

# Part 5: version 3, second stage

# Audit resolution: Paper VIII, version 3, final sources (the root of Theorem 1.1 and the first-stage fixes)

The audit of the final sources of version 3 found the statements, proofs, build and first-stage fixes correct
(verdict PASS with nits) and raised seven nits. The six that concern documents were applied without a source
change; the remaining one concerns a docstring and is left for the next source change, so that the sources stay
those of the final clean build.

1. **The summary of `PaperVIII/Main.lean`** ((c) 1). Its lead sentence still names only `Coupled39.lean`,
   `Partition.lean` and `Partition39.lean`; its bullets name `pr38_any` and `pr39_any` (`PartitionInf.lean`), and
   its closing sentence names `f1_lt_one_of_lt` without restating it. It is left unchanged for now: changing it
   would require a new clean build. `FORMALIZATION.md` lists every module and statement.
2. **Paper III, Theorem 1.3 in the included modules** ((c) 2). The introduction of `FORMALIZATION.md` now says that
   `MLNCBridge.PaperIII_Thm13_holds` gives Theorem 1.3 (1)–(2) for finite fields, and `MLNC.thm_pr_ub` gives
   Theorem 1.3 (2) under the paper's hypothesis.
3. **Labels in the resolution of the first stage** ((c) 3). The resolution of Part 4 now cites the findings by the
   audit's own labels, (e) 1–7 and (d) 1–2.
4. **The root in "What is formalized"** ((e) 1). The release description now has an item for the root `α₁*`
   (`f1_root`, `f1_root_bounds`).
5. **`pr_any_of`** ((e) 2). The release description now says that `pr_any_of` takes a bound on `δ_M` as a
   hypothesis.
6. **Differences, items 7 and 12** ((e) 3). Item 12 no longer uses `α₀` and `g_j`; it states the paper's
   monotonicity range as `2y² − y − 1 ≤ 1` and mentions the intermediate value theorem on `[1/3, 3/8]`. Item 7
   says "the positive root".
7. **"Not formalized"** ((e) 4). The numerical value of `α₁*` is now a separate item.

## Final check

The final check of the pack and the release files found all checks passed (verdict PASS with nits) and raised seven
nits, none of them required before publication.

1. **Long lines in Part 4 of `AUDIT.md`** (nit 1). They come from replacing a file name by "the release
   description, line(s) …" in the audit text, and are kept as composed.
2. **A statement on line lengths in Part 5** (nit 2) concerns the resolution file of this stage; the composed
   `AUDIT_RESOLUTION.md` also contains the older parts, one of whose lines is longer. Kept: audit texts are not edited.
3. **Line numbers cited in Part 5** (nit 3) refer to the files as they were at the time of the check, as the header
   of `AUDIT.md` says.
4. **Item 1 above** (nit 4) now says that the closing sentence of the `Main.lean` summary, not a bullet, names
   `f1_lt_one_of_lt`.
5. **The header of `AUDIT.md`** (nit 5) now says that the clean build of Part 4 belongs to the first stage of
   version 3, which was not released on its own.
6. **A stray line break in the release description** (nit 6) is removed.
7. **Long titles in `CITATION.cff`** (nit 7) are unchanged from version 2 and kept.


---

# Part 6: version 3, final sources

# Audit resolution: Paper VIII, version 3, final sources (the root `α_{2A}*` and Theorem 1.2 (1))

The audit of the final sources of version 3 found the statements, proofs, changes, build and documents correct
(verdict PASS with nits) and raised eight optional nits. The five that concern documents were applied without a
source change. The three that concern Lean docstrings are left for the next source change, so that the sources stay
those of the final clean build; `FORMALIZATION.md` describes the statements fully.

1. **The module docstring of `Roots2A.lean`** ((a) 1). It is left unchanged. "Not formalized" and "Differences",
   item 13, of `FORMALIZATION.md` say that the uniqueness of `α_{2A}*` is not proved and is not needed.
2. **The summary of `PaperVIII/Main.lean`** ((c) 1, (c) 2). It is left unchanged. The statements table of
   `FORMALIZATION.md` names `f2A_bases_pos` and states the existence claim of Theorem 1.2 (1) (`c = 1/2`, for every
   root), and its rows for `coupled38` say "explicit bound".
3. **Compiler options** ((d) 1). The release description now lists `--threads=1` among the options of the recorded
   build.
4. **"Analytic statements used"** ((e) 1). The statements-table row now reads "analytic statements on `f_{2A}`".
5. **Bases at most `1`** ((e) 2). Note 21 now says that both bases are at most `1` on the ranges used, which the
   comparisons of exponents need.
6. **The constant and the route** ((e) 3). "Differences", item 11, now says that `c(α) = 1/2` replaces the paper's
   `c(α) = R₀^{−α}`, and that the Lean route goes through the explicit bound of Theorem 1.2 (2).
7. **What version 3 adds** ((e) 4). The release description now says that version 3 adds the location of the root
   `α_{2A}*` in Lean and states the existence claim for every such root, while version 2 derived the claim from
   `defect_le39` using the paper's value of `α_{2A}*`.
8. **Part 5 of `AUDIT.md`** (observation). The header of `AUDIT.md` now says that the "final sources" of Part 5 are
   those of the second stage.

## Final check

The final check of the pack and the release files found all checks passed (verdict PASS with nits) and raised three
nits, none of them required before publication.

1. **The header of `AUDIT.md`** (nit 1) now says that each audit is followed by its re-verifications or final
   checks, where there were any (the fixes after Part 4 were checked in Part 5).
2. **Line numbers cited in Part 6** (nit 2) refer to the files as they were at the time of the check, as the header
   of `AUDIT.md` says.
3. **Long lines** (nit 3) in Part 4 of `AUDIT.md` and in `CITATION.cff` are kept, as decided after Part 5.


---

# Part 7: version 4

# Audit resolution: Paper VIII, version 4 (Theorem 1.2 (2) for every `α < α₂*`, the root `α₂*`, Theorem 1.2 (3))

The audit of version 4 found the statements, proofs, unchanged parts, build and documents correct (verdict PASS
with nits) and raised eight optional nits. All of them were applied. The fixes to Lean docstrings change comments
only: with comments and docstrings removed, the final sources are identical to the audited ones. The final sources
were then built again from scratch, and that build is the one shipped in `logs/full/`.

1. **`α_vlo0` in the docstring of `Alpha2U.lean`** ((a) 1). The module docstring now says that, since `v_lo` is
   decreasing on `[1/3, 1/2]`, `α₂*` lies below any zero of `v_lo` there (the paper's `α_vlo0`).
2. **The docstrings of `FinalGen.lean`** ((a) 2). They now call the conditions of `ContraPack` the explicit forms of
   the paper's (11) and (12), with `v_lo ≥ 0` in place of `max(0, ·)`, and the bounds that `finalGen` takes at `u`
   include `0 ≤ B`.
3. **The three docstring nits deferred in version 3** ((c) 1). The title and the docstring of `Roots2A.lean` now
   speak of roots of `f_{2A}(α) = 1/4` and say that uniqueness is not proved. The summary in `Main.lean` now says
   "the explicit bound of Theorem 1.2 (1)" at both places, names `f2A_bases_pos`, gives the form of the existence
   claim of Theorem 1.2 (1) (`c = 1/2`, for every root), and says that the uniqueness of the root is not proved.
4. **Display numbers** ((e) 1). `FORMALIZATION.md` now writes (8), (11) and (12) in place of the labels of the
   paper's LaTeX source.
5. **The labels (L1)–(L7)** ((e) 2). Note 23 now says that the labels are those of the Lean docstrings, that (L7)
   is `L > R` (`lim_L`), and that (L3), `0 < t_eff < 1 − x²`, is not needed; the statements-table row refers to
   note 23, and the docstring of `lim_conds` says the same.
6. **The conditions of `ThrAt`** ((e) 3). Note 24 now groups them correctly: `A ≤ Ā`, `B ≤ B̄`, `t_cap ≤ t̄` and
   the second and third conditions of (8) are strict at `u = 0` and continuous in `u`, while `u < 1/8`,
   `β_R ≥ β̄`, `0 ≤ B` and `(B̄ + t̄) u ≤ X̄` hold for `u ≤ min(1/9, 4ε/3, ε/(B̄ + t̄))`. The statements-table row
   lists `0 ≤ B`.
7. **The extension of `L`** ((e) 4). The release description (in its three places), the statements-table row of
   `FORMALIZATION.md` and the summary in `Main.lean` now say that `L = max(0, v_lo)^α`, the paper's `L` where
   `v_lo ≥ 0`.
8. **Blank lines** ((e) 5). The two blank lines inside the numbered lists of `FORMALIZATION.md` were removed.

## Rebuild

The final sources were built from scratch in the same way as the audited ones: all 176 modules compiled with exit
code 0 and no compiler messages other than the output of the two axiom checks. That output is byte-identical to the
output of the audited build (92 and 161 declarations, each depending only on `propext`, `Classical.choice` and
`Quot.sound`, or on a subset of them). These are the logs shipped in `logs/full/`.

## Final check

The final check of the pack and the release files found all checks passed (verdict PASS with nits) and raised one
minor finding and two nits.

1. **Files changed since version 3** (finding 1, minor). The release description now lists `PaperVIII/Roots2A.lean`
   (docstring) among the version-3 files that changed. Only the release description and the checksums of the release
   files changed; the tarball and the logs are unchanged.
2. **"Theorem 1.2 (2)–(3)" in the summary of `Main.lean`** (finding 2). It is left for the next change of the Lean
   sources; the statements table of `FORMALIZATION.md` says which statements are explicit bounds and which are
   existence claims.
3. **Long lines in Parts 2–4 of `AUDIT.md` and in `AUDIT_RESOLUTION.md`** (finding 3). They are byte-identical to
   version 3 and are kept, as decided before.



---

# Part 8: version 5

# Audit resolution: Paper VIII, version 5 (the roots `α_{2A}*` and `α_vlo0`, and the claims on `L` and `R`)

The audit of version 5 found the statements, proofs, unchanged parts, build and documents correct (verdict PASS with
nits) and raised seven findings, one of them minor. All were applied. The fixes to Lean docstrings change comments
only: with comments and docstrings removed, the final sources are identical to the audited ones. The final sources
were built again from scratch, and that build is the one shipped in `logs/full/`.

1. **`thm12_1_final` over an infinite field** ((a) 1). The docstring of `Roots2B.lean`, the statements-table row and
   Differences item 13 of `FORMALIZATION.md`, and the release description now say that `thm12_1_final` is the
   existence claim of Theorem 1.2 (1) over an infinite field.
2. **`f_{2A}(α) < 1/4`** ((a) 2). The release description now says "for `log₂(6/5) < α < α_{2A}*`".
3. **The summary in `Main.lean`** ((c) 1, minor). Its sentence on the uniqueness of the root of `f_{2A}(α) = 1/4`
   now says that the root is unique (`Roots2B.lean`), in agreement with the paragraph on version 5.
4. **The wording deferred in version 4** ((c) 2). The summary in `Main.lean` now says "the explicit bounds of
   Theorem 1.2 (2)–(3)", "the explicit bound of Theorem 1.2 (2)" and "Theorem 1.2 (3) for the exponents `3/8` and
   `39/100`".
5. **Line lengths** ((e) 1). The two long lines are rewrapped; every non-table line is at most 120 characters after
   filling.
6. **A blank line in the list of notes** ((e) 2). Removed.
7. **The bases in Differences item 13** ((e) 3). The item now names `log a(y)/log y` and `log b(y)/log y` for the two
   bases of `f_{2A}`.

## Rebuild

The final sources were built from scratch in the same way as the audited ones: all 178 modules compiled with exit
code 0 and no compiler messages other than the output of the two axiom checks. That output is byte-identical to the
output of the audited build (106 and 161 declarations, each depending only on `propext`, `Classical.choice` and
`Quot.sound`, or on a subset of them). These are the logs shipped in `logs/full/`.

## Final check

The final check of the pack and the release files found all checks passed (verdict PASS with nits) and raised two
nits, none required before publication.

1. **The header of `AUDIT.md`** (nit 1) now says, as in version 4, that the audit in Part 8 checked the clean build of
   the audited sources, that the final sources differ from them in comments and docstrings only, and that their build
   is checked in the final check of Part 8.
2. **Long lines in Parts 2–4 of `AUDIT.md` and in `AUDIT_RESOLUTION.md`** (nit 2) are byte-identical to version 4 and
   are kept, as decided before.

---

# Part 9: version 6

# Audit resolution: Paper VIII, version 6 (the numerical values of the roots)

The audit of version 6 found the statements, the soundness, the toolkit and the final steps correct
(verdict PASS with nits) and raised four nits. All four are applied. The changes to the Lean files are to comments
and docstrings and to line breaks: with comments, docstrings and whitespace removed, the final sources are identical
to the audited ones.

1. **F1, build provenance.** The whole version 6 tree (the version 5 tree with the six new files and the new
   `DEPS.txt` lines) was built from an empty output directory: 184 of 184 modules compiled with exit code 0, and only
   the three axiom checks print output. The output of `AxiomsCheck/PaperIIIAxioms.lean` and
   `AxiomsCheck/PaperVIIIAxioms.lean` is byte-identical to that of the clean build of version 5, and that of
   `AxiomsCheck/PaperVIIIDecAxioms.lean` lists the 36 new declarations, each depending on `propext`,
   `Classical.choice` and `Quot.sound` only. The final sources are built from scratch again, and that build is the
   one shipped.
2. **F2, "to six decimals".** The module docstrings of `Dec1.lean`, `Dec2A.lean`, `DecVlo.lean` and `Dec2.lean` now
   say that the root "rounded to six decimals is" the printed value, and the docstrings of the four `*_decimal`
   theorems say that the root "rounds to" it. The release description says that each root lies within `5 · 10⁻⁷`
   of the printed value, so it rounds to the printed six decimals, and `FORMALIZATION.md` (statements table and
   Differences, items 12, 13 and 16) uses the same wording.
3. **F3, line lengths.** The four generated files are rewrapped by a tool that only breaks lines inside
   parentheses (outside `(by …)` groups) or after `:=`, `∧` or `≤`, with deeper indentation: every line is now at
   most 110 characters, and the tokens are unchanged (checked by comparing the files with all whitespace removed).
   The rewrapped files compiled with exit code 0 and no messages.
4. **F4, documents.** The version 6 release description and `FORMALIZATION.md` list the four values as formalized
   (new statements-table row, note 30, Differences items 12, 13 and 16), drop them from the lists of what is not
   formalized, give 39 modules for `PaperVIII/` and 184 for the clean build, and list
   `AxiomsCheck/PaperVIIIDecAxioms.lean`.

## Final check

The final check of the pack and the release files found every check passed (verdict PASS with nits) and raised two
minor findings and three nits. All five are applied. The Lean sources, the tarball and the build are unchanged; the
documents, the release description and `logs/full/RESULTS.txt` changed as follows, and the checksum lists were
regenerated.

1. **Note 30 of `FORMALIZATION.md`** (finding 1, minor) now says that the two rational points are one millionth
   apart.
2. **The header of `NOVELTY.md`** (finding 2, minor) now gives the date and the keywords of the search made for
   version 6, after those of the earlier searches.
3. **The phrase of finding 3** no longer occurs in `FORMALIZATION.md`: the seven table cells now list the arguments
   alone, under the column heading "Inputs taken as arguments". The occurrences in Part 1 of `AUDIT.md`, the record of
   an earlier audit, and in the included Paper III file, which stays byte-identical, are kept.
4. **Line widths** (finding 4). The three lines are rewrapped; outside tables, no line of the documents added for
   version 6 is longer than 120 characters.
5. **The end-of-job marker** (finding 5) is dropped from `logs/full/RESULTS.txt` when the logs are sanitized.

---

# Part 10: version 7

# Audit resolution: Paper VIII, version 7 (Lemma 2.1 in the paper's explicit form)

The audit of version 7 found the statement, the soundness evidence and the definitions correct (verdict PASS with
nits) and raised one minor finding and five nits. F1–F4 are applied; F5 and F6, both marked optional, are not taken,
for the reasons below. The changes to the Lean file are to two docstrings and one line break: with comments,
docstrings and whitespace removed, the final source is identical to the audited one.

1. **F1, the documents (minor).** `FORMALIZATION.md`: a new statements-table row for Lemma 2.1 (1)–(3) in the
   paper's explicit form (`exists_twoSided_point`, `twoSided_blocks`, with `blocks_Q`, `blocks_R`, `blocks_shared`,
   `blockForm_Q`, `blockForm_R`; inputs: none, infinite field; it names `nfMat` and the block readers); a pointer in
   note 2 to a new note 31 (the construction `U = diag(I, U₂) U₁`, the zero blocks and (3) from `higher_id` on
   `Q̃(L)` and on the column-swapped `R̃(L)`, the shared block from `polarize`, and the zero block below it, the
   paper's `R_top,2 = 0`, from `higher_id`); Differences, item 1, now describes both forms (infinite field, no size
   conditions, linear equivalences, the partition `r_Q | r_R | ε` in the index type, the block readers); the
   Lemma 2.1 item is removed from "Not formalized"; the counts are 40 modules under `PaperVIII/`, four axiom-check
   files (the new one with 24 theorems) and 186 modules in the clean build. The release description: the Lemma 2.1
   item, the "Not formalized" list, both module counts, "four axiom-check files" and the lists in the build and
   verify instructions, and a section "What is new in version 7". `NOVELTY.md`: "Lemma 2.1 (1)–(3)", and a bullet
   for version 7.
2. **F2, the `coordU` docstring.** Now: "`U v = ((eW₀ v)₁, U2⁻¹ (eW₀ v)₂)`, i.e. the paper's `U = diag(I, U₂) U₁`
   with `U₁ = eW₀` and `U₂ = U2⁻¹`".
3. **F3, the module docstring.** Now: "`TwoSided.lean` proves Lemma 2.1 (1)–(2) in coordinate-free form".
4. **F4, build and `DEPS.txt`.** The version 7 tree has the two new files and two new `DEPS.txt` lines; it was built
   from an empty output directory (186 of 186 modules with exit code 0; only the four axiom checks print, and the
   output of the three existing ones is byte-identical to version 6). The final source is built from scratch again,
   and that build is the one shipped.
5. **F5, the sizes (optional, not taken).** `rQ + a = card n` and `rR + b' = card m` follow from the types of `V_Q`
   and `W_R` (linear equivalences between `K^{r_Q + a}` and `K^n`, resp. `K^m` and `K^{r_R + b'}`), as the audit
   notes; the statement already gives `r_Q + r_R + ε = r`.
6. **F6, duplication and naming (optional, not taken).** `nfMat` is needed for index types that are not of the form
   `Fin k ⊕ Fin p` (the record's `nfLin` requires that form); `nf_base` is the base-point identity for a single
   linear map, where the record's `nfLin_base` is stated for a map-valued function at a point; `blkQQ` of Paper VII
   lives in a different namespace, so there is no clash.

## Final check

The final check of the pack and the release description found every check passed (verdict PASS with nits) and raised
three nits. All three are applied; the Lean sources, the tarball and the build are unchanged.

1. **`nfMat`** (nit 1). The statements-table row of `FORMALIZATION.md` and note 31 now name `nfMat` (`nfMat Φ e₁ e₂ B`
   is the matrix of `e₂ ∘ Φ(B) ∘ e₁`) and say that `U Q(B) V_Q` and `W_R R(B) U⁻¹` are written with it; the row also
   names the block readers.
2. **"24 declarations"** (nit 2). `FORMALIZATION.md` now says that the check files of versions 6 and 7 print the
   axioms of the 36, resp. 24, theorems added in those versions (the modules also add definitions).
3. **The reason given for `nf_base`** (nit 3). The resolution of F6 now says that `nf_base` is the base-point identity
   for a single linear map, where the record's `nfLin_base` is stated for a map-valued function at a point.
