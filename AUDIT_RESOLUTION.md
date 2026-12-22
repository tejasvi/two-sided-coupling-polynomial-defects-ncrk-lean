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
