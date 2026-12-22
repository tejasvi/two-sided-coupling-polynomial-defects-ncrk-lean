# Novelty check: Lean formalization of Paper VIII, Lemma 2.1 and Theorem 1.1 (2)

Date: 2026-12-21. Method: keyword-only web searches (Lean 4, Mathlib, non-commutative rank, commutative
rank, rank gap, polynomial defect, compression, matrix spaces). No statement of the paper was typed into a
search.

- The results formalized here are proved by hand in Paper VIII (Zenodo `10.5281/zenodo.25503975`): Lemma 2.1 (1)–(2)
  (the simultaneous two-sided canonical form) and Theorem 1.1 (2) (`M(r), SR_F(T) ≤ 2r − (3/4) r^{1/3}`). The first
  inequality of the cited Paper VI, Lemma 3.1 (1), in a residual form that implies it, is also proved here.
- Our searches found no Lean formalization of results on the gap between commutative and non-commutative
  rank beyond the formalizations of other papers of this series, in particular of results of Paper III,
  which this package builds on.
- Mathlib (commit `56a00585`) contains matrix rank, linear maps and real powers. It does not define
  commutative rank, compressions, minimal compression size or slice rank, and does not contain these results.
