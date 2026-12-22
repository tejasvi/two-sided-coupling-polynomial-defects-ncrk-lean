# Novelty check: Lean formalization of Paper VIII, Lemma 2.1, Theorem 1.1 and Theorem 1.2

Date: 2026-12-22 (repeated for this version, version 5). Method: keyword-only web searches (Lean 4, Mathlib,
non-commutative rank, commutative rank, rank gap, polynomial defect, slice rank, partition rank, compression,
matrix spaces). No statement of the paper was typed into a search.

- The results formalized here are proved by hand in Paper VIII (Zenodo `10.5281/zenodo.25503975`):
  - Lemma 2.1 (1)–(2), the simultaneous two-sided canonical form;
  - Theorem 1.1 (1)–(2): `M(r), SR_F(T) ≤ 2r − c(α) r^α` for `α < α₁*`, and `≤ 2r − (3/4) r^{1/3}`; and the
    existence and uniqueness of the root `α₁*`;
  - the explicit bounds of Theorem 1.2 (1)–(2): `M(r), SR_F(T) ≤ 2r − (2/3) r^{3/8}` and
    `≤ 2r − (1/2) r^{39/100}`; and the existence claim of Theorem 1.2 (1), with the location of the root
    `α_{2A}*`;
  - the existence claim of Theorem 1.2 (2): `M(r), SR_F(T) ≤ 2r − c(α) r^α` with `c(α) ∈ (0, 1]` for every
    `0 < α < α₂*`, with the existence, location and uniqueness of the root `α₂*`;
  - the existence and uniqueness of the roots `α_{2A}*` and `α_vlo0` of Theorem 1.2, `α₂* < α_vlo0`, and the
    claims on `L` and `R` of the proof of Theorem 1.2 (2);
  - Theorem 1.2 (3): `δ_M(r) ≥ c(α) r^α` for every `0 < α < α₂*`, and the partition-rank bounds over a field
    `F` that is infinite or has `MRk_F(M) = r`, for the exponents `3/8` and `39/100` and, with defect
    `c(α) r^α`, for every `0 < α < α₂*`.

  All are proved with no named input. The bound `2r − (1/2) r^{3/8}` is also proved by a second route. The
  first inequality of the cited Paper VI, Lemma 3.1 (1), in a residual form that implies it, is also proved
  here. The master step, the chains of Paper VII, Section 3, and the proof of `δ_M(r) ≥ c r^α` are adaptations
  of proofs of the Paper VII Lean record. The originals of the master step and of the chains are in the included
  modules of that record; that of the `δ_M` proof is in its module `PaperVII/PolyGeneral.lean`, which is not
  included.
- Our searches found no Lean formalization of results on the gap between commutative and non-commutative
  rank beyond the formalizations of other papers of this series, in particular of results of Paper III
  and Paper VII, which this package builds on.
- Mathlib (commit `56a00585`) contains matrix rank, linear maps, real powers and convexity. It does not define
  commutative rank, compressions, minimal compression size, slice rank or partition rank, and does not contain
  these results.
