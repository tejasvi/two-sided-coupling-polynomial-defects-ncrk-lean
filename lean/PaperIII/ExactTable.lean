module

public import PaperIII.AnyField
public import PaperIII.TableLowerC

/-!
# Paper III, Theorem 1.2 (1): the exact table `M(0..8)`

* `H12_eq_Mtable` — `H₁₂(r) = M(r)` for `r ≤ 8`, with `Mtable = (0, 1, 3, 4, 6, 7, 10, 11, 13)`.
* `exact_table` — both halves of the exact table: over every field `F`, a matrix space `L` over `F` with
  `crk(L) = r ≤ 8` (over `F̄`) has `ncrk_F(L) ≤ M(r)` (`ncrk_le_H12_anyField`); and over every field `K` some
  matrix space has `crk = r` and `ncrk = M(r)` (`thm12_1_lower`). At `r = 6` this is `Δ(6) = 2 · 6 − 10 = 2`,
  so the threshold `r = 7` of `Δ(r) ≥ 3` is exact.
-/

@[expose] public section

namespace PaperIII

/-- `H₁₂(r) = M(r)` for `r ≤ 8`. -/
theorem H12_eq_Mtable (r : Fin 9) : H12 r = Mtable r := by
  fin_cases r <;> decide

/-- **Theorem 1.2 (1), the exact table `M(0..8)`:** the upper bound `ncrk_F(L) ≤ M(r)` over every field, for
`r = crk(L)` over `F̄`, and its attainment over every field. -/
theorem exact_table (r : Fin 9) :
    (∀ (F : Type*) [Field F] {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
      (L : Submodule F (Matrix p q F)), crk (bc (AlgebraicClosure F) L) = r → ncrk L ≤ Mtable r) ∧
    (∀ (K : Type*) [Field K], ∃ (p q : ℕ) (L : Submodule K (Matrix (Fin p) (Fin q) K)),
      crk L = r ∧ ncrk L = Mtable r) := by
  refine ⟨fun F _ p q _ _ _ _ L hL => ?_, fun K _ => thm12_1_lower K r⟩
  have h := ncrk_le_H12_anyField F L
  rw [hL, H12_eq_Mtable] at h
  exact h

end PaperIII

end
