import Bridge.Iface
import MLNC.PrConvAux

/-!
# Encoding an `𝓜_d`-matrix of polynomials by its coefficient array

For an `𝓜_d`-matrix `M` (Paper IV's `IsMdMatrix`: every entry has mode degree `1` in every mode) put
`A x y j :=` the coefficient of `x^j = ∏_i x_{i, j_i}` in `M x y`. A monomial with mode degree `1` in every mode is
some `x^j`, so an `𝓜_d` polynomial is determined by its coefficients at the `x^j`; hence
`M x y = ∑_j A x y j · x^j`, which is the generic matrix of `A`. This gives `CR M = CR A` and, evaluating,
`MRk M = MRk A`. A partition-rank decomposition `A = ∑_l P_l`, `P_l = u_l(j|_{S_l}) v_l(j|_{S_l^c})`, yields
`M = ∑_l U_l V_lᵀ` with `U_l = ∑_{j_S} u_l(j_S) x^{j_S}` multilinear in `S_l` and `V_l` in the complement.
-/

namespace MLNCBridge

open MvPolynomial Finset Matrix MLNC.CR MLNC.PrUb

variable {F : Type} [Field F] {d : ℕ} {n : Fin d → ℕ}

/-! ### Monomials of `𝓜_d` polynomials -/

theorem weight_modeWt (i : Fin d) (m : PaperIV.Var n →₀ ℕ) :
    Finsupp.weight (PaperIV.modeWt i) m = degI i m := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ fun v => by simp, degI]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [PaperIV.modeWt, smul_eq_mul]
  split_ifs <;> simp

theorem exists_mono_of_degI (m : Var n →₀ ℕ) (h : ∀ i, degI i m = 1) : ∃ j, m = mono j := by
  have hk : ∀ i, ∃ k, m ⟨i, k⟩ ≠ 0 := by
    intro i
    have hi := h i
    rw [degI_eq_sum] at hi
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ k : Fin (n i), m ⟨i, k⟩ ≠ 0)
    exact ⟨k, hk⟩
  choose j hj using hk
  refine ⟨j, ?_⟩
  ext ⟨i, k⟩
  have hsum := h i
  rw [degI_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (j i))] at hsum
  have hji := hj i
  by_cases hkj : k = j i
  · subst hkj
    simp only [mono_apply, ite_true]
    omega
  · have hle : m ⟨i, k⟩ ≤ ∑ x ∈ univ.erase (j i), m ⟨i, x⟩ :=
      Finset.single_le_sum (f := fun x => m ⟨i, x⟩) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.2 ⟨hkj, Finset.mem_univ k⟩)
    rw [mono_apply, ite_eq_right hkj]
    omega

theorem exists_mono_of_coeff {φ : MvPolynomial (PaperIV.Var n) F} (hφ : PaperIV.IsMultilinOn univ φ)
    {m : PaperIV.Var n →₀ ℕ} (hm : φ.coeff m ≠ 0) : ∃ j, m = mono j := by
  refine exists_mono_of_degI m fun i => ?_
  have := hφ i hm
  rw [weight_modeWt] at this
  simpa using this

/-- An `𝓜_d` polynomial is determined by its coefficients at the monomials `x^j`. -/
theorem ext_mono {f g : MvPolynomial (PaperIV.Var n) F} (hf : PaperIV.IsMultilinOn univ f)
    (hg : PaperIV.IsMultilinOn univ g) (h : ∀ j, f.coeff (mono j) = g.coeff (mono j)) : f = g := by
  ext m
  by_cases hm : ∃ j, m = mono j
  · obtain ⟨j, rfl⟩ := hm
    exact h j
  · have h1 : f.coeff m = 0 := by
      by_contra h1
      exact hm (exists_mono_of_coeff hf h1)
    have h2 : g.coeff m = 0 := by
      by_contra h2
      exact hm (exists_mono_of_coeff hg h2)
    rw [h1, h2]

theorem isMultilinOn_sum_monoP {P : Fin d → Prop} {inst : DecidablePred P}
    {instF : Fintype ((i : {i // P i}) → Fin (n i))} (T : Finset (Fin d))
    (hPT : ∀ i, P i ↔ i ∈ T) (c : ((i : {i // P i}) → Fin (n i)) → F) :
    PaperIV.IsMultilinOn T (∑ js, monomial (monoP P js) (c js) : MvPolynomial (PaperIV.Var n) F) := by
  intro i
  refine IsWeightedHomogeneous.sum _ _ _ fun js _ => isWeightedHomogeneous_monomial _ _ _ ?_
  rw [weight_modeWt, degI_monoP]
  by_cases h : P i
  · rw [ite_eq_left h, ite_eq_left ((hPT i).1 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((hPT i).2 h')]

theorem isMultilinOn_sum_mono (c : ((i : Fin d) → Fin (n i)) → F) :
    PaperIV.IsMultilinOn univ (∑ j, monomial (mono j) (c j) : MvPolynomial (PaperIV.Var n) F) := by
  intro i
  refine IsWeightedHomogeneous.sum _ _ _ fun j _ => isWeightedHomogeneous_monomial _ _ _ ?_
  rw [weight_modeWt, degI_mono]
  simp

theorem coeff_sum_monoP {P : Fin d → Prop} {inst₁ inst₂ : DecidablePred P}
    {instF : Fintype ((i : {i // P i}) → Fin (n i))} (c : ((i : {i // P i}) → Fin (n i)) → F)
    (js : (i : {i // P i}) → Fin (n i)) :
    (∑ js', monomial (@monoP d n P inst₁ js') (c js') : MvPolynomial (PaperIV.Var n) F).coeff
      (@monoP d n P inst₂ js) = c js := by
  classical
  obtain rfl : inst₁ = inst₂ := Subsingleton.elim _ _
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single js]
  · simp
  · intro js' _ h
    exact ite_eq_right fun h' => h (monoP_injective _ h')
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem coeff_sum_mono (c : ((i : Fin d) → Fin (n i)) → F) (j : (i : Fin d) → Fin (n i)) :
    (∑ j', monomial (mono j') (c j') : MvPolynomial (PaperIV.Var n) F).coeff (mono j) = c j := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ h
    exact ite_eq_right fun h' => h (mono_injective h')
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### The coefficient array -/

variable {a b : Type}

theorem entry_eq {M : Matrix a b (MvPolynomial (PaperIV.Var n) F)} (hM : PaperIV.IsMdMatrix M)
    (A : MLNC.MdMatrix F n a b) (hA : ∀ x y j, A x y j = (M x y).coeff (mono j)) (x : a) (y : b) :
    M x y = ∑ j, C (A x y j) * ∏ i, X ⟨i, j i⟩ := by
  simp only [monomial_mono]
  refine ext_mono (hM x y) (isMultilinOn_sum_mono _) fun j => ?_
  rw [coeff_sum_mono, hA]

theorem exists_decomp [Fintype a] [DecidableEq a] (A : MLNC.MdMatrix F n a b) :
    ∃ R, ∃ P : Fin R → MLNC.MdMatrix F n a b, (∀ l, MLNC.IsPR1 (P l)) ∧ A = ∑ l, P l := by
  let e := (Fintype.equivFin a).symm
  refine ⟨Fintype.card a, fun l x y j => if x = e l then A x y j else 0, fun l => ?_, ?_⟩
  · refine ⟨∅, fun x _ => if x = e l then 1 else 0, fun y j' => A (e l) y fun i => j' ⟨i, Finset.notMem_empty i⟩,
      ?_⟩
    intro x y j
    by_cases h : x = e l
    · subst h
      simp
    · simp [h]
  · funext x y j
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single (e.symm x)]
    · simp
    · intro l _ hl
      rw [ite_eq_right]
      intro h
      exact hl (by rw [h, Equiv.symm_apply_apply])
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem cr_eq [Fintype b] (M : Matrix a b (MvPolynomial (PaperIV.Var n) F)) (A : MLNC.MdMatrix F n a b)
    (hE : ∀ x y, M x y = ∑ j, C (A x y j) * ∏ i, X ⟨i, j i⟩) : PaperIV.CR M = MLNC.commRank A := by
  have hG : MLNC.generic A =
      M.map (algebraMap (MvPolynomial (PaperIV.Var n) F) (FractionRing (MvPolynomial (PaperIV.Var n) F))) := by
    ext x y
    exact congrArg (algebraMap (MvPolynomial (PaperIV.Var n) F) (FractionRing (MvPolynomial (PaperIV.Var n) F)))
      (hE x y).symm
  unfold PaperIV.CR MLNC.commRank
  rw [hG]

theorem evalAt_eq (M : Matrix a b (MvPolynomial (PaperIV.Var n) F)) (A : MLNC.MdMatrix F n a b)
    (hE : ∀ x y, M x y = ∑ j, C (A x y j) * ∏ i, X ⟨i, j i⟩) (x : (i : Fin d) → Fin (n i) → F) :
    MLNC.evalAt A x = M.map (eval fun v => x v.1 v.2) := by
  ext x' y'
  show ∑ j, A x' y' j * ∏ i, x i (j i) = eval (fun v => x v.1 v.2) (M x' y')
  rw [hE x' y']
  simp only [map_sum, map_mul, eval_C, map_prod, eval_X]

theorem mrk_eq [Fintype F] [DecidableEq F] [Fintype b] (M : Matrix a b (MvPolynomial (PaperIV.Var n) F))
    (A : MLNC.MdMatrix F n a b) (hE : ∀ x y, M x y = ∑ j, C (A x y j) * ∏ i, X ⟨i, j i⟩) :
    PaperIV.MRk M = MLNC.maxRank A := by
  have hbdd : BddAbove (Set.range fun x : (i : Fin d) → Fin (n i) → F => (MLNC.evalAt A x).rank) :=
    ⟨Fintype.card b, by
      rintro _ ⟨x, rfl⟩
      exact Matrix.rank_le_card_width _⟩
  unfold PaperIV.MRk MLNC.maxRank
  apply le_antisymm
  · refine Finset.sup_le fun p _ => ?_
    have h1 : PaperIV.rankAt M p = (MLNC.evalAt A fun i k => p ⟨i, k⟩).rank := by
      rw [evalAt_eq M A hE]
      rfl
    rw [h1]
    exact le_csSup hbdd ⟨_, rfl⟩
  · refine csSup_le ⟨_, ⟨fun _ _ => 0, rfl⟩⟩ ?_
    rintro _ ⟨x, rfl⟩
    show (MLNC.evalAt A x).rank ≤ _
    rw [evalAt_eq M A hE]
    exact Finset.le_sup (f := fun p => PaperIV.rankAt M p) (Finset.mem_univ fun v : PaperIV.Var n => x v.1 v.2)

theorem entry_sum (M : Matrix a b (MvPolynomial (PaperIV.Var n) F)) (hM : PaperIV.IsMdMatrix M)
    (A : MLNC.MdMatrix F n a b) (hA : ∀ x y j, A x y j = (M x y).coeff (mono j)) {R : ℕ}
    (P : Fin R → MLNC.MdMatrix F n a b) (hPsum : A = ∑ l, P l) (S : Fin R → Finset (Fin d))
    (u : (l : Fin R) → a → ((i : {i // i ∈ S l}) → Fin (n i)) → F)
    (v : (l : Fin R) → b → ((i : {i // i ∉ S l}) → Fin (n i)) → F)
    (huv : ∀ l x y j, P l x y j = u l x (fun i => j i) * v l y (fun i => j i))
    (hU : ∀ l x, PaperIV.IsMultilinOn (S l)
      (∑ js, monomial (monoP (· ∈ S l) js) (u l x js) : MvPolynomial (PaperIV.Var n) F))
    (hV : ∀ l y, PaperIV.IsMultilinOn (univ \ S l)
      (∑ js, monomial (monoP (· ∉ S l) js) (v l y js) : MvPolynomial (PaperIV.Var n) F)) (x : a) (y : b) :
    M x y = ∑ l, (∑ js, monomial (monoP (· ∈ S l) js) (u l x js)) *
      (∑ js, monomial (monoP (· ∉ S l) js) (v l y js)) := by
  have hmul : PaperIV.IsMultilinOn univ (∑ l, (∑ js, monomial (monoP (· ∈ S l) js) (u l x js)) *
      (∑ js, monomial (monoP (· ∉ S l) js) (v l y js)) : MvPolynomial (PaperIV.Var n) F) := by
    intro i
    refine IsWeightedHomogeneous.sum _ _ _ fun l _ => ?_
    have h := (hU l x i).mul (hV l y i)
    convert h using 1
    by_cases hi : i ∈ S l <;> simp [hi]
  refine ext_mono (hM x y) hmul fun j => ?_
  rw [← hA, coeff_sum]
  have hAj : A x y j = ∑ l, P l x y j := by
    rw [hPsum]
    simp only [Finset.sum_apply]
  rw [hAj]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coeff_mono_mul (S l) _ _ (fun m hm i => by
    have := hU l x i hm
    rwa [weight_modeWt] at this), coeff_sum_monoP, coeff_sum_monoP, huv]

theorem pr_of_decomp (M : Matrix a b (MvPolynomial (PaperIV.Var n) F)) (hM : PaperIV.IsMdMatrix M)
    (A : MLNC.MdMatrix F n a b) (hA : ∀ x y j, A x y j = (M x y).coeff (mono j)) (R : ℕ)
    (P : Fin R → MLNC.MdMatrix F n a b) (hP1 : ∀ l, MLNC.IsPR1 (P l)) (hPsum : A = ∑ l, P l) :
    PaperIV.HasPRDecomp M R := by
  have hP1' : ∀ l, ∃ (S : Finset (Fin d)) (u : a → ((i : {i // i ∈ S}) → Fin (n i)) → F)
      (v : b → ((i : {i // i ∉ S}) → Fin (n i)) → F),
      ∀ x y j, P l x y j = u x (fun i => j i) * v y (fun i => j i) := hP1
  choose S u v huv using hP1'
  have hU : ∀ l x, PaperIV.IsMultilinOn (S l)
      (∑ js, monomial (monoP (· ∈ S l) js) (u l x js) : MvPolynomial (PaperIV.Var n) F) :=
    fun l x => isMultilinOn_sum_monoP (S l) (fun _ => Iff.rfl) _
  have hV : ∀ l y, PaperIV.IsMultilinOn (univ \ S l)
      (∑ js, monomial (monoP (· ∉ S l) js) (v l y js) : MvPolynomial (PaperIV.Var n) F) :=
    fun l y => isMultilinOn_sum_monoP (univ \ S l) (fun _ => by simp) _
  refine ⟨S, fun l x => ∑ js, monomial (monoP (· ∈ S l) js) (u l x js),
    fun l y => ∑ js, monomial (monoP (· ∉ S l) js) (v l y js), hU, hV, ?_⟩
  refine Matrix.ext fun x y => ?_
  rw [Matrix.sum_apply]
  simp only [vecMulVec_apply]
  exact entry_sum M hM A hA P hPsum S u v huv hU hV x y

/-- **Encoding**: the coefficient array has the same commutative rank and max-rank, and gives a
partition-rank decomposition of `M` with `PR(A)` terms. -/
theorem encode : stmt_encode := by
  intro F _ _ _ d n a b _ _ _ _ M hM
  obtain ⟨A, hA⟩ : ∃ A : MLNC.MdMatrix F n a b, ∀ x y j, A x y j = (M x y).coeff (mono j) :=
    ⟨fun x y j => (M x y).coeff (mono j), fun _ _ _ => rfl⟩
  have hE := entry_eq hM A hA
  obtain ⟨P, hP1, hPsum⟩ := Nat.sInf_mem (exists_decomp A)
  exact ⟨A, cr_eq M A hE, mrk_eq M A hE, pr_of_decomp M hM A hA _ P hP1 hPsum⟩

end MLNCBridge
