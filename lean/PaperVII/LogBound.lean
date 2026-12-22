/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperVII.LogArith

/-!
# Theorem 1.2(1): the integer contradiction of the even case

`even_contra` is the paper's case analysis on `m = ⌊log₂ k⌋` (cases `m = 4, 5, 6` and `m ≥ 7`). Its inputs are the
inequalities produced by Proposition 2.2 in the even case of the proof of Theorem 1.2(1). Each case is reduced to a
linear statement about the values `uₓ = Ulog x` (`case_m4` … `case_big`), which `omega` checks.
-/

open scoped BigOperators Matrix
open Module TensorRanksII PaperIV PaperVI

namespace PaperVII

lemma Ulog_cases (c : ℕ) : (c = 0 ∧ Ulog c = 0) ∨ (1 ≤ c ∧ c ≤ 3 ∧ Ulog c + 1 ≤ 2 * c ∧ Ulog c ≤ 4) ∨
    (4 ≤ c ∧ Ulog c + 2 ≤ 2 * c) := by
  have hs := Ulog_small
  rcases Nat.lt_or_ge c 4 with h | h
  · interval_cases c <;> omega
  · exact Or.inr (Or.inr ⟨h, Ulog_def_small.2.1 h⟩)

/-- The linear core shared by all cases: the hypotheses of `even_contra`, with `Ulog` values as variables. -/
def EvenCore (k m rQQ a b σ c12' c21' ur us uc ua : ℕ) : Prop :=
  m < k ∧ k - m ≤ ur ∧ k - m < a + b ∧ a + b ≤ us ∧ rQQ ≤ k ∧ 2 * (k - b) + 2 * σ ≤ k + a ∧ b ≤ k ∧
    c12' + c21' ≤ σ ∧ σ ≤ rQQ ∧ rQQ ≤ (k - b) + σ + c21' ∧ ur ≤ 2 * rQQ ∧ us ≤ 2 * (k - rQQ) ∧
    (0 < k - b → 2 * k - m < k + uc + ua) ∧
    ((c12' = 0 ∧ uc = 0) ∨ (1 ≤ c12' ∧ c12' ≤ 3 ∧ uc + 1 ≤ 2 * c12' ∧ uc ≤ 4) ∨
      (4 ≤ c12' ∧ uc + 2 ≤ 2 * c12')) ∧
    (((k - b) + σ + c21' - rQQ = 0 ∧ ua = 0) ∨
      (1 ≤ (k - b) + σ + c21' - rQQ ∧ (k - b) + σ + c21' - rQQ ≤ 3 ∧
        ua + 1 ≤ 2 * ((k - b) + σ + c21' - rQQ) ∧ ua ≤ 4) ∨
      (4 ≤ (k - b) + σ + c21' - rQQ ∧ ua + 2 ≤ 2 * ((k - b) + σ + c21' - rQQ)))

lemma case_m4 {k rQQ a b σ c12' c21' ur us uc ua : ℕ} (h : EvenCore k 4 rQQ a b σ c12' c21' ur us uc ua)
    (hk : 16 ≤ k) (hk2 : k < 32)
    (g1 : (rQQ = 8 ∧ ur = 13) ∨ (9 ≤ rQQ ∧ ur + 4 ≤ 2 * rQQ) ∨ (rQQ = 10 ∧ ur = 17))
    (g2 : (k - rQQ = 8 ∧ us = 13) ∨ (9 ≤ k - rQQ ∧ us + 4 ≤ 2 * (k - rQQ)) ∨ (k - rQQ = 10 ∧ us = 17)) :
    False := by
  obtain ⟨-, hA, hB, hB2, hrk, hC, hbk, hF, hσ, harg, -, -, hD, hc1, hc2⟩ := h
  have hb : 0 < k - b := by omega
  have := hD hb
  omega

lemma case_m5 {k rQQ a b σ c12' c21' ur us uc ua : ℕ} (h : EvenCore k 5 rQQ a b σ c12' c21' ur us uc ua)
    (g1 : ur + 4 ≤ 2 * rQQ) (g2 : us + 4 ≤ 2 * (k - rQQ)) : False := by
  obtain ⟨-, hA, hB, hB2, hrk, hC, hbk, hF, hσ, harg, -, -, hD, hc1, hc2⟩ := h
  have hb : 0 < k - b := by omega
  have := hD hb
  omega

lemma case_m6a {k rQQ a b σ c12' c21' ur us uc ua : ℕ} (h : EvenCore k 6 rQQ a b σ c12' c21' ur us uc ua)
    (g1 : ur + 5 ≤ 2 * rQQ) (g2 : us + 5 ≤ 2 * (k - rQQ)) : False := by
  obtain ⟨-, hA, hB, hB2, hrk, hC, hbk, hF, hσ, harg, -, -, hD, hc1, hc2⟩ := h
  have hb : 0 < k - b := by omega
  have := hD hb
  omega

lemma case_m6b {a b σ c12' c21' uc ua : ℕ} (h : EvenCore 64 6 31 a b σ c12' c21' 58 61 uc ua) : False := by
  obtain ⟨-, hA, hB, hB2, hrk, hC, hbk, hF, hσ, harg, -, -, hD, hc1, hc2⟩ := h
  have hb : 0 < 64 - b := by omega
  have := hD hb
  omega

lemma case_big {k m rQQ a b σ c12' c21' ur us uc ua : ℕ} (h : EvenCore k m rQQ a b σ c12' c21' ur us uc ua)
    (hm7 : 7 ≤ m) (g1 : ur + (m - 2) ≤ 2 * rQQ) (g2 : us + (m - 2) ≤ 2 * (k - rQQ))
    (g3 : (ur + (m - 1) ≤ 2 * rQQ) ∨ (us + (m - 1) ≤ 2 * (k - rQQ))) : False := by
  obtain ⟨hmk, hA, hB, hB2, hrk, hC, hbk, hF, hσ, harg, -, -, hD, hc1, hc2⟩ := h
  have hb : 0 < k - b := by omega
  have := hD hb
  omega

/-- **The integer contradiction of the even case** (proof of Theorem 1.2(1)). -/
theorem even_contra {k rQQ a b σ c12' c21' : ℕ} (hk : 16 ≤ k)
    (hA : k - Nat.log 2 k ≤ Ulog rQQ) (hB : k - Nat.log 2 k < a + b) (hB2 : a + b ≤ Ulog (k - rQQ))
    (hrk : rQQ ≤ k) (hC : 2 * (k - b) + 2 * σ ≤ k + a) (hbk : b ≤ k) (hF : c12' + c21' ≤ σ)
    (hσ : σ ≤ rQQ) (harg : rQQ ≤ (k - b) + σ + c21')
    (hD : 0 < k - b → Ulog k < k + Ulog c12' + Ulog ((k - b) + σ + c21' - rQQ)) : False := by
  set m := Nat.log 2 k with hmdef
  have hUk : Ulog k = 2 * k - m := Ulog_of_ge hk
  have hmk : m < k := log_lt_self (by omega)
  have hm4 : 4 ≤ m := four_le_log hk
  have hpow1 : 2 ^ m ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hpow2 : k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hcore : EvenCore k m rQQ a b σ c12' c21' (Ulog rQQ) (Ulog (k - rQQ)) (Ulog c12')
      (Ulog ((k - b) + σ + c21' - rQQ)) :=
    ⟨hmk, hA, hB, hB2, hrk, hC, hbk, hF, hσ, harg, Ulog_le_two_mul _, Ulog_le_two_mul _,
      fun hb => by rw [← hUk]; exact hD hb, Ulog_cases _, Ulog_cases _⟩
  rcases Nat.lt_or_ge m 7 with hm7 | hm7
  · have hcases : m = 4 ∨ m = 5 ∨ m = 6 := by omega
    have hs := Ulog_small
    have hv := Ulog_values
    rcases hcases with h4 | h5 | h6
    · rw [h4] at hpow1 hpow2 hcore
      norm_num at hpow1 hpow2
      have hr8 : 8 ≤ rQQ := by
        have : Ulog 7 < Ulog rQQ := by omega
        have := Ulog_lt_iff.mp this; omega
      have hk8 : 8 ≤ k - rQQ := by
        have : Ulog 7 < Ulog (k - rQQ) := by omega
        have := Ulog_lt_iff.mp this; omega
      refine case_m4 hcore hk (by omega) ?_ ?_
      · rcases Nat.lt_or_ge rQQ 9 with h | h
        · left; have e : rQQ = 8 := by omega
          rw [e]; exact ⟨rfl, hs.2.2.2.2.2.2.2.2.1⟩
        · by_cases h10 : rQQ = 10
          · right; right; rw [h10]; exact ⟨rfl, hs.2.2.2.2.2.2.2.2.2.2.1⟩
          · right; left; exact ⟨h, Ulog_def_small.2.2.2 h h10⟩
      · rcases Nat.lt_or_ge (k - rQQ) 9 with h | h
        · left; have e : k - rQQ = 8 := by omega
          rw [e]; exact ⟨rfl, hs.2.2.2.2.2.2.2.2.1⟩
        · by_cases h10 : k - rQQ = 10
          · right; right; rw [h10]; exact ⟨rfl, hs.2.2.2.2.2.2.2.2.2.2.1⟩
          · right; left; exact ⟨h, Ulog_def_small.2.2.2 h h10⟩
    · rw [h5] at hpow1 hpow2 hcore
      norm_num at hpow1 hpow2
      have hr16 : 16 ≤ rQQ := by
        have : Ulog 15 < Ulog rQQ := by omega
        have := Ulog_lt_iff.mp this; omega
      have hk16 : 16 ≤ k - rQQ := by
        have : Ulog 15 < Ulog (k - rQQ) := by omega
        have := Ulog_lt_iff.mp this; omega
      exact case_m5 hcore (Ulog_def_small.2.2.2 (by omega) (by omega))
        (Ulog_def_small.2.2.2 (by omega) (by omega))
    · rw [h6] at hpow1 hpow2 hcore
      norm_num at hpow1 hpow2
      have hk32 : 32 ≤ k - rQQ := by
        by_contra hc
        have : Ulog (k - rQQ) ≤ Ulog 31 := Ulog_le_iff.mpr (by omega)
        omega
      have g2 := Ulog_def_ge (j := 5) (by norm_num) (show 2 ^ 5 ≤ k - rQQ by norm_num; omega)
      rcases Nat.lt_or_ge rQQ 32 with hr | hr
      · have hU : Ulog rQQ ≤ Ulog 31 := Ulog_le_iff.mpr (by omega)
        have hk64 : k = 64 := by omega
        have hr31 : rQQ = 31 := by
          have : Ulog 31 ≤ Ulog rQQ := by omega
          have := Ulog_le_iff.mp this; omega
        subst hk64 hr31
        rw [show (64 : ℕ) - 31 = 33 by norm_num, hv.1, hv.2.1] at hcore
        exact case_m6b hcore
      · exact case_m6a hcore (Ulog_def_ge (j := 5) (by norm_num) (show 2 ^ 5 ≤ rQQ by norm_num; omega)) g2
  · -- `m ≥ 7`
    have hP4 : 2 ^ m = 4 * 2 ^ (m - 2) := by
      rw [show m = (m - 2) + 2 by omega, pow_add]; norm_num; ring
    have hP2 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
      rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]; ring
    have hmP : 2 * m < 4 * 2 ^ (m - 2) := by rw [← hP4]; exact two_mul_lt_two_pow (by omega)
    obtain ⟨P, hPdef⟩ : ∃ P, P = 2 ^ (m - 2) := ⟨_, rfl⟩
    rw [← hPdef] at hP4 hP2 hmP
    have hk4P : 4 * P ≤ k := hP4 ▸ hpow1
    have hle1 := Ulog_le_two_mul rQQ
    have hle2 := Ulog_le_two_mul (k - rQQ)
    have hrP : P ≤ rQQ := by omega
    have hkP : P ≤ k - rQQ := by omega
    have g1 := Ulog_def_ge (j := m - 2) (by omega) (show 2 ^ (m - 2) ≤ rQQ by omega)
    have g2 := Ulog_def_ge (j := m - 2) (by omega) (show 2 ^ (m - 2) ≤ k - rQQ by omega)
    have g3 : (Ulog rQQ + (m - 1) ≤ 2 * rQQ) ∨ (Ulog (k - rQQ) + (m - 1) ≤ 2 * (k - rQQ)) := by
      rcases Nat.lt_or_ge rQQ (2 * P) with h | h
      · right; exact Ulog_def_ge (by omega) (by rw [hP2]; omega)
      · left; exact Ulog_def_ge (by omega) (by rw [hP2]; omega)
    exact case_big hcore hm7 g1 g2 g3

end PaperVII
