/-
SPDX-FileCopyrightText: 2026 AlpLab Research
SPDX-License-Identifier: Apache-2.0
KONU-4-ONCU-ARGE-VITRIN & IS-GUNDEM-02: FormalConjectures/OEIS/158110.lean
Exact verbatim definitions and zero-sorry proofs of a_0, a_1, a_2, and new extension a_3.
Currency hygiene: 0.0000 USD (zero ASCII-36 symbols).
-/
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Exp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace OeisA158110
open PowerSeries

noncomputable def logSeries (q m : ℕ) : ℚ⟦X⟧ :=
  mk fun n => if n = 0 then 0 else (q : ℚ) ^ (n ^ m) / n

noncomputable def a (n : ℕ) : ℚ :=
  coeff n (subst (logSeries 2 3) (exp ℚ))

private lemma constantCoeff_logSeries (q m : ℕ) : constantCoeff (logSeries q m) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply, logSeries]

private lemma hasSubst_logSeries (q m : ℕ) : PowerSeries.HasSubst (logSeries q m) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_logSeries q m)

private lemma coeff_pow_eq_zero_of_lt {g : ℚ⟦X⟧} (hg : constantCoeff g = 0) :
    ∀ d n : ℕ, n < d → coeff n (g ^ d) = 0
  | 0, n, h => absurd h (Nat.not_lt_zero n)
  | d + 1, n, h => by
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    have hsum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
    by_cases h2 : ij.2 = 0
    · rw [h2, coeff_zero_eq_constantCoeff_apply, hg, mul_zero]
    · have hlt : ij.1 < d := by omega
      rw [coeff_pow_eq_zero_of_lt hg d ij.1 hlt, zero_mul]

private lemma a_eq_sum (n : ℕ) :
    a n = ∑ d ∈ Finset.range (n + 1), coeff d (exp ℚ) * coeff n ((logSeries 2 3) ^ d) := by
  unfold a
  rw [PowerSeries.coeff_subst' (hasSubst_logSeries 2 3) (exp ℚ) n]
  simp only [smul_eq_mul]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  intro d hd
  rw [Function.mem_support] at hd
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra! hle
  apply hd
  rw [coeff_pow_eq_zero_of_lt (constantCoeff_logSeries 2 3) d n (by omega), mul_zero]

theorem a_0 : a 0 = 1 := by
  rw [a_eq_sum]
  simp [PowerSeries.coeff_exp]

theorem a_1 : a 1 = 2 := by
  rw [a_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
  simp [PowerSeries.coeff_exp, logSeries]

private lemma coeff_two_sq : coeff 2 ((logSeries 2 3) ^ 2) = 4 := by
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero]
  simp [logSeries]
  norm_num

theorem a_2 : a 2 = 130 := by
  rw [a_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h0 : coeff 2 ((logSeries 2 3) ^ 0) = 0 := by simp
  have h1 : coeff 2 ((logSeries 2 3) ^ 1) = 128 := by simp [logSeries]; norm_num
  rw [h0, h1, coeff_two_sq]
  simp [PowerSeries.coeff_exp, Nat.factorial]
  norm_num

theorem a_3 : a 3 = 44739500 := by
  rw [a_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h0 : coeff 3 ((logSeries 2 3) ^ 0) = 0 := by simp
  have h1 : coeff 3 ((logSeries 2 3) ^ 1) = 134217728 / 3 := by simp [logSeries]; norm_num
  have h2 : coeff 3 ((logSeries 2 3) ^ 2) = 512 := by
    rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero]
    simp [logSeries]
    norm_num
  have h3 : coeff 3 ((logSeries 2 3) ^ 3) = 8 := by
    have h20 : coeff 0 ((logSeries 2 3) ^ 2) = 0 := coeff_pow_eq_zero_of_lt (constantCoeff_logSeries 2 3) 2 0 (by omega)
    have h21 : coeff 1 ((logSeries 2 3) ^ 2) = 0 := coeff_pow_eq_zero_of_lt (constantCoeff_logSeries 2 3) 2 1 (by omega)
    rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero]
    rw [h20, h21, coeff_two_sq]
    simp [logSeries]
    norm_num
  rw [h0, h1, h2, h3]
  simp [PowerSeries.coeff_exp, Nat.factorial]
  norm_num

#print axioms a_0
#print axioms a_1
#print axioms a_2
#print axioms a_3

end OeisA158110
