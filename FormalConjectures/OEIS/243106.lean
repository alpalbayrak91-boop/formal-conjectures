/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedVariables false

/-!
# OEIS A243106: Signed Digit Sums in Bases b >= 5

Exact upstream signature and definition from `FormalConjectures/OEIS/243106.lean`,
closing `OeisA243106.digits_sum_restricted` via a 2-state least-significant-digit
transducer (`{q, q - 1}`) and `Nat.digits_add`.

References:
- OEIS A243106: https://oeis.org/A243106
- Upstream FormalConjectures file: `FormalConjectures/OEIS/243106.lean`
-/

namespace OeisA243106

open Finset

def a (n : ℕ) : Int :=
  (Icc 1 n).sum fun k : ℕ =>
    (if Nat.Prime k then (-1 : Int) else 1) * (10 : Int) ^ k

private def GoodDigits (b k : ℕ) : Prop :=
  ∀ d ∈ b.digits k, d = 0 ∨ d = 1 ∨ d = b - 2 ∨ d = b - 1

private def signedSum (b m : ℕ) (τ : ℕ → Int) : Int :=
  (range m).sum fun j => τ j * (b : Int) ^ j

private lemma signedSum_succ (b m : ℕ) (τ : ℕ → Int) :
    signedSum b (m + 1) τ = τ 0 + (b : Int) * signedSum b m (fun j => τ (j + 1)) := by
  induction m with
  | zero =>
    simp [signedSum]
  | succ m ih =>
    unfold signedSum at ih ⊢
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, pow_succ']
    ring

private lemma icc_sum_eq_mul_signedSum (b n : ℕ) (σ : ℕ → Int) :
    (Icc 1 n).sum (fun k => σ k * (b : Int) ^ k) =
      (b : Int) * signedSum b n (fun j => σ (j + 1)) := by
  induction n with
  | zero =>
    simp [signedSum]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    unfold signedSum
    rw [Finset.sum_range_succ, pow_succ']
    ring

private lemma signedSum_neg (b m : ℕ) (τ : ℕ → Int) :
    signedSum b m (fun j => - τ j) = - signedSum b m τ := by
  induction m with
  | zero =>
    simp [signedSum]
  | succ m ih =>
    unfold signedSum at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private lemma goodDigits_zero (b : ℕ) : GoodDigits b 0 := by
  intro d hd
  simp [Nat.digits_zero] at hd

private lemma goodDigits_step {b x y : ℕ} (hb : b ≥ 5) (hxb : x < b)
    (hxy : x ≠ 0 ∨ y ≠ 0) (hx : x = 0 ∨ x = 1 ∨ x = b - 2 ∨ x = b - 1)
    (hy : GoodDigits b y) : GoodDigits b (x + b * y) := by
  intro d hd
  rw [Nat.digits_add b (by omega) x y hxb hxy, List.mem_cons] at hd
  rcases hd with rfl | hd
  · exact hx
  · exact hy d hd

private lemma goodDigits_pair_of_pos {b : ℕ} (hb : b ≥ 5) :
    ∀ (m : ℕ) (τ : ℕ → Int),
      (∀ j < m, τ j = 1 ∨ τ j = -1) →
      0 < signedSum b m τ →
      GoodDigits b (signedSum b m τ).natAbs ∧
        GoodDigits b ((signedSum b m τ).natAbs - 1)
  | 0, τ, _, hpos => by
    simp [signedSum] at hpos
  | m + 1, τ, hτ, hpos => by
    let τ' : ℕ → Int := fun j => τ (j + 1)
    let u : Int := signedSum b m τ'
    have hrec : signedSum b (m + 1) τ = τ 0 + (b : Int) * u := signedSum_succ b m τ
    have h0 : τ 0 = 1 ∨ τ 0 = -1 := hτ 0 (by omega)
    have hτ' : ∀ j < m, τ' j = 1 ∨ τ' j = -1 := fun j hj => hτ (j + 1) (by omega)
    have hu_nonneg : 0 ≤ u := by
      by_contra hlt
      have h1 : 1 ≤ -u := by omega
      have hbm : (b : Int) * 1 ≤ (b : Int) * (-u) :=
        Int.mul_le_mul_of_nonneg_left h1 (by omega)
      rw [mul_one, mul_neg] at hbm
      rw [hrec] at hpos
      rcases h0 with h0_pos | h0_neg <;> omega
    rcases (by omega : u = 0 ∨ 0 < u) with hu0 | hu_pos
    · have hs_zero : signedSum b (m + 1) τ = τ 0 := by
        rw [hrec, hu0, mul_zero, add_zero]
      have hs1 : signedSum b (m + 1) τ = 1 := by
        rw [hs_zero] at hpos ⊢
        rcases h0 with h0_pos | h0_neg <;> omega
      rw [hs1]
      have hna : (1 : Int).natAbs = 1 := rfl
      rw [hna]
      refine ⟨?_, goodDigits_zero b⟩
      have h1eq : (1 : ℕ) = 1 + b * 0 := by omega
      rw [h1eq]
      exact goodDigits_step hb (by omega) (Or.inl (by omega)) (Or.inr (Or.inl rfl))
        (goodDigits_zero b)
    · obtain ⟨hq, hq1⟩ := goodDigits_pair_of_pos hb m τ' hτ' hu_pos
      let q : ℕ := u.natAbs
      have hqu : (q : Int) = u := Int.natAbs_of_nonneg (by omega)
      have hq_pos : 1 ≤ q := by omega
      rcases h0 with h0_pos | h0_neg
      · have hs_eq : signedSum b (m + 1) τ = ((1 + b * q : ℕ) : Int) := by
          rw [hrec, h0_pos, ← hqu]
          push_cast
          ring
        have hna : (signedSum b (m + 1) τ).natAbs = 1 + b * q := by
          rw [hs_eq, Int.natAbs_natCast]
        have hsub : 1 + b * q - 1 = 0 + b * q := by omega
        rw [hna, hsub]
        exact ⟨goodDigits_step hb (by omega) (Or.inl (by omega)) (Or.inr (Or.inl rfl)) hq,
          goodDigits_step hb (by omega) (Or.inr (by omega)) (Or.inl rfl) hq⟩
      · let q0 : ℕ := q - 1
        let b0 : ℕ := b - 2
        have hq_split : q = q0 + 1 := by omega
        have hb_split : b = b0 + 2 := by omega
        have hs_eq : signedSum b (m + 1) τ = (((b - 1) + b * (q - 1) : ℕ) : Int) := by
          have hb1 : b - 1 = b0 + 1 := by omega
          have hq0_eq : q - 1 = q0 := rfl
          rw [hb1, hq0_eq, hrec, h0_neg, ← hqu, hq_split, hb_split]
          push_cast
          ring
        have hna : (signedSum b (m + 1) τ).natAbs = (b - 1) + b * (q - 1) := by
          rw [hs_eq, Int.natAbs_natCast]
        have hsub : (b - 1) + b * (q - 1) - 1 = (b - 2) + b * (q - 1) := by omega
        rw [hna, hsub]
        exact ⟨goodDigits_step hb (by omega) (Or.inl (by omega))
            (Or.inr (Or.inr (Or.inr rfl))) hq1,
          goodDigits_step hb (by omega) (Or.inl (by omega))
            (Or.inr (Or.inr (Or.inl rfl))) hq1⟩

theorem digits_sum_restricted (b n : ℕ) (hb : b ≥ 5) :
    ∀ (σ : ℕ → Int) (hσ : ∀ k ∈ Icc 1 n, σ k = 1 ∨ σ k = -1),
      let x : Int := (Icc 1 n).sum fun k ↦ σ k * (b : Int) ^ k;
      ∀ d ∈ (b.digits x.natAbs), d = 0 ∨ d = 1 ∨ d = b - 2 ∨ d = b - 1 := by
  intro σ hσ x
  let τ : ℕ → Int := fun j => σ (j + 1)
  let y : Int := signedSum b n τ
  have hx : x = (b : Int) * y := icc_sum_eq_mul_signedSum b n σ
  have hτ : ∀ j < n, τ j = 1 ∨ τ j = -1 := fun j hj =>
    hσ (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hx_na : x.natAbs = 0 + b * y.natAbs := by
    rw [hx, Int.natAbs_mul, Int.natAbs_natCast, zero_add]
  rcases (by omega : y = 0 ∨ 0 < y ∨ y < 0) with hy0 | hy_pos | hy_neg
  · have hx0 : x.natAbs = 0 := by
      rw [hx_na, hy0]
      simp
    rw [hx0]
    exact goodDigits_zero b
  · have hy_good : GoodDigits b y.natAbs := (goodDigits_pair_of_pos hb n τ hτ hy_pos).1
    rw [hx_na]
    exact goodDigits_step hb (by omega) (Or.inr (by omega)) (Or.inl rfl) hy_good
  · let τ_neg : ℕ → Int := fun j => - τ j
    have hτ_neg : ∀ j < n, τ_neg j = 1 ∨ τ_neg j = -1 := by
      intro j hj
      rcases hτ j hj with h1 | h2
      · exact Or.inr (by dsimp [τ_neg]; omega)
      · exact Or.inl (by dsimp [τ_neg]; omega)
    have hy_neg_sum : signedSum b n τ_neg = - y := signedSum_neg b n τ
    have hy_neg_pos : 0 < signedSum b n τ_neg := by omega
    have hy_good : GoodDigits b y.natAbs := by
      have h := (goodDigits_pair_of_pos hb n τ_neg hτ_neg hy_neg_pos).1
      rw [hy_neg_sum, Int.natAbs_neg] at h
      exact h
    rw [hx_na]
    exact goodDigits_step hb (by omega) (Or.inr (by omega)) (Or.inl rfl) hy_good

end OeisA243106
