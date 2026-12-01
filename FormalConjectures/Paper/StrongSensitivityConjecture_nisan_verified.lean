/-
SPDX-FileCopyrightText: 2026 AlpLab Research
SPDX-License-Identifier: Apache-2.0
KONU-4-ONCU-ARGE-VITRIN & IS-GUNDEM-02: FormalConjectures/Paper/StrongSensitivityConjecture.lean
Exact verbatim definitions and zero-sorry parametric proofs of nisanExample_sensitivity
and nisanExample_blockSensitivity for all multiples of 4.
Currency hygiene: 0.0000 USD (zero ASCII-36 symbols).
-/
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace StrongSensitivityConjecture
open Finset Function

section Sensitivity
variable {n : ℕ}

def flip (x : Fin n → Bool) (B : Finset (Fin n)) : Fin n → Bool :=
  fun i => if i ∈ B then !(x i) else x i

def sensitivityAt (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℕ :=
  #{i | f (flip x {i}) ≠ f x}

def sensitivity (f : (Fin n → Bool) → Bool) : ℕ :=
  univ.sup (sensitivityAt f)

def IsValidBlockConfig (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (cB : Finset (Finset (Fin n))) : Prop :=
  (cB : Set (Finset (Fin n))).PairwiseDisjoint id ∧
  ∀ B ∈ cB, f (flip x B) ≠ f x

noncomputable def blockSensitivityAt (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℕ :=
  open scoped Classical in
  Finset.sup {cB | IsValidBlockConfig f x cB} card

noncomputable def blockSensitivity (f : (Fin n → Bool) → Bool) : ℕ :=
  univ.sup (blockSensitivityAt f)

def nisanExample (n : ℕ) (x : Fin n → Bool) : Bool :=
  let w := #{i | x i}
  decide ((w : ℚ) ∈ ({(n / 2 : ℚ), (n / 2 : ℚ) + 1} : Finset ℚ))

private abbrev ones {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) := {i | x i}
private abbrev zeros {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) := {i | !x i}

private lemma ones_add_zeros {n : ℕ} (x : Fin n → Bool) :
    #(ones x) + #(zeros x) = n := by
  have h : #{i : Fin n | x i = true} + #{i : Fin n | ¬(x i = true)} = #(univ : Finset (Fin n)) :=
    Finset.card_filter_add_card_filter_not (fun i : Fin n => x i = true)
  have hz : ({i : Fin n | ¬(x i = true)} : Finset (Fin n)) = zeros x := by
    ext i; simp [zeros]
  rw [hz, Finset.card_univ, Fintype.card_fin] at h
  exact h

private lemma nisanExample_iff {n : ℕ} (hn : 4 ∣ n) (x : Fin n → Bool) :
    nisanExample n x = true ↔ #(ones x) = n / 2 ∨ #(ones x) = n / 2 + 1 := by
  rcases hn with ⟨m, rfl⟩
  have hdiv : ((4 * m : ℕ) : ℚ) / 2 = ((4 * m / 2 : ℕ) : ℚ) := by
    have hm : 4 * m / 2 = 2 * m := by omega
    rw [hm]; push_cast; ring
  unfold nisanExample
  simp only [decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
  rw [hdiv, ← Nat.cast_add_one]
  change ((#(ones x) : ℚ) = ((4 * m / 2 : ℕ) : ℚ) ∨ (#(ones x) : ℚ) = ((4 * m / 2 + 1 : ℕ) : ℚ)) ↔
    #(ones x) = 4 * m / 2 ∨ #(ones x) = 4 * m / 2 + 1
  norm_cast

private lemma ones_flip_Balance {n : ℕ} (x : Fin n → Bool) (B : Finset (Fin n)) :
    #(ones (flip x B)) + #(B ∩ ones x) = #(ones x) + #(B ∩ zeros x) :=
  by
  have hdisj1 : Disjoint (ones x \ B) (B ∩ zeros x) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact (Finset.mem_sdiff.mp hi1).2 (Finset.mem_inter.mp hi2).1
  have heq : ones (flip x B) = (ones x \ B) ∪ (B ∩ zeros x) := by
    ext i
    simp only [ones, zeros, flip, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    by_cases hi : i ∈ B <;> cases hx : x i <;> simp [hi, hx]
  have hsdiff : #(ones x \ B) + #(B ∩ ones x) = #(ones x) := by
    have hcomm : B ∩ ones x = ones x ∩ B := Finset.inter_comm _ _
    rw [hcomm, Finset.card_sdiff_add_card_inter]
  rw [heq, Finset.card_union_of_disjoint hdisj1]
  omega

private lemma ones_flip_singleton_true {n : ℕ} (x : Fin n → Bool) {i : Fin n} (hx : x i = true) :
    #(ones (flip x {i})) = #(ones x) - 1 ∧ 1 ≤ #(ones x) := by
  have hi : i ∈ ones x := by simp [ones, hx]
  have h1 : #({i} ∩ ones x) = 1 := by
    rw [Finset.singleton_inter_of_mem hi, Finset.card_singleton]
  have h0 : #({i} ∩ zeros x) = 0 := by
    rw [Finset.singleton_inter_of_notMem (by simp [zeros, hx]), Finset.card_empty]
  have hb := ones_flip_Balance x {i}
  have hpos : 1 ≤ #(ones x) := Finset.card_pos.mpr ⟨i, hi⟩
  omega

private lemma ones_flip_singleton_false {n : ℕ} (x : Fin n → Bool) {i : Fin n} (hx : x i = false) :
    #(ones (flip x {i})) = #(ones x) + 1 := by
  have hi : i ∈ zeros x := by simp [zeros, hx]
  have h0 : #({i} ∩ ones x) = 0 := by
    rw [Finset.singleton_inter_of_notMem (by simp [ones, hx]), Finset.card_empty]
  have h1 : #({i} ∩ zeros x) = 1 := by
    rw [Finset.singleton_inter_of_mem hi, Finset.card_singleton]
  have hb := ones_flip_Balance x {i}
  omega

lemma nisanExample_sensitivity (n : ℕ) (hn : 4 ∣ n) (hn_pos : 0 < n) :
    sensitivity (nisanExample n) = n / 2 + 2 := by
  have hn4 : 4 ≤ n := Nat.le_of_dvd hn_pos hn
  apply le_antisymm
  · refine Finset.sup_le fun x _ => ?_
    unfold sensitivityAt
    have hsum := ones_add_zeros x
    by_cases hw1 : #(ones x) = n / 2
    · have hfx : nisanExample n x = true := (nisanExample_iff hn x).mpr (Or.inl hw1)
      have hsub : ({i : Fin n | nisanExample n (flip x {i}) ≠ nisanExample n x} : Finset (Fin n)) ⊆ ones x := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases hxi : x i
        · exfalso; apply hi
          rw [hfx, (nisanExample_iff hn _).mpr (Or.inr (by rw [ones_flip_singleton_false x hxi, hw1]))]
        · simp [ones, hxi]
      exact (Finset.card_le_card hsub).trans (by omega)
    · by_cases hw2 : #(ones x) = n / 2 + 1
      · have hfx : nisanExample n x = true := (nisanExample_iff hn x).mpr (Or.inr hw2)
        have hsub : ({i : Fin n | nisanExample n (flip x {i}) ≠ nisanExample n x} : Finset (Fin n)) ⊆ zeros x := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          cases hxi : x i
          · simp [zeros, hxi]
          · exfalso; apply hi
            have ⟨hfl, _⟩ := ones_flip_singleton_true x hxi
            rw [hfx, (nisanExample_iff hn _).mpr (Or.inl (by omega))]
        exact (Finset.card_le_card hsub).trans (by omega)
      · have hfx : nisanExample n x = false := by
          cases h : nisanExample n x
          · rfl
          · exfalso
            rcases (nisanExample_iff hn x).mp h with h1 | h2 <;> omega
        by_cases hlt : #(ones x) < n / 2
        · have hsub : ({i : Fin n | nisanExample n (flip x {i}) ≠ nisanExample n x} : Finset (Fin n)) ⊆
              if #(ones x) = n / 2 - 1 then zeros x else ∅ := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfx] at hi
            have hft : nisanExample n (flip x {i}) = true := by
              cases ht : nisanExample n (flip x {i}) <;> simp_all
            have hwfl := (nisanExample_iff hn _).mp hft
            cases hxi : x i
            · have hfl := ones_flip_singleton_false x hxi
              have heq : #(ones x) = n / 2 - 1 := by omega
              simp [heq, zeros, hxi]
            · have ⟨hfl, _⟩ := ones_flip_singleton_true x hxi
              omega
          split_ifs at hsub with heq
          · exact (Finset.card_le_card hsub).trans (by omega)
          · exact (Finset.card_le_card hsub).trans (by simp)
        · have hgt : n / 2 + 2 ≤ #(ones x) := by omega
          have hsub : ({i : Fin n | nisanExample n (flip x {i}) ≠ nisanExample n x} : Finset (Fin n)) ⊆
              if #(ones x) = n / 2 + 2 then ones x else ∅ := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfx] at hi
            have hft : nisanExample n (flip x {i}) = true := by
              cases ht : nisanExample n (flip x {i}) <;> simp_all
            have hwfl := (nisanExample_iff hn _).mp hft
            cases hxi : x i
            · have hfl := ones_flip_singleton_false x hxi
              omega
            · have ⟨hfl, _⟩ := ones_flip_singleton_true x hxi
              have heq : #(ones x) = n / 2 + 2 := by omega
              simp [heq, ones, hxi]
          split_ifs at hsub with heq
          · exact (Finset.card_le_card hsub).trans (by omega)
          · exact (Finset.card_le_card hsub).trans (by simp)
  · let x₀ : Fin n → Bool := fun i => decide (i.val < n / 2 + 2)
    have hones_eq : ones x₀ = univ.image (fun k : Fin (n / 2 + 2) => (⟨k.val, by omega⟩ : Fin n)) := by
      ext i
      simp only [ones, x₀, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_image]
      exact ⟨fun h => ⟨⟨i.val, h⟩, rfl⟩, fun ⟨k, hk⟩ => by rw [← hk]; exact k.isLt⟩
    have hw0 : #(ones x₀) = n / 2 + 2 := by
      rw [hones_eq, Finset.card_image_of_injective _ (fun a b h => Fin.ext (Fin.mk.inj h)),
        Finset.card_univ, Fintype.card_fin]
    have hfx0 : nisanExample n x₀ = false := by
      cases h : nisanExample n x₀
      · rfl
      · rcases (nisanExample_iff hn x₀).mp h with h1 | h2 <;> omega
    have hsub : ones x₀ ⊆ ({i : Fin n | nisanExample n (flip x₀ {i}) ≠ nisanExample n x₀} : Finset (Fin n)) := by
      intro i hi
      have hxi : x₀ i = true := by simpa [ones] using hi
      have ⟨hfl, _⟩ := ones_flip_singleton_true x₀ hxi
      have hft : nisanExample n (flip x₀ {i}) = true :=
        (nisanExample_iff hn _).mpr (Or.inr (by omega))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hft, hfx0]
      decide
    have hle : n / 2 + 2 ≤ sensitivityAt (nisanExample n) x₀ := by
      unfold sensitivityAt
      exact hw0 ▸ Finset.card_le_card hsub
    exact hle.trans (Finset.le_sup (f := sensitivityAt (nisanExample n)) (Finset.mem_univ x₀))

lemma nisanExample_blockSensitivity (n : ℕ) (hn : 4 ∣ n) (hn_large : 8 ≤ n) :
    blockSensitivity (nisanExample n) = 3 * n / 4 := by
  classical
  obtain ⟨m, rfl⟩ := hn
  have hm2 : 2 ≤ m := by omega
  have hn_div : 4 * m / 2 = 2 * m := by omega
  have hn_3div : 3 * (4 * m) / 4 = 3 * m := by omega
  rw [hn_3div]
  apply le_antisymm
  · refine Finset.sup_le fun x _ => ?_
    unfold blockSensitivityAt
    refine Finset.sup_le fun cB hcB => ?_
    change #cB ≤ 3 * m
    have hvalid : IsValidBlockConfig (nisanExample (4 * m)) x cB := by simpa using hcB
    obtain ⟨hdisj, hsens⟩ := hvalid
    have hB_part : ∀ B : Finset (Fin (4 * m)), #(B ∩ ones x) + #(B ∩ zeros x) = #B := by
      intro B
      have h := Finset.card_filter_add_card_filter_not (s := B) (p := fun i => x i = true)
      have h1 : B.filter (fun i => x i = true) = B ∩ ones x := by ext i; simp [ones]
      have h2 : B.filter (fun i => ¬(x i = true)) = B ∩ zeros x := by ext i; simp [zeros]
      rwa [h1, h2] at h
    have hB_ne : ∀ B ∈ cB, 1 ≤ #B := by
      intro B hB
      by_contra h0
      have hemp : B = ∅ := Finset.card_eq_zero.mp (by omega)
      have hfl : flip x ∅ = x := by ext i; simp [flip]
      exact hsens B hB (by rw [hemp, hfl])
    have hsum_inter_le : ∀ S : Finset (Fin (4 * m)), ∑ B ∈ cB, #(B ∩ S) ≤ #S := by
      intro S
      have hdisjS : (cB : Set (Finset (Fin (4 * m)))).PairwiseDisjoint (fun B => B ∩ S) :=
        fun B₁ h₁ B₂ h₂ hne => (hdisj h₁ h₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
      rw [← Finset.card_biUnion hdisjS]
      refine Finset.card_le_card fun i hi => ?_
      rcases Finset.mem_biUnion.mp hi with ⟨B, _, hiBS⟩
      exact (Finset.mem_inter.mp hiBS).2
    have hsumO := hsum_inter_le (ones x)
    have hsumZ := hsum_inter_le (zeros x)
    have hOZ := ones_add_zeros x
    have hn4 : 4 ∣ 4 * m := ⟨m, rfl⟩
    by_cases hw1 : #(ones x) = 2 * m
    · have hfx : nisanExample (4 * m) x = true := (nisanExample_iff hn4 x).mpr (Or.inl (by omega))
      have hstep : ∀ B ∈ cB, 2 ≤ #(B ∩ ones x) + #(B ∩ ones x) + #(B ∩ zeros x) := by
        intro B hB
        have hne := hB_ne B hB
        have hp := hB_part B
        have hb := ones_flip_Balance x B
        by_cases ho : 1 ≤ #(B ∩ ones x)
        · omega
        · have ho0 : #(B ∩ ones x) = 0 := by omega
          have hz1 : #(B ∩ zeros x) ≠ 1 := by
            intro hz
            apply hsens B hB
            rw [hfx, (nisanExample_iff hn4 _).mpr (Or.inr (by omega))]
          omega
      have htot : ∑ _B ∈ cB, 2 ≤ ∑ B ∈ cB, (#(B ∩ ones x) + #(B ∩ ones x) + #(B ∩ zeros x)) :=
        Finset.sum_le_sum hstep
      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.sum_add_distrib, Finset.sum_add_distrib] at htot
      omega
    · by_cases hw2 : #(ones x) = 2 * m + 1
      · have hfx : nisanExample (4 * m) x = true := (nisanExample_iff hn4 x).mpr (Or.inr (by omega))
        have hstep : ∀ B ∈ cB, 2 ≤ #(B ∩ ones x) + #(B ∩ zeros x) + #(B ∩ zeros x) := by
          intro B hB
          have hne := hB_ne B hB
          have hp := hB_part B
          have hb := ones_flip_Balance x B
          by_cases hz : 1 ≤ #(B ∩ zeros x)
          · omega
          · have hz0 : #(B ∩ zeros x) = 0 := by omega
            have ho1 : #(B ∩ ones x) ≠ 1 := by
              intro ho
              apply hsens B hB
              rw [hfx, (nisanExample_iff hn4 _).mpr (Or.inl (by omega))]
            omega
        have htot : ∑ _B ∈ cB, 2 ≤ ∑ B ∈ cB, (#(B ∩ ones x) + #(B ∩ zeros x) + #(B ∩ zeros x)) :=
          Finset.sum_le_sum hstep
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.sum_add_distrib, Finset.sum_add_distrib] at htot
        omega
      · have hfx : nisanExample (4 * m) x = false := by
          cases h : nisanExample (4 * m) x
          · rfl
          · rcases (nisanExample_iff hn4 x).mp h with h1 | h2 <;> omega
        by_cases hlt : #(ones x) < 2 * m
        · by_cases heq1 : #(ones x) = 2 * m - 1
          · have hstep : ∀ B ∈ cB, 1 ≤ #(B ∩ zeros x) := by
              intro B hB
              have hft : nisanExample (4 * m) (flip x B) = true := by
                have hs := hsens B hB; rw [hfx] at hs
                cases ht : nisanExample (4 * m) (flip x B) <;> simp_all
              have hwfl := (nisanExample_iff hn4 _).mp hft
              have hb := ones_flip_Balance x B
              omega
            have htot : ∑ _B ∈ cB, 1 ≤ ∑ B ∈ cB, #(B ∩ zeros x) := Finset.sum_le_sum hstep
            rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at htot
            omega
          · have hstep : ∀ B ∈ cB, 2 ≤ #(B ∩ zeros x) := by
              intro B hB
              have hft : nisanExample (4 * m) (flip x B) = true := by
                have hs := hsens B hB; rw [hfx] at hs
                cases ht : nisanExample (4 * m) (flip x B) <;> simp_all
              have hwfl := (nisanExample_iff hn4 _).mp hft
              have hb := ones_flip_Balance x B
              omega
            have htot : ∑ _B ∈ cB, 2 ≤ ∑ B ∈ cB, #(B ∩ zeros x) := Finset.sum_le_sum hstep
            rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at htot
            omega
        · by_cases heq2 : #(ones x) = 2 * m + 2
          · have hstep : ∀ B ∈ cB, 1 ≤ #(B ∩ ones x) := by
              intro B hB
              have hft : nisanExample (4 * m) (flip x B) = true := by
                have hs := hsens B hB; rw [hfx] at hs
                cases ht : nisanExample (4 * m) (flip x B) <;> simp_all
              have hwfl := (nisanExample_iff hn4 _).mp hft
              have hb := ones_flip_Balance x B
              omega
            have htot : ∑ _B ∈ cB, 1 ≤ ∑ B ∈ cB, #(B ∩ ones x) := Finset.sum_le_sum hstep
            rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at htot
            omega
          · have hstep : ∀ B ∈ cB, 2 ≤ #(B ∩ ones x) := by
              intro B hB
              have hft : nisanExample (4 * m) (flip x B) = true := by
                have hs := hsens B hB; rw [hfx] at hs
                cases ht : nisanExample (4 * m) (flip x B) <;> simp_all
              have hwfl := (nisanExample_iff hn4 _).mp hft
              have hb := ones_flip_Balance x B
              omega
            have htot : ∑ _B ∈ cB, 2 ≤ ∑ B ∈ cB, #(B ∩ ones x) := Finset.sum_le_sum hstep
            rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at htot
            omega
  · have hn4 : 4 ∣ 4 * m := ⟨m, rfl⟩
    let x₀ : Fin (4 * m) → Bool := fun i => decide (i.val < 2 * m)
    have hones_eq : ones x₀ = univ.image (fun k : Fin (2 * m) => (⟨k.val, by omega⟩ : Fin (4 * m))) := by
      ext i
      simp only [ones, x₀, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_image]
      exact ⟨fun h => ⟨⟨i.val, h⟩, rfl⟩, fun ⟨k, hk⟩ => by rw [← hk]; exact k.isLt⟩
    have hw0 : #(ones x₀) = 2 * m := by
      rw [hones_eq, Finset.card_image_of_injective _ (fun a b h => Fin.ext (Fin.mk.inj h)),
        Finset.card_univ, Fintype.card_fin]
    have hfx0 : nisanExample (4 * m) x₀ = true :=
      (nisanExample_iff hn4 x₀).mpr (Or.inl (by omega))
    let blk : Fin (3 * m) → Finset (Fin (4 * m)) := fun j =>
      if hj : j.val < 2 * m then
        {⟨j.val, by omega⟩}
      else
        {⟨2 * m + 2 * (j.val - 2 * m), by omega⟩, ⟨2 * m + 2 * (j.val - 2 * m) + 1, by omega⟩}
    let owner : Fin (4 * m) → ℕ := fun i =>
      if i.val < 2 * m then i.val else 2 * m + (i.val - 2 * m) / 2
    have howner : ∀ (j : Fin (3 * m)) (i : Fin (4 * m)), i ∈ blk j → owner i = j.val := by
      intro j i hi
      have hj_lt : j.val < 3 * m := j.isLt
      dsimp only [blk] at hi
      split_ifs at hi with hj
      · rw [Finset.mem_singleton.mp hi]
        simp only [owner, hj, ↓reduceIte]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · have hnlt : ¬(2 * m + 2 * (j.val - 2 * m) < 2 * m) := by omega
          simp only [owner, hnlt, ↓reduceIte]
          omega
        · have hnlt : ¬(2 * m + 2 * (j.val - 2 * m) + 1 < 2 * m) := by omega
          simp only [owner, hnlt, ↓reduceIte]
          omega
    let rep : Fin (3 * m) → Fin (4 * m) := fun j =>
      if hj : j.val < 2 * m then ⟨j.val, by omega⟩ else ⟨2 * m + 2 * (j.val - 2 * m), by omega⟩
    have hrep : ∀ j : Fin (3 * m), rep j ∈ blk j := by
      intro j; dsimp only [rep, blk]; split_ifs <;> simp
    have hinj : Function.Injective blk := by
      intro j₁ j₂ heq
      have hmem : rep j₁ ∈ blk j₂ := heq ▸ hrep j₁
      exact Fin.ext (by rw [← howner j₁ (rep j₁) (hrep j₁), howner j₂ (rep j₁) hmem])
    let cB₀ : Finset (Finset (Fin (4 * m))) := univ.image blk
    have hcard_cB : #cB₀ = 3 * m := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hvalid₀ : IsValidBlockConfig (nisanExample (4 * m)) x₀ cB₀ := by
      refine ⟨?_, ?_⟩
      · intro B₁ h₁ B₂ h₂ hne
        rcases Finset.mem_image.mp (Finset.mem_coe.mp h₁) with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp h₂) with ⟨j₂, _, rfl⟩
        rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
        intro i hi1 hi2
        exact hne (congrArg blk (Fin.ext (by rw [← howner j₁ i hi1, howner j₂ i hi2])))
      · intro B hB
        rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
        dsimp only [blk]
        split_ifs with hj
        · let i₀ : Fin (4 * m) := ⟨j.val, by omega⟩
          have hx_true : x₀ i₀ = true := by simp [x₀, i₀, hj]
          have ⟨hfl, _⟩ := ones_flip_singleton_true x₀ hx_true
          rw [hfx0]
          intro heq
          have hiff := (nisanExample_iff hn4 (flip x₀ {i₀})).mp heq
          rw [hn_div, hfl, hw0] at hiff
          rcases hiff with h1 | h2 <;> omega
        · let a : Fin (4 * m) := ⟨2 * m + 2 * (j.val - 2 * m), by omega⟩
          let b : Fin (4 * m) := ⟨2 * m + 2 * (j.val - 2 * m) + 1, by omega⟩
          have hab : a ≠ b := fun h => by have := Fin.mk.inj h; omega
          have haZ : a ∈ zeros x₀ := by simp only [zeros, x₀, a, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true', decide_eq_false_iff_not]; omega
          have hbZ : b ∈ zeros x₀ := by simp only [zeros, x₀, b, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true', decide_eq_false_iff_not]; omega
          have haO : a ∉ ones x₀ := by simp only [ones, x₀, a, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]; omega
          have hbO : b ∉ ones x₀ := by simp only [ones, x₀, b, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]; omega
          have hBO : #({a, b} ∩ ones x₀) = 0 := by
            suffices ({a, b} ∩ ones x₀ : Finset (Fin (4 * m))) = ∅ by rw [this, Finset.card_empty]
            ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨rfl | rfl, hz⟩ <;> [exact haO hz; exact hbO hz]
          have hBZ : #({a, b} ∩ zeros x₀) = 2 := by
            have heqZ : ({a, b} ∩ zeros x₀ : Finset (Fin (4 * m))) = {a, b} := by
              ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
            rw [heqZ, Finset.card_pair hab]
          have hbal := ones_flip_Balance x₀ {a, b}
          rw [hfx0]
          intro heq
          have hiff := (nisanExample_iff hn4 (flip x₀ {a, b})).mp heq
          rw [hn_div] at hiff
          rw [hBO, hBZ, hw0] at hbal
          rcases hiff with h1 | h2 <;> omega
    have hmem_cB : cB₀ ∈ ({cB | IsValidBlockConfig (nisanExample (4 * m)) x₀ cB} : Finset (Finset (Finset (Fin (4 * m))))) := by
      simpa using hvalid₀
    have hle_at : 3 * m ≤ blockSensitivityAt (nisanExample (4 * m)) x₀ := by
      unfold blockSensitivityAt
      exact hcard_cB ▸ Finset.le_sup (f := Finset.card) hmem_cB
    exact hle_at.trans (Finset.le_sup (f := blockSensitivityAt (nisanExample (4 * m))) (Finset.mem_univ x₀))

#print axioms nisanExample_sensitivity
#print axioms nisanExample_blockSensitivity

end Sensitivity
end StrongSensitivityConjecture
