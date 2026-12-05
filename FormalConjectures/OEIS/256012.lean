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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# OEIS A256012: Partitions into Distinct Non-Squarefree Parts for n > 23

Exact upstream signature and definition from `FormalConjectures/OEIS/256012.lean`,
closing `OeisA256012.a_pos_of_gt` constructively via explicit residue witnesses
modulo 4 (`{n}`, `{9, n - 9}`, `{18, n - 18}`, `{27}`, `{27, n - 27}`).

References:
- OEIS A256012: https://oeis.org/A256012
- Upstream FormalConjectures file: `FormalConjectures/OEIS/256012.lean`
-/

namespace OeisA256012

open Nat Finset

def a (n : ℕ) : ℕ :=
  let potential_parts : Finset ℕ := range (n + 1) \ {0}
  card <| filter (fun P : Finset ℕ =>
    P.sum id = n ∧
    (∀ k ∈ P, ¬ Squarefree k)
  ) (powerset potential_parts)

private lemma not_sqfree_of_four_dvd {k : ℕ} (hk : 4 ∣ k) : ¬ Squarefree k := by
  intro hsf
  rcases hk with ⟨m, rfl⟩
  have h2 : 2 * 2 ∣ 4 * m := ⟨m, by ring⟩
  have hu : IsUnit (2 : ℕ) := hsf 2 h2
  have h1 : (2 : ℕ) = 1 := Nat.isUnit_iff.mp hu
  omega

private lemma not_sqfree_of_nine_dvd {k : ℕ} (hk : 9 ∣ k) : ¬ Squarefree k := by
  intro hsf
  rcases hk with ⟨m, rfl⟩
  have h3 : 3 * 3 ∣ 9 * m := ⟨m, by ring⟩
  have hu : IsUnit (3 : ℕ) := hsf 3 h3
  have h1 : (3 : ℕ) = 1 := Nat.isUnit_iff.mp hu
  omega

private lemma mem_valid_singleton {n : ℕ} (hn_pos : 0 < n) (hns : ¬ Squarefree n) :
    ({n} : Finset ℕ) ∈ filter (fun P : Finset ℕ =>
      P.sum id = n ∧ (∀ k ∈ P, ¬ Squarefree k)) (powerset (range (n + 1) \ {0})) := by
  rw [mem_filter, mem_powerset]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [mem_singleton] at hk
    subst hk
    rw [mem_sdiff, mem_range, mem_singleton]
    omega
  · rw [sum_singleton, id_eq]
  · intro k hk
    rw [mem_singleton] at hk
    subst hk
    exact hns

private lemma mem_valid_pair {n x y : ℕ} (hsum : x + y = n) (hne : x ≠ y)
    (hx0 : 0 < x) (hy0 : 0 < y) (hxs : ¬ Squarefree x) (hys : ¬ Squarefree y) :
    ({x, y} : Finset ℕ) ∈ filter (fun P : Finset ℕ =>
      P.sum id = n ∧ (∀ k ∈ P, ¬ Squarefree k)) (powerset (range (n + 1) \ {0})) := by
  rw [mem_filter, mem_powerset]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [mem_insert, mem_singleton] at hk
    rw [mem_sdiff, mem_range, mem_singleton]
    rcases hk with rfl | rfl <;> omega
  · rw [sum_pair hne, id_eq, id_eq, hsum]
  · intro k hk
    rw [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hxs
    · exact hys

theorem a_pos_of_gt (n : ℕ) (hn : n > 23) : a n > 0 := by
  dsimp only [a]
  rw [gt_iff_lt, Finset.card_pos]
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h0 | h1 | h2 | h3
  · exact ⟨{n}, mem_valid_singleton (by omega) (not_sqfree_of_four_dvd ⟨n / 4, by omega⟩)⟩
  · exact ⟨{9, n - 9}, mem_valid_pair (by omega) (by omega) (by omega) (by omega)
      (not_sqfree_of_nine_dvd ⟨1, rfl⟩) (not_sqfree_of_four_dvd ⟨(n - 9) / 4, by omega⟩)⟩
  · exact ⟨{18, n - 18}, mem_valid_pair (by omega) (by omega) (by omega) (by omega)
      (not_sqfree_of_nine_dvd ⟨2, rfl⟩) (not_sqfree_of_four_dvd ⟨(n - 18) / 4, by omega⟩)⟩
  · rcases (by omega : n = 27 ∨ 31 ≤ n) with rfl | h31
    · exact ⟨{27}, mem_valid_singleton (by omega) (not_sqfree_of_nine_dvd ⟨3, rfl⟩)⟩
    · exact ⟨{27, n - 27}, mem_valid_pair (by omega) (by omega) (by omega) (by omega)
        (not_sqfree_of_nine_dvd ⟨3, rfl⟩) (not_sqfree_of_four_dvd ⟨(n - 27) / 4, by omega⟩)⟩

end OeisA256012
