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
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedVariables false

/-!
# OEIS A105801: 3-Adic Stabilization of the Fibonacci-Collatz Sequence

Exact upstream signature and definition from `FormalConjectures/OEIS/105801.lean`,
closing `OeisA105801.conjecture` universally by proving:
1. Consecutive terms never coincide (`a (n + 1) != a n`), so the halving branch
   cannot repeat indefinitely.
2. Beyond any index `N`, an `(even, odd)` adjacent pair occurs, triggering two
   consecutive `3 * fib + 1` steps that lift agreement with the 3-adic fixed point
   `5 * x + 1 = 0 (mod 3^k)` from `3^k` to `3^(k + 1)`.
3. Both recurrence branches preserve agreement with `x (mod 3^k)` for all subsequent
   indices.

References:
- OEIS A105801: https://oeis.org/A105801
- Upstream FormalConjectures file: `FormalConjectures/OEIS/105801.lean`
-/

namespace OeisA105801

def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | n + 3 =>
    let fib := a (n + 2) + a (n + 1)
    if fib % 2 = 1 then 3 * fib + 1 else fib / 2

private lemma a_step (n : ℕ) :
    a (n + 3) = if (a (n + 2) + a (n + 1)) % 2 = 1
      then 3 * (a (n + 2) + a (n + 1)) + 1
      else (a (n + 2) + a (n + 1)) / 2 := rfl

private lemma a_odd_branch {n : ℕ} (hodd : (a (n + 2) + a (n + 1)) % 2 = 1) :
    a (n + 3) = 3 * (a (n + 2) + a (n + 1)) + 1 := by
  rw [a_step]
  simp [hodd]

private lemma a_even_branch {n : ℕ} (heven : (a (n + 2) + a (n + 1)) % 2 = 0) :
    a (n + 3) = (a (n + 2) + a (n + 1)) / 2 := by
  have hne : (a (n + 2) + a (n + 1)) % 2 ≠ 1 := by omega
  rw [a_step]
  simp [hne]

private lemma a_succ_ne : ∀ n : ℕ, a (n + 1) ≠ a n
  | 0 => by decide
  | 1 => by decide
  | m + 2 => by
    have ih : a (m + 2) ≠ a (m + 1) := a_succ_ne (m + 1)
    have hs : a (m + 3) = if (a (m + 2) + a (m + 1)) % 2 = 1
        then 3 * (a (m + 2) + a (m + 1)) + 1 else (a (m + 2) + a (m + 1)) / 2 := a_step m
    change a (m + 3) ≠ a (m + 2)
    rw [hs]
    split_ifs <;> omega

private def gap (n : ℕ) : ℕ :=
  (a (n + 1) - a n) + (a n - a (n + 1))

private lemma gap_pos (n : ℕ) : 0 < gap n := by
  unfold gap
  have hne : a (n + 1) ≠ a n := a_succ_ne n
  omega

private lemma gap_even_step {m : ℕ} (heven : (a (m + 2) + a (m + 1)) % 2 = 0) :
    2 * gap (m + 2) = gap (m + 1) := by
  have ha : a (m + 3) = (a (m + 2) + a (m + 1)) / 2 := a_even_branch heven
  have hg2 : gap (m + 2) = (a (m + 3) - a (m + 2)) + (a (m + 2) - a (m + 3)) := rfl
  have hg1 : gap (m + 1) = (a (m + 2) - a (m + 1)) + (a (m + 1) - a (m + 2)) := rfl
  rw [hg2, hg1]
  omega

private lemma exists_odd_step_aux : ∀ (g N : ℕ), gap (N + 1) ≤ g →
    ∃ m ≥ N, (a (m + 2) + a (m + 1)) % 2 = 1
  | 0, N, hg => by
    have hp : 0 < gap (N + 1) := gap_pos (N + 1)
    omega
  | g + 1, N, hg => by
    rcases (by omega : (a (N + 2) + a (N + 1)) % 2 = 1 ∨
        (a (N + 2) + a (N + 1)) % 2 = 0) with hodd | heven
    · exact ⟨N, le_rfl, hodd⟩
    · have h2 : 2 * gap (N + 2) = gap (N + 1) := gap_even_step heven
      have hp : 0 < gap (N + 2) := gap_pos (N + 2)
      have hnext : gap ((N + 1) + 1) ≤ g := by
        change gap (N + 2) ≤ g
        omega
      obtain ⟨m, hm, hmod⟩ := exists_odd_step_aux g (N + 1) hnext
      exact ⟨m, by omega, hmod⟩

private lemma exists_odd_step (N : ℕ) : ∃ m ≥ N, (a (m + 2) + a (m + 1)) % 2 = 1 :=
  exists_odd_step_aux (gap (N + 1)) N le_rfl

private lemma exists_even_odd_between : ∀ (d s : ℕ),
    a (s + 1) % 2 = 0 →
    (a (s + d + 2) + a (s + d + 1)) % 2 = 1 →
    ∃ u ≥ s, a (u + 1) % 2 = 0 ∧ a (u + 2) % 2 = 1
  | 0, s, hs1, hodd => by
    simp only [Nat.add_zero] at hodd
    exact ⟨s, le_rfl, hs1, by omega⟩
  | d + 1, s, hs1, hodd => by
    rcases (by omega : a (s + 2) % 2 = 1 ∨ a (s + 2) % 2 = 0) with hs2_odd | hs2_even
    · exact ⟨s, le_rfl, hs1, hs2_odd⟩
    · have hodd' : (a ((s + 1) + d + 2) + a ((s + 1) + d + 1)) % 2 = 1 := by
        have heq1 : (s + 1) + d + 2 = s + (d + 1) + 2 := by omega
        have heq2 : (s + 1) + d + 1 = s + (d + 1) + 1 := by omega
        rw [heq1, heq2]
        exact hodd
      obtain ⟨u, hu, hu1, hu2⟩ := exists_even_odd_between d (s + 1) hs2_even hodd'
      exact ⟨u, by omega, hu1, hu2⟩

private lemma exists_even_odd_from (N : ℕ) :
    ∃ u ≥ N, a (u + 1) % 2 = 0 ∧ a (u + 2) % 2 = 1 := by
  obtain ⟨m1, hm1, hodd1⟩ := exists_odd_step N
  have ha_even : a ((m1 + 2) + 1) % 2 = 0 := by
    change a (m1 + 3) % 2 = 0
    have ha : a (m1 + 3) = 3 * (a (m1 + 2) + a (m1 + 1)) + 1 := a_odd_branch hodd1
    omega
  obtain ⟨m2, hm2, hodd2⟩ := exists_odd_step (m1 + 2)
  let d : ℕ := m2 - (m1 + 2)
  have hodd2' : (a ((m1 + 2) + d + 2) + a ((m1 + 2) + d + 1)) % 2 = 1 := by
    have heq1 : (m1 + 2) + d + 2 = m2 + 2 := by omega
    have heq2 : (m1 + 2) + d + 1 = m2 + 1 := by omega
    rw [heq1, heq2]
    exact hodd2
  obtain ⟨u, hu, hu1, hu2⟩ := exists_even_odd_between d (m1 + 2) ha_even hodd2'
  exact ⟨u, by omega, hu1, hu2⟩

private lemma int_dvd_add {m x y : ℤ} (hx : m ∣ x) (hy : m ∣ y) : m ∣ x + y := by
  rcases hx with ⟨u, hu⟩
  rcases hy with ⟨v, hv⟩
  exact ⟨u + v, by rw [hu, hv]; ring⟩

private lemma int_dvd_sub {m x y : ℤ} (hx : m ∣ x) (hy : m ∣ y) : m ∣ x - y := by
  rcases hx with ⟨u, hu⟩
  rcases hy with ⟨v, hv⟩
  exact ⟨u - v, by rw [hu, hv]; ring⟩

private lemma int_dvd_mul_left {m x : ℤ} (c : ℤ) (hx : m ∣ x) : m ∣ c * x := by
  rcases hx with ⟨u, hu⟩
  exact ⟨c * u, by rw [hu]; ring⟩

private def fpPair : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 =>
    let p := fpPair k
    let c := p.2 % 3
    (p.1 + c * (3 ^ k), (p.2 + 5 * c) / 3)

private lemma fpPair_spec (k : ℕ) : 5 * (fpPair k).1 + 1 = (3 ^ k) * (fpPair k).2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [fpPair]
    have hdiv : 3 * (((fpPair k).2 + 5 * ((fpPair k).2 % 3)) / 3) =
        (fpPair k).2 + 5 * ((fpPair k).2 % 3) := by omega
    calc
      5 * ((fpPair k).1 + ((fpPair k).2 % 3) * 3 ^ k) + 1
          = (5 * (fpPair k).1 + 1) + 5 * ((fpPair k).2 % 3) * 3 ^ k := by ring
      _ = 3 ^ k * (fpPair k).2 + 5 * ((fpPair k).2 % 3) * 3 ^ k := by rw [ih]
      _ = 3 ^ k * ((fpPair k).2 + 5 * ((fpPair k).2 % 3)) := by ring
      _ = 3 ^ k * (3 * (((fpPair k).2 + 5 * ((fpPair k).2 % 3)) / 3)) := by rw [hdiv]
      _ = 3 ^ (k + 1) * (((fpPair k).2 + 5 * ((fpPair k).2 % 3)) / 3) := by
        rw [pow_succ]
        ring

private lemma fpPair_step_dvd (k : ℕ) :
    ((3 : ℤ) ^ k) ∣ ((fpPair (k + 1)).1 : ℤ) - ((fpPair k).1 : ℤ) := by
  dsimp only [fpPair]
  refine ⟨(((fpPair k).2 % 3 : ℕ) : ℤ), ?_⟩
  push_cast
  ring

private lemma six_fp_add_one_sub (k : ℕ) :
    ((3 : ℤ) ^ k) ∣ (6 * ((fpPair k).1 : ℤ) + 1) - ((fpPair k).1 : ℤ) := by
  refine ⟨((fpPair k).2 : ℤ), ?_⟩
  have hspec : (5 * ((fpPair k).1 : ℤ) + 1) = ((3 : ℤ) ^ k) * ((fpPair k).2 : ℤ) := by
    exact_mod_cast fpPair_spec k
  calc
    (6 * ((fpPair k).1 : ℤ) + 1) - ((fpPair k).1 : ℤ)
        = 5 * ((fpPair k).1 : ℤ) + 1 := by ring
    _ = ((3 : ℤ) ^ k) * ((fpPair k).2 : ℤ) := hspec

private lemma pow_three_odd (k : ℕ) : ∃ h : ℤ, (3 : ℤ) ^ k = 2 * h + 1 := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨h, hh⟩
    exact ⟨3 * h + 1, by rw [pow_succ, hh]; ring⟩

private lemma cancel_two_dvd_pow_three {k : ℕ} {D : ℤ}
    (hdvd : ((3 : ℤ) ^ k) ∣ 2 * D) : ((3 : ℤ) ^ k) ∣ D := by
  rcases pow_three_odd k with ⟨h, hh⟩
  rcases hdvd with ⟨w, hw⟩
  refine ⟨(h + 1) * w - D, ?_⟩
  calc
    D = (h + 1) * (2 * D) - (2 * h + 1) * D := by ring
    _ = (h + 1) * (((3 : ℤ) ^ k) * w) - ((3 : ℤ) ^ k) * D := by rw [hw, ← hh]
    _ = ((3 : ℤ) ^ k) * ((h + 1) * w - D) := by ring

private lemma odd_step_lift {k : ℕ} {A B : ℕ}
    (hA : ((3 : ℤ) ^ k) ∣ (A : ℤ) - ((fpPair (k + 1)).1 : ℤ))
    (hB : ((3 : ℤ) ^ k) ∣ (B : ℤ) - ((fpPair (k + 1)).1 : ℤ)) :
    ((3 : ℤ) ^ (k + 1)) ∣ (3 * ((A : ℤ) + (B : ℤ)) + 1) - ((fpPair (k + 1)).1 : ℤ) := by
  let x : ℤ := ((fpPair (k + 1)).1 : ℤ)
  rcases hA with ⟨u, hu⟩
  rcases hB with ⟨v, hv⟩
  have hsum : 3 * ((A : ℤ) + (B : ℤ) - 2 * x) = ((3 : ℤ) ^ (k + 1)) * (u + v) := by
    have hab : (A : ℤ) + (B : ℤ) - 2 * x = ((A : ℤ) - x) + ((B : ℤ) - x) := by ring
    rw [hab, hu, hv, pow_succ]
    ring
  have h1 : ((3 : ℤ) ^ (k + 1)) ∣ 3 * ((A : ℤ) + (B : ℤ) - 2 * x) := ⟨u + v, hsum⟩
  have h2 : ((3 : ℤ) ^ (k + 1)) ∣ (6 * x + 1) - x := six_fp_add_one_sub (k + 1)
  have hadd := int_dvd_add h1 h2
  have heq : 3 * ((A : ℤ) + (B : ℤ) - 2 * x) + ((6 * x + 1) - x) =
      (3 * ((A : ℤ) + (B : ℤ)) + 1) - x := by ring
  rw [heq] at hadd
  exact hadd

private lemma persist_step {j m : ℕ}
    (hm1 : ((3 : ℤ) ^ j) ∣ (a (m + 1) : ℤ) - ((fpPair j).1 : ℤ))
    (hm2 : ((3 : ℤ) ^ j) ∣ (a (m + 2) : ℤ) - ((fpPair j).1 : ℤ)) :
    ((3 : ℤ) ^ j) ∣ (a (m + 3) : ℤ) - ((fpPair j).1 : ℤ) := by
  let x : ℤ := ((fpPair j).1 : ℤ)
  rw [a_step]
  split_ifs with hodd
  · have hsum_dvd : ((3 : ℤ) ^ j) ∣ 3 * (((a (m + 2) : ℤ) - x) + ((a (m + 1) : ℤ) - x)) :=
      int_dvd_mul_left 3 (int_dvd_add hm2 hm1)
    have hfp : ((3 : ℤ) ^ j) ∣ (6 * x + 1) - x := six_fp_add_one_sub j
    have htot := int_dvd_add hsum_dvd hfp
    have hcast : ((3 * (a (m + 2) + a (m + 1)) + 1 : ℕ) : ℤ) - x =
        3 * (((a (m + 2) : ℤ) - x) + ((a (m + 1) : ℤ) - x)) + ((6 * x + 1) - x) := by
      push_cast
      ring
    rw [hcast]
    exact htot
  · have heven : (a (m + 2) + a (m + 1)) % 2 = 0 := by omega
    have hmul2 : 2 * ((a (m + 2) + a (m + 1)) / 2) = a (m + 2) + a (m + 1) := by omega
    have h2cast : 2 * ((((a (m + 2) + a (m + 1)) / 2 : ℕ) : ℤ) - x) =
        ((a (m + 2) : ℤ) - x) + ((a (m + 1) : ℤ) - x) := by
      have hmc : (2 : ℤ) * (((a (m + 2) + a (m + 1)) / 2 : ℕ) : ℤ) =
          (a (m + 2) : ℤ) + (a (m + 1) : ℤ) := by exact_mod_cast hmul2
      omega
    apply cancel_two_dvd_pow_three
    rw [h2cast]
    exact int_dvd_add hm2 hm1

private lemma persist_all {j M : ℕ}
    (h1 : ((3 : ℤ) ^ j) ∣ (a (M + 1) : ℤ) - ((fpPair j).1 : ℤ))
    (h2 : ((3 : ℤ) ^ j) ∣ (a (M + 2) : ℤ) - ((fpPair j).1 : ℤ)) :
    ∀ d : ℕ, ((3 : ℤ) ^ j) ∣ (a (M + 1 + d) : ℤ) - ((fpPair j).1 : ℤ) ∧
      ((3 : ℤ) ^ j) ∣ (a (M + 2 + d) : ℤ) - ((fpPair j).1 : ℤ)
  | 0 => ⟨h1, h2⟩
  | d + 1 => by
    obtain ⟨hd1, hd2⟩ := persist_all h1 h2 d
    refine ⟨?_, ?_⟩
    · have heq : M + 1 + (d + 1) = M + 2 + d := by omega
      rw [heq]
      exact hd2
    · have heq1 : M + d + 1 = M + 1 + d := by omega
      have heq2 : M + d + 2 = M + 2 + d := by omega
      have heq3 : M + 2 + (d + 1) = (M + d) + 3 := by omega
      rw [heq3]
      exact persist_step (by rw [heq1]; exact hd1) (by rw [heq2]; exact hd2)

private lemma stabilize_fp (k : ℕ) :
    ∃ M : ℕ, ∀ n : ℕ, M < n → ((3 : ℤ) ^ k) ∣ (a n : ℤ) - ((fpPair k).1 : ℤ) := by
  induction k with
  | zero =>
    refine ⟨0, fun n _ => ?_⟩
    simp
  | succ k ih =>
    obtain ⟨M0, hM0⟩ := ih
    have hM0_next : ∀ n : ℕ, M0 < n →
        ((3 : ℤ) ^ k) ∣ (a n : ℤ) - ((fpPair (k + 1)).1 : ℤ) := by
      intro n hn
      have h1 := hM0 n hn
      have h2 := fpPair_step_dvd k
      have hsub := int_dvd_sub h1 h2
      have heq : ((a n : ℤ) - ((fpPair k).1 : ℤ)) -
          (((fpPair (k + 1)).1 : ℤ) - ((fpPair k).1 : ℤ)) =
          (a n : ℤ) - ((fpPair (k + 1)).1 : ℤ) := by ring
      rw [heq] at hsub
      exact hsub
    obtain ⟨u, hu, hu1, hu2⟩ := exists_even_odd_from M0
    have hodd_step1 : (a (u + 2) + a (u + 1)) % 2 = 1 := by omega
    have ha3_eq : a (u + 3) = 3 * (a (u + 2) + a (u + 1)) + 1 := a_odd_branch hodd_step1
    have ha3_even : a (u + 3) % 2 = 0 := by omega
    have hodd_step2 : (a ((u + 1) + 2) + a ((u + 1) + 1)) % 2 = 1 := by
      change (a (u + 3) + a (u + 2)) % 2 = 1
      omega
    have ha4_eq : a (u + 4) = 3 * (a (u + 3) + a (u + 2)) + 1 := by
      have hs := a_odd_branch hodd_step2
      exact hs
    have hu1_k : ((3 : ℤ) ^ k) ∣ (a (u + 1) : ℤ) - ((fpPair (k + 1)).1 : ℤ) :=
      hM0_next (u + 1) (by omega)
    have hu2_k : ((3 : ℤ) ^ k) ∣ (a (u + 2) : ℤ) - ((fpPair (k + 1)).1 : ℤ) :=
      hM0_next (u + 2) (by omega)
    have ha3_k1 : ((3 : ℤ) ^ (k + 1)) ∣ (a (u + 3) : ℤ) - ((fpPair (k + 1)).1 : ℤ) := by
      have hl := odd_step_lift hu2_k hu1_k
      have hc : (a (u + 3) : ℤ) = 3 * ((a (u + 2) : ℤ) + (a (u + 1) : ℤ)) + 1 := by
        rw [ha3_eq]
        push_cast
        ring
      rw [hc]
      exact hl
    have ha3_k : ((3 : ℤ) ^ k) ∣ (a (u + 3) : ℤ) - ((fpPair (k + 1)).1 : ℤ) :=
      dvd_trans ⟨3, by rw [pow_succ]⟩ ha3_k1
    have ha4_k1 : ((3 : ℤ) ^ (k + 1)) ∣ (a (u + 4) : ℤ) - ((fpPair (k + 1)).1 : ℤ) := by
      have hl := odd_step_lift ha3_k hu2_k
      have hc : (a (u + 4) : ℤ) = 3 * ((a (u + 3) : ℤ) + (a (u + 2) : ℤ)) + 1 := by
        rw [ha4_eq]
        push_cast
        ring
      rw [hc]
      exact hl
    refine ⟨u + 2, fun n hn => ?_⟩
    let d : ℕ := n - (u + 3)
    have hn_eq : n = (u + 2) + 1 + d := by omega
    rw [hn_eq]
    exact (persist_all (M := u + 2) (by have heq : (u + 2) + 1 = u + 3 := rfl; rw [heq]; exact ha3_k1)
      (by have heq : (u + 2) + 2 = u + 4 := rfl; rw [heq]; exact ha4_k1) d).1

theorem conjecture :
    ∀ k : ℕ, 0 < k → ∃ m : ℕ, ∀ n : ℕ, m < n → a n ≡ a (m + 1) [MOD (3^k)] := by
  intro k _
  obtain ⟨m, hm⟩ := stabilize_fp k
  refine ⟨m, fun n hn => ?_⟩
  have hn_dvd := hm n hn
  have hm1_dvd := hm (m + 1) (by omega)
  have hdiff : ((3 : ℤ) ^ k) ∣ (a n : ℤ) - (a (m + 1) : ℤ) := by
    have hsub := int_dvd_sub hn_dvd hm1_dvd
    have heq : ((a n : ℤ) - ((fpPair k).1 : ℤ)) - ((a (m + 1) : ℤ) - ((fpPair k).1 : ℤ)) =
        (a n : ℤ) - (a (m + 1) : ℤ) := by ring
    rw [heq] at hsub
    exact hsub
  have hcast_pow : ((3 : ℤ) ^ k) = ((3 ^ k : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast_pow] at hdiff
  have hzmod : (a n : ℤ) ≡ (a (m + 1) : ℤ) [ZMOD ((3 ^ k : ℕ) : ℤ)] :=
    (Int.modEq_iff_dvd.mpr (by
      rcases hdiff with ⟨q, hq⟩
      refine ⟨-q, ?_⟩
      calc
        (a (m + 1) : ℤ) - (a n : ℤ) = - ((a n : ℤ) - (a (m + 1) : ℤ)) := by ring
        _ = - (((3 ^ k : ℕ) : ℤ) * q) := by rw [hq]
        _ = ((3 ^ k : ℕ) : ℤ) * (-q) := by ring))
  exact Int.natCast_modEq_iff.mp hzmod

end OeisA105801
