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
module

public import FormalConjecturesUtil

/-!
# Eswarathasan–Levine conjectures on harmonic numerators

Given a prime $p$, write $J_p$ for the set of indices $n \ge 1$ where $p$ divides the reduced
numerator of $H_n = \sum_{k=1}^n \frac{1}{k}$ (for instance $J_2 = \emptyset$ and
$J_3 = \{2, 7, 22\}$). Arulappah Eswarathasan and Eugene Levine (1991) showed that
$\{p - 1, p^2 - p, p^2 - 1\} \subseteq J_p$ whenever $p \ge 5$, called a prime $p \ge 5$ a
*harmonic prime* ([OEIS A092101](https://oeis.org/A092101)) when $J_p$ consists solely of those
three elements ($|J_p| = 3$), and conjectured both that every $J_p$ is finite and that infinitely
many harmonic primes exist. David W. Boyd (1994) confirmed finiteness of $J_p$ for all primes
$p \le 547$ aside from $83, 127, 397$ and proposed a $1 / e$ relative density heuristic for harmonic
primes.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Harmonic_number#Arithmetic_properties)
- [OEIS A092101](https://oeis.org/A092101)
- A. Eswarathasan and E. Levine (1991), Discrete Math. **91**, no. 3, 249–257.
- D. W. Boyd (1994), Experiment. Math. **3**, no. 4, 287–302.
-/

@[expose] public section

namespace EswarathasanLevineConjecture

/-- Indices $n \ge 1$ whose $n$-th harmonic sum $H_n$ has reduced numerator divisible by $p$.
The bound $1 \le n$ rules out $n = 0$, where `harmonic 0 = 0` has numerator $0$. -/
def harmonicNumDivisibleSet (p : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ (p : ℤ) ∣ (harmonic n).num}

/-- A prime $p \ge 5$ is a *harmonic prime* ([OEIS A092101](https://oeis.org/A092101)) if $J_p$ has
cardinality $3$, i.e. $J_p = \{p - 1, p^2 - p, p^2 - 1\}$. Note that $p = 3$ also satisfies
$|J_3| = 3$ via $J_3 = \{2, 7, 22\}$, so Boyd (1994) and [OEIS A092101](https://oeis.org/A092101)
require $5 \le p$; this single-prime convention does not affect
`eswarathasan_levine_harmonic_primes_infinite`. -/
def IsHarmonicPrime (p : ℕ) : Prop :=
  p.Prime ∧ 5 ≤ p ∧ (harmonicNumDivisibleSet p).ncard = 3

/-- Boundary and small-index check at $p = 3$: $0, 1, 3 \notin J_3$ whereas $2 \in J_3$
($H_2 = 3/2$). -/
@[category test, AMS 11]
theorem harmonicNumDivisibleSet_three_small :
    0 ∉ harmonicNumDivisibleSet 3 ∧
      1 ∉ harmonicNumDivisibleSet 3 ∧
      2 ∈ harmonicNumDivisibleSet 3 ∧
      3 ∉ harmonicNumDivisibleSet 3 := by
  simp only [harmonicNumDivisibleSet, Set.mem_ofPred_eq]
  norm_num [harmonic]

/-- For $p = 2$, none of $0, 1, 2, 3, 4$ belong to $J_2$. -/
@[category test, AMS 11]
theorem harmonicNumDivisibleSet_two_small :
    ∀ n ∈ ({0, 1, 2, 3, 4} : Finset ℕ), n ∉ harmonicNumDivisibleSet 2 := by
  intro n hn
  fin_cases hn <;> simp [harmonicNumDivisibleSet, harmonic] <;> norm_num

/-- Every $H_n$ with $n \ge 1$ has odd reduced numerator, hence $J_2 = \emptyset$. -/
private lemma rat_cross_add (r s : ℚ) :
    (r + s).num * (r.den : ℤ) * (s.den : ℤ) =
      (r.num * (s.den : ℤ) + s.num * (r.den : ℤ)) * ((r + s).den : ℤ) := by
  have hq : (((r + s).num * (r.den : ℤ) * (s.den : ℤ) : ℤ) : ℚ) =
      (((r.num * (s.den : ℤ) + s.num * (r.den : ℤ)) * ((r + s).den : ℤ) : ℤ) : ℚ) := by
    push_cast
    have h1 : (r + s) * ((r + s).den : ℚ) = ((r + s).num : ℚ) := Rat.mul_den_eq_num (r + s)
    have h2 : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
    have h3 : s * (s.den : ℚ) = (s.num : ℚ) := Rat.mul_den_eq_num s
    calc ((r + s).num : ℚ) * (r.den : ℚ) * (s.den : ℚ)
        = ((r + s) * ((r + s).den : ℚ)) * (r.den : ℚ) * (s.den : ℚ) := by rw [h1]
      _ = ((r * (r.den : ℚ)) * (s.den : ℚ) + (s * (s.den : ℚ)) * (r.den : ℚ)) * ((r + s).den : ℚ) := by ring
      _ = ((r.num : ℚ) * (s.den : ℚ) + (s.num : ℚ) * (r.den : ℚ)) * ((r + s).den : ℚ) := by rw [h2, h3]
  exact Int.cast_inj.1 hq

private lemma odd_den_add {r s : ℚ} (hr : Odd r.den) (hs : Odd s.den) : Odd (r + s).den := by
  have hcross := rat_cross_add r s
  have hdvd_int : ((r + s).den : ℤ) ∣ (r + s).num * ((r.den * s.den : ℕ) : ℤ) :=
    ⟨r.num * (s.den : ℤ) + s.num * (r.den : ℤ), by push_cast; linarith⟩
  have hdvd_nat : (r + s).den ∣ (r + s).num.natAbs * (r.den * s.den) := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.2 hdvd_int
  have hdvd_prod : (r + s).den ∣ r.den * s.den :=
    (r + s).reduced.symm.dvd_of_dvd_mul_left hdvd_nat
  rcases hdvd_prod with ⟨k, hk⟩
  have hodd_prod : Odd (r.den * s.den) := hr.mul hs
  rw [hk] at hodd_prod
  exact (Nat.odd_mul.1 hodd_prod).1

private lemma even_den_add_odd_den {r s : ℚ} (hr : Even r.den) (hs : Odd s.den) :
    Even (r + s).den := by
  have hnot2_num : ¬ 2 ∣ r.num.natAbs := by
    intro h2
    have hdvd : 2 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd h2 (even_iff_two_dvd.1 hr)
    rw [r.reduced] at hdvd
    omega
  have hodd_rnum : Odd r.num := Int.natAbs_odd.1 (Nat.odd_iff.2 (by omega))
  have hodd_sden : Odd (s.den : ℤ) := by rcases hs with ⟨t, ht⟩; exact ⟨t, by push_cast [ht]; ring⟩
  have heven_rden : Even (r.den : ℤ) := by rcases hr with ⟨t, ht⟩; exact ⟨t, by push_cast [ht]; ring⟩
  have hN_odd : Odd (r.num * (s.den : ℤ) + s.num * (r.den : ℤ)) :=
    (hodd_rnum.mul hodd_sden).add_even (heven_rden.mul_left s.num)
  have hcross := rat_cross_add r s
  have heven_lhs : Even ((r + s).num * (r.den : ℤ) * (s.den : ℤ)) :=
    (heven_rden.mul_left (r + s).num).mul_right (s.den : ℤ)
  rw [hcross] at heven_lhs
  rcases Int.even_mul.1 heven_lhs with hEvenN | hEvenDen
  · exact False.elim ((Int.not_even_iff_odd.2 hN_odd) hEvenN)
  · rcases hEvenDen with ⟨t, ht⟩; exact ⟨t.natAbs, by omega⟩

private lemma odd_inv_nat_den {m : ℕ} (hm : Odd m) : Odd (((m : ℕ) : ℚ)⁻¹).den := by
  have hm_pos : 0 < m := by rcases hm with ⟨k, rfl⟩; omega
  set q : ℚ := ((m : ℕ) : ℚ)⁻¹
  have hq : q * ((m : ℕ) : ℚ) = 1 := inv_mul_cancel₀ (by positivity)
  have hcross : q.num * (m : ℤ) = (q.den : ℤ) := by
    have h1 : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    have h2 : ((q.num * (m : ℤ) : ℤ) : ℚ) = ((q.den : ℤ) : ℚ) := by
      push_cast
      calc (q.num : ℚ) * (m : ℚ)
          = (q * (q.den : ℚ)) * (m : ℚ) := by rw [h1]
        _ = (q * (m : ℚ)) * (q.den : ℚ) := by ring
        _ = (q.den : ℚ) := by rw [hq, one_mul]
    exact Int.cast_inj.1 h2
  have hdvd : q.den ∣ m := by
    have hdvd2 : (q.den : ℤ) ∣ q.num * (m : ℤ) := ⟨1, by linarith⟩
    have hnat : q.den ∣ q.num.natAbs * m := by
      have h := Int.natAbs_dvd_natAbs.2 hdvd2
      rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h
    exact q.reduced.symm.dvd_of_dvd_mul_left hnat
  rcases hdvd with ⟨t, ht⟩
  have hodd : Odd m := hm
  rw [ht] at hodd
  exact (Nat.odd_mul.1 hodd).1

private def oddHarmonic : ℕ → ℚ
  | 0 => 0
  | n + 1 => if Odd (n + 1) then oddHarmonic n + ((n + 1 : ℕ) : ℚ)⁻¹ else oddHarmonic n

private lemma odd_oddHarmonic_den : ∀ n : ℕ, Odd (oddHarmonic n).den
  | 0 => by simp [oddHarmonic]
  | n + 1 => by
    simp only [oddHarmonic]
    split_ifs with h
    · exact odd_den_add (odd_oddHarmonic_den n) (odd_inv_nat_den h)
    · exact odd_oddHarmonic_den n

private lemma harmonic_eq_half_add_oddHarmonic : ∀ n : ℕ,
    harmonic n = (2 : ℚ)⁻¹ * harmonic (n / 2) + oddHarmonic n
  | 0 => by simp [oddHarmonic]
  | n + 1 => by
    rw [harmonic_succ, oddHarmonic]
    split_ifs with hodd
    · rcases hodd with ⟨k, hk⟩
      have hdiv : (n + 1) / 2 = n / 2 := by omega
      rw [hdiv, harmonic_eq_half_add_oddHarmonic n]
      ring
    · have heven : Even (n + 1) := Nat.not_odd_iff_even.1 hodd
      rcases heven with ⟨k, hk⟩
      have hk_pos : 1 ≤ k := by omega
      have hdiv1 : (n + 1) / 2 = (k - 1) + 1 := by omega
      have hdiv0 : n / 2 = k - 1 := by omega
      rw [hdiv1, harmonic_succ, harmonic_eq_half_add_oddHarmonic n, hdiv0]
      have hk1 : k - 1 + 1 = k := by omega
      have hnk : n + 1 = 2 * k := by omega
      rw [hk1, hnk]
      push_cast
      rw [show (2 * (k : ℚ))⁻¹ = (2 : ℚ)⁻¹ * (k : ℚ)⁻¹ by rw [mul_inv]]
      ring

private lemma even_half_mul_den {q : ℚ} (hq : Odd q.num.natAbs) : Even (((2 : ℚ)⁻¹ * q).den) := by
  set r : ℚ := (2 : ℚ)⁻¹ * q
  have hcross : 2 * r.num * (q.den : ℤ) = q.num * (r.den : ℤ) := by
    have h1 : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
    have h2 : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    have hq_eq : ((2 * r.num * (q.den : ℤ) : ℤ) : ℚ) = ((q.num * (r.den : ℤ) : ℤ) : ℚ) := by
      push_cast
      calc 2 * (r.num : ℚ) * (q.den : ℚ)
          = 2 * (r * (r.den : ℚ)) * (q.den : ℚ) := by rw [h1]
        _ = (2 * ((2 : ℚ)⁻¹ * q)) * (q.den : ℚ) * (r.den : ℚ) := by dsimp [r]; ring
        _ = (q * (q.den : ℚ)) * (r.den : ℚ) := by ring
        _ = (q.num : ℚ) * (r.den : ℚ) := by rw [h2]
    exact Int.cast_inj.1 hq_eq
  have heven_lhs : Even (2 * r.num * (q.den : ℤ)) := ⟨r.num * (q.den : ℤ), by ring⟩
  rw [hcross] at heven_lhs
  have hodd_qnum : Odd q.num := Int.natAbs_odd.1 hq
  rcases Int.even_mul.1 heven_lhs with hEvenQ | hEvenR
  · exact False.elim ((Int.not_even_iff_odd.2 hodd_qnum) hEvenQ)
  · rcases hEvenR with ⟨t, ht⟩; exact ⟨t.natAbs, by omega⟩

private lemma odd_harmonic_num_natAbs : ∀ n : ℕ, 1 ≤ n → Odd (harmonic n).num.natAbs
  | 0, h => by omega
  | 1, _ => by simp [harmonic]
  | n + 2, _ => by
    have hm_pos : 1 ≤ (n + 2) / 2 := by omega
    have hm_lt : (n + 2) / 2 < n + 2 := by omega
    have ih : Odd (harmonic ((n + 2) / 2)).num.natAbs := odd_harmonic_num_natAbs ((n + 2) / 2) hm_pos
    have heven_den : Even (harmonic (n + 2)).den := by
      rw [harmonic_eq_half_add_oddHarmonic (n + 2)]
      exact even_den_add_odd_den (even_half_mul_den ih) (odd_oddHarmonic_den (n + 2))
    have hnot2 : ¬ 2 ∣ (harmonic (n + 2)).num.natAbs := by
      intro h2
      have hdvd : 2 ∣ Nat.gcd (harmonic (n + 2)).num.natAbs (harmonic (n + 2)).den :=
        Nat.dvd_gcd h2 (even_iff_two_dvd.1 heven_den)
      rw [(harmonic (n + 2)).reduced] at hdvd
      omega
    exact Nat.odd_iff.2 (by omega)
termination_by n => n

@[category textbook, AMS 11]
theorem harmonicNumDivisibleSet_two_empty : harmonicNumDivisibleSet 2 = ∅ := by
  ext n
  simp only [harmonicNumDivisibleSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hn hdvd
  have hodd : Odd (harmonic n).num := Int.natAbs_odd.1 (odd_harmonic_num_natAbs n hn)
  exact (Int.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hdvd)


/-- Eswarathasan–Levine inclusion theorem (1991): every prime $p \ge 5$ satisfies
$\{p - 1, p^2 - p, p^2 - 1\} \subseteq J_p$ (using Wolstenholme's theorem at $p - 1$; cf.
`WolstenholmePrime.wolstenholme_theorem` and `WolstenholmePrime.wolstenholme_harmonic`). -/
@[category research solved, AMS 11]
theorem eswarathasan_levine_three_elements_subset {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ({p - 1, p ^ 2 - p, p ^ 2 - 1} : Set ℕ) ⊆ harmonicNumDivisibleSet p := by
  sorry

/-- Eswarathasan–Levine finiteness conjecture (1991): $J_p$ is finite for every prime $p$. -/
@[category research open, AMS 11]
theorem eswarathasan_levine_harmonic_conjecture {p : ℕ} (hp : p.Prime) :
    (harmonicNumDivisibleSet p).Finite := by
  sorry

/-- Eswarathasan–Levine harmonic-prime conjecture (1991): infinitely many primes $p$ satisfy
$|J_p| = 3$. -/
@[category research open, AMS 11]
theorem eswarathasan_levine_harmonic_primes_infinite :
    {p : ℕ | IsHarmonicPrime p}.Infinite := by
  sorry

end EswarathasanLevineConjecture
