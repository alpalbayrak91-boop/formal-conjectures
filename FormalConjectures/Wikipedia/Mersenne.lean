/-
Copyright 2025 The Formal Conjectures Authors.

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
# Conjectures about Mersenne primes

*References:*
- [Wikipedia: Mersenne conjectures](https://en.wikipedia.org/wiki/Mersenne_conjectures)
- [Wikipedia: Catalan's Mersenne conjecture](https://en.wikipedia.org/wiki/Catalan%27s_Mersenne_conjecture)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Prime_numbers)
- [Wikipedia: Wieferich prime](https://en.wikipedia.org/wiki/Wieferich_prime)
- [MathWorld: Catalan-Mersenne Number](https://mathworld.wolfram.com/Catalan-MersenneNumber.html)
- A. Rotkiewicz, *Sur les nombres de Mersenne dépourvus de diviseurs carrés et sur les nombres
  naturels $n$, tels que $n^2 \mid 2^n - 2$*, Mat. Vesnik **2** (17) (1965), 78–80.
-/

@[expose] public section

namespace Mersenne

namespace Nat

/--
A Wagstaff prime is a prime number of the form $(2^p+1)/3$.
-/
def GivesWagstaffPrime (p : ℕ) : Prop :=
  Odd p ∧ Nat.Prime ((2^p + 1) / 3)

/--
Holds when there is exists a number `k` such that $p = 2^k \\pm 1$ or $p = 4^k \\pm 3$.
-/
def IsSpecialForm (p : ℕ) : Prop :=
  ∃ k : ℕ, p = 2^k + 1 ∨ p = 2^k - 1 ∨ p = 4^k + 3 ∨ p = 4^k - 3

end Nat

open Mersenne

/--
The Catalan-Mersenne numbers, defined recursively by $c_0 = 2$ and
$c_{n+1} = 2^{c_n} - 1$.
-/
def catalanMersenne : ℕ → ℕ
  | 0 => 2
  | n + 1 => 2 ^ catalanMersenne n - 1

/--
A natural number `p` satisfies the statement of the New Mersenne Conjecture if whenever
two of the following conditions hold,
then all three must hold:
1. $2^p-1$ is prime
2. $(2^p+1)/3$ is prime
3. Exists a number `k` such that $p = 2^k \\pm 1$ or $p = 4^k \\pm 3$
-/
def NewMersenneConjectureStatement (p : ℕ) : Prop :=
  ((mersenne p).Prime ∧ p.GivesWagstaffPrime → p.IsSpecialForm) ∧
  ((mersenne p).Prime ∧ p.IsSpecialForm → p.GivesWagstaffPrime) ∧
  (p.GivesWagstaffPrime ∧ p.IsSpecialForm → (mersenne p).Prime)

/--
For any odd natural number `p` if two of the following conditions hold,
then all three must hold:
1. $2^p-1$ is prime
2. $(2^p+1)/3$ is prime
3. Exists a number `k` such that $p = 2^k \\pm 1$ or $p = 4^k \\pm 3$
-/
@[category research open, AMS 11]
theorem new_mersenne_conjecture (p : ℕ) (hp : Odd p) :
    NewMersenneConjectureStatement p := by
  sorry

/-- It suffices to check this conjecture for odd primes. The statement fails at `p = 2`:
`mersenne 2 = 3` is prime and `2 = 2 ^ 0 + 1`, but `2` gives no Wagstaff prime. -/
@[category textbook, AMS 11]
theorem new_mersenne_conjecture_of_prime :
    (∀ p, p.Prime → Odd p → NewMersenneConjectureStatement p) →
    ∀ p, Odd p → NewMersenneConjectureStatement p := by
  intro H p hp_odd
  by_cases hp_prime : p.Prime
  · exact H p hp_prime hp_odd
  suffices ¬Nat.GivesWagstaffPrime p by
    have hF1 : ¬(mersenne p).Prime := fun h => hp_prime h.of_mersenne
    refine ⟨?_, ?_, ?_⟩ <;> grind
  rintro ⟨_, hP⟩
  by_cases hp1 : p = 1
  · grind
  set q := p.minFac
  have hq_dvd : q ∣ p := Nat.minFac_dvd p
  have hq_ne2 : q ≠ 2 := fun h =>
    Nat.not_even_iff_odd.mpr hp_odd (even_iff_two_dvd.mpr (h ▸ hq_dvd))
  have hq_odd : Odd q := (Nat.minFac_prime hp1).odd_of_ne_two hq_ne2
  obtain ⟨s, hs⟩ := hq_dvd
  have hs_odd : Odd s := (Nat.odd_mul.mp (hs ▸ hp_odd)).2
  have hpow_dvd : 2 ^ q + 1 ∣ 2 ^ p + 1 := by
    grind [one_pow, ← pow_mul, Odd.nat_add_dvd_pow_add_pow (x := 2 ^ q) (y := 1) hs_odd]
  have h3q : 3 ∣ 2 ^ q + 1 := by
    grind [Odd.nat_add_dvd_pow_add_pow (x := 2) (y := 1)]
  have h3p : 3 ∣ 2 ^ p + 1 := h3q.trans hpow_dvd
  obtain ⟨k, hk⟩ := hpow_dvd
  set d := (2 ^ q + 1) / 3 with hd
  have hd_dvd : d ∣ (2 ^ p + 1) / 3 := by
    use k
    grind [mul_comm, Nat.mul_div_assoc, mul_comm]
  have h8 : 8 ≤ 2 ^ q := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by grind [(Nat.minFac_prime hp1).two_le])
  have hd_lt : d < (2 ^ p + 1) / 3 := by
    have hpow : 2 ^ q < 2 ^ p := by
      apply Nat.pow_lt_pow_right <;> grind [Nat.not_prime_iff_minFac_lt]
    grind [Nat.mul_div_cancel_left]
  rcases hP.eq_one_or_self_of_dvd d hd_dvd with h | h <;> grind

/-- The New Mersenne Conjecture statement holds for odd primes. -/
@[category research open, AMS 11]
theorem new_mersenne_conjecture.variants.prime (p : ℕ) (hp : p.Prime) (h : Odd p) :
    NewMersenneConjectureStatement p := by
  sorry

/--
Are there infinitely many Mersenne primes?
-/
@[category research open, question, AMS 11]
theorem infinitely_many_mersenne_primes :
  Set.Infinite { p : ℕ | (mersenne p).Prime } := by
    sorry

/--
The first five Catalan-Mersenne numbers $c_0, \ldots, c_4$ are known to be prime.
Catalan conjectured that they are prime "up to a certain limit".
Are all Catalan-Mersenne numbers $c_n$ with $n \geq 5$ prime?
-/
@[category research open, question, AMS 11]
theorem catalans_mersenne_conjecture :
    ∀ n ≥ 5, Nat.Prime (catalanMersenne n) := by
  sorry

/-- Checks `Squarefree (mersenne p)` at $p = 2, 3$ and at the first composite prime-exponent value
$M_{11} = 2047 = 23 \cdot 89$. -/
@[category test, AMS 11]
theorem squarefree_mersenne_small_primes :
    Squarefree (mersenne 2) ∧ Squarefree (mersenne 3) ∧ Squarefree (mersenne 11) := by
  decide +kernel

/-- Confirms that $M_0 = 0$ and $M_6 = 63 = 3^2 \cdot 7$ fail `Squarefree`, motivating the
restriction to prime exponents. -/
@[category test, AMS 11]
theorem not_squarefree_mersenne_zero_and_six :
    ¬ Squarefree (mersenne 0) ∧ ¬ Squarefree (mersenne 6) := by
  refine ⟨by rw [mersenne_zero]; exact not_squarefree_zero, fun h => ?_⟩
  have h3 : IsUnit (3 : ℕ) := h 3 ⟨7, rfl⟩
  rw [Nat.isUnit_iff] at h3
  omega

/-- At composite exponent $q = 6$, $3^2 \mid M_6 = 63$ even though $3$ is not a Wieferich prime. -/
@[category test, AMS 11]
theorem composite_index_sq_dvd_not_wieferich :
    3 ^ 2 ∣ mersenne 6 ∧ ¬ IsWieferichPrime 3 :=
  ⟨⟨7, rfl⟩, by decide⟩

/--
Is $M_p = 2^p - 1$ squarefree for every prime $p$?
-/
@[category research open, question, AMS 11]
theorem squarefree_mersenne_of_prime :
    ∀ p : ℕ, p.Prime → Squarefree (mersenne p) := by
  sorry

/--
For primes $q$ and $p$ with $p \mid M_q$, the square $p^2$ divides $M_q = 2^q - 1$ precisely when
`IsWieferichPrime p` holds. The unsolved-problems source states the forward direction from
$p^2 \mid M_q$ to `IsWieferichPrime p`; the converse under $p \mid M_q$ is added here.
-/
private lemma geom_sum_nat_mul_sub_one (a m : ℕ) (ha : 1 ≤ a) :
    (a - 1) * (∑ j ∈ Finset.range m, a ^ j) = a ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ a ^ m := Nat.one_le_pow m a ha
    have h2 : (a - 1) * a ^ m + a ^ m = a ^ (m + 1) := by
      calc (a - 1) * a ^ m + a ^ m = ((a - 1) + 1) * a ^ m := by ring
        _ = a * a ^ m := by rw [Nat.sub_add_cancel ha]
        _ = a ^ (m + 1) := by rw [pow_succ']
    omega

private lemma modEq_pow_two_gcd {p : ℕ} :
    ∀ a b : ℕ, 2 ^ a ≡ 1 [MOD p] → 2 ^ b ≡ 1 [MOD p] → 2 ^ Nat.gcd a b ≡ 1 [MOD p]
  | 0, _, _, hb => by simpa using hb
  | a + 1, b, ha, hb => by
    rw [Nat.gcd_succ]
    have hdiv : 2 ^ b = (2 ^ (a + 1)) ^ (b / (a + 1)) * 2 ^ (b % (a + 1)) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    have hpow1 : (2 ^ (a + 1)) ^ (b / (a + 1)) ≡ 1 [MOD p] := by
      simpa using ha.pow (b / (a + 1))
    have hmul : 1 * 2 ^ (b % (a + 1)) ≡ 2 ^ b [MOD p] := by
      calc 1 * 2 ^ (b % (a + 1))
          ≡ (2 ^ (a + 1)) ^ (b / (a + 1)) * 2 ^ (b % (a + 1)) [MOD p] :=
            hpow1.symm.mul_right _
        _ = 2 ^ b := hdiv.symm
    have hrem : 2 ^ (b % (a + 1)) ≡ 1 [MOD p] := by
      rw [one_mul] at hmul
      exact hmul.trans hb
    exact modEq_pow_two_gcd (b % (a + 1)) (a + 1) hrem ha
termination_by a _ => a
decreasing_by exact Nat.mod_lt b (Nat.succ_pos a)

@[category textbook, AMS 11]
theorem sq_dvd_mersenne_iff_isWieferichPrime
    {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hdvd : p ∣ mersenne q) :
    p ^ 2 ∣ mersenne q ↔ IsWieferichPrime p := by
  have : Fact p.Prime := ⟨hp⟩
  have hmers : mersenne q = 2 ^ q - 1 := rfl
  rw [hmers] at hdvd ⊢
  have hp_ne_two : p ≠ 2 := by
    intro hp2
    subst hp2
    rcases hdvd with ⟨k, hk⟩
    have h2q_even : 2 ∣ 2 ^ q := dvd_pow_self 2 hq.ne_zero
    rcases h2q_even with ⟨t, ht⟩
    have hpos : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by omega)
    omega
  have hp_gt2 : 2 < p := lt_of_le_of_ne hp.two_le hp_ne_two.symm
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd2
    omega
  have hflt_zmod : ((2 ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    push_cast
    exact ZMod.pow_card_sub_one_eq_one h2_ne0
  have hflt : 2 ^ (p - 1) ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ p).1 hflt_zmod
  have h2q_mod : 2 ^ q ≡ 1 [MOD p] := by
    rcases hdvd with ⟨k, hk⟩
    have hpos : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by omega)
    have heq : 2 ^ q = p * k + 1 := by omega
    rw [Nat.ModEq, heq, Nat.mul_add_mod_self_left]
  have hgcd_mod : 2 ^ Nat.gcd q (p - 1) ≡ 1 [MOD p] := modEq_pow_two_gcd q (p - 1) h2q_mod hflt
  have hq_dvd_pm1 : q ∣ p - 1 := by
    rcases hq.eq_one_or_self_of_dvd (Nat.gcd q (p - 1)) (Nat.gcd_dvd_left q (p - 1)) with h1 | hq_eq
    · rw [h1, pow_one] at hgcd_mod
      have hdvd1 : p ∣ 2 - 1 := (Nat.modEq_iff_dvd' (by omega)).1 hgcd_mod.symm
      exact False.elim (hp.not_dvd_one hdvd1)
    · rw [← hq_eq]
      exact Nat.gcd_dvd_right q (p - 1)
  rcases hq_dvd_pm1 with ⟨m, hm⟩
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this
    omega
  have hm_lt_p : m < p := by
    have hq2 : 2 ≤ q := hq.two_le
    have hqm : 2 * m ≤ q * m := Nat.mul_le_mul_right m hq2
    omega
  let a := 2 ^ q
  let S := ∑ j ∈ Finset.range m, a ^ j
  have hS_mod : S ≡ m [MOD p] := by
    have hsum : ∑ j ∈ Finset.range m, (a : ZMod p) ^ j = ∑ _j ∈ Finset.range m, (1 : ZMod p) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have ha1 : ((a : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff a 1 p).2 h2q_mod
      push_cast at ha1
      rw [ha1, one_pow]
    have hcast : ((S : ℕ) : ZMod p) = (m : ZMod p) := by
      dsimp [S]
      rw [Nat.cast_sum]
      simp only [Nat.cast_pow]
      rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact (ZMod.natCast_eq_natCast_iff S m p).1 hcast
  have hp_not_dvd_S : ¬ p ∣ S := by
    intro hdS
    have hd_m : p ∣ m := (Nat.ModEq.dvd_iff hS_mod dvd_rfl).1 hdS
    have : p ≤ m := Nat.le_of_dvd (by omega) hd_m
    omega
  have hcop : Nat.Coprime p S := hp.coprime_iff_not_dvd.2 hp_not_dvd_S
  have hfact : 2 ^ (p - 1) - 1 = (a - 1) * S := by
    have hpm1 : 2 ^ (p - 1) = a ^ m := by
      dsimp [a]
      rw [hm, pow_mul]
    have ha1 : 1 ≤ a := Nat.one_le_pow q 2 (by omega)
    rw [hpm1, geom_sum_nat_mul_sub_one a m ha1]
  rcases hdvd with ⟨k, hk⟩
  unfold IsWieferichPrime
  rw [isWieferichPrimeBase_iff, sq, hk, hfact, hk]
  constructor
  · intro hsq
    refine ⟨hp, ?_⟩
    rcases hsq with ⟨t, ht⟩
    exact ⟨t * S, by rw [ht]; ring⟩
  · rintro ⟨-, hsq⟩
    have hmul : p * p ∣ p * (k * S) := by simpa [mul_assoc] using hsq
    have hp_ks : p ∣ k * S := (mul_dvd_mul_iff_left hp.ne_zero).1 hmul
    have hp_k : p ∣ k := hcop.dvd_of_dvd_mul_right hp_ks
    exact mul_dvd_mul_left p hp_k


/--
Rotkiewicz's theorem (1965): if infinitely many values $M_n = 2^n - 1$ are squarefree, then
infinitely many primes fail `IsWieferichPrime`. Allowing $n$ to range over all natural numbers
rather than only primes gives the stronger form of this implication.
-/
@[category research solved, AMS 11]
theorem rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne :
    {n : ℕ | Squarefree (mersenne n)}.Infinite →
      {p : ℕ | p.Prime ∧ ¬ IsWieferichPrime p}.Infinite := by
  sorry

end Mersenne
