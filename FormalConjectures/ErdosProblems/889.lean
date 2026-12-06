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
# Erdős Problem 889

*Reference:* [erdosproblems.com/889](https://www.erdosproblems.com/889)
-/

@[expose] public section

open Finset Nat Filter Topology

namespace Erdos889

/--
$v(n,k)$ counts the prime factors of $n+k$ which do not divide $n+i$
for all $0 \le i < k$.
-/
def v (n k : ℕ) : ℕ :=
  ((n + k).primeFactors.filter (fun p =>
    ∀ i ∈ range k, ¬ p ∣ n + i)).card

/--
$v_0(n)$ is the supremum of $v(n,k)$ for all $k \ge 0$.
-/
noncomputable def v₀ (n : ℕ) : ℕ∞ :=
  ⨆ k, (v n k : ℕ∞)

/--
Let $v(n,k)$ count the prime factors of $n+k$ which
do not divide $n+i$ for $0\leq i < k$. Is it true that
$v_0(n)=\max_{k\geq 0}v(n,k)\to \infty$ as $n\to \infty$?
-/
@[category research open, AMS 11]
theorem erdos_889 : Tendsto v₀ atTop (𝓝 ⊤) := by
  sorry

/--
$v_0(n) > 1$ for all $n$ except $n$ = 0, 1, 2, 3, 4, 7, 8, 16

[ErSe67] Erdős, P. and Selfridge, J. L., Some problems on the prime factors of consecutive integers. Illinois J. Math. (1967), 428--430.
-/
private lemma pow_four_mod_three (m : ℕ) : 4 ^ m % 3 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma pow_nine_mod_four (m : ℕ) : 9 ^ m % 4 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma pow_eightyone_mod_sixteen (m : ℕ) : 81 ^ m % 16 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma pow_three_mod_eight (a : ℕ) : 3 ^ a % 8 = 1 ∨ 3 ^ a % 8 = 3 := by
  induction a with
  | zero => left; rfl
  | succ a ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h]
    · right; rfl
    · left; rfl

private lemma pow_two_add_one_ne_pow_three {a b : ℕ} (ha : 4 ≤ a) : 2 ^ a + 1 ≠ 3 ^ b := by
  intro h
  have h16 : 16 ∣ 2 ^ a := by
    have : 2 ^ 4 ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha
    simpa using this
  have hmod : 3 ^ b % 16 = 1 := by
    rw [← h]
    omega
  have hdiv : 3 ^ b = 81 ^ (b / 4) * 3 ^ (b % 4) := by
    have hb : b = 4 * (b / 4) + b % 4 := (Nat.div_add_mod b 4).symm
    conv_lhs => rw [hb, pow_add, pow_mul]
    rfl
  have hrem : 3 ^ (b % 4) % 16 = 1 := by
    rw [hdiv, Nat.mul_mod, pow_eightyone_mod_sixteen] at hmod
    simpa using hmod
  have hb4 : b % 4 = 0 := by
    rcases (by omega : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3) with hr | hr | hr | hr
    · exact hr
    · rw [hr] at hrem; simp at hrem
    · rw [hr] at hrem; simp at hrem
    · rw [hr] at hrem; simp at hrem
  set c := b / 4
  have hb_eq : b = 4 * c := by omega
  have hc_pos : 1 ≤ c := by
    by_contra hc0
    have hc_eq : c = 0 := by omega
    rw [hb_eq, hc_eq] at h
    have : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
    omega
  have h9 : 9 ≤ 3 ^ (2 * c) := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ (2 * c) := Nat.pow_le_pow_right (by decide) (by omega)
  set x := 3 ^ (2 * c)
  have hsq : 3 ^ b = x * x := by
    rw [hb_eq, show 4 * c = 2 * c + 2 * c by omega, pow_add]
  have hmul : (x - 1) * (x + 1) = 2 ^ a := by
    have hx1 : (x - 1) * (x + 1) + 1 = x * x := by
      have hstep : (x - 1) * (x + 1) = (x - 1) * x + (x - 1) := by
        rw [Nat.mul_add, mul_one]
      have hstep2 : (x - 1) * x + x = x * x := by
        calc (x - 1) * x + x = (x - 1) * x + 1 * x := by rw [one_mul]
          _ = (x - 1 + 1) * x := by rw [← Nat.add_mul]
          _ = x * x := by rw [Nat.sub_add_cancel (by omega)]
      omega
    omega
  have hdvd : x + 1 ∣ 2 ^ a := ⟨x - 1, by rw [mul_comm, hmul]⟩
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨k, _, hk⟩
  have hk2 : 2 ≤ k := by
    by_contra hklt
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp at hk <;> omega
  have h4dvd : 4 ∣ x + 1 := by
    rw [hk]
    have : 2 ^ 2 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk2
    simpa using this
  have hmod4 : x % 4 = 1 := by
    show 3 ^ (2 * c) % 4 = 1
    rw [pow_mul]
    exact pow_nine_mod_four c
  omega

private lemma pow_two_sub_one_ne_pow_three {a b : ℕ} (hb : 3 ≤ b) : 2 ^ b - 1 ≠ 3 ^ a := by
  intro h
  have h8 : 8 ∣ 2 ^ b := by
    have : 2 ^ 3 ∣ 2 ^ b := Nat.pow_dvd_pow 2 hb
    simpa using this
  have hge : 8 ≤ 2 ^ b := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb
  have hmod7 : (2 ^ b - 1) % 8 = 7 := by omega
  rw [h] at hmod7
  rcases pow_three_mod_eight a with h1 | h3 <;> omega

private lemma three_dvd_pow_two_add_one {k : ℕ} (hk : Odd k) : 3 ∣ 2 ^ k + 1 := by
  rcases hk with ⟨m, rfl⟩
  apply Nat.dvd_of_mod_eq_zero
  have hmod : 2 ^ (2 * m + 1) % 3 = 2 := by
    rw [pow_succ, pow_mul, Nat.mul_mod]
    have h4 : (2 ^ 2) ^ m % 3 = 1 := pow_four_mod_three m
    rw [h4]
  rw [Nat.add_mod, hmod]

private lemma three_dvd_pow_two_sub_one {k : ℕ} (hk : Even k) : 3 ∣ 2 ^ k - 1 := by
  rcases hk with ⟨m, rfl⟩
  apply Nat.dvd_of_mod_eq_zero
  have hge : 1 ≤ 2 ^ (m + m) := Nat.one_le_pow _ 2 (by decide)
  have hmod : 2 ^ (m + m) % 3 = 1 := by
    rw [← two_mul, pow_mul]
    exact pow_four_mod_three m
  omega

private lemma eq_prime_pow_of_primeFactors_card_le_one {m : ℕ} (hm : 2 ≤ m)
    (hcard : m.primeFactors.card ≤ 1) : ∃ p a, p.Prime ∧ 1 ≤ a ∧ m = p ^ a := by
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hcard1 : m.primeFactors.card = 1 := le_antisymm hcard hne.card_pos
  rcases Finset.card_eq_one.mp hcard1 with ⟨p, hp⟩
  have hpmem : p ∈ m.primeFactors := by rw [hp]; simp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpmem
  refine ⟨p, m.factorization p, hp_prime, ?_, ?_⟩
  · have hpos : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
    omega
  · have hprod := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization, hp, Finset.prod_singleton] at hprod
    exact hprod.symm

private lemma two_le_primeFactors_card_pow_two_add_one {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k) :
    2 ≤ (2 ^ k + 1).primeFactors.card := by
  by_contra hlt
  have hge : 2 ≤ 2 ^ k + 1 := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega
  rcases eq_prime_pow_of_primeFactors_card_le_one (m := 2 ^ k + 1) hge (by omega) with
    ⟨p, a, hp, _, heq⟩
  have h3dvd : 3 ∣ p ^ a := by
    rw [← heq]
    exact three_dvd_pow_two_add_one hodd
  have h3p : 3 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3dvd
  have hp3 : p = 3 := (hp.dvd_iff_eq (by decide)).mp h3p
  subst hp3
  exact pow_two_add_one_ne_pow_three (by omega : 4 ≤ k) heq

private lemma one_lt_v0_of_two_le_v {n k : ℕ} (h : 2 ≤ v n k) : 1 < v₀ n := by
  have h1 : (1 : ℕ∞) < (2 : ℕ∞) := by decide
  have h2 : (2 : ℕ∞) ≤ (v n k : ℕ∞) := Nat.cast_le.mpr h
  have h3 : (v n k : ℕ∞) ≤ v₀ n := le_iSup (fun m => (v n m : ℕ∞)) k
  exact lt_of_lt_of_le h1 (le_trans h2 h3)

@[category research solved, AMS 11]
theorem erdos_889.variants.v0_gt_1 :
    ∀ n : ℕ, n ∉ ({0, 1, 2, 3, 4, 7, 8, 16} : Finset ℕ) → 1 < v₀ n := by
  intro n hn
  have hn_ge : 5 ≤ n := by
    by_contra hlt
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl | rfl | rfl <;>
      simp at hn
  have hn7 : n ≠ 7 := by intro h; subst h; simp at hn
  have hn8 : n ≠ 8 := by intro h; subst h; simp at hn
  have hn16 : n ≠ 16 := by intro h; subst h; simp at hn
  by_cases h0 : 2 ≤ n.primeFactors.card
  · apply one_lt_v0_of_two_le_v (k := 0)
    simpa [v] using h0
  by_cases h1 : 2 ≤ (n + 1).primeFactors.card
  · apply one_lt_v0_of_two_le_v (k := 1)
    have hsub : (n + 1).primeFactors ⊆
        (n + 1).primeFactors.filter (fun p => ∀ i ∈ range 1, ¬ p ∣ n + i) := by
      intro p hp
      rw [Finset.mem_filter]
      refine ⟨hp, fun i hi => ?_⟩
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      intro hpn
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpn1 : p ∣ n + 1 := Nat.dvd_of_mem_primeFactors hp
      have hp1 : p ∣ 1 := (Nat.dvd_add_right hpn).mp hpn1
      exact hp_prime.not_dvd_one hp1
    exact le_trans h1 (Finset.card_le_card hsub)
  rcases eq_prime_pow_of_primeFactors_card_le_one (m := n) (by omega) (by omega) with
    ⟨p, a, hp, ha, hnp⟩
  rcases eq_prime_pow_of_primeFactors_card_le_one (m := n + 1) (by omega) (by omega) with
    ⟨q, b, hq, hb, hnq⟩
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h2p : 2 ∣ p ^ a := ⟨m, by omega⟩
    have hp2 : p = 2 := (hp.dvd_iff_eq (by decide)).mp (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2p)
    subst hp2
    have ha5 : 5 ≤ a := by
      by_contra halt
      rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4) with rfl | rfl | rfl | rfl <;>
        simp at hnp <;> omega
    rcases Nat.even_or_odd a with haeven | haodd
    · apply one_lt_v0_of_two_le_v (k := 2)
      have ha1_ge : 5 ≤ a - 1 := by
        rcases haeven with ⟨t, rfl⟩
        omega
      have ha1_odd : Odd (a - 1) := by
        rcases haeven with ⟨t, rfl⟩
        exact ⟨t - 1, by omega⟩
      have hcard := two_le_primeFactors_card_pow_two_add_one ha1_ge ha1_odd
      have hsub : (2 ^ (a - 1) + 1).primeFactors ⊆
          (n + 2).primeFactors.filter (fun r => ∀ i ∈ range 2, ¬ r ∣ n + i) := by
        intro r hr
        have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hr_dvd : r ∣ 2 ^ (a - 1) + 1 := Nat.dvd_of_mem_primeFactors hr
        have hr_ne2 : r ≠ 2 := by
          intro hr2
          subst hr2
          have h2pow : 2 ∣ 2 ^ (a - 1) := dvd_pow_self 2 (by omega)
          have h2one : 2 ∣ 1 := (Nat.dvd_add_right h2pow).mp hr_dvd
          omega
        have hn2 : n + 2 = 2 * (2 ^ (a - 1) + 1) := by
          rw [hnp]
          have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
            conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ, mul_comm]
          omega
        have hr_n2 : r ∣ n + 2 := dvd_trans hr_dvd ⟨2, by omega⟩
        rw [Finset.mem_filter]
        refine ⟨Nat.mem_primeFactors.mpr ⟨hr_prime, hr_n2, by omega⟩, fun i hi hdvd_ni => ?_⟩
        have hi_lt : i < 2 := Finset.mem_range.mp hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · rw [add_zero, hnp] at hdvd_ni
          have hr2 : r ∣ 2 := Nat.Prime.dvd_of_dvd_pow hr_prime hdvd_ni
          exact hr_ne2 ((Nat.prime_two.dvd_iff_eq hr_prime.ne_one).mp hr2).symm
        · have hr1 : r ∣ 1 := by
            have : n + 2 = (n + 1) + 1 := by omega
            rw [this] at hr_n2
            exact (Nat.dvd_add_right hdvd_ni).mp hr_n2
          exact hr_prime.not_dvd_one hr1
      exact le_trans hcard (Finset.card_le_card hsub)
    · have hcard := two_le_primeFactors_card_pow_two_add_one ha5 haodd
      rw [← hnp] at hcard
      omega
  · have h2q : 2 ∣ q ^ b := ⟨m + 1, by omega⟩
    have hq2 : q = 2 := (hq.dvd_iff_eq (by decide)).mp (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2q)
    subst hq2
    have hb4 : 4 ≤ b := by
      by_contra hblt
      rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl <;>
        simp at hnq <;> omega
    rcases Nat.even_or_odd b with hbeven | hbodd
    · have h3dvd : 3 ∣ p ^ a := by
        have : p ^ a = 2 ^ b - 1 := by omega
        rw [this]
        exact three_dvd_pow_two_sub_one hbeven
      have hp3 : p = 3 := (hp.dvd_iff_eq (by decide)).mp (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3dvd)
      subst hp3
      exact False.elim (pow_two_sub_one_ne_pow_three (by omega : 3 ≤ b) (by omega : 2 ^ b - 1 = 3 ^ a))
    · apply one_lt_v0_of_two_le_v (k := 2)
      have hb5 : 5 ≤ b := by
        rcases hbodd with ⟨t, rfl⟩
        omega
      have hcard := two_le_primeFactors_card_pow_two_add_one hb5 hbodd
      have hn2 : n + 2 = 2 ^ b + 1 := by omega
      rw [← hn2] at hcard
      have hsub : (n + 2).primeFactors ⊆
          (n + 2).primeFactors.filter (fun r => ∀ i ∈ range 2, ¬ r ∣ n + i) := by
        intro r hr
        have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hr_n2 : r ∣ n + 2 := Nat.dvd_of_mem_primeFactors hr
        have hr_ne2 : r ≠ 2 := by
          intro hr2
          subst hr2
          have h2pow : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
          rw [hn2] at hr_n2
          have h2one : 2 ∣ 1 := (Nat.dvd_add_right h2pow).mp hr_n2
          omega
        rw [Finset.mem_filter]
        refine ⟨hr, fun i hi hdvd_ni => ?_⟩
        have hi_lt : i < 2 := Finset.mem_range.mp hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · rw [add_zero] at hdvd_ni
          have hr2 : r ∣ 2 := (Nat.dvd_add_right hdvd_ni).mp hr_n2
          exact hr_ne2 ((Nat.prime_two.dvd_iff_eq hr_prime.ne_one).mp hr2).symm
        · rw [hnq] at hdvd_ni
          have hr2 : r ∣ 2 := Nat.Prime.dvd_of_dvd_pow hr_prime hdvd_ni
          exact hr_ne2 ((Nat.prime_two.dvd_iff_eq hr_prime.ne_one).mp hr2).symm
      exact le_trans hcard (Finset.card_le_card hsub)

/--
$v_l(n)$ is the supremum of $v(n,k)$ for all $k \ge l$
-/
noncomputable def v_l (l n : ℕ) : ℕ∞ :=
  ⨆ k ≥ l, (v n k : ℕ∞)

/--
Let $v_l(n) = \max_{k\geq l} v(n,k)$. For every fixed $l$,
$v_l(n) \to \infty$ as $n \to \infty$

[ErSe67] Erdős, P. and Selfridge, J. L., Some problems on the prime factors of consecutive integers. Illinois J. Math. (1967), 428--430.
-/
@[category research open, AMS 11]
theorem erdos_889.variants.general :
    ∀ l, Tendsto (v_l l) atTop (𝓝 ⊤) := by
  sorry

/--
Does $v_1(n) = 1$ have finite solutions?

[ErSe67] Erdős, P. and Selfridge, J. L., Some problems on the prime factors of consecutive integers. Illinois J. Math. (1967), 428--430.
-/
@[category research open, question, AMS 11]
theorem erdos_889.variants.v1_eq_1_finite :
    {n | v_l 1 n = 1}.Finite := by
  sorry

/--
$V(n,k)$ is the number of primes $p$ such that
$p^\alpha$ exactly divides $n+k$ and
for all $0 \le i < k$, $p^\alpha$ does not divide $n+i$,
where $\alpha$ is the multiplicity of $p$ in the factorization of $n+k$.
-/
def V (n k : ℕ) : ℕ :=
  ((n + k).primeFactors.filter (fun p =>
    ∀ i ∈ range k, ¬ p ^ ((n + k).factorization p) ∣ n + i)).card

/--
$V_l(n)$ is the supremum of $V(n,k)$ for all $k \ge l$
-/
noncomputable def V_l (l n : ℕ) : ℕ∞ :=
  ⨆ k ≥ l, (V n k : ℕ∞)

set_option linter.style.formal_proof_palomar false in
/--
Does $V_1(n) = 1$ have finite solutions?

This is a modification of `erdos_889.variants.v1_eq_1_finite`,
which might make it more amenable to attack according to [ErSe67].

Kenta Kitamura (KitaKen1 on GitHub) has given a Lean proof
([erdos-889-capital-v1-finite](https://github.com/KitaKen1/erdos-889-capital-v1-finite))
that there are only finitely many $n$ with $V_1(n) = 1$.

[ErSe67] Erdős, P. and Selfridge, J. L., Some problems on the prime factors of consecutive integers. Illinois J. Math. (1967), 428--430.
-/
@[category research solved, question, AMS 11,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/erdos-889-capital-v1-finite/blob/44d38dd7f618dbaa0b08fb976c0378b4897021cd/lean/Erdos889V1FiniteFC.lean#L999-L1004"]
theorem erdos_889.variants.V1_eq_1_finite :
    {n | V_l 1 n = 1}.Finite := by
  sorry

end Erdos889
