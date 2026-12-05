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
# Erdős Problem 929

*References:*
- [erdosproblems.com/929](https://www.erdosproblems.com/929)
- [Er76d] Erdős, P., *Problems and results on number theoretic properties of consecutive integers
  and related questions*. Proceedings of the Fifth Manitoba Conference on Numerical Mathematics
  (Univ. Manitoba, Winnipeg, Man., 1975) (1976), 25-44.
  [PDF](https://www.renyi.hu/~p_erdos/1976-39.pdf)
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos929

/-- Each of the integers `n + 1, …, n + k` is divisible by some prime `≤ x`. -/
def AllHaveSmallPrimeFactor (x k n : ℕ) : Prop :=
  ∀ i ∈ Finset.Icc 1 k, ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ p ∣ n + i

/-- $S(k)$ is the least $x$ such that the set of $n$ for which each of $n+1, \ldots, n+k$ is
divisible by a prime $\leq x$ has positive density.

The set of such $n$ is periodic modulo the product of the primes $\leq x$, so its density exists.
We let $x$ range over `ℕ`: only the primes $\leq x$ matter, so the least $x$ is a prime and nothing
changes if $x$ is real. For every `k` the value `x = k + 1` is admissible (take
$n \equiv 1 \pmod{(k+1)!}$), so `sInf` is a true minimum. For `k = 0` the condition is vacuous and
`S 0 = 0`. -/
noncomputable def S (k : ℕ) : ℕ :=
  sInf {x : ℕ | {n : ℕ | AllHaveSmallPrimeFactor x k n}.HasPosDensity}

/-- If the set of `n` such that each of `n + 1, …, n + k` is divisible by a prime `≤ x` has
positive density, then `S k ≤ x`. -/
@[category API, AMS 11]
theorem S_le {k x : ℕ} (h : {n : ℕ | AllHaveSmallPrimeFactor x k n}.HasPosDensity) :
    S k ≤ x := by
  unfold S
  exact Nat.sInf_le h

def erdos_929.parts.i.answer : ℕ → ℝ := sorry

/--
Let $k\geq 2$ be large and let $S(k)$ be the minimal $x$ such that there is a positive density set
of $n$ where
$$n+1,n+2,\ldots,n+k$$
are all divisible by primes $\leq x$.

Estimate $S(k)$ - in particular, is it true that $S(k)\geq k^{1-o(1)}$?

A problem of Erdős [Er76d, p. 26]. This is the first part. We read "estimate" as
$S(k) = \Theta(\text{answer})$ as $k \to \infty$.
-/
@[category research open, question value, AMS 11]
theorem erdos_929.parts.i : (fun k ↦ (S k : ℝ)) =Θ[atTop] erdos_929.parts.i.answer := by
  sorry

/--
Let $k\geq 2$ be large and let $S(k)$ be the minimal $x$ such that there is a positive density set
of $n$ where
$$n+1,n+2,\ldots,n+k$$
are all divisible by primes $\leq x$.

Estimate $S(k)$ - in particular, is it true that $S(k)\geq k^{1-o(1)}$?

This is the second part. We read $o(1)$ as an arbitrary $\varepsilon > 0$ for all large $k$.
-/
@[category research open, question, AMS 11]
theorem erdos_929.parts.ii :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (1 - ε) ≤ (S k : ℝ) := by
  sorry

/--
It follows from Rosser's sieve that $S(k)> k^{1/2-o(1)}$.

Erdős [Er76d, p. 26] states this for the index $\ell$ with $p_\ell = S(k)$. Since
$S(k) = p_\ell \geq \ell$, the bound transfers to $S(k)$. The $o(1)$ is stated with an arbitrary
$\varepsilon > 0$.
-/
@[category research solved, AMS 11]
theorem erdos_929.variants.rosser :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (S k : ℝ) := by
  sorry

private noncomputable def cnt (A : Set ℕ) (b : ℕ) : ℕ :=
  open Classical in ((Finset.range b).filter (· ∈ A)).card

@[category API, AMS 11]
private theorem partialDensity_univ_eq (A : Set ℕ) (b : ℕ) :
    A.partialDensity Set.univ b = (cnt A b : ℝ) / (b : ℝ) := by
  classical
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, cnt]
  have h1 : A ∩ Set.Iio b = ↑((Finset.range b).filter (· ∈ A)) := by
    ext x
    simp [Set.mem_Iio, Finset.mem_range, and_comm]
  have h2 : (Set.Iio b : Set ℕ) = ↑(Finset.range b) := by
    ext x
    simp [Set.mem_Iio]
  rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]

@[category API, AMS 11]
private theorem mem_periodic_mul {A : Set ℕ} {M : ℕ} (hper : ∀ n, M + n ∈ A ↔ n ∈ A)
    (q x : ℕ) : M * q + x ∈ A ↔ x ∈ A := by
  induction q with
  | zero => simp
  | succ q ih =>
    have heq : M * (q + 1) + x = M + (M * q + x) := by ring
    rw [heq]
    exact (hper (M * q + x)).trans ih

@[category API, AMS 11]
private theorem cnt_mul {A : Set ℕ} {M : ℕ} (hper : ∀ n, M + n ∈ A ↔ n ∈ A) (q : ℕ) :
    cnt A (M * q) = cnt A M * q := by
  classical
  induction q with
  | zero => simp [cnt]
  | succ q ih =>
    have hsplit : M * (q + 1) = M * q + M := by ring
    unfold cnt at ih ⊢
    rw [hsplit, Finset.card_filter, Finset.sum_range_add, ← Finset.card_filter, ih]
    have hrem : (∑ x ∈ Finset.range M, if M * q + x ∈ A then 1 else 0) =
        ((Finset.range M).filter (· ∈ A)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [mem_periodic_mul hper q x]
    rw [hrem]
    ring

@[category API, AMS 11]
private theorem cnt_bounds {A : Set ℕ} {M : ℕ} (hM : 0 < M)
    (hper : ∀ n, M + n ∈ A ↔ n ∈ A) (b : ℕ) :
    cnt A M * (b / M) ≤ cnt A b ∧ cnt A b ≤ cnt A M * (b / M) + M := by
  classical
  have hb : b = M * (b / M) + b % M := (Nat.div_add_mod b M).symm
  have hexp : cnt A b = cnt A (M * (b / M)) +
      ∑ x ∈ Finset.range (b % M), (if M * (b / M) + x ∈ A then 1 else 0) := by
    unfold cnt
    conv_lhs => rw [hb]
    rw [Finset.card_filter, Finset.sum_range_add, ← Finset.card_filter]
  rw [hexp, cnt_mul hper (b / M)]
  have hle : (∑ x ∈ Finset.range (b % M), (if M * (b / M) + x ∈ A then 1 else 0)) ≤ M := by
    have h1 : (∑ x ∈ Finset.range (b % M), (if M * (b / M) + x ∈ A then 1 else 0)) ≤
        ∑ _x ∈ Finset.range (b % M), 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
    have h2 : (∑ _x ∈ Finset.range (b % M), 1) = b % M := by simp
    rw [h2] at h1
    exact le_trans h1 (Nat.le_of_lt (Nat.mod_lt b hM))
  omega

open scoped Topology in
@[category API, AMS 11]
private theorem hasDensity_of_periodic {A : Set ℕ} {M : ℕ} (hM : 0 < M)
    (hper : ∀ n, M + n ∈ A ↔ n ∈ A) :
    A.HasDensity ((cnt A M : ℝ) / (M : ℝ)) := by
  rw [Set.HasDensity]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h_lo : Tendsto (fun b : ℕ => (cnt A M : ℝ) / (M : ℝ) - (cnt A M : ℝ) / (b : ℝ))
      atTop (𝓝 ((cnt A M : ℝ) / (M : ℝ))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (cnt A M : ℝ))
  have h_hi : Tendsto (fun b : ℕ => (cnt A M : ℝ) / (M : ℝ) + (M : ℝ) / (b : ℝ))
      atTop (𝓝 ((cnt A M : ℝ) / (M : ℝ))) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo h_hi
    (eventually_ge_atTop 1 |>.mono fun b hb => ?_)
    (eventually_ge_atTop 1 |>.mono fun b hb => ?_)
  · rw [partialDensity_univ_eq A b]
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have ⟨hcb, _⟩ := cnt_bounds hM hper b
    have hcbR : (cnt A M : ℝ) * ((b / M : ℕ) : ℝ) ≤ (cnt A b : ℝ) := by exact_mod_cast hcb
    have hdiv : b ≤ M * (b / M) + M := by
      have h1 := Nat.div_add_mod b M
      have h2 := Nat.mod_lt b hM
      omega
    have hdivR : (b : ℝ) ≤ (M : ℝ) * ((b / M : ℕ) : ℝ) + (M : ℝ) := by exact_mod_cast hdiv
    have hc_nonneg : (0 : ℝ) ≤ (cnt A M : ℝ) := Nat.cast_nonneg _
    rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hM_pos hb_pos]
    nlinarith
  · rw [partialDensity_univ_eq A b]
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have ⟨_, hcb⟩ := cnt_bounds hM hper b
    have hcbR : (cnt A b : ℝ) ≤ (cnt A M : ℝ) * ((b / M : ℕ) : ℝ) + (M : ℝ) := by exact_mod_cast hcb
    have hdiv : M * (b / M) ≤ b := Nat.mul_div_le b M
    have hdivR : (M : ℝ) * ((b / M : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hdiv
    have hc_nonneg : (0 : ℝ) ≤ (cnt A M : ℝ) := Nat.cast_nonneg _
    have hprod : (cnt A b : ℝ) * (M : ℝ) ≤ (cnt A M : ℝ) * (b : ℝ) + (M : ℝ) * (M : ℝ) := by
      nlinarith
    rw [div_add_div _ _ (ne_of_gt hM_pos) (ne_of_gt hb_pos),
      div_le_div_iff₀ hb_pos (mul_pos hM_pos hb_pos)]
    nlinarith

@[category API, AMS 11]
private theorem allHaveSmallPrimeFactor_periodic (k n : ℕ) :
    AllHaveSmallPrimeFactor (k + 1) k (Nat.factorial (k + 1) + n) ↔
      AllHaveSmallPrimeFactor (k + 1) k n := by
  unfold AllHaveSmallPrimeFactor
  constructor
  · intro h i hi
    obtain ⟨p, hp, hpx, hdiv⟩ := h i hi
    have hpM : p ∣ Nat.factorial (k + 1) := Nat.dvd_factorial hp.pos hpx
    rw [Nat.add_assoc] at hdiv
    exact ⟨p, hp, hpx, (Nat.dvd_add_right hpM).mp hdiv⟩
  · intro h i hi
    obtain ⟨p, hp, hpx, hdiv⟩ := h i hi
    have hpM : p ∣ Nat.factorial (k + 1) := Nat.dvd_factorial hp.pos hpx
    rw [Nat.add_assoc]
    exact ⟨p, hp, hpx, dvd_add hpM hdiv⟩

/--
It is trivial that $S(k)\leq k+1$ since, for example, one can take $n\equiv 1\pmod{(k+1)!}$.
-/
@[category textbook, AMS 11]
theorem erdos_929.variants.trivial_upper (k : ℕ) : S k ≤ k + 1 := by
  classical
  apply S_le
  let A : Set ℕ := {n : ℕ | AllHaveSmallPrimeFactor (k + 1) k n}
  let M : ℕ := Nat.factorial (k + 1)
  have hM : 0 < M := Nat.factorial_pos (k + 1)
  have hper : ∀ n, M + n ∈ A ↔ n ∈ A := fun n => allHaveSmallPrimeFactor_periodic k n
  have hcnt_pos : 0 < cnt A M := by
    unfold cnt
    rw [Finset.card_pos]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hM, ?_⟩⟩
      intro i hi
      simp at hi
    · have h1M : 1 < M := by
        have hk2 : 2 ≤ k + 1 := by omega
        calc 1 < 2 := by omega
          _ = Nat.factorial 2 := rfl
          _ ≤ Nat.factorial (k + 1) := Nat.factorial_le hk2
      refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1M, ?_⟩⟩
      intro i hi
      rw [Finset.mem_Icc] at hi
      refine ⟨(1 + i).minFac, Nat.minFac_prime (by omega), ?_, Nat.minFac_dvd (1 + i)⟩
      exact le_trans (Nat.minFac_le (by omega)) (by omega)
  refine ⟨(cnt A M : ℝ) / (M : ℝ), div_pos (Nat.cast_pos.mpr hcnt_pos) (Nat.cast_pos.mpr hM), ?_⟩
  exact hasDensity_of_periodic hM hper

end Erdos929
