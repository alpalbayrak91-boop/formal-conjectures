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
# Erdős Problem 21

*References:*
- [erdosproblems.com/21](https://www.erdosproblems.com/21)
- [Er81] Erdős, P., *On the combinatorial problems which I would most like to see solved*.
  Combinatorica (1981), 25-42.
- [Er90] Erdős, Paul, *Some of my favourite unsolved problems*. A tribute to Paul Erdős (1990),
  467-478.
- [Er92b] Erdős, Paul, *Some of my favourite problems in various branches of combinatorics*.
  Matematiche (Catania) (1992), 231-240.
- [Er97f] Erdős, Paul, *Some unsolved problems*. Combinatorics, geometry and probability
  (Cambridge, 1993) (1997), 1-10.
- [ErLo75] Erdős, P. and Lovász, L., *Problems and results on $3$-chromatic hypergraphs and some
  related questions*. (1975), 609--627.
- [Ka92b] Kahn, Jeff, *On a problem of Erdős and Lovász: random lines in a projective plane*.
  Combinatorica (1992), 417-423.
- [Ka94] Kahn, Jeff, *On a problem of Erdős and Lovász. II. $n(r)=O(r)$*. J. Amer. Math. Soc.
  (1994), 125-143.
- [Tr14] A. Tripathi, *A result on intersecting families with maximum transversal size*.
  arXiv:1409.4610 (2014).
- [BaWa21] J. Barát and I. M. Wanless, *Intersecting and 2-intersecting hypergraphs with maximal
  covering number: the Erdős-Lovász theme revisited*. J. Combin. Des. (2021), 260-286.
-/

@[expose] public section

open Filter

namespace Erdos21

/-- An Erdős–Lovász family of order `n`: an intersecting family of `n`-sets such that every set
of size at most `n - 1` is disjoint from some member. -/
def IsErdosLovaszFamily (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A.card = n) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧
    ∀ S : Finset ℕ, S.card ≤ n - 1 → ∃ A ∈ F, Disjoint S A

/-- `f n` is the minimal size of an Erdős–Lovász family of order `n`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily n F ∧ F.card = m}

set_option linter.style.formal_proof_palomar false in
/--
Let $f(n)$ be minimal such that there is an intersecting family $\mathcal{F}$ of sets of size $n$
(so $A\cap B\neq\emptyset$ for all $A,B\in \mathcal{F}$) with $\lvert \mathcal{F}\rvert=f(n)$
such that any set $S$ with $\lvert S\rvert \leq n-1$ is disjoint from at least one
$A\in \mathcal{F}$.

Is it true that
$$f(n) \ll n?$$

Conjectured by Erdős and Lovász [ErLo75], who proved that
$$\frac{8}{3}n-3\leq f(n) \ll n^{3/2}\log n$$
for all $n$. The upper bound was improved by Kahn [Ka92b] to $f(n) \ll n\log n$. (The upper
bound constructions in both cases are formed by taking a random set of lines from a projective
plane of order $n-1$, assuming $n-1$ is a prime power.)

This problem was solved by Kahn [Ka94] who proved the upper bound $f(n) \ll n$. The Erdős-Lovász
lower bound of $\frac{8}{3}n-O(1)$ has not been improved, and it has been speculated (see e.g.
[Ka94]) that the correct answer is $3n+O(1)$.

It is trivial that $f(1)=1$ and $f(2)=3$. The values $f(3)=6$ and $f(4)=9$ were established by
Tripathi [Tr14]. Barát and Wanless [BaWa21] proved that $f(5)=13$, and that $13\leq f(6)\leq 18$.
-/
@[category research solved, question, AMS 5, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos21.lean#L13036"]
theorem erdos_21 : ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, f n ≤ C * n := by
  sorry

/-- Erdős and Lovász [ErLo75] proved that $\frac{8}{3}n-3\leq f(n)$ for all $n$. -/
@[category research solved, AMS 5]
theorem erdos_21.variants.lower (n : ℕ) : (8 / 3 : ℝ) * n - 3 ≤ f n := by
  sorry

/-- It has been speculated (see e.g. [Ka94]) that the correct answer is $3n+O(1)$. -/
@[category research open, question, AMS 5]
theorem erdos_21.variants.three_n : ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
    f n ≤ 3 * n + C ∧ 3 * n ≤ f n + C := by
  sorry

/-- $f(1)=1$, $f(2)=3$, $f(3)=6$ [Tr14], $f(4)=9$ [Tr14] and $f(5)=13$ [BaWa21]. -/
@[category research solved, AMS 5]
theorem erdos_21.variants.small_values : f 1 = 1 ∧ f 2 = 3 ∧ f 3 = 6 ∧ f 4 = 9 ∧ f 5 = 13 := by
  sorry

@[category API, AMS 5]
theorem erdosLovasz_deg_le_two_at_most_one_per_edge
    {n : ℕ} {F : Finset (Finset ℕ)} (hF : IsErdosLovaszFamily n F) (hn : 3 ≤ n)
    {A : Finset ℕ} (hA : A ∈ F) {u1 u2 : ℕ} (hu1 : u1 ∈ A) (hu2 : u2 ∈ A) (hne : u1 ≠ u2)
    (hd1 : (F.filter (u1 ∈ ·)).card ≤ 2) (hd2 : (F.filter (u2 ∈ ·)).card ≤ 2) : False := by
  let T : Finset ℕ := (A.erase u1).erase u2
  have hu2_er : u2 ∈ A.erase u1 := Finset.mem_erase.2 ⟨hne.symm, hu2⟩
  have hA_card : A.card = n := hF.1 A hA
  have hT_card : T.card = n - 2 := by
    dsimp [T]
    rw [Finset.card_erase_of_mem hu2_er, Finset.card_erase_of_mem hu1, hA_card]
    omega
  have hT_ne : T.Nonempty := Finset.card_pos.1 (by omega)
  let E1 : Finset (Finset ℕ) := (F.filter (u1 ∈ ·)).erase A
  let E2 : Finset (Finset ℕ) := (F.filter (u2 ∈ ·)).erase A
  have hA_E1 : A ∈ F.filter (u1 ∈ ·) := Finset.mem_filter.2 ⟨hA, hu1⟩
  have hA_E2 : A ∈ F.filter (u2 ∈ ·) := Finset.mem_filter.2 ⟨hA, hu2⟩
  have hE1_le : E1.card ≤ 1 := by dsimp [E1]; rw [Finset.card_erase_of_mem hA_E1]; omega
  have hE2_le : E2.card ≤ 1 := by dsimp [E2]; rw [Finset.card_erase_of_mem hA_E2]; omega
  have hcover : ∃ y : ℕ, ∀ B ∈ E1 ∪ E2, y ∈ B := by
    by_cases h1 : E1.Nonempty <;> by_cases h2 : E2.Nonempty
    · rcases h1 with ⟨B1, hB1⟩; rcases h2 with ⟨B2, hB2⟩
      have hB1F : B1 ∈ F := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hB1)).1
      have hB2F : B2 ∈ F := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hB2)).1
      rcases hF.2.1 B1 hB1F B2 hB2F with ⟨y, hy⟩
      refine ⟨y, fun B hB ↦ ?_⟩
      rcases Finset.mem_union.1 hB with hBE1 | hBE2
      · rw [Finset.card_le_one.1 hE1_le B hBE1 B1 hB1]; exact (Finset.mem_inter.1 hy).1
      · rw [Finset.card_le_one.1 hE2_le B hBE2 B2 hB2]; exact (Finset.mem_inter.1 hy).2
    · rcases h1 with ⟨B1, hB1⟩
      have hB1F : B1 ∈ F := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hB1)).1
      rcases Finset.card_pos.1 (by have := hF.1 B1 hB1F; omega) with ⟨y, hy⟩
      refine ⟨y, fun B hB ↦ ?_⟩
      rcases Finset.mem_union.1 hB with hBE1 | hBE2
      · rwa [Finset.card_le_one.1 hE1_le B hBE1 B1 hB1]
      · exact False.elim (h2 ⟨B, hBE2⟩)
    · rcases h2 with ⟨B2, hB2⟩
      have hB2F : B2 ∈ F := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hB2)).1
      rcases Finset.card_pos.1 (by have := hF.1 B2 hB2F; omega) with ⟨y, hy⟩
      refine ⟨y, fun B hB ↦ ?_⟩
      rcases Finset.mem_union.1 hB with hBE1 | hBE2
      · exact False.elim (h1 ⟨B, hBE1⟩)
      · rwa [Finset.card_le_one.1 hE2_le B hBE2 B2 hB2]
    · refine ⟨0, fun B hB ↦ ?_⟩
      rcases Finset.mem_union.1 hB with hBE1 | hBE2
      · exact False.elim (h1 ⟨B, hBE1⟩)
      · exact False.elim (h2 ⟨B, hBE2⟩)
  rcases hcover with ⟨y, hy_all⟩
  let S : Finset ℕ := insert y T
  have hS_card : S.card ≤ n - 1 := by dsimp [S]; have := Finset.card_insert_le y T; omega
  rcases hF.2.2 S hS_card with ⟨B, hBF, hdisjSB⟩
  have hdisjTB : Disjoint T B := hdisjSB.mono_left (Finset.subset_insert y T)
  have hBA : B ≠ A := by
    rintro rfl; rcases hT_ne with ⟨t, ht⟩
    exact Finset.disjoint_left.1 hdisjTB ht (((Finset.erase_subset u2 _).trans (Finset.erase_subset u1 B)) ht)
  rcases hF.2.1 A hA B hBF with ⟨z, hz⟩
  have hzA : z ∈ A := (Finset.mem_inter.1 hz).1
  have hzB : z ∈ B := (Finset.mem_inter.1 hz).2
  have hz_not_T : z ∉ T := Finset.disjoint_right.1 hdisjTB hzB
  have hz_cases : z = u1 ∨ z = u2 := by
    by_contra hnot; rw [not_or] at hnot
    exact hz_not_T (Finset.mem_erase.2 ⟨hnot.2, Finset.mem_erase.2 ⟨hnot.1, hzA⟩⟩)
  have hB_mem : B ∈ E1 ∪ E2 := by
    rcases hz_cases with rfl | rfl
    · exact Finset.mem_union.2 (Or.inl (Finset.mem_erase.2 ⟨hBA, Finset.mem_filter.2 ⟨hBF, hzB⟩⟩))
    · exact Finset.mem_union.2 (Or.inr (Finset.mem_erase.2 ⟨hBA, Finset.mem_filter.2 ⟨hBF, hzB⟩⟩))
  exact Finset.disjoint_left.1 hdisjSB (Finset.mem_insert_self y T) (hy_all B hB_mem)


end Erdos21
