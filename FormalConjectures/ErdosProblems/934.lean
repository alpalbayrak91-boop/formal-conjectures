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
# Erdős Problem 934

*References:*
- [erdosproblems.com/934](https://www.erdosproblems.com/934)
- [Er88] Erdős, P., *Problems and results in combinatorial analysis and graph theory*.
  Discrete Math. 72 (1988), 81-92.
- [BBPP83] Bermond, J.-C., Bond, J., Paoli, M. and Peyrat, C., *Graphs and interconnection
  networks: diameter and vulnerability*. Surveys in Combinatorics (Southampton, 1983), London Math.
  Soc. Lecture Note Ser. 82, Cambridge Univ. Press (1983), 1-30.
- [CGTT90] Chung, F. R. K., Gyárfás, A., Tuza, Z. and Trotter, W. T., *The maximum number of
  edges in $2K_2$-free graphs of bounded degree*. Discrete Math. 81 (1990), 129-135.
- [CCJK22] Cambie, S., Cames van Batenburg, W., de Joannis de Verclos, R. and Kang, R. J.,
  *Maximising line subgraphs of diameter at most $t$*. SIAM J. Discrete Math. 36 (2022),
  939-950. [arXiv:2103.11898](https://arxiv.org/abs/2103.11898)
- [KMP26] Kumar, H., Mohar, B. and Pragada, S., *An improved bound for the strong clique index
  of graphs*. [arXiv:2607.02698](https://arxiv.org/abs/2607.02698) (2026).
- [CvBK26] Cames van Batenburg, W. and Korsky, S., *Asymptotically attaining the Moore bound*.
  [arXiv:2608.03965](https://arxiv.org/abs/2608.03965) (2026).
-/

@[expose] public section

open Filter
open scoped Classical

namespace Erdos934

/-- The graph `G` has two edges at distance at least `t`: there are edges `uv` and `wx` of `G`
such that every vertex of `{u, v}` is at graph distance at least `t` from every vertex of
`{w, x}`, i.e. the shortest path between the two edges has length at least `t`. We use the
extended distance `SimpleGraph.edist`, so vertices in different components are at distance `⊤`.
For `1 ≤ t` the two edges are automatically distinct (indeed vertex-disjoint): `t = 1` means
vertex-disjoint edges and `t = 2` means an induced `2K₂`. Only `1 ≤ t` is intended. -/
def HasFarEdges {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ u v w x : V, G.Adj u v ∧ G.Adj w x ∧
    ∀ a ∈ ({u, v} : Set V), ∀ b ∈ ({w, x} : Set V), (t : ℕ∞) ≤ G.edist a b

/-- `h t d` is $h_t(d)$: the least `m` such that every graph with at least `m` edges and maximum
degree at most `d` contains two edges at distance at least `t`. As in [CCJK22] and [KMP26],
"at least `m` edges" is used, so `h t d - 1` is the largest number of edges of a graph with
maximum degree at most `d` in which any two edges are at distance less than `t`, i.e. whose line
graph has diameter at most `t`. Graphs on `Fin n` for arbitrary `n` cover all finite graphs. The
set is nonempty (for example `3 * d ^ t / 2 + 1` belongs to it by [CCJK22, Theorem 6]), so
`sInf` is a genuine minimum. -/
noncomputable def h (t d : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t}

/-- If every graph with at least `m` edges and maximum degree at most `d` has two edges at
distance at least `t`, then `h t d ≤ m`. -/
@[category API, AMS 5]
theorem h_le {t d m : ℕ}
    (hm : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t) :
    h t d ≤ m := by
  unfold h
  exact Nat.sInf_le hm

def erdos_934.answer : ℕ → ℕ → ℕ := sorry

/--
Let $h_t(d)$ be minimal such that every graph $G$ with $h_t(d)$ edges and maximal degree
$\leq d$ contains two edges whose shortest path between them has length $\geq t$.

Estimate $h_t(d)$.

A problem of Erdős and Nešetřil [Er88]. Erdős wrote 'This problem seems to be interesting only
if there is a nice expression for $h_t(d)$.' We read "estimate" as asking for an exact
expression, as in that remark: `h t d = erdos_934.answer t d` for all `1 ≤ t` and all `d`.
-/
@[category research open, question value, AMS 5]
theorem erdos_934 : ∀ t d : ℕ, 1 ≤ t → h t d = erdos_934.answer t d := by
  sorry

/--
It is easy to see that $h_t(d)\leq 2d^t$ always and $h_1(d)=d+1$.

The site (and [CCJK22, p. 1]) states $h_1(d)=d+1$ without restriction; it fails for $d=2$ (the
triangle has three pairwise intersecting edges, so $h_1(2)=4$), hence we assume $d\neq 2$.
-/
@[category research solved, AMS 5]
theorem erdos_934.variants.h_one : ∀ d : ℕ, d ≠ 2 → h 1 d = d + 1 := by
  sorry

/--
Erdős and Nešetřil and Bermond, Bond, Paoli, and Peyrat [BBPP83] independently conjectured that
$h_2(d) \leq \tfrac{5}{4}d^2+1$, with equality for even $d$. This was proved by Chung, Gyárfás,
Tuza, and Trotter [CGTT90].
-/
@[category research solved, AMS 5]
theorem erdos_934.variants.h_two :
    (∀ d : ℕ, 4 * h 2 d ≤ 5 * d ^ 2 + 4) ∧
      ∀ d : ℕ, Even d → 4 * h 2 d = 5 * d ^ 2 + 4 := by
  sorry

/--
Cambie, Cames van Batenburg, de Joannis de Verclos, and Kang [CCJK22, Theorem 2] proved that $h_3(3)=23$.
-/
@[category research solved, AMS 5]
theorem erdos_934.variants.h_three_three : h 3 3 = 23 := by
  sorry

/--
The same authors prove that for all $t\geq 1$ we have
$$h_t(d) \leq \tfrac{3}{2}d^t+1.$$
See [CCJK22, Theorem 6]. Here the inequality is stated as `2 * h t d ≤ 3 * d ^ t + 2`.
-/
@[category research solved, AMS 5]
theorem erdos_934.variants.upper :
    ∀ t d : ℕ, 1 ≤ t → 2 * h t d ≤ 3 * d ^ t + 2 := by
  sorry

/--
The same authors prove that, if $t$ is large, then there are infinitely many $d$ such that
$h_t(d) \geq 0.629^td^t$. See [CCJK22, Proposition 5].
-/
@[category research solved, AMS 5]
theorem erdos_934.variants.lower_large_t :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∃ᶠ d : ℕ in atTop, ((629 : ℝ) / 1000) ^ t * (d : ℝ) ^ t ≤ (h t d : ℝ) := by
  sorry

private def popcount7 (m : Nat) : Nat :=
  (m % 2) + ((m / 2) % 2) + ((m / 4) % 2) + ((m / 8) % 2) +
  ((m / 16) % 2) + ((m / 32) % 2) + ((m / 64) % 2)

private def bitAnd7 : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b =>
    let bit := if Nat.beq (a % 2) 1 && Nat.beq (b % 2) 1 then 1 else 0
    bit + 2 * bitAnd7 k (a / 2) (b / 2)

private def bitOr7 : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b =>
    let bit := if Nat.beq (a % 2) 1 || Nat.beq (b % 2) 1 then 1 else 0
    bit + 2 * bitOr7 k (a / 2) (b / 2)

private def rangeList : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, cur => cur :: rangeList fuel (cur + 1)

private def kg73Vertices : List Nat :=
  (rangeList 128 0).filter (fun m => Nat.beq (popcount7 m) 3)

private theorem kg73_vertex_count_35 : kg73Vertices.length = 35 := rfl

private def kg73VertexDistLe2 (a b : Nat) : Bool :=
  Nat.beq a b || Nat.beq (bitAnd7 7 a b) 0 || Nat.ble (popcount7 (bitOr7 7 a b)) 4

private def kg73EdgePairDistLe2 (e1 e2 : Nat × Nat) : Bool :=
  kg73VertexDistLe2 e1.1 e2.1 || kg73VertexDistLe2 e1.1 e2.2 ||
  kg73VertexDistLe2 e1.2 e2.1 || kg73VertexDistLe2 e1.2 e2.2

private def kg73Mask (i : Fin 35) : Nat :=
  match i.val with
  | 0 => 7   | 1 => 11  | 2 => 13  | 3 => 14  | 4 => 19
  | 5 => 21  | 6 => 22  | 7 => 25  | 8 => 26  | 9 => 28
  | 10 => 35 | 11 => 37 | 12 => 38 | 13 => 41 | 14 => 42
  | 15 => 44 | 16 => 49 | 17 => 50 | 18 => 52 | 19 => 56
  | 20 => 67 | 21 => 69 | 22 => 70 | 23 => 73 | 24 => 74
  | 25 => 76 | 26 => 81 | 27 => 82 | 28 => 84 | 29 => 88
  | 30 => 97 | 31 => 98 | 32 => 100 | 33 => 104 | _ => 112

private theorem kg73Mask_eq_vertices :
    (List.finRange 35).map kg73Mask = kg73Vertices := rfl

private theorem bitAnd7_comm : ∀ k a b, bitAnd7 k a b = bitAnd7 k b a
  | 0, _, _ => rfl
  | k + 1, a, b => by
    simp only [bitAnd7, Bool.and_comm, bitAnd7_comm k (a / 2) (b / 2)]

private def kg73Adj (i j : Fin 35) : Bool :=
  Nat.beq (bitAnd7 7 (kg73Mask i) (kg73Mask j)) 0

private theorem kg73Adj_symm (i j : Fin 35) : kg73Adj i j = kg73Adj j i := by
  simp only [kg73Adj, bitAnd7_comm]

private theorem kg73Adj_irrefl : ∀ i : Fin 35, kg73Adj i i = false := by decide

private def kg73Graph : SimpleGraph (Fin 35) where
  Adj i j := kg73Adj i j = true
  symm := ⟨fun i j hij => by rw [kg73Adj_symm]; exact hij⟩
  loopless := ⟨fun i hi => by rw [kg73Adj_irrefl] at hi; cases hi⟩

private instance : DecidableRel kg73Graph.Adj :=
  fun i j => inferInstanceAs (Decidable (kg73Adj i j = true))

private theorem kg73Graph_degree_eq_four : ∀ v : Fin 35, kg73Graph.degree v = 4 := by
  decide

private theorem kg73Graph_neighborSet_ncard (v : Fin 35) :
    (kg73Graph.neighborSet v).ncard ≤ 4 := by
  rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset]
  change kg73Graph.degree v ≤ 4
  rw [kg73Graph_degree_eq_four v]

private theorem kg73Graph_edgeSet_ncard : kg73Graph.edgeSet.ncard = 70 := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hsum := kg73Graph.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin 35, kg73Graph.degree v = 140 := by
    simp [kg73Graph_degree_eq_four]
  omega

private def kg73Bit (i : Fin 35) (k : Fin 7) : Bool :=
  Nat.beq ((kg73Mask i / (2 ^ k.val)) % 2) 1

private def kg73ToSet (i : Fin 35) : Finset (Fin 7) :=
  Finset.univ.filter (fun k => kg73Bit i k = true)

private theorem kg73ToSet_card : ∀ i : Fin 35, (kg73ToSet i).card = 3 := by decide

private theorem kg73Adj_iff_no_common_bit :
    ∀ i j : Fin 35, kg73Adj i j = true ↔
      ∀ k : Fin 7, ¬ (kg73Bit i k = true ∧ kg73Bit j k = true) := by decide

private theorem kg73Adj_iff_disjoint (i j : Fin 35) :
    kg73Adj i j = true ↔ Disjoint (kg73ToSet i) (kg73ToSet j) := by
  rw [kg73Adj_iff_no_common_bit, Finset.disjoint_left]
  simp only [kg73ToSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and]

private theorem card_filter_fin7 (p : Fin 7 → Bool) :
    (Finset.univ.filter (fun k : Fin 7 => p k = true)).card =
      (List.finRange 7).countP p := by
  have h1 : (Finset.univ : Finset (Fin 7)) = (List.finRange 7).toFinset := by decide
  rw [h1, ← List.toFinset_filter, List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _),
    List.countP_eq_length_filter]

private theorem kg73_union_count_eq_popcount :
    ∀ i j : Fin 35,
      (List.finRange 7).countP (fun k => kg73Bit i k || kg73Bit j k) =
        popcount7 (bitOr7 7 (kg73Mask i) (kg73Mask j)) := by decide

private theorem kg73VertexDistLe2_of_union_le4 (i j : Fin 35)
    (h : (kg73ToSet i ∪ kg73ToSet j).card ≤ 4) :
    kg73VertexDistLe2 (kg73Mask i) (kg73Mask j) = true := by
  have heq : kg73ToSet i ∪ kg73ToSet j =
      Finset.univ.filter (fun k : Fin 7 => (kg73Bit i k || kg73Bit j k) = true) := by
    ext k
    simp [kg73ToSet, Bool.or_eq_true]
  rw [heq, card_filter_fin7, kg73_union_count_eq_popcount] at h
  simp only [kg73VertexDistLe2, Bool.or_eq_true, Nat.ble_eq]
  exact Or.inr h

private theorem kg73VertexDistLe2_of_disjoint (i j : Fin 35)
    (h : Disjoint (kg73ToSet i) (kg73ToSet j)) :
    kg73VertexDistLe2 (kg73Mask i) (kg73Mask j) = true := by
  have hadj : kg73Adj i j = true := (kg73Adj_iff_disjoint i j).mpr h
  simp only [kg73VertexDistLe2, Bool.or_eq_true]
  exact Or.inl (Or.inr hadj)

private def pick3Bits : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | _, 0, _, acc => acc
  | k + 1, need, mask, acc =>
    if Nat.beq (mask % 2) 1 then
      pick3Bits k (need - 1) (mask / 2) (acc + 2 ^ (6 - k))
    else
      pick3Bits k need (mask / 2) acc

private def kg73FindIdx (m : Nat) : Fin 35 :=
  ((List.finRange 35).find? (fun i => Nat.beq (kg73Mask i) m)).getD 0

private def kg73CommonWitness (a b : Fin 35) : Fin 35 :=
  let comp := 127 - bitOr7 7 (kg73Mask a) (kg73Mask b)
  kg73FindIdx (pick3Bits 7 3 comp 0)

private theorem kg73VertexDistLe2_witness :
    ∀ a b : Fin 35, kg73VertexDistLe2 (kg73Mask a) (kg73Mask b) = true →
      (a == b || kg73Adj a b ||
        (kg73Adj a (kg73CommonWitness a b) && kg73Adj (kg73CommonWitness a b) b)) = true := by
  decide

private theorem kg73Graph_edist_le_two_of_distLe2 (a b : Fin 35)
    (h : kg73VertexDistLe2 (kg73Mask a) (kg73Mask b) = true) :
    kg73Graph.edist a b ≤ 2 := by
  have hw := kg73VertexDistLe2_witness a b h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hw
  rcases hw with (rfl | hab) | ⟨haz, hzb⟩
  · rw [SimpleGraph.edist_self]
    norm_num
  · have hle : kg73Graph.edist a b ≤ (SimpleGraph.Walk.cons hab .nil).length :=
      kg73Graph.edist_le (SimpleGraph.Walk.cons hab .nil)
    change kg73Graph.edist a b ≤ ((1 : ℕ) : ℕ∞) at hle
    exact le_trans hle (by norm_num)
  · have hle : kg73Graph.edist a b ≤
        (SimpleGraph.Walk.cons haz (SimpleGraph.Walk.cons hzb .nil)).length :=
      kg73Graph.edist_le (SimpleGraph.Walk.cons haz (SimpleGraph.Walk.cons hzb .nil))
    change kg73Graph.edist a b ≤ ((2 : ℕ) : ℕ∞) at hle
    simpa using hle

private theorem kg73_all_edge_pairs_distLe2 (u v w x : Fin 35)
    (huv : kg73Graph.Adj u v) (hwx : kg73Graph.Adj w x) :
    kg73EdgePairDistLe2 (kg73Mask u, kg73Mask v) (kg73Mask w, kg73Mask x) = true := by
  have hduv : Disjoint (kg73ToSet u) (kg73ToSet v) := (kg73Adj_iff_disjoint u v).mp huv
  have hdwx : Disjoint (kg73ToSet w) (kg73ToSet x) := (kg73Adj_iff_disjoint w x).mp hwx
  have hcu := kg73ToSet_card u
  have hcv := kg73ToSet_card v
  have hcw := kg73ToSet_card w
  have hcx := kg73ToSet_card x
  have hcwx : (kg73ToSet w ∪ kg73ToSet x).card = 6 := by
    rw [Finset.card_union_of_disjoint hdwx, hcw, hcx]
  have h_dist_of_ge2 : ∀ a b : Fin 35, (kg73ToSet a ∩ kg73ToSet b).card ≥ 2 →
      kg73VertexDistLe2 (kg73Mask a) (kg73Mask b) = true := by
    intro a b hge
    apply kg73VertexDistLe2_of_union_le4
    have h1 := Finset.card_union_add_card_inter (kg73ToSet a) (kg73ToSet b)
    have ha := kg73ToSet_card a
    have hb := kg73ToSet_card b
    omega
  have h_dist_of_zero : ∀ a b : Fin 35, (kg73ToSet a ∩ kg73ToSet b).card = 0 →
      kg73VertexDistLe2 (kg73Mask a) (kg73Mask b) = true := by
    intro a b h0
    apply kg73VertexDistLe2_of_disjoint
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
  simp only [kg73EdgePairDistLe2, Bool.or_eq_true]
  by_cases huw0 : (kg73ToSet u ∩ kg73ToSet w).card = 0
  · exact Or.inl (Or.inl (Or.inl (h_dist_of_zero u w huw0)))
  by_cases hux0 : (kg73ToSet u ∩ kg73ToSet x).card = 0
  · exact Or.inl (Or.inl (Or.inr (h_dist_of_zero u x hux0)))
  by_cases huw2 : (kg73ToSet u ∩ kg73ToSet w).card ≥ 2
  · exact Or.inl (Or.inl (Or.inl (h_dist_of_ge2 u w huw2)))
  by_cases hux2 : (kg73ToSet u ∩ kg73ToSet x).card ≥ 2
  · exact Or.inl (Or.inl (Or.inr (h_dist_of_ge2 u x hux2)))
  have h_u_wx : (kg73ToSet u ∩ (kg73ToSet w ∪ kg73ToSet x)).card = 2 := by
    rw [Finset.inter_union_distrib_left,
        Finset.card_union_of_disjoint (hdwx.mono Finset.inter_subset_right Finset.inter_subset_right)]
    omega
  have h_v_sub : kg73ToSet v ⊆ kg73ToSet w ∪ kg73ToSet x := by
    have h_univ : kg73ToSet u ∪ (kg73ToSet w ∪ kg73ToSet x) = Finset.univ := by
      apply Finset.eq_univ_of_card
      have h1 := Finset.card_union_add_card_inter (kg73ToSet u) (kg73ToSet w ∪ kg73ToSet x)
      simp only [Fintype.card_fin]
      omega
    intro z hzv
    have hz_in : z ∈ kg73ToSet u ∪ (kg73ToSet w ∪ kg73ToSet x) := by rw [h_univ]; exact Finset.mem_univ z
    rcases Finset.mem_union.mp hz_in with hzu | hzwx
    · exact (Finset.disjoint_left.mp hduv hzu hzv).elim
    · exact hzwx
  have h_v_sum : (kg73ToSet v ∩ kg73ToSet w).card + (kg73ToSet v ∩ kg73ToSet x).card = 3 := by
    rw [← Finset.card_union_of_disjoint (hdwx.mono Finset.inter_subset_right Finset.inter_subset_right),
        ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr h_v_sub, hcv]
  by_cases hvw2 : (kg73ToSet v ∩ kg73ToSet w).card ≥ 2
  · exact Or.inl (Or.inr (h_dist_of_ge2 v w hvw2))
  · exact Or.inr (h_dist_of_ge2 v x (by omega))

private theorem kg73Graph_not_hasFarEdges : ¬ HasFarEdges kg73Graph 3 := by
  rintro ⟨u, v, w, x, huv, hwx, hdist⟩
  have hpair := kg73_all_edge_pairs_distLe2 u v w x huv hwx
  simp only [kg73EdgePairDistLe2, Bool.or_eq_true] at hpair
  rcases hpair with ((h | h) | h) | h
  · have hle := kg73Graph_edist_le_two_of_distLe2 u w h
    have hge := hdist u (by simp) w (by simp)
    have : (3 : ℕ∞) ≤ 2 := le_trans hge hle
    norm_num at this
  · have hle := kg73Graph_edist_le_two_of_distLe2 u x h
    have hge := hdist u (by simp) x (by simp)
    have : (3 : ℕ∞) ≤ 2 := le_trans hge hle
    norm_num at this
  · have hle := kg73Graph_edist_le_two_of_distLe2 v w h
    have hge := hdist v (by simp) w (by simp)
    have : (3 : ℕ∞) ≤ 2 := le_trans hge hle
    norm_num at this
  · have hle := kg73Graph_edist_le_two_of_distLe2 v x h
    have hge := hdist v (by simp) x (by simp)
    have : (3 : ℕ∞) ≤ 2 := le_trans hge hle
    norm_num at this

private theorem ball2_mem_of_edist_le_two {n : ℕ} (G : SimpleGraph (Fin n)) (r z : Fin n)
    (h : G.edist r z ≤ 2) :
    z ∈ ({r} ∪ G.neighborFinset r ∪ (G.neighborFinset r).biUnion (fun y => G.neighborFinset y) : Finset (Fin n)) := by
  have hne : G.edist r z ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne
  have hlen : p.length ≤ 2 := by
    have : (p.length : ℕ∞) ≤ 2 := hp ▸ h
    exact_mod_cast this
  match p with
  | .nil =>
    simp
  | .cons h1 .nil =>
    simp [SimpleGraph.mem_neighborFinset, h1]
  | .cons h1 (.cons h2 .nil) =>
    refine Finset.mem_union_right _ ?_
    exact Finset.mem_biUnion.mpr ⟨_, (SimpleGraph.mem_neighborFinset G _ _).mpr h1,
      (SimpleGraph.mem_neighborFinset G _ _).mpr h2⟩
  | .cons _ (.cons _ (.cons _ _)) =>
    simp at hlen

private theorem upper_169_mem_set :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v, (G.neighborSet v).ncard ≤ 4) → 169 ≤ G.edgeSet.ncard → HasFarEdges G 3 := by
  intro n G hdeg hedge
  have hdeg' : ∀ v, (G.neighborFinset v).card ≤ 4 := fun v => by
    have hv := hdeg v
    rwa [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset] at hv
  have hedge' : 169 ≤ G.edgeFinset.card := by
    rwa [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at hedge
  by_contra hnofar
  have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e0, he0⟩ := hne
  rcases Sym2.mk_surjective e0 with ⟨⟨u, v⟩, rfl⟩
  have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he0
  let B2 : Fin n → Finset (Fin n) := fun r =>
    {r} ∪ G.neighborFinset r ∪ (G.neighborFinset r).biUnion (fun y => G.neighborFinset y)
  have hB2_card : ∀ r, (B2 r).card ≤ 21 := fun r => by
    have h1 : (B2 r).card ≤ ({r} ∪ G.neighborFinset r).card +
        ((G.neighborFinset r).biUnion (fun y => G.neighborFinset y)).card := Finset.card_union_le _ _
    have h2 : ({r} ∪ G.neighborFinset r).card ≤ 1 + (G.neighborFinset r).card := by
      have := Finset.card_union_le {r} (G.neighborFinset r)
      simp only [Finset.card_singleton] at this
      exact this
    have h3 : ((G.neighborFinset r).biUnion (fun y => G.neighborFinset y)).card ≤
        ∑ y ∈ G.neighborFinset r, (G.neighborFinset y).card := Finset.card_biUnion_le
    have h4 : ∑ y ∈ G.neighborFinset r, (G.neighborFinset y).card ≤
        (G.neighborFinset r).card * 4 := by
      simpa [smul_eq_mul] using Finset.sum_le_card_nsmul (G.neighborFinset r)
        (fun y => (G.neighborFinset y).card) 4 (fun y _ => hdeg' y)
    have h5 : (G.neighborFinset r).card ≤ 4 := hdeg' r
    omega
  let S : Finset (Fin n) := B2 u ∪ B2 v
  have hS_card : S.card ≤ 42 := by
    dsimp only [S]
    have := Finset.card_union_le (B2 u) (B2 v)
    have hu := hB2_card u
    have hv := hB2_card v
    omega
  have hsub : G.edgeFinset ⊆ S.biUnion (fun b => (G.neighborFinset b).image (fun y => s(b, y))) := by
    intro e he
    rcases Sym2.mk_surjective e with ⟨⟨w, x⟩, rfl⟩
    have hwx : G.Adj w x := SimpleGraph.mem_edgeFinset.mp he
    have hex : ∃ a ∈ ({u, v} : Set (Fin n)), ∃ b ∈ ({w, x} : Set (Fin n)), G.edist a b ≤ 2 := by
      by_contra hall
      simp only [not_exists, not_and, not_le] at hall
      apply hnofar
      refine ⟨u, v, w, x, huv, hwx, ?_⟩
      intro a ha b hb
      have hgt : (2 : ℕ∞) < G.edist a b := hall a ha b hb
      exact Order.succ_le_of_lt hgt
    obtain ⟨a, ha, b, hb, hle⟩ := hex
    have hbS : b ∈ S := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with hau | hav
      · rw [hau] at hle
        exact Finset.mem_union_left _ (ball2_mem_of_edist_le_two G u b hle)
      · rw [hav] at hle
        exact Finset.mem_union_right _ (ball2_mem_of_edist_le_two G v b hle)
    refine Finset.mem_biUnion.mpr ⟨b, hbS, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with hbw | hbx
    · rw [hbw]
      exact Finset.mem_image.mpr ⟨x, (SimpleGraph.mem_neighborFinset G _ _).mpr hwx, rfl⟩
    · rw [hbx]
      exact Finset.mem_image.mpr ⟨w, (SimpleGraph.mem_neighborFinset G _ _).mpr hwx.symm, Sym2.eq_swap⟩
  have hle_edges : G.edgeFinset.card ≤ 168 := by
    calc G.edgeFinset.card
        ≤ (S.biUnion (fun b => (G.neighborFinset b).image (fun y => s(b, y)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ b ∈ S, ((G.neighborFinset b).image (fun y => s(b, y))).card := Finset.card_biUnion_le
      _ ≤ S.card * 4 := by
          simpa [smul_eq_mul] using Finset.sum_le_card_nsmul S
            (fun b => ((G.neighborFinset b).image (fun y => s(b, y))).card) 4
            (fun b _ => le_trans Finset.card_image_le (hdeg' b))
      _ ≤ 42 * 4 := Nat.mul_le_mul_right 4 hS_card
  omega

/--
Cambie, Cames van Batenburg, de Joannis de Verclos, and Kang [CCJK22] conjectured that
$h_3(d) \leq d^3-d^2+d+2$ (with equality if $d-1$ is a prime power; the site writes "if and only
if", while [CCJK22, Conjecture 1] says "if"). Kumar, Mohar and Pragada [KMP26, Lemma 3.1]
refute the inequality: the odd graph $KG(7,3)$ has $35$ vertices, is $4$-regular, has $70$ edges
and any two of its edges are at distance less than $3$, so $h_3(4)\geq 71 > 54$.
-/
@[category research solved, AMS 5]
theorem erdos_934.variants.kmp_h_three_four : 71 ≤ h 3 4 := by
  unfold h
  apply le_csInf
  · exact ⟨169, upper_169_mem_set⟩
  · intro m hm
    by_contra hlt
    have hm70 : m ≤ 70 := by omega
    have hfar := hm 35 kg73Graph kg73Graph_neighborSet_ncard (kg73Graph_edgeSet_ncard ▸ hm70)
    exact kg73Graph_not_hasFarEdges hfar

/--
The inequality $h_3(d) \leq d^3-d^2+d+2$ conjectured in [CCJK22] is false [KMP26, Conjecture 1.9
and Lemma 3.1]. Here the inequality is stated as `h 3 d + d ^ 2 ≤ d ^ 3 + d + 2`.
-/
@[category research solved, AMS 5]
theorem erdos_934.variants.ccjk_conjecture_false :
    ¬ ∀ d : ℕ, h 3 d + d ^ 2 ≤ d ^ 3 + d + 2 := by
  intro hall
  have h4 := hall 4
  have h71 := erdos_934.variants.kmp_h_three_four
  omega

/--
Kumar, Mohar and Pragada [KMP26, Theorem 1.11] proved
$$\liminf_{d\to\infty}\frac{h_3(d)}{d^3}\geq \frac{253}{225}.$$
In particular the conjecture of [CCJK22] that $h_t(d)\leq (1+o(1))d^t$ is false for $t=3$.
-/
@[category research solved, AMS 5]
theorem erdos_934.variants.kmp_liminf :
    ∀ ε > (0 : ℝ), ∀ᶠ d : ℕ in atTop, (253 / 225 - ε) * (d : ℝ) ^ 3 ≤ (h 3 d : ℝ) := by
  sorry

/--
For every fixed $t\geq 2$, $\liminf_{d\to\infty} h_t(d)/d^t \geq 1$ [CvBK26, Corollary 1.2]. This
confirms, in a strong form, the conjecture of [CCJK22] that $h_t(d)\geq (1-o(1))d^t$ for
infinitely many $d$.
-/
@[category research solved, AMS 5]
theorem erdos_934.variants.lower_liminf :
    ∀ t : ℕ, 2 ≤ t → ∀ ε > (0 : ℝ), ∀ᶠ d : ℕ in atTop,
      (1 - ε) * (d : ℝ) ^ t ≤ (h t d : ℝ) := by
  sorry

end Erdos934
