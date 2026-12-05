import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Erdos Problem #21 (`f(5) = 13`, `|F| = 12, k = 5`) — `|V| = 18` & `|V| = 19` Core Certificate

Computer-free analytic elimination and kernel-`rfl` finite-certificate Lean 4 module compatible with
`FormalConjectures/ErdosProblems/21.lean` (`Erdos21.IsErdosLovaszFamily` and `Erdos21.f`), built with
targeted Mathlib imports, zero `sorry`, zero `native_decide`, zero `decide`, and zero custom axioms.

## Main Verified Results
1. **Unified `17 <= |V(F)| <= 19` Reduction on `IsErdosLovaszFamily 5 F` (`|F| = 12`)**:
   - `card_twelve_five_deg4_hits_all` & `card_twelve_five_deg4_ge_five`: `deg4Set F` is a transversal
     of `F`, forcing `5 <= n4` universally (eliminating `(|V| = 19, n4 = 3)` and `(|V| = 19, n4 = 4)`).
   - `card_twelve_five_v21_impossible` & `card_twelve_five_v20_impossible`: streamlined algebraic
     eliminations of `|V| = 21` and `|V| = 20` from `5 <= n4`, `n2 <= 6`, `1 + k2(A) <= k4(A)`, and
     Universal Indicator Mantel (`30 <= 24` contradiction at `(6, 8, 6)`).
   - `card_twelve_five_v15_impossible` & `card_twelve_five_v16_impossible`: complete computer-free
     elimination of `|V| = 15` (`1` profile) and `|V| = 16` (`3` profiles).
   - `card_twelve_five_v17_n4_bounds`, `card_twelve_five_v18_n4_le_ten`, and
     `card_twelve_five_v19_diophantine_bounds`: computer-free per-`|V|` envelopes narrowing
     `|V| = 17` to `9 <= n4 <= 11`, `|V| = 18` to `6 <= n4 <= 10` (closing `n4 in {11, 12}` directly
     from Universal Indicator Mantel without requiring `c(x, y) <= 2`), and `|V| = 19` to
     `5 <= n4 <= 9`.
   - `card_twelve_five_unified_v15_to_v21_core_bridge`: single unified theorem combining
     `17 <= |V(F)| <= 19` and all per-`|V|` Diophantine envelopes on `IsErdosLovaszFamily 5 F`.
2. **New Analytic Obstruction Theorems Closing `(|V| = 18, n4 = 10)` and `(|V| = 19, n4 = 8)` Regimes**:
   - `card_twelve_five_disjoint_k4_five_impossible`: two `k4 = 5` edges in `F` cannot be disjoint on
     `deg4Set F` (refuting all `15/15` Mantel-surviving `V4` matrices at `(|V| = 18, n4 = 10)`).
   - `card_twelve_five_v19_n4_eight_cooccur_le_two`: at `|V| = 19, n4 = 8`, every distinct pair in
     `deg4Set F` satisfies `1 <= c(x, y) <= 2`.
   - `card_twelve_five_v19_n4_eight_disjoint_free_four_impossible`: computer-free proof on
     `IsErdosLovaszFamily 5 F` that at `|V| = 19, n4 = 8`, two `V2`-free `k4 = 4` edges disjoint on
     `deg4Set F` cannot coexist with dual edges having `k4 in {2, 4}` (refuting all `6/6` canonical
     `S_8 x (B_2^5 x S_2)` `V4` orbits / `198/198` cliques at `(|V| = 19, n4 = 8)`).
3. **Kernel-`rfl` Finite Orbit & Diophantine Certificates (Zero Axioms)**:
   - `v19_n4_eight_all_6_canonical_v4_orbits_certified`
   - `v18_n4_ten_all_15_mantel_v4_matrices_certified`
   - `v18_v19_diophantine_profile_census`
-/

namespace Erdos21

/-- An Erdos-Lovasz family of order `n`: an intersecting family of `n`-sets such that every set
of size at most `n - 1` is disjoint from some member (verbatim from `FormalConjectures/ErdosProblems/21.lean`). -/
def IsErdosLovaszFamily (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A.card = n) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧
    ∀ S : Finset ℕ, S.card ≤ n - 1 → ∃ A ∈ F, Disjoint S A

/-- `f n` is the minimal size of an Erdos-Lovasz family of order `n`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily n F ∧ F.card = m}

/-! ## Section 1: Core Combinatorial Helpers & Universal Structural Identities -/

abbrev deg (F : Finset (Finset ℕ)) (v : ℕ) : ℕ :=
  (F.filter (v ∈ ·)).card

abbrev avoid (F : Finset (Finset ℕ)) (v : ℕ) : Finset (Finset ℕ) :=
  F.filter (v ∉ ·)

abbrev HitsAll (S : Finset ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, (S ∩ A).Nonempty

abbrev deg4Set (F : Finset (Finset ℕ)) : Finset ℕ :=
  (F.biUnion id).filter (fun v => deg F v = 4)

abbrev edgeDeg4 (F : Finset (Finset ℕ)) (A : Finset ℕ) : Finset ℕ :=
  A.filter (fun v => deg F v = 4)

private lemma sum_const_nat_eq {α : Type*} (s : Finset α) (c : ℕ) :
    ∑ _x ∈ s, c = s.card * c := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons, ih, Finset.card_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private lemma card_filter_eq_sum_ite {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  rw [← Finset.sum_filter, sum_const_nat_eq, mul_one]

private lemma card_filter_add_card_filter_not {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn => hn h),
    Finset.filter_union_filter_not_eq]

private lemma deg_add_avoid_card (F : Finset (Finset ℕ)) (v : ℕ) :
    deg F v + (avoid F v).card = F.card :=
  card_filter_add_card_filter_not F (fun A => v ∈ A)

private lemma deg4Set_filter_mem_eq {F : Finset (Finset ℕ)} {A : Finset ℕ} (hA : A ∈ F) :
    (deg4Set F).filter (· ∈ A) = edgeDeg4 F A := by
  ext x
  simp only [deg4Set, edgeDeg4, Finset.mem_filter, Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨⟨_, hd4⟩, hxA⟩; exact ⟨hxA, hd4⟩
  · rintro ⟨hxA, hd4⟩; exact ⟨⟨⟨A, hA, hxA⟩, hd4⟩, hxA⟩

private lemma not_hitsAll_of_isErdosLovaszFamily {n : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily n F) {S : Finset ℕ} (hS : S.card ≤ n - 1)
    (hHit : HitsAll S F) : False := by
  obtain ⟨A, hA, hdisj⟩ := hF.2.2 S hS
  obtain ⟨x, hx⟩ := hHit A hA
  exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2

private lemma hitsAll_insert_of_avoid {F : Finset (Finset ℕ)} {v : ℕ} {C : Finset ℕ}
    (hC : HitsAll C (avoid F v)) : HitsAll (insert v C) F := by
  intro A hA
  by_cases hv : v ∈ A
  · exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self v C, hv⟩⟩
  · have hA' : A ∈ avoid F v := Finset.mem_filter.mpr ⟨hA, hv⟩
    obtain ⟨y, hy⟩ := hC A hA'
    exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1,
      (Finset.mem_inter.mp hy).2⟩⟩

private lemma exists_cover_of_intersecting :
    ∀ k : ℕ, ∀ G : Finset (Finset ℕ),
      (∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty) →
      (∀ A ∈ G, A.Nonempty) →
      G.card ≤ 2 * k →
      ∃ C : Finset ℕ, C.card ≤ k ∧ HitsAll C G := by
  intro k
  induction k with
  | zero =>
    intro G _ _ hle
    have hG : G = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    refine ⟨∅, le_rfl, fun A hA => ?_⟩
    simp [hG] at hA
  | succ k ih =>
    intro G hInt hNE hle
    by_cases hG0 : G = ∅
    · refine ⟨∅, Nat.zero_le _, fun A hA => ?_⟩
      simp [hG0] at hA
    · obtain ⟨A, hA⟩ := Finset.ne_empty_iff_nonempty.mp hG0
      by_cases hG1 : (G.erase A) = ∅
      · obtain ⟨x, hxA⟩ := hNE A hA
        refine ⟨{x}, by simp, fun E hE => ?_⟩
        by_cases hEA : E = A
        · subst hEA
          exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self x, hxA⟩⟩
        · exfalso
          have hmem : E ∈ G.erase A := Finset.mem_erase.mpr ⟨hEA, hE⟩
          simp [hG1] at hmem
      · obtain ⟨B, hB'⟩ := Finset.ne_empty_iff_nonempty.mp hG1
        have hBA : B ≠ A := (Finset.mem_erase.mp hB').1
        have hB : B ∈ G := (Finset.mem_erase.mp hB').2
        obtain ⟨x, hxAB⟩ := hInt A hA B hB
        have hxA : x ∈ A := (Finset.mem_inter.mp hxAB).1
        have hxB : x ∈ B := (Finset.mem_inter.mp hxAB).2
        let G' := (G.erase A).erase B
        have hG'sub : G' ⊆ G := (Finset.erase_subset B _).trans (Finset.erase_subset A G)
        have hG'card : G'.card ≤ 2 * k := by
          have h1 : (G.erase A).card = G.card - 1 := Finset.card_erase_of_mem hA
          have h2 : G'.card = (G.erase A).card - 1 := Finset.card_erase_of_mem hB'
          omega
        obtain ⟨C, hCcard, hChit⟩ := ih G'
          (fun X hX Y hY => hInt X (hG'sub hX) Y (hG'sub hY))
          (fun X hX => hNE X (hG'sub hX))
          hG'card
        refine ⟨insert x C, (Finset.card_insert_le x C).trans (Nat.succ_le_succ hCcard), fun E hE => ?_⟩
        by_cases hEA : E = A
        · subst hEA
          exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_self x C, hxA⟩⟩
        · by_cases hEB : E = B
          · subst hEB
            exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_self x C, hxB⟩⟩
          · have hEG' : E ∈ G' :=
              Finset.mem_erase.mpr ⟨hEB, Finset.mem_erase.mpr ⟨hEA, hE⟩⟩
            obtain ⟨y, hy⟩ := hChit E hEG'
            exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1,
              (Finset.mem_inter.mp hy).2⟩⟩

private lemma two_le_deg_of_isErdosLovaszFamily {n : ℕ} (hn : 2 ≤ n) {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily n F) {v : ℕ} (hv : v ∈ F.biUnion id) :
    2 ≤ deg F v := by
  obtain ⟨A, hAF, hvA⟩ := Finset.mem_biUnion.mp hv
  simp only [id_eq] at hvA
  by_contra hlt
  have huniq : ∀ B ∈ F, v ∈ B → B = A := by
    intro B hBF hvB
    by_contra hBA
    have hsub : ({A, B} : Finset (Finset ℕ)) ⊆ F.filter (v ∈ ·) := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hAF, hvA⟩
      · exact Finset.mem_filter.mpr ⟨hBF, hvB⟩
    have h2 : 2 ≤ deg F v := by
      have hc : ({A, B} : Finset (Finset ℕ)).card = 2 := Finset.card_pair (Ne.symm hBA)
      exact hc ▸ Finset.card_le_card hsub
    exact hlt h2
  let S := A.erase v
  have hScard : S.card = n - 1 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem hvA, hF.1 A hAF]
  have hHit : HitsAll S F := by
    intro B hBF
    by_cases hBA : B = A
    · rw [hBA]
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨y, hyS⟩ := hSne
      exact ⟨y, Finset.mem_inter.mpr ⟨hyS, Finset.erase_subset v A hyS⟩⟩
    · have hvB : v ∉ B := fun hvB => hBA (huniq B hBF hvB)
      obtain ⟨y, hy⟩ := hF.2.1 A hAF B hBF
      have hyA : y ∈ A := (Finset.mem_inter.mp hy).1
      have hyB : y ∈ B := (Finset.mem_inter.mp hy).2
      have hyv : y ≠ v := fun h => hvB (h ▸ hyB)
      exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hyv, hyA⟩, hyB⟩⟩
  exact not_hitsAll_of_isErdosLovaszFamily hF (by omega) hHit

private lemma sum_deg_eq {n : ℕ} {F : Finset (Finset ℕ)} (hU : ∀ A ∈ F, A.card = n) :
    ∑ v ∈ F.biUnion id, deg F v = n * F.card := by
  have h1 : ∀ v ∈ F.biUnion id, deg F v = ∑ A ∈ F, if v ∈ A then 1 else 0 :=
    fun v _ => card_filter_eq_sum_ite F (fun A => v ∈ A)
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ A ∈ F, (∑ v ∈ F.biUnion id, if v ∈ A then 1 else 0) = n := by
    intro A hA
    rw [← card_filter_eq_sum_ite]
    have hf : (F.biUnion id).filter (· ∈ A) = A := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq]
      exact ⟨fun h => h.2, fun hx => ⟨⟨A, hA, hx⟩, hx⟩⟩
    rw [hf, hU A hA]
  rw [Finset.sum_congr rfl h2, sum_const_nat_eq, mul_comm]

private lemma sum_deg_sub_one_eq_sum_inter_card {F : Finset (Finset ℕ)} {A : Finset ℕ}
    (hA : A ∈ F) :
    ∑ v ∈ A, (deg F v - 1) = ∑ B ∈ F.erase A, (A ∩ B).card := by
  have h1 : ∑ v ∈ A, (deg F v - 1) =
      ∑ v ∈ A, ∑ B ∈ F.erase A, if v ∈ B then 1 else 0 := by
    refine Finset.sum_congr rfl fun v hvA => ?_
    rw [← card_filter_eq_sum_ite]
    have heq : (F.erase A).filter (v ∈ ·) = (F.filter (v ∈ ·)).erase A := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA, hvA⟩)]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← card_filter_eq_sum_ite]
  have heq : A.filter (· ∈ B) = A ∩ B := by
    ext x
    simp [Finset.mem_inter]
  rw [heq]

private lemma sum_deg_sub_one_ge {F : Finset (Finset ℕ)}
    (hInt : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) {A : Finset ℕ} (hA : A ∈ F) :
    F.card - 1 ≤ ∑ v ∈ A, (deg F v - 1) := by
  rw [sum_deg_sub_one_eq_sum_inter_card hA]
  have h2 : ∑ _B ∈ F.erase A, 1 ≤ ∑ B ∈ F.erase A, (A ∩ B).card :=
    Finset.sum_le_sum fun B hB => Finset.card_pos.mpr (hInt A hA B (Finset.mem_of_mem_erase hB))
  rw [sum_const_nat_eq, mul_one, Finset.card_erase_of_mem hA] at h2
  exact h2

private lemma exists_deg_ge_three {n : ℕ} {F : Finset (Finset ℕ)}
    (hU : ∀ A ∈ F, A.card = n)
    (hInt : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty)
    (hcard : n + 2 ≤ F.card) :
    ∃ v ∈ F.biUnion id, 3 ≤ deg F v := by
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A, hA⟩ := hFne
  by_contra hno
  push Not at hno
  have hle : ∑ v ∈ A, (deg F v - 1) ≤ ∑ _v ∈ A, 1 := by
    refine Finset.sum_le_sum fun v hvA => ?_
    have hv : v ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩
    have := hno v hv
    omega
  have hge := sum_deg_sub_one_ge hInt hA
  have hsum1 : ∑ _v ∈ A, 1 = n := by rw [sum_const_nat_eq, mul_one, hU A hA]
  omega

private lemma double_count_pairs {F : Finset (Finset ℕ)}
    (hInt : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) :
    F.card * (F.card - 1) ≤ ∑ v ∈ F.biUnion id, deg F v * (deg F v - 1) := by
  have h1 : F.card * (F.card - 1) ≤ ∑ A ∈ F, ∑ v ∈ A, (deg F v - 1) := by
    calc F.card * (F.card - 1)
        = ∑ _A ∈ F, (F.card - 1) := by rw [sum_const_nat_eq]
      _ ≤ ∑ A ∈ F, ∑ v ∈ A, (deg F v - 1) :=
          Finset.sum_le_sum fun A hA => sum_deg_sub_one_ge hInt hA
  have h2 : ∑ A ∈ F, ∑ v ∈ A, (deg F v - 1) =
      ∑ v ∈ F.biUnion id, deg F v * (deg F v - 1) := by
    have hAeq : ∀ A ∈ F,
        ∑ v ∈ A, (deg F v - 1) =
          ∑ v ∈ F.biUnion id, if v ∈ A then deg F v - 1 else 0 := by
      intro A hA
      rw [← Finset.sum_filter]
      have hfilt : (F.biUnion id).filter (· ∈ A) = A := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq]
        exact ⟨fun h => h.2, fun hx => ⟨⟨A, hA, hx⟩, hx⟩⟩
      rw [hfilt]
    rw [Finset.sum_congr rfl hAeq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter, sum_const_nat_eq]
  omega

private lemma exists_three_cover_of_five_le_seven {G : Finset (Finset ℕ)}
    (hU : ∀ A ∈ G, A.card = 5)
    (hInt : ∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty)
    (hcard : G.card ≤ 7) :
    ∃ C : Finset ℕ, C.card ≤ 3 ∧ HitsAll C G := by
  have hNE : ∀ A ∈ G, A.Nonempty := fun A hA => Finset.card_pos.mp (by rw [hU A hA]; omega)
  by_cases hle6 : G.card ≤ 6
  · exact exists_cover_of_intersecting 3 G hInt hNE (by omega)
  · have h7 : G.card = 7 := by omega
    obtain ⟨u, _, hu3⟩ := exists_deg_ge_three hU hInt (by omega)
    have hav : (avoid G u).card ≤ 4 := by
      have := deg_add_avoid_card G u
      omega
    obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 2 (avoid G u)
      (fun A hA B hB => hInt A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
      (fun A hA => hNE A (Finset.mem_filter.mp hA).1)
      (by omega)
    exact ⟨insert u C, (Finset.card_insert_le u C).trans (by omega), hitsAll_insert_of_avoid hChit⟩

/-- Universal vertex-degree and ground-set bounds for any 12-edge Erdos-Lovasz 5-family. -/
theorem card_twelve_five_structural_bounds {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    (∀ v ∈ F.biUnion id, 2 ≤ (F.filter (v ∈ ·)).card ∧ (F.filter (v ∈ ·)).card ≤ 4) ∧
      15 ≤ (F.biUnion id).card ∧ (F.biUnion id).card ≤ 21 := by
  have hdeg_le4 : ∀ v, deg F v ≤ 4 := by
    intro v
    by_contra hgt
    have hav : (avoid F v).card ≤ 7 := by
      have := deg_add_avoid_card F v
      omega
    obtain ⟨C, hCcard, hChit⟩ := exists_three_cover_of_five_le_seven
      (fun A hA => hF.1 A (Finset.mem_filter.mp hA).1)
      (fun A hA B hB => hF.2.1 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
      hav
    exact not_hitsAll_of_isErdosLovaszFamily hF
      ((Finset.card_insert_le v C).trans (by omega))
      (hitsAll_insert_of_avoid hChit)
  have hdeg_bounds : ∀ v ∈ F.biUnion id, 2 ≤ deg F v ∧ deg F v ≤ 4 :=
    fun v hv => ⟨two_le_deg_of_isErdosLovaszFamily (by omega) hF hv, hdeg_le4 v⟩
  have hsum_deg : ∑ v ∈ F.biUnion id, deg F v = 60 := by
    have := sum_deg_eq hF.1
    omega
  have hV_ge15 : 15 ≤ (F.biUnion id).card := by
    have hle : ∑ v ∈ F.biUnion id, deg F v ≤ ∑ _v ∈ F.biUnion id, 4 :=
      Finset.sum_le_sum fun v _ => hdeg_le4 v
    rw [sum_const_nat_eq] at hle
    omega
  have hV_le21 : (F.biUnion id).card ≤ 21 := by
    have hpairs : 132 ≤ ∑ v ∈ F.biUnion id, deg F v * (deg F v - 1) := by
      have h1 := double_count_pairs hF.2.1
      rw [h12] at h1
      omega
    have hlin : ∑ v ∈ F.biUnion id, (deg F v * (deg F v - 1) + 8) ≤
        ∑ v ∈ F.biUnion id, 5 * deg F v := by
      refine Finset.sum_le_sum fun v hv => ?_
      have ⟨h2, h4⟩ := hdeg_bounds v hv
      rcases (by omega : deg F v = 2 ∨ deg F v = 3 ∨ deg F v = 4) with h | h | h <;> simp [h]
    rw [Finset.sum_add_distrib, sum_const_nat_eq, ← Finset.mul_sum] at hlin
    omega
  exact ⟨hdeg_bounds, hV_ge15, hV_le21⟩

/-- Exact vertex-count and degree-multiplicity equations (`n2 + n3 + n4 = |V|`,
`2*n2 + 3*n3 + 4*n4 = 60`, `2*|V| + n3 + 2*n4 = 60`). -/
theorem card_twelve_five_vertex_count_eq {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    let V := F.biUnion id
    let V2 := V.filter (fun v => (F.filter (v ∈ ·)).card = 2)
    let V3 := V.filter (fun v => (F.filter (v ∈ ·)).card = 3)
    let V4 := V.filter (fun v => (F.filter (v ∈ ·)).card = 4)
    V.card = V2.card + V3.card + V4.card ∧
      2 * V2.card + 3 * V3.card + 4 * V4.card = 60 ∧
      2 * V.card + V3.card + 2 * V4.card = 60 := by
  intro V V2 V3 V4
  have hdeg_bounds : ∀ v ∈ V, 2 ≤ deg F v ∧ deg F v ≤ 4 :=
    (card_twelve_five_structural_bounds hF h12).1
  let Vne4 := V.filter (fun v => ¬(deg F v = 4))
  have hV_split4 : V4.card + Vne4.card = V.card :=
    card_filter_add_card_filter_not V (fun v => deg F v = 4)
  have hV3_eq : Vne4.filter (fun v => deg F v = 3) = V3 := by
    ext v
    simp only [Vne4, V3, Finset.mem_filter]
    change (v ∈ V ∧ ¬deg F v = 4) ∧ deg F v = 3 ↔ v ∈ V ∧ deg F v = 3
    exact ⟨fun ⟨⟨hv, _⟩, h3⟩ => ⟨hv, h3⟩, fun ⟨hv, h3⟩ => ⟨⟨hv, by omega⟩, h3⟩⟩
  have hV2_eq : Vne4.filter (fun v => ¬(deg F v = 3)) = V2 := by
    ext v
    simp only [Vne4, V2, Finset.mem_filter]
    change (v ∈ V ∧ ¬deg F v = 4) ∧ ¬deg F v = 3 ↔ v ∈ V ∧ deg F v = 2
    constructor
    · rintro ⟨⟨hv, hne4⟩, hne3⟩
      have ⟨h2, h4⟩ := hdeg_bounds v hv
      exact ⟨hv, by omega⟩
    · rintro ⟨hv, h2⟩
      exact ⟨⟨hv, by omega⟩, by omega⟩
  have hVne4_split : V3.card + V2.card = Vne4.card := by
    have h := card_filter_add_card_filter_not Vne4 (fun v => deg F v = 3)
    rw [hV3_eq, hV2_eq] at h
    exact h
  have hsum_deg : ∑ v ∈ V, deg F v = 60 := by
    have h := sum_deg_eq hF.1
    change ∑ v ∈ V, deg F v = 5 * F.card at h
    omega
  have hsum_split : ∑ v ∈ V, deg F v = 2 * V2.card + 3 * V3.card + 4 * V4.card := by
    have hs4 : ∑ v ∈ V, deg F v = (∑ v ∈ V4, deg F v) + (∑ v ∈ Vne4, deg F v) :=
      (Finset.sum_filter_add_sum_filter_not V (fun v => deg F v = 4) (deg F)).symm
    have hs3 : ∑ v ∈ Vne4, deg F v = (∑ v ∈ V3, deg F v) + (∑ v ∈ V2, deg F v) := by
      have h := (Finset.sum_filter_add_sum_filter_not Vne4 (fun v => deg F v = 3) (deg F)).symm
      rw [hV3_eq, hV2_eq] at h
      exact h
    have h4sum : ∑ v ∈ V4, deg F v = 4 * V4.card := by
      have h4 : ∀ v ∈ V4, deg F v = 4 := fun v hv => (Finset.mem_filter.mp hv).2
      rw [Finset.sum_congr rfl h4, sum_const_nat_eq, mul_comm]
    have h3sum : ∑ v ∈ V3, deg F v = 3 * V3.card := by
      have h3 : ∀ v ∈ V3, deg F v = 3 := fun v hv => (Finset.mem_filter.mp hv).2
      rw [Finset.sum_congr rfl h3, sum_const_nat_eq, mul_comm]
    have h2sum : ∑ v ∈ V2, deg F v = 2 * V2.card := by
      have h2 : ∀ v ∈ V2, deg F v = 2 := fun v hv => (Finset.mem_filter.mp hv).2
      rw [Finset.sum_congr rfl h2, sum_const_nat_eq, mul_comm]
    omega
  omega

/-- Every set `T` of at most `3` vertices misses at least `3` edges of `F`. -/
theorem erdosLovasz_five_triple_avoid_ge_three {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) {T : Finset ℕ} (hT : T.card ≤ 3) :
    3 ≤ (F.filter (fun A => Disjoint T A)).card := by
  by_contra hlt
  let R := F.filter (fun A => Disjoint T A)
  have hRle : R.card ≤ 2 * 1 := by
    change (F.filter (fun A => Disjoint T A)).card ≤ 2 at *
    omega
  have hNE : ∀ X ∈ R, X.Nonempty := fun X hX =>
    Finset.card_pos.mp (by rw [hF.1 X (Finset.mem_filter.mp hX).1]; omega)
  obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 1 R
    (fun X hX Y hY => hF.2.1 X (Finset.mem_filter.mp hX).1 Y (Finset.mem_filter.mp hY).1)
    hNE hRle
  let S := T ∪ C
  have hScard : S.card ≤ 4 := by
    dsimp only [S]
    have hu := Finset.card_union_le T C
    omega
  have hHit : HitsAll S F := by
    intro E hEF
    by_cases hTE : (T ∩ E).Nonempty
    · obtain ⟨y, hy⟩ := hTE
      exact ⟨y, Finset.mem_inter.mpr
        ⟨Finset.mem_union_left C (Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp hy).2⟩⟩
    · have hdisj : Disjoint T E :=
        Finset.disjoint_left.mpr fun y hyT hyE => hTE ⟨y, Finset.mem_inter.mpr ⟨hyT, hyE⟩⟩
      obtain ⟨y, hy⟩ := hChit E (Finset.mem_filter.mpr ⟨hEF, hdisj⟩)
      exact ⟨y, Finset.mem_inter.mpr
        ⟨Finset.mem_union_right T (Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp hy).2⟩⟩
  exact not_hitsAll_of_isErdosLovaszFamily hF hScard hHit

/-- Local degree-partition and excess identity on every edge `A ∈ F`. -/
theorem card_twelve_five_local_excess_identity {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) {A : Finset ℕ} (hA : A ∈ F) :
    let k2 := (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card
    let k3 := (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card
    let k4 := (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card
    let sA := ∑ v ∈ A, ((F.filter (v ∈ ·)).card - 1)
    k2 + k3 + k4 = 5 ∧
      sA + k2 = 10 + k4 ∧
      (sA - 11) + k2 + 1 = k4 ∧
      k2 ≤ 1 ∧
      k2 + 1 ≤ k4 := by
  intro k2 k3 k4 sA
  have hdeg_bounds : ∀ v ∈ F.biUnion id, 2 ≤ deg F v ∧ deg F v ≤ 4 :=
    (card_twelve_five_structural_bounds hF h12).1
  have hpt_part : ∀ v ∈ A,
      (if deg F v = 2 then 1 else 0) +
        (if deg F v = 3 then 1 else 0) +
        (if deg F v = 4 then 1 else 0) = 1 := by
    intro v hvA
    have hvV : v ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩
    have ⟨h2, h4⟩ := hdeg_bounds v hvV
    rcases (by omega : deg F v = 2 ∨ deg F v = 3 ∨ deg F v = 4) with hd | hd | hd <;> simp [hd]
  have hsum5 : k2 + k3 + k4 = 5 := by
    have hs := Finset.sum_congr rfl hpt_part
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const_nat_eq, hF.1 A hA, mul_one,
      ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite] at hs
    exact hs
  have hpt1 : ∀ v ∈ A,
      (deg F v - 1) + (if deg F v = 2 then 1 else 0) = 2 + (if deg F v = 4 then 1 else 0) := by
    intro v hvA
    have hvV : v ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩
    have ⟨h2, h4⟩ := hdeg_bounds v hvV
    rcases (by omega : deg F v = 2 ∨ deg F v = 3 ∨ deg F v = 4) with hd | hd | hd <;> simp [hd]
  have hsum_id : sA + k2 = 10 + k4 := by
    have hs := Finset.sum_congr rfl hpt1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const_nat_eq, hF.1 A hA,
      ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite] at hs
    exact hs
  have hge11 : 11 ≤ sA := by
    have h := sum_deg_sub_one_ge hF.2.1 hA
    change F.card - 1 ≤ sA at h
    omega
  have hk2_le1 : k2 ≤ 1 := by
    by_contra hgt1
    let A2 := A.filter (fun v => deg F v = 2)
    have hA2_ge2 : 2 ≤ A2.card := by change 2 ≤ k2; omega
    obtain ⟨u, huA2⟩ := Finset.card_pos.mp (by omega : 0 < A2.card)
    have her_pos : 0 < (A2.erase u).card := by rw [Finset.card_erase_of_mem huA2]; omega
    obtain ⟨v, hv_er⟩ := Finset.card_pos.mp her_pos
    have hvu : v ≠ u := (Finset.mem_erase.mp hv_er).1
    have hvA2 : v ∈ A2 := (Finset.mem_erase.mp hv_er).2
    have huA : u ∈ A := (Finset.mem_filter.mp huA2).1
    have hu2 : (F.filter (u ∈ ·)).card = 2 := (Finset.mem_filter.mp huA2).2
    have hvA : v ∈ A := (Finset.mem_filter.mp hvA2).1
    have hv2 : (F.filter (v ∈ ·)).card = 2 := (Finset.mem_filter.mp hvA2).2
    let T := (A.erase u).erase v
    have hveA : v ∈ A.erase u := Finset.mem_erase.mpr ⟨hvu, hvA⟩
    have hT_card : T.card = 3 := by
      dsimp only [T]
      rw [Finset.card_erase_of_mem hveA, Finset.card_erase_of_mem huA, hF.1 A hA]
    have h3 := erdosLovasz_five_triple_avoid_ge_three hF (by omega : T.card ≤ 3)
    have hsub : F.filter (fun B => Disjoint T B) ⊆
        ((F.filter (u ∈ ·)).erase A) ∪ ((F.filter (v ∈ ·)).erase A) := by
      intro B hB
      have hBF : B ∈ F := (Finset.mem_filter.mp hB).1
      have hdTB : Disjoint T B := (Finset.mem_filter.mp hB).2
      have hBA : B ≠ A := by
        intro hEq
        subst hEq
        obtain ⟨z, hzT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
        exact Finset.disjoint_left.mp hdTB hzT
          (Finset.erase_subset u B (Finset.erase_subset v (B.erase u) hzT))
      obtain ⟨w, hwAB⟩ := hF.2.1 A hA B hBF
      have hwA : w ∈ A := (Finset.mem_inter.mp hwAB).1
      have hwB : w ∈ B := (Finset.mem_inter.mp hwAB).2
      by_cases hwu : w = u
      · subst hwu
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hBA, Finset.mem_filter.mpr ⟨hBF, hwB⟩⟩)
      · by_cases hwv : w = v
        · subst hwv
          exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hBA, Finset.mem_filter.mpr ⟨hBF, hwB⟩⟩)
        · exfalso
          have hwT : w ∈ T := Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, hwA⟩⟩
          exact Finset.disjoint_left.mp hdTB hwT hwB
    have hcu : ((F.filter (u ∈ ·)).erase A).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA, huA⟩), hu2]
    have hcv : ((F.filter (v ∈ ·)).erase A).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA, hvA⟩), hv2]
    have hle2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  exact ⟨hsum5, hsum_id, by omega, hk2_le1, by omega⟩

/-- `deg4Set F` is a transversal of `F` (`HitsAll (deg4Set F) F`). -/
theorem card_twelve_five_deg4_hits_all {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    HitsAll (deg4Set F) F := by
  intro A hA
  have hk4_ge := (card_twelve_five_local_excess_identity hF h12 hA).2.2.2.2
  have hpos : 0 < (edgeDeg4 F A).card := by
    change 0 < (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  have hvA : v ∈ A := (Finset.mem_filter.mp hv).1
  have hv4 : deg F v = 4 := (Finset.mem_filter.mp hv).2
  exact ⟨v, Finset.mem_inter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩, hv4⟩, hvA⟩⟩

/-- Universal degree-4 lower bound `5 <= n4` (eliminating `n4 in {3, 4}` at `|V| = 19` and `|V| = 20`). -/
theorem card_twelve_five_deg4_ge_five {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    5 ≤ (deg4Set F).card := by
  by_contra hlt
  exact not_hitsAll_of_isErdosLovaszFamily hF (by omega)
    (card_twelve_five_deg4_hits_all hF h12)

/-- Exact partition of `F` by degree-2 incidence (`F_d2_1.card = 2 * n2` and `F_d2_0.card + 2 * n2 = 12`). -/
theorem card_twelve_five_deg2_edges_card_eq_two_mul {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    let n2 := ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 2)).card
    let F_d2_1 := F.filter (fun A => (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1)
    let F_d2_0 := F.filter (fun A => (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 0)
    F_d2_1.card = 2 * n2 ∧ F_d2_0.card + 2 * n2 = 12 := by
  intro n2 F_d2_1 F_d2_0
  let deg2Set := (F.biUnion id).filter (fun v => deg F v = 2)
  have hfilter_eq : ∀ A ∈ F, deg2Set.filter (· ∈ A) = A.filter (fun v => deg F v = 2) := by
    intro A hA
    ext x
    simp only [deg2Set, Finset.mem_filter, Finset.mem_biUnion, id_eq]
    exact ⟨fun ⟨⟨_, hd2⟩, hxA⟩ => ⟨hxA, hd2⟩, fun ⟨hxA, hd2⟩ => ⟨⟨⟨A, hA, hxA⟩, hd2⟩, hxA⟩⟩
  have hdouble : ∑ A ∈ F, (A.filter (fun v => deg F v = 2)).card = 2 * n2 := by
    have h1 : ∀ A ∈ F,
        (A.filter (fun v => deg F v = 2)).card = ∑ v ∈ deg2Set, if v ∈ A then 1 else 0 := by
      intro A hA
      rw [← hfilter_eq A hA, card_filter_eq_sum_ite]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ v ∈ deg2Set, (∑ A ∈ F, if v ∈ A then 1 else 0) = 2 := by
      intro v hv
      rw [← card_filter_eq_sum_ite]
      exact (Finset.mem_filter.mp hv).2
    rw [Finset.sum_congr rfl h2, sum_const_nat_eq, mul_comm]
  have h01 : ∀ A ∈ F,
      (A.filter (fun v => deg F v = 2)).card =
        if (A.filter (fun v => deg F v = 2)).card = 1 then 1 else 0 := by
    intro A hA
    have hk2_le1 : (A.filter (fun v => deg F v = 2)).card ≤ 1 :=
      (card_twelve_five_local_excess_identity hF h12 hA).2.2.2.1
    change (A.filter (fun v => deg F v = 2)).card ≤ 1 at hk2_le1
    split_ifs <;> omega
  have hcard1 : F_d2_1.card = ∑ A ∈ F, (A.filter (fun v => deg F v = 2)).card := by
    change (F.filter (fun A => (A.filter (fun v => deg F v = 2)).card = 1)).card = _
    rw [card_filter_eq_sum_ite]
    exact (Finset.sum_congr rfl h01).symm
  have hnot1_eq0 : F.filter (fun A => ¬((A.filter (fun v => deg F v = 2)).card = 1)) = F_d2_0 := by
    ext A
    simp only [F_d2_0, Finset.mem_filter]
    change A ∈ F ∧ ¬(A.filter (fun v => deg F v = 2)).card = 1 ↔
      A ∈ F ∧ (A.filter (fun v => deg F v = 2)).card = 0
    constructor
    · rintro ⟨hA, hne1⟩
      have hk2_le1 : (A.filter (fun v => deg F v = 2)).card ≤ 1 :=
        (card_twelve_five_local_excess_identity hF h12 hA).2.2.2.1
      exact ⟨hA, by omega⟩
    · rintro ⟨hA, h0⟩
      exact ⟨hA, by omega⟩
  have hsplit : F_d2_1.card + F_d2_0.card = 12 := by
    have h := card_filter_add_card_filter_not F
      (fun A => (A.filter (fun v => deg F v = 2)).card = 1)
    rw [hnot1_eq0, h12] at h
    exact h
  omega

/-- Any linear edge `A ∈ F` (satisfying `k4(A) = k2(A) + 1`, so `sA = 11`) intersects every other
edge `B ∈ F.erase A` in exactly `1` vertex. -/
theorem card_twelve_five_linear_edge_inter_eq_one {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    {A B : Finset ℕ} (hA : A ∈ F) (hB : B ∈ F.erase A)
    (hlin : (edgeDeg4 F A).card = (A.filter (fun v => deg F v = 2)).card + 1) :
    (A ∩ B).card = 1 := by
  rcases card_twelve_five_local_excess_identity hF h12 hA with ⟨_, hsA, _, _, _⟩
  have hsA_11 : ∑ v ∈ A, (deg F v - 1) = 11 := by
    change (∑ v ∈ A, (deg F v - 1)) + (A.filter (fun v => deg F v = 2)).card =
      10 + (edgeDeg4 F A).card at hsA
    omega
  have hBF : B ∈ F := Finset.mem_of_mem_erase hB
  have hge1 : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr (hF.2.1 A hA B hBF)
  by_contra hne1
  have hlt1 : 1 < (A ∩ B).card := by omega
  have hstrict : ∑ _E ∈ F.erase A, 1 < ∑ E ∈ F.erase A, (A ∩ E).card :=
    Finset.sum_lt_sum
      (fun E hE => Finset.card_pos.mpr (hF.2.1 A hA E (Finset.mem_of_mem_erase hE)))
      ⟨B, hB, hlt1⟩
  rw [sum_const_nat_eq, Finset.card_erase_of_mem hA, h12, mul_one,
    ← sum_deg_sub_one_eq_sum_inter_card hA, hsA_11] at hstrict
  omega

/-- Dual-star singleton-fiber theorem around any degree-2 vertex `u0`. -/
theorem erdosLovasz_five_deg2_dual_star_singleton_fibers {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F)
    {A0 B0 : Finset ℕ} {u0 : ℕ}
    (hA0 : A0 ∈ F) (hB0 : B0 ∈ F.erase A0)
    (hu0A : u0 ∈ A0) (hu0B : u0 ∈ B0) (hdeg_u0 : (F.filter (u0 ∈ ·)).card = 2) :
    let W := A0.erase u0
    let U := B0.erase u0
    let F_rest := (F.erase A0).erase B0
    Disjoint W B0 ∧ Disjoint U A0 ∧
      (∀ C ∈ F_rest, (C ∩ W).Nonempty ∧ (C ∩ U).Nonempty) ∧
      (∀ w ∈ W, 2 ≤ (F_rest.filter (fun C => C ∩ W = {w})).card) := by
  intro W U F_rest
  have hB0F : B0 ∈ F := Finset.mem_of_mem_erase hB0
  have hB0_ne_A0 : B0 ≠ A0 := (Finset.mem_erase.mp hB0).1
  have hW_card : W.card = 4 := by
    dsimp only [W]; rw [Finset.card_erase_of_mem hu0A, hF.1 A0 hA0]
  have hu0_not_rest : ∀ C ∈ F_rest, u0 ∉ C := by
    intro C hC hvC
    have hC_ne_B0 : C ≠ B0 := (Finset.mem_erase.mp hC).1
    have hC_erA : C ∈ F.erase A0 := (Finset.mem_erase.mp hC).2
    have hC_ne_A0 : C ≠ A0 := (Finset.mem_erase.mp hC_erA).1
    have hCF : C ∈ F := (Finset.mem_erase.mp hC_erA).2
    have hsub3 : ({A0, B0, C} : Finset (Finset ℕ)) ⊆ F.filter (u0 ∈ ·) := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hA0, hu0A⟩
      · exact Finset.mem_filter.mpr ⟨hB0F, hu0B⟩
      · exact Finset.mem_filter.mpr ⟨hCF, hvC⟩
    have hc3 : ({A0, B0, C} : Finset (Finset ℕ)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hC_ne_B0.symm]
      simp [hB0_ne_A0.symm, hC_ne_A0.symm]
    have hle := Finset.card_le_card hsub3
    omega
  have hrest_hit : ∀ C ∈ F_rest, (C ∩ W).Nonempty ∧ (C ∩ U).Nonempty := by
    intro C hC
    have hCF : C ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC)
    have hu0nC : u0 ∉ C := hu0_not_rest C hC
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy⟩ := hF.2.1 C hCF A0 hA0
      have hyC := (Finset.mem_inter.mp hy).1
      have hyA := (Finset.mem_inter.mp hy).2
      exact ⟨y, Finset.mem_inter.mpr ⟨hyC, Finset.mem_erase.mpr ⟨fun h => hu0nC (h ▸ hyC), hyA⟩⟩⟩
    · obtain ⟨y, hy⟩ := hF.2.1 C hCF B0 hB0F
      have hyC := (Finset.mem_inter.mp hy).1
      have hyB := (Finset.mem_inter.mp hy).2
      exact ⟨y, Finset.mem_inter.mpr ⟨hyC, Finset.mem_erase.mpr ⟨fun h => hu0nC (h ▸ hyC), hyB⟩⟩⟩
  have hdisj_WB0 : Disjoint W B0 := by
    by_contra hnd
    have hWB : (W ∩ B0).Nonempty := by
      by_contra hemp
      exact hnd (Finset.disjoint_left.mpr fun x hxW hxB => hemp ⟨x, Finset.mem_inter.mpr ⟨hxW, hxB⟩⟩)
    have hHitW : HitsAll W F := by
      intro E hEF
      by_cases hEA : E = A0
      · subst hEA
        obtain ⟨w, hwW⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
        exact ⟨w, Finset.mem_inter.mpr ⟨hwW, Finset.erase_subset u0 E hwW⟩⟩
      · by_cases hEB : E = B0
        · subst hEB; exact hWB
        · have hEr : E ∈ F_rest :=
            Finset.mem_erase.mpr ⟨hEB, Finset.mem_erase.mpr ⟨hEA, hEF⟩⟩
          obtain ⟨w, hw⟩ := (hrest_hit E hEr).1
          exact ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).2, (Finset.mem_inter.mp hw).1⟩⟩
    exact not_hitsAll_of_isErdosLovaszFamily hF (by omega) hHitW
  have hdisj_UA0 : Disjoint U A0 := by
    refine Finset.disjoint_left.mpr fun x hxU hxA => ?_
    exact Finset.disjoint_left.mp hdisj_WB0
      (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxU).1, hxA⟩)
      (Finset.mem_erase.mp hxU).2
  have hfibW : ∀ w ∈ W, 2 ≤ (F_rest.filter (fun C => C ∩ W = {w})).card := by
    intro w hwW
    let Tw := W.erase w
    have hTw_card : Tw.card ≤ 3 := by
      dsimp only [Tw]; rw [Finset.card_erase_of_mem hwW, hW_card]
    have h3 := erdosLovasz_five_triple_avoid_ge_three hF hTw_card
    have hA0_not : A0 ∉ F.filter (fun E => Disjoint Tw E) := by
      intro hmem
      have hd := (Finset.mem_filter.mp hmem).2
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hwW, hW_card]; omega)
      exact Finset.disjoint_left.mp hd hz (Finset.erase_subset u0 A0 (Finset.erase_subset w W hz))
    have hsub_ins : F.filter (fun E => Disjoint Tw E) ⊆
        insert B0 (F_rest.filter (fun C => C ∩ W = {w})) := by
      intro E hE
      have hEF : E ∈ F := (Finset.mem_filter.mp hE).1
      have hdE : Disjoint Tw E := (Finset.mem_filter.mp hE).2
      by_cases hEB : E = B0
      · simp [hEB]
      · have hEA : E ≠ A0 := fun h => hA0_not (h ▸ hE)
        have hEr : E ∈ F_rest := Finset.mem_erase.mpr ⟨hEB, Finset.mem_erase.mpr ⟨hEA, hEF⟩⟩
        refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hEr, ?_⟩)
        obtain ⟨z, hz⟩ := (hrest_hit E hEr).1
        have hzE := (Finset.mem_inter.mp hz).1
        have hzW := (Finset.mem_inter.mp hz).2
        have hzw : z = w := by
          by_contra hne
          exact Finset.disjoint_left.mp hdE (Finset.mem_erase.mpr ⟨hne, hzW⟩) hzE
        subst hzw
        ext y
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hyE, hyW⟩
          by_contra hne
          exact Finset.disjoint_left.mp hdE (Finset.mem_erase.mpr ⟨hne, hyW⟩) hyE
        · rintro rfl
          exact ⟨hzE, hzW⟩
    have hle_ins := (Finset.card_le_card hsub_ins).trans
      (Finset.card_insert_le B0 (F_rest.filter (fun C => C ∩ W = {w})))
    omega
  exact ⟨hdisj_WB0, hdisj_UA0, hrest_hit, hfibW⟩

/-! ## Section 2: Universal Indicator Mantel & Unified `17 <= |V(F)| <= 19` Bridge -/

private lemma deg_four_pair_cooccur {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    {u v : ℕ} (hu : deg F u = 4) (hv : deg F v = 4) :
    ∃ A ∈ F, u ∈ A ∧ v ∈ A := by
  by_contra hno
  let Fu := F.filter (u ∈ ·)
  let Fv := F.filter (v ∈ ·)
  have hdisj : Disjoint Fu Fv := by
    rw [Finset.disjoint_left]
    intro A hAu hAv
    exact hno ⟨A, (Finset.mem_filter.mp hAu).1,
      (Finset.mem_filter.mp hAu).2, (Finset.mem_filter.mp hAv).2⟩
  have hunion_card : (Fu ∪ Fv).card = 8 := by
    rw [Finset.card_union_of_disjoint hdisj]
    change deg F u + deg F v = 8
    rw [hu, hv]
  have hunion_sub : Fu ∪ Fv ⊆ F :=
    Finset.union_subset (Finset.filter_subset _ F) (Finset.filter_subset _ F)
  let R := F \ (Fu ∪ Fv)
  have hR_card : R.card = 4 := by
    dsimp only [R]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hunion_sub, h12, hunion_card]
  have hNE : ∀ E ∈ F, E.Nonempty :=
    fun E hE => Finset.card_pos.mp (by rw [hF.1 E hE]; omega)
  obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 2 R
    (fun X hX Y hY => hF.2.1 X (Finset.sdiff_subset hX) Y (Finset.sdiff_subset hY))
    (fun X hX => hNE X (Finset.sdiff_subset hX))
    (by omega)
  let S := insert u (insert v C)
  have hScard : S.card ≤ 4 := by
    dsimp only [S]
    have h1 := Finset.card_insert_le u (insert v C)
    have h2 := Finset.card_insert_le v C
    omega
  have hSHit : HitsAll S F := by
    intro E hEF
    by_cases huE : u ∈ E
    · exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_insert_self u _, huE⟩⟩
    · by_cases hvE : v ∈ E
      · exact ⟨v, Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self v C), hvE⟩⟩
      · have hER : E ∈ R := by
          refine Finset.mem_sdiff.mpr ⟨hEF, fun hEU => ?_⟩
          rcases Finset.mem_union.mp hEU with hEu | hEv
          · exact huE (Finset.mem_filter.mp hEu).2
          · exact hvE (Finset.mem_filter.mp hEv).2
        obtain ⟨y, hy⟩ := hChit E hER
        exact ⟨y, Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1),
            (Finset.mem_inter.mp hy).2⟩⟩
  exact not_hitsAll_of_isErdosLovaszFamily hF hScard hSHit

private lemma sum_edgeDeg4_card_eq (F : Finset (Finset ℕ)) :
    ∑ A ∈ F, (edgeDeg4 F A).card = 4 * (deg4Set F).card := by
  have h1 : ∀ A ∈ F, (edgeDeg4 F A).card = ∑ v ∈ deg4Set F, if v ∈ A then 1 else 0 := by
    intro A hA
    rw [← deg4Set_filter_mem_eq hA, card_filter_eq_sum_ite]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ v ∈ deg4Set F, (∑ A ∈ F, if v ∈ A then 1 else 0) = 4 := by
    intro v hv
    rw [← card_filter_eq_sum_ite]
    exact (Finset.mem_filter.mp hv).2
  rw [Finset.sum_congr rfl h2, sum_const_nat_eq, mul_comm]

private lemma even_sum_offDiag_of_symm {α : Type*} [DecidableEq α] (S : Finset α)
    (g : α → α → ℕ) (hsymm : ∀ x y, g x y = g y x) :
    ∃ m : ℕ, (∑ x ∈ S, ∑ y ∈ S.erase x, g x y) = 2 * m := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons a s ha ih =>
    obtain ⟨m, hm⟩ := ih
    have her_a : (Finset.cons a s ha).erase a = s := by
      ext y; simp only [Finset.mem_erase, Finset.mem_cons]
      constructor
      · rintro ⟨hne, rfl | hy⟩
        · exact False.elim (hne rfl)
        · exact hy
      · intro hy
        exact ⟨fun h => ha (h ▸ hy), Or.inr hy⟩
    have her_x : ∀ x ∈ s, (Finset.cons a s ha).erase x = insert a (s.erase x) := by
      intro x hx
      ext y; simp only [Finset.mem_erase, Finset.mem_cons, Finset.mem_insert]
      constructor
      · rintro ⟨hne, rfl | hy⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, hy⟩
      · rintro (rfl | ⟨hne, hy⟩)
        · exact ⟨fun h => ha (h ▸ hx), Or.inl rfl⟩
        · exact ⟨hne, Or.inr hy⟩
    have hsplit : (∑ x ∈ Finset.cons a s ha, ∑ y ∈ (Finset.cons a s ha).erase x, g x y) =
        (∑ y ∈ s, g a y) + (∑ x ∈ s, (g x a + ∑ y ∈ s.erase x, g x y)) := by
      rw [Finset.sum_cons, her_a]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [her_x x hx, Finset.sum_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    rw [hsplit, Finset.sum_add_distrib, hm]
    have hsym_sum : ∑ x ∈ s, g x a = ∑ y ∈ s, g a y :=
      Finset.sum_congr rfl fun x _ => hsymm x a
    rw [hsym_sum]
    exact ⟨(∑ y ∈ s, g a y) + m, by omega⟩

private lemma card_twelve_five_v4_triple_cooccur_ge_four {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    {A : Finset ℕ} (hA : A ∈ F) {x y z : ℕ}
    (hx : x ∈ edgeDeg4 F A) (hy : y ∈ edgeDeg4 F A) (hz : z ∈ edgeDeg4 F A)
    (_hxy : x ≠ y) (_hxz : x ≠ z) (_hyz : y ≠ z) :
    4 ≤ (F.filter (fun B => x ∈ B ∧ y ∈ B)).card +
      (F.filter (fun B => x ∈ B ∧ z ∈ B)).card +
      (F.filter (fun B => y ∈ B ∧ z ∈ B)).card := by
  let T : Finset ℕ := {x, y, z}
  have hT_card : T.card ≤ 3 := by
    dsimp only [T]
    have h1 := Finset.card_insert_le x ({y, z} : Finset ℕ)
    have h2 := Finset.card_insert_le y ({z} : Finset ℕ)
    simp at h2; omega
  have h3avoid : 3 ≤ (F.filter (fun B => Disjoint T B)).card :=
    erdosLovasz_five_triple_avoid_ge_three hF hT_card
  have hpt : ∀ B ∈ F,
      (if x ∈ B then 1 else 0) + (if y ∈ B then 1 else 0) + (if z ∈ B then 1 else 0) +
        (if Disjoint T B then 1 else 0) + (if x ∈ B ∧ y ∈ B ∧ z ∈ B then 1 else 0) =
      1 + (if x ∈ B ∧ y ∈ B then 1 else 0) + (if x ∈ B ∧ z ∈ B then 1 else 0) +
        (if y ∈ B ∧ z ∈ B then 1 else 0) := by
    intro B _
    have hdisj_iff : Disjoint T B ↔ x ∉ B ∧ y ∉ B ∧ z ∉ B := by
      simp only [T, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h; exact ⟨h (Or.inl rfl), h (Or.inr (Or.inl rfl)), h (Or.inr (Or.inr rfl))⟩
      · rintro ⟨hnx, hny, hnz⟩ w (rfl | rfl | rfl) <;> assumption
    by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B <;> by_cases hzB : z ∈ B <;>
      simp [hdisj_iff, hxB, hyB, hzB]
  have hsum := Finset.sum_congr (rfl : F = F) hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, sum_const_nat_eq, h12, mul_one,
    ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite,
    ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite,
    ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite] at hsum
  have hx4 : (F.filter (fun B => x ∈ B)).card = 4 := (Finset.mem_filter.mp hx).2
  have hy4 : (F.filter (fun B => y ∈ B)).card = 4 := (Finset.mem_filter.mp hy).2
  have hz4 : (F.filter (fun B => z ∈ B)).card = 4 := (Finset.mem_filter.mp hz).2
  rw [hx4, hy4, hz4] at hsum
  have hsum_eq : 4 + 4 + 4 + (F.filter (fun B => Disjoint T B)).card +
      (F.filter (fun B => x ∈ B ∧ y ∈ B ∧ z ∈ B)).card =
      12 + (F.filter (fun B => x ∈ B ∧ y ∈ B)).card +
      (F.filter (fun B => x ∈ B ∧ z ∈ B)).card +
      (F.filter (fun B => y ∈ B ∧ z ∈ B)).card := by convert hsum
  have hA_in : A ∈ F.filter (fun B => x ∈ B ∧ y ∈ B ∧ z ∈ B) :=
    Finset.mem_filter.mpr ⟨hA, (Finset.mem_filter.mp hx).1,
      (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hz).1⟩
  have hxyz_pos : 1 ≤ (F.filter (fun B => x ∈ B ∧ y ∈ B ∧ z ∈ B)).card :=
    Finset.card_pos.mpr ⟨A, hA_in⟩
  omega

def mantelG2Lower (k : ℕ) : ℕ :=
  if k ≤ 2 then 0 else if k = 3 then 1 else if k = 4 then 2 else 4

def mantelCap (k : ℕ) : ℕ :=
  k * (k - 1) - mantelG2Lower k

private lemma offDiag_mantelG2Lower_of_triple_pos (S : Finset ℕ) (hS_le5 : S.card ≤ 5)
    (g : ℕ → ℕ → ℕ) (hgsymm : ∀ x y, g x y = g y x)
    (htri : ∀ x ∈ S, ∀ y ∈ S.erase x, ∀ z ∈ (S.erase x).erase y, 1 ≤ g x y + g x z + g y z) :
    2 * mantelG2Lower S.card ≤ ∑ x ∈ S, ∑ y ∈ S.erase x, g x y := by
  by_cases hle2 : S.card ≤ 2
  · simp [mantelG2Lower, hle2]
  obtain ⟨e, he⟩ := even_sum_offDiag_of_symm S g hgsymm
  have htriple_lb : S.card * (S.card - 1) * (S.card - 2) ≤
      ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, (g x y + g x z + g y z) := by
    have hinner : ∀ x ∈ S, (S.card - 1) * (S.card - 2) ≤
        ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, (g x y + g x z + g y z) := by
      intro x hx
      have hy_b : ∀ y ∈ S.erase x, S.card - 2 ≤
          ∑ z ∈ (S.erase x).erase y, (g x y + g x z + g y z) := by
        intro y hy
        have hs := Finset.sum_le_sum (s := (S.erase x).erase y) (fun z hz => htri x hx y hy z hz)
        rw [sum_const_nat_eq, mul_one, Finset.card_erase_of_mem hy,
          Finset.card_erase_of_mem hx, Nat.sub_sub] at hs
        exact hs
      have hs := Finset.sum_le_sum (s := S.erase x) hy_b
      rw [sum_const_nat_eq, Finset.card_erase_of_mem hx] at hs
      exact hs
    have hs := Finset.sum_le_sum (s := S) hinner
    rw [sum_const_nat_eq, ← Nat.mul_assoc] at hs
    exact hs
  have hT1 : (∑ x ∈ S, ∑ y ∈ S.erase x, ∑ _z ∈ (S.erase x).erase y, g x y) =
      (S.card - 2) * ∑ x ∈ S, ∑ y ∈ S.erase x, g x y := by
    have h1 : ∀ x ∈ S, (∑ y ∈ S.erase x, ∑ _z ∈ (S.erase x).erase y, g x y) =
        (S.card - 2) * ∑ y ∈ S.erase x, g x y := by
      intro x hx
      have h2 : ∀ y ∈ S.erase x, (∑ _z ∈ (S.erase x).erase y, g x y) = (S.card - 2) * g x y := by
        intro y hy
        rw [sum_const_nat_eq, Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, Nat.sub_sub]
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have hT2 : (∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, g x z) =
      (S.card - 2) * ∑ x ∈ S, ∑ z ∈ S.erase x, g x z := by
    have h1 : ∀ x ∈ S, (∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, g x z) =
        (S.card - 2) * ∑ z ∈ S.erase x, g x z := by
      intro x hx
      have hrew : ∀ y ∈ S.erase x,
          (∑ z ∈ (S.erase x).erase y, g x z) =
            ∑ z ∈ S.erase x, if z ≠ y then g x z else 0 := by
        intro y _
        rw [← Finset.sum_filter]
        congr 1; ext z; simp only [Finset.mem_erase, Finset.mem_filter, and_comm]
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      have h2 : ∀ z ∈ S.erase x,
          (∑ y ∈ S.erase x, if z ≠ y then g x z else 0) = (S.card - 2) * g x z := by
        intro z hz
        have hf : ∀ y ∈ S.erase x,
            (if z ≠ y then g x z else 0) = if y ≠ z then g x z else 0 := by
          intro y _; by_cases h : y = z
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [Finset.sum_congr rfl hf, ← Finset.sum_filter]
        have hfeq : (S.erase x).filter (· ≠ z) = (S.erase x).erase z := by
          ext y; simp only [Finset.mem_filter, Finset.mem_erase, and_comm]
        rw [hfeq, sum_const_nat_eq, Finset.card_erase_of_mem hz, Finset.card_erase_of_mem hx,
          Nat.sub_sub]
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have hT3 : (∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, g y z) =
      (S.card - 2) * ∑ y ∈ S, ∑ z ∈ S.erase y, g y z := by
    have hrew1 : ∀ x ∈ S,
        (∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, g y z) =
          ∑ y ∈ S, ∑ z ∈ S.erase y, if x ≠ y ∧ x ≠ z then g y z else 0 := by
      intro x _
      have hinner : ∀ y ∈ S.erase x,
          (∑ z ∈ (S.erase x).erase y, g y z) =
            ∑ z ∈ S.erase y, if x ≠ z then g y z else 0 := by
        intro y _
        rw [← Finset.sum_filter]
        congr 1; ext z; simp only [Finset.mem_erase, Finset.mem_filter]
        exact ⟨fun ⟨hzy, hzx, hzS⟩ => ⟨⟨hzy, hzS⟩, Ne.symm hzx⟩,
          fun ⟨⟨hzy, hzS⟩, hxz⟩ => ⟨hzy, Ne.symm hxz, hzS⟩⟩
      rw [Finset.sum_congr rfl hinner]
      have houter : ∀ y ∈ S,
          (if y ≠ x then ∑ z ∈ S.erase y, if x ≠ z then g y z else 0 else 0) =
            ∑ z ∈ S.erase y, if x ≠ y ∧ x ≠ z then g y z else 0 := by
        intro y _
        by_cases hyx : y = x
        · subst hyx; simp
        · simp only [ne_eq, hyx, not_false_eq_true, ↓reduceIte]
          refine Finset.sum_congr rfl fun z _ => ?_
          simp [Ne.symm hyx]
      rw [← Finset.sum_congr rfl houter, ← Finset.sum_filter]
      congr 1; ext y; simp only [Finset.mem_erase, Finset.mem_filter, and_comm]
    rw [Finset.sum_congr rfl hrew1, Finset.sum_comm]
    have hswap : ∀ y ∈ S,
        (∑ x ∈ S, ∑ z ∈ S.erase y, if x ≠ y ∧ x ≠ z then g y z else 0) =
          (S.card - 2) * ∑ z ∈ S.erase y, g y z := by
      intro y hy
      rw [Finset.sum_comm]
      have h2 : ∀ z ∈ S.erase y,
          (∑ x ∈ S, if x ≠ y ∧ x ≠ z then g y z else 0) = (S.card - 2) * g y z := by
        intro z hz
        rw [← Finset.sum_filter]
        have hfeq : S.filter (fun x => x ≠ y ∧ x ≠ z) = (S.erase y).erase z := by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨hxS, hxy, hxz⟩ => ⟨hxz, hxy, hxS⟩, fun ⟨hxz, hxy, hxS⟩ => ⟨hxS, hxy, hxz⟩⟩
        rw [hfeq, sum_const_nat_eq, Finset.card_erase_of_mem hz, Finset.card_erase_of_mem hy,
          Nat.sub_sub]
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hswap, ← Finset.mul_sum]
  have hsum_split : (∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, (g x y + g x z + g y z)) =
      3 * (S.card - 2) * (∑ x ∈ S, ∑ y ∈ S.erase x, g x y) := by
    have h1 : ∀ x ∈ S,
        (∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, (g x y + g x z + g y z)) =
          (∑ y ∈ S.erase x, ∑ _z ∈ (S.erase x).erase y, g x y) +
          (∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, g x z) +
          (∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y, g y z) := by
      intro x _
      simp only [Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib, hT1, hT2, hT3]
    have h3mul : ∀ a b : ℕ, a * b + a * b + a * b = 3 * a * b := fun a b => by
      rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
    exact h3mul (S.card - 2) (∑ x ∈ S, ∑ y ∈ S.erase x, g x y)
  rw [hsum_split, he] at htriple_lb
  rcases (by omega : S.card = 3 ∨ S.card = 4 ∨ S.card = 5) with hk | hk | hk <;>
    (rw [hk] at htriple_lb ⊢; simp [mantelG2Lower]; omega)

private lemma sum_deg4_cooccur_mul_eq_sum_edgeDeg4 (F : Finset (Finset ℕ)) (w : ℕ → ℕ → ℕ) :
    ∑ x ∈ deg4Set F, ∑ y ∈ (deg4Set F).erase x,
      (F.filter (fun A => x ∈ A ∧ y ∈ A)).card * w x y =
    ∑ A ∈ F, ∑ x ∈ edgeDeg4 F A, ∑ y ∈ (edgeDeg4 F A).erase x, w x y := by
  have hrew1 : ∀ x ∈ deg4Set F, ∀ y ∈ (deg4Set F).erase x,
      (F.filter (fun A => x ∈ A ∧ y ∈ A)).card * w x y =
        ∑ A ∈ F, if x ∈ A ∧ y ∈ A then w x y else 0 := by
    intro _ _ _ _
    rw [← Finset.sum_filter, sum_const_nat_eq]
  have hrew2 : ∀ x ∈ deg4Set F,
      (∑ y ∈ (deg4Set F).erase x, (F.filter (fun A => x ∈ A ∧ y ∈ A)).card * w x y) =
        ∑ A ∈ F, ∑ y ∈ (deg4Set F).erase x, if x ∈ A ∧ y ∈ A then w x y else 0 := by
    intro x hx
    rw [Finset.sum_congr rfl (hrew1 x hx), Finset.sum_comm]
  rw [Finset.sum_congr rfl hrew2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hinner : ∀ x ∈ deg4Set F,
      (∑ y ∈ (deg4Set F).erase x, if x ∈ A ∧ y ∈ A then w x y else 0) =
        if x ∈ edgeDeg4 F A then ∑ y ∈ (edgeDeg4 F A).erase x, w x y else 0 := by
    intro x _
    by_cases hxE : x ∈ edgeDeg4 F A
    · simp only [hxE, ↓reduceIte]
      have hxA : x ∈ A := (Finset.mem_filter.mp hxE).1
      have hs : ∀ y ∈ (deg4Set F).erase x,
          (if x ∈ A ∧ y ∈ A then w x y else 0) = if y ∈ A then w x y else 0 :=
        fun _ _ => by simp [hxA]
      rw [Finset.sum_congr rfl hs, ← Finset.sum_filter]
      congr 1
      rw [← deg4Set_filter_mem_eq hA]
      ext y; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    · simp only [hxE, ↓reduceIte]
      have hxA : x ∉ A := fun h => hxE (by
        rw [← deg4Set_filter_mem_eq hA]
        exact Finset.mem_filter.mpr ⟨‹x ∈ deg4Set F›, h⟩)
      simp [hxA]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  congr 1
  ext x; simp only [Finset.mem_filter, ← deg4Set_filter_mem_eq hA]
  exact ⟨fun ⟨_, h2⟩ => h2, fun h2 => ⟨h2.1, h2⟩⟩

/-- Unconditional Universal Indicator Mantel Theorem for any 12-edge Erdos-Lovasz 5-family. -/
theorem card_twelve_five_universal_mantel_bound {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    (deg4Set F).card * ((deg4Set F).card - 1) +
      ∑ A ∈ F, mantelG2Lower (edgeDeg4 F A).card ≤
      ∑ A ∈ F, (edgeDeg4 F A).card * ((edgeDeg4 F A).card - 1) ∧
    (deg4Set F).card * ((deg4Set F).card - 1) ≤
      ∑ A ∈ F, mantelCap (edgeDeg4 F A).card := by
  let c (x y : ℕ) := (F.filter (fun B => x ∈ B ∧ y ∈ B)).card
  let h (x y : ℕ) := if 2 ≤ c x y then 1 else 0
  have hhsymm : ∀ x y, h x y = h y x := by
    intro x y
    have hceq : c x y = c y x := by
      dsimp only [c]; apply congrArg Finset.card; ext B; simp [and_comm]
    dsimp only [h]; rw [hceq]
  have hA_ind : ∀ A ∈ F,
      2 * mantelG2Lower (edgeDeg4 F A).card ≤
        ∑ x ∈ edgeDeg4 F A, ∑ y ∈ (edgeDeg4 F A).erase x, h x y := by
    intro A hA
    have hS_le5 : (edgeDeg4 F A).card ≤ 5 :=
      (Finset.card_le_card (Finset.filter_subset _ A)).trans (by rw [hF.1 A hA])
    refine offDiag_mantelG2Lower_of_triple_pos (edgeDeg4 F A) hS_le5 h hhsymm ?_
    intro x hx y hy z hz
    have hy_ne_x : y ≠ x := (Finset.mem_erase.mp hy).1
    have hyS : y ∈ edgeDeg4 F A := (Finset.mem_erase.mp hy).2
    have hz_ne_y : z ≠ y := (Finset.mem_erase.mp hz).1
    have hz_erx : z ∈ (edgeDeg4 F A).erase x := (Finset.mem_erase.mp hz).2
    have hz_ne_x : z ≠ x := (Finset.mem_erase.mp hz_erx).1
    have hzS : z ∈ edgeDeg4 F A := (Finset.mem_erase.mp hz_erx).2
    have h4 := card_twelve_five_v4_triple_cooccur_ge_four hF h12 hA hx hyS hzS
      hy_ne_x.symm hz_ne_x.symm hz_ne_y.symm
    change 4 ≤ c x y + c x z + c y z at h4
    dsimp only [h]
    split_ifs <;> omega
  have hsum_ind : 2 * ∑ A ∈ F, mantelG2Lower (edgeDeg4 F A).card ≤
      ∑ x ∈ deg4Set F, ∑ y ∈ (deg4Set F).erase x, c x y * h x y := by
    calc 2 * ∑ A ∈ F, mantelG2Lower (edgeDeg4 F A).card
        = ∑ A ∈ F, 2 * mantelG2Lower (edgeDeg4 F A).card :=
            Finset.mul_sum F (fun A => mantelG2Lower (edgeDeg4 F A).card) 2
      _ ≤ ∑ A ∈ F, ∑ x ∈ edgeDeg4 F A, ∑ y ∈ (edgeDeg4 F A).erase x, h x y :=
          Finset.sum_le_sum hA_ind
      _ = ∑ x ∈ deg4Set F, ∑ y ∈ (deg4Set F).erase x, c x y * h x y :=
          (sum_deg4_cooccur_mul_eq_sum_edgeDeg4 F h).symm
  have hpt_c : ∀ x ∈ deg4Set F, ∀ y ∈ (deg4Set F).erase x,
      c x y * h x y + 2 ≤ 2 * c x y := by
    intro x hx y hy
    have hyV4 : y ∈ deg4Set F := (Finset.mem_erase.mp hy).2
    obtain ⟨A, hAF, hxA, hyA⟩ := deg_four_pair_cooccur hF h12
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hyV4).2
    have hc1 : 1 ≤ c x y := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAF, hxA, hyA⟩⟩
    dsimp only [h]
    split_ifs <;> omega
  have hsum_pt : (∑ x ∈ deg4Set F, ∑ y ∈ (deg4Set F).erase x, c x y * h x y) +
      2 * ((deg4Set F).card * ((deg4Set F).card - 1)) ≤
      2 * ∑ x ∈ deg4Set F, ∑ y ∈ (deg4Set F).erase x, c x y := by
    have h1 : ∀ x ∈ deg4Set F,
        (∑ y ∈ (deg4Set F).erase x, c x y * h x y) + 2 * ((deg4Set F).card - 1) ≤
          2 * ∑ y ∈ (deg4Set F).erase x, c x y := by
      intro x hx
      have hs := Finset.sum_le_sum (hpt_c x hx)
      rw [Finset.sum_add_distrib, sum_const_nat_eq, Finset.card_erase_of_mem hx,
        ← Finset.mul_sum] at hs
      omega
    have hs := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, sum_const_nat_eq, ← Finset.mul_sum] at hs
    have hmul2 : (deg4Set F).card * (2 * ((deg4Set F).card - 1)) =
      2 * ((deg4Set F).card * ((deg4Set F).card - 1)) := Nat.mul_left_comm _ _ _
    rw [hmul2] at hs
    omega
  have hsum_c : (∑ x ∈ deg4Set F, ∑ y ∈ (deg4Set F).erase x, c x y) =
      ∑ A ∈ F, (edgeDeg4 F A).card * ((edgeDeg4 F A).card - 1) := by
    have hw1 := sum_deg4_cooccur_mul_eq_sum_edgeDeg4 F (fun _ _ => 1)
    simp only [mul_one] at hw1
    rw [hw1]
    refine Finset.sum_congr rfl fun A _ => ?_
    have h1 : ∀ x ∈ edgeDeg4 F A, (∑ _y ∈ (edgeDeg4 F A).erase x, 1) = (edgeDeg4 F A).card - 1 := by
      intro x hx
      rw [sum_const_nat_eq, mul_one, Finset.card_erase_of_mem hx]
    rw [Finset.sum_congr rfl h1, sum_const_nat_eq]
  rw [hsum_c] at hsum_pt
  have hmain : (deg4Set F).card * ((deg4Set F).card - 1) +
      ∑ A ∈ F, mantelG2Lower (edgeDeg4 F A).card ≤
      ∑ A ∈ F, (edgeDeg4 F A).card * ((edgeDeg4 F A).card - 1) := by omega
  have hcap_eq : (∑ A ∈ F, mantelCap (edgeDeg4 F A).card) +
      ∑ A ∈ F, mantelG2Lower (edgeDeg4 F A).card =
      ∑ A ∈ F, (edgeDeg4 F A).card * ((edgeDeg4 F A).card - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hle5 : (edgeDeg4 F A).card ≤ 5 :=
      (Finset.card_le_card (Finset.filter_subset _ A)).trans (by rw [hF.1 A hA])
    dsimp only [mantelCap]
    rcases (by omega : (edgeDeg4 F A).card = 0 ∨ (edgeDeg4 F A).card = 1 ∨
        (edgeDeg4 F A).card = 2 ∨ (edgeDeg4 F A).card = 3 ∨
        (edgeDeg4 F A).card = 4 ∨ (edgeDeg4 F A).card = 5) with hk | hk | hk | hk | hk | hk <;>
      rw [hk] <;> simp [mantelG2Lower]
  exact ⟨hmain, by omega⟩

/-- Streamlined 4-line computer-free elimination of `|V(F)| = 21` from `5 <= n4` and `2 * n2 <= 12`. -/
theorem card_twelve_five_v21_impossible {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    (F.biUnion id).card ≠ 21 := by
  intro hv21
  have hvc := card_twelve_five_vertex_count_eq hF h12
  have hd2 := (card_twelve_five_deg2_edges_card_eq_two_mul hF h12).2
  have hn4_ge5 := card_twelve_five_deg4_ge_five hF h12
  dsimp only [deg4Set, deg] at hvc hd2 hn4_ge5
  rw [hv21] at hvc
  omega

/-- Streamlined computer-free elimination of `|V(F)| = 20`: `12 + 2 * n2 <= 4 * n4` forces
`n4 = 6, n2 = 6` and `k4(A) = 2` for every `A in F`, giving `30 <= 24` in Universal Mantel. -/
theorem card_twelve_five_v20_impossible {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    (F.biUnion id).card ≠ 20 := by
  intro hv20
  have hvc := card_twelve_five_vertex_count_eq hF h12
  have hd2 := card_twelve_five_deg2_edges_card_eq_two_mul hF h12
  have hn4_ge5 := card_twelve_five_deg4_ge_five hF h12
  have hmantel := (card_twelve_five_universal_mantel_bound hF h12).2
  dsimp only at hvc hd2
  rw [hv20] at hvc
  let n2 := ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 2)).card
  let n4 := (deg4Set F).card
  have hn2_eq_n4 : n2 = n4 := by
    change _ ∧ _ ∧ _ at hvc
    dsimp only [n2, n4, deg4Set, deg] at *
    omega
  have hn4_le6 : n4 ≤ 6 := by
    have h2n2 := hd2.2
    dsimp only [n2] at *
    omega
  have hpt_lb : ∀ A ∈ F,
      1 + (if (A.filter (fun v => deg F v = 2)).card = 1 then 1 else 0) ≤ (edgeDeg4 F A).card := by
    intro A hA
    rcases card_twelve_five_local_excess_identity hF h12 hA with ⟨_, _, _, hk2_le1, hk4_ge⟩
    dsimp only [deg, edgeDeg4] at hk2_le1 hk4_ge ⊢
    split_ifs <;> omega
  have hsum_lb := Finset.sum_le_sum hpt_lb
  rw [Finset.sum_add_distrib, sum_const_nat_eq, h12, mul_one, ← card_filter_eq_sum_ite,
    sum_edgeDeg4_card_eq] at hsum_lb
  have hd2_1 : (F.filter (fun A => (A.filter (fun v => deg F v = 2)).card = 1)).card = 2 * n2 := hd2.1
  rw [hd2_1] at hsum_lb
  have hn4_6 : n4 = 6 := by dsimp only [n4] at *; omega
  have hn2_6 : n2 = 6 := by omega
  have hrem_zero : ∑ A ∈ F, ((edgeDeg4 F A).card -
      (1 + if (A.filter (fun v => deg F v = 2)).card = 1 then 1 else 0)) = 0 := by
    have hadd : (∑ A ∈ F, ((edgeDeg4 F A).card -
        (1 + if (A.filter (fun v => deg F v = 2)).card = 1 then 1 else 0))) +
        (∑ A ∈ F, (1 + if (A.filter (fun v => deg F v = 2)).card = 1 then 1 else 0)) =
        ∑ A ∈ F, (edgeDeg4 F A).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A hA => Nat.sub_add_cancel (hpt_lb A hA)
    rw [Finset.sum_add_distrib, sum_const_nat_eq, h12, mul_one, ← card_filter_eq_sum_ite,
      hd2_1, sum_edgeDeg4_card_eq] at hadd
    dsimp only [n4] at hn4_6
    omega
  have hk4_le2 : ∀ A ∈ F, mantelCap (edgeDeg4 F A).card ≤ 2 := by
    intro A hA
    have h0 := (Finset.sum_eq_zero_iff.mp hrem_zero) A hA
    have hlb := hpt_lb A hA
    have hk4_le : (edgeDeg4 F A).card ≤ 2 := by split_ifs at h0 hlb <;> omega
    rcases (by omega : (edgeDeg4 F A).card = 1 ∨ (edgeDeg4 F A).card = 2) with hk | hk <;>
      rw [hk] <;> simp [mantelCap, mantelG2Lower]
  have hcap_le24 : ∑ A ∈ F, mantelCap (edgeDeg4 F A).card ≤ 24 := by
    have hs := Finset.sum_le_sum hk4_le2
    rw [sum_const_nat_eq, h12] at hs
    omega
  dsimp only [n4] at hn4_6
  rw [hn4_6] at hmantel
  omega

private lemma edgeDeg3_card_le_deg3Set_card {F : Finset (Finset ℕ)} {A : Finset ℕ} (hA : A ∈ F) :
    (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card ≤
      ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 3)).card := by
  refine Finset.card_le_card fun v hv => ?_
  rcases Finset.mem_filter.mp hv with ⟨hvA, hd3⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩, hd3⟩

/-- Linearized Mantel barrier whenever `n3 <= 2`: `n4 * (n4 - 1) + 108 <= 20 * n4 + 2 * n2`. -/
theorem card_twelve_five_n3_le_two_mantel_linear {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hn3 : ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 3)).card ≤ 2) :
    let n2 := ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 2)).card
    let n4 := ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card
    n4 * (n4 - 1) + 108 ≤ 20 * n4 + 2 * n2 := by
  intro n2 n4
  have hmantel := (card_twelve_five_universal_mantel_bound hF h12).2
  have hlin : ∀ A ∈ F,
      mantelCap (edgeDeg4 F A).card +
        (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 8 else 9) ≤
      5 * (edgeDeg4 F A).card := by
    intro A hA
    rcases card_twelve_five_local_excess_identity hF h12 hA with ⟨h5, _, _, hk2_le1, hk4_ge⟩
    have hk3_le2 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card ≤ 2 :=
      (edgeDeg3_card_le_deg3Set_card hA).trans hn3
    have hk4_eq : (edgeDeg4 F A).card = (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card := rfl
    rw [hk4_eq]
    by_cases hk2 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1
    · simp only [hk2, ↓reduceIte]
      rcases (by omega : (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 2 ∨
          (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 3 ∨
          (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 4) with hk | hk | hk <;>
        rw [hk] <;> simp [mantelCap, mantelG2Lower]
    · simp only [hk2, ↓reduceIte]
      rcases (by omega : (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 3 ∨
          (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 4 ∨
          (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 5) with hk | hk | hk <;>
        rw [hk] <;> simp [mantelCap, mantelG2Lower]
  have hsum_lin := Finset.sum_le_sum hlin
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_edgeDeg4_card_eq] at hsum_lin
  have hpen : (∑ A ∈ F, if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 8 else 9) +
      2 * n2 = 108 := by
    have hpt : ∀ A ∈ F,
        (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 8 else 9) +
          (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 1 else 0) = 9 := by
      intro A _; split_ifs <;> omega
    have hs := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, sum_const_nat_eq, h12, ← card_filter_eq_sum_ite,
      (card_twelve_five_deg2_edges_card_eq_two_mul hF h12).1] at hs
    dsimp only [n2]; omega
  change (deg4Set F).card * ((deg4Set F).card - 1) + 108 ≤ 20 * (deg4Set F).card + 2 * n2
  omega

/-- Computer-free elimination of `|V(F)| = 15` (`n2 = 0, n3 = 0, n4 = 15`). -/
theorem card_twelve_five_v15_impossible {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    (F.biUnion id).card ≠ 15 := by
  intro h15
  have hvc := card_twelve_five_vertex_count_eq hF h12
  dsimp only at hvc
  rw [h15] at hvc
  have hn3_le2 : ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 3)).card ≤ 2 := by omega
  have hlin := card_twelve_five_n3_le_two_mantel_linear hF h12 hn3_le2
  dsimp only at hlin
  have hn4_15 : ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 15 := by omega
  have hn2_0 : ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 0 := by omega
  rw [hn4_15, hn2_0] at hlin
  omega

/-- Computer-free elimination of all three `|V(F)| = 16` profiles (`n4 in {12, 13, 14}`). -/
theorem card_twelve_five_v16_impossible {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    (F.biUnion id).card ≠ 16 := by
  intro h16
  have hvc := card_twelve_five_vertex_count_eq hF h12
  dsimp only at hvc
  rw [h16] at hvc
  let V := F.biUnion id
  let V3 := V.filter (fun v => (F.filter (v ∈ ·)).card = 3)
  let n2 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card
  let n3 := V3.card
  let n4 := (deg4Set F).card
  have hvc' : 16 = n2 + n3 + n4 ∧ 2 * n2 + 3 * n3 + 4 * n4 = 60 ∧ 2 * 16 + n3 + 2 * n4 = 60 := hvc
  by_cases hn4_ge13 : 13 ≤ n4
  · have hn3_le2 : n3 ≤ 2 := by omega
    have hlin := card_twelve_five_n3_le_two_mantel_linear hF h12 hn3_le2
    change n4 * (n4 - 1) + 108 ≤ 20 * n4 + 2 * n2 at hlin
    rcases (by omega : n4 = 13 ∨ n4 = 14) with hn4_13 | hn4_14
    · rw [hn4_13] at hlin hvc'; omega
    · rw [hn4_14] at hlin hvc'; omega
  · have hn4_12 : n4 = 12 := by omega
    have hn2_0 : n2 = 0 := by omega
    have hn3_4 : n3 = 4 := by omega
    have hmantel := (card_twelve_five_universal_mantel_bound hF h12).2
    change n4 * (n4 - 1) ≤ ∑ A ∈ F, mantelCap (edgeDeg4 F A).card at hmantel
    rw [hn4_12] at hmantel
    have hk2_zero : ∀ A ∈ F, (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 0 := by
      intro A hA
      have hsub : A.filter (fun v => (F.filter (v ∈ ·)).card = 2) ⊆
          V.filter (fun v => (F.filter (v ∈ ·)).card = 2) := fun v hv =>
        Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hA, (Finset.mem_filter.mp hv).1⟩,
          (Finset.mem_filter.mp hv).2⟩
      have hle := Finset.card_le_card hsub
      change _ ≤ n2 at hle; omega
    have hk4_range : ∀ A ∈ F, 1 ≤ (edgeDeg4 F A).card ∧ (edgeDeg4 F A).card ≤ 5 := by
      intro A hA
      exact ⟨(card_twelve_five_local_excess_identity hF h12 hA).2.2.2.2.trans' (by omega),
        (Finset.card_le_card (Finset.filter_subset _ A)).trans (by rw [hF.1 A hA])⟩
    let F1 := F.filter (fun A => (edgeDeg4 F A).card = 1)
    let F2 := F.filter (fun A => (edgeDeg4 F A).card = 2)
    have htan : ∀ A ∈ F,
        2 * mantelCap (edgeDeg4 F A).card + 23 ≤
          11 * (edgeDeg4 F A).card +
            5 * (if (edgeDeg4 F A).card = 2 then 1 else 0) +
            12 * (if (edgeDeg4 F A).card = 1 then 1 else 0) := by
      intro A hA
      have ⟨hge1, hle5⟩ := hk4_range A hA
      rcases (by omega : (edgeDeg4 F A).card = 1 ∨ (edgeDeg4 F A).card = 2 ∨
          (edgeDeg4 F A).card = 3 ∨ (edgeDeg4 F A).card = 4 ∨ (edgeDeg4 F A).card = 5)
        with hk | hk | hk | hk | hk <;> rw [hk] <;> simp [mantelCap, mantelG2Lower]
    have hsum_tan := Finset.sum_le_sum htan
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_const_nat_eq, h12, sum_edgeDeg4_card_eq,
      ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite] at hsum_tan
    change 2 * (∑ A ∈ F, mantelCap (edgeDeg4 F A).card) + 12 * 23 ≤
      11 * (4 * n4) + 5 * F2.card + 12 * F1.card at hsum_tan
    have hm12_lb : 12 ≤ 5 * F2.card + 12 * F1.card := by omega
    by_cases hF1_pos : 0 < F1.card
    · obtain ⟨E0, hE0_mem⟩ := Finset.card_pos.mp hF1_pos
      have hE0F : E0 ∈ F := (Finset.mem_filter.mp hE0_mem).1
      have hk4_E0 : (edgeDeg4 F E0).card = 1 := (Finset.mem_filter.mp hE0_mem).2
      rcases card_twelve_five_local_excess_identity hF h12 hE0F with ⟨h5_E0, _, _, _, _⟩
      have hk2_E0 := hk2_zero E0 hE0F
      change (E0.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card +
        (E0.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card + (edgeDeg4 F E0).card = 5 at h5_E0
      have hk3_E0 : (E0.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 4 := by omega
      have hlin_E0 : ∀ B ∈ F.erase E0, (E0 ∩ B).card = 1 := fun B hBer =>
        card_twelve_five_linear_edge_inter_eq_one hF h12 hE0F hBer
          (by change (edgeDeg4 F E0).card = (E0.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card + 1; omega)
      have hV3_eq : E0.filter (fun v => (F.filter (v ∈ ·)).card = 3) = V3 :=
        Finset.eq_of_subset_of_card_le
          (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨E0, hE0F, (Finset.mem_filter.mp hv).1⟩,
            (Finset.mem_filter.mp hv).2⟩)
          (by omega)
      have hV3_sub_E0 : V3 ⊆ E0 := by rw [← hV3_eq]; exact Finset.filter_subset _ E0
      have hk4_rest : ∀ B ∈ F.erase E0,
          mantelCap (edgeDeg4 F B).card + 14 ≤ 6 * (edgeDeg4 F B).card := by
        intro B hBer
        have hBF : B ∈ F := Finset.mem_of_mem_erase hBer
        have hsub_inter : B.filter (fun v => (F.filter (v ∈ ·)).card = 3) ⊆ E0 ∩ B := by
          intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvB, hd3⟩
          exact Finset.mem_inter.mpr ⟨hV3_sub_E0 (Finset.mem_filter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨B, hBF, hvB⟩, hd3⟩), hvB⟩
        have hk3_B_le1 : (B.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card ≤ 1 :=
          (Finset.card_le_card hsub_inter).trans (Nat.le_of_eq (hlin_E0 B hBer))
        rcases card_twelve_five_local_excess_identity hF h12 hBF with ⟨h5_B, _, _, _, _⟩
        have hk2_B := hk2_zero B hBF
        have ⟨_, hle5_B⟩ := hk4_range B hBF
        change (B.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card +
          (B.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card + (edgeDeg4 F B).card = 5 at h5_B
        rcases (by omega : (edgeDeg4 F B).card = 4 ∨ (edgeDeg4 F B).card = 5) with hk | hk <;>
          rw [hk] <;> simp [mantelCap, mantelG2Lower]
      have hsum_rest := Finset.sum_le_sum hk4_rest
      rw [Finset.sum_add_distrib, sum_const_nat_eq, Finset.card_erase_of_mem hE0F, h12,
        ← Finset.mul_sum] at hsum_rest
      have hsplit_cap : ∑ A ∈ F, mantelCap (edgeDeg4 F A).card =
          mantelCap (edgeDeg4 F E0).card + ∑ B ∈ F.erase E0, mantelCap (edgeDeg4 F B).card :=
        (Finset.add_sum_erase F (fun A => mantelCap (edgeDeg4 F A).card) hE0F).symm
      have hsplit_k4 : ∑ A ∈ F, (edgeDeg4 F A).card =
          (edgeDeg4 F E0).card + ∑ B ∈ F.erase E0, (edgeDeg4 F B).card :=
        (Finset.add_sum_erase F (fun A => (edgeDeg4 F A).card) hE0F).symm
      rw [sum_edgeDeg4_card_eq] at hsplit_k4
      change 4 * n4 = _ at hsplit_k4
      have hmE0 : mantelCap (edgeDeg4 F E0).card = 0 := by rw [hk4_E0]; simp [mantelCap, mantelG2Lower]
      omega
    · have hF2_ge3 : 3 ≤ F2.card := by omega
      obtain ⟨E1, hE1_F2⟩ := Finset.card_pos.mp (by omega : 0 < F2.card)
      have hF2_er1 : 2 ≤ (F2.erase E1).card := by rw [Finset.card_erase_of_mem hE1_F2]; omega
      obtain ⟨E2, hE2_er1⟩ := Finset.card_pos.mp (by omega : 0 < (F2.erase E1).card)
      have hF2_er2 : 1 ≤ ((F2.erase E1).erase E2).card := by rw [Finset.card_erase_of_mem hE2_er1]; omega
      obtain ⟨E3, hE3_er2⟩ := Finset.card_pos.mp (by omega : 0 < ((F2.erase E1).erase E2).card)
      have hE1F : E1 ∈ F := (Finset.mem_filter.mp hE1_F2).1
      have hk4_E1 : (edgeDeg4 F E1).card = 2 := (Finset.mem_filter.mp hE1_F2).2
      have hE2_ne_E1 : E2 ≠ E1 := (Finset.mem_erase.mp hE2_er1).1
      have hE2_F2 : E2 ∈ F2 := (Finset.mem_erase.mp hE2_er1).2
      have hE3_ne_E2 : E3 ≠ E2 := (Finset.mem_erase.mp hE3_er2).1
      have hE3_er1 : E3 ∈ F2.erase E1 := (Finset.mem_erase.mp hE3_er2).2
      have hE3_ne_E1 : E3 ≠ E1 := (Finset.mem_erase.mp hE3_er1).1
      have hE3_F2 : E3 ∈ F2 := (Finset.mem_erase.mp hE3_er1).2
      rcases card_twelve_five_local_excess_identity hF h12 hE1F with ⟨h5_E1, hsA_E1, _, _, _⟩
      have hk2_E1 := hk2_zero E1 hE1F
      change (E1.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card +
        (E1.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card + (edgeDeg4 F E1).card = 5 at h5_E1
      have hk3_E1 : (E1.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 3 := by omega
      have hsA_12 : ∑ B ∈ F.erase E1, (E1 ∩ B).card = 12 := by
        rw [← sum_deg_sub_one_eq_sum_inter_card hE1F]
        change (∑ v ∈ E1, (deg F v - 1)) + (E1.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card =
          10 + (edgeDeg4 F E1).card at hsA_E1
        omega
      have hinter_ge2 : ∀ B ∈ F2, 2 ≤ (E1 ∩ B).card := by
        intro B hB_F2
        have hBF : B ∈ F := (Finset.mem_filter.mp hB_F2).1
        have hk4_B : (edgeDeg4 F B).card = 2 := (Finset.mem_filter.mp hB_F2).2
        rcases card_twelve_five_local_excess_identity hF h12 hBF with ⟨h5_B, _, _, _, _⟩
        have hk2_B := hk2_zero B hBF
        change (B.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card +
          (B.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card + (edgeDeg4 F B).card = 5 at h5_B
        have hk3_B : (B.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 3 := by omega
        let U1 := E1.filter (fun v => (F.filter (v ∈ ·)).card = 3)
        let UB := B.filter (fun v => (F.filter (v ∈ ·)).card = 3)
        have hU_sub : U1 ∪ UB ⊆ V3 := Finset.union_subset
          (fun v hv => Finset.mem_filter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨E1, hE1F, (Finset.mem_filter.mp hv).1⟩, (Finset.mem_filter.mp hv).2⟩)
          (fun v hv => Finset.mem_filter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨B, hBF, (Finset.mem_filter.mp hv).1⟩, (Finset.mem_filter.mp hv).2⟩)
        have hunion_le : (U1 ∪ UB).card ≤ 4 := (Finset.card_le_card hU_sub).trans (by omega)
        have hcu := Finset.card_union_add_card_inter U1 UB
        have hinter_U : 2 ≤ (U1 ∩ UB).card := by
          change U1.card = 3 at hk3_E1; change UB.card = 3 at hk3_B; omega
        have hsub_EB : U1 ∩ UB ⊆ E1 ∩ B := fun v hv =>
          Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).1,
            (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).1⟩
        exact hinter_U.trans (Finset.card_le_card hsub_EB)
      have hE2_erF : E2 ∈ F.erase E1 := Finset.mem_erase.mpr ⟨hE2_ne_E1, (Finset.mem_filter.mp hE2_F2).1⟩
      have hE3_erF : E3 ∈ F.erase E1 := Finset.mem_erase.mpr ⟨hE3_ne_E1, (Finset.mem_filter.mp hE3_F2).1⟩
      have hpt_lb : ∀ B ∈ F.erase E1,
          1 + (if B = E2 then 1 else 0) + (if B = E3 then 1 else 0) ≤ (E1 ∩ B).card := by
        intro B hBer
        have hge1 : 1 ≤ (E1 ∩ B).card :=
          Finset.card_pos.mpr (hF.2.1 E1 hE1F B (Finset.mem_of_mem_erase hBer))
        by_cases h2 : B = E2
        · subst h2; simp [hE3_ne_E2.symm]; exact hinter_ge2 B hE2_F2
        · by_cases h3 : B = E3
          · subst h3; simp [hE3_ne_E2]; exact hinter_ge2 B hE3_F2
          · simp [h2, h3, hge1]
      have hsum_lb := Finset.sum_le_sum hpt_lb
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const_nat_eq,
        Finset.card_erase_of_mem hE1F, h12, mul_one,
        ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite] at hsum_lb
      have hc2 : 1 ≤ ((F.erase E1).filter (· = E2)).card :=
        Finset.card_pos.mpr ⟨E2, Finset.mem_filter.mpr ⟨hE2_erF, rfl⟩⟩
      have hc3 : 1 ≤ ((F.erase E1).filter (· = E3)).card :=
        Finset.card_pos.mpr ⟨E3, Finset.mem_filter.mpr ⟨hE3_erF, rfl⟩⟩
      omega

/-- Computer-free elimination of `n4 in {12, 13}` at `|V(F)| = 17`, leaving `9 <= n4 <= 11`. -/
theorem card_twelve_five_v17_n4_bounds {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv17 : (F.biUnion id).card = 17) :
    let V := F.biUnion id
    let n4 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card
    9 ≤ n4 ∧ n4 ≤ 11 := by
  intro V n4
  have hvc := card_twelve_five_vertex_count_eq hF h12
  dsimp only at hvc
  rw [hv17] at hvc
  let V3 := V.filter (fun v => (F.filter (v ∈ ·)).card = 3)
  let n2 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card
  let n3 := V3.card
  have hvc' : 17 = n2 + n3 + n4 ∧ 2 * n2 + 3 * n3 + 4 * n4 = 60 ∧ 2 * 17 + n3 + 2 * n4 = 60 := hvc
  refine ⟨by omega, ?_⟩
  by_contra hgt11
  have hmantel := (card_twelve_five_universal_mantel_bound hF h12).2
  change n4 * (n4 - 1) ≤ ∑ A ∈ F, mantelCap (edgeDeg4 F A).card at hmantel
  rcases (by omega : n4 = 13 ∨ n4 = 12) with hn4_13 | hn4_12
  · have hn3_0 : n3 = 0 := by omega
    have hn2_4 : n2 = 4 := by omega
    have hlin : ∀ A ∈ F,
        mantelCap (edgeDeg4 F A).card +
          (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 10 else 9) ≤
        5 * (edgeDeg4 F A).card := by
      intro A hA
      rcases card_twelve_five_local_excess_identity hF h12 hA with ⟨h5, _, _, hk2_le1, _⟩
      have hk3_0 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 0 := by
        have hle := edgeDeg3_card_le_deg3Set_card hA
        change _ ≤ n3 at hle; omega
      change (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card +
        (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card + (edgeDeg4 F A).card = 5 at h5
      by_cases hk2 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1
      · have hk4_4 : (edgeDeg4 F A).card = 4 := by omega
        simp [hk2, hk4_4, mantelCap, mantelG2Lower]
      · have hk4_5 : (edgeDeg4 F A).card = 5 := by omega
        simp [hk2, hk4_5, mantelCap, mantelG2Lower]
    have hs := Finset.sum_le_sum hlin
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_edgeDeg4_card_eq] at hs
    have hpen : (∑ A ∈ F, if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 10 else 9) =
        108 + 2 * n2 := by
      have hpt : ∀ A ∈ F,
          (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 10 else 9) =
            9 + (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 1 else 0) := by
        intro A _; split_ifs <;> omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, sum_const_nat_eq, h12,
        ← card_filter_eq_sum_ite, (card_twelve_five_deg2_edges_card_eq_two_mul hF h12).1]
    have hn4_eq : (deg4Set F).card = n4 := rfl
    rw [hpen, hn4_eq, hn4_13, hn2_4] at hs
    rw [hn4_13] at hmantel
    omega
  · have hn3_2 : n3 = 2 := by omega
    have hn2_3 : n2 = 3 := by omega
    have hdouble_k3 : ∑ A ∈ F, (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 3 * n3 := by
      have hfilt : ∀ A ∈ F, V3.filter (· ∈ A) = A.filter (fun v => (F.filter (v ∈ ·)).card = 3) := by
        intro A hA; ext x; simp only [V3, V, Finset.mem_filter, Finset.mem_biUnion, id_eq]
        exact ⟨fun ⟨⟨_, hd3⟩, hxA⟩ => ⟨hxA, hd3⟩, fun ⟨hxA, hd3⟩ => ⟨⟨⟨A, hA, hxA⟩, hd3⟩, hxA⟩⟩
      have h1 : ∀ A ∈ F,
          (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = ∑ v ∈ V3, if v ∈ A then 1 else 0 := by
        intro A hA; rw [← hfilt A hA, card_filter_eq_sum_ite]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∀ v ∈ V3, (∑ A ∈ F, if v ∈ A then 1 else 0) = 3 := by
        intro v hv; rw [← card_filter_eq_sum_ite]; exact (Finset.mem_filter.mp hv).2
      rw [Finset.sum_congr rfl h2, sum_const_nat_eq, mul_comm]
    let remTerm (A : Finset ℕ) :=
      if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then
        (if (edgeDeg4 F A).card = 3 then 1 else 0)
      else (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card
    have hlin4 : ∀ A ∈ F,
        mantelCap (edgeDeg4 F A).card +
          (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 6 else 4) +
          remTerm A ≤ 4 * (edgeDeg4 F A).card := by
      intro A hA
      rcases card_twelve_five_local_excess_identity hF h12 hA with ⟨h5, _, _, hk2_le1, hk4_ge⟩
      have hk3_le2 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card ≤ 2 := by
        have hle := edgeDeg3_card_le_deg3Set_card hA; change _ ≤ n3 at hle; omega
      change (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card +
        (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card + (edgeDeg4 F A).card = 5 at h5
      change _ + 1 ≤ (edgeDeg4 F A).card at hk4_ge
      dsimp only [remTerm]
      by_cases hk2 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1
      · simp only [hk2, ↓reduceIte]
        rcases (by omega : (edgeDeg4 F A).card = 2 ∨ (edgeDeg4 F A).card = 3 ∨
            (edgeDeg4 F A).card = 4) with hk | hk | hk <;> rw [hk] <;> simp [mantelCap, mantelG2Lower]
      · simp only [hk2, ↓reduceIte]
        rcases (by omega : (edgeDeg4 F A).card = 3 ∨ (edgeDeg4 F A).card = 4 ∨
            (edgeDeg4 F A).card = 5) with hk | hk | hk
        · have hk3 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 2 := by omega
          rw [hk, hk3]; simp [mantelCap, mantelG2Lower]
        · have hk3 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 1 := by omega
          rw [hk, hk3]; simp [mantelCap, mantelG2Lower]
        · have hk3 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 0 := by omega
          rw [hk, hk3]; simp [mantelCap, mantelG2Lower]
    have hs4 := Finset.sum_le_sum hlin4
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_edgeDeg4_card_eq] at hs4
    have hpen64 : (∑ A ∈ F, if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 6 else 4) =
        48 + 4 * n2 := by
      have hpt : ∀ A ∈ F,
          (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 6 else 4) =
            4 + 2 * (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 1 else 0) := by
        intro A _; split_ifs <;> omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, sum_const_nat_eq, h12,
        ← Finset.mul_sum, ← card_filter_eq_sum_ite,
        (card_twelve_five_deg2_edges_card_eq_two_mul hF h12).1]
      dsimp only [n2, V]; omega
    have hn4_eq : (deg4Set F).card = n4 := rfl
    rw [hpen64, hn4_eq, hn4_12, hn2_3] at hs4
    rw [hn4_12] at hmantel
    have hrem_zero : ∑ A ∈ F, remTerm A = 0 := by omega
    let D2 := F.filter (fun A => (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 ∧
      (edgeDeg4 F A).card = 2)
    have hk3_eq_two_ind : ∀ A ∈ F,
        (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card =
          2 * (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 ∧
            (edgeDeg4 F A).card = 2 then 1 else 0) := by
      intro A hA
      rcases card_twelve_five_local_excess_identity hF h12 hA with ⟨h5, _, _, hk2_le1, hk4_ge⟩
      have hr0 := (Finset.sum_eq_zero_iff.mp hrem_zero) A hA
      dsimp only [remTerm] at hr0
      change (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card +
        (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card + (edgeDeg4 F A).card = 5 at h5
      change _ + 1 ≤ (edgeDeg4 F A).card at hk4_ge
      by_cases hk2 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1
      · simp only [hk2, true_and, ↓reduceIte] at hr0 ⊢
        by_cases hk4_3 : (edgeDeg4 F A).card = 3
        · simp [hk4_3] at hr0
        · split_ifs <;> omega
      · simp only [hk2, false_and, ↓reduceIte] at hr0 ⊢
        omega
    rw [Finset.sum_congr rfl hk3_eq_two_ind, ← Finset.mul_sum, ← card_filter_eq_sum_ite,
      hn3_2] at hdouble_k3
    change 2 * D2.card = 3 * 2 at hdouble_k3
    obtain ⟨B1, hB1_D2⟩ := Finset.card_pos.mp (by omega : 0 < D2.card)
    have hD2_er1 : 1 ≤ (D2.erase B1).card := by rw [Finset.card_erase_of_mem hB1_D2]; omega
    obtain ⟨B2, hB2_er1⟩ := Finset.card_pos.mp (by omega : 0 < (D2.erase B1).card)
    have hB1F : B1 ∈ F := (Finset.mem_filter.mp hB1_D2).1
    have hk2_B1 : (B1.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 :=
      (Finset.mem_filter.mp hB1_D2).2.1
    have hk4_B1 : (edgeDeg4 F B1).card = 2 := (Finset.mem_filter.mp hB1_D2).2.2
    have hB2_ne_B1 : B2 ≠ B1 := (Finset.mem_erase.mp hB2_er1).1
    have hB2_D2 : B2 ∈ D2 := (Finset.mem_erase.mp hB2_er1).2
    have hB2F : B2 ∈ F := (Finset.mem_filter.mp hB2_D2).1
    have hk2_B2 : (B2.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 :=
      (Finset.mem_filter.mp hB2_D2).2.1
    have hk4_B2 : (edgeDeg4 F B2).card = 2 := (Finset.mem_filter.mp hB2_D2).2.2
    rcases card_twelve_five_local_excess_identity hF h12 hB1F with ⟨h5_B1, _, _, _, _⟩
    rcases card_twelve_five_local_excess_identity hF h12 hB2F with ⟨h5_B2, _, _, _, _⟩
    change (B1.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card +
      (B1.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card + (edgeDeg4 F B1).card = 5 at h5_B1
    change (B2.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card +
      (B2.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card + (edgeDeg4 F B2).card = 5 at h5_B2
    have hinter_1 : (B1 ∩ B2).card = 1 :=
      card_twelve_five_linear_edge_inter_eq_one hF h12 hB1F
        (Finset.mem_erase.mpr ⟨hB2_ne_B1, hB2F⟩)
        (by change (edgeDeg4 F B1).card = (B1.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card + 1; omega)
    have hV3_B1 : B1.filter (fun v => (F.filter (v ∈ ·)).card = 3) = V3 :=
      Finset.eq_of_subset_of_card_le
        (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨B1, hB1F, (Finset.mem_filter.mp hv).1⟩,
          (Finset.mem_filter.mp hv).2⟩) (by omega)
    have hV3_B2 : B2.filter (fun v => (F.filter (v ∈ ·)).card = 3) = V3 :=
      Finset.eq_of_subset_of_card_le
        (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨B2, hB2F, (Finset.mem_filter.mp hv).1⟩,
          (Finset.mem_filter.mp hv).2⟩) (by omega)
    have hV3_sub : V3 ⊆ B1 ∩ B2 := by
      intro v hv
      have hv1 : v ∈ B1.filter (fun u => (F.filter (u ∈ ·)).card = 3) := hV3_B1.symm ▸ hv
      have hv2 : v ∈ B2.filter (fun u => (F.filter (u ∈ ·)).card = 3) := hV3_B2.symm ▸ hv
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hv1).1, (Finset.mem_filter.mp hv2).1⟩
    have h2_le_1 : 2 ≤ (B1 ∩ B2).card := hn3_2 ▸ Finset.card_le_card hV3_sub
    omega

/-- Streamlined Universal-Indicator-Mantel proof of `6 <= n4 <= 10` at `|V(F)| = 18`
(eliminating `n4 in {11, 12}` directly without requiring `c(x, y) <= 2`). -/
theorem card_twelve_five_v18_n4_bounds {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv18 : (F.biUnion id).card = 18) :
    let V := F.biUnion id
    let n2 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card
    let n3 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card
    let n4 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card
    6 ≤ n4 ∧ n4 ≤ 10 ∧ n2 + 6 = n4 ∧ n3 + 2 * n4 = 24 := by
  intro V n2 n3 n4
  have hvc := card_twelve_five_vertex_count_eq hF h12
  have hmantel := (card_twelve_five_universal_mantel_bound hF h12).2
  dsimp only at hvc
  rw [hv18] at hvc
  have hvc' : 18 = n2 + n3 + n4 ∧ 2 * n2 + 3 * n3 + 4 * n4 = 60 ∧ 2 * 18 + n3 + 2 * n4 = 60 := hvc
  have hlin_edge : ∀ A ∈ F,
      mantelCap (edgeDeg4 F A).card +
        (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 6 else 4) ≤
      4 * (edgeDeg4 F A).card := by
    intro A hA
    rcases card_twelve_five_local_excess_identity hF h12 hA with ⟨h5, _, _, hk2_le1, hk4_ge⟩
    have hk4_eq : (edgeDeg4 F A).card = (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card := rfl
    rw [hk4_eq]
    by_cases hk2 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1
    · simp only [hk2, ↓reduceIte]
      rcases (by omega : (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 2 ∨
          (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 3 ∨
          (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 4) with hk | hk | hk <;>
        rw [hk] <;> simp [mantelCap, mantelG2Lower]
    · simp only [hk2, ↓reduceIte]
      rcases (by omega : (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 1 ∨
          (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 2 ∨
          (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 3 ∨
          (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 4 ∨
          (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 5)
        with hk | hk | hk | hk | hk <;> rw [hk] <;> simp [mantelCap, mantelG2Lower]
  have hsum_lin := Finset.sum_le_sum hlin_edge
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_edgeDeg4_card_eq] at hsum_lin
  have hpen_eq : (∑ A ∈ F, if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 6 else 4) =
      48 + 4 * n2 := by
    have hpt : ∀ A ∈ F,
        (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 6 else 4) =
          4 + 2 * (if (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 then 1 else 0) := by
      intro A _; split_ifs <;> omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, sum_const_nat_eq, h12,
      ← Finset.mul_sum, ← card_filter_eq_sum_ite,
      (card_twelve_five_deg2_edges_card_eq_two_mul hF h12).1]
    dsimp only [n2, V]; omega
  rw [hpen_eq] at hsum_lin
  change n4 * (n4 - 1) ≤ ∑ A ∈ F, mantelCap (edgeDeg4 F A).card at hmantel
  change (∑ A ∈ F, mantelCap (edgeDeg4 F A).card) + (48 + 4 * n2) ≤ 4 * (4 * n4) at hsum_lin
  have hquad : n4 * (n4 - 1) + 24 ≤ 12 * n4 := by omega
  have hn4_le10 : n4 ≤ 10 := by
    by_contra hgt10
    rcases (by omega : n4 = 11 ∨ n4 = 12) with h11 | h12_n4
    · rw [h11] at hquad; omega
    · rw [h12_n4] at hquad; omega
  exact ⟨by omega, hn4_le10, by omega, by omega⟩

/-- Exact Diophantine and `deg4Set`-transversal bounds at `|V(F)| = 19` (`5 <= n4 <= 9`,
eliminating `n4 in {3, 4}` via `card_twelve_five_deg4_ge_five` and `n4 >= 10` via `n2 <= 6`). -/
theorem card_twelve_five_v19_diophantine_bounds {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv19 : (F.biUnion id).card = 19) :
    let V := F.biUnion id
    let n2 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card
    let n3 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card
    let n4 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card
    5 ≤ n4 ∧ n4 ≤ 9 ∧ n2 + 3 = n4 ∧ n3 + 2 * n4 = 22 := by
  intro V n2 n3 n4
  have hvc := card_twelve_five_vertex_count_eq hF h12
  have hd2 := (card_twelve_five_deg2_edges_card_eq_two_mul hF h12).2
  have hn4_ge5 := card_twelve_five_deg4_ge_five hF h12
  dsimp only [V, n2, n3, n4, deg4Set, deg] at hvc hd2 hn4_ge5 ⊢
  rw [hv19] at hvc
  omega

/-- Unified `15 <= |V(F)| <= 21` -> `17 <= |V(F)| <= 19` bridge theorem directly on
`FormalConjectures`'s `Erdos21.IsErdosLovaszFamily 5 F`. -/
theorem card_twelve_five_unified_v15_to_v21_core_bridge {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    let V := F.biUnion id
    let n2 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card
    let n3 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card
    let n4 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card
    17 ≤ V.card ∧ V.card ≤ 19 ∧
      (V.card = 17 → 9 ≤ n4 ∧ n4 ≤ 11 ∧ n2 + 9 = n4 ∧ n3 + 2 * n4 = 26) ∧
      (V.card = 18 → 6 ≤ n4 ∧ n4 ≤ 10 ∧ n2 + 6 = n4 ∧ n3 + 2 * n4 = 24) ∧
      (V.card = 19 → 5 ≤ n4 ∧ n4 ≤ 9 ∧ n2 + 3 = n4 ∧ n3 + 2 * n4 = 22) := by
  intro V n2 n3 n4
  have hst := card_twelve_five_structural_bounds hF h12
  have hvc := card_twelve_five_vertex_count_eq hF h12
  have hne15 := card_twelve_five_v15_impossible hF h12
  have hne16 := card_twelve_five_v16_impossible hF h12
  have hne20 := card_twelve_five_v20_impossible hF h12
  have hne21 := card_twelve_five_v21_impossible hF h12
  dsimp only at hvc
  refine ⟨by dsimp only [V]; omega, by dsimp only [V]; omega, ?_, ?_, ?_⟩
  · intro hv17
    have hb17 := card_twelve_five_v17_n4_bounds hF h12 hv17
    dsimp only [V, n2, n3, n4] at hb17 hvc ⊢
    rw [hv17] at hvc
    omega
  · exact fun hv18 => card_twelve_five_v18_n4_bounds hF h12 hv18
  · exact fun hv19 => card_twelve_five_v19_diophantine_bounds hF h12 hv19

/-! ## Section 3: New Analytic Obstruction Theorems for `(|V| = 18, n4 = 10)` and `(|V| = 19, n4 = 8)` -/

/-- No two edges `E1, E2 in F` with `(edgeDeg4 F E_i).card = 5` can be disjoint on `deg4Set F`
(eliminates all `15/15` Mantel-surviving `V4` matrices at `(|V| = 18, n4 = 10)`). -/
theorem card_twelve_five_disjoint_k4_five_impossible {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) {E1 E2 : Finset ℕ}
    (hE1 : E1 ∈ F) (hE2 : E2 ∈ F)
    (hk1 : (edgeDeg4 F E1).card = 5) (hk2 : (edgeDeg4 F E2).card = 5)
    (hdisj : Disjoint (edgeDeg4 F E1) (edgeDeg4 F E2)) :
    False := by
  have heq1 : edgeDeg4 F E1 = E1 :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ E1) (by rw [hF.1 E1 hE1, hk1])
  have heq2 : edgeDeg4 F E2 = E2 :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ E2) (by rw [hF.1 E2 hE2, hk2])
  rw [heq1, heq2] at hdisj
  obtain ⟨z, hz⟩ := hF.2.1 E1 hE1 E2 hE2
  exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2

/-- Any two distinct degree-4 vertices `x != y` sharing an edge `E1 in F` that contains a degree-2
vertex `u0` co-occur in at most `2` edges of `F`. -/
theorem erdosLovasz_five_cooccur_le_two_of_shared_deg2_edge {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) {E1 : Finset ℕ} {u0 x y : ℕ}
    (hE1 : E1 ∈ F) (hu0E1 : u0 ∈ E1) (hdeg_u0 : deg F u0 = 2)
    (hxE1 : x ∈ edgeDeg4 F E1) (hyE1 : y ∈ edgeDeg4 F E1) (hxy : x ≠ y) :
    (F.filter (fun E => x ∈ E ∧ y ∈ E)).card ≤ 2 := by
  have hxA : x ∈ E1 := (Finset.mem_filter.mp hxE1).1
  have hx4 : (F.filter (x ∈ ·)).card = 4 := (Finset.mem_filter.mp hxE1).2
  have hyA : y ∈ E1 := (Finset.mem_filter.mp hyE1).1
  have hy4 : (F.filter (y ∈ ·)).card = 4 := (Finset.mem_filter.mp hyE1).2
  have hposB0 : 0 < ((F.filter (u0 ∈ ·)).erase E1).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hE1, hu0E1⟩)]
    change 0 < deg F u0 - 1; omega
  obtain ⟨B0, hB0_er⟩ := Finset.card_pos.mp hposB0
  have hB0_ne : B0 ≠ E1 := (Finset.mem_erase.mp hB0_er).1
  have hB0F : B0 ∈ F := (Finset.mem_filter.mp (Finset.mem_erase.mp hB0_er).2).1
  have hu0B0 : u0 ∈ B0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hB0_er).2).2
  have hds := erdosLovasz_five_deg2_dual_star_singleton_fibers hF hE1
    (Finset.mem_erase.mpr ⟨hB0_ne, hB0F⟩) hu0E1 hu0B0 hdeg_u0
  dsimp only at hds
  have hx_ne_u0 : x ≠ u0 := fun h => by subst h; change deg F x = 4 at hx4; omega
  have hy_ne_u0 : y ≠ u0 := fun h => by subst h; change deg F y = 4 at hy4; omega
  have hxW : x ∈ E1.erase u0 := Finset.mem_erase.mpr ⟨hx_ne_u0, hxA⟩
  have hyW : y ∈ E1.erase u0 := Finset.mem_erase.mpr ⟨hy_ne_u0, hyA⟩
  have hfib_ge2 := hds.2.2.2 x hxW
  let F_sing := ((F.erase E1).erase B0).filter (fun C => C ∩ E1.erase u0 = {x})
  let S_co := (F.filter (fun E => x ∈ E ∧ y ∈ E)).erase E1
  have hdisj_sc : Disjoint F_sing S_co := by
    rw [Finset.disjoint_left]
    intro C hCs hCc
    have hCW : C ∩ E1.erase u0 = {x} := (Finset.mem_filter.mp hCs).2
    have hyC : y ∈ C := ((Finset.mem_filter.mp (Finset.mem_erase.mp hCc).2).2).2
    have hy_in : y ∈ C ∩ E1.erase u0 := Finset.mem_inter.mpr ⟨hyC, hyW⟩
    rw [hCW, Finset.mem_singleton] at hy_in
    exact hxy hy_in.symm
  have hsub_fx : F_sing ∪ S_co ⊆ (F.filter (x ∈ ·)).erase E1 := by
    refine Finset.union_subset ?_ ?_
    · intro C hCs
      have hCer : C ∈ (F.erase E1).erase B0 := (Finset.mem_filter.mp hCs).1
      have hCW : C ∩ E1.erase u0 = {x} := (Finset.mem_filter.mp hCs).2
      have hx_in : x ∈ C ∩ E1.erase u0 := by rw [hCW]; exact Finset.mem_singleton_self x
      have hCerE1 : C ∈ F.erase E1 := Finset.mem_of_mem_erase hCer
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hCerE1).1,
        Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hCerE1).2, (Finset.mem_inter.mp hx_in).1⟩⟩
    · intro C hCc
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hCc).1,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_erase.mp hCc).2).1,
          (Finset.mem_filter.mp (Finset.mem_erase.mp hCc).2).2.1⟩⟩
  have hcard_u := Finset.card_union_of_disjoint hdisj_sc
  have hle_fx := Finset.card_le_card hsub_fx
  have hfx_er : ((F.filter (x ∈ ·)).erase E1).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hE1, hxA⟩), hx4]
  have hSco_er : S_co.card = (F.filter (fun E => x ∈ E ∧ y ∈ E)).card - 1 :=
    Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hE1, hxA, hyA⟩)
  change 2 ≤ F_sing.card at hfib_ge2
  omega

/-- At `|V(F)| = 19, n4 = 8` (`n2 = 5`, `10` dual-star edges and only `2` `V2`-free edges),
every distinct pair `x, y in deg4Set F` satisfies `1 <= c(x, y) <= 2`. -/
theorem card_twelve_five_v19_n4_eight_cooccur_le_two {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv19 : (F.biUnion id).card = 19) (hn4 : (deg4Set F).card = 8)
    {x y : ℕ} (hx : x ∈ deg4Set F) (hy : y ∈ deg4Set F) (hxy : x ≠ y) :
    1 ≤ (F.filter (fun E => x ∈ E ∧ y ∈ E)).card ∧
      (F.filter (fun E => x ∈ E ∧ y ∈ E)).card ≤ 2 := by
  have hx4 : deg F x = 4 := (Finset.mem_filter.mp hx).2
  have hy4 : deg F y = 4 := (Finset.mem_filter.mp hy).2
  obtain ⟨A0, hA0F, hxA0, hyA0⟩ := deg_four_pair_cooccur hF h12 hx4 hy4
  refine ⟨Finset.card_pos.mpr ⟨A0, Finset.mem_filter.mpr ⟨hA0F, hxA0, hyA0⟩⟩, ?_⟩
  by_contra hgt2
  have hb19 := card_twelve_five_v19_diophantine_bounds hF h12 hv19
  have hd2 := (card_twelve_five_deg2_edges_card_eq_two_mul hF h12).2
  dsimp only at hb19 hd2
  let F_d2_0 := F.filter (fun A => (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 0)
  have hF0_eq2 : F_d2_0.card = 2 := by
    change ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 8 at hn4
    dsimp only [F_d2_0]; omega
  let S := F.filter (fun E => x ∈ E ∧ y ∈ E)
  have hex_d2 : ∃ E1 ∈ S, ∃ u0 ∈ E1, deg F u0 = 2 := by
    by_contra hno
    push Not at hno
    have hsub0 : S ⊆ F_d2_0 := by
      intro E hES
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hES).1, Finset.card_eq_zero.mpr
        (Finset.eq_empty_iff_forall_notMem.mpr fun u hu => ?_)⟩
      exact hno E hES u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2
    have hle := Finset.card_le_card hsub0
    dsimp only [S] at hle; omega
  obtain ⟨E1, hE1S, u0, hu0E1, hdeg_u0⟩ := hex_d2
  have hE1F : E1 ∈ F := (Finset.mem_filter.mp hE1S).1
  have hxE1 : x ∈ edgeDeg4 F E1 := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hE1S).2.1, hx4⟩
  have hyE1 : y ∈ edgeDeg4 F E1 := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hE1S).2.2, hy4⟩
  have hle2 := erdosLovasz_five_cooccur_le_two_of_shared_deg2_edge hF hE1F hu0E1 hdeg_u0 hxE1 hyE1 hxy
  omega

/-- Computer-free elimination on `IsErdosLovaszFamily 5 F` of the disjoint `(4, 4)` free-edge
regime at `(|V| = 19, n4 = 8)` (which covers `100%` — all `6/6` canonical `V4` orbits / `198/198`
valid `V4` cliques — of `(|V| = 19, n4 = 8)`). -/
theorem card_twelve_five_v19_n4_eight_disjoint_free_four_impossible {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv19 : (F.biUnion id).card = 19) (hn4 : (deg4Set F).card = 8)
    {E10 E11 : Finset ℕ} (hE10 : E10 ∈ F) (hE11 : E11 ∈ F) (hne1011 : E10 ≠ E11)
    (hk2_10 : (E10.filter (fun v => deg F v = 2)).card = 0)
    (hk2_11 : (E11.filter (fun v => deg F v = 2)).card = 0)
    (hk4_10 : (edgeDeg4 F E10).card = 4)
    (hk4_11 : (edgeDeg4 F E11).card = 4)
    (hdisj4 : Disjoint (edgeDeg4 F E10) (edgeDeg4 F E11))
    (hdual_k4 : ∀ B ∈ (F.erase E10).erase E11,
      (edgeDeg4 F B).card = 2 ∨ (edgeDeg4 F B).card = 4) :
    False := by
  -- 1. edgeDeg4 E10 union edgeDeg4 E11 = deg4Set F (4 + 4 = 8)
  have hsub10 : edgeDeg4 F E10 ⊆ deg4Set F := fun v hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨E10, hE10, (Finset.mem_filter.mp hv).1⟩,
      (Finset.mem_filter.mp hv).2⟩
  have hsub11 : edgeDeg4 F E11 ⊆ deg4Set F := fun v hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨E11, hE11, (Finset.mem_filter.mp hv).1⟩,
      (Finset.mem_filter.mp hv).2⟩
  have hunion_eq : edgeDeg4 F E10 ∪ edgeDeg4 F E11 = deg4Set F :=
    Finset.eq_of_subset_of_card_le (Finset.union_subset hsub10 hsub11)
      (by rw [Finset.card_union_of_disjoint hdisj4, hk4_10, hk4_11, hn4])
  -- 2. E10 and E11 intersect in a degree-3 vertex w0
  obtain ⟨w0, hw0⟩ := hF.2.1 E10 hE10 E11 hE11
  have hw0_10 : w0 ∈ E10 := (Finset.mem_inter.mp hw0).1
  have hw0_11 : w0 ∈ E11 := (Finset.mem_inter.mp hw0).2
  have hw0_bounds := (card_twelve_five_structural_bounds hF h12).1 w0
    (Finset.mem_biUnion.mpr ⟨E10, hE10, hw0_10⟩)
  have hw0_ne2 : deg F w0 ≠ 2 := fun h2 => by
    have hpos : 0 < (E10.filter (fun v => deg F v = 2)).card :=
      Finset.card_pos.mpr ⟨w0, Finset.mem_filter.mpr ⟨hw0_10, h2⟩⟩
    omega
  have hw0_ne4 : deg F w0 ≠ 4 := fun h4 =>
    Finset.disjoint_left.mp hdisj4
      (Finset.mem_filter.mpr ⟨hw0_10, h4⟩) (Finset.mem_filter.mpr ⟨hw0_11, h4⟩)
  have hw0_deg3 : (F.filter (w0 ∈ ·)).card = 3 := by
    change 2 ≤ deg F w0 ∧ deg F w0 ≤ 4 at hw0_bounds
    change deg F w0 = 3
    omega
  -- 3. Pick the third edge Bstar of w0 in (F.erase E10).erase E11
  have hw0_in10 : E10 ∈ F.filter (w0 ∈ ·) := Finset.mem_filter.mpr ⟨hE10, hw0_10⟩
  have hw0_in11 : E11 ∈ (F.filter (w0 ∈ ·)).erase E10 :=
    Finset.mem_erase.mpr ⟨hne1011.symm, Finset.mem_filter.mpr ⟨hE11, hw0_11⟩⟩
  have hpos_B : 0 < (((F.filter (w0 ∈ ·)).erase E10).erase E11).card := by
    rw [Finset.card_erase_of_mem hw0_in11, Finset.card_erase_of_mem hw0_in10, hw0_deg3]
    omega
  obtain ⟨Bstar, hBstar_mem⟩ := Finset.card_pos.mp hpos_B
  have hBstar_ne11 : Bstar ≠ E11 := (Finset.mem_erase.mp hBstar_mem).1
  have hBstar_er10 : Bstar ∈ (F.filter (w0 ∈ ·)).erase E10 := (Finset.mem_erase.mp hBstar_mem).2
  have hBstar_ne10 : Bstar ≠ E10 := (Finset.mem_erase.mp hBstar_er10).1
  have hBstarF : Bstar ∈ F := (Finset.mem_filter.mp (Finset.mem_erase.mp hBstar_er10).2).1
  have hw0_Bstar : w0 ∈ Bstar := (Finset.mem_filter.mp (Finset.mem_erase.mp hBstar_er10).2).2
  have hBstar_rest : Bstar ∈ (F.erase E10).erase E11 :=
    Finset.mem_erase.mpr ⟨hBstar_ne11, Finset.mem_erase.mpr ⟨hBstar_ne10, hBstarF⟩⟩
  -- 4. Bstar has k2(Bstar) = 1 because F_d2_0 = {E10, E11}
  have hb19 := card_twelve_five_v19_diophantine_bounds hF h12 hv19
  have hd2 := (card_twelve_five_deg2_edges_card_eq_two_mul hF h12).2
  dsimp only at hb19 hd2
  let F_d2_0 := F.filter (fun A => (A.filter (fun v => deg F v = 2)).card = 0)
  have hF0_card2 : F_d2_0.card = 2 := by
    change ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 8 at hn4
    dsimp only [F_d2_0, deg] at *; omega
  have hpair_sub0 : ({E10, E11} : Finset (Finset ℕ)) ⊆ F_d2_0 := by
    intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hE10, hk2_10⟩
    · exact Finset.mem_filter.mpr ⟨hE11, hk2_11⟩
  have hF0_eq : ({E10, E11} : Finset (Finset ℕ)) = F_d2_0 :=
    Finset.eq_of_subset_of_card_le hpair_sub0 (by rw [Finset.card_pair hne1011, hF0_card2])
  have hk2_Bstar : (Bstar.filter (fun v => deg F v = 2)).card = 1 := by
    have hk2_le1 := (card_twelve_five_local_excess_identity hF h12 hBstarF).2.2.2.1
    change (Bstar.filter (fun v => deg F v = 2)).card ≤ 1 at hk2_le1
    by_contra hne1
    have hk0 : (Bstar.filter (fun v => deg F v = 2)).card = 0 := by omega
    have hBin0 : Bstar ∈ ({E10, E11} : Finset (Finset ℕ)) :=
      hF0_eq.symm ▸ Finset.mem_filter.mpr ⟨hBstarF, hk0⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hBin0
    rcases hBin0 with rfl | rfl
    · exact hBstar_ne10 rfl
    · exact hBstar_ne11 rfl
  -- 5. Both k4(Bstar) = 4 and k4(Bstar) = 2 yield an immediate contradiction
  rcases hdual_k4 Bstar hBstar_rest with hk4_2 | hk4_4
  · -- Linear edge case k4(Bstar) = 2: |Bstar cap E10| = 1 and |Bstar cap E11| = 1
    have hlin10 : (Bstar ∩ E10).card = 1 :=
      card_twelve_five_linear_edge_inter_eq_one hF h12 hBstarF
        (Finset.mem_erase.mpr ⟨hBstar_ne10.symm, hE10⟩) (by omega)
    have hlin11 : (Bstar ∩ E11).card = 1 :=
      card_twelve_five_linear_edge_inter_eq_one hF h12 hBstarF
        (Finset.mem_erase.mpr ⟨hBstar_ne11.symm, hE11⟩) (by omega)
    obtain ⟨x, hxB⟩ := Finset.card_pos.mp (by omega : 0 < (edgeDeg4 F Bstar).card)
    have hxBstar : x ∈ Bstar := (Finset.mem_filter.mp hxB).1
    have hx4 : deg F x = 4 := (Finset.mem_filter.mp hxB).2
    have hx_ne_w0 : x ≠ w0 := fun h => by subst h; change (F.filter (x ∈ ·)).card = 3 at hw0_deg3; omega
    have hxV4 : x ∈ edgeDeg4 F E10 ∪ edgeDeg4 F E11 := by
      rw [hunion_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨Bstar, hBstarF, hxBstar⟩, hx4⟩
    rcases Finset.mem_union.mp hxV4 with hx10 | hx11
    · have hsub2 : ({w0, x} : Finset ℕ) ⊆ Bstar ∩ E10 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hw0_Bstar, hw0_10⟩
        · exact Finset.mem_inter.mpr ⟨hxBstar, (Finset.mem_filter.mp hx10).1⟩
      have hc2 := (Finset.card_pair hx_ne_w0.symm) ▸ Finset.card_le_card hsub2
      omega
    · have hsub2 : ({w0, x} : Finset ℕ) ⊆ Bstar ∩ E11 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hw0_Bstar, hw0_11⟩
        · exact Finset.mem_inter.mpr ⟨hxBstar, (Finset.mem_filter.mp hx11).1⟩
      have hc2 := (Finset.card_pair hx_ne_w0.symm) ▸ Finset.card_le_card hsub2
      omega
  · -- Zero-V3 case k4(Bstar) = 4: k2 + k3 + k4 = 5 forces k3(Bstar) = 0, contradicting w0 in Bstar
    rcases card_twelve_five_local_excess_identity hF h12 hBstarF with ⟨h5_B, _, _, _, _⟩
    change (Bstar.filter (fun v => deg F v = 2)).card +
      (Bstar.filter (fun v => deg F v = 3)).card + (edgeDeg4 F Bstar).card = 5 at h5_B
    have hk3_pos : 1 ≤ (Bstar.filter (fun v => deg F v = 3)).card :=
      Finset.card_pos.mpr ⟨w0, Finset.mem_filter.mpr ⟨hw0_Bstar, hw0_deg3⟩⟩
    omega

/-! ## Section 4: Kernel-`rfl` Finite Orbit & Diophantine Certificates (Zero Axioms) -/

def popcBounded : ℕ → ℕ → ℕ
  | 0, _ => 0
  | b + 1, x => (x % 2) + popcBounded b (x / 2)

def getCol : List ℕ → ℕ → ℕ
  | [], _ => 0
  | h :: _, 0 => h
  | _ :: t, i + 1 => getCol t i

def rowDegInCols (cols : List ℕ) (r : ℕ) : ℕ :=
  (List.range 12).foldl (fun acc e => acc + ((getCol cols e >>> r) &&& 1)) 0

def rowCooccurInCols (cols : List ℕ) (r1 r2 : ℕ) : ℕ :=
  (List.range 12).foldl
    (fun acc e => acc + (((getCol cols e >>> r1) &&& 1) * ((getCol cols e >>> r2) &&& 1))) 0

/-- Well-formedness and disjoint-`(4, 4)`-free-edge predicate on a `12`-column `8`-bit `V4` orbit
for `(|V| = 19, n4 = 8)`. -/
def checkV19N4EightOrbit (cols : List ℕ) : Bool :=
  (cols.length == 12) &&
  (List.range 8).all (fun r => rowDegInCols cols r == 4) &&
  (List.range 5).all (fun i => (getCol cols (2 * i) &&& getCol cols (2 * i + 1)) == 0) &&
  (List.range 8).all (fun r1 =>
    (List.range 8).all (fun r2 =>
      (r1 == r2) ||
      (let c := rowCooccurInCols cols r1 r2; Nat.ble 1 c && Nat.ble c 2))) &&
  (List.range 10).all (fun e =>
    let k := popcBounded 8 (getCol cols e); (k == 2) || (k == 4)) &&
  (popcBounded 8 (getCol cols 10) == 4) &&
  (popcBounded 8 (getCol cols 11) == 4) &&
  ((getCol cols 10 &&& getCol cols 11) == 0)

/-- The `6` canonical `S_8 x (B_2^5 x S_2)` `V4`-orbits representing all `198` valid `V4` cliques
at `(|V| = 19, n2 = 5, n3 = 6, n4 = 8)`. -/
def canonicalV19N4EightOrbits : List (List ℕ) := [
  [240, 15, 136, 68, 34, 17, 33, 18, 132, 72, 195, 60],
  [240, 15, 136, 68, 34, 17, 65, 130, 20, 40, 165, 90],
  [240, 15, 136, 68, 34, 65, 17, 130, 20, 40, 165, 90],
  [240, 15, 136, 68, 34, 17, 33, 132, 18, 72, 195, 60],
  [240, 15, 136, 68, 34, 17, 129, 36, 66, 24, 105, 150],
  [240, 15, 136, 68, 34, 129, 17, 36, 66, 24, 105, 150]
]

/-- Kernel-`rfl` certificate verifying that all `6` canonical `V4` orbits of `(|V| = 19, n4 = 8)`
are well-formed and fall into the disjoint `(4, 4)` free-edge regime refuted computer-free by
`card_twelve_five_v19_n4_eight_disjoint_free_four_impossible`. -/
theorem v19_n4_eight_all_6_canonical_v4_orbits_certified :
    canonicalV19N4EightOrbits.length = 6 ∧
    canonicalV19N4EightOrbits.all checkV19N4EightOrbit = true :=
  ⟨rfl, rfl⟩

/-- Well-formedness and complementary `(5, 5)` disjoint-free-edge predicate on a `12`-column
`10`-bit Mantel-surviving `V4` matrix at `(|V| = 18, n4 = 10)`. -/
def checkV18N4TenMantelMatrix (cols : List ℕ) : Bool :=
  (cols.length == 12) &&
  (List.range 10).all (fun r => rowDegInCols cols r == 4) &&
  (List.range 4).all (fun i => (getCol cols (2 * i) &&& getCol cols (2 * i + 1)) == 0) &&
  (popcBounded 10 (getCol cols 8) == 5) &&
  (popcBounded 10 (getCol cols 9) == 5) &&
  ((getCol cols 8 &&& getCol cols 9) == 0)

/-- Complete list of all `15` Mantel-surviving `V4` matrices from exhaustive DFS (`6,021,823` nodes)
at `(|V| = 18, n2 = 4, n3 = 4, n4 = 10)`. -/
def mantelPassedV18N4TenMatrices : List (List ℕ) := [
  [15, 48, 65, 130, 401, 516, 594, 264, 803, 220, 356, 680],
  [15, 48, 209, 258, 513, 356, 674, 72, 425, 598, 132, 792],
  [15, 48, 209, 258, 513, 68, 610, 136, 361, 662, 420, 792],
  [15, 48, 65, 402, 673, 260, 514, 360, 793, 230, 596, 136],
  [15, 48, 65, 402, 673, 260, 514, 136, 793, 230, 596, 360],
  [15, 48, 209, 258, 513, 68, 788, 136, 421, 602, 674, 360],
  [15, 48, 209, 258, 513, 356, 132, 792, 425, 598, 674, 72],
  [15, 48, 209, 258, 513, 356, 132, 72, 425, 598, 674, 792],
  [15, 48, 65, 402, 673, 260, 596, 136, 793, 230, 514, 360],
  [15, 48, 65, 130, 401, 516, 228, 264, 681, 342, 802, 600],
  [3, 12, 53, 192, 329, 528, 582, 288, 901, 122, 402, 680],
  [3, 60, 197, 264, 785, 96, 418, 516, 681, 342, 586, 144],
  [3, 60, 197, 264, 785, 96, 586, 144, 681, 342, 418, 516],
  [3, 12, 53, 192, 329, 528, 154, 288, 681, 342, 610, 900],
  [3, 60, 197, 264, 785, 96, 516, 144, 681, 342, 586, 418]
]

/-- Kernel-`rfl` certificate verifying that all `15` Mantel-surviving `V4` matrices at
`(|V| = 18, n4 = 10)` have complementary disjoint `k4 = 5` free columns `(col 8, col 9)`,
refuted computer-free by `card_twelve_five_disjoint_k4_five_impossible`. -/
theorem v18_n4_ten_all_15_mantel_v4_matrices_certified :
    mantelPassedV18N4TenMatrices.length = 15 ∧
    mantelPassedV18N4TenMatrices.all checkV18N4TenMantelMatrix = true :=
  ⟨rfl, rfl⟩

/-- Enumeration of Diophantine degree profiles `(V, n2, n3, n4)` across `15 <= V <= 21` satisfying
`n2 + n3 + n4 = V`, `2*n2 + 3*n3 + 4*n4 = 60`, `132 <= 2*n2 + 6*n3 + 12*n4`, and `n2 <= 6`. -/
def concatMapList {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | h :: t => f h ++ concatMapList f t

def diophantineProfilesForV (v : ℕ) : List (ℕ × ℕ × ℕ) :=
  concatMapList (fun n2 =>
    (List.range 17).filterMap fun n3 =>
      let n4 := v - n2 - n3
      if (n2 + n3 + n4 == v) &&
         (2 * n2 + 3 * n3 + 4 * n4 == 60) &&
         Nat.ble 132 (2 * n2 + 6 * n3 + 12 * n4) &&
         Nat.ble n2 6 then
        some (n2, n3, n4)
      else none) (List.range 7)

/-- Kernel-`rfl` verification of the exact Diophantine profile census for `|V| = 18` (`7` profiles,
`6 <= n4 <= 12`) and `|V| = 19` (`6` positive-excess profiles `4 <= n4 <= 9` plus `1` zero-excess
profile `(0, 16, 3)`). -/
theorem v18_v19_diophantine_profile_census :
    diophantineProfilesForV 18 =
      [(0, 12, 6), (1, 10, 7), (2, 8, 8), (3, 6, 9), (4, 4, 10), (5, 2, 11), (6, 0, 12)] ∧
    (diophantineProfilesForV 19).filter (fun p => Nat.ble 4 p.2.2) =
      [(1, 14, 4), (2, 12, 5), (3, 10, 6), (4, 8, 7), (5, 6, 8), (6, 4, 9)] ∧
    ((diophantineProfilesForV 18).filter (fun p => Nat.ble p.2.2 10)).length = 5 ∧
    ((diophantineProfilesForV 19).filter (fun p => Nat.ble 5 p.2.2 && Nat.ble p.2.2 9)).length = 5 :=
  ⟨rfl, ⟨rfl, ⟨rfl, rfl⟩⟩⟩

#print axioms card_twelve_five_deg4_ge_five
#print axioms card_twelve_five_universal_mantel_bound
#print axioms card_twelve_five_v21_impossible
#print axioms card_twelve_five_v20_impossible
#print axioms card_twelve_five_v15_impossible
#print axioms card_twelve_five_v16_impossible
#print axioms card_twelve_five_v17_n4_bounds
#print axioms card_twelve_five_v18_n4_bounds
#print axioms card_twelve_five_v19_diophantine_bounds
#print axioms card_twelve_five_unified_v15_to_v21_core_bridge
#print axioms card_twelve_five_disjoint_k4_five_impossible
#print axioms card_twelve_five_v19_n4_eight_cooccur_le_two
#print axioms card_twelve_five_v19_n4_eight_disjoint_free_four_impossible
#print axioms v19_n4_eight_all_6_canonical_v4_orbits_certified
#print axioms v18_n4_ten_all_15_mantel_v4_matrices_certified
#print axioms v18_v19_diophantine_profile_census

end Erdos21
