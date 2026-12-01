/-
SPDX-FileCopyrightText: 2026 AlpLab Research
SPDX-License-Identifier: Apache-2.0
KONU-4-ONCU-ARGE-VITRIN & IS-GUNDEM-02: FormalConjectures/ErdosProblems/21.lean
Zero-search analytic elimination of |V(F)| = 20 (replacing Barat & Wanless 39-day nauty
enumeration) and |V(F)| = 19, n_4 >= 10 via edge-wise degree-4 domination k_A <= e_A + 2.
Currency hygiene: 0.0000 USD (zero ASCII-36 symbols).
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Tauto

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace Erdos21

def IsErdosLovaszFamily (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A.card = n) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧
    ∀ S : Finset ℕ, S.card ≤ n - 1 → ∃ A ∈ F, Disjoint S A

private def deg (F : Finset (Finset ℕ)) (v : ℕ) : ℕ :=
  (F.filter (v ∈ ·)).card

private def avoid (F : Finset (Finset ℕ)) (v : ℕ) : Finset (Finset ℕ) :=
  F.filter (v ∉ ·)

private def HitsAll (S : Finset ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, (S ∩ A).Nonempty

private lemma sum_const_nat_eq {α : Type*} (s : Finset α) (c : ℕ) :
    ∑ _x ∈ s, c = s.card * c := by
  rw [Finset.sum_const]
  rfl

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
    refine ⟨∅, le_rfl, ?_⟩
    intro A hA
    simp [hG] at hA
  | succ k ih =>
    intro G hInt hNE hle
    by_cases hG0 : G = ∅
    · refine ⟨∅, Nat.zero_le _, ?_⟩
      intro A hA
      simp [hG0] at hA
    · obtain ⟨A, hA⟩ := Finset.ne_empty_iff_nonempty.mp hG0
      by_cases hG1 : (G.erase A) = ∅
      · obtain ⟨x, hxA⟩ := hNE A hA
        refine ⟨{x}, by simp, ?_⟩
        intro E hE
        by_cases hEA : E = A
        · subst hEA
          exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self x, hxA⟩⟩
        · exfalso
          have hmem : E ∈ G.erase A := Finset.mem_erase.mpr ⟨hEA, hE⟩
          simp [hG1] at hmem
      · obtain ⟨B, hB'⟩ := Finset.ne_empty_iff_nonempty.mp hG1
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
        refine ⟨insert x C, (Finset.card_insert_le x C).trans (by omega), ?_⟩
        intro E hE
        by_cases hEA : E = A
        · subst hEA
          exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_self x C, hxA⟩⟩
        · by_cases hEB : E = B
          · subst hEB
            exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_self x C, hxB⟩⟩
          · have hEG' : E ∈ G' := Finset.mem_erase.mpr ⟨hEB, Finset.mem_erase.mpr ⟨hEA, hE⟩⟩
            obtain ⟨y, hy⟩ := hChit E hEG'
            exact ⟨y, Finset.mem_inter.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp hy).2⟩⟩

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
      tauto
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA, hvA⟩)]
    rfl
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
  have hle : ∑ _B ∈ F.erase A, 1 ≤ ∑ B ∈ F.erase A, (A ∩ B).card :=
    Finset.sum_le_sum fun B hB =>
      Finset.card_pos.mpr (hInt A hA B (Finset.mem_of_mem_erase hB))
  rw [sum_const_nat_eq, mul_one, Finset.card_erase_of_mem hA] at hle
  exact hle

private lemma exists_three_cover_of_five_le_seven {G : Finset (Finset ℕ)}
    (hCard : ∀ A ∈ G, A.card = 5)
    (hInt : ∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty)
    (hG : G.card ≤ 7) :
    ∃ C : Finset ℕ, C.card ≤ 3 ∧ HitsAll C G := by
  have hNE : ∀ A ∈ G, A.Nonempty := fun A hA => Finset.card_pos.mp (by rw [hCard A hA]; omega)
  by_cases hle6 : G.card ≤ 6
  · exact exists_cover_of_intersecting 3 G hInt hNE (by omega)
  · obtain ⟨E₀, hE₀⟩ := Finset.card_pos.mp (by omega : 0 < G.card)
    have hsum6 : 6 ≤ ∑ v ∈ E₀, (deg G v - 1) := by
      have h := sum_deg_sub_one_ge hInt hE₀
      omega
    have hex : ∃ v ∈ E₀, 3 ≤ deg G v := by
      by_contra hno
      have hle1 : ∀ v ∈ E₀, deg G v - 1 ≤ 1 := by
        intro v hv
        have : ¬ 3 ≤ deg G v := fun h3 => hno ⟨v, hv, h3⟩
        omega
      have hle5 : ∑ v ∈ E₀, (deg G v - 1) ≤ ∑ _v ∈ E₀, 1 := Finset.sum_le_sum hle1
      rw [sum_const_nat_eq, hCard E₀ hE₀] at hle5
      omega
    obtain ⟨v, _, hv3⟩ := hex
    have hav4 : (avoid G v).card ≤ 4 := by
      have := deg_add_avoid_card G v
      omega
    obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 2 (avoid G v)
      (fun A hA B hB => hInt A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
      (fun A hA => hNE A (Finset.mem_filter.mp hA).1)
      (by omega)
    exact ⟨insert v C, (Finset.card_insert_le v C).trans (by omega), hitsAll_insert_of_avoid hChit⟩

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
  have h1 : ∑ v ∈ F.biUnion id, deg F v =
      ∑ v ∈ F.biUnion id, ∑ A ∈ F, if v ∈ A then 1 else 0 :=
    Finset.sum_congr rfl fun v _ => card_filter_eq_sum_ite F (v ∈ ·)
  rw [h1, Finset.sum_comm]
  have h2 : ∀ A ∈ F, (∑ v ∈ F.biUnion id, if v ∈ A then 1 else 0) = n := by
    intro A hA
    rw [← card_filter_eq_sum_ite]
    have hfilt : (F.biUnion id).filter (· ∈ A) = A := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq, and_iff_right_iff_imp]
      exact fun hxA => ⟨A, hA, hxA⟩
    rw [hfilt, hU A hA]
  rw [Finset.sum_congr rfl h2, sum_const_nat_eq, mul_comm]

private lemma sum_deg_mul_sub_one_eq_sum_edge_sum (F : Finset (Finset ℕ)) :
    ∑ A ∈ F, ∑ v ∈ A, (deg F v - 1) = ∑ v ∈ F.biUnion id, deg F v * (deg F v - 1) := by
  have hAeq : ∀ A ∈ F,
      ∑ v ∈ A, (deg F v - 1) =
        ∑ v ∈ F.biUnion id, if v ∈ A then deg F v - 1 else 0 := by
    intro A hA
    rw [← Finset.sum_filter]
    have hfilt : (F.biUnion id).filter (· ∈ A) = A := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq, and_iff_right_iff_imp]
      exact fun hxA => ⟨A, hA, hxA⟩
    rw [hfilt]
  rw [Finset.sum_congr rfl hAeq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_filter, sum_const_nat_eq]
  rfl

private lemma deg_bounds_of_card_twelve_five {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    ∀ v ∈ F.biUnion id, 2 ≤ deg F v ∧ deg F v ≤ 4 := by
  intro v hv
  refine ⟨two_le_deg_of_isErdosLovaszFamily (by omega) hF hv, ?_⟩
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

theorem card_twelve_five_pair_deg_four_codeg_pos {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    {u w : ℕ} (_hne : u ≠ w)
    (hu : (F.filter (u ∈ ·)).card = 4) (hw : (F.filter (w ∈ ·)).card = 4) :
    ∃ A ∈ F, u ∈ A ∧ w ∈ A := by
  by_contra hno
  let Fu := F.filter (u ∈ ·)
  let Fw := F.filter (w ∈ ·)
  have hdisj : Disjoint Fu Fw := by
    rw [Finset.disjoint_left]
    intro A hAu hAw
    exact hno ⟨A, (Finset.mem_filter.mp hAu).1, (Finset.mem_filter.mp hAu).2, (Finset.mem_filter.mp hAw).2⟩
  have hunion_sub : Fu ∪ Fw ⊆ F :=
    Finset.union_subset (Finset.filter_subset _ F) (Finset.filter_subset _ F)
  have hunion_card : (Fu ∪ Fw).card = 8 := by
    rw [Finset.card_union_of_disjoint hdisj, hu, hw]
  let R := F \ (Fu ∪ Fw)
  have hR_card : R.card = 4 := by
    dsimp only [R]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hunion_sub, h12, hunion_card]
  have hNE : ∀ E ∈ F, E.Nonempty := fun E hE => Finset.card_pos.mp (by rw [hF.1 E hE]; omega)
  obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 2 R
    (fun X hX Y hY => hF.2.1 X (Finset.sdiff_subset hX) Y (Finset.sdiff_subset hY))
    (fun X hX => hNE X (Finset.sdiff_subset hX))
    (by omega)
  let S := insert u (insert w C)
  have hScard : S.card ≤ 4 := by
    dsimp only [S]
    have h1 := Finset.card_insert_le u (insert w C)
    have h2 := Finset.card_insert_le w C
    omega
  have hSHit : HitsAll S F := by
    intro E hEF
    by_cases huE : u ∈ E
    · exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_insert_self u _, huE⟩⟩
    · by_cases hwE : w ∈ E
      · exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self w C), hwE⟩⟩
      · have hER : E ∈ R := by
          refine Finset.mem_sdiff.mpr ⟨hEF, ?_⟩
          intro hU
          rcases Finset.mem_union.mp hU with hEu | hEw
          · exact huE (Finset.mem_filter.mp hEu).2
          · exact hwE (Finset.mem_filter.mp hEw).2
        obtain ⟨y, hy⟩ := hChit E hER
        exact ⟨y, Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1),
            (Finset.mem_inter.mp hy).2⟩⟩
  exact not_hitsAll_of_isErdosLovaszFamily hF (by omega) hSHit

private lemma card_twelve_five_triple_deg_four_excess_pos {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    {A : Finset ℕ} (hA : A ∈ F)
    (hk3 : 3 ≤ (A.filter (fun v => deg F v = 4)).card) :
    12 ≤ ∑ v ∈ A, (deg F v - 1) := by
  by_contra hlt12
  have hge11 : 11 ≤ ∑ v ∈ A, (deg F v - 1) := by
    have h := sum_deg_sub_one_ge hF.2.1 hA
    omega
  have heq11 : ∑ B ∈ F.erase A, (A ∩ B).card = 11 := by
    rw [← sum_deg_sub_one_eq_sum_inter_card hA]
    omega
  have hlinA : ∀ B ∈ F.erase A, (A ∩ B).card = 1 := by
    intro B hBerase
    have hge1 : 1 ≤ (A ∩ B).card :=
      Finset.card_pos.mpr (hF.2.1 A hA B (Finset.mem_of_mem_erase hBerase))
    by_contra hne1
    have hlt1 : 1 < (A ∩ B).card := by omega
    have hstrict : ∑ _E ∈ F.erase A, 1 < ∑ E ∈ F.erase A, (A ∩ E).card :=
      Finset.sum_lt_sum
        (fun E hE => Finset.card_pos.mpr (hF.2.1 A hA E (Finset.mem_of_mem_erase hE)))
        ⟨B, hBerase, hlt1⟩
    rw [sum_const_nat_eq, Finset.card_erase_of_mem hA, h12, mul_one, heq11] at hstrict
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hk3
  obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, hT_eq⟩ := Finset.card_eq_three.mp hTcard
  have hu1T : u₁ ∈ A.filter (fun v => deg F v = 4) := hTsub (by rw [hT_eq]; simp)
  have hu2T : u₂ ∈ A.filter (fun v => deg F v = 4) := hTsub (by rw [hT_eq]; simp)
  have hu3T : u₃ ∈ A.filter (fun v => deg F v = 4) := hTsub (by rw [hT_eq]; simp)
  have hu1A : u₁ ∈ A := (Finset.mem_filter.mp hu1T).1
  have hu2A : u₂ ∈ A := (Finset.mem_filter.mp hu2T).1
  have hu3A : u₃ ∈ A := (Finset.mem_filter.mp hu3T).1
  have hu1_deg : deg F u₁ = 4 := (Finset.mem_filter.mp hu1T).2
  have hu2_deg : deg F u₂ = 4 := (Finset.mem_filter.mp hu2T).2
  have hu3_deg : deg F u₃ = 4 := (Finset.mem_filter.mp hu3T).2
  let G₁ := (F.erase A).filter (u₁ ∈ ·)
  let G₂ := (F.erase A).filter (u₂ ∈ ·)
  let G₃ := (F.erase A).filter (u₃ ∈ ·)
  have hG_card : ∀ u ∈ A, deg F u = 4 → ((F.erase A).filter (u ∈ ·)).card = 3 := by
    intro u huA hudeg
    have heq : (F.erase A).filter (u ∈ ·) = (F.filter (u ∈ ·)).erase A := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA, huA⟩)]
    change deg F u - 1 = 3
    rw [hudeg]
  have hG_disj : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      Disjoint ((F.erase A).filter (x ∈ ·)) ((F.erase A).filter (y ∈ ·)) := by
    intro x hxA y hyA hxy
    rw [Finset.disjoint_left]
    intro B hBx hBy
    have hBerase : B ∈ F.erase A := (Finset.mem_filter.mp hBx).1
    have hxB : x ∈ B := (Finset.mem_filter.mp hBx).2
    have hyB : y ∈ B := (Finset.mem_filter.mp hBy).2
    have hsub : ({x, y} : Finset ℕ) ⊆ A ∩ B := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hxA, hxB⟩
      · exact Finset.mem_inter.mpr ⟨hyA, hyB⟩
    have h2 : 2 ≤ (A ∩ B).card := by
      have hc : ({x, y} : Finset ℕ).card = 2 := Finset.card_pair hxy
      exact hc ▸ Finset.card_le_card hsub
    have h1 := hlinA B hBerase
    omega
  have hd12 : Disjoint G₁ G₂ := hG_disj u₁ hu1A u₂ hu2A hu12
  have hd13 : Disjoint G₁ G₃ := hG_disj u₁ hu1A u₃ hu3A hu13
  have hd23 : Disjoint G₂ G₃ := hG_disj u₂ hu2A u₃ hu3A hu23
  have hd12_3 : Disjoint (G₁ ∪ G₂) G₃ := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
  let G123 := (G₁ ∪ G₂) ∪ G₃
  have hG123_card : G123.card = 9 := by
    dsimp only [G123]
    rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
      hG_card u₁ hu1A hu1_deg, hG_card u₂ hu2A hu2_deg, hG_card u₃ hu3A hu3_deg]
  have hA_not_G123 : A ∉ G123 := by
    intro hmem
    simp only [G123, G₁, G₂, G₃, Finset.mem_union, Finset.mem_filter, Finset.mem_erase] at hmem
    rcases hmem with (⟨⟨hne, _⟩, _⟩ | ⟨⟨hne, _⟩, _⟩) | ⟨⟨hne, _⟩, _⟩ <;> exact hne rfl
  let H := insert A G123
  have hH_card : H.card = 10 := by
    dsimp only [H]
    rw [Finset.card_insert_of_notMem hA_not_G123, hG123_card]
  have hH_sub : H ⊆ F := by
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hB'
    · exact hA
    · simp only [G123, G₁, G₂, G₃, Finset.mem_union, Finset.mem_filter, Finset.mem_erase] at hB'
      rcases hB' with (⟨⟨_, hBF⟩, _⟩ | ⟨⟨_, hBF⟩, _⟩) | ⟨⟨_, hBF⟩, _⟩ <;> exact hBF
  let R := F \ H
  have hR_card : R.card = 2 := by
    dsimp only [R]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hH_sub, h12, hH_card]
  have hNE : ∀ E ∈ F, E.Nonempty := fun E hE => Finset.card_pos.mp (by rw [hF.1 E hE]; omega)
  obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 1 R
    (fun X hX Y hY => hF.2.1 X (Finset.sdiff_subset hX) Y (Finset.sdiff_subset hY))
    (fun X hX => hNE X (Finset.sdiff_subset hX))
    (by omega)
  let S := insert u₁ (insert u₂ (insert u₃ C))
  have hScard : S.card ≤ 4 := by
    dsimp only [S]
    have h1 := Finset.card_insert_le u₁ (insert u₂ (insert u₃ C))
    have h2 := Finset.card_insert_le u₂ (insert u₃ C)
    have h3 := Finset.card_insert_le u₃ C
    omega
  have hSHit : HitsAll S F := by
    intro E hEF
    by_cases hEA : E = A
    · subst hEA
      exact ⟨u₁, Finset.mem_inter.mpr ⟨Finset.mem_insert_self u₁ _, hu1A⟩⟩
    · by_cases h1 : u₁ ∈ E
      · exact ⟨u₁, Finset.mem_inter.mpr ⟨Finset.mem_insert_self u₁ _, h1⟩⟩
      · by_cases h2 : u₂ ∈ E
        · exact ⟨u₂, Finset.mem_inter.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self u₂ _), h2⟩⟩
        · by_cases h3 : u₃ ∈ E
          · exact ⟨u₃, Finset.mem_inter.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self u₃ C)),
                h3⟩⟩
          · have hER : E ∈ R := by
              refine Finset.mem_sdiff.mpr ⟨hEF, ?_⟩
              intro hEH
              rcases Finset.mem_insert.mp hEH with rfl | hEG
              · exact hEA rfl
              · simp only [G123, G₁, G₂, G₃, Finset.mem_union, Finset.mem_filter] at hEG
                rcases hEG with (⟨_, hu1E⟩ | ⟨_, hu2E⟩) | ⟨_, hu3E⟩
                · exact h1 hu1E
                · exact h2 hu2E
                · exact h3 hu3E
            obtain ⟨y, hy⟩ := hChit E hER
            exact ⟨y, Finset.mem_inter.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1)),
                (Finset.mem_inter.mp hy).2⟩⟩
  exact not_hitsAll_of_isErdosLovaszFamily hF (by omega) hSHit

theorem card_twelve_five_edge_deg4_le_excess_add_two {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    {A : Finset ℕ} (hA : A ∈ F) :
    (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card ≤
      (∑ v ∈ A, ((F.filter (v ∈ ·)).card - 1) - 11) + 2 := by
  have hdeg := deg_bounds_of_card_twelve_five hF h12
  have hUA_WA : (A.filter (fun v => deg F v = 4)).card +
      (A.filter (fun v => ¬(deg F v = 4))).card = 5 := by
    have h := card_filter_add_card_filter_not A (fun v => deg F v = 4)
    rw [hF.1 A hA] at h
    exact h
  have hsplit : ∑ v ∈ A, (deg F v - 1) =
      (∑ v ∈ A.filter (fun v => deg F v = 4), (deg F v - 1)) +
      (∑ v ∈ A.filter (fun v => ¬(deg F v = 4)), (deg F v - 1)) :=
    (Finset.sum_filter_add_sum_filter_not A (fun v => deg F v = 4)
      (fun v => deg F v - 1)).symm
  have hUsum : ∑ v ∈ A.filter (fun v => deg F v = 4), (deg F v - 1) =
      3 * (A.filter (fun v => deg F v = 4)).card := by
    have h3 : ∀ v ∈ A.filter (fun v => deg F v = 4), deg F v - 1 = 3 :=
      fun v hv => by rw [(Finset.mem_filter.mp hv).2]
    rw [Finset.sum_congr rfl h3, sum_const_nat_eq, mul_comm]
  have hWge : (A.filter (fun v => ¬(deg F v = 4))).card ≤
      ∑ v ∈ A.filter (fun v => ¬(deg F v = 4)), (deg F v - 1) := by
    have h1 : ∑ _v ∈ A.filter (fun v => ¬(deg F v = 4)), 1 ≤
        ∑ v ∈ A.filter (fun v => ¬(deg F v = 4)), (deg F v - 1) := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hvA : v ∈ A := (Finset.mem_filter.mp hv).1
      have hvV : v ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩
      have := (hdeg v hvV).1
      omega
    rw [sum_const_nat_eq, mul_one] at h1
    exact h1
  change (A.filter (fun v => deg F v = 4)).card ≤ (∑ v ∈ A, (deg F v - 1) - 11) + 2
  by_cases hk2 : (A.filter (fun v => deg F v = 4)).card ≤ 2
  · omega
  · by_cases hk3 : (A.filter (fun v => deg F v = 4)).card = 3
    · have h12_le := card_twelve_five_triple_deg_four_excess_pos hF h12 hA (by omega)
      omega
    · omega

private lemma sum_edge_deg4_eq_four_mul_v4 {F : Finset (Finset ℕ)} :
    ∑ A ∈ F, (A.filter (fun v => deg F v = 4)).card =
      4 * ((F.biUnion id).filter (fun v => deg F v = 4)).card := by
  have h1 : ∀ A ∈ F, (A.filter (fun v => deg F v = 4)).card =
      ∑ v ∈ (F.biUnion id).filter (fun v => deg F v = 4), if v ∈ A then 1 else 0 := by
    intro A hA
    rw [← Finset.sum_filter, sum_const_nat_eq, mul_one]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨hvA, h4⟩; exact ⟨⟨⟨A, hA, hvA⟩, h4⟩, hvA⟩
    · rintro ⟨⟨_, h4⟩, hvA⟩; exact ⟨hvA, h4⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ v ∈ (F.biUnion id).filter (fun v => deg F v = 4),
      (∑ A ∈ F, if v ∈ A then 1 else 0) = 4 := by
    intro v hv
    rw [← card_filter_eq_sum_ite]
    exact (Finset.mem_filter.mp hv).2
  rw [Finset.sum_congr rfl h2, sum_const_nat_eq, mul_comm]

private lemma vertex_degree_partition_identities {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    (F.biUnion id).card =
        ((F.biUnion id).filter (fun v => deg F v = 2)).card +
        ((F.biUnion id).filter (fun v => deg F v = 3)).card +
        ((F.biUnion id).filter (fun v => deg F v = 4)).card ∧
      2 * ((F.biUnion id).filter (fun v => deg F v = 2)).card +
        3 * ((F.biUnion id).filter (fun v => deg F v = 3)).card +
        4 * ((F.biUnion id).filter (fun v => deg F v = 4)).card = 60 ∧
      ∑ v ∈ F.biUnion id, deg F v * (deg F v - 1) =
        2 * ((F.biUnion id).filter (fun v => deg F v = 2)).card +
        6 * ((F.biUnion id).filter (fun v => deg F v = 3)).card +
        12 * ((F.biUnion id).filter (fun v => deg F v = 4)).card := by
  have hdeg := deg_bounds_of_card_twelve_five hF h12
  let V := F.biUnion id
  let V2 := V.filter (fun v => deg F v = 2)
  let V3 := V.filter (fun v => deg F v = 3)
  let V4 := V.filter (fun v => deg F v = 4)
  let Vne4 := V.filter (fun v => ¬(deg F v = 4))
  change V.card = V2.card + V3.card + V4.card ∧
    2 * V2.card + 3 * V3.card + 4 * V4.card = 60 ∧
    ∑ v ∈ V, deg F v * (deg F v - 1) = 2 * V2.card + 6 * V3.card + 12 * V4.card
  have hV_split4 : V4.card + Vne4.card = V.card :=
    card_filter_add_card_filter_not V (fun v => deg F v = 4)
  have hV3_eq : Vne4.filter (fun v => deg F v = 3) = V3 := by
    ext v
    simp only [Vne4, V3, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hv, _⟩, h3⟩; exact ⟨hv, h3⟩
    · rintro ⟨hv, h3⟩; exact ⟨⟨hv, by omega⟩, h3⟩
  have hV2_eq : Vne4.filter (fun v => ¬(deg F v = 3)) = V2 := by
    ext v
    simp only [Vne4, V2, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hv, hne4⟩, hne3⟩
      have ⟨h2, h4⟩ := hdeg v hv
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
  have hsum1 : ∑ v ∈ V, deg F v = 2 * V2.card + 3 * V3.card + 4 * V4.card := by
    have hs4 : ∑ v ∈ V, deg F v = (∑ v ∈ V4, deg F v) + (∑ v ∈ Vne4, deg F v) :=
      (Finset.sum_filter_add_sum_filter_not V (fun v => deg F v = 4) (deg F)).symm
    have hs3 : ∑ v ∈ Vne4, deg F v = (∑ v ∈ V3, deg F v) + (∑ v ∈ V2, deg F v) := by
      have h := (Finset.sum_filter_add_sum_filter_not Vne4 (fun v => deg F v = 3) (deg F)).symm
      rw [hV3_eq, hV2_eq] at h
      exact h
    have h4s : ∑ v ∈ V4, deg F v = 4 * V4.card := by
      rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2), sum_const_nat_eq, mul_comm]
    have h3s : ∑ v ∈ V3, deg F v = 3 * V3.card := by
      rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2), sum_const_nat_eq, mul_comm]
    have h2s : ∑ v ∈ V2, deg F v = 2 * V2.card := by
      rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2), sum_const_nat_eq, mul_comm]
    omega
  have hsum2 : ∑ v ∈ V, deg F v * (deg F v - 1) = 2 * V2.card + 6 * V3.card + 12 * V4.card := by
    have hs4 : ∑ v ∈ V, deg F v * (deg F v - 1) =
        (∑ v ∈ V4, deg F v * (deg F v - 1)) + (∑ v ∈ Vne4, deg F v * (deg F v - 1)) :=
      (Finset.sum_filter_add_sum_filter_not V (fun v => deg F v = 4)
        (fun v => deg F v * (deg F v - 1))).symm
    have hs3 : ∑ v ∈ Vne4, deg F v * (deg F v - 1) =
        (∑ v ∈ V3, deg F v * (deg F v - 1)) + (∑ v ∈ V2, deg F v * (deg F v - 1)) := by
      have h := (Finset.sum_filter_add_sum_filter_not Vne4 (fun v => deg F v = 3)
        (fun v => deg F v * (deg F v - 1))).symm
      rw [hV3_eq, hV2_eq] at h
      exact h
    have h4s : ∑ v ∈ V4, deg F v * (deg F v - 1) = 12 * V4.card := by
      have hf4 : ∀ v ∈ V4, deg F v * (deg F v - 1) = 12 := fun v hv => by simp [(Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl hf4, sum_const_nat_eq, mul_comm]
    have h3s : ∑ v ∈ V3, deg F v * (deg F v - 1) = 6 * V3.card := by
      have hf3 : ∀ v ∈ V3, deg F v * (deg F v - 1) = 6 := fun v hv => by simp [(Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl hf3, sum_const_nat_eq, mul_comm]
    have h2s : ∑ v ∈ V2, deg F v * (deg F v - 1) = 2 * V2.card := by
      have hf2 : ∀ v ∈ V2, deg F v * (deg F v - 1) = 2 := fun v hv => by simp [(Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl hf2, sum_const_nat_eq, mul_comm]
    omega
  exact ⟨by omega, by omega, hsum2⟩

theorem card_twelve_five_n4_le_66_sub_3V {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card +
      3 * (F.biUnion id).card ≤ 66 := by
  obtain ⟨hVcard, hdeg60, hpairs⟩ := vertex_degree_partition_identities hF h12
  have hsum_le : ∑ A ∈ F, (A.filter (fun v => deg F v = 4)).card ≤
      ∑ A ∈ F, ((∑ v ∈ A, (deg F v - 1) - 11) + 2) :=
    Finset.sum_le_sum fun A hA => card_twelve_five_edge_deg4_le_excess_add_two hF h12 hA
  rw [sum_edge_deg4_eq_four_mul_v4, Finset.sum_add_distrib, sum_const_nat_eq, h12] at hsum_le
  have hexcess_id : (∑ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11)) + 132 =
      ∑ v ∈ F.biUnion id, deg F v * (deg F v - 1) := by
    have hadd : ∀ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11) + 11 = ∑ v ∈ A, (deg F v - 1) := by
      intro A hA
      have hge11 := sum_deg_sub_one_ge hF.2.1 hA
      omega
    have hsum11 : (∑ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11)) + ∑ _A ∈ F, 11 =
        ∑ A ∈ F, ∑ v ∈ A, (deg F v - 1) := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hadd]
    rw [sum_const_nat_eq, h12, sum_deg_mul_sub_one_eq_sum_edge_sum] at hsum11
    exact hsum11
  change ((F.biUnion id).filter (fun v => deg F v = 4)).card + 3 * (F.biUnion id).card ≤ 66
  omega

theorem card_twelve_five_v19_n4_le_nine {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hV19 : (F.biUnion id).card = 19) :
    ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card ≤ 9 := by
  have h := card_twelve_five_n4_le_66_sub_3V hF h12
  omega

theorem card_twelve_five_v20_impossible {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    (F.biUnion id).card ≠ 20 := by
  intro hV20
  obtain ⟨hVcard, hdeg60, hpairs⟩ := vertex_degree_partition_identities hF h12
  have hn4_le6 : ((F.biUnion id).filter (fun v => deg F v = 4)).card ≤ 6 := by
    have h := card_twelve_five_n4_le_66_sub_3V hF h12
    change ((F.biUnion id).filter (fun v => deg F v = 4)).card + 3 * (F.biUnion id).card ≤ 66 at h
    omega
  have hexcess_id : (∑ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11)) + 132 =
      ∑ v ∈ F.biUnion id, deg F v * (deg F v - 1) := by
    have hadd : ∀ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11) + 11 = ∑ v ∈ A, (deg F v - 1) := by
      intro A hA
      have hge11 := sum_deg_sub_one_ge hF.2.1 hA
      omega
    have hsum11 : (∑ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11)) + ∑ _A ∈ F, 11 =
        ∑ A ∈ F, ∑ v ∈ A, (deg F v - 1) := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hadd]
    rw [sum_const_nat_eq, h12, sum_deg_mul_sub_one_eq_sum_edge_sum] at hsum11
    exact hsum11
  have hn4_eq6 : ((F.biUnion id).filter (fun v => deg F v = 4)).card = 6 := by omega
  have hsum_exc_zero : ∑ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11) = 0 := by omega
  have hexc_zero : ∀ A ∈ F, ∑ v ∈ A, (deg F v - 1) - 11 = 0 :=
    (Finset.sum_eq_zero_iff.mp hsum_exc_zero)
  have hk_le2 : ∀ A ∈ F, (A.filter (fun v => deg F v = 4)).card ≤ 2 := by
    intro A hA
    have hle := card_twelve_five_edge_deg4_le_excess_add_two hF h12 hA
    change (A.filter (fun v => deg F v = 4)).card ≤ (∑ v ∈ A, (deg F v - 1) - 11) + 2 at hle
    rw [hexc_zero A hA] at hle
    exact hle
  let V4 := (F.biUnion id).filter (fun v => deg F v = 4)
  have hoff_sub : V4.offDiag ⊆
      F.biUnion (fun A => (A.filter (fun v => deg F v = 4)).offDiag) := by
    intro p hp
    rcases Finset.mem_offDiag.mp hp with ⟨hu, hw, hne⟩
    have hu4 : deg F p.1 = 4 := (Finset.mem_filter.mp hu).2
    have hw4 : deg F p.2 = 4 := (Finset.mem_filter.mp hw).2
    obtain ⟨A, hAF, huA, hwA⟩ := card_twelve_five_pair_deg_four_codeg_pos hF h12 hne hu4 hw4
    exact Finset.mem_biUnion.mpr ⟨A, hAF,
      Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨huA, hu4⟩,
        Finset.mem_filter.mpr ⟨hwA, hw4⟩, hne⟩⟩
  have h30_le : 30 ≤ ∑ A ∈ F, ((A.filter (fun v => deg F v = 4)).offDiag).card := by
    have hc1 : V4.offDiag.card = 30 := by
      rw [Finset.offDiag_card]
      dsimp only [V4]
      rw [hn4_eq6]
    calc 30 = V4.offDiag.card := hc1.symm
      _ ≤ (F.biUnion (fun A => (A.filter (fun v => deg F v = 4)).offDiag)).card :=
          Finset.card_le_card hoff_sub
      _ ≤ ∑ A ∈ F, ((A.filter (fun v => deg F v = 4)).offDiag).card :=
          Finset.card_biUnion_le
  have hsum_le24 : ∑ A ∈ F, ((A.filter (fun v => deg F v = 4)).offDiag).card ≤ 24 := by
    have h2 : ∀ A ∈ F, ((A.filter (fun v => deg F v = 4)).offDiag).card ≤ 2 := by
      intro A hA
      rw [Finset.offDiag_card]
      have hk := hk_le2 A hA
      rcases (by omega : (A.filter (fun v => deg F v = 4)).card = 0 ∨
          (A.filter (fun v => deg F v = 4)).card = 1 ∨
          (A.filter (fun v => deg F v = 4)).card = 2) with h | h | h <;>
        simp [h]
    calc ∑ A ∈ F, ((A.filter (fun v => deg F v = 4)).offDiag).card
        ≤ ∑ _A ∈ F, 2 := Finset.sum_le_sum h2
      _ = 24 := by rw [sum_const_nat_eq, h12]
  omega

theorem card_twelve_five_vertex_le_nineteen {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    15 ≤ (F.biUnion id).card ∧ (F.biUnion id).card ≤ 19 := by
  obtain ⟨hVcard, hdeg60, hpairs⟩ := vertex_degree_partition_identities hF h12
  have hexcess_id : (∑ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11)) + 132 =
      ∑ v ∈ F.biUnion id, deg F v * (deg F v - 1) := by
    have hadd : ∀ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11) + 11 = ∑ v ∈ A, (deg F v - 1) := by
      intro A hA
      have hge11 := sum_deg_sub_one_ge hF.2.1 hA
      omega
    have hsum11 : (∑ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11)) + ∑ _A ∈ F, 11 =
        ∑ A ∈ F, ∑ v ∈ A, (deg F v - 1) := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hadd]
    rw [sum_const_nat_eq, h12, sum_deg_mul_sub_one_eq_sum_edge_sum] at hsum11
    exact hsum11
  have hn4_bound := card_twelve_five_n4_le_66_sub_3V hF h12
  change ((F.biUnion id).filter (fun v => deg F v = 4)).card + 3 * (F.biUnion id).card ≤ 66 at hn4_bound
  have hne20 := card_twelve_five_v20_impossible hF h12
  omega

#print axioms card_twelve_five_pair_deg_four_codeg_pos
#print axioms card_twelve_five_edge_deg4_le_excess_add_two
#print axioms card_twelve_five_n4_le_66_sub_3V
#print axioms card_twelve_five_v19_n4_le_nine
#print axioms card_twelve_five_v20_impossible
#print axioms card_twelve_five_vertex_le_nineteen

end Erdos21
