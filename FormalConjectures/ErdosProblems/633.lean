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
# Erdős Problem 633

*Reference:*
* [erdosproblems.com/633](https://www.erdosproblems.com/633)
* [So09] Soifer, Alexander, How Does One Cut a Triangle? I
* [So09c] Soifer, Alexander, Is there anything beyond the solution?
* [BLZ26] Beeson, Michael, Laczkovich, Miklós, and Zhang, Yan,
  [*Solution of Erdős problem 633*](https://arxiv.org/abs/2604.03609).
-/

@[expose] public section

open Affine
open scoped Congruent EuclideanGeometry Similar

namespace Erdos633
variable {n : ℕ} {T : Triangle ℝ ℝ²}

variable (n T) in
/-- A triangle is `n`-cuttable if it can be decomposed into `n` congruent triangles. -/
def IsCuttable : Prop :=
  ∃ Ts : Fin n → Triangle ℝ ℝ²,
    (∀ i j, (Ts i).points ≅ (Ts j).points) ∧
      Pairwise (fun i j ↦ Disjoint (Ts i).interior (Ts j).interior) ∧
      ⋃ i, (Ts i).closedInterior = T.closedInterior

/-- A triangle isn't cuttable into zero triangles. -/
@[category API, AMS 5 51]
lemma IsCuttable.ne_zero (hT : IsCuttable n T) : n ≠ 0 := by
  rintro rfl
  obtain ⟨Ts, -, -, hT⟩ := hT
  exact T.closedInterior_nonempty.ne_empty <| by simpa using hT.symm

/-- Every triangle is cuttable into any non-zero square number of congruent triangles. -/
@[category API, AMS 5 51]
protected lemma IsCuttable.sq (hn : n ≠ 0) : IsCuttable (n ^ 2) T := sorry

/-- Every triangle is cuttable into any non-zero square number of congruent triangles. -/
@[category API, AMS 5 51]
lemma IsCuttable.of_isSquare (hn₀ : n ≠ 0) (hn : IsSquare n) : IsCuttable n T := by
  obtain ⟨n, rfl⟩ := hn; rw [← sq]; exact .sq <| by simpa using hn₀

/-- A triangle whose side lengths and angles are integrally independent is cuttable only into
a non-zero square number of congruent triangles. This is proved in [So09c]. -/
@[category research solved, AMS 5 51]
lemma isCuttable_iff_isSquare_of_linearIndependent
    (hTsides : LinearIndependent ℤ
      ![dist (T.points 0) (T.points 1),
        dist (T.points 1) (T.points 2),
        dist (T.points 2) (T.points 0)])
    (hTangles : LinearIndependent ℤ
      ![∠ (T.points 0) (T.points 1) (T.points 2),
        ∠ (T.points 1) (T.points 2) (T.points 0),
        ∠ (T.points 2) (T.points 0) (T.points 1)]) :
    IsCuttable n T ↔ n ≠ 0 ∧ IsSquare n := by
  exact ⟨fun hT ↦ ⟨hT.ne_zero, sorry⟩, fun hn ↦ .of_isSquare hn.1 hn.2⟩

-- The complete classification is too involved to encode as the answer set here.
def erdos_633.answer : Set (Triangle ℝ ℝ²) := sorry

/--
Which triangles can only be decomposed into a square number of congruent triangles?

Beeson, Laczkovich, and Zhang [BLZ26] classify the triangles that can be tiled only into a square
number of congruent triangles, settling this problem. The classification is too involved to encode
in the answer slot here, so the answer is left as `sorry` and the reference records the result.
-/
@[category research solved, question value, AMS 5 51]
lemma erdos_633 : T ∈ erdos_633.answer ↔
    ∀ n, IsCuttable n T → IsSquare n := sorry

variable (n T) in
/-- A triangle is `n`-simili-cuttable if it can be decomposed into `n` similar triangles. -/
def IsSimiliCuttable (n : ℕ) (T : Triangle ℝ ℝ²) : Prop :=
  ∃ Ts : Fin n → Triangle ℝ ℝ²,
    (∀ i j, (Ts i).points ∼ (Ts j).points) ∧
      Pairwise (fun i j ↦ Disjoint (Ts i).interior (Ts j).interior) ∧
      ⋃ i, (Ts i).closedInterior = T.closedInterior

/-- A triangle isn't simili-cuttable into zero triangles. -/
@[category API, AMS 5 51]
lemma IsSimiliCuttable.ne_zero (hT : IsSimiliCuttable n T) : n ≠ 0 := by
  rintro rfl
  obtain ⟨Ts, -, -, hT⟩ := hT
  exact T.closedInterior_nonempty.ne_empty <| by simpa using hT.symm

section Helpers

/-- Affine homothety `x ↦ v + c • x` on `ℝ²`. -/
noncomputable def homothetyMap (v : ℝ²) (c : ℝ) : ℝ² →ᵃ[ℝ] ℝ² where
  toFun x := v + c • x
  linear := c • LinearMap.id
  map_vadd' p u := by
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_add]
    abel

lemma homothetyMap_apply (v : ℝ²) (c : ℝ) (x : ℝ²) :
    homothetyMap v c x = v + c • x := rfl

lemma homothetyMap_injective (v : ℝ²) {c : ℝ} (hc : c ≠ 0) :
    Function.Injective (homothetyMap v c) := by
  intro x y h
  simp only [homothetyMap_apply] at h
  exact smul_right_injective ℝ² hc (add_left_cancel h)

/-- Image of a triangle under a non-degenerate homothety is similar to the original triangle. -/
lemma similar_map_homothetyMap (T : Triangle ℝ ℝ²) (v : ℝ²) {c : ℝ} (hc : c ≠ 0) :
    (T.map (homothetyMap v c) (homothetyMap_injective v hc)).points ∼ T.points := by
  rw [similar_iff_exists_pos_dist_eq]
  refine ⟨|c|, abs_pos.mpr hc, fun i₁ i₂ => ?_⟩
  change dist (v + c • T.points i₁) (v + c • T.points i₂) = |c| * dist (T.points i₁) (T.points i₂)
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : (v + c • T.points i₁) - (v + c • T.points i₂) = c • (T.points i₁ - T.points i₂) := by
    rw [smul_sub]
    abel
  rw [hsub, norm_smul, Real.norm_eq_abs]

/-- Barycentric linear combination equals `Finset.univ.affineCombination` when weights sum to 1. -/
lemma affineCombination_eq_sum (T : Triangle ℝ ℝ²) (w : Fin 3 → ℝ) (hw : ∑ i, w i = 1) :
    Finset.univ.affineCombination ℝ T.points w = ∑ i : Fin 3, w i • T.points i :=
  Finset.univ.affineCombination_eq_linear_combination T.points w hw

/-- Uniqueness of barycentric coordinates for a triangle. -/
lemma barycentric_unique (T : Triangle ℝ ℝ²) {u v : Fin 3 → ℝ}
    (hu : ∑ i, u i = 1) (hv : ∑ i, v i = 1)
    (heq : ∑ i : Fin 3, u i • T.points i = ∑ i : Fin 3, v i • T.points i) :
    u = v := by
  have hcomb : Finset.univ.affineCombination ℝ T.points u =
      Finset.univ.affineCombination ℝ T.points v := by
    rw [affineCombination_eq_sum T u hu, affineCombination_eq_sum T v hv, heq]
  exact (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ T.points).1
    T.independent u v hu hv hcomb

/-- Characterization of `T.closedInterior` via barycentric weights. -/
lemma mem_closedInterior_iff (T : Triangle ℝ ℝ²) (p : ℝ²) :
    p ∈ T.closedInterior ↔
      ∃ w : Fin 3 → ℝ, (∑ i, w i = 1) ∧ (∀ i, 0 ≤ w i) ∧ p = ∑ i : Fin 3, w i • T.points i := by
  constructor
  · rintro ⟨w, hw1, hw0, rfl⟩
    exact ⟨w, hw1, fun i => (hw0 i).1, affineCombination_eq_sum T w hw1⟩
  · rintro ⟨w, hw1, hw0, rfl⟩
    refine ⟨w, hw1, fun i => ⟨hw0 i, ?_⟩, affineCombination_eq_sum T w hw1⟩
    have hle : w i ≤ ∑ j : Fin 3, w j :=
      Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
    linarith

/-- Characterization of `T.interior` via strictly positive barycentric weights. -/
lemma mem_interior_iff (T : Triangle ℝ ℝ²) (p : ℝ²) :
    p ∈ T.interior ↔
      ∃ w : Fin 3 → ℝ, (∑ i, w i = 1) ∧ (∀ i, 0 < w i) ∧ p = ∑ i : Fin 3, w i • T.points i := by
  constructor
  · rintro ⟨w, hw1, hw0, rfl⟩
    exact ⟨w, hw1, fun i => (hw0 i).1, affineCombination_eq_sum T w hw1⟩
  · rintro ⟨w, hw1, hw0, rfl⟩
    refine ⟨w, hw1, fun i => ⟨hw0 i, ?_⟩, affineCombination_eq_sum T w hw1⟩
    have hsum : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw1
    have h0 := hw0 0; have h1 := hw0 1; have h2 := hw0 2
    match i with
    | 0 => linarith
    | 1 => linarith
    | 2 => linarith

/-- Barycentric homothety triangle `x ↦ (∑ b_i P_i) + c • x`. -/
noncomputable def baryTri (T : Triangle ℝ ℝ²) (b : Fin 3 → ℝ) (c : ℝ) (hc : c ≠ 0) :
    Triangle ℝ ℝ² :=
  T.map (homothetyMap (∑ i : Fin 3, b i • T.points i) c)
    (homothetyMap_injective _ hc)

lemma baryTri_similar (T : Triangle ℝ ℝ²) (b : Fin 3 → ℝ) {c : ℝ} (hc : c ≠ 0) :
    (baryTri T b c hc).points ∼ T.points :=
  similar_map_homothetyMap T _ hc

lemma baryTri_points_comb (T : Triangle ℝ ℝ²) (b : Fin 3 → ℝ) {c : ℝ} (hc : c ≠ 0)
    (w : Fin 3 → ℝ) (hw : ∑ i, w i = 1) :
    ∑ i : Fin 3, w i • (baryTri T b c hc).points i =
      ∑ i : Fin 3, (b i + c * w i) • T.points i := by
  have hpt : ∀ i, (baryTri T b c hc).points i =
      (∑ j : Fin 3, b j • T.points j) + c • T.points i := fun _ => rfl
  simp_rw [hpt, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw, one_smul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_smul, smul_smul, mul_comm (w i) c]

lemma mem_baryTri_closedInterior_iff (T : Triangle ℝ ℝ²) (b : Fin 3 → ℝ) {c : ℝ} (hc : c ≠ 0)
    (p : ℝ²) :
    p ∈ (baryTri T b c hc).closedInterior ↔
      ∃ w : Fin 3 → ℝ, (∑ i, w i = 1) ∧ (∀ i, 0 ≤ w i) ∧
        p = ∑ i : Fin 3, (b i + c * w i) • T.points i := by
  rw [mem_closedInterior_iff]
  constructor
  · rintro ⟨w, hw1, hw0, rfl⟩
    exact ⟨w, hw1, hw0, baryTri_points_comb T b hc w hw1⟩
  · rintro ⟨w, hw1, hw0, rfl⟩
    exact ⟨w, hw1, hw0, (baryTri_points_comb T b hc w hw1).symm⟩

lemma mem_baryTri_interior_iff (T : Triangle ℝ ℝ²) (b : Fin 3 → ℝ) {c : ℝ} (hc : c ≠ 0)
    (p : ℝ²) :
    p ∈ (baryTri T b c hc).interior ↔
      ∃ w : Fin 3 → ℝ, (∑ i, w i = 1) ∧ (∀ i, 0 < w i) ∧
        p = ∑ i : Fin 3, (b i + c * w i) • T.points i := by
  rw [mem_interior_iff]
  constructor
  · rintro ⟨w, hw1, hw0, rfl⟩
    exact ⟨w, hw1, hw0, baryTri_points_comb T b hc w hw1⟩
  · rintro ⟨w, hw1, hw0, rfl⟩
    exact ⟨w, hw1, hw0, (baryTri_points_comb T b hc w hw1).symm⟩

lemma baryTri_weights_sum (b w : Fin 3 → ℝ) (c : ℝ)
    (hbc : (∑ i : Fin 3, b i) + c = 1) (hw : ∑ i : Fin 3, w i = 1) :
    ∑ i : Fin 3, (b i + c * w i) = 1 := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw, mul_one, hbc]

lemma baryTri_closedInterior_subset_pos (T : Triangle ℝ ℝ²) (b : Fin 3 → ℝ) {c : ℝ}
    (hc : 0 < c) (hbc : (∑ i : Fin 3, b i) + c = 1) (hb : ∀ i, 0 ≤ b i) :
    (baryTri T b c (ne_of_gt hc)).closedInterior ⊆ T.closedInterior := by
  intro p hp
  rw [mem_baryTri_closedInterior_iff] at hp
  rcases hp with ⟨w, hw1, hw0, rfl⟩
  rw [mem_closedInterior_iff]
  exact ⟨fun i => b i + c * w i, baryTri_weights_sum b w c hbc hw1,
    fun i => add_nonneg (hb i) (mul_nonneg hc.le (hw0 i)), rfl⟩

lemma baryTri_interior_subset_pos (T : Triangle ℝ ℝ²) (b : Fin 3 → ℝ) {c : ℝ}
    (hc : 0 < c) (hbc : (∑ i : Fin 3, b i) + c = 1) (hb : ∀ i, 0 ≤ b i) :
    (baryTri T b c (ne_of_gt hc)).interior ⊆ T.interior := by
  intro p hp
  rw [mem_baryTri_interior_iff] at hp
  rcases hp with ⟨w, hw1, hw0, rfl⟩
  rw [mem_interior_iff]
  exact ⟨fun i => b i + c * w i, baryTri_weights_sum b w c hbc hw1,
    fun i => add_pos_of_nonneg_of_pos (hb i) (mul_pos hc (hw0 i)), rfl⟩

lemma baryTri_closedInterior_subset_neg (T : Triangle ℝ ℝ²) (b : Fin 3 → ℝ) {c : ℝ}
    (hc : c < 0) (hbc : (∑ i : Fin 3, b i) + c = 1) (hb : ∀ i, -c ≤ b i) :
    (baryTri T b c (ne_of_lt hc)).closedInterior ⊆ T.closedInterior := by
  intro p hp
  rw [mem_baryTri_closedInterior_iff] at hp
  rcases hp with ⟨w, hw1, hw0, rfl⟩
  rw [mem_closedInterior_iff]
  refine ⟨fun i => b i + c * w i, baryTri_weights_sum b w c hbc hw1, fun i => ?_, rfl⟩
  have hle : w i ≤ 1 := by
    have := Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
    linarith
  have hmul : c * 1 ≤ c * w i := mul_le_mul_of_nonpos_left hle hc.le
  linarith [hb i]

lemma baryTri_interior_subset_neg (T : Triangle ℝ ℝ²) (b : Fin 3 → ℝ) {c : ℝ}
    (hc : c < 0) (hbc : (∑ i : Fin 3, b i) + c = 1) (hb : ∀ i, -c ≤ b i) :
    (baryTri T b c (ne_of_lt hc)).interior ⊆ T.interior := by
  intro p hp
  rw [mem_baryTri_interior_iff] at hp
  rcases hp with ⟨w, hw1, hw0, rfl⟩
  rw [mem_interior_iff]
  refine ⟨fun i => b i + c * w i, baryTri_weights_sum b w c hbc hw1, fun i => ?_, rfl⟩
  have hsum : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw1
  have hlt : w i < 1 := by
    have h0 := hw0 0; have h1 := hw0 1; have h2 := hw0 2
    match i with
    | 0 => linarith
    | 1 => linarith
    | 2 => linarith
  have hmul : c * 1 < c * w i := mul_lt_mul_of_neg_left hlt hc
  linarith [hb i]

/-- Fast 3-element barycentric tuple without Matrix overhead. -/
def vec3 (a₀ a₁ a₂ : ℝ) : Fin 3 → ℝ
  | 0 => a₀
  | 1 => a₁
  | 2 => a₂

@[simp] lemma vec3_zero (a₀ a₁ a₂ : ℝ) : vec3 a₀ a₁ a₂ 0 = a₀ := rfl
@[simp] lemma vec3_one (a₀ a₁ a₂ : ℝ) : vec3 a₀ a₁ a₂ 1 = a₁ := rfl
@[simp] lemma vec3_two (a₀ a₁ a₂ : ℝ) : vec3 a₀ a₁ a₂ 2 = a₂ := rfl

lemma sum_vec3 (a₀ a₁ a₂ : ℝ) : ∑ i : Fin 3, vec3 a₀ a₁ a₂ i = a₀ + a₁ + a₂ := by
  simp [Fin.sum_univ_three]

lemma m_pos_real {m : ℕ} (hm : 2 ≤ m) : (0 : ℝ) < (m : ℝ) := by
  exact_mod_cast (show 0 < m by omega)

lemma m_sub_one_div_pos {m : ℕ} (hm : 2 ≤ m) : (0 : ℝ) < ((m : ℝ) - 1) / (m : ℝ) := by
  have hpos : (0 : ℝ) < (m : ℝ) := m_pos_real hm
  have hge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact div_pos (by linarith) hpos

lemma one_div_m_pos {m : ℕ} (hm : 2 ≤ m) : (0 : ℝ) < 1 / (m : ℝ) :=
  div_pos one_pos (m_pos_real hm)

lemma neg_one_div_m_neg {m : ℕ} (hm : 2 ≤ m) : -(1 : ℝ) / (m : ℝ) < 0 :=
  div_neg_of_neg_of_pos (by norm_num) (m_pos_real hm)

/-- The `2 * m` homothetic pieces of `T` for `m ≥ 2`. -/
noncomputable def piece2m (T : Triangle ℝ ℝ²) (m : ℕ) (hm : 2 ≤ m) (idx : Fin (2 * m)) :
    Triangle ℝ ℝ² :=
  if idx.1 = 0 then
    baryTri T (vec3 (1 / (m : ℝ)) 0 0) (((m : ℝ) - 1) / (m : ℝ)) (ne_of_gt (m_sub_one_div_pos hm))
  else if idx.1 ≤ m then
    baryTri T
      (vec3 0 (((m : ℝ) - 1 - ((idx.1 - 1 : ℕ) : ℝ)) / (m : ℝ)) (((idx.1 - 1 : ℕ) : ℝ) / (m : ℝ)))
      (1 / (m : ℝ)) (ne_of_gt (one_div_m_pos hm))
  else
    baryTri T
      (vec3 (1 / (m : ℝ)) (((m : ℝ) - 1 - ((idx.1 - (m + 1) : ℕ) : ℝ)) / (m : ℝ))
        ((((idx.1 - (m + 1) : ℕ) : ℝ) + 1) / (m : ℝ)))
      (-(1 : ℝ) / (m : ℝ)) (ne_of_lt (neg_one_div_m_neg hm))

lemma piece2m_similar (T : Triangle ℝ ℝ²) (m : ℕ) (hm : 2 ≤ m) (idx : Fin (2 * m)) :
    (piece2m T m hm idx).points ∼ T.points := by
  unfold piece2m
  split_ifs <;> exact baryTri_similar _ _ _

lemma piece2m_closedInterior_subset (T : Triangle ℝ ℝ²) (m : ℕ) (hm : 2 ≤ m) (idx : Fin (2 * m)) :
    (piece2m T m hm idx).closedInterior ⊆ T.closedInterior := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := m_pos_real hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  unfold piece2m
  split_ifs with h0 h1
  · apply baryTri_closedInterior_subset_pos _ _ (m_sub_one_div_pos hm)
    · rw [sum_vec3, add_zero, add_zero, ← add_div]
      have : 1 + ((m : ℝ) - 1) = (m : ℝ) := by ring
      rw [this, div_self hm_ne]
    · intro i
      match i with
      | 0 => exact div_nonneg zero_le_one hm_pos.le
      | 1 => exact le_rfl
      | 2 => exact le_rfl
  · set j : ℕ := idx.1 - 1
    have hj_le : (j : ℝ) ≤ (m : ℝ) - 1 := by
      have : j + 1 ≤ m := by omega
      have hcast : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    apply baryTri_closedInterior_subset_pos _ _ (one_div_m_pos hm)
    · rw [sum_vec3, zero_add, ← add_div, ← add_div]
      have : (m : ℝ) - 1 - (j : ℝ) + (j : ℝ) + 1 = (m : ℝ) := by ring
      rw [this, div_self hm_ne]
    · intro i
      match i with
      | 0 => exact le_rfl
      | 1 => exact div_nonneg (by linarith) hm_pos.le
      | 2 => exact div_nonneg (Nat.cast_nonneg j) hm_pos.le
  · set j : ℕ := idx.1 - (m + 1)
    have hj_le : (j : ℝ) + 1 ≤ (m : ℝ) - 1 := by
      have : j + 2 ≤ m := by omega
      have hcast : ((j + 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    apply baryTri_closedInterior_subset_neg _ _ (neg_one_div_m_neg hm)
    · rw [sum_vec3, ← add_div, ← add_div, ← add_div]
      have : 1 + ((m : ℝ) - 1 - (j : ℝ)) + ((j : ℝ) + 1) + -(1 : ℝ) = (m : ℝ) := by ring
      rw [this, div_self hm_ne]
    · intro i
      have hneg : -(-(1 : ℝ) / (m : ℝ)) = 1 / (m : ℝ) := by ring
      rw [hneg]
      match i with
      | 0 => exact le_rfl
      | 1 => exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
      | 2 => exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) j]) hm_pos.le

lemma piece2m_interior_subset (T : Triangle ℝ ℝ²) (m : ℕ) (hm : 2 ≤ m) (idx : Fin (2 * m)) :
    (piece2m T m hm idx).interior ⊆ T.interior := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := m_pos_real hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  unfold piece2m
  split_ifs with h0 h1
  · apply baryTri_interior_subset_pos _ _ (m_sub_one_div_pos hm)
    · rw [sum_vec3, add_zero, add_zero, ← add_div]
      have : 1 + ((m : ℝ) - 1) = (m : ℝ) := by ring
      rw [this, div_self hm_ne]
    · intro i
      match i with
      | 0 => exact div_nonneg zero_le_one hm_pos.le
      | 1 => exact le_rfl
      | 2 => exact le_rfl
  · set j : ℕ := idx.1 - 1
    have hj_le : (j : ℝ) ≤ (m : ℝ) - 1 := by
      have : j + 1 ≤ m := by omega
      have hcast : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    apply baryTri_interior_subset_pos _ _ (one_div_m_pos hm)
    · rw [sum_vec3, zero_add, ← add_div, ← add_div]
      have : (m : ℝ) - 1 - (j : ℝ) + (j : ℝ) + 1 = (m : ℝ) := by ring
      rw [this, div_self hm_ne]
    · intro i
      match i with
      | 0 => exact le_rfl
      | 1 => exact div_nonneg (by linarith) hm_pos.le
      | 2 => exact div_nonneg (Nat.cast_nonneg j) hm_pos.le
  · set j : ℕ := idx.1 - (m + 1)
    have hj_le : (j : ℝ) + 1 ≤ (m : ℝ) - 1 := by
      have : j + 2 ≤ m := by omega
      have hcast : ((j + 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    apply baryTri_interior_subset_neg _ _ (neg_one_div_m_neg hm)
    · rw [sum_vec3, ← add_div, ← add_div, ← add_div]
      have : 1 + ((m : ℝ) - 1 - (j : ℝ)) + ((j : ℝ) + 1) + -(1 : ℝ) = (m : ℝ) := by ring
      rw [this, div_self hm_ne]
    · intro i
      have hneg : -(-(1 : ℝ) / (m : ℝ)) = 1 / (m : ℝ) := by ring
      rw [hneg]
      match i with
      | 0 => exact le_rfl
      | 1 => exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
      | 2 => exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) j]) hm_pos.le

/-- Inequalities satisfied by the `T`-barycentric coordinates of any point in `(piece2m T m hm idx).interior`. -/
lemma piece2m_interior_bary (T : Triangle ℝ ℝ²) (m : ℕ) (hm : 2 ≤ m) (idx : Fin (2 * m))
    {u : Fin 3 → ℝ} (hu1 : ∑ i, u i = 1)
    (hp : (∑ i : Fin 3, u i • T.points i) ∈ (piece2m T m hm idx).interior) :
    (idx.1 = 0 ∧ 1 < (m : ℝ) * u 0) ∨
    (1 ≤ idx.1 ∧ idx.1 ≤ m ∧ (m : ℝ) * u 0 < 1 ∧
      ((idx.1 - 1 : ℕ) : ℝ) < (m : ℝ) * u 2 ∧ (m : ℝ) * u 2 < ((idx.1 - 1 : ℕ) : ℝ) + 1 ∧
      (m : ℝ) * u 0 + (m : ℝ) * u 2 < ((idx.1 - 1 : ℕ) : ℝ) + 1) ∨
    (m < idx.1 ∧ (m : ℝ) * u 0 < 1 ∧
      ((idx.1 - (m + 1) : ℕ) : ℝ) < (m : ℝ) * u 2 ∧
      (m : ℝ) * u 2 < ((idx.1 - (m + 1) : ℕ) : ℝ) + 1 ∧
      ((idx.1 - (m + 1) : ℕ) : ℝ) + 1 < (m : ℝ) * u 0 + (m : ℝ) * u 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := m_pos_real hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  unfold piece2m at hp
  split_ifs at hp with h0 h1
  · rw [mem_baryTri_interior_iff] at hp
    rcases hp with ⟨w, hw1, hw0, heq⟩
    have hbc : (∑ i : Fin 3, vec3 (1 / (m : ℝ)) 0 0 i) + ((m : ℝ) - 1) / (m : ℝ) = 1 := by
      rw [sum_vec3, add_zero, add_zero, ← add_div]
      have : 1 + ((m : ℝ) - 1) = (m : ℝ) := by ring
      rw [this, div_self hm_ne]
    have hu_eq := barycentric_unique T hu1 (baryTri_weights_sum _ w _ hbc hw1) heq
    have hu0 : u 0 = 1 / (m : ℝ) + ((m : ℝ) - 1) / (m : ℝ) * w 0 := by
      simpa using congrFun hu_eq 0
    have hmu0 : (m : ℝ) * u 0 = 1 + ((m : ℝ) - 1) * w 0 := by
      rw [hu0, mul_add, mul_div_cancel₀ _ hm_ne, ← mul_assoc, mul_div_cancel₀ _ hm_ne]
    left
    refine ⟨h0, ?_⟩
    have hpos : 0 < ((m : ℝ) - 1) * w 0 := mul_pos (by linarith) (hw0 0)
    linarith
  · rw [mem_baryTri_interior_iff] at hp
    rcases hp with ⟨w, hw1, hw0, heq⟩
    set j : ℕ := idx.1 - 1
    have hws : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw1
    have hbc : (∑ i : Fin 3, vec3 0 (((m : ℝ) - 1 - (j : ℝ)) / (m : ℝ)) ((j : ℝ) / (m : ℝ)) i) +
        1 / (m : ℝ) = 1 := by
      rw [sum_vec3, zero_add, ← add_div, ← add_div]
      have : (m : ℝ) - 1 - (j : ℝ) + (j : ℝ) + 1 = (m : ℝ) := by ring
      rw [this, div_self hm_ne]
    have hu_eq := barycentric_unique T hu1 (baryTri_weights_sum _ w _ hbc hw1) heq
    have hu0 : u 0 = 1 / (m : ℝ) * w 0 := by simpa using congrFun hu_eq 0
    have hu2 : u 2 = (j : ℝ) / (m : ℝ) + 1 / (m : ℝ) * w 2 := by simpa using congrFun hu_eq 2
    have hmu0 : (m : ℝ) * u 0 = w 0 := by
      rw [hu0, ← mul_assoc, mul_div_cancel₀ _ hm_ne, one_mul]
    have hmu2 : (m : ℝ) * u 2 = (j : ℝ) + w 2 := by
      rw [hu2, mul_add, mul_div_cancel₀ _ hm_ne, ← mul_assoc, mul_div_cancel₀ _ hm_ne, one_mul]
    right; left
    refine ⟨by omega, h1, ?_, ?_, ?_, ?_⟩
    · linarith [hw0 1, hw0 2]
    · linarith [hw0 2]
    · linarith [hw0 0, hw0 1]
    · linarith [hw0 1]
  · rw [mem_baryTri_interior_iff] at hp
    rcases hp with ⟨w, hw1, hw0, heq⟩
    set j : ℕ := idx.1 - (m + 1)
    have hws : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw1
    have hbc : (∑ i : Fin 3, vec3 (1 / (m : ℝ)) (((m : ℝ) - 1 - (j : ℝ)) / (m : ℝ))
        (((j : ℝ) + 1) / (m : ℝ)) i) + -(1 : ℝ) / (m : ℝ) = 1 := by
      rw [sum_vec3, ← add_div, ← add_div, ← add_div]
      have : 1 + ((m : ℝ) - 1 - (j : ℝ)) + ((j : ℝ) + 1) + -(1 : ℝ) = (m : ℝ) := by ring
      rw [this, div_self hm_ne]
    have hu_eq := barycentric_unique T hu1 (baryTri_weights_sum _ w _ hbc hw1) heq
    have hu0 : u 0 = 1 / (m : ℝ) + -(1 : ℝ) / (m : ℝ) * w 0 := by simpa using congrFun hu_eq 0
    have hu2 : u 2 = ((j : ℝ) + 1) / (m : ℝ) + -(1 : ℝ) / (m : ℝ) * w 2 := by
      simpa using congrFun hu_eq 2
    have hmu0 : (m : ℝ) * u 0 = 1 - w 0 := by
      rw [hu0, mul_add, mul_div_cancel₀ _ hm_ne, ← mul_assoc, mul_div_cancel₀ _ hm_ne]; ring
    have hmu2 : (m : ℝ) * u 2 = (j : ℝ) + 1 - w 2 := by
      rw [hu2, mul_add, mul_div_cancel₀ _ hm_ne, ← mul_assoc, mul_div_cancel₀ _ hm_ne]; ring
    right; right
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · linarith [hw0 0]
    · linarith [hw0 0, hw0 1]
    · linarith [hw0 2]
    · linarith [hw0 1]

lemma nat_eq_of_open_unit_overlap {a b : ℕ} {x : ℝ}
    (ha1 : (a : ℝ) < x) (ha2 : x < (a : ℝ) + 1)
    (hb1 : (b : ℝ) < x) (hb2 : x < (b : ℝ) + 1) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  · have hle : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith

lemma piece2m_pairwise_disjoint (T : Triangle ℝ ℝ²) (m : ℕ) (hm : 2 ≤ m) :
    Pairwise (fun i j : Fin (2 * m) =>
      Disjoint (piece2m T m hm i).interior (piece2m T m hm j).interior) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro p hpi hpj
  have hpT : p ∈ T.interior := piece2m_interior_subset T m hm i hpi
  rw [mem_interior_iff] at hpT
  rcases hpT with ⟨u, hu1, _, rfl⟩
  have hi := piece2m_interior_bary T m hm i hu1 hpi
  have hj := piece2m_interior_bary T m hm j hu1 hpj
  rcases hi with ⟨hi0, hiu0⟩ | ⟨hi1, hi2, hiu0, hiu2l, hiu2u, hisum⟩ | ⟨hi1, hiu0, hiu2l, hiu2u, hisum⟩
  · rcases hj with ⟨hj0, _⟩ | ⟨_, _, hju0, _, _, _⟩ | ⟨_, hju0, _, _, _⟩
    · exact hij (Fin.ext (by omega))
    · linarith
    · linarith
  · rcases hj with ⟨_, hju0⟩ | ⟨hj1, hj2, _, hju2l, hju2u, _⟩ | ⟨hj1, _, hju2l, hju2u, hjsum⟩
    · linarith
    · have hnat := nat_eq_of_open_unit_overlap hiu2l hiu2u hju2l hju2u
      exact hij (Fin.ext (by omega))
    · have hnat := nat_eq_of_open_unit_overlap hiu2l hiu2u hju2l hju2u
      rw [hnat] at hisum; linarith
  · rcases hj with ⟨_, hju0⟩ | ⟨hj1, hj2, _, hju2l, hju2u, hjsum⟩ | ⟨hj1, _, hju2l, hju2u, _⟩
    · linarith
    · have hnat := nat_eq_of_open_unit_overlap hiu2l hiu2u hju2l hju2u
      rw [hnat] at hisum; linarith
    · have hnat := nat_eq_of_open_unit_overlap hiu2l hiu2u hju2l hju2u
      exact hij (Fin.ext (by omega))

lemma piece2m_union_closedInterior (T : Triangle ℝ ℝ²) (m : ℕ) (hm : 2 ≤ m) :
    (⋃ idx : Fin (2 * m), (piece2m T m hm idx).closedInterior) = T.closedInterior := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun idx => piece2m_closedInterior_subset T m hm idx
  · intro p hp
    rw [mem_closedInterior_iff] at hp
    rcases hp with ⟨u, hu1, hu0, rfl⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := m_pos_real hm
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hus : u 0 + u 1 + u 2 = 1 := by simpa [Fin.sum_univ_three] using hu1
    by_cases htop : 1 ≤ (m : ℝ) * u 0
    · refine Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, ?_⟩
      unfold piece2m
      simp only [↓reduceIte]
      rw [mem_baryTri_closedInterior_iff]
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      have hm1_ne : (m : ℝ) - 1 ≠ 0 := ne_of_gt hm1_pos
      set w : Fin 3 → ℝ :=
        vec3 (((m : ℝ) * u 0 - 1) / ((m : ℝ) - 1))
             ((m : ℝ) * u 1 / ((m : ℝ) - 1))
             ((m : ℝ) * u 2 / ((m : ℝ) - 1))
      refine ⟨w, ?_, ?_, ?_⟩
      · rw [sum_vec3, ← add_div, ← add_div]
        have hnum : (m : ℝ) * u 0 - 1 + (m : ℝ) * u 1 + (m : ℝ) * u 2 = (m : ℝ) - 1 := by
          calc (m : ℝ) * u 0 - 1 + (m : ℝ) * u 1 + (m : ℝ) * u 2
              = (m : ℝ) * (u 0 + u 1 + u 2) - 1 := by ring
            _ = (m : ℝ) - 1 := by rw [hus, mul_one]
        rw [hnum, div_self hm1_ne]
      · intro i
        match i with
        | 0 => exact div_nonneg (by linarith) hm1_pos.le
        | 1 => exact div_nonneg (mul_nonneg hm_pos.le (hu0 1)) hm1_pos.le
        | 2 => exact div_nonneg (mul_nonneg hm_pos.le (hu0 2)) hm1_pos.le
      · refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        match i with
        | 0 =>
          dsimp only [w, vec3]
          rw [mul_comm (((m : ℝ) - 1) / (m : ℝ)), div_mul_div_cancel₀ hm1_ne, ← add_div]
          have : 1 + ((m : ℝ) * u 0 - 1) = (m : ℝ) * u 0 := by ring
          rw [this, mul_div_cancel_left₀ _ hm_ne]
        | 1 =>
          dsimp only [w, vec3]
          rw [zero_add, mul_comm (((m : ℝ) - 1) / (m : ℝ)), div_mul_div_cancel₀ hm1_ne, mul_div_cancel_left₀ _ hm_ne]
        | 2 =>
          dsimp only [w, vec3]
          rw [zero_add, mul_comm (((m : ℝ) - 1) / (m : ℝ)), div_mul_div_cancel₀ hm1_ne, mul_div_cancel_left₀ _ hm_ne]
    · have htop : (m : ℝ) * u 0 < 1 := not_le.mp htop
      have hmu2_nn : 0 ≤ (m : ℝ) * u 2 := mul_nonneg hm_pos.le (hu0 2)
      have hmu2_le : (m : ℝ) * u 2 ≤ (m : ℝ) := by
        have hle : u 2 ≤ 1 := by linarith [hu0 0, hu0 1]
        have := mul_le_mul_of_nonneg_left hle hm_pos.le
        linarith
      by_cases hright : (m : ℝ) * u 2 = (m : ℝ)
      · refine Set.mem_iUnion.mpr ⟨⟨m, by omega⟩, ?_⟩
        unfold piece2m
        have hm_ne0 : m ≠ 0 := by omega
        simp only [hm_ne0, ↓reduceIte, le_refl]
        rw [mem_baryTri_closedInterior_iff]
        have hu2_eq : u 2 = 1 := by
          apply mul_left_cancel₀ hm_ne; linarith
        have hu0_eq : u 0 = 0 := by linarith [hu0 0, hu0 1]
        have hu1_eq : u 1 = 0 := by linarith [hu0 0, hu0 1]
        refine ⟨vec3 0 0 1, ?_, ?_, ?_⟩
        · rw [sum_vec3]; ring
        · intro i
          match i with
          | 0 => exact le_rfl
          | 1 => exact le_rfl
          | 2 => exact zero_le_one
        · refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          match i with
          | 0 => dsimp only [vec3]; simp [hu0_eq]
          | 1 => dsimp only [vec3]; rw [hcast]; simp [hu1_eq]
          | 2 =>
            dsimp only [vec3]
            rw [hcast, hu2_eq, mul_one, ← add_div]
            have : (m : ℝ) - 1 + 1 = (m : ℝ) := by ring
            rw [this, div_self hm_ne]
      · have hmu2_lt : (m : ℝ) * u 2 < (m : ℝ) := lt_of_le_of_ne hmu2_le hright
        set j : ℕ := Nat.floor ((m : ℝ) * u 2)
        have hj_le : (j : ℝ) ≤ (m : ℝ) * u 2 := Nat.floor_le hmu2_nn
        have hj_lt_m : j < m := by exact_mod_cast (lt_of_le_of_lt hj_le hmu2_lt)
        have hj_u2_lt : (m : ℝ) * u 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one ((m : ℝ) * u 2)
        by_cases hdiag : (m : ℝ) * u 0 + (m : ℝ) * u 2 ≤ (j : ℝ) + 1
        · refine Set.mem_iUnion.mpr ⟨⟨j + 1, by omega⟩, ?_⟩
          unfold piece2m
          have h1 : j + 1 ≠ 0 := by omega
          have h2 : j + 1 ≤ m := by omega
          simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel]
          rw [mem_baryTri_closedInterior_iff]
          set w : Fin 3 → ℝ :=
            vec3 ((m : ℝ) * u 0)
                 ((j : ℝ) + 1 - (m : ℝ) * u 0 - (m : ℝ) * u 2)
                 ((m : ℝ) * u 2 - (j : ℝ))
          refine ⟨w, ?_, ?_, ?_⟩
          · rw [sum_vec3]; ring
          · intro i
            match i with
            | 0 => exact mul_nonneg hm_pos.le (hu0 0)
            | 1 => dsimp only [w, vec3]; linarith
            | 2 => dsimp only [w, vec3]; linarith
          · refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            match i with
            | 0 =>
              dsimp only [w, vec3]
              rw [zero_add, one_div, inv_mul_cancel_left₀ hm_ne]
            | 1 =>
              dsimp only [w, vec3]
              rw [one_div_mul_eq_div, ← add_div]
              have hnum : (m : ℝ) - 1 - (j : ℝ) + ((j : ℝ) + 1 - (m : ℝ) * u 0 - (m : ℝ) * u 2) =
                  (m : ℝ) * u 1 := by
                have : u 1 = 1 - u 0 - u 2 := by linarith
                rw [this]; ring
              rw [hnum, mul_div_cancel_left₀ _ hm_ne]
            | 2 =>
              dsimp only [w, vec3]
              rw [one_div_mul_eq_div, ← add_div]
              have : (j : ℝ) + ((m : ℝ) * u 2 - (j : ℝ)) = (m : ℝ) * u 2 := by ring
              rw [this, mul_div_cancel_left₀ _ hm_ne]
        · have hdiag : (j : ℝ) + 1 < (m : ℝ) * u 0 + (m : ℝ) * u 2 := not_le.mp hdiag
          have hj1_lt_m : j + 1 < m := by
            have hsum_le : (m : ℝ) * u 0 + (m : ℝ) * u 2 ≤ (m : ℝ) := by
              have hle : u 0 + u 2 ≤ 1 := by linarith [hu0 1]
              have := mul_le_mul_of_nonneg_left hle hm_pos.le
              linarith
            have hltR : ((j + 1 : ℕ) : ℝ) < (m : ℝ) := by push_cast; linarith
            exact_mod_cast hltR
          refine Set.mem_iUnion.mpr ⟨⟨m + 1 + j, by omega⟩, ?_⟩
          unfold piece2m
          have h1 : m + 1 + j ≠ 0 := by omega
          have h2 : ¬ (m + 1 + j ≤ m) := by omega
          simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
          rw [mem_baryTri_closedInterior_iff]
          set w : Fin 3 → ℝ :=
            vec3 (1 - (m : ℝ) * u 0)
                 ((m : ℝ) * u 0 + (m : ℝ) * u 2 - ((j : ℝ) + 1))
                 ((j : ℝ) + 1 - (m : ℝ) * u 2)
          refine ⟨w, ?_, ?_, ?_⟩
          · rw [sum_vec3]; ring
          · intro i
            match i with
            | 0 => dsimp only [w, vec3]; linarith
            | 1 => dsimp only [w, vec3]; linarith
            | 2 => dsimp only [w, vec3]; linarith
          · refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            match i with
            | 0 =>
              dsimp only [w, vec3]
              rw [div_mul_eq_mul_div, ← add_div]
              have : 1 + -(1 : ℝ) * (1 - (m : ℝ) * u 0) = (m : ℝ) * u 0 := by ring
              rw [this, mul_div_cancel_left₀ _ hm_ne]
            | 1 =>
              dsimp only [w, vec3]
              rw [div_mul_eq_mul_div, ← add_div]
              have hnum : (m : ℝ) - 1 - (j : ℝ) + -(1 : ℝ) * ((m : ℝ) * u 0 + (m : ℝ) * u 2 - ((j : ℝ) + 1)) =
                  (m : ℝ) * u 1 := by
                have : u 1 = 1 - u 0 - u 2 := by linarith
                rw [this]; ring
              rw [hnum, mul_div_cancel_left₀ _ hm_ne]
            | 2 =>
              dsimp only [w, vec3]
              rw [div_mul_eq_mul_div, ← add_div]
              have : (j : ℝ) + 1 + -(1 : ℝ) * ((j : ℝ) + 1 - (m : ℝ) * u 2) = (m : ℝ) * u 2 := by ring
              rw [this, mul_div_cancel_left₀ _ hm_ne]

end Helpers

lemma isSimiliCuttable_one (T : Triangle ℝ ℝ²) : IsSimiliCuttable 1 T := by
  refine ⟨fun _ => T, fun _ _ => Similar.refl _, ?_, ?_⟩
  · intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))
  · exact Set.iUnion_const _

lemma isSimiliCuttable_two_mul (T : Triangle ℝ ℝ²) {m : ℕ} (hm : 2 ≤ m) :
    IsSimiliCuttable (2 * m) T := by
  refine ⟨piece2m T m hm, ?_, piece2m_pairwise_disjoint T m hm,
    piece2m_union_closedInterior T m hm⟩
  intro i j
  exact (piece2m_similar T m hm i).trans (piece2m_similar T m hm j).symm

/-- Replacing one piece by its 4-piece (`m = 2`) decomposition increases the count by 3. -/
lemma isSimiliCuttable_add_three {n : ℕ} {T : Triangle ℝ ℝ²} (hn : 1 ≤ n)
    (hT : IsSimiliCuttable n T) : IsSimiliCuttable (n + 3) T := by
  rcases hT with ⟨Ts, hsim, hdisj, hunion⟩
  let T0 : Triangle ℝ ℝ² := Ts ⟨0, by omega⟩
  let Q : Fin 4 → Triangle ℝ ℝ² := piece2m T0 2 (le_refl 2)
  let Ts' : Fin (n + 3) → Triangle ℝ ℝ² := fun idx =>
    if h : idx.1 < 4 then Q ⟨idx.1, h⟩
    else Ts ⟨idx.1 - 3, by omega⟩
  have hQ_sim : ∀ a : Fin 4, (Q a).points ∼ T0.points :=
    fun a => piece2m_similar T0 2 (le_refl 2) a
  have hQ_int : ∀ a : Fin 4, (Q a).interior ⊆ T0.interior :=
    fun a => piece2m_interior_subset T0 2 (le_refl 2) a
  have hQ_disj : Pairwise (fun a b : Fin 4 => Disjoint (Q a).interior (Q b).interior) :=
    piece2m_pairwise_disjoint T0 2 (le_refl 2)
  have hQ_union : (⋃ a : Fin 4, (Q a).closedInterior) = T0.closedInterior :=
    piece2m_union_closedInterior T0 2 (le_refl 2)
  refine ⟨Ts', ?_, ?_, ?_⟩
  · intro i j
    have hi : (Ts' i).points ∼ T0.points := by
      dsimp only [Ts']
      split_ifs with h
      · exact hQ_sim ⟨i.1, h⟩
      · exact hsim ⟨i.1 - 3, by omega⟩ ⟨0, by omega⟩
    have hj : (Ts' j).points ∼ T0.points := by
      dsimp only [Ts']
      split_ifs with h
      · exact hQ_sim ⟨j.1, h⟩
      · exact hsim ⟨j.1 - 3, by omega⟩ ⟨0, by omega⟩
    exact hi.trans hj.symm
  · intro i j hij
    dsimp only [Ts']
    split_ifs with hi hj hj
    · exact hQ_disj (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
    · have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨j.1 - 3, by omega⟩ := by
        intro h; have hval : (0 : ℕ) = j.1 - 3 := congrArg Fin.val h; omega
      exact (hdisj hne).mono_left (hQ_int ⟨i.1, hi⟩)
    · have hne : (⟨i.1 - 3, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
        intro h; have hval : i.1 - 3 = 0 := congrArg Fin.val h; omega
      exact (hdisj hne).mono_right (hQ_int ⟨j.1, hj⟩)
    · have hne : (⟨i.1 - 3, by omega⟩ : Fin n) ≠ ⟨j.1 - 3, by omega⟩ := by
        intro h; have hval : i.1 - 3 = j.1 - 3 := congrArg Fin.val h; exact hij (Fin.ext (by omega))
      exact hdisj hne
  · rw [← hunion]
    ext p
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨idx, hp⟩
      dsimp only [Ts'] at hp
      split_ifs at hp with h
      · refine ⟨⟨0, by omega⟩, ?_⟩
        rw [← hQ_union]
        exact Set.mem_iUnion.mpr ⟨⟨idx.1, h⟩, hp⟩
      · exact ⟨⟨idx.1 - 3, by omega⟩, hp⟩
    · rintro ⟨idx, hp⟩
      by_cases h0 : idx.1 = 0
      · have hidx : idx = ⟨0, by omega⟩ := Fin.ext h0
        rw [hidx] at hp
        have hp' : p ∈ T0.closedInterior := hp
        rw [← hQ_union] at hp'
        rcases Set.mem_iUnion.mp hp' with ⟨a, ha⟩
        refine ⟨⟨a.1, by omega⟩, ?_⟩
        dsimp only [Ts']
        simp only [a.2, ↓reduceDIte]
        exact ha
      · refine ⟨⟨idx.1 + 3, by omega⟩, ?_⟩
        dsimp only [Ts']
        have hge : ¬ (idx.1 + 3 < 4) := by omega
        simp only [hge, ↓reduceDIte, Nat.add_sub_cancel]
        exact hp

/-- Every triangle is simili-cuttable into any number of similar triangles, except 0, 2, 3, 5.
This is proved in [So09]. -/
@[category research solved, AMS 5 51]
lemma IsSimiliCuttable.of_ne_zero_two_three_five (hn₀ : n ≠ 0) (hn₂ : n ≠ 2) (hn₃ : n ≠ 3)
    (hn₅ : n ≠ 5) : IsSimiliCuttable n T := by
  by_cases h1 : n = 1
  · subst h1
    exact isSimiliCuttable_one T
  · rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk2 : 2 ≤ k := by omega
      have hn_eq : n = 2 * k := by omega
      rw [hn_eq]
      exact isSimiliCuttable_two_mul T hk2
    · have hk3 : 3 ≤ k := by omega
      have hm2 : 2 ≤ k - 1 := by omega
      have hn_eq : n = 2 * (k - 1) + 3 := by omega
      rw [hn_eq]
      exact isSimiliCuttable_add_three (by omega) (isSimiliCuttable_two_mul T hm2)

/-- There exists a triangle which isn't simili-cuttable into 0, 2, 3, 5 parts.
This is proved in [So09]. -/
@[category research solved, AMS 5 51]
lemma exists_isSimiliCuttable_iff_ne_zero_two_three_five :
    ∃ T, ∀ n, IsSimiliCuttable n T ↔ n ≠ 0 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 5 := sorry

end Erdos633
