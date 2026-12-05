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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Pfaffians of Alternating Matrices

This file defines alternating matrices `Matrix.IsAlternating` (skew-symmetric matrices with zero
diagonal, valid in arbitrary characteristic including characteristic `2`) and the recursive
row-expansion Pfaffian `Matrix.pfaffian` on `Matrix (Fin n) (Fin n) R` over any commutative ring
`R`, together with explicit formulas and Cayley's identity `A.det = A.pfaffian ^ 2` up to `6 × 6`.
-/

@[expose] public section

namespace Matrix

/-- An `n × n` matrix `A` is *alternating* if its diagonal entries vanish and `A j i = -A i j`
for all `i, j`. Over rings of characteristic `2`, this strengthens skew-symmetry by enforcing a
zero diagonal, matching the standard convention in delta-matroid representability. -/
def IsAlternating {n : Type*} {R : Type*} [Neg R] [Zero R] (A : Matrix n n R) : Prop :=
  (∀ i, A i i = 0) ∧ ∀ i j, A j i = -A i j

theorem IsAlternating.diag_zero {n : Type*} {R : Type*} [Neg R] [Zero R]
    {A : Matrix n n R} (hA : A.IsAlternating) (i : n) : A i i = 0 :=
  hA.1 i

theorem IsAlternating.apply_symm {n : Type*} {R : Type*} [Neg R] [Zero R]
    {A : Matrix n n R} (hA : A.IsAlternating) (i j : n) : A j i = -A i j :=
  hA.2 i j

theorem IsAlternating.submatrix {m n : Type*} {R : Type*} [Neg R] [Zero R]
    {A : Matrix n n R} (hA : A.IsAlternating) (f : m → n) :
    (A.submatrix f f).IsAlternating :=
  ⟨fun i => hA.1 (f i), fun i j => hA.2 (f i) (f j)⟩

/-- Recursive Laplace-Pfaffian expansion along row `0` for `Matrix (Fin n) (Fin n) R`.
Returns `1` for `n = 0`, `0` for odd `n`, and the signed minor expansion for even `n`. -/
def pfaffian {R : Type*} [CommRing R] : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) R → R
  | 0, _ => 1
  | 1, _ => 0
  | n + 2, A =>
    ∑ k : Fin (n + 1),
      (-1 : R) ^ (k : ℕ) * A 0 k.succ *
        pfaffian (A.submatrix (Fin.succ ∘ k.succAbove) (Fin.succ ∘ k.succAbove))

@[simp]
theorem pfaffian_zero {R : Type*} [CommRing R] (A : Matrix (Fin 0) (Fin 0) R) :
    A.pfaffian = 1 := rfl

@[simp]
theorem pfaffian_one {R : Type*} [CommRing R] (A : Matrix (Fin 1) (Fin 1) R) :
    A.pfaffian = 0 := rfl

theorem pfaffian_odd {R : Type*} [CommRing R] :
    ∀ (m : ℕ) (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) R), A.pfaffian = 0
  | 0, _ => rfl
  | m + 1, A => by
    change ∑ k : Fin (2 * m + 2), (-1 : R) ^ (k : ℕ) * A 0 k.succ *
      pfaffian (A.submatrix (Fin.succ ∘ k.succAbove) (Fin.succ ∘ k.succAbove)) = 0
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [pfaffian_odd m, mul_zero]

theorem pfaffian_two {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.pfaffian = A 0 1 := by
  simp [pfaffian]

theorem pfaffian_submatrix_two {m : Type*} {R : Type*} [CommRing R]
    (A : Matrix m m R) (a b : m) :
    (A.submatrix ![a, b] ![a, b]).pfaffian = A a b := by
  rw [pfaffian_two]
  rfl

theorem pfaffian_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.pfaffian = A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2 := by
  rw [pfaffian, Fin.sum_univ_three]
  have f0 : (Fin.succ ∘ (0 : Fin 3).succAbove) = ![2, 3] := by ext i; fin_cases i <;> rfl
  have f1 : (Fin.succ ∘ (1 : Fin 3).succAbove) = ![1, 3] := by ext i; fin_cases i <;> rfl
  have f2 : (Fin.succ ∘ (2 : Fin 3).succAbove) = ![1, 2] := by ext i; fin_cases i <;> rfl
  have hs2 : (2 : Fin 3).succ = 3 := rfl
  rw [f0, f1, f2, hs2, pfaffian_submatrix_two, pfaffian_submatrix_two, pfaffian_submatrix_two]
  norm_num
  ring

theorem pfaffian_submatrix_four {m : Type*} {R : Type*} [CommRing R]
    (A : Matrix m m R) (a b c d : m) :
    (A.submatrix ![a, b, c, d] ![a, b, c, d]).pfaffian =
      A a b * A c d - A a c * A b d + A a d * A b c := by
  rw [pfaffian_four]
  rfl

theorem pfaffian_six {R : Type*} [CommRing R] (A : Matrix (Fin 6) (Fin 6) R) :
    A.pfaffian =
      A 0 1 * (A.submatrix ![2, 3, 4, 5] ![2, 3, 4, 5]).pfaffian -
      A 0 2 * (A.submatrix ![1, 3, 4, 5] ![1, 3, 4, 5]).pfaffian +
      A 0 3 * (A.submatrix ![1, 2, 4, 5] ![1, 2, 4, 5]).pfaffian -
      A 0 4 * (A.submatrix ![1, 2, 3, 5] ![1, 2, 3, 5]).pfaffian +
      A 0 5 * (A.submatrix ![1, 2, 3, 4] ![1, 2, 3, 4]).pfaffian := by
  rw [pfaffian, Fin.sum_univ_five]
  have f0 : (Fin.succ ∘ (0 : Fin 5).succAbove) = ![2, 3, 4, 5] := by ext i; fin_cases i <;> rfl
  have f1 : (Fin.succ ∘ (1 : Fin 5).succAbove) = ![1, 3, 4, 5] := by ext i; fin_cases i <;> rfl
  have f2 : (Fin.succ ∘ (2 : Fin 5).succAbove) = ![1, 2, 4, 5] := by ext i; fin_cases i <;> rfl
  have f3 : (Fin.succ ∘ (3 : Fin 5).succAbove) = ![1, 2, 3, 5] := by ext i; fin_cases i <;> rfl
  have f4 : (Fin.succ ∘ (4 : Fin 5).succAbove) = ![1, 2, 3, 4] := by ext i; fin_cases i <;> rfl
  have hs2 : (2 : Fin 5).succ = 3 := rfl
  have hs3 : (3 : Fin 5).succ = 4 := rfl
  have hs4 : (4 : Fin 5).succ = 5 := rfl
  rw [f0, f1, f2, f3, f4, hs2, hs3, hs4]
  norm_num
  ring

theorem IsAlternating.det_eq_pfaffian_sq_zero {R : Type*} [CommRing R]
    (A : Matrix (Fin 0) (Fin 0) R) :
    A.det = A.pfaffian ^ 2 := by
  simp

theorem IsAlternating.det_eq_pfaffian_sq_two {R : Type*} [CommRing R]
    {A : Matrix (Fin 2) (Fin 2) R} (hA : A.IsAlternating) :
    A.det = A.pfaffian ^ 2 := by
  rw [Matrix.det_fin_two, pfaffian_two, hA.1 0, hA.1 1, hA.2 0 1]
  ring

private theorem det_fin_four_explicit {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2
             - M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1
             + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1)
    - M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2
             - M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0
             + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0)
    + M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1
             - M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0
             + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0)
    - M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1
             - M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0
             + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.isValue, Fin.reduceSucc, Fin.reduceCastSucc]
  norm_num
  ring

theorem IsAlternating.det_eq_pfaffian_sq_four {R : Type*} [CommRing R]
    {A : Matrix (Fin 4) (Fin 4) R} (hA : A.IsAlternating) :
    A.det = A.pfaffian ^ 2 := by
  rw [det_fin_four_explicit, pfaffian_four,
      hA.1 0, hA.1 1, hA.1 2, hA.1 3,
      hA.2 0 1, hA.2 0 2, hA.2 0 3, hA.2 1 2, hA.2 1 3, hA.2 2 3]
  ring

private def pf4Aux {m : Type*} {R : Type*} [CommRing R] (A : Matrix m m R) (a b c d : m) : R :=
  A a b * A c d - A a c * A b d + A a d * A b c

private theorem det_cross4_aux {R : Type*} [CommRing R]
    {A : Matrix (Fin 6) (Fin 6) R} (hA : A.IsAlternating) (r c0 a b c : Fin 6) :
    (A.submatrix ![r, a, b, c] ![c0, a, b, c]).det =
      pf4Aux A r a b c * pf4Aux A c0 a b c := by
  rw [det_fin_four_explicit]
  simp only [pf4Aux, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [hA.1 a, hA.1 b, hA.1 c,
      hA.2 a b, hA.2 a c, hA.2 b c, hA.2 c0 a, hA.2 c0 b, hA.2 c0 c]
  ring

private theorem det_sub5_col0_factor {R : Type*} [CommRing R]
    {A : Matrix (Fin 6) (Fin 6) R} (hA : A.IsAlternating) (r0 a b c d : Fin 6) :
    (A.submatrix ![r0, a, b, c, d] ![0, a, b, c, d]).det =
      -(pf4Aux A a b c d) *
        (A 0 r0 * pf4Aux A a b c d
        - A 0 a * pf4Aux A r0 b c d
        + A 0 b * pf4Aux A r0 a c d
        - A 0 c * pf4Aux A r0 a b d
        + A 0 d * pf4Aux A r0 a b c) := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_five]
  have h0 : ((A.submatrix ![r0, a, b, c, d] ![0, a, b, c, d]).submatrix
      (0 : Fin 5).succAbove Fin.succ).det = (pf4Aux A a b c d) ^ 2 := by
    have heq : (A.submatrix ![r0, a, b, c, d] ![0, a, b, c, d]).submatrix
        (0 : Fin 5).succAbove Fin.succ = A.submatrix ![a, b, c, d] ![a, b, c, d] := by
      rw [Matrix.submatrix_submatrix]; rfl
    rw [heq, (hA.submatrix ![a, b, c, d]).det_eq_pfaffian_sq_four, pfaffian_submatrix_four]; rfl
  have h1 : ((A.submatrix ![r0, a, b, c, d] ![0, a, b, c, d]).submatrix
      (1 : Fin 5).succAbove Fin.succ).det = pf4Aux A r0 b c d * pf4Aux A a b c d := by
    have heq : (A.submatrix ![r0, a, b, c, d] ![0, a, b, c, d]).submatrix
        (1 : Fin 5).succAbove Fin.succ = A.submatrix ![r0, b, c, d] ![a, b, c, d] := by
      rw [Matrix.submatrix_submatrix]; congr 1; ext i; fin_cases i <;> rfl
    rw [heq, det_cross4_aux hA r0 a b c d]
  have h2 : ((A.submatrix ![r0, a, b, c, d] ![0, a, b, c, d]).submatrix
      (2 : Fin 5).succAbove Fin.succ).det = pf4Aux A r0 a c d * pf4Aux A a b c d := by
    have heq : (A.submatrix ![r0, a, b, c, d] ![0, a, b, c, d]).submatrix
        (2 : Fin 5).succAbove Fin.succ =
        (A.submatrix ![r0, a, c, d] ![b, a, c, d]).submatrix id
          (Equiv.swap (0 : Fin 4) 1 : Equiv.Perm (Fin 4)) := by
      rw [Matrix.submatrix_submatrix, Matrix.submatrix_submatrix]
      congr 1 <;> (ext i; fin_cases i <;> rfl)
    rw [heq, Matrix.det_permute', Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 4) ≠ 1)]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
      det_cross4_aux hA r0 b a c d]
    have hpf : pf4Aux A b a c d = -pf4Aux A a b c d := by unfold pf4Aux; rw [hA.2 a b]; ring
    rw [hpf]; ring
  have h3 : ((A.submatrix ![r0, a, b, c, d] ![0, a, b, c, d]).submatrix
      (3 : Fin 5).succAbove Fin.succ).det = pf4Aux A r0 a b d * pf4Aux A a b c d := by
    have heq : (A.submatrix ![r0, a, b, c, d] ![0, a, b, c, d]).submatrix
        (3 : Fin 5).succAbove Fin.succ =
        (A.submatrix ![r0, a, b, d] ![c, a, b, d]).submatrix id
          ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2 : Equiv.Perm (Fin 4)) : Fin 4 → Fin 4) := by
      rw [Matrix.submatrix_submatrix, Matrix.submatrix_submatrix]
      congr 1 <;> (ext i; fin_cases i <;> rfl)
    rw [heq, Matrix.det_permute', map_mul,
      Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 4) ≠ 2)]
    simp only [mul_neg, neg_neg, mul_one, Units.val_one, Int.cast_one, one_mul,
      det_cross4_aux hA r0 c a b d]
    have hpf : pf4Aux A c a b d = pf4Aux A a b c d := by unfold pf4Aux; rw [hA.2 a c, hA.2 b c]; ring
    rw [hpf]
  have h4 : ((A.submatrix ![r0, a, b, c, d] ![0, a, b, c, d]).submatrix
      (4 : Fin 5).succAbove Fin.succ).det = pf4Aux A r0 a b c * pf4Aux A a b c d := by
    have heq : (A.submatrix ![r0, a, b, c, d] ![0, a, b, c, d]).submatrix
        (4 : Fin 5).succAbove Fin.succ =
        (A.submatrix ![r0, a, b, c] ![d, a, b, c]).submatrix id
          ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3 : Equiv.Perm (Fin 4)) : Fin 4 → Fin 4) := by
      rw [Matrix.submatrix_submatrix, Matrix.submatrix_submatrix]
      congr 1 <;> (ext i; fin_cases i <;> rfl)
    rw [heq, Matrix.det_permute', map_mul, map_mul,
      Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by norm_num) : (2 : Fin 4) ≠ 3)]
    simp only [mul_neg, neg_mul, neg_neg, mul_one, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, det_cross4_aux hA r0 d a b c]
    have hpf : pf4Aux A d a b c = -pf4Aux A a b c d := by
      unfold pf4Aux; rw [hA.2 a d, hA.2 b d, hA.2 c d]; ring
    rw [hpf]; ring
  have hd4 : (![r0, a, b, c, d] : Fin 5 → Fin 6) 4 = d := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Matrix.submatrix_apply, hd4,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons,
    h0, h1, h2, h3, h4, hA.2 0 r0, hA.2 0 a, hA.2 0 b, hA.2 0 c, hA.2 0 d]
  norm_num
  ring

theorem IsAlternating.det_eq_pfaffian_sq_six {R : Type*} [CommRing R]
    {A : Matrix (Fin 6) (Fin 6) R} (hA : A.IsAlternating) :
    A.det = A.pfaffian ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_six]
  have hpf6 : A.pfaffian =
      A 0 1 * pf4Aux A 2 3 4 5 - A 0 2 * pf4Aux A 1 3 4 5 +
      A 0 3 * pf4Aux A 1 2 4 5 - A 0 4 * pf4Aux A 1 2 3 5 +
      A 0 5 * pf4Aux A 1 2 3 4 := by
    rw [pfaffian_six]; simp only [pfaffian_submatrix_four, pf4Aux]
  have hc1 : (A.submatrix Fin.succ (1 : Fin 6).succAbove).det =
      -(pf4Aux A 2 3 4 5) * A.pfaffian := by
    have heq : A.submatrix Fin.succ (1 : Fin 6).succAbove =
        A.submatrix ![1, 2, 3, 4, 5] ![0, 2, 3, 4, 5] := by
      congr 1 <;> (ext i; fin_cases i <;> rfl)
    rw [heq, det_sub5_col0_factor hA 1 2 3 4 5, hpf6]
  have hc2 : (A.submatrix Fin.succ (2 : Fin 6).succAbove).det =
      -(pf4Aux A 1 3 4 5) * A.pfaffian := by
    have heq : A.submatrix Fin.succ (2 : Fin 6).succAbove =
        (A.submatrix ![2, 1, 3, 4, 5] ![0, 1, 3, 4, 5]).submatrix
          (Equiv.swap (0 : Fin 5) 1 : Equiv.Perm (Fin 5)) id := by
      rw [Matrix.submatrix_submatrix]; congr 1 <;> (ext i; fin_cases i <;> rfl)
    rw [heq, Matrix.det_permute,
      Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 5) ≠ 1)]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
      det_sub5_col0_factor hA 2 1 3 4 5, hpf6]
    have hp1 : pf4Aux A 2 1 4 5 = -pf4Aux A 1 2 4 5 := by unfold pf4Aux; rw [hA.2 1 2]; ring
    have hp2 : pf4Aux A 2 1 3 5 = -pf4Aux A 1 2 3 5 := by unfold pf4Aux; rw [hA.2 1 2]; ring
    have hp3 : pf4Aux A 2 1 3 4 = -pf4Aux A 1 2 3 4 := by unfold pf4Aux; rw [hA.2 1 2]; ring
    rw [hp1, hp2, hp3]; ring
  have hc3 : (A.submatrix Fin.succ (3 : Fin 6).succAbove).det =
      -(pf4Aux A 1 2 4 5) * A.pfaffian := by
    have heq : A.submatrix Fin.succ (3 : Fin 6).succAbove =
        (A.submatrix ![3, 1, 2, 4, 5] ![0, 1, 2, 4, 5]).submatrix
          ((Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2 : Equiv.Perm (Fin 5)) : Fin 5 → Fin 5) id := by
      rw [Matrix.submatrix_submatrix]; congr 1 <;> (ext i; fin_cases i <;> rfl)
    rw [heq, Matrix.det_permute, map_mul,
      Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 5) ≠ 2)]
    simp only [mul_neg, neg_neg, mul_one, Units.val_one, Int.cast_one, one_mul,
      det_sub5_col0_factor hA 3 1 2 4 5, hpf6]
    have hp1 : pf4Aux A 3 2 4 5 = -pf4Aux A 2 3 4 5 := by unfold pf4Aux; rw [hA.2 2 3]; ring
    have hp2 : pf4Aux A 3 1 2 5 = pf4Aux A 1 2 3 5 := by unfold pf4Aux; rw [hA.2 1 3, hA.2 2 3]; ring
    have hp3 : pf4Aux A 3 1 2 4 = pf4Aux A 1 2 3 4 := by unfold pf4Aux; rw [hA.2 1 3, hA.2 2 3]; ring
    have hp4 : pf4Aux A 3 1 4 5 = -pf4Aux A 1 3 4 5 := by unfold pf4Aux; rw [hA.2 1 3]; ring
    rw [hp1, hp2, hp3, hp4]; ring
  have hc4 : (A.submatrix Fin.succ (4 : Fin 6).succAbove).det =
      -(pf4Aux A 1 2 3 5) * A.pfaffian := by
    have heq : A.submatrix Fin.succ (4 : Fin 6).succAbove =
        (A.submatrix ![4, 1, 2, 3, 5] ![0, 1, 2, 3, 5]).submatrix
          ((Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3 : Equiv.Perm (Fin 5)) : Fin 5 → Fin 5) id := by
      rw [Matrix.submatrix_submatrix]; congr 1 <;> (ext i; fin_cases i <;> rfl)
    rw [heq, Matrix.det_permute, map_mul, map_mul,
      Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 5) ≠ 2),
      Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by norm_num) : (2 : Fin 5) ≠ 3)]
    simp only [mul_neg, neg_mul, neg_neg, mul_one, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, det_sub5_col0_factor hA 4 1 2 3 5, hpf6]
    have hp1 : pf4Aux A 4 2 3 5 = pf4Aux A 2 3 4 5 := by unfold pf4Aux; rw [hA.2 2 4, hA.2 3 4]; ring
    have hp2 : pf4Aux A 4 1 3 5 = pf4Aux A 1 3 4 5 := by unfold pf4Aux; rw [hA.2 1 4, hA.2 3 4]; ring
    have hp3 : pf4Aux A 4 1 2 3 = -pf4Aux A 1 2 3 4 := by
      unfold pf4Aux; rw [hA.2 1 4, hA.2 2 4, hA.2 3 4]; ring
    have hp4 : pf4Aux A 4 1 2 5 = pf4Aux A 1 2 4 5 := by unfold pf4Aux; rw [hA.2 1 4, hA.2 2 4]; ring
    rw [hp1, hp2, hp3, hp4]; ring
  have hc5 : (A.submatrix Fin.succ (5 : Fin 6).succAbove).det =
      -(pf4Aux A 1 2 3 4) * A.pfaffian := by
    have heq : A.submatrix Fin.succ (5 : Fin 6).succAbove =
        (A.submatrix ![5, 1, 2, 3, 4] ![0, 1, 2, 3, 4]).submatrix
          ((Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4 : Equiv.Perm (Fin 5)) : Fin 5 → Fin 5) id := by
      rw [Matrix.submatrix_submatrix]; congr 1 <;> (ext i; fin_cases i <;> rfl)
    rw [heq, Matrix.det_permute, map_mul, map_mul, map_mul,
      Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 5) ≠ 2),
      Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by norm_num) : (2 : Fin 5) ≠ 3),
      Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by norm_num) : (3 : Fin 5) ≠ 4)]
    simp only [mul_neg, neg_mul, neg_neg, mul_one, Units.val_one, Int.cast_one, one_mul,
      det_sub5_col0_factor hA 5 1 2 3 4, hpf6]
    have hp1 : pf4Aux A 5 2 3 4 = -pf4Aux A 2 3 4 5 := by
      unfold pf4Aux; rw [hA.2 2 5, hA.2 3 5, hA.2 4 5]; ring
    have hp2 : pf4Aux A 5 1 3 4 = -pf4Aux A 1 3 4 5 := by
      unfold pf4Aux; rw [hA.2 1 5, hA.2 3 5, hA.2 4 5]; ring
    have hp3 : pf4Aux A 5 1 2 4 = -pf4Aux A 1 2 4 5 := by
      unfold pf4Aux; rw [hA.2 1 5, hA.2 2 5, hA.2 4 5]; ring
    have hp4 : pf4Aux A 5 1 2 3 = -pf4Aux A 1 2 3 5 := by
      unfold pf4Aux; rw [hA.2 1 5, hA.2 2 5, hA.2 3 5]; ring
    rw [hp1, hp2, hp3, hp4]; ring
  rw [hA.1 0, hc1, hc2, hc3, hc4, hc5, hpf6]
  norm_num
  ring

theorem IsAlternating.det_eq_zero_iff_pfaffian_eq_zero_two {R : Type*} [CommRing R] [IsDomain R]
    {A : Matrix (Fin 2) (Fin 2) R} (hA : A.IsAlternating) :
    A.det = 0 ↔ A.pfaffian = 0 := by
  rw [hA.det_eq_pfaffian_sq_two, sq_eq_zero_iff]

theorem IsAlternating.det_eq_zero_iff_pfaffian_eq_zero_four {R : Type*} [CommRing R] [IsDomain R]
    {A : Matrix (Fin 4) (Fin 4) R} (hA : A.IsAlternating) :
    A.det = 0 ↔ A.pfaffian = 0 := by
  rw [hA.det_eq_pfaffian_sq_four, sq_eq_zero_iff]

theorem IsAlternating.det_eq_zero_iff_pfaffian_eq_zero_six {R : Type*} [CommRing R] [IsDomain R]
    {A : Matrix (Fin 6) (Fin 6) R} (hA : A.IsAlternating) :
    A.det = 0 ↔ A.pfaffian = 0 := by
  rw [hA.det_eq_pfaffian_sq_six, sq_eq_zero_iff]

end Matrix
