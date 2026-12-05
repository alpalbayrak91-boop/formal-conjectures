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

public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.Antichain
public import Mathlib.Order.Cover
public import Mathlib.Order.Minimal

/-!
# Antichain Boundaries of Monotone Boolean Valuations

This file provides `Finset.IsAntichain` (lifting `_root_.IsAntichain` from `Set α` to `Finset α`)
and formalizes the minimal-true / maximal-false boundary `MonotoneBool.boundary` of a Boolean
valuation `f : α → Bool` on a partial order `α`, proving the cover-edge reduction theorem:
in any strongly atomic partial order (and hence unconditionally in every finite partial order),
the boundary of a monotone Boolean function is an antichain if and only if no maximal false
element is covered (`⋖`) by a minimal true element.
-/

@[expose] public section

/-- A `Finset` is an antichain with respect to `r` if its underlying `Set` is an antichain. -/
def Finset.IsAntichain {α : Type*} (r : α → α → Prop) (s : Finset α) : Prop :=
  _root_.IsAntichain r (s : Set α)

@[simp]
theorem Finset.coe_isAntichain {α : Type*} {r : α → α → Prop} {s : Finset α} :
    _root_.IsAntichain r (s : Set α) ↔ s.IsAntichain r := Iff.rfl

namespace MonotoneBool

section PartialOrder

variable {α : Type*} [PartialOrder α]

/-- A Boolean valuation `f : α → Bool` is monotone if `x ≤ y` and `f x = true` imply `f y = true`. -/
def IsMonotone (f : α → Bool) : Prop :=
  ∀ ⦃x y : α⦄, x ≤ y → f x = true → f y = true

theorem isMonotone_iff_monotone {f : α → Bool} : IsMonotone f ↔ Monotone f := by
  constructor
  · intro hf x y hxy
    cases hfx : f x
    · exact Bool.false_le (f y)
    · rw [hf hxy hfx]
  · intro hf x y hxy hfx
    have hle : true ≤ f y := hfx ▸ hf hxy
    cases hfy : f y
    · rw [hfy] at hle
      exact False.elim (Bool.noConfusion (le_antisymm hle (Bool.false_le true)))
    · rfl

/-- Minimal true points of `f : α → Bool`. -/
def minTrue (f : α → Bool) : Set α :=
  {y | Minimal (fun z => f z = true) y}

/-- Maximal false points of `f : α → Bool`. -/
def maxFalse (f : α → Bool) : Set α :=
  {x | Maximal (fun z => f z = false) x}

/-- The boundary `B(f) = minTrue f ∪ maxFalse f` of `f : α → Bool`. -/
def boundary (f : α → Bool) : Set α :=
  minTrue f ∪ maxFalse f

@[simp]
theorem mem_minTrue_iff {f : α → Bool} {y : α} :
    y ∈ minTrue f ↔ Minimal (fun z => f z = true) y := Iff.rfl

@[simp]
theorem mem_maxFalse_iff {f : α → Bool} {x : α} :
    x ∈ maxFalse f ↔ Maximal (fun z => f z = false) x := Iff.rfl

theorem isAntichain_minTrue (f : α → Bool) : IsAntichain (· ≤ ·) (minTrue f) := by
  intro u hu v hv huv hle
  exact huv (Minimal.eq_of_le (mem_minTrue_iff.mp hv) (mem_minTrue_iff.mp hu).prop hle)

theorem isAntichain_maxFalse (f : α → Bool) : IsAntichain (· ≤ ·) (maxFalse f) := by
  intro u hu v hv huv hle
  exact huv (Maximal.eq_of_le (mem_maxFalse_iff.mp hu) (mem_maxFalse_iff.mp hv).prop hle)

theorem not_le_of_mem_minTrue_of_mem_maxFalse {f : α → Bool} (hf : IsMonotone f)
    {y x : α} (hy : y ∈ minTrue f) (hx : x ∈ maxFalse f) : ¬ y ≤ x := by
  intro hyx
  have hfx : f x = true := hf hyx (mem_minTrue_iff.mp hy).prop
  rw [(mem_maxFalse_iff.mp hx).prop] at hfx
  exact Bool.noConfusion hfx

/-- Cover-edge reduction in any strongly atomic partial order: the boundary `boundary f` of a
monotone Boolean valuation `f` is an antichain if and only if no `x ∈ maxFalse f` is covered by
any `y ∈ minTrue f`. -/
theorem isAntichain_boundary_iff_forall_not_covBy [IsStronglyAtomic α]
    {f : α → Bool} (hf : IsMonotone f) :
    IsAntichain (· ≤ ·) (boundary f) ↔
      ∀ x ∈ maxFalse f, ∀ y ∈ minTrue f, ¬ (x ⋖ y) := by
  constructor
  · intro hanti x hx y hy hcov
    exact hanti (Or.inr hx) (Or.inl hy) hcov.ne hcov.le
  · intro hnocov u hu v hv huv hle
    have hlt : u < v := lt_of_le_of_ne hle huv
    rcases hu with hu_min | hu_max
    · rcases hv with hv_min | hv_max
      · exact isAntichain_minTrue f hu_min hv_min huv hle
      · exact not_le_of_mem_minTrue_of_mem_maxFalse hf hu_min hv_max hle
    · rcases hv with hv_min | hv_max
      · rcases exists_covBy_le_of_lt hlt with ⟨z, hcov_uz, hzy⟩
        have hfz_ne_false : f z ≠ false := by
          intro hfz
          exact hcov_uz.ne (Maximal.eq_of_le (mem_maxFalse_iff.mp hu_max) hfz hcov_uz.le)
        have hfz_true : f z = true := Bool.eq_true_of_not_eq_false hfz_ne_false
        have hzv : z = v := Minimal.eq_of_le (mem_minTrue_iff.mp hv_min) hfz_true hzy
        rw [hzv] at hcov_uz
        exact hnocov u hu_max v hv_min hcov_uz
      · exact isAntichain_maxFalse f hu_max hv_max huv hle

end PartialOrder

section FinitePoset

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableLT α]

/-- Minimal true points of `f` as a `Finset`. -/
def minTrueFinset (f : α → Bool) : Finset α :=
  Finset.univ.filter fun y => f y = true ∧ ∀ z : α, z < y → f z = false

/-- Maximal false points of `f` as a `Finset`. -/
def maxFalseFinset (f : α → Bool) : Finset α :=
  Finset.univ.filter fun x => f x = false ∧ ∀ z : α, x < z → f z = true

/-- Boundary `B(f)` as a `Finset`. -/
def boundaryFinset (f : α → Bool) : Finset α :=
  minTrueFinset f ∪ maxFalseFinset f

@[simp]
theorem mem_minTrueFinset_iff {f : α → Bool} {y : α} :
    y ∈ minTrueFinset f ↔ y ∈ minTrue f := by
  simp only [minTrueFinset, Finset.mem_filter, Finset.mem_univ, true_and, mem_minTrue_iff,
    minimal_iff]
  constructor
  · rintro ⟨hy, hlt⟩
    refine ⟨hy, fun z hz hzy => ?_⟩
    by_contra hne
    have hz_false : f z = false := hlt z (lt_of_le_of_ne hzy (Ne.symm hne))
    rw [hz] at hz_false
    exact Bool.noConfusion hz_false
  · rintro ⟨hy, hmin⟩
    refine ⟨hy, fun z hzy => ?_⟩
    by_contra hz_not_false
    have hz_true : f z = true := Bool.eq_true_of_not_eq_false hz_not_false
    exact hzy.ne (hmin hz_true hzy.le).symm

@[simp]
theorem mem_maxFalseFinset_iff {f : α → Bool} {x : α} :
    x ∈ maxFalseFinset f ↔ x ∈ maxFalse f := by
  simp only [maxFalseFinset, Finset.mem_filter, Finset.mem_univ, true_and, mem_maxFalse_iff,
    maximal_iff]
  constructor
  · rintro ⟨hx, hlt⟩
    refine ⟨hx, fun z hz hxz => ?_⟩
    by_contra hne
    have hz_true : f z = true := hlt z (lt_of_le_of_ne hxz hne)
    rw [hz] at hz_true
    exact Bool.noConfusion hz_true
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, fun z hxz => ?_⟩
    by_contra hz_not_true
    have hz_false : f z = false := Bool.eq_false_iff.mpr hz_not_true
    exact hxz.ne (hmax hz_false hxz.le)

@[simp]
theorem coe_boundaryFinset (f : α → Bool) :
    (boundaryFinset f : Set α) = boundary f := by
  ext u
  simp [boundaryFinset, boundary]

/-- Unconditional `Finset.IsAntichain` cover-edge equivalence on any finite partial order: the
boundary `boundaryFinset f` of a monotone Boolean function is an antichain if and only if no
`x ∈ maxFalseFinset f` is covered by any `y ∈ minTrueFinset f`. -/
theorem finset_isAntichain_boundaryFinset_iff_forall_not_covBy
    {f : α → Bool} (hf : IsMonotone f) :
    (boundaryFinset f).IsAntichain (· ≤ ·) ↔
      ∀ x ∈ maxFalseFinset f, ∀ y ∈ minTrueFinset f, ¬ (x ⋖ y) := by
  have : WellFoundedLT α := Finite.to_wellFoundedLT
  rw [← Finset.coe_isAntichain, coe_boundaryFinset,
      isAntichain_boundary_iff_forall_not_covBy hf]
  simp only [mem_maxFalseFinset_iff, mem_minTrueFinset_iff]

end FinitePoset

end MonotoneBool
