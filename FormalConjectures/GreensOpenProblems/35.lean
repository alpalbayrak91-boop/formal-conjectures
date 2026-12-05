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
# Ben Green's Open Problem 35

Estimate the infimum of the $L^p$ norm of the self-convolution of a nonnegative integrable
function supported on $[0,1]$ with total integral $1$.

We model a function `f : [0,1] → ℝ≥0` as a function `f : ℝ → ℝ` that is nonnegative, integrable,
supported on `[0,1]`, and has total integral `1`.

*References:*
- [Ben Green's Open Problem 35](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.35)
- [Gr01](https://people.maths.ox.ac.uk/greenbj/papers/number-of-squares-and-Bh%5Bg%5D.pdf)
  B. J. Green, *The number of squares and $B_h[g]$-sets*, Acta Arith. 100 (2001), no. 4, 365-390.
- [CS17](https://arxiv.org/abs/1403.7988)
  A. Cloninger and S. Steinerberger, *On suprema of autoconvolutions with an application to Sidon
  sets*, Proc. Amer. Math. Soc. 145 (2017), no. 8, 3191-3200.
- [MV10](https://arxiv.org/abs/0907.1379)
  M. Matolcsi and C. Vinuesa, *Improved bounds on the supremum of autoconvolutions*,
  J. Math. Anal. Appl. 372 (2010), 439-447.
- [AE25](https://arxiv.org/abs/2506.13131)
  A. Novikov et al., *AlphaEvolve: A coding agent for scientific and algorithmic discovery*,
  arXiv:2506.13131 (2025), Appendix B.1.
- [GGTW25](https://arxiv.org/abs/2511.02864)
  B. Georgiev, J. Gómez-Serrano, T. Tao and A. Z. Wagner, *Mathematical exploration and discovery
  at scale*, arXiv:2511.02864 (2025), Section 6.2.
- [YD26](https://arxiv.org/abs/2601.16175)
  M. Yuksekgonul et al., *Learning to Discover at Test Time*, arXiv:2601.16175 (2026).

The constants of [CS17], [MV10], [AE25], [GGTW25] and [YD26] are stated for functions supported on
$[-1/4, 1/4]$; rescaling to $[0, 1]$ halves them.
-/

@[expose] public section

namespace Green35

open MeasureTheory
open scoped Convolution ENNReal

/-- A nonnegative integrable function on $[0,1]$ with total integral $1$. -/
def IsUnitIntervalDensity (f : ℝ → ℝ) : Prop :=
  Integrable f ∧ (∀ x, 0 ≤ f x) ∧ Function.support f ⊆ .Icc (0 : ℝ) 1 ∧ ∫ x, f x = 1

/-- The infimum of $\|f \ast f\|_p$ over unit-interval densities. -/
noncomputable def c (p : ℝ≥0∞) : ℝ≥0∞ :=
  sInf { r | ∃ f, IsUnitIntervalDensity f ∧ r = eLpNorm (f ⋆ f) p }

def green_35.lower.answer : ℝ≥0∞ → ℝ≥0∞ := sorry

/-- Lower bound for $c(p)$ for $1 < p \le \infty$, improving the known value $\sqrt{4/7}$ at
$p = 2$ or the known value $0.64$ at $p = \infty$. -/
@[category research open, question value, AMS 26 28 42]
theorem green_35.lower :
    (∀ p, 1 < p → green_35.lower.answer p ≤ c p) ∧
      (ENNReal.ofReal (Real.sqrt (4 / 7)) < green_35.lower.answer 2 ∨
        0.64 < green_35.lower.answer ∞) := by
  sorry

noncomputable def green_35.upper.answer : ℝ≥0∞ → ℝ≥0∞ :=
  fun p ↦ if p = ∞ then 0.7515 else ⊤

/-- Upper bound for $c(p)$ for $1 < p \le \infty$. The TTT-Discover construction gives
$c(\infty) \le 0.751435$ after rescaling to $[0,1]$ [YD26].
The answer is informative only at $p = \infty$ and is `⊤` otherwise. -/
@[category research solved, question value, AMS 26 28 42]
theorem green_35.upper :
    (∀ p, 1 < p → c p ≤ green_35.upper.answer p) ∧ green_35.upper.answer ∞ < 0.7516 := by
  sorry

/-  Known bounds and comparisons. -/
namespace variants

/-- Lower bound for $c(2)$ from Green's first paper ([Gr01]); the constant is `sqrt(4/7)` (about 0.7559). -/
@[category research solved, AMS 26 28 42]
theorem c_2_lower : ENNReal.ofReal (Real.sqrt (4 / 7)) ≤ c 2 := by
  sorry

/-- Best-known lower bound for $c(\infty)$ due to Cloninger and Steinerberger ([CS17]). -/
@[category research solved, AMS 26 28 42]
theorem c_inf_lower : 0.64 ≤ c ∞ := by
  sorry

/-- Upper bound for $c(\infty)$ due to Matolcsi and Vinuesa ([MV10]); their step function has
autoconvolution supremum $1.50972\ldots$, which rescales to $0.75486\ldots$. -/
@[category research solved, AMS 26 28 42]
theorem c_inf_upper : c ∞ ≤ 0.7549 := by
  sorry

/-- Upper bound for $c(\infty)$ found by AlphaEvolve ([AE25]) and recorded in Green's 2025
update; the step function there has autoconvolution supremum at most $1.5053$, which rescales to
$0.75265$. -/
@[category research solved, AMS 26 28 42]
theorem c_inf_upper_ae25 : c ∞ ≤ 0.75265 := by
  sorry

/-- Best-known upper bound for $c(\infty)$ ([GGTW25], §6.2): a step function with autoconvolution
supremum at most $1.5032$, which rescales to $0.7516$. -/
@[category research solved, AMS 26 28 42]
theorem c_inf_upper_ggtw25 : c ∞ ≤ 0.7516 := by
  sorry

/-- For a nonnegative integrable function with integral 1, the lintegral of its enorm is 1. -/
@[category API, AMS 26 28 42]
private lemma lintegral_enorm_eq_one_of_integral_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} (hg_int : Integrable g μ)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_integral : ∫ x, g x ∂μ = 1) :
    ∫⁻ x, ‖g x‖ₑ ∂μ = 1 := by
  have h1 : ENNReal.ofReal (∫ x, g x ∂μ) = ∫⁻ x, ENNReal.ofReal (g x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nonneg)
  rw [hg_integral, ENNReal.ofReal_one] at h1
  rw [h1]
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm, Real.norm_of_nonneg (hg_nonneg x)]

/-- For any a.e. strongly measurable function `g` with `∫⁻ x, ‖g x‖ₑ ∂μ = 1`,
`(eLpNorm g 2 μ) ^ 2 ≤ eLpNorm g ∞ μ`. -/
@[category API, AMS 26 28 42]
private lemma eLpNorm_two_sq_le_top_of_lintegral_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} (hg_meas : AEStronglyMeasurable g μ)
    (hg_lintegral : ∫⁻ x, ‖g x‖ₑ ∂μ = 1) :
    (eLpNorm g 2 μ) ^ 2 ≤ eLpNorm g ∞ μ := by
  have h_eLp2_sq : (eLpNorm g 2 μ) ^ 2 = ∫⁻ x, ‖g x‖ₑ * ‖g x‖ₑ ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    have hmul : (1 / (2 : ℝ)) * (2 : ℝ) = 1 := by norm_num
    rw [hmul, ENNReal.rpow_one]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.rpow_two, sq]
  have h_ae : ∀ᵐ x ∂μ, ‖g x‖ₑ * ‖g x‖ₑ ≤ ‖g x‖ₑ * eLpNorm g ∞ μ := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx
    rw [eLpNorm_exponent_top]
    exact mul_le_mul_of_nonneg_left hx zero_le
  rw [h_eLp2_sq]
  calc
    ∫⁻ x, ‖g x‖ₑ * ‖g x‖ₑ ∂μ
      ≤ ∫⁻ x, ‖g x‖ₑ * eLpNorm g ∞ μ ∂μ := lintegral_mono_ae h_ae
    _ = (∫⁻ x, ‖g x‖ₑ ∂μ) * eLpNorm g ∞ μ :=
        lintegral_mul_const'' (f := fun x => ‖g x‖ₑ) (eLpNorm g ∞ μ) hg_meas.enorm
    _ = eLpNorm g ∞ μ := by rw [hg_lintegral, one_mul]

/-- For any unit-interval density `f`, its self-convolution satisfies
`(eLpNorm (f ⋆ f) 2) ^ 2 ≤ eLpNorm (f ⋆ f) ∞`. -/
@[category API, AMS 26 28 42]
private lemma eLpNorm_two_sq_le_top_of_density {f : ℝ → ℝ} (hf : IsUnitIntervalDensity f) :
    (eLpNorm (f ⋆ f) 2) ^ 2 ≤ eLpNorm (f ⋆ f) ∞ := by
  rcases hf with ⟨hf_int, hf_nonneg, _hf_supp, hf_eq⟩
  have hg_nonneg : ∀ x, 0 ≤ (f ⋆ f) x := fun x =>
    integral_nonneg fun t => mul_nonneg (hf_nonneg t) (hf_nonneg (x - t))
  have hg_int : Integrable (f ⋆ f) :=
    hf_int.integrable_convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) hf_int
  have hg_integral : ∫ x, (f ⋆ f) x = 1 := by
    rw [integral_convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) hf_int hf_int, hf_eq]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_one]
  have hg_lintegral : ∫⁻ x, ‖(f ⋆ f) x‖ₑ = 1 :=
    lintegral_enorm_eq_one_of_integral_one hg_int hg_nonneg hg_integral
  exact eLpNorm_two_sq_le_top_of_lintegral_one hg_int.aestronglyMeasurable hg_lintegral

/-- A comparison bound from Young's inequality. -/
@[category textbook, AMS 26 28 42]
theorem c_inf_lower_young : (c 2) ^ 2 ≤ c ∞ := by
  refine le_sInf ?_
  rintro r ⟨f, hf, rfl⟩
  have hle : c 2 ≤ eLpNorm (f ⋆ f) 2 := sInf_le ⟨f, hf, rfl⟩
  exact (pow_le_pow_left' hle 2).trans (eLpNorm_two_sq_le_top_of_density hf)

end variants

end Green35
