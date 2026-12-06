/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul

/-!
# Convolution spreads out the measure

Talagrand, *Spin Glasses*, Section 4.5, proof of Proposition 4.5.11: if `ν = μ ∗ γ` and the noise
`γ` does not move the mean of `g` except by a constant (`∫ g (x + y) dγ(y) = g x + C`), then the
centred moments of `g` under `μ` are at most those under `ν`, by Jensen's inequality in `γ`.

* `MeasureTheory.integral_comp_add_le_integral_conv`: `∫ φ (g x + C) dμ ≤ ∫ φ ∘ g d(μ ∗ γ)` for
  `g` valued in a real Banach space and convex, continuous `φ ≥ 0` (`μ` any s-finite measure).
* `MeasureTheory.integral_integral_sub_pow_le_integral_integral_conv`: for random measures `μ ω`,
  `E ∫ (g - E ∫ g dμ)^(2k) dμ ≤ E ∫ (g - E ∫ g d(μ ∗ γ))^(2k) d(μ ∗ γ)`.
* `MeasureTheory.Measure.conv_prod_conv` (additive form of `Measure.mconv_prod_mconv`):
  `(μ₁ ∗ ν₁) ⊗ (μ₂ ∗ ν₂) = (μ₁ ⊗ μ₂) ∗ (ν₁ ⊗ ν₂)` for measures on two monoids, so two independent
  smoothed replicas are one smoothed pair.
-/

@[expose] public section

open MeasureTheory Set

namespace MeasureTheory

/-- **The convolution of products is the product of convolutions:** for measures on two monoids,
`(μ₁ ∗ₘ ν₁) ⊗ (μ₂ ∗ₘ ν₂) = (μ₁ ⊗ μ₂) ∗ₘ (ν₁ ⊗ ν₂)` on the product monoid. -/
@[to_additive conv_prod_conv
/-- **The convolution of products is the product of convolutions:** for measures
on two additive monoids, `(μ₁ ∗ ν₁) ⊗ (μ₂ ∗ ν₂) = (μ₁ ⊗ μ₂) ∗ (ν₁ ⊗ ν₂)` on the product. -/]
theorem Measure.mconv_prod_mconv {M N : Type*} [Monoid M] [Monoid N] {mM : MeasurableSpace M}
    {mN : MeasurableSpace N} [MeasurableMul₂ M] [MeasurableMul₂ N] (μ₁ ν₁ : Measure M)
    (μ₂ ν₂ : Measure N) [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂] :
    (μ₁ ∗ₘ ν₁).prod (μ₂ ∗ₘ ν₂) = (μ₁.prod μ₂) ∗ₘ (ν₁.prod ν₂) := by
  have he := measurePreserving_prodProdProdComm μ₁ μ₂ ν₁ ν₂
  simp only [Measure.mconv]
  rw [Measure.map_prod_map _ _ measurable_mul measurable_mul, ← he.map_eq,
    Measure.map_map (by fun_prop) he.measurable]
  rfl

variable {M : Type*} [AddMonoid M] {mM : MeasurableSpace M} [MeasurableAdd₂ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Convolution spreads out the measure (Jensen's inequality in the noise).** Let `μ` be an
s-finite measure and `γ` a probability measure (only `γ` is averaged over), `g` valued in a real
Banach space `E` with `y ↦ g (x + y)` `γ`-integrable and `∫ g (x + y) dγ(y) = g x + C` for every
`x`, and `φ : E → ℝ`, `φ ≥ 0`, convex and continuous with `φ ∘ g` `μ ∗ γ`-integrable. Then
`∫ φ (g x + C) dμ ≤ ∫ φ ∘ g d(μ ∗ γ)`. -/
theorem integral_comp_add_le_integral_conv {μ γ : Measure M} [SFinite μ]
    [IsProbabilityMeasure γ] {g : M → E} {C : E} {φ : E → ℝ} (hφ : ConvexOn ℝ univ φ)
    (hφc : Continuous φ) (hφ0 : ∀ t, 0 ≤ φ t) (hgi : ∀ x, Integrable (fun y => g (x + y)) γ)
    (hmean : ∀ x, ∫ y, g (x + y) ∂γ = g x + C) (hφg : Integrable (fun z => φ (g z)) (μ ∗ γ)) :
    ∫ x, φ (g x + C) ∂μ ≤ ∫ z, φ (g z) ∂(μ ∗ γ) := by
  rw [integral_conv hφg]
  obtain ⟨hae, hint⟩ := (integrable_conv_iff hφg.1).1 hφg
  have hint' : Integrable (fun x => ∫ y, φ (g (x + y)) ∂γ) μ :=
    hint.congr (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y =>
      Real.norm_of_nonneg (hφ0 _)))
  refine integral_mono_of_nonneg (ae_of_all _ fun x => hφ0 _) hint' ?_
  filter_upwards [hae] with x hx
  rw [← hmean x]
  exact hφ.map_integral_le hφc.continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _)
    (hgi x) hx

/-- **The mean moves by `C`.** For `g` valued in a real Banach space, if
`∫ g (x + y) dγ(y) = g x + C` for every `x` and `g` is `μ ∗ γ`-integrable, then `g` is
`μ`-integrable and `∫ g d(μ ∗ γ) = ∫ g dμ + C`. -/
theorem integral_conv_eq_integral_add {μ γ : Measure M} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure γ] {g : M → E} {C : E}
    (hmean : ∀ x, ∫ y, g (x + y) ∂γ = g x + C) (hg : Integrable g (μ ∗ γ)) :
    Integrable g μ ∧ ∫ z, g z ∂(μ ∗ γ) = ∫ x, g x ∂μ + C := by
  obtain ⟨-, hint⟩ := (integrable_conv_iff hg.1).1 hg
  have hF : AEStronglyMeasurable (fun p : M × M => g (p.1 + p.2)) (μ.prod γ) :=
    hg.1.comp_aemeasurable (by fun_prop)
  have hgC : Integrable (fun x => g x + C) μ := by
    refine hint.mono' ((hF.integral_prod_right').congr (ae_of_all _ fun x => hmean x))
      (ae_of_all _ fun x => ?_)
    rw [← hmean x]
    exact norm_integral_le_integral_norm _
  have hgμ : Integrable g μ :=
    (hgC.sub (integrable_const C)).congr (ae_of_all _ fun x => by simp)
  refine ⟨hgμ, ?_⟩
  rw [integral_conv hg]
  simp_rw [hmean]
  rw [integral_add hgμ (integrable_const C)]
  simp

/-- **Centred moments decrease under convolution.** For random probability measures `μ ω`, a
probability measure `γ` with `y ↦ g (x + y)` integrable and `∫ g (x + y) dγ(y) = g x + C` for every
`x`, and `k : ℕ`:
`E ∫ (g - E ∫ g dμ)^(2k) dμ ≤ E ∫ (g - E ∫ g d(μ ∗ γ))^(2k) d(μ ∗ γ)`,
provided `g` and the power are `μ ω ∗ γ`-integrable and their disorder averages are integrable. -/
theorem integral_integral_sub_pow_le_integral_integral_conv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (μ : Ω → Measure M) [∀ ω, IsProbabilityMeasure (μ ω)]
    (γ : Measure M) [IsProbabilityMeasure γ] {g : M → ℝ} {C : ℝ}
    (hgi : ∀ x, Integrable (fun y => g (x + y)) γ) (hmean : ∀ x, ∫ y, g (x + y) ∂γ = g x + C)
    (hg : ∀ ω, Integrable g (μ ω ∗ γ)) (hP : Integrable (fun ω => ∫ z, g z ∂(μ ω ∗ γ)) P) (k : ℕ)
    (hgk : ∀ ω, Integrable (fun z => (g z - ∫ ω', ∫ y, g y ∂(μ ω' ∗ γ) ∂P) ^ (2 * k)) (μ ω ∗ γ))
    (hPk : Integrable
      (fun ω => ∫ z, (g z - ∫ ω', ∫ y, g y ∂(μ ω' ∗ γ) ∂P) ^ (2 * k) ∂(μ ω ∗ γ)) P) :
    ∫ ω, ∫ x, (g x - ∫ ω', ∫ y, g y ∂μ ω' ∂P) ^ (2 * k) ∂μ ω ∂P ≤
      ∫ ω, ∫ z, (g z - ∫ ω', ∫ y, g y ∂(μ ω' ∗ γ) ∂P) ^ (2 * k) ∂(μ ω ∗ γ) ∂P := by
  set c := ∫ ω', ∫ y, g y ∂(μ ω' ∗ γ) ∂P with hc
  have hc' : ∫ ω', ∫ y, g y ∂μ ω' ∂P = c - C := by
    have e : (fun ω => ∫ y, g y ∂μ ω) = fun ω => ∫ z, g z ∂(μ ω ∗ γ) - C := funext fun ω => by
      rw [(integral_conv_eq_integral_add hmean (hg ω)).2]; ring
    rw [e, integral_sub hP (integrable_const C)]
    simp [hc]
  rw [hc']
  refine integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun x =>
    (even_two_mul k).pow_nonneg _) hPk (ae_of_all _ fun ω => ?_)
  have h := integral_comp_add_le_integral_conv (μ := μ ω) (γ := γ) (g := fun z => g z - c)
    (C := C) (φ := fun t => t ^ (2 * k)) (even_two_mul k).convexOn_pow (continuous_pow _)
    (fun t => (even_two_mul k).pow_nonneg t) (fun x => (hgi x).sub (integrable_const c))
    (fun x => by rw [integral_sub (hgi x) (integrable_const c), hmean x]; simp; ring) (hgk ω)
  refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun x => ?_)) h
  simp only
  rw [show g x - (c - C) = g x - c + C by ring]

end MeasureTheory
