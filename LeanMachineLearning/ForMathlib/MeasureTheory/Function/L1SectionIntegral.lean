/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import TauCeti.MeasureTheory.Integral.Bochner.Lp
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpSectionMeasurable

/-!
# Averages of families of `L¹` classes

For a family `a ↦ f' a` of integrable functions on `β`, jointly integrable in `(a, b)`, the
Bochner integral `∫ [f' a] dμ(a)` in the Banach space `L¹(ν)` is the class of the pointwise average
`b ↦ ∫ f' a b dμ(a)` (`MeasureTheory.Integrable.coeFn_integral_Lp` of Tau Ceti). This file states
the consequences that are needed to pass from a statement about `L¹(ν)`-valued observables to a
statement about families of real observables: the `L¹` norm of the Bochner integral dominates
`∫ |∫ f' a b dμ(a)| dν(b)`.

## Main declarations

* `MeasureTheory.stronglyMeasurable_toL1_section`: the class of a measurable family of integrable
  sections is a strongly measurable map into `L¹(ν)` when `L¹(ν)` is separable.
* `MeasureTheory.integral_abs_sub_integral_le_norm_sub_integral_toL1`: the bound for a difference
  of two averages; `MeasureTheory.integral_abs_sub_integral_comp_le_norm_sub_integral_toL1`: the
  same with the second average along a map.
* `MeasureTheory.integral_abs_integral_le_norm_integral_toL1`: `∫ |∫ F a b dμ| dν ≤ ‖∫ [F a] dμ‖`.
* `MeasureTheory.integral_abs_inv_mul_integral_le_norm_inv_smul_integral_toL1`: the same with a
  bounded weight and a scalar factor, in the form used for Gibbs ratios.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- **The `L¹` distance of two averages.** Let `F` be jointly integrable for `μ₁ ⊗ ν` and for
`μ₂ ⊗ ν`, with integrable sections `F a` and a.e. strongly measurable classes `a ↦ [F a]`. Then
for real weights `c₁, c₂`
`∫ |c₁ ∫ F a b dμ₁(a) - c₂ ∫ F a b dμ₂(a)| dν(b) = ‖c₁ ∫ [F a] dμ₁ - c₂ ∫ [F a] dμ₂‖` in `L¹(ν)`;
the inequality `≤` is the direction needed. The Bochner integral of the classes is the class of the
pointwise average by Tau Ceti's `MeasureTheory.Integrable.coeFn_integral_Lp`. -/
theorem integral_abs_sub_integral_le_norm_sub_integral_toL1 {μ₁ μ₂ : Measure α} [SFinite μ₁]
    [SFinite μ₂] [SFinite ν] {F : α → β → ℝ}
    (hF₁ : Integrable (Function.uncurry F) (μ₁.prod ν))
    (hF₂ : Integrable (Function.uncurry F) (μ₂.prod ν)) (hFa : ∀ a, Integrable (F a) ν)
    (hG₁ : AEStronglyMeasurable (fun a => (hFa a).toL1 (F a)) μ₁)
    (hG₂ : AEStronglyMeasurable (fun a => (hFa a).toL1 (F a)) μ₂) (c₁ c₂ : ℝ) :
    ∫ b, |c₁ * ∫ a, F a b ∂μ₁ - c₂ * ∫ a, F a b ∂μ₂| ∂ν ≤
      ‖c₁ • ∫ a, (hFa a).toL1 (F a) ∂μ₁ - c₂ • ∫ a, (hFa a).toL1 (F a) ∂μ₂‖ := by
  have key {μ : Measure α} [SFinite μ] (hF : Integrable (Function.uncurry F) (μ.prod ν))
      (hG : AEStronglyMeasurable (fun a => (hFa a).toL1 (F a)) μ) :
      ⇑(∫ a, (hFa a).toL1 (F a) ∂μ) =ᵐ[ν] fun b => ∫ a, F a b ∂μ :=
    ((integrable_norm_iff hG).1 (hF.norm.integral_prod_left.congr (ae_of_all _ fun a =>
      (L1.norm_of_fun_eq_integral_norm (hFa a)).symm))).coeFn_integral_Lp hF.aestronglyMeasurable
        (ae_of_all _ fun a => (hFa a).coeFn_toL1)
  rw [L1.norm_eq_integral_norm]
  refine (integral_congr_ae ?_).le
  filter_upwards [key hF₁ hG₁, key hF₂ hG₂,
    Lp.coeFn_sub (c₁ • ∫ a, (hFa a).toL1 (F a) ∂μ₁) (c₂ • ∫ a, (hFa a).toL1 (F a) ∂μ₂),
    Lp.coeFn_smul c₁ (∫ a, (hFa a).toL1 (F a) ∂μ₁),
    Lp.coeFn_smul c₂ (∫ a, (hFa a).toL1 (F a) ∂μ₂)] with b h₁ h₂ h₃ h₄ h₅
  rw [h₃, Pi.sub_apply, h₄, h₅, Pi.smul_apply, Pi.smul_apply, h₁, h₂, Real.norm_eq_abs,
    smul_eq_mul, smul_eq_mul]

/-- **The `L¹` norm of an average.** For `F` jointly integrable with integrable sections `F a`, the
`L¹(ν)` norm of the Bochner integral `∫ [F a] dμ(a)` is at least
`∫ |∫ F a b dμ(a)| dν(b)`: the case `μ₂ = 0`, `c₁ = 1` of
`integral_abs_sub_integral_le_norm_sub_integral_toL1`. -/
theorem integral_abs_integral_le_norm_integral_toL1 [SFinite μ] [SFinite ν] {F : α → β → ℝ}
    (hF : Integrable (Function.uncurry F) (μ.prod ν)) (hFa : ∀ a, Integrable (F a) ν)
    (hG : AEStronglyMeasurable (fun a => (hFa a).toL1 (F a)) μ) :
    ∫ b, |∫ a, F a b ∂μ| ∂ν ≤ ‖∫ a, (hFa a).toL1 (F a) ∂μ‖ := by
  have h := integral_abs_sub_integral_le_norm_sub_integral_toL1 (μ₂ := 0) hF (by simp)
    hFa hG (aestronglyMeasurable_zero_measure _) 1 0
  simpa using h

/-- **The `L¹` distance of two averages, the second along a map.** The form of
`integral_abs_sub_integral_le_norm_sub_integral_toL1` for a bounded function `F` and finite
measures, in which the second average is that of `F ∘ g` for a measurable map `g`. -/
theorem integral_abs_sub_integral_comp_le_norm_sub_integral_toL1 {Z : Type*} [MeasurableSpace Z]
    [IsFiniteMeasure μ] {κ : Measure Z} [IsFiniteMeasure κ] [IsFiniteMeasure ν] {g : Z → α}
    (hg : Measurable g) {F : α → β → ℝ} (hFm : Measurable (Function.uncurry F)) {C : ℝ}
    (hFC : ∀ a b, |F a b| ≤ C) (hFa : ∀ a, Integrable (F a) ν)
    (hG : StronglyMeasurable fun a => (hFa a).toL1 (F a)) (c₁ c₂ : ℝ) :
    ∫ b, |c₁ * ∫ a, F a b ∂μ - c₂ * ∫ z, F (g z) b ∂κ| ∂ν ≤
      ‖c₁ • ∫ a, (hFa a).toL1 (F a) ∂μ - c₂ • ∫ z, (hFa (g z)).toL1 (F (g z)) ∂κ‖ := by
  have hi (ρ : Measure α) [IsFiniteMeasure ρ] : Integrable (Function.uncurry F) (ρ.prod ν) :=
    Integrable.of_bound hFm.aestronglyMeasurable C
      (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hFC z.1 z.2))
  have h := integral_abs_sub_integral_le_norm_sub_integral_toL1 (μ₂ := κ.map g) (hi μ) (hi _) hFa
    hG.aestronglyMeasurable hG.aestronglyMeasurable c₁ c₂
  rw [integral_map hg.aemeasurable hG.aestronglyMeasurable] at h
  simpa only [fun b => integral_map (φ := g) (f := fun a => F a b) (μ := κ) hg.aemeasurable
    (hFm.comp measurable_prodMk_right).aestronglyMeasurable] using h

/-- **The `L¹` class of a measurable family of integrable sections is strongly measurable** in the
parameter, when `L¹(ν)` is separable (for instance when `ν` is countably generated). -/
theorem stronglyMeasurable_toL1_section [SFinite ν] [TopologicalSpace.SeparableSpace (Lp ℝ 1 ν)]
    {F : α × β → ℝ} (hF : Measurable F) (hint : ∀ a, Integrable (fun b => F (a, b)) ν) :
    StronglyMeasurable fun a => (hint a).toL1 (fun b => F (a, b)) := by
  let : MeasurableSpace (Lp ℝ 1 ν) := borel _
  have : BorelSpace (Lp ℝ 1 ν) := ⟨rfl⟩
  have : SecondCountableTopology (Lp ℝ 1 ν) := UniformSpace.secondCountable_of_separable _
  exact (measurable_toLp_section (p := 1) one_ne_zero ENNReal.one_ne_top hF
    fun a => memLp_one_iff_integrable.2 (hint a)).stronglyMeasurable

/-- **The `L¹` norm of an averaged family of `L¹` classes dominates the average, pointwise in the
second variable.** For a jointly integrable `f' a b` whose sections
`f' a` are integrable, a bounded measurable weight `w` and any constant `c`,
`∫ |c⁻¹ ∫ w a f' a b dμ(a)| dν(b) ≤ ‖c⁻¹ • ∫ w a • [f' a] dμ(a)‖` in `L¹(ν)` (in fact with
equality; only this direction is needed). -/
theorem integral_abs_inv_mul_integral_le_norm_inv_smul_integral_toL1 [SFinite μ] [SFinite ν]
    {f' : α → β → ℝ} (hf : Integrable (Function.uncurry f') (μ.prod ν))
    (hfa : ∀ a, Integrable (f' a) ν)
    (hG : AEStronglyMeasurable (fun a => (hfa a).toL1 (f' a)) μ) {w : α → ℝ} (hw : Measurable w)
    {C : ℝ} (hwb : ∀ a, |w a| ≤ C) (c : ℝ) :
    ∫ b, |c⁻¹ * ∫ a, w a * f' a b ∂μ| ∂ν ≤ ‖c⁻¹ • ∫ a, w a • (hfa a).toL1 (f' a) ∂μ‖ := by
  have hFa : ∀ a, Integrable (fun b => w a * f' a b) ν := fun a => (hfa a).const_mul (w a)
  have hF : Integrable (Function.uncurry fun a b => w a * f' a b) (μ.prod ν) :=
    hf.bdd_mul (hw.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun z => by
      simpa using hwb z.1)
  have hG' : AEStronglyMeasurable (fun a => (hFa a).toL1 (fun b => w a * f' a b)) μ :=
    hw.aestronglyMeasurable.smul hG
  have h := integral_abs_integral_le_norm_integral_toL1 hF hFa hG'
  calc ∫ b, |c⁻¹ * ∫ a, w a * f' a b ∂μ| ∂ν = |c⁻¹| * ∫ b, |∫ a, w a * f' a b ∂μ| ∂ν := by
        simp_rw [abs_mul]; rw [integral_const_mul]
    _ ≤ |c⁻¹| * ‖∫ a, (hFa a).toL1 (fun b => w a * f' a b) ∂μ‖ :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by
        rw [norm_smul, Real.norm_eq_abs]
        rfl

end MeasureTheory
