/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpDensityProductAverage
public import LeanMachineLearning.ForMathlib.Probability.Distributions.SpinMeasure
public import LeanMachineLearning.ForMathlib.Probability.UniformOn
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch

/-!
# The density of the Ising spin law

The law on `{-1, 1}` with mean `x` has the density `s ↦ 1 + x s` with respect to the uniform law.
As a class in `L¹` of the uniform law it is `MeasureTheory.spinDensity x`. The map `x ↦ spinDensity
x` is an isometry of `ℝ` into `L¹`, and it identifies `[-1, 1]` with the probability densities on
`{-1, 1}`, with inverse the mean `f ↦ ∫ s f(s)`. Through it, a statement on random probability
densities contains the statement on random means of Ising spins.

## Main declarations

* `MeasureTheory.spinDensity`, `MeasureTheory.isometry_spinDensity`,
  `MeasureTheory.spinDensity_mem`.
* `MeasureTheory.withDensity_spinDensity`: it is the density of `spinLaw[x]`.
* `MeasureTheory.eq_spinDensity`: a density is the one of its mean.
* `MeasureTheory.lipschitzWith_integral_units_mul`: the mean is `1`-Lipschitz on `L¹`.
-/

@[expose] public section

open ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory

local notation "η₀" => (uniformOn (Set.univ : Set ℤˣ))

/-- The Borel sets of the `L¹` space of the uniform law on the signs. This is an instance only in
the scope `SpinDensity`, so that it does not compete with a general instance on `L¹` spaces. -/
@[implicit_reducible]
noncomputable def measurableSpaceLpUnits : MeasurableSpace (Lp ℝ 1 η₀) := borel _

scoped[SpinDensity] attribute [instance] MeasureTheory.measurableSpaceLpUnits

open scoped SpinDensity

/-- The measurable sets of `measurableSpaceLpUnits` are the Borel sets. -/
theorem borelSpaceLpUnits : BorelSpace (Lp ℝ 1 η₀) := ⟨rfl⟩

scoped[SpinDensity] attribute [instance] MeasureTheory.borelSpaceLpUnits

/-- Every sign has positive mass, so a property holds almost everywhere iff it holds
everywhere. -/
theorem ae_uniformOn_units_iff {P : ℤˣ → Prop} : (∀ᵐ s ∂η₀, P s) ↔ ∀ s, P s := by
  rw [ae_iff_of_countable]
  refine forall_congr' fun s => ⟨fun h => h ?_, fun h _ => h⟩
  simp [uniformOn_univ]

/-- **The density of the law on `{-1, 1}` with mean `x`** with respect to the uniform law: the class
of `s ↦ 1 + x s` in `L¹`. -/
noncomputable def spinDensity (x : ℝ) : Lp ℝ 1 η₀ :=
  (MemLp.of_discrete : MemLp (fun s : ℤˣ => 1 + x * ((s : ℤ) : ℝ)) 1 η₀).toLp _

/-- The value of the density at a sign. -/
theorem spinDensity_apply (x : ℝ) (s : ℤˣ) : spinDensity x s = 1 + x * ((s : ℤ) : ℝ) :=
  ae_uniformOn_units_iff.1 (MemLp.coeFn_toLp _) s

/-- `x ↦ spinDensity x` is an isometry. -/
theorem isometry_spinDensity : Isometry spinDensity :=
  Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, norm_sub_eq_integral_abs_sub, integral_units_uniformOn_eq, Real.dist_eq]
    simp only [spinDensity_apply, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, mul_one,
      mul_neg, add_sub_add_left_eq_sub, smul_eq_mul]
    rw [neg_sub_neg, abs_sub_comm y x]
    ring

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (μ.map spinDensity) :=
  (Measure.isProbabilityMeasure_map_iff
    isometry_spinDensity.continuous.measurable.aemeasurable).2 inferInstance

/-- For a mean in `[-1, 1]` it is a probability density. -/
theorem spinDensity_mem {x : ℝ} (hx : |x| ≤ 1) :
    0 ≤ᵐ[η₀] spinDensity x ∧ ∫ s, spinDensity x s ∂η₀ = 1 := by
  refine ⟨ae_of_all _ fun s => ?_, ?_⟩
  · have h := abs_le.1 hx
    rw [spinDensity_apply]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp <;> linarith
  · rw [integral_units_uniformOn_eq]
    simp only [spinDensity_apply, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg,
      smul_eq_mul]
    ring

/-- The mean of the density `spinDensity x` is `x`. -/
theorem integral_units_mul_spinDensity (x : ℝ) :
    ∫ s : ℤˣ, ((s : ℤ) : ℝ) * spinDensity x s ∂η₀ = x := by
  rw [integral_units_uniformOn_eq]
  simp only [spinDensity_apply, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg,
    smul_eq_mul]
  ring

/-- **A function of integral one on the signs is the density of its mean.** -/
theorem eq_spinDensity {f : Lp ℝ 1 η₀} (hf : ∫ s, f s ∂η₀ = 1) :
    f = spinDensity (∫ s : ℤˣ, ((s : ℤ) : ℝ) * f s ∂η₀) := by
  refine Lp.ext (ae_of_all _ fun s => ?_)
  rw [integral_units_uniformOn_eq] at hf
  rw [spinDensity_apply, integral_units_uniformOn_eq]
  simp only [smul_eq_mul] at hf
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, smul_eq_mul] <;>
    linarith

/-- `spinDensity x` is the density of `spinLaw[x]`. -/
theorem withDensity_spinDensity {x : ℝ} (hx : |x| ≤ 1) :
    (η₀).withDensity (fun s => ENNReal.ofReal (spinDensity x s)) = spinLaw[x] := by
  have h := spinDensity_mem hx
  have := TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal h.1 h.2
  rw [eq_spinLaw_integral ((η₀).withDensity fun s => ENNReal.ofReal (spinDensity x s)),
    integral_withDensity_ofReal_lp h.1, show ∫ s, spinDensity x s * ((s : ℤ) : ℝ) ∂η₀ = x by
      simpa only [mul_comm] using integral_units_mul_spinDensity x]

/-- **The mean is `1`-Lipschitz on `L¹`.** -/
theorem lipschitzWith_integral_units_mul :
    LipschitzWith 1 fun f : Lp ℝ 1 η₀ => ∫ s : ℤˣ, ((s : ℤ) : ℝ) * f s ∂η₀ :=
  LipschitzWith.mk_one fun f g => by
    rw [Real.dist_eq, dist_eq_norm, norm_sub_eq_integral_abs_sub,
      ← integral_sub .of_finite .of_finite]
    refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae (ae_of_all _ fun s => ?_))
    simp only [← mul_sub, abs_mul]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp

end MeasureTheory
