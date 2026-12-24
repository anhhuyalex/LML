/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Algebra.Group.EvenFunction
public import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Symmetric laws and changes of sign

A centered Gaussian law is `IsNegInvariant`, by an instance of Tau Ceti. Mathlib has the instance
for finite products (`MeasureTheory.Measure.pi.isNegInvariant`), and
`MeasureTheory.integral_neg_eq_self` gives `𝔼 F(-g) = 𝔼 F(g)` for one Gaussian variable and for a
vector of independent Gaussian variables.

## Main results

* `MeasureTheory.measurePreserving_units_zsmul_pi`: a product of symmetric laws is invariant under a
  change of the signs of the coordinates.
* `MeasureTheory.integral_comp_mul_add_neg_gaussianReal`: for an even function `f`, the average
  `𝔼 f(w z + h)` is even in `h`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-- A product of symmetric measures is invariant under a change of the signs of the coordinates. -/
theorem measurePreserving_units_zsmul_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, AddGroup (α i)] [∀ i, MeasurableNeg (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] [∀ i, (μ i).IsNegInvariant] (s : ι → ℤˣ) :
    MeasurePreserving (fun (y : ∀ i, α i) i => (s i : ℤ) • y i) (Measure.pi μ) (Measure.pi μ) :=
  measurePreserving_pi _ _ fun i => by
    rcases Int.units_eq_one_or (s i) with h | h
    · rw [h, show HSMul.hSMul ((1 : ℤˣ) : ℤ) = (id : α i → α i) by ext y; simp]
      exact .id (μ i)
    · rw [h, show HSMul.hSMul ((-1 : ℤˣ) : ℤ) = (Neg.neg : α i → α i) by ext y; simp]
      exact Measure.measurePreserving_neg (μ i)

/-- **The Gaussian average of an even function is even in the shift:**
`𝔼 f(w z - h) = 𝔼 f(w z + h)` for a centred Gaussian `z` of any variance `v`. -/
theorem integral_comp_mul_add_neg_gaussianReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : f.Even) (v : NNReal) (w h : ℝ) :
    ∫ z, f (w * z + -h) ∂gaussianReal 0 v = ∫ z, f (w * z + h) ∂gaussianReal 0 v := by
  rw [← integral_neg_eq_self _ (gaussianReal 0 v)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [← hf]
  ring_nf

end MeasureTheory
