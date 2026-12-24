/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Algebra.Group.EvenFunction

/-!
# Negation invariance of product measures

A finite product of σ-finite measures that are invariant under `x ↦ -x` is invariant under
`f ↦ -f`. In particular a product of centered Gaussians (of any variance) has the same integrals
after the substitution `g ↦ -g`.

* `MeasureTheory.Measure.pi_map_neg_eq`: negation invariance of the product measure.
* `MeasureTheory.measurePreserving_units_mul_pi`: a product of symmetric measures on `ℝ` is
  invariant under a change of the signs of the coordinates.
* `MeasureTheory.integral_comp_neg_pi_gaussianReal`, `MeasureTheory.integral_comp_neg_gaussianReal`:
  `𝔼 F(-g) = 𝔼 F(g)` for centred Gaussians of variance `v`; `integral_neg_pi_gaussianReal` and
  `integral_neg_gaussianReal` are the standard (`v = 1`) cases.
* `MeasureTheory.integral_comp_mul_add_neg_gaussianReal`: for an even function `f`, the average
  `𝔼 f(w z + h)` is even in `h`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A product of σ-finite measures is invariant under pointwise negation when every marginal
is. -/
theorem Measure.pi_map_neg_eq {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    [Neg α] [MeasurableNeg α] (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)]
    (hμ : ∀ i, (μ i).map (fun x : α => -x) = μ i) :
    (Measure.pi μ).map (fun f : ι → α => -f) = Measure.pi μ := by
  have : ∀ i, SigmaFinite ((μ i).map (fun x : α => -x)) := fun i => by rw [hμ i]; infer_instance
  have h := Measure.pi_map_pi (μ := μ) (f := fun _ (x : α) => -x)
    (fun _ => (measurable_neg (G := α)).aemeasurable)
  simp only [hμ] at h
  exact h

/-- A product of symmetric measures on `ℝ` is invariant under a change of the signs of the
coordinates. -/
theorem measurePreserving_units_mul_pi {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] [∀ i, (μ i).IsNegInvariant] (s : ι → ℤˣ) :
    MeasurePreserving (fun (y : ι → ℝ) i => ((s i : ℤ) : ℝ) * y i) (Measure.pi μ)
      (Measure.pi μ) :=
  measurePreserving_pi _ _ fun i => by
    rcases Int.units_eq_one_or (s i) with h | h
    · rw [h, show HMul.hMul (((1 : ℤˣ) : ℤ) : ℝ) = (id : ℝ → ℝ) by ext y; simp]
      exact .id (μ i)
    · rw [h, show HMul.hMul (((-1 : ℤˣ) : ℤ) : ℝ) = (Neg.neg : ℝ → ℝ) by ext y; simp]
      exact Measure.measurePreserving_neg (μ i)

/-- **A centred Gaussian vector is symmetric:** `𝔼 F(-g) = 𝔼 F(g)` for the product of centred
Gaussians of any variance `v`, for `F` valued in any real normed space. -/
theorem integral_comp_neg_pi_gaussianReal {ι : Type*} [Fintype ι] (v : NNReal)
    (F : (ι → ℝ) → E) :
    ∫ g : ι → ℝ, F (-g) ∂(Measure.pi fun _ : ι => gaussianReal 0 v) =
      ∫ g : ι → ℝ, F g ∂(Measure.pi fun _ : ι => gaussianReal 0 v) := by
  have hneg : ∀ _i : ι, (gaussianReal 0 v).map (fun x : ℝ => -x) = gaussianReal 0 v := fun _ => by
    rw [gaussianReal_map_neg, neg_zero]
  have hmp : MeasurePreserving (MeasurableEquiv.neg (ι → ℝ))
      (Measure.pi fun _ : ι => gaussianReal 0 v) (Measure.pi fun _ : ι => gaussianReal 0 v) :=
    ⟨(MeasurableEquiv.neg (ι → ℝ)).measurable,
      Measure.pi_map_neg_eq (fun _ : ι => gaussianReal 0 v) hneg⟩
  exact hmp.integral_comp' F

/-- **The standard Gaussian vector is symmetric:** `𝔼 F(-g) = 𝔼 F(g)` for the product of
standard Gaussians, for `F` valued in any real normed space. -/
theorem integral_neg_pi_gaussianReal {ι : Type*} [Fintype ι] (F : (ι → ℝ) → E) :
    ∫ g : ι → ℝ, F (-g) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      ∫ g : ι → ℝ, F g ∂(Measure.pi fun _ : ι => gaussianReal 0 1) :=
  integral_comp_neg_pi_gaussianReal 1 F

/-- A centred Gaussian of any variance `v` is symmetric: `𝔼 f(-z) = 𝔼 f(z)`, for `f` valued in
any real normed space. -/
theorem integral_comp_neg_gaussianReal (v : NNReal) (f : ℝ → E) :
    ∫ z : ℝ, f (-z) ∂(gaussianReal 0 v) = ∫ z : ℝ, f z ∂(gaussianReal 0 v) := by
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) (gaussianReal 0 v) (gaussianReal 0 v) :=
    ⟨(MeasurableEquiv.neg ℝ).measurable, by
      rw [show (⇑(MeasurableEquiv.neg ℝ) : ℝ → ℝ) = fun x => -x from rfl, gaussianReal_map_neg,
        neg_zero]⟩
  exact hmp.integral_comp' f

/-- A standard Gaussian is symmetric: `𝔼 f(-z) = 𝔼 f(z)`, for `f` valued in any real normed
space. -/
theorem integral_neg_gaussianReal (f : ℝ → E) :
    ∫ z : ℝ, f (-z) ∂(gaussianReal 0 1) = ∫ z : ℝ, f z ∂(gaussianReal 0 1) :=
  integral_comp_neg_gaussianReal 1 f

/-- **The Gaussian average of an even function is even in the shift:**
`𝔼 f(w z - h) = 𝔼 f(w z + h)` for a centred Gaussian `z` of any variance `v`. -/
theorem integral_comp_mul_add_neg_gaussianReal {f : ℝ → E} (hf : f.Even) (v : NNReal) (w h : ℝ) :
    ∫ z, f (w * z + -h) ∂gaussianReal 0 v = ∫ z, f (w * z + h) ∂gaussianReal 0 v := by
  rw [← integral_comp_neg_gaussianReal]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [← hf]
  ring_nf

end MeasureTheory
