/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianRadial
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.TripleProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianOrthogonal

/-!
# Matrix images of a vector of independent standard Gaussians

## Main results

* `ProbabilityTheory.map_pi_gaussianReal_mulVec`: matrices with orthonormal rows.
* `ProbabilityTheory.measurePreserving_smul_add_sub_smul`: the component of a standard Gaussian
  vector in the direction of a unit vector can be replaced by an independent standard Gaussian
  variable.
* `ProbabilityTheory.measurePreserving_add_smul_prod`: a map that preserves the law of this
  component and of an independent variable can be applied to the two, and the other components stay.
* `ProbabilityTheory.measurePreserving_mul_sub_mul_prod_gaussianReal`: rotations of the plane.
-/

public section

open MeasureTheory Matrix

namespace ProbabilityTheory

/-- **Row-orthonormal maps preserve the product Gaussian.** If `A Aᵀ = 1`, then `A x` is a
standard Gaussian vector for `x` with i.i.d. standard normal coordinates. -/
theorem map_pi_gaussianReal_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ ι ℝ) (hA : A * Aᵀ = 1) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun x => A *ᵥ x) =
      Measure.pi fun _ : κ => gaussianReal 0 1 := by
  classical
  have h := map_mulVec_multivariateGaussian (0 : EuclideanSpace ℝ ι) 1
    Matrix.PosSemidef.one A
  rw [multivariateGaussian_zero_one] at h
  have hm : (fun x => A *ᵥ x) ∘ (fun y : EuclideanSpace ℝ ι => y.ofLp) =
      (fun y : EuclideanSpace ℝ κ => y.ofLp) ∘ (fun x : EuclideanSpace ℝ ι =>
        (WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ κ)) := rfl
  rw [pi_gaussianReal_eq_map_stdGaussian (κ := ι), pi_gaussianReal_eq_map_stdGaussian (κ := κ),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rw [hm, ← Measure.map_map (by fun_prop) (by fun_prop), h]
  simp [hA, multivariateGaussian_zero_one]

/-- **Replacing one component of a standard Gaussian vector,** in coordinates. Let `e` be a unit
vector, `z` a standard Gaussian variable and `x` an independent standard Gaussian vector. Then
`z e + (x - (e · x) e)` is a standard Gaussian vector. Its component in the direction `e` is `z`. -/
theorem measurePreserving_smul_add_sub_smul {κ : Type*} [Fintype κ] {e : κ → ℝ} (he : e ⬝ᵥ e = 1) :
    MeasurePreserving (fun p : ℝ × (κ → ℝ) => p.1 • e + (p.2 - (e ⬝ᵥ p.2) • e))
      ((gaussianReal 0 1).prod (Measure.pi fun _ : κ => gaussianReal 0 1))
      (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  have h0 : MeasurePreserving (fun x : EuclideanSpace ℝ κ => x.ofLp) (stdGaussian _)
      (Measure.pi fun _ : κ => gaussianReal 0 1) :=
    ⟨by fun_prop, pi_gaussianReal_eq_map_stdGaussian.symm⟩
  have he' : ‖(WithLp.toLp 2 e : EuclideanSpace ℝ κ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_one, ← he]
    simp [dotProduct, sq]
  have h := h0.comp (measurePreserving_smul_add_sub_inner_smul he')
  have h1 := (MeasurePreserving.id (gaussianReal 0 1)).prod h0
  refine ⟨by fun_prop, ?_⟩
  rw [← h1.map_eq, Measure.map_map (by fun_prop) h1.measurable, ← h.map_eq]
  refine congrArg (Measure.map · _) (funext fun p => ?_)
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- `measurePreserving_smul_add_sub_smul` with one more independent variable `t`. -/
private theorem measurePreserving_smul_add_sub_smul_prod {κ β : Type*} [Fintype κ]
    [MeasurableSpace β] {e : κ → ℝ} (he : e ⬝ᵥ e = 1) (μ : Measure β) [SFinite μ] :
    MeasurePreserving (fun p : (ℝ × β) × (κ → ℝ) => (p.1.1 • e + (p.2 - (e ⬝ᵥ p.2) • e), p.1.2))
      (((gaussianReal 0 1).prod μ).prod (Measure.pi fun _ : κ => gaussianReal 0 1))
      ((Measure.pi fun _ : κ => gaussianReal 0 1).prod μ) :=
  ((measurePreserving_smul_add_sub_smul he).prod (.id μ)).comp
    (measurePreserving_prod_right_comm _ μ _)

/-- **Changing one component of a standard Gaussian vector together with an independent variable.**
Let `e` be a unit vector, `x` a standard Gaussian vector and `t` an independent variable with the
law `μ`. If the map `φ` sends the law of `(e · x, t)` to a law of the same form, then one can apply
`φ` to this pair and keep the part of `x` that is orthogonal to `e`. -/
theorem measurePreserving_add_smul_prod {κ β β' : Type*} [Fintype κ] [MeasurableSpace β]
    [MeasurableSpace β'] {μ : Measure β} {μ' : Measure β'} [SFinite μ] [SFinite μ'] {e : κ → ℝ}
    (he : e ⬝ᵥ e = 1) {φ : ℝ × β → ℝ × β'}
    (hφ : MeasurePreserving φ ((gaussianReal 0 1).prod μ) ((gaussianReal 0 1).prod μ')) :
    MeasurePreserving (fun p : (κ → ℝ) × β =>
        (p.1 + ((φ (e ⬝ᵥ p.1, p.2)).1 - e ⬝ᵥ p.1) • e, (φ (e ⬝ᵥ p.1, p.2)).2))
      ((Measure.pi fun _ : κ => gaussianReal 0 1).prod μ)
      ((Measure.pi fun _ : κ => gaussianReal 0 1).prod μ') := by
  have hS := measurePreserving_smul_add_sub_smul_prod he μ
  have hφm := hφ.measurable
  have h := (measurePreserving_smul_add_sub_smul_prod he μ').comp (hφ.prod (MeasurePreserving.id _))
  refine ⟨by fun_prop, ?_⟩
  rw [← hS.map_eq, Measure.map_map (by fun_prop) hS.measurable, ← h.map_eq]
  refine congrArg (Measure.map · _) (funext fun p => ?_)
  have h1 : e ⬝ᵥ (p.1.1 • e + (p.2 - (e ⬝ᵥ p.2) • e)) = p.1.1 := by
    simp [dotProduct_add, dotProduct_sub, dotProduct_smul, he]
  simp only [Function.comp_apply, h1, Prod.mk.eta]
  refine Prod.ext ?_ rfl
  simp only [Prod.map_fst, Prod.map_snd, id_eq]
  module

/-- **Rotations of the plane,** with an optional reflection `c = -1`, preserve the law of two
independent standard Gaussian variables. -/
theorem measurePreserving_mul_sub_mul_prod_gaussianReal (θ : ℝ) {c : ℝ} (hc : c ^ 2 = 1) :
    MeasurePreserving (fun p : ℝ × ℝ => (Real.cos θ * p.1 - Real.sin θ * p.2,
        c * (Real.sin θ * p.1 + Real.cos θ * p.2)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have h1 : MeasurePreserving (ContinuousLinearMap.rotation (E := ℝ) (-θ))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨by fun_prop, IsGaussian.map_rotation_eq_self (by simp) _⟩
  have h2 : MeasurePreserving (c * ·) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨by fun_prop, by
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · exact NNReal.eq (by simp [hc])⟩
  convert ((MeasurePreserving.id (gaussianReal 0 1)).prod h2).comp h1 using 2 with p
  simp [ContinuousLinearMap.rotation_apply, sub_eq_add_neg]

end ProbabilityTheory
