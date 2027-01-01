/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.OrthogonalCombination
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianRadial
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianOrthogonal
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Matrix images of a vector of independent standard Gaussians

## Main results

* `ProbabilityTheory.map_pi_gaussianReal_mulVec`: matrices with orthonormal rows.
* `ProbabilityTheory.map_gaussianMatrix_mul_orthonormal`: orthogonal invariance of a Gaussian
  matrix.
* `ProbabilityTheory.map_prod_gaussianMatrix_mulVec`: a Gaussian matrix applied to an independent
  vector `f` is a Gaussian scale mixture with variance `‖f‖²`.
* `ProbabilityTheory.measurePreserving_smul_add_sub_smul`: the component of a standard Gaussian
  vector in the direction of a unit vector can be replaced by an independent standard Gaussian
  variable.
* `ProbabilityTheory.measurePreserving_add_smul_prod`: a map that preserves the law of this
  component and of an independent variable can be applied to the two, and the other components stay.
-/

public section

open MeasureTheory Matrix
open TauCeti.Probability (measurePreserving_ofLp_stdGaussian)

namespace ProbabilityTheory

/-- **Row-orthonormal maps preserve the product Gaussian.** If `A Aᵀ = 1`, then `A x` is a
standard Gaussian vector for `x` with i.i.d. standard normal coordinates. This is
`IsGaussian.measurePreserving_sum_smul_pi` for the standard Gaussian law on `ℝ`. -/
theorem map_pi_gaussianReal_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ ι ℝ) (hA : A * Aᵀ = 1) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun x => A *ᵥ x) =
      Measure.pi fun _ : κ => gaussianReal 0 1 := by
  exact (IsGaussian.measurePreserving_sum_smul_pi integral_id_gaussianReal hA).map_eq

/-- **Orthogonal invariance of a Gaussian matrix.** If `X` has i.i.d. standard normal entries and
`Q` has orthonormal columns (`Qᵀ Q = 1`), then `X Q` again has i.i.d. standard normal entries. -/
theorem map_gaussianMatrix_mul_orthonormal {ρ ι κ : Type*} [Fintype ρ] [Fintype ι]
    [Fintype κ] [DecidableEq κ] (Q : Matrix ι κ ℝ) (hQ : Qᵀ * Q = 1) :
    (Measure.pi fun _ : ρ => Measure.pi fun _ : ι => gaussianReal 0 1).map
        (fun W : ρ → ι → ℝ => fun i k => (Matrix.of W * Q) i k) =
      Measure.pi fun _ : ρ => Measure.pi fun _ : κ => gaussianReal 0 1 := by
  have hrow := map_pi_gaussianReal_mulVec Qᵀ (by simpa using hQ)
  have h := Measure.pi_map_pi (μ := fun _ : ρ => Measure.pi fun _ : ι => gaussianReal 0 1)
    (f := fun _ x => Qᵀ *ᵥ x) (fun _ => by fun_prop)
  simp only [hrow] at h
  rw [← h]
  congr 1
  funext W i k
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- **Replacing one component of a standard Gaussian vector,** in coordinates. Let `e` be a unit
vector, `z` a standard Gaussian variable and `x` an independent standard Gaussian vector. Then
`z e + (x - (e · x) e)` is a standard Gaussian vector. Its component in the direction `e` is `z`. -/
theorem measurePreserving_smul_add_sub_smul {κ : Type*} [Fintype κ] {e : κ → ℝ} (he : e ⬝ᵥ e = 1) :
    MeasurePreserving (fun p : ℝ × (κ → ℝ) => p.1 • e + (p.2 - (e ⬝ᵥ p.2) • e))
      ((gaussianReal 0 1).prod (Measure.pi fun _ : κ => gaussianReal 0 1))
      (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  have h0 : MeasurePreserving (fun x : EuclideanSpace ℝ κ => x.ofLp) (stdGaussian _)
      (Measure.pi fun _ : κ => gaussianReal 0 1) :=
    measurePreserving_ofLp_stdGaussian
  have he' : ‖(WithLp.toLp 2 e : EuclideanSpace ℝ κ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_one, ← he]
    simp [dotProduct, sq]
  have h := h0.comp (measurePreserving_smul_add_sub_inner_smul he')
  have h1 := (MeasurePreserving.id (gaussianReal 0 1)).prod h0
  refine ⟨by fun_prop, ?_⟩
  rw [← h1.map_eq, Measure.map_map (by fun_prop) h1.measurable, ← h.map_eq]
  refine congrArg (Measure.map · _) (funext fun p => ?_)
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- A Gaussian matrix applied to a fixed vector `f` is a standard Gaussian vector scaled by the
norm of `f`. -/
theorem map_gaussianMatrix_mulVec {ρ ι : Type*} [Fintype ρ] [Fintype ι] (f : ι → ℝ) :
    (Measure.pi fun _ : ρ => Measure.pi fun _ : ι => gaussianReal 0 1).map
        (fun W : ρ → ι → ℝ => fun i => W i ⬝ᵥ f) =
      (Measure.pi fun _ : ρ => gaussianReal 0 1).map fun u => √(f ⬝ᵥ f) • u := by
  have hf : 0 ≤ f ⬝ᵥ f := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hrow : (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun w => w ⬝ᵥ f) =
      (gaussianReal 0 1).map (√(f ⬝ᵥ f) * ·) := by
    simp only [dotProduct_comm _ f]
    rw [map_dotProduct_pi_gaussianReal, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [Real.sq_sqrt hf, Real.coe_toNNReal _ hf]
  have hdot : Measurable fun w : ι → ℝ => w ⬝ᵥ f := by
    unfold dotProduct
    fun_prop
  have h1 := Measure.pi_map_pi (μ := fun _ : ρ => Measure.pi fun _ : ι => gaussianReal 0 1)
    (f := fun _ w => w ⬝ᵥ f) fun _ => hdot.aemeasurable
  have h2 := Measure.pi_map_pi (μ := fun _ : ρ => gaussianReal 0 1)
    (f := fun _ => (√(f ⬝ᵥ f) * ·)) fun _ => by fun_prop
  simp only [hrow] at h1
  exact h1.trans h2.symm

/-- **A Gaussian matrix applied to an independent vector is a Gaussian scale mixture**: `W f` has
the law of `√s u` where `s` has the law of `‖f‖²` and `u` is an independent standard Gaussian
vector. -/
theorem map_prod_gaussianMatrix_mulVec {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (ν : Measure (ι → ℝ)) [SFinite ν] :
    ((Measure.pi fun _ : ρ => Measure.pi fun _ : ι => gaussianReal 0 1).prod ν).map
        (fun p => fun i => p.1 i ⬝ᵥ p.2) =
      ((ν.map fun f => f ⬝ᵥ f).prod (Measure.pi fun _ : ρ => gaussianReal 0 1)).map
        fun q => √q.1 • q.2 := by
  have hm : Measurable fun p : (ρ → ι → ℝ) × (ι → ℝ) => fun i => p.1 i ⬝ᵥ p.2 := by
    unfold dotProduct
    fun_prop
  have hq : Measurable fun f : ι → ℝ => f ⬝ᵥ f := by
    unfold dotProduct
    fun_prop
  have hr : Measurable fun q : ℝ × (ρ → ℝ) => √q.1 • q.2 := by fun_prop
  refine Measure.ext fun t ht => ?_
  rw [Measure.map_apply hm ht, Measure.map_apply hr ht, Measure.prod_apply_symm (hm ht)]
  rw [Measure.prod_apply (hr ht), lintegral_map (measurable_measure_prodMk_left (hr ht)) hq]
  refine lintegral_congr fun f => ?_
  have hW : Measurable fun W : ρ → ι → ℝ => fun i => W i ⬝ᵥ f := by
    unfold dotProduct
    fun_prop
  have h := congrArg (fun m => m t) (map_gaussianMatrix_mulVec (ρ := ρ) f)
  rw [Measure.map_apply hW ht, Measure.map_apply (measurable_const_smul _) ht] at h
  exact h


/-- `measurePreserving_smul_add_sub_smul` with one more independent variable `t`. -/
private theorem measurePreserving_smul_add_sub_smul_prod {κ β : Type*} [Fintype κ]
    [MeasurableSpace β] {e : κ → ℝ} (he : e ⬝ᵥ e = 1) (μ : Measure β) [SFinite μ] :
    MeasurePreserving (fun p : (ℝ × β) × (κ → ℝ) => (p.1.1 • e + (p.2 - (e ⬝ᵥ p.2) • e), p.1.2))
      (((gaussianReal 0 1).prod μ).prod (Measure.pi fun _ : κ => gaussianReal 0 1))
      ((Measure.pi fun _ : κ => gaussianReal 0 1).prod μ) :=
  ((measurePreserving_smul_add_sub_smul he).prod (.id μ)).comp
    (measurePreserving_prodRightComm _ μ _)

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

end ProbabilityTheory
