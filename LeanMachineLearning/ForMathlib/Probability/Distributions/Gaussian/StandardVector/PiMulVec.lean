/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianRadial

/-!
# Matrix images of a vector of independent standard Gaussians

## Main results

* `ProbabilityTheory.map_pi_gaussianReal_mulVec`: matrices with orthonormal rows.
* `ProbabilityTheory.measurePreserving_smul_add_sub_smul`: the component of a standard Gaussian
  vector in the direction of a unit vector can be replaced by an independent standard Gaussian
  variable.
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
  have hm : (fun x : EuclideanSpace ℝ ι => A *ᵥ x.ofLp) =
      (fun y : EuclideanSpace ℝ κ => y.ofLp) ∘ (fun x : EuclideanSpace ℝ ι =>
        (WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ κ)) := rfl
  rw [pi_gaussianReal_eq_map_stdGaussian (κ := ι), pi_gaussianReal_eq_map_stdGaussian (κ := κ),
    Measure.map_map (by fun_prop) (by fun_prop)]
  change Measure.map (fun x : EuclideanSpace ℝ ι => A *ᵥ x.ofLp) _ = _
  rw [hm, ← Measure.map_map (by fun_prop) (by fun_prop), h]
  simp [hA, multivariateGaussian_zero_one]

/-- **Replacing one component of a standard Gaussian vector.** Let `e` be a unit vector, `z` a
standard Gaussian variable and `x` an independent standard Gaussian vector. Then
`z e + (x - (e · x) e)` is a standard Gaussian vector. Its component in the direction `e` is `z`. -/
theorem measurePreserving_smul_add_sub_smul {κ : Type*} [Fintype κ] {e : κ → ℝ} (he : e ⬝ᵥ e = 1) :
    MeasurePreserving (fun p : ℝ × (κ → ℝ) => p.1 • e + (p.2 - (e ⬝ᵥ p.2) • e))
      ((gaussianReal 0 1).prod (Measure.pi fun _ : κ => gaussianReal 0 1))
      (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  classical
  refine ⟨by fun_prop, ?_⟩
  have h1 := ((measurePreserving_funUnique (gaussianReal 0 1) Unit).prod
    (MeasurePreserving.id (Measure.pi fun _ : κ => gaussianReal 0 1))).comp
      (measurePreserving_sumPiEquivProdPi fun _ : Unit ⊕ κ => gaussianReal 0 1)
  have hA : fromCols (vecMulVec e (1 : Unit → ℝ)) (1 - vecMulVec e e) *
      (fromCols (vecMulVec e (1 : Unit → ℝ)) (1 - vecMulVec e e))ᵀ = 1 := by
    simp [transpose_fromCols, fromCols_mul_fromRows, sub_mul, mul_sub, vecMulVec_mul_vecMulVec, he,
      ← vecMulVec_eq]
  rw [← h1.map_eq, Measure.map_map (by fun_prop) h1.measurable, ← map_pi_gaussianReal_mulVec _ hA]
  refine congrArg (Measure.map · _) (funext fun x => ?_)
  rw [fromCols_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, one_dotProduct]
  ext i
  simp [mul_comm]
  rfl

end ProbabilityTheory
