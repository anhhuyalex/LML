/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Continuity of the centered multivariate Gaussian in its covariance matrix

The map `S ↦ multivariateGaussian 0 S` is weakly continuous on the cone of positive semidefinite
matrices (`continuousOn_integral_multivariateGaussian`): if `g` is bounded and continuous with
values in a real normed space, then `S ↦ ∫ g d(multivariateGaussian 0 S)` is continuous on
`{S | S.PosSemidef}`. More generally `g` may depend continuously on a parameter, and the integral is
jointly continuous (`continuousOn_integral_multivariateGaussian_prod`).  The law is the image of the standard Gaussian under `√S`, the square root
is continuous on the cone, and one applies dominated convergence.

(Off the cone `multivariateGaussian 0 S` is the Dirac mass at `0`, so no global statement holds.)
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction Matrix Matrix.Norms.L2Operator MatrixOrder

namespace ProbabilityTheory

variable {κ E : Type*} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Joint continuity in a parameter and the covariance.** If `g : P × EuclideanSpace ℝ κ → E` is
continuous and bounded by `M`, then `(p, S) ↦ ∫ g (p, x) d(multivariateGaussian 0 S)` is continuous
on the set of pairs with `S` positive semidefinite. -/
theorem continuousOn_integral_multivariateGaussian_prod {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] {g : P × EuclideanSpace ℝ κ → E} (hg : Continuous g) {M : ℝ}
    (hM : ∀ z, ‖g z‖ ≤ M) :
    ContinuousOn (fun q : P × Matrix κ κ ℝ => ∫ x, g (q.1, x) ∂(multivariateGaussian 0 q.2))
      (Set.univ ×ˢ {S | S.PosSemidef}) := by
  have hsqrt : ContinuousOn (fun S : Matrix κ κ ℝ => CFC.sqrt S) {S | S.PosSemidef} :=
    CFC.continuousOn_sqrt.mono fun S hS => Matrix.nonneg_iff_posSemidef.2 hS
  have hrep : ∀ q : P × Matrix κ κ ℝ, ∫ x, g (q.1, x) ∂(multivariateGaussian 0 q.2) =
      ∫ y, g (q.1, Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt q.2) y)
        ∂(stdGaussian (EuclideanSpace ℝ κ)) := fun q => by
    rw [multivariateGaussian, integral_map (f := fun x : EuclideanSpace ℝ κ => g (q.1, x))
      (by fun_prop) (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable]
    simp only [zero_add]
  have happ : ∀ y : EuclideanSpace ℝ κ,
      Continuous fun A : Matrix κ κ ℝ => Matrix.toEuclideanCLM (𝕜 := ℝ) A y := fun y => by
    let L : Matrix κ κ ℝ →ₗ[ℝ] EuclideanSpace ℝ κ :=
      { toFun := fun A => Matrix.toEuclideanCLM (𝕜 := ℝ) A y
        map_add' := fun A B => by rw [map_add]; rfl
        map_smul' := fun c A => by rw [map_smul]; rfl }
    exact L.continuous_of_finiteDimensional
  simp_rw [hrep]
  refine continuousOn_of_dominated (bound := fun _ => M)
    (fun q _ => (hg.comp (continuous_const.prodMk
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt q.2)).continuous)).aestronglyMeasurable)
    (fun q _ => ae_of_all _ fun y => hM _) (integrable_const _) (ae_of_all _ fun y => ?_)
  exact hg.comp_continuousOn (continuousOn_fst.prodMk
    ((happ y).comp_continuousOn (hsqrt.comp continuousOn_snd fun q hq => hq.2)))

/-- **Weak continuity of `S ↦ multivariateGaussian 0 S` on positive semidefinite matrices**, for
a continuous function `g` bounded by `M`. -/
theorem continuousOn_integral_multivariateGaussian {g : EuclideanSpace ℝ κ → E}
    (hg : Continuous g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) :
    ContinuousOn (fun S : Matrix κ κ ℝ => ∫ x, g x ∂(multivariateGaussian 0 S))
      {S | S.PosSemidef} :=
  (continuousOn_integral_multivariateGaussian_prod (P := Unit) (g := fun z => g z.2)
    (hg.comp continuous_snd) fun z => hM z.2).comp (f := fun S : Matrix κ κ ℝ => ((), S))
      (continuous_const.prodMk continuous_id).continuousOn fun _ hS => ⟨Set.mem_univ _, hS⟩

/-- **Weak continuity of `S ↦ multivariateGaussian 0 S` on positive semidefinite matrices**, for a
bounded continuous test function `g` with values in a normed space. -/
theorem continuousOn_integral_multivariateGaussian_of_bcf (g : EuclideanSpace ℝ κ →ᵇ E) :
    ContinuousOn (fun S : Matrix κ κ ℝ => ∫ x, g x ∂(multivariateGaussian 0 S))
      {S | S.PosSemidef} :=
  continuousOn_integral_multivariateGaussian g.continuous g.norm_coe_le_norm

end ProbabilityTheory
