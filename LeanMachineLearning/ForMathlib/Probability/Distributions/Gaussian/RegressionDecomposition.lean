/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The regression decomposition of a jointly Gaussian pair

If `(X, Y)` is Gaussian, with `X` real and `Y` in a finite dimensional inner product space, then
`X = ⟪β, Y⟫ + ξ` for some vector `β` and a variable `ξ` independent of `Y`. The vector `β` is
given by the orthogonal projection in `L²` of `X` on the linear forms of `Y`; the covariance of `Y`
may be singular, and neither variable need be centred.

## Main results

* `ProbabilityTheory.HasGaussianLaw.exists_indepFun_sub_inner`.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **Regression decomposition**: if `(X, Y)` is Gaussian, then there is `β` such that the residual
`X - ⟪β, Y⟫` is independent of `Y`. -/
theorem HasGaussianLaw.exists_indepFun_sub_inner {X : Ω → ℝ} {Y : Ω → F}
    (h : HasGaussianLaw (fun ω => (X ω, Y ω)) P) :
    ∃ β : F, IndepFun (fun ω => X ω - ⟪β, Y ω⟫) Y P := by
  have := h.isGaussian_map
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff h.aemeasurable).1 inferInstance
  have hX : MemLp X 2 P := h.fst.memLp_two
  have hY : MemLp Y 2 P := h.snd.memLp_two
  have hYc (w : F) : MemLp (fun ω => ⟪w, Y ω - ∫ a, Y a ∂P⟫) 2 P :=
    (hY.sub (memLp_const _)).const_inner w
  have hXc : MemLp (fun ω => X ω - ∫ a, X a ∂P) 2 P := hX.sub (memLp_const _)
  let T : F →ₗ[ℝ] Lp ℝ 2 P :=
    { toFun := fun w => (hYc w).toLp _
      map_add' := fun v w => by
        rw [← MemLp.toLp_add (hYc v) (hYc w)]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun ω => inner_add_left v w _)
      map_smul' := fun c w => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (hYc w)]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun ω => real_inner_smul_left w _ c) }
  obtain ⟨β, hβ⟩ :=
    LinearMap.mem_range.1 (T.range.starProjection_apply_mem (hXc.toLp _))
  have horth (w : F) : ∫ ω, (X ω - (∫ a, X a ∂P) - ⟪β, Y ω - ∫ a, Y a ∂P⟫) *
      ⟪w, Y ω - ∫ a, Y a ∂P⟫ ∂P = 0 := by
    have h1 := T.range.starProjection_inner_eq_zero (hXc.toLp _) (T w)
      (LinearMap.mem_range_self T w)
    rw [← hβ, L2.inner_def] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    have e : hXc.toLp _ - T β =
        (hXc.sub (hYc β)).toLp (fun ω => X ω - (∫ a, X a ∂P) - ⟪β, Y ω - ∫ a, Y a ∂P⟫) :=
      (MemLp.toLp_sub hXc (hYc β)).symm
    rw [e]
    filter_upwards [(hXc.sub (hYc β)).coeFn_toLp, (hYc w).coeFn_toLp] with ω h2 h3
    change _ = ⟪((hXc.sub (hYc β)).toLp _ : Ω → ℝ) ω, ((hYc w).toLp _ : Ω → ℝ) ω⟫
    rw [h2, h3]
    exact (mul_comm _ _).trans rfl
  have hres : HasGaussianLaw (fun ω => (X ω - ⟪β, Y ω⟫, Y ω)) P :=
    h.map_fun ((ContinuousLinearMap.fst ℝ ℝ F -
      (innerSL ℝ β).comp (ContinuousLinearMap.snd ℝ ℝ F)).prod (ContinuousLinearMap.snd ℝ ℝ F))
  refine ⟨β, hres.indepFun_of_covariance_inner fun x w => ?_⟩
  have hm : ∫ a, X a - ⟪β, Y a⟫ ∂P = (∫ a, X a ∂P) - ⟪β, ∫ a, Y a ∂P⟫ := by
    rw [integral_sub (hX.integrable one_le_two)
      (((hY.const_inner β).integrable one_le_two)), integral_inner (hY.integrable one_le_two)]
  have hmw : ∫ a, ⟪w, Y a⟫ ∂P = ⟪w, ∫ a, Y a ∂P⟫ := integral_inner (hY.integrable one_le_two) w
  have h0 : cov[fun ω => X ω - ⟪β, Y ω⟫, fun ω => ⟪w, Y ω⟫; P] = 0 := by
    rw [covariance, hm, hmw, ← horth w]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only
    rw [inner_sub_right, inner_sub_right]
    ring
  have e : (fun ω => ⟪x, X ω - ⟪β, Y ω⟫⟫) = fun ω => x * (X ω - ⟪β, Y ω⟫) :=
    funext fun ω => by rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [e, covariance_const_mul_left, h0, mul_zero]

end ProbabilityTheory
