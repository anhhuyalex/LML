/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import TauCeti.Analysis.ODE.APrioriBound
public import TauCeti.Analysis.ODE.ExistUnique
public import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Dynamics of finitely many points on a sphere

Let `V` be a velocity field for finitely many points `x_i` of a real inner product space. The
projected equation `x_i' = V_i(x) - ⟪V_i(x), x_i⟫ x_i` keeps points of norm one on the unit sphere.
Since the sphere is bounded, a continuously differentiable `V` gives a unique solution for all times
from every initial point on the sphere.

The space may have infinite dimension, and it need not be complete, if the initial points lie in a
finite-dimensional subspace which `V` preserves.

## Main statements

* `norm_eq_one_of_hasDerivWithinAt_sub_inner_smul`: one curve with a bounded velocity stays on the
  unit sphere.
* `norm_eq_one_of_isIntegralCurveOn_sub_inner_smul`: the same for finitely many points which move by
  a continuous velocity field.
* `existsUnique_isIntegralCurve_sub_inner_smul`: global existence and uniqueness.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **The unit sphere is invariant.** A curve with `x' = V - ⟪V, x⟫ x` and a bounded velocity `V`,
which has norm one at one time, has norm one at all times of the interval. -/
theorem norm_eq_one_of_hasDerivWithinAt_sub_inner_smul {x V : ℝ → H} {a b s C : ℝ}
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (V t - ⟪V t, x t⟫ • x t) (Icc a b) t)
    (hV : ∀ t ∈ Icc a b, ‖V t‖ ≤ C) (hs : s ∈ Icc a b) (h1 : ‖x s‖ = 1) {t : ℝ}
    (ht : t ∈ Icc a b) : ‖x t‖ = 1 := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    fun t ht => (hx t ht).continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt (fun t => ‖x t‖ ^ 2 - 1)
      (-2 * ⟪V t, x t⟫ * (‖x t‖ ^ 2 - 1)) (Icc a b) t := by
    refine ((hx t ht).norm_sq.sub_const 1).congr_deriv ?_
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
    ring
  have h := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (K := 2 * (C * R)) (ε := 0)
    (δ := 0) hs hd (by simp [h1]) (fun t ht => ?_) t ht
  · rw [gronwallBound_ε0_δ0, norm_le_zero_iff, sub_eq_zero] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  · rw [add_zero, norm_mul, norm_mul, norm_neg, Real.norm_ofNat]
    gcongr
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hV t ht) (hR t ht) (norm_nonneg _)
      ((norm_nonneg _).trans (hV t ht)))

/-- The velocity of finitely many points, projected to the tangent spaces of the unit sphere, is as
smooth as the velocity. -/
theorem ContDiff.sub_inner_smul [Fintype ι] {V : (ι → H) → ι → H} {n : WithTop ℕ∞}
    (hV : ContDiff ℝ n V) : ContDiff ℝ n fun x i => V x i - ⟪V x i, x i⟫ • x i :=
  contDiff_pi.2 fun i => (contDiff_pi.1 hV i).sub
    (((contDiff_pi.1 hV i).inner ℝ (contDiff_apply ℝ (fun _ => H) i)).smul
      (contDiff_apply ℝ (fun _ => H) i))

/-- **A product of unit spheres is invariant.** Finitely many points which move on an interval by
`x_i' = V_i(x) - ⟪V_i(x), x_i⟫ x_i` with a continuous `V`, and which have norm one at one time, have
norm one at all times. -/
theorem norm_eq_one_of_isIntegralCurveOn_sub_inner_smul [Fintype ι] {V : (ι → H) → ι → H}
    (hV : Continuous V) {x : ℝ → ι → H} {I : Set ℝ} (hI : I.OrdConnected)
    (hx : IsIntegralCurveOn x (fun _ x i => V x i - ⟪V x i, x i⟫ • x i) I) {s : ℝ} (hs : s ∈ I)
    (h1 : ∀ i, ‖x s i‖ = 1) {t : ℝ} (ht : t ∈ I) (i : ι) : ‖x t i‖ = 1 := by
  have hsub : Icc (min s t) (max s t) ⊆ I := hI.uIcc_subset hs ht
  have hVx : ContinuousOn (fun r => V (x r) i) (Icc (min s t) (max s t)) := fun r hr =>
    ((continuous_apply i).comp hV).continuousAt.comp_continuousWithinAt
      ((hx r (hsub hr)).continuousWithinAt.mono hsub)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hVx
  exact norm_eq_one_of_hasDerivWithinAt_sub_inner_smul (x := (x · i)) (V := fun r => V (x r) i)
    (fun r hr => (hasDerivWithinAt_pi.1 (hx r (hsub hr)) i).mono hsub) hC left_mem_uIcc (h1 i)
    right_mem_uIcc

/-- **Global existence and uniqueness on a product of unit spheres.** Let `V` be a continuously
differentiable velocity field which maps points of a finite-dimensional subspace `F` to vectors of
`F`. From initial points of norm one in `F`, the equation
`x_i' = V_i(x) - ⟪V_i(x), x_i⟫ x_i` has exactly one solution on the whole time axis. -/
theorem existsUnique_isIntegralCurve_sub_inner_smul [Fintype ι] {V : (ι → H) → ι → H}
    (hV : ContDiff ℝ 1 V) (F : Submodule ℝ H) [FiniteDimensional ℝ F]
    (hF : ∀ x : ι → H, (∀ i, x i ∈ F) → ∀ i, V x i ∈ F) {x₀ : ι → H} (h₀ : ∀ i, x₀ i ∈ F)
    (h1 : ∀ i, ‖x₀ i‖ = 1) :
    ∃! x : ℝ → ι → H, x 0 = x₀ ∧
      IsIntegralCurve x fun _ x i => V x i - ⟪V x i, x i⟫ • x i := by
  let W (y : ι → F) (i : ι) : F := F.orthogonalProjectionOnto (V (fun j => y j) i)
  have hW : ContDiff ℝ 1 W := contDiff_pi.2 fun i => F.orthogonalProjectionOnto.contDiff.comp
    ((contDiff_pi.1 hV i).comp (contDiff_pi.2 fun j => F.subtypeL.contDiff.comp
      (contDiff_apply ℝ (fun _ => F) j)))
  have hball {γ : ℝ → ι → F} {I : Set ℝ} (hI : I.OrdConnected) (h0 : (0 : ℝ) ∈ I)
      (hγ : IsIntegralCurveOn γ (fun _ y i => W y i - ⟪W y i, y i⟫ • y i) I)
      (hγ0 : γ 0 = fun i => ⟨x₀ i, h₀ i⟩) : MapsTo γ I (Metric.closedBall 0 1) := fun t ht => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => (norm_eq_one_of_isIntegralCurveOn_sub_inner_smul hW.continuous hI hγ h0
      (fun i => by simpa [hγ0] using h1 i) ht i).le
  obtain ⟨γ, hγ0, hγ⟩ := hW.sub_inner_smul.exists_isIntegralCurve_of_isCompact
    (x₀ := fun i => ⟨x₀ i, h₀ i⟩) (isCompact_closedBall 0 1)
    (fun T hT γ hγ hγ0 => hball ordConnected_Ico ⟨le_rfl, hT⟩ hγ hγ0)
    (fun T hT γ hγ hγ0 => hball ordConnected_Ioc ⟨hT, le_rfl⟩ hγ hγ0)
  have hγ' : IsIntegralCurve (fun t i => (γ t i : H))
      fun _ x i => V x i - ⟪V x i, x i⟫ • x i := fun t => hasDerivAt_pi.2 fun i => by
    refine (F.subtypeL.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.1 (hγ t) i)).congr_deriv ?_
    have hP : (W (γ t) i : H) = V (fun j => γ t j) i :=
      F.starProjection_eq_self_iff.2 (hF _ (fun j => (γ t j).property) i)
    simp [hP]
  refine ⟨fun t i => γ t i, ⟨by simp [hγ0], hγ'⟩, fun y hy => funext fun t => ?_⟩
  exact IsIntegralCurveOn.eqOn_of_contDiffAt (hy.2.isIntegralCurveOn univ)
    (hγ'.isIntegralCurveOn univ) isPreconnected_univ (fun t _ => hV.sub_inner_smul.contDiffAt)
    (mem_univ 0) (by simp [hy.1, hγ0]) (mem_univ t)
