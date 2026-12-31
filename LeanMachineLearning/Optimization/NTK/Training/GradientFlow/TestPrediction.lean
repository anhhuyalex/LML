/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.NTK.Training.GradientFlow.AffineDynamics
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.NormDerivBound
public import LeanMachineLearning.Optimization.NTK.Shallow.DatasetNTK
public import Mathlib.Analysis.Normed.Algebra.Exponential
import LeanMachineLearning.Optimization.NTK.Training.GradientFlow.Bootstrap
import LeanMachineLearning.Optimization.NTK.Training.GradientFlow.Convergence
import LeanMachineLearning.Optimization.NTK.Training.GradientFlow.Dynamics
import LeanMachineLearning.Optimization.NTK.Training.GradientFlow.LinearDynamics
import LeanMachineLearning.Optimization.NTK.Training.GradientFlow.ODEStability

/-!
# Gradient flow: test-point prediction

Prediction at a test point along a gradient flow, with the deterministic core
`abs_inner_displacement_add_frozenPrediction_le(_of_exp_decay)`.

## Main results and proof outline

* `NTK.hasDerivAt_predictionError_abs_le`, `NTK.abs_inner_displacement_add_frozenPrediction_le`,
  `NTK.abs_sub_le_of_abs_deriv_le_exp`,
  `NTK.abs_inner_displacement_add_frozenPrediction_le_of_exp_decay` : Deterministic
  test-point prediction error along a gradient flow, on a finite window and uniformly in time under
  exponential residual decay.

See
`LeanMachineLearning.Optimization.NTK.Training.GradientFlow`
for the overview of the whole development.
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Filter ConvexOpt
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius Topology

namespace NTK

variable {ι : Type*} {d m P : ℕ}

attribute [local instance]
  Matrix.frobeniusNormedAddCommGroup
  Matrix.frobeniusNormedSpace
  Matrix.frobeniusNormedRing
  Matrix.frobeniusNormedAlgebra

attribute [local instance 2000] instCompleteSpaceMatrix

/-! ### Test-Point Prediction Along a Gradient Flow

For a test input `x`, the linearized output change `⟪∇_θ f(x; θ₀), θ(t) - θ₀⟫` is compared with the
frozen-kernel prediction `-a ⬝ᵥ (r₀ - exp(-(t/m) K_∞) r₀)`, where `K_∞ a = k_∞` (`a = K_∞⁻¹ k_∞`
when `K_∞` is invertible). The comparison is a mean-value estimate whose pointwise derivative bound
involves only three drifts: Jacobian, cross-kernel `J(θ₀) ∇_θ f(x; θ₀)`, and residual versus the
matrix exponential (`residual_sub_matrix_exp_le`). -/

/-- Derivative along the flow of the test-feature projection of the displacement. -/
lemma hasDerivAt_inner_tangentFeature_displacement
    (f : ι → EuclideanSpace ℝ (Fin P) → ℝ) (X : Fin m → ι) (y : EuclideanSpace ℝ (Fin m))
    (g θ₀ : EuclideanSpace ℝ (Fin P)) {θ_traj : ℝ → EuclideanSpace ℝ (Fin P)} {t : ℝ}
    (hflow : HasDerivAt θ_traj (-gradient (mseLoss f X y) (θ_traj t)) t)
    (hdiff : ∀ β : Fin m, DifferentiableAt ℝ (fun θ' => f (X β) θ') (θ_traj t)) :
    HasDerivAt (fun s => ⟪g, θ_traj s - θ₀⟫)
      (-(m : ℝ)⁻¹ * ∑ α : Fin m, trainingResidual f X y (θ_traj t) α *
        ⟪g, tangentFeature f (X α) (θ_traj t)⟫) t := by
  have h := (hasDerivAt_const t g).inner ℝ (hflow.sub_const θ₀)
  refine h.congr_deriv ?_
  rw [gradient_mseLoss f X y _ hdiff]
  simp [inner_neg_right, inner_smul_right, inner_sum, Finset.mul_sum]

/-- Derivative of the frozen-kernel prediction curve `s ↦ -a ⬝ᵥ (r₀ - exp(-(s/m) K_inf) r₀)`, where
`K_inf` is symmetric and `K_inf a = k_inf`: it equals `-(1/m) k_inf ⬝ᵥ exp(-(s/m) K_inf) r₀`. -/
lemma hasDerivAt_frozenPrediction (K_inf : Matrix (Fin m) (Fin m) ℝ) (hK : K_inf.IsHermitian)
    (a k_inf : Fin m → ℝ) (hKa : K_inf *ᵥ a = k_inf) (r₀ : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    HasDerivAt (fun u : ℝ => -(a ⬝ᵥ (r₀.ofLp -
        NormedSpace.exp (-(u / (m : ℝ)) • K_inf) *ᵥ r₀.ofLp)))
      (-(m : ℝ)⁻¹ * (k_inf ⬝ᵥ (NormedSpace.exp (-(s / (m : ℝ)) • K_inf) *ᵥ r₀.ofLp))) s := by
  have hρ := matrix_exp_residual_trajectory_hasDerivAt K_inf r₀ s
  have h := ((hasDerivAt_const s (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin m))).inner ℝ hρ).sub_const
    (a ⬝ᵥ r₀.ofLp)
  have hfun : (fun u : ℝ => -(a ⬝ᵥ (r₀.ofLp -
        NormedSpace.exp (-(u / (m : ℝ)) • K_inf) *ᵥ r₀.ofLp))) = fun u : ℝ =>
      ⟪(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin m)),
        (WithLp.toLp 2 (NormedSpace.exp (-(u / (m : ℝ)) • K_inf) *ᵥ r₀.ofLp) :
          EuclideanSpace ℝ (Fin m))⟫ - a ⬝ᵥ r₀.ofLp := by
    funext u
    have hin : ⟪(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin m)),
        (WithLp.toLp 2 (NormedSpace.exp (-(u / (m : ℝ)) • K_inf) *ᵥ r₀.ofLp) :
          EuclideanSpace ℝ (Fin m))⟫ =
        a ⬝ᵥ (NormedSpace.exp (-(u / (m : ℝ)) • K_inf) *ᵥ r₀.ofLp) := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hin, dotProduct_sub]
    ring
  rw [hfun]
  refine h.congr_deriv ?_
  have hKt : K_infᵀ = K_inf := hK
  set v : Fin m → ℝ := NormedSpace.exp (-(s / (m : ℝ)) • K_inf) *ᵥ r₀.ofLp with hv
  have hin : ∀ u : Fin m → ℝ, ⟪(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin m)), WithLp.toLp 2 u⟫ =
      a ⬝ᵥ u := fun u => by simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [hin, inner_zero_left, add_zero, dotProduct_smul, Matrix.dotProduct_mulVec, smul_eq_mul]
  have : a ᵥ* K_inf = k_inf := by
    rw [← hKa, ← Matrix.vecMul_transpose, hKt]
  rw [this]

/-- Cauchy-Schwarz for the dot product of two vectors of `Fin m → ℝ`. -/
lemma abs_dotProduct_le_norm_mul_norm (u v : Fin m → ℝ) :
    |u ⬝ᵥ v| ≤ ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin m))‖ *
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ := by
  have := abs_real_inner_le_norm (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin m)) (WithLp.toLp 2 v)
  simpa [PiLp.inner_apply, dotProduct, mul_comm] using this

/-- **Three drifts.** The difference of the products `r ⬝ J g` and `k ⬝ ρ` is controlled by the
change of the matrix `J - J₀`, by the error `ε` of `J₀ g` as an approximation of `k`,
and by `r - ρ`. -/
lemma abs_dotProduct_mulVec_sub_dotProduct_le (J J₀ : Matrix (Fin m) (Fin P) ℝ)
    (g : EuclideanSpace ℝ (Fin P)) (k : Fin m → ℝ) (r ρ : EuclideanSpace ℝ (Fin m)) {ε : ℝ}
    (hk : ‖(WithLp.toLp 2 (J₀ *ᵥ g.ofLp) : EuclideanSpace ℝ (Fin m)) - WithLp.toLp 2 k‖ ≤ ε) :
    |r.ofLp ⬝ᵥ (J *ᵥ g.ofLp) - k ⬝ᵥ ρ.ofLp| ≤ ‖r‖ * (‖g‖ * ‖J - J₀‖ + ε) +
      ‖(WithLp.toLp 2 k : EuclideanSpace ℝ (Fin m))‖ * ‖r - ρ‖ := by
  have hdec : r.ofLp ⬝ᵥ (J *ᵥ g.ofLp) - k ⬝ᵥ ρ.ofLp = r.ofLp ⬝ᵥ ((J - J₀) *ᵥ g.ofLp) +
      r.ofLp ⬝ᵥ (J₀ *ᵥ g.ofLp - k) + k ⬝ᵥ (r - ρ).ofLp := by
    simp only [Matrix.sub_mulVec, dotProduct_sub, dotProduct_comm k r.ofLp, WithLp.ofLp_sub]
    ring
  have b1 : |r.ofLp ⬝ᵥ ((J - J₀) *ᵥ g.ofLp)| ≤ ‖r‖ * (‖J - J₀‖ * ‖g‖) :=
    (abs_dotProduct_le_norm_mul_norm _ _).trans
      (mul_le_mul_of_nonneg_left (mulVec_frobenius_norm_le (J - J₀) g) (norm_nonneg r))
  have b2 : |r.ofLp ⬝ᵥ (J₀ *ᵥ g.ofLp - k)| ≤ ‖r‖ * ε :=
    (abs_dotProduct_le_norm_mul_norm _ _).trans (mul_le_mul_of_nonneg_left hk (norm_nonneg r))
  have b3 := abs_dotProduct_le_norm_mul_norm k (r - ρ).ofLp
  rw [WithLp.toLp_ofLp] at b3
  rw [hdec]
  refine (abs_add_three _ _ _).trans ?_
  linarith only [b1, b2, b3]

/-- **Pointwise derivative of the test-point prediction error.** Along a gradient flow, the error
curve `e(s) = ⟪g, θ(s) - θ₀⟫ + a ⬝ᵥ (r₀ - exp(-(s/m) K_inf) r₀)` (with `K_inf` symmetric and
`K_inf a = k_inf`) is differentiable at `c` with `|e'(c)| ≤ (1/m) (‖r(c)‖ (‖g‖ ‖J(θ(c)) - J(θ₀)‖ +
ε_k) + ‖k_inf‖ ‖r(c) - exp(-(c/m) K_inf) r₀‖)`, where `ε_k` bounds `‖J(θ₀) g - k_inf‖`. The three
terms are the Jacobian drift, the cross-kernel error and the residual-versus-frozen-exponential
error; the estimate uses no smallness beyond them. -/
lemma hasDerivAt_predictionError_abs_le
    (f : ι → EuclideanSpace ℝ (Fin P) → ℝ) (X : Fin m → ι) (y : EuclideanSpace ℝ (Fin m))
    (hm : 0 < (m : ℝ)) {θ₀ : EuclideanSpace ℝ (Fin P)} {θ_traj : ℝ → EuclideanSpace ℝ (Fin P)}
    (g : EuclideanSpace ℝ (Fin P)) (K_inf : Matrix (Fin m) (Fin m) ℝ) (hKsymm : K_inf.IsHermitian)
    (a k_inf : Fin m → ℝ) (hKa : K_inf *ᵥ a = k_inf) (r₀ : EuclideanSpace ℝ (Fin m)) {c : ℝ}
    (hcflow : HasDerivAt θ_traj (-gradient (mseLoss f X y) (θ_traj c)) c)
    (hdiff : ∀ β : Fin m, DifferentiableAt ℝ (fun θ' => f (X β) θ') (θ_traj c)) {ε_k : ℝ}
    (hk : ‖(WithLp.toLp 2 (outputJacobian f X θ₀ *ᵥ g.ofLp) : EuclideanSpace ℝ (Fin m)) -
      WithLp.toLp 2 k_inf‖ ≤ ε_k) :
    ∃ e' : ℝ, HasDerivAt (fun s => ⟪g, θ_traj s - θ₀⟫ + a ⬝ᵥ (r₀.ofLp -
        NormedSpace.exp (-(s / (m : ℝ)) • K_inf) *ᵥ r₀.ofLp)) e' c ∧
      |e'| ≤ (m : ℝ)⁻¹ * (‖trainingResidual f X y (θ_traj c)‖ *
          (‖g‖ * ‖outputJacobian f X (θ_traj c) - outputJacobian f X θ₀‖ + ε_k) +
        ‖(WithLp.toLp 2 k_inf : EuclideanSpace ℝ (Fin m))‖ *
          ‖trainingResidual f X y (θ_traj c) -
            WithLp.toLp 2 (NormedSpace.exp (-(c / (m : ℝ)) • K_inf) *ᵥ r₀.ofLp)‖) := by
  have hd1 := hasDerivAt_inner_tangentFeature_displacement f X y g θ₀ hcflow hdiff
  have hd2 := (hasDerivAt_frozenPrediction K_inf hKsymm a k_inf hKa r₀ c).neg
  have hd2' : HasDerivAt (fun u : ℝ => a ⬝ᵥ (r₀.ofLp -
      NormedSpace.exp (-(u / (m : ℝ)) • K_inf) *ᵥ r₀.ofLp))
      ((m : ℝ)⁻¹ * (k_inf ⬝ᵥ (NormedSpace.exp (-(c / (m : ℝ)) • K_inf) *ᵥ r₀.ofLp))) c := by
    convert hd2 using 1
    · funext u
      simp
    · ring
  refine ⟨_, hd1.add hd2', ?_⟩
  generalize trainingResidual f X y (θ_traj c) = rc
  have hsum : ∑ α : Fin m, rc α * ⟪g, tangentFeature f (X α) (θ_traj c)⟫ =
      rc.ofLp ⬝ᵥ (outputJacobian f X (θ_traj c) *ᵥ g.ofLp) := by
    simp only [dotProduct, Matrix.mulVec, outputJacobian, Matrix.of_apply, tangentFeature,
      PiLp.inner_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    congr 1
  rw [hsum]
  have hexp (u v : ℝ) : -(m : ℝ)⁻¹ * u + (m : ℝ)⁻¹ * v = -((m : ℝ)⁻¹ * (u - v)) := by ring
  rw [hexp, abs_neg, abs_mul, abs_of_pos (inv_pos.2 hm)]
  exact mul_le_mul_of_nonneg_left
    (abs_dotProduct_mulVec_sub_dotProduct_le _ _ g k_inf rc (WithLp.toLp 2 _) hk)
    (inv_nonneg.2 hm.le)

/-- The test-point prediction error is continuous on `[0, ∞)` along a forward gradient flow. -/
lemma continuousOn_predictionError {L : EuclideanSpace ℝ (Fin P) → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin P)} {θ_traj : ℝ → EuclideanSpace ℝ (Fin P)}
    (hflow : ForwardGFTrajectory L θ₀ θ_traj) (g : EuclideanSpace ℝ (Fin P))
    (K_inf : Matrix (Fin m) (Fin m) ℝ) (a : Fin m → ℝ) (r₀ : EuclideanSpace ℝ (Fin m)) :
    ContinuousOn (fun s => ⟪g, θ_traj s - θ₀⟫ + a ⬝ᵥ (r₀.ofLp -
      NormedSpace.exp (-(s / (m : ℝ)) • K_inf) *ᵥ r₀.ofLp)) (Set.Ici 0) := by
  have hexp : Continuous fun s : ℝ => NormedSpace.exp (-(s / (m : ℝ)) • K_inf) *ᵥ r₀.ofLp :=
    continuous_iff_continuousAt.2 fun s => (PiLp.continuous_ofLp 2 _).continuousAt.comp
      (matrix_exp_residual_trajectory_hasDerivAt K_inf r₀ s).continuousAt
  exact (continuousOn_const.inner (hflow.continuousOn.sub continuousOn_const)).add
    (Continuous.dotProduct continuous_const (continuous_const.sub hexp)).continuousOn

/-- **The training residual on a finite window.** Along a forward gradient flow of the MSE loss the
residual does not grow, and if the empirical kernel stays within `ε_K` of a positive semidefinite
matrix `K_inf`, the residual stays within `m⁻¹ ε_K ‖r₀‖ s` of `exp(-(s/m) K_inf) r₀`. -/
lemma norm_trainingResidual_le_and_sub_matrix_exp_le
    (f : ι → EuclideanSpace ℝ (Fin P) → ℝ) (X : Fin m → ι) (y : EuclideanSpace ℝ (Fin m))
    (hm : 0 < (m : ℝ)) {θ₀ : EuclideanSpace ℝ (Fin P)} {θ_traj : ℝ → EuclideanSpace ℝ (Fin P)}
    (hflow : ForwardGFTrajectory (mseLoss f X y) θ₀ θ_traj)
    (hdiff : ∀ t : ℝ, ∀ β : Fin m, DifferentiableAt ℝ (fun θ' => f (X β) θ') (θ_traj t))
    {T : ℝ} (hT : 0 ≤ T) {K_inf : Matrix (Fin m) (Fin m) ℝ} (hK_inf : K_inf.PosSemidef) {ε_K : ℝ}
    (hK : ∀ s ∈ Set.Icc 0 T, ‖empiricalNTKMatrix f X (θ_traj s) - K_inf‖ ≤ ε_K) {s : ℝ}
    (hs : s ∈ Set.Icc 0 T) :
    ‖trainingResidual f X y (θ_traj s)‖ ≤ ‖trainingResidual f X y θ₀‖ ∧
      ‖trainingResidual f X y (θ_traj s) - WithLp.toLp 2 (NormedSpace.exp (-(s / (m : ℝ)) •
        K_inf) *ᵥ (trainingResidual f X y θ₀).ofLp)‖ ≤
          (m : ℝ)⁻¹ * (ε_K * ‖trainingResidual f X y θ₀‖) * s := by
  have hrc : ContinuousOn (fun s => trainingResidual f X y (θ_traj s)) (Set.Icc 0 T) :=
    continuousOn_trainingResidual_comp f X y
      (hflow.continuousOn.mono Set.Icc_subset_Ici_self) fun t _ => hdiff t
  have hode : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt (fun s => trainingResidual f X y (θ_traj s))
      (WithLp.toLp 2 (-(m : ℝ)⁻¹ • ((empiricalNTKMatrix f X (θ_traj t)) *ᵥ
        (trainingResidual f X y (θ_traj t)).ofLp))) t := fun t ht =>
    gradient_flow_residual_vector_ode f X y t (hflow.ode t ht.1) (hdiff t)
  have hpsd : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ v : EuclideanSpace ℝ (Fin m),
      0 ≤ v.ofLp ⬝ᵥ (empiricalNTKMatrix f X (θ_traj s) *ᵥ v.ofLp) := fun s _ v => by
    simpa using dotProduct_mulVec_nonneg_of_posSemidef
      (empiricalNTKMatrix_posSemidef f X (θ_traj s)) v
  constructor
  · simpa [hflow.init] using residual_norm_exponential_decay_timeVarying_Icc
      (fun s => empiricalNTKMatrix f X (θ_traj s)) 0 T _
      (fun s hs v => by simpa using hpsd s hs v) hrc hode hm s hs
  · simpa only [hflow.init] using residual_sub_matrix_exp_le
      (fun s => empiricalNTKMatrix f X (θ_traj s)) K_inf _ hT hm hrc hode hpsd
      (fun v => by simpa using dotProduct_mulVec_nonneg_of_posSemidef hK_inf v) hK s hs

/-- **Deterministic test-point prediction error along a gradient flow.** Let `θ(t)` be a forward
gradient flow of the MSE loss of `f` on `X`, `g = ∇_θ f(x; θ₀)` the tangent feature at a test input
`x`, `r₀` the initial residual, and `K_inf`, `k_inf` a symmetric positive semidefinite kernel matrix
and cross-kernel vector with `K_inf a = k_inf`. If on `[0, T]` the Jacobian stays within `ε_J` of
`J(θ₀)`, the empirical kernel within `ε_K` of `K_inf`, and `J(θ₀) g` within `ε_k` of `k_inf`, then
for
`t ∈ [0, T]`
`|⟪g, θ(t) - θ₀⟫ + a ⬝ᵥ (r₀ - exp(-(t/m) K_inf) r₀)| ≤ t m⁻¹ (‖g‖ ε_J ‖r₀‖ + ε_k ‖r₀‖ +
‖k_inf‖ m⁻¹ ε_K ‖r₀‖ T)`.
With `a = K_inf⁻¹ k_inf` this says the linearized output change `⟪g, θ(t) - θ₀⟫` equals the
kernel-regression prediction `k_inf K_inf⁻¹ (I - exp(-(t/m) K_inf)) (y - f₀)` up to the stated
error.
The proof is a mean-value estimate on the error curve, whose derivative is bounded pointwise by the
three drifts (Jacobian, cross-kernel, residual-vs-exponential); no integral formula is used. -/
theorem abs_inner_displacement_add_frozenPrediction_le
    (f : ι → EuclideanSpace ℝ (Fin P) → ℝ) (X : Fin m → ι) (y : EuclideanSpace ℝ (Fin m))
    (hm : 0 < (m : ℝ)) {θ₀ : EuclideanSpace ℝ (Fin P)} {θ_traj : ℝ → EuclideanSpace ℝ (Fin P)}
    (hflow : ForwardGFTrajectory (mseLoss f X y) θ₀ θ_traj)
    (hdiff : ∀ t : ℝ, ∀ β : Fin m, DifferentiableAt ℝ (fun θ' => f (X β) θ') (θ_traj t))
    (g : EuclideanSpace ℝ (Fin P)) {T : ℝ} (hT : 0 ≤ T)
    (K_inf : Matrix (Fin m) (Fin m) ℝ) (hK_inf : K_inf.PosSemidef)
    (a k_inf : Fin m → ℝ) (hKa : K_inf *ᵥ a = k_inf) {ε_J ε_K ε_k : ℝ}
    (hJ : ∀ s ∈ Set.Icc 0 T, ‖outputJacobian f X (θ_traj s) - outputJacobian f X θ₀‖ ≤ ε_J)
    (hK : ∀ s ∈ Set.Icc 0 T, ‖empiricalNTKMatrix f X (θ_traj s) - K_inf‖ ≤ ε_K)
    (hk : ‖(WithLp.toLp 2 (outputJacobian f X θ₀ *ᵥ g.ofLp) : EuclideanSpace ℝ (Fin m)) -
      WithLp.toLp 2 k_inf‖ ≤ ε_k) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      |⟪g, θ_traj t - θ₀⟫ + a ⬝ᵥ ((trainingResidual f X y θ₀).ofLp -
          NormedSpace.exp (-(t / (m : ℝ)) • K_inf) *ᵥ (trainingResidual f X y θ₀).ofLp)| ≤
        t * ((m : ℝ)⁻¹ * (‖g‖ * ε_J * ‖trainingResidual f X y θ₀‖ +
          ε_k * ‖trainingResidual f X y θ₀‖ + ‖(WithLp.toLp 2 k_inf : EuclideanSpace ℝ (Fin m))‖ *
            ((m : ℝ)⁻¹ * (ε_K * ‖trainingResidual f X y θ₀‖) * T))) := by
  intro t ht
  have hεK : 0 ≤ ε_K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, hT⟩)
  have hεJ : 0 ≤ ε_J := (norm_nonneg _).trans (hJ 0 ⟨le_rfl, hT⟩)
  have hεk : 0 ≤ ε_k := (norm_nonneg _).trans hk
  have hmean := norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo
    (C := (m : ℝ)⁻¹ * (‖g‖ * ε_J * ‖trainingResidual f X y θ₀‖ +
      ε_k * ‖trainingResidual f X y θ₀‖ + ‖(WithLp.toLp 2 k_inf : EuclideanSpace ℝ (Fin m))‖ *
        ((m : ℝ)⁻¹ * (ε_K * ‖trainingResidual f X y θ₀‖) * T)))
    ((continuousOn_predictionError hflow g K_inf a (trainingResidual f X y θ₀)).mono
      Set.Icc_subset_Ici_self) (fun c hc => ?_) (Set.left_mem_Icc.2 hT) ht
  · rw [sub_zero, abs_of_nonneg ht.1, mul_comm _ t] at hmean
    simpa [hflow.init] using hmean
  obtain ⟨e', hde, hbe⟩ := hasDerivAt_predictionError_abs_le f X y hm g K_inf hK_inf.isHermitian a
    k_inf hKa (trainingResidual f X y θ₀) (hflow.ode c hc.1) (hdiff c) hk
  have hcI := Set.Ioo_subset_Icc_self hc
  obtain ⟨hr, hρ⟩ :=
    norm_trainingResidual_le_and_sub_matrix_exp_le f X y hm hflow hdiff hT hK_inf hK hcI
  have hρ' := hρ.trans (mul_le_mul_of_nonneg_left hc.2.le (by positivity))
  refine ⟨e', hde, hbe.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hm.le))⟩
  have h1 := mul_le_mul hr (add_le_add_left (mul_le_mul_of_nonneg_left (hJ c hcI) (norm_nonneg g))
    ε_k) (by positivity) (norm_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left hρ'
    (norm_nonneg (WithLp.toLp 2 k_inf : EuclideanSpace ℝ (Fin m)))
  linarith only [h1, h2]

/-- **Exponentially decaying derivative gives a small tail.** If `e` is continuous on `[S, ∞)` and
differentiable on `(S, ∞)` with `|e'(s)| ≤ B exp(-ν s)`, `ν > 0`, then for every `t ≥ S`,
`|e t - e S| ≤ (B / ν) exp(-ν S)`. -/
lemma abs_sub_le_of_abs_deriv_le_exp {e : ℝ → ℝ} {S B ν : ℝ} (hν : 0 < ν)
    (hec : ContinuousOn e (Set.Ici S))
    (hd : ∀ s, S < s → ∃ e' : ℝ, HasDerivAt e e' s ∧ |e'| ≤ B * Real.exp (-ν * s))
    {t : ℝ} (ht : S ≤ t) : |e t - e S| ≤ B / ν * Real.exp (-ν * S) := by
  have hB : 0 ≤ B := by
    obtain ⟨e', -, hb⟩ := hd (S + 1) (by linarith)
    exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((abs_nonneg _).trans hb)
  have hexp (s : ℝ) : HasDerivAt (fun s => -(B / ν * Real.exp (-ν * s)))
      (B * Real.exp (-ν * s)) s := by
    refine (((hasDerivAt_id s).const_mul (-ν)).exp.const_mul (B / ν)).fun_neg.congr_deriv ?_
    simp only [id_eq]
    field_simp
  choose! e' he' hb using hd
  have h := norm_le_add_sub_of_inner_deriv_le (e := fun s => e s - e S)
    ((hec.mono Set.Icc_subset_Ici_self).sub continuousOn_const)
    (fun s hs => (he' s hs.1).sub_const (e S)) (fun s _ => (hexp s).continuousAt.continuousWithinAt)
    (fun s _ => hexp s) (fun s _ => by positivity) (fun s hs => (real_inner_le_norm _ _).trans ?_)
    (Set.right_mem_Icc.2 ht)
  · rw [sub_self, norm_zero, Real.norm_eq_abs] at h
    have hpos : 0 ≤ B / ν * Real.exp (-ν * t) := by positivity
    linarith only [h, hpos]
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hb s hs.1) (norm_nonneg _)

/-- **Uniform-in-time prediction error under exponential residual decay.** Suppose, in addition to
the hypotheses of `abs_inner_displacement_add_frozenPrediction_le` on a window `[0, S]`, that the
Jacobian drift is bounded by `ε_J` for *all* times, the residual decays like
`‖r(s)‖ ≤ ‖r₀‖ exp(-ν s)`, and `K_inf` has a spectral gap `lam` with `ν ≤ lam / m`. Then for every
`t ≥ 0`, the prediction error `|⟪g, θ(t) - θ₀⟫ + a ⬝ᵥ (r₀ - exp(-(t/m) K_inf) r₀)|` is at most the
finite-window bound `S m⁻¹ (‖g‖ ε_J ‖r₀‖ + ε_k ‖r₀‖ + ‖k_inf‖ m⁻¹ ε_K ‖r₀‖ S)` plus the tail
`(m⁻¹ ‖r₀‖ (‖g‖ ε_J + ε_k + 2 ‖k_inf‖) / ν) exp(-ν S)`. On `[0, S]` this is the finite-time
theorem; beyond `S` the error curve has derivative bounded by a multiple of `exp(-ν s)` (residual
and frozen residual both decay), so it moves by at most the tail
(`abs_sub_le_of_abs_deriv_le_exp`). -/
theorem abs_inner_displacement_add_frozenPrediction_le_of_exp_decay
    (f : ι → EuclideanSpace ℝ (Fin P) → ℝ) (X : Fin m → ι) (y : EuclideanSpace ℝ (Fin m))
    (hm : 0 < (m : ℝ)) {θ₀ : EuclideanSpace ℝ (Fin P)} {θ_traj : ℝ → EuclideanSpace ℝ (Fin P)}
    (hflow : ForwardGFTrajectory (mseLoss f X y) θ₀ θ_traj)
    (hdiff : ∀ t : ℝ, ∀ β : Fin m, DifferentiableAt ℝ (fun θ' => f (X β) θ') (θ_traj t))
    (g : EuclideanSpace ℝ (Fin P)) {S : ℝ} (hS : 0 ≤ S)
    (K_inf : Matrix (Fin m) (Fin m) ℝ) (hK_inf : K_inf.PosSemidef) {lam : ℝ}
    (hlam : ∀ v : EuclideanSpace ℝ (Fin m), lam * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (K_inf *ᵥ v.ofLp))
    (a k_inf : Fin m → ℝ) (hKa : K_inf *ᵥ a = k_inf) {ε_J ε_K ε_k ν : ℝ} (hν : 0 < ν)
    (hνlam : ν ≤ lam / m)
    (hJ : ∀ s : ℝ, 0 ≤ s → ‖outputJacobian f X (θ_traj s) - outputJacobian f X θ₀‖ ≤ ε_J)
    (hK : ∀ s ∈ Set.Icc 0 S, ‖empiricalNTKMatrix f X (θ_traj s) - K_inf‖ ≤ ε_K)
    (hk : ‖(WithLp.toLp 2 (outputJacobian f X θ₀ *ᵥ g.ofLp) : EuclideanSpace ℝ (Fin m)) -
      WithLp.toLp 2 k_inf‖ ≤ ε_k)
    (hr : ∀ s : ℝ, 0 ≤ s → ‖trainingResidual f X y (θ_traj s)‖ ≤
      ‖trainingResidual f X y θ₀‖ * Real.exp (-ν * s)) :
    ∀ t : ℝ, 0 ≤ t →
      |⟪g, θ_traj t - θ₀⟫ + a ⬝ᵥ ((trainingResidual f X y θ₀).ofLp -
          NormedSpace.exp (-(t / (m : ℝ)) • K_inf) *ᵥ (trainingResidual f X y θ₀).ofLp)| ≤
        S * ((m : ℝ)⁻¹ * (‖g‖ * ε_J * ‖trainingResidual f X y θ₀‖ +
          ε_k * ‖trainingResidual f X y θ₀‖ + ‖(WithLp.toLp 2 k_inf : EuclideanSpace ℝ (Fin m))‖ *
            ((m : ℝ)⁻¹ * (ε_K * ‖trainingResidual f X y θ₀‖) * S))) +
        ((m : ℝ)⁻¹ * ‖trainingResidual f X y θ₀‖ * (‖g‖ * ε_J + ε_k +
          2 * ‖(WithLp.toLp 2 k_inf : EuclideanSpace ℝ (Fin m))‖)) / ν * Real.exp (-ν * S) := by
  have hfin := abs_inner_displacement_add_frozenPrediction_le f X y hm hflow hdiff g hS K_inf hK_inf
    a k_inf hKa (fun s hs => hJ s hs.1) hK hk
  have hεJ : 0 ≤ ε_J := (norm_nonneg _).trans (hJ 0 le_rfl)
  have hεk : 0 ≤ ε_k := (norm_nonneg _).trans hk
  have hεK : 0 ≤ ε_K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, hS⟩)
  intro t ht
  rcases le_total t S with hts | hSt
  · refine (hfin t ⟨ht, hts⟩).trans
      ((mul_le_mul_of_nonneg_right hts (by positivity)).trans (le_add_of_nonneg_right ?_))
    positivity
  have htail := abs_sub_le_of_abs_deriv_le_exp hν
    ((continuousOn_predictionError hflow g K_inf a (trainingResidual f X y θ₀)).mono
      (Set.Ici_subset_Ici.2 hS)) (B := (m : ℝ)⁻¹ * ‖trainingResidual f X y θ₀‖ * (‖g‖ * ε_J + ε_k +
        2 * ‖(WithLp.toLp 2 k_inf : EuclideanSpace ℝ (Fin m))‖)) (fun s hs => ?_) hSt
  · have h := (abs_sub_abs_le_abs_sub _ _).trans htail
    linarith only [h, hfin S ⟨hS, le_rfl⟩]
  have hs0 : 0 ≤ s := hS.trans hs.le
  obtain ⟨e', hde, hbe⟩ := hasDerivAt_predictionError_abs_le f X y hm g K_inf hK_inf.isHermitian a
    k_inf hKa (trainingResidual f X y θ₀) (hflow.ode s (hS.trans_lt hs)) (hdiff s) hk
  refine ⟨e', hde, hbe.trans ?_⟩
  have hνs := mul_le_mul_of_nonneg_right hνlam hs0
  have hexp : Real.exp (-(lam / m) * s) ≤ Real.exp (-ν * s) :=
    Real.exp_le_exp.2 (by linarith only [hνs])
  have hρ := (matrix_exp_residual_decay K_inf (trainingResidual f X y θ₀) lam hlam hm s hs0).trans
    (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))
  have h1 := mul_le_mul (hr s hs0) (add_le_add_left (mul_le_mul_of_nonneg_left (hJ s hs0)
    (norm_nonneg g)) ε_k) (by positivity) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hr s hs0) hρ))
    (norm_nonneg (WithLp.toLp 2 k_inf : EuclideanSpace ℝ (Fin m)))
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (inv_nonneg.2 hm.le)).trans_eq ?_
  ring

end NTK

end
