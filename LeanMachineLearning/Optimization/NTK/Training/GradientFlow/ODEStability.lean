/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.NTK.Training.GradientFlow.InfiniteWidth
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.NormDerivBound
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
import LeanMachineLearning.Optimization.NTK.Foundations.MatrixUtil
import LeanMachineLearning.Optimization.NTK.Training.GradientFlow.Convergence
import LeanMachineLearning.Optimization.NTK.Training.GradientFlow.Dynamics
import LeanMachineLearning.Optimization.NTK.Training.GradientFlow.LinearDynamics
import TauCeti.Data.Matrix.Basic

/-!
# Stability of linear ODEs under coefficient perturbation

Generic, network-independent estimate comparing `r' = -(1/m) K(t) r` with the frozen dynamics
`s' = -(1/m) K_∞ s`.

## Main results and proof outline

* `NTK.norm_sub_le_of_linear_ode_perturbation` : **Generic** stability of `r' = -A(t) r`
  against `s' = -B(t) s` for PSD `A`: `‖r - s‖ ≤ ‖r(0) - s(0)‖ + a t` if `‖A - B‖ ‖s‖ ≤ a`.
* `NTK.residual_sub_frozen_residual_le` : Specialization to the NTK residual dynamics with
  coefficients `K(t) / m` and `K_∞ / m`.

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

/-! ### Stability of Linear ODEs under Coefficient Perturbation

Generic, network-independent stability estimate used to compare the actual residual dynamics
`r' = -(1 / m) K(t) r` with the frozen dynamics `s' = -(1 / m) K_∞ s`. -/

section LinearODECoefficientPerturbation

/-- One-point estimate behind coefficient-perturbation stability: if `A` is PSD then the error
`e = r - s` between solutions of `r' = -A r` and `s' = -B s` satisfies
`⟪e, e'⟫ ≤ ‖e‖ ‖A - B‖ ‖s‖`. -/
private lemma inner_sub_le_of_psd_coefficient (A B : Matrix (Fin m) (Fin m) ℝ)
    (r s : EuclideanSpace ℝ (Fin m))
    (hA : ∀ v : EuclideanSpace ℝ (Fin m), 0 ≤ v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)) :
    ⟪r - s, (WithLp.toLp 2 (-(A *ᵥ r.ofLp)) : EuclideanSpace ℝ (Fin m)) -
        WithLp.toLp 2 (-(B *ᵥ s.ofLp))⟫ ≤ ‖r - s‖ * (‖A - B‖ * ‖s‖) := by
  have hvec : (WithLp.toLp 2 (-(A *ᵥ r.ofLp)) : EuclideanSpace ℝ (Fin m)) -
      WithLp.toLp 2 (-(B *ᵥ s.ofLp)) =
      -(WithLp.toLp 2 (A *ᵥ (r - s).ofLp) : EuclideanSpace ℝ (Fin m)) -
        WithLp.toLp 2 ((A - B) *ᵥ s.ofLp) := by
    ext i
    simp [Matrix.mulVec_sub, Matrix.sub_mulVec]
    ring
  rw [hvec, inner_sub_right, inner_neg_right, inner_toLp_mulVec_eq_dotProduct]
  have h1 := hA (r - s)
  have h2 : -⟪r - s, (WithLp.toLp 2 ((A - B) *ᵥ s.ofLp) : EuclideanSpace ℝ (Fin m))⟫ ≤
      ‖r - s‖ * (‖A - B‖ * ‖s‖) := by
    calc -⟪r - s, (WithLp.toLp 2 ((A - B) *ᵥ s.ofLp) : EuclideanSpace ℝ (Fin m))⟫
        ≤ |⟪r - s, (WithLp.toLp 2 ((A - B) *ᵥ s.ofLp) : EuclideanSpace ℝ (Fin m))⟫| := neg_le_abs _
      _ ≤ ‖r - s‖ * ‖(WithLp.toLp 2 ((A - B) *ᵥ s.ofLp) : EuclideanSpace ℝ (Fin m))‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖r - s‖ * (‖A - B‖ * ‖s‖) :=
          mul_le_mul_of_nonneg_left (mulVec_frobenius_norm_le (A - B) s) (norm_nonneg _)
  linarith

/-- **Stability of linear ODEs under coefficient perturbation (PSD case).** Let `r' = -A(t) r` and
`s' = -B(t) s` on `[0, T]` with `A(t)` positive semidefinite, and suppose
`‖A(t) - B(t)‖ ‖s(t)‖ ≤ a` there. Then `‖r(t) - s(t)‖ ≤ ‖r(0) - s(0)‖ + a t` for `t ∈ [0, T]`.
The equation for `r` is only needed on `(0, T)`, with `r` continuous on `[0, T]`, so forward-time
trajectories qualify.
The PSD hypothesis on `A` removes any exponential Grönwall factor: the dissipative part
`-⟪e, A e⟫` of the error equation is nonpositive and only the forcing `(A - B) s` remains.
Independent of neural networks, initialization and width. -/
theorem norm_sub_le_of_linear_ode_perturbation
    (A B : ℝ → Matrix (Fin m) (Fin m) ℝ) (r s : ℝ → EuclideanSpace ℝ (Fin m)) {T a : ℝ}
    (hT : 0 ≤ T) (hrc : ContinuousOn r (Set.Icc 0 T))
    (hr : ∀ t ∈ Set.Ioo 0 T, HasDerivAt r (WithLp.toLp 2 (-(A t *ᵥ (r t).ofLp))) t)
    (hs : ∀ t ∈ Set.Icc 0 T, HasDerivAt s (WithLp.toLp 2 (-(B t *ᵥ (s t).ofLp))) t)
    (hA : ∀ t ∈ Set.Icc 0 T, ∀ v : EuclideanSpace ℝ (Fin m), 0 ≤ v.ofLp ⬝ᵥ (A t *ᵥ v.ofLp))
    (hab : ∀ t ∈ Set.Icc 0 T, ‖A t - B t‖ * ‖s t‖ ≤ a) :
    ∀ t ∈ Set.Icc 0 T, ‖r t - s t‖ ≤ ‖r 0 - s 0‖ + a * t := by
  intro t ht
  have ha : 0 ≤ a :=
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hab 0 ⟨le_rfl, hT⟩)
  have hsc : ContinuousOn s (Set.Icc 0 T) := fun t ht => (hs t ht).continuousAt.continuousWithinAt
  have h := norm_le_add_sub_of_inner_deriv_le (B := fun τ => a * τ) (B' := fun _ => a)
    (hrc.sub hsc) (fun τ hτ => (hr τ hτ).sub (hs τ (Set.Ioo_subset_Icc_self hτ))) (by fun_prop)
    (fun τ _ => by simpa using (hasDerivAt_id τ).const_mul a) (fun _ _ => ha) (fun τ hτ => ?_) ht
  · simpa using h
  have hτ' := Set.Ioo_subset_Icc_self hτ
  refine (inner_sub_le_of_psd_coefficient (A τ) (B τ) (r τ) (s τ) (hA τ hτ')).trans ?_
  rw [mul_comm a]
  exact mul_le_mul_of_nonneg_left (hab τ hτ') (norm_nonneg _)

/-- **Residual vs. frozen-kernel residual.** Specialization of
`norm_sub_le_of_linear_ode_perturbation` to `A t = (1 / m) K t` and `B t = (1 / m) K_inf`, i.e. to
the NTK residual dynamics: if the kernel `K t` is positive semidefinite along `[0, T]` and
`‖K t - K_inf‖ ‖s t‖ ≤ b`, then `‖r t - s t‖ ≤ ‖r 0 - s 0‖ + (1 / m) b t`. -/
theorem residual_sub_frozen_residual_le
    (K : ℝ → Matrix (Fin m) (Fin m) ℝ) (K_inf : Matrix (Fin m) (Fin m) ℝ)
    (r s : ℝ → EuclideanSpace ℝ (Fin m)) {T b : ℝ} (hT : 0 ≤ T)
    (hrc : ContinuousOn r (Set.Icc 0 T))
    (hr : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt r (WithLp.toLp 2 (-(m : ℝ)⁻¹ • (K t *ᵥ (r t).ofLp))) t)
    (hs : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt s (WithLp.toLp 2 (-(m : ℝ)⁻¹ • (K_inf *ᵥ (s t).ofLp))) t)
    (hK : ∀ t ∈ Set.Icc 0 T, ∀ v : EuclideanSpace ℝ (Fin m), 0 ≤ v.ofLp ⬝ᵥ (K t *ᵥ v.ofLp))
    (hb : ∀ t ∈ Set.Icc 0 T, ‖K t - K_inf‖ * ‖s t‖ ≤ b) :
    ∀ t ∈ Set.Icc 0 T, ‖r t - s t‖ ≤ ‖r 0 - s 0‖ + (m : ℝ)⁻¹ * b * t := by
  have hcoeff : ∀ (M : Matrix (Fin m) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)),
      (-(m : ℝ)⁻¹ • (M *ᵥ v.ofLp) : Fin m → ℝ) = -(((m : ℝ)⁻¹ • M) *ᵥ v.ofLp) := by
    intro M v
    rw [Matrix.smul_mulVec, neg_smul]
  have h := norm_sub_le_of_linear_ode_perturbation (fun t => (m : ℝ)⁻¹ • K t)
    (fun _ => (m : ℝ)⁻¹ • K_inf) r s (a := (m : ℝ)⁻¹ * b) hT hrc
    (fun t ht => by simpa only [hcoeff] using hr t ht)
    (fun t ht => by simpa only [hcoeff] using hs t ht)
    (fun t ht v => by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg m)) (hK t ht v))
    (fun t ht => by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg m)),
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb t ht) (inv_nonneg.2 (Nat.cast_nonneg m)))
  exact h

/-- **Actual residual vs. the frozen matrix-exponential residual.** If `r' = -(1 / m) K(t) r` on
`[0, T]` with `K(t)` and `K_inf` positive semidefinite and `‖K(t) - K_inf‖ ≤ ε_K` there, then
`‖r(t) - exp(-(t / m) K_inf) r(0)‖ ≤ (1 / m) ε_K ‖r(0)‖ t`. The frozen residual starts at the same
initial condition and its norm never exceeds `‖r(0)‖` (positive semidefiniteness of `K_inf`), which
is what makes the coefficient error `‖K - K_inf‖ ‖s‖` controlled by `ε_K ‖r(0)‖`. -/
theorem residual_sub_matrix_exp_le
    (K : ℝ → Matrix (Fin m) (Fin m) ℝ) (K_inf : Matrix (Fin m) (Fin m) ℝ)
    (r : ℝ → EuclideanSpace ℝ (Fin m)) {T ε_K : ℝ} (hT : 0 ≤ T) (hm : 0 < (m : ℝ))
    (hrc : ContinuousOn r (Set.Icc 0 T))
    (hr : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt r (WithLp.toLp 2 (-(m : ℝ)⁻¹ • (K t *ᵥ (r t).ofLp))) t)
    (hK : ∀ t ∈ Set.Icc 0 T, ∀ v : EuclideanSpace ℝ (Fin m), 0 ≤ v.ofLp ⬝ᵥ (K t *ᵥ v.ofLp))
    (hK_inf : ∀ v : EuclideanSpace ℝ (Fin m), 0 ≤ v.ofLp ⬝ᵥ (K_inf *ᵥ v.ofLp))
    (hb : ∀ t ∈ Set.Icc 0 T, ‖K t - K_inf‖ ≤ ε_K) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖r t - (WithLp.toLp 2 ((NormedSpace.exp (-(t / (m : ℝ)) • K_inf)) *ᵥ (r 0).ofLp) :
        EuclideanSpace ℝ (Fin m))‖ ≤ (m : ℝ)⁻¹ * (ε_K * ‖r 0‖) * t := by
  have hε_K : 0 ≤ ε_K := (norm_nonneg _).trans (hb 0 ⟨le_rfl, hT⟩)
  have hs0 : (WithLp.toLp 2 ((NormedSpace.exp (-(0 / (m : ℝ)) • K_inf)) *ᵥ (r 0).ofLp) :
      EuclideanSpace ℝ (Fin m)) = r 0 := by simp
  have h := residual_sub_frozen_residual_le K K_inf r
    (fun t => (WithLp.toLp 2 ((NormedSpace.exp (-(t / (m : ℝ)) • K_inf)) *ᵥ (r 0).ofLp) :
      EuclideanSpace ℝ (Fin m))) (b := ε_K * ‖r 0‖) hT hrc hr
    (fun t _ => matrix_exp_residual_trajectory_hasDerivAt K_inf (r 0) t) hK
    (fun t ht => mul_le_mul (hb t ht) (by
      simpa using matrix_exp_residual_decay K_inf (r 0) 0
        (fun v => by simpa using hK_inf v) hm t ht.1) (norm_nonneg _) hε_K)
  intro t ht
  have := h t ht
  simpa [hs0] using this

/-- **Eigenmodes of the actual residual.** Under the hypotheses of `residual_sub_matrix_exp_le`,
each eigenmode of the training residual follows the frozen-kernel decay up to the lazy-training
error:
`|⟪v_k, r(t)⟫ - exp(-(t/m) λ_k) ⟪v_k, r(0)⟫| ≤ (1/m) ε_K ‖r(0)‖ t`, where `(λ_k, v_k)` are the
eigenpairs of the positive semidefinite limiting kernel `K_inf`. -/
theorem abs_inner_eigenvector_residual_sub_mode_le
    (K : ℝ → Matrix (Fin m) (Fin m) ℝ) {K_inf : Matrix (Fin m) (Fin m) ℝ}
    (hK_inf : K_inf.PosSemidef) (r : ℝ → EuclideanSpace ℝ (Fin m)) {T ε_K : ℝ} (hT : 0 ≤ T)
    (hm : 0 < (m : ℝ)) (hrc : ContinuousOn r (Set.Icc 0 T))
    (hr : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt r (WithLp.toLp 2 (-(m : ℝ)⁻¹ • (K t *ᵥ (r t).ofLp))) t)
    (hK : ∀ t ∈ Set.Icc 0 T, ∀ v : EuclideanSpace ℝ (Fin m), 0 ≤ v.ofLp ⬝ᵥ (K t *ᵥ v.ofLp))
    (hb : ∀ t ∈ Set.Icc 0 T, ‖K t - K_inf‖ ≤ ε_K) (k : Fin m) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      |⟪hK_inf.isHermitian.eigenvectorBasis k, r t⟫ -
          Real.exp (-(t / (m : ℝ)) * hK_inf.isHermitian.eigenvalues k) *
            ⟪hK_inf.isHermitian.eigenvectorBasis k, r 0⟫| ≤
        (m : ℝ)⁻¹ * (ε_K * ‖r 0‖) * t := by
  intro t ht
  have hmain := residual_sub_matrix_exp_le K K_inf r hT hm hrc hr hK
    (fun v => by simpa using hK_inf.dotProduct_mulVec_nonneg v.ofLp) hb t ht
  have hmode := inner_eigenvectorBasis_matrix_exp_mulVec hK_inf.isHermitian (-(t / (m : ℝ)))
    (r 0) k
  rw [← hmode, ← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans (by
    rw [OrthonormalBasis.norm_eq_one, one_mul]; exact hmain)

end LinearODECoefficientPerturbation

end NTK

end
