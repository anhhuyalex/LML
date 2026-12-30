/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.Covariance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Covariance with the derivative of a ridge energy

A ridge energy is a sum `∑ k, u k ⟪w k, Z⟫` of functions of linear forms of a random vector `Z`.
Its derivative in the direction `v` of the weights is `X = ∑ k, ψ k ⟪v k, Z⟫` with
`ψ k = u k' ⟪w k, Z⟫`. We bound the covariance of `X`, plus a linear form `⟪a, Z⟫`, with a centred
function `f`, from bounds for the covariances of `Z` and of the vector `(ψ k)`.

## Main statements

* `ProbabilityTheory.integral_mul_ridge_derivative_eq`: expansion of `∫ f X`.
* `ProbabilityTheory.abs_integral_mul_ridge_derivative_le`: the bound for `|∫ f X|`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι] {Z : Ω → E}
  {ψ : ι → Ω → ℝ} {f X : Ω → ℝ} {D : ℝ}

omit [IsFiniteMeasure μ] in
/-- The product of a square integrable function with a bounded one is square integrable. -/
private lemma memLp_mul_of_abs_le {φ : Ω → ℝ} (hφ : AEStronglyMeasurable φ μ)
    (hφD : ∀ ω, |φ ω| ≤ D) (hf : MemLp f 2 μ) : MemLp (fun ω => f ω * φ ω) 2 μ :=
  hf.of_le_mul (hf.aestronglyMeasurable.mul hφ) (ae_of_all _ fun ω => by
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hφD ω) (norm_nonneg _))

/-- **Expansion of `∫ f X`** for centred `f` and `X = ∑ k, ψ k ⟪v k, Z⟫ + ⟪a, Z⟫`: every linear
form of `Z` splits into its covariance and its value at an arbitrary vector `b`. -/
theorem integral_mul_ridge_derivative_eq (hψ : ∀ k, AEStronglyMeasurable (ψ k) μ)
    (hψD : ∀ k ω, |ψ k ω| ≤ D) (v : ι → E) (a b : E) (hZ : MemLp Z 2 μ) (hf : MemLp f 2 μ)
    (hf0 : ∫ ω, f ω ∂μ = 0) (hX : ∀ ω, X ω = ∑ k, ψ k ω * ⟪v k, Z ω⟫ + ⟪a, Z ω⟫) :
    ∫ ω, f ω * X ω ∂μ = ∑ k, (⟪v k, ∫ ω, (f ω * ψ k ω) • (Z ω - b) ∂μ⟫ +
      (∫ ω, f ω * ψ k ω ∂μ) * ⟪v k, b⟫) + ⟪a, ∫ ω, f ω • (Z ω - b) ∂μ⟫ := by
  have hterm (k : ι) := integral_smul_apply_eq_apply_integral_smul_sub_add
    (memLp_mul_of_abs_le (hψ k) (hψD k) hf) hZ (innerSL ℝ (v k)) b
  have hlast := integral_smul_apply_eq_apply_integral_smul_sub_add hf hZ (innerSL ℝ a) b
  rw [hf0, zero_smul, add_zero] at hlast
  simp only [innerSL_apply_apply, smul_eq_mul] at hterm hlast
  have e (ω : Ω) : f ω * X ω = ∑ k, f ω * ψ k ω * ⟪v k, Z ω⟫ + f ω * ⟪a, Z ω⟫ := by
    rw [hX, mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  simp only [e]
  rw [integral_add (integrable_finsetSum _ fun k _ => (hterm k).1) hlast.1,
    integral_finsetSum _ fun k _ => (hterm k).1, hlast.2]
  exact congrArg (· + _) (Finset.sum_congr rfl fun k _ => (hterm k).2)

/-- **Covariance with the derivative of a ridge energy.** Let `f` be centred, and let
`X = ∑ k, ψ k * ⟪v k, Z⟫ + ⟪a, Z⟫` with `|ψ k| ≤ D`. If the covariance of a square integrable
function `φ` with `Z`, centred at `b`, is at most `√(c ∫ φ²)` in norm, and the covariance of `f`
with the vector `(ψ k)` is at most `L √(c ∫ f²)`, then
`|∫ f X| ≤ √(c ∫ f²) ((D √(card ι) + L ‖b‖) √(∑ ‖v k‖²) + ‖a‖)`. -/
theorem abs_integral_mul_ridge_derivative_le {c L : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hψ : ∀ k, AEStronglyMeasurable (ψ k) μ) (hψD : ∀ k ω, |ψ k ω| ≤ D) (v : ι → E) (a : E)
    {b : E} {m : EuclideanSpace ℝ ι} (hZ : MemLp Z 2 μ)
    (hcov : ∀ {φ : Ω → ℝ}, MemLp φ 2 μ →
      ‖∫ ω, φ ω • (Z ω - b) ∂μ‖ ≤ √(c * ∫ ω, φ ω ^ 2 ∂μ))
    (hf : MemLp f 2 μ) (hf0 : ∫ ω, f ω ∂μ = 0)
    (hU : ‖∫ ω, f ω • ((WithLp.toLp 2 fun k => ψ k ω : EuclideanSpace ℝ ι) - m) ∂μ‖ ≤
      L * √(c * ∫ ω, f ω ^ 2 ∂μ))
    (hX : ∀ ω, X ω = ∑ k, ψ k ω * ⟪v k, Z ω⟫ + ⟪a, Z ω⟫) :
    |∫ ω, f ω * X ω ∂μ| ≤ √(c * ∫ ω, f ω ^ 2 ∂μ) *
      ((D * √(Fintype.card ι) + L * ‖b‖) * √(∑ k, ‖v k‖ ^ 2) + ‖a‖) := by
  set Φ := √(c * ∫ ω, f ω ^ 2 ∂μ)
  have hφL (k : ι) := memLp_mul_of_abs_le (hψ k) (hψD k) hf
  have hw (k : ι) : ‖∫ ω, (f ω * ψ k ω) • (Z ω - b) ∂μ‖ ≤ D * Φ := by
    refine (hcov (hφL k)).trans
      ((Real.sqrt_le_sqrt (y := D ^ 2 * (c * ∫ ω, f ω ^ 2 ∂μ)) ?_).trans_eq
        (by rw [Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD]))
    rw [mul_left_comm, ← integral_const_mul (D ^ 2)]
    refine mul_le_mul_of_nonneg_left (integral_mono (hφL k).integrable_sq
      (hf.integrable_sq.const_mul _) fun ω => ?_) hc
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hψD k ω)).1 (abs_le.1 (hψD k ω)).2)
      (sq_nonneg _)
  set V := ∫ ω, f ω • ((WithLp.toLp 2 fun k => ψ k ω : EuclideanSpace ℝ ι) - m) ∂μ
  have hV (k : ι) : V k = ∫ ω, f ω * ψ k ω ∂μ := by
    have h := (integral_smul_apply_eq_apply_integral_smul_sub_add hf
      (MemLp.of_eval_piLp (f := fun ω => (WithLp.toLp 2 fun k => ψ k ω : EuclideanSpace ℝ ι))
        (p := 2) fun k => .of_bound (hψ k) D (ae_of_all _ (hψD k)))
      (EuclideanSpace.proj (𝕜 := ℝ) k) m).2
    rw [hf0, zero_smul, add_zero] at h
    exact h.symm
  have hCS : ∑ k, ‖v k‖ * |V k| ≤ √(∑ k, ‖v k‖ ^ 2) * (L * Φ) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k => ‖v k‖) fun k => |V k|).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    simpa only [EuclideanSpace.norm_eq, Real.norm_eq_abs] using hU
  have h1 (k : ι) : |⟪v k, ∫ ω, (f ω * ψ k ω) • (Z ω - b) ∂μ⟫ + V k * ⟪v k, b⟫| ≤
      D * Φ * ‖v k‖ + ‖b‖ * (‖v k‖ * |V k|) := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans ?_) ?_)
    · rw [mul_comm (D * Φ)]
      exact mul_le_mul_of_nonneg_left (hw k) (norm_nonneg _)
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)).trans_eq
        (by ring)
  have h2 := (abs_real_inner_le_norm a (∫ ω, f ω • (Z ω - b) ∂μ)).trans
    (mul_le_mul_of_nonneg_left (hcov hf) (norm_nonneg _))
  have h3 : ∑ k, ‖v k‖ ≤ √(Fintype.card ι) * √(∑ k, ‖v k‖ ^ 2) := by
    simpa using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : ι => 1) fun k => ‖v k‖
  rw [integral_mul_ridge_derivative_eq hψ hψD v a b hZ hf hf0 hX]
  simp only [← hV]
  refine (abs_add_le _ _).trans ((add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ => h1 k)) h2).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left hCS (norm_nonneg b),
    mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ D * Φ)]

end ProbabilityTheory
