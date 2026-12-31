/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
public import Mathlib.Analysis.Calculus.FDeriv.Extend
import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivConvergence
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.FreeEnergyComparison
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.InterpolationConditional
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ObservableConcentration
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormSubLe
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaComparison
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Interpolation.LogPartition
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.IntegrationByParts
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.InterpolationReplica

/-!
# Gibbs averages and free energies as functions of the covariance

Let `X` be a centered Gaussian field on a finite set. The mean free energy
`𝔼 log ∑ₐ exp (X a + h a)` and the mean Gibbs averages depend only on the covariance of `X`. The
results of this file say how regular this dependence is, with constants that do not depend on the
size of the finite set.

If the covariance is `C₀ + t² K`, then the derivative in `t` of the free energy is
`t 𝔼⟨K(σ¹, σ¹) - K(σ¹, σ²)⟩`, by Gaussian integration by parts. The average is bounded, and it is
Lipschitz in the covariance, so the derivative of the free energy minus a multiple of `t` is
nonincreasing.

## Main declarations

* `ProbabilityTheory.abs_integral_pi_count_tilted_sub_le_of_covariance`: mean Gibbs averages of a
  bounded function of several replicas are Lipschitz in the covariance.
* `ProbabilityTheory.abs_integral_pi_count_tilted_sub_le_of_covariance_of_bias`: the same for two
  different biases.
* `ProbabilityTheory.integral_pi_count_tilted_eq_of_covariance`: they depend only on the covariance.
* `ProbabilityTheory.convexOn_and_hasDerivAt_integral_log_sum_exp_of_covariance`: for the
  covariances `C + t² K` the mean free energy is convex in `t`, and its derivative is
  `t 𝔼⟨K(σ¹, σ¹) - K(σ¹, σ²)⟩`.
* `ProbabilityTheory.convexOn_and_hasDerivAt_integral_log_sum_exp_sum_mul`: the case of the
  energies `t ∑ₖ gₖ a(σ, k)` with independent standard Gaussian numbers `gₖ`.
* `ProbabilityTheory.hasDerivAt_integral_log_sum_exp_of_linear_covariance`: for the covariances
  `C + a K` the derivative at `a > 0` is `½ 𝔼⟨K(σ¹, σ¹) - K(σ¹, σ²)⟩`.
* `ProbabilityTheory.hasDerivWithinAt_Ici_integral_log_sum_exp_of_covariance`,
  `ProbabilityTheory.hasDerivWithinAt_Ici_integral_integral_log_sum_exp_of_covariance`: right
  derivative at `0` along `C + a K` (`a ≥ 0`) for a deterministic or random bias;
  `ProbabilityTheory.hasDerivWithinAt_Ici_integral_integral_log_sum_exp_of_covariance_of_diag`:
  the same when `K` has a constant diagonal `c`, with the derivative `½ (c - 𝔼⟨K(σ¹, σ²)⟩)`.
* `ProbabilityTheory.concaveOn_integral_log_sum_exp_sub_of_covariance`: it is semiconcave in `t`.
* `ProbabilityTheory.tendsto_mul_integral_covariance_sub_deriv`: if the free energies converge to a
  differentiable function, then `t 𝔼⟨K(σ¹, σ¹) - K(σ¹, σ²)⟩` converges to its derivative.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.7.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped Real

namespace ProbabilityTheory

section Lipschitz

variable {α Ω₁ Ω₂ : Type*} [Finite α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁}
  {P₂ : Measure Ω₂} {X : α → Ω₁ → ℝ} {Y : α → Ω₂ → ℝ} {δ : ℝ}

/-- **Replica averages are Lipschitz in the covariance.**  Let `X` and `Y` be centered Gaussian
fields on a finite set, possibly on different probability spaces, whose covariances differ by at
most `δ`. Then the mean Gibbs averages of an observable `|Φ| ≤ M` of `n` replicas under the energies
`X + h` and `Y + h` differ by at most `n (2 n + 1) M δ`. -/
theorem abs_integral_pi_count_tilted_sub_le_of_covariance {R : Type*} [Fintype R]
    (hX : HasGaussianLaw (fun ω a => X a ω) P₁) (hY : HasGaussianLaw (fun ω a => Y a ω) P₂)
    (hX0 : ∀ a, ∫ ω, X a ω ∂P₁ = 0) (hY0 : ∀ a, ∫ ω, Y a ω ∂P₂ = 0)
    (hδ : ∀ a b, |∫ ω, Y a ω * Y b ω ∂P₂ - ∫ ω, X a ω * X b ω ∂P₁| ≤ δ) (h : α → ℝ)
    {Φ : (R → α) → ℝ} {M : ℝ} (hΦ : ∀ σ, |Φ σ| ≤ M) :
    |∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => Y a ω + h a) ∂P₂ -
      ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => X a ω + h a) ∂P₁| ≤
      Fintype.card R * (2 * Fintype.card R + 1) * M * δ := by
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  have hXY : HasGaussianLaw (fun ω s => Sum.elim (fun a (ω : Ω₁ × Ω₂) => X a ω.1)
      (fun a ω => Y a ω.2) s ω) (P₁.prod P₂) := by
    convert hX.sumElim_prod_of_independent hY using 1
    ext ω (a | a) <;> rfl
  have hfst : ∀ f : Ω₁ → ℝ, ∫ ω, f ω.1 ∂(P₁.prod P₂) = ∫ ω, f ω ∂P₁ := fun f => by
    simp [integral_fun_fst]
  have hsnd : ∀ f : Ω₂ → ℝ, ∫ ω, f ω.2 ∂(P₁.prod P₂) = ∫ ω, f ω ∂P₂ := fun f => by
    simp [integral_fun_snd]
  let U : α → α → ℝ := fun a b => ∫ ω, Y a ω * Y b ω ∂P₂ - ∫ ω, X a ω * X b ω ∂P₁
  have key := Real.abs_sub_le_half_of_exists_hasDerivAt
    (K := M * (2 * Fintype.card R * (2 * Fintype.card R + 1) * δ)) fun s =>
      ⟨_, hasDerivAt_integral_replica_trig hXY (fun a => (hfst _).trans (hX0 a))
        (fun a => (hsnd _).trans (hY0 a))
        (fun a b => by rw [integral_prod_mul (X a) (Y b), hX0, zero_mul]) U
        (fun a b => (congrArg₂ (· - ·) (hsnd fun ω => Y a ω * Y b ω)
          (hfst fun ω => X a ω * X b ω)).symm) h Φ s,
        fun _ => abs_integral_integral_le_of_forall_le _ _ _ fun τ =>
          (abs_mul_le_mul_of_abs_le (hΦ _)
            (abs_replica_covariance_combination_le U δ hδ τ))⟩
  simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero, zero_mul,
    one_mul, zero_add, add_zero] at key
  rw [hsnd fun ω => ∫ σ, Φ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => Y a ω + h a),
    hfst fun ω => ∫ σ, Φ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => X a ω + h a)]
    at key
  linarith

/-- **Replica averages for close covariances and close biases.** The covariances of the two centered
Gaussian fields differ by at most `δ`, and the biases `h` and `h'` by at most `ε`. The difference of
the biases adds `2 M (e^{2 n ε} - 1)` to the bound for equal biases. -/
theorem abs_integral_pi_count_tilted_sub_le_of_covariance_of_bias {R : Type*} [Fintype R]
    (hX : HasGaussianLaw (fun ω a => X a ω) P₁) (hY : HasGaussianLaw (fun ω a => Y a ω) P₂)
    (hX0 : ∀ a, ∫ ω, X a ω ∂P₁ = 0) (hY0 : ∀ a, ∫ ω, Y a ω ∂P₂ = 0)
    (hδ : ∀ a b, |∫ ω, Y a ω * Y b ω ∂P₂ - ∫ ω, X a ω * X b ω ∂P₁| ≤ δ) {h h' : α → ℝ} {ε : ℝ}
    (hε : ∀ a, |h' a - h a| ≤ ε) {Φ : (R → α) → ℝ} {M : ℝ} (hΦ : ∀ σ, |Φ σ| ≤ M) :
    |∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => Y a ω + h' a) ∂P₂ -
      ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => X a ω + h a) ∂P₁| ≤
      Fintype.card R * (2 * Fintype.card R + 1) * M * δ +
        2 * M * (Real.exp (2 * Fintype.card R * ε) - 1) := by
  have := hX.isProbabilityMeasure
  have hi (b : α → ℝ) := integrable_integral_pi_count_tilted_det (P := P₁) (R := R)
    (g := fun a ω => X a ω + b a) (fun a => (hX.eval a).aemeasurable.add_const _) Φ
  have hb (ω : Ω₁) := abs_integral_pi_tilted_sub_le_exp_sub_one (ι := R) (μ := Measure.count)
    (E₀ := fun a => X a ω + h a) (E₁ := fun a => X a ω + h' a) .of_finite .of_finite
    (measurable_of_finite _) (fun a => by rw [add_sub_add_left_eq_sub]; exact hε a)
    (measurable_of_finite _) hΦ
  have key := norm_integral_sub_integral_le_of_norm_sub_le (hi h') (hi h) (integrable_const _)
    (ae_of_all _ hb)
  rw [integral_const, probReal_univ, one_smul] at key
  exact (abs_sub_le _ _ _).trans (add_le_add
    (abs_integral_pi_count_tilted_sub_le_of_covariance hX hY hX0 hY0 hδ h' hΦ) key)

/-- **The mean Gibbs averages depend only on the covariance** of the Gaussian field. -/
theorem integral_pi_count_tilted_eq_of_covariance {R : Type*} [Fintype R]
    (hX : HasGaussianLaw (fun ω a => X a ω) P₁) (hY : HasGaussianLaw (fun ω a => Y a ω) P₂)
    (hX0 : ∀ a, ∫ ω, X a ω ∂P₁ = 0) (hY0 : ∀ a, ∫ ω, Y a ω ∂P₂ = 0)
    (hc : ∀ a b, ∫ ω, Y a ω * Y b ω ∂P₂ = ∫ ω, X a ω * X b ω ∂P₁) (h : α → ℝ)
    (Φ : (R → α) → ℝ) :
    ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => Y a ω + h a) ∂P₂ =
      ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => X a ω + h a) ∂P₁ := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun σ => |Φ σ|
  have key := abs_integral_pi_count_tilted_sub_le_of_covariance (δ := 0) hX hY hX0 hY0
    (fun a b => by rw [hc, sub_self, abs_zero]) h hM
  rwa [mul_zero, abs_nonpos_iff, sub_eq_zero] at key

end Lipschitz

section Path

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {Ω : ℝ → Type*} [∀ t, MeasurableSpace (Ω t)] {P : ∀ t, Measure (Ω t)} {Z : ∀ t, α → Ω t → ℝ}
  {C K : Matrix α α ℝ}

/-- **Independent Gaussian vectors with given covariances**: on the product of `𝒩(0, K)` and
`𝒩(0, C)` the coordinates `X` and `Y` of the two factors are jointly Gaussian and centered, with
covariances `K` and `C`, and uncorrelated with each other. -/
theorem exists_hasGaussianLaw_sumElim_prod_multivariateGaussian {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] {K : Matrix ι ι ℝ} {C : Matrix κ κ ℝ}
    (hK : K.PosSemidef) (hC : C.PosSemidef) :
    ∃ (X : ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → ℝ)
      (Y : κ → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → ℝ),
      HasGaussianLaw (fun ω s => Sum.elim X Y s ω)
          ((multivariateGaussian 0 K).prod (multivariateGaussian 0 C)) ∧
        (∀ a, ∫ ω, X a ω ∂((multivariateGaussian 0 K).prod (multivariateGaussian 0 C)) = 0) ∧
        (∀ a, ∫ ω, Y a ω ∂((multivariateGaussian 0 K).prod (multivariateGaussian 0 C)) = 0) ∧
        (∀ a b, ∫ ω, X a ω * X b ω
          ∂((multivariateGaussian 0 K).prod (multivariateGaussian 0 C)) = K a b) ∧
        (∀ a b, ∫ ω, Y a ω * Y b ω
          ∂((multivariateGaussian 0 K).prod (multivariateGaussian 0 C)) = C a b) ∧
        ∀ a b, ∫ ω, X a ω * Y b ω
          ∂((multivariateGaussian 0 K).prod (multivariateGaussian 0 C)) = 0 := by
  refine ⟨fun a ω => ω.1 a, fun a ω => ω.2 a, ?_, fun a => ?_, fun a => ?_, fun a b => ?_,
    fun a b => ?_, fun a b => ?_⟩
  · convert (hasGaussianLaw_ofLp_multivariateGaussian K).sumElim_prod_of_independent
      (hasGaussianLaw_ofLp_multivariateGaussian C) using 1
    ext ω (a | a) <;> rfl
  · simp [integral_fun_fst (f := fun x : EuclideanSpace ℝ ι => x a),
      TauCeti.Probability.integral_eval_multivariateGaussian, PiLp.zero_apply]
  · simp [integral_fun_snd (f := fun x : EuclideanSpace ℝ κ => x a),
      TauCeti.Probability.integral_eval_multivariateGaussian, PiLp.zero_apply]
  · simp [integral_fun_fst (f := fun x : EuclideanSpace ℝ ι => x a * x b),
      integral_mul_eval_multivariateGaussian hK]
  · simp [integral_fun_snd (f := fun x : EuclideanSpace ℝ κ => x a * x b),
      integral_mul_eval_multivariateGaussian hC]
  · rw [integral_prod_mul (fun x : EuclideanSpace ℝ ι => x a) (fun x : EuclideanSpace ℝ κ => x b),
      TauCeti.Probability.integral_eval_multivariateGaussian, PiLp.zero_apply, zero_mul]

/-- **The free energy along a path of covariances.** Let `Z t` be centered Gaussian fields with the
covariances `C + t² K`, where `C` and `K` are positive semidefinite. Then the mean free energy
`𝔼 log ∑ₐ exp (Z t a + h a)` is convex in `t`, and its derivative is
`t 𝔼⟨K(σ¹, σ¹) - K(σ¹, σ²)⟩`. -/
theorem convexOn_and_hasDerivAt_integral_log_sum_exp_of_covariance (hC : C.PosSemidef)
    (hK : K.PosSemidef) (hZ : ∀ t, HasGaussianLaw (fun ω a => Z t a ω) (P t))
    (hZ0 : ∀ t a, ∫ ω, Z t a ω ∂P t = 0)
    (hZc : ∀ t a b, ∫ ω, Z t a ω * Z t b ω ∂P t = C a b + t ^ 2 * K a b) (h : α → ℝ) :
    ConvexOn ℝ univ (fun t => ∫ ω, Real.log (∑ a, Real.exp (Z t a ω + h a)) ∂P t) ∧
      ∀ t, HasDerivAt (fun t => ∫ ω, Real.log (∑ a, Real.exp (Z t a ω + h a)) ∂P t)
        (t * ∫ ω, ∫ σ, (K (σ 0) (σ 0) - K (σ 0) (σ 1)) ∂(Measure.pi fun _ : Fin 2 =>
          Measure.count.tilted fun a => Z t a ω + h a) ∂P t) t := by
  classical
  -- independent Gaussian vectors with the covariances `K` and `C`
  let μ := (multivariateGaussian 0 K).prod (multivariateGaussian 0 C)
  obtain ⟨X, Y, hXY, hX0, hY0, hXX, hYY, hXY0⟩ :=
    exists_hasGaussianLaw_sumElim_prod_multivariateGaussian hK hC
  have hX (a : α) : MemLp (X a) 2 μ := (hXY.eval (Sum.inl a)).memLp_two
  have hY (a : α) : MemLp (Y a) 2 μ := (hXY.eval (Sum.inr a)).memLp_two
  have hW (t : ℝ) : HasGaussianLaw (fun ω s => Sum.elim X (fun a ω => t * X a ω + Y a ω) s ω) μ :=
    by simpa only [one_mul, zero_mul, add_zero] using hasGaussianLaw_sumElim_lincomb hXY 1 0 t 1
  have hW' (t : ℝ) : HasGaussianLaw (fun ω a => t * X a ω + Y a ω) μ :=
    (hW t).map_fun (ContinuousLinearMap.pi fun a =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ⊕ α => ℝ) (Sum.inr a))
  have hmul (s t u : ℝ) (a b : α) :
      ∫ ω, (s * X a ω + u * Y a ω) * (t * X b ω + Y b ω) ∂μ = s * t * K a b + u * C a b := by
    simpa only [one_mul, mul_one, μ, hXX, hYY] using integral_lincomb_mul_lincomb (P := μ) (X := X)
      (Y := Y) (fun i => (hXY.eval i).memLp_two) hXY0 s u t 1 a b
  have hW0 (t : ℝ) (a : α) : ∫ ω, (t * X a ω + Y a ω) ∂μ = 0 := by
    simpa only [one_mul] using integral_lincomb_eq_zero hX0 hY0
      (fun a => (hX a).integrable one_le_two) (fun a => (hY a).integrable one_le_two) t 1 a
  have hcov (t : ℝ) (a b : α) : ∫ ω, (t * X a ω + Y a ω) * (t * X b ω + Y b ω) ∂μ =
      ∫ ω, Z t a ω * Z t b ω ∂P t := by
    have := hmul t t 1 a b
    simp only [one_mul] at this
    rw [this, hZc, ← sq, add_comm]
  -- the free energy and the Gibbs averages depend only on the covariance
  have hfree : ∀ t, ∫ ω, Real.log (∑ a, Real.exp (Z t a ω + h a)) ∂P t =
      ∫ ω, Real.log (∑ a, Real.exp (Y a ω + h a + t * X a ω)) ∂μ := fun t => by
    have := abs_integral_log_sum_exp_sub_le_of_covariance (hZ t) (hW' t) (hZ0 t) (hW0 t)
      (fun a b => by rw [hcov, sub_self, abs_zero]) h
    simpa only [add_comm (t * _), add_right_comm _ (_ * _)] using
      (sub_eq_zero.1 (abs_nonpos_iff.1 this)).symm
  have hgibbs := fun t => integral_pi_count_tilted_eq_of_covariance (hZ t) (hW' t) (hZ0 t) (hW0 t)
    (hcov t) h fun σ : Fin 2 → α => K (σ 0) (σ 0) - K (σ 0) (σ 1)
  have hXm : ∀ a, AEMeasurable (fun ω => Y a ω + h a) μ := fun a =>
    (hY a).aestronglyMeasurable.aemeasurable.add_const _
  have hXi : ∀ a, Integrable (fun ω => X a ω) μ := fun a => (hX a).integrable one_le_two
  have hZi : Integrable (fun ω => Real.log (∑ a, Real.exp (Y a ω + h a))) μ :=
    integrable_log_sum_exp fun a => ((hY a).integrable one_le_two).add (integrable_const _)
  beta_reduce at hgibbs
  simp only [hfree, ← hgibbs]
  refine ⟨convexOn_integral_log_sum_exp_add_mul hXm hXi hZi, fun t => ?_⟩
  convert (hasDerivAt_integral_log_sum_exp_add_mul_random hXm hXi hZi t).2 using 1
  have key := integral_gibbs_average_gaussian X (fun a ω => t * X a ω + Y a ω) (hW t) hX0
    (fun a b => t * K a b) (fun a b => by simpa using (hmul 1 t 0 a b).symm) h
  simp only [add_comm (Y _ _ + _), ← add_assoc, key, ← mul_sub, integral_const_mul]
  refine congrArg (t * ·) (integral_congr_ae (ae_of_all _ fun ω => ?_))
  exact (integral_pi_fin_two _ fun a b => K a a - K a b).trans
    (integral_prod (fun p : α × α => K p.1 p.1 - K p.1 p.2) .of_finite).symm

/-- **The free energy of an energy that is linear in independent Gaussian numbers.** Let `g k` be
independent standard Gaussian numbers and let `a σ k` be arbitrary coefficients. The mean free
energy of `t ∑ₖ gₖ a(σ, k) + h(σ)` is convex in `t`, and its derivative is
`t 𝔼⟨∑ₖ a(σ¹, k)² - ∑ₖ a(σ¹, k) a(σ², k)⟩`. -/
theorem convexOn_and_hasDerivAt_integral_log_sum_exp_sum_mul {α K : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype K] (a : α → K → ℝ) (h : α → ℝ) :
    ConvexOn ℝ univ (fun t => ∫ g : K → ℝ, Real.log (∑ σ, Real.exp (∑ k, g k * (t * a σ k) + h σ))
        ∂Measure.pi fun _ => gaussianReal 0 1) ∧
      ∀ t, HasDerivAt (fun t => ∫ g : K → ℝ, Real.log (∑ σ, Real.exp (∑ k, g k * (t * a σ k) + h σ))
          ∂Measure.pi fun _ => gaussianReal 0 1)
        (t * ∫ g : K → ℝ, ∫ σ, (∑ k, a (σ 0) k * a (σ 0) k - ∑ k, a (σ 0) k * a (σ 1) k)
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun σ => ∑ k, g k * (t * a σ k) + h σ)
            ∂Measure.pi fun _ => gaussianReal 0 1) t := by
  have hd (t : ℝ) (σ : α) (g : K → ℝ) : ∑ k, g k * (t * a σ k) = (fun k => t * a σ k) ⬝ᵥ g := by
    simp only [dotProduct, mul_comm (g _)]
  have hK : (Matrix.of fun σ τ => ∑ k, a σ k * a τ k).PosSemidef := by
    have := Matrix.posSemidef_self_mul_conjTranspose (Matrix.of a)
    convert this using 1
    ext σ τ
    simp [Matrix.mul_apply]
  refine convexOn_and_hasDerivAt_integral_log_sum_exp_of_covariance (C := 0)
    (K := Matrix.of fun σ τ => ∑ k, a σ k * a τ k) (Z := fun t σ g => ∑ k, g k * (t * a σ k))
    (P := fun _ => Measure.pi fun _ : K => gaussianReal 0 1) .zero hK (fun t => ?_) (fun t σ => ?_)
    (fun t σ τ => ?_) h
  · simp only [hd]
    exact hasGaussianLaw_dotProduct_family fun σ k => t * a σ k
  · simp only [hd]
    exact integral_dotProduct_pi_gaussianReal _
  · simp only [hd, integral_dotProduct_mul_dotProduct_pi_gaussianReal]
    simp only [dotProduct, Matrix.zero_apply, Matrix.of_apply, zero_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- **The mean free energy is semiconcave along a path of covariances.**  Let `Z t` be centered
Gaussian fields with the covariances `C + t² K`, where `C` and `K` are positive semidefinite and
`|K a b| ≤ κ`. Then `t ↦ 𝔼 log ∑ₐ exp (Z t a + h a) - (κ + 20 κ² T²) t²` is concave on `[-T, T]`.
The constant depends neither on the finite set nor on `C` and `h`. -/
theorem concaveOn_integral_log_sum_exp_sub_of_covariance (hC : C.PosSemidef)
    (hK : K.PosSemidef) (hZ : ∀ t, HasGaussianLaw (fun ω a => Z t a ω) (P t))
    (hZ0 : ∀ t a, ∫ ω, Z t a ω ∂P t = 0)
    (hZc : ∀ t a b, ∫ ω, Z t a ω * Z t b ω ∂P t = C a b + t ^ 2 * K a b) {κ : ℝ}
    (hκ : ∀ a b, |K a b| ≤ κ) (h : α → ℝ) (T : ℝ) :
    ConcaveOn ℝ (Icc (-T) T) fun t => ∫ ω, Real.log (∑ a, Real.exp (Z t a ω + h a)) ∂P t -
      (κ + 20 * κ ^ 2 * T ^ 2) * t ^ 2 := by
  have hΦ : ∀ σ : Fin 2 → α, |K (σ 0) (σ 0) - K (σ 0) (σ 1)| ≤ 2 * κ := fun σ =>
    (abs_sub _ _).trans ((add_le_add (hκ _ _) (hκ _ _)).trans_eq (two_mul κ).symm)
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, ∀ t, D t = ∫ ω, ∫ σ, (K (σ 0) (σ 0) - K (σ 0) (σ 1))
    ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a => Z t a ω + h a) ∂P t :=
      ⟨_, fun _ => rfl⟩
  have hDle : ∀ t, |D t| ≤ 2 * κ := fun t => by
    have := (hZ t).isProbabilityMeasure
    have h1 := norm_integral_le_of_ae_norm_le (μ := P t) (ae_of_all _ fun ω =>
      (Real.norm_eq_abs _).trans_le (abs_integral_pi_count_tilted_le (fun a => Z t a ω + h a) hΦ))
    rwa [Real.norm_eq_abs, ← hD] at h1
  have hDsub : ∀ s t, |D t - D s| ≤ 20 * κ ^ 2 * |t ^ 2 - s ^ 2| := fun s t => by
    rw [hD, hD]
    refine (abs_integral_pi_count_tilted_sub_le_of_covariance (hZ s) (hZ t) (hZ0 s) (hZ0 t)
      (δ := |t ^ 2 - s ^ 2| * κ) (fun a b => ?_) h hΦ).trans_eq ?_
    · simp only [hZc, add_sub_add_left_eq_sub, ← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hκ a b) (abs_nonneg _)
    · simp only [Fintype.card_fin]
      push_cast
      ring
  have hderiv : ∀ t, HasDerivAt (fun t => ∫ ω, Real.log (∑ a, Real.exp (Z t a ω + h a)) ∂P t -
      (κ + 20 * κ ^ 2 * T ^ 2) * t ^ 2) (t * D t - (κ + 20 * κ ^ 2 * T ^ 2) * (2 * t)) t :=
    fun t => by
      simpa [hD] using ((convexOn_and_hasDerivAt_integral_log_sum_exp_of_covariance hC hK hZ hZ0 hZc
        h).2 t).fun_sub ((hasDerivAt_pow 2 t).const_mul (κ + 20 * κ ^ 2 * T ^ 2))
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
    (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) fun s hs t ht hst => ?_
  rw [(hderiv s).deriv, (hderiv t).deriv]
  rw [interior_Icc] at hs ht
  have hsT : |s| ≤ T := (abs_lt.2 hs).le
  have htT : |t| ≤ T := (abs_lt.2 ht).le
  have hst' := sub_nonneg.2 hst
  have h1 : (t - s) * D t ≤ (t - s) * (2 * κ) :=
    mul_le_mul_of_nonneg_left (abs_le.1 (hDle t)).2 hst'
  have h2 : s * (D t - D s) ≤ (t - s) * (40 * κ ^ 2 * T ^ 2) := by
    calc s * (D t - D s) ≤ |s| * |D t - D s| := (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ T * (20 * κ ^ 2 * ((t - s) * (T + T))) := by
        gcongr
        · exact (abs_nonneg _).trans hsT
        · refine (hDsub s t).trans ?_
          rw [sq_sub_sq, abs_mul, abs_of_nonneg hst', mul_comm |t + s|]
          gcongr
          exact (abs_add_le _ _).trans (add_le_add htT hsT)
      _ = _ := by ring
  linarith

/-- **Derivative of the free energy in a linear covariance increment**: if `Z a` are centered
Gaussian fields with covariance `C + a K` for `a ≥ 0` (with `C, K` positive semidefinite), then
`a ↦ 𝔼 log ∑_σ exp (Z a σ + h σ)` has derivative `½ 𝔼⟨K(σ¹, σ¹) - K(σ¹, σ²)⟩` at every `a > 0`. This
is `convexOn_and_hasDerivAt_integral_log_sum_exp_of_covariance` at `t = √a`. -/
theorem hasDerivAt_integral_log_sum_exp_of_linear_covariance (hC : C.PosSemidef)
    (hK : K.PosSemidef) (hZ : ∀ a ≥ 0, HasGaussianLaw (fun ω s => Z a s ω) (P a))
    (hZ0 : ∀ a ≥ 0, ∀ s, ∫ ω, Z a s ω ∂P a = 0)
    (hZc : ∀ a ≥ 0, ∀ s s', ∫ ω, Z a s ω * Z a s' ω ∂P a = C s s' + a * K s s') (h : α → ℝ)
    {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun a => ∫ ω, Real.log (∑ s, Real.exp (Z a s ω + h s)) ∂P a)
      ((2 : ℝ)⁻¹ * ∫ ω, ∫ σ, (K (σ 0) (σ 0) - K (σ 0) (σ 1)) ∂(Measure.pi fun _ : Fin 2 =>
        Measure.count.tilted fun s => Z a s ω + h s) ∂P a) a := by
  let F (a : ℝ) : ℝ := ∫ ω, Real.log (∑ s, Real.exp (Z a s ω + h s)) ∂P a
  let D (a : ℝ) : ℝ := ∫ ω, ∫ σ, (K (σ 0) (σ 0) - K (σ 0) (σ 1)) ∂(Measure.pi fun _ : Fin 2 =>
    Measure.count.tilted fun s => Z a s ω + h s) ∂P a
  have hsqrt : HasDerivAt (fun t => F (t ^ 2)) (√a * D (√a ^ 2)) (√a) :=
    (convexOn_and_hasDerivAt_integral_log_sum_exp_of_covariance hC hK (P := fun t => P (t ^ 2))
      (Z := fun t => Z (t ^ 2)) (fun t => hZ _ (sq_nonneg t)) (fun t => hZ0 _ (sq_nonneg t))
      (fun t => hZc _ (sq_nonneg t)) h).2 (√a)
  have hcomp := hsqrt.comp a (Real.hasDerivAt_sqrt ha.ne')
  rw [Real.sq_sqrt ha.le] at hcomp
  refine (hcomp.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_gt_nhds ha] with x hx
    exact (congrArg F (Real.sq_sqrt hx.le)).symm
  · have := (Real.sqrt_pos.2 ha).ne'
    field_simp
    rfl

omit [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- For the covariances `C + a K` with `|K| ≤ M` the covariances at `a ≥ 0` and `0` differ by at
most `a M`. -/
private theorem abs_covariance_sub_zero_le {M : ℝ} (hM : ∀ s s', |K s s'| ≤ M)
    (hZc : ∀ a ≥ 0, ∀ s s', ∫ ω, Z a s ω * Z a s' ω ∂P a = C s s' + a * K s s') {a : ℝ}
    (ha : 0 ≤ a) (s s' : α) :
    |∫ ω, Z a s ω * Z a s' ω ∂P a - ∫ ω, Z 0 s ω * Z 0 s' ω ∂P 0| ≤ a * M := by
  have h : ∫ ω, Z a s ω * Z a s' ω ∂P a - ∫ ω, Z 0 s ω * Z 0 s' ω ∂P 0 = a * K s s' := by
    rw [hZc a ha, hZc 0 le_rfl]
    ring
  rw [h, abs_mul, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (hM s s') ha

/-- **Right derivative of the free energy in a linear covariance increment** (OpenAI, (5.7) for
one deterministic bias `h`): if `Z a` are centered Gaussian fields with covariance `C + a K` for
`a ≥ 0` (with `C, K` positive semidefinite), then
`a ↦ 𝔼 log ∑_σ exp (Z a σ + h σ)` has right derivative at `0` equal to
`½ 𝔼⟨K(σ¹, σ¹) - K(σ¹, σ²)⟩` under `Z 0`. -/
theorem hasDerivWithinAt_Ici_integral_log_sum_exp_of_covariance (hC : C.PosSemidef)
    (hK : K.PosSemidef) (hZ : ∀ a ≥ 0, HasGaussianLaw (fun ω s => Z a s ω) (P a))
    (hZ0 : ∀ a ≥ 0, ∀ s, ∫ ω, Z a s ω ∂P a = 0)
    (hZc : ∀ a ≥ 0, ∀ s s', ∫ ω, Z a s ω * Z a s' ω ∂P a = C s s' + a * K s s') (h : α → ℝ) :
    HasDerivWithinAt (fun a => ∫ ω, Real.log (∑ s, Real.exp (Z a s ω + h s)) ∂P a)
      ((2 : ℝ)⁻¹ * ∫ ω, ∫ σ, (K (σ 0) (σ 0) - K (σ 0) (σ 1)) ∂(Measure.pi fun _ : Fin 2 =>
        Measure.count.tilted fun s => Z 0 s ω + h s) ∂P 0) (Ici 0) 0 := by
  let F (a : ℝ) : ℝ := ∫ ω, Real.log (∑ s, Real.exp (Z a s ω + h s)) ∂P a
  let G (a : ℝ) : ℝ := (2 : ℝ)⁻¹ * ∫ ω, ∫ σ, (K (σ 0) (σ 0) - K (σ 0) (σ 1))
    ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun s => Z a s ω + h s) ∂P a
  have hderiv (a : ℝ) (ha : 0 < a) : HasDerivAt F (G a) a :=
    hasDerivAt_integral_log_sum_exp_of_linear_covariance hC hK hZ hZ0 hZc h ha
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : α × α => |K p.1 p.2|
  have hcov {a : ℝ} (ha : 0 ≤ a) := abs_covariance_sub_zero_le (fun s s' => hM (s, s')) hZc ha
  -- the free energy and its derivative are Lipschitz at `0`
  have hlim {f : ℝ → ℝ} {L : ℝ} (hf : ∀ a, 0 ≤ a → |f a - f 0| ≤ a * L) :
      Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) (eventually_mem_nhdsWithin.mono fun a ha => hf a (mem_Ioi.1 ha).le) ?_)
    have : Tendsto (fun a : ℝ => a * L) (𝓝 0) (𝓝 (0 * L)) := tendsto_id.mul_const L
    exact (zero_mul L ▸ this).mono_left nhdsWithin_le_nhds
  have hF : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := hlim (L := M) fun a ha =>
    abs_integral_log_sum_exp_sub_le_of_covariance (hZ 0 le_rfl) (hZ a ha) (hZ0 0 le_rfl) (hZ0 a ha)
      (hcov ha) h
  have hG : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := hlim (L := 10 * M ^ 2) fun a ha => by
    have hlip := abs_integral_pi_count_tilted_sub_le_of_covariance (hZ 0 le_rfl) (hZ a ha)
      (hZ0 0 le_rfl) (hZ0 a ha) (hcov ha) h (M := 2 * M)
      (Φ := fun σ : Fin 2 → α => K (σ 0) (σ 0) - K (σ 0) (σ 1))
      fun σ => (abs_sub _ _).trans (by linarith [hM (σ 0, σ 0), hM (σ 0, σ 1)])
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hlip
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num)]
    linarith
  exact hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt) hF self_mem_nhdsWithin
    (hG.congr' (eventually_nhdsWithin_of_forall fun x hx => (hderiv x hx).deriv.symm))

/-- **Random-bias right derivative of the free energy in a linear covariance increment**
(OpenAI, (5.7)): for a random bias `B : Ω₀ → α → ℝ` independent of the centered Gaussian fields
`Z a` with covariance `C + a K` (`a ≥ 0`), if `ω₀ ↦ ∫ log ∑ exp (Z 0 + B ω₀)` is integrable, then
`a ↦ ∫ ω₀, ∫ ω, log ∑_s exp (Z a s ω + B ω₀ s) ∂P a ∂P₀` has right derivative at `0` equal to
`½ ∫ ω₀, ∫ ω, ⟨K(σ¹, σ¹) - K(σ¹, σ²)⟩ ∂P 0 ∂P₀`. -/
theorem hasDerivWithinAt_Ici_integral_integral_log_sum_exp_of_covariance
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (hC : C.PosSemidef) (hK : K.PosSemidef)
    (hZ : ∀ a ≥ 0, HasGaussianLaw (fun ω s => Z a s ω) (P a))
    (hZ0 : ∀ a ≥ 0, ∀ s, ∫ ω, Z a s ω ∂P a = 0)
    (hZc : ∀ a ≥ 0, ∀ s s', ∫ ω, Z a s ω * Z a s' ω ∂P a = C s s' + a * K s s')
    {B : Ω₀ → α → ℝ} (hBm : ∀ s, Measurable (fun ω₀ => B ω₀ s))
    (hB0 : Integrable (fun ω₀ => ∫ ω, Real.log (∑ s, Real.exp (Z 0 s ω + B ω₀ s)) ∂P 0) P₀) :
    HasDerivWithinAt
      (fun a => ∫ ω₀, ∫ ω, Real.log (∑ s, Real.exp (Z a s ω + B ω₀ s)) ∂P a ∂P₀)
      ((2 : ℝ)⁻¹ * ∫ ω₀, ∫ ω, ∫ σ, (K (σ 0) (σ 0) - K (σ 0) (σ 1)) ∂(Measure.pi fun _ : Fin 2 =>
        Measure.count.tilted fun s => Z 0 s ω + B ω₀ s) ∂P 0 ∂P₀) (Ici 0) 0 := by
  let f : ℝ → Ω₀ → ℝ := fun a ω₀ => ∫ ω, Real.log (∑ s, Real.exp (Z a s ω + B ω₀ s)) ∂P a
  let g : Ω₀ → ℝ := fun ω₀ => (2 : ℝ)⁻¹ * ∫ ω, ∫ σ, (K (σ 0) (σ 0) - K (σ 0) (σ 1))
    ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun s => Z 0 s ω + B ω₀ s) ∂P 0
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : α × α => |K p.1 p.2|
  have hlip : ∀ a ≥ 0, ∀ ω₀, |f a ω₀ - f 0 ω₀| ≤ a * M := fun a ha ω₀ =>
    abs_integral_log_sum_exp_sub_le_of_covariance (hZ 0 le_rfl) (hZ a ha) (hZ0 0 le_rfl) (hZ0 a ha)
      (abs_covariance_sub_zero_le (fun s s' => hM (s, s')) hZc ha) (B ω₀)
  have hfm : ∀ a ≥ 0, AEStronglyMeasurable (f a) P₀ := fun a ha => by
    have := (hZ a ha).isProbabilityMeasure
    have hjoint : AEStronglyMeasurable (fun p : Ω₀ × Ω a =>
        Real.log (∑ s, Real.exp (Z a s p.2 + B p.1 s))) (P₀.prod (P a)) :=
      (Finset.aemeasurable_fun_sum _ fun s _ =>
        (((hZ a ha).aemeasurable.eval s).comp_snd.add
          (hBm s).aemeasurable.comp_fst).exp).log.aestronglyMeasurable
    exact hjoint.integral_prod_right'
  have hfi : ∀ a ≥ 0, Integrable (f a) P₀ := fun a ha => by
    have hdiff : Integrable (fun ω₀ => f a ω₀ - f 0 ω₀) P₀ :=
      (integrable_const (a * M)).mono' ((hfm a ha).sub (hfm 0 le_rfl))
        (ae_of_all _ fun ω₀ => by rw [Real.norm_eq_abs]; exact hlip a ha ω₀)
    exact (hdiff.add hB0).congr (ae_of_all _ fun ω₀ => sub_add_cancel (f a ω₀) (f 0 ω₀))
  rw [← integral_const_mul, hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  refine (tendsto_integral_filter_of_dominated_convergence (F := fun a ω₀ => slope (f · ω₀) 0 a)
    (f := g) (fun _ => M) ?_ ?_ (integrable_const M) (ae_of_all _ fun ω₀ => ?_)).congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    simpa only [slope_def_field, div_eq_mul_inv, Pi.sub_apply] using
      ((hfm a (mem_Ioi.1 ha).le).sub (hfm 0 le_rfl)).mul_const (a - 0)⁻¹
  · filter_upwards [self_mem_nhdsWithin] with a ha
    refine ae_of_all _ fun ω₀ => ?_
    simp only [slope_def_field, sub_zero, Real.norm_eq_abs, abs_div, abs_of_pos (mem_Ioi.1 ha)]
    exact (div_le_iff₀ ha).2 ((hlip a (mem_Ioi.1 ha).le ω₀).trans_eq (mul_comm _ _))
  · have hd := hasDerivWithinAt_Ici_integral_log_sum_exp_of_covariance hC hK hZ hZ0 hZc (B ω₀)
    rwa [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hd
  · filter_upwards [self_mem_nhdsWithin] with a ha
    simp only [slope_def_field]
    rw [integral_div, integral_sub (hfi a (mem_Ioi.1 ha).le) (hfi 0 le_rfl)]

/-- **Random-bias right derivative for an increment with a constant diagonal**: if, in
`hasDerivWithinAt_Ici_integral_integral_log_sum_exp_of_covariance`, moreover `K s s = c` for
every `s`, then the right derivative at `0` is `½ (c - ∫ ω₀, ∫ ω, ⟨K(σ¹, σ²)⟩ ∂P 0 ∂P₀)`. -/
theorem hasDerivWithinAt_Ici_integral_integral_log_sum_exp_of_covariance_of_diag
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (hC : C.PosSemidef) (hK : K.PosSemidef)
    (hZ : ∀ a ≥ 0, HasGaussianLaw (fun ω s => Z a s ω) (P a))
    (hZ0 : ∀ a ≥ 0, ∀ s, ∫ ω, Z a s ω ∂P a = 0)
    (hZc : ∀ a ≥ 0, ∀ s s', ∫ ω, Z a s ω * Z a s' ω ∂P a = C s s' + a * K s s')
    {B : Ω₀ → α → ℝ} (hBm : ∀ s, Measurable (fun ω₀ => B ω₀ s))
    (hB0 : Integrable (fun ω₀ => ∫ ω, Real.log (∑ s, Real.exp (Z 0 s ω + B ω₀ s)) ∂P 0) P₀)
    {c : ℝ} (hKdiag : ∀ s, K s s = c) :
    HasDerivWithinAt
      (fun a => ∫ ω₀, ∫ ω, Real.log (∑ s, Real.exp (Z a s ω + B ω₀ s)) ∂P a ∂P₀)
      ((2 : ℝ)⁻¹ * (c - ∫ ω₀, ∫ ω, ∫ σ, K (σ 0) (σ 1) ∂(Measure.pi fun _ : Fin 2 =>
        Measure.count.tilted fun s => Z 0 s ω + B ω₀ s) ∂P 0 ∂P₀)) (Ici 0) 0 := by
  refine (hasDerivWithinAt_Ici_integral_integral_log_sum_exp_of_covariance P₀ hC hK hZ hZ0 hZc
    hBm hB0).congr_deriv ?_
  have := (hZ 0 le_rfl).isProbabilityMeasure
  have hZm := (hZ 0 le_rfl).aemeasurable
  have hinner : ∀ ω₀ ω, ∫ σ, (K (σ 0) (σ 0) - K (σ 0) (σ 1)) ∂(Measure.pi fun _ : Fin 2 =>
      Measure.count.tilted fun s => Z 0 s ω + B ω₀ s) = c - ∫ σ, K (σ 0) (σ 1)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun s => Z 0 s ω + B ω₀ s) :=
    fun ω₀ ω => by
      have : IsProbabilityMeasure (Measure.count.tilted fun s => Z 0 s ω + B ω₀ s) :=
        isProbabilityMeasure_tilted .of_finite
      simp_rw [hKdiag]
      rw [integral_sub (integrable_const _) .of_finite, integral_const, probReal_univ, one_smul]
  have houter : ∀ ω₀, ∫ ω, (c - ∫ σ, K (σ 0) (σ 1) ∂(Measure.pi fun _ : Fin 2 =>
      Measure.count.tilted fun s => Z 0 s ω + B ω₀ s)) ∂P 0 = c - ∫ ω, ∫ σ, K (σ 0) (σ 1)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun s => Z 0 s ω + B ω₀ s) ∂P 0 :=
    fun ω₀ => by
      rw [integral_sub (integrable_const _) (integrable_integral_pi_count_tilted_det
        (fun s => (hZm.eval s).add_const (B ω₀ s)) _), integral_const, probReal_univ, one_smul]
  have hint : Integrable (fun ω₀ => ∫ ω, ∫ σ, K (σ 0) (σ 1) ∂(Measure.pi fun _ : Fin 2 =>
      Measure.count.tilted fun s => Z 0 s ω + B ω₀ s) ∂P 0) P₀ :=
    (integrable_integral_pi_count_tilted_det (P := P₀.prod (P 0))
      (fun s => (hZm.eval s).comp_snd.add (hBm s).aemeasurable.comp_fst)
      fun σ : Fin 2 → α => K (σ 0) (σ 1)).integral_prod_left
  simp_rw [hinner, houter]
  rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul]

end Path

/-- **The Gibbs averages of the covariance are determined by the limiting free energy** (Panchenko,
Eqs. (3.96) and (3.98)). Consider centered Gaussian fields on finite sets with the covariances
`D i + x² n i C i`, where `n i > 0`. Let their mean free energies, divided by `n i`, converge to
`p x` for every `x`. If `p` is differentiable at `t`, then `t 𝔼⟨C i (σ¹, σ¹) - C i (σ¹, σ²)⟩`
converges to `p' t`, for the Gibbs measures of every Gaussian field `H i` with the covariance
`D i + t² n i C i`. -/
theorem tendsto_mul_integral_covariance_sub_deriv {ι : Type*} {l : Filter ι} {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {D C : ∀ i, Matrix (α i) (α i) ℝ} (hD : ∀ i, (D i).PosSemidef) (hC : ∀ i, (C i).PosSemidef)
    {n : ι → ℝ} (hn : ∀ᶠ i in l, 0 < n i) {p : ℝ → ℝ}
    (hp : ∀ x, Tendsto (fun i => (∫ ω, Real.log (∑ a, Real.exp (ω a))
      ∂multivariateGaussian 0 (D i + (x ^ 2 * n i) • C i)) / n i) l (𝓝 (p x))) {t : ℝ}
    (hd : DifferentiableAt ℝ p t) {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} {H : ∀ i, Ω i → α i → ℝ}
    (hH : ∀ᶠ i in l, HasGaussianLaw (fun ω a => H i ω a) (μ i))
    (hH0 : ∀ᶠ i in l, ∀ a, ∫ ω, H i ω a ∂μ i = 0)
    (hHc : ∀ᶠ i in l, ∀ a b, ∫ ω, H i ω a * H i ω b ∂μ i = D i a b + t ^ 2 * n i * C i a b) :
    Tendsto (fun i => t * ∫ ω, ∫ σ, (C i (σ 0) (σ 0) - C i (σ 0) (σ 1))
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (H i ω)) ∂μ i) l (𝓝 (deriv p t)) := by
  have key : ∀ i, 0 < n i → _ := fun i hi =>
    convexOn_and_hasDerivAt_integral_log_sum_exp_of_covariance (hD i) ((hC i).smul hi.le)
      (P := fun x => multivariateGaussian 0 (D i + (x ^ 2 * n i) • C i))
      (Z := fun _ a (ω : EuclideanSpace ℝ (α i)) => ω a)
      (fun x => hasGaussianLaw_ofLp_multivariateGaussian _)
      (fun x => TauCeti.Probability.integral_eval_multivariateGaussian 0 _)
      (fun x a b => (integral_mul_eval_multivariateGaussian ((hD i).add ((hC i).smul
        (by positivity))) a b).trans (by
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc])) fun _ => 0
  simp only [add_zero] at key
  refine tendsto_deriv_of_convexOn_tendsto_of_mem_Ioo (a := t - 1) (b := t + 1)
    (f := fun i x => (∫ ω, Real.log (∑ a, Real.exp (ω a))
      ∂multivariateGaussian 0 (D i + (x ^ 2 * n i) • C i)) / n i)
    ⟨by linarith, by linarith⟩ ?_ ?_ (fun s _ => hp s) hd
  · filter_upwards [hn] with i hi
    simp only [div_eq_inv_mul]
    exact ((key i hi).1.smul (inv_nonneg.2 hi.le)).subset (Set.subset_univ _) (convex_Ioo _ _)
  · filter_upwards [hn, hH, hH0, hHc] with i hi hH hH0 hHc
    convert ((key i hi).2 t).div_const (n i) using 1
    have h := integral_pi_count_tilted_eq_of_covariance (X := fun a ω => H i ω a) hH
      (hasGaussianLaw_ofLp_multivariateGaussian (D i + (t ^ 2 * n i) • C i)) hH0
      (TauCeti.Probability.integral_eval_multivariateGaussian 0 _) (fun a b => by
        rw [integral_mul_eval_multivariateGaussian ((hD i).add ((hC i).smul (by positivity)))]
        simp only [hHc, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]) (fun _ => 0)
      fun σ : Fin 2 → α i => C i (σ 0) (σ 0) - C i (σ 0) (σ 1)
    simp only [add_zero] at h
    simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sub, integral_const_mul, h]
    field_simp

end ProbabilityTheory
