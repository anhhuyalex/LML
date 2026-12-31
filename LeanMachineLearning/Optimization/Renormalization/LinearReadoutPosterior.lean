/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidef
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianQuadraticExp
import LeanMachineLearning.ForMathlib.Probability.Moments.TiltedFirstOrder
public import TauCeti.MeasureTheory.Measure.Tilted
public import TauCeti.Analysis.Matrix.PosSemidef.Determinant
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The posterior of a Bayesian network with a linear Gaussian readout, to first order

Let the hidden layers have prior `μ` and produce a positive semidefinite kernel `S θ` on the
training set, let each of the `n` outputs have a centred Gaussian prior with covariance `S θ`, and
let the likelihood be Gaussian with inverse temperature `β`. Integrating out the outputs, the
posterior of the hidden layers is `μ` tilted by `Φ (S θ)`, where
`Φ S = -(n / 2) log det (1 + β S) - (β / 2) tr ((1 + β S)⁻¹ G)` and `G = Yᵀ Y`.
If the kernel concentrates around `S∞`, the posterior mean of an observable is its prior mean plus
its prior covariance with the linearisation of `Φ`, with an explicit remainder. This is a rigorous
form of Conjecture 8.3.1 of Zavatone-Veth's thesis, for the leading term.

## Main results

* `Renormalization.integral_pi_exp_neg_sum_sq_multivariateGaussian`: the outputs integrate out.
* `Renormalization.posteriorMean_eq_integral_tilted`: the posterior mean is a tilted prior mean.
* `Renormalization.abs_logEvidence_sub_linear_le`: `Φ` is linear to second order at `S∞`.
* `Renormalization.abs_posteriorMean_sub_sub_covariance_le`: the expansion.

## References

* J. A. Zavatone-Veth, A. Canatar, B. S. Ruben and C. Pehlevan, *Asymptotics of representation
  learning in finite Bayesian neural networks*, Journal of Statistical Mechanics (2022) 114008;
  J. A. Zavatone-Veth, *Exactly solvable models of neural networks*, PhD thesis, Harvard
  University, 2024, Chapter 8.
-/

public section

open Matrix MeasureTheory ProbabilityTheory Real WithLp
open scoped Matrix.Norms.L2Operator MatrixOrder

namespace Renormalization

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The log evidence of the readout, as a function of the kernel. -/
local notation "Φ[" β ", " Y "] " S =>
  -((Fintype.card κ : ℝ) / 2) * Real.log (det (1 + β • S)) -
    β / 2 * trace ((1 + β • S)⁻¹ * (Matrix.transpose Y * Y))

/-- The evidence of one output: a Gaussian integral of the Gaussian likelihood. -/
private lemma integral_exp_neg_sq_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {β : ℝ} (hβ : 0 ≤ β) (y : ι → ℝ) :
    ∫ z : EuclideanSpace ℝ ι, exp (-(β / 2) * ∑ μ, (z μ - y μ) ^ 2) ∂multivariateGaussian 0 S =
      (√(det (1 + β • S)))⁻¹ * exp (-(β / 2) * (y ⬝ᵥ (1 + β • S)⁻¹ *ᵥ y)) := by
  have hsq (z : EuclideanSpace ℝ ι) : -(β / 2) * ∑ μ, (z μ - y μ) ^ 2 =
      -(β / 2) * (y ⬝ᵥ y) + (-(1 / 2 * (z ⬝ᵥ (β • (1 : Matrix ι ι ℝ)) *ᵥ z)) +
        (β • y) ⬝ᵥ z) := by
    simp only [smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => by ring
  simp only [hsq, exp_add (-(β / 2) * (y ⬝ᵥ y))]
  have hB : (β • (1 : Matrix ι ι ℝ)).PosSemidef := PosSemidef.one.smul hβ
  rw [integral_const_mul,
    integral_exp_neg_half_dotProduct_mulVec_add_dotProduct_multivariateGaussian
    hS hB, mul_smul_comm, mul_one, mul_left_comm, ← exp_add]
  congr 2
  have hdet : IsUnit (det (1 + β • S)) := by
    refine isUnit_iff_ne_zero.2 (PosDef.det_pos ?_).ne'
    exact PosDef.one.add_posSemidef (hS.smul hβ)
  have h : β • ((1 + β • S)⁻¹ * S) = 1 - (1 + β • S)⁻¹ := by
    have h' := nonsing_inv_mul _ hdet
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul] at h'
    exact eq_sub_of_add_eq' h'
  rw [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    show β * (β * (y ⬝ᵥ ((1 + β • S)⁻¹ * S) *ᵥ y)) =
      β * (y ⬝ᵥ (β • ((1 + β • S)⁻¹ * S)) *ᵥ y) by
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul],
    h, sub_mulVec, one_mulVec, dotProduct_sub]
  ring

/-- **The outputs integrate out** (thesis (8.1)–(8.3)). -/
theorem integral_pi_exp_neg_sum_sq_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {β : ℝ} (hβ : 0 ≤ β) (Y : Matrix κ ι ℝ) :
    ∫ z : κ → EuclideanSpace ℝ ι, exp (-(β / 2) * ∑ a, ∑ μ, (z a μ - Y a μ) ^ 2)
        ∂(Measure.pi fun _ => multivariateGaussian 0 S) =
      exp (Φ[β, Y] S) := by
  simp only [Finset.mul_sum (Finset.univ : Finset κ), exp_sum]
  rw [integral_fintype_prod_eq_prod
    (fun a (z : EuclideanSpace ℝ ι) => exp (-(β / 2) * ∑ μ, (z μ - Y a μ) ^ 2))]
  simp only [fun a => integral_exp_neg_sq_multivariateGaussian hS hβ (Y a)]
  have hdet : 0 < det (1 + β • S) := (PosDef.one.add_posSemidef (hS.smul hβ)).det_pos
  have htr : trace ((1 + β • S)⁻¹ * (Yᵀ * Y)) = ∑ a, Y a ⬝ᵥ (1 + β • S)⁻¹ *ᵥ Y a := by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [diag_apply, mul_mul_apply]
    rfl
  have hsqrt : (√(det (1 + β • S)))⁻¹ = exp (-(Real.log (det (1 + β • S)) / 2)) := by
    rw [exp_neg, ← Real.log_sqrt hdet.le, exp_log (sqrt_pos.2 hdet)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← exp_sum, hsqrt,
    ← exp_natCast_mul, ← exp_add, htr, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 2
  · ring
  · exact Finset.sum_congr rfl fun a _ => by ring

private lemma norm_inv_one_add_smul_le {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {β : ℝ}
    (hβ : 0 ≤ β) : ‖(1 + β • S)⁻¹‖ ≤ 1 := by
  have h := (hS.smul hβ).l2_opNorm_inv_add_smul_one_le (lam := 1) one_pos
  rwa [one_smul, add_comm, inv_one] at h

/-- **The log evidence is linear to second order** at any positive semidefinite kernel. The linear
part is the bracket of thesis (8.5). -/
theorem abs_logEvidence_sub_linear_le {S x : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hSx : (S + x).PosSemidef) {β : ℝ} (hβ : 0 ≤ β) (Y : Matrix κ ι ℝ) :
    |(Φ[β, Y] (S + x)) - (Φ[β, Y] S) -
        (-((Fintype.card κ : ℝ) / 2) * (β * trace ((1 + β • S)⁻¹ * x)) +
          β / 2 * (β * trace ((1 + β • S)⁻¹ * x * (1 + β • S)⁻¹ * (Yᵀ * Y))))| ≤
      Fintype.card ι * β ^ 2 * (Fintype.card κ / 2 + β / 2 * ‖Yᵀ * Y‖) * ‖x‖ ^ 2 := by
  have hA : (1 + β • S).PosDef := PosDef.one.add_posSemidef (hS.smul hβ)
  have e : 1 + β • (S + x) = 1 + β • S + β • x := by rw [smul_add, add_assoc]
  have hB : (1 + β • S + β • x).PosDef := e ▸ PosDef.one.add_posSemidef (hSx.smul hβ)
  have hAn := norm_inv_one_add_smul_le hS hβ
  have hBn : ‖(1 + β • S + β • x)⁻¹‖ ≤ 1 := e ▸ norm_inv_one_add_smul_le hSx hβ
  have h1 : |Real.log (det (1 + β • S + β • x)) - Real.log (det (1 + β • S)) -
      trace ((1 + β • S)⁻¹ * (β • x))| ≤ Fintype.card ι * ‖β • x‖ ^ 2 := by
    refine (abs_log_det_add_sub_sub_trace_le hA hB).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) ?_) (sq_nonneg _)
    exact (mul_le_of_le_one_left (norm_nonneg _) hAn).trans hBn
  have h2 : |trace ((1 + β • S + β • x)⁻¹ * (Yᵀ * Y)) - trace ((1 + β • S)⁻¹ * (Yᵀ * Y)) +
      trace ((1 + β • S)⁻¹ * (β • x) * (1 + β • S)⁻¹ * (Yᵀ * Y))| ≤
      Fintype.card ι * ‖β • x‖ ^ 2 * ‖Yᵀ * Y‖ := by
    refine (abs_trace_inv_add_mul_sub_le hA.isUnit hB.isUnit).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (Nat.cast_nonneg _) ?_) (sq_nonneg _)) (norm_nonneg _)
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hAn)).trans hBn
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul] at h1
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, smul_eq_mul] at h2
  rw [norm_smul, Real.norm_of_nonneg hβ, mul_pow] at h1 h2
  rw [e]
  have hn : 0 ≤ (Fintype.card κ : ℝ) / 2 := by positivity
  have hb : 0 ≤ β / 2 := by positivity
  set d1 := Real.log (det (1 + β • S + β • x)) - Real.log (det (1 + β • S)) -
    β * trace ((1 + β • S)⁻¹ * x) with hd1
  set d2 := trace ((1 + β • S + β • x)⁻¹ * (Yᵀ * Y)) - trace ((1 + β • S)⁻¹ * (Yᵀ * Y)) +
    β * trace ((1 + β • S)⁻¹ * x * (1 + β • S)⁻¹ * (Yᵀ * Y)) with hd2
  have h3 : |-((Fintype.card κ : ℝ) / 2) * d1 - β / 2 * d2| ≤
      (Fintype.card κ : ℝ) / 2 * (Fintype.card ι * (β ^ 2 * ‖x‖ ^ 2)) +
        β / 2 * (Fintype.card ι * (β ^ 2 * ‖x‖ ^ 2) * ‖Yᵀ * Y‖) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_neg, abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left h1 hn
    · rw [abs_mul, abs_of_nonneg hb]
      exact mul_le_mul_of_nonneg_left h2 hb
  refine le_of_eq_of_le (congrArg abs ?_) (h3.trans_eq (by ring))
  simp only [hd1, hd2]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Ω → Matrix ι ι ℝ}
  {S₀ : Matrix ι ι ℝ} {β a ε : ℝ} {O : Ω → ℝ}

/-- **The posterior of the hidden layers is the prior tilted by the log evidence.** -/
theorem posteriorMean_eq_integral_tilted (hS : ∀ θ, (S θ).PosSemidef) (hβ : 0 ≤ β)
    (Y : Matrix κ ι ℝ) (O : Ω → ℝ) :
    (∫ θ, O θ * ∫ z : κ → EuclideanSpace ℝ ι, exp (-(β / 2) * ∑ a, ∑ ν, (z a ν - Y a ν) ^ 2)
          ∂(Measure.pi fun _ => multivariateGaussian 0 (S θ)) ∂μ) /
        (∫ θ, ∫ z : κ → EuclideanSpace ℝ ι, exp (-(β / 2) * ∑ a, ∑ ν, (z a ν - Y a ν) ^ 2)
          ∂(Measure.pi fun _ => multivariateGaussian 0 (S θ)) ∂μ) =
      ∫ θ, O θ ∂μ.tilted (fun θ => Φ[β, Y] (S θ)) := by
  simp only [integral_pi_exp_neg_sum_sq_multivariateGaussian (hS _) hβ Y]
  rw [integral_tilted, ← integral_div]
  exact integral_congr_ae (.of_forall fun θ => by
    simp only [smul_eq_mul]
    ring)

/-- The log evidence is continuous on positive semidefinite feature kernels. -/
private lemma continuousOn_logEvidence {β : ℝ} (hβ : 0 ≤ β) (Y : Matrix κ ι ℝ) :
    ContinuousOn (fun T : Matrix ι ι ℝ => Φ[β, Y] T) {T | T.PosSemidef} := by
  have hd : Continuous fun T : Matrix ι ι ℝ => det (1 + β • T) := by fun_prop
  have hne (T : Matrix ι ι ℝ) (hT : T ∈ {T : Matrix ι ι ℝ | T.PosSemidef}) :
      det (1 + β • T) ≠ 0 := (PosDef.one.add_posSemidef (hT.smul hβ)).det_pos.ne'
  have hinv : ContinuousOn (fun T : Matrix ι ι ℝ => (1 + β • T)⁻¹) {T | T.PosSemidef} := by
    refine fun T hT => (ContinuousAt.comp (g := fun A : Matrix ι ι ℝ => A⁻¹)
      (f := fun T => 1 + β • T) ?_ (by fun_prop)).continuousWithinAt
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hne T hT)
  refine (continuousOn_const.mul (hd.continuousOn.log hne)).sub (continuousOn_const.mul ?_)
  exact (continuous_id.matrix_trace).comp_continuousOn
    (hinv.mul continuousOn_const)

/-- The linearisation of the log evidence at `S₀`, the bracket of thesis (8.5). -/
local notation "DΦ[" β ", " Y ", " S "]" =>
  LinearMap.toContinuousLinearMap
    (-((Fintype.card κ : ℝ) / 2 * β) • (traceLinearMap ι ℝ ℝ ∘ₗ
        LinearMap.mulLeft ℝ (1 + β • S)⁻¹) +
      (β / 2 * β) • (traceLinearMap ι ℝ ℝ ∘ₗ LinearMap.mulRight ℝ
        ((1 + β • S)⁻¹ * (Matrix.transpose Y * Y)) ∘ₗ LinearMap.mulLeft ℝ (1 + β • S)⁻¹))

/-- **Leading finite width correction to a posterior mean** (thesis Conjecture 8.3.1). Let
`δ θ = S θ - S₀` with `E ‖δ‖⁴ ≤ ε²`, and let `a ≥ sd (O)` under the prior. Then the posterior mean
of `O` is its prior mean plus its prior covariance with `DΦ δ`, up to
`2 a ε (C + ‖DΦ‖² + ‖DΦ‖ C √ε)`. -/
theorem abs_posteriorMean_sub_sub_covariance_le [IsProbabilityMeasure μ]
    (hS : ∀ θ, (S θ).PosSemidef) (hS₀ : S₀.PosSemidef) (hSm : AEStronglyMeasurable S μ)
    (hβ : 0 ≤ β) (Y : Matrix κ ι ℝ) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (h4 : Integrable (fun θ => ‖S θ - S₀‖ ^ 4) μ) (hmom : ∫ θ, ‖S θ - S₀‖ ^ 4 ∂μ ≤ ε ^ 2)
    (hO : MemLp O 2 μ) (hvar : ∫ θ, (O θ - ∫ x, O x ∂μ) ^ 2 ∂μ ≤ a ^ 2)
    {M c C : ℝ}
    (hM : M = Fintype.card ι * β ^ 2 * (Fintype.card κ / 2 + β / 2 * ‖Yᵀ * Y‖))
    (hc : c = -(Φ[β, Y] S₀))
    (hC : C = (exp c + 2) * (1 + (‖DΦ[β, Y, S₀]‖ + M) ^ 2) + (‖DΦ[β, Y, S₀]‖ + M) + M)
    (hsmall : ‖DΦ[β, Y, S₀]‖ * √ε + C * ε ≤ 1 / 2) :
    |∫ θ, O θ ∂μ.tilted (fun θ => Φ[β, Y] (S θ)) - ∫ θ, O θ ∂μ -
        (∫ θ, O θ * DΦ[β, Y, S₀] (S θ - S₀) ∂μ -
          (∫ θ, O θ ∂μ) * ∫ θ, DΦ[β, Y, S₀] (S θ - S₀) ∂μ)| ≤
      2 * a * ε * (C + ‖DΦ[β, Y, S₀]‖ ^ 2 + ‖DΦ[β, Y, S₀]‖ * C * √ε) := by
  set f : Matrix ι ι ℝ → ℝ := fun x => (Φ[β, Y] (S₀ + x)) - (Φ[β, Y] S₀) with hf
  have htilt : μ.tilted (fun θ => f (S θ - S₀)) = μ.tilted (fun θ => Φ[β, Y] (S θ)) := by
    have h : (fun θ => f (S θ - S₀)) = fun θ => (Φ[β, Y] (S θ)) + c := by
      funext θ
      simp only [hf, hc, add_sub_cancel]
      ring
    rw [h, Measure.tilted_add_const]
  have hfm : AEStronglyMeasurable (fun θ => f (S θ - S₀)) μ := by
    have h : AEStronglyMeasurable (fun θ => Φ[β, Y] (S θ)) μ := by
      refine ((continuousOn_logEvidence hβ Y).domRestrict.measurable.comp_aemeasurable
        (hSm.aemeasurable.subtype_mk (s := {T | T.PosSemidef}) (hfs := hS))).aestronglyMeasurable
    refine (AEStronglyMeasurable.sub h (aestronglyMeasurable_const
      (b := Φ[β, Y] S₀))).congr (.of_forall fun θ => ?_)
    simp only [hf, add_sub_cancel, Pi.sub_apply]
  have hfc (θ : Ω) : f (S θ - S₀) ≤ c := by
    have hpos : (1 + β • S θ).PosDef := PosDef.one.add_posSemidef ((hS θ).smul hβ)
    have hdet : 1 ≤ det (1 + β • S θ) := by
      exact ((hS θ).smul hβ).one_le_det_one_add
    have htr : 0 ≤ trace ((1 + β • S θ)⁻¹ * (Yᵀ * Y)) := by
      refine hpos.inv.posSemidef.trace_mul_nonneg ?_
      simpa using posSemidef_conjTranspose_mul_self Y
    simp only [hf, hc, add_sub_cancel]
    have h1 : 0 ≤ (Fintype.card κ : ℝ) / 2 * Real.log (det (1 + β • S θ)) :=
      mul_nonneg (by positivity) (Real.log_nonneg hdet)
    have h2 : 0 ≤ β / 2 * trace ((1 + β • S θ)⁻¹ * (Yᵀ * Y)) := mul_nonneg (by positivity) htr
    linarith
  have hfL (θ : Ω) : |f (S θ - S₀) - DΦ[β, Y, S₀] (S θ - S₀)| ≤ M * ‖S θ - S₀‖ ^ 2 := by
    have h := abs_logEvidence_sub_linear_le hS₀ (x := S θ - S₀)
      (by rw [add_sub_cancel]; exact hS θ) hβ Y
    rw [hM]
    refine le_of_eq_of_le (congrArg abs ?_) h
    simp only [hf, LinearMap.coe_toContinuousLinearMap', LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, traceLinearMap_apply, smul_eq_mul, Matrix.mul_assoc]
    ring
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have key := abs_integral_tilted_sub_sub_le_of_abs_sub_le_mul_sq (f := f) (L := DΦ[β, Y, S₀])
    (δ := fun θ => S θ - S₀) hM0 ha hε (hSm.sub aestronglyMeasurable_const) h4 hmom hO hvar hfm
    (.of_forall hfc) (.of_forall hfL) hC hsmall
  rwa [htilt] at key

end Renormalization
