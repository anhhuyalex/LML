/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.MLPInitialization
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MapProdFiberLaw
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.Probability.Distributions.Gaussian.Continuity
import TauCeti.Probability.Kernel.Randomization

/-!
# Induced laws and randomized neural-network layers

The primary semantics is a pushforward measure.  Kernel-valued randomized maps then make
independently initialized layers compositional without using formal products of Dirac deltas.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory ComplexConjugate

namespace NeuralNetwork

universe uΘ uX uY uA uB

variable {A : Type uA} {E S : Type uB} {ι : Type uX} {κ : Type uY}

/-- An architecture-independent model whose evaluator is jointly measurable in parameters and
input. -/
structure ParamModel (Θ : Type uΘ) (X : Type uX) (Y : Type uY)
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y] where
  /-- Evaluate parameters `θ : Θ` at an input `x : X`. -/
  eval : Θ → X → Y
  /-- Joint measurability of evaluation in the parameter and input variables. -/
  measurable_eval : Measurable fun p : Θ × X => eval p.1 p.2

namespace ParamModel

variable {Θ : Type uΘ} {X : Type uX} {Y : Type uY}
  [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]

theorem measurable_eval_fixed (F : ParamModel Θ X Y) (x : X) :
    Measurable fun θ => F.eval θ x := by
  exact F.measurable_eval.comp (measurable_id.prodMk measurable_const)

/-- The outputs on a dataset are measurable in the parameters. -/
theorem measurable_evalBatch (F : ParamModel Θ X Y) (D : A → X) :
    Measurable fun θ a => F.eval θ (D a) := by
  exact Measurable.of_eval fun a => F.measurable_eval_fixed (D a)

/-- Distribution of the finite-dataset outputs induced by a parameter law. -/
def outputLaw (F : ParamModel Θ X Y) (D : A → X) (μ : Measure Θ) : Measure (A → Y) :=
  μ.map fun θ a => F.eval θ (D a)

/-- The defining formula of `outputLaw`, for rewriting. -/
theorem outputLaw_def (F : ParamModel Θ X Y) (D : A → X) (μ : Measure Θ) :
    outputLaw F D μ =
      μ.map fun θ a => F.eval θ (D a) := rfl

/-- A measurable pushforward of a probability measure is a probability measure.

Informal proof: evaluate the pushforward on the whole space; measurability of the batched
evaluator turns the preimage of `univ` into `univ`, whose mass is one. See
<https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Measure/Map.html>. -/
instance instIsProbabilityMeasureOutputLaw (F : ParamModel Θ X Y) (D : A → X)
    (μ : Measure Θ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (F.outputLaw D μ) := by
  simp only [outputLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (F.measurable_evalBatch D).aemeasurable).mpr inferInstance

/-- Observable formula for the induced output law.

Informal proof: unfold `outputLaw` and apply `MeasureTheory.integral_map` using
`measurable_evalBatch`; the strong-measurability hypothesis is exactly the remaining premise.
See <https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Integral/Bochner/Basic.html>. -/
theorem integral_outputLaw [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ParamModel Θ X Y) (D : A → X) (μ : Measure Θ) (G : (A → Y) → E)
    (hG : AEStronglyMeasurable G (F.outputLaw D μ)) :
    ∫ y, G y ∂F.outputLaw D μ = ∫ θ, G (fun a => F.eval θ (D a)) ∂μ := by
  simp only [outputLaw_def] at hG ⊢
  exact integral_map (F.measurable_evalBatch D).aemeasurable hG

/-- For fixed parameters the outputs on a dataset are measurable in the dataset.  So
`Kernel.deterministic (fun D a => F.eval θ (D a)) (F.measurable_evalBatch_dataset θ)` is the
conditional law of the outputs given the dataset. -/
theorem measurable_evalBatch_dataset (F : ParamModel Θ X Y) (θ : Θ) :
    Measurable fun (D : A → X) a => F.eval θ (D a) :=
  Measurable.of_eval fun a =>
    F.measurable_eval.comp (measurable_const.prodMk (measurable_pi_apply a))

/-- Integrating the deterministic conditional outputs of a fixed dataset against the parameter law
gives the output law. -/
theorem deterministic_evalBatch_comp_eq_outputLaw (F : ParamModel Θ X Y) (D : A → X)
    (μ : Measure Θ) :
    Kernel.deterministic (fun θ a => F.eval θ (D a)) (F.measurable_evalBatch D) ∘ₘ μ =
      F.outputLaw D μ :=
  Measure.deterministic_comp_eq_map (F.measurable_evalBatch D)

end ParamModel

namespace MLPShape

/-- A fixed MLP architecture as an architecture-independent measurable parameterized model. -/
def paramModel {m n : ℕ} (S : MLPShape m n) (σ : ℝ → ℝ) (hσ : Measurable σ) :
    ParamModel S.Params (Fin m → ℝ) (Fin n → ℝ) where
  eval := S.eval σ
  measurable_eval := S.measurable_eval hσ

@[simp] theorem paramModel_eval {m n : ℕ} (S : MLPShape m n) (σ : ℝ → ℝ)
    (hσ : Measurable σ) (θ : S.Params) (x : Fin m → ℝ) :
    (S.paramModel σ hσ).eval θ x = S.eval σ θ x := rfl

/-- The output law of `f(x; θ)` on a dataset is exactly the parameter-law pushforward, now
specialized to an MLP shape. -/
theorem outputLaw_eq_map_eval {m n : ℕ} (S : MLPShape m n) (σ : ℝ → ℝ)
    (hσ : Measurable σ) (D : A → Fin m → ℝ) (μ : Measure S.Params) :
    (S.paramModel σ hσ).outputLaw D μ =
      μ.map (fun θ a => S.eval σ θ (D a)) := rfl

/-- The Chapter 2 output ensemble is the pushforward of the explicit full-network Gaussian
parameter law. -/
theorem outputLaw_gaussianInit_eq_map {m n : ℕ} (S : MLPShape m n) (σ : ℝ → ℝ)
    (hσ : Measurable σ) (p : S.Hyperparams) (D : A → Fin m → ℝ) :
    (S.paramModel σ hσ).outputLaw D (S.gaussianInit p) =
      (S.gaussianInit p).map (fun θ a => S.eval σ θ (D a)) := rfl

end MLPShape

/-- The source's zero-variance Gaussian limit, stated rigorously as weak convergence of probability
measures: the laws `𝒩(s, v)` converge to the point mass at `s` as `v → 0`. -/
theorem tendsto_gaussianReal_zero_variance (s : ℝ) :
    Tendsto (fun v : ℝ≥0 => (gaussianReal s v).toProbabilityMeasure) (nhds 0)
      (nhds (diracProba s)) := by
  have h : (gaussianReal s 0).toProbabilityMeasure = diracProba s :=
    Subtype.ext (gaussianReal_zero_var s)
  rw [← h]
  exact (TauCeti.Probability.continuous_gaussianReal.comp (Continuous.prodMk_right s)).tendsto 0

/-- The unregularized Fourier kernel in the source's formal delta representation is not Lebesgue
integrable.

Informal proof: the complex exponential has norm one for every real frequency, so its norm has
infinite integral over `ℝ`.  Thus the displayed Fourier integral cannot be a Bochner/Lebesgue
integral; it must be interpreted distributionally.  See
<https://en.wikipedia.org/wiki/Dirac_delta_function#Fourier_transform>. -/
theorem not_integrable_dirac_fourierKernel (z s : ℝ) :
    ¬ Integrable (fun Λ : ℝ => Complex.exp ((Λ * (z - s) : ℂ) * Complex.I)) := by
  intro h
  -- The integrand has norm one at every frequency, so integrability would force the constant
  -- function `1` to be integrable against Lebesgue measure, contradicting `volume univ = ∞`.
  have hrew : (fun Λ : ℝ => ‖Complex.exp ((Λ * (z - s) : ℂ) * Complex.I)‖ₑ) =
      fun _ : ℝ => (1 : ℝ≥0∞) := by
    funext Λ
    simpa [Complex.ofReal_mul, Complex.ofReal_sub] using
      Complex.eNorm_exp_ofReal_mul_I (Λ * (z - s))
  have hln : ∫⁻ Λ : ℝ, (1 : ℝ≥0∞) ∂volume < ∞ := by
    rw [← hrew]
    exact h.2
  rw [lintegral_one] at hln
  rw [Real.volume_univ] at hln
  exact (lt_irrefl ∞) hln

/-- For positive variance, the regularized Fourier integral in the source is an ordinary integral
and equals the Gaussian density.

Informal proof: this is the Fourier transform of the centered Gaussian.  Complete the square (or
apply the already-formalized Gaussian Fourier transform), then translate by `s`; the factor
`1/(2π)` yields variance `K`.  See Mathlib's Gaussian Fourier transform development:
<https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Gaussian/FourierTransform.html>. -/
theorem gaussianPDFReal_eq_regularizedFourierIntegral (s z : ℝ) (K : ℝ≥0) (hK : K ≠ 0) :
    (gaussianPDFReal s K z : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ Λ : ℝ, Complex.exp
          (-(K : ℂ) / 2 * (Λ : ℂ) ^ 2 + Complex.I * (Λ : ℂ) * ((z - s : ℝ) : ℂ)) := by
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hK
  have hKne : (K : ℂ) ≠ 0 := by exact_mod_cast hKpos.ne'
  have hb : (-(K : ℂ) / 2).re < 0 := by
    have h : -(K : ℂ) / 2 = ((-(K : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h, Complex.ofReal_re]
    linarith
  have hsqrt : ((Real.pi : ℂ) / -(-(K : ℂ) / 2)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (2 * Real.pi / (K : ℝ)) : ℂ) := by
    have h : (Real.pi : ℂ) / -(-(K : ℂ) / 2) = ((2 * Real.pi / (K : ℝ) : ℝ) : ℂ) := by
      push_cast
      field_simp
    rw [h, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    norm_num
  have hreal : (Real.sqrt (2 * Real.pi * (K : ℝ)))⁻¹ =
      1 / (2 * Real.pi) * Real.sqrt (2 * Real.pi / (K : ℝ)) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
    have h := Real.sq_sqrt (show 0 ≤ 2 * Real.pi by positivity)
    field_simp
    exact h.symm
  -- The integrand is the exponential of a quadratic polynomial in the frequency.
  have hint : (∫ Λ : ℝ, Complex.exp
        (-(K : ℂ) / 2 * (Λ : ℂ) ^ 2 + Complex.I * (Λ : ℂ) * ((z - s : ℝ) : ℂ))) =
      ∫ Λ : ℝ, Complex.exp
        (-(K : ℂ) / 2 * (Λ : ℂ) ^ 2 + Complex.I * ((z - s : ℝ) : ℂ) * (Λ : ℂ) + 0) := by
    congr 1 with Λ
    ring_nf
  rw [hint, integral_cexp_quadratic hb, hsqrt]
  simp only [gaussianPDFReal_def, hreal, mul_pow, Complex.I_sq]
  push_cast
  rw [mul_assoc]
  congr 3
  field_simp
  ring

/-- Batched affine preactivation, with sample and neuron indices kept separate. -/
def batchPreactivation [Fintype ι] (q : LayerParams ι κ)
    (s : A → ι → ℝ) : A → κ → ℝ :=
  fun a => (DenseLayer.ofParams q).preactivation (s a)

/-- Batched affine evaluation is jointly measurable in parameters and inputs.

Informal proof: each output coordinate is a bias projection plus a finite sum of products of
measurable coordinate projections. Measurability of a function into a finite product is equivalent
to measurability of every coordinate. See
<https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/MeasurableSpace/Constructions.html>. -/
theorem measurable_batchPreactivation [Fintype ι] [Finite κ] :
    Measurable (fun p : LayerParams ι κ × (A → ι → ℝ) =>
      batchPreactivation p.1 p.2) := by
  let _ := Fintype.ofFinite κ
  exact Measurable.of_eval fun a => DenseLayer.measurable_preactivation.comp
    (f := fun p : LayerParams ι κ × (A → ι → ℝ) => (p.1, p.2 a))
    (measurable_fst.prodMk ((measurable_pi_apply a).comp measurable_snd))

/-- Applying a measurable activation coordinatewise to every sample of a batch is measurable. -/
theorem measurable_comp_batch {σ : ℝ → ℝ} (hσ : Measurable σ) :
    Measurable fun (z : A → ι → ℝ) a i => σ (z a i) :=
  Measurable.of_eval fun a => Measurable.of_eval fun i =>
    hσ.comp ((measurable_pi_apply i).comp (measurable_pi_apply a))

/-- Covariance across samples for one initialized output neuron. -/
def layerCovariance (p : InitHyperparams) (s : A → ι → ℝ) [Fintype ι] : Matrix A A ℝ :=
  fun a a' => p.biasVariance + scaledWeightVariance p ι * ∑ i, s a i * s a' i

/-- The layer covariance is positive semidefinite.

Informal proof: for a coefficient vector `v`, expand its quadratic form as
`C_b (∑ a, v a)^2 + (C_W / |ι|) ∑ i, (∑ a, v a * s a i)^2`.  Both coefficients are nonnegative
and every square is nonnegative.  The covariance is symmetric by commutativity.  This is the Gram
matrix argument described at <https://en.wikipedia.org/wiki/Gram_matrix#Positive-semidefiniteness>. -/
theorem layerCovariance_posSemidef [Fintype ι]
    (p : InitHyperparams) (s : A → ι → ℝ) : (layerCovariance p s).PosSemidef := by
  -- The covariance matrix is the all-ones matrix scaled by the bias variance plus the Gram
  -- matrix `S * Sᴴ` of the input vectors scaled by the fan-in-normalized weight variance.
  let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing (K := ℝ)
  let S : Matrix A ι ℝ := fun a i => s a i
  let J : Matrix A A ℝ := fun _ _ => (1 : ℝ)
  let G : Matrix A A ℝ := fun a a' => ∑ i, s a i * s a' i
  have hS : layerCovariance p s =
      (p.biasVariance : ℝ) • J + (scaledWeightVariance p ι : ℝ) • G := by
    ext a a'
    simp only [layerCovariance, Matrix.add_apply, J, G]
    change (p.biasVariance : ℝ) + (scaledWeightVariance p ι : ℝ) * (∑ i, s a i * s a' i) =
      (p.biasVariance : ℝ) * 1 + (scaledWeightVariance p ι : ℝ) * (∑ i, s a i * s a' i)
    simp
  have hJ : J.PosSemidef := by
    have hJ' : J = Matrix.vecMulVec (fun _ : A => (1 : ℝ)) (star (fun _ : A => (1 : ℝ))) := by
      ext a a'
      simp [J, Matrix.vecMulVec]
    rw [hJ']
    exact Matrix.posSemidef_vecMulVec_self_star (fun _ : A => (1 : ℝ))
  have hG : G.PosSemidef := by
    have hG' : G = S * Matrix.conjTranspose S := by
      ext a a'
      exact rfl
    rw [hG']
    exact Matrix.posSemidef_self_mul_conjTranspose S
  rw [hS]
  exact (Matrix.PosSemidef.smul hJ
      (show 0 ≤ (p.biasVariance : ℝ) from (p.biasVariance : ℝ≥0).val_nonneg)).add
    (Matrix.PosSemidef.smul hG
      (show 0 ≤ (scaledWeightVariance p ι : ℝ) from (scaledWeightVariance p ι : ℝ≥0).val_nonneg))

/-- The quadratic form of the layer covariance is a sum of squares. -/
private lemma dotProduct_layerCovariance_mulVec [Fintype ι] [Fintype A] (p : InitHyperparams)
    (s : A → ι → ℝ) (t : A → ℝ) :
    t ⬝ᵥ (layerCovariance p s).mulVec t =
      p.biasVariance * (∑ a, t a) ^ 2 +
        scaledWeightVariance p ι * ∑ i, (∑ a, t a * s a i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, layerCovariance, sq, add_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun i _ => by ring

/-- The characteristic function of the parameters `(w, b)` of one output neuron, with
independent centred Gaussian weights and bias. -/
private lemma integral_exp_row_params [Fintype ι] (v c : ℝ≥0) (u : ι → ℝ) (x : ℝ) :
    ∫ q : (ι → ℝ) × ℝ, Complex.exp (((q.2 * x + ∑ i, q.1 i * u i : ℝ) : ℂ) * Complex.I)
        ∂((Measure.pi fun _ : ι => gaussianReal 0 v).prod (gaussianReal 0 c)) =
      Complex.exp (((-(c * x ^ 2 + v * ∑ i, u i ^ 2) / 2 : ℝ) : ℂ)) := by
  have hchar (w : ℝ≥0) (y : ℝ) : ∫ x : ℝ, Complex.exp (((x * y : ℝ) : ℂ) * Complex.I)
      ∂gaussianReal 0 w = Complex.exp ((-(w * y ^ 2) / 2 : ℝ) : ℂ) := by
    have h := charFun_gaussianReal (μ := 0) (v := w) y
    rw [charFun_apply_real] at h
    push_cast
    simpa [mul_comm, neg_div] using h
  have hsplit (q : (ι → ℝ) × ℝ) :
      Complex.exp (((q.2 * x + ∑ i, q.1 i * u i : ℝ) : ℂ) * Complex.I) =
        (∏ i, Complex.exp (((q.1 i * u i : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((q.2 * x : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_sum, ← Complex.exp_add, ← Finset.sum_mul]
    push_cast
    ring_nf
  simp_rw [hsplit]
  rw [integral_prod_mul (fun w : ι → ℝ => ∏ i, Complex.exp (((w i * u i : ℝ) : ℂ) * Complex.I))
      (fun b : ℝ => Complex.exp (((b * x : ℝ) : ℂ) * Complex.I)),
    integral_fintype_prod_eq_prod (fun i (y : ℝ) =>
      Complex.exp (((y * u i : ℝ) : ℂ) * Complex.I))]
  simp_rw [hchar]
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  norm_cast
  rw [Finset.mul_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
  ring

/-- One initialized output neuron's batched preactivation has the multivariate Gaussian law with
covariance `layerCovariance p s`: the two characteristic functions agree. -/
private theorem map_row_preactivation [Fintype ι] [Fintype A] [DecidableEq A]
    (p : InitHyperparams) (s : A → ι → ℝ) :
    ((Measure.pi (fun _ : ι => gaussianReal 0 (scaledWeightVariance p ι))).prod
        (gaussianReal 0 p.biasVariance)).map
      (fun q : (ι → ℝ) × ℝ => WithLp.toLp 2 fun a => q.2 + ∑ i, q.1 i * s a i) =
      multivariateGaussian 0 (layerCovariance p s) := by
  have hmeas : Measurable fun q : (ι → ℝ) × ℝ =>
      WithLp.toLp 2 fun a => q.2 + ∑ i, q.1 i * s a i := by fun_prop
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hinner (q : (ι → ℝ) × ℝ) :
      inner ℝ (WithLp.toLp 2 fun a => q.2 + ∑ i, q.1 i * s a i) t =
        q.2 * ∑ a, t a + ∑ i, q.1 i * ∑ a, t a * s a i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop),
    charFun_multivariateGaussian (layerCovariance_posSemidef p s)]
  simp_rw [hinner]
  rw [integral_exp_row_params, dotProduct_layerCovariance_mulVec, inner_zero_right]
  congr 1
  push_cast
  ring

/-- Exact joint law of all batched preactivations in one initialized layer.

Informal proof: for fixed `j`, the batch is an affine linear image of the centered jointly Gaussian
bias and weight row.  Its mean is zero and its covariance is `layerCovariance p s` by the coordinate
moment lemmas.  Different `j` use disjoint independent parameter rows, so the joint law is the
product of the per-neuron row laws; `map_row_preactivation` identifies each row law with
`multivariateGaussian 0 (layerCovariance p s)`.  See Mathlib's multivariate Gaussian construction:
<https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/Distributions/Gaussian/Multivariate.html>. -/
theorem map_evalBatch_layerGaussianInit [Fintype ι] [Fintype κ] [Fintype A] [DecidableEq A]
    (p : InitHyperparams) (s : A → ι → ℝ) :
    (layerGaussianInit p ι κ).map (fun q j => WithLp.toLp 2 fun a => batchPreactivation q s a j) =
      Measure.pi (fun _ : κ => multivariateGaussian 0 (layerCovariance p s)) := by
  let rowLaw : Measure ((ι → ℝ) × ℝ) :=
    (Measure.pi fun _ : ι => gaussianReal 0 (scaledWeightVariance p ι)).prod
      (gaussianReal 0 p.biasVariance)
  let T : (ι → ℝ) × ℝ → EuclideanSpace ℝ A := fun q =>
    WithLp.toLp 2 fun a => q.2 + ∑ i, q.1 i * s a i
  let e : (κ → ι → ℝ) × (κ → ℝ) ≃ᵐ (κ → (ι → ℝ) × ℝ) :=
    (MeasurableEquiv.arrowProdEquivProdArrow (ι → ℝ) ℝ κ).symm
  have hT : Measurable T := by fun_prop
  have hmap_e : (layerGaussianInit p ι κ).map e = Measure.pi fun _ : κ => rowLaw :=
    (measurePreserving_arrowProdEquivProdArrow (ι → ℝ) ℝ κ
      (fun _ => Measure.pi fun _ : ι => gaussianReal 0 (scaledWeightVariance p ι))
      (fun _ => gaussianReal 0 p.biasVariance)).symm.map_eq
  have hrow : rowLaw.map T = multivariateGaussian 0 (layerCovariance p s) :=
    map_row_preactivation p s
  have hF : (fun (q : LayerParams ι κ) j => WithLp.toLp 2 fun a => batchPreactivation q s a j) =
      (fun r : κ → (ι → ℝ) × ℝ => fun j => T (r j)) ∘ e := by
    funext q j
    have he : e q j = (q.1 j, q.2 j) := rfl
    simp [he, T, batchPreactivation, DenseLayer.ofParams]
  have hTpi : Measurable fun (r : κ → (ι → ℝ) × ℝ) j => T (r j) :=
    Measurable.of_eval fun j => hT.comp (measurable_pi_apply j)
  have : IsProbabilityMeasure (rowLaw.map T) := by rw [hrow]; infer_instance
  have hneurons : (Measure.pi fun _ : κ => rowLaw).map (fun r j => T (r j)) =
      Measure.pi fun _ : κ => multivariateGaussian 0 (layerCovariance p s) := by
    rw [Measure.pi_map_pi fun _ => hT.aemeasurable, hrow]
  rw [hF, ← Measure.map_map hTpi e.measurable, hmap_e, hneurons]

/-- Randomized dense-layer kernel under independent Gaussian initialization: one draw of the
parameters is used for the whole batch. -/
def randomLayerKernel [Fintype ι] [Fintype κ] (p : InitHyperparams) :
    Kernel (A → ι → ℝ) (A → κ → ℝ) :=
  (Kernel.id ×ₖ Kernel.const _ (layerGaussianInit p ι κ)).map fun q => batchPreactivation q.2 q.1

/-- The conditional law of a deeper affine layer is the pushforward of a fresh independent
parameter law, the rigorous measure-theoretic form of the source's product-of-Dirac display. -/
theorem randomLayerKernel_apply [Fintype ι] [Fintype κ] (p : InitHyperparams)
    (s : A → ι → ℝ) :
    randomLayerKernel p s =
      Measure.map (fun q : LayerParams ι κ => batchPreactivation q s)
        (layerGaussianInit p ι κ) :=
  Kernel.map_id_prod_const_apply _ _ (measurable_batchPreactivation.comp measurable_swap) s

namespace MLPShape

/-- Kernel semantics of an independently initialized MLP on a shared finite batch.

Informal construction: an output node is `randomLayerKernel`.  At a hidden node, compose its
random affine kernel, the deterministic coordinatewise activation kernel, and the recursively
constructed tail.  Kernel composition integrates over the fresh parameter law at each layer,
which is exactly independent initialization.  See
<https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/Kernel/Composition/Comp.html>. -/
def outputKernel {σ : ℝ → ℝ} (hσ : Measurable σ) (A : Type uA) {m n : ℕ} :
    (S : MLPShape m n) → S.Hyperparams → Kernel (A → Fin m → ℝ) (A → Fin n → ℝ)
  | .output, p => randomLayerKernel p
  | .hidden tail, p =>
      tail.outputKernel hσ A p.2 ∘ₖ Kernel.deterministic _ (measurable_comp_batch hσ) ∘ₖ
        randomLayerKernel p.1

@[simp] theorem outputKernel_output {σ : ℝ → ℝ} (hσ : Measurable σ) (A : Type uA) {m n : ℕ}
    (p : InitHyperparams) :
    (MLPShape.output : MLPShape m n).outputKernel hσ A p = randomLayerKernel p := rfl

@[simp] theorem outputKernel_hidden {σ : ℝ → ℝ} (hσ : Measurable σ) (A : Type uA) {m n k : ℕ}
    (p : InitHyperparams) (tail : MLPShape k n) (p' : tail.Hyperparams) :
    (MLPShape.hidden (m := m) tail).outputKernel hσ A (p, p') =
      tail.outputKernel hσ A p' ∘ₖ Kernel.deterministic _ (measurable_comp_batch hσ) ∘ₖ
        (randomLayerKernel (A := A) (ι := Fin m) (κ := Fin k) p) := rfl

/-- Recursive integration of fresh layer parameters agrees with one global pushforward of the
joint independent parameter law.

Informal proof: induct on the shape. The output case is `randomLayerKernel_apply`. In the hidden
case, expand kernel composition, use Tonelli/Fubini for the product probability measure, and apply
the induction hypothesis. The evaluator recursion `MLPShape.eval_hidden` identifies the composed
integrand with full MLP evaluation. See Mathlib's kernel-composition API:
<https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/Kernel/Composition/Comp.html>. -/
theorem outputKernel_apply_eq_outputLaw {σ : ℝ → ℝ} (hσ : Measurable σ) (A : Type uA)
    {m n : ℕ} (S : MLPShape m n) (p : S.Hyperparams) (D : A → Fin m → ℝ) :
    S.outputKernel hσ A p D = (S.paramModel σ hσ).outputLaw D (S.gaussianInit p) := by
  induction S with
  | output => exact randomLayerKernel_apply p D
  | hidden tail ih =>
      rename_i m n k
      let f : LayerParams (Fin m) (Fin k) → A → Fin k → ℝ := fun q => batchPreactivation q D
      let act : (A → Fin k → ℝ) → A → Fin k → ℝ := fun z a i => σ (z a i)
      have hf : Measurable f := measurable_batchPreactivation.comp measurable_prodMk_right
      have hact : Measurable act := measurable_comp_batch hσ
      let G : (LayerParams (Fin m) (Fin k) × tail.Params) → A → Fin n → ℝ :=
        fun q a => tail.eval σ q.2 (act (f q.1) a)
      have hG : Measurable G := Measurable.of_eval fun a =>
        (tail.measurable_eval hσ).comp (measurable_snd.prodMk
          (((measurable_pi_apply a).comp hact).comp (hf.comp measurable_fst)))
      have hcomp : ⇑(tail.outputKernel hσ A p.2 ∘ₖ Kernel.deterministic act hact) =
          fun z => tail.outputKernel hσ A p.2 (act z) := by
        funext z
        rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]
      rw [outputKernel, Kernel.comp_apply, randomLayerKernel_apply, hcomp]
      refine (Measure.bind_map hf.aemeasurable
        ((tail.outputKernel hσ A p.2).measurable.comp hact).aemeasurable).trans ?_
      -- After the first layer is drawn, the induction hypothesis gives the law of the rest.
      have hbind : (fun q => tail.outputKernel hσ A p.2 (act (f q))) = fun q =>
          (tail.gaussianInit p.2).map fun θ' => G (q, θ') :=
        funext fun q => ih p.2 (act (f q))
      exact (congrArg (Measure.bind (layerGaussianInit p.1 (Fin m) (Fin k))) hbind).trans
        (Measure.map_prod_eq_bind_map _ _ hG).symm

end MLPShape

end NeuralNetwork

end

end
