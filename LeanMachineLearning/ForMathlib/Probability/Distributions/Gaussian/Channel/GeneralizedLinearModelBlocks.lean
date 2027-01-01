/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelRemainder
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelVariance
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiBlocks
import LeanMachineLearning.ForMathlib.Probability.Kernel.Composition.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The joint law of a generalized linear model in terms of independent blocks

Given the signal, the observations of a generalized linear model are independent, each together with
its row of the matrix and its noise. This file writes the joint law of the interpolating model in
this way: first the signal and the noise of the side channel, then the blocks.

## Main definition

* `ProbabilityTheory.glmSignalLaw`: the law of the noise of the side channel and the signal.

## Main results

* `ProbabilityTheory.isProbabilityMeasure_glmBlock`: the law of one block for a fixed signal.
* `ProbabilityTheory.measurePreserving_glmBlocks`: a signal with the law `glmSignalLaw` and
  independent blocks given the signal have the joint law `glmJointLaw`.
* `ProbabilityTheory.memLp_two_and_integral_sq_glmBlock_le`: second moments of functions of the
  observed value.
* `ProbabilityTheory.memLp_and_variance_log_glmPartition_signal_le`: the variance of the
  log-partition function over the observations, for a fixed signal and side channel.
-/

public section

open MeasureTheory Real Set
open scoped ENNReal

namespace ProbabilityTheory

variable {κ ι Y : Type*} [Fintype κ] [Fintype ι] [MeasurableSpace Y] {ν : Measure Y}
  [SigmaFinite ν] {f : Y → ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- **The law of the side channel and the signal**: the pair `(z, x)` has the density
`exp (d * z ⬝ x - d ^ 2 * |x| ^ 2 / 2)` with respect to the product of the standard Gaussian law and
the prior. So `x` has the prior law, and `z - d * x` is standard Gaussian and independent of `x`. -/
noncomputable def glmSignalLaw (ι : Type*) [Fintype ι] (μ : Measure ℝ) (d : ℝ) :
    Measure ((ι → ℝ) × (ι → ℝ)) :=
  ((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => μ)).withDensity fun r =>
    ENNReal.ofReal (exp (∑ i, d * r.1 i * r.2 i - d ^ 2 * (∑ i, r.2 i ^ 2) / 2))

omit [IsProbabilityMeasure μ] in
theorem glmSignalLaw_def (d : ℝ) : glmSignalLaw ι μ d =
    ((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => μ)).withDensity fun r =>
      ENNReal.ofReal (exp (∑ i, d * r.1 i * r.2 i - d ^ 2 * (∑ i, r.2 i ^ 2) / 2)) := (rfl)

/-- The reference measure of one block: the row of the matrix, the known noise, the hidden noise and
the observation. -/
local notation "β[" ι "," ν "]" => Measure.prod
  (Measure.prod (Measure.pi fun _ : ι => gaussianReal 0 1) (gaussianReal 0 1))
  (Measure.prod (gaussianReal 0 1) ν)

/-- The density of one block for the signal `x`: the density `f` of the observed value at the input
of the channel. -/
local notation "q[" f "," φ "," c "," σ "," x "]" =>
  fun t : ((ι → ℝ) × ℝ) × (ℝ × Y) => ENNReal.ofReal
  (f (Prod.snd (Prod.snd t)) (∑ i, φ * Prod.fst (Prod.fst t) i * x i + c * Prod.snd (Prod.fst t) +
    σ * Prod.fst (Prod.snd t)))

private theorem measurable_blockDensity (hfm : Measurable (Function.uncurry f)) (φ c σ : ℝ) :
    Measurable (Function.uncurry fun (r : (ι → ℝ) × (ι → ℝ)) (t : ((ι → ℝ) × ℝ) × (ℝ × Y)) =>
      q[f,φ,c,σ,r.2] t) := by
  have h : Measurable fun p : ((ι → ℝ) × (ι → ℝ)) × (((ι → ℝ) × ℝ) × (ℝ × Y)) =>
      (p.2.2.2, ∑ i, φ * p.2.1.1 i * p.1.2 i + c * p.2.1.2 + σ * p.2.2.1) := by fun_prop
  exact (hfm.comp h).ennreal_ofReal

/-- **The law of one block for a fixed signal is a probability measure.** The block contains the row
of the matrix, the known noise, the hidden noise and the observed value, and the density of the
observed value is `f` at the input of the channel. -/
theorem isProbabilityMeasure_glmBlock (hfm : Measurable (Function.uncurry f))
    (hf : ∀ y s, 0 ≤ f y s) (h1 : ∀ s, ∫ y, f y s ∂ν = 1) (φ c σ : ℝ) (x : ι → ℝ) :
    IsProbabilityMeasure (β[ι,ν].withDensity q[f,φ,c,σ,x]) := by
  have hm : Measurable fun t : ((ι → ℝ) × ℝ) × (ℝ × Y) => q[f,φ,c,σ,x] t :=
    (measurable_blockDensity hfm φ c σ).comp (measurable_prodMk_left (x := ((0 : ι → ℝ), x)))
  have hν (s : ℝ) : ∫⁻ y, ENNReal.ofReal (f y s) ∂ν = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (.of_integral_ne_zero ((h1 s).trans_ne one_ne_zero)) (.of_forall fun y => hf y s), h1,
      ENNReal.ofReal_one]
  have h2 (a : (ι → ℝ) × ℝ) : ∫⁻ q : ℝ × Y, ENNReal.ofReal
      (f q.2 (∑ i, φ * a.1 i * x i + c * a.2 + σ * q.1)) ∂(gaussianReal 0 1).prod ν = 1 := by
    have h3 : Measurable fun q : ℝ × Y => ENNReal.ofReal
      (f q.2 (∑ i, φ * a.1 i * x i + c * a.2 + σ * q.1)) := hm.comp measurable_prodMk_left
    rw [lintegral_prod _ h3.aemeasurable]
    simp [hν]
  refine ⟨?_⟩
  rw [withDensity_apply _ .univ, setLIntegral_univ, lintegral_prod _ hm.aemeasurable]
  simp [h2]

/-- **The joint law of a generalized linear model as a mixture over the signal.** First draw the
signal and the noise of the side channel from `glmSignalLaw`. Given them, draw independent blocks,
one for each observation, with the law of `isProbabilityMeasure_glmBlock`. The regrouping of the
coordinates maps this law to the joint law `glmJointLaw`. -/
theorem measurePreserving_glmBlocks (hfm : Measurable (Function.uncurry f)) (hf : ∀ y s, 0 ≤ f y s)
    (h1 : ∀ s, ∫ y, f y s ∂ν = 1) (φ c d σ : ℝ)
    {η : Kernel ((ι → ℝ) × (ι → ℝ)) (κ → ((ι → ℝ) × ℝ) × (ℝ × Y))} [IsSFiniteKernel η]
    (hη : ∀ r, η r = Measure.pi fun _ => β[ι,ν].withDensity q[f,φ,c,σ,r.2]) :
    MeasurePreserving (fun p : ((ι → ℝ) × (ι → ℝ)) × (κ → ((ι → ℝ) × ℝ) × (ℝ × Y)) =>
      (((Sum.elim (fun q : κ × ι => (p.2 q.1).1.1 q.2) (Sum.elim (fun k => (p.2 k).1.2) p.1.1) :
        (κ × ι) ⊕ κ ⊕ ι → ℝ), (p.1.2, fun k => (p.2 k).2.1)), fun k => (p.2 k).2.2))
      (glmSignalLaw ι μ d ⊗ₘ η) (glmJointLaw ν f μ φ c d σ) := by
  have hp (r : (ι → ℝ) × (ι → ℝ)) := isProbabilityMeasure_glmBlock hfm hf h1 φ c σ r.2
  have hs : SigmaFinite β[ι,ν] := inferInstance
  have hT := (measurePreserving_sumElim_blocks (ι := ι) (κ := κ) (ρ := gaussianReal 0 1)
    (ω := gaussianReal 0 1) (ν := ν) (μ := Measure.pi fun _ : ι => μ)).comp
      (Measure.measurePreserving_swap (μ := (Measure.pi fun _ : ι => gaussianReal 0 1).prod
        (Measure.pi fun _ : ι => μ)) (ν := Measure.pi fun _ : κ => β[ι,ν]))
  have hD : Measurable fun r : (ι → ℝ) × (ι → ℝ) =>
      ENNReal.ofReal (exp (∑ i, d * r.1 i * r.2 i - d ^ 2 * (∑ i, r.2 i ^ 2) / 2)) := by fun_prop
  rw [glmSignalLaw_def, compProd_pi_withDensity_eq (ρ := fun _ : κ => β[ι,ν]) hD
    (q := fun _ r => q[f,φ,c,σ,r.2]) (fun _ => measurable_blockDensity hfm φ c σ) hη,
    glmJointLaw_def]
  convert! hT.withDensity_comp
    (measurable_glmProductLikelihood_glmStatistic hfm φ c d σ).ennreal_ofReal.aemeasurable using 2
  ext p
  rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => hf _ _, ← ENNReal.ofReal_mul (exp_nonneg _)]
  simp only [Function.comp_apply, glmProductLikelihood_def, glmStatistic_apply, glmParam_def,
    Prod.fst_swap, Prod.snd_swap, Sum.elim_inl, Sum.elim_inr]
  rw [mul_comm]

variable {m M : Y → ℝ} {B : ℝ}

/-- An average of a function of the observed value under the law of one block is at most the
integral against the upper bound `M` of the density. -/
private theorem lintegral_glmBlock_le (hfm : Measurable (Function.uncurry f))
    (hfM : ∀ y s, f y s ≤ M y) (hM : Measurable M) {g : Y → ℝ≥0∞} (hg : Measurable g)
    (φ c σ : ℝ) (x : ι → ℝ) :
    ∫⁻ t, g t.2.2 ∂β[ι,ν].withDensity q[f,φ,c,σ,x] ≤ ∫⁻ y, ENNReal.ofReal (M y) * g y ∂ν := by
  have hm : Measurable fun t : ((ι → ℝ) × ℝ) × (ℝ × Y) => q[f,φ,c,σ,x] t :=
    (measurable_blockDensity hfm φ c σ).comp (measurable_prodMk_left (x := ((0 : ι → ℝ), x)))
  have hp : MeasurePreserving (fun t : ((ι → ℝ) × ℝ) × (ℝ × Y) => t.2.2) β[ι,ν] ν :=
    measurePreserving_snd.comp measurePreserving_snd
  have hg2 : Measurable fun t : ((ι → ℝ) × ℝ) × (ℝ × Y) => g t.2.2 := hg.comp measurable_snd.snd
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hg2,
    ← hp.lintegral_comp (f := fun y => ENNReal.ofReal (M y) * g y) (hM.ennreal_ofReal.mul hg)]
  exact lintegral_mono fun t => mul_le_mul_left (ENNReal.ofReal_le_ofReal (hfM _ _)) _

/-- **A function `g` of the observed value is square integrable under the law of one block** if
`M * g ^ 2` is integrable, where `M` is an upper bound of the density of the channel. The mean of
`g ^ 2` is at most `∫ M * g ^ 2`, for every signal. -/
theorem memLp_two_and_integral_sq_glmBlock_le (hfm : Measurable (Function.uncurry f))
    (hM0 : ∀ y, 0 ≤ M y) (hfM : ∀ y s, f y s ≤ M y) (hMm : Measurable M) {g : Y → ℝ}
    (hg : Measurable g) (hi : Integrable (fun y => M y * g y ^ 2) ν) (φ c σ : ℝ) (x : ι → ℝ) :
    MemLp (fun t : ((ι → ℝ) × ℝ) × (ℝ × Y) => g t.2.2) 2
      (β[ι,ν].withDensity q[f,φ,c,σ,x]) ∧
    ∫ t, g t.2.2 ^ 2 ∂β[ι,ν].withDensity q[f,φ,c,σ,x] ≤ ∫ y, M y * g y ^ 2 ∂ν := by
  have hle := lintegral_glmBlock_le (ν := ν) hfm hfM hMm (hg.pow_const 2).ennreal_ofReal φ c σ x
  simp only [← ENNReal.ofReal_mul (hM0 _)] at hle
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun y => mul_nonneg (hM0 y) (sq_nonneg _))] at hle
  have hQi : Integrable (fun t : ((ι → ℝ) × ℝ) × (ℝ × Y) => g t.2.2 ^ 2)
      (β[ι,ν].withDensity q[f,φ,c,σ,x]) :=
    (lintegral_ofReal_ne_top_iff_integrable
      ((hg.pow_const 2).comp measurable_snd.snd).aestronglyMeasurable
      (.of_forall fun _ => sq_nonneg _)).1 (hle.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨(memLp_two_iff_integrable_sq (hg.comp measurable_snd.snd).aestronglyMeasurable).2 hQi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hQi (.of_forall fun _ => sq_nonneg _)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun y =>
    mul_nonneg (hM0 y) (sq_nonneg _))).1 hle

/-- **The variance of the log-partition function over the observations, for a fixed signal `x` and a
fixed side channel `z`.** The density of the channel is between `m` and `M`. The log-partition
function is square integrable, and its variance is at most the number of observations times
`∫ (|log m| + |log M|) ^ 2 * M`. This bound does not depend on the signal. -/
theorem memLp_and_variance_log_glmPartition_signal_le (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (hfm : Measurable (Function.uncurry f)) (hmm : Measurable m) (hMm : Measurable M)
    (hm : ∀ y, 0 < m y) (hf : ∀ y s, f y s ∈ Icc (m y) (M y)) (h1 : ∀ s, ∫ y, f y s ∂ν = 1)
    (hi : Integrable (fun y => M y * (|log (m y)| + |log (M y)|) ^ 2) ν) (φ c d σ : ℝ)
    (x z : ι → ℝ) :
    MemLp (fun b : κ → ((ι → ℝ) × ℝ) × (ℝ × Y) =>
      log (glmPartition μ (glmProductLikelihood f fun k => (b k).2.2) (glmParam φ c d σ
        (Sum.elim (fun p : κ × ι => (b p.1).1.1 p.2) (Sum.elim (fun k => (b k).1.2) z))))) 2
      (Measure.pi fun _ => β[ι,ν].withDensity q[f,φ,c,σ,x]) ∧
    Var[fun b : κ → ((ι → ℝ) × ℝ) × (ℝ × Y) =>
      log (glmPartition μ (glmProductLikelihood f fun k => (b k).2.2) (glmParam φ c d σ
        (Sum.elim (fun p : κ × ι => (b p.1).1.1 p.2) (Sum.elim (fun k => (b k).1.2) z))));
      Measure.pi fun _ => β[ι,ν].withDensity q[f,φ,c,σ,x]] ≤
        Fintype.card κ * ∫ y, M y * (|log (m y)| + |log (M y)|) ^ 2 ∂ν := by
  have hM0 (y : Y) : 0 ≤ M y := (hm y).le.trans ((hf y 0).1.trans (hf y 0).2)
  have hp := isProbabilityMeasure_glmBlock hfm (fun y s => (hm y).le.trans (hf y s).1) h1 φ c σ x
  have hQ := memLp_two_and_integral_sq_glmBlock_le (ι := ι) hfm hM0 (fun y s => (hf y s).2) hMm
    (by fun_prop : Measurable fun y => |log (m y)| + |log (M y)|) hi φ c σ x
  refine ⟨memLp_two_log_glmPartition_blocks hB hfm hm hf (fun _ => hQ.1) φ c d σ z,
    (variance_log_glmPartition_blocks_le hB hfm hm hf (fun _ => hQ.1) φ c d σ z).trans ?_⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left hQ.2 (Nat.cast_nonneg _)

end ProbabilityTheory
