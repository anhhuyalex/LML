/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherGaussian

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.PiProdMarginal
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Probability.Distributions.Gaussian.Cdf
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Statistics.Learning.Risk.Basic
import LeanMachineLearning.ForMathlib.Probability.Moments.SymmetricSublinear

/-!
# Rademacher and symmetric multipliers give empirical processes the same rate

Let `z i` be independent with a common law `μ` and let `f t`, `t : T`, be a class of functions. If
the Rademacher averages `𝔼 ⨆ t, ∑ i < k, σ i f t (z i)` are at most `φ k` for every sample size `k`,
with `φ` concave, then the averages with independent symmetric multipliers `g i` in place of the
signs are at most `∫₀^∞ φ (n ℙ(|g| ≥ x)) dx`. For `φ k = c k ^ α` and Gaussian multipliers both
rates are of the order `n ^ α`.

## Main results

* `ProbabilityTheory.integral_iSup_sum_mul_le_integral_concaveOn`: the comparison for a general
  concave rate `φ`.
* `ProbabilityTheory.integral_iSup_sum_mul_le_mul_rpow`: power rates `c k ^ α`, with the constant
  `∫₀^∞ ℙ(|g| ≥ x) ^ α dx`, which is finite for Gaussian multipliers
  (`ProbabilityTheory.integrableOn_measureReal_abs_ge_gaussianReal_rpow`).

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.1(e), (f).
-/

public section

open MeasureTheory Set TauCeti

namespace ProbabilityTheory

variable {T Z ι : Type*} [Countable T] [MeasurableSpace Z] {f : T → Z → ℝ} {B : Z → ℝ}
  {μ : Measure Z} [IsProbabilityMeasure μ] [Fintype ι]

omit [Countable T] in
/-- Almost surely the envelope bounds the class at every sample. -/
private lemma ae_forall_sample (hf : ∀ᵐ x ∂μ, ∀ t, |f t x| ≤ B x) :
    ∀ᵐ z ∂Measure.pi fun _ : ι => μ, ∀ i t, |f t (z i)| ≤ B (z i) :=
  Filter.eventually_all.2 fun i =>
    (Measure.tendsto_eval_ae_ae (μ := fun _ : ι => μ) (i := i)).eventually hf

/-- The supremum of the sums with fixed coefficients `u i` is integrable in the sample. -/
private lemma integrable_iSup_sum_sample (hfm : ∀ t, Measurable (f t)) (hB : Integrable B μ)
    (hf : ∀ᵐ x ∂μ, ∀ t, |f t x| ≤ B x) (u : ι → ℝ) :
    Integrable (fun z : ι → Z => ⨆ t, ∑ i, u i * f t (z i)) (Measure.pi fun _ => μ) := by
  refine integrable_iSup_sum_mul (a := fun t i (z : ι → Z) => f t (z i)) (g := fun i _ => u i)
    (B := fun i z => B (z i)) (fun t i => (hfm t).comp (measurable_pi_apply i))
    ((ae_forall_sample hf).mono fun _ hz t i => hz i t) (fun _ => measurable_const)
    fun i => (integrable_comp_eval (μ := fun _ : ι => μ) (i := i) hB).const_mul _

/-- The mean of the supremum of the sums is subadditive in the coefficients. -/
private lemma integral_iSup_sum_add_le (hfm : ∀ t, Measurable (f t)) (hB : Integrable B μ)
    (hf : ∀ᵐ x ∂μ, ∀ t, |f t x| ≤ B x) (u v : ι → ℝ) :
    ∫ z, ⨆ t, ∑ i, (u + v) i * f t (z i) ∂(Measure.pi fun _ => μ) ≤
      (∫ z, ⨆ t, ∑ i, u i * f t (z i) ∂(Measure.pi fun _ => μ)) +
        ∫ z, ⨆ t, ∑ i, v i * f t (z i) ∂(Measure.pi fun _ => μ) := by
  have hi := integrable_iSup_sum_sample (ι := ι) hfm hB hf
  rw [← integral_add (hi u) (hi v)]
  refine integral_mono_ae (hi (u + v)) ((hi u).add (hi v)) ?_
  filter_upwards [ae_forall_sample hf] with z hz
  refine iSup_sum_add_mul_le (a := fun t i => f t (z i)) (C := ∑ i, |B (z i)|) (fun t i => ?_) u v
  exact ((hz i t).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun j => |B (z j)|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))

/-- The Rademacher average over the indices in `s` is the Rademacher average for `|s|` samples. -/
private lemma average_labelSign_ite_mem_eq [DecidableEq ι] (hfm : ∀ t, Measurable (f t))
    (hB : Integrable B μ) (hf : ∀ᵐ x ∂μ, ∀ t, |f t x| ≤ B x) (s : Finset ι) :
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, ∫ z, ⨆ t, ∑ i,
        (if i ∈ s then labelSign (σ i) else 0) * f t (z i) ∂(Measure.pi fun _ => μ) =
      ((2 : ℝ) ^ s.card)⁻¹ * ∑ σ : Fin s.card → Bool,
        ∫ z, ⨆ t, ∑ i, labelSign (σ i) * f t (z i) ∂(Measure.pi fun _ => μ) := by
  let e : Fin s.card → ι := fun k => s.equivFin.symm k
  have he : Function.Injective e := Subtype.val_injective.comp s.equivFin.symm.injective
  let G (τ : Fin s.card → Bool) : ℝ :=
    ∫ z, ⨆ t, ∑ i, labelSign (τ i) * f t (z i) ∂(Measure.pi fun _ => μ)
  have hsum (σ : ι → Bool) (z : ι → Z) (t : T) :
      ∑ i, (if i ∈ s then labelSign (σ i) else 0) * f t (z i) =
        ∑ k, labelSign (σ (e k)) * f t (z (e k)) := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [← Finset.sum_coe_sort s, ← s.equivFin.symm.sum_comp]
  have hG (σ : ι → Bool) : ∫ z, ⨆ t, ∑ i,
      (if i ∈ s then labelSign (σ i) else 0) * f t (z i) ∂(Measure.pi fun _ => μ) = G (σ ∘ e) := by
    simp only [hsum]
    exact integral_pi_comp_injective μ he
      (fun w : Fin s.card → Z => ⨆ t, ∑ k, labelSign (σ (e k)) * f t (w k))
      (integrable_iSup_sum_sample hfm hB hf _).aestronglyMeasurable
  have h := Fintype.sum_pi_prod_mul_comp_injective (fun (_ : ι) (_ : Bool) => (2 : ℝ)⁻¹)
    (fun _ => by simp) he G
  simp only [hG]
  simpa [Finset.mul_sum] using h

/-- **Rademacher and symmetric multipliers give the same rate** (van Handel, Problem 7.1(f)): let
the `z i` be independent with law `μ`, and let the class `f t` be countable with an integrable
envelope. If the Rademacher averages of the class for `k` samples are at most `φ k` for every `k`,
with `φ` concave on `[0, ∞)`, then the average for `n` samples and independent symmetric integrable
multipliers with law `ν` is at most `∫₀^∞ φ (n ν(|y| ≥ x)) dx`. -/
theorem integral_iSup_sum_mul_le_integral_concaveOn (hfm : ∀ t, Measurable (f t))
    (hB : Integrable B μ) (hf : ∀ᵐ x ∂μ, ∀ t, |f t x| ≤ B x) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] [ν.IsNegInvariant] (hν : Integrable (fun x => x) ν) {φ : ℝ → ℝ}
    (hφ : ConcaveOn ℝ (Ici 0) φ)
    (hfφ : ∀ k : ℕ, ((2 : ℝ) ^ k)⁻¹ * ∑ σ : Fin k → Bool,
      ∫ z, ⨆ t, ∑ i, labelSign (σ i) * f t (z i) ∂(Measure.pi fun _ => μ) ≤ φ k)
    (hint : IntegrableOn (fun x => φ (Fintype.card ι * ν.real {y | x ≤ |y|})) (Ioi 0)) :
    ∫ g : ι → ℝ, ∫ z, ⨆ t, ∑ i, g i * f t (z i) ∂(Measure.pi fun _ => μ)
        ∂(Measure.pi fun _ => ν) ≤
      ∫ x in Ioi (0 : ℝ), φ (Fintype.card ι * ν.real {y | x ≤ |y|}) := by
  classical
  have hsum (x : ℝ) : ∑ _i : ι, ν.real {y | x ≤ |y|} = Fintype.card ι * ν.real {y | x ≤ |y|} := by
    simp
  have h := integral_pi_le_integral_concaveOn (ν := fun _ : ι => ν)
    (F := fun u => ∫ z, ⨆ t, ∑ i, u i * f t (z i) ∂(Measure.pi fun _ => μ))
    (fun c hc u => ?_) (integral_iSup_sum_add_le hfm hB hf) (fun _ => hν) hφ (fun s => ?_) ?_
  · simpa only [hsum] using h
  · simp only [fun z : ι → Z => iSup_sum_smul_mul (fun t i => f t (z i)) hc u]
    exact integral_const_mul _ _
  · exact (average_labelSign_ite_mem_eq hfm hB hf s).trans_le (hfφ s.card)
  · simpa only [hsum] using hint

/-- **Power rates**: if the Rademacher averages for `k` samples are at most `c k ^ α` with
`0 ≤ α ≤ 1`, the averages for `n` samples and symmetric multipliers with law `ν` are at most
`c n ^ α` times the constant `∫₀^∞ ν(|y| ≥ x) ^ α dx`. -/
theorem integral_iSup_sum_mul_le_mul_rpow (hfm : ∀ t, Measurable (f t)) (hB : Integrable B μ)
    (hf : ∀ᵐ x ∂μ, ∀ t, |f t x| ≤ B x) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [ν.IsNegInvariant] (hν : Integrable (fun x => x) ν) {c α : ℝ} (hc : 0 ≤ c) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hfφ : ∀ k : ℕ, ((2 : ℝ) ^ k)⁻¹ * ∑ σ : Fin k → Bool,
      ∫ z, ⨆ t, ∑ i, labelSign (σ i) * f t (z i) ∂(Measure.pi fun _ => μ) ≤ c * (k : ℝ) ^ α)
    (hint : IntegrableOn (fun x => ν.real {y | x ≤ |y|} ^ α) (Ioi 0)) :
    ∫ g : ι → ℝ, ∫ z, ⨆ t, ∑ i, g i * f t (z i) ∂(Measure.pi fun _ => μ)
        ∂(Measure.pi fun _ => ν) ≤
      c * (Fintype.card ι : ℝ) ^ α * ∫ x in Ioi (0 : ℝ), ν.real {y | x ≤ |y|} ^ α := by
  have hmul (x : ℝ) : c * (Fintype.card ι * ν.real {y | x ≤ |y|}) ^ α =
      c * (Fintype.card ι : ℝ) ^ α * ν.real {y | x ≤ |y|} ^ α := by
    rw [Real.mul_rpow (Nat.cast_nonneg _) measureReal_nonneg, mul_assoc]
  have h := integral_iSup_sum_mul_le_integral_concaveOn (ι := ι) hfm hB hf hν
    (φ := fun x => c * x ^ α) ((Real.concaveOn_rpow hα0 hα1).smul hc) hfφ
    (by simp only [hmul]; exact hint.const_mul (c * (Fintype.card ι : ℝ) ^ α))
  simpa only [hmul, integral_const_mul] using h

/-- For `α > 0`, the powers `ℙ(|g| ≥ x) ^ α` of the tail of a standard Gaussian are integrable, so
`integral_iSup_sum_mul_le_mul_rpow` applies to Gaussian multipliers. -/
theorem integrableOn_measureReal_abs_ge_gaussianReal_rpow {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun x => (gaussianReal 0 1).real {y | x ≤ |y|} ^ α) (Ioi 0) := by
  have hanti : Antitone fun x => (gaussianReal 0 1).real {y | x ≤ |y|} ^ α := fun x y hxy =>
    Real.rpow_le_rpow measureReal_nonneg (measureReal_mono fun _ h => hxy.trans h) hα.le
  refine Integrable.mono' (g := fun x => Real.exp (-(α / 2) * x ^ 2))
    (integrable_exp_neg_mul_sq (by positivity)).integrableOn
    hanti.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have h : (gaussianReal 0 1).real {y | x ≤ |y|} ≤ Real.exp (-x ^ 2 / 2) := by
    simpa using TauCeti.Probability.measureReal_gaussianReal_abs_sub_ge_le 0 1 (le_of_lt hx)
  rw [Real.norm_of_nonneg (by positivity)]
  refine (Real.rpow_le_rpow measureReal_nonneg h hα.le).trans_eq ?_
  rw [← Real.exp_mul]
  ring_nf

end ProbabilityTheory
