/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiWithDensity
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Log-likelihood ratios for restricted, product and counting measures

* `MeasureTheory.llr_restrict_right`: restricting the reference measure to a set carrying `μ`
  does not change `llr`;
* `MeasureTheory.Measure.rnDeriv_pi`, `MeasureTheory.llr_pi`, `MeasureTheory.integral_llr_pi`:
  densities, log-likelihood ratios and their means factorize over finite products;
* `MeasureTheory.llr_count`, `MeasureTheory.integral_llr_count`: against counting measure the
  density is the point mass, so the mean log-likelihood ratio is minus the Shannon entropy;
* `MeasureTheory.integral_llr_bernoulliMeasure_count`,
  `MeasureTheory.sum_negMulLog_real_bernoulliMeasure`: the entropy of a two-point law is the
  binary entropy.
-/

@[expose] public section

open ProbabilityTheory Real
open scoped ENNReal unitInterval

namespace MeasureTheory

section Restrict

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

/-- Restricting the reference measure to a set that carries `μ` does not change the
log-likelihood ratio. -/
theorem llr_restrict_right [SigmaFinite ν] [μ.HaveLebesgueDecomposition ν] {s : Set α}
    (hs : MeasurableSet s) (h : μ ≪ ν.restrict s) : llr μ (ν.restrict s) =ᵐ[μ] llr μ ν := by
  have hμs : μ.restrict s = μ :=
    Measure.restrict_eq_self_of_ae_mem (h.ae_le (ae_restrict_mem hs))
  have h1 := Measure.rnDeriv_restrict_restrict μ ν hs
  rw [hμs] at h1
  filter_upwards [h.ae_le h1] with x hx
  rw [llr, llr, hx]

end Restrict

section Pi

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {μ ν : ∀ i, Measure (α i)}

/-- A finite product of absolutely continuous measures has as density the product of the
coordinate densities. -/
theorem Measure.pi_eq_withDensity_prod_rnDeriv [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (h : ∀ i, μ i ≪ ν i) :
    Measure.pi μ = (Measure.pi ν).withDensity fun x => ∏ i, (μ i).rnDeriv (ν i) (x i) := by
  have hμ (i) : (ν i).withDensity ((μ i).rnDeriv (ν i)) = μ i :=
    Measure.withDensity_rnDeriv_eq _ _ (h i)
  have hσ (i) : SigmaFinite ((ν i).withDensity ((μ i).rnDeriv (ν i))) := by
    rw [hμ i]
    infer_instance
  have hpi := Measure.pi_withDensity_of_aemeasurable ν (f := fun i => (μ i).rnDeriv (ν i))
    fun i => (Measure.measurable_rnDeriv _ _).aemeasurable
  simpa only [hμ] using hpi

/-- Absolute continuity is stable under finite products. -/
theorem Measure.AbsolutelyContinuous.pi [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (h : ∀ i, μ i ≪ ν i) : Measure.pi μ ≪ Measure.pi ν := by
  rw [Measure.pi_eq_withDensity_prod_rnDeriv h]
  exact withDensity_absolutelyContinuous _ _

/-- The Radon-Nikodym derivative of a finite product is the product of the derivatives. -/
theorem Measure.rnDeriv_pi [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (h : ∀ i, μ i ≪ ν i) :
    (Measure.pi μ).rnDeriv (Measure.pi ν) =ᵐ[Measure.pi ν]
      fun x => ∏ i, (μ i).rnDeriv (ν i) (x i) := by
  rw [Measure.pi_eq_withDensity_prod_rnDeriv h]
  exact Measure.rnDeriv_withDensity _ (by fun_prop)

/-- The log-likelihood ratio of a finite product is the sum of the coordinate log-likelihood
ratios. -/
theorem llr_pi [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] (h : ∀ i, μ i ≪ ν i) :
    llr (Measure.pi μ) (Measure.pi ν) =ᵐ[Measure.pi μ] fun x => ∑ i, llr (μ i) (ν i) (x i) := by
  have hpos : ∀ᵐ x ∂Measure.pi μ, ∀ i,
      0 < (μ i).rnDeriv (ν i) (x i) ∧ (μ i).rnDeriv (ν i) (x i) < ∞ :=
    Filter.eventually_all.2 fun i => Measure.tendsto_eval_ae_ae.eventually
      ((Measure.rnDeriv_pos (h i)).and ((h i).ae_le (Measure.rnDeriv_lt_top (μ i) (ν i))))
  filter_upwards [(Measure.AbsolutelyContinuous.pi h).ae_le (Measure.rnDeriv_pi h), hpos]
    with x hx hp
  simp only [llr, hx, ENNReal.toReal_prod]
  exact Real.log_prod fun i _ => (ENNReal.toReal_pos (hp i).1.ne' (hp i).2.ne).ne'

variable [∀ i, IsProbabilityMeasure (μ i)] [∀ i, SigmaFinite (ν i)]

/-- Integrable coordinate log-likelihood ratios give an integrable one for the product. -/
theorem integrable_llr_pi (h : ∀ i, μ i ≪ ν i)
    (hi : ∀ i, Integrable (llr (μ i) (ν i)) (μ i)) :
    Integrable (llr (Measure.pi μ) (Measure.pi ν)) (Measure.pi μ) :=
  (integrable_finsetSum _ fun i _ =>
    (measurePreserving_eval μ i).integrable_comp_of_integrable (hi i)).congr (llr_pi h).symm

/-- The mean log-likelihood ratio of a finite product of probability measures is the sum of the
coordinate means. -/
theorem integral_llr_pi (h : ∀ i, μ i ≪ ν i) (hi : ∀ i, Integrable (llr (μ i) (ν i)) (μ i)) :
    ∫ x, llr (Measure.pi μ) (Measure.pi ν) x ∂Measure.pi μ =
      ∑ i, ∫ y, llr (μ i) (ν i) y ∂μ i := by
  have hc (i) : Integrable (fun x : ∀ j, α j => llr (μ i) (ν i) (x i)) (Measure.pi μ) :=
    (measurePreserving_eval μ i).integrable_comp_of_integrable (hi i)
  rw [integral_congr_ae (llr_pi h), integral_finsetSum _ fun i _ => hc i]
  exact Finset.sum_congr rfl fun i _ => integral_comp_eval (hi i).aestronglyMeasurable

end Pi

section Count

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

omit [MeasurableSingletonClass α] in
/-- Every measure is absolutely continuous with respect to counting measure. -/
theorem absolutelyContinuous_count (μ : Measure α) : μ ≪ Measure.count :=
  .mk fun s _ hs => by rw [Measure.count_eq_zero_iff.1 hs, measure_empty]

/-- Against counting measure, the log-likelihood ratio is the logarithm of the point mass. -/
theorem llr_count [Countable α] (μ : Measure α) [IsFiniteMeasure μ] :
    llr μ Measure.count =ᵐ[μ] fun a => log (μ.real {a}) := by
  have hμ : Measure.count.withDensity (fun a => μ {a}) = μ :=
    Measure.ext_of_singleton fun a => by
      rw [withDensity_apply _ (measurableSet_singleton a), lintegral_singleton,
        Measure.count_singleton, mul_one]
  have h := Measure.rnDeriv_withDensity (Measure.count : Measure α)
    (measurable_of_countable fun a => μ {a})
  rw [hμ] at h
  filter_upwards [(absolutelyContinuous_count μ).ae_le h] with a ha
  rw [llr, ha, measureReal_def]

/-- Against counting measure on a finite type, the mean log-likelihood ratio is minus the Shannon
entropy `∑ a, negMulLog (μ {a})`. -/
theorem integral_llr_count [Fintype α] (μ : Measure α) [IsFiniteMeasure μ] :
    ∫ a, llr μ Measure.count a ∂μ = -∑ a, negMulLog (μ.real {a}) := by
  rw [integral_congr_ae (llr_count μ), integral_fintype .of_finite]
  simp [negMulLog, Finset.sum_neg_distrib]

/-- The mean log-likelihood ratio of a two-point law against counting measure is minus the binary
entropy. -/
theorem integral_llr_bernoulliMeasure_count [Countable α] {x y : α} (hxy : x ≠ y) (p : I) :
    ∫ a, llr Ber(x, y, p) Measure.count a ∂Ber(x, y, p) = -binEntropy p := by
  have hx : Ber(x, y, p).real {x} = p :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton x) rfl hxy.symm
  have hy : Ber(x, y, p).real {y} = 1 - p := by
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton y) hxy rfl]
  rw [integral_congr_ae (llr_count _), integral_bernoulliMeasure, hx, hy,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [negMulLog, smul_eq_mul]
  ring

/-- The Shannon entropy of a two-point law on a finite type is the binary entropy. -/
theorem sum_negMulLog_real_bernoulliMeasure [Fintype α] {x y : α} (hxy : x ≠ y) (p : I) :
    ∑ a, negMulLog (Ber(x, y, p).real {a}) = binEntropy p := by
  have h := integral_llr_count Ber(x, y, p)
  rw [integral_llr_bernoulliMeasure_count hxy] at h
  exact (neg_inj.1 h).symm

end Count

end MeasureTheory
