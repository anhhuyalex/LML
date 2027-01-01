/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.OutputChannel
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.RegularOutputChannel
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelEndValues
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.RegularOutputChannelFreeEntropy
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.DisjointUnion

/-!
# Mixtures of two output channels

Two output channels with densities `f` and `g` on spaces `Y` and `Y'` give a channel on `Y ⊕ Y'`: an
observation is made with the first channel with probability `a` and with the second channel with
probability `b = 1 - a`, and it is known which one was used. This file shows that the mixture of two
regular channels is regular. Its free entropy is the mean of the two free entropies plus
`a log a + b log b`.

So a theorem for generalized linear models with one regular channel also applies to a model in which
some observations are of a second kind. An example is a small fraction of test observations with a
small signal-to-noise ratio, as in the computation of the optimal generalization error.

## Main results

* `ProbabilityTheory.IsRegularOutputChannel.sumElim`: the mixture is regular.
* `ProbabilityTheory.IsRegularOutputChannel.outputFreeEntropy_sumElim`: its free entropy.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Section 5.1. There the number of observations of the second kind is not random, and the
  interpolation is done again for two kinds of observations.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory.IsRegularOutputChannel

variable {Y Y' : Type*} [MeasurableSpace Y] [MeasurableSpace Y'] {ν : Measure Y} {ν' : Measure Y'}
  {f : Y → ℝ → ℝ} {g : Y' → ℝ → ℝ} {C m M : Y → ℝ} {C' m' M' : Y' → ℝ} {a b : ℝ}

/-- The integrability condition of a regular channel for a multiple of the density. -/
private theorem integrable_bound_const_mul (hf : IsRegularOutputChannel ν f C m M) (ha : 0 < a) :
    Integrable (fun y => (1 + C y) ^ 4 * (a * M y * (1 + |log (a * m y)| + |log (a * M y)|) ^ 2))
      ν := by
  have h1 := hf.measurable_derivBound
  have h2 := hf.measurable_lower
  have h3 := hf.measurable_upper
  refine (hf.integrable_bound.const_mul (a * (1 + 2 * |log a|) ^ 2)).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have hM := hf.upper_pos y
  have hC := hf.derivBound_nonneg y
  have h : 1 + |log (a * m y)| + |log (a * M y)| ≤
      (1 + 2 * |log a|) * (1 + |log (m y)| + |log (M y)|) := by
    rw [log_mul ha.ne' (hf.lower_pos y).ne', log_mul ha.ne' hM.ne']
    have h0 := mul_nonneg (abs_nonneg (log a)) (add_nonneg (abs_nonneg (log (m y)))
      (abs_nonneg (log (M y))))
    linarith only [h0, abs_add_le (log a) (log (m y)), abs_add_le (log a) (log (M y))]
  rw [norm_of_nonneg (by positivity)]
  calc (1 + C y) ^ 4 * (a * M y * (1 + |log (a * m y)| + |log (a * M y)|) ^ 2)
      ≤ (1 + C y) ^ 4 * (a * M y * ((1 + 2 * |log a|) * (1 + |log (m y)| + |log (M y)|)) ^ 2) := by
        gcongr
    _ = _ := by ring

/-- **A mixture of two regular output channels is regular.** The observation is made with the first
channel with probability `a` and with the second one with probability `b`. -/
theorem sumElim (hf : IsRegularOutputChannel ν f C m M) (hg : IsRegularOutputChannel ν' g C' m' M')
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    IsRegularOutputChannel (ν.map Sum.inl + ν'.map Sum.inr)
      (Sum.elim (fun y s => a * f y s) fun y s => b * g y s) (Sum.elim C C')
      (Sum.elim (fun y => a * m y) fun y => b * m' y)
      (Sum.elim (fun y => a * M y) fun y => b * M' y) where
  measurable_density := by
    have h : Measurable
        (Sum.elim (fun p : Y × ℝ => a * f p.1 p.2) fun p : Y' × ℝ => b * g p.1 p.2) :=
      (hf.measurable_density.const_mul a).sumElim (hg.measurable_density.const_mul b)
    convert h.comp (MeasurableEquiv.sumProdDistrib Y Y' ℝ).measurable using 1
    ext ⟨y | y, s⟩ <;> rfl
  measurable_derivBound := hf.measurable_derivBound.sumElim hg.measurable_derivBound
  measurable_lower := (hf.measurable_lower.const_mul a).sumElim (hg.measurable_lower.const_mul b)
  measurable_upper := (hf.measurable_upper.const_mul a).sumElim (hg.measurable_upper.const_mul b)
  hasLogBoundedDerivs := by
    rintro (y | y)
    exacts [(hf.hasLogBoundedDerivs y).const_mul ha, (hg.hasLogBoundedDerivs y).const_mul hb]
  lower_pos := by
    rintro (y | y)
    exacts [mul_pos ha (hf.lower_pos y), mul_pos hb (hg.lower_pos y)]
  mem_Icc := by
    rintro (y | y) s
    · exact ⟨mul_le_mul_of_nonneg_left (hf.mem_Icc y s).1 ha.le,
        mul_le_mul_of_nonneg_left (hf.mem_Icc y s).2 ha.le⟩
    · exact ⟨mul_le_mul_of_nonneg_left (hg.mem_Icc y s).1 hb.le,
        mul_le_mul_of_nonneg_left (hg.mem_Icc y s).2 hb.le⟩
  integral_eq_one s := by
    have h₁ : Integrable (fun y => f y s) ν :=
      .of_integral_ne_zero ((hf.integral_eq_one s).trans_ne one_ne_zero)
    have h₂ : Integrable (fun y => g y s) ν' :=
      .of_integral_ne_zero ((hg.integral_eq_one s).trans_ne one_ne_zero)
    rw [integral_map_inl_add_map_inr (h₁.const_mul a) (h₂.const_mul b)]
    simp only [Sum.elim_inl, Sum.elim_inr, integral_const_mul, hf.integral_eq_one,
      hg.integral_eq_one, mul_one, hab]
  integrable_bound := integrable_map_inl_add_map_inr_iff.2
    ⟨hf.integrable_bound_const_mul ha, hg.integrable_bound_const_mul hb⟩

/-- The mean density of a regular channel with a random input has total mass one. -/
private theorem integrable_and_integral_splitIntegral_id [SFinite ν]
    (hf : IsRegularOutputChannel ν f C m M) (κ ρ : Measure ℝ) [IsProbabilityMeasure κ]
    [IsProbabilityMeasure ρ] :
    Integrable (fun y => splitIntegral id (f y) κ ρ) ν ∧
      ∫ y, splitIntegral id (f y) κ ρ ∂ν = 1 := by
  have hm : Measurable fun z : Y × ℝ × ℝ => f z.1 (z.2.1 + z.2.2) :=
    hf.measurable_density.comp (f := fun z : Y × ℝ × ℝ => (z.1, z.2.1 + z.2.2)) (by fun_prop)
  have hi : Integrable (fun z : Y × ℝ × ℝ => f z.1 (z.2.1 + z.2.2)) (ν.prod (κ.prod ρ)) :=
    (hf.integrable_upper.comp_fst _).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [norm_of_nonneg ((hf.lower_pos _).le.trans (hf.mem_Icc _ _).1)]
      exact (hf.mem_Icc _ _).2)
  have h (y : Y) : ∫ p, f y (p.1 + p.2) ∂κ.prod ρ = splitIntegral id (f y) κ ρ := by
    have hy : Measurable fun p : ℝ × ℝ => f y (p.1 + p.2) := hm.comp measurable_prodMk_left
    rw [splitIntegral_def, integral_prod _ (.of_mem_Icc _ _ hy.aemeasurable
      (ae_of_all _ fun p => hf.mem_Icc y _))]
    rfl
  refine ⟨hi.integral_prod_left.congr (ae_of_all _ h), ?_⟩
  calc ∫ y, splitIntegral id (f y) κ ρ ∂ν = ∫ y, ∫ p, f y (p.1 + p.2) ∂κ.prod ρ ∂ν := by
        simp only [h]
    _ = ∫ p, ∫ y, f y (p.1 + p.2) ∂ν ∂κ.prod ρ := integral_integral_swap hi
    _ = 1 := by simp [hf.integral_eq_one]

/-- The entropy integral of a multiple of a density. -/
private theorem splitIntegral_mul_log_const_mul (hf : IsRegularOutputChannel ν f C m M)
    (ha : 0 < a) (y : Y) (κ ρ : Measure ℝ) [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ] :
    splitIntegral (fun x => x * log x) (fun s => a * f y s) κ ρ =
      a * splitIntegral (fun x => x * log x) (f y) κ ρ +
        a * log a * splitIntegral id (f y) κ ρ := by
  have hm : Measurable fun p : ℝ × ℝ => f y (p.1 + p.2) :=
    (hf.measurable_apply y).comp (by fun_prop)
  have hu : Measurable fun v => ∫ w, f y (v + w) ∂ρ :=
    (StronglyMeasurable.integral_prod_right' (ν := ρ) hm.stronglyMeasurable).measurable
  have hmem (v : ℝ) : ∫ w, f y (v + w) ∂ρ ∈ Icc (m y) (M y) :=
    (convex_Icc _ _).integral_mem isClosed_Icc (ae_of_all _ fun w => hf.mem_Icc y _)
      (.of_mem_Icc _ _ (hm.comp measurable_prodMk_left).aemeasurable
        (ae_of_all _ fun w => hf.mem_Icc y _))
  simp only [splitIntegral_def, id, integral_const_mul]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((integrable_mul_log_of_mem_Icc hu hu (hf.lower_pos y) hmem hmem).const_mul a)
    ((Integrable.of_mem_Icc _ _ hu.aemeasurable (ae_of_all _ hmem)).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  beta_reduce
  rw [log_mul ha.ne' ((hf.lower_pos y).trans_le (hmem v).1).ne']
  ring

/-- **The free entropy of a mixture of two output channels** is the mean of the two free entropies
plus `a log a + b log b`. The last two terms do not depend on the input. -/
theorem outputFreeEntropy_sumElim [SigmaFinite ν] [SigmaFinite ν']
    (hf : IsRegularOutputChannel ν f C m M) (hg : IsRegularOutputChannel ν' g C' m' M')
    (ha : 0 < a) (hb : 0 < b) {c q : ℝ} (hq : q ∈ Icc 0 c) :
    outputFreeEntropy (ν.map Sum.inl + ν'.map Sum.inr)
        (Sum.elim (fun y s => a * f y s) fun y s => b * g y s) c q =
      a * outputFreeEntropy ν f c q + b * outputFreeEntropy ν' g c q +
        (a * log a + b * log b) := by
  obtain ⟨hf1, hf2⟩ := hf.integrable_and_integral_splitIntegral_id
    (gaussianReal 0 q.toNNReal) (gaussianReal 0 (c - q).toNNReal)
  obtain ⟨hg1, hg2⟩ := hg.integrable_and_integral_splitIntegral_id
    (gaussianReal 0 q.toNNReal) (gaussianReal 0 (c - q).toNNReal)
  have hfi := ((hf.integrable_splitIntegral hq).const_mul a).fun_add (hf1.const_mul (a * log a))
  have hgi := ((hg.integrable_splitIntegral hq).const_mul b).fun_add (hg1.const_mul (b * log b))
  simp only [outputFreeEntropy_def]
  rw [integral_map_inl_add_map_inr]
  · simp only [Sum.elim_inl, Sum.elim_inr, hf.splitIntegral_mul_log_const_mul ha,
      hg.splitIntegral_mul_log_const_mul hb]
    rw [integral_add ((hf.integrable_splitIntegral hq).const_mul a) (hf1.const_mul (a * log a)),
      integral_add ((hg.integrable_splitIntegral hq).const_mul b) (hg1.const_mul (b * log b))]
    simp only [integral_const_mul, hf2, hg2]
    ring
  · simpa only [Sum.elim_inl, hf.splitIntegral_mul_log_const_mul ha] using hfi
  · simpa only [Sum.elim_inr, hg.splitIntegral_mul_log_const_mul hb] using hgi

end ProbabilityTheory.IsRegularOutputChannel
