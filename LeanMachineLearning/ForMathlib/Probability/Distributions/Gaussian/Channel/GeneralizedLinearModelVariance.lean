/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelProduct
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRpow
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentEnergyIntegral

/-!
# The variance of the log-partition function of a generalized linear model

For a fixed signal and a fixed side channel, the log-partition function of the interpolating model
is a function of independent blocks. The block of one observation contains the row of the matrix,
the known and the hidden noise and the observed value. One block changes the log-partition function
by at most a function of the observed value, so the variance is at most the number of observations
times a constant.

## Main results

* `ProbabilityTheory.memLp_two_log_glmPartition_blocks` and
  `ProbabilityTheory.variance_log_glmPartition_blocks_le`: the log-partition function is square
  integrable under every product of laws of the blocks, and the bound of its variance.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Appendix E.1.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {κ ι Y : Type*} [Fintype κ] [Fintype ι] [MeasurableSpace Y] {f : Y → ℝ → ℝ} {m M : Y → ℝ}
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {B : ℝ}

local notation "𝒫" => Measure.prod (Measure.pi fun _ : ι => μ)
  (Measure.pi fun _ : κ => gaussianReal 0 1)

omit [MeasurableSpace Y] in
/-- The likelihood as the exponential of a sum over the blocks. -/
theorem glmProductLikelihood_blocks_eq (hf : ∀ y s, 0 < f y s) (φ c d σ : ℝ) (z : ι → ℝ)
    (b : κ → ((ι → ℝ) × ℝ) × (ℝ × Y)) (ξ : (ι → ℝ) × (κ → ℝ)) :
    glmProductLikelihood f (fun k => (b k).2.2) (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ
        (Sum.elim (fun p : κ × ι => (b p.1).1.1 p.2) (Sum.elim (fun k => (b k).1.2) z)))) =
      exp ((∑ i, d * z i * ξ.1 i - d ^ 2 * (∑ i, ξ.1 i ^ 2) / 2) +
        ∑ k, log (f (b k).2.2 (∑ i, φ * (b k).1.1 i * ξ.1 i + c * (b k).1.2 + σ * ξ.2 k))) := by
  rw [exp_add, exp_sum, mul_comm]
  simp only [glmProductLikelihood_def, glmStatistic_apply, exp_log (hf _ _),
    glmParam_def, Sum.elim_inl, Sum.elim_inr]

omit [MeasurableSpace Y] [IsProbabilityMeasure μ] in
/-- The partition function as the integral of the exponential of a sum over the blocks. -/
theorem glmPartition_blocks_eq (hf : ∀ y s, 0 < f y s) (φ c d σ : ℝ) (z : ι → ℝ)
    (b : κ → ((ι → ℝ) × ℝ) × (ℝ × Y)) :
    glmPartition μ (glmProductLikelihood f fun k => (b k).2.2) (glmParam φ c d σ
        (Sum.elim (fun p : κ × ι => (b p.1).1.1 p.2) (Sum.elim (fun k => (b k).1.2) z))) =
      ∫ ξ, exp ((∑ i, d * z i * ξ.1 i - d ^ 2 * (∑ i, ξ.1 i ^ 2) / 2) +
        ∑ k, log (f (b k).2.2 (∑ i, φ * (b k).1.1 i * ξ.1 i + c * (b k).1.2 + σ * ξ.2 k))) ∂𝒫 := by
  rw [glmPartition_def]
  exact integral_congr_ae (.of_forall (glmProductLikelihood_blocks_eq hf φ c d σ z b))

variable {Q : κ → Measure (((ι → ℝ) × ℝ) × (ℝ × Y))} [∀ k, IsProbabilityMeasure (Q k)]

section

variable (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hfm : Measurable (Function.uncurry f)) (hm : ∀ y, 0 < m y)
  (hf : ∀ y s, f y s ∈ Icc (m y) (M y))
  (hQ : ∀ k, MemLp (fun t => |log (m t.2.2)| + |log (M t.2.2)|) 2 (Q k)) (φ c d σ : ℝ) (z : ι → ℝ)

include hB hfm hm hf hQ

/-- The square integrability and the bound of the variance. -/
private theorem log_glmPartition_blocks_facts :
    MemLp (fun b : κ → ((ι → ℝ) × ℝ) × (ℝ × Y) =>
      log (glmPartition μ (glmProductLikelihood f fun k => (b k).2.2) (glmParam φ c d σ
        (Sum.elim (fun p : κ × ι => (b p.1).1.1 p.2) (Sum.elim (fun k => (b k).1.2) z))))) 2
      (Measure.pi Q) ∧
    Var[fun b : κ → ((ι → ℝ) × ℝ) × (ℝ × Y) =>
      log (glmPartition μ (glmProductLikelihood f fun k => (b k).2.2) (glmParam φ c d σ
        (Sum.elim (fun p : κ × ι => (b p.1).1.1 p.2) (Sum.elim (fun k => (b k).1.2) z))));
      Measure.pi Q] ≤ ∑ k, ∫ t, (|log (m t.2.2)| + |log (M t.2.2)|) ^ 2 ∂Q k := by
  obtain ⟨g, hgd⟩ : ∃ g : κ → (ι → ℝ) × (κ → ℝ) → ((ι → ℝ) × ℝ) × (ℝ × Y) → ℝ, ∀ k ξ t, g k ξ t =
      log (f t.2.2 (∑ i, φ * t.1.1 i * ξ.1 i + c * t.1.2 + σ * ξ.2 k)) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨h, hhd⟩ : ∃ h : (ι → ℝ) × (κ → ℝ) → ℝ, ∀ ξ, h ξ =
      ∑ i, d * z i * ξ.1 i - d ^ 2 * (∑ i, ξ.1 i ^ 2) / 2 := ⟨_, fun _ => rfl⟩
  have hg (k : κ) : Measurable (Function.uncurry (g k)) := by
    have h1 : Measurable fun p : ((ι → ℝ) × (κ → ℝ)) × (((ι → ℝ) × ℝ) × (ℝ × Y)) =>
        (p.2.2.2, ∑ i, φ * p.2.1.1 i * p.1.1 i + c * p.2.1.2 + σ * p.1.2 k) := by fun_prop
    simp only [Function.uncurry_def, hgd]
    exact (hfm.comp h1).log
  have hb (k : κ) (ξ : (ι → ℝ) × (κ → ℝ)) (t : ((ι → ℝ) × ℝ) × (ℝ × Y)) :
      |g k ξ t| ≤ |log (m t.2.2)| + |log (M t.2.2)| := by
    rw [hgd]
    exact abs_log_le_of_mem_Icc (hm _) (hf _ _)
  have hh : Measurable h := by
    rw [funext hhd]
    fun_prop
  have hi : Integrable (fun ξ => exp (h ξ)) 𝒫 := by
    have h1 := integrable_comp_glmStatistic (κ := κ) (h := fun u => exp u.2) hB (by fun_prop)
      zero_le_one zero_le_one (fun u => by simp)
      (glmParam φ c d σ (Sum.elim 0 (Sum.elim 0 z)))
    simpa only [glmStatistic_apply, glmParam_def, Sum.elim_inr, hhd] using h1
  simp only [glmPartition_blocks_eq (μ := μ) (fun y s => (hm y).trans_le (hf y s).1), ← hgd,
    ← hhd]
  exact ⟨memLp_two_log_integral_exp_add_sum hg hb hQ hh hi,
    variance_log_integral_exp_add_sum_le hg hb hQ hh hi⟩

/-- **The log-partition function is square integrable** under every product of laws of the blocks,
for a fixed side channel `z`, if the logarithms of the bounds `m` and `M` of the channel are square
integrable. -/
theorem memLp_two_log_glmPartition_blocks :
    MemLp (fun b : κ → ((ι → ℝ) × ℝ) × (ℝ × Y) =>
      log (glmPartition μ (glmProductLikelihood f fun k => (b k).2.2) (glmParam φ c d σ
        (Sum.elim (fun p : κ × ι => (b p.1).1.1 p.2) (Sum.elim (fun k => (b k).1.2) z))))) 2
      (Measure.pi Q) :=
  (log_glmPartition_blocks_facts hB hfm hm hf hQ φ c d σ z).1

/-- **The variance of the log-partition function for independent blocks.** The block `b k` contains
the row `k` of the matrix, the known noise, the hidden noise and the observation. The blocks are
independent with arbitrary laws `Q k`, and the side channel `z` is fixed. Then the variance is at
most the sum over the observations of `𝔼 (|log m| + |log M|) ^ 2`, where the density of the channel
is between `m` and `M`. -/
theorem variance_log_glmPartition_blocks_le :
    Var[fun b : κ → ((ι → ℝ) × ℝ) × (ℝ × Y) =>
      log (glmPartition μ (glmProductLikelihood f fun k => (b k).2.2) (glmParam φ c d σ
        (Sum.elim (fun p : κ × ι => (b p.1).1.1 p.2) (Sum.elim (fun k => (b k).1.2) z))));
      Measure.pi Q] ≤ ∑ k, ∫ t, (|log (m t.2.2)| + |log (M t.2.2)|) ^ 2 ∂Q k :=
  (log_glmPartition_blocks_facts hB hfm hm hf hQ φ c d σ z).2

end

end ProbabilityTheory
