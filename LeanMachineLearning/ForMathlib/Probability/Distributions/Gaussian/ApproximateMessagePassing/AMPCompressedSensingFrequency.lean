/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensingSoftThreshold
import LeanMachineLearning.ForMathlib.Analysis.Convex.Subgradient.SoftThreshold
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Empirical
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Portmanteau
import LeanMachineLearning.ForMathlib.Probability.ExponentiallyLikely
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensingConvergence
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensingLipschitz
public import TauCeti.Analysis.SpecialFunctions.SoftThreshold

/-!
# Empirical frequencies in compressed sensing state evolution

State evolution for the effective observation and the signal gives the limit of the
frequency of any measurable set of pairs whose frontier has zero mass under the limit law.
In particular, when the Gaussian noise level is positive, the frequency of observations
above any absolute threshold converges. For soft thresholding, this gives the frequency of
nearly saturated coordinates of the lasso subgradient.

## References

* M. Bayati and A. Montanari, *The LASSO risk for Gaussian matrices*, IEEE Trans. Inform.
  Theory 58 (2012), Lemma 3.2 and Theorem 4.1.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology Matrix
open scoped NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

variable {μx μw : Measure ℝ} [IsProbabilityMeasure μx] [IsProbabilityMeasure μw] {α R : ℝ}
  {η η' : ℕ → ℝ → ℝ} {S : ℕ → Set ℝ} {g g' : ℕ → ℕ → ℝ → ℝ} {L J K : ℝ≥0} {M : ℕ → ℝ≥0}
  {e ρ : ℕ → ℝ}

/-- State evolution for empirical frequencies of continuity sets of the joint law of the
effective observation and signal. This extends state evolution to discontinuous indicators. -/
theorem tendsto_measureReal_csAmp_frequency_of_approximation (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R)
    (h : IsAmpApproximation η η' S g g' L J K M e ρ) (t : ℕ)
    (hv : ∀ s < t, 0 < csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η s)
    {T : Set (ℝ × ℝ)} (hT : MeasurableSet T)
    (hfront : ((μx.prod (gaussianReal 0 1)).map fun q =>
      (q.1 + √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t) * q.2, q.1))
      (frontier T) = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N => (((Measure.pi fun _ : ι N => μw).prod
        (Measure.pi fun _ : κ N => μx)).prod
          (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ε ≤ |(Fintype.card (κ N) : ℝ)⁻¹ *
        ∑ j, T.indicator (1 : ℝ × ℝ → ℝ)
          (csAmpObservation (Matrix.of fun i j => p.2 (i, j) / √(Fintype.card (ι N)))
            ((Matrix.of fun i j => p.2 (i, j) / √(Fintype.card (ι N))) *ᵥ p.1.2 + p.1.1)
            η η' t j, p.1.2 j) -
        ((μx.prod (gaussianReal 0 1)).map fun q =>
          (q.1 + √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t) * q.2, q.1)).real T|})
      atTop (𝓝 0) := by
  let P (N : ℕ) := ((Measure.pi fun _ : ι N => μw).prod
    (Measure.pi fun _ : κ N => μx)).prod (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))
  let W (N : ℕ) (ξ : EuclideanSpace ℝ (ι N × κ N)) : Matrix (ι N) (κ N) ℝ :=
    Matrix.of fun i j => ξ (i, j) / √(Fintype.card (ι N))
  let Y (N : ℕ) (p : ((ι N → ℝ) × (κ N → ℝ)) × EuclideanSpace ℝ (ι N × κ N))
      (j : κ N) : ℝ × ℝ :=
    (csAmpObservation (W N p.2) (W N p.2 *ᵥ p.1.2 + p.1.1) η η' t j, p.1.2 j)
  let τ := √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t)
  let ν := (μx.prod (gaussianReal 0 1)).map fun q => (q.1 + τ * q.2, q.1)
  let μ (p : Σ N, ((ι N → ℝ) × (κ N → ℝ)) × EuclideanSpace ℝ (ι N × κ N)) :
      Measure (ℝ × ℝ) := TauCeti.Probability.empiricalFiniteMeasure (Y p.1 p.2)
  have hμ : ∀ (f : ℝ × ℝ → ℝ) (Lf : ℝ≥0), LipschitzWith Lf f → (∀ x, |f x| ≤ 1) →
      Tendsto (fun p => ∫ x, f x ∂μ p) (asymptoticallyLikely atTop P)
        (𝓝 (∫ x, f x ∂ν)) := by
    intro f Lf hf hb
    have hfmeas := hf.continuous.stronglyMeasurable
    simp only [μ, TauCeti.Probability.integral_empiricalFiniteMeasure hfmeas, smul_eq_mul]
    rw [show ∫ x, f x ∂ν = ∫ q, f (q.1 + τ * q.2, q.1) ∂μx.prod (gaussianReal 0 1) by
      exact integral_map (by fun_prop) hf.continuous.aestronglyMeasurable]
    refine (tendsto_asymptoticallyLikely_iff_measureReal (P := P)
      (X := fun N p => (Fintype.card (κ N) : ℝ)⁻¹ * ∑ j, f (Y N p j))).2
      fun δ hδ => ?_
    have hfL (x x' v : ℝ) : |f (x, v) - f (x', v)| ≤
        Lf * (1 + |x| + |x'|) * |x - x'| := by
      have h1 := hf.dist_le_mul (x, v) (x', v)
      simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero,
        max_eq_left (abs_nonneg (x - x'))] at h1
      have h2 : 1 ≤ 1 + |x| + |x'| := by linarith [abs_nonneg x, abs_nonneg x']
      calc
        |f (x, v) - f (x', v)| ≤ Lf * |x - x'| := h1
        _ = Lf * 1 * |x - x'| := by rw [mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2 Lf.coe_nonneg) (abs_nonneg _)
    simpa only [Real.dist_eq, Y, W, P, τ] using
      tendsto_measureReal_csAmp_of_approximation hα hn hmn hμx hμw h t hv
        hf.continuous.measurable zero_le_one
        (fun x v => (hb (x, v)).trans (by nlinarith [sq_nonneg x])) hfL hδ
  have hlim := tendsto_measureReal_of_null_frontier_of_tendsto_lipschitz_integral hμ hT hfront
  have hreal := (tendsto_asymptoticallyLikely_iff_measureReal (P := P)
    (X := fun N p => (μ ⟨N, p⟩).real T)).1 hlim ε hε
  simpa only [μ, measureReal_def, empiricalFiniteMeasure_apply_toReal _ hT, Real.dist_eq,
    Y, W, P, ν, τ] using hreal

/-- The limiting field takes a given absolute value with probability zero whenever the Gaussian
noise level is nonzero. So absolute-threshold events have null frontiers. -/
theorem measure_map_setOf_eq_abs_fst_eq_zero (μ : Measure ℝ) {σ : ℝ} (hσ : σ ≠ 0) (a : ℝ) :
    ((μ.prod (gaussianReal 0 1)).map fun q => (q.1 + σ * q.2, q.1))
      {q : ℝ × ℝ | a = |q.1|} = 0 := by
  have hnull : volume {x : ℝ | a = |x|} = 0 := by
    refine measure_mono_null ?_ ((Set.toFinite ({a, -a} : Set ℝ)).measure_zero volume)
    intro x hx
    change a = |x| at hx
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h] at hx
      simp [← hx]
    · rw [abs_of_nonpos h] at hx
      have h' := congrArg Neg.neg hx
      simp only [neg_neg] at h'
      simp [← h']
  have hc := absolutelyContinuous_map_add_mul_prod_gaussianReal μ hσ hnull
  rw [Measure.map_apply (by fun_prop) (measurableSet_eq_fun (by fun_prop) (by fun_prop))] at hc
  rw [Measure.map_apply (by fun_prop) (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
  exact hc

/-- State evolution for the proportion of effective observations whose magnitude is at least
a given threshold. The Gaussian noise level at the observation time must be positive. -/
theorem tendsto_measureReal_csAmp_abs_ge_frequency_of_approximation (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R)
    (h : IsAmpApproximation η η' S g g' L J K M e ρ) (t : ℕ)
    (hv : ∀ s ≤ t, 0 < csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η s)
    (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N => (((Measure.pi fun _ : ι N => μw).prod
        (Measure.pi fun _ : κ N => μx)).prod
          (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ε ≤ |(Fintype.card (κ N) : ℝ)⁻¹ *
        (∑ j, if a ≤ |csAmpObservation (Matrix.of fun i j => p.2 (i, j) / √(Fintype.card (ι N)))
            ((Matrix.of fun i j => p.2 (i, j) / √(Fintype.card (ι N))) *ᵥ p.1.2 + p.1.1)
            η η' t j| then 1 else 0) -
        ((μx.prod (gaussianReal 0 1)).map fun q =>
          q.1 + √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t) * q.2).real
          {x | a ≤ |x|}|}) atTop (𝓝 0) := by
  let τ := √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t)
  let T := {q : ℝ × ℝ | a ≤ |q.1|}
  have hT : MeasurableSet T := measurableSet_le (by fun_prop) (by fun_prop)
  have hτ : τ ≠ 0 := (Real.sqrt_pos.2 (hv t le_rfl)).ne'
  have hfront := measure_mono_null
    (frontier_le_subset_eq continuous_const (continuous_abs.comp continuous_fst))
    (measure_map_setOf_eq_abs_fst_eq_zero μx hτ a)
  have hlim := tendsto_measureReal_csAmp_frequency_of_approximation hα hn hmn hμx hμw h t
    (fun s hs => hv s hs.le) hT hfront hε
  have hmass : ((μx.prod (gaussianReal 0 1)).map fun q => (q.1 + τ * q.2, q.1)).real T =
      ((μx.prod (gaussianReal 0 1)).map fun q => q.1 + τ * q.2).real {x | a ≤ |x|} := by
    rw [measureReal_def, measureReal_def, Measure.map_apply (by fun_prop) hT,
      Measure.map_apply (by fun_prop) (measurableSet_le (by fun_prop) (by fun_prop))]
    rfl
  dsimp only [τ, T] at hmass
  rw [hmass] at hlim
  simpa only [T, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply] using hlim

/-- The fixed-time limit of the fraction of nearly saturated lasso subgradient coordinates.
For the cutoff `r ≤ 1`, a coordinate is counted if the magnitude of the soft-threshold residual
divided by the positive threshold is at least `r`. -/
theorem tendsto_measureReal_csAmp_saturated_frequency_softThreshold (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R)
    {lam : ℕ → ℝ} (hlam : ∀ t, 0 ≤ lam t) (t : ℕ) (hθ : 0 < lam t)
    (hv : ∀ s ≤ t, 0 < csStateEvolution μx (∫ x, x ^ 2 ∂μw) α
      (fun s => TauCeti.softThreshold (lam s)) s)
    {r : ℝ} (hr : r ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N => (((Measure.pi fun _ : ι N => μw).prod
        (Measure.pi fun _ : κ N => μx)).prod
          (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ε ≤ |(Fintype.card (κ N) : ℝ)⁻¹ *
        (∑ j, {u : ℝ | r ≤ |(u - TauCeti.softThreshold (lam t) u) / lam t|}.indicator
          (1 : ℝ → ℝ)
          (csAmpObservation (Matrix.of fun i j => p.2 (i, j) / √(Fintype.card (ι N)))
            ((Matrix.of fun i j => p.2 (i, j) / √(Fintype.card (ι N))) *ᵥ p.1.2 + p.1.1)
            (fun s => TauCeti.softThreshold (lam s))
            (fun s x => if lam s < |x| then 1 else 0) t j)) -
        ((μx.prod (gaussianReal 0 1)).map fun q => q.1 +
          √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α
            (fun s => TauCeti.softThreshold (lam s)) t) * q.2).real
          {x | r * lam t ≤ |x|}|}) atTop (𝓝 0) := by
  simpa only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
    le_abs_div_sub_softThreshold_iff hθ hr] using
    tendsto_measureReal_csAmp_abs_ge_frequency_of_approximation hα hn hmn hμx hμw
      (isAmpApproximation_softThreshold hlam) t hv (r * lam t) hε

/-- **The probability that a noisy signal is saturated converges** with the noise level and the
threshold: if `τ t → τ₀ ≠ 0` and `c t → c₀`, then `P(c t ≤ |X + τ t Z|) → P(c₀ ≤ |X + τ₀ Z|)`. -/
theorem tendsto_measureReal_abs_add_mul_ge {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {τ c : ι → ℝ} {τ₀ c₀ : ℝ}
    (hτ : Tendsto τ l (𝓝 τ₀)) (hc : Tendsto c l (𝓝 c₀)) (hτ0 : τ₀ ≠ 0) :
    Tendsto (fun t => (μx.prod (gaussianReal 0 1)).real {q | c t ≤ |q.1 + τ t * q.2|}) l
      (𝓝 ((μx.prod (gaussianReal 0 1)).real {q | c₀ ≤ |q.1 + τ₀ * q.2|})) := by
  refine tendsto_measureReal_setOf_le_of_ae_tendsto (fun _ => measurable_const)
    (fun _ => by fun_prop) measurable_const (by fun_prop)
    (ae_of_all _ fun _ => hc) (ae_of_all _ fun q => (tendsto_const_nhds.add
      (hτ.mul_const q.2)).abs) ?_
  have hm : Measurable fun q : ℝ × ℝ => q.1 + τ₀ * q.2 := by fun_prop
  have h0 : ∀ᵐ u ∂(μx.prod (gaussianReal 0 1)).map (fun q => q.1 + τ₀ * q.2), c₀ ≠ |u| := by
    refine (absolutelyContinuous_map_add_mul_prod_gaussianReal μx hτ0).ae_le ?_
    refine ((Set.toFinite {c₀, -c₀}).countable.ae_notMem volume).mono fun u hu h => hu ?_
    rcases (abs_eq (h ▸ abs_nonneg u)).1 h.symm with h' | h' <;> simp [h']
  exact ae_of_ae_map hm.aemeasurable h0

/-- **The saturated fraction of the lasso iteration at large times**: under the calibration
`lam t = a τ_t`, with `τ > 0` solving the state evolution equation, the probability that
`r lam_t ≤ |X + τ_t Z|` tends to the probability that `r a τ ≤ |X + τ Z|`. -/
theorem tendsto_measureReal_saturated_stateEvolution {R v α a τ r : ℝ} {lam : ℕ → ℝ}
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hv : 0 < v) (hα : 0 ≤ α) (ha : 0 ≤ a) (hτ : 0 < τ)
    (hfix : v + α * ∫ x, ∫ z, (TauCeti.softThreshold (a * τ) (x + τ * z) - x) ^ 2
      ∂gaussianReal 0 1 ∂μx = τ ^ 2)
    (hlam : ∀ t, lam t =
      a * √(csStateEvolution μx v α (fun t => TauCeti.softThreshold (lam t)) t)) :
    Tendsto (fun t => (μx.prod (gaussianReal 0 1)).real {q | r * lam t ≤
        |q.1 + √(csStateEvolution μx v α (fun t => TauCeti.softThreshold (lam t)) t) * q.2|})
      atTop (𝓝 ((μx.prod (gaussianReal 0 1)).real {q | r * (a * τ) ≤ |q.1 + τ * q.2|})) := by
  have hT := (tendsto_csStateEvolution_softThreshold hμx hv hα ha hτ hfix hlam).sqrt
  rw [Real.sqrt_sq hτ.le] at hT
  refine tendsto_measureReal_abs_add_mul_ge hT ?_ hτ.ne'
  exact ((hT.const_mul a).congr fun t => (hlam t).symm).const_mul r

end ProbabilityTheory
