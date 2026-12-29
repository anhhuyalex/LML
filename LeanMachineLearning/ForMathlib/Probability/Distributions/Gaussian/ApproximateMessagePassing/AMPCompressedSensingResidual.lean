/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensingFrequency
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.PerturbedContraction
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensingChain
public import LeanMachineLearning.ForMathlib.Probability.ExponentiallyLikely
public import TauCeti.Analysis.SpecialFunctions.SoftThreshold
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SmoothedPosPart
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedContinuousComp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensingConvergence
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensingSoftThreshold
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensingStability

/-!
# The residual of the lasso iteration stops moving

In approximate message passing for the lasso the residual satisfies
`z^(t+1) = y - A x^(t+1) + c_t z^t`, where the Onsager coefficient `c_t` is the number of nonzero
coordinates of `x^(t+1)` divided by the number of measurements. State evolution gives the limit of
`c_t`, and at a calibrated threshold this limit is eventually bounded away from `1`. So the
recursion is a perturbed contraction: the residuals stay bounded uniformly in time, and their
increments vanish because those of the estimates do.

The argument is written along the filter of asymptotically likely events
(`ProbabilityTheory.asymptoticallyLikely`), where convergence in probability is ordinary
convergence.

## Main results

* `ProbabilityTheory.tendsto_integral_comp_softThreshold`: Gaussian averages of pseudo-Lipschitz
  functions of the soft thresholded field are continuous in the threshold and the noise level.
* `ProbabilityTheory.tendsto_onsager_softThreshold`: the limit of the Onsager coefficient.
* `ProbabilityTheory.eventually_tendsto_measureReal_csAmp_residual_increment`: the residual
  increments of the calibrated lasso iteration vanish.

## References

* M. Bayati and A. Montanari, *The LASSO risk for Gaussian matrices*, IEEE Trans. Inform.
  Theory 58 (2012), Lemma 4.3. That paper reads the residual increments from state evolution on
  the side of the measurements; the recursion used here is not taken from it.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology Matrix TauCeti
open scoped NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

variable {μx μw : Measure ℝ} [IsProbabilityMeasure μx] [IsProbabilityMeasure μw] {α R : ℝ}
  {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, Fintype (κ N)]

local notation "ℙ" => fun N => Measure.prod (Measure.prod (Measure.pi fun _ : ι N => μw)
  (Measure.pi fun _ : κ N => μx)) (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))
local notation "𝐖[" N ", " p "]" =>
  Matrix.of fun i j => Prod.snd p (i, j) / √(Fintype.card (ι N))
local notation "𝐲[" N ", " p "]" =>
  𝐖[N, p] *ᵥ Prod.snd (Prod.fst p) + Prod.fst (Prod.fst p)

/-- The ratio of the sizes times an average over one set is the sum divided by the other size. -/
theorem div_card_mul_average {k : Type*} [Fintype k] (n : ℝ) (f : k → ℝ) :
    (Fintype.card k : ℝ) / n * ((Fintype.card k : ℝ)⁻¹ * ∑ j, f j) = (∑ j, f j) / n := by
  rcases isEmpty_or_nonempty k with h | h
  · simp
  · have : (Fintype.card k : ℝ) ≠ 0 := by positivity
    field_simp

/-- **The limit of the Onsager coefficient** of the lasso iteration at a fixed time: the number of
coordinates of the effective observation above the threshold, divided by the number `n` of
measurements, tends to `α P(lam t ≤ |X + τ_t Z|)`. -/
theorem tendsto_onsager_softThreshold (hα : 0 < α)
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R) (hw : 0 < ∫ x, x ^ 2 ∂μw)
    {lam : ℕ → ℝ} (hlam : ∀ t, 0 ≤ lam t) (t : ℕ) :
    letI η := fun t => softThreshold (lam t)
    letI η' := fun t (x : ℝ) => if lam t < |x| then (1 : ℝ) else 0
    Tendsto (fun s : Σ N, ((ι N → ℝ) × (κ N → ℝ)) × EuclideanSpace ℝ (ι N × κ N) =>
        (Fintype.card (ι s.1) : ℝ)⁻¹ *
          ∑ j, η' t (csAmpObservation 𝐖[s.1, s.2] 𝐲[s.1, s.2] η η' t j))
      (asymptoticallyLikely atTop ℙ)
      (𝓝 (α * (μx.prod (gaussianReal 0 1)).real
        {q | lam t ≤ |q.1 + √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t) * q.2|})) := by
  set η : ℕ → ℝ → ℝ := fun u => softThreshold (lam u) with hη
  set η' : ℕ → ℝ → ℝ := fun u x => if lam u < |x| then (1 : ℝ) else 0 with hη'
  set τ := √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α (fun t => softThreshold (lam t)) t) with hτ
  have hpos (u : ℕ) : 0 < csStateEvolution μx (∫ x, x ^ 2 ∂μw) α
      (fun t => softThreshold (lam t)) u := hw.trans_le (le_csStateEvolution μx _ hα.le _ u)
  have hτ0 : τ ≠ 0 := (Real.sqrt_pos.2 (hpos t)).ne'
  set T := {q : ℝ × ℝ | lam t < |q.1|} with hT
  have hfront := measure_mono_null
    (frontier_lt_subset_eq continuous_const (continuous_abs.comp continuous_fst))
    (measure_map_setOf_eq_abs_fst_eq_zero μx hτ0 (lam t))
  have hfreq := (tendsto_asymptoticallyLikely_iff_measureReal (P := ℙ)
    (X := fun N p => (Fintype.card (κ N) : ℝ)⁻¹ *
      ∑ j, T.indicator (1 : ℝ × ℝ → ℝ)
        (csAmpObservation 𝐖[N, p] 𝐲[N, p] η η' t j, p.1.2 j))).2 fun ε hε =>
    tendsto_measureReal_csAmp_frequency_of_approximation hα hn hmn hμx hμw
      (isAmpApproximation_softThreshold hlam) t (fun s _ => hpos s)
      (measurableSet_lt (by fun_prop) (by fun_prop) : MeasurableSet T) hfront hε
  have hmass : ((μx.prod (gaussianReal 0 1)).map fun q => (q.1 + τ * q.2, q.1)).real T =
      (μx.prod (gaussianReal 0 1)).real {q | lam t ≤ |q.1 + τ * q.2|} := by
    have h0 : ∀ᵐ q ∂μx.prod (gaussianReal 0 1), lam t ≠ |q.1 + τ * q.2| := by
      have h := measure_map_setOf_eq_abs_fst_eq_zero μx hτ0 (lam t)
      rw [Measure.map_apply (by fun_prop) (measurableSet_eq_fun (by fun_prop) (by fun_prop))] at h
      exact measure_eq_zero_iff_ae_notMem.1 h
    rw [map_measureReal_apply (by fun_prop) (measurableSet_lt (by fun_prop) (by fun_prop))]
    refine measureReal_congr (Filter.eventuallyEqSet_iff.2 (h0.mono fun q hq => ?_))
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hq⟩
  rw [← hτ, hmass] at hfreq
  have hr := hmn.comp (tendsto_fst_asymptoticallyLikely (P := ℙ))
  refine (hr.mul hfreq).congr fun s => ?_
  have hsum : ∑ j, (if lam t < |csAmpObservation 𝐖[s.1, s.2] 𝐲[s.1, s.2]
        (fun t => softThreshold (lam t)) (fun t x => if lam t < |x| then 1 else 0) t j|
        then (1 : ℝ) else 0) =
      ∑ j, T.indicator 1 (csAmpObservation 𝐖[s.1, s.2] 𝐲[s.1, s.2]
        (fun t => softThreshold (lam t)) (fun t x => if lam t < |x| then 1 else 0) t j,
        s.2.1.2 j) := by
    refine sum_congr rfl fun j _ => ?_
    simp [hT, Set.indicator_apply]
  rw [hsum, Function.comp_apply, div_card_mul_average, inv_mul_eq_div]

/-- The limit of the root mean square of the estimate at a fixed time, per measurement. -/
private theorem tendsto_sqrt_estimate_softThreshold (hα : 0 < α)
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R) (hw : 0 < ∫ x, x ^ 2 ∂μw)
    {lam : ℕ → ℝ} (hlam : ∀ t, 0 ≤ lam t) (t : ℕ) :
    letI η := fun t => softThreshold (lam t)
    letI η' := fun t (x : ℝ) => if lam t < |x| then (1 : ℝ) else 0
    Tendsto (fun s : Σ N, ((ι N → ℝ) × (κ N → ℝ)) × EuclideanSpace ℝ (ι N × κ N) =>
        ‖WithLp.toLp 2 (csAmp 𝐖[s.1, s.2] 𝐲[s.1, s.2] η η' (t + 1)).1‖ /
          √(Fintype.card (ι s.1)))
      (asymptoticallyLikely atTop ℙ)
      (𝓝 √(α * ∫ q, softThreshold (lam t)
        (q.1 + √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t) * q.2) ^ 2
          ∂μx.prod (gaussianReal 0 1))) := by
  set η : ℕ → ℝ → ℝ := fun u => softThreshold (lam u) with hη
  set η' : ℕ → ℝ → ℝ := fun u x => if lam u < |x| then (1 : ℝ) else 0 with hη'
  have hs := lipschitzWith_softThreshold (hlam t)
  have habs (x : ℝ) : |softThreshold (lam t) x| ≤ |x| := by
    simpa [softThreshold_zero_right (lam t)] using hs.dist_le_mul x 0
  have hm := hs.continuous.measurable
  have h := (tendsto_asymptoticallyLikely_iff_measureReal (P := ℙ)
    (X := fun N p => (Fintype.card (κ N) : ℝ)⁻¹ *
      ∑ j, softThreshold (lam t) (csAmpObservation 𝐖[N, p] 𝐲[N, p] η η' t j) ^ 2)).2 fun ε hε =>
    tendsto_measureReal_csAmp_of_approximation hα hn hmn hμx hμw
      (isAmpApproximation_softThreshold hlam) t
      (fun u _ => hw.trans_le (le_csStateEvolution μx _ hα.le _ u))
      (ψ := fun q => softThreshold (lam t) q.1 ^ 2) ((hm.comp measurable_fst).pow_const 2)
      (Cψ := 1) zero_le_one (fun x _ => by
        rw [abs_of_nonneg (sq_nonneg _), one_mul]
        linarith [sq_le_sq.2 (habs x)]) (Lψ := 1) (fun x x' _ => by
        rw [sq_sub_sq, abs_mul, NNReal.coe_one, one_mul]
        refine mul_le_mul ((abs_add_le _ _).trans (by linarith [habs x, habs x'])) ?_
          (abs_nonneg _) (by positivity)
        simpa [Real.dist_eq] using hs.dist_le_mul x x') hε
  have hr := hmn.comp (tendsto_fst_asymptoticallyLikely (P := ℙ))
  refine ((hr.mul h).sqrt).congr fun s => ?_
  rw [Function.comp_apply, div_card_mul_average, Real.sqrt_div
    (sum_nonneg fun _ _ => sq_nonneg _), EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs, hη, csAmp_succ_fst, csAmpObservation_def]

/-- The limit of the root mean square of an increment of the estimates, per measurement. -/
private theorem tendsto_sqrt_estimate_increment_softThreshold (hα : 0 < α)
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R) (hw : 0 < ∫ x, x ^ 2 ∂μw)
    {lam : ℕ → ℝ} (hlam : ∀ t, 0 ≤ lam t) (t : ℕ) :
    letI η := fun t => softThreshold (lam t)
    letI η' := fun t (x : ℝ) => if lam t < |x| then (1 : ℝ) else 0
    Tendsto (fun s : Σ N, ((ι N → ℝ) × (κ N → ℝ)) × EuclideanSpace ℝ (ι N × κ N) =>
        ‖WithLp.toLp 2 ((csAmp 𝐖[s.1, s.2] 𝐲[s.1, s.2] η η' (t + 2)).1 -
          (csAmp 𝐖[s.1, s.2] 𝐲[s.1, s.2] η η' (t + 1)).1)‖ / √(Fintype.card (ι s.1)))
      (asymptoticallyLikely atTop ℙ)
      (𝓝 √(α * ∫ q, (softThreshold (lam (t + 1)) (q.1 + q.2 0) -
          softThreshold (lam t) (q.1 + q.2 1)) ^ 2
        ∂μx.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
          !![csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η (t + 1),
              csStateCovariance μx (∫ x, x ^ 2 ∂μw) α η (t + 2) (t + 1);
            csStateCovariance μx (∫ x, x ^ 2 ∂μw) α η (t + 2) (t + 1),
              csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t]))) := by
  set η : ℕ → ℝ → ℝ := fun u => softThreshold (lam u) with hη
  set η' : ℕ → ℝ → ℝ := fun u x => if lam u < |x| then (1 : ℝ) else 0 with hη'
  have h := (tendsto_asymptoticallyLikely_iff_measureReal (P := ℙ)
    (X := fun N p => (Fintype.card (κ N) : ℝ)⁻¹ *
      ∑ j, ((csAmp 𝐖[N, p] 𝐲[N, p] η η' (t + 2)).1 j -
        (csAmp 𝐖[N, p] 𝐲[N, p] η η' (t + 1)).1 j) ^ 2)).2 fun ε hε =>
    tendsto_measureReal_csAmp_increment_softThreshold hα hn hmn hμx hμw hlam (t + 1) t
      (fun u _ => hw.trans_le (le_csStateEvolution μx _ hα.le _ u)) hε
  rw [of_csStateCovariance_succ_pair hμx (fun t => lipschitzWith_softThreshold (hlam t)) hw.le
    hα.le t] at h
  have hr := hmn.comp (tendsto_fst_asymptoticallyLikely (P := ℙ))
  refine ((hr.mul h).sqrt).congr fun s => ?_
  rw [Function.comp_apply, div_card_mul_average, Real.sqrt_div
    (sum_nonneg fun _ _ => sq_nonneg _), EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs, Pi.sub_apply]

/-- **Gaussian averages of pseudo-Lipschitz test functions of the soft thresholded field** are
continuous in the threshold and in the noise level. -/
theorem tendsto_integral_comp_softThreshold {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {R θ σ₀ : ℝ} {lam σ : ℕ → ℝ} (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hlam : ∀ t, 0 ≤ lam t)
    (hlamθ : Tendsto lam atTop (𝓝 θ)) (hσ : Tendsto σ atTop (𝓝 σ₀)) {ψ : ℝ × ℝ → ℝ}
    (hψm : Measurable ψ) {Cψ : ℝ} (hC : 0 ≤ Cψ) (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + x ^ 2))
    {Lψ : ℝ} (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + |x| + |x'|) * |x - x'|) :
    Tendsto (fun t => ∫ q, ψ (softThreshold (lam t) (q.1 + σ t * q.2), q.1)
        ∂μ.prod (gaussianReal 0 1)) atTop
      (𝓝 (∫ q, ψ (softThreshold θ (q.1 + σ₀ * q.2), q.1) ∂μ.prod (gaussianReal 0 1))) := by
  have hq2 : Integrable (fun q : ℝ × ℝ => ‖q.2‖ ^ 2) (μ.prod (gaussianReal 0 1)) := by
    simpa only [Real.norm_eq_abs, sq_abs, id_eq] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq.comp_snd μ
  have hq1 : ∀ᵐ q ∂μ.prod (gaussianReal 0 1), |q.1| ≤ R :=
    (Measure.quasiMeasurePreserving_fst (ν := gaussianReal 0 1)).ae hμ
  have hA : Tendsto (fun t => σ t • ContinuousLinearMap.id ℝ ℝ) atTop
      (𝓝 (σ₀ • ContinuousLinearMap.id ℝ ℝ)) := hσ.smul_const _
  refine tendsto_integral_comp_clm_of_polynomial_growth hA hq2
    (F := fun t q z => ψ (softThreshold (lam t) (q.1 + z), q.1))
    (F₀ := fun q z => ψ (softThreshold θ (q.1 + z), q.1))
    (B := fun _ => Cψ * (1 + 2 * R ^ 2)) (integrable_const _) (D := 2 * Cψ) ?_ ?_ ?_
  · exact .of_forall fun t => (hψm.comp ((((continuous_softThreshold (hlam t)).measurable.comp
      (by fun_prop : Measurable fun q : ℝ × ℝ => q.1 + σ t * q.2))).prodMk
        measurable_fst)).aestronglyMeasurable
  · refine .of_forall fun t => hq1.mono fun q hq z => ?_
    have h1 : |softThreshold (lam t) (q.1 + z)| ≤ |q.1 + z| := by
      simpa [softThreshold_zero_right (lam t)] using
        (lipschitzWith_softThreshold (hlam t)).dist_le_mul (q.1 + z) 0
    have h2 : q.1 ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hq 2
    have h3 : softThreshold (lam t) (q.1 + z) ^ 2 ≤ 2 * R ^ 2 + 2 * z ^ 2 :=
      (sq_le_sq.2 h1).trans (add_sq_le.trans (by linarith))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]
    refine (hψC _ _).trans ((mul_le_mul_of_nonneg_left (add_le_add_right h3 1) hC).trans_eq ?_)
    ring
  · refine ae_of_all _ fun q z z₀ hz => ?_
    have hθ : 0 ≤ θ := ge_of_tendsto' hlamθ hlam
    have hη : Tendsto (fun t => softThreshold (lam t) (q.1 + z t)) atTop
        (𝓝 (softThreshold θ (q.1 + z₀))) := by
      have h := tendsto_const_nhds (x := q.1) (f := atTop (α := ℕ)) |>.add hz
      rw [softThreshold_eq_max_sub_max hθ]
      exact (((h.sub hlamθ).max tendsto_const_nhds).sub
        ((h.neg.sub hlamθ).max tendsto_const_nhds)).congr fun t =>
          (softThreshold_eq_max_sub_max (hlam t) _).symm
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun t => (Real.norm_eq_abs _).le.trans (hψL _ _ _)) ?_)
    have h := ((hη.abs.const_add 1).add_const |softThreshold θ (q.1 + z₀)| |>.const_mul Lψ).mul
      (hη.sub_const (softThreshold θ (q.1 + z₀))).abs
    rwa [sub_self, abs_zero, mul_zero] at h

/-- The error terms of the recursion for the residual increments vanish. -/
private theorem tendsto_residual_error {A B b : ℝ} {D bs : ℕ → ℝ} (t₀ : ℕ)
    (hD : Tendsto D atTop (𝓝 0)) (hbs : Tendsto bs atTop (𝓝 b)) :
    Tendsto (fun k : ℕ => A * (D (t₀ + k) + 1 / (k + 1)) +
      (|bs (t₀ + k + 1) - bs (t₀ + k)| + 2 * (1 / (k + 1))) * B) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k => t₀ + k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_left k t₀) tendsto_id
  have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 := ((hbs.comp ((tendsto_add_atTop_nat 1).comp h0)).sub (hbs.comp h0)).abs
  rw [sub_self, abs_zero] at h2
  simpa [Function.comp_def] using
    (((hD.comp h0).add h1).const_mul A).add ((h2.add (h1.const_mul 2)).mul_const B)

/-- **The recursion for the residuals**: with `c_t` the Onsager coefficient,
`‖z^(t+1)‖ ≤ ‖y‖ + a ‖x^(t+1)‖ + |c_t| ‖z^t‖`, and the increments obey the same bound with the
increment of the estimate and the change of `c`. Norms are divided by any `r ≥ 0`. -/
private theorem norm_csAmp_residual_le {k l : Type*} [Fintype k] [Fintype l] (A : Matrix k l ℝ)
    (y : k → ℝ) (η η' : ℕ → ℝ → ℝ) {a r : ℝ}
    (hA : ∀ v, ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖) (hr : 0 ≤ r) (t : ℕ) :
    letI x := fun t => WithLp.toLp 2 (csAmp A y η η' t).1
    letI z := fun t => WithLp.toLp 2 (csAmp A y η η' t).2
    letI c := fun t => (Fintype.card k : ℝ)⁻¹ * ∑ j, η' t (csAmpObservation A y η η' t j)
    ‖z (t + 1)‖ / r ≤ ‖WithLp.toLp 2 y‖ / r + a * (‖x (t + 1)‖ / r) + |c t| * (‖z t‖ / r) ∧
      ‖z (t + 2) - z (t + 1)‖ / r ≤ a * (‖x (t + 2) - x (t + 1)‖ / r) +
        |c (t + 1)| * (‖z (t + 1) - z t‖ / r) + |c (t + 1) - c t| * (‖z t‖ / r) := by
  set x := fun t => WithLp.toLp 2 (csAmp A y η η' t).1 with hx
  set z := fun t => WithLp.toLp 2 (csAmp A y η η' t).2 with hz
  set c := fun t => (Fintype.card k : ℝ)⁻¹ * ∑ j, η' t (csAmpObservation A y η η' t j) with hc
  have hrec (t : ℕ) : z (t + 1) =
      WithLp.toLp 2 y - WithLp.toLp 2 (A *ᵥ (csAmp A y η η' (t + 1)).1) + c t • z t := by
    simp only [hz, hc, csAmp_succ_snd, csAmp_succ_fst, csAmpObservation_def, WithLp.toLp_add,
      WithLp.toLp_sub, WithLp.toLp_smul]
  constructor
  · have h : ‖z (t + 1)‖ ≤ ‖WithLp.toLp 2 y‖ + a * ‖x (t + 1)‖ + |c t| * ‖z t‖ := by
      rw [hrec]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add_right (hA _) _)) ?_)
      rw [norm_smul, Real.norm_eq_abs]
    refine (div_le_div_of_nonneg_right h hr).trans_eq ?_
    ring
  · have e : z (t + 2) - z (t + 1) =
        -WithLp.toLp 2 (A *ᵥ ((csAmp A y η η' (t + 2)).1 - (csAmp A y η η' (t + 1)).1)) +
          c (t + 1) • (z (t + 1) - z t) + (c (t + 1) - c t) • z t := by
      have h1 := hrec t
      have h2 : z (t + 2) = WithLp.toLp 2 y - WithLp.toLp 2 (A *ᵥ (csAmp A y η η' (t + 2)).1) +
          c (t + 1) • z (t + 1) := hrec (t + 1)
      rw [mulVec_sub, WithLp.toLp_sub]
      linear_combination (norm := module) h2 - h1
    have h : ‖z (t + 2) - z (t + 1)‖ ≤ a * ‖x (t + 2) - x (t + 1)‖ +
        |c (t + 1)| * ‖z (t + 1) - z t‖ + |c (t + 1) - c t| * ‖z t‖ := by
      rw [e]
      refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_)
      · rw [norm_neg]
        exact hA _
      · rw [norm_smul, Real.norm_eq_abs]
      · rw [norm_smul, Real.norm_eq_abs]
    refine (div_le_div_of_nonneg_right h hr).trans_eq ?_
    ring

local notation "𝕊" => Sigma fun N => ((ι N → ℝ) × (κ N → ℝ)) × EuclideanSpace ℝ (ι N × κ N)
local notation "𝕃" => asymptoticallyLikely atTop ℙ
local notation "𝐱[" s ", " η ", " η' ", " t "]" =>
  WithLp.toLp 2 (Prod.fst (csAmp 𝐖[Sigma.fst s, Sigma.snd s] 𝐲[Sigma.fst s, Sigma.snd s] η η' t))
local notation "𝐳[" s ", " η ", " η' ", " t "]" =>
  WithLp.toLp 2 (Prod.snd (csAmp 𝐖[Sigma.fst s, Sigma.snd s] 𝐲[Sigma.fst s, Sigma.snd s] η η' t))
local notation "𝐜[" s ", " η ", " η' ", " t "]" =>
  (Fintype.card (ι (Sigma.fst s)) : ℝ)⁻¹ * ∑ j, η' t (csAmpObservation
    𝐖[Sigma.fst s, Sigma.snd s] 𝐲[Sigma.fst s, Sigma.snd s] η η' t j)
local notation "√𝐧[" s "]" => √(Fintype.card (ι (Sigma.fst s)) : ℝ)

/-- With asymptotically large probability the sizes are comparable, the matrix has bounded
operator norm, and the noise and the signal are bounded. -/
theorem eventually_data [∀ N, DecidableEq (κ N)] (hα : 0 < α)
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ s : 𝕊 in 𝕃, (0 < Fintype.card (ι s.1) ∧
      (Fintype.card (κ s.1) : ℝ) ≤ (α + 1) * Fintype.card (ι s.1)) ∧
      ‖𝐖[s.1, s.2]‖ ≤ A ∧ (∀ i, |s.2.1.1 i| ≤ |R|) ∧ ∀ j, |s.2.1.2 j| ≤ |R| := by
  obtain ⟨A, hA, hbad⟩ := exists_tendsto_measureReal_csAmp_bad (μx := μx) (μw := μw) (R := |R|)
    (κ := κ) hα hn hmn (hμx.mono fun x hx => hx.trans (le_abs_self R))
    (hμw.mono fun x hx => hx.trans (le_abs_self R))
  have hcard : ∀ᶠ N in atTop, 0 < Fintype.card (ι N) ∧
      (Fintype.card (κ N) : ℝ) ≤ (α + 1) * Fintype.card (ι N) := by
    filter_upwards [hn.eventually_gt_atTop 0,
      hmn.eventually (eventually_le_nhds (lt_add_one α))] with N h0 h1
    exact ⟨h0, (div_le_iff₀ (by exact_mod_cast h0)).1 h1⟩
  refine ⟨A, hA, ((tendsto_fst_asymptoticallyLikely (P := ℙ)).eventually hcard).and ?_⟩
  exact eventually_asymptoticallyLikely_iff_measureReal.2 hbad

/-- **The limits along the calibrated lasso iteration**: the Onsager coefficients tend to `bs t`
and the root mean squares of the estimates and of their increments tend to `m t` and `D t`, where
`bs t → b < 1`, `m t → M` and `D t → 0`. -/
theorem exists_lasso_limits (hα : 0 < α)
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R) (hw : 0 < ∫ x, x ^ 2 ∂μw)
    {a τ : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ)
    (hfix : ∫ x, x ^ 2 ∂μw + α * ∫ x, ∫ z, (softThreshold (a * τ) (x + τ * z) - x) ^ 2
      ∂gaussianReal 0 1 ∂μx = τ ^ 2)
    (hcontr : α * (μx.prod (gaussianReal 0 1)).real {q | a * τ ≤ |q.1 + τ * q.2|} < 1)
    {lam : ℕ → ℝ} (hlam : ∀ t, lam t = a * √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α
      (fun t => softThreshold (lam t)) t)) :
    letI η := fun t => softThreshold (lam t)
    letI η' := fun t (x : ℝ) => if lam t < |x| then (1 : ℝ) else 0
    ∃ (bs m D : ℕ → ℝ) (b M : ℝ), b < 1 ∧ 0 ≤ M ∧ Tendsto bs atTop (𝓝 b) ∧
      Tendsto m atTop (𝓝 M) ∧ Tendsto D atTop (𝓝 0) ∧
      (∀ t, Tendsto (fun s : 𝕊 => 𝐜[s, η, η', t]) 𝕃 (𝓝 (bs t))) ∧
      (∀ t, Tendsto (fun s : 𝕊 => ‖𝐱[s, η, η', t + 1]‖ / √𝐧[s]) 𝕃 (𝓝 (m t))) ∧
      ∀ t, Tendsto (fun s : 𝕊 => ‖𝐱[s, η, η', t + 2] - 𝐱[s, η, η', t + 1]‖ / √𝐧[s])
        𝕃 (𝓝 (D t)) := by
  have hlam0 (t : ℕ) : 0 ≤ lam t := by rw [hlam t]; positivity
  have hT := tendsto_csStateEvolution_softThreshold hμx hw hα.le ha hτ hfix hlam
  have hsT := hT.sqrt
  rw [Real.sqrt_sq hτ.le] at hsT
  have hlamθ : Tendsto lam atTop (𝓝 (a * τ)) :=
    (hsT.const_mul a).congr fun t => (hlam t).symm
  have hbs := tendsto_measureReal_saturated_stateEvolution (r := 1) hμx hw hα.le ha hτ hfix hlam
  simp only [one_mul] at hbs
  have hstrict : ∫ x, (gaussianReal 0 1).real {z | a * τ < |x + τ * z|} ∂μx ≤
      (μx.prod (gaussianReal 0 1)).real {q | a * τ ≤ |q.1 + τ * q.2|} := by
    have hm : MeasurableSet {q : ℝ × ℝ | a * τ < |q.1 + τ * q.2|} :=
      measurableSet_lt (by fun_prop) (by fun_prop)
    have hsub : {q : ℝ × ℝ | a * τ < |q.1 + τ * q.2|} ⊆ {q | a * τ ≤ |q.1 + τ * q.2|} :=
      fun q hq => by
        rw [Set.mem_ofPred_eq] at hq ⊢
        exact hq.le
    refine le_of_eq_of_le ?_ (measureReal_mono hsub)
    have hi : Integrable ({q : ℝ × ℝ | a * τ < |q.1 + τ * q.2|}.indicator (1 : ℝ × ℝ → ℝ))
        (μx.prod (gaussianReal 0 1)) := (integrable_const (1 : ℝ)).indicator hm
    rw [← integral_indicator_one hm, integral_prod _ hi]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact (integral_indicator_one (measurableSet_lt (by fun_prop) (by fun_prop) :
      MeasurableSet {z : ℝ | a * τ < |x + τ * z|})).symm
  have hD := tendsto_integral_softThreshold_increment hμx hw.le hα.le (mul_nonneg ha hτ.le) hτ.le
    hlam0 hlamθ hT (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hstrict hα.le) hcontr)
  have hD' := (hD.const_mul α).sqrt
  rw [mul_zero, Real.sqrt_zero] at hD'
  have hm := ((tendsto_integral_comp_softThreshold hμx hlam0 hlamθ hsT
    (ψ := fun q => q.1 ^ 2) (by fun_prop) zero_le_one (fun x _ => by
      rw [abs_of_nonneg (sq_nonneg x), one_mul]
      linarith) (Lψ := 1) fun x x' _ => by
      rw [sq_sub_sq, abs_mul, one_mul]
      exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith))
        (abs_nonneg _)).const_mul α).sqrt
  exact ⟨_, _, _, _, _, hcontr, Real.sqrt_nonneg _, hbs.const_mul α, hm, hD',
    tendsto_onsager_softThreshold hα hn hmn hμx hμw hw hlam0,
    tendsto_sqrt_estimate_softThreshold hα hn hmn hμx hμw hw hlam0,
    tendsto_sqrt_estimate_increment_softThreshold hα hn hmn hμx hμw hw hlam0⟩

omit [IsProbabilityMeasure μx] [IsProbabilityMeasure μw] in
/-- **The residuals are bounded uniformly in time**: if from the time `t₀` on the Onsager
coefficient is at most `q < 1` and the estimates are bounded, then so are the residuals. -/
private theorem exists_eventually_residual_le [∀ N, DecidableEq (κ N)] (hα : 0 < α)
    {η η' : ℕ → ℝ → ℝ} {L : ℝ≥0} (hη : ∀ t, LipschitzWith L (η t)) (hη' : ∀ t x, |η' t x| ≤ L)
    {A M q R : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hq0 : 0 ≤ q) (hq : q < 1) {t₀ : ℕ}
    (hdata : ∀ᶠ s : 𝕊 in 𝕃, (0 < Fintype.card (ι s.1) ∧
      (Fintype.card (κ s.1) : ℝ) ≤ (α + 1) * Fintype.card (ι s.1)) ∧
      ‖𝐖[s.1, s.2]‖ ≤ A ∧ (∀ i, |s.2.1.1 i| ≤ |R|) ∧ ∀ j, |s.2.1.2 j| ≤ |R|)
    (hc : ∀ t ≥ t₀, ∀ᶠ s : 𝕊 in 𝕃, |𝐜[s, η, η', t]| ≤ q)
    (hx : ∀ t ≥ t₀, ∀ᶠ s : 𝕊 in 𝕃, ‖𝐱[s, η, η', t + 1]‖ / √𝐧[s] ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ t₀, ∀ᶠ s : 𝕊 in 𝕃, ‖𝐳[s, η, η', t]‖ / √𝐧[s] ≤ B := by
  have hc1 : 0 ≤ α + 1 := by positivity
  obtain ⟨W, hW0, hW⟩ := exists_forall_norm_csAmp_le hη hη' hA hc1 (abs_nonneg R) t₀
  set C := A * (√(α + 1) * |R|) + |R| + A * M with hC
  have hC0 : 0 ≤ C := by positivity
  set B := max W (C / (1 - q)) with hB
  have hCB : C + q * B ≤ B := by
    have h : C ≤ (1 - q) * B := by
      rw [← div_le_iff₀' (sub_pos.2 hq)]
      exact le_max_right _ _
    linarith
  refine ⟨B, hW0.trans (le_max_left _ _), fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base =>
    filter_upwards [hdata] with s ⟨⟨h0, h1⟩, hop, hw, hxR⟩
    exact ((hW _ _ _ _ _ h0 h1 hop hw hxR).2).trans (le_max_left _ _)
  | succ t ht ih =>
    filter_upwards [ih, hdata, hc t ht, hx t ht] with s hz ⟨⟨h0, h1⟩, hop, hw, hxR⟩ hcs hxs
    obtain ⟨hmul, -, hy⟩ := csAmp_bounds h0 h1 hc1 (abs_nonneg R) hop hw hxR
    refine ((norm_csAmp_residual_le _ _ η η' hmul (Real.sqrt_nonneg _) t).1).trans ?_
    refine le_trans (add_le_add (add_le_add hy (mul_le_mul_of_nonneg_left hxs hA))
      (mul_le_mul hcs hz (by positivity) hq0)) hCB

omit [IsProbabilityMeasure μx] [IsProbabilityMeasure μw] in
/-- **One step of the recursion for the increments on asymptotically likely events**, with
slack `u > 0` for the three random quantities. -/
private theorem eventually_residual_step [∀ N, DecidableEq (κ N)] {η η' : ℕ → ℝ → ℝ}
    {A B q R b₀ b₁ D u : ℝ}
    (hα : 0 < α) (hA : 0 ≤ A) (hu : 0 < u) {t : ℕ}
    (hdata : ∀ᶠ s : 𝕊 in 𝕃, (0 < Fintype.card (ι s.1) ∧
      (Fintype.card (κ s.1) : ℝ) ≤ (α + 1) * Fintype.card (ι s.1)) ∧
      ‖𝐖[s.1, s.2]‖ ≤ A ∧ (∀ i, |s.2.1.1 i| ≤ |R|) ∧ ∀ j, |s.2.1.2 j| ≤ |R|)
    (hz : ∀ᶠ s : 𝕊 in 𝕃, ‖𝐳[s, η, η', t]‖ / √𝐧[s] ≤ B)
    (hcq : ∀ᶠ s : 𝕊 in 𝕃, |𝐜[s, η, η', t + 1]| ≤ q)
    (h0c : Tendsto (fun s : 𝕊 => 𝐜[s, η, η', t]) 𝕃 (𝓝 b₀))
    (h1c : Tendsto (fun s : 𝕊 => 𝐜[s, η, η', t + 1]) 𝕃 (𝓝 b₁))
    (hdx : Tendsto (fun s : 𝕊 => ‖𝐱[s, η, η', t + 2] - 𝐱[s, η, η', t + 1]‖ / √𝐧[s])
      𝕃 (𝓝 D)) :
    ∀ᶠ s : 𝕊 in 𝕃, ‖𝐳[s, η, η', t + 2] - 𝐳[s, η, η', t + 1]‖ / √𝐧[s] ≤
      q * (‖𝐳[s, η, η', t + 1] - 𝐳[s, η, η', t]‖ / √𝐧[s]) +
        (A * (D + u) + (|b₁ - b₀| + 2 * u) * B) := by
  classical
  filter_upwards [hdata, hz, hcq, hdx.eventually_le_const (lt_add_of_pos_right D hu),
    h1c.eventually (Metric.closedBall_mem_nhds _ hu),
    h0c.eventually (Metric.closedBall_mem_nhds _ hu)]
    with s ⟨⟨h0, h1⟩, hop, hwR, hxR⟩ hzs hcs hxs h1s h0s
  obtain ⟨hmul, -, -⟩ := csAmp_bounds h0 h1 (by positivity) (abs_nonneg R) hop hwR hxR
  rw [Real.dist_eq] at h1s h0s
  refine ((norm_csAmp_residual_le _ _ η η' hmul (Real.sqrt_nonneg _) t).2).trans ?_
  have hdc : |𝐜[s, η, η', t + 1] - 𝐜[s, η, η', t]| ≤ |b₁ - b₀| + 2 * u := by
    have h1' := abs_sub_le (𝐜[s, η, η', t + 1]) b₁ (𝐜[s, η, η', t])
    have h2' := abs_sub_le b₁ b₀ (𝐜[s, η, η', t])
    rw [abs_sub_comm b₀] at h2'
    linarith
  have h := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hxs hA)
    (mul_le_mul_of_nonneg_right hcs (show 0 ≤ ‖𝐳[s, η, η', t + 1] - 𝐳[s, η, η', t]‖ / √𝐧[s]
      by positivity)))
    (mul_le_mul hdc hzs (by positivity) (by positivity))
  refine h.trans_eq ?_
  ring

/-- **The residuals of the calibrated lasso iteration are bounded** uniformly in time, in root
mean square per measurement, on asymptotically likely events. -/
theorem exists_eventually_norm_residual_le (hα : 0 < α)
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R) (hw : 0 < ∫ x, x ^ 2 ∂μw)
    {a τ : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ)
    (hfix : ∫ x, x ^ 2 ∂μw + α * ∫ x, ∫ z, (softThreshold (a * τ) (x + τ * z) - x) ^ 2
      ∂gaussianReal 0 1 ∂μx = τ ^ 2)
    (hcontr : α * (μx.prod (gaussianReal 0 1)).real {q | a * τ ≤ |q.1 + τ * q.2|} < 1)
    {lam : ℕ → ℝ} (hlam : ∀ t, lam t = a * √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α
      (fun t => softThreshold (lam t)) t)) :
    letI η := fun t => softThreshold (lam t)
    letI η' := fun t (x : ℝ) => if lam t < |x| then (1 : ℝ) else 0
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, ∀ᶠ s : 𝕊 in 𝕃, ‖𝐳[s, η, η', t]‖ / √𝐧[s] ≤ B := by
  classical
  set η : ℕ → ℝ → ℝ := fun u => softThreshold (lam u) with hη
  set η' : ℕ → ℝ → ℝ := fun u x => if lam u < |x| then (1 : ℝ) else 0 with hη'
  have hlam0 (t : ℕ) : 0 ≤ lam t := by rw [hlam t]; positivity
  have hLip (t : ℕ) : LipschitzWith 1 (η t) := lipschitzWith_softThreshold (hlam0 t)
  have hη'1 (t : ℕ) (x : ℝ) : |η' t x| ≤ ((1 : ℝ≥0) : ℝ) := by
    simp only [hη']
    split_ifs <;> simp
  have hc0 (t : ℕ) (s : 𝕊) : 0 ≤ 𝐜[s, η, η', t] :=
    mul_nonneg (by positivity) (sum_nonneg fun j _ => by
      simp only [hη']
      split_ifs <;> norm_num)
  obtain ⟨A, hA, hdata⟩ := eventually_data (μx := μx) (μw := μw) (κ := κ) hα hn hmn hμx hμw
  obtain ⟨bs, m, D, b, M, hb1, hM, hbs, hm, -, hc, hx, -⟩ :=
    exists_lasso_limits hα hn hmn hμx hμw hw ha hτ hfix hcontr hlam
  have hb0 : 0 ≤ b := ge_of_tendsto' hbs fun t =>
    ge_of_tendsto (hc t) (Eventually.of_forall (hc0 t))
  obtain ⟨q, hbq, hq1⟩ := exists_between hb1
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1
    ((hbs.eventually_lt_const hbq).and (hm.eventually_le_const (lt_add_one M)))
  have hcq : ∀ t ≥ t₀, ∀ᶠ s : 𝕊 in 𝕃, |𝐜[s, η, η', t]| ≤ q := fun t ht => by
    filter_upwards [(hc t).eventually_lt_const (ht₀ t ht).1] with s hs
    rw [abs_of_nonneg (hc0 t s)]
    exact hs.le
  have hxM : ∀ t ≥ t₀, ∀ᶠ s : 𝕊 in 𝕃, ‖𝐱[s, η, η', t + 1]‖ / √𝐧[s] ≤ M + 2 := fun t ht =>
    (hx t).eventually_le_const (by linarith [(ht₀ t ht).2])
  obtain ⟨B, hB0, hB⟩ := exists_eventually_residual_le hα hLip hη'1 hA.le
    (show 0 ≤ M + 2 by linarith) (hb0.trans hbq.le) hq1 hdata hcq hxM
  exact ⟨B, hB0, eventually_atTop.2 ⟨t₀, hB⟩⟩

/-- The increments of the residual, in root mean square per measurement, are eventually small on
asymptotically likely events. -/
theorem eventually_residual_increment_lt (hα : 0 < α)
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R) (hw : 0 < ∫ x, x ^ 2 ∂μw)
    {a τ : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ)
    (hfix : ∫ x, x ^ 2 ∂μw + α * ∫ x, ∫ z, (softThreshold (a * τ) (x + τ * z) - x) ^ 2
      ∂gaussianReal 0 1 ∂μx = τ ^ 2)
    (hcontr : α * (μx.prod (gaussianReal 0 1)).real {q | a * τ ≤ |q.1 + τ * q.2|} < 1)
    {lam : ℕ → ℝ} (hlam : ∀ t, lam t = a * √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α
      (fun t => softThreshold (lam t)) t))
    {δ : ℝ} (hδ : 0 < δ) :
    letI η := fun t => softThreshold (lam t)
    letI η' := fun t (x : ℝ) => if lam t < |x| then (1 : ℝ) else 0
    ∀ᶠ t in atTop, ∀ᶠ s : 𝕊 in 𝕃,
      ‖𝐳[s, η, η', t + 1] - 𝐳[s, η, η', t]‖ / √𝐧[s] < δ := by
  classical
  set η : ℕ → ℝ → ℝ := fun u => softThreshold (lam u) with hη
  set η' : ℕ → ℝ → ℝ := fun u x => if lam u < |x| then (1 : ℝ) else 0 with hη'
  have hc0 (t : ℕ) (s : 𝕊) : 0 ≤ 𝐜[s, η, η', t] :=
    mul_nonneg (by positivity) (sum_nonneg fun j _ => by
      simp only [hη']
      split_ifs <;> norm_num)
  obtain ⟨A, hA, hdata⟩ := eventually_data (μx := μx) (μw := μw) (κ := κ) hα hn hmn hμx hμw
  obtain ⟨bs, m, D, b, M, hb1, -, hbs, -, hD0, hc, -, hdx⟩ :=
    exists_lasso_limits hα hn hmn hμx hμw hw ha hτ hfix hcontr hlam
  have hb0 : 0 ≤ b := ge_of_tendsto' hbs fun t =>
    ge_of_tendsto (hc t) (Eventually.of_forall (hc0 t))
  obtain ⟨q, hbq, hq1⟩ := exists_between hb1
  have hq0 : 0 ≤ q := hb0.trans hbq.le
  obtain ⟨B, hB0, hBev⟩ :=
    exists_eventually_norm_residual_le hα hn hmn hμx hμw hw ha hτ hfix hcontr hlam
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 ((hbs.eventually_lt_const hbq).and hBev)
  have hcq : ∀ t ≥ t₀, ∀ᶠ s : 𝕊 in 𝕃, |𝐜[s, η, η', t]| ≤ q := fun t ht => by
    filter_upwards [(hc t).eventually_lt_const (ht₀ t ht).1] with s hs
    rw [abs_of_nonneg (hc0 t s)]
    exact hs.le
  have hB : ∀ t ≥ t₀, ∀ᶠ s : 𝕊 in 𝕃, ‖𝐳[s, η, η', t]‖ / √𝐧[s] ≤ B := fun t ht => (ht₀ t ht).2
  have hD0' (t : ℕ) : 0 ≤ D t := ge_of_tendsto' (hdx t) fun s => by positivity
  have hres := Filter.eventually_eventually_lt_of_le_mul_add (F := 𝕃) (B := 2 * B) (ε := δ)
    (d := fun k s => ‖𝐳[s, η, η', t₀ + k + 1] - 𝐳[s, η, η', t₀ + k]‖ / √𝐧[s])
    (e := fun k : ℕ => A * (D (t₀ + k) + 1 / (k + 1)) +
      (|bs (t₀ + k + 1) - bs (t₀ + k)| + 2 * (1 / (k + 1))) * B)
    hq0 hq1 (fun k => by have := hD0' (t₀ + k); positivity)
    (tendsto_residual_error (A := A) (B := B) t₀ hD0 hbs) ?_
    (fun k => eventually_residual_step (b₀ := bs (t₀ + k)) (b₁ := bs (t₀ + k + 1))
      (D := D (t₀ + k)) (u := 1 / (k + 1)) hα hA.le (by positivity) hdata
      (hB (t₀ + k) (Nat.le_add_right _ _)) (hcq (t₀ + k + 1) (by omega)) (hc (t₀ + k))
      (hc (t₀ + k + 1)) (hdx (t₀ + k))) hδ
  · obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hres
    filter_upwards [eventually_ge_atTop (t₀ + k₀)] with t ht
    have h := hk₀ (t - t₀) (by omega)
    rwa [show t₀ + (t - t₀) = t by omega] at h
  · filter_upwards [hB t₀ le_rfl, hB (t₀ + 1) (by omega)] with s h0 h1
    refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (Real.sqrt_nonneg _)).trans ?_
    rw [add_div, two_mul]
    exact add_le_add h1 h0

/-- **The residual of the calibrated lasso iteration stops moving** (Bayati and Montanari, lasso
risk, Lemma 4.3). With thresholds `a τ_t`, where `τ > 0` solves the state evolution equation and
`α P(a τ ≤ |X + τ Z|) < 1`, the mean squared difference of two successive residuals tends to `0`
in probability as the size of the instance and then the time grow. -/
theorem eventually_tendsto_measureReal_csAmp_residual_increment (hα : 0 < α)
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R) (hw : 0 < ∫ x, x ^ 2 ∂μw)
    {a τ : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ)
    (hfix : ∫ x, x ^ 2 ∂μw + α * ∫ x, ∫ z, (softThreshold (a * τ) (x + τ * z) - x) ^ 2
      ∂gaussianReal 0 1 ∂μx = τ ^ 2)
    (hcontr : α * (μx.prod (gaussianReal 0 1)).real {q | a * τ ≤ |q.1 + τ * q.2|} < 1)
    {lam : ℕ → ℝ} (hlam : ∀ t, lam t = a * √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α
      (fun t => softThreshold (lam t)) t))
    {ε : ℝ} (hε : 0 < ε) :
    letI η := fun t => softThreshold (lam t)
    letI η' := fun t (x : ℝ) => if lam t < |x| then (1 : ℝ) else 0
    letI W := fun (N : ℕ) (ξ : EuclideanSpace ℝ (ι N × κ N)) =>
      Matrix.of fun i j => ξ (i, j) / √(Fintype.card (ι N))
    ∀ᶠ t in atTop, Tendsto (fun N => (((Measure.pi fun _ : ι N => μw).prod
        (Measure.pi fun _ : κ N => μx)).prod
          (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ε ≤ (Fintype.card (ι N) : ℝ)⁻¹ *
          ∑ i, ((csAmp (W N p.2) (W N p.2 *ᵥ p.1.2 + p.1.1) η η' (t + 2)).2 i -
            (csAmp (W N p.2) (W N p.2 *ᵥ p.1.2 + p.1.1) η η' (t + 1)).2 i) ^ 2}) atTop (𝓝 0) := by
  classical
  set η : ℕ → ℝ → ℝ := fun u => softThreshold (lam u) with hη
  set η' : ℕ → ℝ → ℝ := fun u x => if lam u < |x| then (1 : ℝ) else 0 with hη'
  set L := asymptoticallyLikely atTop ℙ with hL
  set d := fun (t : ℕ) (s : Σ N, ((ι N → ℝ) × (κ N → ℝ)) × EuclideanSpace ℝ (ι N × κ N)) =>
    ‖WithLp.toLp 2 (csAmp 𝐖[s.1, s.2] 𝐲[s.1, s.2] η η' (t + 1)).2 -
      WithLp.toLp 2 (csAmp 𝐖[s.1, s.2] 𝐲[s.1, s.2] η η' t).2‖ / √(Fintype.card (ι s.1)) with hd
  have key : ∀ δ > 0, ∀ᶠ t in atTop, ∀ᶠ s in L, d t s < δ := fun δ hδ =>
    eventually_residual_increment_lt hα hn hmn hμx hμw hw ha hτ hfix hcontr hlam hδ
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (key _ (Real.sqrt_pos.2 hε))] with t ht
  rw [eventually_asymptoticallyLikely_iff_measureReal] at ht
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun N => ?_) ht
  refine measureReal_mono fun p hp h => ?_
  refine (show ε ≤ _ from hp).not_gt ?_
  simp only [hd] at h
  rw [Real.lt_sqrt (by positivity), div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    EuclideanSpace.norm_sq_eq] at h
  simpa only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, inv_mul_eq_div] using h

end ProbabilityTheory
