/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.MeasureTheory.Function.TendstoInDistribution
public import TauCeti.Probability.BrownianMotion.Bridge.Standard
public import TauCeti.Statistics.Samples.KolmogorovSmirnov
import LeanMachineLearning.ForMathlib.Probability.EmpiricalDistributionDonsker

/-!
# The limit law of the Kolmogorov–Smirnov statistic

Let `F` be the distribution function of a probability measure on `ℝ`, and let `F_n` be the empirical
distribution function of `n` independent points. By Donsker's theorem `√n sup_t |F_n(t) - F(t)|`
converges in distribution to `sup_t |b(F(t))|`, where `b` is the standard Brownian bridge. If `F` is
continuous, the limit is `sup_{0 ≤ u ≤ 1} |b(u)|`, which does not depend on the measure. If `F` is
not continuous this can fail: for a point mass the statistic vanishes almost surely.

## Main results

* `ProbabilityTheory.tendstoInDistribution_sqrt_mul_ksStatistic`: the limit for every measure.
* `ProbabilityTheory.tendstoInDistribution_sqrt_mul_ksStatistic_of_continuous`: the limit for a
  continuous distribution function.
* `ProbabilityTheory.not_tendstoInDistribution_sqrt_mul_ksStatistic_dirac`: the second limit is
  false for a point mass.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.11.
-/

public section

open Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal unitInterval

namespace ProbabilityTheory

/-- **The limit law of the Kolmogorov–Smirnov statistic** (van Handel, Problem 7.11(d)): for every
probability measure on `ℝ` with distribution function `F`, `√n sup_t |F_n(t) - F(t)|` converges in
distribution to `sup_t |b(F(t))|`, where `b` is the standard Brownian bridge. -/
theorem tendstoInDistribution_sqrt_mul_ksStatistic (P : Measure ℝ) [IsProbabilityMeasure P] :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) => √n * P.ksStatistic x) atTop
      (fun b : C(I, ℝ) => ⨆ t : ℝ, |b ⟨cdf P t, cdf_nonneg P t, cdf_le_one P t⟩|)
      (fun n => Measure.pi fun _ : Fin n => P) standardBrownianBridgeMeasure := by
  let φ (t : ℝ) : I := ⟨cdf P t, cdf_nonneg P t, cdf_le_one P t⟩
  have hc := (lipschitzWith_ofCoeffs_continuousMap_comp φ).continuous
  have hnorm (n : ℕ) (x : Fin n → ℝ) :
      ‖empiricalProcess P (fun t => (Iic t).indicator (1 : ℝ → ℝ)) n x‖ =
        √n * P.ksStatistic x := by
    simp only [lp.norm_eq_ciSup, empiricalProcess_indicator_Iic_apply, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), P.ksStatistic_eq_iSup_real]
    exact (Real.mul_iSup_of_nonneg (Real.sqrt_nonneg _) _).symm
  have hlim (b : C(I, ℝ)) : ‖(lp.ofCoeffs ∞ fun t => b (φ t) : BoundedFn ℝ)‖ =
      ⨆ t : ℝ, |b (φ t)| := by
    simp only [lp.norm_eq_ciSup, ofCoeffs_continuousMap_comp_apply φ, Real.norm_eq_abs]
  have hmeas (n : ℕ) : AEMeasurable (fun x : Fin n → ℝ => √n * P.ksStatistic x)
      (Measure.pi fun _ : Fin n => P) := (P.measurable_ksStatistic.const_mul _).aemeasurable
  have := (isBrownianBridgeLaw_indicator_Iic P).isProbabilityMeasure
  have h := (tendstoInOuterDistribution_empiricalProcess_indicator_Iic P).tendstoInDistribution_comp
    continuous_norm (by simpa only [hnorm] using hmeas)
  simp only [hnorm] at h
  have hφ := (hc.norm).measurable
  simp only [hlim] at hφ
  refine h.congr_map hmeas hφ.aemeasurable (.of_forall fun n => rfl) ?_
  rw [Measure.map_id, Measure.map_map continuous_norm.measurable hc.measurable]
  exact congrArg (Measure.map · _) (funext hlim)

/-- **The limit law of the Kolmogorov–Smirnov statistic for a continuous distribution function**
(van Handel, Problem 7.11(d)): it is the law of the largest absolute value of the standard Brownian
bridge, for every measure. -/
theorem tendstoInDistribution_sqrt_mul_ksStatistic_of_continuous (P : Measure ℝ)
    [IsProbabilityMeasure P] (hP : Continuous (cdf P)) :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → ℝ) => √n * P.ksStatistic x) atTop
      (fun b : C(I, ℝ) => ‖b‖) (fun n => Measure.pi fun _ : Fin n => P)
      standardBrownianBridgeMeasure := by
  convert tendstoInDistribution_sqrt_mul_ksStatistic P using 2 with b
  have hbdd : BddAbove (range fun t : ℝ => |b ⟨cdf P t, cdf_nonneg P t, cdf_le_one P t⟩|) :=
    ⟨‖b‖, forall_mem_range.2 fun t => b.norm_coe_le_norm _⟩
  refine le_antisymm ?_ (ciSup_le fun t => b.norm_coe_le_norm _)
  have hdense : DenseRange fun t : ℝ => (⟨cdf P t, cdf_nonneg P t, cdf_le_one P t⟩ : I) := by
    refine fun u => closure_mono (s := Ioo (0 : I) 1) (fun v hv => ?_) ?_
    · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hP
        ((tendsto_cdf_atBot P).eventually_le_const (Subtype.coe_lt_coe.2 hv.1)).exists
        ((tendsto_cdf_atTop P).eventually_const_le (Subtype.coe_lt_coe.2 hv.2)).exists
      exact ⟨t, Subtype.ext ht⟩
    · rw [closure_Ioo zero_ne_one]
      exact ⟨unitInterval.nonneg', unitInterval.le_one'⟩
  refine (ContinuousMap.norm_le _ (Real.iSup_nonneg fun t => abs_nonneg _)).2 fun u => ?_
  exact hdense.induction_on (p := fun u => ‖b u‖ ≤ _) u
    (isClosed_le b.continuous.norm continuous_const) fun t => le_ciSup hbdd t

/-- For a point mass the Kolmogorov–Smirnov statistic does not converge to the largest absolute
value of the Brownian bridge: it vanishes almost surely. So the continuity of the distribution
function cannot be dropped, and the claim of van Handel, Problem 7.11(d), for every measure is
false. -/
theorem not_tendstoInDistribution_sqrt_mul_ksStatistic_dirac :
    ¬ TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) => √n * (Measure.dirac (0 : ℝ)).ksStatistic x) atTop
      (fun b : C(I, ℝ) => ‖b‖) (fun n => Measure.pi fun _ : Fin n => Measure.dirac (0 : ℝ))
      standardBrownianBridgeMeasure := by
  intro h
  have h' := tendstoInDistribution_sqrt_mul_ksStatistic (Measure.dirac 0)
  have heq := tendstoInDistribution_unique _ h h'
  have hcdf (t : ℝ) : cdf (Measure.dirac (0 : ℝ)) t = 0 ∨ cdf (Measure.dirac (0 : ℝ)) t = 1 := by
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    by_cases ht : (0 : ℝ) ∈ Iic t <;> simp [ht]
  have hsup : ∀ᵐ b ∂standardBrownianBridgeMeasure, (⨆ t : ℝ, |b ⟨cdf (Measure.dirac (0 : ℝ)) t,
      cdf_nonneg _ t, cdf_le_one _ t⟩|) = 0 := by
    filter_upwards [ae_eval_zero_standardBrownianBridgeMeasure,
      ae_eval_one_standardBrownianBridgeMeasure] with b h0 h1
    have hb (t : ℝ) : |b ⟨cdf (Measure.dirac (0 : ℝ)) t, cdf_nonneg _ t, cdf_le_one _ t⟩| = 0 := by
      rw [abs_eq_zero]
      rcases hcdf t with ht | ht
      · exact (congrArg b (Subtype.ext ht)).trans h0
      · exact (congrArg b (Subtype.ext ht)).trans h1
    simp only [hb, ciSup_const]
  have hnorm : ∀ᵐ b ∂standardBrownianBridgeMeasure, ‖b‖ = 0 :=
    ae_of_ae_map (p := (· = 0)) h.aemeasurable_limit <| heq ▸
      (ae_map_iff h'.aemeasurable_limit (measurableSet_singleton 0)).2 hsup
  -- the bridge at time `1 / 2` has a nondegenerate Gaussian law
  let u : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hu : ∀ᵐ b ∂standardBrownianBridgeMeasure, b u = 0 :=
    hnorm.mono fun b hb => by rw [norm_eq_zero.1 hb, zero_apply]
  have hvar := variance_eval_standardBrownianBridgeMeasure u
  rw [variance_congr hu, variance_eq_integral measurable_const.aemeasurable] at hvar
  norm_num [u] at hvar

end ProbabilityTheory
