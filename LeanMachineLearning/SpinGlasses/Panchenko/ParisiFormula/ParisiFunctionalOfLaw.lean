/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OverlapLawFunctional
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathWeights
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathFunctionalSemicontinuity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathVariance
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeStepPath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePath
public import TauCeti.Probability.Quantile
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.MonotoneLawConvergence
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.OverlapLawExistence
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRefinement
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# The Parisi functional of a general order parameter

The Parisi functional of the Sherrington-Kirkpatrick model and of the mixed `p`-spin models is
defined for order parameters with finite support. This file extends it to all laws `μ` on `[0, 1]`
by the formula
`V(Cz ∘ q) - (Cy 1 - ∫ Cy dμ) / 2`,
where `q` is the quantile function of `μ` and `V` is the value of the recursion at a monotone path
with the total variance `Cz 1`. The levels of the Parisi functional start at the variance `Cz 0`. In
the formula for `V` the root variable of the variance `Cz 0` is one more level with the weight `0`.

The terminal function `f` of the recursion is arbitrary. For `f = log 2 cosh` the formula gives the
Parisi functional. For `Cz x = x` and `Cy = 0` it gives the value `V_f(q)` in the variational
formula of the perceptron.

## Main declarations

* `SpinGlasses.parisiFunctionalOfLaw`: the functional of a law.
* `SpinGlasses.parisiFunctionalOfLaw_eq_of_map_eq`: the quantile function can be replaced by any
  monotone path with the law `μ`.
* `SpinGlasses.continuous_parisiFunctionalOfLaw`: the functional is continuous for the weak
  topology.
* `SpinGlasses.parisiFunctionalOfLaw_eq_integral_parisiRecursion_sub`: the value at a discrete law,
  for a Lipschitz terminal function; `SpinGlasses.parisiFunctionalOfLaw_eq_parisiFunctional` is the
  case of the Parisi functional.
* `SpinGlasses.IsStepPath.parisiFunctionalOfLaw_eq`: the value at the law of a step path.
* `SpinGlasses.isLeast_parisiInfimum`: the infimum over the discrete order parameters is the
  smallest value on all laws.
* `SpinGlasses.existsUnique_continuousMap_parisiFunctional`: Lemma 3.4, the Parisi functional has
  exactly one continuous extension.
* `SpinGlasses.parisiFunctionalOfLaw_eq_of_map_apply_zero_one_eq`: the value in terms of the law of
  the overlap array.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set
open scoped NNReal

namespace SpinGlasses

variable {f Cz Cy : ℝ → ℝ} {r : ℕ} {ζ q : ℕ → ℝ}

/-- A nondecreasing function `C` with `0 ≤ C 0` maps monotone paths to monotone paths. -/
theorem IsMonotonePath.comp_monotoneOn {C p : ℝ → ℝ} {T : ℝ} (hp : IsMonotonePath T p)
    (hC : MonotoneOn C (Icc 0 T)) (h0 : 0 ≤ C 0) : IsMonotonePath (C T) fun u => C (p u) where
  monotoneOn := fun u hu v hv huv => hC (hp.mem_Icc u hu) (hp.mem_Icc v hv)
    (hp.monotoneOn hu hv huv)
  mem_Icc := fun u hu => by
    have h := hp.mem_Icc u hu
    exact ⟨h0.trans (hC ⟨le_rfl, hp.nonneg_total⟩ h h.1), hC h ⟨hp.nonneg_total, le_rfl⟩ h.2⟩

/-- Summation by parts for the values `a` and the increments of `P`. -/
private theorem sum_increment_mul_eq (P a : ℕ → ℝ) (r : ℕ) :
    ∑ p ∈ Finset.range (r + 1), (P (p + 1) - P p) * a p =
      P (r + 1) * a r - P 0 * a 0 - ∑ p ∈ Finset.range r, P (p + 1) * (a (p + 1) - a p) := by
  induction r with
  | zero => simp [sub_mul]
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ r]
    ring

/-- The second term of the Parisi functional is an integral over the step path of the cascade. -/
private theorem sum_mul_sub_eq_sub_integral
    (hstep : IsStepPath (r + 1) cascadePartition[r, ζ] fun i => q (i - 1)) :
    ∑ p ∈ Finset.range r, ζ p * (Cy (q (p + 1)) - Cy (q p)) = Cy (q r) - ∫ u in (0 : ℝ)..1,
      Cy (stepPath (r + 1) cascadePartition[r, ζ] (fun i => q (i - 1)) u) := by
  have h4 := sum_increment_mul_eq cascadePartition[r, ζ] (fun p => Cy (q p)) r
  have h5 : ∑ p ∈ Finset.range r, cascadePartition[r, ζ] (p + 1) *
      (Cy (q (p + 1)) - Cy (q p)) = ∑ p ∈ Finset.range r, ζ p * (Cy (q (p + 1)) - Cy (q p)) :=
    Finset.sum_congr rfl fun p hp => by
      simp [Nat.succ_le_of_lt (Finset.mem_range.1 hp)]
  rw [h5] at h4
  rw [(hstep.integral_comp_eq_sum Cy).trans h4, hstep.weight_last, hstep.weight_zero]
  ring

/-- **The Parisi functional of a discrete order parameter as a value at a path,** for a Lipschitz
terminal function `f`. The order parameter is the step path of the cascade with the parameters `ζ`
and `q`. The root variable, with the variance `Cz 0`, is a level with the weight `0`. -/
theorem integral_parisiRecursion_sub_eq_monotonePathRecursion_sub {K : ℝ≥0}
    (hf : LipschitzWith K f) (Cy : ℝ → ℝ) (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0)
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Iio r))
    (hq : MonotoneOn q (Iic r)) (hq0 : q 0 = 0) (hqr : q r = 1) :
    ∫ x, parisiRecursion f r ζ (fun p => √(Cz (q (p + 1)) - Cz (q p))) (√(Cz (q 0)) * x)
          ∂gaussianReal 0 1 -
        (∑ p ∈ Finset.range r, ζ p * (Cy (q (p + 1)) - Cy (q p))) / 2 =
      monotonePathRecursion f (Cz 1)
          (fun u => Cz (stepPath (r + 1) cascadePartition[r, ζ] (fun i => q (i - 1)) u)) -
        (Cy 1 - ∫ u in (0 : ℝ)..1,
          Cy (stepPath (r + 1) cascadePartition[r, ζ] (fun i => q (i - 1)) u)) / 2 := by
  have hstep := isStepPath_cascade hζ0 hζ1 hmono hq hq0
  set τ : ℕ → ℝ := fun p => if p = 0 then 0 else Cz (q (p - 1)) with hτd
  have hstep' : IsStepPath (r + 1) cascadePartition[r, ζ] τ :=
    hstep.comp_monotoneOn (by simpa [hqr] using hzm) hz0
  have h1 := parisiRecursion_eq_monotonePathRecursion (r := r + 1) (τ := τ)
    (ζ := cascadePartition[r, ζ]) hf
    (fun p hp => ⟨hstep.weight_nonneg hp.le, hstep.weight_le_one hp.le⟩)
    (hstep.strictMonoOn_weight.monotoneOn.mono fun _ hp => mem_Iic.2 (le_of_lt hp))
    hstep'.monotoneOn_value (by simp [hτd])
  have hlast : τ (r + 1) = Cz 1 := by simp [hτd, hqr]
  have h2 : ∫ x, parisiRecursion f r ζ
      (fun p => √(Cz (q (p + 1)) - Cz (q p))) (√(Cz (q 0)) * x) ∂gaussianReal 0 1 =
        parisiRecursion f (r + 1) cascadePartition[r, ζ] (fun p => √(τ (p + 1) - τ p)) 0 := by
    rw [parisiRecursion_succ, ite_eq_left rfl, logMeanExp_zero]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [show 0 + √(τ (0 + 1) - τ 0) * x = √(Cz (q 0)) * x by simp [hτd]]
    refine congrFun (parisiRecursion_congr _ (fun p hp => ?_) fun p _ => ?_) _
    · simp [Nat.succ_le_of_lt hp]
    · simp [hτd]
  rw [h2, h1, hlast]
  congr 1
  · refine monotonePathRecursion_congr_ae hf.continuous.measurable hf.isBigO_one_add_abs
      (hlast ▸ isMonotonePath_sum_ite hstep'.monotoneOn_value (by simp [hτd]) _)
      ((hstep.isMonotonePath (by simp [hqr])).comp_monotoneOn hzm hz0)
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => ?_)
    exact hstep.stepPath_eq_comp hstep' (fun i _ => ite_eq_right i.succ_ne_zero) ⟨hu.1.le, hu.2⟩
  · rw [sum_mul_sub_eq_sub_integral hstep, hqr]

/-- The integral of a continuous function along a monotone path is an integral for the law of the
path. -/
theorem IsMonotonePath.integral_comp_eq_integral {C q : ℝ → ℝ} (hq : IsMonotonePath 1 q)
    (hC : ContinuousOn C (Icc 0 1)) {μ : Measure (Icc (0 : ℝ) 1)}
    (hμ : (volume.restrict (Ioo (0 : ℝ) 1)).map q = μ.map (↑)) :
    ∫ u in (0 : ℝ)..1, C (q u) = ∫ x, C x ∂μ := by
  have hm : AEStronglyMeasurable C (μ.map (↑)) := by
    have h1 := hC.aestronglyMeasurable (μ :=
      μ.map (↑)) measurableSet_Icc
    rwa [Measure.restrict_eq_self_of_ae_mem ((ae_map_iff measurable_subtypeVal.aemeasurable
      measurableSet_Icc).2 (ae_of_all _ fun x => x.property))] at h1
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_map measurable_subtypeVal.aemeasurable hm, ← hμ]
  exact (integral_map hq.aemeasurable (hμ ▸ hm)).symm

/-- The quantile function of a law on `[0, 1]` is a monotone path. -/
theorem isMonotonePath_quantile (μ : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ] :
    IsMonotonePath 1 (μ.map (↑)).quantile := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) measurable_subtypeVal.aemeasurable).2
    inferInstance
  exact ⟨Measure.monotoneOn_quantile _, fun u hu => ordConnected_Icc.quantile_mem
    ((ae_map_iff measurable_subtypeVal.aemeasurable measurableSet_Icc).2
      (ae_of_all _ fun x => x.property)) hu.1 hu.2⟩

/-- The law of the quantile function of a law on `[0, 1]`. -/
theorem map_quantile_subtypeVal (μ : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ] :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (μ.map (↑)).quantile = μ.map (↑) :=
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) measurable_subtypeVal.aemeasurable).2
    inferInstance
  Measure.map_quantile_volume_Ioo _

/-- **The Parisi functional of a law** `μ` on `[0, 1]`, for the terminal function `f` and for the
functions `Cz` and `Cy` of the model. It is the value of the recursion at the path `Cz ∘ q` with the
total variance `Cz 1`, where `q` is the quantile function of `μ`, minus `(Cy 1 - ∫ Cy dμ) / 2`. -/
noncomputable def parisiFunctionalOfLaw (f Cz Cy : ℝ → ℝ) (μ : Measure (Icc (0 : ℝ) 1)) : ℝ :=
  monotonePathRecursion f (Cz 1) (fun u => Cz ((μ.map (↑)).quantile u)) -
    (Cy 1 - ∫ x, Cy x ∂μ) / 2

theorem parisiFunctionalOfLaw_def (f Cz Cy : ℝ → ℝ) (μ : Measure (Icc (0 : ℝ) 1)) :
    parisiFunctionalOfLaw f Cz Cy μ =
      monotonePathRecursion f (Cz 1) (fun u => Cz ((μ.map (↑)).quantile u)) -
        (Cy 1 - ∫ x, Cy x ∂μ) / 2 := rfl

/-- **The Parisi functional of a law at any monotone path with this law.** -/
theorem parisiFunctionalOfLaw_eq_of_map_eq (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0) (Cy : ℝ → ℝ) {q : ℝ → ℝ}
    (hq : IsMonotonePath 1 q) {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : (volume.restrict (Ioo (0 : ℝ) 1)).map q = μ.map (↑)) :
    parisiFunctionalOfLaw f Cz Cy μ =
      monotonePathRecursion f (Cz 1) (fun u => Cz (q u)) - (Cy 1 - ∫ x, Cy x ∂μ) / 2 := by
  have h := isMonotonePath_quantile μ
  rw [parisiFunctionalOfLaw_def, monotonePathRecursion_congr_ae hf hO (h.comp_monotoneOn hzm hz0)
    (hq.comp_monotoneOn hzm hz0) ((ae_eq_of_monotoneOn_of_map_eq h.aemeasurable hq.aemeasurable
      (ae_restrict_mem measurableSet_Ioo) h.monotoneOn hq.monotoneOn
        ((map_quantile_subtypeVal μ).trans hμ.symm)).fun_comp Cz)]

/-- **The Parisi functional of a law is continuous** for the weak topology. -/
theorem continuous_parisiFunctionalOfLaw (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hCz : ContinuousOn Cz (Icc 0 1)) (hCy : ContinuousOn Cy (Icc 0 1))
    (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0) :
    Continuous fun μ : ProbabilityMeasure (Icc (0 : ℝ) 1) => parisiFunctionalOfLaw f Cz Cy μ := by
  refine continuous_iff_seqContinuous.2 fun μ μ' hμ => ?_
  have hpath (μ : ProbabilityMeasure (Icc (0 : ℝ) 1)) :=
    isMonotonePath_quantile (μ : Measure (Icc (0 : ℝ) 1))
  have hlim := ae_tendsto_of_monotoneOn_of_tendsto_map
    (ν := fun n => (μ n).map ((↑) : Icc (0 : ℝ) 1 → ℝ)) (ν' := μ'.map ((↑) : Icc (0 : ℝ) 1 → ℝ))
    (fun n => (hpath (μ n)).monotoneOn) (hpath μ').monotoneOn
    (fun n => (map_quantile_subtypeVal (μ n : Measure (Icc (0 : ℝ) 1))).symm)
    (map_quantile_subtypeVal (μ' : Measure (Icc (0 : ℝ) 1))).symm
    (((ProbabilityMeasure.continuous_map continuous_subtypeVal).tendsto μ').comp hμ)
  refine (isPathContinuous_monotonePathRecursion hf hO (Cz 1)
    (fun n => (hpath (μ n)).comp_monotoneOn hzm hz0) ((hpath μ').comp_monotoneOn hzm hz0) ?_).sub
      ((tendsto_const_nhds.sub ?_).div_const 2)
  · filter_upwards [hlim, ae_restrict_mem measurableSet_Ioo] with u hu hu'
    exact (hCz _ ((hpath μ').mem_Icc u hu')).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hu, .of_forall fun n => (hpath (μ n)).mem_Icc u hu'⟩)
  · exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ
      (BoundedContinuousFunction.mkOfCompact ⟨_, hCy.domRestrict⟩)

/-- **The value at a discrete order parameter,** for a Lipschitz terminal function `f`. -/
theorem parisiFunctionalOfLaw_eq_integral_parisiRecursion_sub {K : ℝ≥0} (hf : LipschitzWith K f)
    (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0) (hCy : ContinuousOn Cy (Icc 0 1))
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Iio r))
    (hq : MonotoneOn q (Iic r)) (hq0 : q 0 = 0) (hqr : q r = 1)
    {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : μ.map (↑) = Measure.sum fun p : Fin (r + 1) => ENNReal.ofReal
      ((if p.val < r then ζ p.val else 1) - (if p.val = 0 then 0 else ζ (p.val - 1))) •
        Measure.dirac (q p)) :
    parisiFunctionalOfLaw f Cz Cy μ =
      ∫ x, parisiRecursion f r ζ (fun p => √(Cz (q (p + 1)) - Cz (q p))) (√(Cz (q 0)) * x)
          ∂gaussianReal 0 1 -
        (∑ p ∈ Finset.range r, ζ p * (Cy (q (p + 1)) - Cy (q p))) / 2 := by
  have hpath := (isStepPath_cascade hζ0 hζ1 hmono hq hq0).isMonotonePath
    (T := 1) (by simp [hqr])
  have hlaw := (map_stepPath_cascade hζ0 hζ1 hmono hq hq0).trans hμ.symm
  rw [parisiFunctionalOfLaw_eq_of_map_eq hf.continuous.measurable hf.isBigO_one_add_abs hzm hz0 Cy
    hpath hlaw, integral_parisiRecursion_sub_eq_monotonePathRecursion_sub hf Cy hzm hz0 hζ0 hζ1
      hmono hq hq0 hqr, hpath.integral_comp_eq_integral hCy hlaw]

/-- **The value at a discrete order parameter** is the Parisi functional. -/
theorem parisiFunctionalOfLaw_eq_parisiFunctional (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0)
    (hCy : ContinuousOn Cy (Icc 0 1)) (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Iio r)) (hq : MonotoneOn q (Iic r)) (hq0 : q 0 = 0) (hqr : q r = 1)
    {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : μ.map (↑) = Measure.sum fun p : Fin (r + 1) => ENNReal.ofReal
      ((if p.val < r then ζ p.val else 1) - (if p.val = 0 then 0 else ζ (p.val - 1))) •
        Measure.dirac (q p)) :
    parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x)) Cz Cy μ =
      parisiFunctional Cz Cy r ζ q :=
  parisiFunctionalOfLaw_eq_integral_parisiRecursion_sub Real.lipschitzWith_log_two_mul_cosh hzm hz0
    hCy hζ0 hζ1 hmono hq hq0 hqr hμ

/-- **The value at the law of a step path** `q`, in terms of the recursion at the image of the path
under `Cz`. -/
theorem IsStepPath.parisiFunctionalOfLaw_eq (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0) (hCy : ContinuousOn Cy (Icc 0 1)) {k : ℕ}
    (h : IsStepPath k ζ q) (hq : q k ≤ 1) {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : μ.map (↑) = ∑ p ∈ Finset.range k,
      ENNReal.ofReal (ζ (p + 1) - ζ p) • Measure.dirac (q (p + 1))) :
    parisiFunctionalOfLaw f Cz Cy μ =
      stepPathRecursion f (Cz 1) k ζ (fun p => if p = 0 then 0 else Cz (q p)) -
        (Cy 1 - ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * Cy (q (p + 1))) / 2 := by
  have hpath := h.isMonotonePath hq
  have hlaw := h.map_stepPath.trans hμ.symm
  have h' := h.comp_monotoneOn (hzm.mono (Icc_subset_Icc_right hq)) hz0
  have hk : (fun p => if p = 0 then 0 else Cz (q p)) k ≤ Cz 1 := by
    dsimp only
    rw [ite_eq_right (Nat.one_le_iff_ne_zero.1 h.one_le)]
    exact hzm ⟨h.value_nonneg le_rfl, hq⟩ (right_mem_Icc.2 zero_le_one) hq
  have hrec := (monotonePathRecursion_congr_ae hf hO (hpath.comp_monotoneOn hzm hz0)
    (h'.isMonotonePath hk) ((ae_restrict_mem measurableSet_Ioo).mono fun u hu =>
      (h.stepPath_eq_comp h' (fun i _ => ite_eq_right i.succ_ne_zero) ⟨hu.1.le, hu.2⟩).symm)).trans
        (monotonePathRecursion_stepPath hf hO h' hk)
  rw [parisiFunctionalOfLaw_eq_of_map_eq hf hO hzm hz0 Cy hpath hlaw,
    ← hpath.integral_comp_eq_integral hCy hlaw, h.integral_comp_eq_sum, hrec]

/-- Every law on `[0, 1]` is a limit of discrete order parameters. -/
theorem exists_tendsto_discrete_order_parameter (μ : ProbabilityMeasure (Icc (0 : ℝ) 1)) :
    ∃ μ' : ℕ → ProbabilityMeasure (Icc (0 : ℝ) 1), Tendsto μ' atTop (𝓝 μ) ∧
      ∀ n, ∃ (r : ℕ) (ζ q : ℕ → ℝ), (∀ p < r, 0 < ζ p) ∧ (∀ p < r, ζ p < 1) ∧
        StrictMonoOn ζ (Iio r) ∧ StrictMonoOn q (Iic r) ∧ q 0 = 0 ∧ q r = 1 ∧
        (μ' n : Measure (Icc (0 : ℝ) 1)).map (↑) = Measure.sum (fun p : Fin (r + 1) =>
          ENNReal.ofReal
            ((if p.val < r then ζ p.val else 1) - (if p.val = 0 then 0 else ζ (p.val - 1))) •
              Measure.dirac (q p)) := by
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_isGhirlandaGuerraOverlapLaw 1
  obtain ⟨Γ', hΓ', h⟩ := exists_tendsto_cascade_overlapLaw (Ψ μ).property
  refine ⟨fun n => Ψ.symm ⟨Γ' n, (h n).1⟩, ?_, fun n => ?_⟩
  · have h1 : Tendsto (fun n => Ψ.symm ⟨Γ' n, (h n).1⟩) atTop
        (𝓝 (Ψ.symm ⟨(Ψ μ : ProbabilityMeasure (ℕ → ℕ → ℝ)), (Ψ μ).property⟩)) :=
      (Ψ.symm.continuous.tendsto _).comp (tendsto_subtype_rng.2 hΓ')
    rwa [Subtype.coe_eta, Ψ.symm_apply_apply] at h1
  · obtain ⟨r, ζ, q, hζ0, hζ1, hmono, hq, hq0, hqr, h01⟩ := (h n).2
    refine ⟨r, ζ, q, hζ0, hζ1, hmono, hq, hq0, hqr, ?_⟩
    rw [← h01, ← ProbabilityMeasure.toMeasure_map, ← hΨ, Ψ.apply_symm_apply]
    rfl

/-- Every monotone path with values in `[0, 1]` has the law of a probability measure on `[0, 1]`. -/
theorem IsMonotonePath.exists_probabilityMeasure_map_eq {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) :
    ∃ μ : ProbabilityMeasure (Icc (0 : ℝ) 1), (μ : Measure (Icc (0 : ℝ) 1)).map (↑) =
      (volume.restrict (Ioo (0 : ℝ) 1)).map p := by
  have h := map_comap_subtypeVal (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
    ((volume.restrict (Ioo (0 : ℝ) 1)).map p)
  rw [Measure.restrict_eq_self_of_ae_mem hp.ae_map_mem_Icc] at h
  have hprob := hp.isProbabilityMeasure_map
  rw [← h, Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable] at hprob
  exact ⟨⟨_, hprob⟩, h⟩

/-- **The infimum of the Parisi functional is attained by a law on `[0, 1]`.** The number
`parisiInfimum`, the infimum over the discrete order parameters, is the smallest value of the Parisi
functional on the laws on `[0, 1]`. -/
theorem isLeast_parisiInfimum (hCz : ContinuousOn Cz (Icc 0 1)) (hCy : ContinuousOn Cy (Icc 0 1))
    (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0) :
    IsLeast (range fun μ : ProbabilityMeasure (Icc (0 : ℝ) 1) =>
      parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x)) Cz Cy μ)
        (parisiInfimum Cz Cy) := by
  have hF := continuous_parisiFunctionalOfLaw
    Real.lipschitzWith_log_two_mul_cosh.continuous.measurable
    Real.lipschitzWith_log_two_mul_cosh.isBigO_one_add_abs hCz hCy hzm hz0
  have : Nonempty (ProbabilityMeasure (Icc (0 : ℝ) 1)) := ⟨⟨Measure.dirac 0, inferInstance⟩⟩
  obtain ⟨μ, -, hμ⟩ := isCompact_univ.exists_isMinOn univ_nonempty hF.continuousOn
  -- the values at the discrete order parameters are values of the functional
  have hle : ∀ x ∈ {x | ∃ (r : ℕ) (ζ q : ℕ → ℝ), (∀ p < r, 0 < ζ p) ∧ (∀ p < r, ζ p < 1) ∧
      StrictMonoOn ζ (Iio r) ∧ StrictMonoOn q (Iic r) ∧ q 0 = 0 ∧ q r = 1 ∧
      x = parisiFunctional Cz Cy r ζ q},
      parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x)) Cz Cy μ ≤ x := by
    rintro x ⟨r, ζ, q, hζ0, hζ1, hmono, hq, hq0, hqr, rfl⟩
    obtain ⟨ν, hν⟩ := ((isStepPath_cascade hζ0 hζ1 hmono hq.monotoneOn hq0).isMonotonePath
      (T := 1) (by simp [hqr])).exists_probabilityMeasure_map_eq
    rw [← parisiFunctionalOfLaw_eq_parisiFunctional hzm hz0 hCy hζ0 hζ1 hmono hq.monotoneOn hq0 hqr
      (hν.trans (map_stepPath_cascade hζ0 hζ1 hmono hq.monotoneOn hq0))]
    exact hμ (mem_univ ν)
  have hinf (ν : ProbabilityMeasure (Icc (0 : ℝ) 1)) : parisiInfimum Cz Cy ≤
      parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x)) Cz Cy ν := by
    obtain ⟨ν', hν', h⟩ := exists_tendsto_discrete_order_parameter ν
    refine ge_of_tendsto' ((hF.tendsto ν).comp hν') fun n => ?_
    obtain ⟨r, ζ, q, hζ0, hζ1, hmono, hq, hq0, hqr, h01⟩ := h n
    exact csInf_le ⟨_, hle⟩ ⟨r, ζ, q, hζ0, hζ1, hmono, hq, hq0, hqr,
      parisiFunctionalOfLaw_eq_parisiFunctional hzm hz0 hCy hζ0 hζ1 hmono hq.monotoneOn hq0 hqr h01⟩
  exact ⟨⟨μ, (le_csInf (nonempty_parisiFunctional _ _) hle).antisymm (hinf μ)⟩,
    forall_mem_range.2 hinf⟩

/-- **Lemma 3.4 (Panchenko): the Parisi functional of a general order parameter.**  The Parisi
functional, which is defined for laws on `[0, 1]` with finite support that contains `0` and `1`, has
exactly one continuous extension to the space of all laws on `[0, 1]` with the weak topology. So the
limit of `𝓟(ζⁿ)` for `ζⁿ → ζ` exists and does not depend on the sequence. -/
theorem existsUnique_continuousMap_parisiFunctional
    (hCz : ContinuousOn Cz (Icc 0 1)) (hCy : ContinuousOn Cy (Icc 0 1))
    (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0) :
    ∃! F : C(ProbabilityMeasure (Icc (0 : ℝ) 1), ℝ),
      ∀ {r : ℕ} {ζ q : ℕ → ℝ}, (∀ p < r, 0 < ζ p) → (∀ p < r, ζ p < 1) →
        StrictMonoOn ζ (Iio r) → MonotoneOn q (Iic r) → q 0 = 0 → q r = 1 →
        ∀ μ : ProbabilityMeasure (Icc (0 : ℝ) 1), ((μ : Measure (Icc (0 : ℝ) 1)).map (↑)) =
          Measure.sum (fun p : Fin (r + 1) => ENNReal.ofReal
            ((if p.val < r then ζ p.val else 1) - (if p.val = 0 then 0 else ζ (p.val - 1))) •
              Measure.dirac (q p)) → F μ = parisiFunctional Cz Cy r ζ q := by
  refine ⟨⟨_, continuous_parisiFunctionalOfLaw
    Real.lipschitzWith_log_two_mul_cosh.continuous.measurable
    Real.lipschitzWith_log_two_mul_cosh.isBigO_one_add_abs hCz hCy hzm
    hz0⟩, fun {r ζ q} hζ0 hζ1 hmono hq hq0 hqr μ hμ => parisiFunctionalOfLaw_eq_parisiFunctional
      hzm hz0 hCy hζ0 hζ1 hmono hq hq0 hqr hμ, fun F hF => ?_⟩
  ext μ
  obtain ⟨μ', hμ', h⟩ := exists_tendsto_discrete_order_parameter μ
  refine tendsto_nhds_unique ((F.continuous.tendsto μ).comp hμ')
    ((((continuous_parisiFunctionalOfLaw
      Real.lipschitzWith_log_two_mul_cosh.continuous.measurable
      Real.lipschitzWith_log_two_mul_cosh.isBigO_one_add_abs hCz hCy hzm
      hz0).tendsto μ).comp hμ').congr fun n => ?_)
  obtain ⟨r, ζ, q, hζ0, hζ1, hmono, hq, hq0, hqr, h01⟩ := h n
  exact (parisiFunctionalOfLaw_eq_parisiFunctional hzm hz0 hCy hζ0 hζ1 hmono
    hq.monotoneOn hq0 hqr h01).trans (hF hζ0 hζ1 hmono hq.monotoneOn hq0 hqr _ h01).symm

/-- **The Parisi functional of a law in terms of the overlap array** (Panchenko, Lemma 3.4). Let `Φ`
be a continuous function on the laws of infinite arrays that is equal to the Parisi functional at
the laws of the cascades. If the law `Γ` satisfies the Ghirlanda–Guerra identities and has the
marginal `μ`, then `Φ Γ` is the Parisi functional of `μ`. -/
theorem parisiFunctionalOfLaw_eq_of_map_apply_zero_one_eq
    (hCz : ContinuousOn Cz (Icc 0 1)) (hCy : ContinuousOn Cy (Icc 0 1))
    (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0)
    {Φ : C(ProbabilityMeasure (ℕ → ℕ → ℝ), ℝ)}
    (hΦ : ∀ {r : ℕ} {ζ q : ℕ → ℝ}, (∀ p < r, 0 < ζ p) → (∀ p < r, ζ p < 1) →
      StrictMonoOn ζ (Iio r) → MonotoneOn q (Iic r) → q 0 = 0 → q r = 1 →
      ∀ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ),
        IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) →
        ((Γ : Measure (ℕ → ℕ → ℝ)).map fun R => R 0 1) =
          Measure.sum (fun p : Fin (r + 1) => ENNReal.ofReal
            ((if p.val < r then ζ p.val else 1) - (if p.val = 0 then 0 else ζ (p.val - 1))) •
              Measure.dirac (q p)) → Φ Γ = parisiFunctional Cz Cy r ζ q)
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    {μ : ProbabilityMeasure (Icc (0 : ℝ) 1)}
    (hμ : (μ : Measure (Icc (0 : ℝ) 1)).map (↑) =
      (Γ : Measure (ℕ → ℕ → ℝ)).map fun R => R 0 1) :
    parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x)) Cz Cy μ = Φ Γ := by
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_isGhirlandaGuerraOverlapLaw 1
  have hΨμ : Ψ μ = ⟨Γ, hΓ⟩ := Subtype.ext (ProbabilityMeasure.toMeasure_injective
    ((Ψ μ).property.eq_of_map_apply_zero_one_eq hΓ
      ((congrArg ProbabilityMeasure.toMeasure (hΨ μ)).trans hμ)))
  obtain ⟨Γ', hΓ', h⟩ := exists_tendsto_cascade_overlapLaw hΓ
  have hlim : Tendsto (fun n => Ψ.symm ⟨Γ' n, (h n).1⟩) atTop (𝓝 μ) := by
    rw [← Ψ.symm_apply_apply μ, hΨμ]
    exact (Ψ.symm.continuous.tendsto _).comp (tendsto_subtype_rng.2 hΓ')
  refine tendsto_nhds_unique (((continuous_parisiFunctionalOfLaw
    Real.lipschitzWith_log_two_mul_cosh.continuous.measurable
    Real.lipschitzWith_log_two_mul_cosh.isBigO_one_add_abs hCz hCy hzm hz0).tendsto μ).comp hlim)
    (((Φ.continuous.tendsto _).comp hΓ').congr fun n => ?_)
  obtain ⟨r, ζ, q, hζ0, hζ1, hmono, hq, hq0, hqr, h01⟩ := (h n).2
  refine (hΦ hζ0 hζ1 hmono hq.monotoneOn hq0 hqr _ (h n).1 h01).trans
    (parisiFunctionalOfLaw_eq_parisiFunctional hzm hz0 hCy hζ0 hζ1 hmono hq.monotoneOn hq0 hqr
      ?_).symm
  rw [← h01, ← ProbabilityMeasure.toMeasure_map, ← hΨ, Ψ.apply_symm_apply]
  rfl

end SpinGlasses
