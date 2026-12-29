/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFunctionalOfLaw
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConvexityInLaw
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StrictConvexityInLaw
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.MonotoneLawConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ConvexCombination
import Mathlib.Order.Monotone.Extension

/-!
# The Parisi functional is convex in the order parameter

The Parisi functional of a law `μ` on `[0, 1]` is `V(Cz ∘ q) - (Cy 1 - ∫ Cy dμ) / 2`, where `q` is
the quantile function of `μ` and `V` is the value of the recursion at a monotone path. The second
term is affine in `μ`, and `V` is convex in the law of the path. So the Parisi functional is convex.
For the Sherrington-Kirkpatrick model this is a theorem of Auffinger and Chen. Their proof uses a
stochastic control problem in continuous time. The proof here uses only the recursion with finitely
many levels.

If `Cz` is strictly increasing, then different laws give different laws of the paths `Cz ∘ q`, and
the convexity is strict.

## Main results

* `SpinGlasses.parisiFunctionalOfLaw_le_sum`: the convexity, for a convex Lipschitz terminal
  function.
* `SpinGlasses.parisiFunctionalOfLaw_lt_of_eq_add`: the strict convexity.

## References

* A. Auffinger, W.-K. Chen, *The Parisi formula has a unique minimizer*, 2015.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace SpinGlasses

variable {f Cz Cy : ℝ → ℝ} {D : ℝ≥0}

/-- The law of the path `u ↦ Cz (q u)`, where `q` is the quantile function of `ν`, is the image of
`ν` under every monotone extension `g` of `Cz`. -/
private theorem map_comp_quantile_eq {g : ℝ → ℝ} (hg : Monotone g) (hCg : EqOn Cz g (Icc 0 1))
    (ν : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure ν] :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u => Cz ((ν.map (↑)).quantile u)) =
      (ν.map (↑)).map g := by
  have hq := isMonotonePath_quantile ν
  refine Eq.trans ?_ (congrArg (Measure.map g) (map_quantile_subtypeVal ν))
  rw [AEMeasurable.map_map_of_aemeasurable hg.measurable.aemeasurable hq.aemeasurable]
  exact Measure.map_congr ((ae_restrict_mem measurableSet_Ioo).mono fun u hu =>
    hCg (hq.mem_Icc u hu))

section Combination

variable {ι : Type*} {s : Finset ι} {c : ι → ℝ} {μ : Measure (Icc (0 : ℝ) 1)}
  [IsProbabilityMeasure μ] {ν : ι → Measure (Icc (0 : ℝ) 1)} [∀ i, IsProbabilityMeasure (ν i)]

/-- For a convex combination of laws on `[0, 1]`, the law of the path `Cz ∘ q` is the convex
combination of the laws of the paths. -/
private theorem map_comp_quantile_eq_sum (hzm : MonotoneOn Cz (Icc 0 1))
    (hμ : μ = ∑ i ∈ s, ENNReal.ofReal (c i) • ν i) :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u => Cz ((μ.map (↑)).quantile u)) =
      ∑ i ∈ s, ENNReal.ofReal (c i) •
        (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u => Cz (((ν i).map (↑)).quantile u)) := by
  obtain ⟨g, hg, hCg⟩ := hzm.exists_monotone_extension
    ⟨Cz 0, forall_mem_image.2 fun x hx => hzm ⟨le_rfl, zero_le_one⟩ hx hx.1⟩
    ⟨Cz 1, forall_mem_image.2 fun x hx => hzm hx ⟨zero_le_one, le_rfl⟩ hx.2⟩
  simp only [map_comp_quantile_eq hg hCg]
  rw [hμ, Measure.map_finset_sum measurable_subtypeVal.aemeasurable,
    Measure.map_finset_sum hg.measurable.aemeasurable]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.map_smul _ measurable_subtypeVal.aemeasurable,
    Measure.map_smul _ hg.measurable.aemeasurable]

/-- The second term of the Parisi functional is affine in the law. -/
private theorem parisiFunctionalOfLaw_eq_add_sum_sub (hCy : ContinuousOn Cy (Icc 0 1))
    (hc : ∀ i ∈ s, 0 ≤ c i) (hμ : μ = ∑ i ∈ s, ENNReal.ofReal (c i) • ν i) :
    parisiFunctionalOfLaw f Cz Cy μ =
      monotonePathRecursion f (Cz 1) (fun u => Cz ((μ.map (↑)).quantile u)) +
        ∑ i ∈ s, c i * (parisiFunctionalOfLaw f Cz Cy (ν i) -
          monotonePathRecursion f (Cz 1) (fun u => Cz (((ν i).map (↑)).quantile u))) := by
  have hsum : ∑ i ∈ s, c i = 1 := sum_eq_one_of_eq_sum_smul (fun _ _ => inferInstance) hc hμ
  have hYi (ν : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure ν] :
      Integrable (fun x : Icc (0 : ℝ) 1 => Cy x) ν :=
    (BoundedContinuousFunction.mkOfCompact ⟨_, hCy.domRestrict⟩).integrable ν
  have hY : ∫ x, Cy x ∂μ = ∑ i ∈ s, c i * ∫ x, Cy x ∂(ν i) := by
    rw [hμ, integral_finsetSum_measure fun i _ => (hYi (ν i)).smul_measure ENNReal.ofReal_ne_top]
    exact Finset.sum_congr rfl fun i hi => by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hc i hi), smul_eq_mul]
  simp only [parisiFunctionalOfLaw_def, hY]
  have hlin : ∑ i ∈ s, c i * (monotonePathRecursion f (Cz 1)
      (fun u => Cz (((ν i).map (↑)).quantile u)) - (Cy 1 - ∫ x, Cy x ∂(ν i)) / 2 -
        monotonePathRecursion f (Cz 1) (fun u => Cz (((ν i).map (↑)).quantile u))) =
      (∑ i ∈ s, c i) * (-(Cy 1 / 2)) + (∑ i ∈ s, c i * ∫ x, Cy x ∂(ν i)) / 2 := by
    rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hlin, hsum]
  ring

/-- **The Parisi functional is convex in the order parameter**, for a convex Lipschitz terminal
function `f`. If the law `μ` is the convex combination of the laws `ν i` with the coefficients
`c i`, then the value at `μ` is at most the convex combination of the values at the laws `ν i`. -/
theorem parisiFunctionalOfLaw_le_sum (hf : LipschitzWith D f) (hconv : ConvexOn ℝ univ f)
    (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0) (hCy : ContinuousOn Cy (Icc 0 1))
    (hc : ∀ i ∈ s, 0 ≤ c i) (hμ : μ = ∑ i ∈ s, ENNReal.ofReal (c i) • ν i) :
    parisiFunctionalOfLaw f Cz Cy μ ≤ ∑ i ∈ s, c i * parisiFunctionalOfLaw f Cz Cy (ν i) := by
  have hV := monotonePathRecursion_le_sum_of_map_eq hf hconv
    ((isMonotonePath_quantile μ).comp_monotoneOn hzm hz0) hc
    (fun i _ => (isMonotonePath_quantile (ν i)).comp_monotoneOn hzm hz0)
    (map_comp_quantile_eq_sum hzm hμ)
  rw [parisiFunctionalOfLaw_eq_add_sum_sub hCy hc hμ]
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

end Combination

/-- **The Parisi functional is strictly convex in the order parameter**, if `Cz` is strictly
increasing on `[0, 1]` and if the terminal function `f` has bounded first and second derivatives and
if `f''` is bounded below by a positive number on every bounded interval. The strict monotonicity of
`Cz` is needed: if `Cz` and `Cy` are constant on `[0, 1]`, then the functional is constant. -/
theorem parisiFunctionalOfLaw_lt_of_eq_add {D D₂ : ℝ} (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (h : ∀ R, ∃ κ > 0, ∀ x, |x| ≤ R → κ ≤ deriv (deriv f) x) (hzm : StrictMonoOn Cz (Icc 0 1))
    (hz0 : 0 ≤ Cz 0) (hCy : ContinuousOn Cy (Icc 0 1)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {μ ν ν' : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] (hμ : μ = ENNReal.ofReal a • ν + ENNReal.ofReal b • ν')
    (hne : ν ≠ ν') :
    parisiFunctionalOfLaw f Cz Cy μ <
      a * parisiFunctionalOfLaw f Cz Cy ν + b * parisiFunctionalOfLaw f Cz Cy ν' := by
  have (i : Fin 2) : IsProbabilityMeasure (![ν, ν'] i) := by fin_cases i <;> assumption
  have hμ' : μ = ∑ i, ENNReal.ofReal (![a, b] i) • ![ν, ν'] i := by
    rw [Fin.sum_univ_two]; exact hμ
  have hc (i : Fin 2) (_ : i ∈ Finset.univ) : 0 ≤ ![a, b] i := by
    fin_cases i; exacts [ha.le, hb.le]
  have hpath (ν : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure ν] :=
    (isMonotonePath_quantile ν).comp_monotoneOn hzm.monotoneOn hz0
  have hlaw := map_comp_quantile_eq_sum hzm.monotoneOn hμ'
  rw [Fin.sum_univ_two] at hlaw
  -- the paths `Cz ∘ q` of different laws have different laws
  have hV := monotonePathRecursion_lt_of_map_eq hf hD hf' hD₂ h ha hb (hpath μ) (hpath ν)
    (hpath ν') hlaw fun heq => hne (by
      refine (MeasurableEmbedding.subtypeVal measurableSet_Icc).map_injective ?_
      rw [← map_quantile_subtypeVal ν, ← map_quantile_subtypeVal ν']
      refine Measure.map_congr ?_
      filter_upwards [ae_eq_of_monotoneOn_of_map_eq (hpath ν).aemeasurable (hpath ν').aemeasurable
        (ae_restrict_mem measurableSet_Ioo) (hpath ν).monotoneOn (hpath ν').monotoneOn heq,
        ae_restrict_mem measurableSet_Ioo] with u hu hu'
      exact hzm.injOn ((isMonotonePath_quantile ν).mem_Icc u hu')
        ((isMonotonePath_quantile ν').mem_Icc u hu') hu)
  rw [parisiFunctionalOfLaw_eq_add_sum_sub hCy hc hμ', Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

end SpinGlasses
