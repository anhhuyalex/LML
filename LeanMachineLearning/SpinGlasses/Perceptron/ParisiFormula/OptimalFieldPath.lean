/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldOverlapPath
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightComparison
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionDerivativeIncrement
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldFunctionalVariation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConvexityInLaw
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathContinuity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropySemicontinuity

/-!
# Optimal field paths of the Ising entropy

The Ising entropy of a path `q` is the supremum of `ℓ(h) + ½ ∫ h q` over the field paths `h`, where
`ℓ` is the Ising field functional. This file proves that the supremum is attained if `q` stays below
a number `c < 1`. The field path that attains it is bounded: its values are at most `K`, where `K`
is any number with `c ≤ 𝔼 tanh² (z √K)`. For `c ∈ [0, 1)` such a number exists by
`SpinGlasses.exists_integral_tanh_sq_sqrt_eq`.

The proof cuts off a field at the level `K`. This does not decrease `ℓ(h) + ½ ∫ h q`, because the
coefficient of the first variation of `ℓ` at a level with the value `K` is at least
`𝔼 tanh² (z √K)`. The field paths with values in `[0, K]` are compact, and `ℓ` is continuous on
them.

## Main results

* `SpinGlasses.integral_tanh_sq_le_fieldDerivSecondMoment`: the last coefficient of the first
  variation of `ℓ` is at least its value for the constant field.
* `SpinGlasses.isingFieldFunctional_add_integral_le_min`: fields can be cut off at the level `K`.
* `SpinGlasses.IsMonotonePath.exists_field_eq_isingEntropy`: a bounded optimal field path exists.
* `SpinGlasses.IsMonotonePath.exists_monotone_comp_field_eq_isingEntropy`: it can be a nondecreasing
  function of the path.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Lemma 3.1 and Theorem 3.5 (the
  first variation of `ℓ` and the entropy).
* H.-B. Chen and J.-C. Mourrat, *On Hamilton-Jacobi equations and perceptron models*,
  arXiv:2611.20870, 2026. There the entropy is the convex conjugate of a cascade functional, and
  (1.26) and (1.28) contain the relation between a path and an optimal field. The bound `K` and the
  existence of an optimal field path for each path `q` below `c < 1` are not stated there.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {k : ℕ} {ζ h : ℕ → ℝ} {K c : ℝ} {q : ℝ → ℝ}

/-- **The last coefficient of the first variation of the field functional** is at least
`𝔼 tanh² (z √(h k))`, the value for the constant field `h k`. The weights of the path only increase
the second moment. -/
theorem integral_tanh_sq_le_fieldDerivSecondMoment (hh : IsStepPath k ζ h) :
    ∫ z, Real.tanh (z * √(h k)) ^ 2 ∂gaussianReal 0 1 ≤ fieldDerivSecondMoment k ζ h k := by
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_sub_const_derivative_bounds 0
  simp only [sub_zero] at h1 h2 h3 h4
  have hL := Real.lipschitzWith_log_cosh
  have hm := hL.continuous.measurable
  have hO := hL.isBigO_one_add_abs
  have key := parisiDerivSecondMoment_le_parisiDerivSecondMoment h1 h2 h1 h2 h3 h4
    (fun x => by simp only [Real.cosh_neg]) Real.convexOn_log_cosh Real.convexOn_log_cosh
    (fun x y _ => by simp) (ζ' := fun _ => 0) (ζ := ζ) (r := k) (fun _ _ => le_rfl)
    (fun p hp => hh.weight_nonneg hp.le) (fun p => √(h (p + 1) - h p)) le_rfl 0
  rw [fieldDerivSecondMoment_def]
  refine le_of_eq_of_le ?_ key
  have hs : ∑ p ∈ Finset.range k, √(h (p + 1) - h p) ^ 2 =
      ∑ p ∈ Finset.range 1, (fun _ => √(h k)) p ^ 2 := by
    have h0 : 0 ≤ h k := hh.value_zero ▸
      hh.monotoneOn_value (mem_Iic.2 k.zero_le) self_mem_Iic k.zero_le
    rw [Finset.sum_congr rfl fun p hp => Real.sq_sqrt (sub_nonneg.2 (hh.monotoneOn_value
      (mem_Iic.2 (Finset.mem_range.1 hp).le) (mem_Iic.2 (Finset.mem_range.1 hp)) p.le_succ)),
      Finset.sum_range_sub]
    simp [hh.value_zero, Real.sq_sqrt h0]
  rw [parisiDerivSecondMoment_def, Nat.sub_self]
  simp only [parisiRecursion_zero]
  rw [parisiRecursionMean_eq_of_sum_sq_eq hm hO ((measurable_deriv _).pow_const 2)
    (C := 1) (fun x => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (h2 x)) (r' := 1) (ζ' := fun _ => 0) (t := 0)
      (fun _ _ => rfl) (fun _ _ => rfl) hs, parisiRecursionMean_succ]
  simp [parisiRecursionMean_zero, Real.deriv_log_cosh, mul_comm]

/-- **Fields can be cut off at the level `K`** in the variational formula for the entropy of a path
`q ≤ c`, if `c ≤ 𝔼 tanh² (z √K)`. -/
theorem isingFieldFunctional_add_integral_le_min (hK : 0 ≤ K)
    (hc : c ≤ ∫ z, Real.tanh (z * √K) ^ 2 ∂gaussianReal 0 1) (hq : IsMonotonePath c q)
    (hh : IsStepPath k ζ h) : IsStepPath k ζ (fun p => min (h p) K) ∧
      isingFieldFunctional k ζ h + (∫ u in (0 : ℝ)..1, stepPath k ζ h u * q u) / 2 ≤
        isingFieldFunctional k ζ (fun p => min (h p) K) +
          (∫ u in (0 : ℝ)..1, stepPath k ζ (fun p => min (h p) K) u * q u) / 2 :=
  isStepPathVariation_isingFieldFunctional.add_integral_le_min hK
    (fun hh hK => hc.trans (hK ▸ integral_tanh_sq_le_fieldDerivSecondMoment hh))
    hq.intervalIntegrable ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => (hq.mem_Icc u hu).2)
    hh

/-- The integral of the product of two monotone paths is at most the product of their bounds. -/
theorem IsMonotonePath.integral_mul_le {h : ℝ → ℝ} (hh : IsMonotonePath K h)
    (hq : IsMonotonePath c q) : ∫ u in (0 : ℝ)..1, h u * q u ≤ K * c := by
  have hb : ‖∫ u in (0 : ℝ)..1, h u * q u‖ ≤ K * c * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with u hu1 hu
    rw [uIoc_of_le zero_le_one] at hu
    have h3 := hh.mem_Icc u ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩
    have h4 := hq.mem_Icc u ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩
    rw [Real.norm_of_nonneg (mul_nonneg h3.1 h4.1)]
    exact mul_le_mul h3.2 h4.2 h4.1 hh.nonneg_total
  rw [sub_zero, abs_one, mul_one] at hb
  exact (le_abs_self _).trans hb

/-- **A bounded optimal field path exists.** Let `q` be a monotone path with values in `[0, c]`, and
let `c ≤ 𝔼 tanh² (z √K)` with `K ≥ 0`. Then the supremum in the Ising entropy of `q` is attained at
a monotone field path with values in `[0, K]`. In particular the entropy is finite. -/
theorem IsMonotonePath.exists_field_eq_isingEntropy (hK : 0 ≤ K)
    (hc : c ≤ ∫ z, Real.tanh (z * √K) ^ 2 ∂gaussianReal 0 1) (hq : IsMonotonePath c q) :
    ∃ h, IsMonotonePath K h ∧ isingEntropy q =
      ((monotoneFieldFunctional h + (∫ u in (0 : ℝ)..1, h u * q u) / 2 : ℝ) : EReal) := by
  have htrial {B : ℝ} (hB : (B : EReal) < isingEntropy q) : ∃ h, IsMonotonePath K h ∧
      B < monotoneFieldFunctional h + (∫ u in (0 : ℝ)..1, h u * q u) / 2 := by
    simp only [isingEntropy, stepPathConjugate_def, lt_iSup_iff] at hB
    obtain ⟨k, ζ, h, hh, hB⟩ := hB
    obtain ⟨hg, hgh⟩ := isingFieldFunctional_add_integral_le_min hK hc hq hh
    refine ⟨_, hg.isMonotonePath (min_le_right _ _), ?_⟩
    rw [monotoneFieldFunctional_stepPath hg]
    exact (EReal.coe_lt_coe_iff.1 hB).trans_le hgh
  -- the entropy is finite
  have hqc := hq.nonneg_total
  have htop : isingEntropy q ≠ ⊤ := fun htop => by
    obtain ⟨h, hh, hB⟩ := htrial (B := K * c / 2) (htop ▸ EReal.coe_lt_top _)
    have h1 := monotoneFieldFunctional_nonpos hh
    have h2 := hh.integral_mul_le hq
    linarith
  lift isingEntropy q to ℝ using ⟨htop, (EReal.bot_lt_zero.trans_le (isingEntropy_nonneg _)).ne'⟩
    with s hs
  choose g hg hgs using fun n : ℕ => htrial (B := s - 1 / (n + 1))
    (EReal.coe_lt_coe_iff.2 (sub_lt_self _ (by positivity)))
  obtain ⟨φ, h, hφ, hh, hlim⟩ := exists_subseq_isMonotonePath_tendsto hg
  refine ⟨h, hh, congrArg _ (le_antisymm ?_ (EReal.coe_le_coe_iff.1 (hs ▸ hq.le_isingEntropy hh)))⟩
  have hL := lipschitzWith_log_cosh_sub_const (K / 2)
  have h1 : Tendsto (fun n => monotoneFieldFunctional (g (φ n))) atTop
      (𝓝 (monotoneFieldFunctional h)) := by
    rw [monotoneFieldFunctional_eq_monotonePathRecursion fun u hu => (hh.mem_Icc u hu).2]
    simp only [fun n => monotoneFieldFunctional_eq_monotonePathRecursion fun u hu =>
      ((hg n).mem_Icc u hu).2]
    exact isPathContinuous_monotonePathRecursion hL.continuous.measurable hL.isBigO_one_add_abs K
      (fun n => hg (φ n)) hh ((ae_restrict_mem measurableSet_Ioo).mono hlim)
  have h2 := tendsto_integral_mul_of_isMonotonePath (fun n => hg (φ n)) hlim (F := fun _ => q)
    (G := q) (C := c) (fun _ => hq.aemeasurable.aestronglyMeasurable) (fun _ u hu =>
      (abs_of_nonneg (hq.mem_Icc u hu).1).trans_le (hq.mem_Icc u hu).2)
    (ae_of_all _ fun _ => tendsto_const_nhds)
  simp only [mul_comm (q _)] at h2
  have h3 : Tendsto (fun n => s - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (s - 0)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_sub s
  rw [sub_zero] at h3
  exact le_of_tendsto_of_tendsto' h3 (h1.add (h2.div_const 2)) fun n => (hgs (φ n)).le

/-- The optimal field path of `q` can be taken as a nondecreasing function of `q`. -/
theorem IsMonotonePath.exists_monotone_comp_field_eq_isingEntropy (hK : 0 ≤ K)
    (hc : c ≤ ∫ z, Real.tanh (z * √K) ^ 2 ∂gaussianReal 0 1) (hq : IsMonotonePath c q) :
    ∃ H : ℝ → ℝ, Monotone H ∧ (∀ v, H v ∈ Icc 0 K) ∧ isingEntropy q =
      ((monotoneFieldFunctional (fun u => H (q u)) +
        (∫ u in (0 : ℝ)..1, H (q u) * q u) / 2 : ℝ) : EReal) := by
  obtain ⟨h, hh, he⟩ := hq.exists_field_eq_isingEntropy hK hc
  obtain ⟨H, hH, hHK, hi, hle⟩ := hq.exists_monotone_comp_field hh
  refine ⟨H, hH, hHK, le_antisymm ?_ (hq.le_isingEntropy (T := K)
    ⟨hH.comp_monotoneOn hq.monotoneOn, fun u _ => hHK _⟩)⟩
  rw [he, hi]
  exact EReal.coe_le_coe_iff.2 (add_le_add_left hle _)

end SpinGlasses
