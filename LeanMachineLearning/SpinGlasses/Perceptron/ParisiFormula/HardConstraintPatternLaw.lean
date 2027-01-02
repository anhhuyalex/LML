/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraintThreshold
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.SignPatternCounterexample
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeightPatternLawUniversality
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeightReflection
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio
import TauCeti.Probability.Distributions.Gaussian.Symmetry
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeightVariationalValue
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraint
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternLawUniversality
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeightFreeEnergyLimit

/-!
# The capacity of the Ising perceptron for general patterns

Let `C` be a measurable set that contains a half-line `[τ, ∞)` and whose boundary is a null set
for the Gaussian law. Let the entries of the patterns be independent with a law of mean `0`,
variance `1` and a finite third absolute moment, for example random signs. Then the number of
solutions has the same exponential rate as for Gaussian patterns at every density, and the
threshold for the existence of solutions is the same.

The condition on the boundary is needed. For every `τ` there is a measurable set `C ⊇ [τ, ∞)` of
full Gaussian measure that contains no other possible value of a field with random signs. The
variational value of `C` is `0`, but for random signs the solutions are those of the half-line
`[τ, ∞)`. Above the threshold of the half-line there is no solution, with a probability that is
exponentially close to one.

## Main results

* `SpinGlasses.tendsto_integral_abs_log_ncard_sub_of_moments`: the number of solutions.
* `SpinGlasses.exists_threshold_patternField_mem_of_moments`: the threshold.
* `SpinGlasses.exists_threshold_patternField_mem_rademacher`: the threshold for random signs.
* `SpinGlasses.exists_perceptronWeightParisiValue_eq_zero_and_not_tendsto_rademacher`: the condition
  on the boundary is needed.

## References

* D. Fu, Y. Sohn, *Parisi formula for Ising and spherical perceptrons*, 2026, Theorems 1.7 and 1.8,
  for Gaussian patterns.
* M. Talagrand, *Mean Field Models for Spin Glasses, Volume II*, Section 9.9, for random signs at a
  small density.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open TauCeti.Probability
open scoped Pointwise

namespace SpinGlasses

variable {C : Set ℝ} {α τ m : ℝ} {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ}
  [∀ N a i, IsProbabilityMeasure (μ N a i)] {M : ℕ → ℕ}

/-- The indicator function of `C` is continuous at almost every point, if the boundary is a null
set. -/
private theorem ae_continuousAt_indicator_one (hC0 : gaussianReal 0 1 (frontier C) = 0) :
    ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt (C.indicator (1 : ℝ → ℝ)) x :=
  (measure_eq_zero_iff_ae_notMem.1 hC0).mono fun _ hx =>
    continuousOn_const.continuousAt_indicator hx

/-- **The truncated fraction of the solutions for general patterns** has the same limit as for
Gaussian patterns. -/
theorem tendsto_integral_abs_log_max_ncard_sub_of_moments {κ : ℝ}
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hm : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ m)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hC : MeasurableSet C) (hCτ : Ici τ ⊆ C) (hC0 : gaussianReal 0 1 (frontier C) = 0)
    (hκ0 : 0 ≤ κ) (hκ : κ < Real.log 2)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log (max (Real.exp (-(κ * N)))
        (({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) / 2 ^ N)) -
      (max ((-κ : ℝ) : EReal) (perceptronWeightParisiValue (C.indicator 1) α)).toReal|
        ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop (𝓝 0) := by
  obtain ⟨hv, hvτ, hv1⟩ := indicator_weight_properties hC hCτ
  simpa only [ncard_patternField_mem_div_eq_integral] using
    tendsto_integral_abs_log_max_weight_sub_of_moments h3 hm h1 h2 hv hvτ hv1
      (ae_continuousAt_indicator_one hC0) hκ0 hκ hM

/-- **The number of solutions of the Ising perceptron for general patterns, at every density.** Let
the entries of the patterns be independent with mean `0`, variance `1` and third absolute moments at
most `m`. Their laws may differ. Let `C ⊇ [τ, ∞)` be measurable, let its boundary be a null set for
the Gaussian law, and let `M N / N → α ≥ 0`. Then `N⁻¹ log |solutions|` converges in mean to `max 0
(log 2 + 𝒫_C(α))`, as for Gaussian patterns. Here `log 0 = 0`. -/
theorem tendsto_integral_abs_log_ncard_sub_of_moments
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hm : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ m)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hC : MeasurableSet C) (hCτ : Ici τ ⊆ C) (hC0 : gaussianReal 0 1 (frontier C) = 0)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log
        ({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) -
      (max 0 ((Real.log 2 : ℝ) + perceptronWeightParisiValue (C.indicator 1) α)).toReal|
        ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop (𝓝 0) :=
  tendsto_integral_abs_log_ncard_sub_of_truncated hC (perceptronWeightParisiValue_nonpos
    (indicator_nonneg fun _ _ => zero_le_one) (indicator_le_self' fun _ _ => zero_le_one)
      (nonneg_of_tendsto_natCast_div hM))
    fun _ hκ => tendsto_integral_abs_log_max_ncard_sub_of_moments h3 hm h1 h2 hC hCτ hC0
      hκ.1 hκ.2 hM

/-- **The capacity threshold for general patterns is the Gaussian one.** Let the entries of the
patterns be independent with mean `0`, variance `1` and third absolute moments at most `m`. Let `C ⊇
[τ, ∞)` be measurable, let its boundary be a null set for the Gaussian law, and let `C` not have
full Gaussian measure. The density `α_c` where `𝒫_C` crosses `-log 2` is the threshold for the
existence of solutions. It does not depend on the laws of the entries, which may differ from site to
site. -/
theorem exists_threshold_patternField_mem_of_moments
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hm : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ m)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hC : MeasurableSet C) (hCτ : Ici τ ⊆ C) (hC0 : gaussianReal 0 1 (frontier C) = 0)
    (hC1 : (gaussianReal 0 1).real C ≠ 1) :
    ∃ αc ∈ Ioc 0 (Real.log 2 / -Real.log ((gaussianReal 0 1).real C)),
      ((∀ α ∈ Ico 0 αc,
          ((-Real.log 2 : ℝ) : EReal) < perceptronWeightParisiValue (C.indicator 1) α) ∧
        ∀ α, αc < α →
          perceptronWeightParisiValue (C.indicator 1) α < ((-Real.log 2 : ℝ) : EReal)) ∧
      (∀ α ∈ Ico 0 αc, ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        Tendsto (fun N : ℕ => (Measure.pi fun a : Fin (M N) => Measure.pi (μ N a)).real
          {x | ∃ σ : Fin N → ℤˣ, ∀ a, patternField[N, σ, x a] ∈ C}) atTop (𝓝 1)) ∧
      ∀ α, αc < α → ∃ A > 0, ∀ N M : ℕ, α * N ≤ M →
        (Measure.pi fun a : Fin M => Measure.pi (μ N a)).real
          {x | ∃ σ : Fin N → ℤˣ, ∀ b, patternField[N, σ, x b] ∈ C} ≤ A * Real.exp (-(N / A)) :=
  exists_threshold_patternField_mem_of_tendsto (ν := fun N a => Measure.pi (μ N a)) hC hCτ hC1
    (fun _ hα _ hM _ hκ =>
      tendsto_integral_abs_log_max_ncard_sub_of_moments h3 hm h1 h2 hC hCτ hC0 hκ.1 hκ.2 hM)
    fun _ hα n => by
      have hF := log_max_exp_neg_properties (measurable_one.indicator hC)
        (indicator_le_self' fun _ _ => zero_le_one) n
      exact tendsto_integral_perceptronFreeEnergy_of_moments h3 hm h1 h2 hF.1 hF.2.1
        (ae_continuousAt_log_max_exp_neg (ae_continuousAt_indicator_one hC0) n)
          (tendsto_natCeil_mul_natCast_div hα)

/-- **The capacity threshold for general patterns,** if the constraint set contains a half-line
`(-∞, τ]`. -/
theorem exists_threshold_patternField_mem_of_Iic_of_moments
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hm : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ m)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hC : MeasurableSet C) (hCτ : Iic τ ⊆ C) (hC0 : gaussianReal 0 1 (frontier C) = 0)
    (hC1 : (gaussianReal 0 1).real C ≠ 1) :
    ∃ αc ∈ Ioc 0 (Real.log 2 / -Real.log ((gaussianReal 0 1).real C)),
      ((∀ α ∈ Ico 0 αc,
          ((-Real.log 2 : ℝ) : EReal) < perceptronWeightParisiValue (C.indicator 1) α) ∧
        ∀ α, αc < α →
          perceptronWeightParisiValue (C.indicator 1) α < ((-Real.log 2 : ℝ) : EReal)) ∧
      (∀ α ∈ Ico 0 αc, ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        Tendsto (fun N : ℕ => (Measure.pi fun a : Fin (M N) => Measure.pi (μ N a)).real
          {x | ∃ σ : Fin N → ℤˣ, ∀ a, patternField[N, σ, x a] ∈ C}) atTop (𝓝 1)) ∧
      ∀ α, αc < α → ∃ A > 0, ∀ N M : ℕ, α * N ≤ M →
        (Measure.pi fun a : Fin M => Measure.pi (μ N a)).real
          {x | ∃ σ : Fin N → ℤˣ, ∀ b, patternField[N, σ, x b] ∈ C} ≤ A * Real.exp (-(N / A)) := by
  have e (S : Set ℝ) : gaussianReal 0 1 (-S) = gaussianReal 0 1 S := Measure.measure_neg _ S
  have e' : (gaussianReal 0 1).real (-C) = (gaussianReal 0 1).real C := by
    rw [measureReal_def, measureReal_def, e]
  have hf : frontier (-C) = -frontier C := ((Homeomorph.neg ℝ).preimage_frontier C).symm
  simpa only [exists_patternField_mem_neg_iff, perceptronWeightParisiValue_indicator_neg, e'] using
    exists_threshold_patternField_mem_of_moments h3 hm h1 h2 hC.neg (τ := -τ)
      (fun y hy => hCτ (neg_le.1 (mem_Ici.1 hy))) (by rw [hf, e, hC0]) (by rwa [e'])

/-! ### Random signs -/

/-- **The capacity threshold for random signs is the Gaussian one.** -/
theorem exists_threshold_patternField_mem_rademacher (hC : MeasurableSet C) (hCτ : Ici τ ⊆ C)
    (hC0 : gaussianReal 0 1 (frontier C) = 0) (hC1 : (gaussianReal 0 1).real C ≠ 1) :
    ∃ αc ∈ Ioc 0 (Real.log 2 / -Real.log ((gaussianReal 0 1).real C)),
      ((∀ α ∈ Ico 0 αc,
          ((-Real.log 2 : ℝ) : EReal) < perceptronWeightParisiValue (C.indicator 1) α) ∧
        ∀ α, αc < α →
          perceptronWeightParisiValue (C.indicator 1) α < ((-Real.log 2 : ℝ) : EReal)) ∧
      (∀ α ∈ Ico 0 αc, ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        Tendsto (fun N : ℕ => (Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N =>
          rademacherMeasure).real
            {x | ∃ σ : Fin N → ℤˣ, ∀ a, patternField[N, σ, x a] ∈ C}) atTop (𝓝 1)) ∧
      ∀ α, αc < α → ∃ A > 0, ∀ N M : ℕ, α * N ≤ M →
        (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => rademacherMeasure).real
            {x | ∃ σ : Fin N → ℤˣ, ∀ b, patternField[N, σ, x b] ∈ C} ≤ A * Real.exp (-(N / A)) :=
  exists_threshold_patternField_mem_of_moments (μ := fun _ _ _ => rademacherMeasure)
    (fun _ _ _ => moments_rademacherMeasure.1) (fun _ _ _ => le_rfl)
    (fun _ _ _ => moments_rademacherMeasure.2.1)
    (fun _ _ _ => moments_rademacherMeasure.2.2) hC hCτ hC0 hC1

/-! ### The condition on the boundary is needed -/

/-- The limit of the number of solutions is less than `log 2`, if the variational value is
negative. -/
private theorem toReal_max_add_lt {p : EReal} (hp : p < 0) :
    (max 0 ((Real.log 2 : ℝ) + p)).toReal < (max 0 ((Real.log 2 : ℝ) : EReal)).toReal := by
  have hlog := Real.log_pos one_lt_two
  rw [max_eq_right (EReal.coe_nonneg.2 hlog.le), EReal.toReal_coe]
  induction p with
  | bot => simpa using hlog
  | top => exact absurd hp (not_lt.2 le_top)
  | coe p =>
    rw [← EReal.coe_add, ← EReal.coe_zero, ← EReal.coe_strictMono.monotone.map_max,
      EReal.toReal_coe]
    exact max_lt hlog (by linarith [EReal.coe_neg'.1 hp])

/-- **A set of full Gaussian measure that random signs see as a half-line.** The union of `[τ, ∞)`
and the complement of the countable set of all numbers `z / √N` has full Gaussian measure. For
patterns with random signs almost surely every field is one of these numbers, so the field lies in
the set if and only if it is at least `τ`. -/
theorem exists_measurableSet_forall_patternField_mem_iff (τ : ℝ) :
    ∃ C : Set ℝ, MeasurableSet C ∧ Ici τ ⊆ C ∧ (gaussianReal 0 1).real C = 1 ∧
      ∀ M N : ℕ, ∀ᵐ x ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => rademacherMeasure),
          ∀ (a : Fin M) (σ : Fin N → ℤˣ), patternField[N, σ, x a] ∈ C ↔
            patternField[N, σ, x a] ∈ Ici τ := by
  set D : Set ℝ := range fun p : ℕ × ℤ => (√(p.1 : ℝ))⁻¹ * p.2
  have hD : D.Countable := countable_range _
  refine ⟨Ici τ ∪ Dᶜ, measurableSet_Ici.union hD.measurableSet.compl, subset_union_left, ?_,
    fun M N => ?_⟩
  · refine le_antisymm measureReal_le_one ?_
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    have h0 : (gaussianReal 0 1).real D = 0 := by
      rw [measureReal_eq_zero_iff, hD.measure_zero]
    refine le_trans (le_of_eq ?_) (measureReal_mono (subset_union_right (s := Ici τ)))
    rw [probReal_compl_eq_one_sub hD.measurableSet, h0, sub_zero]
  · filter_upwards [ae_forall_exists_eq_units_rademacher M N] with x hx a σ
    obtain ⟨z, hz, -⟩ := exists_patternField_eq_int_mul σ (hx a)
    refine ⟨fun h => h.resolve_right fun h' => h' ⟨(N, z), hz.symm⟩, .inl⟩

/-- **The condition on the boundary is needed.** For every `τ` there is a measurable set
`C ⊇ [τ, ∞)` with `𝒫_C(α) = 0` for all `α`, so that for Gaussian patterns `N⁻¹ log |solutions|`
converges to `log 2` and solutions exist at every density. For random signs both statements are
false:

* the conclusion of `tendsto_integral_abs_log_ncard_sub_of_moments` is false at every density
  `α > 0`;
* there is a density `α₀` such that, for all `α > α₀`, the probability that `M ≥ α N` patterns have
  a solution is exponentially small in `N`. -/
theorem exists_perceptronWeightParisiValue_eq_zero_and_not_tendsto_rademacher (τ : ℝ) :
    ∃ C : Set ℝ, MeasurableSet C ∧ Ici τ ⊆ C ∧
      (∀ α, perceptronWeightParisiValue (C.indicator 1) α = 0) ∧
      (∀ α : ℝ, 0 < α → ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        ¬ Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log
            ({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) -
          (max 0 ((Real.log 2 : ℝ) + perceptronWeightParisiValue (C.indicator 1) α)).toReal|
            ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N =>
              rademacherMeasure)) atTop (𝓝 0)) ∧
      ∃ α₀ : ℝ, ∀ α, α₀ < α → ∃ A > 0, ∀ N M : ℕ, α * N ≤ M →
        (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => rademacherMeasure).real
            {x | ∃ σ : Fin N → ℤˣ, ∀ b, patternField[N, σ, x b] ∈ C} ≤ A * Real.exp (-(N / A)) := by
  obtain ⟨C, hC, hCτ, hC1, hiff⟩ := exists_measurableSet_forall_patternField_mem_iff τ
  have hP := perceptronWeightParisiValue_indicator_eq_zero hC hC1
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hτ0 : gaussianReal 0 1 (frontier (Ici τ)) = 0 := by
    rw [frontier_Ici]
    exact measure_singleton τ
  have hτ1 : (gaussianReal 0 1).real (Ici τ) < 1 := by
    rw [measureReal_gaussianReal_Ici_eq_one_sub_cdf]
    exact sub_lt_self _ (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero τ)
  obtain ⟨h3, h1, h2⟩ := moments_rademacherMeasure
  refine ⟨C, hC, hCτ, hP, fun α hα M hM hlim => ?_, ?_⟩
  · have hH := tendsto_integral_abs_log_ncard_sub_of_moments (μ := fun _ _ _ => rademacherMeasure)
      (fun _ _ _ => h3) (fun _ _ _ => le_rfl) (fun _ _ _ => h1) (fun _ _ _ => h2) measurableSet_Ici
      (Subset.refl (Ici τ)) hτ0 hM
    have he : (max 0 ((Real.log 2 : ℝ) + perceptronWeightParisiValue (C.indicator 1) α)).toReal =
        (max 0 ((Real.log 2 : ℝ) +
          perceptronWeightParisiValue ((Ici τ).indicator 1) α)).toReal := by
      refine eq_of_tendsto_integral_norm_sub (.of_forall fun N =>
        (integrable_log_ncard_patternField_mem measurableSet_Ici (Measure.pi fun _ : Fin (M N) =>
          Measure.pi fun _ : Fin N => rademacherMeasure)).const_mul (N : ℝ)⁻¹)
        (hlim.congr fun N => integral_congr_ae ((hiff (M N) N).mono fun x hx => ?_)) hH
      simp only [hx, Real.norm_eq_abs]
    rw [hP, add_zero] at he
    have hγ := Real.log_neg (measureReal_gaussianReal_Ici_pos τ) hτ1
    have hlt : perceptronWeightParisiValue ((Ici τ).indicator 1) α < 0 := by
      refine (perceptronWeightParisiValue_le _ α).trans_lt ?_
      rw [integral_indicator_one measurableSet_Ici]
      exact EReal.coe_lt_coe_iff.2 (mul_neg_of_pos_of_neg hα hγ)
    generalize perceptronWeightParisiValue ((Ici τ).indicator 1) α = p at he hlt
    exact (toReal_max_add_lt hlt).ne he.symm
  · obtain ⟨αc, -, -, -, h⟩ := exists_threshold_patternField_mem_rademacher measurableSet_Ici
      (Subset.refl (Ici τ)) hτ0 hτ1.ne
    refine ⟨αc, fun α hα => ?_⟩
    obtain ⟨A, hA, h⟩ := h α hα
    refine ⟨A, hA, fun N M hM => (measureReal_congr ?_).trans_le (h N M hM)⟩
    filter_upwards [hiff M N] with x hx
    exact (exists_congr fun σ => forall_congr' fun a => hx a σ)

end SpinGlasses
