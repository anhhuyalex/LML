/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import Mathlib.Analysis.Convex.Function
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Analysis.Convex.MonotoneConcave
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.GaussianHopfieldEnergyPaths
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.GaussianHopfieldGreedyBound
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.GaussianHopfieldGroundState
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.GaussianHopfieldOneStepBound
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldGroundState
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# The loads at which a stored sign pattern beats the best energy of Gaussian patterns

For the Hopfield model with `M / N → α`, let `E_G α` be the limit of the largest energy per spin for
Gaussian patterns. A stored pattern of random signs has the energy `(1 + α) / 2`. Here we show that
there is one threshold `α'` with

`E_G α < (1 + α) / 2` for `α < α'`, and `E_G α > (1 + α) / 2` for `α > α'`,

and that `0.055 < α' < 0.229`. So random signs have a larger limit of the largest energy than
Gaussian patterns for all loads below `α'`.

The function `E_G α - α / 2` is nondecreasing, because more patterns can only help. It is concave,
because `E_G` is an infimum of affine functions. It is unbounded, by the greedy lower bound. So it
is continuous and strictly increasing, and it crosses the level `1 / 2` once.

## Main results

* `SpinGlasses.exists_strictMonoOn_tendsto_integral_abs_max_half_mul_sq`: `E_G` is concave, and
  `E_G α - α / 2` is strictly increasing.
* `SpinGlasses.exists_threshold_tendsto_integral_abs_max_half_mul_sq`: the threshold.
* `SpinGlasses.exists_forall_tendsto_integral_abs_max_half_mul_sq_rademacher_gaussian_lt`: random
  signs have a larger energy than Gaussian patterns below the threshold.

## References

* A. Ali, J. Boursier, H.-B. Chen, F.-H. Ho, V. Issa, J.-C. Mourrat, *Free energy of the Hopfield
  model*, 2026, arXiv:2611.03306, Proposition 1.6, for the comparison of random signs and Gaussian
  patterns at loads `α < (π - 2)² / (8π) ≈ 0.0519`. No source was found for the threshold.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set TauCeti.Probability

namespace SpinGlasses

/-- **The limit of the largest energy of the Gaussian Hopfield model** is a concave function `e` of
the load `α > 0`, and `e α - α / 2` is strictly increasing. -/
theorem exists_strictMonoOn_tendsto_integral_abs_max_half_mul_sq :
    ∃ e : ℝ → ℝ, ConcaveOn ℝ (Ioi 0) e ∧ StrictMonoOn (fun α => e α - α / 2) (Ioi 0) ∧
      ∀ α > 0, ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
          ∑ a, patternField[N, σ, x a] ^ 2 / 2) - e α| ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  obtain ⟨e, hc, he⟩ := exists_concaveOn_tendsto_integral_abs_max_half_mul_sq
  have hfl (α : ℝ) (hα : 0 < α) := tendsto_natFloor_mul_natCast_div hα.le
  refine ⟨e, hc, ConcaveOn.strictMonoOn_of_forall_exists_lt ?_ (fun u hu v hv huv => ?_)
    (fun u hu => ?_), he⟩
  · exact hc.sub ((convexOn_id (convex_Ioi 0)).smul (c := (1 / 2 : ℝ)) (by norm_num) |>.congr
      fun x _ => by simp [div_eq_inv_mul])
  · rcases huv.eq_or_lt with rfl | huv
    · exact le_rfl
    · exact sub_half_le_sub_half_of_tendsto_integral_abs_max huv (hfl u hu) (hfl v hv)
        (μ := fun _ _ _ => gaussianReal 0 1) (fun _ _ _ => integral_id_gaussianReal)
        (fun _ _ _ => by simp [integral_sq_gaussianReal]) (he u hu _ (hfl u hu))
        (he v hv _ (hfl v hv))
  · -- the greedy lower bound is at least `α / 2 + √(2 / π) √α * 2 / 3`
    obtain ⟨c, hc⟩ : ∃ c, c = 2 / 3 * √(2 / Real.pi) := ⟨_, rfl⟩
    have hc0 : 0 < c := by rw [hc]; positivity
    have hlim : Tendsto (fun z : ℝ => c * √z) atTop atTop :=
      Real.tendsto_sqrt_atTop.const_mul_atTop hc0
    obtain ⟨z, hz, hz0⟩ := ((hlim.eventually_gt_atTop (e u - u / 2)).and
      (eventually_gt_atTop 0)).exists
    refine ⟨z, hz0, hz.trans_le ?_⟩
    have h := add_add_div_two_le_of_tendsto_integral_abs_max_half_mul_sq hz0 (hfl z hz0)
      (he z hz0 _ (hfl z hz0))
    have h1 : 0 < 4 / (3 * Real.pi) := by positivity
    rw [hc]
    linarith

/-- **The threshold for the energy of a stored sign pattern.** There is a number
`α' ∈ (0.055, 0.229)` with the following property. Let `M N / N → α > 0`, and let the largest energy
per spin of the Hopfield model with Gaussian patterns converge in `L¹` to `E`. Then
`E < (1 + α) / 2` if and only if `α < α'`, and `E > (1 + α) / 2` if and only if `α > α'`. -/
theorem exists_threshold_tendsto_integral_abs_max_half_mul_sq :
    ∃ α' ∈ Ioo (0.055 : ℝ) 0.229, ∀ α > 0, ∀ (M : ℕ → ℕ) (E : ℝ),
      Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
          ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E| ∂patternLaw[M N, N]) atTop (𝓝 0) →
        (E < (1 + α) / 2 ↔ α < α') ∧ ((1 + α) / 2 < E ↔ α' < α) := by
  obtain ⟨e, hc, hm, he⟩ := exists_strictMonoOn_tendsto_integral_abs_max_half_mul_sq
  have hfl (α : ℝ) (hα : 0 < α) := tendsto_natFloor_mul_natCast_div hα.le
  have h1 : e 0.055 - 0.055 / 2 < 1 / 2 := by
    have h0 : (0 : ℝ) < 0.055 := by norm_num
    have h := le_sub_of_tendsto_integral_abs_max_half_mul_sq h0 (hfl _ h0) (he _ h0 _ (hfl _ h0))
    norm_num at h ⊢
    linarith
  have h2 : 1 / 2 < e 0.229 - 0.229 / 2 := by
    have h0 : (0 : ℝ) < 0.229 := by norm_num
    have h := one_add_div_two_lt_of_tendsto_integral_abs_max_half_mul_sq (hfl _ h0)
      (he _ h0 _ (hfl _ h0))
    norm_num at h ⊢
    linarith
  have hcont : ContinuousOn (fun α => e α - α / 2) (Icc 0.055 0.229) :=
    ((hc.continuousOn isOpen_Ioi).mono (Icc_subset_Ioi_iff (by norm_num) |>.2 (by norm_num))).sub
      (by fun_prop)
  obtain ⟨α', hα', h3⟩ := intermediate_value_Ioo (by norm_num) hcont ⟨h1, h2⟩
  have hα0 : 0 < α' := lt_trans (by norm_num) hα'.1
  refine ⟨α', hα', fun α hα M E hM hE => ?_⟩
  obtain rfl : E = e α := eq_of_tendsto_integral_norm_sub (E := ℝ)
    (.of_forall fun N => (integrable_max_half_mul_sq (M N) N).const_mul (N : ℝ)⁻¹) hE (he α hα M hM)
  dsimp only at h3
  rw [← hm.lt_iff_lt hα hα0, ← hm.lt_iff_lt hα0 hα, h3]
  constructor <;> constructor <;> intro h <;> linarith

/-- **Random signs have a larger energy than Gaussian patterns** below a threshold
`α' ∈ (0.055, 0.229)`. Let `0 < α < α'` and `M N / N → α`. The largest energy per spin converges in
`L¹` to `E_G` for Gaussian patterns and to `E` for random signs, and `E_G < (1 + α) / 2 ≤ E`. -/
theorem exists_forall_tendsto_integral_abs_max_half_mul_sq_rademacher_gaussian_lt :
    ∃ α' ∈ Ioo (0.055 : ℝ) 0.229, ∀ α ∈ Ioo 0 α', ∃ E E_G : ℝ,
      E_G < (1 + α) / 2 ∧ (1 + α) / 2 ≤ E ∧
      ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
          ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E|
          ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => rademacherMeasure))
          atTop (𝓝 0) ∧
        Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
          ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E_G| ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  obtain ⟨α', hα', h⟩ := exists_threshold_tendsto_integral_abs_max_half_mul_sq
  refine ⟨α', hα', fun α hα => ?_⟩
  obtain ⟨E, E_G, -, hE, -, hlim⟩ := exists_tendsto_integral_abs_max_half_mul_sq_mem_Icc hα.1
  have hM := tendsto_natFloor_mul_natCast_div hα.1.le
  exact ⟨E, E_G, (h α hα.1 _ E_G hM (hlim _ hM).2).1.2 hα.2, hE.1, hlim⟩

end SpinGlasses
