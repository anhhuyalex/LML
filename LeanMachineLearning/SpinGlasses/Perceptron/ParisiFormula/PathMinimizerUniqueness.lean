/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiMixture
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConvexityInLaw
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathFunctionalSemicontinuity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StrictConvexityInLaw
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathWeights
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathContinuity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.MonotoneLawConvergence

/-!
# The minimizer of the perceptron functional is unique

The variational value of the Ising perceptron is the infimum of `α V(p) + S(p)` over the monotone
paths `p : (0, 1) → [0, 1]`. The entropy `S` is convex in the law of `p`. If `V` is strictly convex
in the law of `p` and `α > 0`, then two minimizers have the same law. Monotone paths with the same
law are equal almost everywhere, so the minimizer is unique.

The argument uses only the strict convexity at midpoints. So it is stated for every functional `V`
with this property. The existence of a minimizer needs the continuity `SpinGlasses.IsPathContinuous`
of `V`.

## Main results

* `SpinGlasses.ae_eq_of_add_isingEntropy_le`: two minimizers are equal almost everywhere.
* `SpinGlasses.IsPathContinuous.exists_isMonotonePath_eq_and_forall_ae_eq`: a strictly convex
  functional that is continuous along monotone paths has exactly one minimizer.
* `SpinGlasses.exists_isMonotonePath_eq_perceptronParisiValue_and_forall_ae_eq`: the minimizer in
  the variational formula of the perceptron is unique, for a uniformly convex terminal function in
  the sense `f''(x) ≥ κ / cosh (k x)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

open scoped PathLaw

variable {T P : ℝ} {V : (ℝ → ℝ) → ℝ}

/-- Every convex combination of the laws of two monotone paths is the law of a monotone path. -/
theorem IsMonotonePath.exists_map_eq_add {p p' : ℝ → ℝ} (hp : IsMonotonePath T p)
    (hp' : IsMonotonePath T p') {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ q, IsMonotonePath T q ∧ 𝓛[q] = ENNReal.ofReal a • 𝓛[p] + ENNReal.ofReal b • 𝓛[p'] := by
  have := hp.isProbabilityMeasure_map
  have := hp'.isProbabilityMeasure_map
  have : IsProbabilityMeasure (ENNReal.ofReal a • 𝓛[p] + ENNReal.ofReal b • 𝓛[p']) :=
    isProbabilityMeasure_ofReal_smul_add ha hb hab
  obtain ⟨q, hq, hqT, h⟩ := exists_monotoneOn_map_restrict_Ioo_eq
    (ν := ENNReal.ofReal a • 𝓛[p] + ENNReal.ofReal b • 𝓛[p']) (a := 0) (b := T)
    (ae_add_measure_iff.2 ⟨Measure.ae_smul_measure hp.ae_map_mem_Icc _,
      Measure.ae_smul_measure hp'.ae_map_mem_Icc _⟩)
  exact ⟨q, ⟨hq, hqT⟩, h⟩

/-- **Two minimizers are equal almost everywhere.** Let `V` be strictly convex at the midpoint of
two different laws of monotone paths, and let `P` be a lower bound of `V + S`. If `V + S` is at most
`P` at the monotone paths `p` and `p'`, then `p = p'` almost everywhere. -/
theorem ae_eq_of_add_isingEntropy_le
    (hV : ∀ q p p' : ℝ → ℝ, IsMonotonePath T q → IsMonotonePath T p → IsMonotonePath T p' →
      𝓛[q] = ENNReal.ofReal (1 / 2) • 𝓛[p] + ENNReal.ofReal (1 / 2) • 𝓛[p'] → 𝓛[p] ≠ 𝓛[p'] →
        V q < 1 / 2 * V p + 1 / 2 * V p')
    (hP : ∀ q, IsMonotonePath T q → (P : EReal) ≤ (V q : EReal) + isingEntropy q) {p p' : ℝ → ℝ}
    (hp : IsMonotonePath T p) (hp' : IsMonotonePath T p')
    (h : (V p : EReal) + isingEntropy p ≤ P) (h' : (V p' : EReal) + isingEntropy p' ≤ P) :
    p =ᵐ[volume.restrict (Ioo 0 1)] p' := by
  refine ae_eq_of_monotoneOn_of_map_eq hp.aemeasurable hp'.aemeasurable
    (ae_restrict_mem measurableSet_Ioo) hp.monotoneOn hp'.monotoneOn (of_not_not fun hne => ?_)
  obtain ⟨q, hq, hlaw⟩ := hp.exists_map_eq_add hp' (a := 1 / 2) (b := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  have hS {p : ℝ → ℝ} (h : (V p : EReal) + isingEntropy p ≤ P) :
      isingEntropy p ≤ ((P - V p : ℝ) : EReal) := by
    rw [EReal.coe_sub]
    exact (EReal.le_sub_iff_add_le (by simp) (by simp)).2 (by rwa [add_comm])
  have h1 := isingEntropy_le_sum_of_map_eq (s := Finset.univ) (c := fun _ : Fin 2 => 1 / 2)
    (Q := ![p, p']) (b := ![P - V p, P - V p']) hq (fun _ _ => by norm_num)
    (fun i _ => by fin_cases i <;> assumption) (by rw [Fin.sum_univ_two]; exact hlaw)
    (fun i _ => by fin_cases i; exacts [hS h, hS h'])
  have h2 := (hP q hq).trans (add_le_add_right h1 _)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, Fin.sum_univ_two] at h2
  have h3 := hV q p p' hq hp hp' hlaw hne
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  linarith

/-- **A strictly convex functional has exactly one minimizer.** Let `V` be continuous along monotone
paths and strictly convex at the midpoint of two different laws. If the infimum of `V + S` over the
monotone paths is a real number `P`, then it is attained, and all minimizers are equal almost
everywhere. -/
theorem IsPathContinuous.exists_isMonotonePath_eq_and_forall_ae_eq (hc : IsPathContinuous T V)
    (hV : ∀ q p p' : ℝ → ℝ, IsMonotonePath T q → IsMonotonePath T p → IsMonotonePath T p' →
      𝓛[q] = ENNReal.ofReal (1 / 2) • 𝓛[p] + ENNReal.ofReal (1 / 2) • 𝓛[p'] → 𝓛[p] ≠ 𝓛[p'] →
        V q < 1 / 2 * V p + 1 / 2 * V p')
    (hP : (⨅ (q : ℝ → ℝ) (_ : IsMonotonePath T q), (V q : EReal) + isingEntropy q) = P) :
    ∃ p, IsMonotonePath T p ∧ (V p : EReal) + isingEntropy p = P ∧
      ∀ p', IsMonotonePath T p' → (V p' : EReal) + isingEntropy p' = P →
        p' =ᵐ[volume.restrict (Ioo 0 1)] p := by
  obtain ⟨p, hp, h⟩ := hc.exists_isMonotonePath_eq hP
  exact ⟨p, hp, h, fun p' hp' h' => ae_eq_of_add_isingEntropy_le hV
    (fun q hq => hP.symm.trans_le (iInf₂_le q hq)) hp' hp h'.le h.le⟩

/-- **The variational problem of the Ising perceptron has exactly one minimizer** for `α > 0`, if
the terminal function `f` has bounded first and second derivatives and if `f''` is bounded below by
a positive number on every bounded interval. For `α = 0` the functional is the entropy. -/
theorem exists_isMonotonePath_eq_perceptronParisiValue_and_forall_ae_eq {f : ℝ → ℝ}
    {D D₂ α : ℝ} (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (h : ∀ R, ∃ κ > 0, ∀ x, |x| ≤ R → κ ≤ deriv (deriv f) x) (hα : 0 < α) :
    ∃ p, IsMonotonePath 1 p ∧ ((α * monotonePathRecursion f 1 p : ℝ) : EReal) + isingEntropy p =
        perceptronParisiValue f α ∧
      ∀ p', IsMonotonePath 1 p' → ((α * monotonePathRecursion f 1 p' : ℝ) : EReal) +
        isingEntropy p' = perceptronParisiValue f α → p' =ᵐ[volume.restrict (Ioo 0 1)] p := by
  have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have hm := hf.continuous.measurable
  refine ((isPathContinuous_monotonePathRecursion hm hO 1).const_mul
    α).exists_isMonotonePath_eq_and_forall_ae_eq (fun q p p' hq hp hp' hlaw hne => ?_)
    ((iInf_isMonotonePath_eq hm hO α).trans (coe_perceptronParisiValue hm hO hα.le).symm)
  have h1 := mul_lt_mul_of_pos_left (monotonePathRecursion_lt_of_map_eq hf hD hf' hD₂ h
    one_half_pos one_half_pos hq hp hp' hlaw hne) hα
  linarith

end SpinGlasses
