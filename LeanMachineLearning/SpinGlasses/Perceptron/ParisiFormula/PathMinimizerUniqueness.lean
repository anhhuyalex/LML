/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiMixture
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConvexityInLaw
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathWeights
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.MonotoneLawConvergence

/-!
# Uniqueness of the minimizer of a strictly convex functional of monotone paths

The variational value of the Ising perceptron is the infimum of `V(p) + S(p)` over the monotone
paths `p : (0, 1) → [0, 1]`. The entropy `S` is convex in the law of `p`. If `V` is strictly convex
in the law of `p`, then two minimizers have the same law. Monotone paths with the same law are equal
almost everywhere, so the minimizer is unique.

The argument uses the strict convexity only at the midpoint of the two minimizers. So it is stated
for every functional `V` with this property, and `V` can be a functional with a meaning on a part of
the paths only. If `V` is Lipschitz in `L¹`, then convexity of `V` is enough, because the entropy is
strictly convex. See `SpinGlasses.ae_eq_of_add_isingEntropy_le_of_forall_le_half_add` in the file
`EntropyStrictConvexity.lean`.

## Main results

* `SpinGlasses.IsMonotonePath.exists_map_eq_add`: a convex combination of the laws of two monotone
  paths is the law of a monotone path.
* `SpinGlasses.ae_eq_of_add_isingEntropy_le_of_forall_map_eq`: two minimizers are equal almost
  everywhere.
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

/-- **The entropy at the midpoint of two laws:** if `V + S` is at most `P` at two monotone paths `p`
and `p'`, and if the law of `q` is the average of their laws, then `S(q)` is at most `P` minus the
average of `V(p)` and `V(p')`. -/
private theorem isingEntropy_le_of_map_eq_half_add {q p p' : ℝ → ℝ} (hq : IsMonotonePath T q)
    (hp : IsMonotonePath T p) (hp' : IsMonotonePath T p')
    (hlaw : 𝓛[q] = ENNReal.ofReal (1 / 2) • 𝓛[p] + ENNReal.ofReal (1 / 2) • 𝓛[p'])
    (h : (V p : EReal) + isingEntropy p ≤ P) (h' : (V p' : EReal) + isingEntropy p' ≤ P) :
    isingEntropy q ≤ ((P - (1 / 2 * V p + 1 / 2 * V p') : ℝ) : EReal) := by
  have hS {p : ℝ → ℝ} (h : (V p : EReal) + isingEntropy p ≤ P) :
      isingEntropy p ≤ ((P - V p : ℝ) : EReal) := by
    rw [EReal.coe_sub]
    exact (EReal.le_sub_iff_add_le (by simp) (by simp)).2 (by rwa [add_comm])
  refine (isingEntropy_le_sum_of_map_eq (s := Finset.univ) (c := fun _ : Fin 2 => 1 / 2)
    (Q := ![p, p']) (b := ![P - V p, P - V p']) hq (fun _ _ => by norm_num)
    (fun i _ => by fin_cases i <;> assumption) (by rw [Fin.sum_univ_two]; exact hlaw)
    (fun i _ => by fin_cases i; exacts [hS h, hS h'])).trans_eq (congrArg _ ?_)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Two minimizers are equal almost everywhere.** Let `V + S` be at most `P` at the monotone paths
`p` and `p'`. Let `q` be a monotone path whose law is the average of the two laws. If the laws are
different, assume that `V(q)` is below the average of `V(p)` and `V(p')`, and that `P` is at most
`V(q) + S(q)`. Then `p = p'` almost everywhere. The condition is only about `q`, so `V` can be a
functional with a meaning on a part of the paths only. -/
theorem ae_eq_of_add_isingEntropy_le_of_forall_map_eq {p p' : ℝ → ℝ}
    (hp : IsMonotonePath T p) (hp' : IsMonotonePath T p')
    (hV : ∀ q, IsMonotonePath T q →
      𝓛[q] = ENNReal.ofReal (1 / 2) • 𝓛[p] + ENNReal.ofReal (1 / 2) • 𝓛[p'] → 𝓛[p] ≠ 𝓛[p'] →
        V q < 1 / 2 * V p + 1 / 2 * V p' ∧ (P : EReal) ≤ (V q : EReal) + isingEntropy q)
    (h : (V p : EReal) + isingEntropy p ≤ P) (h' : (V p' : EReal) + isingEntropy p' ≤ P) :
    p =ᵐ[volume.restrict (Ioo 0 1)] p' := by
  refine ae_eq_of_monotoneOn_of_map_eq hp.aemeasurable hp'.aemeasurable
    (ae_restrict_mem measurableSet_Ioo) hp.monotoneOn hp'.monotoneOn (of_not_not fun hne => ?_)
  obtain ⟨q, hq, hlaw⟩ := hp.exists_map_eq_add hp' (a := 1 / 2) (b := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨h1, hP⟩ := hV q hq hlaw hne
  have h2 := hP.trans (add_le_add_right (isingEntropy_le_of_map_eq_half_add hq hp hp' hlaw h h') _)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h2
  linarith

end SpinGlasses
