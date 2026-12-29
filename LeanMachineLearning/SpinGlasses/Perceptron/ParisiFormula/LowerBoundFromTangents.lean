/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Order.MonotoneMaximizer
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathVariance
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRefinement

/-!
# A lower bound of the variational functional from two tangents

The functional of the Ising perceptron is `v + S(q)`, where `v` is the energy of the path `q` and
`S(q)` is the supremum of `ℓ(h) + ½ ∫ h q` over the field paths `h`. Suppose that `v` and `ℓ` have
lower bounds by tangents, with functions `A` and `B`. If for each value `s` of `q` there is `t` with
`A s + B t + c₀ ≤ t s`, then the maximizer `t` is a nondecreasing function of `s`. So it gives a
field path, and the two tangents give a lower bound of `v + S(q)`.

This is the common step of the criterion for replica symmetry (`ReplicaSymmetryCriterion.lean`) and
of the first-order condition for a pair of paths (`FirstOrderCondition.lean`).

## Main results

* `SpinGlasses.IsStepPath.exists_fieldPath_forall_mul_le`: a trial field for a path.
* `SpinGlasses.IsStepPath.le_add_isingEntropy_of_tangent`: the lower bound from two tangents.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace SpinGlasses

variable {A B : ℝ → ℝ} {a b c₀ v R : ℝ} {k : ℕ} {ζ q : ℕ → ℝ}

/-- **A trial field for a path.** Let `B` be continuous on `[0, R]`. If for each value `v` of the
path `q` there is `t ∈ [0, R]` with `A v + B t ≤ t v`, then there is one field path `h` with values
in `[0, R]` and with the partition of `q`, such that `A (q p) + B (h p) ≤ h p * q p` for all `p`. -/
theorem IsStepPath.exists_fieldPath_forall_mul_le (hq : IsStepPath k ζ q)
    (hB : ContinuousOn B (Icc 0 R))
    (h : ∀ p < k, ∃ t ∈ Icc 0 R, A (q (p + 1)) + B t ≤ t * q (p + 1)) :
    ∃ h : ℕ → ℝ, IsStepPath k ζ h ∧ h k ≤ R ∧
      ∀ p < k, A (q (p + 1)) + B (h (p + 1)) ≤ h (p + 1) * q (p + 1) := by
  have hk : 0 < k := by
    by_contra h0
    obtain rfl : k = 0 := by omega
    exact zero_ne_one (hq.weight_zero.symm.trans hq.weight_last)
  obtain ⟨t, ht, -⟩ := h 0 hk
  obtain ⟨H, hH, hmax⟩ := isCompact_Icc.exists_monotone_forall_mul_sub_le ⟨t, ht⟩ hB
  refine ⟨_, hq.comp_monotoneOn (hH.monotoneOn _) (hmax 0).1.1, ?_, fun p hp => ?_⟩
  · simpa only [hk.ne', ite_false] using (hmax _).1.2
  obtain ⟨t, ht, hle⟩ := h p hp
  have := (hmax (q (p + 1))).2 t ht
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
  linarith

/-- **The lower bound from two tangents.** Let `v` be a number with the tangent bound
`a - ½ ∫ A (q u) du ≤ v`, and let the field functional have the tangent bound
`b - ½ ∫ B (h u) du ≤ ℓ(h)` for all paths `h` with values in `[0, R]`. If for each value `s` of the
path `q` there is `t ∈ [0, R]` with `A s + B t + c₀ ≤ t s`, then `v + S(q) ≥ a + b + c₀ / 2`. -/
theorem IsStepPath.le_add_isingEntropy_of_tangent (hq : IsStepPath k ζ q)
    (hB : ContinuousOn B (Icc 0 R))
    (hv : a - (∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * A (q (p + 1))) / 2 ≤ v)
    (hℓ : ∀ h, IsStepPath k ζ h → h k ≤ R →
      b - (∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * B (h (p + 1))) / 2 ≤
        isingFieldFunctional k ζ h)
    (hAB : ∀ p < k, ∃ t ∈ Icc 0 R, A (q (p + 1)) + B t + c₀ ≤ t * q (p + 1)) :
    ((a + b + c₀ / 2 : ℝ) : EReal) ≤ (v : EReal) + isingEntropy (stepPath k ζ q) := by
  obtain ⟨h, hh, hhR, hle⟩ := hq.exists_fieldPath_forall_mul_le (A := fun s => A s + c₀) hB
    fun p hp => by simpa only [add_right_comm] using hAB p hp
  have h3 : ∫ u in (0 : ℝ)..1, stepPath k ζ h u * stepPath k ζ q u =
      ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (h (p + 1) * q (p + 1)) := by
    have e := hq.integral_eq_sum (g := fun u => stepPath k ζ h u * stepPath k ζ q u)
      (c := fun p => h (p + 1) * q (p + 1))
      (fun i hi u hu => by rw [hq.stepPath_of_mem_Ico hi hu, hh.stepPath_of_mem_Ico hi hu])
      k.zero_le
    rwa [hq.weight_zero, Nat.Ico_zero_eq_range] at e
  have h4 := Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hle p (Finset.mem_range.1 hp))
    (hq.weight_sub_nonneg (Finset.mem_range.1 hp))
  have h5 : ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * c₀ = c₀ := by
    rw [← Finset.sum_mul, hq.sum_weight_sub, one_mul]
  simp only [mul_add, Finset.sum_add_distrib, h5] at h4
  refine le_trans ?_ (add_le_add_right (le_isingEntropy (stepPath k ζ q) hh) _)
  rw [← EReal.coe_add, h3]
  exact EReal.coe_le_coe_iff.2 (by linarith [hℓ h hh hhR])

end SpinGlasses
