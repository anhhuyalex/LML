/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathOrder
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula

/-!
# The first variation of the field functional of the Ising perceptron

The field functional `ℓ` is the value of the recursion of a step path that starts from
`log cosh x - T / 2`. The derivative of this function is `tanh`, with values in `[-1, 1]`, and its
second derivative is `1 - tanh ^ 2`. So the general results for step paths apply.

## Main declarations

* `SpinGlasses.fieldDerivSecondMoment`: the numbers `ρ i = 𝔼 (U i' (Z i)) ^ 2` of a field path.
* `SpinGlasses.hasDerivWithinAt_isingFieldFunctional_segment`: the first variation of `ℓ`.
* `SpinGlasses.abs_isingFieldFunctional_sub_le`: `ℓ` is Lipschitz in `L¹` with the constant `1 / 2`.
* `SpinGlasses.isingFieldFunctional_le_of_forall_integral_le`: `ℓ` decreases in the order of the
  tail integrals.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace SpinGlasses

variable {T : ℝ} {k k' : ℕ} {ζ ζ' h h' : ℕ → ℝ}

/-- **The functions `x ↦ log cosh (x + h) + c` have bounded derivatives:** the first derivative is
`tanh (x + h)`, and the second one is `1 - tanh² (x + h)`. -/
theorem log_cosh_add_add_const_derivative_bounds (h c : ℝ) :
    Differentiable ℝ (fun x => Real.log (Real.cosh (x + h)) + c) ∧
      (∀ x, |deriv (fun x => Real.log (Real.cosh (x + h)) + c) x| ≤ 1) ∧
      Differentiable ℝ (deriv fun x => Real.log (Real.cosh (x + h)) + c) ∧
      ∀ x, |deriv (deriv fun x => Real.log (Real.cosh (x + h)) + c) x| ≤ 1 := by
  have h1 (x : ℝ) : HasDerivAt (fun x => Real.log (Real.cosh (x + h)) + c) (Real.tanh (x + h)) x :=
    ((Real.hasDerivAt_log_cosh _).comp_add_const x h).add_const c
  have e : (deriv fun x => Real.log (Real.cosh (x + h)) + c) = fun x => Real.tanh (x + h) :=
    funext fun x => (h1 x).deriv
  have h2 (x : ℝ) : HasDerivAt (fun x => Real.tanh (x + h)) (1 - Real.tanh (x + h) ^ 2) x :=
    (Real.hasDerivAt_tanh_one_sub_sq _).comp_add_const x h
  have ht (x : ℝ) : |Real.tanh x| ≤ 1 := (Real.abs_tanh_lt_one x).le
  refine ⟨fun x => (h1 x).differentiableAt, fun x => by rw [e]; exact ht _, ?_, fun x => ?_⟩
  · rw [e]; exact fun x => (h2 x).differentiableAt
  · rw [e, (h2 x).deriv, abs_of_nonneg (sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 (ht _)))]
    exact sub_le_self _ (sq_nonneg _)

/-- **The terminal functions of the field functional have bounded derivatives.** -/
theorem log_cosh_sub_const_derivative_bounds (c : ℝ) :
    Differentiable ℝ (fun x => Real.log (Real.cosh x) - c) ∧
      (∀ x, |deriv (fun x => Real.log (Real.cosh x) - c) x| ≤ 1) ∧
      Differentiable ℝ (deriv fun x => Real.log (Real.cosh x) - c) ∧
      ∀ x, |deriv (deriv fun x => Real.log (Real.cosh x) - c) x| ≤ 1 := by
  simpa only [add_zero, sub_eq_add_neg] using log_cosh_add_add_const_derivative_bounds 0 (-c)

/-- **The second moments `ρ i = 𝔼 (U i' (Z i)) ^ 2` of a field path** (Eq. (3.6)), where `U i` is
the function at level `i` of the recursion of `log cosh` and `Z i` is the chain that starts at `0`.
The path `ρ` of the paper has the value `ρ (i + 1)` on `[ζ i, ζ (i + 1))`. -/
noncomputable def fieldDerivSecondMoment (k : ℕ) (ζ h : ℕ → ℝ) (p : ℕ) : ℝ :=
  parisiDerivSecondMoment (fun x => Real.log (Real.cosh x)) k ζ (fun p => √(h (p + 1) - h p)) p 0

theorem fieldDerivSecondMoment_def (k : ℕ) (ζ h : ℕ → ℝ) (p : ℕ) :
    fieldDerivSecondMoment k ζ h p = parisiDerivSecondMoment (fun x => Real.log (Real.cosh x)) k ζ
      (fun p => √(h (p + 1) - h p)) p 0 := rfl

/-- **A last level with the weight `1` has no effect on the second moments** of the recursion that
starts from `log cosh`: it only adds a constant. A constant in the terminal function has no effect
either. -/
theorem parisiDerivSecondMoment_log_cosh_sub (a : ℝ) {ζ : ℕ → ℝ} (δ : ℕ → ℝ) (hζ : ζ k = 1) {p : ℕ}
    (hp : p ≤ k) : parisiDerivSecondMoment (fun x => Real.log (Real.cosh x) - a) (k + 1) ζ δ p =
      parisiDerivSecondMoment (fun x => Real.log (Real.cosh x)) k ζ δ p := by
  have hL := Real.lipschitzWith_log_cosh
  have e : parisiRecursion (fun x => Real.log (Real.cosh x) - a) 1 (fun q => ζ (k + q))
      (fun q => δ (k + q)) = fun x => Real.log (Real.cosh x) + (δ k ^ 2 / 2 - a) := by
    funext x
    simp only [parisiRecursion_succ, parisiRecursion_zero, add_zero, hζ, logMeanExp_one,
      sub_eq_add_neg _ a, log_integral_exp_log_cosh_add_const_gaussianReal]
    ring
  rw [parisiDerivSecondMoment_add_levels _ hp, e,
    parisiDerivSecondMoment_add_const hL.continuous.measurable hL.isBigO_one_add_abs]

/-- The second moments of a field path do not depend on the total variance `T`. -/
theorem stepPathDerivSecondMoment_log_cosh_sub (hh : IsStepPath k ζ h) {p : ℕ} (hp : p ≤ k) :
    stepPathDerivSecondMoment (fun x => Real.log (Real.cosh x) - T / 2) T k ζ h p =
      fieldDerivSecondMoment k ζ h p := by
  rw [stepPathDerivSecondMoment_def, parisiDerivSecondMoment_log_cosh_sub _ _ hh.weight_last hp,
    fieldDerivSecondMoment_def]
  refine congrFun (parisiDerivSecondMoment_congr _ hp (fun _ _ => rfl) fun q hq => ?_) 0
  rw [Function.update_of_ne (by omega)]

/-- The second moments of a field path are in `[0, 1]`. -/
theorem fieldDerivSecondMoment_mem_Icc (k : ℕ) (ζ h : ℕ → ℝ) (p : ℕ) :
    fieldDerivSecondMoment k ζ h p ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2, -⟩ := log_cosh_sub_const_derivative_bounds 0
  simp only [sub_zero] at h1 h2
  exact ⟨parisiDerivSecondMoment_nonneg _ _ _ _ _ _,
    (parisiDerivSecondMoment_le h1 h2 _ _ _ _ _).trans_eq (one_pow 2)⟩

/-- The second moments of a field path are nondecreasing in the level. -/
theorem fieldDerivSecondMoment_le_succ (ζ h : ℕ → ℝ) {p : ℕ} (hp : p < k) :
    fieldDerivSecondMoment k ζ h p ≤ fieldDerivSecondMoment k ζ h (p + 1) := by
  obtain ⟨h1, h2, -⟩ := log_cosh_sub_const_derivative_bounds 0
  simp only [sub_zero] at h1 h2
  exact parisiDerivSecondMoment_le_succ h1 h2 hp _ _ _

/-- **The first variation of the field functional** (Lemma 3.1, Eq. (3.5)): along the segment
between two field paths with the same partition, the derivative is
`-(1 / 2) ∑ i, (ζ (i + 1) - ζ i) (h' (i + 1) - h (i + 1)) ρ (i + 1)`. The end points of the segment
and equal values of the path are allowed. -/
theorem hasDerivWithinAt_isingFieldFunctional_segment (hh : IsStepPath k ζ h)
    (hh' : IsStepPath k ζ h') {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun a => isingFieldFunctional k ζ fun p => h p + a * (h' p - h p))
      (-(∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (h' (p + 1) - h (p + 1)) *
        fieldDerivSecondMoment k ζ (fun p => h p + a * (h' p - h p)) (p + 1)) / 2)
      (Icc 0 1) a := by
  have hT : ∀ {b : ℝ}, b ∈ Icc (0 : ℝ) 1 → h k + b * (h' k - h k) ≤ max (h k) (h' k) := by
    intro b hb
    have h1 : h k ≤ max (h k) (h' k) := le_max_left _ _
    have h2 : h' k ≤ max (h k) (h' k) := le_max_right _ _
    nlinarith [hb.1, hb.2, mul_le_mul_of_nonneg_left h2 hb.1,
      mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hb.2)]
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_sub_const_derivative_bounds (max (h k) (h' k) / 2)
  refine ((hasDerivWithinAt_stepPathRecursion_segment h1 h2 h3 h4 hh hh' (le_max_left _ _)
    (le_max_right _ _) ha).congr (fun b hb => ?_) ?_).congr_deriv ?_
  · exact isingFieldFunctional_eq_stepPathRecursion (hh.segment hh' hb) (hT hb)
  · exact isingFieldFunctional_eq_stepPathRecursion (hh.segment hh' ha) (hT ha)
  · refine congrArg (fun s => -s / 2) (Finset.sum_congr rfl fun p hp => ?_)
    rw [stepPathDerivSecondMoment_log_cosh_sub (hh.segment hh' ha)
      (Finset.mem_range.1 hp)]

/-- **The field functional is Lipschitz in `L¹`** with the constant `1 / 2` (Eq. (3.8)), for step
paths with any partitions. -/
theorem abs_isingFieldFunctional_sub_le (hh : IsStepPath k ζ h) (hh' : IsStepPath k' ζ' h') :
    |isingFieldFunctional k' ζ' h' - isingFieldFunctional k ζ h| ≤
      (∫ u in (0 : ℝ)..1, |stepPath k' ζ' h' u - stepPath k ζ h u|) / 2 := by
  have hL := lipschitzWith_log_cosh_sub_const (max (h k) (h' k') / 2)
  rw [isingFieldFunctional_eq_stepPathRecursion hh (le_max_left _ (h' k')),
    isingFieldFunctional_eq_stepPathRecursion hh' (le_max_right (h k) _)]
  refine (abs_stepPathRecursion_sub_le hL hh hh' (le_max_left _ _) (le_max_right _ _)).trans_eq ?_
  rw [NNReal.coe_one]
  ring

/-- **The field functional decreases in the order of the tail integrals,** as in Eq. (3.9). -/
theorem isingFieldFunctional_le_of_forall_integral_le (hh : IsStepPath k ζ h)
    (hh' : IsStepPath k' ζ' h')
    (hle : ∀ s ∈ Icc (0 : ℝ) 1, ∫ u in s..1, stepPath k ζ h u ≤ ∫ u in s..1, stepPath k' ζ' h' u) :
    isingFieldFunctional k' ζ' h' ≤ isingFieldFunctional k ζ h := by
  have hL := lipschitzWith_log_cosh_sub_const (max (h k) (h' k') / 2)
  rw [isingFieldFunctional_eq_stepPathRecursion hh (le_max_left _ (h' k')),
    isingFieldFunctional_eq_stepPathRecursion hh' (le_max_right (h k) _)]
  exact stepPathRecursion_le_of_forall_integral_le hL.continuous.measurable hL.isBigO_one_add_abs hh
    hh' (le_max_left _ _) (le_max_right _ _) hle

end SpinGlasses
