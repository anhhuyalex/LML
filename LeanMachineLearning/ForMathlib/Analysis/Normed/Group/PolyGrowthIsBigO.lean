/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.PolyGrowth
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Polynomial growth on finite products, as a big O relation

`Analysis/Normed/Group/PolyGrowth` bounds functions of a configuration `σ : R → E` by
`C * ∏ i, (1 + ‖σ i‖) ^ m`, with explicit constants. Here the same bounds are stated as
`F =O[l] fun a => ∏ i, (1 + ‖σ a i‖) ^ m` for a family of configurations `σ a`, so that sums,
products and constants are handled by the calculus of `Asymptotics.IsBigO` and only the degrees are
visible. With `l = ⊤` such a relation is a bound at every point (`Asymptotics.isBigO_top`).

## Main statements

* `Asymptotics.IsBigO.mul_prod_one_add_norm_pow`: the degrees of a product add up.
* `Asymptotics.IsBigO.mul_of_forall_norm_le`: a bounded factor does not change a bound.
* `Asymptotics.isBigO_prod_one_add_norm_pow_of_forall_norm_le`: a bounded function has polynomial
  growth of every degree.
* `Asymptotics.isBigO_comp_eval_prod_one_add_norm_pow`,
  `Asymptotics.isBigO_comp_injective_prod_one_add_norm_pow`: functions of one point, or of a
  subfamily of the points, of the configuration.
-/

@[expose] public section

open Filter

namespace Asymptotics

variable {α E E' G R R' : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup E']
  [SeminormedAddCommGroup G] [Fintype R] [Fintype R'] {l : Filter α} {σ : α → R → E} {m n : ℕ}

/-- The growth degrees of a product of two functions of a configuration add up. -/
theorem IsBigO.mul_prod_one_add_norm_pow {A : Type*} [SeminormedRing A] {F H : α → A}
    (hF : F =O[l] fun a => ∏ i, (1 + ‖σ a i‖) ^ m) (hH : H =O[l] fun a => ∏ i, (1 + ‖σ a i‖) ^ n) :
    (fun a => F a * H a) =O[l] fun a => ∏ i, (1 + ‖σ a i‖) ^ (m + n) := by
  simpa only [pow_add, Finset.prod_mul_distrib] using hF.mul hH

/-- A bounded factor does not change a bound, whatever the comparison function is. -/
theorem IsBigO.mul_of_forall_norm_le {A : Type*} [SeminormedRing A] {F H : α → A} {P : α → ℝ}
    {C : ℝ} (hF : F =O[l] P) (hH : ∀ a, ‖H a‖ ≤ C) : (fun a => F a * H a) =O[l] P := by
  simpa only [mul_one] using hF.mul (IsBigO.of_bound C (.of_forall fun a => by
    simpa only [norm_one, mul_one] using hH a) : H =O[l] fun _ => (1 : ℝ))

/-- A bounded function has polynomial growth of every degree. -/
theorem isBigO_prod_one_add_norm_pow_of_forall_norm_le {F : α → G} {C : ℝ}
    (hF : ∀ a, ‖F a‖ ≤ C) (m : ℕ) : F =O[l] fun a => ∏ i, (1 + ‖σ a i‖) ^ m := by
  refine .of_bound |C| (.of_forall fun a => (hF a).trans ((le_abs_self C).trans ?_))
  rw [Real.norm_of_nonneg (by positivity)]
  exact le_mul_of_one_le_right (abs_nonneg C)
    (Finset.one_le_prod₀ fun i _ => one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))

/-- A function of one point, of polynomial growth, evaluated at the image of one point of a
configuration under a norm-nonincreasing map. -/
theorem isBigO_comp_eval_prod_one_add_norm_pow {f : E' → G} {L : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ L * (1 + ‖x‖) ^ m) {g : E → E'} (hg : ∀ y, ‖g y‖ ≤ ‖y‖) (i : R) :
    (fun a => f (g (σ a i))) =O[l] fun a => ∏ j, (1 + ‖σ a j‖) ^ m := by
  refine .of_bound |L| (.of_forall fun a => (hf _).trans ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (le_abs_self L) ((pow_le_pow_left₀ (by positivity)
    (add_le_add_right (hg _) 1) _).trans (one_add_norm_pow_le_prod _ _ i))
    (by positivity) (abs_nonneg L)

/-- A function of a configuration, of polynomial growth, evaluated at distinct points of a larger
configuration through a norm-nonincreasing map. -/
theorem isBigO_comp_injective_prod_one_add_norm_pow {F : (R' → E') → G} {C : ℝ}
    (hF : ∀ τ, ‖F τ‖ ≤ C * ∏ i, (1 + ‖τ i‖) ^ m) {g : E → E'} (hg : ∀ y, ‖g y‖ ≤ ‖y‖)
    {e : R' → R} (he : Function.Injective e) :
    (fun a => F fun i => g (σ a (e i))) =O[l] fun a => ∏ j, (1 + ‖σ a j‖) ^ m := by
  refine .of_bound |C| (.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact norm_comp_le_prod_of_injective hF hg he (σ a)

end Asymptotics
