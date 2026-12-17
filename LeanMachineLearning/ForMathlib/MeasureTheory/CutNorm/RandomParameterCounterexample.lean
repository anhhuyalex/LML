/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.CutNorm.Basic
public import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
public import Mathlib.Probability.Kernel.Representation

/-!
# The compactness theorem for the cut norm fails with a random parameter

The compactness theorem of Lovász and Szegedy says that functions `W N (u, v)` with values in
`[0, 1]` converge in the cut norm along a subsequence, after measure preserving changes of `u` and
`v`. Let the functions depend also on a parameter `w ∈ [0, 1]`, and let the changes of variables
depend on `w`. The statement with the average over `w` of the cut norm is false: if `W N (w, u, v)`
is the `N`-th of a sequence of independent fair bits that are functions of `w`, then the functions
do not depend on `u` and `v`, so the changes of variables have no effect, and a sequence of
independent bits has no subsequence that converges in `L¹`.

## Main results

* `exists_seq_forall_half_le_lintegral_abs_sub_add`: a sequence of bits on `[0, 1]` such that no
  function is near to two of them.
* `exists_seq_forall_eventually_le_lintegral_cutNorm`: the counterexample.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Theorem A.2.
-/

public section

open Filter
open scoped unitInterval ENNReal

namespace MeasureTheory

/-- There are measurable functions `r 0, r 1, …` on `[0, 1]` such that, for every measurable
function `m` and all `i ≠ j`, the sum of the distances in `L¹` of `m` from `r i` and from `r j` is
at least `1 / 2`. The functions `r i` are independent fair bits. -/
theorem exists_seq_forall_half_le_lintegral_abs_sub_add :
    ∃ r : ℕ → I → I, (∀ i, Measurable (r i)) ∧ ∀ m : I → ℝ, Measurable m → ∀ i j, i ≠ j →
      2⁻¹ ≤ (∫⁻ w, ENNReal.ofReal |(r i w : ℝ) - m w|) +
        ∫⁻ w, ENNReal.ofReal |(r j w : ℝ) - m w| := by
  let ρ : Measure I := (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)
  have : IsProbabilityMeasure ρ := ⟨by simp [ρ, ENNReal.inv_two_add_inv_two]⟩
  obtain ⟨f, hf, hfρ⟩ := (Measure.infinitePi fun _ : ℕ => ρ).exists_measurable_map_eq
  refine ⟨fun i w => f w i, fun i => (measurable_pi_apply i).comp hf, fun m hm i j hij => ?_⟩
  have hinj : Function.Injective ![i, j] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have h2 : MeasurePreserving (fun w => (f w i, f w j)) volume (ρ.prod ρ) := by
    have h := (measurePreserving_finTwoArrow ρ).comp
      ((Measure.measurePreserving_restrict_infinitePi ρ hinj).comp ⟨hf, hfρ⟩)
    exact h
  have hd : Measurable fun z : I × I => ENNReal.ofReal |(z.1 : ℝ) - z.2| := by fun_prop
  calc (2⁻¹ : ℝ≥0∞) = ∫⁻ z, ENNReal.ofReal |(z.1 : ℝ) - z.2| ∂ρ.prod ρ := by
        rw [lintegral_prod _ hd.aemeasurable]
        simp [ρ, ← mul_add, ENNReal.inv_two_add_inv_two]
    _ = ∫⁻ w, ENNReal.ofReal |(f w i : ℝ) - f w j| := (h2.lintegral_comp hd).symm
    _ ≤ ∫⁻ w, (ENNReal.ofReal |(f w i : ℝ) - m w| + ENNReal.ofReal |(f w j : ℝ) - m w|) := by
        refine lintegral_mono fun w => ?_
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), abs_sub_comm (f w j : ℝ)]
        exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ = _ := lintegral_add_left (by fun_prop) _

/-- **A counterexample to the compactness theorem with a random parameter** (Panchenko,
Theorem A.2). There are functions `W N (w, u, v)` with values in `[0, 1]` such that, for every
function `g (w, u, v)` and all large `N`, the average over `w` of the cut norm of the difference of
`W N (w, T w u, T' w v)` and `g (w, u, v)` is at least `1 / 4`, for all changes of variables `T w`
and `T' w`. -/
theorem exists_seq_forall_eventually_le_lintegral_cutNorm :
    ∃ W : ℕ → I × (I × I) → I, (∀ N, Measurable (W N)) ∧
      ∀ g : I × (I × I) → I, Measurable g → ∀ᶠ N in atTop, ∀ T T' : I → I → I,
        4⁻¹ ≤ ∫⁻ w, ENNReal.ofReal (cutNorm volume volume fun z : I × I =>
          (W N (w, (T w z.1, T' w z.2)) : ℝ) - g (w, z)) := by
  obtain ⟨r, hr, h⟩ := exists_seq_forall_half_le_lintegral_abs_sub_add
  refine ⟨fun N p => r N p.1, fun N => (hr N).comp measurable_fst, fun g hg => ?_⟩
  set m : I → ℝ := fun w => ∫ z, (g (w, z) : ℝ)
  have hm : Measurable m := hg.subtype_val.stronglyMeasurable.integral_prod_right'.measurable
  have hle : ∀ N, ∫⁻ w, ENNReal.ofReal |(r N w : ℝ) - m w| ≤ ∫⁻ w, ENNReal.ofReal
      (cutNorm volume volume fun z : I × I => (r N w : ℝ) - g (w, z)) := fun N => by
    refine lintegral_mono fun w => ENNReal.ofReal_le_ofReal ?_
    have hgi : Integrable fun z : I × I => (g (w, z) : ℝ) :=
      integrable_coe_unitInterval (hg.comp measurable_prodMk_left)
    have h1 := norm_setIntegral_prod_le_cutNorm (μ := (volume : Measure I))
      (ν := (volume : Measure I)) ((integrable_const (r N w : ℝ)).sub hgi) .univ .univ
    rw [Set.univ_prod_univ, setIntegral_univ] at h1
    refine le_of_eq_of_le ?_ h1
    rw [← Measure.volume_eq_prod, integral_sub' (integrable_const _) hgi]
    simp [m]
  by_cases hN : ∃ N, ∫⁻ w, ENNReal.ofReal |(r N w : ℝ) - m w| < 4⁻¹
  · obtain ⟨N, hN⟩ := hN
    filter_upwards [eventually_gt_atTop N] with M hM T T'
    refine le_trans (le_of_not_gt fun hM' => ?_) (hle M)
    refine (h m hm N M hM.ne).not_gt ((ENNReal.add_lt_add hN hM').trans_eq ?_)
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  · exact .of_forall fun N T T' => (not_lt.1 fun h => hN ⟨N, h⟩).trans (hle N)

end MeasureTheory
