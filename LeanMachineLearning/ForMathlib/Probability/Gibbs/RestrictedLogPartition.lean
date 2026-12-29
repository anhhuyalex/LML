/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The free energy of a subset of the configurations

A free energy of the configurations in a set `A` is compared with a free energy of all
configurations, with positive weights that are very small outside of `A`. So results that need
positive weights apply to the set `A`.

## Main results

* `Finset.exists_pos_sum_eq_one_of_nonempty`: positive probability weights that are almost uniform
  on `A` and at most `ε` outside of `A`.
* `MeasureTheory.integral_log_sum_finset_exp_le`: the comparison of the mean free energies.
-/

public section

open MeasureTheory

/-- **Positive probability weights that are almost uniform on a set.** The weights outside the
nonempty set `A` are at most `ε`, and the weights on `A` are `|A|⁻¹` up to the factor
`1 + |X| ε`. -/
theorem Finset.exists_pos_sum_eq_one_of_nonempty {X : Type*} [Fintype X] {A : Finset X}
    (hA : A.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : X → ℝ, ((∀ x, 0 < w x) ∧ ∑ x, w x = 1) ∧
      (∀ x ∈ A, ((A.card : ℝ) * (1 + Fintype.card X * ε))⁻¹ ≤ w x ∧ w x ≤ (A.card : ℝ)⁻¹) ∧
        ∀ x ∉ A, w x ≤ ε := by
  classical
  have hA0 : (0 : ℝ) < A.card := Nat.cast_pos.2 hA.card_pos
  let v (x : X) : ℝ := if x ∈ A then (A.card : ℝ)⁻¹ else ε
  have hv (x : X) : 0 < v x := by simp only [v]; split_ifs <;> positivity
  have hsum : ∑ x, v x = 1 + (Aᶜ.card : ℝ) * ε := by
    rw [← Finset.sum_add_sum_compl A v, Finset.sum_congr rfl (fun x hx => ite_eq_left hx),
      Finset.sum_congr rfl (s₁ := Aᶜ) (fun x hx => ite_eq_right (Finset.mem_compl.1 hx))]
    simp [hA0.ne']
  have hD1 : 1 ≤ ∑ x, v x := by rw [hsum]; exact le_add_of_nonneg_right (by positivity)
  have hD2 : ∑ x, v x ≤ 1 + Fintype.card X * ε := by
    rw [hsum]; gcongr; exact Finset.card_le_univ _
  have hD0 := zero_lt_one.trans_le hD1
  refine ⟨fun x => v x / ∑ y, v y, ⟨fun x => div_pos (hv x) hD0, ?_⟩, fun x hx => ⟨?_, ?_⟩,
    fun x hx => ?_⟩
  · rw [← Finset.sum_div, div_self hD0.ne']
  · rw [mul_inv, ← div_eq_mul_inv]
    simp only [v, ite_eq_left hx]
    gcongr
  · exact (div_le_self (hv x).le hD1).trans_eq (ite_eq_left hx)
  · exact (div_le_self (hv x).le hD1).trans_eq (ite_eq_right hx)

/-- **Restricting a log-partition function to a set.** If the positive weights `w` are at least
`K⁻¹ c` on the set `A`, then the mean log-partition function of the set `A` with the constant weight
`c` exceeds the one of all points with the weights `w` by at most `log K`. -/
theorem MeasureTheory.integral_log_sum_finset_exp_le {X Ω : Type*} [Fintype X] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Finset X} (hA : A.Nonempty) {w : X → ℝ}
    (hw : ∀ x, 0 < w x) {K : ℝ} (hK : 0 < K) {c : ℝ} (hc : 0 < c)
    (hwK : ∀ x ∈ A, K⁻¹ * c ≤ w x) {E : Ω → X → ℝ}
    (hE : ∀ x, AEMeasurable (fun ω => E ω x) P) {B : Ω → ℝ} (hB : Integrable B P)
    (hb : ∀ᵐ ω ∂P, ∀ x, |E ω x| ≤ B ω) :
    ∫ ω, Real.log (c * ∑ x ∈ A, Real.exp (E ω x)) ∂P ≤
      ∫ ω, Real.log (∑ x, w x * Real.exp (E ω x)) ∂P + Real.log K := by
  have := hA.to_subtype
  have hX : Nonempty X := ⟨hA.choose⟩
  have hpos (ω : Ω) : 0 < ∑ x ∈ A, Real.exp (E ω x) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) hA
  have h1 : Integrable (fun ω => Real.log (c * ∑ x ∈ A, Real.exp (E ω x))) P := by
    simp only [Real.log_mul hc.ne' (hpos _).ne']
    refine (integrable_const _).add ?_
    simp only [← Finset.sum_coe_sort A]
    exact integrable_log_sum_exp_of_abs_le (E := fun ω (x : A) => E ω x) (fun x => hE x) hB
      (hb.mono fun ω h x => h x)
  have h2 : Integrable (fun ω => Real.log (∑ x, w x * Real.exp (E ω x))) P := by
    have h := integrable_log_sum_exp_of_abs_le (μ := P) (E := fun ω x => Real.log (w x) + E ω x)
      (fun x => (hE x).const_add _) ((integrable_const (∑ x, |Real.log (w x)|)).add hB)
      (hb.mono fun ω h x => (abs_add_le _ _).trans (add_le_add (Finset.single_le_sum
        (f := fun x => |Real.log (w x)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)) (h x)))
    simpa only [Real.exp_add, Real.exp_log (hw _)] using h
  refine (integral_mono h1 (h2.add (integrable_const (Real.log K))) fun ω => ?_).trans_eq (by
    rw [integral_add' h2 (integrable_const _)]; simp)
  have hcpos := mul_pos hc (hpos ω)
  have hle : K⁻¹ * (c * ∑ x ∈ A, Real.exp (E ω x)) ≤ ∑ x, w x * Real.exp (E ω x) := by
    rw [← mul_assoc, Finset.mul_sum]
    exact (Finset.sum_le_sum fun x hx => by gcongr; exact hwK x hx).trans
      (Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hw x).le (Real.exp_pos _).le)
  have h := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) hcpos.ne', Real.log_inv] at h
  simp only [Pi.add_apply]
  linarith
