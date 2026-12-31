/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherIntegrableUpperBound
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherEndpointValues
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherIntegrableLowerBound
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# A bound on the variational value by a higher temperature

For numbers `x a ≥ 0` and `0 < t ≤ 1` we have `(∑ a, x a) ^ t ≤ ∑ a, x a ^ t`. So the free energy
`log ∑ σ, exp (E σ)` is at most `t⁻¹ log ∑ σ, exp (t E σ)`. This file passes to the limit and proves
the same bound for the variational value of the perceptron with a teacher at one overlap `s`:
`log 2 + P_f(s) ≤ t⁻¹ (log 2 + P_{t f}(s))`.

With the annealed bound for `t f` this gives an upper bound that depends on `t`. The annealed bound
for `t = 1` is weak at the overlaps near `± 1`, where there are few configurations. There a small
number `t` is better.

## Main results

* `SpinGlasses.teacherParisiValue_le_inv_mul_sub_log_two`: the bound by the value of `t f`.
* `SpinGlasses.teacherParisiValue_le_inv_mul_annealed`: the annealed bound for `t f`.

## References

* No source is known for these statements.
-/

public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {f : Θ → ℝ → ℝ → ℝ} {a : Θ × ℝ → ℝ} {α s : ℝ}

/-- The activation function `f` at the overlap `s` with the teacher. The type is the pair `(θ, z)`
of the type of the pattern and the field of the teacher. -/
local notation "atOverlap[" f ", " s "]" => fun (θ : Θ × ℝ) (y : ℝ) =>
  f (Prod.fst θ) (Prod.snd θ) (s * Prod.snd θ + √(1 - s ^ 2) * y)

/-- The law of the type, the field of the teacher and an independent standard Gaussian variable. -/
local notation "teacherLaw[" ν "]" =>
  Measure.prod (Measure.prod ν (gaussianReal 0 1)) (gaussianReal 0 1)

/-- The limit of the free energy of the configurations with an overlap in a closed ball, for
`f ≤ a`. -/
private theorem tendsto_integral_log_sum_exp_closedBall_of_le {r : ℝ} (hr : 0 < r)
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hm : Measurable a) (ha : Integrable a (ν.prod (gaussianReal 0 1)))
    (hle : ∀ θ z y, f θ z y ≤ a (θ, z)) (hI : Metric.closedBall s r ⊆ Ioo (-1) 1)
    [DecidablePred (· ∈ Metric.closedBall s r)]
    (hi : ∀ᶠ s in 𝓝ˢ (Metric.closedBall s r), Integrable (uncurry atOverlap[f, s]) teacherLaw[ν])
    (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, Real.log (
      ∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ N, σ] ∈ Metric.closedBall s r},
        Real.exp (∑ i, teacherEnergy[N, f, τ N] σ.val (x i)))
          ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop
            (𝓝 (Real.log 2 + ⨆ s : Metric.closedBall s r, teacherParisiValue ν f α s)) := by
  rw [← Metric.isClosed_closedBall.closure_eq] at hI hi
  obtain ⟨h1, h2, h3⟩ := eventually_integrable_sub_and_upper_tails_of_le hf hm ha hle hi
  refine tendsto_integral_log_sum_exp_mem_of_uniform_upper_tails hf hm ha (fun _ _ _ => rfl) hI ?_
    (Metric.nonempty_closedBall.2 hr.le) h1 h2 h3 hα hM τ
  rw [interior_closedBall s hr.ne', closure_ball s hr.ne']

/-- The free energy of the configurations with an overlap in `I`, at a higher temperature. -/
private theorem integral_log_sum_exp_mem_le_inv_mul
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) {N : ℕ} (hN : N ≠ 0) (M : ℕ)
    (τ : Fin N → ℤˣ) {I : Set ℝ} [DecidablePred (· ∈ I)]
    (hi : ∀ s ∈ I, Integrable (uncurry atOverlap[f, s]) teacherLaw[ν]) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) :
    ∫ x, Real.log (∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I},
      Real.exp (∑ i, teacherEnergy[N, f, τ] σ.val (x i)))
        ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) ≤
      t⁻¹ * ∫ x, Real.log (∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I},
        Real.exp (∑ i, teacherEnergy[N, fun θ z y => t * f θ z y, τ] σ.val (x i)))
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) := by
  have hE (σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I}) :=
    (integrable_and_integral_sum_teacherEnergy hf hN M τ σ.val (hi _ σ.property)).1
  have h := integral_log_sum_exp_le_inv_mul hE ht0 ht1
  simp only [Finset.mul_sum] at h
  exact h

/-- **The variational value at a higher temperature is an upper bound.** Let `f θ z y ≤ a θ z` for
an integrable function `a`, and let `f` be integrable at the overlaps near `s ∈ (-1, 1)`. For
`0 < t ≤ 1` the variational value of `f` is at most the value of `t f` in this sense: the free
energies per spin satisfy `F ≤ t⁻¹ F_t`, where `F = log 2 + teacherParisiValue ν f α s`. -/
theorem teacherParisiValue_le_inv_mul_sub_log_two
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hm : Measurable a) (ha : Integrable a (ν.prod (gaussianReal 0 1)))
    (hle : ∀ θ z y, f θ z y ≤ a (θ, z)) (hs : s ∈ Ioo (-1) 1)
    (hi : ∀ᶠ s in 𝓝 s, Integrable (uncurry atOverlap[f, s]) teacherLaw[ν]) (hα : 0 < α) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    teacherParisiValue ν f α s ≤
      t⁻¹ * (teacherParisiValue ν (fun θ z y => t * f θ z y) α s + Real.log 2) - Real.log 2 := by
  classical
  have hle' (θ : Θ) (z y : ℝ) : t * f θ z y ≤ t * a (θ, z) := by gcongr; exact hle θ z y
  have hf' : Measurable fun x : Θ × ℝ × ℝ => t * f x.1 x.2.1 x.2.2 := hf.const_mul t
  have hi' {s : ℝ} (h : Integrable (uncurry atOverlap[f, s]) teacherLaw[ν]) :
      Integrable (uncurry atOverlap[fun θ z y => t * f θ z y, s]) teacherLaw[ν] := h.const_mul t
  have hcont {f : Θ → ℝ → ℝ → ℝ} {a : Θ × ℝ → ℝ} {s : ℝ}
      (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
      (hm : Measurable a) (ha : Integrable a (ν.prod (gaussianReal 0 1)))
      (hle : ∀ θ z y, f θ z y ≤ a (θ, z)) (hs : s ∈ Ioo (-1) 1)
      (hi : ∀ᶠ s in 𝓝 s, Integrable (uncurry atOverlap[f, s]) teacherLaw[ν]) :
      ContinuousAt (teacherParisiValue ν f α) s := by
    obtain ⟨h1, h2, h3⟩ := eventually_integrable_sub_and_upper_tails_of_le hf hm ha hle hi
    exact continuousAt_teacherParisiValue_of_uniform_upper_tails hf hm ha (fun _ _ _ => rfl) hs
      h1 h2 h3 hα
  suffices h : ∀ c > teacherParisiValue ν (fun θ z y => t * f θ z y) α s,
      t * (teacherParisiValue ν f α s + Real.log 2) - Real.log 2 ≤ c by
    rw [le_sub_iff_add_le, le_inv_mul_iff₀ ht0, ← sub_le_iff_le_add]
    exact le_of_forall_gt_imp_ge_of_dense h
  intro c hc
  have hct := hcont hf' (hm.const_mul t) (ha.const_mul t) hle' hs (hi.mono fun _ => hi')
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((hct.eventually_le_const hc).and
      ((eventually_eventually_nhds.2 hi).and (isOpen_Ioo.mem_nhds hs)))
  have hsI : s ∈ Metric.closedBall s r := Metric.mem_closedBall_self hr.le
  have hI : Metric.closedBall s r ⊆ Ioo (-1) 1 := fun u hu => (hrs hu).2.2
  have hiI : ∀ᶠ s in 𝓝ˢ (Metric.closedBall s r),
      Integrable (uncurry atOverlap[f, s]) teacherLaw[ν] :=
    eventually_nhdsSet_iff_forall.2 fun u hu => (hrs hu).2.1
  have hM := tendsto_natCeil_mul_natCast_div hα.le
  have hbdd : BddAbove (range fun u : Metric.closedBall s r => teacherParisiValue ν f α u) := by
    rw [← image_eq_range]
    exact (isCompact_closedBall s r).bddAbove_image fun u hu =>
      (hcont hf hm ha hle (hI hu) (hrs hu).2.1).continuousWithinAt
  have h1 := tendsto_integral_log_sum_exp_closedBall_of_le hr hf hm ha hle hI hiI hα hM 1
  have h2 := tendsto_integral_log_sum_exp_closedBall_of_le hr hf' (hm.const_mul t)
    (ha.const_mul t) hle' hI (hiI.mono fun _ => hi') hα hM 1
  have h3 := le_of_tendsto_of_tendsto h1 (h2.const_mul t⁻¹) (by
    filter_upwards [eventually_ne_atTop 0] with N hN
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (integral_log_sum_exp_mem_le_inv_mul hf hN _ _
      (fun u hu => (hrs hu).2.1.self_of_nhds) ht0 ht1) (by positivity))
  have : Nonempty (Metric.closedBall s r) := ⟨⟨s, hsI⟩⟩
  have h4 : ⨆ u : Metric.closedBall s r, teacherParisiValue ν (fun θ z y => t * f θ z y) α u ≤ c :=
    ciSup_le fun u => (hrs u.property).1
  have h5 := (add_le_add_right (le_ciSup hbdd ⟨s, hsI⟩) (Real.log 2)).trans h3
  rw [le_inv_mul_iff₀ ht0] at h5
  linarith

/-- **The annealed bound at a higher temperature.** Under the conditions of
`teacherParisiValue_le_inv_mul_sub_log_two` the variational value is at most
`t⁻¹ (α 𝔼 log 𝔼_y exp (t f) + H(s)) - log 2` for `0 < t ≤ 1`, where
`H(s) = binEntropy ((1 + s) / 2)`. For `t = 1` this is the annealed bound. For overlaps `s` near
`± 1` the entropy `H(s)` is small, and a small number `t` can give a much better bound. -/
theorem teacherParisiValue_le_inv_mul_annealed
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hm : Measurable a) (ha : Integrable a (ν.prod (gaussianReal 0 1)))
    (hle : ∀ θ z y, f θ z y ≤ a (θ, z)) (hs : s ∈ Ioo (-1) 1)
    (hi : ∀ᶠ s in 𝓝 s, Integrable (uncurry atOverlap[f, s]) teacherLaw[ν]) (hα : 0 < α) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    teacherParisiValue ν f α s ≤
      t⁻¹ * (α * ∫ θ, Real.log (∫ y, Real.exp (t * atOverlap[f, s] θ y) ∂gaussianReal 0 1)
        ∂ν.prod (gaussianReal 0 1) + Real.binEntropy ((1 + s) / 2)) - Real.log 2 := by
  obtain ⟨h1, h2, -⟩ := eventually_integrable_sub_and_upper_tails_of_le (hf.const_mul t)
    (hm.const_mul t) (ha.const_mul t) (fun θ z y => mul_le_mul_of_nonneg_left (hle θ z y) ht0.le)
      (hi.mono fun _ h => h.const_mul t)
  have h3 := teacherParisiValue_le_annealed (f := fun θ z y => t * f θ z y)
    (isIntegrableActivation_atOverlap (h := fun θ z y => t * f θ z y - t * a (θ, z))
      (hf.const_mul t) (hm.const_mul t) (ha.const_mul t) (fun _ _ _ => rfl) h1.self_of_nhds
        h2.self_of_nhds) hα hs
  refine (teacherParisiValue_le_inv_mul_sub_log_two hf hm ha hle hs hi hα ht0 ht1).trans ?_
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.1 h3)
    (inv_nonneg.2 ht0.le)) _

end SpinGlasses
