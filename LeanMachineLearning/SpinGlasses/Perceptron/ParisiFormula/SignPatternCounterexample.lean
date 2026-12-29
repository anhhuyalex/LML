/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiAeMem
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternLawUniversality
public import Mathlib.NumberTheory.Real.Irrational
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct

/-!
# Random signs and a discontinuous activation function

The limit theorem for patterns with random signs assumes that the activation function is continuous
at almost every point for the Gaussian law. This file shows that a bounded measurable function is
not enough. Let `f` be the indicator function of the rational numbers, and let the number of
patterns be `N`. The field of a pattern with signs is `z / √N` with an integer `z`.

* If `N` is a square, then every field is rational, and the free energy per spin is `1`.
* If `N = 4 n + 3`, then `√N` is irrational and `z` is odd, so `z ≠ 0`. Every field is irrational,
  and the free energy per spin is `0`.

Hence the free energy per spin has no limit.

## Main results

* `SpinGlasses.not_tendsto_integral_perceptronFreeEnergy_rademacher_indicator_rat`

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Remark 8.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open TauCeti.Probability

namespace SpinGlasses

variable {N M : ℕ} {f : ℝ → ℝ}

/-- If the activation function has the same value `c` at all fields, then the free energy is
`M c`. -/
theorem perceptronFreeEnergy_eq_mul_of_forall_eq {x : Fin M → Fin N → ℝ} {c : ℝ}
    (h : ∀ (a : Fin M) (σ : Fin N → ℤˣ), f patternField[N, σ, x a] = c) :
    perceptronFreeEnergy f x = M * c := by
  simp only [perceptronFreeEnergy_def, h]
  simp

/-- For patterns with entries `± 1` the field is an integer divided by `√N`, and the integer is odd
if `N` is odd. -/
theorem exists_patternField_eq_int_mul (σ : Fin N → ℤˣ) {x : Fin N → ℝ}
    (hx : ∀ i, ∃ u : ℤˣ, x i = ((u : ℤ) : ℝ)) :
    ∃ z : ℤ, patternField[N, σ, x] = (√(N : ℝ))⁻¹ * z ∧ (Odd N → Odd z) := by
  choose u hu using hx
  refine ⟨∑ i, ((σ i * u i : ℤˣ) : ℤ), ?_, fun hN => ?_⟩
  · simp [dotProduct, hu, Finset.mul_sum, mul_assoc]
  · have h : (2 : ℤ) ∣ ∑ i, (((σ i * u i : ℤˣ) : ℤ) - 1) := Finset.dvd_sum fun i _ => by
      rcases Int.units_eq_one_or (σ i * u i) with h | h <;> simp [h]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h
    obtain ⟨m, hm⟩ := hN
    obtain ⟨l, hl⟩ := h
    have hm' : (N : ℤ) = 2 * m + 1 := by exact_mod_cast hm
    exact ⟨l + m, by linarith⟩

/-- Almost surely all entries of the patterns with random signs are signs. -/
theorem ae_forall_exists_eq_units_rademacher (M N : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => rademacherMeasure),
      ∀ a i, ∃ u : ℤˣ, x a i = ((u : ℤ) : ℝ) :=
  Measure.ae_forall_pi_of_ae _ (Measure.ae_forall_pi_of_ae _
    (P := fun y => ∃ u : ℤˣ, y = ((u : ℤ) : ℝ)) (ae_eq_one_or_eq_neg_one_rademacherMeasure.mono
      fun x hx => by
      rcases hx with rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨-1, by simp⟩))

/-- **The limit theorem for random signs needs a condition on the discontinuities** (OpenAI,
Remark 8.6). For the indicator function of the rational numbers and `N` patterns with random signs,
the free energy per spin does not converge. -/
theorem not_tendsto_integral_perceptronFreeEnergy_rademacher_indicator_rat (c : ℝ) :
    ¬ Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy
        ((Set.range ((↑) : ℚ → ℝ)).indicator 1) x ∂(Measure.pi fun _ : Fin N =>
          Measure.pi fun _ : Fin N => rademacherMeasure)) atTop (𝓝 c) := by
  intro hlim
  -- the free energy per spin when all fields give the same value
  have hval {N : ℕ} (hN : N ≠ 0) {v : ℝ} (h : ∀ (σ : Fin N → ℤˣ) (x : Fin N → ℝ),
      (∀ i, ∃ u : ℤˣ, x i = ((u : ℤ) : ℝ)) →
        (Set.range ((↑) : ℚ → ℝ)).indicator (1 : ℝ → ℝ) patternField[N, σ, x] = v) :
      (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy ((Set.range ((↑) : ℚ → ℝ)).indicator 1) x
        ∂(Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin N => rademacherMeasure) = v := by
    rw [integral_congr_ae ((ae_forall_exists_eq_units_rademacher N N).mono fun x hx =>
      perceptronFreeEnergy_eq_mul_of_forall_eq fun a σ => h σ (x a) (hx a))]
    simp [hN]
  -- along the squares the value is `1`
  have h1 : c = 1 := by
    refine tendsto_nhds_unique (hlim.comp (tendsto_atTop_mono (fun n : ℕ => (by nlinarith :
      n ≤ (n + 1) ^ 2)) tendsto_id)) (tendsto_const_nhds.congr fun n => ?_)
    refine (hval (by positivity) fun σ x hx => ?_).symm
    obtain ⟨z, hz, -⟩ := exists_patternField_eq_int_mul σ hx
    rw [hz, Set.indicator_of_mem, Pi.one_apply]
    exact ⟨((n : ℚ) + 1)⁻¹ * z, by push_cast; rw [Real.sqrt_sq (by positivity)]⟩
  -- along `4 n + 3` the value is `0`
  have h0 : c = 0 := by
    refine tendsto_nhds_unique (hlim.comp (tendsto_atTop_mono (fun n : ℕ => (by lia :
      n ≤ 4 * n + 3)) tendsto_id)) (tendsto_const_nhds.congr fun n => ?_)
    refine (hval (by lia) fun σ x hx => ?_).symm
    obtain ⟨z, hz, hodd⟩ := exists_patternField_eq_int_mul σ hx
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact absurd (hodd ⟨2 * n + 1, by ring⟩) (by simp)
    have hirr : Irrational √((4 * n + 3 : ℕ) : ℝ) := by
      refine irrational_sqrt_natCast_iff.2 ?_
      rintro ⟨m, hm⟩
      have := congrArg (· % 4) hm
      rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩ <;> ring_nf at this <;> lia
    exact hz ▸ Set.indicator_of_notMem (hirr.inv.mul_intCast hz0) _
  exact one_ne_zero (h1.symm.trans h0)

end SpinGlasses
