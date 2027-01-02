/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.UniformOn
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.SignSumTail

/-!
# Small balls of the discrete cube

The sign vectors divided by `√n` that lie near a given point have an exponentially small uniform
mass, even when the distance only counts most of the coordinates.

## Main results

* `ProbabilityTheory.exists_forall_measureReal_uniformOn_sum_sub_sq_le`: balls around signs.
* `ProbabilityTheory.exists_forall_measureReal_uniformOn_sum_sq_sub_le`: balls around any point
  (Talagrand, *Mean Field Models for Spin Glasses*, Volume II, proof of Proposition 9.4.5).
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

/-- The uniform measure on the discrete cube is separated: the signs divided by `√N` that nearly
agree with given ones on a large set of coordinates have an exponentially small mass. -/
theorem exists_forall_measureReal_uniformOn_sum_sub_sq_le {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ < Real.log 2) : ∃ θ ρ : ℝ, 0 < θ ∧ 0 < ρ ∧ ∀ (ι : Type*) [Fintype ι] (t : ι → ℤˣ)
      (I : Finset ι), (1 - ρ) * Fintype.card ι ≤ I.card →
        (uniformOn Set.univ).real {s : ι → ℤˣ |
          ∑ i ∈ I, ((√(Fintype.card ι : ℝ))⁻¹ * ((s i : ℤ) : ℝ) -
            (√(Fintype.card ι : ℝ))⁻¹ * ((t i : ℤ) : ℝ)) ^ 2 ≤ θ} ≤
              Real.exp (-(δ * Fintype.card ι)) := by
  obtain ⟨c, hc, H⟩ := exists_lt_one_forall_measureReal_uniformOn_le_sum_units_mul_le hδ0 hδ
  refine ⟨1 - c, (1 - c) / 4, sub_pos.2 hc.2, div_pos (sub_pos.2 hc.2) four_pos,
    fun ι _ t I hI => ?_⟩
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  set N := Fintype.card ι with hNdef
  have hN : 0 < N := Fintype.card_pos
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsub : {s : ι → ℤˣ | ∑ i ∈ I, ((√(N : ℝ))⁻¹ * ((s i : ℤ) : ℝ) -
      (√(N : ℝ))⁻¹ * ((t i : ℤ) : ℝ)) ^ 2 ≤ 1 - c} ⊆
      {s | c * N ≤ ∑ i, ((s i : ℤ) : ℝ) * ((t i : ℤ) : ℝ)} := fun s hs => by
    have hsq (u : ℤˣ) : ((u : ℤ) : ℝ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    have hle (i : ι) : 1 - ((s i : ℤ) : ℝ) * ((t i : ℤ) : ℝ) ≤ 2 := by
      have := hsq (s i)
      have := hsq (t i)
      nlinarith [sq_nonneg (((s i : ℤ) : ℝ) + ((t i : ℤ) : ℝ))]
    have hI' : ∑ i ∈ I, (1 - ((s i : ℤ) : ℝ) * ((t i : ℤ) : ℝ)) ≤ (1 - c) * N / 2 := by
      have e (i : ι) : ((√(N : ℝ))⁻¹ * ((s i : ℤ) : ℝ) -
          (√(N : ℝ))⁻¹ * ((t i : ℤ) : ℝ)) ^ 2 =
          2 * (1 - ((s i : ℤ) : ℝ) * ((t i : ℤ) : ℝ)) / N := by
        rw [← mul_sub, mul_pow, inv_pow, Real.sq_sqrt hN'.le, sub_sq, hsq, hsq]
        ring
      have h := hs.out
      simp only [e, ← Finset.sum_div, ← Finset.mul_sum] at h
      rw [div_le_iff₀ hN'] at h
      linarith
    have hJ : ∑ i ∈ Iᶜ, (1 - ((s i : ℤ) : ℝ) * ((t i : ℤ) : ℝ)) ≤ (1 - c) * N / 2 := by
      refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => hle i).trans ?_
      rw [nsmul_eq_mul, Finset.card_compl, ← hNdef,
        Nat.cast_sub I.card_le_univ]
      linarith
    have h := add_le_add hI' hJ
    rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← hNdef, nsmul_one] at h
    change c * N ≤ _
    linarith
  have h := H ι (fun i => ((t i : ℤ) : ℝ)) fun i => by
    rcases Int.units_eq_one_or (t i) with h | h <;> simp [h]
  rw [← hNdef] at h
  exact (measureReal_mono hsub).trans h

/-- **Small balls of the discrete cube, around any point.** The signs divided by `√n` within
squared distance `θ` of a point, on at least `(1 - ρ) n` coordinates, have uniform mass at most
`exp (-δ n)`. -/
theorem exists_forall_measureReal_uniformOn_sum_sq_sub_le {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ < Real.log 2) : ∃ θ ρ : ℝ, 0 < θ ∧ 0 < ρ ∧ ∀ (ι : Type*) [Fintype ι] (y : ι → ℝ)
      (I : Finset ι), (1 - ρ) * Fintype.card ι ≤ I.card →
        (uniformOn Set.univ).real {s : ι → ℤˣ |
          ∑ i ∈ I, ((√(Fintype.card ι : ℝ))⁻¹ * ((s i : ℤ) : ℝ) - y i) ^ 2 ≤ θ} ≤
            Real.exp (-(δ * Fintype.card ι)) := by
  obtain ⟨θ, ρ, hθ, hρ, H⟩ := exists_forall_measureReal_uniformOn_sum_sub_sq_le hδ0 hδ
  refine ⟨θ / 4, ρ, by positivity, hρ, fun ι _ y I hI => ?_⟩
  rcases eq_empty_or_nonempty {s : ι → ℤˣ |
    ∑ i ∈ I, ((√(Fintype.card ι : ℝ))⁻¹ * ((s i : ℤ) : ℝ) - y i) ^ 2 ≤ θ / 4} with h | ⟨t, ht⟩
  · rw [h, measureReal_empty]
    exact (Real.exp_pos _).le
  refine (measureReal_mono fun s hs => ?_).trans (H ι t I hI)
  refine (Finset.sum_le_sum fun i _ => ?_).trans (b := ∑ i ∈ I,
    (2 * ((√(Fintype.card ι : ℝ))⁻¹ * ((s i : ℤ) : ℝ) - y i) ^ 2 +
      2 * ((√(Fintype.card ι : ℝ))⁻¹ * ((t i : ℤ) : ℝ) - y i) ^ 2)) ?_
  · nlinarith [sq_nonneg ((√(Fintype.card ι : ℝ))⁻¹ * ((s i : ℤ) : ℝ) +
      (√(Fintype.card ι : ℝ))⁻¹ * ((t i : ℤ) : ℝ) - 2 * y i)]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith [show _ ≤ θ / 4 from hs, show _ ≤ θ / 4 from ht]

end ProbabilityTheory
