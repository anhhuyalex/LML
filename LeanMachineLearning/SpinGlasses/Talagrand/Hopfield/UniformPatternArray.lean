/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiTranspose
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.AnnealedMoments
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RestrictedPressureLaw
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.Basic
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PivotSignArray
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.FirstPatternLaw
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PatternConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RestrictedPressure

/-!
# The pivot array and the uniform array at zero field

In this chapter the first pattern is identically one (the pivot array, Talagrand, Section 4.1). At
zero field the partition function does not change when the rows of the pattern matrix are multiplied
by signs. So its law is the same for the pivot array and for an array of independent uniform signs.
This file proves this statement for every function of the array with that invariance, and transfers
the concentration of the pressure (Lemma 4.4.5) to the uniform array.

## Main results

* `SpinGlasses.integral_comp_pivot_array_eq_integral_pi`: the mean of an invariant function of the
  pivot array is its mean for the uniform array.
* `SpinGlasses.exists_const_measureReal_abs_log_sum_patternEnergy_sub_ge_le`: concentration of the
  pressure of the uniform array for `M ≤ B N`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume I, Sections 4.1 and 4.4.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

variable {ι κ : Type*}

section Energy

variable [Fintype ι] [Fintype κ]

/-- **The exponent without field is the energy of the patterns:** `-H⁰ σ = (β / 2) Q(η, σ)`. -/
theorem neg_hopfieldHamiltonian_zero_eq_patternEnergy (β : ℝ) (η : ι → κ → ℤˣ) (σ : ι → ℤˣ) :
    -hopfieldHamiltonian β (fun _ => 0) η σ =
      β / 2 * patternEnergy (fun k i => η i k) σ := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
    simp [hopfieldHamiltonian_def, patternEnergy_def]
  · have h0' : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    rw [hopfieldHamiltonian_def, patternEnergy_def]
    simp only [zero_mul, Finset.sum_const_zero, sub_zero]
    field_simp

/-- Multiplying the rows of the pattern matrix by signs moves the signs to the spins. -/
theorem patternEnergy_rowFlip (c : κ → ι → ℤˣ) (r σ : ι → ℤˣ) :
    patternEnergy (fun k i => r i * c k i) σ = patternEnergy c (r * σ) := by
  rw [patternEnergy_def, patternEnergy_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.mul_apply, Units.val_mul, Int.cast_mul]
  ring

/-- **Gauge invariance of the partition function at zero field.** Multiplying the rows of the
pattern matrix by signs does not change the sum over the spins. -/
theorem sum_exp_patternEnergy_rowFlip [DecidableEq ι] (b : ℝ) (c : κ → ι → ℤˣ) (r : ι → ℤˣ) :
    ∑ σ, Real.exp (b * patternEnergy (fun k i => r i * c k i) σ) =
      ∑ σ, Real.exp (b * patternEnergy c σ) := by
  simp only [patternEnergy_rowFlip]
  exact Equiv.sum_comp (Equiv.mulLeft r) fun σ => Real.exp (b * patternEnergy c σ)

end Energy

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The columns of a uniform array indexed by pairs are independent uniform columns. -/
theorem integral_pi_prod_eq_integral_pi_columns [Fintype ι] [Fintype κ]
    (f : (κ → ι → ℤˣ) → E) :
    ∫ a : ι × κ → ℤˣ, f (fun k i => a (i, k))
        ∂(Measure.pi fun _ : ι × κ => uniformOn (Set.univ : Set ℤˣ)) =
      ∫ c, f c ∂(Measure.pi fun _ : κ => Measure.pi fun _ : ι =>
        uniformOn (Set.univ : Set ℤˣ)) := by
  have h1 := measurePreserving_curry_symm
    fun (_ : ι) (_ : κ) => uniformOn (Set.univ : Set ℤˣ)
  have h2 := measurePreserving_pi_pi_swap
    fun (_ : ι) (_ : κ) => uniformOn (Set.univ : Set ℤˣ)
  rw [← h1.map_eq, integral_map h1.measurable.aemeasurable .of_discrete, ← h2.map_eq,
    integral_map h2.measurable.aemeasurable .of_discrete]
  rfl

omit [IsProbabilityMeasure P] in
/-- **Independent uniform signs.** The mean of a function of the columns of such an array is an
integral over the product of the uniform laws. -/
theorem integral_comp_uniform_array_eq_integral_pi [Fintype ι] [Fintype κ]
    {ζ : ι × κ → Ω → ℤˣ} (hind : iIndepFun ζ P)
    (hlaw : ∀ q, HasLaw (ζ q) (uniformOn (Set.univ : Set ℤˣ)) P) (f : (κ → ι → ℤˣ) → E) :
    ∫ ω, f (fun k i => ζ (i, k) ω) ∂P =
      ∫ c, f c ∂(Measure.pi fun _ : κ => Measure.pi fun _ : ι =>
        uniformOn (Set.univ : Set ℤˣ)) := by
  rw [← integral_pi_prod_eq_integral_pi_columns]
  exact (hind.hasLaw_pi hlaw).integral_comp (f := fun a => f fun k i => a (i, k)) .of_discrete

/-- **The pivot array and the uniform array.** Let `f` be a function of the pattern matrix which
does not change when the rows are multiplied by signs. Then its mean for the array with pivot column
`1` is its mean for the array of independent uniform signs. -/
theorem integral_comp_pivot_array_eq_integral_pi [Fintype ι] [Fintype κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hζ : IsPivotSignArray k₀ ζ P)
    {f : (κ → ι → ℤˣ) → E} (hf : ∀ c (r : ι → ℤˣ), f (fun k i => r i * c k i) = f c) :
    ∫ ω, f (fun k i => ζ (i, k) ω) ∂P =
      ∫ c, f c ∂(Measure.pi fun _ : κ => Measure.pi fun _ : ι =>
        uniformOn (Set.univ : Set ℤˣ)) := by
  have hA := aemeasurable_pivot_array k₀ hζ.apply_pivot hζ.aemeasurable
  have hF : Measurable fun (a : ι × κ → ℤˣ) (p : ι × κ) => a (p.1, k₀) * a p := .of_discrete
  have hmap : P.map (fun ω p => ζ p ω) =
      (Measure.pi fun _ : ι × κ => uniformOn (Set.univ : Set ℤˣ)).map
        fun a p => a (p.1, k₀) * a p := by
    ext S hS
    rw [Measure.map_apply_of_aemeasurable hA hS, Measure.map_apply hF hS]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (measureReal_array_mem_eq_of_pivot k₀ hζ S)
  rw [← integral_pi_prod_eq_integral_pi_columns,
    ← integral_map (f := fun a : ι × κ → ℤˣ => f fun k i => a (i, k)) hA .of_discrete, hmap,
    integral_map hF.aemeasurable .of_discrete]
  exact integral_congr_ae (.of_forall fun a => hf (fun k i => a (i, k)) fun i => a (i, k₀))

end Law

/-- **Concentration of the pressure of the uniform array** (Talagrand, Lemma 4.4.5, for `M ≤ B N`
and all spin configurations). For `β > 0` and `B ≥ 1` there is a constant `K`, uniform in the sizes,
such that the pressure at zero field has a center `m` with
`ℙ (u ≤ |N⁻¹ log Z - m|) ≤ K exp (-N u² / K)` for all `0 ≤ u ≤ 1`. -/
theorem exists_const_measureReal_abs_log_sum_patternEnergy_sub_ge_le {β B : ℝ} (hβ : 0 < β)
    (hB : 1 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ],
      (Fintype.card κ : ℝ) ≤ B * Fintype.card ι → 0 < Fintype.card ι →
      ∃ m : ℝ, ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        (Measure.pi fun _ : κ => Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).real
          {c | u ≤ |(Fintype.card ι : ℝ)⁻¹ *
            Real.log (∑ σ, Real.exp (β / 2 * patternEnergy c σ)) - m|} ≤
          K * Real.exp (-(Fintype.card ι * u ^ 2 / K)) := by
  obtain ⟨K, hK, H⟩ := exists_const_measureReal_abs_pressure_sub_ge_le_of_load hβ hB
  refine ⟨max K 1, lt_max_of_lt_left hK, fun {ι κ} _ _ _ hload hN => ?_⟩
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · -- without patterns the pressure is constant
    refine ⟨(Fintype.card ι : ℝ)⁻¹ * Real.log (∑ _σ : ι → ℤˣ, 1), fun u hu0 _ => ?_⟩
    simp only [patternEnergy_def, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero,
      sub_self, abs_zero]
    rcases hu0.eq_or_lt with rfl | hu
    · refine measureReal_le_one.trans ?_
      simp
    · simp only [hu.not_ge, Set.ofPred_false, measureReal_empty]
      positivity
  -- the uniform array on its own product space, with the rows multiplied by the pivot column
  obtain ⟨hη, hηlaw⟩ := iIndepFun_hasLaw_eval_pi
    (fun _ : ι × κ => uniformOn (Set.univ : Set ℤˣ))
  obtain ⟨hind, hlaw⟩ := iIndepFun_hasLaw_uniform_mul_column_of_ne
    (fun p (a : ι × κ → ℤˣ) => a p) k₀ hη hηlaw
  obtain ⟨m, hm⟩ := H k₀ (ζ := fun p (a : ι × κ → ℤˣ) => a (p.1, k₀) * a p)
    ⟨fun i a => Int.units_mul_self _, hind, hlaw⟩ hload hN
    (T := ContinuousLinearMap.id ℝ _) (fun _ => le_rfl) Finset.univ
  refine ⟨m, fun u hu0 hu1 => le_trans (le_of_eq ?_) ((hm u hu0 hu1).trans
    (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left
      (by positivity) hK (le_max_left _ _)))) (Real.exp_pos _).le (by positivity)))⟩
  have hsum (a : ι × κ → ℤˣ) : ∑ σ : ι → ℤˣ, Real.exp (β * Fintype.card ι / 2 *
      ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • (WithLp.toLp 2 fun k =>
        (((a (i, k₀) * a (i, k) : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ)‖ ^ 2) =
      ∑ σ, Real.exp (β / 2 * patternEnergy (fun k i => a (i, k)) σ) := by
    rw [← sum_exp_patternEnergy_rowFlip _ _ fun i => a (i, k₀)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← neg_hopfieldHamiltonian_zero_eq_patternEnergy β
      (fun i k => a (i, k₀) * a (i, k)), neg_hopfieldHamiltonian_zero_eq β _ hN,
      hopfieldMagnetization_def]
  simp only [ContinuousLinearMap.id_apply, hsum]
  rw [← integral_indicator_one .of_discrete, ← integral_indicator_one .of_discrete,
    ← integral_pi_prod_eq_integral_pi_columns]
  rfl

end SpinGlasses
