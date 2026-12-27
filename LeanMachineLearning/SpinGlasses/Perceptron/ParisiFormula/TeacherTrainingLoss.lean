/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MinimalTrainingLoss
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula

/-!
# The minimal training loss of the Ising perceptron with a teacher

A perceptron with weights `σ ∈ {±1}^N` is trained on `M` examples `(θ, y)`, where `y` is a standard
Gaussian vector and `θ` is independent noise. The labels come from a teacher `τ ∈ {±1}^N`: the loss
of `σ` on the example is `ℓ θ (N^{-1/2} τ · y) (N^{-1/2} σ · y)`. For labels `sign (N^{-1/2} τ · y)`
the number of training errors is such a loss.

Let `ℓ` be bounded and measurable, and let `M / N → α > 0`. The Parisi formula with a teacher gives
the limits of the free energies of `-β ℓ` for all `β > 0`. So the smallest total loss, divided by
`N`, converges in `L¹`, by the general theorem of `MinimalTrainingLoss.lean`. The limit does not
depend on the teachers.

## Main results

* `SpinGlasses.tendsto_integral_abs_min_loss_teacher_sub`: the limit for all bounded measurable
  losses, with the error at a positive temperature.
* `SpinGlasses.tendsto_integral_abs_min_loss_teacher_sub_of_continuousAt`: the simpler form of the
  limit for losses that are continuous at the two points `± z`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorem 2.3, for the free energy
  without a teacher. The statements of this file are not in that paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {ℓ : Θ → ℝ → ℝ → ℝ} {C : ℝ≥0} {α : ℝ} {M : ℕ → ℕ}

/-- **The minimal training loss with a teacher.** The weights `σ ∈ {±1}^N` have the loss
`ℓ θ (N^{-1/2} τ · y) (N^{-1/2} σ · y)` on the example `(θ, y)`, where `τ` is the teacher and `ℓ` is
bounded and measurable. Let `M N / N → α > 0`, and let `P β` be the limit of the free energy per
spin of the energies `-β ℓ`, that is, the largest of the supremum over the overlaps `s ∈ (-1, 1)` of
`teacherParisiValue` and of the two values of the configurations `τ` and `-τ`. Then the smallest
total loss, divided by `N`, converges in `L¹` to `⨅ β > 0, -β⁻¹ P β`, and `-β⁻¹ P β` is above this
limit by at most `β⁻¹ log 2`. -/
theorem tendsto_integral_abs_min_loss_teacher_sub
    (hℓ : Measurable fun x : Θ × ℝ × ℝ => ℓ x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |ℓ θ z y| ≤ C)
    (hα : 0 < α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (τ : ∀ N, Fin N → ℤˣ)
    {P : ℝ → ℝ} (hP : ∀ β > 0, P β =
      max (⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν (fun θ z y => -(β * ℓ θ z y)) α s)
        (max (α * ∫ θ, -(β * ℓ θ.1 θ.2 θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2)
          (α * ∫ θ, -(β * ℓ θ.1 θ.2 (-θ.2)) ∂ν.prod (gaussianReal 0 1) - Real.log 2))) :
    (∀ β > 0, -(β⁻¹ * P β) - ⨅ γ : Ioi (0 : ℝ), -((γ : ℝ)⁻¹ * P γ) ∈
      Icc 0 (β⁻¹ * Real.log 2)) ∧
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * (fun σ => ∑ a, teacherEnergy[N, ℓ, τ N] σ (x a)).min -
      ⨅ γ : Ioi (0 : ℝ), -((γ : ℝ)⁻¹ * P γ)|
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  refine tendsto_integral_abs_min_sum_sub_iInf_of_abs_le (U := fun N => teacherEnergy[N, ℓ, τ N])
    (fun N σ => measurable_teacherEnergy hℓ (τ N) σ) (fun N σ y => hC _ _ _) hM fun β hβ => ?_
  rw [hP β hβ]
  refine tendsto_integral_isingPatternFreeEnergy_teacher (ν := ν) (C := ⟨β, hβ.le⟩ * C)
    (f := fun θ z y => -(β * ℓ θ z y)) (hℓ.const_mul β).neg (fun θ z y => ?_) hα hM τ
  rw [abs_neg, abs_mul, abs_of_pos hβ]
  exact mul_le_mul_of_nonneg_left (hC θ z y) hβ.le

/-- **The minimal training loss with a teacher, for losses that are continuous at** `± z`. If
`ℓ θ z` is continuous at `z` and at `-z` for almost all `(θ, z)`, then the limit is
`⨅ β > 0, -β⁻¹ P β`, where `P β` is the supremum over the overlaps `s ∈ (-1, 1)` of the variational
values of `-β ℓ`. An example is the number of wrong signs, `ℓ θ z y = 1` if `z y < 0` and `0`
otherwise. -/
theorem tendsto_integral_abs_min_loss_teacher_sub_of_continuousAt
    (hℓ : Measurable fun x : Θ × ℝ × ℝ => ℓ x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |ℓ θ z y| ≤ C)
    (hα : 0 < α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (τ : ∀ N, Fin N → ℤˣ)
    (hc : ∀ᵐ θ ∂ν.prod (gaussianReal 0 1), ContinuousAt (ℓ θ.1 θ.2) θ.2 ∧
      ContinuousAt (ℓ θ.1 θ.2) (-θ.2)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * (fun σ => ∑ a, teacherEnergy[N, ℓ, τ N] σ (x a)).min -
      ⨅ γ : Ioi (0 : ℝ), -((γ : ℝ)⁻¹ *
        ⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν (fun θ z y => -(γ * ℓ θ z y)) α s)|
          ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  refine (tendsto_integral_abs_min_sum_sub_iInf_of_abs_le
    (U := fun N => teacherEnergy[N, ℓ, τ N]) (P := fun β =>
      ⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν (fun θ z y => -(β * ℓ θ z y)) α s)
    (fun N σ => measurable_teacherEnergy hℓ (τ N) σ) (fun N σ y => hC _ _ _) hM fun β hβ => ?_).2
  refine tendsto_integral_isingPatternFreeEnergy_teacher_of_continuousAt (ν := ν)
    (C := ⟨β, hβ.le⟩ * C) (f := fun θ z y => -(β * ℓ θ z y)) (hℓ.const_mul β).neg
      (fun θ z y => ?_) hα hM τ (hc.mono fun θ h => ⟨(h.1.const_mul β).neg, (h.2.const_mul β).neg⟩)
  rw [abs_neg, abs_mul, abs_of_pos hβ]
  exact mul_le_mul_of_nonneg_left (hC θ z y) hβ.le

end SpinGlasses
