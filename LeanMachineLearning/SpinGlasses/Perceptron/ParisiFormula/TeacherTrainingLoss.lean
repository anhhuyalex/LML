/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MinimalTrainingLoss
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherIntegrableFormula
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg

/-!
# The minimal training loss of the Ising perceptron with a teacher

A perceptron with weights `σ ∈ {±1}^N` is trained on `M` examples `(θ, y)`, where `y` is a standard
Gaussian vector and `θ` is independent noise. The labels come from a teacher `τ ∈ {±1}^N`: the loss
of `σ` on the example is `ℓ θ (N^{-1/2} τ · y) (N^{-1/2} σ · y)`. For labels `sign (N^{-1/2} τ · y)`
the number of training errors is such a loss.

Let `M / N → α > 0`, and let `-β ℓ` be an activation function for the perceptron with a teacher
(`IsTeacherActivation`) for every `β > 0`. This holds if
`-(a θ z + b θ y) ≤ ℓ θ z y ≤ c θ z + d θ y`, where `a`, `c` and `d` are integrable, and `b` has
exponential moments of all orders. Examples are bounded losses, and nonnegative losses such as the
squared error. The Parisi formula with a teacher gives the limits of the free energies of `-β ℓ`
for all `β > 0`. So the smallest total loss, divided by `N`, converges in `L¹`, by the general
theorem of `MinimalTrainingLoss.lean`. The limit does not depend on the teachers.

## Main results

* `SpinGlasses.tendsto_integral_abs_min_loss_teacher_sub`: the limit of the smallest loss, with the
  error at a positive temperature.
* `SpinGlasses.tendsto_integral_abs_min_loss_teacher_sub_iSup`: the simpler form of the limit for
  losses that are continuous at the two points `± z`.
* `SpinGlasses.IsTeacherActivation.neg_mul_of_le_add`: the condition for losses with separate
  bounds.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorem 2.3, for the free energy
  without a teacher. The statements of this file are not in that paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {ℓ : Θ → ℝ → ℝ → ℝ} {α : ℝ} {M : ℕ → ℕ}

/-- **Losses with separate bounds for the two fields.** Let `ℓ` be measurable with
`-(a θ z + b θ y) ≤ ℓ θ z y ≤ c θ z + d θ y` for almost all `(θ, z)` and all `y`, where `a`, `c` and
`d` are integrable, and `b` has exponential moments of all orders, for the law of `θ` and an
independent standard Gaussian variable. Then `-β ℓ` is an activation function for the perceptron
with a teacher for every `β > 0`. For a nonnegative loss `a = b = 0`. An example is the squared
error `ℓ θ z y = (z + θ - y)²` for a noise `θ` with a finite second moment. -/
theorem IsTeacherActivation.neg_mul_of_le_add
    (hℓ : Measurable fun x : Θ × ℝ × ℝ => ℓ x.1 x.2.1 x.2.2) {a b c d : Θ → ℝ → ℝ}
    (ha : Integrable (uncurry a) (ν.prod (gaussianReal 0 1)))
    (hb : ∀ t > 0, Integrable (fun z => Real.exp (t * uncurry b z)) (ν.prod (gaussianReal 0 1)))
    (hc : Integrable (uncurry c) (ν.prod (gaussianReal 0 1)))
    (hd : Integrable (uncurry d) (ν.prod (gaussianReal 0 1)))
    (hl : ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, -(a x.1 x.2 + b x.1 y) ≤ ℓ x.1 x.2 y)
    (hu : ∀ᵐ x ∂ν.prod (gaussianReal 0 1), ∀ y, ℓ x.1 x.2 y ≤ c x.1 x.2 + d x.1 y) {β : ℝ}
    (hβ : 0 < β) : IsTeacherActivation ν fun θ z y => -(β * ℓ θ z y) :=
  .of_le_add (a := fun θ z => β * a θ z) (b := fun θ z => β * b θ z) (c := fun θ z => β * c θ z)
    (d := fun θ z => β * d θ z) (hℓ.const_mul β).neg (ha.const_mul β) (hb β hβ) (hc.const_mul β)
    (hd.const_mul β) (hu.mono fun x h y => by linarith [mul_le_mul_of_nonneg_left (h y) hβ.le])
    (hl.mono fun x h y => by linarith [mul_le_mul_of_nonneg_left (h y) hβ.le])

/-- **The minimal training loss with a teacher.** The weights `σ ∈ {±1}^N` have the loss
`ℓ θ (N^{-1/2} τ · y) (N^{-1/2} σ · y)` on the example `(θ, y)`, where `τ` is the teacher. For every
`β > 0` let `-β ℓ` be an activation function for the perceptron with a teacher; for a bounded
measurable loss this is `IsTeacherActivation.of_abs_le`. Let `M N / N → α > 0`, and let `P β` be the
limit of the free energy per spin of the energies `-β ℓ`, that is, the largest of the supremum over
the overlaps `s ∈ (-1, 1)` of `teacherParisiValue` and of the two values of the configurations `τ`
and `-τ`. Then the smallest total loss, divided by `N`, converges in `L¹` to `⨅ β > 0, -β⁻¹ P β`,
and `-β⁻¹ P β` is above this limit by at most `β⁻¹ log 2`. -/
theorem tendsto_integral_abs_min_loss_teacher_sub
    (hℓ : ∀ β > 0, IsTeacherActivation ν fun θ z y => -(β * ℓ θ z y))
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
  have hi : ∀ β > 0, ∀ᶠ N in atTop, Integrable
      (fun x => isingPatternFreeEnergy (fun σ y => -(β * teacherEnergy[N, ℓ, τ N] σ y)) x)
        (Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N]) := fun β hβ =>
    (eventually_ne_atTop 0).mono fun N hN => (hℓ β hβ).integrable_freeEnergy hN (τ N) (M N)
  have hlim : ∀ β > 0, Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ *
      isingPatternFreeEnergy (fun σ y => -(β * teacherEnergy[N, ℓ, τ N] σ y)) x - P β|
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := fun β hβ => by
    rw [hP β hβ]
    exact (hℓ β hβ).tendsto_integral_abs_freeEnergy_sub hα hM τ
  exact ⟨fun _ hβ => neg_inv_mul_sub_iInf_mem_Icc
      (U := fun N => teacherEnergy[N, ℓ, τ N]) hi hlim hβ,
    tendsto_integral_abs_min_sum_sub_iInf (U := fun N => teacherEnergy[N, ℓ, τ N]) hi hlim⟩

/-- **The minimal training loss with a teacher, for losses that are continuous at** `± z`. Let
`ℓ θ z` be continuous at `z` and at `-z` for almost all `(θ, z)`. Then the limit is
`⨅ β > 0, -β⁻¹ P β`, where `P β` is the supremum over the overlaps `s ∈ (-1, 1)` of the variational
values of `-β ℓ`. Examples are the squared error, and the number of wrong signs, `ℓ θ z y = 1` if
`z y < 0` and `0` otherwise. -/
theorem tendsto_integral_abs_min_loss_teacher_sub_iSup
    (hℓ : ∀ β > 0, IsTeacherActivation ν fun θ z y => -(β * ℓ θ z y))
    (hα : 0 < α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (τ : ∀ N, Fin N → ℤˣ)
    (hcont : ∀ᵐ θ ∂ν.prod (gaussianReal 0 1), ContinuousAt (ℓ θ.1 θ.2) θ.2 ∧
      ContinuousAt (ℓ θ.1 θ.2) (-θ.2)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * (fun σ => ∑ a, teacherEnergy[N, ℓ, τ N] σ (x a)).min -
      ⨅ γ : Ioi (0 : ℝ), -((γ : ℝ)⁻¹ *
        ⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν (fun θ z y => -(γ * ℓ θ z y)) α s)|
          ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  refine (tendsto_integral_abs_min_loss_teacher_sub hℓ hα hM τ
    (P := fun β => ⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν (fun θ z y => -(β * ℓ θ z y)) α s)
      fun β hβ => (max_eq_left ?_).symm).2
  have h1 := (hℓ β hβ).mul_integral_sub_log_two_le_iSup (t := 1) hα.le (one_pow 2)
    (hcont.mono fun θ h => by simpa using (h.1.const_mul β).neg)
  have h2 := (hℓ β hβ).mul_integral_sub_log_two_le_iSup (t := -1) hα.le (by norm_num)
    (hcont.mono fun θ h => by simpa using (h.2.const_mul β).neg)
  simp only [one_mul, neg_mul] at h1 h2
  exact max_le h1 h2

end SpinGlasses
