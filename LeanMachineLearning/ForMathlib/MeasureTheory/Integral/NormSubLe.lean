/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals of functions at a bounded distance

If `‖f x - g x‖ ≤ ε x` for almost every `x`, then the integrals of `f` and `g` differ by at most
`∫ ε`. For functions of two variables it is enough that the partial integrals over the second
variable are close.

## Main declarations

* `MeasureTheory.norm_integral_sub_integral_le_of_ae_norm_sub_le`: the bound for one variable,
  whether or not the functions are integrable.
* `MeasureTheory.norm_integral_sub_integral_le_of_norm_sub_le`: the case of integrable functions.
* `MeasureTheory.norm_integral_sub_le_of_norm_sub_le`: the case where one function is constant.
* `MeasureTheory.norm_integral_integral_sub_le_of_forall_norm_sub_le`: the bound for iterated
  integrals.
* `MeasureTheory.norm_integral_integral_sub_le_mul_of_forall_norm_sub_le`: the bound for the means
  over a countable mixture of probability measures.
-/

@[expose] public section

namespace MeasureTheory

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β}

/-- Two integrals differ by at most the integral of an integrable bound for the difference. The
functions need not be integrable: if one of them is not, then neither is the other, and both
integrals are `0`. -/
theorem norm_integral_sub_integral_le_of_ae_norm_sub_le {f g : α → E}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) {ε : α → ℝ}
    (hε : Integrable ε μ) (h : ∀ᵐ x ∂μ, ‖f x - g x‖ ≤ ε x) :
    ‖∫ x, f x ∂μ - ∫ x, g x ∂μ‖ ≤ ∫ x, ε x ∂μ := by
  have hsub : Integrable (fun x => f x - g x) μ := hε.mono' (hf.sub hg) h
  by_cases hgi : Integrable g μ
  · have hfi : Integrable f μ := (hsub.add hgi).congr (.of_forall fun x => sub_add_cancel _ _)
    rw [← integral_sub hfi hgi]
    exact norm_integral_le_of_norm_le hε h
  · have hfi : ¬ Integrable f μ := fun hfi =>
      hgi ((hfi.sub hsub).congr (.of_forall fun x => sub_sub_cancel _ _))
    rw [integral_undef hfi, integral_undef hgi, sub_zero, norm_zero]
    exact integral_nonneg_of_ae (h.mono fun x hx => (norm_nonneg _).trans hx)

/-- Two integrable functions at the distance `ε x` have integrals at a distance of at most `∫ ε`. -/
theorem norm_integral_sub_integral_le_of_norm_sub_le {f g : α → E} (hf : Integrable f μ)
    (hg : Integrable g μ) {ε : α → ℝ} (hε : Integrable ε μ) (h : ∀ᵐ x ∂μ, ‖f x - g x‖ ≤ ε x) :
    ‖∫ x, f x ∂μ - ∫ x, g x ∂μ‖ ≤ ∫ x, ε x ∂μ := by
  rw [← integral_sub hf hg]
  exact norm_integral_le_of_norm_le hε h

/-- A function which is close to a constant has an integral close to the constant. -/
theorem norm_integral_sub_le_of_norm_sub_le [CompleteSpace E] [IsProbabilityMeasure μ] {f : α → E}
    {c : E} (hf : AEStronglyMeasurable f μ) {ε : α → ℝ} (hε : Integrable ε μ)
    (h : ∀ᵐ x ∂μ, ‖f x - c‖ ≤ ε x) : ‖∫ x, f x ∂μ - c‖ ≤ ∫ x, ε x ∂μ := by
  simpa using norm_integral_sub_integral_le_of_ae_norm_sub_le hf aestronglyMeasurable_const hε h

/-- If the partial integrals of `F` and `G` over the second variable are at the distance `ε x`, then
the iterated integrals are at a distance of at most `∫ ε`. -/
theorem norm_integral_integral_sub_le_of_forall_norm_sub_le [SFinite ν] {F G : α × β → E}
    (hF : Integrable F (μ.prod ν)) (hG : Integrable G (μ.prod ν)) {ε : α → ℝ}
    (hε : Integrable ε μ) (h : ∀ x, ‖∫ y, F (x, y) ∂ν - ∫ y, G (x, y) ∂ν‖ ≤ ε x) :
    ‖∫ x, ∫ y, F (x, y) ∂ν ∂μ - ∫ x, ∫ y, G (x, y) ∂ν ∂μ‖ ≤ ∫ x, ε x ∂μ :=
  norm_integral_sub_integral_le_of_norm_sub_le hF.integral_prod_left hG.integral_prod_left hε
    (ae_of_all _ h)

section Countable

variable {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {Ω : ι → Type*} [∀ r, MeasurableSpace (Ω r)] (π : Measure ι) [IsFiniteMeasure π]
  (ρ : ∀ r, Measure (Ω r)) [∀ r, IsProbabilityMeasure (ρ r)] {f g : ∀ r, Ω r → E} {C : ℝ}

/-- The means of a bounded function over a countable family of probability measures are integrable
for every finite measure on the index type. -/
theorem integrable_integral_of_forall_norm_le (hfC : ∀ r x, ‖f r x‖ ≤ C) :
    Integrable (fun r => ∫ x, f r x ∂ρ r) π :=
  .of_bound .of_discrete C (ae_of_all _ fun r => by
    simpa using norm_integral_le_of_norm_le_const (μ := ρ r) (ae_of_all _ (hfC r)))

/-- The difference of the means of two bounded functions over a countable mixture of probability
measures is the mean of the difference. -/
theorem integral_integral_sub_of_forall_norm_le (hf : ∀ r, AEStronglyMeasurable (f r) (ρ r))
    (hg : ∀ r, AEStronglyMeasurable (g r) (ρ r)) (hfC : ∀ r x, ‖f r x‖ ≤ C)
    (hgC : ∀ r x, ‖g r x‖ ≤ C) :
    ∫ r, ∫ x, f r x ∂ρ r ∂π - ∫ r, ∫ x, g r x ∂ρ r ∂π = ∫ r, ∫ x, (f r x - g r x) ∂ρ r ∂π := by
  rw [← integral_sub (integrable_integral_of_forall_norm_le π ρ hfC)
    (integrable_integral_of_forall_norm_le π ρ hgC)]
  exact integral_congr_ae (ae_of_all _ fun r => (integral_sub
    (.of_bound (hf r) C (ae_of_all _ (hfC r))) (.of_bound (hg r) C (ae_of_all _ (hgC r)))).symm)

/-- **Comparison of two means over a countable mixture.** If `‖f - g‖ ≤ c h` for bounded functions,
then the means of `f` and `g` over the mixture differ by at most `c` times the mean of `h`. -/
theorem norm_integral_integral_sub_le_mul_of_forall_norm_sub_le {h : ∀ r, Ω r → ℝ}
    (hf : ∀ r, AEStronglyMeasurable (f r) (ρ r)) (hg : ∀ r, AEStronglyMeasurable (g r) (ρ r))
    (hh : ∀ r, AEStronglyMeasurable (h r) (ρ r)) (hfC : ∀ r x, ‖f r x‖ ≤ C)
    (hgC : ∀ r x, ‖g r x‖ ≤ C) (hhC : ∀ r x, |h r x| ≤ C) {c : ℝ}
    (hfg : ∀ r x, ‖f r x - g r x‖ ≤ c * h r x) :
    ‖∫ r, ∫ x, f r x ∂ρ r ∂π - ∫ r, ∫ x, g r x ∂ρ r ∂π‖ ≤ c * ∫ r, ∫ x, h r x ∂ρ r ∂π := by
  rw [← integral_const_mul]
  refine norm_integral_sub_integral_le_of_norm_sub_le
    (integrable_integral_of_forall_norm_le π ρ hfC) (integrable_integral_of_forall_norm_le π ρ hgC)
    ((integrable_integral_of_forall_norm_le π ρ hhC).const_mul c) (ae_of_all _ fun r => ?_)
  rw [← integral_const_mul]
  exact norm_integral_sub_integral_le_of_norm_sub_le (.of_bound (hf r) C (ae_of_all _ (hfC r)))
    (.of_bound (hg r) C (ae_of_all _ (hgC r)))
    ((Integrable.of_bound (hh r) C (ae_of_all _ (hhC r))).const_mul c) (ae_of_all _ (hfg r))

end Countable

end MeasureTheory
