/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals over a product of three measures

For `μ₁.prod (μ₂.prod μ₃)` the integral of `F ω.1 * (G ω.2.1 * H ω.2.2)` is the product of the
three integrals. This is `MeasureTheory.integral_prod_mul` used twice; the variant with an
arbitrary integrand `Φ` and a pointwise equation `Φ ω = F ω.1 * (G ω.2.1 * H ω.2.2)` is the form
used to compute covariances of three independent blocks of coordinates.

`MeasureTheory.Integrable.integral_prod_prod_swap` is Fubini's theorem for `(μ.prod ν).prod π` when
the first variable is integrated last, and
`MeasureTheory.Integrable.integral_prod_prod_right_comm` is the case where the middle variable is
integrated first. For `μ₁.prod (μ₂.prod μ₃)`,
`MeasureTheory.Integrable.integral_integral_prod_left_comm` exchanges the outer variable with the
first inner one, and `MeasureTheory.Integrable.integral_integral_prod_eq_integral_integral_integral`
integrates the last variable last.

`MeasureTheory.integral_prod_prod_fst_fst` and `MeasureTheory.integral_prod_prod_fst_snd` drop a
variable on which the integrand does not depend; they need no assumption on the integrand.
-/

@[expose] public section

namespace MeasureTheory

variable {α₁ α₂ α₃ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace α₃]
  {μ₁ : Measure α₁} {μ₂ : Measure α₂} {μ₃ : Measure α₃}
  [SFinite μ₁] [SFinite μ₂] [SFinite μ₃]

/-- The integral of a function of three independent blocks over `μ₁.prod (μ₂.prod μ₃)`, with a
vector-valued third factor. -/
theorem integral_prod_prod_eq_smul {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] {Φ : α₁ × α₂ × α₃ → E} (F : α₁ → 𝕜) (G : α₂ → 𝕜)
    (H : α₃ → E) (h : Φ =ᵐ[μ₁.prod (μ₂.prod μ₃)] fun ω => F ω.1 • (G ω.2.1 • H ω.2.2)) :
    ∫ ω, Φ ω ∂(μ₁.prod (μ₂.prod μ₃)) =
      (∫ x, F x ∂μ₁) • ((∫ x, G x ∂μ₂) • ∫ x, H x ∂μ₃) := by
  rw [integral_congr_ae h, integral_prod_smul F (fun x : α₂ × α₃ => G x.1 • H x.2),
    integral_prod_smul G H]

/-- The integral of a function of three independent blocks over `μ₁.prod (μ₂.prod μ₃)`, for
factors valued in any `RCLike` field. -/
theorem integral_prod_prod_eq_mul {𝕜 : Type*} [RCLike 𝕜] (Φ : α₁ × α₂ × α₃ → 𝕜) (F : α₁ → 𝕜)
    (G : α₂ → 𝕜) (H : α₃ → 𝕜) (h : ∀ ω, Φ ω = F ω.1 * (G ω.2.1 * H ω.2.2)) :
    ∫ ω, Φ ω ∂(μ₁.prod (μ₂.prod μ₃)) =
      (∫ x, F x ∂μ₁) * ((∫ x, G x ∂μ₂) * ∫ x, H x ∂μ₃) :=
  integral_prod_prod_eq_smul F G H (ae_of_all _ h)

/-- The exchange of the last two factors in a product of three measures. -/
theorem measurePreserving_prod_right_comm (μ₁ : Measure α₁) (μ₂ : Measure α₂) (μ₃ : Measure α₃)
    [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] :
    MeasurePreserving (fun p : (α₁ × α₂) × α₃ => ((p.1.1, p.2), p.1.2)) ((μ₁.prod μ₂).prod μ₃)
      ((μ₁.prod μ₃).prod μ₂) :=
  (measurePreserving_prodAssoc μ₁ μ₃ μ₂).symm.comp
    (((MeasurePreserving.id μ₁).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc μ₁ μ₂ μ₃))

/-- **Dropping the last of three independent variables.** The integrand is arbitrary. -/
theorem integral_prod_prod_fst_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) (μ₃ : Measure α₃) [SFinite μ₁] [SFinite μ₂]
    [IsProbabilityMeasure μ₃] (f : α₁ × α₂ → E) :
    ∫ ω, f (ω.1, ω.2.1) ∂(μ₁.prod (μ₂.prod μ₃)) = ∫ ω, f ω ∂(μ₁.prod μ₂) := by
  rw [← (measurePreserving_prodAssoc μ₁ μ₂ μ₃).integral_comp' fun ω => f (ω.1, ω.2.1)]
  exact (integral_fun_fst f).trans (by rw [probReal_univ, one_smul])

/-- **Dropping the middle one of three independent variables.** The integrand is arbitrary. -/
theorem integral_prod_prod_fst_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) (μ₃ : Measure α₃) [SFinite μ₁] [IsProbabilityMeasure μ₂]
    [SFinite μ₃] (f : α₁ × α₃ → E) :
    ∫ ω, f (ω.1, ω.2.2) ∂(μ₁.prod (μ₂.prod μ₃)) = ∫ ω, f ω ∂(μ₁.prod μ₃) :=
  (MeasurePreserving.integral_comp'
    (f := (MeasurableEquiv.refl α₁).prodCongr MeasurableEquiv.prodComm)
    ((MeasurePreserving.id μ₁).prod Measure.measurePreserving_swap)
    fun ω : α₁ × α₃ × α₂ => f (ω.1, ω.2.1)).trans (integral_prod_prod_fst_fst μ₁ μ₃ μ₂ f)

/-- Moving the second of four independent variables, in the grouping `α₁ × ((α₂ × α₃) × α₄)`, to the
last place preserves the product measure. -/
theorem measurePreserving_prod_prod_right_comm {α₄ : Type*} [MeasurableSpace α₄]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) (μ₃ : Measure α₃) (μ₄ : Measure α₄) [SFinite μ₁]
    [SFinite μ₂] [SFinite μ₃] [SFinite μ₄] :
    MeasurePreserving (fun p : α₁ × (α₂ × α₃) × α₄ => ((p.1, p.2.1.2, p.2.2), p.2.1.1))
      (μ₁.prod ((μ₂.prod μ₃).prod μ₄)) ((μ₁.prod (μ₃.prod μ₄)).prod μ₂) :=
  (measurePreserving_prodAssoc μ₁ (μ₃.prod μ₄) μ₂).symm.comp
    ((MeasurePreserving.id μ₁).prod ((measurePreserving_prod_right_comm μ₃ μ₂ μ₄).comp
      (Measure.measurePreserving_swap.prod (MeasurePreserving.id μ₄))))

/-- **Fubini's theorem for three variables, with the first one integrated last.**  If `f` is
integrable on `(α₁ × α₂) × α₃`, then the partial integral over the last two variables, taken in the
order `(α₃, α₂)`, is integrable, and its integral is the integral of `f`. -/
theorem Integrable.integral_prod_prod_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (α₁ × α₂) × α₃ → E} (hf : Integrable f ((μ₁.prod μ₂).prod μ₃)) :
    Integrable (fun a => ∫ z, f ((a, z.2), z.1) ∂(μ₃.prod μ₂)) μ₁ ∧
      ∫ x, f x ∂((μ₁.prod μ₂).prod μ₃) = ∫ a, ∫ z, f ((a, z.2), z.1) ∂(μ₃.prod μ₂) ∂μ₁ := by
  have h : MeasurePreserving (((MeasurableEquiv.refl α₁).prodCongr MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm) (μ₁.prod (μ₃.prod μ₂)) ((μ₁.prod μ₂).prod μ₃) :=
    (measurePreserving_prodAssoc μ₁ μ₂ μ₃).symm.comp
      ((MeasurePreserving.id μ₁).prod Measure.measurePreserving_swap)
  have hi := h.integrable_comp_of_integrable hf
  exact ⟨hi.integral_prod_left, (h.integral_comp' f).symm.trans (integral_prod _ hi)⟩

/-- **Fubini's theorem for three variables, with the middle one integrated first.** -/
theorem Integrable.integral_prod_prod_right_comm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (α₁ × α₂) × α₃ → E} (hf : Integrable f ((μ₁.prod μ₂).prod μ₃)) :
    ∫ x, f x ∂((μ₁.prod μ₂).prod μ₃) =
      ∫ y, ∫ x, f ((y.1, x), y.2) ∂μ₂ ∂(μ₁.prod μ₃) := by
  have h := measurePreserving_prod_right_comm μ₁ μ₃ μ₂
  rw [← h.map_eq] at hf ⊢
  rw [integral_map h.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ (hf.comp_measurable h.measurable)

/-- The exchange of the first two factors in a product of three measures. -/
theorem measurePreserving_prod_left_comm (μ₁ : Measure α₁) (μ₂ : Measure α₂) (μ₃ : Measure α₃)
    [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] :
    MeasurePreserving (fun p : α₂ × α₁ × α₃ => (p.2.1, p.1, p.2.2)) (μ₂.prod (μ₁.prod μ₃))
      (μ₁.prod (μ₂.prod μ₃)) :=
  (measurePreserving_prodAssoc μ₁ μ₂ μ₃).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id μ₃)).comp
      (measurePreserving_prodAssoc μ₂ μ₁ μ₃).symm)

/-- **Fubini's theorem for three variables: exchanging the outer variable with the first inner
one.** -/
theorem Integrable.integral_integral_prod_left_comm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : α₁ × α₂ × α₃ → E} (hf : Integrable f (μ₁.prod (μ₂.prod μ₃))) :
    ∫ a, ∫ z, f (a, z) ∂(μ₂.prod μ₃) ∂μ₁ = ∫ b, ∫ z, f (z.1, b, z.2) ∂(μ₁.prod μ₃) ∂μ₂ := by
  have h := measurePreserving_prod_left_comm μ₁ μ₂ μ₃
  rw [← integral_prod _ hf]
  rw [← h.map_eq] at hf ⊢
  rw [integral_map h.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ (hf.comp_measurable h.measurable)

/-- **Fubini's theorem for three variables: the last variable integrated last.** -/
theorem Integrable.integral_integral_prod_eq_integral_integral_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α₁ × α₂ × α₃ → E}
    (hf : Integrable f (μ₁.prod (μ₂.prod μ₃))) :
    ∫ a, ∫ z, f (a, z) ∂(μ₂.prod μ₃) ∂μ₁ = ∫ c, ∫ a, ∫ b, f (a, b, c) ∂μ₂ ∂μ₁ ∂μ₃ := by
  have h : MeasurePreserving (fun p : (α₃ × α₁) × α₂ => (p.1.2, p.2, p.1.1))
      ((μ₃.prod μ₁).prod μ₂) (μ₁.prod (μ₂.prod μ₃)) :=
    (measurePreserving_prodAssoc μ₁ μ₂ μ₃).comp
      (Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc μ₃ μ₁ μ₂))
  rw [← integral_prod _ hf]
  rw [← h.map_eq] at hf ⊢
  rw [integral_map h.aemeasurable hf.aestronglyMeasurable]
  have hi := hf.comp_measurable h.measurable
  exact (integral_prod _ hi).trans (integral_prod _ hi.integral_prod_left)

end MeasureTheory
