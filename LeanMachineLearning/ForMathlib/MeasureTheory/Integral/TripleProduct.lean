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
the first variable is integrated last.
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

end MeasureTheory
