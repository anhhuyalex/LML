/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Statlib.ForMathlib.MeasureTheory.Integral.Pi

/-!
# Changes of variables for integrals against finite product measures

* `MeasureTheory.integrable_sum_comp_eval`: a sum of integrable functions of the coordinates is
  integrable, for coordinates with different types and laws; `MeasureTheory.integral_sum_comp_eval`
  is the value of its integral.
* `MeasureTheory.integral_pi_map_equiv`: integrating against the product of `ν.map ψ` is
  integrating the coordinatewise `ψ`-image against the product of `ν`. `integral_pi_map` is the
  version for measurable maps `ψ i` that are not equivalences.
* `MeasureTheory.integral_pi_option_of_integrable`, `MeasureTheory.integral_pi_option`: for
  `Option ι` coordinates, the extra coordinate `none` can be integrated out first.
* `MeasureTheory.measurePreserving_comp_equiv_symm`, `MeasureTheory.integral_pi_comp_equiv`:
  relabelling the coordinates of an i.i.d. configuration along an equivalence `ι ≃ ι'` of index
  types preserves its law and does not change the integral.
* `MeasureTheory.integral_pi_prod_prod`: for independent pairs `(a i, b i)`, the integral over the
  `b i` can be calculated first.

These hold for σ-finite base measures and functions valued in any real normed space.

The `ℝ≥0∞`-valued Tonelli theorem for products, `MeasureTheory.lintegral_fintype_prod_eq_prod`,
comes from Statlib (`Statlib.ForMathlib.MeasureTheory.Integral.Pi`), which this file re-exports.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- A sum of integrable functions of the coordinates is integrable for the product measure. -/
theorem integrable_sum_comp_eval {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    [∀ i, IsFiniteMeasure (μ i)]
    {f : ∀ i, X i → E} (hf : ∀ i, Integrable (f i) (μ i)) :
    Integrable (fun x : ∀ i, X i => ∑ i, f i (x i)) (Measure.pi μ) :=
  integrable_finsetSum _ fun i _ => integrable_comp_eval (hf i)

/-- **Linearity over the coordinates:** the integral of `∑ i, f i (x i)` against a product of
probability measures is the sum of the integrals. -/
theorem integral_sum_comp_eval {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)]
    {f : ∀ i, X i → E} (hf : ∀ i, Integrable (f i) (μ i)) :
    ∫ x : ∀ i, X i, ∑ i, f i (x i) ∂(Measure.pi μ) = ∑ i, ∫ y, f i y ∂μ i := by
  rw [integral_finsetSum _ fun i _ => integrable_comp_eval (hf i)]
  exact Finset.sum_congr rfl fun i _ => integral_comp_eval (hf i).aestronglyMeasurable

/-- **Integrating out an extra coordinate.** For an i.i.d. configuration on `Option ι` under a
σ-finite measure, integrating `g (τ ∘ some) (τ none)` is integrating the inner average
`∫ a, g σ a ∂μ` over the `ι` coordinates, provided `g` is integrable for the product law. -/
theorem integral_pi_option_of_integrable {ι α V : Type*} [Fintype ι] [MeasurableSpace α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure α) [SigmaFinite μ]
    (g : (ι → α) → α → V)
    (hg : Integrable (fun p : (ι → α) × α => g p.1 p.2) ((Measure.pi fun _ : ι => μ).prod μ)) :
    ∫ τ, g (fun i => τ (some i)) (τ none) ∂(Measure.pi fun _ : Option ι => μ) =
      ∫ σ, ∫ a, g σ a ∂μ ∂(Measure.pi fun _ : ι => μ) := by
  rw [← Measure.pi_map_piOptionEquivProd (β := fun _ : Option ι => α) (fun _ => μ),
    integral_map_equiv]
  exact integral_prod (fun p : (ι → α) × α => g p.1 p.2) hg

/-- **Integrating out an extra coordinate**, for a finite measure on a finite type, where
integrability is automatic. -/
theorem integral_pi_option {ι α V : Type*} [Fintype ι] [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure α)
    [IsFiniteMeasure μ] (g : (ι → α) → α → V) :
    ∫ τ, g (fun i => τ (some i)) (τ none) ∂(Measure.pi fun _ : Option ι => μ) =
      ∫ σ, ∫ a, g σ a ∂μ ∂(Measure.pi fun _ : ι => μ) :=
  integral_pi_option_of_integrable μ g Integrable.of_finite

/-- **Two extra replicas are independent of the others.** For an i.i.d. configuration on
`Option (Option ι)`, the average of a function of the coordinates in `ι` times a function of the two
extra coordinates is the product of the averages. -/
theorem integral_pi_option_option_mul {ι α 𝕜 : Type*} [Fintype ι] [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] [RCLike 𝕜] (μ : Measure α) [IsFiniteMeasure μ]
    (f : (ι → α) → 𝕜) (g : α → α → 𝕜) :
    ∫ τ, f (fun i => τ (some (some i))) * g (τ (some none)) (τ none)
        ∂(Measure.pi fun _ : Option (Option ι) => μ) =
      (∫ σ, f σ ∂(Measure.pi fun _ : ι => μ)) * ∫ x, ∫ y, g x y ∂μ ∂μ := by
  rw [integral_pi_option (ι := Option ι) μ fun σ y => f (fun i => σ (some i)) * g (σ none) y,
    integral_pi_option μ fun σ x => ∫ y, f σ * g x y ∂μ]
  simp only [integral_const_mul, integral_mul_const]

/-- **Relabelling the coordinates of an i.i.d. configuration preserves its law.** -/
theorem measurePreserving_comp_equiv_symm {ι ι' α : Type*} [Fintype ι] [Fintype ι']
    [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] (e : ι ≃ ι') :
    MeasurePreserving (fun σ : ι → α => σ ∘ e.symm) (Measure.pi fun _ : ι => μ)
      (Measure.pi fun _ : ι' => μ) :=
  measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ) e (MeasurableEquiv.refl α)
    fun _ => MeasurePreserving.id μ

/-- **Permuting the coordinates of an i.i.d. configuration is a measure-preserving measurable
equivalence**, `a ↦ (i ↦ a (π i))`, bundled with its evaluation formula. -/
theorem exists_measurePreserving_comp_perm_pi {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (π : Equiv.Perm ι) :
    ∃ c : (ι → α) ≃ᵐ (ι → α), (∀ a i, c a i = a (π i)) ∧
      MeasurePreserving c (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) := by
  refine ⟨MeasurableEquiv.piCongrLeft (fun _ : ι => α) π.symm, fun a i => ?_,
    measurePreserving_piCongrLeft (fun _ : ι => μ) π.symm⟩
  have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => α) π.symm a (π i)
  simpa only [π.symm_apply_apply] using this

/-- **Relabelling the coordinates of an i.i.d. configuration.** For an equivalence `e : ι ≃ ι'`
of finite index types, integrating `G` against `μ^ι` is integrating `G (σ ∘ e)` against `μ^ι'`. -/
theorem integral_pi_comp_equiv {ι ι' α V : Type*} [Fintype ι] [Fintype ι'] [MeasurableSpace α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure α} [SigmaFinite μ] (e : ι ≃ ι')
    (G : (ι → α) → V) :
    ∫ τ, G τ ∂(Measure.pi fun _ : ι => μ) =
      ∫ σ : ι' → α, G (fun i => σ (e i)) ∂(Measure.pi fun _ : ι' => μ) :=
  ((measurePreserving_piCongrLeft (fun _ : ι => μ) e.symm).integral_comp' G).symm.trans
    (integral_congr_ae (ae_of_all _ fun σ => congrArg G (funext fun i => by
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast])))

/-- **Change of variables for a finite product measure.** Integrating against the product of
`ν.map ψ` is integrating the coordinatewise `ψ`-image against the product of `ν`; the target type
may differ from the source. Only the image measure `ν.map ψ` must be σ-finite (the instance is
found automatically when `ν` is finite, and is `ψ.sigmaFinite_map` for σ-finite `ν`). -/
theorem integral_pi_map_equiv {ι α β V : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ν : Measure α) (ψ : α ≃ᵐ β) [SigmaFinite (ν.map ψ)] (G : (ι → β) → V) :
    ∫ σ, G σ ∂(Measure.pi fun _ : ι => ν.map ψ) =
      ∫ σ, G (fun i => ψ (σ i)) ∂(Measure.pi fun _ => ν) := by
  rw [← Measure.pi_map_pi (μ := fun _ : ι => ν) (f := fun _ => ψ)
    (fun _ => ψ.measurable.aemeasurable)]
  exact integral_map_equiv (MeasurableEquiv.piCongrRight fun _ : ι => ψ) G

/-- **Change of variables for a product of image measures**, for measurable maps that may depend on
the coordinate. Unlike `integral_pi_map_equiv`, the maps need not be equivalences, and the integrand
has to be almost everywhere strongly measurable. -/
theorem integral_pi_map {ι V : Type*} [Fintype ι] {α β : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSpace (β i)] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ν : ∀ i, Measure (α i)} {ψ : ∀ i, α i → β i} (hψ : ∀ i, Measurable (ψ i))
    [∀ i, SigmaFinite ((ν i).map (ψ i))] {G : (∀ i, β i) → V}
    (hG : AEStronglyMeasurable G (Measure.pi fun i => (ν i).map (ψ i))) :
    ∫ σ, G σ ∂(Measure.pi fun i => (ν i).map (ψ i)) =
      ∫ σ, G (fun i => ψ i (σ i)) ∂(Measure.pi ν) := by
  rw [← Measure.pi_map_pi fun i => (hψ i).aemeasurable] at hG ⊢
  exact integral_map (measurable_pi_iff.2 fun i =>
    (hψ i).comp (measurable_pi_apply i)).aemeasurable hG

/-- **Independent pairs, and an independent variable.** For independent pairs `(a i, b i)` with the
law `ν ⊗ ρ`, the integral can be calculated with fixed `a i` first. -/
theorem integral_pi_prod_prod {ι α β T V : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace T] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ν : Measure α) [SigmaFinite ν] (ρ : Measure β) [SigmaFinite ρ] (τ : Measure T) [SFinite τ]
    {F : (ι → α × β) × T → V}
    (hF : Integrable F ((Measure.pi fun _ : ι => ν.prod ρ).prod τ)) :
    ∫ w, F w ∂((Measure.pi fun _ : ι => ν.prod ρ).prod τ) =
      ∫ a, ∫ z, F (fun i => (a i, z.1 i), z.2) ∂((Measure.pi fun _ : ι => ρ).prod τ)
        ∂(Measure.pi fun _ : ι => ν) := by
  have h := (((measurePreserving_arrowProdEquivProdArrow α β ι (fun _ => ν) fun _ => ρ).symm
    (MeasurableEquiv.arrowProdEquivProdArrow α β ι)).prod (MeasurePreserving.id τ)).comp
      ((measurePreserving_prodAssoc (Measure.pi fun _ : ι => ν) (Measure.pi fun _ : ι => ρ)
        τ).symm MeasurableEquiv.prodAssoc)
  rw [← h.map_eq, integral_map h.measurable.aemeasurable
    (h.map_eq.symm ▸ hF.aestronglyMeasurable)]
  exact integral_prod _ (h.integrable_comp_of_integrable hF)

/-- An integrable function of the first components times an integrable function of the second
components of finitely many pairs is integrable, when the pairs have a common product law. -/
theorem integrable_pi_prod_mul {ι α β : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSpace β] {ν : Measure α} [SigmaFinite ν] {ρ : Measure β} [SigmaFinite ρ]
    {f : (ι → α) → ℝ} (hf : Integrable f (Measure.pi fun _ => ν))
    {g : (ι → β) → ℝ} (hg : Integrable g (Measure.pi fun _ => ρ)) :
    Integrable (fun σ : ι → α × β => f (fun i => (σ i).1) * g (fun i => (σ i).2))
      (Measure.pi fun _ => ν.prod ρ) :=
  (measurePreserving_arrowProdEquivProdArrow α β ι (fun _ => ν)
    fun _ => ρ).integrable_comp_of_integrable (hf.mul_prod hg)

end MeasureTheory
