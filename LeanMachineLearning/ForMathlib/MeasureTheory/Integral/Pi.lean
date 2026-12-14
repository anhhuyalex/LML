/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Changes of variables for integrals against finite product measures

* `MeasureTheory.integral_pi_succ_last`: splitting off the last coordinate of an i.i.d.
  configuration on `Fin (N + 1)` turns `Measure.pi` into `μ.prod (Measure.pi …)`.
* `MeasureTheory.integral_pi_map_equiv`: integrating against the product of `ν.map ψ` is
  integrating the coordinatewise `ψ`-image against the product of `ν`.

* `MeasureTheory.integral_pi_option_of_integrable`, `MeasureTheory.integral_pi_option`: for
  `Option ι` coordinates, the extra coordinate `none` can be integrated out first.
* `MeasureTheory.measurePreserving_comp_equiv_symm`, `MeasureTheory.integral_pi_comp_equiv`:
  relabelling the coordinates of an i.i.d. configuration along an equivalence `ι ≃ ι'` of index
  types preserves its law and does not change the integral.

These hold for σ-finite base measures and functions valued in any real normed space.

* `MeasureTheory.lintegral_fin_nat_prod_eq_prod`, `MeasureTheory.lintegral_fintype_prod_eq_prod`:
  the lower integral of `∏ i, f i (x i)` against a product of σ-finite measures is the product of
  the lower integrals (the `ℝ≥0∞` versions of Mathlib's `integral_fintype_prod_eq_prod`).
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

section SuccLast

variable {α : Type*} [MeasurableSpace α] {N : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Splitting off the last site of an i.i.d. configuration, for a σ-finite site law and a
function valued in any real normed space. -/
theorem integral_pi_succ_last (μ : Measure α) [SigmaFinite μ]
    (G : α × (Fin N → α) → V) :
    ∫ σ : Fin (N + 1) → α, G (σ (Fin.last N), fun j => σ j.castSucc)
        ∂(Measure.pi fun _ : Fin (N + 1) => μ) =
      ∫ p, G p ∂(μ.prod (Measure.pi fun _ : Fin N => μ)) := by
  have h :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => μ) (Fin.last N)).integral_comp'
      (g := G)
  have he : ∀ σ : Fin (N + 1) → α,
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => α) (Fin.last N) σ =
        (σ (Fin.last N), fun j => σ j.castSucc) := fun σ =>
    Prod.ext rfl (funext fun j => by
      simp [MeasurableEquiv.piFinSuccAbove]; rfl)
  simp only [he] at h
  exact h

end SuccLast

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

section LintegralProd

open scoped ENNReal

/-- **Fubini–Tonelli for products in `n` variables**: the lower integral of `∏ i, f i (x i)`
against a product of σ-finite measures is the product of the lower integrals (the
`ℝ≥0∞`-valued companion of `integral_fin_nat_prod_eq_prod`). -/
theorem lintegral_fin_nat_prod_eq_prod {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {f : (i : Fin n) → E i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : Fin n) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _), Fin.prod_univ_succAbove _ 0]
    simp_rw [Fin.prod_univ_succAbove _ 0, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [lintegral_prod_mul (g := fun y : (j : Fin n) → E (Fin.succAbove 0 j) =>
        ∏ j, f (Fin.succAbove 0 j) (y j)) (hf 0).aemeasurable
      (Finset.measurable_prod _ fun j _ => (hf _).comp (measurable_pi_apply j)).aemeasurable,
      ih fun j => hf _]

/-- **Fubini–Tonelli for products over a finite type**: the lower integral of `∏ i, f i (x i)`
against a product of σ-finite measures is the product of the lower integrals (the
`ℝ≥0∞`-valued companion of `integral_fintype_prod_eq_prod`). -/
theorem lintegral_fintype_prod_eq_prod {ι : Type*} [Fintype ι] {E : ι → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : ι) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {f : (i : ι) → E i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : ι) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  let e := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft _ e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  exact lintegral_fin_nat_prod_eq_prod fun i => hf (e i)

/-- The lower integral of a product of almost everywhere measurable coordinate functions
factors. Adapted from TauCeti's `lintegral_fintype_prod_eq_prod₀` in
`TauCeti/MeasureTheory/Integral/Pi.lean`. -/
theorem lintegral_fintype_prod_eq_prod_of_aemeasurable {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, α i → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) (μ i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  have hae : ∀ᵐ x ∂Measure.pi μ, ∀ i, f i (x i) = (hf i).mk (f i) (x i) :=
    Filter.eventually_all.2 fun i =>
      (Measure.tendsto_eval_ae_ae (μ := μ) (i := i)).eventually (hf i).ae_eq_mk
  rw [lintegral_congr_ae (hae.mono fun x hx => Finset.prod_congr rfl fun i _ => hx i),
    lintegral_fintype_prod_eq_prod fun i => (hf i).measurable_mk]
  exact Finset.prod_congr rfl fun i _ => (lintegral_congr_ae (hf i).ae_eq_mk).symm

end LintegralProd

end MeasureTheory
