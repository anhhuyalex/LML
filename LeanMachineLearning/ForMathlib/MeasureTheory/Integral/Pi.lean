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

Both hold for σ-finite base measures and functions valued in any real normed space.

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

/-- **Change of variables for a finite product measure.** Integrating against the product of
`ν.map ψ` is integrating the coordinatewise `ψ`-image against the product of `ν`; the target type
may differ from the source. The base measure only needs to be σ-finite (the instance on `ν.map ψ`
is found automatically when `ν` is finite, and is `ψ.sigmaFinite_map` in general). -/
theorem integral_pi_map_equiv {ι α β V : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ν : Measure α) [SigmaFinite ν] (ψ : α ≃ᵐ β) [SigmaFinite (ν.map ψ)] (G : (ι → β) → V) :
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

end LintegralProd

end MeasureTheory
