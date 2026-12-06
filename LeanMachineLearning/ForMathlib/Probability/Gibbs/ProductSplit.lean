/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedProd

/-!
# A Gibbs measure whose energy splits over the last site is a product

If the energy of a configuration of `N + 1` i.i.d. sites is `E₁(first N sites) + E₂(last site)`,
the Gibbs measure is the product of the Gibbs measures of the two parts.  This is the decoupling of
the last spin at `t = 0` in Talagrand's cavity path (Eq. (1.375)).

The statements hold for any σ-finite site law and any energies (no measurability, boundedness or
integrability): they follow from `Measure.tilted_prod_tilted`, which needs none of these.

* `MeasureTheory.map_tilted_pi_succ_last`: the measure statement.
* `MeasureTheory.integral_tilted_pi_succ_last`: the iterated-integral form, for an observable
  valued in any real normed space and integrable for the product law.
* `MeasureTheory.integral_pi_tilted_split_smul`: replicas, for `Ψ₁ • Ψ₂` with `Ψ₁` scalar
  (`RCLike`) and `Ψ₂` vector-valued; `MeasureTheory.integral_pi_tilted_split` is its product
  form.
-/

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {N : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Splitting off the last site, `σ ↦ (σ last, σ ∘ castSucc)`, as a measurable equivalence. -/
theorem piFinSuccAbove_last_apply (σ : Fin (N + 1) → α) :
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => α) (Fin.last N) σ =
      (σ (Fin.last N), fun j => σ j.castSucc) :=
  Prod.ext rfl (funext fun j => by simp [MeasurableEquiv.piFinSuccAbove]; rfl)

/-- **The Gibbs measure of a split energy, as a measure statement**: the image of the tilted law of
`N + 1` sites under `σ ↦ (σ last, σ ∘ castSucc)` is the product of the two tilted laws. -/
theorem map_tilted_pi_succ_last (μ : Measure α) [SigmaFinite μ]
    (E₁ : (Fin N → α) → ℝ) (E₂ : α → ℝ) :
    ((Measure.pi fun _ : Fin (N + 1) => μ).tilted
        (fun σ => E₁ (fun j => σ j.castSucc) + E₂ (σ (Fin.last N)))).map
      (fun σ => (σ (Fin.last N), fun j => σ j.castSucc)) =
    (μ.tilted E₂).prod ((Measure.pi fun _ : Fin N => μ).tilted E₁) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => α) (Fin.last N)
  have he : (fun σ : Fin (N + 1) → α => (σ (Fin.last N), fun j => σ j.castSucc)) = e :=
    funext fun σ => (piFinSuccAbove_last_apply σ).symm
  have hE : (fun σ : Fin (N + 1) → α => E₁ (fun j => σ j.castSucc) + E₂ (σ (Fin.last N))) ∘
      e.symm = fun p => E₂ p.1 + E₁ p.2 := by
    funext p
    have h := e.apply_symm_apply p
    rw [← he] at h
    have h1 : e.symm p (Fin.last N) = p.1 := congrArg Prod.fst h
    have h2 : (fun j => e.symm p j.castSucc) = p.2 := congrArg Prod.snd h
    simp only [Function.comp_apply]
    rw [add_comm, h1, h2]
  rw [he, map_tilted_measurableEquiv e (measurePreserving_piFinSuccAbove _ _), hE,
    Measure.tilted_prod_tilted]

/-- **The Gibbs measure of an energy that splits over the last site is a product.** A function of
the first `N` sites and the last site, valued in any real normed space and integrable for the
product of the two tilted laws, integrates against the tilted measure as the iterated integral
against the tilted measures of the two parts. -/
theorem integral_tilted_pi_succ_last (μ : Measure α) [SigmaFinite μ]
    (E₁ : (Fin N → α) → ℝ) (E₂ : α → ℝ) (Φ : (Fin N → α) → α → V)
    (hΦ : Integrable (fun p : α × (Fin N → α) => Φ p.2 p.1)
      ((μ.tilted E₂).prod ((Measure.pi fun _ : Fin N => μ).tilted E₁))) :
    ∫ σ : Fin (N + 1) → α, Φ (fun j => σ j.castSucc) (σ (Fin.last N))
        ∂((Measure.pi fun _ : Fin (N + 1) => μ).tilted
          (fun σ => E₁ (fun j => σ j.castSucc) + E₂ (σ (Fin.last N)))) =
      ∫ τ, ∫ a, Φ τ a ∂(μ.tilted E₂) ∂((Measure.pi fun _ : Fin N => μ).tilted E₁) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => α) (Fin.last N)
  have h := integral_map_equiv (μ := (Measure.pi fun _ : Fin (N + 1) => μ).tilted
    (fun σ => E₁ (fun j => σ j.castSucc) + E₂ (σ (Fin.last N)))) e
    (fun p : α × (Fin N → α) => Φ p.2 p.1)
  have hmap := map_tilted_pi_succ_last μ E₁ E₂
  simp only [piFinSuccAbove_last_apply, e] at h
  rw [← h, show (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => α) (Fin.last N) :
      (Fin (N + 1) → α) → α × (Fin N → α)) = fun σ => (σ (Fin.last N), fun j => σ j.castSucc)
      from funext piFinSuccAbove_last_apply, hmap, integral_prod_symm _ hΦ]

/-- **Replicas of a split Gibbs measure.** For `ι` i.i.d. replicas of a configuration of `N + 1`
sites with energy `E₁(first N sites) + E₂(last site)`, the average of `Ψ₁ • Ψ₂`, with `Ψ₁` a
scalar function of the first `N` sites of all replicas and `Ψ₂` a vector-valued function of the
last sites of all replicas, is the product of the two replica averages (for the Gibbs measures of
`E₁` and of `E₂`). No measurability, integrability or boundedness is needed. -/
theorem integral_pi_tilted_split_smul {ι : Type*} [Fintype ι] (μ : Measure α) [SigmaFinite μ]
    (E₁ : (Fin N → α) → ℝ) (E₂ : α → ℝ) {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 V]
    (Ψ₁ : (ι → Fin N → α) → 𝕜) (Ψ₂ : (ι → α) → V) :
    ∫ σ : ι → Fin (N + 1) → α, Ψ₁ (fun i j => σ i j.castSucc) • Ψ₂ (fun i => σ i (Fin.last N))
        ∂(Measure.pi fun _ : ι => (Measure.pi fun _ : Fin (N + 1) => μ).tilted
          (fun σ => E₁ (fun j => σ j.castSucc) + E₂ (σ (Fin.last N)))) =
      (∫ τ, Ψ₁ τ ∂(Measure.pi fun _ : ι => (Measure.pi fun _ : Fin N => μ).tilted E₁)) •
        ∫ a, Ψ₂ a ∂(Measure.pi fun _ : ι => μ.tilted E₂) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => α) (Fin.last N)
  set G : (ι → Fin (N + 1) → α) ≃ᵐ (ι → Fin N → α) × (ι → α) :=
    ((MeasurableEquiv.piCongrRight fun _ : ι => e).trans
      (MeasurableEquiv.arrowProdEquivProdArrow α (Fin N → α) ι)).trans MeasurableEquiv.prodComm
  have hmap := map_tilted_pi_succ_last μ E₁ E₂
  rw [show (fun σ : Fin (N + 1) → α => (σ (Fin.last N), fun j => σ j.castSucc)) = e from
    funext fun σ => (piFinSuccAbove_last_apply σ).symm] at hmap
  have hG : (Measure.pi fun _ : ι => (Measure.pi fun _ : Fin (N + 1) => μ).tilted
      (fun σ => E₁ (fun j => σ j.castSucc) + E₂ (σ (Fin.last N)))).map G =
      (Measure.pi fun _ : ι => (Measure.pi fun _ : Fin N => μ).tilted E₁).prod
        (Measure.pi fun _ : ι => μ.tilted E₂) := by
    have h1 := Measure.pi_map_pi (ι := ι)
      (μ := fun _ => (Measure.pi fun _ : Fin (N + 1) => μ).tilted
        (fun σ => E₁ (fun j => σ j.castSucc) + E₂ (σ (Fin.last N)))) (f := fun _ => e)
      (fun _ => e.measurable.aemeasurable)
    rw [hmap] at h1
    rw [MeasurableEquiv.coe_trans, MeasurableEquiv.coe_trans,
      ← Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop),
      ← Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _)]
    erw [h1]
    rw [(measurePreserving_arrowProdEquivProdArrow α (Fin N → α) ι
      (fun _ => μ.tilted E₂) (fun _ => (Measure.pi fun _ : Fin N => μ).tilted E₁)).map_eq]
    exact Measure.prod_swap
  have h := integral_map_equiv (μ := Measure.pi fun _ : ι =>
    (Measure.pi fun _ : Fin (N + 1) => μ).tilted
      (fun σ => E₁ (fun j => σ j.castSucc) + E₂ (σ (Fin.last N)))) G
    (fun p : (ι → Fin N → α) × (ι → α) => Ψ₁ p.1 • Ψ₂ p.2)
  rw [hG, integral_prod_smul (fun τ => Ψ₁ τ) (fun a => Ψ₂ a)] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h1 : (G x).1 = fun i j => x i j.castSucc :=
    funext fun i => congrArg Prod.snd (piFinSuccAbove_last_apply (x i))
  have h2 : (G x).2 = fun i => x i (Fin.last N) :=
    funext fun i => congrArg Prod.fst (piFinSuccAbove_last_apply (x i))
  change _ = Ψ₁ (G x).1 • Ψ₂ (G x).2
  rw [h1, h2]

/-- The product form of `integral_pi_tilted_split_smul`, for observables valued in `ℝ` or `ℂ`. -/
theorem integral_pi_tilted_split {ι : Type*} [Fintype ι] (μ : Measure α) [SigmaFinite μ]
    (E₁ : (Fin N → α) → ℝ) (E₂ : α → ℝ) {𝕜 : Type*} [RCLike 𝕜]
    (Ψ₁ : (ι → Fin N → α) → 𝕜) (Ψ₂ : (ι → α) → 𝕜) :
    ∫ σ : ι → Fin (N + 1) → α, Ψ₁ (fun i j => σ i j.castSucc) * Ψ₂ (fun i => σ i (Fin.last N))
        ∂(Measure.pi fun _ : ι => (Measure.pi fun _ : Fin (N + 1) => μ).tilted
          (fun σ => E₁ (fun j => σ j.castSucc) + E₂ (σ (Fin.last N)))) =
      (∫ τ, Ψ₁ τ ∂(Measure.pi fun _ : ι => (Measure.pi fun _ : Fin N => μ).tilted E₁)) *
        ∫ a, Ψ₂ a ∂(Measure.pi fun _ : ι => μ.tilted E₂) :=
  integral_pi_tilted_split_smul μ E₁ E₂ Ψ₁ Ψ₂

end MeasureTheory
