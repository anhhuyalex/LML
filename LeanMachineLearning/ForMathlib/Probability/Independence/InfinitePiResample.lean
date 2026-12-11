/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Resampling a coordinate of an infinite product measure

For the infinite product `P = ⊗_i ν_i` and a function `Φ τ x` that ignores the `k`th coordinate of
`τ`, `E Φ(τ, τ_k) = E ∫ Φ(τ, x) dν_k(x)`. This is the step where, in Talagrand's proof of
Lemma 6.5.4, the new term of the Hamiltonian is a fresh independent copy. The proof uses the
independence of the coordinate `k` from the other coordinates
(`iIndepFun.indepFun_set_of_disjoint`), so no finite-dimensional reduction is needed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function

namespace MeasureTheory

variable {κ T : Type*} [DecidableEq κ] [MeasurableSpace T]

/-- **Resampling a coordinate of an infinite product.** If `Φ τ x` does not depend on the `k`th
coordinate of `τ`, then `E Φ(τ, τ_k)` equals `E ∫ Φ(τ, x) dν_k(x)`: replacing the `k`th coordinate
by an independent copy does not change the expectation. -/
theorem integral_apply_coord_eq_integral_integral_infinitePi (ν : κ → Measure T)
    [∀ i, IsProbabilityMeasure (ν i)] (k : κ) (Φ : (κ → T) → T → ℝ)
    (hΦ : ∀ τ s x, Φ (update τ k s) x = Φ τ x) (hm : Measurable (uncurry Φ))
    (hint : Integrable (fun τ => Φ τ (τ k)) (Measure.infinitePi ν)) :
    ∫ τ, Φ τ (τ k) ∂Measure.infinitePi ν =
      ∫ τ, ∫ x, Φ τ x ∂ν k ∂Measure.infinitePi ν := by
  set P := Measure.infinitePi ν with hP
  have hne : Nonempty T := nonempty_of_isProbabilityMeasure (ν k)
  obtain ⟨d⟩ := hne
  set X : (κ → T) → T := fun τ => τ k with hX
  set Y : (κ → T) → (κ → T) := fun τ => update τ k d with hY
  have hXm : Measurable X := measurable_pi_apply k
  have hYm : Measurable Y := measurable_update_left
  have hind : IndepFun X Y P := by
    have h := iIndepFun_infinitePi (Ω := fun _ : κ => T) (P := ν) (X := fun _ => id)
      (fun _ => measurable_id)
    have h2 := h.indepFun_set_of_disjoint (fun i => measurable_pi_apply i) {k} {k}ᶜ
      disjoint_compl_right
    let g : (({k}ᶜ : Set κ) → T) → (κ → T) := fun b i => if hi : i = k then d else b ⟨i, hi⟩
    have hg : Measurable g := measurable_pi_iff.2 fun i => by
      by_cases hi : i = k
      · simp [g, hi]
      · simpa [g, hi] using measurable_pi_apply (⟨i, hi⟩ : ({k}ᶜ : Set κ))
    have hA : Measurable (fun a : (({k} : Set κ) → T) => a ⟨k, rfl⟩) :=
      measurable_pi_apply (⟨k, rfl⟩ : ({k} : Set κ))
    have h3 := h2.comp hA hg
    have hYeq : Y = fun τ => g (fun i : ({k}ᶜ : Set κ) => τ i) := by
      funext τ i
      by_cases hi : i = k
      · simp [hY, g, hi]
      · simp [hY, g, hi]
    rw [hYeq]
    exact h3
  have hlaw : P.map (fun τ => (X τ, Y τ)) = (ν k).prod (P.map Y) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable).1 hind,
      hP, Measure.infinitePi_map_eval]
  set F : T × (κ → T) → ℝ := fun z => Φ z.2 z.1 with hF
  have hFm : Measurable F := hm.comp (measurable_snd.prodMk measurable_fst)
  have hXY : Measurable fun τ : κ → T => (X τ, Y τ) := hXm.prodMk hYm
  have hFXY : ∀ τ, F (X τ, Y τ) = Φ τ (τ k) := fun τ => hΦ τ d (τ k)
  have hint' : Integrable F ((ν k).prod (P.map Y)) := by
    rw [← hlaw, integrable_map_measure hFm.aestronglyMeasurable hXY.aemeasurable]
    exact hint.congr (ae_of_all _ fun τ => (hFXY τ).symm)
  calc ∫ τ, Φ τ (τ k) ∂P = ∫ τ, F (X τ, Y τ) ∂P := by simp only [hFXY]
    _ = ∫ z, F z ∂P.map (fun τ => (X τ, Y τ)) :=
        (integral_map hXY.aemeasurable hFm.aestronglyMeasurable).symm
    _ = ∫ z, F z ∂(ν k).prod (P.map Y) := by rw [hlaw]
    _ = ∫ y, ∫ x, Φ y x ∂ν k ∂P.map Y := integral_prod_symm _ hint'
    _ = ∫ τ, ∫ x, Φ (Y τ) x ∂ν k ∂P :=
        integral_map hYm.aemeasurable
          ((MeasureTheory.StronglyMeasurable.integral_prod_right' (ν := ν k)
            hm.stronglyMeasurable).aestronglyMeasurable)
    _ = ∫ τ, ∫ x, Φ τ x ∂ν k ∂P := by simp only [hY, hΦ]

end MeasureTheory
