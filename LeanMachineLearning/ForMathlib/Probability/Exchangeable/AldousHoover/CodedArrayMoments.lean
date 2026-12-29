/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.ProductMeasure
public import Mathlib.Probability.ProductMeasure

/-!
# Moments of a coded separately exchangeable array

The Aldous–Hoover theorem codes a separately exchangeable array by independent variables: a common
variable `w`, a variable `u l` for every row, `v i` for every column and `x (l, i)` for every entry.
Given `w`, `u` and `v`, the entries are independent. Given `w` and `u`, the columns are independent.
So the moments of the array are integrals of products of the averages over the variables `x` and
`v`.

The spaces of the variables are arbitrary probability spaces, and the functions are real or complex.

## Main results

* `ProbabilityTheory.integral_prod_aldousHoover_entries`: products over distinct entries.
* `ProbabilityTheory.integral_prod_columns`: products of functions of distinct columns.
* `ProbabilityTheory.integral_prod_aldousHoover_columns`: both steps.
-/

@[expose] public section

open MeasureTheory Function Finset

namespace ProbabilityTheory

variable {α γ₁ γ₂ δ E T₁ T₂ 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace γ₁]
  [MeasurableSpace γ₂] [MeasurableSpace δ] [MeasurableSpace E] [RCLike 𝕜] {μ : Measure α}
  [IsProbabilityMeasure μ] {ν₁ : Measure γ₁} {ν₂ : Measure γ₂} [IsProbabilityMeasure ν₂]
  {ρ : Measure δ} [IsProbabilityMeasure ρ]

omit [IsProbabilityMeasure ν₂] in
/-- **The entries of a coded array are independent given the codes of the rows and columns.**
The mean of a product over distinct entries of the array `τ (w, u l, v i, x (l, i))` is the mean of
the product of the averages in the variables `x`. -/
theorem integral_prod_aldousHoover_entries {τ : α × γ₁ × γ₂ × δ → E} (hτ : Measurable τ)
    (F : Finset (T₁ × T₂)) {f : T₁ × T₂ → E → 𝕜} (hf : ∀ p, Measurable (f p)) {C : ℝ}
    (hC : ∀ p y, ‖f p y‖ ≤ C) :
    ∫ η : (α × (T₁ → γ₁) × (T₂ → γ₂)) × (T₁ × T₂ → δ),
      ∏ p ∈ F, f p (τ (η.1.1, η.1.2.1 p.1, η.1.2.2 p.2, η.2 p))
      ∂((μ.prod ((Measure.infinitePi fun _ => ν₁).prod (Measure.infinitePi fun _ => ν₂))).prod
        (Measure.infinitePi fun _ => ρ)) =
    ∫ y : α × (T₁ → γ₁) × (T₂ → γ₂), ∏ p ∈ F,
      ∫ x, f p (τ (y.1, y.2.1 p.1, y.2.2 p.2, x)) ∂ρ
      ∂(μ.prod ((Measure.infinitePi fun _ => ν₁).prod (Measure.infinitePi fun _ => ν₂))) := by
  have hm : ∀ p : T₁ × T₂, Measurable fun η : (α × (T₁ → γ₁) × (T₂ → γ₂)) × (T₁ × T₂ → δ) =>
      f p (τ (η.1.1, η.1.2.1 p.1, η.1.2.2 p.2, η.2 p)) := fun p => (hf p).comp (by fun_prop)
  rw [integral_prod _ (.of_bound (Finset.measurable_prod _ fun p _ => hm p).aestronglyMeasurable
    (C ^ F.card) (ae_of_all _ fun η => ?_))]
  · exact integral_congr_ae (ae_of_all _ fun y => integral_prod_infinitePi (fun _ => ρ) F
      (φ := fun p x => f p (τ (y.1, y.2.1 p.1, y.2.2 p.2, x))) fun p => (hf p).comp (by fun_prop))
  · rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => hC p _).trans_eq (by simp)

/-- **Products over distinct columns.** For functions `g j` of the codes, the mean of the product
of `g j` at distinct columns `i j` is the mean of the product of the averages over the code of a
column. -/
theorem integral_prod_columns {J : Type*} [Fintype J] (i : J ↪ T₂)
    {g : J → α × (T₁ → γ₁) × γ₂ → 𝕜} (hg : ∀ j, Measurable (g j))
    (hC : ∀ j, ∃ C, ∀ y, ‖g j y‖ ≤ C) :
    ∫ y : α × (T₁ → γ₁) × (T₂ → γ₂), ∏ j, g j (y.1, y.2.1, y.2.2 (i j))
      ∂(μ.prod ((Measure.infinitePi fun _ => ν₁).prod (Measure.infinitePi fun _ => ν₂))) =
    ∫ y : α × (T₁ → γ₁), ∏ j, ∫ v, g j (y.1, y.2, v) ∂ν₂
      ∂(μ.prod (Measure.infinitePi fun _ => ν₁)) := by
  choose C hC using hC
  have hm : ∀ j, Measurable fun y : (α × (T₁ → γ₁)) × (T₂ → γ₂) =>
      g j (y.1.1, y.1.2, y.2 (i j)) := fun j => (hg j).comp (by fun_prop)
  refine ((measurePreserving_prodAssoc μ (Measure.infinitePi fun _ => ν₁)
    (Measure.infinitePi fun _ => ν₂)).integral_comp' (f := MeasurableEquiv.prodAssoc)
      (fun y : α × (T₁ → γ₁) × (T₂ → γ₂) => ∏ j, g j (y.1, y.2.1, y.2.2 (i j)))).symm.trans ?_
  refine (integral_prod _ (.of_bound (Finset.measurable_prod _ fun p _ => hm p).aestronglyMeasurable
    (∏ j, C j) (ae_of_all _ fun η => ?_))).trans ?_
  · rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => hC p _
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h := TauCeti.measurePreserving_infinitePi_comp_of_injective (fun _ => ν₂) i.injective
    have h1 := h.hasLaw.integral_comp (f := fun x : J → γ₂ => ∏ j, g j (y.1, y.2, x j))
      (Finset.measurable_prod _ fun j _ => (hg j).comp (by fun_prop)).aestronglyMeasurable
    refine h1.trans ?_
    exact integral_prod_infinitePi (fun _ => ν₂) univ (φ := fun j v => g j (y.1, y.2, v))
      fun j => (hg j).comp (by fun_prop)

/-- **Products of entries in distinct columns.** For finite sets `L j` of rows and distinct columns
`i j`, the mean of the product over `j` and `l ∈ L j` of `f (τ (w, u l, v (i j), x (l, i j)))` is
the mean over `w` and `u` of `∏ j, ∫ v, ∏ l ∈ L j, f̄ (w, u l, v)`, where `f̄` is the average of
`f ∘ τ` in the last variable. -/
theorem integral_prod_aldousHoover_columns {J : Type*} [Fintype J] (i : J ↪ T₂)
    {τ : α × γ₁ × γ₂ × δ → E} (hτ : Measurable τ) (L : J → Finset T₁) {f : E → 𝕜}
    (hf : Measurable f) {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) :
    ∫ η : (α × (T₁ → γ₁) × (T₂ → γ₂)) × (T₁ × T₂ → δ),
      ∏ j, ∏ l ∈ L j, f (τ (η.1.1, η.1.2.1 l, η.1.2.2 (i j), η.2 (l, i j)))
      ∂((μ.prod ((Measure.infinitePi fun _ => ν₁).prod (Measure.infinitePi fun _ => ν₂))).prod
        (Measure.infinitePi fun _ => ρ)) =
    ∫ y : α × (T₁ → γ₁), ∏ j, ∫ v, ∏ l ∈ L j, ∫ x, f (τ (y.1, y.2 l, v, x)) ∂ρ ∂ν₂
      ∂(μ.prod (Measure.infinitePi fun _ => ν₁)) := by
  classical
  have hF : Set.InjOn (fun q : (_ : J) × T₁ => (q.2, i q.1)) (univ.sigma L : Finset _) := by
    rintro ⟨j, l⟩ - ⟨j', l'⟩ - h
    simp only [Prod.mk.injEq, i.injective.eq_iff] at h
    rw [h.1, h.2]
  have hp : ∀ G : T₁ × T₂ → 𝕜, ∏ j, ∏ l ∈ L j, G (l, i j) =
      ∏ p ∈ (univ.sigma L).image fun q => (q.2, i q.1), G p := fun G => by
    rw [Finset.prod_image hF, Finset.prod_sigma]
  have h1 := integral_prod_aldousHoover_entries (μ := μ) (ν₁ := ν₁) (ν₂ := ν₂) (ρ := ρ) hτ
    ((univ.sigma L).image fun q => (q.2, i q.1)) (f := fun _ => f) (fun _ => hf) fun _ => hC
  have hm : Measurable fun q : α × γ₁ × γ₂ => ∫ x, f (τ (q.1, q.2.1, q.2.2, x)) ∂ρ :=
    (StronglyMeasurable.integral_prod_right (f := fun (q : α × γ₁ × γ₂) (x : δ) =>
      f (τ (q.1, q.2.1, q.2.2, x))) (hf.comp (by fun_prop)).stronglyMeasurable).measurable
  have hb : ∀ q : α × γ₁ × γ₂, ‖∫ x, f (τ (q.1, q.2.1, q.2.2, x)) ∂ρ‖ ≤ C := fun q => by
    simpa using norm_integral_le_of_norm_le_const (μ := ρ) (ae_of_all _ fun x => hC _)
  have h2 := integral_prod_columns (μ := μ) (ν₁ := ν₁) (ν₂ := ν₂) i
    (g := fun j (y : α × (T₁ → γ₁) × γ₂) => ∏ l ∈ L j, ∫ x, f (τ (y.1, y.2.1 l, y.2.2, x)) ∂ρ)
    (fun j => Finset.measurable_prod _ fun l _ => hm.comp (f := fun y : α × (T₁ → γ₁) × γ₂ =>
      (y.1, y.2.1 l, y.2.2)) (by fun_prop)) fun j => ⟨C ^ (L j).card, fun y => by
        rw [norm_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ =>
          hb (y.1, y.2.1 l, y.2.2)).trans_eq (by simp)⟩
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun η => ?_)) (h1.trans (Eq.trans
    (integral_congr_ae (ae_of_all _ fun y => ?_)) h2))
  · exact hp fun p => f (τ (η.1.1, η.1.2.1 p.1, η.1.2.2 p.2, η.2 p))
  · exact (hp fun p => ∫ x, f (τ (y.1, y.2.1 p.1, y.2.2 p.2, x)) ∂ρ).symm

end ProbabilityTheory
