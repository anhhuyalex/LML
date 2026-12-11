/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two presentations of an i.i.d. family of (count, i.i.d. sequence) pairs

An i.i.d. family indexed by a finite set `I` of pairs `(n_i, y_i)`, with `n_i ~ μ` and `y_i` an
i.i.d. sequence of law `ν`, can be presented as an `I`-indexed product of the laws `μ ⊗ ν^{⊗ℕ}`,
or as the independent pair of the count vector `(n_i)` and the i.i.d. array
`(τ_{(i, j)})_{(i, j) ∈ I × ℕ}`.
`map_pi_prod_infinitePi_curry` identifies the two.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory.Measure

variable {I A T : Type*} [Fintype I] [MeasurableSpace A] [MeasurableSpace T]

/-- **Counts and marks.** The pair of the i.i.d. counts `(n_i)_{i ∈ I}` of law `μ` and the i.i.d.
array of marks `(τ_{(i,j)})` of law `ν`, regrouped as the family of pairs `(n_i, (τ_{(i,j)})_j)`,
has the law `⊗_i (μ ⊗ ν^{⊗ℕ})`. -/
theorem map_pi_prod_infinitePi_curry (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure T)
    [IsProbabilityMeasure ν] :
    ((Measure.pi fun _ : I => μ).prod (infinitePi fun _ : I × ℕ => ν)).map
        (fun z (i : I) => (z.1 i, fun j : ℕ => z.2 (i, j))) =
      Measure.pi fun _ : I => μ.prod (infinitePi fun _ : ℕ => ν) := by
  have hcur := infinitePi_map_curry (X := T) (ι := I) (κ := ℕ) (fun _ _ => ν)
  have hpi : (infinitePi fun _ : I => infinitePi fun _ : ℕ => ν) =
      Measure.pi fun _ : I => infinitePi fun _ : ℕ => ν := infinitePi_eq_pi _
  rw [hpi] at hcur
  have hcm : Measurable (MeasurableEquiv.curry I ℕ T) := (MeasurableEquiv.curry I ℕ T).measurable
  have h1 : ((Measure.pi fun _ : I => μ).prod (infinitePi fun _ : I × ℕ => ν)).map
      (Prod.map id (MeasurableEquiv.curry I ℕ T)) =
      (Measure.pi fun _ : I => μ).prod (Measure.pi fun _ : I => infinitePi fun _ : ℕ => ν) := by
    rw [← Measure.map_prod_map _ _ measurable_id hcm, Measure.map_id, hcur]
  have h2 := (measurePreserving_arrowProdEquivProdArrow A (ℕ → T) I (fun _ => μ)
    (fun _ => infinitePi fun _ : ℕ => ν)).symm (MeasurableEquiv.arrowProdEquivProdArrow A (ℕ → T) I)
  have hfun : (fun (z : (I → A) × (I × ℕ → T)) (i : I) => (z.1 i, fun j : ℕ => z.2 (i, j))) =
      (MeasurableEquiv.arrowProdEquivProdArrow A (ℕ → T) I).symm ∘
        Prod.map id (MeasurableEquiv.curry I ℕ T) := by
    funext z i; rfl
  rw [hfun, ← Measure.map_map (MeasurableEquiv.measurable _) (measurable_id.prodMap hcm), h1]
  exact h2.map_eq

/-- **Iterated integral over counts and marks.** An integral against the family of pairs
`(n_i, (τ_{(i,j)})_j)` of law `⊗_i (μ ⊗ ν^{⊗ℕ})` is the iterated integral over the independent count
vector `n` and the i.i.d. array `τ`. -/
theorem integral_integral_infinitePi_curry (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure T)
    [IsProbabilityMeasure ν] (F : (I → A × (ℕ → T)) → ℝ)
    (hF : Integrable F (Measure.pi fun _ : I => μ.prod (infinitePi fun _ : ℕ => ν))) :
    ∫ n, ∫ τ, F (fun i => (n i, fun j : ℕ => τ (i, j))) ∂infinitePi (fun _ : I × ℕ => ν)
        ∂Measure.pi (fun _ : I => μ) =
      ∫ ω, F ω ∂Measure.pi fun _ : I => μ.prod (infinitePi fun _ : ℕ => ν) := by
  have hΨ : Measurable fun (z : (I → A) × (I × ℕ → T)) (i : I) =>
      (z.1 i, fun j : ℕ => z.2 (i, j)) := by fun_prop
  have hmap := map_pi_prod_infinitePi_curry (I := I) μ ν
  have hint : Integrable (fun z : (I → A) × (I × ℕ → T) => F fun i => (z.1 i, fun j : ℕ => z.2 (i, j)))
      ((Measure.pi fun _ : I => μ).prod (infinitePi fun _ : I × ℕ => ν)) := by
    rw [← hmap] at hF
    exact (integrable_map_measure hF.aestronglyMeasurable hΨ.aemeasurable).1 hF
  rw [← integral_prod _ hint, ← hmap]
  exact (integral_map hΨ.aemeasurable (hmap ▸ hF.aestronglyMeasurable)).symm

end MeasureTheory.Measure
