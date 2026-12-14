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
# Two presentations of an i.i.d. family of (count, i.i.d. family) pairs

An i.i.d. family indexed by a finite set `I` of pairs `(n_i, y_i)`, with `n_i ~ μ` and `y_i` an
i.i.d. family of law `ν` indexed by an arbitrary type `K` (for the diluted model `K = ℕ`), can be
presented as an `I`-indexed product of the laws `μ ⊗ ν^{⊗K}`, or as the independent pair of the
count vector `(n_i)` and the i.i.d. array `(τ_{(i, j)})_{(i, j) ∈ I × K}`.
`map_pi_prod_infinitePi_curry_general` identifies the two, and `map_pi_prod_infinitePi_curry` is the
case `K = ℕ` of the diluted model (with `integral_integral_infinitePi_curry`).
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory.Measure

variable {I K A T : Type*} [Fintype I] [MeasurableSpace A] [MeasurableSpace T]

/-- **Counts and marks.** The pair of the i.i.d. counts `(n_i)_{i ∈ I}` of law `μ` and the i.i.d.
array of marks `(τ_{(i,j)})` of law `ν`, regrouped as the family of pairs `(n_i, (τ_{(i,j)})_j)`,
has the law `⊗_i (μ ⊗ ν^{⊗K})`. -/
theorem map_pi_prod_infinitePi_curry_general (μ : Measure A) [IsProbabilityMeasure μ]
    (ν : Measure T) [IsProbabilityMeasure ν] :
    ((Measure.pi fun _ : I => μ).prod (infinitePi fun _ : I × K => ν)).map
        (fun z (i : I) => (z.1 i, fun j : K => z.2 (i, j))) =
      Measure.pi fun _ : I => μ.prod (infinitePi fun _ : K => ν) := by
  have hcur := infinitePi_map_curry (X := T) (ι := I) (κ := K) (fun _ _ => ν)
  have hpi : (infinitePi fun _ : I => infinitePi fun _ : K => ν) =
      Measure.pi fun _ : I => infinitePi fun _ : K => ν := infinitePi_eq_pi _
  rw [hpi] at hcur
  have hcm : Measurable (MeasurableEquiv.curry I K T) := (MeasurableEquiv.curry I K T).measurable
  have h1 : ((Measure.pi fun _ : I => μ).prod (infinitePi fun _ : I × K => ν)).map
      (Prod.map id (MeasurableEquiv.curry I K T)) =
      (Measure.pi fun _ : I => μ).prod (Measure.pi fun _ : I => infinitePi fun _ : K => ν) := by
    rw [← Measure.map_prod_map _ _ measurable_id hcm, Measure.map_id, hcur]
  have h2 := (measurePreserving_arrowProdEquivProdArrow A (K → T) I (fun _ => μ)
    (fun _ => infinitePi fun _ : K => ν)).symm (MeasurableEquiv.arrowProdEquivProdArrow A (K → T) I)
  have hfun : (fun (z : (I → A) × (I × K → T)) (i : I) => (z.1 i, fun j : K => z.2 (i, j))) =
      (MeasurableEquiv.arrowProdEquivProdArrow A (K → T) I).symm ∘
        Prod.map id (MeasurableEquiv.curry I K T) := by
    funext z i; rfl
  rw [hfun, ← Measure.map_map (MeasurableEquiv.measurable _) (measurable_id.prodMap hcm), h1]
  exact h2.map_eq

/-- **Iterated integral over counts and marks.** An integral against the family of pairs
`(n_i, (τ_{(i,j)})_j)` of law `⊗_i (μ ⊗ ν^{⊗K})`, valued in any real normed space, is the iterated
integral over the independent count vector `n` and the i.i.d. array `τ`. -/
theorem integral_integral_infinitePi_curry_general {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure T)
    [IsProbabilityMeasure ν]
    (F : (I → A × (K → T)) → E)
    (hF : Integrable F (Measure.pi fun _ : I => μ.prod (infinitePi fun _ : K => ν))) :
    ∫ n, ∫ τ, F (fun i => (n i, fun j : K => τ (i, j))) ∂infinitePi (fun _ : I × K => ν)
        ∂Measure.pi (fun _ : I => μ) =
      ∫ ω, F ω ∂Measure.pi fun _ : I => μ.prod (infinitePi fun _ : K => ν) := by
  have hΨ : Measurable fun (z : (I → A) × (I × K → T)) (i : I) =>
      (z.1 i, fun j : K => z.2 (i, j)) := by fun_prop
  have hmap := map_pi_prod_infinitePi_curry_general (I := I) (K := K) μ ν
  have hint : Integrable
      (fun z : (I → A) × (I × K → T) => F fun i => (z.1 i, fun j : K => z.2 (i, j)))
      ((Measure.pi fun _ : I => μ).prod (infinitePi fun _ : I × K => ν)) := by
    rw [← hmap] at hF
    exact (integrable_map_measure hF.aestronglyMeasurable hΨ.aemeasurable).1 hF
  rw [← integral_prod _ hint, ← hmap]
  exact (integral_map hΨ.aemeasurable (hmap ▸ hF.aestronglyMeasurable)).symm

/-- **Counts and marks, for a sequence of marks.** The case `K = ℕ` of
`map_pi_prod_infinitePi_curry_general`. -/
theorem map_pi_prod_infinitePi_curry (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure T)
    [IsProbabilityMeasure ν] :
    ((Measure.pi fun _ : I => μ).prod (infinitePi fun _ : I × ℕ => ν)).map
        (fun z (i : I) => (z.1 i, fun j : ℕ => z.2 (i, j))) =
      Measure.pi fun _ : I => μ.prod (infinitePi fun _ : ℕ => ν) :=
  map_pi_prod_infinitePi_curry_general μ ν

/-- **Iterated integral over counts and marks, for a sequence of marks.** The case `K = ℕ` of
`integral_integral_infinitePi_curry_general`. -/
theorem integral_integral_infinitePi_curry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure T) [IsProbabilityMeasure ν]
    (F : (I → A × (ℕ → T)) → E)
    (hF : Integrable F (Measure.pi fun _ : I => μ.prod (infinitePi fun _ : ℕ => ν))) :
    ∫ n, ∫ τ, F (fun i => (n i, fun j : ℕ => τ (i, j))) ∂infinitePi (fun _ : I × ℕ => ν)
        ∂Measure.pi (fun _ : I => μ) =
      ∫ ω, F ω ∂Measure.pi fun _ : I => μ.prod (infinitePi fun _ : ℕ => ν) :=
  integral_integral_infinitePi_curry_general μ ν F hF

end MeasureTheory.Measure
