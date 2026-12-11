/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.GaussianConcaveTilt

/-!
# Moving a quadratic from the energy to the Gaussian reference measure

`𝒩(0, w) ⊗ ⋯` tilted by `U` is `𝒩(0, w') ⊗ ⋯` tilted by `U - c ∑ x_j²` when
`1 / (2 w') = 1 / (2 w) - c` (`pi_gaussianReal_tilted_eq`, and for an iterated product over sites
and replicas `pi_pi_gaussianReal_tilted_eq`). It lets a semiconcave energy (`U - c ‖x‖²` concave)
be handled by the concave-tilt theorems at the larger variance `w'` (Talagrand's proof of
Lemma 6.7.7, the concavity of (6.186)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MeasureTheory

variable {J : Type*} [Fintype J]

/-- **Moving a quadratic from the energy to the Gaussian reference measure.** For `w, w' ≠ 0` with
`1 / (2 w') = 1 / (2 w) - c`, tilting the product of `𝒩(0, w)` by `U` is the same as tilting the
product of `𝒩(0, w')` by `U - c ∑ x_j²`. -/
theorem pi_gaussianReal_tilted_eq {w w' : ℝ≥0} (hw : w ≠ 0) (hw' : w' ≠ 0) {c : ℝ}
    (hc : 1 / (2 * (w' : ℝ)) = 1 / (2 * (w : ℝ)) - c) (U : (J → ℝ) → ℝ) :
    (Measure.pi fun _ : J => gaussianReal 0 w).tilted U =
      (Measure.pi fun _ : J => gaussianReal 0 w').tilted fun x => U x - c * ∑ j, x j ^ 2 := by
  have hq : ∀ {v : ℝ≥0}, v ≠ 0 → Integrable
      (fun x : J → ℝ => Real.exp (-(∑ j, x j ^ 2) / (2 * v))) (volume : Measure (J → ℝ)) :=
    fun {v} hv => by
      by_contra h
      have h1 := (pi_gaussianReal_zero_eq_volume_tilted (J := J) hv).trans
        (tilted_of_not_integrable h)
      have h2 : (Measure.pi fun _ : J => gaussianReal 0 v) Set.univ = 1 := measure_univ
      rw [h1] at h2
      simp at h2
  rw [pi_gaussianReal_zero_eq_volume_tilted hw, pi_gaussianReal_zero_eq_volume_tilted hw',
    tilted_tilted (hq hw), tilted_tilted (hq hw')]
  congr 1
  funext x
  have hw0 : (w : ℝ) ≠ 0 := by exact_mod_cast hw
  have hw0' : (w' : ℝ) ≠ 0 := by exact_mod_cast hw'
  have : 1 / (2 * (w' : ℝ)) * ∑ j, x j ^ 2 = (1 / (2 * (w : ℝ)) - c) * ∑ j, x j ^ 2 := by rw [hc]
  simp only [Pi.add_apply]
  field_simp at this ⊢
  linarith

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Moving a quadratic from the energy to the Gaussian reference measure, for an iterated
product** over sites and replicas. -/
theorem pi_pi_gaussianReal_tilted_eq {w w' : ℝ≥0} (hw : w ≠ 0) (hw' : w' ≠ 0) {c : ℝ}
    (hc : 1 / (2 * (w' : ℝ)) = 1 / (2 * (w : ℝ)) - c) (U : (ι → κ → ℝ) → ℝ) :
    (Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted U =
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w').tilted
        fun x => U x - c * ∑ i, ∑ l, x i l ^ 2 := by
  set e := MeasurableEquiv.curry ι κ ℝ with he
  have hmap : ∀ (v : ℝ≥0) (V : (ι → κ → ℝ) → ℝ),
      ((Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 v).tilted V).map e.symm =
        (Measure.pi fun _ : ι × κ => gaussianReal 0 v).tilted (V ∘ e) := fun v V => by
    have := map_tilted_measurableEquiv e.symm
      (measurePreserving_curry_symm (fun (_ : ι) (_ : κ) => gaussianReal 0 (v : ℝ≥0))) (e := V)
    simpa using this
  have h := pi_gaussianReal_tilted_eq (J := ι × κ) hw hw' hc (U ∘ e)
  have h2 : ∀ x : ι × κ → ℝ, (U ∘ e) x - c * ∑ j, x j ^ 2 =
      ((fun y : ι → κ → ℝ => U y - c * ∑ i, ∑ l, y i l ^ 2) ∘ e) x := fun x => by
    simp only [Function.comp_apply]
    rw [Fintype.sum_prod_type]
    rfl
  simp only [h2] at h
  rw [← hmap, ← hmap] at h
  have := congrArg (Measure.map e) h
  rwa [Measure.map_map e.measurable e.symm.measurable,
    Measure.map_map e.measurable e.symm.measurable,
    show (⇑e ∘ ⇑e.symm) = id from e.self_comp_symm, Measure.map_id, Measure.map_id] at this

end MeasureTheory
