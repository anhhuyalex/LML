/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Resampling one coordinate of a product measure

Replacing the `j`-th coordinate of a `Measure.pi μ`-distributed vector by an independent
`μ j`-distributed value does not change the law (`measurePreserving_update_pi`).  Consequently an
integral against `Measure.pi μ` is an iterated integral that first integrates the `j`-th
coordinate (`integral_pi_eq_integral_update`), which is the Fubini step behind coordinatewise
integration by parts for Gaussian vectors (`ForMathlib/Probability/Moments/GaussianStein.lean`).
`norm_integral_pi_sub_le_of_update` (real case `abs_integral_pi_sub_le_of_update`) does the same
for an identity that holds up to an error in one coordinate.
-/

@[expose] public section

open MeasureTheory Function

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (j : ι) [IsProbabilityMeasure (μ j)]

/-- Replacing the `j`-th coordinate of a `Measure.pi μ`-distributed vector by an independent
`μ j`-distributed value preserves the product measure.  Only the resampled factor `μ j` has to be
a probability measure; the other factors are merely σ-finite.  This is the hypothesis form of
TauCeti's `measurePreserving_update_prod_pi`; the proof below is LML's direct `Measure.pi_eq`
computation (the discarded old coordinate contributes the total mass `μ j univ = 1`).

Hypotheses weakened following TauCeti (`TauCeti/MeasureTheory/Constructions/Pi.lean`,
`measurePreserving_update_prod_pi`, commit 5bbd0c67). -/
theorem measurePreserving_update_pi :
    MeasurePreserving (fun p : (∀ i, X i) × X j => update p.1 j p.2)
      ((Measure.pi μ).prod (μ j)) (Measure.pi μ) := by
  have hm : Measurable (fun p : (∀ i, X i) × X j => update p.1 j p.2) := measurable_update'
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (∀ i, X i) × X j => update p.1 j p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (update s j Set.univ)) ×ˢ s j := by
    ext ⟨x, t⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h j⟩
      by_cases hij : i = j
      · subst hij; simp
      · simpa [hij] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hij : i = j
      · subst hij; simpa using h2
      · simpa [hij] using h1 i
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => μ i (s i)) (Finset.mem_univ j)]
  rw [Finset.prod_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)]]
  simp [mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- The integrand `f (update x j t)` is integrable against `(Measure.pi μ).prod (μ j)`. -/
theorem integrable_update_pi {f : (∀ i, X i) → E} (hf : Integrable f (Measure.pi μ)) :
    Integrable (fun p : (∀ i, X i) × X j => f (update p.1 j p.2))
      ((Measure.pi μ).prod (μ j)) :=
  (measurePreserving_update_pi μ j).integrable_comp_of_integrable hf

/-- An integral against `Measure.pi μ` can be computed by first integrating out the `j`-th
coordinate: `∫ f ∂π = ∫ x, ∫ t, f (update x j t) ∂μ j ∂π`. -/
theorem integral_pi_eq_integral_update {f : (∀ i, X i) → E}
    (hf : Integrable f (Measure.pi μ)) :
    ∫ x, f x ∂Measure.pi μ = ∫ x, ∫ t, f (update x j t) ∂μ j ∂Measure.pi μ := by
  rw [← integral_prod _ (integrable_update_pi μ j hf)]
  have hmp := measurePreserving_update_pi μ j
  have h := integral_map (f := f) hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hmp.map_eq] at h
  exact h

/-- **Coordinatewise comparison of two integrals against a product measure.** If, for every
`x`, integrating out the `j`-th coordinate of `f` and of `g` (valued in any real normed space)
gives values within `C x` of each other in norm, then `‖∫ f - ∫ g‖ ≤ ∫ C`. -/
theorem norm_integral_pi_sub_le_of_update {f g : (∀ i, X i) → E} {C : (∀ i, X i) → ℝ}
    (hf : Integrable f (Measure.pi μ)) (hg : Integrable g (Measure.pi μ))
    (hC : Integrable C (Measure.pi μ))
    (h : ∀ x, ‖∫ t, f (update x j t) ∂μ j - ∫ t, g (update x j t) ∂μ j‖ ≤ C x) :
    ‖∫ x, f x ∂Measure.pi μ - ∫ x, g x ∂Measure.pi μ‖ ≤ ∫ x, C x ∂Measure.pi μ := by
  rw [integral_pi_eq_integral_update μ j hf, integral_pi_eq_integral_update μ j hg,
    ← integral_sub (integrable_update_pi μ j hf).integral_prod_left
      (integrable_update_pi μ j hg).integral_prod_left]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) hC (ae_of_all _ h))

/-- **Coordinatewise comparison of two integrals against a product measure.** If, for every
`x`, integrating out the `j`-th coordinate of `f` and of `g` gives values within `C x` of each
other, then `|∫ f - ∫ g| ≤ ∫ C`. This turns a one-coordinate identity up to an error (such as
approximate integration by parts in one sign) into the same identity under the product law.
The real case of `norm_integral_pi_sub_le_of_update`. -/
theorem abs_integral_pi_sub_le_of_update {f g C : (∀ i, X i) → ℝ}
    (hf : Integrable f (Measure.pi μ)) (hg : Integrable g (Measure.pi μ))
    (hC : Integrable C (Measure.pi μ))
    (h : ∀ x, |∫ t, f (update x j t) ∂μ j - ∫ t, g (update x j t) ∂μ j| ≤ C x) :
    |∫ x, f x ∂Measure.pi μ - ∫ x, g x ∂Measure.pi μ| ≤ ∫ x, C x ∂Measure.pi μ :=
  norm_integral_pi_sub_le_of_update μ j hf hg hC h

omit [DecidableEq ι] in
/-- If one coordinate function `f j` (valued in `ℝ` or `ℂ`) has integral zero against a probability
factor `μ j` of a product of σ-finite measures, the integral of the product `∏ i, f i (x i)`
against the product measure is zero. -/
theorem integral_pi_prod_eq_zero_of_coord_zero {𝕜 : Type*} [RCLike 𝕜] (f : ∀ i, X i → 𝕜)
    (hf : Integrable (fun x : ∀ i, X i => ∏ i, f i (x i)) (Measure.pi μ))
    (j : ι) [IsProbabilityMeasure (μ j)] (hj : ∫ t, f j t ∂(μ j) = 0) :
    ∫ x, (∏ i, f i (x i)) ∂(Measure.pi μ) = 0 := by
  classical
  rw [integral_pi_eq_integral_update μ j hf]
  have h_inner : ∀ x : ∀ i, X i,
      (∫ t, (∏ i, f i (Function.update x j t i)) ∂(μ j)) = 0 := fun x => by
    have h_prod : ∀ t, (∏ i, f i (Function.update x j t i)) =
        f j t * ∏ i ∈ Finset.univ.erase j, f i (x i) := fun t => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    simp_rw [h_prod, integral_mul_const, hj, zero_mul]
  simp [h_inner]

end MeasureTheory
