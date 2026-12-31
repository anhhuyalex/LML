/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A sampled configuration and the symmetry of the disorder

Let `P` be the law of the disorder `y`, let `𝒢` be a group of configurations with an invariant
probability measure `ρ`, and let `e σ y` be an energy. Sample `y` from `P`, and then sample a
configuration `σ` from the Gibbs measure with density proportional to `exp (e σ y)`. Assume that the
group acts on the disorder by maps `Θ τ` that preserve `P`, with `e (τ * σ) (Θ τ y) = e σ y`. For
Ising spins and a symmetric disorder this is the gauge symmetry, `τ` being a change of the signs.

Then the mean of an invariant function `H y σ` is the mean of `H y 1` for the law of the disorder
given that the sampled configuration is `1`. This law has the density `exp (e 1 y) / Z y` with
respect to `P`, where `Z y` is the partition function.

## Main results

* `MeasureTheory.integral_exp_comp_of_mul_symmetry`: the partition function is invariant.
* `MeasureTheory.integral_integral_tilted_eq_of_mul_symmetry`: the mean of an invariant function of
  the disorder and the sampled configuration.
* `MeasureTheory.integral_eq_integral_tilted_of_mul_symmetry`: the case of a function of the
  disorder.
* `MeasureTheory.integral_tilted_eq_integral_mul_integral_character`: an identity of Nishimori type
  for functions that change by a character of the group.
-/

public section

open Function

namespace MeasureTheory

variable {Y 𝒢 : Type*} [MeasurableSpace Y] [Group 𝒢] [MeasurableSpace 𝒢] [MeasurableMul 𝒢]
  {P : Measure Y} {ρ : Measure 𝒢} [ρ.IsMulLeftInvariant] {e : 𝒢 → Y → ℝ} {Θ : 𝒢 → Y → Y}
  (heΘ : ∀ τ σ y, e (τ * σ) (Θ τ y) = e σ y)

omit [MeasurableSpace Y] in
include heΘ in
/-- **The partition function is invariant** under the action of the group on the disorder. -/
theorem integral_exp_comp_of_mul_symmetry (τ : 𝒢) (y : Y) :
    ∫ σ, Real.exp (e σ (Θ τ y)) ∂ρ = ∫ σ, Real.exp (e σ y) ∂ρ := by
  rw [← integral_mul_left_eq_self _ τ]
  simp only [heΘ]

variable [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] (he : Measurable (uncurry e))
  (hi : ∀ y, Integrable (fun σ => Real.exp (e σ y)) ρ) (hΘ : ∀ τ, MeasurePreserving (Θ τ) P P)

omit [Group 𝒢] [MeasurableMul 𝒢] [ρ.IsMulLeftInvariant] in
include he hi in
/-- The Gibbs weights are integrable for the product of the two laws. -/
private theorem integrable_gibbsWeight : Integrable (fun p : 𝒢 × Y =>
    Real.exp (e p.1 p.2) / ∫ σ, Real.exp (e σ p.2) ∂ρ) (ρ.prod P) := by
  have hZ : Measurable fun y => ∫ σ, Real.exp (e σ y) ∂ρ :=
    (he.exp.stronglyMeasurable.integral_prod_left').measurable
  have hm : Measurable fun p : 𝒢 × Y => Real.exp (e p.1 p.2) / ∫ σ, Real.exp (e σ p.2) ∂ρ :=
    he.exp.div (hZ.comp measurable_snd)
  refine (integrable_prod_iff' hm.aestronglyMeasurable).2
    ⟨.of_forall fun y => (hi y).div_const (∫ σ, Real.exp (e σ y) ∂ρ),
    (integrable_const (1 : ℝ)).congr (.of_forall fun y => ?_)⟩
  have h : 0 < ∫ σ, Real.exp (e σ y) ∂ρ := integral_exp_pos (hi y)
  simp only [norm_div, Real.norm_eq_abs, Real.abs_exp, integral_div, abs_of_pos h]
  exact (div_self h.ne').symm

include heΘ he hi hΘ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem integral_integral_tilted_eq_integral_smul {H : Y → 𝒢 → F}
    (hH : StronglyMeasurable (uncurry H)) {C : ℝ} (hC : ∀ y σ, ‖H y σ‖ ≤ C)
    (hHΘ : ∀ τ y, H (Θ τ y) τ = H y 1) :
    ∫ y, ∫ σ, H y σ ∂ρ.tilted (e · y) ∂P =
      ∫ y, (Real.exp (e 1 y) / ∫ σ, Real.exp (e σ y) ∂ρ) • H y 1 ∂P := by
  by_cases hF : CompleteSpace F
  swap
  · simp only [integral_of_not_completeSpace hF]
  have hZ : Measurable fun y => ∫ σ, Real.exp (e σ y) ∂ρ :=
    (he.exp.stronglyMeasurable.integral_prod_left').measurable
  have hw (σ : 𝒢) : Measurable fun y => Real.exp (e σ y) / ∫ σ, Real.exp (e σ y) ∂ρ :=
    (he.comp measurable_prodMk_left).exp.div hZ
  have hint : Integrable (fun p : 𝒢 × Y =>
      (Real.exp (e p.1 p.2) / ∫ σ, Real.exp (e σ p.2) ∂ρ) • H p.2 p.1) (ρ.prod P) :=
    (integrable_gibbsWeight he hi).smul_bdd C
      (hH.comp_measurable measurable_swap).aestronglyMeasurable (ae_of_all _ fun p => hC _ _)
  have key (τ : 𝒢) : ∫ y, (Real.exp (e τ y) / ∫ σ, Real.exp (e σ y) ∂ρ) • H y τ ∂P =
      ∫ y, (Real.exp (e 1 y) / ∫ σ, Real.exp (e σ y) ∂ρ) • H y 1 ∂P := by
    have hm : StronglyMeasurable fun y =>
        (Real.exp (e τ y) / ∫ σ, Real.exp (e σ y) ∂ρ) • H y τ :=
      (hw τ).stronglyMeasurable.smul (hH.comp_measurable measurable_prodMk_right)
    rw [← (hΘ τ).integral_comp_of_aestronglyMeasurable hm.aestronglyMeasurable]
    simp only [integral_exp_comp_of_mul_symmetry heΘ, hHΘ]
    simp only [show ∀ y, e τ (Θ τ y) = e 1 y from fun y => by simpa using heΘ τ 1 y]
  simp only [integral_tilted]
  rw [← integral_prod_symm _ hint, integral_prod _ hint]
  rw [integral_congr_ae (ae_of_all _ key)]
  simp

/-- **A sampled configuration and the symmetry of the disorder.** Let the group `𝒢` act on the
disorder by maps `Θ τ` that preserve its law `P`, with `e (τ * σ) (Θ τ y) = e σ y`. Let `H` be a
bounded function of the disorder and of a configuration with `H (Θ τ y) τ = H y 1`. If `σ` is
sampled from the Gibbs measure with energy `e · y`, then the mean of `H y σ` is the mean of `H y 1`
for the law of the disorder given `σ = 1`. -/
theorem integral_integral_tilted_eq_of_mul_symmetry {H : Y → 𝒢 → F}
    (hH : StronglyMeasurable (uncurry H)) {C : ℝ} (hC : ∀ y σ, ‖H y σ‖ ≤ C)
    (hHΘ : ∀ τ y, H (Θ τ y) τ = H y 1) :
    ∫ y, ∫ σ, H y σ ∂ρ.tilted (e · y) ∂P =
      ∫ y, H y 1 ∂P.tilted fun y => e 1 y - Real.log (∫ σ, Real.exp (e σ y) ∂ρ) := by
  have hZ (y : Y) : Real.exp (e 1 y - Real.log (∫ σ, Real.exp (e σ y) ∂ρ)) =
      Real.exp (e 1 y) / ∫ σ, Real.exp (e σ y) ∂ρ := by
    rw [Real.exp_sub, Real.exp_log (integral_exp_pos (hi y))]
  have h1 := integral_integral_tilted_eq_integral_smul heΘ he hi hΘ (H := fun _ _ => (1 : ℝ))
    stronglyMeasurable_const (fun _ _ => norm_one.le) fun _ _ => rfl
  have hP (y : Y) := isProbabilityMeasure_tilted (hi y)
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
  rw [integral_integral_tilted_eq_integral_smul heΘ he hi hΘ hH hC hHΘ, integral_tilted]
  simp only [hZ, ← h1, div_one]

/-- For a bounded function `f` of the disorder that is invariant under the group, the mean is the
same for the law of the disorder and for its law given that the sampled configuration is `1`. -/
theorem integral_eq_integral_tilted_of_mul_symmetry {f : Y → F} (hf : StronglyMeasurable f) {C : ℝ}
    (hC : ∀ y, ‖f y‖ ≤ C) (hfΘ : ∀ τ y, f (Θ τ y) = f y) : ∫ y, f y ∂P =
      ∫ y, f y ∂P.tilted fun y => e 1 y - Real.log (∫ σ, Real.exp (e σ y) ∂ρ) := by
  have hP (y : Y) := isProbabilityMeasure_tilted (hi y)
  by_cases hF : CompleteSpace F
  swap
  · simp only [integral_of_not_completeSpace hF]
  simpa using integral_integral_tilted_eq_of_mul_symmetry heΘ he hi hΘ (H := fun y _ => f y)
    (hf.comp_measurable measurable_fst) (fun y _ => hC y) hfΘ

/-- **Identities for characters.** Let `χ` be a character of the group with values `1` and `-1`, and
let `H` be a bounded function of the disorder with `H (Θ τ y) = χ τ * H y`. Given that the sampled
configuration is `1`, the mean of `H` is the mean of `H` times the Gibbs mean of `χ` for the law
`P` of the disorder. For Ising spins and `χ σ = σ i` this is an identity of Nishimori type. -/
theorem integral_tilted_eq_integral_mul_integral_character {χ : 𝒢 →* ℤˣ}
    (hχ : Measurable fun σ => ((χ σ : ℤ) : ℝ)) {H : Y → ℝ} (hH : Measurable H) {C : ℝ}
    (hC : ∀ y, |H y| ≤ C) (hHΘ : ∀ τ y, H (Θ τ y) = (χ τ : ℤ) * H y) :
    ∫ y, H y ∂P.tilted (fun y => e 1 y - Real.log (∫ σ, Real.exp (e σ y) ∂ρ)) =
      ∫ y, H y * ∫ σ, ((χ σ : ℤ) : ℝ) ∂ρ.tilted (e · y) ∂P := by
  have h := integral_integral_tilted_eq_of_mul_symmetry heΘ he hi hΘ
    (H := fun y σ => H y * ((χ σ : ℤ) : ℝ))
    ((hH.comp measurable_fst).mul (hχ.comp measurable_snd)).stronglyMeasurable (C := C)
    (fun y σ => by
      rw [Real.norm_eq_abs, abs_mul, abs_unit_intCast, mul_one]
      exact hC y)
    fun τ y => by
      rcases Int.units_eq_one_or (χ τ) with h | h <;> simp [hHΘ, h]
  simpa only [integral_const_mul, map_one, Units.val_one, Int.cast_one, mul_one] using h.symm

end MeasureTheory
