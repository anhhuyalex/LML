/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainMean
public import Mathlib.MeasureTheory.Group.Measure
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedMeasurable
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SampledConfiguration
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainMartingale
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainSymmetry
import Mathlib.MeasureTheory.Group.Integral

/-!
# Level means of a spin system for the law given the sampled configuration

Let the last function of a recursion of Parisi type be the logarithm of a partition function,
`V n x = log ∫ exp (v σ x) ∂ρ`, where `σ` runs over a group `𝒢` with an invariant probability
measure `ρ`. For Ising spins `𝒢` is the group of all signs, and the spins `σ i` are characters of
the group with values `1` and `-1`. Sample the steps of the chain, and then sample a configuration
from the Gibbs measure at the last position.

We assume the symmetry `v (τ * σ) (R τ x) = v σ x`, where the maps `R τ` of the positions come from
maps `Θ τ i` of the steps that preserve their laws. Given that the sampled configuration is `1`, the
steps have a density proportional to `exp (v 1 (X n) - V n (X n))` for the law of the chain.

## Main results

* `ProbabilityTheory.tiltedChainMean_character_comp`: under the symmetry `τ` the level mean of a
  character `χ` is multiplied by `χ τ`.
* `ProbabilityTheory.integral_tilted_eq_integral_mul_levelMean`: let `H` be a function of the first
  `j` steps that is multiplied by `χ τ` under the symmetry. Given that the sampled configuration is
  `1`, the mean of `H` is the mean of `H` times the level mean of `χ`.
-/

public section

open MeasureTheory Function

namespace ProbabilityTheory

variable {n : ℕ} {T : Fin n → Type*} [∀ i, MeasurableSpace (T i)] {E : Type*} [AddCommMonoid E]
  {A : ∀ i, T i → E} {ν : ∀ i, Measure (T i)} {ζ : ℕ → ℝ} {V : ℕ → E → ℝ}
  {𝒢 : Type*} [Group 𝒢] [MeasurableSpace 𝒢] [MeasurableMul 𝒢] {ρ : Measure 𝒢}
  [ρ.IsMulLeftInvariant] {v : 𝒢 → E → ℝ} {R : 𝒢 → E → E} {Θ : 𝒢 → ∀ i, T i ≃ᵐ T i}
  (hV : ∀ (i : Fin n) x, V i x = logMeanExp (fun z => V (i + 1) (x + A i z)) (ν i) (ζ i))
  (hVn : ∀ x, V n x = Real.log (∫ σ, Real.exp (v σ x) ∂ρ))
  (hΘ : ∀ τ i, MeasurePreserving (Θ τ i) (ν i) (ν i))
  (hR : ∀ τ i x z, R τ (x + A i z) = R τ x + A i (Θ τ i z))
  (hv : ∀ τ σ x, v (τ * σ) (R τ x) = v σ x)

omit [∀ i, MeasurableSpace (T i)] [AddCommMonoid E] in
include hv in
/-- The Gibbs mean of a character is multiplied by its value under a symmetry. -/
theorem integral_character_tilted_comp (χ : 𝒢 →* ℤˣ) (τ : 𝒢) (x : E) :
    ∫ σ, ((χ σ : ℤ) : ℝ) ∂ρ.tilted (v · (R τ x)) =
      (χ τ : ℤ) * ∫ σ, ((χ σ : ℤ) : ℝ) ∂ρ.tilted (v · x) := by
  simp only [integral_tilted, integral_exp_comp_of_mul_symmetry hv]
  rw [← integral_mul_left_eq_self _ τ, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [hv, map_mul, Units.val_mul, Int.cast_mul, smul_eq_mul]
  ring

include hv hVn in
omit [∀ i, MeasurableSpace (T i)] [AddCommMonoid E] in
private theorem last_comp_symmetry (τ : 𝒢) (x : E) : V n (R τ x) = V n x := by
  rw [hVn, hVn, integral_exp_comp_of_mul_symmetry hv]

include hV hVn hΘ hR hv in
/-- **The level mean of a character** `χ` is multiplied by `χ τ` under the symmetry `τ`. -/
theorem tiltedChainMean_character_comp (χ : 𝒢 →* ℤˣ) (τ : 𝒢) {j : ℕ} (hj : j ≤ n) (x : E) :
    tiltedChainMean A ν ζ V (fun x => ∫ σ, ((χ σ : ℤ) : ℝ) ∂ρ.tilted (v · x)) j (R τ x) =
      (χ τ : ℤ) *
        tiltedChainMean A ν ζ V (fun x => ∫ σ, ((χ σ : ℤ) : ℝ) ∂ρ.tilted (v · x)) j x := by
  rw [tiltedChainMean_comp_symmetry (hΘ τ) (hR τ) hV (last_comp_symmetry hVn hv τ) _ hj]
  simp only [integral_character_tilted_comp hv]
  refine (congrFun (eq_tiltedChainMean (g := fun j x => ((χ τ : ℤ) : ℝ) *
    tiltedChainMean A ν ζ V (fun x => ∫ σ, ((χ σ : ℤ) : ℝ) ∂ρ.tilted (v · x)) j x) (by simp)
    (fun i x => ?_) hj) x).symm
  rw [integral_const_mul, ← tiltedChainMean_apply]

variable [IsProbabilityMeasure ρ] [∀ i, IsProbabilityMeasure (ν i)] [MeasurableSpace E]
  [MeasurableAdd₂ E] (hvm : Measurable (uncurry v))
  (hvi : ∀ x, Integrable (fun σ => Real.exp (v σ x)) ρ) {χ : 𝒢 →* ℤˣ}
  (hχ : Measurable fun σ => ((χ σ : ℤ) : ℝ))

omit [Group 𝒢] [MeasurableMul 𝒢] [ρ.IsMulLeftInvariant] [IsProbabilityMeasure ρ]
  [AddCommMonoid E] [MeasurableAdd₂ E] in
include hvm in
/-- The Gibbs mean of a function of the configuration is a measurable function of the position. -/
theorem measurable_integral_tilted_uncurry {f : 𝒢 → ℝ} (hf : Measurable f) :
    Measurable fun x => ∫ σ, f σ ∂ρ.tilted (v · x) :=
  (stronglyMeasurable_integral_tilted_dep (e := fun x σ => v σ x) (hvm.comp measurable_swap)
    (Y := fun _ σ => f σ) (hf.comp measurable_snd).stronglyMeasurable).measurable

omit [MeasurableMul 𝒢] [ρ.IsMulLeftInvariant] [AddCommMonoid E] [MeasurableSpace E]
  [MeasurableAdd₂ E] in
include hvi in
/-- The Gibbs mean of a character is at most `1` in absolute value. -/
theorem abs_integral_character_tilted_le (χ : 𝒢 →* ℤˣ) (x : E) :
    |∫ σ, ((χ σ : ℤ) : ℝ) ∂ρ.tilted (v · x)| ≤ 1 :=
  norm_integral_tilted_le_of_ae_norm_le (Y := fun σ => ((χ σ : ℤ) : ℝ)) (hvi x)
    (ae_of_all _ fun _ => (abs_unit_intCast _).le)

variable (hA : ∀ i, Measurable (A i)) (hVm : ∀ j ≤ n, Measurable (V j))
  (hi : ∀ (i : Fin n) x, Integrable (fun z => Real.exp (ζ i * V (i + 1) (x + A i z))) (ν i))
  (hR0 : ∀ τ, R τ 0 = 0)

/-- The law of the chain. -/
local notation "𝐏" => Measure.tilted (Measure.pi ν) (tiltedChainLogDensity A ζ V n)

/-- The law of the chain given that the sampled configuration is `1`. -/
local notation "𝐆" => Measure.tilted (Measure.tilted (Measure.pi ν) (tiltedChainLogDensity A ζ V n))
  fun y => v 1 (tiltedChainPosition A n y) - V n (tiltedChainPosition A n y)

include hV hVn hΘ hR hv hvm hvi hA hVm hi hR0

/-- A bounded function of the steps that is invariant under the symmetries has the same mean for the
law of the chain and for the law given that the sampled configuration is `1`. -/
theorem integral_tilted_tiltedChain_eq_of_symmetry {f : (∀ i, T i) → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ y, |f y| ≤ C) (hfΘ : ∀ τ y, f (fun i => Θ τ i (y i)) = f y) :
    ∫ y, f y ∂𝐆 = ∫ y, f y ∂𝐏 := by
  have := isProbabilityMeasure_tilted_tiltedChainLogDensity hA hVm hi hV le_rfl
  have h := integral_eq_integral_tilted_of_mul_symmetry (P := 𝐏) (ρ := ρ)
    (e := fun σ y => v σ (tiltedChainPosition A n y)) (Θ := fun τ y i => Θ τ i (y i))
    (fun τ σ y => by rw [tiltedChainPosition_comp_symmetry (hR0 τ) (hR τ) le_rfl, hv])
    (hvm.comp (measurable_fst.prodMk ((measurable_tiltedChainPosition hA n).comp measurable_snd)))
    (fun y => hvi _) (fun τ => measurePreserving_tilted_tiltedChainLogDensity (hΘ τ) (hR τ) hV
      (last_comp_symmetry hVn hv τ) (hR0 τ)) hf.stronglyMeasurable hC hfΘ
  simpa only [hVn] using h.symm

/-- The law of the chain given that the sampled configuration is `1` is a probability measure. -/
theorem isProbabilityMeasure_tilted_tiltedChain_of_symmetry : IsProbabilityMeasure 𝐆 := by
  have := isProbabilityMeasure_tilted_tiltedChainLogDensity hA hVm hi hV le_rfl
  have h := integral_tilted_tiltedChain_eq_of_symmetry hV hVn hΘ hR hv hvm hvi hA hVm hi hR0
    (f := fun _ => 1) measurable_const (C := 1) (fun _ => abs_one.le) fun _ _ => rfl
  simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at h
  exact ⟨by simpa [measureReal_def, ENNReal.toReal_eq_one_iff] using h⟩

/-- **Level means given the sampled configuration.** Let `H` be a bounded function of the first `j`
steps that is multiplied by `χ τ` under the symmetry `τ`, for a character `χ`. Given that the
sampled configuration is `1`, the mean of `H` is the mean of `H` times the level mean of `χ`. -/
theorem integral_tilted_eq_integral_mul_levelMean (hχ : Measurable fun σ => ((χ σ : ℤ) : ℝ))
    {j : ℕ} (hj : j ≤ n) {H : (∀ i, T i) → ℝ} (hH : Measurable H) {C : ℝ} (hC : ∀ y, |H y| ≤ C)
    (hHj : DependsOn H {k | k.val < j})
    (hHΘ : ∀ τ y, H (fun i => Θ τ i (y i)) = (χ τ : ℤ) * H y) :
    ∫ y, H y ∂𝐆 = ∫ y, H y * tiltedChainMean A ν ζ V
      (fun x => ∫ σ, ((χ σ : ℤ) : ℝ) ∂ρ.tilted (v · x)) j (tiltedChainPosition A j y) ∂𝐆 := by
  have := isProbabilityMeasure_tilted_tiltedChainLogDensity hA hVm hi hV le_rfl
  have hm := measurable_integral_tilted_uncurry (ρ := ρ) hvm hχ
  have hb := abs_integral_character_tilted_le hvi χ
  have hx (τ : 𝒢) {k : ℕ} (hk : k ≤ n) := tiltedChainPosition_comp_symmetry (hR0 τ) (hR τ) hk
  have h := integral_tilted_eq_integral_mul_integral_character (P := 𝐏) (ρ := ρ)
    (e := fun σ y => v σ (tiltedChainPosition A n y)) (Θ := fun τ y i => Θ τ i (y i))
    (fun τ σ y => by rw [hx τ le_rfl, hv])
    (hvm.comp (measurable_fst.prodMk ((measurable_tiltedChainPosition hA n).comp measurable_snd)))
    (fun y => hvi _) (fun τ => measurePreserving_tilted_tiltedChainLogDensity (hΘ τ) (hR τ) hV
      (last_comp_symmetry hVn hv τ) (hR0 τ)) hχ hH hC hHΘ
  simp only [← hVn] at h
  rw [h, integral_mul_comp_tiltedChainPosition_eq_tiltedChainMean hA hVm hi hV hm hb hj hH hC hHj]
  have hm' : Measurable fun y => H y * tiltedChainMean A ν ζ V
      (fun x => ∫ σ, ((χ σ : ℤ) : ℝ) ∂ρ.tilted (v · x)) j (tiltedChainPosition A j y) :=
    hH.mul ((measurable_tiltedChainMean hA hVm hm hj).comp (measurable_tiltedChainPosition hA j))
  refine (integral_tilted_tiltedChain_eq_of_symmetry hV hVn hΘ hR hv hvm hvi hA hVm hi hR0 hm'
    (C := C * 1) (fun y => ?_) fun τ y => ?_).symm
  · refine (abs_mul _ _).trans_le ?_
    exact mul_le_mul (hC y) (abs_tiltedChainMean_le hi hb hj _) (abs_nonneg _)
      ((abs_nonneg _).trans (hC y))
  · rw [hHΘ, hx τ hj, tiltedChainMean_character_comp hV hVn hΘ hR hv χ τ hj]
    rcases Int.units_eq_one_or (χ τ) with h | h <;> simp [h]

end ProbabilityTheory
