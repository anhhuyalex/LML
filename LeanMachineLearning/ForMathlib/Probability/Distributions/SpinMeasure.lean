/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PiCountable
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
public import LeanMachineLearning.ForMathlib.Probability.UniformOn
public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiCompInjective

/-!
# The Ising spin law with a prescribed mean

Laws on `{-1, 1}` (`ℤˣ`) are determined by their mean: the law with mean `x ∈ [-1, 1]` gives the
spin `s` the weight `(1 + x s) / 2`. In Talagrand's Chapter 6 the cavity means `⟨σ_i⟩` and the
i.i.d. variables `X_i` are numbers in `[-1, 1]`, and `⟨·⟩_x` is the average over the product of
these laws.

## Main declarations

* `spinLaw[x]` (scoped notation in `MeasureTheory`): the law on `ℤˣ` with mean `x`, written
  `(1 + x) / 2 • δ₁ + (1 - x) / 2 • δ₋₁` with coefficients in `ℝ≥0∞`.
* `MeasureTheory.eq_spinLaw_integral`: every probability measure on `ℤˣ` is `spinLaw[·]` of its
  mean.
* `MeasureTheory.integral_pi_spinLaw`: the product measure integrates a function as the weighted
  sum `∑_σ ∏_i (1 + x_i σ_i) / 2 * f σ`, the form of `HypercubeExpRatio`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

/-- The **Ising spin law with mean `x`**: weight `(1 + x) / 2` on `1` and `(1 - x) / 2` on `-1`
(a probability measure exactly when `|x| ≤ 1`). Scoped notation, active after
`open scoped MeasureTheory` or `open MeasureTheory`. -/
scoped notation "spinLaw[" x "]" =>
  (ENNReal.ofReal ((1 + x) / 2) • Measure.dirac (1 : ℤˣ) +
    ENNReal.ofReal ((1 - x) / 2) • Measure.dirac (-1 : ℤˣ))

/-- The weight of a spin is `(1 + x s) / 2`. -/
theorem spinLaw_singleton (s : ℤˣ) (x : ℝ) :
    spinLaw[x] {s} = ENNReal.ofReal ((1 + x * ((s : ℤ) : ℝ)) / 2) := by
  have hd : ∀ a b : ℤˣ, a ≠ b → Measure.dirac a {b} = 0 := fun a b h => by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem]
    simpa using h
  have h1 : (1 : ℤˣ) ≠ -1 := by decide
  have h2 : (-1 : ℤˣ) ≠ 1 := by decide
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp [hd _ _ h2]
  · simp [hd _ _ h1]
    ring_nf

/-- For `|x| ≤ 1` the spin law is a probability measure. -/
theorem isProbabilityMeasure_spinLaw {x : ℝ} (hx : |x| ≤ 1) :
    IsProbabilityMeasure (spinLaw[x]) := by
  have h := abs_le.1 hx
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
  convert ENNReal.ofReal_one using 2
  ring

/-- The real weight of a spin. -/
theorem measureReal_spinLaw_singleton {x : ℝ} (hx : |x| ≤ 1) (s : ℤˣ) :
    (spinLaw[x]).real {s} = (1 + x * ((s : ℤ) : ℝ)) / 2 := by
  have h := abs_le.1 hx
  rw [Measure.real, spinLaw_singleton, ENNReal.toReal_ofReal]
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp <;> linarith

/-- The mean of a function against the spin law. -/
theorem integral_spinLaw {x : ℝ} (hx : |x| ≤ 1) (f : ℤˣ → ℝ) :
    ∫ s, f s ∂spinLaw[x] = (1 + x) / 2 * f 1 + (1 - x) / 2 * f (-1) := by
  have := isProbabilityMeasure_spinLaw hx
  rw [integral_fintype Integrable.of_finite, sum_units_int]
  simp only [measureReal_spinLaw_singleton hx, smul_eq_mul, Units.val_one, Units.val_neg,
    Int.cast_one, Int.cast_neg, mul_one, mul_neg]
  ring

/-- **A probability measure on the signs is the spin law with its own mean.** -/
theorem eq_spinLaw_integral (m : Measure ℤˣ) [IsProbabilityMeasure m] :
    m = spinLaw[∫ s, ((s : ℤ) : ℝ) ∂m] := by
  have hsum : m.real {1} + m.real {-1} = 1 := by
    rw [← sum_units_int fun s => m.real {s}, sum_measureReal_singleton, Finset.coe_univ,
      probReal_univ]
  have hmean : ∫ s, ((s : ℤ) : ℝ) ∂m = m.real {1} - m.real {-1} := by
    rw [integral_fintype Integrable.of_finite, sum_units_int]
    simp only [smul_eq_mul, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, mul_one,
      mul_neg]
    ring
  have h0 : ∀ s, 0 ≤ m.real {s} := fun s => measureReal_nonneg
  have hx : |m.real {1} - m.real {-1}| ≤ 1 := abs_le.2 ⟨by linarith [h0 1, h0 (-1)],
    by linarith [h0 1, h0 (-1)]⟩
  rw [hmean, Measure.ext_iff_singleton]
  intro s
  rw [spinLaw_singleton, ← ENNReal.ofReal_toReal (measure_ne_top m {s})]
  congr 1
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, mul_one, mul_neg,
      Measure.real] <;>
    simp only [Measure.real] at hsum <;> linarith

/-- **Integration against a product of spin laws** is the average with weights
`∏_i (1 + x_i σ_i) / 2`. -/
theorem integral_pi_spinLaw {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℝ}
    (hx : ∀ i, |x i| ≤ 1) (f : (ι → ℤˣ) → ℝ) :
    ∫ σ, f σ ∂Measure.pi (fun i => spinLaw[x i]) =
      ∑ σ, (∏ i, (1 + x i * ((σ i : ℤ) : ℝ)) / 2) * f σ := by
  have := fun i => isProbabilityMeasure_spinLaw (hx i)
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_eq_mul, Measure.real_pi_singleton]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  exact measureReal_spinLaw_singleton (hx i) (σ i)

/-- **Marginalizing a spin average along an injection.** A function of the spins `σ ∘ β` on the
sites `β c`, `c : C`, `β` injective, is averaged with the weights of these sites only: the
weights of the other sites sum to one. -/
theorem sum_prod_one_add_mul_div_two_comp_injective {ι C : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype C] [DecidableEq C] {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) {β : C → ι}
    (hβ : Function.Injective β) (H : (C → ℤˣ) → ℝ) :
    ∑ σ : ι → ℤˣ, (∏ i, (1 + x i * ((σ i : ℤ) : ℝ)) / 2) * H (fun c => σ (β c)) =
      ∑ σ : C → ℤˣ, (∏ c, (1 + x (β c) * ((σ c : ℤ) : ℝ)) / 2) * H σ := by
  have := fun i => isProbabilityMeasure_spinLaw (hx i)
  rw [← integral_pi_spinLaw hx (fun σ => H fun c => σ (β c)),
    ← integral_pi_spinLaw (fun c => hx (β c)) H]
  have hm : Measurable fun (σ : ι → ℤˣ) (c : C) => σ (β c) := by fun_prop
  rw [← integral_map hm.aemeasurable (measurable_of_finite H).aestronglyMeasurable,
    Measure.map_pi_comp_injective (fun i => spinLaw[x i]) hβ]

end MeasureTheory
