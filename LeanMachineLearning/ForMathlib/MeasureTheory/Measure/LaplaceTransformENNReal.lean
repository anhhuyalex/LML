/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate

/-!
# The Laplace transform of a measure on `[0, ∞]`

For `x ∈ [0, ∞]` the number `exp(-x) ∈ [0, 1]`, with `exp(-∞) = 0`, is written
`EReal.exp (-(x : EReal))`. The map `x ↦ exp(-x)` is continuous and turns sums into products. Tau
Ceti writes the same number as `ENNReal.expNeg x` (`ENNReal.coe_expNeg`), and proves that a finite
measure on `[0, ∞] ^ κ`, with `κ` finite, is determined by the integrals of `∏ exp(-xᵢ) ^ nᵢ`,
`n ∈ ℕ ^ κ`: `TauCeti.Measure.ext_of_forall_lintegral_prod_exp_neg_pow_eq`.

## Main results

* `EReal.exp_neg_coe_add`, `EReal.exp_neg_coe_sum`: `exp(-(x + y)) = exp(-x) exp(-y)` on `[0, ∞]`.
* `MeasureTheory.tendsto_lintegral_exp_neg_sum`: `E exp(-∑ X_i)` for a countable family is the limit
  for the finite partial sums.
* `MeasureTheory.Measure.ext_of_lintegral_exp_neg_nat_mul`: two finite measures on `[0, ∞]` with the
  same integrals `∫ exp(-n x)`, `n ∈ ℕ`, are equal.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace EReal

/-- The map `x ↦ exp(-x)` is continuous on `[0, ∞]`. -/
theorem continuous_exp_neg_coe : Continuous fun x : ℝ≥0∞ => exp (-(x : EReal)) :=
  ENNReal.continuous_exp.comp (continuous_neg.comp continuous_coe_ennreal_ereal)

/-- If `f` is measurable with values in `[0, ∞]`, then so is `exp(-f)`. -/
theorem measurable_exp_neg_coe_comp {α : Type*} [MeasurableSpace α] {f : α → ℝ≥0∞}
    (hf : Measurable f) : Measurable fun a => exp (-(f a : EReal)) :=
  continuous_exp_neg_coe.measurable.comp hf

/-- `exp(-x) ≤ 1` for `x ∈ [0, ∞]`. -/
theorem exp_neg_coe_le_one (x : ℝ≥0∞) : exp (-(x : EReal)) ≤ 1 := by
  simpa using coe_ennreal_nonneg x

/-- `exp(-(x + y)) = exp(-x) exp(-y)` for `x, y ∈ [0, ∞]`. -/
theorem exp_neg_coe_add (x y : ℝ≥0∞) :
    exp (-((x + y : ℝ≥0∞) : EReal)) = exp (-(x : EReal)) * exp (-(y : EReal)) := by
  rw [coe_ennreal_add, neg_add (.inl (coe_ennreal_ne_bot x)) (.inr (coe_ennreal_ne_bot y)),
    sub_eq_add_neg, exp_add]

/-- `exp(-∑ x_i) = ∏ exp(-x_i)` for finite families in `[0, ∞]`. -/
theorem exp_neg_coe_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ≥0∞) :
    exp (-((∑ i ∈ s, x i : ℝ≥0∞) : EReal)) = ∏ i ∈ s, exp (-(x i : EReal)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, exp_neg_coe_add, ih]

/-- `exp(-n x) = exp(-x)^n` for `x ∈ [0, ∞]` and `n ∈ ℕ`. -/
theorem exp_neg_coe_nat_mul (n : ℕ) (x : ℝ≥0∞) :
    exp (-((n * x : ℝ≥0∞) : EReal)) = exp (-(x : EReal)) ^ n := by
  simpa using exp_neg_coe_sum (Finset.range n) fun _ => x

/-- The exponential of a nonpositive real number, in the extended and in the real sense. -/
theorem exp_neg_coe_ofReal {x : ℝ} (hx : 0 ≤ x) :
    exp (-((ENNReal.ofReal x : ℝ≥0∞) : EReal)) = ENNReal.ofReal (Real.exp (-x)) := by
  rw [coe_ennreal_ofReal, max_eq_left hx, ← coe_neg, exp_coe]

/-- The map `x ↦ exp(-x)` is injective on `[0, ∞]`. -/
theorem exp_neg_coe_injective : Function.Injective fun x : ℝ≥0∞ => exp (-(x : EReal)) :=
  fun _ _ h => coe_ennreal_injective (neg_injective (exp_strictMono.injective h))

end EReal

namespace MeasureTheory

/-- The expectation of `exp(-∑ X_i)` for a countable family is the limit of the expectations for the
finite partial sums. -/
theorem tendsto_lintegral_exp_neg_sum {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ι → Ω → ℝ≥0∞} (hX : ∀ i, AEMeasurable (X i) P) :
    Tendsto (fun s : Finset ι => ∫⁻ ω, EReal.exp (-((∑ i ∈ s, X i ω : ℝ≥0∞) : EReal)) ∂P) atTop
      (𝓝 (∫⁻ ω, EReal.exp (-((∑' i, X i ω : ℝ≥0∞) : EReal)) ∂P)) :=
  tendsto_lintegral_filter_of_dominated_convergence' (fun _ => 1)
    (.of_forall fun _ => EReal.continuous_exp_neg_coe.measurable.comp_aemeasurable
      (Finset.aemeasurable_fun_sum _ fun i _ => hX i))
    (.of_forall fun _ => ae_of_all _ fun _ => EReal.exp_neg_coe_le_one _) (by simp)
    (ae_of_all _ fun _ =>
      (EReal.continuous_exp_neg_coe.tendsto _).comp CompleteLattice.summable.hasSum)

/-- **Uniqueness for the Laplace transform on `[0, ∞]`.** Two finite measures on `[0, ∞]` with
`∫ exp(-n x) dμ = ∫ exp(-n x) dν` for every natural number `n` are equal. Both may charge the
point `∞`, where `exp(-n x)` is `0` for `n ≥ 1`. -/
theorem Measure.ext_of_lintegral_exp_neg_nat_mul {μ ν : Measure ℝ≥0∞} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, ∫⁻ x, EReal.exp (-((n * x : ℝ≥0∞) : EReal)) ∂μ =
      ∫⁻ x, EReal.exp (-((n * x : ℝ≥0∞) : EReal)) ∂ν) : μ = ν := by
  have he := (MeasurableEquiv.funUnique Unit ℝ≥0∞).symm.measurable
  refine (MeasurableEquiv.funUnique Unit ℝ≥0∞).symm.map_measurableEquiv_injective
    (TauCeti.Measure.ext_of_forall_lintegral_prod_exp_neg_pow_eq fun n => ?_)
  rw [lintegral_map (by fun_prop) he, lintegral_map (by fun_prop) he]
  simp only [EReal.exp_neg_coe_nat_mul] at h
  simpa using h (n ())

end MeasureTheory
