/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ExtOfMomentsSeparating

/-!
# The Laplace transform of a measure on `[0, ∞]`

For `x ∈ [0, ∞]` the number `exp(-x) ∈ [0, 1]`, with `exp(-∞) = 0`, is written
`EReal.exp (-(x : EReal))`. The map `x ↦ exp(-x)` is continuous and turns sums into products. Hence
a probability measure on `[0, ∞]` is determined by its Laplace transform at the natural numbers,
even if it charges the point `∞`.

## Main results

* `EReal.exp_neg_coe_add`, `EReal.exp_neg_coe_sum`: `exp(-(x + y)) = exp(-x) exp(-y)` on `[0, ∞]`.
* `MeasureTheory.tendsto_lintegral_exp_neg_sum`: `E exp(-∑ X_i)` for a countable family is the limit
  for the finite partial sums.
* `MeasureTheory.Measure.ext_of_lintegral_exp_neg_nat_mul`: two probability measures on `[0, ∞]`
  with the same integrals `∫ exp(-n x)`, `n ∈ ℕ`, are equal.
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

end MeasureTheory

namespace MeasureTheory.Measure

/-- **Uniqueness for the Laplace transform on `[0, ∞]`.** Two probability measures on `[0, ∞]` with
`∫ exp(-n x) dμ = ∫ exp(-n x) dν` for every natural number `n` are equal. Both may charge the
point `∞`, where `exp(-n x)` is `0` for `n ≥ 1`. The proof applies the Stone-Weierstrass theorem to
the polynomials in `exp(-x)` on the compact space `[0, ∞]`. -/
theorem ext_of_lintegral_exp_neg_nat_mul {μ ν : Measure ℝ≥0∞} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h : ∀ n : ℕ, ∫⁻ x, EReal.exp (-((n * x : ℝ≥0∞) : EReal)) ∂μ =
      ∫⁻ x, EReal.exp (-((n * x : ℝ≥0∞) : EReal)) ∂ν) : μ = ν := by
  have hne : ∀ x : ℝ≥0∞, EReal.exp (-(x : EReal)) ≠ ∞ := fun x =>
    ((EReal.exp_neg_coe_le_one x).trans_lt ENNReal.one_lt_top).ne
  let e : C(ℝ≥0∞, ℝ) := ⟨fun x => (EReal.exp (-(x : EReal))).toReal,
    ENNReal.continuousOn_toReal.comp_continuous EReal.continuous_exp_neg_coe hne⟩
  have hpow : ∀ (ρ : Measure ℝ≥0∞) (n : ℕ), ∫ x, e x ^ n ∂ρ =
      (∫⁻ x, EReal.exp (-((n * x : ℝ≥0∞) : EReal)) ∂ρ).toReal := fun ρ n => by
    simp_rw [EReal.exp_neg_coe_nat_mul, e, ContinuousMap.coe_mk, ← ENNReal.toReal_pow]
    exact integral_toReal (EReal.continuous_exp_neg_coe.measurable.pow_const n).aemeasurable
      (ae_of_all _ fun x => ENNReal.pow_lt_top (hne x).lt_top)
  have hcpt : ∀ ρ : Measure ℝ≥0∞, ∀ ε : ℝ, 0 < ε →
      ∃ K : Set ℝ≥0∞, IsCompact K ∧ (ρ Kᶜ).toReal ≤ ε := fun ρ ε hε =>
    ⟨Set.univ, isCompact_univ, by simpa using hε.le⟩
  let _ := TopologicalSpace.metrizableSpaceMetric ℝ≥0∞
  refine ext_of_integral_prod_eq_of_isTight (fun _ : Unit => e) (fun _ x => ?_)
    (fun x y hxy => ⟨(), fun hexy => hxy (EReal.exp_neg_coe_injective
      ((ENNReal.toReal_eq_toReal_iff' (hne x) (hne y)).1 hexy))⟩) μ ν (hcpt μ) (hcpt ν) fun l => ?_
  · change |(EReal.exp (-(x : EReal))).toReal| ≤ 1
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using EReal.exp_neg_coe_le_one x)
  · simp only [List.map_const', List.prod_replicate, hpow, h]

end MeasureTheory.Measure
