/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Constructions
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpProductAverageMeasurable
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpProbabilityDensity
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostCompleteness
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostPoissonClausesContinuity
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FunctionalOrderParameter
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpDensityClip
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpDensityProductAverage
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpDensityProductAverageLocalLipschitz
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostPoissonClauses
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiProdAe

/-!
# Continuous spins: the order parameter of the diluted SK model

Talagrand's Section 6.6. The spins live in a measurable space `α` with a probability measure `η`
(the book takes `α = ℝ`); the set `𝒟 = {X ∈ L¹(η) | X ≥ 0, ∫ X dη = 1}` of probability densities
(6.132) is a closed subset of the Polish space `L¹(η)` (for `α` countably generated) and the
"main parameter" is a probability measure `μ` on `𝒟`. A clause is a function
`θ t : (Fin (q + 1) → α) → ℝ` of `p = q + 1` spins, the last argument being the new spin `ε`, and a
clause parameter `t` (the random function `θ` of the book is `θ t` with `t ~ ν`).

For `r` clauses with parameters `t 0, …, t (r - 1)` and cavity densities `X (j, k)` the random
element of `𝒟` of (6.137) is
`ε ↦ ⟨ℰ_r(·, ε)⟩_X / ∫ ⟨ℰ_r(·, ε')⟩_X dη(ε')`, with
`ℰ_r(σ, ε) = exp ∑_{j < r} θ (t j) (σ (j, ·), ε)` and
`⟨f⟩_X = ∫ f(σ) ∏ X(σ_i) dη^{⊗}(σ)` (6.135); it is written `fieldAt[η, θ, q, r, t, X]` (a scoped
notation for `MeasureTheory.normalizedProductAverage` applied to the weight `ℰ_r` and the cavity
densities, not a definition). The operator `T` of (6.133)-(6.134) maps a law `μ` of
the cavity densities to the law of this random density for `r ~ Po(γ)`, `t j ~ ν` and
`X (j, k) ~ μ` (`continuousSpinOperator`).

## Main declarations

* `SpinGlasses.continuousSpinOperator`: the operator `T` on the laws of the random densities
  (6.137); the lemmas `*_continuousSpinField_*` below are about the density (6.137) itself.
* `SpinGlasses.norm_continuousSpinField_sub_le`, `SpinGlasses.edist_continuousSpinField_le`:
  Lemma 6.6.2, the estimate (6.139).
* `SpinGlasses.aemeasurable_continuousSpinField`: measurability of the field in the disorder (not
  discussed in the book): it is continuous in the cavity densities (Lemma 6.6.2) and measurable in
  the clause parameters (`measurable_toLp_section`).
* `SpinGlasses.transportCost_continuousSpinOperator_le`: `T` contracts the transport cost.
* `SpinGlasses.existsUnique_continuousSpinOperator_fixedPoint`: Theorem 6.6.1.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.6,
  (6.132)-(6.140) and Theorem 6.6.1.
-/

@[expose] public section

open TauCeti

open MeasureTheory ProbabilityTheory Function Filter
open scoped ENNReal NNReal Topology

namespace SpinGlasses

variable {α : Type*} [MeasurableSpace α] (η : Measure α) {T : Type*} {q : ℕ}

/-- **The random density (6.137) of the continuous-spin model.** For `r` clauses with parameters
`t 0, …, t (r - 1)` and cavity densities `X (j, k) ∈ L¹(η)` (`j < r`, `k < q`),
`fieldAt[η, θ, q, r, t, X]` is the class of `ε ↦ ⟨ℰ_r(·, ε)⟩_X / ∫ ⟨ℰ_r(·, ε')⟩_X dη(ε')` where
`ℰ_r(σ, ε) = exp ∑_{j < r} θ (t j) (σ (j, 0), …, σ (j, q - 1), ε)` (6.49) and `⟨·⟩_X` integrates the
spins `σ (j, k)` against `η` with the density `X (j, k)` (6.135): an instance of
`MeasureTheory.normalizedProductAverage`. For cavity densities in `𝒟` and a bounded `θ` it is an
element of `𝒟` (`continuousSpinField_mem`). -/
scoped notation "fieldAt[" η "," θ "," q "," r "," t "," X "]" =>
  normalizedProductAverage η
    (fun σ ε => Real.exp (∑ j : Fin r, θ (t j) (Fin.snoc (fun k : Fin q => σ (j, k)) ε)))
    (fun i : Fin r × Fin q => X (Prod.map Fin.val Fin.val i))

variable {η} {θ : T → (Fin (q + 1) → α) → ℝ} {Sθ : T → ℝ}

/-- The weight `ℰ_r(σ, ε) = exp ∑_j θ (t j) (σ (j, ·), ε)` of (6.49) is jointly measurable in
`(σ, ε)` when each `θ s` is measurable. -/
theorem measurable_cavityWeight (hθ : ∀ s, Measurable (θ s)) (r : ℕ) (t : ℕ → T) :
    Measurable fun p : (Fin r × Fin q → α) × α =>
      Real.exp (∑ j : Fin r, θ (t j) (Fin.snoc (fun k => p.1 (j, k)) p.2)) := by
  refine Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ => (hθ (t j)).comp ?_)
  have h : Measurable fun p : (Fin r × Fin q → α) × α => ((fun k => p.1 (j, k)), p.2) :=
    (measurable_pi_iff.2 fun k => (measurable_pi_apply (j, k)).comp measurable_fst).prodMk
      measurable_snd
  exact (measurable_fin_snoc_pair (α := fun _ => α)).comp h

omit [MeasurableSpace α] in
/-- An upper bound on the clause marks bounds the exponential cavity weight. -/
theorem cavityWeight_le_of_le (hθ : ∀ s x, θ s x ≤ Sθ s) (r : ℕ) (t : ℕ → T)
    (σ : Fin r × Fin q → α) (ε : α) :
    Real.exp (∑ j : Fin r, θ (t j) (Fin.snoc (fun k => σ (j, k)) ε)) ≤
      Real.exp (∑ j : Fin r, Sθ (t j)) :=
  Real.exp_le_exp.2 (Finset.sum_le_sum fun _ _ => hθ _ _)

omit [MeasurableSpace α] in
/-- The weight `ℰ_r` is at most `exp ∑_j S (t j)` when `|θ s| ≤ S s`. -/
theorem cavityWeight_le (hθ : ∀ s x, |θ s x| ≤ Sθ s) (r : ℕ) (t : ℕ → T)
    (σ : Fin r × Fin q → α) (ε : α) :
    Real.exp (∑ j : Fin r, θ (t j) (Fin.snoc (fun k => σ (j, k)) ε)) ≤
      Real.exp (∑ j : Fin r, Sθ (t j)) :=
  cavityWeight_le_of_le (fun s x => (le_abs_self _).trans (hθ s x)) r t σ ε

omit [MeasurableSpace α] in
/-- Changing one spin `σ i` of the clause `i.1` multiplies the weight `ℰ_r` by at most
`exp (2 S (t i.1))` (the oscillation of the clause term `θ (t i.1)`): the key input of (6.143). -/
theorem cavityWeight_update_le (hθ : ∀ s x, |θ s x| ≤ Sθ s) (r : ℕ) (t : ℕ → T)
    (i : Fin r × Fin q) (σ : Fin r × Fin q → α) (a b ε : α) :
    Real.exp (∑ j : Fin r, θ (t j) (Fin.snoc (fun k => update σ i a (j, k)) ε)) ≤
      Real.exp (2 * Sθ (t i.1)) *
        Real.exp (∑ j : Fin r, θ (t j) (Fin.snoc (fun k => update σ i b (j, k)) ε)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  linarith [(le_abs_self _).trans (abs_sum_theta_update_sub_le hθ t i σ a b ε)]

section FieldEstimates

/-- The set `𝒟` of probability densities in `L¹(η)` (6.132), as a subtype. -/
scoped notation "𝒟[" η "]" => {f : Lp ℝ 1 η // 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1}

variable [IsProbabilityMeasure η]

/-- **Lemma 6.6.2.** For clauses `θ` with `|θ s| ≤ S s` and families `X, Y` of probability
densities, the random densities (6.137) for `X` and `Y` are at `L¹(η)` distance at most
`∑ i, (e^{2 S (t i.1)} - 1) ‖X i - Y i‖₁`, which is at most the book's (6.139),
`2 ∑_j S_j e^{2 S_j} ∑_{i ∈ clause j} ‖X_i - Y_i‖₁`. -/
theorem norm_continuousSpinField_sub_le (hθm : ∀ s, Measurable (θ s))
    (hθ : ∀ s x, |θ s x| ≤ Sθ s) (r : ℕ) (t : ℕ → T) {X Y : ℕ × ℕ → Lp ℝ 1 η}
    (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1)
    (hY0 : ∀ i, 0 ≤ᵐ[η] Y i) (hY1 : ∀ i, ∫ x, Y i x ∂η = 1) :
    ‖fieldAt[η, θ, q, r, t, X] - fieldAt[η, θ, q, r, t, Y]‖ ≤
      ∑ i : Fin r × Fin q, (Real.exp (2 * Sθ (t i.1)) - 1) * ‖X (i.1, i.2) - Y (i.1, i.2)‖ := by
  exact norm_normalizedProductAverage_sub_le (measurable_cavityWeight hθm r t)
    (fun _ _ => Real.exp_pos _) (fun σ ε => cavityWeight_le hθ r t σ ε)
    (o := fun i => 2 * Sθ (t i.1)) (fun i σ a b ε => cavityWeight_update_le hθ r t i σ a b ε)
    (fun _ => hX0 _) (fun _ => hX1 _) (fun _ => hY0 _) (fun _ => hY1 _)

/-- For marks bounded above, the field is a probability density when the cavity values are. -/
theorem continuousSpinField_mem_of_le (hθm : ∀ s, Measurable (θ s))
    (hθ : ∀ s x, θ s x ≤ Sθ s) (r : ℕ) (t : ℕ → T) {X : ℕ × ℕ → Lp ℝ 1 η}
    (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1) :
    0 ≤ᵐ[η] fieldAt[η, θ, q, r, t, X] ∧ ∫ x, fieldAt[η, θ, q, r, t, X] x ∂η = 1 :=
  ⟨normalizedProductAverage_nonneg (measurable_cavityWeight hθm r t)
      (fun _ _ => Real.exp_pos _) (fun σ ε => cavityWeight_le_of_le hθ r t σ ε)
      (fun _ => hX0 _) (fun _ => hX1 _),
    integral_normalizedProductAverage (measurable_cavityWeight hθm r t)
      (fun _ _ => Real.exp_pos _) (fun σ ε => cavityWeight_le_of_le hθ r t σ ε)
      (fun _ => hX0 _) (fun _ => hX1 _)⟩

/-- The field is a probability density when the cavity values are. -/
theorem continuousSpinField_mem (hθm : ∀ s, Measurable (θ s))
    (hθ : ∀ s x, |θ s x| ≤ Sθ s) (r : ℕ) (t : ℕ → T) {X : ℕ × ℕ → Lp ℝ 1 η}
    (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1) :
    0 ≤ᵐ[η] fieldAt[η, θ, q, r, t, X] ∧ ∫ x, fieldAt[η, θ, q, r, t, X] x ∂η = 1 :=
  continuousSpinField_mem_of_le hθm (fun s x => (le_abs_self _).trans (hθ s x)) r t
    hX0 hX1

/-- **The estimate (6.139) for the extended distance.** The field is Lipschitz in the cavity
densities, for the `L¹(η)` distance, with the constants `2 S e^{2 S}` of the clause: the form
needed for the contraction of `T`. -/
theorem edist_continuousSpinField_le (hθm : ∀ s, Measurable (θ s)) (hθ : ∀ s x, |θ s x| ≤ Sθ s)
    (r : ℕ) (t : ℕ → T) {X X' : ℕ × ℕ → Lp ℝ 1 η}
    (hX : ∀ i, X i ∈ {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1})
    (hX' : ∀ i, X' i ∈ {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1}) :
    edist (fieldAt[η, θ, q, r, t, X]) (fieldAt[η, θ, q, r, t, X']) ≤
      ∑ i : Fin r × Fin q, ENNReal.ofReal (2 * Sθ (t i.1) * Real.exp (2 * Sθ (t i.1))) *
        edist (X (i.1, i.2)) (X' (i.1, i.2)) := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure η
  obtain ⟨x₀⟩ := this
  have hS0 : ∀ s, 0 ≤ Sθ s := fun s => (abs_nonneg _).trans (hθ s fun _ => x₀)
  have h := norm_continuousSpinField_sub_le (η := η) hθm hθ r t (fun i => (hX i).1)
    (fun i => (hX i).2) (fun i => (hX' i).1) fun i => (hX' i).2
  have hc : ∀ i : Fin r × Fin q, Real.exp (2 * Sθ (t i.1)) - 1 ≤
      2 * Sθ (t i.1) * Real.exp (2 * Sθ (t i.1)) := fun i => by
    have h1 := Real.add_one_le_exp (-(2 * Sθ (t i.1)))
    have h2 : Real.exp (2 * Sθ (t i.1)) * Real.exp (-(2 * Sθ (t i.1))) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (2 * Sθ (t i.1))]
  have hc0 : ∀ i : Fin r × Fin q, 0 ≤ Real.exp (2 * Sθ (t i.1)) - 1 := fun i =>
    sub_nonneg.2 (Real.one_le_exp (by linarith [hS0 (t i.1)]))
  rw [edist_dist, dist_eq_norm]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hc0 i) (norm_nonneg _)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ENNReal.ofReal_mul (hc0 i), edist_dist, dist_eq_norm]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hc i)) le_rfl

/-- The field is continuous in the cavity values, which lie in the closed set of densities. -/
theorem continuous_continuousSpinField_coords (hθm : ∀ s, Measurable (θ s))
    (hθ : ∀ s x, |θ s x| ≤ Sθ s) (r : ℕ) (t : ℕ → T) :
    Continuous fun X : ℕ × ℕ → 𝒟[η] =>
      fieldAt[η, θ, q, r, t, fun i => (X i : Lp ℝ 1 η)] := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure η
  obtain ⟨x₀⟩ := this
  refine continuous_iff_continuousAt.2 fun X₀ => ?_
  have hbound : Continuous fun X : ℕ × ℕ →
      𝒟[η] =>
      ∑ i : Fin r × Fin q, (Real.exp (2 * Sθ (t i.1)) - 1) *
        dist (X (i.1, i.2) : Lp ℝ 1 η) (X₀ (i.1, i.2) : Lp ℝ 1 η) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul
      (((continuous_apply ((i.1 : ℕ), (i.2 : ℕ))).subtypeVal).dist continuous_const)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun X => ?_)
    (by simpa using hbound.tendsto X₀))
  rw [dist_eq_norm]
  exact norm_continuousSpinField_sub_le (η := η) hθm hθ r t (fun i => (X i).property.1)
    (fun i => (X i).property.2) (fun i => (X₀ i).property.1)
        (fun i => (X₀ i).property.2) |>.trans_eq
      (by simp [dist_eq_norm])

variable [MeasurableSpace T] [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
  [SecondCountableTopology (Lp ℝ 1 η)]

private theorem measurable_cavityWeight_param (hθm : Measurable (Function.uncurry θ)) (r : ℕ) :
    Measurable fun p : (ℕ → T) × (Fin r × Fin q → α) × α =>
      Real.exp (∑ j : Fin r, θ (p.1 j) (Fin.snoc (fun k => p.2.1 (j, k)) p.2.2)) := by
  refine Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ => ?_)
  have hin : Measurable fun p : (ℕ → T) × (Fin r × Fin q → α) × α =>
      ((fun k => p.2.1 (j, k)), p.2.2) :=
    (measurable_pi_iff.2 fun k => (measurable_pi_apply (j, k)).comp
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  have h : Measurable fun p : (ℕ → T) × (Fin r × Fin q → α) × α =>
      (p.1 j, (Fin.snoc (fun k => p.2.1 (j, k)) p.2.2 : Fin (q + 1) → α)) :=
    ((measurable_pi_apply (j : ℕ)).comp measurable_fst).prodMk
      ((measurable_fin_snoc_pair (α := fun _ => α)).comp hin)
  exact hθm.comp h

/-- The field is measurable in the clause parameters for fixed densities and marks bounded above. -/
theorem measurable_continuousSpinField_params_of_le (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ s x, θ s x ≤ Sθ s) (r : ℕ) {X : ℕ × ℕ → Lp ℝ 1 η}
    (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1) :
    Measurable fun t : ℕ → T => fieldAt[η, θ, q, r, t, X] := by
  exact measurable_normalizedProductAverage_param
    (M := fun t => Real.exp (∑ j : Fin r, Sθ (t j))) (measurable_cavityWeight_param hθm r)
    (fun _ _ _ => Real.exp_pos _) (fun t σ ε => cavityWeight_le_of_le hθ r t σ ε)
    (fun _ => hX0 _) (fun _ => hX1 _)

/-- The field is measurable in the clause parameters, for fixed cavity values. -/
theorem measurable_continuousSpinField_params (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ s x, |θ s x| ≤ Sθ s) (r : ℕ) {X : ℕ × ℕ → Lp ℝ 1 η}
    (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1) :
    Measurable fun t : ℕ → T => fieldAt[η, θ, q, r, t, X] :=
  measurable_continuousSpinField_params_of_le hθm (fun t x => le_of_abs_le (hθ t x)) r hX0 hX1

/-- The field is jointly measurable in the clause parameters and the cavity values for marks
bounded above and cavity values in the closed set of densities. -/
theorem measurable_continuousSpinField_subtype_of_le (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ s x, θ s x ≤ Sθ s) (r : ℕ) :
    Measurable fun p : (ℕ → T) × (ℕ × ℕ → 𝒟[η]) =>
      fieldAt[η, θ, q, r, p.1, fun i => (p.2 i : Lp ℝ 1 η)] := by
  have hrestrict : Measurable fun p : (ℕ → T) × (ℕ × ℕ → 𝒟[η]) =>
      (p.1, fun i : Fin r × Fin q => p.2 (Prod.map Fin.val Fin.val i)) := measurable_fst.prodMk
    (measurable_pi_iff.2 fun i => (measurable_pi_apply (Prod.map Fin.val Fin.val i)).comp
      measurable_snd)
  have h := measurable_normalizedProductAverage_subtype_of_pos (η := η)
    (W := fun (t : ℕ → T) (σ : Fin r × Fin q → α) ε =>
      Real.exp (∑ j : Fin r, θ (t j) (Fin.snoc (fun k => σ (j, k)) ε)))
    (M := fun t => Real.exp (∑ j : Fin r, Sθ (t j))) (measurable_cavityWeight_param hθm r)
    (fun _ _ _ => Real.exp_pos _) (fun t σ ε => cavityWeight_le_of_le hθ r t σ ε)
  simpa only [Function.comp_def] using h.comp hrestrict

/-- The field is jointly measurable in the clause parameters and the cavity values, when these
range in the closed set of densities. -/
theorem measurable_continuousSpinField_subtype (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ s x, |θ s x| ≤ Sθ s) (r : ℕ) :
    Measurable fun p : (ℕ → T) × (ℕ × ℕ → 𝒟[η]) =>
      fieldAt[η, θ, q, r, p.1, fun i => (p.2 i : Lp ℝ 1 η)] :=
  measurable_continuousSpinField_subtype_of_le hθm (fun s x => (le_abs_self _).trans (hθ s x)) r

/-- Almost sure measurability for marks bounded above. For a probability measure `ρ` concentrated
on the densities, the field is almost everywhere measurable in the disorder `(r, t, X)`.
Off the densities the field is not controlled, so one composes with a measurable retraction of
`L¹(η)` onto the closed set of densities. -/
theorem aemeasurable_continuousSpinField_of_le (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ s x, θ s x ≤ Sθ s) (ν : Measure T) (γ : ℝ≥0)
    (ρ : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure ρ]
    (hρ : ρ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1) :
    AEMeasurable (fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η)) =>
      fieldAt[η, θ, q, p.1, p.2.1, p.2.2])
      ((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => ρ))) := by
  have hCm : MeasurableSet {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} :=
    measurableSet_setOf_ae_nonneg_integral_eq_one η
  let clip : Lp ℝ 1 η → 𝒟[η] := fun f => ⟨clipDensity η f, clipDensity_mem η f⟩
  have hclip : Measurable clip := measurable_clipDensity.subtype_mk
  have hmeas : Measurable fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η)) =>
      fieldAt[η, θ, q, p.1, p.2.1, fun i => ((clip (p.2.2 i) : 𝒟[η]) : Lp ℝ 1 η)] := by
    refine measurable_from_prod_countable_right (f := fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η)) =>
      fieldAt[η, θ, q, p.1, p.2.1, fun i => ((clip (p.2.2 i) : 𝒟[η]) : Lp ℝ 1 η)]) fun r => ?_
    have hcl : Measurable fun u : (ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η) =>
        (u.1, fun i => clip (u.2 i)) :=
      measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
        hclip.comp ((measurable_pi_apply i).comp measurable_snd))
    have hc := (measurable_continuousSpinField_subtype_of_le (η := η) hθm hθ r).comp hcl
    exact hc
  have hae : ∀ᵐ p ∂((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
      (Measure.infinitePi fun _ : ℕ × ℕ => ρ))), ∀ i : ℕ × ℕ,
      p.2.2 i ∈ {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} :=
    Measure.ae_forall_mem_prod_prod_infinitePi _ _ ρ hCm hρ
  refine hmeas.aemeasurable.congr ?_
  filter_upwards [hae] with p hp
  congr 1
  funext i
  exact clipDensity_of_mem (hp _)

/-- Almost sure measurability of the field: for a probability measure `ρ` concentrated on the
densities, the field is almost everywhere measurable in the disorder `(r, t, X)` of the operator.
Off the densities the field is not controlled, so one composes with a measurable retraction of
`L¹(η)` onto the closed set of densities. -/
theorem aemeasurable_continuousSpinField (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ s x, |θ s x| ≤ Sθ s) (ν : Measure T) (γ : ℝ≥0)
    (ρ : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure ρ]
    (hρ : ρ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1) :
    AEMeasurable (fun p : ℕ × ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η)) =>
      fieldAt[η, θ, q, p.1, p.2.1, p.2.2])
      ((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : ℕ × ℕ => ρ))) :=
  aemeasurable_continuousSpinField_of_le hθm (fun s x => (le_abs_self _).trans (hθ s x)) ν γ ρ hρ

end FieldEstimates

section Operator

variable [MeasurableSpace T] [IsProbabilityMeasure η]

variable (η θ) in
/-- **The operator `T` of Section 6.6** on measures on `L¹(η)` (laws of the random densities
`X_i ∈ 𝒟`): `T μ` is the law of the random density `fieldAt[η, θ, q, r, t, X]` (6.137) for
`r ~ Po(γ)`, clause parameters `t j ~ ν` and cavity densities `X (j, k) ~ μ`, all independent. For
a measure `μ` that is not a probability measure on the densities the statements below have no
content. -/
noncomputable def continuousSpinOperator [MeasurableSpace (Lp ℝ 1 η)] (ν : Measure T) (γ : ℝ≥0)
    (μ : Measure (Lp ℝ 1 η)) : Measure (Lp ℝ 1 η) :=
  ((poissonMeasure γ).prod ((Measure.infinitePi fun _ : ℕ => ν).prod
    (Measure.infinitePi fun _ : ℕ × ℕ => μ))).map
      fun p => fieldAt[η, θ, q, p.1, p.2.1, p.2.2]

variable [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
  [SecondCountableTopology (Lp ℝ 1 η)] (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0)
  (μ : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure μ]

/-- The operator `T` maps probability measures to probability measures. -/
instance isProbabilityMeasure_continuousSpinOperator :
    IsProbabilityMeasure (continuousSpinOperator η θ ν γ μ) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.map _ _))

/-- For marks bounded above, `T` sends measures concentrated on the densities to measures
concentrated on the densities. -/
theorem continuousSpinOperator_densities_of_le (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ s x, θ s x ≤ Sθ s) (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1) :
    continuousSpinOperator η θ ν γ μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1 := by
  have hCm : MeasurableSet {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} :=
    measurableSet_setOf_ae_nonneg_integral_eq_one η
  have hθm' : ∀ s, Measurable (θ s) := fun s => hθm.comp measurable_prodMk_left
  have hae := Measure.ae_forall_mem_prod_prod_infinitePi (ι := ℕ × ℕ) (poissonMeasure γ)
    (Measure.infinitePi fun _ : ℕ => ν) μ hCm hμ
  refine (prob_compl_eq_zero_iff hCm).1 ?_
  rw [continuousSpinOperator, Measure.map_apply_of_aemeasurable
    (aemeasurable_continuousSpinField_of_le (η := η) hθm hθ ν γ μ hμ) hCm.compl]
  refine measure_mono_null (fun p hp => ?_) (ae_iff.1 hae)
  intro hall
  exact hp (continuousSpinField_mem_of_le (η := η) hθm' hθ p.1 p.2.1 (fun i => (hall i).1)
    fun i => (hall i).2)

/-- The operator `T` maps measures concentrated on the densities to measures concentrated on the
densities. -/
theorem continuousSpinOperator_densities (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ s x, |θ s x| ≤ Sθ s) (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1) :
    continuousSpinOperator η θ ν γ μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1 :=
  continuousSpinOperator_densities_of_le ν γ μ hθm (fun s x => (le_abs_self _).trans (hθ s x)) hμ

/-- **The contraction estimate (6.139) for `T`.** For probability measures `μ₁, μ₂` concentrated on
the densities, the transport cost between `T μ₁` and `T μ₂` is at most
`γ (p - 1) ∫ 2 S e^{2S} dν` times that between `μ₁` and `μ₂`. -/
theorem transportCost_continuousSpinOperator_le (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ s x, |θ s x| ≤ Sθ s) (hSm : Measurable Sθ)
    (hA : ∫⁻ t, ENNReal.ofReal (2 * Sθ t * Real.exp (2 * Sθ t)) ∂ν ≠ ∞)
    (μ₁ μ₂ : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : μ₁ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1)
    (h₂ : μ₂ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1) :
    transportCost (fun z => edist z.1 z.2) (continuousSpinOperator η θ ν γ μ₁)
        (continuousSpinOperator η θ ν γ μ₂) ≤
      γ * q * (∫⁻ t, ENNReal.ofReal (2 * Sθ t * Real.exp (2 * Sθ t)) ∂ν) *
        transportCost (fun z => edist z.1 z.2) μ₁ μ₂ := by
  have hθm' : ∀ s, Measurable (θ s) := fun s => hθm.comp measurable_prodMk_left
  refine transportCost_map_poissonClauses_le (q := q)
    (F := fun r t X => fieldAt[η, θ, q, r, t, X]) (C := {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1})
    (by fun_prop) ν γ (measurableSet_setOf_ae_nonneg_integral_eq_one η)
    (fun ρ _ hρ => aemeasurable_continuousSpinField (η := η) hθm hθ ν γ ρ hρ)
    (fun r t X X' hX hX' => edist_continuousSpinField_le (η := η) hθm' hθ r t hX hX') hA μ₁ μ₂ h₁ h₂

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
/-- The normalization of the density of the free spin of `r` clauses is measurable in the marks and
in the densities of the other spins, after these are clipped to probability densities. -/
theorem measurable_integral_integral_exp_clipDensity (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ s x, θ s x ≤ Sθ s) (r : ℕ) :
    Measurable fun p : (ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η) =>
      ∫ ε, ∫ σ, Real.exp (∑ j : Fin r, θ (p.1 j) (Fin.snoc (fun k => σ (j, k)) ε))
        ∂(Measure.pi fun i : Fin r × Fin q =>
          η.withDensity fun x => ENNReal.ofReal (clipDensity η (p.2 (i.1, i.2)) x)) ∂η := by
  have hselect : Measurable fun p : (ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η) =>
      (p.1, fun i : Fin r × Fin q =>
        (⟨clipDensity η (p.2 (i.1, i.2)), clipDensity_mem η _⟩ : 𝒟[η])) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun i : Fin r × Fin q =>
      measurable_clipDensity.subtype_mk.comp
        ((measurable_pi_apply ((i.1 : ℕ), (i.2 : ℕ))).comp measurable_snd))
  have hm : Measurable fun p : (ℕ → T) × (Fin r × Fin q → 𝒟[η]) =>
      ∫ ε, ∫ σ, Real.exp (∑ j : Fin r, θ (p.1 j) (Fin.snoc (fun k => σ (j, k)) ε))
        ∂(Measure.pi fun i : Fin r × Fin q =>
          η.withDensity fun x => ENNReal.ofReal ((p.2 i : Lp ℝ 1 η) x)) ∂η :=
    measurable_integral_integral_pi_withDensity_ofReal_subtype (η := η)
      (W := fun (t : ℕ → T) (σ : Fin r × Fin q → α) (ε : α) =>
        Real.exp (∑ j : Fin r, θ (t j) (Fin.snoc (fun k => σ (j, k)) ε)))
      (M := fun t => Real.exp (∑ j : Fin r, Sθ (t j))) (measurable_cavityWeight_param hθm r)
      (fun _ _ _ => Real.exp_pos _) (cavityWeight_le_of_le hθ r)
  simpa only [Function.comp_def] using hm.comp hselect

/-- The continuous-spin operator is continuous for the transport cost when the marks are bounded
above. Its local estimate uses the positive normalization at the limiting array of densities. -/
theorem tendsto_transportCost_continuousSpinOperator_of_le
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ s x, θ s x ≤ Sθ s) (hSm : Measurable Sθ)
    (μs : ℕ → Measure (Lp ℝ 1 η)) [∀ n, IsProbabilityMeasure (μs n)]
    (hμs : ∀ n, μs n {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1)
    (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1)
    (hlim : Tendsto (fun n => transportCost (fun z => edist z.1 z.2) (μs n) μ) atTop (𝓝 0)) :
    Tendsto (fun n => transportCost (fun z => edist z.1 z.2) (continuousSpinOperator η θ ν γ (μs n))
      (continuousSpinOperator η θ ν γ μ)) atTop (𝓝 0) := by
  let C : Set (Lp ℝ 1 η) := {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1}
  let W (r : ℕ) (t : ℕ → T) (σ : Fin r × Fin q → α) (ε : α) : ℝ :=
    Real.exp (∑ j : Fin r, θ (t j) (Fin.snoc (fun k => σ (j, k)) ε))
  let M (r : ℕ) (t : ℕ → T) : ℝ := Real.exp (∑ j : Fin r, Sθ (t j))
  let c (r : ℕ) (t : ℕ → T) (X : ℕ × ℕ → Lp ℝ 1 η) : ℝ :=
    ∫ ε, ∫ σ, W r t σ ε ∂(Measure.pi fun i : Fin r × Fin q =>
      η.withDensity fun x => ENNReal.ofReal (clipDensity η (X (i.1, i.2)) x)) ∂η
  let A (p : ℕ × ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η))) : ℝ≥0 :=
    (M p.1 p.2.1 / c p.1 p.2.1 p.2.2).toNNReal
  have hA : Measurable A := by
    refine measurable_from_prod_countable_right fun r => measurable_real_toNNReal.comp ?_
    have hM : Measurable (M r) := Real.measurable_exp.comp
      (Finset.measurable_sum _ fun j _ => hSm.comp (measurable_pi_apply (j : ℕ)))
    exact (hM.comp measurable_fst).div (measurable_integral_integral_exp_clipDensity hθm hθ r)
  have hθm' : ∀ s, Measurable (θ s) := fun s => hθm.comp measurable_prodMk_left
  refine tendsto_transportCost_map_poissonClauses_of_local (q := q)
    (F := fun r t X => fieldAt[η, θ, q, r, t, X]) ν γ
    (C := C) (measurableSet_setOf_ae_nonneg_integral_eq_one η)
    (D := 2) ENNReal.ofNat_ne_top (fun ρ hρ hC => by
      have := hρ
      exact aemeasurable_continuousSpinField_of_le (η := η) hθm hθ ν γ ρ hC)
    ?_ hA ?_ μs μ hμs hμ hlim
  · intro r t X X' hX hX'
    have h1 := continuousSpinField_mem_of_le (η := η) hθm' hθ r t
      (fun i => (hX i).1) (fun i => (hX i).2)
    have h2 := continuousSpinField_mem_of_le (η := η) hθm' hθ r t
      (fun i => (hX' i).1) (fun i => (hX' i).2)
    exact edist_le_two_of_ae_nonneg_of_integral_eq_one h1.1 h1.2 h2.1 h2.2
  · intro r t X X' hX hX'
    have hnorm := norm_normalizedProductAverage_sub_le_div (η := η) (W := W r t)
      (X := fun i => X (i.1, i.2)) (Y := fun i => X' (i.1, i.2))
      (M := M r t) (measurable_cavityWeight hθm' r t) (fun _ _ => Real.exp_pos _)
      (cavityWeight_le_of_le hθ r t) (fun i => (hX (i.1, i.2)).1) (fun i => (hX (i.1, i.2)).2)
      (fun i => (hX' (i.1, i.2)).1) (fun i => (hX' (i.1, i.2)).2)
    have hc : c r t X' = ∫ ε, ∫ σ, W r t σ ε ∂(Measure.pi fun i : Fin r × Fin q =>
        η.withDensity fun x => ENNReal.ofReal (X' (i.1, i.2) x)) ∂η :=
      congrArg (fun Y : Fin r × Fin q → Lp ℝ 1 η =>
        ∫ ε, ∫ σ, W r t σ ε ∂(Measure.pi fun i =>
          η.withDensity fun x => ENNReal.ofReal (Y i x)) ∂η)
        (funext fun i => clipDensity_of_mem (hX' (i.1, i.2)))
    rw [← hc] at hnorm
    simp only [edist_dist, dist_eq_norm]
    refine (ENNReal.ofReal_le_ofReal hnorm).trans_eq ?_
    rw [ENNReal.ofReal_mul' (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    rfl

end Operator

section FixedPoint

variable [MeasurableSpace T] [IsProbabilityMeasure η] [MeasurableSpace.CountablyGenerated α]
  [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]

/-- **Theorem 6.6.1.** Under (6.52), `4 γ p E(S e^{2S}) ≤ 1` with `p = q + 1`, the operator `T` has
a unique fixed point among the probability measures on `L¹(η)` concentrated on the set `𝒟` of
probability densities. -/
theorem existsUnique_continuousSpinOperator_fixedPoint
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ s x, |θ s x| ≤ Sθ s) (hSm : Measurable Sθ)
    (ν : Measure T) [IsProbabilityMeasure ν] (γ : ℝ≥0)
    (hint : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν)
    (h : 4 * γ * (q + 1) * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ 1) :
    ∃! μ : Measure (Lp ℝ 1 η), (IsProbabilityMeasure μ ∧
      μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1) ∧ continuousSpinOperator η θ ν γ μ = μ := by
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => by
    obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure η
    exact (abs_nonneg _).trans (hθ t fun _ => x₀)
  have hE0 : 0 ≤ ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν :=
    integral_nonneg fun t => mul_nonneg (hS0 t) (Real.exp_pos _).le
  have hc := mul_natCast_mul_lintegral_ofReal_eq (q := q) hS0 ν γ hint
  have hA : ∫⁻ t, ENNReal.ofReal (2 * Sθ t * Real.exp (2 * Sθ t)) ∂ν ≠ ∞ := by
    rw [lintegral_ofReal_two_mul_exp_eq hS0 ν hint]; exact ENNReal.ofReal_ne_top
  have hq : (2 * γ * q * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν).toNNReal < 1 := by
    have := two_mul_mul_integral_le_half q γ.val_nonneg hE0 h
    simpa using (Real.toNNReal_lt_toNNReal_iff zero_lt_one).2
      (lt_of_le_of_lt this (by norm_num))
  have hCc := isClosed_setOf_ae_nonneg_integral_eq_one η
  refine existsUnique_isFixedPt_of_transportCost_contraction_of_isComplete hCc hCc.isComplete
    (by obtain ⟨f, hf⟩ := exists_ae_nonneg_integral_eq_one (η := η); exact ⟨f, hf⟩) ?_ hq ?_ ?_
  · refine ne_top_of_le_ne_top (b := 2) ENNReal.ofNat_ne_top (Metric.ediam_le fun f hf g hg => ?_)
    exact edist_le_two_of_ae_nonneg_of_integral_eq_one hf.1 hf.2 hg.1 hg.2
  · intro μ hμ hK
    exact ⟨inferInstance, continuousSpinOperator_densities ν γ μ hθm hθ hK⟩
  · intro μ₁ μ₂ _ _ h₁ h₂
    refine (transportCost_continuousSpinOperator_le ν γ hθm hθ hSm hA μ₁ μ₂ h₁ h₂).trans_eq ?_
    rw [hc]
    rfl

end FixedPoint

end SpinGlasses
