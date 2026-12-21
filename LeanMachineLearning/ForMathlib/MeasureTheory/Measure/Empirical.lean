/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Empirical measures of finite families

The empirical measure of a finite family `x : ι → α` is Tau Ceti's
`TauCeti.Probability.empiricalFiniteMeasure x = ∑ i, (card ι)⁻¹ • dirac (x i)`, a finite measure.
This file adds the facts about it, seen as a measure, that the library needs and Tau Ceti does not
provide.

## Main declarations

* `MeasureTheory.map_coe_empiricalFiniteMeasure`: pushing an empirical measure forward is the
  empirical measure of the image family, as an equality of measures.
* `MeasureTheory.empiricalFiniteMeasure_comp_of_card_fiber_eq`: repeating every point the same
  number of times does not change the empirical measure; `empiricalFiniteMeasure_comp_fst` and
  `empiricalFiniteMeasure_comp_fst_comp_symm` are the case of the first projection of a product.
* `MeasureTheory.empiricalFiniteMeasure_apply_toReal`: the real-valued frequency of a set.
* `MeasureTheory.measurable_coe_empiricalFiniteMeasure`: the empirical measure is a measurable
  function of the family (for the Giry σ-algebra on measures).
* `MeasureTheory.bind_empiricalFiniteMeasure_eq_of_map_eq`: the expected empirical measure of a
  family with identical marginal laws is that law.
* `MeasureTheory.lintegral_empiricalFiniteMeasure_of_measurableSingletonClass`: integrating against
  an empirical measure is averaging over the family, with no measurability hypothesis.
-/

@[expose] public section

open scoped ENNReal
open TauCeti.Probability Finset

namespace MeasureTheory

variable {ι α E : Type*} [Fintype ι] [MeasurableSpace α]

/-- The empirical measure of a family is zero or a probability measure (zero for the empty
family). -/
instance instIsZeroOrProbabilityMeasureEmpiricalFiniteMeasure (x : ι → α) :
    IsZeroOrProbabilityMeasure (empiricalFiniteMeasure x : Measure α) := by
  cases isEmpty_or_nonempty ι
  · exact ⟨.inl (by simp)⟩
  · infer_instance

/-- Pushing an empirical measure forward along a measurable map is the empirical measure of the
image family. -/
theorem map_coe_empiricalFiniteMeasure {β : Type*} [MeasurableSpace β] (x : ι → α) {f : α → β}
    (hf : Measurable f) :
    (empiricalFiniteMeasure x : Measure α).map f = empiricalFiniteMeasure (f ∘ x) := by
  rw [← FiniteMeasure.toMeasure_map, map_empiricalFiniteMeasure hf]

/-- Precomposing a family with a map whose fibres all have the same size `m` does not change its
empirical measure: every point is repeated `m` times. For example `p = Prod.fst : ι × κ → ι`. -/
theorem empiricalFiniteMeasure_comp_of_card_fiber_eq {κ : Type*} [Fintype κ] [Nonempty κ]
    [DecidableEq ι] {p : κ → ι} {m : ℕ} (hp : ∀ i, #{k | p k = i} = m) (x : ι → α) :
    empiricalFiniteMeasure (x ∘ p) = empiricalFiniteMeasure x := by
  have hcard : Fintype.card κ = Fintype.card ι * m := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := p) fun _ _ => mem_univ _]
    simp [hp]
  have hm : (m : ℝ≥0∞) ≠ 0 := by
    have := Fintype.card_ne_zero (α := κ)
    rw [hcard] at this
    exact_mod_cast right_ne_zero_of_mul this
  refine FiniteMeasure.toMeasure_injective ?_
  rw [empiricalFiniteMeasure_toMeasure, empiricalFiniteMeasure_toMeasure,
    ← Finset.sum_fiberwise univ p]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun k hk => by rw [Function.comp_apply, (mem_filter.1 hk).2],
    sum_const, hp, hcard, Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp),
    ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, mul_left_comm,
    ENNReal.mul_inv_cancel hm (ENNReal.natCast_ne_top m), mul_one]

/-- Repeating each entry of `x : ι → α` once for every element of a nonempty finite type `κ` does
not change its empirical measure. -/
theorem empiricalFiniteMeasure_comp_fst {κ : Type*} [Fintype κ] [Nonempty κ] (x : ι → α) :
    empiricalFiniteMeasure (x ∘ Prod.fst : ι × κ → α) = empiricalFiniteMeasure x := by
  classical
  cases isEmpty_or_nonempty ι
  · simp
  refine empiricalFiniteMeasure_comp_of_card_fiber_eq (m := Fintype.card κ) (fun i => ?_) x
  rw [show ({q : ι × κ | q.1 = i} : Finset _) = {i} ×ˢ univ by ext ⟨a, b⟩; simp [eq_comm]]
  simp

/-- Listing each entry of `x : ι → α` once for every element of a nonempty finite type `κ`, in any
order `e : ι × κ ≃ τ`, does not change its empirical measure. -/
theorem empiricalFiniteMeasure_comp_fst_comp_symm {κ τ : Type*} [Finite κ] [Fintype τ]
    [Nonempty κ] (e : ι × κ ≃ τ) (x : ι → α) :
    empiricalFiniteMeasure (fun k => x (e.symm k).1) = empiricalFiniteMeasure x := by
  have := Fintype.ofFinite κ
  exact (empiricalFiniteMeasure_comp_equiv e.symm (x ∘ Prod.fst)).trans
    (empiricalFiniteMeasure_comp_fst x)

/-- The `ℝ`-valued version of `TauCeti.Probability.empiricalFiniteMeasure_apply`. -/
theorem empiricalFiniteMeasure_apply_toReal (x : ι → α) {s : Set α} (hs : MeasurableSet s) :
    ((empiricalFiniteMeasure x : Measure α) s).toReal =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, s.indicator (1 : α → ℝ) (x i) := by
  have h : ∀ y, (s.indicator (1 : α → ℝ≥0∞) y).toReal = s.indicator (1 : α → ℝ) y := fun y => by
    by_cases hy : y ∈ s <;> simp [hy]
  rw [empiricalFiniteMeasure_apply hs, ENNReal.toReal_mul, ENNReal.toReal_sum fun i _ => by
    by_cases hy : x i ∈ s <;> simp [hy]]
  simp [h]

/-- The empirical measure `(card ι)⁻¹ ∑_i δ_{x i}` is a measurable function of the family `x`
(for the Giry σ-algebra on measures). -/
theorem measurable_coe_empiricalFiniteMeasure :
    Measurable fun x : ι → α => (empiricalFiniteMeasure x : Measure α) :=
  measurable_subtypeVal.comp measurable_empiricalFiniteMeasure

/-- The expected empirical measure of a nonempty family with identical marginal laws is
that common law. The coordinates may be dependent. -/
theorem bind_empiricalFiniteMeasure_eq_of_map_eq [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {x : Ω → ι → α} (hx : Measurable x) {ν : Measure α}
    (hlaw : ∀ i, P.map (fun ω => x ω i) = ν) :
    P.bind (fun ω => (empiricalFiniteMeasure (x ω) : Measure α)) = ν := by
  ext s hs
  have hm (i : ι) : Measurable fun ω => x ω i := (measurable_pi_apply i).comp hx
  have hM : Measurable fun ω => (empiricalFiniteMeasure (x ω) : Measure α) :=
    measurable_coe_empiricalFiniteMeasure.comp hx
  rw [Measure.bind_apply hs hM.aemeasurable]
  simp_rw [empiricalFiniteMeasure_apply hs]
  have hi (i : ι) : Measurable fun ω => s.indicator (1 : α → ℝ≥0∞) (x ω i) :=
    (measurable_one.indicator hs).comp (hm i)
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hi i),
    lintegral_finsetSum _ fun i _ => hi i]
  have h (i : ι) : ∫⁻ ω, s.indicator (1 : α → ℝ≥0∞) (x ω i) ∂P = ν s := by
    rw [← lintegral_map (measurable_one.indicator hs) (hm i), hlaw i]
    simp [lintegral_indicator, hs]
  simp_rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp : (Fintype.card ι : ℝ≥0∞) ≠ 0) (ENNReal.natCast_ne_top _),
    one_mul]

/-- When singletons are measurable, the Lebesgue integral of any function against an empirical
measure is the average over the family; no measurability of the integrand is needed. -/
theorem lintegral_empiricalFiniteMeasure_of_measurableSingletonClass [MeasurableSingletonClass α]
    {x : ι → α} (g : α → ℝ≥0∞) :
    ∫⁻ y, g y ∂(empiricalFiniteMeasure x : Measure α) =
      (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, g (x i) := by
  simp [lintegral_finsetSum_measure, lintegral_dirac, Finset.mul_sum]

end MeasureTheory
