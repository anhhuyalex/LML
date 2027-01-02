/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.UnionBound
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# A union bound with two independent rounds

Finitely many candidates have to survive two independent rounds of elimination. A union bound over
all candidates can be too large. If few candidates are left after the first round, a union bound
over these is enough for the second round.

## Main results

* `MeasureTheory.measureReal_prod_exists_mem_and_mem_le`: the probability that some candidate
  survives both rounds.
-/

public section

open Set

namespace MeasureTheory

/-- **Two independent rounds of elimination.** There are finitely many candidates `x`. The candidate
`x` survives the first round on the event `A x` and the second, independent round on the event
`B x`, which has probability at most `p`. Then the probability that some candidate survives both
rounds is at most `K * p` plus the probability that more than `K` candidates survive the first. -/
theorem measureReal_prod_exists_mem_and_mem_le {Ω₁ Ω₂ X : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [Finite X] {A : X → Set Ω₁} {B : X → Set Ω₂}
    (hA : ∀ x, MeasurableSet (A x)) (hB : ∀ x, MeasurableSet (B x)) {p K : ℝ} (hp : 0 ≤ p)
    (hK : 0 ≤ K) (hBp : ∀ x, ν.real (B x) ≤ p) :
    (μ.prod ν).real {ω | ∃ x, ω.1 ∈ A x ∧ ω.2 ∈ B x} ≤
      μ.real {ω | K < Nat.card {x // ω ∈ A x}} + K * p := by
  classical
  have := Fintype.ofFinite X
  have hS : MeasurableSet {ω : Ω₁ × Ω₂ | ∃ x, ω.1 ∈ A x ∧ ω.2 ∈ B x} := by
    simp only [ofPred_exists]
    exact .iUnion fun x => (measurable_fst (hA x)).inter (measurable_snd (hB x))
  have hN : Measurable fun ω => (Nat.card {x // ω ∈ A x} : ℝ) := by
    simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.measurable_fun_sum _ fun x _ => .ite (hA x) measurable_const measurable_const
  have hD : MeasurableSet {ω | K < (Nat.card {x // ω ∈ A x} : ℝ)} :=
    measurableSet_lt measurable_const hN
  -- the second round for the candidates that are left
  have h1 (ω : Ω₁) : ν.real (Prod.mk ω ⁻¹' {ω : Ω₁ × Ω₂ | ∃ x, ω.1 ∈ A x ∧ ω.2 ∈ B x}) ≤
      {ω | K < (Nat.card {x // ω ∈ A x} : ℝ)}.indicator (fun _ => 1) ω + K * p := by
    by_cases h : K < (Nat.card {x // ω ∈ A x} : ℝ)
    · rw [indicator_of_mem h]
      exact measureReal_le_one.trans (le_add_of_nonneg_right (mul_nonneg hK hp))
    · rw [indicator_of_notMem h, zero_add]
      refine (measureReal_le_card_mul_of_forall_exists (Finset.univ.filter fun x => ω ∈ A x)
        (t := B) (c := p) (fun ω' h1 => ?_) fun x _ => hBp x).trans
          (mul_le_mul_of_nonneg_right ?_ hp)
      · obtain ⟨x, h1, h2⟩ := h1
        exact ⟨x, by simpa using h1, h2⟩
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact not_lt.1 h
  rw [← integral_measureReal_prodMk_left hS (measure_ne_top _ _)]
  have hi : Integrable ({ω | K < (Nat.card {x // ω ∈ A x} : ℝ)}.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const _).indicator hD
  refine (integral_mono_of_nonneg (.of_forall fun _ => measureReal_nonneg)
    (hi.fun_add (integrable_const (K * p))) (.of_forall h1)).trans_eq ?_
  rw [integral_add hi (integrable_const _), integral_indicator_const _ hD]
  simp

end MeasureTheory
