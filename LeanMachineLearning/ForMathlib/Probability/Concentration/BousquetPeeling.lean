/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.Probability.Concentration.Bousquet
import LeanMachineLearning.ForMathlib.Probability.Moments.SupremumOfBoundedSums
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Peeling for suprema of sums of independent variables

Let the index set of a supremum `sup_s ∑ i, f s i (x i)` be divided into `K` blocks. If the supremum
over each block has mean at most `m`, then the supremum over all indices has mean at most
`m + √(2 (v + 2 b m) log K) + (b / 3) log K`, where `b` bounds the terms and `v` bounds the sums of
their mean squares. By Bousquet's inequality the supremum over each block has sub-gamma deviations
from its mean, and the expected maximum of `K` such deviations is of order `√(log K)`.

## Main results

* `ProbabilityTheory.integral_le_add_of_forall_le_of_hasSubgammaMGF`: the mean of a maximum of
  variables with sub-gamma deviations from their means.
* `ProbabilityTheory.integral_iSup_sum_le_of_blocks`: the peeling bound.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 12.5, Corollary 2.6 and the hint to Exercise 13.40.
-/

public section

open MeasureTheory Set TauCeti Real
open scoped NNReal

namespace ProbabilityTheory

/-- **The mean of a maximum of variables with sub-gamma fluctuations.** If one of finitely many
variables `W j`, each with mean at most `m` and with sub-gamma deviations from its mean, is at least
`Z` almost surely, then `𝔼 Z ≤ m + √(2 v log #J) + c log #J`. The `W j` may be dependent. -/
theorem integral_le_add_of_forall_le_of_hasSubgammaMGF {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {J : Finset κ} (hJ : J.Nonempty) {W : κ → Ω → ℝ}
    {Z : Ω → ℝ} {m : ℝ} {v c : ℝ≥0} (hW : ∀ j ∈ J, Integrable (W j) μ)
    (hm : ∀ j ∈ J, ∫ x, W j x ∂μ ≤ m)
    (hG : ∀ j ∈ J, HasSubgammaMGF (fun x ↦ W j x - ∫ y, W j y ∂μ) v c μ)
    (hZ : Integrable Z μ) (h : ∀ᵐ x ∂μ, ∃ j ∈ J, Z x ≤ W j x) :
    ∫ x, Z x ∂μ ≤ m + (√(2 * v * log J.card) + c * log J.card) := by
  have hsup : Integrable (fun x ↦ J.sup' hJ fun j ↦ W j x - ∫ y, W j y ∂μ) μ := by
    have h1 (j : κ) (hj : j ∈ J) : Integrable (fun x ↦ W j x - ∫ y, W j y ∂μ) μ :=
      (hW j hj).sub (integrable_const _)
    exact integrable_finset_sup' hJ h1
  have hmono := integral_mono_ae hZ ((integrable_const m).add hsup) (h.mono fun x ⟨j, hj, hx⟩ ↦ by
    have h2 := Finset.le_sup' (fun j ↦ W j x - ∫ y, W j y ∂μ) hj
    change Z x ≤ m + _
    linarith only [hx, h2, hm j hj])
  refine hmono.trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hsup, integral_const, probReal_univ, one_smul]
  exact add_le_add_right (HasSubgammaMGF.integral_sup'_le hJ hG) _

variable {ι S κ : Type*} [Fintype ι] [Countable S] [Nonempty S] [Fintype κ]
  {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {P : ∀ i, Measure (β i)}
  [∀ i, IsProbabilityMeasure (P i)] {f : S → ∀ i, β i → ℝ}

/-- **Peeling.** Let the index set of a supremum of sums of independent variables be split into
finitely many blocks, and let the supremum over each block have mean at most `m`. The terms are at
most `b`, have nonnegative means, and have mean squares at most `v / n`. Then the full supremum
exceeds `m` in mean by at most `√(2 (v + 2 b m) log K) + (b / 3) log K`, for `K` blocks. Only the
logarithm of the number of blocks enters, since each supremum concentrates by Bousquet's
inequality. -/
theorem integral_iSup_sum_le_of_blocks (hfm : ∀ s i, Measurable (f s i))
    (hmean : ∀ s i, 0 ≤ ∫ x, f s i x ∂P i) {b : ℝ≥0} (hb : 0 < b)
    (hle : ∀ i, ∀ᵐ x ∂P i, ∀ s, f s i x ≤ b) (hL : ∀ s i, MemLp (f s i) 2 (P i)) {v : ℝ≥0}
    (hv : ∀ s i, Fintype.card ι * ∫ x, f s i x ^ 2 ∂P i ≤ v) (k : S → κ) {m : ℝ≥0}
    (hm : ∀ j, ∫ x, ⨆ s : {s // k s = j}, ∑ i, f s i (x i) ∂Measure.pi P ≤ m) :
    ∫ x, ⨆ s, ∑ i, f s i (x i) ∂Measure.pi P ≤
      m + (√(2 * (v + 2 * b * m) * log (Fintype.card κ)) + b / 3 * log (Fintype.card κ)) := by
  classical
  set J : Finset κ := {j | ∃ s, k s = j}
  have hJ (s : S) : k s ∈ J := by simp [J]
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hJne : J.Nonempty := ⟨k s₀, hJ _⟩
  have hsub (j : κ) (hj : j ∈ J) : Nonempty {s // k s = j} := by
    obtain ⟨s, hs⟩ := (Finset.mem_filter.1 hj).2
    exact ⟨s, hs⟩
  have h := integral_le_add_of_forall_le_of_hasSubgammaMGF (μ := Measure.pi P) hJne
    (W := fun j x ↦ ⨆ s : {s // k s = j}, ∑ i, f s i (x i)) (m := m) (v := v + 2 * b * m)
    (c := b / 3) (fun j hj ↦ ?_) (fun j _ ↦ hm j) (fun j hj ↦ ?_)
    (integrable_and_integral_iSup_sum_nonneg (b := fun _ ↦ (b : ℝ)) hfm hle hmean
      fun s i ↦ (hL s i).integrable one_le_two).1 ?_
  · refine h.trans ?_
    have hc : log J.card ≤ log (Fintype.card κ) := log_le_log
      (by exact_mod_cast hJne.card_pos) (by exact_mod_cast Finset.card_le_univ J)
    push_cast
    gcongr
  · have := hsub j hj
    exact (integrable_and_integral_iSup_sum_nonneg (f := fun s : {s // k s = j} ↦ f s.val)
      (b := fun _ ↦ (b : ℝ)) (fun s ↦ hfm s.val)
      (fun i ↦ (hle i).mono fun x hx s ↦ hx s.val) (fun s ↦ hmean s.val)
      fun s i ↦ (hL s.val i).integrable one_le_two).1
  · have := hsub j hj
    refine (hasSubgammaMGF_iSup_sum_sub_integral (f := fun s : {s // k s = j} ↦ f s.val)
      (fun s ↦ hfm s.val)
      (fun s ↦ hmean s.val) hb (fun i ↦ (hle i).mono fun x hx s ↦ hx s.val)
      (fun s ↦ hL s.val) fun s ↦ hv s.val).mono ?_ le_rfl
    exact add_le_add_right (mul_le_mul_right (Real.toNNReal_le_iff_le_coe.2 (hm j)) _) _
  · filter_upwards [Measure.ae_pi_of_ae hle] with x hx
    obtain ⟨j, hj, hmax⟩ := J.exists_mem_eq_sup' hJne
      fun j ↦ ⨆ s : {s // k s = j}, ∑ i, f s i (x i)
    refine ⟨j, hj, ciSup_le fun s ↦ ?_⟩
    have h1 : ∑ i, f s i (x i) ≤ ⨆ r : {r // k r = k s}, ∑ i, f r i (x i) :=
      le_ciSup (f := fun r : {r // k r = k s} ↦ ∑ i, f r i (x i))
        ⟨∑ _ : ι, (b : ℝ), forall_mem_range.2 fun r ↦ Finset.sum_le_sum fun i _ ↦ hx i r.val⟩
        ⟨s, rfl⟩
    exact h1.trans ((Finset.le_sup' (fun j ↦ ⨆ s : {s // k s = j}, ∑ i, f s i (x i))
      (hJ s)).trans_eq hmax)

end ProbabilityTheory
