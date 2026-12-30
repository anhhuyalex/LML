/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.MargulisRusso
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.MeasureTheory.Integral.Entropy.Basic
import TauCeti.MeasureTheory.Integral.Entropy.Pi

/-!
# Edge isoperimetry from the subadditivity of the entropy

Let `P` be a product of probability measures `μ i` and let `A` be a measurable set. The entropy of
the indicator of `A` is `-P (A) log P (A)`, and the entropy is subadditive over the coordinates. So
`-P (A) log P (A)` is at most the sum over `i` of the means of `-q log q`, where `q` is the
`μ i`-probability of the section of `A` in the direction `i`.

For the random subset of a finite set `u` that contains each point with probability `p`, the
probability of a section is `0`, `p`, `1 - p` or `1`. This bounds the influences from below: a small
family has a large total influence. There is equality for the family of all sets that contain a
fixed subset of `u`.

## Main results

* `MeasureTheory.negMulLog_measureReal_pi_le`: the inequality for arbitrary products.
* `ProbabilityTheory.negMulLog_setBernoulli_real_le`: the inequality for random sets, with the
  positive and the negative influences.
* `IsUpperSet.negMulLog_setBernoulli_real_le`: the inequality for increasing families.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 4.11 and Corollary 4.12.
-/

public section

open Finset Function MeasureTheory Real unitInterval
open scoped ProbabilityTheory

/-- The entropy of an indicator. -/
private theorem entropy_indicator_one_eq_negMulLog {β : Type*} [MeasurableSpace β] (ν : Measure β)
    {B : Set β} (hB : MeasurableSet B) :
    Measure.entropy ν (B.indicator 1) = negMulLog (ν.real B) := by
  rw [Measure.entropy_indicator_one ν hB, negMulLog, neg_mul]

/-- **Edge isoperimetry in a product of probability spaces.** The function `-x log x` of the
probability of `A` is at most the sum over the coordinates of the means of `-x log x` of the
probabilities of the sections of `A`. -/
theorem MeasureTheory.negMulLog_measureReal_pi_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {A : Set (∀ i, α i)} (hA : MeasurableSet A) :
    negMulLog ((Measure.pi μ).real A) ≤
      ∑ i, ∫ x, negMulLog ((μ i).real {y | update x i y ∈ A}) ∂Measure.pi μ := by
  have hlog : (fun x ↦ A.indicator (1 : (∀ i, α i) → ℝ) x * log (A.indicator 1 x)) = 0 := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  have h := TauCeti.entropy_pi_le_sum_integral μ (f := A.indicator 1)
    (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    (measurable_one.indicator hA).aestronglyMeasurable (by rw [hlog]; exact integrable_zero _ _ _)
  rw [entropy_indicator_one_eq_negMulLog _ hA] at h
  refine h.trans_eq (sum_congr rfl fun i _ ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  exact (TauCeti.entropyAlong_def ..).trans
    (entropy_indicator_one_eq_negMulLog (μ i) (measurable_update x hA))

variable {ι : Type*} [Countable ι]

/-- **Edge isoperimetry for random sets.** The random set contains each point of `u` independently
with probability `p`. The influence of `i` on the family `S` is split into the probability that
adding `i` leads into `S` and the probability that it leads out of `S`. -/
theorem ProbabilityTheory.negMulLog_setBernoulli_real_le (u : Finset ι) (S : Set (Set ι)) (p : I) :
    negMulLog (setBer((u : Set ι), p).real S) ≤
      negMulLog p *
          ∑ i ∈ u, setBer((u : Set ι), p).real ({s | insert i s ∈ S} \ {s | s \ {i} ∈ S}) +
        negMulLog (1 - p) *
          ∑ i ∈ u, setBer((u : Set ι), p).real ({s | s \ {i} ∈ S} \ {s | insert i s ∈ S}) := by
  classical
  set μ := Measure.pi fun _ : u ↦ Ber(true, false, p)
  let g (q : u → Bool) : Set ι := Subtype.val '' {i | q i = true}
  have hreal (T : Set (Set ι)) : setBer((u : Set ι), p).real T = μ.real (g ⁻¹' T) := by
    rw [setBernoulli_real_eq_integral_pi, ← integral_indicator_one (.of_discrete : MeasurableSet _)]
    rfl
  have key := negMulLog_measureReal_pi_le (fun _ : u ↦ Ber(true, false, p))
    (A := g ⁻¹' S) .of_discrete
  rw [hreal]
  refine key.trans_eq ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_coe_sort u]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hreal, hreal, ← integral_indicator_one (.of_discrete : MeasurableSet _),
    ← integral_indicator_one (.of_discrete : MeasurableSet _)]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add .of_finite .of_finite]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  have h1 : g (update q i true) = insert (i : ι) (g q) := Set.image_val_setOfPred_update_true q i
  have h0 : g (update q i false) = g q \ {(i : ι)} := Set.image_val_setOfPred_update_false q i
  by_cases ha : insert (i : ι) (g q) ∈ S <;> by_cases hb : g q \ {(i : ι)} ∈ S <;>
    simp [h1, h0, ha, hb]

/-- **Edge isoperimetry for increasing families:** a family with a small probability has a large
total influence. -/
theorem IsUpperSet.negMulLog_setBernoulli_real_le {S : Set (Set ι)} (hS : IsUpperSet S)
    (u : Finset ι) (p : I) :
    negMulLog (setBer((u : Set ι), p).real S) ≤
      negMulLog p * ∑ i ∈ u, setBer((u : Set ι), p).real (ProbabilityTheory.pivotalSet S i) := by
  have h (i : ι) : {s | s \ {i} ∈ S} \ {s | insert i s ∈ S} = ∅ :=
    Set.sdiff_eq_empty.2 fun s hs ↦ hS (Set.sdiff_subset.trans (Set.subset_insert i s)) hs
  simpa only [h, measureReal_empty, sum_const_zero, mul_zero, add_zero, hS.pivotalSet_eq] using
    ProbabilityTheory.negMulLog_setBernoulli_real_le u S p
