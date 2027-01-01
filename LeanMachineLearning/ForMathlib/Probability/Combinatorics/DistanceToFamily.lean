/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.MargulisRusso
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
import LeanMachineLearning.ForMathlib.Probability.Moments.CoordinateCovariance
import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.RealSupBounds

/-!
# The mean distance of a random set to a family of sets

Let `ℙ_p` be the law of the random subset of a finite set `u` which contains each point
independently with probability `p`, and let `S` be a family of sets. If a function `d` vanishes on
`S` and changes by at most `1` when one point is added or removed, then
`ℙ_p(S) 𝔼 d ≤ p (1 - p) ∑ ℙ_p(i is pivotal)`. An example for `d` is the least number of points that
have to be added or removed to reach `S`. For `p = 1 / 2` and the family of the sets that contain
`k` given points there is equality.

## Main results

* `ProbabilityTheory.setBernoulli_real_mul_integral_le_sum_pivotalSet`: the inequality.
* `ProbabilityTheory.setBernoulli_real_mul_integral_iInf_ncard_symmDiff_le`: the case of the
  distance to the family.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 9.12.
* M. Talagrand, *Concentration and influences*, Israel J. Math. 111 (1999), 275--284.
-/

public section

open Finset Function MeasureTheory unitInterval
open scoped symmDiff

namespace ProbabilityTheory

variable {ι : Type*} [Countable ι]

/-- The mean change of the indicator of a family when the point `i` is resampled. -/
private theorem integral_integral_abs_indicator_sub_update [DecidableEq ι] (u : Finset ι)
    (S : Set (Set ι)) (p : I) (i : u) :
    let f : (u → Bool) → ℝ := fun q ↦ S.indicator 1 (Subtype.val '' {j | q j = true})
    ∫ q, ∫ t, |f q - f (update q i t)| ∂Ber(true, false, p)
        ∂Measure.pi (fun _ ↦ Ber(true, false, p)) =
      2 * (p * (1 - p)) * setBer((u : Set ι), p).real (pivotalSet S i) := by
  intro f
  rw [integral_pi_eq_integral_update (fun _ ↦ Ber(true, false, p)) i Integrable.of_finite,
    setBernoulli_real_eq_integral_pi, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  have h : |f (update q i true) - f (update q i false)| =
      (pivotalSet S (i : ι)).indicator 1 (Subtype.val '' {j | q j = true}) := by
    simp only [f, Set.image_val_setOfPred_update_true, Set.image_val_setOfPred_update_false]
    by_cases h1 : insert (i : ι) (Subtype.val '' {j | q j = true}) ∈ S <;>
      by_cases h0 : Subtype.val '' {j | q j = true} \ {(i : ι)} ∈ S <;> simp [h1, h0]
  simp only [update_idem, integral_bernoulliMeasure, smul_eq_mul, sub_self, abs_zero, ← h]
  rw [abs_sub_comm (f (update q i false))]
  ring

/-- **The mean distance to a family of sets** (Boucheron, Lugosi and Massart, Exercise 9.12, there
for `p = 1 / 2` and with twice the constant): let `d` vanish on the family `S`, and let adding or
removing one point change `d` by at most `1`. Then the mean of `d` times the probability of `S` is
at most `p (1 - p)` times the sum of the influences. -/
theorem setBernoulli_real_mul_integral_le_sum_pivotalSet (u : Finset ι) (S : Set (Set ι)) (p : I)
    {d : Set ι → ℝ} (hdS : ∀ s ∈ S, d s = 0)
    (hd : ∀ i ∈ u, ∀ s, |d (insert i s) - d (s \ {i})| ≤ 1) :
    setBer((u : Set ι), p).real S * ∫ s, d s ∂setBer((u : Set ι), p) ≤
      p * (1 - p) * ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i) := by
  classical
  have h := measureReal_mul_integral_le_half_sum (fun _ : u ↦ Ber(true, false, p)) (c := 1)
    (A := {q | Subtype.val '' {j | q j = true} ∈ S})
    (Set.toFinite _).measurableSet.nullMeasurableSet
    (d := fun q ↦ d (Subtype.val '' {j | q j = true})) .of_discrete (fun q hq ↦ hdS _ hq)
    fun i q t ↦ ?_
  · have h1 := integral_integral_abs_indicator_sub_update u S p
    rw [integral_setBernoulli, setBernoulli_real_eq_integral_pi u S p, ← sum_coe_sort u]
    rw [← integral_indicator_one (Set.toFinite _).measurableSet] at h
    refine h.trans_eq ?_
    simp only [Pi.one_apply, one_mul]
    refine (congrArg (· / 2) (sum_congr rfl fun i _ ↦ h1 i)).trans ?_
    rw [← mul_sum]
    ring
  · have h1 (b : Bool) : d (Subtype.val '' {j | update q i b j = true}) =
        if b then d (insert (i : ι) (Subtype.val '' {j | q j = true}))
          else d (Subtype.val '' {j | q j = true} \ {(i : ι)}) := by
      cases b
      · simp [Set.image_val_setOfPred_update_false]
      · simp [Set.image_val_setOfPred_update_true]
    have h2 := hd i i.property (Subtype.val '' {j | q j = true})
    have h3 := h1 (q i)
    rw [update_eq_self] at h3
    simp only [h1, h3, Pi.one_apply]
    cases q i <;> cases t <;> simp [h2, abs_sub_comm (d (_ \ _))]

/-- **The mean number of changes that lead into a family** (Boucheron, Lugosi and Massart,
Exercise 9.12, there for `p = 1 / 2` and with twice the constant): the case of
`setBernoulli_real_mul_integral_le_sum_pivotalSet` in which `d s` is the least number of points of
`u` in which `s` differs from a member of `S`. -/
theorem setBernoulli_real_mul_integral_iInf_ncard_symmDiff_le (u : Finset ι) (S : Set (Set ι))
    (p : I) :
    setBer((u : Set ι), p).real S *
        ∫ s, ⨅ t : S, (((s ∆ t) ∩ u : Set ι).ncard : ℝ) ∂setBer((u : Set ι), p) ≤
      p * (1 - p) * ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i) := by
  have hb (s : Set ι) : BddBelow (Set.range fun t : S ↦ (((s ∆ t) ∩ u : Set ι).ncard : ℝ)) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; positivity⟩
  refine setBernoulli_real_mul_integral_le_sum_pivotalSet u S p (fun s hs ↦ ?_) fun i _ s ↦ ?_
  · refine le_antisymm ((ciInf_le (hb s) ⟨s, hs⟩).trans_eq (by simp)) ?_
    exact Real.iInf_nonneg fun t ↦ by positivity
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have := hS.to_subtype
  have key {s s' : Set ι} (h : s ⊆ insert i s') (h' : s' ⊆ insert i s) (t : Set ι) :
      ((s ∆ t) ∩ u : Set ι).ncard ≤ ((s' ∆ t) ∩ u : Set ι).ncard + 1 := by
    have hfin : ((s' ∆ t) ∩ u : Set ι).Finite := u.finite_toSet.inter_of_right _
    refine (Set.ncard_le_ncard (fun j hj ↦ ?_) (hfin.insert i)).trans (Set.ncard_insert_le i _)
    have h1 := @h j
    have h2 := @h' j
    simp only [Set.mem_inter_iff, Set.mem_symmDiff, Set.mem_insert_iff] at hj h1 h2 ⊢
    tauto
  have h1 : insert i s ⊆ insert i (s \ {i}) := by simp
  have h2 : s \ {i} ⊆ insert i (insert i s) := fun j hj ↦ .inr (.inr hj.1)
  refine abs_iInf_sub_iInf_le fun t ↦ abs_sub_le_iff.2 ⟨?_, ?_⟩
  · exact sub_le_iff_le_add'.2 (mod_cast key h1 h2 t)
  · exact sub_le_iff_le_add'.2 (mod_cast key h2 h1 t)

end ProbabilityTheory
