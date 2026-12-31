/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.MargulisRusso
import LeanMachineLearning.ForMathlib.Probability.Distributions.SetBernoulli

/-!
# The tribes function

The points of `κ × ν` are the members of `|κ|` tribes with `|ν|` members each. A set of points
belongs to the family `ProbabilityTheory.tribes κ ν` if it contains a whole tribe. This is an
increasing family, invariant under a transitive family of permutations. For the random set which
contains each point independently with probability `p`, the tribes are independent, so the family
has the probability `1 - (1 - p ^ |ν|) ^ |κ|`. Its derivative in `p` is the sum of the influences.

## Main results

* `ProbabilityTheory.setBernoulli_real_tribes`: the probability of the family.
* `ProbabilityTheory.exists_perm_image_mem_tribes_iff`: the symmetries.
* `ProbabilityTheory.sum_pivotalSet_tribes`: the sum of the influences.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problems 8.9(c) and
  8.10(c).
-/

public section

open Finset Function MeasureTheory unitInterval

namespace ProbabilityTheory

variable {κ ν : Type*}

variable (κ ν) in
/-- The sets of points of `κ × ν` which contain one of the tribes `{i} × ν`. -/
def tribes : Set (Set (κ × ν)) :=
  {s | ∃ i, ∀ j, (i, j) ∈ s}

@[simp]
theorem mem_tribes {s : Set (κ × ν)} : s ∈ tribes κ ν ↔ ∃ i, ∀ j, (i, j) ∈ s :=
  Iff.rfl

theorem isUpperSet_tribes : IsUpperSet (tribes κ ν) :=
  fun _ _ hst ⟨i, hi⟩ => ⟨i, fun j => hst (hi j)⟩

/-- **The symmetries of the tribes** (van Handel, Problem 8.9(c)): every point is moved to every
other point by a permutation which preserves the family. -/
theorem exists_perm_image_mem_tribes_iff (x y : κ × ν) :
    ∃ e : Equiv.Perm (κ × ν), e x = y ∧ ∀ s, e '' s ∈ tribes κ ν ↔ s ∈ tribes κ ν := by
  classical
  refine ⟨(Equiv.swap x.1 y.1).prodCongr (Equiv.swap x.2 y.2),
    Prod.ext (Equiv.swap_apply_left _ _) (Equiv.swap_apply_left _ _), fun s => ?_⟩
  simp only [mem_tribes, Set.mem_image_equiv]
  change (∃ i, ∀ j, (Equiv.swap x.1 y.1 i, Equiv.swap x.2 y.2 j) ∈ s) ↔ _
  exact ((Equiv.swap x.1 y.1).exists_congr_right
    (q := fun i => ∀ j, (i, Equiv.swap x.2 y.2 j) ∈ s)).trans
      (exists_congr fun i => (Equiv.swap x.2 y.2).forall_congr_right (q := fun j => (i, j) ∈ s))

variable [Fintype κ] [Fintype ν]

/-- **The probability that a tribe is unanimous.** -/
theorem setBernoulli_real_tribes (p : I) :
    setBer(Set.univ, p).real (tribes κ ν) =
      1 - (1 - (p : ℝ) ^ Fintype.card ν) ^ Fintype.card κ := by
  have h := setBernoulli_real_setOf_exists_subset (u := Set.univ)
    (F := fun i : κ => (Finset.univ : Finset ν).map (Embedding.sectR i ν))
    (fun _ => Set.subset_univ _) (fun i j hij => ?_) p
  · simp only [card_map, card_univ, prod_const] at h
    rw [← h]
    congr 1
    ext s
    simp [Set.subset_def]
  · refine Finset.disjoint_left.2 fun x hx hx' => hij ?_
    simp only [mem_map, mem_univ, true_and, Embedding.sectR_apply] at hx hx'
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, h⟩ := hx'
    exact (congrArg Prod.fst h).symm

/-- **The influences of the tribes function**: their sum is the derivative of the probability. All
influences are equal, so each of them is `p ^ (|ν| - 1) * (1 - p ^ |ν|) ^ (|κ| - 1)`. -/
theorem sum_pivotalSet_tribes (p : I) :
    ∑ x, setBer(Set.univ, p).real (pivotalSet (tribes κ ν) x) =
      Fintype.card κ * (1 - (p : ℝ) ^ Fintype.card ν) ^ (Fintype.card κ - 1) *
        (Fintype.card ν * (p : ℝ) ^ (Fintype.card ν - 1)) := by
  have h1 := isUpperSet_tribes.hasDerivWithinAt_setBernoulli_real (univ : Finset (κ × ν)) p
  rw [coe_univ] at h1
  have h2 := ((((hasDerivAt_id (p : ℝ)).pow (Fintype.card ν)).const_sub 1).pow
    (Fintype.card κ)).const_sub 1
  have h3 := h2.hasDerivWithinAt (s := Set.Icc 0 1)
  have h4 := h1.congr_of_eventuallyEq (f₁ := 1 - (1 - id ^ Fintype.card ν) ^ Fintype.card κ) ?_ ?_
  · rw [(uniqueDiffOn_Icc_zero_one _ p.property).eq_deriv _ h4 h3]
    simp
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [setBernoulli_real_tribes, Set.projIcc_of_mem _ ht]
    simp
  · rw [setBernoulli_real_tribes, Set.projIcc_val]
    simp

end ProbabilityTheory
