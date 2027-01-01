/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.ENatENNReal
public import TauCeti.Combinatorics.SetFamily.VCDimSet
import LeanMachineLearning.ForMathlib.Data.Finset.MaximalPairwise
import LeanMachineLearning.ForMathlib.Probability.PiHitting
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Combinatorics.SetFamily.Shatter

/-!
# The traces of a VC class on a sample

A class of VC dimension at most `d` has at most `(e r / d) ^ d` traces on `r ≥ d` points. If
finitely many sets have pairwise distances at least `ε` in `L²(μ)`, for a probability measure `μ`,
then suitable `r > 2 ε ^ (-2) log m` points, where `m` is the number of the sets, give these sets
distinct traces.

The bounds for the packing and covering numbers of a VC class are in
`Combinatorics/VCDimCovering.lean`.

## Main results

* `Set.card_traceFinset_le_of_vcDimSet_le`: the Sauer–Shelah lemma for the traces on a finite set.
* `Set.encard_image_preimage_le_of_vcDimSet_le`: the same for a sample with repeated points.
* `Set.exists_forall_exists_mem_symmDiff_of_separated`: a sample which distinguishes separated
  sets.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.6(a), (b).
-/

public section

open Finset MeasureTheory Real
open scoped ENNReal

namespace Set

variable {X : Type*} {C : Set (Set X)} {d : ℕ}

/-- **The Sauer–Shelah lemma for traces**: a class of VC dimension at most `d` has at most
`(e r / d) ^ d` traces on a set of at most `r ≥ d` points. -/
theorem card_traceFinset_le_of_vcDimSet_le (hvc : C.vcDimSet ≤ d) {I : Finset X} {r : ℕ}
    (hI : #I ≤ r) (hdr : d ≤ r) : (#(C.traceFinset I) : ℝ) ≤ (exp 1 / d * r) ^ d := by
  classical
  have hd : (C.traceFinset I).vcDim ≤ d :=
    Nat.cast_le.1 ((vcDim_traceFinset_le C I).trans hvc)
  refine le_trans ?_ (sum_choose_le_exp_pow hdr)
  have h := (card_le_card_shatterer (C.traceFinset I)).trans
    (card_shatterer_le_sum_vcDim_of_forall_subset fun t ht ↦ (mem_traceFinset.1 ht).1)
  refine (Nat.cast_le.2 (h.trans ((sum_le_sum_of_subset fun k hk ↦ ?_).trans
    (sum_le_sum fun k _ ↦ Nat.choose_le_choose k hI)))).trans_eq (Nat.cast_sum _ _)
  exact Finset.mem_range.2 (Nat.lt_succ_of_le ((Finset.mem_Iic.1 hk).trans hd))

/-- The traces `z ⁻¹' A` of a class on a sample `z`, which can have repeated points, are not more
than the traces on the set of the sample points. -/
theorem encard_image_preimage_le_card_traceFinset {κ : Type*} [Fintype κ] [DecidableEq X]
    (C : Set (Set X)) (z : κ → X) :
    ((fun A : Set X ↦ z ⁻¹' A) '' C).encard ≤ (C.traceFinset (Finset.univ.image z)).card := by
  classical
  rw [← encard_coe_eq_coe_finsetCard]
  refine le_trans (encard_le_encard ?_) (encard_image_le (fun t : Finset X ↦ z ⁻¹' t) _)
  rintro _ ⟨A, hA, rfl⟩
  refine ⟨(Finset.univ.image z).filter (· ∈ A), ?_, ?_⟩
  · exact mem_traceFinset.2 ⟨Finset.filter_subset _ _, A, hA, fun x hx ↦ by simp [hx]⟩
  · ext k
    simp

/-- **The Sauer–Shelah lemma for samples**: a class of VC dimension at most `d` has at most
`(e n / d) ^ d` traces on a sample of `n ≥ d` points. -/
theorem encard_image_preimage_le_of_vcDimSet_le {κ : Type*} [Fintype κ]
    (hvc : C.vcDimSet ≤ d) (hd : d ≤ Fintype.card κ) (z : κ → X) :
    (((fun A : Set X ↦ z ⁻¹' A) '' C).encard : ℝ≥0∞) ≤
      ENNReal.ofReal ((exp 1 / d * Fintype.card κ) ^ d) := by
  classical
  refine (ENat.toENNReal_le.2 (encard_image_preimage_le_card_traceFinset C z)).trans ?_
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (card_traceFinset_le_of_vcDimSet_le hvc
    (Finset.card_image_le.trans_eq Finset.card_univ) hd)

/-- Sets whose pairwise symmetric differences meet a finite set have distinct traces on it, so the
Sauer–Shelah lemma bounds their number. -/
theorem card_le_of_vcDimSet_le_of_forall_exists_mem_symmDiff (hvc : C.vcDimSet ≤ d)
    {G : Finset (Set X)} (hG : (G : Set (Set X)) ⊆ C) {r : ℕ} (hdr : d ≤ r) {x : Fin r → X}
    (hx : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → ∃ k, x k ∈ symmDiff A B) :
    (#G : ℝ) ≤ (exp 1 / d * r) ^ d := by
  classical
  let I : Finset X := Finset.univ.image x
  refine le_trans (Nat.cast_le.2 ?_) (card_traceFinset_le_of_vcDimSet_le hvc (I := I)
    (card_image_le.trans_eq (card_fin r)) hdr)
  refine card_le_card_of_injOn (fun A ↦ I.filter (· ∈ A)) (fun A hA ↦ ?_) fun A hA B hB hAB ↦ ?_
  · exact mem_traceFinset.2 ⟨filter_subset _ _, A, hG hA, fun x hx ↦ by simp [hx]⟩
  · by_contra hne
    obtain ⟨k, hk⟩ := hx A hA B hB hne
    have h : x k ∈ A ↔ x k ∈ B := by simpa [I] using Finset.ext_iff.1 hAB (x k)
    simp [mem_symmDiff, h] at hk

variable {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ] {ε : ℝ}

/-- **Distinct traces on a sample** (van Handel, Problem 7.6(b)). If finitely many sets have
pairwise distances at least `ε` in `L²(μ)`, then `r > 2 ε ^ (-2) log #G` suitable points distinguish
them. -/
theorem exists_forall_exists_mem_symmDiff_of_separated (hε : 0 < ε) (hε1 : ε ≤ 1)
    {G : Finset (Set X)} (hm : ∀ A ∈ G, NullMeasurableSet A μ)
    (hsep : (G : Set (Set X)).Pairwise fun A B ↦ ε ^ 2 ≤ μ.real (symmDiff A B)) {r : ℕ}
    (hr : 2 * log #G < r * ε ^ 2) :
    ∃ x : Fin r → X, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → ∃ k, x k ∈ symmDiff A B := by
  rcases G.eq_empty_or_nonempty with rfl | hne
  · have hr0 : r ≠ 0 := fun h ↦ by simp [h] at hr
    have : Nonempty X := nonempty_of_isProbabilityMeasure μ
    exact ⟨fun _ ↦ Classical.arbitrary X, by simp⟩
  have hG1 : (0 : ℝ) < #G := by exact_mod_cast hne.card_pos
  have h1 : (1 - ε ^ 2) ^ r ≤ exp (-(r * ε ^ 2)) := by
    rw [← mul_neg, exp_natCast_mul]
    exact pow_le_pow_left₀ (sub_nonneg.2 (pow_le_one₀ hε.le hε1)) (one_sub_le_exp_neg _) _
  have h2 : (#G.offDiag : ℝ) ≤ exp (2 * log #G) := by
    rw [two_mul, exp_add, exp_log hG1, Finset.offDiag_card]
    exact_mod_cast Nat.sub_le _ _
  have h3 : #G.offDiag * (1 - ε ^ 2) ^ r < 1 := by
    refine (mul_le_mul h2 h1 (pow_nonneg (sub_nonneg.2 (pow_le_one₀ hε.le hε1)) _)
      (exp_nonneg _)).trans_lt ?_
    rw [← exp_add, exp_lt_one_iff]
    linarith
  have h4 : ∑ p ∈ G.offDiag, ∏ _k : Fin r, μ.real (symmDiff p.1 p.2)ᶜ ≤
      #G.offDiag * (1 - ε ^ 2) ^ r := by
    refine (sum_le_card_nsmul _ _ _ fun p hp ↦ ?_).trans_eq (nsmul_eq_mul _ _)
    obtain ⟨hA, hB, hAB⟩ := Finset.mem_offDiag.1 hp
    have hD : NullMeasurableSet (symmDiff p.1 p.2) μ :=
      ((hm _ hA).diff (hm _ hB)).union ((hm _ hB).diff (hm _ hA))
    rw [prod_const, card_fin, probReal_compl_eq_one_sub₀ hD]
    exact pow_le_pow_left₀ (sub_nonneg.2 measureReal_le_one) (by linarith [hsep hA hB hAB]) _
  obtain ⟨x, hx⟩ := exists_forall_exists_mem_of_sum_prod_lt_one _ (h4.trans_lt h3)
  exact ⟨x, fun A hA B hB hAB ↦ hx (A, B) (Finset.mem_offDiag.2 ⟨hA, hB, hAB⟩)⟩

end Set
