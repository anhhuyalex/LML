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
# Covering numbers of a VC class with exponent close to twice the dimension

Let `C` be a class of measurable sets of VC dimension at most `d`, and let `μ` be a probability
measure. For every `δ > 0`, the class has an `ε`-net in `L²(μ)` with at most
`(2 √(1 + 2 / δ) / ε) ^ ((2 + δ) d)` elements.

If the sets of a finite subclass have pairwise distance at least `ε` in `L²(μ)`, their pairwise
symmetric differences have measure at least `ε ^ 2`, and a random sample of size
`2 ε ^ (-2) log m`, where `m` is the number of the sets, meets all these differences with positive
probability. Then the sets have distinct traces on the sample, and the Sauer–Shelah lemma bounds
the number of traces. Only the distinctness of the traces is needed here; the extraction for
classes of functions keeps the distances, needs a sample of order `ε ^ (-4) log m`, and gives a
larger exponent (`FunctionClass.exists_finset_cover_of_shatters_card_le`).

## Main results

* `Set.card_traceFinset_le_of_vcDimSet_le`: the Sauer–Shelah lemma for the traces on a finite set.
* `Set.encard_image_preimage_le_of_vcDimSet_le`: the same for a sample with repeated points.
* `Set.exists_forall_exists_mem_symmDiff_of_separated`: a sample which distinguishes separated
  sets.
* `Set.log_card_le_of_vcDimSet_le_of_separated`: packing numbers.
* `Set.exists_finset_cover_of_vcDimSet_le`: covering numbers.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Theorem 7.16 and
  Problem 7.6(a)–(c).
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

/-- The inequality which the packing argument gives for the logarithm `l` of the packing number,
divided by the dimension, is solved with the exponent `2 + δ`. -/
private lemma le_of_le_one_add_log {ε δ l : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hl : 0 ≤ l) (h : l ≤ 1 + log (1 + 2 * l / ε ^ 2)) :
    l ≤ (2 + δ) * log (2 * √(1 + 2 / δ) / ε) := by
  have h1 : log (1 + 2 * l / ε ^ 2) ≤ log (1 + 2 * l) - 2 * log ε := by
    have hle : 1 + 2 * l / ε ^ 2 ≤ (1 + 2 * l) / ε ^ 2 := by
      rw [add_div]
      gcongr
      exact (one_le_div (by positivity)).2 (pow_le_one₀ hε.le hε1)
    refine (log_le_log (by positivity) hle).trans_eq ?_
    rw [log_div (by positivity) (by positivity), log_pow, Nat.cast_ofNat]
  have hη : 0 < δ / (2 * (2 + δ)) := by positivity
  have h2 := log_le_sub_one_of_pos (mul_pos hη (by positivity : 0 < 1 + 2 * l))
  rw [log_mul hη.ne' (by positivity)] at h2
  have h3 : log (δ / (2 * (2 + δ))) = -(log 2 + log (1 + 2 / δ)) := by
    rw [← log_mul (by positivity) (by positivity), ← log_inv]
    congr 1
    field_simp
    ring
  have h4 : log (2 * √(1 + 2 / δ) / ε) = log 2 + log (1 + 2 / δ) / 2 - log ε := by
    rw [log_div (by positivity) hε.ne', log_mul (by positivity) (by positivity),
      log_sqrt (by positivity)]
  have h5 : δ / (2 * (2 + δ)) ≤ log 2 :=
    ((div_le_iff₀ (by positivity)).2 (by linarith)).trans (by linarith [log_two_gt_d9] :
      (1 / 2 : ℝ) ≤ log 2)
  have h6 : l * (2 / (2 + δ)) ≤ 2 * log 2 + log (1 + 2 / δ) - 2 * log ε := by
    have : l * (2 / (2 + δ)) = l - δ / (2 * (2 + δ)) * (2 * l) := by
      field_simp
      ring
    linarith
  rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h6
  rw [h4]
  linarith

variable {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ] {ε δ : ℝ}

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

/-- The bound for the logarithm of the covering number is not negative. -/
private lemma log_const_nonneg (hε : 0 < ε) (hε2 : ε ≤ 2) (hδ : 0 < δ) (d : ℕ) :
    0 ≤ (2 + δ) * d * log (2 * √(1 + 2 / δ) / ε) := by
  have h := one_le_sqrt.2 (le_add_of_nonneg_right (a := (1 : ℝ)) (by positivity : 0 ≤ 2 / δ))
  exact mul_nonneg (by positivity) (log_nonneg ((one_le_div hε).2 (by linarith)))

/-- **Packing numbers of a VC class** (van Handel, Problem 7.6(b), (c)). Finitely many sets of a
class of VC dimension at most `d`, with pairwise distances at least `ε` in `L²(μ)`, are at most
`(2 √(1 + 2 / δ) / ε) ^ ((2 + δ) d)`. -/
theorem log_card_le_of_vcDimSet_le_of_separated (hvc : C.vcDimSet ≤ d) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) {G : Finset (Set X)} (hG : (G : Set (Set X)) ⊆ C)
    (hm : ∀ A ∈ G, NullMeasurableSet A μ)
    (hsep : (G : Set (Set X)).Pairwise fun A B ↦ ε ^ 2 ≤ μ.real (symmDiff A B)) :
    log #G ≤ (2 + δ) * d * log (2 * √(1 + 2 / δ) / ε) := by
  rcases G.eq_empty_or_nonempty with rfl | hne
  · simpa using log_const_nonneg hε (hε1.trans one_le_two) hδ d
  have hG1 : (1 : ℝ) ≤ #G := by exact_mod_cast hne.card_pos
  have hL : 0 ≤ log #G := log_nonneg hG1
  let r := max d (⌊2 * log #G / ε ^ 2⌋₊ + 1)
  obtain ⟨x, hx⟩ := exists_forall_exists_mem_symmDiff_of_separated (r := r) hε hε1 hm hsep (by
    rw [← div_lt_iff₀ (by positivity)]
    refine (Nat.lt_floor_add_one _).trans_le ?_
    exact_mod_cast le_max_right d _)
  have hcard := card_le_of_vcDimSet_le_of_forall_exists_mem_symmDiff hvc hG (le_max_left d _) hx
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [pow_zero] at hcard
    simpa using log_nonpos (by linarith) hcard
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hrd : (r : ℝ) / d ≤ 1 + 2 * (log #G / d) / ε ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := Nat.floor_le (by positivity : 0 ≤ 2 * log #G / ε ^ 2)
    have h2 : (1 + 2 * (log #G / d) / ε ^ 2) * d = d + 2 * log #G / ε ^ 2 := by field_simp
    rw [h2, Nat.cast_max]
    refine max_le (le_add_of_nonneg_right (by positivity)) ?_
    push_cast
    linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hd.trans_le (le_max_left d _)
  have h := le_of_le_one_add_log hε hε1 hδ (l := log #G / d) (by positivity) (by
    rw [div_le_iff₀ (by positivity)]
    refine (log_le_log (by positivity) hcard).trans ?_
    rw [log_pow, mul_comm, div_mul_eq_mul_div]
    rw [mul_div_assoc, log_mul (exp_ne_zero 1) (by positivity), log_exp]
    gcongr)
  rw [div_le_iff₀ (by positivity)] at h
  linarith

/-- **Covering numbers of a VC class** (Dudley; van Handel, Theorem 7.16), with an exponent close to
`2 d` and an explicit constant (Problem 7.6(c)). For every `δ > 0`, a class `C` of sets of VC
dimension at most `d` has, for each probability measure `μ`, an `ε`-net in `L²(μ)` of at most
`(2 √(1 + 2 / δ) / ε) ^ ((2 + δ) d)` of its elements. -/
theorem exists_finset_cover_of_vcDimSet_le (hC : ∀ s ∈ C, NullMeasurableSet s μ)
    (hvc : C.vcDimSet ≤ d) (hε : 0 < ε) (hε2 : ε ≤ 2) (hδ : 0 < δ) :
    ∃ G : Finset (Set X), (G : Set (Set X)) ⊆ C ∧
      log #G ≤ (2 + δ) * d * log (2 * √(1 + 2 / δ) / ε) ∧
      ∀ s ∈ C, ∃ t ∈ G, μ.real (symmDiff s t) < ε ^ 2 := by
  rcases lt_or_ge 1 ε with hε1 | hε1
  · -- one set is a net
    rcases C.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · exact ⟨∅, by simp, by simpa using log_const_nonneg hε hε2 hδ d, by simp⟩
    refine ⟨{t}, by simpa using ht, by simpa using log_const_nonneg hε hε2 hδ d, fun s _ ↦
      ⟨t, Finset.mem_singleton_self t, measureReal_le_one.trans_lt ?_⟩⟩
    exact one_lt_pow₀ hε1 two_ne_zero
  obtain ⟨G, hGC, hcard, hcov⟩ := exists_finset_cover_of_log_card_le (F := C)
    (R := fun s t ↦ ε ^ 2 ≤ μ.real (symmDiff s t)) (fun s t h ↦ by rwa [symmDiff_comm])
    (fun s ↦ by simp [symmDiff_self, hε.ne']) fun G hG hsep ↦
      log_card_le_of_vcDimSet_le_of_separated hvc hε hε1 hδ hG (fun A hA ↦ hC A (hG hA)) hsep
  exact ⟨G, hGC, hcard, fun s hs ↦ (hcov s hs).imp fun t ht ↦ ⟨ht.1, not_le.1 ht.2⟩⟩

end Set
