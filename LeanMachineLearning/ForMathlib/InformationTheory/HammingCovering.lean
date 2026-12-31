/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Analysis.SpecialFunctions.Exp
import LeanMachineLearning.ForMathlib.Probability.ProductCovering
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Exponentially many Hamming balls are needed to cover all words

A code `C` of words of length `n` over an alphabet of `q` letters which covers all words with
Hamming balls of radius `r < n (1 - 1 / q)` has at least `exp (2 (n (1 - 1 / q) - r)² / n)` words.
The alphabet may depend on the position; then `n (1 - 1 / q)` becomes a sum over the positions.
A maximal code with minimum distance more than `r` has this covering property, so that this is a
form of the Gilbert–Varshamov bound. The exact volumes of the balls are in Tau Ceti
(`Finset.card_pow_card_le_card_mul_hammingBallVolume`).

## Main results

* `Finset.exp_le_card_of_forall_exists_hammingDist_le`
* `Finset.exp_div_eight_le_card_of_forall_exists_hammingDist_le`: the binary case with radius
  `n / 4`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Lemma 7.24.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace Finset

variable {ι : Type*} [Fintype ι]

/-- **The covering form of the Gilbert–Varshamov bound.** Consider words whose letter at the
position `i` belongs to an alphabet `α i` of `q i` letters. A code which covers all words with
Hamming balls of radius `r ≤ m = ∑ i, (1 - 1 / q i)` has at least `exp (2 (m - r)² / n)` words,
where `n` is the length of the words. -/
theorem exp_le_card_of_forall_exists_hammingDist_le {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] [∀ i, DecidableEq (α i)] {C : Finset (∀ i, α i)} {r : ℝ}
    (hr : r ≤ ∑ i, (1 - (Fintype.card (α i) : ℝ)⁻¹))
    (hC : ∀ w, ∃ c ∈ C, (hammingDist w c : ℝ) ≤ r) :
    exp (2 * (∑ i, (1 - (Fintype.card (α i) : ℝ)⁻¹) - r) ^ 2 / Fintype.card ι) ≤ #C := by
  let (i : ι) : MeasurableSpace (α i) := ⊤
  have (i : ι) : DiscreteMeasurableSpace (α i) := ⟨fun _ => trivial⟩
  have h := exp_le_card_of_ae_exists_sum_le (fun i => uniformOn (Set.univ : Set (α i))) (C := C)
    (φ := fun c i y => if y ≠ c i then 1 else 0) (a := 0) (b := 1)
    (fun c _ i => (measurable_of_finite _).aemeasurable)
    (fun c _ i => .of_forall fun y => by split_ifs <;> simp) hr
    (fun c _ => sum_le_sum fun i _ => le_of_eq ?_) (.of_forall fun w => ?_)
  · simpa using h
  · have h2 (y : α i) :
        (if y ≠ c i then (1 : ℝ) else 0) = 1 - ({c i} : Set (α i)).indicator 1 y := by
      by_cases hy : y = c i <;> simp [hy]
    simp only [h2]
    rw [integral_sub (integrable_const _) .of_finite,
      integral_indicator_one (measurableSet_singleton _)]
    simp
  · obtain ⟨c, hc, h⟩ := hC w
    exact ⟨c, hc, (sum_boole _ _).trans_le h⟩

/-- **The Gilbert–Varshamov lemma** of [van Handel], Lemma 7.24: at least `exp (n / 8)` Hamming
balls of radius `n / 4` are needed to cover the binary words of length `n`. -/
theorem exp_div_eight_le_card_of_forall_exists_hammingDist_le {C : Finset (ι → Bool)}
    (hC : ∀ w, ∃ c ∈ C, (hammingDist w c : ℝ) ≤ Fintype.card ι / 4) :
    exp (Fintype.card ι / 8) ≤ #C := by
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hm : ∑ _i : ι, (1 - (Fintype.card Bool : ℝ)⁻¹) = Fintype.card ι / 2 := by
    rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_bool]
    norm_num
    ring
  refine le_trans (le_of_eq ?_) (exp_le_card_of_forall_exists_hammingDist_le
    (by rw [hm]; linarith only [hn]) hC)
  rw [hm]
  congr 1
  rcases hn.eq_or_lt with h | h
  · simp [← h]
  · field_simp
    norm_num

end Finset
