/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.InformationTheory.Coding.UniquelyDecodable
public import TauCeti.InformationTheory.Coding.SourceCoding
import Mathlib.InformationTheory.Coding.KraftMcMillan
import TauCeti.InformationTheory.Coding.PrefixCode

/-!
# The length of uniquely decodable codes

By the Kraft–McMillan inequality and its converse, a uniquely decodable code has the lengths of a
prefix code. So the lower bound for the mean length of a prefix code by the Shannon entropy holds
for all uniquely decodable codes.

## Main results

* `InformationTheory.IsUniquelyDecodable.exists_isPrefixCode_length_eq`: the prefix code.
* `InformationTheory.IsUniquelyDecodable.labelEntropy_le_log_mul_expectedLength`: the entropy bound.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 4.1 and 4.2.
-/

public section

open MeasureTheory TauCeti

namespace InformationTheory.IsUniquelyDecodable

variable {ι α : Type*} {c : ι → List α}

/-- A uniquely decodable code for finitely many symbols has the lengths of a prefix code. -/
theorem exists_isPrefixCode_length_eq [Finite ι] [Finite α] [Nonempty α]
    (hc : Function.Injective c) (h : IsUniquelyDecodable (Set.range c)) :
    ∃ c' : ι → List α, IsPrefixCode c' ∧ ∀ i, (c' i).length = (c i).length := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite α
  refine TauCeti.exists_isPrefixCode_length_eq _ ?_
  rw [← Finset.sum_image (s := Finset.univ) (g := c)
    (f := fun w ↦ (1 / (Fintype.card α : ℝ)) ^ w.length) hc.injOn]
  exact finsetSum_one_div_card_pow_length_le_one (by simpa using h)

/-- **The entropy bound for uniquely decodable codes.** If `c` is a uniquely decodable code for the
label `X` over an alphabet with `D` letters, then `H(X) ≤ log D * E |c (X)|`. -/
theorem labelEntropy_le_log_mul_expectedLength [Fintype ι] [Fintype α] [Nonempty α]
    {Ω : Type*} [MeasurableSpace Ω] (hc : Function.Injective c)
    (h : IsUniquelyDecodable (Set.range c))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ι) :
    labelEntropy μ X ≤ Real.log (Fintype.card α) * μ.expectedLength X c := by
  obtain ⟨c', hc', hlen⟩ := h.exists_isPrefixCode_length_eq hc
  rw [← μ.expectedLength_congr X hlen]
  exact hc'.labelEntropy_le_log_mul_expectedLength μ X

end InformationTheory.IsUniquelyDecodable
