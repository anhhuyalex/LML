/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.McDiarmid.Independent
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# McDiarmid's inequality for blocks of coordinates

Let `X i` be independent random variables and divide the indices into finitely many blocks by a map
`r : ι → κ`. If a change of all the coordinates in the block `k` changes `f` by at most `c k`, then
`f (X)` is sub-Gaussian about its mean with variance proxy `∑ k, (c k)² / 4`. The blocks are
independent, so this is McDiarmid's inequality for the blocks. The blocks may be infinite.

The bound can be much better than the one for single coordinates. For a random graph on `n` vertices
the pairs of vertices divide into `n` blocks, although there are `n (n - 1) / 2` pairs.

## Main results

* `ProbabilityTheory.iIndepFun.hasSubgaussianMGF_of_block_differences`.

## References

* R. van Handel, *Probability in High Dimension*, Theorem 3.11 and Problem 3.10.
-/

open MeasureTheory
open scoped NNReal

public section

namespace ProbabilityTheory.iIndepFun

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
  {P : Measure Ω} {X : ∀ i, Ω → β i}

/-- The blocks of an independent family are independent. -/
theorem fiber (h : iIndepFun X P) (hX : ∀ i, Measurable (X i)) (r : ι → κ) :
    iIndepFun (fun k ω (i : {i // r i = k}) ↦ X i ω) P := by
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le (h.iIndep_blockSigma (B := fun k ↦ {i | r i = k})
    (fun _ i _ ↦ hX i) fun k l hkl ↦ Set.disjoint_left.2 fun i hi hi' ↦ hkl (hi.symm.trans hi'))
    fun k ↦ ?_
  exact (TauCeti.Probability.blockSigma_eq_comap_restrict X {i | r i = k}).ge

/-- **McDiarmid's inequality for blocks**: if a change of the coordinates `x i`, `r i = k`, changes
`f` by at most `c k`, then `f (X)` is sub-Gaussian about its mean with variance proxy
`∑ k, (c k)² / 4`. -/
theorem hasSubgaussianMGF_of_block_differences [Fintype κ] (h : iIndepFun X P)
    (hX : ∀ i, Measurable (X i)) (r : ι → κ) {f : (∀ i, β i) → ℝ} (hf : Measurable f) {c : κ → ℝ≥0}
    (hbd : ∀ k, ∀ x y : ∀ i, β i, (∀ i, r i ≠ k → x i = y i) → |f x - f y| ≤ c k) :
    HasSubgaussianMGF (fun ω ↦ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P)
      (∑ k, c k ^ 2 / 4) P :=
  (h.fiber hX r).hasSubgaussianMGF_of_bounded_differences
    (fun _ ↦ (Measurable.of_eval fun i ↦ hX i.val).aemeasurable)
    (fun y ↦ f fun i ↦ y (r i) ⟨i, rfl⟩)
    (hf.comp (.of_eval fun _ ↦ (measurable_pi_apply _).comp (measurable_pi_apply _))) c
    fun k _ _ hxy ↦ hbd k _ _ fun i hi ↦ congrFun (hxy (r i) hi) _

end ProbabilityTheory.iIndepFun
