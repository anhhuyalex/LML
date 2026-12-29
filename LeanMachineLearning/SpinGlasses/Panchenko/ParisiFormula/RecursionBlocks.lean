/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Order.MonotoneOnNat
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionDerivativeIncrement
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionFirstVariation
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth

/-!
# Blocks of levels with equal weights

A block of consecutive levels of the Parisi recursion with one common weight has the same effect as
one level with the total variance of the block. So the recursion, the tilted means and the second
moments of the derivative do not change if every level is divided into a block of levels.

The blocks are given by their boundaries `b 0 ≤ b 1 ≤ …`. The block `p` consists of the levels `q`
with `b p ≤ q < b (p + 1)`. A block can be empty; then its variance is `0`.

## Main results

* `SpinGlasses.parisiRecursion_eq_of_blocks`: the recursion.
* `SpinGlasses.parisiRecursionMean_eq_of_blocks`: the tilted means.
* `SpinGlasses.parisiDerivSecondMoment_eq_of_blocks`: the second moments of the derivative at the
  boundaries of the blocks.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics

namespace SpinGlasses

variable {f A : ℝ → ℝ} {C D : ℝ}

/-- The variance of a block, as a sum from the start of the block. -/
private theorem sum_range_sub_eq {δ δ' : ℕ → ℝ} {a b p : ℕ}
    (h : ∑ q ∈ Finset.Ico a b, δ' q ^ 2 = δ p ^ 2) :
    ∑ q ∈ Finset.range (b - a), δ' (a + q) ^ 2 = ∑ q ∈ Finset.range 1, δ (p + q) ^ 2 := by
  rw [Finset.sum_range_one, add_zero, ← h, Finset.sum_Ico_eq_sum_range]

/-- **A block of levels with one weight is one level.** The recursion over the levels from `b 0` to
`b r` depends only on the weights and on the variances of the `r` blocks. -/
theorem parisiRecursion_eq_of_blocks (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    {ζ' δ' : ℕ → ℝ} : ∀ {r : ℕ} {b : ℕ → ℕ} {ζ δ : ℕ → ℝ}, (∀ p < r, b p ≤ b (p + 1)) →
      (∀ p < r, ∀ q ∈ Finset.Ico (b p) (b (p + 1)), ζ' q = ζ p) →
      (∀ p < r, ∑ q ∈ Finset.Ico (b p) (b (p + 1)), δ' q ^ 2 = δ p ^ 2) →
      parisiRecursion f (b r - b 0) (fun q => ζ' (b 0 + q)) (fun q => δ' (b 0 + q)) =
        parisiRecursion f r ζ δ
  | 0, b, _, _, _, _, _ => by rw [Nat.sub_self]; rfl
  | r + 1, b, ζ, δ, hb, hζ, hδ => by
    have h := parisiRecursion_eq_of_blocks hf hO (r := r) (b := fun p => b (p + 1))
      (ζ := fun p => ζ (1 + p)) (δ := fun p => δ (1 + p)) (fun p hp => hb _ (by omega))
      (fun p hp => by simpa only [add_comm 1] using hζ (p + 1) (by omega))
      fun p hp => by simpa only [add_comm 1] using hδ (p + 1) (by omega)
    have h1 : b 0 ≤ b 1 := hb 0 r.succ_pos
    have h2 : b 1 ≤ b (r + 1) :=
      monotoneOn_nat_Iic_of_le_succ hb r.succ_pos (Set.mem_Iic.2 le_rfl) r.succ_pos
    have hζ0 (p : ℕ) (hp : p < b 1 - b 0) : ζ' (b 0 + p) = ζ 0 :=
      hζ 0 r.succ_pos _ (Finset.mem_Ico.2 ⟨by omega, by rw [zero_add]; omega⟩)
    rw [show b (r + 1) - b 0 = (b 1 - b 0) + (b (r + 1) - b 1) by omega]
    refine (parisiRecursion_add_levels_congr hf hO (m' := 1) (n' := r) (t := ζ 0) hζ0
      (fun p hp => by rw [Nat.lt_one_iff.1 hp]) ?_ ?_).trans
        (congrArg (fun n => parisiRecursion f n ζ δ) (add_comm 1 r))
    · simpa using sum_range_sub_eq (hδ 0 r.succ_pos)
    · rw [← h]
      simp only [zero_add, ← add_assoc, Nat.add_sub_cancel' h1]

/-- **The tilted means over blocks of levels.** -/
theorem parisiRecursionMean_eq_of_blocks (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hA : Measurable A) (hC : ∀ x, |A x| ≤ C) {ζ' δ' : ℕ → ℝ} : ∀ {r : ℕ} {b : ℕ → ℕ}
      {ζ δ : ℕ → ℝ}, (∀ p < r, b p ≤ b (p + 1)) →
      (∀ p < r, ∀ q ∈ Finset.Ico (b p) (b (p + 1)), ζ' q = ζ p) →
      (∀ p < r, ∑ q ∈ Finset.Ico (b p) (b (p + 1)), δ' q ^ 2 = δ p ^ 2) →
      parisiRecursionMean f A (b r - b 0) (fun q => ζ' (b 0 + q)) (fun q => δ' (b 0 + q)) =
        parisiRecursionMean f A r ζ δ
  | 0, b, _, _, _, _, _ => by rw [Nat.sub_self]; rfl
  | r + 1, b, ζ, δ, hb, hζ, hδ => by
    have hb' : ∀ p < r, b (p + 1) ≤ b (p + 1 + 1) := fun p hp => hb _ (by omega)
    have hζ' : ∀ p < r, ∀ q ∈ Finset.Ico (b (p + 1)) (b (p + 1 + 1)), ζ' q = ζ (1 + p) :=
      fun p hp => by simpa only [add_comm 1] using hζ (p + 1) (by omega)
    have hδ' : ∀ p < r, ∑ q ∈ Finset.Ico (b (p + 1)) (b (p + 1 + 1)), δ' q ^ 2 = δ (1 + p) ^ 2 :=
      fun p hp => by simpa only [add_comm 1] using hδ (p + 1) (by omega)
    have h := parisiRecursionMean_eq_of_blocks hf hO hA hC (b := fun p => b (p + 1))
      (ζ := fun p => ζ (1 + p)) (δ := fun p => δ (1 + p)) hb' hζ' hδ'
    have hU := parisiRecursion_eq_of_blocks hf hO (b := fun p => b (p + 1))
      (ζ := fun p => ζ (1 + p)) (δ := fun p => δ (1 + p)) hb' hζ' hδ'
    have h1 : b 0 ≤ b 1 := hb 0 r.succ_pos
    have h2 : b 1 ≤ b (r + 1) :=
      monotoneOn_nat_Iic_of_le_succ hb r.succ_pos (Set.mem_Iic.2 le_rfl) r.succ_pos
    have hζ0 (p : ℕ) (hp : p < b 1 - b 0) : ζ' (b 0 + p) = ζ 0 :=
      hζ 0 r.succ_pos _ (Finset.mem_Ico.2 ⟨by omega, by rw [zero_add]; omega⟩)
    rw [show b (r + 1) - b 0 = (b 1 - b 0) + (b (r + 1) - b 1) by omega]
    refine Eq.trans ?_ (congrArg (fun n => parisiRecursionMean f A n ζ δ) (add_comm 1 r))
    rw [parisiRecursionMean_add_levels, parisiRecursionMean_add_levels, ← h, ← hU]
    simp only [zero_add, ← add_assoc, Nat.add_sub_cancel' h1]
    exact parisiRecursionMean_eq_of_sum_sq_eq (measurable_parisiRecursion hf _ _ _)
      (isBigO_parisiRecursion hf hO _ _ _) (measurable_parisiRecursionMean hf hA _ _ _)
      (abs_parisiRecursionMean_le f hC _ _ _) (t := ζ 0) hζ0
      (fun p hp => by rw [Nat.lt_one_iff.1 hp])
      (by simpa using sum_range_sub_eq (hδ 0 r.succ_pos))

/-- **The second moments of the derivative for blocks of levels.** Divide the level `p` with the
weight `ζ p` and the variance `δ p ^ 2` into the levels from `b p` to `b (p + 1)`. Then the second
moment at the level `b p` is the second moment at the level `p` of the recursion with the `r` levels
before the division. -/
theorem parisiDerivSecondMoment_eq_of_blocks (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    {r p : ℕ} (hp : p ≤ r) {b : ℕ → ℕ} (hb0 : b 0 = 0) {ζ δ ζ' δ' : ℕ → ℝ}
    (hb : ∀ p < r, b p ≤ b (p + 1))
    (hζ : ∀ p < r, ∀ q ∈ Finset.Ico (b p) (b (p + 1)), ζ' q = ζ p)
    (hδ : ∀ p < r, ∑ q ∈ Finset.Ico (b p) (b (p + 1)), δ' q ^ 2 = δ p ^ 2) :
    parisiDerivSecondMoment f (b r) ζ' δ' (b p) = parisiDerivSecondMoment f r ζ δ p := by
  have hm := hf.continuous.measurable
  have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have hU := parisiRecursion_eq_of_blocks hm hO (ζ' := ζ') (δ' := δ') (r := r - p)
    (b := fun q => b (p + q)) (ζ := fun q => ζ (p + q)) (δ := fun q => δ (p + q))
    (fun q hq => hb _ (by omega)) (fun q hq => hζ _ (by omega)) fun q hq => hδ _ (by omega)
  simp only [add_zero, Nat.add_sub_cancel' hp] at hU
  have hM := parisiRecursionMean_eq_of_blocks (measurable_parisiRecursion hm (r - p)
    (fun q => ζ (p + q)) fun q => δ (p + q)) (isBigO_parisiRecursion hm hO _ _ _)
    (A := fun z => deriv (parisiRecursion f (r - p) (fun q => ζ (p + q)) fun q => δ (p + q)) z ^ 2)
    ((measurable_deriv _).pow_const 2) (C := D ^ 2) (fun z => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((deriv_parisiRecursion hf hD _ _ _).2.1 z) 2)
    (r := p) (b := b) (fun q hq => hb _ (by omega)) (fun q hq => hζ _ (by omega))
    fun q hq => hδ _ (by omega)
  simp only [hb0, zero_add, Nat.sub_zero] at hM
  funext x
  rw [parisiDerivSecondMoment_def, parisiDerivSecondMoment_def, hU, hM]

end SpinGlasses
