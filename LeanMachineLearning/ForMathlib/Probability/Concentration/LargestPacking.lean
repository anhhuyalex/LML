/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Concentration.EntropyMethod.WeaklySelfBounding
import LeanMachineLearning.ForMathlib.Probability.Concentration.LargestConfiguration
import LeanMachineLearning.ForMathlib.Probability.Concentration.OneSidedLipschitz

/-!
# The size of the largest packing among independent random variables

Let `x i`, `i ∈ ι`, be independent random variables, not necessarily with the same law, and let `κ`
be a finite set of *items*, where the item `k` uses the coordinates in `J k`. For every set `s` of
items let `Q s` be a property of the coordinates used by `s` which passes to subsets of `s`. If
`x ∈ Q s`, then `s` is a *packing* of `x`. Let `N x` be the size of the largest packing of `x`. If
every item uses at most `r` coordinates, and every coordinate is used by at most `a` items of a
packing, then `N` is weakly `(a r, 0)`-self-bounding. So its variance is at most `a r E N`, the
upper tail is sub-gamma, and the lower tail has the variance proxy `a r E N`.

The configurations of `LargestConfiguration.lean` are the case in which every coordinate is an item,
and the longest common subsequence of two random words has `r = 2` and `a = 1`.

## Main results

* `ProbabilityTheory.exists_isWeaklySelfBounding_of_isGreatest`: the size of the largest packing is
  weakly self-bounding.
* `ProbabilityTheory.variance_le_mul_integral_of_isGreatest`,
  `ProbabilityTheory.hasSubgammaMGF_of_isGreatest`,
  `ProbabilityTheory.measureReal_le_integral_sub_of_isGreatest_packing`: the variance, the
  exponential moments for the upper tail, and the lower tail.

## References

* M. Talagrand, *Concentration of measure and isoperimetric inequalities in product spaces*, Publ.
  Math. IHES 81 (1995), Section 7.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), Theorem 6.19, for weakly self-bounding functions.
-/

open Finset MeasureTheory
open scoped NNReal

public section

namespace ProbabilityTheory

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ] {α : ι → Type*}
  [∀ i, MeasurableSpace (α i)] (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
  {J : κ → Finset ι} {Q : Finset κ → Set (∀ i, α i)} {N : (∀ i, α i) → ℕ} {a r : ℕ}

omit [Finite κ] in
/-- If every item uses at most `r` coordinates and every coordinate is used by at most `a` items of
`s`, then the squared numbers of items that use the coordinates sum to at most `a r #s`. -/
private theorem sum_sq_card_filter_le {s : Finset κ} (ha : ∀ i, #{k ∈ s | i ∈ J k} ≤ a)
    (hr : ∀ k, #(J k) ≤ r) : ∑ i, #{k ∈ s | i ∈ J k} ^ 2 ≤ a * r * #s := by
  calc ∑ i, #{k ∈ s | i ∈ J k} ^ 2 ≤ ∑ i, a * #{k ∈ s | i ∈ J k} :=
        sum_le_sum fun i _ ↦ by rw [sq]; exact Nat.mul_le_mul_right _ (ha i)
    _ = a * ∑ k ∈ s, #(J k) := by
        rw [← mul_sum]
        simp only [card_eq_sum_ones, sum_filter]
        rw [sum_comm]
        simp
    _ ≤ a * r * #s := by
        rw [mul_assoc, mul_comm r]
        exact Nat.mul_le_mul_left _ (sum_le_card_nsmul _ _ _ fun k _ ↦ hr k)

/-- **The size of the largest packing is weakly self-bounding.** -/
theorem exists_isWeaklySelfBounding_of_isGreatest (hQm : ∀ s, MeasurableSet (Q s))
    (hQ : Antitone Q) (hQd : ∀ s, DependsOn (· ∈ Q s) {i | ∃ k ∈ s, i ∈ J k})
    (ha : ∀ x s, x ∈ Q s → ∀ i, #{k ∈ s | i ∈ J k} ≤ a) (hr : ∀ k, #(J k) ≤ r)
    (hN : ∀ x, IsGreatest {n | ∃ s, x ∈ Q s ∧ #s = n} (N x)) :
    ∃ g : ι → (∀ i, α i) → ℝ, TauCeti.IsWeaklySelfBounding (a * r) 0 (fun x ↦ (N x : ℝ)) g ∧
      (∀ i, Measurable (g i)) ∧ ∀ i x, g i x ≤ N x := by
  obtain ⟨g, hgm, hgi, hgN, hg⟩ := exists_measurable_sub_le_card_of_isGreatest hQm hQ hQd hN
  refine ⟨fun i x ↦ g i x, TauCeti.isWeaklySelfBounding_def.2 ⟨fun x ↦ Nat.cast_nonneg _,
    fun i x y ↦ by rw [hgi], fun i x ↦ Nat.cast_nonneg _, fun x ↦ ?_⟩,
    fun i ↦ measurable_from_top.comp (hgm i), fun i x ↦ Nat.cast_le.2 (hgN i x)⟩
  obtain ⟨s, hs, hsN⟩ := (hN x).1
  calc ∑ i, ((N x : ℝ) - g i x) ^ 2 ≤ ∑ i, (#{k ∈ s | i ∈ J k} : ℝ) ^ 2 := by
        refine sum_le_sum fun i _ ↦ pow_le_pow_left₀ (sub_nonneg.2 (Nat.cast_le.2 (hgN i x))) ?_ 2
        rw [sub_le_iff_le_add']
        exact_mod_cast hg x s hs hsN i
    _ ≤ ((a * r : ℝ≥0) : ℝ) * N x + (0 : ℝ≥0) := by
        rw [← hsN]
        simpa using mod_cast sum_sq_card_filter_le (ha x s hs) hr

/-- **The variance of the size of the largest packing** is at most `a r` times its mean. -/
theorem variance_le_mul_integral_of_isGreatest (hQm : ∀ s, MeasurableSet (Q s))
    (hQ : Antitone Q) (hQd : ∀ s, DependsOn (· ∈ Q s) {i | ∃ k ∈ s, i ∈ J k})
    (ha : ∀ x s, x ∈ Q s → ∀ i, #{k ∈ s | i ∈ J k} ≤ a) (hr : ∀ k, #(J k) ≤ r)
    (hN : ∀ x, IsGreatest {n | ∃ s, x ∈ Q s ∧ #s = n} (N x)) :
    Var[fun x ↦ (N x : ℝ); Measure.pi P] ≤ a * r * ∫ x, (N x : ℝ) ∂Measure.pi P := by
  obtain ⟨g, h, hg, -⟩ := exists_isWeaklySelfBounding_of_isGreatest hQm hQ hQd ha hr hN
  simpa using h.variance_le P (measurable_from_top.comp (measurable_of_isGreatest hQm hN)) hg

/-- **The size of the largest packing is sub-gamma above its mean `m`**, with the variance factor
`a r m` and the scale `a r / 2`. -/
theorem hasSubgammaMGF_of_isGreatest (hQm : ∀ s, MeasurableSet (Q s))
    (hQ : Antitone Q) (hQd : ∀ s, DependsOn (· ∈ Q s) {i | ∃ k ∈ s, i ∈ J k})
    (ha : ∀ x s, x ∈ Q s → ∀ i, #{k ∈ s | i ∈ J k} ≤ a) (hr : ∀ k, #(J k) ≤ r)
    (hN : ∀ x, IsGreatest {n | ∃ s, x ∈ Q s ∧ #s = n} (N x)) :
    TauCeti.HasSubgammaMGF (fun x ↦ (N x : ℝ) - ∫ y, (N y : ℝ) ∂Measure.pi P)
      (a * r * (∫ y, (N y : ℝ) ∂Measure.pi P).toNNReal) (a * r / 2) (Measure.pi P) := by
  obtain ⟨g, h, hg, hgN⟩ := exists_isWeaklySelfBounding_of_isGreatest hQm hQ hQd ha hr hN
  simpa using h.hasSubgammaMGF
    (measurable_from_top.comp (measurable_of_isGreatest hQm hN)).aemeasurable hg hgN

/-- **The lower tail of the size of the largest packing** has `a r` times its mean as variance
proxy, by Talagrand's inequality. -/
theorem measureReal_le_integral_sub_of_isGreatest_packing [∀ i, StandardBorelSpace (α i)]
    (hQm : ∀ s, MeasurableSet (Q s)) (hQ : Antitone Q)
    (hQd : ∀ s, DependsOn (· ∈ Q s) {i | ∃ k ∈ s, i ∈ J k})
    (ha : ∀ x s, x ∈ Q s → ∀ i, #{k ∈ s | i ∈ J k} ≤ a) (hr : ∀ k, #(J k) ≤ r)
    (hN : ∀ x, IsGreatest {n | ∃ s, x ∈ Q s ∧ #s = n} (N x)) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | (N x : ℝ) ≤ ∫ y, (N y : ℝ) ∂Measure.pi P - t} ≤
      Real.exp (-t ^ 2 / (2 * (a * r * ∫ y, (N y : ℝ) ∂Measure.pi P))) := by
  classical
  have hm : Measurable fun x ↦ (N x : ℝ) :=
    measurable_from_top.comp (measurable_of_isGreatest hQm hN)
  have hint : Integrable (fun x ↦ (N x : ℝ)) (Measure.pi P) := by
    obtain ⟨g, h, -⟩ := exists_isWeaklySelfBounding_of_isGreatest hQm hQ hQd ha hr hN
    exact h.integrable hm.aemeasurable
  choose s hs hsN using fun x ↦ (hN x).1
  rw [← integral_const_mul]
  refine measureReal_le_integral_sub_pi (c := fun i x ↦ (#{k ∈ s x | i ∈ J k} : ℝ))
    (V := fun x ↦ a * r * (N x : ℝ)) hm.aemeasurable (hint.const_mul _)
    (ae_of_all _ fun x y ↦ ?_) (ae_of_all _ fun x ↦ ?_) ht
  · -- The items that use only coordinates in which `x` and `y` agree are a packing of `y`.
    have hy : y ∈ Q {k ∈ s x | ∀ i ∈ J k, x i = y i} :=
      (hQd _ fun i ⟨k, hk, hi⟩ ↦ (mem_filter.1 hk).2 i hi).mp (hQ (filter_subset _ _) (hs x))
    have h1 := (hN y).2 ⟨_, hy, rfl⟩
    have h2 : #{k ∈ s x | ¬∀ i ∈ J k, x i = y i} ≤
        ∑ i with x i ≠ y i, #{k ∈ s x | i ∈ J k} := by
      refine (card_le_card fun k hk ↦ ?_).trans card_biUnion_le
      obtain ⟨hk, hki⟩ := mem_filter.1 hk
      push Not at hki
      obtain ⟨i, hi, hxy⟩ := hki
      exact mem_biUnion.2 ⟨i, by simpa using hxy, mem_filter.2 ⟨hk, hi⟩⟩
    have h3 := card_filter_add_card_filter_not (s := s x) fun k ↦ ∀ i ∈ J k, x i = y i
    rw [hsN x] at h3
    rw [sub_le_iff_le_add', Finset.sum_indicator_eq_sum_filter]
    have h4 : N x ≤ N y + ∑ i with x i ≠ y i, #{k ∈ s x | i ∈ J k} := by omega
    simpa using (Nat.cast_le (α := ℝ)).2 h4
  · have := sum_sq_card_filter_le (ha x (s x) (hs x)) hr
    rw [hsN x] at this
    exact_mod_cast this

end ProbabilityTheory
