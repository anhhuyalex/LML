/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.SublinearJensen
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.MeanContinuity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.TruncatedMean
import LeanMachineLearning.ForMathlib.Probability.Independence.ConvexAdd
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Sublinear functionals of sums with a random number of terms

Let `X 0, X 1, …` be independent random vectors with the same law and mean zero, and let `Φ` be a
continuous sublinear functional, for example a norm or the largest coordinate. The numbers
`a k = 𝔼 Φ (X 0 + … + X (k - 1))` are nondecreasing and `a k / k` is nonincreasing. So
`min (k / n) 1 * a n ≤ a k`, and this bounds the mean for a random number of terms from below.

* `ProbabilityTheory.iIndepFun.natCast_mul_integral_comp_sum_range_succ_le`: `a k / k` decreases.
* `ProbabilityTheory.iIndepFun.monotone_integral_comp_sum_range`: `a k` increases.
* `ProbabilityTheory.iIndepFun.integral_min_div_mul_integral_comp_sum_range_le`: a random number of
  terms.
* `ProbabilityTheory.iIndepFun.one_sub_exp_neg_one_mul_integral_comp_sum_range_le`: **Le Cam's
  Poissonization lemma**.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.34.
-/

public section

open MeasureTheory Finset

namespace ProbabilityTheory

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {Φ : E → ℝ}

variable {X : ℕ → Ω → E} (hΦc : Continuous Φ) (hsmul : ∀ c : ℝ, 0 < c → ∀ x, Φ (c • x) = c * Φ x)
  (hadd : ∀ x y, Φ (x + y) ≤ Φ x + Φ y) (hind : iIndepFun X P)
include hΦc hsmul hadd hind

omit [IsProbabilityMeasure P] [CompleteSpace E] in
/-- **The mean of a sublinear functional of `k` identically distributed terms, divided by `k`, is
nonincreasing**: the sum of `k + 1` terms is the sum of the partial sums that omit one term,
divided by `k`. -/
theorem iIndepFun.natCast_mul_integral_comp_sum_range_succ_le
    (hX : ∀ i j, IdentDistrib (X i) (X j) P P) (hi : Integrable (X 0) P) (k : ℕ) :
    k * ∫ ω, Φ (∑ i ∈ range (k + 1), X i ω) ∂P ≤
      (k + 1) * ∫ ω, Φ (∑ i ∈ range k, X i ω) ∂P := by
  have h0 := map_zero_of_sublinear hsmul
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [h0]
  have hXi (i : ℕ) : Integrable (X i) P := (hX 0 i).integrable_iff.1 hi
  have hint (s : Finset ℕ) : Integrable (fun ω ↦ Φ (∑ i ∈ s, X i ω)) P :=
    (integrable_finsetSum _ fun i _ ↦ hXi i).comp_of_sublinear hΦc hsmul
  have hlaw (s : Finset ℕ) := hind.hasLaw_finset_sum_convolutionPower (μ := P.map (X 0))
    (fun i ↦ ⟨(hX i 0).aemeasurable_fst, (hX i 0).map_eq⟩) s
  have heq (i : ℕ) (hir : i ∈ range (k + 1)) :
      ∫ ω, Φ (∑ j ∈ (range (k + 1)).erase i, X j ω) ∂P = ∫ ω, Φ (∑ j ∈ range k, X j ω) ∂P := by
    have hcard : #((range (k + 1)).erase i) = #(range k) := by rw [card_erase_of_mem hir]; simp
    have h := (((hlaw _).identDistrib (hcard ▸ hlaw (range k))).comp hΦc.measurable).integral_eq
    simpa only [Function.comp_def, Finset.sum_apply] using h
  have hpt (ω : Ω) : k * Φ (∑ i ∈ range (k + 1), X i ω) ≤
      ∑ i ∈ range (k + 1), Φ (∑ j ∈ (range (k + 1)).erase i, X j ω) := by
    have h1 : (k : ℝ) • ∑ i ∈ range (k + 1), X i ω =
        ∑ i ∈ range (k + 1), ∑ j ∈ (range (k + 1)).erase i, X j ω := by
      have h2 (i : ℕ) (hir : i ∈ range (k + 1)) : ∑ j ∈ (range (k + 1)).erase i, X j ω =
          ∑ j ∈ range (k + 1), X j ω - X i ω := by
        rw [← sum_erase_add _ _ hir, add_sub_cancel_right]
      simp only [sum_congr rfl h2, sum_sub_distrib, sum_const, card_range, succ_nsmul,
        add_sub_cancel_right, Nat.cast_smul_eq_nsmul]
    rw [← hsmul k (Nat.cast_pos.2 hk), h1]
    exact le_sum_of_subadditive Φ h0.le hadd _ _
  calc k * ∫ ω, Φ (∑ i ∈ range (k + 1), X i ω) ∂P
      = ∫ ω, k * Φ (∑ i ∈ range (k + 1), X i ω) ∂P := (integral_const_mul _ _).symm
    _ ≤ ∫ ω, ∑ i ∈ range (k + 1), Φ (∑ j ∈ (range (k + 1)).erase i, X j ω) ∂P :=
        integral_mono ((hint _).const_mul _) (integrable_finsetSum _ fun i _ ↦ hint _) hpt
    _ = (k + 1) * ∫ ω, Φ (∑ i ∈ range k, X i ω) ∂P := by
        rw [integral_finsetSum _ fun i _ ↦ hint _, sum_congr rfl heq]
        simp

/-- **The mean of a sublinear functional of a partial sum is nondecreasing**, for independent
centered summands. -/
theorem iIndepFun.monotone_integral_comp_sum_range (hi : ∀ i, Integrable (X i) P)
    (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) : Monotone fun k ↦ ∫ ω, Φ (∑ i ∈ range k, X i ω) ∂P := by
  have hint (s : Finset ℕ) : Integrable (fun ω ↦ Φ (∑ i ∈ s, X i ω)) P :=
    (integrable_finsetSum _ fun i _ ↦ hi i).comp_of_sublinear hΦc hsmul
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have h1 := (hind.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hi i).aemeasurable)
    (s := range k) (i := k) (by simp))
  have h2 := IndepFun.integral_comp_le_integral_comp_add (Φ := Φ) (Y := X k)
    (by simpa only [Finset.sum_fn] using h1)
    (by fun_prop (disch := exact fun i ↦ (hi i).aemeasurable))
    (hi k) (h0 k) (convexOn_univ_of_sublinear hsmul hadd) hΦc (hint _)
    (by simpa only [sum_range_succ] using hint (range (k + 1)))
  simpa only [sum_range_succ] using h2

/-- The mean of a sublinear functional of `k` independent centered terms with the same law is at
least `min (k / n) 1` times the mean for `n` terms. -/
theorem iIndepFun.min_div_mul_integral_comp_sum_range_le
    (hX : ∀ i j, IdentDistrib (X i) (X j) P P) (hi : Integrable (X 0) P)
    (h0 : ∫ ω, X 0 ω ∂P = 0) {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    min ((k : ℝ) / n) 1 * ∫ ω, Φ (∑ i ∈ range n, X i ω) ∂P ≤
      ∫ ω, Φ (∑ i ∈ range k, X i ω) ∂P := by
  have hmono := hind.monotone_integral_comp_sum_range hΦc hsmul hadd
    (fun i ↦ (hX 0 i).integrable_iff.1 hi) fun i ↦ (hX i 0).integral_eq.trans h0
  have hn0 : (0 : ℝ) < n := by positivity
  rcases le_total n k with h | h
  · rw [min_eq_right ((one_le_div hn0).2 (by exact_mod_cast h)), one_mul]
    exact hmono h
  rw [min_eq_left ((div_le_one hn0).2 (by exact_mod_cast h)), div_mul_eq_mul_div, div_le_iff₀' hn0]
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [map_zero_of_sublinear hsmul]
  clear hn hn0
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have h1 := hind.natCast_mul_integral_comp_sum_range_succ_le hΦc hsmul hadd hX hi m
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (hk.trans_le hm)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine le_of_mul_le_mul_left ?_ hm0
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 hk0]

/-- **A random number of terms.** The number of terms has the law `ρ` with a finite mean and is
independent of the terms. -/
theorem iIndepFun.integral_min_div_mul_integral_comp_sum_range_le
    (hX : ∀ i j, IdentDistrib (X i) (X j) P P) (hi : Integrable (X 0) P)
    (h0 : ∫ ω, X 0 ω ∂P = 0) {n : ℕ} (hn : n ≠ 0) {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun k : ℕ ↦ (k : ℝ)) ρ) :
    (∫ k, min ((k : ℝ) / n) 1 ∂ρ) * ∫ ω, Φ (∑ i ∈ range n, X i ω) ∂P ≤
      ∫ k, ∫ ω, Φ (∑ i ∈ range k, X i ω) ∂P ∂ρ := by
  have hmin {n : ℕ} (hn : n ≠ 0) (k : ℕ) :=
    hind.min_div_mul_integral_comp_sum_range_le hΦc hsmul hadd hX hi h0 hn k
  have hn0 : (0 : ℝ) < n := by positivity
  rw [← integral_mul_const]
  refine integral_mono (Integrable.mul_const ?_ _) ?_ fun k ↦ hmin hn k
  · refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun k ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact min_le_right _ _
  · refine (hρ.mul_const (∫ ω, Φ (∑ i ∈ range 1, X i ω) ∂P)).mono'
      (measurable_of_countable _).aestronglyMeasurable
      (.of_forall fun k ↦ ?_)
    have hnn : 0 ≤ ∫ ω, Φ (∑ i ∈ range k, X i ω) ∂P := by
      have h1 := hind.monotone_integral_comp_sum_range hΦc hsmul hadd
        (fun i ↦ (hX 0 i).integrable_iff.1 hi) (fun i ↦ (hX i 0).integral_eq.trans h0) k.zero_le
      simpa [map_zero_of_sublinear hsmul] using h1
    rw [Real.norm_of_nonneg hnn]
    rcases k.eq_zero_or_pos with rfl | hk
    · simp [map_zero_of_sublinear hsmul]
    have h := hmin hk.ne' 1
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [min_eq_left ((div_le_one (by positivity)).2 (by simpa using hk1)), Nat.cast_one,
      one_div_mul_eq_div, div_le_iff₀' (by positivity)] at h
    exact h

/-- **Le Cam's Poissonization lemma**: the mean of a sublinear functional of a sum of `n`
independent centered terms with the same law is at most `(1 - exp (-1))⁻¹` times the mean for a
Poisson number of terms with mean `n`. -/
theorem iIndepFun.one_sub_exp_neg_one_mul_integral_comp_sum_range_le
    (hX : ∀ i j, IdentDistrib (X i) (X j) P P) (hi : Integrable (X 0) P)
    (h0 : ∫ ω, X 0 ω ∂P = 0) {n : ℕ} (hn : n ≠ 0) :
    (1 - Real.exp (-1)) * ∫ ω, Φ (∑ i ∈ range n, X i ω) ∂P ≤
      ∫ k, ∫ ω, Φ (∑ i ∈ range k, X i ω) ∂P ∂(poissonMeasure n) := by
  have hnn : 0 ≤ ∫ ω, Φ (∑ i ∈ range n, X i ω) ∂P := by
    simpa [map_zero_of_sublinear hsmul] using hind.monotone_integral_comp_sum_range hΦc hsmul hadd
      (fun i ↦ (hX 0 i).integrable_iff.1 hi) (fun i ↦ (hX i 0).integral_eq.trans h0) n.zero_le
  exact (mul_le_mul_of_nonneg_right
    (one_sub_exp_neg_one_le_integral_min_div_poissonMeasure hn) hnn).trans
    (hind.integral_min_div_mul_integral_comp_sum_range_le hΦc hsmul hadd hX hi h0 hn
      (integrable_poissonMeasure_of_norm_succ_sub_le (g := fun k : ℕ ↦ (k : ℝ)) (C := 1)
        (fun k ↦ by simp) n))

end ProbabilityTheory
