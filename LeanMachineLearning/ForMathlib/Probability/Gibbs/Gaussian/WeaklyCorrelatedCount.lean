/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.NegativeMoment
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.HalfspaceMassNegativeMoment
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.LogSumExpLowerBound
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianIsoperimetry
public import LeanMachineLearning.ForMathlib.Probability.IndependentSampleMeasure
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm

/-!
# Large values of a weakly correlated Gaussian family, with a small failure probability

Let `x a` be unit vectors with pairwise inner products at most `c ≤ 1 / 2`, and `g` a standard
Gaussian vector, so that `⟪x a, g⟫` is a standard Gaussian family with correlations at most `c`.
The number of `a` with `⟪x a, g⟫ ≥ s` is at least `n exp (-K s ^ 2)`, except with probability
`exp (-s ^ 2 / (4 c))`. The exponent is large when `c` is small. This improves the bound
`exp (-s ^ 2 / K)` of Corollary 8.2.5 of Talagrand, *Mean Field Models for Spin Glasses*,
Volume II, and gives Section 9.3 of the book. The first step is Talagrand's inequality (8.13); the
set where it holds has measure at least `1 / 2`, so by Gaussian isoperimetry almost every `g` is
close to it, and by a geometric lemma a small displacement changes few of the values much.

## Main results

* `ProbabilityTheory.card_filter_le_inv_of_inner_le`: Talagrand's Lemma 9.3.2, with the
  bound `c⁻¹ - 1` in place of `c⁻¹`. The book allows the level `‖y‖ √(2 c)` also for `y = 0`, where
  the bound fails.
* `ProbabilityTheory.measureReal_card_filter_inner_le_mul_exp_le`: Talagrand's Theorem 9.3.1.
* `ProbabilityTheory.exists_forall_measureReal_card_filter_inner_le_mul_le_pow`: Corollary 9.3.4.
* `ProbabilityTheory.exists_forall_measureReal_measureReal_inner_le_le_pow`: Proposition 9.3.5.
* `ProbabilityTheory.exists_forall_integral_max_measureReal_inner_rpow_neg_le`: Corollary 9.3.6.
-/

public section

open MeasureTheory Metric
open scoped RealInnerProductSpace

universe u v

namespace ProbabilityTheory

/-- **Few vectors of a weakly correlated family have a large inner product with a given vector**
(Talagrand, Volume II, Lemma 9.3.2, which has the weaker bound `c⁻¹`). -/
theorem card_filter_le_inv_of_inner_le {F α : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Fintype α] {x : α → F} {c t : ℝ} {y : F} (hc : 0 < c) (hc1 : c ≤ 1)
    (hx : ∀ a, ‖x a‖ ≤ 1) (hcov : ∀ a a', a ≠ a' → ⟪x a, x a'⟫ ≤ c) (ht : 0 < t)
    (hy : ‖y‖ * √(2 * c) ≤ t) :
    ((Finset.univ.filter fun a => t ≤ ⟪y, x a⟫).card : ℝ) ≤ c⁻¹ - 1 := by
  classical
  set S := Finset.univ.filter fun a => t ≤ ⟪y, x a⟫ with hS
  set k : ℝ := ((S.card : ℕ) : ℝ) with hk
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  have h1 : k * t ≤ ‖y‖ * ‖∑ a ∈ S, x a‖ := by
    refine le_trans ?_ (real_inner_le_norm y _)
    rw [inner_sum, hk, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun a ha => (Finset.mem_filter.1 ha).2
  have h2 : ‖∑ a ∈ S, x a‖ ^ 2 ≤ k * (1 + c * (k - 1)) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    have h (a : α) (ha : a ∈ S) : ⟪x a, ∑ a' ∈ S, x a'⟫ ≤ 1 + c * (k - 1) := by
      rw [inner_sum, ← Finset.add_sum_erase _ _ ha, real_inner_self_eq_norm_sq]
      refine add_le_add (pow_le_one₀ (norm_nonneg _) (hx a)) ?_
      refine (Finset.sum_le_card_nsmul _ _ c fun a' ha' =>
        hcov _ _ (Finset.ne_of_mem_erase ha').symm).trans ?_
      rw [nsmul_eq_mul, mul_comm, Finset.card_erase_of_mem ha,
        Nat.cast_pred (Finset.card_pos.2 ⟨a, ha⟩)]
    refine (Finset.sum_le_card_nsmul _ _ _ h).trans_eq ?_
    rw [nsmul_eq_mul]
  have h3 : ‖y‖ ^ 2 * (2 * c) ≤ t ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hy 2
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at h
  have h4 : (k * t) ^ 2 ≤ ‖y‖ ^ 2 * (k * (1 + c * (k - 1))) :=
    (pow_le_pow_left₀ (by positivity) h1 2).trans (by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  have h5 : t ^ 2 * (2 * c * k ^ 2) ≤ t ^ 2 * (k * (1 + c * (k - 1))) := by
    have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * c)
    have h7 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ k * (1 + c * (k - 1)) from
      mul_nonneg hk0 (by nlinarith))
    nlinarith
  have h8 := le_of_mul_le_mul_left h5 (pow_pos ht 2)
  rcases hk0.eq_or_lt with h | h
  · rw [← h]
    exact sub_nonneg.2 ((one_le_inv₀ hc).2 hc1)
  have h9 : c * (k + 1) ≤ 1 := by nlinarith
  rw [le_sub_iff_add_le, inv_eq_one_div, le_div_iff₀ hc, mul_comm]
  exact h9

/-- A small displacement of `g` loses at most `1 / c` of the values above a level. -/
private theorem card_filter_two_mul_le_add {F α : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Fintype α] {x : α → F} {c s : ℝ} {g g' : F} (hc : 0 < c)
    (hc1 : c ≤ 1) (hx : ∀ a, ‖x a‖ ≤ 1) (hcov : ∀ a a', a ≠ a' → ⟪x a, x a'⟫ ≤ c) (hs : 0 < s)
    (hg : ‖g' - g‖ * √(2 * c) ≤ s) :
    ((Finset.univ.filter fun a => 2 * s ≤ ⟪x a, g'⟫).card : ℝ) ≤
      (Finset.univ.filter fun a => s ≤ ⟪x a, g⟫).card + c⁻¹ := by
  classical
  have h : (Finset.univ.filter fun a => 2 * s ≤ ⟪x a, g'⟫).card ≤
      (Finset.univ.filter fun a => s ≤ ⟪x a, g⟫).card +
        (Finset.univ.filter fun a => s ≤ ⟪g' - g, x a⟫).card := by
    refine (Finset.card_le_card fun a ha => ?_).trans (Finset.card_union_le _ _)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [real_inner_comm (x a), inner_sub_right]
    rcases le_or_gt s ⟪x a, g⟫ with h | h
    · exact .inl h
    · exact .inr (by linarith)
  refine le_trans (Nat.cast_le.2 h) ?_
  rw [Nat.cast_add]
  exact add_le_add le_rfl
    ((card_filter_le_inv_of_inner_le hc hc1 hx hcov hs hg).trans (by linarith))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {α : Type*} [Fintype α] {x : α → E} {c s : ℝ}

/-- Talagrand's inequality (8.13) for a standard Gaussian family: with probability at least `1 / 2`,
many values are at least `2 s`. -/
private theorem half_le_measureReal_card_filter_two_mul [Nonempty α] (hx : ∀ a, ‖x a‖ = 1)
    (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2) (hcov : ∀ a a', a ≠ a' → ⟪x a, x a'⟫ ≤ c) (hs : 1 ≤ s)
    (hn : 65536 * s ^ 2 ≤ Real.log (Fintype.card α)) :
    1 / 2 ≤ (stdGaussian E).real {g | Fintype.card α * Real.exp (-(12288 * s ^ 2)) <
      (Finset.univ.filter fun a => 2 * s ≤ ⟪x a, g⟫).card} := by
  have hG : HasGaussianLaw (fun g : E => fun a => ⟪x a, g⟫) (stdGaussian E) :=
    IsGaussian.hasGaussianLaw_id.map (ContinuousLinearMap.pi fun a => innerSL ℝ (x a))
  have h0 (a : α) : ∫ g, ⟪x a, g⟫ ∂stdGaussian E = 0 :=
    integral_strongDual_stdGaussian (innerSL ℝ (x a))
  have hv (a : α) : ∫ g, ⟪x a, g⟫ ^ 2 ∂stdGaussian E = 1 := by
    simp only [pow_two ⟪x a, _⟫, integral_inner_mul_inner_stdGaussian,
      real_inner_self_eq_norm_sq, hx, one_pow]
  have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs
  have h := measureReal_card_filter_mul_lt_le_le_exp (u := fun a g => ⟪x a, g⟫) (b := 1) (c := c)
    (d := 1) (s := 64 * s) hG h0 hc0 (fun a => (hv a).ge) (fun a => (hv a).le)
    (fun a a' h => (integral_inner_mul_inner_stdGaussian _ _).trans_le (hcov a a' h))
    (by positivity) (by nlinarith) (by nlinarith)
  set B : Set E := {g | Fintype.card α * Real.exp (-(12288 * s ^ 2)) <
    (Finset.univ.filter fun a => 2 * s ≤ ⟪x a, g⟫).card} with hB
  have hBm : MeasurableSet B := by
    refine measurableSet_lt measurable_const ?_
    simp only [Finset.card_filter, Nat.cast_sum]
    refine Finset.measurable_fun_sum _ fun a _ => ?_
    have := measurableSet_le (measurable_const (a := 2 * s))
      ((innerSL ℝ (x a)).continuous.measurable)
    exact Measurable.comp (g := fun n : ℕ => (n : ℝ)) (by fun_prop)
      (Measurable.ite this measurable_const measurable_const)
  have hsmall : (stdGaussian E).real Bᶜ ≤ 2 * Real.exp (-4) := by
    refine (measureReal_mono fun g hg => ?_).trans (h.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 ?_) zero_le_two))
    · simp only [hB, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hg ⊢
      rw [show -(3 * 1 * (64 * s) ^ 2) = -(12288 * s ^ 2) by ring]
      refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun a ha => ?_)) hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      nlinarith
    · rw [neg_le_neg_iff, le_div_iff₀ (by norm_num)]
      have h1 : 1 / 4 ≤ (1 - c) ^ 2 := by nlinarith
      nlinarith [mul_le_mul h1 hs2 zero_le_one (sq_nonneg _)]
  rw [probReal_compl_eq_one_sub hBm] at hsmall
  have h4 : Real.exp (-4) ≤ 1 / 4 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 4])
  linarith

/-- **A weakly correlated Gaussian family has many large values** (Talagrand, Volume II,
Theorem 9.3.1). For `c` small the failure probability `exp (-s ^ 2 / (4 c))` is a high power of
`exp (-s ^ 2)`. -/
theorem measureReal_card_filter_inner_le_mul_exp_le (hx : ∀ a, ‖x a‖ = 1) (hc0 : 0 < c)
    (hc : c ≤ 1 / 2) (hcov : ∀ a a', a ≠ a' → ⟪x a, x a'⟫ ≤ c) (hs : 1 ≤ s)
    (hn : 65536 * s ^ 2 ≤ Real.log (Fintype.card α * c / 2)) :
    (stdGaussian E).real {g | ((Finset.univ.filter fun a => s ≤ ⟪x a, g⟫).card : ℝ) ≤
      Fintype.card α * Real.exp (-(65536 * s ^ 2))} ≤ Real.exp (-(s ^ 2 / (4 * c))) / 2 := by
  have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs
  have hs0 : 0 < s := one_pos.trans_le hs
  have : Nonempty α := by
    by_contra h
    have := not_nonempty_iff.1 h
    simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul, zero_div, Real.log_zero] at hn
    linarith
  set n : ℝ := ((Fintype.card α : ℕ) : ℝ) with hn'
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have hnc : 0 < n * c / 2 := by positivity
  have hlog : 65536 * s ^ 2 ≤ Real.log n := hn.trans (Real.log_le_log hnc (by nlinarith))
  have hexp : Real.exp (65536 * s ^ 2) ≤ n * c / 2 := (Real.le_log_iff_exp_le hnc).1 hn
  have hA := half_le_measureReal_card_filter_two_mul hx hc0.le hc hcov hs hlog
  set r : ℝ := s / √(2 * c) with hr
  have hr0 : 0 < r := by positivity
  have hiso := measureReal_stdGaussian_le_infDist_le hA hr0
  have hr2 : -r ^ 2 / 2 = -(s ^ 2 / (4 * c)) := by
    rw [hr, div_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hr2] at hiso
  refine (measureReal_mono fun g hg => ?_).trans hiso
  by_contra hfar
  simp only [Set.mem_ofPred_eq, not_le] at hfar hg
  have hne := nonempty_of_measureReal_ne_zero (ne_of_gt (lt_of_lt_of_le (by norm_num) hA))
  obtain ⟨g', hg', hd⟩ := (infDist_lt_iff hne).1 hfar
  rw [Set.mem_ofPred_eq] at hg'
  have hsplit := card_filter_two_mul_le_add (x := x) (g := g) (g' := g') hc0 (by linarith)
    (fun a => (hx a).le) hcov hs0 (by
      rw [← dist_eq_norm, dist_comm]
      exact (le_div_iff₀ (by positivity)).1 hd.le)
  have h1 : c⁻¹ ≤ n * Real.exp (-(12288 * s ^ 2)) / 2 := by
    have h2 : Real.exp (12288 * s ^ 2) ≤ n * c / 2 :=
      (Real.exp_le_exp.2 (by nlinarith)).trans hexp
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ hc0]
    have h3 := Real.exp_pos (12288 * s ^ 2)
    rw [show n * (Real.exp (12288 * s ^ 2))⁻¹ / 2 * c = n * c / 2 / Real.exp (12288 * s ^ 2) by
      ring, le_div_iff₀ h3, one_mul]
    exact h2
  have h4 : Real.exp (-(65536 * s ^ 2)) ≤ Real.exp (-(12288 * s ^ 2)) / 2 := by
    have h5 : (2 : ℝ) ≤ Real.exp (53248 * s ^ 2) :=
      le_trans (by nlinarith) (Real.add_one_le_exp _)
    rw [show -(12288 * s ^ 2) = -(65536 * s ^ 2) + 53248 * s ^ 2 by ring, Real.exp_add]
    nlinarith [Real.exp_pos (-(65536 * s ^ 2))]
  have h7 := mul_le_mul_of_nonneg_left h4 hn0.le
  linarith

/-- The level `s` with `exp (-(65536 s ^ 2)) = ε` is at least `1` and at least `τ`, if
`ε ≤ exp (-(K τ ^ 2)) / K` with `K = exp 65536`. -/
private theorem exists_level_of_le_exp_div {K ε τ : ℝ} (hK65 : 65536 ≤ K)
    (hK : Real.log K = 65536) (hε : 0 < ε) (hε2 : ε ≤ Real.exp (-(K * τ ^ 2)) / K) :
    ∃ s : ℝ, 1 ≤ s ∧ τ ≤ s ∧ 65536 * s ^ 2 = Real.log ε⁻¹ := by
  have hK0 : 0 < K := by linarith
  have hlog : K * τ ^ 2 + 65536 ≤ Real.log ε⁻¹ := by
    have h := Real.log_le_log hε hε2
    rw [Real.log_div (Real.exp_pos _).ne' hK0.ne', Real.log_exp, hK] at h
    rw [Real.log_inv]
    linarith
  have h0 : 0 ≤ K * τ ^ 2 := by positivity
  refine ⟨√(Real.log ε⁻¹ / 65536), Real.one_le_sqrt.2 ?_,
    (le_abs_self τ).trans (Real.abs_le_sqrt ?_), ?_⟩
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · rw [le_div_iff₀ (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right hK65 (sq_nonneg τ)]
  · rw [Real.sq_sqrt (div_nonneg (by linarith) (by norm_num))]
    ring

/-- **Few large values are very unlikely** (Talagrand, Volume II, Corollary 9.3.4): for
correlations at most a small universal number, the probability that at most `ε n` values exceed `τ`
is at most `ε ^ 24`. -/
theorem exists_forall_measureReal_card_filter_inner_le_mul_le_pow :
    ∃ c K : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ 1 ≤ K ∧ ∀ (E : Type u) [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (α : Type v) [Fintype α] [Nonempty α] (x : α → E) (ε τ : ℝ), (∀ a, ‖x a‖ = 1) →
      (∀ a a', a ≠ a' → ⟪x a, x a'⟫ ≤ c) → K / Fintype.card α ≤ ε →
      ε ≤ Real.exp (-(K * τ ^ 2)) / K →
      (stdGaussian E).real {g | ((Finset.univ.filter fun a => τ ≤ ⟪x a, g⟫).card : ℝ) ≤
        ε * Fintype.card α} ≤ ε ^ 24 := by
  set c : ℝ := 1 / (96 * 65536) with hc
  have hc0 : 0 < c := by positivity
  set K : ℝ := Real.exp 65536 with hK
  have hK0 : 0 < K := Real.exp_pos _
  have hK65 : 65536 ≤ K := le_trans (by norm_num) (Real.add_one_le_exp _)
  have hKc : 2 / c ≤ K := by
    have h := Real.quadratic_le_exp_of_nonneg (x := 65536) (by norm_num)
    rw [hc]
    exact le_trans (by norm_num) h
  refine ⟨c, K, hc0, by rw [hc]; norm_num, le_trans (by norm_num) hK65, ?_⟩
  intro E _ _ _ _ _ α _ _ x ε τ hx hcov hε1 hε2
  have hn : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hε : 0 < ε := lt_of_lt_of_le (div_pos hK0 hn) hε1
  obtain ⟨s, hs1, hsτ, hs2⟩ := exists_level_of_le_exp_div hK65 (Real.log_exp _) (τ := τ) hε hε2
  have hnc : 65536 * s ^ 2 ≤ Real.log (Fintype.card α * c / 2) := by
    rw [hs2]
    refine Real.log_le_log (inv_pos.2 hε) ?_
    have h1 : 2 / c ≤ ε * Fintype.card α := hKc.trans ((div_le_iff₀ hn).1 hε1)
    rw [div_le_iff₀ hc0] at h1
    rw [inv_eq_one_div, div_le_iff₀ hε]
    linear_combination (1 / 2 : ℝ) * h1
  have hexp : Real.exp (-(65536 * s ^ 2)) = ε := by
    rw [hs2, Real.log_inv, neg_neg, Real.exp_log hε]
  have h := measureReal_card_filter_inner_le_mul_exp_le (x := x) hx hc0 (by rw [hc]; norm_num)
    hcov hs1 hnc
  have hpow : Real.exp (-(s ^ 2 / (4 * c))) = ε ^ 24 := by
    rw [← hexp, ← Real.exp_natCast_mul]
    congr 1
    rw [hc]
    push_cast
    ring
  rw [hexp, hpow] at h
  refine (measureReal_mono fun g hg => ?_).trans (h.trans (half_le_self (pow_nonneg hε.le _)))
  rw [Set.mem_ofPred_eq] at hg ⊢
  rw [mul_comm]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun a ha => ?_)) hg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact hsτ.trans ha

/-- **A weakly correlated Gaussian half-space rarely has a small mass** (Talagrand, Volume II,
Proposition 9.3.5): the mass is at most `ε / 4` with probability at most `4 ε ^ 24`, if the pairs
with a correlation above the universal number `c` have a mass of order at most `ε ^ 2`. -/
theorem exists_forall_measureReal_measureReal_inner_le_le_pow :
    ∃ c K : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ 1 ≤ K ∧ ∀ (E : Type u) [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (T : Type v) [MeasurableSpace T] (G : Measure T) [IsProbabilityMeasure G] (σ : T → E)
      (η ε τ : ℝ), Measurable σ → (∀ t, ‖σ t‖ = 1) →
      (G.prod G).real {q | c < ⟪σ q.1, σ q.2⟫} ≤ η → 8 * K ^ 2 * η ≤ ε ^ 2 → 0 < ε →
      ε ≤ Real.exp (-(K * τ ^ 2)) / K →
      (stdGaussian E).real {g | G.real {t | τ ≤ ⟪σ t, g⟫} ≤ ε / 4} ≤ 4 * ε ^ 24 := by
  obtain ⟨c, K, hc0, hc, hK1, h⟩ :=
    exists_forall_measureReal_card_filter_inner_le_mul_le_pow.{u, 0}
  refine ⟨c, K, hc0, hc, hK1, ?_⟩
  intro E _ _ _ _ _ T _ G _ σ η ε τ hσ hσ1 hG hη hε hε2
  have hK0 : 0 < K := one_pos.trans_le hK1
  have hKε : 1 ≤ K / ε := by
    rw [le_div_iff₀ hε, one_mul]
    have h1 : Real.exp (-(K * τ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hK0.le (sq_nonneg τ)))
    exact hε2.trans (((div_le_one hK0).2 (h1.trans hK1)).trans hK1)
  set n : ℕ := ⌈K / ε⌉₊ with hn
  have hn0 : 0 < n := Nat.ceil_pos.2 (one_pos.trans_le hKε)
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hnle : (n : ℝ) ≤ 2 * (K / ε) := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hKε)]
  set D : Set (T × T) := {q | ⟪σ q.1, σ q.2⟫ ≤ c} with hD
  have hDm : MeasurableSet D := measurableSet_le (by fun_prop) measurable_const
  have hη0 : 0 ≤ η := measureReal_nonneg.trans hG
  have hDη : 1 - η ≤ (G.prod G).real D := by
    have he : D = {q : T × T | c < ⟪σ q.1, σ q.2⟫}ᶜ := by ext q; simp [hD]
    rw [he, probReal_compl_eq_one_sub (measurableSet_lt measurable_const (by fun_prop))]
    linarith
  have hQ := one_sub_le_measureReal_pi_forall_and_pairwise (ι := Fin n) (B := Set.univ) (D := D)
    .univ hDm (G := G) (η := η) (by rw [probReal_univ]; linarith) hDη
  have hQm : MeasurableSet {t : Fin n → T |
      (∀ a, t a ∈ (Set.univ : Set T)) ∧ ∀ a a', a ≠ a' → (t a, t a') ∈ D} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.iInter fun a => measurable_pi_apply a .univ).inter (.iInter fun a =>
      .iInter fun a' => .iInter fun _ =>
        ((measurable_pi_apply a).prodMk (measurable_pi_apply a')) hDm)
  have hsmall : (n : ℝ) ^ 2 * η ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ n.cast_nonneg hnle 2) hη0
    refine h1.trans ?_
    rw [show (2 * (K / ε)) ^ 2 * η = 4 * K ^ 2 * η / ε ^ 2 by ring, div_le_iff₀ (pow_pos hε 2)]
    linarith
  rw [Fintype.card_fin] at hQ
  refine measureReal_measureReal_le_le_of_sample (ι := Fin n) (A := {z : T × E | τ ≤ ⟪σ z.1, z.2⟫})
    (measurableSet_le measurable_const (by fun_prop)) hQm (by linarith) hε fun t ht => ?_
  exact h E (Fin n) (fun a => σ (t a)) ε τ (fun a => hσ1 _) (fun a a' h => ht.2 a a' h)
    (by rw [Fintype.card_fin, div_le_iff₀ (Nat.cast_pos.2 hn0), mul_comm, ← div_le_iff₀ hε]
        exact Nat.le_ceil _) hε2

/-- A lower tail `P (mass ≤ x) ≤ 4 (4 x) ^ 24` for `x ≥ b` gives the mass truncated from below at
`b` a polynomial lower tail at every level. -/
private theorem measureReal_max_le_le_rpow {E T : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [MeasurableSpace T]
    {G : Measure T} {σ : T → E} {b τ ε₀ x : ℝ} (hε₀ : 0 < ε₀)
    (hε₀1 : ε₀ ≤ 1)
    (h : ∀ y, 0 < y → b ≤ y → 4 * y ≤ ε₀ →
      (stdGaussian E).real {g | G.real {t | τ ≤ ⟪σ t, g⟫} ≤ y} ≤ 4 * (4 * y) ^ 24)
    (hx : 0 < x) (hxx : x ≤ ε₀ / 8) :
    (stdGaussian E).real {g | max b (G.real {t | τ ≤ ⟪σ t, g⟫}) ≤ x} ≤
      (x / (ε₀ / 8)) ^ (24 : ℝ) := by
  rw [show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rcases lt_or_ge x b with hxb | hbx
  · have he : {g : E | max b (G.real {t | τ ≤ ⟪σ t, g⟫}) ≤ x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun g hg => (hxb.trans_le (le_max_left _ _)).not_ge hg
    rw [he, measureReal_empty]
    positivity
  have hsub : {g : E | max b (G.real {t | τ ≤ ⟪σ t, g⟫}) ≤ x} ⊆
      {g | G.real {t | τ ≤ ⟪σ t, g⟫} ≤ x} := fun g (hg : _ ≤ x) => (le_max_right _ _).trans hg
  refine (measureReal_mono hsub).trans ((h x hx hbx (by linarith)).trans ?_)
  have h2 : 8 * x ≤ x / (ε₀ / 8) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h2 24)
  rw [mul_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hx.le 24)

/-- **A negative moment of the mass of a random half-space** (Talagrand, Volume II,
Corollary 9.3.6). If the pairs with a correlation above the universal number `c` have a mass of
order at most `b ^ 2`, the mass truncated from below at `b` has an inverse twelfth moment of order
at most `exp (C τ ^ 2)`. -/
theorem exists_forall_integral_max_measureReal_inner_rpow_neg_le :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ 0 < C ∧ ∀ (E : Type u) [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (T : Type v) [MeasurableSpace T] (G : Measure T) [IsProbabilityMeasure G] (σ : T → E)
      (η b τ : ℝ), Measurable σ → (∀ t, ‖σ t‖ = 1) →
      (G.prod G).real {q | c < ⟪σ q.1, σ q.2⟫} ≤ η → C * η ≤ b ^ 2 → 0 < b →
      Integrable (fun g => max b (G.real {t | τ ≤ ⟪σ t, g⟫}) ^ (-12 : ℝ)) (stdGaussian E) ∧
        ∫ g, max b (G.real {t | τ ≤ ⟪σ t, g⟫}) ^ (-12 : ℝ) ∂stdGaussian E ≤
          C * Real.exp (C * τ ^ 2) := by
  obtain ⟨c, K, hc0, hc, hK1, h⟩ :=
    exists_forall_measureReal_measureReal_inner_le_le_pow.{u, v}
  have hK0 : 0 < K := one_pos.trans_le hK1
  set C : ℝ := 2 * (8 * K) ^ 12 with hC
  have hKC : 12 * K ≤ C ∧ K ^ 2 ≤ C := by
    have h8 : 8 * K ≤ (8 * K) ^ 12 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : K ^ 2 ≤ (8 * K) ^ 12 :=
      (pow_le_pow_right₀ hK1 (by norm_num : 2 ≤ 12)).trans
        (pow_le_pow_left₀ hK0.le (by linarith) 12)
    have h0 : 0 ≤ (8 * K) ^ 12 := by positivity
    constructor <;> linarith
  refine ⟨c, C, hc0, hc, by positivity, ?_⟩
  intro E _ _ _ _ _ T _ G _ σ η b τ hσ hσ1 hG hη hb
  set ε₀ : ℝ := Real.exp (-(K * τ ^ 2)) / K with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  have hε₀1 : ε₀ ≤ 1 := (div_le_one hK0).2
    ((Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))).trans hK1)
  have hη0 : 0 ≤ η := measureReal_nonneg.trans hG
  have hm : Measurable fun g => max b (G.real {t | τ ≤ ⟪σ t, g⟫}) :=
    measurable_const.max (measurable_measureReal_setOf_le (G := G)
      (u := fun t g => ⟪σ t, g⟫)
      (continuous_inner.measurable2 (hσ.comp measurable_fst) measurable_snd) τ)
  have htail (x : ℝ) (hx : 0 < x) (hxx : x ≤ ε₀ / 8) :=
    measureReal_max_le_le_rpow (G := G) (σ := σ) (τ := τ) hε₀0 hε₀1
      (fun y hy hbx hyy => by
        have hηy : 8 * K ^ 2 * η ≤ (4 * y) ^ 2 := by
          have h1 : K ^ 2 * η ≤ y ^ 2 :=
            (mul_le_mul_of_nonneg_right hKC.2 hη0).trans
              (hη.trans (pow_le_pow_left₀ hb.le hbx 2))
          nlinarith
        have h1 := h E T G σ η (4 * y) τ hσ hσ1 hG hηy (by positivity) (by linarith)
        rwa [show 4 * y / 4 = y by ring] at h1) hx hxx
  obtain ⟨hint, hle⟩ := integrable_rpow_neg_of_measureReal_le_le (P := stdGaussian E) (c := 24)
    (k := 12) hm.aemeasurable (.of_forall fun g => hb.le.trans (le_max_left _ _))
    (by positivity : 0 < ε₀ / 8) (by norm_num) (by norm_num) htail
  refine ⟨hint, hle.trans ?_⟩
  have h3 : (ε₀ / 8) ^ (-12 : ℝ) = (8 * K) ^ 12 * Real.exp (12 * K * τ ^ 2) := by
    rw [Real.rpow_neg (by positivity), show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← inv_pow,
      show (ε₀ / 8)⁻¹ = 8 * K * Real.exp (K * τ ^ 2) by
        rw [hε₀, Real.exp_neg]; field_simp,
      mul_pow, ← Real.exp_natCast_mul]
    push_cast
    ring_nf
  rw [h3, show (24 : ℝ) / (24 - 12) = 2 by norm_num, mul_right_comm, mul_comm _ (2 : ℝ), ← hC]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right hKC.1 (sq_nonneg τ))) (by positivity)

end ProbabilityTheory
