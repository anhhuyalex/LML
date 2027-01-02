/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.MaximumLowerBound
import TauCeti.Probability.Moments.SubGaussian.Gaussian.Real

/-!
# The maximum of `N` independent Gaussian variables is close to `√(2 log N)`

If `N` independent standard Gaussian variables are given for each `N`, then their maximum divided by
`√(2 log N)` converges to `1` in probability. The upper half is the union bound. It needs only
sub-Gaussian variables, and no independence.

## Main results

* `ProbabilityTheory.measureReal_exists_mul_sqrt_log_card_le`: the upper half.
* `ProbabilityTheory.tendstoInMeasure_sup'_div_sqrt_two_mul_log`: the convergence.

## References

* R. van Handel, *Probability in High Dimension*, Problem 5.1(g).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- If `N ≥ 1` variables are sub-Gaussian with variance proxy `1`, then one of them is at least
`c √(log N)` with probability at most `N ^ (1 - c² / 2)`, for `c ≥ 0`. The variables may be
dependent. -/
theorem measureReal_exists_mul_sqrt_log_card_le {κ : Type*} [Fintype κ] [Nonempty κ] {Z : κ → Ω → ℝ}
    (hZ : ∀ i, HasSubgaussianMGF (Z i) 1 P) {c : ℝ} (hc : 0 ≤ c) :
    P.real {ω | ∃ i, c * √(Real.log (Fintype.card κ)) ≤ Z i ω} ≤
      (Fintype.card κ : ℝ) ^ (1 - c ^ 2 / 2) := by
  have hcard : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hlog : 0 ≤ Real.log (Fintype.card κ) := Real.log_natCast_nonneg _
  have hset : {ω | ∃ i, c * √(Real.log (Fintype.card κ)) ≤ Z i ω} =
      ⋃ i ∈ Finset.univ, {ω | c * √(Real.log (Fintype.card κ)) ≤ Z i ω} := by ext; simp
  rw [hset]
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ ↦
    (hZ i).measure_ge_le (by positivity)).trans_eq ?_)
  rw [Finset.card_univ, nsmul_eq_mul, mul_pow, Real.sq_sqrt hlog]
  rw [sub_eq_add_neg, Real.rpow_add hcard, Real.rpow_one, Real.rpow_def_of_pos hcard]
  congr 2
  push_cast
  ring

/-- **The maximum of independent Gaussian variables** (van Handel, Problem 5.1(g)): let the vector
`Y n` have `|κ n|` independent standard Gaussian coordinates, with `|κ n| → ∞` along a
filter. Then `max_i (Y n)_i / √(2 log |κ n|) → 1` in probability. The joint law of the vectors is
arbitrary. -/
theorem tendstoInMeasure_sup'_div_sqrt_two_mul_log {T : Type*} {l : Filter T} {κ : T → Type*}
    [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)] {Y : (n : T) → Ω → κ n → ℝ}
    (hY : ∀ n, HasLaw (Y n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hκ : Tendsto (fun n ↦ Fintype.card (κ n)) l atTop) :
    TendstoInMeasure P (fun n ω ↦ Finset.univ.sup' Finset.univ_nonempty (Y n ω) /
      √(2 * Real.log (Fintype.card (κ n)))) l fun _ ↦ 1 := by
  rcases isEmpty_or_nonempty T with hT | ⟨⟨n₀⟩⟩
  · rw [l.filter_eq_bot_of_isEmpty]
    exact fun _ _ ↦ tendsto_bot
  have hP : IsProbabilityMeasure P := (hY n₀).isProbabilityMeasure
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have hκ' : Tendsto (fun n ↦ (Fintype.card (κ n) : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hκ
  have h2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  obtain ⟨b, hb, hlow⟩ := exists_measureReal_pi_gaussianReal_forall_lt_le
    (mul_lt_of_lt_one_left h2 (sub_lt_self 1 (half_pos hε)))
  -- the bounds for the two tails tend to zero
  have hlim : Tendsto (fun n ↦ Real.exp (-(Fintype.card (κ n) : ℝ) ^ b) +
      (Fintype.card (κ n) : ℝ) ^ (1 - ((1 + ε) * √2) ^ 2 / 2)) l (𝓝 0) := by
    have hexp : 0 < -(1 - ((1 + ε) * √2) ^ 2 / 2) := by
      rw [mul_pow, Real.sq_sqrt two_pos.le]
      nlinarith
    have h := (tendsto_rpow_neg_atTop hexp).comp hκ'
    rw [neg_neg] at h
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop hb).comp hκ')).add h
  refine squeeze_zero' (Eventually.of_forall fun n ↦ measureReal_nonneg) ?_ hlim
  filter_upwards [hκ.eventually hlow, hκ.eventually_ge_atTop 2] with n hn h2n
  have hlog : 0 < Real.log (Fintype.card (κ n)) := Real.log_pos (by exact_mod_cast h2n)
  have hsqrt : √(2 * Real.log (Fintype.card (κ n))) = √2 * √(Real.log (Fintype.card (κ n))) :=
    Real.sqrt_mul two_pos.le _
  have hr : 0 < √2 * √(Real.log (Fintype.card (κ n))) := by positivity
  have hupper := measureReal_exists_mul_sqrt_log_card_le (P := P) (Z := fun i ω ↦ Y n ω i)
    (fun i ↦ ((measurePreserving_eval (fun _ : κ n ↦ gaussianReal 0 1) i).hasLaw.fun_comp
      (hY n)).hasSubgaussianMGF) (c := (1 + ε) * √2) (by positivity)
  have hlower := hn (κ n) rfl
  rw [← (hY n).measureReal_eq (by measurability)] at hlower
  refine (measureReal_mono fun ω hω ↦ ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add hlower hupper))
  rw [mem_ofPred_eq, hsqrt, Real.dist_eq] at hω
  rw [le_abs, le_sub_iff_add_le, neg_sub] at hω
  rw [le_sub_comm, le_div_iff₀ hr, div_le_iff₀ hr] at hω
  rcases hω with h | h
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Y n ω)
    refine Or.inr ⟨i, ?_⟩
    rw [hi] at h
    linarith
  · refine Or.inl fun i ↦ ?_
    have h1 := Finset.le_sup' (Y n ω) (Finset.mem_univ i)
    nlinarith

end ProbabilityTheory
