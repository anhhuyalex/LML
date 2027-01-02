/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.UnionBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.SpinGlasses.AssociativeMemory.SignRetrievalThreshold
import LeanMachineLearning.SpinGlasses.AssociativeMemory.SimultaneousRetrieval
import TauCeti.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.SpinGlasses.AssociativeMemory.AttentionEnergy
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# One attention step returns every stored pattern

A dense associative memory stores at most `exp (a N)` random patterns with `N` coordinates. For
small `a` the softmax weight of the right pattern is exponentially close to one, for all queries at
the same time (`SimultaneousRetrieval.lean`). Here this is combined with the bound for the error of
one attention step. So one step moves every query to its pattern, up to an error `exp (-c N)` in the
Euclidean norm, with probability tending to one.

The general statement needs only that the squared norms of the patterns are at most `K N` with
probability tending to one. For signs they are equal to `N`. For Gaussian patterns we use an
exponential moment and a union bound.

## Main results

* `SpinGlasses.exists_tendsto_measureReal_exists_lt_norm_attentionUpdate_sub`: from the softmax
  weights to the error of a step, for random patterns and queries in any inner product spaces.
* `SpinGlasses.tendsto_measureReal_pi_exists_lt_norm_sq_gaussian`: the norms of exponentially many
  Gaussian vectors.
* `SpinGlasses.exists_tendsto_measureReal_attentionUpdate_rademacher`: the same for sign patterns,
  from any bound for the softmax weights, and
  `SpinGlasses.exists_tendsto_measureReal_attentionUpdate_rademacher_of_artanh_le`: for
  `2 a < log 2 - H(ρ)`, where `ρ` is the fraction of wrong signs in a cue.
* `SpinGlasses.exists_tendsto_measureReal_attentionUpdate_gaussian`: Gaussian patterns.

## References

* H. Ramsauer et al., *Hopfield networks is all you need*, ICLR 2021, Lemma A4.
* C. Lucibello and M. Mézard, *Exponential capacity of dense associative memories*, Phys. Rev.
  Lett. 132 (2024), 077301.

The combination of the two, with an error `exp (-c N)` for all patterns at the same time, is not
taken from a source.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real TauCeti TauCeti.Probability
open scoped Topology RealInnerProductSpace

namespace SpinGlasses

variable {β : Type*} {l : Filter β} {κ : β → Type*} [∀ n, Fintype (κ n)]

/-- **From the softmax weights to the error of one attention step.** Let the squared norms of all
patterns be at most `K N`, and let the softmax weights of the right patterns be larger than
`1 - exp (-c N)`, both with probability tending to one as `N → ∞`. Then one attention step moves
every query `x ν`, `ν ∈ A`, to a point at a distance at most `exp (-c' N)` from the pattern `ν`,
with probability tending to one, for some `c' > 0`. -/
theorem exists_tendsto_measureReal_exists_lt_norm_attentionUpdate_sub {E : β → Type*}
    [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)] {Ω : β → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {N : β → ℕ} (hN : Tendsto N l atTop) (lam : ℝ) {ξ x : ∀ n, Ω n → κ n → E n}
    (A : ∀ n, Finset (κ n)) {K : ℝ}
    (hξ : Tendsto (fun n => (P n).real {ω | ∃ μ, K * N n < ‖ξ n ω μ‖ ^ 2}) l (𝓝 0))
    (h : ∃ c > 0, Tendsto (fun n => (P n).real {ω | ∃ ν ∈ A n,
      softmax (fun μ => lam * ⟪ξ n ω μ, x n ω ν⟫) ν ≤ 1 - exp (-(c * N n))}) l (𝓝 0)) :
    ∃ c > 0, Tendsto (fun n => (P n).real {ω | ∃ ν ∈ A n,
      exp (-(c * N n)) < ‖attentionUpdate lam (ξ n ω) (x n ω ν) - ξ n ω ν‖}) l (𝓝 0) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c / 2, half_pos hc, tendsto_measureReal_zero_of_subset
    (tendsto_measureReal_union_zero hξ h) ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).comp hN |>.eventually_ge_atTop
    (8 * K / c ^ 2)] with n hn
  rintro ω ⟨ν, hν, hlt⟩
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  have hnorm (μ : κ n) : ‖ξ n ω μ‖ ≤ √(K * N n) :=
    le_sqrt_of_sq_le (not_lt.1 fun h1 => hcon.1 ⟨μ, h1⟩)
  have hsoft := not_le.1 fun h1 => hcon.2 ⟨ν, hν, h1⟩
  have := Nonempty.intro ν
  have hN0 : (0 : ℝ) ≤ N n := Nat.cast_nonneg _
  -- the norm of the patterns is small compared with the exponential
  have hK : 2 * √(K * N n) ≤ exp (c * N n / 2) := by
    refine abs_le_of_sq_le_sq' ?_ (exp_pos _).le |>.2
    have h1 := quadratic_le_exp_of_nonneg (mul_nonneg hc.le hN0)
    have h2 : 4 * (K * N n) ≤ (c * N n) ^ 2 / 2 := by
      rw [Function.comp_apply, div_le_iff₀ (by positivity)] at hn
      linarith only [mul_le_mul_of_nonneg_right hn hN0]
    have h3 : exp (c * N n / 2) ^ 2 = exp (c * N n) := by
      rw [← exp_natCast_mul]
      congr 1
      push_cast
      ring
    rcases le_or_gt 0 (K * N n) with h4 | h4
    · rw [mul_pow, sq_sqrt h4, h3]
      linarith only [h1, h2, mul_nonneg hc.le hN0]
    · rw [sqrt_eq_zero_of_nonpos h4.le, mul_zero, zero_pow two_ne_zero]
      positivity
  refine hlt.not_ge ((norm_attentionUpdate_sub_le lam hnorm (x n ω ν) ν).trans ?_)
  calc 2 * √(K * N n) * (1 - softmax (fun μ => lam * ⟪ξ n ω μ, x n ω ν⟫) ν)
      ≤ exp (c * N n / 2) * exp (-(c * N n)) :=
        (mul_le_mul_of_nonneg_left (by linarith only [hsoft]) (by positivity)).trans
          (mul_le_mul_of_nonneg_right hK (exp_pos _).le)
    _ = exp (-(c / 2 * N n)) := by
        rw [← exp_add]
        congr 1
        ring

variable {ι : β → Type*} [∀ n, Fintype (ι n)]

/-- **The norms of exponentially many Gaussian vectors.** For at most `exp (a N)` standard Gaussian
vectors with `N` coordinates, all squared norms are at most `4 (a + 1) N`, with probability tending
to one. -/
theorem tendsto_measureReal_pi_exists_lt_norm_sq_gaussian
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) {a : ℝ}
    (hκ : ∀ᶠ n in l, (Fintype.card (κ n) : ℝ) ≤ exp (a * Fintype.card (ι n))) :
    Tendsto (fun n => (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => gaussianReal 0 1).real
      {ξ | ∃ μ, 4 * (a + 1) * Fintype.card (ι n) < ‖WithLp.toLp 2 (ξ μ)‖ ^ 2}) l (𝓝 0) := by
  have hlim : Tendsto (fun n => exp (-(Fintype.card (ι n) / 2 : ℝ))) l (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp
      (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN).atTop_div_const two_pos)
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) (hκ.mono fun n hn => ?_) hlim
  set N : ℝ := (Fintype.card (ι n) : ℝ)
  obtain ⟨hi, hle⟩ := integrable_exp_mul_sum_sq_pi_gaussianReal_and_le (ι := ι n)
    (t := 1 / 4) (by norm_num) le_rfl
  have h1 : (Measure.pi fun _ : ι n => gaussianReal 0 1).real
      {y | 4 * (a + 1) * N < ‖WithLp.toLp 2 y‖ ^ 2} ≤ exp (N / 2 - (a + 1) * N) := by
    have h2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun y => (exp_pos _).le) hi
      (exp ((a + 1) * N))
    rw [exp_sub, le_div_iff₀' (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (measureReal_mono fun y hy => ?_) (exp_pos _).le).trans
      (h2.trans (hle.trans_eq ?_))
    · rw [Set.mem_ofPred_eq, EuclideanSpace.real_norm_sq_eq] at hy
      exact exp_le_exp.2 (by linarith only [hy])
    · congr 1
      ring
  refine (measureReal_le_card_mul_of_forall_exists univ (c := exp (N / 2 - (a + 1) * N))
    (s := {ξ : κ n → ι n → ℝ | ∃ μ, 4 * (a + 1) * N < ‖WithLp.toLp 2 (ξ μ)‖ ^ 2})
    (t := fun μ => (fun ξ : κ n → ι n → ℝ => ξ μ) ⁻¹'
      {y | 4 * (a + 1) * N < ‖WithLp.toLp 2 y‖ ^ 2})
    (fun ξ ⟨μ, hμ⟩ => ⟨μ, mem_univ μ, hμ⟩) fun μ _ => ?_).trans ?_
  · rwa [(measurePreserving_eval _ μ).measureReal_preimage
      (measurableSet_lt measurable_const (by fun_prop)).nullMeasurableSet]
  · rw [card_univ]
    refine (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring

/-- **From the softmax weights to the error of one attention step, for sign patterns.** The cue of
the pattern `ν` has the signs `d ν j * ξ ν j`. If all softmax weights are larger than
`1 - exp (-c N)` with probability tending to one, then one step moves every cue to a distance at
most `exp (-c' N)` from its pattern, with probability tending to one, for some `c' > 0`. -/
theorem exists_tendsto_measureReal_attentionUpdate_rademacher
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) {d : ∀ n, κ n → ι n → ℝ} {lam : ℝ}
    (h : ∃ c > 0, Tendsto (fun n =>
      (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure).real
      {ξ | ∃ ν, softmax (fun μ => lam * ∑ j, ξ μ j * (d n ν j * ξ ν j)) ν ≤
        1 - exp (-(c * Fintype.card (ι n)))}) l (𝓝 0)) :
    ∃ c > 0, Tendsto (fun n =>
      (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure).real
      {ξ | ∃ ν, exp (-(c * Fintype.card (ι n))) <
        ‖attentionUpdate lam (fun μ => WithLp.toLp 2 (ξ μ))
          (WithLp.toLp 2 fun j => d n ν j * ξ ν j) - WithLp.toLp 2 (ξ ν)‖}) l (𝓝 0) := by
  have hstep := exists_tendsto_measureReal_exists_lt_norm_attentionUpdate_sub (K := 1) hN lam
    (P := fun n => Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure)
    (ξ := fun n (ξ : κ n → ι n → ℝ) μ => WithLp.toLp 2 (ξ μ))
    (x := fun n ξ ν => WithLp.toLp 2 fun j => d n ν j * ξ ν j) (fun _ => univ) ?_ ?_
  · simpa only [mem_univ, true_and] using hstep
  · refine tendsto_const_nhds.congr fun n => Eq.symm ?_
    rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
    filter_upwards [Measure.ae_pi_of_ae fun _ : κ n =>
      ae_eq_one_or_eq_neg_one_pi_rademacherMeasure (ι := ι n)] with ξ hξ
    rintro ⟨μ, hμ⟩
    refine hμ.ne' ?_
    rw [EuclideanSpace.real_norm_sq_eq, one_mul, sum_congr rfl fun j _ =>
      show ξ μ j ^ 2 = 1 by rcases hξ μ j with h | h <;> simp [h]]
    simp
  · simpa only [EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial, mul_comm, mem_univ,
      true_and] using h

/-- **One attention step returns all sign patterns.** Let `0 < ρ < 1 / 2`, and let there be at most
`exp (a N)` uniform sign patterns, with `2 a < log 2 - H(ρ)`. The cue of the pattern `ν` has the
signs `d ν j * ξ ν j`, and its overlap with the pattern is at least `(1 - 2 ρ) N`. If
`λ ≥ artanh (1 - 2 ρ)`, then one step moves every cue to a distance at most `exp (-c N)` from its
pattern, with probability tending to one, for some `c > 0`. -/
theorem exists_tendsto_measureReal_attentionUpdate_rademacher_of_artanh_le
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) {a ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hκ : ∀ᶠ n in l, (Fintype.card (κ n) : ℝ) ≤ exp (a * Fintype.card (ι n)))
    (ha : 2 * a < log 2 - binEntropy ρ)
    {d : ∀ n, κ n → ι n → ℝ} (hd : ∀ n ν j, d n ν j = 1 ∨ d n ν j = -1)
    (hm : ∀ n ν, (1 - 2 * ρ) * Fintype.card (ι n) ≤ ∑ j, d n ν j)
    {lam : ℝ} (hlam : artanh (1 - 2 * ρ) ≤ lam) :
    ∃ c > 0, Tendsto (fun n =>
      (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure).real
      {ξ | ∃ ν, exp (-(c * Fintype.card (ι n))) <
        ‖attentionUpdate lam (fun μ => WithLp.toLp 2 (ξ μ))
          (WithLp.toLp 2 fun j => d n ν j * ξ ν j) - WithLp.toLp 2 (ξ ν)‖}) l (𝓝 0) :=
  exists_tendsto_measureReal_attentionUpdate_rademacher hN
    (exists_tendsto_measureReal_pi_exists_softmax_le_rademacher_of_artanh_le hN hρ hκ ha hd hm
      hlam)

/-- **One attention step returns all Gaussian patterns.** For at most `exp (a N)` standard Gaussian
patterns with `a < log 2 / 4`, and for `λ ≥ 1`, one step started at any of the patterns stays at a
distance at most `exp (-c N)` from it, with probability tending to one. So every pattern is almost a
fixed point of the attention map. -/
theorem exists_tendsto_measureReal_attentionUpdate_gaussian
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) {a : ℝ}
    (hκ : ∀ᶠ n in l, (Fintype.card (κ n) : ℝ) ≤ exp (a * Fintype.card (ι n)))
    {lam : ℝ} (hlam : 1 ≤ lam) (ha : a < log 2 / 4) :
    ∃ c > 0, Tendsto (fun n =>
      (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => gaussianReal 0 1).real
      {ξ | ∃ ν, exp (-(c * Fintype.card (ι n))) <
        ‖attentionUpdate lam (fun μ => WithLp.toLp 2 (ξ μ)) (WithLp.toLp 2 (ξ ν)) -
          WithLp.toLp 2 (ξ ν)‖}) l (𝓝 0) := by
  have h := exists_tendsto_measureReal_exists_lt_norm_attentionUpdate_sub hN lam
    (ξ := fun n (ξ : κ n → ι n → ℝ) μ => WithLp.toLp 2 (ξ μ))
    (x := fun n ξ ν => WithLp.toLp 2 (ξ ν)) (fun _ => univ)
    (tendsto_measureReal_pi_exists_lt_norm_sq_gaussian hN hκ) (by
      simpa only [EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial, mul_comm, mem_univ,
        true_and] using
        exists_tendsto_measureReal_pi_exists_softmax_le_gaussian_of_one_le hN hκ hlam ha)
  simpa only [mem_univ, true_and] using h

end SpinGlasses
