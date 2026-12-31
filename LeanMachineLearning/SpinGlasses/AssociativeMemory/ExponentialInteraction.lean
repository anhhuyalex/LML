/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.BinaryEntropyTanh
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpDominatesLinear
public import LeanMachineLearning.SpinGlasses.AssociativeMemory.InteractionFunction
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# The exponential capacity of an associative memory

The interaction function is `F x = exp (λ x)`. The patterns have independent uniform signs on `N`
sites. The start is a pattern in which some signs are reversed, so that its overlap with the
pattern is at least `m N`. One update of every neuron restores the pattern, for exponentially many
patterns. The number of patterns is limited by the function `I m = log 2 - H ((1 + m) / 2)`, where
`H` is the binary entropy. This is the rate function for the mean of independent signs.

* If the number of patterns is at most `exp (α N)` with `2 α < I (1 - 2 ρ)`, then all patterns are
  restored from a fraction `ρ` of wrong signs. This is the theorem of Demircigil, Heusel, Löwe,
  Upgang and Vermet for `λ = 1`. It holds for every `λ ≥ 1 / 2`.
* For smaller `λ`, and for a smaller set of patterns, the condition has two parts. The first one is
  that no other pattern has the overlap `m N` with the start. The second one is that the sum of the
  other patterns is below the signal. It is `α < θ m - log cosh θ` for some `θ ∈ [0, 2 λ]`.

The proof differs from the one in the paper. There, the number of patterns with a large overlap is
estimated, and an inequality is used that fails for `α` near the threshold. Here, Bernstein's
inequality is applied to the noise, truncated at an overlap that is a little smaller than `m N`.

## Main results

* `SpinGlasses.measureReal_exists_interactionField_exp_le`: the bound for finite `N`.
* `SpinGlasses.tendsto_measureReal_exists_sign_interactionField_exp`: the limit, for every `λ > 0`
  and every set of pairs (pattern, site).
* `SpinGlasses.tendsto_measureReal_exists_sign_interactionField_exp_of_card_flips_le`: all patterns
  are restored, for `λ ≥ 1 / 2` and `2 α < I (1 - 2 ρ) = log 2 - H ρ`.
* `SpinGlasses.tendsto_measureReal_exists_sign_interactionField_exp_self`: all patterns are fixed
  points, for `λ ≥ 1 / 2` and `α < log 2 / 2`.

* `SpinGlasses.log_two_sub_binEntropy_lt_and_lt_log_two_div_two`: an inequality of the published
  proof fails near the threshold.

## References

* M. Demircigil, J. Heusel, M. Löwe, S. Upgang and F. Vermet, *On a model of associative memory
  with huge storage capacity*, J. Stat. Phys. 168 (2017), 288–299, Theorem 1.3.
-/

public section

open MeasureTheory ProbabilityTheory Finset Function Filter Real TauCeti.Probability
open scoped Topology

namespace SpinGlasses

section FiniteSize

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

private theorem exp_add_one_sub_exp_sub_one (lam y : ℝ) :
    exp (lam * (y + 1)) - exp (lam * (y - 1)) = 2 * sinh lam * exp (lam * y) := by
  have h1 : exp (lam * (y + 1)) = exp lam * exp (lam * y) := by
    rw [← exp_add]
    ring_nf
  have h2 : exp (lam * (y - 1)) = exp (-lam) * exp (lam * y) := by
    rw [← exp_add]
    ring_nf
  rw [h1, h2, sinh_eq]
  ring

/-- The truncated second moment of the exponential interaction. On the event of the truncation, the
square `exp (2 λ (S - x N))` is at most `exp (θ (S - x N))`, for `θ ≤ 2 λ`. -/
private theorem integral_indicator_sq_exp_le (s : Finset ι) {lam c x θ : ℝ} (hlam : 0 < lam)
    (hc : 0 < c) (hθ : θ ≤ 2 * lam) :
    ∫ y, {z : ℝ | |z| ≤ c * exp (lam * (x * Fintype.card ι))}.indicator (· ^ 2)
        (c * exp (lam * ∑ j ∈ s, y j)) ∂(Measure.pi fun _ : ι => rademacherMeasure) ≤
      (c * exp (lam * (x * Fintype.card ι))) ^ 2 *
        exp (-(Fintype.card ι * (θ * x - log (cosh θ)))) := by
  set B := c * exp (lam * (x * Fintype.card ι)) with hB
  have hB0 : 0 < B := by positivity
  refine (integral_mono_of_nonneg (ae_of_all _ fun y => Set.indicator_nonneg
    (fun z _ => sq_nonneg z) _) ((integrable_exp_mul_sum_sub_pi_rademacherMeasure s θ
      (x * Fintype.card ι)).const_mul (B ^ 2)) (ae_of_all _ fun y => ?_)).trans ?_
  · refine Set.indicator_apply_le' (fun h => ?_) fun _ => by positivity
    have h : c * exp (lam * ∑ j ∈ s, y j) ≤ B := (le_abs_self _).trans h
    have hG : c * exp (lam * ∑ j ∈ s, y j) =
        B * exp (lam * (∑ j ∈ s, y j - x * Fintype.card ι)) := by
      rw [hB, mul_assoc c, ← exp_add]
      congr 2
      ring
    rw [hG] at h ⊢
    rw [mul_le_iff_le_one_right hB0, exp_le_one_iff] at h
    have h' := nonpos_of_mul_nonpos_right h hlam
    rw [mul_pow, ← exp_natCast_mul]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (sq_nonneg B)
    push_cast
    linarith [mul_le_mul_of_nonpos_right hθ h']
  · rw [integral_const_mul]
    gcongr
    exact integral_exp_mul_sum_sub_pi_rademacherMeasure_le _ θ x

/-- **The exponential interaction, finite size.** Let the overlap of every start with its pattern be
at least `m N`. For a level `x`, for `θ₁ ≥ 0` and `θ₂ ∈ [0, 2 λ]`, the first term of the bound is
the probability that another pattern has an overlap larger than `x N`. The second term is the
probability that the patterns with smaller overlaps outweigh the signal. -/
theorem measureReal_exists_interactionField_exp_le [DecidableEq ι] {R : Measure (κ → ι → ℝ)}
    [IsProbabilityMeasure R] (hd : ∀ᵐ d ∂R, ∀ ν j, d ν j = 1 ∨ d ν j = -1) (A : Finset (κ × ι))
    {lam m x θ₁ θ₂ : ℝ} (hlam : 0 < lam)
    (hm : ∀ᵐ d ∂R, ∀ p ∈ A, m * Fintype.card ι ≤ ∑ j, d p.1 j)
    (hθ₁ : 0 ≤ θ₁) (hθ₂ : θ₂ ∈ Set.Icc 0 (2 * lam))
    (hN : Fintype.card κ * exp (-(Fintype.card ι * (θ₂ * x - log (cosh θ₂)))) ≤
      exp (lam * ((m - x) * Fintype.card ι - 1))) :
    (R.prod (Measure.pi fun _ : κ => Measure.pi fun _ : ι => rademacherMeasure)).real
        {q | ∃ p ∈ A, q.2 p.1 p.2 * interactionField (fun y => exp (lam * y)) q.2
          (fun j => q.1 p.1 j * q.2 p.1 j) p.2 ≤ 0} ≤
      A.card * (Fintype.card κ * exp (-(Fintype.card ι * (θ₁ * x - log (cosh θ₁)))) +
        exp (-(3 / 8 * exp (lam * ((m - x) * Fintype.card ι - 1))))) := by
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set c := 2 * sinh lam with hc
  have hc0 : 0 < c := mul_pos two_pos (sinh_pos_iff.2 hlam)
  set B := c * exp (lam * (x * N)) with hBdef
  have hB0 : 0 < B := by positivity
  set r := exp (lam * ((m - x) * N - 1)) with hr
  have hr0 : 0 < r := exp_pos _
  have hs : r * B = c * exp (lam * (m * N - 1)) := by
    rw [hr, hBdef, mul_left_comm, ← exp_add]
    ring_nf
  have habs (y : ℝ) : |c * exp (lam * y)| = c * exp (lam * y) := abs_of_pos (by positivity)
  have hG (y : ℝ) : c * exp (lam * y) = B * exp (lam * (y - x * N)) := by
    rw [hBdef, mul_assoc c, ← exp_add]
    congr 2
    ring
  refine (measureReal_exists_mul_interactionField_nonpos_le (by fun_prop) hd A
    (s := r * B) (B := B) (τ := exp (-(N * (θ₁ * x - log (cosh θ₁)))))
    (v := B ^ 2 * exp (-(N * (θ₂ * x - log (cosh θ₂))))) (by positivity) hB0 ?_ (fun i => ?_)
    fun i => ?_).trans ?_
  · filter_upwards [hd, hm] with d hd hm p hp
    rw [exp_add_one_sub_exp_sub_one, hs]
    have h1 := add_sum_erase univ (d p.1) (mem_univ p.2)
    have h2 : d p.1 p.2 ≤ 1 := by rcases hd p.1 p.2 with h | h <;> linarith
    gcongr
    linarith [hm p hp]
  · simp only [exp_add_one_sub_exp_sub_one]
    refine (measureReal_mono fun y hy => ?_).trans
      (measureReal_pi_rademacherMeasure_lt_sum_le (univ.erase i) hθ₁ x)
    have hy : B < c * exp (lam * ∑ j ∈ univ.erase i, y j) := (habs _) ▸ hy
    rw [hG, lt_mul_iff_one_lt_right hB0, one_lt_exp_iff, mul_pos_iff_of_pos_left hlam] at hy
    exact sub_pos.1 hy
  · simp only [exp_add_one_sub_exp_sub_one]
    exact integral_indicator_sq_exp_le (univ.erase i) hlam hc0 hθ₂.2
  · gcongr
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ 3 / 4 * r * B ^ 2)]

end FiniteSize

section Limit

variable {α : Type*} {l : Filter α} {κ ι : α → Type*} [∀ n, Fintype (κ n)] [∀ n, Fintype (ι n)]
  [∀ n, DecidableEq (ι n)]
  {R : ∀ n, Measure (κ n → ι n → ℝ)} [∀ n, IsProbabilityMeasure (R n)]

/-- **Retrieval with the exponential interaction.** There are at most `exp (a N)` patterns, and
`A` is a set of at most `exp (g N)` pairs (pattern, site). The start for the pattern `ν` is
`d ν j * ξ ν j` with random signs `d` that are independent of the patterns, and its overlap with the
pattern is at least `m N`. If `a + g < θ₁ m - log cosh θ₁` for some `θ₁ ≥ 0`, and
`a < θ₂ m - log cosh θ₂` for some `θ₂ ∈ [0, 2 λ]`, then one update gives the value of the pattern at
all pairs in `A`, with probability tending to one. -/
theorem tendsto_measureReal_exists_sign_interactionField_exp
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) {lam m a g : ℝ} (hlam : 0 < lam)
    (hκ : ∀ᶠ n in l, (Fintype.card (κ n) : ℝ) ≤ exp (a * Fintype.card (ι n)))
    {A : ∀ n, Finset (κ n × ι n)}
    (hA : ∀ᶠ n in l, ((A n).card : ℝ) ≤ exp (g * Fintype.card (ι n)))
    (hd : ∀ n, ∀ᵐ d ∂R n, ∀ ν j, d ν j = 1 ∨ d ν j = -1)
    (hm : ∀ n, ∀ᵐ d ∂R n, ∀ p ∈ A n, m * Fintype.card (ι n) ≤ ∑ j, d p.1 j) {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 ≤ θ₁) (h₁ : a + g < θ₁ * m - log (cosh θ₁)) (hθ₂ : θ₂ ∈ Set.Icc 0 (2 * lam))
    (h₂ : a < θ₂ * m - log (cosh θ₂)) :
    Tendsto (fun n =>
      ((R n).prod (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure)).real
        {q | ∃ p ∈ A n, Real.sign (interactionField (fun y => exp (lam * y)) q.2
          (fun j => q.1 p.1 j * q.2 p.1 j) p.2) ≠ q.2 p.1 p.2}) l (𝓝 0) := by
  have hN' : Tendsto (fun n => (Fintype.card (ι n) : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  -- a level `x` below `m` at which both conditions still hold
  obtain ⟨x, hx1, hx2, hxm⟩ : ∃ x, a + g < θ₁ * x - log (cosh θ₁) ∧
      a < θ₂ * x - log (cosh θ₂) ∧ x < m := by
    have hc (θ : ℝ) : Tendsto (fun x => θ * x - log (cosh θ)) (𝓝[<] m)
        (𝓝 (θ * m - log (cosh θ))) :=
      (Continuous.tendsto (by fun_prop) m).mono_left nhdsWithin_le_nhds
    exact (((hc θ₁).eventually_const_lt h₁).and (((hc θ₂).eventually_const_lt h₂).and
      self_mem_nhdsWithin)).exists
  have hT1 : Tendsto (fun n => exp (-((θ₁ * x - log (cosh θ₁) - (a + g)) *
      (Fintype.card (ι n) : ℝ)))) l (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (hN'.const_mul_atTop (sub_pos.2 hx1))
  have hT2 : Tendsto (fun n => exp (g * (Fintype.card (ι n) : ℝ) -
      3 / 8 * exp (-lam) * exp (lam * (m - x) * (Fintype.card (ι n) : ℝ)))) l (𝓝 0) :=
    tendsto_exp_atBot.comp ((tendsto_mul_sub_mul_exp_atBot g (mul_pos hlam (sub_pos.2 hxm))
      (by positivity)).comp hN')
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (by simpa using hT1.add hT2)
  filter_upwards [hκ, hA, hN'.eventually_ge_atTop (1 / (m - x))] with n hκ hA hNn
  have hNn : 1 ≤ (m - x) * (Fintype.card (ι n) : ℝ) := by
    rwa [div_le_iff₀' (sub_pos.2 hxm)] at hNn
  refine (measureReal_exists_sign_interactionField_ne_le _ (R n) (A n)).trans
    ((measureReal_exists_interactionField_exp_le (hd n) (A n) (x := x) hlam (hm n) hθ₁ hθ₂
      ?_).trans ?_)
  · refine (mul_le_mul_of_nonneg_right hκ (exp_pos _).le).trans ?_
    rw [← exp_add]
    refine exp_le_exp.2 (le_trans ?_ (mul_nonneg hlam.le (sub_nonneg.2 hNn)))
    linarith [mul_nonneg (sub_pos.2 hx2).le (Nat.cast_nonneg (α := ℝ) (Fintype.card (ι n)))]
  · refine (mul_le_mul_of_nonneg_right hA (by positivity)).trans ?_
    rw [mul_add]
    refine add_le_add ?_ (le_of_eq ?_)
    · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ (exp_pos _).le)
        (exp_pos _).le).trans_eq ?_
      rw [← exp_add, ← exp_add]
      ring_nf
    · rw [← exp_add, mul_assoc, ← exp_add]
      ring_nf

/-- **Retrieval from a fraction `ρ` of wrong signs, for `λ ≥ 1 / 2`.** There are at most
`exp (a N)` patterns, and `A` is a set of at most `exp (g N)` pairs (pattern, site). If
`a + g < log 2 - H ρ`, with the binary entropy `H`, and `a < (1 - 2 ρ)² / 2`, then one update gives
the value of the pattern at all pairs in `A`, with probability tending to one. The wrong signs are
random or fixed, and they do not depend on the patterns. -/
theorem tendsto_measureReal_exists_mem_sign_interactionField_exp_of_card_flips_le
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) {lam ρ a g : ℝ} (hlam : 1 / 2 ≤ lam)
    (hρ : ρ ∈ Set.Icc 0 (1 / 2)) (hag : a + g < log 2 - binEntropy ρ)
    (ha : a < (1 - 2 * ρ) ^ 2 / 2)
    (hκ : ∀ᶠ n in l, (Fintype.card (κ n) : ℝ) ≤ exp (a * Fintype.card (ι n)))
    {A : ∀ n, Finset (κ n × ι n)}
    (hA : ∀ᶠ n in l, ((A n).card : ℝ) ≤ exp (g * Fintype.card (ι n)))
    (hd : ∀ n, ∀ᵐ d ∂R n, ∀ ν j, d ν j = 1 ∨ d ν j = -1)
    (hflip : ∀ n, ∀ᵐ d ∂R n, ∀ ν, ((univ.filter fun j => d ν j = -1).card : ℝ) ≤
      ρ * Fintype.card (ι n)) :
    Tendsto (fun n =>
      ((R n).prod (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure)).real
        {q | ∃ p ∈ A n, Real.sign (interactionField (fun y => exp (lam * y)) q.2
          (fun j => q.1 p.1 j * q.2 p.1 j) p.2) ≠ q.2 p.1 p.2}) l (𝓝 0) := by
  have hm0 : 0 ≤ 1 - 2 * ρ := by linarith [hρ.2]
  have hm1 : 1 - 2 * ρ ≤ 1 := by linarith [hρ.1]
  obtain ⟨θ, hθ, h₁⟩ := exists_nonneg_lt_mul_sub_log_cosh hm0 hm1 (a := a + g) (by
    rwa [show (1 + (1 - 2 * ρ)) / 2 = 1 - ρ by ring, binEntropy_one_sub])
  have hlc : log (cosh (1 - 2 * ρ)) ≤ (1 - 2 * ρ) ^ 2 / 2 := by
    rw [log_le_iff_le_exp (cosh_pos _)]
    exact cosh_le_exp_half_sq _
  refine tendsto_measureReal_exists_sign_interactionField_exp hN (by linarith) hκ hA hd
    (fun n => ?_) hθ h₁ (θ₂ := 1 - 2 * ρ) ⟨hm0, by linarith⟩ (by linarith)
  filter_upwards [hd n, hflip n] with d hd hflip p _
  have h (j : ι n) : d p.1 j = 1 - 2 * if d p.1 j = -1 then 1 else 0 := by
    rcases hd p.1 j with h | h <;> norm_num [h]
  rw [sum_congr rfl fun j _ => h j, sum_sub_distrib, ← mul_sum, sum_boole]
  simp only [sum_const, nsmul_eq_mul, card_univ]
  linarith [hflip p.1]

/-- **The exponential capacity of an associative memory** (Demircigil, Heusel, Löwe, Upgang and
Vermet, Theorem 1.3, where `λ = 1`). There are at most `exp (a N)` patterns. In each of them at most
`ρ N` signs are reversed, with `ρ ≤ 1 / 2`. If `2 a < log 2 - H ρ`, with the binary entropy `H`,
then one update of every neuron restores all patterns, with probability tending to one. -/
theorem tendsto_measureReal_exists_sign_interactionField_exp_of_card_flips_le
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) {lam ρ a : ℝ} (hlam : 1 / 2 ≤ lam)
    (hρ : ρ ∈ Set.Icc 0 (1 / 2)) (ha : 2 * a < log 2 - binEntropy ρ)
    (hκ : ∀ᶠ n in l, (Fintype.card (κ n) : ℝ) ≤ exp (a * Fintype.card (ι n)))
    (hd : ∀ n, ∀ᵐ d ∂R n, ∀ ν j, d ν j = 1 ∨ d ν j = -1)
    (hflip : ∀ n, ∀ᵐ d ∂R n, ∀ ν, ((univ.filter fun j => d ν j = -1).card : ℝ) ≤
      ρ * Fintype.card (ι n)) :
    Tendsto (fun n =>
      ((R n).prod (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure)).real
        {q | ∃ ν i, Real.sign (interactionField (fun y => exp (lam * y)) q.2
          (fun j => q.1 ν j * q.2 ν j) i) ≠ q.2 ν i}) l (𝓝 0) := by
  have hI : log 2 - binEntropy ρ ≤ (1 - 2 * ρ) ^ 2 := by
    have h := log_two_sub_binEntropy_le_sq (t := 1 - 2 * ρ)
      (abs_le.2 ⟨by linarith [hρ.2], by linarith [hρ.1]⟩)
    rwa [show (1 + (1 - 2 * ρ)) / 2 = 1 - ρ by ring, binEntropy_one_sub] at h
  obtain ⟨g, hg1, hg2⟩ := exists_between (show a < log 2 - binEntropy ρ - a by linarith)
  have hcard : ∀ᶠ n in l, ((univ : Finset (κ n × ι n)).card : ℝ) ≤
      exp (g * Fintype.card (ι n)) := by
    have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hN
    have h2 := h1.eventually ((isLittleO_pow_exp_pos_mul_atTop (k := 1) (sub_pos.2 hg1)).def
      one_pos)
    filter_upwards [hκ, h2] with n hκ h2
    simp only [Function.comp_apply, pow_one, one_mul, norm_eq_abs, abs_exp, Nat.abs_cast] at h2
    rw [card_univ, Fintype.card_prod, Nat.cast_mul]
    refine (mul_le_mul hκ h2 (Nat.cast_nonneg _) (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    ring_nf
  simpa only [mem_univ, true_and, Prod.exists] using
    tendsto_measureReal_exists_mem_sign_interactionField_exp_of_card_flips_le (A := fun _ => univ)
      hN hlam hρ (by linarith) (by linarith) hκ hcard hd hflip

/-- **All patterns are fixed points** of the update with the exponential interaction, with
probability tending to one, if there are at most `exp (a N)` patterns with `a < log 2 / 2`. -/
theorem tendsto_measureReal_exists_sign_interactionField_exp_self
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) {lam a : ℝ} (hlam : 1 / 2 ≤ lam)
    (ha : a < log 2 / 2)
    (hκ : ∀ᶠ n in l, (Fintype.card (κ n) : ℝ) ≤ exp (a * Fintype.card (ι n))) :
    Tendsto (fun n =>
      (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure).real
        {ξ | ∃ ν i, Real.sign (interactionField (fun y => exp (lam * y)) ξ (ξ ν) i) ≠ ξ ν i})
      l (𝓝 0) := by
  have h := tendsto_measureReal_exists_sign_interactionField_exp_of_card_flips_le
    (R := fun n => Measure.dirac (1 : κ n → ι n → ℝ)) (ρ := 0) hN hlam ⟨le_rfl, by norm_num⟩
    (by simpa using by linarith) hκ (fun n => by simp [ae_dirac_eq])
    fun n => by norm_num [ae_dirac_eq]
  refine h.congr fun n => ?_
  rw [Measure.dirac_prod, measureReal_def, measureReal_def,
    (measurableEmbedding_prodMk_left _).map_apply]
  simp

end Limit

/-- **A step of the published proof fails near the threshold.** The proof of Theorem 1.3 of
Demircigil et al. uses `α + β < 1 - 2 ρ` for numbers `β` just below the number `β₀` with
`I β₀ = α`, where `I x = log 2 - H ((1 + x) / 2)`. For `ρ = 0` and `α = 1 / 3` the assumption
`2 α < I 1 = log 2` holds, but `I (2 / 3) < α`. So `β₀ > 2 / 3` and `α + β₀ > 1`. The theorem itself
is true, by `tendsto_measureReal_exists_sign_interactionField_exp_of_card_flips_le`. -/
theorem log_two_sub_binEntropy_lt_and_lt_log_two_div_two :
    log 2 - binEntropy ((1 + 2 / 3) / 2) < 1 / 3 ∧ 1 / 3 < log 2 / 2 := by
  constructor
  · have h1 : log 2 - binEntropy ((1 + 2 / 3) / 2) = (5 * log 5 - 6 * log 3) / 6 := by
      have h6 : log 6 = log 2 + log 3 := by
        rw [← log_mul (by norm_num) (by norm_num)]
        norm_num
      have h56 : log (5 / 6) = log 5 - log 6 := log_div (by norm_num) (by norm_num)
      have h16 : log (1 / 6) = -log 6 := by rw [one_div, log_inv]
      rw [show (1 + 2 / 3 : ℝ) / 2 = 5 / 6 by norm_num,
        binEntropy_eq_negMulLog_add_negMulLog_one_sub, show (1 - 5 / 6 : ℝ) = 1 / 6 by norm_num]
      simp only [negMulLog, h56, h16, h6]
      ring
    have h2 : 5 * log 5 - 6 * log 3 < 2 := by
      have h3 : 5 * log 5 - 6 * log 3 = log (5 ^ 5 / 3 ^ 6) := by
        rw [log_div (by norm_num) (by norm_num), log_pow, log_pow]
        norm_num
      rw [h3, log_lt_iff_lt_exp (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      nlinarith [exp_one_gt_d9]
    linarith
  · linarith [log_two_gt_d9]

end SpinGlasses
