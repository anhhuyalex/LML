/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module


public import LeanMachineLearning.ForMathlib.Analysis.Calculus.AdaptivePathPerturbation
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannelContinuity
public import TauCeti.Probability.Moments.Variance
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.OverlapSideChannel
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableMMSE

/-!
# Adaptive interpolation for a bipartite Gaussian channel

Let `v₁ j` (`j ∈ ι₁`) and `v₂ i` (`i ∈ ι₂`) be bounded features of a signal, `m = |ι₁|` and
`n = |ι₂|`. The channel has the observations `v₁ j * v₂ i` with signal-to-noise ratio
`lam * (1 - t) / n`, the observations `v₂ i` with ratio `lam * (m / n) * a`, and the observations
`v₁ j` with ratio `b`. For `t = 0` and `a = b = 0` this is a spiked Wishart model, for `t = 1` the
two sets of features are observed separately.

With the overlaps `Q = (∑ j, v₁ j ξ * v₁ j x) / m` and `P = (∑ i, v₂ i ξ * v₂ i x) / n` the
derivative of the free entropy per `n` in the direction `(1, a', b')` is
`m / (2 n) * E⟨-lam * P * Q + lam * a' * P + b' * Q⟩`. For `a' = E⟨Q⟩` it is
`m / (2 n) * b' * a'` up to a covariance of `P` and `Q`, which is small if `Q` alone concentrates.

## Main definitions

* `ProbabilityTheory.bipartiteRatio`, `ProbabilityTheory.bipartiteFeature`: the signal-to-noise
  ratios and the features of the channel.
* `ProbabilityTheory.bipartiteFreeEntropy`: the free entropy per `n`.
* `ProbabilityTheory.bipartiteAverage`: averages over the signal, the noise and the posterior.

## Main results

* `ProbabilityTheory.isAdaptiveInterpolation_bipartite`: the hypotheses of the adaptive
  interpolation method.
* `ProbabilityTheory.abs_bipartiteDeriv_sub_le`: the bound of the error by the standard deviation
  of `Q`.

## References

* L. Miolane, *Fundamental limits of low-rank matrix estimation: the non-symmetric case*,
  arXiv:1702.00473.
* J. Barbier and N. Macris, *The adaptive interpolation method: a simple scheme to prove replica
  formulas in Bayesian inference*, arXiv:1705.02780.
-/

@[expose] public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {α ι₁ ι₂ : Type*} [MeasurableSpace α] [Fintype ι₁] [Fintype ι₂]

/-- The signal-to-noise ratios of the bipartite channel at `θ = (t, a, b)`. -/
noncomputable def bipartiteRatio (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] (lam : ℝ)
    (θ : ℝ × ℝ × ℝ) : (ι₁ × ι₂ ⊕ ι₂) ⊕ ι₁ → ℝ :=
  Sum.elim (Sum.elim (fun _ => lam * (1 - θ.1) / Fintype.card ι₂)
    fun _ => lam * (Fintype.card ι₁ / Fintype.card ι₂) * θ.2.1) fun _ => θ.2.2

theorem bipartiteRatio_def (lam : ℝ) (θ : ℝ × ℝ × ℝ) : bipartiteRatio ι₁ ι₂ lam θ =
    Sum.elim (Sum.elim (fun _ => lam * (1 - θ.1) / Fintype.card ι₂)
      fun _ => lam * (Fintype.card ι₁ / Fintype.card ι₂) * θ.2.1) fun _ => θ.2.2 := (rfl)

/-- The features `v₁ j * v₂ i`, `v₂ i` and `v₁ j` of the bipartite channel. -/
def bipartiteFeature (v₁ : ι₁ → α → ℝ) (v₂ : ι₂ → α → ℝ) : (ι₁ × ι₂ ⊕ ι₂) ⊕ ι₁ → α → ℝ :=
  Sum.elim (Sum.elim (fun p x => v₁ p.1 x * v₂ p.2 x) v₂) v₁

omit [MeasurableSpace α] [Fintype ι₁] [Fintype ι₂] in
theorem bipartiteFeature_def (v₁ : ι₁ → α → ℝ) (v₂ : ι₂ → α → ℝ) : bipartiteFeature v₁ v₂ =
    Sum.elim (Sum.elim (fun p x => v₁ p.1 x * v₂ p.2 x) v₂) v₁ := (rfl)

/-- The free entropy of the bipartite channel, divided by the number of features `v₂`. -/
noncomputable def bipartiteFreeEntropy (ν : Measure α) (v₁ : ι₁ → α → ℝ) (v₂ : ι₂ → α → ℝ)
    (lam : ℝ) (θ : ℝ × ℝ × ℝ) : ℝ :=
  separableFreeEntropy ν (fun k => √(bipartiteRatio ι₁ ι₂ lam θ k)) (bipartiteFeature v₁ v₂) /
    Fintype.card ι₂

theorem bipartiteFreeEntropy_def (ν : Measure α) (v₁ : ι₁ → α → ℝ) (v₂ : ι₂ → α → ℝ) (lam : ℝ)
    (θ : ℝ × ℝ × ℝ) : bipartiteFreeEntropy ν v₁ v₂ lam θ =
      separableFreeEntropy ν (fun k => √(bipartiteRatio ι₁ ι₂ lam θ k)) (bipartiteFeature v₁ v₂) /
        Fintype.card ι₂ := (rfl)

/-- The average over the signal, the noise and the posterior in the bipartite channel. -/
noncomputable def bipartiteAverage (ν : Measure α) (v₁ : ι₁ → α → ℝ) (v₂ : ι₂ → α → ℝ) (lam : ℝ)
    (θ : ℝ × ℝ × ℝ) (f : α → α → ℝ) : ℝ :=
  quenchedPosterior ν (fun k => √(bipartiteRatio ι₁ ι₂ lam θ k)) (bipartiteFeature v₁ v₂)
    fun p x => f p.1 x

theorem bipartiteAverage_def (ν : Measure α) (v₁ : ι₁ → α → ℝ) (v₂ : ι₂ → α → ℝ) (lam : ℝ)
    (θ : ℝ × ℝ × ℝ) (f : α → α → ℝ) : bipartiteAverage ν v₁ v₂ lam θ f =
      quenchedPosterior ν (fun k => √(bipartiteRatio ι₁ ι₂ lam θ k)) (bipartiteFeature v₁ v₂)
        fun p x => f p.1 x := (rfl)

/-- The overlap `(∑ j, v j ξ * v j x) / n` of a family of `n` features. -/
noncomputable def meanOverlap {ι : Type*} [Fintype ι] (v : ι → α → ℝ) (ξ x : α) : ℝ :=
  (∑ j, v j ξ * v j x) / Fintype.card ι

omit [MeasurableSpace α] in
theorem meanOverlap_def {ι : Type*} [Fintype ι] (v : ι → α → ℝ) (ξ x : α) :
    meanOverlap v ξ x = (∑ j, v j ξ * v j x) / Fintype.card ι := (rfl)

/-- The derivative of the free entropy of the bipartite channel in the direction `v`. -/
noncomputable def bipartiteDeriv (ν : Measure α) (v₁ : ι₁ → α → ℝ) (v₂ : ι₂ → α → ℝ) (lam : ℝ)
    (θ v : ℝ × ℝ × ℝ) : ℝ :=
  Fintype.card ι₁ / (2 * Fintype.card ι₂) *
    (-(lam * v.1) * bipartiteAverage ν v₁ v₂ lam θ
        (fun ξ x => meanOverlap v₂ ξ x * meanOverlap v₁ ξ x) +
      lam * v.2.1 * bipartiteAverage ν v₁ v₂ lam θ (meanOverlap v₂) +
      v.2.2 * bipartiteAverage ν v₁ v₂ lam θ (meanOverlap v₁))

theorem bipartiteDeriv_def (ν : Measure α) (v₁ : ι₁ → α → ℝ) (v₂ : ι₂ → α → ℝ) (lam : ℝ)
    (θ v : ℝ × ℝ × ℝ) : bipartiteDeriv ν v₁ v₂ lam θ v =
      Fintype.card ι₁ / (2 * Fintype.card ι₂) *
        (-(lam * v.1) * bipartiteAverage ν v₁ v₂ lam θ
            (fun ξ x => meanOverlap v₂ ξ x * meanOverlap v₁ ξ x) +
          lam * v.2.1 * bipartiteAverage ν v₁ v₂ lam θ (meanOverlap v₂) +
          v.2.2 * bipartiteAverage ν v₁ v₂ lam θ (meanOverlap v₁)) := (rfl)

section Overlap

variable {ι : Type*} [Fintype ι] {v : ι → α → ℝ} {v₁ : ι₁ → α → ℝ} {v₂ : ι₂ → α → ℝ} {B : ℝ}

theorem measurable_meanOverlap (hv : ∀ j, Measurable (v j)) :
    Measurable (Function.uncurry (meanOverlap v)) :=
  (Finset.measurable_sum _ fun j _ => ((hv j).comp measurable_fst).mul
    ((hv j).comp measurable_snd)).div_const _

omit [MeasurableSpace α] in
theorem abs_meanOverlap_le (hvb : ∀ j x, |v j x| ≤ B) (ξ x : α) : |meanOverlap v ξ x| ≤ B ^ 2 := by
  rw [meanOverlap_def, abs_div, Nat.abs_cast]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (sq_nonneg B) ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (B ^ 2)
    fun j _ => ?_).trans_eq (by rw [Finset.card_univ, nsmul_eq_mul, mul_comm]))
  rw [abs_mul, sq]
  exact mul_le_mul (hvb j ξ) (hvb j x) (abs_nonneg _) ((abs_nonneg _).trans (hvb j ξ))

/-- A product of two features of a pair of signals is integrable. -/
private theorem integrable_mul_self {ρ : Measure (α × α)} [IsFiniteMeasure ρ] {w : α → ℝ} {C : ℝ}
    (hw : Measurable w) (hwb : ∀ x, |w x| ≤ C) : Integrable (fun y : α × α => w y.1 * w y.2) ρ := by
  refine .of_bound ((hw.comp measurable_fst).mul (hw.comp measurable_snd)).aestronglyMeasurable
    (C * C) (.of_forall fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul (hwb _) (hwb _) (norm_nonneg _) ((abs_nonneg _).trans (hwb y.1))

/-- A sum over `n` terms, divided and multiplied by `n`. -/
private theorem card_mul_sum_div (f : ι → ℝ) :
    (Fintype.card ι : ℝ) * ((∑ j, f j) / Fintype.card ι) = ∑ j, f j := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- The integral of the mean overlap as a sum over the features. -/
private theorem card_mul_integral_meanOverlap {ρ : Measure (α × α)} [IsFiniteMeasure ρ]
    (hv : ∀ j, Measurable (v j)) (hvb : ∀ j x, |v j x| ≤ B) :
    (Fintype.card ι : ℝ) * ∫ y, meanOverlap v y.1 y.2 ∂ρ = ∑ j, ∫ y, v j y.1 * v j y.2 ∂ρ := by
  rw [← integral_finsetSum _ fun j _ => integrable_mul_self (hv j) (hvb j), ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => card_mul_sum_div _)

/-- The integral of the product of two mean overlaps as a sum over the pairs of features. -/
private theorem card_mul_integral_meanOverlap_mul {ρ : Measure (α × α)} [IsFiniteMeasure ρ]
    (hv₁ : ∀ j, Measurable (v₁ j)) (hv₂ : ∀ i, Measurable (v₂ i)) (hb₁ : ∀ j x, |v₁ j x| ≤ B)
    (hb₂ : ∀ i x, |v₂ i x| ≤ B) :
    (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ *
        ∫ y, meanOverlap v₂ y.1 y.2 * meanOverlap v₁ y.1 y.2 ∂ρ) =
      ∑ p : ι₁ × ι₂, ∫ y, (v₁ p.1 y.1 * v₂ p.2 y.1) * (v₁ p.1 y.2 * v₂ p.2 y.2) ∂ρ := by
  rw [← integral_finsetSum _ fun (p : ι₁ × ι₂) _ => integrable_mul_self
    (w := fun x => v₁ p.1 x * v₂ p.2 x) ((hv₁ p.1).mul (hv₂ p.2)) (C := B * B) fun x => by
      exact abs_mul_le_mul_of_abs_le (hb₁ _ x) (hb₂ _ x),
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [meanOverlap_def, Fintype.sum_prod_type]
  rw [show ∀ a b c d : ℝ, a * (b * (c * d)) = (a * d) * (b * c) by intros; ring,
    card_mul_sum_div, card_mul_sum_div, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

end Overlap

/-- The Nishimori identity for one feature: `E⟨u_k(ξ) u_k(x)⟩ = E⟨u_k⟩²`. -/
theorem quenchedPosterior_mul_self_eq {K : Type*} [Fintype K] [StandardBorelSpace α] [Nonempty α]
    {ν : Measure α} [IsProbabilityMeasure ν] {u : K → α → ℝ} (hu : ∀ k, Measurable (u k)) {B : ℝ}
    (hB : 0 ≤ B) (hub : ∀ k x, |u k x| ≤ B) (a : K → ℝ) (k : K) :
    quenchedPosterior ν a u (fun p x => u k p.1 * u k x) =
      ∫ p, (∫ x, u k x ∂separablePosterior ν a u p.1 p.2) ^ 2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) := by
  rw [← integral_signal_mul_mean_eq hu hB hub k, quenchedPosterior_def]
  simp only [integral_const_mul]

variable {ν : Measure α} [IsProbabilityMeasure ν] {v₁ : ι₁ → α → ℝ} {v₂ : ι₂ → α → ℝ} {B lam : ℝ}

omit [Fintype ι₁] [Fintype ι₂] in
theorem measurable_bipartiteFeature (hv₁ : ∀ j, Measurable (v₁ j)) (hv₂ : ∀ i, Measurable (v₂ i))
    (k : (ι₁ × ι₂ ⊕ ι₂) ⊕ ι₁) : Measurable (bipartiteFeature v₁ v₂ k) := by
  rcases k with (p | i) | j
  exacts [(hv₁ p.1).mul (hv₂ p.2), hv₂ i, hv₁ j]

omit [MeasurableSpace α] [Fintype ι₁] [Fintype ι₂] in
theorem abs_bipartiteFeature_le (hB : 1 ≤ B) (hb₁ : ∀ j x, |v₁ j x| ≤ B)
    (hb₂ : ∀ i x, |v₂ i x| ≤ B) (k : (ι₁ × ι₂ ⊕ ι₂) ⊕ ι₁) (x : α) :
    |bipartiteFeature v₁ v₂ k x| ≤ B ^ 2 := by
  have h : B ≤ B ^ 2 := le_self_pow₀ hB two_ne_zero
  rcases k with (p | i) | j
  · simp only [bipartiteFeature_def, Sum.elim_inl]
    rw [abs_mul, sq]
    exact mul_le_mul (hb₁ _ x) (hb₂ _ x) (abs_nonneg _) (zero_le_one.trans hB)
  exacts [(hb₂ i x).trans h, (hb₁ j x).trans h]

private theorem continuous_sqrt_bipartiteRatio : Continuous
    fun θ : ℝ × ℝ × ℝ => fun k => √(bipartiteRatio ι₁ ι₂ lam θ k) := by
  refine continuous_pi fun k => ?_
  rcases k with (p | i) | j <;> simp only [bipartiteRatio_def, Sum.elim_inl, Sum.elim_inr] <;>
    fun_prop

/-- The averages in the bipartite channel are continuous in `θ`. -/
theorem continuous_bipartiteAverage (hv₁ : ∀ j, Measurable (v₁ j)) (hv₂ : ∀ i, Measurable (v₂ i))
    (hB : 1 ≤ B) (hb₁ : ∀ j x, |v₁ j x| ≤ B) (hb₂ : ∀ i x, |v₂ i x| ≤ B) {f : α → α → ℝ}
    (hf : Measurable (Function.uncurry f)) {M : ℝ} (hfb : ∀ ξ x, |f ξ x| ≤ M) :
    Continuous fun θ => bipartiteAverage ν v₁ v₂ lam θ f :=
  (continuous_quenchedPosterior (measurable_bipartiteFeature hv₁ hv₂)
    (abs_bipartiteFeature_le hB hb₁ hb₂) hf hfb).comp continuous_sqrt_bipartiteRatio

/-- The variance of a function of the signal and the posterior is continuous in `θ`. -/
theorem continuous_bipartiteAverage_sq_sub (hv₁ : ∀ j, Measurable (v₁ j))
    (hv₂ : ∀ i, Measurable (v₂ i)) (hB : 1 ≤ B) (hb₁ : ∀ j x, |v₁ j x| ≤ B)
    (hb₂ : ∀ i x, |v₂ i x| ≤ B) {f : α → α → ℝ} (hf : Measurable (Function.uncurry f)) {M : ℝ}
    (hfb : ∀ ξ x, |f ξ x| ≤ M) : Continuous fun θ => bipartiteAverage ν v₁ v₂ lam θ
      fun ξ x => (f ξ x - bipartiteAverage ν v₁ v₂ lam θ f) ^ 2 :=
  (continuous_quenchedPosterior_sq_sub (measurable_bipartiteFeature hv₁ hv₂)
    (abs_bipartiteFeature_le hB hb₁ hb₂) hf hfb).comp continuous_sqrt_bipartiteRatio

/-- The derivative of the free entropy as a sum over the observations. -/
private theorem bipartiteDeriv_eq_sum [Nonempty ι₂] (hv₁ : ∀ j, Measurable (v₁ j))
    (hv₂ : ∀ i, Measurable (v₂ i)) (hB : 1 ≤ B) (hb₁ : ∀ j x, |v₁ j x| ≤ B)
    (hb₂ : ∀ i x, |v₂ i x| ≤ B) (θ v : ℝ × ℝ × ℝ) :
    bipartiteDeriv ν v₁ v₂ lam θ v =
      ((∑ p : ι₁ × ι₂, -(lam * v.1) / Fintype.card ι₂ / 2 * bipartiteAverage ν v₁ v₂ lam θ
          fun ξ x => (v₁ p.1 ξ * v₂ p.2 ξ) * (v₁ p.1 x * v₂ p.2 x)) +
        (∑ i, lam * (Fintype.card ι₁ / Fintype.card ι₂) * v.2.1 / 2 *
          bipartiteAverage ν v₁ v₂ lam θ fun ξ x => v₂ i ξ * v₂ i x) +
        ∑ j, v.2.2 / 2 * bipartiteAverage ν v₁ v₂ lam θ fun ξ x => v₁ j ξ * v₁ j x) /
          Fintype.card ι₂ := by
  obtain ⟨ρ, _, hρ⟩ := exists_measure_forall_quenchedPosterior_eq_integral (ν := ν)
    (measurable_bipartiteFeature hv₁ hv₂) fun k => √(bipartiteRatio ι₁ ι₂ lam θ k)
  have hav {f : α → α → ℝ} {M : ℝ} (hf : Measurable (Function.uncurry f))
      (hfb : ∀ ξ x, |f ξ x| ≤ M) : bipartiteAverage ν v₁ v₂ lam θ f = ∫ y, f y.1 y.2 ∂ρ :=
    hρ f M hf hfb
  have hu := measurable_bipartiteFeature hv₁ hv₂
  have hub := abs_bipartiteFeature_le hB hb₁ hb₂
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
  have hk (k : (ι₁ × ι₂ ⊕ ι₂) ⊕ ι₁) := hav (f := fun ξ x => bipartiteFeature v₁ v₂ k ξ *
    bipartiteFeature v₁ v₂ k x) (M := B ^ 2 * B ^ 2)
    (((hu k).comp measurable_fst).mul ((hu k).comp measurable_snd)) fun ξ x => by
      rw [abs_mul]
      exact mul_le_mul (hub k ξ) (hub k x) (abs_nonneg _) hB2
  have hn : (Fintype.card ι₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hQ : (Fintype.card ι₁ : ℝ) * bipartiteAverage ν v₁ v₂ lam θ (meanOverlap v₁) =
      ∑ j, bipartiteAverage ν v₁ v₂ lam θ fun ξ x => v₁ j ξ * v₁ j x := by
    rw [hav (measurable_meanOverlap hv₁) (abs_meanOverlap_le hb₁),
      card_mul_integral_meanOverlap hv₁ hb₁]
    exact Finset.sum_congr rfl fun j _ => (hk (.inr j)).symm
  have hP : (Fintype.card ι₂ : ℝ) * bipartiteAverage ν v₁ v₂ lam θ (meanOverlap v₂) =
      ∑ i, bipartiteAverage ν v₁ v₂ lam θ fun ξ x => v₂ i ξ * v₂ i x := by
    rw [hav (measurable_meanOverlap hv₂) (abs_meanOverlap_le hb₂),
      card_mul_integral_meanOverlap hv₂ hb₂]
    exact Finset.sum_congr rfl fun i _ => (hk (.inl (.inr i))).symm
  have hPQ : (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ * bipartiteAverage ν v₁ v₂ lam θ
      fun ξ x => meanOverlap v₂ ξ x * meanOverlap v₁ ξ x) =
      ∑ p : ι₁ × ι₂, bipartiteAverage ν v₁ v₂ lam θ
        fun ξ x => (v₁ p.1 ξ * v₂ p.2 ξ) * (v₁ p.1 x * v₂ p.2 x) := by
    rw [hav (f := fun ξ x => meanOverlap v₂ ξ x * meanOverlap v₁ ξ x) (M := B ^ 2 * B ^ 2)
      ((measurable_meanOverlap hv₂).mul (measurable_meanOverlap hv₁))
      fun ξ x => by
        rw [abs_mul]
        exact mul_le_mul (abs_meanOverlap_le hb₂ ξ x) (abs_meanOverlap_le hb₁ ξ x)
          (abs_nonneg _) hB2,
      card_mul_integral_meanOverlap_mul hv₁ hv₂ hb₁ hb₂]
    exact Finset.sum_congr rfl fun p _ => (hk (.inl (.inl p))).symm
  simp only [← Finset.mul_sum]
  rw [← hQ, ← hP, ← hPQ, bipartiteDeriv_def]
  field_simp

/-- **The derivative of the free entropy of the bipartite channel.** -/
theorem hasDerivAt_bipartiteFreeEntropy [StandardBorelSpace α] [Nonempty α] [Nonempty ι₂]
    (hv₁ : ∀ j, Measurable (v₁ j)) (hv₂ : ∀ i, Measurable (v₂ i)) (hB : 1 ≤ B)
    (hb₁ : ∀ j x, |v₁ j x| ≤ B) (hb₂ : ∀ i x, |v₂ i x| ≤ B) (hlam : 0 ≤ lam) {θ : ℝ × ℝ × ℝ}
    (hθ : θ.1 < 1) (ha : 0 < θ.2.1) (hb : 0 < θ.2.2) (v : ℝ × ℝ × ℝ) :
    HasDerivAt (fun h : ℝ => bipartiteFreeEntropy ν v₁ v₂ lam (θ + h • v))
      (bipartiteDeriv ν v₁ v₂ lam θ v) 0 := by
  have hu := measurable_bipartiteFeature hv₁ hv₂
  have hub := abs_bipartiteFeature_le hB hb₁ hb₂
  have hn : (0 : ℝ) < Fintype.card ι₂ := Nat.cast_pos.2 Fintype.card_pos
  have hlin (h : ℝ) (k : (ι₁ × ι₂ ⊕ ι₂) ⊕ ι₁) : bipartiteRatio ι₁ ι₂ lam (θ + h • v) k =
      bipartiteRatio ι₁ ι₂ lam θ k + h * Sum.elim (Sum.elim
        (fun _ => -(lam * v.1) / Fintype.card ι₂)
        fun _ => lam * (Fintype.card ι₁ / Fintype.card ι₂) * v.2.1) (fun _ => v.2.2) k := by
    rcases k with (p | i) | j <;> simp only [bipartiteRatio_def, Sum.elim_inl, Sum.elim_inr,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have h := (hasDerivAt_separableFreeEntropy_sqrt_add_mul (ν := ν) hu (sq_nonneg B) hub
    (fun _ => 1) (s := bipartiteRatio ι₁ ι₂ lam θ) (s' := Sum.elim (Sum.elim
        (fun _ => -(lam * v.1) / Fintype.card ι₂)
        fun _ => lam * (Fintype.card ι₁ / Fintype.card ι₂) * v.2.1) fun _ => v.2.2)
    fun k hk => ?_).div_const (Fintype.card ι₂ : ℝ)
  · simp only [mul_one, one_pow, ← hlin, separableMean_def,
      ← quenchedPosterior_mul_self_eq hu (sq_nonneg B) hub, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr] at h
    simp only [bipartiteFreeEntropy_def]
    refine h.congr_deriv ?_
    rw [bipartiteDeriv_eq_sum hv₁ hv₂ hB hb₁ hb₂]
    rfl
  · rcases k with (p | i) | j <;>
      simp only [bipartiteRatio_def, Sum.elim_inl, Sum.elim_inr] at hk ⊢
    · have h0 : 0 < lam := hlam.lt_of_ne' fun h0 => hk (by simp [h0])
      exact div_pos (mul_pos h0 (sub_pos.2 hθ)) hn
    · refine mul_pos ((mul_nonneg hlam (by positivity)).lt_of_ne' fun h0 => hk ?_) ha
      rw [h0, zero_mul]
    · exact hb

/-- **The error of the sum rule.** In the direction `(1, E⟨Q⟩, r)` the derivative of the free
entropy is `m / (2 n) * r * E⟨Q⟩`, up to a multiple of the standard deviation of `Q`. -/
theorem abs_bipartiteDeriv_sub_le (hv₁ : ∀ j, Measurable (v₁ j)) (hv₂ : ∀ i, Measurable (v₂ i))
    (hb₁ : ∀ j x, |v₁ j x| ≤ B) (hb₂ : ∀ i x, |v₂ i x| ≤ B) (hlam : 0 ≤ lam)
    (θ : ℝ × ℝ × ℝ) (r : ℝ) :
    |bipartiteDeriv ν v₁ v₂ lam θ (1, bipartiteAverage ν v₁ v₂ lam θ (meanOverlap v₁), r) -
        Fintype.card ι₁ / (2 * Fintype.card ι₂) * r *
          bipartiteAverage ν v₁ v₂ lam θ (meanOverlap v₁)| ≤
      Fintype.card ι₁ / (2 * Fintype.card ι₂) * lam * B ^ 2 *
        √(bipartiteAverage ν v₁ v₂ lam θ fun ξ x => (meanOverlap v₁ ξ x -
          bipartiteAverage ν v₁ v₂ lam θ (meanOverlap v₁)) ^ 2) := by
  obtain ⟨ρ, _, hρ⟩ := exists_measure_forall_quenchedPosterior_eq_integral (ν := ν)
    (measurable_bipartiteFeature hv₁ hv₂) fun k => √(bipartiteRatio ι₁ ι₂ lam θ k)
  have hav {f : α → α → ℝ} {M : ℝ} (hf : Measurable (Function.uncurry f))
      (hfb : ∀ ξ x, |f ξ x| ≤ M) : bipartiteAverage ν v₁ v₂ lam θ f = ∫ y, f y.1 y.2 ∂ρ :=
    hρ f M hf hfb
  have hmQ : Measurable fun y : α × α => meanOverlap v₁ y.1 y.2 := measurable_meanOverlap hv₁
  have hmP : Measurable fun y : α × α => meanOverlap v₂ y.1 y.2 := measurable_meanOverlap hv₂
  have hQ := hav (measurable_meanOverlap hv₁) (abs_meanOverlap_le hb₁)
  have hP := hav (measurable_meanOverlap hv₂) (abs_meanOverlap_le hb₂)
  set q := bipartiteAverage ν v₁ v₂ lam θ (meanOverlap v₁)
  have hLQ : MemLp (fun y : α × α => meanOverlap v₁ y.1 y.2) 2 ρ :=
    .of_bound hmQ.aestronglyMeasurable (B ^ 2) (.of_forall fun y => abs_meanOverlap_le hb₁ _ _)
  have hiQ := hLQ.integrable one_le_two
  have hiP : Integrable (fun y : α × α => meanOverlap v₂ y.1 y.2) ρ :=
    .of_bound hmP.aestronglyMeasurable (B ^ 2) (.of_forall fun y => abs_meanOverlap_le hb₂ _ _)
  have hiPQ : Integrable (fun y : α × α => meanOverlap v₂ y.1 y.2 * meanOverlap v₁ y.1 y.2) ρ :=
    hiQ.bdd_mul hmP.aestronglyMeasurable (.of_forall fun y => abs_meanOverlap_le hb₂ _ _)
  have hPQ := hav (f := fun ξ x => meanOverlap v₂ ξ x * meanOverlap v₁ ξ x) (M := B ^ 2 * B ^ 2)
    (hmP.mul hmQ) fun ξ x => by
      rw [abs_mul]
      exact mul_le_mul (abs_meanOverlap_le hb₂ ξ x) (abs_meanOverlap_le hb₁ ξ x)
        (abs_nonneg _) (sq_nonneg B)
  have hvar := hav (f := fun ξ x => (meanOverlap v₁ ξ x - q) ^ 2) (M := (B ^ 2 + |q|) ^ 2)
    ((hmQ.sub_const q).pow_const 2) fun ξ x => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
        (by linarith [abs_meanOverlap_le hb₁ ξ x])) 2
  have hcov : |∫ y, meanOverlap v₂ y.1 y.2 * (meanOverlap v₁ y.1 y.2 - q) ∂ρ| ≤
      B ^ 2 * √(∫ y, (meanOverlap v₁ y.1 y.2 - q) ^ 2 ∂ρ) := by
    have h := TauCeti.integral_abs_sub_integral_le_sqrt_variance hLQ
    rw [variance_eq_integral hmQ.aemeasurable, ← hQ] at h
    refine (abs_integral_le_integral_abs.trans ?_).trans
      (mul_le_mul_of_nonneg_left h (sq_nonneg B))
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      ((hiQ.sub (integrable_const q)).abs.const_mul _) (.of_forall fun y => ?_)
    simp only [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_meanOverlap_le hb₂ _ _) (abs_nonneg _)
  simp only [mul_sub] at hcov
  rw [integral_sub hiPQ (hiP.mul_const q), integral_mul_const] at hcov
  rw [bipartiteDeriv_def, hPQ, hP, hvar]
  have hC : (0 : ℝ) ≤ Fintype.card ι₁ / (2 * Fintype.card ι₂) * lam := by positivity
  have h := mul_le_mul_of_nonneg_left hcov hC
  rw [← abs_of_nonneg hC, ← abs_mul, abs_of_nonneg hC, ← abs_neg] at h
  refine (le_of_eq ?_).trans (h.trans_eq (by ring))
  congr 1
  ring

/-- The mean overlap of the features `v₁` in terms of the posterior means. -/
private theorem bipartiteAverage_meanOverlap_eq [StandardBorelSpace α] [Nonempty α]
    (hv₁ : ∀ j, Measurable (v₁ j)) (hv₂ : ∀ i, Measurable (v₂ i)) (hB : 1 ≤ B)
    (hb₁ : ∀ j x, |v₁ j x| ≤ B) (hb₂ : ∀ i x, |v₂ i x| ≤ B) (θ : ℝ × ℝ × ℝ) :
    bipartiteAverage ν v₁ v₂ lam θ (meanOverlap v₁) = (∑ j, ∫ p, (∫ x, v₁ j x ∂separablePosterior ν
      (fun k => √(bipartiteRatio ι₁ ι₂ lam θ k)) (bipartiteFeature v₁ v₂) p.1 p.2) ^ 2
        ∂ν.prod (Measure.pi fun _ : (ι₁ × ι₂ ⊕ ι₂) ⊕ ι₁ => gaussianReal 0 1)) /
          Fintype.card ι₁ := by
  have hu := measurable_bipartiteFeature hv₁ hv₂
  have hub := abs_bipartiteFeature_le hB hb₁ hb₂
  obtain ⟨ρ, _, hρ⟩ := exists_measure_forall_quenchedPosterior_eq_integral (ν := ν) hu
    fun k => √(bipartiteRatio ι₁ ι₂ lam θ k)
  have hb (j : ι₁) (ξ x : α) : |v₁ j ξ * v₁ j x| ≤ B * B := by
    rw [abs_mul]
    exact mul_le_mul (hb₁ j ξ) (hb₁ j x) (abs_nonneg _) (zero_le_one.trans hB)
  have hm (j : ι₁) : Measurable fun y : α × α => v₁ j y.1 * v₁ j y.2 :=
    ((hv₁ j).comp measurable_fst).mul ((hv₁ j).comp measurable_snd)
  have h (j : ι₁) := (quenchedPosterior_mul_self_eq (ν := ν) hu (sq_nonneg B) hub
    (fun k => √(bipartiteRatio ι₁ ι₂ lam θ k)) (.inr j)).symm.trans
      (hρ (fun ξ x => v₁ j ξ * v₁ j x) (B * B) (hm j) (hb j))
  rw [bipartiteAverage_def, hρ _ (B ^ 2) (measurable_meanOverlap hv₁) (abs_meanOverlap_le hb₁)]
  simp only [meanOverlap_def]
  rw [integral_div, integral_finsetSum _ fun j _ => .of_bound (hm j).aestronglyMeasurable (B * B)
    (.of_forall fun y => hb j _ _)]
  exact congrArg (· / _) (Finset.sum_congr rfl fun j _ => (h j).symm)

/-- **The bipartite channel has an adaptive interpolation** with the slope `a' = E⟨Q⟩`. -/
theorem isAdaptiveInterpolation_bipartite [StandardBorelSpace α] [Nonempty α] [Nonempty ι₂]
    (hv₁ : ∀ j, Measurable (v₁ j)) (hv₂ : ∀ i, Measurable (v₂ i)) (hB : 1 ≤ B)
    (hb₁ : ∀ j x, |v₁ j x| ≤ B) (hb₂ : ∀ i x, |v₂ i x| ≤ B) (hlam : 0 ≤ lam) {X : ℝ}
    (hX0 : 0 ≤ X) (hX : ∀ j, ∫ x, v₁ j x ^ 2 ∂ν ≤ X) (R : ℝ) {s : ℝ}
    (hs : 0 < s) :
    IsAdaptiveInterpolation (bipartiteFreeEntropy ν v₁ v₂ lam) (bipartiteDeriv ν v₁ v₂ lam)
      (fun θ => bipartiteAverage ν v₁ v₂ lam θ (meanOverlap v₁)) X R s := by
  have hu := measurable_bipartiteFeature hv₁ hv₂
  have hub := abs_bipartiteFeature_le hB hb₁ hb₂
  have hc {f : α → α → ℝ} (hf : Measurable (Function.uncurry f)) {M : ℝ}
      (hfb : ∀ ξ x, |f ξ x| ≤ M) : Continuous fun θ => bipartiteAverage ν v₁ v₂ lam θ f :=
    continuous_bipartiteAverage hv₁ hv₂ hB hb₁ hb₂ hf hfb
  have hcQ := hc (measurable_meanOverlap hv₁) (abs_meanOverlap_le hb₁)
  have hcP := hc (measurable_meanOverlap hv₂) (abs_meanOverlap_le hb₂)
  have hcPQ := hc (f := fun ξ x => meanOverlap v₂ ξ x * meanOverlap v₁ ξ x) (M := B ^ 2 * B ^ 2)
    ((measurable_meanOverlap hv₂).mul (measurable_meanOverlap hv₁)) fun ξ x => by
      rw [abs_mul]
      exact mul_le_mul (abs_meanOverlap_le hb₂ ξ x) (abs_meanOverlap_le hb₁ ξ x)
        (abs_nonneg _) (sq_nonneg B)
  refine ⟨?_, ?_, fun θ hθ ht v _ => hasDerivAt_bipartiteFreeEntropy hv₁ hv₂ hB hb₁ hb₂ hlam ht.2
    (hs.trans_le hθ.2.1.1) (hs.trans_le hθ.2.2.1) v, hcQ.measurable, fun θ _ => ?_,
    fun t a b a' b' _ _ ha' hb' => ?_⟩
  · simp only [funext (bipartiteFreeEntropy_def ν v₁ v₂ lam)]
    exact (((continuous_separableFreeEntropy hu hub).comp
      continuous_sqrt_bipartiteRatio).div_const _).continuousOn
  · simp only [bipartiteDeriv_def]
    refine Continuous.continuousOn ?_
    have h1 := hcQ.comp (continuous_fst (X := ℝ × ℝ × ℝ) (Y := ℝ × ℝ × ℝ))
    have h2 := hcP.comp (continuous_fst (X := ℝ × ℝ × ℝ) (Y := ℝ × ℝ × ℝ))
    have h3 := hcPQ.comp (continuous_fst (X := ℝ × ℝ × ℝ) (Y := ℝ × ℝ × ℝ))
    simp only [Function.comp_def] at h1 h2 h3
    fun_prop
  · rw [bipartiteAverage_meanOverlap_eq hv₁ hv₂ hB hb₁ hb₂]
    refine ⟨by positivity, div_le_of_le_mul₀ (Nat.cast_nonneg _) hX0 ?_⟩
    refine (Finset.sum_le_card_nsmul _ _ X fun j _ => ?_).trans_eq
      (by rw [Finset.card_univ, nsmul_eq_mul, mul_comm])
    have h := integral_sq_sub_separablePosterior_eq (ν := ν) hu
      (fun k => √(bipartiteRatio ι₁ ι₂ lam θ k)) (hv₁ j) (hb₁ j)
    have h0 := h ▸ integral_nonneg fun _ => sq_nonneg _
    linarith [hX j]
  · rw [bipartiteAverage_meanOverlap_eq hv₁ hv₂ hB hb₁ hb₂,
      bipartiteAverage_meanOverlap_eq hv₁ hv₂ hB hb₁ hb₂]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ =>
      integral_sq_separableMean_mono hu (fun k => ?_) (hv₁ j) (hb₁ j)) (Nat.cast_nonneg _)
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rcases k with (p | i) | l <;> simp only [bipartiteRatio_def, Sum.elim_inl, Sum.elim_inr]
    exacts [le_rfl, mul_le_mul_of_nonneg_left ha' (by positivity), hb']

end ProbabilityTheory
