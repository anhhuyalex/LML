/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.BoundedMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannelContinuity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SideChannelConcentration
import LeanMachineLearning.ForMathlib.Analysis.Convex.TangentGap
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.OverlapSideChannel
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableMMSE
import LeanMachineLearning.ForMathlib.Probability.Moments.ConvexDerivative.ConvexDerivativeVariance

/-!
# Overlap concentration for a Gaussian channel with random features

The base observations `b_k w_k(ω, ξ) + z_k` of a separable Gaussian channel have features which
depend on a random variable `ω`, the quenched disorder, known to the observer. An example is the
matrix of covariates of a regression model. The channel is perturbed by side observations
`√t v_j(ω, ξ) + z'_j`, `j ∈ ι`. If the log-partition function has variance at most `V` over `ω`, the
signal and the noise, then the overlap `Q = ∑_j v_j(ω, ξ) v_j(ω, x)` concentrates around its mean
over everything, on average over `t ∈ [s, 2 s]`.

The variance of `Q` is the mean of its conditional variance given `ω` plus the variance of its
conditional mean `E[Q | ω]`. The first part is
`ProbabilityTheory.intervalIntegral_integral_quenchedPosterior_sq_sideOverlap_sub_le`. For the
second part, `E[Q | ω]` is twice the derivative in `t` of the conditional free entropy given `ω`,
which is a convex function of `t`, so the fluctuations of its derivative are controlled by those of
its values.

## Main results

* `ProbabilityTheory.measurable_quenchedPosterior_param`: posterior averages are measurable in
  parameters of the channel.
* `ProbabilityTheory.hasDerivAt_separableFreeEntropy_sumElim_sqrt`: the derivative of the free
  entropy in the signal-to-noise ratio of the side channel is half of the mean overlap.
* `ProbabilityTheory.convexOn_separableFreeEntropy_sumElim_sqrt`: the free entropy is convex in it.
* `ProbabilityTheory.intervalIntegral_variance_quenchedPosterior_sideOverlap_le`: the fluctuations
  of the conditional mean of the overlap.
* `ProbabilityTheory.intervalIntegral_integral_quenchedPosterior_sq_sideOverlap_sub_mean_le`.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395.
* J. Barbier, *Overlap matrix concentration in optimal Bayesian inference*, Inf. Inference
  (2020), arXiv:1904.02808.
-/

@[expose] public section

open MeasureTheory Real Set
open scoped Topology

namespace ProbabilityTheory

section Measurability

variable {Θ α K : Type*} [MeasurableSpace Θ] [MeasurableSpace α] [Fintype K] {ν : Measure α}

/-- **Posterior averages are measurable in the parameters of the channel**, that is, in a parameter
on which the strengths and the features depend. -/
theorem measurable_quenchedPosterior_param [IsProbabilityMeasure ν] {a : Θ → K → ℝ}
    {u : K → Θ → α → ℝ} (ha : ∀ k, Measurable fun θ => a θ k)
    (hu : ∀ k, Measurable (Function.uncurry (u k))) {f : Θ → α → α → ℝ}
    (hf : Measurable fun q : Θ × α × α => f q.1 q.2.1 q.2.2) :
    Measurable fun θ => quenchedPosterior ν (a θ) (fun k => u k θ) fun p x => f θ p.1 x := by
  simp only [quenchedPosterior_def, separablePosterior_def]
  have hE : Measurable fun q : (Θ × α × (K → ℝ)) × α =>
      ∑ j, ((a q.1.1 j * u j q.1.1 q.1.2.1 + q.1.2.2 j) * (a q.1.1 j * u j q.1.1 q.2) -
        (a q.1.1 j * u j q.1.1 q.2) ^ 2 / 2) := by
    refine Finset.measurable_sum _ fun k _ => ?_
    have h0 : Measurable fun q : (Θ × α × (K → ℝ)) × α => q.1.1 :=
      measurable_fst.comp measurable_fst
    have h1 := ((ha k).comp h0).mul ((hu k).comp (h0.prodMk measurable_snd))
    have h2 := ((ha k).comp h0).mul ((hu k).comp (h0.prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst))))
    have h3 : Measurable fun q : (Θ × α × (K → ℝ)) × α => q.1.2.2 k :=
      (measurable_pi_apply k).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
    exact ((h2.add h3).mul h1).sub ((h1.pow_const 2).div_const 2)
  have hY : Measurable fun q : (Θ × α × (K → ℝ)) × α => f q.1.1 q.1.2.1 q.2 :=
    hf.comp (f := fun q : (Θ × α × (K → ℝ)) × α => (q.1.1, q.1.2.1, q.2)) (by fun_prop)
  have h := measurable_integral_tilted_dep (μ := ν)
    (e := fun (q : Θ × α × (K → ℝ)) x => ∑ j, ((a q.1 j * u j q.1 q.2.1 + q.2.2 j) *
      (a q.1 j * u j q.1 x) - (a q.1 j * u j q.1 x) ^ 2 / 2))
    (Y := fun q x => f q.1 q.2.1 x) hE hY
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := ν.prod (Measure.pi fun _ : K => gaussianReal 0 1))).measurable

/-- A posterior average of an observable of the signal and the sample with values in `[l, M]` is in
`[l, M]`. -/
theorem quenchedPosterior_mem_Icc [IsProbabilityMeasure ν] {a : K → ℝ} {u : K → α → ℝ}
    (hu : ∀ k, Measurable (u k)) {f : α → α → ℝ} (hf : Measurable (Function.uncurry f)) {l M : ℝ}
    (hfM : ∀ ξ x, f ξ x ∈ Icc l M) :
    quenchedPosterior ν a u (fun p x => f p.1 x) ∈ Icc l M := by
  obtain ⟨ρ, _, hρ⟩ := exists_measure_forall_quenchedPosterior_eq_integral (ν := ν) hu a
  rw [hρ f _ hf fun ξ x => abs_le_max_abs_abs (hfM ξ x).1 (hfM ξ x).2]
  exact integral_mem_Icc_of_ae_mem_Icc hf.aestronglyMeasurable (ae_of_all _ fun y => hfM y.1 y.2)

end Measurability

section SideChannel

variable {α K ι : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] [Fintype K]
  [Fintype ι] {ν : Measure α} [IsProbabilityMeasure ν] {w : K → α → ℝ} {v : ι → α → ℝ}
  {b : K → ℝ} {B : ℝ}

omit [StandardBorelSpace α] [Nonempty α] in
/-- The overlap `∑ j, v j ξ * v j x` is jointly measurable, and bounded by `card ι * B ^ 2`. -/
private theorem measurable_and_abs_overlap_le (hv : ∀ j, Measurable (v j))
    (hvb : ∀ j x, |v j x| ≤ B) :
    Measurable (Function.uncurry fun ξ x : α => ∑ j, v j ξ * v j x) ∧
      ∀ ξ x : α, |∑ j, v j ξ * v j x| ≤ Fintype.card ι * B ^ 2 := by
  refine ⟨Finset.measurable_sum _ fun j _ => ((hv j).comp measurable_fst).mul
    ((hv j).comp measurable_snd), fun ξ x => (Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ (B ^ 2) fun j _ => ?_).trans_eq (by simp)
  rw [abs_mul, sq]
  exact mul_le_mul (hvb j ξ) (hvb j x) (abs_nonneg _) ((abs_nonneg _).trans (hvb j ξ))

/-- The mean overlap of the side channel is the sum of the second moments of the posterior means of
the side features. -/
theorem quenchedPosterior_sideOverlap_eq_sum (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (hwb : ∀ k x, |w k x| ≤ B)
    (hvb : ∀ j x, |v j x| ≤ B) (a : K ⊕ ι → ℝ) :
    quenchedPosterior ν a (Sum.elim w v) (fun p x => ∑ j, v j p.1 * v j x) =
      ∑ j, ∫ p, (∫ x, v j x ∂separablePosterior ν a (Sum.elim w v) p.1 p.2) ^ 2
        ∂ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1) := by
  have hu (k : K ⊕ ι) : Measurable (Sum.elim w v k) := by
    rcases k with k | j
    exacts [hw k, hv j]
  have hub (k : K ⊕ ι) (x : α) : |Sum.elim w v k x| ≤ B := by
    rcases k with k | j
    exacts [hwb k x, hvb j x]
  obtain ⟨ρ, _, hρ⟩ := exists_measure_forall_quenchedPosterior_eq_integral (ν := ν) hu a
  have hm (j : ι) : Measurable (Function.uncurry fun ξ x : α => v j ξ * v j x) :=
    ((hv j).comp measurable_fst).mul ((hv j).comp measurable_snd)
  have hb (j : ι) (ξ x : α) : |v j ξ * v j x| ≤ B * B :=
    abs_mul_le_mul_of_abs_le (hvb j ξ) (hvb j x)
  obtain ⟨h1, h2⟩ := measurable_and_abs_overlap_le hv hvb
  rw [hρ _ _ h1 h2, integral_finsetSum (f := fun j (y : α × α) => v j y.1 * v j y.2) _
    fun j _ => .of_bound (hm j).aestronglyMeasurable (B * B) (ae_of_all _ fun y => hb j y.1 y.2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hρ (fun ξ x => v j ξ * v j x) _ (hm j) (hb j), quenchedPosterior_def]
  simp only [integral_const_mul]
  exact integral_signal_mul_mean_eq hu hub (.inr j)

/-- **The derivative of the free entropy in the signal-to-noise ratio of the side channel** is half
of the mean overlap of the side features. -/
theorem hasDerivAt_separableFreeEntropy_sumElim_sqrt (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (hB : 0 ≤ B) (hwb : ∀ k x, |w k x| ≤ B)
    (hvb : ∀ j x, |v j x| ≤ B) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => separableFreeEntropy ν (Sum.elim b fun _ => √r) (Sum.elim w v))
      (quenchedPosterior ν (Sum.elim b fun _ => √t) (Sum.elim w v)
        (fun p x => ∑ j, v j p.1 * v j x) / 2) t := by
  have hu (k : K ⊕ ι) : Measurable (Sum.elim w v k) := by
    rcases k with k | j
    exacts [hw k, hv j]
  have hub (k : K ⊕ ι) (x : α) : |Sum.elim w v k x| ≤ B := by
    rcases k with k | j
    exacts [hwb k x, hvb j x]
  have e (r : ℝ) : (fun k : K ⊕ ι => √(Sum.elim (fun _ => 1) (fun _ => t) k +
      (r - t) * Sum.elim (fun _ => 0) (fun _ => 1) k) * Sum.elim b (fun _ => 1) k) =
      Sum.elim b fun _ => √r := by
    funext k
    rcases k with k | j <;> simp
  have h := hasDerivAt_separableFreeEntropy_sqrt_add_mul (ν := ν) (u := Sum.elim w v) hu hB hub
    (Sum.elim b fun _ => 1) (s := Sum.elim (fun _ => 1) fun _ => t)
    (s' := Sum.elim (fun _ => 0) fun _ => 1) (by rintro (k | j) <;> simp [ht])
  have h' := h.comp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
  simp only [Function.comp_def, id_eq, e] at h'
  refine h'.congr_deriv ?_
  have e0 := e t
  simp only [sub_self, zero_mul, add_zero] at e0
  rw [quenchedPosterior_sideOverlap_eq_sum hw hv hwb hvb, Fintype.sum_sum_type, e0,
    Finset.sum_div]
  simp only [Sum.elim_inl, Sum.elim_inr, separableMean_def]
  simp [div_eq_inv_mul]

/-- **The free entropy is convex in the signal-to-noise ratio of the side channel**, for fixed
further observations. -/
theorem convexOn_separableFreeEntropy_sumElim_sqrt (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (hB : 0 ≤ B) (hwb : ∀ k x, |w k x| ≤ B)
    (hvb : ∀ j x, |v j x| ≤ B) (hb : ∀ k, 0 ≤ b k) :
    ConvexOn ℝ (Ioi 0) fun t =>
      separableFreeEntropy ν (Sum.elim b fun _ => √t) (Sum.elim w v) := by
  have hu (k : K ⊕ ι) : Measurable (Sum.elim w v k) := by
    rcases k with k | j
    exacts [hw k, hv j]
  refine MonotoneOn.convexOn_of_hasDerivAt (convex_Ioi 0) isOpen_Ioi (fun _ ht =>
    hasDerivAt_separableFreeEntropy_sumElim_sqrt hw hv hB hwb hvb ht) fun x _ y _ hxy => ?_
  rw [quenchedPosterior_sideOverlap_eq_sum hw hv hwb hvb,
    quenchedPosterior_sideOverlap_eq_sum hw hv hwb hvb]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ =>
    integral_sq_separableMean_mono hu ?_ (hv j)
      (.of_bound (hv j).aestronglyMeasurable B (.of_forall (hvb j)))) zero_le_two
  rintro (k | i)
  · simp [abs_of_nonneg (hb k)]
  · simpa [abs_of_nonneg (Real.sqrt_nonneg x)] using Real.sqrt_le_sqrt hxy

end SideChannel

section Disorder

variable {Ω α K ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α]
  [Nonempty α] [Fintype K] [Fintype ι] {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
  {ν : Measure α} [IsProbabilityMeasure ν] {W : K → Ω → α → ℝ} {U : ι → Ω → α → ℝ}
  {b : K → ℝ} {B : ℝ}

omit [StandardBorelSpace α] [Nonempty α] in
/-- The overlap of random side features is jointly measurable in the disorder and the samples. -/
private theorem measurable_overlap_disorder (hU : ∀ j, Measurable (Function.uncurry (U j))) :
    Measurable fun q : Ω × α × α => ∑ j, U j q.1 q.2.1 * U j q.1 q.2.2 := by
  refine Finset.measurable_sum _ fun j _ => ?_
  exact ((hU j).comp (f := fun q : Ω × α × α => (q.1, q.2.1)) (by fun_prop)).mul
    ((hU j).comp (f := fun q : Ω × α × α => (q.1, q.2.2)) (by fun_prop))

omit [StandardBorelSpace α] [Nonempty α] [IsProbabilityMeasure P₀] in
/-- The posterior averages of a channel with random features are measurable in the disorder and in
the signal-to-noise ratio of the side channel. -/
private theorem measurable_quenchedPosterior_sideChannel
    (hW : ∀ k, Measurable (Function.uncurry (W k))) (hU : ∀ j, Measurable (Function.uncurry (U j)))
    {f : ℝ × Ω → α → α → ℝ} (hf : Measurable fun q : (ℝ × Ω) × α × α => f q.1 q.2.1 q.2.2) :
    Measurable fun q : ℝ × Ω => quenchedPosterior ν (Sum.elim b fun _ => √q.1)
      (Sum.elim (fun k => W k q.2) (fun j => U j q.2)) fun p x => f q p.1 x := by
  have h := measurable_quenchedPosterior_param (ν := ν) (Θ := ℝ × Ω) (K := K ⊕ ι)
    (a := fun q => Sum.elim b fun _ => √q.1)
    (u := Sum.elim (fun k q x => W k q.2 x) fun j q x => U j q.2 x) (f := f) ?_ ?_ hf
  · have e (q : ℝ × Ω) : (fun k => Sum.elim (fun k (q : ℝ × Ω) x => W k q.2 x)
        (fun j (q : ℝ × Ω) x => U j q.2 x) k q) = Sum.elim (fun k => W k q.2)
        (fun j => U j q.2) := by
      funext k
      rcases k with k | j <;> rfl
    simpa only [e] using h
  · rintro (k | j)
    · exact measurable_const
    · exact measurable_fst.sqrt
  · rintro (k | j)
    · exact (hW k).comp (f := fun q : (ℝ × Ω) × α => (q.1.2, q.2)) (by fun_prop)
    · exact (hU j).comp (f := fun q : (ℝ × Ω) × α => (q.1.2, q.2)) (by fun_prop)

/-- The conditional mean of the overlap, a bounded random variable. -/
private theorem measurable_and_quenchedPosterior_sideOverlap_mem
    (hW : ∀ k, Measurable (Function.uncurry (W k))) (hU : ∀ j, Measurable (Function.uncurry (U j)))
    (hWb : ∀ k ω x, |W k ω x| ≤ B) (hUb : ∀ j ω x, |U j ω x| ≤ B) (t : ℝ) :
    (Measurable fun ω => quenchedPosterior ν (Sum.elim b fun _ => √t)
      (Sum.elim (fun k => W k ω) (fun j => U j ω)) (fun p x => ∑ j, U j ω p.1 * U j ω x)) ∧
    ∀ ω, quenchedPosterior ν (Sum.elim b fun _ => √t) (Sum.elim (fun k => W k ω) (fun j => U j ω))
      (fun p x => ∑ j, U j ω p.1 * U j ω x) ∈ Icc 0 (Fintype.card ι * B ^ 2) := by
  have hw (ω : Ω) (k : K) : Measurable (W k ω) := (hW k).of_uncurry_left
  have hu' (ω : Ω) (j : ι) : Measurable (U j ω) := (hU j).of_uncurry_left
  have h1 (ω : Ω) := (measurable_and_abs_overlap_le (hu' ω) (fun j => hUb j ω)).1
  have h2 (ω : Ω) := (measurable_and_abs_overlap_le (hu' ω) (fun j => hUb j ω)).2
  have hJ : Measurable fun q : (ℝ × Ω) × α × α => ∑ j, U j q.1.2 q.2.1 * U j q.1.2 q.2.2 :=
    (measurable_overlap_disorder hU).comp (f := fun q : (ℝ × Ω) × α × α => (q.1.2, q.2))
      (by fun_prop)
  have h := (measurable_quenchedPosterior_sideChannel (ν := ν) (b := b) hW hU
    (f := fun q ξ x => ∑ j, U j q.2 ξ * U j q.2 x) hJ).comp
      (measurable_prodMk_left (x := t))
  simp only [Function.comp_def] at h
  refine ⟨h, fun ω => ⟨?_, ?_⟩⟩
  · rw [quenchedPosterior_sideOverlap_eq_sum (hw ω) (hu' ω) (fun k => hWb k ω) (fun j => hUb j ω)]
    exact Finset.sum_nonneg fun j _ => integral_nonneg fun p => sq_nonneg _
  · have hu (k : K ⊕ ι) : Measurable (Sum.elim (fun k => W k ω) (fun j => U j ω) k) := by
      rcases k with k | j
      exacts [hw ω k, hu' ω j]
    exact (quenchedPosterior_mem_Icc hu (h1 ω) fun ξ x => abs_le.1 (h2 ω ξ x)).2

/-- The averages over the disorder of the conditional variance of the overlap, and the variance of
its conditional mean, are integrable over the signal-to-noise ratio. -/
private theorem intervalIntegrable_sideOverlap (hW : ∀ k, Measurable (Function.uncurry (W k)))
    (hU : ∀ j, Measurable (Function.uncurry (U j))) (hWb : ∀ k ω x, |W k ω x| ≤ B)
    (hUb : ∀ j ω x, |U j ω x| ≤ B) {s : ℝ} (hs : 0 < s) {m A : ℝ → Ω → ℝ}
    (hm : ∀ t ω, m t ω = quenchedPosterior ν (Sum.elim b fun _ => √t)
      (Sum.elim (fun k => W k ω) (fun j => U j ω)) (fun p x => ∑ j, U j ω p.1 * U j ω x))
    (hA : ∀ t ω, A t ω = quenchedPosterior ν (Sum.elim b fun _ => √t)
      (Sum.elim (fun k => W k ω) (fun j => U j ω))
      (fun p x => ((∑ j, U j ω p.1 * U j ω x) - m t ω) ^ 2)) :
    (∀ t, Integrable (A t) P₀) ∧
      IntervalIntegrable (fun t => ∫ ω, A t ω ∂P₀) volume s (2 * s) ∧
      IntervalIntegrable (fun t => Var[m t; P₀]) volume s (2 * s) := by
  set X : ℝ := Fintype.card ι * B ^ 2 with hX
  have hu' (ω : Ω) (j : ι) : Measurable (U j ω) := (hU j).of_uncurry_left
  have h1 (ω : Ω) := (measurable_and_abs_overlap_le (hu' ω) (fun j => hUb j ω)).1
  have h2 (ω : Ω) := (measurable_and_abs_overlap_le (hu' ω) (fun j => hUb j ω)).2
  have hJ : Measurable fun q : (ℝ × Ω) × α × α => ∑ j, U j q.1.2 q.2.1 * U j q.1.2 q.2.2 :=
    (measurable_overlap_disorder hU).comp (f := fun q : (ℝ × Ω) × α × α => (q.1.2, q.2))
      (by fun_prop)
  have hmX (t : ℝ) (ω : Ω) : m t ω ∈ Icc 0 X := by
    rw [hm]
    exact (measurable_and_quenchedPosterior_sideOverlap_mem hW hU hWb hUb t).2 ω
  have hmJ : Measurable (Function.uncurry m) := by
    simpa only [Function.uncurry_def, hm] using
      measurable_quenchedPosterior_sideChannel (ν := ν) (b := b) hW hU
        (f := fun q ξ x => ∑ j, U j q.2 ξ * U j q.2 x) hJ
  have hAJ : Measurable (Function.uncurry A) := by
    simpa only [Function.uncurry_def, hA] using
      measurable_quenchedPosterior_sideChannel (ν := ν) (b := b) hW hU
        (f := fun q ξ x => ((∑ j, U j q.2 ξ * U j q.2 x) - m q.1 q.2) ^ 2)
        ((hJ.sub (hmJ.comp measurable_fst)).pow_const 2)
  have hAX (t : ℝ) (ω : Ω) : A t ω ∈ Icc 0 ((X + X) ^ 2) := by
    have hu (k : K ⊕ ι) : Measurable (Sum.elim (fun k => W k ω) (fun j => U j ω) k) := by
      rcases k with k | j
      exacts [(hW k).of_uncurry_left, (hU j).of_uncurry_left]
    rw [hA]
    refine quenchedPosterior_mem_Icc (f := fun ξ x => ((∑ j, U j ω ξ * U j ω x) - m t ω) ^ 2) hu
      (((h1 ω).sub_const _).pow_const 2) fun ξ x => ⟨sq_nonneg _, sq_le_sq' ?_ ?_⟩
    · linarith [(abs_le.1 (h2 ω ξ x)).1, (hmX t ω).2]
    · linarith [(abs_le.1 (h2 ω ξ x)).2, (hmX t ω).1, (hmX t ω).2]
  clear hm hA
  have hAt (t : ℝ) : Measurable (A t) := hAJ.of_uncurry_left
  have hmt (t : ℝ) : Measurable (m t) := hmJ.of_uncurry_left
  have hle : s ≤ 2 * s := by linarith
  refine ⟨fun t => .of_mem_Icc _ _ (hAt t).aemeasurable (ae_of_all _ (hAX t)), ?_, ?_⟩
  · refine intervalIntegrable_of_measurable_of_abs_le
      hAJ.stronglyMeasurable.integral_prod_right'.measurable hle (M := (X + X) ^ 2) fun t _ => ?_
    have h := integral_mem_Icc_of_ae_mem_Icc (ν := P₀) (hAt t).aestronglyMeasurable
      (ae_of_all _ (hAX t))
    exact (abs_of_nonneg h.1).trans_le h.2
  · have hc : Measurable fun t => ∫ ω, m t ω ∂P₀ :=
      hmJ.stronglyMeasurable.integral_prod_right'.measurable
    have hV : Measurable fun t => Var[m t; P₀] := by
      simp only [fun t => variance_eq_integral (μ := P₀) (hmt t).aemeasurable]
      exact ((hmJ.sub (hc.comp measurable_fst)).pow_const
        2).stronglyMeasurable.integral_prod_right'.measurable
    refine intervalIntegrable_of_measurable_of_abs_le hV hle (M := ((X - 0) / 2) ^ 2) fun t _ => ?_
    rw [abs_of_nonneg (variance_nonneg _ _)]
    exact variance_le_sq_of_bounded (ae_of_all _ (hmX t)) (hmt t).aemeasurable

omit [StandardBorelSpace α] [Nonempty α] in
/-- The variance of the conditional free entropy is at most that of the log-partition function. -/
private theorem memLp_and_variance_separableFreeEntropy_le
    (hW : ∀ k, Measurable (Function.uncurry (W k))) (hU : ∀ j, Measurable (Function.uncurry (U j)))
    (hWb : ∀ k ω x, |W k ω x| ≤ B) (hUb : ∀ j ω x, |U j ω x| ≤ B) (t : ℝ) :
    MemLp (fun ω => separableFreeEntropy ν (Sum.elim b fun _ => √t)
        (Sum.elim (fun k => W k ω) (fun j => U j ω))) 2 P₀ ∧
      Var[fun ω => separableFreeEntropy ν (Sum.elim b fun _ => √t)
        (Sum.elim (fun k => W k ω) (fun j => U j ω)); P₀] ≤ Var[fun q : Ω × α × (K ⊕ ι → ℝ) =>
        separableLogZ ν (Sum.elim b fun _ => √t)
          (Sum.elim (fun k => W k q.1) (fun j => U j q.1)) q.2.1 q.2.2;
        P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))] := by
  have hLog := memLp_separableLogZ_sumElim_sqrt (P₀ := P₀) (ν := ν) (b := b) hW hU hWb hUb t
  obtain ⟨h1, h2⟩ := ae_memLp_two_and_memLp_two_integral_prod_right hLog
  have h3 := variance_integral_prod_right_le_variance hLog
  dsimp only at h1 h2 h3
  have hF : (fun ω => separableFreeEntropy ν (Sum.elim b fun _ => √t)
      (Sum.elim (fun k => W k ω) (fun j => U j ω))) =ᵐ[P₀] fun ω => ∫ p : α × (K ⊕ ι → ℝ),
        separableLogZ ν (Sum.elim b fun _ => √t)
          (Sum.elim (fun k => W k ω) (fun j => U j ω)) p.1 p.2
          ∂ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1) := by
    filter_upwards [h1] with ω hω
    rw [separableFreeEntropy_def, integral_prod _ (hω.integrable one_le_two)]
  refine ⟨(memLp_congr_ae hF).2 h2, ?_⟩
  rwa [variance_congr hF]

/-- **The fluctuations of the conditional mean of the overlap.** If the log-partition function of
the channel with random features and a side channel has variance at most `V`, then the variance over
the disorder of the conditional mean of the overlap `∑ j, U j ω ξ * U j ω x`, averaged over the
signal-to-noise ratios `t ∈ [s, 2 s]`, is at most `4 δ (N B²)² + 72 V s / δ²`, `N = card ι`. -/
theorem intervalIntegral_variance_quenchedPosterior_sideOverlap_le
    (hW : ∀ k, Measurable (Function.uncurry (W k))) (hU : ∀ j, Measurable (Function.uncurry (U j)))
    (hB : 0 ≤ B) (hWb : ∀ k ω x, |W k ω x| ≤ B) (hUb : ∀ j ω x, |U j ω x| ≤ B)
    (hb : ∀ k, 0 ≤ b k) {s δ V : ℝ} (hδ : 0 < δ) (hδs : δ < s)
    (hV : ∀ t ∈ Icc (s - δ) (2 * s + δ), Var[fun q : Ω × α × (K ⊕ ι → ℝ) =>
        separableLogZ ν (Sum.elim b fun _ => √t)
          (Sum.elim (fun k => W k q.1) (fun j => U j q.1)) q.2.1 q.2.2;
        P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))] ≤ V) :
    ∫ t in s..2 * s, Var[fun ω => quenchedPosterior ν (Sum.elim b fun _ => √t)
        (Sum.elim (fun k => W k ω) (fun j => U j ω)) (fun p x => ∑ j, U j ω p.1 * U j ω x); P₀] ≤
      4 * δ * (Fintype.card ι * B ^ 2) ^ 2 + 72 * V * s / δ ^ 2 := by
  set m : ℝ → Ω → ℝ := fun t ω => quenchedPosterior ν (Sum.elim b fun _ => √t)
    (Sum.elim (fun k => W k ω) (fun j => U j ω)) (fun p x => ∑ j, U j ω p.1 * U j ω x) with hm
  set X : ℝ := Fintype.card ι * B ^ 2 with hX
  have hw (ω : Ω) (k : K) : Measurable (W k ω) := (hW k).of_uncurry_left
  have hu' (ω : Ω) (j : ι) : Measurable (U j ω) := (hU j).of_uncurry_left
  have hmX (t : ℝ) : Measurable (m t) ∧ ∀ ω, m t ω ∈ Icc 0 X :=
    measurable_and_quenchedPosterior_sideOverlap_mem hW hU hWb hUb t
  have hF (t : ℝ) := memLp_and_variance_separableFreeEntropy_le (P₀ := P₀) (ν := ν) (b := b) hW hU
    hWb hUb t
  have h := intervalIntegral_integral_sq_deriv_sub_le (μ := P₀) (δ := δ) (s := s) (V := V)
    (g := fun t ω => separableFreeEntropy ν (Sum.elim b fun _ => √t)
    (Sum.elim (fun k => W k ω) (fun j => U j ω)))
    (g' := fun t ω => m t ω / 2)
    (fun ω => convexOn_separableFreeEntropy_sumElim_sqrt (hw ω) (hu' ω) hB (fun k => hWb k ω)
      (fun j => hUb j ω) hb)
    (fun ω t ht => hasDerivAt_separableFreeEntropy_sumElim_sqrt (hw ω) (hu' ω) hB (fun k => hWb k ω)
      (fun j => hUb j ω) ht) (fun t _ => (hF t).1) hδ hδs fun t ht => (hF t).2.trans (hV t ht)
  have e (t : ℝ) : ∫ ω, (m t ω / 2 - ∫ ω', m t ω' / 2 ∂P₀) ^ 2 ∂P₀ = Var[m t; P₀] / 4 := by
    rw [variance_eq_integral (hmX t).1.aemeasurable, integral_div,
      eq_div_iff four_ne_zero, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  simp only [e] at h
  simp only [intervalIntegral.integral_div, integral_div] at h
  have hM (t : ℝ) : (∫ ω, m t ω ∂P₀) ∈ Icc 0 X :=
    integral_mem_Icc_of_ae_mem_Icc (hmX t).1.aestronglyMeasurable (ae_of_all _ (hmX t).2)
  have hsq : ((∫ ω, m (2 * s + δ) ω ∂P₀) / 2 - (∫ ω, m (s - δ) ω ∂P₀) / 2) ^ 2 ≤ (X / 2) ^ 2 :=
    sq_le_sq' (by linarith [(hM (2 * s + δ)).1, (hM (s - δ)).2])
      (by linarith [(hM (2 * s + δ)).2, (hM (s - δ)).1])
  have h3 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 4 * δ by positivity)
  have e3 : 72 * V * s / δ ^ 2 = 4 * (18 * V * s / δ ^ 2) := by ring
  rw [e3]
  linarith only [h, h3]

/-- **Overlap concentration with quenched disorder.** The base observations have features `W k ω`
and the side observations have features `U j ω`. All are bounded by `B` and depend on a random
variable `ω`, known to the observer. If the log-partition function of the channel with side
observations has variance at most `V` for `t ∈ [s - δ, 2 s + δ]`, over the disorder, the signal and
the noise, then the mean square distance of the overlap `∑ j, U j ω ξ * U j ω x` to its mean over
everything, averaged over `t ∈ [s, 2 s]`, is at most the sum of the bounds of the conditional
variance and of the variance of the conditional mean. With
`N = card ι`, `V = O(N)` and `δ = N ^ (-1 / 3)` this is `o(N ^ 2)`. -/
theorem intervalIntegral_integral_quenchedPosterior_sq_sideOverlap_sub_mean_le
    (hW : ∀ k, Measurable (Function.uncurry (W k))) (hU : ∀ j, Measurable (Function.uncurry (U j)))
    (hB : 0 ≤ B) (hWb : ∀ k ω x, |W k ω x| ≤ B) (hUb : ∀ j ω x, |U j ω x| ≤ B)
    (hb : ∀ k, 0 ≤ b k) {s δ V : ℝ} (hδ : 0 < δ) (hδs : δ ≤ s / 2)
    (hV : ∀ t ∈ Icc (s - δ) (2 * s + δ), Var[fun q : Ω × α × (K ⊕ ι → ℝ) =>
        separableLogZ ν (Sum.elim b fun _ => √t)
          (Sum.elim (fun k => W k q.1) (fun j => U j q.1)) q.2.1 q.2.2;
        P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))] ≤ V) :
    ∫ t in s..2 * s, ∫ ω, quenchedPosterior ν (Sum.elim b fun _ => √t)
        (Sum.elim (fun k => W k ω) (fun j => U j ω)) (fun p x => ((∑ j, U j ω p.1 * U j ω x) -
          ∫ ω', quenchedPosterior ν (Sum.elim b fun _ => √t)
            (Sum.elim (fun k => W k ω') (fun j => U j ω'))
            (fun p x => ∑ j, U j ω' p.1 * U j ω' x) ∂P₀) ^ 2) ∂P₀ ≤
      4 * (Fintype.card ι * (3 * B ^ 2 + 2 * B / √(s / 2)) +
        8 * δ * (Fintype.card ι * (3 * B ^ 2 + 2 * B / √(s / 2))) ^ 2 +
        36 * (2 * V + 5 * B ^ 2 * s * Fintype.card ι) * s / δ ^ 2 +
        B ^ 2 * Fintype.card ι / 2) +
      (4 * δ * (Fintype.card ι * B ^ 2) ^ 2 + 72 * V * s / δ ^ 2) := by
  have hs : 0 < s := by linarith
  obtain ⟨hAi, hA, hD⟩ := intervalIntegrable_sideOverlap (P₀ := P₀) (ν := ν) (b := b) hW hU hWb
    hUb hs (fun _ _ => rfl) fun _ _ => rfl
  have hu' (ω : Ω) (j : ι) : Measurable (U j ω) := (hU j).of_uncurry_left
  have h1 (ω : Ω) := (measurable_and_abs_overlap_le (hu' ω) (fun j => hUb j ω)).1
  have h2 (ω : Ω) := (measurable_and_abs_overlap_le (hu' ω) (fun j => hUb j ω)).2
  have hsum := add_le_add
    (intervalIntegral_integral_quenchedPosterior_sq_sideOverlap_sub_le (P₀ := P₀) (ν := ν) (b := b)
      hW hU hB hWb hUb hδ hδs hV)
    (intervalIntegral_variance_quenchedPosterior_sideOverlap_le (P₀ := P₀) (ν := ν) (b := b) hW hU
      hB hWb hUb hb hδ (by linarith) hV)
  rw [← intervalIntegral.integral_add hA hD] at hsum
  refine (le_of_eq (intervalIntegral.integral_congr fun t _ => ?_)).trans hsum
  obtain ⟨hm, hmX⟩ := measurable_and_quenchedPosterior_sideOverlap_mem (ν := ν) (b := b) hW hU
    hWb hUb t
  have hu (ω : Ω) (k : K ⊕ ι) : Measurable (Sum.elim (fun k => W k ω) (fun j => U j ω) k) := by
    rcases k with k | j
    exacts [(hW k).of_uncurry_left, (hU j).of_uncurry_left]
  have hL := MemLp.of_bound (μ := P₀) (p := 2) hm.aestronglyMeasurable (Fintype.card ι * B ^ 2)
    (ae_of_all _ fun ω => (abs_of_nonneg (hmX ω).1).trans_le (hmX ω).2)
  have hsq := (hL.sub (memLp_const (∫ ω, quenchedPosterior ν (Sum.elim b fun _ => √t)
    (Sum.elim (fun k => W k ω) (fun j => U j ω))
    (fun p x => ∑ j, U j ω p.1 * U j ω x) ∂P₀))).integrable_sq
  simp only [Pi.sub_apply] at hsq
  rw [variance_eq_integral hm.aemeasurable, ← integral_add (hAi t) hsq]
  exact integral_congr_ae
    (ae_of_all _ fun ω => quenchedPosterior_sub_sq_eq_add (hu ω) (h1 ω) (h2 ω) _)

end Disorder

end ProbabilityTheory
