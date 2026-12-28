/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module


public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.OverlapSideChannel
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableMMSE
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Moments.Variance

/-!
# Continuity of a separable Gaussian channel in its strengths

For the separable Gaussian channel `Y_k = a_k u_k(ξ) + z_k` with bounded features `u_k`, the
posterior averages, their averages over the signal and the noise, and the free entropy are
continuous functions of the vector `a` of strengths. The value `a_k = 0` is included.

## Main results

* `ProbabilityTheory.continuous_integral_separablePosterior`: posterior averages for a fixed
  signal and noise.
* `ProbabilityTheory.continuous_quenchedPosterior`: averages over the signal and the noise.
* `ProbabilityTheory.continuous_separableFreeEntropy`: the free entropy.
* `ProbabilityTheory.separableFreeEntropy_sqrt_sub_mem_Icc`: the free entropy is nondecreasing and
  Lipschitz in the signal-to-noise ratios `a_k ^ 2`.
* `ProbabilityTheory.exists_measure_forall_quenchedPosterior_eq_integral`: the averages over the
  signal, the noise and the posterior are integrals against one probability measure on pairs.
* `ProbabilityTheory.continuous_quenchedPosterior_sq_sub`: the variance of an observable under this
  measure is continuous in the strengths.
-/

@[expose] public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

variable {α K : Type*} [MeasurableSpace α] [Fintype K] {ν : Measure α} {u : K → α → ℝ} {B : ℝ}

/-- Near a vector `a₀` the strengths are bounded by `‖a₀‖ + 1`. -/
private theorem eventually_forall_abs_le (a₀ : K → ℝ) :
    ∀ᶠ a : K → ℝ in 𝓝 a₀, ∀ k, |a k| ≤ ‖a₀‖ + 1 := by
  filter_upwards [(continuous_norm (E := K → ℝ)).tendsto a₀ |>.eventually_le_const
    (lt_add_one ‖a₀‖)] with a ha k
  exact (norm_le_pi_norm a k).trans ha

/-- The integral of a bounded function against the Gibbs weight of the channel is continuous in the
strengths. -/
private theorem continuous_integral_exp_mul [IsFiniteMeasure ν] (hu : ∀ k, Measurable (u k))
    (hub : ∀ k x, |u k x| ≤ B) (ξ : α) (z : K → ℝ) {f : α → ℝ} (hf : Measurable f) {M : ℝ}
    (hfb : ∀ x, |f x| ≤ M) :
    Continuous fun a : K → ℝ => ∫ x, exp (∑ j, ((a j * u j ξ + z j) * (a j * u j x) -
      (a j * u j x) ^ 2 / 2)) * f x ∂ν := by
  refine continuous_iff_continuousAt.2 fun a₀ => continuousAt_of_dominated
    (bound := fun _ => exp (∑ k, (((‖a₀‖ + 1) * B + |z k|) * ((‖a₀‖ + 1) * B) +
      ((‖a₀‖ + 1) * B) ^ 2 / 2)) * M)
    (.of_forall fun a => (Measurable.mul (by fun_prop) hf).aestronglyMeasurable) ?_
    (integrable_const _) (.of_forall fun x => by fun_prop)
  filter_upwards [eventually_forall_abs_le a₀] with a ha
  refine .of_forall fun x => ?_
  rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul (exp_le_exp.2 ((le_abs_self _).trans (abs_separableEnergy_le hub a ha ξ z x)))
    (hfb x) (abs_nonneg _) (exp_pos _).le

/-- **Posterior averages are continuous in the strengths.** -/
theorem continuous_integral_separablePosterior [IsFiniteMeasure ν] [NeZero ν]
    (hu : ∀ k, Measurable (u k)) (hub : ∀ k x, |u k x| ≤ B) (ξ : α) (z : K → ℝ) {f : α → ℝ}
    (hf : Measurable f) {M : ℝ} (hfb : ∀ x, |f x| ≤ M) :
    Continuous fun a : K → ℝ => ∫ x, f x ∂separablePosterior ν a u ξ z := by
  have h1 := continuous_integral_exp_mul (ν := ν) hu hub ξ z hf hfb
  have h2 := continuous_integral_exp_mul (ν := ν) hu hub ξ z measurable_const (f := fun _ => 1)
    (M := 1) (by simp)
  simp only [mul_one] at h2
  refine (h1.div h2 fun a => (integral_exp_pos ?_).ne').congr fun a => ?_
  · refine .of_bound (by fun_prop) (exp (∑ k, ((‖a‖ * B + |z k|) * (‖a‖ * B) +
      (‖a‖ * B) ^ 2 / 2))) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.2 ((le_abs_self _).trans
      (abs_separableEnergy_le hub a (norm_le_pi_norm a) ξ z x))
  · rw [separablePosterior_def, integral_tilted, Pi.div_apply, ← integral_div]
    exact integral_congr_ae (.of_forall fun x => by simp only [smul_eq_mul]; ring)

/-- **Averages over the signal, the noise and the posterior are continuous in the strengths.** The
observable is a bounded function of the signal and of the posterior sample. -/
theorem continuous_quenchedPosterior [IsProbabilityMeasure ν] (hu : ∀ k, Measurable (u k))
    (hub : ∀ k x, |u k x| ≤ B) {f : α → α → ℝ} (hf : Measurable (Function.uncurry f)) {M : ℝ}
    (hfb : ∀ ξ x, |f ξ x| ≤ M) :
    Continuous fun a : K → ℝ => quenchedPosterior ν a u fun p x => f p.1 x := by
  simp only [quenchedPosterior_def]
  refine continuous_of_dominated (bound := fun _ => M) (fun a =>
    (measurable_integral_separablePosterior_joint hu a (G := fun p x => f p.1 x)
      (by fun_prop)).aestronglyMeasurable) (fun a => .of_forall fun p => ?_)
    (integrable_const _) (.of_forall fun p =>
      continuous_integral_separablePosterior hu hub p.1 p.2 (by fun_prop) (hfb p.1))
  have := isProbabilityMeasure_separablePosterior (ν := ν) hu a p.1 p.2
  simpa using norm_integral_le_of_norm_le_const (μ := separablePosterior ν a u p.1 p.2)
    (f := f p.1) (C := M) (.of_forall fun x => hfb p.1 x)

/-- **The free entropy is continuous in the strengths.** -/
theorem continuous_separableFreeEntropy [IsProbabilityMeasure ν] (hu : ∀ k, Measurable (u k))
    (hub : ∀ k x, |u k x| ≤ B) : Continuous fun a : K → ℝ => separableFreeEntropy ν a u := by
  simp only [separableFreeEntropy_def]
  have hlog (ξ : α) (z : K → ℝ) : Continuous fun a : K → ℝ => separableLogZ ν a u ξ z := by
    have h := continuous_integral_exp_mul (ν := ν) hu hub ξ z measurable_const (f := fun _ => 1)
      (M := 1) (by simp)
    simp only [mul_one] at h
    simp only [separableLogZ_def]
    refine h.log fun a => (integral_exp_pos (.of_bound (by fun_prop) (exp (∑ k,
      ((‖a‖ * B + |z k|) * (‖a‖ * B) + (‖a‖ * B) ^ 2 / 2))) (.of_forall fun x => ?_))).ne'
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.2 ((le_abs_self _).trans
      (abs_separableEnergy_le hub a (norm_le_pi_norm a) ξ z x))
  refine continuous_iff_continuousAt.2 fun a₀ => ?_
  have hbd : ∀ᶠ a : K → ℝ in 𝓝 a₀, ∀ ξ z, |separableLogZ ν a u ξ z| ≤
      ∑ k, (((‖a₀‖ + 1) * B + |z k|) * ((‖a₀‖ + 1) * B) + ((‖a₀‖ + 1) * B) ^ 2 / 2) := by
    filter_upwards [eventually_forall_abs_le a₀] with a ha ξ z
    simpa using abs_separableLogZ_le (ν := ν) hu hub a ha ξ z
  have hint := integrable_separableLogZ_bound (K := K) (‖a₀‖ + 1) B
  refine continuousAt_of_dominated (bound := fun _ => ∫ z : K → ℝ,
      ∑ k, (((‖a₀‖ + 1) * B +
      |z k|) * ((‖a₀‖ + 1) * B) + ((‖a₀‖ + 1) * B) ^ 2 / 2)
        ∂Measure.pi fun _ : K => gaussianReal 0 1)
    (.of_forall fun a =>
    (measurable_integral_separableLogZ hu a).aestronglyMeasurable) ?_ (integrable_const _)
    (.of_forall fun ξ => continuousAt_of_dominated (.of_forall fun a =>
      ((measurable_separableLogZ hu a).comp measurable_prodMk_left).aestronglyMeasurable) ?_ hint
      (.of_forall fun z => (hlog ξ z).continuousAt))
  · filter_upwards [hbd] with a ha
    exact .of_forall fun ξ => norm_integral_le_of_norm_le hint (.of_forall (ha ξ))
  · filter_upwards [hbd] with a ha
    exact .of_forall (ha ξ)

/-- **The joint law of the signal and a posterior sample.** The averages `E⟨f (ξ, x)⟩` are the
integrals of `f` against a probability measure on the pairs `(ξ, x)`. -/
theorem exists_measure_forall_quenchedPosterior_eq_integral [IsProbabilityMeasure ν]
    (hu : ∀ k, Measurable (u k)) (a : K → ℝ) :
    ∃ ρ : Measure (α × α), IsProbabilityMeasure ρ ∧ ∀ (f : α → α → ℝ) (M : ℝ),
      Measurable (Function.uncurry f) → (∀ ξ x, |f ξ x| ≤ M) →
        quenchedPosterior ν a u (fun p x => f p.1 x) = ∫ y, f y.1 y.2 ∂ρ := by
  have hprob (p : α × (K → ℝ)) := isProbabilityMeasure_separablePosterior (ν := ν) hu a p.1 p.2
  let κ : Kernel (α × (K → ℝ)) α :=
    { toFun := fun p => separablePosterior ν a u p.1 p.2
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
        have h := (measurable_integral_separablePosterior_joint (ν := ν) hu a
          (G := fun _ x => s.indicator (fun _ => (1 : ℝ)) x)
          ((measurable_const.indicator hs).comp measurable_snd)).ennreal_ofReal
        have h1 (p : α × (K → ℝ)) :
            ENNReal.ofReal ((separablePosterior ν a u p.1 p.2).real s) =
              separablePosterior ν a u p.1 p.2 s := by
          have := hprob p
          exact ofReal_measureReal
        simpa only [integral_indicator_const _ hs, smul_eq_mul, mul_one, h1] using h }
  have : IsMarkovKernel κ := ⟨hprob⟩
  set P := ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)
  have hm : Measurable fun y : (α × (K → ℝ)) × α => (y.1.1, y.2) := by fun_prop
  refine ⟨(P ⊗ₘ κ).map fun y => (y.1.1, y.2),
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance,
    fun f M hf hfb => ?_⟩
  change _ = ∫ y, Function.uncurry f y ∂_
  have hint : Integrable (fun y : (α × (K → ℝ)) × α => Function.uncurry f (y.1.1, y.2)) (P ⊗ₘ κ) :=
    .of_bound (hf.comp hm).aestronglyMeasurable M (.of_forall fun y => hfb _ _)
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable, Measure.integral_compProd hint,
    quenchedPosterior_def]
  rfl

/-- The mean square distance of an observable to a constant is its variance plus the square of the
distance of the mean to the constant. -/
theorem quenchedPosterior_sub_sq_eq_add [IsProbabilityMeasure ν] {a : K → ℝ} {u : K → α → ℝ}
    (hu : ∀ k, Measurable (u k)) {f : α → α → ℝ} (hf : Measurable (Function.uncurry f)) {M : ℝ}
    (hfM : ∀ ξ x, |f ξ x| ≤ M) (c : ℝ) :
    quenchedPosterior ν a u (fun p x => (f p.1 x - c) ^ 2) =
      quenchedPosterior ν a u (fun p x =>
        (f p.1 x - quenchedPosterior ν a u fun p x => f p.1 x) ^ 2) +
      (quenchedPosterior ν a u (fun p x => f p.1 x) - c) ^ 2 := by
  obtain ⟨ρ, _, hρ⟩ := exists_measure_forall_quenchedPosterior_eq_integral (ν := ν) hu a
  have hsq (d : ℝ) : quenchedPosterior ν a u (fun p x => (f p.1 x - d) ^ 2) =
      ∫ y, (f y.1 y.2 - d) ^ 2 ∂ρ := by
    refine hρ (fun ξ x => (f ξ x - d) ^ 2) ((M + |d|) ^ 2) ((hf.sub_const d).pow_const 2)
      fun ξ x => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add_left (hfM ξ x) _)) 2
  have hL : MemLp (fun y : α × α => f y.1 y.2) 2 ρ :=
    .of_bound hf.aestronglyMeasurable M (ae_of_all _ fun y => hfM y.1 y.2)
  simp only [hsq, hρ f M hf hfM, integral_sub_sq_eq_variance_add hL, sub_self]
  ring

/-- The variance of a bounded observable under the average over the signal, the noise and the
posterior is the second moment minus the square of the mean. -/
theorem quenchedPosterior_sq_sub_eq [IsProbabilityMeasure ν] (hu : ∀ k, Measurable (u k))
    (a : K → ℝ) {f : α → α → ℝ} (hf : Measurable (Function.uncurry f)) {M : ℝ}
    (hfb : ∀ ξ x, |f ξ x| ≤ M) :
    quenchedPosterior ν a u (fun p x =>
        (f p.1 x - quenchedPosterior ν a u fun p x => f p.1 x) ^ 2) =
      quenchedPosterior ν a u (fun p x => f p.1 x ^ 2) -
        quenchedPosterior ν a u (fun p x => f p.1 x) ^ 2 := by
  have h := quenchedPosterior_sub_sq_eq_add (ν := ν) (a := a) hu hf hfb 0
  simp only [sub_zero] at h
  exact eq_sub_of_add_eq h.symm

/-- The variance of a bounded observable is continuous in the strengths. -/
theorem continuous_quenchedPosterior_sq_sub [IsProbabilityMeasure ν] (hu : ∀ k, Measurable (u k))
    (hub : ∀ k x, |u k x| ≤ B) {f : α → α → ℝ} (hf : Measurable (Function.uncurry f)) {M : ℝ}
    (hfb : ∀ ξ x, |f ξ x| ≤ M) :
    Continuous fun a : K → ℝ => quenchedPosterior ν a u fun p x =>
      (f p.1 x - quenchedPosterior ν a u fun p x => f p.1 x) ^ 2 := by
  simp only [quenchedPosterior_sq_sub_eq hu _ hf hfb]
  refine (continuous_quenchedPosterior hu hub (f := fun ξ x => f ξ x ^ 2) (hf.pow_const 2)
    (M := M ^ 2) fun ξ x => ?_).sub ((continuous_quenchedPosterior hu hub hf hfb).pow 2)
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hfb ξ x) 2

/-- **The free entropy is nondecreasing and Lipschitz in the signal-to-noise ratios.** If
`0 ≤ s k ≤ s' k`, then the free entropy at the strengths `√(s' k)` minus the one at `√(s k)` lies
between zero and `∑ k, (s' k - s k) * B ^ 2 / 2`. -/
theorem separableFreeEntropy_sqrt_sub_mem_Icc [IsProbabilityMeasure ν] [StandardBorelSpace α]
    [Nonempty α] (hu : ∀ k, Measurable (u k)) (hB : 0 ≤ B) (hub : ∀ k x, |u k x| ≤ B)
    {s s' : K → ℝ} (hs : ∀ k, 0 ≤ s k) (hss : ∀ k, s k ≤ s' k) :
    separableFreeEntropy ν (fun k => √(s' k)) u - separableFreeEntropy ν (fun k => √(s k)) u ∈
      Icc 0 (∑ k, (s' k - s k) * B ^ 2 / 2) := by
  set D : ℝ → ℝ := fun h => ∑ k, (s' k - s k) * 1 ^ 2 / 2 *
    ∫ p, separableMean ν (fun k => √(s k + h * (s' k - s k)) * 1) u p.1 p.2 k ^ 2
      ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)
  have hd (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) 1) : HasDerivAt
      (fun h => separableFreeEntropy ν (fun k => √(s k + h * (s' k - s k)) * 1) u) (D h) h := by
    have h1 := hasDerivAt_separableFreeEntropy_sqrt_add_mul (ν := ν) hu hB hub (fun _ => 1)
      (s := fun k => s k + h * (s' k - s k)) (s' := fun k => s' k - s k) fun k hk =>
        add_pos_of_nonneg_of_pos (hs k) (mul_pos hh.1 ((sub_nonneg.2 (hss k)).lt_of_ne' hk))
    refine ((h1.comp_of_eq h ((hasDerivAt_id' h).sub_const h) (sub_self h).symm).congr_deriv
      (mul_one _)).congr_of_eventuallyEq (.of_forall fun x => ?_)
    simp only [Function.comp_apply]
    congr! 4
    ring
  have hc : Continuous fun h : ℝ =>
      separableFreeEntropy ν (fun k => √(s k + h * (s' k - s k)) * 1) u :=
    (continuous_separableFreeEntropy hu hub).comp (by fun_prop)
  obtain ⟨h, hh, he⟩ := exists_hasDerivAt_eq_slope _ D one_pos hc.continuousOn hd
  simp only [one_mul, add_sub_cancel, zero_mul, add_zero, sub_zero, div_one, mul_one] at he
  rw [← he]
  have hM (k : K) : ∫ p, separableMean ν (fun k => √(s k + h * (s' k - s k)) * 1) u p.1 p.2 k ^ 2
      ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) ≤ B ^ 2 := by
    refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const (B ^ 2))
      (.of_forall fun p => ?_)).trans_eq (by simp)
    exact sq_le_sq' (abs_le.1 (abs_separableMean_le hB hub _ p.1 p.2 k)).1
      (abs_le.1 (abs_separableMean_le hB hub _ p.1 p.2 k)).2
  refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg ?_ (integral_nonneg fun _ => sq_nonneg _),
    Finset.sum_le_sum fun k _ => ?_⟩
  · linarith [hss k]
  · rw [one_pow, mul_one, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (hM k) (by linarith [hss k])

end ProbabilityTheory
