/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannel
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.PriorComparison
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannelMutualInfo
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SignalPlusNoiseLaw
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.Prod.MulLog

/-!
# The entropy of observations with Gaussian noise

The observations are `y k = U k ω + z k`, where `z` is a standard Gaussian vector and the features
`U k` are functions of a hidden variable `ω`. With respect to the law of the noise, `y` has the
density `Z y`, the mean of `exp (∑ k, (y k * U k ω - U k ω ^ 2 / 2))`. The free entropy is the
integral of `Z * log Z`. Here only square-integrable features are needed.

The features can also depend on a known variable `t`, for example on the design of a generalized
linear model, or on the known part of the input of an output channel. Two families of features
that are close in `L²` have almost the same mean free entropy, with an explicit bound.

## Main results

* `ProbabilityTheory.integrable_and_integral_mul_log_eq_separableFreeEntropy`: the integral of
  `Z * log Z`.
* `ProbabilityTheory.integrable_mul_log_integral_exp_of_memLp_two`: the integrability for random
  features.
* `ProbabilityTheory.abs_integral_integral_mul_log_sub_le`: the comparison of random features.
* `ProbabilityTheory.abs_integral_integral_mul_log_sub_le_of_measurePreserving`: the comparison for
  features with a common law.

## References

* No source found for these statements. The comparison for fixed features is in
  `PriorComparison.lean`.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {Ω K : Type*} [MeasurableSpace Ω] [Fintype K] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : K → Ω → ℝ}

/-- **The free entropy as an integral over the observation.** The observations are
`y k = U k ω + z k` with independent standard Gaussian noise. Let `Z y` be the mean of the
likelihood `exp (∑ k, (y k * U k ω - U k ω ^ 2 / 2))`. If the features `U k` are square-integrable,
then `Z * log Z` is integrable with respect to the law of the noise, and its integral is the free
entropy. -/
theorem integrable_and_integral_mul_log_eq_separableFreeEntropy (hU : ∀ k, Measurable (U k))
    (h2 : ∀ k, MemLp (U k) 2 P) :
    Integrable (fun y : K → ℝ => (∫ ω, exp (∑ k, (y k * U k ω - U k ω ^ 2 / 2)) ∂P) *
        log (∫ ω, exp (∑ k, (y k * U k ω - U k ω ^ 2 / 2)) ∂P))
      (Measure.pi fun _ => gaussianReal 0 1) ∧
    ∫ y : K → ℝ, (∫ ω, exp (∑ k, (y k * U k ω - U k ω ^ 2 / 2)) ∂P) *
        log (∫ ω, exp (∑ k, (y k * U k ω - U k ω ^ 2 / 2)) ∂P)
          ∂(Measure.pi fun _ => gaussianReal 0 1) =
      separableFreeEntropy P (fun _ => 1) U := by
  classical
  have hm : Measurable fun ω => WithLp.toLp 2 fun k => U k ω := by fun_prop
  have hP : IsProbabilityMeasure (P.map fun ω => WithLp.toLp 2 fun k => U k ω) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hi := integrable_log_gaussianChannelZ (P.map fun ω => WithLp.toLp 2 fun k => U k ω) one_pos
    ((memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).2 (MemLp.of_eval_piLp h2))
  have hF := gaussianChannelFreeEntropy_map_toLp hU h2 one_pos
  have hZm := measurable_gaussianChannelZ (P.map fun ω => WithLp.toLp 2 fun k => U k ω) one_pos
  have hZ0 := gaussianChannelZ_pos (P.map fun ω => WithLp.toLp 2 fun k => U k ω) one_pos
  have hZ (y : K → ℝ) : gaussianChannelZ (P.map fun ω => WithLp.toLp 2 fun k => U k ω) 1
      (WithLp.toLp 2 y) = ∫ ω, exp (∑ k, (y k * U k ω - U k ω ^ 2 / 2)) ∂P := by
    rw [gaussianChannelZ_def, integral_map hm.aemeasurable (by fun_prop)]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Finset.sum_sub_distrib,
      Finset.sum_div]
  have hγ : multivariateGaussian (0 : EuclideanSpace ℝ K) ((1 : ℝ) • (1 : Matrix K K ℝ)) =
      (Measure.pi fun _ => gaussianReal 0 1).map (WithLp.toLp 2) := by
    rw [one_smul, multivariateGaussian_zero_one, map_pi_eq_stdGaussian]
  rw [gaussianChannelFreeEntropy_def, inv_one] at hF
  rw [conv_multivariateGaussian_eq_withDensity_gaussianChannelZ _ one_pos] at hi hF
  rw [inv_one] at hi hZm hZ0 hF
  rw [TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hZm.aemeasurable
    (.of_forall fun y => (hZ0 y).le), hγ, integrable_map_measure (by fun_prop) (by fun_prop)] at hi
  rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hZm.aemeasurable
    (.of_forall fun y => (hZ0 y).le), hγ, integral_map (by fun_prop) (by fun_prop), sqrt_one] at hF
  simp only [hZ, smul_eq_mul, Function.comp_def] at hi hF
  exact ⟨hi, hF⟩

/-- The comparison of two families of features for observations with Gaussian noise. The hidden
variable has a finite law `Q`, which need not be a probability measure. -/
private theorem abs_integral_mul_log_sub_le {Q : Measure Ω} [IsFiniteMeasure Q] {U' : K → Ω → ℝ}
    (hU : ∀ k, Measurable (U k)) (hU' : ∀ k, Measurable (U' k)) (h2 : ∀ k, MemLp (U k) 2 Q)
    (h2' : ∀ k, MemLp (U' k) 2 Q) :
    |∫ y : K → ℝ, (∫ ω, exp (∑ k, (y k * U k ω - U k ω ^ 2 / 2)) ∂Q) *
        log (∫ ω, exp (∑ k, (y k * U k ω - U k ω ^ 2 / 2)) ∂Q)
          ∂(Measure.pi fun _ => gaussianReal 0 1) -
      ∫ y : K → ℝ, (∫ ω, exp (∑ k, (y k * U' k ω - U' k ω ^ 2 / 2)) ∂Q) *
        log (∫ ω, exp (∑ k, (y k * U' k ω - U' k ω ^ 2 / 2)) ∂Q)
          ∂(Measure.pi fun _ => gaussianReal 0 1)| ≤
      √(∑ k, ∫ ω, U k ω ^ 2 ∂Q + ∑ k, ∫ ω, U' k ω ^ 2 ∂Q) *
        √(∑ k, ∫ ω, (U k ω - U' k ω) ^ 2 ∂Q) := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp
  have : NeZero Q := ⟨hQ⟩
  obtain ⟨c, hc⟩ : ∃ c, Q.real univ = c := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ measureReal_univ_pos
  obtain ⟨P, hP⟩ : ∃ P, (Q univ)⁻¹ • Q = P := ⟨_, rfl⟩
  have hP1 : IsProbabilityMeasure P := hP ▸ isProbabilityMeasureSMul
  have hint (F : Ω → ℝ) : ∫ ω, F ω ∂Q = c * ∫ ω, F ω ∂P := by
    rw [← hP, ← hc]
    exact (measure_smul_average Q F).symm
  have hL {V : K → Ω → ℝ} (hV : ∀ k, MemLp (V k) 2 Q) (k : K) : MemLp (V k) 2 P :=
    hP ▸ (hV k).smul_measure (ENNReal.inv_ne_top.2 (Measure.measure_univ_ne_zero.2 hQ))
  -- the integral for `Q` in terms of the free entropy for the normalized law
  have h3 {V : K → Ω → ℝ} (hVm : ∀ k, Measurable (V k)) (hV : ∀ k, MemLp (V k) 2 Q) :
      ∫ y : K → ℝ, (∫ ω, exp (∑ k, (y k * V k ω - V k ω ^ 2 / 2)) ∂Q) *
        log (∫ ω, exp (∑ k, (y k * V k ω - V k ω ^ 2 / 2)) ∂Q)
          ∂(Measure.pi fun _ => gaussianReal 0 1) =
        c * separableFreeEntropy P (fun _ => 1) V + c * log c := by
    have h4 := integrable_and_integral_mul_log_eq_separableFreeEntropy hVm (hL hV)
    have h5 := integrable_and_integral_mul_exp_signal_pi_gaussianReal (m := P)
      (u := fun ω k => V k ω) (by fun_prop) (integrable_const 1)
    simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at h5
    simp only [hint, mul_log_mul]
    rw [integral_add (h4.1.const_mul c) (h5.1.integral_prod_left.const_mul _)]
    rw [integral_const_mul, integral_const_mul, h4.2]
    rw [← integral_prod _ h5.1, h5.2, mul_one]
  have h0 (V : K → Ω → ℝ) : 0 ≤ ∑ k, ∫ ω, V k ω ^ 2 ∂P :=
    Finset.sum_nonneg fun k _ => integral_nonneg fun _ => sq_nonneg _
  have h7 := abs_separableFreeEntropy_sub_le hU hU' (hL h2) (hL h2') (fun _ => 1)
    (M := ∑ k, ∫ ω, U k ω ^ 2 ∂P + ∑ k, ∫ ω, U' k ω ^ 2 ∂P)
    (D := ∑ k, ∫ ω, (U k ω - U' k ω) ^ 2 ∂P)
    (by simpa only [one_pow, one_mul] using le_add_of_nonneg_right (h0 U'))
    (by simpa only [one_pow, one_mul] using le_add_of_nonneg_left (h0 U))
    (by simp only [one_pow, one_mul, le_refl])
  rw [h3 hU h2, h3 hU' h2', add_sub_add_right_eq_sub]
  rw [← mul_sub, abs_mul, abs_of_pos hc0]
  simp only [hint, ← Finset.mul_sum, ← mul_add]
  rw [sqrt_mul hc0.le, sqrt_mul hc0.le, mul_mul_mul_comm, mul_self_sqrt hc0.le]
  exact mul_le_mul_of_nonneg_left h7 hc0.le

section Covariate

variable {T : Type*} [MeasurableSpace T] {τ : Measure T} {V V' : K → T × Ω → ℝ}

/-- The data, the noisy observations and the hidden variable in the order that is used for the law
of a signal plus noise. -/
private theorem measurePreserving_noise_fst {P : Measure Ω} [SFinite τ] [SFinite P] :
    MeasurePreserving (fun q : (T × (K → ℝ)) × Ω => (q.1.2, (q.1.1, q.2)))
      ((τ.prod (Measure.pi fun _ => gaussianReal 0 1)).prod P)
      ((Measure.pi fun _ => gaussianReal 0 1).prod (τ.prod P)) :=
  (measurePreserving_prodAssoc _ _ _).comp (Measure.measurePreserving_swap.prod (.id P))

section Weight

variable {P : Measure Ω} [IsFiniteMeasure τ] [IsFiniteMeasure P] {W : T × Ω → ℝ}

/-- **The integrand `Z * log Z` is integrable for random features and a weight.** The known variable
`t` and the hidden variable `ω` have the joint density `W` with respect to `τ.prod P`. The functions
`W` and `W * log W` are integrable, and the features `V k (t, ω)` are square-integrable with respect
to the joint law. -/
theorem integrable_mul_log_integral_weight_mul_exp (hWm : Measurable W) (hW0 : ∀ p, 0 ≤ W p)
    (hW : Integrable W (τ.prod P)) (hWL : Integrable (fun p => W p * log (W p)) (τ.prod P))
    (hV : ∀ k, Measurable (V k)) (h2 : ∀ k, Integrable (fun p => W p * V k p ^ 2) (τ.prod P)) :
    Integrable (fun p : T × (K → ℝ) =>
        (∫ ω, W (p.1, ω) * exp (∑ k, (p.2 k * V k (p.1, ω) - V k (p.1, ω) ^ 2 / 2)) ∂P) *
          log (∫ ω, W (p.1, ω) * exp (∑ k, (p.2 k * V k (p.1, ω) - V k (p.1, ω) ^ 2 / 2)) ∂P))
      (τ.prod (Measure.pi fun _ => gaussianReal 0 1)) := by
  have hVm : Measurable fun p k => V k p := .of_eval hV
  have hs := measurePreserving_noise_fst (K := K) (τ := τ) (P := P)
  have h3 {D : T × Ω → ℝ} (hD : Integrable D (τ.prod P)) := hs.integrable_comp_of_integrable
    (integrable_and_integral_mul_exp_signal_pi_gaussianReal hVm hD).1
  have hfin : IsFiniteMeasure ((τ.prod P).withDensity fun p => ENNReal.ofReal (W p)) :=
    isFiniteMeasure_withDensity_ofReal hW.2
  have h4 := integrable_exp_signal_mul_log_pi_gaussianReal
    (m := (τ.prod P).withDensity fun p => ENNReal.ofReal (W p)) hVm fun k =>
      (memLp_two_iff_integrable_sq (hV k).aestronglyMeasurable).2
        ((TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hWm.aemeasurable
          (.of_forall hW0)).2 (h2 k))
  rw [prod_withDensity_right (by fun_prop)] at h4
  have h5 := hs.integrable_comp_of_integrable
    ((TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
      (ρ := fun p : (K → ℝ) × (T × Ω) => W p.2) (by fun_prop) (.of_forall fun _ => hW0 _)).1 h4)
  simp only [Function.comp_def, smul_eq_mul] at h3 h5
  refine Measure.integrable_marginal_mul_log_left (τ.prod (Measure.pi fun _ => gaussianReal 0 1)) P
    (g := fun q : (T × (K → ℝ)) × Ω => W (q.1.1, q.2) *
      exp (∑ k, (q.1.2 k * V k (q.1.1, q.2) - V k (q.1.1, q.2) ^ 2 / 2))) (h3 hW)
    (((h3 hWL).add h5).congr (.of_forall fun q => ?_))
  exact (add_comm _ _).trans (mul_log_mul _ _).symm

/-- **Comparison of two families of random features, with a weight.** The known variable `t` and the
hidden variable `ω` have the joint density `W` with respect to `τ.prod P`, and the observations of
the features `V k (t, ω)` or `V' k (t, ω)` have Gaussian noise. The integrals of `Z * log Z` differ
by at most the square root of the sum of all second moments times the distance of the features in
`L²`. All moments are for the joint law with the density `W`. -/
theorem abs_integral_integral_weight_mul_log_sub_le (hWm : Measurable W) (hW0 : ∀ p, 0 ≤ W p)
    (hW : Integrable W (τ.prod P)) (hWL : Integrable (fun p => W p * log (W p)) (τ.prod P))
    (hV : ∀ k, Measurable (V k)) (hV' : ∀ k, Measurable (V' k))
    (h2 : ∀ k, Integrable (fun p => W p * V k p ^ 2) (τ.prod P))
    (h2' : ∀ k, Integrable (fun p => W p * V' k p ^ 2) (τ.prod P)) :
    |∫ t, ∫ y : K → ℝ,
        (∫ ω, W (t, ω) * exp (∑ k, (y k * V k (t, ω) - V k (t, ω) ^ 2 / 2)) ∂P) *
        log (∫ ω, W (t, ω) * exp (∑ k, (y k * V k (t, ω) - V k (t, ω) ^ 2 / 2)) ∂P)
          ∂(Measure.pi fun _ => gaussianReal 0 1) ∂τ -
      ∫ t, ∫ y : K → ℝ,
        (∫ ω, W (t, ω) * exp (∑ k, (y k * V' k (t, ω) - V' k (t, ω) ^ 2 / 2)) ∂P) *
        log (∫ ω, W (t, ω) * exp (∑ k, (y k * V' k (t, ω) - V' k (t, ω) ^ 2 / 2)) ∂P)
          ∂(Measure.pi fun _ => gaussianReal 0 1) ∂τ| ≤
      √(∑ k, ∫ p, W p * V k p ^ 2 ∂τ.prod P + ∑ k, ∫ p, W p * V' k p ^ 2 ∂τ.prod P) *
        √(∑ k, ∫ p, W p * (V k p - V' k p) ^ 2 ∂τ.prod P) := by
  have h3 {U : K → T × Ω → ℝ} (hU : ∀ k, Measurable (U k)) (t : T) (k : K) :
      Measurable fun ω => U k (t, ω) := (hU k).comp measurable_prodMk_left
  have h5 {U : K → T × Ω → ℝ} (hU2 : ∀ k, Integrable (fun p => W p * U k p ^ 2) (τ.prod P)) :
      Integrable (fun t => ∑ k, ∫ ω, W (t, ω) * U k (t, ω) ^ 2 ∂P) τ ∧
        ∫ t, ∑ k, ∫ ω, W (t, ω) * U k (t, ω) ^ 2 ∂P ∂τ =
          ∑ k, ∫ p, W p * U k p ^ 2 ∂τ.prod P := by
    refine ⟨integrable_finsetSum _ fun k _ => (hU2 k).integral_prod_left, ?_⟩
    rw [integral_finsetSum _ fun k _ => (hU2 k).integral_prod_left]
    exact Finset.sum_congr rfl fun k _ => (integral_prod _ (hU2 k)).symm
  have h6 (U : K → T × Ω → ℝ) (t : T) : 0 ≤ ∑ k, ∫ ω, W (t, ω) * U k (t, ω) ^ 2 ∂P :=
    Finset.sum_nonneg fun k _ => integral_nonneg fun _ => mul_nonneg (hW0 _) (sq_nonneg _)
  have h7 := h5 (U := fun k p => V k p - V' k p) fun k => by
    refine (((h2 k).add (h2' k)).const_mul 2).mono' (by fun_prop) (.of_forall fun p => ?_)
    rw [norm_of_nonneg (mul_nonneg (hW0 p) (sq_nonneg _)), Pi.add_apply, ← mul_add,
      mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (V k p + V' k p)]) (hW0 p)
  have h8 := (h5 h2).1.add (h5 h2').1
  rw [← integral_sub
    (integrable_mul_log_integral_weight_mul_exp hWm hW0 hW hWL hV h2).integral_prod_left
    (integrable_mul_log_integral_weight_mul_exp hWm hW0 hW hWL hV' h2').integral_prod_left,
    ← norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((memLp_two_sqrt_of_integrable h8
    (.of_forall fun t => add_nonneg (h6 V t) (h6 V' t))).integrable_mul
      (memLp_two_sqrt_of_integrable h7.1 (.of_forall (h6 fun k p => V k p - V' k p)))) ?_).trans ?_
  · filter_upwards [hW.prod_right_ae, ae_all_iff.2 fun k => (h2 k).prod_right_ae,
      ae_all_iff.2 fun k => (h2' k).prod_right_ae] with t ht ht2 ht2'
    have hm : Measurable fun ω => W (t, ω) := hWm.comp measurable_prodMk_left
    have hfin : IsFiniteMeasure (P.withDensity fun ω => ENNReal.ofReal (W (t, ω))) :=
      isFiniteMeasure_withDensity_ofReal ht.2
    have hint (F : Ω → ℝ) : ∫ ω, F ω ∂(P.withDensity fun ω => ENNReal.ofReal (W (t, ω))) =
        ∫ ω, W (t, ω) * F ω ∂P :=
      TauCeti.MeasureTheory.integral_withDensity_ofReal hm.aemeasurable
        (.of_forall fun _ => hW0 _) F
    have hL {U : K → T × Ω → ℝ} (hU : ∀ k, Measurable (U k))
        (h : ∀ k, Integrable (fun ω => W (t, ω) * U k (t, ω) ^ 2) P) (k : K) :
        MemLp (fun ω => U k (t, ω)) 2 (P.withDensity fun ω => ENNReal.ofReal (W (t, ω))) :=
      (memLp_two_iff_integrable_sq (h3 hU t k).aestronglyMeasurable).2
        ((TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hm.aemeasurable
          (.of_forall fun _ => hW0 _)).2 (h k))
    have h9 := abs_integral_mul_log_sub_le (h3 hV t) (h3 hV' t) (hL hV ht2) (hL hV' ht2')
    simp only [hint] at h9
    exact h9
  · rw [← (h5 h2).2, ← (h5 h2').2, ← h7.2, ← integral_add (h5 h2).1 (h5 h2').1]
    exact integral_sqrt_mul_sqrt_le_of_integrable h8 h7.1
      (.of_forall fun t => add_nonneg (h6 V t) (h6 V' t))
      (.of_forall (h6 fun k p => V k p - V' k p))

end Weight

variable [IsProbabilityMeasure τ]

/-- **The integrand `Z * log Z` is integrable for random features.** The features `V k (t, ω)` also
depend on a known variable `t` with the law `τ`, for example on the design. They are
square-integrable with respect to the joint law. -/
theorem integrable_mul_log_integral_exp_of_memLp_two (hV : ∀ k, Measurable (V k))
    (h2 : ∀ k, MemLp (V k) 2 (τ.prod P)) :
    Integrable (fun p : T × (K → ℝ) =>
        (∫ ω, exp (∑ k, (p.2 k * V k (p.1, ω) - V k (p.1, ω) ^ 2 / 2)) ∂P) *
          log (∫ ω, exp (∑ k, (p.2 k * V k (p.1, ω) - V k (p.1, ω) ^ 2 / 2)) ∂P))
      (τ.prod (Measure.pi fun _ => gaussianReal 0 1)) := by
  simpa only [one_mul] using integrable_mul_log_integral_weight_mul_exp (τ := τ) (P := P)
    (W := fun _ => 1) measurable_const (fun _ => zero_le_one) (integrable_const 1)
    (integrable_const _) hV fun k => by simpa only [one_mul] using (h2 k).integrable_sq

/-- **Comparison of two families of random features.** The features `V k (t, ω)` and `V' k (t, ω)`
depend on a known variable `t` with the law `τ`, and the observations have Gaussian noise. The mean
free entropies differ by at most the square root of the sum of all second moments times the distance
of the features in `L²`. No boundedness is needed. -/
theorem abs_integral_integral_mul_log_sub_le (hV : ∀ k, Measurable (V k))
    (hV' : ∀ k, Measurable (V' k)) (h2 : ∀ k, MemLp (V k) 2 (τ.prod P))
    (h2' : ∀ k, MemLp (V' k) 2 (τ.prod P)) :
    |∫ t, ∫ y : K → ℝ, (∫ ω, exp (∑ k, (y k * V k (t, ω) - V k (t, ω) ^ 2 / 2)) ∂P) *
        log (∫ ω, exp (∑ k, (y k * V k (t, ω) - V k (t, ω) ^ 2 / 2)) ∂P)
          ∂(Measure.pi fun _ => gaussianReal 0 1) ∂τ -
      ∫ t, ∫ y : K → ℝ, (∫ ω, exp (∑ k, (y k * V' k (t, ω) - V' k (t, ω) ^ 2 / 2)) ∂P) *
        log (∫ ω, exp (∑ k, (y k * V' k (t, ω) - V' k (t, ω) ^ 2 / 2)) ∂P)
          ∂(Measure.pi fun _ => gaussianReal 0 1) ∂τ| ≤
      √(∑ k, ∫ p, V k p ^ 2 ∂τ.prod P + ∑ k, ∫ p, V' k p ^ 2 ∂τ.prod P) *
        √(∑ k, ∫ p, (V k p - V' k p) ^ 2 ∂τ.prod P) := by
  simpa only [one_mul] using abs_integral_integral_weight_mul_log_sub_le (τ := τ) (P := P)
    (W := fun _ => 1) measurable_const (fun _ => zero_le_one) (integrable_const 1)
    (integrable_const _) hV hV' (fun k => by simpa only [one_mul] using (h2 k).integrable_sq)
    fun k => by simpa only [one_mul] using (h2' k).integrable_sq

/-- **Comparison of two families of features with a common law.** The features `ψ (g k (t, ω))` and
`ψ' (g k (t, ω))` are functions of variables `g k (t, ω)` that all have the law `η`. The difference
of the mean free entropies is at most linear in the number of the observations. -/
theorem abs_integral_integral_mul_log_sub_le_of_measurePreserving {E : Type*} [MeasurableSpace E]
    {η : Measure E} {g : K → T × Ω → E} (hg : ∀ k, MeasurePreserving (g k) (τ.prod P) η)
    {ψ ψ' : E → ℝ} (hψ : Measurable ψ) (hψ' : Measurable ψ') (h2 : MemLp ψ 2 η)
    (h2' : MemLp ψ' 2 η) :
    |∫ t, ∫ y : K → ℝ, (∫ ω, exp (∑ k, (y k * ψ (g k (t, ω)) - ψ (g k (t, ω)) ^ 2 / 2)) ∂P) *
        log (∫ ω, exp (∑ k, (y k * ψ (g k (t, ω)) - ψ (g k (t, ω)) ^ 2 / 2)) ∂P)
          ∂(Measure.pi fun _ => gaussianReal 0 1) ∂τ -
      ∫ t, ∫ y : K → ℝ, (∫ ω, exp (∑ k, (y k * ψ' (g k (t, ω)) - ψ' (g k (t, ω)) ^ 2 / 2)) ∂P) *
        log (∫ ω, exp (∑ k, (y k * ψ' (g k (t, ω)) - ψ' (g k (t, ω)) ^ 2 / 2)) ∂P)
          ∂(Measure.pi fun _ => gaussianReal 0 1) ∂τ| ≤
      Fintype.card K *
        (√(∫ e, ψ e ^ 2 ∂η + ∫ e, ψ' e ^ 2 ∂η) * √(∫ e, (ψ e - ψ' e) ^ 2 ∂η)) := by
  have h3 (k : K) {f : E → ℝ} (hf : Measurable f) : ∫ p, f (g k p) ∂τ.prod P = ∫ e, f e ∂η :=
    (hg k).integral_comp_of_aestronglyMeasurable hf.aestronglyMeasurable
  refine (abs_integral_integral_mul_log_sub_le (V := fun k p => ψ (g k p))
    (V' := fun k p => ψ' (g k p)) (fun k => hψ.comp (hg k).measurable)
    (fun k => hψ'.comp (hg k).measurable) (fun k => h2.comp_measurePreserving (hg k))
    fun k => h2'.comp_measurePreserving (hg k)).trans_eq ?_
  simp only [h3 _ (hψ.pow_const 2), h3 _ (hψ'.pow_const 2),
    h3 _ (f := fun e => (ψ e - ψ' e) ^ 2) (by fun_prop),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_add]
  rw [sqrt_mul (Nat.cast_nonneg _), sqrt_mul (Nat.cast_nonneg _), mul_mul_mul_comm,
    mul_self_sqrt (Nat.cast_nonneg _)]

end Covariate

end ProbabilityTheory
