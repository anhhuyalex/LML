/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannel
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.PriorComparison
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannelMutualInfo
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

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

/-- The comparison of two families of features for observations with Gaussian noise. -/
private theorem abs_integral_mul_log_sub_le {U' : K → Ω → ℝ} (hU : ∀ k, Measurable (U k))
    (hU' : ∀ k, Measurable (U' k)) (h2 : ∀ k, MemLp (U k) 2 P) (h2' : ∀ k, MemLp (U' k) 2 P) :
    |∫ y : K → ℝ, (∫ ω, exp (∑ k, (y k * U k ω - U k ω ^ 2 / 2)) ∂P) *
        log (∫ ω, exp (∑ k, (y k * U k ω - U k ω ^ 2 / 2)) ∂P)
          ∂(Measure.pi fun _ => gaussianReal 0 1) -
      ∫ y : K → ℝ, (∫ ω, exp (∑ k, (y k * U' k ω - U' k ω ^ 2 / 2)) ∂P) *
        log (∫ ω, exp (∑ k, (y k * U' k ω - U' k ω ^ 2 / 2)) ∂P)
          ∂(Measure.pi fun _ => gaussianReal 0 1)| ≤
      √(∑ k, ∫ ω, U k ω ^ 2 ∂P + ∑ k, ∫ ω, U' k ω ^ 2 ∂P) *
        √(∑ k, ∫ ω, (U k ω - U' k ω) ^ 2 ∂P) := by
  have h0 (V : K → Ω → ℝ) : 0 ≤ ∑ k, ∫ ω, V k ω ^ 2 ∂P :=
    Finset.sum_nonneg fun k _ => integral_nonneg fun _ => sq_nonneg _
  rw [(integrable_and_integral_mul_log_eq_separableFreeEntropy hU h2).2,
    (integrable_and_integral_mul_log_eq_separableFreeEntropy hU' h2').2]
  refine abs_separableFreeEntropy_sub_le hU hU' h2 h2' _ ?_ ?_ ?_
  · simpa only [one_pow, one_mul] using le_add_of_nonneg_right (h0 U')
  · simpa only [one_pow, one_mul] using le_add_of_nonneg_left (h0 U)
  · simp only [one_pow, one_mul, le_refl]

/-- The integral of `|Z * log Z|` is at most the sum of the second moments of the features plus
`2`. -/
private theorem integral_norm_mul_log_le (hU : ∀ k, Measurable (U k))
    (h2 : ∀ k, MemLp (U k) 2 P) :
    ∫ y : K → ℝ, ‖(∫ ω, exp (∑ k, (y k * U k ω - U k ω ^ 2 / 2)) ∂P) *
        log (∫ ω, exp (∑ k, (y k * U k ω - U k ω ^ 2 / 2)) ∂P)‖
          ∂(Measure.pi fun _ => gaussianReal 0 1) ≤ ∑ k, ∫ ω, U k ω ^ 2 ∂P + 2 := by
  have h3 {x : ℝ} (hx : 0 ≤ x) : ‖x * log x‖ ≤ x * log x + 2 := by
    rcases hx.eq_or_lt with rfl | h0
    · simp
    have h := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos h0) hx
    rw [mul_sub, mul_one, mul_inv_cancel₀ h0.ne'] at h
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h4 := (integrable_and_integral_mul_log_eq_separableFreeEntropy hU h2).1
  have h5 := abs_integral_mul_log_sub_le (P := P) (U' := fun _ _ => 0) hU
    (fun _ => measurable_const) h2 fun _ => MemLp.zero
  have h0 : 0 ≤ ∑ k, ∫ ω, U k ω ^ 2 ∂P :=
    Finset.sum_nonneg fun k _ => integral_nonneg fun _ => sq_nonneg _
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    Finset.sum_const_zero, exp_zero, integral_const, probReal_univ, smul_eq_mul, mul_one, log_one,
    add_zero, mul_self_sqrt h0] at h5
  refine (integral_mono h4.norm (h4.add (integrable_const 2)) fun y => h3
    (integral_nonneg fun _ => (exp_pos _).le)).trans ?_
  rw [Pi.add_def, integral_add h4 (integrable_const 2)]
  simpa using (le_abs_self _).trans h5

section Covariate

variable {T : Type*} [MeasurableSpace T] {τ : Measure T} [IsProbabilityMeasure τ]
  {V V' : K → T × Ω → ℝ}

/-- **The integrand `Z * log Z` is integrable for random features.** The features `V k (t, ω)` also
depend on a known variable `t` with the law `τ`, for example on the design. They are
square-integrable with respect to the joint law. -/
theorem integrable_mul_log_integral_exp_of_memLp_two (hV : ∀ k, Measurable (V k))
    (h2 : ∀ k, MemLp (V k) 2 (τ.prod P)) :
    Integrable (fun p : T × (K → ℝ) =>
        (∫ ω, exp (∑ k, (p.2 k * V k (p.1, ω) - V k (p.1, ω) ^ 2 / 2)) ∂P) *
          log (∫ ω, exp (∑ k, (p.2 k * V k (p.1, ω) - V k (p.1, ω) ^ 2 / 2)) ∂P))
      (τ.prod (Measure.pi fun _ => gaussianReal 0 1)) := by
  have hm : Measurable fun p : T × (K → ℝ) =>
      ∫ ω, exp (∑ k, (p.2 k * V k (p.1, ω) - V k (p.1, ω) ^ 2 / 2)) ∂P :=
    Measurable.integral_prod_right' (f := fun q : (T × (K → ℝ)) × Ω =>
      exp (∑ k, (q.1.2 k * V k (q.1.1, q.2) - V k (q.1.1, q.2) ^ 2 / 2))) (by fun_prop)
  have h3 (t : T) (k : K) : Measurable fun ω => V k (t, ω) :=
    (hV k).comp measurable_prodMk_left
  have h4 : ∀ᵐ t ∂τ, ∀ k, MemLp (fun ω => V k (t, ω)) 2 P :=
    ae_all_iff.2 fun k => (h2 k).integrable_sq.prod_right_ae.mono fun t ht =>
      (memLp_two_iff_integrable_sq (h3 t k).aestronglyMeasurable).2 ht
  refine (integrable_prod_iff (hm.mul hm.log).aestronglyMeasurable).2 ⟨h4.mono fun t ht =>
    (integrable_and_integral_mul_log_eq_separableFreeEntropy (h3 t) ht).1, ?_⟩
  refine ((integrable_finsetSum Finset.univ fun k _ =>
    (h2 k).integrable_sq.integral_prod_left).add (integrable_const 2)).mono'
      (hm.mul hm.log).aestronglyMeasurable.norm.integral_prod_right' (h4.mono fun t ht => ?_)
  rw [norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact integral_norm_mul_log_le (h3 t) ht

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
  have h3 {W : K → T × Ω → ℝ} (hW : ∀ k, Measurable (W k)) (t : T) (k : K) :
      Measurable fun ω => W k (t, ω) := (hW k).comp measurable_prodMk_left
  have h4 {W : K → T × Ω → ℝ} (hW : ∀ k, Measurable (W k)) (hW2 : ∀ k, MemLp (W k) 2 (τ.prod P)) :
      ∀ᵐ t ∂τ, ∀ k, MemLp (fun ω => W k (t, ω)) 2 P :=
    ae_all_iff.2 fun k => (hW2 k).integrable_sq.prod_right_ae.mono fun t ht =>
      (memLp_two_iff_integrable_sq (h3 hW t k).aestronglyMeasurable).2 ht
  have h5 {W : K → T × Ω → ℝ} (hW2 : ∀ k, MemLp (W k) 2 (τ.prod P)) :
      Integrable (fun t => ∑ k, ∫ ω, W k (t, ω) ^ 2 ∂P) τ ∧
        ∫ t, ∑ k, ∫ ω, W k (t, ω) ^ 2 ∂P ∂τ = ∑ k, ∫ p, W k p ^ 2 ∂τ.prod P := by
    refine ⟨integrable_finsetSum _ fun k _ => (hW2 k).integrable_sq.integral_prod_left, ?_⟩
    rw [integral_finsetSum _ fun k _ => (hW2 k).integrable_sq.integral_prod_left]
    exact Finset.sum_congr rfl fun k _ => (integral_prod _ (hW2 k).integrable_sq).symm
  have h6 {W : K → T × Ω → ℝ} (t : T) : 0 ≤ ∑ k, ∫ ω, W k (t, ω) ^ 2 ∂P :=
    Finset.sum_nonneg fun k _ => integral_nonneg fun _ => sq_nonneg _
  have h7 := h5 fun k => (h2 k).sub (h2' k)
  have h8 : Integrable (fun t => ∑ k, ∫ ω, V k (t, ω) ^ 2 ∂P + ∑ k, ∫ ω, V' k (t, ω) ^ 2 ∂P) τ :=
    (h5 h2).1.add (h5 h2').1
  simp only [Pi.sub_apply] at h7
  rw [← integral_sub (integrable_mul_log_integral_exp_of_memLp_two hV h2).integral_prod_left
    (integrable_mul_log_integral_exp_of_memLp_two hV' h2').integral_prod_left, ← norm_eq_abs]
  refine (norm_integral_le_of_norm_le (g := fun t =>
    √(∑ k, ∫ ω, V k (t, ω) ^ 2 ∂P + ∑ k, ∫ ω, V' k (t, ω) ^ 2 ∂P) *
      √(∑ k, ∫ ω, (V k (t, ω) - V' k (t, ω)) ^ 2 ∂P)) ?_ ?_).trans ?_
  · exact (memLp_two_sqrt_of_integrable h8
      (.of_forall fun t => add_nonneg (h6 t) (h6 t))).integrable_mul
        (memLp_two_sqrt_of_integrable h7.1
          (.of_forall fun t => h6 (W := fun k p => V k p - V' k p) t))
  · filter_upwards [h4 hV h2, h4 hV' h2'] with t ht ht'
    exact abs_integral_mul_log_sub_le (h3 hV t) (h3 hV' t) ht ht'
  · rw [← (h5 h2).2, ← (h5 h2').2, ← h7.2, ← integral_add (h5 h2).1 (h5 h2').1]
    exact integral_sqrt_mul_sqrt_le_of_integrable h8 h7.1
      (.of_forall fun t => add_nonneg (h6 t) (h6 t))
      (.of_forall fun t => h6 (W := fun k p => V k p - V' k p) t)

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
