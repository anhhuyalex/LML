/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableMMSE
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The scalar Gaussian channel compared with the best linear estimator

Let `y = √s x + z`, where `x` has a law `μ` with mean `m` and variance `v`, and `z` is an
independent standard Gaussian variable. The best linear estimator of `x` has the mean square error
`v / (1 + s v)`. So the optimal error is at most this number, for every prior with a finite second
moment. Integration in `s` gives a lower bound of the free entropy.

## Main results

* `ProbabilityTheory.scalarChannelMMSE_le_integral_sq_sub`: no function of the observation has a
  smaller mean square error than the posterior mean.
* `ProbabilityTheory.scalarChannelMMSE_le_variance_div`: the optimal error is at most
  `v / (1 + s v)`.
* `ProbabilityTheory.sq_integral_add_le_scalarChannelOverlap`: the overlap is at least
  `m² + s v² / (1 + s v)`.
* `ProbabilityTheory.lt_scalarChannelOverlap_of_lt`: near zero the map `x ↦ q(lam x)` is above the
  diagonal if `lam v² > 1`.
* `ProbabilityTheory.sub_log_div_two_le_scalarChannelFreeEntropy`: the free entropy is at least
  `(s (m² + v) - log (1 + s v)) / 2`.

## References

* D. Guo, S. Shamai, and S. Verdú, *Mutual information and minimum mean-square error in Gaussian
  channels*, IEEE Trans. Inform. Theory **51** (2005), 1261--1282, for the derivative of the free
  entropy. The comparison with the best linear estimator is a standard argument.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : ℝ}

/-- **The posterior mean is the best estimator in the scalar channel**: the mean square error of
every square-integrable function `h` of the observation is at least the optimal error. -/
theorem scalarChannelMMSE_le_integral_sq_sub (h2 : Integrable (fun x => x ^ 2) μ) (hs : 0 ≤ s)
    {h : ℝ → ℝ} (hh : Measurable h)
    (hh2 : MemLp (fun p : ℝ × ℝ => h (√s * p.1 + p.2)) 2 (μ.prod (gaussianReal 0 1))) :
    scalarChannelMMSE μ s ≤
      ∫ p : ℝ × ℝ, (p.1 - h (√s * p.1 + p.2)) ^ 2 ∂μ.prod (gaussianReal 0 1) := by
  have hT : MeasurePreserving (fun p : ℝ × (Unit → ℝ) => (p.1, p.2 ()))
      (μ.prod (Measure.pi fun _ : Unit => gaussianReal 0 1)) (μ.prod (gaussianReal 0 1)) :=
    (MeasurePreserving.id μ).prod (measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ())
  have e := integral_scalarChannel_map_eq (ν := μ) measurable_id hs
    (φ := fun x m => (x - m) ^ 2) (by fun_prop)
  rw [Measure.map_id] at e
  rw [scalarChannelMMSE_def, e, ← hT.integral_comp_of_aestronglyMeasurable
    (g := fun p : ℝ × ℝ => (p.1 - h (√s * p.1 + p.2)) ^ 2)
    (by fun_prop : Measurable _).aestronglyMeasurable]
  exact integral_sq_sub_separablePosterior_le (u := fun _ : Unit => id) (fun _ => measurable_id) _
    measurable_id ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 h2)
    (h := fun y => h (y ())) (hh.comp (measurable_pi_apply ())) (hh2.comp_measurePreserving hT)

/-- **The optimal error of the scalar channel is at most the error of the best linear estimator**,
`v / (1 + s v)`, where `v` is the variance of the prior. -/
theorem scalarChannelMMSE_le_variance_div (h2 : Integrable (fun x => x ^ 2) μ) (hs : 0 ≤ s) :
    scalarChannelMMSE μ s ≤ Var[fun x => x; μ] / (1 + s * Var[fun x => x; μ]) := by
  set v := Var[fun x => x; μ] with hv
  set m := ∫ x, x ∂μ with hm
  have hd : 0 < 1 + s * v := by positivity [variance_nonneg (fun x : ℝ => x) μ]
  set c := √s * v / (1 + s * v) with hc
  have hL : MemLp (fun x : ℝ => x) 2 μ := (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 h2
  have hX : MemLp (fun x : ℝ => (1 - c * √s) * (x - m)) 2 μ := (hL.sub (memLp_const m)).const_mul _
  have hZ : MemLp (fun z : ℝ => -c * z) 2 (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).const_mul _
  refine (scalarChannelMMSE_le_integral_sq_sub h2 hs (h := fun y => m + c * (y - √s * m))
    (by fun_prop) ?_).trans_eq ?_
  · exact (memLp_const m).add ((((hL.comp_fst _).const_mul √s).add
      ((memLp_id_gaussianReal 2).comp_snd μ)).sub (memLp_const _) |>.const_mul c)
  have h := integral_sq_add_prod hX hZ (by rw [integral_const_mul, integral_id_gaussianReal,
    mul_zero])
  have hvar : ∫ x, (x - m) ^ 2 ∂μ = v := (variance_eq_integral aemeasurable_id).symm
  simp only [mul_pow, integral_const_mul, hvar, integral_sq_gaussianReal_zero_one, mul_one] at h
  refine (integral_congr_ae (ae_of_all _ fun p => ?_)).trans (h.trans ?_)
  · ring
  · have hcs : c * √s = s * v / (1 + s * v) := by
      rw [hc, div_mul_eq_mul_div, mul_right_comm, mul_self_sqrt hs]
    have hc2 : c ^ 2 = s * v ^ 2 / (1 + s * v) ^ 2 := by rw [hc, div_pow, mul_pow, sq_sqrt hs]
    rw [hcs, neg_sq, hc2]
    field_simp
    ring

/-- **A lower bound of the overlap of the scalar channel**: with the mean `m` and the variance `v`
of the prior, the overlap is at least `m² + s v² / (1 + s v)`. -/
theorem sq_integral_add_le_scalarChannelOverlap (h2 : Integrable (fun x => x ^ 2) μ)
    (hs : 0 ≤ s) :
    (∫ x, x ∂μ) ^ 2 + s * Var[fun x => x; μ] ^ 2 / (1 + s * Var[fun x => x; μ]) ≤
      scalarChannelOverlap μ s := by
  have h := scalarChannelMMSE_le_variance_div h2 hs
  have hd : 0 < 1 + s * Var[fun x => x; μ] := by positivity [variance_nonneg (fun x : ℝ => x) μ]
  have hL : MemLp (fun x : ℝ => x) 2 μ := (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 h2
  have e : ∫ x, x ^ 2 ∂μ = Var[fun x => x; μ] + (∫ x, x ∂μ) ^ 2 := by
    rw [variance_eq_sub hL]
    simp
  rw [scalarChannelMMSE_eq h2 hs, e] at h
  have e' : s * Var[fun x => x; μ] ^ 2 / (1 + s * Var[fun x => x; μ]) =
      Var[fun x => x; μ] - Var[fun x => x; μ] / (1 + s * Var[fun x => x; μ]) := by
    field_simp
    ring
  linarith only [h, e']

/-- The overlap `q(lam x)` is larger than `x` for small `x > 0` if `lam v² > 1`, where `v` is the
variance of the prior: this holds if `1 + lam x v < lam v²`. -/
theorem lt_scalarChannelOverlap_of_lt (h2 : Integrable (fun x => x ^ 2) μ) {lam x : ℝ}
    (hlam : 0 ≤ lam) (hx : 0 < x)
    (h : 1 + lam * x * Var[fun x => x; μ] < lam * Var[fun x => x; μ] ^ 2) :
    x < scalarChannelOverlap μ (lam * x) := by
  have hs := mul_nonneg hlam hx.le
  have hd : 0 < 1 + lam * x * Var[fun x => x; μ] := by
    positivity [variance_nonneg (fun x : ℝ => x) μ]
  refine lt_of_lt_of_le ?_ ((le_add_of_nonneg_left (sq_nonneg _)).trans
    (sq_integral_add_le_scalarChannelOverlap h2 hs))
  rw [lt_div_iff₀ hd]
  linarith only [mul_lt_mul_of_pos_left h hx]

/-- **A lower bound of the free entropy of the scalar channel**: with the mean `m` and the variance
`v` of the prior, the free entropy is at least `(s (m² + v) - log (1 + s v)) / 2`. -/
theorem sub_log_div_two_le_scalarChannelFreeEntropy (h2 : Integrable (fun x => x ^ 2) μ)
    (hs : 0 ≤ s) :
    (s * ((∫ x, x ∂μ) ^ 2 + Var[fun x => x; μ]) - log (1 + s * Var[fun x => x; μ])) / 2 ≤
      scalarChannelFreeEntropy μ s := by
  set v := Var[fun x => x; μ] with hv
  have hv0 : 0 ≤ v := variance_nonneg _ _
  have hd {t : ℝ} (ht : 0 ≤ t) : 0 < 1 + t * v := by positivity
  have hder (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t => scalarChannelFreeEntropy μ t -
      (t * ((∫ x, x ∂μ) ^ 2 + v) - log (1 + t * v)) / 2)
      (scalarChannelOverlap μ t / 2 - ((∫ x, x ∂μ) ^ 2 + v - v / (1 + t * v)) / 2) t := by
    have h1 := (hasDerivAt_id' t).mul_const ((∫ x, x ∂μ) ^ 2 + v)
    have h3 := (((hasDerivAt_id' t).mul_const v).const_add 1).log (hd ht.le).ne'
    simp only [one_mul] at h1 h3
    exact (hasDerivAt_scalarChannelFreeEntropy h2 ht).sub ((h1.sub h3).div_const 2)
  have hcont : ContinuousOn (fun t => scalarChannelFreeEntropy μ t -
      (t * ((∫ x, x ∂μ) ^ 2 + v) - log (1 + t * v)) / 2) (Ici 0) :=
    (continuousOn_scalarChannelFreeEntropy h2).sub (((by fun_prop : Continuous fun t : ℝ =>
      t * ((∫ x, x ∂μ) ^ 2 + v)).continuousOn.sub ((by fun_prop : Continuous fun t : ℝ =>
        1 + t * v).continuousOn.log fun t ht => (hd ht).ne')).div_const 2)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont
    (fun t ht => (hder t (by simpa using ht)).hasDerivWithinAt) fun t ht => by
      have ht0 : 0 < t := by simpa using ht
      have h := sq_integral_add_le_scalarChannelOverlap h2 ht0.le
      have e : t * v ^ 2 / (1 + t * v) = v - v / (1 + t * v) := by
        have := (hd ht0.le).ne'
        field_simp
        ring
      rw [← hv, e] at h
      linarith only [h]
  have h := hmono self_mem_Ici hs hs
  simp only [zero_mul, add_zero, log_one, sub_self, zero_div, scalarChannelFreeEntropy_zero]
    at h
  linarith only [h]

end ProbabilityTheory
