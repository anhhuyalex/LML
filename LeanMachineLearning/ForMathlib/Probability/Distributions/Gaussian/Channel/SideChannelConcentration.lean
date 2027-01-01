/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.Probability.Moments.ConvexDerivative.ConvexDerivativeVariance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SideChannelLogPartition
import all LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SideChannelLogPartition
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.OverlapSideChannel

/-!
# Overlap concentration from a Gaussian side channel

A separable Gaussian channel with base observations `b_k w_k(ξ) + z_k` is perturbed by side
observations `√t v_j(ξ) + z'_j`, `j ∈ ι`. If the log-partition function has variance at most `V`
for `t` near `[s, 2 s]`, then the overlap `Q = ∑_j v_j(ξ) v_j(x)` of the side features
concentrates **on average over `t ∈ [s, 2 s]`**, with an explicit bound which is `o(N²)` when
`V = O(N)`, `N = card ι`.

The proof uses the derivatives of the log-partition function in `t` from
`SideChannelLogPartition.lean`: after adding `-B √t ∑_j |z'_j|` the function is convex in `t`, its
second derivative dominates the posterior variance of the side-channel observable `L`, and
`ProbabilityTheory.intervalIntegral_integral_sq_deriv_sub_le` controls the fluctuations of its
first derivative. `ProbabilityTheory.quenchedPosterior_sq_sideOverlap_sub_le` turns the
concentration of `L` into that of `Q`.

## Main results

* `ProbabilityTheory.intervalIntegral_integral_quenchedPosterior_sq_sideOverlap_sub_le`: all
  features may depend on a random variable, which is known to the observer.
* `ProbabilityTheory.intervalIntegral_quenchedPosterior_sq_sideOverlap_sub_le`: fixed features.

## References

* J. Barbier, *Overlap matrix concentration in optimal Bayesian inference*, Inf. Inference
  (2020), arXiv:1904.02808.
* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 9.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Topology

namespace ProbabilityTheory

variable {α K ι : Type*} [MeasurableSpace α] [Fintype K] [Fintype ι]
  {ν : Measure α} [IsProbabilityMeasure ν] {w : K → α → ℝ} {v : ι → α → ℝ} {b : K → ℝ} {B : ℝ}

local notation3 "ρ[" ν ", " b ", " w ", " v ", " t ", " p "]" =>
  Measure.tilted ν (sideEnergy b w v t p)

/-! ### Random features

The features `w k` and `v j` now depend on a further random variable `ω` of law `P₀`, the quenched
disorder; they are written `W k ω` and `U j ω`.
The estimates are averaged over `ω`, the signal and the noise. -/

section Disorder

variable {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
  {W : K → Ω → α → ℝ} {U : ι → Ω → α → ℝ}

private theorem measurable_sideEnergy_disorder (hW : ∀ k, Measurable (Function.uncurry (W k)))
    (hU : ∀ j, Measurable (Function.uncurry (U j))) :
    Measurable fun q : (ℝ × Ω × α × (K ⊕ ι → ℝ)) × α =>
      sideEnergy b (fun k => W k q.1.2.1) (fun j => U j q.1.2.1) q.1.1 q.1.2.2 q.2 := by
  have h := measurable_sideEnergy_joint (α := Ω × α) (b := b)
    (w := fun k => Function.uncurry (W k)) (v := fun j => Function.uncurry (U j))
    hW hU
  have hm : Measurable fun q : (ℝ × Ω × α × (K ⊕ ι → ℝ)) × α =>
      ((q.1.1, ((q.1.2.1, q.1.2.2.1), q.1.2.2.2)), (q.1.2.1, q.2)) := by fun_prop
  simpa only [Function.comp_def, sideEnergy, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Function.uncurry_apply_pair] using h.comp hm

omit [Fintype K] in
private theorem measurable_sideDrift_disorder (hU : ∀ j, Measurable (Function.uncurry (U j))) :
    Measurable fun q : (ℝ × Ω × α × (K ⊕ ι → ℝ)) × α => sideDrift
      (fun j => U j q.1.2.1) q.1.1 q.1.2.2 q.2 := by
  have h := measurable_sideDrift_joint (α := Ω × α) (K := K)
    (v := fun j => Function.uncurry (U j)) hU
  have hm : Measurable fun q : (ℝ × Ω × α × (K ⊕ ι → ℝ)) × α =>
      ((q.1.1, ((q.1.2.1, q.1.2.2.1), q.1.2.2.2)), (q.1.2.1, q.2)) := by fun_prop
  simpa only [Function.comp_def, sideDrift, Function.uncurry_apply_pair] using h.comp hm

omit [IsProbabilityMeasure ν] in
private theorem measurable_sideMean_disorder (hW : ∀ k, Measurable (Function.uncurry (W k)))
    (hU : ∀ j, Measurable (Function.uncurry (U j))) :
    Measurable fun q : ℝ × Ω × α × (K ⊕ ι → ℝ) =>
      sideMean ν b (fun k => W k q.2.1) (fun j => U j q.2.1) q.1 q.2.2 :=
  measurable_integral_tilted_dep (measurable_sideEnergy_disorder hW hU)
    (measurable_sideDrift_disorder hU)

omit [IsProbabilityMeasure ν] in
private theorem measurable_sideVar_disorder (hW : ∀ k, Measurable (Function.uncurry (W k)))
    (hU : ∀ j, Measurable (Function.uncurry (U j))) :
    Measurable fun q : ℝ × Ω × α × (K ⊕ ι → ℝ) =>
      sideVar ν b (fun k => W k q.2.1) (fun j => U j q.2.1) q.1 q.2.2 :=
  (measurable_integral_tilted_dep (measurable_sideEnergy_disorder hW hU)
    ((measurable_sideDrift_disorder hU).mul (measurable_sideDrift_disorder hU))).sub
    ((measurable_sideMean_disorder hW hU).mul (measurable_sideMean_disorder hW hU))

omit [IsProbabilityMeasure ν] in
private theorem measurable_convexLogZDeriv_disorder
    (hW : ∀ k, Measurable (Function.uncurry (W k)))
    (hU : ∀ j, Measurable (Function.uncurry (U j))) :
    Measurable fun q : ℝ × Ω × α × (K ⊕ ι → ℝ) =>
      convexLogZDeriv ν b (fun k => W k q.2.1) (fun j => U j q.2.1) B q.1 q.2.2 := by
  have hZ : Measurable fun q : ℝ × Ω × α × (K ⊕ ι → ℝ) => sideNoise q.2.2 :=
    Finset.measurable_sum _ fun j _ => continuous_abs.measurable.comp (by fun_prop)
  exact (measurable_sideMean_disorder hW hU).sub ((hZ.const_mul B).div
    (measurable_fst.sqrt.const_mul 2))

/-- A bound of the derivative of the convex function, uniform in `t ≥ s` and in the features. -/
private theorem abs_convexLogZDeriv_le (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (hB : 0 ≤ B) (hvb : ∀ j x, |v j x| ≤ B) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) (p : α × (K ⊕ ι → ℝ)) :
    |convexLogZDeriv ν b w v B t p| ≤ driftBound B s p + B / (2 * √s) * sideNoise p := by
  have h1 : |sideMean ν b w v t p| ≤ driftBound B s p :=
    (abs_integral_sideTilt_le hw hv t p (abs_sideDrift_le hB hvb t p)).trans
      (driftBound_le_of_le hB hs hst p)
  have hn : 0 ≤ sideNoise p := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2 : |B * sideNoise p / (2 * √t)| ≤ B / (2 * √s) * sideNoise p := by
    have hsr := Real.sqrt_pos.2 hs
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hB hn) (by positivity)), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg hB hn) (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hst) zero_le_two)
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private theorem memLp_convexLogZDeriv_bound (s : ℝ) :
    MemLp (fun q : Ω × α × (K ⊕ ι → ℝ) =>
      driftBound B s q.2 + B / (2 * √s) * sideNoise q.2) 2
      (P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))) :=
  ((memLp_driftBound (ν := ν) B s).add ((memLp_sideNoise (ν := ν)).const_mul _)).comp_snd P₀

private theorem memLp_convexLogZDeriv_disorder (hW : ∀ k, Measurable (Function.uncurry (W k)))
    (hU : ∀ j, Measurable (Function.uncurry (U j))) (hB : 0 ≤ B) (hUb : ∀ j ω x, |U j ω x| ≤ B)
    {t : ℝ} (ht : 0 < t) :
    MemLp
      (fun q : Ω × α × (K ⊕ ι → ℝ) => convexLogZDeriv ν b (fun k => W k q.1)
        (fun j => U j q.1) B t q.2) 2
      (P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))) := by
  refine (memLp_convexLogZDeriv_bound (B := B) t).of_le
    ((measurable_convexLogZDeriv_disorder hW hU).comp measurable_prodMk_left).aestronglyMeasurable
    (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (abs_convexLogZDeriv_le (fun k => (hW k).of_uncurry_left)
    (fun j => (hU j).of_uncurry_left) hB (fun j => hUb j q.1) ht le_rfl q.2).trans
    (le_abs_self _)

private theorem memLp_sideLogZ_disorder (hW : ∀ k, Measurable (Function.uncurry (W k)))
    (hU : ∀ j, Measurable (Function.uncurry (U j))) (hWb : ∀ k ω x, |W k ω x| ≤ B)
    (hUb : ∀ j ω x, |U j ω x| ≤ B)
    (t : ℝ) :
    MemLp (fun q : Ω × α × (K ⊕ ι → ℝ) =>
        Real.log (∫ x, Real.exp (sideEnergy b (fun k => W k q.1) (fun j => U j q.1) t q.2 x) ∂ν)) 2
      (P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))) := by
  have hm : Measurable fun q : (Ω × α × (K ⊕ ι → ℝ)) × α =>
      sideEnergy b (fun k => W k q.1.1) (fun j => U j q.1.1) t q.1.2 q.2 := by
    have h := (measurable_sideEnergy_disorder (b := b) hW hU).comp
      (((measurable_const (a := t)).prodMk measurable_fst).prodMk measurable_snd)
    exact h
  set A := (∑ k, |b k|) + √t
  have hD : MemLp (fun q : Ω × α × (K ⊕ ι → ℝ) =>
      ∑ k, ((A * B + |q.2.2 k|) * (A * B) + (A * B) ^ 2 / 2)) 2
      (P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))) := by
    refine MemLp.comp_snd (f := fun p : α × (K ⊕ ι → ℝ) =>
      ∑ k, ((A * B + |p.2 k|) * (A * B) + (A * B) ^ 2 / 2)) (memLp_finsetSum _ fun k _ => ?_) P₀
    exact (((memLp_const (A * B)).add (memLp_noise (ν := ν) k)).mul_const (A * B)).add
      (memLp_const _)
  refine hD.of_le (hm.exp.stronglyMeasurable.integral_prod_right'.measurable.log
    ).aestronglyMeasurable (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (abs_log_integral_exp_le_of_ae_abs_le (hm.comp measurable_prodMk_left).aemeasurable
    (ae_of_all _ fun x => abs_sideEnergy_le (fun k => hWb k q.1)
      (fun j => hUb j q.1) le_rfl q.2 x)).trans
    (le_abs_self _)

/-- The log-partition function of a channel with random bounded features and a side channel is
square integrable over the features, the signal and the noise. -/
theorem memLp_separableLogZ_sumElim_sqrt (hW : ∀ k, Measurable (Function.uncurry (W k)))
    (hU : ∀ j, Measurable (Function.uncurry (U j))) (hWb : ∀ k ω x, |W k ω x| ≤ B)
    (hUb : ∀ j ω x, |U j ω x| ≤ B)
    (t : ℝ) :
    MemLp (fun q : Ω × α × (K ⊕ ι → ℝ) =>
        separableLogZ ν (Sum.elim b fun _ => √t)
          (Sum.elim (fun k => W k q.1) (fun j => U j q.1)) q.2.1 q.2.2) 2
      (P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))) := by
  simpa only [separableLogZ_eq] using memLp_sideLogZ_disorder (b := b) hW hU hWb hUb t

private theorem memLp_convexLogZ_disorder (hW : ∀ k, Measurable (Function.uncurry (W k)))
    (hU : ∀ j, Measurable (Function.uncurry (U j))) (hWb : ∀ k ω x, |W k ω x| ≤ B)
    (hUb : ∀ j ω x, |U j ω x| ≤ B)
    (t : ℝ) :
    MemLp
      (fun q : Ω × α × (K ⊕ ι → ℝ) => convexLogZ ν b (fun k => W k q.1)
        (fun j => U j q.1) B t q.2) 2
      (P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))) :=
  (memLp_sideLogZ_disorder hW hU hWb hUb t).sub
    (((memLp_sideNoise (ν := ν)).const_mul (B * √t)).comp_snd P₀)

private theorem intervalIntegrable_integral_sideVar
    (hW : ∀ k, Measurable (Function.uncurry (W k))) (hU : ∀ j, Measurable (Function.uncurry (U j)))
    (hB : 0 ≤ B) (hUb : ∀ j ω x, |U j ω x| ≤ B) {s : ℝ} (hs : 0 < s) :
    IntervalIntegrable (fun t => ∫ q : Ω × α × (K ⊕ ι → ℝ),
      sideVar ν b (fun k => W k q.1) (fun j => U j q.1) t q.2
      ∂(P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)))) volume s (2 * s) := by
  refine intervalIntegrable_of_measurable_of_abs_le
    (measurable_sideVar_disorder hW hU).stronglyMeasurable.integral_prod_right'.measurable
    (by linarith : s ≤ 2 * s) (M := ∫ q : Ω × α × (K ⊕ ι → ℝ), driftBound B s q.2 ^ 2
      ∂(P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)))) fun t ht => ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((memLp_driftBound (ν := ν) B s).comp_snd P₀).integrable_sq
    (ae_of_all _ fun q => ?_)
  have h := sideVar_nonneg_and_le (ν := ν) (b := b) (fun k => (hW k).of_uncurry_left (x := q.1))
    (fun j => (hU j).of_uncurry_left) hB (fun j => hUb j q.1) t q.2
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  have h0 : 0 ≤ driftBound B t q.2 := Finset.sum_nonneg fun j _ => by positivity
  exact h.2.trans (pow_le_pow_left₀ h0 (driftBound_le_of_le hB hs ht.1.le q.2) 2)

private theorem intervalIntegrable_variance_convexLogZDeriv
    (hW : ∀ k, Measurable (Function.uncurry (W k))) (hU : ∀ j, Measurable (Function.uncurry (U j)))
    (hB : 0 ≤ B) (hUb : ∀ j ω x, |U j ω x| ≤ B) {s : ℝ} (hs : 0 < s) :
    IntervalIntegrable (fun t => Var[fun q : Ω × α × (K ⊕ ι → ℝ) =>
        convexLogZDeriv ν b (fun k => W k q.1) (fun j => U j q.1) B t q.2;
      P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))]) volume s (2 * s) := by
  set P := P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)) with hP
  have hg := measurable_convexLogZDeriv_disorder (ν := ν) (b := b) (B := B) hW hU
  have hG := hg.stronglyMeasurable.integral_prod_right' (ν := P) |>.measurable
  have hm : Measurable fun t => ∫ q : Ω × α × (K ⊕ ι → ℝ),
      (convexLogZDeriv ν b (fun k => W k q.1) (fun j => U j q.1) B t q.2 -
        ∫ q' : Ω × α × (K ⊕ ι → ℝ), convexLogZDeriv ν b (fun k => W k q'.1)
          (fun j => U j q'.1) B t q'.2 ∂P) ^ 2
          ∂P :=
    ((hg.sub (hG.comp measurable_fst)).pow_const
      2).stronglyMeasurable.integral_prod_right'.measurable
  have hvar (t : ℝ) := variance_eq_integral (μ := P)
    (hg.comp (measurable_prodMk_left (x := t))).aemeasurable
  simp only [Function.comp_def] at hvar
  refine intervalIntegrable_of_measurable_of_abs_le (by rwa [funext hvar])
    (by linarith : s ≤ 2 * s) (M := ∫ q : Ω × α × (K ⊕ ι → ℝ),
      (driftBound B s q.2 + B / (2 * √s) * sideNoise q.2) ^ 2 ∂P) fun t ht => ?_
  have hgt := memLp_convexLogZDeriv_disorder (P₀ := P₀) (ν := ν) (b := b) hW hU hB hUb
    (hs.trans ht.1)
  rw [abs_of_nonneg (variance_nonneg _ _)]
  refine (variance_le_expectation_sq hgt.aestronglyMeasurable).trans
    (integral_mono hgt.integrable_sq (memLp_convexLogZDeriv_bound s).integrable_sq fun q => ?_)
  exact sq_le_sq.2 ((abs_convexLogZDeriv_le (fun k => (hW k).of_uncurry_left)
    (fun j => (hU j).of_uncurry_left) hB (fun j => hUb j q.1) hs ht.1.le
    q.2).trans (le_abs_self _))

private theorem variance_convexLogZ_le (hW : ∀ k, Measurable (Function.uncurry (W k)))
    (hU : ∀ j, Measurable (Function.uncurry (U j))) (hWb : ∀ k ω x, |W k ω x| ≤ B)
    (hUb : ∀ j ω x, |U j ω x| ≤ B)
    {t T V : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hV : Var[fun q : Ω × α × (K ⊕ ι → ℝ) =>
        Real.log (∫ x, Real.exp (sideEnergy b (fun k => W k q.1) (fun j => U j q.1) t q.2 x) ∂ν);
      P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))] ≤ V) :
    Var[fun q : Ω × α × (K ⊕ ι → ℝ) => convexLogZ ν b (fun k => W k q.1) (fun j => U j q.1) B t q.2;
        P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))] ≤
      2 * V + 2 * (B ^ 2 * T * Fintype.card ι) := by
  refine (variance_fun_sub_le_two_mul (memLp_sideLogZ_disorder (ν := ν) (b := b) hW hU hWb hUb t)
    (((memLp_sideNoise (ν := ν)).const_mul (B * √t)).comp_snd P₀)).trans ?_
  rw [variance_const_mul, mul_pow, Real.sq_sqrt ht, (measurePreserving_snd (μ := P₀)
    ).variance_fun_comp (memLp_sideNoise (ν := ν)).aestronglyMeasurable.aemeasurable]
  have h := variance_sideNoise_le (α := α) (K := K) (ι := ι) (ν := ν)
  have hT : 0 ≤ T := ht.trans htT
  gcongr

end Disorder

/-- The derivative of the mean of `convexLogZ` is `O(card ι)`. -/
private theorem abs_integral_convexLogZDeriv_le (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (hB : 0 ≤ B) (hvb : ∀ j x, |v j x| ≤ B) {r t : ℝ} (hr : 0 < r)
    (hrt : r ≤ t) :
    |∫ p, convexLogZDeriv ν b w v B t p
        ∂(ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))| ≤
      Fintype.card ι * (3 * B ^ 2 / 2 + B / √r) := by
  set P := ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1) with hP
  have hsr := Real.sqrt_pos.2 hr
  have hst : √r ≤ √t := Real.sqrt_le_sqrt hrt
  have hZ0 (p : α × (K ⊕ ι → ℝ)) : 0 ≤ sideNoise p :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hZi : Integrable (sideNoise (α := α) (K := K) (ι := ι)) P :=
    (memLp_sideNoise (ν := ν)).integrable one_le_two
  have hpt (p : α × (K ⊕ ι → ℝ)) : ‖convexLogZDeriv ν b w v B t p‖ ≤
      Fintype.card ι * (3 * B ^ 2 / 2) + B / √r * sideNoise p := by
    have h1 := abs_integral_sideTilt_le (ν := ν) (b := b) (w := w) hw hv t p
      (abs_sideDrift_le hB hvb t p)
    have h2 : driftBound B t p =
        Fintype.card ι * (3 * B ^ 2 / 2) + B / (2 * √t) * sideNoise p := by
      rw [driftBound, sideNoise, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
    have h3 : |B * sideNoise p / (2 * √t)| = B / (2 * √t) * sideNoise p := by
      rw [abs_of_nonneg (div_nonneg (mul_nonneg hB (hZ0 p)) (by positivity)), div_mul_eq_mul_div]
    have h4 : B / (2 * √t) * sideNoise p + B / (2 * √t) * sideNoise p ≤
        B / √r * sideNoise p := by
      have e : B / (2 * √t) * sideNoise p + B / (2 * √t) * sideNoise p =
          B / √t * sideNoise p := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hB hsr hst) (hZ0 p)
    rw [Real.norm_eq_abs, convexLogZDeriv]
    refine (abs_sub _ _).trans ?_
    rw [h3]
    change |sideMean ν b w v t p| ≤ _ at h1
    rw [h2] at h1
    linarith only [h1, h4]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_const _).add (hZi.const_mul _))
    (ae_of_all _ hpt)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (hZi.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, mul_add]
  refine add_le_add le_rfl ?_
  rw [mul_comm (Fintype.card ι : ℝ)]
  exact mul_le_mul_of_nonneg_left integral_sideNoise_le (div_nonneg hB hsr.le)

/-- The variance of the posterior mean of the drift is that of the derivative of the convex
function, up to the variance of the side noise. -/
private theorem variance_sideMean_le (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (hB : 0 ≤ B) (hvb : ∀ j x, |v j x| ≤ B) {t : ℝ} (ht : 0 < t) :
    Var[sideMean ν b w v t; ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)] ≤
      2 * Var[convexLogZDeriv ν b w v B t;
          ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)] +
        B ^ 2 * Fintype.card ι / (2 * t) := by
  have hg := memLp_convexLogZDeriv (ν := ν) (b := b) hw hv hB hvb t
  have hZ := (memLp_sideNoise (α := α) (K := K) (ι := ι) (ν := ν)).const_mul (-(B / (2 * √t)))
  have e : sideMean ν b w v t = fun p => convexLogZDeriv ν b w v B t p -
      -(B / (2 * √t)) * sideNoise p := by
    funext p
    rw [convexLogZDeriv]
    ring
  rw [e]
  refine (variance_fun_sub_le_two_mul hg hZ).trans (add_le_add le_rfl ?_)
  rw [variance_const_mul, neg_sq, div_pow, mul_pow, Real.sq_sqrt ht.le]
  have h := variance_sideNoise_le (α := α) (K := K) (ι := ι) (ν := ν)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity))
    zero_le_two).trans (le_of_eq ?_)
  field_simp

/-- The variance of the side-channel observable under the posterior, averaged over the signal and
the noise, splits into the thermal part and the fluctuations of the posterior mean. -/
private theorem quenchedPosterior_sq_sideDerivative_sub_le (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (hB : 0 ≤ B) (hvb : ∀ j x, |v j x| ≤ B) {t : ℝ} (ht : 0 < t) :
    quenchedPosterior ν (Sum.elim b fun _ => √t) (Sum.elim w v) (fun p x =>
        (sideDerivative (Finset.univ.map .inr) (Sum.elim b fun _ => √t) (Sum.elim w v) p.1 p.2 x -
          quenchedPosterior ν (Sum.elim b fun _ => √t) (Sum.elim w v) fun p x => sideDerivative
            (Finset.univ.map .inr) (Sum.elim b fun _ => √t) (Sum.elim w v) p.1 p.2 x) ^ 2) ≤
      (∫ p, sideVar ν b w v t p ∂(ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))) +
        2 * Var[convexLogZDeriv ν b w v B t;
          ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)] +
        B ^ 2 * Fintype.card ι / (2 * t) := by
  set P := ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)
  set a : K ⊕ ι → ℝ := Sum.elim b fun _ => √t with ha
  set L := fun (p : α × (K ⊕ ι → ℝ)) x =>
    sideDerivative (Finset.univ.map .inr) a (Sum.elim w v) p.1 p.2 x with hLdef
  have hL (p : α × (K ⊕ ι → ℝ)) (x : α) : L p x = -sideDrift v t p x :=
    sideDerivative_eq_neg_sideDrift p x
  have hmL : MemLp (sideMean ν b w v t) 2 P := memLp_sideMean hw hv hB hvb t
  have hc : quenchedPosterior ν a (Sum.elim w v) L = -∫ p, sideMean ν b w v t p ∂P := by
    rw [quenchedPosterior_def, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [hL, ha, separablePosterior_eq, sideMean, integral_neg]
  set c := ∫ p, sideMean ν b w v t p ∂P with hcdef
  have hinner (p : α × (K ⊕ ι → ℝ)) :
      ∫ x, (L p x - quenchedPosterior ν a (Sum.elim w v) L) ^ 2
          ∂separablePosterior ν a (Sum.elim w v) p.1 p.2 =
        sideVar ν b w v t p + (sideMean ν b w v t p - c) ^ 2 := by
    have := isProbabilityMeasure_sideTilt (ν := ν) (b := b) (w := w) hw hv t p
    have hb (x : α) : ‖sideDrift v t p x‖ ≤ driftBound B t p := by
      rw [Real.norm_eq_abs]; exact abs_sideDrift_le hB hvb t p x
    have h1 : Integrable (sideDrift v t p) ρ[ν, b, w, v, t, p] :=
      .of_bound (measurable_sideDrift hv t p).aestronglyMeasurable _ (.of_forall hb)
    have h2 : Integrable (fun x => sideDrift v t p x * sideDrift v t p x) ρ[ν, b, w, v, t, p] :=
      h1.mul_bdd (measurable_sideDrift hv t p).aestronglyMeasurable (.of_forall hb)
    have e : (fun x => (L p x - quenchedPosterior ν a (Sum.elim w v) L) ^ 2) = fun x =>
        sideDrift v t p x * sideDrift v t p x - 2 * c * sideDrift v t p x + c ^ 2 := by
      funext x
      rw [hL, hc]
      ring
    have e2 : separablePosterior ν a (Sum.elim w v) p.1 p.2 = ρ[ν, b, w, v, t, p] :=
      separablePosterior_eq t p
    have i1 : Integrable (fun x => sideDrift v t p x * sideDrift v t p x -
        2 * c * sideDrift v t p x) ρ[ν, b, w, v, t, p] := h2.sub (h1.const_mul _)
    rw [e, e2, integral_add i1 (integrable_const _), integral_sub h2 (h1.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul, sideVar, sideMean]
    ring
  have hT : Integrable (sideVar ν b w v t) P := by
    refine (memLp_driftBound (ν := ν) B t).integrable_sq.mono'
      ((measurable_sideVar_joint hw hv).comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    have h := sideVar_nonneg_and_le (ν := ν) (b := b) (w := w) hw hv hB hvb t p
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have hsq : Integrable (fun p => (sideMean ν b w v t p - c) ^ 2) P :=
    (hmL.sub (memLp_const c)).integrable_sq
  rw [quenchedPosterior_def, integral_congr_ae (ae_of_all _ hinner), integral_add hT hsq,
    add_assoc]
  refine add_le_add le_rfl ?_
  rw [← variance_eq_integral hmL.aestronglyMeasurable.aemeasurable]
  exact variance_sideMean_le hw hv hB hvb ht

/-- At each signal-to-noise ratio `t ≥ s`, the fluctuations of the overlap are bounded by the
thermal fluctuations and those of the derivative of the convex function. -/
private theorem quenchedPosterior_sq_sideOverlap_le [StandardBorelSpace α] [Nonempty α]
    (hw : ∀ k, Measurable (w k)) (hv : ∀ j, Measurable (v j)) (hB : 0 ≤ B)
    (hwb : ∀ k x, |w k x| ≤ B) (hvb : ∀ j x, |v j x| ≤ B) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    quenchedPosterior ν (Sum.elim b fun _ => √t) (Sum.elim w v)
        (fun p x => ((∑ j, v j p.1 * v j x) - quenchedPosterior ν (Sum.elim b fun _ => √t)
          (Sum.elim w v) fun p x => ∑ j, v j p.1 * v j x) ^ 2) ≤
      4 * ((∫ p, sideVar ν b w v t p ∂(ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))) +
        2 * Var[convexLogZDeriv ν b w v B t;
          ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)] +
        B ^ 2 * Fintype.card ι / (2 * s)) := by
  have ht0 : 0 < t := hs.trans_le hst
  have hu : ∀ k, Measurable (Sum.elim w v k) := by
    rintro (k | j)
    exacts [hw k, hv j]
  have hub : ∀ (k : K ⊕ ι) x, |Sum.elim w v k x| ≤ B := by
    rintro (k | j) x
    exacts [hwb k x, hvb j x]
  have hJ : ∀ k ∈ Finset.univ.map (.inr : ι ↪ K ⊕ ι), Sum.elim b (fun _ => √t) k ≠ (0 : ℝ) := by
    intro k hk
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hk
    exact (Real.sqrt_pos.2 ht0).ne'
  have h := quenchedPosterior_sq_sideOverlap_sub_le (ν := ν) hu hB hub _ hJ
  simp only [sideOverlap_def, Finset.sum_map, Function.Embedding.inr_apply, Sum.elim_inr] at h
  refine h.trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (quenchedPosterior_sq_sideDerivative_sub_le hw hv hB hvb ht0).trans
    (add_le_add le_rfl ?_)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left hst zero_le_two)

section Disorder

variable {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
  {W : K → Ω → α → ℝ} {U : ι → Ω → α → ℝ}

/-- `quenchedPosterior_sq_sideOverlap_le` averaged over random features. -/
private theorem integral_quenchedPosterior_sq_sideOverlap_le [StandardBorelSpace α] [Nonempty α]
    (hW : ∀ k, Measurable (Function.uncurry (W k))) (hU : ∀ j, Measurable (Function.uncurry (U j)))
    (hB : 0 ≤ B) (hWb : ∀ k ω x, |W k ω x| ≤ B) (hUb : ∀ j ω x, |U j ω x| ≤ B)
    {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) :
    ∫ ω, quenchedPosterior ν (Sum.elim b fun _ => √t) (Sum.elim (fun k => W k ω) (fun j => U j ω))
        (fun p x => ((∑ j, U j ω p.1 * U j ω x) - quenchedPosterior ν (Sum.elim b fun _ => √t)
          (Sum.elim (fun k => W k ω)
            (fun j => U j ω)) fun p x => ∑ j, U j ω p.1 * U j ω x) ^ 2) ∂P₀ ≤
      4 * ((∫ q : Ω × α × (K ⊕ ι → ℝ), sideVar ν b (fun k => W k q.1) (fun j => U j q.1) t q.2
          ∂(P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)))) +
        2 * Var[fun q : Ω × α × (K ⊕ ι → ℝ) => convexLogZDeriv ν b (fun k => W k q.1)
          (fun j => U j q.1) B t q.2;
          P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))] +
        B ^ 2 * Fintype.card ι / (2 * s)) := by
  set P := ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1) with hP
  have ht : 0 < t := hs.trans_le hst
  have hw (ω : Ω) (k : K) : Measurable (W k ω) := (hW k).of_uncurry_left
  have hu (ω : Ω) (j : ι) : Measurable (U j ω) := (hU j).of_uncurry_left
  have hg := memLp_convexLogZDeriv_disorder (P₀ := P₀) (ν := ν) (b := b) hW hU hB hUb ht
  have hT : Integrable
    (fun q : Ω × α × (K ⊕ ι → ℝ) => sideVar ν b (fun k => W k q.1) (fun j => U j q.1) t q.2)
      (P₀.prod P) := by
    refine ((memLp_driftBound (ν := ν) B t).comp_snd P₀).integrable_sq.mono'
      ((measurable_sideVar_disorder hW hU).comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    have h := sideVar_nonneg_and_le (ν := ν) (b := b) (hw q.1) (hu q.1) hB
      (fun j => hUb j q.1) t q.2
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  obtain ⟨hsec, hmean⟩ := ae_memLp_two_and_memLp_two_integral_prod_right hg
  have hVi : Integrable (fun ω => Var[fun p =>
      convexLogZDeriv ν b (fun k => W k ω) (fun j => U j ω) B t p; P]) P₀ :=
    (hg.integrable_sq.integral_prod_left.sub hmean.integrable_sq).congr
      (hsec.mono fun ω hω => (variance_eq_sub hω).symm)
  have hVle : ∫ ω, Var[fun p => convexLogZDeriv ν b (fun k => W k ω)
    (fun j => U j ω) B t p; P] ∂P₀ ≤
      Var[fun q : Ω × α × (K ⊕ ι → ℝ) => convexLogZDeriv ν b (fun k => W k q.1)
        (fun j => U j q.1) B t q.2;
        P₀.prod P] := by
    rw [variance_prod_eq hg]
    exact le_add_of_nonneg_right (variance_nonneg _ _)
  have hTV : Integrable (fun ω => (∫ p, sideVar ν b (fun k => W k ω) (fun j => U j ω) t p ∂P) +
      2 * Var[fun p => convexLogZDeriv ν b (fun k => W k ω) (fun j => U j ω) B t p; P]) P₀ :=
    hT.integral_prod_left.add (hVi.const_mul 2)
  refine
    (integral_mono_of_nonneg
    (g := fun ω => 4 * ((∫ p, sideVar ν b (fun k => W k ω) (fun j => U j ω) t p
      ∂P) + 2 * Var[fun p => convexLogZDeriv ν b (fun k => W k ω) (fun j => U j ω) B t p; P] +
      B ^ 2 * Fintype.card ι / (2 * s))) (ae_of_all _ fun ω => ?_)
    ((hTV.add (integrable_const _)).const_mul 4) (ae_of_all _ fun ω => ?_)).trans ?_
  · dsimp only [Pi.zero_apply]
    rw [quenchedPosterior_def]
    exact integral_nonneg fun p => integral_nonneg fun x => sq_nonneg _
  · exact quenchedPosterior_sq_sideOverlap_le (hw ω) (hu ω) hB (fun k => hWb k ω)
      (fun j => hUb j ω) hs hst
  · rw [integral_const_mul, integral_add hTV (integrable_const _), integral_const, probReal_univ,
      one_smul, integral_add hT.integral_prod_left (hVi.const_mul 2), integral_const_mul,
      ← integral_prod _ hT]
    gcongr

/-- The mean of the derivative of the convex function is nondecreasing for `t > 0`, with increments
of order `card ι`. -/
private theorem integral_convexLogZDeriv_sub_mem_Icc
    (hW : ∀ k, Measurable (Function.uncurry (W k))) (hU : ∀ j, Measurable (Function.uncurry (U j)))
    (hB : 0 ≤ B) (hWb : ∀ k ω x, |W k ω x| ≤ B) (hUb : ∀ j ω x, |U j ω x| ≤ B)
    {r x y : ℝ} (hr : 0 < r)
    (hrx : r ≤ x) (hxy : x ≤ y) :
    (∫ q : Ω × α × (K ⊕ ι → ℝ), convexLogZDeriv ν b (fun k => W k q.1) (fun j => U j q.1) B y q.2
        ∂(P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)))) -
      ∫ q : Ω × α × (K ⊕ ι → ℝ), convexLogZDeriv ν b (fun k => W k q.1) (fun j => U j q.1) B x q.2
        ∂(P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))) ∈
      Icc 0 (Fintype.card ι * (3 * B ^ 2 + 2 * B / √r)) := by
  have hw (ω : Ω) (k : K) : Measurable (W k ω) := (hW k).of_uncurry_left
  have hu (ω : Ω) (j : ι) : Measurable (U j ω) := (hU j).of_uncurry_left
  have hx := hr.trans_le hrx
  have hi {t : ℝ} (ht : 0 < t) := (memLp_convexLogZDeriv_disorder (P₀ := P₀) (ν := ν) (b := b)
    hW hU hB hUb ht).integrable one_le_two
  refine ⟨sub_nonneg.2 (integral_mono (hi hx) (hi (hx.trans_le hxy)) fun q => ?_), ?_⟩
  · have hder (t : ℝ) (ht : 0 < t) := hasDerivAt_convexLogZ (ν := ν) (b := b) (hw q.1) (hu q.1) hB
      (fun k => hWb k q.1) (fun j => hUb j q.1) ht q.2
    have h :=
      (convexOn_convexLogZ (ν := ν) (b := b) (hw q.1) (hu q.1) hB (fun k => hWb k q.1)
        (fun j => hUb j q.1)
      q.2).monotoneOn_deriv (fun t ht => (hder t ht).differentiableAt) (mem_Ioi.2 hx)
      (mem_Ioi.2 (hx.trans_le hxy)) hxy
    rwa [(hder x hx).deriv, (hder y (hx.trans_le hxy)).deriv] at h
  · have hbd {t : ℝ} (ht : r ≤ t) : |∫ q : Ω × α × (K ⊕ ι → ℝ),
        convexLogZDeriv ν b (fun k => W k q.1) (fun j => U j q.1) B t q.2
          ∂(P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)))| ≤
        Fintype.card ι * (3 * B ^ 2 / 2 + B / √r) := by
      rw [← Real.norm_eq_abs, integral_prod _ (hi (hr.trans_le ht))]
      exact (norm_integral_le_of_ae_norm_le (ae_of_all _ fun ω =>
        abs_integral_convexLogZDeriv_le (hw ω) (hu ω) hB (fun j => hUb j ω) hr ht))
    have h1 := (abs_le.1 (hbd hrx)).1
    have h2 := (abs_le.1 (hbd (hrx.trans hxy))).2
    have e : Fintype.card ι * (3 * B ^ 2 + 2 * B / √r) = Fintype.card ι *
        (3 * B ^ 2 / 2 + B / √r) + Fintype.card ι * (3 * B ^ 2 / 2 + B / √r) := by ring
    linarith only [h1, h2, e]

/-- **Thermal fluctuations.** The posterior variance of the drift, averaged over `[s, 2 s]`, the
features, the signal and the noise, is at most the increment of the derivative of the mean. -/
private theorem intervalIntegral_integral_sideVar_le
    (hW : ∀ k, Measurable (Function.uncurry (W k))) (hU : ∀ j, Measurable (Function.uncurry (U j)))
    (hB : 0 ≤ B) (hWb : ∀ k ω x, |W k ω x| ≤ B) (hUb : ∀ j ω x, |U j ω x| ≤ B)
    {s : ℝ} (hs : 0 < s) :
    ∫ t in s..2 * s,
      (∫ q : Ω × α × (K ⊕ ι → ℝ), sideVar ν b (fun k => W k q.1) (fun j => U j q.1) t q.2
        ∂(P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)))) ≤
      (∫ q : Ω × α × (K ⊕ ι → ℝ), convexLogZDeriv ν b (fun k => W k q.1) (fun j => U j q.1) B
      (2 * s) q.2
        ∂(P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)))) -
      ∫ q : Ω × α × (K ⊕ ι → ℝ), convexLogZDeriv ν b (fun k => W k q.1) (fun j => U j q.1) B s q.2
        ∂(P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))) := by
  have hw (ω : Ω) (k : K) : Measurable (W k ω) := (hW k).of_uncurry_left
  have hu (ω : Ω) (j : ι) : Measurable (U j ω) := (hU j).of_uncurry_left
  have hi {t : ℝ} (ht : 0 < t) := (memLp_convexLogZDeriv_disorder (P₀ := P₀) (ν := ν) (b := b)
    hW hU hB hUb ht).integrable one_le_two
  refine intervalIntegral_integral_le_integral_sub
    (g' := fun t (q : Ω × α × (K ⊕ ι → ℝ)) => convexLogZDeriv ν b (fun k => W k q.1)
      (fun j => U j q.1) B t q.2)
    (T := fun t q => sideVar ν b (fun k => W k q.1) (fun j => U j q.1) t q.2)
    (D := fun q => driftBound B s q.2 ^ 2) (by linarith) (measurable_sideVar_disorder hW hU)
    (fun t _ q => (sideVar_nonneg_and_le (hw q.1) (hu q.1) hB (fun j => hUb j q.1) t q.2).1)
    (fun t ht q => ?_)
    ((memLp_driftBound (ν := ν) B s).comp_snd P₀).integrable_sq (hi hs) (hi (by linarith))
    fun q t ht => exists_hasDerivAt_convexLogZDeriv (hw q.1) (hu q.1) hB (fun k => hWb k q.1)
      (fun j => hUb j q.1)
      (hs.trans_le ht.1) q.2
  have h0 : 0 ≤ driftBound B t q.2 := Finset.sum_nonneg fun j _ => by positivity
  exact (sideVar_nonneg_and_le (hw q.1) (hu q.1) hB (fun j => hUb j q.1) t q.2).2.trans
    (pow_le_pow_left₀ h0 (driftBound_le_of_le hB hs ht.1 q.2) 2)

/-- Assembly of the thermal and disorder estimates. -/
private theorem intervalIntegral_le_of_split [StandardBorelSpace α] [Nonempty α]
    (hW : ∀ k, Measurable (Function.uncurry (W k))) (hU : ∀ j, Measurable (Function.uncurry (U j)))
    (hB : 0 ≤ B) (hWb : ∀ k ω x, |W k ω x| ≤ B) (hUb : ∀ j ω x, |U j ω x| ≤ B)
    {s δ M X Vg : ℝ}
    (hs : 0 < s) (hδ : 0 < δ) (hM0 : 0 ≤ M) (hMX : M ≤ X)
    (hT : ∫ t in s..2 * s,
    (∫ q : Ω × α × (K ⊕ ι → ℝ), sideVar ν b (fun k => W k q.1) (fun j => U j q.1) t q.2
        ∂(P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)))) ≤ M)
    (hD : ∫ t in s..2 * s, Var[fun q : Ω × α × (K ⊕ ι → ℝ) =>
        convexLogZDeriv ν b (fun k => W k q.1) (fun j => U j q.1) B t q.2;
        P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))] ≤
      4 * δ * M ^ 2 + 18 * Vg * s / δ ^ 2) :
    ∫ t in s..2 * s, ∫ ω, quenchedPosterior ν (Sum.elim b fun _ => √t)
        (Sum.elim (fun k => W k ω) (fun j => U j ω)) (fun p x => ((∑ j, U j ω p.1 * U j ω x) -
          quenchedPosterior ν (Sum.elim b fun _ => √t) (Sum.elim (fun k => W k ω) (fun j => U j ω))
            fun p x => ∑ j, U j ω p.1 * U j ω x) ^ 2) ∂P₀ ≤
      4 * (X + 8 * δ * X ^ 2 + 36 * Vg * s / δ ^ 2 + B ^ 2 * Fintype.card ι / 2) := by
  set c := B ^ 2 * Fintype.card ι / (2 * s) with hc
  have h12 : s ≤ 2 * s := by linarith
  have hTi := intervalIntegrable_integral_sideVar (P₀ := P₀) (ν := ν) (b := b) hW hU hB hUb hs
  have hDi := intervalIntegrable_variance_convexLogZDeriv (P₀ := P₀) (ν := ν) (b := b) hW hU hB
    hUb hs
  have hi := ((hTi.add (hDi.const_mul 2)).add (intervalIntegrable_const (c := c))).const_mul 4
  have hpt (t : ℝ) (ht : t ∈ Ioc s (2 * s)) :=
    integral_quenchedPosterior_sq_sideOverlap_le (P₀ := P₀) (ν := ν) (b := b) hW hU hB hWb hUb hs
      ht.1.le
  rw [intervalIntegral.integral_of_le h12]
  refine (integral_mono_of_nonneg (ae_of_all _ fun t => ?_)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h12).1 hi)
    ((ae_restrict_mem measurableSet_Ioc).mono hpt)).trans ?_
  · refine integral_nonneg fun ω => ?_
    dsimp only [Pi.zero_apply]
    rw [quenchedPosterior_def]
    exact integral_nonneg fun p => integral_nonneg fun x => sq_nonneg _
  rw [← intervalIntegral.integral_of_le h12, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hTi.add (hDi.const_mul 2)) intervalIntegrable_const,
    intervalIntegral.integral_add hTi (hDi.const_mul 2), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul]
  have e : (2 * s - s) * c = B ^ 2 * Fintype.card ι / 2 := by
    rw [hc]; field_simp; ring
  have hsqM : M ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hM0 hMX 2
  have h8 := mul_le_mul_of_nonneg_left hsqM (show 0 ≤ 8 * δ by positivity)
  have e2 : 36 * Vg * s / δ ^ 2 = 2 * (18 * Vg * s / δ ^ 2) := by ring
  rw [e]
  linarith only [hT, hD, hMX, h8, e2]

/-- **Overlap concentration from a Gaussian side channel, for random features.** The features
`W k ω` of the base observations and `U j ω` of the side channel, all bounded by `B`, depend on a
random variable `ω` of law `P₀`, which is known to the observer. If the log-partition function of
the perturbed channel has variance at most `V` for `t ∈ [s - δ, 2 s + δ]`, over `ω`, the signal and
the noise, then the conditional variance of the overlap `∑ j, U j ω ξ * U j ω x` given `ω`, averaged
over `ω` and `t ∈ [s, 2 s]`, is at most
`4 (N C + 8 δ (N C)² + 36 (2 V + 5 B² s N) s / δ² + B² N / 2)`, where `N = card ι` and
`C = 3 B² + 2 B / √(s / 2)`. With `V = O(N)` and `δ = N^{-1/3}` this is `o(N²)`. -/
theorem intervalIntegral_integral_quenchedPosterior_sq_sideOverlap_sub_le [StandardBorelSpace α]
    [Nonempty α] (hW : ∀ k, Measurable (Function.uncurry (W k)))
    (hU : ∀ j, Measurable (Function.uncurry (U j))) (hB : 0 ≤ B) (hWb : ∀ k ω x, |W k ω x| ≤ B)
    (hUb : ∀ j ω x, |U j ω x| ≤ B) {s δ V : ℝ} (hδ : 0 < δ) (hδs : δ ≤ s / 2)
    (hV : ∀ t ∈ Icc (s - δ) (2 * s + δ), Var[fun q : Ω × α × (K ⊕ ι → ℝ) =>
        separableLogZ ν (Sum.elim b fun _ => √t)
          (Sum.elim (fun k => W k q.1) (fun j => U j q.1)) q.2.1 q.2.2;
        P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1))] ≤ V) :
    ∫ t in s..2 * s, ∫ ω, quenchedPosterior ν (Sum.elim b fun _ => √t)
        (Sum.elim (fun k => W k ω) (fun j => U j ω)) (fun p x => ((∑ j, U j ω p.1 * U j ω x) -
          quenchedPosterior ν (Sum.elim b fun _ => √t) (Sum.elim (fun k => W k ω) (fun j => U j ω))
            fun p x => ∑ j, U j ω p.1 * U j ω x) ^ 2) ∂P₀ ≤
      4 * (Fintype.card ι * (3 * B ^ 2 + 2 * B / √(s / 2)) +
        8 * δ * (Fintype.card ι * (3 * B ^ 2 + 2 * B / √(s / 2))) ^ 2 +
        36 * (2 * V + 5 * B ^ 2 * s * Fintype.card ι) * s / δ ^ 2 +
        B ^ 2 * Fintype.card ι / 2) := by
  have hs : 0 < s := by linarith
  set P := P₀.prod (ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)) with hP
  have hw (ω : Ω) (k : K) : Measurable (W k ω) := (hW k).of_uncurry_left
  have hu (ω : Ω) (j : ι) : Measurable (U j ω) := (hU j).of_uncurry_left
  have hLp {t : ℝ} (ht : 0 < t) := memLp_convexLogZDeriv_disorder (P₀ := P₀) (ν := ν) (b := b)
    hW hU hB hUb ht
  have hVt (t : ℝ) (ht : t ∈ Icc (s - δ) (2 * s + δ)) :
      Var[fun q : Ω × α × (K ⊕ ι → ℝ) => convexLogZ ν b (fun k => W k q.1)
        (fun j => U j q.1) B t q.2; P] ≤
        2 * V + 5 * B ^ 2 * s * Fintype.card ι := by
    have h := hV t ht
    simp only [separableLogZ_eq] at h
    refine (variance_convexLogZ_le hW hU hWb hUb (by linarith [ht.1]) (T := 5 * s / 2)
      (by linarith [ht.2]) h).trans (le_of_eq ?_)
    ring
  have hDint := intervalIntegral_integral_sq_deriv_sub_le (μ := P)
    (g := fun t q => convexLogZ ν b (fun k => W k q.1) (fun j => U j q.1) B t q.2)
    (g' := fun t q => convexLogZDeriv ν b (fun k => W k q.1) (fun j => U j q.1) B t q.2)
    (fun q => convexOn_convexLogZ (hw q.1) (hu q.1) hB (fun k => hWb k q.1)
      (fun j => hUb j q.1) q.2)
    (fun q t ht => hasDerivAt_convexLogZ (hw q.1) (hu q.1) hB (fun k => hWb k q.1)
      (fun j => hUb j q.1) ht q.2)
    (fun t _ => memLp_convexLogZ_disorder hW hU hWb hUb t) hδ (by linarith) hVt
  have hG {x y : ℝ} (hx : s / 2 ≤ x) (hxy : x ≤ y) := integral_convexLogZDeriv_sub_mem_Icc
    (P₀ := P₀) (ν := ν) (b := b) hW hU hB hWb hUb (half_pos hs) hx hxy
  have hM := hG (x := s - δ) (y := 2 * s + δ) (by linarith) (by linarith)
  refine intervalIntegral_le_of_split hW hU hB hWb hUb hs hδ hM.1 hM.2 ?_ ?_
  · have h1 := (hG (x := s - δ) (y := s) (by linarith) (by linarith)).1
    have h2 := (hG (x := 2 * s) (y := 2 * s + δ) (by linarith) (by linarith)).1
    linarith only [intervalIntegral_integral_sideVar_le (P₀ := P₀) (ν := ν) (b := b) hW hU hB hWb
      hUb hs, h1, h2]
  · refine (intervalIntegral.integral_congr fun t ht => ?_).trans_le hDint
    rw [uIcc_of_le (by linarith)] at ht
    exact variance_eq_integral (hLp (hs.trans_le ht.1)).aestronglyMeasurable.aemeasurable

end Disorder

/-- **Overlap concentration from a Gaussian side channel**, without disorder: the case of
`intervalIntegral_integral_quenchedPosterior_sq_sideOverlap_sub_le` in which the features of the
base observations are deterministic. -/
theorem intervalIntegral_quenchedPosterior_sq_sideOverlap_sub_le [StandardBorelSpace α]
    [Nonempty α] (hw : ∀ k, Measurable (w k))
    (hv : ∀ j, Measurable (v j)) (hB : 0 ≤ B) (hwb : ∀ k x, |w k x| ≤ B)
    (hvb : ∀ j x, |v j x| ≤ B) {s δ V : ℝ} (hδ : 0 < δ) (hδs : δ ≤ s / 2)
    (hV : ∀ t ∈ Icc (s - δ) (2 * s + δ),
      Var[fun p => separableLogZ ν (Sum.elim b fun _ => √t) (Sum.elim w v) p.1 p.2;
        ν.prod (Measure.pi fun _ : K ⊕ ι => gaussianReal 0 1)] ≤ V) :
    ∫ t in s..2 * s, quenchedPosterior ν (Sum.elim b fun _ => √t) (Sum.elim w v)
        (fun p x => ((∑ j, v j p.1 * v j x) - quenchedPosterior ν (Sum.elim b fun _ => √t)
          (Sum.elim w v) fun p x => ∑ j, v j p.1 * v j x) ^ 2) ≤
      4 * (Fintype.card ι * (3 * B ^ 2 + 2 * B / √(s / 2)) +
        8 * δ * (Fintype.card ι * (3 * B ^ 2 + 2 * B / √(s / 2))) ^ 2 +
        36 * (2 * V + 5 * B ^ 2 * s * Fintype.card ι) * s / δ ^ 2 +
        B ^ 2 * Fintype.card ι / 2) := by
  have hs : 0 < s := by linarith
  have hu (k : K ⊕ ι) : Measurable (Sum.elim w v k) := by
    rcases k with k | j
    exacts [hw k, hv j]
  have h := intervalIntegral_integral_quenchedPosterior_sq_sideOverlap_sub_le (ν := ν) (b := b)
    (P₀ := Measure.dirac ()) (W := fun k _ => w k) (U := fun j _ => v j)
    (fun k => (hw k).comp measurable_snd) (fun j => (hv j).comp measurable_snd) hB
    (fun k _ => hwb k) (fun j _ => hvb j) hδ hδs fun t ht => by
      rw [measurePreserving_snd.variance_fun_comp (measurable_separableLogZ hu _).aemeasurable]
      exact hV t ht
  simpa only [integral_dirac] using h

end ProbabilityTheory
