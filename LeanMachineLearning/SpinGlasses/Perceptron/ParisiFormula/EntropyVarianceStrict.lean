/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathWeights
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.MonotoneLawConvergence
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConvexityInLaw
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrongConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MinimizerBelowOne
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.OptimalFieldPath
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathMinimizerUniqueness
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricMinimizer
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StrictConvexityInLaw

/-!
# The entropy of a path exceeds that of its mean by more than a quarter of the variance

Let `q : (0, 1) → [0, 1]` be a monotone path with the mean `c`. The entropy satisfies
`S(q) ≥ S(c) + ¼ Var q`. This file proves that the inequality is strict if `q` is not constant.

For the proof, let `q` be a path with equality. Among the laws with the mean `c` the variance is an
affine function of the law, and the entropy is convex in the law. The mixture `m` of the laws of `q`
and of the constant path `c`, with the weights `½`, satisfies the inequality too, so it has equality
as well. The optimal field of `m` is a function `H` of the path. The field functional is strictly
convex in the law, so the laws of `H(q)` and of the constant `H(c)` have to be equal. Then a
constant field is optimal for `q`. This gives `S(q) ≤ S(c)`, and the variance of `q` is zero.

An optimal field exists only for paths that stay below a number `v < 1`. The growth of the entropy
near `1` shows that a path with equality has this property.

## Main results

* `SpinGlasses.IsMonotonePath.monotoneFieldFunctional_integral_sub_le`: the field functional at a
  path and at its mean.
* `SpinGlasses.monotoneFieldFunctional_lt_half_add`: the field functional is strictly convex in the
  law of the field path.
* `SpinGlasses.IsMonotonePath.isingEntropy_const_add_variance_lt`: the strict inequality.

## References

* No source was found for the strict inequality. The entropy and the field functional are from
  OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 3.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

open scoped PathLaw

variable {T c r : ℝ} {q h : ℝ → ℝ}

/-- The integral of a function of the path, for a path whose law is the average of two laws. -/
private theorem integral_comp_eq_half_add {m p p' g : ℝ → ℝ} (hm : IsMonotonePath T m)
    (hp : IsMonotonePath T p) (hp' : IsMonotonePath T p')
    (hlaw : 𝓛[m] = ENNReal.ofReal (1 / 2) • 𝓛[p] + ENNReal.ofReal (1 / 2) • 𝓛[p'])
    (hg : Measurable g) {B : ℝ} (hB : ∀ x ∈ Icc 0 T, |g x| ≤ B) :
    ∫ u in (0 : ℝ)..1, g (m u) =
      1 / 2 * (∫ u in (0 : ℝ)..1, g (p u)) + 1 / 2 * ∫ u in (0 : ℝ)..1, g (p' u) := by
  have h1 {p : ℝ → ℝ} (hp : IsMonotonePath T p) :
      ∫ u in (0 : ℝ)..1, g (p u) = ∫ x, g x ∂𝓛[p] := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_map hp.aemeasurable hg.aestronglyMeasurable]
  have h2 {p : ℝ → ℝ} (hp : IsMonotonePath T p) : Integrable g 𝓛[p] := by
    have := hp.isProbabilityMeasure_map
    exact .of_bound (hg.aestronglyMeasurable) B (hp.ae_map_mem_Icc.mono fun x hx => hB x hx)
  simp only [h1 hm, h1 hp, h1 hp', hlaw]
  rw [integral_add_measure ((h2 hp).smul_measure ENNReal.ofReal_ne_top)
    ((h2 hp').smul_measure ENNReal.ofReal_ne_top)]
  simp

/-- **The field functional is strictly convex in the law of the field path,** at the average of two
different laws. -/
theorem monotoneFieldFunctional_lt_half_add {m p p' : ℝ → ℝ} (hm : IsMonotonePath T m)
    (hp : IsMonotonePath T p) (hp' : IsMonotonePath T p')
    (hlaw : 𝓛[m] = ENNReal.ofReal (1 / 2) • 𝓛[p] + ENNReal.ofReal (1 / 2) • 𝓛[p'])
    (hne : 𝓛[p] ≠ 𝓛[p']) : monotoneFieldFunctional m <
      1 / 2 * monotoneFieldFunctional p + 1 / 2 * monotoneFieldFunctional p' := by
  have e {p : ℝ → ℝ} (hp : IsMonotonePath T p) := monotoneFieldFunctional_eq_monotonePathRecursion
    (T := T + 1) fun u hu => (hp.mem_Icc u hu).2.trans (lt_add_one T).le
  rw [e hm, e hp, e hp']
  refine monotonePathRecursion_lt_of_map_eq_of_convexOn (lipschitzWith_log_cosh_sub_const _)
    ((Real.convexOn_log_cosh.add_const (-((T + 1) / 2))).congr fun x _ => (sub_eq_add_neg _ _).symm)
    ?_ (lt_add_one T) one_half_pos one_half_pos hm hp hp' hlaw hne
  rintro ⟨a, b, hab⟩
  have h0 := hab 0
  have h1 := hab 1
  have h2 := hab (-1)
  rw [Real.cosh_neg] at h2
  simp only [Real.cosh_zero, Real.log_one] at h0
  linarith [Real.log_pos (Real.one_lt_cosh.2 one_ne_zero)]

/-- The mean and the variance of a path whose law is the average of the law of `q` and of the point
mass at the mean `c` of `q`: the mean is `c`, and the variance is half the variance of `q`. -/
private theorem integral_and_variance_half_mixture {m : ℝ → ℝ} (hq : IsMonotonePath T q)
    (hc : c = ∫ u in (0 : ℝ)..1, q u) (hm : IsMonotonePath T m)
    (hlaw : 𝓛[m] = ENNReal.ofReal (1 / 2) • 𝓛[q] + ENNReal.ofReal (1 / 2) • 𝓛[fun _ => c]) :
    c = ∫ u in (0 : ℝ)..1, m u ∧
      ∫ u in (0 : ℝ)..1, (m u - c) ^ 2 = 1 / 2 * ∫ u in (0 : ℝ)..1, (q u - c) ^ 2 := by
  have hcT : c ∈ Icc 0 T := hc ▸ hq.integral_mem_Icc
  have hint {g : ℝ → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ x ∈ Icc 0 T, |g x| ≤ B) :=
    integral_comp_eq_half_add hm hq (.const hcT) hlaw hg hB
  constructor
  · rw [hint (g := fun x => x) measurable_id (B := T) fun x hx =>
      (abs_of_nonneg hx.1).trans_le hx.2, ← hc]
    simp
    ring
  · rw [hint (g := fun x => (x - c) ^ 2) (by fun_prop) (B := T ^ 2) fun x hx => ?_]
    · simp
    · rw [abs_of_nonneg (sq_nonneg _), sq_le_sq, abs_of_nonneg (hx.1.trans hx.2)]
      exact abs_le.2 ⟨by linarith [hx.1, hcT.2], by linarith [hx.2, hcT.1]⟩

/-- The case of equality for a path `q` with values in `[0, T]`, where `T < 1`. If `c` is the mean
of `q` and `c = 𝔼 tanh² (z √r)`, then `S(c) = ℓ(r) + ½ r c`. If `S(q) ≤ S(c) + ¼ Var q`, then `q` is
constant. -/
private theorem IsMonotonePath.ae_eq_mean_of_isingEntropy_le (hT : T < 1) (hq : IsMonotonePath T q)
    (hc : c = ∫ u in (0 : ℝ)..1, q u) (hcr : c ≤ r)
    (hr : ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 = c)
    (hS : isingEntropy q ≤ ((monotoneFieldFunctional (fun _ => r) + r * c / 2 +
      (∫ u in (0 : ℝ)..1, (q u - c) ^ 2) / 4 : ℝ) : EReal)) :
    ∀ᵐ u ∂volume.restrict (Ioo 0 1), q u = c := by
  have hcT : c ∈ Icc 0 T := hc ▸ hq.integral_mem_Icc
  have hp := IsMonotonePath.const hcT
  obtain ⟨m, hm, hlaw⟩ := hq.exists_map_eq_add hp (a := 1 / 2) (b := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨hmean, hvar⟩ := integral_and_variance_half_mixture hq hc hm hlaw
  have habs (x : ℝ) (hx : x ∈ Icc 0 T) : |x| ≤ T := (abs_of_nonneg hx.1).trans_le hx.2
  -- the optimal field of the mixture is a function of the path
  obtain ⟨K, hTK, hK⟩ := exists_integral_tanh_sq_sqrt_eq ⟨hq.nonneg_total, hT⟩
  obtain ⟨H, hH, hHK, hSm⟩ := hm.exists_monotone_comp_field_eq_isingEntropy
    (hq.nonneg_total.trans hTK) hK.ge
  have hcomp {p : ℝ → ℝ} (hp : IsMonotonePath T p) : IsMonotonePath K fun u => H (p u) :=
    ⟨hH.comp_monotoneOn hp.monotoneOn, fun u _ => hHK _⟩
  have hmap {p : ℝ → ℝ} (hp : IsMonotonePath T p) : 𝓛[fun u => H (p u)] = 𝓛[p].map H :=
    (AEMeasurable.map_map_of_aemeasurable hH.measurable.aemeasurable hp.aemeasurable).symm
  have hlawH : 𝓛[fun u => H (m u)] = ENNReal.ofReal (1 / 2) • 𝓛[fun u => H (q u)] +
      ENNReal.ofReal (1 / 2) • 𝓛[fun _ => H c] := by
    simp only [hmap hm, hmap hq, hmap hp, hlaw, Measure.map_add _ _ hH.measurable,
      Measure.map_smul _ hH.measurable.aemeasurable]
  have hpair := integral_comp_eq_half_add hm hq hp hlaw (g := fun x => H x * x)
    (by have := hH.measurable; fun_prop) (B := K * T) fun x hx => by
      rw [abs_mul]
      exact mul_le_mul ((abs_of_nonneg (hHK x).1).trans_le (hHK x).2) (habs x hx) (abs_nonneg _)
        ((hHK x).1.trans (hHK x).2)
  have h1 := hm.field_const_add_variance_le_isingEntropy hmean hcr
  rw [hSm, EReal.coe_le_coe_iff, hvar, hpair] at h1
  have h2 := (hq.le_isingEntropy (hcomp hq)).trans hS
  have h3 := hp.le_isingEntropy (hcomp hp)
  rw [isingEntropy_const_eq (hcT.1.trans hcr) hr] at h3
  rw [EReal.coe_le_coe_iff] at h2 h3
  -- the two fields have the same law
  have hlawe : 𝓛[fun u => H (q u)] = 𝓛[fun _ => H c] := by
    by_contra hne
    linarith [monotoneFieldFunctional_lt_half_add (hcomp hm) (hcomp hq) (hcomp hp) hlawH hne]
  have hae : (fun u => H (q u)) =ᵐ[volume.restrict (Ioo 0 1)] fun _ => H c :=
    ae_eq_of_monotoneOn_of_map_eq (hcomp hq).aemeasurable (hcomp hp).aemeasurable
      (ae_restrict_mem measurableSet_Ioo) (hcomp hq).monotoneOn (hcomp hp).monotoneOn hlawe
  have h4 := monotoneFieldFunctional_le_add_of_map_eq_add (hcomp hm) (hcomp hq) (hcomp hp)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) hlawH
  have h5 := monotoneFieldFunctional_congr_ae (hcomp hq) (hcomp hp) hae
  have h6 : ∫ u in (0 : ℝ)..1, H (q u) * q u = ∫ _ in (0 : ℝ)..1, H c * c := by
    have e : ∫ u in (0 : ℝ)..1, H (q u) * q u = ∫ u in (0 : ℝ)..1, H c * q u := by
      simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae (hae.mono fun u hu => congrArg (· * q u) hu)
    rw [e, intervalIntegral.integral_const_mul, ← hc]
    simp
  exact ae_eq_of_integral_sq_sub_nonpos (hq.mono hT.le) (by linarith)

/-- **A path with equality stays below a number less than one.** Let `c` be the mean of the path `q`
with values in `[0, 1]`, and let `r ≥ c`. If `S(q) ≤ ℓ(r) + ½ r c + ¼ Var q`, then `q ≤ v` almost
everywhere, for `v = 1 - exp (-(r + 2))`. Otherwise the entropy at `min (q, v)` would be too
small. -/
private theorem IsMonotonePath.ae_min_eq_of_isingEntropy_le (hq : IsMonotonePath 1 q)
    (hc : c = ∫ u in (0 : ℝ)..1, q u) (hcr : c ≤ r)
    (hS : isingEntropy q ≤ ((monotoneFieldFunctional (fun _ => r) + r * c / 2 +
      (∫ u in (0 : ℝ)..1, (q u - c) ^ 2) / 4 : ℝ) : EReal)) :
    ∀ᵐ u ∂volume.restrict (Ioo 0 1), min (q u) (1 - Real.exp (-(r + 2))) = q u := by
  have hr0 : 0 ≤ r := (hc ▸ hq.integral_mem_Icc.1).trans hcr
  have hs := hq.intervalIntegrable_sq_sub 0
  simp only [sub_zero] at hs
  have hK0 : 0 < r + 2 := by positivity
  set v := 1 - Real.exp (-(r + 2)) with hv
  have hv0 : 0 ≤ v := sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hK0.le))
  have hq' := hq.min_const hv0
  have hi := hq.intervalIntegrable.sub hq'.intervalIntegrable
  have hmin : ∫ u in (0 : ℝ)..1, max (q u - v) 0 = c - ∫ u in (0 : ℝ)..1, min (q u) v := by
    rw [hc, ← intervalIntegral.integral_sub hq.intervalIntegrable hq'.intervalIntegrable]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rcases le_total (q u) v with h | h <;> simp [h]
  have h1 := isingEntropy_min_add_le hK0.le hq
  rw [← hv, hmin] at h1
  set c' := ∫ u in (0 : ℝ)..1, min (q u) v with hc'
  have hI : 0 ≤ c - c' := hmin ▸ intervalIntegral.integral_nonneg zero_le_one
    fun _ _ => le_max_right _ _
  have h2 := hq'.field_const_add_variance_le_isingEntropy hc' ((sub_nonneg.1 hI).trans hcr)
  have h3 := ((add_le_add_left h2 _).trans h1).trans hS
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, hq.integral_sub_mean_sq hc,
    hq'.integral_sub_mean_sq hc'] at h3
  have hs' := hq'.intervalIntegrable_sq_sub 0
  simp only [sub_zero] at hs'
  have h4 : (∫ u in (0 : ℝ)..1, q u ^ 2) - (∫ u in (0 : ℝ)..1, min (q u) v ^ 2) ≤
      2 * (c - c') := by
    rw [show c - c' = ∫ u in (0 : ℝ)..1, (q u - min (q u) v) by
      rw [intervalIntegral.integral_sub hq.intervalIntegrable hq'.intervalIntegrable, hc],
      ← intervalIntegral.integral_sub hs hs', ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hs.sub hs') (hi.const_mul 2)
      fun u hu => ?_
    have h := hq.mem_Icc u hu
    have h'' : 0 ≤ 2 - (q u + min (q u) v) := by
      linarith [h.2, (min_le_left (q u) v).trans h.2]
    linarith [mul_nonneg (sub_nonneg.2 (min_le_left (q u) v)) h'']
  have h5 : c' ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hq'.integral_mem_Icc.1 (sub_nonneg.1 hI) 2
  have h6 : c - c' ≤ 0 := by nlinarith
  have h7 : ∫ u in Ioo (0 : ℝ) 1, (q u - min (q u) v) = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub hq.intervalIntegrable hq'.intervalIntegrable, ← hc]
    exact h6.antisymm hI
  exact ((integral_eq_zero_iff_of_nonneg (fun u => sub_nonneg.2 (min_le_left _ _))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hi)).1 h7).mono fun u hu =>
      (sub_eq_zero.1 hu).symm

/-- **The entropy of a path and of its mean, with a strict inequality:** if the monotone path `q`
with values in `[0, 1]` and the mean `c` is not almost everywhere constant, then
`S(c) + ¼ ∫ (q - c)² < S(q)`. -/
theorem IsMonotonePath.isingEntropy_const_add_variance_lt (hq : IsMonotonePath 1 q)
    (hc : c = ∫ u in (0 : ℝ)..1, q u) (hne : ¬∀ᵐ u ∂volume.restrict (Ioo 0 1), q u = c) :
    isingEntropy (fun _ => c) + (((∫ u in (0 : ℝ)..1, (q u - c) ^ 2) / 4 : ℝ) : EReal) <
      isingEntropy q := by
  have hc0 : 0 ≤ c := hc ▸ hq.integral_mem_Icc.1
  have hc1 : c < 1 := (hc ▸ hq.integral_mem_Icc.2 : c ≤ 1).lt_of_ne fun h1 =>
    hne ((hq.ae_eq_of_integral_eq (hc.symm.trans h1)).mono fun u hu => hu.trans h1.symm)
  obtain ⟨r, hcr, hr⟩ := exists_integral_tanh_sq_sqrt_eq ⟨hc0, hc1⟩
  have hr0 := hc0.trans hcr
  rw [isingEntropy_const_eq hr0 hr, ← EReal.coe_add]
  by_contra! hS
  -- the path stays below `v < 1`
  set v := 1 - Real.exp (-(r + 2)) with hv
  have hv1 : v < 1 := sub_lt_self _ (Real.exp_pos _)
  have hv0 : 0 ≤ v := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have hae := hq.ae_min_eq_of_isingEntropy_le hc hcr hS
  rw [← hv] at hae
  have hcc : c = ∫ u in (0 : ℝ)..1, min (q u) v := by
    simp only [hc, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hae.mono fun u hu => hu.symm)
  have h8 : ∫ u in (0 : ℝ)..1, (min (q u) v - c) ^ 2 = ∫ u in (0 : ℝ)..1, (q u - c) ^ 2 := by
    simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hae.mono fun u hu => by simp only [hu])
  have h9 := (hq.min_const hv0).ae_eq_mean_of_isingEntropy_le hv1 hcc hcr hr (by
    rw [h8, isingEntropy_congr_ae hae]; exact hS)
  exact hne ((h9.and hae).mono fun u hu => hu.2.symm.trans hu.1)

end SpinGlasses
