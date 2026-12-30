/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.MonotoneLawConvergence
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConvexityInLaw
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrictConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrongConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MinimizerBelowOne
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathMinimizerUniqueness

/-!
# The entropy of a path exceeds that of its mean by more than a quarter of the variance

Let `q : (0, 1) → [0, 1]` be a monotone path with the mean `c`. The entropy satisfies
`S(q) ≥ S(c) + ¼ Var q`. This file proves that the inequality is strict if `q` is not constant.

For the proof, let `q` be a path with equality. Among the laws with the mean `c` the variance is an
affine function of the law, and the entropy is strictly convex in the law. The mixture `m` of the
laws of `q` and of the constant path `c`, with the weights `½`, satisfies the inequality too. So the
two laws are equal.

The strict convexity is known for paths that stay below a number `v < 1`. The growth of the entropy
near `1` shows that a path with equality has this property.

## Main results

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

/-- The mean and the variance of a path whose law is the average of the law of `q` and of the point
mass at the mean `c` of `q`: the mean is `c`, and the variance is half the variance of `q`. -/
private theorem integral_and_variance_half_mixture {m : ℝ → ℝ} (hq : IsMonotonePath T q)
    (hc : c = ∫ u in (0 : ℝ)..1, q u) (hm : IsMonotonePath T m)
    (hlaw : 𝓛[m] = ENNReal.ofReal (1 / 2) • 𝓛[q] + ENNReal.ofReal (1 / 2) • 𝓛[fun _ => c]) :
    c = ∫ u in (0 : ℝ)..1, m u ∧
      ∫ u in (0 : ℝ)..1, (m u - c) ^ 2 = 1 / 2 * ∫ u in (0 : ℝ)..1, (q u - c) ^ 2 := by
  have hcT : c ∈ Icc 0 T := hc ▸ hq.integral_mem_Icc
  have hint {g : ℝ → ℝ} (hg : Continuous g) :=
    integral_comp_eq_add_of_map_eq_add hm hq (.const hcT) one_half_pos.le one_half_pos.le hlaw
      (hq.integrable_map_of_continuousOn hg.continuousOn)
      ((IsMonotonePath.const hcT).integrable_map_of_continuousOn hg.continuousOn)
  constructor
  · rw [hint (g := fun x => x) continuous_id, ← hc, intervalIntegral.integral_const]
    simp only [sub_zero, one_smul]
    ring
  · rw [hint (g := fun x => (x - c) ^ 2) (by fun_prop)]
    simp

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
  have h1 := hm.field_const_add_variance_le_isingEntropy hmean hcr
  rw [hvar] at h1
  refine ae_eq_of_monotoneOn_of_map_eq hq.aemeasurable hp.aemeasurable
    (ae_restrict_mem measurableSet_Ioo) hq.monotoneOn hp.monotoneOn (of_not_not fun hne => ?_)
  have h2 := h1.trans_lt (isingEntropy_lt_of_map_eq hT one_half_pos one_half_pos hm hq hp hlaw hne
    hS (isingEntropy_const_eq (hcT.1.trans hcr) hr).le)
  rw [EReal.coe_lt_coe_iff] at h2
  linarith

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
