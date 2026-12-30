/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.DerivSecondMomentOfWeight
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathWeights
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.MonotoneLawConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.VanishingSecondMoment
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiMeasureSupportGap
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConvexityInLaw
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyFirstVariation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrongConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MinimizerBelowOne
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.OptimalFieldPath
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathMinimizerUniqueness
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathTangent
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StrictConvexityInLaw

/-!
# The Ising entropy is strictly convex in the law of the path

The Ising entropy `S(q)` of a monotone path `q` is the supremum of `ℓ(h) + ½ ∫ h q` over the field
paths `h`. It is convex in the law of `q`. This file proves that it is strictly convex on the paths
with values in `[0, T]`, for every `T < 1`. So the functional `V + S` has at most one minimizer for
every `V` that is convex in the law and Lipschitz in `L¹`. The functional `V` need not be strictly
convex. For example it can be zero, or an integral `∫ g(q(u)) du`, which is linear in the law.

Let the law of `q` be a convex combination of the laws of `p` and `p'`. The optimal field of `q` has
the form `H ∘ q` with a nondecreasing function `H`. Take `H ∘ p` and `H ∘ p'` as fields for `p` and
`p'`. If the laws of these two fields are different, the strict convexity of `ℓ` in the law gives
the strict inequality. If the laws are equal, then the fields are equal. But a path is
determined by its optimal field, so this field is not optimal for both paths, and again the
inequality is strict.

A path `p` with the optimal field `h` is `p = γ_h ∘ h`, where `γ_h(t)` is the second moment of the
derivative at the time `t` along the recursion of `h`. This is the first-order condition of the
supremum. The proof compares `h` with the fields `h + ε p` and `h - ε γ_h(h)`. They are monotone,
because `γ_h` is nondecreasing with the Lipschitz constant `1`.

## Main results

* `SpinGlasses.IsMonotonePath.monotoneFieldFunctional_sub_integral_le`: the tangent of the field
  functional, for monotone paths.
* `SpinGlasses.IsMonotonePath.ae_eq_secondMoment_of_isingEntropy_eq`: a path is determined by its
  optimal field.
* `SpinGlasses.isingEntropy_lt_of_map_eq`: the entropy is strictly convex in the law.
* `SpinGlasses.ae_eq_of_add_isingEntropy_le_of_forall_le_half_add`: two minimizers of `V + S` are
  equal almost everywhere, if `V` is convex in the law.

## References

* A. Auffinger and W.-K. Chen, *The Parisi formula has a unique minimizer*, arXiv:1402.5132: the
  strict convexity of the Parisi functional of mixed `p`-spin models. No source was found for the
  strict convexity of the entropy.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

open scoped PathLaw

/-- The second moments of the derivative for the field functional at the path `h`. -/
local notation "𝔤[" T ", " h "]" =>
  parisiDerivSecondMomentOfWeight (fun x => Real.log (Real.cosh x)) T
    fun s => Measure.real (Measure.map h (volume.restrict (Ioo (0 : ℝ) 1))) (Iic s)

variable {T c K : ℝ} {p p' q g h : ℝ → ℝ}

/-! ### Strict convexity and the tangent of the field functional -/

/-- **The field functional is strictly convex in the law of the field path:** if the law of `q` is a
convex combination of two different laws of the paths `p` and `p'` with positive coefficients `a`
and `b`, then `ℓ(q) < a ℓ(p) + b ℓ(p')`. -/
theorem monotoneFieldFunctional_lt_add_of_map_eq_add {a b : ℝ} (hq : IsMonotonePath T q)
    (hp : IsMonotonePath T p) (hp' : IsMonotonePath T p') (ha : 0 < a) (hb : 0 < b)
    (hlaw : 𝓛[q] = ENNReal.ofReal a • 𝓛[p] + ENNReal.ofReal b • 𝓛[p'])
    (hne : 𝓛[p] ≠ 𝓛[p']) : monotoneFieldFunctional q <
      a * monotoneFieldFunctional p + b * monotoneFieldFunctional p' := by
  have e {p : ℝ → ℝ} (hp : IsMonotonePath T p) := monotoneFieldFunctional_eq_monotonePathRecursion
    (T := T + 1) fun u hu => (hp.mem_Icc u hu).2.trans (lt_add_one T).le
  rw [e hq, e hp, e hp']
  refine monotonePathRecursion_lt_of_map_eq_of_convexOn (lipschitzWith_log_cosh_sub_const _)
    ((Real.convexOn_log_cosh.add_const (-((T + 1) / 2))).congr fun x _ => (sub_eq_add_neg _ _).symm)
    ?_ (lt_add_one T) ha hb hq hp hp' hlaw hne
  rintro ⟨a, b, hab⟩
  have h0 := hab 0
  have h1 := hab 1
  have h2 := hab (-1)
  rw [Real.cosh_neg] at h2
  simp only [Real.cosh_zero, Real.log_one] at h0
  linarith [Real.log_pos (Real.one_lt_cosh.2 one_ne_zero)]

/-- **The tangent of the field functional at a monotone path** `h`: for every monotone path `g`,
`ℓ(g) ≥ ℓ(h) - ½ (∫ Γ(g(u)) du - ∫ Γ(h(u)) du)`, where `Γ t` is the integral over `[0, t]` of the
second moments at `h`. The functional is convex in the law of the path, and this is its derivative
at the law of `h`. -/
theorem IsMonotonePath.monotoneFieldFunctional_sub_integral_le (hh : IsMonotonePath T h)
    (hg : IsMonotonePath T g) :
    monotoneFieldFunctional h - ((∫ u in (0 : ℝ)..1, ∫ s in 0..g u, 𝔤[T, h] s) -
      ∫ u in (0 : ℝ)..1, ∫ s in 0..h u, 𝔤[T, h] s) / 2 ≤ monotoneFieldFunctional g := by
  choose! Q hQ hlaw using fun e (he : e ∈ Ioo (0 : ℝ) 1) => hh.exists_map_eq_add hg
    (sub_nonneg.2 he.2.le) he.1.le (sub_add_cancel 1 e)
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_sub_const_derivative_bounds 0
  simp only [sub_zero] at h1 h2 h3 h4
  have hw := hh.weight_measureReal_Iic T
  have hlim := hh.tendsto_monotoneFieldFunctional_sub_div hg hQ hlaw
  rw [hh.integral_measureReal_Iic_sub_mul hg
    (continuousOn_parisiDerivSecondMomentOfWeight h1 h2 h3 h4 hw.1 hw.2)] at hlim
  have := le_of_tendsto hlim (b := monotoneFieldFunctional g - monotoneFieldFunctional h) (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e he
    rw [div_le_iff₀ he.1]
    linarith [monotoneFieldFunctional_le_add_of_map_eq_add (hQ e he) hh hg (sub_nonneg.2 he.2.le)
      he.1.le (hlaw e he)])
  linarith

/-! ### A path is determined by its optimal field -/

/-- If `(1 - ε) a ≤ b` for all `ε ∈ (0, 1)`, then `a ≤ b`. -/
private theorem le_of_forall_one_sub_mul_le {a b : ℝ}
    (h : ∀ ε ∈ Ioo (0 : ℝ) 1, (1 - ε) * a ≤ b) : a ≤ b := by
  have hlim : Tendsto (fun ε : ℝ => (1 - ε) * a) (𝓝[>] 0) (𝓝 ((1 - 0) * a)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [sub_zero, one_mul] at hlim
  exact le_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) h)

section FirstOrder

variable {G γ : ℝ → ℝ} (hh : IsMonotonePath K h) (hp : IsMonotonePath c p) (hKT : K + c ≤ T)
  (h0 : γ 0 = 0) (hγ : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → γ t - γ s ∈ Icc 0 (t - s))
  (hG : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → G t - G s ∈ Icc ((t - s) * γ s) ((t - s) * γ t))
  (hGc : ContinuousOn G (Icc 0 T))
  (H : ∀ g, IsMonotonePath T g → (∫ u in (0 : ℝ)..1, g u * p u) - ∫ u in (0 : ℝ)..1, h u * p u ≤
    (∫ u in (0 : ℝ)..1, G (g u)) - ∫ u in (0 : ℝ)..1, G (h u))
include hh hKT h0 hγ

/-- The function `γ` of the field path `h` is a monotone path. -/
private theorem isMonotonePath_comp_of_sub_mem_Icc (hc : 0 ≤ c) :
    IsMonotonePath T fun u => γ (h u) := by
  have hhT := hh.mono (show K ≤ T by linarith)
  refine ⟨fun u hu v hv huv => sub_nonneg.1 (hγ _ (hhT.mem_Icc u hu) _ (hhT.mem_Icc v hv)
    (hh.monotoneOn hu hv huv)).1, fun u hu => ?_⟩
  have h1 := hhT.mem_Icc u hu
  have h2 := hγ 0 ⟨le_rfl, hhT.nonneg_total⟩ _ h1 h1.1
  rw [h0, sub_zero, sub_zero] at h2
  exact ⟨h2.1, h2.2.trans h1.2⟩

include hp hG hGc H

/-- The comparison of the field `h` with the field `h + ε p`. -/
private theorem integral_mul_self_le_of_forall_integral_le :
    ∫ u in (0 : ℝ)..1, p u * p u ≤ ∫ u in (0 : ℝ)..1, γ (h u) * p u := by
  have hhT := hh.mono (show K ≤ T by linarith [hp.nonneg_total])
  have hw := isMonotonePath_comp_of_sub_mem_Icc hh hKT h0 hγ hp.nonneg_total
  have hpp := (hp.mul hp).intervalIntegrable
  have hwp := (hw.mul hp).intervalIntegrable
  refine le_of_forall_one_sub_mul_le fun ε hε => ?_
  have hg : IsMonotonePath T fun u => h u + ε * p u := by
    refine ⟨fun u hu v hv huv => add_le_add (hh.monotoneOn hu hv huv)
      (mul_le_mul_of_nonneg_left (hp.monotoneOn hu hv huv) hε.1.le), fun u hu => ?_⟩
    have h1 := hh.mem_Icc u hu
    have h2 := hp.mem_Icc u hu
    exact ⟨add_nonneg h1.1 (mul_nonneg hε.1.le h2.1), by nlinarith [hε.2, h1.2, h2.1, h2.2]⟩
  have e := H _ hg
  have hGi {g : ℝ → ℝ} (hg : IsMonotonePath T g) := hg.intervalIntegrable_comp hGc
  rw [← intervalIntegral.integral_sub (hg.mul hp).intervalIntegrable
    (hh.mul hp).intervalIntegrable, ← intervalIntegral.integral_sub (hGi hg) (hGi hhT)] at e
  have i : ∫ u in (0 : ℝ)..1, (G (h u + ε * p u) - G (h u)) ≤
      ∫ u in (0 : ℝ)..1, (ε * (γ (h u) * p u) + ε ^ 2 * (p u * p u)) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one ((hGi hg).sub (hGi hhT))
      ((hwp.const_mul _).add (hpp.const_mul _)) fun u hu => ?_
    have h1 := mul_nonneg hε.1.le (hp.mem_Icc u hu).1
    have h2 : h u ≤ h u + ε * p u := le_add_of_nonneg_right h1
    have h3 := (hG _ (hhT.mem_Icc u hu) _ (hg.mem_Icc u hu) h2).2
    have h4 := (hγ _ (hhT.mem_Icc u hu) _ (hg.mem_Icc u hu) h2).2
    rw [add_sub_cancel_left] at h3 h4
    linarith [mul_le_mul_of_nonneg_left h4 h1]
  have j : ∫ u in (0 : ℝ)..1, ((h u + ε * p u) * p u - h u * p u) =
      ε * ∫ u in (0 : ℝ)..1, p u * p u := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by ring
  rw [intervalIntegral.integral_add (hwp.const_mul _) (hpp.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at i
  refine le_of_mul_le_mul_left ?_ hε.1
  linarith

/-- The comparison of the field `h` with the field `h - ε γ(h)`. -/
private theorem integral_comp_mul_self_le_of_forall_integral_le :
    ∫ u in (0 : ℝ)..1, γ (h u) * γ (h u) ≤ ∫ u in (0 : ℝ)..1, γ (h u) * p u := by
  have hhT := hh.mono (show K ≤ T by linarith [hp.nonneg_total])
  have hw := isMonotonePath_comp_of_sub_mem_Icc hh hKT h0 hγ hp.nonneg_total
  refine le_of_forall_one_sub_mul_le fun ε hε => ?_
  have hg : IsMonotonePath T fun u => h u - ε * γ (h u) := by
    refine ⟨fun u hu v hv huv => ?_, fun u hu => ?_⟩
    · have h1 := hγ _ (hhT.mem_Icc u hu) _ (hhT.mem_Icc v hv) (hh.monotoneOn hu hv huv)
      nlinarith [hε.1, hε.2, h1.1, h1.2]
    · have h1 := hhT.mem_Icc u hu
      have h2 := hγ 0 ⟨le_rfl, hhT.nonneg_total⟩ _ h1 h1.1
      rw [h0, sub_zero, sub_zero] at h2
      exact ⟨by nlinarith [hε.1, hε.2, h2.1, h2.2], by nlinarith [hε.1, h2.1, h1.2]⟩
  have e := H _ hg
  have hGi {g : ℝ → ℝ} (hg : IsMonotonePath T g) := hg.intervalIntegrable_comp hGc
  rw [← intervalIntegral.integral_sub (hg.mul hp).intervalIntegrable
    (hh.mul hp).intervalIntegrable, ← intervalIntegral.integral_sub (hGi hg) (hGi hhT)] at e
  have i : ∫ u in (0 : ℝ)..1, (G (h u - ε * γ (h u)) - G (h u)) ≤
      ∫ u in (0 : ℝ)..1, -(ε * (1 - ε)) * (γ (h u) * γ (h u)) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one ((hGi hg).sub (hGi hhT))
      ((hw.mul hw).intervalIntegrable.const_mul _) fun u hu => ?_
    have h1 := mul_nonneg hε.1.le (hw.mem_Icc u hu).1
    have h2 : h u - ε * γ (h u) ≤ h u := sub_le_self _ h1
    have h3 := (hG _ (hg.mem_Icc u hu) _ (hhT.mem_Icc u hu) h2).1
    have h4 := (hγ _ (hg.mem_Icc u hu) _ (hhT.mem_Icc u hu) h2).2
    rw [sub_sub_cancel] at h3 h4
    linarith [mul_le_mul_of_nonneg_left h4 h1]
  have j : ∫ u in (0 : ℝ)..1, ((h u - ε * γ (h u)) * p u - h u * p u) =
      -ε * ∫ u in (0 : ℝ)..1, γ (h u) * p u := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by ring
  rw [intervalIntegral.integral_const_mul] at i
  refine le_of_mul_le_mul_left ?_ hε.1
  linarith

/-- **The first-order condition of the supremum over the field paths.** Let `γ` be a nondecreasing
function on `[0, T]` with the Lipschitz constant `1` and `γ(0) = 0`, and let `G` be an integral of
`γ`. If the field path `h` minimizes `∫ (G(g) - g p)` over the monotone paths `g`, then
`p = γ ∘ h`. -/
private theorem ae_eq_comp_of_forall_integral_le :
    p =ᵐ[volume.restrict (Ioo 0 1)] fun u => γ (h u) := by
  have hw := isMonotonePath_comp_of_sub_mem_Icc hh hKT h0 hγ hp.nonneg_total
  have hpp := (hp.mul hp).intervalIntegrable
  have hww := (hw.mul hw).intervalIntegrable
  refine (integral_sub_sq_nonpos_iff ((hp.mono (show c ≤ T by
    linarith [hh.nonneg_total])).integrable_sub_sq hw)).1 ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have e : ∫ u in (0 : ℝ)..1, (p u - γ (h u)) ^ 2 = ∫ u in (0 : ℝ)..1,
      (p u * p u + γ (h u) * γ (h u) - 2 * (γ (h u) * p u)) :=
    intervalIntegral.integral_congr fun u _ => by ring
  rw [e, intervalIntegral.integral_sub (hpp.add hww) ((hw.mul hp).intervalIntegrable.const_mul 2),
    intervalIntegral.integral_add hpp hww, intervalIntegral.integral_const_mul]
  linarith [integral_mul_self_le_of_forall_integral_le hh hp hKT h0 hγ hG hGc H,
    integral_comp_mul_self_le_of_forall_integral_le hh hp hKT h0 hγ hG hGc H]

end FirstOrder

/-- **A path is determined by its optimal field.** Let `p` be a path with values in `[0, c]`, and
let the field path `h` with values in `[0, K]` attain the supremum in the entropy of `p`. Then
`p(u) = γ(h(u))` for almost every `u`, where `γ(t)` is the second moment of the derivative at the
time `t` along the recursion of `h`. The total variance `T` of the recursion is any number with
`T ≥ K + c`. -/
theorem IsMonotonePath.ae_eq_secondMoment_of_isingEntropy_eq (hp : IsMonotonePath c p)
    (hh : IsMonotonePath K h) (hKT : K + c ≤ T) (hS : isingEntropy p =
      ((monotoneFieldFunctional h + (∫ u in (0 : ℝ)..1, h u * p u) / 2 : ℝ) : EReal)) :
    p =ᵐ[volume.restrict (Ioo 0 1)] fun u => 𝔤[T, h] (h u) := by
  have hhT := hh.mono (show K ≤ T by linarith [hp.nonneg_total])
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_sub_const_derivative_bounds 0
  have h5 := abs_deriv_deriv_parisiRecursion_log_cosh_sub_le 0
  simp only [sub_zero] at h1 h2 h3 h4 h5
  have hw := hh.weight_measureReal_Iic T
  have hm := monotoneOn_parisiDerivSecondMomentOfWeight h1 h2 h3 h4 hw.1 hw.2
  have hi {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :=
    intervalIntegrable_parisiDerivSecondMomentOfWeight h1 h2 h3 h4 hw.1 hw.2 ha hb
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hhT.nonneg_total⟩
  have hcont := intervalIntegral.continuousOn_primitive_interval'
    (hi h0T ⟨h0T.2, le_rfl⟩) left_mem_uIcc
  rw [uIcc_of_le h0T.2] at hcont
  refine ae_eq_comp_of_forall_integral_le (G := fun t => ∫ s in 0..t, 𝔤[T, h] s) hh hp hKT
    (parisiDerivSecondMomentOfWeight_zero_of_even (fun x => by simp only [Real.cosh_neg]) _ _)
    (fun s hs t ht hst => ?_) (fun s hs t ht hst => ?_) hcont fun g hg => ?_
  · simpa only [one_pow, one_mul] using parisiDerivSecondMomentOfWeight_sub_mem_Icc_of_forall_le
      h1 h2 h3 h4 hw.1 hw.2 h5 hs ht hst
  · rw [intervalIntegral.integral_interval_sub_left (hi h0T ht) (hi h0T hs)]
    have hsub {x : ℝ} (hx : x ∈ Icc s t) : x ∈ Icc 0 T := ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩
    constructor
    · rw [← smul_eq_mul, ← intervalIntegral.integral_const]
      exact intervalIntegral.integral_mono_on hst (by simp) (hi hs ht) fun x hx =>
        hm hs (hsub hx) hx.1
    · rw [← smul_eq_mul, ← intervalIntegral.integral_const]
      exact intervalIntegral.integral_mono_on hst (hi hs ht) (by simp) fun x hx =>
        hm (hsub hx) ht hx.2
  · have e1 := hp.le_isingEntropy hg
    rw [hS, EReal.coe_le_coe_iff] at e1
    linarith [hhT.monotoneFieldFunctional_sub_integral_le hg]

/-! ### The entropy -/

/-- **The entropy is strictly convex in the law of the path,** on the paths with values in `[0, T]`
for `T < 1`. Let the law of `q` be a convex combination of the laws of `p` and `p'` with positive
coefficients `a` and `b`. If the two laws are different, and if `S(p) ≤ s` and `S(p') ≤ s'`, then
`S(q) < a s + b s'`. -/
theorem isingEntropy_lt_of_map_eq {a b s s' : ℝ} (hT : T < 1) (ha : 0 < a) (hb : 0 < b)
    (hq : IsMonotonePath T q) (hp : IsMonotonePath T p) (hp' : IsMonotonePath T p')
    (hlaw : 𝓛[q] = ENNReal.ofReal a • 𝓛[p] + ENNReal.ofReal b • 𝓛[p']) (hne : 𝓛[p] ≠ 𝓛[p'])
    (hs : isingEntropy p ≤ s) (hs' : isingEntropy p' ≤ s') :
    isingEntropy q < ((a * s + b * s' : ℝ) : EReal) := by
  obtain ⟨K, hTK, hK⟩ := exists_integral_tanh_sq_sqrt_eq ⟨hq.nonneg_total, hT⟩
  obtain ⟨H, hH, hHK, hSq⟩ := hq.exists_monotone_comp_field_eq_isingEntropy
    (hq.nonneg_total.trans hTK) hK.ge
  have hcomp {p : ℝ → ℝ} (hp : IsMonotonePath T p) : IsMonotonePath K fun u => H (p u) :=
    ⟨hH.comp_monotoneOn hp.monotoneOn, fun u _ => hHK _⟩
  have hmap {p : ℝ → ℝ} (hp : IsMonotonePath T p) : 𝓛[fun u => H (p u)] = 𝓛[p].map H :=
    (AEMeasurable.map_map_of_aemeasurable hH.measurable.aemeasurable hp.aemeasurable).symm
  have hlawH : 𝓛[fun u => H (q u)] = ENNReal.ofReal a • 𝓛[fun u => H (p u)] +
      ENNReal.ofReal b • 𝓛[fun u => H (p' u)] := by
    simp only [hmap hq, hmap hp, hmap hp', hlaw, Measure.map_add _ _ hH.measurable,
      Measure.map_smul _ hH.measurable.aemeasurable]
  have h1 := (hp.le_isingEntropy (hcomp hp)).trans hs
  have h2 := (hp'.le_isingEntropy (hcomp hp')).trans hs'
  rw [EReal.coe_le_coe_iff] at h1 h2
  have h3 := mul_le_mul_of_nonneg_left h1 ha.le
  have h4 := mul_le_mul_of_nonneg_left h2 hb.le
  rw [hSq, EReal.coe_lt_coe_iff,
    integral_comp_mul_eq_add_of_map_eq_add hq hp hp' ha.le hb.le hlaw hH hHK]
  by_cases hneH : 𝓛[fun u => H (p u)] = 𝓛[fun u => H (p' u)]
  · -- the paths `p` and `p'` have the same field, so it is not optimal for both of them
    by_contra! hle
    have h5 := monotoneFieldFunctional_le_add_of_map_eq_add (hcomp hq) (hcomp hp) (hcomp hp')
      ha.le hb.le hlawH
    have e1 : s = monotoneFieldFunctional (fun u => H (p u)) +
        (∫ u in (0 : ℝ)..1, H (p u) * p u) / 2 :=
      le_antisymm (le_of_mul_le_mul_left (by linarith) ha) h1
    have e2 : s' = monotoneFieldFunctional (fun u => H (p' u)) +
        (∫ u in (0 : ℝ)..1, H (p' u) * p' u) / 2 :=
      le_antisymm (le_of_mul_le_mul_left (by linarith) hb) h2
    have k1 := hp.ae_eq_secondMoment_of_isingEntropy_eq (hcomp hp) le_rfl
      (le_antisymm (e1 ▸ hs) (hp.le_isingEntropy (hcomp hp)))
    have k2 := hp'.ae_eq_secondMoment_of_isingEntropy_eq (hcomp hp') le_rfl
      (le_antisymm (e2 ▸ hs') (hp'.le_isingEntropy (hcomp hp')))
    have hae := ae_eq_of_monotoneOn_of_map_eq (hcomp hp).aemeasurable (hcomp hp').aemeasurable
      (ae_restrict_mem measurableSet_Ioo) (hcomp hp).monotoneOn (hcomp hp').monotoneOn hneH
    refine hne (Measure.map_congr ?_)
    filter_upwards [k1, k2, hae] with u h6 h7 h8
    rw [h6, h7, h8, hneH]
  · linarith [monotoneFieldFunctional_lt_add_of_map_eq_add (hcomp hq) (hcomp hp) (hcomp hp') ha hb
      hlawH hneH]

/-- **Uniqueness of the minimizer for a convex functional.** Let `V` be Lipschitz in `L¹` on the
monotone paths with values in `[0, 1]`, and convex at the midpoint of two laws of paths. Let `P` be
a lower bound of `V + S`. If `V + S` is at most `P` at the paths `p` and `p'`, then `p = p'` almost
everywhere. By `SpinGlasses.exists_lt_one_forall_ae_le_of_isMinimizer` the minimizers stay below
some `v < 1`, where the entropy is strictly convex. -/
theorem ae_eq_of_add_isingEntropy_le_of_forall_le_half_add {V : (ℝ → ℝ) → ℝ} {C P : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ q q', IsMonotonePath 1 q → IsMonotonePath 1 q' →
      |V q' - V q| ≤ C * ∫ u in (0 : ℝ)..1, |q' u - q u|)
    (hV : ∀ q p p' : ℝ → ℝ, IsMonotonePath 1 q → IsMonotonePath 1 p → IsMonotonePath 1 p' →
      𝓛[q] = ENNReal.ofReal (1 / 2) • 𝓛[p] + ENNReal.ofReal (1 / 2) • 𝓛[p'] →
        V q ≤ 1 / 2 * V p + 1 / 2 * V p')
    (hP : ∀ q, IsMonotonePath 1 q → (P : EReal) ≤ (V q : EReal) + isingEntropy q)
    (hp : IsMonotonePath 1 p) (hp' : IsMonotonePath 1 p')
    (h : (V p : EReal) + isingEntropy p ≤ P) (h' : (V p' : EReal) + isingEntropy p' ≤ P) :
    p =ᵐ[volume.restrict (Ioo 0 1)] p' := by
  obtain ⟨v, hv, hmin⟩ := exists_lt_one_forall_ae_le_of_isMinimizer hC
  -- a minimizer is equal to a path with values in `[0, v]`
  have key {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) (h : (V p : EReal) + isingEntropy p ≤ P) :
      p =ᵐ[volume.restrict (Ioo 0 1)] (fun u => min (p u) v) ∧
        V (fun u => min (p u) v) = V p ∧
        isingEntropy (fun u => min (p u) v) ≤ ((P - V p : ℝ) : EReal) := by
    have hae : p =ᵐ[volume.restrict (Ioo 0 1)] fun u => min (p u) v :=
      (hmin hlip hp fun q hq => h.trans (hP q hq)).mono fun u hu => (min_eq_left hu).symm
    refine ⟨hae, sub_eq_zero.1 (abs_nonpos_iff.1 ((hlip _ _ hp
      ((hp.min_const hv.1).mono hv.2.le)).trans_eq (mul_eq_zero_of_right C ?_))), ?_⟩
    · rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact integral_eq_zero_of_ae (hae.mono fun u hu => by simp [← hu])
    · rw [← isingEntropy_congr_ae hae, EReal.coe_sub]
      exact (EReal.le_sub_iff_add_le (by simp) (by simp)).2 (by rwa [add_comm])
  obtain ⟨h1, h2, h3⟩ := key hp h
  obtain ⟨h1', h2', h3'⟩ := key hp' h'
  have hm := hp.min_const hv.1
  have hm' := hp'.min_const hv.1
  refine h1.trans ((ae_eq_of_monotoneOn_of_map_eq hm.aemeasurable hm'.aemeasurable
    (ae_restrict_mem measurableSet_Ioo) hm.monotoneOn hm'.monotoneOn
      (of_not_not fun hne => ?_)).trans h1'.symm)
  obtain ⟨q, hq, hlaw⟩ := hm.exists_map_eq_add hm' (a := 1 / 2) (b := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  have h4 := isingEntropy_lt_of_map_eq hv.2 one_half_pos one_half_pos hq hm hm' hlaw hne h3 h3'
  have h5 := hV q _ _ (hq.mono hv.2.le) (hm.mono hv.2.le) (hm'.mono hv.2.le) hlaw
  have h6 := (hP q (hq.mono hv.2.le)).trans_lt (EReal.add_lt_add_left_coe h4 _)
  rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at h6
  linarith

end SpinGlasses
