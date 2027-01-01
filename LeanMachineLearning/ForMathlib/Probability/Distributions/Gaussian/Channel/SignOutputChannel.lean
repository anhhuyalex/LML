/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.OutputChannel
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.RegularOutputChannel
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.UniformOn
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.BinaryEntropySqrt
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhCritical
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GarbledOutputChannel
import LeanMachineLearning.ForMathlib.Probability.UniformOn

/-!
# The observation of a random sign

Let `f y s` be the density of an observation `y` with the input `s`, and let `h` be a function of
the observation with values in `[-1, 1]`. Instead of `y` only a random sign `u` is recorded, which
has the density `1 + δ u h y` with respect to the uniform law on the signs. So the sign has the
density `1 + δ u k s`, where `k s = ∫ h y f y s dν(y)` is the mean of `h` for the input `s`. For
small `δ` the sign contains little information. Its free entropy is the mean of
`log 2 - H ((1 + δ E[k]) / 2)`, where `H` is the binary entropy and `E[k]` is the mean of `k` given
the known part of the input. This is `δ ^ 2 E[k] ^ 2 / 2` up to terms of the order `δ ^ 4`.

So a few observations of this kind show how well the mean of `h` can be predicted.

## Main results

* `ProbabilityTheory.IsRegularOutputChannel.sign`: the channel is regular.
* `ProbabilityTheory.outputFreeEntropy_sign`: its free entropy.
* `ProbabilityTheory.abs_outputFreeEntropy_sign_sub_le`: the free entropy for a small bias `δ`.

## References

No source found for this channel. The use of a small number of additional observations for the
computation of the optimal generalization error is from J. Barbier, F. Krzakala, N. Macris,
L. Miolane and L. Zdeborová, *Optimal errors and phase transitions in high-dimensional generalized
linear models*, PNAS (2019), arXiv:1708.03395, Section 5.1.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f : Y → ℝ → ℝ} {C m M h : Y → ℝ}
  {k : ℝ → ℝ} {δ : ℝ}

/-- A multiple of a sign and a number in `[-1, 1]` is at most `|δ|`. -/
private theorem one_add_mem_Icc (u : ℤˣ) {x : ℝ} (hx : |x| ≤ 1) :
    1 + δ * ((u : ℤ) : ℝ) * x ∈ Icc (1 - |δ|) (1 + |δ|) := by
  have h : |δ * ((u : ℤ) : ℝ) * x| ≤ |δ| := by
    rw [abs_mul, abs_mul, abs_unit_intCast, mul_one]
    exact mul_le_of_le_one_right (abs_nonneg δ) hx
  exact ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩

/-- **The observation of a random sign is a regular channel.** The sign `u` has the density
`1 + δ u h y` given the observation `y` of a regular channel, where `|h| ≤ 1` and `|δ| < 1`. -/
theorem IsRegularOutputChannel.sign [SFinite ν] (hf : IsRegularOutputChannel ν f C m M)
    (hh : Measurable h) (hh1 : ∀ y, |h y| ≤ 1) (hδ : |δ| < 1) :
    IsRegularOutputChannel (uniformOn (univ : Set ℤˣ))
      (fun u s => 1 + δ * ((u : ℤ) : ℝ) * ∫ y, h y * f y s ∂ν)
      (fun _ => (1 + |δ|) / (1 - |δ|) * ∫ y, C y * M y ∂ν) (fun _ => 1 - |δ|) fun _ => 1 + |δ| := by
  have hg : Measurable (Function.uncurry fun (u : ℤˣ) y => 1 + δ * ((u : ℤ) : ℝ) * h y) :=
    measurable_from_prod_countable_right fun u =>
      (by fun_prop : Measurable fun y => 1 + δ * ((u : ℤ) : ℝ) * h y)
  have h1 := hf.garble (ρ := uniformOn (univ : Set ℤˣ)) hg (sub_pos.2 hδ)
    (fun u y => one_add_mem_Icc u (hh1 y)) fun y => by
      rw [integral_units_uniformOn_eq]
      simp
      ring
  convert h1 using 3 with u s
  have hi : Integrable (fun y => h y * f y s) ν :=
    (hf.integrable_density s).bdd_mul (c := 1) hh.aestronglyMeasurable (.of_forall hh1)
  simp only [add_mul, one_mul, mul_assoc]
  rw [integral_add (hf.integrable_density s) ((hi.const_mul _).const_mul _), hf.integral_eq_one,
    integral_const_mul, integral_const_mul]

/-- **The free entropy of the observation of a sign** with the density `1 + δ u k s`, where
`|k| ≤ 1` and `|δ| ≤ 1`. It is the mean of `log 2 - H ((1 + δ E[k]) / 2)`, where `H` is the binary
entropy and `E[k]` is the mean of `k` given the known part of the input. -/
theorem outputFreeEntropy_sign (hk : Measurable k) (hk1 : ∀ s, |k s| ≤ 1) (δ c q : ℝ) :
    outputFreeEntropy (uniformOn (univ : Set ℤˣ)) (fun u s => 1 + δ * ((u : ℤ) : ℝ) * k s) c q =
      splitIntegral (fun t => log 2 - binEntropy ((1 + δ * t) / 2)) k (gaussianReal 0 q.toNNReal)
        (gaussianReal 0 (c - q).toNNReal) := by
  have hi (v : ℝ) : Integrable (fun w => k (v + w)) (gaussianReal 0 (c - q).toNNReal) :=
    .of_bound (hk.comp (measurable_const_add v)).aestronglyMeasurable 1 (.of_forall fun w => hk1 _)
  have hm : Measurable fun v => ∫ w, k (v + w) ∂gaussianReal 0 (c - q).toNNReal :=
    measurable_integral_comp_add hk
  have hK (v : ℝ) : |∫ w, k (v + w) ∂gaussianReal 0 (c - q).toNNReal| ≤ 1 := by
    rw [← norm_eq_abs]
    exact norm_integral_le_of_ae_norm_le (.of_forall fun w => hk1 (v + w))
  have hint (u : ℤˣ) : Integrable (fun v =>
      (1 + δ * ((u : ℤ) : ℝ) * ∫ w, k (v + w) ∂gaussianReal 0 (c - q).toNNReal) *
        log (1 + δ * ((u : ℤ) : ℝ) * ∫ w, k (v + w) ∂gaussianReal 0 (c - q).toNNReal))
      (gaussianReal 0 q.toNNReal) :=
    continuous_mul_log.continuousOn.integrable_comp_of_isCompact isCompact_Icc
      (by fun_prop : Measurable _).aestronglyMeasurable
      (.of_forall fun v => one_add_mem_Icc u (hK v))
  have hs (u : ℤˣ) (v : ℝ) :
      ∫ w, (1 + δ * ((u : ℤ) : ℝ) * k (v + w)) ∂gaussianReal 0 (c - q).toNNReal =
        1 + δ * ((u : ℤ) : ℝ) * ∫ w, k (v + w) ∂gaussianReal 0 (c - q).toNNReal := by
    rw [integral_add (integrable_const _) ((hi v).const_mul _), integral_const_mul]
    simp
  simp only [outputFreeEntropy_def, splitIntegral_def, hs]
  rw [integral_units_uniformOn_eq, ← integral_add (hint 1) (hint (-1)), ← integral_smul]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [binEntropy_one_add_div_two, smul_eq_mul, Units.val_one, Int.cast_one, mul_one,
    Units.val_neg, Int.cast_neg, mul_neg, neg_mul, ← sub_eq_add_neg]
  ring

/-- **The free entropy of the observation of a weak sign** is half the mean square of the
conditional mean of `δ k`, up to an error of the order `δ ^ 4`. -/
theorem abs_outputFreeEntropy_sign_sub_le (hk : Measurable k) (hk1 : ∀ s, |k s| ≤ 1)
    (hδ : |δ| ≤ 1 / 2) (c q : ℝ) :
    |outputFreeEntropy (uniformOn (univ : Set ℤˣ)) (fun u s => 1 + δ * ((u : ℤ) : ℝ) * k s) c q -
      δ ^ 2 / 2 * splitIntegral (fun t => t ^ 2) k (gaussianReal 0 q.toNNReal)
        (gaussianReal 0 (c - q).toNNReal)| ≤ 3 * δ ^ 4 := by
  rw [outputFreeEntropy_sign hk hk1, splitIntegral_def, splitIntegral_def]
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℝ, K = fun v => ∫ w, k (v + w) ∂gaussianReal 0 (c - q).toNNReal :=
    ⟨_, rfl⟩
  have hKm : Measurable K := hK ▸ measurable_integral_comp_add hk
  have hK1 (v : ℝ) : |K v| ≤ 1 := by
    rw [hK, ← norm_eq_abs]
    exact norm_integral_le_of_ae_norm_le (.of_forall fun w => hk1 (v + w))
  have hKv (v : ℝ) : ∫ w, k (v + w) ∂gaussianReal 0 (c - q).toNNReal = K v := by rw [hK]
  have hδK (v : ℝ) : |δ * K v| ≤ |δ| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg δ) (hK1 v)
  simp only [hKv]
  have h1 : Integrable (fun v => log 2 - binEntropy ((1 + δ * K v) / 2))
      (gaussianReal 0 q.toNNReal) := by
    refine .of_bound (by fun_prop : Measurable _).aestronglyMeasurable (log 2)
      (.of_forall fun v => ?_)
    have h := abs_le.1 ((hδK v).trans hδ)
    rw [norm_eq_abs, abs_of_nonneg (sub_nonneg.2 binEntropy_le_log_two)]
    exact sub_le_self _ (binEntropy_nonneg (by linarith) (by linarith))
  have h2 : Integrable (fun v => K v ^ 2) (gaussianReal 0 q.toNNReal) :=
    .of_bound (hKm.pow_const 2).aestronglyMeasurable 1 (.of_forall fun v => by
      rw [norm_pow, norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hK1 v))
  rw [← integral_const_mul, ← integral_sub h1 (h2.const_mul _), ← norm_eq_abs]
  refine norm_integral_le_of_ae_norm_le (.of_forall fun v => ?_)
  rw [norm_eq_abs, show log 2 - binEntropy ((1 + δ * K v) / 2) - δ ^ 2 / 2 * K v ^ 2 =
    -(binEntropy ((1 + δ * K v) / 2) - (log 2 - (δ * K v) ^ 2 / 2)) by ring, abs_neg]
  refine (abs_binEntropy_half_add_sub_le ((hδK v).trans hδ)).trans
    (mul_le_mul_of_nonneg_left ?_ zero_le_three)
  calc (δ * K v) ^ 4 = |δ * K v| ^ 4 := ((by decide : Even 4).pow_abs _).symm
    _ ≤ |δ| ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (hδK v) 4
    _ = δ ^ 4 := (by decide : Even 4).pow_abs _

end ProbabilityTheory
