/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikePhaseTransition
public import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Mutual information of the spike-Wigner model

The observation of the spike-Wigner model is an additive Gaussian channel for the signal
`(xᵢ xⱼ / √N)`, `i ≤ j`. So its mean free entropy is the channel free entropy, and the limit of the
free entropy gives the limit of the mutual information per variable.

## Main results

* `ProbabilityTheory.gaussianChannelFreeEntropy_spikeWigner`: the channel free entropy is
  `𝔼 log Z_B`.
* `ProbabilityTheory.tendsto_gaussianChannelMutualInfo_spikeWigner`:
  `I / N → lam (𝔼 x²)² / 4 - sup_m f_RS(m)`.

## References

* L. Zdeborová and F. Krzakala, *Statistical physics of inference*, equations (12.101)-(12.103).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open scoped NNReal Matrix

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ}

omit [IsProbabilityMeasure μ] in
private theorem measurable_toLp_spikeWignerSignal (lam : ℝ) :
    Measurable fun x : ι → ℝ => WithLp.toLp 2 (spikeWignerSignal lam x) := by
  refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun p => ?_)
  simp only [spikeWignerSignal_def]
  fun_prop

/-- The law of the rank-one signal of a bounded prior has a second moment. -/
private theorem memLp_two_id_map_spikeWignerSignal (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (lam : ℝ) :
    MemLp id 2 ((Measure.pi fun _ : ι => μ).map fun x =>
      WithLp.toLp 2 (spikeWignerSignal lam x)) := by
  have hm := measurable_toLp_spikeWignerSignal (ι := ι) lam
  refine (memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).2 ?_
  refine MemLp.of_eval_piLp fun p => ?_
  refine MemLp.of_bound ?_ (√(lam / Fintype.card ι) * R * R) ?_
  · exact ((measurable_pi_apply p).comp ((WithLp.measurable_ofLp 2 _).comp hm)).aestronglyMeasurable
  have h : ∀ᵐ x ∂Measure.pi fun _ : ι => μ, ∀ i, |x i| ≤ R := ae_all_iff.2 fun i =>
    (measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae hμ
  filter_upwards [h] with x hx
  have hR : 0 ≤ R := (abs_nonneg _).trans (hx p.val.1)
  change ‖spikeWignerSignal lam x p‖ ≤ _
  rw [spikeWignerSignal_def, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hx _) (sqrt_nonneg _)) (hx _) (abs_nonneg _)
    (by positivity)

omit [IsProbabilityMeasure μ] in
/-- The channel partition function at the observation `s x* + ξ / √lam` is `Z_B`. -/
private theorem gaussianChannelZ_spikeWigner {lam : ℝ} (hlam : 0 < lam) (x₀ : ι → ℝ)
    (ξ : SymPairs ι → ℝ) :
    gaussianChannelZ ((Measure.pi fun _ : ι => μ).map fun x =>
        WithLp.toLp 2 (spikeWignerSignal 1 x)) lam
      (WithLp.toLp 2 (spikeWignerSignal 1 x₀) + (√lam)⁻¹ • WithLp.toLp 2 ξ) =
      spikeWignerZ μ lam x₀ ξ := by
  have hsig (x : ι → ℝ) (p : SymPairs ι) :
      spikeWignerSignal lam x p = √lam * spikeWignerSignal 1 x p := by
    rw [spikeWignerSignal_def, spikeWignerSignal_def, div_eq_mul_one_div, sqrt_mul hlam.le]
    ring
  rw [gaussianChannelZ_def, spikeWignerZ_def,
    integral_map (measurable_toLp_spikeWignerSignal 1).aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (ae_of_all _ fun x => congrArg exp ?_)
  have hs : √lam ≠ 0 := (sqrt_pos.2 hlam).ne'
  rw [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, mul_sum, mul_sum, sum_div,
    ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [hsig, RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h2 : lam = √lam ^ 2 := (sq_sqrt hlam.le).symm
  conv_lhs => rw [h2, sqrt_sq (sqrt_nonneg _)]
  conv_rhs => rw [h2, sqrt_sq (sqrt_nonneg _)]
  field_simp

/-- **The spike-Wigner model as a Gaussian channel** (Zdeborová, (12.101)): the free entropy of the
channel with input `(x*ᵢ x*ⱼ / √N)`, `i ≤ j`, at signal-to-noise ratio `lam` is `𝔼 log Z_B`. -/
theorem gaussianChannelFreeEntropy_spikeWigner (hμ : ∀ᵐ x ∂μ, |x| ≤ R) {lam : ℝ}
    (hlam : 0 < lam) :
    gaussianChannelFreeEntropy ((Measure.pi fun _ : ι => μ).map fun x =>
        WithLp.toLp 2 (spikeWignerSignal 1 x)) lam =
      ∫ x₀, ∫ ξ, log (spikeWignerZ μ lam x₀ ξ) ∂Measure.pi (fun _ : SymPairs ι => gaussianReal 0 1)
        ∂Measure.pi (fun _ : ι => μ) := by
  set s := fun x : ι → ℝ => WithLp.toLp 2 (spikeWignerSignal 1 x) with hs
  set ν := (Measure.pi fun _ : ι => μ).map s with hν
  have hsm : Measurable s := measurable_toLp_spikeWignerSignal 1
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hsm.aemeasurable).2
    inferInstance
  have hγ : multivariateGaussian 0 (lam⁻¹ • (1 : Matrix (SymPairs ι) (SymPairs ι) ℝ)) =
      (stdGaussian (EuclideanSpace ℝ (SymPairs ι))).map fun z => (√lam)⁻¹ • z := by
    have h := TauCeti.Probability.map_add_smul_multivariateGaussian (ι := SymPairs ι) 0
      Matrix.PosSemidef.one 0 (√lam)⁻¹
    simpa [multivariateGaussian_zero_one, inv_pow, sq_sqrt hlam.le] using h.symm
  have hint := integrable_log_gaussianChannelZ ν (inv_pos.2 hlam)
    (memLp_two_id_map_spikeWignerSignal hμ 1)
  rw [inv_inv] at hint
  have hZ : Measurable (gaussianChannelZ ν lam) := by
    simpa only [inv_inv] using measurable_gaussianChannelZ ν (inv_pos.2 hlam)
  rw [gaussianChannelFreeEntropy_def, integral_conv hint, hν,
    integral_map hsm.aemeasurable]
  · refine integral_congr_ae (ae_of_all _ fun x₀ => ?_)
    simp only []
    rw [hγ, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop)]
    · refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      simp only [Function.comp_apply, hs]
      rw [gaussianChannelZ_spikeWigner hlam]
    · exact (Real.measurable_log.comp (hZ.comp (by fun_prop))).aestronglyMeasurable
  · exact (StronglyMeasurable.integral_prod_right (f := fun a b => log (gaussianChannelZ ν lam
      (a + b))) (Measurable.stronglyMeasurable (by fun_prop))).aestronglyMeasurable

/-- The second mixed moments of the coordinates of a product measure. -/
private theorem integral_sq_mul_sq_pi (i j : ι) :
    ∫ x, x i ^ 2 * x j ^ 2 ∂Measure.pi (fun _ : ι => μ) = (∫ x, x ^ 2 ∂μ) ^ 2 +
      if i = j then (∫ x, x ^ 4 ∂μ) - (∫ x, x ^ 2 ∂μ) ^ 2 else 0 := by
  split_ifs with hij
  · subst hij
    simp only [← pow_add]
    rw [integral_comp_eval (μ := fun _ : ι => μ) (i := i) (f := fun a => a ^ (2 + 2))
      (by fun_prop)]
    ring
  have h := (iIndepFun_pi (μ := fun _ : ι => μ) (X := fun _ (a : ℝ) => a ^ 2)
    fun _ => by fun_prop).indepFun hij
  rw [add_zero, sq (∫ x, x ^ 2 ∂μ)]
  refine (h.integral_fun_mul_eq_mul_integral (Measurable.aestronglyMeasurable (by fun_prop))
    (Measurable.aestronglyMeasurable (by fun_prop))).trans ?_
  congr 1 <;> exact integral_comp_eval (μ := fun _ : ι => μ) (f := fun a => a ^ 2) (by fun_prop)

/-- The mean squared norm of the rank-one signal. -/
theorem integral_norm_sq_map_spikeWignerSignal [Nonempty ι] (hμ : ∀ᵐ x ∂μ, |x| ≤ R) :
    ∫ y, ‖y‖ ^ 2 ∂(Measure.pi fun _ : ι => μ).map (fun x =>
        WithLp.toLp 2 (spikeWignerSignal 1 x)) =
      Fintype.card ι * (∫ x, x ^ 2 ∂μ) ^ 2 / 2 +
        ((∫ x, x ^ 4 ∂μ) - (∫ x, x ^ 2 ∂μ) ^ 2 / 2) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hint (k : ℕ) (i : ι) (j : ι) :
      Integrable (fun x : ι → ℝ => x i ^ k * x j ^ k) (Measure.pi fun _ : ι => μ) := by
    have h : ∀ᵐ x ∂Measure.pi fun _ : ι => μ, ∀ i, |x i| ≤ R := ae_all_iff.2 fun i =>
      (measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae hμ
    refine Integrable.of_bound (by fun_prop) (R ^ k * R ^ k) (h.mono fun x hx => ?_)
    have hR : 0 ≤ R := (abs_nonneg _).trans (hx i)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hx i) k)
      (pow_le_pow_left₀ (abs_nonneg _) (hx j) k) (by positivity) (by positivity)
  set E := fun i j : ι => ∫ x, x i ^ 2 * x j ^ 2 ∂Measure.pi fun _ : ι => μ with hE
  have hsum : ∫ y, ‖y‖ ^ 2 ∂(Measure.pi fun _ : ι => μ).map (fun x =>
      WithLp.toLp 2 (spikeWignerSignal 1 x)) =
      (∑ p : SymPairs ι, E p.val.1 p.val.2) / Fintype.card ι := by
    rw [integral_map (measurable_toLp_spikeWignerSignal 1).aemeasurable (by fun_prop), sum_div]
    have e (x : ι → ℝ) : ‖WithLp.toLp 2 (spikeWignerSignal 1 x)‖ ^ 2 =
        ∑ p : SymPairs ι, x p.val.1 ^ 2 * x p.val.2 ^ 2 / Fintype.card ι := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine sum_congr rfl fun p _ => ?_
      change spikeWignerSignal 1 x p ^ 2 = _
      rw [spikeWignerSignal_def, mul_pow, mul_pow, sq_sqrt (by positivity)]
      ring
    simp_rw [e]
    rw [integral_finsetSum _ fun p _ => (hint 2 _ _).div_const _]
    simp_rw [integral_div, hE]
  have hE' (i j : ι) : E i j = (∫ x, x ^ 2 ∂μ) ^ 2 +
      if i = j then (∫ x, x ^ 4 ∂μ) - (∫ x, x ^ 2 ∂μ) ^ 2 else 0 :=
    integral_sq_mul_sq_pi i j
  have h2 := two_mul_sum_symPairs_eq E fun i j => by simp only [hE, mul_comm]
  have h3 : (∑ i, ∑ j, E i j) + ∑ i, E i i =
      Fintype.card ι ^ 2 * (∫ x, x ^ 2 ∂μ) ^ 2 +
        Fintype.card ι * (2 * (∫ x, x ^ 4 ∂μ) - (∫ x, x ^ 2 ∂μ) ^ 2) := by
    have hrow (i : ι) : ∑ j, E i j = Fintype.card ι * (∫ x, x ^ 2 ∂μ) ^ 2 +
        ((∫ x, x ^ 4 ∂μ) - (∫ x, x ^ 2 ∂μ) ^ 2) := by
      simp only [hE', sum_add_distrib, Fintype.sum_ite_eq, sum_const, card_univ, nsmul_eq_mul]
    have hdiag (i : ι) : E i i = ∫ x, x ^ 4 ∂μ := by rw [hE', ite_eq_left rfl]; ring
    simp only [hrow, hdiag, sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [hsum]
  field_simp
  linear_combination h2 + h3

/-- **Mutual information of the spike-Wigner model** (Zdeborová, (12.103)): for a bounded prior and
`lam > 0`, the mutual information between the rank-one signal and the observation, per variable,
tends to `lam (𝔼 x²)² / 4` minus the limit of the free entropy. -/
theorem tendsto_gaussianChannelMutualInfo_spikeWigner (hμ : ∀ᵐ x ∂μ, |x| ≤ R) {lam : ℝ}
    (hlam : 0 < lam) :
    Tendsto (fun N : ℕ => gaussianChannelMutualInfo ((Measure.pi fun _ : Fin (N + 1) => μ).map
        fun x => WithLp.toLp 2 (spikeWignerSignal 1 x)) lam / ((N + 1 : ℕ) : ℝ)) atTop
      (𝓝 (lam * (∫ x, x ^ 2 ∂μ) ^ 2 / 4 -
        sSup (spikeRSFreeEntropy μ lam '' Icc 0 (R ^ 2)))) := by
  set ρ := ∫ x, x ^ 2 ∂μ with hρ
  set κ := ∫ x, x ^ 4 ∂μ
  have h1 : Tendsto (fun N : ℕ => (κ - ρ ^ 2 / 2) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have h2 := (((tendsto_const_nhds (x := ρ ^ 2 / 2)).add h1).const_mul (lam / 2)).sub
    (tendsto_integral_log_spikeWignerZ hμ hlam.le)
  rw [show lam * ρ ^ 2 / 4 = lam / 2 * (ρ ^ 2 / 2 + 0) by ring]
  refine h2.congr' (Eventually.of_forall fun N => Eq.symm ?_)
  dsimp only
  rw [gaussianChannelMutualInfo_def, gaussianChannelFreeEntropy_spikeWigner hμ hlam,
    integral_norm_sq_map_spikeWignerSignal hμ, Fintype.card_fin, ← hρ]
  have hN : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end ProbabilityTheory
