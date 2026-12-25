/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.Optimization.Renormalization.FeatureKernelConcentrationLipschitz
public import LeanMachineLearning.Optimization.Renormalization.LinearReadoutPosterior
public import TauCeti.MeasureTheory.Integral.PosSemidef

/-!
# The leading finite width correction for a deep Bayesian network with a linear readout

The hidden layers are those of a fully connected network of any depth with a Lipschitz activation,
for instance the ReLU, and Gaussian weights and biases. The outputs have the Gaussian prior whose
covariance is the feature kernel of the last hidden layer, and the likelihood is Gaussian. The
posterior mean of an observable of the hidden layers is its prior mean plus its prior covariance
with the linearised log evidence, up to `C a / m`, where `a` bounds its standard deviation and all
widths are at least `m`. This is the leading term of Conjecture 8.3.1 of Zavatone-Veth's thesis,
with a rate.

## Main results

* `Renormalization.exists_integral_norm_featureKernel_sub_pow_four_le`: the kernel moment bound in
  operator norm.
* `Renormalization.exists_abs_posteriorMean_deep_sub_le`: the expansion.

## References

* J. A. Zavatone-Veth, *Exactly solvable models of neural networks*, PhD thesis, Harvard
  University, 2024, Chapter 8. No source found for the rate.
-/

public section

open Matrix MeasureTheory ProbabilityTheory Real Filter NeuralNetwork
open Matrix (normalizedGram)
open scoped Matrix.Norms.L2Operator MatrixOrder NNReal Topology

namespace Renormalization

variable {A κ : Type*} [Fintype A] [DecidableEq A] [Fintype κ] {φ : ℝ → ℝ} {L : ℝ≥0}
  (p : InitHyperparams) {k : ℕ → Matrix A A ℝ}

private lemma norm_pow_four_le_card_mul_sum (M : Matrix A A ℝ) :
    ‖M‖ ^ 4 ≤ Fintype.card (A × A) * ∑ q : A × A, M q.1 q.2 ^ 4 := by
  have h2 : ‖M‖ ^ 2 ≤ ∑ q : A × A, M q.1 q.2 ^ 2 := by
    have h := l2_opNorm_le_frobenius_norm M
    have e : (open scoped Matrix.Norms.Frobenius in ‖M‖) = √(∑ q : A × A, M q.1 q.2 ^ 2) := by
      rw [frobenius_norm_def, Real.sqrt_eq_rpow, Fintype.sum_prod_type]
      simp [sq_abs]
    rw [e] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq
      (sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun q : A × A => M q.1 q.2 ^ 2)
  rw [Finset.card_univ] at h
  simp only [← pow_mul] at h
  refine le_trans ?_ h
  have h4 := pow_le_pow_left₀ (sq_nonneg _) h2 2
  rwa [← pow_mul] at h4

/-- The infinite width kernel is positive semidefinite at every depth. -/
private lemma posSemidef_infiniteKernel (hφ : LipschitzWith L φ)
    (hk : ∀ ℓ a b, k (ℓ + 1) a b = ∫ h, φ (h a) * φ (h b) ∂multivariateGaussian 0
      (Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * k ℓ a b))
    (h0 : (k 0).PosSemidef) : ∀ ℓ, (k ℓ).PosSemidef
  | 0 => h0
  | ℓ + 1 => by
    have h := TauCeti.posSemidef_integral_mul_star (φ := fun a (h : EuclideanSpace ℝ A) => φ (h a))
      (μ := multivariateGaussian 0
        (Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * k ℓ a b))
      fun a => hφ.memLp_comp_apply_multivariateGaussian _ a (by simp)
    refine (congrArg Matrix.PosSemidef ?_).mp h
    ext a b
    simp [hk ℓ a b]

/-- The fourth moment of the operator norm error of the output covariance is `O(1 / m²)`. -/
theorem exists_integral_norm_featureKernel_sub_pow_four_le (hφ : LipschitzWith L φ)
    (hk : ∀ ℓ a b, k (ℓ + 1) a b = ∫ h, φ (h a) * φ (h b) ∂multivariateGaussian 0
      (Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * k ℓ a b)) (ℓ : ℕ)
    (hpd : ∀ j < ℓ, (Matrix.of fun a b =>
      (p.biasVariance : ℝ) + p.weightVariance * k j a b).PosDef) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ → ℕ) (D : A → Fin (n 0) → ℝ), normalizedGram D = k 0 →
      ∀ m : ℕ, 0 < m → (∀ j, m ≤ n j) →
        Integrable (fun θ => ‖(Matrix.of fun a b =>
            (p.biasVariance : ℝ) + p.weightVariance * normalizedGram θ a b) -
          (Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * k ℓ a b)‖ ^ 4)
          (featureLaw φ p n D ℓ) ∧
        ∫ θ, ‖(Matrix.of fun a b =>
            (p.biasVariance : ℝ) + p.weightVariance * normalizedGram θ a b) -
          (Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * k ℓ a b)‖ ^ 4
          ∂featureLaw φ p n D ℓ ≤ (K / m) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_integral_featureKernel_sub_pow_four_le_of_lipschitzWith p hφ hk ℓ hpd
  set N : ℝ := (Fintype.card (A × A) : ℝ)
  set w : ℝ := (p.weightVariance : ℝ)
  refine ⟨w ^ 2 * N * √C, by positivity, fun n D hD m hm hmn => ?_⟩
  set δ := fun θ : A → Fin (n ℓ) → ℝ =>
    (Matrix.of fun a b => (p.biasVariance : ℝ) + w * normalizedGram θ a b) -
      (Matrix.of fun a b => (p.biasVariance : ℝ) + w * k ℓ a b) with hδ
  have hb : ∀ θ, ‖δ θ‖ ^ 4 ≤
      N * w ^ 4 * ∑ q : A × A, (normalizedGram θ q.1 q.2 - k ℓ q.1 q.2) ^ 4 := fun θ => by
    refine (norm_pow_four_le_card_mul_sum _).trans_eq ?_
    rw [mul_assoc, Finset.mul_sum (a := w ^ 4)]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    change ((p.biasVariance : ℝ) + w * normalizedGram θ q.1 q.2 -
      ((p.biasVariance : ℝ) + w * k ℓ q.1 q.2)) ^ 4 = _
    ring
  have hi : ∀ q : A × A, Integrable (fun θ => (normalizedGram θ q.1 q.2 - k ℓ q.1 q.2) ^ 4)
      (featureLaw φ p n D ℓ) := fun q => (hC n D hD m hm hmn q.1 q.2).1
  have hsum := (integrable_finsetSum Finset.univ fun q _ => hi q).const_mul (N * w ^ 4)
  have hδm : StronglyMeasurable δ := by
    have h : StronglyMeasurable fun θ : A → Fin (n ℓ) → ℝ => fun a b =>
        (p.biasVariance : ℝ) + w * normalizedGram θ a b :=
      (Measurable.of_eval fun a => Measurable.of_eval fun b =>
        ((measurable_normalizedGram_apply a b).const_mul w).const_add _).stronglyMeasurable
    exact ((show Continuous fun f : A → A → ℝ => Matrix.of f from
      continuous_id).comp_stronglyMeasurable h).sub stronglyMeasurable_const
  have hint : Integrable (fun θ => ‖δ θ‖ ^ 4) (featureLaw φ p n D ℓ) :=
    hsum.mono' (hδm.norm.pow 4).aestronglyMeasurable (.of_forall fun θ => by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact hb θ)
  refine ⟨hint, (integral_mono hint hsum hb).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun q _ => hi q]
  have h : ∑ q : A × A, ∫ θ, (normalizedGram θ q.1 q.2 - k ℓ q.1 q.2) ^ 4
      ∂featureLaw φ p n D ℓ ≤ N * (C / m ^ 2) :=
    (Finset.sum_le_card_nsmul _ _ (C / m ^ 2) fun q _ =>
      (hC n D hD m hm hmn q.1 q.2).2).trans_eq (by rw [nsmul_eq_mul]; rfl)
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [div_pow, mul_pow, sq_sqrt hC0]
  ring

/-- **The leading finite width correction for a deep network** (thesis Conjecture 8.3.1). The
posterior mean of `O` is its prior mean plus its prior covariance with the linearised log evidence
of the output covariance `S θ`, up to `C a / m`. -/
theorem exists_abs_posteriorMean_deep_sub_le (hφ : LipschitzWith L φ)
    (hk : ∀ ℓ a b, k (ℓ + 1) a b = ∫ h, φ (h a) * φ (h b) ∂multivariateGaussian 0
      (Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * k ℓ a b)) (ℓ : ℕ)
    (hpd : ∀ j < ℓ, (Matrix.of fun a b =>
      (p.biasVariance : ℝ) + p.weightVariance * k j a b).PosDef)
    {β : ℝ} (hβ : 0 ≤ β) (Y : Matrix κ A ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m₀ : ℕ, ∀ (n : ℕ → ℕ) (D : A → Fin (n 0) → ℝ), normalizedGram D = k 0 →
      ∀ m : ℕ, m₀ ≤ m → (∀ j, m ≤ n j) → ∀ (O : (A → Fin (n ℓ) → ℝ) → ℝ) (a : ℝ), 0 ≤ a →
        MemLp O 2 (featureLaw φ p n D ℓ) →
        ∫ θ, (O θ - ∫ x, O x ∂featureLaw φ p n D ℓ) ^ 2 ∂featureLaw φ p n D ℓ ≤ a ^ 2 →
        let μ := featureLaw φ p n D ℓ
        let S := fun θ : A → Fin (n ℓ) → ℝ => Matrix.of fun a b =>
          (p.biasVariance : ℝ) + p.weightVariance * normalizedGram θ a b
        let S₀ := Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * k ℓ a b
        let T := fun x : Matrix A A ℝ =>
          -((Fintype.card κ : ℝ) / 2) * (β * trace ((1 + β • S₀)⁻¹ * x)) +
            β / 2 * (β * trace ((1 + β • S₀)⁻¹ * x * (1 + β • S₀)⁻¹ * (Yᵀ * Y)))
        |∫ θ, O θ ∂μ.tilted (fun θ => -((Fintype.card κ : ℝ) / 2) * Real.log (det (1 + β • S θ)) -
              β / 2 * trace ((1 + β • S θ)⁻¹ * (Yᵀ * Y))) - ∫ θ, O θ ∂μ -
          (∫ θ, O θ * T (S θ - S₀) ∂μ - (∫ θ, O θ ∂μ) * ∫ θ, T (S θ - S₀) ∂μ)| ≤
          C * a / m := by
  obtain ⟨K, hK0, hK⟩ := exists_integral_norm_featureKernel_sub_pow_four_le p hφ hk ℓ hpd
  set S₀ := Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * k ℓ a b with hS₀def
  set T : Matrix A A ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (-((Fintype.card κ : ℝ) / 2 * β) • (traceLinearMap A ℝ ℝ ∘ₗ
        LinearMap.mulLeft ℝ (1 + β • S₀)⁻¹) +
      (β / 2 * β) • (traceLinearMap A ℝ ℝ ∘ₗ LinearMap.mulRight ℝ
        ((1 + β • S₀)⁻¹ * (Yᵀ * Y)) ∘ₗ LinearMap.mulLeft ℝ (1 + β • S₀)⁻¹)) with hT
  have hTa : ∀ x, T x = -((Fintype.card κ : ℝ) / 2) * (β * trace ((1 + β • S₀)⁻¹ * x)) +
      β / 2 * (β * trace ((1 + β • S₀)⁻¹ * x * (1 + β • S₀)⁻¹ * (Yᵀ * Y))) := fun x => by
    simp only [hT, LinearMap.coe_toContinuousLinearMap', LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, traceLinearMap_apply, smul_eq_mul, Matrix.mul_assoc]
    ring
  set M : ℝ := Fintype.card A * β ^ 2 * (Fintype.card κ / 2 + β / 2 * ‖Yᵀ * Y‖) with hM
  set c : ℝ := -(-((Fintype.card κ : ℝ) / 2) * Real.log (det (1 + β • S₀)) -
    β / 2 * trace ((1 + β • S₀)⁻¹ * (Yᵀ * Y))) with hc
  set C : ℝ := (exp c + 2) * (1 + (‖T‖ + M) ^ 2) + (‖T‖ + M) + M with hC
  have hM0 : 0 ≤ M := by positivity
  have hC0 : 0 ≤ C := by positivity
  have hlim : Tendsto (fun m : ℕ => ‖T‖ * √(K / m) + C * (K / m)) atTop (𝓝 0) := by
    have h := tendsto_const_div_atTop_nhds_zero_nat K
    simpa using (h.sqrt.const_mul ‖T‖).add (h.const_mul C)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hlim.eventually_le_const (u := 1 / 2) (by norm_num))
  refine ⟨2 * K * (C + ‖T‖ ^ 2 + ‖T‖ * C * √K), by positivity, max m₀ 1,
    fun n D hD m hm hmn O a ha hO hvar => ?_⟩
  have hm1 : 0 < m := (le_max_right m₀ 1).trans hm
  have := isProbabilityMeasure_featureLaw p n D hφ.continuous.measurable ℓ
  obtain ⟨h4, hmom⟩ := hK n D hD m hm1 hmn
  have hS₀ : S₀.PosSemidef := posSemidef_bias_add_weight p
    (posSemidef_infiniteKernel p hφ hk (hD ▸ Matrix.normalizedGram_posSemidef D) ℓ)
  have hSm : StronglyMeasurable fun θ : A → Fin (n ℓ) → ℝ => Matrix.of fun a b =>
      (p.biasVariance : ℝ) + p.weightVariance * normalizedGram θ a b :=
    (show Continuous fun f : A → A → ℝ => Matrix.of f from continuous_id).comp_stronglyMeasurable
      (Measurable.of_eval fun a => Measurable.of_eval fun b =>
        ((measurable_normalizedGram_apply a b).const_mul _).const_add _).stronglyMeasurable
  have key := abs_posteriorMean_sub_sub_covariance_le (μ := featureLaw φ p n D ℓ)
    (fun θ => posSemidef_bias_add_weight p (Matrix.normalizedGram_posSemidef θ)) hS₀
    hSm.aestronglyMeasurable hβ Y ha (ε := K / m) (by positivity) h4 hmom hO hvar hM hc hC
    (hm₀ m ((le_max_left _ _).trans hm))
  intro μ S _ T'
  have hT' : ∀ x, T' x = T x := fun x => (hTa x).symm
  simp only [hT']
  refine key.trans ?_
  have hle : K / m ≤ K := div_le_self hK0 (by exact_mod_cast hm1)
  have h : C + ‖T‖ ^ 2 + ‖T‖ * C * √(K / m) ≤ C + ‖T‖ ^ 2 + ‖T‖ * C * √K := by
    gcongr
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

end Renormalization
