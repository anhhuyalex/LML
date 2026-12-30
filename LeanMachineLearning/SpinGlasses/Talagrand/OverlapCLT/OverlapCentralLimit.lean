/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.SKOverlapCLTMultiIndex
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Moments.MethodOfMoments
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiSum
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Global.SKOverlapCLTGlobalGaussian
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Single.SKOverlapCLTSingleFinal
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

/-!
# The central limit theorem for the overlaps

Let `σ^r`, `r ∈ R`, be finitely many replicas of the SK model with `N + 1` spins, let `b_i = ⟨σ_i⟩`
and let `q` be the solution of the replica symmetric fixed point equation. The overlaps decompose as

`R_{r,s} - q = T_{r,s} + T_r + T_s + T`, where
`T_{r,s} = (N + 1)⁻¹ ∑ i, (σ^r_i - b_i) (σ^s_i - b_i)`,
`T_r = (N + 1)⁻¹ ∑ i, (σ^r_i - b_i) b_i` and `T = (N + 1)⁻¹ ∑ i, b_i² - q`.

If the parameters belong to a uniformly replica symmetric set, then the variables `√(N + 1) T_{r,s}`
for `r < s`, `√(N + 1) T_r` and `√(N + 1) T` converge jointly in distribution to independent
centred Gaussian variables. Hence the rescaled overlaps converge jointly to a Gaussian vector.

## Main results

* `SpinGlasses.tendsto_integral_sk_overlap_components`: the joint limit of the components.
* `SpinGlasses.tendsto_integral_sk_overlaps`: the joint limit of all overlaps of finitely many
  replicas.
* `SpinGlasses.tendsto_integral_sk_overlap`: `√(N + 1) (R₁₂ - q)` converges to `𝒩(0, v)`, with the
  variance `v` of Kusuoka and Nakajima.
* `SpinGlasses.sk_overlap_limit_variance_pos`: this variance is positive.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume I, Theorem 1.10.1.
* S. Kusuoka and S. Nakajima, arXiv:2608.23413, Theorem 1.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators Real Topology Matrix BoundedContinuousFunction

namespace SpinGlasses

/-- A product over a type of factors that depend on an exponent, where the exponent vanishes
outside a subtype, is the product over the subtype. -/
private theorem prod_dite_exponent {α : Type*} [Fintype α] {P : α → Prop} [DecidablePred P]
    (n : {a // P a} → ℕ) (F : α → ℕ → ℝ) (hF : ∀ a, F a 0 = 1) :
    ∏ a, F a (if h : P a then n ⟨a, h⟩ else 0) = ∏ a : {a // P a}, F a (n a) := by
  have h1 (a : α) : F a (if h : P a then n ⟨a, h⟩ else 0) =
      if h : P a then F a (n ⟨a, h⟩) else 1 := by split_ifs <;> simp [hF]
  simp_rw [h1, Fintype.prod_dite, prod_const_one, mul_one]

/-- A monomial in rescaled components, written with exponents on all pairs. -/
private theorem prod_scaled_components_pow {α R : Type*} [Fintype α] [Fintype R] {P : α → Prop}
    [DecidablePred P] (m : {a // P a} ⊕ (R ⊕ Unit) → ℕ) (c z : ℝ) (x : α → ℝ) (y : R → ℝ) :
    ∏ k, (Sum.elim (fun a : {a // P a} => c * x a) (Sum.elim (fun s => c * y s) fun _ => c * z) k)
        ^ m k =
      c ^ (∑ a, (if h : P a then m (.inl ⟨a, h⟩) else 0) + ∑ s, m (.inr (.inl s)) +
          m (.inr (.inr ()))) *
        ((∏ a, x a ^ (if h : P a then m (.inl ⟨a, h⟩) else 0)) * (∏ s, y s ^ m (.inr (.inl s))) *
          z ^ m (.inr (.inr ()))) := by
  simp only [pow_add, ← prod_pow_eq_pow_sum]
  rw [prod_dite_exponent (fun a => m (.inl a)) (fun a n => x a ^ n) fun a => pow_zero _,
    prod_dite_exponent (fun a => m (.inl a)) (fun _ n => c ^ n) fun a => pow_zero _]
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, mul_pow, prod_mul_distrib,
    Fintype.prod_unique, PUnit.default_eq_unit]
  ring

/-- `prod_scaled_components_pow` under two integrals. -/
private theorem integral_integral_prod_scaled_components_pow {α R G S : Type*} [Fintype α]
    [Fintype R] {P : α → Prop} [DecidablePred P] [MeasurableSpace G] [MeasurableSpace S]
    (μ : Measure G) (ν : G → Measure S) (m : {a // P a} ⊕ (R ⊕ Unit) → ℕ) (c : ℝ) (z : G → ℝ)
    (x : G → S → α → ℝ) (y : G → S → R → ℝ) :
    ∫ g, ∫ σ, ∏ k, (Sum.elim (fun a : {a // P a} => c * x g σ a)
        (Sum.elim (fun s => c * y g σ s) fun _ => c * z g) k) ^ m k ∂ν g ∂μ =
      c ^ (∑ a, (if h : P a then m (.inl ⟨a, h⟩) else 0) + ∑ s, m (.inr (.inl s)) +
          m (.inr (.inr ()))) *
        ∫ g, ∫ σ, (∏ a, x g σ a ^ (if h : P a then m (.inl ⟨a, h⟩) else 0)) *
          (∏ s, y g σ s ^ m (.inr (.inl s))) * z g ^ m (.inr (.inr ())) ∂ν g ∂μ := by
  simp_rw [← integral_const_mul, prod_scaled_components_pow]

/-- The mixed moments of the rescaled components of the overlaps converge to those of independent
Gaussian variables. This is Talagrand's Theorem 1.10.1 without its rate. -/
theorem tendsto_integral_prod_sk_overlap_components_pow {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) {β h q qhat : ℝ} (hx : (β, h, q) ∈ Θ)
    (hqhat : ∫ t, Real.tanh (β * √q * t + h) ^ 4 ∂gaussianReal 0 1 = qhat)
    {R : Type*} [Fintype R] [LinearOrder R] [Nonempty R]
    {b : (N : ℕ) → (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ}
    (hb : ∀ N g i, b N g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ)
      ∂Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
        (Real.sqrt (N + 1))⁻¹ * β *
          (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
        h * ∑ i, (a i : ℝ))
    (m : {p : R × R // p.1 < p.2} ⊕ (R ⊕ Unit) → ℕ) :
    Tendsto (fun N : ℕ => ∫ g, ∫ σ : R → Fin (N + 1) → ℤˣ, ∏ k, (Sum.elim
        (fun p => √(N + 1) * ((N + 1 : ℝ)⁻¹ *
          ∑ i, ((σ p.val.1 i : ℝ) - b N g i) * ((σ p.val.2 i : ℝ) - b N g i)))
        (Sum.elim (fun s => √(N + 1) * ((N + 1 : ℝ)⁻¹ * ∑ i, ((σ s i : ℝ) - b N g i) * b N g i))
          fun _ => √(N + 1) * ((N + 1 : ℝ)⁻¹ * ∑ i, b N g i * b N g i - q)) k) ^ m k
        ∂(Measure.pi fun _ : R => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          h * ∑ i, (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) atTop
      (𝓝 (∫ z, ∏ k, (√(Sum.elim (fun _ => skPairLimitVariance β q qhat) (Sum.elim
        (fun _ => skSingleLimitVariance β q qhat) fun _ => skGlobalLimitVariance β q qhat) k) *
          z k) ^ m k
        ∂(Measure.pi fun _ : {p : R × R // p.1 < p.2} ⊕ (R ⊕ Unit) => gaussianReal 0 1))) := by
  let kP : R × R → ℕ := fun p => if h : p.1 < p.2 then m (.inl ⟨p, h⟩) else 0
  obtain ⟨K, -, hK⟩ := sk_T_multiindex_gaussian_moment_normalized_uniform hΘ kP
    (fun s => m (.inr (.inl s))) (m (.inr (.inr ()))) fun p hp => by
      by_contra hlt
      simp [kP, hlt] at hp
  rw [← integral_tanh_pow_mul_z_sqrt_eq] at hqhat
  have hscale (N : ℕ) := integral_integral_prod_scaled_components_pow
    (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
    (fun g => Measure.pi fun _ : R => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
      (Real.sqrt (N + 1))⁻¹ * β *
        (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) + h * ∑ i, (a i : ℝ))
    m √(N + 1) (fun g => (N + 1 : ℝ)⁻¹ * ∑ i, b N g i * b N g i - q)
    (fun g σ p => (N + 1 : ℝ)⁻¹ * ∑ i, ((σ p.1 i : ℝ) - b N g i) * ((σ p.2 i : ℝ) - b N g i))
    fun g σ s => (N + 1 : ℝ)⁻¹ * ∑ i, ((σ s i : ℝ) - b N g i) * b N g i
  refine Tendsto.congr (fun N => (hscale N).symm) ?_
  obtain rfl : b = _ := by
    funext N g i
    exact hb N g i
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
    ((tendsto_const_nhds (x := K)).div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))))
  rw [Real.norm_eq_abs]
  refine le_of_eq_of_le (congrArg _ (congrArg₂ _ ?_ ?_)) (hK β h q qhat hx hqhat N _ fun _ _ => rfl)
  · rw [Real.rpow_div_two_eq_sqrt _ (by positivity), Real.rpow_natCast]
  · rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun k x => (√(Sum.elim
      (fun _ => skPairLimitVariance β q qhat) (Sum.elim (fun _ => skSingleLimitVariance β q qhat)
        fun _ => skGlobalLimitVariance β q qhat) k) * x) ^ m k)]
    simp only [kP]
    rw [prod_dite_exponent (fun a => m (.inl a))
      (fun _ n => ∫ x, (√(skPairLimitVariance β q qhat) * x) ^ n ∂gaussianReal 0 1)
        fun _ => by simp]
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique,
      PUnit.default_eq_unit, ← mul_assoc]

/-- A normalized sum of `N + 1` terms bounded by `4` is bounded by `4`. -/
private theorem abs_scaled_mean_le {N : ℕ} (q : ℝ) {x : Fin (N + 1) → ℝ} (hx : ∀ i, |x i| ≤ 4) :
    |√(N + 1) * ((N + 1 : ℝ)⁻¹ * ∑ i, x i)| ≤ √(N + 1) * (4 + |q|) := by
  have h1 : |((N + 1 : ℕ) : ℝ)⁻¹ * ∑ i, x i| ≤ 4 :=
    Finset.abs_inv_natCast_mul_sum_le (by simp) (by norm_num) fun i _ => hx i
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  push_cast at h1
  gcongr
  linarith only [h1, abs_nonneg q]

/-- The rescaled components of the overlaps are bounded for each `N`. -/
private theorem abs_scaled_components_le {R : Type*} [LT R] {N : ℕ} (q : ℝ)
    {b : Fin (N + 1) → ℝ} (hb : ∀ i, |b i| ≤ 1) (σ : R → Fin (N + 1) → ℤˣ)
    (k : {p : R × R // p.1 < p.2} ⊕ (R ⊕ Unit)) :
    |Sum.elim (fun p : {p : R × R // p.1 < p.2} => √(N + 1) * ((N + 1 : ℝ)⁻¹ *
        ∑ i, ((σ p.val.1 i : ℝ) - b i) * ((σ p.val.2 i : ℝ) - b i)))
      (Sum.elim (fun s => √(N + 1) * ((N + 1 : ℝ)⁻¹ * ∑ i, ((σ s i : ℝ) - b i) * b i))
        fun _ => √(N + 1) * ((N + 1 : ℝ)⁻¹ * ∑ i, b i * b i - q)) k| ≤ √(N + 1) * (4 + |q|) := by
  have hd (r : R) (i : Fin (N + 1)) : |(σ r i : ℝ) - b i| ≤ 2 := by
    have h1 : |((σ r i : ℤ) : ℝ)| = 1 := abs_unit_intCast _
    exact (abs_sub _ _).trans (by linarith only [h1, hb i])
  rcases k with p | s | u
  · exact abs_scaled_mean_le q fun i => by
      rw [abs_mul]
      nlinarith only [hd p.val.1 i, hd p.val.2 i, abs_nonneg ((σ p.val.1 i : ℝ) - b i),
        abs_nonneg ((σ p.val.2 i : ℝ) - b i)]
  · exact abs_scaled_mean_le q fun i => by
      rw [abs_mul]
      nlinarith only [hd s i, hb i, abs_nonneg ((σ s i : ℝ) - b i), abs_nonneg (b i)]
  · have h1 : |((N + 1 : ℕ) : ℝ)⁻¹ * ∑ i, b i * b i| ≤ 4 :=
      Finset.abs_inv_natCast_mul_sum_le (by simp) (by norm_num) fun i _ => by
        rw [abs_mul]
        nlinarith only [hb i, abs_nonneg (b i)]
    push_cast at h1
    simp only [Sum.elim_inr]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    gcongr
    exact (abs_sub _ _).trans (by gcongr)

/-- **The components of the overlaps are asymptotically independent Gaussian variables**
(Talagrand, Theorem 1.10.1). Let `b_i = ⟨σ_i⟩`. The variables
`√(N + 1) (N + 1)⁻¹ ∑ i, (σ^r_i - b_i) (σ^s_i - b_i)` for `r < s`,
`√(N + 1) (N + 1)⁻¹ ∑ i, (σ^r_i - b_i) b_i` and `√(N + 1) ((N + 1)⁻¹ ∑ i, b_i² - q)` converge
jointly in distribution to independent centred Gaussian variables of variances
`skPairLimitVariance`, `skSingleLimitVariance` and `skGlobalLimitVariance`. -/
theorem tendsto_integral_sk_overlap_components {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) {β h q qhat : ℝ} (hx : (β, h, q) ∈ Θ)
    (hqhat : ∫ t, Real.tanh (β * √q * t + h) ^ 4 ∂gaussianReal 0 1 = qhat)
    {R : Type*} [Fintype R] [LinearOrder R] [Nonempty R]
    {b : (N : ℕ) → (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ}
    (hb : ∀ N g i, b N g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ)
      ∂Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
      (Real.sqrt (N + 1))⁻¹ * β *
        (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
      h * ∑ i, (a i : ℝ))
    (f : ({p : R × R // p.1 < p.2} ⊕ (R ⊕ Unit) → ℝ) →ᵇ ℝ) :
    Tendsto (fun N : ℕ => ∫ g, ∫ σ : R → Fin (N + 1) → ℤˣ, f (Sum.elim
        (fun p => √(N + 1) * ((N + 1 : ℝ)⁻¹ *
          ∑ i, ((σ p.val.1 i : ℝ) - b N g i) * ((σ p.val.2 i : ℝ) - b N g i)))
        (Sum.elim (fun s => √(N + 1) * ((N + 1 : ℝ)⁻¹ * ∑ i, ((σ s i : ℝ) - b N g i) * b N g i))
          fun _ => √(N + 1) * ((N + 1 : ℝ)⁻¹ * ∑ i, b N g i * b N g i - q)))
        ∂(Measure.pi fun _ : R => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          h * ∑ i, (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) atTop
      (𝓝 (∫ z, f (fun k => √(Sum.elim (fun _ => skPairLimitVariance β q qhat) (Sum.elim
        (fun _ => skSingleLimitVariance β q qhat) fun _ => skGlobalLimitVariance β q qhat) k) * z k)
        ∂(Measure.pi fun _ : {p : R × R // p.1 < p.2} ⊕ (R ⊕ Unit) => gaussianReal 0 1))) := by
  have hbm (N : ℕ) (i : Fin (N + 1)) : Measurable fun g => b N g i := by
    simp only [hb]
    exact measurable_integral_count_tilted _ (fun a => by fun_prop) _
  have hb1 (N : ℕ) (g : FinPairs (N + 1) → ℝ) (i : Fin (N + 1)) : |b N g i| ≤ 1 := by
    rw [hb, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1) (.of_forall fun σ => ?_)).trans (by simp)
    rw [Real.norm_eq_abs, abs_unit_intCast]
  have hσ (N : ℕ) (r : R) (i : Fin (N + 1)) :
      Measurable fun p : (FinPairs (N + 1) → ℝ) × (R → Fin (N + 1) → ℤˣ) => (p.2 r i : ℝ) :=
    (measurable_of_finite fun σ : R → Fin (N + 1) → ℤˣ => (σ r i : ℝ)).comp measurable_snd
  have hbm' (N : ℕ) (i : Fin (N + 1)) :
      Measurable fun p : (FinPairs (N + 1) → ℝ) × (R → Fin (N + 1) → ℤˣ) => b N p.1 i :=
    (hbm N i).comp measurable_fst
  refine tendsto_integral_integral_of_tendsto_integral_prod_pow
    (fun N => Measure.measurable_pi_family fun _ =>
      measurable_count_tilted _ fun a => by fun_prop)
    (fun N => measurable_pi_iff.2 ?_) (C := fun N => √(N + 1) * (4 + |q|))
    (fun N g σ => abs_scaled_components_le q (hb1 N g) σ)
    (measurable_pi_iff.2 fun k => (measurable_pi_apply k).const_mul _).aemeasurable (fun t => ?_)
    (tendsto_integral_prod_sk_overlap_components_pow hΘ hx hqhat hb) f
  · rintro (p | s | u) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  · simpa only [mul_assoc] using integrable_exp_sum_mul_gaussianReal fun k =>
      t k * √(Sum.elim (fun _ => skPairLimitVariance β q qhat) (Sum.elim
        (fun _ => skSingleLimitVariance β q qhat) fun _ => skGlobalLimitVariance β q qhat) k)

/-- **The joint central limit theorem for the overlaps.** For finitely many replicas, the vector of
the rescaled overlaps `√(N + 1) (R_{r,s} - q)`, `r < s`, converges in distribution to
`√A z_{r,s} + √B z_r + √B z_s + √C z`, where all `z` are independent standard Gaussian variables and
`A`, `B`, `C` are the limiting variances of the pair, single and global components. -/
theorem tendsto_integral_sk_overlaps {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) {β h q qhat : ℝ} (hx : (β, h, q) ∈ Θ)
    (hqhat : ∫ t, Real.tanh (β * √q * t + h) ^ 4 ∂gaussianReal 0 1 = qhat)
    {R : Type*} [Fintype R] [LinearOrder R]
    (f : ({p : R × R // p.1 < p.2} → ℝ) →ᵇ ℝ) :
    Tendsto (fun N : ℕ => ∫ g, ∫ σ : R → Fin (N + 1) → ℤˣ, f (fun p => √(N + 1) *
          ((N + 1 : ℝ)⁻¹ * ((fun i => (σ p.val.1 i : ℝ)) ⬝ᵥ fun i => (σ p.val.2 i : ℝ)) - q))
        ∂(Measure.pi fun _ : R => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          h * ∑ i, (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) atTop
      (𝓝 (∫ z, f (fun p => √(skPairLimitVariance β q qhat) * z (.inl p) +
          √(skSingleLimitVariance β q qhat) * z (.inr (.inl p.val.1)) +
          √(skSingleLimitVariance β q qhat) * z (.inr (.inl p.val.2)) +
          √(skGlobalLimitVariance β q qhat) * z (.inr (.inr ())))
        ∂(Measure.pi fun _ : {p : R × R // p.1 < p.2} ⊕ (R ⊕ Unit) => gaussianReal 0 1))) := by
  rcases isEmpty_or_nonempty R with hR | hR
  · have h1 (y) : f y = f 0 := congrArg f (Subsingleton.elim y 0)
    simp only [h1, integral_const, probReal_univ, one_smul, tendsto_const_nhds_iff]
  refine (tendsto_integral_sk_overlap_components hΘ hx hqhat (R := R) (fun _ _ _ => rfl)
    (f.compContinuous ⟨fun y p => y (.inl p) + y (.inr (.inl p.val.1)) + y (.inr (.inl p.val.2)) +
      y (.inr (.inr ())), by fun_prop⟩)).congr fun N => ?_
  refine integral_congr_ae (.of_forall fun g => integral_congr_ae (.of_forall fun σ => ?_))
  refine congrArg f (funext fun p => ?_)
  simp only [ContinuousMap.coe_mk, Sum.elim_inl, Sum.elim_inr, dotProduct, ← mul_add]
  rw [← add_sub_assoc, ← mul_add]
  simp only [← sum_add_distrib]
  congr 4
  funext i
  ring

/-- The law of `√A z_{r,s} + √B z_r + √B z_s + √C z` for independent standard Gaussian variables is
`𝒩(0, A + 2 B + C)`. -/
private theorem map_overlap_limit {R : Type*} [Fintype R] [LinearOrder R] {A B C : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (p : {p : R × R // p.1 < p.2}) :
    (Measure.pi fun _ : {p : R × R // p.1 < p.2} ⊕ (R ⊕ Unit) => gaussianReal 0 1).map
        (fun z => √A * z (.inl p) + √B * z (.inr (.inl p.val.1)) + √B * z (.inr (.inl p.val.2)) +
          √C * z (.inr (.inr ()))) = gaussianReal 0 (A + 2 * B + C).toNNReal := by
  let a : {p : R × R // p.1 < p.2} ⊕ (R ⊕ Unit) → ℝ := Pi.single (.inl p) √A +
    Pi.single (.inr (.inl p.val.1)) √B + Pi.single (.inr (.inl p.val.2)) √B +
    Pi.single (.inr (.inr ())) √C
  have h1 (z : {p : R × R // p.1 < p.2} ⊕ (R ⊕ Unit) → ℝ) : a ⬝ᵥ z = √A * z (.inl p) +
      √B * z (.inr (.inl p.val.1)) + √B * z (.inr (.inl p.val.2)) + √C * z (.inr (.inr ())) := by
    simp only [a, add_dotProduct, single_dotProduct]
  have h2 : a ⬝ᵥ a = A + 2 * B + C := by
    rw [h1]
    simp [a, p.property.ne, p.property.ne', Real.mul_self_sqrt, hA, hB, hC]
    ring
  have h := map_dotProduct_pi_gaussianReal a
  rwa [h2, show (fun z => a ⬝ᵥ z) = _ from funext h1] at h

/-- **The variance of Kusuoka and Nakajima.** The sum of the limiting variances of the four
components `T₁₂`, `T₁`, `T₂` and `T` of an overlap is the variance `σ²` of their Theorem 1.2. -/
theorem sk_overlap_component_variances_add {β q qhat : ℝ}
    (hD : 1 - β ^ 2 * (1 - 2 * q + qhat) ≠ 0) (hD' : 1 - β ^ 2 * (1 - 4 * q + 3 * qhat) ≠ 0) :
    skPairLimitVariance β q qhat + 2 * skSingleLimitVariance β q qhat +
        skGlobalLimitVariance β q qhat =
      3 * (1 - 2 * q + qhat) / (1 - β ^ 2 * (1 - 2 * q + qhat)) -
      2 * (1 - 4 * q + 3 * qhat) / (1 - β ^ 2 * (1 - 4 * q + 3 * qhat)) -
      (2 * q + q ^ 2 - 3 * qhat) / (1 - β ^ 2 * (1 - 4 * q + 3 * qhat)) ^ 2 := by
  have hA := skPairLimitVariance_eq_div β q qhat
  have hA' := (eq_div_iff hD).1 hA
  have hB' := (eq_div_iff hD').1 (skSingleLimitVariance_def β q qhat)
  have hC' := (eq_div_iff hD').1 (skGlobalLimitVariance_def β q qhat)
  rw [mul_div_assoc, ← hA, eq_sub_iff_add_eq, eq_sub_iff_add_eq]
  refine mul_right_cancel₀ (pow_ne_zero 2 hD') ?_
  rw [add_mul, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hD')]
  rw [pow_two (1 - β ^ 2 * (1 - 4 * q + 3 * qhat)), ← mul_assoc (_ / _), div_mul_cancel₀ _ hD']
  linear_combination (1 - β ^ 2 * (1 - 4 * q + 3 * qhat)) * hC' +
    (2 * (1 - β ^ 2 * (1 - 4 * q + 3 * qhat)) + 2 * β ^ 2 * (2 * q + q ^ 2 - 3 * qhat)) * hB' -
    (2 * (1 - β ^ 2 * (1 - 4 * q + 3 * qhat)) + β ^ 2 * (2 * q + q ^ 2 - 3 * qhat)) * hA'

/-- At a point of a uniformly replica symmetric set the limiting variances of the components of
the overlap are nonnegative, the first one is positive, and the denominators are positive. -/
private theorem overlap_component_variances {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) {β h q qhat : ℝ} (hx : (β, h, q) ∈ Θ)
    (hqhat : ∫ t, Real.tanh (β * √q * t + h) ^ 4 ∂gaussianReal 0 1 = qhat) :
    0 < 1 - β ^ 2 * (1 - 2 * q + qhat) ∧ 0 < 1 - β ^ 2 * (1 - 4 * q + 3 * qhat) ∧
      0 < skPairLimitVariance β q qhat ∧ 0 ≤ skSingleLimitVariance β q qhat ∧
        0 ≤ skGlobalLimitVariance β q qhat := by
  obtain ⟨A₀, hA₀, hbd⟩ := hΘ.exists_bound
  have hA₀0 : 0 < A₀ := one_pos.trans_le hA₀
  have hfix := hΘ.fixedPoint hx
  have e : qhat - 2 * q + 1 = 1 - 2 * q + qhat := by ring
  have hα : 0 < 1 - 2 * q + qhat := by
    have h1 := integral_one_sub_tanh_sq_sq_eq (w := β * √q) (h := h)
    rw [hfix, hqhat] at h1
    exact h1 ▸ integral_one_sub_tanh_sq_sq_pos _ _
  have hqhat' := hqhat
  rw [← integral_tanh_pow_mul_z_sqrt_eq] at hqhat'
  have hD := hΘ.one_sub_sq_mul_pos hx
  obtain ⟨-, hD', hB0, -⟩ := sk_single_variance_coefficient_bounds hA₀0 hfix rfl (hbd hx).2
  rw [hqhat'] at hD hD' hB0
  rw [e] at hD
  exact ⟨hD, (inv_pos.2 hA₀0).trans_le hD', by rw [skPairLimitVariance_def, e]; exact div_pos hα hD,
    hB0, sk_T_global_variance_nonneg hΘ hx hqhat'.symm⟩

/-- The limiting variance of the rescaled overlap is positive. -/
theorem sk_overlap_limit_variance_pos {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) {β h q qhat : ℝ} (hx : (β, h, q) ∈ Θ)
    (hqhat : ∫ t, Real.tanh (β * √q * t + h) ^ 4 ∂gaussianReal 0 1 = qhat) :
    0 < 3 * (1 - 2 * q + qhat) / (1 - β ^ 2 * (1 - 2 * q + qhat)) -
      2 * (1 - 4 * q + 3 * qhat) / (1 - β ^ 2 * (1 - 4 * q + 3 * qhat)) -
      (2 * q + q ^ 2 - 3 * qhat) / (1 - β ^ 2 * (1 - 4 * q + 3 * qhat)) ^ 2 := by
  obtain ⟨hD, hD', hA, hB, hC⟩ := overlap_component_variances hΘ hx hqhat
  rw [← sk_overlap_component_variances_add hD.ne' hD'.ne']
  positivity

/-- **The central limit theorem for the overlap** (Kusuoka and Nakajima, Theorem 1.2). At every
point `(β, h, q)` of a uniformly replica symmetric set, `√(N + 1) (R₁₂ - q)` converges in
distribution to `𝒩(0, v)` under the average over the disorder of the Gibbs measure. -/
theorem tendsto_integral_sk_overlap {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) {β h q qhat v : ℝ} (hx : (β, h, q) ∈ Θ)
    (hqhat : ∫ t, Real.tanh (β * √q * t + h) ^ 4 ∂gaussianReal 0 1 = qhat)
    (hv : v = 3 * (1 - 2 * q + qhat) / (1 - β ^ 2 * (1 - 2 * q + qhat)) -
      2 * (1 - 4 * q + 3 * qhat) / (1 - β ^ 2 * (1 - 4 * q + 3 * qhat)) -
      (2 * q + q ^ 2 - 3 * qhat) / (1 - β ^ 2 * (1 - 4 * q + 3 * qhat)) ^ 2) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun N : ℕ => ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, f (√(N + 1) *
          ((N + 1 : ℝ)⁻¹ * ((fun i => (σ 0 i : ℝ)) ⬝ᵥ fun i => (σ 1 i : ℝ)) - q))
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          h * ∑ i, (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) atTop
      (𝓝 (∫ x, f x ∂gaussianReal 0 v.toNNReal)) := by
  obtain ⟨hD, hD', hA, hB, hC⟩ := overlap_component_variances hΘ hx hqhat
  let p : {p : Fin 2 × Fin 2 // p.1 < p.2} := ⟨(0, 1), by decide⟩
  have key := tendsto_integral_sk_overlaps hΘ hx hqhat
    (f.compContinuous ⟨fun y : {p : Fin 2 × Fin 2 // p.1 < p.2} → ℝ => y p, by fun_prop⟩)
  rw [hv, ← sk_overlap_component_variances_add hD.ne' hD'.ne',
    ← map_overlap_limit hA.le hB hC p,
    integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)]
  exact key

end SpinGlasses
