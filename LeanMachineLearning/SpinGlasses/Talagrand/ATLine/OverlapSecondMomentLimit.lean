/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Topology.Order.RemainderAbsorption
public import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.OverlapConcentration
public import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKBeyondATCovariance
public import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKBeyondATLowerBound

/-!
# The second moments of the overlap below the de Almeida–Thouless line

Below the de Almeida–Thouless line the overlap `R₁₂` of two replicas of the SK model differs from
`q` by a quantity of order `N^{-1/2}`. This file computes the limit of `N 𝔼 ⟨(R₁₂ - q)²⟩` and the
limit of the replicon susceptibility in the whole region `α < 1`, for `h ≠ 0`. For `4 β² < 1` this
is contained in `SpinGlasses.sk_overlap_covariances`.

The cavity equations of Talagrand's Section 1.9 hold for every `β`, with an error of the order of
the third moment of `R₁₂ - q`. The exponential concentration of the overlap shows that the third
moment is small compared with the second one.

## Main results

* `SpinGlasses.tendsto_mul_sk_overlap_second_moments_of_almeidaThouless_lt_one`: the limits.

## References

* S. Kusuoka and S. Nakajima, arXiv:2608.23413, Theorem 1.1, Eqs. (1.10) and (1.12). They prove the
  estimates on the whole interpolation path. This file treats the SK model itself.
* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Sections 1.8 and 1.9.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix

namespace SpinGlasses

/-- An error bound of the cavity equations after multiplication by the number `M` of spins. -/
private theorem abs_mul_sub_le_of_abs_sub_div_le {M x y d K : ℝ} (hM : 0 < M)
    (hx : |x - y / M| ≤ K * ((√M)⁻¹ ^ 3 + d)) : |M * x - y| ≤ K * ((√M)⁻¹ + M * d) := by
  have h1 : M * (√M)⁻¹ ^ 3 = (√M)⁻¹ := by
    have h2 := Real.sqrt_pos.2 hM
    nth_rewrite 1 [← Real.sq_sqrt hM.le]
    field_simp
  calc |M * x - y| = M * |x - y / M| := by
        rw [← abs_of_pos hM, ← abs_mul, abs_of_pos hM, mul_sub, mul_div_cancel₀ _ hM.ne']
    _ ≤ M * (K * ((√M)⁻¹ ^ 3 + d)) := by gcongr
    _ = K * (M * (√M)⁻¹ ^ 3 + M * d) := by ring
    _ = _ := by rw [h1]

/-- If `M 𝔼 ⟨(R₁₂ - q)²⟩` is bounded up to a multiple of `M 𝔼 ⟨|R₁₂ - q|³⟩`, then the exponential
concentration of the overlap below the de Almeida–Thouless line shows that the latter tends to `0`:
the third moment is absorbed by the second one. -/
private theorem tendsto_mul_sk_overlap_abs_pow_three {β h q V K : ℝ} (hh : h ≠ 0)
    (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1)
    (hK : 0 < K)
    (ν₂ : (N : ℕ) → ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₂ : ∀ N, skReplicaAverage% N β h (ν₂ N) 2)
    (hU : ∀ N : ℕ, |((N : ℝ) + 1) * ν₂ N (fun σ => ((N + 1 : ℝ)⁻¹ *
        ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2) - V|
      ≤ K * ((√((N : ℝ) + 1))⁻¹ + ((N : ℝ) + 1) * ν₂ N (fun σ => |(N + 1 : ℝ)⁻¹ *
        ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ 3))) :
    Tendsto (fun N : ℕ => ((N : ℝ) + 1) * ν₂ N (fun σ => |(N + 1 : ℝ)⁻¹ *
      ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ 3))
      atTop (𝓝 0) := by
  set U : ℕ → ℝ := fun N => ν₂ N (fun σ => ((N + 1 : ℝ)⁻¹ *
    ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2)
  set D : ℕ → ℝ := fun N => ν₂ N (fun σ => |(N + 1 : ℝ)⁻¹ *
    ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ 3)
  have hD0 (N : ℕ) : 0 ≤ D N := sk_avg_nonneg N β h 2 _ (hν₂ N) _ fun σ => by positivity
  have hM (N : ℕ) : (0 : ℝ) < N + 1 := by positivity
  have hMtop : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  refine Filter.tendsto_zero_of_le_add_mul_of_forall_le_mul (A := V + K) (B := K)
    (u := fun N : ℕ => ((N : ℝ) + 1) * U N) hK.le
    (.of_forall fun N : ℕ => mul_nonneg (hM N).le (hD0 N)) (.of_forall fun N => ?_) fun ε hε => ?_
  · have h1 : (√((N : ℝ) + 1))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith [N.cast_nonneg (α := ℝ)]))
    have h2 := mul_le_mul_of_nonneg_left h1 hK.le
    linarith [(abs_le.1 (hU N)).2]
  · obtain ⟨c, hc, C, hC, htail⟩ :=
      exists_eventually_sk_overlap_tail_le_of_almeidaThouless_lt_one hh hfix hAT hε
    have h1 : Tendsto (fun N : ℕ => 8 * C * (((N : ℝ) + 1) ^ 1 * Real.exp (-(c * (N + 1)))))
        atTop (𝓝 0) := by
      have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).comp hMtop
      simpa [Function.comp_def] using h2.const_mul (8 * C)
    filter_upwards [h1.eventually_le_const hε] with N hN
    have h3 : D N ≤ ε * U N + 8 * (C * Real.exp (-(c * (N + 1)))) := by
      refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left
        (htail.self_of_nhds N _ (hν₂ N)) (by norm_num : (0 : ℝ) ≤ 8)) _)
      have h4 := average_abs_pow_succ_le_add_indicator (ν₂ N)
        (sk_replica_avg_add N 2 β h _ (hν₂ N))
        (sk_replica_avg_smul N 2 β h _ (hν₂ N)) (sk_replica_avg_mono N 2 β h _ (hν₂ N)) _
        (fun σ => abs_inv_mul_units_dotProduct_sub_le_two (c := (N : ℝ) + 1) (by simp)
          (abs_fixedPoint_le_one hfix) (σ 0) (σ 1)) hε.le 2
      simp only [sq_abs] at h4
      refine h4.trans_eq ?_
      change ε * U N + _ = _
      norm_num
    calc ((N : ℝ) + 1) * D N
        ≤ ((N : ℝ) + 1) * (ε * U N + 8 * (C * Real.exp (-(c * (N + 1))))) := by
          gcongr
      _ = ε * (((N : ℝ) + 1) * U N) +
          8 * C * (((N : ℝ) + 1) ^ 1 * Real.exp (-(c * (N + 1)))) := by ring
      _ ≤ ε * (((N : ℝ) + 1) * U N + 1) := by linarith

/-- **The second moment of the overlap below the de Almeida–Thouless line.** Let `h ≠ 0`, let
`q = 𝔼 tanh² (β √q Z + h)` and `q̂ = 𝔼 tanh⁴ (β √q Z + h)`, and assume the strict de
Almeida–Thouless condition `β² (1 - 2q + q̂) < 1`. For the SK model with `M = N + 1` spins
`M 𝔼 ⟨(R₁₂ - q)²⟩` converges to an explicit constant `V`, `M 𝔼 ⟨((σ¹ - σ²)⬝(σ³ - σ⁴) / M)²⟩`
converges to `4 (1 - 2q + q̂) / (1 - β² (1 - 2q + q̂))`, and `M 𝔼 ⟨|R₁₂ - q|³⟩` converges to `0`.

The cavity equations determine the second moments up to a multiple of the third moment. The third
moment is absorbed by the exponential concentration of the overlap. -/
theorem tendsto_mul_sk_overlap_second_moments_of_almeidaThouless_lt_one {β h q qhat V : ℝ}
    (hh : h ≠ 0)
    (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hqhat : ∫ z, Real.tanh (β * √q * z + h) ^ 4 ∂gaussianReal 0 1 = qhat)
    (hAT : β ^ 2 * (1 - 2 * q + qhat) < 1)
    (hV : V = (1 - 2 * q + qhat) / (1 - β ^ 2 * (1 - 2 * q + qhat)) +
      2 * ((q - qhat) / ((1 - β ^ 2 * (1 - 2 * q + qhat)) * (1 - β ^ 2 * (1 - 4 * q + 3 * qhat)))) +
      (qhat - q ^ 2 + β ^ 2 * (qhat - q ^ 2) *
          ((1 - 2 * q + qhat) / (1 - β ^ 2 * (1 - 2 * q + qhat))) +
        2 * β ^ 2 * (2 * q + q ^ 2 - 3 * qhat) *
          ((q - qhat) / ((1 - β ^ 2 * (1 - 2 * q + qhat)) *
            (1 - β ^ 2 * (1 - 4 * q + 3 * qhat))))) / (1 - β ^ 2 * (1 - 4 * q + 3 * qhat)))
    (ν₂ : (N : ℕ) → ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₂ : ∀ N, skReplicaAverage% N β h (ν₂ N) 2)
    (ν₄ : (N : ℕ) → ((Fin 4 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₄ : ∀ N, skReplicaAverage% N β h (ν₄ N) 4) :
    Tendsto (fun N : ℕ => ((N : ℝ) + 1) * ν₂ N (fun σ => ((N + 1 : ℝ)⁻¹ *
        ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2))
        atTop (𝓝 V) ∧
      Tendsto (fun N : ℕ => ((N : ℝ) + 1) * ν₄ N (fun σ => ((N + 1 : ℝ)⁻¹ *
        ((fun i : Fin (N + 1) => (σ 0 i : ℝ) - (σ 1 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 2 i : ℝ) - (σ 3 i : ℝ))) ^ 2))
        atTop (𝓝 (4 * ((1 - 2 * q + qhat) / (1 - β ^ 2 * (1 - 2 * q + qhat))))) ∧
      Tendsto (fun N : ℕ => ((N : ℝ) + 1) * ν₂ N (fun σ => |(N + 1 : ℝ)⁻¹ *
        ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ 3))
        atTop (𝓝 0) := by
  have hqq := qhat_le_of_fixedPoint β q h qhat hfix hqhat
  have hD₂ : β ^ 2 * (1 - 4 * q + 3 * qhat) < 1 :=
    (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg β)).trans_lt hAT
  obtain ⟨K, hK, hrem⟩ := sk_overlap_second_moments_remainders hfix hqhat (sub_pos.2 hAT).ne'
    (sub_pos.2 hD₂).ne' hV
  have hAT' : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1 := by
    rwa [integral_one_sub_tanh_sq_sq_eq, hfix, hqhat]
  set U : ℕ → ℝ := fun N => ν₂ N (fun σ => ((N + 1 : ℝ)⁻¹ *
    ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2)
  set D : ℕ → ℝ := fun N => ν₂ N (fun σ => |(N + 1 : ℝ)⁻¹ *
    ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ 3)
  have hM (N : ℕ) : (0 : ℝ) < N + 1 := by positivity
  have hMtop : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hU (N : ℕ) :=
    abs_mul_sub_le_of_abs_sub_div_le (hM N) (hrem N _ (hν₂ N) _ (hν₄ N)).2
  have hDlim : Tendsto (fun N : ℕ => ((N : ℝ) + 1) * D N) atTop (𝓝 0) :=
    tendsto_mul_sk_overlap_abs_pow_three hh hfix hAT' hK ν₂ hν₂ hU
  have herr : Tendsto (fun N : ℕ => K * ((√((N : ℝ) + 1))⁻¹ + ((N : ℝ) + 1) * D N)) atTop
      (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hMtop)).add
      hDlim).const_mul K
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) hU herr),
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) herr),
    hDlim⟩
  refine abs_mul_sub_le_of_abs_sub_div_le (hM N)
    (y := 4 * ((1 - 2 * q + qhat) / (1 - β ^ 2 * (1 - 2 * q + qhat)))) ?_
  rw [mul_div_right_comm]
  exact (hrem N _ (hν₂ N) _ (hν₄ N)).1

end SpinGlasses
