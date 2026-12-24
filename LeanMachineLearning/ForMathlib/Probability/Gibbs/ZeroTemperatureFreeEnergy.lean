/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.DiscreteLyapunov
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExp
public import LeanMachineLearning.ForMathlib.Topology.UniformSpace.LimitInterchange

/-!
# Monotonicity in the temperature and the zero-temperature limit on finite sets

For an energy `f` on a finite set `α`, the function `β ↦ β⁻¹ (log ∑ₐ exp (β f a) - log |α|)` is
non-decreasing on `(0, ∞)`, because it is the logarithm of the `L^β` norm of `exp f` for the uniform
probability measure.  The same holds for the mean of a random energy.  If the normalized mean free
energies of a family of finite systems converge for every `β`, then the normalized mean maxima
converge as well, and the limit is the zero-temperature limit of the free energies.

## Main declarations

* `MeasureTheory.monotoneOn_inv_mul_log_sum_exp_sub_log_card`: monotonicity for one energy.
* `MeasureTheory.monotoneOn_inv_mul_integral_log_sum_exp_sub_log_card`: its integrated form.
* `MeasureTheory.exists_tendsto_mul_integral_max`: the zero-temperature limit for a family of finite
  systems.
-/

@[expose] public section

open ProbabilityTheory Filter Finset
open scoped Topology

namespace MeasureTheory

section Deterministic

variable {α : Type*} [Fintype α] [Nonempty α]

omit [Nonempty α] in
/-- **Lyapunov monotonicity of the log-partition function.** For any `f : α → ℝ` on a finite
type, `β ↦ β⁻¹ (log ∑ₐ exp (β f a) - log |α|)` is non-decreasing on `(0, ∞)` (for empty `α`
the function is identically `0`).  It is the logarithm of the `L^β` norm of `exp f` for the
uniform probability measure on `α`, and the claim
is the power-mean inequality `(∑ₐ |α|⁻¹ z a)^p ≤ ∑ₐ |α|⁻¹ (z a)^p` with `z = exp (β₁ f)` and
`p = β₂ / β₁ ≥ 1`. -/
theorem monotoneOn_inv_mul_log_sum_exp_sub_log_card (f : α → ℝ) :
    MonotoneOn (fun β => β⁻¹ * (Real.log (∑ a, Real.exp (β * f a)) -
      Real.log (Fintype.card α))) (Set.Ioi 0) := by
  simpa using (monotoneOn_inv_mul_log_sum_mul_exp_sub_log_sum f (fun _ => (1 : ℝ))
    fun _ => zero_le_one).mono (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hβ => (Set.mem_Ioi.1 hβ).ne')

end Deterministic

section Random

variable {α : Type*} [Fintype α] [Nonempty α] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {H : Ω → α → ℝ}

omit [Nonempty α] in
/-- **Lyapunov monotonicity in expectation:** for a random energy with integrable coordinates,
`β ↦ β⁻¹ (𝔼 log ∑ₐ exp (β H a) - log |α|)` is non-decreasing on `(0, ∞)`. -/
theorem monotoneOn_inv_mul_integral_log_sum_exp_sub_log_card
    (hint : ∀ a, Integrable (fun ω => H ω a) μ) :
    MonotoneOn (fun β => β⁻¹ * (∫ ω, Real.log (∑ a, Real.exp (β * H ω a)) ∂μ -
      Real.log (Fintype.card α))) (Set.Ioi 0) := by
  have key : ∀ β : ℝ, 0 < β → β⁻¹ * (∫ ω, Real.log (∑ a, Real.exp (β * H ω a)) ∂μ -
      Real.log (Fintype.card α)) = ∫ ω, β⁻¹ * (Real.log (∑ a, Real.exp (β * H ω a)) -
        Real.log (Fintype.card α)) ∂μ := fun β hβ => by
    rw [integral_const_mul, integral_sub
      (integrable_log_sum_exp fun a => (hint a).const_mul β) (integrable_const _), integral_const]
    simp
  intro β₁ (hβ₁ : 0 < β₁) β₂ (hβ₂ : 0 < β₂) hle
  change β₁⁻¹ * _ ≤ β₂⁻¹ * _
  rw [key β₁ hβ₁, key β₂ hβ₂]
  exact integral_mono
    (((integrable_log_sum_exp fun a => (hint a).const_mul β₁).sub (integrable_const _)).const_mul _)
    (((integrable_log_sum_exp fun a => (hint a).const_mul β₂).sub (integrable_const _)).const_mul _)
    fun ω => monotoneOn_inv_mul_log_sum_exp_sub_log_card (H ω) hβ₁ hβ₂ hle

/-- **The zero-temperature limit on finite state spaces.** Let `H k` be random energies with
integrable coordinates on finite state spaces `α k`, and `c k ≥ 0` normalizations such that
`c k * log |α k|` is bounded. If `c k * 𝔼 log ∑ₐ exp (β H_k(a))` converges to `F(β)` for every
`β > 0`, then `c k * 𝔼 max H_k` converges to some `E₀` and `β⁻¹ F(β) → E₀` as `β → ∞`. -/
theorem exists_tendsto_mul_integral_max {κ : Type*} {l : Filter κ} [l.NeBot] {α : κ → Type*}
    [∀ k, Fintype (α k)] [∀ k, Nonempty (α k)] {Ω : κ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)] {H : ∀ k, Ω k → α k → ℝ}
    (hint : ∀ k a, Integrable (fun ω => H k ω a) (μ k)) {c : κ → ℝ} (hc : ∀ k, 0 ≤ c k) {C : ℝ}
    (hC : ∀ k, c k * Real.log (Fintype.card (α k)) ≤ C) {F : ℝ → ℝ}
    (h_lim : ∀ β > 0, Tendsto (fun k => c k *
      ∫ ω, Real.log (∑ a, Real.exp (β * H k ω a)) ∂(μ k)) l (𝓝 (F β))) :
    ∃ E₀, Tendsto (fun k => c k * ∫ ω, (H k ω).max ∂(μ k)) l (𝓝 E₀) ∧
      Tendsto (fun β => β⁻¹ * F β) atTop (𝓝 E₀) := by
  refine exists_tendsto_of_dist_le_of_tendsto
    (F := fun (β : ℝ) k => β⁻¹ * (c k * ∫ ω, Real.log (∑ a, Real.exp (β * H k ω a)) ∂(μ k)))
    (ε := fun β => C / β) (tendsto_const_nhds.div_atTop tendsto_id) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ k
    have h := abs_inv_mul_integral_log_sum_exp_sub_integral_max_le hβ (hint k)
    rw [Real.dist_eq, mul_left_comm, ← mul_sub, abs_mul, abs_of_nonneg (hc k)]
    calc _ ≤ c k * (β⁻¹ * Real.log (Fintype.card (α k))) := mul_le_mul_of_nonneg_left h (hc k)
      _ = (c k * Real.log (Fintype.card (α k))) / β := by ring
      _ ≤ C / β := by gcongr; exact hC k
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    exact (h_lim β hβ).const_mul β⁻¹

end Random

end MeasureTheory
