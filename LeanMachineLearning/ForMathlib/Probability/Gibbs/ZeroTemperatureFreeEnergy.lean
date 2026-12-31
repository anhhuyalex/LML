/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.DiscreteLyapunov
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExp
import LeanMachineLearning.ForMathlib.Topology.UniformSpace.LimitInterchange
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax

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
* `MeasureTheory.tendsto_integral_abs_mul_max_sub_iInf`: if the normalized free energies converge in
  `L¹` for every `β`, then the normalized maxima converge in `L¹`.
* `MeasureTheory.inv_mul_sub_iInf_mem_Icc`: the limit is the infimum over `β` of the limits at
  positive temperature, with an error at most `β⁻¹ C`.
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
  beta_reduce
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
    calc _ = |c k * (β⁻¹ * ∫ ω, Real.log (∑ a, Real.exp (β * H k ω a)) ∂(μ k) -
          ∫ ω, (H k ω).max ∂(μ k))| := by rw [Real.dist_eq, mul_left_comm, mul_sub]
      _ ≤ c k * (β⁻¹ * Real.log (Fintype.card (α k))) := by
        rw [abs_mul, abs_of_nonneg (hc k)]
        exact mul_le_mul_of_nonneg_left h (hc k)
      _ = (c k * Real.log (Fintype.card (α k))) / β := by ring
      _ ≤ C / β := by gcongr; exact hC k
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    exact (h_lim β hβ).const_mul β⁻¹

/-- If the partition function of a random energy with measurable coordinates has an integrable
logarithm, then the maximum of the energy is integrable. -/
theorem integrable_max_of_integrable_log_sum_exp (hH : ∀ a, AEMeasurable (fun ω => H ω a) μ)
    (hZ : Integrable (fun ω => Real.log (∑ a, Real.exp (H ω a))) μ) :
    Integrable (fun ω => (H ω).max) μ := by
  refine (hZ.abs.add (integrable_const (Real.log (Fintype.card α)))).mono'
    (measurable_max.comp_aemeasurable (AEMeasurable.of_eval hH)).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  have h := abs_inv_mul_log_sum_exp_sub_max_le one_pos (H ω)
  simp only [inv_one, one_mul] at h
  rw [abs_sub_comm] at h
  simp only [Pi.add_apply, Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (H ω).max (Real.log (∑ a, Real.exp (H ω a)))]

end Random

/-! ### Convergence in `L¹` -/

/-- If `x β` is above `L` by at most `β⁻¹ C` for every `β > 0`, then `L` is the infimum of `x`. -/
theorem iInf_Ioi_eq_of_sub_mem_Icc {x : ℝ → ℝ} {L C : ℝ}
    (h : ∀ β > 0, x β - L ∈ Set.Icc 0 (β⁻¹ * C)) : ⨅ γ : Set.Ioi (0 : ℝ), x γ = L := by
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
  have hle (γ : Set.Ioi (0 : ℝ)) : L ≤ x γ := sub_nonneg.1 (h γ γ.property).1
  refine le_antisymm (ge_of_tendsto (x := atTop) (f := fun β : ℝ => L + β⁻¹ * C) ?_ ?_)
    (le_ciInf hle)
  · simpa using (tendsto_inv_atTop_zero.mul_const C).const_add L
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    exact (ciInf_le ⟨L, Set.forall_mem_range.2 hle⟩ (⟨β, hβ⟩ : Set.Ioi (0 : ℝ))).trans
      (sub_le_iff_le_add'.1 (h β hβ).2)

section Family

variable {κ : Type*} {l : Filter κ} {α : κ → Type*} [∀ k, Fintype (α k)] [∀ k, Nonempty (α k)]
  {Ω : κ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (μ k)] {H : ∀ k, Ω k → α k → ℝ} {c : κ → ℝ} {C : ℝ} {F : ℝ → ℝ}

/-- **The error at a positive temperature.** Let `c k * 𝔼 log ∑ₐ exp (β H_k(a))` converge to `F β`
for every `β > 0`, and let `c k * log |α k| ≤ C`. Then `β⁻¹ F β` is above its infimum over all
`β > 0` by at most `β⁻¹ C`. -/
theorem inv_mul_sub_iInf_mem_Icc [l.NeBot]
    (hint : ∀ β > 0, ∀ᶠ k in l, Integrable (fun ω => Real.log (∑ a, Real.exp (β * H k ω a))) (μ k))
    (hc : ∀ᶠ k in l, 0 ≤ c k) (hC : ∀ᶠ k in l, c k * Real.log (Fintype.card (α k)) ≤ C)
    (h_lim : ∀ β > 0, Tendsto (fun k => c k *
      ∫ ω, Real.log (∑ a, Real.exp (β * H k ω a)) ∂(μ k)) l (𝓝 (F β))) {β : ℝ} (hβ : 0 < β) :
    β⁻¹ * F β - ⨅ γ : Set.Ioi (0 : ℝ), (γ : ℝ)⁻¹ * F γ ∈ Set.Icc 0 (β⁻¹ * C) := by
  have key (γ : Set.Ioi (0 : ℝ)) : β⁻¹ * F β - β⁻¹ * C ≤ (γ : ℝ)⁻¹ * F γ := by
    refine le_of_tendsto_of_tendsto (((h_lim β hβ).const_mul β⁻¹).sub_const _)
      ((h_lim γ γ.property).const_mul _) ?_
    filter_upwards [hint β hβ, hint γ γ.property, hc, hC] with k h1 h2 hck hCk
    have h3 := integral_mono (h1.const_mul β⁻¹)
      ((integrable_const (β⁻¹ * Real.log (Fintype.card (α k)))).add (h2.const_mul (γ : ℝ)⁻¹))
      fun ω => (inv_mul_log_sum_exp_le hβ (H k ω)).trans
        (add_le_add_right (max_le_inv_mul_log_sum_exp γ.property (H k ω)) _)
    simp only [Pi.add_apply, integral_add (integrable_const _) (h2.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hck
    have h5 := mul_le_mul_of_nonneg_left hCk (inv_nonneg.2 hβ.le)
    rw [mul_add, mul_left_comm, mul_left_comm (c k), mul_left_comm (c k)] at h4
    linarith
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨β, hβ⟩⟩
  exact ⟨sub_nonneg.2 (ciInf_le ⟨_, Set.forall_mem_range.2 key⟩ (⟨β, hβ⟩ : Set.Ioi (0 : ℝ))),
    sub_le_comm.1 (le_ciInf key)⟩

/-- **The zero-temperature limit in `L¹`.** Let `H k` be random energies on finite sets `α k`, and
`c k ≥ 0` normalizations with `c k * log |α k| ≤ C`. If `c k * log ∑ₐ exp (β H_k(a))` converges in
`L¹` to a constant `F β` for every `β > 0`, then `c k * max H_k` converges in `L¹` to the infimum of
`β⁻¹ F β` over `β > 0`. The energies need not be integrable. -/
theorem tendsto_integral_abs_mul_max_sub_iInf
    (hint : ∀ β > 0, ∀ᶠ k in l, Integrable (fun ω => Real.log (∑ a, Real.exp (β * H k ω a))) (μ k))
    (hc : ∀ᶠ k in l, 0 ≤ c k) (hC : ∀ᶠ k in l, c k * Real.log (Fintype.card (α k)) ≤ C)
    (h_lim : ∀ β > 0, Tendsto (fun k =>
      ∫ ω, |c k * Real.log (∑ a, Real.exp (β * H k ω a)) - F β| ∂(μ k)) l (𝓝 0)) :
    Tendsto (fun k => ∫ ω, |c k * (H k ω).max - ⨅ γ : Set.Ioi (0 : ℝ), (γ : ℝ)⁻¹ * F γ| ∂(μ k)) l
      (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hmean (β : ℝ) (hβ : 0 < β) : Tendsto (fun k => c k *
      ∫ ω, Real.log (∑ a, Real.exp (β * H k ω a)) ∂(μ k)) l (𝓝 (F β)) := by
    simpa only [integral_const_mul] using tendsto_integral_of_tendsto_integral_norm_sub
      ((hint β hβ).mono fun k hk => hk.const_mul (c k)) (h_lim β hβ)
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  obtain ⟨β, hβ, hβδ⟩ : ∃ β > 0, 2 * (β⁻¹ * C) < δ / 2 := by
    have h : Tendsto (fun β : ℝ => 2 * (β⁻¹ * C)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.mul_const C).const_mul 2
    exact ((eventually_gt_atTop 0).and (h.eventually_lt_const (half_pos hδ))).exists
  have hE := inv_mul_sub_iInf_mem_Icc hint hc hC hmean hβ
  have h := (h_lim β hβ).const_mul β⁻¹
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const (half_pos hδ), hint β hβ, hc, hC] with k h1 h2 hck hCk
  have h3 (ω : Ω k) : |c k * (H k ω).max - ⨅ γ : Set.Ioi (0 : ℝ), (γ : ℝ)⁻¹ * F γ| ≤
      β⁻¹ * |c k * Real.log (∑ a, Real.exp (β * H k ω a)) - F β| + 2 * (β⁻¹ * C) := by
    have h4 := mul_le_mul_of_nonneg_left (max_le_inv_mul_log_sum_exp hβ (H k ω)) hck
    have h5 := mul_le_mul_of_nonneg_left (inv_mul_log_sum_exp_le hβ (H k ω)) hck
    have h6 := mul_le_mul_of_nonneg_left hCk (inv_nonneg.2 hβ.le)
    rw [mul_left_comm] at h4 h5
    rw [mul_add, mul_left_comm (c k)] at h5
    have h7 := abs_le.1 (le_of_eq (abs_mul β⁻¹
      (c k * Real.log (∑ a, Real.exp (β * H k ω a)) - F β)))
    rw [abs_of_pos (inv_pos.2 hβ), mul_sub] at h7
    exact abs_le.2 ⟨by linarith [hE.1, hE.2, h7.1], by linarith [hE.1, hE.2, h7.2]⟩
  have h4 := ((h2.const_mul (c k)).sub (integrable_const (F β))).abs.const_mul β⁻¹
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (h4.add (integrable_const (2 * (β⁻¹ * C)))) (ae_of_all _ h3)).trans_lt ?_
  simp only [Pi.add_apply]
  rw [integral_add h4 (integrable_const _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul, Pi.sub_apply]
  linarith

end Family

end MeasureTheory
