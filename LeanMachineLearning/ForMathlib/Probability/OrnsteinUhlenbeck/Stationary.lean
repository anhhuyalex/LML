/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.OrnsteinUhlenbeck.Basic
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# The Gaussian law is the only stationary law of the Ornstein–Uhlenbeck semigroup

For a bounded continuous function `f`, `P_t f` converges pointwise to the mean of `f` under the
standard Gaussian law `γ`. So a probability measure `μ` which is invariant at a single time `t > 0`,
and hence at the times `n t`, has `∫ f dμ = ∫ P_(n t) f dμ → ∫ f dγ`, and `μ = γ`.

## Main results

* `ProbabilityTheory.Kernel.Invariant.eq_of_forall_tendsto`: for any family of Markov kernels, an
  invariant law equals the law to which the kernels converge.
* `ProbabilityTheory.tendsto_ouSemigroup_atTop`: convergence to equilibrium.
* `ProbabilityTheory.invariant_ouKernel_iff_eq_stdGaussian`: uniqueness of the stationary law.

## References

* R. van Handel, *Probability in High Dimension*, Problem 9.6.
-/

public section

open MeasureTheory Real Filter TauCeti.Probability
open scoped Topology BoundedContinuousFunction

namespace ProbabilityTheory

/-- **Uniqueness of an attracting law.** Let the probability measure `μ` be invariant under the
Markov kernels `κ t`. If, for every bounded continuous `f` and `μ`-almost every `x`, `∫ f d(κ t x)`
tends to `∫ f dν` along a filter, then `μ = ν`. -/
theorem Kernel.Invariant.eq_of_forall_tendsto {X T : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [HasOuterApproxClosed X] [BorelSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {κ : T → Kernel X X}
    [∀ t, IsMarkovKernel (κ t)] {l : Filter T} [l.NeBot] [l.IsCountablyGenerated]
    (hκ : ∀ t, (κ t).Invariant μ)
    (h : ∀ f : X →ᵇ ℝ, ∀ᵐ x ∂μ, Tendsto (fun t ↦ ∫ y, f y ∂κ t x) l (𝓝 (∫ y, f y ∂ν))) :
    μ = ν := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have hlim : Tendsto (fun t ↦ ∫ x, ∫ y, f y ∂κ t x ∂μ) l (𝓝 (∫ _, ∫ y, f y ∂ν ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
      (.of_forall fun t ↦
        (StronglyMeasurable.integral_kernel f.continuous.stronglyMeasurable).aestronglyMeasurable)
      (.of_forall fun t ↦ .of_forall fun x ↦ by
        simpa using norm_integral_le_of_norm_le_const (μ := κ t x)
          (.of_forall f.norm_coe_le_norm)) (integrable_const _) (h f)
  simp only [(hκ _).integral_integral (f.integrable μ), integral_const, probReal_univ,
    one_smul] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

variable {ι : Type*} [Fintype ι]

/-- **Convergence to equilibrium.** For a bounded continuous `f`, `P_t f(x)` tends to the mean of
`f` under the standard Gaussian law as `t → ∞`. -/
theorem tendsto_ouSemigroup_atTop (f : EuclideanSpace ℝ ι →ᵇ ℝ) (x : EuclideanSpace ℝ ι) :
    Tendsto (fun t ↦ ouSemigroup t f x) atTop
      (𝓝 (∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι))) := by
  simp_rw [ouSemigroup_def, integral_ouKernel_eq_integral_stdGaussian]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
    (.of_forall fun t ↦ by fun_prop) (.of_forall fun t ↦ .of_forall fun z ↦ f.norm_coe_le_norm _)
    (integrable_const _) (.of_forall fun z ↦ (f.continuous.tendsto z).comp ?_)
  have h1 : Tendsto (fun t : ℝ ↦ exp (-t)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
  have h2 : Tendsto (fun t : ℝ ↦ exp (-2 * t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  simpa using (h1.smul_const x).add ((h2.const_sub 1).sqrt.smul_const z)

/-- **The standard Gaussian law is the only stationary law of the Ornstein–Uhlenbeck semigroup.** It
is even the only probability measure invariant at one given time `t > 0`. -/
theorem invariant_ouKernel_iff_eq_stdGaussian {t : ℝ} (ht : 0 < t)
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] :
    Kernel.Invariant (ouKernel t) μ ↔ μ = stdGaussian (EuclideanSpace ℝ ι) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ invariant_ouKernel ht.le⟩
  have hn (n : ℕ) : (ouKernel (ι := ι) ((n + 1) * t)).Invariant μ := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have := h.comp ih
      rwa [ouKernel_comp ht.le (by positivity), ← one_add_mul, add_comm, ← Nat.cast_succ] at this
  refine Kernel.Invariant.eq_of_forall_tendsto (l := atTop) hn fun f ↦ .of_forall fun x ↦ ?_
  simpa only [ouSemigroup_def, Function.comp_def] using (tendsto_ouSemigroup_atTop f x).comp
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const ht)

end ProbabilityTheory
