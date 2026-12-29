/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.TangentGap
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CapacityBelowFirstMoment
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricInstability
import LeanMachineLearning.ForMathlib.Analysis.Convex.ConcaveMaxBound
import TauCeti.Probability.Distributions.Gaussian.Affine
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianTanhAverage
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CapacityUpperBound
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricFormula
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ReplicaSymmetricVariational

/-!
# The capacity bound for hard constraints

The capacity bound of `CapacityUpperBound.lean` is stated for a bounded activation `f`. For the
constraint that all fields lie in a set `C`, take `f = 0` on `C` and `f = -β` elsewhere, and let
`β → ∞`. The replica-symmetric value converges to
`𝔼 log (2 cosh (z √r)) - r (1 - s) / 2 + α 𝔼 log γ{ξ | √s z + √(1 - s) ξ ∈ C}`,
the value for the activation `f = log 1_C`, which is not a real function. If this limit is negative
for some `r ≥ 0` and `s = 𝔼 tanh² (z √r)`, there is no solution with `M ≥ α N` patterns, outside an
event whose probability is exponentially small.

In a numerical verification `s` cannot be a rational number for a rational `r`. The second part of
the file removes this difficulty: for a given `s`, the value as a function of `r` is concave, and
its maximum is attained at the `r` with `s = 𝔼 tanh² (z √r)`. Three values of the function
bound the maximum. So a verification needs only the averages of `log (2 cosh (z √r))` for three
values of `r`, and one average of `log γ{ξ | √s z + √(1 - s) ξ ∈ C}`.

## Main results

* `SpinGlasses.exists_perceptronRSFunctional_indicator_neg`: the limit `β → ∞`.
* `SpinGlasses.exists_forall_measureReal_exists_patternField_mem_le_of_hard`: the capacity bound
  for Gaussian patterns.
* `SpinGlasses.exists_forall_measureReal_exists_patternField_mem_le_of_hard_of_moments`: the
  capacity bound for patterns with independent entries.
* `SpinGlasses.exists_forall_measureReal_exists_le_patternField_le_of_moments`: the case of a
  half-space `[κ, ∞)`.
* `SpinGlasses.exists_integral_tanh_sq_eq_and_le_add_max`: the bound from three values of `r`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {C : Set ℝ} {α r s : ℝ}

/-- Without patterns the replica-symmetric value is at least `log 2`: if `s = 𝔼 tanh² (z √r)`, then
`r (1 - s) / 2 ≤ 𝔼 log cosh (z √r)`. -/
theorem log_two_le_integral_log_two_mul_cosh_sub (hr : 0 ≤ r)
    (hs : s = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) :
    Real.log 2 ≤ ∫ z, Real.log (2 * Real.cosh (z * √r)) ∂gaussianReal 0 1 - r * (1 - s) / 2 := by
  have hi : Integrable (fun _ : ℝ => (0 : ℝ)) (gaussianReal 0 1) := integrable_zero _ _ _
  have he : Integrable (fun _ : ℝ => Real.exp 0) (gaussianReal 0 1) := integrable_const _
  have h1 := perceptronParisiValue_le_perceptronRSFunctional_sub_log_two (f := fun _ => 0) (α := 0)
    measurable_const hi he le_rfl hr hs
  have h2 := (perceptronParisiValue_mem_Icc_of_integrable (f := fun _ => 0) (α := 0)
    measurable_const hi he le_rfl).1
  rw [perceptronRSFunctional_def] at h1
  linarith

/-- An affine image `a + c ξ` of a standard Gaussian variable `ξ`, with `c ≠ 0`, lies in `C` with
probability `0` if and only if `C` is a Gaussian null set. -/
theorem measureReal_gaussianReal_add_mul_mem_eq_zero_iff (hC : MeasurableSet C) (a : ℝ) {c : ℝ}
    (hc : c ≠ 0) : (gaussianReal 0 1).real {ξ | a + c * ξ ∈ C} = 0 ↔ gaussianReal 0 1 C = 0 := by
  obtain ⟨m, v, hv, hm⟩ : ∃ m v, v ≠ 0 ∧
      (gaussianReal 0 1).map (fun ξ => a + c * ξ) = gaussianReal m v := by
    refine ⟨_, _, ?_, TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 a c⟩
    rw [mul_one, ne_eq, ← NNReal.coe_eq_zero]
    exact pow_ne_zero 2 hc
  have e : gaussianReal 0 1 {ξ | a + c * ξ ∈ C} = gaussianReal m v C := by
    rw [← hm, Measure.map_apply (by fun_prop) hC]
    rfl
  rw [measureReal_eq_zero_iff, e]
  exact ⟨fun h => gaussianReal_absolutelyContinuous _ one_ne_zero
      (gaussianReal_absolutelyContinuous' _ hv h),
    fun h => gaussianReal_absolutelyContinuous _ hv
      (gaussianReal_absolutelyContinuous' _ one_ne_zero h)⟩

/-- **The limit of a large penalty.** For `P : ℝ → [0, 1]` with `P > 0` and `log P` integrable, the
integrals of `log (exp (-β) + (1 - exp (-β)) P)` converge to the integral of `log P` for
`β → ∞`. -/
theorem tendsto_integral_log_exp_neg_add {μ : Measure ℝ} {P : ℝ → ℝ} (hP : Measurable P)
    (h0 : ∀ z, 0 < P z) (h1 : ∀ z, P z ≤ 1) (hi : Integrable (fun z => Real.log (P z)) μ) :
    Tendsto (fun β : ℝ => ∫ z, Real.log (Real.exp (-β) + (1 - Real.exp (-β)) * P z) ∂μ) atTop
      (𝓝 (∫ z, Real.log (P z) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖Real.log (P z)‖)
    (.of_forall fun β =>
      ((hP.const_mul _).const_add _).log.aestronglyMeasurable) ?_ hi.norm (.of_forall fun z => ?_)
  · filter_upwards [eventually_ge_atTop 0] with β hβ
    refine .of_forall fun z => ?_
    have hb : Real.exp (-β) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hβ)
    have hb0 := Real.exp_pos (-β)
    have h2 : P z ≤ Real.exp (-β) + (1 - Real.exp (-β)) * P z := by
      nlinarith [mul_nonneg hb0.le (sub_nonneg.2 (h1 z))]
    have h3 : Real.exp (-β) + (1 - Real.exp (-β)) * P z ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 (h1 z))]
    rw [Real.norm_of_nonpos (Real.log_nonpos ((h0 z).le.trans h2) h3),
      Real.norm_of_nonpos (Real.log_nonpos (h0 z).le (h1 z))]
    exact neg_le_neg (Real.log_le_log (h0 z) h2)
  · have hb : Tendsto (fun β : ℝ => Real.exp (-β)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have h := (hb.add ((hb.const_sub 1).mul_const (P z))).log (x := 0 + (1 - 0) * P z)
      (by simpa using (h0 z).ne')
    simpa using h

/-- **From the hard constraint to a large penalty.** If the replica-symmetric value of the set `C`
is negative, then so is the replica-symmetric value of the activation that is `0` on `C` and
`-β` elsewhere, for some `β`. -/
theorem exists_perceptronRSFunctional_indicator_neg (hC : MeasurableSet C) (hr : 0 ≤ r)
    (hs : s = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (hneg : ∫ z, Real.log (2 * Real.cosh (z * √r)) ∂gaussianReal 0 1 - r * (1 - s) / 2 +
      α * ∫ z, Real.log ((gaussianReal 0 1).real {ξ | √s * z + √(1 - s) * ξ ∈ C})
        ∂gaussianReal 0 1 < 0) :
    ∃ β : ℝ, perceptronRSFunctional (Cᶜ.indicator fun _ => -β) α r s < 0 := by
  have h2 := log_two_le_integral_log_two_mul_cosh_sub hr hs
  have hlog := Real.log_pos one_lt_two
  set P : ℝ → ℝ := fun z => (gaussianReal 0 1).real {ξ | √s * z + √(1 - s) * ξ ∈ C} with hPdef
  have hI : ∫ z, Real.log (P z) ∂gaussianReal 0 1 ≠ 0 := fun h => by
    rw [h, mul_zero] at hneg
    linarith
  have hs1 : s < 1 := by
    rcases hr.eq_or_lt with rfl | hr0
    · simp [hs]
    · exact hs ▸ (integral_tanh_sq_sqrt_mem_Ioo hr0).2
  have hc : √(1 - s) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hs1)).ne'
  have hPm : Measurable P := (measurable_measure_prodMk_left (ν := gaussianReal 0 1)
    (s := {p : ℝ × ℝ | √s * p.1 + √(1 - s) * p.2 ∈ C})
    (hC.preimage (by fun_prop))).ennreal_toReal
  have hP0 (z : ℝ) : 0 < P z := measureReal_nonneg.lt_of_ne' fun h => hI (by
    have hC0 := (measureReal_gaussianReal_add_mul_mem_eq_zero_iff hC (√s * z) hc).1 h
    simp [hPdef, (measureReal_gaussianReal_add_mul_mem_eq_zero_iff hC _ hc).2 hC0])
  have hlim := tendsto_integral_log_exp_neg_add (μ := gaussianReal 0 1) hPm hP0
    (fun z => measureReal_le_one) (by_contra fun h => hI (integral_undef h))
  obtain ⟨β, hβ⟩ := ((hlim.const_mul α).const_add
    (∫ z, Real.log (2 * Real.cosh (z * √r)) ∂gaussianReal 0 1 - r * (1 - s) / 2)
      |>.eventually_lt_const hneg).exists
  refine ⟨β, lt_of_eq_of_lt ?_ hβ⟩
  have e (z : ℝ) := integral_exp_indicator_compl_neg_comp (P := gaussianReal 0 1) hC
    (by fun_prop : Measurable fun ξ : ℝ => √s * z + √(1 - s) * ξ) β
  simp only [perceptronRSFunctional_def, e]
  ring

/-- **The capacity bound for a hard constraint.** Let `C` be a measurable set, `r ≥ 0` and
`s = 𝔼 tanh² (z √r)`. If
`𝔼 log (2 cosh (z √r)) - r (1 - s) / 2 + α 𝔼 log γ{ξ | √s z + √(1 - s) ξ ∈ C}` is negative, then the
probability that `M ≥ α N` Gaussian patterns have a solution, that is a point `σ` of the cube with
all fields in `C`, is exponentially small in `N`, uniformly in `M`. -/
theorem exists_forall_measureReal_exists_patternField_mem_le_of_hard (hC : MeasurableSet C)
    (hα : 0 ≤ α) (hr : 0 ≤ r) (hs : s = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (hneg : ∫ z, Real.log (2 * Real.cosh (z * √r)) ∂gaussianReal 0 1 - r * (1 - s) / 2 +
      α * ∫ z, Real.log ((gaussianReal 0 1).real {ξ | √s * z + √(1 - s) * ξ ∈ C})
        ∂gaussianReal 0 1 < 0) :
    ∃ A > 0, ∀ N M : ℕ, α * N ≤ M → patternLaw[M, N].real
      {x | ∃ σ : Fin N → ℤˣ, ∀ b, patternField[N, σ, x b] ∈ C} ≤ A * Real.exp (-(N / A)) := by
  obtain ⟨β, hβ⟩ := exists_perceptronRSFunctional_indicator_neg hC hr hs hneg
  exact exists_forall_measureReal_exists_patternField_mem_le (measurable_const.indicator hC.compl)
    (abs_indicator_compl_neg_le C β) (fun y hy => by simp [hy]) hα hr hs hβ

/-- **The capacity bound for a hard constraint and general patterns:** the entries are independent
with mean `0`, variance `1` and third absolute moments at most `m`, for example random signs, and
the boundary of `C` is a Gaussian null set. The bound is the same as for Gaussian patterns. -/
theorem exists_forall_measureReal_exists_patternField_mem_le_of_hard_of_moments {m : ℝ}
    {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ} [∀ N a i, IsProbabilityMeasure (μ N a i)]
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hm : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ m)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hC : MeasurableSet C) (hC' : gaussianReal 0 1 (frontier C) = 0)
    (hα : 0 ≤ α) (hr : 0 ≤ r) (hs : s = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (hneg : ∫ z, Real.log (2 * Real.cosh (z * √r)) ∂gaussianReal 0 1 - r * (1 - s) / 2 +
      α * ∫ z, Real.log ((gaussianReal 0 1).real {ξ | √s * z + √(1 - s) * ξ ∈ C})
        ∂gaussianReal 0 1 < 0) :
    ∃ A > 0, ∀ N M : ℕ, α * N ≤ M →
      (Measure.pi fun b : Fin M => Measure.pi (μ N b)).real
        {x | ∃ σ : Fin N → ℤˣ, ∀ b, patternField[N, σ, x b] ∈ C} ≤ A * Real.exp (-(N / A)) := by
  obtain ⟨β, hβ⟩ := exists_perceptronRSFunctional_indicator_neg hC hr hs hneg
  exact exists_forall_measureReal_exists_patternField_mem_le_of_moments h3 hm h1 h2
    (measurable_const.indicator hC.compl) (abs_indicator_compl_neg_le C β)
    (ae_continuousAt_indicator_compl hC' _) (fun y hy => by simp [hy]) hα hr hs hβ

/-- **The capacity bound for the half-space `[κ, ∞)`.** The entries of the patterns are independent
with mean `0`, variance `1` and third absolute moments at most `m`. If the replica-symmetric value
at the density `α` is negative for some field parameter `r ≥ 0` and `s = 𝔼 tanh² (z √r)`, then the
probability that `M ≥ α N` patterns have a common solution with margin `κ` is exponentially small in
`N`, uniformly in `M`. -/
theorem exists_forall_measureReal_exists_le_patternField_le_of_moments {m : ℝ}
    {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ} [∀ N a i, IsProbabilityMeasure (μ N a i)]
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hm : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ m)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    {κ : ℝ} (hα : 0 ≤ α)
    (h : ∃ r s : ℝ, 0 ≤ r ∧ s = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 ∧
      ∫ z, Real.log (2 * Real.cosh (z * √r)) ∂gaussianReal 0 1 - r * (1 - s) / 2 +
        α * ∫ z, Real.log ((gaussianReal 0 1).real {ξ | √s * z + √(1 - s) * ξ ∈ Ici κ})
          ∂gaussianReal 0 1 < 0) :
    ∃ A > 0, ∀ N M : ℕ, α * N ≤ M →
      (Measure.pi fun b : Fin M => Measure.pi (μ N b)).real
        {x | ∃ σ : Fin N → ℤˣ, ∀ b, κ ≤ patternField[N, σ, x b]} ≤ A * Real.exp (-(N / A)) := by
  obtain ⟨r, s, hr, hs, hneg⟩ := h
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  exact exists_forall_measureReal_exists_patternField_mem_le_of_hard_of_moments h3 hm h1 h2
    measurableSet_Ici (by rw [frontier_Ici]; exact measure_singleton _) hα hr hs hneg

/-! ### The field parameter for a given overlap -/

/-- The function `r ↦ 𝔼 log (2 cosh (z √r)) - r (1 - s) / 2` is concave on `(0, ∞)`. -/
theorem concaveOn_integral_log_two_mul_cosh_sqrt_sub (s : ℝ) :
    ConcaveOn ℝ (Ioi 0) fun r =>
      ∫ z, Real.log (2 * Real.cosh (z * √r)) ∂gaussianReal 0 1 - r * (1 - s) / 2 := by
  have hd (r : ℝ) (hr : 0 < r) : HasDerivAt
      (fun r => ∫ z, Real.log (2 * Real.cosh (z * √r)) ∂gaussianReal 0 1 - r * (1 - s) / 2)
      ((s - ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) / 2) r :=
    ((hasDerivAt_integral_log_two_cosh_sqrt hr).sub
      (((hasDerivAt_id' r).mul_const (1 - s)).div_const 2)).congr_deriv (by ring)
  refine AntitoneOn.concaveOn_of_hasDerivAt (convex_Ioi 0) isOpen_Ioi hd fun r hr r' hr' h => ?_
  have := strictMonoOn_integral_tanh_sq_sqrt.monotoneOn (mem_Ici_of_Ioi hr) (mem_Ici_of_Ioi hr') h
  linarith

/-- **The field parameter for a given overlap, from three values.** Let
`F r = 𝔼 log (2 cosh (z √r)) - r (1 - s) / 2`. If `0 < r₀ < r₁ < r₂` and `F r₁` is larger than
`F r₀` and `F r₂`, then there is `r ∈ (r₀, r₂)` with `s = 𝔼 tanh² (z √r)`, and `F r` exceeds `F r₁`
at most by the extrapolation of the secant lines of `F`. -/
theorem exists_integral_tanh_sq_eq_and_le_add_max {s r₀ r₁ r₂ : ℝ} {F : ℝ → ℝ}
    (hF : F = fun r => ∫ z, Real.log (2 * Real.cosh (z * √r)) ∂gaussianReal 0 1 - r * (1 - s) / 2)
    (h0 : 0 < r₀) (h01 : r₀ < r₁) (h12 : r₁ < r₂) (h1 : F r₀ < F r₁) (h2 : F r₂ < F r₁) :
    ∃ r ∈ Ioo r₀ r₂, s = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 ∧
      F r ≤ F r₁ + max ((F r₁ - F r₀) / (r₁ - r₀) * (r₂ - r₁))
        ((F r₁ - F r₂) / (r₂ - r₁) * (r₁ - r₀)) := by
  have hsub : Icc r₀ r₂ ⊆ Ioi 0 := fun r hr => h0.trans_le hr.1
  have hd (r : ℝ) (hr : 0 < r) : HasDerivAt F
      ((s - ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) / 2) r := by
    rw [hF]
    exact ((hasDerivAt_integral_log_two_cosh_sqrt hr).sub
      (((hasDerivAt_id' r).mul_const (1 - s)).div_const 2)).congr_deriv (by ring)
  have hconc : ConcaveOn ℝ (Icc r₀ r₂) F := by
    rw [hF]
    exact (concaveOn_integral_log_two_mul_cosh_sqrt_sub s).subset hsub (convex_Icc _ _)
  obtain ⟨r, hr, hm, hle⟩ := hconc.exists_isMaxOn_Ioo_le_add_max
    (fun r hr => (hd r (hsub hr)).continuousAt.continuousWithinAt) h01 h12 h1 h2
  refine ⟨r, hr, ?_, hle⟩
  have h := (hm.isLocalMax (Icc_mem_nhds hr.1 hr.2)).hasDerivAt_eq_zero (hd r (h0.trans hr.1))
  linarith

end SpinGlasses
