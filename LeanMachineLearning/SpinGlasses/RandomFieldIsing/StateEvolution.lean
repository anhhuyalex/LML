/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.StrongLawMixture
public import LeanMachineLearning.ForMathlib.Topology.Order.MonotoneTendstoOfRat
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# State evolution of the mean-field dynamics of the random field Ising model

Krzakala--Zdeborová, Exercise 2.3 (3).  The zero temperature algorithm updates all spins in
parallel, `S_i^{t+1} = sign (h_i + m^t)` with `m^t = N⁻¹ ∑_i S_i^t`.  Since `S_i^{t+1}` depends on
the previous configuration only through `m^t`, the dynamics of the magnetization is the iteration
of the empirical map `m ↦ N⁻¹ ∑_{i<N} ϕ (h_i + m)`; for the sign update `ϕ = sign`, and for the
finite temperature mean-field iteration `ϕ = tanh (β ·)`.  For i.i.d. fields `h_i ~ μ` the book's
state evolution is that these iterates converge to the iterates of the population map
`m ↦ ∫ ϕ (x + m) dμ (x)`.

* `SpinGlasses.ae_continuousAt_add_of_monotone`: a monotone function is continuous at `x + m` for
  almost every `x` when the law has no atoms.
* `SpinGlasses.continuous_integral_comp_add`: continuity of the population map.
* `SpinGlasses.ae_tendsto_iterate_inv_mul_sum`: **state evolution**, almost surely in the fields
  `h : ℕ → ℝ` (the first `N` fields form the system of size `N`), for every number `t` of sweeps.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace SpinGlasses

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ϕ : ℝ → ℝ}

/-- A monotone function has at most countably many discontinuities, so for a law without atoms it
is almost surely continuous at `x + m`, whatever the shift `m`. -/
theorem ae_continuousAt_add_of_monotone [NoAtoms μ] (hϕ : Monotone ϕ) (m : ℝ) :
    ∀ᵐ x ∂μ, ContinuousAt ϕ (x + m) := by
  have hT : {x : ℝ | ¬ContinuousAt ϕ x}.Countable := hϕ.countable_not_continuousAt
  have hnull : μ {x : ℝ | ¬ContinuousAt ϕ (x + m)} = 0 :=
    ((hT.image fun x => x - m).mono fun x hx => ⟨x + m, hx, by simp⟩).measure_zero μ
  exact measure_eq_zero_iff_ae_notMem.1 hnull |>.mono fun x hx => by simpa using hx

/-- **The population map of the dynamics is continuous.** For a bounded measurable `ϕ` that is
almost surely continuous at `x + m` for every `m` (for instance a continuous `ϕ`, or a monotone
`ϕ` and a law without atoms), `m ↦ ∫ ϕ (x + m) dμ (x)` is continuous. -/
theorem continuous_integral_comp_add (hϕ : Measurable ϕ) {C : ℝ} (hb : ∀ x, |ϕ x| ≤ C)
    (hc : ∀ m, ∀ᵐ x ∂μ, ContinuousAt ϕ (x + m)) :
    Continuous fun m : ℝ => ∫ x, ϕ (x + m) ∂μ := by
  refine continuous_iff_continuousAt.2 fun m₀ => ?_
  refine continuousAt_of_dominated (bound := fun _ => C) (Eventually.of_forall fun m => ?_)
    (Eventually.of_forall fun m => Eventually.of_forall fun x => ?_) (integrable_const C) ?_
  · exact (hϕ.comp (measurable_id.add_const m)).aestronglyMeasurable
  · simpa only [Real.norm_eq_abs] using hb _
  · filter_upwards [hc m₀] with x hx
    exact hx.comp_of_eq (continuous_const.add continuous_id).continuousAt (by simp)

/-- **State evolution** (Krzakala--Zdeborová, Exercise 2.3 (3)). Let `ϕ` be monotone and bounded,
with the population map `m ↦ ∫ ϕ (x + m) dμ (x)` continuous (see `continuous_integral_comp_add`).
For i.i.d. fields `h_i ~ μ`, almost surely, the `t`-th iterate of the empirical map
`m ↦ N⁻¹ ∑_{i<N} ϕ (h_i + m)` started at `m₀` converges, as the system size `N → ∞`, to the
`t`-th iterate of the population map. For `ϕ = sign` this says that `m^{t+1} = 𝔼 sign (h + m^t)`
describes the magnetization of the algorithm `S^{t+1}_i = sign (h_i + m^t)` started at `m₀`. -/
theorem ae_tendsto_iterate_inv_mul_sum (hmono : Monotone ϕ) {C : ℝ} (hb : ∀ x, |ϕ x| ≤ C)
    (hF : Continuous fun m : ℝ => ∫ x, ϕ (x + m) ∂μ) (m₀ : ℝ) (t : ℕ) :
    ∀ᵐ h ∂Measure.infinitePi (fun _ : ℕ => μ),
      Tendsto (fun N : ℕ => (fun m : ℝ => (N : ℝ)⁻¹ * ∑ i ∈ range N, ϕ (h i + m))^[t] m₀)
        atTop (𝓝 ((fun m : ℝ => ∫ x, ϕ (x + m) ∂μ)^[t] m₀)) := by
  have hq : ∀ᵐ h ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ q : ℚ,
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ i ∈ range N, ϕ (h i + q)) atTop
        (𝓝 (∫ x, ϕ (x + q) ∂μ)) := by
    rw [ae_all_iff]
    intro q
    have hm : Measurable fun x : ℝ => ϕ (x + q) := hmono.measurable.comp (measurable_id.add_const _)
    have hint : Integrable (fun x : ℝ => ϕ (x + q)) μ :=
      Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun x => by
        simpa only [Real.norm_eq_abs] using hb _)
    have := ae_tendsto_mean_infinitePi μ hm hint
    filter_upwards [this] with h hh using by simpa only using hh
  induction t with
  | zero => exact Eventually.of_forall fun h => by simpa using tendsto_const_nhds
  | succ t ih =>
    filter_upwards [ih, hq] with h hh hqh
    simp only [Function.iterate_succ_apply']
    refine tendsto_apply_of_monotone_of_tendsto_rat (u := fun (N : ℕ) (m : ℝ) =>
      (N : ℝ)⁻¹ * ∑ i ∈ range N, ϕ (h i + m)) (fun N m m' hmm => ?_) hqh hh hF.continuousAt
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hmono (by linarith))
      (inv_nonneg.2 (Nat.cast_nonneg N))

end SpinGlasses
