/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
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

omit [IsProbabilityMeasure μ] in
/-- A monotone function has at most countably many discontinuities, so for a law without atoms it
is almost surely continuous at `x + m`, whatever the shift `m`. -/
theorem ae_continuousAt_add_of_monotone [NullSingletonClass μ] (hϕ : Monotone ϕ) (m : ℝ) :
    ∀ᵐ x ∂μ, ContinuousAt ϕ (x + m) := by
  have hT : {x : ℝ | ¬ContinuousAt ϕ x}.Countable := hϕ.countable_not_continuousAt
  have hsub : {x : ℝ | ¬ContinuousAt ϕ (x + m)} ⊆
      (fun x => x - m) '' {x : ℝ | ¬ContinuousAt ϕ x} := fun x hx => ⟨x + m, hx, by simp⟩
  have hnull : μ {x : ℝ | ¬ContinuousAt ϕ (x + m)} = 0 :=
    ((hT.image fun x => x - m).mono hsub).measure_zero μ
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
  | zero => exact Eventually.of_forall fun h => by simp
  | succ t ih =>
    filter_upwards [ih, hq] with h hh hqh
    simp only [Function.iterate_succ_apply']
    refine tendsto_apply_of_monotone_of_tendsto_rat (u := fun (N : ℕ) (m : ℝ) =>
      (N : ℝ)⁻¹ * ∑ i ∈ range N, ϕ (h i + m)) (fun N m m' hmm => ?_) hqh hh hF.continuousAt
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hmono (by linarith))
      (inv_nonneg.2 (Nat.cast_nonneg N))

/-- **Monotone iterations converge to a fixed point.** If `F` is monotone and continuous, bounded
below, and `F m₀ ≤ m₀`, the iterates `F^[t] m₀` decrease to a fixed point of `F`. -/
theorem exists_tendsto_iterate_of_monotone {F : ℝ → ℝ} (hF : Monotone F) (hc : Continuous F)
    {m₀ : ℝ} (hm : F m₀ ≤ m₀) (hlow : ∃ b, ∀ x, b ≤ F x) :
    ∃ L, F L = L ∧ Tendsto (fun t : ℕ => F^[t] m₀) atTop (𝓝 L) := by
  obtain ⟨b, hb⟩ := hlow
  have hanti : Antitone fun t : ℕ => F^[t] m₀ := by
    refine antitone_nat_of_succ_le fun t => ?_
    induction t with
    | zero => simpa using hm
    | succ t ih =>
      simp only [Function.iterate_succ_apply'] at ih ⊢
      exact hF ih
  have hbdd : BddBelow (Set.range fun t : ℕ => F^[t] m₀) := by
    refine ⟨min b m₀, ?_⟩
    rintro _ ⟨t, rfl⟩
    cases t with
    | zero => exact min_le_right _ _
    | succ t => simpa only [Function.iterate_succ_apply'] using (min_le_left _ _).trans (hb _)
  have hlim := tendsto_atTop_ciInf hanti hbdd
  refine ⟨_, tendsto_nhds_unique ?_ ((tendsto_add_atTop_iff_nat 1).2 hlim), hlim⟩
  simpa only [Function.comp_def, Function.iterate_succ_apply'] using (hc.tendsto _).comp hlim

/-- **The dynamics performs a fixed point iteration of the mean-field equation**
(Krzakala--Zdeborová, Exercise 2.3 (3)). For `ϕ` monotone with `|ϕ| ≤ 1` and continuous
population map `F m = ∫ ϕ (x + m) dμ`, the iterates `F^[t] 1` started at full magnetization
decrease to a solution `L = ∫ ϕ (x + L) dμ` of the mean-field equation. -/
theorem exists_tendsto_iterate_integral_comp_add (hmono : Monotone ϕ) (hb : ∀ x, |ϕ x| ≤ 1)
    (hF : Continuous fun m : ℝ => ∫ x, ϕ (x + m) ∂μ) :
    ∃ L : ℝ, L = ∫ x, ϕ (x + L) ∂μ ∧
      Tendsto (fun t : ℕ => (fun m : ℝ => ∫ x, ϕ (x + m) ∂μ)^[t] 1) atTop (𝓝 L) := by
  have hint : ∀ m : ℝ, Integrable (fun x : ℝ => ϕ (x + m)) μ := fun m =>
    Integrable.of_bound (hmono.measurable.comp (measurable_id.add_const m)).aestronglyMeasurable 1
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb _)
  have hFm : Monotone fun m : ℝ => ∫ x, ϕ (x + m) ∂μ := fun m m' hmm =>
    integral_mono (hint m) (hint m') fun x => hmono (by linarith)
  have hbound : ∀ m : ℝ, |∫ x, ϕ (x + m) ∂μ| ≤ 1 := fun m => by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (C := 1) (f := fun x => ϕ (x + m))
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb _)
  obtain ⟨L, hL, hlim⟩ := exists_tendsto_iterate_of_monotone hFm hF
    (m₀ := 1) (le_trans (le_abs_self _) (hbound 1)) ⟨-1, fun m => (abs_le.1 (hbound m)).1⟩
  exact ⟨L, hL.symm, hlim⟩

/-- **State evolution of the zero temperature algorithm** (Exercise 2.3 (3)): for fields with a
law without atoms, the magnetization of `S^{t+1}_i = sign (h_i + m^t)` (the spin is `+1` when the
local field is nonnegative) after `t` parallel sweeps from the magnetization `m₀` converges almost
surely, as `N → ∞`, to the `t`-th iterate of `m ↦ 𝔼 sign (h + m)`. -/
theorem ae_tendsto_iterate_inv_mul_sum_sign [NullSingletonClass μ] (m₀ : ℝ) (t : ℕ) :
    ∀ᵐ h ∂Measure.infinitePi (fun _ : ℕ => μ),
      Tendsto (fun N : ℕ => (fun m : ℝ =>
          (N : ℝ)⁻¹ * ∑ i ∈ range N, if 0 ≤ h i + m then (1 : ℝ) else -1)^[t] m₀) atTop
        (𝓝 ((fun m : ℝ => ∫ x, (if 0 ≤ x + m then (1 : ℝ) else -1) ∂μ)^[t] m₀)) := by
  have hmono : Monotone fun x : ℝ => if 0 ≤ x then (1 : ℝ) else -1 := fun x y hxy => by
    dsimp only
    split_ifs <;> first | exact le_rfl | (exfalso; linarith) | norm_num
  have hb : ∀ x : ℝ, |(if 0 ≤ x then (1 : ℝ) else -1)| ≤ 1 := fun x => by split_ifs <;> simp
  exact ae_tendsto_iterate_inv_mul_sum (ϕ := fun x : ℝ => if 0 ≤ x then (1 : ℝ) else -1) hmono hb
    (continuous_integral_comp_add hmono.measurable hb (ae_continuousAt_add_of_monotone hmono)) m₀ t

/-- **State evolution of the finite temperature mean-field iteration**: for `β ≥ 0`, the
magnetization of `S^{t+1}_i = tanh (β (h_i + m^t))` converges almost surely to the `t`-th iterate
of `m ↦ 𝔼 tanh (β (h + m))`, the fixed points of which solve the replica symmetric equation
`m = 𝔼 tanh (β (h + m))` of Section 2.2.3. -/
theorem ae_tendsto_iterate_inv_mul_sum_tanh {β : ℝ} (hβ : 0 ≤ β) (m₀ : ℝ) (t : ℕ) :
    ∀ᵐ h ∂Measure.infinitePi (fun _ : ℕ => μ),
      Tendsto (fun N : ℕ => (fun m : ℝ =>
          (N : ℝ)⁻¹ * ∑ i ∈ range N, Real.tanh (β * (h i + m)))^[t] m₀) atTop
        (𝓝 ((fun m : ℝ => ∫ x, Real.tanh (β * (x + m)) ∂μ)^[t] m₀)) := by
  have hmono : Monotone fun x : ℝ => Real.tanh (β * x) := fun x y hxy =>
    Real.tanh_strictMono.monotone (mul_le_mul_of_nonneg_left hxy hβ)
  have hcont : Continuous fun x : ℝ => Real.tanh (β * x) :=
    Real.continuous_tanh.comp (continuous_const.mul continuous_id)
  have hb : ∀ x : ℝ, |Real.tanh (β * x)| ≤ 1 := fun x => (Real.abs_tanh_lt_one _).le
  exact ae_tendsto_iterate_inv_mul_sum (ϕ := fun x : ℝ => Real.tanh (β * x)) hmono hb
    (continuous_integral_comp_add hcont.measurable hb fun m =>
      Eventually.of_forall fun x => hcont.continuousAt) m₀ t

end SpinGlasses
