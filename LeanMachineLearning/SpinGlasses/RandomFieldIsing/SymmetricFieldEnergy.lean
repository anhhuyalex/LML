/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.RandomFieldIsing.EnergyLimit
public import Mathlib.MeasureTheory.Measure.Support
import LeanMachineLearning.ForMathlib.Analysis.Calculus.StrictConcaveUniqueMaximizer
import LeanMachineLearning.ForMathlib.Analysis.Calculus.UniqueMaximizerEnvelope
import LeanMachineLearning.ForMathlib.MeasureTheory.Group.IntegralOdd
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ReflectionOrder
import LeanMachineLearning.ForMathlib.Order.Filter.Extr
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianAffineDerivative
import Mathlib.Analysis.Convex.Deriv

/-!
# The energy of the random field Ising model with symmetric fields

Krzakala--Zdeborová, Section 2.2.3, (2.2). The formula for the energy needs the derivative of the
limit `V β = sup_m Φ_RS (β, m)` of the free entropy.

* The derivative exists if the maximizer is unique
  (`SpinGlasses.differentiableAt_iSup_rfim_rs_potential`). Then the energy converges
  (`SpinGlasses.tendsto_inv_mul_integral_rfim_energy_of_unique`).
* For a symmetric law of the fields the maximizers are `±m*`. The maximizer `m* ≥ 0` is unique if
  the function `g m = 𝔼 tanh (β (h + m))` is strictly concave on `[0, ∞)`: the critical points are
  the solutions of `g m = m`, and `0` is a solution (`SpinGlasses.eq_of_isMaxOn_rfim_rs_potential`).
* This concavity holds if the law, moved to the right, gives to every set on the positive side at
  least the mass of its mirror image (`SpinGlasses.strictConcaveOn_integral_tanh`). Symmetric
  unimodal densities have this property, for example the Gaussian fields of the notes
  (`SpinGlasses.tendsto_inv_mul_integral_rfim_energy_gaussianReal`).

For a general law there can be maximizers with different absolute values, and this argument does not
apply. So `SpinGlasses.tendsto_inv_mul_integral_rfim_energy` has the differentiability as a
hypothesis.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace SpinGlasses

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-! ### The potential -/

/-- The derivative of `m ↦ 𝔼 tanh (β (h + m))` is `𝔼 [β (1 - tanh² (β (h + m)))]`. -/
theorem hasDerivAt_integral_tanh_mul_add {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable id μ) (β m : ℝ) :
    HasDerivAt (fun m => ∫ h, Real.tanh (β * (h + m)) ∂μ)
      (∫ h, β * (1 - Real.tanh (β * (h + m)) ^ 2) ∂μ) m := by
  have h := hasDerivAt_integral_comp_add_mul (μ := μ) (k := 0) (C := |β|) (t := m)
    (f := fun y => Real.tanh (β * y)) (f' := fun y => β * (1 - Real.tanh (β * y) ^ 2))
    (m := id) (m' := fun _ => 1) (σ := fun _ => 1) (σ' := fun _ => 0)
    (by simpa using memLp_one_iff_integrable.2 hμ)
    (fun y => (((Real.hasDerivAt_tanh (β * y)).comp y
      ((hasDerivAt_id y).const_mul β))).congr_deriv (by rw [mul_one, mul_comm]))
    (.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
      (ae_of_all _ fun z => (Real.abs_tanh_lt_one _).le))
    (fun y => by
      rw [pow_zero, mul_one, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_one_sub_tanh_sq_le _))
    (.of_forall hasDerivAt_id) (.of_forall fun s => hasDerivAt_const s _) continuousAt_const
    continuousAt_const
  simpa [add_comm] using h

/-- The derivative of the replica-symmetric potential `Φ_RS (β, ·)`. -/
theorem hasDerivAt_rfim_rs_potential_comp_mul (hμ : Integrable id μ) (β m : ℝ) :
    HasDerivAt (fun m => -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ)
      (β * (∫ h, Real.tanh (β * (h + m)) ∂μ - m)) m := by
  have h := hasDerivAt_rfim_rs_potential (integrable_id_map_mul hμ β) β m
  have hT : ∫ x, Real.tanh (x + β * m) ∂(μ.map (β * ·)) = ∫ h, Real.tanh (β * (h + m)) ∂μ := by
    rw [integral_map (by fun_prop) (by fun_prop : Continuous _).aestronglyMeasurable]
    simp only [mul_add]
  simp only [integral_log_two_mul_cosh_map_mul, hT] at h
  exact h

/-- The maximizers of the replica-symmetric potential are in `[-1, 1]`. -/
theorem abs_le_one_of_isMaxOn_rfim_rs_potential (hμ : Integrable id μ) {β : ℝ} (hβ : β ≠ 0) {m : ℝ}
    (hm : IsMaxOn (fun m => -(β * m ^ 2 / 2) +
      ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ) univ m) : |m| ≤ 1 := by
  have h := (mul_eq_zero.1 ((hm.isLocalMax univ_mem).hasDerivAt_eq_zero
    (hasDerivAt_rfim_rs_potential_comp_mul hμ β m))).resolve_left hβ
  rw [← sub_eq_zero.1 h]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
    (f := fun h => Real.tanh (β * (h + m))) (ae_of_all _ fun x => (Real.abs_tanh_lt_one _).le)

/-- For symmetric fields the potential `Φ_RS (β, ·)` is an even function. -/
theorem rfim_rs_potential_neg (μ : Measure ℝ) [μ.IsNegInvariant] (β m : ℝ) :
    -(β * (-m) ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + -m))) ∂μ =
      -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ := by
  rw [neg_sq, ← integral_neg_eq_self]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  beta_reduce
  rw [← Real.cosh_neg]
  ring_nf

/-- For symmetric fields and `β > 0` the potential `Φ_RS (β, ·)` has a maximizer in `[0, 1]`. -/
theorem exists_mem_Icc_isMaxOn_rfim_rs_potential [μ.IsNegInvariant] (hμ : Integrable id μ) {β : ℝ}
    (hβ : 0 < β) : ∃ m ∈ Icc (0 : ℝ) 1, IsMaxOn (fun m => -(β * m ^ 2 / 2) +
      ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ) univ m := by
  obtain ⟨m, hm⟩ := exists_isMaxOn_rfim_rs_potential (integrable_id_map_mul hμ β) hβ
  simp only [integral_log_two_mul_cosh_map_mul] at hm
  refine ⟨|m|, ⟨abs_nonneg m, abs_le_one_of_isMaxOn_rfim_rs_potential hμ hβ.ne' hm⟩, ?_⟩
  rcases abs_choice m with h | h
  · rwa [h]
  · rw [h]
    exact fun x hx => (hm hx).trans_eq (rfim_rs_potential_neg μ β m).symm

/-! ### At most one maximizer `m ≥ 0` -/

/-- **Concavity.** Let the law of `h` be symmetric with `0` in its support. Suppose that the law of
`h + m`, `m > 0`, gives to every set on the positive side at least the mass of its mirror image.
Then `m ↦ 𝔼 tanh (β (h + m))` is strictly concave on `[0, ∞)`. -/
theorem strictConcaveOn_integral_tanh [μ.IsNegInvariant] (hμ : Integrable id μ)
    (h0 : 0 ∈ μ.support)
    (hu : ∀ m, 0 < m → (μ.map (· + m)).neg.restrict (Ioi 0) ≤ (μ.map (· + m)).restrict (Ioi 0))
    {β : ℝ} (hβ : 0 < β) :
    StrictConcaveOn ℝ (Ici 0) fun m => ∫ h, Real.tanh (β * (h + m)) ∂μ := by
  have hd := hasDerivAt_integral_tanh_mul_add hμ β
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
    (fun m _ => (hd m).continuousAt.continuousWithinAt) fun a ha b hb hab => ?_
  rw [interior_Ici, mem_Ioi] at ha hb
  rw [(hd a).deriv, (hd b).deriv, ← sub_pos]
  have hi : ∀ m, Integrable (fun h => β * (1 - Real.tanh (β * (h + m)) ^ 2)) μ :=
    fun m => (Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
      (ae_of_all _ fun z => Real.abs_one_sub_tanh_sq_le _)).const_mul β
  rw [← integral_sub (hi a) (hi b)]
  have hm : 0 < (a + b) / 2 := by linarith
  -- the difference of the derivatives is the mean of an odd function of `h + (a + b) / 2`
  let ψ : ℝ → ℝ := fun x => β * (1 - Real.tanh (β * (x - (b - a) / 2)) ^ 2) -
      β * (1 - Real.tanh (β * (x + (b - a) / 2)) ^ 2)
  have hψ : ∀ h, ψ (h + (a + b) / 2) = β * (1 - Real.tanh (β * (h + a)) ^ 2) -
      β * (1 - Real.tanh (β * (h + b)) ^ 2) := fun h => by simp only [ψ]; ring_nf
  have hψm : AEStronglyMeasurable ψ (μ.map (· + (a + b) / 2)) :=
    (by fun_prop : Continuous ψ).aestronglyMeasurable
  have key := integral_pos_of_odd (ν := μ.map (· + (a + b) / 2)) (ψ := ψ) (fun x => ?_)
    (fun x hx => ?_) ((integrable_map_measure hψm (by fun_prop)).2
      (((hi a).sub (hi b)).congr (ae_of_all _ fun h => (hψ h).symm))) (hu _ hm) ?_
  · rw [integral_map (by fun_prop) hψm] at key
    simpa only [hψ] using key
  · simp only [ψ]
    rw [show β * (-x - (b - a) / 2) = -(β * (x + (b - a) / 2)) by ring,
      show β * (-x + (b - a) / 2) = -(β * (x - (b - a) / 2)) by ring, Real.tanh_neg, Real.tanh_neg]
    ring
  · have h1 : |Real.tanh (β * (x - (b - a) / 2))| < Real.tanh (β * (x + (b - a) / 2)) := by
      rw [abs_lt, ← Real.tanh_neg]
      exact ⟨Real.strictMono_tanh (by nlinarith [mul_pos hβ hx]),
        Real.strictMono_tanh (by nlinarith)⟩
    have h2 := sq_lt_sq' (abs_lt.1 h1).1 (abs_lt.1 h1).2
    simp only [ψ]
    rw [← mul_sub]
    exact mul_pos hβ (by linarith)
  · exact Measure.map_add_Iio_lt_map_add_Ioi h0 hm

/-- **The replica-symmetric potential has at most one maximizer on `[0, ∞)`**, if the function
`m ↦ 𝔼 tanh (β (h + m))` is strictly concave on `[0, ∞)` and nonnegative at `0`. -/
theorem eq_of_isMaxOn_rfim_rs_potential (hμ : Integrable id μ) {β : ℝ} (hβ : 0 < β)
    (hg : StrictConcaveOn ℝ (Ici 0) fun m => ∫ h, Real.tanh (β * (h + m)) ∂μ)
    (h0 : 0 ≤ ∫ h, Real.tanh (β * h) ∂μ) {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : IsMaxOn (fun m => -(β * m ^ 2 / 2) +
      ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ) (Ici 0) a)
    (hb : IsMaxOn (fun m => -(β * m ^ 2 / 2) +
      ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ) (Ici 0) b) : a = b :=
  eq_of_isMaxOn_Ici_of_strictConcaveOn (c := fun _ => β)
    (hg.sub_convexOn (convexOn_id (convex_Ici 0))) (by simpa using h0)
    (fun m _ => (hasDerivAt_rfim_rs_potential_comp_mul hμ β m).continuousAt.continuousWithinAt)
    (fun _ _ => hβ.ne') (fun m _ => hasDerivAt_rfim_rs_potential_comp_mul hμ β m) ha0 hb0 ha hb

/-! ### The energy -/

/-- **The limit of the free entropy is differentiable at `β`, if the maximizer is unique.** The
maximizers only have to be unique in a compact set `K` that has a maximizer for every `b > 0`. For
symmetric fields `K = [0, 1]` is such a set. -/
theorem differentiableAt_iSup_rfim_rs_potential (hμ : Integrable id μ) {β : ℝ} (hβ : 0 < β)
    {K : Set ℝ} (hK : IsCompact K) (hK1 : K ⊆ Icc (-1) 1)
    (hex : ∀ b > 0, ∃ m ∈ K, IsMaxOn (fun m => -(b * m ^ 2 / 2) +
      ∫ h, Real.log (2 * Real.cosh (b * (h + m))) ∂μ) univ m)
    (huniq : ∀ m ∈ K, ∀ m' ∈ K, IsMaxOn (fun m => -(β * m ^ 2 / 2) +
      ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ) univ m → IsMaxOn (fun m =>
        -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ) univ m' → m = m') :
    DifferentiableAt ℝ (fun b => ⨆ m : ℝ, -(b * m ^ 2 / 2) +
      ∫ h, Real.log (2 * Real.cosh (b * (h + m))) ∂μ) β := by
  have hi : ∀ a c : ℝ, Integrable (fun h : ℝ => a + c * (|h| + 1)) μ := fun a c =>
    (integrable_const a).add ((hμ.abs.add (integrable_const 1)).const_mul c)
  have hle : ∀ {m : ℝ}, m ∈ K → ∀ h : ℝ, |h + m| ≤ |h| + 1 := fun {m} hm h =>
    (abs_add_le h m).trans (add_le_add_right (abs_le.2 (hK1 hm)) _)
  obtain ⟨m₀, hm₀, hmax₀⟩ := hex β hβ
  have key := hasDerivAt_sSup_image_of_unique_isMaxOn hK
    (F := fun b m => -(b * m ^ 2 / 2) +
      ∫ h, Real.log (2 * Real.cosh (b * (h + m))) ∂μ)
    (F' := fun b m => -(m ^ 2 / 2) + ∫ h, (h + m) * Real.tanh (b * (h + m)) ∂μ)
    ?_ ?_ (fun b m _ => hasDerivAt_rfim_rs_potential_beta hμ m b) (h₀ := β) hm₀ fun m hm hmax =>
      huniq m hm m₀ hm₀ (fun x hx => (hmax₀ hx).trans (hmax hm₀)) hmax₀
  · refine (key.congr_of_eventuallyEq ((lt_mem_nhds hβ).mono fun b hb => ?_)).differentiableAt
    obtain ⟨m, hm, hmax⟩ := hex b hb
    beta_reduce
    rw [(IsMaxOn.isGreatest_image (fun x _ => hmax (mem_univ x)) hm).csSup_eq]
    exact le_antisymm (ciSup_le fun x => hmax (mem_univ x))
      (le_ciSup (bddAbove_range_rfim_rs_potential hμ (le_of_lt hb)) m)
  · refine ContinuousOn.add (by fun_prop) fun p hp => ?_
    refine continuousWithinAt_of_dominated (bound := fun h => Real.log 2 + (|p.1| + 1) * (|h| + 1))
      (.of_forall fun q => (Real.continuous_log_two_mul_cosh.comp
        (by fun_prop)).aestronglyMeasurable) ?_ (hi _ _) (ae_of_all _ fun h =>
          (Real.continuous_log_two_mul_cosh.comp (by fun_prop)).continuousWithinAt)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((continuous_fst.abs.tendsto p).eventually_le_const (lt_add_one |p.1|))] with q hq hq1
    refine ae_of_all _ fun h => (Real.abs_log_two_mul_cosh_le _).trans ?_
    rw [abs_mul]
    exact add_le_add_right (mul_le_mul hq1 (hle hq.2 h) (abs_nonneg _) (by positivity)) _
  · refine ContinuousOn.add (by fun_prop) (continuousOn_of_dominated
      (bound := fun h => 0 + 1 * (|h| + 1))
      (fun q _ => (by fun_prop : Continuous _).aestronglyMeasurable) (fun q hq => ae_of_all _
        fun h => ?_) (hi _ _) (ae_of_all _ fun h => (by fun_prop : Continuous _).continuousOn))
    rw [norm_mul, zero_add, one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_tanh_lt_one _).le).trans (hle hq.2 h)

/-- **The energy of the random field Ising model with a unique maximizer** (Krzakala--Zdeborová,
(2.2)). Let the fields have a finite first moment, let `β > 0`, and let `m` be the only maximizer of
`Φ_RS (β, ·)`. Then the mean of `-H_N / N` under the Gibbs measure converges to
`𝔼 [(h + m) tanh (β (h + m))] - m² / 2`. -/
theorem tendsto_inv_mul_integral_rfim_energy_of_unique (hμ : Integrable id μ) {β m : ℝ}
    (hβ : 0 < β)
    (hm : ∀ x : ℝ, -(β * x ^ 2 / 2) +
      ∫ h, Real.log (2 * Real.cosh (β * (h + x))) ∂μ ≤
        -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ)
    (huniq : ∀ x, IsMaxOn (fun m => -(β * m ^ 2 / 2) +
      ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ) univ x → x = m) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ h : Fin N → ℝ, ∫ σ : Fin N → ℤˣ,
        (1 / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + ∑ i, ((σ i : ℤ) : ℝ) * h i)
        ∂(Measure.count.tilted fun σ => β * (1 / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          ∑ i, ((σ i : ℤ) : ℝ) * h i)) ∂(Measure.pi fun _ : Fin N => μ)) atTop
      (𝓝 (-(m ^ 2 / 2) + ∫ h, (h + m) * Real.tanh (β * (h + m)) ∂μ)) :=
  tendsto_inv_mul_integral_rfim_energy hμ hβ (differentiableAt_iSup_rfim_rs_potential hμ hβ
    isCompact_Icc subset_rfl (fun b hb => by
      obtain ⟨m, hm⟩ := exists_isMaxOn_rfim_rs_potential (integrable_id_map_mul hμ b) hb
      simp only [integral_log_two_mul_cosh_map_mul] at hm
      exact ⟨m, abs_le.1 (abs_le_one_of_isMaxOn_rfim_rs_potential hμ hb.ne' hm), hm⟩)
    fun x _ y _ hx hy => (huniq x hx).trans (huniq y hy).symm) hm

/-- **The energy of the random field Ising model with symmetric fields** (Krzakala--Zdeborová,
(2.2)). Let the law of the fields be symmetric with a finite first moment. Let `β > 0`, let
`m ↦ 𝔼 tanh (β (h + m))` be strictly concave on `[0, ∞)`, and let `m` be a maximizer of
`Φ_RS (β, ·)`. Then the mean of `-H_N / N` under the Gibbs measure converges to
`𝔼 [(h + m) tanh (β (h + m))] - m² / 2`. -/
theorem tendsto_inv_mul_integral_rfim_energy_of_strictConcaveOn [μ.IsNegInvariant]
    (hμ : Integrable id μ) {β m : ℝ} (hβ : 0 < β)
    (hg : StrictConcaveOn ℝ (Ici 0) fun m => ∫ h, Real.tanh (β * (h + m)) ∂μ)
    (hm : ∀ x : ℝ, -(β * x ^ 2 / 2) +
      ∫ h, Real.log (2 * Real.cosh (β * (h + x))) ∂μ ≤
        -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ h : Fin N → ℝ, ∫ σ : Fin N → ℤˣ,
        (1 / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + ∑ i, ((σ i : ℤ) : ℝ) * h i)
        ∂(Measure.count.tilted fun σ => β * (1 / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          ∑ i, ((σ i : ℤ) : ℝ) * h i)) ∂(Measure.pi fun _ : Fin N => μ)) atTop
      (𝓝 (-(m ^ 2 / 2) + ∫ h, (h + m) * Real.tanh (β * (h + m)) ∂μ)) :=
  tendsto_inv_mul_integral_rfim_energy hμ hβ (differentiableAt_iSup_rfim_rs_potential hμ hβ
    isCompact_Icc (Icc_subset_Icc_left (by norm_num))
    (fun _ => exists_mem_Icc_isMaxOn_rfim_rs_potential hμ) fun x hx y hy h1 h2 =>
      eq_of_isMaxOn_rfim_rs_potential hμ hβ hg
        (integral_eq_zero_of_odd μ fun h => by rw [mul_neg, Real.tanh_neg]).ge hx.1 hy.1
        (h1.of_subset (subset_univ _)) (h2.of_subset (subset_univ _))) hm

/-- For `h ~ N(0, v)` and `β > 0` the function `m ↦ 𝔼 tanh (β (h + m))` is strictly concave on
`[0, ∞)`. -/
theorem strictConcaveOn_integral_tanh_gaussianReal (v : ℝ≥0) {β : ℝ} (hβ : 0 < β) :
    StrictConcaveOn ℝ (Ici 0) fun m => ∫ h, Real.tanh (β * (h + m)) ∂gaussianReal 0 v :=
  strictConcaveOn_integral_tanh (memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1))
    (zero_mem_support_gaussianReal v) (fun _ hm => neg_map_add_gaussianReal_restrict_le v hm.le) hβ

/-- **The energy of the random field Ising model with Gaussian fields** (Krzakala--Zdeborová,
(2.2)). Let the fields be independent with the law `N(0, Δ)`, let `β > 0`, and let `m` be a
maximizer of `Φ_RS (β, ·)`. Then the mean of `-H_N / N` under the Gibbs measure converges to
`𝔼 [(h + m) tanh (β (h + m))] - m² / 2`. No differentiability is assumed. -/
theorem tendsto_inv_mul_integral_rfim_energy_gaussianReal (Δ : ℝ≥0) {β m : ℝ} (hβ : 0 < β)
    (hm : ∀ x : ℝ, -(β * x ^ 2 / 2) +
      ∫ h, Real.log (2 * Real.cosh (β * (h + x))) ∂gaussianReal 0 Δ ≤
        -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂gaussianReal 0 Δ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ h : Fin N → ℝ, ∫ σ : Fin N → ℤˣ,
        (1 / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + ∑ i, ((σ i : ℤ) : ℝ) * h i)
        ∂(Measure.count.tilted fun σ => β * (1 / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          ∑ i, ((σ i : ℤ) : ℝ) * h i)) ∂(Measure.pi fun _ : Fin N => gaussianReal 0 Δ)) atTop
      (𝓝 (-(m ^ 2 / 2) + ∫ h, (h + m) * Real.tanh (β * (h + m)) ∂gaussianReal 0 Δ)) :=
  tendsto_inv_mul_integral_rfim_energy_of_strictConcaveOn
    (memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)) hβ
    (strictConcaveOn_integral_tanh_gaussianReal Δ hβ) hm

end SpinGlasses
