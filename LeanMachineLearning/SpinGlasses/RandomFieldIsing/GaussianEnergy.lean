/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.RandomFieldIsing.EnergyLimit
import LeanMachineLearning.ForMathlib.Order.Filter.Extr
import LeanMachineLearning.ForMathlib.Analysis.Calculus.StrictConcaveUniqueMaximizer
import LeanMachineLearning.ForMathlib.Analysis.Calculus.UniqueMaximizerEnvelope
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiNeg
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianAffineDerivative
import Mathlib.Analysis.Convex.Deriv

/-!
# The energy of the random field Ising model with Gaussian fields

Krzakala--Zdeborová, Section 2.2.3, (2.2). Let the fields have the law `N(0, Δ)`. The formula for
the energy needs the derivative of the limit `V β = sup_m Φ_RS (β, m)` of the free entropy. For
Gaussian fields this derivative exists at every `β > 0`, because the maximizer `m*` is unique up to
its sign:

* the function `g m = 𝔼 tanh (β (h + m))` is strictly concave on `[0, ∞)`
  (`SpinGlasses.strictConcaveOn_integral_tanh_gaussianReal`);
* so `Φ_RS (β, ·)` has at most one maximizer `m ≥ 0`
  (`SpinGlasses.eq_of_isMaxOn_rfim_rs_potential_gaussianReal`): the points of `[0, ∞)` with
  derivative zero are the solutions of `g m = m`, and `0` is a solution;
* the envelope theorem gives the derivative of `V`
  (`SpinGlasses.differentiableAt_iSup_rfim_rs_potential_gaussianReal`), and then the limit of the
  energy (`SpinGlasses.tendsto_inv_mul_integral_rfim_energy_gaussianReal`).

For a general field law there can be maximizers with different absolute values, and this argument
does not apply. So `SpinGlasses.tendsto_inv_mul_integral_rfim_energy` has the differentiability as a
hypothesis.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace SpinGlasses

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

/-- For `h ~ N(0, v)` and `β > 0` the function `m ↦ 𝔼 tanh (β (h + m))` is strictly concave on
`[0, ∞)`. -/
theorem strictConcaveOn_integral_tanh_gaussianReal (v : ℝ≥0) {β : ℝ} (hβ : 0 < β) :
    StrictConcaveOn ℝ (Ici 0) fun m => ∫ h, Real.tanh (β * (h + m)) ∂gaussianReal 0 v := by
  have hd := hasDerivAt_integral_tanh_mul_add (μ := gaussianReal 0 v)
    (memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)) β
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
    (fun m _ => (hd m).continuousAt.continuousWithinAt) fun a ha b hb hab => ?_
  rw [interior_Ici, mem_Ioi] at ha hb
  rw [(hd a).deriv, (hd b).deriv, ← sub_pos]
  have hi : ∀ m, Integrable (fun h => β * (1 - Real.tanh (β * (h + m)) ^ 2)) (gaussianReal 0 v) :=
    fun m => (Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
      (ae_of_all _ fun z => Real.abs_one_sub_tanh_sq_le _)).const_mul β
  rw [← integral_sub (hi a) (hi b)]
  -- the difference of the derivatives is the mean of an odd function of `h + (a + b) / 2`
  have key := integral_comp_add_gaussianReal_pos_of_odd (v := v) (m := (a + b) / 2)
    (ψ := fun x => β * (1 - Real.tanh (β * (x - (b - a) / 2)) ^ 2) -
      β * (1 - Real.tanh (β * (x + (b - a) / 2)) ^ 2)) (fun x => ?_) (fun x hx => ?_)
      (by linarith) ?_
  · convert key using 5 <;> ring_nf
  · rw [show β * (-x - (b - a) / 2) = -(β * (x + (b - a) / 2)) by ring,
      show β * (-x + (b - a) / 2) = -(β * (x - (b - a) / 2)) by ring, Real.tanh_neg, Real.tanh_neg]
    ring
  · have h1 : |Real.tanh (β * (x - (b - a) / 2))| < Real.tanh (β * (x + (b - a) / 2)) := by
      rw [abs_lt, ← Real.tanh_neg]
      exact ⟨Real.strictMono_tanh (by nlinarith [mul_pos hβ hx]),
        Real.strictMono_tanh (by nlinarith)⟩
    have h2 := sq_lt_sq' (abs_lt.1 h1).1 (abs_lt.1 h1).2
    rw [← mul_sub]
    exact mul_pos hβ (by linarith)
  · refine ((hi a).sub (hi b)).congr (ae_of_all _ fun h => ?_)
    simp only [Pi.sub_apply]
    ring_nf

/-- The potential `Φ_RS (β, ·)` for Gaussian fields is an even function. -/
theorem rfim_rs_potential_gaussianReal_neg (v : ℝ≥0) (β m : ℝ) :
    -(β * (-m) ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + -m))) ∂gaussianReal 0 v =
      -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂gaussianReal 0 v := by
  rw [neg_sq, ← integral_comp_neg_gaussianReal]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  beta_reduce
  rw [← Real.cosh_neg]
  ring_nf

/-- **The replica-symmetric potential for Gaussian fields has at most one maximizer `m ≥ 0`**, for
every `β > 0`. -/
theorem eq_of_isMaxOn_rfim_rs_potential_gaussianReal (v : ℝ≥0) {β : ℝ} (hβ : 0 < β) {a b : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : IsMaxOn (fun m => -(β * m ^ 2 / 2) +
      ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂gaussianReal 0 v) univ a)
    (hb : IsMaxOn (fun m => -(β * m ^ 2 / 2) +
      ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂gaussianReal 0 v) univ b) : a = b := by
  have hμ : Integrable id (gaussianReal 0 v) :=
    memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
  refine eq_of_isMaxOn_of_strictConcaveOn_of_hasDerivAt hβ.ne'
    (strictConcaveOn_integral_tanh_gaussianReal v hβ) ?_ (fun m => ?_) ha0 hb0 ha hb
  · have h := integral_comp_neg_gaussianReal v fun h => Real.tanh (β * h)
    simp only [mul_neg, Real.tanh_neg, integral_neg] at h
    simp only [add_zero]
    linarith
  · have h := hasDerivAt_rfim_rs_potential (integrable_id_map_mul hμ β) β m
    have hT : ∫ x, Real.tanh (x + β * m) ∂((gaussianReal 0 v).map (β * ·)) =
        ∫ h, Real.tanh (β * (h + m)) ∂gaussianReal 0 v := by
      rw [integral_map (by fun_prop) (by fun_prop : Continuous _).aestronglyMeasurable]
      simp only [mul_add]
    simp only [integral_log_two_mul_cosh_map_mul, hT] at h
    exact h

/-- For every `b > 0` the potential `Φ_RS (b, ·)` for Gaussian fields has a maximizer in
`[0, 1]`. -/
theorem exists_mem_Icc_isMaxOn_rfim_rs_potential_gaussianReal (v : ℝ≥0) {b : ℝ} (hb : 0 < b) :
    ∃ m ∈ Icc (0 : ℝ) 1, IsMaxOn (fun m => -(b * m ^ 2 / 2) +
      ∫ h, Real.log (2 * Real.cosh (b * (h + m))) ∂gaussianReal 0 v) univ m := by
  have hμ : Integrable id (gaussianReal 0 v) :=
    memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
  obtain ⟨m, hm, he⟩ := exists_isMaxOn_rfim_rs_potential_and_eq_integral_tanh
    (integrable_id_map_mul hμ b) hb.le
  simp only [integral_log_two_mul_cosh_map_mul] at hm
  refine ⟨|m|, ⟨abs_nonneg m, ?_⟩, ?_⟩
  · rw [he]
    simpa using norm_integral_le_of_norm_le_const (μ := (gaussianReal 0 v).map (b * ·)) (C := 1)
      (f := fun x => Real.tanh (x + b * m)) (ae_of_all _ fun x => (Real.abs_tanh_lt_one _).le)
  · rcases abs_choice m with h | h
    · rwa [h]
    · rw [h]
      exact fun x hx => (hm hx).trans_eq (rfim_rs_potential_gaussianReal_neg v b m).symm

/-- **The limit of the free entropy is differentiable in `β`** for Gaussian fields, at every
`β > 0`. -/
theorem differentiableAt_iSup_rfim_rs_potential_gaussianReal (v : ℝ≥0) {β : ℝ} (hβ : 0 < β) :
    DifferentiableAt ℝ (fun b => ⨆ m : ℝ, -(b * m ^ 2 / 2) +
      ∫ h, Real.log (2 * Real.cosh (b * (h + m))) ∂gaussianReal 0 v) β := by
  have hμ : Integrable id (gaussianReal 0 v) :=
    memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
  have hi : ∀ a c : ℝ, Integrable (fun h : ℝ => a + c * (|h| + 1)) (gaussianReal 0 v) := fun a c =>
    (integrable_const a).add ((hμ.abs.add (integrable_const 1)).const_mul c)
  have hle : ∀ {m : ℝ}, m ∈ Icc (0 : ℝ) 1 → ∀ h : ℝ, |h + m| ≤ |h| + 1 := fun {m} hm h =>
    (abs_add_le h m).trans (add_le_add_right (abs_le.2 ⟨by linarith [hm.1], hm.2⟩) _)
  obtain ⟨m₀, hm₀, hmax₀⟩ := exists_mem_Icc_isMaxOn_rfim_rs_potential_gaussianReal v hβ
  have key := hasDerivAt_sSup_image_of_unique_isMaxOn (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (F := fun b m => -(b * m ^ 2 / 2) +
      ∫ h, Real.log (2 * Real.cosh (b * (h + m))) ∂gaussianReal 0 v)
    (F' := fun b m => -(m ^ 2 / 2) + ∫ h, (h + m) * Real.tanh (b * (h + m)) ∂gaussianReal 0 v)
    ?_ ?_ (fun b m _ => hasDerivAt_rfim_rs_potential_beta hμ m b) (h₀ := β) hm₀ fun m hm hmax =>
      eq_of_isMaxOn_rfim_rs_potential_gaussianReal v hβ hm.1 hm₀.1
        (fun x hx => (hmax₀ hx).trans (hmax hm₀)) hmax₀
  · refine (key.congr_of_eventuallyEq ((lt_mem_nhds hβ).mono fun b hb => ?_)).differentiableAt
    obtain ⟨m, hm, hmax⟩ := exists_mem_Icc_isMaxOn_rfim_rs_potential_gaussianReal v hb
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
  tendsto_inv_mul_integral_rfim_energy (memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)) hβ
    (differentiableAt_iSup_rfim_rs_potential_gaussianReal Δ hβ) hm

end SpinGlasses
