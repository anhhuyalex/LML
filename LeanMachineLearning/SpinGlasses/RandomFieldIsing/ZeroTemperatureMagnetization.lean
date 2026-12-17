/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.RandomFieldIsing.EnergyLimit
import LeanMachineLearning.ForMathlib.Analysis.Calculus.StrictConcaveUniqueMaximizer
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiNeg
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedLaplace
import LeanMachineLearning.ForMathlib.Probability.CDFDerivative
import LeanMachineLearning.SpinGlasses.RandomFieldIsing.GaussianEnergy
import Mathlib.Analysis.Convex.Deriv

/-!
# The magnetization of the random field Ising model at zero temperature

Krzakala--Zdeborová, Section 2.2.3, (2.3). The notes obtain the energy of the ground state from the
energy at `β < ∞`: `tanh (β (h + m))` becomes `sign (h + m)`. But the maximizer `m* (β)` depends
on `β`. This file proves that it converges for Gaussian fields.

* `SpinGlasses.eq_of_isMaxOn_integral_abs_add_gaussianReal`: the potential at zero temperature,
  `𝔼 |h + m| - m² / 2`, has at most one maximizer `m ≥ 0`. Its derivative is `g m - m`, where
  `g m = 1 - 2 ℙ (h ≤ -m)` is strictly concave on `[0, ∞)`.
* `SpinGlasses.exists_tendsto_maximizer_rfim_rs_potential_gaussianReal`: the maximizers `m* (β) ≥ 0`
  converge to this maximizer as `β → ∞`. The potentials at `β` and at zero temperature differ by at
  most `log 2 / β`, so `m* (β)` is an approximate maximizer at zero temperature.
* `SpinGlasses.tendsto_rfim_ground_state_energy_of_isMaxOn`: the energy of the ground state in terms
  of a maximizer at zero temperature, for every field law with a finite first moment.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace SpinGlasses

/-- The potential at zero temperature is even for Gaussian fields. -/
theorem integral_abs_add_neg_gaussianReal (v : ℝ≥0) (m : ℝ) :
    ∫ h, |h + -m| ∂gaussianReal 0 v = ∫ h, |h + m| ∂gaussianReal 0 v := by
  rw [← integral_comp_neg_gaussianReal]
  exact integral_congr_ae (ae_of_all _ fun h => by beta_reduce; rw [← neg_add, abs_neg])

/-- **The potential at zero temperature `𝔼 |h + m| - m² / 2` has at most one maximizer `m ≥ 0`**
for Gaussian fields. -/
theorem eq_of_isMaxOn_integral_abs_add_gaussianReal (v : ℝ≥0) {a b : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : IsMaxOn (fun m => -(m ^ 2 / 2) + ∫ h, |h + m| ∂gaussianReal 0 v) univ a)
    (hb : IsMaxOn (fun m => -(m ^ 2 / 2) + ∫ h, |h + m| ∂gaussianReal 0 v) univ b) : a = b := by
  have hμ : Integrable id (gaussianReal 0 v) := memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
  rcases eq_or_ne v 0 with rfl | hv
  · -- without fields the potential is `|m| - m² / 2`
    have h1 : ∀ {m : ℝ}, 0 ≤ m → IsMaxOn (fun m => -(m ^ 2 / 2) +
        ∫ h, |h + m| ∂gaussianReal 0 0) univ m → m = 1 := fun {m} hm h => by
      have := h (mem_univ 1)
      simp [abs_of_nonneg hm] at this
      nlinarith [sq_nonneg (m - 1)]
    rw [h1 ha0 ha, h1 hb0 hb]
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hA := hasDerivAt_integral_abs_add hμ
  refine eq_of_isMaxOn_of_strictConcaveOn_of_hasDerivAt (c := 1)
    (g := fun m => 1 - 2 * cdf (gaussianReal 0 v) (-m)) one_ne_zero ?_ ?_ (fun m => ?_)
    ha0 hb0 ha hb
  · have hd : ∀ m, HasDerivAt (fun m => 1 - 2 * cdf (gaussianReal 0 v) (-m))
        (2 * gaussianPDFReal 0 v m) m := fun m => by
      refine ((((hasDerivAt_cdf_gaussianReal 0 hv (-m)).comp m (hasDerivAt_neg m)).const_mul
        2).const_sub 1).congr_deriv ?_
      simp [gaussianPDFReal]
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
      (fun m _ => (hd m).continuousAt.continuousWithinAt) fun x hx y hy hxy => ?_
    rw [interior_Ici, mem_Ioi] at hx hy
    rw [(hd x).deriv, (hd y).deriv]
    have : (0 : ℝ) < v := by positivity
    simp only [gaussianPDFReal, sub_zero]
    gcongr
  · have h1 := (hA 0).congr_deriv rfl
    have h2 : HasDerivAt (fun m => ∫ h, |h + m| ∂gaussianReal 0 v)
        ((1 - 2 * cdf (gaussianReal 0 v) (-0)) * -1) 0 := by
      have := ((hA (-0)).congr_deriv (by rw [neg_zero])).comp (0 : ℝ) (hasDerivAt_neg 0)
      exact this.congr_of_eventuallyEq (.of_forall fun m =>
        (integral_abs_add_neg_gaussianReal v m).symm)
    linarith [h1.unique h2]
  · exact (((hasDerivAt_pow 2 m).div_const 2).neg.add (hA m)).congr_deriv (by ring)

/-- **The ground state energy in terms of the zero-temperature magnetization** (Krzakala--Zdeborová,
(2.3)). If `m` is a maximizer of `𝔼 |h + m| - m² / 2`, then the mean of `max_σ (-H_N (σ)) / N`
converges to `𝔼 [(h + m) sign (h + m)] - m² / 2`. -/
theorem tendsto_rfim_ground_state_energy_of_isMaxOn {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {m : ℝ}
    (hm : IsMaxOn (fun m => -(m ^ 2 / 2) + ∫ h, |h + m| ∂μ) univ m) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ h : Fin N → ℝ, Function.max (fun σ : Fin N → ℤˣ =>
        1 / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + ∑ i, ((σ i : ℤ) : ℝ) * h i)
        ∂(Measure.pi fun _ : Fin N => μ)) atTop
      (𝓝 (-(m ^ 2 / 2) + ∫ h, (h + m) * SignType.sign (h + m) ∂μ)) := by
  simp only [self_mul_sign]
  convert tendsto_rfim_ground_state_energy hμ using 2
  exact le_antisymm (le_ciSup (f := fun m => -(m ^ 2 / 2) + ∫ h, |h + m| ∂μ)
    ⟨_, forall_mem_range.2 fun x => hm (mem_univ x)⟩ m) (ciSup_le fun x => hm (mem_univ x))

/-- **The zero-temperature limit of the magnetization** (Krzakala--Zdeborová, (2.3)). Let the fields
have the law `N(0, Δ)`. The potential at zero temperature, `𝔼 |h + m| - m² / 2`, has exactly one
maximizer `m₀ ≥ 0`, and the maximizers `m β ≥ 0` of `Φ_RS (β, ·)` converge to `m₀` as `β → ∞`. -/
theorem exists_tendsto_maximizer_rfim_rs_potential_gaussianReal (Δ : ℝ≥0) :
    ∃ m₀ ∈ Icc (0 : ℝ) 1,
      IsMaxOn (fun m => -(m ^ 2 / 2) + ∫ h, |h + m| ∂gaussianReal 0 Δ) univ m₀ ∧
      ∀ m : ℝ → ℝ, (∀ᶠ β in atTop, 0 ≤ m β ∧ IsMaxOn (fun x => -(β * x ^ 2 / 2) +
          ∫ h, Real.log (2 * Real.cosh (β * (h + x))) ∂gaussianReal 0 Δ) univ (m β)) →
        Tendsto m atTop (𝓝 m₀) := by
  have hμ : Integrable id (gaussianReal 0 Δ) := memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
  let G : ℝ → ℝ := fun m => -(m ^ 2 / 2) + ∫ h, |h + m| ∂gaussianReal 0 Δ
  have hG : Continuous G := by
    refine .add (by fun_prop) (LipschitzWith.continuous (K := 1) (.of_dist_le_mul fun x y => ?_))
    rw [NNReal.coe_one, one_mul, dist_eq_norm, ← integral_sub (f := fun h => |h + x|)
      (g := fun h => |h + y|) (hμ.add (integrable_const x)).abs (hμ.add (integrable_const y)).abs]
    refine (norm_integral_le_of_norm_le_const (C := dist x y) (ae_of_all _ fun h => ?_)).trans
      (by simp)
    simpa [Real.dist_eq] using abs_abs_sub_abs_le (h + x) (h + y)
  -- the maximizers at `β` are approximate maximizers at zero temperature
  have key : ∀ {β x y : ℝ}, 0 < β → IsMaxOn (fun x => -(β * x ^ 2 / 2) +
      ∫ h, Real.log (2 * Real.cosh (β * (h + x))) ∂gaussianReal 0 Δ) univ x →
        G y - Real.log 2 * β⁻¹ ≤ G x := fun {β x y} hβ hx => by
    have h1 : 0 ≤ _ - β * G y := (rfim_rs_potential_sub_mul_mem_Icc hμ hβ y).1
    have h2 : _ - β * G x ≤ Real.log 2 := (rfim_rs_potential_sub_mul_mem_Icc hμ hβ x).2
    have h3 := sub_nonneg.1 h1 |>.trans (hx (mem_univ y))
    have h4 : β * (Real.log 2 * β⁻¹) = Real.log 2 := by field_simp
    refine sub_le_iff_le_add.2 (le_of_mul_le_mul_left ?_ hβ)
    linarith [mul_add β (G x) (Real.log 2 * β⁻¹)]
  have hε : Tendsto (fun β : ℝ => Real.log 2 * β⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (Real.log 2)
  obtain ⟨m₀, hm₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (hG.continuousOn (s := Icc (0 : ℝ) 1))
  have hmax' : IsMaxOn G univ m₀ := fun y _ => by
    have h := hε.const_sub (G y)
    rw [sub_zero] at h
    refine le_of_tendsto h ((eventually_gt_atTop 0).mono fun β hβ => ?_)
    obtain ⟨x, hx, hx'⟩ := exists_mem_Icc_isMaxOn_rfim_rs_potential_gaussianReal Δ hβ
    exact (key hβ hx').trans (hmax hx)
  refine ⟨m₀, hm₀, hmax', fun m hm => isCompact_Icc.tendsto_of_isMaxOn_of_le hG.continuousOn hmax
    (fun x hx h => eq_of_isMaxOn_integral_abs_add_gaussianReal Δ hx.1 hm₀.1
      (fun y hy => (hmax' hy).trans_eq h.symm) hmax') ?_ hε ?_⟩
  · filter_upwards [hm, eventually_gt_atTop 0] with β h hβ
    obtain ⟨x, hx, hx'⟩ := exists_mem_Icc_isMaxOn_rfim_rs_potential_gaussianReal Δ hβ
    rwa [eq_of_isMaxOn_rfim_rs_potential_gaussianReal Δ hβ h.1 hx.1 h.2 hx']
  · filter_upwards [hm, eventually_gt_atTop 0] with β h hβ using key hβ h.2

end SpinGlasses
