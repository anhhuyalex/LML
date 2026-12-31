/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.RandomFieldIsing.EnergyLimit
public import Mathlib.Probability.CDF
import LeanMachineLearning.ForMathlib.Analysis.Calculus.StrictConcaveUniqueMaximizer
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LipschitzTranslate
import LeanMachineLearning.ForMathlib.Probability.CDFDerivative
import LeanMachineLearning.SpinGlasses.RandomFieldIsing.SymmetricFieldEnergy
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Topology.Compactness.Compact
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The magnetization of the random field Ising model at zero temperature

Krzakala--Zdeborová, Section 2.2.3, (2.3). The notes obtain the energy of the ground state from the
energy at `β < ∞`: `tanh (β (h + m))` becomes `sign (h + m)`. But the maximizer `m* (β)` depends
on `β`. This file proves that it converges.

* `SpinGlasses.tendsto_maximizer_rfim_rs_potential`: let the fields have a finite first moment. If
  the potential at zero temperature, `𝔼 |h + m| - m² / 2`, has only one maximizer in a closed set,
  then the maximizers `m* (β)` in this set converge to it as `β → ∞`. The potentials at `β` and at
  zero temperature differ by at most `log 2 / β`, so `m* (β)` is an approximate maximizer at zero
  temperature.
* `SpinGlasses.eq_of_isMaxOn_integral_abs_add`: the potential at zero temperature has at most one
  maximizer `m ≥ 0`, if the distribution function of the fields is strictly convex on `(-∞, 0]` and
  at most `1 / 2` at `0`.
* `SpinGlasses.exists_tendsto_maximizer_rfim_rs_potential_gaussianReal`: Gaussian fields, the case
  of the notes.
* `SpinGlasses.tendsto_rfim_ground_state_energy_of_isMaxOn`: the energy of the ground state in terms
  of a maximizer at zero temperature.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal Pointwise

namespace SpinGlasses

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- `m ↦ 𝔼 |h + m|` is continuous. -/
theorem continuous_integral_abs_add (hμ : Integrable id μ) : Continuous fun m => ∫ h, |h + m| ∂μ :=
  (LipschitzWith.lipschitzWith_integral_comp_add (φ := fun x : ℝ => |x|) (C := 1)
    (.of_dist_le_mul fun x y => by simpa [Real.dist_eq] using abs_abs_sub_abs_le x y)
    hμ.abs).2.continuous

/-- A maximizer of `Φ_RS (β, ·)` is a maximizer at zero temperature up to the error `log 2 / β`. -/
theorem sub_mul_inv_le_of_isMaxOn_rfim_rs_potential (hμ : Integrable id μ) {β m : ℝ} (hβ : 0 < β)
    (hm : IsMaxOn (fun x => -(β * x ^ 2 / 2) +
      ∫ h, Real.log (2 * Real.cosh (β * (h + x))) ∂μ) univ m) (y : ℝ) :
    -(y ^ 2 / 2) + ∫ h, |h + y| ∂μ - Real.log 2 * β⁻¹ ≤ -(m ^ 2 / 2) + ∫ h, |h + m| ∂μ := by
  let G : ℝ → ℝ := fun m => -(m ^ 2 / 2) + ∫ h, |h + m| ∂μ
  change G y - Real.log 2 * β⁻¹ ≤ G m
  have h1 : 0 ≤ _ - β * G y := (rfim_rs_potential_sub_mul_mem_Icc hμ hβ y).1
  have h2 : _ - β * G m ≤ Real.log 2 := (rfim_rs_potential_sub_mul_mem_Icc hμ hβ m).2
  have h3 := (sub_nonneg.1 h1).trans (hm (mem_univ y))
  have h4 : β * (Real.log 2 * β⁻¹) = Real.log 2 := by field_simp
  refine sub_le_iff_le_add.2 (le_of_mul_le_mul_left ?_ hβ)
  linarith [mul_add β (G m) (Real.log 2 * β⁻¹)]

/-- **The zero-temperature limit of the magnetization** (Krzakala--Zdeborová, (2.3)). Let `m₀` be a
maximizer of `𝔼 |h + m| - m² / 2`, the potential at zero temperature, and the only maximizer in the
closed set `S`. If `β i → ∞` and `m i ∈ S` is a maximizer of `Φ_RS (β i, ·)`, then `m i → m₀`. -/
theorem tendsto_maximizer_rfim_rs_potential (hμ : Integrable id μ) {ι : Type*} {l : Filter ι}
    {β m : ι → ℝ} (hβ : Tendsto β l atTop) {S : Set ℝ} (hS : IsClosed S) {m₀ : ℝ}
    (hm₀ : IsMaxOn (fun m => -(m ^ 2 / 2) + ∫ h, |h + m| ∂μ) univ m₀)
    (huniq : ∀ x ∈ S, IsMaxOn (fun m => -(m ^ 2 / 2) + ∫ h, |h + m| ∂μ) univ x → x = m₀)
    (hm : ∀ᶠ i in l, m i ∈ S ∧ IsMaxOn (fun x => -(β i * x ^ 2 / 2) +
      ∫ h, Real.log (2 * Real.cosh (β i * (h + x))) ∂μ) univ (m i)) :
    Tendsto m l (𝓝 m₀) := by
  let G : ℝ → ℝ := fun m => -(m ^ 2 / 2) + ∫ h, |h + m| ∂μ
  have hG : Continuous G := .add (by fun_prop) (continuous_integral_abs_add hμ)
  refine ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).inter_right hS).tendsto_nhds_of_unique_preimage
    hG.continuousOn (fun x hx h => huniq x hx.2 fun y hy => (hm₀ hy).trans_eq h.symm) ?_ ?_
  · filter_upwards [hm, hβ.eventually_gt_atTop 0] with i h hi
    exact ⟨abs_le.1 (abs_le_one_of_isMaxOn_rfim_rs_potential hμ hi.ne' h.2), h.1⟩
  -- the maximizers at `β` are approximate maximizers at zero temperature
  · have hε : Tendsto (fun i => G m₀ - Real.log 2 * (β i)⁻¹) l (𝓝 (G m₀)) := by
      simpa using ((tendsto_inv_atTop_zero.comp hβ).const_mul (Real.log 2)).const_sub (G m₀)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hε tendsto_const_nhds ?_
      (.of_forall fun i => hm₀ (mem_univ (m i)))
    filter_upwards [hm, hβ.eventually_gt_atTop 0] with i h hi
    exact sub_mul_inv_le_of_isMaxOn_rfim_rs_potential hμ hi h.2 m₀

/-- **The potential at zero temperature has at most one maximizer on `[0, ∞)`**, if the distribution
function of the fields is strictly convex on `(-∞, 0]` and at most `1 / 2` at `0`. -/
theorem eq_of_isMaxOn_integral_abs_add (hμ : Integrable id μ)
    (hF : StrictConvexOn ℝ (Iic 0) (cdf μ)) (h0 : cdf μ 0 ≤ 1 / 2) {a b : ℝ} (ha0 : 0 ≤ a)
    (hb0 : 0 ≤ b) (ha : IsMaxOn (fun m => -(m ^ 2 / 2) + ∫ h, |h + m| ∂μ) (Ici 0) a)
    (hb : IsMaxOn (fun m => -(m ^ 2 / 2) + ∫ h, |h + m| ∂μ) (Ici 0) b) : a = b := by
  have hs : ∀ m, 0 < m → μ {-m} = 0 := fun m hm =>
    (Measure.continuousAt_cdf_iff _ _).1
      (((hF.convexOn.subset Iio_subset_Iic_self (convex_Iio 0)).continuousOn
        isOpen_Iio).continuousAt (Iio_mem_nhds (neg_lt_zero.2 hm)))
  have hG : StrictConcaveOn ℝ (Ici 0) fun m => 1 - 2 * cdf μ (-m) - m := by
    refine ⟨convex_Ici 0, fun x hx y hy hxy s t hs ht hst => ?_⟩
    have h := hF.2 (neg_nonpos.2 hx) (neg_nonpos.2 hy) (neg_injective.ne hxy) hs ht hst
    rw [smul_neg, smul_neg, ← neg_add] at h
    simp only [smul_eq_mul] at h ⊢
    linear_combination 2 * h + hst
  refine eq_of_isMaxOn_Ici_of_strictConcaveOn (c := fun _ => 1) hG (by norm_num; linarith)
    (.add (by fun_prop) (continuous_integral_abs_add hμ).continuousOn) (fun _ _ => one_ne_zero)
    (fun m hm => ?_) ha0 hb0 ha hb
  rw [← integral_sign_add_eq (hs m hm)]
  exact (((hasDerivAt_pow 2 m).div_const 2).neg.add
    (hasDerivAt_integral_abs_add hμ (hs m hm))).congr_deriv (by ring)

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

/-- **The zero-temperature limit of the magnetization for symmetric fields** (Krzakala--Zdeborová,
(2.3)). Let the law of the fields be symmetric with a finite first moment, and let the potential at
zero temperature, `𝔼 |h + m| - m² / 2`, have at most one maximizer `m ≥ 0`. Then it has a maximizer
`m₀ ∈ [0, 1]`, and the maximizers `m β ≥ 0` of `Φ_RS (β, ·)` converge to `m₀` as `β → ∞`. -/
theorem exists_tendsto_maximizer_rfim_rs_potential [μ.IsNegInvariant] (hμ : Integrable id μ)
    (huniq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      IsMaxOn (fun m => -(m ^ 2 / 2) + ∫ h, |h + m| ∂μ) univ a →
      IsMaxOn (fun m => -(m ^ 2 / 2) + ∫ h, |h + m| ∂μ) univ b → a = b) :
    ∃ m₀ ∈ Icc (0 : ℝ) 1, IsMaxOn (fun m => -(m ^ 2 / 2) + ∫ h, |h + m| ∂μ) univ m₀ ∧
      ∀ m : ℝ → ℝ, (∀ᶠ β in atTop, 0 ≤ m β ∧ IsMaxOn (fun x => -(β * x ^ 2 / 2) +
        ∫ h, Real.log (2 * Real.cosh (β * (h + x))) ∂μ) univ (m β)) → Tendsto m atTop (𝓝 m₀) := by
  let G : ℝ → ℝ := fun m => -(m ^ 2 / 2) + ∫ h, |h + m| ∂μ
  have hG : Continuous G := .add (by fun_prop) (continuous_integral_abs_add hμ)
  obtain ⟨m₀, hm₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (hG.continuousOn (s := Icc (0 : ℝ) 1))
  -- for every `β` there is a point of `[0, 1]` that is optimal up to `log 2 / β`
  have hmax' : IsMaxOn G univ m₀ := fun y _ => by
    have h : Tendsto (fun β : ℝ => G y - Real.log 2 * β⁻¹) atTop (𝓝 (G y)) := by
      simpa using (tendsto_inv_atTop_zero.const_mul (Real.log 2)).const_sub (G y)
    refine le_of_tendsto h ((eventually_gt_atTop 0).mono fun β hβ => ?_)
    obtain ⟨x, hx, hx'⟩ := exists_mem_Icc_isMaxOn_rfim_rs_potential hμ hβ
    exact (sub_mul_inv_le_of_isMaxOn_rfim_rs_potential hμ hβ hx' y).trans (hmax hx)
  exact ⟨m₀, hm₀, hmax', fun m hm => tendsto_maximizer_rfim_rs_potential hμ tendsto_id isClosed_Ici
    hmax' (fun x hx h => huniq x m₀ hx hm₀.1 h hmax') hm⟩

/-- **The zero-temperature limit of the magnetization for Gaussian fields** (Krzakala--Zdeborová,
(2.3)). Let the fields have the law `N(0, Δ)`. The potential at zero temperature,
`𝔼 |h + m| - m² / 2`, has exactly one maximizer `m₀ ≥ 0`, and the maximizers `m β ≥ 0` of
`Φ_RS (β, ·)` converge to `m₀` as `β → ∞`. -/
theorem exists_tendsto_maximizer_rfim_rs_potential_gaussianReal (Δ : ℝ≥0) :
    ∃ m₀ ∈ Icc (0 : ℝ) 1,
      (∀ x ≥ 0, IsMaxOn (fun m => -(m ^ 2 / 2) + ∫ h, |h + m| ∂gaussianReal 0 Δ) univ x ↔
        x = m₀) ∧
      ∀ m : ℝ → ℝ, (∀ᶠ β in atTop, 0 ≤ m β ∧ IsMaxOn (fun x => -(β * x ^ 2 / 2) +
          ∫ h, Real.log (2 * Real.cosh (β * (h + x))) ∂gaussianReal 0 Δ) univ (m β)) →
        Tendsto m atTop (𝓝 m₀) := by
  have hμ : Integrable id (gaussianReal 0 Δ) := IsGaussian.integrable_id
  have huniq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      IsMaxOn (fun m => -(m ^ 2 / 2) + ∫ h, |h + m| ∂gaussianReal 0 Δ) univ a →
      IsMaxOn (fun m => -(m ^ 2 / 2) + ∫ h, |h + m| ∂gaussianReal 0 Δ) univ b → a = b := by
    intro a b ha hb hma hmb
    rcases eq_or_ne Δ 0 with rfl | hΔ
    · -- without fields the potential is `|m| - m² / 2`
      have h1 : ∀ {m : ℝ}, 0 ≤ m → IsMaxOn (fun m => -(m ^ 2 / 2) +
          ∫ h, |h + m| ∂gaussianReal 0 0) univ m → m = 1 := fun {m} hm h => by
        have := h (mem_univ 1)
        simp [abs_of_nonneg hm] at this
        nlinarith [sq_nonneg (m - 1)]
      rw [h1 ha hma, h1 hb hmb]
    · refine eq_of_isMaxOn_integral_abs_add hμ (strictConvexOn_cdf_gaussianReal 0 hΔ) ?_ ha hb
        (hma.of_subset (subset_univ _)) (hmb.of_subset (subset_univ _))
      rw [cdf_eq_real, measureReal_def, ← Measure.measure_neg, show -Iic (0 : ℝ) = Ici 0 by simp,
        TauCeti.Probability.gaussianReal_zero_Ici_zero hΔ]
      simp
  obtain ⟨m₀, hm₀, hmax, h⟩ := exists_tendsto_maximizer_rfim_rs_potential hμ huniq
  exact ⟨m₀, hm₀, fun x hx => ⟨fun h1 => huniq x m₀ hx hm₀.1 h1 hmax, fun h1 => h1 ▸ hmax⟩, h⟩

end SpinGlasses
