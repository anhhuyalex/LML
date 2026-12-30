/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.ScaledStdGaussianTail
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ExternalFieldShift
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.FreeEnergyConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.SoftConstraintTypicalDisorder

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapNotation
import TauCeti.Probability.Distributions.Gaussian.Density
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Convexity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Slightly violated constraints have the volume given by the free energy

Let `σ = b (x + b h g₀)` with `b = 1 / √(2 κ)` and a standard Gaussian vector `x`, as in the
Shcherbina-Tirozzi model with the external field written as a shift. Consider the constraints
`τ k ≤ N^{-1/2} ⟪g k, σ⟫`, with a threshold for each constraint, and steep smooth penalties `u k`
for them. This file shows that, with probability at least one half over the disorder, the points `x`
that violate the constraints by at most `η N` in the sum of the squares have at least the Gaussian
measure `exp (N (F - ε))`, if the mean free energy of the penalties is at least `F`.

The proof uses the concentration of the free energy and the bound for the violations under the Gibbs
measure of the penalties.

## Main results

* `SpinGlasses.exists_measurableSet_exp_le_stdGaussian_real_sum_violation_sq_le`: the lower bound.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Section 8.3.
-/

public section

open MeasureTheory ProbabilityTheory Set Module
open scoped Real RealInnerProductSpace SpinGlasses.ConstraintOverlaps SpinGlasses.DisorderNotation

namespace SpinGlasses

/-- The Gaussian measure of the points with `r N ≤ ‖x‖²`, for `r ≥ 4`. -/
private theorem stdGaussian_real_le_norm_sq_le (N : ℕ) {r : ℝ} (hr : 4 ≤ r) :
    (stdGaussian (ℝ^N)).real {x | r * N ≤ ‖x‖ ^ 2} ≤ Real.exp (-(r * N / 8)) := by
  have hr0 : 0 ≤ r * N := mul_nonneg (by linarith only [hr]) N.cast_nonneg
  have h := measureReal_scaled_stdGaussian_norm_ge_le_exp (E := ℝ^N) one_pos
    (Real.sqrt_nonneg (r * N)) (by
      rw [finrank_euclideanSpace_fin, Real.sq_sqrt hr0]
      linarith only [mul_le_mul_of_nonneg_right hr N.cast_nonneg])
  simp only [Real.sqrt_one, inv_one, one_smul, Measure.map_id', Real.sq_sqrt hr0, one_mul] at h
  refine (measureReal_mono fun x hx => ?_).trans h
  exact Real.sqrt_le_iff.2 ⟨norm_nonneg _, hx⟩

/-- An exponentially small quantity is at most `r` as soon as `K ^ 2 ≤ r n`. -/
private theorem mul_exp_neg_div_le_of_sq_le {K n r : ℝ} (hK : 0 < K) (hn : 0 < n)
    (h : K ^ 2 ≤ r * n) : K * Real.exp (-n / K) ≤ r := by
  have h1 : Real.exp (-n / K) ≤ K / n := by
    rw [neg_div, Real.exp_neg, ← inv_div n K]
    exact inv_anti₀ (by positivity) ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _))
  refine (mul_le_mul_of_nonneg_left h1 hK.le).trans ?_
  rw [mul_div_assoc', div_le_iff₀ hn]
  linarith only [h]

/-- The configuration `b (x + b h g₀)`. -/
local notation "conf[" κ ", " h ", " g₀ ", " x "]" =>
  (Real.sqrt (2 * κ))⁻¹ • (x + ((Real.sqrt (2 * κ))⁻¹ * h) • WithLp.toLp 2 g₀)

/-- The free energy of the potentials in terms of the Gaussian probability measure. -/
private theorem log_integral_exp_neg_shcherbinaTirozziHamiltonian_eq {N M : ℕ} {κ h : ℝ}
    (hκ : 0 < κ) {u : Fin M → ℝ → ℝ} (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k y, u k y ≤ 0)
    (d : Dis[N, M]) :
    Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)) =
      (N : ℝ) / 2 * Real.log (π / κ) + (h ^ 2 * ‖WithLp.toLp 2 d.2‖ ^ 2 / (4 * κ) +
        Real.log (∫ x : ℝ^N, Real.exp (∑ k, u k ((Real.sqrt N)⁻¹ * ⟪WithLp.toLp 2 (d.1 k),
          conf[κ, h, d.2, x]⟫)) ∂stdGaussian (ℝ^N))) := by
  have hZ := integral_exp_pos
    (integrable_exp_neg_shcherbinaTirozziHamiltonian (h := h) hκ hu hu0 d.1 d.2)
  rw [integral_exp_neg_shcherbinaTirozziHamiltonian_eq_shift hκ] at hZ ⊢
  have h1 : 0 < (π / κ) ^ ((N : ℝ) / 2) := by positivity
  have h2 := pos_of_mul_pos_right hZ h1.le
  have h3 := pos_of_mul_pos_right h2 (Real.exp_pos _).le
  rw [Real.log_mul h1.ne' h2.ne', Real.log_mul (Real.exp_pos _).ne' h3.ne', Real.log_exp,
    Real.log_rpow (by positivity)]

/-- The passage from the free energy for Lebesgue measure to the one for the Gaussian probability
measure. Here `E / n` is the mean free energy. -/
private theorem mul_le_of_le_of_lt {κ n F E X ε : ℝ} (hκ : 0 < κ) (hn : 0 < n)
    (h₁ : F ≤ n⁻¹ * E - Real.log (2 * π * Real.exp 1) / 2)
    (h₂ : -ε < n⁻¹ * (n / 2 * Real.log (π / κ) + X) - n⁻¹ * E) :
    n * (F + (1 + Real.log (2 * κ)) / 2 - ε) ≤ X := by
  rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_mul two_ne_zero Real.pi_ne_zero,
    Real.log_exp] at h₁
  have h4 (L : ℝ) : n⁻¹ * (n / 2 * L + X) = L / 2 + n⁻¹ * X := by field_simp
  rw [h4, Real.log_div Real.pi_ne_zero hκ.ne'] at h₂
  rw [Real.log_mul two_ne_zero hκ.ne', ← le_inv_mul_iff₀ hn]
  linarith only [h₁, h₂]

/-- **The partition function is typically at least its mean on the exponential scale.** If the mean
free energy is at least `F`, up to the normalization, then the partition function for the Gaussian
probability measure is at least `exp (N (F + (1 + log (2 κ)) / 2 - ε))` with probability at least
`7 / 8`, for all large `N`. -/
private theorem exists_measurableSet_mul_le_log {κ₀ κ₁ α₀ h₀ ε : ℝ} (hκ₀ : 0 < κ₀)
    (hα₀ : α₀ < 2) (hε : 0 < ε) (D : ℝ) :
    ∃ N₀ : ℕ, ∀ (N M : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ) (F : ℝ), N₀ ≤ N → κ₀ ≤ κ → κ ≤ κ₁ →
      |h| ≤ h₀ → (M : ℝ) ≤ α₀ * N → (∀ k y, u k y ≤ 0) → (∀ k y, -D * (1 + |y|) ≤ u k y) →
      (∀ k, Differentiable ℝ (u k)) → (∀ k y, |deriv (u k) y| ≤ D) →
      F ≤ (N : ℝ)⁻¹ * ∫ d : Dis[N, M], Real.log (∫ σ, Real.exp
        (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)) ∂law[N, M] -
          Real.log (2 * π * Real.exp 1) / 2 →
      ∃ A : Set Dis[N, M], MeasurableSet A ∧ law[N, M].real Aᶜ ≤ 1 / 8 ∧ ∀ d ∈ A,
        N * (F + (1 + Real.log (2 * κ)) / 2 - ε) ≤
          h ^ 2 * ‖WithLp.toLp 2 d.2‖ ^ 2 / (4 * κ) + Real.log (∫ x : ℝ^N, Real.exp (∑ k,
            u k ((Real.sqrt N)⁻¹ * ⟪WithLp.toLp 2 (d.1 k), conf[κ, h, d.2, x]⟫))
              ∂stdGaussian (ℝ^N)) := by
  obtain ⟨K, hK, hconcen⟩ :=
    exists_measureReal_abs_shcherbinaTirozzi_freeEnergy_sub_integral_ge_le κ₀ κ₁ h₀ D hκ₀ hε
  refine ⟨max 1 ⌈8 * K ^ 2⌉₊, fun N M κ h u F hN hκ hκ' hh hM hu0 hgrow hud hD hF => ?_⟩
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hn0 : (0 : ℝ) < N := Nat.cast_pos.2 hN1
  have hum (k : Fin M) : Measurable (u k) := (hud k).continuous.measurable
  have hbound := hconcen N M κ h u hκ hκ' hh (le_ten_mul_of_le_mul hα₀ hM) hN1 hu0 hgrow hud hD _
    rfl
  set m := ∫ e, (N : ℝ)⁻¹ * Real.log (∫ σ, Real.exp
    (-shcherbinaTirozziHamiltonian κ h u e.1 e.2 σ)) ∂law[N, M] with hm
  have hfm : Measurable fun d : Dis[N, M] => (N : ℝ)⁻¹ * Real.log (∫ σ, Real.exp
      (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)) :=
    ((measurable_shcherbinaTirozziHamiltonian κ h hum).neg.exp.stronglyMeasurable
      |>.integral_prod_right).measurable.log.const_mul _
  refine ⟨{d | |(N : ℝ)⁻¹ * Real.log (∫ σ, Real.exp
      (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)) - m| < ε},
    measurableSet_lt (continuous_abs.measurable.comp (hfm.sub_const m)) measurable_const, ?_,
    fun d hd => ?_⟩
  · refine (measureReal_mono fun d hd => (by
      simpa only [mem_compl_iff, mem_ofPred_eq, not_lt] using hd)).trans (hbound.trans
      (mul_exp_neg_div_le_of_sq_le hK hn0 ?_))
    have := (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans hN))
    linarith only [this]
  · have h1 := (abs_lt.1 hd.out).1
    rw [log_integral_exp_neg_shcherbinaTirozziHamiltonian_eq hκ0 hum hu0, hm,
      integral_const_mul] at h1
    exact mul_le_of_le_of_lt hκ0 hn0 hF h1

/-- A set that carries half of a partition function `Z ≥ exp (-C N)` still carries a quarter of it
inside the ball of squared radius `8 (C + 2) N`. -/
private theorem quarter_mul_le_real_inter_ball {N : ℕ} (hN : 0 < N) {C Z : ℝ} (hC : 0 ≤ C)
    (hZ : Real.exp (-(C * N)) ≤ Z) {p : ℝ^N → Prop}
    (h : 1 / 2 * Z ≤ (stdGaussian (ℝ^N)).real {x | p x}) :
    1 / 4 * Z ≤ (stdGaussian (ℝ^N)).real {x | p x ∧ ‖x‖ ^ 2 ≤ 8 * (C + 2) * N} := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hcover : {x : ℝ^N | p x} ⊆ {x | p x ∧ ‖x‖ ^ 2 ≤ 8 * (C + 2) * N} ∪
      {x | 8 * (C + 2) * N ≤ ‖x‖ ^ 2} := fun x hx =>
    (le_total (‖x‖ ^ 2) (8 * (C + 2) * N)).imp (fun h => ⟨hx, h⟩) id
  have h2 := (measureReal_mono (μ := stdGaussian (ℝ^N)) hcover).trans (measureReal_union_le _ _)
  have h3 := stdGaussian_real_le_norm_sq_le N (r := 8 * (C + 2)) (by linarith only [hC])
  have h4 : Real.exp (-(8 * (C + 2) * N / 8)) ≤ 1 / 4 * Z := by
    have h5 : Real.exp (-(8 * (C + 2) * N / 8)) = Real.exp (-(2 * N)) * Real.exp (-(C * N)) := by
      rw [← Real.exp_add]; ring_nf
    have h6 : Real.exp (-(2 * N)) ≤ 1 / 4 := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by norm_num) ?_
      have h7 := pow_le_pow_left₀ zero_le_two ((by norm_num : (2 : ℝ) = 1 + 1).trans_le
        (Real.add_one_le_exp (1 : ℝ))) 2
      rw [← Real.exp_natCast_mul] at h7
      refine le_trans ?_ (h7.trans (Real.exp_le_exp.2 ?_))
      · norm_num
      · push_cast; linarith only [h1]
    rw [h5]
    exact mul_le_mul h6 hZ (Real.exp_pos _).le (by norm_num)
  linarith only [h, h2, h3, h4]

/-- The coordinates of the disorder as vectors of Euclidean space, with a rescaled field. -/
private theorem measurePreserving_toLp_prod_smul (N M : ℕ) (a : ℝ) :
    MeasurePreserving (fun d : Dis[N, M] =>
        ((fun k => WithLp.toLp 2 (d.1 k), a • WithLp.toLp 2 d.2) : (Fin M → ℝ^N) × ℝ^N))
      law[N, M] ((Measure.pi fun _ : Fin M => stdGaussian (ℝ^N)).prod
        ((stdGaussian (ℝ^N)).map fun x => a • x)) := by
  have h1 : MeasurePreserving (WithLp.toLp 2 : (Fin N → ℝ) → ℝ^N)
      (Measure.pi fun _ : Fin N => gaussianReal 0 1) (stdGaussian (ℝ^N)) :=
    TauCeti.Probability.measurePreserving_toLp_pi_gaussianReal
  have h2 : MeasurePreserving (fun x : ℝ^N => a • x) (stdGaussian (ℝ^N))
      ((stdGaussian (ℝ^N)).map fun x => a • x) := ⟨by fun_prop, rfl⟩
  exact (measurePreserving_pi (fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (fun _ => stdGaussian (ℝ^N)) (f := fun _ => WithLp.toLp 2) fun _ => h1).prod (h2.comp h1)

/-- The external field is rarely larger than twice its typical length. -/
private theorem measureReal_not_norm_sq_le (N M : ℕ) (hN : 14 ≤ N) :
    law[N, M].real {d | ‖(WithLp.toLp 2 d.2 : ℝ^N)‖ ^ 2 ≤ 4 * N}ᶜ ≤ 1 / 8 := by
  have hmp : MeasurePreserving (fun d : Dis[N, M] =>
      (WithLp.toLp 2 d.2 : ℝ^N)) law[N, M] (stdGaussian (ℝ^N)) :=
    MeasurePreserving.comp TauCeti.Probability.measurePreserving_toLp_pi_gaussianReal
      measurePreserving_snd
  have hs : MeasurableSet {x : ℝ^N | 4 * N ≤ ‖x‖ ^ 2} :=
    measurableSet_le measurable_const (by fun_prop)
  have h1 := hmp.measureReal_preimage hs.nullMeasurableSet
  refine (measureReal_mono fun d hd => (by
    simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hd
    exact hd.le)).trans (h1.trans_le ?_)
  refine (stdGaussian_real_le_norm_sq_le N le_rfl).trans ?_
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (by norm_num) (le_trans ?_ (Real.add_one_le_exp _))
  have : (14 : ℝ) ≤ N := by exact_mod_cast hN
  linarith only [this]

/-- Three events whose complements have probability at most `1 / 8` occur together with probability
at least `1 / 2`. -/
private theorem half_le_measureReal_inter_inter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C : Set Ω} (hA : P.real Aᶜ ≤ 1 / 8) (hB : P.real Bᶜ ≤ 1 / 8)
    (hC : P.real Cᶜ ≤ 1 / 8) : 1 / 2 ≤ P.real (A ∩ (B ∩ C)) := by
  have h1 : (univ : Set Ω) ⊆ A ∩ (B ∩ C) ∪ (Aᶜ ∪ (Bᶜ ∪ Cᶜ)) := fun x _ => by
    simp only [mem_union, mem_inter_iff, mem_compl_iff]
    tauto
  have h2 := (measureReal_mono (μ := P) h1).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_union_le _ _)))))
  rw [probReal_univ] at h2
  linarith only [h2, hA, hB, hC]

/-- Elementary consequences of a lower bound `n (F - ε / 2) ≤ X + log Z`. -/
private theorem exp_le_of_le_add_log {n F ε C X Y Z : ℝ} (hn : 0 ≤ n) (hZ : 0 < Z)
    (hF : -C ≤ F) (hε : 4 ≤ ε * n) (hX : X ≤ Y * n) (h : n * (F - ε / 2) ≤ X + Real.log Z) :
    Real.exp (-((C + ε + Y) * n)) ≤ Z ∧
      Real.exp (n * (F - ε)) ≤ Real.exp X * (1 / 4 * Z) := by
  constructor
  · rw [← Real.le_log_iff_exp_le hZ]
    linarith only [mul_le_mul_of_nonneg_left hF hn, hε, hX, h]
  · have h1 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast
      linarith only [this]
    have h2 : 1 / 4 * Z = Real.exp (Real.log Z - Real.log 4) := by
      rw [Real.exp_sub, Real.exp_log hZ, Real.exp_log (by norm_num)]
      ring
    rw [h2, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    linarith only [h, h1, hε]

/-- The size of the shift and of the exponent of the external field. -/
private theorem field_bounds {N : ℕ} {κ₀ κ h h₀ : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) (hh : |h| ≤ h₀)
    {y : ℝ^N} (hy : ‖y‖ ^ 2 ≤ 4 * N) :
    h ^ 2 * ‖y‖ ^ 2 / (4 * κ) ≤ h₀ ^ 2 / κ₀ * N ∧
      ‖((Real.sqrt (2 * κ))⁻¹ * h) • y‖ ^ 2 ≤ h₀ ^ 2 / (2 * κ₀) * 4 * N := by
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hh2 : h ^ 2 / κ ≤ h₀ ^ 2 / κ₀ := div_le_div₀ (sq_nonneg _)
    (by rw [← sq_abs h]; exact pow_le_pow_left₀ (abs_nonneg _) hh 2) hκ₀ hκ
  have h1 := mul_le_mul hh2 hy (sq_nonneg _) (by positivity)
  constructor
  · rw [show h ^ 2 * ‖y‖ ^ 2 / (4 * κ) = h ^ 2 / κ * ‖y‖ ^ 2 / 4 by field_simp]
    linarith only [h1]
  · have e₁ : (2 * κ)⁻¹ * h ^ 2 * ‖y‖ ^ 2 = h ^ 2 / κ * ‖y‖ ^ 2 / 2 := by field_simp
    have e₂ : h₀ ^ 2 / (2 * κ₀) * 4 * N = h₀ ^ 2 / κ₀ * (4 * N) / 2 := by field_simp
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * κ), e₁, e₂]
    linarith only [h1]

/-- The partition function of a penalty is positive. -/
private theorem integral_exp_sum_inner_pos {N M : ℕ} {u : Fin M → ℝ → ℝ}
    (hum : ∀ k, Monotone (u k)) (hu0 : ∀ k y, u k y ≤ 0) (g : Fin M → ℝ^N) (b : ℝ) (m : ℝ^N) :
    0 < ∫ x, Real.exp (∑ k, u k ((Real.sqrt N)⁻¹ * ⟪g k, b • (x + m)⟫)) ∂stdGaussian (ℝ^N) := by
  refine integral_exp_pos (Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun x => ?_))
  · exact (Finset.measurable_sum _ fun k _ =>
      (hum k).measurable.comp (by fun_prop)).exp.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (Finset.sum_nonpos fun k _ => hu0 k _)

/-- **Slightly violated constraints have the volume given by the free energy.** Fix a compact set of
the parameters with load less than two, bounds `T, C ≥ 0` and `ε > 0`. There is `ρ ≥ 0` such that,
for every `η > 0`, there is a steepness `δ > 0` with the following property. Let the concave
nondecreasing penalties `u k ≤ 0` satisfy `τ k - y ≤ δ (1 - u k y)` for all `y`, with thresholds
such that `∑ k, (τ k)₊ ^ 4 ≤ T N`. Let `F + (1 + log (2 κ)) / 2 ≥ -C`, and let the mean free energy
of the penalties, without its constant `log (2 π e) / 2`, be at least `F`. Then, for all large `N`,
the following holds with probability at least `1 / 2`: `‖g₀‖² ≤ 4 N`, and the points `x` with
`‖x‖² ≤ ρ N` that violate the constraints by at most `η N` in the sum of the squares have
partition function at least `exp (N (F + (1 + log (2 κ)) / 2 - ε))`. How large `N` must be depends
also on the bound `D` for the penalties. -/
theorem exists_measurableSet_exp_le_stdGaussian_real_sum_violation_sq_le
    {κ₀ κ₁ α₀ h₀ T C ε : ℝ} (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hT : 0 ≤ T) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ η > 0, ∃ δ > 0, ∀ D : ℝ, ∃ N₀ : ℕ, ∀ (N M : ℕ) (κ h : ℝ) (τ : Fin M → ℝ)
      (u : Fin M → ℝ → ℝ) (F : ℝ), N₀ ≤ N → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → (M : ℝ) ≤ α₀ * N →
      ∑ k, max (τ k) 0 ^ 4 ≤ T * N → (∀ k, ConcaveOn ℝ univ (u k)) → (∀ k, Monotone (u k)) →
      (∀ k y, u k y ≤ 0) → (∀ k y, -D * (1 + |y|) ≤ u k y) → (∀ k, Differentiable ℝ (u k)) →
      (∀ k y, |deriv (u k) y| ≤ D) → (∀ k y, τ k - y ≤ δ * (1 - u k y)) →
      -C ≤ F + (1 + Real.log (2 * κ)) / 2 →
      F ≤ (N : ℝ)⁻¹ * ∫ d : Dis[N, M], Real.log (∫ σ, Real.exp
        (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)) ∂law[N, M] -
          Real.log (2 * π * Real.exp 1) / 2 →
      ∃ A : Set Dis[N, M], MeasurableSet A ∧ 1 / 2 ≤ law[N, M].real A ∧
        ∀ d ∈ A, ‖WithLp.toLp 2 d.2‖ ^ 2 ≤ 4 * N ∧
          Real.exp (N * (F + (1 + Real.log (2 * κ)) / 2 - ε)) ≤
            Real.exp (h ^ 2 * ‖WithLp.toLp 2 d.2‖ ^ 2 / (4 * κ)) * (stdGaussian (ℝ^N)).real
              {x | ∑ k, max (τ k - (Real.sqrt N)⁻¹ * ⟪WithLp.toLp 2 (d.1 k),
                conf[κ, h, d.2, x]⟫) 0 ^ 2 ≤ η * N ∧ ‖x‖ ^ 2 ≤ ρ * N} := by
  set C₀ : ℝ := C + ε + h₀ ^ 2 / κ₀ with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  refine ⟨8 * (C₀ + 2), by positivity, fun η hη => ?_⟩
  obtain ⟨δ, hδ, hviol⟩ := exists_measurableSet_half_mul_le_stdGaussian_real_sum_violation_sq_le
    (α₀ := α₀) (T := T) (A := h₀ ^ 2 / (2 * κ₀) * 4) (B := (Real.sqrt (2 * κ₀))⁻¹) hT hC₀0
    (by positivity) (by positivity) hη
  refine ⟨δ, hδ, fun D => ?_⟩
  obtain ⟨N₀, hsoft⟩ := exists_measurableSet_mul_le_log (κ₁ := κ₁) (h₀ := h₀) hκ₀ hα₀
    (half_pos hε) D
  refine ⟨max N₀ (max 14 ⌈4 / ε⌉₊), fun N M κ h τ u F hN hκ hκ' hh hM hτ hu hum hu0 hgrow hud hD
    hpen hCF hF => ?_⟩
  have hN14 : 14 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  obtain ⟨A₁, hA₁, hA₁P, hA₁l⟩ := hsoft N M κ h u F ((le_max_left _ _).trans hN) hκ hκ' hh hM
    hu0 hgrow hud hD hF
  set b := (Real.sqrt (2 * κ))⁻¹ with hb
  have hmp := measurePreserving_toLp_prod_smul N M (b * h)
  have : IsProbabilityMeasure ((stdGaussian (ℝ^N)).map fun x => (b * h) • x) :=
    (Measure.isProbabilityMeasure_map_iff (μ := stdGaussian (ℝ^N)) (by fun_prop)).2 inferInstance
  obtain ⟨G, hG, hGP, hGl⟩ := hviol N M τ u hu hum hu0 hpen hτ b
    ((stdGaussian (ℝ^N)).map fun x => (b * h) • x) (by omega) hM (by positivity)
    (inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by linarith only [hκ])))
  rw [← hmp.measureReal_preimage hG.compl.nullMeasurableSet] at hGP
  refine ⟨A₁ ∩ ({d : Dis[N, M] | ‖(WithLp.toLp 2 d.2 : ℝ^N)‖ ^ 2 ≤ 4 * N} ∩ _ ⁻¹' G),
    hA₁.inter ((measurableSet_le (by fun_prop) measurable_const).inter (hmp.measurable hG)),
    half_le_measureReal_inter_inter hA₁P (measureReal_not_norm_sq_le N M hN14) hGP,
    fun d hd => ⟨hd.2.1, ?_⟩⟩
  obtain ⟨hX, hm⟩ := field_bounds (N := N) hκ₀ hκ hh hd.2.1
  have hZ0 := integral_exp_sum_inner_pos hum hu0 (fun k => WithLp.toLp 2 (d.1 k)) b
    ((b * h) • WithLp.toLp 2 d.2)
  have hε4 : 4 ≤ ε * N := by
    have h1 := (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans
      ((le_max_right _ _).trans hN)))
    rwa [div_le_iff₀ hε, mul_comm] at h1
  obtain ⟨hZC, hfin⟩ := exp_le_of_le_add_log hN0.le hZ0 hCF hε4 hX (hA₁l d hd.1)
  refine hfin.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  exact quarter_mul_le_real_inter_ball (by omega) hC₀0 hZC (hGl _ _ hd.2.2 hm hZC)

end SpinGlasses
