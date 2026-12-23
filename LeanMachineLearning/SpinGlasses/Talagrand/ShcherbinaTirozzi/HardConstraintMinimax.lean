/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.HalfLine
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialRate
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.FreeEnergyConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintLowerBound
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintUpperBound
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalConvexity
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ReplicaSymmetricMinMax

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ConstraintPotential
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalThresholdLaw
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapNotation
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The minimax formula for hard constraints with a threshold for each constraint

Let the number `M` of the constraints `⟪g k, σ⟫ / √N ≥ τ k` be at most `a N` with `a < 1`, and let
`|τ k| ≤ L`. The normalized logarithm of the partition function under a Gaussian confinement is
close to a deterministic number `F`, and `F` is close to `sup_ρ inf_q` of the replica-symmetric
functional of the hard constraints. The signs of the thresholds do not matter, and no critical point
of the functional is assumed.

The formula is known for smooth penalties, with errors that depend on the penalties. The transfer
to the hard constraints needs a lower bound for `v = ρ - q` at the near minimizers that does not
depend on the steepness of the penalties. It comes from the convexity of the hard functional plus
`(1 - a) / 2 * log s` in `s = 1 / v`: beyond some `s` that depends only on the parameters, the hard
functional is larger than at `s`.

## Main results

* `SpinGlasses.exists_forall_le_thresholdLawHardFunctional_of_gap`: the lower bound for `v`.
* `SpinGlasses.exists_measureReal_hardPartition_notMem_Ico_le_of_freeEnergy`: for loads below two,
  the hard partition function and the mean free energy of steep penalties.
* `SpinGlasses.exists_hardConstraint_minimax`: the minimax formula.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Theorem 8.3.1.
* A. Y. Chen, A. El Alaoui, *How abundant are good interpolators?*, arXiv:2606.06469.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Real ENNReal

namespace SpinGlasses

open scoped ConstraintOverlaps

/-- **Radii at which the functional without the constraints is bounded below for all overlaps** lie
in a compact subset of `(0, ∞)`. -/
theorem exists_forall_mem_Icc_of_neg_le {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (h₀ C : ℝ) :
    ∃ c₁ Q₁ : ℝ, 0 < c₁ ∧ c₁ ≤ Q₁ ∧ ∀ κ h ρ : ℝ, κ₀ ≤ κ → |h| ≤ h₀ → 0 < ρ →
      (∀ q, 0 ≤ q → q < ρ →
        -C ≤ q / (2 * (ρ - q)) + Real.log (ρ - q) / 2 - κ * ρ + h ^ 2 * (ρ - q) / 2) →
      ρ ∈ Icc c₁ Q₁ := by
  set θ : ℝ := min (1 / 2) (κ₀ / (1 + h₀ ^ 2)) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 / 2 := min_le_left _ _
  have hθκ : h₀ ^ 2 * θ ≤ κ₀ := by
    have h1 := (le_div_iff₀ (by positivity)).1 (min_le_right (1 / 2) (κ₀ / (1 + h₀ ^ 2)))
    rw [← hθ] at h1
    linarith only [h1, hθ0]
  set Q₁ : ℝ := max 1 (4 / κ₀ * (C + 1 / (2 * θ) + Real.log (2 / κ₀) / 2)) with hQ₁
  have hQ0 : 0 < Q₁ := one_pos.trans_le (le_max_left _ _)
  refine ⟨min (Real.exp (-2 * C - h₀ ^ 2 * Q₁)) Q₁, Q₁, by positivity, min_le_right _ _,
    fun κ h ρ hκ hh hρ H => ?_⟩
  have hsq : h ^ 2 ≤ h₀ ^ 2 := sq_le_sq' (by linarith only [neg_abs_le h, hh])
    ((le_abs_self h).trans hh)
  have hκρ : κ₀ * ρ ≤ κ * ρ := mul_le_mul_of_nonneg_right hκ hρ.le
  have hup : ρ ≤ Q₁ := by
    have h1 := H ((1 - θ) * ρ) (mul_nonneg (by linarith only [hθ1]) hρ.le)
      (mul_lt_of_lt_one_left hρ (by linarith only [hθ0]))
    rw [show ρ - (1 - θ) * ρ = θ * ρ by ring, Real.log_mul hθ0.ne' hρ.ne'] at h1
    have h2 : (1 - θ) * ρ / (2 * (θ * ρ)) ≤ 1 / (2 * θ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_nonneg (mul_nonneg hθ0.le hθ0.le) hρ.le]
    have h3 : Real.log θ ≤ 0 := Real.log_nonpos hθ0.le (by linarith only [hθ1])
    have h4 : h ^ 2 * (θ * ρ) ≤ κ₀ * ρ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hsq hθ0.le).trans hθκ) hρ.le
    have h5 := Real.log_le_sub_one_of_pos (by positivity : 0 < κ₀ / 2 * ρ)
    rw [Real.log_mul (by positivity) hρ.ne', ← inv_div, Real.log_inv] at h5
    refine le_trans ?_ (le_max_right _ _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ₀]
    rw [inv_div] at h5
    linarith only [h1, h2, h3, h4, h5, hκρ]
  refine ⟨(min_le_left _ _).trans ?_, hup⟩
  have h1 := H 0 le_rfl hρ
  rw [sub_zero, zero_div] at h1
  rw [← Real.le_log_iff_exp_le hρ]
  have h2 := mul_le_mul hsq hup hρ.le (sq_nonneg h₀)
  have h3 : 0 ≤ κ₀ * ρ := by positivity
  linarith only [h1, h2, h3, hκρ]

/-- **A lower bound for the gap `ρ - q` at the near minimizers.** Let the load be at most `a < 1`
and let the radius lie in `[c₁, Q₁]`, `c₁ > 0`. There is `v₀ > 0`, which depends only on
`a, h₀, c₁, Q₁` and `C`, such that a lower bound `m ≥ -C` for the functional at the overlaps with
`ρ - q ≥ v₀` is a lower bound at all overlaps. -/
theorem exists_forall_le_thresholdLawHardFunctional_of_gap {a c₁ Q₁ C : ℝ} (ha : a < 1)
    (hc₁ : 0 < c₁) (hC : 0 ≤ C) (h₀ : ℝ) :
    ∃ v₀ > 0, ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], ν.real univ ≤ a →
      Integrable (fun t => max t 0 ^ 2) ν → ∀ κ h ρ m : ℝ, 0 ≤ κ → |h| ≤ h₀ → ρ ∈ Icc c₁ Q₁ →
      -C ≤ m → (∀ q, 0 ≤ q → v₀ ≤ ρ - q → m ≤ thresholdLawHardFunctional ν κ h q ρ) →
      ∀ q, 0 ≤ q → q < ρ → m ≤ thresholdLawHardFunctional ν κ h q ρ := by
  set b := (1 - a) / 2 with hb
  have hb0 : 0 < b := by rw [hb]; linarith only [ha]
  set C₂ := |Real.log Q₁| / 2 + h₀ ^ 2 * |Q₁| / 2 with hC₂
  set Θ := Real.exp ((C₂ + C + b) / b) with hΘ
  have hΘ1 : 1 < Θ := Real.one_lt_exp_iff.2 (by positivity)
  refine ⟨c₁ / Θ, by positivity, fun ν _ hνa hν κ h ρ m hκ hh hρ hm H q hq hqρ => ?_⟩
  have hρ0 : 0 < ρ := hc₁.trans_le hρ.1
  have hv : 0 < ρ - q := sub_pos.2 hqρ
  rcases le_or_gt (c₁ / Θ) (ρ - q) with hgap | hgap
  · exact H q hq hgap
  -- the value at overlap `0` is at most `C₂`
  have hzero : thresholdLawHardFunctional ν κ h (ρ - (ρ⁻¹)⁻¹) ρ ≤ C₂ := by
    have h1 : ∫ t, rowHard[t, 0, ρ] ∂ν ≤ 0 :=
      integral_nonpos fun t => integral_log_gaussianTail_nonpos t 0 ρ
    have h2 := Real.log_le_log hρ0 hρ.2
    have h3 : h ^ 2 ≤ h₀ ^ 2 := sq_le_sq' (by linarith only [neg_abs_le h, hh])
      ((le_abs_self h).trans hh)
    have h4 := mul_le_mul h3 (hρ.2.trans (le_abs_self Q₁)) hρ0.le (sq_nonneg h₀)
    rw [inv_inv, sub_self, thresholdLawHardFunctional_def, sub_zero, zero_div]
    linarith only [h1, h2, h4, le_abs_self (Real.log Q₁), mul_nonneg hκ hρ0.le, hC₂]
  have hS : m ≤ thresholdLawHardFunctional ν κ h (ρ - (Θ * ρ⁻¹)⁻¹) ρ := by
    have h1 : (Θ * ρ⁻¹)⁻¹ = ρ / Θ := by rw [mul_inv, inv_inv, div_eq_inv_mul]
    rw [h1]
    refine H _ (sub_nonneg.2 (div_le_self hρ0.le hΘ1.le)) ?_
    rw [sub_sub_cancel]
    exact div_le_div_of_nonneg_right hρ.1 (by positivity)
  have hfar := (convexOn_thresholdLawHardFunctional_line hνa hν κ h hρ0).le_of_add_mul_log
    (s := (ρ - q)⁻¹) hb0.le (inv_pos.2 hρ0) (lt_mul_of_one_lt_left (inv_pos.2 hρ0) hΘ1) (by
      rw [mul_div_cancel_right₀ _ (inv_pos.2 hρ0).ne', hΘ, Real.log_exp, mul_div_cancel₀ _ hb0.ne']
      rw [hΘ] at hS
      linarith only [hzero, hS, hm]) (by
      rw [le_inv_comm₀ (by positivity) hv, mul_inv, inv_inv, ← div_eq_inv_mul]
      exact hgap.le.trans (div_le_div_of_nonneg_right hρ.1 (by positivity)))
  rw [inv_inv, sub_sub_cancel] at hfar
  exact hS.trans hfar

/-- A sum of powers of the positive parts of `M ≤ a N` numbers in `[-L, L]`. -/
private theorem sum_max_pow_le {N M : ℕ} {a L : ℝ} (hM : (M : ℝ) ≤ a * N) {τ : Fin M → ℝ}
    (hτ : ∀ k, |τ k| ≤ L) (n : ℕ) : ∑ k, max (τ k) 0 ^ n ≤ |a| * |L| ^ n * N := by
  have h1 (k : Fin M) : max (τ k) 0 ^ n ≤ |L| ^ n := pow_le_pow_left₀ (le_max_right _ _)
    ((max_le (le_abs_self _) (abs_nonneg _)).trans ((hτ k).trans (le_abs_self L))) n
  refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (hM.trans (mul_le_mul_of_nonneg_right (le_abs_self a)
    N.cast_nonneg)) (by positivity)).trans_eq (by ring)

/-- The empirical measure of `M ≤ a N` thresholds with `|τ k| ≤ L`, divided by the number `N` of the
spins: it is finite with mass at most `a`, and the integral of `t₊²` is at most `|a| L²`. -/
theorem isFiniteMeasure_and_bounds_inv_smul_sum_dirac {N M : ℕ} {a L : ℝ} (hN : 0 < N)
    (hM : (M : ℝ) ≤ a * N) {τ : Fin M → ℝ} (hτ : ∀ k, |τ k| ≤ L) {ν : Measure ℝ}
    (hν : ν = (N : ℝ≥0∞)⁻¹ • ∑ k, Measure.dirac (τ k)) :
    IsFiniteMeasure ν ∧ ν.real univ ≤ a ∧ Integrable (fun t => max t 0 ^ 2) ν ∧
      ∫ t, max t 0 ^ 2 ∂ν ≤ |a| * L ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hinv : (N : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by exact_mod_cast hN.ne')
  have hfin : IsFiniteMeasure ν := by
    rw [hν]
    exact ⟨by simpa using ENNReal.mul_lt_top hinv.lt_top (ENNReal.natCast_lt_top M)⟩
  refine ⟨hfin, ?_, ?_, ?_⟩
  · have h := integral_inv_smul_sum_dirac N τ fun _ => 1
    rw [← hν, integral_const] at h
    simp only [smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    rw [h, inv_mul_le_iff₀ hN0, mul_comm]
    exact hM
  · rw [hν]
    exact (integrable_finsetSum_measure.2 fun k _ => integrable_dirac (by simp)).smul_measure hinv
  · rw [hν, integral_inv_smul_sum_dirac, inv_mul_le_iff₀ hN0]
    exact (sum_max_pow_le hM hτ 2).trans_eq (by rw [sq_abs, mul_comm])

/-- **From penalties to hard constraints, deterministic part.** Let `F` be close to
`sup_ρ inf_q` of the functional of penalties `u k`, in the form of the two inequalities `hU` and
`hL`. Let the penalties be close to the hard constraints for `q ≤ Q₁` and `v ≥ v₀`, where the
constants come from the two previous results. Then the same holds for the hard constraints. -/
private theorem minimax_of_penalties {N M : ℕ} {κ₀ κ h h₀ a C c₁ Q₁ v₀ η F R : ℝ} {τ : Fin M → ℝ}
    {u : Fin M → ℝ → ℝ} {ν : Measure ℝ} (hN : 0 < N) (hM : (M : ℝ) ≤ a * N) (ha : a < 1)
    (hν : ν = (N : ℝ≥0∞)⁻¹ • ∑ k, Measure.dirac (τ k)) (hκ : κ₀ ≤ κ) (hh : |h| ≤ h₀)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hv₀ : 0 < v₀) (hR : 0 < R)
    (hle : ∀ k q v, 0 < v → rowHard[τ k, q, v] ≤ rowFree[u k, q, v])
    (hge : ∀ k q v, q ≤ Q₁ → v₀ ≤ v → rowFree[u k, q, v] ≤ rowHard[τ k, q, v] + η)
    (hu0 : ∀ k y, u k y ≤ 0)
    (hbelow : ∀ q, 0 ≤ q → q < R → -C ≤ thresholdLawHardFunctional ν κ h q R)
    (hrad : ∀ κ h ρ : ℝ, κ₀ ≤ κ → |h| ≤ h₀ → 0 < ρ → (∀ q, 0 ≤ q → q < ρ →
      -(C + 2) ≤ q / (2 * (ρ - q)) + Real.log (ρ - q) / 2 - κ * ρ + h ^ 2 * (ρ - q) / 2) →
      ρ ∈ Icc c₁ Q₁)
    (hgap : ∀ ρ m : ℝ, ρ ∈ Icc c₁ Q₁ → -(C + 3) ≤ m →
      (∀ q, 0 ≤ q → v₀ ≤ ρ - q → m ≤ thresholdLawHardFunctional ν κ h q ρ) →
      ∀ q, 0 ≤ q → q < ρ → m ≤ thresholdLawHardFunctional ν κ h q ρ)
    (hU : ∃ ρ, 0 < ρ ∧ ∀ q, 0 ≤ q → q < ρ → F ≤ rsFunctional[N, κ, h, u, ρ, q] + η)
    (hL : ∀ ρ, 0 < ρ → ∃ q, 0 ≤ q ∧ q < ρ ∧ rsFunctional[N, κ, h, u, ρ, q] ≤ F + η) :
    -(C + 1) ≤ F ∧ (∀ r, 0 < r → ∃ q, 0 ≤ q ∧ q < r ∧
        thresholdLawHardFunctional ν κ h q r ≤ F + η) ∧
      ∃ ρ ∈ Icc c₁ Q₁, ∀ q, 0 ≤ q → q < ρ → F ≤ thresholdLawHardFunctional ν κ h q ρ + 2 * η := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hsoft (q ρ : ℝ) (hqρ : q < ρ) :
      thresholdLawHardFunctional ν κ h q ρ ≤ rsFunctional[N, κ, h, u, ρ, q] := by
    rw [hν, thresholdLawHardFunctional_sum]
    have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
      hle k q (ρ - q) (sub_pos.2 hqρ)) (inv_nonneg.2 hN0.le)
    linarith only [h1]
  have hhard (q ρ : ℝ) (hq : q ≤ Q₁) (hv : v₀ ≤ ρ - q) :
      rsFunctional[N, κ, h, u, ρ, q] ≤ thresholdLawHardFunctional ν κ h q ρ + η := by
    rw [hν, thresholdLawHardFunctional_sum]
    have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
      hge k q (ρ - q) hq hv) (inv_nonneg.2 hN0.le)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_add, ← mul_assoc] at h1
    have h2 : (N : ℝ)⁻¹ * M ≤ 1 := by
      rw [inv_mul_le_iff₀ hN0]
      exact hM.trans (by linarith only [mul_le_mul_of_nonneg_right ha.le hN0.le])
    linarith only [h1, mul_le_mul_of_nonneg_right h2 hη]
  have hlow (r : ℝ) (hr : 0 < r) : ∃ q, 0 ≤ q ∧ q < r ∧
      thresholdLawHardFunctional ν κ h q r ≤ F + η := by
    obtain ⟨q, hq, hqr, h1⟩ := hL r hr
    exact ⟨q, hq, hqr, (hsoft q r hqr).trans h1⟩
  have hF : -(C + 1) ≤ F := by
    obtain ⟨q, hq, hqR, h1⟩ := hlow R hR
    linarith only [h1, hbelow q hq hqR, hη1]
  refine ⟨hF, hlow, ?_⟩
  obtain ⟨ρ, hρ, hup⟩ := hU
  have hρmem : ρ ∈ Icc c₁ Q₁ := hrad κ h ρ hκ hh hρ fun q hq hqρ => by
    have h1 : ∑ k, rowFree[u k, q, (ρ - q)] ≤ 0 := Finset.sum_nonpos fun k _ =>
      integral_nonpos fun z => Real.log_nonpos (integral_nonneg fun _ => (Real.exp_pos _).le)
        ((integral_mono_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le)
          (integrable_const (1 : ℝ)) (ae_of_all _ fun _ => Real.exp_le_one_iff.2
            (hu0 k _))).trans_eq (by simp))
    linarith only [hup q hq hqρ, hF, hη1,
      mul_nonneg (inv_nonneg.2 hN0.le) (neg_nonneg.2 h1)]
  refine ⟨ρ, hρmem, fun q hq hqρ => ?_⟩
  have h2 := hgap ρ (F - 2 * η) hρmem (by linarith only [hF, hη1]) (fun q hq hv => by
    have hqρ : q < ρ := sub_pos.1 (hv₀.trans_le hv)
    linarith only [hup q hq hqρ, hhard q ρ (hqρ.le.trans hρmem.2) hv]) q hq hqρ
  linarith only [h2]

/-- **The partition function of hard constraints and the mean free energy of steep penalties.** For
a load at most `α₀ < 2` and thresholds with `∑ k, (τ k)₊ ^ 4 ≤ T N`, let the penalties `u k` vanish
on `[τ k, ∞)` and satisfy `τ k - y ≤ δ (1 - u k y)`, where `δ` depends only on the parameters and on
`ε`. Let `F ≥ -C` be their mean free energy without its constant `log (2 π e) / 2`. Then the
normalized logarithm of the partition function of the hard constraints is within `ε` of
`F + (1 + log (2 κ)) / 2`, outside an exponentially small event. -/
theorem exists_measureReal_hardPartition_notMem_Ico_le_of_freeEnergy {κ₀ κ₁ α₀ h₀ T C ε : ℝ}
    (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hT : 0 ≤ T) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ > 0, ∀ D : ℝ, ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h : ℝ) (τ : Fin M → ℝ) (u : Fin M → ℝ → ℝ)
      (F : ℝ), 0 < N → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → (M : ℝ) ≤ α₀ * N →
      ∑ k, max (τ k) 0 ^ 4 ≤ T * N → (∀ k, IsConstraintPotential D (u k)) →
      (∀ k, Monotone (u k)) → (∀ k y, τ k ≤ y → u k y = 0) →
      (∀ k y, τ k - y ≤ δ * (1 - u k y)) → -C ≤ F →
      F = (N : ℝ)⁻¹ * ∫ d : Dis[N, M], Real.log (∫ σ, Real.exp
        (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)) ∂law[N, M] -
          Real.log (2 * π * Real.exp 1) / 2 →
      law[N, M].real {d | ∫ σ in {σ : ℝ^N | ∀ k, τ k ≤ (Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i},
          Real.exp (h * ∑ i, d.2 i * σ i)
          ∂((stdGaussian (ℝ^N)).map fun x => (Real.sqrt (2 * κ))⁻¹ • x) ∉
        Ico (Real.exp (N * (F + (1 + Real.log (2 * κ)) / 2 - ε)))
          (Real.exp (N * (F + (1 + Real.log (2 * κ)) / 2 + ε)))} ≤ K * Real.exp (-N / K) := by
  obtain ⟨δ, hδ, hlower⟩ := exists_measureReal_hardPartition_lt_exp_le_of_le_freeEnergy
    (κ₁ := κ₁) (h₀ := h₀) (T := T) (C := C + |1 + Real.log (2 * κ₀)| / 2) hκ₀ hα₀ hT
    (by positivity) hε
  refine ⟨δ, hδ, fun D => ?_⟩
  obtain ⟨K₁, hK₁, hlower⟩ := hlower D
  obtain ⟨K₂, hK₂, hupper⟩ :=
    exists_measureReal_exp_le_hardPartition_le_of_freeEnergy_le κ₁ h₀ D hκ₀ hε
  refine ⟨K₁ + K₂, by positivity,
    fun N M κ h τ u F hN hκ hκ' hh hM hτ hu hum hut hsteep hFC hF => ?_⟩
  have hlog : Real.log (2 * κ₀) ≤ Real.log (2 * κ) :=
    Real.log_le_log (by positivity) (by linarith only [hκ])
  have h1 := hlower N M κ h τ u F hκ hκ' hh hM hτ (fun k => (hu k).concaveOn) hum
    (fun k => (hu k).nonpos) (fun k => (hu k).growth) (fun k => (hu k).differentiable)
    (fun k => (hu k).abs_deriv_le) hsteep
    (by linarith only [hFC, hlog, neg_abs_le (1 + Real.log (2 * κ₀))]) hF.le
  have h2 := hupper N M κ h τ u F hN hκ hκ' hh (le_ten_mul_of_le_mul hα₀ hM)
    (fun k => (hu k).nonpos) (fun k => (hu k).growth) (fun k => (hu k).differentiable)
    (fun k => (hu k).abs_deriv_le) hut _ rfl hF.ge
  refine (measureReal_mono (s₂ := _ ∪ _) fun d hd => ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add h1 h2).trans
      (Real.mul_exp_neg_div_add_mul_exp_neg_div_le hK₁ hK₂ N.cast_nonneg)))
  simpa only [mem_union, mem_ofPred_eq, mem_Ico, not_and_or, not_le, not_lt] using hd

/-- **The minimax formula for hard constraints with a threshold for each constraint.** Fix a compact
set of the confinement `κ > 0` and of the field `h`, a load bound `a < 1`, a bound `L` for the
thresholds and `ε > 0`. Let `M ≤ a N`, `|τ k| ≤ L`, and let `ν = N⁻¹ ∑ k, δ_{τ k}`. There is a
deterministic number `F` such that

* at every radius `r > 0` some overlap gives a value of the functional of at most `F + ε`;
* at some radius `ρ ∈ [c₁, Q₁]` every overlap gives a value of at least `F - ε`;
* outside an event of probability at most `K exp (-N / K)`, the partition function of the hard
  constraints for the Gaussian probability measure of variance `1 / (2 κ)` lies between
  `exp (N (F + (1 + log (2 κ)) / 2 - ε))` and `exp (N (F + (1 + log (2 κ)) / 2 + ε))`.

So `F` is `sup_ρ inf_q` of the functional up to `ε`. The formula is stated without the supremum and
the infimum, since the infimum can be `-∞` at some radii. The constants `c₁, Q₁, K, N₀` do not
depend on the thresholds. -/
theorem exists_hardConstraint_minimax {κ₀ κ₁ h₀ a L ε : ℝ} (hκ₀ : 0 < κ₀) (ha : a < 1)
    (hε : 0 < ε) :
    ∃ (c₁ Q₁ K : ℝ) (N₀ : ℕ), 0 < c₁ ∧ c₁ ≤ Q₁ ∧ 0 < K ∧
      ∀ (N M : ℕ) (κ h : ℝ) (τ : Fin M → ℝ) (ν : Measure ℝ), N₀ ≤ N → κ₀ ≤ κ → κ ≤ κ₁ →
      |h| ≤ h₀ → (M : ℝ) ≤ a * N → (∀ k, |τ k| ≤ L) →
      ν = (N : ℝ≥0∞)⁻¹ • ∑ k, Measure.dirac (τ k) →
      ∃ F : ℝ,
        (∀ r, 0 < r → ∃ q, 0 ≤ q ∧ q < r ∧ thresholdLawHardFunctional ν κ h q r ≤ F + ε) ∧
        (∃ ρ ∈ Icc c₁ Q₁, ∀ q, 0 ≤ q → q < ρ → F ≤ thresholdLawHardFunctional ν κ h q ρ + ε) ∧
        ∀ P : Measure ((Fin M → Fin N → ℝ) × (Fin N → ℝ)),
        P = (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1) →
        P.real {d | ∫ σ in {σ : ℝ^N | ∀ k, τ k ≤ (Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i},
            Real.exp (h * ∑ i, d.2 i * σ i)
            ∂((stdGaussian (ℝ^N)).map fun x => (Real.sqrt (2 * κ))⁻¹ • x) ∉
          Ico (Real.exp (N * (F + (1 + Real.log (2 * κ)) / 2 - ε)))
            (Real.exp (N * (F + (1 + Real.log (2 * κ)) / 2 + ε)))} ≤
          K * Real.exp (-N / K) := by
  -- constants that do not depend on the penalties
  obtain ⟨R, C, hR, hC, hbelow⟩ := exists_forall_neg_le_thresholdLawHardFunctional
    (a := a) (T := |a| * L ^ 2) (by linarith only [ha]) (by positivity) κ₁
  obtain ⟨c₁, Q₁, hc₁, hcQ, hrad⟩ := exists_forall_mem_Icc_of_neg_le hκ₀ h₀ (C + 2)
  obtain ⟨v₀, hv₀, hgap⟩ := exists_forall_le_thresholdLawHardFunctional_of_gap (Q₁ := Q₁)
    (C := C + 3) ha hc₁ (by positivity) h₀
  set η := min (ε / 2) 1 with hη'
  have hη : 0 < η := by positivity
  have hηε : 2 * η ≤ ε := by linarith only [min_le_left (ε / 2) 1]
  -- the steepness, and then the bound for the penalties
  obtain ⟨δ₁, hδ₁, hpen⟩ := exists_isConstraintPotential_rowFree_sub_le L Q₁ hv₀ hη
  obtain ⟨δ₂, hδ₂, hprob⟩ := exists_measureReal_hardPartition_notMem_Ico_le_of_freeEnergy
    (κ₁ := κ₁) (h₀ := h₀) (T := |a| * |L| ^ 4) (C := C + 1) hκ₀
    (by linarith only [ha] : a < 2) (by positivity) (by positivity) hε
  obtain ⟨D, hD⟩ := hpen (min δ₁ δ₂) (lt_min hδ₁ hδ₂) (min_le_left _ _)
  obtain ⟨K, hK, hprob⟩ := hprob D
  obtain ⟨K₀, Q, N₁, hK₀, hQ, hN₁, hsoft⟩ := exists_free_energy_minimax_bounds κ₀ κ₁ h₀ D a hκ₀ ha
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge ((K₀ / η) ^ 2)
  refine ⟨c₁, Q₁, K, max N₁ N₂, hc₁, hcQ, hK,
    fun N M κ h τ ν hN hκ hκ' hh hM hτ hν => ?_⟩
  have hNp : 0 < N := hN₁.trans_le ((le_max_left _ _).trans hN)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hNp
  choose u hu hum hut hsteep hge using fun k => hD (τ k) (hτ k)
  obtain ⟨hfin, hνa, hνi, hνT⟩ := isFiniteMeasure_and_bounds_inv_smul_sum_dirac hNp hM hτ hν
  have hK₀η : K₀ / √N ≤ η := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hN0), ← div_le_iff₀' hη]
    exact Real.le_sqrt_of_sq_le (hN₂.trans (by exact_mod_cast (le_max_right _ _).trans hN))
  obtain ⟨⟨ρ, hρ, -, hU⟩, hL⟩ := hsoft N M κ h u ((le_max_left _ _).trans hN) hκ hκ' hh hM hu _ rfl
  set F := (N : ℝ)⁻¹ * ∫ d : Dis[N, M], Real.log (∫ σ, Real.exp
      (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)) ∂law[N, M] -
        Real.log (2 * π * Real.exp 1) / 2 with hF
  obtain ⟨hFC, hi, hii⟩ := minimax_of_penalties hNp hM ha hν hκ hh hη.le (min_le_right _ _) hv₀ hR
    (fun k q v hv => rowHard_le_rowFree (hu k).measurable (hu k).nonpos (hut k) q hv) hge
    (fun k => (hu k).nonpos) (fun q hq hqR => hbelow ν hνa hνi hνT κ h q hκ' hq hqR) hrad
    (fun ρ m hρ hm => hgap ν hνa hνi κ h ρ m (hκ₀.le.trans hκ) hh hρ hm)
    ⟨ρ, hρ, fun q hq hqρ => (hU q hq hqρ).trans (by gcongr)⟩ (fun ρ hρ => by
      obtain ⟨q, hq, hqρ, h1⟩ := hL ρ hρ
      exact ⟨q, hq, hqρ, h1.trans (by gcongr)⟩)
  refine ⟨F, fun r hr => ?_, ?_, fun P hP => ?_⟩
  · obtain ⟨q, hq, hqr, h1⟩ := hi r hr
    exact ⟨q, hq, hqr, by linarith only [h1, hηε, hη]⟩
  · obtain ⟨ρ, hρ, h1⟩ := hii
    exact ⟨ρ, hρ, fun q hq hqρ => (h1 q hq hqρ).trans (by linarith only [hηε])⟩
  rw [hP]
  exact hprob N M κ h τ u F hNp hκ hκ' hh hM (sum_max_pow_le hM hτ 4) hu hum hut
    (fun k y => (hsteep k y).trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (by linarith only [(hu k).nonpos y]))) hFC hF

end SpinGlasses
