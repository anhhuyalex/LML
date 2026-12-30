/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairStein
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingSmartPathModel
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Order.Interval.UnitIoo
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianCoord
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Analysis.RatioBound
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ExpectedTilted
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathDifferentiation
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathIBP

/-!
# The derivative along the `(s, t)`-smart path

Talagrand Volume I, Section 2.4, Eqs. (2.76) to (2.79). The average of a function of the spins is
differentiated in `t` under the integral sign. Then the Gaussian variables that depend on `t` are
integrated by parts: the coupling `a_k` of the last spin together with the variable `ξ_{k, 0}` of
the replica, and the external field `y` of the last spin.

## Main statements

* `hasDerivAt_integral_interpSP`: the derivative as a replica difference of `interpSPEnergyDeriv`;
* `hasDerivAt_integral_interpSP_sum`: the derivative after the integration by parts, as a sum over
  the constraints.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

open scoped InterpolatingNotation

universe uR

/-! ### Differentiation under the integral sign -/

/-- Derivative of `interpSPEnergy` in `t ∈ (0, 1)`. -/
noncomputable def interpSPEnergyDeriv {N M : ℕ} (u : ℝ → ℝ) (s t q : ℝ)
    (ω : InterpSPDisorder N M) (x : InterpSPState N M) : ℝ :=
  (∑ k : Fin M, deriv u (interpSPField s t q ω x k) *
    (Real.sqrt s * ((1 / (2 * Real.sqrt (N + 1 : ℕ))) *
      (ω.1.1.2 k * ((x.1.2 : ℤ) : ℝ) / Real.sqrt t - x.2 k 0 / Real.sqrt (1 - t))))) -
    ((x.1.2 : ℤ) : ℝ) * ω.2.2.1 / (2 * Real.sqrt (1 - t))

/-- The defining formula of `interpSPEnergyDeriv`, for rewriting. -/
theorem interpSPEnergyDeriv_def {N M : ℕ} (u : ℝ → ℝ) (s t q : ℝ) (ω : InterpSPDisorder N M)
    (x : InterpSPState N M) :
    interpSPEnergyDeriv u s t q ω x =
      (∑ k : Fin M, deriv u (interpSPField s t q ω x k) *
      (Real.sqrt s * ((1 / (2 * Real.sqrt (N + 1 : ℕ))) *
        (ω.1.1.2 k * ((x.1.2 : ℤ) : ℝ) / Real.sqrt t - x.2 k 0 / Real.sqrt (1 - t))))) -
      ((x.1.2 : ℤ) : ℝ) * ω.2.2.1 / (2 * Real.sqrt (1 - t)) := rfl

/-- `interpSPEnergyDeriv` is the derivative of the energy in `t`. -/
theorem hasDerivAt_interpSPEnergy {N M : ℕ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) (s q r : ℝ)
    (ω : InterpSPDisorder N M) (x : InterpSPState N M) :
    HasDerivAt (fun t' => interpSPEnergy u s t' q r ω x)
      (interpSPEnergyDeriv u s t q ω x) t := by
  have hY := ((hasDerivAt_id t).const_sub 1).sqrt (sub_pos.2 ht.2).ne'
  have hlast : HasDerivAt
      (fun t' => ((x.1.2 : ℤ) : ℝ) *
        (Real.sqrt (1 - t') * ω.2.2.1 + Real.sqrt (1 - s) * ω.2.2.2 * Real.sqrt r))
      (-((x.1.2 : ℤ) : ℝ) * ω.2.2.1 / (2 * Real.sqrt (1 - t))) t := by
    have h1 := ((hY.mul_const ω.2.2.1).add_const
      (Real.sqrt (1 - s) * ω.2.2.2 * Real.sqrt r)).const_mul ((x.1.2 : ℤ) : ℝ)
    refine h1.congr_deriv ?_
    simp only [id_eq]; ring
  have hS (k : Fin M) : HasDerivAt (fun t' => interpSPField s t' q ω x k)
      (Real.sqrt s * ((1 / (2 * Real.sqrt (N + 1 : ℕ))) *
        (ω.1.1.2 k * ((x.1.2 : ℤ) : ℝ) / Real.sqrt t - x.2 k 0 / Real.sqrt (1 - t)))) t := by
    have hf0 := hasDerivAt_perceptron_smart_path_field ht (ω.1.1.1 k) (ω.1.1.2 k)
      x.1.1 x.1.2 (x.2 k 0)
    have hf1 := (hf0.const_mul (Real.sqrt s)).add_const
      (Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k 1))
    exact hf1
  have hsum : HasDerivAt (fun t' => ∑ k : Fin M, u (interpSPField s t' q ω x k))
      (∑ k : Fin M, deriv u (interpSPField s t q ω x k) *
        (Real.sqrt s * ((1 / (2 * Real.sqrt (N + 1 : ℕ))) *
          (ω.1.1.2 k * ((x.1.2 : ℤ) : ℝ) / Real.sqrt t - x.2 k 0 / Real.sqrt (1 - t))))) t :=
    HasDerivAt.fun_sum fun k _ => (hu _).hasDerivAt.comp t (hS k)
  have htot := (hsum.add_const
    (∑ i : Fin N, ((x.1.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2.1 i * Real.sqrt r)).add hlast
  refine htot.congr_deriv ?_
  simp only [interpSPEnergyDeriv_def]; ring

/-- A bound of the energy that is the same for all `t ∈ [0, 1]`. -/
theorem abs_interpSPEnergy_le {N M : ℕ} {u : ℝ → ℝ} {B : ℝ} (hB : ∀ x, |u x| ≤ B)
    (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (q r : ℝ) (ω : InterpSPDisorder N M) (x : InterpSPState N M) :
    |interpSPEnergy u s t q r ω x| ≤ M * B + |√(1 - s) * √r| * (∑ i, |ω.2.1 i|) +
      (|ω.2.2.1| + |√(1 - s) * √r| * |ω.2.2.2|) := by
  have ht1 : |√(1 - t)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    linarith
  rw [interpSPEnergy_def]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((Finset.abs_sum_le_card_mul_of_abs_le _ fun _ => hB _).trans_eq (by simp)) ?_)) ?_)
  · rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simp only [abs_mul, abs_unit_intCast, one_mul]
    exact (mul_right_comm _ _ _).le
  · rw [abs_mul, abs_unit_intCast, one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) ht1
    · simp only [abs_mul]
      exact (mul_right_comm _ _ _).le

/-- A bound of the derivative of the energy that is the same for all `t ∈ [δ, 1 - δ]`: the
Gaussian variables of the disorder and of the state are in two different factors. -/
theorem abs_interpSPEnergyDeriv_le {N M : ℕ} {u : ℝ → ℝ} {D : ℝ} (hD : ∀ x, |deriv u x| ≤ D)
    {s : ℝ} (hs : s ≤ 1) {t δ : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) (ht' : δ ≤ 1 - t) (q : ℝ)
    (ω : InterpSPDisorder N M) (x : InterpSPState N M) :
    |interpSPEnergyDeriv u s t q ω x| ≤ (D + 1) / √δ *
      Real.exp (|ω.2.2.1| + ∑ k, |ω.1.1.2 k|) * (1 + ∑ k, |x.2 k 0|) := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hδ0 : 0 < √δ := Real.sqrt_pos.2 hδ
  have hN : |1 / (2 * √(N + 1 : ℕ))| ≤ 1 := by
    have : (1 : ℝ) ≤ √(N + 1 : ℕ) := Real.one_le_sqrt.2 (by simp)
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith
  have hs1 : |√s| ≤ 1 := by rwa [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
  have hy : |((x.1.2 : ℤ) : ℝ) * ω.2.2.1 / (2 * √(1 - t))| ≤ (D + 1) / √δ * |ω.2.2.1| := by
    have h := abs_div_sqrt_le_abs_div_sqrt (((x.1.2 : ℤ) : ℝ) * ω.2.2.1) (1 - t) δ hδ ht'
    rw [abs_mul, abs_unit_intCast, one_mul] at h
    rw [mul_comm 2, ← div_div, abs_div, abs_two]
    have h0 : 0 ≤ D / √δ * |ω.2.2.1| := by positivity
    have h1 : (D + 1) / √δ * |ω.2.2.1| = D / √δ * |ω.2.2.1| + |ω.2.2.1| / √δ := by ring
    linarith [abs_nonneg (((x.1.2 : ℤ) : ℝ) * ω.2.2.1 / √(1 - t))]
  have hk k : |deriv u (interpSPField s t q ω x k) * (√s * ((1 / (2 * √(N + 1 : ℕ))) *
      (ω.1.1.2 k * ((x.1.2 : ℤ) : ℝ) / √t - x.2 k 0 / √(1 - t))))| ≤
      (D + 1) / √δ * (|ω.1.1.2 k| + |x.2 k 0|) := by
    have h1 := abs_div_sqrt_le_abs_div_sqrt (ω.1.1.2 k * ((x.1.2 : ℤ) : ℝ)) t δ hδ ht
    have h2 := abs_div_sqrt_le_abs_div_sqrt (x.2 k 0) (1 - t) δ hδ ht'
    rw [abs_mul, abs_unit_intCast, mul_one] at h1
    have h3 := abs_mul_le_mul_of_abs_le (hD (interpSPField s t q ω x k))
      (abs_mul_le_mul_of_abs_le hs1 (abs_mul_le_mul_of_abs_le hN
        ((abs_sub _ _).trans (add_le_add h1 h2))))
    refine h3.trans ?_
    have h0 : 0 ≤ (|ω.1.1.2 k| + |x.2 k 0|) / √δ := by positivity
    calc D * (1 * (1 * (|ω.1.1.2 k| / √δ + |x.2 k 0| / √δ))) =
        D * ((|ω.1.1.2 k| + |x.2 k 0|) / √δ) := by ring
      _ ≤ (D + 1) * ((|ω.1.1.2 k| + |x.2 k 0|) / √δ) := by gcongr; linarith
      _ = _ := by ring
  have hA : 0 ≤ ∑ k, |ω.1.1.2 k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hX : 0 ≤ ∑ k, |x.2 k 0| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he := Real.add_one_le_exp (|ω.2.2.1| + ∑ k, |ω.1.1.2 k|)
  have hprod : ∑ k, |ω.1.1.2 k| + ∑ k, |x.2 k 0| + |ω.2.2.1| ≤
      Real.exp (|ω.2.2.1| + ∑ k, |ω.1.1.2 k|) * (1 + ∑ k, |x.2 k 0|) := by
    have h1 := mul_le_mul_of_nonneg_right he hX
    have h2 := mul_nonneg (add_nonneg (abs_nonneg ω.2.2.1) hA) hX
    linarith
  rw [interpSPEnergyDeriv_def, mul_assoc]
  refine ((abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ => hk k)) hy)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← mul_add]
  exact mul_le_mul_of_nonneg_left hprod (by positivity)

/-- The auxiliary variable `ξ_{k, 0}` is integrable for the base law. -/
theorem integrable_auxiliary_interpSPBase {N M : ℕ} (k : Fin M) :
    Integrable (fun x : InterpSPState N M => x.2 k 0) (interpSPBase N M) := by
  rw [interpSPBase_def]
  exact (integrable_comp_eval (μ := fun _ : Fin M => Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
    (i := k) (integrable_comp_eval (μ := fun _ : Fin 2 => gaussianReal 0 1) (i := 0)
      (f := fun x : ℝ => x) IsGaussian.integrable_id)).comp_snd _

/-- Exponentials of the absolute values of the Gaussian variables of the disorder are
integrable. -/
theorem integrable_exp_abs_interpSPDisorder {N M : ℕ} (v : ℝ≥0) (a b c d : ℝ) :
    Integrable (fun ω : InterpSPDisorder N M => Real.exp (a * ∑ k, |ω.1.1.2 k| +
      (b * ∑ i, |ω.2.1 i| + (c * |ω.2.2.1| + d * |ω.2.2.2|)))) (interpSPDisorder N M v) := by
  have ha := integrable_exp_sum_mul_abs_pi_stdGaussian fun _ : Fin M => a
  have hb := integrable_exp_sum_mul_abs_pi_stdGaussian fun _ : Fin N => b
  have hc := integrable_exp_mul_abs_gaussianReal (m := 0) (v := v) c
  have hd := integrable_exp_mul_abs_gaussianReal (m := 0) (v := 1) d
  have h := ((ha.comp_snd (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
    gaussianReal 0 1)).comp_fst (Measure.pi fun _ : Fin M => gaussianReal 0 1)).mul_prod
      (hb.mul_prod (hc.mul_prod hd))
  rw [interpSPDisorder_def]
  simpa only [Real.exp_add, Finset.mul_sum] using h

/-- Dominated differentiation of `t ↦ ν_{t, s}(f)` on `t ∈ (0, 1)`. -/
theorem hasDerivAt_integral_interpSP {N M : ℕ} {R : Type uR} [Fintype R]
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : s ≤ 1) (q r : ℝ) (v : ℝ≥0)
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) {B D : ℝ} (hB : ∀ x, |u x| ≤ B)
    (hD : ∀ x, |deriv u x| ≤ D) (f : (R → PerceptronSpin N) → ℝ) :
    HasDerivAt (fun t' => interpSPAvg u M s q r v t' f)
      (∫ ω, replicaDiff ((interpSPBase N M).tilted (interpSPEnergy u s t q r ω))
        (fun x : R → InterpSPState N M => f fun l => (x l).1) (interpSPEnergyDeriv u s t q ω)
        ∂interpSPDisorder N M v) t := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite f
  obtain ⟨δ, hδ, hδt, hδ1⟩ := exists_pos_lt_of_mem_Ioo ht
  simp only [replicaDiff_eq]
  refine hasDerivAt_integral_integral_pi_tilted_of_dominated (s := Ioo δ (1 - δ))
    (E := fun t' ω x => interpSPEnergy u s t' q r ω x)
    (E' := fun t' ω x => interpSPEnergyDeriv u s t' q ω x)
    (A := fun ω => M * B + |√(1 - s) * √r| * (∑ i, |ω.2.1 i|) +
      (|ω.2.2.1| + |√(1 - s) * √r| * |ω.2.2.2|))
    (B := fun ω => (D + 1) / √δ * Real.exp (|ω.2.2.1| + ∑ k, |ω.1.1.2 k|))
    (b := fun x => 1 + ∑ k, |x.2 k 0|) isOpen_Ioo ⟨hδt, by linarith⟩
    (fun t' _ => measurable_interpSPEnergy hu.continuous.measurable s t' q r)
    (fun t' ht' => abs_interpSPEnergy_le hB s (hδ.trans ht'.1).le q r)
    ((integrable_const 1).add (integrable_finsetSum _ fun k _ =>
      (integrable_auxiliary_interpSPBase k).abs))
    (fun t' ht' => abs_interpSPEnergyDeriv_le hD hs hδ ht'.1.le (by linarith [ht'.2]) q) ?_
    (fun ω x t' ht' => hasDerivAt_interpSPEnergy ⟨hδ.trans ht'.1, by linarith [ht'.2]⟩ hu s q r ω x)
    ((measurable_of_finite f).comp (by fun_prop)) (fun _ => hC _)
  have h := (integrable_exp_abs_interpSPDisorder (N := N) (M := M) v 1
    (2 * Fintype.card R * |√(1 - s) * √r|) (2 * Fintype.card R + 1)
    (2 * Fintype.card R * |√(1 - s) * √r|)).const_mul
      ((D + 1) / √δ * Real.exp (2 * (Fintype.card R * (M * B))))
  refine h.congr (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [mul_assoc, mul_left_comm (Real.exp _), ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-! ### Gaussian integration by parts -/

/-- **Integration by parts in the external field `y ~ 𝒩(0, v)` of the last spin.** -/
theorem integral_lastField_mul_replicaDiff_interpSP {N M : ℕ} {R : Type uR} [Fintype R]
    [LinearOrder R] {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B) (s t q r : ℝ)
    (v : ℝ≥0) {F : (R → InterpSPState N M) → ℝ} (hF : Measurable F) {C : ℝ}
    (hFb : ∀ σ, |F σ| ≤ C) :
    ∫ ω, ω.2.2.1 * replicaDiff ((interpSPBase N M).tilted (interpSPEnergy u s t q r ω)) F
        (fun x => ((x.1.2 : ℤ) : ℝ)) ∂interpSPDisorder N M v =
      2 * (v * √(1 - t)) * ∫ ω, replicaPairAverage
        ((interpSPBase N M).tilted (interpSPEnergy u s t q r ω)) F
        (fun a b => ((a.1.2 : ℤ) : ℝ) * ((b.1.2 : ℤ) : ℝ)) ∂interpSPDisorder N M v := by
  let T (ω : InterpSPDisorder N M) : InterpSPDisorder N M :=
    (ω.1, (ω.2.1, (√v * ω.2.2.1, ω.2.2.2)))
  have hT : MeasurePreserving T (interpSPDisorder N M 1) (interpSPDisorder N M v) :=
    (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod
      (MeasurePreserving.prod ⟨by fun_prop, (gaussianReal_zero_eq_map_sqrt_mul v).symm⟩ (.id _)))
  have hE := measurable_interpSPEnergy (N := N) (M := M) hu s t q r
  have hε : Measurable fun x : InterpSPState N M => ((x.1.2 : ℤ) : ℝ) := by fun_prop
  have hP : IsStdGaussianCoord (interpSPDisorder N M 1) (fun ω => ω.2.2.1)
      (fun ω τ => (ω.1, (ω.2.1, (τ, ω.2.2.2)))) :=
    ((isStdGaussianCoord_gaussianReal.prod_left (Q := gaussianReal 0 1)).prod_right
      (P := Measure.pi fun _ : Fin N => gaussianReal 0 1)).prod_right
  have hc : Integrable (fun ω : InterpSPDisorder N M => ω.2.2.1) (interpSPDisorder N M 1) :=
    ((IsGaussian.integrable_id.comp_fst _).comp_snd _).comp_snd _
  have h := hP.integral_mul_replicaDiff_of_mul_self_eq (μ := interpSPBase N M) hc (fun _ => rfl)
    (E := fun ω => interpSPEnergy u s t q r (T ω))
    (hE.comp ((hT.measurable.comp measurable_fst).prodMk measurable_snd))
    (X := fun x => ((x.1.2 : ℤ) : ℝ)) (β := √(1 - t) * √v)
    (fun ω => ⟨_, interpSPEnergy_le hB s t q r (T ω)⟩) hε (C₀ := 1)
    (fun x => by rw [← sq, Int.cast_units_sq]) (fun ω a τ => ?_)
    hF hFb
  · have e1 := hT.integral_comp_of_aestronglyMeasurable
      ((show Measurable fun ω : InterpSPDisorder N M => ω.2.2.1 by fun_prop).mul
        (measurable_replicaDiff_tilted (μ := interpSPBase N M) hE
          (h := fun _ x => ((x.1.2 : ℤ) : ℝ))
          (hε.comp measurable_snd) hF)).aestronglyMeasurable
    have hp := integrable_replicaPairAverage_tilted_of_bound (P := interpSPDisorder N M v)
      (μ := interpSPBase N M) hE (U := fun _ a b => ((a.1.2 : ℤ) : ℝ) * ((b.1.2 : ℤ) : ℝ))
      (by fun_prop) (K := 1) (fun _ a b => by
        simp only [abs_mul, abs_unit_intCast, one_mul, le_refl]) hF hFb
    have e2 := hT.integral_comp_of_aestronglyMeasurable hp.aestronglyMeasurable
    dsimp only [Pi.mul_apply] at e1
    rw [← e1, ← e2]
    dsimp only [T] at h ⊢
    simp only [mul_assoc, integral_const_mul] at h ⊢
    rw [h]
    linear_combination (norm := skip) (2 * √(1 - t) * ∫ ω, replicaPairAverage
      ((interpSPBase N M).tilted (interpSPEnergy u s t q r (T ω))) F
      (fun a b => ((a.1.2 : ℤ) : ℝ) * ((b.1.2 : ℤ) : ℝ)) ∂interpSPDisorder N M 1) *
      Real.mul_self_sqrt v.coe_nonneg
    ring
  · simp only [T, interpSPEnergy_def, interpSPField_def, smartPathFieldNoAux_eq]
    have h0 := ((((hasDerivAt_id τ).const_mul (√v)).const_mul (√(1 - t))).add_const
      (√(1 - s) * ω.2.2.2 * √r)).const_mul ((a.1.2 : ℤ) : ℝ)
    exact (h0.const_add _).congr_deriv (by ring)

/-- The coupling `a_k` of the last spin is a standard Gaussian coordinate of the disorder. -/
theorem isStdGaussianCoord_interpSPDisorder_coupling {N M : ℕ} (v : ℝ≥0) (k : Fin M) :
    IsStdGaussianCoord (interpSPDisorder N M v) (fun ω => ω.1.1.2 k)
      (fun ω τ => (((ω.1.1.1, Function.update ω.1.1.2 k τ), ω.1.2), ω.2)) := by
  rw [interpSPDisorder_def]
  exact ((((IsStdGaussianCoord.pi (μ := fun _ : Fin M => gaussianReal 0 1) (j := k)
    isStdGaussianCoord_gaussianReal).prod_right
    (P := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)).prod_left
    (Q := Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod_left
    (Q := (Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
      ((gaussianReal 0 v).prod (gaussianReal 0 1))) :)

/-- The auxiliary variable `ξ_{k, 0}` is a standard Gaussian coordinate of the base law. -/
theorem isStdGaussianCoord_interpSPBase_auxiliary {N M : ℕ} (k : Fin M) :
    IsStdGaussianCoord (interpSPBase N M) (fun x => x.2 k 0)
      (fun x τ => (x.1, Function.update x.2 k (Function.update (x.2 k) 0 τ))) := by
  rw [interpSPBase_def]
  exact (((IsStdGaussianCoord.pi (μ := fun _ : Fin 2 => gaussianReal 0 1) (j := 0)
    isStdGaussianCoord_gaussianReal).pi
    (μ := fun _ : Fin M => Measure.pi fun _ : Fin 2 => gaussianReal 0 1) (j := k)).prod_right
    (P := (Measure.count : Measure (PerceptronSpin N))) :)

/-- Along `a_k` only the field of the constraint `k` moves. -/
theorem interpSPField_update_coupling {N M : ℕ} (s t q : ℝ) (ω : InterpSPDisorder N M)
    (x : InterpSPState N M) (k : Fin M) (τ : ℝ) :
    interpSPField s t q (((ω.1.1.1, Function.update ω.1.1.2 k τ), ω.1.2), ω.2) x =
      Function.update (interpSPField s t q ω x) k
        (interpSPField s t q (((ω.1.1.1, Function.update ω.1.1.2 k 0), ω.1.2), ω.2) x k +
          √s * √(t / (N + 1)) * ((x.1.2 : ℤ) : ℝ) * τ) := by
  funext k'
  rcases eq_or_ne k' k with rfl | hk
  · simp only [interpSPField_def, smartPathFieldNoAux_eq, Function.update_self]
    ring
  · simp only [interpSPField_def, smartPathFieldNoAux_eq, Function.update_of_ne hk]

/-- Along `ξ_{k, 0}` only the field of the constraint `k` moves. -/
theorem interpSPField_update_auxiliary {N M : ℕ} (s t q : ℝ) (ω : InterpSPDisorder N M)
    (x : InterpSPState N M) (k : Fin M) (τ : ℝ) :
    interpSPField s t q ω (x.1, Function.update x.2 k (Function.update (x.2 k) 0 τ)) =
      Function.update (interpSPField s t q ω x) k
        (interpSPField s t q ω (x.1, Function.update x.2 k (Function.update (x.2 k) 0 0)) k +
          √s * √((1 - t) / (N + 1)) * τ) := by
  funext k'
  rcases eq_or_ne k' k with rfl | hk
  · simp only [interpSPField_def, Function.update_self,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    ring
  · simp only [interpSPField_def, Function.update_of_ne hk]

/-- The speeds and the slopes of the field: both products are `s / (2 (N + 1))`. -/
theorem interpSP_speed_mul_slope_eq (N : ℕ) {s a : ℝ} (hs : 0 ≤ s) (ha : 0 < a) :
    √s * (1 / (2 * √(N + 1 : ℕ))) / √a * (√s * √(a / (N + 1))) = s / (2 * (N + 1)) := by
  have h1 := smartPath_sqrt_scaling_prefactor_eq (N := N) ha
  push_cast at h1 ⊢
  linear_combination s * h1 + (1 / (2 * √((N : ℝ) + 1))) * (1 / √a) * √(a / (N + 1)) *
    Real.mul_self_sqrt hs

/-- The coupling `a_k` of the last spin is integrable. -/
theorem integrable_coupling_interpSPDisorder {N M : ℕ} (v : ℝ≥0) (k : Fin M) :
    Integrable (fun ω : InterpSPDisorder N M => ω.1.1.2 k) (interpSPDisorder N M v) := by
  rw [interpSPDisorder_def]
  exact (((integrable_comp_eval (μ := fun _ : Fin M => gaussianReal 0 1) (i := k)
    (f := fun x : ℝ => x) IsGaussian.integrable_id).comp_snd (Measure.pi fun _ : Fin M =>
      Measure.pi fun _ : Fin N => gaussianReal 0 1)).comp_fst _).comp_fst _

/-- The energy as an external field of the spins plus the potential of the constraint fields. -/
theorem interpSPEnergy_eq_add_sum {N M : ℕ} (u : ℝ → ℝ) (s t q r : ℝ) (ω : InterpSPDisorder N M)
    (x : InterpSPState N M) :
    interpSPEnergy u s t q r ω x =
      ((∑ i : Fin N, ((x.1.1 i : ℤ) : ℝ) * √(1 - s) * ω.2.1 i * √r) +
        ((x.1.2 : ℤ) : ℝ) * (√(1 - t) * ω.2.2.1 + √(1 - s) * ω.2.2.2 * √r)) +
      ∑ k, u (interpSPField s t q ω x k) := by
  rw [interpSPEnergy_def]
  ring

/-- The part of the derivative of the energy that comes from the constraint `k`. -/
local notation "X[" N ", " u ", " s ", " t ", " q ", " k "](" ω ")" =>
  fun x => deriv u (interpSPField s t q ω x k) * (√s * ((1 / (2 * √((N + 1 : ℕ) : ℝ))) *
    (Prod.snd (Prod.fst (Prod.fst ω)) k * (((Prod.snd (Prod.fst x) : ℤˣ) : ℤ) : ℝ) / √t -
      Prod.snd x k 0 / √(1 - t))))

/-- **Integration by parts in the coupling `a_k` of the last spin and the auxiliary variable
`ξ_{k, 0}`.** Together the two variables keep the variance of the field of one replica fixed, so
only the interaction of two replicas remains. -/
theorem integrable_and_integral_replicaDiff_interpSP_constraint {N M : ℕ} {R : Type uR} [Fintype R]
    [LinearOrder R] {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ Ioo (0 : ℝ) 1) (q r : ℝ) (v : ℝ≥0) {u : ℝ → ℝ}
    {B D D₂ : ℝ} (hu : SmartPathPotential₂ u B D D₂) (f : (R → PerceptronSpin N) → ℝ) (k : Fin M) :
    Integrable (fun ω => replicaDiff μₜ[N, M, u, s, t, q, r](ω)
        (fun x : R → InterpSPState N M => f fun l => (x l).1) X[N, u, s, t, q, k](ω))
        (interpSPDisorder N M v) ∧
      ∫ ω, replicaDiff μₜ[N, M, u, s, t, q, r](ω)
        (fun x : R → InterpSPState N M => f fun l => (x l).1) X[N, u, s, t, q, k](ω)
        ∂interpSPDisorder N M v =
        s / (N + 1) * ∫ ω, replicaPairAverage μₜ[N, M, u, s, t, q, r](ω)
          (fun x : R → InterpSPState N M => f fun l => (x l).1)
          (fun a b => ((a.1.2 : ℤ) : ℝ) * ((b.1.2 : ℤ) : ℝ) *
            deriv u (interpSPField s t q ω a k) * deriv u (interpSPField s t q ω b k))
          ∂interpSPDisorder N M v := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite f
  have hf := hu.toField (M := M)
  have h := (isStdGaussianCoord_interpSPDisorder_coupling v k)
    |>.integrable_and_integral_replicaDiff_coord_sub_coord
    (integrable_coupling_interpSPDisorder v k) (fun ω => by simp)
    (isStdGaussianCoord_interpSPBase_auxiliary k) (integrable_auxiliary_interpSPBase k)
    (fun x => by simp) (V := fun S => ∑ k, u (S k)) (V' := fun S => deriv u (S k))
    (V'' := fun S => deriv (deriv u) (S k)) (fun S r => hf.hasDerivAt_comp_update S k r)
    (fun S r => hf.hasDerivAt_partial_comp_update S k r) hf.measurable (hf.measurable_partial k)
    (hf.measurable_partial₂ k) hf.le (hf.abs_partial_le k) (hf.abs_partial₂_le k)
    (e := fun ω x => (∑ i : Fin N, ((x.1.1 i : ℤ) : ℝ) * √(1 - s) * ω.2.1 i * √r) +
      ((x.1.2 : ℤ) : ℝ) * (√(1 - t) * ω.2.2.1 + √(1 - s) * ω.2.2.2 * √r))
    (Y := fun ω x k => interpSPField s t q ω x k) (by fun_prop)
    (measurable_pi_iff.2 (measurable_interpSPField s t q))
    (fun ω => by
      obtain ⟨B', hB'⟩ := exists_abs_le_of_finite fun σ : PerceptronSpin N =>
        (∑ i : Fin N, ((σ.1 i : ℤ) : ℝ) * √(1 - s) * ω.2.1 i * √r) +
          ((σ.2 : ℤ) : ℝ) * (√(1 - t) * ω.2.2.1 + √(1 - s) * ω.2.2.2 * √r)
      exact ⟨B', fun x => le_of_abs_le (hB' x.1)⟩)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (ε := fun x => ((x.1.2 : ℤ) : ℝ)) (by fun_prop)
    (fun x => by rw [← sq, Int.cast_units_sq]) (interpSP_speed_mul_slope_eq N hs ht.1)
    (interpSP_speed_mul_slope_eq N hs (sub_pos.2 ht.2))
    (fun ω x => ⟨_, interpSPField_update_coupling s t q ω x k⟩)
    (fun ω x => ⟨_, interpSPField_update_auxiliary s t q ω x k⟩)
    (F := fun x : R → InterpSPState N M => f fun l => (x l).1)
    ((measurable_of_finite f).comp (by fun_prop)) (fun _ => hC _) (fun σ l τ => by
      refine congrArg f (funext fun l' => ?_)
      rcases eq_or_ne l' l with rfl | hl
      · simp
      · simp [Function.update_of_ne hl])
  have hX ω : X[N, u, s, t, q, k](ω) = fun x : InterpSPState N M =>
      (√s * (1 / (2 * √(N + 1 : ℕ))) / √t * (ω.1.1.2 k * ((x.1.2 : ℤ) : ℝ)) -
        √s * (1 / (2 * √(N + 1 : ℕ))) / √(1 - t) * x.2 k 0) *
        deriv u (interpSPField s t q ω x k) := by
    funext x
    ring
  simp only [hX, funext (interpSPEnergy_eq_add_sum u s t q r _)]
  refine ⟨h.1, h.2.trans (congrArg₂ _ (by field_simp) ?_)⟩
  simp only [mul_mul_mul_comm _ (deriv u _), mul_assoc]

/-- The replica difference of the derivative of the energy, as a sum over the constraints plus the
term of the external field of the last spin. -/
theorem replicaDiff_interpSPEnergyDeriv {N M : ℕ} {R : Type uR} [Fintype R] {u : ℝ → ℝ} {B D : ℝ}
    (hu : SmartPathPotential u B D) (s t q r : ℝ) (ω : InterpSPDisorder N M)
    {F : (R → InterpSPState N M) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C) :
    replicaDiff ((interpSPBase N M).tilted (interpSPEnergy u s t q r ω)) F
        (interpSPEnergyDeriv u s t q ω) =
      ∑ k, replicaDiff ((interpSPBase N M).tilted (interpSPEnergy u s t q r ω)) F
        (fun x => deriv u (interpSPField s t q ω x k) * (√s * ((1 / (2 * √(N + 1 : ℕ))) *
          (ω.1.1.2 k * ((x.1.2 : ℤ) : ℝ) / √t - x.2 k 0 / √(1 - t))))) +
      -(2 * √(1 - t))⁻¹ * (ω.2.2.1 * replicaDiff
        ((interpSPBase N M).tilted (interpSPEnergy u s t q r ω)) F
          fun x => ((x.1.2 : ℤ) : ℝ)) := by
  have := isProbabilityMeasure_tilted_interpSPEnergy hu.measurable hu.le s t q r ω
  have hε : Measurable fun x : InterpSPState N M => ((x.1.2 : ℤ) : ℝ) := by fun_prop
  have hεi : Integrable (fun x : InterpSPState N M => ((x.1.2 : ℤ) : ℝ))
      ((interpSPBase N M).tilted (interpSPEnergy u s t q r ω)) :=
    integrable_of_measurable_bound hε fun x => (abs_unit_intCast x.1.2).le
  have hI (k : Fin M) : Integrable (fun x => deriv u (interpSPField s t q ω x k) *
      (√s * ((1 / (2 * √(N + 1 : ℕ))) *
        (ω.1.1.2 k * ((x.1.2 : ℤ) : ℝ) / √t - x.2 k 0 / √(1 - t)))))
      ((interpSPBase N M).tilted (interpSPEnergy u s t q r ω)) := by
    have hξ := integrable_tilted_of_ae_le
      (measurable_interpSPEnergy_slice hu.measurable s t q r ω).aemeasurable
      (ae_of_all _ (interpSPEnergy_le hu.le s t q r ω)) (integrable_auxiliary_interpSPBase k)
    exact (((((hεi.const_mul _).div_const _).sub (hξ.div_const _)).const_mul _).const_mul _).bdd_mul
      ((measurable_deriv u).comp ((measurable_interpSPField s t q k).comp
        measurable_prodMk_left)).aestronglyMeasurable (ae_of_all _ fun x => hu.abs_deriv_le _)
  rw [← replicaDiff_finset_sum _ F hF.aestronglyMeasurable hFb _ _ fun k _ => hI k,
    ← replicaDiff_const_mul, ← replicaDiff_const_mul, ← replicaDiff_add _ F hF.aestronglyMeasurable
      hFb (integrable_finsetSum _ fun k _ => hI k) ((hεi.const_mul _).const_mul _)]
  refine congrArg _ (funext fun x => ?_)
  rw [interpSPEnergyDeriv_def]
  ring

/-- **The derivative of the smart path after integration by parts:** a sum over the constraints
of interactions of two replicas, minus the contribution of the external field of the last spin.
Talagrand Volume I, Eqs. (2.76) to (2.79), before the exchangeability of the constraints. -/
theorem hasDerivAt_integral_interpSP_sum {N M : ℕ} {R : Type uR} [Fintype R] [LinearOrder R]
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (q r : ℝ) (v : ℝ≥0)
    {u : ℝ → ℝ} {B D D₂ : ℝ} (hu : SmartPathPotential₂ u B D D₂)
    (f : (R → PerceptronSpin N) → ℝ) :
    HasDerivAt (fun t' => interpSPAvg u M s q r v t' f)
      (s / (N + 1) * (∑ k, ∫ ω, replicaPairAverage μₜ[N, M, u, s, t, q, r](ω)
          (fun x : R → InterpSPState N M => f fun l => (x l).1)
          (fun a b => ((a.1.2 : ℤ) : ℝ) * ((b.1.2 : ℤ) : ℝ) *
            deriv u (interpSPField s t q ω a k) * deriv u (interpSPField s t q ω b k))
          ∂interpSPDisorder N M v) -
        v * ∫ ω, replicaPairAverage μₜ[N, M, u, s, t, q, r](ω)
          (fun x : R → InterpSPState N M => f fun l => (x l).1)
          (fun a b => ((a.1.2 : ℤ) : ℝ) * ((b.1.2 : ℤ) : ℝ)) ∂interpSPDisorder N M v) t := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite f
  have hF : Measurable fun x : R → InterpSPState N M => f fun l => (x l).1 :=
    (measurable_of_finite f).comp (by fun_prop)
  refine (hasDerivAt_integral_interpSP ht hs.2 q r v hu.differentiable hu.abs_le hu.abs_deriv_le
    f).congr_deriv ?_
  have hk (k : Fin M) := integrable_and_integral_replicaDiff_interpSP_constraint
    hs.1 ht q r v hu f k
  have hy := integral_lastField_mul_replicaDiff_interpSP (v := v) hu.measurable hu.le s t q r hF
    fun _ => hC _
  have hyi : Integrable (fun ω : InterpSPDisorder N M => ω.2.2.1 * replicaDiff
      μₜ[N, M, u, s, t, q, r](ω) (fun x : R → InterpSPState N M => f fun l => (x l).1)
      fun x => ((x.1.2 : ℤ) : ℝ)) (interpSPDisorder N M v) := by
    have hy1 : Integrable (fun ω : InterpSPDisorder N M => ω.2.2.1) (interpSPDisorder N M v) :=
      ((IsGaussian.integrable_id.comp_fst _).comp_snd _).comp_snd _
    refine hy1.mul_bdd (c := C * (Fintype.card R * 1 + Fintype.card R * 1))
      (measurable_replicaDiff_tilted (μ := interpSPBase N M)
      (measurable_interpSPEnergy hu.measurable s t q r) (h := fun _ x => ((x.1.2 : ℤ) : ℝ))
      (by fun_prop) hF).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have := isProbabilityMeasure_tilted_interpSPEnergy hu.measurable hu.le s t q r ω
    exact abs_replicaDiff_le _ _ hF (fun _ => hC _) _ (by fun_prop)
      fun x => (abs_unit_intCast x.1.2).le
  have hd ω := replicaDiff_interpSPEnergyDeriv hu.toSmartPathPotential s t q r ω hF fun _ => hC _
  have h0 : √(1 - t) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 ht.2)).ne'
  rw [Finset.mul_sum, sub_eq_add_neg]
  simp_rw [hd]
  rw [integral_add (integrable_finsetSum _ fun k _ => (hk k).1) (hyi.const_mul _),
    integral_finsetSum _ fun k _ => (hk k).1, integral_const_mul, hy]
  refine congrArg₂ _ (Finset.sum_congr rfl fun k _ => (hk k).2) ?_
  rw [← neg_mul, ← mul_assoc]
  refine congrArg (· * _) ?_
  generalize √(1 - t) = a at h0
  field_simp

end SpinGlasses
