/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpProductApproximation
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.DensityPerturbation
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import TauCeti.Algebra.BigOperators.Finset.NormalizeWeights

/-!
# Derivative and stability of normalized weights

Perturbation theory of `TauCeti.normalizeWeights`. Factors that vary affinely give, after
normalization, the sum of their centred slopes. Relative errors in the weights are at most doubled
by normalization; this controls the effect of dropping a factor `1 - p` or of replacing a product
of such factors by an exponential.

## Main results

* `TauCeti.hasDerivAt_normalizeWeights_mul_prod`: the derivative when all factors are perturbed.
* `TauCeti.hasDerivAt_log_sum_of_logDeriv`: the derivative of a log-partition function is the
  average, under the normalized weights, of the logarithmic derivatives of the weights.
* `TauCeti.sum_abs_normalizeWeights_sub_le_of_relative_bound`: stability under relative errors.
* `TauCeti.sum_abs_normalizeWeights_mul_one_sub_sub_le`: the effect of omitting one factor.
* `TauCeti.sum_abs_normalizeWeights_mul_prod_one_sub_sub_le`: the effect of the exponential
  approximation of a product.
-/

@[expose] public section

open Finset MeasureTheory Real

namespace TauCeti

/-- In a normalized product of weights with affine factors, each factor contributes its slope
minus the weighted mean slope, divided by its value at zero. -/
theorem hasDerivAt_normalizeWeights_mul_prod {𝕜 ι κ : Type*} [NontriviallyNormedField 𝕜]
    [Fintype ι] (T : Finset κ) {n : ι → 𝕜} (hn : ∑ i, n i = 1) (d : κ → 𝕜)
    (hd : ∀ k ∈ T, d k ≠ 0) {e : 𝕜} (he : e ≠ 0) (v : κ → ι → 𝕜) (a : ι) :
    HasDerivAt (fun y => normalizeWeights (fun i => n i * e * ∏ k ∈ T, (d k + v k i * y)) a)
      (n a * ∑ k ∈ T, (v k a - ∑ i, n i * v k i) / d k) 0 := by
  classical
  have hP (i : ι) : HasDerivAt (fun y => ∏ k ∈ T, (d k + v k i * y))
      ((∏ k ∈ T, d k) * ∑ k ∈ T, v k i / d k) 0 := by
    refine (HasDerivAt.fun_finsetProd fun k _ =>
      ((hasDerivAt_id (0 : 𝕜)).const_mul (v k i)).const_add (d k)).congr_deriv ?_
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    simp only [id, mul_zero, add_zero, smul_eq_mul, mul_one]
    rw [← prod_erase_mul T d hk]
    field_simp [hd k hk]
  have hw (i : ι) := (hP i).const_mul (n i * e)
  have h0 : ∑ i, n i * e * ∏ k ∈ T, (d k + v k i * 0) = e * ∏ k ∈ T, d k := by
    simp only [mul_zero, add_zero, ← sum_mul, hn, one_mul]
  have hD : e * ∏ k ∈ T, d k ≠ 0 := mul_ne_zero he (prod_ne_zero_iff.2 hd)
  simp only [normalizeWeights_apply]
  refine ((hw a).div (HasDerivAt.fun_sum fun i _ => hw i) (by rw [h0]; exact hD)).congr_deriv ?_
  have hsum : ∑ i, n i * e * ((∏ k ∈ T, d k) * ∑ k ∈ T, v k i / d k) =
      (e * ∏ k ∈ T, d k) * ∑ k ∈ T, (∑ i, n i * v k i) / d k := by
    simp only [sum_div, mul_div_assoc]
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun i _ => by rw [← mul_sum]; ring
  rw [h0, hsum]
  simp only [mul_zero, add_zero, sub_div, sum_sub_distrib]
  field_simp

/-- **The derivative of a log-partition function**: if each weight `F t` has logarithmic
derivative `g t` at `x`, then `log ∑ t, F t` has as derivative the average of `g` under the
normalized weights. -/
theorem hasDerivAt_log_sum_of_logDeriv {ι : Type*} [Fintype ι] {F : ι → ℝ → ℝ} {g : ι → ℝ} {x : ℝ}
    (hF : ∀ t, HasDerivAt (F t) (F t x * g t) x) (h0 : ∑ t, F t x ≠ 0) :
    HasDerivAt (fun y => Real.log (∑ t, F t y))
      (∑ t, normalizeWeights (fun s => F s x) t * g t) x := by
  refine ((HasDerivAt.fun_sum fun t _ => hF t).log h0).congr_deriv ?_
  simp only [normalizeWeights_apply, sum_div, div_mul_eq_mul_div]

section Stability

variable {ι κ : Type*} [Fintype ι]

/-- Weights which are relatively `δ`-close have normalizations at distance at most `2 δ` in the
sum of absolute differences. -/
theorem sum_abs_normalizeWeights_sub_le_of_relative_bound
    {Z Z' : ι → ℝ} {δ : ℝ} (hZ0 : ∀ a, 0 ≤ Z a)
    (hZpos : 0 < ∑ a, Z a) (hZ'pos : 0 < ∑ a, Z' a)
    (hrel : ∀ a, |Z a - Z' a| ≤ δ * Z' a) :
    ∑ a, |normalizeWeights Z a - normalizeWeights Z' a| ≤ 2 * δ := by
  let : MeasurableSpace ι := ⊤
  let : DiscreteMeasurableSpace ι := ⟨fun _ => trivial⟩
  have h := integral_abs_div_integral_sub_div_integral_le (μ := Measure.count)
    Integrable.of_finite Integrable.of_finite hZ0
    (by simpa only [integral_count] using hZpos) (by simpa only [integral_count] using hZ'pos) hrel
  simpa only [normalizeWeights_apply, integral_count] using h

/-- Normalized weights change by at most `2 ε exp H` in the sum of absolute differences when a
product of factors `1 - p` is replaced by the exponential of minus a sum of `q`. The budget `ε`
accounts for quadratic Taylor errors, the differences `p - q` and terms included only in the sum.
At least one original weight must be positive. -/
theorem sum_abs_normalizeWeights_mul_prod_one_sub_sub_le [DecidableEq κ]
    {s t : Finset κ} (hst : s ⊆ t) {w : ι → ℝ} (hw : ∀ a, 0 ≤ w a)
    {p q : ι → κ → ℝ} (hp : ∀ a i, i ∈ s → p a i ∈ Set.Icc 0 1)
    (hpos : ∃ a, 0 < w a ∧ ∀ i ∈ s, p a i < 1)
    (hq : ∀ a i, i ∈ t → 0 ≤ q a i) {ε H : ℝ}
    (herror : ∀ a, (∑ i ∈ s, (p a i) ^ 2 / 2) + (∑ i ∈ s, |p a i - q a i|) +
      ∑ i ∈ t \ s, q a i ≤ ε)
    (hH : ∀ a, ∑ i ∈ t, q a i ≤ H) :
    ∑ a, |normalizeWeights (fun b => w b * ∏ i ∈ s, (1 - p b i)) a -
      normalizeWeights (fun b => w b * exp (-(∑ i ∈ t, q b i))) a| ≤ 2 * (ε * exp H) := by
  let Z : ι → ℝ := fun a => w a * ∏ i ∈ s, (1 - p a i)
  let Z' : ι → ℝ := fun a => w a * exp (-(∑ i ∈ t, q a i))
  have hZ0 (a : ι) : 0 ≤ Z a :=
    mul_nonneg (hw a) (prod_nonneg fun i hi => sub_nonneg.2 (hp a i hi).2)
  obtain ⟨a, hwa, hpa⟩ := hpos
  have hε₀ : 0 ≤ (∑ i ∈ s, (p a i) ^ 2 / 2) + ∑ i ∈ s, |p a i - q a i| := by
    exact add_nonneg (sum_nonneg fun i _ => div_nonneg (sq_nonneg (p a i)) (by norm_num))
      (sum_nonneg fun i _ => abs_nonneg (p a i - q a i))
  have hε : 0 ≤ ε :=
    (add_nonneg hε₀ (sum_nonneg fun i hi => hq a i (mem_sdiff.mp hi).1)).trans (herror a)
  have hZpos : 0 < ∑ b, Z b := by
    exact sum_pos' (fun b _ => hZ0 b)
      ⟨a, mem_univ a, mul_pos hwa (prod_pos fun i hi => sub_pos.2 (hpa i hi))⟩
  have hZ'pos : 0 < ∑ b, Z' b := by
    exact sum_pos' (fun b _ => mul_nonneg (hw b) (exp_pos _).le)
      ⟨a, mem_univ a, mul_pos hwa (exp_pos _)⟩
  have hrel (b : ι) : |Z b - Z' b| ≤ ε * exp H * Z' b := by
    have herr := (abs_prod_one_sub_sub_exp_neg_sum_le_of_subset hst
      (hp b) (hq b)).trans (herror b)
    have hfield : 1 ≤ exp (H - ∑ i ∈ t, q b i) := one_le_exp_iff.2 (sub_nonneg.2 (hH b))
    calc
      |Z b - Z' b| ≤ w b * ε := by
        dsimp only [Z, Z']
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw b)]
        exact mul_le_mul_of_nonneg_left herr (hw b)
      _ ≤ (w b * ε) * exp (H - ∑ i ∈ t, q b i) := by
        exact le_mul_of_one_le_right (mul_nonneg (hw b) hε) hfield
      _ = ε * exp H * Z' b := by rw [exp_sub, div_eq_mul_inv, ← exp_neg]; dsimp [Z']; ring
  exact sum_abs_normalizeWeights_sub_le_of_relative_bound hZ0 hZpos hZ'pos hrel

/-- Removing one factor `1 - p` changes the normalized weights by at most twice the maximum
of `p`. -/
theorem sum_abs_normalizeWeights_mul_one_sub_sub_le {w p : ι → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hwpos : 0 < ∑ a, w a) {δ : ℝ} (hδ : δ < 1)
    (hp : ∀ a, p a ∈ Set.Icc 0 δ) :
    ∑ a, |normalizeWeights (fun b => w b * (1 - p b)) a - normalizeWeights w a| ≤ 2 * δ := by
  let Z : ι → ℝ := fun a => w a * (1 - p a)
  have hP (a : ι) : 0 < 1 - p a := sub_pos.2 ((hp a).2.trans_lt hδ)
  have hZ0 (a : ι) : 0 ≤ Z a := mul_nonneg (hw a) (hP a).le
  obtain ⟨a, ha, hwa⟩ := (Finset.sum_pos_iff_of_nonneg (fun b _ => hw b)).mp hwpos
  have hZpos : 0 < ∑ b, Z b := by
    exact sum_pos' (fun b _ => hZ0 b) ⟨a, ha, mul_pos hwa (hP a)⟩
  have hrel (b : ι) : |Z b - w b| ≤ δ * w b := by
    have he : Z b - w b = -(w b * p b) := by dsimp [Z]; ring
    rw [he, abs_neg, abs_of_nonneg (mul_nonneg (hw b) (hp b).1), mul_comm (w b)]
    exact mul_le_mul_of_nonneg_right (hp b).2 (hw b)
  exact sum_abs_normalizeWeights_sub_le_of_relative_bound hZ0 hZpos hwpos hrel

end Stability

end TauCeti
