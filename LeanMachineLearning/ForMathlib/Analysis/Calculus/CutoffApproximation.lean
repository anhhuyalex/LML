/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivBounds
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Approximation of a smooth function of one variable by smooth cut-offs

To approximate a smooth function `U : ℝ → ℝ` by smooth functions with compact support, multiply it
by `χ (x / R)`, where `χ` is smooth, compactly supported and equal to `1` on `[-1, 1]`.  For
`R ≥ 1` the Leibniz rule bounds the derivatives of the product by those of `U`, uniformly in `R`,
and the products converge to `U` pointwise and, under an integrable bound, in integral.

## Main declarations

* `exists_smooth_cutoff`: a smooth, compactly supported `χ` with `χ = 1` on `[-1, 1]`.
* `HasCompactSupport.comp_mul_mul`: the cut-offs have compact support.
* `abs_iteratedDeriv_comp_mul_mul_le`: the Leibniz bound for `χ (c x) U x` with `|c| ≤ 1`.
* `tendsto_integral_cutoff_mul`: `∫ χ (F / (n + 1)) G → ∫ G` for integrable `G`.
* `tendsto_integral_cutoff_mul_sub`: the same with constants `c n → c'` subtracted, for a
  probability measure.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset
open scoped ContDiff

/-- **A smooth cut-off.**  There is a smooth, compactly supported `χ : ℝ → ℝ` equal to `1` on
`[-1, 1]`. -/
theorem exists_smooth_cutoff :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ ∀ x, |x| ≤ 1 → χ x = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨b, b.contDiff, b.hasCompactSupport, fun x hx => b.one_of_mem_closedBall (by
    simpa [Real.dist_eq] using hx)⟩

/-- A cut-off `x ↦ χ (c x) U x` with `c ≠ 0` of a function by a compactly supported `χ` has
compact support. -/
theorem HasCompactSupport.comp_mul_mul {χ : ℝ → ℝ} (h : HasCompactSupport χ) {c : ℝ}
    (hc : c ≠ 0) (U : ℝ → ℝ) : HasCompactSupport fun x => χ (c * x) * U x :=
  (h.comp_smul hc).mul_right (f' := U)

/-- **Leibniz bound for a cut-off.**  If `|χ^{(i)}| ≤ A i` and `|c| ≤ 1`, then the `j`-th
derivative of `x ↦ χ (c x) U x` is at most `∑_{i ≤ j} (j choose i) A i |U^{(j - i)} x|`. -/
theorem abs_iteratedDeriv_comp_mul_mul_le {χ U : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hU : ContDiff ℝ ∞ U) {A : ℕ → ℝ} (hA : ∀ i x, |iteratedDeriv i χ x| ≤ A i) {c : ℝ}
    (hc : |c| ≤ 1) (j : ℕ) (x : ℝ) :
    |iteratedDeriv j (fun y => χ (c * y) * U y) x| ≤
      ∑ i ∈ range (j + 1), (j.choose i : ℝ) * A i * |iteratedDeriv (j - i) U x| := by
  have hχc : ContDiff ℝ ∞ fun y => χ (c * y) := hχ.comp (contDiff_const.mul contDiff_id)
  rw [iteratedDeriv_fun_mul (hχc.contDiffAt.of_le (by simp)) (hU.contDiffAt.of_le (by simp))]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  simp only [TauCeti.iteratedDeriv_comp_mul_left, smul_eq_mul]
  rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, abs_pow]
  have hci : |c| ^ i ≤ 1 := pow_le_one₀ (abs_nonneg c) hc
  have hAi : 0 ≤ A i := (abs_nonneg _).trans (hA i 0)
  gcongr
  calc |c| ^ i * |iteratedDeriv i χ (c * x)| ≤ 1 * A i :=
        mul_le_mul hci (hA i _) (abs_nonneg _) zero_le_one
    _ = A i := one_mul _

/-- The cut-offs `χ (x / (n + 1)) U x` converge to `U x`: they agree with it as soon as
`|x| ≤ n + 1`. -/
theorem tendsto_cutoff_mul {χ : ℝ → ℝ} (hχ : ∀ x, |x| ≤ 1 → χ x = 1) (x u : ℝ) :
    Tendsto (fun n : ℕ => χ ((n + 1 : ℝ)⁻¹ * x) * u) atTop (𝓝 u) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈|x|⌉₊] with n hn
  have hn' : |x| ≤ n + 1 := (Nat.le_ceil _).trans (by exact_mod_cast hn.trans n.le_succ)
  have hx1 : |(n + 1 : ℝ)⁻¹ * x| ≤ 1 := by
    rw [abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
    exact inv_mul_le_one_of_le₀ hn' (by positivity)
  rw [hχ _ hx1, one_mul]

/-- **Convergence of cut-off integrals.**  For a bounded measurable `χ` equal to `1` on `[-1, 1]`,
an a.e.-measurable `F` and an integrable `G`, `∫ χ (F / (n + 1)) G → ∫ G`. -/
theorem tendsto_integral_cutoff_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {χ : ℝ → ℝ} (hχm : Measurable χ) (hχ : ∀ x, |x| ≤ 1 → χ x = 1) {A : ℝ}
    (hA : ∀ x, |χ x| ≤ A) {F G : Ω → ℝ} (hF : AEMeasurable F μ) (hG : Integrable G μ) :
    Tendsto (fun n : ℕ => ∫ t, χ ((n + 1 : ℝ)⁻¹ * F t) * G t ∂μ) atTop (𝓝 (∫ t, G t ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun t => A * |G t|)
    (fun n => ((hχm.comp_aemeasurable (hF.const_mul _)).aestronglyMeasurable).mul
      hG.aestronglyMeasurable) (hG.abs.const_mul A)
    (fun n => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => tendsto_cutoff_mul hχ _ _)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hA _) (abs_nonneg _)

/-- **Convergence of centered cut-off integrals.**  For a probability measure, a bounded measurable
`χ` equal to `1` on `[-1, 1]`, an a.e.-measurable `F`, an integrable `G` and constants `c n → c'`,
`∫ (χ (F / (n + 1)) G - c n) → ∫ G - c'`. -/
theorem tendsto_integral_cutoff_mul_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {χ : ℝ → ℝ} (hχm : Measurable χ) (hχ : ∀ x, |x| ≤ 1 → χ x = 1)
    {A : ℝ} (hA : ∀ x, |χ x| ≤ A) {F G : Ω → ℝ} (hF : AEMeasurable F μ) (hG : Integrable G μ)
    {c : ℕ → ℝ} {c' : ℝ} (hc : Tendsto c atTop (𝓝 c')) :
    Tendsto (fun n : ℕ => ∫ t, (χ ((n + 1 : ℝ)⁻¹ * F t) * G t - c n) ∂μ) atTop
      (𝓝 ((∫ t, G t ∂μ) - c')) := by
  refine ((tendsto_integral_cutoff_mul hχm hχ hA hF hG).sub hc).congr fun n => ?_
  rw [integral_sub ?_ (integrable_const _), integral_const, probReal_univ, one_smul]
  refine (hG.abs.const_mul A).mono' (((hχm.comp_aemeasurable
    (hF.const_mul _)).aestronglyMeasurable).mul hG.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hA _) (abs_nonneg _)
