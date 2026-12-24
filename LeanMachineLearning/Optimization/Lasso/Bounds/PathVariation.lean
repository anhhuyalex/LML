/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Lasso.Definitions
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivPointwise
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivZeroOfEventuallyZero
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalIntegralDeriv
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AbsolutelyContinuousOnInterval
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Upward and downward variation of the scaled lasso path

For the scaled path `z(μ) = μ x(μ)` of the positive lasso, `positiveZUpward` and
`positiveZDownward` (written `z↑` and `z↓`) integrate the positive and the negative part of the
derivative `z'`; see Section 4.6 of `docs/Lasso.md`. This file proves their regularity.

## Main results

* `positiveZUpward_ac`, `positiveZDownward_ac`: both are absolutely continuous on `[0, s]`.
* `positiveZUpward_monotoneOn`, `positiveZDownward_monotoneOn`: both are nondecreasing.
* `positiveZ_ae_differentiable`, `positiveZ_ae_differentiable_of_monotone`: both are differentiable
  almost everywhere.
* `positiveZDownward_eq_zero_of_monotone`, `positiveZUpward_eq_sum_of_monotone`: closed forms when
  every coordinate of `z` is nondecreasing.
* `ScaledPrimalPathLocallyAffineAtDifferentiable`: the local affinity of a selected lasso path.
-/

@[expose] public section

namespace Lasso

open Filter Topology MeasureTheory
open scoped InnerProductSpace
variable {ι : Type*} [Fintype ι]

/-- The coordinates of the scaled lasso path are absolutely continuous. -/
private lemma absolutelyContinuousOnInterval_scaledPrimalPath_apply
    {x_lasso : ℝ → EuclideanSpace ℝ ι} {τ : ℝ} (hτ : 0 ≤ τ)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (i : ι) : AbsolutelyContinuousOnInterval (fun u => u * (x_lasso u).ofLp i) 0 τ :=
  absolutelyContinuousOnInterval_apply (h_regular.absolutelyContinuousOn_Icc 0 τ le_rfl hτ) i

private lemma max_zero_deriv_intervalIntegrable
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (i : ι) (τ : ℝ) (hτ : 0 ≤ τ)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)) :
    IntervalIntegrable (fun u => max 0 (deriv (fun u' => u' * (x_lasso u').ofLp i) u))
      volume 0 τ :=
  intervalIntegrable_max_zero_deriv_of_ac
    (absolutelyContinuousOnInterval_scaledPrimalPath_apply hτ h_regular i)

private lemma max_zero_neg_deriv_intervalIntegrable
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (i : ι) (τ : ℝ) (hτ : 0 ≤ τ)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)) :
    IntervalIntegrable (fun u => max 0 (-deriv (fun u' => u' * (x_lasso u').ofLp i) u))
      volume 0 τ :=
  intervalIntegrable_max_zero_neg_deriv_of_ac
    (absolutelyContinuousOnInterval_scaledPrimalPath_apply hτ h_regular i)

/--
Derivative of a single `positiveZUpward` summand at a point where the underlying coordinate
derivative is locally constant near `τ`.  Factored out of the FTC step of `deriv_pos_z_identities`
so that it also gives plain a.e. differentiability of `positiveZUpward`
(`positiveZ_ae_differentiable`).
-/
private lemma positiveZUpward_summand_hasDerivAt
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (τ : ℝ) (hτ : 0 ≤ τ) (i : ι)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_const : ∃ ε > 0, ∀ t, |t - τ| < ε →
        deriv (fun u' => u' * (x_lasso u').ofLp i) t =
        deriv (fun u' => u' * (x_lasso u').ofLp i) τ) :
    HasDerivAt (fun μ => ∫ u in (0 : ℝ)..μ,
      max 0 (deriv (fun u' => u' * (x_lasso u').ofLp i) u))
      (max 0 (deriv (fun u' => u' * (x_lasso u').ofLp i) τ)) τ := by
  obtain ⟨ε, hε_pos, h_const⟩ := h_const
  refine hasDerivAt_intervalIntegral_of_eventuallyEq
    (h := fun _ => max 0 (deriv (fun u' => u' * (x_lasso u').ofLp i) τ))
    (max_zero_deriv_intervalIntegrable x_lasso i τ hτ h_regular) ?_ continuous_const
  filter_upwards [Metric.ball_mem_nhds τ hε_pos] with t ht
  rw [h_const t (Metric.mem_ball.mp ht)]

/-- Downward counterpart of `positiveZUpward_summand_hasDerivAt`. -/
private lemma positiveZDownward_summand_hasDerivAt
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (τ : ℝ) (hτ : 0 ≤ τ) (i : ι)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_const : ∃ ε > 0, ∀ t, |t - τ| < ε →
        deriv (fun u' => u' * (x_lasso u').ofLp i) t =
        deriv (fun u' => u' * (x_lasso u').ofLp i) τ) :
    HasDerivAt (fun μ => ∫ u in (0 : ℝ)..μ,
      (1 + u) * max 0 (-deriv (fun u' => u' * (x_lasso u').ofLp i) u))
      ((1 + τ) * max 0 (-deriv (fun u' => u' * (x_lasso u').ofLp i) τ)) τ := by
  obtain ⟨ε, hε_pos, h_const⟩ := h_const
  refine hasDerivAt_intervalIntegral_of_eventuallyEq
    (h := fun t => (1 + t) * max 0 (-deriv (fun u' => u' * (x_lasso u').ofLp i) τ))
    ((max_zero_neg_deriv_intervalIntegrable x_lasso i τ hτ h_regular).continuousOn_mul
      (by fun_prop)) ?_ (by fun_prop)
  filter_upwards [Metric.ball_mem_nhds τ hε_pos] with t ht
  rw [h_const t (Metric.mem_ball.mp ht)]

/-- The derivatives of `positiveZUpward` and `positiveZDownward` at `τ` as sums over the coordinates
of the derivative of the scaled path, when the coordinate derivatives are locally constant near
points of differentiability. Uses piecewise linearity of the lasso path (Efron et al. 2004) and the
fundamental theorem of calculus. -/
lemma deriv_pos_z_identities
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (τ : ℝ) (hτ : 0 ≤ τ)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_piecewise_deriv : ∀ (τ' : ℝ) (i' : ι), 0 ≤ τ' →
        DifferentiableAt ℝ (scaledPrimalPath x_lasso) τ' →
        ∃ ε > 0, ∀ t, |t - τ'| < ε →
          deriv (fun u' => u' * (x_lasso u').ofLp i') t =
          deriv (fun u' => u' * (x_lasso u').ofLp i') τ')
    (h_path_diff : DifferentiableAt ℝ (scaledPrimalPath x_lasso) τ) :
    deriv (positiveZUpward x_lasso) τ = ∑ i, max 0 ((deriv (scaledPrimalPath x_lasso) τ) i) ∧
    deriv (positiveZDownward x_lasso) τ =
      ∑ i, (1 + τ) * max 0 (-((deriv (scaledPrimalPath x_lasso) τ) i)) := by
  -- Step 1 (componentwise identification):
  --   (deriv (scaledPrimalPath x_lasso) τ) i = deriv (fun u' => u' * x_lasso u' i) τ
  have h_component : ∀ i, (deriv (scaledPrimalPath x_lasso) τ) i =
      deriv (fun u' => u' * x_lasso u' i) τ := by
    intro i
    let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toContinuousLinearEquiv
    simpa [scaledPrimalPath, e, PiLp.smul_apply, smul_eq_mul] using
      ((hasDerivAt_pi.1 (e.hasFDerivAt.comp_hasDerivAt τ h_path_diff.hasDerivAt)) i).deriv.symm
  have h_ftc_up : ∀ i, deriv (fun (μ : ℝ) => ∫ u in (0 : ℝ)..μ,
      max 0 (deriv (fun u' => u' * x_lasso u' i) u)) τ =
      max 0 (deriv (fun u' => u' * x_lasso u' i) τ) := fun i =>
    (positiveZUpward_summand_hasDerivAt x_lasso τ hτ i h_regular
      (h_piecewise_deriv τ i hτ h_path_diff)).deriv
  have h_ftc_down : ∀ i, deriv (fun (μ : ℝ) => ∫ u in (0 : ℝ)..μ,
      (1 + u) * max 0 (-deriv (fun u' => u' * x_lasso u' i) u)) τ =
      (1 + τ) * max 0 (-deriv (fun u' => u' * x_lasso u' i) τ) := fun i =>
    (positiveZDownward_summand_hasDerivAt x_lasso τ hτ i h_regular
      (h_piecewise_deriv τ i hτ h_path_diff)).deriv
  -- Distribute `deriv` over the finite sums: each summand is differentiable at the regular
  -- point `τ`, so `deriv_fun_sum` applies.
  have h_deriv_sum : deriv (fun (μ : ℝ) => ∑ i : ι,
      ∫ u in (0 : ℝ)..μ, max 0 (deriv (fun u' => u' * x_lasso u' i) u)) τ =
      ∑ i : ι, deriv (fun (μ : ℝ) => ∫ u in (0 : ℝ)..μ,
        max 0 (deriv (fun u' => u' * x_lasso u' i) u)) τ :=
    deriv_fun_sum fun i _ =>
      (positiveZUpward_summand_hasDerivAt x_lasso τ hτ i h_regular
        (h_piecewise_deriv τ i hτ h_path_diff)).differentiableAt
  have h_deriv_sum_down : deriv (fun (μ : ℝ) => ∑ i : ι,
      ∫ u in (0 : ℝ)..μ, (1 + u) * max 0 (-deriv (fun u' => u' * x_lasso u' i) u)) τ =
      ∑ i : ι, deriv (fun (μ : ℝ) => ∫ u in (0 : ℝ)..μ,
        (1 + u) * max 0 (-deriv (fun u' => u' * x_lasso u' i) u)) τ :=
    deriv_fun_sum fun i _ =>
      (positiveZDownward_summand_hasDerivAt x_lasso τ hτ i h_regular
        (h_piecewise_deriv τ i hτ h_path_diff)).differentiableAt
  -- Assemble the derivative identities
  have h_upward_eq : deriv (positiveZUpward x_lasso) τ =
      ∑ i, max 0 ((deriv (scaledPrimalPath x_lasso) τ) i) := by
    simp only [funext (positiveZUpward_def x_lasso)]
    rw [h_deriv_sum]
    simp_rw [h_ftc_up, h_component]
  have h_downward_eq : deriv (positiveZDownward x_lasso) τ =
      ∑ i, (1 + τ) * max 0 (-((deriv (scaledPrimalPath x_lasso) τ) i)) := by
    simp only [funext (positiveZDownward_def x_lasso)]
    rw [h_deriv_sum_down]
    simp_rw [h_ftc_down, h_component]
  exact ⟨h_upward_eq, h_downward_eq⟩

/-! ### Monotone-case closed forms for `positiveZUpward`/`positiveZDownward`

Under the monotonicity hypothesis of Theorem 3.1 (`docs/Lasso.md`, Sec. 3.1), the scaled path
`z(μ) = μ x(μ)` is coordinatewise nondecreasing on `[0,∞)`. Combined with `z` being locally
Lipschitz (Lemma 4.12, `locallyLipschitzOnCompacts_of_matVec_lipschitz`), Lebesgue's monotone
differentiation theorem gives `deriv z_i ≥ 0` a.e., from which `positiveZDownward` vanishes
identically and `positiveZUpward` equals `⟨𝟙, z⟩` exactly. These closed forms give
a.e.-differentiability of `positiveZUpward`/`positiveZDownward` (and the derivative identities
`deriv_pos_z_identities` provides in general) *without* the
`ScaledPrimalPathLocallyAffineAtDifferentiable` structural hypothesis, which `docs/Lasso.md`'s
Theorem 3.1 never assumes (its only extra hypothesis over Theorem 3.2 is monotonicity). -/

omit [Fintype ι] in
/-- If a coordinate of the scaled primal path is monotone nondecreasing on `[0,∞)` and
differentiable at `τ > 0`, its derivative there is nonnegative.

Informal proof: extend the coordinate to a function on all of `ℝ` that is monotone globally
(constant below `0`); it agrees with the original on the neighborhood `(0,∞)` of `τ`, so the
derivative is unchanged, and `HasDerivAt.nonneg_of_monotone` applies. -/
private lemma deriv_scaledPrimalPath_coord_nonneg_of_monotone
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (i : ι) (τ : ℝ) (hτ : 0 < τ)
    (h_mono : ∀ μ ν, 0 ≤ μ → μ ≤ ν →
      (μ * (x_lasso μ).ofLp i) ≤ (ν * (x_lasso ν).ofLp i))
    (h_diff : DifferentiableAt ℝ (fun t => t * (x_lasso t).ofLp i) τ) :
    0 ≤ deriv (fun t => t * (x_lasso t).ofLp i) τ := by
  set g : ℝ → ℝ := fun t => t * (x_lasso t).ofLp i with hg_def
  set g_ext : ℝ → ℝ := fun t => if 0 ≤ t then g t else g 0 with hg_ext_def
  have hg_ext_mono : Monotone g_ext := by
    intro a b hab
    by_cases ha : 0 ≤ a
    · have hb : 0 ≤ b := ha.trans hab
      simp only [hg_ext_def, ite_eq_left ha, ite_eq_left hb]
      exact h_mono a b ha hab
    · by_cases hb : 0 ≤ b
      · simp only [hg_ext_def, ite_eq_right ha, ite_eq_left hb]
        exact h_mono 0 b le_rfl hb
      · simp only [hg_ext_def, ite_eq_right ha, ite_eq_right hb]
        exact le_refl _
  have heq : g_ext =ᶠ[𝓝 τ] g := by
    filter_upwards [eventually_gt_nhds hτ] with t ht
    simp only [hg_ext_def, ite_eq_left ht.le]
  exact ((h_diff.hasDerivAt).congr_of_eventuallyEq heq).nonneg_of_monotone hg_ext_mono

/-- `positiveZDownward` vanishes identically on `[0, ∞)` when `z = scaledPrimalPath x_lasso`
is coordinatewise monotone nondecreasing there: the integrand `(1+u)·max 0 (-z_i'(u))`
vanishes a.e., since Lebesgue's monotone differentiation theorem gives `z_i' ≥ 0` a.e. -/
lemma positiveZDownward_eq_zero_of_monotone
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (μ : ℝ) (hμ : 0 ≤ μ)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_mono : ∀ ν ν', 0 ≤ ν → ν ≤ ν' → ∀ i, ν * (x_lasso ν).ofLp i ≤ ν' * (x_lasso ν').ofLp i) :
    positiveZDownward x_lasso μ = 0 := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · simp [positiveZDownward]
  simp only [positiveZDownward_def]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have h_ac : AbsolutelyContinuousOnInterval (fun t => t * (x_lasso t).ofLp i) 0 μ := by
    rw [show (fun t : ℝ => t * (x_lasso t).ofLp i) =
        (fun x : EuclideanSpace ℝ ι => x.ofLp i) ∘ scaledPrimalPath x_lasso from by
      funext t; simp [scaledPrimalPath, smul_eq_mul]]
    exact (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by
      simpa [dist_eq_norm] using PiLp.norm_apply_le (x - y) i)).comp_absolutelyContinuousOnInterval
      (h_regular.absolutelyContinuousOn_Icc 0 μ le_rfl hμ_pos.le)
  have h_ae_zero : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) μ →
      (1 + u) * max 0 (-deriv (fun t => t * (x_lasso t).ofLp i) u) = (0 : ℝ) := by
    rw [Set.uIoc_of_le hμ_pos.le]
    filter_upwards [h_ac.ae_differentiableAt] with u hdiff hu_mem
    rw [Set.uIcc_of_le hμ_pos.le] at hdiff
    have hu_deriv : 0 ≤ deriv (fun t => t * (x_lasso t).ofLp i) u :=
      deriv_scaledPrimalPath_coord_nonneg_of_monotone x_lasso i u hu_mem.1
        (fun a b ha hab => h_mono a b ha hab i) (hdiff ⟨hu_mem.1.le, hu_mem.2⟩)
    simp [max_eq_left (neg_nonpos.mpr hu_deriv)]
  rw [intervalIntegral.integral_congr_ae h_ae_zero, intervalIntegral.integral_zero]

/-- `positiveZUpward` equals `⟨𝟙, z⟩` on `[0, ∞)` when `z = scaledPrimalPath x_lasso` is
coordinatewise monotone nondecreasing there: the integrand `max 0 (z_i'(u))` equals `z_i'(u)`
a.e. (Lebesgue's monotone differentiation theorem), and FTC for the locally Lipschitz (hence
absolutely continuous) `z_i` gives `∫₀^μ z_i' = z_i(μ) - z_i(0) = z_i(μ)`. -/
lemma positiveZUpward_eq_sum_of_monotone
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (μ : ℝ) (hμ : 0 ≤ μ)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_mono : ∀ ν ν', 0 ≤ ν → ν ≤ ν' → ∀ i, ν * (x_lasso ν).ofLp i ≤ ν' * (x_lasso ν').ofLp i) :
    positiveZUpward x_lasso μ = ∑ i, (scaledPrimalPath x_lasso μ) i := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · simp [positiveZUpward, scaledPrimalPath]
  simp only [positiveZUpward_def]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h_ac : AbsolutelyContinuousOnInterval (fun t => t * (x_lasso t).ofLp i) 0 μ := by
    rw [show (fun t : ℝ => t * (x_lasso t).ofLp i) =
        (fun x : EuclideanSpace ℝ ι => x.ofLp i) ∘ scaledPrimalPath x_lasso from by
      funext t; simp [scaledPrimalPath, smul_eq_mul]]
    exact (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by
      simpa [dist_eq_norm] using PiLp.norm_apply_le (x - y) i)).comp_absolutelyContinuousOnInterval
      (h_regular.absolutelyContinuousOn_Icc 0 μ le_rfl hμ_pos.le)
  have h_eq_ae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) μ →
      max 0 (deriv (fun t => t * (x_lasso t).ofLp i) u) =
        deriv (fun t => t * (x_lasso t).ofLp i) u := by
    rw [Set.uIoc_of_le hμ_pos.le]
    filter_upwards [h_ac.ae_differentiableAt] with u hdiff hu_mem
    rw [Set.uIcc_of_le hμ_pos.le] at hdiff
    have hu_deriv : 0 ≤ deriv (fun t => t * (x_lasso t).ofLp i) u :=
      deriv_scaledPrimalPath_coord_nonneg_of_monotone x_lasso i u hu_mem.1
        (fun a b ha hab => h_mono a b ha hab i) (hdiff ⟨hu_mem.1.le, hu_mem.2⟩)
    exact max_eq_right hu_deriv
  rw [intervalIntegral.integral_congr_ae h_eq_ae, h_ac.integral_deriv_eq_sub]
  simp [scaledPrimalPath, smul_eq_mul]

/--
Monotone-case analogue of `deriv_pos_z_identities`: the same derivative identities for
`positiveZUpward`/`positiveZDownward`, but derived from coordinatewise monotonicity of
`z = scaledPrimalPath x_lasso` on `[0,∞)` instead of the structural
`ScaledPrimalPathLocallyAffineAtDifferentiable` hypothesis (which `docs/Lasso.md`'s Theorem 3.1
never assumes — its only extra hypothesis over Theorem 3.2 is monotonicity, `docs/Lasso.md`
Sec. 3.1).

Informal proof: `positiveZDownward_eq_zero_of_monotone` and `positiveZUpward_eq_sum_of_monotone`
give the *closed forms* `positiveZDownward x_lasso ≡ 0` and `positiveZUpward x_lasso μ = ∑ i,
z_i μ` for all `μ ≥ 0`, i.e. as an equality of functions on `[0,∞)`, not merely a.e. Since `τ >
0`, both sides agree with these closed forms on the open neighbourhood `(0,∞)` of `τ`
(`Filter.EventuallyEq` on `𝓝 τ`), so `deriv (positiveZDownward x_lasso) τ = deriv (fun _ => 0)
τ = 0` and `deriv (positiveZUpward x_lasso) τ = deriv (fun μ => ∑ i, z_i μ) τ = ∑ i, deriv z_i
τ` (linearity of `deriv` over the finite sum, using `h_path_diff` to justify termwise
differentiation). Finally, `deriv_scaledPrimalPath_coord_nonneg_of_monotone` gives `deriv z_i τ
≥ 0` for each `i` (Lebesgue's monotone differentiation theorem via the two-sided extension
trick), so `max 0 (deriv z_i τ) = deriv z_i τ` and `max 0 (-deriv z_i τ) = 0`, matching the
target identities exactly. Citation: `docs/Lasso.md`, Sec. 3.1/4.7 (Lemma 4.12) and the
standard monotone differentiation theorem (Mathlib: `Monotone.ae_hasDerivAt`,
`Mathlib/Analysis/Calculus/Monotone.lean`).
-/
lemma deriv_pos_z_identities_of_monotone
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (τ : ℝ) (hτ : 0 < τ)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_mono : ∀ ν ν', 0 ≤ ν → ν ≤ ν' → ∀ i, ν * (x_lasso ν).ofLp i ≤ ν' * (x_lasso ν').ofLp i)
    (h_path_diff : DifferentiableAt ℝ (scaledPrimalPath x_lasso) τ) :
    deriv (positiveZUpward x_lasso) τ = ∑ i, max 0 ((deriv (scaledPrimalPath x_lasso) τ) i) ∧
    deriv (positiveZDownward x_lasso) τ =
      ∑ i, (1 + τ) * max 0 (-((deriv (scaledPrimalPath x_lasso) τ) i)) := by
  -- Chain rule: derivative of each coordinate of the scaled primal path.
  -- Use the continuous linear equivalence `e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ)`
  -- (which strips the `PiLp` wrapper) and `hasDerivAt_pi` to extract coordinates.
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toContinuousLinearEquiv
  have h_coord_hasDerivAt (i : ι) : HasDerivAt (fun t => (scaledPrimalPath x_lasso t) i)
      ((deriv (scaledPrimalPath x_lasso) τ) i) τ := by
    simpa [e] using (hasDerivAt_pi.1
      (e.hasFDerivAt.comp_hasDerivAt τ h_path_diff.hasDerivAt)) i
  have h_deriv_coord_eq (i : ι) : deriv (fun t => (scaledPrimalPath x_lasso t) i) τ =
      (deriv (scaledPrimalPath x_lasso) τ) i :=
    (h_coord_hasDerivAt i).deriv
  -- Relate the coordinate function `t * (x_lasso t).ofLp i` to `scaledPrimalPath t` at i
  have h_fn_eq (i : ι) : (fun t => t * (x_lasso t).ofLp i) =
      (fun t => (scaledPrimalPath x_lasso t) i) := by
    ext t; simp [scaledPrimalPath, smul_eq_mul]
  -- Nonnegativity of coordinate derivatives from coordinatewise monotonicity.
  -- Uses `deriv_scaledPrimalPath_coord_nonneg_of_monotone` and rewrites the result
  -- from `deriv (fun t => t * (x_lasso t).ofLp i) τ` to `(deriv (scaledPrimalPath x_lasso) τ) i`.
  have h_nonneg (i : ι) : 0 ≤ (deriv (scaledPrimalPath x_lasso) τ) i := by
    simpa [h_fn_eq i, h_deriv_coord_eq i] using
      deriv_scaledPrimalPath_coord_nonneg_of_monotone x_lasso i τ hτ
        (fun a b ha hab => h_mono a b ha hab i)
        (by rw [h_fn_eq i]; exact (h_coord_hasDerivAt i).differentiableAt)
  -- Closed forms on a neighborhood of τ (using that τ > 0, so (0,∞) is an open nhd of τ)
  -- These follow from `positiveZDownward_eq_zero_of_monotone` and
  -- `positiveZUpward_eq_sum_of_monotone` which are defined above.
  have h_down_closed_on_nhds : positiveZDownward x_lasso =ᶠ[𝓝 τ] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hτ] with μ hμ
    exact positiveZDownward_eq_zero_of_monotone x_lasso μ hμ.le h_regular h_mono
  have h_up_closed_on_nhds : positiveZUpward x_lasso =ᶠ[𝓝 τ]
      fun μ => ∑ i, (scaledPrimalPath x_lasso μ) i := by
    filter_upwards [isOpen_Ioi.mem_nhds hτ] with μ hμ
    exact positiveZUpward_eq_sum_of_monotone x_lasso μ hμ.le h_regular h_mono
  -- Combine with nonnegativity to match the max expressions in the goal
  have h_up_final : deriv (positiveZUpward x_lasso) τ =
      ∑ i, max 0 ((deriv (scaledPrimalPath x_lasso) τ) i) := by
    calc
      deriv (positiveZUpward x_lasso) τ = deriv (fun μ => ∑ i, (scaledPrimalPath x_lasso μ) i) τ :=
        h_up_closed_on_nhds.deriv_eq
      _ = ∑ i, (deriv (scaledPrimalPath x_lasso) τ) i := by
        simpa [Finset.sum_fn, h_deriv_coord_eq] using
          deriv_sum (fun i _ => (h_coord_hasDerivAt i).differentiableAt)
      _ = ∑ i, max 0 ((deriv (scaledPrimalPath x_lasso) τ) i) := by
        simp [max_eq_right (h_nonneg _)]
  have h_down_final : deriv (positiveZDownward x_lasso) τ =
      ∑ i, (1 + τ) * max 0 (-((deriv (scaledPrimalPath x_lasso) τ) i)) := by
    simpa [max_eq_left (neg_nonpos.mpr (h_nonneg _)), deriv_const] using
      h_down_closed_on_nhds.deriv_eq
  exact ⟨h_up_final, h_down_final⟩

/--
Nonnegativity of the derivatives of `positiveZUpward` and `positiveZDownward`.
Used to bound a weighted combination `C1 / log(1/ε) + C3 * (1 / log(1/ε) * z_up' + z_down')` by a
single constant `max C1 C3` can discharge the nonnegativity side conditions of
`max_bound_algebra`-style arguments (e.g. in `Energy.lean`, Section 4.6, Eq. (789)/(806)).

The proof does not distribute `deriv` over a sum at breakpoints. Instead it shows
that both integral functions are monotone on nonnegative time, then uses
`MonotoneOn.derivWithin_nonneg` at differentiability points and Mathlib's zero
convention at nondifferentiability points.
-/
lemma positiveZUpward_monotoneOn
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)) :
    MonotoneOn (positiveZUpward x_lasso) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [positiveZUpward_def]
  apply Finset.sum_le_sum
  intro i _
  let g := fun u : ℝ => max 0 (deriv (fun u' => u' * x_lasso u' i) u)
  have h0a : IntervalIntegrable g volume 0 a :=
    max_zero_deriv_intervalIntegrable x_lasso i a ha h_regular
  have h0b : IntervalIntegrable g volume 0 b :=
    max_zero_deriv_intervalIntegrable x_lasso i b hb h_regular
  have hab_int : IntervalIntegrable g volume a b := h0b.mono_set (by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le hb]
    exact Set.Icc_subset_Icc ha le_rfl)
  have hadd := intervalIntegral.integral_add_adjacent_intervals h0a hab_int
  have hnonneg : 0 ≤ ∫ u in a..b, g u :=
    intervalIntegral.integral_nonneg_of_forall hab (fun u => le_max_left _ _)
  linarith

lemma positiveZDownward_monotoneOn
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)) :
    MonotoneOn (positiveZDownward x_lasso) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [positiveZDownward_def]
  apply Finset.sum_le_sum
  intro i _
  let g := fun u : ℝ => (1 + u) *
    max 0 (-deriv (fun u' => u' * x_lasso u' i) u)
  have h0a_neg := max_zero_neg_deriv_intervalIntegrable x_lasso i a ha h_regular
  have h0b_neg := max_zero_neg_deriv_intervalIntegrable x_lasso i b hb h_regular
  have h0a : IntervalIntegrable g volume 0 a := by
    dsimp [g]
    exact h0a_neg.continuousOn_mul (by fun_prop)
  have h0b : IntervalIntegrable g volume 0 b := by
    dsimp [g]
    exact h0b_neg.continuousOn_mul (by fun_prop)
  have hab_int : IntervalIntegrable g volume a b := h0b.mono_set (by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le hb]
    exact Set.Icc_subset_Icc ha le_rfl)
  have hadd := intervalIntegral.integral_add_adjacent_intervals h0a hab_int
  have hnonneg : 0 ≤ ∫ u in a..b, g u := by
    apply intervalIntegral.integral_nonneg hab
    intro u hu
    have ha' : 0 ≤ a := ha
    exact mul_nonneg (by linarith [ha', hu.1]) (le_max_left _ _)
  linarith

lemma positiveZ_deriv_nonneg
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (τ : ℝ) (hτ : 0 ≤ τ)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)) :
    0 ≤ deriv (positiveZUpward x_lasso) τ ∧ 0 ≤ deriv (positiveZDownward x_lasso) τ := by
  have h_up_mono := positiveZUpward_monotoneOn x_lasso h_regular
  have h_down_mono := positiveZDownward_monotoneOn x_lasso h_regular
  constructor
  · by_cases hd : DifferentiableAt ℝ (positiveZUpward x_lasso) τ
    · have h := h_up_mono.derivWithin_nonneg (x := τ)
      rwa [hd.derivWithin (uniqueDiffOn_Ici 0 τ hτ)] at h
    · simp [deriv_zero_of_not_differentiableAt hd]
  · by_cases hd : DifferentiableAt ℝ (positiveZDownward x_lasso) τ
    · have h := h_down_mono.derivWithin_nonneg (x := τ)
      rwa [hd.derivWithin (uniqueDiffOn_Ici 0 τ hτ)] at h
    · simp [deriv_zero_of_not_differentiableAt hd]

/-- The scaled primal path of the Lasso family vanishes near `μ = 0` (for `μ < 1 / max ‖r - λ𝟙‖∞ 1`
the LCP has the zero solution, by `lcp_eq_iff_of_small_mu`), so its derivative at `0` is `0`. -/
lemma deriv_scaledPrimalPath_zero_eq_zero
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (hM_psd : IsPositiveSemidefinite M)
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ)) :
    deriv (scaledPrimalPath x_lasso) 0 = 0 := by
  let N : ℝ := ⨆ i, |r i - lambda|
  let denom : ℝ := max N (1 : ℝ)
  have h_denom_pos : 0 < denom := by
    dsimp [denom, N]
    exact lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1)
  have h_path_zero_near_zero : ∃ μ₀ > 0,
      ∀ μ ∈ Set.Icc (0 : ℝ) μ₀, scaledPrimalPath x_lasso μ = 0 := by
    refine ⟨(1 / denom) / 2, half_pos (div_pos (by norm_num) h_denom_pos), ?_⟩
    intro μ hμ
    rcases hμ with ⟨hμ_low, hμ_high⟩
    by_cases hμ_zero : μ = 0
    · subst hμ_zero; simp [scaledPrimalPath]
    · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_low (Ne.symm hμ_zero)
      have hx_min : IsPositiveLassoMinimizer M r lambda μ (x_lasso μ) := hx_lasso μ hμ_pos
      have hpos : 0 < 1 / denom := div_pos (by norm_num) h_denom_pos
      have hμ_small : μ < 1 / denom := by linarith
      have hx_zero : x_lasso μ = 0 := by
        rcases (pos_lasso_is_lcp M r lambda μ (x_lasso μ) hM_psd).mp hx_min with
          ⟨v, hv⟩
        exact ((lcp_eq_iff_of_small_mu M r lambda μ hM_psd
          hμ_pos hμ_small (x_lasso μ) v).mp hv).1
      dsimp [scaledPrimalPath]
      rw [hx_zero, smul_zero]
  rcases h_path_zero_near_zero with ⟨μ₀, hμ₀_pos, h_zero⟩
  -- Now prove deriv = 0 at 0
  have h_deriv_zero : deriv (scaledPrimalPath x_lasso) 0 = 0 := by
    by_cases hd : DifferentiableAt ℝ (scaledPrimalPath x_lasso) 0
    · have h_zero_right : ∀ᶠ t in 𝓝[>] 0, scaledPrimalPath x_lasso t = 0 := by
        filter_upwards [Ioo_mem_nhdsGT hμ₀_pos] with t ht
        exact h_zero t ⟨ht.1.le, ht.2.le⟩
      have h_f0 : scaledPrimalPath x_lasso 0 = 0 := by
        simpa using h_zero 0 ⟨le_refl 0, hμ₀_pos.le⟩
      have h_slope_eq : (fun _ => (0 : EuclideanSpace ℝ ι)) =ᶠ[𝓝[>] 0]
          (fun t : ℝ => t⁻¹ • (scaledPrimalPath x_lasso (0 + t) -
            scaledPrimalPath x_lasso 0)) := by
        filter_upwards [h_zero_right] with t ht
        simp [ht, h_f0]
      have h_tendsto_zero : Tendsto
          (fun t : ℝ => t⁻¹ • (scaledPrimalPath x_lasso (0 + t) - scaledPrimalPath x_lasso 0))
          (𝓝[>] 0) (𝓝 (0 : EuclideanSpace ℝ ι)) :=
        Filter.Tendsto.congr' h_slope_eq
          (tendsto_const_nhds (x := (0 : EuclideanSpace ℝ ι)))
      have h_tendsto_deriv := hd.hasDerivAt.tendsto_slope_zero_right
      exact tendsto_nhds_unique h_tendsto_deriv h_tendsto_zero
    · exact deriv_zero_of_not_differentiableAt hd
  exact h_deriv_zero

/-- Explicit regularity of a selected positive-Lasso path: each coordinate of
the scaled path is locally affine at every nonnegative parameter where that
coordinate is differentiable.

This property holds for a particular piecewise-affine path produced by an
active-set/LARS selection. It does not follow merely from pointwise optimality
when the primal minimizer is nonunique: an arbitrary selection may move
nonlinearly inside the kernel of the positive-semidefinite matrix while keeping
the same dual certificate.

The domain includes `μ = 0`: by Lemma 4.10 of `docs/Lasso.md` (Sec. 4.5), the
parametric LCP solution is the trivial one, `z(μ) = 0`, for all `μ` in some
interval `[0, μ₀)`, so the scaled path is (constantly, hence affinely) regular
all the way down to the boundary parameter `0`, not just on the open ray.
-/
structure ScaledPrimalPathLocallyAffineAtDifferentiable
    (x_lasso : ℝ → EuclideanSpace ℝ ι) : Prop where
  eventually_affine :
    ∀ i μ, 0 ≤ μ →
      DifferentiableAt ℝ (fun t => t * (x_lasso t).ofLp i) μ →
      ∃ a b, ∀ᶠ t in 𝓝 μ, t * (x_lasso t).ofLp i = a * t + b

omit [Fintype ι] in
/--
Local-affinity projection for a selected positive-Lasso regularization path.

INFORMAL PROOF:
The hypothesis `h_local_affine` says exactly that every differentiable coordinate
of the selected scaled path agrees with an affine function on a neighborhood of
each positive parameter. Applying its `eventually_affine` field proves the
conclusion directly.

This hypothesis is essential. For a singular PSD matrix, the primal solution of
the parametric LCP can be nonunique even though its dual solution is unique. For
example, with the two-by-two all-ones matrix, `r = (2,2)`, and `λ = 0`, every
nonnegative split of total mass `2μ - 1` solves the scaled LCP when `μ > 1/2`.
Choosing that split by a smooth non-affine weight gives a differentiable minimizer
selection which is not locally affine, while the dual path is identically zero.

References:
• Efron, Hastie, Johnstone & Tibshirani, "Least Angle Regression",
  Ann. Statist. 32 (2004), Thm. 1, https://doi.org/10.1214/009053604000000067
  (constructs a particular piecewise-linear LARS solution path).
• Tibshirani, "The Lasso Problem and Uniqueness" (2013),
  https://arxiv.org/abs/1206.0313 (distinguishes nonunique lasso minimizers from
  the particular continuous piecewise-linear path selected by the extended LARS
  algorithm).
• `docs/Lasso.md`, Sections 4.5--4.6, assumes an absolutely continuous selected
  primal path and proves piecewise regularity only for the unique dual path.
-/
lemma scaledPrimalPath_coord_affine_at_differentiable
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (h_local_affine : ScaledPrimalPathLocallyAffineAtDifferentiable x_lasso)
    (i : ι) (μ : ℝ) (hμ : 0 ≤ μ)
    (h_diff : DifferentiableAt ℝ (fun u' => u' * (x_lasso u').ofLp i) μ) :
    ∃ a b, ∀ᶠ t in 𝓝 μ, t * (x_lasso t).ofLp i = a * t + b := by
  exact h_local_affine.eventually_affine i μ hμ h_diff

/--
INFORMAL PROOF:
Differentiability of the vector-valued scaled path `z(μ) = μx(μ)` implies
differentiability of each coordinate `z_i`.  By
`scaledPrimalPath_coord_affine_at_differentiable` the coordinate is locally
affine at that point, and `deriv_locally_constant_of_eventually_affine` turns
local affinity into local constancy of the derivative.

The `0 ≤ τ'` hypothesis matches the domain on which
`ScaledPrimalPathLocallyAffineAtDifferentiable` records regularity: the
nonnegative parameter domain used by the Lasso path (see the structure's
docstring for why `μ = 0` is included).
-/
lemma scaledPrimalPath_deriv_locally_constant
    {ι : Type*} [Finite ι]
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (h_local_affine : ScaledPrimalPathLocallyAffineAtDifferentiable x_lasso)
    (τ' : ℝ) (i' : ι) (hτ' : 0 ≤ τ')
    (h_diff : DifferentiableAt ℝ (scaledPrimalPath x_lasso) τ') :
    ∃ ε > 0, ∀ t, |t - τ'| < ε →
      deriv (fun u' => (scaledPrimalPath x_lasso u') i') t =
      deriv (fun u' => (scaledPrimalPath x_lasso u') i') τ' := by
  have := Fintype.ofFinite ι
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toContinuousLinearEquiv
  have h_coord_diff : DifferentiableAt ℝ (fun u' => (scaledPrimalPath x_lasso u') i') τ' := by
    have h_hasDeriv : HasDerivAt (fun u' => e (scaledPrimalPath x_lasso u'))
        (e (deriv (scaledPrimalPath x_lasso) τ')) τ' :=
      e.hasFDerivAt.comp_hasDerivAt τ' h_diff.hasDerivAt
    exact ((hasDerivAt_pi.1 h_hasDeriv) i').differentiableAt
  have h_aff := scaledPrimalPath_coord_affine_at_differentiable
    x_lasso h_local_affine i' τ' hτ' h_coord_diff
  exact deriv_locally_constant_of_eventually_affine h_aff

/--
Almost every point of `[0, s]` is a differentiability point of the scaled primal path,
obtained coordinate-by-coordinate from the scalar Mathlib fact
`AbsolutelyContinuousOnInterval.ae_differentiableAt` (which does not generalize to
vector-valued curves) via `LipschitzWith.comp_absolutelyContinuousOnInterval` and the
finite-coordinate characterization `differentiableAt_piLp` of differentiability on
`EuclideanSpace ℝ ι = PiLp 2 (fun _ => ℝ)`.
-/
lemma scaledPrimalPath_ae_differentiable
    {x_lasso : ℝ → EuclideanSpace ℝ ι} {s : ℝ} (hs : 0 < s)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)) :
    ∀ᵐ τ ∂volume, τ ∈ Set.Icc 0 s → DifferentiableAt ℝ (scaledPrimalPath x_lasso) τ := by
  have hs_nonneg : 0 ≤ s := le_of_lt hs
  have h_ac : AbsolutelyContinuousOnInterval (scaledPrimalPath x_lasso) 0 s :=
    h_regular.absolutelyContinuousOn_Icc 0 s le_rfl hs_nonneg
  have h_coord : ∀ i : ι, ∀ᵐ τ ∂volume, τ ∈ Set.Icc 0 s →
      DifferentiableAt ℝ (fun t => (scaledPrimalPath x_lasso t) i) τ := by
    intro i
    have h_lip : LipschitzWith 1 (fun x : EuclideanSpace ℝ ι => x i) :=
      LipschitzWith.of_dist_le_mul (fun x y => by
        simpa [dist_eq_norm] using PiLp.norm_apply_le (x - y) i)
    have h_ac_i : AbsolutelyContinuousOnInterval
        ((fun x : EuclideanSpace ℝ ι => x i) ∘ scaledPrimalPath x_lasso) 0 s :=
      h_lip.comp_absolutelyContinuousOnInterval h_ac
    have h := h_ac_i.ae_differentiableAt
    rwa [Set.uIcc_of_le hs_nonneg] at h
  have h_all : ∀ᵐ τ ∂volume, ∀ i : ι, τ ∈ Set.Icc 0 s →
      DifferentiableAt ℝ (fun t => (scaledPrimalPath x_lasso t) i) τ :=
    ae_all_iff.2 h_coord
  filter_upwards [h_all] with τ hτ hτ_mem
  exact (differentiableAt_piLp 2).2 (fun i => hτ i hτ_mem)

/--
Almost every point of `[0, s]` is a differentiability point of both
`positiveZUpward` and `positiveZDownward`.

Informal proof: combine a.e. differentiability of the scaled primal path
(`scaledPrimalPath_ae_differentiable`) with local affinity of its coordinates
(`scaledPrimalPath_deriv_locally_constant`) to get, for a.e. `τ`, that every
coordinate derivative of `x_lasso` is locally constant near `τ`; this makes each
summand of `positiveZUpward`/`positiveZDownward` an integral of a function that is
continuous (indeed locally constant) at `τ`, hence differentiable there by the
Fundamental Theorem of Calculus (`intervalIntegral.integral_hasDerivAt_right`,
via `positiveZUpward_summand_hasDerivAt` / `positiveZDownward_summand_hasDerivAt`),
and a finite sum of differentiable functions is differentiable
(`DifferentiableAt.fun_sum`). The single exceptional point `τ = 0`, where local
affinity is not assumed, is discarded for free since `{0}` is Lebesgue-null.
-/
lemma positiveZ_ae_differentiable
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (s : ℝ) (hs : 0 < s)
    (h_local_affine : ScaledPrimalPathLocallyAffineAtDifferentiable x_lasso)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)) :
    ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
      DifferentiableAt ℝ (positiveZUpward x_lasso) τ ∧
      DifferentiableAt ℝ (positiveZDownward x_lasso) τ := by
  have h_path_diff_ae := scaledPrimalPath_ae_differentiable hs h_regular
  have h_ne_zero : ∀ᵐ τ ∂volume, τ ≠ (0 : ℝ) := by
    rw [ae_iff]
    have heq : {a : ℝ | ¬ a ≠ 0} = {0} := by ext a; simp
    rw [heq]
    exact Real.volume_singleton
  filter_upwards [h_path_diff_ae, h_ne_zero] with τ h_path_diff hτ_ne
  intro hτ_mem
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.left (Ne.symm hτ_ne)
  have h_path_diff_at : DifferentiableAt ℝ (scaledPrimalPath x_lasso) τ := h_path_diff hτ_mem
  have h_const : ∀ i, ∃ ε > 0, ∀ t, |t - τ| < ε →
      deriv (fun u' => u' * (x_lasso u').ofLp i) t =
      deriv (fun u' => u' * (x_lasso u').ofLp i) τ := fun i =>
    scaledPrimalPath_deriv_locally_constant x_lasso h_local_affine τ i hτ_pos.le h_path_diff_at
  refine ⟨?_, ?_⟩
  · simp only [funext (positiveZUpward_def _)]
    exact DifferentiableAt.fun_sum (fun i _ =>
      (positiveZUpward_summand_hasDerivAt x_lasso τ hτ_mem.left i h_regular
        (h_const i)).differentiableAt)
  · simp only [funext (positiveZDownward_def _)]
    exact DifferentiableAt.fun_sum (fun i _ =>
      (positiveZDownward_summand_hasDerivAt x_lasso τ hτ_mem.left i h_regular
        (h_const i)).differentiableAt)

/--
Monotone-case analogue of `positiveZ_ae_differentiable`: a.e. differentiability of
`positiveZUpward`/`positiveZDownward` on `[0,s]`, derived from coordinatewise monotonicity of
`z = scaledPrimalPath x_lasso` instead of `ScaledPrimalPathLocallyAffineAtDifferentiable`.

Informal proof: by the closed forms `positiveZDownward_eq_zero_of_monotone`
(`positiveZDownward x_lasso ≡ 0` on `[0,∞)`) and `positiveZUpward_eq_sum_of_monotone`
(`positiveZUpward x_lasso μ = ∑ i, z_i μ` on `[0,∞)`), both functions agree *everywhere* on
`(0,∞)` with, respectively, the constant `0` and the finite sum `∑ i, z_i`. Both of these are
differentiable at every `τ` where `z` itself is (the constant trivially; the finite sum by
linearity), and `z` is differentiable a.e. on `[0,s]` purely from `h_regular`
(`scaledPrimalPath_ae_differentiable`, needing no structural hypothesis at all). Excluding the
single point `τ = 0` (Lebesgue-null, as in `positiveZ_ae_differentiable`) so that the closed
forms' `(0,∞)`-agreement gives a genuine two-sided `EventuallyEq` at `τ`, transporting
differentiability along it gives the claim. Citation: `docs/Lasso.md`, Sec. 3.1/4.7 (Lemma
4.12); Mathlib's `Monotone.ae_hasDerivAt` for the underlying Lebesgue monotone-differentiation
fact used by the closed forms.
-/
lemma positiveZ_ae_differentiable_of_monotone
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (s : ℝ) (hs : 0 < s)
    (h_mono : ∀ ν ν', 0 ≤ ν → ν ≤ ν' → ∀ i, ν * (x_lasso ν).ofLp i ≤ ν' * (x_lasso ν').ofLp i)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)) :
    ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
      DifferentiableAt ℝ (positiveZUpward x_lasso) τ ∧
      DifferentiableAt ℝ (positiveZDownward x_lasso) τ := by
  have h_path_diff_ae := scaledPrimalPath_ae_differentiable hs h_regular
  have h_ne_zero : ∀ᵐ τ ∂volume, τ ≠ (0 : ℝ) := by
    rw [ae_iff]
    have heq : {a : ℝ | ¬ a ≠ 0} = {0} := by ext a; simp
    rw [heq]
    exact Real.volume_singleton
  filter_upwards [h_path_diff_ae, h_ne_zero] with τ h_path_diff hτ_ne
  intro hτ_mem
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.left (Ne.symm hτ_ne)
  have h_path_diff_at : DifferentiableAt ℝ (scaledPrimalPath x_lasso) τ := h_path_diff hτ_mem
  have h_pos_mem : Set.Ioi (0 : ℝ) ∈ 𝓝 τ :=
    isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hτ_pos)
  have h_down_eq : positiveZDownward x_lasso =ᶠ[𝓝 τ] fun _ => (0 : ℝ) := by
    filter_upwards [h_pos_mem] with μ hμ
    exact positiveZDownward_eq_zero_of_monotone x_lasso μ hμ.le h_regular h_mono
  have h_up_eq : positiveZUpward x_lasso =ᶠ[𝓝 τ]
      fun μ => ∑ i, (scaledPrimalPath x_lasso μ) i := by
    filter_upwards [h_pos_mem] with μ hμ
    exact positiveZUpward_eq_sum_of_monotone x_lasso μ hμ.le h_regular h_mono
  have h_down_diff : DifferentiableAt ℝ (positiveZDownward x_lasso) τ :=
    (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq h_down_eq
  have h_coord_diff (i : ι) : DifferentiableAt ℝ
      (fun μ => (scaledPrimalPath x_lasso μ) i) τ :=
    (differentiableAt_piLp 2).1 h_path_diff_at i
  have h_sum_diff : DifferentiableAt ℝ
      (fun μ => ∑ i ∈ Finset.univ, (scaledPrimalPath x_lasso μ) i) τ :=
    DifferentiableAt.fun_sum (fun i hi => h_coord_diff i)
  have h_up_diff : DifferentiableAt ℝ (positiveZUpward x_lasso) τ :=
    h_sum_diff.congr_of_eventuallyEq h_up_eq
  exact ⟨h_up_diff, h_down_diff⟩

/--
The bounding function quantities at `τ = 0` are `0`.
Informal proof: `positiveZUpward` and `positiveZDownward` are integrated quantities
starting from `0`, so they evaluate to `0` at `τ = 0`.
-/
lemma z_upward_downward_zero (x_lasso : ℝ → EuclideanSpace ℝ ι) :
    positiveZUpward x_lasso 0 = 0 ∧ positiveZDownward x_lasso 0 = 0 := by
  simp [positiveZUpward, positiveZDownward]

/--
`positiveZUpward x_lasso` is absolutely continuous on `[0, s]`.

Informal proof: `positiveZUpward x_lasso μ = ∑ i, ∫ u in 0..μ, max 0 (deriv f_i u)`, where
`f_i u = u * x_lasso(u) i`. Each summand is the interval integral (from a fixed lower endpoint)
of the `L¹` function `max 0 (deriv f_i)` (integrable by `max_zero_deriv_intervalIntegrable`,
itself a consequence of the 1-Lipschitz coordinate projection applied to `h_regular`), hence
absolutely continuous by the FTC-type lemma
`IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral`. Summing finitely many
absolutely continuous functions (`absolutelyContinuousOnInterval_sum`) gives the claim.

CITATION: `docs/Lasso.md`, Section 4.6.
-/
lemma positiveZUpward_ac {ι : Type*} [Fintype ι]
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (s : ℝ) (hs : 0 ≤ s)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)) :
    AbsolutelyContinuousOnInterval (positiveZUpward x_lasso) 0 s := by
  simp only [funext (positiveZUpward_def _)]
  apply absolutelyContinuousOnInterval_sum Finset.univ
    (fun i (μ : ℝ) => ∫ u in (0 : ℝ)..μ, max 0 (deriv (fun u' => u' * (x_lasso u').ofLp i) u))
  intro i _
  have h_int : IntervalIntegrable
      (fun u => max 0 (deriv (fun u' => u' * (x_lasso u').ofLp i) u)) volume 0 s :=
    max_zero_deriv_intervalIntegrable x_lasso i s hs h_regular
  exact h_int.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc

/--
`positiveZDownward x_lasso` is absolutely continuous on `[0, s]`.

Informal proof: same shape as `positiveZUpward_ac`, using
`max_zero_neg_deriv_intervalIntegrable` for the integrability of the summand
`(1+u) * max 0 (-deriv f_i u)`.

CITATION: `docs/Lasso.md`, Section 4.6.
-/
lemma positiveZDownward_ac {ι : Type*} [Fintype ι]
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (s : ℝ) (hs : 0 ≤ s)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)) :
    AbsolutelyContinuousOnInterval (positiveZDownward x_lasso) 0 s := by
  simp only [funext (positiveZDownward_def _)]
  apply absolutelyContinuousOnInterval_sum Finset.univ
    (fun i (μ : ℝ) => ∫ u in (0 : ℝ)..μ,
      (1 + u) * max 0 (-deriv (fun u' => u' * (x_lasso u').ofLp i) u))
  intro i _
  have h_int : IntervalIntegrable
      (fun u => (1 + u) * max 0 (-deriv (fun u' => u' * (x_lasso u').ofLp i) u))
      volume 0 s :=
    (max_zero_neg_deriv_intervalIntegrable x_lasso i s hs h_regular).continuousOn_mul
      (by fun_prop)
  exact h_int.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc

end Lasso
