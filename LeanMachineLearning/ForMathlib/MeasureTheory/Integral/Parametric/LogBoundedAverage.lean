/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.JensenLog
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ContDiffParametric
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.LogBoundedMixture
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.LogBoundedDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Averages of functions with logarithmically bounded derivatives

If the first two derivatives of every function `f a > 0` are at most `C * f a`, with the same `C`
for all `a`, then the average of the functions over `a` has the same property. The derivatives can
be taken under the integral, because `f a` changes at most by the factor `exp C` on a ball of
radius one.

## Main results

* `HasLogBoundedDerivs.integral`, and `HasLogBoundedDerivs.integral_of_dominated` for a bound that
  depends on the function.
* `HasLogBoundedDerivs.differentiable_log_integral_comp_mul_add_and_abs_deriv_le`: the logarithm of
  an average of `h (u * a + r)` over `a` and `r` has a derivative of size at most `A * C` for
  `|a| ≤ A`.
* `HasLogBoundedDerivs.integral_real`, `HasLogBoundedDerivs.integral_real_of_dominated`: the case
  of functions on `ℝ`, where the measurability of the derivatives is automatic.

## References

No source found. The mixtures `∫ h (ℓ ξ p) dP(ξ)` of one function, where the linear maps `ℓ ξ` are
not bounded, are treated in `MeasureTheory.contDiff_two_integral_comp_clm`.
-/

public section

open MeasureTheory Real Filter Topology

/-- **An average of functions with logarithmically bounded derivatives**, where the bound `C a`
depends on the function. The functions `C a * f a` are locally dominated, and their average is at
most `K` times the average of the functions `f a`. Then the derivatives of the average are at most
`K` times the average. -/
theorem HasLogBoundedDerivs.integral_of_dominated {F X : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace X] {P : Measure X} [NeZero P] {f : X → F → ℝ} {C : X → ℝ}
    {K : ℝ} (hf : ∀ a, HasLogBoundedDerivs (f a) (C a)) (hi : ∀ u, Integrable (fun a => f a u) P)
    (hm1 : ∀ u, AEStronglyMeasurable (fun a => fderiv ℝ (f a) u) P)
    (hm2 : ∀ u, AEStronglyMeasurable (fun a => fderiv ℝ (fderiv ℝ (f a)) u) P)
    (hCi : ∀ u, Integrable (fun a => C a * f a u) P)
    (hdom : ∀ u₀ : F, ∃ s ∈ 𝓝 u₀, ∃ b : X → ℝ, Integrable b P ∧ ∀ a, ∀ u ∈ s, C a * f a u ≤ b a)
    (hK : ∀ u, ∫ a, C a * f a u ∂P ≤ K * ∫ a, f a u ∂P) :
    HasLogBoundedDerivs (fun u => ∫ a, f a u ∂P) K := by
  obtain ⟨h1, h2, h3⟩ := contDiff_two_integral_of_dominated (𝕜 := ℝ) (G := fun u a => f a u) hi
    (.of_forall fun a => (hf a).contDiff) hm1 hm2
    (fun u₀ => (hdom u₀).imp fun s hs => ⟨hs.1, hs.2.imp fun b h => ⟨h.1,
      .of_forall fun a u hu => ((hf a).norm_fderiv_le u).trans (h.2 a u hu)⟩⟩)
    fun u₀ => (hdom u₀).imp fun s hs => ⟨hs.1, hs.2.imp fun b h => ⟨h.1,
      .of_forall fun a u hu => ((hf a).norm_fderiv_fderiv_le u).trans (h.2 a u hu)⟩⟩
  refine ⟨h1, fun u => integral_pos_of_ae_pos (.of_forall fun a => (hf a).pos u) (hi u),
    fun u => ?_, fun u => ?_⟩
  · rw [h2]
    exact (norm_integral_le_of_norm_le (hCi u)
      (.of_forall fun a => (hf a).norm_fderiv_le u)).trans (hK u)
  · rw [h3]
    exact (norm_integral_le_of_norm_le (hCi u)
      (.of_forall fun a => (hf a).norm_fderiv_fderiv_le u)).trans (hK u)

/-- **An average of functions with a common logarithmic bound of the derivatives** satisfies the
same bound. -/
theorem HasLogBoundedDerivs.integral {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace X] {P : Measure X} [NeZero P] {f : X → F → ℝ} {C : ℝ}
    (hf : ∀ a, HasLogBoundedDerivs (f a) C) (hi : ∀ u, Integrable (fun a => f a u) P)
    (hm1 : ∀ u, AEStronglyMeasurable (fun a => fderiv ℝ (f a) u) P)
    (hm2 : ∀ u, AEStronglyMeasurable (fun a => fderiv ℝ (fderiv ℝ (f a)) u) P) :
    HasLogBoundedDerivs (fun u => ∫ a, f a u ∂P) C := by
  obtain ⟨a₀⟩ : Nonempty X := P.nonempty_of_neZero
  have hC := (hf a₀).nonneg
  refine .integral_of_dominated hf hi hm1 hm2 (fun u => (hi u).const_mul C) (fun u₀ => ?_)
    fun u => (integral_const_mul _ _).le
  refine ⟨Metric.ball u₀ 1, Metric.ball_mem_nhds _ one_pos, fun a => C * (f a u₀ * exp C),
    ((hi u₀).mul_const _).const_mul _, fun a u hu => mul_le_mul_of_nonneg_left ?_ hC⟩
  refine (apply_le_mul_exp_of_norm_fderiv_le (hf a).differentiable (hf a).pos
    (hf a).norm_fderiv_le u₀ u).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) ((hf a).pos _).le)
  exact mul_le_of_le_one_right hC (mem_ball_iff_norm.1 hu).le

/-- The derivative in a real parameter is measurable in the other variable. -/
private theorem aestronglyMeasurable_fderiv_real {X E : Type*} [MeasurableSpace X] {P : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : X → ℝ → E} (hg : ∀ a, Differentiable ℝ (g a))
    (hm : ∀ u, AEStronglyMeasurable (fun a => g a u) P) (u : ℝ) :
    AEStronglyMeasurable (fun a => fderiv ℝ (g a) u) P := by
  have h1 : AEStronglyMeasurable (fun a => deriv (g a) u) P :=
    aestronglyMeasurable_of_hasDerivAt_param (.of_forall fun a => (hg a u).hasDerivAt) hm
  simp only [← toSpanSingleton_deriv]
  exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ)).continuous.comp_aestronglyMeasurable h1

/-- The second derivative in a real parameter is measurable in the other variable. -/
private theorem aestronglyMeasurable_fderiv_fderiv_real {X : Type*} [MeasurableSpace X]
    {P : Measure X} {f : X → ℝ → ℝ} {C : X → ℝ} (hf : ∀ a, HasLogBoundedDerivs (f a) (C a))
    (hm : ∀ u, AEStronglyMeasurable (fun a => f a u) P) (u : ℝ) :
    AEStronglyMeasurable (fun a => fderiv ℝ (fderiv ℝ (f a)) u) P :=
  aestronglyMeasurable_fderiv_real (fun a => (hf a).differentiable_fderiv)
    (aestronglyMeasurable_fderiv_real (fun a => (hf a).differentiable) hm) u

/-- An average of functions on `ℝ` with logarithmically bounded derivatives, where the bound `C a`
depends on the function. Here the derivatives are automatically measurable in the other variable. -/
theorem HasLogBoundedDerivs.integral_real_of_dominated {X : Type*} [MeasurableSpace X]
    {P : Measure X} [NeZero P] {f : X → ℝ → ℝ} {C : X → ℝ} {K : ℝ}
    (hf : ∀ a, HasLogBoundedDerivs (f a) (C a)) (hi : ∀ u, Integrable (fun a => f a u) P)
    (hCi : ∀ u, Integrable (fun a => C a * f a u) P)
    (hdom : ∀ u₀ : ℝ, ∃ s ∈ 𝓝 u₀, ∃ b : X → ℝ, Integrable b P ∧ ∀ a, ∀ u ∈ s, C a * f a u ≤ b a)
    (hK : ∀ u, ∫ a, C a * f a u ∂P ≤ K * ∫ a, f a u ∂P) :
    HasLogBoundedDerivs (fun u => ∫ a, f a u ∂P) K :=
  have hm := fun u => (hi u).aestronglyMeasurable
  .integral_of_dominated hf hi
    (aestronglyMeasurable_fderiv_real (fun a => (hf a).differentiable) hm)
    (aestronglyMeasurable_fderiv_fderiv_real hf hm) hCi hdom hK

/-- An average of functions on `ℝ` with a common logarithmic bound of the derivatives. Here the
derivatives are automatically measurable in the other variable. -/
theorem HasLogBoundedDerivs.integral_real {X : Type*}
    [MeasurableSpace X] {P : Measure X} [NeZero P] {f : X → ℝ → ℝ} {C : ℝ}
    (hf : ∀ a, HasLogBoundedDerivs (f a) C) (hi : ∀ u, Integrable (fun a => f a u) P) :
    HasLogBoundedDerivs (fun u => ∫ a, f a u ∂P) C := by
  have hm := fun u => (hi u).aestronglyMeasurable
  exact .integral hf hi (aestronglyMeasurable_fderiv_real (fun a => (hf a).differentiable) hm)
    (aestronglyMeasurable_fderiv_fderiv_real hf hm)

/-- **The logarithm of an average over random slopes.** The derivatives of `h` are at most `C * h`,
and the slopes `a` are at most `A` in absolute value. Then the logarithm of the average of
`h (u * a + r)` is differentiable in `u`, and its derivative is at most `A * C`. -/
theorem HasLogBoundedDerivs.differentiable_log_integral_comp_mul_add_and_abs_deriv_le {X : Type*}
    [MeasurableSpace X] {P : Measure X} [NeZero P] {h : ℝ → ℝ} {C A : ℝ}
    (hh : HasLogBoundedDerivs h C) {a r : X → ℝ} (ha : ∀ᵐ ξ ∂P, |a ξ| ≤ A)
    (hi : ∀ u, Integrable (fun ξ => h (u * a ξ + r ξ)) P) :
    Differentiable ℝ (fun u => log (∫ ξ, h (u * a ξ + r ξ) ∂P)) ∧
      ∀ u, |deriv (fun u => log (∫ ξ, h (u * a ξ + r ξ) ∂P)) u| ≤ A * C := by
  obtain ⟨ξ₀, hξ₀⟩ := ha.exists
  have hA : 0 ≤ A := (abs_nonneg _).trans hξ₀
  rcases hA.eq_or_lt with rfl | hA
  · have h0 : (fun u => log (∫ ξ, h (u * a ξ + r ξ) ∂P)) = fun _ => log (∫ ξ, h (r ξ) ∂P) :=
      funext fun u => congrArg log (integral_congr_ae (ha.mono fun ξ hξ => by
        beta_reduce
        rw [abs_nonpos_iff.1 hξ, mul_zero, zero_add]))
    rw [h0]
    exact ⟨differentiable_const _, fun u => by simp⟩
  -- the slopes `a / A`, cut off at one, have the norm at most one
  set b : X → ℝ := fun ξ => max (-1) (min 1 (a ξ / A))
  have hb (ξ : X) : |b ξ| ≤ 1 :=
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hab : ∀ᵐ ξ ∂P, ∀ u, h (u * b ξ + r ξ) = h (A⁻¹ * u * a ξ + r ξ) := by
    filter_upwards [ha] with ξ hξ u
    have h1 : |a ξ / A| ≤ 1 := by rwa [abs_div, abs_of_pos hA, div_le_one hA]
    simp only [b]
    rw [min_eq_right (abs_le.1 h1).2, max_eq_right (abs_le.1 h1).1]
    congr 2
    ring
  have hH (ξ : X) : HasLogBoundedDerivs (fun u => h (u * b ξ + r ξ)) C := by
    have h1 : ‖(b ξ) • ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := by
      simpa [norm_smul] using hb ξ
    simpa [mul_comm] using (hh.comp_add_const (r ξ)).comp_clm_of_le
      ((b ξ) • ContinuousLinearMap.id ℝ ℝ) h1 (pow_le_one₀ (norm_nonneg _) h1)
  have hJ := HasLogBoundedDerivs.integral_real (P := P) hH fun u =>
    (hi (A⁻¹ * u)).congr (hab.mono fun ξ hξ => (hξ u).symm)
  set J : ℝ → ℝ := fun u => ∫ ξ, h (u * b ξ + r ξ) ∂P
  have hJe : (fun u => log (∫ ξ, h (u * a ξ + r ξ) ∂P)) = fun u => log (J (A * u)) :=
    funext fun u => congrArg log (integral_congr_ae (hab.mono fun ξ hξ => by
      beta_reduce
      rw [hξ, inv_mul_cancel_left₀ hA.ne']))
  have hd (u : ℝ) : HasDerivAt (fun u => log (J (A * u))) (A * deriv J (A * u) / J (A * u)) u := by
    have h1 := ((hJ.differentiable (A * u)).hasDerivAt.comp u ((hasDerivAt_id u).const_mul A)).log
      (hJ.pos _).ne'
    simpa [mul_comm] using h1
  rw [hJe]
  refine ⟨fun u => (hd u).differentiableAt, fun u => ?_⟩
  rw [(hd u).deriv, abs_div, abs_of_pos (hJ.pos _), div_le_iff₀ (hJ.pos _)]
  calc |A * deriv J (A * u)| = A * |deriv J (A * u)| := by rw [abs_mul, abs_of_pos hA]
    _ ≤ A * (C * J (A * u)) := mul_le_mul_of_nonneg_left (hJ.abs_deriv_le _) hA.le
    _ = A * C * J (A * u) := (mul_assoc _ _ _).symm
