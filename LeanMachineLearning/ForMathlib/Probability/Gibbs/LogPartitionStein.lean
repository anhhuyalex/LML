/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionVariancePath
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianCoord
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Gaussian integration by parts for a Gibbs average times a function of the free energy

Let `Z ω = ∫ exp (E ω a) dμ(a)` be a random partition function, `⟨·⟩` the average for the Gibbs
measure `μ.tilted (E ω)`, and `c` a standard Gaussian coordinate of the disorder. Along the lines
of `c` the energy has the derivative `E'` and an observable `h` has the derivative `h'`. Then
`𝔼[c ⟨h⟩ g(log Z)] = 𝔼[⟨h' + h E'⟩ g(log Z) + ⟨h⟩ ⟨E'⟩ (g' - g)(log Z)]`.

The energy need not be bounded. The function `g` need not be bounded either: only the
integrability of `c g(log Z)`, `g(log Z)` and `g'(log Z)` is used.

## Main declarations

* `ProbabilityTheory.IsStdGaussianCoord.integral_mul_integral_tilted_mul_comp_log`: the identity.
-/

@[expose] public section

open MeasureTheory Function Filter Topology

namespace ProbabilityTheory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- On a line of slope at most `D` the energy grows by at most `D` in unit time. -/
private theorem le_add_of_abs_deriv_le {f f' : ℝ → ℝ} {D : ℝ} (hf : ∀ r, HasDerivAt f (f' r) r)
    (hD : ∀ r, |f' r| ≤ D) {t r : ℝ} (hr : r ∈ Metric.ball t 1) : f r ≤ f t + D := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hf x).hasDerivWithinAt) (fun x _ => hD x) (Set.mem_univ t) (Set.mem_univ r)
  have h1 : D * ‖r - t‖ ≤ D :=
    mul_le_of_le_one_right ((abs_nonneg _).trans (hD t)) (mem_ball_iff_norm.1 hr).le
  linarith only [(le_abs_self _).trans h, h1]

/-- The derivative of `⟨h⟩ g(log Z)` along a line on which the energy has a bounded derivative. -/
private theorem hasDerivAt_integral_tilted_mul_comp_log {μ : Measure α} [NeZero μ]
    {e e' h h' : ℝ → α → ℝ} {t D C C' : ℝ} (he : ∀ r, Measurable (e r))
    (he' : Measurable (e' t)) (hh : ∀ r, Measurable (h r)) (hh' : Measurable (h' t))
    (hexp : Integrable (fun a => Real.exp (e t a)) μ) (hD : ∀ r a, |e' r a| ≤ D)
    (hC : ∀ r a, |h r a| ≤ C) (hC' : ∀ r a, |h' r a| ≤ C')
    (hed : ∀ a r, HasDerivAt (fun q => e q a) (e' r a) r)
    (hhd : ∀ a r, HasDerivAt (fun q => h q a) (h' r a) r)
    {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    HasDerivAt (fun r => (∫ a, h r a ∂μ.tilted (e r)) * g (Real.log (∫ a, Real.exp (e r a) ∂μ)))
      ((∫ a, (h' t a + h t a * e' t a) ∂μ.tilted (e t)) *
          g (Real.log (∫ a, Real.exp (e t a) ∂μ)) +
        (∫ a, h t a ∂μ.tilted (e t)) * (∫ a, e' t a ∂μ.tilted (e t)) *
          (deriv g (Real.log (∫ a, Real.exp (e t a) ∂μ)) -
            g (Real.log (∫ a, Real.exp (e t a) ∂μ)))) t := by
  have hs : Metric.ball t 1 ∈ 𝓝 t := Metric.ball_mem_nhds t one_pos
  have := isProbabilityMeasure_tilted hexp
  have hle (r) (hr : r ∈ Metric.ball t 1) (a : α) :
      Real.exp (e r a) ≤ Real.exp D * Real.exp (e t a) := by
    rw [← Real.exp_add, add_comm]
    exact Real.exp_le_exp.2 (le_add_of_abs_deriv_le (hed a) (fun r => hD r a) hr)
  have hbd {x K : ℝ} (hK : x ≤ K) (hK0 : 0 ≤ K) (r) (hr : r ∈ Metric.ball t 1) (a : α) :
      x * Real.exp (e r a) ≤ K * Real.exp D * Real.exp (e t a) :=
    (mul_le_mul hK (hle r hr a) (Real.exp_pos _).le hK0).trans_eq (mul_assoc _ _ _).symm
  have hlog := hasDerivAt_log_integral_exp_of_envelope (H := fun _ => 1) (C := |D|) hs
    (fun r _ => he r) (fun _ => le_rfl)
    ⟨_, hexp.const_mul (1 * Real.exp D), fun r hr a => hbd le_rfl zero_le_one r hr a⟩
    (abs_nonneg D) (fun r _ a => ((hD r a).trans (le_abs_self D)).trans_eq (mul_one _).symm)
    (fun a r _ => hed a r)
  have hav := hasDerivAt_integral_tilted_moving_of_ae_envelope (μ := μ) hs (e := e) (e' := e')
    (F := h) (F' := h') (fun r _ => (he r).aestronglyMeasurable)
    (fun r _ => (hh r).aestronglyMeasurable)
    (hexp.const_mul (((1 + |C|) * (1 + |D|) + |C'|) * Real.exp D))
    (ae_of_all _ fun a r hr => hbd (le_add_of_le_of_nonneg (mul_le_mul
      (add_le_add_right ((hC r a).trans (le_abs_self C)) 1)
      (add_le_add_right ((hD r a).trans (le_abs_self D)) 1) (by positivity) (by positivity))
      (abs_nonneg _)) (by positivity) r hr a)
    (ae_of_all _ fun a r hr => hbd (le_add_of_nonneg_of_le (by positivity)
      ((hC' r a).trans (le_abs_self C'))) (by positivity) r hr a)
    (ae_of_all _ fun a r _ => hed a r) (ae_of_all _ fun a r _ => hhd a r)
  have hi1 : Integrable (h' t) (μ.tilted (e t)) := integrable_of_measurable_bound hh' (hC' t)
  have hi2 : Integrable (fun a => h t a * e' t a) (μ.tilted (e t)) :=
    integrable_of_measurable_bound ((hh t).mul he') fun a =>
      abs_mul_le_mul_of_abs_le (hC t a) (hD t a)
  refine (hav.mul ((hg _).hasDerivAt.comp t hlog)).congr_deriv ?_
  rw [integral_add hi1 hi2]
  simp only [smul_eq_mul, mul_comm (e' t _), Function.comp_apply]
  ring

/-- **Gaussian integration by parts for a Gibbs average times a function of the free energy.** Let
`c` be a standard Gaussian coordinate of the disorder, along whose lines the energy `E` has the
bounded derivative `E'` and the bounded observable `h` has the bounded derivative `h'`. If
`c g(log Z)`, `g(log Z)` and `g'(log Z)` are integrable, then
`𝔼[c ⟨h⟩ g(log Z)] = 𝔼[⟨h' + h E'⟩ g(log Z) + ⟨h⟩ ⟨E'⟩ (g' - g)(log Z)]`, and both sides are
integrable. -/
theorem IsStdGaussianCoord.integral_mul_integral_tilted_mul_comp_log {μ : Measure α} [NeZero μ]
    {P : Measure Ω} {c : Ω → ℝ} {upd : Ω → ℝ → Ω} (hP : IsStdGaussianCoord P c upd)
    (hupd : ∀ ω, upd ω (c ω) = ω) {E E' h h' : Ω → α → ℝ} (hE : Measurable (uncurry E))
    (hE' : Measurable (uncurry E')) (hh : Measurable (uncurry h)) (hh' : Measurable (uncurry h'))
    (hexp : ∀ ω, Integrable (fun a => Real.exp (E ω a)) μ) {D C C' : ℝ}
    (hD : ∀ ω a, |E' ω a| ≤ D) (hC : ∀ ω a, |h ω a| ≤ C) (hC' : ∀ ω a, |h' ω a| ≤ C')
    (hEd : ∀ ω a r, HasDerivAt (fun q => E (upd ω q) a) (E' (upd ω r) a) r)
    (hhd : ∀ ω a r, HasDerivAt (fun q => h (upd ω q) a) (h' (upd ω r) a) r)
    {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hcg : Integrable (fun ω => c ω * g (Real.log (∫ a, Real.exp (E ω a) ∂μ))) P)
    (hgi : Integrable (fun ω => g (Real.log (∫ a, Real.exp (E ω a) ∂μ))) P)
    (hg' : Integrable (fun ω => deriv g (Real.log (∫ a, Real.exp (E ω a) ∂μ))) P) :
    Integrable (fun ω => c ω * ((∫ a, h ω a ∂μ.tilted (E ω)) *
      g (Real.log (∫ a, Real.exp (E ω a) ∂μ)))) P ∧
    Integrable (fun ω => (∫ a, (h' ω a + h ω a * E' ω a) ∂μ.tilted (E ω)) *
          g (Real.log (∫ a, Real.exp (E ω a) ∂μ)) +
        (∫ a, h ω a ∂μ.tilted (E ω)) * (∫ a, E' ω a ∂μ.tilted (E ω)) *
          (deriv g (Real.log (∫ a, Real.exp (E ω a) ∂μ)) -
            g (Real.log (∫ a, Real.exp (E ω a) ∂μ)))) P ∧
    ∫ ω, c ω * ((∫ a, h ω a ∂μ.tilted (E ω)) * g (Real.log (∫ a, Real.exp (E ω a) ∂μ))) ∂P =
      ∫ ω, ((∫ a, (h' ω a + h ω a * E' ω a) ∂μ.tilted (E ω)) *
          g (Real.log (∫ a, Real.exp (E ω a) ∂μ)) +
        (∫ a, h ω a ∂μ.tilted (E ω)) * (∫ a, E' ω a ∂μ.tilted (E ω)) *
          (deriv g (Real.log (∫ a, Real.exp (E ω a) ∂μ)) -
            g (Real.log (∫ a, Real.exp (E ω a) ∂μ)))) ∂P := by
  have hav {Y : Ω → α → ℝ} (hY : Measurable (uncurry Y)) {K : ℝ} (hK : ∀ ω a, |Y ω a| ≤ K) :
      AEStronglyMeasurable (fun ω => ∫ a, Y ω a ∂μ.tilted (E ω)) P ∧
        ∀ ω, ‖∫ a, Y ω a ∂μ.tilted (E ω)‖ ≤ |K| :=
    ⟨(measurable_integral_tilted_dep hE hY).aestronglyMeasurable, fun ω =>
      abs_integral_tilted_le_of_forall_abs_le (abs_nonneg K) fun a =>
        (hK ω a).trans (le_abs_self K)⟩
  have h1 := hav hh hC
  have h2 := hav hE' hD
  have h3 := hav (Y := fun ω a => h' ω a + h ω a * E' ω a) (hh'.add (hh.mul hE'))
    fun ω a => (abs_add_le _ _).trans
      (add_le_add (hC' ω a) (abs_mul_le_mul_of_abs_le (hC ω a) (hD ω a)))
  have hi1 : Integrable (fun ω => c ω * ((∫ a, h ω a ∂μ.tilted (E ω)) *
      g (Real.log (∫ a, Real.exp (E ω a) ∂μ)))) P :=
    (hcg.bdd_mul h1.1 (ae_of_all _ h1.2)).congr (ae_of_all _ fun ω => by ring)
  have hi2 := (hgi.bdd_mul h3.1 (ae_of_all _ h3.2)).add
    ((hg'.sub hgi).bdd_mul (h1.1.mul h2.1) (ae_of_all _ fun ω => (norm_mul_le _ _).trans
      (mul_le_mul (h1.2 ω) (h2.2 ω) (norm_nonneg _) (abs_nonneg _))))
  refine ⟨hi1, hi2, hP _ _ hi1 hi2 fun ω => ?_⟩
  have h := hasDerivAt_integral_tilted_mul_comp_log (μ := μ) (t := c ω)
    (e := fun r => E (upd ω r)) (e' := fun r => E' (upd ω r)) (h := fun r => h (upd ω r))
    (h' := fun r => h' (upd ω r)) (fun r => hE.of_uncurry_left) hE'.of_uncurry_left
    (fun r => hh.of_uncurry_left) hh'.of_uncurry_left (by simpa only [hupd] using hexp ω)
    (fun r => hD _) (fun r => hC _) (fun r => hC' _) (hEd ω) (hhd ω) hg
  simpa only [hupd] using h

end ProbabilityTheory
