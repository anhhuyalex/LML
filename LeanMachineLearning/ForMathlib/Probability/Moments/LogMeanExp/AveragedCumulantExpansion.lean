/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.QuenchedPressureDeriv
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.FluctuationDissipation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Basic

/-!
# Second-order expansion of an averaged log-partition function

Let `Y s ω` be a bounded function of a configuration `s`, with the law `G`, and of a disorder `ω`,
with the law `P`. For small `t`, the mean over the disorder of `log ∫ exp (t Y s ω) dG(s)` is

`t 𝔼 ∫ Y dG + t² / 2 (𝔼 ∫ Y² dG - 𝔼 ∫∫ Y s Y s' dG dG) + O(t³)`,

and the mean of the tilted mean of `Y` is the derivative of this expression, up to `O(t²)`. The
quadratic term depends only on the covariances `𝔼 Y s Y s'` for two independent configurations. The
constants depend only on the bound of `Y`.

## Main results

* `ProbabilityTheory.integrable_variance_and_integral_variance_eq`: the averaged variance.
* `ProbabilityTheory.abs_integral_cgf_sub_le`: the expansion of the averaged log-partition function.
* `ProbabilityTheory.abs_integral_integral_tilted_mul_sub_le`: the expansion of the averaged mean.
-/

@[expose] public section

open MeasureTheory Function

namespace ProbabilityTheory

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {G : Measure S} {P : Measure Ω}
  [IsProbabilityMeasure G] [IsProbabilityMeasure P] {Y : S → Ω → ℝ} {B : ℝ}

/-- **The mean over the disorder of the variance** of a bounded function: the mean square minus the
mean of the covariance `𝔼 Y s Y s'` of two independent configurations. -/
theorem integrable_variance_and_integral_variance_eq (hY : Measurable (uncurry Y))
    (hB : ∀ s ω, |Y s ω| ≤ B) :
    Integrable (fun ω => Var[fun s => Y s ω; G]) P ∧ ∫ ω, Var[fun s => Y s ω; G] ∂P =
      (∫ s, ∫ ω, Y s ω ^ 2 ∂P ∂G) - ∫ s, ∫ s', ∫ ω, Y s ω * Y s' ω ∂P ∂G ∂G := by
  have hB2 (s : S) (ω : Ω) : |Y s ω ^ 2| ≤ B ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB s ω) 2
  have hBB (s s' : S) (ω : Ω) : |Y s ω * Y s' ω| ≤ B * B :=
    abs_mul_le_mul_of_abs_le (hB s ω) (hB s' ω)
  have h1 : Integrable (uncurry fun s ω => Y s ω ^ 2) (G.prod P) :=
    .of_bound (hY.pow_const 2).aestronglyMeasurable (B ^ 2) (ae_of_all _ fun p => hB2 p.1 p.2)
  have h2 : Integrable (fun q : (S × S) × Ω => Y q.1.1 q.2 * Y q.1.2 q.2) ((G.prod G).prod P) :=
    .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (B * B)
      (ae_of_all _ fun q => hBB q.1.1 q.1.2 q.2)
  have hvar (ω : Ω) : Var[fun s => Y s ω; G] =
      (∫ s, Y s ω ^ 2 ∂G) - ∫ q : S × S, Y q.1 ω * Y q.2 ω ∂(G.prod G) := by
    have hm : Measurable fun s => Y s ω := by fun_prop
    rw [variance_eq_sub (memLp_of_bounded (ae_of_all _ fun s => abs_le.1 (hB s ω))
      hm.aestronglyMeasurable 2), integral_prod_mul (fun s => Y s ω) fun s => Y s ω,
      sq (∫ s, Y s ω ∂G)]
    rfl
  have h3 : Integrable (fun ω => ∫ s, Y s ω ^ 2 ∂G) P := h1.integral_prod_right
  have h4 : Integrable (fun ω => ∫ q : S × S, Y q.1 ω * Y q.2 ω ∂(G.prod G)) P :=
    h2.integral_prod_right
  simp only [hvar]
  refine ⟨h3.sub h4, ?_⟩
  rw [integral_sub h3 h4, ← integral_integral_swap h1, ← integral_prod_symm _ h2,
    integral_prod _ h2, integral_prod _ h2.integral_prod_left]

/-- If a function of the disorder is close to `a ∫ Y dG + b Var Y`, then its mean is close to the
mean of this expression. -/
private theorem abs_integral_sub_le_of_forall_abs_sub_le (hY : Measurable (uncurry Y))
    (hB : ∀ s ω, |Y s ω| ≤ B) {Φ : Ω → ℝ} (hΦ : Measurable Φ) {a b ε : ℝ}
    (h : ∀ ω, |Φ ω - (a * (∫ s, Y s ω ∂G) + b * Var[fun s => Y s ω; G])| ≤ ε) :
    |∫ ω, Φ ω ∂P - (a * (∫ s, ∫ ω, Y s ω ∂P ∂G) + b *
      ((∫ s, ∫ ω, Y s ω ^ 2 ∂P ∂G) - ∫ s, ∫ s', ∫ ω, Y s ω * Y s' ω ∂P ∂G ∂G))| ≤ ε := by
  obtain ⟨h1, h2⟩ := integrable_variance_and_integral_variance_eq (G := G) (P := P) hY hB
  have h3 : Integrable (uncurry Y) (G.prod P) :=
    .of_bound hY.aestronglyMeasurable B (ae_of_all _ fun p => hB p.1 p.2)
  have h4 : Integrable (fun ω => ∫ s, Y s ω ∂G) P := h3.integral_prod_right
  have h5 : Integrable (fun ω => a * (∫ s, Y s ω ∂G) + b * Var[fun s => Y s ω; G]) P :=
    (h4.const_mul a).add (h1.const_mul b)
  have h6 : Integrable Φ P := by
    have := (Integrable.of_bound (μ := P) (hΦ.aestronglyMeasurable.sub h5.aestronglyMeasurable) ε
      (ae_of_all _ h)).add h5
    simpa using this
  rw [← h2, integral_integral_swap h3, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h4.const_mul a) (h1.const_mul b), ← integral_sub h6 h5]
  simpa using norm_integral_le_of_norm_le_const (μ := P)
    (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (h ω))

/-- **The second-order expansion of an averaged log-partition function** of a function bounded by
`B`: the remainder is at most `B³ |t|³ / 6`. -/
theorem abs_integral_cgf_sub_le (hY : Measurable (uncurry Y)) (hB : ∀ s ω, |Y s ω| ≤ B) (t : ℝ) :
    |∫ ω, cgf (fun s => Y s ω) G t ∂P - (t * (∫ s, ∫ ω, Y s ω ∂P ∂G) + t ^ 2 / 2 *
      ((∫ s, ∫ ω, Y s ω ^ 2 ∂P ∂G) - ∫ s, ∫ s', ∫ ω, Y s ω * Y s' ω ∂P ∂G ∂G))| ≤
        B ^ 3 / 6 * |t| ^ 3 := by
  refine abs_integral_sub_le_of_forall_abs_sub_le hY hB ?_ fun ω =>
    abs_cgf_sub_le (by fun_prop) (ae_of_all _ fun s => hB s ω) t
  exact (hY.const_mul t).exp.stronglyMeasurable.integral_prod_left.measurable.log

/-- **The first-order expansion of an averaged tilted mean** of a function bounded by `B`: the
remainder is at most `B³ t² / 2`. -/
theorem abs_integral_integral_tilted_mul_sub_le (hY : Measurable (uncurry Y))
    (hB : ∀ s ω, |Y s ω| ≤ B) (t : ℝ) :
    |∫ ω, ∫ s, Y s ω ∂G.tilted (fun s => t * Y s ω) ∂P - ((∫ s, ∫ ω, Y s ω ∂P ∂G) + t *
      ((∫ s, ∫ ω, Y s ω ^ 2 ∂P ∂G) - ∫ s, ∫ s', ∫ ω, Y s ω * Y s' ω ∂P ∂G ∂G))| ≤
        B ^ 3 / 2 * t ^ 2 := by
  have h := abs_integral_sub_le_of_forall_abs_sub_le (G := G) (P := P) hY hB (a := 1) (b := t)
    (measurable_integral_tilted_dep (μ := G) (e := fun ω s => t * Y s ω) (Y := fun ω s => Y s ω)
      (by fun_prop) (by fun_prop)) fun ω => by
        simpa only [one_mul] using
          abs_integral_tilted_mul_sub_le (by fun_prop) (ae_of_all _ fun s => hB s ω) t
  simpa only [one_mul] using h

end ProbabilityTheory
