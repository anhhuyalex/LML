/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.DerivativeFluctuation
public import LeanMachineLearning.ForMathlib.Probability.Moments.CGFConvex
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted

/-!
# Derivative fluctuations of a random cumulant-generating function

Talagrand, *Spin Glasses*, Section 4.5, (4.130)–(4.131). For a random family of probability
measures `ν ω` and a bounded observable `X`, the pressure `φ ω λ = w * log ∫ exp (λ X) d(ν ω)` is
convex and differentiable on all of `ℝ`, with derivative the tilted mean of `w X`. Its average over
`ω` is differentiable with derivative the average of these tilted means (dominated
differentiation, using the uniform bound `|X| ≤ C`). So all the hypotheses of Lemma 4.5.2
(`DerivativeFluctuationData`) except the two curvature bounds come for free.

* `ProbabilityTheory.hasDerivAt_mul_cgf`: the derivative of `w * cgf X ν`.
* `ProbabilityTheory.cgf_tilted`: the cgf of a tilted measure as a difference of log partition
  integrals.
* `ProbabilityTheory.integral_tilted_mul_sub_le_of_integral_sq_le`: a tilted variance bound on an
  interval bounds the increments of the tilted mean (the curvature bounds (4.132)–(4.133)).
* `ProbabilityTheory.DerivativeFluctuationData.of_cgf`: the hypotheses of Lemma 4.5.2 for the
  random pressure, given the curvature bounds (4.132)–(4.133) as increments of the tilted means.
-/

@[expose] public section

open Set MeasureTheory

namespace ProbabilityTheory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}

/-- The derivative of `w * cgf X ν` for an a.e. bounded `X` on a finite measure: `w` times the
tilted mean of `X`. -/
theorem hasDerivAt_mul_cgf {ν : Measure α} [IsFiniteMeasure ν] {X : α → ℝ} (hX : AEMeasurable X ν)
    {C : ℝ} (hC : ∀ᵐ a ∂ν, |X a| ≤ C) (w t : ℝ) :
    HasDerivAt (fun s => w * cgf X ν s) (w * ∫ a, X a ∂(ν.tilted fun a => t * X a)) t :=
  (hasDerivAt_log_integral_exp_mul_of_ae_abs_le hX hC t).const_mul w

/-- **The cgf of a tilted measure** is a difference of two log partition integrals:
`cgf X (μ.tilted ψ) t = log ∫ exp (ψ + t X) dμ - log ∫ exp ψ dμ`. In Section 4.5 this writes the
pressure (4.130) relative to `G*` as the difference of two pressures of Lemma 4.5.1. -/
theorem cgf_tilted {μ : Measure α} [NeZero μ] {ψ : α → ℝ}
    (hψ : Integrable (fun a => Real.exp (ψ a)) μ) (X : α → ℝ) (t : ℝ)
    (hψX : Integrable (fun a => Real.exp (ψ a + t * X a)) μ) :
    cgf X (μ.tilted ψ) t =
      Real.log (∫ a, Real.exp (ψ a + t * X a) ∂μ) - Real.log (∫ a, Real.exp (ψ a) ∂μ) := by
  rw [cgf, mgf, integral_exp_tilted ψ fun a => t * X a]
  exact Real.log_div (integral_exp_pos hψX).ne' (integral_exp_pos hψ).ne'

/-- **Curvature bound from a variance bound, (4.132).** The tilted mean of an a.e. bounded `X`
has derivative the tilted variance, so if the tilted variance is at most `V` on `[x, y]` then
the tilted mean increases by at most `V (y - x)` between `x` and `y`. -/
theorem integral_tilted_mul_sub_le_of_integral_sq_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ] {X : α → ℝ} {C : ℝ}
    (hX : AEMeasurable X μ) (hC : ∀ᵐ a ∂μ, |X a| ≤ C) {x y V : ℝ} (hxy : x ≤ y)
    (hV : ∀ t ∈ Icc x y, ∫ a, (X a - ∫ b, X b ∂μ.tilted fun b => t * X b) ^ 2
      ∂μ.tilted (fun a => t * X a) ≤ V) :
    ∫ a, X a ∂μ.tilted (fun a => y * X a) - ∫ a, X a ∂μ.tilted (fun a => x * X a) ≤
      V * (y - x) := by
  set m : ℝ → ℝ := fun s => ∫ a, X a ∂μ.tilted (fun a => s * X a) with hm
  have hd : ∀ s, HasDerivAt m (∫ a, (X a - m s) ^ 2 ∂μ.tilted (fun a => s * X a)) s := by
    intro s
    have h := hasDerivAt_integral_tilted_mul_of_ae_abs_le hX hX hC hC s
    convert h using 1
    have hint : Integrable (fun a => Real.exp (s * X a)) μ :=
      integrable_exp_of_ae_le (hX.const_mul s)
        (hC.mono fun a ha => (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg s)))
    have : IsProbabilityMeasure (μ.tilted fun a => s * X a) := isProbabilityMeasure_tilted hint
    have hCt : ∀ᵐ a ∂μ.tilted (fun a => s * X a), |X a| ≤ C := tilted_absolutelyContinuous _ _ hC
    have hXt : Integrable X (μ.tilted fun a => s * X a) :=
      Integrable.of_bound (hX.mono_ac (tilted_absolutelyContinuous _ _)).aestronglyMeasurable C
        (hCt.mono fun a ha => by simpa using ha)
    have hX2 : Integrable (fun a => X a * X a) (μ.tilted fun a => s * X a) :=
      Integrable.of_bound ((hX.mono_ac (tilted_absolutelyContinuous _ _)).mul
        (hX.mono_ac (tilted_absolutelyContinuous _ _))).aestronglyMeasurable (C * C)
        (hCt.mono fun a ha => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ha ha (abs_nonneg _) ((abs_nonneg _).trans ha))
    have e : ∀ a, (X a - m s) ^ 2 = X a * X a - 2 * m s * X a + m s ^ 2 := fun a => by ring
    simp only [e]
    have h1 : Integrable (fun a => X a * X a - 2 * m s * X a) (μ.tilted fun a => s * X a) :=
      hX2.sub (hXt.const_mul _)
    rw [integral_add h1 (integrable_const _), integral_sub hX2 (hXt.const_mul _),
      integral_const, integral_const_mul]
    simp only [probReal_univ, one_smul, hm]
    ring
  have hmono : MonotoneOn (fun s => V * s - m s) (Icc x y) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
      (fun s _ => (((hasDerivAt_id s).const_mul V).sub (hd s)).continuousAt.continuousWithinAt)
      (fun s _ => (((hasDerivAt_id s).const_mul V).sub (hd s)).hasDerivWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    have := hV s (Ioo_subset_Icc_self hs)
    simp only [mul_one]
    linarith
  have := hmono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
  simp only [hm] at this ⊢
  linarith

/-- **The hypotheses of Lemma 4.5.2 for a random pressure.** Let `ν ω` be probability measures,
`X` a measurable observable with `|X| ≤ C` almost everywhere for every `ν ω`, `w ≥ 0` and
`λ₀ > 0`. The random pressure
`φ ω λ = w * cgf X (ν ω) λ` and its average `φb` satisfy `DerivativeFluctuationData` with
`C₀ = w C`, the mean derivative being the average of the tilted means, provided the tilted means
increase by at most `C₁ (y - x)` on average and on the event `G`. -/
theorem DerivativeFluctuationData.of_cgf [IsProbabilityMeasure P] {ν : Ω → Measure α}
    [∀ ω, IsProbabilityMeasure (ν ω)] {X : α → ℝ} (hX : Measurable X) {C w lam₀ C₁ : ℝ}
    (hw : 0 ≤ w) (hlam : 0 < lam₀) (hC : ∀ ω, ∀ᵐ a ∂(ν ω), |X a| ≤ C)
    (hmeas : ∀ t, AEStronglyMeasurable (fun ω => cgf X (ν ω) t) P)
    (hmeas' : ∀ t, AEStronglyMeasurable (fun ω => ∫ a, X a ∂((ν ω).tilted fun a => t * X a)) P)
    {G : Set Ω} (hG : MeasurableSet G)
    (hmean : ∀ x ∈ Icc 0 lam₀, ∀ y ∈ Icc 0 lam₀, x ≤ y →
      ∫ ω, w * ∫ a, X a ∂((ν ω).tilted fun a => y * X a) ∂P -
        ∫ ω, w * ∫ a, X a ∂((ν ω).tilted fun a => x * X a) ∂P ≤ C₁ * (y - x))
    (hon : ∀ ω ∈ G, ∀ x ∈ Icc 0 lam₀, ∀ y ∈ Icc 0 lam₀, x ≤ y →
      w * ∫ a, X a ∂((ν ω).tilted fun a => y * X a) -
        w * ∫ a, X a ∂((ν ω).tilted fun a => x * X a) ≤ C₁ * (y - x)) :
    DerivativeFluctuationData P (fun ω t => w * cgf X (ν ω) t)
      (fun t => ∫ ω, w * cgf X (ν ω) t ∂P)
      (fun t => ∫ ω, w * ∫ a, X a ∂((ν ω).tilted fun a => t * X a) ∂P) lam₀ (w * C) C₁ G := by
  have hd : ∀ ω t, HasDerivAt (fun s => w * cgf X (ν ω) s)
      (w * ∫ a, X a ∂((ν ω).tilted fun a => t * X a)) t := fun ω t =>
    hasDerivAt_mul_cgf hX.aemeasurable (hC ω) w t
  have hdw : ∀ ω, ∀ x ∈ Icc 0 lam₀, derivWithin (fun s => w * cgf X (ν ω) s) (Icc 0 lam₀) x =
      w * ∫ a, X a ∂((ν ω).tilted fun a => x * X a) := fun ω x hx =>
    (hd ω x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlam x hx)
  have htX : ∀ ω t, ∀ᵐ a ∂(ν ω), |t * X a| ≤ |t| * C := fun ω t => (hC ω).mono fun a ha => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg t)
  have hbd : ∀ ω t, |w * ∫ a, X a ∂((ν ω).tilted fun a => t * X a)| ≤ w * C := fun ω t => by
    rw [abs_mul, abs_of_nonneg hw]
    refine mul_le_mul_of_nonneg_left ?_ hw
    simpa only [Real.norm_eq_abs] using norm_integral_tilted_le_of_ae_norm_le (Y := X) (M := C)
      (integrable_exp_of_ae_le (hX.aemeasurable.const_mul t)
        ((htX ω t).mono fun a ha => (le_abs_self _).trans ha))
      ((hC ω).mono fun a ha => by simpa only [Real.norm_eq_abs] using ha)
  have hint : ∀ t, Integrable (fun ω => w * cgf X (ν ω) t) P := fun t =>
    Integrable.of_bound ((hmeas t).const_mul w) (|w| * (|t| * C)) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_log_integral_exp_le_of_ae_abs_le
        (hX.aemeasurable.const_mul t) (htX ω t)) (abs_nonneg w))
  have hdb : ∀ t, HasDerivAt (fun s => ∫ ω, w * cgf X (ν ω) s ∂P)
      (∫ ω, w * ∫ a, X a ∂((ν ω).tilted fun a => t * X a) ∂P) t := fun t =>
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (bound := fun _ => w * C)
      Filter.univ_mem (Filter.Eventually.of_forall fun s => (hmeas s).const_mul w) (hint t)
      ((hmeas' t).const_mul w)
      (ae_of_all _ fun ω x _ => by simpa only [Real.norm_eq_abs] using hbd ω x)
      (integrable_const _) (ae_of_all _ fun ω x _ => hd ω x)).2
  exact
    { convex := fun ω => by
        have := ((convexOn_cgf (μ := ν ω) hX.aemeasurable).subset
          (by rw [integrableExpSet_eq_univ_of_ae_abs_le hX.aemeasurable (hC ω)]
              exact subset_univ _) (convex_Icc 0 lam₀)).smul hw
        simpa only [smul_eq_mul] using this
      differentiable := fun ω x _ => (hd ω x).differentiableAt.differentiableWithinAt
      measurable_deriv := fun x hx => ((hmeas' x).const_mul w).congr
        (ae_of_all _ fun ω => (hdw ω x hx).symm)
      abs_deriv_le := fun ω x hx => by rw [hdw ω x hx]; exact hbd ω x
      hasDerivWithinAt := fun x _ => (hdb x).hasDerivWithinAt
      deriv_eq_integral := fun x hx => integral_congr_ae (ae_of_all _ fun ω => (hdw ω x hx).symm)
      sub_le_mean := hmean
      measurableSet := hG
      sub_le_on := fun ω hω x hx y hy hxy => by
        rw [hdw ω y hy, hdw ω x hx]; exact hon ω hω x hx y hy hxy }

end ProbabilityTheory
