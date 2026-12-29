/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpSubOneBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ChebyshevAssociation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionRemovedTerm
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFConvex
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Second and third order expansions of a bounded exponential tilt

For a probability measure `μ` and a bounded energy `|A| ≤ a`, the log-partition function and the
tilted average of a bounded observable are, up to errors of order `∫ A² dμ`, linear in `A`:

* Jensen, `∫ A ≤ log ∫ e^A`, is `MeasureTheory.integral_le_log_integral_exp` (`CGFConvex.lean`);
* `MeasureTheory.abs_log_integral_exp_sub_integral_le`:
  `|log ∫ e^A dμ - ∫ A dμ| ≤ (e^a / 2) ∫ A² dμ`;
* `MeasureTheory.abs_log_integral_exp_le_exp_mul_integral_abs`: `|log ∫ e^A dμ| ≤ e^a ∫ |A| dμ`
  for an integrable `A ≤ a` with `0 ≤ a`;
* `MeasureTheory.abs_integral_tilted_sub_integral_mul_le_of_integral_eq_zero`: for `∫ g dμ = 0`
  and `|g| ≤ b`, `|⟨g⟩_A - ⟨g A⟩| ≤ (3/2) e^{2a} b ∫ A² dμ`;
* `MeasureTheory.abs_integral_tilted_sub_sub_covariance_le`: for `|f| ≤ B`,
  `|⟨f⟩_A - ⟨f⟩ - (⟨fA⟩ - ⟨f⟩⟨A⟩)| ≤ 3 e^{2a} B ∫ A² dμ`, where `⟨·⟩_A` is the average under
  `μ.tilted A`;
* `MeasureTheory.abs_integral_tilted_sub_sub_covariance_sub_le`: the next order, which adds half
  the third joint cumulant `∫ (f - ⟨f⟩) (A - ⟨A⟩)²`, with error `6 (1 + a) e^{2a} B ∫ |A|³ dμ`.

These are the model-free inputs of the first-moment (rather than second-moment) cavity
estimates: when the first-order term `∫ A` or the covariance vanishes after an average over the
disorder, the remainder is quadratic in `A`. This is how Talagrand's `K/√N` in (5.100) improves to
`K/N` (Exercise 5.5.9).
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {A : α → ℝ}
  {a : ℝ}

/-- A bounded measurable energy is integrable, and so are its exponential and its square. -/
private theorem integrable_of_abs_le (hA : AEMeasurable A μ) (hAb : ∀ᵐ x ∂μ, |A x| ≤ a) :
    Integrable A μ ∧ Integrable (fun x => Real.exp (A x)) μ ∧ Integrable (fun x => A x ^ 2) μ :=
  ⟨Integrable.of_bound hA.aestronglyMeasurable a (by simpa using hAb),
    integrable_exp_of_ae_le hA (hAb.mono fun _ hx => (le_abs_self _).trans hx),
    Integrable.of_bound (hA.pow_const 2).aestronglyMeasurable (a ^ 2) (hAb.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2)⟩

/-- `|∫ e^A dμ - 1| ≤ e^a ∫ |A| dμ` for a probability measure and an energy with `A ≤ a`, where
`0 ≤ a`. -/
theorem abs_integral_exp_sub_one_le (hA : Integrable A μ) (ha : 0 ≤ a) (hAa : ∀ᵐ x ∂μ, A x ≤ a) :
    |(∫ x, Real.exp (A x) ∂μ) - 1| ≤ Real.exp a * ∫ x, |A x| ∂μ := by
  have h : (∫ x, Real.exp (A x) ∂μ) - 1 = ∫ x, (Real.exp (A x) - 1) ∂μ := by
    rw [integral_sub (integrable_exp_of_ae_le hA.aemeasurable hAa) (integrable_const 1)]
    simp
  rw [h]
  exact abs_integral_le_const_mul_integral μ hA.abs (hAa.mono fun x hx => by
    simpa using Real.abs_exp_sub_exp_le hx ha)

/-- **Second-order expansion of the log-partition function.** For a probability measure and an
energy with `|A| ≤ a`, `0 ≤ log ∫ e^A dμ - ∫ A dμ ≤ (e^a / 2) ∫ A² dμ`; here the two-sided form. -/
theorem abs_log_integral_exp_sub_integral_le (hA : AEMeasurable A μ)
    (hAb : ∀ᵐ x ∂μ, |A x| ≤ a) :
    |Real.log (∫ x, Real.exp (A x) ∂μ) - ∫ x, A x ∂μ| ≤
      Real.exp a / 2 * ∫ x, A x ^ 2 ∂μ := by
  obtain ⟨hAi, hEi, hA2⟩ := integrable_of_abs_le hA hAb
  rw [abs_of_nonneg (sub_nonneg.2 (integral_le_log_integral_exp hAi hEi))]
  have hR : ∫ x, (Real.exp (A x) - 1 - A x) ∂μ ≤ ∫ x, Real.exp a / 2 * A x ^ 2 ∂μ := by
    refine integral_mono_ae ((hEi.sub (integrable_const 1)).sub hAi) (hA2.const_mul _) ?_
    filter_upwards [hAb] with x hx
    have h := Real.exp_le_one_add_add_sq_div_two_mul_exp_abs (A x)
    have h' : Real.exp |A x| ≤ Real.exp a := Real.exp_le_exp.2 hx
    nlinarith [sq_nonneg (A x)]
  have hE1 : Integrable (fun x => Real.exp (A x) - 1) μ := hEi.sub (integrable_const 1)
  rw [integral_sub hE1 hAi, integral_sub hEi (integrable_const 1),
    integral_const_mul] at hR
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hR
  have hlog := Real.log_le_sub_one_of_pos (integral_exp_pos hEi)
  linarith

/-- **First-order bound of the log-partition function**: `|log ∫ e^A dμ| ≤ e^a ∫ |A| dμ` for a
probability measure and an integrable energy with `A ≤ a`, where `0 ≤ a`. For `A ≤ 0` the constant
is `1`. The bound from below is Jensen's inequality. -/
theorem abs_log_integral_exp_le_exp_mul_integral_abs (hA : Integrable A μ) (ha : 0 ≤ a)
    (hAa : ∀ᵐ x ∂μ, A x ≤ a) :
    |Real.log (∫ x, Real.exp (A x) ∂μ)| ≤ Real.exp a * ∫ x, |A x| ∂μ := by
  have hE := integrable_exp_of_ae_le hA.aemeasurable hAa
  refine abs_le.2 ⟨?_, ?_⟩
  · refine le_trans ?_ (integral_le_log_integral_exp hA hE)
    exact (neg_le_neg (le_mul_of_one_le_left (integral_nonneg fun _ => abs_nonneg _)
      (Real.one_le_exp ha))).trans (neg_le_of_abs_le abs_integral_le_integral_abs)
  · exact (Real.log_le_sub_one_of_pos (integral_exp_pos hE)).trans
      ((le_abs_self _).trans (abs_integral_exp_sub_one_le hA ha hAa))

/-- The first-order expansion of `∫ g e^A` for a centred observable `g`. -/
private theorem abs_integral_mul_exp_sub_integral_mul_le {g : α → ℝ} {b : ℝ}
    (hg : AEStronglyMeasurable g μ) (hgb : ∀ᵐ x ∂μ, |g x| ≤ b) (hg0 : ∫ x, g x ∂μ = 0)
    (hA : AEMeasurable A μ) (hAb : ∀ᵐ x ∂μ, |A x| ≤ a) :
    |(∫ x, g x * Real.exp (A x) ∂μ) - ∫ x, g x * A x ∂μ| ≤
      Real.exp a / 2 * b * ∫ x, A x ^ 2 ∂μ := by
  obtain ⟨hAi, hEi, hA2⟩ := integrable_of_abs_le hA hAb
  have hb : 0 ≤ b := hgb.exists.elim fun x hx => (abs_nonneg _).trans hx
  have hgi : Integrable g μ := .of_bound hg b hgb
  have hgA : Integrable (fun x => g x * A x) μ := hAi.bdd_mul hg hgb
  have hgE : Integrable (fun x => g x * Real.exp (A x)) μ := hEi.bdd_mul hg hgb
  have h : (∫ x, g x * Real.exp (A x) ∂μ) - ∫ x, g x * A x ∂μ =
      ∫ x, g x * (Real.exp (A x) - 1 - A x) ∂μ := by
    have h1 : Integrable (fun x => g x * Real.exp (A x) - g x) μ := hgE.sub hgi
    simp only [mul_sub, mul_one, integral_sub h1 hgA, integral_sub hgE hgi, hg0, sub_zero]
  rw [h]
  refine abs_integral_le_const_mul_integral μ hA2 ?_
  filter_upwards [hgb, hAb] with x h1 h2
  have h3 := Real.exp_le_one_add_add_sq_div_two_mul_exp_abs (A x)
  have h4 : Real.exp |A x| ≤ Real.exp a := Real.exp_le_exp.2 h2
  have h5 : 0 ≤ Real.exp (A x) - 1 - A x := by linarith [Real.add_one_le_exp (A x)]
  rw [abs_mul, abs_of_nonneg h5]
  calc |g x| * (Real.exp (A x) - 1 - A x) ≤ b * (A x ^ 2 / 2 * Real.exp a) := by
        refine mul_le_mul h1 ?_ h5 hb
        nlinarith [sq_nonneg (A x)]
    _ = _ := by ring

/-- **Second-order expansion of the tilted average of a centred observable.** For a probability
measure `μ`, an energy with `|A| ≤ a` and an observable with `∫ g dμ = 0` and `|g| ≤ b`, the
average of `g` under `μ.tilted A` is `∫ g A dμ`, up to `(3/2) e^{2a} b ∫ A² dμ`. Proof: with
`Z = ∫ e^A` and `R = e^A - 1 - A`, the error is `(∫ g R + (∫ g A) (1 - Z)) / Z`; use
`0 ≤ R ≤ (e^a/2) A²`, `|1 - Z| ≤ e^a ∫ |A|`, `Z ≥ e^{-a}` and `(∫ |A|)² ≤ ∫ A²`. -/
theorem abs_integral_tilted_sub_integral_mul_le_of_integral_eq_zero {g : α → ℝ} {b : ℝ}
    (hg : AEStronglyMeasurable g μ) (hgb : ∀ᵐ x ∂μ, |g x| ≤ b) (hg0 : ∫ x, g x ∂μ = 0)
    (hA : AEMeasurable A μ) (hAb : ∀ᵐ x ∂μ, |A x| ≤ a) :
    |∫ x, g x ∂(μ.tilted A) - ∫ x, g x * A x ∂μ| ≤
      3 / 2 * Real.exp (2 * a) * b * ∫ x, A x ^ 2 ∂μ := by
  obtain ⟨hAi, hEi, hA2⟩ := integrable_of_abs_le hA hAb
  have hb : 0 ≤ b := hgb.exists.elim fun x hx => (abs_nonneg _).trans hx
  set Z := ∫ x, Real.exp (A x) ∂μ with hZ
  set I := ∫ x, |A x| ∂μ with hI
  set T := ∫ x, A x ^ 2 ∂μ with hT
  have hR : |(∫ x, g x * Real.exp (A x) ∂μ) - ∫ x, g x * A x ∂μ| ≤ Real.exp a / 2 * b * T :=
    abs_integral_mul_exp_sub_integral_mul_le hg hgb hg0 hA hAb
  have hC : |∫ x, g x * A x ∂μ| ≤ b * I :=
    abs_integral_le_const_mul_integral μ hAi.abs (hgb.mono fun x hx =>
      (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hx (abs_nonneg _)))
  have h1Z : |Z - 1| ≤ Real.exp a * I :=
    abs_integral_exp_sub_one_le hAi (hAb.exists.elim fun x hx => (abs_nonneg _).trans hx)
      (hAb.mono fun _ hx => le_of_abs_le hx)
  have hZlow : Real.exp (-a) ≤ Z := (integral_exp_mem_Icc_of_ae_abs_le hA hAb).1
  have hZpos : 0 < Z := (Real.exp_pos _).trans_le hZlow
  have hZinv : Z⁻¹ ≤ Real.exp a := by
    rwa [inv_le_comm₀ hZpos (Real.exp_pos _), ← Real.exp_neg]
  have hI2 : I ^ 2 ≤ T := sq_integral_abs_le_integral_sq hA2
  have hexpr : ∫ x, g x ∂(μ.tilted A) - ∫ x, g x * A x ∂μ =
      ((∫ x, g x * Real.exp (A x) ∂μ) - (∫ x, g x * A x ∂μ) -
        (∫ x, g x * A x ∂μ) * (Z - 1)) * Z⁻¹ := by
    rw [integral_tilted_eq_div, ← hZ]
    field_simp
    ring
  rw [hexpr, abs_mul, abs_of_pos (inv_pos.2 hZpos)]
  have hT0 : 0 ≤ T := (sq_nonneg _).trans hI2
  have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  calc _ ≤ (Real.exp a / 2 * b * T + b * I * (Real.exp a * I)) * Real.exp a := by
        refine mul_le_mul ((abs_sub _ _).trans (add_le_add hR ?_)) hZinv (inv_pos.2 hZpos).le
          (by positivity)
        rw [abs_mul]
        exact mul_le_mul hC h1Z (abs_nonneg _) (by positivity)
    _ = (T / 2 + I ^ 2) * (b * (Real.exp a * Real.exp a)) := by ring
    _ ≤ (T / 2 + T) * (b * (Real.exp a * Real.exp a)) := by gcongr
    _ = _ := by rw [← Real.exp_add, ← two_mul]; ring

/-- **Second-order expansion of a tilted average.** For a probability measure `μ`, an energy with
`|A| ≤ a` and an observable with `|f| ≤ B`, the average of `f` under `μ.tilted A` is the average
under `μ` plus the covariance of `f` and `A`, up to `3 e^{2a} B ∫ A² dμ`. This is
`abs_integral_tilted_sub_integral_mul_le_of_integral_eq_zero` for `f - ∫ f dμ`. -/
theorem abs_integral_tilted_sub_sub_covariance_le {f : α → ℝ} {B : ℝ}
    (hf : AEStronglyMeasurable f μ) (hfb : ∀ᵐ x ∂μ, |f x| ≤ B) (hA : AEMeasurable A μ)
    (hAb : ∀ᵐ x ∂μ, |A x| ≤ a) :
    |∫ x, f x ∂(μ.tilted A) - ∫ x, f x ∂μ -
        ((∫ x, f x * A x ∂μ) - (∫ x, f x ∂μ) * ∫ x, A x ∂μ)| ≤
      3 * Real.exp (2 * a) * B * ∫ x, A x ^ 2 ∂μ := by
  obtain ⟨hAi, hEi, -⟩ := integrable_of_abs_le hA hAb
  have hfi : Integrable f μ := .of_bound hf B hfb
  have hm : |∫ x, f x ∂μ| ≤ B := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := f) hfb
  have hfA : Integrable (fun x => f x * A x) μ := hAi.bdd_mul hf hfb
  have hprob : IsProbabilityMeasure (μ.tilted A) := isProbabilityMeasure_tilted hEi
  have hft : Integrable f (μ.tilted A) :=
    .of_bound (hf.mono_ac (tilted_absolutelyContinuous μ A)) B
      ((tilted_absolutelyContinuous μ A).ae_le hfb)
  -- the statement for the centred observable `f - ∫ f dμ`
  have h := abs_integral_tilted_sub_integral_mul_le_of_integral_eq_zero (b := 2 * B)
    (g := fun x => f x - ∫ y, f y ∂μ) (hf.sub aestronglyMeasurable_const)
    (hfb.mono fun x hx => (abs_sub _ _).trans (by linarith))
    (by rw [integral_sub hfi (integrable_const _)]; simp) hA hAb
  have h1 : ∫ x, (f x - ∫ y, f y ∂μ) ∂(μ.tilted A) = ∫ x, f x ∂(μ.tilted A) - ∫ x, f x ∂μ := by
    rw [integral_sub hft (integrable_const _), integral_const, probReal_univ, one_smul]
  have h2 : ∫ x, (f x - ∫ y, f y ∂μ) * A x ∂μ =
      ∫ x, f x * A x ∂μ - (∫ x, f x ∂μ) * ∫ x, A x ∂μ := by
    simp only [sub_mul]
    rw [integral_sub hfA (hAi.const_mul _), integral_const_mul]
  rw [h1, h2] at h
  exact h.trans_eq (by ring)

/-- The moment inequalities of a bounded energy used by the third order expansion. -/
private theorem moment_bounds_of_abs_le (hA : AEMeasurable A μ) (hAb : ∀ᵐ x ∂μ, |A x| ≤ a) :
    (∫ x, |A x| ∂μ) * (∫ x, A x ^ 2 ∂μ) ≤ ∫ x, |A x| ^ 3 ∂μ ∧
      (∫ x, |A x| ∂μ) ^ 3 ≤ ∫ x, |A x| ^ 3 ∂μ ∧
      (∫ x, A x ^ 2 ∂μ) ^ 2 ≤ a * ∫ x, |A x| ^ 3 ∂μ ∧
      (∫ x, |A x| ∂μ) ^ 2 * (∫ x, A x ^ 2 ∂μ) ≤ a * ∫ x, |A x| ^ 3 ∂μ := by
  obtain ⟨hAi, -, hA2⟩ := integrable_of_abs_le hA hAb
  have ha : 0 ≤ a := hAb.exists.elim fun x hx => (abs_nonneg _).trans hx
  have hA3 : Integrable (fun x => |A x| ^ 3) μ :=
    .of_bound (by fun_prop) (a ^ 3) (hAb.mono fun x hx => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 3)
  set m1 := ∫ x, |A x| ∂μ with hm1
  set m2 := ∫ x, A x ^ 2 ∂μ with hm2
  set m3 := ∫ x, |A x| ^ 3 ∂μ with hm3
  have h10 : 0 ≤ m1 := integral_nonneg fun _ => abs_nonneg _
  have h20 : 0 ≤ m2 := integral_nonneg fun _ => sq_nonneg _
  have h12 : m1 * m2 ≤ m3 := by
    -- Chebyshev: `|A|` and `A²` are similarly ordered
    have e (x : α) : |A x| * A x ^ 2 = |A x| ^ 3 := by rw [← sq_abs (A x)]; ring
    refine (integral_mul_integral_le_integral_mul hAi.abs hA2
      (hA3.congr (.of_forall fun x => (e x).symm)) fun x y => ?_).trans_eq
      (integral_congr_ae (.of_forall e))
    rw [← sq_abs (A x), ← sq_abs (A y)]
    have h : 0 ≤ (|A x| - |A y|) ^ 2 * (|A x| + |A y|) :=
      mul_nonneg (sq_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    linear_combination h
  have h2a : m2 ≤ a * m1 := by
    rw [hm1, hm2, ← integral_const_mul]
    refine integral_mono_ae hA2 (hAi.abs.const_mul _) (hAb.mono fun x hx => ?_)
    change A x ^ 2 ≤ a * |A x|
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have h1a : m1 ≤ a := by
    refine (integral_mono_ae hAi.abs (integrable_const a) hAb).trans_eq ?_
    simp
  have h11 : m1 ^ 2 ≤ m2 := sq_integral_abs_le_integral_sq hA2
  refine ⟨h12, ?_, ?_, ?_⟩
  · refine le_trans ?_ h12
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left h11 h10
  · rw [sq]
    refine (mul_le_mul_of_nonneg_right h2a h20).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h12 ha
  · rw [sq, mul_assoc]
    exact mul_le_mul h1a h12 (mul_nonneg h10 h20) ha

/-- The second order expansion of `∫ g e^A` for a centred observable `g`. -/
private theorem abs_integral_mul_exp_sub_sub_le {g : α → ℝ} {b : ℝ}
    (hg : AEStronglyMeasurable g μ) (hgb : ∀ᵐ x ∂μ, |g x| ≤ b) (hg0 : ∫ x, g x ∂μ = 0)
    (hA : AEMeasurable A μ) (hAb : ∀ᵐ x ∂μ, |A x| ≤ a) :
    |(∫ x, g x * Real.exp (A x) ∂μ) - (∫ x, g x * A x ∂μ) - (∫ x, g x * A x ^ 2 ∂μ) / 2| ≤
      Real.exp a * b * ∫ x, |A x| ^ 3 ∂μ := by
  obtain ⟨hAi, hEi, hA2⟩ := integrable_of_abs_le hA hAb
  have hb : 0 ≤ b := hgb.exists.elim fun x hx => (abs_nonneg _).trans hx
  have hgi : Integrable g μ := .of_bound hg b hgb
  have hgA : Integrable (fun x => g x * A x) μ := hAi.bdd_mul hg hgb
  have hgA2 : Integrable (fun x => g x * A x ^ 2) μ := hA2.bdd_mul hg hgb
  have hgE : Integrable (fun x => g x * Real.exp (A x)) μ := hEi.bdd_mul hg hgb
  have h : (∫ x, g x * Real.exp (A x) ∂μ) - (∫ x, g x * A x ∂μ) - (∫ x, g x * A x ^ 2 ∂μ) / 2 =
      ∫ x, g x * (Real.exp (A x) - 1 - A x - A x ^ 2 / 2) ∂μ := by
    have h1 : Integrable (fun x => g x * Real.exp (A x) - g x) μ := hgE.sub hgi
    have h2 : Integrable (fun x => g x * Real.exp (A x) - g x - g x * A x) μ := h1.sub hgA
    have e : (fun x => g x * (Real.exp (A x) - 1 - A x - A x ^ 2 / 2)) = fun x =>
        g x * Real.exp (A x) - g x - g x * A x - g x * A x ^ 2 / 2 := by
      funext x
      ring
    rw [e, integral_sub h2 (hgA2.div_const 2), integral_sub h1 hgA, integral_sub hgE hgi, hg0,
      sub_zero, integral_div]
  rw [h]
  refine abs_integral_le_const_mul_integral μ (.of_bound (by fun_prop) (a ^ 3)
    (hAb.mono fun x hx => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 3)) ?_
  filter_upwards [hgb, hAb] with x h1 h2
  have h3 : |Real.exp (A x) - 1 - A x - A x ^ 2 / 2| ≤ |A x| ^ 3 * Real.exp |A x| := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (A x : ℂ) 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    norm_num [Nat.factorial] at h
    rw [show Real.exp (A x) - 1 - A x - A x ^ 2 / 2 = Real.exp (A x) - (1 + A x + A x ^ 2 / 2) by
      ring]
    exact_mod_cast h
  have h4 : |Real.exp (A x) - 1 - A x - A x ^ 2 / 2| ≤ |A x| ^ 3 * Real.exp a :=
    h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) (by positivity))
  rw [abs_mul]
  exact (mul_le_mul h1 h4 (abs_nonneg _) hb).trans_eq (by ring)

/-- The arithmetic of the remainder of the third order expansion. -/
private theorem cumulant_remainder_le {a b m1 m2 m3 : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h3 : 0 ≤ m3)
    (h12 : m1 * m2 ≤ m3) (h111 : m1 ^ 3 ≤ m3)
    (h22 : m2 ^ 2 ≤ a * m3) (h112 : m1 ^ 2 * m2 ≤ a * m3) :
    Real.exp a * b * m3 + b * m2 / 2 * m1 + b * m1 * m1 ^ 2
        + (b * m1 + b * m2 / 2 + b * m1 * m1) * (Real.exp a / 2 * m2)
      ≤ b * m3 * (Real.exp a * (3 + 3 * a)) := by
  have he : 1 ≤ Real.exp a := Real.one_le_exp ha
  have hA : b * m2 / 2 * m1 ≤ b * m3 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h12 hb]
  have hB : b * m1 * m1 ^ 2 ≤ b * m3 := by
    nlinarith [mul_le_mul_of_nonneg_left h111 hb]
  have hC : (b * m1 + b * m2 / 2 + b * m1 * m1) * m2 ≤ b * m3 * (1 + 3 * a / 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h12 hb, mul_le_mul_of_nonneg_left h22 hb,
      mul_le_mul_of_nonneg_left h112 hb]
  have hC' := mul_le_mul_of_nonneg_left hC (show 0 ≤ Real.exp a / 2 by positivity)
  have hbm : 0 ≤ b * m3 := mul_nonneg hb h3
  have hbm' : b * m3 ≤ b * m3 * Real.exp a := le_mul_of_one_le_right hbm he
  have hbma : 0 ≤ b * m3 * Real.exp a * a := by positivity
  nlinarith

/-- The ratio `N / Z` is its second order expansion, given the moment bounds. -/
private theorem abs_div_sub_cumulant_le {a b m1 m2 m3 N Z gA gAA EA : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h30 : 0 ≤ m3) (h10 : 0 ≤ m1) (h20 : 0 ≤ m2) (h12 : m1 * m2 ≤ m3)
    (h111 : m1 ^ 3 ≤ m3) (h22 : m2 ^ 2 ≤ a * m3) (h112 : m1 ^ 2 * m2 ≤ a * m3)
    (hR : |N - gA - gAA / 2| ≤ Real.exp a * b * m3) (hgAle : |gA| ≤ b * m1)
    (hgAAle : |gAA| ≤ b * m2) (hEAle : |EA| ≤ m1) (hq : |Z - 1 - EA| ≤ Real.exp a / 2 * m2)
    (hZpos : 0 < Z) (hZinv : Z⁻¹ ≤ Real.exp a) :
    |N / Z - (gA + gAA / 2 - gA * EA)| ≤ 3 * (1 + a) * Real.exp (2 * a) * b * m3 := by
  set t := gA + gAA / 2 - gA * EA with ht
  have hexpr : N / Z - t =
      ((N - gA - gAA / 2) - gAA / 2 * EA + gA * EA ^ 2 - t * (Z - 1 - EA)) * Z⁻¹ := by
    rw [ht]
    field_simp
    ring
  have htle : |t| ≤ b * m1 + b * m2 / 2 + b * m1 * m1 := by
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hgAle ?_)) ?_)
    · rw [abs_div, abs_two]
      exact div_le_div_of_nonneg_right hgAAle two_pos.le
    · rw [abs_mul]
      exact mul_le_mul hgAle hEAle (abs_nonneg _) (by positivity)
  have hX : |(N - gA - gAA / 2) - gAA / 2 * EA + gA * EA ^ 2 - t * (Z - 1 - EA)| ≤
      Real.exp a * b * m3 + b * m2 / 2 * m1 + b * m1 * m1 ^ 2
        + (b * m1 + b * m2 / 2 + b * m1 * m1) * (Real.exp a / 2 * m2) := by
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add hR ?_)) ?_)) ?_)
    · rw [abs_mul, abs_div, abs_two]
      exact mul_le_mul (div_le_div_of_nonneg_right hgAAle two_pos.le) hEAle (abs_nonneg _)
        (by positivity)
    · rw [abs_mul, abs_pow]
      exact mul_le_mul hgAle (pow_le_pow_left₀ (abs_nonneg _) hEAle 2) (by positivity)
        (by positivity)
    · rw [abs_mul]
      exact mul_le_mul htle hq (abs_nonneg _) (by positivity)
  rw [hexpr, abs_mul, abs_of_pos (inv_pos.2 hZpos)]
  refine (mul_le_mul (hX.trans (cumulant_remainder_le ha hb h30 h12 h111 h22 h112)) hZinv
    (inv_pos.2 hZpos).le (by have := Real.exp_pos a; positivity)).trans_eq ?_
  rw [two_mul, Real.exp_add]
  ring

/-- **Third order expansion of the tilted average of a centred observable.** -/
private theorem abs_integral_tilted_sub_cumulant_le_of_integral_eq_zero {g : α → ℝ} {b : ℝ}
    (hg : AEStronglyMeasurable g μ) (hgb : ∀ᵐ x ∂μ, |g x| ≤ b) (hg0 : ∫ x, g x ∂μ = 0)
    (hA : AEMeasurable A μ) (hAb : ∀ᵐ x ∂μ, |A x| ≤ a) :
    |∫ x, g x ∂(μ.tilted A) - ((∫ x, g x * A x ∂μ) + (∫ x, g x * A x ^ 2 ∂μ) / 2 -
        (∫ x, g x * A x ∂μ) * ∫ x, A x ∂μ)| ≤
      3 * (1 + a) * Real.exp (2 * a) * b * ∫ x, |A x| ^ 3 ∂μ := by
  obtain ⟨hAi, hEi, hA2⟩ := integrable_of_abs_le hA hAb
  have ha : 0 ≤ a := hAb.exists.elim fun x hx => (abs_nonneg _).trans hx
  have hb : 0 ≤ b := hgb.exists.elim fun x hx => (abs_nonneg _).trans hx
  have hR := abs_integral_mul_exp_sub_sub_le hg hgb hg0 hA hAb
  obtain ⟨h12, h111, h22, h112⟩ := moment_bounds_of_abs_le hA hAb
  set Z := ∫ x, Real.exp (A x) ∂μ with hZ
  set N := ∫ x, g x * Real.exp (A x) ∂μ with hN
  set gA := ∫ x, g x * A x ∂μ with hgA
  set gAA := ∫ x, g x * A x ^ 2 ∂μ with hgAA
  set EA := ∫ x, A x ∂μ with hEA
  set m1 := ∫ x, |A x| ∂μ with hm1
  set m2 := ∫ x, A x ^ 2 ∂μ with hm2
  set m3 := ∫ x, |A x| ^ 3 ∂μ with hm3
  have h10 : 0 ≤ m1 := integral_nonneg fun _ => abs_nonneg _
  have h20 : 0 ≤ m2 := integral_nonneg fun _ => sq_nonneg _
  have h30 : 0 ≤ m3 := integral_nonneg fun _ => by positivity
  have hEAle : |EA| ≤ m1 := abs_integral_le_integral_abs
  have hgAle : |gA| ≤ b * m1 :=
    abs_integral_le_const_mul_integral μ hAi.abs (hgb.mono fun x hx =>
      (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hx (abs_nonneg _)))
  have hgAAle : |gAA| ≤ b * m2 :=
    abs_integral_le_const_mul_integral μ hA2 (hgb.mono fun x hx => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (A x))]
      exact mul_le_mul_of_nonneg_right hx (sq_nonneg _))
  have hq : |Z - 1 - EA| ≤ Real.exp a / 2 * m2 := by
    have h1 : Integrable (fun x => Real.exp (A x) - 1) μ := hEi.sub (integrable_const 1)
    have e : Z - 1 - EA = ∫ x, (Real.exp (A x) - 1 - A x) ∂μ := by
      rw [integral_sub h1 hAi, integral_sub hEi (integrable_const 1)]
      simp [hZ, hEA]
    rw [e]
    refine abs_integral_le_const_mul_integral μ hA2 (hAb.mono fun x hx => ?_)
    refine (Real.abs_exp_sub_one_sub_le_sq_mul_exp_abs (A x)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Real.exp_le_exp.2 hx) two_pos.le) (sq_nonneg _)
  have hZlow : Real.exp (-a) ≤ Z := (integral_exp_mem_Icc_of_ae_abs_le hA hAb).1
  have hZpos : 0 < Z := (Real.exp_pos _).trans_le hZlow
  have hZinv : Z⁻¹ ≤ Real.exp a := by
    rwa [inv_le_comm₀ hZpos (Real.exp_pos _), ← Real.exp_neg]
  rw [integral_tilted_eq_div, ← hN, ← hZ]
  exact abs_div_sub_cumulant_le ha hb h30 h10 h20 h12 h111 h22 h112 hR hgAle hgAAle hEAle hq
    hZpos hZinv

/-- **Third order expansion of a tilted average.** For a probability measure `μ`, an energy with
`|A| ≤ a` and an observable with `|f| ≤ B`, the average of `f` under `μ.tilted A` is the average
under `μ`, plus the covariance of `f` and `A`, plus half their third joint cumulant
`∫ (f - ⟨f⟩) (A - ⟨A⟩)²`, up to `6 (1 + a) e^{2a} B ∫ |A|³ dμ`. -/
theorem abs_integral_tilted_sub_sub_covariance_sub_le {f : α → ℝ} {B : ℝ}
    (hf : AEStronglyMeasurable f μ) (hfb : ∀ᵐ x ∂μ, |f x| ≤ B) (hA : AEMeasurable A μ)
    (hAb : ∀ᵐ x ∂μ, |A x| ≤ a) :
    |∫ x, f x ∂(μ.tilted A) - ∫ x, f x ∂μ -
        (∫ x, (f x - ∫ y, f y ∂μ) * A x ∂μ) -
        (∫ x, (f x - ∫ y, f y ∂μ) * (A x - ∫ y, A y ∂μ) ^ 2 ∂μ) / 2| ≤
      6 * (1 + a) * Real.exp (2 * a) * B * ∫ x, |A x| ^ 3 ∂μ := by
  obtain ⟨hAi, hEi, hA2⟩ := integrable_of_abs_le hA hAb
  have hfi : Integrable f μ := .of_bound hf B hfb
  have hm : |∫ x, f x ∂μ| ≤ B := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := f) hfb
  have hprob : IsProbabilityMeasure (μ.tilted A) := isProbabilityMeasure_tilted hEi
  have hft : Integrable f (μ.tilted A) :=
    .of_bound (hf.mono_ac (tilted_absolutelyContinuous μ A)) B
      ((tilted_absolutelyContinuous μ A).ae_le hfb)
  set g := fun x => f x - ∫ y, f y ∂μ with hg
  have hgm : AEStronglyMeasurable g μ := hf.sub aestronglyMeasurable_const
  have hgb : ∀ᵐ x ∂μ, |g x| ≤ 2 * B := hfb.mono fun x hx => (abs_sub _ _).trans (by linarith)
  have hg0 : ∫ x, g x ∂μ = 0 := by rw [hg, integral_sub hfi (integrable_const _)]; simp
  have h := abs_integral_tilted_sub_cumulant_le_of_integral_eq_zero hgm hgb hg0 hA hAb
  have h1 : ∫ x, g x ∂(μ.tilted A) = ∫ x, f x ∂(μ.tilted A) - ∫ x, f x ∂μ := by
    rw [hg, integral_sub hft (integrable_const _), integral_const, probReal_univ, one_smul]
  have hgi : Integrable g μ := .of_bound hgm _ hgb
  have hgA : Integrable (fun x => g x * A x) μ := hAi.bdd_mul hgm hgb
  have hgA2 : Integrable (fun x => g x * A x ^ 2) μ := hA2.bdd_mul hgm hgb
  have h2 : ∫ x, g x * (A x - ∫ y, A y ∂μ) ^ 2 ∂μ =
      ∫ x, g x * A x ^ 2 ∂μ - 2 * (∫ y, A y ∂μ) * ∫ x, g x * A x ∂μ := by
    set n := ∫ y, A y ∂μ
    have e : (fun x => g x * (A x - n) ^ 2) = fun x =>
        g x * A x ^ 2 - 2 * n * (g x * A x) + n ^ 2 * g x := by
      funext x
      ring
    have h3 : Integrable (fun x => g x * A x ^ 2 - 2 * n * (g x * A x)) μ :=
      hgA2.sub (hgA.const_mul _)
    rw [e, integral_add h3 (hgi.const_mul _), integral_sub hgA2 (hgA.const_mul _),
      integral_const_mul, integral_const_mul, hg0, mul_zero, add_zero]
  rw [h2]
  rw [h1] at h
  refine le_of_eq_of_le (congrArg abs ?_) (h.trans_eq (by ring))
  ring

end MeasureTheory
