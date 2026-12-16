/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
public import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Hyperbolic
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRatio
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.JensenLog
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# The logarithm of an average of a sub-Gaussian field

Let `G` be a probability measure on a measurable space `S`, let `g : S → Ω → ℝ` be a jointly
measurable field on a probability space such that every `g s` is sub-Gaussian with parameter `v`,
and let `φ` be a positive measurable function with `φ x ≤ A e^{|x|}` and `(φ x)⁻¹ ≤ B e^{|x|}`. The
random variable `log X` with `X = ∫ φ (g s) dG(s)` is the free energy of the field under the
reference measure `G`. All bounds below are uniform in `S`, in `G` and in the joint law of the
field. A probability vector on a finite or countable set is the special case of an atomic measure
`G`.

With `ℓ_a x = log (max (min x e^a) e^{-a})`, the error of replacing `log X` by
`ℓ_a (∫ φ (clamp_a (g s)) dG(s))` is at most `C e^{-a}` in mean. It is the sum of
`𝔼 (|log X| - a)₊ ≤ e^{-a} 𝔼 (X + X⁻¹)`, where `𝔼 X` and `𝔼 X⁻¹` are bounded by Jensen's inequality,
and of `e^a 𝔼 |X - ∫ φ (clamp_a (g s)) dG(s)|`, which is bounded by the exponential moments
`𝔼 e^{3|g s|}` through `|φ x - φ (clamp_a x)| ≤ 2 A e^{-2a} e^{3|x|}`. Since `ℓ_a` is a uniform
limit of polynomials on bounded intervals, `𝔼 log X` is approximated by the expectation of a
polynomial of `∫ φ (clamp_a (g s)) dG(s)`.

## Main results

* `ProbabilityTheory.integrable_log_integral_comp`: `log X` is integrable.
* `ProbabilityTheory.abs_integral_log_integral_sub_clamp_le`: the truncation error
  ([Panchenko, 2013], Eqs. (1.65), (1.68)–(1.72)).
* `ProbabilityTheory.exists_polynomial_integral_log_integral_approx`: the polynomial approximation
  (Eq. (1.66)).
* `ProbabilityTheory.log_two_le_integral_log_integral_two_cosh`,
  `ProbabilityTheory.integral_log_integral_two_cosh_le`,
  `ProbabilityTheory.integral_log_integral_exp_nonneg`,
  `ProbabilityTheory.integral_log_integral_exp_le`: Jensen bounds for `φ = 2 cosh` and `φ = exp`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function
open scoped NNReal

namespace ProbabilityTheory

section Clamp

/-- The truncated logarithm `log (max (min x e^a) e^{-a})` moves `log x` by at most
`e^{-a} (x + x⁻¹)`. -/
theorem abs_log_sub_log_clamp_le {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    |Real.log x - Real.log (max (min x (Real.exp a)) (Real.exp (-a)))| ≤
      Real.exp (-a) * (x + x⁻¹) := by
  have hle : Real.exp (-a) ≤ Real.exp a := Real.exp_le_exp.2 (by linarith)
  have hxi : 0 < x⁻¹ := inv_pos.2 hx
  have key : ∀ u : ℝ, u ≤ Real.exp u := fun u => by linarith [Real.add_one_le_exp u]
  rcases le_total (Real.exp a) x with h1 | h1
  · rw [min_eq_right h1, max_eq_left hle, Real.log_exp, abs_of_nonneg
      (by rw [sub_nonneg]; exact (Real.le_log_iff_exp_le hx).2 h1)]
    have := key (Real.log x - a)
    rw [Real.exp_sub, Real.exp_log hx, div_eq_mul_inv, ← Real.exp_neg] at this
    nlinarith [Real.exp_pos (-a)]
  rcases le_total x (Real.exp (-a)) with h2 | h2
  · rw [min_eq_left (h2.trans hle), max_eq_right h2, Real.log_exp,
      abs_of_nonpos (by rw [sub_nonpos]; linarith [(Real.log_le_iff_le_exp hx).2 h2])]
    have := key (-Real.log x - a)
    rw [Real.exp_sub, Real.exp_neg, Real.exp_log hx, div_eq_mul_inv, ← Real.exp_neg] at this
    nlinarith [Real.exp_pos (-a)]
  · rw [min_eq_left h1, max_eq_left h2, sub_self, abs_zero]
    positivity

/-- The truncated logarithm is `e^a`-Lipschitz on `[0, ∞)` in the argument. -/
theorem abs_log_clamp_sub_le (a x y : ℝ) :
    |Real.log (max (min x (Real.exp a)) (Real.exp (-a))) -
        Real.log (max (min y (Real.exp a)) (Real.exp (-a)))| ≤ Real.exp a * |x - y| := by
  have h := Real.mul_abs_log_sub_log_le (le_max_right (min x (Real.exp a)) (Real.exp (-a)))
    (le_max_right (min y (Real.exp a)) (Real.exp (-a)))
  replace h := mul_le_mul_of_nonneg_left h (Real.exp_pos a).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (abs_max_min_sub_max_min_le _ _ _ _) (Real.exp_pos _).le)

/-- `|log x| ≤ x + x⁻¹` for `x > 0`. -/
theorem abs_log_le_add_inv {x : ℝ} (hx : 0 < x) : |Real.log x| ≤ x + x⁻¹ := by
  have h1 := Real.log_le_sub_one_of_pos hx
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
  rw [Real.log_inv] at h2
  have := inv_pos.2 hx
  rw [abs_le]
  constructor <;> linarith

/-- A function with `φ x ≤ A e^{|x|}` moves by at most `2 A e^{-2a} e^{3|x|}` when its argument
is clamped to `[-a, a]`. -/
theorem abs_sub_comp_clamp_le {φ : ℝ → ℝ} {A : ℝ} (hφ : ∀ x, 0 < φ x)
    (hA : ∀ x, φ x ≤ A * Real.exp |x|) {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    |φ x - φ (max (-a) (min x a))| ≤ 2 * A * Real.exp (-(2 * a)) * Real.exp (3 * |x|) := by
  have hA0 : 0 < A := by simpa using (hφ 0).trans_le (hA 0)
  rcases le_total |x| a with h | h
  · obtain ⟨h1, h2⟩ := abs_le.1 h
    rw [min_eq_left h2, max_eq_right h1, sub_self, abs_zero]
    positivity
  · have hc := abs_max_neg_min_right_le ha x
    have hq := (hA (max (-a) (min x a))).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hc.trans h)) hA0.le)
    have hp := hA x
    have hbound : A * Real.exp |x| ≤ A * (Real.exp (-(2 * a)) * Real.exp (3 * |x|)) := by
      refine mul_le_mul_of_nonneg_left ?_ hA0.le
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    rw [abs_le]
    constructor <;> nlinarith [hφ x, hφ (max (-a) (min x a)), Real.exp_pos (-(2 * a)),
      Real.exp_pos (3 * |x|), mul_pos (Real.exp_pos (-(2 * a))) (Real.exp_pos (3 * |x|))]

/-- The truncated logarithm is bounded by `a`. -/
theorem abs_log_clamp_le {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    |Real.log (max (min x (Real.exp a)) (Real.exp (-a)))| ≤ a := by
  have hle : Real.exp (-a) ≤ Real.exp a := Real.exp_le_exp.2 (by linarith)
  rw [abs_le]
  constructor
  · calc -a = Real.log (Real.exp (-a)) := (Real.log_exp _).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
  · calc _ ≤ Real.log (Real.exp a) := Real.log_le_log
          ((Real.exp_pos _).trans_le (le_max_right _ _))
          (max_le (min_le_right _ _) hle)
      _ = a := Real.log_exp _

/-- A function with `0 < φ x ≤ A e^{|x|}` is bounded by `A e^a` on `[-a, a]`. -/
theorem abs_comp_clamp_le {φ : ℝ → ℝ} {A : ℝ} (hφ : ∀ x, 0 < φ x)
    (hA : ∀ x, φ x ≤ A * Real.exp |x|) {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    |φ (max (-a) (min x a))| ≤ A * Real.exp a := by
  have hA0 : 0 ≤ A := by simpa using (hφ 0).le.trans (hA 0)
  rw [abs_of_pos (hφ _)]
  exact (hA _).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (abs_max_neg_min_right_le ha x)) hA0)

/-- `e^x ≤ 1 * e^{|x|}`, the growth hypothesis on `φ = exp` in this file. -/
theorem exp_le_exp_abs_mul (x : ℝ) : Real.exp x ≤ 1 * Real.exp |x| := by
  rw [one_mul]; exact Real.exp_le_exp.2 (le_abs_self x)

/-- `(e^x)⁻¹ ≤ 1 * e^{|x|}`, the growth hypothesis on `φ⁻¹` for `φ = exp` in this file. -/
theorem inv_exp_le_exp_abs_mul (x : ℝ) : (Real.exp x)⁻¹ ≤ 1 * Real.exp |x| := by
  rw [one_mul, ← Real.exp_neg]; exact Real.exp_le_exp.2 (neg_le_abs x)

end Clamp

section Field

variable {S Ω : Type*} {mS : MeasurableSpace S} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {G : Measure S} [IsProbabilityMeasure G] {g : S → Ω → ℝ} {v : ℝ≥0} {φ : ℝ → ℝ} {A B : ℝ}

/-- The exponential moments of a sub-Gaussian field are bounded uniformly in the averaging measure:
`∫ ∫ e^{t |g s ω|} dG(s) dP(ω) ≤ 2 e^{v t² / 2}`. -/
theorem integrable_exp_abs_prod [SFinite P]
    (hgm : AEMeasurable (uncurry g) (G.prod P))
    (hsub : ∀ s, HasSubgaussianMGF (g s) v P) (t : ℝ) :
    Integrable (fun p : S × Ω => Real.exp (t * |g p.1 p.2|)) (G.prod P) ∧
      ∫ p : S × Ω, Real.exp (t * |g p.1 p.2|) ∂(G.prod P) ≤ 2 * Real.exp (v * t ^ 2 / 2) := by
  have hm : AEStronglyMeasurable (fun p : S × Ω => Real.exp (t * |g p.1 p.2|)) (G.prod P) :=
    ((continuous_abs.measurable.comp_aemeasurable hgm).const_mul t).exp.aestronglyMeasurable
  have hi : Integrable (fun p : S × Ω => Real.exp (t * |g p.1 p.2|)) (G.prod P) := by
    refine (integrable_prod_iff hm).2 ⟨ae_of_all _ fun s =>
      ((hsub s).integral_exp_abs_mul_le t).1, ?_⟩
    refine Integrable.of_bound hm.norm.integral_prod_right' (2 * Real.exp (v * t ^ 2 / 2))
      (ae_of_all _ fun s => ?_)
    simp only [Real.norm_eq_abs, Real.abs_exp]
    rw [abs_of_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)]
    exact ((hsub s).integral_exp_abs_mul_le t).2
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (integrable_const _) fun s =>
    ((hsub s).integral_exp_abs_mul_le t).2).trans_eq (by simp)

/-- A function on `S × Ω` dominated by `K e^{t |g|}` is integrable, and its integral is at most
`2 K e^{v t² / 2}`. -/
theorem integrable_prod_of_le_exp_abs [SFinite P]
    (hgm : AEMeasurable (uncurry g) (G.prod P))
    (hsub : ∀ s, HasSubgaussianMGF (g s) v P) {F : S × Ω → ℝ}
    (hF : AEStronglyMeasurable F (G.prod P)) {K : ℝ} (hK : 0 ≤ K) (t : ℝ)
    (hle : ∀ p, |F p| ≤ K * Real.exp (t * |g p.1 p.2|)) :
    Integrable F (G.prod P) ∧ ∫ ω, ∫ s, F (s, ω) ∂G ∂P ≤ 2 * K * Real.exp (v * t ^ 2 / 2) := by
  obtain ⟨hi, hb⟩ := integrable_exp_abs_prod hgm hsub t
  have hFi : Integrable F (G.prod P) := (hi.const_mul K).mono' hF (ae_of_all _ hle)
  refine ⟨hFi, ?_⟩
  rw [← integral_prod_symm _ hFi]
  calc _ ≤ ∫ p : S × Ω, K * Real.exp (t * |g p.1 p.2|) ∂(G.prod P) :=
        integral_mono hFi (hi.const_mul K) fun p => (le_abs_self _).trans (hle p)
    _ ≤ K * (2 * Real.exp (v * t ^ 2 / 2)) := by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hb hK
    _ = _ := by ring

/-- **The average `X = ∫ φ (g s) dG(s)`, its logarithm, and Jensen's inequality for `X⁻¹`.** Almost
surely `s ↦ φ (g s)` is `G`-integrable, `X` is positive and `X⁻¹ ≤ ∫ (φ (g s))⁻¹ dG(s)`. The
variables `X`, `∫ (φ (g s))⁻¹ dG(s)` and `log X` are integrable. -/
theorem integrable_log_integral_comp [SFinite P] (hgm : AEMeasurable (uncurry g) (G.prod P))
    (hsub : ∀ s, HasSubgaussianMGF (g s) v P) (hφm : Measurable φ) (hφ : ∀ x, 0 < φ x)
    (hA : ∀ x, φ x ≤ A * Real.exp |x|) (hB : ∀ x, (φ x)⁻¹ ≤ B * Real.exp |x|) :
    (∀ᵐ ω ∂P, Integrable (fun s => φ (g s ω)) G ∧ 0 < ∫ s, φ (g s ω) ∂G ∧
        (∫ s, φ (g s ω) ∂G)⁻¹ ≤ ∫ s, (φ (g s ω))⁻¹ ∂G) ∧
      Integrable (fun ω => ∫ s, φ (g s ω) ∂G) P ∧
      Integrable (fun ω => ∫ s, (φ (g s ω))⁻¹ ∂G) P ∧
      Integrable (fun ω => Real.log (∫ s, φ (g s ω) ∂G)) P := by
  have hA0 : 0 ≤ A := by simpa using (hφ 0).le.trans (hA 0)
  have hB0 : 0 ≤ B := by simpa using (inv_pos.2 (hφ 0)).le.trans (hB 0)
  have hm := hφm.comp_aemeasurable hgm
  have hXi := (integrable_prod_of_le_exp_abs hgm hsub hm.aestronglyMeasurable hA0 1
    fun p => by rw [comp_apply, abs_of_pos (hφ _), one_mul]; exact hA _).1
  have hYi := (integrable_prod_of_le_exp_abs hgm hsub hm.inv.aestronglyMeasurable hB0 1
    fun p => by
      rw [Pi.inv_apply, comp_apply, abs_of_pos (inv_pos.2 (hφ _)), one_mul]; exact hB _).1
  have hpt : ∀ᵐ ω ∂P, Integrable (fun s => φ (g s ω)) G ∧ 0 < ∫ s, φ (g s ω) ∂G ∧
      (∫ s, φ (g s ω) ∂G)⁻¹ ≤ ∫ s, (φ (g s ω))⁻¹ ∂G := by
    filter_upwards [hXi.prod_left_ae, hYi.prod_left_ae] with ω h1 h2
    simp only [Pi.inv_apply, comp_apply, uncurry_apply_pair] at h1 h2
    refine ⟨h1, (integral_pos_iff_support_of_nonneg (fun _ => (hφ _).le) h1).2 ?_,
      inv_integral_le_integral_inv (ae_of_all _ fun s => hφ (g s ω)) h2⟩
    rw [Set.eq_univ_of_forall (s := Function.support _) fun s => (hφ (g s ω)).ne']
    simp
  have hX := hXi.integral_prod_right
  have hY := hYi.integral_prod_right
  exact ⟨hpt, hX, hY, (hX.add hY).mono' (Real.measurable_log.comp_aemeasurable
    hX.aemeasurable).aestronglyMeasurable (hpt.mono fun ω hω =>
      (abs_log_le_add_inv hω.2.1).trans (by simpa using hω.2.2))⟩

/-- **Truncation error for the logarithm of an average of a sub-Gaussian field** (the estimates
behind Panchenko Eqs. (1.65), (1.68)–(1.72)). Replacing `log ∫ φ (g s) dG(s)` by the logarithm,
truncated to `[-a, a]`, of `∫ φ (clamp (g s)) dG(s)`, with `clamp` the projection to `[-a, a]`,
changes the expectation by at most `C e^{-a}`. The constant `C` depends only on `A`, `B` and `v`.
The measure `P` need only be finite. -/
theorem abs_integral_log_integral_sub_clamp_le [IsFiniteMeasure P]
    (hgm : AEMeasurable (uncurry g) (G.prod P))
    (hsub : ∀ s, HasSubgaussianMGF (g s) v P) (hφm : Measurable φ) (hφ : ∀ x, 0 < φ x)
    (hA : ∀ x, φ x ≤ A * Real.exp |x|) (hB : ∀ x, (φ x)⁻¹ ≤ B * Real.exp |x|) {a : ℝ}
    (ha : 0 ≤ a) :
    |∫ ω, Real.log (∫ s, φ (g s ω) ∂G) ∂P -
        ∫ ω, Real.log (max (min (∫ s, φ (max (-a) (min (g s ω) a)) ∂G) (Real.exp a))
          (Real.exp (-a))) ∂P| ≤
      ((2 * A + 2 * B) * Real.exp (v / 2) + 4 * A * Real.exp (9 * v / 2)) * Real.exp (-a) := by
  have hA0 : 0 ≤ A := by simpa using (hφ 0).le.trans (hA 0)
  have hB0 : 0 ≤ B := by simpa using (inv_pos.2 (hφ 0)).le.trans (hB 0)
  have hm1 : AEMeasurable (fun p : S × Ω => φ (g p.1 p.2)) (G.prod P) := hφm.comp_aemeasurable hgm
  have hm2 : AEMeasurable (fun p : S × Ω => φ (max (-a) (min (g p.1 p.2) a))) (G.prod P) :=
    hφm.comp_aemeasurable (aemeasurable_const.max (hgm.min aemeasurable_const))
  obtain ⟨hae, hPX, hPY, hlogX⟩ := integrable_log_integral_comp hgm hsub hφm hφ hA hB
  have hXb := (integrable_prod_of_le_exp_abs hgm hsub hm1.aestronglyMeasurable hA0 1
    fun p => by rw [abs_of_pos (hφ _), one_mul]; exact hA _).2
  have hYb := (integrable_prod_of_le_exp_abs hgm hsub hm1.inv.aestronglyMeasurable hB0 1
    fun p => by
      rw [Pi.inv_apply, abs_of_pos (inv_pos.2 (hφ _)), one_mul]; exact hB _).2
  obtain ⟨hDi, hDb⟩ := integrable_prod_of_le_exp_abs hgm hsub (K := 2 * A * Real.exp (-(2 * a)))
    (continuous_abs.measurable.comp_aemeasurable (hm1.sub hm2)).aestronglyMeasurable
    (by positivity) 3 fun p => (abs_abs _).trans_le (abs_sub_comp_clamp_le hφ hA ha _)
  have hXai : Integrable (fun p : S × Ω => φ (max (-a) (min (g p.1 p.2) a))) (G.prod P) :=
    Integrable.of_bound hm2.aestronglyMeasurable _
      (ae_of_all _ fun p => abs_comp_clamp_le hφ hA ha _)
  have hPD := hDi.integral_prod_right
  have hPXa := hXai.integral_prod_right
  -- the pointwise estimate
  have hpt : ∀ᵐ ω ∂P, ‖Real.log (∫ s, φ (g s ω) ∂G) -
        Real.log (max (min (∫ s, φ (max (-a) (min (g s ω) a)) ∂G) (Real.exp a)) (Real.exp (-a)))‖ ≤
      Real.exp (-a) * (∫ s, φ (g s ω) ∂G + ∫ s, (φ (g s ω))⁻¹ ∂G) +
        Real.exp a * ∫ s, |φ (g s ω) - φ (max (-a) (min (g s ω) a))| ∂G := by
    filter_upwards [hae, hXai.prod_left_ae] with ω ⟨h1, hpos, hinv⟩ h3
    have e1 := abs_log_sub_log_clamp_le ha hpos
    have e2 := abs_log_clamp_sub_le a (∫ s, φ (g s ω) ∂G) (∫ s, φ (max (-a) (min (g s ω) a)) ∂G)
    have e3 : |∫ s, φ (g s ω) ∂G - ∫ s, φ (max (-a) (min (g s ω) a)) ∂G| ≤
        ∫ s, |φ (g s ω) - φ (max (-a) (min (g s ω) a))| ∂G := by
      rw [← integral_sub h1 h3]; exact abs_integral_le_integral_abs
    refine (abs_sub_le _ _ _).trans (add_le_add (e1.trans ?_)
      (e2.trans (mul_le_mul_of_nonneg_left e3 (Real.exp_pos _).le)))
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hlogT : Integrable (fun ω => Real.log (max (min (∫ s, φ (max (-a) (min (g s ω) a)) ∂G)
      (Real.exp a)) (Real.exp (-a)))) P :=
    Integrable.of_bound (Real.measurable_log.comp_aemeasurable
      ((hPXa.aemeasurable.min aemeasurable_const).max aemeasurable_const)).aestronglyMeasurable a
      (ae_of_all _ fun ω => abs_log_clamp_le ha _)
  rw [← integral_sub hlogX hlogT, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (((hPX.add hPY).const_mul _).add (hPD.const_mul _))
    hpt).trans ?_
  have hadd := integral_add ((hPX.add hPY).const_mul (Real.exp (-a))) (hPD.const_mul (Real.exp a))
  simp only [Pi.add_apply] at hadd ⊢
  rw [hadd, integral_const_mul, integral_const_mul, integral_add hPX hPY]
  have h1 := mul_le_mul_of_nonneg_left (add_le_add hXb hYb) (Real.exp_pos (-a)).le
  have h2 := mul_le_mul_of_nonneg_left hDb (Real.exp_pos a).le
  have hexp : Real.exp a * Real.exp (-(2 * a)) = Real.exp (-a) := by
    rw [← Real.exp_add]; congr 1; ring
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [← hexp]; ring_nf

/-- **Polynomial approximation of the free energy of a sub-Gaussian field** (Panchenko Eqs.
(1.65)–(1.66)). Given `ε > 0` there are a truncation level `a ≥ 0` and a polynomial `p`, which
depend only on `ε`, `v`, `φ`, `A` and `B`, such that `|𝔼 log ∫ φ (g s) dG(s) - 𝔼 p (∫ φ (clamp_a (g
s)) dG(s))| ≤ ε` for every probability measure `G` and every jointly measurable field `g` of
sub-Gaussian variables with parameter `v`. -/
theorem exists_polynomial_integral_log_integral_approx (v : ℝ≥0) (hφm : Measurable φ)
    (hφ : ∀ x, 0 < φ x) (hA : ∀ x, φ x ≤ A * Real.exp |x|)
    (hB : ∀ x, (φ x)⁻¹ ≤ B * Real.exp |x|) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 ≤ a ∧ ∃ p : Polynomial ℝ,
      ∀ {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] (G : Measure S)
        [IsProbabilityMeasure G] (P : Measure Ω) [IsProbabilityMeasure P] (g : S → Ω → ℝ),
        AEMeasurable (uncurry g) (G.prod P) → (∀ s, HasSubgaussianMGF (g s) v P) →
        |∫ ω, Real.log (∫ s, φ (g s ω) ∂G) ∂P -
          ∫ ω, p.eval (∫ s, φ (max (-a) (min (g s ω) a)) ∂G) ∂P| ≤ ε := by
  have hA0 : 0 ≤ A := by simpa using (hφ 0).le.trans (hA 0)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (2 * A + 2 * B) * Real.exp (v / 2) +
    4 * A * Real.exp (9 * v / 2) := ⟨_, rfl⟩
  have hlim : Tendsto (fun a : ℝ => C * Real.exp (-a)) atTop (nhds (C * 0)) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at hlim
  obtain ⟨a, hCa, ha⟩ := ((hlim.eventually (gt_mem_nhds (half_pos hε))).and
    (eventually_ge_atTop 0)).exists
  have hcont : ContinuousOn (fun x => Real.log (max (min x (Real.exp a)) (Real.exp (-a))))
      (Set.Icc 0 (A * Real.exp a)) :=
    ((continuous_id.min continuous_const).max continuous_const).continuousOn.log fun x _ =>
      (Real.exp_pos _).trans_le (le_max_right _ _) |>.ne'
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 (A * Real.exp a) _ hcont
    (ε / 2) (half_pos hε)
  refine ⟨a, ha, p, fun G _ P _ g hgm hsub => ?_⟩
  have htr := abs_integral_log_integral_sub_clamp_le hgm hsub hφm hφ hA hB ha
  rw [← hC] at htr
  have hψm : Measurable fun x : ℝ => φ (max (-a) (min x a)) :=
    hφm.comp (measurable_const.max (measurable_id.min measurable_const))
  have hψ := abs_comp_clamp_le hφ hA ha
  have hXm : AEMeasurable (fun ω => ∫ s, φ (max (-a) (min (g s ω) a)) ∂G) P :=
    (Integrable.of_bound (hψm.comp_aemeasurable hgm).aestronglyMeasurable _
      (ae_of_all _ fun p => hψ _)).integral_prod_right.aemeasurable
  have hmem : ∀ ω, (∫ s, φ (max (-a) (min (g s ω) a)) ∂G) ∈ Set.Icc 0 (A * Real.exp a) := fun ω =>
    ⟨integral_nonneg fun s => (hφ _).le, (le_abs_self _).trans (by
      simpa using norm_integral_le_of_norm_le_const (μ := G)
        (f := fun s => φ (max (-a) (min (g s ω) a))) (ae_of_all _ fun s => hψ (g s ω)))⟩
  have hℓi : Integrable (fun ω => Real.log (max (min (∫ s, φ (max (-a) (min (g s ω) a)) ∂G)
      (Real.exp a)) (Real.exp (-a)))) P :=
    Integrable.of_bound (Real.measurable_log.comp_aemeasurable
      ((hXm.min aemeasurable_const).max aemeasurable_const)).aestronglyMeasurable a
      (ae_of_all _ fun ω => abs_log_clamp_le ha _)
  have hclose : ∀ ω, ‖Real.log (max (min (∫ s, φ (max (-a) (min (g s ω) a)) ∂G)
      (Real.exp a)) (Real.exp (-a))) - p.eval (∫ s, φ (max (-a) (min (g s ω) a)) ∂G)‖ ≤ ε / 2 :=
    fun ω => by rw [Real.norm_eq_abs, abs_sub_comm]; exact (hp _ (hmem ω)).le
  have hpi : Integrable (fun ω => p.eval (∫ s, φ (max (-a) (min (g s ω) a)) ∂G)) P := by
    have hd := (hℓi.aestronglyMeasurable.sub (p.continuous.measurable.comp_aemeasurable
      hXm).aestronglyMeasurable)
    simpa [Function.comp_def] using hℓi.sub
      (Integrable.of_bound hd (ε / 2) (ae_of_all _ hclose))
  refine (abs_sub_le _ _ _).trans ((add_le_add (htr.trans hCa.le) ?_).trans_eq (add_halves ε))
  rw [← integral_sub hℓi hpi, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ hclose)).trans (by simp)

end Field

section Jensen

variable {S Ω : Type*} {mS : MeasurableSpace S} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {G : Measure S} [IsProbabilityMeasure G] {g : S → Ω → ℝ} {v : ℝ≥0}

/-- **Jensen's inequality for the free energy of a field:** if `𝔼 φ (g s) ≤ K` for every `s`, then
`𝔼 log ∫ φ (g s) dG(s) ≤ log K`. -/
theorem integral_log_integral_comp_le {φ : ℝ → ℝ} {A B K : ℝ}
    (hgm : AEMeasurable (uncurry g) (G.prod P)) (hsub : ∀ s, HasSubgaussianMGF (g s) v P)
    (hφm : Measurable φ) (hφ : ∀ x, 0 < φ x) (hA : ∀ x, φ x ≤ A * Real.exp |x|)
    (hB : ∀ x, (φ x)⁻¹ ≤ B * Real.exp |x|) (hK : ∀ s, ∫ ω, φ (g s ω) ∂P ≤ K) :
    ∫ ω, Real.log (∫ s, φ (g s ω) ∂G) ∂P ≤ Real.log K := by
  have hA0 : 0 ≤ A := by simpa using (hφ 0).le.trans (hA 0)
  obtain ⟨hae, hX, -, hlog⟩ := integrable_log_integral_comp hgm hsub hφm hφ hA hB
  have hi := (integrable_prod_of_le_exp_abs (F := fun p => φ (g p.1 p.2)) hgm hsub
    (hφm.comp_aemeasurable hgm).aestronglyMeasurable hA0 1
    fun p => by rw [abs_of_pos (hφ _), one_mul]; exact hA _).1
  refine integral_log_le_log_of_integral_le (hae.mono fun ω h => h.2.1) hX hlog ?_
  rw [← integral_integral_swap (f := fun s ω => φ (g s ω)) hi]
  simpa using integral_mono hi.integral_prod_left (integrable_const K) hK

/-- **`log 2 ≤ 𝔼 log ∫ 2 cosh (g s) dG(s)`.** -/
theorem log_two_le_integral_log_integral_two_cosh (hgm : AEMeasurable (uncurry g) (G.prod P))
    (hsub : ∀ s, HasSubgaussianMGF (g s) v P) :
    Real.log 2 ≤ ∫ ω, Real.log (∫ s, 2 * Real.cosh (g s ω) ∂G) ∂P := by
  obtain ⟨hae, -, -, hlog⟩ := integrable_log_integral_comp (φ := fun x => 2 * Real.cosh x) hgm hsub
    (by fun_prop) (fun x => by positivity) Real.two_cosh_le_exp_abs_mul
    Real.inv_two_cosh_le_exp_abs_mul
  simpa using integral_mono_ae (integrable_const (Real.log 2)) hlog <| hae.mono fun ω hω =>
    Real.log_le_log two_pos <| by
      simpa using integral_mono (integrable_const (2 : ℝ)) hω.1 fun s =>
        (by linarith [Real.one_le_cosh (g s ω)] : 2 ≤ 2 * Real.cosh (g s ω))

/-- **`𝔼 log ∫ 2 cosh (g s) dG(s) ≤ log 2 + v / 2`** for sub-Gaussian `g s` with parameter `v`. -/
theorem integral_log_integral_two_cosh_le (hgm : AEMeasurable (uncurry g) (G.prod P))
    (hsub : ∀ s, HasSubgaussianMGF (g s) v P) :
    ∫ ω, Real.log (∫ s, 2 * Real.cosh (g s ω) ∂G) ∂P ≤ Real.log 2 + v / 2 := by
  refine (integral_log_integral_comp_le (φ := fun x => 2 * Real.cosh x) hgm hsub (by fun_prop)
    (fun x => by positivity) Real.two_cosh_le_exp_abs_mul Real.inv_two_cosh_le_exp_abs_mul
    fun s => (hsub s).integral_two_cosh_le).trans_eq ?_
  rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]

/-- **`0 ≤ 𝔼 log ∫ exp (g s) dG(s)`** for centered `g s`, since `log ∫ exp (g s) dG(s) ≥ ∫ g s
dG(s)`. -/
theorem integral_log_integral_exp_nonneg (hgm : AEMeasurable (uncurry g) (G.prod P))
    (hsub : ∀ s, HasSubgaussianMGF (g s) v P) (h0 : ∀ s, ∫ ω, g s ω ∂P = 0) :
    0 ≤ ∫ ω, Real.log (∫ s, Real.exp (g s ω) ∂G) ∂P := by
  obtain ⟨hae, -, -, hlog⟩ := integrable_log_integral_comp hgm hsub Real.measurable_exp
    Real.exp_pos exp_le_exp_abs_mul inv_exp_le_exp_abs_mul
  have hi : Integrable (uncurry g) (G.prod P) :=
    (integrable_prod_of_le_exp_abs hgm hsub hgm.aestronglyMeasurable zero_le_one 1 fun p => by
      simpa [uncurry_def] using (le_add_of_nonneg_right zero_le_one).trans
        (Real.add_one_le_exp |g p.1 p.2|)).1
  have h := integral_mono_ae hi.integral_prod_right hlog <| by
    filter_upwards [hi.prod_left_ae, hae] with ω h1 h2
    simpa using integral_log_le_log_integral (fun s => Real.exp_pos (g s ω)) h2.1
      (by simpa using h1)
  simp only [uncurry_apply_pair] at h
  rw [← integral_integral_swap hi] at h
  simpa [h0] using h

/-- **`𝔼 log ∫ exp (g s) dG(s) ≤ v / 2`** for sub-Gaussian `g s` with parameter `v`. -/
theorem integral_log_integral_exp_le (hgm : AEMeasurable (uncurry g) (G.prod P))
    (hsub : ∀ s, HasSubgaussianMGF (g s) v P) :
    ∫ ω, Real.log (∫ s, Real.exp (g s ω) ∂G) ∂P ≤ v / 2 :=
  (integral_log_integral_comp_le hgm hsub Real.measurable_exp Real.exp_pos exp_le_exp_abs_mul
    inv_exp_le_exp_abs_mul fun s => (hsub s).integral_exp_le).trans_eq (Real.log_exp _)

end Jensen

end ProbabilityTheory
