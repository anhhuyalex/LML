/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.PiProdMarginal
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianContinuity
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRatio
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.JensenLog
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianGram
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianExp
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Hyperbolic
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Truncating the logarithm of a weighted average of a Gaussian family

For weights `w` with sum one, a finite family of centered sub-Gaussian variables `g`, and a positive
function `φ` of exponential growth, let `X = ∑ᵢ wᵢ φ(gᵢ)`. With
`ℓ_a x = log (max (min x e^a) e^{-a})`, the error of replacing `log X` by
`ℓ_a (∑ᵢ wᵢ φ(clamp_a gᵢ))` is at most `C e^{-a}` in mean, where `C` depends on the sub-Gaussian
parameter but not on the number of terms. Since `ℓ_a` is a uniform limit of polynomials on bounded
intervals, `𝔼 log X` is approximated by the expectation of a polynomial of `∑ᵢ wᵢ ψ(gᵢ)`, uniformly
in `w`.

## Main results

* `ProbabilityTheory.abs_integral_log_sub_integral_log_clamp_le`: the truncation error
  ([Panchenko, 2013], Eqs. (1.65), (1.68)–(1.72)).
* `ProbabilityTheory.exists_polynomial_integral_log_approx`: the polynomial approximation (Eq.
  (1.66)).

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal Matrix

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

/-- The map `x ↦ max (min x c₁) c₂` is `1`-Lipschitz, in any linearly ordered additive group. -/
theorem abs_clamp_sub_clamp_le {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] (c₁ c₂ x y : α) :
    |max (min x c₁) c₂ - max (min y c₁) c₂| ≤ |x - y| := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  simpa using abs_min_sub_min_le_max x c₁ y c₁

/-- The truncated logarithm is `e^a`-Lipschitz on `[0, ∞)` in the argument. -/
theorem abs_log_clamp_sub_le (a x y : ℝ) :
    |Real.log (max (min x (Real.exp a)) (Real.exp (-a))) -
        Real.log (max (min y (Real.exp a)) (Real.exp (-a)))| ≤ Real.exp a * |x - y| := by
  have h := Real.mul_abs_log_sub_log_le (le_max_right (min x (Real.exp a)) (Real.exp (-a)))
    (le_max_right (min y (Real.exp a)) (Real.exp (-a)))
  replace h := mul_le_mul_of_nonneg_left h (Real.exp_pos a).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (abs_clamp_sub_clamp_le _ _ _ _) (Real.exp_pos _).le)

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
  · have hc : |max (-a) (min x a)| ≤ a := by
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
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

end Clamp

section Gibbs

variable {ι : Type*} [Fintype ι] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {w : ι → ℝ} {g : ι → Ω → ℝ} {v : ℝ≥0}

/-- A weighted average of `exp (s |g i|)` over sub-Gaussian `g i` is integrable with expectation at
most `2 exp (v s² / 2)`, whatever the number of terms. -/
theorem integral_sum_mul_exp_abs_le (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hsub : ∀ i, HasSubgaussianMGF (g i) v P) (s : ℝ) :
    Integrable (fun ω => ∑ i, w i * Real.exp (s * |g i ω|)) P ∧
      ∫ ω, ∑ i, w i * Real.exp (s * |g i ω|) ∂P ≤ 2 * Real.exp (v * s ^ 2 / 2) := by
  have hi : ∀ i, Integrable (fun ω => w i * Real.exp (s * |g i ω|)) P := fun i =>
    ((hsub i).integral_exp_abs_mul_le s).1.const_mul _
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  calc ∑ i, ∫ ω, w i * Real.exp (s * |g i ω|) ∂P
      ≤ ∑ i, w i * (2 * Real.exp (v * s ^ 2 / 2)) := Finset.sum_le_sum fun i _ => by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left ((hsub i).integral_exp_abs_mul_le s).2 (hw0 i)
    _ = 2 * Real.exp (v * s ^ 2 / 2) := by rw [← Finset.sum_mul, hw1, one_mul]

/-- **Domination by a Gibbs average of `exp (s |g i|)`.** -/
theorem integrable_integral_le_of_le_sum_exp_abs (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hsub : ∀ i, HasSubgaussianMGF (g i) v P) {F : Ω → ℝ}
    (hF : AEStronglyMeasurable F P) (hF0 : ∀ ω, 0 ≤ F ω) {K : ℝ} (hK : 0 ≤ K) (s : ℝ)
    (hFle : ∀ ω, F ω ≤ K * ∑ i, w i * Real.exp (s * |g i ω|)) :
    Integrable F P ∧ ∫ ω, F ω ∂P ≤ 2 * K * Real.exp (v * s ^ 2 / 2) := by
  obtain ⟨hi, hint⟩ := integral_sum_mul_exp_abs_le hw0 hw1 hsub s
  have hFi : Integrable F P := (hi.const_mul K).mono' hF (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 ω)]; exact hFle ω)
  refine ⟨hFi, ?_⟩
  calc ∫ ω, F ω ∂P ≤ ∫ ω, K * ∑ i, w i * Real.exp (s * |g i ω|) ∂P :=
        integral_mono hFi (hi.const_mul K) hFle
      _ = K * ∫ ω, ∑ i, w i * Real.exp (s * |g i ω|) ∂P := integral_const_mul _ _
      _ ≤ K * (2 * Real.exp (v * s ^ 2 / 2)) := mul_le_mul_of_nonneg_left hint hK
      _ = _ := by ring

/-- **Jensen for the inverse on a finite set:** `(∑_{i ∈ t} uᵢ xᵢ)⁻¹ ≤ ∑_{i ∈ t} uᵢ xᵢ⁻¹` for
weights `u ≥ 0` summing to `1` over `t` and `x > 0`. -/
theorem inv_finset_sum_mul_le {κ : Type*} (t : Finset κ) {u x : κ → ℝ} (hu0 : ∀ i, 0 ≤ u i)
    (hu1 : ∑ i ∈ t, u i = 1) (hx : ∀ i, 0 < x i) :
    (∑ i ∈ t, u i * x i)⁻¹ ≤ ∑ i ∈ t, u i * (x i)⁻¹ := by
  have := (convexOn_zpow (𝕜 := ℝ) (-1)).map_sum_le (t := t) (w := u) (p := x)
    (fun i _ => hu0 i) hu1 (fun i _ => hx i)
  simpa [smul_eq_mul] using this

/-- A probability vector on a finite set has a positive sum against a positive function, in any
ordered field. -/
theorem sum_mul_pos {κ 𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {t : Finset κ} {u x : κ → 𝕜} (hu0 : ∀ i ∈ t, 0 ≤ u i) (hu1 : ∑ i ∈ t, u i = 1)
    (hx : ∀ i ∈ t, 0 < x i) : 0 < ∑ i ∈ t, u i * x i := by
  obtain ⟨i, hit, hi⟩ : ∃ i ∈ t, 0 < u i := by
    by_contra h
    push Not at h
    have : ∑ i ∈ t, u i = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (h i hi) (hu0 i hi)
    exact one_ne_zero (hu1.symm.trans this)
  exact Finset.sum_pos' (fun j hj => mul_nonneg (hu0 j hj) (hx j hj).le)
    ⟨i, hit, mul_pos hi (hx i hit)⟩

end Gibbs

section Truncation

variable {ι : Type*} [Fintype ι] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {w : ι → ℝ} {g : ι → Ω → ℝ} {v : ℝ≥0} {φ : ℝ → ℝ} {A B : ℝ}

/-- **Integrability and size of a Gibbs average of a positive function of sub-Gaussian
variables and of its inverse:** with `X = ∑ wᵢ φ (gᵢ)`, `𝔼 X ≤ 2 A e^{v/2}` and
`𝔼 X⁻¹ ≤ 2 B e^{v/2}`.  Measurability of `gᵢ` is part of the sub-Gaussian hypothesis, and `φ` need
only be measurable. -/
theorem integrable_sum_mul_comp
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hsub : ∀ i, HasSubgaussianMGF (g i) v P) (hφm : Measurable φ) (hφ : ∀ x, 0 < φ x)
    (hA : ∀ x, φ x ≤ A * Real.exp |x|) (hB : ∀ x, (φ x)⁻¹ ≤ B * Real.exp |x|) :
    (Integrable (fun ω => ∑ i, w i * φ (g i ω)) P ∧
        ∫ ω, ∑ i, w i * φ (g i ω) ∂P ≤ 2 * A * Real.exp (v * 1 ^ 2 / 2)) ∧
      (Integrable (fun ω => (∑ i, w i * φ (g i ω))⁻¹) P ∧
        ∫ ω, (∑ i, w i * φ (g i ω))⁻¹ ∂P ≤ 2 * B * Real.exp (v * 1 ^ 2 / 2)) := by
  have hA0 : 0 ≤ A := by simpa using (hφ 0).le.trans (hA 0)
  have hB0 : 0 ≤ B := by simpa using (inv_pos.2 (hφ 0)).le.trans (hB 0)
  have hXpos : ∀ ω, 0 < ∑ i, w i * φ (g i ω) := fun ω =>
    sum_mul_pos (fun i _ => hw0 i) hw1 fun i _ => hφ _
  have hXm : AEMeasurable (fun ω => ∑ i, w i * φ (g i ω)) P :=
    Finset.aemeasurable_fun_sum _ fun i _ =>
      (hφm.comp_aemeasurable (hsub i).aemeasurable).const_mul _
  refine ⟨integrable_integral_le_of_le_sum_exp_abs hw0 hw1 hsub hXm.aestronglyMeasurable
    (fun ω => (hXpos ω).le) hA0 1 fun ω => ?_,
    integrable_integral_le_of_le_sum_exp_abs hw0 hw1 hsub hXm.inv.aestronglyMeasurable
    (fun ω => (inv_pos.2 (hXpos ω)).le) hB0 1 fun ω => ?_⟩
  · calc _ ≤ ∑ i, w i * (A * Real.exp (1 * |g i ω|)) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (by simpa using hA (g i ω)) (hw0 i)
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  · calc _ ≤ ∑ i, w i * (φ (g i ω))⁻¹ := inv_finset_sum_mul_le Finset.univ hw0 hw1 fun i => hφ _
      _ ≤ ∑ i, w i * (B * Real.exp (1 * |g i ω|)) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (by simpa using hB (g i ω)) (hw0 i)
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

/-- The logarithm of a Gibbs average of a sub-Gaussian field is integrable. -/
theorem integrable_log_sum_mul_comp
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hsub : ∀ i, HasSubgaussianMGF (g i) v P) (hφm : Measurable φ) (hφ : ∀ x, 0 < φ x)
    (hA : ∀ x, φ x ≤ A * Real.exp |x|) (hB : ∀ x, (φ x)⁻¹ ≤ B * Real.exp |x|) :
    Integrable (fun ω => Real.log (∑ i, w i * φ (g i ω))) P := by
  obtain ⟨⟨hXi, -⟩, ⟨hXii, -⟩⟩ := integrable_sum_mul_comp hw0 hw1 hsub hφm hφ hA hB
  exact (hXi.add hXii).mono' (Real.measurable_log.comp_aemeasurable
    (hXi.aemeasurable)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using
        abs_log_le_add_inv (sum_mul_pos (fun i _ => hw0 i) hw1 fun i _ => hφ (g i ω)))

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

/-- **Truncation error for a Gibbs average of a sub-Gaussian field** (the estimates behind
Panchenko Eqs. (1.65), (1.68)–(1.72)).  Let `φ > 0` be continuous with `φ x ≤ A e^{|x|}` and
`φ x⁻¹ ≤ B e^{|x|}`, and let `g i` be sub-Gaussian with parameter `v`.  Then replacing
`log ⟨φ (g)⟩` by `log` truncated to `[-a, a]` of `⟨φ (clamp g)⟩`, with `clamp` the projection to
`[-a, a]`, changes the expectation by at most `C e^{-a}`, with `C` independent of the number of
terms.  The measure need only be finite. -/
theorem abs_integral_log_sub_integral_log_clamp_le [IsFiniteMeasure P]
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hsub : ∀ i, HasSubgaussianMGF (g i) v P) (hφm : Measurable φ) (hφ : ∀ x, 0 < φ x)
    (hA : ∀ x, φ x ≤ A * Real.exp |x|) (hB : ∀ x, (φ x)⁻¹ ≤ B * Real.exp |x|) {a : ℝ}
    (ha : 0 ≤ a) :
    |∫ ω, Real.log (∑ i, w i * φ (g i ω)) ∂P -
        ∫ ω, Real.log (max (min (∑ i, w i * φ (max (-a) (min (g i ω) a))) (Real.exp a))
          (Real.exp (-a))) ∂P| ≤
      ((2 * A + 2 * B) * Real.exp (v / 2) + 4 * A * Real.exp (9 * v / 2)) * Real.exp (-a) := by
  have hA0 : 0 ≤ A := by simpa using (hφ 0).le.trans (hA 0)
  have hB0 : 0 ≤ B := by simpa using (inv_pos.2 (hφ 0)).le.trans (hB 0)
  have hm : ∀ i, AEMeasurable (g i) P := fun i => (hsub i).aemeasurable
  set X : Ω → ℝ := fun ω => ∑ i, w i * φ (g i ω) with hX
  set Xa : Ω → ℝ := fun ω => ∑ i, w i * φ (max (-a) (min (g i ω) a)) with hXa
  set D : Ω → ℝ := fun ω => ∑ i, w i * |φ (g i ω) - φ (max (-a) (min (g i ω) a))| with hD
  have hXpos : ∀ ω, 0 < X ω := fun ω => sum_mul_pos (fun i _ => hw0 i) hw1 fun i _ => hφ _
  have hXam : AEMeasurable Xa P :=
    Finset.aemeasurable_fun_sum _ fun i _ =>
      (hφm.comp_aemeasurable ((aemeasurable_const.max ((hm i).min aemeasurable_const)))).const_mul _
  have hDm : AEMeasurable D P := Finset.aemeasurable_fun_sum _ fun i _ =>
    (continuous_abs.measurable.comp_aemeasurable ((hφm.comp_aemeasurable (hm i)).sub
      (hφm.comp_aemeasurable ((aemeasurable_const.max
        ((hm i).min aemeasurable_const)))))).const_mul _
  -- integrability and size of `X`, `X⁻¹` and `D`
  obtain ⟨⟨hXi, hXint⟩, ⟨hXii, hXiint⟩⟩ := integrable_sum_mul_comp hw0 hw1 hsub hφm hφ hA hB
  obtain ⟨hDi, hDint⟩ := integrable_integral_le_of_le_sum_exp_abs hw0 hw1 hsub
    hDm.aestronglyMeasurable
    (fun ω => Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (abs_nonneg _))
    (K := 2 * A * Real.exp (-(2 * a))) (by positivity) 3 fun ω => by
      calc D ω ≤ ∑ i, w i * (2 * A * Real.exp (-(2 * a)) * Real.exp (3 * |g i ω|)) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (abs_sub_comp_clamp_le hφ hA ha _) (hw0 i)
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have hlogX : Integrable (fun ω => Real.log (X ω)) P :=
    integrable_log_sum_mul_comp hw0 hw1 hsub hφm hφ hA hB
  have hlogT :
      Integrable (fun ω => Real.log (max (min (Xa ω) (Real.exp a)) (Real.exp (-a)))) P :=
    Integrable.of_bound (C := a)
      (Real.measurable_log.comp_aemeasurable
        ((hXam.min aemeasurable_const).max aemeasurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact abs_log_clamp_le ha _)
  have hU : Integrable (fun ω => Real.exp (-a) * (X ω + (X ω)⁻¹) + Real.exp a * D ω) P :=
    ((hXi.add hXii).const_mul _).add (hDi.const_mul _)
  have hpt : ∀ ω, ‖Real.log (X ω) -
      Real.log (max (min (Xa ω) (Real.exp a)) (Real.exp (-a)))‖ ≤
        Real.exp (-a) * (X ω + (X ω)⁻¹) + Real.exp a * D ω := fun ω => by
    have h1 := abs_log_sub_log_clamp_le ha (hXpos ω)
    have h2 := abs_log_clamp_sub_le a (X ω) (Xa ω)
    have h3 : |X ω - Xa ω| ≤ D ω := by
      simp only [hX, hXa, hD, ← Finset.sum_sub_distrib, ← mul_sub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (hw0 i)]
    rw [Real.norm_eq_abs]
    calc _ = |(Real.log (X ω) - Real.log (max (min (X ω) (Real.exp a)) (Real.exp (-a)))) +
          (Real.log (max (min (X ω) (Real.exp a)) (Real.exp (-a))) -
            Real.log (max (min (Xa ω) (Real.exp a)) (Real.exp (-a))))| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1
          (h2.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)))
  rw [← integral_sub hlogX hlogT, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hU (Filter.Eventually.of_forall hpt)).trans ?_
  have hXX : Integrable (fun ω => X ω + (X ω)⁻¹) P := hXi.add hXii
  have hI1 : Integrable (fun ω => Real.exp (-a) * (X ω + (X ω)⁻¹)) P := hXX.const_mul _
  have hI2 : Integrable (fun ω => Real.exp a * D ω) P := hDi.const_mul _
  rw [integral_add hI1 hI2, integral_const_mul, integral_const_mul,
    show ∫ ω, (X ω + (X ω)⁻¹) ∂P = (∫ ω, X ω ∂P) + ∫ ω, (X ω)⁻¹ ∂P from integral_add hXi hXii]
  have e1 : (v : ℝ) * 1 ^ 2 / 2 = v / 2 := by ring
  have e3 : (v : ℝ) * 3 ^ 2 / 2 = 9 * v / 2 := by ring
  rw [e1] at hXint hXiint
  rw [e3] at hDint
  have hexp : Real.exp a * Real.exp (-(2 * a)) = Real.exp (-a) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 := mul_le_mul_of_nonneg_left (add_le_add hXint hXiint) (Real.exp_pos (-a)).le
  have h2 := mul_le_mul_of_nonneg_left hDint (Real.exp_pos a).le
  calc _ ≤ Real.exp (-a) * (2 * A * Real.exp (v / 2) + 2 * B * Real.exp (v / 2)) +
        Real.exp a * (2 * (2 * A * Real.exp (-(2 * a))) * Real.exp (9 * v / 2)) := add_le_add h1 h2
    _ = _ := by rw [← hexp]; ring

universe u u'

/-- **Polynomial approximation of the Gibbs free energy of a sub-Gaussian field**
(Panchenko Eqs. (1.65)–(1.66)).  Given `ε > 0` there are a truncation level `a ≥ 0` and a
polynomial `p`, depending only on `ε`, `v`, `φ`, `A`, `B`, such that for every finite family of
sub-Gaussian variables `g i` (parameter `v`) and every probability vector `w`,
`|𝔼 log ∑ wᵢ φ (gᵢ) - 𝔼 p (∑ wᵢ φ (clamp_a gᵢ))| ≤ ε`.  `φ` need only be measurable. -/
theorem exists_polynomial_integral_log_approx (v : ℝ≥0) (hφm : Measurable φ)
    (hφ : ∀ x, 0 < φ x) (hA : ∀ x, φ x ≤ A * Real.exp |x|)
    (hB : ∀ x, (φ x)⁻¹ ≤ B * Real.exp |x|) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 ≤ a ∧ ∃ p : Polynomial ℝ,
      ∀ (ι : Type u) [Fintype ι] (Ω : Type u') [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (w : ι → ℝ) (g : ι → Ω → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        (∀ i, HasSubgaussianMGF (g i) v P) →
        |∫ ω, Real.log (∑ i, w i * φ (g i ω)) ∂P -
          ∫ ω, p.eval (∑ i, w i * φ (max (-a) (min (g i ω) a))) ∂P| ≤ ε := by
  have hA0 : 0 ≤ A := by simpa using (hφ 0).le.trans (hA 0)
  set C : ℝ := (2 * A + 2 * B) * Real.exp (v / 2) + 4 * A * Real.exp (9 * v / 2) with hC
  have hC0 : 0 ≤ C := by
    have hB0 : 0 ≤ B := by simpa using (inv_pos.2 (hφ 0)).le.trans (hB 0)
    positivity
  set a : ℝ := max 0 (Real.log (2 * (C + 1) / ε)) with ha
  have ha0 : 0 ≤ a := le_max_left _ _
  have hCa : C * Real.exp (-a) ≤ ε / 2 := by
    have h1 : Real.exp (-a) ≤ ε / (2 * (C + 1)) := by
      have : Real.exp (-a) ≤ Real.exp (-Real.log (2 * (C + 1) / ε)) :=
        Real.exp_le_exp.2 (neg_le_neg (le_max_right _ _))
      rwa [Real.exp_neg (Real.log _), Real.exp_log (by positivity), inv_div] at this
    calc C * Real.exp (-a) ≤ (C + 1) * (ε / (2 * (C + 1))) :=
          mul_le_mul (by linarith) h1 (Real.exp_pos _).le (by linarith)
      _ = ε / 2 := by field_simp
  have hcont : ContinuousOn (fun x => Real.log (max (min x (Real.exp a)) (Real.exp (-a))))
      (Set.Icc 0 (A * Real.exp a)) :=
    ((continuous_id.min continuous_const).max continuous_const).continuousOn.log fun x _ =>
      (Real.exp_pos _).trans_le (le_max_right _ _) |>.ne'
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 (A * Real.exp a) _ hcont
    (ε / 2) (half_pos hε)
  refine ⟨a, ha0, p, fun ι _ Ω _ P _ w g hw0 hw1 hsub => ?_⟩
  have hm : ∀ i, AEMeasurable (g i) P := fun i => (hsub i).aemeasurable
  set Xa : Ω → ℝ := fun ω => ∑ i, w i * φ (max (-a) (min (g i ω) a)) with hXa
  have hXam : AEMeasurable Xa P :=
    Finset.aemeasurable_fun_sum _ fun i _ =>
      (hφm.comp_aemeasurable ((aemeasurable_const.max ((hm i).min aemeasurable_const)))).const_mul _
  have hmem : ∀ ω, Xa ω ∈ Set.Icc 0 (A * Real.exp a) := fun ω => by
    refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hφ _).le, ?_⟩
    calc Xa ω ≤ ∑ i, w i * (A * Real.exp a) := Finset.sum_le_sum fun i _ => by
          refine mul_le_mul_of_nonneg_left ((hA _).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 ?_) hA0)) (hw0 i)
          rw [abs_le]
          exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
      _ = A * Real.exp a := by rw [← Finset.sum_mul, hw1, one_mul]
  set ℓ : ℝ → ℝ := fun x => Real.log (max (min x (Real.exp a)) (Real.exp (-a))) with hℓ
  have hℓm : AEMeasurable (fun ω => ℓ (Xa ω)) P :=
    Real.measurable_log.comp_aemeasurable ((hXam.min aemeasurable_const).max aemeasurable_const)
  have hℓi : Integrable (fun ω => ℓ (Xa ω)) P :=
    Integrable.of_bound (C := a) hℓm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact abs_log_clamp_le ha0 _)
  have hpi : Integrable (fun ω => p.eval (Xa ω)) P :=
    Integrable.of_bound (C := a + ε / 2)
      (p.continuous.measurable.comp_aemeasurable hXam).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        have h1 := hp _ (hmem ω)
        have h2 := abs_log_clamp_le ha0 (Xa ω)
        rw [Real.norm_eq_abs]
        calc |p.eval (Xa ω)| = |(p.eval (Xa ω) - ℓ (Xa ω)) + ℓ (Xa ω)| := by ring_nf
          _ ≤ |p.eval (Xa ω) - ℓ (Xa ω)| + |ℓ (Xa ω)| := abs_add_le _ _
          _ ≤ a + ε / 2 := by linarith)
  have h2 : |∫ ω, ℓ (Xa ω) ∂P - ∫ ω, p.eval (Xa ω) ∂P| ≤ ε / 2 := by
    rw [← integral_sub hℓi hpi, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ε / 2)
      (Filter.Eventually.of_forall fun ω => ?_)).trans (by simp)
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hp _ (hmem ω)).le
  have h1 := abs_integral_log_sub_integral_log_clamp_le hw0 hw1 hsub hφm hφ hA hB ha0
  exact (abs_sub_le _ (∫ ω, ℓ (Xa ω) ∂P) _).trans (by linarith)

end Truncation

end ProbabilityTheory
