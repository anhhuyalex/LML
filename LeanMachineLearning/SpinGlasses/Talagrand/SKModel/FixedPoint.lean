/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhRootEstimates
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ContDiffParametric
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqSub
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianAffineDerivative
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianTanhAverage
import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKDecoupled
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiNeg
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.JensenLog
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingTaylor
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The replica-symmetric fixed-point equation of the SK model

For `β, h ∈ ℝ`, the replica-symmetric overlap `q` solves (Talagrand, Eq. (1.74))
$$q = \mathbb{E}\tanh^2(\beta z\sqrt{q} + h), \qquad z \sim \mathcal{N}(0, 1).$$
This module shows that the map `ψ(x) = 𝔼 tanh²(β z √x + h)` is continuous and takes values in
`[0, 1]`, so that the equation has a solution `q ∈ [0, 1]` (intermediate value theorem).

It also establishes the stability of the fixed point under perturbation of inverse temperature
(Talagrand, Lemma 1.7.5): when changing $\beta$ to $\beta_- = \beta \sqrt{1 - 1/N}$, the fixed point
satisfies $|q - q_-| \le 1/N$ for all $2\beta^2 \le 1$.

## Main declarations

* `SpinGlasses.continuous_fixedPointMap`: continuity of `ψ`.
* `SpinGlasses.exists_fixedPoint`: the existence of a fixed point `q ∈ [0, 1]`.
* `SpinGlasses.hasDerivAt_fixedPointMap_param`: the derivative of `H(w) = 𝔼 tanh²(w z + h)`
  by Stein's lemma.
* `SpinGlasses.abs_fixedPointMap_sub_le`: Lipschitz bound $|H(w_1) - H(w_2)| \le |w_1^2 - w_2^2|$.
* `SpinGlasses.sk_fixed_point_shift_le`: Lemma 1.7.5, $|q - q_-| \le 1/N$.
* `SpinGlasses.qhat_le_of_fixedPoint`, `SpinGlasses.one_sub_two_mul_add_qhat_eq`,
  `SpinGlasses.tanh_fourth_sub_two_mul_add_one_mem_Icc_of_fixedPoint`: the fourth moment
  `q̂ = 𝔼 tanh⁴` at a fixed point, `q̂ ≤ q` and `1 - 2q + q̂ = 𝔼 ch⁻⁴ ∈ [0, 1]`.
* `SpinGlasses.one_sub_integral_tanh_sq_le`: the overlap is close to `1` for a large field.
* `SpinGlasses.contDiff_one_integral_tanh_sq`: `(w, h) ↦ 𝔼 tanh² (w Z + h)` is `C¹`.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 1.3, Eq. (1.74).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace SpinGlasses

/-- `ψ(x) = 𝔼 tanh²(β z √x + h)` is continuous in `x`. -/
theorem continuous_fixedPointMap (β h : ℝ) :
    Continuous fun x : ℝ =>
      ∫ z : ℝ, Real.tanh (β * Real.sqrt x * z + h) ^ 2 ∂(gaussianReal 0 1) := by
  refine continuous_of_dominated (bound := fun _ => 1) (fun x => ?_) (fun x => ?_)
    (integrable_const _) (ae_of_all _ fun z => ?_)
  · exact ((Real.continuous_tanh.comp (by fun_prop : Continuous fun z : ℝ =>
      β * Real.sqrt x * z + h)).pow 2).aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (Real.tanh_sq_lt_one _).le
  · exact (Real.continuous_tanh.comp (by fun_prop : Continuous fun x : ℝ =>
      β * Real.sqrt x * z + h)).pow 2

/-- `0 ≤ ψ(x) ≤ 1`. -/
theorem fixedPointMap_mem_Icc (β h x : ℝ) :
    ∫ z : ℝ, Real.tanh (β * Real.sqrt x * z + h) ^ 2 ∂(gaussianReal 0 1) ∈ Icc (0 : ℝ) 1 :=
  integral_tanh_sq_mem_Icc _

/-- A fixed point `q = ψ(q)` lies in `[0, 1]`. -/
theorem fixedPoint_mem_Icc {β h q : ℝ}
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q) :
    q ∈ Icc (0 : ℝ) 1 :=
  hfix ▸ fixedPointMap_mem_Icc β h q

/-- A fixed point `q = ψ(q)` satisfies `|q| ≤ 1`. -/
theorem abs_fixedPoint_le_one {β h q : ℝ}
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q) :
    |q| ≤ 1 :=
  abs_le.2 ⟨by linarith [(fixedPoint_mem_Icc hfix).1], (fixedPoint_mem_Icc hfix).2⟩

/-- **Existence of the replica-symmetric overlap (Eq. 1.74):** there is `q ∈ [0, 1]` with
`q = 𝔼 tanh²(β z √q + h)`. -/
theorem exists_fixedPoint (β h : ℝ) :
    ∃ q ∈ Icc (0 : ℝ) 1,
      q = ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) := by
  set ψ : ℝ → ℝ := fun x => ∫ z : ℝ, Real.tanh (β * Real.sqrt x * z + h) ^ 2 ∂(gaussianReal 0 1)
  have hcont : ContinuousOn (fun x => ψ x - x) (Icc 0 1) :=
    ((continuous_fixedPointMap β h).sub continuous_id).continuousOn
  have h0 : 0 ≤ ψ 0 - 0 := by rw [sub_zero]; exact (fixedPointMap_mem_Icc β h 0).1
  have h1 : ψ 1 - 1 ≤ 0 := by linarith [(fixedPointMap_mem_Icc β h 1).2]
  obtain ⟨q, hq, hq0⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hcont ⟨h1, h0⟩
  exact ⟨q, hq, by simp only [ψ] at hq0; linarith⟩

section Stability

open Filter

/-- `z ↦ tanh²(w * z + h)` is integrable against the standard Gaussian. -/
theorem integrable_tanh_sq_affine (w h : ℝ) :
    Integrable (fun z : ℝ => Real.tanh (w * z + h) ^ 2) (gaussianReal 0 1) :=
  MeasureTheory.integrable_tanh_sq (fun z => w * z + h) (by fun_prop)

/-- Permutation symmetry of powers of `tanh (β z √q + h)` vs `tanh (β √q z + h)`. -/
@[simp] theorem integral_tanh_pow_mul_z_sqrt_eq (β q h : ℝ) (k : ℕ) :
    (∫ z : ℝ, Real.tanh (β * z * Real.sqrt q + h) ^ k ∂(gaussianReal 0 1)) =
      ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ k ∂(gaussianReal 0 1) := by
  congr 1; ext z; congr 2; ring

/-- **Stein's lemma for the derivative of `tanh²`:**
`𝔼 [2 tanh(wz+h)(1 - tanh²(wz+h)) z] = w 𝔼 [2 (1 - tanh²)(1 - 3 tanh²)]`. -/
theorem integral_tanh_sq_deriv_mul_id_eq (h w : ℝ) :
    ∫ z : ℝ, 2 * Real.tanh (w * z + h) * (1 - Real.tanh (w * z + h) ^ 2) * z
        ∂(gaussianReal 0 1) =
      w * ∫ z : ℝ, 2 * (1 - Real.tanh (w * z + h) ^ 2) * (1 - 3 * Real.tanh (w * z + h) ^ 2)
        ∂(gaussianReal 0 1) :=
  integral_deriv_comp_affine_mul_id_gaussianReal_of_bounded (f' := fun y => 2 * Real.tanh y *
    (1 - Real.tanh y ^ 2)) Real.hasDerivAt_tanh_sq_deriv Real.abs_tanh_sq_second_deriv_le h w

/-- **Parameter derivative of the fixed-point map via Stein's lemma:**
$$\frac{d}{dw} \mathbb{E}\tanh^2(w z + h) = w \mathbb{E}[f''(w z + h)],$$
where $f(x) = \tanh^2 x$ and $f''(x) = 2 (1 - \tanh^2 x)(1 - 3 \tanh^2 x)$. -/
theorem hasDerivAt_fixedPointMap_param (h : ℝ) (w : ℝ) :
    HasDerivAt (fun v => ∫ z : ℝ, Real.tanh (v * z + h) ^ 2 ∂(gaussianReal 0 1))
      (w * ∫ z : ℝ, 2 * (1 - Real.tanh (w * z + h) ^ 2) * (1 - 3 * Real.tanh (w * z + h) ^ 2)
        ∂(gaussianReal 0 1)) w :=
  hasDerivAt_integral_comp_affine_gaussianReal_of_bounded (f := fun y => Real.tanh y ^ 2)
    Real.hasDerivAt_tanh_sq Real.hasDerivAt_tanh_sq_deriv Real.abs_tanh_sq_second_deriv_le h w

/-- **Lipschitz bound on the fixed-point map:** `H(w) = 𝔼 tanh²(w z + h)` satisfies
`|H(w₁) - H(w₂)| ≤ |w₁² - w₂²|`, because `|(tanh²)''| ≤ 2`. -/
theorem abs_fixedPointMap_sub_le (h w₁ w₂ : ℝ) :
    |(∫ z : ℝ, Real.tanh (w₁ * z + h) ^ 2 ∂(gaussianReal 0 1)) -
      (∫ z : ℝ, Real.tanh (w₂ * z + h) ^ 2 ∂(gaussianReal 0 1))| ≤ |w₁ ^ 2 - w₂ ^ 2| := by
  have habs (w : ℝ) : ∫ z, Real.tanh (h + √(w ^ 2) * z) ^ 2 ∂gaussianReal 0 1 =
      ∫ z, Real.tanh (w * z + h) ^ 2 ∂gaussianReal 0 1 := by
    rw [Real.sqrt_sq_eq_abs]
    rcases abs_choice w with hw | hw
    · simp only [hw, add_comm h]
    · rw [← integral_neg_eq_self _ (gaussianReal 0 1)]
      simp only [hw, neg_mul_neg, add_comm h]
  have h1 := abs_integral_comp_sqrt_mul_gaussianReal_sub_le (F := fun y => Real.tanh y ^ 2)
    Real.hasDerivAt_tanh_sq Real.hasDerivAt_tanh_sq_deriv Real.abs_tanh_sq_second_deriv_le
    (sq_nonneg w₂) (sq_nonneg w₁) h
  simpa only [habs, div_self (two_ne_zero' ℝ), one_mul] using h1

/-- **Stability of the fixed point in the inverse temperature:** if `q` and `q'` are fixed points at
`β` and `β'` with the same field, then `(1 - β²) |q - q'| ≤ |β² - β'²|`. -/
theorem one_sub_sq_mul_abs_fixedPoint_sub_le {β β' h q q' : ℝ}
    (hq : ∫ z : ℝ, Real.tanh (β * √q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hq' : ∫ z : ℝ, Real.tanh (β' * √q' * z + h) ^ 2 ∂(gaussianReal 0 1) = q') :
    (1 - β ^ 2) * |q - q'| ≤ |β ^ 2 - β' ^ 2| := by
  have h0 := fixedPoint_mem_Icc hq
  have h0' := fixedPoint_mem_Icc hq'
  have h1 := abs_fixedPointMap_sub_le h (β * √q) (β' * √q')
  have hd : (β * √q) ^ 2 - (β' * √q') ^ 2 = β ^ 2 * (q - q') + (β ^ 2 - β' ^ 2) * q' := by
    rw [mul_pow, mul_pow, Real.sq_sqrt h0.1, Real.sq_sqrt h0'.1]
    ring
  rw [hq, hq', hd] at h1
  have h2 := h1.trans (abs_add_le _ _)
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg β), abs_of_nonneg h0'.1] at h2
  linarith only [h2, mul_le_of_le_one_right (abs_nonneg (β ^ 2 - β' ^ 2)) h0'.2]

/-- **Fixed-point shift under a small change of the parameter (Talagrand, Lemma 1.7.5):** for
`2 β² ≤ 1`, changing `β` to `β₋ = β √(1 - 1/N)` moves the fixed point `q = 𝔼 tanh²(β z √q + h)` by
at most `1/N`. The book assumes `β < 1/2`. -/
theorem sk_fixed_point_shift_le {N : ℕ} (hN : 0 < N) {β h q q_minus : ℝ} (hβ : 2 * β ^ 2 ≤ 1)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hfix_minus : ∫ z : ℝ, Real.tanh (β * Real.sqrt (1 - (N : ℝ)⁻¹) * Real.sqrt q_minus * z + h) ^ 2
      ∂(gaussianReal 0 1) = q_minus) :
    |q - q_minus| ≤ 1 / (N : ℝ) := by
  have hN1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
  have h1 := one_sub_sq_mul_abs_fixedPoint_sub_le hfix hfix_minus
  have hd : β ^ 2 - (β * √(1 - (N : ℝ)⁻¹)) ^ 2 = β ^ 2 * (N : ℝ)⁻¹ := by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.2 hN1)]
    ring
  rw [hd, abs_of_nonneg (by positivity : 0 ≤ β ^ 2 * (N : ℝ)⁻¹)] at h1
  rw [one_div]
  have h2 : (1 - β ^ 2) * |q - q_minus| ≤ (1 - β ^ 2) * (N : ℝ)⁻¹ :=
    h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hβ]) (by positivity))
  exact le_of_mul_le_mul_left h2 (by linarith only [hβ])

end Stability

/-! ### The fourth moment `q̂ = 𝔼 tanh⁴ Y` at a fixed point -/

/-- For the fixed point `q` and `q̂ = 𝔼 tanh⁴ Y`, one has `q̂ ≤ q`. -/
theorem qhat_le_of_fixedPoint (β q h qhat : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hqhat : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat) :
    qhat ≤ q := by
  calc qhat = ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) := hqhat.symm
    _ ≤ ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) :=
        integral_tanh_pow_four_le_sq (μ := gaussianReal 0 1)
          (fun z : ℝ => β * Real.sqrt q * z + h) (by fun_prop)
    _ = q := hfix

/-- At a fixed point, `0 ≤ q - q̂ ≤ 1` for `q̂ = 𝔼 tanh⁴ (β z √q + h)`. -/
theorem sub_integral_tanh_fourth_mem_Icc_of_fixedPoint {β q h : ℝ}
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q) :
    q - ∫ z : ℝ, Real.tanh (β * z * Real.sqrt q + h) ^ 4 ∂(gaussianReal 0 1) ∈ Set.Icc 0 1 := by
  have h1 := fixedPoint_mem_Icc hfix
  have h2 := qhat_le_of_fixedPoint β q h _ hfix rfl
  have h3 : 0 ≤ ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) :=
    integral_nonneg fun t => by positivity
  rw [integral_tanh_pow_mul_z_sqrt_eq]
  exact ⟨by linarith, by linarith [h1.2]⟩

/-- The absolute value form of `sub_integral_tanh_fourth_mem_Icc_of_fixedPoint`. -/
theorem abs_sub_integral_tanh_fourth_le_one_of_fixedPoint {β q h : ℝ}
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q) :
    |q - ∫ z : ℝ, Real.tanh (β * z * Real.sqrt q + h) ^ 4 ∂(gaussianReal 0 1)| ≤ 1 := by
  have h1 := sub_integral_tanh_fourth_mem_Icc_of_fixedPoint hfix
  rw [abs_of_nonneg h1.1]
  exact h1.2

/-- At a fixed point, `|1 - 4 q + 3 q̂| ≤ 3`. -/
theorem abs_one_sub_four_mul_add_three_mul_le {β q h : ℝ}
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q) :
    |1 - 4 * q + 3 * ∫ z : ℝ, Real.tanh (β * z * Real.sqrt q + h) ^ 4 ∂(gaussianReal 0 1)| ≤ 3 := by
  have h1 := fixedPoint_mem_Icc hfix
  have h2 := qhat_le_of_fixedPoint β q h _ hfix rfl
  have h3 : 0 ≤ ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) :=
    integral_nonneg fun t => by positivity
  rw [integral_tanh_pow_mul_z_sqrt_eq]
  exact abs_le.mpr ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩

/-- `1 - 2q + q̂ = 𝔼 ch⁻⁴(β √q z + h)` for the fixed point `q` and `q̂ = 𝔼 tanh⁴`. -/
theorem one_sub_two_mul_add_qhat_eq (β q h qhat : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hqhat : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat) :
    1 - 2 * q + qhat =
      ∫ z : ℝ, ((Real.cosh (β * Real.sqrt q * z + h))⁻¹) ^ 4 ∂(gaussianReal 0 1) := by
  have := integral_tanh_pow_four_sub_two_mul_add_eq (μ := gaussianReal 0 1)
    (fun z : ℝ => β * Real.sqrt q * z + h) (by fun_prop)
  rw [hfix, hqhat] at this
  simp only [probReal_univ] at this
  linarith

/-- The Almeida-Thouless quantity `1 - 2 q + q̂ = 𝔼 (1 - tanh² Y)²` lies in `[0, 1]`. -/
theorem tanh_fourth_sub_two_add_one_mem_Icc (w h : ℝ) :
    (∫ z : ℝ, Real.tanh (w * z + h) ^ 4 ∂(gaussianReal 0 1)) -
      2 * (∫ z : ℝ, Real.tanh (w * z + h) ^ 2 ∂(gaussianReal 0 1)) + 1 ∈ Set.Icc (0 : ℝ) 1 :=
  probability_tanh_fourth_sub_two_add_one_mem_Icc (fun z => w * z + h) (by fun_prop)

/-- At a fixed point `q` of (1.74), the Almeida-Thouless quantity
`𝔼 tanh⁴ (β z √q + h) - 2 q + 1 = 1 - 2q + q̂` lies in `[0, 1]`. -/
theorem tanh_fourth_sub_two_mul_add_one_mem_Icc_of_fixedPoint {β q h : ℝ}
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q) :
    (∫ z : ℝ, Real.tanh (β * z * Real.sqrt q + h) ^ 4 ∂(gaussianReal 0 1)) - 2 * q + 1 ∈
      Set.Icc (0 : ℝ) 1 := by
  have := tanh_fourth_sub_two_add_one_mem_Icc (β * Real.sqrt q) h
  rwa [hfix, ← integral_tanh_pow_mul_z_sqrt_eq β q h 4] at this

/-- The variance factor `𝔼 (1 - tanh² Y)²` of the de Almeida–Thouless condition in terms of the
second and fourth moments of `tanh Y`. -/
theorem integral_one_sub_tanh_sq_sq_eq (w h : ℝ) :
    ∫ z, (1 - Real.tanh (w * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 =
      1 - 2 * ∫ z, Real.tanh (w * z + h) ^ 2 ∂gaussianReal 0 1 +
        ∫ z, Real.tanh (w * z + h) ^ 4 ∂gaussianReal 0 1 := by
  have hi (k : ℕ) : Integrable (fun z => Real.tanh (w * z + h) ^ k) (gaussianReal 0 1) :=
    .of_bound (by fun_prop) 1 (.of_forall fun z => by
      simpa using pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one (w * z + h)).le)
  simp_rw [show ∀ x : ℝ, (1 - x ^ 2) ^ 2 = 1 - 2 * x ^ 2 + x ^ 4 from fun x => by ring]
  rw [integral_add (f := fun z => 1 - 2 * Real.tanh (w * z + h) ^ 2)
      ((integrable_const _).sub ((hi 2).const_mul 2)) (hi 4),
    integral_sub (integrable_const _) ((hi 2).const_mul 2), integral_const_mul]
  simp

/-- The variance factor `𝔼 (1 - tanh² Y)²` of the de Almeida–Thouless condition is positive. -/
theorem integral_one_sub_tanh_sq_sq_pos (w h : ℝ) :
    0 < ∫ z, (1 - Real.tanh (w * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 := by
  have h2 (z : ℝ) : 0 < 1 - Real.tanh (w * z + h) ^ 2 :=
    sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 (Real.abs_tanh_lt_one _))
  have hc : Continuous fun z => 1 - Real.tanh (w * z + h) ^ 2 := by fun_prop
  exact integral_pos_of_ae_pos (.of_forall fun z => pow_pos (h2 z) 2)
    (.of_bound (hc.pow 2).aestronglyMeasurable 1 (.of_forall fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (h2 z).le (sub_le_self _ (sq_nonneg _))))

/-- For a large field the overlap is close to `1`, uniformly for bounded `w`:
`1 - 𝔼 tanh² (w Z + h) ≤ 4 exp (2 w² - 2 h)`. -/
theorem one_sub_integral_tanh_sq_le (w h : ℝ) :
    1 - ∫ z, Real.tanh (w * z + h) ^ 2 ∂gaussianReal 0 1 ≤ 4 * Real.exp (2 * w ^ 2 - 2 * h) := by
  have i1 : Integrable (fun z => Real.exp (-2 * w * z)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal _
  have h1 := integral_mono (f := fun z => 1 - Real.tanh (w * z + h) ^ 2)
    ((integrable_const (1 : ℝ)).sub (integrable_tanh_sq_affine w h))
    (i1.const_mul (4 * Real.exp (-(2 * h)))) fun z => by
      refine (Real.one_sub_tanh_sq_le (w * z + h)).trans
        ((by gcongr; exact le_abs_self _ : _ ≤ 4 * Real.exp (-(2 * (w * z + h)))).trans_eq ?_)
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
  rw [integral_one_sub_tanh_sq_mul_add_gaussianReal, integral_const_mul,
    integral_exp_mul_gaussianReal_zero_one] at h1
  exact h1.trans_eq (by rw [mul_assoc, ← Real.exp_add]; ring_nf)

/-- The overlap `𝔼 tanh² (w Z + h)` is a `C¹` function of `(w, h)`. -/
theorem contDiff_one_integral_tanh_sq :
    ContDiff ℝ 1 fun p : ℝ × ℝ => ∫ z, Real.tanh (p.1 * z + p.2) ^ 2 ∂gaussianReal 0 1 := by
  have h1 := contDiff_one_integral_comp_add_smul (k := 0) (C := 2)
    (memLp_id_gaussianReal (μ := 0) (v := 1) _) (f := fun y => Real.tanh y ^ 2)
    (contDiff_one_iff_deriv.2 ⟨fun y => (Real.hasDerivAt_tanh_sq y).differentiableAt, by
      rw [funext fun y => (Real.hasDerivAt_tanh_sq y).deriv]; fun_prop⟩) fun y => by
      rw [← norm_deriv_eq_norm_fderiv, (Real.hasDerivAt_tanh_sq y).deriv]
      simpa using Real.abs_deriv_tanh_sq_le y
  have h2 := h1.comp (contDiff_snd.prodMk contDiff_fst : ContDiff ℝ 1 fun p : ℝ × ℝ => (p.2, p.1))
  simpa only [Function.comp_def, id, smul_eq_mul, add_comm (Prod.snd _), mul_comm] using h2

end SpinGlasses
