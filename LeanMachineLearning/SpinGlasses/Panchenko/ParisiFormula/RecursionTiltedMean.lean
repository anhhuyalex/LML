/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTiltedShift
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExpContinuity
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.WeightedGaussianRecursion
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogMeanExpNoise

/-!
# Tilted means along the Parisi recursion

Let `U p` be the function at level `p` of the Parisi recursion with `r` levels, so that `U r = f`,
and let `Z 0 = x, Z 1, …, Z r` be the Markov chain whose step from level `p` has the density
`exp (ζ p (U (p + 1) (Z (p + 1)) - U p (Z p)))` with respect to the Gaussian step with the variance
`δ p ^ 2`. This file defines the mean of `A(Z r)` and proves that the derivative of the recursion in
`x` is the mean of `f'(Z r)`.

## Main declarations

* `SpinGlasses.parisiRecursionMean`: the mean of `A(Z r)` for the chain that starts at `x`.
* `SpinGlasses.parisiRecursionMean_add_levels`: the Markov property.
* `SpinGlasses.parisiRecursionMean_terminal_add_affine`: an affine term in `f` shifts the starting
  point.
* `SpinGlasses.parisiRecursion_derivative_bounds`: bounds of the first two derivatives.
* `SpinGlasses.deriv_parisiRecursion`: the derivative of the recursion is the mean of `f'`.
* `SpinGlasses.sq_parisiRecursionMean_le`: Jensen's inequality.
* `SpinGlasses.continuous_parisiRecursion`, `SpinGlasses.continuous_parisiRecursionMean`: joint
  continuity in the standard deviations, which may be `0`, and in the starting point.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics
open scoped NNReal

namespace SpinGlasses

/-- **The mean of `A(Z r)` along the recursion,** where `Z` is the Markov chain that starts at `x`
and whose step at the level `p` is the Gaussian step with the standard deviation `δ p`, tilted by
`exp (ζ p U (p + 1))` with the function `U (p + 1)` at the next level of the recursion. -/
noncomputable def parisiRecursionMean (f A : ℝ → ℝ) : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ
  | 0, _, _ => A
  | r + 1, ζ, δ => fun x => ∫ y, parisiRecursionMean f A r (fun p => ζ (p + 1))
      (fun p => δ (p + 1)) (x + δ 0 * y) ∂(gaussianReal 0 1).tilted fun y =>
        ζ 0 * parisiRecursion f r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) (x + δ 0 * y)

variable {f A B : ℝ → ℝ} {C D D₂ : ℝ}

theorem parisiRecursionMean_zero (f A : ℝ → ℝ) (ζ δ : ℕ → ℝ) :
    parisiRecursionMean f A 0 ζ δ = A := rfl

theorem parisiRecursionMean_succ (f A : ℝ → ℝ) (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ) :
    parisiRecursionMean f A (r + 1) ζ δ x = ∫ y, parisiRecursionMean f A r (fun p => ζ (p + 1))
      (fun p => δ (p + 1)) (x + δ 0 * y) ∂(gaussianReal 0 1).tilted fun y =>
        ζ 0 * parisiRecursion f r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) (x + δ 0 * y) := rfl

/-- A first level with the variance `0` does not change the tilted mean. -/
theorem parisiRecursionMean_succ_of_eq_zero (f A : ℝ → ℝ) (r : ℕ) (ζ : ℕ → ℝ) {δ : ℕ → ℝ}
    (h : δ 0 = 0) : parisiRecursionMean f A (r + 1) ζ δ =
      parisiRecursionMean f A r (fun p => ζ (p + 1)) fun p => δ (p + 1) := funext fun x => by
  simp [parisiRecursionMean_succ, h]

/-- **The Markov property:** the mean over `m + n` levels is the mean over the first `m` levels of
the mean over the last `n` levels. -/
theorem parisiRecursionMean_add_levels (f A : ℝ → ℝ) (n : ℕ) : ∀ (m : ℕ) (ζ δ : ℕ → ℝ),
    parisiRecursionMean f A (m + n) ζ δ =
      parisiRecursionMean (parisiRecursion f n (fun p => ζ (m + p)) fun p => δ (m + p))
        (parisiRecursionMean f A n (fun p => ζ (m + p)) fun p => δ (m + p)) m ζ δ
  | 0, ζ, δ => by simp only [zero_add, parisiRecursionMean_zero]
  | m + 1, ζ, δ => funext fun x => by
    rw [show m + 1 + n = m + n + 1 by omega, parisiRecursionMean_succ, parisiRecursionMean_succ,
      parisiRecursionMean_add_levels f A n m]
    simp only [parisiRecursion_add_levels f n m, show ∀ p, m + p + 1 = m + 1 + p by omega]

/-- The tilted mean depends only on the first `r` weights and standard deviations. -/
theorem parisiRecursionMean_congr (f A : ℝ → ℝ) : ∀ {r : ℕ} {ζ ζ' δ δ' : ℕ → ℝ},
    (∀ p < r, ζ p = ζ' p) → (∀ p < r, δ p = δ' p) →
      parisiRecursionMean f A r ζ δ = parisiRecursionMean f A r ζ' δ'
  | 0, _, _, _, _, _, _ => rfl
  | r + 1, ζ, ζ', δ, δ', hζ, hδ => funext fun x => by
    have hζ' : ∀ p < r, ζ (p + 1) = ζ' (p + 1) := fun p hp => hζ _ (Nat.succ_lt_succ hp)
    have hδ' : ∀ p < r, δ (p + 1) = δ' (p + 1) := fun p hp => hδ _ (Nat.succ_lt_succ hp)
    simp only [parisiRecursionMean_succ, hζ 0 r.succ_pos, hδ 0 r.succ_pos,
      parisiRecursion_congr f hζ' hδ', parisiRecursionMean_congr f A hζ' hδ']

/-- A constant in the terminal function does not change the tilted mean. -/
theorem parisiRecursionMean_terminal_add_const (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (A : ℝ → ℝ) (c : ℝ) : ∀ (r : ℕ) (ζ δ : ℕ → ℝ),
      parisiRecursionMean (fun x => f x + c) A r ζ δ = parisiRecursionMean f A r ζ δ
  | 0, _, _ => rfl
  | r + 1, ζ, δ => funext fun x => by
    simp only [parisiRecursionMean_succ, parisiRecursion_add_const hf hO, mul_add,
      Measure.tilted_add_const, parisiRecursionMean_terminal_add_const hf hO A c r]

/-- **An affine term in the terminal function shifts the starting point** of the tilted mean by
`a ∑ p, ζ p * δ p ^ 2`, as for the recursion itself (`parisiRecursion_add_affine`). -/
theorem parisiRecursionMean_terminal_add_affine (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (A : ℝ → ℝ) (a c : ℝ) : ∀ (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ),
      parisiRecursionMean (fun x => f x + (a * x + c)) A r ζ δ x =
        parisiRecursionMean f A r ζ δ (x + a * ∑ p ∈ Finset.range r, ζ p * δ p ^ 2)
  | 0, _, _, _ => by simp [parisiRecursionMean_zero]
  | r + 1, ζ, δ, x => by
    simp only [parisiRecursionMean_succ, parisiRecursionMean_terminal_add_affine hf hO A a c r,
      parisiRecursion_add_affine hf hO a c r, Finset.sum_range_succ']
    set S := ∑ p ∈ Finset.range r, ζ (p + 1) * δ (p + 1) ^ 2
    have h := integral_tilted_add_linear_gaussianReal
      (fun y => ζ 0 * parisiRecursion f r (fun p => ζ (p + 1)) (fun p => δ (p + 1))
        (x + δ 0 * y + a * S))
      (fun y => parisiRecursionMean f A r (fun p => ζ (p + 1)) (fun p => δ (p + 1))
        (x + δ 0 * y + a * S)) (ζ 0 * a * δ 0) (ζ 0 * (a * x + (a ^ 2 * S / 2 + c)))
    have h1 (y : ℝ) : x + δ 0 * (y + ζ 0 * a * δ 0) + a * S =
        x + a * (S + ζ 0 * δ 0 ^ 2) + δ 0 * y := by ring
    simp only [h1] at h
    rw [← h]
    congr! 3 with y
    ring

/-- A bound of `A` is a bound of its mean. -/
theorem abs_parisiRecursionMean_le (f : ℝ → ℝ) (hC : ∀ x, |A x| ≤ C) :
    ∀ (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ), |parisiRecursionMean f A r ζ δ x| ≤ C
  | 0, _, _, x => hC x
  | r + 1, _, _, _ => abs_integral_tilted_le_of_forall_abs_le ((abs_nonneg _).trans (hC 0))
      fun _ => abs_parisiRecursionMean_le f hC r _ _ _

/-- The mean is measurable in the starting point. -/
theorem measurable_parisiRecursionMean (hf : Measurable f) (hA : Measurable A) :
    ∀ (r : ℕ) (ζ δ : ℕ → ℝ), Measurable (parisiRecursionMean f A r ζ δ)
  | 0, _, _ => hA
  | r + 1, ζ, δ => by
    have hm := measurable_parisiRecursionMean hf hA r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hU := measurable_parisiRecursion hf r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have h : ∀ {F : ℝ → ℝ}, Measurable F →
        Measurable fun x => ∫ y, F (x + δ 0 * y) ∂gaussianReal 0 1 := fun {F} hF =>
      (StronglyMeasurable.integral_prod_right (f := fun x y => F (x + δ 0 * y))
        (Measurable.stronglyMeasurable (by fun_prop))).measurable
    have e : parisiRecursionMean f A (r + 1) ζ δ = _ := funext fun x =>
      (parisiRecursionMean_succ f A r ζ δ x).trans (integral_tilted_eq_div _ _)
    rw [e]
    exact (h (F := fun z => parisiRecursionMean f A r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) z *
      Real.exp (ζ 0 * parisiRecursion f r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) z))
        (by fun_prop)).div (h (F := fun z => Real.exp (ζ 0 * parisiRecursion f r
          (fun p => ζ (p + 1)) (fun p => δ (p + 1)) z)) (by fun_prop))

/-- The tilted laws of the steps are probability measures. -/
theorem isProbabilityMeasure_tilted_parisiRecursion (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (r : ℕ) (ζ δ : ℕ → ℝ) (t x s : ℝ) :
    IsProbabilityMeasure ((gaussianReal 0 1).tilted fun y =>
      t * parisiRecursion f r ζ δ (x + s * y)) :=
  isProbabilityMeasure_tilted (integrable_exp_mul_comp_gaussianReal_of_isBigO
    (measurable_parisiRecursion hf r ζ δ) (isBigO_parisiRecursion hf hO r ζ δ) t x s)

/-- The means of a bounded measurable function are integrable for the step before them. -/
theorem integrable_parisiRecursionMean (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hA : Measurable A) (hC : ∀ x, |A x| ≤ C) (r : ℕ) (ζ δ : ℕ → ℝ) (t x s : ℝ) :
    Integrable (fun y => parisiRecursionMean f A r ζ δ (x + s * y))
      ((gaussianReal 0 1).tilted fun y => t * parisiRecursion f r ζ δ (x + s * y)) := by
  have := isProbabilityMeasure_tilted_parisiRecursion hf hO r ζ δ t x s
  have := measurable_parisiRecursionMean hf hA r ζ δ
  exact .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) C
    (ae_of_all _ fun y => abs_parisiRecursionMean_le f hC r ζ δ _)

/-- **The mean is linear:** the mean of `A + c B`, for bounded measurable functions. -/
theorem parisiRecursionMean_add_const_mul (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hA : Measurable A) (hC : ∀ x, |A x| ≤ C) (hB : Measurable B) (hD : ∀ x, |B x| ≤ D) (c : ℝ) :
    ∀ (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ), parisiRecursionMean f (fun x => A x + c * B x) r ζ δ x =
      parisiRecursionMean f A r ζ δ x + c * parisiRecursionMean f B r ζ δ x
  | 0, _, _, _ => rfl
  | r + 1, ζ, δ, x => by
    simp only [parisiRecursionMean_succ, parisiRecursionMean_add_const_mul hf hO hA hC hB hD c r]
    rw [integral_add (integrable_parisiRecursionMean hf hO hA hC r _ _ _ _ _)
      ((integrable_parisiRecursionMean hf hO hB hD r _ _ _ _ _).const_mul c), integral_const_mul]

/-- The mean is nondecreasing in the function. -/
theorem parisiRecursionMean_mono (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hA : Measurable A) (hC : ∀ x, |A x| ≤ C) (hB : Measurable B) (hD : ∀ x, |B x| ≤ D)
    (hAB : ∀ x, A x ≤ B x) : ∀ (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ),
      parisiRecursionMean f A r ζ δ x ≤ parisiRecursionMean f B r ζ δ x
  | 0, _, _, x => hAB x
  | r + 1, _, _, _ => integral_mono (integrable_parisiRecursionMean hf hO hA hC r _ _ _ _ _)
      (integrable_parisiRecursionMean hf hO hB hD r _ _ _ _ _) fun _ =>
        parisiRecursionMean_mono hf hO hA hC hB hD hAB r _ _ _

/-- The tilted mean of a constant. -/
@[simp]
theorem parisiRecursionMean_const (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|) (c : ℝ) :
    ∀ (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ), parisiRecursionMean f (fun _ => c) r ζ δ x = c
  | 0, _, _, _ => rfl
  | r + 1, ζ, δ, x => by
    have := isProbabilityMeasure_tilted_parisiRecursion hf hO r (fun p => ζ (p + 1))
      (fun p => δ (p + 1)) (ζ 0) x (δ 0)
    simp [parisiRecursionMean_succ, parisiRecursionMean_const hf hO c r]

/-- A lower bound of a bounded function is a lower bound of its tilted mean. -/
theorem le_parisiRecursionMean {c : ℝ} (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hA : Measurable A) (hC : ∀ x, |A x| ≤ C) (hc : ∀ x, c ≤ A x) (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ) :
    c ≤ parisiRecursionMean f A r ζ δ x :=
  (parisiRecursionMean_const hf hO c r ζ δ x).symm.trans_le
    (parisiRecursionMean_mono hf hO measurable_const (fun _ => le_rfl) hA hC hc r ζ δ x)

/-- The mean of a nonnegative function is nonnegative. -/
theorem parisiRecursionMean_nonneg (f : ℝ → ℝ) (hA : ∀ x, 0 ≤ A x) :
    ∀ (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ), 0 ≤ parisiRecursionMean f A r ζ δ x
  | 0, _, _, x => hA x
  | r + 1, _, _, _ => integral_nonneg fun _ => parisiRecursionMean_nonneg f hA r _ _ _

/-- **Jensen's inequality** for the mean of a square. -/
theorem sq_parisiRecursionMean_le (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hA : Measurable A) (hC : ∀ x, |A x| ≤ C) : ∀ (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ),
      parisiRecursionMean f A r ζ δ x ^ 2 ≤ parisiRecursionMean f (fun x => A x ^ 2) r ζ δ x
  | 0, _, _, _ => le_rfl
  | r + 1, ζ, δ, x => by
    have hC2 : ∀ x, |A x ^ 2| ≤ C ^ 2 := fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
    have := isProbabilityMeasure_tilted_parisiRecursion hf hO r (fun p => ζ (p + 1))
      (fun p => δ (p + 1)) (ζ 0) x (δ 0)
    have h1 := integrable_parisiRecursionMean hf hO hA hC r (fun p => ζ (p + 1))
      (fun p => δ (p + 1)) (ζ 0) x (δ 0)
    have h2 := integrable_parisiRecursionMean hf hO (hA.pow_const 2) hC2 r (fun p => ζ (p + 1))
      (fun p => δ (p + 1)) (ζ 0) x (δ 0)
    have h3 := fun y => sq_parisiRecursionMean_le hf hO hA hC r (fun p => ζ (p + 1))
      (fun p => δ (p + 1)) (x + δ 0 * y)
    have h4 := h2.mono' (h1.aestronglyMeasurable.pow 2) (ae_of_all _ fun y => by
      rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]; exact h3 y)
    exact ((even_two.convexOn_pow).map_integral_le (continuousOn_pow 2) isClosed_univ
      (ae_of_all _ fun _ => Set.mem_univ _) h1 h4).trans (integral_mono h4 h2 h3)

/-! ### Derivatives in the starting point -/

/-- **Bounds of the derivatives of the recursion.** If `|f'| ≤ D` and `|f''| ≤ D₂`, then the
function at every level is twice differentiable, with the first derivative bounded by `D` and the
second derivative bounded by `D₂ + 2 D ^ 2 ∑ p, |ζ p|`, whatever the standard deviations are. -/
theorem parisiRecursion_derivative_bounds (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) :
    ∀ (r : ℕ) (ζ δ : ℕ → ℝ), Differentiable ℝ (parisiRecursion f r ζ δ) ∧
      (∀ x, |deriv (parisiRecursion f r ζ δ) x| ≤ D) ∧
      Differentiable ℝ (deriv (parisiRecursion f r ζ δ)) ∧
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤
        D₂ + 2 * D ^ 2 * ∑ p ∈ Finset.range r, |ζ p|
  | 0, _, _ => ⟨hf, hD, hf', fun x => by
      simpa only [parisiRecursion_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
        using hD₂ x⟩
  | r + 1, ζ, δ => by
    obtain ⟨h1, h2, h3, h4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ r
      (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hL := h1.lipschitzWith_of_abs_deriv_le h2
    have hZ : AEMeasurable (fun y : ℝ => δ 0 * y) (gaussianReal 0 1) := by fun_prop
    have h0 := fun x => hL.integrable_comp_add_mul_gaussianReal x (δ 0)
    have hi := fun x => hL.integrable_exp_mul_gaussianReal (m := 0) (v := 1) (ζ 0) x (δ 0)
    have h5 := abs_deriv_deriv_logMeanExp_comp_add_le h1 h2 h3 h4 hZ (fun _ => h0) hi
    refine ⟨fun x => (hasDerivAt_logMeanExp_comp_add h1 h2 hZ (fun _ => h0 x)
      (hi x)).differentiableAt, fun x => abs_deriv_logMeanExp_comp_add_le h1 h2 hZ (fun _ => h0 x)
        (hi x), h5.1, fun x => (h5.2 x).trans_eq ?_⟩
    rw [Finset.sum_range_succ']
    ring

/-- **The derivative of the recursion is the mean of `f'`.** So the derivatives `U p'(Z p)` are a
martingale along the chain. -/
theorem deriv_parisiRecursion (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D) :
    ∀ (r : ℕ) (ζ δ : ℕ → ℝ),
      Differentiable ℝ (parisiRecursion f r ζ δ) ∧ (∀ x, |deriv (parisiRecursion f r ζ δ) x| ≤ D) ∧
        deriv (parisiRecursion f r ζ δ) = parisiRecursionMean f (deriv f) r ζ δ
  | 0, _, _ => ⟨hf, hD, rfl⟩
  | r + 1, ζ, δ => by
    obtain ⟨h1, h2, h3⟩ := deriv_parisiRecursion hf hD r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hL := h1.lipschitzWith_of_abs_deriv_le h2
    have hZ : AEMeasurable (fun y : ℝ => δ 0 * y) (gaussianReal 0 1) := by fun_prop
    have h := fun x => hasDerivAt_logMeanExp_comp_add (t := ζ 0) h1 h2 hZ
      (fun _ => hL.integrable_comp_add_mul_gaussianReal x (δ 0))
      (hL.integrable_exp_mul_gaussianReal (m := 0) (v := 1) (ζ 0) x (δ 0))
    rw [h3] at h
    have e : deriv (parisiRecursion f (r + 1) ζ δ) = parisiRecursionMean f (deriv f) (r + 1) ζ δ :=
      funext fun x => (h x).deriv
    exact ⟨fun x => (h x).differentiableAt, fun x => by
      rw [e]; exact abs_parisiRecursionMean_le f hD _ _ _ x, e⟩

/-! ### Continuity in the standard deviations -/

/-- **The recursion is continuous** in the starting point and in a parameter of the function and of
the standard deviations. The standard deviations may be `0`. -/
theorem continuous_parisiRecursion {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    {F : P → ℝ → ℝ} {K : ℝ≥0} (hF : Continuous fun z : P × ℝ => F z.1 z.2)
    (hL : ∀ p, LipschitzWith K (F p)) : ∀ (r : ℕ) (ζ : ℕ → ℝ) {δ : P → ℕ → ℝ}, Continuous δ →
      Continuous fun z : P × ℝ => parisiRecursion (F z.1) r ζ (δ z.1) z.2
  | 0, _, _, _ => hF
  | r + 1, ζ, δ, hδ => by
    have hδ' : Continuous fun a p => δ a (p + 1) := by fun_prop
    have hδ0 : Continuous fun a => δ a 0 := by fun_prop
    simp only [parisiRecursion_succ]
    exact continuous_logMeanExp_gaussianReal (δ := fun a => δ a 0)
      (U := fun a => parisiRecursion (F a) r (fun p => ζ (p + 1)) fun p => δ a (p + 1))
      (continuous_parisiRecursion hF hL r _ hδ')
      (fun a => lipschitzWith_parisiRecursion (hL a) r _ _) hδ0 (ζ 0)

/-- **The tilted means are continuous** in the starting point and in a parameter of the two
functions and of the standard deviations. -/
theorem continuous_parisiRecursionMean {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    {F G : P → ℝ → ℝ} {K : ℝ≥0} (hF : Continuous fun z : P × ℝ => F z.1 z.2)
    (hL : ∀ p, LipschitzWith K (F p)) (hG : Continuous fun z : P × ℝ => G z.1 z.2)
    (hC : ∀ p x, |G p x| ≤ C) : ∀ (r : ℕ) (ζ : ℕ → ℝ) {δ : P → ℕ → ℝ}, Continuous δ →
      Continuous fun z : P × ℝ => parisiRecursionMean (F z.1) (G z.1) r ζ (δ z.1) z.2
  | 0, _, _, _ => hG
  | r + 1, ζ, δ, hδ => by
    have hδ' : Continuous fun a p => δ a (p + 1) := by fun_prop
    have hδ0 : Continuous fun a => δ a 0 := by fun_prop
    simp only [parisiRecursionMean_succ]
    exact continuous_integral_tilted_gaussianReal (δ := fun a => δ a 0)
      (U := fun a => parisiRecursion (F a) r (fun p => ζ (p + 1)) fun p => δ a (p + 1))
      (A := fun a => parisiRecursionMean (F a) (G a) r (fun p => ζ (p + 1)) fun p => δ a (p + 1))
      (continuous_parisiRecursion hF hL r _ hδ')
      (fun a => lipschitzWith_parisiRecursion (hL a) r _ _)
      (continuous_parisiRecursionMean hF hL hG hC r _ hδ')
      (fun a => abs_parisiRecursionMean_le (F a) (hC a) r _ _) hδ0 (ζ 0)

end SpinGlasses
