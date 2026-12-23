/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogSmoothingCurvature
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionFirstVariation

/-!
# Bounds for the second derivative in the Parisi recursion

The recursion `parisiRecursion f r ζ δ` applies `r` steps `V ↦ t⁻¹ log 𝔼 exp (t V(x + s ξ))` to `f`,
with the weights `t = ζ p` and the standard deviations `s = δ p`. This file shows that some bounds
of the second derivative pass from `f` to all functions of the recursion, for any number of levels
and any standard deviations.

One step gives `U'' + t (U')² = ⟨V'' + t (V')²⟩` and `U' = ⟨V'⟩`, where `⟨·⟩` is the mean for the
tilted Gaussian measure. Since `(U')² ≤ ⟨(V')²⟩`, a lower bound of `V''` passes to `U''` if `t ≥ 0`,
and an upper bound of `V'' + (V')²` passes to `U'' + (U')²` if `t ≤ 1`.

## Main results

* `SpinGlasses.le_deriv_deriv_parisiRecursion`: the lower bound of the second derivative.
* `SpinGlasses.deriv_deriv_add_sq_deriv_parisiRecursion_le`: the upper bound of `U'' + (U')²`.
* `SpinGlasses.concaveOn_parisiRecursion`: the recursion preserves concavity.
* `SpinGlasses.abs_deriv_deriv_parisiRecursion_le`,
  `SpinGlasses.abs_deriv_deriv_parisiRecursion_le_of_concaveOn`: two-sided bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {D D₂ K M : ℝ}

/-- One step of the recursion: the two inequalities behind the bounds of the second derivative. -/
private theorem parisiRecursion_one_level_bounds (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (ζ δ : ℕ → ℝ) :
    (0 ≤ ζ 0 → (∀ x, K ≤ deriv (deriv f) x) →
        ∀ x, K ≤ deriv (deriv (parisiRecursion f 1 ζ δ)) x) ∧
      (ζ 0 ≤ 1 → (∀ x, deriv (deriv f) x + deriv f x ^ 2 ≤ M) → ∀ x,
        deriv (deriv (parisiRecursion f 1 ζ δ)) x + deriv (parisiRecursion f 1 ζ δ) x ^ 2 ≤ M) := by
  have hm := hf.continuous.measurable
  have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have hsq (x : ℝ) : |deriv f x ^ 2| ≤ D ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hD x) 2
  have hheat (x : ℝ) := parisiRecursion_succ_heat hf hD hf' hD₂ 0 ζ δ x
  simp only [parisiRecursion_zero, zero_add] at hheat
  have h1 (x : ℝ) := parisiRecursionMean_add_const_mul hm hO (measurable_deriv (deriv f)) hD₂
    ((measurable_deriv f).pow_const 2) hsq (ζ 0) 1 ζ δ x
  have h2 (x : ℝ) : deriv (parisiRecursion f 1 ζ δ) x ^ 2 ≤
      parisiRecursionMean f (fun x => deriv f x ^ 2) 1 ζ δ x := by
    rw [(deriv_parisiRecursion hf hD 1 ζ δ).2.2]
    exact sq_parisiRecursionMean_le hm hO (measurable_deriv f) hD 1 ζ δ x
  have hc (c x : ℝ) : parisiRecursionMean f (fun _ => c) 1 ζ δ x = c := by
    have := isProbabilityMeasure_tilted_parisiRecursion hm hO 0 (fun p => ζ (p + 1))
      (fun p => δ (p + 1)) (ζ 0) x (δ 0)
    simp [parisiRecursionMean_succ, parisiRecursionMean_zero]
  refine ⟨fun h0 hK x => ?_, fun h0 hM x => ?_⟩
  · have h3 := parisiRecursionMean_mono hm hO measurable_const (fun _ => le_rfl)
      (measurable_deriv (deriv f)) hD₂ hK 1 ζ δ x
    rw [hc] at h3
    linarith [hheat x, h1 x, mul_le_mul_of_nonneg_left (h2 x) h0]
  · have h3 := parisiRecursionMean_mono (A := fun x => deriv (deriv f) x + 1 * deriv f x ^ 2)
      (B := fun _ => M) hm hO ((measurable_deriv (deriv f)).add (
          ((measurable_deriv f).pow_const 2).const_mul 1))
      (C := D₂ + D ^ 2) (fun x => by
        rw [one_mul]; exact (abs_add_le _ _).trans (add_le_add (hD₂ x) (hsq x)))
      measurable_const (fun _ => le_rfl) (fun x => by rw [one_mul]; exact hM x) 1 ζ δ x
    rw [hc, parisiRecursionMean_add_const_mul hm hO (measurable_deriv (deriv f)) hD₂
      ((measurable_deriv f).pow_const 2) hsq] at h3
    linarith [hheat x, h1 x, mul_le_mul_of_nonneg_left (h2 x) (sub_nonneg.2 h0)]

/-- **A lower bound of the second derivative passes through the recursion,** for nonnegative
weights. -/
theorem le_deriv_deriv_parisiRecursion (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hK : ∀ x, K ≤ deriv (deriv f) x) : ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ), (∀ p < r, 0 ≤ ζ p) →
      ∀ x, K ≤ deriv (deriv (parisiRecursion f r ζ δ)) x
  | 0, _, _, _, x => hK x
  | r + 1, ζ, δ, hζ, x => by
    obtain ⟨h1, h2, h3, h4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ r
      (fun p => ζ (p + 1)) fun p => δ (p + 1)
    exact (parisiRecursion_one_level_bounds (M := 0) h1 h2 h3 h4 ζ δ).1 (hζ 0 r.succ_pos)
      (le_deriv_deriv_parisiRecursion hf hD hf' hD₂ hK _ fun p hp => hζ _ (Nat.succ_lt_succ hp)) x

/-- **An upper bound of `f'' + (f')²` passes through the recursion,** for weights at most `1`. -/
theorem deriv_deriv_add_sq_deriv_parisiRecursion_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hM : ∀ x, deriv (deriv f) x + deriv f x ^ 2 ≤ M) :
    ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ), (∀ p < r, ζ p ≤ 1) → ∀ x,
      deriv (deriv (parisiRecursion f r ζ δ)) x + deriv (parisiRecursion f r ζ δ) x ^ 2 ≤ M
  | 0, _, _, _, x => hM x
  | r + 1, ζ, δ, hζ, x => by
    obtain ⟨h1, h2, h3, h4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ r
      (fun p => ζ (p + 1)) fun p => δ (p + 1)
    exact (parisiRecursion_one_level_bounds (K := 0) h1 h2 h3 h4 ζ δ).2 (hζ 0 r.succ_pos)
      (deriv_deriv_add_sq_deriv_parisiRecursion_le hf hD hf' hD₂ hM _
        fun p hp => hζ _ (Nat.succ_lt_succ hp)) x

/-- **The recursion preserves concavity,** for nonnegative weights. -/
theorem concaveOn_parisiRecursion (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hc : ConcaveOn ℝ univ f) : ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ), (∀ p < r, 0 ≤ ζ p) →
      ConcaveOn ℝ univ (parisiRecursion f r ζ δ)
  | 0, _, _, _ => hc
  | r + 1, ζ, δ, hζ => by
    have hm := measurable_parisiRecursion hf r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hO' := isBigO_parisiRecursion hf hO r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    exact concaveOn_logMeanExp_comp_add_gaussianReal (hζ 0 r.succ_pos)
      (concaveOn_parisiRecursion hf hO hc _ fun p hp => hζ _ (Nat.succ_lt_succ hp)) (δ 0)
      (fun x => integrable_comp_gaussianReal_of_isBigO hm hO' x _)
      fun x => integrable_exp_mul_comp_gaussianReal_of_isBigO hm hO' _ x _

/-- **A two-sided bound of the second derivative** for all functions of the recursion with weights
in `[0, 1]`: if `-K ≤ f''` and `f'' + (f')² ≤ K`, then `|U''| ≤ K`. -/
theorem abs_deriv_deriv_parisiRecursion_le (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hK : ∀ x, -K ≤ deriv (deriv f) x) (hK' : ∀ x, deriv (deriv f) x + deriv f x ^ 2 ≤ K)
    {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ) (hζ : ∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ K :=
  abs_le.2 ⟨le_deriv_deriv_parisiRecursion hf hD hf' hD₂ hK δ (fun p hp => (hζ p hp).1) x,
    (le_add_of_nonneg_right (sq_nonneg _)).trans
      (deriv_deriv_add_sq_deriv_parisiRecursion_le hf hD hf' hD₂ hK' δ (fun p hp => (hζ p hp).2) x)⟩

/-- **A two-sided bound of the second derivative for a concave terminal function:** if `f` is
concave and `-K ≤ f''`, then `|U''| ≤ K` for all nonnegative weights. -/
theorem abs_deriv_deriv_parisiRecursion_le_of_concaveOn (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hc : ConcaveOn ℝ univ f)
    (hK : ∀ x, -K ≤ deriv (deriv f) x) {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ) (hζ : ∀ p < r, 0 ≤ ζ p)
    (x : ℝ) : |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ K := by
  have h1 := le_deriv_deriv_parisiRecursion hf hD hf' hD₂ hK δ hζ x
  have h2 : deriv (deriv (parisiRecursion f r ζ δ)) x ≤ 0 := by
    have hU := concaveOn_parisiRecursion hf.continuous.measurable
      (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs hc δ hζ
    have h := hU.antitoneOn_deriv (fun y _ => ((deriv_parisiRecursion hf hD r ζ δ).1 y))
    exact (antitoneOn_univ.1 h).deriv_nonpos
  have h3 : 0 ≤ K := by linarith
  exact abs_le.2 ⟨h1, h2.trans h3⟩

end SpinGlasses
