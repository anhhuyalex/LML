/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.GaussianTiltedVariance
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionFirstVariation
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth

/-!
# The second variation of the Parisi recursion at equal values of a path

The first variation of the Parisi recursion in the variances is given by the second moments
`Φ p = 𝔼 (U p' (Z p)) ^ 2`. If the variance `δ p ^ 2` of the level `p` is small, then

`Φ (p + 1) - Φ p = δ p ^ 2 (𝔼 (U p'' (Z p)) ^ 2 + o(1))`,

because the derivatives are a martingale along the chain. The other standard deviations may vary at
the same time, and they may be `0`. So the second variation of the recursion in a direction that
splits one value of a path into two values is given by the second moment of `U p''`.

## Main declarations

* `SpinGlasses.continuous_deriv_deriv_parisiRecursion`: joint continuity of the second derivative.
* `SpinGlasses.parisiSecondDerivSecondMoment`: the second moment `𝔼 (U p'' (Z p)) ^ 2`.
* `SpinGlasses.exists_continuous_parisiDerivSecondMoment_succ_sub_eq`: the difference of two
  consecutive second moments is `δ p ^ 2` times a continuous function of the standard deviations.
* `SpinGlasses.parisiDerivSecondMoment_succ_sub_isLittleO`: the asymptotic formula.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology
open scoped NNReal

namespace SpinGlasses

variable {f : ℝ → ℝ} {D D₂ : ℝ}

/-- The function at level `p` of the recursion with `r` levels. It starts from `f` at the level `r`
and it is applied to the levels `p, …, r - 1`. -/
local notation "U(" f ", " r ", " ζ ", " δ "; " p ")" =>
  parisiRecursion f (r - p) (fun q => ζ (p + q)) (fun q => δ (p + q))

section Continuity

variable {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]

/-- The derivative of the recursion is continuous in the starting point and in a parameter of the
standard deviations. -/
theorem continuous_deriv_parisiRecursion (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Continuous (deriv f)) (r : ℕ) (ζ : ℕ → ℝ) {δ : P → ℕ → ℝ} (hδ : Continuous δ) :
    Continuous fun z : P × ℝ => deriv (parisiRecursion f r ζ (δ z.1)) z.2 := by
  have hL := hf.lipschitzWith_of_abs_deriv_le hD
  simp only [fun a => (deriv_parisiRecursion hf hD r ζ (δ a)).2.2]
  exact continuous_parisiRecursionMean (F := fun _ => f) (G := fun _ => deriv f)
    (hL.continuous.comp continuous_snd) (fun _ => hL) (hf'.comp continuous_snd) (fun _ => hD) r ζ hδ

/-- **The second derivative of the recursion is continuous** in the starting point and in a
parameter of the standard deviations, which may be `0`. -/
theorem continuous_deriv_deriv_parisiRecursion (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hf'' : Continuous (deriv (deriv f))) : ∀ (r : ℕ) (ζ : ℕ → ℝ) {δ : P → ℕ → ℝ}, Continuous δ →
      Continuous fun z : P × ℝ => deriv (deriv (parisiRecursion f r ζ (δ z.1))) z.2
  | 0, _, _, _ => hf''.comp continuous_snd
  | r + 1, ζ, δ, hδ => by
    have hL := hf.lipschitzWith_of_abs_deriv_le hD
    have hδ' : Continuous fun a p => δ a (p + 1) := by fun_prop
    have h1 := continuous_deriv_parisiRecursion hf hD hf'.continuous r (fun p => ζ (p + 1)) hδ'
    have h2 := continuous_deriv_deriv_parisiRecursion hf hD hf' hD₂ hf'' r (fun p => ζ (p + 1)) hδ'
    have h3 := continuous_parisiRecursionMean
      (F := fun a => parisiRecursion f r (fun p => ζ (p + 1)) fun p => δ a (p + 1))
      (G := fun a z => deriv (deriv (parisiRecursion f r (fun p => ζ (p + 1))
        fun p => δ a (p + 1))) z + ζ 0 * deriv (parisiRecursion f r (fun p => ζ (p + 1))
          fun p => δ a (p + 1)) z ^ 2)
      (continuous_parisiRecursion (F := fun _ => f) (hL.continuous.comp continuous_snd)
        (fun _ => hL) r _ hδ') (fun a => lipschitzWith_parisiRecursion hL _ _ _)
      (h2.add (continuous_const.mul (h1.pow 2)))
      (fun a => abs_heat_parisiRecursion_le hf hD hf' hD₂ r _ _ (ζ 0)) 1 ζ hδ
    simp only [← fun a x => parisiRecursion_succ_heat hf hD hf' hD₂ r ζ (δ a) x] at h3
    exact (h3.sub (continuous_const.mul ((continuous_deriv_parisiRecursion hf hD hf'.continuous
      (r + 1) ζ hδ).pow 2))).congr fun z => add_sub_cancel_right _ _

end Continuity

/-- **The second moment `𝔼 (U p'' (Z p)) ^ 2` of the second derivative at level `p`,** for the
recursion with `r` levels and the chain that starts at `x`. -/
noncomputable def parisiSecondDerivSecondMoment (f : ℝ → ℝ) (r : ℕ) (ζ δ : ℕ → ℝ) (p : ℕ) (x : ℝ) :
    ℝ :=
  parisiRecursionMean U(f, r, ζ, δ; p) (fun z => deriv (deriv U(f, r, ζ, δ; p)) z ^ 2) p ζ δ x

theorem parisiSecondDerivSecondMoment_def (f : ℝ → ℝ) (r : ℕ) (ζ δ : ℕ → ℝ) (p : ℕ) (x : ℝ) :
    parisiSecondDerivSecondMoment f r ζ δ p x = parisiRecursionMean U(f, r, ζ, δ; p)
      (fun z => deriv (deriv U(f, r, ζ, δ; p)) z ^ 2) p ζ δ x := rfl

/-- **The difference of two consecutive second moments** is the mean over the first `p` levels of
the variance of the derivative over the level `p`. -/
theorem parisiDerivSecondMoment_succ_sub_eq (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    {r p : ℕ} (hp : p < r) (ζ δ : ℕ → ℝ) {Q : ℝ → ℝ} {C : ℝ} (hQ : Measurable Q)
    (hC : ∀ z, |Q z| ≤ C) {c : ℝ} (h : ∀ z,
      parisiRecursionMean U(f, r, ζ, δ; p + 1) (fun z => deriv U(f, r, ζ, δ; p + 1) z ^ 2) 1
          (fun q => ζ (p + q)) (fun q => δ (p + q)) z -
        parisiRecursionMean U(f, r, ζ, δ; p + 1) (deriv U(f, r, ζ, δ; p + 1)) 1
          (fun q => ζ (p + q)) (fun q => δ (p + q)) z ^ 2 = c * Q z) (x : ℝ) :
    parisiDerivSecondMoment f r ζ δ (p + 1) x - parisiDerivSecondMoment f r ζ δ p x =
      c * parisiRecursionMean U(f, r, ζ, δ; p) Q p ζ δ x := by
  have hL := hf.lipschitzWith_of_abs_deriv_le hD
  have hm := hL.continuous.measurable
  obtain ⟨h1, h2, -⟩ := deriv_parisiRecursion hf hD (r - (p + 1)) (fun q => ζ (p + 1 + q))
    fun q => δ (p + 1 + q)
  have e : ∀ z, parisiRecursionMean U(f, r, ζ, δ; p + 1)
      (fun z => deriv U(f, r, ζ, δ; p + 1) z ^ 2) 1 (fun q => ζ (p + q)) (fun q => δ (p + q)) z =
        deriv U(f, r, ζ, δ; p) z ^ 2 + c * Q z := fun z => by
    rw [← h z, parisiRecursion_level_eq f hp ζ δ, (deriv_parisiRecursion h1 h2 1 _ _).2.2]
    ring
  simp only [parisiDerivSecondMoment_def]
  rw [parisiRecursionMean_level_succ f _ hp, funext e,
    parisiRecursionMean_add_const_mul (measurable_parisiRecursion hm _ _ _)
      (isBigO_parisiRecursion hm hL.isBigO_one_add_abs _ _ _) ((measurable_deriv _).pow_const 2)
      (D := C) (C := D ^ 2) (fun z => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((deriv_parisiRecursion hf hD _ _ _).2.1 z) 2) hQ hC,
    add_sub_cancel_left]

/-- **The difference of two consecutive second moments is `δ p ^ 2` times a continuous function**
of a parameter `a` of the standard deviations, if `δ p` is bounded. Where `δ p = 0`, the value of
this function is the second moment `𝔼 (U p'' (Z p)) ^ 2` of the second derivative. -/
theorem exists_continuous_parisiDerivSecondMoment_succ_sub_eq {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hf'' : Continuous (deriv (deriv f))) {r p : ℕ} (hp : p < r) (ζ : ℕ → ℝ) {δ : P → ℕ → ℝ}
    (hδ : Continuous δ) {S : ℝ} (hS : ∀ a, |δ a p| ≤ S) (x : ℝ) :
    ∃ Q : P → ℝ, Continuous Q ∧
      (∀ a, parisiDerivSecondMoment f r ζ (δ a) (p + 1) x -
        parisiDerivSecondMoment f r ζ (δ a) p x = δ a p ^ 2 * Q a) ∧
      ∀ a, δ a p = 0 → Q a = parisiSecondDerivSecondMoment f r ζ (δ a) p x := by
  have hL := hf.lipschitzWith_of_abs_deriv_le hD
  have hδp : ∀ p, Continuous fun a q => δ a (p + q) := fun p => by fun_prop
  have hU : ∀ p, Continuous fun z : P × ℝ => U(f, r, ζ, δ z.1; p) z.2 := fun p =>
    continuous_parisiRecursion (F := fun _ => f) (hL.continuous.comp continuous_snd) (fun _ => hL)
      _ _ (hδp p)
  have hb := fun a => parisiRecursion_derivative_bounds hf hD hf' hD₂ (r - (p + 1))
    (fun q => ζ (p + 1 + q)) fun q => δ a (p + 1 + q)
  obtain ⟨Q, C, hQ, hC, h1, h2⟩ := exists_continuous_variance_tilted_gaussianReal_eq
    (U := fun a => U(f, r, ζ, δ a; p + 1)) (g := fun a => deriv U(f, r, ζ, δ a; p + 1))
    (g' := fun a => deriv (deriv U(f, r, ζ, δ a; p + 1))) (δ := fun a => δ a p) (hU _)
    (fun a => lipschitzWith_parisiRecursion hL _ _ _)
    (fun a x => ((hb a).2.2.1 x).hasDerivAt)
    (continuous_deriv_deriv_parisiRecursion hf hD hf' hD₂ hf'' _ _ (hδp (p + 1)))
    (fun a => (hb a).2.2.2) (by fun_prop) hS (ζ p)
  have hQa : ∀ a, Continuous fun z => Q (a, z) := fun a => hQ.comp (by fun_prop)
  refine ⟨fun a => parisiRecursionMean U(f, r, ζ, δ a; p) (fun z => Q (a, z)) p ζ (δ a) x,
    (continuous_parisiRecursionMean (F := fun a => U(f, r, ζ, δ a; p)) (G := fun a z => Q (a, z))
      (hU p) (fun a => lipschitzWith_parisiRecursion hL _ _ _) hQ (fun a z => hC (a, z)) p ζ
        hδ).comp (by fun_prop : Continuous fun a : P => (a, x)),
    fun a => parisiDerivSecondMoment_succ_sub_eq hf hD hp ζ (δ a) (hQa a).measurable
      (fun z => hC (a, z)) (fun z => ?_) x, fun a ha => ?_⟩
  · simpa only [parisiRecursionMean_succ, parisiRecursionMean_zero, parisiRecursion_zero,
      add_zero] using h1 (a, z)
  · have e : U(f, r, ζ, δ a; p) = U(f, r, ζ, δ a; p + 1) := by
      rw [parisiRecursion_level_eq f hp ζ (δ a)]
      exact funext fun z => by simp [parisiRecursion_succ, parisiRecursion_zero, ha]
    simp only [parisiSecondDerivSecondMoment_def, e, h2 (a, _) ha]

/-- **The difference of two consecutive second moments at a small variance of the level between
them:** if `δ p → 0`, then `Φ (p + 1) - Φ p = δ p ^ 2 (𝔼 (U p'' (Z p)) ^ 2 + o(1))`, where the
second moment of `U p''` is taken at the limit of the standard deviations. -/
theorem parisiDerivSecondMoment_succ_sub_isLittleO (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hf'' : Continuous (deriv (deriv f))) {r p : ℕ}
    (hp : p < r) (ζ : ℕ → ℝ) {δ₀ : ℕ → ℝ} (h0 : δ₀ p = 0) (x : ℝ) :
    (fun δ : ℕ → ℝ => parisiDerivSecondMoment f r ζ δ (p + 1) x -
        parisiDerivSecondMoment f r ζ δ p x -
          δ p ^ 2 * parisiSecondDerivSecondMoment f r ζ δ₀ p x) =o[𝓝 δ₀] fun δ => δ p ^ 2 := by
  -- the truncation of the standard deviation at the level `p`
  set c : (ℕ → ℝ) → ℕ → ℝ := fun δ => Function.update δ p (max (-1) (min 1 (δ p))) with hc
  have hcc : Continuous c := continuous_id.update p (by fun_prop)
  obtain ⟨Q, hQ, h1, h2⟩ := exists_continuous_parisiDerivSecondMoment_succ_sub_eq hf hD hf' hD₂ hf''
    hp ζ hcc (S := 1) (fun δ => by
      simp only [hc, Function.update_self]
      exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩) x
  have hc0 : ∀ {δ : ℕ → ℝ}, |δ p| < 1 → c δ = δ := fun {δ} h => by
    obtain ⟨h3, h4⟩ := abs_lt.1 h
    simp [hc, min_eq_right h4.le, max_eq_right h3.le]
  have hc1 : c δ₀ = δ₀ := hc0 (by simp [h0])
  have h3 := h2 δ₀ (by rw [hc1, h0])
  rw [hc1] at h3
  have hev : ∀ᶠ δ : ℕ → ℝ in 𝓝 δ₀, |δ p| < 1 :=
    (by fun_prop : Continuous fun δ : ℕ → ℝ => |δ p|).continuousAt.eventually_lt_const
      (by simp [h0])
  have hlim : Tendsto (fun δ => Q δ - Q δ₀) (𝓝 δ₀) (𝓝 0) := by
    simpa using (hQ.tendsto δ₀).sub_const (Q δ₀)
  have h5 := (isBigO_refl (fun δ : ℕ → ℝ => δ p ^ 2) (𝓝 δ₀)).mul_isLittleO
    ((isLittleO_one_iff ℝ).2 hlim)
  refine h5.congr' (hev.mono fun δ hδ => ?_) (.of_forall fun δ => mul_one _)
  have h4 := h1 δ
  rw [hc0 hδ] at h4
  dsimp only
  rw [← h3, h4]
  ring

end SpinGlasses
