/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionTiltedMean
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogMeanExpNoise

/-!
# The first variation of the Parisi recursion in the variances

Let the standard deviations `δ p` of the Parisi recursion depend on a real parameter `ρ`. The
derivative of the recursion in `ρ` is `∑ p, δ p δ p' ⟨U p'' + ζ p (U p') ^ 2⟩`, where `U p` is the
function at level `p` and the mean is taken along the tilted chain up to level `p`. The formula
follows from the heat identity for one step and the Markov property of the chain.

## Main declarations

* `SpinGlasses.hasFDerivAt_parisiRecursion_path`: the joint derivative in `(ρ, x)`.
* `SpinGlasses.hasDerivAt_parisiRecursion_path`: the derivative in `ρ`.
* `SpinGlasses.parisiDerivSecondMoment`: the second moment `𝔼 (U p' (Z p)) ^ 2` of the derivative.
* `SpinGlasses.parisiDerivSecondMoment_succ_eq_integral`: the second moments for one more level.
* `SpinGlasses.parisiRecursionMean_heat_sub`: the means of two consecutive levels in the first
  variation differ by a second moment.
* `SpinGlasses.parisiDerivSecondMoment_le_succ`: the second moments are nondecreasing in the level.
* `SpinGlasses.continuous_parisiDerivSecondMoment`: they are continuous, also at variances `0`.
* `SpinGlasses.parisiDerivSecondMoment_comp_add_const`: a shift of the terminal function is a shift
  of the starting point.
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

/-- The function at level `p + 1` of the recursion with `r + 1` levels. -/
local notation "U₊(" f ", " r ", " ζ ", " δ "; " p ")" =>
  parisiRecursion f (r - p) (fun q => ζ (p + 1 + q)) (fun q => δ (p + 1 + q))

/-- The function `U'' + t (U') ^ 2` at a level of the recursion is bounded, uniformly in the
standard deviations. -/
theorem abs_heat_parisiRecursion_le (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (r : ℕ) (ζ δ : ℕ → ℝ)
    (t x : ℝ) : |deriv (deriv (parisiRecursion f r ζ δ)) x +
      t * deriv (parisiRecursion f r ζ δ) x ^ 2| ≤
        D₂ + 2 * D ^ 2 * ∑ p ∈ Finset.range r, |ζ p| + |t| * D ^ 2 := by
  obtain ⟨-, h2, -, h4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ r ζ δ
  refine (abs_add_le _ _).trans (add_le_add (h4 x) ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (h2 x) 2) (abs_nonneg t)

/-- **The mean of `U'' + t (U') ^ 2` does not change if one level with the weight `t` is added:**
for the level before `U`, the function `W'' + ζ 0 (W') ^ 2` is the tilted mean of
`U'' + ζ 0 (U') ^ 2`. -/
theorem parisiRecursion_succ_heat (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (r : ℕ) (ζ δ : ℕ → ℝ)
    (x : ℝ) : deriv (deriv (parisiRecursion f (r + 1) ζ δ)) x +
        ζ 0 * deriv (parisiRecursion f (r + 1) ζ δ) x ^ 2 =
      parisiRecursionMean (parisiRecursion f r (fun p => ζ (p + 1)) fun p => δ (p + 1))
        (fun z => deriv (deriv (parisiRecursion f r (fun p => ζ (p + 1)) fun p => δ (p + 1))) z +
          ζ 0 * deriv (parisiRecursion f r (fun p => ζ (p + 1)) fun p => δ (p + 1)) z ^ 2)
            1 ζ δ x := by
  obtain ⟨h1, h2, h3, h4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ r
    (fun p => ζ (p + 1)) fun p => δ (p + 1)
  have hL := h1.lipschitzWith_of_abs_deriv_le h2
  exact deriv_deriv_logMeanExp_comp_add h1 h2 h3 h4 (by fun_prop)
    (fun _ x => hL.integrable_comp_add_mul_gaussianReal x (δ 0))
    (fun x => hL.integrable_exp_mul_gaussianReal (m := 0) (v := 1) (ζ 0) x (δ 0)) x

/-- One step of the sum in the first variation: the tilted mean over the first level of the sum for
the last `r` levels and of the new term is the sum for `r + 1` levels. -/
private theorem integral_tilted_sum_parisiRecursionMean (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (r : ℕ) (ζ δ c : ℕ → ℝ) (x : ℝ) :
    ∫ y, (∑ p ∈ Finset.range r, c (p + 1) *
        parisiRecursionMean U₊(f, r, ζ, δ; p) (fun z =>
          deriv (deriv U₊(f, r, ζ, δ; p)) z +
            ζ (p + 1) * deriv U₊(f, r, ζ, δ; p) z ^ 2)
              p (fun p => ζ (p + 1)) (fun p => δ (p + 1)) (x + δ 0 * y) +
        c 0 * (deriv (deriv (parisiRecursion f r (fun p => ζ (p + 1)) fun p => δ (p + 1)))
            (x + δ 0 * y) + ζ 0 * deriv (parisiRecursion f r (fun p => ζ (p + 1))
              fun p => δ (p + 1)) (x + δ 0 * y) ^ 2))
        ∂(gaussianReal 0 1).tilted (fun y => ζ 0 *
          parisiRecursion f r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) (x + δ 0 * y)) =
      ∑ p ∈ Finset.range (r + 1), c p * parisiRecursionMean U(f, r + 1, ζ, δ; p) (fun z =>
        deriv (deriv U(f, r + 1, ζ, δ; p)) z + ζ p * deriv U(f, r + 1, ζ, δ; p) z ^ 2) p ζ δ x := by
  have hL := hf.lipschitzWith_of_abs_deriv_le hD
  have hm := hL.continuous.measurable
  have hO := hL.isBigO_one_add_abs
  have hA : ∀ (g : ℝ → ℝ) (t : ℝ), Measurable fun z => deriv (deriv g) z + t * deriv g z ^ 2 :=
    fun g t => (measurable_deriv _).add (((measurable_deriv _).pow_const 2).const_mul t)
  have hlev : ∀ p < r, parisiRecursion U₊(f, r, ζ, δ; p) p (fun p => ζ (p + 1))
      (fun p => δ (p + 1)) = parisiRecursion f r (fun p => ζ (p + 1)) fun p => δ (p + 1) :=
    fun p hp => by
      have h := parisiRecursion_add_levels f (r - p) p (fun p => ζ (p + 1)) fun p => δ (p + 1)
      rw [Nat.add_sub_cancel' hp.le] at h
      simpa only [Nat.add_right_comm p _ 1] using h.symm
  have h1 : ∀ p ∈ Finset.range r, Integrable (fun y => c (p + 1) *
      parisiRecursionMean U₊(f, r, ζ, δ; p) (fun z =>
        deriv (deriv U₊(f, r, ζ, δ; p)) z +
          ζ (p + 1) * deriv U₊(f, r, ζ, δ; p) z ^ 2)
            p (fun p => ζ (p + 1)) (fun p => δ (p + 1)) (x + δ 0 * y))
      ((gaussianReal 0 1).tilted fun y => ζ 0 *
        parisiRecursion f r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) (x + δ 0 * y)) :=
    fun p hp => by
      rw [← hlev p (Finset.mem_range.1 hp)]
      exact (integrable_parisiRecursionMean (measurable_parisiRecursion hm _ _ _)
        (isBigO_parisiRecursion hm hO _ _ _) (hA _ _)
        (abs_heat_parisiRecursion_le hf hD hf' hD₂ _ _ _ _) p _ _ _ x _).const_mul _
  have h2 := integrable_parisiRecursionMean (measurable_parisiRecursion hm r (fun p => ζ (p + 1))
    fun p => δ (p + 1)) (isBigO_parisiRecursion hm hO r (fun p => ζ (p + 1)) fun p => δ (p + 1))
    (hA (parisiRecursion f r _ _) (ζ 0)) (abs_heat_parisiRecursion_le hf hD hf' hD₂ r
      (fun p => ζ (p + 1)) (fun p => δ (p + 1)) (ζ 0)) 0 ζ δ (ζ 0) x (δ 0)
  simp only [parisiRecursionMean_zero, parisiRecursion_zero] at h2
  rw [integral_add (integrable_finsetSum _ h1) (h2.const_mul (c 0)),
    integral_finsetSum _ h1, integral_const_mul,
    Finset.sum_range_succ']
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p hp => ?_) (congrArg (c 0 * ·) ?_)
  · simp only [integral_const_mul, parisiRecursionMean_succ, Nat.add_sub_add_right,
      hlev p (Finset.mem_range.1 hp)]
  · simp only [Nat.sub_zero, zero_add, parisiRecursionMean_zero]
    exact (parisiRecursion_succ_heat hf hD hf' hD₂ r ζ δ x).symm

/-- **The joint derivative of the recursion** in a parameter `ρ` of the standard deviations and in
the starting point `x`, on an open set `J` of parameters. The derivative in `ρ` is
`∑ p, δ p δ p' ⟨U p'' + ζ p (U p') ^ 2⟩`, with the mean over the first `p` levels of the chain. -/
theorem hasFDerivAt_parisiRecursion_path (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) {J : Set ℝ}
    (hJ : IsOpen J) : ∀ {r : ℕ} (ζ : ℕ → ℝ) {δ δ' : ℕ → ℝ → ℝ},
      (∀ p < r, ∀ ρ ∈ J, HasDerivAt (δ p) (δ' p ρ) ρ) → (∀ p < r, ContinuousOn (δ' p) J) →
      ∀ ρ ∈ J, ∀ x, HasFDerivAt (fun z : ℝ × ℝ => parisiRecursion f r ζ (fun p => δ p z.1) z.2)
        ((∑ p ∈ Finset.range r, δ p ρ * δ' p ρ *
          parisiRecursionMean U(f, r, ζ, (fun p => δ p ρ); p) (fun z =>
            deriv (deriv U(f, r, ζ, (fun p => δ p ρ); p)) z +
              ζ p * deriv U(f, r, ζ, (fun p => δ p ρ); p) z ^ 2) p ζ (fun p => δ p ρ) x) •
          .fst ℝ ℝ ℝ + deriv (parisiRecursion f r ζ fun p => δ p ρ) x • .snd ℝ ℝ ℝ) (ρ, x)
  | 0, ζ, δ, δ', _, _, ρ, _, x => by
    refine ((hf x).hasDerivAt.comp_hasFDerivAt (ρ, x) (hasFDerivAt_snd (𝕜 := ℝ))).congr_fderiv ?_
    simp [parisiRecursion_zero]
  | r + 1, ζ, δ, δ', hδ, hδ', ρ, hρ, x => by
    have hb := fun ρ => parisiRecursion_derivative_bounds hf hD hf' hD₂ r (fun p => ζ (p + 1))
      fun p => δ (p + 1) ρ
    have ih := hasFDerivAt_parisiRecursion_path hf hD hf' hD₂ hJ (r := r) (fun p => ζ (p + 1))
      (δ := fun p => δ (p + 1)) (δ' := fun p => δ' (p + 1))
      (fun p hp => hδ _ (Nat.succ_lt_succ hp)) fun p hp => hδ' _ (Nat.succ_lt_succ hp)
    simp only [Nat.add_right_comm _ _ 1] at ih
    have hc : ∀ p < r + 1, ContinuousOn (fun ρ => δ p ρ * δ' p ρ) J := fun p hp =>
      (HasDerivAt.continuousOn (hδ p hp)).mul (hδ' p hp)
    -- the derivative in `ρ` at the next level is bounded near `ρ`
    set B : ℕ → ℝ := fun p => D₂ + 2 * D ^ 2 * ∑ q ∈ Finset.range (r - p), |ζ (p + 1 + q)|
       + |ζ (p + 1)| * D ^ 2
    have hM : ∀ᶠ ρ' in 𝓝 ρ, ∀ z, |∑ p ∈ Finset.range r, δ (p + 1) ρ' * δ' (p + 1) ρ' *
        parisiRecursionMean U₊(f, r, ζ, (fun p => δ p ρ'); p) (fun z =>
          deriv (deriv U₊(f, r, ζ, (fun p => δ p ρ'); p)) z +
            ζ (p + 1) * deriv U₊(f, r, ζ, (fun p => δ p ρ'); p) z ^ 2)
              p (fun p => ζ (p + 1)) (fun p => δ (p + 1) ρ') z| ≤
        ∑ p ∈ Finset.range r, |δ (p + 1) ρ * δ' (p + 1) ρ| * B p + 1 := by
      have hcont : ContinuousAt (fun ρ => ∑ p ∈ Finset.range r,
          |δ (p + 1) ρ * δ' (p + 1) ρ| * B p) ρ :=
        tendsto_finsetSum _ fun p hp => (((hc _ (Nat.succ_lt_succ (Finset.mem_range.1 hp))
          ).continuousAt (hJ.mem_nhds hρ)).abs.mul_const _)
      filter_upwards [hcont.eventually_lt_const (lt_add_one _)] with ρ' hρ' z
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun p _ => ?_)
        hρ'.le)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_parisiRecursionMean_le _
        (abs_heat_parisiRecursion_le hf hD hf' hD₂ _ _ _ _) _ _ _ z) (abs_nonneg _)
    have h := hasFDerivAt_logMeanExp_gaussianReal_path
      (U := fun ρ => parisiRecursion f r (fun p => ζ (p + 1)) fun p => δ (p + 1) ρ)
      (δ := δ 0) (δ' := δ' 0) (r₀ := ρ) ((hJ.eventually_mem hρ).mono fun ρ hρ x => ih ρ hρ x)
      hM (.of_forall fun ρ => (hb ρ).2.1) (hb ρ).2.2.1 (hb ρ).2.2.2
      ((hJ.eventually_mem hρ).mono fun ρ hρ => hδ 0 r.succ_pos ρ hρ)
      ((hδ' 0 r.succ_pos).continuousAt (hJ.mem_nhds hρ)) (ζ 0) x
    have hL := (hb ρ).1.lipschitzWith_of_abs_deriv_le (hb ρ).2.1
    have e := (hasDerivAt_logMeanExp_comp_add (t := ζ 0) (μ := gaussianReal 0 1)
      (Z := fun y => δ 0 ρ * y) (x := x) (hb ρ).1 (hb ρ).2.1 (by fun_prop)
      (fun _ => hL.integrable_comp_add_mul_gaussianReal x (δ 0 ρ))
      (hL.integrable_exp_mul_gaussianReal (m := 0) (v := 1) (ζ 0) x (δ 0 ρ))).deriv
    exact h.congr_fderiv (congrArg₂ (fun a b : ℝ => a • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b • ContinuousLinearMap.snd ℝ ℝ ℝ) (integral_tilted_sum_parisiRecursionMean hf hD hf' hD₂ r ζ
        (fun p => δ p ρ) (fun p => δ p ρ * δ' p ρ) x) e.symm)

/-- **The first variation of the recursion in the variances:** the derivative in a parameter `ρ` of
the standard deviations is `∑ p, δ p δ p' ⟨U p'' + ζ p (U p') ^ 2⟩`, where `U p` is the function at
level `p` and the mean is taken over the first `p` levels of the chain. -/
theorem hasDerivAt_parisiRecursion_path (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) {J : Set ℝ}
    (hJ : IsOpen J) {r : ℕ} (ζ : ℕ → ℝ) {δ δ' : ℕ → ℝ → ℝ}
    (hδ : ∀ p < r, ∀ ρ ∈ J, HasDerivAt (δ p) (δ' p ρ) ρ) (hδ' : ∀ p < r, ContinuousOn (δ' p) J)
    {ρ : ℝ} (hρ : ρ ∈ J) (x : ℝ) :
    HasDerivAt (fun ρ => parisiRecursion f r ζ (fun p => δ p ρ) x)
      (∑ p ∈ Finset.range r, δ p ρ * δ' p ρ *
        parisiRecursionMean U(f, r, ζ, (fun p => δ p ρ); p) (fun z =>
          deriv (deriv U(f, r, ζ, (fun p => δ p ρ); p)) z +
            ζ p * deriv U(f, r, ζ, (fun p => δ p ρ); p) z ^ 2) p ζ (fun p => δ p ρ) x) ρ := by
  have hp : HasDerivAt (fun r : ℝ => (r, x)) (1, 0) ρ :=
    (hasDerivAt_id ρ).prodMk (hasDerivAt_const ρ x)
  refine ((hasFDerivAt_parisiRecursion_path hf hD hf' hD₂ hJ ζ hδ hδ' ρ hρ x).comp_hasDerivAt
    (f := fun r : ℝ => (r, x)) ρ hp).congr_deriv ?_
  simp

/-! ### The second moments of the derivatives -/

/-- **The second moment `𝔼 (U p' (Z p)) ^ 2` of the derivative at level `p`,** for the recursion
with `r` levels and the chain that starts at `x`. -/
noncomputable def parisiDerivSecondMoment (f : ℝ → ℝ) (r : ℕ) (ζ δ : ℕ → ℝ) (p : ℕ) (x : ℝ) : ℝ :=
  parisiRecursionMean U(f, r, ζ, δ; p) (fun z => deriv U(f, r, ζ, δ; p) z ^ 2) p ζ δ x

theorem parisiDerivSecondMoment_def (f : ℝ → ℝ) (r : ℕ) (ζ δ : ℕ → ℝ) (p : ℕ) (x : ℝ) :
    parisiDerivSecondMoment f r ζ δ p x = parisiRecursionMean U(f, r, ζ, δ; p)
      (fun z => deriv U(f, r, ζ, δ; p) z ^ 2) p ζ δ x := rfl

/-- The second moments of the derivative are measurable in the starting point. -/
theorem measurable_parisiDerivSecondMoment (hf : Measurable f) (r : ℕ) (ζ δ : ℕ → ℝ) (p : ℕ) :
    Measurable (parisiDerivSecondMoment f r ζ δ p) :=
  measurable_parisiRecursionMean (measurable_parisiRecursion hf _ _ _)
    ((measurable_deriv _).pow_const 2) _ _ _

/-- The second moment at the level `0` is the square of the derivative of the recursion. -/
theorem parisiDerivSecondMoment_zero (f : ℝ → ℝ) (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ) :
    parisiDerivSecondMoment f r ζ δ 0 x = deriv (parisiRecursion f r ζ δ) x ^ 2 := by
  simp only [parisiDerivSecondMoment_def, parisiRecursionMean_zero, Nat.sub_zero, zero_add]

/-- **The second moments for one more level** are the tilted means of the second moments. -/
theorem parisiDerivSecondMoment_succ_eq_integral (f : ℝ → ℝ) {r p : ℕ} (hp : p ≤ r)
    (ζ δ : ℕ → ℝ) (x : ℝ) : parisiDerivSecondMoment f (r + 1) ζ δ (p + 1) x =
      ∫ z, parisiDerivSecondMoment f r (fun q => ζ (q + 1)) (fun q => δ (q + 1)) p (x + δ 0 * z)
        ∂(gaussianReal 0 1).tilted fun z =>
          ζ 0 * parisiRecursion f r (fun q => ζ (q + 1)) (fun q => δ (q + 1)) (x + δ 0 * z) := by
  have h := parisiRecursion_add_levels f (r - p) p (fun q => ζ (q + 1)) fun q => δ (q + 1)
  rw [Nat.add_sub_cancel' hp] at h
  simp only [parisiDerivSecondMoment_def, parisiRecursionMean_succ, Nat.add_sub_add_right,
    add_right_comm p 1, h]

/-- A first level with the variance `0` only shifts the index of the second moments. -/
theorem parisiDerivSecondMoment_succ_of_eq_zero (f : ℝ → ℝ) (r : ℕ) (ζ : ℕ → ℝ) {δ : ℕ → ℝ}
    (h : δ 0 = 0) (p : ℕ) : parisiDerivSecondMoment f (r + 1) ζ δ (p + 1) =
      parisiDerivSecondMoment f r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) p := funext fun x => by
  rw [parisiDerivSecondMoment_def, parisiDerivSecondMoment_def,
    parisiRecursionMean_succ_of_eq_zero _ _ _ _ h]
  simp only [Nat.add_sub_add_right, add_right_comm]

/-- The derivative at level `p` is the mean of `f'` over the last `r - p` levels, so the second
moment of this mean is the second moment of the derivative. -/
theorem parisiRecursionMean_sq_deriv_eq_parisiDerivSecondMoment {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) {D : ℝ} (hD : ∀ x, |deriv f x| ≤ D) (r : ℕ) (ζ δ : ℕ → ℝ) (p : ℕ)
    (x : ℝ) :
    parisiRecursionMean (parisiRecursion f (r - p) (fun q => ζ (p + q)) fun q => δ (p + q))
        (fun z => parisiRecursionMean f (deriv f) (r - p) (fun q => ζ (p + q))
          (fun q => δ (p + q)) z ^ 2) p ζ δ x = parisiDerivSecondMoment f r ζ δ p x := by
  obtain ⟨-, -, h⟩ := deriv_parisiRecursion hf hD (r - p) (fun q => ζ (p + q))
    fun q => δ (p + q)
  simp only [parisiDerivSecondMoment_def, h]

/-- The function at level `p` is one step of the function at level `p + 1`. -/
theorem parisiRecursion_level_eq (f : ℝ → ℝ) {r p : ℕ} (hp : p < r) (ζ δ : ℕ → ℝ) :
    U(f, r, ζ, δ; p) =
      parisiRecursion U(f, r, ζ, δ; p + 1) 1 (fun q => ζ (p + q)) (fun q => δ (p + q)) := by
  rw [show r - p = 1 + (r - (p + 1)) by omega, parisiRecursion_add_levels]
  simp only [add_assoc]

/-- The mean up to level `p + 1` is the mean up to level `p` of the mean over one more level. -/
theorem parisiRecursionMean_level_succ (f A : ℝ → ℝ) {r p : ℕ} (hp : p < r) (ζ δ : ℕ → ℝ) :
    parisiRecursionMean U(f, r, ζ, δ; p + 1) A (p + 1) ζ δ =
      parisiRecursionMean U(f, r, ζ, δ; p) (parisiRecursionMean U(f, r, ζ, δ; p + 1) A 1
        (fun q => ζ (p + q)) fun q => δ (p + q)) p ζ δ := by
  rw [parisiRecursionMean_add_levels, ← parisiRecursion_level_eq f hp]

/-- **The switch between two levels:** the means of `U p'' + ζ p (U p') ^ 2` at the levels `p` and
`p + 1` differ by `(ζ (p + 1) - ζ p) 𝔼 (U (p + 1)' (Z (p + 1))) ^ 2`. -/
theorem parisiRecursionMean_heat_sub (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) {r p : ℕ} (hp : p < r)
    (ζ δ : ℕ → ℝ) (x : ℝ) :
    parisiRecursionMean U(f, r, ζ, δ; p + 1) (fun z => deriv (deriv U(f, r, ζ, δ; p + 1)) z +
        ζ (p + 1) * deriv U(f, r, ζ, δ; p + 1) z ^ 2) (p + 1) ζ δ x -
      parisiRecursionMean U(f, r, ζ, δ; p) (fun z => deriv (deriv U(f, r, ζ, δ; p)) z +
        ζ p * deriv U(f, r, ζ, δ; p) z ^ 2) p ζ δ x =
      (ζ (p + 1) - ζ p) * parisiDerivSecondMoment f r ζ δ (p + 1) x := by
  have hL := hf.lipschitzWith_of_abs_deriv_le hD
  have hm := hL.continuous.measurable
  obtain ⟨h1, h2, h3, h4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ (r - (p + 1))
    (fun q => ζ (p + 1 + q)) fun q => δ (p + 1 + q)
  -- the mean at the level `p`, expressed at the level `p + 1`
  have e : parisiRecursionMean U(f, r, ζ, δ; p) (fun z => deriv (deriv U(f, r, ζ, δ; p)) z +
        ζ p * deriv U(f, r, ζ, δ; p) z ^ 2) p ζ δ x =
      parisiRecursionMean U(f, r, ζ, δ; p + 1) (fun z => deriv (deriv U(f, r, ζ, δ; p + 1)) z +
        ζ p * deriv U(f, r, ζ, δ; p + 1) z ^ 2) (p + 1) ζ δ x := by
    rw [parisiRecursionMean_level_succ f _ hp]
    refine congrFun (congrArg (parisiRecursionMean _ · p ζ δ) (funext fun z => ?_)) x
    have h := parisiRecursion_succ_heat h1 h2 h3 h4 0 (fun q => ζ (p + q)) (fun q => δ (p + q)) z
    simp only [zero_add, parisiRecursion_zero, add_zero] at h
    rwa [← parisiRecursion_level_eq f hp] at h
  have hA : ∀ t : ℝ, Measurable fun z => deriv (deriv U(f, r, ζ, δ; p + 1)) z +
      t * deriv U(f, r, ζ, δ; p + 1) z ^ 2 := fun t =>
    (measurable_deriv _).add (((measurable_deriv _).pow_const 2).const_mul t)
  have hlin := parisiRecursionMean_add_const_mul (f := U(f, r, ζ, δ; p + 1))
    (measurable_parisiRecursion hm _ _ _)
    (isBigO_parisiRecursion hm hL.isBigO_one_add_abs _ _ _) (hA (ζ p))
    (abs_heat_parisiRecursion_le hf hD hf' hD₂ (r - (p + 1)) (fun q => ζ (p + 1 + q))
      (fun q => δ (p + 1 + q)) (ζ p)) ((measurable_deriv U(f, r, ζ, δ; p + 1)).pow_const 2)
    (D := D ^ 2) (fun z => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h2 z) 2)
    (ζ (p + 1) - ζ p) (p + 1) ζ δ x
  rw [e, parisiDerivSecondMoment_def, sub_eq_iff_eq_add', ← hlin]
  refine congrFun (congrArg (parisiRecursionMean _ · (p + 1) ζ δ) (funext fun z => ?_)) x
  ring

/-- The last `n` levels can be included in the terminal function. -/
theorem parisiDerivSecondMoment_add_levels (f : ℝ → ℝ) {r p : ℕ} (hp : p ≤ r) (n : ℕ)
    (ζ δ : ℕ → ℝ) : parisiDerivSecondMoment f (r + n) ζ δ p =
      parisiDerivSecondMoment (parisiRecursion f n (fun q => ζ (r + q)) fun q => δ (r + q))
        r ζ δ p := by
  have e : U(f, r + n, ζ, δ; p) =
      U(parisiRecursion f n (fun q => ζ (r + q)) fun q => δ (r + q), r, ζ, δ; p) := by
    rw [show r + n - p = r - p + n by omega, parisiRecursion_add_levels]
    simp only [show ∀ q, p + (r - p + q) = r + q by omega]
  funext x
  rw [parisiDerivSecondMoment_def, parisiDerivSecondMoment_def, e]

/-- The second moments depend only on the first `r` weights and standard deviations. -/
theorem parisiDerivSecondMoment_congr (f : ℝ → ℝ) {r p : ℕ} (hp : p ≤ r) {ζ ζ' δ δ' : ℕ → ℝ}
    (hζ : ∀ q < r, ζ q = ζ' q) (hδ : ∀ q < r, δ q = δ' q) :
    parisiDerivSecondMoment f r ζ δ p = parisiDerivSecondMoment f r ζ' δ' p := by
  have e : U(f, r, ζ, δ; p) = U(f, r, ζ', δ'; p) :=
    parisiRecursion_congr f (fun q hq => hζ _ (by omega)) fun q hq => hδ _ (by omega)
  funext x
  rw [parisiDerivSecondMoment_def, parisiDerivSecondMoment_def, e,
    parisiRecursionMean_congr _ _ (fun q hq => hζ _ (by omega)) fun q hq => hδ _ (by omega)]

/-- A constant in the terminal function does not change the second moments. -/
theorem parisiDerivSecondMoment_add_const (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (c : ℝ) (r : ℕ) (ζ δ : ℕ → ℝ) (p : ℕ) :
    parisiDerivSecondMoment (fun x => f x + c) r ζ δ p = parisiDerivSecondMoment f r ζ δ p := by
  have e : U(fun x => f x + c, r, ζ, δ; p) = fun x => U(f, r, ζ, δ; p) x + c :=
    funext fun x => parisiRecursion_add_const hf hO c _ _ _ x
  funext x
  rw [parisiDerivSecondMoment_def, parisiDerivSecondMoment_def, e,
    parisiRecursionMean_terminal_add_const (measurable_parisiRecursion hf _ _ _)
      (isBigO_parisiRecursion hf hO _ _ _)]
  simp only [deriv_add_const]

theorem parisiDerivSecondMoment_nonneg (f : ℝ → ℝ) (r : ℕ) (ζ δ : ℕ → ℝ) (p : ℕ) (x : ℝ) :
    0 ≤ parisiDerivSecondMoment f r ζ δ p x :=
  parisiRecursionMean_nonneg _ (fun _ => sq_nonneg _) _ _ _ _

/-- The second moments of the derivatives are at most `D ^ 2` if `|f'| ≤ D`. -/
theorem parisiDerivSecondMoment_le (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D) (r : ℕ)
    (ζ δ : ℕ → ℝ) (p : ℕ) (x : ℝ) : parisiDerivSecondMoment f r ζ δ p x ≤ D ^ 2 :=
  (le_abs_self _).trans (abs_parisiRecursionMean_le _ (fun z => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((deriv_parisiRecursion hf hD _ _ _).2.1 z) 2) _ _ _ _)

/-- **The second moments of the derivatives are nondecreasing in the level,** because the
derivatives are a martingale along the chain. -/
theorem parisiDerivSecondMoment_le_succ (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    {r p : ℕ} (hp : p < r) (ζ δ : ℕ → ℝ) (x : ℝ) :
    parisiDerivSecondMoment f r ζ δ p x ≤ parisiDerivSecondMoment f r ζ δ (p + 1) x := by
  have hL := hf.lipschitzWith_of_abs_deriv_le hD
  have hm := hL.continuous.measurable
  have hsq : ∀ {g : ℝ → ℝ}, (∀ z, |g z| ≤ D) → ∀ z, |g z ^ 2| ≤ D ^ 2 := fun h z => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h z) 2
  obtain ⟨h1, h2, -⟩ := deriv_parisiRecursion hf hD (r - (p + 1)) (fun q => ζ (p + 1 + q))
    fun q => δ (p + 1 + q)
  have hmU := fun n ζ δ => measurable_parisiRecursion hm n ζ δ
  have hOU := fun n ζ δ => isBigO_parisiRecursion hm hL.isBigO_one_add_abs n ζ δ
  have h2' := hsq h2
  rw [parisiDerivSecondMoment_def, parisiDerivSecondMoment_def,
    parisiRecursionMean_level_succ f _ hp]
  refine parisiRecursionMean_mono (hmU _ _ _) (hOU _ _ _) ((measurable_deriv _).pow_const 2)
    (hsq (deriv_parisiRecursion hf hD _ _ _).2.1)
    (measurable_parisiRecursionMean (hmU _ _ _) ((measurable_deriv _).pow_const 2) _ _ _)
    (abs_parisiRecursionMean_le _ h2' _ _ _) (fun z => ?_) p ζ δ x
  rw [parisiRecursion_level_eq f hp ζ δ, (deriv_parisiRecursion h1 h2 1 _ _).2.2]
  exact sq_parisiRecursionMean_le (hmU _ _ _) (hOU _ _ _) (measurable_deriv _) h2 1 _ _ z

/-- **The second moments of the derivatives are continuous** in the standard deviations, which may
be `0`, and in the starting point of the chain. -/
theorem continuous_parisiDerivSecondMoment {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Continuous (deriv f)) (r : ℕ) (ζ : ℕ → ℝ) {δ : P → ℕ → ℝ} (hδ : Continuous δ) (p : ℕ)
    {x : P → ℝ} (hx : Continuous x) :
    Continuous fun a => parisiDerivSecondMoment f r ζ (δ a) p (x a) := by
  have hL := hf.lipschitzWith_of_abs_deriv_le hD
  have hder := fun a => deriv_parisiRecursion hf hD (r - p) (fun q => ζ (p + q))
    fun q => δ a (p + q)
  have hδp : Continuous fun a q => δ a (p + q) := by fun_prop
  have h1 : Continuous fun z : P × ℝ => parisiRecursion f (r - p) (fun q => ζ (p + q))
      (fun q => δ z.1 (p + q)) z.2 :=
    continuous_parisiRecursion (F := fun _ => f) (hL.continuous.comp continuous_snd)
      (fun _ => hL) (r - p) _ hδp
  have h2 : Continuous fun z : P × ℝ => deriv (parisiRecursion f (r - p) (fun q => ζ (p + q))
      fun q => δ z.1 (p + q)) z.2 := by
    simp only [fun a => (hder a).2.2]
    exact continuous_parisiRecursionMean (F := fun _ => f) (G := fun _ => deriv f)
      (hL.continuous.comp continuous_snd) (fun _ => hL) (hf'.comp continuous_snd) (fun _ => hD)
      (r - p) _ hδp
  exact (continuous_parisiRecursionMean (C := D ^ 2)
    (F := fun a => parisiRecursion f (r - p) (fun q => ζ (p + q)) fun q => δ a (p + q))
    (G := fun a z => deriv (parisiRecursion f (r - p) (fun q => ζ (p + q))
      fun q => δ a (p + q)) z ^ 2) h1
    (fun a => lipschitzWith_parisiRecursion hL _ _ _) (h2.pow 2)
    (fun a z => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((hder a).2.1 z) 2) p ζ
      hδ).comp (continuous_id.prodMk hx)

/-! ### Shifting the starting point -/

/-- **A shift of the terminal function is a shift of the starting point.** -/
theorem parisiRecursion_comp_add_const (f : ℝ → ℝ) (e : ℝ) :
    ∀ (r : ℕ) (ζ δ : ℕ → ℝ),
      parisiRecursion (fun x => f (x + e)) r ζ δ = fun x => parisiRecursion f r ζ δ (x + e)
  | 0, _, _ => rfl
  | r + 1, ζ, δ => funext fun x => by
    simp only [parisiRecursion_succ, parisiRecursion_comp_add_const f e r, add_right_comm]

/-- A shift of both functions is a shift of the starting point of the tilted mean. -/
theorem parisiRecursionMean_comp_add_const (f A : ℝ → ℝ) (e : ℝ) :
    ∀ (r : ℕ) (ζ δ : ℕ → ℝ), parisiRecursionMean (fun x => f (x + e)) (fun x => A (x + e)) r ζ δ =
      fun x => parisiRecursionMean f A r ζ δ (x + e)
  | 0, _, _ => rfl
  | r + 1, ζ, δ => funext fun x => by
    simp only [parisiRecursionMean_succ, parisiRecursionMean_comp_add_const f A e r,
      parisiRecursion_comp_add_const, add_right_comm]

/-- The second moments of the derivatives for a shifted terminal function. -/
theorem parisiDerivSecondMoment_comp_add_const (f : ℝ → ℝ) (e : ℝ) (r : ℕ) (ζ δ : ℕ → ℝ)
    (p : ℕ) (x : ℝ) : parisiDerivSecondMoment (fun x => f (x + e)) r ζ δ p x =
      parisiDerivSecondMoment f r ζ δ p (x + e) := by
  simp only [parisiDerivSecondMoment_def, parisiRecursion_comp_add_const, deriv_comp_add_const]
  exact congrFun (parisiRecursionMean_comp_add_const _ (fun z => deriv _ z ^ 2) e p ζ δ) x

/-- **An affine term in the terminal function shifts the second moments.** Let `M` be the mean of
`A(Z r)` over the last `r - p` levels, for the terminal function `f x + (a x + c)`. The mean of
`M ^ 2` over the first `p` levels is the one for `f` with the starting point
`x + a ∑ q < r, ζ q * δ q ^ 2`. -/
theorem parisiRecursionMean_sq_parisiRecursionMean_add_affine {f : ℝ → ℝ} (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (A : ℝ → ℝ) (a c : ℝ) {r p : ℕ} (hp : p ≤ r) (ζ δ : ℕ → ℝ)
    (x : ℝ) :
    parisiRecursionMean U((fun x => f x + (a * x + c)), r, ζ, δ; p)
        (fun z => parisiRecursionMean (fun x => f x + (a * x + c)) A (r - p) (fun q => ζ (p + q))
          (fun q => δ (p + q)) z ^ 2) p ζ δ x =
      parisiRecursionMean U(f, r, ζ, δ; p) (fun z => parisiRecursionMean f A (r - p)
        (fun q => ζ (p + q)) (fun q => δ (p + q)) z ^ 2) p ζ δ
          (x + a * ∑ q ∈ Finset.range r, ζ q * δ q ^ 2) := by
  have hS := Finset.sum_range_add (fun q => ζ q * δ q ^ 2) p (r - p)
  rw [Nat.add_sub_cancel' hp] at hS
  simp only [parisiRecursionMean_terminal_add_affine hf hO]
  set S := ∑ q ∈ Finset.range (r - p), ζ (p + q) * δ (p + q) ^ 2
  have h1 : U((fun x => f x + (a * x + c)), r, ζ, δ; p) = fun z =>
      U(f, r, ζ, δ; p) (z + a * S) + (a * (z + a * S) + (c - a ^ 2 * S / 2)) := funext fun z => by
    rw [parisiRecursion_add_affine hf hO]
    ring
  rw [h1, parisiRecursionMean_comp_add_const
    (fun z => U(f, r, ζ, δ; p) z + (a * z + (c - a ^ 2 * S / 2)))
    (fun z => parisiRecursionMean f A (r - p) (fun q => ζ (p + q)) (fun q => δ (p + q)) z ^ 2)]
  beta_reduce
  rw [parisiRecursionMean_terminal_add_affine (measurable_parisiRecursion hf _ _ _)
    (isBigO_parisiRecursion hf hO _ _ _), hS]
  ring_nf

end SpinGlasses
