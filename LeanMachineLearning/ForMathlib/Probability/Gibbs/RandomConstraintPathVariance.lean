/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogSmoothing
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.RandomConstraintPathDerivative
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianLogMeanExp
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianMomentBound
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExpIntegrable
public import LeanMachineLearning.ForMathlib.Probability.Moments.Variance

/-!
# The free energy with random constraints as a function of the variances

The constraint `k` is `u k (√a ∑ i, g k i * X i x + √b v k + √w ξ k)`, and the state has the
Gaussian field `√s ∑ i, g₀ i * X i x`. The variables `g, v, g₀` are the disorder, and `ξ k` is
averaged inside the partition function. When the variances move with a parameter `t`, the derivative
of the free energy is a combination of `a'/2`, `b'/2`, `w'/2` and `s'/2`. With
`S₁₁ = ∑ k, ⟨u k'' + (u k')²⟩_ξ`, `S₁₂ = ∑ k, ⟨u k'⟩_ξ ⟨u k'⟩_ξ` (two replicas),
`R₁₁ = ∑ i, (X i)²` and `R₁₂ = ∑ i, X i X i` (two replicas), the derivative is

`(b' + w')/2 𝔼⟨S₁₁⟩ + a'/2 (𝔼⟨S₁₁ R₁₁⟩ - 𝔼⟨S₁₂ R₁₂⟩) - b'/2 𝔼⟨S₁₂⟩ + s'/2 (𝔼⟨R₁₁⟩ - 𝔼⟨R₁₂⟩)`.

The variable `ξ` has no term with two replicas, because its average is inside the partition
function. A variance may also vanish near `t`.

## Main results

* `ProbabilityTheory.exists_hasDerivAt_sqrt_mul_eq`: the square root of a variance.
* `ProbabilityTheory.hasDerivAt_integral_log_integral_exp_variances`: the derivative.
* `ProbabilityTheory.hasDerivAt_integral_log_integral_exp_sum_rule`: the derivative on an
  interpolation path, where `a' = -1/n` and `b' + w' = ρ`. It is `s' (ρ - b') / 2`, plus the product
  error `(S₁₂/n - s') (R₁₂/n - b') / 2`, plus terms with `R₁₁/n - ρ`.
-/

@[expose] public section

open MeasureTheory Filter Topology Function

namespace ProbabilityTheory

/-- The square root of a differentiable variance, which is positive or vanishes near `t`, has a
continuous derivative near `t`. The product with the square root is half of the derivative of the
variance, also if the variance vanishes. -/
theorem exists_hasDerivAt_sqrt_mul_eq {a a' : ℝ → ℝ} {t : ℝ}
    (h0 : 0 < a t ∨ ∀ᶠ r in 𝓝 t, a r = 0)
    (ha : ∀ᶠ r in 𝓝 t, HasDerivAt a (a' r) r ∧ ContinuousAt a' r) :
    ∃ d : ℝ → ℝ, (∀ᶠ r in 𝓝 t, HasDerivAt (fun r => √(a r)) (d r) r ∧ ContinuousAt d r) ∧
      d t * √(a t) = a' t / 2 := by
  rcases h0 with h0 | h0
  · refine ⟨fun r => a' r / (2 * √(a r)), ?_, ?_⟩
    · filter_upwards [ha, ha.self_of_nhds.1.continuousAt.eventually_const_lt h0] with r h h'
      have h1 : 2 * √(a r) ≠ 0 := (mul_pos two_pos (Real.sqrt_pos.2 h')).ne'
      exact ⟨h.1.sqrt h'.ne', h.2.div (h.1.continuousAt.sqrt.const_mul 2) h1⟩
    · have := (Real.sqrt_pos.2 h0).ne'
      field_simp
  · refine ⟨fun _ => 0, h0.eventually_nhds.mono fun r h => ⟨?_, continuousAt_const⟩, ?_⟩
    · exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq (h.mono fun q hq => by
        simp only [hq, Real.sqrt_zero])
    · rw [zero_mul, ha.self_of_nhds.1.unique
        ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h0), zero_div]


section Potential

variable {u : ℝ → ℝ} {D : ℝ}

/-- A linear lower bound of the potential, by the convexity of the exponential function. -/
private theorem le_log_integral_exp_smoothed {L : NNReal} (hL : LipschitzWith L u) {δ B : ℝ} {y : ℝ}
    (hi : Integrable (fun ξ => Real.exp (u (y + δ * ξ))) (gaussianReal 0 1)) (hD0 : 0 ≤ D)
    (huD : ∀ y, -D * (1 + |y|) ≤ u y) (hδ : |δ| ≤ B) :
    -(D * (1 + B)) * (1 + |y|) ≤
      Real.log (∫ ξ, Real.exp (u (y + δ * ξ)) ∂gaussianReal 0 1) := by
  have hui := hL.integrable_comp_add_mul_gaussianReal y δ
  have h1 : Integrable (fun ξ : ℝ => |ξ|) (gaussianReal 0 1) := IsGaussian.integrable_id.abs
  have h2 := integral_le_logMeanExp hui hi (t := 1) ⟨zero_le_one, le_rfl⟩
  rw [logMeanExp_one] at h2
  refine le_trans ?_ h2
  have h3 : ∫ ξ, -D * (1 + |y| + |δ| * |ξ|) ∂gaussianReal 0 1 ≤
      ∫ ξ, u (y + δ * ξ) ∂gaussianReal 0 1 := by
    refine integral_mono (((integrable_const _).add (h1.const_mul _)).const_mul _) hui
      fun ξ => le_trans ?_ (huD _)
    rw [neg_mul, neg_mul, neg_le_neg_iff, ← abs_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_add_le y (δ * ξ)]) hD0
  refine le_trans ?_ h3
  rw [integral_const_mul, integral_add (integrable_const _) (h1.const_mul _), integral_const,
    integral_const_mul, probReal_univ, one_smul, neg_mul, neg_mul, neg_le_neg_iff, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hD0
  have h4 := mul_le_mul hδ integral_abs_gaussianReal_le_one (by positivity)
    ((abs_nonneg δ).trans hδ)
  nlinarith [abs_nonneg y, (abs_nonneg δ).trans hδ, mul_nonneg ((abs_nonneg δ).trans hδ)
    (abs_nonneg y)]

/-- The potential `W = log 𝔼 exp u (y + δ ξ)`: bounds, and the second derivative. -/
private theorem smoothed_potential_bounds (hu : Differentiable ℝ u)
    (hu' : Differentiable ℝ (deriv u)) (hu0 : ∀ y, u y ≤ 0) (huD : ∀ y, -D * (1 + |y|) ≤ u y)
    (hD : ∀ y, |deriv u y| ≤ D) (hD₂ : ∀ y, |deriv (deriv u) y| ≤ D) {δ B : ℝ} (hδ : |δ| ≤ B)
    {A T : ℝ → ℝ}
    (hA : ∀ y, A y = ∫ ξ, deriv u (y + δ * ξ) ∂(gaussianReal 0 1).tilted fun ξ => u (y + δ * ξ))
    (hT : ∀ y, T y = ∫ ξ, (deriv (deriv u) (y + δ * ξ) + deriv u (y + δ * ξ) ^ 2)
      ∂(gaussianReal 0 1).tilted fun ξ => u (y + δ * ξ)) (y : ℝ) :
    Real.log (∫ ξ, Real.exp (u (y + δ * ξ)) ∂gaussianReal 0 1) ≤ 0 ∧
    -(D * (1 + B)) * (1 + |y|) ≤ Real.log (∫ ξ, Real.exp (u (y + δ * ξ)) ∂gaussianReal 0 1) ∧
    |A y| ≤ D ∧ |T y| ≤ D + D ^ 2 ∧ HasDerivAt A (T y - A y ^ 2) y := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hL := hu.lipschitzWith_of_abs_deriv_le hD
  have hi (y) : Integrable (fun ξ => Real.exp (u (y + δ * ξ))) (gaussianReal 0 1) := by
    simpa only [one_mul] using hL.integrable_exp_mul_gaussianReal 1 y δ
  have hν (y) : IsProbabilityMeasure ((gaussianReal 0 1).tilted fun ξ => u (y + δ * ξ)) :=
    isProbabilityMeasure_tilted (hi y)
  refine ⟨Real.log_nonpos (integral_nonneg fun ξ => (Real.exp_pos _).le) ?_, ?_, ?_, ?_, ?_⟩
  · refine (integral_mono (hi y) (integrable_const 1) fun ξ => Real.exp_le_one_iff.2 (hu0 _)).trans
      (by simp)
  · exact le_log_integral_exp_smoothed hL (hi y) hD0 huD hδ
  · rw [hA]
    simpa using norm_integral_le_of_norm_le_const
      (μ := (gaussianReal 0 1).tilted fun ξ => u (y + δ * ξ))
      (f := fun ξ => deriv u (y + δ * ξ)) (ae_of_all _ fun ξ => hD _)
  · rw [hT]
    simpa using norm_integral_le_of_norm_le_const
      (μ := (gaussianReal 0 1).tilted fun ξ => u (y + δ * ξ))
      (f := fun ξ => deriv (deriv u) (y + δ * ξ) + deriv u (y + δ * ξ) ^ 2)
      (ae_of_all _ fun ξ => abs_deriv_deriv_add_sq_deriv_le hD hD₂ _)
  · have h2 := (hasDerivAt_log_integral_exp_comp_add_gaussianReal hu hu' hu0 hD hD₂ δ y).2.2
    have eA : A = fun y => (∫ ξ, deriv u (y + δ * ξ) * Real.exp (u (y + δ * ξ))
        ∂gaussianReal 0 1) / ∫ ξ, Real.exp (u (y + δ * ξ)) ∂gaussianReal 0 1 := funext fun y => by
      rw [hA, integral_tilted_eq_inv_smul, smul_eq_mul, ← div_eq_inv_mul]
      simp only [smul_eq_mul, mul_comm]
    have eT : T y = (∫ ξ, (deriv (deriv u) (y + δ * ξ) + deriv u (y + δ * ξ) ^ 2) *
        Real.exp (u (y + δ * ξ)) ∂gaussianReal 0 1) /
          ∫ ξ, Real.exp (u (y + δ * ξ)) ∂gaussianReal 0 1 := by
      rw [hT, integral_tilted_eq_inv_smul, smul_eq_mul, ← div_eq_inv_mul]
      simp only [smul_eq_mul, mul_comm]
    rw [eT, eA]
    exact h2

/-- The joint derivative of the potential in the standard deviation and in the argument. -/
private theorem hasFDerivAt_smoothed_potential (hu : Differentiable ℝ u)
    (hu' : Differentiable ℝ (deriv u)) (hD : ∀ y, |deriv u y| ≤ D)
    (hD₂ : ∀ y, |deriv (deriv u) y| ≤ D) {δ δ' : ℝ → ℝ} {r : ℝ}
    (hδ : ∀ᶠ r in 𝓝 r, HasDerivAt δ (δ' r) r) (hδ' : ContinuousAt δ' r) (y : ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ =>
        Real.log (∫ ξ, Real.exp (u (z.2 + δ z.1 * ξ)) ∂gaussianReal 0 1))
      ((δ r * δ' r * ∫ ξ, (deriv (deriv u) (y + δ r * ξ) + deriv u (y + δ r * ξ) ^ 2)
          ∂(gaussianReal 0 1).tilted fun ξ => u (y + δ r * ξ)) • .fst ℝ ℝ ℝ +
        (∫ ξ, deriv u (y + δ r * ξ) ∂(gaussianReal 0 1).tilted fun ξ => u (y + δ r * ξ)) •
          .snd ℝ ℝ ℝ) (r, y) := by
  have h := hasFDerivAt_logMeanExp_gaussianReal_path (U := fun _ => u) (V := fun _ _ => 0) (M := 0)
    (.of_forall fun r y => by
      rw [zero_smul, zero_add]
      exact (hu y).hasDerivAt.comp_hasFDerivAt (r, y) hasFDerivAt_snd)
    (.of_forall fun _ _ => by simp) (.of_forall fun _ => hD) hu' hD₂ hδ hδ' 1 y
  simpa only [logMeanExp_one, one_mul, zero_add, integral_const_mul] using h

end Potential

section Replicas

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- The terms of the derivative, written with two replicas. -/
private theorem replica_form {K ι : Type*} [Fintype K] [Fintype ι] [IsProbabilityMeasure ν]
    {A T : K → X → ℝ} {Y : ι → X → ℝ} {C : ℝ} (hA : ∀ k, Measurable (A k))
    (hT : ∀ k, Measurable (T k)) (hAC : ∀ k x, |A k x| ≤ C) (hTC : ∀ k x, |T k x| ≤ C)
    (hY : ∀ i, MemLp (Y i) 2 ν) (ca cb cw cs : ℝ) :
    (∫ x, ∑ k, cw * T k x ∂ν) + (ca * ∑ k, ∑ i, ((∫ x, T k x * Y i x ^ 2 ∂ν) -
        (∫ x, A k x * Y i x ∂ν) ^ 2) + (cb * ∑ k, ((∫ x, T k x ∂ν) - (∫ x, A k x ∂ν) ^ 2) +
          cs * ∑ i, ((∫ x, Y i x ^ 2 ∂ν) - (∫ x, Y i x ∂ν) ^ 2))) =
      (cb + cw) * (∫ x, ∑ k, T k x ∂ν) + ca * ((∫ x, (∑ k, T k x) * ∑ i, Y i x ^ 2 ∂ν) -
        ∫ z, (∑ k, A k z.1 * A k z.2) * ∑ i, Y i z.1 * Y i z.2 ∂ν.prod ν) -
      cb * (∫ z, ∑ k, A k z.1 * A k z.2 ∂ν.prod ν) +
      cs * ((∫ x, ∑ i, Y i x ^ 2 ∂ν) - ∫ z, ∑ i, Y i z.1 * Y i z.2 ∂ν.prod ν) := by
  have iY (i) : Integrable (Y i) ν := (hY i).integrable one_le_two
  have iY2 (i) : Integrable (fun x => Y i x ^ 2) ν := (hY i).integrable_sq
  have iA (k) : Integrable (A k) ν :=
    .of_bound (hA k).aestronglyMeasurable C (ae_of_all _ (hAC k))
  have iT (k) : Integrable (T k) ν :=
    .of_bound (hT k).aestronglyMeasurable C (ae_of_all _ (hTC k))
  have iAY (k i) : Integrable (fun x => A k x * Y i x) ν :=
    (iY i).bdd_mul (hA k).aestronglyMeasurable (ae_of_all _ (hAC k))
  have iTY (k i) : Integrable (fun x => T k x * Y i x ^ 2) ν :=
    (iY2 i).bdd_mul (hT k).aestronglyMeasurable (ae_of_all _ (hTC k))
  have e1 : ∑ k, ∑ i, ∫ x, T k x * Y i x ^ 2 ∂ν = ∫ x, (∑ k, T k x) * ∑ i, Y i x ^ 2 ∂ν := by
    simp only [Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun i _ => iTY k i]
    exact Finset.sum_congr rfl fun k _ => (integral_finsetSum _ fun i _ => iTY k i).symm
  have e2 : ∑ k, ∑ i, (∫ x, A k x * Y i x ∂ν) ^ 2 =
      ∫ z, (∑ k, A k z.1 * A k z.2) * ∑ i, Y i z.1 * Y i z.2 ∂ν.prod ν := by
    rw [← Fintype.sum_prod_type' fun k i => (∫ x, A k x * Y i x ∂ν) ^ 2,
      ← integral_prod_sum_mul_eq_sum_sq_integral_of_integrable ν Finset.univ
        (fun (j : K × ι) x => A j.1 x * Y j.2 x) fun j _ => iAY j.1 j.2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  simp only [← Finset.mul_sum, integral_const_mul, Finset.sum_sub_distrib]
  rw [e1, e2,
    ← integral_prod_sum_mul_eq_sum_sq_integral_of_integrable ν Finset.univ A fun k _ => iA k,
    ← integral_prod_sum_mul_eq_sum_sq_integral_of_integrable ν Finset.univ Y fun i _ => iY i,
    ← integral_finsetSum _ fun k _ => iT k, ← integral_finsetSum _ fun i _ => iY2 i]
  ring

/-- The terms of the derivative on an interpolation path, with the product error. -/
private theorem sum_rule_form [IsProbabilityMeasure ν] {S R : X → ℝ} {S₂ R₂ : X × X → ℝ} {C : ℝ}
    (hS : Measurable S) (hS₂ : Measurable S₂) (hSC : ∀ x, |S x| ≤ C) (hS₂C : ∀ z, |S₂ z| ≤ C)
    (hR : Integrable R ν) (hR₂ : Integrable R₂ (ν.prod ν)) {n : ℝ} (ρ b s : ℝ) :
    n⁻¹ * (ρ / 2 * (∫ x, S x ∂ν) + -n⁻¹ / 2 * ((∫ x, S x * R x ∂ν) - ∫ z, S₂ z * R₂ z ∂ν.prod ν) -
        b / 2 * (∫ z, S₂ z ∂ν.prod ν) + s / 2 * ((∫ x, R x ∂ν) - ∫ z, R₂ z ∂ν.prod ν)) =
      s * (ρ - b) / 2 + (1 / 2 * (∫ z, (n⁻¹ * S₂ z - s) * (n⁻¹ * R₂ z - b) ∂ν.prod ν) -
        1 / 2 * (∫ x, n⁻¹ * S x * (n⁻¹ * R x - ρ) ∂ν) + s / 2 * ((∫ x, n⁻¹ * R x ∂ν) - ρ)) := by
  have iS : Integrable S ν := .of_bound hS.aestronglyMeasurable C (ae_of_all _ hSC)
  have iS₂ : Integrable S₂ (ν.prod ν) := .of_bound hS₂.aestronglyMeasurable C (ae_of_all _ hS₂C)
  have iSR := hR.bdd_mul hS.aestronglyMeasurable (ae_of_all _ hSC)
  have iSR₂ := hR₂.bdd_mul hS₂.aestronglyMeasurable (ae_of_all _ hS₂C)
  have e1 : ∫ x, n⁻¹ * S x * (n⁻¹ * R x - ρ) ∂ν =
      n⁻¹ ^ 2 * (∫ x, S x * R x ∂ν) - ρ * n⁻¹ * ∫ x, S x ∂ν := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (iSR.const_mul _) (iS.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have e2 : ∫ z, (n⁻¹ * S₂ z - s) * (n⁻¹ * R₂ z - b) ∂ν.prod ν =
      n⁻¹ ^ 2 * (∫ z, S₂ z * R₂ z ∂ν.prod ν) - b * n⁻¹ * (∫ z, S₂ z ∂ν.prod ν) -
        (s * n⁻¹ * (∫ z, R₂ z ∂ν.prod ν) - s * b) := by
    have h : ∫ _ : X × X, s * b ∂ν.prod ν = s * b := by simp
    have i1 : Integrable (fun z => n⁻¹ ^ 2 * (S₂ z * R₂ z) - b * n⁻¹ * S₂ z) (ν.prod ν) :=
      (iSR₂.const_mul _).sub (iS₂.const_mul _)
    have i2 : Integrable (fun z => s * n⁻¹ * R₂ z - s * b) (ν.prod ν) :=
      (hR₂.const_mul _).sub (integrable_const _)
    rw [← h, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (iSR₂.const_mul _) (iS₂.const_mul _),
      ← integral_sub (hR₂.const_mul _) (integrable_const _), ← integral_sub i1 i2]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  rw [e1, e2, integral_const_mul]
  ring

end Replicas

section Main

variable {K ι : Type*} [Fintype K] [Fintype ι]

/-- The square root of a variance and its derivative are locally bounded. -/
private theorem exists_sqrt_data {a a' : ℝ → ℝ} {t : ℝ}
    (ha : (0 < a t ∨ ∀ᶠ r in 𝓝 t, a r = 0) ∧
      ∀ᶠ r in 𝓝 t, HasDerivAt a (a' r) r ∧ ContinuousAt a' r) :
    ∃ (d : ℝ → ℝ) (B : ℝ), (∀ᶠ r in 𝓝 t, HasDerivAt (fun r => √(a r)) (d r) r ∧
      |√(a r)| ≤ B ∧ |d r| ≤ B ∧ ContinuousAt d r) ∧ d t * √(a t) = a' t / 2 := by
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_sqrt_mul_eq ha.1 ha.2
  refine ⟨d, max (|√(a t)| + 1) (|d t| + 1), ?_, h⟩
  filter_upwards [hd, hd.self_of_nhds.1.continuousAt.abs.eventually_le_const (lt_add_one _),
    hd.self_of_nhds.2.abs.eventually_le_const (lt_add_one _)] with r h1 h2 h3
  exact ⟨h1.1, h2.trans (le_max_left _ _), h3.trans (le_max_right _ _), h1.2⟩

private theorem derivative_constants_le (D : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    D * (1 + B) ≤ |D| * (1 + B) + (1 + B ^ 2) * (|D| + D ^ 2) + D ^ 2 ∧
    D ≤ |D| * (1 + B) + (1 + B ^ 2) * (|D| + D ^ 2) + D ^ 2 ∧
    B * B * (D + D ^ 2) ≤ |D| * (1 + B) + (1 + B ^ 2) * (|D| + D ^ 2) + D ^ 2 ∧
    D + D ^ 2 + D ^ 2 ≤ |D| * (1 + B) + (1 + B ^ 2) * (|D| + D ^ 2) + D ^ 2 := by
  have h1 := le_abs_self D
  have h2 := mul_le_mul_of_nonneg_right h1 hB
  have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg B)
  have h4 : 0 ≤ |D| * B := by positivity
  have h5 : 0 ≤ B ^ 2 * |D| := by positivity
  have h6 : 0 ≤ B ^ 2 * D ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [abs_nonneg D, sq_nonneg D]

private theorem abs_mul_mul_le {x y z B C : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) (hz : |z| ≤ C) :
    |x * y * z| ≤ B * B * C := by
  have hB := (abs_nonneg x).trans hx
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) hB) hz (abs_nonneg _) (mul_nonneg hB hB)

private theorem abs_sub_sq_le {x y C D : ℝ} (hx : |x| ≤ C) (hy : |y| ≤ D) :
    |x - y ^ 2| ≤ C + D ^ 2 := by
  refine (abs_sub _ _).trans (add_le_add hx ?_)
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hy 2

private theorem measurable_of_hasDerivAt_sub_sq {A T : ℝ → ℝ}
    (h : ∀ y, HasDerivAt A (T y - A y ^ 2) y) : Measurable A ∧ Measurable T := by
  have hA : Measurable A := (continuous_iff_continuousAt.2 fun y => (h y).continuousAt).measurable
  refine ⟨hA, ?_⟩
  rw [show T = fun y => deriv A y + A y ^ 2 from funext fun y => by rw [(h y).deriv]; ring]
  exact (measurable_deriv A).add (hA.pow_const 2)

private theorem measurable_log_integral_exp_smoothed {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (δ : ℝ) : Measurable fun y => Real.log (∫ ξ, Real.exp (u (y + δ * ξ)) ∂gaussianReal 0 1) := by
  have h : Measurable fun z : ℝ × ℝ => Real.exp (u (z.1 + δ * z.2)) :=
    (hu.continuous.measurable.comp (by fun_prop)).exp
  exact h.stronglyMeasurable.integral_prod_right'.measurable.log

/-- The law of the disorder, with independent standard Gaussian entries. -/
local notation "constraintLaw[" K ", " ι "]" => Measure.prod
  (Measure.pi fun _ : K => Measure.pi fun _ : ι => gaussianReal 0 1)
  (Measure.prod (Measure.pi fun _ : K => gaussianReal 0 1)
    (Measure.pi fun _ : ι => gaussianReal 0 1))

/-- The Gibbs measure is a probability measure, and the observables are square integrable. -/
private theorem isProbabilityMeasure_and_memLp_gibbs {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {κ : ℝ} (hκ : 0 < κ) {X : ι → E → ℝ} (hXm : ∀ i, Measurable (X i))
    (hX : ∀ i x, |X i x| ≤ ‖x‖) {q F : E → ℝ} (hqm : Measurable q) (hFm : Measurable F)
    (hqκ : ∀ x, κ * ‖x‖ ^ 2 ≤ q x) (hF : ∀ x, F x ≤ 0) (c : ℝ) (z : ι → ℝ) :
    IsProbabilityMeasure (μ.tilted fun x => F x + c * ∑ i, z i * X i x - q x) ∧
      ∀ i, MemLp (X i) 2 (μ.tilted fun x => F x + c * ∑ i, z i * X i x - q x) := by
  have hm : Measurable fun x => F x + c * ∑ i, z i * X i x - q x := by fun_prop
  have h (x : E) : F x + c * ∑ i, z i * X i x - q x ≤
      0 + (|c| * ∑ i, |z i|) * ‖x‖ - κ * ‖x‖ ^ 2 := by
    have h1 : c * ∑ i, z i * X i x ≤ (|c| * ∑ i, |z i|) * ‖x‖ := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_assoc, Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => ?_)) (abs_nonneg c)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hX i x) (abs_nonneg _)
    linarith [hF x, hqκ x]
  refine ⟨isProbabilityMeasure_tilted
    (integrable_exp_of_confining hκ hm.aestronglyMeasurable h), fun i => ?_⟩
  exact memLp_of_poly_bound_of_confining hκ hm.aestronglyMeasurable h
    (hXm i).aestronglyMeasurable (C := 1) (m := 1) (fun x => by
      rw [one_mul, pow_one]
      exact (hX i x).trans (by linarith)) 2

/-- The facts about the Gibbs measure and the Gibbs averages of the potentials which are needed to
write the derivative with two replicas. -/
private theorem gibbs_facts {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {κ D δ : ℝ} (hκ : 0 < κ) {X : ι → E → ℝ} (hXm : ∀ i, Measurable (X i))
    (hX : ∀ i x, |X i x| ≤ ‖x‖) {q : E → ℝ} (hqm : Measurable q) (hqκ : ∀ x, κ * ‖x‖ ^ 2 ≤ q x)
    {u : K → ℝ → ℝ} (hu : ∀ k, Differentiable ℝ (u k))
    (hu' : ∀ k, Differentiable ℝ (deriv (u k))) (hu0 : ∀ k y, u k y ≤ 0)
    (huD : ∀ k y, -D * (1 + |y|) ≤ u k y) (hD : ∀ k y, |deriv (u k) y| ≤ D)
    (hD₂ : ∀ k y, |deriv (deriv (u k)) y| ≤ D) {A T : K → ℝ → ℝ}
    (hA : ∀ k y, A k y = ∫ ξ, deriv (u k) (y + δ * ξ)
      ∂(gaussianReal 0 1).tilted fun ξ => u k (y + δ * ξ))
    (hT : ∀ k y, T k y = ∫ ξ, (deriv (deriv (u k)) (y + δ * ξ) +
      deriv (u k) (y + δ * ξ) ^ 2) ∂(gaussianReal 0 1).tilted fun ξ => u k (y + δ * ξ))
    {Y : E → K → ℝ} (hY : ∀ k, Measurable fun x => Y x k) (c : ℝ) (z : ι → ℝ) {G : Measure E}
    (hG : G = μ.tilted fun x => (∑ k, Real.log (∫ ξ, Real.exp (u k (Y x k + δ * ξ))
      ∂gaussianReal 0 1)) + c * ∑ i, z i * X i x - q x) :
    IsProbabilityMeasure G ∧ (∀ i, MemLp (X i) 2 G) ∧ (∀ k, Measurable fun x => A k (Y x k)) ∧
      (∀ k, Measurable fun x => T k (Y x k)) ∧ (∀ k y, |A k y| ≤ |D| + D ^ 2) ∧
      ∀ k y, |T k y| ≤ |D| + D ^ 2 := by
  have hbd (k y) := smoothed_potential_bounds (hu k) (hu' k) (hu0 k) (huD k) (hD k) (hD₂ k)
    (le_refl |δ|) (hA k) (hT k) y
  have hm (k) := measurable_of_hasDerivAt_sub_sq fun y => (hbd k y).2.2.2.2
  have h := isProbabilityMeasure_and_memLp_gibbs μ hκ hXm hX hqm
    (Finset.measurable_sum Finset.univ fun k _ =>
      (measurable_log_integral_exp_smoothed (hu k) δ).comp (hY k)) hqκ
    (fun x => Finset.sum_nonpos fun k _ => (hbd k (Y x k)).1) c z
  simp only [comp_apply, ← hG] at h
  exact ⟨h.1, h.2, fun k => (hm k).1.comp (hY k), fun k => (hm k).2.comp (hY k),
    fun k y => (hbd k y).2.2.1.trans (by linarith [le_abs_self D, sq_nonneg D]),
    fun k y => (hbd k y).2.2.2.1.trans (by linarith [le_abs_self D])⟩

/-- **The derivative of the free energy in the variances.** The constraint `k` has the argument
`Y r ω x k + √(w r) ξ` with `Y r ω x k = √(a r) * ∑ i, g k i * X i x + √(b r) * v k`, where `ξ` is
averaged inside the partition function, and the state has the Gaussian field
`√(s r) * ∑ i, g₀ i * X i x` and the confinement `q x ≥ κ ‖x‖²`. The variances are continuously
differentiable near `t`, and each is positive at `t` or vanishes near `t`. Let `A k y` and `T k y`
be the means of `u k'` and of `u k'' + (u k')²` for the law of `ξ` with the weight
`exp (u k (y + √(w t) ξ))`, and let `G ω` be the Gibbs measure at `t`. The formula has the terms of
the module docstring. -/
theorem hasDerivAt_integral_log_integral_exp_variances {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {κ D L t : ℝ} (hκ : 0 < κ) {X : ι → E → ℝ} (hXm : ∀ i, Measurable (X i))
    (hX : ∀ i x, |X i x| ≤ ‖x‖) {q : E → ℝ} (hqm : Measurable q) (hqκ : ∀ x, κ * ‖x‖ ^ 2 ≤ q x)
    (hqL : ∀ x, ‖x‖ ≤ 1 → q x ≤ L) {u : K → ℝ → ℝ} (hu : ∀ k, Differentiable ℝ (u k))
    (hu' : ∀ k, Differentiable ℝ (deriv (u k))) (hu0 : ∀ k y, u k y ≤ 0)
    (huD : ∀ k y, -D * (1 + |y|) ≤ u k y) (hD : ∀ k y, |deriv (u k) y| ≤ D)
    (hD₂ : ∀ k y, |deriv (deriv (u k)) y| ≤ D) {a a' b b' w w' s s' : ℝ → ℝ}
    (ha : (0 < a t ∨ ∀ᶠ r in 𝓝 t, a r = 0) ∧
      ∀ᶠ r in 𝓝 t, HasDerivAt a (a' r) r ∧ ContinuousAt a' r)
    (hb : (0 < b t ∨ ∀ᶠ r in 𝓝 t, b r = 0) ∧
      ∀ᶠ r in 𝓝 t, HasDerivAt b (b' r) r ∧ ContinuousAt b' r)
    (hw : (0 < w t ∨ ∀ᶠ r in 𝓝 t, w r = 0) ∧
      ∀ᶠ r in 𝓝 t, HasDerivAt w (w' r) r ∧ ContinuousAt w' r)
    (hs : (0 < s t ∨ ∀ᶠ r in 𝓝 t, s r = 0) ∧
      ∀ᶠ r in 𝓝 t, HasDerivAt s (s' r) r ∧ ContinuousAt s' r) {A T : K → ℝ → ℝ}
    (hA : ∀ k y, A k y = ∫ ξ, deriv (u k) (y + √(w t) * ξ)
      ∂(gaussianReal 0 1).tilted fun ξ => u k (y + √(w t) * ξ))
    (hT : ∀ k y, T k y = ∫ ξ, (deriv (deriv (u k)) (y + √(w t) * ξ) +
      deriv (u k) (y + √(w t) * ξ) ^ 2) ∂(gaussianReal 0 1).tilted fun ξ => u k (y + √(w t) * ξ))
    {Y : ℝ → (K → ι → ℝ) × (K → ℝ) × (ι → ℝ) → E → K → ℝ}
    (hY : ∀ r ω x k, Y r ω x k = √(a r) * ∑ i, ω.1 k i * X i x + √(b r) * ω.2.1 k)
    {e : ℝ → (K → ι → ℝ) × (K → ℝ) × (ι → ℝ) → E → ℝ}
    (he : ∀ r ω x, e r ω x = (∑ k, Real.log (∫ ξ, Real.exp (u k (Y r ω x k + √(w r) * ξ))
      ∂gaussianReal 0 1)) + √(s r) * ∑ i, ω.2.2 i * X i x - q x)
    {G : (K → ι → ℝ) × (K → ℝ) × (ι → ℝ) → Measure E} (hG : ∀ ω, G ω = μ.tilted (e t ω)) :
    HasDerivAt (fun r => ∫ ω, Real.log (∫ x, Real.exp (e r ω x) ∂μ) ∂constraintLaw[K, ι])
      (∫ ω, ((b' t + w' t) / 2 * (∫ x, ∑ k, T k (Y t ω x k) ∂G ω) +
        a' t / 2 * ((∫ x, (∑ k, T k (Y t ω x k)) * ∑ i, X i x ^ 2 ∂G ω) -
          ∫ z, (∑ k, A k (Y t ω z.1 k) * A k (Y t ω z.2 k)) * ∑ i, X i z.1 * X i z.2
            ∂(G ω).prod (G ω)) -
        b' t / 2 * (∫ z, ∑ k, A k (Y t ω z.1 k) * A k (Y t ω z.2 k) ∂(G ω).prod (G ω)) +
        s' t / 2 * ((∫ x, ∑ i, X i x ^ 2 ∂G ω) - ∫ z, ∑ i, X i z.1 * X i z.2 ∂(G ω).prod (G ω)))
          ∂constraintLaw[K, ι]) t := by
  obtain ⟨da, Ba, hda, eda⟩ := exists_sqrt_data ha
  obtain ⟨db, Bb, hdb, edb⟩ := exists_sqrt_data hb
  obtain ⟨dw, Bw, hdw, edw⟩ := exists_sqrt_data hw
  obtain ⟨ds, Bs, hds, eds⟩ := exists_sqrt_data hs
  set B := max (max Ba Bb) (max Bw Bs)
  have hM : Ba ≤ B ∧ Bb ≤ B ∧ Bw ≤ B ∧ Bs ≤ B := by simp [B]
  have hB : 0 ≤ B := (abs_nonneg _).trans (hda.self_of_nhds.2.1.trans hM.1)
  have hsm (k r) (hr : |√(w r)| ≤ Bw) := smoothed_potential_bounds (hu k) (hu' k) (hu0 k) (huD k)
    (hD k) (hD₂ k) (hr.trans hM.2.2.1) (fun y => rfl) fun y => rfl
  have hbd (k y) := hsm k t hdw.self_of_nhds.2.1 y
  simp only [← hA, ← hT] at hbd
  have hYm (ω k) : Measurable fun x => Y t ω x k := by simp only [hY]; fun_prop
  obtain ⟨hc1, hc2, hc3, hc4⟩ := derivative_constants_le D hB
  have key := hasDerivAt_integral_log_integral_exp_random_constraints μ hκ
    (hda.and (hdb.and (hds.and hdw.eventually_nhds))) hXm hX hqm hqκ hqL
    (D := |D| * (1 + B) + (1 + B ^ 2) * (|D| + D ^ 2) + D ^ 2) (B := B)
    (W := fun r k y => Real.log (∫ ξ, Real.exp (u k (y + √(w r) * ξ)) ∂gaussianReal 0 1))
    (V := fun r k y => √(w r) * dw r * ∫ ξ, (deriv (deriv (u k)) (y + √(w r) * ξ) +
      deriv (u k) (y + √(w r) * ξ) ^ 2) ∂(gaussianReal 0 1).tilted fun ξ => u k (y + √(w r) * ξ))
    (A := fun r k y => ∫ ξ, deriv (u k) (y + √(w r) * ξ)
      ∂(gaussianReal 0 1).tilted fun ξ => u k (y + √(w r) * ξ))
    (A' := fun k y => T k y - A k y ^ 2)
    (fun r hr k y => hasFDerivAt_smoothed_potential (hu k) (hu' k) (hD k) (hD₂ k)
      (hr.2.2.2.mono fun _ h => h.1) hr.2.2.2.self_of_nhds.2.2.2 y)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun r hr => ⟨hr.1.1, hr.1.2.1.trans hM.1, hr.1.2.2.1.trans hM.1⟩)
    (fun r hr => ⟨hr.2.1.1, hr.2.1.2.1.trans hM.2.1, hr.2.1.2.2.1.trans hM.2.1⟩)
    (fun r hr => ⟨hr.2.2.1.1, hr.2.2.1.2.1.trans hM.2.2.2, hr.2.2.1.2.2.1.trans hM.2.2.2⟩) hY he
  · refine key.congr_deriv (integral_congr_ae (ae_of_all _ fun ω => ?_))
    simp only [← hA, ← hT, sub_add_cancel]
    simp only [← hG, eda, edb, eds, mul_comm (√(w t)), edw]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := gibbs_facts μ hκ hXm hX hqm hqκ hu hu' hu0 huD hD hD₂ hA hT
      (hYm ω) (√(s t)) ω.2.2 ((hG ω).trans (congrArg _ (funext (he t ω))))
    exact (replica_form (A := fun k x => A k (Y t ω x k)) (T := fun k x => T k (Y t ω x k))
      h3 h4 (fun k _ => h5 k _) (fun k _ => h6 k _) h2 _ _ _ _).trans (by ring)
  · exact fun k y => by simpa only [← hA, ← hT] using (hbd k y).2.2.2.2
  · exact fun r hr k y => (hsm k r hr.2.2.2.self_of_nhds.2.1 y).1
  · exact fun r hr k y => le_trans (mul_le_mul_of_nonneg_right (neg_le_neg hc1) (by positivity))
      (hsm k r hr.2.2.2.self_of_nhds.2.1 y).2.1
  · intro r hr k y
    obtain ⟨-, h1, h2, -⟩ := hr.2.2.2.self_of_nhds
    exact (abs_mul_mul_le (h1.trans hM.2.2.1) (h2.trans hM.2.2.1) (hsm k r h1 y).2.2.2.1).trans hc3
  · exact fun r hr k y => (hsm k r hr.2.2.2.self_of_nhds.2.1 y).2.2.1.trans hc2
  · exact fun k y => (abs_sub_sq_le (hbd k y).2.2.2.1 (hbd k y).2.2.1).trans hc4

/-- **The derivative of the free energy on an interpolation path.** This is
`hasDerivAt_integral_log_integral_exp_variances` for a path with `a' = -1/n` and `b' + w' = ρ`, for
the free energy divided by `n`. In the notation of the module docstring, the derivative is the mean
of `s' (ρ - b') / 2 + ⟨(S₁₂/n - s') (R₁₂/n - b')⟩ / 2 - ⟨S₁₁/n (R₁₁/n - ρ)⟩ / 2
+ s' (⟨R₁₁/n⟩ - ρ) / 2`. The terms with `b' S₁₁` cancel. If `R₁₁/n` is close to `ρ`, and `R₁₂/n` is
close to `b'`, or `S₁₂/n` is close to `s'`, only the first term remains. -/
theorem hasDerivAt_integral_log_integral_exp_sum_rule {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {κ D L t : ℝ} (hκ : 0 < κ) {X : ι → E → ℝ} (hXm : ∀ i, Measurable (X i))
    (hX : ∀ i x, |X i x| ≤ ‖x‖) {q : E → ℝ} (hqm : Measurable q) (hqκ : ∀ x, κ * ‖x‖ ^ 2 ≤ q x)
    (hqL : ∀ x, ‖x‖ ≤ 1 → q x ≤ L) {u : K → ℝ → ℝ} (hu : ∀ k, Differentiable ℝ (u k))
    (hu' : ∀ k, Differentiable ℝ (deriv (u k))) (hu0 : ∀ k y, u k y ≤ 0)
    (huD : ∀ k y, -D * (1 + |y|) ≤ u k y) (hD : ∀ k y, |deriv (u k) y| ≤ D)
    (hD₂ : ∀ k y, |deriv (deriv (u k)) y| ≤ D) {a a' b b' w w' s s' : ℝ → ℝ}
    (ha : (0 < a t ∨ ∀ᶠ r in 𝓝 t, a r = 0) ∧
      ∀ᶠ r in 𝓝 t, HasDerivAt a (a' r) r ∧ ContinuousAt a' r)
    (hb : (0 < b t ∨ ∀ᶠ r in 𝓝 t, b r = 0) ∧
      ∀ᶠ r in 𝓝 t, HasDerivAt b (b' r) r ∧ ContinuousAt b' r)
    (hw : (0 < w t ∨ ∀ᶠ r in 𝓝 t, w r = 0) ∧
      ∀ᶠ r in 𝓝 t, HasDerivAt w (w' r) r ∧ ContinuousAt w' r)
    (hs : (0 < s t ∨ ∀ᶠ r in 𝓝 t, s r = 0) ∧
      ∀ᶠ r in 𝓝 t, HasDerivAt s (s' r) r ∧ ContinuousAt s' r) {A T : K → ℝ → ℝ}
    (hA : ∀ k y, A k y = ∫ ξ, deriv (u k) (y + √(w t) * ξ)
      ∂(gaussianReal 0 1).tilted fun ξ => u k (y + √(w t) * ξ))
    (hT : ∀ k y, T k y = ∫ ξ, (deriv (deriv (u k)) (y + √(w t) * ξ) +
      deriv (u k) (y + √(w t) * ξ) ^ 2) ∂(gaussianReal 0 1).tilted fun ξ => u k (y + √(w t) * ξ))
    {Y : ℝ → (K → ι → ℝ) × (K → ℝ) × (ι → ℝ) → E → K → ℝ}
    (hY : ∀ r ω x k, Y r ω x k = √(a r) * ∑ i, ω.1 k i * X i x + √(b r) * ω.2.1 k)
    {e : ℝ → (K → ι → ℝ) × (K → ℝ) × (ι → ℝ) → E → ℝ}
    (he : ∀ r ω x, e r ω x = (∑ k, Real.log (∫ ξ, Real.exp (u k (Y r ω x k + √(w r) * ξ))
      ∂gaussianReal 0 1)) + √(s r) * ∑ i, ω.2.2 i * X i x - q x)
    {G : (K → ι → ℝ) × (K → ℝ) × (ι → ℝ) → Measure E} (hG : ∀ ω, G ω = μ.tilted (e t ω))
    {n ρ : ℝ} (han : a' t = -n⁻¹) (hbw : b' t + w' t = ρ) :
    HasDerivAt (fun r => n⁻¹ * ∫ ω, Real.log (∫ x, Real.exp (e r ω x) ∂μ) ∂constraintLaw[K, ι])
      (∫ ω, (s' t * (ρ - b' t) / 2 +
        (1 / 2 * (∫ z, (n⁻¹ * (∑ k, A k (Y t ω z.1 k) * A k (Y t ω z.2 k)) - s' t) *
            (n⁻¹ * (∑ i, X i z.1 * X i z.2) - b' t) ∂(G ω).prod (G ω)) -
          1 / 2 * (∫ x, n⁻¹ * (∑ k, T k (Y t ω x k)) * (n⁻¹ * (∑ i, X i x ^ 2) - ρ) ∂G ω) +
          s' t / 2 * ((∫ x, n⁻¹ * ∑ i, X i x ^ 2 ∂G ω) - ρ))) ∂constraintLaw[K, ι]) t := by
  refine ((hasDerivAt_integral_log_integral_exp_variances μ hκ hXm hX hqm hqκ hqL hu hu' hu0 huD hD
    hD₂ ha hb hw hs hA hT hY he hG).const_mul n⁻¹).congr_deriv ?_
  rw [← integral_const_mul, han, hbw]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hYm (k) : Measurable fun x => Y t ω x k := by simp only [hY]; fun_prop
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := gibbs_facts μ hκ hXm hX hqm hqκ hu hu' hu0 huD hD hD₂ hA hT
    hYm (√(s t)) ω.2.2 ((hG ω).trans (congrArg _ (funext (he t ω))))
  have hsum {F : K → ℝ} {C : ℝ} (hF : ∀ k, |F k| ≤ C) : |∑ k, F k| ≤ Fintype.card K * C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ C fun k _ => hF k).trans_eq ?_)
    rw [Finset.card_univ, nsmul_eq_mul]
  have hC : |D| + D ^ 2 ≤ (|D| + D ^ 2) * (1 + (|D| + D ^ 2)) :=
    le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  exact sum_rule_form (C := Fintype.card K * ((|D| + D ^ 2) * (1 + (|D| + D ^ 2))))
    (Finset.measurable_sum _ fun k _ => h4 k)
    (Finset.measurable_sum _ fun k _ => ((h3 k).comp measurable_fst).mul
      ((h3 k).comp measurable_snd))
    (fun x => hsum fun k => (h6 k _).trans hC)
    (fun z => hsum fun k => (abs_mul _ _).trans_le
      ((mul_le_mul (h5 k _) (h5 k _) (abs_nonneg _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))))
    (integrable_finsetSum _ fun i _ => (h2 i).integrable_sq)
    (integrable_finsetSum _ fun i _ => ((h2 i).integrable one_le_two).mul_prod
      ((h2 i).integrable one_le_two)) _ _ _

end Main

end ProbabilityTheory
