/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticTaylor
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiMixture
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# The Lindeberg replacement method

Let `f` be a smooth function of independent random vectors. If each vector is replaced by a vector
with the same first two moments and a finite third moment, then the average of `f` changes only by
third-order terms. The vectors and the values of `f` are in real normed spaces. The smoothness is
used only through the second-order expansion of `f` in one vector at `0`.

Two laws have the same first two moments if they give the same average to all continuous linear
functions and to all continuous quadratic functions `x ↦ B x x`. On `ℝ`, this is the equality of the
means and of the second moments.

## Main results

* `ProbabilityTheory.norm_integral_smul_sub_integral_sq_smul_integral_deriv_le`: the approximate
  integration by parts formula `𝔼 x F(x) ≈ 𝔼 x² 𝔼 F'(x)` for a centered variable `x`.
* `ProbabilityTheory.norm_integral_sub_integral_le_of_norm_sub_quadratic_le`: the comparison of two
  laws with the same first two moments.
* `ProbabilityTheory.norm_integral_pi_sub_integral_pi_le_of_norm_sub_quadratic_le_mul`: the
  Lindeberg replacement theorem for product measures, with an error constant that depends on the
  other variables.
* `ProbabilityTheory.norm_integral_pi_sub_integral_pi_le_of_norm_sub_quadratic_le`: the same with a
  uniform error constant.
* `ProbabilityTheory.norm_integral_pi_sub_integral_pi_le_of_hasFDerivAt`: the same theorem for
  functions with Lipschitz second derivatives.
* `ProbabilityTheory.integral_clm_eq_and_integral_clm_apply_self_eq`: the moment hypotheses for laws
  on `ℝ`.

## References

* [J. W. Lindeberg, *Eine neue Herleitung des Exponentialgesetzes in der
  Wahrscheinlichkeitsrechnung*, Math. Z. 15, 1922].
* [S. Chatterjee, *A generalization of the Lindeberg principle*, Ann. Probab. 34, 2006].
* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.8.
-/

@[expose] public section

open MeasureTheory Function

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The third absolute moment of a variable with second moment one is at least one. -/
theorem one_le_integral_abs_pow_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (h3 : Integrable (fun ω => |X ω| ^ 3) P)
    (h2 : ∫ ω, X ω ^ 2 ∂P = 1) : 1 ≤ ∫ ω, |X ω| ^ 3 ∂P := by
  have i2 : Integrable (fun ω => X ω ^ 2) P := by
    by_contra h
    simp [integral_undef h] at h2
  have := integral_mono (((i2.const_mul 3).sub (integrable_const 1)).div_const 2) h3 fun ω => by
    simp only [Pi.sub_apply]
    nlinarith [sq_abs (X ω), mul_nonneg (by positivity : 0 ≤ 2 * |X ω| + 1)
      (sq_nonneg (|X ω| - 1))]
  simp only [Pi.sub_apply] at this
  rw [integral_div, integral_sub (i2.const_mul 3) (integrable_const 1), integral_const_mul, h2]
    at this
  norm_num at this
  exact this

/-- The product of the second and the first absolute moment is at most the third absolute moment. -/
theorem integral_sq_mul_integral_abs_le_integral_abs_pow_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (h1 : Integrable X P)
    (h2 : Integrable (fun ω => X ω ^ 2) P) (h3 : Integrable (fun ω => |X ω| ^ 3) P) :
    (∫ ω, X ω ^ 2 ∂P) * ∫ ω, |X ω| ∂P ≤ ∫ ω, |X ω| ^ 3 ∂P := by
  set a := ∫ ω, |X ω| ∂P with ha
  have hle : ∫ ω, (a * X ω ^ 2 + a ^ 2 * (|X ω| - a)) ∂P ≤ ∫ ω, |X ω| ^ 3 ∂P := by
    refine integral_mono ((h2.const_mul a).add ((h1.abs.sub (integrable_const a)).const_mul _))
      h3 fun ω => ?_
    have h0a : 0 ≤ a := integral_nonneg fun ω => abs_nonneg (X ω)
    nlinarith [mul_nonneg (add_nonneg (abs_nonneg (X ω)) h0a) (sq_nonneg (|X ω| - a)),
      sq_abs (X ω)]
  rw [integral_add (h2.const_mul a) (by exact (h1.abs.sub (integrable_const a)).const_mul _)] at hle
  simp only [integral_const_mul, integral_sub h1.abs (integrable_const a), ← ha] at hle
  simpa [mul_comm] using hle

/-- **Approximate integration by parts.** Let `x` be a centered variable with a finite third moment,
and let the derivative of `F` be `L`-Lipschitz at `0`. Then `𝔼 x F(x)` is equal to
`𝔼 x² 𝔼 F'(x)` up to the error `(3 / 2) L 𝔼 |x|³`. -/
theorem norm_integral_smul_sub_integral_sq_smul_integral_deriv_le {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h3 : Integrable (fun x => |x| ^ 3) μ) (h0 : ∫ x, x ∂μ = 0)
    {F F' : ℝ → E} {L : ℝ} (hF : ∀ t, HasDerivAt F (F' t) t)
    (hL : ∀ t, ‖F' t - F' 0‖ ≤ L * |t|) :
    ‖(∫ x, x • F x ∂μ) - (∫ x, x ^ 2 ∂μ) • ∫ x, F' x ∂μ‖ ≤ 3 / 2 * L * ∫ x, |x| ^ 3 ∂μ := by
  have hL0 : 0 ≤ L := by simpa using (norm_nonneg _).trans (hL 1)
  by_cases hE : CompleteSpace E; swap
  · simp only [integral_of_not_completeSpace hE, smul_zero, sub_zero, norm_zero]
    positivity
  have hn : ∀ n ≤ 3, Integrable (fun x : ℝ => ‖x‖ ^ n) μ := fun n hn =>
    integrable_norm_pow_of_le (f := fun x => x) aestronglyMeasurable_id hn h3
  have i1 : Integrable (fun x : ℝ => x) μ :=
    (integrable_norm_iff aestronglyMeasurable_id).1 (by simpa using hn 1 (by norm_num))
  have i2 : Integrable (fun x : ℝ => x ^ 2) μ := by simpa using hn 2 (by norm_num)
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
  have hFm : AEStronglyMeasurable F' μ := by
    rw [← funext fun t => (hF t).deriv]; exact (stronglyMeasurable_deriv F).aestronglyMeasurable
  have b1 : ∀ x, ‖x • (F x - F 0 - x • F' 0)‖ ≤ L / 2 * |x| ^ 3 := fun x => by
    have := norm_sub_sub_smul_le_of_norm_deriv_sub_le_mul_abs (x₀ := 0) (x := x)
      (fun t _ => (hF t).hasDerivWithinAt) (fun t _ => by simpa using hL t)
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ |x| * (L / 2 * |x| ^ 2) := by gcongr; simpa using this
      _ = _ := by ring
  have I1 : Integrable (fun x => x • (F x - F 0 - x • F' 0)) μ :=
    (h3.const_mul (L / 2)).mono' (by fun_prop) (ae_of_all _ b1)
  have I2 : Integrable (fun x => F' x - F' 0) μ :=
    (i1.abs.const_mul L).mono' (hFm.sub aestronglyMeasurable_const) (ae_of_all _ hL)
  have iF' : Integrable F' μ := (I2.add (integrable_const (F' 0))).congr
    (ae_of_all _ fun t => by simp)
  have e1 : ∫ x, x • F x ∂μ =
      (∫ x, x • (F x - F 0 - x • F' 0) ∂μ) + (∫ x, x ^ 2 ∂μ) • F' 0 := by
    have e : ∀ x : ℝ, x • F x = x • (F x - F 0 - x • F' 0) + (x • F 0 + x ^ 2 • F' 0) :=
      fun x => by module
    simp only [e]
    rw [integral_add I1 (by exact (i1.smul_const _).add (i2.smul_const _)),
      integral_add (i1.smul_const _) (i2.smul_const _), integral_smul_const, integral_smul_const,
      h0, zero_smul, zero_add]
  have e2 : ∫ x, (F' x - F' 0) ∂μ = (∫ x, F' x ∂μ) - F' 0 := by
    rw [integral_sub iF' (integrable_const _)]; simp
  have hcheb := integral_sq_mul_integral_abs_le_integral_abs_pow_three i1 i2 h3
  have hsq : 0 ≤ ∫ x, x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg x
  calc _ = ‖(∫ x, x • (F x - F 0 - x • F' 0) ∂μ) -
        (∫ x, x ^ 2 ∂μ) • ∫ x, (F' x - F' 0) ∂μ‖ := by rw [e1, e2]; congr 1; module
    _ ≤ L / 2 * (∫ x, |x| ^ 3 ∂μ) + (∫ x, x ^ 2 ∂μ) * (L * ∫ x, |x| ∂μ) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [← integral_const_mul]
          exact norm_integral_le_of_norm_le (h3.const_mul _) (ae_of_all _ b1)
        · rw [norm_smul, Real.norm_of_nonneg hsq, ← integral_const_mul]
          exact mul_le_mul_of_nonneg_left
            (norm_integral_le_of_norm_le (i1.abs.const_mul L) (ae_of_all _ hL)) hsq
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hcheb hL0]

section Normed
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F]

/-- **Comparison of two laws with the same first two moments.** Let the laws `μ` and `ν` on a normed
space have finite third moments, and give the same average to every continuous linear function and
to every continuous quadratic function. If `g` is equal to a quadratic polynomial up to the error
`C ‖x‖³`, then the averages of `g` differ by at most `C` times the sum of the third moments. -/
theorem norm_integral_sub_integral_le_of_norm_sub_quadratic_le {μ ν : Measure F}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Integrable (fun x => ‖x‖ ^ 3) μ)
    (hν : Integrable (fun x => ‖x‖ ^ 3) ν)
    (h1 : ∀ ℓ : F →L[ℝ] E, ∫ x, ℓ x ∂μ = ∫ x, ℓ x ∂ν)
    (h2 : ∀ B : F →L[ℝ] F →L[ℝ] E, ∫ x, B x x ∂μ = ∫ x, B x x ∂ν) {g : F → E}
    (hgμ : Integrable g μ) (hgν : Integrable g ν) {c : E} {ℓ : F →L[ℝ] E}
    {B : F →L[ℝ] F →L[ℝ] E} {C : ℝ} (hg : ∀ x, ‖g x - (c + ℓ x + B x x)‖ ≤ C * ‖x‖ ^ 3) :
    ‖(∫ x, g x ∂μ) - ∫ x, g x ∂ν‖ ≤ C * ((∫ x, ‖x‖ ^ 3 ∂μ) + ∫ x, ‖x‖ ^ 3 ∂ν) := by
  by_cases hE : CompleteSpace E; swap
  · have : ∀ x : F, 0 ≤ C * ‖x‖ ^ 3 := fun x => (norm_nonneg _).trans (hg x)
    simp only [integral_of_not_completeSpace hE, sub_zero, norm_zero]
    rw [mul_add, ← integral_const_mul, ← integral_const_mul]
    exact add_nonneg (integral_nonneg this) (integral_nonneg this)
  have key : ∀ ρ : Measure F, IsProbabilityMeasure ρ → Integrable (fun x => ‖x‖ ^ 3) ρ →
      Integrable g ρ → ‖(∫ x, g x ∂ρ) - (c + (∫ x, ℓ x ∂ρ) + ∫ x, B x x ∂ρ)‖ ≤
        C * ∫ x, ‖x‖ ^ 3 ∂ρ := fun ρ _ hρ ig => by
    have hn : ∀ n ≤ 3, Integrable (fun x : F => ‖x‖ ^ n) ρ := fun n hn =>
      integrable_norm_pow_of_le (f := fun x => x) aestronglyMeasurable_id hn hρ
    have i1 : Integrable (fun x => ℓ x) ρ :=
      ((hn 1 (by norm_num)).const_mul ‖ℓ‖).mono' ℓ.continuous.aestronglyMeasurable
        (ae_of_all _ fun x => by simpa using ℓ.le_opNorm x)
    have i2 : Integrable (fun x => B x x) ρ :=
      ((hn 2 (by norm_num)).const_mul ‖B‖).mono' (by fun_prop)
        (ae_of_all _ fun x => (B.le_opNorm₂ x x).trans_eq (by ring))
    rw [← integral_const_mul, show c + (∫ x, ℓ x ∂ρ) + ∫ x, B x x ∂ρ =
      ∫ x, (c + ℓ x + B x x) ∂ρ by
        rw [integral_add (by exact (integrable_const c).add i1) i2,
          integral_add (integrable_const c) i1]; simp,
      ← integral_sub ig (by exact ((integrable_const c).add i1).add i2)]
    exact norm_integral_le_of_norm_le (hρ.const_mul _) (ae_of_all _ hg)
  have kμ := key μ inferInstance hμ hgμ
  have kν := key ν inferInstance hν hgν
  rw [h1, h2] at kμ
  rw [norm_sub_rev] at kν
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add kμ kν
    _ = _ := by ring

end Normed

/-- For laws on `ℝ`, the hypotheses on the linear and the quadratic functions follow from the
equality of the means and of the second moments. -/
theorem integral_clm_eq_and_integral_clm_apply_self_eq {μ ν : Measure ℝ}
    (h1 : ∫ x, x ∂μ = ∫ x, x ∂ν) (h2 : ∫ x, x ^ 2 ∂μ = ∫ x, x ^ 2 ∂ν) :
    (∀ ℓ : ℝ →L[ℝ] E, ∫ x, ℓ x ∂μ = ∫ x, ℓ x ∂ν) ∧
      ∀ B : ℝ →L[ℝ] ℝ →L[ℝ] E, ∫ x, B x x ∂μ = ∫ x, B x x ∂ν := by
  by_cases hE : CompleteSpace E; swap
  · simp [integral_of_not_completeSpace hE]
  refine ⟨fun ℓ => ?_, fun B => ?_⟩
  · have e : ∀ x, ℓ x = x • ℓ 1 := fun x => by rw [← map_smul, smul_eq_mul, mul_one]
    rw [integral_congr_ae (ae_of_all _ e), integral_congr_ae (ae_of_all _ e), integral_smul_const,
      integral_smul_const, h1]
  · have e : ∀ x, B x x = x ^ 2 • B 1 1 := fun x => by
      rw [sq, ← smul_smul, ← map_smul, ← smul_apply, ← map_smul, smul_eq_mul, mul_one]
    rw [integral_congr_ae (ae_of_all _ e), integral_congr_ae (ae_of_all _ e), integral_smul_const,
      integral_smul_const, h2]

/-- A quadratic polynomial of a real variable as the sum of a constant, a continuous linear and a
continuous quadratic function, in the form that the Lindeberg replacement theorem uses. -/
theorem exists_clm_of_norm_sub_quadratic_le {g : ℝ → E} {R : ℝ → ℝ} {a b c : E}
    (h : ∀ y, ‖g y - (a + y • b + y ^ 2 • c)‖ ≤ R y) :
    ∃ (c : E) (ℓ : ℝ →L[ℝ] E) (B : ℝ →L[ℝ] ℝ →L[ℝ] E), ∀ y, ‖g y - (c + ℓ y + B y y)‖ ≤ R y := by
  refine ⟨a, (ContinuousLinearMap.id ℝ ℝ).smulRight b,
    (ContinuousLinearMap.id ℝ ℝ).smulRight ((ContinuousLinearMap.id ℝ ℝ).smulRight c), fun y => ?_⟩
  simpa [sq, smul_smul] using h y

section Lindeberg

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ k, NormedAddCommGroup (F k)]
  [∀ k, NormedSpace ℝ (F k)] [∀ k, MeasurableSpace (F k)] [∀ k, BorelSpace (F k)]
  [∀ k, SecondCountableTopology (F k)]

/-- **One step of the Lindeberg replacement method.** In a product of probability measures on normed
spaces, replace the law `μ` of the block `k` by a law `ν` with the same first two moments. Suppose
that, for all values `x` of the other blocks, `f` is a quadratic polynomial in the block `k` up to
the error `C x ‖y‖³`. Then the average of `f` changes by at most the mean of `C` times the sum of
the third moments. -/
theorem norm_integral_pi_update_sub_le_of_norm_sub_quadratic_le (ρ : ∀ i, Measure (F i))
    [∀ i, IsProbabilityMeasure (ρ i)] (k : ι) {μ ν : Measure (F k)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable (fun x => ‖x‖ ^ 3) μ)
    (hν : Integrable (fun x => ‖x‖ ^ 3) ν) (h1 : ∀ ℓ : F k →L[ℝ] E, ∫ x, ℓ x ∂μ = ∫ x, ℓ x ∂ν)
    (h2 : ∀ B : F k →L[ℝ] F k →L[ℝ] E, ∫ x, B x x ∂μ = ∫ x, B x x ∂ν) {f : (∀ i, F i) → E}
    {C : (∀ i, F i) → ℝ} (hC : Integrable C (Measure.pi ρ))
    (hfμ : Integrable f (Measure.pi (update ρ k μ)))
    (hfν : Integrable f (Measure.pi (update ρ k ν)))
    (hf : ∀ x, ∃ (c : E) (ℓ : F k →L[ℝ] E) (B : F k →L[ℝ] F k →L[ℝ] E), ∀ y,
      ‖f (update x k y) - (c + ℓ y + B y y)‖ ≤ C x * ‖y‖ ^ 3) :
    ‖(∫ x, f x ∂Measure.pi (update ρ k μ)) - ∫ x, f x ∂Measure.pi (update ρ k ν)‖ ≤
      (∫ x, C x ∂Measure.pi ρ) * ((∫ x, ‖x‖ ^ 3 ∂μ) + ∫ x, ‖x‖ ^ 3 ∂ν) := by
  have iμ := integrable_update_pi_update ρ k μ hfμ
  have iν := integrable_update_pi_update ρ k ν hfν
  rw [integral_pi_update_eq_integral_update ρ k μ hfμ,
    integral_pi_update_eq_integral_update ρ k ν hfν,
    ← integral_sub iμ.integral_prod_left iν.integral_prod_left]
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hC.mul_const _) ?_
  filter_upwards [iμ.prod_right_ae, iν.prod_right_ae] with x hxμ hxν
  obtain ⟨c, ℓ, B, h⟩ := hf x
  exact norm_integral_sub_integral_le_of_norm_sub_quadratic_le hμ hν h1 h2 hxμ hxν h

/-- **The Lindeberg replacement theorem with a random error constant.** Let `x` and `y` be two
families of independent random vectors, such that `x k` and `y k` have values in the normed space
`F k`, the same first two moments and finite third moments. Let `f` be a quadratic polynomial in the
block `k` up to the error `C k x ‖y‖³`, where `x` are the values of the other blocks. If the mean of
`C k` is at most `K k` for every choice of the laws of the blocks from the two families, then
`‖𝔼 f(x) - 𝔼 f(y)‖ ≤ ∑ₖ K k (𝔼 ‖x k‖³ + 𝔼 ‖y k‖³)`. -/
theorem norm_integral_pi_sub_integral_pi_le_of_norm_sub_quadratic_le_mul
    {μ ν : ∀ k, Measure (F k)} [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)]
    (hμ : ∀ k, Integrable (fun x => ‖x‖ ^ 3) (μ k)) (hν : ∀ k, Integrable (fun x => ‖x‖ ^ 3) (ν k))
    (h1 : ∀ k, ∀ ℓ : F k →L[ℝ] E, ∫ x, ℓ x ∂μ k = ∫ x, ℓ x ∂ν k)
    (h2 : ∀ k, ∀ B : F k →L[ℝ] F k →L[ℝ] E, ∫ x, B x x ∂μ k = ∫ x, B x x ∂ν k)
    {f : (∀ k, F k) → E} {C : ι → (∀ k, F k) → ℝ} {K : ι → ℝ}
    (hfi : ∀ s : Finset ι, Integrable f (Measure.pi (s.piecewise μ ν)))
    (hC : ∀ k, ∀ s : Finset ι, Integrable (C k) (Measure.pi (s.piecewise μ ν)))
    (hK : ∀ k, ∀ s : Finset ι, ∫ x, C k x ∂Measure.pi (s.piecewise μ ν) ≤ K k)
    (hf : ∀ k x, ∃ (c : E) (ℓ : F k →L[ℝ] E) (B : F k →L[ℝ] F k →L[ℝ] E), ∀ y,
      ‖f (update x k y) - (c + ℓ y + B y y)‖ ≤ C k x * ‖y‖ ^ 3) :
    ‖(∫ x, f x ∂Measure.pi μ) - ∫ x, f x ∂Measure.pi ν‖ ≤
      ∑ k, K k * ((∫ x, ‖x‖ ^ 3 ∂μ k) + ∫ x, ‖x‖ ^ 3 ∂ν k) := by
  suffices key : ∀ s : Finset ι, ‖(∫ x, f x ∂Measure.pi (s.piecewise μ ν)) -
      ∫ x, f x ∂Measure.pi ν‖ ≤ ∑ k ∈ s, K k * ((∫ x, ‖x‖ ^ 3 ∂μ k) + ∫ x, ‖x‖ ^ 3 ∂ν k) by
    simpa using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have := isProbabilityMeasure_piecewise (μ := μ) (ν := ν) s
    have e1 : (insert k s).piecewise μ ν = update (s.piecewise μ ν) k (μ k) :=
      Finset.piecewise_insert ..
    have e2 : update (s.piecewise μ ν) k (ν k) = s.piecewise μ ν := by
      rw [← Finset.piecewise_eq_of_notMem s μ ν hk, update_eq_self]
    have step := norm_integral_pi_update_sub_le_of_norm_sub_quadratic_le (s.piecewise μ ν) k (hμ k)
      (hν k) (h1 k) (h2 k) (hC k s) (e1 ▸ hfi (insert k s)) (e2.symm ▸ hfi s) (hf k)
    rw [← e1, e2] at step
    rw [Finset.sum_insert hk]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (step.trans ?_) ih)
    exact mul_le_mul_of_nonneg_right (hK k s) (by positivity)

/-- **The Lindeberg replacement theorem.** Let `x` and `y` be two families of independent random
vectors, such that `x k` and `y k` have values in the normed space `F k`, the same first two moments
and finite third moments. If `f` is a quadratic polynomial in the block `k` up to the error
`C k ‖y‖³`, then `‖𝔼 f(x) - 𝔼 f(y)‖ ≤ ∑ₖ C k (𝔼 ‖x k‖³ + 𝔼 ‖y k‖³)`. -/
theorem norm_integral_pi_sub_integral_pi_le_of_norm_sub_quadratic_le
    {μ ν : ∀ k, Measure (F k)} [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)]
    (hμ : ∀ k, Integrable (fun x => ‖x‖ ^ 3) (μ k)) (hν : ∀ k, Integrable (fun x => ‖x‖ ^ 3) (ν k))
    (h1 : ∀ k, ∀ ℓ : F k →L[ℝ] E, ∫ x, ℓ x ∂μ k = ∫ x, ℓ x ∂ν k)
    (h2 : ∀ k, ∀ B : F k →L[ℝ] F k →L[ℝ] E, ∫ x, B x x ∂μ k = ∫ x, B x x ∂ν k)
    {f : (∀ k, F k) → E} {C : ι → ℝ}
    (hfi : ∀ s : Finset ι, Integrable f (Measure.pi (s.piecewise μ ν)))
    (hf : ∀ k x, ∃ (c : E) (ℓ : F k →L[ℝ] E) (B : F k →L[ℝ] F k →L[ℝ] E), ∀ y,
      ‖f (update x k y) - (c + ℓ y + B y y)‖ ≤ C k * ‖y‖ ^ 3) :
    ‖(∫ x, f x ∂Measure.pi μ) - ∫ x, f x ∂Measure.pi ν‖ ≤
      ∑ k, C k * ((∫ x, ‖x‖ ^ 3 ∂μ k) + ∫ x, ‖x‖ ^ 3 ∂ν k) := by
  have := isProbabilityMeasure_piecewise (μ := μ) (ν := ν)
  exact norm_integral_pi_sub_integral_pi_le_of_norm_sub_quadratic_le_mul hμ hν h1 h2
    (C := fun k _ => C k) hfi (fun _ _ => integrable_const _) (fun _ _ => by simp) hf

/-- **The Lindeberg replacement theorem for smooth functions.** If the second derivative of `f` in
the block `k` is `L k`-Lipschitz at `0` in this block, then
`‖𝔼 f(x) - 𝔼 f(y)‖ ≤ ∑ₖ (L k / 6) (𝔼 ‖x k‖³ + 𝔼 ‖y k‖³)`. -/
theorem norm_integral_pi_sub_integral_pi_le_of_hasFDerivAt
    {μ ν : ∀ k, Measure (F k)} [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)]
    (hμ : ∀ k, Integrable (fun x => ‖x‖ ^ 3) (μ k)) (hν : ∀ k, Integrable (fun x => ‖x‖ ^ 3) (ν k))
    (h1 : ∀ k, ∀ ℓ : F k →L[ℝ] E, ∫ x, ℓ x ∂μ k = ∫ x, ℓ x ∂ν k)
    (h2 : ∀ k, ∀ B : F k →L[ℝ] F k →L[ℝ] E, ∫ x, B x x ∂μ k = ∫ x, B x x ∂ν k)
    {f : (∀ k, F k) → E} {f' : ∀ k, (∀ k, F k) → F k →L[ℝ] E}
    {f'' : ∀ k, (∀ k, F k) → F k →L[ℝ] F k →L[ℝ] E} {L : ι → ℝ}
    (hfi : ∀ s : Finset ι, Integrable f (Measure.pi (s.piecewise μ ν)))
    (hf : ∀ k x, HasFDerivAt (fun y => f (update x k y)) (f' k x) (x k))
    (hf' : ∀ k x, HasFDerivAt (fun y => f' k (update x k y)) (f'' k x) (x k))
    (hL : ∀ k x y, ‖f'' k (update x k y) - f'' k (update x k 0)‖ ≤ L k * ‖y‖) :
    ‖(∫ x, f x ∂Measure.pi μ) - ∫ x, f x ∂Measure.pi ν‖ ≤
      ∑ k, L k / 6 * ((∫ x, ‖x‖ ^ 3 ∂μ k) + ∫ x, ‖x‖ ^ 3 ∂ν k) := by
  refine norm_integral_pi_sub_integral_pi_le_of_norm_sub_quadratic_le hμ hν h1 h2 hfi fun k x =>
    ⟨f (update x k 0), f' k (update x k 0), (1 / 2 : ℝ) • f'' k (update x k 0), fun y => ?_⟩
  have := norm_sub_sub_apply_sub_apply_apply_le (f := fun y => f (update x k y))
    (f' := fun y => f' k (update x k y)) (f'' := fun y => f'' k (update x k y)) (x₀ := 0)
    (fun y => by simpa using hf k (update x k y)) (fun y => by simpa using hf' k (update x k y))
    (by simpa using hL k x) y
  simpa only [sub_zero, smul_apply, sub_sub, ← add_assoc] using this

end Lindeberg

end ProbabilityTheory
