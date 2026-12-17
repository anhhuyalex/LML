/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticTaylor
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# The Lindeberg replacement method

Let `f` be a smooth function of independent real random variables. If each variable is replaced by a
variable with the same mean, the same second moment and a finite third moment, then the average of
`f` changes only by third-order terms. The functions take values in a real normed space.

## Main results

* `ProbabilityTheory.norm_integral_smul_sub_integral_sq_smul_integral_deriv_le`: the approximate
  integration by parts formula `𝔼 x F(x) ≈ 𝔼 x² 𝔼 F'(x)` for a centered variable `x`.
* `ProbabilityTheory.norm_integral_sub_integral_le_of_moments_eq`: the comparison of two laws on `ℝ`
  with the same first two moments.
* `ProbabilityTheory.norm_integral_pi_sub_integral_pi_le_of_moments_eq`: the Lindeberg replacement
  theorem for product measures.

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

/-- On a finite measure space, a finite third absolute moment gives finite first and second
moments. -/
theorem integrable_and_integrable_sq_of_integrable_abs_pow_three {μ : Measure ℝ}
    [IsFiniteMeasure μ] (h : Integrable (fun x => |x| ^ 3) μ) :
    Integrable (fun x => x) μ ∧ Integrable (fun x => x ^ 2) μ := by
  constructor
  · refine ((integrable_const (1 : ℝ)).add h).mono' measurable_id.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [abs_nonneg x, sq_nonneg (|x| - 1), mul_nonneg (abs_nonneg x) (sq_nonneg (|x| - 1))]
  · refine ((integrable_const (1 : ℝ)).add h).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow]
    nlinarith [abs_nonneg x, sq_nonneg (|x| - 1), mul_nonneg (abs_nonneg x) (sq_nonneg (|x| - 1))]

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

/-- **Approximate integration by parts.** Let `x` be a centered variable with a finite third moment,
and let the derivative of `F` be `L`-Lipschitz at `0`. Then `𝔼 x F(x)` is equal to
`𝔼 x² 𝔼 F'(x)` up to the error `(3 / 2) L 𝔼 |x|³`. -/
theorem norm_integral_smul_sub_integral_sq_smul_integral_deriv_le {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h3 : Integrable (fun x => |x| ^ 3) μ) (h0 : ∫ x, x ∂μ = 0)
    {F F' : ℝ → E} {L : ℝ} (hF : ∀ t, HasDerivAt F (F' t) t)
    (hL : ∀ t, ‖F' t - F' 0‖ ≤ L * |t|) :
    ‖(∫ x, x • F x ∂μ) - (∫ x, x ^ 2 ∂μ) • ∫ x, F' x ∂μ‖ ≤ 3 / 2 * L * ∫ x, |x| ^ 3 ∂μ := by
  have hL0 : 0 ≤ L := by simpa using (norm_nonneg _).trans (hL 1)
  by_cases hE : CompleteSpace E
  swap
  · simp only [integral_of_not_completeSpace hE, smul_zero, sub_zero, norm_zero]
    positivity
  obtain ⟨i1, i2⟩ := integrable_and_integrable_sq_of_integrable_abs_pow_three h3
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
  have hFm : AEStronglyMeasurable F' μ := by
    rw [← funext fun t => (hF t).deriv]; exact (stronglyMeasurable_deriv F).aestronglyMeasurable
  have b1 : ∀ x, ‖x • (F x - F 0 - x • F' 0)‖ ≤ L / 2 * |x| ^ 3 := fun x => by
    have := norm_sub_sub_smul_le_of_norm_deriv_sub_le (x₀ := 0) hF (by simpa using hL) x
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ |x| * (L / 2 * |x| ^ 2) := by
          gcongr; simpa using this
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
  have hcheb : (∫ x, x ^ 2 ∂μ) * ∫ x, |x| ∂μ ≤ ∫ x, |x| ^ 3 ∂μ := by
    set a := ∫ x, |x| ∂μ with ha
    have hle : ∫ x, (a * x ^ 2 + a ^ 2 * (|x| - a)) ∂μ ≤ ∫ x, |x| ^ 3 ∂μ := by
      refine integral_mono ((i2.const_mul a).add ((i1.abs.sub (integrable_const a)).const_mul _))
        h3 fun x => ?_
      have h0a : 0 ≤ a := integral_nonneg fun x => abs_nonneg x
      nlinarith [mul_nonneg (add_nonneg (abs_nonneg x) h0a) (sq_nonneg (|x| - a)), sq_abs x]
    rw [integral_add (i2.const_mul a) (by exact (i1.abs.sub (integrable_const a)).const_mul _),
      integral_const_mul, integral_const_mul, integral_sub i1.abs (integrable_const a), ← ha]
      at hle
    simpa [mul_comm] using hle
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

/-- If the second derivative of `g` is `L`-Lipschitz at `0`, then the averages of `g` for two laws
with the same mean and the same second moment differ by at most `L / 6` times the sum of the third
absolute moments. -/
theorem norm_integral_sub_integral_le_of_moments_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable (fun x => |x| ^ 3) μ)
    (hν : Integrable (fun x => |x| ^ 3) ν) (h1 : ∫ x, x ∂μ = ∫ x, x ∂ν)
    (h2 : ∫ x, x ^ 2 ∂μ = ∫ x, x ^ 2 ∂ν) {g g' g'' : ℝ → E} {L : ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : ∀ t, HasDerivAt g' (g'' t) t)
    (hL : ∀ t, ‖g'' t - g'' 0‖ ≤ L * |t|) :
    ‖(∫ x, g x ∂μ) - ∫ x, g x ∂ν‖ ≤
      L / 6 * ((∫ x, |x| ^ 3 ∂μ) + ∫ x, |x| ^ 3 ∂ν) := by
  by_cases hE : CompleteSpace E
  swap
  · have : 0 ≤ L := by simpa using (norm_nonneg _).trans (hL 1)
    simp only [integral_of_not_completeSpace hE, sub_zero, norm_zero]
    positivity
  have hT : ∀ t, ‖g t - (g 0 + t • g' 0 + (t ^ 2 / 2) • g'' 0)‖ ≤ L / 6 * |t| ^ 3 := fun t => by
    have := norm_sub_sub_smul_sub_smul_le_of_norm_deriv_sub_le (x₀ := 0) hg hg'
      (by simpa using hL) t
    simp only [sub_zero] at this
    rwa [sub_sub, sub_sub, ← add_assoc] at this
  have key : ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ → Integrable (fun x => |x| ^ 3) ρ →
      ‖(∫ x, g x ∂ρ) - (g 0 + (∫ x, x ∂ρ) • g' 0 + ((∫ x, x ^ 2 ∂ρ) / 2) • g'' 0)‖ ≤
        L / 6 * ∫ x, |x| ^ 3 ∂ρ := fun ρ _ hρ => by
    obtain ⟨i1, i2⟩ := integrable_and_integrable_sq_of_integrable_abs_pow_three hρ
    have i1' := i1.smul_const (g' 0)
    have i2' := (i2.div_const 2).smul_const (g'' 0)
    have iP := ((integrable_const (g 0)).add i1').add i2'
    have hgc : AEStronglyMeasurable g ρ :=
      (continuous_iff_continuousAt.2 fun t => (hg t).continuousAt).aestronglyMeasurable
    have iR : Integrable (fun t => g t - (g 0 + t • g' 0 + (t ^ 2 / 2) • g'' 0)) ρ :=
      (hρ.const_mul (L / 6)).mono' (hgc.sub iP.aestronglyMeasurable) (ae_of_all _ hT)
    have ig : Integrable g ρ := (iR.add iP).congr (ae_of_all _ fun t => by simp)
    have e : (∫ x, g x ∂ρ) - (g 0 + (∫ x, x ∂ρ) • g' 0 + ((∫ x, x ^ 2 ∂ρ) / 2) • g'' 0) =
        ∫ t, (g t - (g 0 + t • g' 0 + (t ^ 2 / 2) • g'' 0)) ∂ρ := by
      rw [integral_sub ig (by exact iP),
        integral_add (by exact (integrable_const (g 0)).add i1') i2',
        integral_add (integrable_const _) i1', integral_smul_const, integral_smul_const,
        integral_div]
      simp
    rw [e, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hρ.const_mul _) (ae_of_all _ hT)
  have kμ := key μ inferInstance hμ
  have kν := key ν inferInstance hν
  rw [h1, h2] at kμ
  rw [norm_sub_rev] at kν
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add kμ kν
    _ = _ := by ring

section Lindeberg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **One step of the Lindeberg replacement method.** In a product of probability measures on `ℝ`,
replace the law `μ` of the coordinate `k` by a law `ν` with the same mean and the same second
moment. If the second derivative of `f` in the coordinate `k` is `L`-Lipschitz at `0`, then the
average of `f` changes by at most `L / 6` times the sum of the third absolute moments. -/
theorem norm_integral_pi_update_sub_le_of_moments_eq (ρ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ρ i)] (k : ι) {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable (fun x => |x| ^ 3) μ)
    (hν : Integrable (fun x => |x| ^ 3) ν) (h1 : ∫ x, x ∂μ = ∫ x, x ∂ν)
    (h2 : ∫ x, x ^ 2 ∂μ = ∫ x, x ^ 2 ∂ν) {f f' f'' : (ι → ℝ) → E} {L : ℝ}
    (hfμ : Integrable f (Measure.pi (update ρ k μ)))
    (hfν : Integrable f (Measure.pi (update ρ k ν)))
    (hf : ∀ x, HasDerivAt (fun t => f (update x k t)) (f' x) (x k))
    (hf' : ∀ x, HasDerivAt (fun t => f' (update x k t)) (f'' x) (x k))
    (hL : ∀ x t, ‖f'' (update x k t) - f'' (update x k 0)‖ ≤ L * |t|) :
    ‖(∫ x, f x ∂Measure.pi (update ρ k μ)) - ∫ x, f x ∂Measure.pi (update ρ k ν)‖ ≤
      L / 6 * ((∫ x, |x| ^ 3 ∂μ) + ∫ x, |x| ^ 3 ∂ν) := by
  rw [integral_pi_update_eq_integral_update ρ k μ hfμ,
    integral_pi_update_eq_integral_update ρ k ν hfν,
    ← integral_sub (integrable_update_pi_update ρ k μ hfμ).integral_prod_left
      (integrable_update_pi_update ρ k ν hfν).integral_prod_left]
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun x => ?_)).trans_eq (by
    rw [probReal_univ, mul_one])
  refine norm_integral_sub_integral_le_of_moments_eq hμ hν h1 h2
    (g' := fun t => f' (update x k t)) (g'' := fun t => f'' (update x k t))
    (fun t => ?_) (fun t => ?_) (hL x)
  · simpa using hf (update x k t)
  · simpa using hf' (update x k t)

/-- **The Lindeberg replacement theorem.** Let `x` and `y` be two vectors with independent
coordinates, such that `x k` and `y k` have the same mean, the same second moment and finite third
moments. If the second derivative of `f` in the coordinate `k` is `L k`-Lipschitz at `0` in this
coordinate, then `‖𝔼 f(x) - 𝔼 f(y)‖ ≤ ∑ₖ (L k / 6) (𝔼 |x k|³ + 𝔼 |y k|³)`. -/
theorem norm_integral_pi_sub_integral_pi_le_of_moments_eq
    {μ ν : ι → Measure ℝ} [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)]
    (hμ : ∀ k, Integrable (fun x => |x| ^ 3) (μ k)) (hν : ∀ k, Integrable (fun x => |x| ^ 3) (ν k))
    (h1 : ∀ k, ∫ x, x ∂μ k = ∫ x, x ∂ν k) (h2 : ∀ k, ∫ x, x ^ 2 ∂μ k = ∫ x, x ^ 2 ∂ν k)
    {f : (ι → ℝ) → E} {f' f'' : ι → (ι → ℝ) → E} {L : ι → ℝ}
    (hfi : ∀ s : Finset ι, Integrable f (Measure.pi (s.piecewise μ ν)))
    (hf : ∀ k x, HasDerivAt (fun t => f (update x k t)) (f' k x) (x k))
    (hf' : ∀ k x, HasDerivAt (fun t => f' k (update x k t)) (f'' k x) (x k))
    (hL : ∀ k x t, ‖f'' k (update x k t) - f'' k (update x k 0)‖ ≤ L k * |t|) :
    ‖(∫ x, f x ∂Measure.pi μ) - ∫ x, f x ∂Measure.pi ν‖ ≤
      ∑ k, L k / 6 * ((∫ x, |x| ^ 3 ∂μ k) + ∫ x, |x| ^ 3 ∂ν k) := by
  suffices key : ∀ s : Finset ι, ‖(∫ x, f x ∂Measure.pi (s.piecewise μ ν)) -
      ∫ x, f x ∂Measure.pi ν‖ ≤
        ∑ k ∈ s, L k / 6 * ((∫ x, |x| ^ 3 ∂μ k) + ∫ x, |x| ^ 3 ∂ν k) by
    simpa using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have : ∀ i, IsProbabilityMeasure (s.piecewise μ ν i) := fun i =>
      s.piecewise_cases μ ν (fun ρ => IsProbabilityMeasure ρ) inferInstance inferInstance
    have e1 : (insert k s).piecewise μ ν = update (s.piecewise μ ν) k (μ k) :=
      Finset.piecewise_insert ..
    have e2 : update (s.piecewise μ ν) k (ν k) = s.piecewise μ ν := by
      rw [← Finset.piecewise_eq_of_notMem s μ ν hk, update_eq_self]
    have step := norm_integral_pi_update_sub_le_of_moments_eq (s.piecewise μ ν) k (hμ k) (hν k)
      (h1 k) (h2 k) (e1 ▸ hfi (insert k s)) (e2.symm ▸ hfi s) (hf k) (hf' k) (hL k)
    rw [← e1, e2] at step
    rw [Finset.sum_insert hk]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add step ih)

end Lindeberg

end ProbabilityTheory
