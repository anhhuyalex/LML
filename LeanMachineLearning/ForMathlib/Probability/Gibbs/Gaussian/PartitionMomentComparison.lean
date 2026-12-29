/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Interpolation.FunctionOfLogPartition
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint

/-!
# Comparison of the real moments of two Gaussian partition functions

Let `X` and `Y` be centered Gaussian fields on a finite set, let `h` be a bias, and let
`Z_s = ∑ₐ exp (cos s X a + sin s Y a + h a)` for independent copies of `X` and `Y`.  For real `t`
the moment `𝔼 Z_s^t` is the case `W = exp` of `hasDerivAt_integral_comp_log_sum_exp_trig`, since
`Z^t = exp (t log Z)`: the Hessian of `u ↦ (∑ₐ exp (u a + h a))^t` is
`t Z^t (δ_{ab} wₐ + (t - 1) wₐ w_b)` with the Gibbs weights `w`, written below in the equivalent
form `Z^t (t² wₗ wₖ + t wₗ (δ - wₖ))`.

The entries with `a ≠ b` have the sign of `t (t - 1)`.  So if the two fields have equal variances
and ordered covariances, their `t`-th moments are ordered, with a direction that depends on whether
`0 ≤ t ≤ 1`.  This is the form of Slepian's inequality for real moments.  For `log Z` in place of
`Z^t` see `ProbabilityTheory.integral_log_sum_exp_le_of_covariance_le`.

## Main declarations

* `ProbabilityTheory.freeEnergyCompHessian_exp`: the Hessian entry for `W = exp`.
* `ProbabilityTheory.hasDerivAt_integral_exp_mul_log_sum_exp_trig_hessian`: the derivative of
  `s ↦ 𝔼 exp (n log Z_s)` for a real `n`, in covariance (Hessian) form; the first-derivative form
  for the normalized difference `log Z_s - log Z_{π/2}` is
  `ProbabilityTheory.hasDerivAt_integral_exp_mul_log_sum_exp_trig`.
* `ProbabilityTheory.integral_exp_mul_log_sum_exp_le_of_covariance`: the comparison inequality.
* `ProbabilityTheory.integral_exp_mul_log_sum_exp_prod_comparison`: a field on `α × β` compared with
  the independent sum of a field on `α` and a field on `β`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, Springer, 2011, Section 1.13.
-/

@[expose] public section

open MeasureTheory Finset
open scoped Real

namespace ProbabilityTheory

section Interpolation

variable {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {X Y : κ → Ω → ℝ}

omit [Nonempty κ] in
/-- **The Hessian entry for `W = exp`:** `exp (n L) (n² wₗ wₖ + n wₗ (1[l = k] - wₖ))` with the
Gibbs weights `w` and `L = log ∑ₐ exp (y a + h a)`. -/
theorem freeEnergyCompHessian_exp (n : ℝ) (h y : κ → ℝ) (l k : κ) :
    freeEnergyCompHessian Real.exp n h y l k =
      Real.exp (n * Real.log (∑ a, Real.exp (y a + h a))) *
        (n ^ 2 * (Real.exp (y l + h l) / ∑ a, Real.exp (y a + h a)) *
            (Real.exp (y k + h k) / ∑ a, Real.exp (y a + h a)) +
          n * (Real.exp (y l + h l) / (∑ a, Real.exp (y a + h a)) *
            ((if l = k then 1 else 0) - Real.exp (y k + h k) / ∑ a, Real.exp (y a + h a)))) := by
  simp only [freeEnergyCompHessian, Real.deriv_exp]
  ring

/-- **Derivative of the real moment `𝔼 exp (n log Z_s)` along the trigonometric path**
`Z_s = ∑ₐ exp (cos s X a + sin s Y a + h a)`, for every real `n`: at `t` it is
`sin t cos t ∑_{l,k} (𝔼 Y_l Y_k - 𝔼 X_l X_k) 𝔼 [Z_t^n (n² wₗ wₖ + n wₗ (1[l = k] - wₖ))]`
with the Gibbs weights `w` of `Z_t`. -/
theorem hasDerivAt_integral_exp_mul_log_sum_exp_trig_hessian
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ l, ∫ ω, X l ω ∂P = 0) (hY : ∀ l, ∫ ω, Y l ω ∂P = 0)
    (h0 : ∀ l k, ∫ ω, X l ω * Y k ω ∂P = 0) (n : ℝ) (h : κ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∫ ω, Real.exp (n * Real.log (∑ a, Real.exp (Real.cos s * X a ω +
        Real.sin s * Y a ω + h a))) ∂P)
      (Real.sin t * Real.cos t * ∑ l, ∑ k, ((∫ ω, Y l ω * Y k ω ∂P) - ∫ ω, X l ω * X k ω ∂P) *
        ∫ ω, freeEnergyCompHessian Real.exp n h
          (fun m => Real.cos t * X m ω + Real.sin t * Y m ω) l k ∂P) t := by
  have hb (x : ℝ) : |Real.exp x| ≤ 1 * Real.exp (1 * |x|) := by
    rw [one_mul, one_mul, abs_of_pos (Real.exp_pos x)]
    exact Real.exp_le_exp.2 (le_abs_self x)
  exact hasDerivAt_integral_comp_log_sum_exp_trig hXY hX hY h0 Real.contDiff_exp
    (C₀ := 1) (c₀ := 1) (C₁ := 1) (c₁ := 1) (C₂ := 1) (c₂ := 1) hb
    (fun x => by simpa only [Real.deriv_exp] using hb x)
    (fun x => by simpa only [Real.deriv_exp] using hb x) n h t

end Interpolation

section Comparison

/-- **Gaussian comparison for real moments of the partition function.**  Let `X` and `Y` be centered
Gaussian fields on a finite set, possibly on different probability spaces, with equal variances.
If `t (t - 1) (𝔼 Y(a) Y(b) - 𝔼 X(a) X(b)) ≥ 0` for all `a, b`, then
`𝔼 (∑ₐ exp (X(a) + h(a)))^t ≤ 𝔼 (∑ₐ exp (Y(a) + h(a)))^t`. -/
theorem integral_exp_mul_log_sum_exp_le_of_covariance {κ Ω₁ Ω₂ : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : κ → Ω₁ → ℝ} {Y : κ → Ω₂ → ℝ} (hX : HasGaussianLaw (fun ω a => X a ω) P₁)
    (hY : HasGaussianLaw (fun ω a => Y a ω) P₂) (hX0 : ∀ a, ∫ ω, X a ω ∂P₁ = 0)
    (hY0 : ∀ a, ∫ ω, Y a ω ∂P₂ = 0)
    (hdiag : ∀ a, ∫ ω, Y a ω * Y a ω ∂P₂ = ∫ ω, X a ω * X a ω ∂P₁) (t : ℝ)
    (hle : ∀ a b, 0 ≤ t * (t - 1) *
      (∫ ω, Y a ω * Y b ω ∂P₂ - ∫ ω, X a ω * X b ω ∂P₁)) (h : κ → ℝ) :
    ∫ ω, Real.exp (t * Real.log (∑ a, Real.exp (X a ω + h a))) ∂P₁ ≤
      ∫ ω, Real.exp (t * Real.log (∑ a, Real.exp (Y a ω + h a))) ∂P₂ := by
  classical
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  have hfst : ∀ f : Ω₁ → ℝ, ∫ ω, f ω.1 ∂(P₁.prod P₂) = ∫ ω, f ω ∂P₁ := fun f => by
    simp [integral_fun_fst]
  have hsnd : ∀ f : Ω₂ → ℝ, ∫ ω, f ω.2 ∂(P₁.prod P₂) = ∫ ω, f ω ∂P₂ := fun f => by
    simp [integral_fun_snd]
  have hXY : HasGaussianLaw (fun ω s => Sum.elim (fun a (ω : Ω₁ × Ω₂) => X a ω.1)
      (fun a (ω : Ω₁ × Ω₂) => Y a ω.2) s ω) (P₁.prod P₂) := by
    convert hX.sumElim_prod_of_independent hY using 1
    ext ω (a | a) <;> rfl
  have hd := fun s => hasDerivAt_integral_exp_mul_log_sum_exp_trig_hessian hXY
    (fun a => (hfst _).trans (hX0 a)) (fun a => (hsnd _).trans (hY0 a))
    (fun a b => by rw [integral_prod_mul (X a) (Y b), hX0, zero_mul]) t h s
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2))
    (fun s _ => (hd s).differentiableAt.continuousAt.continuousWithinAt)
    (fun s _ => (hd s).differentiableAt.differentiableWithinAt) (fun s hs => by
      rw [interior_Icc] at hs
      rw [(hd s).deriv]
      obtain ⟨hsin, hcos⟩ :=
        Real.sin_nonneg_and_cos_nonneg_of_mem_Icc (Set.Ioo_subset_Icc_self hs)
      refine mul_nonneg (mul_nonneg hsin hcos) (Finset.sum_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => ?_)
      rw [hsnd fun ω => Y a ω * Y b ω, hfst fun ω => X a ω * X b ω]
      by_cases hab : a = b
      · subst hab
        simp [hdiag]
      · simp only [freeEnergyCompHessian_exp, ite_eq_right hab]
        rw [← integral_const_mul]
        refine integral_nonneg fun ω => ?_
        set L : κ → ℝ := fun c => Real.exp (Real.cos s * X c ω.1 + Real.sin s * Y c ω.2 + h c)
        have hL : ∀ c, 0 ≤ L c / ∑ c, L c := fun c =>
          div_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun c _ => Real.exp_nonneg _)
        refine (mul_nonneg (hle a b) (mul_nonneg (Real.exp_nonneg (t * Real.log (∑ c, L c)))
          (mul_nonneg (hL a) (hL b)))).trans_eq ?_
        simp only [L]
        ring)
  have key := hmono ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity : 0 ≤ π / 2)
  simp only [Real.cos_zero, Real.sin_zero, Real.sin_pi_div_two, Real.cos_pi_div_two, zero_mul,
    one_mul, zero_add, add_zero] at key
  rwa [hfst fun ω => Real.exp (t * Real.log (∑ a, Real.exp (X a ω + h a))),
    hsnd fun ω => Real.exp (t * Real.log (∑ a, Real.exp (Y a ω + h a)))] at key

/-- **Real moments of the partition function of two systems.**  Let `Y₁` (indexed by `α`) and `Y₂`
(indexed by `β`) be centered Gaussian fields and let `X` be a centered Gaussian field indexed by
`α × β`, with the variances of the independent sum `Y₁(a) + Y₂(b)` and with smaller covariances.
Then the product of the `t`-th moments of the partition functions of `Y₁` and `Y₂` is at most the
`t`-th moment for `X` if `t (t - 1) ≤ 0`, and at least that moment if `t (t - 1) ≥ 0`. -/
theorem integral_exp_mul_log_sum_exp_prod_comparison {α β Ω Ω₁ Ω₂ : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P : Measure Ω} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : α × β → Ω → ℝ} {Y₁ : α → Ω₁ → ℝ}
    {Y₂ : β → Ω₂ → ℝ} (hX : HasGaussianLaw (fun ω p => X p ω) P)
    (hY₁ : HasGaussianLaw (fun ω a => Y₁ a ω) P₁) (hY₂ : HasGaussianLaw (fun ω b => Y₂ b ω) P₂)
    (hX0 : ∀ p, ∫ ω, X p ω ∂P = 0) (hY₁0 : ∀ a, ∫ ω, Y₁ a ω ∂P₁ = 0)
    (hY₂0 : ∀ b, ∫ ω, Y₂ b ω ∂P₂ = 0)
    (hdiag : ∀ p, ∫ ω, X p ω * X p ω ∂P =
      ∫ ω, Y₁ p.1 ω * Y₁ p.1 ω ∂P₁ + ∫ ω, Y₂ p.2 ω * Y₂ p.2 ω ∂P₂)
    (hle : ∀ p q, ∫ ω, X p ω * X q ω ∂P ≤
      ∫ ω, Y₁ p.1 ω * Y₁ q.1 ω ∂P₁ + ∫ ω, Y₂ p.2 ω * Y₂ q.2 ω ∂P₂)
    (t : ℝ) (b₁ : α → ℝ) (b₂ : β → ℝ) :
    (t * (t - 1) ≤ 0 → (∫ ω, Real.exp (t * Real.log (∑ a, Real.exp (Y₁ a ω + b₁ a))) ∂P₁) *
        ∫ ω, Real.exp (t * Real.log (∑ b, Real.exp (Y₂ b ω + b₂ b))) ∂P₂ ≤
      ∫ ω, Real.exp (t * Real.log (∑ p, Real.exp (X p ω + (b₁ p.1 + b₂ p.2)))) ∂P) ∧
    (0 ≤ t * (t - 1) →
      ∫ ω, Real.exp (t * Real.log (∑ p, Real.exp (X p ω + (b₁ p.1 + b₂ p.2)))) ∂P ≤
      (∫ ω, Real.exp (t * Real.log (∑ a, Real.exp (Y₁ a ω + b₁ a))) ∂P₁) *
        ∫ ω, Real.exp (t * Real.log (∑ b, Real.exp (Y₂ b ω + b₂ b))) ∂P₂) := by
  have := hY₁.isProbabilityMeasure
  have := hY₂.isProbabilityMeasure
  obtain ⟨hY, hY0, hcov⟩ :=
    hY₁.add_prod_of_centered hY₂ hY₁0 hY₂0 (κ := α × β) Prod.fst Prod.snd
  have hprod : ∫ ω : Ω₁ × Ω₂, Real.exp (t * Real.log (∑ p : α × β,
      Real.exp (Y₁ p.1 ω.1 + Y₂ p.2 ω.2 + (b₁ p.1 + b₂ p.2)))) ∂(P₁.prod P₂) =
      (∫ ω, Real.exp (t * Real.log (∑ a, Real.exp (Y₁ a ω + b₁ a))) ∂P₁) *
        ∫ ω, Real.exp (t * Real.log (∑ b, Real.exp (Y₂ b ω + b₂ b))) ∂P₂ := by
    have h₁ (f : α → ℝ) : ∑ a, Real.exp (f a) ≠ 0 := by positivity
    have h₂ (f : β → ℝ) : ∑ b, Real.exp (f b) ≠ 0 := by positivity
    have hs : ∀ ω : Ω₁ × Ω₂, Real.exp (t * Real.log (∑ p : α × β,
        Real.exp (Y₁ p.1 ω.1 + Y₂ p.2 ω.2 + (b₁ p.1 + b₂ p.2)))) =
        Real.exp (t * Real.log (∑ a, Real.exp (Y₁ a ω.1 + b₁ a))) *
          Real.exp (t * Real.log (∑ b, Real.exp (Y₂ b ω.2 + b₂ b))) := fun ω => by
      have h : ∑ p : α × β, Real.exp (Y₁ p.1 ω.1 + Y₂ p.2 ω.2 + (b₁ p.1 + b₂ p.2)) =
          (∑ a, Real.exp (Y₁ a ω.1 + b₁ a)) * ∑ b, Real.exp (Y₂ b ω.2 + b₂ b) := by
        simp only [Fintype.sum_prod_type, Finset.sum_mul_sum, ← Real.exp_add, add_add_add_comm]
      rw [h, Real.log_mul (h₁ _) (h₂ _), mul_add, Real.exp_add]
    simp_rw [hs]
    exact integral_prod_mul (fun ω => Real.exp (t * Real.log (∑ a, Real.exp (Y₁ a ω + b₁ a))))
      fun ω => Real.exp (t * Real.log (∑ b, Real.exp (Y₂ b ω + b₂ b)))
  rw [← hprod]
  exact ⟨fun ht => integral_exp_mul_log_sum_exp_le_of_covariance hY hX hY0 hX0
      (fun p => by rw [hcov, hdiag]) t (fun p q => by
        rw [hcov]
        exact mul_nonneg_of_nonpos_of_nonpos ht (sub_nonpos.2 (hle p q))) _,
    fun ht => integral_exp_mul_log_sum_exp_le_of_covariance hX hY hX0 hY0
      (fun p => by rw [hcov, hdiag]) t (fun p q => by
        rw [hcov]
        exact mul_nonneg ht (sub_nonneg.2 (hle p q))) _⟩

end Comparison

end ProbabilityTheory
