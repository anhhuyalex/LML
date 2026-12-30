/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Interpolation.Parameter
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianPrice

/-!
# Gaussian interpolation for smooth functionals

Let `X` and `Y` be independent centered Gaussian vectors on a finite index set `κ` with covariance
matrices `A` and `B`.  Along the trigonometric path `Z_s = cos s X + sin s Y` the expectation of a
smooth bounded functional `F` has derivative
`(d/ds) 𝔼 F (Z_s) = sin s cos s ∑_{l,k} (B_{lk} - A_{lk}) 𝔼 ∂_k ∂_l F (Z_s)`,
by Gaussian integration by parts (the smooth counterpart of
`ProbabilityTheory.hasDerivAt_integral_log_sum_exp_trig`, which treats `F = log ∑ exp`).
Integrating over `s ∈ [0, π/2]` gives the Lipschitz dependence of Gaussian expectations on the
covariance, `|𝔼 F (Y) - 𝔼 F (X)| ≤ ½ ∑_{l,k} |B_{lk} - A_{lk}| ‖∂_k ∂_l F‖_∞`.

## Main declarations

* `ProbabilityTheory.hasDerivAt_integral_comp_trig`: the derivative along the path.
* `ProbabilityTheory.hasDerivAt_integral_comp_trig_dotProduct`: the same for linear forms of two
  independent standard Gaussian vectors.
* `ProbabilityTheory.abs_integral_comp_sub_le`: the covariance comparison.
* `ProbabilityTheory.integral_comp_le_of_sum_covariance_mul_nonneg`: **Kahane's lemma**.
* `ProbabilityTheory.integral_comp_le_of_covariance_le`: **Slepian's lemma** for a general `C²` test
  function `F` with `∂_k ∂_l F ≥ 0` for `l ≠ k` and exponentially bounded value, gradient and
  Hessian ([Talagrand, Prop. 1.3.3]).

The comparison of free energies `𝔼 log ∑ₐ exp (· + h)` is in `GaussianFreeEnergyComparison.lean`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.2.
* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, §1.3 and §1.5.
-/

@[expose] public section

open MeasureTheory Finset
open scoped Real

namespace ProbabilityTheory

variable {κ Ω : Type*} [Fintype κ] [DecidableEq κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

variable {X Y : κ → Ω → ℝ}

/-- **Derivative of a smooth Gaussian functional along the trigonometric path.**  For independent
centered Gaussian vectors `X`, `Y` (jointly Gaussian with `𝔼 X Y = 0`) and a `C²` functional `F`
whose value, gradient and Hessian grow at most exponentially in `‖y‖₁`, the derivative of
`s ↦ 𝔼 F (cos s X + sin s Y)` at `t` is
`sin t cos t ∑_{l,k} (𝔼 Y_l Y_k - 𝔼 X_l X_k) 𝔼 ∂_k ∂_l F (Z_t)` for `Z_t = cos t X + sin t Y`.
This is `hasDerivAt_integral_comp_trig_param` with a constant parameter. -/
theorem hasDerivAt_integral_comp_trig
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ l, ∫ ω, X l ω ∂P = 0) (hY : ∀ l, ∫ ω, Y l ω ∂P = 0)
    (h0 : ∀ l k, ∫ ω, X l ω * Y k ω ∂P = 0) {F : (κ → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {C₀ c₀ : ℝ} (hF0 : ∀ y, |F y| ≤ C₀ * Real.exp (c₀ * ∑ l, |y l|)) {D : κ → ℝ} {c₁ : ℝ}
    (hF1 : ∀ l y, |fderiv ℝ F y (Pi.single l 1)| ≤ D l * Real.exp (c₁ * ∑ l, |y l|))
    {D2 : κ → κ → ℝ} {c₂ : ℝ}
    (hF2 : ∀ k l y, |fderiv ℝ (fun y => fderiv ℝ F y (Pi.single l 1)) y (Pi.single k 1)| ≤
      D2 k l * Real.exp (c₂ * ∑ l, |y l|)) (t : ℝ) :
    HasDerivAt (fun s => ∫ ω, F (fun l => Real.cos s * X l ω + Real.sin s * Y l ω) ∂P)
      (Real.sin t * Real.cos t * ∑ l, ∑ k, ((∫ ω, Y l ω * Y k ω ∂P) - ∫ ω, X l ω * X k ω ∂P) *
        ∫ ω, fderiv ℝ (fun y => fderiv ℝ F y (Pi.single l 1))
          (fun m => Real.cos t * X m ω + Real.sin t * Y m ω) (Pi.single k 1) ∂P) t := by
  have hG : ContDiff ℝ 2 fun p : ℝ × (κ → ℝ) => F p.2 := hF.comp contDiff_snd
  have hd (c : ℝ) (y w : κ → ℝ) :
      fderiv ℝ (fun p : ℝ × (κ → ℝ) => F p.2) (c, y) (0, w) = fderiv ℝ F y w :=
    (fderiv_section_apply (hG.differentiable two_ne_zero) c y w).symm
  have h := hasDerivAt_integral_comp_trig_param hXY hX hY h0 hG (τ := fun _ => (0 : ℝ))
    (τ' := fun _ => 0) (fun s => hasDerivAt_const s 0) (fun _ => hF0)
    (fun c l y => by rw [hd]; exact hF1 l y) (Cτ := 0) (cτ := 0)
    (fun s y => by simp [← Prod.zero_eq_mk]) t hF2
  simpa [← Prod.zero_eq_mk] using h

/-- **Lipschitz dependence of Gaussian expectations on the covariance.**  For independent centered
Gaussian vectors `X`, `Y` and a `C²` functional `F` with bounded value, gradient and Hessian,
`|𝔼 F (Y) - 𝔼 F (X)| ≤ ½ ∑_{l,k} |𝔼 Y_l Y_k - 𝔼 X_l X_k| ‖∂_k ∂_l F‖_∞`. -/
theorem abs_integral_comp_sub_le
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ l, ∫ ω, X l ω ∂P = 0) (hY : ∀ l, ∫ ω, Y l ω ∂P = 0)
    (h0 : ∀ l k, ∫ ω, X l ω * Y k ω ∂P = 0) {F : (κ → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) {B : ℝ}
    (hF0 : ∀ y, |F y| ≤ B) {D : κ → ℝ} (hF1 : ∀ l y, |fderiv ℝ F y (Pi.single l 1)| ≤ D l)
    {D2 : κ → κ → ℝ}
    (hF2 : ∀ k l y, |fderiv ℝ (fun y => fderiv ℝ F y (Pi.single l 1)) y (Pi.single k 1)| ≤
      D2 k l) :
    |∫ ω, F (fun l => Y l ω) ∂P - ∫ ω, F (fun l => X l ω) ∂P| ≤
      (1 / 2) * ∑ l, ∑ k, |(∫ ω, Y l ω * Y k ω ∂P) - ∫ ω, X l ω * X k ω ∂P| * D2 k l := by
  have hP := hXY.isProbabilityMeasure
  have hd := fun s => hasDerivAt_integral_comp_trig hXY hX hY h0 hF
    (C₀ := B) (c₀ := 0) (fun y => by simpa using hF0 y) (D := D) (c₁ := 0)
    (fun l y => by simpa using hF1 l y) (D2 := D2) (c₂ := 0)
    (fun k l y => by simpa using hF2 k l y) s
  have h := Real.abs_sub_le_half_of_abs_deriv_le
    (φ := fun s => ∫ ω, F (fun l => Real.cos s * X l ω + Real.sin s * Y l ω) ∂P)
    (K := ∑ l, ∑ k, |(∫ ω, Y l ω * Y k ω ∂P) - ∫ ω, X l ω * X k ω ∂P| * D2 k l) hd
    (fun s hs => by
      have hsin : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1
        (hs.2.trans (by linarith [Real.pi_pos]))
      have hcos : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
      rw [abs_mul, abs_of_nonneg (mul_nonneg hsin hcos), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hsin hcos)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := norm_integral_le_of_norm_le_const (μ := P) (C := D2 k l)
        (f := fun ω => fderiv ℝ (fun y => fderiv ℝ F y (Pi.single l 1))
          (fun m => Real.cos s * X m ω + Real.sin s * Y m ω) (Pi.single k 1))
        (ae_of_all _ fun ω => by simpa using hF2 k l _)
      simpa using this)
  simp only [Real.cos_zero, Real.sin_zero, Real.sin_pi_div_two, Real.cos_pi_div_two] at h
  simpa [mul_comm, div_eq_inv_mul] using h

/-- **Kahane's comparison lemma** for Gaussian vectors ([Kahane, 1986]; Mei, STAT 260 lecture notes,
Lecture 13).  Let `X`, `Y` be independent centered Gaussian vectors (jointly Gaussian with
`𝔼 X Y = 0`; this is no restriction, as only the two laws matter) and `F` a `C²` functional whose
value, gradient and Hessian grow at most exponentially in `‖y‖₁`.  If
`0 ≤ ∑_{l,k} (𝔼 Y_l Y_k - 𝔼 X_l X_k) ∂_k ∂_l F(y)` for every `y`, then `𝔼 F(X) ≤ 𝔼 F(Y)`: along
`Z_s = cos s X + sin s Y` the derivative of `s ↦ 𝔼 F(Z_s)` is `sin s cos s` times the expectation
of this sum at `Z_s` (`hasDerivAt_integral_comp_trig`).  No relation between the variances is
assumed.  Tau Ceti's `TauCeti.Probability.integral_le_integral_multivariateGaussian_of_sum_nonneg`
is the case of a bounded second derivative. -/
theorem integral_comp_le_of_sum_covariance_mul_nonneg
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ l, ∫ ω, X l ω ∂P = 0) (hY : ∀ l, ∫ ω, Y l ω ∂P = 0)
    (h0 : ∀ l k, ∫ ω, X l ω * Y k ω ∂P = 0) {F : (κ → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hsum : ∀ y, 0 ≤ ∑ l, ∑ k, ((∫ ω, Y l ω * Y k ω ∂P) - ∫ ω, X l ω * X k ω ∂P) *
      fderiv ℝ (fun y => fderiv ℝ F y (Pi.single l 1)) y (Pi.single k 1))
    {C₀ c₀ : ℝ} (hF0 : ∀ y, |F y| ≤ C₀ * Real.exp (c₀ * ∑ l, |y l|)) {D : κ → ℝ} {c₁ : ℝ}
    (hF1 : ∀ l y, |fderiv ℝ F y (Pi.single l 1)| ≤ D l * Real.exp (c₁ * ∑ l, |y l|))
    {D2 : κ → κ → ℝ} {c₂ : ℝ}
    (hF2 : ∀ k l y, |fderiv ℝ (fun y => fderiv ℝ F y (Pi.single l 1)) y (Pi.single k 1)| ≤
      D2 k l * Real.exp (c₂ * ∑ l, |y l|)) :
    ∫ ω, F (fun l => X l ω) ∂P ≤ ∫ ω, F (fun l => Y l ω) ∂P := by
  have hd := fun s => hasDerivAt_integral_comp_trig hXY hX hY h0 hF hF0 hF1 hF2 s
  have h := Real.le_of_deriv_nonneg_of_sin_cos hd fun s hsin hcos => by
    refine mul_nonneg (mul_nonneg hsin hcos) ?_
    -- `Z_s` is a linear image of `(X, Y)`, hence Gaussian, so the Hessian terms are integrable
    have hZ : HasGaussianLaw
        (fun ω m => Real.cos s * X m ω + Real.sin s * Y m ω) P :=
      hXY.map_fun (ContinuousLinearMap.pi fun m : κ =>
        Real.cos s • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ⊕ κ => ℝ) (Sum.inl m) +
          Real.sin s • ContinuousLinearMap.proj (Sum.inr m))
    have hint (l k : κ) : Integrable (fun ω =>
        fderiv ℝ (fun y => fderiv ℝ F y (Pi.single l 1))
          (fun m => Real.cos s * X m ω + Real.sin s * Y m ω) (Pi.single k 1)) P := by
      have hFl : ContDiff ℝ 1 fun y => fderiv ℝ F y (Pi.single l 1) :=
        (hF.fderiv_right le_rfl).clm_apply contDiff_const
      exact integrable_comp_of_exp_growth hZ
        ((hFl.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable (hF2 k l)
    refine (integral_nonneg (μ := P) fun ω => hsum
      fun m => Real.cos s * X m ω + Real.sin s * Y m ω).trans_eq ?_
    rw [integral_finsetSum univ fun l _ =>
      integrable_finsetSum univ fun k _ => (hint l k).const_mul _]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_finsetSum univ fun k _ => (hint l k).const_mul _]
    exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  simpa using h

/-- **Slepian's lemma for a general test function** ([Talagrand, Prop. 1.3.3]).  Let `X`, `Y` be
independent centered Gaussian vectors (jointly Gaussian with `𝔼 X Y = 0`) with the same variances,
`𝔼 X_l² = 𝔼 Y_l²`, and `𝔼 X_l X_k ≤ 𝔼 Y_l Y_k` for `l ≠ k`.  If `F` is `C²` with
`∂_k ∂_l F ≥ 0` for `l ≠ k` and its value, gradient and Hessian grow at most exponentially in
`‖y‖₁`, then `𝔼 F(X) ≤ 𝔼 F(Y)`.  (With the book's notation `u = Y`, `v = X`.)  This is the case of
`integral_comp_le_of_sum_covariance_mul_nonneg` in which every term of the sum is nonnegative. -/
theorem integral_comp_le_of_covariance_le
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ l, ∫ ω, X l ω ∂P = 0) (hY : ∀ l, ∫ ω, Y l ω ∂P = 0)
    (h0 : ∀ l k, ∫ ω, X l ω * Y k ω ∂P = 0)
    (hdiag : ∀ l, ∫ ω, Y l ω * Y l ω ∂P = ∫ ω, X l ω * X l ω ∂P)
    (hle : ∀ l k, l ≠ k → ∫ ω, X l ω * X k ω ∂P ≤ ∫ ω, Y l ω * Y k ω ∂P)
    {F : (κ → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hmix : ∀ l k y, l ≠ k →
      0 ≤ fderiv ℝ (fun y => fderiv ℝ F y (Pi.single l 1)) y (Pi.single k 1))
    {C₀ c₀ : ℝ} (hF0 : ∀ y, |F y| ≤ C₀ * Real.exp (c₀ * ∑ l, |y l|)) {D : κ → ℝ} {c₁ : ℝ}
    (hF1 : ∀ l y, |fderiv ℝ F y (Pi.single l 1)| ≤ D l * Real.exp (c₁ * ∑ l, |y l|))
    {D2 : κ → κ → ℝ} {c₂ : ℝ}
    (hF2 : ∀ k l y, |fderiv ℝ (fun y => fderiv ℝ F y (Pi.single l 1)) y (Pi.single k 1)| ≤
      D2 k l * Real.exp (c₂ * ∑ l, |y l|)) :
    ∫ ω, F (fun l => X l ω) ∂P ≤ ∫ ω, F (fun l => Y l ω) ∂P := by
  refine integral_comp_le_of_sum_covariance_mul_nonneg hXY hX hY h0 hF (fun y => ?_) hF0 hF1 hF2
  refine Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun k _ => ?_
  by_cases hlk : l = k
  · subst hlk
    simp [hdiag]
  · exact mul_nonneg (sub_nonneg.2 (hle l k hlk)) (hmix l k y hlk)

section Gram

open scoped Matrix

variable {K K' : Type*} [Fintype K] [Fintype K']

/-- **Derivative along the trigonometric path of linear forms.**  `hasDerivAt_integral_comp_trig`
for the linear forms `X_l = a_l ⬝ ξ` and `Y_l = a'_l ⬝ ξ'` of two independent standard Gaussian
vectors: the covariances are the Gram matrices of `a` and `a'`. -/
theorem hasDerivAt_integral_comp_trig_dotProduct (a : κ → K → ℝ) (a' : κ → K' → ℝ)
    {F : (κ → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) {C₀ c₀ : ℝ}
    (hF0 : ∀ y, |F y| ≤ C₀ * Real.exp (c₀ * ∑ l, |y l|)) {D : κ → ℝ} {c₁ : ℝ}
    (hF1 : ∀ l y, |fderiv ℝ F y (Pi.single l 1)| ≤ D l * Real.exp (c₁ * ∑ l, |y l|))
    {D2 : κ → κ → ℝ} {c₂ : ℝ}
    (hF2 : ∀ k l y, |fderiv ℝ (fun y => fderiv ℝ F y (Pi.single l 1)) y (Pi.single k 1)| ≤
      D2 k l * Real.exp (c₂ * ∑ l, |y l|)) (t : ℝ) :
    HasDerivAt (fun s => ∫ ω : (K → ℝ) × (K' → ℝ),
        F (fun l => Real.cos s * (a l ⬝ᵥ ω.1) + Real.sin s * (a' l ⬝ᵥ ω.2))
        ∂((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => gaussianReal 0 1)))
      (Real.sin t * Real.cos t * ∑ l, ∑ k, (a' l ⬝ᵥ a' k - a l ⬝ᵥ a k) *
        ∫ ω : (K → ℝ) × (K' → ℝ), fderiv ℝ (fun y => fderiv ℝ F y (Pi.single l 1))
          (fun m => Real.cos t * (a m ⬝ᵥ ω.1) + Real.sin t * (a' m ⬝ᵥ ω.2)) (Pi.single k 1)
          ∂((Measure.pi fun _ => gaussianReal 0 1).prod
            (Measure.pi fun _ => gaussianReal 0 1))) t := by
  set P : Measure (K → ℝ) := Measure.pi fun _ => gaussianReal 0 1 with hP
  set P' : Measure (K' → ℝ) := Measure.pi fun _ => gaussianReal 0 1 with hP'
  have hXY : HasGaussianLaw (fun ω s => Sum.elim (fun l (ω : (K → ℝ) × (K' → ℝ)) => a l ⬝ᵥ ω.1)
      (fun l ω => a' l ⬝ᵥ ω.2) s ω) (P.prod P') := by
    convert HasGaussianLaw.sumElim_prod_of_independent (hasGaussianLaw_dotProduct_family a)
      (hasGaussianLaw_dotProduct_family a') using 1
    funext ω s
    cases s <;> rfl
  have hX (l : κ) : ∫ ω, a l ⬝ᵥ ω.1 ∂(P.prod P') = 0 :=
    (integral_prod_fun_fst_of_isProbabilityMeasure P P' fun ξ => a l ⬝ᵥ ξ).trans
      (integral_dotProduct_pi_gaussianReal _)
  have hY (l : κ) : ∫ ω, a' l ⬝ᵥ ω.2 ∂(P.prod P') = 0 :=
    (integral_prod_fun_snd_of_isProbabilityMeasure P P' fun ξ => a' l ⬝ᵥ ξ).trans
      (integral_dotProduct_pi_gaussianReal _)
  have h0 (l k : κ) : ∫ ω, a l ⬝ᵥ ω.1 * (a' k ⬝ᵥ ω.2) ∂(P.prod P') = 0 := by
    rw [integral_prod_mul (fun ξ => a l ⬝ᵥ ξ) fun ξ => a' k ⬝ᵥ ξ,
      integral_dotProduct_pi_gaussianReal, zero_mul]
  have hXX (l k : κ) : ∫ ω, a l ⬝ᵥ ω.1 * (a k ⬝ᵥ ω.1) ∂(P.prod P') = a l ⬝ᵥ a k :=
    (integral_prod_fun_fst_of_isProbabilityMeasure P P' fun ξ => a l ⬝ᵥ ξ * (a k ⬝ᵥ ξ)).trans
      (integral_dotProduct_mul_dotProduct_pi_gaussianReal _ _)
  have hYY (l k : κ) : ∫ ω, a' l ⬝ᵥ ω.2 * (a' k ⬝ᵥ ω.2) ∂(P.prod P') = a' l ⬝ᵥ a' k :=
    (integral_prod_fun_snd_of_isProbabilityMeasure P P' fun ξ => a' l ⬝ᵥ ξ * (a' k ⬝ᵥ ξ)).trans
      (integral_dotProduct_mul_dotProduct_pi_gaussianReal _ _)
  have h := hasDerivAt_integral_comp_trig hXY hX hY h0 hF hF0 hF1 hF2 t
  simpa only [hXX, hYY] using h

/-- **Gaussian expectations depend Lipschitz-continuously on the Gram matrix.**  For families of
vectors `a l ∈ ℝ^K` and `a' l ∈ ℝ^K'` and a `C²` functional `F` with bounded value, gradient and
Hessian, with `ξ`, `ξ'` standard Gaussian vectors,
`|𝔼 F ((a' l ⬝ᵥ ξ')_l) - 𝔼 F ((a l ⬝ᵥ ξ)_l)| ≤ ½ ∑_{l,k} |a' l ⬝ᵥ a' k - a l ⬝ᵥ a k| ‖∂_k ∂_l F‖_∞`.
-/
theorem abs_integral_dotProduct_sub_le (a : κ → K → ℝ) (a' : κ → K' → ℝ) {F : (κ → ℝ) → ℝ}
    (hF : ContDiff ℝ 2 F) {B : ℝ} (hF0 : ∀ y, |F y| ≤ B) {D : κ → ℝ}
    (hF1 : ∀ l y, |fderiv ℝ F y (Pi.single l 1)| ≤ D l) {D2 : κ → κ → ℝ}
    (hF2 : ∀ k l y, |fderiv ℝ (fun y => fderiv ℝ F y (Pi.single l 1)) y (Pi.single k 1)| ≤
      D2 k l) :
    |∫ ξ', F (fun l => a' l ⬝ᵥ ξ') ∂(Measure.pi fun _ : K' => gaussianReal 0 1) -
        ∫ ξ, F (fun l => a l ⬝ᵥ ξ) ∂(Measure.pi fun _ : K => gaussianReal 0 1)| ≤
      (1 / 2) * ∑ l, ∑ k, |a' l ⬝ᵥ a' k - a l ⬝ᵥ a k| * D2 k l := by
  -- both vectors are linear forms of one standard Gaussian vector on `K ⊕ K'`
  set P : Measure (K ⊕ K' → ℝ) := Measure.pi fun _ => gaussianReal 0 1 with hP
  obtain ⟨a1, ha1⟩ : ∃ a1 : κ → K ⊕ K' → ℝ, ∀ l, a1 l = Sum.elim (a l) fun _ => 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a2 : κ → K ⊕ K' → ℝ, ∀ l, a2 l = Sum.elim (fun _ => 0) (a' l) :=
    ⟨_, fun _ => rfl⟩
  have hdot1 : ∀ l k, a1 l ⬝ᵥ a1 k = a l ⬝ᵥ a k := fun l k => by
    simp [ha1, dotProduct, Fintype.sum_sum_type]
  have hdot2 : ∀ l k, a2 l ⬝ᵥ a2 k = a' l ⬝ᵥ a' k := fun l k => by
    simp [ha2, dotProduct, Fintype.sum_sum_type]
  have hdot12 : ∀ l k, a1 l ⬝ᵥ a2 k = 0 := fun l k => by
    simp [ha1, ha2, dotProduct, Fintype.sum_sum_type]
  have hfam : HasGaussianLaw (fun (ξ : K ⊕ K' → ℝ) (s : κ ⊕ κ) =>
      (Sum.elim a1 a2 s) ⬝ᵥ ξ) P := hasGaussianLaw_dotProduct_family (Sum.elim a1 a2)
  have hXY : HasGaussianLaw (fun ξ s => Sum.elim (fun l (ξ : K ⊕ K' → ℝ) => a1 l ⬝ᵥ ξ)
      (fun l ξ => a2 l ⬝ᵥ ξ) s ξ) P := by
    have e : (fun (ξ : K ⊕ K' → ℝ) (s : κ ⊕ κ) => Sum.elim (fun l (ξ : K ⊕ K' → ℝ) =>
        a1 l ⬝ᵥ ξ) (fun l ξ => a2 l ⬝ᵥ ξ) s ξ) = fun ξ s => (Sum.elim a1 a2 s) ⬝ᵥ ξ := by
      funext ξ s
      rcases s with l | l <;> rfl
    rw [e]
    exact hfam
  have hX : ∀ l, ∫ ξ, a1 l ⬝ᵥ ξ ∂P = 0 := fun l => integral_dotProduct_pi_gaussianReal _
  have hY : ∀ l, ∫ ξ, a2 l ⬝ᵥ ξ ∂P = 0 := fun l => integral_dotProduct_pi_gaussianReal _
  have h0 : ∀ l k, ∫ ξ, a1 l ⬝ᵥ ξ * (a2 k ⬝ᵥ ξ) ∂P = 0 := fun l k => by
    rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal, hdot12]
  have key := abs_integral_comp_sub_le (X := fun l (ξ : K ⊕ K' → ℝ) => a1 l ⬝ᵥ ξ)
    (Y := fun l ξ => a2 l ⬝ᵥ ξ) hXY hX hY h0 hF hF0 hF1 hF2
  beta_reduce at key
  simp only [hP, integral_dotProduct_mul_dotProduct_pi_gaussianReal, hdot1, hdot2] at key
  have hFm : Measurable F := (hF.continuous).measurable
  have hcov1 : ∀ r s, ∫ ξ, a1 r ⬝ᵥ ξ * (a1 s ⬝ᵥ ξ) ∂P = a r ⬝ᵥ a s := fun r s => by
    rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal, hdot1]
  have hcov2 : ∀ r s, ∫ ξ, a2 r ⬝ᵥ ξ * (a2 s ⬝ᵥ ξ) ∂P = a' r ⬝ᵥ a' s := fun r s => by
    rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal, hdot2]
  have hEX := ((identDistrib_dotProduct_family (P := P)
    (X := fun l (ξ : K ⊕ K' → ℝ) => a1 l ⬝ᵥ ξ) a (hasGaussianLaw_dotProduct_family a1) hX hcov1)
    |>.comp hFm).integral_eq
  have hEY := ((identDistrib_dotProduct_family (P := P)
    (X := fun l (ξ : K ⊕ K' → ℝ) => a2 l ⬝ᵥ ξ) a' (hasGaussianLaw_dotProduct_family a2) hY hcov2)
    |>.comp hFm).integral_eq
  simp only [Function.comp_def] at hEX hEY
  rw [← hEX, ← hEY]
  exact key

omit [Fintype κ] [DecidableEq κ] in
/-- **Two independent Gaussian blocks as an iterated integral.**  For linear forms of a pair of
independent blocks `(g, ξ)` of i.i.d. standard Gaussians, the iterated integral over `ξ` and then
`g` of a bounded measurable functional is its integral over the combined standard Gaussian vector
on `K ⊕ K'` through the combined linear forms. -/
theorem integral_integral_dotProduct_add [Finite κ] (a₁ : κ → K → ℝ) (a₂ : κ → K' → ℝ)
    {F : (κ → ℝ) → ℝ} (hFm : Measurable F) {B : ℝ} (hFb : ∀ y, |F y| ≤ B) :
    ∫ g, ∫ ξ, F (fun r => a₁ r ⬝ᵥ g + a₂ r ⬝ᵥ ξ) ∂(Measure.pi fun _ : K' => gaussianReal 0 1)
        ∂(Measure.pi fun _ : K => gaussianReal 0 1) =
      ∫ ζ, F (fun r => Sum.elim (a₁ r) (a₂ r) ⬝ᵥ ζ)
        ∂(Measure.pi fun _ : K ⊕ K' => gaussianReal 0 1) := by
  have hfam : HasGaussianLaw (fun (ζ : K ⊕ K' → ℝ) (r : κ) => Sum.elim (a₁ r) (a₂ r) ⬝ᵥ ζ)
      (Measure.pi fun _ : K ⊕ K' => gaussianReal 0 1) :=
    hasGaussianLaw_dotProduct_family fun r => Sum.elim (a₁ r) (a₂ r)
  have h := ((identDistrib_dotProduct_prod (A := κ)
    (X := fun r (ζ : K ⊕ K' → ℝ) => Sum.elim (a₁ r) (a₂ r) ⬝ᵥ ζ) a₁ a₂ hfam
    (fun r => integral_dotProduct_pi_gaussianReal _)
    (fun r s => by
      rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal]
      simp [dotProduct, Fintype.sum_sum_type])).comp hFm).integral_eq
  have hint : Integrable (fun q : (K → ℝ) × (K' → ℝ) => F fun r => a₁ r ⬝ᵥ q.1 + a₂ r ⬝ᵥ q.2)
      ((Measure.pi fun _ : K => gaussianReal 0 1).prod
        (Measure.pi fun _ : K' => gaussianReal 0 1)) :=
    Integrable.of_bound ((hFm.comp (measurable_dotProduct_prod a₁ a₂)).aestronglyMeasurable) B
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hFb _)
  exact (h.trans (integral_prod _ hint)).symm

end Gram

section Pair

/-- The product functional `y ↦ f (y 0) * g (y 1)` on `ℝ²` is `C²` when `f` and `g` are. -/
theorem contDiff_pair_mul {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 fun y : Fin 2 → ℝ => f (y 0) * g (y 1) :=
  (hf.comp (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0)).mul
    (hg.comp (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1))

/-- The partial derivatives of `y ↦ f (y 0) * g (y 1)`. -/
theorem fderiv_pair_mul {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (y : Fin 2 → ℝ) (l : Fin 2) :
    fderiv ℝ (fun y : Fin 2 → ℝ => f (y 0) * g (y 1)) y (Pi.single l 1) =
      if l = 0 then deriv f (y 0) * g (y 1) else f (y 0) * deriv g (y 1) := by
  have h0 : HasFDerivAt (fun y : Fin 2 → ℝ => f (y 0))
      (deriv f (y 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) y :=
    (hf (y 0)).hasDerivAt.comp_hasFDerivAt y (hasFDerivAt_apply 0 y)
  have h1 : HasFDerivAt (fun y : Fin 2 → ℝ => g (y 1))
      (deriv g (y 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) y :=
    (hg (y 1)).hasDerivAt.comp_hasFDerivAt y (hasFDerivAt_apply 1 y)
  rw [(h0.fun_mul h1).fderiv]
  fin_cases l <;> simp [mul_comm]

/-- The second partial derivatives of `y ↦ f (y 0) * g (y 1)`. -/
theorem fderiv_fderiv_pair_mul {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (y : Fin 2 → ℝ) (k l : Fin 2) :
    fderiv ℝ (fun y => fderiv ℝ (fun y : Fin 2 → ℝ => f (y 0) * g (y 1)) y (Pi.single l 1)) y
        (Pi.single k 1) =
      if l = 0 then
        (if k = 0 then deriv (deriv f) (y 0) * g (y 1) else deriv f (y 0) * deriv g (y 1))
      else (if k = 0 then deriv f (y 0) * deriv g (y 1) else f (y 0) * deriv (deriv g) (y 1)) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 hf).2.2.differentiable one_ne_zero
  have hg2 : Differentiable ℝ (deriv g) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 hg).2.2.differentiable one_ne_zero
  have e : (fun y : Fin 2 → ℝ => fderiv ℝ (fun y : Fin 2 → ℝ => f (y 0) * g (y 1)) y
      (Pi.single l 1)) = fun y => if l = 0 then deriv f (y 0) * g (y 1) else
        f (y 0) * deriv g (y 1) := funext fun y => fderiv_pair_mul hf1 hg1 y l
  rw [e]
  fin_cases l
  · simp only [Fin.zero_eta, ite_true]
    rw [fderiv_pair_mul hf2 hg1 y k]
  · simp only [Fin.mk_one, one_ne_zero, ite_false]
    rw [fderiv_pair_mul hf1 hg2 y k]

variable {K K' : Type*} [Fintype K] [Fintype K']

/-- The partial derivatives of `(y₀, y₁) ↦ f y₀ f y₁` are bounded by `M₁ M₀`. -/
theorem abs_fderiv_pair_mul_le {f : ℝ → ℝ} (hf : Differentiable ℝ f) {M0 M1 : ℝ}
    (h0 : ∀ x, |f x| ≤ M0) (h1 : ∀ x, |deriv f x| ≤ M1) (l : Fin 2) (y : Fin 2 → ℝ) :
    |fderiv ℝ (fun y : Fin 2 → ℝ => f (y 0) * f (y 1)) y (Pi.single l 1)| ≤ M1 * M0 := by
  rw [fderiv_pair_mul hf hf]
  split_ifs
  · exact abs_mul_le_mul_of_abs_le (h1 _) (h0 _)
  · rw [mul_comm]; exact abs_mul_le_mul_of_abs_le (h1 _) (h0 _)

/-- The second partial derivatives of `(y₀, y₁) ↦ f y₀ f y₁` are bounded by `M₂ M₀` on the diagonal
and by `M₁²` off the diagonal. -/
theorem abs_fderiv_fderiv_pair_mul_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M0 M1 M2 : ℝ}
    (h0 : ∀ x, |f x| ≤ M0) (h1 : ∀ x, |deriv f x| ≤ M1) (h2 : ∀ x, |deriv (deriv f) x| ≤ M2)
    (k l : Fin 2) (y : Fin 2 → ℝ) :
    |fderiv ℝ (fun y => fderiv ℝ (fun y : Fin 2 → ℝ => f (y 0) * f (y 1)) y (Pi.single l 1)) y
      (Pi.single k 1)| ≤ if k = l then M2 * M0 else M1 * M1 := by
  rw [fderiv_fderiv_pair_mul hf hf]
  fin_cases l <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, one_ne_zero, ite_true,
    ite_false, zero_ne_one, Fin.isValue]
  · exact abs_mul_le_mul_of_abs_le (h2 _) (h0 _)
  · exact abs_mul_le_mul_of_abs_le (h1 _) (h1 _)
  · exact abs_mul_le_mul_of_abs_le (h1 _) (h1 _)
  · rw [mul_comm]; exact abs_mul_le_mul_of_abs_le (h2 _) (h0 _)

/-- **Two linear forms of a Gaussian vector (Talagrand, §1.5).**  For `f ∈ C²` with bounds
`|f| ≤ M₀`, `|f'| ≤ M₁`, `|f''| ≤ M₂` and standard Gaussian vectors `ξ`, `ξ'`,
`|𝔼 f (u' ⬝ᵥ ξ') f (v' ⬝ᵥ ξ') - 𝔼 f (u ⬝ᵥ ξ) f (v ⬝ᵥ ξ)| ≤
  M₁² |u' ⬝ᵥ v' - u ⬝ᵥ v| + ½ M₀ M₂ (|u' ⬝ᵥ u' - u ⬝ᵥ u| + |v' ⬝ᵥ v' - v ⬝ᵥ v|)`. -/
theorem abs_integral_comp_mul_comp_sub_le (u v : K → ℝ) (u' v' : K' → ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f)
    {M0 M1 M2 : ℝ} (h0 : ∀ x, |f x| ≤ M0) (h1 : ∀ x, |deriv f x| ≤ M1)
    (h2 : ∀ x, |deriv (deriv f) x| ≤ M2) :
    |∫ ξ', f (u' ⬝ᵥ ξ') * f (v' ⬝ᵥ ξ') ∂(Measure.pi fun _ : K' => gaussianReal 0 1) -
        ∫ ξ, f (u ⬝ᵥ ξ) * f (v ⬝ᵥ ξ) ∂(Measure.pi fun _ : K => gaussianReal 0 1)| ≤
      M1 ^ 2 * |u' ⬝ᵥ v' - u ⬝ᵥ v| +
        M0 * M2 / 2 * (|u' ⬝ᵥ u' - u ⬝ᵥ u| + |v' ⬝ᵥ v' - v ⬝ᵥ v|) := by
  have key := abs_integral_dotProduct_sub_le (κ := Fin 2) ![u, v] ![u', v']
    (F := fun y : Fin 2 → ℝ => f (y 0) * f (y 1)) (contDiff_pair_mul hf hf)
    (B := M0 * M0) (fun y =>
      abs_mul_le_mul_of_abs_le (h0 _) (h0 _))
    (D := fun _ => M1 * M0) (abs_fderiv_pair_mul_le (hf.differentiable (by norm_num)) h0 h1)
    (D2 := fun k l => if k = l then M2 * M0 else M1 * M1)
    (abs_fderiv_fderiv_pair_mul_le hf h0 h1 h2)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, ite_false,
    one_ne_zero, zero_ne_one, dotProduct_comm v u, dotProduct_comm v' u', Fin.isValue] at key
  refine key.trans (le_of_eq ?_)
  ring

end Pair

/-- A `0/1` indicator minus a weight in `[0, 1]` has absolute value at most `1`. -/
theorem abs_ite_one_sub_le_one {p : Prop} [Decidable p] {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    |(if p then (1 : ℝ) else 0) - w| ≤ 1 := by
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hw.1, hw.2]

end ProbabilityTheory
