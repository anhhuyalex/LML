/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The finite time Sylvester identity

In a real Banach algebra, `∫₀ᵗ e^(-sa) (a x + x b) e^(-sb) ds = x - e^(-ta) x e^(-tb)`. No
stability or normality is assumed. Applied to matrices it gives the covariance at time `t` of a
linear Langevin sampler with any skew part.

The infinite time version for stable matrices is Tau Ceti's `Matrix.lyapunovIntegral_spec`.

## Main results

* `intervalIntegral_exp_neg_smul_mul_mul_exp_neg_smul`: the identity.
* `intervalIntegral_exp_sub_smul_neg_mul_mul_exp_sub_smul_neg`: the two time version.
* `Complex.intervalIntegral_exp_neg_mul_sub_mul_exp_neg_mul_sub`: the scalar case, which is the
  entry of the two time covariance in an eigenbasis.
* `Matrix.two_smul_intervalIntegral_exp_mul_mul_exp_transpose`: the two time covariance from a
  solution of the Lyapunov equation.
* `Matrix.two_smul_intervalIntegral_langevin_covariance`: for `a = (D + S) Σ⁻¹` with `D`
  symmetric and `S` skew, `2 ∫₀ᵗ e^(-sa) D e^(-s aᵀ) ds = Σ - e^(-ta) Σ e^(-t aᵀ)`. This is the
  covariance (H.96)-(H.112) of Zavatone-Veth, *Statistical mechanics of Bayesian inference and
  learning in neural networks* (2024), for the sampler of Y.-A. Ma, T. Chen and E. Fox (2015)
  started at a point.
-/

public section

open NormedSpace

/-- **The finite time Sylvester identity** in a real Banach algebra. -/
theorem intervalIntegral_exp_neg_smul_mul_mul_exp_neg_smul {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (a b x : 𝔸) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, exp (s • -a) * (a * x + x * b) * exp (s • -b)
      = x - exp (t • -a) * x * exp (t • -b) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => -(exp (s • -a) * x * exp (s • -b)))
      (exp (s • -a) * (a * x + x * b) * exp (s • -b)) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => exp (s • -a)) (exp (s • -a) * -a) s :=
      hasDerivAt_exp_smul_const (-a) s
    have h2 : HasDerivAt (fun s : ℝ => exp (s • -b)) (-b * exp (s • -b)) s :=
      hasDerivAt_exp_smul_const' (-b) s
    refine ((h1.mul_const x).fun_mul h2).fun_neg.congr_deriv ?_
    noncomm_ring
  have hcont : Continuous fun s : ℝ => exp (s • -a) * (a * x + x * b) * exp (s • -b) := by
    let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    have h : ∀ c : 𝔸, Continuous fun s : ℝ => exp (s • c) := fun _ =>
      exp_continuous.comp (by fun_prop)
    exact ((h _).mul continuous_const).mul (h _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hcont.intervalIntegrable _ _)]
  simp only [zero_smul, exp_zero, one_mul, mul_one]
  abel

/-- **The two time Sylvester identity** in a real Banach algebra: the lag `t - t'` factors out on
the left. -/
theorem intervalIntegral_exp_sub_smul_neg_mul_mul_exp_sub_smul_neg {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (a b x : 𝔸) (t t' : ℝ) :
    ∫ s in (0 : ℝ)..t', exp ((t - s) • -a) * (a * x + x * b) * exp ((t' - s) • -b)
      = exp ((t - t') • -a) * (x - exp (t' • -a) * x * exp (t' • -b)) := by
  let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have hsplit : ∀ s : ℝ, exp ((t - s) • -a) * (a * x + x * b) * exp ((t' - s) • -b)
      = exp ((t - t') • -a) *
        (exp ((t' - s) • -a) * (a * x + x * b) * exp ((t' - s) • -b)) := fun s => by
    have h : (t - s) • -a = (t - t') • -a + (t' - s) • -a := by
      rw [← add_smul, sub_add_sub_cancel]
    rw [h, exp_add_of_commute (((Commute.refl (-a)).smul_left _).smul_right _)]
    simp only [mul_assoc]
  have hcont : Continuous fun s : ℝ =>
      exp ((t' - s) • -a) * (a * x + x * b) * exp ((t' - s) • -b) := by
    have h : ∀ c : 𝔸, Continuous fun s : ℝ => exp ((t' - s) • c) := fun _ =>
      exp_continuous.comp (by fun_prop)
    exact ((h _).mul continuous_const).mul (h _)
  have hmul := (ContinuousLinearMap.mul ℝ 𝔸 (exp ((t - t') • -a))).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 t')
  simp only [ContinuousLinearMap.mul_apply'] at hmul
  simp only [hsplit]
  rw [hmul, intervalIntegral.integral_comp_sub_left
    (fun u : ℝ => exp (u • -a) * (a * x + x * b) * exp (u • -b)), sub_self, sub_zero,
    intervalIntegral_exp_neg_smul_mul_mul_exp_neg_smul]

/-- The two time integral of two complex exponentials. The rates add, so for a normal drift with
eigenvalues `a` and `b` the second rate is the conjugate eigenvalue. -/
theorem Complex.intervalIntegral_exp_neg_mul_sub_mul_exp_neg_mul_sub {a b : ℂ} (hab : a + b ≠ 0)
    (t t' : ℝ) :
    ∫ s in (0 : ℝ)..t', Complex.exp (-a * (t - s)) * Complex.exp (-b * (t' - s))
      = (Complex.exp (-a * (t - t')) - Complex.exp (-a * t - b * t')) / (a + b) := by
  have h := intervalIntegral_exp_sub_smul_neg_mul_mul_exp_sub_smul_neg a b (a + b)⁻¹ t t'
  have h1 : a * (a + b)⁻¹ + (a + b)⁻¹ * b = 1 := by
    rw [mul_comm a, ← mul_add, inv_mul_cancel₀ hab]
  have h2 : ∀ (r : ℝ) (c : ℂ), NormedSpace.exp (r • -c) = Complex.exp (-c * r) := fun r c => by
    rw [← Complex.exp_eq_exp_ℂ, Complex.real_smul, mul_comm]
  simp only [h1, mul_one, h2, Complex.ofReal_sub] at h
  have h3 : Complex.exp (-a * t - b * t') =
      Complex.exp (-a * (t - t')) * (Complex.exp (-a * t') * Complex.exp (-b * t')) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    ring_nf
  rw [h, h3]
  ring

namespace Matrix

open scoped Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Two time covariance of a linear Langevin process** ((H.82)-(H.83) of the thesis): for a
solution `C` of the Lyapunov equation `A C + C Aᵀ = 2 D`. No stability or normality of `A` is
assumed. -/
theorem two_smul_intervalIntegral_exp_mul_mul_exp_transpose {A C D : Matrix n n ℝ}
    (hsum : A * C + C * Aᵀ = (2 : ℝ) • D) (t t' : ℝ) :
    (2 : ℝ) • ∫ s in (0 : ℝ)..t', exp ((t - s) • -A) * D * exp ((t' - s) • -Aᵀ)
      = exp ((t - t') • -A) * (C - exp (t' • -A) * C * exp (t' • -Aᵀ)) := by
  rw [← intervalIntegral_exp_sub_smul_neg_mul_mul_exp_sub_smul_neg A Aᵀ C t t', hsum,
    ← intervalIntegral.integral_smul]
  simp only [mul_smul_comm, smul_mul_assoc]

/-- **Covariance of a linear Langevin sampler at time `t`** ((H.96)-(H.112) of the thesis): the
skew part `S` changes the dynamics but not the stationary covariance `C`. -/
theorem two_smul_intervalIntegral_langevin_covariance {C D S : Matrix n n ℝ} (hC : C.IsSymm)
    (hdet : IsUnit C.det) (hD : D.IsSymm) (hS : Sᵀ = -S) (t : ℝ) :
    (2 : ℝ) • ∫ s in (0 : ℝ)..t,
        exp (s • -((D + S) * C⁻¹)) * D * exp (s • -((D + S) * C⁻¹)ᵀ)
      = C - exp (t • -((D + S) * C⁻¹)) * C * exp (t • -((D + S) * C⁻¹)ᵀ) := by
  have hsum : (D + S) * C⁻¹ * C + C * ((D + S) * C⁻¹)ᵀ = (2 : ℝ) • D := by
    rw [transpose_mul, transpose_nonsing_inv, hC.eq, transpose_add, hD.eq, hS,
      nonsing_inv_mul_cancel_right _ _ hdet, mul_nonsing_inv_cancel_left _ _ hdet, two_smul]
    abel
  have h := two_smul_intervalIntegral_exp_mul_mul_exp_transpose hsum t t
  simp only [sub_self, zero_smul, exp_zero, one_mul] at h
  rw [← h]
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
    (fun u : ℝ => exp (u • -((D + S) * C⁻¹)) * D * exp (u • -((D + S) * C⁻¹)ᵀ)) t
  rw [sub_self, sub_zero] at hsub
  exact hsub.symm

end Matrix
