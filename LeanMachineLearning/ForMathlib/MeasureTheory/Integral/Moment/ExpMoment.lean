/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpSqBound

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.MemLpZero
public import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Moments from exponential moments

Conversely, bounds on all power moments give an exponential moment
(`MeasureTheory.integral_integral_exp_le_of_forall_moment_le`).

On a probability space, `1 + c x ≤ exp (c x)` turns an exponential moment bound
`∫ exp (c X) ≤ C` into the first moment bound `c ∫ X ≤ C - 1`.  The pointwise inequality is
stated for an arbitrary integrand `Z`, so that it also applies to conditional expectations.

All moments of a nonnegative variable `X` are controlled by its exponential moment: if
`∫ exp X ≤ exp C` then `∫ X ^ k ≤ 2 ^ k (k ^ k + C ^ k)`
(`MeasureTheory.integral_pow_le_of_integral_exp_le`), from the pointwise bound
`x ^ k ≤ k ^ k exp x` (`Real.pow_le_natCast_pow_mul_exp`) and its shifted form
`Real.pow_le_two_pow_mul_natCast_pow_mul_exp_sub_add_pow`. Its reciprocal forms are
`exp (-B) ≤ k! / B ^ k ≤ (k / B) ^ k` (`TauCeti.exp_neg_le_factorial_div_pow`,
`Real.exp_neg_le_natCast_div_pow`). An exponential moment of `X² / K` bounds the even moments,
`∫ X ^ (2k) ≤ k! K ^ k ∫ exp (X² / K)`
(`MeasureTheory.integral_pow_two_mul_le_of_integrable_exp_sq`), and for `X ≥ 0` and `c > 0`,
`∫ X ^ r ≤ r! / c ^ r ∫ exp (c X)`
(`MeasureTheory.integral_pow_le_factorial_div_pow_mul_integral_exp`, with a two-level version for
random Gibbs averages).

Conversely, `L^p` membership of `exp (c X)` follows from integrability of `exp (p c X)`, for any
measure (`ProbabilityTheory.memLp_exp_mul_of_integrable_exp_mul`).

By Jensen's inequality, an exponential moment bounds those with a smaller factor: if
`∫ exp f ≤ exp B` and `0 ≤ s ≤ 1`, then `∫ exp (s f) ≤ exp (s B)`
(`integral_exp_mul_le_exp_mul_of_integral_exp_le`).
-/

@[expose] public section

open MeasureTheory

/-- **Jensen's inequality for exponential moments:** if `∫ exp f ≤ exp B` and `0 ≤ s ≤ 1`, then
`exp (s f)` is integrable and `∫ exp (s f) ≤ exp (s B)`. -/
lemma integral_exp_mul_le_exp_mul_of_integral_exp_le
    {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} {s B : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hf : Integrable (fun x => Real.exp (f x)) μ) (hB : ∫ x, Real.exp (f x) ∂μ ≤ Real.exp B) :
    Integrable (fun x => Real.exp (s * f x)) μ ∧
      ∫ x, Real.exp (s * f x) ∂μ ≤ Real.exp (s * B) := by
  have h := integral_rpow_le_rpow_integral hs0 hs1
    (ae_of_all _ fun x => (Real.exp_pos (f x)).le) hf
  simp only [← Real.exp_mul, mul_comm _ s] at h
  refine ⟨h.1, h.2.trans ((Real.rpow_le_rpow (integral_nonneg fun _ => (Real.exp_pos _).le) hB
    hs0).trans_eq ?_)⟩
  rw [← Real.exp_mul, mul_comm]

/-- `x ^ k ≤ k ^ k * exp x` for `x ≥ 0` (Talagrand, Eq. (3.20)). -/
theorem Real.pow_le_natCast_pow_mul_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k ≤ (k : ℝ) ^ k * Real.exp x :=
  (Real.pow_le_factorial_mul_exp hx k).trans
    (mul_le_mul_of_nonneg_right (mod_cast Nat.factorial_le_pow k) (Real.exp_pos _).le)

/-- `x ^ k ≤ 2 ^ (k - 1) (k ^ k exp (x - C) + C ^ k)` for `x, C ≥ 0` and `k ≥ 1`: apply
`x ^ k ≤ k ^ k exp x` to the excess of `x` over `C`. -/
theorem Real.pow_le_two_pow_mul_natCast_pow_mul_exp_sub_add_pow {x C : ℝ} (hx : 0 ≤ x)
    (hC : 0 ≤ C) {k : ℕ} (hk : k ≠ 0) :
    x ^ k ≤ 2 ^ (k - 1) * ((k : ℝ) ^ k * Real.exp (x - C) + C ^ k) := by
  have hpow : max (x - C) 0 ^ k ≤ (k : ℝ) ^ k * Real.exp (x - C) := by
    rcases le_total (x - C) 0 with h | h
    · rw [max_eq_right h, zero_pow hk]; positivity
    · rw [max_eq_left h]; exact Real.pow_le_natCast_pow_mul_exp h k
  calc x ^ k ≤ (max (x - C) 0 + C) ^ k :=
        pow_le_pow_left₀ hx (sub_le_iff_le_add.1 (le_max_left _ _)) k
    _ ≤ 2 ^ (k - 1) * (max (x - C) 0 ^ k + C ^ k) := add_pow_le (le_max_right _ _) hC k
    _ ≤ _ := by gcongr

/-- `exp (-B) ≤ (k / B) ^ k` for `B > 0` (Talagrand, Eq. (3.41)). -/
theorem Real.exp_neg_le_natCast_div_pow {B : ℝ} (hB : 0 < B) (k : ℕ) :
    Real.exp (-B) ≤ ((k : ℝ) / B) ^ k :=
  (TauCeti.exp_neg_le_factorial_div_pow hB k).trans <| by
    rw [div_pow]
    gcongr
    exact_mod_cast Nat.factorial_le_pow k

/-- `exp (-B) ≤ √(k / B) ^ k` for `B > 0`: from `exp (-B) ≤ (k / B) ^ k` when `k / B ≤ 1`, and
`exp (-B) ≤ 1` otherwise. This puts an exponentially small error in the form
`(K k / N) ^ (k / 2)`. -/
theorem Real.exp_neg_le_sqrt_natCast_div_pow {B : ℝ} (hB : 0 < B) (k : ℕ) :
    Real.exp (-B) ≤ √((k : ℝ) / B) ^ k := by
  rcases le_or_gt ((k : ℝ) / B) 1 with h | h
  · refine (Real.exp_neg_le_natCast_div_pow hB k).trans (pow_le_pow_left₀ (by positivity) ?_ k)
    have h0 : 0 ≤ (k : ℝ) / B := by positivity
    calc (k : ℝ) / B = √((k : ℝ) / B) * √((k : ℝ) / B) := (Real.mul_self_sqrt h0).symm
      _ ≤ √((k : ℝ) / B) * 1 := by gcongr; exact Real.sqrt_le_one.2 h
      _ = _ := mul_one _
  · calc Real.exp (-B) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      _ ≤ √((k : ℝ) / B) ^ k := one_le_pow₀ (Real.one_le_sqrt.2 h.le)

/-- **An exponentially rare bad event in the form `(K k / N) ^ (k / 2)`:** for `D ≥ 1`, `N > 0` and
`k ≥ 1`, `(b²) ^ k * (D * exp (-(N / D))) ≤ √(b⁴ D³ k / N) ^ k`. -/
theorem Real.sq_pow_mul_exp_neg_le_sqrt_pow (b : ℝ) {D N : ℝ} (hD : 1 ≤ D) (hN : 0 < N) {k : ℕ}
    (hk : 1 ≤ k) : (b ^ 2) ^ k * (D * Real.exp (-(N / D))) ≤ √(b ^ 4 * D ^ 3 * k / N) ^ k := by
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hexp := Real.exp_neg_le_sqrt_natCast_div_pow (div_pos hN hD0) k
  rw [show (k : ℝ) / (N / D) = D * k / N by field_simp] at hexp
  calc (b ^ 2) ^ k * (D * Real.exp (-(N / D))) ≤ (b ^ 2) ^ k * (D ^ k * √(D * k / N) ^ k) := by
        gcongr
        exact le_self_pow₀ hD (by omega)
    _ = √(b ^ 4 * D ^ 3 * k / N) ^ k := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        rw [show b ^ 4 * D ^ 3 * k / N = (b ^ 2 * D) ^ 2 * (D * k / N) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        ring

/-- **A moment bound in the form `(K k / N) ^ (k / 2)`** from a bound `(a k / N) ^ k` off an
exponentially rare event of probability `≤ D exp (-(N / D))` and the deterministic bound `(b²) ^ k`.
If `E ≤ (a k / N) ^ k + (b²) ^ k * (D exp (-(N / D)))` and `E ≤ (b²) ^ k` then
`E ≤ √((2 (a b² + b⁴ D³) + a b²) k / N) ^ k`: the first bound is used when `a k / N ≤ b²`, the
second otherwise. -/
theorem Real.le_sqrt_pow_of_le_pow_add_sq_pow_mul_exp {E a b D N : ℝ} (ha : 0 ≤ a) (hD : 1 ≤ D)
    (hN : 0 < N) {k : ℕ} (hk : 1 ≤ k)
    (h₁ : E ≤ (a * k / N) ^ k + (b ^ 2) ^ k * (D * Real.exp (-(N / D))))
    (h₂ : E ≤ (b ^ 2) ^ k) : E ≤ √((2 * (a * b ^ 2 + b ^ 4 * D ^ 3) + a * b ^ 2) * k / N) ^ k := by
  have hkN : 0 ≤ (k : ℝ) / N := by positivity
  set K := 2 * (a * b ^ 2 + b ^ 4 * D ^ 3) + a * b ^ 2 with hK
  rcases le_or_gt (a * k / N) (b ^ 2) with hsmall | hlarge
  · have hfirst : (a * k / N) ^ k ≤ √(a * b ^ 2 * k / N) ^ k := by
      gcongr
      rw [Real.le_sqrt (by positivity) (by positivity)]
      calc (a * k / N) ^ 2 = (a * k / N) * (a * k / N) := sq _
        _ ≤ (a * k / N) * b ^ 2 := mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = a * b ^ 2 * k / N := by ring
    refine h₁.trans ((add_le_add hfirst (Real.sq_pow_mul_exp_neg_le_sqrt_pow b hD hN hk)).trans
      ((pow_add_pow_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by omega)).trans ?_))
    gcongr
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have e1 := Real.sq_sqrt (show 0 ≤ a * b ^ 2 * k / N by positivity)
    have e2 := Real.sq_sqrt (show 0 ≤ b ^ 4 * D ^ 3 * k / N by positivity)
    have hlin : 2 * (a * b ^ 2 * k / N + b ^ 4 * D ^ 3 * k / N) ≤ K * k / N := by
      rw [hK, show 2 * (a * b ^ 2 * k / N + b ^ 4 * D ^ 3 * k / N) =
        2 * (a * b ^ 2 + b ^ 4 * D ^ 3) * (k / N) by ring, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg b]) hkN
    refine le_trans ?_ hlin
    nlinarith [sq_nonneg (√(a * b ^ 2 * k / N) - √(b ^ 4 * D ^ 3 * k / N))]
  · refine h₂.trans ?_
    calc (b ^ 2) ^ k = √(b ^ 4) ^ k := by
          rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
      _ ≤ √(b ^ 2 * (a * k / N)) ^ k := by
          gcongr
          rw [show b ^ 4 = b ^ 2 * b ^ 2 by ring]
          exact mul_le_mul_of_nonneg_left hlarge.le (sq_nonneg _)
      _ ≤ √(K * k / N) ^ k := by
          gcongr
          rw [show b ^ 2 * (a * k / N) = a * b ^ 2 * (k / N) by ring, mul_div_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hkN
          rw [hK]; nlinarith [sq_nonneg b, show 0 ≤ b ^ 4 * D ^ 3 by positivity,
            show 0 ≤ a * b ^ 2 by positivity]

/-- `exp (-B) * z ^ (2 k) ≤ (z ^ 2 * k / B) ^ k` for `B > 0` and every real `z`: the exponential
decay absorbs an even power. -/
theorem Real.exp_neg_mul_pow_two_mul_le {B : ℝ} (hB : 0 < B) (z : ℝ) (k : ℕ) :
    Real.exp (-B) * z ^ (2 * k) ≤ (z ^ 2 * k / B) ^ k := by
  refine (mul_le_mul_of_nonneg_right (Real.exp_neg_le_natCast_div_pow hB k)
    ((even_two_mul k).pow_nonneg z)).trans_eq ?_
  rw [pow_mul, ← mul_pow]
  congr 1
  ring

namespace MeasureTheory

/-- If `1 + c * Y ≤ Z` almost everywhere on a probability space, then
`1 + c * ∫ Y ≤ ∫ Z`. -/
theorem one_add_mul_integral_le_integral_of_ae {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y Z : Ω → ℝ} (c : ℝ) (hY : Integrable Y μ)
    (hZ : Integrable Z μ) (h : ∀ᵐ ω ∂μ, 1 + c * Y ω ≤ Z ω) :
    1 + c * ∫ ω, Y ω ∂μ ≤ ∫ ω, Z ω ∂μ := by
  have hint : ∫ ω, (1 + c * Y ω) ∂μ ≤ ∫ ω, Z ω ∂μ :=
    integral_mono_ae ((integrable_const 1).add (hY.const_mul c)) hZ h
  rwa [integral_add (integrable_const 1) (hY.const_mul c), integral_const, integral_const_mul,
    probReal_univ, one_smul] at hint

/-- If `1 + c * Y ≤ Z` pointwise on a probability space, then `1 + c * ∫ Y ≤ ∫ Z`. -/
theorem one_add_mul_integral_le_integral {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y Z : Ω → ℝ} (c : ℝ) (hY : Integrable Y μ) (hZ : Integrable Z μ)
    (h : ∀ ω, 1 + c * Y ω ≤ Z ω) : 1 + c * ∫ ω, Y ω ∂μ ≤ ∫ ω, Z ω ∂μ :=
  one_add_mul_integral_le_integral_of_ae c hY hZ (ae_of_all _ h)

/-- `1 + c ∫ X ≤ ∫ exp (c X)` on a probability space. -/
theorem one_add_mul_integral_le_integral_exp {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (c : ℝ) (hX : Integrable X μ)
    (hexp : Integrable (fun ω => Real.exp (c * X ω)) μ) :
    1 + c * ∫ ω, X ω ∂μ ≤ ∫ ω, Real.exp (c * X ω) ∂μ :=
  one_add_mul_integral_le_integral c hX hexp fun ω => by
    simpa [add_comm] using Real.add_one_le_exp (c * X ω)

/-- **Two-level version:** for a family of probability measures `μ ω` indexed by a probability
space, `1 + c 𝔼 ∫ X dμ ≤ 𝔼 ∫ exp (c X) dμ`, with integrability under `μ ω` needed only for
almost every `ω`. -/
theorem one_add_mul_integral_integral_le_of_ae {Ω Γ : Type*} {mΩ : MeasurableSpace Ω}
    {mΓ : MeasurableSpace Γ} {P : Measure Ω} [IsProbabilityMeasure P] {μ : Ω → Measure Γ}
    [∀ ω, IsProbabilityMeasure (μ ω)] {X : Γ → ℝ} (c : ℝ) (hX : ∀ᵐ ω ∂P, Integrable X (μ ω))
    (hexp : ∀ᵐ ω ∂P, Integrable (fun σ => Real.exp (c * X σ)) (μ ω))
    (hJX : Integrable (fun ω => ∫ σ, X σ ∂μ ω) P)
    (hJexp : Integrable (fun ω => ∫ σ, Real.exp (c * X σ) ∂μ ω) P) :
    1 + c * ∫ ω, ∫ σ, X σ ∂μ ω ∂P ≤ ∫ ω, ∫ σ, Real.exp (c * X σ) ∂μ ω ∂P :=
  one_add_mul_integral_le_integral_of_ae c hJX hJexp (by
    filter_upwards [hX, hexp] with ω h1 h2 using one_add_mul_integral_le_integral_exp c h1 h2)

/-- **Two-level version:** for a family of probability measures `μ ω` indexed by a probability
space, `1 + c 𝔼 ∫ X dμ ≤ 𝔼 ∫ exp (c X) dμ`.  This is the passage from an exponential moment of a
random Gibbs average to its second moment. -/
theorem one_add_mul_integral_integral_le {Ω Γ : Type*} {mΩ : MeasurableSpace Ω}
    {mΓ : MeasurableSpace Γ} {P : Measure Ω} [IsProbabilityMeasure P] {μ : Ω → Measure Γ}
    [∀ ω, IsProbabilityMeasure (μ ω)] {X : Γ → ℝ} (c : ℝ) (hX : ∀ ω, Integrable X (μ ω))
    (hexp : ∀ ω, Integrable (fun σ => Real.exp (c * X σ)) (μ ω))
    (hJX : Integrable (fun ω => ∫ σ, X σ ∂μ ω) P)
    (hJexp : Integrable (fun ω => ∫ σ, Real.exp (c * X σ) ∂μ ω) P) :
    1 + c * ∫ ω, ∫ σ, X σ ∂μ ω ∂P ≤ ∫ ω, ∫ σ, Real.exp (c * X σ) ∂μ ω ∂P :=
  one_add_mul_integral_integral_le_of_ae c (ae_of_all _ hX) (ae_of_all _ hexp) hJX hJexp

/-- **First moment from an exponential moment, two-level form.**  For probability measures,
a nonnegative `X` and `0 < c₀ ≤ c`, the bound `𝔼 ∫ exp (c X) dμ ≤ C` gives
`𝔼 ∫ X dμ ≤ (C - 1) / c₀`. -/
theorem integral_integral_le_of_integral_integral_exp_le {Ω Γ : Type*} {mΩ : MeasurableSpace Ω}
    {mΓ : MeasurableSpace Γ} {P : Measure Ω} [IsProbabilityMeasure P] {μ : Ω → Measure Γ}
    [∀ ω, IsProbabilityMeasure (μ ω)] {X : Γ → ℝ} (hX0 : ∀ σ, 0 ≤ X σ) {c c₀ C : ℝ}
    (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (hX : ∀ ω, Integrable X (μ ω))
    (hexp : ∀ ω, Integrable (fun σ => Real.exp (c * X σ)) (μ ω))
    (hJX : Integrable (fun ω => ∫ σ, X σ ∂μ ω) P)
    (hJexp : Integrable (fun ω => ∫ σ, Real.exp (c * X σ) ∂μ ω) P)
    (hC : ∫ ω, ∫ σ, Real.exp (c * X σ) ∂μ ω ∂P ≤ C) :
    ∫ ω, ∫ σ, X σ ∂μ ω ∂P ≤ (C - 1) / c₀ := by
  have hint := one_add_mul_integral_integral_le c hX hexp hJX hJexp
  have hnn : 0 ≤ ∫ ω, ∫ σ, X σ ∂μ ω ∂P := integral_nonneg fun ω => integral_nonneg fun σ => hX0 σ
  rw [le_div_iff₀ hc₀]
  nlinarith [mul_le_mul_of_nonneg_left hc hnn]

/-- `x ^ r ≤ r! / c ^ r * exp (c x)` for `x ≥ 0` and `c > 0`. -/
theorem _root_.Real.pow_le_factorial_div_pow_mul_exp {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) (r : ℕ) :
    x ^ r ≤ r.factorial / c ^ r * Real.exp (c * x) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm, ← mul_pow]
  exact Real.pow_le_factorial_mul_exp (mul_nonneg hc.le hx) r

/-- **All moments are finite if one exponential moment is:** for `X ≥ 0` a.e. and `c > 0`, the
powers of `X` are integrable as soon as `exp (c X)` is. The measure may be infinite. -/
theorem integrable_pow_of_integrable_exp_mul {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    {X : Ω → ℝ} (hX0 : 0 ≤ᵐ[μ] X) {c : ℝ} (hc : 0 < c)
    (hint : Integrable (fun ω => Real.exp (c * X ω)) μ) (r : ℕ) :
    Integrable (fun ω => X ω ^ r) μ := by
  have hX : AEMeasurable X μ := by
    simpa [hc.ne'] using (Real.aemeasurable_of_aemeasurable_exp hint.1.aemeasurable).const_mul c⁻¹
  refine (hint.const_mul (r.factorial / c ^ r)).mono' (hX.pow_const r).aestronglyMeasurable
    (hX0.mono fun ω h => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg h r)]
  exact Real.pow_le_factorial_div_pow_mul_exp h hc r

/-- **Moments from an exponential moment, factorial form.**  For `X ≥ 0` a.e. and `c > 0`, `∫ X ^ r
≤ r! / c ^ r * ∫ exp (c X)` as soon as `exp (c X)` is integrable. The powers of `X` are then
integrable by `integrable_pow_of_integrable_exp_mul`. -/
theorem integral_pow_le_factorial_div_pow_mul_integral_exp {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : Ω → ℝ} (hX0 : 0 ≤ᵐ[μ] X) {c : ℝ} (hc : 0 < c)
    (hint : Integrable (fun ω => Real.exp (c * X ω)) μ) (r : ℕ) :
    ∫ ω, X ω ^ r ∂μ ≤ r.factorial / c ^ r * ∫ ω, Real.exp (c * X ω) ∂μ := by
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (hX0.mono fun ω h => pow_nonneg h r) (hint.const_mul _)
    (hX0.mono fun ω h => Real.pow_le_factorial_div_pow_mul_exp h hc r)

/-- **Two-level version:** for a family of measures `μ ω` and a nonnegative `X`,
`𝔼 ∫ X ^ r dμ ≤ r! / c ^ r * 𝔼 ∫ exp (c X) dμ` for `c > 0`.  This passes from an exponential
moment of a random Gibbs average to all its moments. -/
theorem integral_integral_pow_le_factorial_div_pow_mul {Ω Γ : Type*} {mΩ : MeasurableSpace Ω}
    {mΓ : MeasurableSpace Γ} {P : Measure Ω} {μ : Ω → Measure Γ} {X : Γ → ℝ}
    (hX0 : ∀ σ, 0 ≤ X σ) {c : ℝ} (hc : 0 < c)
    (hexp : ∀ ω, Integrable (fun σ => Real.exp (c * X σ)) (μ ω))
    (hJexp : Integrable (fun ω => ∫ σ, Real.exp (c * X σ) ∂μ ω) P) (r : ℕ) :
    ∫ ω, ∫ σ, X σ ^ r ∂μ ω ∂P ≤ r.factorial / c ^ r * ∫ ω, ∫ σ, Real.exp (c * X σ) ∂μ ω ∂P := by
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg
    (ae_of_all _ fun ω => integral_nonneg fun σ => pow_nonneg (hX0 σ) r) (hJexp.const_mul _)
    (ae_of_all _ fun ω => integral_pow_le_factorial_div_pow_mul_integral_exp
      (ae_of_all _ hX0) hc (hexp ω) r)

/-- **Moments from the exponential moment** (Talagrand, Lemma 3.1.8, Eq. (3.29)): on a
probability space, if `X ≥ 0` and `∫ exp X ≤ exp C`, then `∫ X ^ k ≤ 2 ^ k (k ^ k + C ^ k)`.
The inequality `0 ≤ C` is a consequence of the hypotheses. -/
theorem integral_pow_le_of_integral_exp_le {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX0 : 0 ≤ᵐ[μ] X)
    (hint : Integrable (fun ω => Real.exp (X ω)) μ) {C : ℝ}
    (hC : ∫ ω, Real.exp (X ω) ∂μ ≤ Real.exp C) (k : ℕ) :
    Integrable (fun ω => X ω ^ k) μ ∧
      ∫ ω, X ω ^ k ∂μ ≤ 2 ^ k * ((k : ℝ) ^ k + C ^ k) := by
  have hXm : AEMeasurable X μ := Real.aemeasurable_of_aemeasurable_exp hint.1.aemeasurable
  have hC0 : 0 ≤ C := by
    have h1 : (1 : ℝ) ≤ ∫ ω, Real.exp (X ω) ∂μ := by
      have := integral_mono_ae (integrable_const (1 : ℝ)) hint
        (hX0.mono fun ω h => Real.one_le_exp h)
      simpa using this
    exact Real.one_le_exp_iff.1 (h1.trans hC)
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hpt : ∀ᵐ ω ∂μ, X ω ^ k ≤
      2 ^ (k - 1) * ((k : ℝ) ^ k * (Real.exp (-C) * Real.exp (X ω)) + C ^ k) :=
    hX0.mono fun ω h => by
      rw [← Real.exp_add, neg_add_eq_sub]
      exact Real.pow_le_two_pow_mul_natCast_pow_mul_exp_sub_add_pow h hC0 hk
  have hi : Integrable (fun ω => (k : ℝ) ^ k * (Real.exp (-C) * Real.exp (X ω))) μ :=
    (hint.const_mul _).const_mul _
  have hdom := (hi.add (integrable_const (C ^ k))).const_mul (2 ^ (k - 1))
  have hXk : Integrable (fun ω => X ω ^ k) μ :=
    hdom.mono' (hXm.pow_const k).aestronglyMeasurable (by
      filter_upwards [hpt, hX0] with ω h h0
      rwa [Real.norm_of_nonneg (pow_nonneg h0 k)])
  refine ⟨hXk, (integral_mono_ae hXk hdom hpt).trans ?_⟩
  have h1 : Real.exp (-C) * ∫ ω, Real.exp (X ω) ∂μ ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos C), mul_one]
    exact hC
  have h2 : (k : ℝ) ^ k * (Real.exp (-C) * ∫ ω, Real.exp (X ω) ∂μ) + C ^ k ≤
      (k : ℝ) ^ k + C ^ k := by
    gcongr
    exact mul_le_of_le_one_right (by positivity) h1
  have h3 : ∫ ω, 2 ^ (k - 1) * ((k : ℝ) ^ k * (Real.exp (-C) * Real.exp (X ω)) + C ^ k) ∂μ =
      2 ^ (k - 1) * ((k : ℝ) ^ k * (Real.exp (-C) * ∫ ω, Real.exp (X ω) ∂μ) + C ^ k) := by
    rw [integral_const_mul, integral_add hi (integrable_const _)]
    simp [integral_const_mul]
  refine h3.trans_le (mul_le_mul (pow_le_pow_right₀ one_le_two (Nat.sub_le k 1)) h2 ?_ ?_)
  · have := (integral_nonneg fun ω => (Real.exp_pos (X ω)).le : 0 ≤ ∫ ω, Real.exp (X ω) ∂μ)
    positivity
  · positivity

/-- A quadratic exponential moment yields each even norm moment. -/
theorem memLp_two_mul_of_integrable_exp_sq_norm {Γ E : Type*} [MeasurableSpace Γ]
    [NormedAddCommGroup E] {μ : Measure Γ} {X : Γ → E} (hX : AEStronglyMeasurable X μ) {K : ℝ}
    (hK : 0 < K) (hexp : Integrable (fun x => Real.exp (‖X x‖ ^ 2 / K)) μ) (n : ℕ) :
    MemLp X (2 * n : ℕ) μ := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- `exp ≥ 1`, so integrability of the exponential forces `μ` to be finite
    have h1 : Integrable (fun _ => (1 : ℝ)) μ :=
      hexp.mono' aestronglyMeasurable_const (ae_of_all _ fun x => by
        rw [norm_one]; exact Real.one_le_exp (by positivity))
    have := (integrable_const_iff_isFiniteMeasure one_ne_zero).1 h1
    simpa using hX.memLp_zero
  rw [← integrable_norm_rpow_iff hX (by exact_mod_cast mul_ne_zero two_ne_zero hn)
    (ENNReal.natCast_ne_top _)]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  refine (hexp.const_mul (n.factorial * K ^ n)).mono' (hX.norm.pow _) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact Real.pow_two_mul_le_factorial_mul_exp_sq_div _ hK n

/-- An exponential moment of `X² / K` controls the even moments of `X`:
`∫ X ^ (2k) ≤ k! K^k ∫ exp (X² / K)`. -/
theorem integral_pow_two_mul_le_of_integrable_exp_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) {K : ℝ} (hK : 0 < K)
    (hexp : Integrable (fun ω => Real.exp (X ω ^ 2 / K)) μ) (k : ℕ) :
    Integrable (fun ω => X ω ^ (2 * k)) μ ∧
      ∫ ω, X ω ^ (2 * k) ∂μ ≤ k.factorial * K ^ k * ∫ ω, Real.exp (X ω ^ 2 / K) ∂μ := by
  have hpt (ω : Ω) := Real.pow_two_mul_le_factorial_mul_exp_sq_div (X ω) hK k
  have hint : Integrable (fun ω => X ω ^ (2 * k)) μ :=
    (hexp.const_mul _).mono' (hX.pow _) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg ((even_two_mul k).pow_nonneg _)]
      exact hpt ω)
  refine ⟨hint, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hint (hexp.const_mul _) hpt

/-- An exponential moment of the squared norm controls shifted even moments of the norm. The
variable may take values in any normed group. -/
theorem integrable_one_add_norm_pow_of_integrable_exp_sq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {X : Ω → E} (hX : AEStronglyMeasurable X μ) {K : ℝ}
    (hK : 0 < K) (h : Integrable (fun x => Real.exp (‖X x‖ ^ 2 / K)) μ) (m : ℕ) :
    Integrable (fun x => (1 + ‖X x‖) ^ (2 * m)) μ := by
  let A : ℝ := K ^ m * (m.factorial : ℝ)
  refine (h.const_mul (2 ^ (2 * m - 1) * (1 + A))).mono'
    ((by fun_prop : Continuous fun x : ℝ => (1 + x) ^ (2 * m)).comp_aestronglyMeasurable hX.norm)
    (ae_of_all _ fun x => ?_)
  have hpow : ‖X x‖ ^ (2 * m) ≤ A * Real.exp (‖X x‖ ^ 2 / K) := by
    simpa only [A, mul_comm (K ^ m)] using
      Real.pow_two_mul_le_factorial_mul_exp_sq_div ‖X x‖ hK m
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    (1 + ‖X x‖) ^ (2 * m) ≤ 2 ^ (2 * m - 1) * (1 + ‖X x‖ ^ (2 * m)) := by
      simpa only [one_pow] using add_pow_le zero_le_one (norm_nonneg (X x)) (2 * m)
    _ ≤ 2 ^ (2 * m - 1) * (Real.exp (‖X x‖ ^ 2 / K) + A * Real.exp (‖X x‖ ^ 2 / K)) :=
      mul_le_mul_of_nonneg_left (add_le_add (Real.one_le_exp (by positivity)) hpow) (by positivity)
    _ = _ := by ring

/-- An exponential moment of a square controls shifted even moments of its absolute value. The
real case of `integrable_one_add_norm_pow_of_integrable_exp_sq`. -/
theorem integrable_one_add_abs_pow_of_integrable_exp_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) {K : ℝ} (hK : 0 < K)
    (h : Integrable (fun x => Real.exp (X x ^ 2 / K)) μ) (m : ℕ) :
    Integrable (fun x => (1 + |X x|) ^ (2 * m)) μ := by
  simpa only [Real.norm_eq_abs] using integrable_one_add_norm_pow_of_integrable_exp_sq hX hK
    (by simpa only [Real.norm_eq_abs, sq_abs] using h) m

/-- **Exponential moment from power moments, two-level form.**  Let `Y ≥ 0` on a finite space and
let `μ ω` be probability measures.  If `𝔼 ∫ Y ^ k / k! dμ ≤ m k` and the partial sums of `m` are at
most `S`, then `𝔼 ∫ exp Y dμ ≤ S`. -/
theorem integral_integral_exp_le_of_forall_moment_le {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [Finite X] [MeasurableSingletonClass X] {P : Measure Ω}
    {μ : Ω → Measure X} [∀ ω, IsProbabilityMeasure (μ ω)]
    (hμ : ∀ Φ : X → ℝ, Integrable (fun ω => ∫ x, Φ x ∂μ ω) P) {Y : X → ℝ} (hY : ∀ x, 0 ≤ Y x)
    {m : ℕ → ℝ} {S : ℝ} (hm : ∀ n, ∑ k ∈ Finset.range n, m k ≤ S)
    (h : ∀ k, ∫ ω, ∫ x, Y x ^ k / k.factorial ∂μ ω ∂P ≤ m k) :
    ∫ ω, ∫ x, Real.exp (Y x) ∂μ ω ∂P ≤ S := by
  have := Fintype.ofFinite X
  set F : ℕ → X → ℝ := fun n x => ∑ k ∈ Finset.range n, Y x ^ k / k.factorial with hF
  have hF0 (n : ℕ) (x : X) : 0 ≤ F n x :=
    Finset.sum_nonneg fun k _ => div_nonneg (pow_nonneg (hY x) _) (Nat.cast_nonneg _)
  have hlim (x : X) : Filter.Tendsto (fun n => F n x) Filter.atTop (nhds (Real.exp (Y x))) := by
    simpa [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (Y x)).tendsto_sum_nat
  have htendsto : Filter.Tendsto (fun n => ∫ ω, ∫ x, F n x ∂μ ω ∂P) Filter.atTop
      (nhds (∫ ω, ∫ x, Real.exp (Y x) ∂μ ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (hμ (F n)).aestronglyMeasurable) (hμ fun x => Real.exp (Y x))
      (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · rw [Real.norm_of_nonneg (integral_nonneg (hF0 n))]
      exact integral_mono .of_finite .of_finite fun x => Real.sum_le_exp_of_nonneg (hY x) n
    · simp only [integral_fintype Integrable.of_finite]
      exact tendsto_finsetSum _ fun x _ => (hlim x).const_smul _
  refine le_of_tendsto' htendsto fun n => ?_
  have hsum (ω : Ω) : ∫ x, F n x ∂μ ω =
      ∑ k ∈ Finset.range n, ∫ x, Y x ^ k / k.factorial ∂μ ω :=
    integral_finsetSum _ fun _ _ => .of_finite
  simp only [hsum]
  rw [integral_finsetSum _ fun k _ => hμ _]
  exact (Finset.sum_le_sum fun k _ => h k).trans (hm n)

end MeasureTheory

namespace ProbabilityTheory

/-- If `exp ((p * c) * X)` is integrable for some `p > 0`, then `exp (c * X)` lies in `L^p`, for
any measure. No measurability of `X` is needed: `exp (c X) = exp (p c X) ^ (1 / p)` is a.e.
strongly measurable because `exp (p c X)` is integrable. -/
lemma memLp_exp_mul_of_integrable_exp_mul
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {p c : ℝ} (hp : 0 < p)
    (hi : Integrable (fun ω => Real.exp ((p * c) * X ω)) μ) :
    MemLp (fun ω => Real.exp (c * X ω)) (ENNReal.ofReal p) μ := by
  have hm : AEStronglyMeasurable (fun ω => Real.exp (c * X ω)) μ := by
    refine (hi.aestronglyMeasurable.aemeasurable.pow_const p⁻¹).aestronglyMeasurable.congr
      (.of_forall fun ω => ?_)
    simp only [← Real.exp_mul]
    congr 1
    field_simp
  refine (integrable_norm_rpow_iff hm (by simpa using hp) ENNReal.ofReal_ne_top).1 ?_
  convert hi using 1
  funext ω
  rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_mul]
  congr 1
  ring

end ProbabilityTheory
