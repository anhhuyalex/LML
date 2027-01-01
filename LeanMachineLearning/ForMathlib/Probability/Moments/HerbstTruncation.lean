/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Basic
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.Probability.Moments.EntropyExpBounds
import LeanMachineLearning.ForMathlib.Probability.Moments.HerbstIteration
import TauCeti.Probability.Concentration.EntropyMethod.Herbst
import TauCeti.Probability.Moments.Basic

/-!
# Herbst's argument with truncations from above

Herbst's argument turns the bound `Ent (exp (s X)) ≤ (s² v / 2) E exp (s X)` into a bound for the
exponential moments of `X`. It needs that the exponential moments are finite. Here the bound for the
entropy is assumed for the truncations `min X n`, whose exponential moments are finite. That the
exponential moments of `X` are finite is then a conclusion, by Fatou's lemma.

## Main results

* `ProbabilityTheory.integrable_and_cgf_le_of_cgf_min_le`: passing from the truncations to `X`.
* `ProbabilityTheory.integrable_and_mgf_le_of_entropy_min_le`: the bound at one point `t`.
* `ProbabilityTheory.hasSubgammaMGF_sub_integral_of_entropy_min_le`: the bound for all `t ≥ 0`.
* `ProbabilityTheory.integrable_and_cgf_le_of_entropy_min_le_integral_mul`: the bound by an
  exponential moment of a random variance proxy.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Proposition 6.1 and the proof of Theorem 6.16.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

/-- A bound for the exponential moments of all truncations `min X n` from above is a bound for the
exponential moment of `X`, which is then finite. -/
theorem integrable_and_cgf_le_of_cgf_min_le (hX : AEMeasurable X μ) {t B : ℝ} (ht : 0 ≤ t)
    (h : ∀ n : ℕ, cgf (fun ω ↦ min (X ω) n) μ t ≤ B) :
    Integrable (fun ω ↦ exp (t * X ω)) μ ∧ cgf X μ t ≤ B := by
  have he (n : ℕ) : Integrable (fun ω ↦ exp (t * min (X ω) n)) μ :=
    integrable_exp_mul_of_le t n ht (hX.min aemeasurable_const)
      (ae_of_all _ fun ω ↦ min_le_right _ _)
  have hlim := integrable_and_integral_exp_le_of_ae_tendsto (l := atTop) (X := fun ω ↦ t * X ω)
    (B := exp B) (Y := fun (n : ℕ) ω ↦ t * min (X ω) n) he (ae_of_all _ fun ω ↦ ?_) fun n ↦ ?_
  · refine ⟨hlim.1, ?_⟩
    rw [cgf, ← log_exp B]
    exact log_le_log (mgf_pos hlim.1) hlim.2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈X ω⌉₊] with n hn
    rw [min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))]
  · rw [← mgf, ← exp_cgf (he n)]
    exact exp_le_exp.2 (h n)

/-- **Herbst's argument with truncations, on a finite interval.** If
`Ent (exp (s min (X, n))) ≤ (s² v / 2) E exp (s min (X, n))` for `0 < s < t` and all `n`, then
`exp (t X)` is integrable and `E exp (t X) ≤ exp (t E X + v t² / 2)`. -/
theorem integrable_and_mgf_le_of_entropy_min_le (hX : Integrable X μ) {v t : ℝ} (ht : 0 ≤ t)
    (h : ∀ n : ℕ, ∀ s ∈ Ioo 0 t, μ.entropy (fun ω ↦ exp (s * min (X ω) n)) ≤
      s ^ 2 * v / 2 * ∫ ω, exp (s * min (X ω) n) ∂μ) :
    Integrable (fun ω ↦ exp (t * X ω)) μ ∧ mgf X μ t ≤ exp (t * ∫ ω, X ω ∂μ + v * t ^ 2 / 2) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hT (n : ℕ) : Integrable (fun ω ↦ min (X ω) n) μ := hX.inf (integrable_const _)
  have he (n : ℕ) : Integrable (fun ω ↦ exp (t * min (X ω) n)) μ :=
    integrable_exp_mul_of_le t n ht.le (hT n).aemeasurable (ae_of_all _ fun ω ↦ min_le_right _ _)
  have h' := integrable_and_cgf_le_of_cgf_min_le hX.aemeasurable ht.le fun n ↦
    (TauCeti.cgf_le_of_entropy_le (hT n) ht (he n) (h n)).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (integral_mono (hT n) hX fun ω ↦ min_le_left _ _) ht.le) _)
  refine ⟨h'.1, ?_⟩
  rw [← exp_cgf h'.1]
  exact exp_le_exp.2 h'.2

/-- **Herbst's argument with truncations.** If
`Ent (exp (s min (X, n))) ≤ (s² v / 2) E exp (s min (X, n))` for all `s > 0` and `n`, then the upper
tail of `X` is that of a normal variable with the variance `v`. -/
theorem hasSubgammaMGF_sub_integral_of_entropy_min_le (hX : Integrable X μ) {v : ℝ≥0}
    (h : ∀ n : ℕ, ∀ s : ℝ, 0 < s → μ.entropy (fun ω ↦ exp (s * min (X ω) n)) ≤
      s ^ 2 * v / 2 * ∫ ω, exp (s * min (X ω) n) ∂μ) :
    TauCeti.HasSubgammaMGF (fun ω ↦ X ω - ∫ ω', X ω' ∂μ) v 0 μ := by
  refine TauCeti.hasSubgammaMGF_iff.2 fun t ht _ ↦ ?_
  have key := integrable_and_mgf_le_of_entropy_min_le hX ht fun n s hs ↦ h n s hs.1
  refine ⟨integrable_exp_mul_sub_const_iff.2 key.1, ?_⟩
  rw [mgf_sub_const, exp_neg, inv_mul_le_iff₀ (exp_pos _), ← exp_add]
  simpa using key.2

/-- **The exponential Poincaré inequality with truncations.** Let `V ≥ 0` be such that
`Ent (exp (s min (X, n))) ≤ c s² E[V exp (s min (X, n))]` for `0 < s < t` and all `n`. If
`c t² < a` and `E exp (a V) < ∞`, then `exp (t X)` is integrable and
`log E exp (t X) ≤ t E X + c t² / (a - c t²) log E exp (a V)`. -/
theorem integrable_and_cgf_le_of_entropy_min_le_integral_mul (hX : Integrable X μ)
    {V : Ω → ℝ} {a c t : ℝ} (ht : 0 < t) (hc0 : 0 < c) (ha : c * t ^ 2 < a) (hV : 0 ≤ᵐ[μ] V)
    (hVa : Integrable (fun ω ↦ exp (a * V ω)) μ)
    (hent : ∀ n : ℕ, ∀ s ∈ Ioo 0 t, μ.entropy (fun ω ↦ exp (s * min (X ω) n)) ≤
      c * s ^ 2 * ∫ ω, V ω * exp (s * min (X ω) n) ∂μ) :
    Integrable (fun ω ↦ exp (t * X ω)) μ ∧
      cgf X μ t ≤ t * ∫ ω, X ω ∂μ +
        c * t ^ 2 / (a - c * t ^ 2) * cgf V μ a := by
  have hF (n : ℕ) : Integrable (fun ω ↦ min (X ω) n) μ := hX.inf (integrable_const _)
  have he (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
      Integrable (fun ω ↦ exp (s * min (X ω) n)) μ :=
    integrable_exp_mul_of_le s n hs (hF n).aemeasurable (ae_of_all _ fun ω ↦ min_le_right _ _)
  refine integrable_and_cgf_le_of_cgf_min_le hX.aemeasurable ht.le fun n ↦ ?_
  have hac : c * (a / c) = a := mul_div_cancel₀ a hc0.ne'
  have hVc : (fun ω ↦ exp (a / c * (c * V ω))) = fun ω ↦ exp (a * V ω) := by
    simp only [← mul_assoc, div_mul_cancel₀ a hc0.ne']
  have key := cgf_le_of_entropy_le_integral_mul (V := fun ω ↦ c * V ω) (a := a / c) (hF n) ht
    (he n t ht.le) ((lt_div_iff₀' hc0).2 ha) (hV.mono fun ω hω ↦ mul_nonneg hc0.le hω)
    (by rwa [hVc]) fun s hs ↦ ?_
  · have h1 : cgf (fun ω ↦ c * V ω) μ (a / c) = cgf V μ a := by
      simp only [cgf, mgf, hVc]
    have h2 : t ^ 2 / (a / c - t ^ 2) = c * t ^ 2 / (a - c * t ^ 2) := by
      rw [← mul_div_mul_left _ _ hc0.ne', mul_sub, hac]
    rw [h1, h2] at key
    exact key.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (integral_mono (hF n) hX fun ω ↦ min_le_left _ _) ht.le) _)
  · refine (hent n s hs).trans_eq ?_
    simp only [mul_assoc c, integral_const_mul]
    ring

end ProbabilityTheory
