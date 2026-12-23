/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponential
public import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# The law of large numbers with an exponentially small error probability

## Main results

* `ProbabilityTheory.exists_hasSubexponentialMGF_sub_integral`: a variable with an exponential
  moment is sub-exponential after centering.
* `ProbabilityTheory.exists_measureReal_le_abs_sum_sub_le_exp`: for independent variables with one
  law and an exponential moment, and at most `A N` terms, the sum differs from its mean by `η N`
  with probability at most `2 exp (-c N)`.
-/

public section

open MeasureTheory Real

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A second order bound for `exp (t y)` in terms of a larger exponential moment. -/
private theorem exp_mul_le_one_add_add_mul_exp_abs {θ : ℝ} (hθ : 0 < θ) {t : ℝ}
    (ht : 2 / θ * |t| ≤ 1) (y : ℝ) :
    exp (t * y) ≤ 1 + t * y + 4 / θ ^ 2 * t ^ 2 * exp (θ * |y|) := by
  have ht' : |t| ≤ θ / 2 := by
    rw [div_mul_eq_mul_div, div_le_one hθ] at ht
    linarith only [ht]
  have h1 := exp_le_one_add_add_sq_div_two_mul_exp_abs (t * y)
  have h2 : exp |t * y| ≤ exp (θ / 2 * |y|) := by
    rw [abs_mul]
    gcongr
  have h3 : (θ / 2 * |y|) ^ 2 / 2 ≤ exp (θ / 2 * |y|) :=
    (pow_div_factorial_le_exp _ (by positivity) 2).trans_eq' (by norm_num [Nat.factorial])
  have h4 : exp (θ * |y|) = exp (θ / 2 * |y|) * exp (θ / 2 * |y|) := by
    rw [← exp_add]
    ring_nf
  refine h1.trans (add_le_add_right ?_ _)
  calc (t * y) ^ 2 / 2 * exp |t * y|
      ≤ (t * y) ^ 2 / 2 * exp (θ / 2 * |y|) := by gcongr
    _ = 4 / θ ^ 2 * t ^ 2 * ((θ / 2 * |y|) ^ 2 / 2 * exp (θ / 2 * |y|)) := by
        rw [mul_pow (θ / 2), sq_abs]
        field_simp
        ring
    _ ≤ _ := by rw [h4]; gcongr

/-- **A variable with an exponential moment is sub-exponential after centering.** -/
theorem exists_hasSubexponentialMGF_sub_integral {X : Ω → ℝ} (hX : AEMeasurable X μ) {θ : ℝ}
    (hθ : 0 < θ) (hint : Integrable (fun ω => exp (θ * |X ω|)) μ) :
    ∃ V : ℝ, 0 ≤ V ∧ HasSubexponentialMGF (fun ω => X ω - μ[X]) V (2 / θ) μ := by
  have hXi : Integrable X μ := (hint.const_mul θ⁻¹).mono' hX.aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, ← div_eq_inv_mul, le_div_iff₀' hθ]
      linarith only [add_one_le_exp (θ * |X ω|)])
  set Y : Ω → ℝ := fun ω => X ω - μ[X] with hY
  have hYm : AEMeasurable Y μ := hX.sub_const _
  have hYi : Integrable Y μ := hXi.sub (integrable_const _)
  have hY0 : ∫ ω, Y ω ∂μ = 0 := by
    rw [hY, integral_sub hXi (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  have hYe : Integrable (fun ω => exp (θ * |Y ω|)) μ :=
    (hint.const_mul (exp (θ * |μ[X]|))).mono' (by fun_prop)
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (exp_pos _).le, ← exp_add, ← mul_add]
        gcongr
        rw [add_comm]
        exact abs_sub (X ω) _)
  have hdom (t : ℝ) : Integrable (fun ω => 1 + t * Y ω + 4 / θ ^ 2 * t ^ 2 * exp (θ * |Y ω|)) μ :=
    ((integrable_const _).add (hYi.const_mul t)).add (hYe.const_mul _)
  have hexp (t : ℝ) (ht : 2 / θ * |t| ≤ 1) : Integrable (fun ω => exp (t * Y ω)) μ :=
    (hdom t).mono' (hYm.const_mul t).exp.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_mul_le_one_add_add_mul_exp_abs hθ ht _)
  refine ⟨8 / θ ^ 2 * ∫ ω, exp (θ * |Y ω|) ∂μ, mul_nonneg (by positivity)
    (integral_nonneg fun _ => (exp_pos _).le), hexp, fun t ht => ?_⟩
  refine (integral_mono (hexp t ht) (hdom t) fun ω =>
    exp_mul_le_one_add_add_mul_exp_abs hθ ht (Y ω)).trans ?_
  have h1 : Integrable (fun ω => 1 + t * Y ω) μ :=
    (integrable_const _).add (hYi.const_mul t)
  rw [integral_add h1 (hYe.const_mul _), integral_add (integrable_const _) (hYi.const_mul t),
    integral_const, integral_const_mul, integral_const_mul, hY0, probReal_univ, one_smul]
  refine le_trans (le_of_eq ?_) (add_one_le_exp _)
  ring

/-- **The law of large numbers with an exponentially small error.** Let `X k` be independent with
one law, with `E exp (θ |X 0|) < ∞` for some `θ > 0`. For at most `A N` terms, the sum differs from
its mean by at least `η N` with probability at most `2 exp (-c N)`. The number of terms may be much
smaller than `N`. -/
theorem exists_measureReal_le_abs_sum_sub_le_exp {X : ℕ → Ω → ℝ} (hindep : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun ω => exp (θ * |X 0 ω|)) μ) (A : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ N M : ℕ, (M : ℝ) ≤ A * N →
      μ.real {ω | η * N ≤ |∑ k ∈ Finset.range M, X k ω - M * μ[X 0]|} ≤ 2 * exp (-(c * N)) := by
  obtain ⟨V, hV, hX⟩ :=
    exists_hasSubexponentialMGF_sub_integral (hident 0).aemeasurable_fst hθ hint
  have hXk (k : ℕ) : HasSubexponentialMGF (fun ω => X k ω - μ[X 0]) V (2 / θ) μ :=
    hX.congr_identDistrib ((hident k).symm.comp (measurable_id.sub_const _))
  have hV' : 0 < |A| * V + 1 := by positivity
  refine ⟨min (η ^ 2 / (2 * (|A| * V + 1))) (η / (2 * (2 / θ))), by positivity, fun N M hM => ?_⟩
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hind : iIndepFun (fun k ω => X k ω - μ[X 0]) μ :=
    hindep.comp (fun _ x => x - ∫ ω, X 0 ω ∂μ) fun _ => measurable_id.sub_const _
  have hsum := HasSubexponentialMGF.sum_of_iIndepFun (X := fun k ω => X k ω - μ[X 0])
    (V := fun _ => V) hind
    (Finset.range M) fun k _ => hXk k
  have hMV : ∑ _k ∈ Finset.range M, V ≤ (|A| * V + 1) * N := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_right (hM.trans (mul_le_mul_of_nonneg_right (le_abs_self A)
      hN'.le)) hV
    linarith only [h, hN']
  have h := (hsum.mono hMV le_rfl).measure_abs_ge_le (mul_nonneg hη.le hN'.le)
  refine (measureReal_mono fun ω hω => ?_).trans (h.trans_eq ?_)
  · simpa [Finset.sum_apply, Finset.sum_sub_distrib] using hω
  · rw [min_mul_of_nonneg _ _ hN'.le]
    congr 4 <;> field_simp

end ProbabilityTheory
