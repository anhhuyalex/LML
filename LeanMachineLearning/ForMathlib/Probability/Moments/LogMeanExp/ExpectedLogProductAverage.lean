/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.ExpectedLogMulSeries
import LeanMachineLearning.ForMathlib.Probability.Moments.ProductAverageReplicaMoments
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# The expected-logarithm inequality of Talagrand's Lemma 6.5.5

Let `μ` be a Gibbs weight on `ι → S`, let `b` be a random number with `E(-b)^n ≥ 0` (6.118), and
let `f (w j)`, `m (w j)`, `j ∈ J`, be i.i.d. random functions and numbers independent of `b`
(in the book `m_j = ⟨f_j⟩_X`). Write `G_{i⃗} = ⟨∏_j f_j(σ_{i_j})⟩`,
`Y_x = ⟨f_{j₀}(σ_x)⟩ ∏_{j ≠ j₀} m_j` and `Y = ∏_j m_j`. Then

`N^{-p} ∑_{i⃗} E log (1 + b G_{i⃗}) - p N^{-1} ∑_x E log (1 + b Y_x) + (p - 1) E log (1 + b Y) ≤ 0`,

if `f ≥ 0` and `m ≥ 0` or `p` is even. The three expectations are expanded in the power series of
the logarithm (`hasSum_integral_neg_pow_mul_div`), the coefficient of `E(-b)^n / n` is the moment
combination `zero_le_replica_moment_combination`.

## Main declarations

* `expected_log_product_average_combination_nonpos`

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.5.5, (6.125)-(6.131).
-/

@[expose] public section

open MeasureTheory Finset Fintype Real

namespace MeasureTheory

variable {ι S J W : Type*} [Fintype ι] [Nonempty ι] [Fintype S] [Fintype J] [DecidableEq ι]
  [DecidableEq J] [MeasurableSpace W]

omit [Nonempty ι] [DecidableEq J] in
/-- A Gibbs average of a product of measurable functions of the coordinates is measurable. -/
theorem measurable_sum_mul_prod {f : W → S → ℝ} (μ : (ι → S) → ℝ)
    (hfm : ∀ s, Measurable fun w => f w s) (i : J → ι) :
    Measurable fun w : J → W => ∑ σ, μ σ * ∏ j, f (w j) (σ (i j)) :=
  Finset.measurable_sum _ fun _ _ => (Finset.measurable_prod _ fun j _ =>
    (hfm _).comp (measurable_pi_apply j)).const_mul _

omit [Nonempty ι] in
/-- The second expansion variable of Lemma 6.5.5 is measurable. -/
theorem measurable_sum_mul_mul_prod_erase {f : W → S → ℝ} {m : W → ℝ} (μ : (ι → S) → ℝ)
    (hfm : ∀ s, Measurable fun w => f w s) (hmm : Measurable m) (j₀ : J) (x : ι) :
    Measurable fun w : J → W =>
      (∑ σ, μ σ * f (w j₀) (σ x)) * ∏ j ∈ univ.erase j₀, m (w j) :=
  (Finset.measurable_sum _ fun _ _ => ((hfm _).comp (measurable_pi_apply j₀)).const_mul _).mul
    (Finset.measurable_prod _ fun j _ => hmm.comp (measurable_pi_apply j))

/-- **The expected-logarithm inequality of Lemma 6.5.5**, with the expansion hypotheses of the
logarithm stated for the three random variables: `|b X| < 1` almost surely and
`log (1 - |b X|)` integrable (the book is silent on the integrability, and states `≤ 1` instead of
`< 1` in (6.119)). -/
theorem expected_log_product_average_combination_nonpos (Qb : Measure ℝ) [IsProbabilityMeasure Qb]
    (Q : Measure W) [IsProbabilityMeasure Q] (f : W → S → ℝ) (m : W → ℝ) (μ : (ι → S) → ℝ)
    (j₀ : J) (hμ0 : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (hf : ∀ (k : ℕ) (s : Fin k → S), Integrable (fun w => ∏ l, f w (s l)) Q)
    (hm : ∀ k : ℕ, Integrable (fun w => m w ^ k) Q)
    (hsign : ((∀ w s, 0 ≤ f w s) ∧ ∀ w, 0 ≤ m w) ∨ Even (card J))
    (hfm : ∀ s, Measurable fun w => f w s) (hmm : Measurable m)
    (hb : ∀ n : ℕ, 0 ≤ ∫ b, (-b) ^ (n + 1) ∂Qb)
    (hX1 : ∀ i : J → ι,
      (∀ᵐ z ∂Qb.prod (Measure.pi fun _ : J => Q),
        |z.1 * ∑ σ, μ σ * ∏ j, f (z.2 j) (σ (i j))| < 1) ∧
      Integrable (fun z : ℝ × (J → W) =>
        log (1 - |z.1 * ∑ σ, μ σ * ∏ j, f (z.2 j) (σ (i j))|))
        (Qb.prod (Measure.pi fun _ : J => Q)))
    (hX2 : ∀ x : ι,
      (∀ᵐ z ∂Qb.prod (Measure.pi fun _ : J => Q),
        |z.1 * ((∑ σ, μ σ * f (z.2 j₀) (σ x)) * ∏ j ∈ univ.erase j₀, m (z.2 j))| < 1) ∧
      Integrable (fun z : ℝ × (J → W) =>
        log (1 - |z.1 * ((∑ σ, μ σ * f (z.2 j₀) (σ x)) * ∏ j ∈ univ.erase j₀, m (z.2 j))|))
        (Qb.prod (Measure.pi fun _ : J => Q)))
    (hX3 : (∀ᵐ z ∂Qb.prod (Measure.pi fun _ : J => Q), |z.1 * ∏ j, m (z.2 j)| < 1) ∧
      Integrable (fun z : ℝ × (J → W) => log (1 - |z.1 * ∏ j, m (z.2 j)|))
        (Qb.prod (Measure.pi fun _ : J => Q))) :
    ((card ι : ℝ)⁻¹) ^ card J * ∑ i : J → ι, ∫ z : ℝ × (J → W),
        log (1 + z.1 * ∑ σ, μ σ * ∏ j, f (z.2 j) (σ (i j)))
          ∂Qb.prod (Measure.pi fun _ : J => Q) -
      card J * ((card ι : ℝ)⁻¹ * ∑ x : ι, ∫ z : ℝ × (J → W),
        log (1 + z.1 * ((∑ σ, μ σ * f (z.2 j₀) (σ x)) * ∏ j ∈ univ.erase j₀, m (z.2 j)))
          ∂Qb.prod (Measure.pi fun _ : J => Q)) +
      ((card J : ℝ) - 1) * ∫ z : ℝ × (J → W), log (1 + z.1 * ∏ j, m (z.2 j))
        ∂Qb.prod (Measure.pi fun _ : J => Q) ≤ 0 := by
  set Pw : Measure (J → W) := Measure.pi (fun _ : J => Q) with hPw
  have hGm := fun i : J → ι => measurable_sum_mul_prod (ι := ι) μ hfm i
  have hY2m := fun x : ι => measurable_sum_mul_mul_prod_erase μ hfm hmm j₀ x
  have hY3m : Measurable fun w : J → W => ∏ j, m (w j) :=
    Finset.measurable_prod _ fun j _ => hmm.comp (measurable_pi_apply j)
  have s1 := fun i : J → ι => hasSum_integral_neg_pow_mul_div Qb Pw (hGm i) (hX1 i).1 (hX1 i).2
  have s2 := fun x : ι => hasSum_integral_neg_pow_mul_div Qb Pw (hY2m x) (hX2 x).1 (hX2 x).2
  have s3 := hasSum_integral_neg_pow_mul_div Qb Pw hY3m hX3.1 hX3.2
  have hall := (((hasSum_sum (s := (univ : Finset (J → ι))) (fun i _ => s1 i)).mul_left
      (((card ι : ℝ)⁻¹) ^ card J)).sub
    ((hasSum_sum (s := (univ : Finset ι)) (fun x _ => s2 x)).mul_left ((card ι : ℝ)⁻¹)
      |>.mul_left (card J : ℝ))).add (s3.mul_left ((card J : ℝ) - 1))
  have hnonneg := hall.nonneg fun n => ?_
  · simp only [mul_neg, sum_neg_distrib] at hnonneg
    linarith
  · have hmom := zero_le_replica_moment_combination Q f m μ j₀ hμ0 hμ1 hf hm hsign (n + 1)
    have e1 : ∫ w, ∑ i : J → ι, (∑ σ, μ σ * ∏ j, f (w j) (σ (i j))) ^ (n + 1) ∂Pw =
        ∑ i : J → ι, ∫ w, (∑ σ, μ σ * ∏ j, f (w j) (σ (i j))) ^ (n + 1) ∂Pw :=
      integral_finsetSum _ fun i _ => integrable_pow_sum_mul_prod Q f μ hf i _
    have e2 : ∫ w, ∑ x : ι, (∑ σ, μ σ * f (w j₀) (σ x)) ^ (n + 1) *
        ∏ j ∈ univ.erase j₀, m (w j) ^ (n + 1) ∂Pw =
        ∑ x : ι, ∫ w, ((∑ σ, μ σ * f (w j₀) (σ x)) * ∏ j ∈ univ.erase j₀, m (w j)) ^ (n + 1)
          ∂Pw := by
      rw [integral_finsetSum _ fun x _ =>
        integrable_pow_sum_mul_mul_prod_erase Q f m μ j₀ hf hm x _]
      refine sum_congr rfl fun x _ => integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [mul_pow, prod_pow]
    have e3 : ∫ w, ∏ j, m (w j) ^ (n + 1) ∂Pw = ∫ w, (∏ j, m (w j)) ^ (n + 1) ∂Pw := by
      simp only [prod_pow]
    rw [e1, e2, e3] at hmom
    have hB := hb n
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    have : (card ι : ℝ)⁻¹ ^ card J * ∑ i : J → ι, ((∫ b, (-b) ^ (n + 1) ∂Qb) *
          ∫ w, (∑ σ, μ σ * ∏ j, f (w j) (σ (i j))) ^ (n + 1) ∂Pw) / (n + 1) -
        card J * ((card ι : ℝ)⁻¹ * ∑ x : ι, ((∫ b, (-b) ^ (n + 1) ∂Qb) *
          ∫ w, ((∑ σ, μ σ * f (w j₀) (σ x)) * ∏ j ∈ univ.erase j₀, m (w j)) ^ (n + 1) ∂Pw) /
            (n + 1)) +
        ((card J : ℝ) - 1) * (((∫ b, (-b) ^ (n + 1) ∂Qb) *
          ∫ w, (∏ j, m (w j)) ^ (n + 1) ∂Pw) / (n + 1)) =
        (∫ b, (-b) ^ (n + 1) ∂Qb) / (n + 1) *
          ((card ι : ℝ)⁻¹ ^ card J * ∑ i : J → ι,
            ∫ w, (∑ σ, μ σ * ∏ j, f (w j) (σ (i j))) ^ (n + 1) ∂Pw -
          card J * ((card ι : ℝ)⁻¹ * ∑ x : ι,
            ∫ w, ((∑ σ, μ σ * f (w j₀) (σ x)) * ∏ j ∈ univ.erase j₀, m (w j)) ^ (n + 1) ∂Pw) +
          ((card J : ℝ) - 1) * ∫ w, (∏ j, m (w j)) ^ (n + 1) ∂Pw) := by
      simp only [← sum_div, ← mul_sum]
      ring
    exact (mul_nonneg (div_nonneg hB hn1.le) hmom).trans_eq this.symm


omit [Nonempty ι] [MeasurableSpace W] [DecidableEq J] in
/-- A Gibbs average of a product of functions bounded by `F` is bounded by the product of the
bounds. -/
theorem abs_sum_mul_prod_le_prod (μ : (ι → S) → ℝ) (hμ0 : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (f : W → S → ℝ) (F : W → ℝ) (hF : ∀ w s, |f w s| ≤ F w) (i : J → ι) (w : J → W) :
    |∑ σ, μ σ * ∏ j, f (w j) (σ (i j))| ≤ ∏ j, F (w j) := by
  calc |∑ σ, μ σ * ∏ j, f (w j) (σ (i j))| ≤ ∑ σ, |μ σ * ∏ j, f (w j) (σ (i j))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ, μ σ * ∏ j, F (w j) := sum_le_sum fun σ _ => by
        rw [abs_mul, abs_of_nonneg (hμ0 σ), abs_prod]
        exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => abs_nonneg _)
          fun j _ => hF _ _) (hμ0 σ)
    _ = ∏ j, F (w j) := by rw [← sum_mul, hμ1, one_mul]

omit [Nonempty ι] [MeasurableSpace W] in
/-- The same bound for the second expansion variable of Lemma 6.5.5. -/
theorem abs_sum_mul_mul_prod_erase_le_prod (μ : (ι → S) → ℝ) (hμ0 : ∀ σ, 0 ≤ μ σ)
    (hμ1 : ∑ σ, μ σ = 1) (f : W → S → ℝ) (m : W → ℝ) (F : W → ℝ) (hF : ∀ w s, |f w s| ≤ F w)
    (hmF : ∀ w, |m w| ≤ F w) (hF0 : ∀ w, 0 ≤ F w) (j₀ : J) (x : ι) (w : J → W) :
    |(∑ σ, μ σ * f (w j₀) (σ x)) * ∏ j ∈ univ.erase j₀, m (w j)| ≤ ∏ j, F (w j) := by
  rw [abs_mul, ← mul_prod_erase univ (fun j => F (w j)) (mem_univ j₀), abs_prod]
  refine mul_le_mul ?_ (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hmF _)
    (prod_nonneg fun _ _ => abs_nonneg _) (hF0 _)
  calc |∑ σ, μ σ * f (w j₀) (σ x)| ≤ ∑ σ, |μ σ * f (w j₀) (σ x)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ, μ σ * F (w j₀) := sum_le_sum fun σ _ => by
        rw [abs_mul, abs_of_nonneg (hμ0 σ)]
        exact mul_le_mul_of_nonneg_left (hF _ _) (hμ0 σ)
    _ = F (w j₀) := by rw [← sum_mul, hμ1, one_mul]

end MeasureTheory
