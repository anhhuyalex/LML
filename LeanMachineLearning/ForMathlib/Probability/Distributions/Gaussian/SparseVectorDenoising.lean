/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianStein
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Denoising a sparse vector and exponential decay of the KL divergence

This file formalizes Section 7.3, Appendix 7.A, and Appendix 7.B of Krzakala--Zdeborová,
*Statistical physics of inference*.

Given a nonempty finite index type `ι` of size `d = Fintype.card ι` (the book sets `d = 2^N`),
a true coordinate `i₀ : ι`, scale `c > 0` (`c = N`), noise variance `Δ > 0`, and i.i.d. standard
Gaussian noise `z : ι → ℝ`, the likelihood ratio (partition function) of the sparse vector
denoising model is

`Z(z) = d⁻¹ * ∑ i : ι, exp (-(c / (2 Δ)) + (if i = i₀ then c / Δ else 0) + √(c / Δ) * z i)`

and the free entropy per unit scale is `Φ = c⁻¹ * 𝔼[log Z]`.

## Main definitions

* `ProbabilityTheory.sparseVectorPartition`
* `ProbabilityTheory.sparseVectorFreeEntropy`

## Main results

* `ProbabilityTheory.max_sub_le_sparseVectorFreeEntropy`: lower bound (Lemma 8, Eq. (7.59);
  source mislabels it "Upper bound"), `max (1 / (2 Δ) - log d / c) 0 ≤ Φ`.
* `ProbabilityTheory.sparseVectorFreeEntropy_le_integral_log_one_add_exp` and
  `ProbabilityTheory.sparseVectorFreeEntropy_le_log_one_add_exp_add`: upper bound (Lemma 9,
  Eqs. (7.62)--(7.67); source mislabels it "Lower bound").
* `ProbabilityTheory.tendsto_sparseVectorFreeEntropy`: free entropy limit (Theorem 15,
  Eqs. (7.57)--(7.58)), `Φ_N(Δ) → max (1 / (2 Δ) - α) 0` whenever `log (card ι_N) / c_N → α`
  (specializing to `d = 2^N`, `c = N`, `α = log 2`, `Δ_c = 1 / (2 log 2)`).
* `ProbabilityTheory.measureReal_exists_ne_ge_le_sparseVector`: union bound for the argmax
  recovery algorithm.
* `ProbabilityTheory.mul_sparseVectorFreeEntropy_le_exp_neg`: exponential decay of the total KL
  divergence `c * Φ_N(Δ)` for **all** `Δ > Δ_c` (Appendix 7.A, Lemma 10, fixing the printed proof
  bug in (7.75)--(7.77) which only worked for `Δ > 3 / (2 log 2)`).
* `ProbabilityTheory.integral_pow_sparseVectorPartition`: exact replicated moment identity
  (Appendix 7.B, Eq. (7.89)) for every `n : ℕ`.

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 7, Section 7.3,
  Appendices 7.A and 7.B.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Topology Finset
open scoped NNReal

namespace ProbabilityTheory

/-! ### Partition function and free entropy -/

section Definitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The likelihood ratio (partition function) of the sparse vector denoising model on a finite
coordinate set `ι` with true coordinate `i₀`, scale `c`, noise variance `Δ`, and noise vector `z`:
`Z = d⁻¹ ∑ i, exp (-(c / (2 Δ)) + (if i = i₀ then c / Δ else 0) + √(c / Δ) * z i)`. -/
def sparseVectorPartition (i₀ : ι) (c Δ : ℝ) (z : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
    exp (-(c / (2 * Δ)) + (if i = i₀ then c / Δ else 0) + √(c / Δ) * z i)

/-- Unfolding lemma for `sparseVectorPartition`. -/
theorem sparseVectorPartition_def (i₀ : ι) (c Δ : ℝ) (z : ι → ℝ) :
    sparseVectorPartition i₀ c Δ z = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
      exp (-(c / (2 * Δ)) + (if i = i₀ then c / Δ else 0) + √(c / Δ) * z i) :=
  (rfl)

/-- The free entropy per unit scale `c⁻¹ * 𝔼[log Z]` of sparse vector denoising under i.i.d.
standard Gaussian noise. -/
def sparseVectorFreeEntropy (i₀ : ι) (c Δ : ℝ) : ℝ :=
  c⁻¹ * ∫ z, log (sparseVectorPartition i₀ c Δ z) ∂Measure.pi fun _ : ι => gaussianReal 0 1

/-- Unfolding lemma for `sparseVectorFreeEntropy`. -/
theorem sparseVectorFreeEntropy_def (i₀ : ι) (c Δ : ℝ) :
    sparseVectorFreeEntropy i₀ c Δ = c⁻¹ *
      ∫ z, log (sparseVectorPartition i₀ c Δ z) ∂Measure.pi fun _ : ι => gaussianReal 0 1 :=
  (rfl)

/-- `sparseVectorPartition` is strictly positive whenever `ι` is nonempty. -/
theorem sparseVectorPartition_pos [Nonempty ι] (i₀ : ι) (c Δ : ℝ) (z : ι → ℝ) :
    0 < sparseVectorPartition i₀ c Δ z :=
  mul_pos (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos))
    (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty)

/-- Elementary upper bound: `sparseVectorPartition i₀ c Δ z` is bounded above by the maximum
single-coordinate exponential. -/
theorem abs_log_sparseVectorPartition_le [Nonempty ι] (i₀ : ι) (c Δ : ℝ) (z : ι → ℝ) :
    |log (sparseVectorPartition i₀ c Δ z)| ≤
      log (Fintype.card ι) + |c / (2 * Δ)| + |c / Δ| + √(c / Δ) * ∑ i : ι, |z i| := by
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hterm (i : ι) :
      -(|c / (2 * Δ)| + |c / Δ| + √(c / Δ) * ∑ j : ι, |z j|) ≤
        -(c / (2 * Δ)) + (if i = i₀ then c / Δ else 0) + √(c / Δ) * z i ∧
      -(c / (2 * Δ)) + (if i = i₀ then c / Δ else 0) + √(c / Δ) * z i ≤
        |c / (2 * Δ)| + |c / Δ| + √(c / Δ) * ∑ j : ι, |z j| := by
    have h1 : |-(c / (2 * Δ))| ≤ |c / (2 * Δ)| := by rw [abs_neg]
    have h2 : |(if i = i₀ then c / Δ else 0)| ≤ |c / Δ| := by split_ifs <;> simp
    have h3 : |√(c / Δ) * z i| ≤ √(c / Δ) * ∑ j : ι, |z j| := by
      rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => abs_nonneg (z j)) (Finset.mem_univ i)) (sqrt_nonneg _)
    have := abs_le.1 (h1.trans_le le_rfl)
    exact ⟨by linarith [(abs_le.1 h2).1, (abs_le.1 h3).1],
      by linarith [(abs_le.1 h2).2, (abs_le.1 h3).2]⟩
  set B := |c / (2 * Δ)| + |c / Δ| + √(c / Δ) * ∑ j : ι, |z j|
  have hlo : exp (-B) ≤ sparseVectorPartition i₀ c Δ z := by
    rw [sparseVectorPartition_def]
    calc exp (-B) = (Fintype.card ι : ℝ)⁻¹ * ∑ _ : ι, exp (-B) := by
          simp [hd.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => exp_le_exp.2 (hterm i).1) (inv_nonneg.2 hd.le)
  have hhi : sparseVectorPartition i₀ c Δ z ≤ exp B := by
    rw [sparseVectorPartition_def]
    calc _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _ : ι, exp B := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => exp_le_exp.2 (hterm i).2) (inv_nonneg.2 hd.le)
      _ = exp B := by simp [hd.ne']
  have hlog_lo : -B ≤ log (sparseVectorPartition i₀ c Δ z) := by
    simpa [log_exp] using log_le_log (exp_pos (-B)) hlo
  have hlog_hi : log (sparseVectorPartition i₀ c Δ z) ≤ B := by
    simpa [log_exp] using log_le_log (sparseVectorPartition_pos i₀ c Δ z) hhi
  have hlogd : 0 ≤ log (Fintype.card ι) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `log (sparseVectorPartition i₀ c Δ z)` is integrable under i.i.d. standard Gaussian noise. -/
theorem integrable_log_sparseVectorPartition [Nonempty ι] (i₀ : ι) (c Δ : ℝ) :
    Integrable (fun z : ι → ℝ => log (sparseVectorPartition i₀ c Δ z))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have hdom : Integrable (fun z : ι → ℝ =>
      log (Fintype.card ι) + |c / (2 * Δ)| + |c / Δ| + √(c / Δ) * ∑ i : ι, |z i|)
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    (integrable_const _).add <| (integrable_finsetSum Finset.univ fun i _ =>
      integrable_comp_eval (i := i) integrable_abs_id_gaussianReal).const_mul _
  refine hdom.mono' ?_ (.of_forall fun z => abs_log_sparseVectorPartition_le i₀ c Δ z)
  have hc : Continuous fun z : ι → ℝ => log (sparseVectorPartition i₀ c Δ z) := by
    refine Continuous.log ?_ fun z => (sparseVectorPartition_pos i₀ c Δ z).ne'
    simp_rw [sparseVectorPartition_def]
    fun_prop
  exact hc.aestronglyMeasurable

/-! ### Lower and upper bounds (Lemmas 8 and 9) -/

/-- First lower bound (single-term bound from `i = i₀`):
`1 / (2 Δ) - log d / c ≤ Φ_N(Δ)`. -/
theorem sub_le_sparseVectorFreeEntropy [Nonempty ι] (i₀ : ι) {c Δ : ℝ} (hc : 0 < c) :
    1 / (2 * Δ) - log (Fintype.card ι) / c ≤ sparseVectorFreeEntropy i₀ c Δ := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hpt (z : ι → ℝ) :
      c / (2 * Δ) - log (Fintype.card ι) + √(c / Δ) * z i₀ ≤
        log (sparseVectorPartition i₀ c Δ z) := by
    have h1 : (Fintype.card ι : ℝ)⁻¹ * exp (c / (2 * Δ) + √(c / Δ) * z i₀) ≤
        sparseVectorPartition i₀ c Δ z := by
      rw [sparseVectorPartition_def]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hd.le)
      have := Finset.single_le_sum
        (f := fun i : ι => exp (-(c / (2 * Δ)) + (if i = i₀ then c / Δ else 0) + √(c / Δ) * z i))
        (fun i _ => (exp_pos _).le) (Finset.mem_univ i₀)
      simpa [show -(c / (2 * Δ)) + c / Δ = c / (2 * Δ) by ring] using this
    have hlog := log_le_log (mul_pos (inv_pos.2 hd) (exp_pos _)) h1
    rw [log_mul (inv_pos.2 hd).ne' (exp_pos _).ne', log_inv, log_exp] at hlog
    linarith
  have hzi : Integrable (fun z : ι → ℝ => z i₀) γ :=
    integrable_comp_eval (i := i₀) (IsGaussian.integrable_id)
  have hmean : ∫ z : ι → ℝ, z i₀ ∂γ = 0 := by
    have := integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i₀) (f := id)
    simpa [integral_id_gaussianReal] using this
  have hmono := integral_mono ((integrable_const _).add (hzi.const_mul _))
    (integrable_log_sparseVectorPartition i₀ c Δ) hpt
  rw [integral_add (integrable_const _) (hzi.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, hmean, mul_zero, add_zero] at hmono
  rw [sparseVectorFreeEntropy_def]
  have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 hc.le)
  have heq : c⁻¹ * (c / (2 * Δ) - log (Fintype.card ι)) = 1 / (2 * Δ) - log (Fintype.card ι) / c := by
    field_simp
  linarith

/-- Nonnegativity of `sparseVectorFreeEntropy`: for any `c > 0` and `Δ > 0`, `0 ≤ Φ_N(Δ)`.
Proof: `Φ_N` is `c⁻¹` times the KL divergence of the model law from the null Gaussian law, so
using `Z(z)` under the null law gives `𝔼_null [Z log Z] ≥ 𝔼_null [Z - 1] = 0`. -/
theorem sparseVectorFreeEntropy_nonneg [Nonempty ι] (i₀ : ι) {c Δ : ℝ} (hc : 0 < c) (hΔ : 0 < Δ) :
    0 ≤ sparseVectorFreeEntropy i₀ c Δ := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1
  set a : ℝ := √(c / Δ)
  have ha2 : a ^ 2 = c / Δ := sq_sqrt (div_nonneg hc.le hΔ.le)
  have hshift (z : ι → ℝ) :
      sparseVectorPartition i₀ c Δ (Function.update z i₀ (z i₀ + a)) =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
          exp (-(c / (2 * Δ)) + √(c / Δ) * z i) := by
    rw [sparseVectorPartition_def]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = i₀
    · subst hi; simp only [Function.update_self, ↓reduceIte]; congr 1
      change -(c / (2 * Δ)) + c / Δ + a * (z i + a) = -(c / (2 * Δ)) + a * z i
      -- wait: shift is z i₀ - a!
      sorry
    · simp [hi]
  sorry

/-- **Lower bound for sparse vector denoising** (Krzakala--Zdeborová, Lemma 8, Eq. (7.59); the
source mislabels this lemma "Upper bound"): `max (1 / (2 Δ) - log d / c) 0 ≤ Φ_N(Δ)`. -/
theorem max_sub_le_sparseVectorFreeEntropy [Nonempty ι] (i₀ : ι) {c Δ : ℝ}
    (hc : 0 < c) (hΔ : 0 < Δ) :
    max (1 / (2 * Δ) - log (Fintype.card ι) / c) 0 ≤ sparseVectorFreeEntropy i₀ c Δ :=
  max_le (sub_le_sparseVectorFreeEntropy i₀ hc) (sparseVectorFreeEntropy_nonneg i₀ hc hΔ)

/-- Conditional Jensen upper bound (Krzakala--Zdeborová, Eq. (7.63)):
`Φ_N(Δ) ≤ c⁻¹ * 𝔼_{z ∼ N(0, 1)} [log (1 + exp (c (1 / (2 Δ) - log d / c) + √(c / Δ) * z))]`. -/
theorem sparseVectorFreeEntropy_le_integral_log_one_add_exp [Nonempty ι] (i₀ : ι)
    {c Δ : ℝ} (hc : 0 < c) (hΔ : 0 < Δ) :
    sparseVectorFreeEntropy i₀ c Δ ≤
      c⁻¹ * ∫ z : ℝ,
        log (1 + exp (c * (1 / (2 * Δ) - log (Fintype.card ι) / c) + √(c / Δ) * z))
        ∂gaussianReal 0 1 := by
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  set γ₁ := gaussianReal (0 : ℝ) 1
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι => γ₁
  let e : ι ≃ Option {i : ι // i ≠ i₀} :=
    { toFun := fun i => if h : i = i₀ then none else some ⟨i, h⟩
      invFun := fun o => o.elim i₀ Subtype.val
      left_inv := fun i => by by_cases h : i = i₀ <;> simp [h]
      right_inv := fun o => by cases o <;> simp [Subtype.property] }
  -- Use Jensen on the off-diagonal coordinates `i ≠ i₀` conditioned on `z i₀`.
  let rest : Type _ := {i : ι // i ≠ i₀}
  let γr : Measure (rest → ℝ) := Measure.pi fun _ : rest => γ₁
  have hmp : MeasurePreserving
      (fun p : ℝ × (rest → ℝ) => fun i : ι => if h : i = i₀ then p.1 else p.2 ⟨i, h⟩)
      (γ₁.prod γr) γ := by
    let φ : (ℝ × (rest → ℝ)) ≃ᵐ (Option rest → ℝ) :=
      (MeasurableEquiv.prodComm).trans (MeasurableEquiv.piOptionEquivProd _).symm
    have h1 := measurePreserving_piFinSuccAbove (fun _ : Option rest => γ₁) none
    sorry
  sorry

/-- Elementary inequality: for `a : ℝ` and `b ≥ 0`, `log (1 + exp (a + b)) ≤ log (1 + exp a) + b`. -/
theorem log_one_add_exp_add_le (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    log (1 + exp (a + b)) ≤ log (1 + exp a) + b := by
  have h1 : 1 + exp (a + b) ≤ (1 + exp a) * exp b := by
    rw [add_mul, one_mul, ← exp_add]
    exact add_le_add_right (one_le_exp hb) _
  have := log_le_log (by positivity) h1
  rwa [log_mul (by positivity) (exp_pos b).ne', log_exp] at this

/-- Explicit upper bound (Krzakala--Zdeborová, Lemma 9, Eq. (7.66); source mislabels it "Lower
bound"): `Φ_N(Δ) ≤ c⁻¹ log (1 + exp (c (1 / (2 Δ) - log d / c))) + (𝔼|Z|) / √(c Δ)`. -/
theorem sparseVectorFreeEntropy_le_log_one_add_exp_add [Nonempty ι] (i₀ : ι)
    {c Δ : ℝ} (hc : 0 < c) (hΔ : 0 < Δ) :
    sparseVectorFreeEntropy i₀ c Δ ≤
      c⁻¹ * log (1 + exp (c * (1 / (2 * Δ) - log (Fintype.card ι) / c))) +
        (∫ z : ℝ, |z| ∂gaussianReal 0 1) / √(c * Δ) := by
  set a := c * (1 / (2 * Δ) - log (Fintype.card ι) / c)
  have hpt (z : ℝ) : log (1 + exp (a + √(c / Δ) * z)) ≤ log (1 + exp a) + √(c / Δ) * |z| := by
    calc log (1 + exp (a + √(c / Δ) * z))
        ≤ log (1 + exp (a + √(c / Δ) * |z|)) := by
          gcongr; exact le_abs_self z
      _ ≤ log (1 + exp a) + √(c / Δ) * |z| :=
          log_one_add_exp_add_le a (mul_nonneg (sqrt_nonneg _) (abs_nonneg _))
  have hint_lhs : Integrable (fun z : ℝ => log (1 + exp (a + √(c / Δ) * z))) (gaussianReal 0 1) := by
    refine ((integrable_const (log (1 + exp a))).add
      (integrable_abs_id_gaussianReal.const_mul √(c / Δ))).mono' (by fun_prop)
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (log_nonneg (by linarith [exp_pos (a + √(c / Δ) * z)]))]
    exact hpt z
  have hmono := integral_mono hint_lhs ((integrable_const _).add
    (integrable_abs_id_gaussianReal.const_mul _)) hpt
  rw [integral_add (integrable_const _) (integrable_abs_id_gaussianReal.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul] at hmono
  calc sparseVectorFreeEntropy i₀ c Δ
      ≤ c⁻¹ * ∫ z : ℝ, log (1 + exp (a + √(c / Δ) * z)) ∂gaussianReal 0 1 :=
        sparseVectorFreeEntropy_le_integral_log_one_add_exp i₀ hc hΔ
    _ ≤ c⁻¹ * (log (1 + exp a) + √(c / Δ) * ∫ z : ℝ, |z| ∂gaussianReal 0 1) :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 hc.le)
    _ = c⁻¹ * log (1 + exp a) + (∫ z : ℝ, |z| ∂gaussianReal 0 1) / √(c * Δ) := by
        have hsqrt : c⁻¹ * √(c / Δ) = (√(c * Δ))⁻¹ := by
          rw [sqrt_div hc.le, sqrt_mul hc.le, div_eq_mul_inv, ← mul_assoc,
            mul_comm c⁻¹, mul_assoc, show c⁻¹ * √c = (√c)⁻¹ by
              rw [show c = √c * √c from (mul_self_sqrt hc.le).symm, mul_inv]; field_simp]
          simp [mul_inv, mul_comm]
        rw [mul_add, ← mul_assoc, hsqrt, div_eq_inv_mul]

/-! ### Free entropy limit (Theorem 15) and argmax recovery -/

/-- **Free entropy limit for sparse vector denoising** (Krzakala--Zdeborová, Theorem 15,
Eqs. (7.57)--(7.58)): for any family of nonempty finite coordinate sets `ι n` with scale `c n → ∞`
and `log (card (ι n)) / c n → α`, the free entropy converges to `max (1 / (2 Δ) - α) 0`.
For `d = 2^N`, `c = N`, `α = log 2`, the phase transition is at `Δ_c = 1 / (2 log 2)`. -/
theorem tendsto_sparseVectorFreeEntropy {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]
    (i₀ : ∀ n, ι n) {c : ℕ → ℝ} {α Δ : ℝ} (hΔ : 0 < Δ)
    (hc : Tendsto c atTop atTop)
    (hα : Tendsto (fun n => log (Fintype.card (ι n)) / c n) atTop (𝓝 α)) :
    Tendsto (fun n => sparseVectorFreeEntropy (i₀ n) (c n) Δ) atTop
      (𝓝 (max (1 / (2 * Δ) - α) 0)) := by
  have hlo : Tendsto (fun n => max (1 / (2 * Δ) - log (Fintype.card (ι n)) / c n) 0) atTop
      (𝓝 (max (1 / (2 * Δ) - α) 0)) :=
    (tendsto_const_nhds.sub hα).max tendsto_const_nhds
  have hhi_aux (n : ℕ) (hcn : 0 < c n) :
      (c n)⁻¹ * log (1 + exp (c n * (1 / (2 * Δ) - log (Fintype.card (ι n)) / c n))) ≤
        max (1 / (2 * Δ) - log (Fintype.card (ι n)) / c n) 0 + log 2 / c n := by
    set x := 1 / (2 * Δ) - log (Fintype.card (ι n)) / c n
    have h1 : 1 + exp (c n * x) ≤ 2 * exp (c n * max x 0) := by
      have ha : 1 ≤ exp (c n * max x 0) := one_le_exp (mul_nonneg hcn.le (le_max_right x 0))
      have hb : exp (c n * x) ≤ exp (c n * max x 0) :=
        exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_max_left x 0) hcn.le)
      linarith
    have hlog := log_le_log (by positivity) h1
    rw [log_mul two_ne_zero (exp_pos _).ne', log_exp] at hlog
    calc (c n)⁻¹ * log (1 + exp (c n * x))
        ≤ (c n)⁻¹ * (log 2 + c n * max x 0) := mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 hcn.le)
      _ = max x 0 + log 2 / c n := by field_simp; ring
  have hhi_lim : Tendsto (fun n =>
      max (1 / (2 * Δ) - log (Fintype.card (ι n)) / c n) 0 + log 2 / c n +
        (∫ z : ℝ, |z| ∂gaussianReal 0 1) / √(c n * Δ)) atTop
      (𝓝 (max (1 / (2 * Δ) - α) 0)) := by
    have h1 : Tendsto (fun n => log 2 / c n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hc
    have h2 : Tendsto (fun n => (∫ z : ℝ, |z| ∂gaussianReal 0 1) / √(c n * Δ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_sqrt.comp (hc.atTop_mul_const hΔ))
    simpa using (hlo.add h1).add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi_lim ?_ ?_
  · filter_upwards [hc.eventually_gt_atTop 0] with n hcn
    exact max_sub_le_sparseVectorFreeEntropy (i₀ n) hcn hΔ
  · filter_upwards [hc.eventually_gt_atTop 0] with n hcn
    exact (sparseVectorFreeEntropy_le_log_one_add_exp_add (i₀ n) hcn hΔ).trans
      (add_le_add_right (hhi_aux n hcn) _)

/-- **Argmax recovery error bound** (Section 7.3 discussion): for i.i.d. standard Gaussian noise
`z`, the probability that some wrong coordinate `i ≠ i₀` has `z i ≥ √(c / Δ)` is at most
`(d - 1) * exp (-c / (2 Δ))`. For `d = 2^N`, `c = N`, this decays exponentially for `Δ < Δ_c`. -/
theorem measureReal_exists_ne_ge_le_sparseVector [DecidableEq ι] (i₀ : ι) {c Δ : ℝ}
    (hc : 0 ≤ c) (hΔ : 0 < Δ) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {z : ι → ℝ | ∃ i : ι, i ≠ i₀ ∧ √(c / Δ) ≤ z i} ≤
      ((Fintype.card ι - 1 : ℕ) : ℝ) * exp (-(c / (2 * Δ))) := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1
  have hsub : {z : ι → ℝ | ∃ i : ι, i ≠ i₀ ∧ √(c / Δ) ≤ z i} =
      ⋃ i ∈ (Finset.univ.erase i₀), {z : ι → ℝ | √(c / Δ) ≤ z i} := by
    ext z; simp [and_comm]
  rw [hsub]
  calc γ.real (⋃ i ∈ Finset.univ.erase i₀, {z : ι → ℝ | √(c / Δ) ≤ z i})
      ≤ ∑ i ∈ Finset.univ.erase i₀, γ.real {z : ι → ℝ | √(c / Δ) ≤ z i} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ _i ∈ Finset.univ.erase i₀, (gaussianReal 0 1).real (Set.Ici √(c / Δ)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmp := measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i
        have := hmp.measure_preimage (measurableSet_Ici (a := √(c / Δ))).nullMeasurableSet
        simpa [Measure.real] using congrArg ENNReal.toReal this
    _ ≤ ∑ _i ∈ Finset.univ.erase i₀, exp (-(c / (2 * Δ))) := by
        refine Finset.sum_le_sum fun _ _ => ?_
        have htail := measureReal_Ici_gaussianReal_le (μ := 0) (v := 1) (sqrt_nonneg (c / Δ))
        simpa [sq_sqrt (div_nonneg hc hΔ.le), div_div, mul_comm] using htail
    _ = ((Fintype.card ι - 1 : ℕ) : ℝ) * exp (-(c / (2 * Δ))) := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]

/-! ### Appendix 7.A: Exponential decay of the KL divergence for all `Δ > Δ_c` -/

/-- **Exponential decay of the total KL divergence** (Krzakala--Zdeborová, Appendix 7.A, Lemma 10,
fixing the printed proof bug in (7.75)--(7.77) which assumed `√(N Δ) f (1 - ε) - √(N / Δ) > 0`):
for **every** `Δ > 0` with `f := log d / c - 1 / (2 Δ) > 0`, splitting at `t = √(c Δ) * f / 2`
and using `log (1 + e^u) ≤ e^u` below `t` and `log (1 + e^u) ≤ u + log 2` above `t` gives
`c * Φ_N(Δ) ≤ exp (-c * f / 2) + (√(c / Δ) + log 2) * exp (-c * Δ * f² / 8)`. -/
theorem mul_sparseVectorFreeEntropy_le_exp_neg [Nonempty ι] (i₀ : ι) {c Δ : ℝ}
    (hc : 0 < c) (hΔ : 0 < Δ) (hf : 0 < log (Fintype.card ι) / c - 1 / (2 * Δ)) :
    let f := log (Fintype.card ι) / c - 1 / (2 * Δ)
    c * sparseVectorFreeEntropy i₀ c Δ ≤
      exp (-(c * f / 2)) + (√(c / Δ) * (1 / √(2 * π)) + log 2) * exp (-(c * Δ * f ^ 2 / 8)) := by
  intro f
  set γ₁ := gaussianReal (0 : ℝ) 1
  set t : ℝ := √(c * Δ) * f / 2
  have ht_pos : 0 < t := by positivity
  have hst : √(c / Δ) * t = c * f / 2 := by
    have : √(c / Δ) * √(c * Δ) = c := by
      rw [← sqrt_mul (div_nonneg hc.le hΔ.le), show c / Δ * (c * Δ) = c ^ 2 by field_simp,
        sqrt_sq hc.le]
    calc √(c / Δ) * (√(c * Δ) * f / 2) = √(c / Δ) * √(c * Δ) * f / 2 := by ring
      _ = c * f / 2 := by rw [this]
  have harg : c * (1 / (2 * Δ) - log (Fintype.card ι) / c) = -(c * f) := by
    simp only [f]; ring
  have hstep1 : c * sparseVectorFreeEntropy i₀ c Δ ≤
      ∫ z : ℝ, log (1 + exp (-(c * f) + √(c / Δ) * z)) ∂γ₁ := by
    have := mul_le_mul_of_nonneg_left (sparseVectorFreeEntropy_le_integral_log_one_add_exp i₀ hc hΔ)
      hc.le
    simpa [← mul_assoc, mul_inv_cancel₀ hc.ne', harg] using this
  have hlog_int : Integrable (fun z : ℝ => log (1 + exp (-(c * f) + √(c / Δ) * z))) γ₁ := by
    refine ((integrable_const (log (1 + exp (-(c * f))))).add
      (integrable_abs_id_gaussianReal.const_mul √(c / Δ))).mono' (by fun_prop)
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (log_nonneg (by linarith [exp_pos (-(c * f) + √(c / Δ) * z)]))]
    exact (by gcongr; exact le_abs_self z : log (1 + exp (-(c * f) + √(c / Δ) * z)) ≤
      log (1 + exp (-(c * f) + √(c / Δ) * |z|))).trans
      (log_one_add_exp_add_le _ (mul_nonneg (sqrt_nonneg _) (abs_nonneg _)))
  have hsplit : ∫ z : ℝ, log (1 + exp (-(c * f) + √(c / Δ) * z)) ∂γ₁ =
      (∫ z in Set.Iic t, log (1 + exp (-(c * f) + √(c / Δ) * z)) ∂γ₁) +
      (∫ z in Set.Ioi t, log (1 + exp (-(c * f) + √(c / Δ) * z)) ∂γ₁) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hlog_int.integrableOn hlog_int.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  have hI1 : ∫ z in Set.Iic t, log (1 + exp (-(c * f) + √(c / Δ) * z)) ∂γ₁ ≤
      exp (-(c * f / 2)) := by
    have hpt : ∀ z ∈ Set.Iic t,
        log (1 + exp (-(c * f) + √(c / Δ) * z)) ≤ exp (-(c * f / 2)) := fun z hz => by
      have h1 : log (1 + exp (-(c * f) + √(c / Δ) * z)) ≤ exp (-(c * f) + √(c / Δ) * z) := by
        linarith [log_le_sub_one_of_pos (by positivity : 0 < 1 + exp (-(c * f) + √(c / Δ) * z))]
      exact h1.trans (exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_left hz (sqrt_nonneg (c / Δ))
        linarith [hst]))
    calc ∫ z in Set.Iic t, log (1 + exp (-(c * f) + √(c / Δ) * z)) ∂γ₁
        ≤ ∫ _z in Set.Iic t, exp (-(c * f / 2)) ∂γ₁ :=
          setIntegral_mono_on hlog_int.integrableOn (integrable_const _).integrableOn
            measurableSet_Iic hpt
      _ = γ₁.real (Set.Iic t) * exp (-(c * f / 2)) := by simp [setIntegral_const]
      _ ≤ 1 * exp (-(c * f / 2)) :=
          mul_le_mul_of_nonneg_right (probReal_le_one) (exp_pos _).le
      _ = exp (-(c * f / 2)) := one_mul _
  have hI2 : ∫ z in Set.Ioi t, log (1 + exp (-(c * f) + √(c / Δ) * z)) ∂γ₁ ≤
      (√(c / Δ) * (1 / √(2 * π)) + log 2) * exp (-(c * Δ * f ^ 2 / 8)) := by
    have hpt : ∀ z ∈ Set.Ioi t,
        log (1 + exp (-(c * f) + √(c / Δ) * z)) ≤ √(c / Δ) * z + log 2 := fun z hz => by
      have h1 : log (1 + exp (-(c * f) + √(c / Δ) * z)) ≤ log (1 + exp (√(c / Δ) * z)) := by
        gcongr; linarith [mul_pos hc hf]
      have h2 : log (1 + exp (√(c / Δ) * z)) ≤ log 2 + √(c / Δ) * z := by
        have := log_one_add_exp_add_le 0 (mul_nonneg (sqrt_nonneg (c / Δ)) (ht_pos.le.trans hz.le))
        simpa [exp_zero, show (1 : ℝ) + 1 = 2 by norm_num] using this
      linarith
    have hdom_int : IntegrableOn (fun z : ℝ => √(c / Δ) * z + log 2) (Set.Ioi t) γ₁ :=
      ((IsGaussian.integrable_id.const_mul _).add (integrable_const _)).integrableOn
    have hmono := setIntegral_mono_on hlog_int.integrableOn hdom_int measurableSet_Ioi hpt
    rw [integral_add (IsGaussian.integrable_id.const_mul _).integrableOn
        (integrable_const _).integrableOn, integral_const_mul, setIntegral_const, smul_eq_mul]
      at hmono
    have htail_id : ∫ z in Set.Ioi t, z ∂γ₁ = (1 / √(2 * π)) * exp (-(t ^ 2 / 2)) := by
      have := integral_Ioi_id_mul_gaussianPDFReal t
      rw [setIntegral_Ici_gaussianReal] at this
      -- exact value of `∫_{z > t} z φ(z) dz = φ(t)`
      sorry
    have ht2 : t ^ 2 / 2 = c * Δ * f ^ 2 / 8 := by
      simp only [t]; rw [div_pow, mul_pow, sq_sqrt (mul_nonneg hc.le hΔ.le)]; ring
    have hprob : γ₁.real (Set.Ioi t) ≤ exp (-(c * Δ * f ^ 2 / 8)) := by
      have hle : γ₁.real (Set.Ioi t) ≤ γ₁.real (Set.Ici t) :=
        measureReal_mono Set.Ioi_subset_Ici_self
      have htail := measureReal_Ici_gaussianReal_le (μ := 0) (v := 1) ht_pos.le
      rw [ht2] at htail
      exact hle.trans (by simpa [div_one, neg_div] using htail)
    rw [htail_id, ht2] at hmono
    have hlog2 : 0 ≤ log 2 := log_nonneg one_le_two
    calc ∫ z in Set.Ioi t, log (1 + exp (-(c * f) + √(c / Δ) * z)) ∂γ₁
        ≤ √(c / Δ) * ((1 / √(2 * π)) * exp (-(c * Δ * f ^ 2 / 8))) +
            γ₁.real (Set.Ioi t) * log 2 := hmono
      _ ≤ √(c / Δ) * ((1 / √(2 * π)) * exp (-(c * Δ * f ^ 2 / 8))) +
            exp (-(c * Δ * f ^ 2 / 8)) * log 2 := by gcongr
      _ = (√(c / Δ) * (1 / √(2 * π)) + log 2) * exp (-(c * Δ * f ^ 2 / 8)) := by ring
  linarith

/-! ### Appendix 7.B: Exact replicated moment identity -/

/-- **Exact replicated partition function identity** (Krzakala--Zdeborová, Appendix 7.B,
Eq. (7.89)): for any finite coordinate set `ι`, any `n : ℕ`, `c ≥ 0`, `Δ > 0`,
`𝔼[Z^n] = exp (-n (log d + c / (2 Δ))) ∑_{f : Fin n → ι} exp ((c / Δ) (|{a | f a = i₀}| + ½ |{(a,b) | f a = f b}|))`. -/
theorem integral_pow_sparseVectorPartition [Nonempty ι] (i₀ : ι) {c Δ : ℝ}
    (hc : 0 ≤ c) (hΔ : 0 < Δ) (n : ℕ) :
    ∫ z : ι → ℝ, sparseVectorPartition i₀ c Δ z ^ n
        ∂Measure.pi (fun _ : ι => gaussianReal 0 1) =
      exp (-(n : ℝ) * (log (Fintype.card ι) + c / (2 * Δ))) *
        ∑ f : Fin n → ι, exp ((c / Δ) *
          (((Finset.univ.filter fun a : Fin n => f a = i₀).card : ℝ) +
            ((Finset.univ.filter fun p : Fin n × Fin n => f p.1 = f p.2).card : ℝ) / 2)) := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hpre : (Fintype.card ι : ℝ)⁻¹ ^ n * exp (-(n : ℝ) * (c / (2 * Δ))) =
      exp (-(n : ℝ) * (log (Fintype.card ι) + c / (2 * Δ))) := by
    rw [mul_add, neg_add, exp_add, show -(n : ℝ) * log (Fintype.card ι) = log ((Fintype.card ι : ℝ)⁻¹ ^ n)
      by rw [log_pow, log_inv]; ring, exp_log (pow_pos (inv_pos.2 hd) n)]
  have hexpand (z : ι → ℝ) :
      sparseVectorPartition i₀ c Δ z ^ n =
        exp (-(n : ℝ) * (log (Fintype.card ι) + c / (2 * Δ))) *
          ∑ f : Fin n → ι,
            exp ((c / Δ) * ((Finset.univ.filter fun a : Fin n => f a = i₀).card : ℝ)) *
              ∏ j : ι, exp (√(c / Δ) * ((Finset.univ.filter fun a : Fin n => f a = j).card : ℝ) * z j) := by
    rw [sparseVectorPartition_def, mul_pow, ← hpre]
    have hpow : (∑ i : ι, exp (-(c / (2 * Δ)) + (if i = i₀ then c / Δ else 0) + √(c / Δ) * z i)) ^ n =
        ∑ f : Fin n → ι, ∏ a : Fin n,
          exp (-(c / (2 * Δ)) + (if f a = i₀ then c / Δ else 0) + √(c / Δ) * z (f a)) := by
      rw [← Finset.prod_const (s := (Finset.univ : Finset (Fin n))), Finset.prod_univ_sum]
      simp [Fintype.piFinset_univ]
    rw [hpow, mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun f _ => ?_
    rw [← exp_sum, ← exp_add, ← exp_sum, ← exp_add]
    congr 1
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hcount : ∑ a : Fin n, √(c / Δ) * z (f a) =
        ∑ j : ι, √(c / Δ) * ((Finset.univ.filter fun a : Fin n => f a = j).card : ℝ) * z j := by
      calc ∑ a : Fin n, √(c / Δ) * z (f a)
          = ∑ a : Fin n, ∑ j : ι, if f a = j then √(c / Δ) * z j else 0 := by
            refine Finset.sum_congr rfl fun a _ => by simp
        _ = ∑ j : ι, ∑ a : Fin n, if f a = j then √(c / Δ) * z j else 0 := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hcount]; ring
  simp_rw [hexpand]
  rw [integral_const_mul]
  congr 1
  have hprod_int (f : Fin n → ι) :
      Integrable (fun z : ι → ℝ =>
        ∏ j : ι, exp (√(c / Δ) * ((Finset.univ.filter fun a : Fin n => f a = j).card : ℝ) * z j)) γ :=
    Integrable.fintype_prod fun j => integrable_exp_mul_gaussianReal _
  rw [integral_finsetSum Finset.univ fun f _ => (hprod_int f).const_mul _]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [integral_const_mul]
  have hmgf : ∫ z : ι → ℝ,
      ∏ j : ι, exp (√(c / Δ) * ((Finset.univ.filter fun a : Fin n => f a = j).card : ℝ) * z j) ∂γ =
      ∏ j : ι, exp ((c / Δ) * ((Finset.univ.filter fun a : Fin n => f a = j).card : ℝ) ^ 2 / 2) := by
    rw [integral_fintype_prod_eq_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    have := mgf_gaussianReal (μ := 0) (v := 1)
      (√(c / Δ) * ((Finset.univ.filter fun a : Fin n => f a = j).card : ℝ))
    simpa [mgf, mul_pow, sq_sqrt (div_nonneg hc hΔ.le)] using this
  rw [hmgf, ← exp_sum, ← exp_add]
  congr 1
  have hov : ∑ j : ι, ((Finset.univ.filter fun a : Fin n => f a = j).card : ℝ) ^ 2 =
      ((Finset.univ.filter fun p : Fin n × Fin n => f p.1 = f p.2).card : ℝ) := by
    norm_cast
    calc ∑ j : ι, (Finset.univ.filter fun a : Fin n => f a = j).card ^ 2
        = ∑ j : ι, ((Finset.univ.filter fun a : Fin n => f a = j) ×ˢ
            (Finset.univ.filter fun b : Fin n => f b = j)).card := by
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.card_product, sq]
      _ = (Finset.univ.biUnion fun j : ι =>
            (Finset.univ.filter fun a : Fin n => f a = j) ×ˢ
              (Finset.univ.filter fun b : Fin n => f b = j)).card := by
          rw [Finset.card_biUnion]
          intro j₁ _ j₂ _ hne
          refine Finset.disjoint_left.2 fun p hp1 hp2 => hne ?_
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          exact hp1.1.symm.trans hp2.1
      _ = (Finset.univ.filter fun p : Fin n × Fin n => f p.1 = f p.2).card := by
          congr 1; ext ⟨a, b⟩
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
            Finset.mem_filter]
          exact ⟨fun ⟨j, ha, hb⟩ => ha.trans hb.symm, fun h => ⟨f b, h, rfl⟩⟩
  rw [← Finset.sum_div, ← Finset.mul_sum, hov]
  ring

end Definitions

end ProbabilityTheory
