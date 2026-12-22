/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.JensenLog
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianStein
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Basic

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

/-- The null likelihood ratio (no planted coordinate):
`Z_null(z) = d⁻¹ * ∑ i : ι, exp (-(c / (2 Δ)) + √(c / Δ) * z i)`. -/
private def sparseVectorNullZ (c Δ : ℝ) (z : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, exp (-(c / (2 * Δ)) + √(c / Δ) * z i)

/-- Each summand of `sparseVectorNullZ` has unit expectation under i.i.d. standard Gaussian
noise. -/
private theorem integral_exp_sparseVectorNull_term {κ : Type*} [Fintype κ]
    {c Δ : ℝ} (hc : 0 ≤ c) (hΔ : 0 < Δ) (i : κ) :
    ∫ z : κ → ℝ, exp (-(c / (2 * Δ)) + √(c / Δ) * z i)
        ∂Measure.pi (fun _ : κ => gaussianReal 0 1) = 1 := by
  have hmp := measurePreserving_eval (fun _ : κ => gaussianReal (0 : ℝ) 1) i
  have hcomp : ∫ z : κ → ℝ, exp (-(c / (2 * Δ)) + √(c / Δ) * z i)
        ∂Measure.pi (fun _ : κ => gaussianReal 0 1) =
      ∫ x : ℝ, exp (-(c / (2 * Δ)) + √(c / Δ) * x) ∂gaussianReal 0 1 := by
    have hm := integral_map (μ := Measure.pi (fun _ : κ => gaussianReal (0 : ℝ) 1))
      hmp.measurable.aemeasurable
      ((by fun_prop : Continuous fun x : ℝ => exp (-(c / (2 * Δ)) + √(c / Δ) * x))
        |>.aestronglyMeasurable)
    rw [hmp.map_eq] at hm
    exact hm.symm
  have h := TauCeti.Probability.integral_exp_mul_sub_gaussianReal 0 √(c / Δ) 1
  rw [zero_mul, zero_add, NNReal.coe_one, one_mul, sq_sqrt (div_nonneg hc hΔ.le), div_div] at h
  rw [hcomp]
  convert h using 3 with x
  ring_nf

/-- Elementary inequality: for `a : ℝ` and `b ≥ 0`, `log (1 + exp (a + b)) ≤ log (1 + exp a) + b`. -/
theorem log_one_add_exp_add_le (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    log (1 + exp (a + b)) ≤ log (1 + exp a) + b := by
  have h1 : 1 + exp (a + b) ≤ (1 + exp a) * exp b := by
    rw [add_mul, one_mul, ← exp_add]
    exact add_le_add_left (one_le_exp hb) _
  have := log_le_log (by positivity) h1
  rwa [log_mul (by positivity) (exp_pos b).ne', log_exp] at this

/-- `z ↦ log (1 + exp (a + b * z))` is integrable against `gaussianReal 0 1` for `b ≥ 0`. -/
private theorem integrable_log_one_add_exp_add_mul_gaussianReal (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Integrable (fun z : ℝ => log (1 + exp (a + b * z))) (gaussianReal 0 1) := by
  have hcont : Continuous fun z : ℝ => log (1 + exp (a + b * z)) :=
    Continuous.log (by fun_prop) fun z => (by positivity : 0 < 1 + exp (a + b * z)).ne'
  refine ((integrable_const (log (1 + exp a))).add
    (integrable_abs_id_gaussianReal.const_mul b)).mono' hcont.aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (log_nonneg (by linarith [exp_pos (a + b * z)]))]
  exact (by gcongr; exact le_abs_self z :
    log (1 + exp (a + b * z)) ≤ log (1 + exp (a + b * |z|))).trans
    (log_one_add_exp_add_le a (mul_nonneg hb (abs_nonneg z)))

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
    exact ⟨by linarith [(abs_le.1 h1).1, (abs_le.1 h2).1, (abs_le.1 h3).1],
      by linarith [(abs_le.1 h1).2, (abs_le.1 h2).2, (abs_le.1 h3).2]⟩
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
      (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).integrable_comp_of_integrable
        integrable_abs_id_gaussianReal).const_mul _
  refine hdom.mono' ?_ (.of_forall fun z => abs_log_sparseVectorPartition_le i₀ c Δ z)
  have hc : Continuous fun z : ι → ℝ => log (sparseVectorPartition i₀ c Δ z) := by
    refine Continuous.log ?_ fun z => (sparseVectorPartition_pos i₀ c Δ z).ne'
    change Continuous fun z : ι → ℝ => (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
      exp (-(c / (2 * Δ)) + (if i = i₀ then c / Δ else 0) + √(c / Δ) * z i)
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
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i₀).integrable_comp_of_integrable
      IsGaussian.integrable_id
  have hmean : ∫ z : ι → ℝ, z i₀ ∂γ = 0 := by
    have hmp := measurePreserving_eval (fun _ : ι => gaussianReal (0 : ℝ) 1) i₀
    have hcomp : ∫ z : ι → ℝ, z i₀ ∂γ = ∫ x : ℝ, x ∂gaussianReal 0 1 := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
    rw [hcomp, integral_id_gaussianReal]
  have hmono := integral_mono ((integrable_const _).add (hzi.const_mul _))
    (integrable_log_sparseVectorPartition i₀ c Δ) hpt
  have hadd := integral_add (integrable_const (c / (2 * Δ) - log (Fintype.card ι)))
    (hzi.const_mul √(c / Δ)) (μ := γ)
  dsimp only [Pi.add_apply] at hadd hmono
  rw [hadd, integral_const, probReal_univ, one_smul, integral_const_mul, hmean, mul_zero,
    add_zero] at hmono
  rw [sparseVectorFreeEntropy_def]
  have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 hc.le)
  have heq : c⁻¹ * (c / (2 * Δ) - log (Fintype.card ι)) =
      1 / (2 * Δ) - log (Fintype.card ι) / c := by
    field_simp
  linarith

omit [DecidableEq ι] in
/-- `|log (sparseVectorNullZ c Δ z)| ≤ log d + c / (2 Δ) + √(c / Δ) * ∑ |z j|`. -/
private theorem abs_log_sparseVectorNullZ_le [Nonempty ι] {c Δ : ℝ} (hc : 0 < c) (hΔ : 0 < Δ)
    (z : ι → ℝ) :
    |log (sparseVectorNullZ c Δ z)| ≤
      log (Fintype.card ι) + c / (2 * Δ) + √(c / Δ) * ∑ j : ι, |z j| := by
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hpos : 0 < sparseVectorNullZ c Δ z :=
    mul_pos (inv_pos.2 hd) (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty)
  set B := c / (2 * Δ) + √(c / Δ) * ∑ j : ι, |z j|
  have hB (i : ι) : |-(c / (2 * Δ)) + √(c / Δ) * z i| ≤ B := by
    have h1 : |√(c / Δ) * z i| ≤ √(c / Δ) * ∑ j : ι, |z j| := by
      rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => abs_nonneg (z j)) (Finset.mem_univ i)) (sqrt_nonneg _)
    calc |-(c / (2 * Δ)) + √(c / Δ) * z i|
        ≤ |-(c / (2 * Δ))| + |√(c / Δ) * z i| := abs_add_le _ _
      _ ≤ c / (2 * Δ) + √(c / Δ) * ∑ j : ι, |z j| := by
          rw [abs_neg, abs_of_nonneg (by positivity)]; linarith
  have hlo : exp (-B) ≤ sparseVectorNullZ c Δ z := by
    rw [sparseVectorNullZ]
    calc exp (-B) = (Fintype.card ι : ℝ)⁻¹ * ∑ _ : ι, exp (-B) := by simp [hd.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => exp_le_exp.2 (neg_le_of_abs_le (hB i))) (inv_nonneg.2 hd.le)
  have hhi : sparseVectorNullZ c Δ z ≤ exp B := by
    rw [sparseVectorNullZ]
    calc _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _ : ι, exp B := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => exp_le_exp.2 (le_of_abs_le (hB i))) (inv_nonneg.2 hd.le)
      _ = exp B := by simp [hd.ne']
  have hlog_lo : -B ≤ log (sparseVectorNullZ c Δ z) := by
    simpa [log_exp] using log_le_log (exp_pos (-B)) hlo
  have hlog_hi : log (sparseVectorNullZ c Δ z) ≤ B := by
    simpa [log_exp] using log_le_log hpos hhi
  have hlogd : 0 ≤ log (Fintype.card ι) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  exact abs_le.2 ⟨by linarith, by linarith⟩

omit [DecidableEq ι] in
/-- Integrability of `exp (-(c / (2 Δ)) + √(c / Δ) * z i) * log (sparseVectorNullZ c Δ z)` under
i.i.d. standard Gaussian noise. -/
private theorem integrable_exp_mul_log_sparseVectorNullZ [Nonempty ι] {c Δ : ℝ}
    (hc : 0 < c) (hΔ : 0 < Δ) (i : ι) :
    Integrable (fun z : ι → ℝ =>
        exp (-(c / (2 * Δ)) + √(c / Δ) * z i) * log (sparseVectorNullZ c Δ z))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  classical
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1
  set a := √(c / Δ)
  have heval_exp (t : ℝ) : Integrable (fun z : ι → ℝ => exp (t * z i)) γ :=
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).integrable_comp_of_integrable
      (integrable_exp_mul_gaussianReal t)
  have hdom : Integrable (fun z : ι → ℝ =>
      exp (-(c / (2 * Δ)) + a * z i) *
        (log (Fintype.card ι) + c / (2 * Δ) + a * ∑ j : ι, |z j|)) γ := by
    have hsum_int : Integrable (fun z : ι → ℝ =>
        ∑ j : ι, exp (a * z i) * |z j|) γ := by
      refine integrable_finsetSum Finset.univ fun j _ => ?_
      have h1 := heval_exp (a + 1)
      have h2 := heval_exp (a - 1)
      by_cases hij : j = i
      · subst hij
        refine (h1.add h2).mono' (by fun_prop) (.of_forall fun z => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (abs_nonneg _))]
        rcases le_total 0 (z j) with hz | hz
        · rw [abs_of_nonneg hz]
          have : z j ≤ exp (z j) := by linarith [add_one_le_exp (z j)]
          calc exp (a * z j) * z j ≤ exp (a * z j) * exp (z j) :=
                mul_le_mul_of_nonneg_left this (exp_pos _).le
            _ = exp ((a + 1) * z j) := by rw [← exp_add]; ring_nf
            _ ≤ _ := le_add_of_nonneg_right (exp_pos _).le
        · rw [abs_of_nonpos hz]
          have : -z j ≤ exp (-z j) := by linarith [add_one_le_exp (-z j)]
          calc exp (a * z j) * -z j ≤ exp (a * z j) * exp (-z j) :=
                mul_le_mul_of_nonneg_left this (exp_pos _).le
            _ = exp ((a - 1) * z j) := by rw [← exp_add]; ring_nf
            _ ≤ _ := le_add_of_nonneg_left (exp_pos _).le
      · have hprod : Integrable (fun z : ι → ℝ =>
            ∏ k : ι, (if k = i then exp (a * z k) else if k = j then |z k| else 1)) γ :=
          Integrable.fintype_prod
            (f := fun k x => if k = i then exp (a * x) else if k = j then |x| else 1)
            fun k => by
              split_ifs
              · exact integrable_exp_mul_gaussianReal _
              · exact integrable_abs_id_gaussianReal
              · exact integrable_const 1
        refine hprod.congr (.of_forall fun z => ?_)
        have : ∏ k : ι, (if k = i then exp (a * z k) else if k = j then |z k| else 1) =
            exp (a * z i) * |z j| := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ite_eq_left rfl,
            ← Finset.mul_prod_erase (Finset.univ.erase i) _
              (Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩),
            ite_eq_right hij, ite_eq_left rfl,
            Finset.prod_eq_one fun k hk => by
              have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hk)).1
              have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
              simp [hki, hkj],
            mul_one]
        exact this
    have hall := (((heval_exp a).const_mul (log (Fintype.card ι) + c / (2 * Δ))).add
      (hsum_int.const_mul a)).const_mul (exp (-(c / (2 * Δ))))
    refine hall.congr (.of_forall fun z => ?_)
    dsimp only [Pi.add_apply]
    rw [exp_add, ← Finset.mul_sum]; ring
  have hmeas : Continuous fun z : ι → ℝ =>
      exp (-(c / (2 * Δ)) + a * z i) * log (sparseVectorNullZ c Δ z) := by
    refine Continuous.mul (by fun_prop) (Continuous.log ?_ fun z => ?_)
    · change Continuous fun z : ι → ℝ =>
        (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, exp (-(c / (2 * Δ)) + √(c / Δ) * z j)
      fun_prop
    · exact (mul_pos (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos))
        (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty)).ne'
  refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun z => ?_)
  rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_log_sparseVectorNullZ_le hc hΔ z) (exp_pos _).le

/-- Splitting `ι` at `i` gives a measure-preserving equivalence from
`γ₁ × ∏_{j ≠ i} γ₁` to `∏_{j : ι} γ₁`. -/
private def splitCoordEquiv (i : ι) :
    (ℝ × ({j : ι // j ≠ i} → ℝ)) ≃ᵐ (ι → ℝ) :=
  ((MeasurableEquiv.funUnique {j : ι // j = i} ℝ).symm.prodCongr
    (MeasurableEquiv.refl _)).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (· = i)).symm

omit [Fintype ι] in
private theorem splitCoordEquiv_apply (i : ι) (p : ℝ × ({j : ι // j ≠ i} → ℝ)) :
    splitCoordEquiv i p = fun j : ι => if h : j = i then p.1 else p.2 ⟨j, h⟩ := by
  ext j
  by_cases h : j = i
  · subst h
    simp [splitCoordEquiv, MeasurableEquiv.piEquivPiSubtypeProd]
    rfl
  · simp [splitCoordEquiv, MeasurableEquiv.piEquivPiSubtypeProd, h]
    rfl

private theorem measurePreserving_splitCoordEquiv (γ₁ : Measure ℝ) [IsProbabilityMeasure γ₁]
    (i : ι) :
    MeasurePreserving (splitCoordEquiv i)
      (γ₁.prod (Measure.pi fun _ : {j : ι // j ≠ i} => γ₁))
      (Measure.pi fun _ : ι => γ₁) := by
  have h1 := (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => γ₁) (· = i)).symm
  have h2 : MeasurePreserving (MeasurableEquiv.funUnique {j : ι // j = i} ℝ).symm
      γ₁ (@Measure.pi {j : ι // j = i} (fun _ => ℝ) (Subtype.fintype (· = i))
        (fun _ => inferInstance) (fun _ => γ₁)) := by
    have hft : Subtype.fintype (· = i) = Fintype.subtypeEq i := Subsingleton.elim _ _
    rw [hft]
    refine ⟨(MeasurableEquiv.funUnique {j : ι // j = i} ℝ).symm.measurable, ?_⟩
    refine (Measure.pi_eq (μ := fun _ : {j : ι // j = i} => γ₁) fun s hs => ?_).symm
    rw [Measure.map_apply (MeasurableEquiv.funUnique {j : ι // j = i} ℝ).symm.measurable
      (MeasurableSet.univ_pi hs)]
    have hpre : (MeasurableEquiv.funUnique {j : ι // j = i} ℝ).symm ⁻¹' Set.pi Set.univ s =
        s ⟨i, rfl⟩ := by
      ext x; simp [MeasurableEquiv.funUnique, Set.mem_pi]
    rw [hpre]
    have hprod : ∏ j : {j : ι // j = i}, γ₁ (s j) = γ₁ (s ⟨i, rfl⟩) := by
      rw [Fintype.prod_unique]; rfl
    exact hprod.symm
  exact h1.comp (h2.prod (MeasurePreserving.id _))

/-- Splitting `ι` at `i` integrates a single coordinate separately under `Measure.pi`. -/
private theorem integral_pi_split_coord {f : (ι → ℝ) → ℝ} (γ₁ : Measure ℝ) [IsProbabilityMeasure γ₁]
    (i : ι) (hf : Integrable f (Measure.pi fun _ : ι => γ₁)) :
    ∫ z : ι → ℝ, f z ∂Measure.pi (fun _ : ι => γ₁) =
      ∫ w : {j : ι // j ≠ i} → ℝ,
        ∫ x : ℝ, f (fun j => if h : j = i then x else w ⟨j, h⟩) ∂γ₁
      ∂Measure.pi (fun _ : {j : ι // j ≠ i} => γ₁) := by
  have hmp := measurePreserving_splitCoordEquiv γ₁ i
  have hcomp := MeasurePreserving.integral_comp' hmp (g := f)
  have hint : Integrable (fun p : ℝ × ({j : ι // j ≠ i} → ℝ) => f (splitCoordEquiv i p))
      (γ₁.prod (Measure.pi fun _ : {j : ι // j ≠ i} => γ₁)) :=
    hmp.integrable_comp_of_integrable hf
  rw [← hcomp, integral_prod_symm (fun p => f (splitCoordEquiv i p)) hint]
  simp_rw [splitCoordEquiv_apply]

/-- Under standard Gaussian noise, `𝔼[log (Z_i₀)] = 𝔼[Z_null log Z_null]` after shifting
coordinate `i₀` by `√(c / Δ)` and averaging over `i₀`. -/
private theorem integral_log_sparseVectorPartition_eq_mul_log [Nonempty ι] {c Δ : ℝ}
    (hc : 0 < c) (hΔ : 0 < Δ) (i₀ : ι) :
    ∫ z : ι → ℝ, log (sparseVectorPartition i₀ c Δ z) ∂Measure.pi (fun _ : ι => gaussianReal 0 1) =
      ∫ z : ι → ℝ, sparseVectorNullZ c Δ z * log (sparseVectorNullZ c Δ z)
        ∂Measure.pi (fun _ : ι => gaussianReal 0 1) := by
  set γ₁ := gaussianReal (0 : ℝ) 1
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι => γ₁
  set a : ℝ := √(c / Δ)
  have ha2 : a ^ 2 = c / Δ := sq_sqrt (div_nonneg hc.le hΔ.le)
  have hshift (z : ι → ℝ) :
      sparseVectorPartition i₀ c Δ z = sparseVectorNullZ c Δ (Function.update z i₀ (z i₀ + a)) := by
    rw [sparseVectorPartition_def, sparseVectorNullZ]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = i₀
    · subst hi; simp only [Function.update_self, ↓reduceIte]; congr 1
      change -(c / (2 * Δ)) + c / Δ + a * z i = -(c / (2 * Δ)) + a * (z i + a)
      linarith [ha2]
    · simp [hi]
  have hperm (i : ι) :
      ∫ z : ι → ℝ, log (sparseVectorPartition i c Δ z) ∂γ =
        ∫ z : ι → ℝ, log (sparseVectorPartition i₀ c Δ z) ∂γ := by
    let e := Equiv.swap i i₀
    have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e) γ γ :=
      measurePreserving_piCongrLeft (fun _ : ι => γ₁) e
    have hcomp (z : ι → ℝ) :
        sparseVectorPartition i c Δ (z ∘ e.symm) = sparseVectorPartition i₀ c Δ z := by
      rw [sparseVectorPartition_def, sparseVectorPartition_def]
      congr 1
      refine (Equiv.sum_comp e.symm fun j =>
        exp (-(c / (2 * Δ)) + (if j = i then c / Δ else 0) + √(c / Δ) * z (e.symm j))).symm.trans ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      have hiff : (e.symm j = i) ↔ (j = i₀) :=
        ⟨fun h => by simpa [e] using congrArg (Equiv.swap i i₀) h, fun h => by simp [e, h]⟩
      by_cases hj : j = i₀
      · simp [e, hj]
      · have hne : Equiv.swap i i₀ j ≠ i := fun h => hj (by
          simpa [Equiv.swap_apply_left] using congrArg (Equiv.swap i i₀) h)
        simp [e, hj, hne]
    have hmp_comp : ∫ z : ι → ℝ, log (sparseVectorPartition i c Δ z) ∂γ =
        ∫ z : ι → ℝ, log (sparseVectorPartition i c Δ (z ∘ e.symm)) ∂γ := by
      have h := (hmp.integral_comp' (g := fun z => log (sparseVectorPartition i c Δ z))).symm
      exact h.trans (integral_congr_ae (.of_forall fun z => by
        refine congrArg log (congrArg (sparseVectorPartition i c Δ) (funext fun j => ?_))
        simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']))
    calc ∫ z : ι → ℝ, log (sparseVectorPartition i c Δ z) ∂γ
        = ∫ z : ι → ℝ, log (sparseVectorPartition i c Δ (z ∘ e.symm)) ∂γ := hmp_comp
      _ = _ := by simp_rw [hcomp]
  have hterm (i : ι) :
      ∫ z : ι → ℝ, log (sparseVectorPartition i c Δ z) ∂γ =
        ∫ z : ι → ℝ, exp (-(c / (2 * Δ)) + a * z i) * log (sparseVectorNullZ c Δ z) ∂γ := by
    rw [integral_pi_split_coord γ₁ i (integrable_log_sparseVectorPartition i c Δ),
      integral_pi_split_coord γ₁ i (integrable_exp_mul_log_sparseVectorNullZ hc hΔ i)]
    refine integral_congr_ae (.of_forall fun w => ?_)
    have hupd (x : ℝ) :
        sparseVectorPartition i c Δ (fun j => if h : j = i then x else w ⟨j, h⟩) =
          sparseVectorNullZ c Δ (fun j => if h : j = i then x + a else w ⟨j, h⟩) := by
      rw [sparseVectorPartition_def, sparseVectorNullZ]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp only [↓reduceIte, ↓reduceDIte]; congr 1
        change -(c / (2 * Δ)) + c / Δ + a * x = -(c / (2 * Δ)) + a * (x + a)
        linarith [ha2]
      · simp [hj]
    simp_rw [hupd]
    have hcm := integral_gaussianReal_add_const_eq
      (fun x => log (sparseVectorNullZ c Δ (fun j => if h : j = i then x else w ⟨j, h⟩))) a
    rw [hcm]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [mul_comm _ (exp _)]
    congr 1; congr 1
    simp only [↓reduceDIte, ha2]; ring
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  calc ∫ z : ι → ℝ, log (sparseVectorPartition i₀ c Δ z) ∂γ
      = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∫ z : ι → ℝ, log (sparseVectorPartition i c Δ z) ∂γ := by
        simp_rw [hperm]; simp [hd.ne']
    _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
          ∫ z : ι → ℝ, exp (-(c / (2 * Δ)) + a * z i) * log (sparseVectorNullZ c Δ z) ∂γ := by
        simp_rw [hterm]
    _ = ∫ z : ι → ℝ, sparseVectorNullZ c Δ z * log (sparseVectorNullZ c Δ z) ∂γ := by
        rw [← integral_finsetSum Finset.univ fun i _ =>
            integrable_exp_mul_log_sparseVectorNullZ hc hΔ i, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun z => ?_)
        simp only [sparseVectorNullZ, mul_assoc, ← Finset.sum_mul]

/-- Nonnegativity of `sparseVectorFreeEntropy`: for any `c > 0` and `Δ > 0`, `0 ≤ Φ_N(Δ)`.
Proof: `Φ_N` is `c⁻¹` times the KL divergence of the model law from the null Gaussian law, so
using `Z_null` under the null law gives `𝔼_null [Z_null log Z_null] ≥ 𝔼_null [Z_null - 1] = 0`. -/
theorem sparseVectorFreeEntropy_nonneg [Nonempty ι] (i₀ : ι) {c Δ : ℝ} (hc : 0 < c) (hΔ : 0 < Δ) :
    0 ≤ sparseVectorFreeEntropy i₀ c Δ := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1
  have hZ_pos (z : ι → ℝ) : 0 < sparseVectorNullZ c Δ z :=
    mul_pos (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos))
      (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty)
  have hpt (z : ι → ℝ) : sparseVectorNullZ c Δ z - 1 ≤
      sparseVectorNullZ c Δ z * log (sparseVectorNullZ c Δ z) := by
    have h := log_le_sub_one_of_pos (inv_pos.2 (hZ_pos z))
    rw [log_inv] at h
    have := mul_le_mul_of_nonneg_left h (hZ_pos z).le
    have hinv : sparseVectorNullZ c Δ z * (sparseVectorNullZ c Δ z)⁻¹ = 1 :=
      mul_inv_cancel₀ (hZ_pos z).ne'
    linarith
  have hZ_int : Integrable (sparseVectorNullZ c Δ) γ := by
    have hterm_int (i : ι) : Integrable (fun z : ι → ℝ =>
        exp (-(c / (2 * Δ)) + √(c / Δ) * z i)) γ :=
      ((measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).integrable_comp_of_integrable
        (integrable_exp_mul_gaussianReal √(c / Δ)) |>.const_mul (exp (-(c / (2 * Δ))))).congr
        (.of_forall fun z => (exp_add _ _).symm)
    exact (integrable_finsetSum Finset.univ fun i _ => hterm_int i).const_mul (Fintype.card ι : ℝ)⁻¹
  have hZlog_int : Integrable (fun z => sparseVectorNullZ c Δ z * log (sparseVectorNullZ c Δ z)) γ :=
    ((integrable_finsetSum Finset.univ fun i _ =>
      integrable_exp_mul_log_sparseVectorNullZ hc hΔ i).const_mul (Fintype.card ι : ℝ)⁻¹).congr
      (.of_forall fun z => by simp only [sparseVectorNullZ, mul_assoc, ← Finset.sum_mul])
  have hZ_mean : ∫ z : ι → ℝ, sparseVectorNullZ c Δ z ∂γ = 1 := by
    have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
    simp_rw [sparseVectorNullZ]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => by
      exact ((measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).integrable_comp_of_integrable
        (integrable_exp_mul_gaussianReal √(c / Δ))).const_mul (exp (-(c / (2 * Δ))))
        |>.congr (.of_forall fun z => (exp_add _ _).symm)]
    have hterm (i : ι) : ∫ z : ι → ℝ, exp (-(c / (2 * Δ)) + √(c / Δ) * z i) ∂γ = 1 :=
      integral_exp_sparseVectorNull_term hc.le hΔ i
    simp [hterm, hd.ne']
  rw [sparseVectorFreeEntropy_def, integral_log_sparseVectorPartition_eq_mul_log hc hΔ i₀]
  refine mul_nonneg (inv_nonneg.2 hc.le) ?_
  have hnn : 0 ≤ ∫ z : ι → ℝ, (sparseVectorNullZ c Δ z - 1) ∂γ := by
    rw [integral_sub hZ_int (integrable_const _), hZ_mean, integral_const, probReal_univ,
      one_smul, sub_self]
  exact hnn.trans (integral_mono (hZ_int.sub (integrable_const _)) hZlog_int hpt)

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
  set γr : Measure ({j : ι // j ≠ i₀} → ℝ) := Measure.pi fun _ => γ₁
  rw [sparseVectorFreeEntropy_def,
    integral_pi_split_coord γ₁ i₀ (integrable_log_sparseVectorPartition i₀ c Δ)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hc.le)
  have he_mp := measurePreserving_splitCoordEquiv γ₁ i₀
  have hlog_prod_int : Integrable (fun p : ℝ × ({j : ι // j ≠ i₀} → ℝ) =>
      log (sparseVectorPartition i₀ c Δ (fun j => if h : j = i₀ then p.1 else p.2 ⟨j, h⟩)))
      (γ₁.prod γr) := by
    have h := he_mp.integrable_comp_of_integrable (integrable_log_sparseVectorPartition i₀ c Δ)
    exact h.congr (.of_forall fun p => by rw [Function.comp_apply, splitCoordEquiv_apply])
  have hswap : ∫ w, ∫ x, log (sparseVectorPartition i₀ c Δ
        (fun j => if h : j = i₀ then x else w ⟨j, h⟩)) ∂γ₁ ∂γr =
      ∫ x, ∫ w, log (sparseVectorPartition i₀ c Δ
        (fun j => if h : j = i₀ then x else w ⟨j, h⟩)) ∂γr ∂γ₁ :=
    (integral_prod_symm _ hlog_prod_int).symm.trans (integral_prod _ hlog_prod_int)
  rw [hswap]
  have hpt (x : ℝ) :
      ∫ w, log (sparseVectorPartition i₀ c Δ (fun j => if h : j = i₀ then x else w ⟨j, h⟩)) ∂γr ≤
        log (1 + exp (c * (1 / (2 * Δ) - log (Fintype.card ι) / c) + √(c / Δ) * x)) := by
    set g : ({j : ι // j ≠ i₀} → ℝ) → ℝ := fun w =>
      sparseVectorPartition i₀ c Δ (fun j => if h : j = i₀ then x else w ⟨j, h⟩)
    have hg_pos (w) : 0 < g w := sparseVectorPartition_pos i₀ c Δ _
    have hsplit (w) : g w =
        (Fintype.card ι : ℝ)⁻¹ * exp (c / (2 * Δ) + √(c / Δ) * x) +
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : {j : ι // j ≠ i₀},
          exp (-(c / (2 * Δ)) + √(c / Δ) * w i) := by
      simp only [g, sparseVectorPartition_def]
      rw [← mul_add]; congr 1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      congr 1
      · simp [show -(c / (2 * Δ)) + c / Δ = c / (2 * Δ) by ring]
      · refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.1 hj).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun b _ => ⟨b.val, Finset.mem_erase.2 ⟨b.property, Finset.mem_univ _⟩, rfl⟩)
          fun j hj => by simp [(Finset.mem_erase.1 hj).1]
    have hterm_int (i : {j : ι // j ≠ i₀}) :
        Integrable (fun w : {j : ι // j ≠ i₀} → ℝ => exp (-(c / (2 * Δ)) + √(c / Δ) * w i)) γr :=
      ((measurePreserving_eval (fun _ : {j : ι // j ≠ i₀} => γ₁) i).integrable_comp_of_integrable
        (integrable_exp_mul_gaussianReal √(c / Δ)) |>.const_mul (exp (-(c / (2 * Δ))))).congr
        (.of_forall fun w => (exp_add _ _).symm)
    have hg_int : Integrable g γr := by
      have hfn : g = fun w =>
          (Fintype.card ι : ℝ)⁻¹ * exp (c / (2 * Δ) + √(c / Δ) * x) +
          (Fintype.card ι : ℝ)⁻¹ * ∑ i : {j : ι // j ≠ i₀},
            exp (-(c / (2 * Δ)) + √(c / Δ) * w i) := funext hsplit
      rw [hfn]
      exact (integrable_const _).add
        ((integrable_finsetSum Finset.univ fun i _ => hterm_int i).const_mul _)
    have hg_mean : ∫ w, g w ∂γr ≤
        1 + exp (c * (1 / (2 * Δ) - log (Fintype.card ι) / c) + √(c / Δ) * x) := by
      have hfn : g = fun w =>
          (Fintype.card ι : ℝ)⁻¹ * exp (c / (2 * Δ) + √(c / Δ) * x) +
          (Fintype.card ι : ℝ)⁻¹ * ∑ i : {j : ι // j ≠ i₀},
            exp (-(c / (2 * Δ)) + √(c / Δ) * w i) := funext hsplit
      rw [hfn]
      have hadd := integral_add
        (integrable_const ((Fintype.card ι : ℝ)⁻¹ * exp (c / (2 * Δ) + √(c / Δ) * x)))
        ((integrable_finsetSum Finset.univ fun i _ => hterm_int i).const_mul
          (Fintype.card ι : ℝ)⁻¹) (μ := γr)
      rw [hadd, integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_finsetSum Finset.univ fun i _ => hterm_int i]
      have hsum_eq : ∑ i : {j : ι // j ≠ i₀},
          ∫ w, exp (-(c / (2 * Δ)) + √(c / Δ) * w i) ∂γr = (Fintype.card ι - 1 : ℕ) := by
        have ht (i : {j : ι // j ≠ i₀}) := integral_exp_sparseVectorNull_term hc.le hΔ i
        rw [Finset.sum_congr rfl fun i _ => ht i]
        simp [Fintype.card_subtype_compl]
      rw [hsum_eq]
      have hrest : (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι - 1 : ℕ) : ℝ) ≤ 1 := by
        rw [inv_mul_le_iff₀ hd, mul_one]
        exact_mod_cast Nat.sub_le (Fintype.card ι) 1
      have hlead : (Fintype.card ι : ℝ)⁻¹ * exp (c / (2 * Δ) + √(c / Δ) * x) =
          exp (c * (1 / (2 * Δ) - log (Fintype.card ι) / c) + √(c / Δ) * x) := by
        rw [← exp_log (inv_pos.2 hd), ← exp_add, log_inv]; congr 1; field_simp; ring
      linarith
    have hlog_int : Integrable (fun w => log (g w)) γr := by
      have hdom : Integrable (fun w =>
          log (Fintype.card ι) + |c / (2 * Δ)| + |c / Δ| +
            √(c / Δ) * (|x| + ∑ j : {j : ι // j ≠ i₀}, |w j|)) γr :=
        (integrable_const _).add (((integrable_const _).add
          (integrable_finsetSum Finset.univ fun j _ =>
            (measurePreserving_eval (fun _ : {j : ι // j ≠ i₀} => γ₁) j)
              |>.integrable_comp_of_integrable integrable_abs_id_gaussianReal)).const_mul _)
      have hg_cont : Continuous g := by
        have hfn : g = fun w =>
            (Fintype.card ι : ℝ)⁻¹ * exp (c / (2 * Δ) + √(c / Δ) * x) +
            (Fintype.card ι : ℝ)⁻¹ * ∑ i : {j : ι // j ≠ i₀},
              exp (-(c / (2 * Δ)) + √(c / Δ) * w i) := funext hsplit
        rw [hfn]
        fun_prop
      refine hdom.mono' (hg_cont.log fun w => (hg_pos w).ne').aestronglyMeasurable
        (.of_forall fun w => ?_)
      refine (abs_log_sparseVectorPartition_le i₀ c Δ _).trans ?_
      have hsum : ∑ j : ι, |(if h : j = i₀ then x else w ⟨j, h⟩)| =
          |x| + ∑ j : {j : ι // j ≠ i₀}, |w j| := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), dite_eq_left rfl]
        congr 1
        refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.1 hj).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun b _ => ⟨b.val, Finset.mem_erase.2 ⟨b.property, Finset.mem_univ _⟩, rfl⟩)
          (fun j hj => by simp [(Finset.mem_erase.1 hj).1])
      rw [hsum]
    have hg_pos_int : 0 < ∫ w, g w ∂γr :=
      (integral_pos_iff_support_of_nonneg (fun w => (hg_pos w).le) hg_int).2 (by
        rw [Function.support_eq_univ fun w => (hg_pos w).ne', measure_univ]; exact one_pos)
    calc ∫ w, log (g w) ∂γr
        ≤ log (∫ w, g w ∂γr) :=
          integral_log_le_log_integral_of_ae_pos (.of_forall hg_pos) hg_int hlog_int
      _ ≤ _ := log_le_log hg_pos_int hg_mean
  exact integral_mono_ae hlog_prod_int.integral_prod_left
    (integrable_log_one_add_exp_add_mul_gaussianReal _ (sqrt_nonneg _)) (.of_forall hpt)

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
  have hint_lhs := integrable_log_one_add_exp_add_mul_gaussianReal a (sqrt_nonneg (c / Δ))
  have hmono := integral_mono hint_lhs ((integrable_const _).add
    (integrable_abs_id_gaussianReal.const_mul _)) hpt
  have hadd := integral_add (integrable_const (log (1 + exp a)))
    (integrable_abs_id_gaussianReal.const_mul √(c / Δ)) (μ := gaussianReal 0 1)
  dsimp only [Pi.add_apply] at hadd hmono
  rw [hadd, integral_const, probReal_univ, one_smul, integral_const_mul] at hmono
  calc sparseVectorFreeEntropy i₀ c Δ
      ≤ c⁻¹ * ∫ z : ℝ, log (1 + exp (a + √(c / Δ) * z)) ∂gaussianReal 0 1 :=
        sparseVectorFreeEntropy_le_integral_log_one_add_exp i₀ hc hΔ
    _ ≤ c⁻¹ * (log (1 + exp a) + √(c / Δ) * ∫ z : ℝ, |z| ∂gaussianReal 0 1) :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 hc.le)
    _ = c⁻¹ * log (1 + exp a) + (∫ z : ℝ, |z| ∂gaussianReal 0 1) / √(c * Δ) := by
        have hsqrt : c⁻¹ * √(c / Δ) = (√(c * Δ))⁻¹ := by
          rw [sqrt_div hc.le, sqrt_mul hc.le]
          have hsc : √c ≠ 0 := (sqrt_pos.2 hc).ne'
          have hsΔ : √Δ ≠ 0 := (sqrt_pos.2 hΔ).ne'
          field_simp
          exact sq_sqrt hc.le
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
    have h2 : Tendsto (fun n => (∫ z : ℝ, |z| ∂gaussianReal 0 1) / √(c n * Δ)) atTop (𝓝 0) := by
      have hsqrt_top : Tendsto (fun n => √(c n * Δ)) atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
          ((hc.atTop_mul_const hΔ).eventually_ge_atTop (max b 0 ^ 2))
        exact ⟨N, fun n hn => (le_max_left b 0).trans <| by
          rw [← sqrt_sq (le_max_right b 0)]; exact sqrt_le_sqrt (hN n hn)⟩
      exact tendsto_const_nhds.div_atTop hsqrt_top
    simpa using (hlo.add h1).add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi_lim ?_ ?_
  · filter_upwards [hc.eventually_gt_atTop 0] with n hcn
    exact max_sub_le_sparseVectorFreeEntropy (i₀ n) hcn hΔ
  · filter_upwards [hc.eventually_gt_atTop 0] with n hcn
    exact (sparseVectorFreeEntropy_le_log_one_add_exp_add (i₀ n) hcn hΔ).trans
      (add_le_add_left (hhi_aux n hcn) _)

omit [DecidableEq ι] in
/-- **Argmax recovery error bound** (Section 7.3 discussion): for i.i.d. standard Gaussian noise
`z`, the probability that some wrong coordinate `i ≠ i₀` has `z i ≥ √(c / Δ)` is at most
`(d - 1) * exp (-c / (2 Δ))`. For `d = 2^N`, `c = N`, this decays exponentially for `Δ < Δ_c`. -/
theorem measureReal_exists_ne_ge_le_sparseVector (i₀ : ι) {c Δ : ℝ}
    (hc : 0 ≤ c) (hΔ : 0 < Δ) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {z : ι → ℝ | ∃ i : ι, i ≠ i₀ ∧ √(c / Δ) ≤ z i} ≤
      ((Fintype.card ι - 1 : ℕ) : ℝ) * exp (-(c / (2 * Δ))) := by
  classical
  have hsub : {z : ι → ℝ | ∃ i : ι, i ≠ i₀ ∧ √(c / Δ) ≤ z i} =
      ⋃ i ∈ (Finset.univ.erase i₀), {z : ι → ℝ | √(c / Δ) ≤ z i} := by
    ext z; simp [and_comm]
  rw [hsub]
  calc (Measure.pi fun _ : ι => gaussianReal 0 1).real
        (⋃ i ∈ Finset.univ.erase i₀, {z : ι → ℝ | √(c / Δ) ≤ z i})
      ≤ ∑ i ∈ Finset.univ.erase i₀,
          (Measure.pi fun _ : ι => gaussianReal 0 1).real {z : ι → ℝ | √(c / Δ) ≤ z i} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ _i ∈ Finset.univ.erase i₀, (gaussianReal 0 1).real (Set.Ici √(c / Δ)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmp := measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i
        have := hmp.measure_preimage (measurableSet_Ici (a := √(c / Δ))).nullMeasurableSet
        exact congrArg ENNReal.toReal this
    _ ≤ ∑ _i ∈ Finset.univ.erase i₀, exp (-(c / (2 * Δ))) := by
        refine Finset.sum_le_sum fun _ _ => ?_
        have htail := measureReal_Ici_gaussianReal_le (1 : ℝ≥0) (sqrt_nonneg (c / Δ))
        rw [NNReal.coe_one, mul_one, sq_sqrt (div_nonneg hc hΔ.le)] at htail
        exact htail.trans_eq (by congr 1; ring)
    _ = ((Fintype.card ι - 1 : ℕ) : ℝ) * exp (-(c / (2 * Δ))) := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]

/-! ### Appendix 7.A: Exponential decay of the KL divergence for all `Δ > Δ_c` -/

/-- The upper Gaussian tail moment `∫_{t}^{∞} z dN(0, 1) = (2π)^{-1/2} exp (-t² / 2)`. -/
private theorem setIntegral_Ioi_id_gaussianReal (t : ℝ) :
    ∫ z in Set.Ioi t, z ∂gaussianReal 0 1 = (1 / √(2 * π)) * exp (-(t ^ 2 / 2)) := by
  have hderiv : ∀ z : ℝ, HasDerivAt (fun u : ℝ => -(gaussianPDFReal 0 1 u))
      (z * gaussianPDFReal 0 1 z) z := fun z => by
    have h := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z).fun_neg
    simpa [neg_neg, div_one] using h
  have htend : Tendsto (fun u : ℝ => -(gaussianPDFReal 0 1 u)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => -(u ^ 2) / 2) atTop atBot :=
      ((tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))).atBot_div_const
        two_pos
    have h2 : Tendsto (fun u : ℝ => (√(2 * π))⁻¹ * exp (-(u ^ 2) / 2)) atTop (𝓝 0) := by
      simpa using (tendsto_exp_atBot.comp h1).const_mul (√(2 * π))⁻¹
    simpa [gaussianPDFReal, NNReal.coe_one, mul_one] using h2.neg
  have hI : ∫ z in Set.Ioi t, z ∂gaussianReal 0 1 = ∫ z in Set.Ioi t, z * gaussianPDFReal 0 1 z := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, restrict_withDensity measurableSet_Ioi,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (.of_forall fun _ => gaussianPDF_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
    simp [toReal_gaussianPDF, mul_comm]
  have hint : IntegrableOn (fun z : ℝ => z * gaussianPDFReal 0 1 z) (Set.Ioi t) := by
    have h : Integrable (fun z : ℝ => z) (gaussianReal 0 1) := IsGaussian.integrable_id
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero] at h
    exact (h.congr (.of_forall fun z => by simp [mul_comm])).integrableOn
  rw [hI, integral_Ioi_of_hasDerivAt_of_tendsto' (fun z _ => hderiv z) hint htend]
  simp [gaussianPDFReal, NNReal.coe_one, mul_one, one_div, neg_div]

/-- **Exponential decay of the total KL divergence** (Krzakala--Zdeborová, Appendix 7.A, Lemma 10,
fixing the printed proof bug in (7.75)--(7.77) which assumed `√(N Δ) f (1 - ε) - √(N / Δ) > 0`):
for **every** `Δ > 0` with `f := log d / c - 1 / (2 Δ) > 0`, splitting at `t = √(c Δ) * f / 2`
and using `log (1 + e^u) ≤ e^u` below `t` and `log (1 + e^u) ≤ u + log 2` above `t` gives
`c * Φ_N(Δ) ≤ exp (-c * f / 2) + (√(c / Δ) / √(2 π) + log 2) * exp (-c * Δ * f² / 8)`. -/
theorem mul_sparseVectorFreeEntropy_le_exp_neg [Nonempty ι] (i₀ : ι) {c Δ : ℝ}
    (hc : 0 < c) (hΔ : 0 < Δ) (hf : 0 < log (Fintype.card ι) / c - 1 / (2 * Δ)) :
    c * sparseVectorFreeEntropy i₀ c Δ ≤
      exp (-(c * (log (Fintype.card ι) / c - 1 / (2 * Δ)) / 2)) +
        (√(c / Δ) * (1 / √(2 * π)) + log 2) *
          exp (-(c * Δ * (log (Fintype.card ι) / c - 1 / (2 * Δ)) ^ 2 / 8)) := by
  set f := log (Fintype.card ι) / c - 1 / (2 * Δ)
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
    have h := mul_le_mul_of_nonneg_left (sparseVectorFreeEntropy_le_integral_log_one_add_exp i₀ hc hΔ)
      hc.le
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, harg] at h
    exact h
  have hlog_int := integrable_log_one_add_exp_add_mul_gaussianReal (-(c * f)) (sqrt_nonneg (c / Δ))
  have hsplit : ∫ z : ℝ, log (1 + exp (-(c * f) + √(c / Δ) * z)) ∂γ₁ =
      (∫ z in Set.Iic t, log (1 + exp (-(c * f) + √(c / Δ) * z)) ∂γ₁) +
      (∫ z in Set.Ioi t, log (1 + exp (-(c * f) + √(c / Δ) * z)) ∂γ₁) := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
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
    have hmeas_le_one : γ₁.real (Set.Iic t) ≤ 1 := by
      have h := measureReal_mono (μ := γ₁) (Set.subset_univ (Set.Iic t))
      rwa [probReal_univ] at h
    calc ∫ z in Set.Iic t, log (1 + exp (-(c * f) + √(c / Δ) * z)) ∂γ₁
        ≤ ∫ _z in Set.Iic t, exp (-(c * f / 2)) ∂γ₁ :=
          setIntegral_mono_on hlog_int.integrableOn (integrable_const _).integrableOn
            measurableSet_Iic hpt
      _ = γ₁.real (Set.Iic t) * exp (-(c * f / 2)) := by simp
      _ ≤ 1 * exp (-(c * f / 2)) := mul_le_mul_of_nonneg_right hmeas_le_one (exp_pos _).le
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
    have hid_int : Integrable (fun z : ℝ => z) γ₁ := IsGaussian.integrable_id
    have hdom_int : IntegrableOn (fun z : ℝ => √(c / Δ) * z + log 2) (Set.Ioi t) γ₁ :=
      ((hid_int.const_mul _).add (integrable_const _)).integrableOn
    have hmono := setIntegral_mono_on hlog_int.integrableOn hdom_int measurableSet_Ioi hpt
    rw [integral_add (hid_int.const_mul _).integrableOn
        (integrable_const _).integrableOn, integral_const_mul, setIntegral_const, smul_eq_mul]
      at hmono
    have ht2 : t ^ 2 / 2 = c * Δ * f ^ 2 / 8 := by
      simp only [t]; rw [div_pow, mul_pow, sq_sqrt (mul_nonneg hc.le hΔ.le)]; ring
    have hprob : γ₁.real (Set.Ioi t) ≤ exp (-(c * Δ * f ^ 2 / 8)) := by
      have hle : γ₁.real (Set.Ioi t) ≤ γ₁.real (Set.Ici t) :=
        measureReal_mono Set.Ioi_subset_Ici_self
      have htail := measureReal_Ici_gaussianReal_le (1 : ℝ≥0) ht_pos.le
      rw [NNReal.coe_one, mul_one] at htail
      exact hle.trans (htail.trans_eq (by congr 1; linarith [ht2]))
    rw [setIntegral_Ioi_id_gaussianReal t, ht2] at hmono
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
    rw [mul_add, exp_add, show -(n : ℝ) * log (Fintype.card ι) = log ((Fintype.card ι : ℝ)⁻¹ ^ n)
      by rw [log_pow, log_inv]; ring, exp_log (pow_pos (inv_pos.2 hd) n)]
  have hexpand (z : ι → ℝ) :
      sparseVectorPartition i₀ c Δ z ^ n =
        exp (-(n : ℝ) * (log (Fintype.card ι) + c / (2 * Δ))) *
          ∑ f : Fin n → ι,
            exp ((c / Δ) * ((Finset.univ.filter fun a : Fin n => f a = i₀).card : ℝ)) *
              ∏ j : ι, exp (√(c / Δ) * ((Finset.univ.filter fun a : Fin n => f a = j).card : ℝ) *
                z j) := by
    rw [sparseVectorPartition_def, mul_pow, ← hpre]
    have hpow : (∑ i : ι, exp (-(c / (2 * Δ)) + (if i = i₀ then c / Δ else 0) +
          √(c / Δ) * z i)) ^ n =
        ∑ f : Fin n → ι, ∏ a : Fin n,
          exp (-(c / (2 * Δ)) + (if f a = i₀ then c / Δ else 0) + √(c / Δ) * z (f a)) := by
      have h := Finset.prod_univ_sum (t := fun _ : Fin n => (Finset.univ : Finset ι))
        (f := fun (_ : Fin n) (i : ι) =>
          exp (-(c / (2 * Δ)) + (if i = i₀ then c / Δ else 0) + √(c / Δ) * z i))
      simpa [Finset.prod_const, Fintype.card_fin, Fintype.piFinset_univ] using h
    rw [hpow, mul_assoc]
    refine congrArg ((Fintype.card ι : ℝ)⁻¹ ^ n * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← exp_sum, ← exp_sum, ← exp_add, ← exp_add]
    congr 1
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite]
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
    rw [integral_fintype_prod_eq_prod (f := fun j x =>
      exp (√(c / Δ) * ((Finset.univ.filter fun a : Fin n => f a = j).card : ℝ) * x))]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h := TauCeti.Probability.integral_exp_mul_gaussianReal 0 1
      (√(c / Δ) * ((Finset.univ.filter fun a : Fin n => f a = j).card : ℝ))
    simpa [mul_pow, sq_sqrt (div_nonneg hc hΔ.le)] using h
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
