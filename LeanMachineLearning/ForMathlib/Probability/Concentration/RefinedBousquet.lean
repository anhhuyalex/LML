/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Moments.Basic
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Update
import LeanMachineLearning.ForMathlib.Analysis.Calculus.MonotoneLHopital
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
import LeanMachineLearning.ForMathlib.Probability.Concentration.SelfBoundingLogLaplace
import LeanMachineLearning.ForMathlib.Probability.Moments.SupremumOfBoundedSums
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Entropy.Exp
import TauCeti.Probability.Concentration.EntropyMethod.Bousquet
import TauCeti.Probability.Concentration.EntropyMethod.ModifiedLogSobolev
import TauCeti.Probability.Moments.Basic

/-!
# Bousquet's inequality with a smaller variance, for variables with different laws

Let `Z = ⨆ t, ∑ i, f t i (x i)` for `n` independent `x i`, with `f t i ≤ 1` and `𝔼 f t i ≥ 0`. Let
`Z i` be the supremum without the term `i`. In the modified logarithmic Sobolev inequality for
`exp (s Z)` one can compare `Z` with `Z i + e` for a constant `e`. Rio's choice is `e = 𝔼 Z / n`,
the average decrease. The exponential moments of `Z i` are then bounded below by that of `Z`,
through the self-bounding property of the log-Laplace transform
(`ProbabilityTheory.sum_cgf_iSup_sum_sub_le_cgf`). This gives an inequality which is stronger than
Bousquet's. The proof does not use that the `x i` have the same law.

## Main results

* `Real.one_sub_exp_add_mul_exp_mul_le`: the calculus inequality.
* `ProbabilityTheory.cgf_iSup_sum_sub_integral_le`: the refined inequality.
* `ProbabilityTheory.mgf_iSup_sum_sub_integral_le`: Bousquet's inequality.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 12.5 and Exercises 12.8 and 12.9.
-/

public section

open MeasureTheory Set Filter Real TauCeti
open scoped ENNReal

/-- **The quotient of `1 - exp x + x exp x` and `y (exp x - x - 1) + x ^ 2 / 2` is largest at
`x = y`** among all `x ≤ y` (Boucheron, Lugosi and Massart, Exercise 12.8), where `y > 0`. The
inequality is written without division. -/
theorem Real.one_sub_exp_add_mul_exp_mul_le {x y : ℝ} (hy : 0 < y) (hxy : x ≤ y) :
    (1 - exp x + x * exp x) * (y * (exp y - y - 1) + y ^ 2 / 2) ≤
      (1 - exp y + y * exp y) * (y * (exp x - x - 1) + x ^ 2 / 2) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hpos {z : ℝ} (hz : z ≠ 0) : 0 < y * (exp z - z - 1) + z ^ 2 / 2 :=
    add_pos (mul_pos hy (by linarith [add_one_lt_exp hz])) (by positivity)
  have hd (z : ℝ) : HasDerivAt (fun z ↦ 1 - exp z + z * exp z) (z * exp z) z :=
    (((hasDerivAt_exp z).const_sub 1).fun_add ((hasDerivAt_id' z).fun_mul
      (hasDerivAt_exp z))).congr_deriv (by ring)
  have hd' (z : ℝ) : HasDerivAt (fun z ↦ y * (exp z - z - 1) + z ^ 2 / 2)
      (y * (exp z - 1) + z) z :=
    (((((hasDerivAt_exp z).fun_sub (hasDerivAt_id' z)).sub_const 1).const_mul y).fun_add
      ((hasDerivAt_pow 2 z).div_const 2)).congr_deriv (by norm_num)
  have hd2 (z : ℝ) : HasDerivAt (fun z ↦ z * exp z) (exp z + z * exp z) z :=
    ((hasDerivAt_id' z).fun_mul (hasDerivAt_exp z)).congr_deriv (by ring)
  have hd2' (z : ℝ) : HasDerivAt (fun z ↦ y * (exp z - 1) + z) (y * exp z + 1) z :=
    (((hasDerivAt_exp z).sub_const 1).const_mul y).fun_add (hasDerivAt_id' z)
  have h := (continuousOn_and_monotoneOn_update_div ordConnected_univ (mem_univ (0 : ℝ))
    (fun z _ ↦ (hd z).hasDerivWithinAt) (fun z _ ↦ (hd' z).hasDerivWithinAt)
    (fun z _ ↦ (hd2 z).hasDerivWithinAt) (fun z _ ↦ (hd2' z).hasDerivWithinAt)
    (by simp) (by simp) (by simp) (by simp) (by positivity) (fun z _ hz ↦ ?_) fun z _ ↦ ?_).2
      (mem_univ x) (mem_univ y) hxy
  · simpa only [Function.update_of_ne hx, Function.update_of_ne hy.ne',
      div_le_div_iff₀ (hpos hx) (hpos hy.ne')] using h
  · have h1 : 0 ≤ z * (exp z - 1) := by
      rcases le_total 0 z with h0 | h0
      · exact mul_nonneg h0 (sub_nonneg.2 (one_le_exp h0))
      · exact mul_nonneg_of_nonpos_of_nonpos h0 (sub_nonpos.2 (exp_le_one_iff.2 h0))
    have := mul_nonneg hy.le h1
    have : 0 < z ^ 2 := by positivity
    linarith
  · have h1 := mul_nonneg hy.le (by linarith [add_one_le_exp z] : 0 ≤ exp z - z - 1)
    have := mul_nonneg (exp_pos z).le (add_nonneg h1 (sq_nonneg z))
    linarith

namespace ProbabilityTheory

section OneVariable

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Ω → ℝ}
  {σ : ℝ}

/-- Let `D ≤ 1`, and suppose that up to an arbitrarily small `δ` the variable `D` is at least a
variable `X` with a nonnegative mean and a second moment of at most `σ`. Then the mean of
`D ^ 2 / 2 - D` is at most `σ / 2`. -/
private theorem memLp_and_integral_sq_div_two_sub_le (hD : AEMeasurable D μ)
    (hle : ∀ᵐ ω ∂μ, D ω ≤ 1)
    (h : ∀ δ > 0, ∃ X : Ω → ℝ, MemLp X 2 μ ∧ 0 ≤ ∫ ω, X ω ∂μ ∧ ∫ ω, X ω ^ 2 ∂μ ≤ σ ∧
      ∀ᵐ ω ∂μ, X ω - δ ≤ D ω) :
    MemLp D 2 μ ∧ ∫ ω, (D ω ^ 2 / 2 - D ω) ∂μ ≤ σ / 2 := by
  have hDL : MemLp D 2 μ := by
    obtain ⟨X, hX, -, -, hXD⟩ := h 1 one_pos
    refine (hX.norm.add (memLp_const 1)).mono' hD.aestronglyMeasurable ?_
    filter_upwards [hle, hXD] with ω h1 h2
    have := abs_nonneg (X ω)
    exact abs_le.2 ⟨by simp; linarith [neg_abs_le (X ω)], by simp; linarith⟩
  have hDI : Integrable (fun ω ↦ D ω ^ 2 / 2 - D ω) μ :=
    (hDL.integrable_sq.div_const 2).sub (hDL.integrable one_le_two)
  refine ⟨hDL, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨X, hX, hX0, hXσ, hXD⟩ := h (min 1 (ε / 2)) (by positivity)
  set δ := min 1 (ε / 2)
  have hδ : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε / 2 := min_le_right _ _
  have hXI := hX.integrable one_le_two
  -- The function `u ^ 2 / 2 - u` is decreasing for `u ≤ 1`.
  have hle' : ∀ᵐ ω ∂μ, D ω ^ 2 / 2 - D ω ≤
      X ω ^ 2 / 2 - (1 + δ) * X ω + (δ + δ ^ 2 / 2) := by
    filter_upwards [hle, hXD] with ω h1 h2
    have := mul_nonneg (sub_nonneg.2 h2) (by linarith : 0 ≤ 2 - D ω - (X ω - δ))
    linarith
  have hI : Integrable (fun ω ↦ X ω ^ 2 / 2 - (1 + δ) * X ω) μ :=
    (hX.integrable_sq.div_const 2).sub (hXI.const_mul _)
  refine (integral_mono_ae hDI (hI.add (integrable_const _)) hle').trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hI (integrable_const _), integral_sub (hX.integrable_sq.div_const 2)
    (hXI.const_mul _), integral_div, integral_const_mul, integral_const, probReal_univ, one_smul]
  have h1 := mul_nonneg (by linarith : 0 ≤ 1 + δ) hX0
  have h2 : δ ^ 2 ≤ δ := by rw [sq]; exact mul_le_of_le_one_left hδ hδ1
  linarith

/-- The pointwise bound for one term of the modified logarithmic Sobolev inequality, where `A + d`
is the supremum, `A` is the supremum without one of the terms, and `e` is the constant added to `A`.
-/
private theorem exp_mul_sub_one_le {s e : ℝ} (hs : 0 < s) (he : e < 1) {θ : ℝ}
    (hθ : θ * (s * (1 - e) * (exp (s * (1 - e)) - s * (1 - e) - 1) + (s * (1 - e)) ^ 2 / 2) =
      1 - exp (s * (1 - e)) + s * (1 - e) * exp (s * (1 - e))) (A : ℝ) {d : ℝ} (hd : d ≤ 1) :
    exp (s * (A + d)) * (exp (-(s * (d - e))) + s * (d - e) - 1) ≤
      θ * (s * (1 - e) * exp (s * (A + d)) +
        (s ^ 2 * (d ^ 2 / 2 - d + (e - e ^ 2 / 2)) - s * (1 - e)) * exp (s * (A + e))) := by
  have hy : 0 < s * (1 - e) := mul_pos hs (sub_pos.2 he)
  have hq : 0 < s * (1 - e) * (exp (s * (1 - e)) - s * (1 - e) - 1) + (s * (1 - e)) ^ 2 / 2 :=
    add_pos (mul_pos hy (by linarith [add_one_lt_exp hy.ne'])) (by positivity)
  have h := one_sub_exp_add_mul_exp_mul_le hy
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hd e) hs.le)
  rw [← hθ, mul_right_comm θ] at h
  have h1 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right h hq) (exp_pos (s * (A + e))).le
  have h2 : exp (s * (A + d)) = exp (s * (A + e)) * exp (s * (d - e)) := by
    rw [← exp_add]
    ring_nf
  have h3 : exp (s * (d - e)) * exp (-(s * (d - e))) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  rw [h2]
  generalize exp (s * (A + e)) = E at *
  generalize exp (s * (d - e)) = B at *
  generalize exp (-(s * (d - e))) = B' at *
  linear_combination h1 + E * h3

/-- The bound for one term of the modified logarithmic Sobolev inequality after integration over the
coordinate that is left out. -/
private theorem lintegral_exp_mul_sub_one_le {s e : ℝ} (hs : 0 < s) (he : e < 1) {θ : ℝ}
    (hθ0 : 0 ≤ θ)
    (hθ : θ * (s * (1 - e) * (exp (s * (1 - e)) - s * (1 - e) - 1) + (s * (1 - e)) ^ 2 / 2) =
      1 - exp (s * (1 - e)) + s * (1 - e) * exp (s * (1 - e))) (A : ℝ)
    (hD : AEMeasurable D μ) (hle : ∀ᵐ ω ∂μ, D ω ≤ 1)
    (h : ∀ δ > 0, ∃ X : Ω → ℝ, MemLp X 2 μ ∧ 0 ≤ ∫ ω, X ω ∂μ ∧ ∫ ω, X ω ^ 2 ∂μ ≤ σ ∧
      ∀ᵐ ω ∂μ, X ω - δ ≤ D ω) :
    0 ≤ θ * (s * (1 - e) * ∫ ω, exp (s * (A + D ω)) ∂μ +
        (s ^ 2 * (σ / 2 + (e - e ^ 2 / 2)) - s * (1 - e)) * exp (s * (A + e))) ∧
    ∫⁻ ω, ENNReal.ofReal (exp (s * (A + D ω)) *
        (exp (-(s * (D ω - e))) + s * (D ω - e) - 1)) ∂μ ≤
      ENNReal.ofReal (θ * (s * (1 - e) * ∫ ω, exp (s * (A + D ω)) ∂μ +
        (s ^ 2 * (σ / 2 + (e - e ^ 2 / 2)) - s * (1 - e)) * exp (s * (A + e)))) := by
  obtain ⟨hDL, hDσ⟩ := memLp_and_integral_sq_div_two_sub_le hD hle h
  have hDI : Integrable (fun ω ↦ D ω ^ 2 / 2 - D ω) μ :=
    (hDL.integrable_sq.div_const 2).sub (hDL.integrable one_le_two)
  have hE : Integrable (fun ω ↦ exp (s * (A + D ω))) μ :=
    integrable_exp_mul_of_le s (A + 1) hs.le (hD.const_add A)
      (hle.mono fun ω hω ↦ add_le_add_right hω A)
  have hDc : Integrable (fun ω ↦ D ω ^ 2 / 2 - D ω + (e - e ^ 2 / 2)) μ :=
    hDI.add (integrable_const _)
  have hC : Integrable (fun ω ↦ (s ^ 2 * (D ω ^ 2 / 2 - D ω + (e - e ^ 2 / 2)) - s * (1 - e)) *
      exp (s * (A + e))) μ :=
    ((hDc.const_mul _).sub (integrable_const _)).mul_const _
  have hpt := hle.mono fun ω hω ↦ exp_mul_sub_one_le hs he hθ A hω
  have hnn (ω : Ω) : 0 ≤ exp (s * (A + D ω)) *
      (exp (-(s * (D ω - e))) + s * (D ω - e) - 1) :=
    mul_nonneg (exp_pos _).le (by linarith [add_one_le_exp (-(s * (D ω - e)))])
  have hR : Integrable (fun ω ↦ θ * (s * (1 - e) * exp (s * (A + D ω)) +
      (s ^ 2 * (D ω ^ 2 / 2 - D ω + (e - e ^ 2 / 2)) - s * (1 - e)) * exp (s * (A + e)))) μ :=
    ((hE.const_mul _).add hC).const_mul θ
  have hle2 : ∫ ω, θ * (s * (1 - e) * exp (s * (A + D ω)) +
      (s ^ 2 * (D ω ^ 2 / 2 - D ω + (e - e ^ 2 / 2)) - s * (1 - e)) * exp (s * (A + e))) ∂μ ≤
      θ * (s * (1 - e) * ∫ ω, exp (s * (A + D ω)) ∂μ +
        (s ^ 2 * (σ / 2 + (e - e ^ 2 / 2)) - s * (1 - e)) * exp (s * (A + e))) := by
    rw [integral_const_mul, integral_add (hE.const_mul _) hC, integral_const_mul,
      integral_mul_const, integral_sub (hDc.const_mul _) (integrable_const _), integral_const_mul]
    have h1 : ∫ ω, (D ω ^ 2 / 2 - D ω + (e - e ^ 2 / 2)) ∂μ ≤ σ / 2 + (e - e ^ 2 / 2) := by
      rw [integral_add hDI (integrable_const _)]
      simpa using hDσ
    simp only [integral_const, probReal_univ, one_smul]
    gcongr
  have h0 := hpt.mono fun ω hω ↦ (hnn ω).trans hω
  refine ⟨(integral_nonneg_of_ae h0).trans hle2, ?_⟩
  exact (lintegral_mono_ae (hpt.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal hω)).trans
    ((ofReal_integral_eq_lintegral_ofReal hR h0).symm.trans_le (ENNReal.ofReal_le_ofReal hle2))

/-- **From an entropy bound to a log-Laplace transform.** Let `X` be centered, and let the entropy
of `exp (s X)`, times `exp s - 1 - s / 2`, be at most
`(1 - exp s + s exp s) (M log M + s (c / 2) M)` for `0 < s < t`, where `M = 𝔼 exp (s X)`. Then
`log 𝔼 exp (t X) ≤ c (exp t - t - 1)`. -/
private theorem cgf_le_of_mul_entropy_le {X : Ω → ℝ} {c t : ℝ} (ht : 0 ≤ t) (hX : ∫ ω, X ω ∂μ = 0)
    (hint : Integrable (fun ω ↦ exp (t * X ω)) μ)
    (hent : ∀ s ∈ Ioo 0 t, (exp s - 1 - s / 2) * μ.entropy (fun ω ↦ exp (s * X ω)) ≤
      (1 - exp s + s * exp s) * (mgf X μ s * log (mgf X μ s) + s * (c / 2) * mgf X μ s)) :
    cgf X μ t ≤ c * (exp t - t - 1) := by
  refine (cgf_le_of_bousquet_entropy_le (c := c) ht hint fun s hs ↦ ?_).trans_eq (by rw [hX]; ring)
  have h := hent s hs
  have hs0 : 0 < s * exp s := mul_pos hs.1 (exp_pos s)
  have h1 : exp s * exp (-s) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  refine le_of_mul_le_mul_left ?_ hs0
  have h2 : s * exp s * (1 - exp (-s) / 2) = s * (exp s - 1 / 2) := by
    linear_combination (-s / 2) * h1
  have h3 : s * exp s * (exp (-s) + s - 1) = s * (1 - exp s + s * exp s) := by
    linear_combination s * h1
  rw [← mul_assoc, ← mul_assoc, h2, h3]
  rw [entropy_exp_mul_eq] at h ⊢
  linarith

end OneVariable

section Product

variable {ι T : Type*} [Fintype ι] [DecidableEq ι] [Countable T] [Nonempty T] {β : ι → Type*}
  [∀ i, MeasurableSpace (β i)] {P : ∀ i, Measure (β i)} [∀ i, IsProbabilityMeasure (P i)]
  {f : T → ∀ i, β i → ℝ} {σ s e : ℝ}

omit [Countable T] [∀ i, MeasurableSpace (β i)] in
/-- If the coordinate `i` of `x` is replaced by `y`, then the supremum of the sums exceeds the
supremum without the term `i` by at most `1`, and up to `δ` by at least `f t i y` for a parameter
`t` that does not depend on `y`. -/
private theorem iSup_sum_update_sub_le_and_exists (i : ι) {x : ∀ i, β i}
    (hx : ∀ i t, f t i (x i) ≤ 1) :
    (∀ y, (∀ t, f t i y ≤ 1) → (⨆ t, ∑ j, f t j (Function.update x i y j)) -
        ⨆ t, ∑ j ∈ Finset.univ.erase i, f t j (x j) ≤ 1) ∧
      ∀ δ > 0, ∃ t, ∀ y, (∀ t, f t i y ≤ 1) → f t i y - δ ≤
        (⨆ t, ∑ j, f t j (Function.update x i y j)) -
          ⨆ t, ∑ j ∈ Finset.univ.erase i, f t j (x j) := by
  have hsplit (t : T) (y : β i) : ∑ j, f t j (Function.update x i y j) =
      f t i y + ∑ j ∈ Finset.univ.erase i, f t j (x j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self,
      Finset.univ.sum_erase_apply_update (f t) x y]
  have hbY : BddAbove (range fun t ↦ ∑ j ∈ Finset.univ.erase i, f t j (x j)) :=
    ⟨_, forall_mem_range.2 fun t ↦ Finset.sum_le_sum fun j _ ↦ hx j t⟩
  have hle (y : β i) (hy : ∀ t, f t i y ≤ 1) (t : T) :
      ∑ j, f t j (Function.update x i y j) ≤
        1 + ⨆ t, ∑ j ∈ Finset.univ.erase i, f t j (x j) := by
    rw [hsplit]
    exact add_le_add (hy t) (le_ciSup hbY t)
  refine ⟨fun y hy ↦ sub_le_iff_le_add.2 (ciSup_le (hle y hy)), fun δ hδ ↦ ?_⟩
  obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup
    (sub_lt_self (⨆ t, ∑ j ∈ Finset.univ.erase i, f t j (x j)) hδ)
  refine ⟨t, fun y hy ↦ ?_⟩
  have h1 := le_ciSup ⟨_, forall_mem_range.2 (hle y hy)⟩ t
  rw [hsplit] at h1
  linarith

/-- The bound for one term of the modified logarithmic Sobolev inequality for the supremum `Z` of
the sums and the supremum `Y` of the sums without the term `i`. -/
private theorem lintegral_exp_iSup_mul_sub_one_le (hfm : ∀ t i, Measurable (f t i))
    (hle : ∀ i, ∀ᵐ x ∂P i, ∀ t, f t i x ≤ 1) (hmean : ∀ t i, 0 ≤ ∫ x, f t i x ∂P i)
    (hL : ∀ t i, MemLp (f t i) 2 (P i)) (hσ : ∀ t i, ∫ x, f t i x ^ 2 ∂P i ≤ σ) (i : ι)
    (hs : 0 < s) (he : e < 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ * (s * (1 - e) * (exp (s * (1 - e)) - s * (1 - e) - 1) + (s * (1 - e)) ^ 2 / 2) =
      1 - exp (s * (1 - e)) + s * (1 - e) * exp (s * (1 - e))) {Z Y : (∀ i, β i) → ℝ}
    (hZ : Z = fun x ↦ ⨆ t, ∑ j, f t j (x j))
    (hY : Y = fun x ↦ ⨆ t, ∑ j ∈ Finset.univ.erase i, f t j (x j)) :
    0 ≤ θ * (s * (1 - e) * mgf Z (Measure.pi P) s +
        (s ^ 2 * (σ / 2 + (e - e ^ 2 / 2)) - s * (1 - e)) *
          (exp (s * e) * mgf Y (Measure.pi P) s)) ∧
    ∫⁻ x, ENNReal.ofReal (exp (s * Z x) *
        (exp (-(s * (Z x - (Y x + e)))) + s * (Z x - (Y x + e)) - 1)) ∂Measure.pi P ≤
      ENNReal.ofReal (θ * (s * (1 - e) * mgf Z (Measure.pi P) s +
        (s ^ 2 * (σ / 2 + (e - e ^ 2 / 2)) - s * (1 - e)) *
          (exp (s * e) * mgf Y (Measure.pi P) s))) := by
  have hm (u : Finset ι) : Measurable fun x : ∀ i, β i ↦ ⨆ t, ∑ j ∈ u, f t j (x j) :=
    .iSup fun t ↦ by have := hfm t; fun_prop
  have hZm : Measurable Z := hZ ▸ hm _
  have hYm : Measurable Y := hY ▸ hm _
  have hae := Measure.ae_pi_of_ae hle
  have hexp (u : Finset ι) := integrable_exp_mul_iSup_sum (P := P) hfm hle u hs.le
  have hZe : Integrable (fun x ↦ exp (s * Z x)) (Measure.pi P) := hZ ▸ hexp _
  have hYe : Integrable (fun x ↦ exp (s * Y x)) (Measure.pi P) := hY ▸ hexp _
  have hup := measurePreserving_update_prod_pi P i
  have hYu (x : ∀ i, β i) (y : β i) : Y (Function.update x i y) = Y x :=
    hY ▸ iSup_sum_erase_update f i x y
  have hsec : ∀ᵐ x ∂Measure.pi P, _ := hae.mono fun x hx ↦
    have h := iSup_sum_update_sub_le_and_exists i hx
    lintegral_exp_mul_sub_one_le (μ := P i) (σ := σ)
      (D := fun y ↦ Z (Function.update x i y) - Y x) hs he hθ0 hθ (Y x)
      ((hZm.comp (measurable_update x)).sub_const _).aemeasurable
      (by rw [hZ, hY]; exact (hle i).mono h.1) fun δ hδ ↦
        (h.2 δ hδ).elim fun t ht ↦ ⟨f t i, hL t i, hmean t i, hσ t i, by
          rw [hZ, hY]; exact (hle i).mono ht⟩
  simp only [add_sub_cancel] at hsec
  have hZu : Integrable (fun q : (∀ i, β i) × β i ↦ exp (s * Z (Function.update q.1 i q.2)))
      ((Measure.pi P).prod (P i)) := hup.integrable_comp_of_integrable hZe
  have hYe' : (fun x ↦ exp (s * (Y x + e))) = fun x ↦ exp (s * e) * exp (s * Y x) := by
    ext x
    rw [← exp_add]
    ring_nf
  have hYI : Integrable (fun x ↦ exp (s * (Y x + e))) (Measure.pi P) := hYe' ▸ hYe.const_mul _
  have hZI := hZu.integral_prod_left.const_mul (s * (1 - e))
  have hG := (hZI.add (hYI.const_mul
    (s ^ 2 * (σ / 2 + (e - e ^ 2 / 2)) - s * (1 - e)))).const_mul θ
  have hGi : ∫ x, θ * (s * (1 - e) * ∫ y, exp (s * Z (Function.update x i y)) ∂P i +
      (s ^ 2 * (σ / 2 + (e - e ^ 2 / 2)) - s * (1 - e)) * exp (s * (Y x + e))) ∂Measure.pi P =
      θ * (s * (1 - e) * mgf Z (Measure.pi P) s +
        (s ^ 2 * (σ / 2 + (e - e ^ 2 / 2)) - s * (1 - e)) *
          (exp (s * e) * mgf Y (Measure.pi P) s)) := by
    rw [integral_const_mul, integral_add hZI (hYI.const_mul _)]
    simp only [integral_const_mul, hYe', mgf, integral_pi_eq_integral_update P i hZe]
  rw [← hGi]
  refine ⟨integral_nonneg_of_ae (hsec.mono fun x hx ↦ hx.1), ?_⟩
  refine le_trans ?_ (ofReal_integral_eq_lintegral_ofReal hG
    (hsec.mono fun x hx ↦ hx.1)).symm.le
  have hF : Measurable fun x ↦ ENNReal.ofReal (exp (s * Z x) *
      (exp (-(s * (Z x - (Y x + e)))) + s * (Z x - (Y x + e)) - 1)) := by fun_prop
  have hF' := hF.comp hup.measurable
  simp only [Function.comp_def] at hF'
  rw [← hup.lintegral_comp hF, lintegral_prod _ hF'.aemeasurable]
  refine lintegral_mono_ae (hsec.mono fun x hx ↦ le_trans (le_of_eq ?_) hx.2)
  simp only [hYu, sub_sub]

/-- A lower bound for the exponential moments of the suprema without one of the terms, from the
self-bounding property of the log-Laplace transform. -/
private theorem mgf_mul_sub_cgf_le_sum_mgf (hfm : ∀ t i, Measurable (f t i))
    (hle : ∀ i, ∀ᵐ x ∂P i, ∀ t, f t i x ≤ 1) (hs : 0 ≤ s) :
    mgf (fun x ↦ ⨆ t, ∑ j, f t j (x j)) (Measure.pi P) s * (Fintype.card ι * (1 + s * e) -
        cgf (fun x ↦ ⨆ t, ∑ j, f t j (x j)) (Measure.pi P) s) ≤
      ∑ i, exp (s * e) *
        mgf (fun x ↦ ⨆ t, ∑ j ∈ Finset.univ.erase i, f t j (x j)) (Measure.pi P) s := by
  have hself := sum_cgf_iSup_sum_sub_le_cgf (P := P) hfm hle hs
  have hexp (u : Finset ι) := integrable_exp_mul_iSup_sum (P := P) hfm hle u hs
  set L := cgf (fun x ↦ ⨆ t, ∑ j, f t j (x j)) (Measure.pi P) s with hL
  have h (i : ι) : exp L * (1 + s * e - (L -
      cgf (fun x ↦ ⨆ t, ∑ j ∈ Finset.univ.erase i, f t j (x j)) (Measure.pi P) s)) ≤
      exp (s * e) *
        mgf (fun x ↦ ⨆ t, ∑ j ∈ Finset.univ.erase i, f t j (x j)) (Measure.pi P) s := by
    rw [← exp_cgf (hexp _), ← exp_add]
    have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (s * e - (L -
      cgf (fun x ↦ ⨆ t, ∑ j ∈ Finset.univ.erase i, f t j (x j)) (Measure.pi P) s)))
      (exp_pos L).le
    rw [← exp_add] at h1
    refine le_trans (le_of_eq (by ring)) (h1.trans_eq (congrArg exp ?_))
    ring
  refine le_trans ?_ (Finset.sum_le_sum fun i _ ↦ h i)
  rw [← exp_cgf (hexp _), ← hL, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos L).le
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

omit [DecidableEq ι] in
/-- The algebra that combines the bounds of the single terms. -/
private theorem mul_le_of_le_sum {E w q y κ M L : ℝ} {a : ι → ℝ} (hq : 0 < q) (hy : 0 < y)
    (hw : 0 ≤ w)
    (hM : 0 ≤ M) (hκ : s ^ 2 * κ ≤ y) (hκ0 : 0 ≤ κ) (hL : s * (Fintype.card ι * e) ≤ L)
    (ha : M * (Fintype.card ι * (1 + s * e) - L) ≤ ∑ i, a i)
    (hE : E ≤ ∑ i, w / (y * q) * (y * M + (s ^ 2 * κ - y) * a i)) :
    q * E ≤ w * (s ^ 2 / y * (Fintype.card ι * κ) + (L - s * (Fintype.card ι * e))) * M := by
  have h1 := mul_le_mul_of_nonneg_left hE hq.le
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at h1
  have h2 := mul_le_mul_of_nonpos_left ha (sub_nonpos.2 hκ)
  have h3 : 0 ≤ M * (s ^ 2 * κ) * (L - s * (Fintype.card ι * e)) :=
    mul_nonneg (by positivity) (sub_nonneg.2 hL)
  have h4 : y * (Fintype.card ι * M) + (s ^ 2 * κ - y) * ∑ i, a i ≤
      (s ^ 2 * (Fintype.card ι * κ) + y * (L - s * (Fintype.card ι * e))) * M := by linarith
  refine h1.trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
  field_simp

omit [DecidableEq ι] in
/-- The entropy bound for the supremum `Z` of the sums, for small `s`. -/
private theorem mul_entropy_exp_iSup_sum_le (hfm : ∀ t i, Measurable (f t i))
    (hle : ∀ i, ∀ᵐ x ∂P i, ∀ t, f t i x ≤ 1) (hmean : ∀ t i, 0 ≤ ∫ x, f t i x ∂P i)
    (hL : ∀ t i, MemLp (f t i) 2 (P i)) (hσ : ∀ t i, ∫ x, f t i x ^ 2 ∂P i ≤ σ)
    {Z : (∀ i, β i) → ℝ} (hZ : Z = fun x ↦ ⨆ t, ∑ j, f t j (x j))
    (hZI : Integrable Z (Measure.pi P)) (he0 : 0 ≤ e) (he : e < 1) (hσ0 : 0 ≤ σ)
    (hm : ∫ x, Z x ∂Measure.pi P = Fintype.card ι * e) (hs : 0 < s)
    (hs1 : s * (σ / 2 + (e - e ^ 2 / 2)) ≤ 1 - e) :
    (exp (s * (1 - e)) - 1 - s * (1 - e) / 2) *
        (Measure.pi P).entropy (fun x ↦ exp (s * Z x)) ≤
      (1 - exp (s * (1 - e)) + s * (1 - e) * exp (s * (1 - e))) *
        (s ^ 2 / (s * (1 - e)) * (Fintype.card ι * (σ / 2 + (e - e ^ 2 / 2))) +
          (cgf Z (Measure.pi P) s - s * (Fintype.card ι * e))) * mgf Z (Measure.pi P) s := by
  classical
  have hy0 : 0 < s * (1 - e) := mul_pos hs (sub_pos.2 he)
  have hφ := add_one_lt_exp hy0.ne'
  have hw : 0 ≤ 1 - exp (s * (1 - e)) + s * (1 - e) * exp (s * (1 - e)) := by
    have := mul_le_mul_of_nonneg_left (add_one_le_exp (-(s * (1 - e)))) (exp_pos (s * (1 - e))).le
    rw [← exp_add, add_neg_cancel, exp_zero] at this
    linarith
  have hq : 0 < exp (s * (1 - e)) - 1 - s * (1 - e) / 2 := by linarith
  have hm' (u : Finset ι) : Measurable fun x : ∀ i, β i ↦ ⨆ t, ∑ j ∈ u, f t j (x j) :=
    .iSup fun t ↦ by have := hfm t; fun_prop
  have hZe {r : ℝ} (hr : 0 ≤ r) : Integrable (fun x ↦ exp (r * Z x)) (Measure.pi P) :=
    hZ ▸ integrable_exp_mul_iSup_sum hfm hle _ hr
  have hfe : Integrable (fun x ↦ Z x * exp (s * Z x)) (Measure.pi P) :=
    hZ ▸ integrable_iSup_sum_mul_exp hfm hle hs
  have hsec (i : ι) := lintegral_exp_iSup_mul_sub_one_le hfm hle hmean hL hσ i hs he
    (div_nonneg hw (mul_pos hy0 hq).le) ((congrArg _ (by ring)).trans
      (div_mul_cancel₀ _ (mul_pos hy0 hq).ne')) hZ rfl
  have hent := (entropy_exp_le_sum_lintegral (P := P) (hZ ▸ hm' _ : Measurable Z)
    (g := fun i x ↦ (⨆ t, ∑ j ∈ Finset.univ.erase i, f t j (x j)) + e)
    (fun i ↦ (hm' _).add_const e) (fun i x y ↦
      congrArg (· + e) (iSup_sum_erase_update f i x y)) hfe).trans
    ((Finset.sum_le_sum fun i _ ↦ (hsec i).2).trans_eq
      (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hsec i).1).symm)
  refine mul_le_of_le_sum hq hy0 hw mgf_nonneg ?_ ?_ ?_
    (hZ ▸ mgf_mul_sub_cgf_le_sum_mgf hfm hle hs.le)
    ((ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ ↦ (hsec i).1)).1 hent)
  · rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hs1 hs.le
  · have := mul_nonneg he0 (by linarith : 0 ≤ 1 - e)
    linarith [mul_nonneg he0 he0]
  · rw [← hm, cgf, le_log_iff_exp_le (mgf_pos (hZe hs.le))]
    exact exp_mul_integral_le_mgf hZI (hZe hs.le)

omit [DecidableEq ι] in
/-- The refined inequality for the rescaled centered supremum, for small `s`. -/
private theorem cgf_div_le_of_mul_le (hfm : ∀ t i, Measurable (f t i))
    (hle : ∀ i, ∀ᵐ x ∂P i, ∀ t, f t i x ≤ 1) (hmean : ∀ t i, 0 ≤ ∫ x, f t i x ∂P i)
    (hL : ∀ t i, MemLp (f t i) 2 (P i)) (hσ : ∀ t i, ∫ x, f t i x ^ 2 ∂P i ≤ σ)
    {Z : (∀ i, β i) → ℝ} (hZ : Z = fun x ↦ ⨆ t, ∑ j, f t j (x j))
    (hZI : Integrable Z (Measure.pi P)) (he0 : 0 ≤ e) (he : e < 1) (hσ0 : 0 ≤ σ)
    (hm : ∫ x, Z x ∂Measure.pi P = Fintype.card ι * e) (hs : 0 ≤ s)
    (hs1 : s * (σ / 2 + (e - e ^ 2 / 2)) ≤ 1 - e) :
    cgf (fun x ↦ (1 - e)⁻¹ * (Z x - Fintype.card ι * e)) (Measure.pi P) (s * (1 - e)) ≤
      (2 * (Fintype.card ι * (σ / 2 + (e - e ^ 2 / 2))) / (1 - e) ^ 2) *
        (exp (s * (1 - e)) - s * (1 - e) - 1) := by
  classical
  have he' : 0 < 1 - e := sub_pos.2 he
  have hκ : 0 ≤ σ / 2 + (e - e ^ 2 / 2) := by
    linarith [mul_nonneg he0 he'.le, mul_nonneg he0 he0]
  have hZe {r : ℝ} (hr : 0 ≤ r) : Integrable (fun x ↦ exp (r * Z x)) (Measure.pi P) :=
    hZ ▸ integrable_exp_mul_iSup_sum hfm hle _ hr
  -- Centering multiplies `exp (r Z)` by a constant.
  have hexp (r : ℝ) (x : ∀ i, β i) :
      exp (r * (1 - e) * ((1 - e)⁻¹ * (Z x - Fintype.card ι * e))) =
        exp (-(r * (Fintype.card ι * e))) * exp (r * Z x) := by
    rw [← exp_add, mul_assoc, mul_inv_cancel_left₀ he'.ne']
    ring_nf
  have hmgf (r : ℝ) : mgf (fun x ↦ (1 - e)⁻¹ * (Z x - Fintype.card ι * e)) (Measure.pi P)
      (r * (1 - e)) = exp (-(r * (Fintype.card ι * e))) * mgf Z (Measure.pi P) r := by
    simp only [mgf, hexp, integral_const_mul]
  refine cgf_le_of_mul_entropy_le (mul_nonneg hs he'.le) ?_ ?_ fun u hu ↦ ?_
  · rw [integral_const_mul, integral_sub hZI (integrable_const _), hm]
    simp
  · simpa only [hexp] using (hZe hs).const_mul _
  obtain ⟨r, rfl⟩ : ∃ r, u = r * (1 - e) := ⟨u / (1 - e), (div_mul_cancel₀ _ he'.ne').symm⟩
  have hr : 0 < r := pos_of_mul_pos_left hu.1 he'.le
  have hrs : r ≤ s := le_of_mul_le_mul_right hu.2.le he'
  have hfe : Integrable (fun x ↦ Z x * exp (r * Z x)) (Measure.pi P) :=
    hZ ▸ integrable_iSup_sum_mul_exp hfm hle hr
  have h := mul_le_mul_of_nonneg_left (mul_entropy_exp_iSup_sum_le hfm hle hmean hL hσ hZ hZI he0
    he hσ0 hm hr ((mul_le_mul_of_nonneg_right hrs hκ).trans hs1))
      (exp_pos (-(r * (Fintype.card ι * e)))).le
  simp only [hexp, hmgf]
  rw [Measure.entropy_const_mul _ _ _ (hZe hr.le) ((hfe.const_mul r).congr
    (.of_forall fun x ↦ by simp only [log_exp]; ring)), log_mul (exp_pos _).ne'
      (mgf_pos (hZe hr.le)).ne', log_exp]
  rw [cgf] at h
  refine le_trans (le_of_eq (by ring)) (h.trans_eq ?_)
  field_simp
  ring

omit [DecidableEq ι] in
/-- **The refined form of Bousquet's inequality** (Boucheron, Lugosi and Massart, Exercise 12.9, for
variables that need not have the same law). Let `Z = ⨆ t, ∑ i, f t i (x i)` for `n` independent
`x i`, with `f t i ≤ 1`, `𝔼 f t i ≥ 0` and `𝔼 (f t i) ^ 2 ≤ σ`, and let `e = 𝔼 Z / n < 1`. Then
`log 𝔼 exp (s (Z - 𝔼 Z)) ≤ n (σ + (2 - e) e) / (1 - e) ^ 2 (exp ((1 - e) s) - (1 - e) s - 1)` for
`s ≥ 0`. -/
theorem cgf_iSup_sum_sub_integral_le (hfm : ∀ t i, Measurable (f t i))
    (hle : ∀ i, ∀ᵐ x ∂P i, ∀ t, f t i x ≤ 1) (hmean : ∀ t i, 0 ≤ ∫ x, f t i x ∂P i)
    (hL : ∀ t i, MemLp (f t i) 2 (P i)) (hσ : ∀ t i, ∫ x, f t i x ^ 2 ∂P i ≤ σ)
    (hm : ∫ x, ⨆ t, ∑ j, f t j (x j) ∂Measure.pi P = Fintype.card ι * e) (he : e < 1)
    (hs : 0 ≤ s) :
    cgf (fun x ↦ (⨆ t, ∑ j, f t j (x j)) - Fintype.card ι * e) (Measure.pi P) s ≤
      Fintype.card ι * (σ + (2 - e) * e) / (1 - e) ^ 2 *
        (exp ((1 - e) * s) - (1 - e) * s - 1) := by
  classical
  have he' : 0 < 1 - e := sub_pos.2 he
  obtain ⟨hZI, hm0⟩ := integrable_and_integral_iSup_sum_nonneg hfm hle hmean
    fun t i ↦ (hL t i).integrable one_le_two
  rcases isEmpty_or_nonempty ι with h0 | h0
  · simp [cgf, mgf]
  have he0 : 0 ≤ e := nonneg_of_mul_nonneg_right (hm ▸ hm0) (by positivity)
  have hσ0 : 0 ≤ σ := (integral_nonneg fun x ↦ sq_nonneg _).trans
    (hσ (Classical.arbitrary T) (Classical.arbitrary ι))
  rcases le_total (s * (σ / 2 + (e - e ^ 2 / 2))) (1 - e) with h | h
  · have h1 := cgf_div_le_of_mul_le hfm hle hmean hL hσ rfl hZI he0 he hσ0 hm hs h
    rw [cgf, mgf_const_mul, mul_comm s, inv_mul_cancel_left₀ he'.ne'] at h1
    refine h1.trans_eq ?_
    ring
  · -- For large `s` the bound follows from `Z ≤ n`.
    have h1 : cgf (fun x ↦ (⨆ t, ∑ j, f t j (x j)) - Fintype.card ι * e) (Measure.pi P) s ≤
        s * (Fintype.card ι - Fintype.card ι * e) := by
      have h2 : ∀ᵐ x ∂Measure.pi P, exp (s * ((⨆ t, ∑ j, f t j (x j)) - Fintype.card ι * e)) ≤
          exp (s * (Fintype.card ι - Fintype.card ι * e)) := by
        filter_upwards [Measure.ae_pi_of_ae hle] with x hx
        refine exp_le_exp.2 (mul_le_mul_of_nonneg_left (sub_le_sub_right (ciSup_le fun t ↦ ?_) _)
          hs)
        exact (Finset.sum_le_sum fun j _ ↦ hx j t).trans (by simp)
      have h3 : Integrable (fun x ↦ exp (s * ((⨆ t, ∑ j, f t j (x j)) - Fintype.card ι * e)))
          (Measure.pi P) := by
        simpa only [mul_sub, exp_sub] using
          (integrable_exp_mul_iSup_sum (P := P) hfm hle Finset.univ hs).div_const _
      rw [cgf, log_le_iff_le_exp (mgf_pos h3)]
      exact (integral_mono_ae h3 (integrable_const _) h2).trans (by simp)
    have h4 := quadratic_le_exp_of_nonneg (mul_nonneg he'.le hs)
    have hc : 0 ≤ Fintype.card ι * (σ + (2 - e) * e) / (1 - e) ^ 2 := by
      have : 0 ≤ 2 - e := by linarith
      positivity
    refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (by linarith : ((1 - e) * s) ^ 2 / 2 ≤ _) hc))
    have h5 := mul_le_mul_of_nonneg_left h (mul_nonneg hs (Nat.cast_nonneg (Fintype.card ι)))
    refine le_trans (le_trans (le_of_eq (by ring)) h5) (le_of_eq ?_)
    field_simp

omit [DecidableEq ι] in
/-- **Bousquet's inequality** (Boucheron, Lugosi and Massart, Theorem 12.5, for variables that need
not have the same law): let `Z = ⨆ t, ∑ i, f t i (x i)` for `n` independent `x i`, with `f t i ≤ 1`
and `𝔼 f t i ≥ 0`. If `v` is at least each of the numbers `n 𝔼 (f t i) ^ 2`, then for `s ≥ 0` the
exponential moment `𝔼 exp (s (Z - 𝔼 Z))` is at most `exp ((2 𝔼 Z + v) (exp s - s - 1))`. -/
theorem mgf_iSup_sum_sub_integral_le (hfm : ∀ t i, Measurable (f t i))
    (hmean : ∀ t i, 0 ≤ ∫ x, f t i x ∂P i) (hle : ∀ i, ∀ᵐ x ∂P i, ∀ t, f t i x ≤ 1)
    (hL : ∀ t i, MemLp (f t i) 2 (P i)) {v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ t i, Fintype.card ι * ∫ x, f t i x ^ 2 ∂P i ≤ v) (hs : 0 ≤ s) :
    mgf (fun x ↦ (⨆ t, ∑ i, f t i (x i)) - ∫ y, ⨆ t, ∑ i, f t i (y i) ∂Measure.pi P)
        (Measure.pi P) s ≤
      exp ((2 * (∫ y, ⨆ t, ∑ i, f t i (y i) ∂Measure.pi P) + v) * (exp s - s - 1)) := by
  classical
  obtain ⟨hZI, hm0⟩ := integrable_and_integral_iSup_sum_nonneg (P := P) hfm hle hmean
    fun t i ↦ (hL t i).integrable one_le_two
  have hφ : 0 ≤ exp s - s - 1 := by linarith [add_one_le_exp s]
  have hi : Integrable (fun x ↦ exp (s * ((⨆ t, ∑ i, f t i (x i)) -
      ∫ y, ⨆ t, ∑ i, f t i (y i) ∂Measure.pi P))) (Measure.pi P) := by
    simpa only [mul_sub, exp_sub] using
      (integrable_exp_mul_iSup_sum (P := P) hfm hle Finset.univ hs).div_const _
  have hZ1 : ∀ᵐ x ∂Measure.pi P, ⨆ t, ∑ i, f t i (x i) ≤ Fintype.card ι :=
    (Measure.ae_pi_of_ae hle).mono fun x hx ↦ ciSup_le fun t ↦
      (Finset.sum_le_sum fun i _ ↦ hx i t).trans (by simp)
  set m := ∫ y, ⨆ t, ∑ i, f t i (y i) ∂Measure.pi P with hm
  have hmn : m ≤ Fintype.card ι :=
    (integral_mono_ae hZI (integrable_const _) hZ1).trans (by simp)
  rcases hmn.eq_or_lt with h1 | h1
  · -- If the mean is `n`, then `Z - 𝔼 Z ≤ 0`.
    refine (integral_mono_ae hi (integrable_const 1) (hZ1.mono fun x hx ↦ exp_le_one_iff.2
      (mul_nonpos_of_nonneg_of_nonpos hs (by linarith)))).trans ?_
    simpa using mul_nonneg (by linarith : 0 ≤ 2 * m + v) hφ
  have hn : (0 : ℝ) < Fintype.card ι := hm0.trans_lt h1
  have he : m / Fintype.card ι < 1 := (div_lt_one hn).2 h1
  have he' : 0 < 1 - m / Fintype.card ι := sub_pos.2 he
  have h := cgf_iSup_sum_sub_integral_le (σ := v / Fintype.card ι) hfm hle hmean hL
    (fun t i ↦ (le_div_iff₀' hn).2 (hv t i)) (mul_div_cancel₀ m hn.ne').symm he hs
  rw [mul_div_cancel₀ m hn.ne', cgf, log_le_iff_le_exp (mgf_pos hi)] at h
  refine h.trans (exp_le_exp.2 ?_)
  rcases hs.eq_or_lt with rfl | hs
  · simp
  have h2 := exp_sub_sub_one_le_div_sq_mul (x := (1 - m / Fintype.card ι) * s) (b := s)
    (mul_le_of_le_one_left hs.le (by linarith [div_nonneg hm0 hn.le])) hs.ne'
  rw [mul_div_cancel_right₀ _ hs.ne'] at h2
  have h3 : 0 ≤ Fintype.card ι * (v / Fintype.card ι +
      (2 - m / Fintype.card ι) * (m / Fintype.card ι)) :=
    mul_nonneg hn.le (add_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity)))
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
  rw [← mul_assoc, div_mul_cancel₀ _ (pow_pos he' 2).ne']
  refine mul_le_mul_of_nonneg_right ?_ hφ
  have h4 : Fintype.card ι * (v / Fintype.card ι + (2 - m / Fintype.card ι) *
      (m / Fintype.card ι)) = v + 2 * m - m ^ 2 / Fintype.card ι := by
    field_simp
    ring
  rw [h4]
  linarith [div_nonneg (sq_nonneg m) hn.le]

end Product

end ProbabilityTheory
