/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MulExpMoment
import LeanMachineLearning.ForMathlib.Probability.Concentration.ResamplingVarianceProxy
import LeanMachineLearning.ForMathlib.Probability.Moments.HerbstComparison
import LeanMachineLearning.ForMathlib.Probability.Moments.HerbstTruncation
import LeanMachineLearning.ForMathlib.Probability.OneSidedEfronStein
import TauCeti.Probability.Moments.Basic

/-!
# Variance proxies that control themselves

Let `f` be a function of independent coordinates. Suppose that the sum of its mean squared drops,
when one coordinate after the other is resampled, is at most `A W` for a random variable `W ≥ 0`.
The exponential Efron-Stein inequality bounds the upper tail of `f` by an exponential moment of `W`.
Often the sum of the mean squared drops of `W` is at most `C W`. Then `W` controls its own upper
tail, and together the two bounds show that `f` has a sub-gamma upper tail with the variance factor
`A E W` and the scale `√(A C)`.

Examples are suprema of quadratic forms, where `W` is a supremum of squared lengths, and the square
root of the number of triangles in a random graph, where `W` is the largest number of common
neighbours of two vertices.

## Main results

* `ProbabilityTheory.integrable_and_cgf_pi_le_of_drop_le_mul_self`:
  `log E exp (s W) ≤ s E W / (1 - C s / 2)`.
* `ProbabilityTheory.integrable_and_cgf_pi_le_of_drop_le_mul_selfControlled`:
  `log E exp (s f) ≤ s E f + A s² E W / (2 (1 - √(A C) s / 2)²)`.
* `ProbabilityTheory.hasSubgammaMGF_sub_integral_pi_of_drop_le_mul_selfControlled`: `f - E f` is
  sub-gamma with the variance factor `A E W` and the scale `√(A C)`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 6.16, Example 6.30 and Exercise 6.9. The general statement is not in the book.
-/

public section

open MeasureTheory Real Set Filter Function
open scoped Topology NNReal ENNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)] {f W : (∀ i, α i) → ℝ} {A C : ℝ≥0}
  {s : ℝ}

/-- The truncation `min u c` changes the weight `u` in a bound for the squared drops to
`min u c`. -/
private theorem sq_min_sub_min_le {c u v : ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v) (hvu : v ≤ u) :
    (min u c - min v c) ^ 2 ≤ min u c / u * (u - v) ^ 2 := by
  rcases (hv.trans hvu).eq_or_lt with h0 | h0
  · simp [← h0, hvu.trans_eq h0.symm |>.antisymm hv]
  rw [div_mul_eq_mul_div, le_div_iff₀ h0]
  rcases le_total u c with huc | huc
  · rw [min_eq_left huc, min_eq_left (hvu.trans huc), mul_comm]
  rcases le_total c v with hcv | hcv
  · simpa [min_eq_right huc, min_eq_right hcv] using mul_nonneg hc (sq_nonneg (u - v))
  · rw [min_eq_right huc, min_eq_left hcv]
    have h : 0 ≤ (u - c) * (c * u - v ^ 2) := by
      refine mul_nonneg (sub_nonneg.2 huc) (sub_nonneg.2 ?_)
      rw [sq]
      exact mul_le_mul hcv hvu hv hc
    linarith

/-- **The upper tail of a variable that controls its own drops.** Let `W ≥ 0` be an integrable
function of independent coordinates, and let the sum of its mean squared drops be at most `C W`.
Then `log E exp (s W) ≤ s E W / (1 - C s / 2)` for `0 ≤ s < 2 / C`. -/
theorem integrable_and_cgf_pi_le_of_drop_le_mul_self (hW : Measurable W)
    (hWi : Integrable W (Measure.pi P)) (hW0 : 0 ≤ᵐ[Measure.pi P] W)
    (hle : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (W x - W (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (C * W x))
    (hs : 0 ≤ s) (hCs : C / 2 * s < 1) :
    Integrable (fun x ↦ exp (s * W x)) (Measure.pi P) ∧
      cgf W (Measure.pi P) s ≤ s * (∫ x, W x ∂Measure.pi P) / (1 - C / 2 * s) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  have h1 : 0 < 1 - C / 2 * s := sub_pos.2 hCs
  refine integrable_and_cgf_le_of_cgf_min_le hW.aemeasurable hs.le fun n ↦ ?_
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hT : Integrable (fun x ↦ min (W x) n) (Measure.pi P) := hWi.inf (integrable_const _)
  have hle' : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (min (W x) n - min (W (update x i y)) n) 0 ^ 2) ∂(P i) ≤
        ENNReal.ofReal (C * min (W x) n) := by
    filter_upwards [hW0, ae_sum_lintegral_sq_max_comp_le (S := Ici 0) (φ := fun u ↦ min u n)
      (ρ := fun u ↦ min u n / u) hW0 (fun u _ v _ h ↦ min_le_min_right _ h)
      (fun u hu ↦ div_nonneg (le_min hu hn) hu)
      (fun u _ v hv huv ↦ sq_min_sub_min_le hn hv huv) hle] with x hx h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rcases (show 0 ≤ W x from hx).eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [mul_left_comm, div_mul_cancel₀ _ h0.ne']
  have key := cgf_le_sq_div_of_entropy_le_mul_integral_affine_mul hT hs
    (integrable_exp_mul_of_le s n hs.le hT.aemeasurable (.of_forall fun x ↦ min_le_right _ _))
    (a := C) (b := 0) (γ := C / 2) (ρ := fun r ↦ r ^ 2 / 2) (by positivity) hCs
    (fun r _ ↦ by linarith) (hW0.mono fun x hx ↦ ?_) (fun r _ ↦ le_of_eq (by ring)) fun r hr ↦ ?_
  · refine (key.trans_eq ?_).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (integral_mono hT hWi fun x ↦ min_le_left _ _) hs.le) h1.le)
    have h2 : (2 : ℝ) - s * C ≠ 0 := by linarith
    have h3 := h1.ne'
    field_simp
    ring
  · simpa using mul_nonneg C.coe_nonneg (le_min hx hn)
  · have hi := hT.mul_exp_mul_of_le hT.aemeasurable hr.1.le fun x ↦ min_le_right (W x) (n : ℝ)
    refine (entropy_exp_pi_le_of_sum_lintegral_le (V := fun x ↦ C * min (W x) n)
      (hW.min measurable_const) hr.1.le hi
      (by simpa only [mul_assoc] using hi.const_mul (C : ℝ))
      (hW0.mono fun x hx ↦ mul_nonneg C.coe_nonneg (le_min hx hn)) hle').trans_eq ?_
    simp only [add_zero]

/-- The bound for `f` if `A` and `C` are positive, from the best choice of the parameter in the
exponential Efron-Stein inequality. -/
private theorem integrable_and_cgf_le_of_pos (hf : Measurable f) (hW : Measurable W)
    (hWi : Integrable W (Measure.pi P)) (hW0 : 0 ≤ᵐ[Measure.pi P] W)
    (hfW : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (A * W x))
    (hWW : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (W x - W (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (C * W x))
    (hA : 0 < A) (hC : 0 < C) (hs : 0 < s) (hsq : √(A * C) / 2 * s < 1) :
    Integrable (fun x ↦ exp (s * f x)) (Measure.pi P) ∧
      cgf f (Measure.pi P) s ≤ s * (∫ x, f x ∂Measure.pi P) +
        A * s ^ 2 * (∫ x, W x ∂Measure.pi P) / (2 * (1 - √(A * C) / 2 * s) ^ 2) := by
  have hq : 0 < √(A * C : ℝ) := sqrt_pos.2 (by positivity)
  have hq2 : √(A * C : ℝ) ^ 2 = A * C := sq_sqrt (by positivity)
  generalize √(A * C : ℝ) = q at hsq hq hq2
  have h1 : 1 - q / 2 * s ≠ 0 := (sub_pos.2 hsq).ne'
  have hqC : C / 2 * (s / q * A) = q / 2 * s := by
    rw [show (C : ℝ) / 2 * (s / q * A) = A * C * s / (2 * q) by ring, ← hq2]
    field_simp
  obtain ⟨hi, hle⟩ := integrable_and_cgf_pi_le_of_drop_le_mul_self hW hWi hW0 hWW
    (s := s / q * A) (by positivity) (hqC ▸ hsq)
  have h3 (x : ∀ i, α i) : s / q * (A * W x) = s / q * A * W x := (mul_assoc _ _ _).symm
  obtain ⟨hif, hlef⟩ := integrable_and_cgf_pi_le_of_drop_le (V := fun x ↦ A * W x) (a := s / q) hf
    hs (by rw [← mul_div_assoc, lt_div_iff₀ hq]; nlinarith)
    (hW0.mono fun x hx ↦ mul_nonneg A.coe_nonneg hx) hfW (by simpa only [h3] using hi)
  have h4 : 2 * (s / q) - s ^ 2 = 2 * s * (1 - q / 2 * s) / q := by
    field_simp
  refine ⟨hif, hlef.trans (add_le_add_right ?_ _)⟩
  have h5 : cgf (fun x ↦ A * W x) (Measure.pi P) (s / q) = cgf W (Measure.pi P) (s / q * A) := by
    simp only [cgf, mgf, h3]
  rw [h4, h5]
  rw [hqC] at hle
  refine (mul_le_mul_of_nonneg_left hle ?_).trans_eq ?_
  · have := sub_pos.2 hsq
    positivity
  · field_simp

/-- **The exponential moments of a function with a self-controlled variance proxy.** Let `W ≥ 0` be
integrable, let the sum of the mean squared drops of `f` be at most `A W`, and let the one of `W` be
at most `C W`. Then `log E exp (s f) ≤ s E f + A s² E W / (2 (1 - √(A C) s / 2)²)` for
`0 ≤ s < 2 / √(A C)`. -/
theorem integrable_and_cgf_pi_le_of_drop_le_mul_selfControlled (hf : Measurable f)
    (hW : Measurable W) (hWi : Integrable W (Measure.pi P)) (hW0 : 0 ≤ᵐ[Measure.pi P] W)
    (hfW : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (A * W x))
    (hWW : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (W x - W (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (C * W x))
    (hs : 0 ≤ s) (hsq : √(A * C) / 2 * s < 1) :
    Integrable (fun x ↦ exp (s * f x)) (Measure.pi P) ∧
      cgf f (Measure.pi P) s ≤ s * (∫ x, f x ∂Measure.pi P) +
        A * s ^ 2 * (∫ x, W x ∂Measure.pi P) / (2 * (1 - √(A * C) / 2 * s) ^ 2) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  -- The bounds hold also for `A + ε` and `C + ε`. Let `ε` tend to `0`.
  have hq : Continuous fun ε : ℝ≥0 ↦ √((A + ε : ℝ≥0) * (C + ε : ℝ≥0)) / 2 * s := by fun_prop
  have hev : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, √((A + ε : ℝ≥0) * (C + ε : ℝ≥0)) / 2 * s < 1 :=
    nhdsWithin_le_nhds (hq.continuousAt.eventually_lt_const (by simpa using hsq))
  have hmono {D : ℝ≥0} (ε : ℝ≥0) : ∀ᵐ x ∂Measure.pi P,
      ENNReal.ofReal (D * W x) ≤ ENNReal.ofReal ((D + ε : ℝ≥0) * W x) :=
    hW0.mono fun x hx ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 le_self_add) hx)
  have key : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, Integrable (fun x ↦ exp (s * f x)) (Measure.pi P) ∧
      cgf f (Measure.pi P) s ≤ s * (∫ x, f x ∂Measure.pi P) +
        (A + ε : ℝ≥0) * s ^ 2 * (∫ x, W x ∂Measure.pi P) /
          (2 * (1 - √((A + ε : ℝ≥0) * (C + ε : ℝ≥0)) / 2 * s) ^ 2) := by
    filter_upwards [hev, self_mem_nhdsWithin] with ε hε h0
    exact integrable_and_cgf_le_of_pos hf hW hWi hW0
      (hfW.mp ((hmono ε).mono fun x h1 h2 ↦ h2.trans h1))
      (hWW.mp ((hmono ε).mono fun x h1 h2 ↦ h2.trans h1))
      (add_pos_of_nonneg_of_pos zero_le h0) (add_pos_of_nonneg_of_pos zero_le h0) hs hε
  refine ⟨key.exists.choose_spec.1, ?_⟩
  have hlim : ContinuousAt (fun ε : ℝ≥0 ↦ s * (∫ x, f x ∂Measure.pi P) +
      (A + ε : ℝ≥0) * s ^ 2 * (∫ x, W x ∂Measure.pi P) /
        (2 * (1 - √((A + ε : ℝ≥0) * (C + ε : ℝ≥0)) / 2 * s) ^ 2)) 0 := by
    refine continuousAt_const.add (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
    have := (sub_pos.2 hsq).ne'
    simpa using this
  have h := ge_of_tendsto (hlim.tendsto.mono_left nhdsWithin_le_nhds) (key.mono fun _ h ↦ h.2)
  simpa using h

/-- **A function with a self-controlled variance proxy is sub-gamma.** Let `W ≥ 0` be integrable,
let the sum of the mean squared drops of `f` be at most `A W`, and let the one of `W` be at most
`C W`. Then `log E exp (s (f - E f)) ≤ s² A E W / (2 (1 - √(A C) s))` for `0 ≤ s < 1 / √(A C)`. -/
theorem hasSubgammaMGF_sub_integral_pi_of_drop_le_mul_selfControlled (hf : Measurable f)
    (hW : Measurable W) (hWi : Integrable W (Measure.pi P)) (hW0 : 0 ≤ᵐ[Measure.pi P] W)
    (hfW : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (A * W x))
    (hWW : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (W x - W (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (C * W x)) :
    TauCeti.HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi P)
      (A * (∫ x, W x ∂Measure.pi P).toNNReal) (NNReal.sqrt (A * C)) (Measure.pi P) := by
  have hm : 0 ≤ ∫ x, W x ∂Measure.pi P := integral_nonneg_of_ae hW0
  have hlt {s : ℝ} (hs : 0 ≤ s) (hsq : √(A * C : ℝ) * s < 1) : √(A * C : ℝ) / 2 * s < 1 := by
    have := mul_nonneg (sqrt_nonneg (A * C : ℝ)) hs
    linarith
  refine ⟨fun s hs hsq ↦ ?_, fun s hs hsq ↦ ?_⟩ <;> push_cast at hsq <;>
    have h := integrable_and_cgf_pi_le_of_drop_le_mul_selfControlled hf hW hWi hW0 hfW hWW hs
      (hlt hs hsq)
  · exact integrable_exp_mul_sub_const_iff.2 h.1
  · rw [mgf_sub_const, ← exp_cgf h.1, ← exp_add, exp_le_exp]
    push_cast [Real.coe_toNNReal _ hm]
    have h2 : 0 < 1 - √(A * C : ℝ) * s := by linarith
    have h3 : 1 - √(A * C : ℝ) * s ≤ (1 - √(A * C : ℝ) / 2 * s) ^ 2 := by
      linarith [sq_nonneg (√(A * C : ℝ) / 2 * s)]
    have h4 : A * s ^ 2 * (∫ x, W x ∂Measure.pi P) / (2 * (1 - √(A * C : ℝ) / 2 * s) ^ 2) ≤
        A * (∫ x, W x ∂Measure.pi P) * s ^ 2 / (2 * (1 - √(A * C : ℝ) * s)) := by
      rw [mul_right_comm]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left h3 zero_le_two)
    linarith [h.2]

end ProbabilityTheory
