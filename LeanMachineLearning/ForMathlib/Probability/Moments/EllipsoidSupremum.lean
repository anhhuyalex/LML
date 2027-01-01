/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz
import Mathlib.Tactic.FieldSimp

/-!
# Suprema of random linear forms over ellipsoids

The supremum of `∑ a j * X j` over coefficients with `∑ a j ^ 2 / w j ≤ R` is at most
`√(R ∑ w j X j ^ 2)` at every point. So its mean is controlled by second moments only.

* `MeasureTheory.integral_iSup_sum_mul_le`: the mean of the supremum.
* `MeasureTheory.integral_iSup_sum_sub_mul_le`: the supremum over pairs of close points.
* `MeasureTheory.integral_iSup_sum_sum_mul_le`, `MeasureTheory.integral_iSup_sum_sum_mul_le_min`:
  sums of orthogonal variables, for empirical processes indexed by ellipsoids of functions.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 13.5, 13.19 and 13.20.
-/

public section

open Finset

/-- **A linear form on an ellipsoid**: if `∑ a j ^ 2 / w j ≤ R`, then
`∑ a j * x j ≤ √(R ∑ w j x j ^ 2)`. -/
theorem Finset.sum_mul_le_sqrt_mul_sum_mul_sq {ι : Type*} {s : Finset ι} {a w : ι → ℝ} {R : ℝ}
    (hw : ∀ j ∈ s, 0 < w j) (ha : ∑ j ∈ s, a j ^ 2 / w j ≤ R) (x : ι → ℝ) :
    ∑ j ∈ s, a j * x j ≤ √(R * ∑ j ∈ s, w j * x j ^ 2) := by
  have hnn : ∀ j ∈ s, 0 ≤ w j * x j ^ 2 := fun j hj ↦ mul_nonneg (hw j hj).le (sq_nonneg _)
  refine Real.le_sqrt_of_sq_le ((sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun j hj ↦ div_nonneg (sq_nonneg _) (hw j hj).le) hnn fun j hj ↦ le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_right ha (sum_nonneg hnn)))
  have := (hw j hj).ne'
  field_simp

/-- The intersection of an ellipsoid with a ball lies in a larger ellipsoid: if
`∑ a j ^ 2 / w j ≤ R` and `∑ a j ^ 2 ≤ c`, then `∑ a j ^ 2 / min (w j) c ≤ R + 1`. -/
theorem Finset.sum_sq_div_min_le {ι : Type*} {s : Finset ι} {a w : ι → ℝ} {R c : ℝ}
    (hw : ∀ j ∈ s, 0 < w j) (hc : 0 < c) (ha : ∑ j ∈ s, a j ^ 2 / w j ≤ R)
    (hac : ∑ j ∈ s, a j ^ 2 ≤ c) : ∑ j ∈ s, a j ^ 2 / min (w j) c ≤ R + 1 := by
  calc ∑ j ∈ s, a j ^ 2 / min (w j) c ≤ ∑ j ∈ s, (a j ^ 2 / w j + a j ^ 2 / c) := by
        refine sum_le_sum fun j hj ↦ ?_
        have h1 : 0 ≤ a j ^ 2 / w j := div_nonneg (sq_nonneg _) (hw j hj).le
        have h2 : 0 ≤ a j ^ 2 / c := by positivity
        rcases min_cases (w j) c with h | h <;> rw [h.1] <;> linarith
    _ = ∑ j ∈ s, a j ^ 2 / w j + (∑ j ∈ s, a j ^ 2) / c := by rw [sum_add_distrib, sum_div]
    _ ≤ R + 1 := by gcongr; exact (div_le_one hc).2 hac

namespace MeasureTheory
variable {Ω ι κ T : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] {a : T → ι → ℝ} {w v : ι → ℝ} {R : ℝ}

/-- **The supremum of a random linear form over a subset of an ellipsoid** has mean at most
`√(R ∑ w j 𝔼 X j ^ 2)`. The variables need not be independent, centered or Gaussian, and the index
set is arbitrary. -/
theorem integral_iSup_sum_mul_le {X : ι → Ω → ℝ} (hX : ∀ j, MemLp (X j) 2 P)
    (hw : ∀ j, 0 < w j) (hR : 0 ≤ R) (ha : ∀ t, ∑ j, a t j ^ 2 / w j ≤ R) :
    ∫ ω, ⨆ t, ∑ j, a t j * X j ω ∂P ≤ √(R * ∑ j, w j * ∫ ω, X j ω ^ 2 ∂P) := by
  have hint (j : ι) : Integrable (fun ω ↦ w j * X j ω ^ 2) P := (hX j).integrable_sq.const_mul _
  have hsum : Integrable (fun ω ↦ R * ∑ j, w j * X j ω ^ 2) P :=
    (integrable_finsetSum _ fun j _ ↦ hint j).const_mul R
  have hnn (ω : Ω) : 0 ≤ R * ∑ j, w j * X j ω ^ 2 :=
    mul_nonneg hR (sum_nonneg fun j _ ↦ mul_nonneg (hw j).le (sq_nonneg _))
  have hle (ω : Ω) : ⨆ t, ∑ j, a t j * X j ω ≤ √(R * ∑ j, w j * X j ω ^ 2) :=
    Real.iSup_le (fun t ↦ sum_mul_le_sqrt_mul_sum_mul_sq (fun j _ ↦ hw j) (ha t) _)
      (Real.sqrt_nonneg _)
  have hsqrt := integrable_sqrt_add_const_and_integral_le hsum (.of_forall hnn) le_rfl
  simp only [add_zero] at hsqrt
  by_cases hi : Integrable (fun ω ↦ ⨆ t, ∑ j, a t j * X j ω) P
  · calc ∫ ω, ⨆ t, ∑ j, a t j * X j ω ∂P ≤ ∫ ω, √(R * ∑ j, w j * X j ω ^ 2) ∂P :=
          integral_mono hi hsqrt.1 hle
      _ ≤ √(∫ ω, R * ∑ j, w j * X j ω ^ 2 ∂P) := hsqrt.2
      _ = √(R * ∑ j, w j * ∫ ω, X j ω ^ 2 ∂P) := by
          simp only [integral_const_mul, integral_finsetSum _ fun j _ ↦ hint j]
  · rw [integral_undef hi]
    exact Real.sqrt_nonneg _

omit [IsProbabilityMeasure P] [Fintype ι] in
/-- The second moment of a sum of orthogonal square integrable functions is the sum of the second
moments. -/
theorem integral_sq_sum_eq_sum_of_pairwise {s : Finset ι} {Y : ι → Ω → ℝ}
    (hY : ∀ i ∈ s, MemLp (Y i) 2 P)
    (horth : (s : Set ι).Pairwise fun i j ↦ ∫ ω, Y i ω * Y j ω ∂P = 0) :
    ∫ ω, (∑ i ∈ s, Y i ω) ^ 2 ∂P = ∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂P := by
  have hint (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) : Integrable (fun ω ↦ Y i ω * Y j ω) P :=
    (hY i hi).integrable_mul (hY j hj)
  simp only [sq, sum_mul_sum]
  rw [integral_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦ hint i hi j hj]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum _ fun j hj ↦ hint i hi j hj]
  exact sum_eq_single_of_mem i hi fun j hj hji ↦ horth hi hj hji.symm

/-- **Suprema of sums over an ellipsoid of functions**: the coefficients of the functions are in an
ellipsoid, and for each `j` the summands `Y j i` are orthogonal, for example independent and
centered, or martingale differences. -/
theorem integral_iSup_sum_sum_mul_le [Fintype κ] {Y : ι → κ → Ω → ℝ}
    (hY : ∀ j i, MemLp (Y j i) 2 P)
    (horth : ∀ j, Pairwise fun i i' ↦ ∫ ω, Y j i ω * Y j i' ω ∂P = 0)
    (hw : ∀ j, 0 < w j) (hR : 0 ≤ R) (ha : ∀ t, ∑ j, a t j ^ 2 / w j ≤ R) :
    ∫ ω, ⨆ t, ∑ i, ∑ j, a t j * Y j i ω ∂P ≤ √(R * ∑ j, w j * ∑ i, ∫ ω, Y j i ω ^ 2 ∂P) := by
  have h := integral_iSup_sum_mul_le (X := fun j ω ↦ ∑ i, Y j i ω)
    (fun j ↦ memLp_finsetSum _ fun i _ ↦ hY j i) hw hR ha
  simp only [fun j ↦ integral_sq_sum_eq_sum_of_pairwise (s := univ) (fun i _ ↦ hY j i)
    fun i _ i' _ hii ↦ horth j hii, mul_sum] at h
  simpa only [mul_sum, sum_comm (s := (univ : Finset κ)) (t := (univ : Finset ι))] using h

/-- **Increments of a random linear form over an ellipsoid**: the supremum over pairs of points of
the ellipsoid at squared distance at most `c` has mean at most `√(5 ∑ min (w j) c 𝔼 X j ^ 2)`. -/
theorem integral_iSup_sum_sub_mul_le {X : ι → Ω → ℝ} {b : T → ι → ℝ} {c : ℝ}
    (hX : ∀ j, MemLp (X j) 2 P) (hw : ∀ j, 0 < w j) (hc : 0 < c)
    (ha : ∀ t, ∑ j, a t j ^ 2 / w j ≤ 1) (hb : ∀ t, ∑ j, b t j ^ 2 / w j ≤ 1)
    (hab : ∀ t, ∑ j, (a t j - b t j) ^ 2 ≤ c) :
    ∫ ω, ⨆ t, ∑ j, (a t j - b t j) * X j ω ∂P ≤
      √(5 * ∑ j, min (w j) c * ∫ ω, X j ω ^ 2 ∂P) := by
  refine integral_iSup_sum_mul_le hX (fun j ↦ lt_min (hw j) hc) (by norm_num) fun t ↦ ?_
  have h4 : ∑ j, (a t j - b t j) ^ 2 / w j ≤ 4 := by
    calc ∑ j, (a t j - b t j) ^ 2 / w j ≤ ∑ j, (2 * (a t j ^ 2 / w j) + 2 * (b t j ^ 2 / w j)) := by
          refine sum_le_sum fun j _ ↦ ?_
          have hj := hw j
          rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
          gcongr
          linarith [sq_nonneg (a t j + b t j)]
      _ = 2 * ∑ j, a t j ^ 2 / w j + 2 * ∑ j, b t j ^ 2 / w j := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ 4 := by linarith [ha t, hb t]
  linarith [sum_sq_div_min_le (fun j _ ↦ hw j) hc h4 (hab t)]

/-- **Suprema of sums over the intersection of an ellipsoid of functions with a ball.** -/
theorem integral_iSup_sum_sum_mul_le_min [Fintype κ] {Y : ι → κ → Ω → ℝ} {c : ℝ}
    (hY : ∀ j i, MemLp (Y j i) 2 P)
    (horth : ∀ j, Pairwise fun i i' ↦ ∫ ω, Y j i ω * Y j i' ω ∂P = 0)
    (hw : ∀ j, 0 < w j) (hR : 0 ≤ R) (hc : 0 < c) (ha : ∀ t, ∑ j, a t j ^ 2 / w j ≤ R)
    (hac : ∀ t, ∑ j, a t j ^ 2 ≤ c) :
    ∫ ω, ⨆ t, ∑ i, ∑ j, a t j * Y j i ω ∂P ≤
      √((R + 1) * ∑ j, min (w j) c * ∑ i, ∫ ω, Y j i ω ^ 2 ∂P) :=
  integral_iSup_sum_sum_mul_le hY horth (fun j ↦ lt_min (hw j) hc) (by linarith) fun t ↦
    sum_sq_div_min_le (fun j _ ↦ hw j) hc (ha t) (hac t)
end MeasureTheory
