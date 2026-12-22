/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Two-replica overlap identities

For a probability measure `T` and bounded measurable functions `v i`, the overlap of two
independent copies `S(x, y) = ∑ i, v i x * v i y` satisfies
`∫ S = ∑ i, (∫ v i)²` and `∫ S² = ∑ i, ∑ j, (∫ v i * v j)²`.  Hence
`∑ i, ∑ j, (∫ v i v j)² - 2 c ∑ i, (∫ v i)² + c² ≥ 0` for every `c`: the integral of `(S - c)²`.

## Main results

* `MeasureTheory.integral_prod_sum_mul_eq_sum_sq_integral_of_bounded`
* `MeasureTheory.sum_sum_sq_integral_mul_sub_nonneg`
-/

@[expose] public section

open MeasureTheory Finset

namespace MeasureTheory

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι] {T : Measure α} [IsProbabilityMeasure T]
  {v : ι → α → ℝ} {R : ℝ}

/-- Bounded measurable functions are integrable against a probability measure. -/
theorem integrable_of_measurable_of_abs_le {β : Type*} [MeasurableSpace β] {P : Measure β}
    [IsProbabilityMeasure P] {f : β → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M) :
    Integrable f P :=
  (integrable_const M).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb x)

/-- **Mean overlap of two independent replicas:** `∫ ∑ i, v i x * v i y = ∑ i, (∫ v i)²`. -/
theorem integral_prod_sum_mul_eq_sum_sq_integral_of_bounded (hv : ∀ i, Measurable (v i))
    (hR : ∀ i x, |v i x| ≤ R) :
    ∫ p : α × α, ∑ i, v i p.1 * v i p.2 ∂T.prod T = ∑ i, (∫ x, v i x ∂T) ^ 2 := by
  have hi : ∀ i, Integrable (fun p : α × α => v i p.1 * v i p.2) (T.prod T) := fun i =>
    integrable_of_measurable_of_abs_le (((hv i).comp measurable_fst).mul
      ((hv i).comp measurable_snd)) (M := R * R) fun p => by
        rw [abs_mul]; exact mul_le_mul (hR _ _) (hR _ _) (abs_nonneg _)
          ((abs_nonneg _).trans (hR i p.1))
  rw [integral_finsetSum _ fun i _ => hi i]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_prod_mul (μ := T) (ν := T) (v i) (v i), sq]

/-- **Second moment of the overlap of two independent replicas:**
`∫ (∑ i, v i x * v i y)² = ∑ i, ∑ j, (∫ v i * v j)²`. -/
theorem integral_prod_sq_sum_mul_eq_sum_sum_sq_integral_of_bounded (hv : ∀ i, Measurable (v i))
    (hR : ∀ i x, |v i x| ≤ R) :
    ∫ p : α × α, (∑ i, v i p.1 * v i p.2) ^ 2 ∂T.prod T =
      ∑ i, ∑ j, (∫ x, v i x * v j x ∂T) ^ 2 := by
  have hij : ∀ i j, Integrable (fun p : α × α => (v i p.1 * v j p.1) * (v i p.2 * v j p.2))
      (T.prod T) := fun i j =>
    integrable_of_measurable_of_abs_le ((((hv i).mul (hv j)).comp measurable_fst).mul
      (((hv i).mul (hv j)).comp measurable_snd)) (M := R * R * (R * R)) fun p => by
        have R0 : 0 ≤ R := (abs_nonneg _).trans (hR i p.1)
        rw [abs_mul, abs_mul, abs_mul]
        gcongr <;> exact hR _ _
  have hexp : ∀ p : α × α, (∑ i, v i p.1 * v i p.2) ^ 2 =
      ∑ i, ∑ j, (v i p.1 * v j p.1) * (v i p.2 * v j p.2) := fun p => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [hexp]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hij i j]
  exact Finset.sum_congr rfl fun j _ => by
    rw [integral_prod_mul (μ := T) (ν := T) (fun x => v i x * v j x) (fun x => v i x * v j x), sq]

/-- **Positivity of the squared deviation of the overlap:**
`∑ i, ∑ j, (∫ v i * v j)² - 2 c ∑ i, (∫ v i)² + c² ≥ 0` for bounded measurable `v`. -/
theorem sum_sum_sq_integral_mul_sub_nonneg (hv : ∀ i, Measurable (v i)) (hR : ∀ i x, |v i x| ≤ R)
    (c : ℝ) :
    0 ≤ ∑ i, ∑ j, (∫ x, v i x * v j x ∂T) ^ 2 - 2 * c * ∑ i, (∫ x, v i x ∂T) ^ 2 + c ^ 2 := by
  rw [← integral_prod_sq_sum_mul_eq_sum_sum_sq_integral_of_bounded (T := T) hv hR,
    ← integral_prod_sum_mul_eq_sum_sq_integral_of_bounded (T := T) hv hR]
  set S : α × α → ℝ := fun p => ∑ i, v i p.1 * v i p.2 with hS
  have hSm : Measurable S := Finset.measurable_sum _ fun i _ =>
    ((hv i).comp measurable_fst).mul ((hv i).comp measurable_snd)
  have hSb : ∀ p, |S p| ≤ ∑ _i : ι, R * R := fun p =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_mul (hR _ _) (hR _ _) (abs_nonneg _)
        ((abs_nonneg _).trans (hR i p.1)))
  have hSi : Integrable S (T.prod T) := integrable_of_measurable_of_abs_le hSm hSb
  have hS2i : Integrable (fun p => S p ^ 2) (T.prod T) :=
    integrable_of_measurable_of_abs_le (hSm.pow_const 2) (M := (∑ _i : ι, R * R) ^ 2) fun p => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hSb p) 2
  have h0 : 0 ≤ ∫ p, (S p - c) ^ 2 ∂T.prod T := integral_nonneg fun p => sq_nonneg _
  have hexp : ∫ p, (S p - c) ^ 2 ∂T.prod T =
      ∫ p, S p ^ 2 ∂T.prod T - 2 * c * ∫ p, S p ∂T.prod T + c ^ 2 := by
    have : ∀ p, (S p - c) ^ 2 = (S p ^ 2 - 2 * c * S p) + c ^ 2 := fun p => by ring
    simp only [this]
    have h1 : Integrable (fun p => S p ^ 2 - 2 * c * S p) (T.prod T) :=
      hS2i.sub (hSi.const_mul _)
    rw [integral_add h1 (integrable_const _), integral_sub hS2i (hSi.const_mul _),
      integral_const_mul]
    simp
  linarith

end MeasureTheory
