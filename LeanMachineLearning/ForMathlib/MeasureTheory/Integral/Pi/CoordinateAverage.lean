/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
import TauCeti.MeasureTheory.Measure.Bool

/-!
# Averages over some coordinates of a finite product

On a product of probability measures on finite spaces, let `coordAverage π i g` be the average of
`g` over the coordinate `i`. The averages over the coordinates are commuting orthogonal projections
of `L²`. Their composition over the coordinates in a finite set `s` is
`x ↦ ∫ y, g (s.piecewise y x) ∂Measure.pi π`, the average over all coordinates in `s`.

## Main results

* `MeasureTheory.coordAverage`: the average over one coordinate, as a linear map.
* `MeasureTheory.coordAverage_comm`: averages over two coordinates commute.
* `MeasureTheory.integral_sq_eq_integral_coordAverage_sq_add`: Pythagoras' theorem.
* `MeasureTheory.integral_sub_coordAverage_sq`: the distance to the average as a mean variance.
* `MeasureTheory.integral_sub_coordAverage_sq_eq_integral_sq_max`: the same distance as the mean
  squared drop under resampling.
* `MeasureTheory.integral_sub_coordAverage_sq_eq_half_integral_sq_sub`: the same distance as half
  the mean squared change under resampling.
* `MeasureTheory.integral_piecewise_insert`: the average over the coordinates in `insert i s`.
* `MeasureTheory.integral_integral_piecewise_mul`: a function which does not depend on the
  coordinates in `s` has the same inner product with `f` and with the average of `f`.
* `MeasureTheory.integral_sub_integral_piecewise_sq_le_sum`: the Poincaré inequality for the average
  over the coordinates in `s`.
* `MeasureTheory.integral_update_bool_eq_half_add`: the average over a fair sign.
-/

public section

open Finset Function
open scoped ProbabilityTheory

namespace MeasureTheory

variable {ι : Type*} [DecidableEq ι] {T : ι → Type*} [∀ i, MeasurableSpace (T i)]
  [∀ i, MeasurableSingletonClass (T i)] [∀ i, Finite (T i)]
  (π : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (π i)]

/-- The average of `g` over the coordinate `i`. -/
noncomputable def coordAverage (i : ι) : ((∀ i, T i) → ℝ) →ₗ[ℝ] ((∀ i, T i) → ℝ) where
  toFun g x := ∫ y, g (update x i y) ∂π i
  map_add' _ _ := funext fun _ => integral_add Integrable.of_finite Integrable.of_finite
  map_smul' c g := funext fun x => integral_const_mul c fun y => g (update x i y)

theorem coordAverage_apply (i : ι) (g : (∀ i, T i) → ℝ) (x : ∀ i, T i) :
    coordAverage π i g x = ∫ y, g (update x i y) ∂π i := by rfl

/-- The average over the coordinate `i` does not depend on this coordinate. -/
@[simp]
theorem coordAverage_update (i : ι) (g : (∀ i, T i) → ℝ) (x : ∀ i, T i) (t : T i) :
    coordAverage π i g (update x i t) = coordAverage π i g x := by
  simp only [coordAverage_apply, update_idem]

/-- The average over a coordinate does not change a function which does not depend on it. -/
theorem coordAverage_eq_self {i : ι} {g : (∀ i, T i) → ℝ} (hg : ∀ x t, g (update x i t) = g x) :
    coordAverage π i g = g := by
  funext x
  simp [coordAverage_apply, hg]

/-- Averages over two coordinates commute. -/
theorem coordAverage_comm (i j : ι) (g : (∀ i, T i) → ℝ) :
    coordAverage π i (coordAverage π j g) = coordAverage π j (coordAverage π i g) := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  funext x
  simp only [coordAverage_apply]
  rw [integral_integral_swap Integrable.of_finite]
  simp only [update_comm hij]

theorem abs_coordAverage_le (i : ι) (g : (∀ i, T i) → ℝ) (x : ∀ i, T i) :
    |coordAverage π i g x| ≤ coordAverage π i (fun y => |g y|) x :=
  abs_integral_le_integral_abs

variable [Fintype ι]

/-- The average over a coordinate has the same integral as the function. -/
theorem integral_coordAverage (i : ι) (g : (∀ i, T i) → ℝ) :
    ∫ x, coordAverage π i g x ∂Measure.pi π = ∫ x, g x ∂Measure.pi π :=
  (integral_pi_eq_integral_update π i Integrable.of_finite).symm

/-- The average over a coordinate is a contraction of `L¹`. -/
theorem integral_abs_coordAverage_le (i : ι) (g : (∀ i, T i) → ℝ) :
    ∫ x, |coordAverage π i g x| ∂Measure.pi π ≤ ∫ x, |g x| ∂Measure.pi π :=
  (integral_mono .of_finite .of_finite (abs_coordAverage_le π i g)).trans_eq
    (integral_coordAverage π i fun y => |g y|)

/-- A function which does not depend on the coordinate `i` has the same inner product with `g` and
with the average of `g` over this coordinate. -/
theorem integral_coordAverage_mul {i : ι} (g : (∀ i, T i) → ℝ) {w : (∀ i, T i) → ℝ}
    (hw : ∀ x t, w (update x i t) = w x) :
    ∫ x, coordAverage π i g x * w x ∂Measure.pi π = ∫ x, g x * w x ∂Measure.pi π := by
  rw [← integral_coordAverage π i fun x => g x * w x]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [coordAverage_apply, hw, integral_mul_const]

/-- **Pythagoras' theorem** for the average over a coordinate. -/
theorem integral_sq_eq_integral_coordAverage_sq_add (i : ι) (g : (∀ i, T i) → ℝ) :
    ∫ x, g x ^ 2 ∂Measure.pi π = ∫ x, coordAverage π i g x ^ 2 ∂Measure.pi π +
      ∫ x, (g x - coordAverage π i g x) ^ 2 ∂Measure.pi π := by
  have h := integral_coordAverage_mul π g (coordAverage_update π i g)
  have hsub : ∫ x, (g x - coordAverage π i g x) ^ 2 ∂Measure.pi π =
      ∫ x, g x ^ 2 ∂Measure.pi π - 2 * ∫ x, g x * coordAverage π i g x ∂Measure.pi π +
        ∫ x, coordAverage π i g x * coordAverage π i g x ∂Measure.pi π := by
    rw [← integral_const_mul, ← integral_sub .of_finite .of_finite,
      ← integral_add .of_finite .of_finite]
    exact integral_congr_ae (.of_forall fun x => by ring)
  rw [hsub, ← h]
  simp only [sq]
  ring

/-- The squared `L²` distance from `g` to its average over the coordinate `i` is the mean of the
variance of `g` in that coordinate. -/
theorem integral_sub_coordAverage_sq (i : ι) (g : (∀ i, T i) → ℝ) :
    ∫ x, (g x - coordAverage π i g x) ^ 2 ∂Measure.pi π =
      ∫ x, Var[fun y => g (update x i y); π i] ∂Measure.pi π := by
  rw [integral_pi_eq_integral_update π i Integrable.of_finite]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [coordAverage_apply, update_idem]
  rw [ProbabilityTheory.variance_eq_integral Measurable.of_discrete.aemeasurable]

/-! ### Averages over several coordinates -/

/-- **Exchangeability under resampling**: a point and the point with the coordinate `i` replaced by
an independent copy can be exchanged. -/
theorem integral_integral_update_comm (i : ι) (H : (∀ i, T i) → (∀ i, T i) → ℝ) :
    ∫ x, ∫ t, H x (update x i t) ∂π i ∂Measure.pi π =
      ∫ x, ∫ t, H (update x i t) x ∂π i ∂Measure.pi π := by
  rw [← integral_coordAverage π i, ← integral_coordAverage π i fun x =>
    ∫ t, H (update x i t) x ∂π i]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [coordAverage_apply, update_idem]
  exact integral_integral_swap Integrable.of_finite

/-- The mean distance between the values of `g` before and after resampling the coordinate `i` is
twice the mean drop. -/
theorem integral_integral_abs_sub_update (i : ι) (g : (∀ i, T i) → ℝ) :
    ∫ x, ∫ t, |g x - g (update x i t)| ∂π i ∂Measure.pi π =
      2 * ∫ x, ∫ t, max (g x - g (update x i t)) 0 ∂π i ∂Measure.pi π := by
  have h (x : ∀ i, T i) : ∫ t, |g x - g (update x i t)| ∂π i =
      ∫ t, max (g x - g (update x i t)) 0 ∂π i + ∫ t, max (g (update x i t) - g x) 0 ∂π i := by
    rw [← integral_add Integrable.of_finite Integrable.of_finite]
    refine integral_congr_ae (.of_forall fun t => ?_)
    rcases le_total (g x) (g (update x i t)) with h | h <;> simp [h, abs_of_nonneg, abs_of_nonpos]
  simp only [h]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_integral_update_comm π i fun x y => max (g x - g y) 0, two_mul]

/-- **The one-sided form of the Dirichlet form**: the squared `L²` distance from `g` to its average
over the coordinate `i` is the mean squared drop of `g` when this coordinate is resampled. -/
theorem integral_sub_coordAverage_sq_eq_integral_sq_max (i : ι) (g : (∀ i, T i) → ℝ) :
    ∫ x, (g x - coordAverage π i g x) ^ 2 ∂Measure.pi π =
      ∫ x, ∫ t, max (g x - g (update x i t)) 0 ^ 2 ∂π i ∂Measure.pi π := by
  have h (x : ∀ i, T i) : g x ^ 2 + coordAverage π i (fun y => g y ^ 2) x -
      2 * (coordAverage π i g x * g x) = ∫ t, max (g x - g (update x i t)) 0 ^ 2 ∂π i +
        ∫ t, max (g (update x i t) - g x) 0 ^ 2 ∂π i := by
    have h1 : 2 * (coordAverage π i g x * g x) = ∫ t, 2 * (g (update x i t) * g x) ∂π i := by
      rw [integral_const_mul, integral_mul_const, coordAverage_apply]
    have h2 : g x ^ 2 = ∫ _, g x ^ 2 ∂π i := by simp
    rw [h1, h2, coordAverage_apply, ← integral_add Integrable.of_finite Integrable.of_finite]
    rw [← integral_add Integrable.of_finite Integrable.of_finite,
      ← integral_sub Integrable.of_finite Integrable.of_finite]
    refine integral_congr_ae (.of_forall fun t => ?_)
    rcases le_total (g x) (g (update x i t)) with h | h
    · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]
      ring
    · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]
      ring
  have h3 := integral_congr_ae (μ := Measure.pi π) (.of_forall h)
  have h4 := integral_coordAverage_mul π g (coordAverage_update π i g)
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    ← integral_integral_update_comm π i fun x y => max (g x - g y) 0 ^ 2,
    integral_sub Integrable.of_finite Integrable.of_finite] at h3
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_coordAverage,
    integral_const_mul] at h3
  have h5 : ∫ x, coordAverage π i g x * g x ∂Measure.pi π =
      ∫ x, coordAverage π i g x ^ 2 ∂Measure.pi π := by
    simp only [mul_comm _ (g _), ← h4, ← sq]
  have h6 := integral_sq_eq_integral_coordAverage_sq_add π i g
  rw [h5] at h3
  linarith

/-- **The two-sided form of the Dirichlet form**: the squared `L²` distance from `g` to its average
over the coordinate `i` is half the mean squared change of `g` when this coordinate is
resampled. -/
theorem integral_sub_coordAverage_sq_eq_half_integral_sq_sub (i : ι) (g : (∀ i, T i) → ℝ) :
    ∫ x, (g x - coordAverage π i g x) ^ 2 ∂Measure.pi π =
      (∫ x, ∫ t, (g x - g (update x i t)) ^ 2 ∂π i ∂Measure.pi π) / 2 := by
  have h1 := integral_sub_coordAverage_sq_eq_integral_sq_max π i g
  have h2 := integral_integral_update_comm π i fun x y => max (g x - g y) 0 ^ 2
  have h3 : ∫ x, ∫ t, (g x - g (update x i t)) ^ 2 ∂π i ∂Measure.pi π =
      ∫ x, ∫ t, max (g x - g (update x i t)) 0 ^ 2 ∂π i ∂Measure.pi π +
        ∫ x, ∫ t, max (g (update x i t) - g x) 0 ^ 2 ∂π i ∂Measure.pi π := by
    rw [← integral_add Integrable.of_finite Integrable.of_finite]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [← integral_add Integrable.of_finite Integrable.of_finite]
    refine integral_congr_ae (.of_forall fun t => ?_)
    rcases le_total (g x) (g (update x i t)) with h | h
    · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]
      ring
    · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]
      ring
  rw [h3, ← h2, ← h1]
  ring

/-- The average over the coordinates in `insert i s` is the average over the coordinate `i` of the
average over the coordinates in `s`. -/
theorem integral_piecewise_insert {i : ι} {s : Finset ι} (hi : i ∉ s) (g : (∀ i, T i) → ℝ) :
    (fun x => ∫ y, g ((insert i s).piecewise y x) ∂Measure.pi π) =
      coordAverage π i fun x => ∫ y, g (s.piecewise y x) ∂Measure.pi π := by
  funext x
  rw [integral_pi_eq_integral_update π i Integrable.of_finite, coordAverage_apply,
    integral_integral_swap Integrable.of_finite]
  refine integral_congr_ae (.of_forall fun t => integral_congr_ae (.of_forall fun y => ?_))
  refine congrArg g (funext fun j => ?_)
  rcases eq_or_ne j i with rfl | hj
  · simp [Finset.piecewise, hi]
  · simp [Finset.piecewise, hj]

omit [∀ i, MeasurableSingletonClass (T i)] [∀ i, Finite (T i)]
  [∀ i, IsProbabilityMeasure (π i)] in
/-- The average over the coordinates in `s` does not depend on these coordinates. -/
theorem integral_piecewise_update {i : ι} {s : Finset ι} (hi : i ∈ s) (g : (∀ i, T i) → ℝ)
    (x : ∀ i, T i) (t : T i) :
    ∫ y, g (s.piecewise y (update x i t)) ∂Measure.pi π =
      ∫ y, g (s.piecewise y x) ∂Measure.pi π := by
  congr! 3 with y
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp [Finset.piecewise, hi]
  · simp [Finset.piecewise, hj]

/-- **The average over the coordinates in `s` is an orthogonal projection**: a function which does
not depend on these coordinates has the same inner product with `g` and with the average of `g`. -/
theorem integral_integral_piecewise_mul (s : Finset ι) (g : (∀ i, T i) → ℝ) {w : (∀ i, T i) → ℝ}
    (hw : ∀ i ∈ s, ∀ x t, w (update x i t) = w x) :
    ∫ x, (∫ y, g (s.piecewise y x) ∂Measure.pi π) * w x ∂Measure.pi π =
      ∫ x, g x * w x ∂Measure.pi π := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [← ih fun j hj => hw j (mem_insert_of_mem hj)]
    simp only [congrFun (integral_piecewise_insert π hi g)]
    exact integral_coordAverage_mul π _ (hw i (mem_insert_self i s))

/-- The mean square distance to the average over the coordinates in `s`. -/
theorem integral_sub_integral_piecewise_sq (s : Finset ι) (g : (∀ i, T i) → ℝ) :
    ∫ x, (g x - ∫ y, g (s.piecewise y x) ∂Measure.pi π) ^ 2 ∂Measure.pi π =
      ∫ x, g x ^ 2 ∂Measure.pi π -
        ∫ x, (∫ y, g (s.piecewise y x) ∂Measure.pi π) ^ 2 ∂Measure.pi π := by
  have h := integral_integral_piecewise_mul π s g
    (w := fun x => ∫ y, g (s.piecewise y x) ∂Measure.pi π)
    fun i hi x t => integral_piecewise_update π hi g x t
  have hsub : ∫ x, (g x - ∫ y, g (s.piecewise y x) ∂Measure.pi π) ^ 2 ∂Measure.pi π =
      ∫ x, g x ^ 2 ∂Measure.pi π -
        2 * ∫ x, g x * ∫ y, g (s.piecewise y x) ∂Measure.pi π ∂Measure.pi π +
        ∫ x, (∫ y, g (s.piecewise y x) ∂Measure.pi π) *
          ∫ y, g (s.piecewise y x) ∂Measure.pi π ∂Measure.pi π := by
    rw [← integral_const_mul, ← integral_sub .of_finite .of_finite,
      ← integral_add .of_finite .of_finite]
    exact integral_congr_ae (.of_forall fun x => by ring)
  rw [hsub, ← h]
  simp only [sq]
  ring

/-- Averaging over other coordinates does not increase the distance to the average over the
coordinate `i`. -/
private theorem integral_integral_piecewise_sub_coordAverage_sq_le (i : ι) (s : Finset ι)
    (g : (∀ i, T i) → ℝ) :
    ∫ x, ((∫ y, g (s.piecewise y x) ∂Measure.pi π) -
        coordAverage π i (fun x => ∫ y, g (s.piecewise y x) ∂Measure.pi π) x) ^ 2 ∂Measure.pi π ≤
      ∫ x, (g x - coordAverage π i g x) ^ 2 ∂Measure.pi π := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [congrFun (integral_piecewise_insert π hj g)]
    refine le_trans ?_ ih
    set h : (∀ i, T i) → ℝ := fun x => ∫ y, g (s.piecewise y x) ∂Measure.pi π
    have h1 (x : ∀ i, T i) : coordAverage π j h x - coordAverage π i (coordAverage π j h) x =
        coordAverage π j (h - coordAverage π i h) x := by
      rw [coordAverage_comm, map_sub, Pi.sub_apply]
    have h2 := integral_sq_eq_integral_coordAverage_sq_add π j (h - coordAverage π i h)
    simp only [h1, Pi.sub_apply] at h2 ⊢
    exact h2.ge.trans' (le_add_of_nonneg_right (integral_nonneg fun x => sq_nonneg _))

/-- **The Poincaré inequality for the average over the coordinates in `s`**: the mean square
distance to this average is at most the sum over `i ∈ s` of the mean square distances to the
averages over the coordinate `i`. -/
theorem integral_sub_integral_piecewise_sq_le_sum (s : Finset ι) (g : (∀ i, T i) → ℝ) :
    ∫ x, (g x - ∫ y, g (s.piecewise y x) ∂Measure.pi π) ^ 2 ∂Measure.pi π ≤
      ∑ i ∈ s, ∫ x, (g x - coordAverage π i g x) ^ 2 ∂Measure.pi π := by
  rw [integral_sub_integral_piecewise_sq]
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi]
    have h := integral_sq_eq_integral_coordAverage_sq_add π i
      fun x => ∫ y, g (s.piecewise y x) ∂Measure.pi π
    simp only [congrFun (integral_piecewise_insert π hi g)]
    linarith [integral_integral_piecewise_sub_coordAverage_sq_le π i s g]

omit [Fintype ι] [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)]
  [∀ i, Finite (T i)] in
/-- **Resampling a fair sign** changes it with probability `1 / 2`: the average of `F` over the
coordinate `i` is the mean of its values at `x` and at the point where `x i` is changed. -/
theorem integral_update_bool_eq_half_add {ν : Measure Bool} [IsProbabilityMeasure ν]
    (hν : ν.real {true} = 1 / 2) (F : (ι → Bool) → ℝ) (x : ι → Bool) (i : ι) :
    ∫ t, F (update x i t) ∂ν = (F x + F (update x i (!x i))) / 2 := by
  have hν' : ν.real {false} = 1 / 2 := by
    have := probReal_singleton_true_eq_one_sub (μ := ν)
    linarith
  have hx := update_eq_self i x
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, hν, hν']
  cases hxi : x i <;> rw [hxi] at hx <;> simp [hx] <;> ring

end MeasureTheory
