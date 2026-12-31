/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.CoordinateAverage
import LeanMachineLearning.ForMathlib.Probability.ConditionalRounding
import LeanMachineLearning.ForMathlib.Probability.MartingaleLogSobolev
import TauCeti.Probability.MarkovChain.LogSobolev.Basic

/-!
# Events with a small total influence depend on few coordinates

Let `A` be an event in a product of probability measures `π i` on finite spaces. The influence of
the coordinate `i` is `v i = ∫ (1_A - E_i 1_A)²`, where `E_i` averages the coordinate `i`. Suppose
that every factor satisfies the logarithmic Sobolev inequality `α Ent (g²) ≤ Var g`.

* If the influences of the coordinates in `s` are at most `A / m`, where `A` bounds the sum of all
  influences, then the mean square distance `V` of `1_A` to its average over the coordinates in `s`
  satisfies `α V log m ≤ 2 A`.
* Consequently, for every `k` there is an event `B` which depends on at most `k` coordinates such
  that `α ℙ(A ∆ B) log k ≤ 4 ∑ v i`. This is Friedgut's junta theorem.

The event `B` contains the points where the average of `1_A` over the coordinates outside `J` is at
least `1 / 2`, where `J` contains the coordinates whose influence is more than the part `1 / k` of
the sum.

## Main results

* `ProbabilityTheory.mul_integral_indicator_sub_sq_mul_log_le`: the logarithmic gain from many
  small influences.
* `ProbabilityTheory.mul_integral_indicator_sub_sq_mul_log_inv_le`: the same with a fixed bound for
  the small influences.
* `ProbabilityTheory.measureReal_symmDiff_le_two_mul_integral_sq`: rounding the average of the
  indicator of an event.
* `ProbabilityTheory.exists_card_le_mul_symmDiff_mul_log_le`,
  `ProbabilityTheory.exists_dependsOn_mul_symmDiff_mul_log_le`: Friedgut's junta theorem for finite
  product spaces.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problems 8.12
  and 8.13.
* E. Friedgut, *Boolean functions with low average sensitivity depend on few coordinates*,
  Combinatorica 18 (1998), 27–35.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 9.7.
-/

public section

open Finset Function MeasureTheory
open scoped symmDiff

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*} [∀ i, MeasurableSpace (T i)]
  [∀ i, MeasurableSingletonClass (T i)] [∀ i, Finite (T i)]
  (π : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (π i)]

/-- For an event, the `L¹` norm of the fluctuation in a coordinate is twice the influence. -/
theorem integral_abs_indicator_sub_integral_update (A : Set (∀ i, T i)) (i : ι) :
    ∫ x, |A.indicator (fun _ => (1 : ℝ)) x -
        ∫ t, A.indicator (fun _ => (1 : ℝ)) (update x i t) ∂π i| ∂Measure.pi π =
      2 * ∫ x, Var[fun t => A.indicator (fun _ => (1 : ℝ)) (update x i t); π i] ∂Measure.pi π := by
  rw [← integral_sub_coordAverage_sq]
  simp only [← coordAverage_apply]
  set f : (∀ i, T i) → ℝ := A.indicator fun _ => 1 with hf
  have hf01 (x : ∀ i, T i) : f x = 0 ∨ f x = 1 := by
    by_cases hx : x ∈ A <;> simp [hf, hx]
  have ha0 (x : ∀ i, T i) : 0 ≤ coordAverage π i f x := by
    rw [coordAverage_apply]
    exact integral_nonneg fun t => by rcases hf01 (update x i t) with h | h <;> simp [h]
  have ha1 (x : ∀ i, T i) : coordAverage π i f x ≤ 1 := by
    rw [coordAverage_apply]
    refine (integral_mono .of_finite (integrable_const 1) fun t => ?_).trans_eq (by simp)
    rcases hf01 (update x i t) with h | h <;> simp [h]
  have h := integral_coordAverage_mul π f (coordAverage_update π i f)
  have h0 := integral_coordAverage π i f
  have hdiff : ∫ x, (|f x - coordAverage π i f x| - 2 * (f x - coordAverage π i f x) ^ 2)
      ∂Measure.pi π = ∫ x, (coordAverage π i f x - f x + 2 * (f x * coordAverage π i f x -
        coordAverage π i f x * coordAverage π i f x)) ∂Measure.pi π := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    rcases hf01 x with hx | hx
    · simp only [hx, zero_sub, abs_neg, abs_of_nonneg (ha0 x)]
      ring
    · simp only [hx, abs_of_nonneg (sub_nonneg.2 (ha1 x))]
      ring
  simp only [integral_sub .of_finite .of_finite, integral_add .of_finite .of_finite,
    integral_const_mul, h, h0] at hdiff
  linarith

/-- The square of the logarithm is at most four times the square root. -/
private theorem log_sq_le_four_mul_sqrt {m : ℝ} (hm : 1 ≤ m) : Real.log m ^ 2 ≤ 4 * √m := by
  have hm0 : 0 ≤ m := by linarith
  have hz : 0 < √(√m) := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by linarith))
  have h1 : Real.log m = 4 * Real.log √(√m) := by
    rw [Real.log_sqrt (Real.sqrt_nonneg m), Real.log_sqrt hm0]
    ring
  have h2 := Real.log_le_sub_one_of_pos (half_pos hz)
  rw [Real.log_div hz.ne' two_ne_zero] at h2
  have h3 : Real.log m ≤ 2 * √(√m) := by
    linarith [Real.log_le_sub_one_of_pos (zero_lt_two (α := ℝ))]
  calc Real.log m ^ 2 ≤ (2 * √(√m)) ^ 2 := pow_le_pow_left₀ (Real.log_nonneg hm) h3 2
    _ = 4 * √m := by rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg m)]; norm_num

/-- The elementary part of the logarithmic gain. -/
private theorem mul_mul_log_le_of_mul_log_le {α V m a : ℝ} (hα : 0 ≤ α) (hα2 : α ≤ 1 / 2)
    (hV0 : 0 ≤ V) (hV1 : V ≤ 1) (hm : 1 ≤ m) (ha : 0 ≤ a)
    (h : ∀ A, a < A → α * (V * Real.log (V / (4 * A ^ 2 / m))) ≤ A) :
    α * V * Real.log m ≤ 2 * a := by
  suffices h' : ∀ A, a < A → α * V * Real.log m / 2 ≤ A by
    linarith [le_of_forall_gt_imp_ge_of_dense h']
  intro A haA
  have hA := ha.trans_lt haA
  replace h := h A haA
  by_contra! hlt
  rw [lt_div_iff₀' two_pos] at hlt
  have hm0 : 0 < m := by linarith
  have hL : 0 ≤ Real.log m := Real.log_nonneg hm
  have hs : 0 < √m := Real.sqrt_pos.2 hm0
  have hVpos : 0 < V := hV0.lt_of_ne fun h0 => by
    rw [← h0, mul_zero, zero_mul] at hlt
    linarith
  have h1 : 4 * A ^ 2 ≤ V * √m := by
    have h2 : 2 * A ≤ V * (Real.log m / 2) := by
      refine hlt.le.trans ?_
      linear_combination mul_le_mul_of_nonneg_right hα2 (mul_nonneg hV0 hL)
    calc 4 * A ^ 2 = (2 * A) ^ 2 := by ring
      _ ≤ (V * (Real.log m / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = V * (V * (Real.log m ^ 2 / 4)) := by ring
      _ ≤ V * (1 * √m) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hV1 ?_ (by positivity) zero_le_one) hV0
          linarith [log_sq_le_four_mul_sqrt hm]
      _ = V * √m := by rw [one_mul]
  have h3 : √m ≤ V / (4 * A ^ 2 / m) := by
    rw [le_div_iff₀ (by positivity), mul_div_assoc', div_le_iff₀ hm0]
    calc √m * (4 * A ^ 2) ≤ √m * (V * √m) := mul_le_mul_of_nonneg_left h1 hs.le
      _ = V * (√m * √m) := by ring
      _ = V * m := by rw [Real.mul_self_sqrt hm0.le]
  have h4 := Real.log_le_log hs h3
  rw [Real.log_sqrt hm0.le] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hα hV0)
  linarith

/-- A bound for `x log x` gives a bound for `x`. -/
private theorem mul_log_le_two_mul_of_mul_log_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (h : x * Real.log x ≤ y) : x * Real.log y ≤ 2 * y := by
  have hs : 0 < √y := Real.sqrt_pos.2 hy
  have hlog : Real.log y = 2 * Real.log √y := by
    rw [Real.log_sqrt hy.le]
    ring
  rcases le_total x √y with hxy | hxy
  · rcases le_total (Real.log y) 0 with h0 | h0
    · exact (mul_nonpos_of_nonneg_of_nonpos hx h0).trans (by positivity)
    · calc x * Real.log y ≤ √y * (2 * √y) := by
            refine mul_le_mul hxy ?_ h0 hs.le
            linarith [Real.log_le_self hs.le]
        _ = 2 * y := by
            rw [mul_left_comm, Real.mul_self_sqrt hy.le]
  · have h1 := mul_le_mul_of_nonneg_left (Real.log_le_log hs hxy) hx
    rw [hlog]
    linarith

/-- Only trivial factors satisfy the logarithmic Sobolev inequality with a constant above
`1 / 2`. -/
private theorem variance_eq_zero_of_half_lt {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Finite Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 1 / 2 < α) (h : ∀ g : Ω → ℝ, α * μ.entropy (fun x => g x ^ 2) ≤ Var[g; μ]) (g : Ω → ℝ) :
    Var[g; μ] = 0 := by
  have := Fintype.ofFinite Ω
  have h2 := (Kernel.const Ω μ).two_mul_mul_variance_le_dirichletForm_of_entropy_sq_le
    μ (c := α) (fun u _ => by rw [Kernel.dirichletForm_const_kernel]; exact h u) g
  rw [Kernel.dirichletForm_const_kernel] at h2
  refine le_antisymm ?_ (variance_nonneg _ _)
  nlinarith [variance_nonneg g μ]

/-- **The logarithmic gain from many small influences**: if the influences of the coordinates in `s`
are at most `a / m` and `a` is at least the sum of all influences, then the mean square distance `V`
of the indicator of `A` to its average over the coordinates in `s` satisfies `α V log m ≤ 2 a`. -/
theorem mul_integral_indicator_sub_sq_mul_log_le {α : ℝ} (hα : 0 ≤ α)
    (h : ∀ i (g : T i → ℝ), α * (π i).entropy (fun x => g x ^ 2) ≤ Var[g; π i])
    (A : Set (∀ i, T i)) {s : Finset ι} {m a : ℝ} (hm : 1 ≤ m)
    (ha : ∑ i, ∫ x, Var[fun t => A.indicator (fun _ => (1 : ℝ)) (update x i t); π i]
      ∂Measure.pi π ≤ a)
    (hs : ∀ i ∈ s, m * ∫ x, Var[fun t => A.indicator (fun _ => (1 : ℝ)) (update x i t); π i]
      ∂Measure.pi π ≤ a) :
    α * (∫ x, (A.indicator (fun _ => (1 : ℝ)) x -
      ∫ y, A.indicator (fun _ => (1 : ℝ)) (s.piecewise y x) ∂Measure.pi π) ^ 2 ∂Measure.pi π) *
        Real.log m ≤ 2 * a := by
  set f : (∀ i, T i) → ℝ := A.indicator fun _ => 1 with hf
  set v : ι → ℝ := fun i => ∫ x, Var[fun t => f (update x i t); π i] ∂Measure.pi π with hv
  set V := ∫ x, (f x - ∫ y, f (s.piecewise y x) ∂Measure.pi π) ^ 2 ∂Measure.pi π with hV
  have hv0 (i : ι) : 0 ≤ v i := integral_nonneg fun x => variance_nonneg _ _
  have ha0 : 0 ≤ a := (sum_nonneg fun i _ => hv0 i).trans ha
  have hV0 : 0 ≤ V := integral_nonneg fun x => sq_nonneg _
  have hV1 : V ≤ 1 := by
    rw [hV, integral_sub_integral_piecewise_sq]
    refine (sub_le_self _ (integral_nonneg fun x => sq_nonneg _)).trans ?_
    refine (integral_mono .of_finite (integrable_const 1) fun x => ?_).trans_eq (by simp)
    by_cases hx : x ∈ A <;> simp [hf, hx]
  have hm0 : 0 < m := by linarith
  -- the logarithmic Sobolev constant is at most `1 / 2` unless the factors are trivial
  wlog hα2 : α ≤ 1 / 2 generalizing α a
  · have h0 (i : ι) : v i = 0 := by
      simp [hv, variance_eq_zero_of_half_lt (not_le.1 hα2) (h i)]
    have hle : 1 / 2 * V * Real.log m ≤ 2 * 0 :=
      this one_half_pos.le (fun i g => (mul_le_mul_of_nonneg_right (not_le.1 hα2).le
        ((π i).entropy_nonneg (.of_forall fun x => sq_nonneg (g x)) .of_finite
          .of_finite)).trans (h i g))
        (fun i _ => (mul_eq_zero_of_right m (h0 i)).le) (sum_eq_zero fun i _ => h0 i).le le_rfl
          le_rfl
    have h1 : V * Real.log m ≤ 0 := by linarith
    rw [mul_assoc]
    exact (mul_nonpos_of_nonneg_of_nonpos hα h1).trans (by linarith)
  refine mul_mul_log_le_of_mul_log_le hα hα2 hV0 hV1 hm ha0 fun c hc => ?_
  have hb : ∑ i ∈ s, (∫ x, |f x - ∫ t, f (update x i t) ∂π i| ∂Measure.pi π) ^ 2 ≤
      4 * c ^ 2 / m := by
    simp only [hf, integral_abs_indicator_sub_integral_update]
    calc ∑ i ∈ s, (2 * v i) ^ 2 ≤ ∑ i ∈ s, 4 * (c / m) * v i := by
          refine sum_le_sum fun i hi => ?_
          have h1 : v i ≤ c / m := (le_div_iff₀' hm0).2 ((hs i hi).trans hc.le)
          linear_combination 4 * mul_le_mul_of_nonneg_right h1 (hv0 i)
      _ ≤ 4 * (c / m) * c := by
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by have := ha0.trans hc.le; positivity)
          exact ((sum_le_univ_sum_of_nonneg hv0).trans ha).trans hc.le
      _ = 4 * c ^ 2 / m := by ring
  refine (mul_integral_sq_mul_log_le_sum_integral_sq π hα h f hb).trans (le_trans ?_ hc.le)
  simpa only [← coordAverage_apply, integral_sub_coordAverage_sq] using ha

/-- **The logarithmic gain from small influences**: if the influences of the coordinates in `s` are
at most `ε` and the sum of all influences is at most `a`, then the mean square distance `V` of the
indicator of `A` to its average over the coordinates in `s` satisfies
`α V log (1 / (4 α ε)) ≤ 2 a`. -/
theorem mul_integral_indicator_sub_sq_mul_log_inv_le {α : ℝ} (hα : 0 < α)
    (h : ∀ i (g : T i → ℝ), α * (π i).entropy (fun x => g x ^ 2) ≤ Var[g; π i])
    (A : Set (∀ i, T i)) {s : Finset ι} {ε a : ℝ} (hε : 0 < ε)
    (ha : ∑ i, ∫ x, Var[fun t => A.indicator (fun _ => (1 : ℝ)) (update x i t); π i]
      ∂Measure.pi π ≤ a)
    (hs : ∀ i ∈ s, ∫ x, Var[fun t => A.indicator (fun _ => (1 : ℝ)) (update x i t); π i]
      ∂Measure.pi π ≤ ε) :
    α * (∫ x, (A.indicator (fun _ => (1 : ℝ)) x -
      ∫ y, A.indicator (fun _ => (1 : ℝ)) (s.piecewise y x) ∂Measure.pi π) ^ 2 ∂Measure.pi π) *
        Real.log (1 / (4 * α * ε)) ≤ 2 * a := by
  set f : (∀ i, T i) → ℝ := A.indicator fun _ => 1 with hf
  set v : ι → ℝ := fun i => ∫ x, Var[fun t => f (update x i t); π i] ∂Measure.pi π with hv
  set V := ∫ x, (f x - ∫ y, f (s.piecewise y x) ∂Measure.pi π) ^ 2 ∂Measure.pi π with hV
  have hv0 (i : ι) : 0 ≤ v i := integral_nonneg fun x => variance_nonneg _ _
  have ha0 : 0 ≤ a := (sum_nonneg fun i _ => hv0 i).trans ha
  have hV0 : 0 ≤ V := integral_nonneg fun x => sq_nonneg _
  suffices h' : ∀ c, a < c → α * V * Real.log (1 / (4 * α * ε)) / 2 ≤ c by
    linarith [le_of_forall_gt_imp_ge_of_dense h']
  intro c hc
  have hc0 : 0 < c := ha0.trans_lt hc
  have hb : ∑ i ∈ s, (∫ x, |f x - ∫ t, f (update x i t) ∂π i| ∂Measure.pi π) ^ 2 ≤ 4 * ε * c := by
    simp only [hf, integral_abs_indicator_sub_integral_update]
    calc ∑ i ∈ s, (2 * v i) ^ 2 ≤ ∑ i ∈ s, 4 * ε * v i := by
          refine sum_le_sum fun i hi => ?_
          linear_combination 4 * mul_le_mul_of_nonneg_right (hs i hi) (hv0 i)
      _ ≤ 4 * ε * c := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left
            (((sum_le_univ_sum_of_nonneg hv0).trans ha).trans hc.le) (by positivity)
  have key : α * (V * Real.log (V / (4 * ε * c))) ≤ c := by
    refine (mul_integral_sq_mul_log_le_sum_integral_sq π hα.le h f hb).trans (le_trans ?_ hc.le)
    simpa only [← coordAverage_apply, integral_sub_coordAverage_sq] using ha
  have h1 := mul_log_le_two_mul_of_mul_log_le (x := V / (4 * ε * c)) (y := 1 / (4 * α * ε))
    (by positivity) (by positivity) (by
      rw [le_div_iff₀ (by positivity)]
      calc V / (4 * ε * c) * Real.log (V / (4 * ε * c)) * (4 * α * ε) =
          α * (V * Real.log (V / (4 * ε * c))) / c := by field_simp
        _ ≤ 1 := (div_le_one hc0).2 key)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * α * ε * c)
  calc α * V * Real.log (1 / (4 * α * ε)) / 2 =
      2 * α * ε * c * (V / (4 * ε * c) * Real.log (1 / (4 * α * ε))) := by
        field_simp
        ring
    _ ≤ 2 * α * ε * c * (2 * (1 / (4 * α * ε))) := h2
    _ = c := by
        field_simp
        ring

/-- **Rounding the average**: let `h` be the average of the indicator of `A` over the coordinates
in `s`. The event `{1 / 2 ≤ h}` approximates `A` up to twice the mean square distance from `h` to
the indicator (van Handel, Problem 8.13(a), with the constant `2` instead of `4`). -/
theorem measureReal_symmDiff_le_two_mul_integral_sq (A : Set (∀ i, T i)) (s : Finset ι) :
    (Measure.pi π).real (A ∆ {x | 1 / 2 ≤
        ∫ y, A.indicator (fun _ => (1 : ℝ)) (s.piecewise y x) ∂Measure.pi π}) ≤
      2 * ∫ x, (A.indicator (fun _ => (1 : ℝ)) x -
        ∫ y, A.indicator (fun _ => (1 : ℝ)) (s.piecewise y x) ∂Measure.pi π) ^ 2
          ∂Measure.pi π := by
  set f : (∀ i, T i) → ℝ := A.indicator fun _ => 1 with hf
  set h : (∀ i, T i) → ℝ := fun x => ∫ y, f (s.piecewise y x) ∂Measure.pi π with hh
  set B : Set (∀ i, T i) := {x | 1 / 2 ≤ h x} with hB
  have hhs (i : ι) (hi : i ∈ s) (x : ∀ i, T i) (t : T i) : h (update x i t) = h x :=
    integral_piecewise_update π hi f x t
  have hh0 (x : ∀ i, T i) : 0 ≤ h x :=
    integral_nonneg fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hh1 (x : ∀ i, T i) : h x ≤ 1 :=
    (integral_mono .of_finite (integrable_const 1) fun y =>
      Set.indicator_le_self' (fun _ _ => zero_le_one) _).trans_eq (by simp)
  -- the average has the same inner product as `f` with functions of the other coordinates
  have hw (w : (∀ i, T i) → ℝ) (hw : ∀ i ∈ s, ∀ x t, w (update x i t) = w x) :
      ∫ x, h x * w x ∂Measure.pi π = ∫ x in A, w x ∂Measure.pi π := by
    rw [hh, integral_integral_piecewise_mul π s f hw,
      ← integral_indicator (Set.toFinite A).measurableSet]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ A <;> simp [hf, hx]
  refine measureReal_symmDiff_half_le_two_mul_integral_sq (Set.toFinite A).measurableSet
    .of_discrete (Set.toFinite _).measurableSet (.of_forall hh0) (.of_forall hh1) ?_ ?_ ?_
  · simpa using hw 1 fun _ _ _ _ => rfl
  · simpa only [← sq] using hw h hhs
  · have h1 := hw (B.indicator fun _ => 1) fun i hi x t => by
      simp only [Set.indicator, hB, Set.mem_ofPred_eq, hhs i hi]
    rw [setIntegral_indicator (Set.toFinite B).measurableSet, setIntegral_const, smul_eq_mul,
      mul_one] at h1
    rw [← h1, ← integral_indicator (Set.toFinite B).measurableSet]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ B <;> simp [hx]

omit [∀ i, MeasurableSingletonClass (T i)] [∀ i, Finite (T i)]
  [∀ i, IsProbabilityMeasure (π i)] in
/-- The rounded average over the coordinates outside `J` depends on the coordinates in `J` only. -/
theorem dependsOn_half_le_integral_piecewise_compl (f : (∀ i, T i) → ℝ) (J : Finset ι) :
    DependsOn (· ∈ {x | 1 / 2 ≤ ∫ y, f (Jᶜ.piecewise y x) ∂Measure.pi π}) (J : Set ι) := by
  intro x y hxy
  have hc (z : ∀ i, T i) : Jᶜ.piecewise z x = Jᶜ.piecewise z y := by
    refine funext fun i => ?_
    by_cases hi : i ∈ J
    · simpa [Finset.piecewise, hi] using hxy i hi
    · simp [Finset.piecewise, hi]
  simp only [Set.mem_ofPred_eq, hc]

/-- The rounded average of the indicator of an increasing event is an increasing event. -/
theorem _root_.IsUpperSet.half_le_integral_piecewise [∀ i, Preorder (T i)] {A : Set (∀ i, T i)}
    (hA : IsUpperSet A) (s : Finset ι) :
    IsUpperSet {x | 1 / 2 ≤ ∫ y, A.indicator (fun _ => (1 : ℝ)) (s.piecewise y x)
      ∂Measure.pi π} := by
  refine fun x x' hx h => le_trans (α := ℝ) h (integral_mono .of_finite .of_finite fun y => ?_)
  have hle : s.piecewise y x ≤ s.piecewise y x' := fun i => by
    by_cases hi : i ∈ s
    · simp [Finset.piecewise, hi]
    · simpa [Finset.piecewise, hi] using hx i
  by_cases hy : s.piecewise y x ∈ A
  · simp [hy, hA hle hy]
  · simpa [hy] using Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- **Friedgut's junta theorem** for finite product spaces (van Handel, Problem 8.13(d)): if every
factor satisfies the logarithmic Sobolev inequality with constant `α`, then for every event `A` and
every `k` there is a set `J` of at most `k` coordinates such that the event `B` on which the average
of the indicator of `A` over the other coordinates is at least `1 / 2` satisfies
`α ℙ(A ∆ B) log k ≤ 4 ∑ v i`, where `v i` is the influence of the coordinate `i` on `A`. -/
theorem exists_card_le_mul_symmDiff_mul_log_le {α : ℝ} (hα : 0 ≤ α)
    (h : ∀ i (g : T i → ℝ), α * (π i).entropy (fun x => g x ^ 2) ≤ Var[g; π i])
    (A : Set (∀ i, T i)) (k : ℕ) :
    ∃ J : Finset ι, #J ≤ k ∧
      α * (Measure.pi π).real (A ∆ {x | 1 / 2 ≤
          ∫ y, A.indicator (fun _ => (1 : ℝ)) (Jᶜ.piecewise y x) ∂Measure.pi π}) * Real.log k ≤
        4 * ∑ i, ∫ x, Var[fun t => A.indicator (fun _ => (1 : ℝ)) (update x i t); π i]
          ∂Measure.pi π := by
  set v : ι → ℝ := fun i =>
    ∫ x, Var[fun t => A.indicator (fun _ => (1 : ℝ)) (update x i t); π i] ∂Measure.pi π with hv
  have hv0 (i : ι) : 0 ≤ v i := integral_nonneg fun x => variance_nonneg _ _
  -- `J` contains the coordinates whose influence is more than the part `1 / k` of the sum
  obtain ⟨J, hJ, hJv⟩ : ∃ J : Finset ι, #J ≤ k ∧ ∀ i ∉ J, k * v i ≤ ∑ j, v j := by
    refine ⟨univ.filter fun i => ∑ j, v j < k * v i, ?_, fun i hi => by simpa using hi⟩
    by_contra! hlt
    obtain ⟨i, hi⟩ := card_pos.1 (k.zero_le.trans_lt hlt)
    have hsum : 0 ≤ ∑ j, v j := sum_nonneg fun j _ => hv0 j
    have h1 : #{i | ∑ j, v j < k * v i} • ∑ j, v j < ∑ i with ∑ j, v j < k * v i, k * v i := by
      rw [← sum_const]
      exact sum_lt_sum_of_nonempty ⟨i, hi⟩ fun j hj => (mem_filter.1 hj).2
    have h2 : ∑ i with ∑ j, v j < k * v i, k * v i ≤ k * ∑ j, v j := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg hv0) (Nat.cast_nonneg k)
    rw [nsmul_eq_mul] at h1
    exact absurd (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hlt.le) hsum) (h1.trans_le h2).not_ge
  refine ⟨J, hJ, (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (measureReal_symmDiff_le_two_mul_integral_sq π A Jᶜ) hα)
    (Real.log_natCast_nonneg k)).trans ?_⟩
  rcases k.eq_zero_or_pos with rfl | hk
  · simpa using sum_nonneg fun i _ => hv0 i
  have := mul_integral_indicator_sub_sq_mul_log_le π hα h A (s := Jᶜ) (Nat.one_le_cast.2 hk)
    le_rfl fun i hi => hJv i (mem_compl.1 hi)
  linarith

/-- **Friedgut's junta theorem** for finite product spaces (van Handel, Problem 8.13(d)): if every
factor satisfies the logarithmic Sobolev inequality with constant `α`, then for every event `A` and
every `k` there is an event `B` which depends on at most `k` coordinates such that
`α ℙ(A ∆ B) log k ≤ 4 ∑ v i`, where `v i` is the influence of the coordinate `i` on `A`. -/
theorem exists_dependsOn_mul_symmDiff_mul_log_le {α : ℝ} (hα : 0 ≤ α)
    (h : ∀ i (g : T i → ℝ), α * (π i).entropy (fun x => g x ^ 2) ≤ Var[g; π i])
    (A : Set (∀ i, T i)) (k : ℕ) :
    ∃ (J : Finset ι) (B : Set (∀ i, T i)), #J ≤ k ∧ DependsOn (· ∈ B) (J : Set ι) ∧
      α * (Measure.pi π).real (A ∆ B) * Real.log k ≤
        4 * ∑ i, ∫ x, Var[fun t => A.indicator (fun _ => (1 : ℝ)) (update x i t); π i]
          ∂Measure.pi π :=
  let ⟨J, hJ, hA⟩ := exists_card_le_mul_symmDiff_mul_log_le π hα h A k
  ⟨J, _, hJ, dependsOn_half_le_integral_piecewise_compl π _ J, hA⟩

end ProbabilityTheory
