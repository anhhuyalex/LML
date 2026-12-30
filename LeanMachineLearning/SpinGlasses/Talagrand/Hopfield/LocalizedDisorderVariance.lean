/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.EfronStein
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.GramKernel
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizedGibbs
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The disorder fluctuations of the localized Gibbs averages

Let the rows `r (ω i)`, `i ∈ ι`, be independent copies of a random vector with
`𝔼 exp ⟪r, u⟫ ≤ exp (‖u‖ + ‖u‖ ^ 2 / 2)`, and let `⟨·⟩` be the average for the localized Gibbs
measure of these rows on a compact convex set `B` (`localizedGibbs`). This file bounds the mean
square of the change of `⟨F⟩`, of `‖⟨T⟩‖²` and of `∑ j, ⟨tanh (β ⟪x j, z⟫ + h)⟩²` when one row is
removed.

The bounds need strong concavity of the exponent. The event for the row `i` is formulated with the
other rows only, so it is independent of the row `i`. It contains the event for all rows, because
the removal of a row keeps the margin of concavity. Outside this event the trivial bound by the
supremum on `B` is used. The averages are defined for every value of the rows, so nothing has to be
truncated.

If the margin is of order `N = card ι` and the exceptional event has an exponentially small
probability, each of these mean squares is of order `N⁻²` (after division by `N` for the sum over
the sites). The Efron--Stein inequality then gives variances of order `N⁻¹`.

## Main results

* `SpinGlasses.integral_sq_localizedGibbs_univ_sub_erase_le`: the average of a Lipschitz function.
* `SpinGlasses.integral_sq_norm_sq_localizedGibbs_univ_sub_erase_le`: the squared norm of the
  average of a Lipschitz map.
* `SpinGlasses.integral_sq_sum_sq_tanh_localizedGibbs_sub_erase_le`: the sum over the sites of the
  squared averages of `tanh (β ⟪x j, z⟫ + h)`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Sections 10.5 and 10.7. The book
  proves such bounds with a smart path. Here the removal of one row and the Efron--Stein inequality
  are used.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SpinGlasses

variable {ι E X : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Finite X] [MeasurableSpace X]
  [MeasurableSingletonClass X] {ν : Measure X} [IsProbabilityMeasure ν] {r : X → E}
  {B : Set E} {β a h κ R : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E] in
/-- **The effect of one independent row on a good event.** Let `Φ s x` be a function of the rows
`x j`, `j ∈ s`, and let `p s x` be a condition on these rows which is inherited by the rows without
`i`. If `p` holds without the row `i`, the mean of `(Φ univ - Φ (univ.erase i))²` over the row `i`
is at most `c`. Then the full mean is at most `c + D² ℙ(¬ p univ)`, where `D` bounds the difference.
-/
private theorem integral_sq_sub_erase_le_of_forall_update {Φ : Finset ι → (ι → E) → ℝ}
    {p : Finset ι → (ι → E) → Prop} (i : ι)
    (hΦ : ∀ x y, (∀ j ∈ Finset.univ.erase i, x j = y j) →
      Φ (Finset.univ.erase i) x = Φ (Finset.univ.erase i) y)
    (hp : ∀ x y, (∀ j ∈ Finset.univ.erase i, x j = y j) →
      p (Finset.univ.erase i) x → p (Finset.univ.erase i) y)
    (hpi : ∀ x, p Finset.univ x → p (Finset.univ.erase i) x) {c D : ℝ} (hc : 0 ≤ c)
    (hle : ∀ x, p (Finset.univ.erase i) x →
      ∫ e, (Φ Finset.univ (Function.update x i (r e)) - Φ (Finset.univ.erase i) x) ^ 2 ∂ν ≤ c)
    (hD : ∀ x, |Φ Finset.univ x - Φ (Finset.univ.erase i) x| ≤ D) :
    ∫ ω, (Φ Finset.univ (fun j => r (ω j)) - Φ (Finset.univ.erase i) (fun j => r (ω j))) ^ 2
        ∂Measure.pi (fun _ : ι => ν) ≤
      c + D ^ 2 * (Measure.pi fun _ : ι => ν).real {ω | ¬ p Finset.univ fun j => r (ω j)} := by
  have hagree : ∀ (ω : ι → X) e, ∀ j ∈ Finset.univ.erase i,
      r (Function.update ω i e j) = r (ω j) := fun ω e j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  refine (integral_sq_sub_le_add_of_update (fun _ : ι => ν)
    (φ := fun ω => Φ Finset.univ fun j => r (ω j))
    (ψ := fun ω => Φ (Finset.univ.erase i) fun j => r (ω j))
    .of_discrete .of_discrete i (S := {ω | p (Finset.univ.erase i) fun j => r (ω j)})
    (Set.toFinite _).measurableSet
    (fun ω e => ⟨hp _ _ (hagree ω e), hp _ _ fun j hj => (hagree ω e j hj).symm⟩)
    (fun ω e => hΦ _ _ (hagree ω e)) hc (fun ω hω => ?_) (fun ω => hD _)).trans ?_
  · have hup : ∀ e, (fun j => r (Function.update ω i e j)) =
        Function.update (fun j => r (ω j)) i (r e) := fun e => Function.comp_update r ω i e
    simpa only [hup] using hle _ hω
  · have hsub : {ω : ι → X | p (Finset.univ.erase i) fun j => r (ω j)}ᶜ ⊆
        {ω | ¬ p Finset.univ fun j => r (ω j)} := fun ω hω h => hω (hpi _ h)
    gcongr
    exact measure_ne_top _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] [DecidableEq ι] in
/-- The concavity condition for the rows in `s` only sees these rows. -/
private theorem concaveOn_exponent_congr {s : Finset ι} {x y : ι → E}
    (hxy : ∀ j ∈ s, x j = y j)
    (hx : ConcaveOn ℝ B fun z =>
      ∑ j ∈ s, Real.log (Real.cosh (β * ⟪x j, z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2) :
    ConcaveOn ℝ B fun z =>
      ∑ j ∈ s, Real.log (Real.cosh (β * ⟪y j, z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2 := by
  convert hx using 2 with z
  exact congrArg (· - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2)
    (Finset.sum_congr rfl fun j hj => by rw [hxy j hj])

omit [Fintype ι] [DecidableEq ι] in
/-- The norm of a localized average is at most the supremum on the set. -/
theorem norm_integral_localizedGibbs_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (hB : IsCompact B) (hB0 : volume B ≠ 0) {T : E → H} {D : ℝ} (hD : ∀ z ∈ B, ‖T z‖ ≤ D)
    (s : Finset ι) (x : ι → E) : ‖∫ z, T z ∂localizedGibbs B β a h s x‖ ≤ D := by
  have := isProbabilityMeasure_localizedGibbs (β := β) (a := a) (h := h) (s := s) (x := x) hB hB0
  exact norm_integral_le_of_ae_norm_le
    ((ae_mem_localizedGibbs (β := β) (a := a) (h := h) (s := s) (x := x) hB).mono hD)

omit [Fintype ι] [DecidableEq ι] in
/-- The mean over random rows of a localized average is at most the supremum on the set. -/
theorem norm_integral_integral_localizedGibbs_le {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup H] [NormedSpace ℝ H] (hB : IsCompact B)
    (hB0 : volume B ≠ 0) {T : E → H} {D : ℝ} (hD : ∀ z ∈ B, ‖T z‖ ≤ D) (s : Finset ι)
    (x : Ω → ι → E) : ‖∫ ω, ∫ z, T z ∂localizedGibbs B β a h s (x ω) ∂P‖ ≤ D := by
  have (ω : Ω) := isProbabilityMeasure_localizedGibbs (β := β) (a := a) (h := h) (s := s)
    (x := x ω) hB hB0
  exact norm_integral_integral_le_of_ae_norm_le P _ (fun _ => T)
    (.of_forall fun ω => (ae_mem_localizedGibbs hB).mono hD)

/-- **The effect of one row on the average of a Lipschitz function.** Let `F` be `A`-Lipschitz on
`B` with `|F| ≤ D` there. The mean square of the change of `⟨F⟩` when the row `i` is removed is at
most `(32 A / κ)² rowMomentBound β h R` plus `(2 D)²` times the probability that the exponent plus
`κ ‖z‖²` is not concave on `B`. -/
theorem integral_sq_localizedGibbs_univ_sub_erase_le
    (hr : ∀ u, ∫ e, Real.exp ⟪r e, u⟫ ∂ν ≤ Real.exp (‖u‖ + ‖u‖ ^ 2 / 2))
    (hB : IsCompact B) (hB0 : volume B ≠ 0) (hBR : ∀ z ∈ B, ‖z‖ ≤ R) (hκ : 0 < κ)
    {F : E → ℝ} (hF : Continuous F) {A D : ℝ} (hA : 0 ≤ A)
    (hlip : ∀ y ∈ B, ∀ z ∈ B, |F y - F z| ≤ A * ‖y - z‖) (hD : ∀ z ∈ B, |F z| ≤ D) (i : ι) :
    ∫ ω, (∫ z, F z ∂localizedGibbs B β a h Finset.univ (fun j => r (ω j)) -
        ∫ z, F z ∂localizedGibbs B β a h (Finset.univ.erase i) (fun j => r (ω j))) ^ 2
        ∂Measure.pi (fun _ : ι => ν) ≤
      (32 * A / κ) ^ 2 * rowMomentBound β h R +
        (2 * D) ^ 2 * (Measure.pi fun _ : ι => ν).real {ω | ¬ ConcaveOn ℝ B fun z =>
          ∑ j, Real.log (Real.cosh (β * ⟪r (ω j), z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2} := by
  refine integral_sq_sub_erase_le_of_forall_update
    (Φ := fun s x => ∫ z, F z ∂localizedGibbs B β a h s x)
    (p := fun s x => ConcaveOn ℝ B fun z =>
      ∑ j ∈ s, Real.log (Real.cosh (β * ⟪x j, z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2) i
    (fun x y hxy => by simp only [localizedGibbs_congr hxy])
    (fun x y hxy => concaveOn_exponent_congr hxy)
    (fun x => concaveOn_localizedGibbs_exponent_mono (Finset.erase_subset _ _))
    (mul_nonneg (sq_nonneg _) (rowMomentBound_pos β h R).le) (fun x hx => ?_) fun x => ?_
  · exact integral_sq_localizedGibbs_sub_erase_le hr hB hB0 hBR (Finset.mem_univ i) hκ hx hF hA hlip
  · have hbd : ∀ s : Finset ι, |∫ z, F z ∂localizedGibbs B β a h s x| ≤ D := fun s =>
      (Real.norm_eq_abs _).symm.trans_le (norm_integral_localizedGibbs_le hB hB0 hD s x)
    calc |∫ z, F z ∂localizedGibbs B β a h Finset.univ x -
          ∫ z, F z ∂localizedGibbs B β a h (Finset.univ.erase i) x|
        ≤ |∫ z, F z ∂localizedGibbs B β a h Finset.univ x| +
          |∫ z, F z ∂localizedGibbs B β a h (Finset.univ.erase i) x| := abs_sub _ _
      _ ≤ D + D := add_le_add (hbd _) (hbd _)
      _ = 2 * D := by ring

/-- **The effect of one row on the squared norm of the average of a Lipschitz map.** Let `T` be
`A`-Lipschitz on `B` with `‖T‖ ≤ D` there. The mean square of the change of `‖⟨T⟩‖²` when the row
`i` is removed is at most `(32 / κ)² (8 A² D² + 2 A⁴) rowMomentBound β h R` plus `D⁴` times the
probability that the exponent plus `κ ‖z‖²` is not concave on `B`. -/
theorem integral_sq_norm_sq_localizedGibbs_univ_sub_erase_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (hr : ∀ u, ∫ e, Real.exp ⟪r e, u⟫ ∂ν ≤ Real.exp (‖u‖ + ‖u‖ ^ 2 / 2))
    (hB : IsCompact B) (hB0 : volume B ≠ 0) (hBR : ∀ z ∈ B, ‖z‖ ≤ R) (hκ : 0 < κ)
    {T : E → H} (hT : Continuous T) {A D : ℝ} (hA : 0 ≤ A)
    (hlip : ∀ y ∈ B, ∀ z ∈ B, ‖T y - T z‖ ≤ A * ‖y - z‖) (hD : ∀ z ∈ B, ‖T z‖ ≤ D) (i : ι) :
    ∫ ω, (‖∫ z, T z ∂localizedGibbs B β a h Finset.univ (fun j => r (ω j))‖ ^ 2 -
        ‖∫ z, T z ∂localizedGibbs B β a h (Finset.univ.erase i) (fun j => r (ω j))‖ ^ 2) ^ 2
        ∂Measure.pi (fun _ : ι => ν) ≤
      (32 / κ) ^ 2 * (8 * A ^ 2 * D ^ 2 + 2 * A ^ 4) * rowMomentBound β h R +
        (D ^ 2) ^ 2 * (Measure.pi fun _ : ι => ν).real {ω | ¬ ConcaveOn ℝ B fun z =>
          ∑ j, Real.log (Real.cosh (β * ⟪r (ω j), z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2} := by
  refine integral_sq_sub_erase_le_of_forall_update
    (Φ := fun s x => ‖∫ z, T z ∂localizedGibbs B β a h s x‖ ^ 2)
    (p := fun s x => ConcaveOn ℝ B fun z =>
      ∑ j ∈ s, Real.log (Real.cosh (β * ⟪x j, z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2) i
    (fun x y hxy => by simp only [localizedGibbs_congr hxy])
    (fun x y hxy => concaveOn_exponent_congr hxy)
    (fun x => concaveOn_localizedGibbs_exponent_mono (Finset.erase_subset _ _))
    (mul_nonneg (by positivity) (rowMomentBound_pos β h R).le) (fun x hx => ?_) fun x => ?_
  · exact integral_sq_norm_sq_localizedGibbs_sub_erase_le hr hB hB0 hBR (Finset.mem_univ i) hκ hx hT
      hA hlip hD
  · have hbd : ∀ s : Finset ι, ‖∫ z, T z ∂localizedGibbs B β a h s x‖ ^ 2 ≤ D ^ 2 := fun s =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_integral_localizedGibbs_le hB hB0 hD s x) 2
    exact abs_sub_le_of_nonneg_of_le (sq_nonneg _) (hbd _) (sq_nonneg _) (hbd _)

/-- The vector `(tanh (β ⟪x j, z⟫ + h))` of the mean spins at the field `z`, with the entries
outside `s` replaced by zero. -/
@[expose] noncomputable def tanhVector (β h : ℝ) (s : Finset ι) (x : ι → E) (z : E) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun j => if j ∈ s then Real.tanh (β * ⟪x j, z⟫ + h) else 0

omit [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The entries of `tanhVector`. -/
@[simp]
theorem tanhVector_apply (β h : ℝ) (s : Finset ι) (x : ι → E) (z : E) (j : ι) :
    tanhVector β h s x z j = if j ∈ s then Real.tanh (β * ⟪x j, z⟫ + h) else 0 := rfl

omit [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The map `tanhVector` is continuous. -/
theorem continuous_tanhVector {s : Finset ι} {x : ι → E} : Continuous (tanhVector β h s x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  by_cases hj : j ∈ s
  · simp only [hj, ite_true]
    exact Real.continuous_tanh.comp (by fun_prop)
  · simp only [hj, ite_false]
    exact continuous_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The norm of `tanhVector` is at most `√N`. -/
theorem norm_tanhVector_le {s : Finset ι} {x : ι → E} (z : E) :
    ‖tanhVector β h s x z‖ ≤ √(Fintype.card ι) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc _ ≤ ∑ _j : ι, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
        by_cases hj : j ∈ s <;> simp [hj, (Real.abs_tanh_lt_one _).le]
    _ = _ := by simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The quadratic form of the rows controls the Lipschitz constant of `tanhVector`. -/
theorem norm_tanhVector_sub_le {s : Finset ι} {x : ι → E} {Λ : ℝ}
    (hx : ∀ v, ∑ j ∈ s, ⟪x j, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2) (y z : E) :
    ‖tanhVector β h s x y - tanhVector β h s x z‖ ≤ √(β ^ 2 * Λ) * ‖y - z‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  calc ‖tanhVector β h s x y - tanhVector β h s x z‖ ^ 2
      = ∑ j ∈ s, (Real.tanh (β * ⟪x j, y⟫ + h) - Real.tanh (β * ⟪x j, z⟫ + h)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_subset (Finset.subset_univ s)
          fun j _ hj => by simp [hj]]
        exact Finset.sum_congr rfl fun j hj => by simp [hj]
    _ ≤ ∑ j ∈ s, β ^ 2 * ⟪x j, y - z⟫ ^ 2 := Finset.sum_le_sum fun j _ => by
        rw [← mul_pow, sq_le_sq]
        have := Real.lipschitzWith_tanh.dist_le_mul (β * ⟪x j, y⟫ + h) (β * ⟪x j, z⟫ + h)
        rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at this
        rwa [add_sub_add_right_eq_sub, ← mul_sub, ← inner_sub_right] at this
    _ ≤ (β ^ 2 * Λ) * ‖y - z‖ ^ 2 := by
        rw [← Finset.mul_sum, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hx _) (sq_nonneg _)
    _ ≤ (√(β ^ 2 * Λ) * ‖y - z‖) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (Real.sq_sqrt'.symm ▸ le_max_left _ _) (sq_nonneg _)

/-- The squared norm of the average of `tanhVector` is the sum of the squared averages. -/
theorem norm_sq_integral_tanhVector (hB : IsCompact B) (hB0 : volume B ≠ 0)
    {s t : Finset ι} {x y : ι → E} :
    ‖∫ z, tanhVector β h s x z ∂localizedGibbs B β a h t y‖ ^ 2 =
      ∑ j ∈ s, (∫ z, Real.tanh (β * ⟪x j, z⟫ + h) ∂localizedGibbs B β a h t y) ^ 2 := by
  have hint := memLp_one_iff_integrable.1
    (memLp_localizedGibbs (β := β) (a := a) (h := h) (s := t) (x := y) hB hB0
      (continuous_tanhVector (β := β) (h := h) (s := s) (x := x)) 1)
  rw [norm_integral_sq_eq_sum_norm_sq hint, ← Finset.sum_subset (Finset.subset_univ s)
    fun j _ hj => by simp [hj]]
  exact Finset.sum_congr rfl fun j hj => by simp [hj]

/-- The mean over the row `i` in the proof of
`integral_sq_sum_sq_tanh_localizedGibbs_sub_erase_le`. -/
private theorem integral_sq_sum_sq_tanh_update_le
    (hr : ∀ u, ∫ e, Real.exp ⟪r e, u⟫ ∂ν ≤ Real.exp (‖u‖ + ‖u‖ ^ 2 / 2))
    (hB : IsCompact B) (hB0 : volume B ≠ 0) (hBR : ∀ z ∈ B, ‖z‖ ≤ R) (hκ : 0 < κ) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (i : ι) {x : ι → E}
    (hconc : ConcaveOn ℝ B fun z => ∑ j ∈ Finset.univ.erase i,
      Real.log (Real.cosh (β * ⟪x j, z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2)
    (hx : ∀ v, ∑ j ∈ Finset.univ.erase i, ⟪x j, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2) :
    ∫ e, (∑ j, (∫ z, Real.tanh (β * ⟪Function.update x i (r e) j, z⟫ + h)
          ∂localizedGibbs B β a h Finset.univ (Function.update x i (r e))) ^ 2 -
        ∑ j ∈ Finset.univ.erase i, (∫ z, Real.tanh (β * ⟪x j, z⟫ + h)
          ∂localizedGibbs B β a h (Finset.univ.erase i) x) ^ 2) ^ 2 ∂ν ≤
      2 * ((32 / κ) ^ 2 * (8 * (β ^ 2 * Λ) * Fintype.card ι + 2 * (β ^ 2 * Λ) ^ 2) *
          rowMomentBound β h R) + 2 := by
  have hmain := integral_sq_norm_sq_localizedGibbs_sub_erase_le (a := a) (h := h) hr hB hB0 hBR
    (Finset.mem_univ i) hκ hconc (continuous_tanhVector (β := β) (h := h)) (Real.sqrt_nonneg _)
    (fun y _ z _ => norm_tanhVector_sub_le hx y z) fun z _ => norm_tanhVector_le z
  simp only [norm_sq_integral_tanhVector hB hB0] at hmain
  rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by positivity),
    show √(β ^ 2 * Λ) ^ 4 = (√(β ^ 2 * Λ) ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity)] at hmain
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left hmain zero_le_two) 2)
  calc _ ≤ ∫ e, (2 * (∑ j ∈ Finset.univ.erase i, (∫ z, Real.tanh (β * ⟪x j, z⟫ + h)
            ∂localizedGibbs B β a h Finset.univ (Function.update x i (r e))) ^ 2 -
          ∑ j ∈ Finset.univ.erase i, (∫ z, Real.tanh (β * ⟪x j, z⟫ + h)
            ∂localizedGibbs B β a h (Finset.univ.erase i) x) ^ 2) ^ 2 + 2) ∂ν :=
        integral_mono .of_finite .of_finite fun e => ?_
    _ = _ := by rw [integral_add .of_finite .of_finite, integral_const_mul]; simp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_assoc,
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  have h1 : (∫ z, Real.tanh (β * ⟪Function.update x i (r e) i, z⟫ + h)
      ∂localizedGibbs B β a h Finset.univ (Function.update x i (r e))) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]
    exact (Real.norm_eq_abs _).symm.trans_le (norm_integral_localizedGibbs_le hB hB0
      (fun z _ => (Real.norm_eq_abs _).trans_le (Real.abs_tanh_lt_one _).le) _ _)
  refine (add_sq_le ..).trans ?_
  linarith [pow_le_one₀ (n := 2) (sq_nonneg _) h1]

/-- **The effect of one row on the overlap of the sites.** The mean square of the change of
`∑ j, ⟨tanh (β ⟪x j, z⟫ + h)⟩²`, when the site `i` is removed from the measure and from the sum, is
at most a constant which only depends on `β² Λ / κ` and `N / κ`, plus `N²` times the probability of
an exceptional event. On the complement of this event the exponent plus `κ ‖z‖²` is concave on `B`,
and the quadratic form `∑ j, ⟪x j, v⟫²` is at most `Λ ‖v‖²`. -/
theorem integral_sq_sum_sq_tanh_localizedGibbs_sub_erase_le
    (hr : ∀ u, ∫ e, Real.exp ⟪r e, u⟫ ∂ν ≤ Real.exp (‖u‖ + ‖u‖ ^ 2 / 2))
    (hB : IsCompact B) (hB0 : volume B ≠ 0) (hBR : ∀ z ∈ B, ‖z‖ ≤ R) (hκ : 0 < κ) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (i : ι) :
    ∫ ω, (∑ j, (∫ z, Real.tanh (β * ⟪r (ω j), z⟫ + h)
          ∂localizedGibbs B β a h Finset.univ (fun j => r (ω j))) ^ 2 -
        ∑ j ∈ Finset.univ.erase i, (∫ z, Real.tanh (β * ⟪r (ω j), z⟫ + h)
          ∂localizedGibbs B β a h (Finset.univ.erase i) (fun j => r (ω j))) ^ 2) ^ 2
        ∂Measure.pi (fun _ : ι => ν) ≤
      2 * ((32 / κ) ^ 2 * (8 * (β ^ 2 * Λ) * Fintype.card ι + 2 * (β ^ 2 * Λ) ^ 2) *
          rowMomentBound β h R) + 2 +
        (Fintype.card ι : ℝ) ^ 2 * (Measure.pi fun _ : ι => ν).real {ω | ¬ ((ConcaveOn ℝ B fun z =>
          ∑ j, Real.log (Real.cosh (β * ⟪r (ω j), z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2) ∧
          ∀ v, ∑ j, ⟪r (ω j), v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2)} := by
  refine integral_sq_sub_erase_le_of_forall_update
    (Φ := fun s x => ∑ j ∈ s, (∫ z, Real.tanh (β * ⟪x j, z⟫ + h) ∂localizedGibbs B β a h s x) ^ 2)
    (p := fun s x => (ConcaveOn ℝ B fun z =>
      ∑ j ∈ s, Real.log (Real.cosh (β * ⟪x j, z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2) ∧
      ∀ v, ∑ j ∈ s, ⟪x j, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2) i
    (fun x y hxy => ?_) (fun x y hxy hx => ⟨concaveOn_exponent_congr hxy hx.1, fun v => ?_⟩)
    (fun x hx => ⟨concaveOn_localizedGibbs_exponent_mono (Finset.erase_subset _ _) hx.1, fun v =>
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun _ _ _ => sq_nonneg _).trans (hx.2 v)⟩)
    (by have := rowMomentBound_pos β h R; positivity) (fun x hx => ?_) fun x => ?_
  · simp only [localizedGibbs_congr hxy]
    exact Finset.sum_congr rfl fun j hj => by rw [hxy j hj]
  · rw [Finset.sum_congr rfl fun j hj => by rw [← hxy j hj]]
    exact hx.2 v
  · exact integral_sq_sum_sq_tanh_update_le hr hB hB0 hBR hκ hΛ i hx.1 hx.2
  · have hbd : ∀ s : Finset ι, ∑ j ∈ s, (∫ z, Real.tanh (β * ⟪x j, z⟫ + h)
        ∂localizedGibbs B β a h s x) ^ 2 ≤ Fintype.card ι := fun s => by
      calc _ ≤ ∑ _j ∈ s, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
            rw [sq_le_one_iff_abs_le_one]
            refine (Real.norm_eq_abs _).symm.trans_le (norm_integral_localizedGibbs_le hB hB0
              (fun z _ => (Real.norm_eq_abs _).trans_le (Real.abs_tanh_lt_one _).le) _ _)
        _ ≤ Fintype.card ι := by simpa using Finset.card_le_univ s
    exact abs_sub_le_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hbd _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hbd _)

end SpinGlasses
