/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogCoshPressure
import LeanMachineLearning.ForMathlib.Probability.Concentration.ConvexDistance.Moments
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RestrictedPressure
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import Mathlib.Algebra.Order.Chebyshev
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PivotSignArray

/-!
# Lemma 4.5.1: disorder fluctuations of the restricted pressure

Talagrand, *Spin Glasses*, Section 4.5, Lemma 4.5.1, (4.134). With the pivot column `k₀` equal to
`1` and independent uniform signs elsewhere, the pressure
`φ = N⁻¹ log ∫_B exp (∑ i, log cosh (β ⟪η i, z⟫ + h i) + V₀ z) dz`
on a set `B ⊆ closedBall 0 R` is a convex, `β R N^{-1/2}`-Lipschitz function of the off-pivot
entries. The moment form of Talagrand's inequality for independent bounded variables
(`ProbabilityTheory.iIndepFun.integral_sub_integral_pow_le_of_quasiconvexOn`) then gives
`E (φ - E φ)^(2k) ≤ (256 β² R² k / N)^k`.

The Lean statement allows several replicas: `z` lives in any finite-dimensional space `E`, and the
energy is `∑ i, ∑ r, log cosh (β ⟪η i, π r z⟫ + h i)` for linear contractions `π r : E → ℝ^M`. The
Lipschitz constant is then `β |ρ| R N^{-1/2}`. Two replicas on `B × B` give the pressure of
(4.145).

The term `V₀` is any continuous function of `z` not depending on the disorder; in Section 4.5 it is
`-β N ‖z‖² / 2 + λ N f (z)` for the tilt `λ` and the observable `f` of (4.130), so the bound is
uniform in `λ` and `f`.

* `SpinGlasses.pivotRow_add_smul`, `SpinGlasses.sum_norm_pivotRow_sub_le`: the rows of the array
  are affine in the off-pivot entries, with total displacement at most `√N ‖X - Y‖`.
* `SpinGlasses.integral_restrictedPressure_sub_integral_pow_le`: Lemma 4.5.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace Nat

namespace SpinGlasses

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] in
/-- The row `i` of the array with pivot column `1` preserves convex combinations of the off-pivot
entries. -/
theorem pivotRow_add_smul (k₀ : κ) (i : ι) (X Y : EuclideanSpace ℝ {p : ι × κ // p.2 ≠ k₀})
    (p : ℝ) :
    (WithLp.toLp 2 fun k => if h : k = k₀ then (1 : ℝ) else (p • X + (1 - p) • Y) ⟨(i, k), h⟩ :
      EuclideanSpace ℝ κ) =
      p • (WithLp.toLp 2 fun k => if h : k = k₀ then (1 : ℝ) else X ⟨(i, k), h⟩ :
        EuclideanSpace ℝ κ) +
      (1 - p) • (WithLp.toLp 2 fun k => if h : k = k₀ then (1 : ℝ) else Y ⟨(i, k), h⟩ :
        EuclideanSpace ℝ κ) := by
  ext k
  by_cases hk : k = k₀
  · simp only [hk, dite_true, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · simp [hk]

/-- **The rows move by at most `√N ‖X - Y‖` in total:**
`∑ i, ‖row i X - row i Y‖ ≤ √N ‖X - Y‖` (Cauchy–Schwarz and `sum_norm_sq_offPivot_sub_eq`). -/
theorem sum_norm_pivotRow_sub_le (k₀ : κ) (X Y : EuclideanSpace ℝ {p : ι × κ // p.2 ≠ k₀}) :
    ∑ i, ‖(WithLp.toLp 2 fun k => if h : k = k₀ then (1 : ℝ) else X ⟨(i, k), h⟩ :
        EuclideanSpace ℝ κ) -
      (WithLp.toLp 2 fun k => if h : k = k₀ then (1 : ℝ) else Y ⟨(i, k), h⟩ :
        EuclideanSpace ℝ κ)‖ ≤ Real.sqrt (Fintype.card ι) * ‖X - Y‖ := by
  have hrow : ∀ i, (WithLp.toLp 2 fun k => if h : k = k₀ then (1 : ℝ) else X ⟨(i, k), h⟩ :
        EuclideanSpace ℝ κ) -
      (WithLp.toLp 2 fun k => if h : k = k₀ then (1 : ℝ) else Y ⟨(i, k), h⟩ :
        EuclideanSpace ℝ κ) =
      (WithLp.toLp 2 fun k => if h : k = k₀ then (0 : ℝ) else X ⟨(i, k), h⟩ - Y ⟨(i, k), h⟩ :
        EuclideanSpace ℝ κ) := fun i => by
    ext k
    by_cases hk : k = k₀ <;> simp [hk]
  simp only [hrow]
  have hsum := sum_norm_sq_offPivot_sub_eq k₀ X Y
  refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun i _ => norm_nonneg _) (by positivity)
    two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← hsum]
  exact sq_sum_le_card_mul_sum_sq

omit [Fintype ι] [Fintype κ] in
/-- For an array with the pivot column equal to `1`, the row built from the off-pivot entries is
the row of the array. -/
theorem pivotRow_offPivot (k₀ : κ) (a : ι × κ → ℤˣ) (ha : ∀ i, a (i, k₀) = 1) (i : ι) :
    (WithLp.toLp 2 fun k => if h : k = k₀ then (1 : ℝ) else
        (WithLp.toLp 2 fun q : {p : ι × κ // p.2 ≠ k₀} => ((a q.val : ℤ) : ℝ)) ⟨(i, k), h⟩ :
          EuclideanSpace ℝ κ) =
      (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ) : EuclideanSpace ℝ κ) := by
  ext k
  by_cases hk : k = k₀
  · subst hk; simp [ha]
  · simp [hk]

omit [DecidableEq κ] in
/-- **Lemma 4.5.1 (Talagrand (4.134)), for any number of replicas.** Let the pivot column `k₀` of
the sign array `ζ` be `1` and the other entries independent uniform signs, `N ≥ 1`, `β > 0`. Let
`E` be a finite-dimensional real inner product space with a measure `μ₀` finite on compact sets,
`π r : E → ℝ^M` (`r ∈ ρ`, `ρ` finite and nonempty) linear contractions, `B ⊆ closedBall 0 R` a
measurable set with `μ₀ B ≠ 0`, and `V₀` continuous. The pressure
`φ = N⁻¹ log ∫_B exp (∑ i, ∑ r, log cosh (β ⟪η i, π r z⟫ + h i) + V₀ z) dμ₀`
satisfies `E (φ - E φ)^(2k) ≤ (256 β² |ρ|² R² k / N)^k` for every `k`. One replica
(`ρ = Unit`, `π = id`, `μ₀ = volume`) is the book's (4.134); two replicas on `B × B` give the
pressure of (4.145). -/
theorem integral_restrictedPressure_sub_integral_pow_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hζ : IsPivotSignArray k₀ ζ P)
    (hι : 0 < Fintype.card ι) {ρ E : Type*} [Fintype ρ] [Nonempty ρ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ₀ : Measure E} [IsFiniteMeasureOnCompacts μ₀] (π : ρ → E →L[ℝ] EuclideanSpace ℝ κ)
    (hπ : ∀ r z, ‖π r z‖ ≤ ‖z‖) {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) (h : ι → ℝ)
    {B : Set E} (hBm : MeasurableSet B) (hB0 : μ₀ B ≠ 0)
    (hBR : B ⊆ Metric.closedBall 0 R) {V₀ : E → ℝ} (hV₀ : Continuous V₀) (k : ℕ)
    {F : Ω → ℝ} (hF : F = fun ω => (Fintype.card ι : ℝ)⁻¹ * Real.log (∫ z in B, Real.exp
        (∑ i, ∑ r, Real.log (Real.cosh (β * ⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) :
          EuclideanSpace ℝ κ), π r z⟫ + h i)) + V₀ z) ∂μ₀)) :
    Integrable (fun ω => (F ω - ∫ ω', F ω' ∂P) ^ (2 * k)) P ∧
      ∫ ω, (F ω - ∫ ω', F ω' ∂P) ^ (2 * k) ∂P ≤
        (256 * β ^ 2 * (Fintype.card ρ : ℝ) ^ 2 * R ^ 2 * k / Fintype.card ι) ^ k := by
  subst hF
  classical
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hNpos : 0 < N := Nat.cast_pos.2 hι
  set row : ι → EuclideanSpace ℝ {p : ι × κ // p.2 ≠ k₀} → EuclideanSpace ℝ κ := fun i X =>
    WithLp.toLp 2 fun k => if h : k = k₀ then (1 : ℝ) else X ⟨(i, k), h⟩
  set G : EuclideanSpace ℝ {p : ι × κ // p.2 ≠ k₀} → ℝ := fun X =>
    N⁻¹ * Real.log (∫ z in B, Real.exp
      (∑ i, ∑ r, Real.log (Real.cosh (β * ⟪row i X, π r z⟫ + h i)) + V₀ z) ∂μ₀) with hG
  have : NeZero (μ₀.restrict B) := ⟨by rwa [Ne, Measure.restrict_eq_zero]⟩
  have hint : ∀ X, Integrable (fun z => Real.exp
      (∑ i, ∑ r, Real.log (Real.cosh (β * ⟪row i X, π r z⟫ + h i)) + V₀ z)) (μ₀.restrict B) :=
    fun X => ((by fun_prop : Continuous _).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set hBR
  have hconv : ConvexOn ℝ Set.univ G := by
    simpa only [smul_eq_mul] using (convexOn_log_integral_exp_sum_sum_log_cosh row
      (pivotRow_add_smul k₀) π β h V₀ hint).smul (inv_nonneg.2 hNpos.le)
  obtain ⟨K, hK⟩ : ∃ K : NNReal, (K : ℝ) = β * Fintype.card ρ * R * (√N)⁻¹ :=
    ⟨⟨_, by positivity⟩, rfl⟩
  have hlip : LipschitzWith K G := by
    refine .of_le_add_mul _ fun X Y => sub_le_iff_le_add'.1 ?_
    have h1 := abs_log_integral_exp_sum_sum_log_cosh_sub_le row π hπ β h V₀
      ((ae_restrict_iff' hBm).2 (ae_of_all _ fun z hz => mem_closedBall_zero_iff.1 (hBR hz)))
      hint X Y
    rw [abs_of_pos hβ] at h1
    calc G X - G Y ≤ N⁻¹ * (β * R * (Fintype.card ρ * (√N * ‖X - Y‖))) := by
          rw [hG, ← mul_sub]
          refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h1.trans ?_)) (by positivity)
          gcongr
          exact sum_norm_pivotRow_sub_le k₀ X Y
      _ = K * dist X Y := by
          rw [hK, dist_eq_norm]
          field_simp
          rw [Real.sq_sqrt hNpos.le]
  have hrow : ∀ ω i, row i (WithLp.toLp 2 fun q => ((ζ q.val ω : ℤ) : ℝ)) =
      (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ) :=
    fun ω => pivotRow_offPivot k₀ (fun p => ζ p ω) (hζ.apply_pivot · ω)
  have hm : Measurable fun ε : ℤˣ => ((ε : ℤ) : ℝ) := .of_discrete
  have key := (hζ.iIndepFun.comp _ fun _ => hm).integral_sub_integral_pow_le_of_quasiconvexOn
    (fun q => hm.comp_aemeasurable (hζ.hasLaw q).aemeasurable) two_pos (l := fun _ => -1)
    (r := fun _ => 1) (fun _ => by norm_num)
    (fun q => .of_forall fun ω => by
      rcases Int.units_eq_one_or (ζ q.val ω) with h | h <;> simp [h]) hconv.quasiconvexOn hlip k
  simp only [Function.comp_apply, hG, hrow] at key
  refine ⟨key.1, key.2.trans_eq ?_⟩
  congr 1
  rw [hK, mul_pow, inv_pow, Real.sq_sqrt hNpos.le]
  ring

end SpinGlasses
