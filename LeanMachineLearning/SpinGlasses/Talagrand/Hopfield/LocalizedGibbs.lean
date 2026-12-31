/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentReweighting
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.Concentration
public import TauCeti.Analysis.Convex.Function.Basic
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Hyperbolic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Variance

/-!
# The localized smoothed Gibbs measure and the removal of one row

Let `x i`, `i ∈ s`, be vectors (the rows of the pattern matrix) in a finite-dimensional inner
product space `E`, and let `B` be a compact convex set. The localized Gibbs measure is the
probability measure on `B` with density proportional to
`exp (∑ i ∈ s, log cosh (β ⟪x i, z⟫ + h) - a / 2 * ‖z‖ ^ 2)`. For `a = β N` it is the smoothed
Hopfield Gibbs measure conditioned on `B` (`hopfieldSmoothedGibbs_cond_eq_tilted`).

Removing the row `i` divides the density by `cosh (β ⟪x i, z⟫ + h) ≥ 1`. This keeps every strong
concavity margin of the logarithm of the density. So if the row `i` is random and independent of the
other rows, the general bounds for an independent random reweighting apply to the measure without
the row.

## Main results

* `SpinGlasses.localizedGibbs`: the measure.
* `SpinGlasses.integral_localizedGibbs_eq_div`: the average as a ratio of two averages for the
  measure without one row.
* `SpinGlasses.variance_localizedGibbs_le`: variances of Lipschitz functions.
* `SpinGlasses.integral_sq_localizedGibbs_sub_erase_le`: the mean square of the change of the
  average of a Lipschitz function when a random row is removed.
* `SpinGlasses.integral_sq_norm_sq_localizedGibbs_sub_erase_le`: the same for the squared norm of
  the average of a Lipschitz map.

The random row is any finitely valued random vector `r` with
`𝔼 exp ⟪r, u⟫ ≤ exp (‖u‖ + ‖u‖ ^ 2 / 2)`. A row with one entry equal to one and with independent
uniform signs in the other places has this property.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume I, Section 4.5, and Volume II,
  Chapter 10. The book controls the overlaps by a smart path instead.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SpinGlasses

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The localized smoothed Gibbs measure**: the law on `B` with density proportional to
`exp (∑ i ∈ s, log cosh (β ⟪x i, z⟫ + h) - a / 2 * ‖z‖ ^ 2)`. -/
noncomputable def localizedGibbs (B : Set E) (β a h : ℝ) (s : Finset ι) (x : ι → E) : Measure E :=
  (volume.restrict B).tilted fun z =>
    ∑ i ∈ s, Real.log (Real.cosh (β * ⟪x i, z⟫ + h)) - a / 2 * ‖z‖ ^ 2

variable {B : Set E} {β a h : ℝ} {s : Finset ι} {x : ι → E}

/-- The defining formula of `localizedGibbs`. -/
theorem localizedGibbs_def (B : Set E) (β a h : ℝ) (s : Finset ι) (x : ι → E) :
    localizedGibbs B β a h s x = (volume.restrict B).tilted fun z =>
      ∑ i ∈ s, Real.log (Real.cosh (β * ⟪x i, z⟫ + h)) - a / 2 * ‖z‖ ^ 2 := rfl

/-- The measure depends on the rows in `s` only. -/
theorem localizedGibbs_congr {y : ι → E} (hxy : ∀ i ∈ s, x i = y i) :
    localizedGibbs B β a h s x = localizedGibbs B β a h s y := by
  simp only [localizedGibbs_def]
  congr 1
  funext z
  rw [Finset.sum_congr rfl fun i hi => by rw [hxy i hi]]

/-- The density is integrable on a compact set. -/
theorem integrableOn_exp_localizedGibbs (hB : IsCompact B) :
    IntegrableOn (fun z => Real.exp
      (∑ i ∈ s, Real.log (Real.cosh (β * ⟪x i, z⟫ + h)) - a / 2 * ‖z‖ ^ 2)) B := by
  refine ContinuousOn.integrableOn_compact hB (Continuous.continuousOn ?_)
  exact Real.continuous_exp.comp ((continuous_finsetSum _ fun i _ =>
    (by fun_prop : Continuous fun z => β * ⟪x i, z⟫ + h).log_cosh).sub (by fun_prop))

/-- On a compact set of positive volume the localized Gibbs measure is a probability measure. -/
theorem isProbabilityMeasure_localizedGibbs (hB : IsCompact B) (hB0 : volume B ≠ 0) :
    IsProbabilityMeasure (localizedGibbs B β a h s x) := by
  have : NeZero (volume.restrict B) := ⟨by simpa [Measure.restrict_eq_zero] using hB0⟩
  exact isProbabilityMeasure_tilted (integrableOn_exp_localizedGibbs hB)

/-- The localized Gibbs measure is concentrated on the set. -/
theorem ae_mem_localizedGibbs (hB : IsCompact B) : ∀ᵐ z ∂localizedGibbs B β a h s x, z ∈ B :=
  (tilted_absolutelyContinuous _ _).ae_le (ae_restrict_mem hB.measurableSet)

/-- A continuous map has finite moments for the localized Gibbs measure on a compact set. -/
theorem memLp_localizedGibbs {F : Type*} [NormedAddCommGroup F] (hB : IsCompact B)
    (hB0 : volume B ≠ 0) {f : E → F} (hf : Continuous f) (p : ENNReal) :
    MemLp f p (localizedGibbs B β a h s x) := by
  have := isProbabilityMeasure_localizedGibbs (β := β) (a := a) (h := h) (s := s) (x := x) hB hB0
  obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C ((ae_mem_localizedGibbs hB).mono hC)

/-- **Removing one row.** The average for the rows `s` is the average with the weight
`cosh (β ⟪x i, z⟫ + h)` for the rows other than `i`. -/
theorem integral_localizedGibbs_eq_div [DecidableEq ι] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hB : IsCompact B) {i : ι} (hi : i ∈ s) (f : E → F) :
    ∫ z, f z ∂localizedGibbs B β a h s x =
      (∫ z, Real.cosh (β * ⟪x i, z⟫ + h) ∂localizedGibbs B β a h (s.erase i) x)⁻¹ •
        ∫ z, Real.cosh (β * ⟪x i, z⟫ + h) • f z ∂localizedGibbs B β a h (s.erase i) x := by
  have hsum : (fun z => ∑ i ∈ s, Real.log (Real.cosh (β * ⟪x i, z⟫ + h)) - a / 2 * ‖z‖ ^ 2) =
      (fun z => ∑ i ∈ s.erase i, Real.log (Real.cosh (β * ⟪x i, z⟫ + h)) - a / 2 * ‖z‖ ^ 2) +
        fun z => Real.log (Real.cosh (β * ⟪x i, z⟫ + h)) := by
    funext z
    rw [Pi.add_apply, ← Finset.add_sum_erase _ _ hi]
    ring
  have htilt : localizedGibbs B β a h s x = (localizedGibbs B β a h (s.erase i) x).tilted
      fun z => Real.log (Real.cosh (β * ⟪x i, z⟫ + h)) := by
    rw [localizedGibbs_def, localizedGibbs_def, hsum,
      tilted_tilted (integrableOn_exp_localizedGibbs hB)]
  rw [htilt, integral_tilted]
  simp only [Real.exp_log (Real.cosh_pos _), div_eq_inv_mul, mul_smul]
  exact integral_smul _ _

/-- **Replacing one row.** The average of a real function after the row `i` is replaced by `y`, as a
ratio of two averages for the rows other than `i`. -/
theorem integral_localizedGibbs_update_eq_div [DecidableEq ι] (hB : IsCompact B) {i : ι}
    (hi : i ∈ s) (f : E → ℝ) (y : E) :
    ∫ z, f z ∂localizedGibbs B β a h s (Function.update x i y) =
      (∫ z, f z * Real.cosh (β * ⟪y, z⟫ + h) ∂localizedGibbs B β a h (s.erase i) x) /
        ∫ z, Real.cosh (β * ⟪y, z⟫ + h) ∂localizedGibbs B β a h (s.erase i) x := by
  rw [integral_localizedGibbs_eq_div hB hi, localizedGibbs_congr (s := s.erase i) (y := x)
    fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
  simp only [Function.update_self, smul_eq_mul, div_eq_inv_mul, mul_comm (f _)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Removing rows keeps a margin of strong concavity.** -/
theorem concaveOn_localizedGibbs_exponent_mono {κ : ℝ} {t : Finset ι} (hts : t ⊆ s)
    (hconc : ConcaveOn ℝ B fun z =>
      ∑ i ∈ s, Real.log (Real.cosh (β * ⟪x i, z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2) :
    ConcaveOn ℝ B fun z =>
      ∑ i ∈ t, Real.log (Real.cosh (β * ⟪x i, z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2 := by
  classical
  have hconv : ConvexOn ℝ B fun z =>
      ∑ i ∈ s \ t, Real.log (Real.cosh (β * ⟪x i, z⟫ + h)) := by
    refine TauCeti.convexOn_sum hconc.1 fun i _ => ?_
    have hA := Real.convexOn_log_cosh.comp_affineMap
      ((β • (innerSL ℝ (x i)).toLinearMap).toAffineMap + AffineMap.const ℝ E h)
    exact (hA.subset (Set.subset_univ B) hconc.1).congr fun z _ => by simp
  refine (hconc.sub hconv).congr fun z _ => ?_
  simp only [Pi.sub_apply, ← Finset.sum_sdiff hts]
  ring

/-- **Variances of Lipschitz functions.** If the exponent plus `κ ‖z‖²` is concave on `B`, then a
function that is `A`-Lipschitz on `B` has variance at most `32 / κ * A²`. -/
theorem variance_localizedGibbs_le (hB : IsCompact B) {κ : ℝ} (hκ : 0 < κ)
    (hconc : ConcaveOn ℝ B fun z =>
      ∑ i ∈ s, Real.log (Real.cosh (β * ⟪x i, z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2)
    (G : E → ℝ) (A : ℝ) (hA : 0 ≤ A) (hG : ∀ y ∈ B, ∀ z ∈ B, |G y - G z| ≤ A * ‖y - z‖) :
    Var[G; localizedGibbs B β a h s x] ≤ 32 / κ * A ^ 2 := by
  have hGm : AEStronglyMeasurable G (localizedGibbs B β a h s x) := by
    have hcont : ContinuousOn G B := (LipschitzOnWith.of_dist_le_mul (K := ⟨A, hA⟩)
      fun y hy z hz => by
        rw [Real.dist_eq, dist_eq_norm]; exact hG y hy z hz).continuousOn
    exact (hcont.aestronglyMeasurable hB.measurableSet).mono_ac
      (tilted_absolutelyContinuous _ _)
  rw [variance_eq_integral hGm.aemeasurable]
  have h := (ConcaveOn.integral_sub_integral_pow_le_of_lipschitz (μ₀ := volume) hκ hconc hA hG 1).2
  simp only [mul_one, Nat.cast_one, pow_one] at h
  exact h.trans_eq (by ring)

/-- An upper bound for the exponential moments of a random row that appear when it is removed from
the localized Gibbs measure on a set of radius `R`. It does not depend on the dimension. -/
noncomputable def rowMomentBound (β h R : ℝ) : ℝ :=
  2 * (β ^ 2 + 1) * Real.exp (4 * |h|) *
    Real.exp (4 * |β| * R + 1 + (4 * |β| * R + 1) ^ 2 / 2)

/-- The defining formula of `rowMomentBound`. -/
theorem rowMomentBound_def (β h R : ℝ) :
    rowMomentBound β h R = 2 * (β ^ 2 + 1) * Real.exp (4 * |h|) *
      Real.exp (4 * |β| * R + 1 + (4 * |β| * R + 1) ^ 2 / 2) := rfl

/-- The bound is positive. -/
theorem rowMomentBound_pos (β h R : ℝ) : 0 < rowMomentBound β h R := by
  rw [rowMomentBound_def]; positivity

section RandomRow

variable {X : Type*} [MeasurableSpace X] [Finite X] [MeasurableSingletonClass X]
  {ν : Measure X} [IsProbabilityMeasure ν] {r : X → E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The mean of `cosh (⟪r, u⟫ + t)` for a random row. -/
theorem integral_cosh_inner_add_le
    (hr : ∀ u, ∫ e, Real.exp ⟪r e, u⟫ ∂ν ≤ Real.exp (‖u‖ + ‖u‖ ^ 2 / 2)) (u : E) (t : ℝ) :
    ∫ e, Real.cosh (⟪r e, u⟫ + t) ∂ν ≤ Real.exp |t| * Real.exp (‖u‖ + ‖u‖ ^ 2 / 2) := by
  have heq : ∀ e, Real.cosh (⟪r e, u⟫ + t) =
      Real.exp t / 2 * Real.exp ⟪r e, u⟫ + Real.exp (-t) / 2 * Real.exp ⟪r e, -u⟫ := fun e => by
    simp only [Real.cosh_eq, inner_neg_right, neg_add, Real.exp_add]
    ring
  simp only [heq]
  rw [integral_add .of_finite .of_finite, integral_const_mul, integral_const_mul]
  have h1 := hr u
  have h2 := hr (-u)
  rw [norm_neg] at h2
  calc _ ≤ Real.exp t / 2 * Real.exp (‖u‖ + ‖u‖ ^ 2 / 2) +
        Real.exp (-t) / 2 * Real.exp (‖u‖ + ‖u‖ ^ 2 / 2) := by gcongr
    _ ≤ Real.exp |t| / 2 * Real.exp (‖u‖ + ‖u‖ ^ 2 / 2) +
        Real.exp |t| / 2 * Real.exp (‖u‖ + ‖u‖ ^ 2 / 2) := by
      gcongr
      · exact le_abs_self t
      · exact neg_le_abs t
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The gradient of the weight of a random row in a fixed direction, even moments.** For
`‖z‖ ≤ R` the moment of order `n` of `⟪β sinh (β ⟪r, z⟫ + h) r, v⟫` is bounded by a constant that
does not depend on the dimension. -/
theorem integral_inner_sinh_smul_pow_le {n : ℕ} (hn : Even n) (hn0 : n ≠ 0)
    (hr : ∀ u, ∫ e, Real.exp ⟪r e, u⟫ ∂ν ≤ Real.exp (‖u‖ + ‖u‖ ^ 2 / 2)) {R : ℝ} {z : E}
    (hz : ‖z‖ ≤ R) (v : E) :
    ∫ e, ⟪(β * Real.sinh (β * ⟪r e, z⟫ + h)) • r e, v⟫ ^ n ∂ν ≤
      n.factorial * β ^ n * Real.exp (n * |h|) *
        Real.exp (n * |β| * R + 1 + (n * |β| * R + 1) ^ 2 / 2) * ‖v‖ ^ n := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [hn0]
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hβ := hn.pow_nonneg β
  set p := n * |β| * R + 1
  set w := ‖v‖⁻¹ • v with hw
  have hbd (τ : ℝ) (hτ : |τ| = 1) : ∫ e, Real.cosh (⟪r e, (n * β) • z + τ • w⟫ + n * h) ∂ν ≤
      Real.exp (n * |h|) * Real.exp (p + p ^ 2 / 2) := by
    have hz' : ‖(n * β) • z‖ ≤ n * |β| * R := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left hz (by positivity)
    have hw1 : ‖τ • w‖ = 1 := by simp [hw, norm_smul, hτ, hv]
    have hn : ‖(n * β) • z + τ • w‖ ≤ p := (norm_add_le _ _).trans (add_le_add hz' hw1.le)
    refine (integral_cosh_inner_add_le hr _ _).trans ?_
    rw [abs_mul, Nat.abs_cast]
    gcongr
  have hpt (e : X) : ⟪(β * Real.sinh (β * ⟪r e, z⟫ + h)) • r e, v⟫ ^ n ≤
      n.factorial * β ^ n * ‖v‖ ^ n / 2 * (Real.cosh (⟪r e, (n * β) • z + (1 : ℝ) • w⟫ + n * h) +
        Real.cosh (⟪r e, (n * β) • z + (-1 : ℝ) • w⟫ + n * h)) := by
    have e0 : ⟪r e, v⟫ = ‖v‖ * ⟪r e, w⟫ := by
      rw [hw, inner_smul_right, mul_inv_cancel_left₀ hv0.ne']
    have h1 := Real.cosh_pow_le_cosh_nat_mul n (β * ⟪r e, z⟫ + h)
    have h2 := Real.pow_le_factorial_mul_cosh hn ⟪r e, w⟫
    have h3 : Real.sinh (β * ⟪r e, z⟫ + h) ^ n ≤ Real.cosh (n * (β * ⟪r e, z⟫ + h)) := by
      refine le_trans ?_ h1
      rw [← hn.pow_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2
        ⟨by linarith [Real.exp_pos (β * ⟪r e, z⟫ + h),
          Real.cosh_add_sinh (β * ⟪r e, z⟫ + h)], (Real.sinh_lt_cosh _).le⟩) n
    have h4 := mul_le_mul h3 h2 (hn.pow_nonneg _) (Real.cosh_pos _).le
    simp only [inner_add_right, inner_smul_right, inner_smul_left, one_mul, neg_mul, e0,
      add_right_comm _ _ (n * h), Real.cosh_add _ ⟪r e, w⟫, Real.cosh_add _ (-⟪r e, w⟫),
      Real.cosh_neg, Real.sinh_neg, conj_trivial]
    rw [show n * β * ⟪r e, z⟫ + n * h = n * (β * ⟪r e, z⟫ + h) by ring]
    calc _ = β ^ n * ‖v‖ ^ n * (Real.sinh (β * ⟪r e, z⟫ + h) ^ n * ⟪r e, w⟫ ^ n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  refine (integral_mono .of_finite .of_finite hpt).trans ?_
  rw [integral_const_mul, integral_add .of_finite .of_finite]
  refine (mul_le_mul_of_nonneg_left (add_le_add (hbd 1 (by simp)) (hbd (-1) (by simp)))
    (by positivity)).trans_eq (by ring)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The gradient of the weight of a random row in a fixed direction.** For `‖z‖ ≤ R` the second
moment of `⟪β sinh (β ⟪r, z⟫ + h) r, v⟫` is bounded by a constant that does not depend on the
dimension. -/
theorem integral_sq_inner_sinh_smul_le
    (hr : ∀ u, ∫ e, Real.exp ⟪r e, u⟫ ∂ν ≤ Real.exp (‖u‖ + ‖u‖ ^ 2 / 2)) {R : ℝ} {z : E}
    (hz : ‖z‖ ≤ R) (v : E) :
    ∫ e, ⟪(β * Real.sinh (β * ⟪r e, z⟫ + h)) • r e, v⟫ ^ 2 ∂ν ≤
      rowMomentBound β h R * ‖v‖ ^ 2 := by
  have hR : 0 ≤ |β| * R := mul_nonneg (abs_nonneg _) ((norm_nonneg z).trans hz)
  refine (integral_inner_sinh_smul_pow_le even_two two_ne_zero hr hz v).trans ?_
  rw [rowMomentBound_def, Nat.factorial_two, Nat.cast_ofNat]
  gcongr ?_ * Real.exp ?_ * Real.exp (?_ + ?_ ^ 2 / 2) * _ <;> linarith [abs_nonneg h]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **The variance of the weight of a random row.** For a probability measure on a set of radius `R`
the mean of the squared variance of `cosh (β ⟪r, z⟫ + h)` is at most `rowMomentBound β h R`. -/
theorem integral_sq_variance_cosh_le
    (hr : ∀ u, ∫ e, Real.exp ⟪r e, u⟫ ∂ν ≤ Real.exp (‖u‖ + ‖u‖ ^ 2 / 2)) {μ : Measure E}
    [IsProbabilityMeasure μ] {R : ℝ} (hR : ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (hm : ∀ e (p : ENNReal), MemLp (fun z => Real.cosh (β * ⟪r e, z⟫ + h)) p μ) :
    ∫ e, Var[fun z => Real.cosh (β * ⟪r e, z⟫ + h); μ] ^ 2 ∂ν ≤ rowMomentBound β h R := by
  have := Fintype.ofFinite X
  have h4 : ∀ e, Integrable (fun z => Real.cosh (β * ⟪r e, z⟫ + h) ^ 4) μ := fun e =>
    ((hm e (4 : ℕ)).integrable_norm_pow four_ne_zero).congr
      (ae_of_all _ fun _ => (by decide : Even 4).pow_abs _)
  have hpt : ∀ e, Var[fun z => Real.cosh (β * ⟪r e, z⟫ + h); μ] ^ 2 ≤
      ∫ z, Real.cosh (β * ⟪r e, z⟫ + h) ^ 4 ∂μ := fun e => by
    have hv := variance_le_expectation_sq (hm e 2).aestronglyMeasurable
    have h2 := pow_integral_le_integral_pow_of_even (P := μ) even_two
      (f := fun z => Real.cosh (β * ⟪r e, z⟫ + h) ^ 2)
      (by simpa only [← pow_mul, Nat.reduceMul] using h4 e)
    simp only [← pow_mul, Nat.reduceMul] at h2
    exact (pow_le_pow_left₀ (variance_nonneg _ _) hv 2).trans h2
  have hz : ∀ᵐ z ∂μ, ∫ e, Real.cosh (β * ⟪r e, z⟫ + h) ^ 4 ∂ν ≤ rowMomentBound β h R := by
    filter_upwards [hR] with z hz
    have hn : ‖(4 * β) • z‖ ≤ 4 * |β| * R + 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 4 * |β|)]
    calc _ ≤ ∫ e, Real.cosh (⟪r e, (4 * β) • z⟫ + 4 * h) ∂ν :=
          integral_mono .of_finite .of_finite fun e =>
            (Real.cosh_pow_le_cosh_nat_mul 4 _).trans_eq (by
            rw [inner_smul_right, Nat.cast_ofNat]; ring_nf)
      _ ≤ Real.exp |4 * h| * Real.exp (‖(4 * β) • z‖ + ‖(4 * β) • z‖ ^ 2 / 2) :=
          integral_cosh_inner_add_le hr _ _
      _ ≤ 1 * Real.exp (4 * |h|) * Real.exp (4 * |β| * R + 1 + (4 * |β| * R + 1) ^ 2 / 2) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), one_mul]
          gcongr
      _ ≤ _ := by
          rw [rowMomentBound_def]
          gcongr
          linarith [sq_nonneg β]
  calc _ ≤ ∫ e, ∫ z, Real.cosh (β * ⟪r e, z⟫ + h) ^ 4 ∂μ ∂ν :=
        integral_mono .of_finite .of_finite hpt
    _ = ∫ z, ∫ e, Real.cosh (β * ⟪r e, z⟫ + h) ^ 4 ∂ν ∂μ := by
        simp only [integral_fintype .of_finite, smul_eq_mul]
        rw [integral_finsetSum _ fun e _ => (h4 e).const_mul _]
        exact Finset.sum_congr rfl fun e _ => (integral_const_mul _ _).symm
    _ ≤ ∫ _, rowMomentBound β h R ∂μ := by
        refine integral_mono_ae ?_ (integrable_const _) hz
        simp only [integral_fintype .of_finite, smul_eq_mul]
        exact integrable_finsetSum _ fun e _ => (h4 e).const_mul _
    _ = _ := by simp

variable [DecidableEq ι] {i : ι} {R κ : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The gradient of the weight of a row. -/
theorem hasFDerivWithinAt_cosh_inner (y : E) (B : Set E) (z : E) :
    HasFDerivWithinAt (fun z => Real.cosh (β * ⟪y, z⟫ + h))
      (innerSL ℝ ((β * Real.sinh (β * ⟪y, z⟫ + h)) • y)) B z := by
  have h1 : HasFDerivAt (fun z => β * ⟪y, z⟫ + h) (β • innerSL ℝ y) z :=
    ((innerSL ℝ y).hasFDerivAt.const_mul β).add_const h
  refine (h1.cosh.congr_fderiv ?_).hasFDerivWithinAt
  ext v
  simp
  ring

/-- **Removing a random row, scalar functions.** Let the exponent for the rows other than `i`, plus
`κ ‖z‖²`, be concave on `B`, a compact convex set of radius `R`. If the row `i` is random and
independent of the others, the mean square of the change of the average of a function that is
`A`-Lipschitz on `B`, when this row is removed, is at most `(32 A / κ)² rowMomentBound β h R`. For
`κ` of order `N` this is of order `N⁻²`, while the average fluctuates on the scale `N^{-1/2}`. -/
theorem integral_sq_localizedGibbs_sub_erase_le
    (hr : ∀ u, ∫ e, Real.exp ⟪r e, u⟫ ∂ν ≤ Real.exp (‖u‖ + ‖u‖ ^ 2 / 2))
    (hB : IsCompact B) (hB0 : volume B ≠ 0) (hBR : ∀ z ∈ B, ‖z‖ ≤ R) (hi : i ∈ s) (hκ : 0 < κ)
    (hconc : ConcaveOn ℝ B fun z => ∑ j ∈ s.erase i, Real.log (Real.cosh (β * ⟪x j, z⟫ + h)) -
      a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2)
    {F : E → ℝ} (hF : Continuous F) {A : ℝ} (hA : 0 ≤ A)
    (hlip : ∀ y ∈ B, ∀ z ∈ B, |F y - F z| ≤ A * ‖y - z‖) :
    ∫ e, (∫ z, F z ∂localizedGibbs B β a h s (Function.update x i (r e)) -
        ∫ z, F z ∂localizedGibbs B β a h (s.erase i) x) ^ 2 ∂ν ≤
      (32 * A / κ) ^ 2 * rowMomentBound β h R := by
  have := isProbabilityMeasure_localizedGibbs (β := β) (a := a) (h := h) (s := s.erase i)
    (x := x) hB hB0
  have hμ := variance_localizedGibbs_le hB hκ hconc
  have hw : ∀ e, MemLp (fun z => Real.cosh (β * ⟪r e, z⟫ + h)) 2
      (localizedGibbs B β a h (s.erase i) x) := fun e =>
    memLp_localizedGibbs hB hB0 (by fun_prop) 2
  have hw1 : ∀ e, 1 ≤ ∫ z, Real.cosh (β * ⟪r e, z⟫ + h) ∂localizedGibbs B β a h (s.erase i) x :=
    fun e => by
      simpa using integral_mono (integrable_const (1 : ℝ)) ((hw e).integrable (by norm_num))
        fun z => Real.one_le_cosh _
  have key := integral_sq_reweighted_mean_sub_le (ν := ν) hconc.1 hμ
    (memLp_localizedGibbs hB hB0 hF 2) hw (fun e z _ => hasFDerivWithinAt_cosh_inner (r e) B z)
    (rowMomentBound_pos β h R).le (fun z hz => integral_sq_inner_sinh_smul_le hr (hBR z hz))
    one_pos hw1
  simp only [integral_localizedGibbs_update_eq_div hB hi]
  refine key.trans ?_
  have hv := hμ F A hA hlip
  calc _ ≤ 32 / κ * A ^ 2 * (32 / κ * rowMomentBound β h R) / 1 ^ 2 := by
        have := (rowMomentBound_pos β h R).le
        gcongr
    _ = _ := by ring

/-- **Removing a random row, the squared norm of the average of a map.** In the setting of
`integral_sq_localizedGibbs_sub_erase_le`, let `T` be `A`-Lipschitz on `B` with values in an inner
product space and `‖T‖ ≤ D` on `B`. The mean square of the change of `‖⟨T⟩‖²` when the random row is
removed is at most `(32 / κ)² (8 A² D² + 2 A⁴) rowMomentBound β h R`. -/
theorem integral_sq_norm_sq_localizedGibbs_sub_erase_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (hr : ∀ u, ∫ e, Real.exp ⟪r e, u⟫ ∂ν ≤ Real.exp (‖u‖ + ‖u‖ ^ 2 / 2))
    (hB : IsCompact B) (hB0 : volume B ≠ 0) (hBR : ∀ z ∈ B, ‖z‖ ≤ R) (hi : i ∈ s) (hκ : 0 < κ)
    (hconc : ConcaveOn ℝ B fun z => ∑ j ∈ s.erase i, Real.log (Real.cosh (β * ⟪x j, z⟫ + h)) -
      a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2)
    {T : E → H} (hT : Continuous T) {A D : ℝ} (hA : 0 ≤ A)
    (hlip : ∀ y ∈ B, ∀ z ∈ B, ‖T y - T z‖ ≤ A * ‖y - z‖) (hD : ∀ z ∈ B, ‖T z‖ ≤ D) :
    ∫ e, (‖∫ z, T z ∂localizedGibbs B β a h s (Function.update x i (r e))‖ ^ 2 -
        ‖∫ z, T z ∂localizedGibbs B β a h (s.erase i) x‖ ^ 2) ^ 2 ∂ν ≤
      (32 / κ) ^ 2 * (8 * A ^ 2 * D ^ 2 + 2 * A ^ 4) * rowMomentBound β h R := by
  have := isProbabilityMeasure_localizedGibbs (β := β) (a := a) (h := h) (s := s.erase i)
    (x := x) hB hB0
  have hμ := variance_localizedGibbs_le hB hκ hconc
  have hw : ∀ e p, MemLp (fun z => Real.cosh (β * ⟪r e, z⟫ + h)) p
      (localizedGibbs B β a h (s.erase i) x) := fun e p =>
    memLp_localizedGibbs hB hB0 (by fun_prop) p
  have hw1 : ∀ e, 1 ≤ ∫ z, Real.cosh (β * ⟪r e, z⟫ + h) ∂localizedGibbs B β a h (s.erase i) x :=
    fun e => by
      simpa using integral_mono (integrable_const (1 : ℝ)) ((hw e 2).integrable (by norm_num))
        fun z => Real.one_le_cosh _
  have hDn : ‖∫ z, T z ∂localizedGibbs B β a h (s.erase i) x‖ ≤ D := by
    exact norm_integral_le_of_ae_norm_le
      ((ae_mem_localizedGibbs (β := β) (a := a) (h := h) (s := s.erase i) (x := x) hB).mono hD)
  have key := integral_sq_norm_sq_reweighted_mean_sub_le (ν := ν) hconc.1 hμ
    (memLp_localizedGibbs hB hB0 hT 2) hA hlip hDn (fun e => hw e 2)
    (fun e z _ => hasFDerivWithinAt_cosh_inner (r e) B z)
    (rowMomentBound_pos β h R).le (fun z hz => integral_sq_inner_sinh_smul_le hr (hBR z hz))
    one_pos hw1 (integral_sq_variance_cosh_le hr ((ae_mem_localizedGibbs hB).mono hBR) hw)
  have heq : ∀ e, ∫ z, T z ∂localizedGibbs B β a h s (Function.update x i (r e)) =
      (∫ z, Real.cosh (β * ⟪r e, z⟫ + h) ∂localizedGibbs B β a h (s.erase i) x)⁻¹ •
        ∫ z, Real.cosh (β * ⟪r e, z⟫ + h) • T z ∂localizedGibbs B β a h (s.erase i) x :=
    fun e => by
      rw [integral_localizedGibbs_eq_div hB hi, localizedGibbs_congr (s := s.erase i) (y := x)
        fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
      simp only [Function.update_self]
  simp only [heq]
  exact key.trans_eq (by ring)

end RandomRow

end SpinGlasses
