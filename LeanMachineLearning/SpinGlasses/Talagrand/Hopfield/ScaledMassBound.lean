/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.AxisVarianceIntegral
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PartitionLowerBounds
public import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.OrthogonalScaling
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.GaussianConvolution
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhRootEstimates

/-!
# The mass of a region for rows scaled off the axis

Let `η i` be rows in a finite-dimensional inner product space with a unit vector `e` such that
`⟪η i, e⟫ = 1`. For `0 ≤ s ≤ 1` let `S = (ℝ ∙ e).orthogonalScaling s`, the linear map that fixes `e`
and multiplies the orthogonal complement of `e` by `s`. For the Hopfield model the rows `S (η i)`
have the coupling `β` along the pivot pattern and the coupling `β s²` along all the other patterns.
The case `s = 1` is the original model.

Write `ψ z = ∑ i, log cosh (β ⟪η i, z⟫ + h) - β N ‖z‖² / 2`. The log-weight of the rows `S (η i)` is
`ψ (S z) - β N (1 - s²) (‖z‖² - ⟪e, z⟫²) / 2`.

* `SpinGlasses.sum_log_cosh_scaledRows_sub_eq`: this formula.
* `SpinGlasses.setIntegral_exp_scaledRows_le`: the bound of the unnormalized mass of a region.
* `SpinGlasses.exists_const_measureReal_smoothedGibbs_le_mul_setIntegral`: the smoothed Gibbs mass
  of a region is at most a constant times its unnormalized mass, by the lower bound of the partition
  function.
* `SpinGlasses.exists_const_measureReal_scaledRows_smoothedGibbs_le`: a pointwise upper bound of
  `ψ (S z)` on a set `A` by `N b* - X` minus a quadratic function gives a bound of the smoothed
  Gibbs mass of `A` by `√(s² + (1 - s²) / a) (L D) ^ (d / 2) exp (-X)`, with
  `a = 1 - β (1 - m²)`. The extra Gaussian factor in the log-weight compensates that the
  partition function for `s < 1` is smaller than for `s = 1`, so the bound has no loss of the form
  `a ^ (-d / 2)`.
-/

@[expose] public section

open MeasureTheory Module
open scoped InnerProductSpace RealInnerProductSpace

universe u v

namespace SpinGlasses

/-- **The log-weight of rows scaled off the axis.** -/
theorem sum_log_cosh_scaledRows_sub_eq {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e : E} (he : ‖e‖ = 1) (s : ℝ) (η : ι → E) (β h : ℝ) (z : E) :
    ∑ i, Real.log (Real.cosh (β * ⟪(ℝ ∙ e).orthogonalScaling s (η i), z⟫ + h)) -
        β * Fintype.card ι * ‖z‖ ^ 2 / 2 =
      ∑ i, Real.log (Real.cosh (β * ⟪η i, (ℝ ∙ e).orthogonalScaling s z⟫ + h)) -
        β * Fintype.card ι / 2 * ‖(ℝ ∙ e).orthogonalScaling s z‖ ^ 2 -
          β * Fintype.card ι / 2 * (1 - s ^ 2) * (‖z‖ ^ 2 - ⟪e, z⟫ ^ 2) := by
  simp only [Submodule.inner_orthogonalScaling_left, conj_trivial,
    Submodule.norm_sq_orthogonalScaling_singleton he]
  ring

/-- The factor of the mass bounds is at most `2 / m`, uniformly in `s ∈ [0, 1]`. -/
theorem sqrt_sq_add_div_le {s a m : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hm : 0 < m) (hm1 : m ≤ 1)
    (ha : 2 / 3 * m ^ 2 ≤ a) : √(s ^ 2 + (1 - s ^ 2) / a) ≤ 2 / m := by
  have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith
  have hm2 : m ^ 2 ≤ 1 := pow_le_one₀ hm.le hm1
  have h1 : (1 - s ^ 2) / a ≤ (1 - s ^ 2) * (4 / m ^ 2) := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hs2
    rw [inv_eq_one_div, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) ha) (by positivity)]
    linarith [sq_nonneg m]
  have h2 : s ^ 2 ≤ s ^ 2 * (4 / m ^ 2) := by
    refine le_mul_of_one_le_right (sq_nonneg s) ?_
    rw [one_le_div (by positivity)]
    linarith
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [div_pow]
  linarith

/-- The row conditions of the partition lower bound pass from the rows `η i` to the scaled rows,
with the parameter `s² a + (1 - s²)` instead of `a = 1 - β (1 - m²)`. -/
private theorem scaledRows_conditions {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e : E} (he : ‖e‖ = 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (η : ι → E) {β m : ℝ} (hβ : 0 ≤ β * (1 - m ^ 2))
    (hrow2 : Fintype.card ι * (finrank ℝ E : ℝ) ≤ ∑ i, ‖η i‖ ^ 2)
    (hrow4 : ∑ i, ‖η i‖ ^ 4 ≤ Fintype.card ι * (finrank ℝ E : ℝ) ^ 2) :
    Fintype.card ι * (1 - (s ^ 2 * (1 - β * (1 - m ^ 2)) + (1 - s ^ 2))) * (finrank ℝ E : ℝ) ≤
        β * (1 - m ^ 2) * ∑ i, ‖(ℝ ∙ e).orthogonalScaling s (η i)‖ ^ 2 ∧
      ∑ i, ‖(ℝ ∙ e).orthogonalScaling s (η i)‖ ^ 4 ≤ Fintype.card ι * (finrank ℝ E : ℝ) ^ 2 := by
  have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith
  refine ⟨?_, (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (Submodule.norm_orthogonalScaling_le _ (abs_le.2 ⟨by linarith, hs1⟩) (η i)) 4).trans hrow4⟩
  have h1 : s ^ 2 * ∑ i, ‖η i‖ ^ 2 ≤ ∑ i, ‖(ℝ ∙ e).orthogonalScaling s (η i)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Submodule.norm_sq_orthogonalScaling_singleton he]
    exact le_add_of_nonneg_right (mul_nonneg hs2 (sq_nonneg _))
  calc _ = β * (1 - m ^ 2) * (s ^ 2 * (Fintype.card ι * (finrank ℝ E : ℝ))) := by ring
    _ ≤ β * (1 - m ^ 2) * ∑ i, ‖(ℝ ∙ e).orthogonalScaling s (η i)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hrow2 (sq_nonneg s)).trans h1) hβ

/-- **The unnormalized mass of a region for rows scaled off the axis.** Let `q = β N`, `D > 0`,
`P = q (s² a + (1 - s²)) / D`, and let `∑ i, log cosh (β ⟪η i, S z⟫ + h) - q ‖S z‖² / 2` be at most
`T - q a ‖S z - c‖² / D + q (1 / 2 - 1 / D) (1 - s²) (‖z‖² - ⟪e, z⟫²)` on a measurable set `A`,
where `S = (ℝ ∙ e).orthogonalScaling s`. Then the integral over `A` of the exponential of the
log-weight of the rows `S (η i)` is at most `exp T √(s² + (1 - s²) / a) (π / P) ^ (dim E / 2)`. -/
theorem setIntegral_exp_scaledRows_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {e : E} (he : ‖e‖ = 1) {s : ℝ} (hs : s ^ 2 ≤ 1) (η : ι → E) {β h a D T : ℝ}
    (hq : 0 < β * Fintype.card ι) (ha : 0 < a) (hD : 0 < D) (c : E) {A : Set E}
    (hA : MeasurableSet A)
    (hpt : ∀ z ∈ A, ∑ i, Real.log (Real.cosh (β * ⟪η i, (ℝ ∙ e).orthogonalScaling s z⟫ + h)) -
        β * Fintype.card ι / 2 * ‖(ℝ ∙ e).orthogonalScaling s z‖ ^ 2 ≤
      T - β * Fintype.card ι * a / D * ‖(ℝ ∙ e).orthogonalScaling s z - c‖ ^ 2 +
        β * Fintype.card ι * (1 / 2 - 1 / D) * (1 - s ^ 2) * (‖z‖ ^ 2 - ⟪e, z⟫ ^ 2)) :
    ∫ z in A, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪(ℝ ∙ e).orthogonalScaling s (η i), z⟫ + h)) -
        β * Fintype.card ι * ‖z‖ ^ 2 / 2) ≤
      Real.exp T * √(s ^ 2 + (1 - s ^ 2) / a) *
        (Real.pi / (β * Fintype.card ι * (s ^ 2 * a + (1 - s ^ 2)) / D)) ^
          ((finrank ℝ E : ℝ) / 2) := by
  have hs2 : 0 ≤ 1 - s ^ 2 := sub_nonneg.2 hs
  set q : ℝ := β * Fintype.card ι with hqdef
  have ha' : 0 < s ^ 2 * a + (1 - s ^ 2) := by
    rcases hs.lt_or_eq with h1 | h1
    · exact add_pos_of_nonneg_of_pos (by positivity) (sub_pos.2 h1)
    · rw [h1]; linarith
  have hP : q * a / D * s ^ 2 + q * (1 - s ^ 2) / D = q * (s ^ 2 * a + (1 - s ^ 2)) / D := by ring
  have hfac : q * (s ^ 2 * a + (1 - s ^ 2)) / D / (q * a / D) = s ^ 2 + (1 - s ^ 2) / a := by
    field_simp
  rw [← hfac, ← hP]
  refine setIntegral_le_of_le_mul_exp_orthogonalScaling he (by positivity)
    (by positivity) (by rw [hP]; positivity) (Real.exp_pos _).le c hA fun z hz => ?_
  rw [← Real.exp_add, hqdef, sum_log_cosh_scaledRows_sub_eq he, ← hqdef]
  exact Real.exp_le_exp.2 ((sub_le_sub_right (hpt z hz) _).trans_eq (by ring))

/-- The two factors with the exponent `d` in the mass bound multiply to `(L D / 2) ^ d`. -/
private theorem rpow_half_mul_eq_mul_rpow {L D q a d : ℝ} (hL : 0 < L) (hD : 0 < D)
    (hq : 0 < q) (ha : 0 < a) : (L / 2 * D) ^ d =
      (q / (2 * Real.pi) * (L * a)) ^ d * (Real.pi / (q * a / D)) ^ d := by
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

/-- **The mass of a region from its unnormalized mass.** There is a universal `L > 0` such that the
following holds. Let `η` be rows with a unit vector `e` with `⟪η i, e⟫ = 1`, let `β > 0`, `h ≥ 0`,
`m = tanh (β m + h) > 0`, `b* = log cosh (β m + h) - β m² / 2` and `dim E ≤ N m⁴`, and let
`a ≥ 1 - β (1 - m²)` satisfy the row-norm conditions of (4.71). Then the smoothed Gibbs measure
satisfies, for every measurable set `A`,
`Ḡ A ≤ (β N / 2π * (L a)) ^ (dim E / 2) exp (-N b*) ∫_A w`, where
`w z = exp (∑ i, log cosh (β ⟪η i, z⟫ + h) - β N ‖z‖² / 2)`.
This is the lower bound (4.71) of the partition function, for the normalized measure. -/
theorem exists_const_measureReal_smoothedGibbs_le_mul_setIntegral :
    ∃ L : ℝ, 0 < L ∧ ∀ {ι : Type u} {E : Type v} [Fintype ι]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (η : ι → E) {β : ℝ}, 0 < β → 0 < Fintype.card ι →
      ∀ {h m : ℝ}, 0 ≤ h → 0 < m → ∀ {e : E}, ‖e‖ = 1 → (∀ i, ⟪η i, e⟫ = 1) →
      Real.tanh (β * m + h) = m → ∀ {a : ℝ}, 1 - β * (1 - m ^ 2) ≤ a →
      Fintype.card ι * (1 - a) * (finrank ℝ E : ℝ) ≤ β * (1 - m ^ 2) * ∑ i, ‖η i‖ ^ 2 →
      ∑ i, ‖η i‖ ^ 4 ≤ Fintype.card ι * (finrank ℝ E : ℝ) ^ 2 →
      (finrank ℝ E : ℝ) ≤ Fintype.card ι * m ^ 4 → ∀ {A : Set E}, MeasurableSet A →
      (hopfieldSmoothedGibbs β (fun _ => h) η).real A ≤
        (β * Fintype.card ι / (2 * Real.pi) * (L * a)) ^ ((finrank ℝ E : ℝ) / 2) *
          Real.exp (-(Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2))) *
          ∫ z in A, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h)) -
            β * Fintype.card ι * ‖z‖ ^ 2 / 2) := by
  obtain ⟨L, hL0, hL⟩ := exists_const_rpow_mul_exp_le_inv_two_pow_mul_sum_exp.{u, v}
  refine ⟨L, hL0, ?_⟩
  intro ι E _ _ _ _ _ _ η β hβ hN h m hh hm e he hηe hroot a ha hrow2 hrow4 hα A hA
  classical
  have ha0 : 0 < a := (lt_of_lt_of_le (by positivity)
    (Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ hh hm hroot)).trans_le ha
  have hden := hL η hβ hN hh hm he hηe hroot ha hrow2 hrow4 hα
  rw [inv_two_pow_mul_sum_exp_eq _ hβ hN (fun _ => h), Real.rpow_neg (by positivity),
    inv_mul_le_iff₀ (by positivity)] at hden
  rw [measureReal_hopfield_gibbs_map_conv_gaussian _ hβ hN (fun _ => h) hA, div_le_iff₀
    (integral_exp_pos (integrable_exp_and_sum_exp_eq_integral η hβ hN fun _ => h).1),
    Real.mul_rpow (by positivity) (by positivity)]
  have hexp := Real.exp_add
    (Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2))
    (-(Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2)))
  rw [add_neg_cancel, Real.exp_zero] at hexp
  have hJ := mul_le_mul_of_nonneg_right hden (mul_nonneg (Real.exp_pos (-(Fintype.card ι *
    (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2)))).le (integral_nonneg
      (μ := volume.restrict A) fun z => (Real.exp_pos (∑ i, Real.log (Real.cosh
        (β * ⟪η i, z⟫ + h)) - β * Fintype.card ι * ‖z‖ ^ 2 / 2)).le))
  rw [← mul_assoc, ← hexp, one_mul] at hJ
  exact hJ.trans_eq (by ring)

/-- **The mass of a region for rows scaled off the axis.** There is a universal `L > 0` such that
the following holds. Let `η` be rows with a unit vector `e` with `⟪η i, e⟫ = 1` and with the
row-norm conditions of (4.71), let `β > 0`, `h ≥ 0`, `m = tanh (β m + h) > 0`,
`a = 1 - β (1 - m²)`, `b* = log cosh (β m + h) - β m² / 2` and `dim E ≤ N m⁴`. Let `0 ≤ s ≤ 1`,
`S = (ℝ ∙ e).orthogonalScaling s`, `D > 0`, and let `A` be a measurable set of points `z` with
`∑ i, log cosh (β ⟪η i, S z⟫ + h) - β N ‖S z‖² / 2 ≤ N b* - X - β N a ‖S z - c‖² / D
  + β N (1 / 2 - 1 / D) (1 - s²) (‖z‖² - ⟪e, z⟫²)`.
Then the smoothed Gibbs measure for the rows `S (η i)` satisfies
`Ḡ A ≤ √(s² + (1 - s²) / a) (L D) ^ (dim E / 2) exp (-X)`. -/
theorem exists_const_measureReal_scaledRows_smoothedGibbs_le :
    ∃ L : ℝ, 0 < L ∧ ∀ {ι : Type u} {E : Type v} [Fintype ι]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (η : ι → E) {β : ℝ}, 0 < β → 0 < Fintype.card ι →
      ∀ {h m : ℝ}, 0 ≤ h → 0 < m → ∀ {e : E}, ‖e‖ = 1 → (∀ i, ⟪η i, e⟫ = 1) →
      Real.tanh (β * m + h) = m →
      Fintype.card ι * (finrank ℝ E : ℝ) ≤ ∑ i, ‖η i‖ ^ 2 →
      ∑ i, ‖η i‖ ^ 4 ≤ Fintype.card ι * (finrank ℝ E : ℝ) ^ 2 →
      (finrank ℝ E : ℝ) ≤ Fintype.card ι * m ^ 4 →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → ∀ {c : E} {D X : ℝ} {A : Set E}, MeasurableSet A → 0 < D →
      (∀ z ∈ A, ∑ i, Real.log (Real.cosh (β * ⟪η i, (ℝ ∙ e).orthogonalScaling s z⟫ + h)) -
          β * Fintype.card ι / 2 * ‖(ℝ ∙ e).orthogonalScaling s z‖ ^ 2 ≤
        Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) - X -
          β * Fintype.card ι * (1 - β * (1 - m ^ 2)) / D * ‖(ℝ ∙ e).orthogonalScaling s z - c‖ ^ 2 +
          β * Fintype.card ι * (1 / 2 - 1 / D) * (1 - s ^ 2) * (‖z‖ ^ 2 - ⟪e, z⟫ ^ 2)) →
      (hopfieldSmoothedGibbs β (fun _ => h) fun i => (ℝ ∙ e).orthogonalScaling s (η i)).real A ≤
        √(s ^ 2 + (1 - s ^ 2) / (1 - β * (1 - m ^ 2))) *
          (L * D) ^ ((finrank ℝ E : ℝ) / 2) * Real.exp (-X) := by
  obtain ⟨L, hL0, hL⟩ := exists_const_measureReal_smoothedGibbs_le_mul_setIntegral.{u, v}
  refine ⟨L / 2, by positivity, ?_⟩
  intro ι E _ _ _ _ _ _ η β hβ hN h m hh hm e he hηe hroot hr2 hr4 hα s hs0 hs1 c D X A hA hD hpt
  have hq : 0 < β * Fintype.card ι := mul_pos hβ (Nat.cast_pos.2 hN)
  have hm2 : 0 ≤ β * (1 - m ^ 2) := mul_nonneg hβ.le
    (sub_nonneg.2 (pow_le_one₀ hm.le (hroot ▸ (Real.tanh_lt_one _).le)))
  have ha0 : 0 < 1 - β * (1 - m ^ 2) := lt_of_lt_of_le (by positivity)
    (Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ hh hm hroot)
  have hηe' : ∀ i, ⟪(ℝ ∙ e).orthogonalScaling s (η i), e⟫ = 1 := fun i => by
    rw [Submodule.inner_orthogonalScaling_left, Submodule.orthogonalScaling_of_mem _
      (Submodule.mem_span_singleton_self e), hηe]
  obtain ⟨hrow2', hrow4'⟩ := scaledRows_conditions he hs0 hs1 η hm2 hr2 hr4
  obtain ⟨a, ha⟩ : ∃ a, a = 1 - β * (1 - m ^ 2) := ⟨_, rfl⟩
  rw [← ha] at ha0 hrow2' ⊢
  obtain ⟨a', ha'⟩ : ∃ a', a' = s ^ 2 * a + (1 - s ^ 2) := ⟨_, rfl⟩
  rw [← ha'] at hrow2'
  have haa' : a ≤ a' := by
    have h1 : 0 ≤ 1 - a := by linarith only [ha, hm2]
    linarith only [ha', mul_nonneg (sub_nonneg.2 (pow_le_one₀ hs0 hs1 (n := 2))) h1]
  have ha'0 : 0 < a' := ha0.trans_le haa'
  have hnum := setIntegral_exp_scaledRows_le he (pow_le_one₀ hs0 hs1) η hq ha0 hD c hA
    (T := Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) - X)
    (by rw [ha]; exact hpt)
  rw [← ha'] at hnum
  refine ((hL (fun i => (ℝ ∙ e).orthogonalScaling s (η i)) hβ hN hh hm he hηe' hroot
    (ha ▸ haa') hrow2' hrow4' hα hA).trans
      (mul_le_mul_of_nonneg_left hnum (by positivity))).trans_eq ?_
  rw [rpow_half_mul_eq_mul_rpow hL0 hD hq ha'0]
  generalize Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) = B
  rw [sub_eq_add_neg B, Real.exp_add, Real.exp_neg B]
  field_simp

end SpinGlasses
