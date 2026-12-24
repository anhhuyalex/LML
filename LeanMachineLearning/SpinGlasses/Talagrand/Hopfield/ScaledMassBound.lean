/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.AxisVarianceIntegral
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PartitionLowerBounds

/-!
# The mass of a region for rows scaled off the axis

Let `η i` be rows in a finite-dimensional inner product space with a unit vector `e` such that
`⟪η i, e⟫ = 1`. For `0 ≤ s ≤ 1` let `S = orthogonalScaling[ℝ ∙ e, s]`, the linear map that fixes `e`
and multiplies the orthogonal complement of `e` by `s`. For the Hopfield model the rows `S (η i)`
have the coupling `β` along the pivot pattern and the coupling `β s²` along all the other patterns.
The case `s = 1` is the original model.

Write `ψ z = ∑ i, log cosh (β ⟪η i, z⟫ + h) - β N ‖z‖² / 2`. The log-weight of the rows `S (η i)` is
`ψ (S z) - β N (1 - s²) (‖z‖² - ⟪e, z⟫²) / 2`.

* `SpinGlasses.sum_log_cosh_scaledRows_sub_eq`: this formula.
* `SpinGlasses.setIntegral_exp_scaledRows_le`: the bound of the unnormalized mass of a region.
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
    ∑ i, Real.log (Real.cosh (β * ⟪orthogonalScaling[ℝ ∙ e, s] (η i), z⟫ + h)) -
        β * Fintype.card ι * ‖z‖ ^ 2 / 2 =
      ∑ i, Real.log (Real.cosh (β * ⟪η i, orthogonalScaling[ℝ ∙ e, s] z⟫ + h)) -
        β * Fintype.card ι / 2 * ‖orthogonalScaling[ℝ ∙ e, s] z‖ ^ 2 -
          β * Fintype.card ι / 2 * (1 - s ^ 2) * (‖z‖ ^ 2 - ⟪e, z⟫ ^ 2) := by
  simp only [inner_smul_id_add_smul_starProjection_left, conj_trivial,
    norm_sq_smul_id_add_smul_starProjection_singleton he]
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
        β * (1 - m ^ 2) * ∑ i, ‖orthogonalScaling[ℝ ∙ e, s] (η i)‖ ^ 2 ∧
      ∑ i, ‖orthogonalScaling[ℝ ∙ e, s] (η i)‖ ^ 4 ≤ Fintype.card ι * (finrank ℝ E : ℝ) ^ 2 := by
  have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith
  refine ⟨?_, (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (norm_smul_id_add_smul_starProjection_le _ (abs_le.2 ⟨by linarith, hs1⟩) (η i)) 4).trans hrow4⟩
  have h1 : s ^ 2 * ∑ i, ‖η i‖ ^ 2 ≤ ∑ i, ‖orthogonalScaling[ℝ ∙ e, s] (η i)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_sq_smul_id_add_smul_starProjection_singleton he]
    exact le_add_of_nonneg_right (mul_nonneg hs2 (sq_nonneg _))
  calc _ = β * (1 - m ^ 2) * (s ^ 2 * (Fintype.card ι * (finrank ℝ E : ℝ))) := by ring
    _ ≤ β * (1 - m ^ 2) * ∑ i, ‖orthogonalScaling[ℝ ∙ e, s] (η i)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hrow2 (sq_nonneg s)).trans h1) hβ

/-- **The unnormalized mass of a region for rows scaled off the axis.** Let `q = β N`, `D > 0`,
`P = q (s² a + (1 - s²)) / D`, and let `∑ i, log cosh (β ⟪η i, S z⟫ + h) - q ‖S z‖² / 2` be at most
`T - q a ‖S z - c‖² / D + q (1 / 2 - 1 / D) (1 - s²) (‖z‖² - ⟪e, z⟫²)` on a measurable set `A`,
where `S = orthogonalScaling[ℝ ∙ e, s]`. Then the integral over `A` of the exponential of the
log-weight of the rows `S (η i)` is at most `exp T √(s² + (1 - s²) / a) (π / P) ^ (dim E / 2)`. -/
theorem setIntegral_exp_scaledRows_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {e : E} (he : ‖e‖ = 1) {s : ℝ} (hs : s ^ 2 ≤ 1) (η : ι → E) {β h a D T : ℝ}
    (hq : 0 < β * Fintype.card ι) (ha : 0 < a) (hD : 0 < D) (c : E) {A : Set E}
    (hA : MeasurableSet A)
    (hpt : ∀ z ∈ A, ∑ i, Real.log (Real.cosh (β * ⟪η i, orthogonalScaling[ℝ ∙ e, s] z⟫ + h)) -
        β * Fintype.card ι / 2 * ‖orthogonalScaling[ℝ ∙ e, s] z‖ ^ 2 ≤
      T - β * Fintype.card ι * a / D * ‖orthogonalScaling[ℝ ∙ e, s] z - c‖ ^ 2 +
        β * Fintype.card ι * (1 / 2 - 1 / D) * (1 - s ^ 2) * (‖z‖ ^ 2 - ⟪e, z⟫ ^ 2)) :
    ∫ z in A, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪orthogonalScaling[ℝ ∙ e, s] (η i), z⟫ + h)) -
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
  refine setIntegral_le_of_le_mul_exp_smul_id_add_smul_starProjection he (by positivity)
    (by positivity) (by rw [hP]; positivity) (Real.exp_pos _).le c hA fun z hz => ?_
  rw [← Real.exp_add, hqdef, sum_log_cosh_scaledRows_sub_eq he, ← hqdef]
  exact Real.exp_le_exp.2 ((sub_le_sub_right (hpt z hz) _).trans_eq (by ring))

/-- The three factors with the exponent `d` in the mass bound multiply to `(L D / 2) ^ d`. -/
private theorem rpow_half_mul_eq_mul_rpow_mul_rpow {L D q a d : ℝ} (hL : 0 < L) (hD : 0 < D)
    (hq : 0 < q) (ha : 0 < a) : (L / 2 * D) ^ d =
      (q / (2 * Real.pi)) ^ d * (L * a) ^ d * (Real.pi / (q * a / D)) ^ d := by
  rw [← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

/-- **The mass of a region for rows scaled off the axis.** There is a universal `L > 0` such that
the following holds. Let `η` be rows with a unit vector `e` with `⟪η i, e⟫ = 1` and with the
row-norm conditions of (4.71), let `β > 0`, `h ≥ 0`, `m = tanh (β m + h) > 0`,
`a = 1 - β (1 - m²)`, `b* = log cosh (β m + h) - β m² / 2` and `dim E ≤ N m⁴`. Let `0 ≤ s ≤ 1`,
`S = orthogonalScaling[ℝ ∙ e, s]`, `D > 0`, and let `A` be a measurable set of points `z` with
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
      (∀ z ∈ A, ∑ i, Real.log (Real.cosh (β * ⟪η i, orthogonalScaling[ℝ ∙ e, s] z⟫ + h)) -
          β * Fintype.card ι / 2 * ‖orthogonalScaling[ℝ ∙ e, s] z‖ ^ 2 ≤
        Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) - X -
          β * Fintype.card ι * (1 - β * (1 - m ^ 2)) / D * ‖orthogonalScaling[ℝ ∙ e, s] z - c‖ ^ 2 +
          β * Fintype.card ι * (1 / 2 - 1 / D) * (1 - s ^ 2) * (‖z‖ ^ 2 - ⟪e, z⟫ ^ 2)) →
      (hopfieldSmoothedGibbs β (fun _ => h) fun i => orthogonalScaling[ℝ ∙ e, s] (η i)).real A ≤
        √(s ^ 2 + (1 - s ^ 2) / (1 - β * (1 - m ^ 2))) *
          (L * D) ^ ((finrank ℝ E : ℝ) / 2) * Real.exp (-X) := by
  obtain ⟨L, hL0, hL⟩ := exists_const_rpow_mul_exp_le_inv_two_pow_mul_sum_exp.{u, v}
  refine ⟨L / 2, by positivity, ?_⟩
  intro ι E _ _ _ _ _ _ η β hβ hN h m hh hm e he hηe hroot hr2 hr4 hα s hs0 hs1 c D X A hA hD hpt
  classical
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hm2 : 0 ≤ β * (1 - m ^ 2) := mul_nonneg hβ.le
    (sub_nonneg.2 (pow_le_one₀ hm.le (hroot ▸ (Real.tanh_lt_one _).le)))
  have ha0 : 0 < 1 - β * (1 - m ^ 2) := lt_of_lt_of_le (by positivity)
    (Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ hh hm hroot)
  have hηe' : ∀ i, ⟪orthogonalScaling[ℝ ∙ e, s] (η i), e⟫ = 1 := fun i => by
    rw [inner_smul_id_add_smul_starProjection_left, smul_id_add_smul_starProjection_of_mem _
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
  -- the partition function from below
  have hden := hL (fun i => orthogonalScaling[ℝ ∙ e, s] (η i)) hβ hN hh hm he hηe' hroot
    (ha ▸ haa') hrow2' hrow4' hα
  rw [inv_two_pow_mul_sum_exp_eq _ hβ hN (fun _ => h)] at hden
  have hIpos := integral_exp_pos
    (integrable_exp_and_sum_exp_eq_integral (fun i => orthogonalScaling[ℝ ∙ e, s] (η i)) hβ hN
      fun _ => h).1
  rw [measureReal_hopfield_gibbs_map_conv_gaussian _ hβ hN (fun _ => h) hA, div_le_iff₀ hIpos]
  set I : ℝ := ∫ z, Real.exp (∑ i,
    Real.log (Real.cosh (β * ⟪orthogonalScaling[ℝ ∙ e, s] (η i), z⟫ + h)) -
    β * Fintype.card ι * ‖z‖ ^ 2 / 2) with hI
  set q : ℝ := β * Fintype.card ι with hq
  have hq0 : 0 < q := by positivity
  -- the numerator from above
  refine (setIntegral_exp_scaledRows_le he (pow_le_one₀ hs0 hs1) η hq0 ha0 hD c hA
    (T := Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) - X)
    (by rw [ha]; exact hpt)).trans ?_
  rw [Real.rpow_neg (by positivity), inv_mul_le_iff₀ (by positivity)] at hden
  rw [sub_eq_add_neg _ X, Real.exp_add, ← ha', rpow_half_mul_eq_mul_rpow_mul_rpow hL0 hD hq0 ha'0]
  calc _ = Real.exp (Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2)) *
        (Real.exp (-X) * √(s ^ 2 + (1 - s ^ 2) / a) *
          (Real.pi / (q * a' / D)) ^ ((finrank ℝ E : ℝ) / 2)) := by ring
    _ ≤ (L * a') ^ ((finrank ℝ E : ℝ) / 2) * ((q / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) * I) *
        (Real.exp (-X) * √(s ^ 2 + (1 - s ^ 2) / a) *
          (Real.pi / (q * a' / D)) ^ ((finrank ℝ E : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hden (by positivity)
    _ = _ := by ring

end SpinGlasses
