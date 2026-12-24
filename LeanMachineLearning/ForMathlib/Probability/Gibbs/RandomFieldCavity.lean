/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Artanh
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.RadialAntitone
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiSum
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MonotoneRecursiveDistributionalEquation
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.RecursiveDistributionalEquation
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.DensityBounds
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# The cavity equation of the random field Ising model with Gaussian fields

On a random regular graph every node has `n` further neighbours, a centred Gaussian field `h`, and
sends `g (h + ∑ i, u i)` for the messages `u i` of its children; at zero temperature `g` clips to
`[-1, 1]`, and at positive temperature `g y = artanh (tanh J * tanh y)`. The invariant laws of the
messages decide between the paramagnet and the ferromagnet (Krzakala–Zdeborová, Exercise 4.2,
parts 2 and 4; the notes treat this numerically). Here are proved bounds on both sides.

## Main results

* `MeasureTheory.existsUnique_isFixedPt_gaussianCavity`: if `g' ≤ w` with `w` symmetric
  nonincreasing and `n * 𝔼 w h < 1`, there is exactly one invariant law.
* `MeasureTheory.map_neg_eq_of_isFixedPt_gaussianCavity`: it is symmetric, so the magnetization
  vanishes.
* `MeasureTheory.existsUnique_isFixedPt_zeroTemperature`: the zero temperature case, for
  `2 n² < π v`.
* `MeasureTheory.existsUnique_isFixedPt_positiveTemperature`: the case of finite coupling.
* `MeasureTheory.exists_isFixedPt_zeroTemperature_magnetized`: at zero temperature with `n = 3`
  and variance `v ≤ 1 / 8` there is an invariant law with magnetization at least `4 / 5`.
-/

@[expose] public section

open ProbabilityTheory Real Set Finset
open scoped ENNReal NNReal

namespace MeasureTheory

/-- **Lipschitz continuity on average.** If the increments of `g` are dominated by those of a
symmetric nonincreasing density `w`, then a centred Gaussian shift makes `g` Lipschitz in mean
with constant `𝔼 w`. -/
theorem integral_abs_comp_add_sub_gaussianReal_le (v : ℝ≥0) {g w : ℝ → ℝ} (hg : Measurable g)
    {B : ℝ} (hgB : ∀ y, |g y| ≤ B) (hw : ∀ y z, |y| ≤ |z| → w z ≤ w y) (hw0 : ∀ y, 0 ≤ w y)
    (hwm : Measurable w) {C : ℝ} (hwC : ∀ y, w y ≤ C)
    (hgw : ∀ a b, a ≤ b → |g b - g a| ≤ ∫ y in a..b, w y) (a b : ℝ) :
    ∫ h, |g (h + a) - g (h + b)| ∂gaussianReal 0 v ≤
      (∫ h, w h ∂gaussianReal 0 v) * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · simp only [abs_sub_comm (g (_ + a)), abs_sub_comm a]
    exact this b a (le_of_not_ge hab)
  have hC : ∀ y, ‖w y‖ ≤ C := fun y => (Real.norm_of_nonneg (hw0 y)).trans_le (hwC y)
  set γ := gaussianReal 0 v with hγ
  have hF : Integrable (Function.uncurry fun h s => w (h + s))
      (γ.prod (volume.restrict (uIoc a b))) := by
    have : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
      isFiniteMeasure_restrict.2 (by rw [uIoc_of_le hab]; exact measure_Ioc_lt_top.ne)
    exact .of_bound (hwm.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable C
      (ae_of_all _ fun _ => hC _)
  have hstep : ∀ h, |g (h + a) - g (h + b)| ≤ ∫ s in a..b, w (h + s) := fun h => by
    rw [abs_sub_comm, intervalIntegral.integral_comp_add_left]
    exact hgw _ _ (add_le_add le_rfl hab)
  have hint : Integrable (fun h => |g (h + a) - g (h + b)|) γ := by
    refine .of_bound (((hg.comp (measurable_id.add_const a)).sub
      (hg.comp (measurable_id.add_const b))).norm.aestronglyMeasurable) (B + B)
      (ae_of_all _ fun h => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hgB _) (hgB _))
  have hint' : Integrable (fun h => ∫ s in a..b, w (h + s)) γ := by
    simp only [intervalIntegral.integral_of_le hab]
    rw [uIoc_of_le hab] at hF
    exact hF.integral_prod_left
  calc ∫ h, |g (h + a) - g (h + b)| ∂γ
      ≤ ∫ h, (∫ s in a..b, w (h + s)) ∂γ := integral_mono hint hint' hstep
    _ = ∫ s in a..b, ∫ h, w (h + s) ∂γ :=
        (intervalIntegral_integral_swap (f := fun s h => w (h + s)) hF.swap).symm
    _ ≤ ∫ _ in a..b, ∫ h, w h ∂γ := by
        refine intervalIntegral.integral_mono_on hab ?_ intervalIntegrable_const fun s _ =>
          integral_comp_add_gaussianReal_le v hw hwm (C := C)
            (fun y => (Real.norm_eq_abs _).symm.trans_le (hC y)) s
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        rw [uIoc_of_le hab] at hF
        exact hF.integral_prod_right
    _ = (∫ h, w h ∂γ) * |a - b| := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab), mul_comm]
        exact intervalIntegral.integral_const _

/-- **The paramagnetic side**: if `n * 𝔼 w h < 1`, where the increments of `g` are dominated by
the symmetric nonincreasing density `w`, then exactly one law of messages is invariant. -/
theorem existsUnique_isFixedPt_gaussianCavity (v : ℝ≥0) {g w : ℝ → ℝ} (hg : Continuous g)
    {B : ℝ} (hgB : ∀ y, |g y| ≤ B) (hw : ∀ y z, |y| ≤ |z| → w z ≤ w y) (hw0 : ∀ y, 0 ≤ w y)
    (hwm : Measurable w) {C : ℝ} (hwC : ∀ y, w y ≤ C)
    (hgw : ∀ a b, a ≤ b → |g b - g a| ≤ ∫ y in a..b, w y) (n : ℕ)
    (hq : (n : ℝ) * ∫ h, w h ∂gaussianReal 0 v < 1) :
    ∃! μ : Measure ℝ, (IsProbabilityMeasure μ ∧ μ (Icc (-B) B) = 1) ∧
      ((gaussianReal 0 v).prod (Measure.pi fun _ : Fin n => μ)).map
        (fun p => g (p.1 + ∑ i, p.2 i)) = μ := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hgB 0)
  set c := ∫ h, w h ∂gaussianReal 0 v with hc
  have hc0 : 0 ≤ c := integral_nonneg hw0
  have hF : Measurable fun p : ℝ × (Fin n → ℝ) => g (p.1 + ∑ i, p.2 i) := by
    have := hg.measurable
    fun_prop
  have hlip : ∀ u u' : Fin n → ℝ,
      ∫⁻ h, edist (g (h + ∑ i, u i)) (g (h + ∑ i, u' i)) ∂gaussianReal 0 v ≤
        ∑' i, ENNReal.ofReal c * edist (u i) (u' i) := fun u u' => by
    have hint : Integrable (fun h => |g (h + ∑ i, u i) - g (h + ∑ i, u' i)|)
        (gaussianReal 0 v) := by
      refine .of_bound (((hg.comp (continuous_id.add continuous_const)).sub
        (hg.comp (continuous_id.add continuous_const))).norm.aestronglyMeasurable) (B + B)
        (ae_of_all _ fun h => ?_)
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hgB _) (hgB _))
    simp only [edist_dist, Real.dist_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => abs_nonneg _),
      tsum_fintype]
    simp only [← ENNReal.ofReal_mul hc0]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg hc0 (abs_nonneg _), ← mul_sum]
    refine ENNReal.ofReal_le_ofReal ((integral_abs_comp_add_sub_gaussianReal_le v hg.measurable
      hgB hw hw0 hwm hwC hgw _ _).trans (mul_le_mul_of_nonneg_left ?_ hc0))
    rw [← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have key := existsUnique_isFixedPt_map_prod_infinitePi (ρ := gaussianReal 0 v) (ι := Fin n)
    (F := fun h u => g (h + ∑ i, u i)) (K := Icc (-B) B) (q := fun _ => ENNReal.ofReal c) hF
    isCompact_Icc measurableSet_Icc ⟨0, by simpa using hB⟩
    (fun h u _ => abs_le.1 (hgB _)) (fun u u' _ _ => hlip u u') (by
      rw [tsum_fintype, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_lt_one]
      exact hq)
  refine (existsUnique_congr fun μ => and_congr_right fun h => ?_).1 key
  have := h.1
  rw [Measure.infinitePi_eq_pi]

/-- A centred field and an odd node function: the recursion commutes with the spin flip. -/
theorem map_prod_pi_comp_add_sum_map_neg {ι : Type*} [Fintype ι] {ρ μ : Measure ℝ} [SigmaFinite μ]
    [SigmaFinite (μ.map Neg.neg)] (hρ : ρ.map Neg.neg = ρ) {g : ℝ → ℝ}
    (hg : Measurable g) (hodd : ∀ y, g (-y) = -g y) :
    (ρ.prod (Measure.pi fun _ : ι => μ.map Neg.neg)).map (fun p => g (p.1 + ∑ i, p.2 i)) =
      ((ρ.prod (Measure.pi fun _ : ι => μ)).map (fun p => g (p.1 + ∑ i, p.2 i))).map
        Neg.neg := by
  have hF : Measurable fun p : ℝ × (ι → ℝ) => g (p.1 + ∑ i, p.2 i) := by fun_prop
  have hflip : Measurable fun u : ι → ℝ => fun i => -u i := by fun_prop
  have h1 : ρ.prod (Measure.pi fun _ : ι => μ.map Neg.neg) =
      (ρ.prod (Measure.pi fun _ : ι => μ)).map (Prod.map Neg.neg fun u i => -u i) := by
    rw [← Measure.map_prod_map _ _ measurable_neg hflip, hρ,
      Measure.pi_map_pi (f := fun _ => Neg.neg) fun _ => measurable_neg.aemeasurable]
  rw [h1, Measure.map_map hF (measurable_neg.prodMap hflip), Measure.map_map measurable_neg hF]
  congr 1
  funext p
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, sum_neg_distrib, ← neg_add, hodd]

/-- **The magnetization vanishes on the paramagnetic side**: the invariant law is symmetric. -/
theorem map_neg_eq_of_isFixedPt_gaussianCavity (v : ℝ≥0) {g w : ℝ → ℝ} (hg : Continuous g)
    (hodd : ∀ y, g (-y) = -g y) {B : ℝ} (hgB : ∀ y, |g y| ≤ B)
    (hw : ∀ y z, |y| ≤ |z| → w z ≤ w y) (hw0 : ∀ y, 0 ≤ w y) (hwm : Measurable w) {C : ℝ}
    (hwC : ∀ y, w y ≤ C) (hgw : ∀ a b, a ≤ b → |g b - g a| ≤ ∫ y in a..b, w y) (n : ℕ)
    (hq : (n : ℝ) * ∫ h, w h ∂gaussianReal 0 v < 1) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (-B) B) = 1)
    (hfix : ((gaussianReal 0 v).prod (Measure.pi fun _ : Fin n => μ)).map
      (fun p => g (p.1 + ∑ i, p.2 i)) = μ) : μ.map Neg.neg = μ := by
  have : IsProbabilityMeasure (μ.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).2 inferInstance
  obtain ⟨ν, -, huniq⟩ := existsUnique_isFixedPt_gaussianCavity v hg hgB hw hw0 hwm hwC hgw n hq
  have h1 : μ.map Neg.neg = ν := by
    refine huniq _ ⟨⟨this, ?_⟩, ?_⟩
    · rw [Measure.map_apply measurable_neg measurableSet_Icc, neg_preimage, neg_Icc, neg_neg]
      exact hμ
    · rw [map_prod_pi_comp_add_sum_map_neg (by rw [gaussianReal_map_neg, neg_zero])
        hg.measurable hodd, hfix]
  rw [h1, ← huniq μ ⟨⟨inferInstance, hμ⟩, hfix⟩]

/-- The increments of the clip to `[-1, 1]` are at most those of the primitive of the indicator of
`(-1, 1)`. -/
private theorem abs_clip_sub_clip_le_integral_indicator {a b : ℝ} (hab : a ≤ b) :
    |max (-1) (min b 1) - max (-1) (min a 1)| ≤
      ∫ y in a..b, (Set.Ioo (-1 : ℝ) 1).indicator 1 y := by
  have hmono : max (-1) (min a 1) ≤ max (-1) (min b 1) := max_le_max le_rfl (min_le_min hab le_rfl)
  have hvol : ∫ y in a..b, (Set.Ioo (-1 : ℝ) 1).indicator 1 y =
      volume.real (Set.Ioc a b ∩ Set.Ioo (-1) 1) := by
    rw [intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Ioo]
    simp
  have hsub : Set.Ioo (max a (-1)) (min b 1) ⊆ Set.Ioc a b ∩ Set.Ioo (-1) 1 := fun y hy => by
    rw [Set.mem_Ioo, max_lt_iff, lt_min_iff] at hy
    exact ⟨⟨hy.1.1, hy.2.1.le⟩, hy.1.2, hy.2.2⟩
  have hle := measureReal_mono (μ := volume) hsub
    (measure_ne_top_of_subset inter_subset_right measure_Ioo_lt_top.ne)
  rw [Real.volume_real_Ioo] at hle
  rw [abs_of_nonneg (sub_nonneg.2 hmono), hvol]
  refine le_trans ?_ hle
  rcases le_total a (-1) with h1 | h1 <;> rcases le_total b 1 with h2 | h2 <;>
    simp only [max_def, min_def] <;> split_ifs <;> linarith

/-- **The paramagnet at zero temperature** (Krzakala–Zdeborová, Exercise 4.2 (2)): for fields of
variance `v` with `2 n² < π v` exactly one law of messages is invariant. For `n = 3` this covers
`v > 18 / π`. -/
theorem existsUnique_isFixedPt_zeroTemperature {v : ℝ≥0} {n : ℕ} (hv : 2 * (n : ℝ) ^ 2 < π * v) :
    ∃! μ : Measure ℝ, (IsProbabilityMeasure μ ∧ μ (Icc (-1) 1) = 1) ∧
      ((gaussianReal 0 v).prod (Measure.pi fun _ : Fin n => μ)).map
        (fun p => max (-1) (min (p.1 + ∑ i, p.2 i) 1)) = μ := by
  have hv0 : v ≠ 0 := fun h => by
    rw [h, NNReal.coe_zero, mul_zero] at hv
    exact absurd hv (not_lt.2 (by positivity))
  set w : ℝ → ℝ := (Set.Ioo (-1) 1).indicator 1 with hwdef
  have hwm : Measurable w := measurable_one.indicator measurableSet_Ioo
  have hw01 : ∀ y, 0 ≤ w y ∧ w y ≤ 1 := fun y => by
    simp only [hwdef, indicator_apply, Pi.one_apply]
    split_ifs <;> norm_num
  refine existsUnique_isFixedPt_gaussianCavity v (g := fun y => max (-1) (min y 1)) (w := w)
    (by fun_prop) (fun y => abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩)
    (fun y z h => ?_) (fun y => (hw01 y).1) hwm (fun y => (hw01 y).2) (fun a b hab => ?_) n ?_
  · simp only [hwdef, indicator_apply, Set.mem_Ioo, ← abs_lt, Pi.one_apply]
    split_ifs with h1 h2 h2
    exacts [le_rfl, absurd (h.trans_lt h1) h2, zero_le_one, le_rfl]
  · exact abs_clip_sub_clip_le_integral_indicator hab
  · -- the mass of `(-1, 1)` is at most `2 / √(2 π v)`
    have hmass : ∫ h, w h ∂gaussianReal 0 v ≤ 2 * (√(2 * π * v))⁻¹ := by
      rw [hwdef, integral_indicator_one measurableSet_Ioo, mul_comm]
      refine (ENNReal.toReal_mono ?_ (gaussianReal_le_smul_volume 0 hv0 _)).trans_eq ?_ <;>
        rw [smul_apply, Real.volume_Ioo, ENNReal.smul_def, smul_eq_mul]
      · exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
      · rw [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal _ (by positivity)]
        norm_num
    have hpos : (0 : ℝ) < √(2 * π * v) := by
      have : (0 : ℝ) < v := by positivity
      positivity
    have hlt : 2 * (n : ℝ) < √(2 * π * v) := by
      rw [Real.lt_sqrt (by positivity)]
      nlinarith
    refine (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg n)).trans_lt ?_
    rw [← mul_assoc, ← div_eq_mul_inv, div_lt_one hpos, mul_comm]
    exact hlt

/-- **The paramagnet at positive temperature** (Krzakala–Zdeborová, Exercise 4.2 (4)): if
`n * |tanh J| * 𝔼 [(1 - tanh² h) / (1 - tanh² J tanh² h)] < 1` exactly one law of messages is
invariant. -/
theorem existsUnique_isFixedPt_positiveTemperature (v : ℝ≥0) (J : ℝ) {n : ℕ}
    (hq : (n : ℝ) * ∫ h, (1 - (tanh J * tanh h) ^ 2)⁻¹ * (|tanh J| * (1 - tanh h ^ 2))
      ∂gaussianReal 0 v < 1) :
    ∃! μ : Measure ℝ, (IsProbabilityMeasure μ ∧ μ (Icc (-|J|) |J|) = 1) ∧
      ((gaussianReal 0 v).prod (Measure.pi fun _ : Fin n => μ)).map
        (fun p => artanh (tanh J * tanh (p.1 + ∑ i, p.2 i))) = μ := by
  have ht : |tanh J| ≤ 1 := (abs_tanh_lt_one J).le
  have hsq : ∀ y, tanh y ^ 2 < 1 := fun y => by
    rw [sq_lt_one_iff_abs_lt_one]
    exact abs_tanh_lt_one y
  have hpos : ∀ y, 0 < 1 - (tanh J * tanh y) ^ 2 := fun y => by
    have := mul_tanh_mem_Ioo ht y
    nlinarith [this.1, this.2]
  set w : ℝ → ℝ := fun y => (1 - (tanh J * tanh y) ^ 2)⁻¹ * (|tanh J| * (1 - tanh y ^ 2)) with hwdef
  have hw0 : ∀ y, 0 ≤ w y := fun y => mul_nonneg (inv_nonneg.2 (hpos y).le)
    (mul_nonneg (abs_nonneg _) (sub_nonneg.2 (hsq y).le))
  have ht2 : tanh J ^ 2 ≤ 1 := (hsq J).le
  have hle : ∀ y, 1 - tanh y ^ 2 ≤ 1 - (tanh J * tanh y) ^ 2 := fun y => by
    rw [mul_pow]
    exact sub_le_sub_left (mul_le_of_le_one_left (sq_nonneg _) ht2) _
  have hwC : ∀ y, w y ≤ 1 := fun y => by
    rw [hwdef]
    dsimp only
    rw [inv_mul_le_iff₀ (hpos y), mul_one]
    exact (mul_le_of_le_one_left (sub_nonneg.2 (hsq y).le) ht).trans (hle y)
  have hwm : Measurable w := by fun_prop
  have hwc : Continuous w := by
    refine Continuous.mul (Continuous.inv₀ ?_ fun y => (hpos y).ne') ?_ <;> fun_prop
  have hd := hasDerivAt_artanh_mul_tanh ht
  refine existsUnique_isFixedPt_gaussianCavity v (g := fun y => artanh (tanh J * tanh y)) (w := w)
    (continuous_iff_continuousAt.2 fun y => (hd y).continuousAt)
    (fun y => abs_artanh_tanh_mul_tanh_le J y) (fun y z h => ?_) hw0 hwm hwC (fun a b hab => ?_)
    n (by simpa only [hwdef] using hq)
  · have hs : tanh y ^ 2 ≤ tanh z ^ 2 := sq_le_sq.2 (abs_tanh_le_abs_tanh.2 h)
    simp only [hwdef]
    rw [inv_mul_le_iff₀ (hpos z), ← mul_assoc, mul_comm _ (_⁻¹), mul_assoc,
      le_inv_mul_iff₀ (hpos y)]
    have hkey : 0 ≤ (tanh z ^ 2 - tanh y ^ 2) * (1 - tanh J ^ 2) * |tanh J| :=
      mul_nonneg (mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 ht2)) (abs_nonneg _)
    simp only [mul_pow]
    nlinarith [hkey]
  · have hFTC : ∫ y in a..b, (1 - (tanh J * tanh y) ^ 2)⁻¹ * (tanh J * (1 - tanh y ^ 2)) =
        artanh (tanh J * tanh b) - artanh (tanh J * tanh a) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
        (Continuous.intervalIntegrable ?_ _ _)
      refine Continuous.mul (Continuous.inv₀ ?_ fun y => (hpos y).ne') ?_ <;> fun_prop
    rw [← hFTC]
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans_eq
      (intervalIntegral.integral_congr fun y _ => ?_)
    rw [hwdef]
    dsimp only
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 (hpos y).le),
      abs_of_nonneg (sub_nonneg.2 (hsq y).le)]

/-- **Gaussian tail bound, lower side**: a centered real Gaussian of variance `v` exceeds `-t`,
`t ≥ 0`, with probability at least `1 - exp (-t² / (2 v))`. -/
theorem one_sub_exp_le_measureReal_Ici_neg_gaussianReal (v : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    1 - rexp (-t ^ 2 / (2 * v)) ≤ (gaussianReal 0 v).real (Ici (-t)) := by
  have h3 := measureReal_union_le (μ := gaussianReal 0 v) (Iic (-t)) (Ici (-t))
  have h4 := measureReal_Iic_gaussianReal_le v (neg_nonpos.2 ht)
  rw [Iic_union_Ici, probReal_univ] at h3
  rw [neg_sq] at h4
  linarith

/-- A centered Gaussian of variance `v ≤ 1 / 8` exceeds `-1` with probability at least `49 / 50`
(the upper tail beyond `1` is at most `exp (-1 / (2 v)) ≤ exp (-4) ≤ 1 / 50`). -/
theorem measureReal_Ici_neg_one_gaussianReal_ge {v : ℝ≥0} (hv0 : v ≠ 0) (hv : v ≤ 1 / 8) :
    49 / 50 ≤ (gaussianReal 0 v).real (Ici (-1)) := by
  refine le_trans ?_ (one_sub_exp_le_measureReal_Ici_neg_gaussianReal v zero_le_one)
  have hv' : (v : ℝ) ≤ 1 / 8 := by exact_mod_cast hv
  have hvpos : (0 : ℝ) < v := by positivity
  have h4 : -1 ^ 2 / (2 * (v : ℝ)) ≤ -4 := by
    rw [one_pow, div_le_iff₀ (by positivity)]
    linarith
  have he : (50 : ℝ) ≤ rexp 4 := by
    have h1 := exp_one_gt_d9
    have h2 : rexp 4 = rexp 1 ^ 4 := by
      rw [← exp_natCast_mul]
      norm_num
    rw [h2]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h1.le 4)
    norm_num
  have h5 : rexp (-1 ^ 2 / (2 * (v : ℝ))) ≤ 1 / 50 := by
    refine (exp_le_exp.2 h4).trans ?_
    rw [exp_neg, one_div]
    exact inv_anti₀ (by norm_num) he
  linarith

/-- **Integrating out a field in front of a clamped sum** (three atoms): for a monotone continuous
`g` on `[-1, 1]` and a probability law `γ` of the field `h`, clamping `h + s` to `[-1, 1]` gives
`𝔼 g ≥ g(-1) + (g(0) - g(-1)) P(h ≥ -s) + (g(1) - g(0)) P(h ≥ 1 - s)`. -/
theorem integral_projIcc_add_ge {γ : Measure ℝ} [IsProbabilityMeasure γ]
    (g : Icc (-1 : ℝ) 1 → ℝ) (hg : Continuous g) (hgm : Monotone g) (s : ℝ) :
    g ⟨-1, by norm_num⟩ + (g ⟨0, by norm_num⟩ - g ⟨-1, by norm_num⟩) * γ.real (Ici (-s)) +
      (g ⟨1, by norm_num⟩ - g ⟨0, by norm_num⟩) * γ.real (Ici (1 - s)) ≤
      ∫ h, g (projIcc (-1) 1 (by norm_num) (h + s)) ∂γ := by
  have h11 : (-1 : ℝ) ≤ 1 := by norm_num
  set y₀ : Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩ with hy₀
  set y₁ : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩ with hy₁
  set y₂ : Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩ with hy₂
  have h01 : g y₀ ≤ g y₁ := hgm (Subtype.coe_le_coe.1 (by norm_num [hy₀, hy₁]))
  have h12 : g y₁ ≤ g y₂ := hgm (Subtype.coe_le_coe.1 (by norm_num [hy₁, hy₂]))
  -- the clamped sum is above each of the three points as soon as the sum is
  have hP {y : Icc (-1 : ℝ) 1} {h : ℝ} (hy : (y : ℝ) ≤ h + s) :
      g y ≤ g (projIcc (-1) 1 h11 (h + s)) := hgm (Subtype.coe_le_coe.1 (by
    rw [coe_projIcc]
    exact le_max_of_le_right (le_min y.property.2 hy)))
  have hpt (h : ℝ) : g y₀ + (g y₁ - g y₀) * (Ici (-s)).indicator 1 h +
      (g y₂ - g y₁) * (Ici (1 - s)).indicator 1 h ≤ g (projIcc (-1) 1 h11 (h + s)) := by
    simp only [indicator_apply, Set.mem_Ici, Pi.one_apply]
    split_ifs with h1 h2 h2
    · linarith [hP (y := y₂) (h := h) (by linarith)]
    · linarith [hP (y := y₁) (h := h) (by linarith)]
    · linarith
    · linarith [hgm (show y₀ ≤ projIcc (-1) 1 h11 (h + s) from (projIcc _ _ h11 _).property.1)]
  have hi (t c : ℝ) : Integrable (fun h => c * (Ici t).indicator (1 : ℝ → ℝ) h) γ :=
    ((integrable_const 1).indicator measurableSet_Ici).const_mul c
  have hi0 : Integrable (fun h => g y₀ + (g y₁ - g y₀) * (Ici (-s)).indicator (1 : ℝ → ℝ) h) γ :=
    (integrable_const _).add (hi _ _)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hgi : Integrable (fun h => g (projIcc (-1) 1 h11 (h + s))) γ :=
    .of_bound (hg.measurable.comp (continuous_projIcc.measurable.comp
      (by fun_prop))).aestronglyMeasurable C (ae_of_all _ fun _ => hC _ (Set.mem_univ _))
  refine le_of_eq_of_le ?_ (integral_mono (hi0.add (hi (1 - s) (g y₂ - g y₁))) hgi hpt)
  simp only [Pi.add_apply]
  rw [integral_add hi0 (hi _ _), integral_add (integrable_const _) (hi _ _)]
  simp only [integral_const_mul, integral_indicator_one measurableSet_Ici, integral_const,
    probReal_univ, one_smul]

/-- A sum over the triples of an index is a triple sum. -/
private theorem sum_fin_three_pi {κ : Type*} [Fintype κ] (f : (Fin 3 → κ) → ℝ) :
    ∑ q, f q = ∑ i, ∑ j, ∑ k, f ![i, j, k] := by
  rw [← (Fin.consEquiv fun _ : Fin 3 => κ).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [← (Fin.consEquiv fun _ : Fin 2 => κ).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [← (Fin.consEquiv fun _ : Fin 1 => κ).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_unique]
  exact congrArg f (funext fun l => by fin_cases l <;> rfl)

/-- **One step of the zero temperature recursion from three atoms.** Let the three messages be
independent with the values `-1`, `0`, `1` of probabilities `1 / 20`, `1 / 10`, `17 / 20`. For
Gaussian fields of variance `v ≤ 1 / 8` the clamped sum of the field and the messages is above
this law in the stochastic order. -/
private theorem le_sum_integral_projIcc_add_gaussianReal {v : ℝ≥0} (hv0 : v ≠ 0) (hv : v ≤ 1 / 8)
    (g : Icc (-1 : ℝ) 1 → ℝ) (hg : Continuous g) (hgm : Monotone g) :
    g ⟨-1, by norm_num⟩ + 19 / 20 * (g ⟨0, by norm_num⟩ - g ⟨-1, by norm_num⟩) +
        17 / 20 * (g ⟨1, by norm_num⟩ - g ⟨0, by norm_num⟩) ≤
      ∑ q : Fin 3 → Fin 3, (∏ l, ![(1 : ℝ) / 20, 1 / 10, 17 / 20] (q l)) *
        ∫ h, g (projIcc (-1) 1 (by norm_num) (h + ∑ l, ![(-1 : ℝ), 0, 1] (q l)))
          ∂gaussianReal 0 v := by
  set γ := gaussianReal 0 v with hγ
  set wt : Fin 3 → ℝ := ![1 / 20, 1 / 10, 17 / 20] with hwt
  set x : Fin 3 → ℝ := ![-1, 0, 1] with hx
  set d₀ := g ⟨0, by norm_num⟩ - g ⟨-1, by norm_num⟩ with hd₀
  set d₁ := g ⟨1, by norm_num⟩ - g ⟨0, by norm_num⟩ with hd₁
  have hd₀0 : 0 ≤ d₀ := sub_nonneg.2 (hgm (show (-1 : ℝ) ≤ 0 by norm_num))
  have hd₁0 : 0 ≤ d₁ := sub_nonneg.2 (hgm (show (0 : ℝ) ≤ 1 by norm_num))
  have hwt0 : ∀ i, 0 ≤ wt i := fun i => by
    fin_cases i <;> norm_num [hwt]
  -- lower bounds on the tails of the field
  have hhalf : 1 / 2 ≤ γ.real (Ici 0) := by
    rw [hγ, measureReal_def, TauCeti.Probability.gaussianReal_zero_Ici_zero hv0]
    simp
  set L : ℝ → ℝ := fun t => if t ≤ -1 then 49 / 50 else if t ≤ 0 then 1 / 2 else 0 with hL
  have hLle : ∀ t, L t ≤ γ.real (Ici t) := fun t => by
    simp only [hL]
    split_ifs with h1 h2
    · exact (measureReal_Ici_neg_one_gaussianReal_ge hv0 hv).trans
        (measureReal_mono (Ici_subset_Ici.2 h1))
    · exact hhalf.trans (measureReal_mono (Ici_subset_Ici.2 h2))
    · exact measureReal_nonneg
  -- integrating out the field
  have hfield : ∀ s : ℝ, g ⟨-1, by norm_num⟩ + d₀ * L (-s) + d₁ * L (1 - s) ≤
      ∫ h, g (projIcc (-1) 1 (by norm_num) (h + s)) ∂γ := fun s =>
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hLle _) hd₀0))
      (mul_le_mul_of_nonneg_left (hLle _) hd₁0)).trans (integral_projIcc_add_ge g hg hgm s)
  refine le_trans ?_ (sum_le_sum fun q _ =>
    mul_le_mul_of_nonneg_left (hfield _) (prod_nonneg fun l _ => hwt0 _))
  -- the finite computation
  have h1 : ∑ q : Fin 3 → Fin 3, ∏ l, wt (q l) = 1 := by
    rw [← Fintype.prod_sum fun (_ : Fin 3) i => wt i]
    norm_num [Fin.sum_univ_three, hwt]
  have hE0 : 19 / 20 ≤ ∑ q : Fin 3 → Fin 3, (∏ l, wt (q l)) * L (-∑ l, x (q l)) := by
    rw [sum_fin_three_pi]
    simp only [Fin.sum_univ_three, Fin.prod_univ_three, hwt, hx, hL]
    norm_num
  have hE1 : 17 / 20 ≤ ∑ q : Fin 3 → Fin 3, (∏ l, wt (q l)) * L (1 - ∑ l, x (q l)) := by
    rw [sum_fin_three_pi]
    simp only [Fin.sum_univ_three, Fin.prod_univ_three, hwt, hx, hL]
    norm_num
  simp only [mul_add, sum_add_distrib, ← sum_mul, h1, one_mul, mul_left_comm _ d₀,
    mul_left_comm _ d₁, ← mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left hE0 hd₀0, mul_le_mul_of_nonneg_left hE1 hd₁0]

/-- An invariant law on `[-1, 1]` of the zero temperature recursion is an invariant law on `ℝ`. -/
private theorem map_val_isFixedPt_clip {γ : Measure ℝ} {n : ℕ}
    {μ : Measure (Icc (-1 : ℝ) 1)} [IsProbabilityMeasure μ] {h11 : (-1 : ℝ) ≤ 1}
    (hfix : (γ.prod (Measure.pi fun _ : Fin n => μ)).map
      (fun p => projIcc (-1) 1 h11 (p.1 + ∑ i, (p.2 i : ℝ))) = μ) :
    (γ.prod (Measure.pi fun _ : Fin n => μ.map Subtype.val)).map
      (fun p => max (-1) (min (p.1 + ∑ i, p.2 i) 1)) = μ.map Subtype.val := by
  have hval : Measurable (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) := measurable_subtypeVal
  have hflip : Measurable fun u : Fin n → Icc (-1 : ℝ) 1 => fun l => (u l : ℝ) := by fun_prop
  have hP : Measurable fun p : ℝ × (Fin n → Icc (-1 : ℝ) 1) =>
      projIcc (-1) 1 h11 (p.1 + ∑ i, (p.2 i : ℝ)) :=
    continuous_projIcc.measurable.comp (by fun_prop)
  have hpm : Measure.pi (fun _ : Fin n => μ.map Subtype.val) =
      (Measure.pi fun _ : Fin n => μ).map (fun u l => (u l : ℝ)) :=
    (Measure.pi_map_pi (f := fun _ => Subtype.val) fun _ => hval.aemeasurable).symm
  have h1 : γ.prod (Measure.pi fun _ : Fin n => μ.map Subtype.val) =
      (γ.prod (Measure.pi fun _ : Fin n => μ)).map (Prod.map id fun u l => (u l : ℝ)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hflip, Measure.map_id, hpm]
  conv_rhs => rw [← hfix]
  rw [h1, Measure.map_map (by fun_prop) (measurable_id.prodMap hflip),
    Measure.map_map hval hP]
  congr 1
  funext p
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, coe_projIcc]
  rw [min_comm]

/-- The mean of a continuous function of the image of a product measure in a compact space is an
iterated integral. -/
private theorem integral_map_prod_of_compactSpace {Ω Y K : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {γ : Measure Ω} [IsProbabilityMeasure γ] {η : Measure Y} [IsProbabilityMeasure η]
    {F : Ω → Y → K} (hF : Measurable fun p : Ω × Y => F p.1 p.2) {g : K → ℝ} (hg : Continuous g) :
    ∫ x, g x ∂(γ.prod η).map (fun p => F p.1 p.2) = ∫ y, ∫ h, g (F h y) ∂γ ∂η := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hint : Integrable (fun p : Ω × Y => g (F p.1 p.2)) (γ.prod η) :=
    .of_bound (hg.measurable.comp hF).aestronglyMeasurable C
      (ae_of_all _ fun _ => hC _ (Set.mem_univ _))
  rw [integral_map hF.aemeasurable hg.measurable.aestronglyMeasurable, integral_prod_symm _ hint]

/-- A combination of point masses with nonnegative weights of sum `1` is a probability measure. -/
private theorem isProbabilityMeasure_sum_smul_dirac {X : Type*} [MeasurableSpace X] {k : ℕ}
    {wt : Fin k → ℝ} (hwt : ∀ i, 0 ≤ wt i) (h1 : ∑ i, wt i = 1) (a : Fin k → X) :
    IsProbabilityMeasure (Measure.sum fun i => ENNReal.ofReal (wt i) • Measure.dirac (a i)) := ⟨by
  simp only [Measure.sum_apply _ MeasurableSet.univ, smul_apply, measure_univ, smul_eq_mul,
    mul_one, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hwt i, h1, ENNReal.ofReal_one]⟩

/-- The integral over independent copies of a law with finitely many atoms is a finite sum. -/
private theorem integral_pi_sum_smul_dirac {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {n k : ℕ} {wt : Fin k → ℝ} (hwt : ∀ i, 0 ≤ wt i) (a : Fin k → X)
    (φ : (Fin n → X) → ℝ) :
    ∫ u, φ u ∂Measure.pi (fun _ : Fin n =>
        Measure.sum fun i => ENNReal.ofReal (wt i) • Measure.dirac (a i)) =
      ∑ q : Fin n → Fin k, (∏ l, wt (q l)) * φ fun l => a (q l) := by
  have : IsFiniteMeasure (Measure.sum fun i => ENNReal.ofReal (wt i) • Measure.dirac (a i)) :=
    ⟨by simp [ENNReal.sum_lt_top]⟩
  rw [Measure.pi_sum_smul_dirac (fun _ : Fin n => fun i => ENNReal.ofReal (wt i)) (fun _ => a),
    integral_sum_dirac fun _ => ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top,
    tsum_fintype]
  simp only [ENNReal.toReal_prod, ENNReal.toReal_ofReal (hwt _), smul_eq_mul]

/-- **The ferromagnet at zero temperature** (Krzakala–Zdeborová, Exercise 4.2 (2)): with `n = 3`
children and Gaussian fields of variance `v ≤ 1 / 8`, some invariant law of the messages has
magnetization at least `4 / 5`. By the spin flip another has magnetization at most `-4 / 5`. -/
theorem exists_isFixedPt_zeroTemperature_magnetized {v : ℝ≥0} (hv0 : v ≠ 0) (hv : v ≤ 1 / 8) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Icc (-1) 1) = 1 ∧
      ((gaussianReal 0 v).prod (Measure.pi fun _ : Fin 3 => μ)).map
        (fun p => max (-1) (min (p.1 + ∑ i, p.2 i) 1)) = μ ∧
      4 / 5 ≤ ∫ x, x ∂μ := by
  set γ := gaussianReal 0 v with hγ
  have h11 : (-1 : ℝ) ≤ 1 := by norm_num
  have : CompactSpace (Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  -- the recursion on `[-1, 1]`
  set F : ℝ → (Fin 3 → Icc (-1 : ℝ) 1) → Icc (-1 : ℝ) 1 :=
    fun h u => projIcc (-1) 1 h11 (h + ∑ i, (u i : ℝ)) with hF
  have hFm : Measurable fun p : ℝ × (Fin 3 → Icc (-1 : ℝ) 1) => F p.1 p.2 :=
    continuous_projIcc.measurable.comp (by fun_prop)
  have hFc : ∀ h, Continuous (F h) := fun h => continuous_projIcc.comp (by fun_prop)
  have hFmono : ∀ h, Monotone (F h) := fun h u u' huu =>
    monotone_projIcc h11 (add_le_add le_rfl (sum_le_sum fun i _ => huu i))
  -- the law with atoms `-1`, `0`, `1` which the recursion moves up
  set a : Fin 3 → Icc (-1 : ℝ) 1 :=
    fun i => ⟨![-1, 0, 1] i, by fin_cases i <;> norm_num⟩ with ha
  set wt : Fin 3 → ℝ := ![1 / 20, 1 / 10, 17 / 20] with hwt
  have hwt0 : ∀ i, 0 ≤ wt i := fun i => by
    fin_cases i <;> norm_num [hwt]
  set μ₀ : Measure (Icc (-1 : ℝ) 1) :=
    Measure.sum fun i => ENNReal.ofReal (wt i) • Measure.dirac (a i) with hμ₀
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_sum_smul_dirac hwt0
    (by norm_num [hwt, Fin.sum_univ_three]) a
  have hμ₀int : ∀ φ : Icc (-1 : ℝ) 1 → ℝ, ∫ x, φ x ∂μ₀ = ∑ i, wt i * φ (a i) := fun φ => by
    rw [hμ₀, integral_sum_dirac fun _ => ENNReal.ofReal_ne_top, tsum_fintype]
    simp only [ENNReal.toReal_ofReal (hwt0 _), smul_eq_mul]
  -- the recursion moves `μ₀` up in the stochastic order
  have h0 : ∀ g : Icc (-1 : ℝ) 1 → ℝ, Continuous g → Monotone g → ∫ x, g x ∂μ₀ ≤
      ∫ x, g x ∂(γ.prod (Measure.pi fun _ : Fin 3 => μ₀)).map (fun p => F p.1 p.2) := by
    intro g hg hgm
    rw [integral_map_prod_of_compactSpace hFm hg, hμ₀int]
    simp only [hμ₀]
    rw [integral_pi_sum_smul_dirac hwt0]
    refine le_of_eq_of_le ?_ (le_sum_integral_projIcc_add_gaussianReal hv0 hv g hg hgm)
    have ha' : a 0 = ⟨-1, by norm_num⟩ ∧ a 1 = ⟨0, by norm_num⟩ ∧ a 2 = ⟨1, by norm_num⟩ :=
      ⟨rfl, rfl, rfl⟩
    rw [Fin.sum_univ_three, ha'.1, ha'.2.1, ha'.2.2]
    simp only [hwt, Matrix.cons_val]
    ring
  obtain ⟨μ, hμ, hfix, hge⟩ := exists_isFixedPt_map_prod_pi_of_monotone (ρ := γ) (F := F) hFm hFc
    hFmono μ₀ h0
  -- push the solution forward to the reals
  have hval : Measurable (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) := measurable_subtypeVal
  refine ⟨μ.map Subtype.val, (Measure.isProbabilityMeasure_map_iff hval.aemeasurable).2
    inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_apply hval measurableSet_Icc]
    simp
  · exact map_val_isFixedPt_clip hfix
  · rw [integral_map hval.aemeasurable (by fun_prop)]
    refine le_trans ?_ (hge (fun x => (x : ℝ)) continuous_subtypeVal fun _ _ h => h)
    rw [hμ₀int, Fin.sum_univ_three]
    norm_num [hwt, ha]

end MeasureTheory
