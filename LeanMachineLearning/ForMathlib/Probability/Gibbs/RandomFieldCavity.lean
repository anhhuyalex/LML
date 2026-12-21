/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Artanh
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.RadialAntitone
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MonotoneRecursiveDistributionalEquation
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.RecursiveDistributionalEquation
public import Mathlib.Analysis.Complex.ExponentialBounds
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian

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
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 hab)]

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
  · have hmono : max (-1) (min a 1) ≤ max (-1) (min b 1) :=
      max_le_max le_rfl (min_le_min hab le_rfl)
    have hvol : ∫ y in a..b, w y = volume.real (Set.Ioc a b ∩ Set.Ioo (-1) 1) := by
      rw [intervalIntegral.integral_of_le hab, hwdef, setIntegral_indicator measurableSet_Ioo]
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
  · -- the mass of `(-1, 1)` is at most `2 / √(2 π v)`
    have hmass : ∫ h, w h ∂gaussianReal 0 v ≤ 2 * (√(2 * π * v))⁻¹ := by
      rw [integral_gaussianReal_eq_integral_smul hv0]
      simp only [smul_eq_mul, hwdef]
      have hpdf : ∀ x, gaussianPDFReal 0 v x * (Set.Ioo (-1) 1).indicator 1 x =
          (Set.Ioo (-1) 1).indicator (gaussianPDFReal 0 v) x := fun x => by
        by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1 <;> simp [hx]
      simp only [hpdf]
      rw [integral_indicator measurableSet_Ioo]
      calc ∫ x in Set.Ioo (-1) 1, gaussianPDFReal 0 v x
          ≤ ∫ _ in Set.Ioo (-1 : ℝ) 1, (√(2 * π * v))⁻¹ := by
            refine setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
              (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo fun x _ => ?_
            exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)))
        _ = 2 * (√(2 * π * v))⁻¹ := by
            rw [setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num), smul_eq_mul]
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
  · have hs : tanh y ^ 2 ≤ tanh z ^ 2 := by
      have h1 : ∀ x, |tanh x| = tanh |x| := fun x => by
        rcases le_total 0 x with hx | hx
        · rw [abs_of_nonneg hx, abs_of_nonneg (Real.tanh_nonneg hx)]
        · rw [abs_of_nonpos hx, tanh_neg, abs_of_nonpos (by simpa using monotone_tanh hx)]
      rw [sq_le_sq, h1, h1]
      exact monotone_tanh h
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
  rw [Iic_union_Ici, probReal_univ, Measure.measureReal_Iic_neg] at h3
  linarith [measureReal_Ici_gaussianReal_le v ht]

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
      rw [← exp_nat_mul]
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
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖g x‖ ≤ C :=
    ⟨‖BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩‖, fun x =>
      (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩).norm_coe_le_norm x⟩
  have hpt : ∀ h, g ⟨-1, by norm_num⟩ + (g ⟨0, by norm_num⟩ - g ⟨-1, by norm_num⟩) *
      (Ici (-s)).indicator 1 h + (g ⟨1, by norm_num⟩ - g ⟨0, by norm_num⟩) *
      (Ici (1 - s)).indicator 1 h ≤ g (projIcc (-1) 1 h11 (h + s)) := fun h => by
    have hlow : (⟨-1, by norm_num⟩ : Icc (-1 : ℝ) 1) ≤ projIcc (-1) 1 h11 (h + s) :=
      (projIcc (-1) 1 h11 (h + s)).2.1
    have h0' : -s ≤ h → (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1) ≤ projIcc (-1) 1 h11 (h + s) :=
      fun hh => by
        have : (0 : ℝ) ≤ h + s := by linarith
        change (0 : ℝ) ≤ max (-1) (min 1 (h + s))
        exact le_max_of_le_right (le_min zero_le_one this)
    have h1' : 1 - s ≤ h → (⟨1, by norm_num⟩ : Icc (-1 : ℝ) 1) ≤ projIcc (-1) 1 h11 (h + s) :=
      fun hh => by
        have : (1 : ℝ) ≤ h + s := by linarith
        change (1 : ℝ) ≤ max (-1) (min 1 (h + s))
        exact le_max_of_le_right (le_min le_rfl this)
    have hd₀0 : 0 ≤ g ⟨0, by norm_num⟩ - g ⟨-1, by norm_num⟩ :=
      sub_nonneg.2 (hgm (show (-1 : ℝ) ≤ 0 by norm_num))
    have hd₁0 : 0 ≤ g ⟨1, by norm_num⟩ - g ⟨0, by norm_num⟩ :=
      sub_nonneg.2 (hgm (show (0 : ℝ) ≤ 1 by norm_num))
    simp only [indicator_apply, Set.mem_Ici, Pi.one_apply]
    by_cases h2 : 1 - s ≤ h
    · have h3 : -s ≤ h := by linarith
      rw [ite_eq_left h2, ite_eq_left h3]
      have := hgm (h1' h2)
      linarith
    rw [ite_eq_right h2]
    split_ifs with h3
    · have := hgm (h0' h3)
      linarith
    · have := hgm hlow
      linarith
  have hi : ∀ t : ℝ, Integrable ((Ici t).indicator (1 : ℝ → ℝ)) γ := fun t =>
    (integrable_const 1).indicator measurableSet_Ici
  have hi0 := (integrable_const (g ⟨-1, by norm_num⟩) (μ := γ)).add
    ((hi (-s)).const_mul (g ⟨0, by norm_num⟩ - g ⟨-1, by norm_num⟩))
  have hgi : Integrable (fun h => g (projIcc (-1) 1 h11 (h + s))) γ :=
    .of_bound (hg.measurable.comp (continuous_projIcc.measurable.comp
      (by fun_prop))).aestronglyMeasurable C (ae_of_all _ fun _ => hC _)
  have hmono := integral_mono
    (hi0.add ((hi (1 - s)).const_mul (g ⟨1, by norm_num⟩ - g ⟨0, by norm_num⟩))) hgi hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add, integral_add, integral_const_mul, integral_const_mul,
    integral_indicator_one measurableSet_Ici, integral_indicator_one measurableSet_Ici,
    integral_const, probReal_univ, one_smul] at hmono
  · exact hmono
  · exact integrable_const _
  · exact (hi _).const_mul _
  · exact hi0
  · exact (hi _).const_mul _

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
    ![⟨-1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩] with ha
  set wt : Fin 3 → ℝ := ![1 / 20, 1 / 10, 17 / 20] with hwt
  have hwt0 : ∀ i, 0 ≤ wt i := fun i => by
    fin_cases i <;> norm_num [hwt]
  set ν : Measure (Fin 3) := ∑ i, ENNReal.ofReal (wt i) • Measure.dirac i with hν
  have hνs : ∀ i, ν {i} = ENNReal.ofReal (wt i) := fun i => by
    rw [hν, sum_apply, Finset.sum_eq_single i]
    · simp
    · exact fun j _ hj => by simp [hj]
    · simp
  have : IsProbabilityMeasure ν := ⟨by
    rw [← Finset.coe_univ, ← sum_measure_singleton]
    simp only [hνs]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hwt0 i, Fin.sum_univ_three]
    norm_num [hwt]⟩
  have ham : Measurable a := measurable_of_finite _
  set μ₀ : Measure (Icc (-1 : ℝ) 1) := ν.map a with hμ₀
  have : IsProbabilityMeasure μ₀ := (Measure.isProbabilityMeasure_map_iff ham.aemeasurable).2
    inferInstance
  have hsum3 : ∀ f : (Fin 3 → Fin 3) → ℝ, ∑ u, f u = ∑ i, ∑ j, ∑ k, f ![i, j, k] := fun f => by
    rw [← (Fin.consEquiv fun _ : Fin 3 => Fin 3).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [← (Fin.consEquiv fun _ : Fin 2 => Fin 3).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [← (Fin.consEquiv fun _ : Fin 1 => Fin 3).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_unique]
    exact congrArg f (funext fun l => by fin_cases l <;> rfl)
  -- integrals against three independent copies
  have hpi : ∀ φ : (Fin 3 → Icc (-1 : ℝ) 1) → ℝ, Measurable φ →
      ∫ u, φ u ∂Measure.pi (fun _ : Fin 3 => μ₀) =
        ∑ i, ∑ j, ∑ k, wt i * wt j * wt k * φ ![a i, a j, a k] := fun φ hφ => by
    have hmap : Measure.pi (fun _ : Fin 3 => μ₀) =
        (Measure.pi fun _ : Fin 3 => ν).map (fun u l => a (u l)) :=
      (Measure.pi_map_pi (f := fun _ => a) fun _ => ham.aemeasurable).symm
    rw [hmap, integral_map (measurable_of_finite _).aemeasurable
      hφ.aestronglyMeasurable, integral_fintype .of_finite, hsum3]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [measureReal_def, Measure.pi_singleton, Fin.prod_univ_three]
    simp only [hνs, smul_eq_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hwt0 _)]
    congr 2
    funext l
    fin_cases l <;> rfl
  -- the tails of the field
  have hhalf : 1 / 2 ≤ γ.real (Ici 0) := by
    rw [hγ, measureReal_def, gaussianReal_Ici_zero hv0]
    simp
  have htail := measureReal_Ici_neg_one_gaussianReal_ge hv0 hv
  set L : ℝ → ℝ := fun t => if t ≤ -1 then 49 / 50 else if t ≤ 0 then 1 / 2 else 0 with hL
  have hLle : ∀ t, L t ≤ γ.real (Ici t) := fun t => by
    simp only [hL]
    split_ifs with h1 h2
    · exact htail.trans (measureReal_mono (Ici_subset_Ici.2 h1))
    · exact hhalf.trans (measureReal_mono (Ici_subset_Ici.2 h2))
    · exact measureReal_nonneg
  -- the recursion moves `μ₀` up in the stochastic order
  have h0 : ∀ g : Icc (-1 : ℝ) 1 → ℝ, Continuous g → Monotone g → ∫ x, g x ∂μ₀ ≤
      ∫ x, g x ∂(γ.prod (Measure.pi fun _ : Fin 3 => μ₀)).map (fun p => F p.1 p.2) := by
    intro g hg hgm
    set d₀ := g (a 1) - g (a 0) with hd₀
    set d₁ := g (a 2) - g (a 1) with hd₁
    have hd₀0 : 0 ≤ d₀ := sub_nonneg.2 (hgm (show (-1 : ℝ) ≤ 0 by norm_num))
    have hd₁0 : 0 ≤ d₁ := sub_nonneg.2 (hgm (show (0 : ℝ) ≤ 1 by norm_num))
    obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖g x‖ ≤ C :=
      ⟨‖BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩‖, fun x =>
        (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩).norm_coe_le_norm x⟩
    have hint : Integrable (fun p : ℝ × (Fin 3 → Icc (-1 : ℝ) 1) => g (F p.1 p.2))
        (γ.prod (Measure.pi fun _ : Fin 3 => μ₀)) :=
      .of_bound (hg.measurable.comp hFm).aestronglyMeasurable C (ae_of_all _ fun _ => hC _)
    rw [integral_map hFm.aemeasurable hg.aestronglyMeasurable, integral_prod_symm _ hint]
    set S : (Fin 3 → Icc (-1 : ℝ) 1) → ℝ := fun u => ∑ i, (u i : ℝ) with hS
    -- integrating out the field
    have hfield : ∀ u, g (a 0) + d₀ * γ.real (Ici (-S u)) + d₁ * γ.real (Ici (1 - S u)) ≤
        ∫ h, g (F h u) ∂γ := fun u => integral_projIcc_add_ge g hg hgm (S u)
    -- integrating out the children
    have hSc : Continuous S := by fun_prop
    set Φ : (Fin 3 → Icc (-1 : ℝ) 1) → ℝ :=
      fun u => g (a 0) + d₀ * γ.real (Ici (-S u)) + d₁ * γ.real (Ici (1 - S u)) with hΦ
    have hLm : Measurable L := Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iic measurable_const measurable_const)
    set Ψ : (Fin 3 → Icc (-1 : ℝ) 1) → ℝ :=
      fun u => g (a 0) + d₀ * L (-S u) + d₁ * L (1 - S u) with hΨ
    have hbound : ∀ (f : ℝ → ℝ), Measurable f → (∀ t, |f t| ≤ 1) → ∀ c₀ : ℝ,
        Integrable (fun u => f (c₀ - S u)) (Measure.pi fun _ : Fin 3 => μ₀) := fun f hf hf1 c₀ =>
      .of_bound (hf.comp (measurable_const.sub hSc.measurable)).aestronglyMeasurable 1
        (ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (hf1 _))
    have hL1 : ∀ t, |L t| ≤ 1 := fun t => by
      simp only [hL]
      split_ifs <;> norm_num
    have hP1 : ∀ t : ℝ, |γ.real (Ici t)| ≤ 1 := fun t => by
      rw [abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    have hPm : Measurable fun t : ℝ => γ.real (Ici t) :=
      (show Antitone fun t : ℝ => γ.real (Ici t) from fun s t hst =>
        measureReal_mono (Ici_subset_Ici.2 hst)).measurable
    have hΨi : Integrable Ψ (Measure.pi fun _ : Fin 3 => μ₀) := by
      have h1 := hbound L hLm hL1 0
      simp only [zero_sub] at h1
      exact ((integrable_const _).add (h1.const_mul _)).add ((hbound L hLm hL1 1).const_mul _)
    have hΦi : Integrable Φ (Measure.pi fun _ : Fin 3 => μ₀) := by
      have h1 := hbound _ hPm hP1 0
      simp only [zero_sub] at h1
      exact ((integrable_const _).add (h1.const_mul _)).add
        ((hbound _ hPm hP1 1).const_mul _)
    refine le_trans ?_ (integral_mono hΦi hint.integral_prod_right hfield)
    refine le_trans ?_ (integral_mono hΨi hΦi fun u =>
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hLle _) hd₀0))
        (mul_le_mul_of_nonneg_left (hLle _) hd₁0))
    -- the finite computation
    have hsplit : ∫ u, Ψ u ∂Measure.pi (fun _ : Fin 3 => μ₀) = g (a 0) +
        d₀ * (∑ i, ∑ j, ∑ k, wt i * wt j * wt k * L (-S ![a i, a j, a k])) +
        d₁ * (∑ i, ∑ j, ∑ k, wt i * wt j * wt k * L (1 - S ![a i, a j, a k])) := by
      have h1 := hbound L hLm hL1 0
      simp only [zero_sub] at h1
      have h2 := hbound L hLm hL1 1
      have hfin : ∀ c₀ : ℝ, ∫ u, L (c₀ - S u) ∂Measure.pi (fun _ : Fin 3 => μ₀) =
          ∑ i, ∑ j, ∑ k, wt i * wt j * wt k * L (c₀ - S ![a i, a j, a k]) := fun c₀ =>
        hpi _ (hLm.comp (measurable_const.sub hSc.measurable))
      have h0' : ∫ u, L (-S u) ∂Measure.pi (fun _ : Fin 3 => μ₀) =
          ∑ i, ∑ j, ∑ k, wt i * wt j * wt k * L (-S ![a i, a j, a k]) := by
        simpa only [zero_sub] using hfin 0
      rw [hΨ, integral_add ((integrable_const _).fun_add (h1.const_mul _)) (h2.const_mul _),
        integral_add (integrable_const _) (h1.const_mul _), integral_const, probReal_univ,
        one_smul, integral_const_mul, integral_const_mul, h0', hfin 1]
    have hE0 : 19 / 20 ≤ ∑ i, ∑ j, ∑ k, wt i * wt j * wt k * L (-S ![a i, a j, a k]) := by
      simp only [hS, Fin.sum_univ_three, hwt, ha, hL]
      norm_num
    have hE1 : 17 / 20 ≤ ∑ i, ∑ j, ∑ k, wt i * wt j * wt k * L (1 - S ![a i, a j, a k]) := by
      simp only [hS, Fin.sum_univ_three, hwt, ha, hL]
      norm_num
    have hμg : ∫ x, g x ∂μ₀ = g (a 0) + 19 / 20 * d₀ + 17 / 20 * d₁ := by
      rw [hμ₀, integral_map ham.aemeasurable hg.aestronglyMeasurable,
        integral_fintype .of_finite, Fin.sum_univ_three]
      simp only [measureReal_def, hνs, ENNReal.toReal_ofReal (hwt0 _), smul_eq_mul, hd₀, hd₁]
      simp only [hwt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hμg, hsplit]
    nlinarith [mul_le_mul_of_nonneg_left hE0 hd₀0, mul_le_mul_of_nonneg_left hE1 hd₁0]
  obtain ⟨μ, hμ, hfix, hge⟩ := exists_isFixedPt_map_prod_pi_of_monotone (ρ := γ) (F := F) hFm hFc
    hFmono μ₀ h0
  -- push the solution forward to the reals
  have hval : Measurable (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) := measurable_subtype_coe
  refine ⟨μ.map Subtype.val, (Measure.isProbabilityMeasure_map_iff hval.aemeasurable).2
    inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_apply hval measurableSet_Icc]
    simp
  · have hpm : Measure.pi (fun _ : Fin 3 => μ.map Subtype.val) =
        (Measure.pi fun _ : Fin 3 => μ).map (fun u l => (u l : ℝ)) :=
      (Measure.pi_map_pi (f := fun _ => Subtype.val) fun _ => hval.aemeasurable).symm
    have hflip : Measurable fun u : Fin 3 → Icc (-1 : ℝ) 1 => fun l => (u l : ℝ) := by fun_prop
    have h1 : γ.prod (Measure.pi fun _ : Fin 3 => μ.map Subtype.val) =
        (γ.prod (Measure.pi fun _ : Fin 3 => μ)).map (Prod.map id fun u l => (u l : ℝ)) := by
      rw [← Measure.map_prod_map _ _ measurable_id hflip, Measure.map_id, hpm]
    conv_rhs => rw [← hfix]
    rw [h1, Measure.map_map (by fun_prop) (measurable_id.prodMap hflip), Measure.map_map hval hFm]
    congr 1
    funext p
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, hF, coe_projIcc]
    rw [min_comm]
  · rw [integral_map hval.aemeasurable (by fun_prop)]
    refine le_trans ?_ (hge (fun x => (x : ℝ)) continuous_subtype_val fun _ _ h => h)
    rw [hμ₀, integral_map ham.aemeasurable (by fun_prop), integral_fintype .of_finite,
      Fin.sum_univ_three]
    simp only [measureReal_def, hνs, ENNReal.toReal_ofReal (hwt0 _), smul_eq_mul]
    norm_num [hwt, ha]

end MeasureTheory
