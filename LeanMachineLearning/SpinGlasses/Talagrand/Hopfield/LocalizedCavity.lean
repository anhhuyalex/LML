/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.SignFieldCavity
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizedDisorderVariance
public import TauCeti.MeasureTheory.Integral.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizedGibbs
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteHyperbolic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.FiniteProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Averages after the removal of a random row

Let the rows `r (ω j)`, `j ∈ ι`, be independent copies of a random vector, let `⟨·⟩` be the average
for the localized Gibbs measure of all rows and `⟨·⟩₋ᵢ` the average without the row `i`. The
measure `⟨·⟩` has the density `cosh (β ⟪x i, z⟫ + h) / ⟨cosh (β ⟪x i, z⟫ + h)⟩₋ᵢ` with respect to
`⟨·⟩₋ᵢ`. The numerator is at least one, and the mean of the denominator over the row `i` is bounded.
So the mean of a nonnegative observable of two replicas for `⟨·⟩₋ᵢ` is at most a constant times its
mean for `⟨·⟩`: every bound for the fluctuations of the overlaps passes to the measure without the
row.

## Main results

* `SpinGlasses.integral_localizedGibbs_tanh_eq_div`: the mean of the spin `i` as a ratio of
  averages without the row `i`.
* `SpinGlasses.integral_prod_localizedGibbs_erase_le`: the comparison for nonnegative observables.
* `SpinGlasses.abs_integral_localizedGibbs_tanh_pow_sub_le_of_forall`: powers of the mean of
  the spin `i`, by an integral over the row `i` first.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Section 10.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SpinGlasses

variable {ι E X : Type*} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {B : Set E} {β a h : ℝ}

/-- **The mean of one spin.** For the rows `s`, the average of `tanh (β ⟪x i, z⟫ + h)` is the ratio
of the averages of `sinh (β ⟪x i, z⟫ + h)` and `cosh (β ⟪x i, z⟫ + h)` without the row `i`. -/
theorem integral_localizedGibbs_tanh_eq_div (hB : IsCompact B) {s : Finset ι} {i : ι} (hi : i ∈ s)
    (x : ι → E) :
    ∫ z, Real.tanh (β * ⟪x i, z⟫ + h) ∂localizedGibbs B β a h s x =
      (∫ z, Real.sinh (β * ⟪x i, z⟫ + h) ∂localizedGibbs B β a h (s.erase i) x) /
        ∫ z, Real.cosh (β * ⟪x i, z⟫ + h) ∂localizedGibbs B β a h (s.erase i) x := by
  rw [integral_localizedGibbs_eq_div hB hi, smul_eq_mul, inv_mul_eq_div]
  congr 1
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [smul_eq_mul]
  rw [Real.tanh_eq_sinh_div_cosh, mul_div_cancel₀ _ (Real.cosh_pos _).ne']

omit [DecidableEq ι] in
/-- Continuous functions of two replicas are integrable. -/
theorem integrable_localizedGibbs_prod (hB : IsCompact B) (hB0 : volume B ≠ 0) (s : Finset ι)
    (x : ι → E) {f : E × E → ℝ} (hf : Continuous f) :
    Integrable f ((localizedGibbs B β a h s x).prod (localizedGibbs B β a h s x)) := by
  have hprob := isProbabilityMeasure_localizedGibbs (β := β) (a := a) (h := h) (s := s) (x := x)
    hB hB0
  have hmem := ae_mem_localizedGibbs (β := β) (a := a) (h := h) (s := s) (x := x) hB
  refine integrable_comp_of_ae_mem_isCompact (X := id) (hB.prod hB) aestronglyMeasurable_id ?_ hf
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmem,
    Measure.quasiMeasurePreserving_snd.ae hmem] with p h1 h2 using ⟨h1, h2⟩

/-- For a nonnegative observable of two replicas, the row `i` costs at most the square of the mean
of its weight. -/
private theorem integral_prod_localizedGibbs_erase_mul_le (hB : IsCompact B) (hB0 : volume B ≠ 0)
    {s : Finset ι} {i : ι} (hi : i ∈ s) (x : ι → E) {f : E × E → ℝ} (hf : Continuous f)
    (hf0 : ∀ p, 0 ≤ f p) :
    (∫ p, f p ∂(localizedGibbs B β a h (s.erase i) x).prod (localizedGibbs B β a h (s.erase i) x)) *
        ((∫ z, Real.cosh (β * ⟪x i, z⟫ + h) ∂localizedGibbs B β a h (s.erase i) x) ^ 2)⁻¹ ≤
      ∫ p, f p ∂(localizedGibbs B β a h s x).prod (localizedGibbs B β a h s x) := by
  have hprob (t : Finset ι) := isProbabilityMeasure_localizedGibbs (β := β) (a := a) (h := h)
    (s := t) (x := x) hB hB0
  set γ := localizedGibbs B β a h (s.erase i) x with hγ
  have hi1 := integrable_localizedGibbs_prod (β := β) (a := a) (h := h) hB hB0 (s.erase i) x hf
  have hi2 := integrable_localizedGibbs_prod (β := β) (a := a) (h := h) hB hB0 (s.erase i) x
    (f := fun p => Real.cosh (β * ⟪x i, p.1⟫ + h) * (Real.cosh (β * ⟪x i, p.2⟫ + h) * f p))
    (by fun_prop)
  rw [integral_prod _ (integrable_localizedGibbs_prod hB hB0 s x hf),
    integral_localizedGibbs_eq_div hB hi]
  simp only [integral_localizedGibbs_eq_div hB hi (fun z => f (_, z)), smul_eq_mul,
    mul_left_comm _ (∫ z, Real.cosh (β * ⟪x i, z⟫ + h) ∂localizedGibbs B β a h (s.erase i) x)⁻¹,
    integral_const_mul]
  simp only [← hγ]
  rw [← mul_assoc, ← sq, inv_pow, mul_comm]
  have h1 : ∫ z, Real.cosh (β * ⟪x i, z⟫ + h) *
      ∫ y, Real.cosh (β * ⟪x i, y⟫ + h) * f (z, y) ∂γ ∂γ =
      ∫ p, Real.cosh (β * ⟪x i, p.1⟫ + h) * (Real.cosh (β * ⟪x i, p.2⟫ + h) * f p) ∂γ.prod γ := by
    rw [integral_prod _ hi2]
    simp only [integral_const_mul]
    rfl
  rw [h1]
  refine mul_le_mul_of_nonneg_left (integral_mono hi1 hi2 fun p => ?_)
    (inv_nonneg.2 (sq_nonneg _))
  exact (le_mul_of_one_le_left (hf0 p) (Real.one_le_cosh _)).trans (le_mul_of_one_le_left
    (mul_nonneg (Real.cosh_pos _).le (hf0 p)) (Real.one_le_cosh _))

variable [Fintype ι] [MeasurableSpace X] [Finite X] [MeasurableSingletonClass X] {ν : Measure X}
  [IsProbabilityMeasure ν] {r : X → E} {R : ℝ}

/-- `y⁻² ≥ C⁻²` in the mean if the mean of `y > 0` is at most `C`. -/
private theorem inv_sq_le_integral_inv_sq {y : X → ℝ} (hy : ∀ e, 0 < y e) {C : ℝ} (hC : 0 < C)
    (h : ∫ e, y e ∂ν ≤ C) : (C ^ 2)⁻¹ ≤ ∫ e, (y e ^ 2)⁻¹ ∂ν := by
  have h1 (e : X) : 3 * (C ^ 2)⁻¹ - 2 * (C ^ 3)⁻¹ * y e ≤ (y e ^ 2)⁻¹ := by
    have h2 := hy e
    have h3 : (y e ^ 2)⁻¹ - (3 * (C ^ 2)⁻¹ - 2 * (C ^ 3)⁻¹ * y e) =
        (C - y e) ^ 2 * (C + 2 * y e) * (y e ^ 2 * C ^ 3)⁻¹ := by
      field_simp
      ring
    have h4 : 0 ≤ (C - y e) ^ 2 * (C + 2 * y e) * (y e ^ 2 * C ^ 3)⁻¹ := by positivity
    linarith
  have h2 := integral_mono (μ := ν) .of_finite .of_finite h1
  rw [integral_sub .of_finite .of_finite, integral_const_mul (2 * (C ^ 3)⁻¹)] at h2
  have h3 : 2 * (C ^ 3)⁻¹ * ∫ e, y e ∂ν ≤ 2 * (C ^ 3)⁻¹ * C := by gcongr
  have h4 : 2 * (C ^ 3)⁻¹ * C = 2 * (C ^ 2)⁻¹ := by field_simp
  simp only [integral_const, probReal_univ, one_smul] at h2
  linarith

/-- **Removing a random row, nonnegative observables of two replicas.** On a set of radius `R` the
mean for the measure without the row `i` is at most a constant, which does not depend on the
dimension, times the mean for the measure with this row. -/
theorem integral_prod_localizedGibbs_erase_le
    (hr : ∀ u, ∫ e, Real.exp ⟪r e, u⟫ ∂ν ≤ Real.exp (‖u‖ + ‖u‖ ^ 2 / 2))
    (hB : IsCompact B) (hB0 : volume B ≠ 0) (hBR : ∀ z ∈ B, ‖z‖ ≤ R) {f : E × E → ℝ}
    (hf : Continuous f) (hf0 : ∀ p, 0 ≤ f p) (i : ι) :
    ∫ ω, ∫ p, f p ∂(localizedGibbs B β a h (Finset.univ.erase i) (fun j => r (ω j))).prod
        (localizedGibbs B β a h (Finset.univ.erase i) (fun j => r (ω j)))
        ∂Measure.pi (fun _ : ι => ν) ≤
      (Real.exp |h| * Real.exp (|β| * R + (|β| * R) ^ 2 / 2)) ^ 2 *
        ∫ ω, ∫ p, f p ∂(localizedGibbs B β a h Finset.univ (fun j => r (ω j))).prod
          (localizedGibbs B β a h Finset.univ (fun j => r (ω j)))
          ∂Measure.pi (fun _ : ι => ν) := by
  set C := Real.exp |h| * Real.exp (|β| * R + (|β| * R) ^ 2 / 2)
  have hC : 0 < C := by positivity
  rw [← div_le_iff₀' (by positivity), div_eq_mul_inv, ← integral_mul_const,
    ← TauCeti.integral_integral_update_pi (fun _ : ι => ν) i
      (h := fun ω => ∫ p, f p ∂(localizedGibbs B β a h Finset.univ (fun j => r (ω j))).prod
        (localizedGibbs B β a h Finset.univ (fun j => r (ω j)))) .of_finite]
  refine integral_mono .of_finite .of_finite fun ω => ?_
  have hup (e : X) : (fun j => r (Function.update ω i e j)) =
      Function.update (fun j => r (ω j)) i (r e) := Function.comp_update r ω i e
  have hcongr (e : X) : localizedGibbs B β a h (Finset.univ.erase i)
      (Function.update (fun j => r (ω j)) i (r e)) =
        localizedGibbs B β a h (Finset.univ.erase i) (fun j => r (ω j)) :=
    localizedGibbs_congr fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  have hprob := isProbabilityMeasure_localizedGibbs (β := β) (a := a) (h := h)
    (s := Finset.univ.erase i) (x := fun j => r (ω j)) hB hB0
  have hmem := ae_mem_localizedGibbs (β := β) (a := a) (h := h) (s := Finset.univ.erase i)
    (x := fun j => r (ω j)) hB
  set γ := localizedGibbs B β a h (Finset.univ.erase i) (fun j => r (ω j))
  have hci (e : X) : Integrable (fun z => Real.cosh (β * ⟪r e, z⟫ + h)) γ :=
    (memLp_localizedGibbs hB hB0 (by fun_prop) 1).integrable le_rfl
  -- the mean of the weight
  have h1 : ∫ e, ∫ z, Real.cosh (β * ⟪r e, z⟫ + h) ∂γ ∂ν ≤ C := by
    rw [← integral_integral_swap_of_finite (P := γ) ν hci]
    refine (integral_mono_of_nonneg (.of_forall fun z => integral_nonneg fun e =>
      (Real.cosh_pos _).le) (integrable_const C) ?_).trans_eq (by simp)
    filter_upwards [hmem] with z hz
    have h2 := integral_cosh_inner_add_le hr (β • z) h
    simp only [inner_smul_right, norm_smul, Real.norm_eq_abs] at h2
    refine h2.trans ?_
    have := hBR z hz
    simp only [C]
    gcongr
  have h3 := inv_sq_le_integral_inv_sq (ν := ν) (fun e => integral_cosh_pos γ (hci e)) hC h1
  calc _ ≤ (∫ p, f p ∂γ.prod γ) * ∫ e, ((∫ z, Real.cosh (β * ⟪r e, z⟫ + h) ∂γ) ^ 2)⁻¹ ∂ν :=
        mul_le_mul_of_nonneg_left h3 (integral_nonneg hf0)
    _ ≤ _ := by
      rw [← integral_const_mul]
      refine integral_mono .of_finite .of_finite fun e => ?_
      have h4 := integral_prod_localizedGibbs_erase_mul_le (β := β) (a := a) (h := h) hB hB0
        (Finset.mem_univ i) (Function.update (fun j => r (ω j)) i (r e)) hf hf0
      rw [hcongr, Function.update_self] at h4
      simp only [hup]
      exact h4

/-- **Resampling one row.** Let the mean over the row `i` of the `n`-th power of the ratio in
`integral_localizedGibbs_tanh_eq_div` be close to `Ψ`, a function of the rows. Then the mean of
`⟨tanh (β ⟪x i, z⟫ + h)⟩ ^ n` is close to the mean of `Ψ`. -/
theorem abs_integral_localizedGibbs_tanh_pow_sub_le_of_forall (hB : IsCompact B) (i : ι) (n : ℕ)
    {Ψ G : (ι → X) → ℝ} (hΨ : ∀ ω, |∫ e, ((∫ z, Real.sinh (β * ⟪r e, z⟫ + h)
          ∂localizedGibbs B β a h (Finset.univ.erase i) (fun j => r (ω j))) /
        ∫ z, Real.cosh (β * ⟪r e, z⟫ + h)
          ∂localizedGibbs B β a h (Finset.univ.erase i) (fun j => r (ω j))) ^ n ∂ν - Ψ ω| ≤ G ω) :
    |∫ ω, (∫ z, Real.tanh (β * ⟪r (ω i), z⟫ + h)
          ∂localizedGibbs B β a h Finset.univ (fun j => r (ω j))) ^ n
          ∂Measure.pi (fun _ : ι => ν) - ∫ ω, Ψ ω ∂Measure.pi (fun _ : ι => ν)| ≤
      ∫ ω, G ω ∂Measure.pi (fun _ : ι => ν) := by
  rw [← TauCeti.integral_integral_update_pi (fun _ : ι => ν) i .of_finite,
    ← integral_sub .of_finite .of_finite, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le .of_finite (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  refine (le_of_eq ?_).trans (hΨ ω)
  refine congrArg (fun x => |x - Ψ ω|) (integral_congr_ae (.of_forall fun e => ?_))
  have h1 : localizedGibbs B β a h (Finset.univ.erase i)
      (fun j => r (Function.update ω i e j)) =
        localizedGibbs B β a h (Finset.univ.erase i) (fun j => r (ω j)) :=
    localizedGibbs_congr fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h2 := integral_localizedGibbs_tanh_eq_div (β := β) (a := a) (h := h) hB
    (Finset.mem_univ i) (fun j => r (Function.update ω i e j))
  rw [h1, Function.update_self] at h2
  simp only [Function.update_self, h2]

end SpinGlasses
