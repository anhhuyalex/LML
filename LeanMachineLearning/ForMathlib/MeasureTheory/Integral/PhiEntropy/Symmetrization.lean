/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.ForMathlib.Analysis.Convex.JensenReal

/-!
# The `Φ`-entropy and an independent copy

Let `Φ` be convex with subgradient `g`, and let `Z'` be an independent copy of `Z`. The `Φ`-entropy
`E Φ(Z) - Φ(E Z)` is at most `E[(g(Z) - g(Z'))(Z - Z')] / 2`. If `Φ x = x * ψ x + c` for a concave
function `ψ` on a set of nonnegative numbers, then `ψ` can take the place of `g`. For `Φ x = x ^ p`,
`1 < p ≤ 2`, this is better by the factor `p`.

## Main results

* `MeasureTheory.phiEntropy_le_integral_sub_subgradient`: `H_Φ(Z) ≤ E[Φ(Z) - Φ(u) - J (Z - u)]` for
  a subgradient `J` at `u`; by `integral_sub_sub_apply_sub` there is equality for `u = E Z`.
* `MeasureTheory.phiEntropy_le_integral_subgradient_sub`: the bound by an independent copy.
* `MeasureTheory.phiEntropy_le_integral_mul_sub`: the bound with `ψ` in place of the subgradient.
* `MeasureTheory.ofReal_phiEntropy_le_lintegral_subgradient_sub`,
  `MeasureTheory.ofReal_phiEntropy_le_lintegral_mul_sub`: the same bounds as integrals over
  `Z' < Z`, without an integrability hypothesis on the right side.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Lemma 14.4.
-/

public section

open Set Filter
open scoped ENNReal

namespace MeasureTheory

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The variational bound of the `Φ`-entropy.** Only the subgradient inequality between `u` and
the mean of `f` is needed. -/
theorem phiEntropy_le_integral_sub_subgradient [CompleteSpace E] {Φ : E → ℝ} {f : Ω → E} {u : E}
    {J : E →L[ℝ] ℝ} (hJ : Φ u + J (∫ x, f x ∂μ - u) ≤ Φ (∫ x, f x ∂μ)) (hf : Integrable f μ)
    (hΦf : Integrable (fun x => Φ (f x)) μ) :
    phiEntropy Φ μ f ≤ ∫ x, (Φ (f x) - Φ u - J (f x - u)) ∂μ := by
  rw [phiEntropy_def, integral_sub_sub_apply_sub hf hΦf J]
  linarith

/-- **The `Φ`-entropy and an independent copy** (Boucheron, Lugosi and Massart, Lemma 14.4): if
`g y` is a subgradient of `Φ` at every `y ∈ s`, then
`H_Φ(Z) ≤ E[(g(Z) - g(Z')) (Z - Z')] / 2`. -/
theorem phiEntropy_le_integral_subgradient_sub [CompleteSpace E] {Φ : E → ℝ} {f : Ω → E} {s : Set E}
    {g : E → E →L[ℝ] ℝ} (hg : ∀ x ∈ s, ∀ y ∈ s, Φ y + g y (x - y) ≤ Φ x)
    (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hm : ∫ x, f x ∂μ ∈ s) (hf : Integrable f μ)
    (hΦf : Integrable (fun x => Φ (f x)) μ) (hgf : AEStronglyMeasurable (fun x => g (f x)) μ)
    (hi : Integrable (fun p : Ω × Ω => (g (f p.1) - g (f p.2)) (f p.1 - f p.2)) (μ.prod μ)) :
    phiEntropy Φ μ f ≤ 2⁻¹ * ∫ p : Ω × Ω, (g (f p.1) - g (f p.2)) (f p.1 - f p.2) ∂μ.prod μ := by
  let D (p : Ω × Ω) : ℝ := Φ (f p.1) - Φ (f p.2) - g (f p.2) (f p.1 - f p.2)
  have h1 : ∀ᵐ p : Ω × Ω ∂μ.prod μ, f p.1 ∈ s := Measure.quasiMeasurePreserving_fst.ae hfs
  have h2 : ∀ᵐ p : Ω × Ω ∂μ.prod μ, f p.2 ∈ s := Measure.quasiMeasurePreserving_snd.ae hfs
  have hsum (p : Ω × Ω) : D p + D p.swap = (g (f p.1) - g (f p.2)) (f p.1 - f p.2) := by
    simp only [D, Prod.fst_swap, Prod.snd_swap, map_sub, sub_apply]
    ring
  have hDm : AEStronglyMeasurable D (μ.prod μ) :=
    (hΦf.1.comp_fst.sub hΦf.1.comp_snd).sub
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hgf.comp_snd.prodMk (hf.1.comp_fst.sub hf.1.comp_snd)))
  have hD : Integrable D (μ.prod μ) := by
    refine hi.mono' hDm ?_
    filter_upwards [h1, h2] with p hp hq
    have ha : 0 ≤ D p := by
      simp only [D]
      linarith [hg _ hp _ hq]
    have hb : 0 ≤ D p.swap := by
      simp only [D, Prod.fst_swap, Prod.snd_swap]
      linarith [hg _ hq _ hp]
    rw [Real.norm_of_nonneg ha, ← hsum]
    linarith
  have h2D : ∫ p, (g (f p.1) - g (f p.2)) (f p.1 - f p.2) ∂μ.prod μ = 2 * ∫ p, D p ∂μ.prod μ := by
    have hswap : ∫ p, D p.swap ∂μ.prod μ = ∫ p, D p ∂μ.prod μ := integral_prod_swap D
    have hDs : Integrable (fun p => D p.swap) (μ.prod μ) := hD.swap
    simp only [← hsum]
    rw [integral_add hD hDs, hswap, two_mul]
  rw [h2D, inv_mul_cancel_left₀ two_ne_zero, integral_prod_symm _ hD]
  calc phiEntropy Φ μ f = ∫ _, phiEntropy Φ μ f ∂μ := by simp
    _ ≤ _ := integral_mono_ae (integrable_const _) hD.integral_prod_right
      (hfs.mono fun y hy => phiEntropy_le_integral_sub_subgradient (hg _ hm _ hy) hf hΦf)

/-- **The `Φ`-entropy and an independent copy, for `Φ x = x * ψ x + c`** (Boucheron, Lugosi and
Massart, Lemma 14.4): if `ψ` is concave on a set of nonnegative numbers, then
`H_Φ(Z) ≤ E[(Z - Z') (ψ(Z) - ψ(Z'))] / 2`. -/
theorem phiEntropy_le_integral_mul_sub {Φ ψ : ℝ → ℝ} {f : Ω → ℝ} {s : Set ℝ} {c : ℝ}
    (hψ : ConcaveOn ℝ s ψ) (hs : ∀ x ∈ s, 0 ≤ x) (hΦ : ∀ x ∈ s, Φ x = x * ψ x + c)
    (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hf : Integrable f μ) (hΦf : Integrable (fun x => Φ (f x)) μ)
    (hi : Integrable (fun p : Ω × Ω => (f p.1 - f p.2) * (ψ (f p.1) - ψ (f p.2))) (μ.prod μ)) :
    phiEntropy Φ μ f ≤
      2⁻¹ * ∫ p : Ω × Ω, (f p.1 - f p.2) * (ψ (f p.1) - ψ (f p.2)) ∂μ.prod μ := by
  by_cases h0 : f =ᵐ[μ] fun _ => 0
  · rw [phiEntropy_congr_ae Φ h0, phiEntropy_const]
    refine mul_nonneg (by norm_num) (integral_nonneg_of_ae ?_)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0,
      Measure.quasiMeasurePreserving_snd.ae h0] with p hp hq
    simp [hp, hq]
  have hfψ : Integrable (fun x => f x * ψ (f x)) μ :=
    (hΦf.sub (integrable_const c)).congr (hfs.mono fun x hx => by
      simp only [Pi.sub_apply, hΦ _ hx, add_sub_cancel_right])
  -- The mixed products are integrable, so `ψ ∘ f` is.
  have hmix : Integrable (fun p : Ω × Ω => f p.1 * ψ (f p.2) + f p.2 * ψ (f p.1)) (μ.prod μ) :=
    ((hfψ.comp_fst μ).add (hfψ.comp_snd μ)).sub hi |>.congr (.of_forall fun p => by
      simp only [Pi.sub_apply, Pi.add_apply]
      ring)
  have hψf : Integrable (fun x => ψ (f x)) μ := by
    obtain ⟨y, hy, hy0⟩ := ((Filter.not_eventually.1 h0).and_eventually hmix.prod_left_ae).exists
    refine ((hy0.sub (hf.mul_const (ψ (f y)))).const_mul (f y)⁻¹).congr (.of_forall fun x => ?_)
    simp only [Pi.sub_apply, add_sub_cancel_left]
    exact inv_mul_cancel_left₀ hy _
  have hprod : ∫ p : Ω × Ω, (f p.1 - f p.2) * (ψ (f p.1) - ψ (f p.2)) ∂μ.prod μ =
      2 * (∫ x, f x * ψ (f x) ∂μ - (∫ x, f x ∂μ) * ∫ x, ψ (f x) ∂μ) := by
    have e (p : Ω × Ω) : (f p.1 - f p.2) * (ψ (f p.1) - ψ (f p.2)) =
        (f p.1 * ψ (f p.1) + f p.2 * ψ (f p.2)) - (f p.1 * ψ (f p.2) + ψ (f p.1) * f p.2) := by
      ring
    have h1 : Integrable (fun p : Ω × Ω => f p.1 * ψ (f p.1) + f p.2 * ψ (f p.2)) (μ.prod μ) :=
      (hfψ.comp_fst μ).add (hfψ.comp_snd μ)
    have h2 : Integrable (fun p : Ω × Ω => f p.1 * ψ (f p.2) + ψ (f p.1) * f p.2) (μ.prod μ) :=
      (hf.mul_prod hψf).add (hψf.mul_prod hf)
    simp only [e]
    rw [integral_sub h1 h2, integral_add (hfψ.comp_fst μ) (hfψ.comp_snd μ),
      integral_add (hf.mul_prod hψf) (hψf.mul_prod hf)]
    simp only [integral_prod_mul f fun x => ψ (f x), integral_prod_mul (fun x => ψ (f x)) f,
      integral_fun_fst fun x => f x * ψ (f x), integral_fun_snd fun x => f x * ψ (f x),
      probReal_univ, one_smul]
    ring
  have hm := hψ.1.integral_mem_of_real hfs hf
  have hJ := mul_le_mul_of_nonneg_left (hψ.le_map_integral_of_real hfs hf hψf) (hs _ hm)
  have hΦf : ∫ x, Φ (f x) ∂μ = ∫ x, f x * ψ (f x) ∂μ + c := by
    rw [integral_congr_ae (hfs.mono fun x hx => hΦ _ hx),
      integral_add_const_of_isProbabilityMeasure μ _ c hfψ]
  rw [hprod, phiEntropy_def, hΦ _ hm, hΦf]
  linarith

/-- The positive part of a product, split by the sign of the first factor. -/
theorem _root_.ENNReal.ofReal_max_zero_mul_add (a b : ℝ) :
    ENNReal.ofReal (max a 0 * b) + ENNReal.ofReal (max (-a) 0 * -b) = ENNReal.ofReal (a * b) := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]
    simp
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]
    simp

/-- A bound by half of a symmetric integral is a bound by the integral over one half of the
square, and holds trivially if the integral is infinite. -/
private theorem ofReal_le_lintegral_of_le_half {H : ℝ} {f g : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (h0 : ∀ᵐ p : Ω × Ω ∂μ.prod μ, 0 ≤ (f p.1 - f p.2) * (g p.1 - g p.2))
    (h : Integrable (fun p : Ω × Ω => (f p.1 - f p.2) * (g p.1 - g p.2)) (μ.prod μ) →
      H ≤ 2⁻¹ * ∫ p : Ω × Ω, (f p.1 - f p.2) * (g p.1 - g p.2) ∂μ.prod μ) :
    ENNReal.ofReal H ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (max (f x - f y) 0 * (g x - g y)) ∂μ ∂μ := by
  let A (p : Ω × Ω) : ℝ≥0∞ := ENNReal.ofReal (max (f p.1 - f p.2) 0 * (g p.1 - g p.2))
  have hfm := hf.aemeasurable
  have hgm := hg.aemeasurable
  have hA : AEMeasurable A (μ.prod μ) :=
    (((hfm.comp_fst.sub hfm.comp_snd).max aemeasurable_const).mul
      (hgm.comp_fst.sub hgm.comp_snd)).ennreal_ofReal
  have hP : AEStronglyMeasurable (fun p : Ω × Ω => (f p.1 - f p.2) * (g p.1 - g p.2)) (μ.prod μ) :=
    (hf.comp_fst.sub hf.comp_snd).mul (hg.comp_fst.sub hg.comp_snd)
  have hsplit (p : Ω × Ω) :
      ENNReal.ofReal ((f p.1 - f p.2) * (g p.1 - g p.2)) = A p + A p.swap := by
    simpa only [A, Prod.fst_swap, Prod.snd_swap, neg_sub] using
      (ENNReal.ofReal_max_zero_mul_add (f p.1 - f p.2) (g p.1 - g p.2)).symm
  have hswap : ∫⁻ p, A p.swap ∂μ.prod μ = ∫⁻ p, A p ∂μ.prod μ := lintegral_prod_swap _
  have hsum : ∫⁻ p : Ω × Ω, ENNReal.ofReal ((f p.1 - f p.2) * (g p.1 - g p.2)) ∂μ.prod μ =
      2 * ∫⁻ p, A p ∂μ.prod μ := by
    simp only [hsplit]
    rw [lintegral_add_left' hA, hswap, two_mul]
  rw [← lintegral_prod _ hA]
  by_cases hfin : ∫⁻ p, A p ∂μ.prod μ = ∞
  · exact hfin ▸ le_top
  have hi : Integrable (fun p : Ω × Ω => (f p.1 - f p.2) * (g p.1 - g p.2)) (μ.prod μ) :=
    ⟨hP, (hasFiniteIntegral_iff_ofReal h0).2 (hsum ▸
      ENNReal.mul_lt_top ENNReal.ofNat_lt_top (lt_top_iff_ne_top.2 hfin))⟩
  refine (ENNReal.ofReal_le_ofReal (h hi)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num), ofReal_integral_eq_lintegral_ofReal hi h0, hsum,
    ENNReal.ofReal_inv_of_pos two_pos]
  simpa only [ENNReal.ofReal_ofNat] using
    ENNReal.inv_mul_cancel_left two_ne_zero ENNReal.ofNat_ne_top

/-- `phiEntropy_le_integral_subgradient_sub` for a real function, as an integral over the pairs
with `f y < f x`. -/
theorem ofReal_phiEntropy_le_lintegral_subgradient_sub {Φ g : ℝ → ℝ} {f : Ω → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hg : ∀ x ∈ s, ∀ y ∈ s, Φ y + g y * (x - y) ≤ Φ x)
    (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hf : Integrable f μ) (hΦf : Integrable (fun x => Φ (f x)) μ)
    (hgf : AEStronglyMeasurable (fun x => g (f x)) μ) :
    ENNReal.ofReal (phiEntropy Φ μ f) ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (max (f x - f y) 0 * (g (f x) - g (f y))) ∂μ ∂μ := by
  refine ofReal_le_lintegral_of_le_half hf.1 hgf ?_ fun hi => ?_
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfs,
      Measure.quasiMeasurePreserving_snd.ae hfs] with p hp hq
    linarith [hg _ hp _ hq, hg _ hq _ hp]
  · have e (p : Ω × Ω) : (f p.1 - f p.2) * (g (f p.1) - g (f p.2)) =
        (g (f p.1) • ContinuousLinearMap.id ℝ ℝ - g (f p.2) • ContinuousLinearMap.id ℝ ℝ)
          (f p.1 - f p.2) := by
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
    simp only [e] at hi ⊢
    exact phiEntropy_le_integral_subgradient_sub (g := fun y => g y • ContinuousLinearMap.id ℝ ℝ)
      (by simpa using hg) hfs (hs.integral_mem_of_real hfs hf) hf hΦf (hgf.smul_const _) hi

/-- `phiEntropy_le_integral_mul_sub` as an integral over the pairs with `f y < f x`. -/
theorem ofReal_phiEntropy_le_lintegral_mul_sub {Φ ψ : ℝ → ℝ} {f : Ω → ℝ} {s : Set ℝ} {c : ℝ}
    (hψ : ConcaveOn ℝ s ψ) (hψm : MonotoneOn ψ s) (hs : ∀ x ∈ s, 0 ≤ x)
    (hΦ : ∀ x ∈ s, Φ x = x * ψ x + c) (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hf : Integrable f μ)
    (hΦf : Integrable (fun x => Φ (f x)) μ)
    (hψf : AEStronglyMeasurable (fun x => ψ (f x)) μ) :
    ENNReal.ofReal (phiEntropy Φ μ f) ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (max (f x - f y) 0 * (ψ (f x) - ψ (f y))) ∂μ ∂μ := by
  refine ofReal_le_lintegral_of_le_half hf.1 hψf ?_ fun hi =>
    phiEntropy_le_integral_mul_sub hψ hs hΦ hfs hf hΦf hi
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfs,
    Measure.quasiMeasurePreserving_snd.ae hfs] with p hp hq
  rcases le_total (f p.2) (f p.1) with hle | hle
  · exact mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 (hψm hq hp hle))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hle) (sub_nonpos.2 (hψm hp hq hle))

end MeasureTheory
