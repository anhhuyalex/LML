/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.LintegralPowJensen
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.ForMathlib.Probability.Moments.SelfNormalizedSum
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Symmetrization of moment inequalities

Let `x i` be random vectors. An inequality `𝔼 F(x) ≤ C 𝔼 W(x)` follows from the same inequality for
the vectors `ε i • x i` with fixed `x` and independent random signs `ε i`. This is the common part
of the proofs of moment inequalities for sums of independent vectors: the maximum of the
coordinates, the norm, or the operator norm of a matrix may be used for `F`.

## Main results

* `MeasureTheory.lintegral_le_mul_lintegral_of_measurePreserving_zsmul`: the case that the joint law
  is invariant under changes of the signs of the vectors.
* `MeasureTheory.lintegral_pi_le_mul_lintegral_prod_sub_of_forall_rademacher`: the case of
  independent vectors, with the mean of `W(x - x')` for an independent copy `x'`.
* `MeasureTheory.lintegral_pi_le_mul_lintegral_of_forall_rademacher`: the case of independent
  vectors, if `F` satisfies Jensen's inequality; the constant is multiplied by `4`.
* `MeasureTheory.enorm_pow_le_lintegral_enorm_sub_pow`: Jensen's inequality for the powers of a
  norm.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), proof of Theorem 11.2 and Corollary 13.9.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
  [MeasurableSMul₂ ℝ E]

/-- **Averaging over signs.** Let the law `Q` of a family of vectors be invariant under changes of
the signs of the vectors. If `𝔼 F(ε • x) ≤ C W(x)` for `Q`-almost every fixed family `x` and
independent random signs `ε i`, then `∫ F ∂Q ≤ C ∫ W ∂Q`. -/
theorem lintegral_le_mul_lintegral_of_measurePreserving_zsmul {Q : Measure (ι → E)} [SFinite Q]
    (hQ : ∀ s : ι → ℤˣ, MeasurePreserving (fun x i ↦ (s i : ℤ) • x i) Q Q)
    {F W : (ι → E) → ℝ≥0∞} (hF : Measurable F) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ᵐ x ∂Q, ∫⁻ ε : ι → ℝ, F (fun i ↦ ε i • x i)
      ∂Measure.pi (fun _ ↦ TauCeti.Probability.rademacherMeasure) ≤ C * W x) :
    ∫⁻ x, F x ∂Q ≤ C * ∫⁻ x, W x ∂Q := by
  set R := Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure
  have hflip : ∀ᵐ ε ∂R, ∫⁻ x, F (fun i ↦ ε i • x i) ∂Q = ∫⁻ x, F x ∂Q := by
    filter_upwards [Measure.ae_pi_of_ae (p := fun _ y ↦ y = 1 ∨ y = -1) fun _ : ι ↦
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_rademacherMeasure] with ε hε
    have hs (i : ι) : ∃ s : ℤˣ, ((s : ℤ) : ℝ) = ε i := by
      rcases hε i with h | h
      · exact ⟨1, by simp [h]⟩
      · exact ⟨-1, by simp [h]⟩
    choose s hs using hs
    rw [← (hQ s).lintegral_comp hF]
    simp only [← hs, Int.cast_smul_eq_zsmul]
  have hm : Measurable fun p : (ι → ℝ) × (ι → E) ↦ F fun i ↦ p.1 i • p.2 i :=
    hF.comp (by fun_prop)
  calc ∫⁻ x, F x ∂Q = ∫⁻ ε, ∫⁻ x, F (fun i ↦ ε i • x i) ∂Q ∂R := by
        rw [lintegral_congr_ae hflip, lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ x, ∫⁻ ε, F (fun i ↦ ε i • x i) ∂R ∂Q := lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ x, C * W x ∂Q := lintegral_mono_ae h
    _ = _ := lintegral_const_mul' _ _ hC

/-- **Symmetrization by an independent copy.** Let `F` satisfy Jensen's inequality
`F(x) ≤ 𝔼 F(x - x')` for an independent copy `x'` of the family. If `𝔼 F(ε • y) ≤ C W(y)` for almost
every difference `y = x - x'` and independent random signs `ε i`, then `𝔼 F(x) ≤ C 𝔼 W(x - x')`. -/
theorem lintegral_pi_le_mul_lintegral_prod_sub_of_forall_rademacher [MeasurableSub₂ E]
    (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)] {F W : (ι → E) → ℝ≥0∞}
    (hF : Measurable F) (hW : Measurable W) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hJ : ∀ᵐ x ∂Measure.pi μ, F x ≤ ∫⁻ y, F (x - y) ∂Measure.pi μ)
    (h : ∀ᵐ p ∂(Measure.pi μ).prod (Measure.pi μ), ∫⁻ ε : ι → ℝ, F (fun i ↦ ε i • (p.1 - p.2) i)
      ∂Measure.pi (fun _ ↦ TauCeti.Probability.rademacherMeasure) ≤ C * W (p.1 - p.2)) :
    ∫⁻ x, F x ∂Measure.pi μ ≤ C * ∫⁻ p, W (p.1 - p.2) ∂(Measure.pi μ).prod (Measure.pi μ) := by
  have : MeasurableNeg E :=
    ⟨by simpa only [neg_one_smul] using measurable_const_smul (α := E) (-1 : ℝ)⟩
  set P := Measure.pi μ
  have hd : Measurable fun p : (ι → E) × (ι → E) ↦ p.1 - p.2 := by fun_prop
  have hmR : Measurable fun y : ι → E ↦ ∫⁻ ε : ι → ℝ, F (fun i ↦ ε i • y i)
      ∂Measure.pi (fun _ ↦ TauCeti.Probability.rademacherMeasure) :=
    Measurable.lintegral_prod_right' (f := fun p : (ι → E) × (ι → ℝ) ↦ F fun i ↦ p.2 i • p.1 i)
      (hF.comp (by fun_prop))
  have hdiff := lintegral_le_mul_lintegral_of_measurePreserving_zsmul
    (measurePreserving_units_zsmul_map_sub_pi μ) hF hC
    ((ae_map_iff hd.aemeasurable (measurableSet_le hmR (hW.const_mul C))).2 h)
  rw [lintegral_map hF hd, lintegral_map hW hd] at hdiff
  calc ∫⁻ x, F x ∂P ≤ ∫⁻ x, ∫⁻ y, F (x - y) ∂P ∂P := lintegral_mono_ae hJ
    _ = ∫⁻ p, F (p.1 - p.2) ∂P.prod P := (lintegral_prod _ (hF.comp hd).aemeasurable).symm
    _ ≤ _ := hdiff

/-- **Symmetrization for independent vectors.** Let `F` satisfy Jensen's inequality
`F(x) ≤ 𝔼 F(x - x')` for an independent copy `x'` of the family, and let
`W(x - x') ≤ 2 W(x) + 2 W(x')`. If `𝔼 F(ε • y) ≤ C W(y)` for almost every difference `y = x - x'`
and independent random signs `ε i`, then `𝔼 F(x) ≤ 4 C 𝔼 W(x)`. -/
theorem lintegral_pi_le_mul_lintegral_of_forall_rademacher [MeasurableSub₂ E]
    (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)] {F W : (ι → E) → ℝ≥0∞}
    (hF : Measurable F) (hW : Measurable W) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hJ : ∀ᵐ x ∂Measure.pi μ, F x ≤ ∫⁻ y, F (x - y) ∂Measure.pi μ)
    (hsub : ∀ᵐ p ∂(Measure.pi μ).prod (Measure.pi μ), W (p.1 - p.2) ≤ 2 * W p.1 + 2 * W p.2)
    (h : ∀ᵐ p ∂(Measure.pi μ).prod (Measure.pi μ), ∫⁻ ε : ι → ℝ, F (fun i ↦ ε i • (p.1 - p.2) i)
      ∂Measure.pi (fun _ ↦ TauCeti.Probability.rademacherMeasure) ≤ C * W (p.1 - p.2)) :
    ∫⁻ x, F x ∂Measure.pi μ ≤ 4 * C * ∫⁻ x, W x ∂Measure.pi μ := by
  refine (lintegral_pi_le_mul_lintegral_prod_sub_of_forall_rademacher μ hF hW hC hJ h).trans ?_
  set P := Measure.pi μ
  calc C * ∫⁻ p, W (p.1 - p.2) ∂P.prod P ≤ C * ∫⁻ p, (2 * W p.1 + 2 * W p.2) ∂P.prod P := by
        gcongr 1
        exact lintegral_mono_ae hsub
    _ = 4 * C * ∫⁻ x, W x ∂P := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_const_mul _ (by fun_prop)]
        rw [measurePreserving_fst.lintegral_comp hW, measurePreserving_snd.lintegral_comp hW]
        ring

/-- **Subtracting a centered random vector** does not decrease the moments of the norm:
`‖a‖ ^ k ≤ 𝔼 ‖a - Y‖ ^ k` if `𝔼 Y = 0`. -/
theorem enorm_pow_le_lintegral_enorm_sub_pow {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Y : Ω → F} (hY : Integrable Y P) (h0 : ∫ ω, Y ω ∂P = 0) (a : F) {k : ℕ} (hk : k ≠ 0) :
    ‖a‖ₑ ^ k ≤ ∫⁻ ω, ‖a - Y ω‖ₑ ^ k ∂P := by
  have hm := (integrable_const a).sub hY
  have ha : ∫ ω, (a - Y ω) ∂P = a := by
    rw [integral_sub (integrable_const a) hY, h0]
    simp
  calc ‖a‖ₑ ^ k = ‖∫ ω, (a - Y ω) ∂P‖ₑ ^ k := by rw [ha]
    _ ≤ (∫⁻ ω, ‖a - Y ω‖ₑ ∂P) ^ k := by
        gcongr
        exact eNorm_integral_le_lintegral_eNorm _
    _ ≤ _ := pow_lintegral_le_lintegral_pow hm.aestronglyMeasurable.eNorm hk

end MeasureTheory
