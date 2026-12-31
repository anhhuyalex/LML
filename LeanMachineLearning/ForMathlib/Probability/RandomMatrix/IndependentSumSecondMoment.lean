/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.ForMathlib.Probability.Independence.SignAveraging
import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.SubGaussianSeries
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The second moment of the norm of a sum of random Hermitian matrices

Let `x i` be random Hermitian `d × d` matrices. The second moment of the operator norm of `∑ i, x i`
is bounded by `𝔼 ‖∑ i, x i²‖`, up to a factor of the order `log d`. This is Nemirovski's inequality
with the operator norm in place of the largest coordinate. All integrals have values in `[0, ∞]`,
and no moment is assumed.

## Main results

* `ProbabilityTheory.lintegral_enorm_sum_matrix_sq_le_of_measurePreserving_zsmul`: the factor is
  `2 (1 + log (2 d))` for laws that are invariant under changes of the signs of the matrices.
* `ProbabilityTheory.lintegral_enorm_sum_matrix_sq_pi_le`: the factor is `8 (1 + log (2 d))` for
  independent centered matrices.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Corollary 13.9.
-/

public section

open MeasureTheory
open scoped ENNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

/-- A sum of fixed Hermitian matrices with random signs. -/
private theorem lintegral_enorm_sum_rademacher_sq_le {x : ι → Matrix n n ℂ}
    (hx : ∀ i, (x i).IsHermitian) :
    ∫⁻ ε : ι → ℝ, ‖∑ i, ε i • x i‖ₑ ^ 2
        ∂Measure.pi (fun _ ↦ TauCeti.Probability.rademacherMeasure) ≤
      ENNReal.ofReal (2 * (1 + Real.log (2 * Fintype.card n))) * ‖∑ i, x i * x i‖ₑ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Subsingleton.elim _ (0 : Matrix n n ℂ)]
  have hind : iIndepFun (fun i (ε : ι → ℝ) ↦ ε i)
      (Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) :=
    iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) fun i ↦ aemeasurable_id
  have h := lintegral_norm_sum_smul_sq_le (s := Finset.univ) (c := fun _ ↦ 1) hind
    (fun i ↦ HasSubgaussianMGF.of_map (measurable_pi_apply i).aemeasurable (by
      rw [(measurePreserving_eval (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) i).map_eq]
      exact TauCeti.Probability.hasSubgaussianMGF_id_rademacherMeasure)) hx le_rfl
  simp only [NNReal.coe_one, one_smul] at h
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_mul' (norm_nonneg _), mul_right_comm]
  exact h

/-- **Nemirovski's inequality for the operator norm, symmetric matrices.** Let `x i` be random
Hermitian `d × d` matrices whose joint law does not change if some of the `x i` are replaced by
`-x i`; for example, independent matrices with symmetric laws. Then
`𝔼 ‖∑ i, x i‖² ≤ 2 (1 + log (2 d)) 𝔼 ‖∑ i, x i²‖`. -/
theorem lintegral_enorm_sum_matrix_sq_le_of_measurePreserving_zsmul
    {Q : Measure (ι → Matrix n n ℂ)} [SFinite Q]
    (hQ : ∀ s : ι → ℤˣ, MeasurePreserving (fun x i ↦ (s i : ℤ) • x i) Q Q)
    (hH : ∀ᵐ x ∂Q, ∀ i, (x i).IsHermitian) :
    ∫⁻ x, ‖∑ i, x i‖ₑ ^ 2 ∂Q ≤
      ENNReal.ofReal (2 * (1 + Real.log (2 * Fintype.card n))) * ∫⁻ x, ‖∑ i, x i * x i‖ₑ ∂Q :=
  lintegral_le_mul_lintegral_of_measurePreserving_zsmul hQ (by fun_prop) ENNReal.ofReal_ne_top
    (hH.mono fun _ hx ↦ lintegral_enorm_sum_rademacher_sq_le hx)

/-- If `𝔼 ‖∑ i, x i²‖` is finite, then all `x i` are integrable. -/
private theorem integrable_id_of_lintegral_enorm_sum_mul_self_ne_top
    {μ : ι → Measure (Matrix n n ℂ)} [∀ i, IsProbabilityMeasure (μ i)]
    (hH : ∀ i, ∀ᵐ y ∂μ i, y.IsHermitian)
    (h : ∫⁻ x, ‖∑ i, x i * x i‖ₑ ∂Measure.pi μ ≠ ∞) (i : ι) :
    Integrable (fun x : ι → Matrix n n ℂ ↦ x i) (Measure.pi μ) := by
  have hm : Measurable fun x : ι → Matrix n n ℂ ↦ x i := measurable_pi_apply i
  refine MemLp.integrable one_le_two ((memLp_two_iff_integrable_sq_norm
    hm.aestronglyMeasurable).2 ⟨(hm.norm.pow_const 2).aestronglyMeasurable, ?_⟩)
  refine (lintegral_mono_ae ?_).trans_lt h.lt_top
  filter_upwards [Measure.ae_pi_of_ae hH] with x hx
  have hnn (j : ι) : 0 ≤ x j * x j := by
    have := star_mul_self_nonneg (x j)
    rwa [(hx j).isSelfAdjoint.star_eq] at this
  have hle : ‖x i * x i‖ ≤ ‖∑ j, x j * x j‖ :=
    CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)) (hnn i)
  have hsq : ‖x i * x i‖ = ‖x i‖ ^ 2 := by
    have := CStarRing.norm_star_mul_self (x := x i)
    rwa [(hx i).isSelfAdjoint.star_eq, ← sq ‖x i‖] at this
  rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _), ← hsq]
  exact ENNReal.ofReal_le_ofReal hle

/-- The squares of a difference: `(a - b)² ≤ 2 a² + 2 b²` for sums of squares of Hermitian
matrices, in terms of the norm. -/
private theorem enorm_sum_sub_mul_self_le {x y : ι → Matrix n n ℂ} (hx : ∀ i, (x i).IsHermitian)
    (hy : ∀ i, (y i).IsHermitian) : ‖∑ i, (x - y) i * (x - y) i‖ₑ ≤
      2 * ‖∑ i, x i * x i‖ₑ + 2 * ‖∑ i, y i * y i‖ₑ := by
  have hsq {z : Matrix n n ℂ} (hz : z.IsHermitian) : 0 ≤ z * z := by
    have := star_mul_self_nonneg z
    rwa [hz.isSelfAdjoint.star_eq] at this
  have h1 (i : ι) : (x - y) i * (x - y) i + (x i + y i) * (x i + y i) =
      2 • (x i * x i) + 2 • (y i * y i) := by
    simp only [Pi.sub_apply]
    noncomm_ring
  have hle : ∑ i, (x - y) i * (x - y) i ≤ 2 • (∑ i, x i * x i) + 2 • ∑ i, y i * y i := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← h1]
    exact le_add_of_nonneg_right (hsq ((hx i).add (hy i)))
  have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle
    (Finset.sum_nonneg fun i _ ↦ hsq ((hx i).sub (hy i)))
  have h2 : ‖∑ i, (x - y) i * (x - y) i‖ ≤ 2 * ‖∑ i, x i * x i‖ + 2 * ‖∑ i, y i * y i‖ :=
    h.trans ((norm_add_le _ _).trans (add_le_add (norm_nsmul_le.trans_eq (by simp))
      (norm_nsmul_le.trans_eq (by simp))))
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal h2

/-- **Nemirovski's inequality for the operator norm, centered matrices.** For independent centered
random Hermitian `d × d` matrices `x i`,
`𝔼 ‖∑ i, x i‖² ≤ 8 (1 + log (2 d)) 𝔼 ‖∑ i, x i²‖`. -/
theorem lintegral_enorm_sum_matrix_sq_pi_le (μ : ι → Measure (Matrix n n ℂ))
    [∀ i, IsProbabilityMeasure (μ i)] (hH : ∀ i, ∀ᵐ y ∂μ i, y.IsHermitian)
    (h0 : ∀ i, ∫ y, y ∂μ i = 0) :
    ∫⁻ x, ‖∑ i, x i‖ₑ ^ 2 ∂Measure.pi μ ≤
      ENNReal.ofReal (8 * (1 + Real.log (2 * Fintype.card n))) *
        ∫⁻ x, ‖∑ i, x i * x i‖ₑ ∂Measure.pi μ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Subsingleton.elim _ (0 : Matrix n n ℂ)]
  set C := ENNReal.ofReal (2 * (1 + Real.log (2 * Fintype.card n)))
  have hC : ENNReal.ofReal (8 * (1 + Real.log (2 * Fintype.card n))) = 4 * C := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_four]
    ring_nf
  rw [hC]
  rcases eq_or_ne (∫⁻ x, ‖∑ i, x i * x i‖ₑ ∂Measure.pi μ) ∞ with htop | htop
  · have hC0 : C ≠ 0 := by
      have hd : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Fintype.card n)
      exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
    rw [htop, ENNReal.mul_top (mul_ne_zero four_ne_zero hC0)]
    exact le_top
  have hint := integrable_id_of_lintegral_enorm_sum_mul_self_ne_top hH htop
  have hP : ∀ᵐ x ∂Measure.pi μ, ∀ i, (x i).IsHermitian := Measure.ae_pi_of_ae hH
  have hPP : ∀ᵐ p ∂(Measure.pi μ).prod (Measure.pi μ),
      (∀ i, (p.1 i).IsHermitian) ∧ ∀ i, (p.2 i).IsHermitian :=
    (Measure.quasiMeasurePreserving_fst.ae hP).and (Measure.quasiMeasurePreserving_snd.ae hP)
  refine lintegral_pi_le_mul_lintegral_of_forall_rademacher μ (by fun_prop) (by fun_prop)
    ENNReal.ofReal_ne_top (ae_of_all _ fun x ↦ ?_)
    (hPP.mono fun p hp ↦ enorm_sum_sub_mul_self_le hp.1 hp.2)
    (hPP.mono fun p hp ↦ lintegral_enorm_sum_rademacher_sq_le fun i ↦ (hp.1 i).sub (hp.2 i))
  have h := enorm_pow_le_lintegral_enorm_sub_pow (integrable_finsetSum Finset.univ fun i _ ↦ hint i)
    (by
      rw [integral_finsetSum _ fun i _ ↦ hint i]
      exact Finset.sum_eq_zero fun i _ ↦ (integral_comp_eval (μ := μ) (i := i) (f := fun y ↦ y)
        aestronglyMeasurable_id).trans (h0 i)) (∑ i, x i) two_ne_zero
  simpa only [← Finset.sum_sub_distrib, Pi.sub_apply] using h

end ProbabilityTheory
