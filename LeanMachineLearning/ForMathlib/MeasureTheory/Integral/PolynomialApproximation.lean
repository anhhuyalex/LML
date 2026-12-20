/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.ProjIcc

/-!
# Polynomial approximation under an integral

Let `Z` be a random variable with values in `[c, C]` and `W` a bounded random vector in a real
normed space. For a function `φ` continuous on `[c, C]` and a polynomial `p` within `ε` of `φ` on
`[c, C]`, the integral `∫ φ(Z) • W` is within `ε B ν(Y)` of the combination `∑ₖ pₖ • ∫ Zᵏ • W` of
the weighted moments of `Z` (`MeasureTheory.norm_integral_comp_smul_sub_sum_coeff_smul_le`).
Together with the Weierstrass theorem (`exists_polynomial_near_of_continuousOn`) this turns
statements about the moments `∫ Zᵏ • W` into statements about `∫ φ(Z) • W`.
-/

@[expose] public section

open Set

namespace MeasureTheory

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ν : Measure Y} [IsFiniteMeasure ν] {Z : Y → ℝ} {W : Y → E} {c C B : ℝ}

/-- A function `ψ` continuous on `[c, C]`, evaluated at a variable `Z` with values in `[c, C]`,
times a bounded vector `W`, is integrable on a finite measure space. -/
theorem integrable_comp_smul_of_continuousOn (hcC : c ≤ C) (hZ : AEStronglyMeasurable Z ν)
    (hW : AEStronglyMeasurable W ν) (hZcC : ∀ y, Z y ∈ Icc c C) (hWB : ∀ y, ‖W y‖ ≤ B)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc c C)) : Integrable (fun y => ψ (Z y) • W y) ν := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ
  have hψZ : AEStronglyMeasurable (fun y => ψ (Z y)) ν := by
    have hext := (continuousOn_iff_continuous_domRestrict.1 hψ).Icc_extend' (h := hcC)
    refine (hext.comp_aestronglyMeasurable hZ).congr (ae_of_all _ fun y => ?_)
    exact IccExtend_of_mem (h := hcC) _ (hZcC y)
  exact (Integrable.of_bound hW B (ae_of_all _ hWB)).bdd_smul K hψZ
    (ae_of_all _ fun y => hK _ (hZcC y))

/-- **Polynomial approximation under an integral.** Let `Z` take values in `[c, C]`, let
`‖W‖ ≤ B`, and let the polynomial `p` be within `ε` of the function `φ`, continuous on `[c, C]`,
on that interval. Then `∫ φ(Z) • W` is within `ε B ν(Y)` of `∑ₖ pₖ • ∫ Zᵏ • W`. -/
theorem norm_integral_comp_smul_sub_sum_coeff_smul_le (hcC : c ≤ C)
    (hZ : AEStronglyMeasurable Z ν) (hW : AEStronglyMeasurable W ν) (hZcC : ∀ y, Z y ∈ Icc c C)
    (hWB : ∀ y, ‖W y‖ ≤ B) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc c C)) {p : Polynomial ℝ}
    {ε : ℝ} (hp : ∀ z ∈ Icc c C, |p.eval z - φ z| ≤ ε) :
    ‖∫ y, φ (Z y) • W y ∂ν -
        ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • ∫ y, Z y ^ k • W y ∂ν‖ ≤
      ε * B * ν.real univ := by
  have hint := fun {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc c C)) =>
    integrable_comp_smul_of_continuousOn hcC hZ hW hZcC hWB hψ
  have hsum : ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • ∫ y, Z y ^ k • W y ∂ν =
      ∫ y, p.eval (Z y) • W y ∂ν := by
    simp_rw [← integral_smul]
    rw [← integral_finsetSum _ (f := fun k y => p.coeff k • Z y ^ k • W y)
      fun k _ => (hint (continuous_pow k).continuousOn).smul _]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Polynomial.eval_eq_sum_range, Finset.sum_smul, smul_smul]
  rw [hsum, ← integral_sub (hint hφ) (hint p.continuousOn)]
  refine norm_integral_le_of_norm_le_const (ae_of_all _ fun y => ?_)
  have hpz := hp _ (hZcC y)
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm]
  exact mul_le_mul hpz (hWB y) (norm_nonneg _) ((abs_nonneg _).trans hpz)

end MeasureTheory
