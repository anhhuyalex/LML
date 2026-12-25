/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.StrongLawMixture
public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
public import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.PiSumChebyshev
public import LeanMachineLearning.Optimization.NTK.Basic
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import LeanMachineLearning.Optimization.ConvexOpt.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# Empirical averages of i.i.d. samples

Generic probability facts with no neural-network content: entrywise almost-sure convergence of
matrices, and
Chebyshev bounds for the empirical average of an `ℒ²` observable under
a finite product probability measure.
-/
@[expose] public section

open Real MeasureTheory ProbabilityTheory Filter ConvexOpt
open scoped RealInnerProductSpace Matrix

namespace NTK

/-- Almost-sure convergence of a sequence of matrices follows from almost-sure convergence of
each entry (the index types are finite, so the countably many null sets can be merged). -/
lemma ae_tendsto_matrix_of_forall_entry {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Finite ι] [Finite κ] {F : ℕ → Ω → Matrix ι κ ℝ} {L : Matrix ι κ ℝ}
    (h : ∀ i j, ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω i j) atTop (nhds (L i j))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (nhds L) := by
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => h i j] with ω hω
  exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hω i j

/-! ### Generic Finite-Sample Concentration for i.i.d. Averages -/

section IIDAverageConcentration

/-- Chebyshev inequality for empirical averages of an `ℒ²` observable under an i.i.d.
finite product probability measure. -/
theorem chebyshev_average_pi {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n) (Y : Ω → ℝ) (hY : MemLp Y 2 ν)
    {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin n => ν)
      {ω | c ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, Y (ω i) - ∫ x, Y x ∂ν|} ≤
      ENNReal.ofReal (Var[Y; ν] / ((n : ℝ) * c ^ 2)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hint : Integrable Y ν := hY.integrable one_le_two
  have h := measure_pi_ge_abs_mul_sum_le ν (fun _ : Fin n => fun x => Y x - ∫ y, Y y ∂ν)
    (fun _ => hY.sub (memLp_const _)) (fun _ => by
      rw [integral_sub hint (integrable_const _)]; simp) (n : ℝ)⁻¹ hc
  simp_rw [variance_sub_const hY.aestronglyMeasurable, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  have hset : ∀ ω : Fin n → Ω, (n : ℝ)⁻¹ * ∑ i, (Y (ω i) - ∫ y, Y y ∂ν) =
      (n : ℝ)⁻¹ * ∑ i, Y (ω i) - ∫ x, Y x ∂ν := fun ω => by
    simp [Finset.sum_sub_distrib, mul_sub, Finset.sum_const, hn_ne]
  simp_rw [hset] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  field_simp

/-- Chebyshev inequality for empirical averages bounded by the uncentered second moment
`∫ x, (Y x)^2 ∂ν`. -/
theorem chebyshev_average_pi_le_second_moment {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n) (Y : Ω → ℝ) (hY : MemLp Y 2 ν)
    {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin n => ν)
      {ω | c ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, Y (ω i) - ∫ x, Y x ∂ν|} ≤
      ENNReal.ofReal ((∫ x, Y x ^ 2 ∂ν) / ((n : ℝ) * c ^ 2)) := by
  refine (chebyshev_average_pi ν hn Y hY hc).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have h_var_le := variance_le_expectation_sq hY.aestronglyMeasurable (μ := ν)
  have hc2_pos : 0 < (n : ℝ) * c ^ 2 := mul_pos (Nat.cast_pos.2 hn) (sq_pos_of_ne_zero hc.ne')
  exact div_le_div_of_nonneg_right h_var_le hc2_pos.le

end IIDAverageConcentration

end NTK

end
