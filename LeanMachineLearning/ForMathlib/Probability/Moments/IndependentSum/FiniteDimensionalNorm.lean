/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Normed.Module.BanachMazur
import LeanMachineLearning.ForMathlib.Analysis.Normed.Module.JohnFunctionals
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Nemirovski's inequality in normed spaces

Let `S` be the sum of independent centered random vectors `X i` in a normed space. In a Hilbert
space `𝔼 ‖S‖² = ∑ i, 𝔼 ‖X i‖²`. In other spaces there are two replacements.

* If the space has the finite dimension `d`, then `𝔼 ‖S‖² ≤ d v` for the weak variance
  `v = sup_φ ∑ i, 𝔼 φ(X i)²`, where `φ` runs over the functionals of norm at most one. The factor
  `d` is the best one for the Euclidean norm and vectors with uncorrelated standardized
  coordinates. This follows from John's theorem, and it needs no chaining.
* If the space has the Banach–Mazur distance `D` to a Hilbert space, then
  `𝔼 ‖S‖² ≤ D² ∑ i, 𝔼 ‖X i‖²`.

## Main results

* `MeasureTheory.lintegral_enorm_sq_le_finrank_mul`: `𝔼 ‖X‖² ≤ d sup_φ 𝔼 |φ(X)|²` for one random
  vector and any measure.
* `ProbabilityTheory.integral_norm_sum_sq_le_finrank_mul`: the first inequality above.
* `ProbabilityTheory.integral_norm_sum_sq_le_norm_mul_norm_symm_sq_mul`,
  `ProbabilityTheory.integral_norm_sum_sq_le_banachMazurDist_sq_mul`: the second inequality.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 13.10 and Exercise 13.25.
* D. J. H. Garling and Y. Gordon, *Relations between some constants associated with finite
  dimensional Banach spaces*, Israel J. Math. **9** (1971), 346–361.
-/

public section

open MeasureTheory Module
open scoped ENNReal

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup F]

namespace MeasureTheory

/-- **The second moment of a norm and the weak second moments.** For a random vector `X` in a
normed space of dimension `d`, `𝔼 ‖X‖² ≤ d C` if `𝔼 |φ(X)|² ≤ C` for every functional `φ` of norm
at most one. The measure is arbitrary. -/
theorem lintegral_enorm_sq_le_finrank_mul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F]
    [FiniteDimensional 𝕜 F] {X : Ω → F} (hX : AEStronglyMeasurable X μ) {C : ℝ≥0∞}
    (hC : ∀ φ : StrongDual 𝕜 F, ‖φ‖ ≤ 1 → ∫⁻ ω, ‖φ (X ω)‖ₑ ^ 2 ∂μ ≤ C) :
    ∫⁻ ω, ‖X ω‖ₑ ^ 2 ∂μ ≤ finrank 𝕜 F * C := by
  obtain ⟨m, c, φ, hc, hsum, hφ, hle⟩ := exists_sum_eq_finrank_and_norm_sq_le_sum 𝕜 F
  calc ∫⁻ ω, ‖X ω‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ ω, ∑ i, ENNReal.ofReal (c i) * ‖φ i (X ω)‖ₑ ^ 2 ∂μ := by
        refine lintegral_mono fun ω ↦ ?_
        simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_mul (hc _).le]
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hc i).le (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hle _)
    _ = ∑ i, ENNReal.ofReal (c i) * ∫⁻ ω, ‖φ i (X ω)‖ₑ ^ 2 ∂μ := by
        have h i : AEMeasurable (fun ω ↦ ‖φ i (X ω)‖ₑ ^ 2) μ :=
          ((φ i).continuous.comp_aestronglyMeasurable hX).eNorm.pow_const 2
        rw [lintegral_finsetSum' _ fun i _ ↦ (h i).const_mul _]
        exact Finset.sum_congr rfl fun i _ ↦ lintegral_const_mul'' _ (h i)
    _ ≤ ∑ i, ENNReal.ofReal (c i) * C := by
        gcongr with i
        exact hC _ (hφ i)
    _ = finrank 𝕜 F * C := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hc i).le, hsum,
          ENNReal.ofReal_natCast]

end MeasureTheory

namespace ProbabilityTheory

variable [MeasurableSpace F] [BorelSpace F] [NormedSpace ℝ F] [IsProbabilityMeasure μ]
  {ι : Type*} {s : Finset ι} {X : ι → Ω → F}

/-- **Nemirovski's inequality in a normed space of dimension `d`.** Let `X i` be pairwise
independent centered square integrable vectors with `∑ i, 𝔼 φ(X i)² ≤ v` for every functional `φ`
of norm at most one. Then `𝔼 ‖∑ i, X i‖² ≤ d v`. -/
theorem integral_norm_sum_sq_le_finrank_mul [FiniteDimensional ℝ F]
    (h : Set.Pairwise ↑s fun i j ↦ X i ⟂ᵢ[μ] X j) (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (h0 : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) {v : ℝ}
    (hv : ∀ φ : StrongDual ℝ F, ‖φ‖ ≤ 1 → ∑ i ∈ s, ∫ ω, φ (X i ω) ^ 2 ∂μ ≤ v) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂μ ≤ finrank ℝ F * v := by
  have hv0 : 0 ≤ v := by simpa using hv 0 (by simp)
  have hS : MemLp (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ := memLp_finsetSum s hX
  have key := lintegral_enorm_sq_le_finrank_mul (𝕜 := ℝ) (C := ENNReal.ofReal v)
    hS.aestronglyMeasurable fun φ hφ ↦ by
      have hφX i (hi : i ∈ s) : MemLp (fun ω ↦ φ (X i ω)) 2 μ := φ.comp_memLp' (hX i hi)
      have hφS : MemLp (fun ω ↦ φ (∑ i ∈ s, X i ω)) 2 μ := φ.comp_memLp' hS
      have h2 := TauCeti.integral_norm_sum_sq_of_pairwise_indepFun hφX (fun i hi ↦ by
          rw [φ.integral_comp_comm ((hX i hi).integrable one_le_two), h0 i hi, map_zero])
        fun i hi j hj hij ↦ (h hi hj hij).comp φ.continuous.measurable φ.continuous.measurable
      simp only [← map_sum, Real.norm_eq_abs, sq_abs] at h2
      simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [← ofReal_integral_eq_lintegral_ofReal hφS.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
        h2]
      exact ENNReal.ofReal_le_ofReal (hv φ hφ)
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] at key
  rw [← ofReal_integral_eq_lintegral_ofReal hS.norm.integrable_sq
    (ae_of_all _ fun _ ↦ sq_nonneg _), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at key
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

/-- **Sums of independent vectors in a space that is isomorphic to a Hilbert space.** For pairwise
independent centered square integrable vectors in a Banach space `F` and an isomorphism `T` of `F`
with a Hilbert space, `𝔼 ‖∑ i, X i‖² ≤ (‖T‖ ‖T⁻¹‖)² ∑ i, 𝔼 ‖X i‖²`. -/
theorem integral_norm_sum_sq_le_norm_mul_norm_symm_sq_mul {H : Type*} [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h : Set.Pairwise ↑s fun i j ↦ X i ⟂ᵢ[μ] X j) (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (h0 : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) (T : F ≃L[ℝ] H) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂μ ≤
      (‖(T : F →L[ℝ] H)‖ * ‖(T.symm : H →L[ℝ] F)‖) ^ 2 * ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
  borelize H
  have : CompleteSpace H := T.symm.isUniformEmbedding.isUniformInducing.completeSpace_congr
    T.symm.surjective |>.2 inferInstance
  have hT i (hi : i ∈ s) : MemLp (fun ω ↦ T (X i ω)) 2 μ :=
    (T : F →L[ℝ] H).comp_memLp' (hX i hi)
  have hS := memLp_finsetSum s hX
  have horth := TauCeti.integral_norm_sum_sq_of_pairwise_indepFun hT
    (fun i hi ↦ ((T : F →L[ℝ] H).integral_comp_comm ((hX i hi).integrable one_le_two)).trans
      (by rw [h0 i hi, map_zero]))
    fun i hi j hj hij ↦ (h hi hj hij).comp T.continuous.measurable T.continuous.measurable
  calc ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂μ
      ≤ ∫ ω, ‖(T.symm : H →L[ℝ] F)‖ ^ 2 * ‖∑ i ∈ s, T (X i ω)‖ ^ 2 ∂μ := by
        refine integral_mono hS.norm.integrable_sq
          ((memLp_finsetSum s hT).norm.integrable_sq.const_mul _) fun ω ↦ ?_
        rw [← mul_pow, ← map_sum]
        gcongr
        simpa using (T.symm : H →L[ℝ] F).le_opNorm (T (∑ i ∈ s, X i ω))
    _ = ‖(T.symm : H →L[ℝ] F)‖ ^ 2 * ∑ i ∈ s, ∫ ω, ‖T (X i ω)‖ ^ 2 ∂μ := by
        rw [integral_const_mul, horth]
    _ ≤ ‖(T.symm : H →L[ℝ] F)‖ ^ 2 *
          ∑ i ∈ s, ‖(T : F →L[ℝ] H)‖ ^ 2 * ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
        gcongr with i hi
        rw [← integral_const_mul]
        refine integral_mono (hT i hi).norm.integrable_sq
          ((hX i hi).norm.integrable_sq.const_mul _) fun ω ↦ ?_
        rw [← mul_pow]
        gcongr
        exact (T : F →L[ℝ] H).le_opNorm _
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- **Nemirovski's inequality and the Banach–Mazur distance.** For pairwise independent centered
square integrable vectors in a Banach space `F` that is isomorphic to a Hilbert space `H`,
`𝔼 ‖∑ i, X i‖² ≤ D² ∑ i, 𝔼 ‖X i‖²` with the Banach–Mazur distance `D` of `F` and `H`. -/
theorem integral_norm_sum_sq_le_banachMazurDist_sq_mul {H : Type*} [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h : Set.Pairwise ↑s fun i j ↦ X i ⟂ᵢ[μ] X j) (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (h0 : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) (hFH : Nonempty (F ≃L[ℝ] H)) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂μ ≤
      TauCeti.banachMazurDist ℝ F H ^ 2 * ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
  have hd := TauCeti.banachMazurDist_nonneg (𝕜 := ℝ) (E := F) (F := H)
  have hV : 0 ≤ ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂μ :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hlim : Filter.Tendsto
      (fun r : ℝ ↦ r ^ 2 * ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂μ)
      (nhdsWithin (TauCeti.banachMazurDist ℝ F H) (Set.Ioi (TauCeti.banachMazurDist ℝ F H)))
      (nhds (TauCeti.banachMazurDist ℝ F H ^ 2 * ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂μ)) :=
    (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
  obtain ⟨T, hT⟩ := TauCeti.banachMazurDist_lt_iff.1 (Set.mem_Ioi.1 hr)
  exact (integral_norm_sum_sq_le_norm_mul_norm_symm_sq_mul h hX h0 T).trans (by gcongr)

end ProbabilityTheory
