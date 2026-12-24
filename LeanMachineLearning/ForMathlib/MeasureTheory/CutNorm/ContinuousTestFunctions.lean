/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.CutNorm.Basic
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# The cut norm and continuous test functions

The cut norm of a bounded function `f(x, y)` on a product of two topological spaces is determined by
the integrals of `f(x, y) φ(x) ψ(y)` for continuous functions `φ` and `ψ` with values in `[0, 1]`.
So a bound of the cut norm is preserved under weak limits.

## Main results

* `exists_continuousMap_integral_abs_sub_le`: a measurable function with values in `[0, 1]` can be
  approximated in the mean by continuous functions with values in `[0, 1]`.
* `cutNorm_le_of_forall_continuousMap`: a bound of the integrals against continuous test functions
  is a bound of the cut norm.
-/

@[expose] public section

open Set
open scoped unitInterval

namespace MeasureTheory

variable {α β E : Type*} [TopologicalSpace α] [NormalSpace α] [MeasurableSpace α] [BorelSpace α]
  [TopologicalSpace β] [NormalSpace β] [MeasurableSpace β] [BorelSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [μ.WeaklyRegular] [ν.WeaklyRegular]

/-- A measurable function with values in `[0, 1]` can be approximated in the mean by continuous
functions with values in `[0, 1]`. -/
theorem exists_continuousMap_integral_abs_sub_le {f : α → I} (hf : Measurable f) {ε : ℝ}
    (hε : 0 < ε) : ∃ g : C(α, I), ∫ x, |(f x : ℝ) - g x| ∂μ ≤ ε := by
  have hfi : Integrable (fun x => (f x : ℝ)) μ := integrable_coe_unitInterval hf
  obtain ⟨g, hg, hgi⟩ := hfi.exists_boundedContinuous_integral_sub_le hε
  refine ⟨⟨fun x => projIcc 0 1 zero_le_one (g x), continuous_projIcc.comp g.continuous⟩,
    (integral_mono_of_nonneg (.of_forall fun x => abs_nonneg _) (hfi.sub hgi).norm
      (.of_forall fun x => ?_)).trans hg⟩
  have h1 := abs_projIcc_sub_projIcc (a := (0 : ℝ)) (b := 1) zero_le_one (c := f x) (d := g x)
  rwa [projIcc_val] at h1

omit [TopologicalSpace α] [NormalSpace α] [BorelSpace α] [TopologicalSpace β] [NormalSpace β]
  [BorelSpace β] [μ.WeaklyRegular] [ν.WeaklyRegular] in
/-- The integral of a bounded function `f` with a product weight `φ(x) ψ(y)`, `φ, ψ ∈ [0, 1]`,
depends continuously on the weights in the mean. -/
private theorem norm_integral_smul_sub_integral_smul_le {f : α × β → E} {C : ℝ}
    (hf : AEStronglyMeasurable f (μ.prod ν)) (hC : ∀ z, ‖f z‖ ≤ C) {φ φ' : α → I} {ψ ψ' : β → I}
    (hφ : Measurable φ) (hφ' : Measurable φ') (hψ : Measurable ψ) (hψ' : Measurable ψ') :
    ‖∫ z, ((φ z.1 : ℝ) * ψ z.2) • f z ∂μ.prod ν - ∫ z, ((φ' z.1 : ℝ) * ψ' z.2) • f z ∂μ.prod ν‖ ≤
      C * ((∫ x, |(φ x : ℝ) - φ' x| ∂μ) * ν.real univ +
        μ.real univ * ∫ y, |(ψ y : ℝ) - ψ' y| ∂ν) := by
  have hfi : Integrable f (μ.prod ν) := .of_bound hf C (.of_forall hC)
  have hφi : Integrable (fun x => |(φ x : ℝ) - φ' x|) μ :=
    ((integrable_coe_unitInterval hφ).sub (integrable_coe_unitInterval hφ')).abs
  have hψi : Integrable (fun y => |(ψ y : ℝ) - ψ' y|) ν :=
    ((integrable_coe_unitInterval hψ).sub (integrable_coe_unitInterval hψ')).abs
  rw [← integral_sub (hfi.mul_smul_unitInterval hφ hψ) (hfi.mul_smul_unitInterval hφ' hψ')]
  calc ‖∫ z, (((φ z.1 : ℝ) * ψ z.2) • f z - ((φ' z.1 : ℝ) * ψ' z.2) • f z) ∂μ.prod ν‖
      ≤ ∫ z, C * (|(φ z.1 : ℝ) - φ' z.1| + |(ψ z.2 : ℝ) - ψ' z.2|) ∂μ.prod ν := by
        refine norm_integral_le_of_norm_le (((hφi.comp_fst ν).add (hψi.comp_snd μ)).const_mul _)
          (.of_forall fun z => ?_)
        rw [← sub_smul, norm_smul, mul_comm]
        refine mul_le_mul (hC z) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hC z))
        have h2 : (φ z.1 : ℝ) * ψ z.2 - φ' z.1 * ψ' z.2 =
            (φ z.1 - φ' z.1) * ψ z.2 + φ' z.1 * (ψ z.2 - ψ' z.2) := by ring
        rw [h2]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        · rw [abs_of_nonneg (ψ z.2).property.1]
          exact mul_le_of_le_one_right (abs_nonneg _) (ψ z.2).property.2
        · rw [abs_of_nonneg (φ' z.1).property.1]
          exact mul_le_of_le_one_left (abs_nonneg _) (φ' z.1).property.2
    _ = _ := by
        rw [integral_const_mul, integral_add (hφi.comp_fst ν) (hψi.comp_snd μ)]
        congr 2
        · simpa [mul_comm] using integral_prod_mul (μ := μ) (ν := ν)
            (fun x => |(φ x : ℝ) - φ' x|) fun _ => (1 : ℝ)
        · simpa using integral_prod_mul (μ := μ) (ν := ν)
            (fun _ => (1 : ℝ)) fun y => |(ψ y : ℝ) - ψ' y|

/-- **The cut norm is determined by continuous test functions.** Let `f` be a bounded function on a
product of two normal spaces with finite weakly regular measures. If the integrals of
`f(x, y) φ(x) ψ(y)` are at most `c` for all continuous functions `φ`, `ψ` with values in `[0, 1]`,
then the cut norm of `f` is at most `c`. -/
theorem cutNorm_le_of_forall_continuousMap {f : α × β → E} {C c : ℝ}
    (hf : AEStronglyMeasurable f (μ.prod ν)) (hC : ∀ z, ‖f z‖ ≤ C)
    (h : ∀ (φ : C(α, I)) (ψ : C(β, I)), ‖∫ z, ((φ z.1 : ℝ) * ψ z.2) • f z ∂μ.prod ν‖ ≤ c) :
    cutNorm μ ν f ≤ c := by
  have hfi : Integrable f (μ.prod ν) := .of_bound hf C (.of_forall hC)
  refine cutNorm_le fun A B hA hB => le_of_forall_pos_le_add fun ε hε => ?_
  set M := max C 0 * (μ.real univ + ν.real univ)
  let φ₀ : α → I := A.indicator 1
  let ψ₀ : β → I := B.indicator 1
  have hφ₀ : Measurable φ₀ := measurable_one.indicator hA
  have hψ₀ : Measurable ψ₀ := measurable_one.indicator hB
  set δ := ε / (M + 1)
  obtain ⟨φ, hφ⟩ := exists_continuousMap_integral_abs_sub_le (μ := μ) hφ₀
    (div_pos hε (by positivity : 0 < M + 1))
  obtain ⟨ψ, hψ⟩ := exists_continuousMap_integral_abs_sub_le (μ := ν) hψ₀
    (div_pos hε (by positivity : 0 < M + 1))
  have e : ∫ z in A ×ˢ B, f z ∂μ.prod ν = ∫ z, ((φ₀ z.1 : ℝ) * ψ₀ z.2) • f z ∂μ.prod ν := by
    rw [← integral_indicator (hA.prod hB)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases h1 : z.1 ∈ A <;> by_cases h2 : z.2 ∈ B <;> simp [indicator, φ₀, ψ₀, h1, h2]
  have h1 : ‖∫ z, ((φ₀ z.1 : ℝ) * ψ₀ z.2) • f z ∂μ.prod ν -
      ∫ z, ((φ z.1 : ℝ) * ψ z.2) • f z ∂μ.prod ν‖ ≤ M * δ :=
    calc _ ≤ max C 0 * ((∫ x, |(φ₀ x : ℝ) - φ x| ∂μ) * ν.real univ +
            μ.real univ * ∫ y, |(ψ₀ y : ℝ) - ψ y| ∂ν) :=
          norm_integral_smul_sub_integral_smul_le hf (fun z => (hC z).trans (le_max_left _ _))
            hφ₀ φ.continuous.measurable hψ₀ ψ.continuous.measurable
      _ ≤ max C 0 * (δ * ν.real univ + μ.real univ * δ) := by gcongr
      _ = M * δ := by
          simp only [M]
          ring
  have h2 : M * δ ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  rw [e]
  have h3 := norm_sub_norm_le (∫ z, ((φ₀ z.1 : ℝ) * ψ₀ z.2) • f z ∂μ.prod ν)
    (∫ z, ((φ z.1 : ℝ) * ψ z.2) • f z ∂μ.prod ν)
  linarith [h φ ψ]

end MeasureTheory
