/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.SymmetricSublinear

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.SublinearJensen
import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Statistics.Learning.Risk.Basic

/-!
# From random signs to symmetric variables by truncation

For a sublinear functional `F` and independent symmetric variables `g i`, truncation of the `g i` at
a level `M` gives `𝔼 F(g) ≤ M * 𝔼 F(σ) + 𝔼 F(g 1_{|g| > M})` with independent uniform signs `σ i`.
If the variables have second moments at most `v i` and `F u ≤ C ∑ i, |u i|`, the last term is at
most `C (∑ i, v i) / M`.

## Main results

* `ProbabilityTheory.integral_pi_le_mul_average_labelSign_add`: the truncation inequality.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.2(c).
-/

public section

open MeasureTheory Set TauCeti

variable {ι : Type*} [Fintype ι]

/-- The image of a symmetric measure under a measurable odd function is symmetric. -/
theorem MeasureTheory.Measure.isNegInvariant_map_of_odd {G H : Type*} [MeasurableSpace G]
    [MeasurableSpace H] [Neg G] [Neg H] [MeasurableNeg G] [MeasurableNeg H] {μ : Measure G}
    [μ.IsNegInvariant] {φ : G → H} (hφ : Measurable φ) (hodd : φ.Odd) :
    (μ.map φ).IsNegInvariant := by
  refine ⟨?_⟩
  rw [Measure.neg_def, Measure.map_map measurable_neg hφ]
  have h : Neg.neg ∘ φ = φ ∘ Neg.neg := funext fun x => (hodd x).symm
  rw [h, ← Measure.map_map hφ measurable_neg, Measure.map_neg_eq_self]

namespace ProbabilityTheory

variable {F : (ι → ℝ) → ℝ} {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
  [∀ i, (ν i).IsNegInvariant] [DecidableEq ι]

/-- **From random signs to symmetric variables by truncation**: let `F` be sublinear with
`F u ≤ C ∑ i, |u i|`, and let the `g i` be independent and symmetric with `𝔼 (g i ^ 2) ≤ v i`.
Then `𝔼 F(g) ≤ M * 𝔼 F(σ) + C * (∑ i, v i) / M` for every `M > 0`. -/
theorem integral_pi_le_mul_average_labelSign_add
    (hsmul : ∀ c : ℝ, 0 < c → ∀ x, F (c • x) = c * F x) (hadd : ∀ x y, F (x + y) ≤ F x + F y)
    {C M : ℝ} {v : ι → ℝ} (hC : 0 ≤ C) (hFC : ∀ u, F u ≤ C * ∑ i, |u i|) (hM : 0 < M)
    (hν : ∀ i, MemLp id 2 (ν i)) (hv : ∀ i, ∫ x, x ^ 2 ∂ν i ≤ v i) :
    ∫ g, F g ∂Measure.pi ν ≤
      M * (((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, F (fun i => labelSign (σ i))) +
        C * (∑ i, v i) / M := by
  have hF := continuous_of_sublinear hsmul hadd
  have hν1 (i : ι) : Integrable (fun x => x) (ν i) := (hν i).integrable one_le_two
  set τ : ℝ → ℝ := fun x => if |x| ≤ M then x else 0 with hτ
  have hτm : Measurable τ := Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
    measurable_id measurable_const
  have hτM (x : ℝ) : |τ x| ≤ M := by
    by_cases h : |x| ≤ M <;> simp [hτ, h, hM.le]
  have hτo : τ.Odd := fun x => by
    by_cases h : |x| ≤ M <;> simp [hτ, h]
  have hrest (x : ℝ) : |x - τ x| ≤ x ^ 2 / M := by
    by_cases h : |x| ≤ M
    · simp only [hτ, h, ite_true, sub_self, abs_zero]
      positivity
    · simp only [hτ, h, ite_false, sub_zero]
      rw [le_div_iff₀ hM, ← sq_abs, sq]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (abs_nonneg x)
  have (i : ι) := (Measure.isProbabilityMeasure_map_iff (μ := ν i) hτm.aemeasurable).2 inferInstance
  have (i : ι) := Measure.isNegInvariant_map_of_odd (μ := ν i) hτm hτo
  have hτi (i : ι) : Integrable (fun x => x) ((ν i).map τ) :=
    Integrable.of_bound aestronglyMeasurable_id M <|
      (ae_map_iff hτm.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))).2
        (ae_of_all _ fun x => hτM x)
  have hmap : (Measure.pi ν).map (fun g i => τ (g i)) = Measure.pi fun i => (ν i).map τ :=
    Measure.pi_map_pi fun i => hτm.aemeasurable
  have hτm' : Measurable fun (g : ι → ℝ) i => τ (g i) := by fun_prop
  -- the truncated variables
  have h1 : ∫ g, F (fun i => τ (g i)) ∂Measure.pi ν ≤
      M * (((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, F (fun i => labelSign (σ i))) := by
    have h := integral_pi_le_integral_norm_mul_average_labelSign hsmul hadd hτi
    rw [← hmap, integral_map hτm'.aemeasurable hF.aestronglyMeasurable,
      integral_map hτm'.aemeasurable continuous_norm.aestronglyMeasurable] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (average_labelSign_nonneg hsmul hadd))
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const M)
      (ae_of_all _ fun g => (pi_norm_le_iff_of_nonneg hM.le).2 fun i => hτM (g i))).trans ?_
    simp
  have hsq (i : ι) : Integrable (fun g : ι → ℝ => g i ^ 2 / M) (Measure.pi ν) :=
    (integrable_comp_eval (μ := ν) (i := i) (f := fun x => x ^ 2)
      (hν i).integrable_sq).div_const M
  have hFi : Integrable F (Measure.pi ν) := (integrable_id_pi hν1).comp_of_sublinear hF hsmul
  have hτFi : Integrable (fun g : ι → ℝ => F fun i => τ (g i)) (Measure.pi ν) := by
    have h := (integrable_id_pi hτi).comp_of_sublinear hF hsmul
    rw [← hmap] at h
    exact h.comp_measurable hτm'
  have hle (g : ι → ℝ) : F g ≤ F (fun i => τ (g i)) + C * ∑ i, g i ^ 2 / M := by
    have h := hadd (fun i => τ (g i)) fun i => g i - τ (g i)
    rw [show ((fun i => τ (g i)) + fun i => g i - τ (g i)) = g by ext; simp] at h
    refine h.trans (add_le_add_right ((hFC _).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => hrest (g i)) hC)) _)
  have hsum : Integrable (fun g : ι → ℝ => C * ∑ i, g i ^ 2 / M) (Measure.pi ν) :=
    (integrable_finsetSum _ fun i _ => hsq i).const_mul C
  refine (integral_mono hFi (hτFi.add hsum) hle).trans ?_
  rw [Pi.add_def, integral_add hτFi hsum]
  refine add_le_add h1 ?_
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hsq i]
  have h2 (i : ι) : ∫ g, g i ^ 2 / M ∂Measure.pi ν ≤ v i / M := by
    rw [integral_div, integral_comp_eval (μ := ν) (i := i) (f := fun x => x ^ 2) (by fun_prop)]
    exact div_le_div_of_nonneg_right (hv i) hM.le
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h2 i) hC).trans_eq ?_
  rw [← Finset.sum_div, mul_div_assoc]

end ProbabilityTheory
