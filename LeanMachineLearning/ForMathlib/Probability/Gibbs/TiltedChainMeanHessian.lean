/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainMean
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LipschitzHessian
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedMeasurable
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainHessian
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainMartingale
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LinearEnergy

/-!
# The mean second derivative of a recursion of Parisi type

Let `V 0, …, V n` be the functions of a recursion of Parisi type with the weights `ζ j`, and let
`X j` be the positions of the tilted chain. The mean of `V'' j (X j)` changes from one level to the
next by `ζ j` times the change of the mean of `V' j (X j) ^ 2`. If the last function is the
logarithm of a partition function whose energy is linear in the field, with coefficients `±1` in the
direction `u`, then its second derivative is `1 - V' n ^ 2`, and the sum over the levels is
`𝔼 V'' 1 (X 1) = 1 - ∑ i, (ζ (i + 1) - ζ i) 𝔼 (V' (i + 1) (X (i + 1))) ^ 2`. In the Parisi formula
this is the identity `∂F/∂(β²) = (1 - ∫ q² dζ(q)) / 2` for one coupling.

## Main results

* `ProbabilityTheory.integral_fderiv_fderiv_recursion_succ`: one step.
* `ProbabilityTheory.integral_fderiv_fderiv_recursion_eq`: the sum over the levels.
* `ProbabilityTheory.integral_fderiv_fderiv_first_step_eq`: the case of a linear energy.

## References

* [E. Marinari, J.-C. Mourrat, G. Parisi, arXiv:2612.39737]
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {n : ℕ} {T : Fin n → Type*} [∀ i, MeasurableSpace (T i)]
  {ν : ∀ i, Measure (T i)} [∀ i, IsProbabilityMeasure (ν i)] {A : ∀ i, T i → E} {ζ : ℕ → ℝ}
  {V : ℕ → E → ℝ} {D : ℝ≥0} (hA : ∀ i, Measurable (A i))
  (hexp : ∀ i r, Integrable (fun z => Real.exp (r * ‖A i z‖)) (ν i))
  (hV : ∀ (i : Fin n) x, V i x = logMeanExp (fun z => V (i + 1) (x + A i z)) (ν i) (ζ i))

local notation "𝐏" => Measure.tilted (Measure.pi ν) (tiltedChainLogDensity A ζ V n)

section Hessian

variable (hn : ∃ D₂ K, HasLipschitzHessian D D₂ K (V n))

include hA hexp hV hn

/-- The second derivatives of the functions of a recursion and the squares of their first
derivatives are measurable and bounded. -/
private theorem measurable_and_abs_le_of_recursion (u : E) {j : ℕ} (hj : j ≤ n) :
    (∃ C, (Measurable fun x => fderiv ℝ (fderiv ℝ (V j)) x u u) ∧
      ∀ x, |fderiv ℝ (fderiv ℝ (V j)) x u u| ≤ C) ∧
    (Measurable fun x => fderiv ℝ (V j) x u ^ 2) ∧
      ∀ x, |fderiv ℝ (V j) x u ^ 2| ≤ (D * ‖u‖) ^ 2 := by
  obtain ⟨D₂, K, h⟩ := exists_hasLipschitzHessian_of_recursion hA hexp hV hn hj
  have hc := h.differentiable_fderiv.continuous
  exact ⟨⟨_, (h.continuous_fderiv_fderiv_apply u u).measurable,
    (h.norm_fderiv_fderiv_apply_le · u u)⟩, by fun_prop, (h.abs_sq_fderiv_apply_le · u)⟩

/-- **The mean second derivative of consecutive levels.** The mean of the second derivative of
`V i` in the direction `u` at the position after `i` steps is the mean for `i + 1` plus `ζ i` times
the increase of the mean square of the first derivative. -/
theorem integral_fderiv_fderiv_recursion_succ (i : Fin n) (u : E) :
    ∫ y, fderiv ℝ (fderiv ℝ (V i)) (tiltedChainPosition A i y) u u ∂𝐏 =
      ∫ y, fderiv ℝ (fderiv ℝ (V (i + 1))) (tiltedChainPosition A (i + 1) y) u u ∂𝐏 +
        ζ i * (∫ y, fderiv ℝ (V (i + 1)) (tiltedChainPosition A (i + 1) y) u ^ 2 ∂𝐏 -
          ∫ y, fderiv ℝ (V i) (tiltedChainPosition A i y) u ^ 2 ∂𝐏) := by
  have hVm := measurable_recursion hA hexp hV hn
  have hi := integrable_exp_mul_recursion hA hexp hV hn
  have := isProbabilityMeasure_tilted_tiltedChainLogDensity hA hVm hi hV le_rfl
  have hint {j : ℕ} {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
      Integrable (fun y => f (tiltedChainPosition A j y)) 𝐏 :=
    .of_bound (hf.comp (measurable_tiltedChainPosition hA j)).aestronglyMeasurable C
      (ae_of_all _ fun y => hC _)
  have hm (f : E → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
      ∫ y, f (tiltedChainPosition A (i + 1) y) ∂𝐏 =
        ∫ y, ∫ z, f (tiltedChainPosition A i y + A i z)
          ∂(ν i).tilted (fun z => ζ i * V (i + 1) (tiltedChainPosition A i y + A i z)) ∂𝐏 := by
    simpa using integral_mul_comp_tiltedChainPosition_succ hA hVm hi hV i (G := fun _ => 1)
      measurable_const (C := 1) (by simp) (fun _ _ _ => rfl) hf hC
  have hB (j : ℕ) (hj : j ≤ n) := measurable_and_abs_le_of_recursion hA hexp hV hn u hj
  obtain ⟨⟨C, hBm, hBC⟩, hQm, hQC⟩ := hB _ i.isLt
  obtain ⟨-, hQm', hQC'⟩ := hB _ i.isLt.le
  have hint' (f : E → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
      Integrable (fun y => ∫ z, f (tiltedChainPosition A i y + A i z)
        ∂(ν i).tilted fun z => ζ i * V (i + 1) (tiltedChainPosition A i y + A i z)) 𝐏 := by
    have h1 : Measurable fun p : (∀ i, T i) × T i => tiltedChainPosition A i p.1 + A i p.2 :=
      ((measurable_tiltedChainPosition hA i).comp measurable_fst).add ((hA i).comp measurable_snd)
    refine .of_bound (stronglyMeasurable_integral_tilted_dep (((hVm _ i.isLt).comp h1).const_mul _)
      (hf.comp h1).stronglyMeasurable).aestronglyMeasurable C (ae_of_all _ fun y => ?_)
    exact norm_integral_tilted_le_of_ae_norm_le (hi i _) (ae_of_all _ fun z => hC _)
  have key (x : E) : fderiv ℝ (fderiv ℝ (V i)) x u u =
      ∫ z, fderiv ℝ (fderiv ℝ (V (i + 1))) (x + A i z) u u
        ∂((ν i).tilted fun z => ζ i * V (i + 1) (x + A i z)) +
      ζ i * (∫ z, fderiv ℝ (V (i + 1)) (x + A i z) u ^ 2
        ∂((ν i).tilted fun z => ζ i * V (i + 1) (x + A i z)) - fderiv ℝ (V i) x u ^ 2) := by
    rw [fderiv_fderiv_recursion_eq hA hexp hV hn i, fderiv_recursion_apply hA hexp hV hn i]
    simp only [← pow_two]
  have i1 := hint' _ hQm _ hQC
  have i2 := hint (j := i) hQm' hQC'
  have i3 := (i1.sub i2).const_mul (ζ i)
  simp only [Pi.sub_apply] at i3
  simp only [key]
  rw [hm _ hBm _ hBC, hm _ hQm _ hQC, integral_add (hint' _ hBm _ hBC) i3]
  exact congrArg (_ + ·) ((integral_const_mul _ _).trans (congrArg _ (integral_sub i1 i2)))

/-- **The mean second derivative of a level.** If the last function has the second derivative
`c - (V n)' ^ 2` in the direction `u` and the last weight `ζ n` is `1`, then the mean of the second
derivative of `V j` is `c` minus a sum over the levels `i > j` of the increments of the weights
times the mean squares of the first derivatives. -/
theorem integral_fderiv_fderiv_recursion_eq (hζn : ζ n = 1) {c : ℝ} {u : E}
    (hc : ∀ x, fderiv ℝ (fderiv ℝ (V n)) x u u = c - fderiv ℝ (V n) x u ^ 2) {j : ℕ} (hj : j ≤ n) :
    ∫ y, fderiv ℝ (fderiv ℝ (V j)) (tiltedChainPosition A j y) u u ∂𝐏 =
      c - ζ j * ∫ y, fderiv ℝ (V j) (tiltedChainPosition A j y) u ^ 2 ∂𝐏 -
        ∑ i ∈ Finset.Ico j n, (ζ (i + 1) - ζ i) *
          ∫ y, fderiv ℝ (V (i + 1)) (tiltedChainPosition A (i + 1) y) u ^ 2 ∂𝐏 := by
  induction hj using Nat.decreasingInduction with
  | self =>
    have := isProbabilityMeasure_tilted_tiltedChainLogDensity hA
      (measurable_recursion hA hexp hV hn) (integrable_exp_mul_recursion hA hexp hV hn) hV le_rfl
    obtain ⟨D₂, K, h⟩ := hn
    have hcd := h.differentiable_fderiv.continuous
    have hi : Integrable (fun y => fderiv ℝ (V n) (tiltedChainPosition A n y) u ^ 2) 𝐏 :=
      .of_bound ((by fun_prop : Measurable fun x => fderiv ℝ (V n) x u ^ 2).comp
        (measurable_tiltedChainPosition hA n)).aestronglyMeasurable ((D * ‖u‖) ^ 2)
          (ae_of_all _ fun y => h.abs_sq_fderiv_apply_le _ u)
    simp only [hc]
    rw [integral_sub (integrable_const c) hi]
    simp [hζn]
  | of_succ j hj ih =>
    rw [integral_fderiv_fderiv_recursion_succ hA hexp hV hn ⟨j, hj⟩, ih,
      Finset.sum_eq_sum_Ico_succ_bot hj]
    ring

end Hessian

section LinearEnergy

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {v : Ω → E →L[ℝ] ℝ} (hv : StronglyMeasurable v) (hD : ∀ ω, ‖v ω‖ ≤ D)
  (hVn : ∀ x, V n x = Real.log (∫ ω, Real.exp (v ω x) ∂ρ))

include hA hexp hV hv hD hVn

/-- **The mean second derivative after the first step, for a linear energy.** Let the last function
of the recursion be `x ↦ log ∫ exp (v ω x) dρ` for bounded linear forms `v ω`, and let `u` be a
direction with `v ω u = ±1`. If the weights go from `ζ 0 = 0` to `ζ n = 1`, then the mean of the
second derivative of `V 1` in the direction `u` at the first position is `1` minus the sum over the
levels of `ζ (i + 1) - ζ i` times the mean square of the conditional mean of `v ω u`. -/
theorem integral_fderiv_fderiv_first_step_eq (hn : 0 < n) (hζ0 : ζ 0 = 0) (hζn : ζ n = 1) {u : E}
    (hu : ∀ ω, v ω u ^ 2 = 1) :
    ∫ z, fderiv ℝ (fderiv ℝ (V 1)) (A ⟨0, hn⟩ z) u u ∂ν ⟨0, hn⟩ =
      1 - ∑ i : Fin n, (ζ (i + 1) - ζ i) *
        ∫ y, tiltedChainMean A ν ζ V (fun x => ∫ ω, v ω u ∂Measure.tilted ρ fun ω => v ω x) (i + 1)
          (tiltedChainPosition A (i + 1) y) ^ 2
            ∂Measure.tilted (Measure.pi ν) (tiltedChainLogDensity A ζ V n) := by
  have hr : ∃ D₂ K, HasLipschitzHessian D D₂ K (V n) := by
    rw [funext hVn]
    exact exists_hasLipschitzHessian_log_integral_exp_clm hv.aestronglyMeasurable hD
  have := isProbabilityMeasure_tilted_tiltedChainLogDensity hA (measurable_recursion hA hexp hV hr)
    (integrable_exp_mul_recursion hA hexp hV hr) hV le_rfl
  have h1 (x : E) : fderiv ℝ (V n) x u = ∫ ω, v ω u ∂Measure.tilted ρ fun ω => v ω x := by
    rw [funext hVn, fderiv_log_integral_exp_clm hv.aestronglyMeasurable hD]
  have hc (x : E) : fderiv ℝ (fderiv ℝ (V n)) x u u = 1 - fderiv ℝ (V n) x u ^ 2 := by
    have := isProbabilityMeasure_tilted (integrable_exp_clm_apply hv.aestronglyMeasurable hD x
      (ρ := ρ))
    rw [h1, funext hVn, fderiv_fderiv_log_integral_exp_clm hv.aestronglyMeasurable hD, ← pow_two]
    simp [← pow_two, hu]
  have h2 := integral_fderiv_fderiv_recursion_eq hA hexp hV hr hζn hc hn.le
  simp only [tiltedChainPosition_zero, integral_const, probReal_univ, one_smul, hζ0, zero_mul,
    sub_zero] at h2
  have h3 := fderiv_fderiv_recursion_eq hA hexp hV hr ⟨0, hn⟩ 0 u u
  simp only [hζ0, zero_mul, add_zero, zero_add, tilted_const] at h3
  rw [← h3, h2, ← Finset.range_eq_Ico, Finset.sum_range]
  refine congrArg (1 - ·) (Finset.sum_congr rfl fun i _ => ?_)
  simp only [fderiv_recursion_eq_tiltedChainMean hA hexp hV hr (Nat.succ_le_of_lt i.isLt), h1]

end LinearEnergy

end ProbabilityTheory
