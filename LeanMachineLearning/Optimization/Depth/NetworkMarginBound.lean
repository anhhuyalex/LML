/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Depth.RademacherLayerPeeling
public import LeanMachineLearning.Optimization.Depth.SpectralCoveringNumber
public import TauCeti.Statistics.Learning.Risk.Margin
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherGeneralization

/-!
# Margin bounds for deep networks

A deep network which classifies a sample with a large margin has a small probability of error, if
its weight matrices have small norms. The bound holds for all weights in a product of balls at the
same time. This set is uncountable, and the output is a continuous function of the weights.

## Main results

* `TauCeti.Neuromanifold.MLPSpec.continuous_realize`: the output of a network is a continuous
  function of the parameters and of the input.
* `NeuralNetwork.measureReal_not_forall_marginError_realizeWeights_le_le_of_rademacher`: a margin
  bound from a bound for the empirical Rademacher complexity.
* `NeuralNetwork.measureReal_not_forall_marginError_realizeWeights_le_le`: the margin bound for deep
  networks with bounds for the Frobenius norms of the weight matrices.
* `NeuralNetwork.measureReal_not_forall_marginError_realizeWeights_le_le_of_l2_opNorm`: the margin
  bound for deep networks with bounds for the operator norms of the weight matrices.

## References

* M. Telgarsky, *Deep learning theory lecture notes* (2021), Theorems 13.4, 14.2 and 16.2.
* N. Golowich, A. Rakhlin and O. Shamir, *Size-independent sample complexity of neural networks*,
  COLT 2018.
* P. Bartlett, D. Foster and M. Telgarsky, *Spectrally-normalized margin bounds for neural
  networks*, NeurIPS 2017.
-/

public section

open MeasureTheory Matrix NeuralNetwork TauCeti TauCeti.Neuromanifold
open scoped NNReal

namespace TauCeti.Neuromanifold.MLPSpec

variable {K E : Type*} [TopologicalSpace E] [TopologicalSpace K] [NonUnitalNonAssocSemiring K]
  [IsTopologicalSemiring K] {D : ℕ}

/-- Every layer of a network with continuous activations depends continuously on the parameters and
on the input. -/
theorem continuous_evalPrefix (A : MLPSpec K D) (hA : ∀ j, Continuous (A.activation j))
    {θ : E → A.Parameters} (hθ : Continuous θ) {x : E → Fin (A.width 0) → K} (hx : Continuous x)
    (i : Fin (D + 1)) : Continuous fun e ↦ A.evalPrefix (θ e) (x e) i := by
  induction i using Fin.induction with
  | zero => simpa using hx
  | succ i ih =>
    have hact : Continuous (A.layerActivation i) := by
      by_cases h : i.val + 1 < D
      · exact A.layerActivation_of_lt i h ▸ hA _
      · exact A.layerActivation_of_val_add_one_eq i (by omega) ▸ continuous_id
    have hi := (continuous_apply i).comp hθ
    simp only [evalPrefix_succ]
    exact continuous_pi fun j ↦ hact.comp <| ((continuous_apply j).comp
      (hi.fst.matrix_mulVec ih)).add ((continuous_apply j).comp hi.snd)

/-- **The output of a network with continuous activations is a continuous function** of the
parameters and of the input. -/
theorem continuous_realize (A : MLPSpec K D) (hA : ∀ j, Continuous (A.activation j))
    {θ : E → A.Parameters} (hθ : Continuous θ) {x : E → Fin (A.width 0) → K} (hx : Continuous x) :
    Continuous fun e ↦ A.realize (θ e) (x e) := by
  simpa only [realize_def] using A.continuous_evalPrefix hA hθ hx (Fin.last D)

/-- The output of a network without bias terms is a continuous function of the weights and of the
input, if the activations are continuous. -/
theorem continuous_realizeWeights (A : MLPSpec K D) (hA : ∀ j, Continuous (A.activation j))
    {w : E → A.Weights} (hw : Continuous w) {x : E → Fin (A.width 0) → K} (hx : Continuous x) :
    Continuous fun e ↦ A.realizeWeights (w e) (x e) := by
  simp only [realizeWeights_def, Function.comp_apply]
  refine A.continuous_realize hA (continuous_pi fun i ↦ ?_) hx
  simpa only [zeroBias_apply] using (continuous_pi_iff.1 hw i).prodMk continuous_const

end TauCeti.Neuromanifold.MLPSpec

namespace NeuralNetwork

/-- **From Rademacher complexities to margin bounds for deep networks.** Let the activations be
continuous, and let `S` be a set of pairs of weights and output coordinates. Let `R x` be a bound
for the empirical Rademacher complexity of these outputs on every sample `x`. With probability at
least `1 - δ` over `n > 0` independent labelled samples `z k = (x k, y k)`, the following holds for
all pairs in `S`. The probability of a nonpositive margin is at most the average ramp loss with the
margin `γ > 0` on the sample plus `2 / γ * R x + 3 √(log (1 / δ) / (2 n))`. -/
theorem measureReal_not_forall_marginError_realizeWeights_le_le_of_rademacher {L n : ℕ}
    (A : MLPSpec ℝ L) (hA : ∀ j, Continuous (A.activation j))
    {S : Set (A.Weights × Fin (A.width (Fin.last L)))} {R : (Fin n → Fin (A.width 0) → ℝ) → ℝ}
    (hR : ∀ x, empiricalRademacherComplexity
      (fun (t : S) u ↦ A.realizeWeights t.val.1 u t.val.2) x ≤ (R x : EReal))
    (P : Measure ((Fin (A.width 0) → ℝ) × Bool)) [IsProbabilityMeasure P] {γ : ℝ} (hγ : 0 < γ)
    (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ P).real {z | ¬∀ t ∈ S,
      marginError P (fun x ↦ A.realizeWeights t.1 x t.2) ≤
        (n : ℝ)⁻¹ * ∑ k, rampLoss γ (labelSign (z k).2 * A.realizeWeights t.1 (z k).1 t.2) +
        2 / γ * R (fun k ↦ (z k).1) + 3 * √(Real.log (1 / δ) / (2 * n))} ≤ δ := by
  have : SecondCountableTopology A.Weights := inferInstanceAs (SecondCountableTopology
    ((i : Fin L) → Fin (A.width i.succ) → Fin (A.width i.castSucc) → ℝ))
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (ProbabilityTheory.measureReal_not_forall_marginError_le_le P (T := S)
      (h := fun t x ↦ A.realizeWeights t.val.1 x t.val.2)
      (fun t ↦ ((continuous_apply t.val.2).comp
        (A.continuous_realizeWeights hA continuous_const continuous_id)).measurable)
      (fun x ↦ ?_) hγ hn hδ hδ1)
  · intro z hz hgood
    refine hz fun t ht ↦ ?_
    have h := (hgood ⟨t, ht⟩).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (hR fun k ↦ (z k).1) (EReal.coe_nonneg.2 (by positivity))) _)
    rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    linarith
  · have hout : Continuous fun t : A.Weights × Fin (A.width (Fin.last L)) ↦
        A.realizeWeights t.1 x t.2 :=
      continuous_prod_of_discrete_right.2 fun j ↦ (continuous_apply j).comp
        (A.continuous_realizeWeights hA continuous_id continuous_const)
    exact hout.comp continuous_subtypeVal

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- **The margin bound for deep networks with bounded Frobenius norms.** Let the activations of the
`L` hidden layers be positively homogeneous and `ρ i`-Lipschitz, and let `γ > 0` be a margin. With
probability at least `1 - δ` over `n > 0` independent labelled samples `z k = (x k, y k)`, the
following holds for all weight matrices with Frobenius norms at most `B i` and every output
coordinate `j`. The probability of a nonpositive margin is at most the average ramp loss on the
sample plus
`2 / (γ n) * ∏ B i * ∏ ρ i * ‖X‖_F * (1 + √(2 L log 2)) + 3 √(log (1 / δ) / (2 n))`, where `X` is
the matrix of the points `x k`. The widths do not occur in the bound. -/
theorem measureReal_not_forall_marginError_realizeWeights_le_le {L n : ℕ} (A : MLPSpec ℝ (L + 1))
    {ρ : Fin L → ℝ≥0} {B : Fin (L + 1) → ℝ} (hφ : ∀ i, LipschitzWith (ρ i) (A.activation i))
    (hh : ∀ i, PosHomogeneous (A.activation i)) (P : Measure ((Fin (A.width 0) → ℝ) × Bool))
    [IsProbabilityMeasure P] {γ : ℝ} (hγ : 0 < γ) (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ P).real {z | ¬∀ w : A.Weights, (∀ i, ‖w i‖ ≤ B i) → ∀ j,
      marginError P (fun x ↦ A.realizeWeights w x j) ≤
        (n : ℝ)⁻¹ * ∑ k, rampLoss γ (labelSign (z k).2 * A.realizeWeights w (z k).1 j) +
        2 / γ * (B (Fin.last L) * (∏ i, (ρ i * B i.castSucc)) *
          (√(∑ k, ∑ a, (z k).1 a ^ 2) * (1 + √(2 * L * Real.log 2))) / n) +
        3 * √(Real.log (1 / δ) / (2 * n))} ≤ δ := by
  let S : Set (A.Weights × Fin (A.width (Fin.last (L + 1)))) := {t | ∀ i, ‖t.1 i‖ ≤ B i}
  have hR (x : Fin n → Fin (A.width 0) → ℝ) :=
    empiricalRademacherComplexity_realizeWeights_le_of_frobenius A hφ hh
      (w := fun t : S ↦ t.val.1) (fun t ↦ t.property) (fun t ↦ t.val.2) x
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (measureReal_not_forall_marginError_realizeWeights_le_le_of_rademacher A
      (fun j ↦ (hφ j).continuous) hR P hγ hn hδ hδ1)
  exact fun z hz hgood ↦ hz fun w hw j ↦ hgood (w, j) hw

end Frobenius

section Spectral

open scoped Matrix.Norms.L2Operator

/-- **The margin bound for deep networks with bounded spectral norms.** Let the activation of the
layer `i` be `ρ i`-Lipschitz and zero at `0`; for the output layer this is the identity. Let `M` be
fixed reference weights and let `γ > 0` be a margin. With probability at least `1 - δ` over `n > 0`
independent labelled samples `z k = (x k, y k)`, the following holds for all weight matrices `w i`
with operator norm at most `s i` such that the Euclidean norms of the rows of `w i - M i` have sum
at most `b i`. The probability of a nonpositive margin of the output coordinate `j` is at most the
average ramp loss on the sample plus
`2 / γ * (12 K (1 + log⁺ (√n / 3)) / n) + 3 √(log (1 / δ) / (2 n))`, for
`K = ‖X‖_F * ∏ ρ i * s i * ((∑ i, (b i / s i) ^ (2 / 3)) ^ 3 * log (2 D)) ^ (1 / 2)`. Here `X` is
the matrix of the points `x k`, and `D ≠ 0` is at least the number of entries of each weight
matrix. -/
theorem measureReal_not_forall_marginError_realizeWeights_le_le_of_l2_opNorm {L n : ℕ}
    (A : MLPSpec ℝ L) {ρ s b : Fin L → ℝ≥0}
    (hρ : ∀ i, LipschitzWith (ρ i) (A.layerActivation i)) (h0 : ∀ i, A.layerActivation i 0 = 0)
    (M : A.Weights) {D : ℕ} (hD : D ≠ 0)
    (hcard : ∀ i : Fin L, A.width i.succ * A.width i.castSucc ≤ D)
    (j : Fin (A.width (Fin.last L))) (P : Measure ((Fin (A.width 0) → ℝ) × Bool))
    [IsProbabilityMeasure P] {γ : ℝ} (hγ : 0 < γ) (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ P).real {z | ¬∀ w : A.Weights, (∀ i, ‖w i‖ ≤ s i) →
      (∀ i, ∑ a, √(∑ l, (w i a l - M i a l) ^ 2) ≤ b i) →
      marginError P (fun x ↦ A.realizeWeights w x j) ≤
        (n : ℝ)⁻¹ * ∑ k, rampLoss γ (labelSign (z k).2 * A.realizeWeights w (z k).1 j) +
        2 / γ * (12 * (√(∑ k, ∑ a, (z k).1 a ^ 2) * (∏ i, (ρ i * s i : ℝ)) *
          √((∑ i, (b i / s i : ℝ) ^ (2 / 3 : ℝ)) ^ 3 * Real.log (2 * D))) *
            (1 + Real.posLog (√n / 3)) / n) +
        3 * √(Real.log (1 / δ) / (2 * n))} ≤ δ := by
  let S : Set (A.Weights × Fin (A.width (Fin.last L))) :=
    {t | ((∀ i, ‖t.1 i‖ ≤ s i) ∧ ∀ i, ∑ a, √(∑ l, (t.1 i a l - M i a l) ^ 2) ≤ b i) ∧ t.2 = j}
  have hR (x : Fin n → Fin (A.width 0) → ℝ) :=
    empiricalRademacherComplexity_realizeWeights_le_of_l2_opNorm A hρ h0
      (w := fun t : S ↦ t.val.1) (fun t ↦ t.property.1.1) M (fun t ↦ t.property.1.2) hD hcard j x
  have hj : (fun (t : S) x ↦ A.realizeWeights t.val.1 x j) =
      fun (t : S) x ↦ A.realizeWeights t.val.1 x t.val.2 := by
    ext t x
    rw [t.property.2]
  rw [hj] at hR
  have hA (i) : Continuous (A.activation i) := by
    have h := (hρ ⟨i.val, by omega⟩).continuous
    rwa [A.layerActivation_of_lt _ (by have := i.isLt; simp only; omega)] at h
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (measureReal_not_forall_marginError_realizeWeights_le_le_of_rademacher A hA hR P hγ hn hδ hδ1)
  exact fun z hz hgood ↦ hz fun w hw hb ↦ hgood (w, j) ⟨⟨hw, hb⟩, rfl⟩

end Spectral

end NeuralNetwork
