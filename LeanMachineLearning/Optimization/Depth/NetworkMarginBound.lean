/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Depth.RademacherLayerPeeling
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
* `NeuralNetwork.measureReal_not_forall_marginError_realizeWeights_le_le`: the margin bound for deep
  networks with bounds for the Frobenius norms of the weight matrices.

## References

* M. Telgarsky, *Deep learning theory lecture notes* (2021), Theorems 13.4 and 14.2.
* N. Golowich, A. Rakhlin and O. Shamir, *Size-independent sample complexity of neural networks*,
  COLT 2018.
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

open scoped Matrix.Norms.Frobenius

/-- **The margin bound for deep networks.** Let the activations of the `L` hidden layers be
positively homogeneous and `ρ i`-Lipschitz, and let `γ > 0` be a margin. With probability at least
`1 - δ` over `n > 0` independent labelled samples `z k = (x k, y k)`, the following holds for all
weight matrices with Frobenius norms at most `B i` and every output coordinate `j`. The probability
of a nonpositive margin is at most the average ramp loss on the sample plus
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
  have : SecondCountableTopology A.Weights := inferInstanceAs (SecondCountableTopology
    ((i : Fin (L + 1)) → Fin (A.width i.succ) → Fin (A.width i.castSucc) → ℝ))
  let T := {w : A.Weights | ∀ i, ‖w i‖ ≤ B i} × Fin (A.width (Fin.last (L + 1)))
  have hA (j) : Continuous (A.activation j) := (hφ j).continuous
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (ProbabilityTheory.measureReal_not_forall_marginError_le_le P (T := T)
      (h := fun t x ↦ A.realizeWeights t.1 x t.2)
      (fun t ↦ ((continuous_apply t.2).comp
        (A.continuous_realizeWeights hA continuous_const continuous_id)).measurable)
      (fun x ↦ ?_) hγ hn hδ hδ1)
  · intro z hz hgood
    refine hz fun w hw j ↦ ?_
    have hR := empiricalRademacherComplexity_realizeWeights_le_of_frobenius A hφ hh
      (w := fun t : T ↦ t.1) (fun t ↦ t.1.property) (fun t ↦ t.2) fun k ↦ (z k).1
    have h := (hgood (⟨w, hw⟩, j)).trans (add_le_add_right (mul_le_mul_of_nonneg_left hR
      (EReal.coe_nonneg.2 (by positivity))) _)
    rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    linarith
  · exact continuous_prod_of_discrete_right.2 fun j ↦ (continuous_apply j).comp
      (A.continuous_realizeWeights hA continuous_subtypeVal continuous_const)

end NeuralNetwork
