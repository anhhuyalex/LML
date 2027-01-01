/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.Clarke.PathDifferentiable
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Geometry.Neuromanifold.MLP.Basic
import LeanMachineLearning.Optimization.ImplicitBias.HomogeneousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Multilayer networks as functions of their weights

The output of a multilayer perceptron with path differentiable activations, such as the ReLU, is a
path differentiable function of its weights. So the chain rule holds along every absolutely
continuous curve of weights. If the activations are positively homogeneous and there are no bias
terms, the output is positively homogeneous in the weights, and its degree is the depth. These are
the two assumptions under which the smoothed margin does not decrease along gradient flow.

* `TauCeti.Neuromanifold.MLPSpec.pathDifferentiable_realize`: path differentiability in the weights.
* `TauCeti.Neuromanifold.MLPSpec.realizeWeights_smul`: homogeneity in the weights.
* `ImplicitBias.monotoneOn_smoothedMargin_of_mlp`: the smoothed margin of a homogeneous network does
  not decrease along the gradient flow of the exponential loss.

The weights may depend linearly on the trained parameters, so weight sharing is allowed.

## References

* K. Lyu and J. Li, *Gradient descent maximizes the margin of homogeneous neural networks*,
  ICLR 2020.
* M. Telgarsky, *Deep learning theory lecture notes* (2021), Section 9.1 and Theorem 10.3.
-/

public section

open Matrix Set

namespace TauCeti.Neuromanifold.MLPSpec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : ℕ}

/-- Every layer of a network with path differentiable activations is a path differentiable function
of parameters on which the weights and the biases depend in a path differentiable way. -/
theorem pathDifferentiable_evalPrefix (A : MLPSpec ℝ D)
    (hA : ∀ j, PathDifferentiable (A.activation j)) {θ : E → A.Parameters}
    (hW : ∀ i j k, PathDifferentiable fun w ↦ (θ w i).1 j k)
    (hb : ∀ i j, PathDifferentiable fun w ↦ (θ w i).2 j) (x : Fin (A.width 0) → ℝ)
    (i : Fin (D + 1)) (j : Fin (A.width i)) :
    PathDifferentiable fun w ↦ A.evalPrefix (θ w) x i j := by
  induction i using Fin.induction with
  | zero => simpa using contDiff_const.pathDifferentiable (n := 1) one_ne_zero
  | succ i ih =>
    simp only [evalPrefix_succ]
    have hact : PathDifferentiable (A.layerActivation i) := by
      by_cases h : i.val + 1 < D
      · exact A.layerActivation_of_lt i h ▸ hA _
      · exact A.layerActivation_of_val_add_one_eq i (by omega) ▸
          contDiff_id.pathDifferentiable (n := 1) one_ne_zero
    refine hact.comp (ContDiff.comp_pathDifferentiable (n := 1)
      (g := fun p : ((Fin (A.width i.castSucc) → ℝ) × (Fin (A.width i.castSucc) → ℝ)) × ℝ ↦
        (∑ k, p.1.1 k * p.1.2 k) + p.2) (by fun_prop) one_ne_zero
      (((PathDifferentiable.pi fun k ↦ hW i j k).prodMk (.pi fun k ↦ ih k)).prodMk (hb i j)))

/-- **The output of a network is path differentiable in its weights**, if the activations are path
differentiable and the weights and the biases depend on the parameters in a path differentiable
way. -/
theorem pathDifferentiable_realize (A : MLPSpec ℝ D)
    (hA : ∀ j, PathDifferentiable (A.activation j)) {θ : E → A.Parameters}
    (hW : ∀ i j k, PathDifferentiable fun w ↦ (θ w i).1 j k)
    (hb : ∀ i j, PathDifferentiable fun w ↦ (θ w i).2 j) (x : Fin (A.width 0) → ℝ)
    (j : Fin (A.width (Fin.last D))) : PathDifferentiable fun w ↦ A.realize (θ w) x j := by
  simpa only [realize_def] using A.pathDifferentiable_evalPrefix hA hW hb x (Fin.last D) j

/-- The output of a network without bias terms is path differentiable in its weights, if the
activations are path differentiable and the weights depend on the parameters in a path
differentiable way. -/
theorem pathDifferentiable_realizeWeights (A : MLPSpec ℝ D)
    (hA : ∀ j, PathDifferentiable (A.activation j)) {W : E → A.Weights}
    (hW : ∀ i j k, PathDifferentiable fun w ↦ W w i j k) (x : Fin (A.width 0) → ℝ)
    (j : Fin (A.width (Fin.last D))) : PathDifferentiable fun w ↦ A.realizeWeights (W w) x j := by
  simpa only [realizeWeights_def, Function.comp_apply] using A.pathDifferentiable_realize hA
    (θ := fun w ↦ A.zeroBias (W w)) (by simpa only [zeroBias_apply] using hW)
    (fun _ _ ↦ by simpa only [zeroBias_apply, Pi.zero_apply] using
      contDiff_const.pathDifferentiable (n := 1) one_ne_zero) x j

/-- **A network without bias terms is positively homogeneous in its weights**, and its degree is the
depth, if the activations are positively homogeneous of degree one. -/
theorem realizeWeights_smul (A : MLPSpec ℝ D)
    (hA : ∀ j, ∀ c : ℝ, 0 < c → ∀ u, A.activation j (c * u) = c * A.activation j u) {c : ℝ}
    (hc : 0 < c) (W : A.Weights) (x : Fin (A.width 0) → ℝ) :
    A.realizeWeights (c • W) x = c ^ D • A.realizeWeights W x := by
  have h (i : Fin (D + 1)) :
      A.evalPrefix (A.zeroBias (c • W)) x i = c ^ (i : ℕ) • A.evalPrefix (A.zeroBias W) x i := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hact (u : ℝ) : A.layerActivation i (c ^ (i.val + 1) * u) =
          c ^ (i.val + 1) * A.layerActivation i u := by
        by_cases h : i.val + 1 < D
        · rw [A.layerActivation_of_lt i h]
          exact hA _ _ (pow_pos hc _) u
        · rw [A.layerActivation_of_val_add_one_eq i (by omega), id, id]
      ext j
      rw [evalPrefix_succ, evalPrefix_succ, ih]
      simp only [zeroBias_apply, Pi.smul_apply, Pi.zero_apply, add_zero, smul_mulVec, mulVec_smul,
        smul_eq_mul, Fin.val_castSucc, Fin.val_succ]
      rw [← hact, pow_succ, mul_assoc]
  simpa [realizeWeights_def, realize_def] using h (Fin.last D)

end TauCeti.Neuromanifold.MLPSpec

namespace ImplicitBias

open TauCeti.Neuromanifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {D : ℕ}
  {ι : Type*} [Fintype ι] [Nonempty ι] {t₀ T : ℝ} {w : ℝ → E}

/-- **The smoothed margin of a homogeneous network does not decrease along gradient flow.** Let `A`
be a network of depth `D > 0` without bias terms, whose activations are path differentiable and
positively homogeneous, for example ReLU activations. Let its weights `Φ w` be a continuous linear
function of the parameters `w`, and let `y i * A.realizeWeights (Φ w) (x i) o` be the margin of the
example `i`, for a fixed output `o`. Let `w` be absolutely continuous on `[t₀, T]`, and for almost
every `t` let `w'(t) = -ζ` for some generalized gradient `ζ` of the exponential loss at `w t`. If
the smoothed margin is positive at `t₀`, then it is nondecreasing on `[t₀, T]`. -/
theorem monotoneOn_smoothedMargin_of_mlp (A : MLPSpec ℝ D) (hD : D ≠ 0)
    (hA : ∀ j, PathDifferentiable (A.activation j))
    (hAh : ∀ j, ∀ c : ℝ, 0 < c → ∀ u, A.activation j (c * u) = c * A.activation j u)
    (Φ : E →ₗ[ℝ] A.Weights) (hΦ : ∀ i j k, Continuous fun w ↦ Φ w i j k)
    (x : ι → Fin (A.width 0) → ℝ) (y : ι → ℝ) (o : Fin (A.width (Fin.last D))) (hT : t₀ ≤ T)
    (hw : AbsolutelyContinuousOnInterval w t₀ T)
    (hflow : ∀ᵐ t, t ∈ uIcc t₀ T → ∃ ζ ∈ TauCeti.clarkeSubdiff
      (fun w ↦ ∑ i, Real.exp (-(y i * A.realizeWeights (Φ w) (x i) o))) (w t),
        HasDerivAt w (-(InnerProductSpace.toDual ℝ E).symm ζ) t)
    (hpos : 0 < -Real.log (∑ i, Real.exp (-(y i * A.realizeWeights (Φ (w t₀)) (x i) o)))) :
    MonotoneOn (fun t ↦ -Real.log (∑ i, Real.exp (-(y i * A.realizeWeights (Φ (w t)) (x i) o))) /
      ‖w t‖ ^ (D : ℝ)) (Icc t₀ T) := by
  refine monotoneOn_smoothedMargin_of_clarke_flow
    (m := fun i w ↦ y i * A.realizeWeights (Φ w) (x i) o) (Nat.cast_pos.2 (Nat.pos_of_ne_zero hD))
    hT (fun i c hc v ↦ ?_) (fun i ↦ ?_) hw hflow hpos
  · rw [map_smul, A.realizeWeights_smul hAh hc, Real.rpow_natCast]
    exact mul_left_comm _ _ _
  · refine ContDiff.comp_pathDifferentiable (g := fun r : ℝ ↦ y i * r) (n := 1) (by fun_prop)
      one_ne_zero (A.pathDifferentiable_realizeWeights hA (W := Φ) (fun k j l ↦ ?_) (x i) o)
    let φ : E →L[ℝ] ℝ := ⟨{ toFun := fun w ↦ Φ w k j l, map_add' := by simp, map_smul' := by simp },
      hΦ k j l⟩
    exact φ.contDiff.pathDifferentiable (n := 1) one_ne_zero

end ImplicitBias
