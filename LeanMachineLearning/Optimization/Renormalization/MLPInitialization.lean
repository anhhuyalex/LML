/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.Initialization
public import LeanMachineLearning.Optimization.Renormalization.ParameterizedMLP
public import TauCeti.Probability.Independence.Prod

/-!
# Independent Gaussian initialization of a fixed MLP shape

This file upgrades the single-layer initialization law to an explicit joint law on
`MLPShape.Params`. It is the rigorous meaning of the Chapter 2 density `p(θ)`: parameters in
different layers, as well as scalar coordinates within each layer, are independent.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace NeuralNetwork

universe u v

namespace MLPShape

/-- One pair of Gaussian initialization hyperparameters for every affine layer of a fixed shape. -/
def Hyperparams {m n : ℕ} : MLPShape m n → Type
  | .output => InitHyperparams
  | .hidden tail => InitHyperparams × tail.Hyperparams

/-- The joint independent Gaussian law of every parameter in a fixed MLP.

The outer product at a hidden constructor makes the first layer independent of all later layers;
`layerGaussianInit` supplies the independent scalar coordinates inside that layer. -/
def gaussianInit {m n : ℕ} : (S : MLPShape m n) → S.Hyperparams → Measure S.Params
  | .output, p => layerGaussianInit p (Fin m) (Fin n)
  | .hidden (k := k) tail, p =>
      (layerGaussianInit p.1 (Fin m) (Fin k)).prod (tail.gaussianInit p.2)

/-- Every full-network Gaussian initialization is a probability measure, by induction on the
architecture: the law at a hidden constructor is the product of the law of the first layer with the
law of the remaining layers. -/
instance instIsProbabilityMeasureGaussianInit {m n : ℕ} (S : MLPShape m n)
    (p : S.Hyperparams) : IsProbabilityMeasure (S.gaussianInit p) := by
  induction S with
  | output => exact instIsProbabilityMeasureLayerGaussianInit p _ _
  | hidden tail ih =>
    have := ih p.2
    exact inferInstanceAs (IsProbabilityMeasure ((layerGaussianInit p.1 _ _).prod _))

/-- A single index type for every scalar weight and bias in every layer of a fixed MLP. -/
def Coordinate {m n : ℕ} : MLPShape m n → Type
  | .output => LayerCoordinate (Fin m) (Fin n)
  | .hidden (k := k) tail => LayerCoordinate (Fin m) (Fin k) ⊕ tail.Coordinate

/-- The scalar-coordinate type of a finite MLP shape is finite. -/
private instance instFintypeCoordinate {m n : ℕ} (S : MLPShape m n) : Fintype S.Coordinate := by
  induction S with
  | output =>
      simp only [Coordinate]
      infer_instance
  | hidden tail ih =>
      simp only [Coordinate]
      letI : Fintype tail.Coordinate := ih
      infer_instance

/-- Read one scalar parameter from the structured parameter space of a fixed MLP. -/
def coordinate {m n : ℕ} (S : MLPShape m n) (c : S.Coordinate) (θ : S.Params) : ℝ :=
  match S with
  | .output => layerCoordinate c θ
  | .hidden tail =>
      match c with
      | Sum.inl c => layerCoordinate c θ.1
      | Sum.inr c => tail.coordinate c θ.2

/-- Variance assigned to a scalar coordinate by a full-network initialization. -/
def coordinateVariance {m n : ℕ} (S : MLPShape m n)
    (p : S.Hyperparams) (c : S.Coordinate) : ℝ≥0 :=
  match S with
  | .output =>
      match c with
      | Sum.inl _ => scaledWeightVariance p (Fin m)
      | Sum.inr _ => p.biasVariance
  | .hidden tail =>
      match c with
      | Sum.inl (Sum.inl _) => scaledWeightVariance p.1 (Fin m)
      | Sum.inl (Sum.inr _) => p.1.biasVariance
      | Sum.inr c => tail.coordinateVariance p.2 c

/-- Reading any scalar coordinate of an MLP parameter tuple is measurable. -/
private theorem measurable_coordinate {m n : ℕ} (S : MLPShape m n) (c : S.Coordinate) :
    Measurable (S.coordinate c) := by
  induction S with
  | output => exact measurable_layerCoordinate c
  | hidden tail ih =>
      exact Sum.rec (fun c => (measurable_layerCoordinate c).comp measurable_fst)
        (fun c => (ih c).comp measurable_snd) c

/-- Output-layer case of `map_coordinate_gaussianInit`.

Informal proof: after unfolding `coordinate`, `gaussianInit`, and `coordinateVariance`, this is
exactly the single-layer marginal lemmas `map_weight_layerGaussianInit` and
`map_bias_layerGaussianInit`. -/
private theorem map_coordinate_gaussianInit_output {m n : ℕ}
    (p : (MLPShape.output : MLPShape m n).Hyperparams)
    (c : (MLPShape.output : MLPShape m n).Coordinate) :
    Measure.map ((MLPShape.output : MLPShape m n).coordinate c)
        ((MLPShape.output : MLPShape m n).gaussianInit p) =
      gaussianReal 0 ((MLPShape.output : MLPShape m n).coordinateVariance p c) := by
  cases c with
  | inl ji =>
      simpa [coordinate, gaussianInit, coordinateVariance, layerCoordinate, Params] using
        map_weight_layerGaussianInit p (Fin m) (Fin n) ji.1 ji.2
  | inr j =>
      simpa [coordinate, gaussianInit, coordinateVariance, layerCoordinate, Params] using
        map_bias_layerGaussianInit p (Fin m) (Fin n) j

/-- Hidden-layer induction step for `map_coordinate_gaussianInit`.

Informal proof: split `c`. If `c` is in the first layer, rewrite the coordinate as a layer
coordinate composed with `Prod.fst`; `Measure.map_map` and `Measure.map_fst_prod` reduce the
marginal to the first-layer law because the tail law is a probability measure, then
`map_weight_layerGaussianInit`/`map_bias_layerGaussianInit` finish. If `c` is in the tail, use
`Prod.snd`, `Measure.map_snd_prod`, the probability-measure instance for the first-layer law, and
the induction hypothesis. This is the standard product-measure marginal argument documented at
`Mathlib.MeasureTheory.Constructions.Prod.Basic`. -/
private theorem map_coordinate_gaussianInit_hidden {m n k : ℕ} (tail : MLPShape k n)
    (ih : ∀ (p : tail.Hyperparams) (c : tail.Coordinate),
      Measure.map (tail.coordinate c) (tail.gaussianInit p) =
        gaussianReal 0 (tail.coordinateVariance p c))
    (p : (MLPShape.hidden tail : MLPShape m n).Hyperparams)
    (c : (MLPShape.hidden tail : MLPShape m n).Coordinate) :
    Measure.map ((MLPShape.hidden tail : MLPShape m n).coordinate c)
        ((MLPShape.hidden tail : MLPShape m n).gaussianInit p) =
      gaussianReal 0 ((MLPShape.hidden tail : MLPShape m n).coordinateVariance p c) := by
  cases c with
  | inl ji =>
      cases ji with
      | inl jiW =>
          simp only [coordinate, gaussianInit, coordinateVariance, layerCoordinate, Params]
          rw [show (fun q : LayerParams (Fin m) (Fin k) × tail.Params => q.1.1 jiW.1 jiW.2) =
              layerCoordinate (Sum.inl jiW) ∘ Prod.fst from rfl,
            ← Measure.map_map (measurable_layerCoordinate (Sum.inl jiW)) measurable_fst]
          simpa [layerCoordinate, Measure.map_fst_prod, measure_univ, one_smul] using
            map_weight_layerGaussianInit p.1 (Fin m) (Fin k) jiW.1 jiW.2
      | inr jB =>
          simp only [coordinate, gaussianInit, coordinateVariance, layerCoordinate, Params]
          rw [show (fun q : LayerParams (Fin m) (Fin k) × tail.Params => q.1.2 jB) =
              layerCoordinate (Sum.inr jB) ∘ Prod.fst from rfl,
            ← Measure.map_map (measurable_layerCoordinate (Sum.inr jB)) measurable_fst]
          simpa [layerCoordinate, Measure.map_fst_prod, measure_univ, one_smul] using
            map_bias_layerGaussianInit p.1 (Fin m) (Fin k) jB
  | inr c =>
      simp only [coordinate, gaussianInit, coordinateVariance, Params]
      rw [show (fun q : LayerParams (Fin m) (Fin k) × tail.Params => tail.coordinate c q.2) =
          tail.coordinate c ∘ Prod.snd from rfl,
        ← Measure.map_map (measurable_coordinate tail c) measurable_snd]
      simpa [Measure.map_snd_prod, measure_univ, one_smul] using ih p.2 c

/-- Every scalar parameter of a fixed MLP has its prescribed centered Gaussian marginal law.

Informal proof: induct on the shape and on whether the coordinate belongs to the first layer or
the tail. In the first case, project the first factor of the product and apply
`map_weight_layerGaussianInit` or `map_bias_layerGaussianInit`; in the second case, project the
tail factor and use the induction hypothesis. See Mathlib's product projection theorems:
`Mathlib.MeasureTheory.Constructions.Prod.Basic`. -/
theorem map_coordinate_gaussianInit {m n : ℕ} (S : MLPShape m n)
    (p : S.Hyperparams) (c : S.Coordinate) :
    Measure.map (S.coordinate c) (S.gaussianInit p) =
      gaussianReal 0 (S.coordinateVariance p c) := by
  induction S with
  | output => exact map_coordinate_gaussianInit_output p c
  | hidden tail ih => exact map_coordinate_gaussianInit_hidden tail ih p c

/-- Hidden-constructor step for full-network coordinate independence.

Informal proof: unfold `Coordinate`, `coordinate`, and `gaussianInit`. The coordinate family is the
sum of the first-layer scalar coordinate family and the tail scalar coordinate family on the two
factors of the product measure. Apply `ProbabilityTheory.iIndepFun.sumElim_prod` with
`iIndepFun_layerCoordinate_layerGaussianInit` for the first layer and the induction hypothesis for
the tail. -/
private theorem iIndepFun_coordinate_gaussianInit_hidden {m n k : ℕ} (tail : MLPShape k n)
    (p : (MLPShape.hidden tail : MLPShape m n).Hyperparams)
    (ih : iIndepFun (fun c : tail.Coordinate => tail.coordinate c) (tail.gaussianInit p.2)) :
    iIndepFun
      (fun c : (MLPShape.hidden tail : MLPShape m n).Coordinate =>
        (MLPShape.hidden tail : MLPShape m n).coordinate c)
      ((MLPShape.hidden tail : MLPShape m n).gaussianInit p) := by
  have h := (iIndepFun_layerCoordinate_layerGaussianInit p.1 (Fin m) (Fin k)).sumElim_prod ih
  refine h.congr fun c => ae_of_all _ fun θ => ?_
  cases c <;> rfl

/-- All scalar weights and biases in all layers of a fixed MLP are jointly independent.

Informal proof: `iIndepFun_layerCoordinate_layerGaussianInit` gives joint independence in the first
layer, and the induction hypothesis gives it in the tail. The two families are independent because
the full law is their product; combining them along the sum index `S.Coordinate` proves the result.
See Mathlib's independence API:
`Mathlib.Probability.Independence.Basic`. -/
theorem iIndepFun_coordinate_gaussianInit {m n : ℕ} (S : MLPShape m n)
    (p : S.Hyperparams) :
    iIndepFun (fun c : S.Coordinate => S.coordinate c) (S.gaussianInit p) := by
  induction S with
  | output => exact iIndepFun_layerCoordinate_layerGaussianInit p (Fin _) (Fin _)
  | hidden tail ih =>
      exact iIndepFun_coordinate_gaussianInit_hidden tail p (ih p.2)

end MLPShape

end NeuralNetwork

end

end
