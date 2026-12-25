/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.NTK.Foundations.MatrixUtil
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.GramProjector
public import LeanMachineLearning.Optimization.NTK.Foundations.MatrixMeasurability
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.ConvergenceInMeasureCalculus
public import LeanMachineLearning.Optimization.NTK.Foundations.IIDAverage
public import LeanMachineLearning.ForMathlib.Probability.SlutskyTightness
public import LeanMachineLearning.Optimization.NTK.Foundations.Concentration
public import LeanMachineLearning.Optimization.NTK.Foundations.InfinitePiPrefix
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.ForwardFlow
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.GronwallDecay
public import LeanMachineLearning.ForMathlib.Analysis.Normed.LocallyLipschitzAlgebra
public import LeanMachineLearning.ForMathlib.Topology.Order.ContinuousInduction

/-!
# NTK foundations

Network-independent tools used throughout the NTK development:

* `MatrixUtil`, `GramProjector`, `MatrixMeasurability`: matrix and Frobenius-norm facts
  (`matrixCLM`), Gram projectors (`IsStarProjection`), and measurability of matrix operations;
* `IIDAverage`, `ForMathlib` `SlutskyTightness` and `ConvergenceInMeasureCalculus`: i.i.d. averages
  with Chebyshev bounds, Slutsky/tightness/Markov lemmas, and convergence in measure for
  matrix-valued sequences;
* `InfinitePiPrefix`: restricting i.i.d. sequences/arrays to their first `n` coordinates;
* `Concentration`: standard-Gaussian moment and tail bounds with probability-measure union-bound
  algebra;
* `ForMathlib` `GronwallDecay`, `ContinuousInduction`, `ForwardFlow` and `LocallyLipschitzAlgebra`:
  exponential decay from a differential inequality, the bootstrap principle, and forward flows of
  fields that are Lipschitz on balls.
-/
