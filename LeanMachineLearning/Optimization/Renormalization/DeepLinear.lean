/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Asymptotics
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.BalancedFlow
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.BalancedFlowExistence
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.BalancedFlowRate
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Basic
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.BatchCovariance
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.DepthLimits
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Fluctuations
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.GaussianApproximation
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.GaussianLayer
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.LargeDepth
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Limits
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.LogNormalLimit
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Moments
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.OptimalRate
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.OutputSymmetry
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.PowerLawRate
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.PowerLawTask
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.ScaleMixture
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.WeightFlow
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.WeightFlowRate
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.WeightLaw

/-!
# Deep linear networks

The files `BalancedFlow*`, `PowerLaw*` and `WeightFlow*` treat training. All other files treat
networks at Gaussian initialization. There the network is `S.eval id θ x` for a shape `S`. Every
layer has its own weight variance and its own bias variance, and the hidden widths are arbitrary.

* `Basic`: the normalized Gram matrix of a batch, hidden widths and layerwise hyperparameters.
* `GaussianLayer`: the law of the outputs of one layer.
* `ScaleMixture`: the law of the output on one input as a Gaussian law with a random variance.
* `Moments`, `Fluctuations`: moments, cumulants and the mean square of the output.
* `OutputSymmetry`: the law depends on the inputs only through their normalized Gram matrix.
* `BatchCovariance`: the covariance of the outputs on several inputs.
* `GaussianApproximation`: the distance of the characteristic function from the Gaussian one.
* `OptimalRate`: the order `1 / n` of this distance is optimal.
* `Limits`: weak limits when the widths grow.
* `Asymptotics`, `DepthLimits`: expansions in the width, and limits when the depth grows, alone or
  together with the width.
* `LogNormalLimit`: the log-normal limit when the depth and the width grow together.
* `LargeDepth`: the output tends to zero when the depth grows at bounded width.
* `WeightLaw`: an example with weights that are not Gaussian.
* `BalancedFlow`: training of a network with balanced weights by gradient flow.
* `BalancedFlowRate`: the rate at which the loss of such a network decreases.
* `BalancedFlowExistence`: existence and uniqueness of this flow.
* `PowerLawTask`, `PowerLawRate`: the squared loss for data with power laws, and its rate.
* `WeightFlow`: gradient flow on the weight matrices, the conservation law, and the reduction of
  balanced weights to the balanced flow.
* `WeightFlowRate`: existence and the rates of the loss for the weight matrices.
-/
