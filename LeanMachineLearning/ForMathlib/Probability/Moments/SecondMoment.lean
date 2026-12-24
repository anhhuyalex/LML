/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.PowSum
public import LeanMachineLearning.ForMathlib.Probability.Moments.Covariance
public import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Second moments (re-export)

This file used to hold the second-moment lemmas of six topics. They now live in

* `ForMathlib/MeasureTheory/Integral/Moment/CauchySchwarz.lean` (AM-GM and Cauchy–Schwarz, also for
  nested integrals);
* `ForMathlib/MeasureTheory/Integral/Moment/PowSum.lean` (integrals of powers of sums);
* `ForMathlib/Probability/Moments/Variance.lean` (variance, moment errors, centered moments);
* `ForMathlib/Probability/Moments/Covariance.lean` (second-moment matrices, traces).

It re-exports them, together with the imports it used to provide, because files outside the
generalization scope (Optimization) import it.
New code should import the specific file.
-/
