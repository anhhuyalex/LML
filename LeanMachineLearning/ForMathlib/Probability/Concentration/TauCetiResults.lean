/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.EdgeIsoperimetric
public import TauCeti.Analysis.Fourier.BooleanCube.Hypercontractivity
public import TauCeti.Analysis.Matrix.HoffmanWielandt
public import TauCeti.Analysis.MeanInequalities.LogSum
public import TauCeti.Analysis.Normed.Module.RademacherSum.Sharp
public import TauCeti.MeasureTheory.Integral.Entropy.Han
public import TauCeti.MeasureTheory.Measure.TotalVariation.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
public import TauCeti.Probability.Approximation.Poisson.LeCam
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.ConnectivityThreshold
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.TriangleCount
public import TauCeti.Probability.Concentration.EntropyMethod.Marton
public import TauCeti.Probability.Distributions.Chi.Gaussian
public import TauCeti.Probability.Distributions.Gumbel.Moments
public import TauCeti.Probability.Moments.Bennett
public import TauCeti.Probability.Moments.Poisson.Tail
public import TauCeti.Statistics.HighDimensional.SparseRecovery.Concentration

/-!
# Concentration inequalities that are proved in Tau Ceti

This module contains no declarations. It imports results of Tau Ceti that no other file of this
library uses, so that the blueprint can refer to them. They are statements of the book of Boucheron,
Lugosi and Massart:

* `ProbabilityTheory.iIndepFun.mgf_sum_sub_le_bennett` and
  `ProbabilityTheory.iIndepFun.measureReal_sum_sub_ge_le_bennett`: Bennett's inequality
  (Theorem 2.9);
* `TauCeti.Probability.HasPoissonUpperMGF.measureReal_ge_le_exp_neg_sq_mul_div_three` and
  `TauCeti.Probability.HasPoissonLowerMGF.measureReal_le_le_exp_neg_sq_mul_div_two`: the bounds of
  Angluin and Valiant (Exercise 2.10);
* `ProbabilityTheory.HasLaw.integral_gumbelMeasure` and
  `ProbabilityTheory.HasLaw.variance_gumbelMeasure`: the mean and the variance of the Gumbel
  distribution (Exercise 2.28);
* `TauCeti.Probability.sqrt_sub_one_le_integral_norm_stdGaussian` and
  `TauCeti.Probability.integral_norm_stdGaussian_le`: the mean of the norm of a Gaussian vector
  (Exercise 3.1);
* `SimpleGraph.variance_triangleCount`: the variance of the number of triangles of a random graph
  (Exercise 3.9);
* `SimpleGraph.tendsto_binomialRandom_logTime_real_setOf_connected_nhds_one`: the connectivity of a
  random graph above the threshold (Exercise 3.12, without the explicit bound);
* `Matrix.IsHermitian.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq`: the inequality of Hoffman
  and Wielandt (Exercise 3.16);
* `TauCeti.sum_mul_log_div_le`: the log-sum inequality (Exercise 4.3);
* `TauCeti.isLeast_measureReal_ne_of_isCoupling`: the total variation distance as a least
  probability of disagreement (Exercise 4.5);
* `TauCeti.Probability.tvDist_poissonBinomialMeasure_le_two_mul_sum_sq`: Le Cam's inequality
  (Exercise 4.14);
* `TauCeti.sum_card_filter_add_single_mem_le_card_mul_logb` and
  `TauCeti.two_mul_dens_mul_logb_inv_le_totalInfluence`: the edge isoperimetric inequality of the
  cube (Theorems 4.2 and 4.3);
* `MeasureTheory.Measure.sum_klDiv_map_restrict_le`: Han's inequality for relative entropies
  (Theorem 4.9);
* `TauCeti.cubeNorm_noise_le`: hypercontractivity on the cube (Theorems 5.17 and 5.18, and
  Corollary 5.19);
* `TauCeti.rademacherSecondMoment_le_sqrt_two_mul_rademacherMoment_one`: Khinchine's inequality with
  the best constant (Theorem 5.20);
* `MeasureTheory.Measure.marton` and `TauCeti.sum_sq_transport_pi_le`: Marton's transport inequality
  and its tensorization (Theorem 8.2 and Lemma 8.13);
* `TauCeti.wassersteinEDist_eq_eLpNorm_quantile_sub`: optimal transport on the line by quantile
  functions (Lemma 8.11);
* `TauCeti.measureReal_lt_restrictedIsometryConstant_le_of_concentration` and
  `TauCeti.measureReal_lt_restrictedIsometryConstant_le_of_gaussian`: restricted isometries
  (Theorem 13.14).

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013).
-/
