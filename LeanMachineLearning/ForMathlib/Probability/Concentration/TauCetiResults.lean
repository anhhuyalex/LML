/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.Analysis.Fourier.BooleanCube.EdgeIsoperimetric
public import TauCeti.Analysis.Fourier.BooleanCube.Hypercontractivity
public import TauCeti.Analysis.Fourier.BooleanCube.Noise.TwoPointMoment
public import TauCeti.Analysis.Matrix.Eigenvalues.CourantFischer
public import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
public import TauCeti.Analysis.Matrix.HoffmanWielandt
public import TauCeti.Analysis.Matrix.SpectralMeasure.RankPerturbation
public import TauCeti.Analysis.MeanInequalities.LogSum
public import TauCeti.Analysis.Normed.Module.RademacherSum.Sharp
public import TauCeti.MeasureTheory.Integral.Entropy.Han
public import TauCeti.MeasureTheory.Measure.Haar.ZeroLocus
public import TauCeti.MeasureTheory.Measure.Matrix.Charpoly.Discriminant
public import TauCeti.MeasureTheory.Measure.TotalVariation.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
public import TauCeti.Probability.Approximation.Poisson.LeCam
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.ConnectivityThreshold
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.TriangleCount
public import TauCeti.Probability.Concentration.EntropyMethod.Marton
public import TauCeti.Probability.Concentration.Poincare.CompactSupport
public import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate
public import TauCeti.Probability.Concentration.Poincare.Linearization
public import TauCeti.Probability.Copula.Covariance
public import TauCeti.Probability.Distributions.Chi.Gaussian
public import TauCeti.Probability.Distributions.Gumbel.Moments
public import TauCeti.Probability.Distributions.Rademacher.Khintchine
public import TauCeti.Probability.Distributions.Semicircle.Moments
public import TauCeti.Probability.MarkovChain.LogSobolev.TwoPoint
public import TauCeti.Probability.Moments.Bennett
public import TauCeti.Probability.Moments.Poisson.Tail
public import TauCeti.Probability.OrnsteinUhlenbeck.Hermite
public import TauCeti.Probability.OrnsteinUhlenbeck.Sharpness
public import TauCeti.Probability.RandomField.GaussianField.BorellTIS
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Normalization
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Eigenvalues
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Measure
public import TauCeti.Probability.RandomSums.TailContraction
public import TauCeti.RingTheory.Polynomial.Hermite.GeneratingFunction
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
public import TauCeti.Statistics.HighDimensional.SparseRecovery.Concentration

/-!
# Results on concentration that are proved in Tau Ceti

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
* `Matrix.IsHermitian.eigenvalues₀_eq_iSup_iInf`,
  `Matrix.IsHermitian.interlaces_eigenvalues₀_submatrix` and
  `Matrix.IsHermitian.abs_spectralMeasure_Iic_sub_le_rank_div_card`: the min-max formula, Cauchy's
  interlacing theorem and the rank inequality (Exercises 6.2 and 6.3);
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
* `ProbabilityTheory.iIndepFun.measure_lt_norm_sum_smul_le`: the contraction principle for tail
  probabilities (Boucheron, Lugosi and Massart, Exercise 11.10).
* `TauCeti.rademacherSecondMoment_le_sqrt_two_mul_rademacherMoment_one`: Khinchine's inequality with
  the best constant (Theorem 5.20);
* `MeasureTheory.Measure.variance_le_of_forall_entropy_sq_le_of_bounded`: the Poincaré
  inequality from the logarithmic Sobolev inequality (Exercise 5.2);
* `ProbabilityTheory.Kernel.logSobolevConstant_bool` and
  `MeasureTheory.Measure.twoPointConstant_mul_entropy_sq_le_variance`: the best constant on the
  two-point space (Exercises 5.3 and 5.4);
* `TauCeti.twoPointMoment_smul_le_iff`: the two-point inequality for vectors (Exercise 5.7);
* `TauCeti.Probability.integral_norm_sum_smul_pow_le_doubleFactorial_mul`: Khintchine's inequality
  for even moments (Exercise 5.10);
* `TauCeti.Probability.logSobolevInequality_stdGaussian_iff`: the best constant in the Gaussian
  logarithmic Sobolev inequality (Exercise 5.11);
* `MeasureTheory.Measure.LogSobolevInequality.apply_of_contDiff_one`: the logarithmic Sobolev
  inequality for `C¹` functions (Exercise 5.12);
* `ProbabilityTheory.IsGaussianProcess.integrable_iSup_of_continuous` and
  `ProbabilityTheory.IsGaussianProcess.measure_lt_iSup_sub_integral_le_of_continuous`: the supremum
  of a continuous Gaussian process (Exercise 5.14);
* `TauCeti.Probability.ouSemigroup_hermiteProd` and
  `TauCeti.Probability.exists_eLpNorm_ouSemigroup_gt`: eigenfunctions of the Ornstein–Uhlenbeck
  semigroup, and the optimality of Nelson's theorem (Exercises 5.20 and 5.21);
* `Polynomial.hasSum_hermite_generating_function_real` and
  `TauCeti.christoffelDarboux_of_recurrence`: Hermite polynomials (Exercise 5.22);
* `TauCeti.Probability.hasLaw_hermitianConj_gueMeasure_iff`: unitary invariance (Exercise 5.23);
* `MvPolynomial.measure_setOf_eval_eq_zero`: the zeros of a polynomial (Exercise 5.24), and, from
  Mathlib, `Polynomial.resultant_eq_zero_iff` (Exercise 5.25);
* `TauCeti.Probability.gaussianEnsemble_eigenvalue_density`: the density of the eigenvalues
  (Exercises 5.26–5.30 and 5.36);
* `TauCeti.Probability.integral_exp_mul_prod_abs_sub_rpow_eq_hermiteBetaSelbergConst` and
  `TauCeti.Probability.integral_pow_two_mul_semicircleMeasure`: Mehta's integral and the moments of
  the semicircle law (Exercises 5.31 and 5.32);
* `MeasureTheory.Measure.marton` and `TauCeti.sum_sq_transport_pi_le`: Marton's transport inequality
  and its tensorization (Theorem 8.2 and Lemma 8.13);
* `TauCeti.wassersteinEDist_eq_eLpNorm_quantile_sub`: optimal transport on the line by quantile
  functions (Lemma 8.11 and Exercise 8.4);
* `TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub`: the same distance by distribution
  functions (Exercise 8.5);
* `ProbabilityTheory.HasLaw.covariance_le_covariance_comonotoneLaw`: Fréchet's inequality
  (Exercise 8.6);
* `TauCeti.measureReal_lt_restrictedIsometryConstant_le_of_concentration` and
  `TauCeti.measureReal_lt_restrictedIsometryConstant_le_of_gaussian`: restricted isometries
  (Theorem 13.14).

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013).
-/
