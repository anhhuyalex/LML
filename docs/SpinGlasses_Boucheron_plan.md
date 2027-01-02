# Boucheron, Lugosi and Massart, *Concentration Inequalities*: formalization plan

Source: `docs/SpinGlasses_Boucheron_source_text.md` (Oxford University Press, 2013; the text is in the
user's checkout and is not committed). Blueprint: `blueprint/src/chapters/probability_boucheron.tex`. Branch `vanhandel`. Started 2026-12-29, after van Handel's notes.

## Rules

* A statement that LML, Tau Ceti or Mathlib already has gets a short blueprint entry: what it says,
  `\litsource` with the number in the book, the Lean name, a link to the longer entry if there is one.
  The Lean name is entered only after the statement was read and compared with the book.
* A new statement is proved in the generality the proof allows: any index type, any measurable
  spaces for the coordinates, `Measure.pi`, measurable `g i` not depending on the `i`-th coordinate
  in place of infima, no countability or boundedness that the proof does not use.
* Every misprint or false statement gets a counterexample and a line in the errata section.

## Where the statements stand (first pass by title and docstring, 2026-12-29)

"Tau Ceti: file" or "LML: file" is where the matching result was found; names are confirmed when the
blueprint entry is written. **Missing** means that no version was found in either library.

| Statements | State |
| --- | --- |
| 2.1 (moments and sub-Gaussian tails), 2.2, 2.8 (Hoeffding) | LML: `Moments/{TailMoment,MomentChernoff}.lean`; Mathlib `HasSubgaussianMGF` |
| 2.3 (moments and sub-gamma tails), 2.4 (generalized inverse of `ψ*`) | **done**: `Moments/SubGammaMoments.lean`, with `2c` in place of `4c` and a repaired proof of the converse; it uses `Integral/Moment/QuantileTail.lean`, which also shortens `Moments/TailMoment.lean`. 2.4: `CumulantMaximum.lean`, for any set of positive `λ` and any function |
| 2.5, 2.6 (maxima) | Tau Ceti: `Moments/SubGaussian/Maximum.lean`, `Moments/SubGamma.lean`; LML: `CumulantMaximum.lean` |
| 2.9, 2.10, 2.11 (Bennett, Bernstein) | Tau Ceti: `Moments/Bennett.lean`, `Moments/Bernstein/` |
| 2.13 (Johnson–Lindenstrauss) | **done**: `RandomProjection/SubGaussianRows.lean`, for independent isotropic sub-Gaussian rows in any inner product space, constant 72 in place of 100. It uses new sub-gamma bounds for `X² − E X²` in `Moments/SubGaussian/Square.lean`. Kept: the constants 1600 and 16 in `RowGramConcentration.lean` and the Hopfield files, because the explicit constants 204800 and 819200 there depend on them |
| 2.14, 2.15, 2.16 | LML: `ChebyshevAssociation.lean`, `PositiveAssociation.lean`; 2.16 (Minkowski's integral inequality): Tau Ceti `Integral/MinkowskiIntegral.lean` |
| Exercises 2.1, 2.3 | done: `Moments/OneSidedChebyshev.lean`, with bounds for quantiles; the median is the case `p = 1/2` |
| Exercise 2.2 | done: `Moments/TailMoment.lean`, any real moment of a normed-group valued variable, any exponent of the tail |
| Exercises 2.4, 2.9, 2.10, 2.11, 2.14 | Tau Ceti and Mathlib. 2.10 is there with the deviation `n p ε`; the printed bound is weaker than Hoeffding's |
| Exercise 2.5 | done, corrected (`q = 0` must be admitted): `Moments/MomentChernoff.lean`, with a counterexample |
| Exercise 2.6 | done for any mean: `Moments/LogMeanExp/CGFQuotient.lean`, from two general lemmas on convex functions (`Convex/DerivEndpoint.lean`, `Convex/InteriorUpperBounds.lean`, the second one in topological vector spaces). The same right derivative weakened the replica limit `t⁻¹ log E Z^t → E log Z`: one positive moment of `Z` and `E |log Z| < ∞` are enough |
| Exercise 2.7 | done: `Gaussian/TailSupremum.lean` |
| Exercise 2.8 | first inequality `Real.neg_log_one_sub_le`, second one Tau Ceti `Real.sq_div_le_bennettH`, third one `sq_div_le_one_add_sub_sqrt` |
| Exercises 2.12, 2.13 | done for independent `[0, 1]`-valued variables: `Concentration/UnitIntervalSumTail.lean`, from new lower bounds for `klBin` |
| Exercise 2.15 | done for `λ ≥ 0`, false for `λ < 0`: `Moments/BennettVariance.lean`. Kept: one variable; the sum follows from the product of the mgfs and has no caller |
| Exercise 2.16 | LML `HasSubgaussianMGF.variance_le` |
| Exercise 2.17 | done: `Gaussian/LogMeanExp/ExpectedMaximumLimit.lean`, from the free energy of the random energy model |
| Exercises 2.18–2.20 | done, corrected: `Moments/PoissonMaximum.lean`, for any variables with the upper Poisson mgf bound and any parameter `m` |
| Exercise 2.21 | done. First part with `C = 1` and real `q`: `Moments/SubGammaUpperTailMoments.lean`. Converse for the positive part only, with the variance factor `45 A + 121 B²` and the scale `11 B / 2`: `Moments/SubGammaMoments.lean` |
| Exercises 2.22, 2.23 | done: `Moments/FactorialMoments.lean` |
| Exercise 2.24 | done: `Moments/StopLossTail.lean` |
| Exercise 2.25 | done: `Distributions/Gaussian/StandardVector/QuadraticFormLpNorm.lean`, constants `1/16` and `4`. The upper bound holds for every matrix; the lower bound for symmetric matrices and every centring constant. Symmetry is needed there: the form of an antisymmetric matrix is zero. The decoupling step is stated for operators on any Euclidean space |
| Exercise 2.26 | done, corrected (`E h g ≥ 0` is needed): `ChebyshevAssociation.lean`. Kept: the variation hypothesis for all pairs, as in the association inequality |
| Exercise 2.27 | done, corrected (`E X_i = 0` is needed): `Moments/PowerExponentialTail.lean`, different laws, tails `κ exp (-u^p)`, constant `8 (1 + κ) exp (2^(q-2))`. The case `p = 1` is a new criterion in `Moments/SubExponentialCriterion.lean`; `p ≥ 2` was there (`SubGaussian/GaussianTail.lean`). Kept: `p ≤ 2` in the sum, because the bound for `p > 2` is weaker than the Gaussian one |
| Exercise 2.28 | done for any location and scale: `Distributions/GumbelSubGamma.lean`; mean and variance in Tau Ceti |
| 3.1, 3.2, 3.7, 3.8, 3.17, 3.20 | Tau Ceti: `Concentration/EfronStein.lean`, `Poincare/`; LML: `LargestConfiguration.lean`, `ConvexPoincare.lean` |
| 3.21 | done: `evariance_poissonMeasure_le` (`CompoundPoincare.lean`) |
| Exercises 3.1, 3.9, 3.16 | Tau Ceti: `Chi/Gaussian.lean`, `BinomialRandomGraph/TriangleCount.lean`, `Matrix/HoffmanWielandt.lean` |
| Exercises 3.2, 3.5 | done: `Probability/EfronSteinComparison.lean`, any product space, extended variances |
| Exercises 3.3, 3.6 | done: the variance bounds are in `OrderStatisticVariance.lean`, the explicit values (for every order statistic) in `Distributions/ExponentialOrderStatistics.lean` (Rényi's representation, also the new proof for `ExponentialMaximum.lean`) and `Distributions/UniformOrderStatistics.lean`, with the limit law of the jackknife estimate for every quantile. The exercise indexes the bound by `X_(n/2) - X_(n/2-1)`; the gap above `X_(n/2)` has the same law |
| Exercise 3.4 | done, corrected, with a counterexample: `Probability/JackknifeBias.lean`. Kept: real-valued estimates |
| Exercise 3.7 | done: `Concentration/RademacherAverageSelfBounding.lean`, any centered weights in `[-1, 1]`. Kept: a finite `T`, because Tau Ceti's `maxCoord` has it |
| Exercise 3.8 | done: `Combinatorics/DistinctValues.lean`, variables with different laws. Kept: a finite set of values in the exact variance; a countable set needs summability and has no caller |
| Exercise 3.10 | done: `SimpleGraph/{MinimalWeightWalk,LatticeGraphDistance}.lean`, any graph, weights in an ordered field |
| Exercise 3.11 | done: `Combinatorics/RandomGraphEigenvalue.lean` |
| Exercise 3.12 | done: the limit is in Tau Ceti (`ConnectivityThreshold.lean`), the explicit bound, with half of the constant of the book, in `Probability/Combinatorics/RandomGraphConnectivity.lean` |
| Exercise 3.13 | Open (assignment problem). The argument for the spanning tree replaces one edge by one edge. Here a changed entry needs an alternating path, and the bound `O(log² m / m)` needs paths of total cost `O(log m / m)` with high probability. A union bound over the sets of rows gives paths of cost of order `log² m / m` only, and so the variance bound `log⁴ m / m`. The better path bound needs a finer expansion argument, which is not in LML, Tau Ceti or Mathlib |
| Exercises 3.14, 3.15, Example 3.16 | done: `Combinatorics/HypercubeRouting.lean` (the worst congestion is exactly `2 ^ ⌈n / 2⌉`), `Probability/Combinatorics/RandomizedRouting.lean` (expected congestion `≤ 5 n`, variance at most the mean), `Concentration/LargestEventCount.lean` (any independent events). The cube is `ι → Bool` for a finite linear order `ι`. Kept: `Fin n` in the sharp bounds, because their value depends on the position of the middle coordinate; the bound of Valiant for all oblivious algorithms is only mentioned in the book |
| Section 3.6, Exercise 3.17 | done with the constant 2 in place of 8 and without the condition on `Q_{1-γ}`: `Probability/EfronSteinQuantiles.lean`; the general lemmas `QuantileLevels.lean` and `measureReal_mul_measureReal_mul_sq_sub_le_variance_max_min` also shortened `QuantileSpacing.lean` |
| Exercise 3.18 | done, corrected (tail of `√Z`): `EfronSteinQuantiles.lean`; counterexample to the printed bound: `Concentration/SelfBoundingTailCounterexample.lean` |
| Exercises 3.20, 3.23 | done: `Probability/SquareRootVariance.lean`; 3.20 needs `W ≥ 0` |
| Exercises 3.22, 3.24 | done before: `Distributions/LaplacePoincare.lean`, `Gaussian/SupremumVariance.lean` |
| Exercises 4.1, 4.2 | done: `InformationTheory/Coding/UniquelyDecodableLength.lean`, from Mathlib (Kraft–McMillan) and Tau Ceti (converse, prefix codes). Kept: finitely many symbols, because Tau Ceti's converse is for finite index sets |
| Exercise 4.4 | done: `KullbackLeibler/TrajectoryChainRule.lean`, for kernels that depend on the past and any starting time. The form with an integral needs countable or countably generated spaces, the other form does not |
| Exercise 4.10 | done: `KullbackLeibler/FinitePartitions.lean`, for finite measures on any measurable space |
| Exercises 4.12, 4.15 | done: `KullbackLeibler/ProductMarginals.lean` (finitely many factors), `KullbackLeibler/PoissonApproximation.lean` (dependent variables) |
| Exercise 4.13 | done: `KullbackLeibler/CumulantLegendreTransform.lean`, without exponential moments. Kept: `Y` integrable and `t` at least the mean; for smaller `t` the infimum is 0 and the supremum need not be |
| Exercise 4.18 | done, not strict: `MeasureTheory/Measure/LogConcaveMoments.lean`, for seminorms, all `q > 0`, and measures that need not be centered. Kept: `r ≥ 1`, because the constant is proportional to `r` |
| Exercises 4.3, 4.5–4.9, 4.11, 4.14, 4.16, 4.17, 4.19 | in Mathlib, Tau Ceti or LML; see the blueprint remark "The other exercises of Chapter 4". Not formalized: the alternative proofs of 4.16 and 4.19, and the question in 4.17 about weaker assumptions |
| Exercise 5.1 | done: `MeasureTheory/Integral/EntropyOfProduct.lean`, for a product of two variables, with the counterexample for signed variables |
| Exercises 5.5, 5.6 | done: `Concentration/MeanSquaredChanges.lean`. 5.5 is for finite factors with any logarithmic Sobolev constant; 5.6 is for signs with different laws. Kept: finite factors, because the tensorization lemma that is used has them |
| Exercises 5.9, 5.17 | done: `Moments/SignSum/MarcinkiewiczFirstMoment.lean`. 5.9 is false without centering (erratum); Hilbert space values for the square function, Banach space values and all `p` for the signs. Open: the constant `√(π/2)` in 5.17 |
| Exercises 5.12, 5.13 | done: `Concentration/PoincareContDiffOne.lean`, `Analysis/Calculus/SmoothTruncation.lean`, `Distributions/Gaussian/GeneralCovariance.lean` (any Gaussian law on a finite-dimensional space, degenerate or not centered). Kept: `C¹` in the logarithmic Sobolev inequality, because Tau Ceti's extension is for `C¹` |
| Exercise 5.15 | done: `Distributions/NoncentralChiSquaredSubGamma.lean`, for a real number of degrees of freedom |
| Exercise 5.16 | done: `Concentration/GradientExponentialMoment.lean`, for any law with a logarithmic Sobolev inequality and a majorant `V` of the squared gradient, and for general Gaussian laws |
| Exercise 5.23 | erratum (`WH` must be `WHW*`): `Algebra/Star/SelfAdjointSmul.lean`; the correct statement is in Tau Ceti |
| Exercises 5.33, 5.34 | done: `RandomMatrix/SpectralMeasureConcentration.lean`, `Moments/SubGaussian/BoundedLipschitzDistance.lean`, `Topology/MetricSpace/LipschitzNetRealLine.lean`, with the constant 28 and a proof without the semicircle law. Kept: the line, because the exponent of the net depends on the dimension |
| Exercises 5.2–5.4, 5.7, 5.8, 5.10, 5.11, 5.14, 5.18–5.22, 5.24–5.32, 5.36 | in Mathlib, Tau Ceti or LML; see the blueprint remark "The other exercises of Chapter 5", with errata for 5.24, 5.35 and 5.36. The bound of 5.37 is false for large `n` (proved); the mean and the tail about the quantile `U(2n)` are in `Gaussian/AbsoluteMaximumTail.lean`, without independence. The optimality in 5.10: `Moments/SumMomentConstants.lean`, for any lower semicontinuous function and any square integrable law. Open: 5.35 (one-point density of the Gaussian unitary ensemble and its moment generating function). The last claim of 5.25 is in Tau Ceti (`Matrix.discr`) |
| Example 6.30, Exercises 6.15, 6.16 | done: `Combinatorics/SimpleGraph/TriangleEdgeDeletion.lean`, `Probability/Combinatorics/{MonotoneGraphConcentration,CodegreeMaximum,TriangleUpperTail,TriangleLowerBound}.lean`. The general theorem is for increasing functions of `G(V, p)`. Erratum for 6.15. Kept: finite `V`, since the sums over the edges must be finite |
| Exercises 6.2–6.5, 6.10 | in Tau Ceti or LML; see the blueprint remark |
| Exercise 6.6 | done: `Concentration/OperatorNormIndependentColumns.lean`, for the norm of any linear function of independent vectors |
| Exercises 6.7, 6.8 | done: `Concentration/AssociatedVarianceProxy.lean`; erratum for 6.8 |
| Exercise 6.9 | done: `Concentration/{SelfControlledVarianceProxy,QuadraticFormSupremum,RademacherChaosScale}.lean`; erratum for the scale. Kept: finitely many matrices |
| Exercises 6.11–6.13 | done: `Distributions/GammaLogSobolev.lean`, `Distributions/Poisson/{MonotoneConcentration,FisherInformation,EntropicRareEvents}.lean`; erratum for 6.13. Kept: shapes `k / 2` in 6.11, because of the Gaussian representation |
| Exercise 6.14 | false for slowly growing `a_n` (proved for `p = 1/2` and `a_n ≤ log log n / 4`): `Combinatorics/MaximumDegree.lean`. The upper half is done, also for `p = p_n`. Tools: `Distributions/BinomialUpperTail.lean`. Kept: the lower bound with the corrected centring needs a second moment argument and a lower bound for binomial tails |
| Exercises 7.1–7.3 | done: `Concentration/Isoperimetry.lean`, for any bounding function; erratum for 7.2 |
| Exercise 7.5 | done: `Concentration/ExponentialMomentsProduct.lean`, for costs in place of distances. Kept: `c i x` integrable for every `x`, so that the partial means satisfy the same bound |
| Exercise 7.9 | done: `Probability/UniformSphereCap.lean`, for any Euclidean space; bounds of the correct order for all `0 < s ≤ 1` |
| Exercise 7.10 | done: `MeasureTheory/Measure/UnitSphereIsoperimetry.lean`, for any Haar measure, without the factor 2. The modulus of convexity is a hypothesis on one number `d`, so no definition is needed |
| Exercises 7.15–7.17 | done: `Concentration/ConvexDistance/{LargestConfiguration,Median}.lean`, `Probability/Moments/PoissonFarTail.lean` |
| Exercises 7.4, 7.6–7.8, 7.11–7.14 | in LML, Tau Ceti or Mathlib; see the blueprint remark |
| Exercise 8.1 | done: `Concentration/TransportSeparatedSets.lean`, for any cost with the triangle inequality and for weighted Hamming distances, with the blow-up lemma. Kept: standard Borel factors, because couplings are glued |
| Exercise 8.2 | done: `Combinatorics/BinPacking.lean`, from a lower tail for two functions (`Concentration/OneSidedLipschitz.lean`). Kept: `f` and `g` integrable, because their means occur and differ |
| Exercise 8.3 | done: `Analysis/SpecialFunctions/SqrtAddSq.lean`, without signs of `x` and `y` |
| Exercise 8.6 | done: `Probability/Moments/CovarianceMixing.lean`; only half-lines in the mixing condition, and no second moments for the extended form |
| Exercises 8.4, 8.5, Fréchet's inequality in 8.6 | Tau Ceti; see the blueprint remark |
| Exercise 9.1 | done: `Probability/ConditionalRounding.lean`, for any finite measure, without measurability of `A` or `g` |
| Exercises 9.4, 9.5 | done: `Probability/QuantileSpacing.lean`, for products of finite spaces with a logarithmic Sobolev inequality. Kept: finite factors, as for Theorem 9.8 |
| Exercise 9.7 | done: `Combinatorics/ThresholdWidth.lean`, for any family; the Neyman–Pearson lemma for two measures is `MeasureTheory/Measure/NeymanPearson.lean`. The cube proof uses sums of weights and not that lemma, because at `q = 1` there is no finite ratio |
| Exercise 9.8 | done: `Combinatorics/FriedgutKalai.lean`, for any family and `p`, factor 1/4 |
| Exercise 9.9 | done: `Combinatorics/FriedgutJunta.lean`; the condition on `p_{1/2}` is not needed |
| Exercise 9.10 | done: `Combinatorics/ThresholdWidth.lean`, from an arcsine bound for any family and all `p ≤ q` |
| Exercise 9.12 | done with half the constant: `Moments/CoordinateCovariance.lean` (any product space, any `f`) and `Combinatorics/DistanceToFamily.lean`. Kept: measurability of the distance as a hypothesis, because an infimum over an uncountable set need not be measurable |
| Exercises 9.6, 9.11 | done for van Handel; see the blueprint remark |
| Exercise 9.2 | kept: a second proof of Theorem 9.5, which is done |
| Exercise 9.3 | done with the constant 3/10 in place of 9/10 (at least 1/4 is necessary): `Analysis/Fourier/CubeL1L2Inequality.lean`. The sharper time integral (`LpNormInterpolation.lean`) also gives 6/5 in place of 2 for the Gaussian law, `6 / (5 α)` for products and `12 / (5 c)` for reversible chains |
| Exercise 11.1 | done: `Concentration/SupremumVarianceCounterexample.lean` |
| Exercise 11.2 | done for the maximum of independent exponential variables, any rate and any finite index type: `Distributions/ExponentialMaximum.lean`. The hint contradicts the setting of the exercise (erratum) |
| Exercises 11.3, 11.6 | done: separable families in `Concentration/SupremumVariance.lean`; 11.6 is the same remark |
| Exercise 11.4 | done in a stronger form (one summand, any constant): `Moments/SymmetrizationCounterexamples.lean`. Open: the order `n log n / log log n` |
| Exercise 11.5 | done: `Moments/Desymmetrization.lean` and `Moments/Symmetrization.lean`, for convex nondecreasing functions |
| Exercise 11.7 | done: `Distributions/Gaussian/QuantileLogBounds.lean`, for `t > 1` and `t ≥ 2` |
| Exercise 11.8 | done: `Concentration/Nemirovski.lean`, with the constant of the book, without moment assumptions |
| Exercise 11.9 | done: `Moments/SymmetrizationCounterexamples.lean` |
| Exercise 11.10 | in Tau Ceti: `iIndepFun.measure_lt_norm_sum_smul_le` |
| Exercise 11.11 | done: `Moments/SymmetricContraction.lean`, for all independent symmetric coefficients |
| Exercises 11.12–11.15 | done: `Moments/SymmetricSumComparison.lean`, in any normed space. 11.15 is false for `n = 1` and proved for `n ≥ 2` (2027-01-01) with the constant `√(2 log n)`, from `Distributions/Gaussian/AbsoluteMaximumMean.lean`; for the norm in `L^p`, `p ≤ 2`, with `√(2 log n + 1)`. Q1: the monotone function is `TauCeti.Probability.strictAnti_gaussianHazard_sq_add_two_mul_log`. Q2: dependent variables for `n ≥ 4`; for `n = 2, 3` pairwise independence (the union bound is attained by dependent variables and is too large). Kept: variance `1`, since other common variances follow by scaling and there is no caller. Kept: the one-sided comparison for sublinear functionals in `RademacherGaussian.lean` has `√(2 log (2 n))` for all `n`, including `n = 1` |
| Exercises 11.16, 11.19 | done: second moments suffice, `Moments/IndependentSum/WeightedSupremumMoments.lean`; last bound of 11.19 in `Concentration/SupremumVariance.lean` |
| Exercise 11.17 | done: `Concentration/SupremumVariance.lean`, added to Theorem 11.10 |
| Exercise 11.18 | done for centered variables with the constant `20 q`: `Moments/IndependentSum/AbsoluteSupremumMoments.lean` |
| Exercise 11.20 | done: `Concentration/NormIndependentCoordinates.lean`; the variance of the norm is at most the mean of the largest squared coordinate, for blocks in normed spaces. Kept: bounded real coordinates in the tail bound, because the concentration theorem for convex functions needs them |
| Exercise 12.1 | done with better constants, also for functions: `Concentration/VapnikChervonenkis.lean`; a step of the hint is false (erratum) |
| Exercise 12.2 | was in LML: `Moments/SelfNormalizedSum.lean` |
| Exercises 12.3, 12.4 | done with `√2` in place of `2`: `Concentration/RelativeDeviation.lean`. Kept: values in `[0, 1]`, since rescaling changes the bound |
| Exercise 12.5 | done without the summand `2 𝔼 Z`, also for general functions and for convex functions of sums in Banach spaces: `Concentration/SubgammaIncrements.lean`. Kept: the increment bound holds everywhere, which gives the integrability; Lipschitz constant 1 (rescale the norm) |
| Exercises 12.6, 12.7 | done for general functions: `Concentration/SelfBoundingLogLaplace.lean`. Kept: `exp (t g i)` integrable |
| Exercises 12.8, 12.9 | done for different laws: `Concentration/RefinedBousquet.lean`. Kept: countable families; `0 ≤ v` in Bousquet's inequality, needed if there are no summands |
| Exercise 12.10 | weaker than Theorem 12.5; the elementary inequality is `exp_sub_sub_one_le_mul_exp_sub` |
| Exercises 12.11, 12.12 | done as cases of a theorem on suprema of additive functions on a cone: `Concentration/{SublinearSelfBounding,PositiveOperatorSums}.lean`, `Analysis/InnerProductSpace/PositiveOperatorSuprema.lean`. Kept: finite dimension for sums of eigenvalues |
| Exercise 12.13 | done, two bounds corrected: `Concentration/MaximumExponentialComparison.lean`, `MeasureTheory/Integral/CdfOrderComparison.lean`. The general comparison needs no monotone quantile function. Open: whether the third bound of the book holds if the sub-gamma condition is a bound of the moment generating function |
| Exercise 12.14 | done with sharper bounds and for all rarely positive variables: `Concentration/RareSubgammaSum.lean`. Kept: `n ≥ 3` for the tail bound, where the factor 2 uses `log n ≥ 1.04` |
| Exercise 12.15 | was in LML: `Concentration/Bousquet.lean` |
| Exercise 12.16 | covered by Exercise 15.10: `Concentration/UnboundedSupremumTail.lean` |
| Exercises 13.1, 13.9, 13.10 | done, 13.1 corrected (erratum, counterexample `Moments/EntropyNumberSumCounterexample.lean`): `Moments/{MixedTailChaining,MixedTailEntropy}.lean`. One chaining theorem for sub-gamma increments whose Gaussian part, exponential part and drift have different sizes; then nets for two distances, entropy numbers and entropy integrals. 13.10 is `Gaussian/StandardVector/ChaosSupremum.lean` for any set of matrices, from the upper tail of Hanson and Wright in `QuadraticFormSubgamma.lean` (Example 2.12, for any square matrix). Kept: countable index sets in the general theorems, because the process need not be separable; the constants 170 and 168, which come from nets with `2 ^ 2 ^ n` points; `3/2` in place of `√2`, so that the constants are integers. The sub-Gaussian theorems in `GenericChaining.lean` have better constants, so they stay |
| Exercise 13.7 | proved in Tau Ceti: `Probability/RandomMatrices/Ginibre/OperatorNorm.lean`; cited in the blueprint |
| Exercise 13.2 | done, corrected for one index (erratum): `Moments/SubGammaMaximum.lean`, with explicit constants. Only the independence of the summands for each index is needed, and for random signs the variables need not be centered. Kept: finitely many indices, because the bound is logarithmic in their number |
| Exercises 13.3, 13.4, 13.8, 13.11, 13.22 | proved elsewhere (Tau Ceti and the chapter on van Handel), cited in one remark. 13.11 is false as printed (erratum); the corrected bound is in `Combinatorics/VCDimCovering.lean`. In 13.4 the two-sided bound of the entropy is not stated; the infinite entropy integral and the finite supremum are |
| Exercise 13.13 | done with the exponent `2 V`: `Combinatorics/SubgraphEnvelopeCovering.lean`, for `L^p` with `1 ≤ p < ∞`, any measure and an envelope of any norm. It replaces the earlier bound for classes bounded by 1. |
| Exercises 13.15, 13.16, 13.17 | done, corrected (erratum: a condition `√n σ ≥ K b √ψ` is missing; counterexample `Moments/DisjointClassDeviation.lean`): `Moments/LocalizedEntropyIntegral.lean`, one theorem for independent points with different laws, a class with an envelope and any decreasing entropy function, and its form for regularly varying entropy. The doubling bound `MeasureTheory/Integral/AntitonePrimitiveTangent.lean` replaces Karamata's theorem. Theorem 13.7 is now a case of it, with constants half as large (also in Theorem 13.21). Kept: a countable class, for the measurability of the supremum |
| Exercise 13.14 | done: `Analysis/LocallyConvex/SuperlevelIndicators.lean`, for every bounded function; the Vapnik–Chervonenkis property plays no role |
| Exercise 13.18 | done with `2√2` in place of 4: `Moments/NestedSetDeviation.lean`, for any countable chain of measurable sets and points with different laws. It rests on Lévy's inequality for a chain of index sets, `Moments/IndependentSum/ChainMaximal.lean`, for vectors in any normed space, which also replaces the cyclic shift in `HoffmannJorgensen.lean`. Kept: countable family, for the measurability of the supremum |
| Exercise 13.6 | done, corrected (false for two variables, true from three on): `Gaussian/SharpExpectedMaximum.lean`, with the best constant `1/√(π log 2)` for all `n`, and Sudakov's inequality with the best constant. The law of the maximum of a sample is `Probability/MaximumDistributionFunction.lean`, for any law. These replace the constants `1/4` and `1/8` of the van Handel chapter. Kept: `1/16` in the super-Sudakov inequality (`1/6` would be possible), since the constants of four later files depend on it |
| Exercises 13.5, 13.19, 13.20 | done with better constants, for any square integrable variables: `Moments/EllipsoidSupremum.lean`. Lower bound in the hint of 13.19: done in corrected form for any Hilbert space (`Concentration/NormIndependentCoordinates.lean`, `thm:boucheron:ball-lower-bound`), false for `κ ≤ 1` (`Concentration/NormSumLowerBoundCounterexample.lean`), not treated for `1 < κ < 1 + √2`. Q1: no earlier version; the unit ball case of the supremum is `TauCeti.norm_eq_iSup_real_inner`. Q2: the upper bound needs only pairwise independence; independence is used in the lower bound (Efron–Stein); a Hilbert space is needed for `𝔼 ‖S‖² = V` |
| Exercise 13.12 | done: `Combinatorics/SetFamily/CubeEdges.lean`; the bound `V / 2` and the self-bounding property are false (erratum, `Concentration/InclusionGraphDensity.lean`) |
| Exercise 13.16 | the second-moment bound is in `Concentration/EmpiricalSecondMoment.lean`; the bound of the supremum is in the row "Exercises 13.15, 13.16, 13.17" |
| Exercise 13.21 | done with the constant 1, for every seminorm: `Analysis/LocallyConvex/AbsConvexHullSupremum.lean` |
| Exercise 13.26 | done for all centered Gaussian pairs with equal variances, and with better constants: `Gaussian/Moments/DifferenceOfSquares.lean`. Kept: equal variances, needed for the independence of sum and difference |
| Exercise 13.27 | done for all countable families with an integrable envelope: `Analysis/StarShaping.lean`, `MeasureTheory/Integral/StarShaping.lean`; continuity at 0 is false (erratum). Kept: countable, for the measurability |
| Exercise 13.28 | was in Tau Ceti for units; for Banach algebras: `Analysis/Matrix/GoldenThompson.lean` |
| Exercise 13.29 | done: `Analysis/Matrix/GoldenThompson.lean` |
| Exercise 13.34 | done for continuous sublinear functionals on separable Banach spaces and any number of terms with a finite mean: `Moments/SublinearRandomSum.lean`. Kept: i.i.d.; the monotonicity of the mean divided by the number of terms needs only exchangeability, but no caller |
| Exercises 13.35, 13.36 | done, 13.35 without its third summand: `Poisson/{CompoundMecke,CompoundSupremumVariance}.lean`. The first bound also for countable index sets (`memLp_and_variance_iSup_sum_range_le`); kept: finite index sets in 13.36, which has no caller |
| Exercise 13.37 | done, corrected: `Poisson/KacProcessVCClass.lean`, for every countable class and sample mean, with `d + 1` in place of `V`. The last summand of the book is false for every constant (`exists_lt_variance_iSup_sum_range_indicator_sub`). General tools: variance bounds under almost everywhere limits with converging bounds (`EVarianceLowerSemicontinuity.lean`), `P(X = a) (E X - a)² ≤ Var X` (`PaleyZygmund.lean`), means of suprema of random sums for uniformly bounded functions |
| Exercises 13.38, 13.39 | done: `Probability/CramerVonMisesMean.lean`, for every law with a continuous distribution function and for weighted statistics, from `Probability/QuadraticEmpiricalProcess.lean` (any jointly measurable family of functions; the statistic as a countable supremum). The Efron–Stein bound is the same number as the second moment (blueprint) |
| Exercise 13.40 | bound of the mean done with an additive constant, for nested sets and any law: `Concentration/BousquetPeeling.lean`, `Concentration/NormalizedNestedDeviation.lean`, `HigherCriticism.lean`; the stated bound is false for `n = 5` (proved); open: the variance bound of order `1 / log log n` |
| Exercise 14.1 | is Theorem 14.7, done: `PhiEntropy/Sobolev.lean` |
| Exercise 14.2 | done: `tfae_convexOn_bregmanDiv` and `concaveOn_inv_iff_two_mul_sq_le` in `Analysis/Convex/JointlyConvexBregmanTFAE.lean`, on any open interval and without assuming that `Φ` is convex. The necessity part of Proposition 14.3 now uses this file. Kept: the line, because conditions iv and v need a second derivative with values in `ℝ` |
| Exercise 14.3 | done: `MeasureTheory/Function/LpNormConvexity.lean`, for any finite measure, all `r ∈ (0, 2)`, and for `Lᵖ` norms with any power `q ≥ 0` |
| Exercise 14.5 | done: `Distributions/Gaussian/BecknerInequality.lean`, for locally Lipschitz functions of any sign; `GeneralCovariance.lean` for every Gaussian law. New shared lemma `Analysis/Calculus/LipschitzCutoffApproximation.lean`, also used for Bobkov's inequality. Kept: real-valued functions in that lemma, no other caller |
| Exercise 14.6 | done: `Distributions/Poisson/PhiSobolev.lean`, for compound Poisson laws and every `Φ` with a jointly convex Bregman divergence and `Φ' → ∞`. The modified logarithmic Sobolev inequality is now a corollary, and `PhiEntropy/Semicontinuity.lean` replaces `EntropySemicontinuity.lean`. Kept: `Φ' → ∞`, because for a linear `Φ` the inequality says nothing about integrability |
| Exercise 14.7 | done with `κ = e/√2`: `Moments/IndependentSum/UnbalancedBernoulli.lean`, for variables with different laws and any functions of them. New general results: the Kearns–Saul inequality (`Analysis/SpecialFunctions/KearnsSaul.lean`), the quadratic upper bound of `log cosh` (`LogCoshSqrt.lean`), interpolation between `L²` and a large exponent (`LpNormInterpolation.lean`). Kept: two-valued variables, because the constants are those of the two-point space |
| Exercise 15.2 | is Theorem 15.6, done: `Probability/Moments/EfronSteinMoments.lean` |
| Exercise 13.41 | done: `Analysis/AntitoneDivSelf.lean`, `MeasureTheory/Integral/AntitoneDivSelf.lean`; continuity on `(0, ∞)` is proved, not assumed |
| Exercise 13.42 | done with one more condition; without it the statement is false (erratum) |
| 3.19 and (3.6), 3.22, Exercises 3.19, 3.22 | **done**: `Analysis/SpecialFunctions/DoublingInequality.lean`, `Moments/HerbstIteration.lean` (sharp constant, integrability proved), `Moments/Variance.lean` (`variance_integral_prod_right_le`, `integral_mul_variance_sqrt_le`), `HazardRatePoincare.lean`; new: `Moments/PoincareExponential.lean`, exponential moments of Lipschitz functions under any Poincaré inequality. `LogConcave/Herbst.lean` keeps its own proof: it covers functions that are Lipschitz only on a convex set |
| 4.1, 4.9, 4.10, 4.22 | Tau Ceti: `Integral/Entropy/{Han,Pi}.lean` |
| 4.2–4.4, 4.11, 4.12 (edge isoperimetry, biased cube) | Tau Ceti: `Fourier/BooleanCube/EdgeIsoperimetric.lean` for the uniform cube; the biased forms 4.11 and 4.12 are done in LML: `Probability/Combinatorics/EntropyIsoperimetry.lean`, from an inequality for the sections of a set in any product of probability spaces |
| 4.4–4.8, 6.14 (VC entropy, combinatorial entropies) | **done**, see below |
| 4.13–4.15, 4.17, 4.18 | LML: `Integral/EntropyDualityConverse.lean` (4.13, second part); Tau Ceti: `Integral/Entropy/Duality.lean`, `EntropyMethod/Transportation.lean` (4.18 for `φ(λ) = v λ²/2`). 4.14 for one function and 4.18 for any `φ`: **done** in LML, `KullbackLeibler/ExponentialMoment.lean` |
| 4.16 (the mean minimizes the expected Bregman divergence) | **done**, see below |
| 4.19, 4.20 | Tau Ceti: `KullbackLeibler/{Pinsker,DataProcessing}.lean` |
| 4.21 (Birgé) | **done**, see below |
| 4.23–4.25 | Tau Ceti: `Lebesgue/BrunnMinkowski/`, `Integral/PrekopaLeindler/` |
| 5.1–5.8 | Tau Ceti: `Poincare/Gaussian/LogSobolev/`, `Gaussian/{BorellTIS,SupLipschitz}.lean`; LML: `MarkovChain/Hypercontractivity.lean` |
| 5.9, 5.10, 13.15 for Gaussian entries | done: `Gaussian/StandardVector/SquaredLipschitz.lean` (any family of Lipschitz functions of a Gaussian vector), `RandomMatrix/GaussianSetEmbedding.lean` (Gaussian width in place of the entropy integral, by Gordon's theorem in Tau Ceti). Kept: `EuclideanSpace` for the matrix statements, because Tau Ceti's Gordon theorem has it |
| 13.15 for random signs | **done** (2026-12-30): `RandomProjection/{ImageLengthIncrements,MatrixDeviation}.lean`, for independent isotropic sub-Gaussian rows in any inner product space, from the matrix deviation inequality (Vershynin, Section 9.1). One application of chaining replaces 13.12, 13.16 and 13.17 |
| 13.12, 13.16 and 13.17 as stated | not formalized: steps of the proof of the book that the new proof does not need. Exercise 13.26 is done (see its row); it is the sub-gamma bound for the increments of the square, weaker than the sub-Gaussian bound for the increments of the length |
| 5.14, 5.15 (model selection and Lasso in the isonormal model) | **done** (2026-12-30): `Gaussian/ModelSelection.lean` (any loss `D` with `Var (W t - W u) ≤ (D t + D u)²`, then inner product spaces; constant `36 K³ / (K - 1)²`; no convexity, compactness or measurability of the estimator), `Gaussian/LassoRisk.lean` (constant 3100). Kept: a finite dictionary, because the condition on `r` depends on its size |
| 5.16–5.19 | Tau Ceti: `Fourier/BooleanCube/Hypercontractivity.lean`: `cubeNorm_noise_le` for all exponents (5.17, and 5.18 with the semigroup property), `cubeNorm_le_of_degree_le` (5.16) |
| 5.20 (Szarek) | Tau Ceti: `rademacherSecondMoment_le_sqrt_two_mul_rademacherMoment_one` (`RademacherSum/Sharp.lean`), in every real seminormed space |
| 5.21 (Gaussian polynomials) | **done**: `OrnsteinUhlenbeck/PolynomialMoments.lean`, for polynomials in the variables of any Gaussian process, from Nelson's theorem and the Hermite expansion. Not done, no caller: the comparison of the norms in `L²` and `L^p` for `p < 2`, and coefficients in a normed space (orthogonality is used) |
| 5.22–5.25 (largest eigenvalue of the GUE) | **done**: 5.22 (for all `t > 0`) and 5.25 in `RandomMatrix/LargestEigenvalueTail.lean`; 5.23 and 5.24 are in Tau Ceti (`GaussianEnsemble/`). Not done, no caller: the bound for the operator norm (same proof with `|x| ≥ 2 (1 + t)`), and 5.25 for vector-valued `f` |
| 6.1, 6.2, 6.6, 6.7, 6.12, 6.15, 6.16 (first half), 6.19, 6.25 | Tau Ceti: `Concentration/EntropyMethod/`, `McDiarmid/` |
| 6.5 | LML: `QuadraticMeanDifferences.lean` (both tails, almost sure bounds) |
| 6.9 | **done**, see below |
| 6.16 (second half), 6.27–6.29 | **done**, see below |
| 6.20, 6.21, 6.22, 6.24, 6.26 | **done**, see below |
| 6.17 | done: `Distributions/Poisson/ModifiedLogSobolev.lean`, from the `Φ`-Sobolev inequality for compound Poisson laws (`CompoundPhiEntropy.lean`) |
| 6.18 | done: `ForMathlib/Probability/ModifiedLogSobolev.lean` |
| 6.10 | LML `OneSidedLipschitz.lean` |
| 6.31 (Janson), Remark 6.6 | done: `ForMathlib/Probability/Concentration/Janson.lean`, abstract form and products of monotone functions of independent variables |
| Example 6.32 | done, corrected: `ForMathlib/Probability/Combinatorics/CliqueCount.lean`, for cliques of all sizes. Kept: only cliques, because general subgraph counts have no user yet |
| 7.1, 7.2, 7.4 | LML: `Concentration/Isoperimetry.lean` |
| 7.5 | Tau Ceti: `BrunnMinkowski/Isoperimetric.lean` |
| 7.7, 7.8 and 7.6 for the size of a ball | done, 7.8 corrected (false for increasing sets): `Combinatorics/SetFamily/WeightedVertexIsoperimetry.lean` for any nonnegative weights over an ordered field, `Probability/Combinatorics/HypercubeVertexIsoperimetry.lean` for unequal success probabilities |
| 7.6 for every cardinality (simplicial order, Exercises 7.11–7.13) | done: `Combinatorics/SetFamily/VertexIsoperimetry.lean`, with `HammingNeighbourhood.lean` and `SimplicialOrder.lean`; any linearly ordered index type, any finite set, any distance. Kept: the counting measure, because the minimal families depend on it |
| 7.9–7.12 | LML: `Concentration/ConvexDistance/`; Tau Ceti: `Concentration/Talagrand.lean` |
| 7.9 for arbitrary probability spaces | done: `Concentration/ConvexDistance/Product.lean`; different factors, null measurable set, no measurability of the distance |
| 7.13 | done: `Probability/Combinatorics/BinPacking.lean`, from the general tail bound `ConvexDistance.measureReal_mul_measureReal_le_add`. Kept: sizes in `[0, 1]`, because the capacity is `1` |
| 8.1, 8.2, 8.10–8.13 | Tau Ceti: `EntropyMethod/Marton.lean`, `OttoVillani.lean`; LML: `TransportTensorization.lean` |
| 8.3–8.6 | done: `AsymmetricTransport.lean`, `TwoSidedTransportCost.lean`, `WeakTransport*.lean`. One coupling serves both directions in 8.3–8.5, for increasing functions of the probabilities of moving in 8.3, and given all coordinates in 8.5. The two one-sided forms are special cases. Kept: standard Borel factors in 8.5, because the couplings are selected measurably; the infimum in place of the minimum in 8.5 |
| 9.3–9.5, 9.7, 9.9, 9.15–9.18 | LML: `L1L2Inequality.lean`, `FriedgutKalai.lean`, `FriedgutJunta.lean`, `MargulisRusso.lean`, `MartingaleLogSobolev.lean` |
| 9.8 (spacing of quantiles) | done, proof of the book repaired, `√(12 v/k)` in place of `4 √(v/k)`: `Probability/QuantileSpacing.lean`, for products of finite spaces with a logarithmic Sobolev inequality. Kept: finite factors, because the improved Poincaré inequality (`MartingaleLogSobolev.lean`) is stated for them |
| 9.10–9.12 and the bound for `∑ I_i²` | done: `Combinatorics/CompressionInfluence.lean` (each influence, not only the sum; uniform measure, because compressions do not keep other product measures), `Probability/Combinatorics/MonotoneInfluence.lean` (every `p`). Misprint: `(2/π)²` must be `2/π` |
| 10.1, 10.3 (Gaussian isoperimetric function) | Tau Ceti: `Gaussian/IsoperimetricProfile.lean` |
| 10.2, 10.4–10.6, 10.8, 10.9 (Bobkov and Tillich–Zémor on the cube) | **done**, see below |
| 10.3, 10.7, 10.10, 10.11 (boundary and influence, Margulis), Remark 10.3, Example 10.12 | **done**, see below |
| 10.13–10.15, 10.17 (Gaussian isoperimetric theorem) | **done**, see below; Tau Ceti has only dimension one |
| 10.16 (differentiability for unions of balls) | not needed, see the generality notes |
| Exercise 10.7 | done, corrected (the density must be positive), for any metric space: `Probability/IsoperimetricEnlargement.lean`; it is now a step of the proof of 10.15 |
| Exercise 10.1 | done, corrected (the infimum must be an upper bound), for any two parameters: `Probability/Combinatorics/BoundaryThreshold.lean`, with a counterexample to the printed form. Kept: the boundary inside the family, as in Corollary 10.10 |
| Exercise 10.4 | done, see 10.3 |
| Exercise 10.5 | done with 10.15: `measureReal_stdGaussian_thickening_setOf_inner_le`, for closed half-spaces in any finite-dimensional inner product space |
| Exercise 10.6 | not needed, see 10.16 |
| Exercise 10.8 | done: `CubeIsoperimetry.lean` for unequal probabilities, the first inequality without monotonicity, and `setBernoulli_real_mul_one_sub_le` in `Combinatorics/PivotalIsoperimetry.lean` for any family. The step from one bit to many bits now takes any convex functions of the differences. The question about tightness is not treated |
| Exercise 10.9 | done with `1 - p` in place of `p`: `Combinatorics/DecodingError.lean`, for any code and both rules for ties. The hypothesis of Theorem 10.11 can fail for the inner boundary (example in Lean); the printed inequality is neither proved nor refuted (no small random linear code of length at most 16 violated it) |
| Exercise 10.2 | done: `Probability/CheegerConstant.lean`, for every probability measure on the line, also with a singular part. The examples are `cheegerConstant_stdGaussian` (`√(2 / π)` in every dimension) and `cheegerConstant_laplaceMeasure` (`1 / b`) |
| Exercise 10.3 | done: `Probability/CheegerConstantProduct.lean`, for different factors and any orthonormal basis. Kept: the factors are absolutely continuous, as in the book, because the step from smooth to Lipschitz functions needs it |
| Exercise 10.10 | done: `Probability/BobkovLogSobolev.lean`, first on any probability space, then for measures on a finite-dimensional normed space and for the cube (constant `1 / 8`). The second question is answered in a remark. Kept: `h` is bounded; the callers reduce to this case |
| Exercise 10.11 | not needed: no smoothing is used, see the remark on Theorem 10.15 |
| Exercise 10.12 | proof written in a blueprint remark, not formalized: its assumption (10.4) has no proof in the book, and its conclusion is a special case of Theorem 10.15 |
| 11.1, 11.10, 11.11 (variance of suprema) | done: `ForMathlib/Probability/Concentration/SupremumVariance.lean`, for countable families without attained suprema |
| 11.4, 11.8, 11.9 | done, 11.8 corrected: `Moments/{Symmetrization,Desymmetrization,RademacherContraction}.lean`; counterexample in `SupremumVarianceCounterexample.lean` |
| 11.2, 11.3 | done: `Concentration/Nemirovski.lean` (sign-invariant laws, also centered vectors), `Concentration/NemirovskiOptimality.lean`, `Gaussian/SupNormMean.lean`, `MaximumDistributionFunction.lean`. Kept: the lower bound in 11.3 needs an atomless law with a concave distribution function. The three asymptotic regimes of `V / Σ²` are done with exact limits, and Case 2 of the book is refuted: `Gaussian/MaximumSumSquares.lean`, from `IidMaximumLargeDeviations.lean` (2026-12-30) |
| 13.9, 13.10, Exercise 13.25 (Nemirovski for other norms) | done: `RandomMatrix/IndependentSumSecondMoment.lean`, `Moments/IndependentSum/FiniteDimensionalNorm.lean`, with `d` in place of `578 d` by John's theorem (`Analysis/Normed/Module/JohnFunctionals.lean`). `Independence/SignAveraging.lean` has the step shared with 11.2. Kept: Hermitian matrices over `ℂ`, because Tau Ceti's trace exponential bounds are for them. |
| Exercises 13.23, 13.24 | done: `Moments/IndependentSum/TwoUniformlySmooth.lean`, from `ForMathlib/Analysis/Convex/TwoUniformlySmooth.lean` (`Lᵖ(F)` is two-uniformly smooth). 13.23 needs only pairwise independence, with coordinates in a Hilbert space; 13.24 has coordinates in any separable two-uniformly smooth space. The quadratic upper bound and `Lᵖ(F)` hold for general normed spaces and measures. Kept: full independence in 13.24, because the vectors are added one at a time; one common space for all coordinates, because Tau Ceti's norm comparison and the `Lᵖ` proof are for one space; `p < ∞` for smoothness (false for `L^∞`) |
| Exercise 13.30 | done: `Moments/RademacherNormVariance.lean`, for any real seminormed space and for unital C⋆-algebras. Kept: fair signs, because the factor 2 comes from the symmetry `f (-ε) = f (ε)` |
| Exercise 13.31 | done, corrected: `Concentration/BoundedWeakVariance.lean` (separable normed spaces, C⋆-algebras), `RandomMatrix/MatrixHoeffding.lean`; counterexample to `Var ≤ σ²` in `RandomMatrix/MatrixHoeffdingCounterexample.lean`. Kept: complex Hermitian matrices for the mean, as in 13.8; no symmetry of the `A i` is needed. The best constant of the variance bound, between 1 and 2, is not known to us |
| Exercise 13.32 | done: variance and both tails in `Concentration/PositiveOperatorSums.lean` (any inner product space), mean in `RandomMatrix/PositiveSumMean.lean` with the constants `√(2 log d)` and `log d` for the book's `2 √(2 log d)` and `8 log d`. Kept: complex matrices for the mean, because Tau Ceti's matrix Chernoff bound has them. Not formalized: the example with `log d / log log d` in the hint |
| Exercise 13.33 | done, also for different laws with the variance factor `‖Σ E X_i⋆ X_i‖ + 2 b E Z` of the exercise, for the variance and both tails, in every separable unital C⋆-algebra: `Concentration/CStarNormSum.lean`, from a Cauchy–Schwarz inequality for integrals (`MeasureTheory/Integral/CStarCauchySchwarz.lean`) and the Klein–Rio inequalities for norms. Bennett's form of the upper tail has `n max ‖E X_i⋆ X_i‖` in place of this factor, as in Bousquet's inequality |
| 11.5–11.7 | done: `RademacherContraction.lean`; 11.5 is the case `u = α v` |
| 11.12–11.15 | done: `Moments/IndependentSum/HoffmannJorgensen.lean` (three separate levels, any seminormed group); 11.12 is Lévy's inequality in Tau Ceti. Kept: finitely many vectors indexed by `ℕ`, as in Tau Ceti; for a finite index set `T` use the sup norm on `T → ℝ` |
| 11.16, 11.17 | done with better constants: `Independence/LargeValues.lean`, `Concentration/WeakWimpyVariance.lean`. Kept: one sample space for all `i`, because the symmetrization files have it; pointwise envelopes in 15.14, because the first bound uses them at every sample point |
| 12.1 | done: first bound `Concentration/SupremumOneSidedLipschitz.lean` (any countable family of one-sided Lipschitz functions), second bound `SupremumBoundedDifferences.lean` |
| 12.2, 12.5–12.8 | finite families in Tau Ceti: `EntropyMethod/{BoundedProcess,Bousquet}.lean`; countable families and any upper bound `b`: `Concentration/Bousquet.lean`, by `Moments/CountableSupremum.lean` |
| 12.3, 12.4 (Panchenko) | done, 12.4 corrected, 12.3 with `√2` for both tails: `Concentration/SelfNormalizedSupremum.lean`, `Kernel/Composition/SelfNormalizedMean.lean`; counterexamples in `SelfNormalizedCounterexamples.lean`. Kept: pointwise envelopes in `L²`, because the suprema must be integrable; the spaces `Z` do not depend on `i`, because Tau Ceti's `swapCoords` has one space |
| 12.12 (upper tail), 12.13 | done: `Moments/SubGammaQuantile.lean`, `Concentration/PearsonStatistic.lean` with half the constant of the book, from Bousquet's inequality for norms in any separable normed space (`Concentration/NormSumBousquet.lean`). Kept: `X` measurable and one sample space, as in Bousquet's inequality; the bound `n p_j ≥ b⁻²` in place of the minimum of the `p_j` |
| 12.9, 12.10 (Klein–Rio), lower tail of 12.12 | done, with the proof of Klein and Rio (2005) in a shorter form: `MeasureTheory/Integral/{EntropyExpMaximum,EntropyExpMaximumPi}.lean`, `LogIntegral/LogIntegralExpMaximum.lean`, `Analysis/Calculus/EntropyMethodInequalities.lean`, `Concentration/{BoundedProcessExponentialMoments,BoundedProcessTails}.lean`; for norms in `NormSumBousquet.lean`. Different laws in both tails, countable index set, almost sure bounds, any bound `b`. The term `t/8` of 12.12 is false (counterexample in `BoundedProcessTails.lean`); with `b t` it holds. Kept: the exponential moments are stated for `b = 1`, because the tails are the only use and they are stated for all `b`; real functions, because the entropy method needs the order. The step to the variance is general: `Moments/SubGammaVariance.lean` |
| 12.11 (Samson) | done: `Concentration/SupremumLowerTail.lean`, for a countable index set, different laws and functions with values in intervals of any length `b` that depend on the function (as in Samson's Corollary 3.6), with the variance bound and `S² ≤ Σ² + σ²`. The step for functions with one-sided increments is `Concentration/OneSidedIncrements.lean`, with a proof from Bennett's inequality by induction over the variables, without couplings. Kept: the common bound `b` of the increments, because Samson's Theorem 3.4, which has `E Σ φ(λ (X - X')₊)` and no bound, needs a sharper inequality for one variable. Searched with Octo and grep: no inequality of this kind, and only the two-sided form of the variance identity, existed |
| review of 12.9–12.10 (1 January 2027) | Searched with Octo and grep: no lower tail of a supremum, no comparison of entropies and no variance bound from a one-sided sub-gamma bound existed in LML, Tau Ceti or Mathlib. `HasSubgaussianMGF.variance_le` stays: its proof has two lines. `WeightedSupremum.lean` and `UnboundedSupremumTail.lean` keep one law for all variables: their callers are iid samples, and Bousquet's constants are better there |
| review of 12.11 and 15.10 (1 January 2027) | The identity for the two one-sided mean deviations is now `MeasureTheory.integral_max_sub_integral_eq` in `Moment/MeanAbsoluteDeviation.lean`. Kept: `lintegral_empiricalMeasure_sub_le` bounds the one-sided deviation by the two-sided one and loses a factor 2. The constants of the transport law of large numbers could be halved with this identity, but only the limit is used, so the better constant would have no caller. Kept: an upper bound by the first moment of the maximum only for `q = 1`; for real `1 < q < 2` the book makes no claim |
| duplicates checked (1 January 2027) | Removed: the private bound `exp (-t) ≤ 1 - t + t² / 2` in `Renormalization/Perturbation.lean`, which is in Tau Ceti; private copies of bounds for `t log t` in the Lasso files, which are in Mathlib; `norm_integral_sub_integral_le_of_ae_norm_sub_le`, which is in Tau Ceti; two private versions of the derivative of `√` along a segment, now `Real.hasDerivAt_sqrt_segment`; two private copies of `integrable_sum_comp_eval`. Kept: `IsGaussian.exists_countable_iSup_abs_eq_norm` next to `NormedSpace.exists_countable_isLUB_apply_eq_norm`, because it has absolute values and the law of the field, and both follow from the same lemma of Tau Ceti |
| 13.1–13.4 | LML: `ChainingFromPoint.lean` (13.1), `EntropyChaining.lean`, `CumulantMaximum.lean`; Tau Ceti: `Gaussian/{Slepian,SudakovFernique}.lean` |
| 13.5, 13.7 (small sets of a VC class) | done: 13.7 in `Moments/CombinatorialUniformLaw.lean`, with the covering numbers of Haussler's lemma (13.6), `d + 1` in place of `V` (to include VC dimension 0) and other constants. The general form of 13.5, with an arbitrary entropy function and an envelope, is `Moments/LocalizedEntropyIntegral.lean`; 13.7 is a case of it |
| 13.6 (Haussler) | done: `Combinatorics/VCDimCovering.lean`, `Set.card_le_of_vcDimSet_le_of_separated`, with the constants of the book, for any probability measure and null measurable sets. The proof samples independent points of the law directly, so there is no passage from finite sets. It replaces the exponent `2 + δ`; the weighted edge bound of the cube is `Finset.sum_sum_min_insert_le_mul_sum` |
| 13.8 | done: mean and tail for sub-Gaussian coefficients in `RandomMatrix/SubGaussianSeries.lean`; variance and concentration in any unital C⋆-algebra in `Gaussian/CStarAlgebraSeries.lean`. Tau Ceti has the Laplace transform method in `RandomMatrix/Concentration/` |
| 13.11, 13.14 | LML: covering numbers of balls; Tau Ceti: `SparseRecovery/` |
| 13.13 (mean for sparse vectors) | done with 7 in place of 16: `RandomProjection/RestrictedIsometryMean.lean`, first for any random matrix with sub-gamma deviations `‖B x‖² - 1` on sparse unit vectors, then for independent isotropic sub-Gaussian rows, whose entries may be dependent. General steps: `Moments/SubGammaMaximum.lean` (maximum of absolute values), `Moments/SubGaussian/SquareOfVarianceEq.lean` (sharp constants for squares). Kept: the sub-Gaussian parameter 1, because the lower bound for the square needs it to be equal to the variance; real matrices with finitely many columns, because `Matrix.restrictedIsometryConstant` in Tau Ceti has them |
| Exercise 13.43 | done: `Analysis/InnerProductSpace/NetConvexHull.lean`, radius `1 - δ` in normed spaces and `1 - δ² / 2` in inner product spaces, without completeness. Kept: a finite net for the inclusion in `2 conv (N)`, because the convex hull must be closed. The second proof of 13.13 is not formalized, because the first one is general |
| 13.18, 13.19 (peeling) | `Concentration/WeightedSupremum.lean`, for functions of i.i.d. points, with one event for both signs, probability `1 - δ` and corrected constants; the constant of the book is refuted by `SumTailLowerBound.lean`. Identical laws are kept: the variance bound of Bousquet's inequality in Tau Ceti has one law. The index set is countable, because the supremum must be measurable |
| 13.20 (empirical metric) | `Concentration/EmpiricalSecondMoment.lean`, for functions bounded by any `M`; the function `0` need not be in the class. The contraction step is `Moments/CenteredContraction.lean`, for independent points with different laws and any Lipschitz functions |
| 13.21 (risk bounds) | done, corrected: `Probability/VCExcessRisk.lean`, for any class of sets and any comparison set `A₀`; no measurability of the rule. The VC dimension of the sets of errors is `Combinatorics/VCDimImage.lean`. Kept: a countable class, because the suprema must be measurable; the number `18 · 10⁶`, because no caller needs a small constant; `h ≤ 1`, because the condition for a larger `h` implies the one for `1` and the radius is compared with `1`. The step from deviations to minimizers is general: `measureReal_pi_exists_average_le_neg_le` in `WeightedSupremum.lean` |
| 14.1–14.10, Exercise 14.4 (Φ-entropies, Φ-Sobolev) | **done**, see below |
| 15.1, 15.2 | **done**, see below |
| 15.3–15.13, 15.15, Exercises 15.1, 15.3–15.5 | **done**, see below |
| 15.14 | **done**; second bound in `Moments/IndependentSum/AbsoluteSupremumMoments.lean` with the constants 12 and 2 |
| Exercise 15.9 | done: `Moments/SubGammaRelativeTail.lean` for any sub-gamma variable with the variance factor `v + a m`, and the corollary for the supremum in `Concentration/Bousquet.lean` |
| Exercise 15.7 | done: `Moments/SubExponentialLpNorm.lean` for any sub-exponential variables and any real `p ≥ 2`, and `Distributions/LaplaceSubExponential.lean` with the constant 4. The weights need no order, because the sum over the large weights is only used as a bound for the maximum |
| Exercises 15.6, 15.8 | done: `Moments/IndependentSum/WeightedSupremumMoments.lean`, for all independent centered variables and for polynomials in any Gaussian variables; the case `X ^ 4 - 3` has the constant `√96`. The wimpy variance is bounded by `σ² ‖A‖²` to keep the statement short; Theorem 15.14 has the sharper form |
| Exercise 15.10 | done: `Concentration/UnboundedSupremumTail.lean`, with the explicit constant `κ = 320 (1 + 1/δ) (1 + ε + 1/ε)`, for all `ε > 0`. The large values are bounded with Markov's inequality, not with the inequalities of Hoffmann-Jørgensen and Talagrand. `measureReal_le_sum_indicator_Ioi_le` holds for different laws. Kept: the same law for the main results, because Bousquet's inequality needs it; an envelope that bounds the functions at every point, because no caller needs the a.e. form |

## Coverage check of 2026-12-31

Every numbered statement of the book (222) has a row above. The numbers 1.2, 1.5, 2.12, 3.3 and 3.14 that
occur in the text are references to theorems of other works.

A second pass compared each statement with the wording of the book. State:

1. Statements that were weaker in Lean than in the book, now proved: 3.2, 4.13 (second part), 5.3 (upper tail; the
   lower tail is false), 5.16, 6.7 and 6.10 (without differentiability), 7.5, 7.10, 9.7, 9.16, 9.17, 9.18 (equal
   influences only), 12.7, 13.1 (drift, integral up to `δ / 2`).
2. The blueprint has all of them in the sections "Additions to Chapters 2 to 13" and "Statements of the book
   formalized elsewhere".
3. The exercises (counted on 2 January 2027): every exercise of Chapters 2 to 15 is treated in a row above or in the
   blueprint. Open are only parts of exercises, listed in the section "Open parts".

Kept, with the reason:

* `iInf_sum_comp_lintegral_pi_le_mul_klDiv` (8.13) asks for lower semicontinuous functions. A finite convex function
  on `[0, ∞)` fails this only by a jump at `0`; no application has such a function.
* 13.14 has an explicit condition on the number of rows in place of `ε_*`.
* `expectedSup_sub_le_setLIntegral_packingNumber` (13.1) and `expectedSup_le_lintegral_externalCoveringNumber`
  (Dudley) stay separate. The first gives the second only with the constant `8` in place of `6`. The first needs
  packing numbers, because covering numbers by points of the set are not monotone in the set.
* `lintegral_exp_le_one_of_integral_mul_le_entropy` (4.13) uses bounded densities only, which is a weaker assumption
  than that of the book. `U` is measurable; an a.e. measurable version has no caller.

## Open parts

State of 2 January 2027. Nothing else in the library waits for these parts.

* 3.13; the constant `√(π / 2)` in 5.17; the lower bound of 6.14 with the corrected centering; the order in 11.4.
* The third bound of 12.13; the variance bound of 13.40; the lower bound of 13.19 for `1 < κ < 1 + √2`.
* The printed inequality of 10.9 is neither proved nor refuted.
* Corollary 12.12, last display: `P(Z ≥ E Z + 2 t / log (t / v)) ≤ exp (-t)` for `t ≥ 3 v`. It should follow from
  `measureReal_integral_add_le_iSup_sum_le_bennett` and `h (2 r / log r) ≥ r` for `r ≥ 3`, where
  `h u = (1 + u) log (1 + u) - u`. That inequality is checked only numerically, at `r = 3, e ^ 2, e ^ 3, e ^ 5`.
* Errata whose counterexample is proved in the blueprint only: 15.4 (asymptotic) and 15.10 (`n = 1`, a centered
  exponential variable). The second one is a short computation and can be added in Lean.

## Order of work

This was the order used. All seven items are done; what is left is in "Open parts".

1. Φ-entropies (Chapter 14): the general form of variance and entropy. Subadditivity holds for the
   whole class, so the variance and entropy cases become examples.
2. Moment inequalities (Chapter 15), which need 1.
3. Bobkov's inequality on the cube, Tillich–Zémor and Margulis (Chapter 10).
4. Small gaps in Chapters 2–4: done (4.16, 4.21, 4.5–4.8). No row is marked "to check" any more.
5. The entropy method (Chapter 6): done.
6. Suprema of empirical processes (Chapters 11 and 12), then Chapter 13.
7. Chapters 5, 7, 8 and 9: the remaining statements.

The exercises are taken up with the chapter they belong to, when a result is used later or is of
independent interest.

## Done

All files are in `ForMathlib/MeasureTheory/Integral/PhiEntropy/` unless a path is given.

| Statement | Lean | File |
| --- | --- | --- |
| Theorem 4.7, general form | `isSelfBounding_logb_card` | `Probability/Concentration/CombinatorialEntropy.lean` |
| 4.4–4.6 | `isSelfBounding_logb_ncard_image_comp`, `variance_logb_ncard_image_comp_le` | `CombinatorialEntropy.lean` |
| 4.8 | `isSelfBounding_logb_ncard_setOf_mem`, `variance_logb_ncard_setOf_mem_le` | `CombinatorialEntropy.lean` |
| 6.14 | `IsSelfBounding.logb_integral_rpow_le`, `integral_le_logb_integral_rpow`, tails | `CombinatorialEntropy.lean`, `LargestConfiguration.lean` |
| 4.16 | `phiEntropy_le_integral_bregmanDiv`, `integral_bregmanDiv_integral` | `Basic.lean` |
| 4.21, second inequality | `ofReal_klBin_le_inv_mul_sum_klDiv`, `ofReal_klBin_le_sum_klDiv`, `ofReal_mul_log_le_inv_mul_sum_klDiv` | `InformationTheory/KullbackLeibler/BirgeInequality.lean` |
| Proposition 6.1, general form | `cgf_le_of_entropy_le_mul_deriv_sub`, `cgf_le_of_entropy_le_mul_exp_sub` | `Probability/Moments/HerbstComparison.lean` |
| Theorem 6.9 | `integrable_and_mgf_sub_integral_pi_le_of_sum_sq_sub_le`, `measureReal_integral_add_le_{bennett,bernstein}_of_sum_sq_sub_le` | `Probability/Concentration/BoundedIncrements.lean` |
| Section 2.4, averages of independent sub-gamma variables (tool for 13.13) | `TauCeti.HasSubgammaMGF.average_of_iIndepFun` | `Probability/Moments/SubGammaAverage.lean` |
| Exponential moments of suprema of sums of bounded terms (tool for Chapter 12) | `integrable_exp_mul_iSup_sum`, `integrable_iSup_sum_mul_exp`, `integrable_and_integral_iSup_sum_nonneg` | `Probability/Moments/SupremumOfBoundedSums.lean` |
| Bernstein's moment condition and the entropy of exponentials (tool for 12.5) | `sum_lintegral_mul_exp_sub_exp_add_one_le`, `integrable_exp_mul_of_moment_le` | `Probability/Moments/BernsteinMomentEntropy.lean` |
| Chernoff's bound for functions with values in `[0, ∞]` (tool for 12.1, 12.3, 12.4) | `measure_le_mul_ofReal_exp_neg` | `MeasureTheory/Integral/LintegralExpMarkov.lean` |
| Lemmas 6.22, 6.26 | `cgf_le_sq_div_of_entropy_le_mul_integral_affine_mul`, `cgf_le_of_entropy_le_mul_integral_affine_mul` | `Probability/Moments/HerbstComparison.lean` |
| Theorems 6.20, 6.21, Corollary 6.24 | `IsWeaklySelfBounding.measureReal_le_sub_le`, `hasSubgammaMGF_sub_integral_pi_of_sum_sub_le`, `measureReal_le_integral_sub_le_of_sum_sq_sub_le_of_sq_sub_le` | `Probability/Concentration/SelfBoundingTails.lean` |
| Theorems 6.16, 6.27–6.29 (constants better by up to a factor two) | `integrable_and_cgf_pi_le_of_{drop,rise}_le`, `measureReal_le_integral_sub_le_of_{rise,drop}_le_monotone`, `integrable_and_cgf_sqrt_pi_le_of_drop_le_mul` | `Probability/Concentration/ResamplingVarianceProxy.lean`; counterexamples in `ResamplingVarianceProxyCounterexamples.lean` |
| Lemmas 10.4, 10.5, 10.9 | `gaussianIsoperimetricProfile_add_div_two_le`, `gaussianIsoperimetricProfile_mul_add_one_sub_mul_le` | `Probability/Distributions/Gaussian/IsoperimetricProfileTwoPoint.lean` |
| Lemma 10.6 | `apply_lintegral_pi_le` | `MeasureTheory/Integral/Pi/GradientTensorization.lean` |
| Theorems 10.2, 10.8 | `gaussianIsoperimetricProfile_integral_pi_bool_le{,_of_uniform}` | `Probability/CubeIsoperimetry.lean` |
| Lemma 10.3 | `gaussianIsoperimetricProfile_le_mul_sqrt`, `mul_sqrt_le_…`, `tendsto_…_div_mul_sqrt` | `Probability/Distributions/Gaussian/IsoperimetricProfileBounds.lean` |
| 10.7, 10.10, 10.11, Remark 10.3 | `sq_gaussianIsoperimetricProfile_setBernoulli_real_le`, `IsUpperSet.sqrt_mul_sub_le_quantile_sub_quantile`, … | `Probability/Combinatorics/PivotalIsoperimetry.lean` |
| Example 10.12 | `SimpleGraph.IsEdgeConnected.sqrt_mul_sub_le_quantile_sub_quantile` | `Probability/Combinatorics/RandomSubgraphConnectivity.lean`, `Combinatorics/SimpleGraph/PivotalEdge.lean` |
| Theorem 10.13 | `gaussianIsoperimetricProfile_integral_stdGaussian_le` | `Probability/Distributions/Gaussian/BobkovInequality.lean`, `MeasureTheory/Integral/Pi/DerivativeTensorization.lean` |
| Theorems 10.14, 10.15, 10.17 for every measure with Bobkov's inequality | `cdf_gaussianReal_add_le_measureReal_thickening` and others | `Probability/GaussianIsoperimetricEnlargement.lean` |
| Theorems 10.14, 10.15, 10.17, half-spaces | `cdf_gaussianReal_add_le_measureReal_stdGaussian_thickening` and others | `Probability/Distributions/Gaussian/StandardVector/GaussianIsoperimetry.lean` |
| Class of `Φ` in 14.1 | `HasJointlyConvexBregman`, `of_concaveOn_inv`, powers, `x log x`, `‖x‖²` | `Analysis/Convex/JointlyConvexBregman.lean` |
| (14.1) | `integral_comp_integral_add_le` | `Product.lean` |
| Theorem 14.1 | `phiEntropy_pi_le_sum_integral` | `Product.lean` |
| Proposition 14.3 | `concaveOn_inv_of_convexOn_phiEntropy` | `Necessity.lean` |
| Lemma 14.4 | `phiEntropy_le_integral_sub_subgradient`, `…_mul_sub` | `Symmetrization.lean` |
| Lemma 14.5 | `concaveOn_secant`, `bregmanDiv_add_le` | `Analysis/Convex/JointlyConvexBregmanReal.lean` |
| Theorems 14.6, 14.7 | `ofReal_phiEntropy_pi_le_sum_lintegral{,_sq,_posPart_sq}` | `Sobolev.lean` |
| Exercise 14.4 | `Real.convexOn_one_add_sqrt_rpow_add_rpow` | `Analysis/Convex/CompSqrt.lean` |
| Theorems 14.8, 14.9 for `n = 1`, optimality | `Real.twoPoint_sub_rpow_le`, `Real.isLeast_twoPointSobolevConstant` | `Analysis/SpecialFunctions/TwoPointPhiSobolev.lean` |
| Theorems 14.8, 14.9 | `phiEntropy_pi_bool_le{,_of_uniform}` | `Bernoulli.lean` |
| Lemmas 15.1–15.3 | `ofReal_integral_posPart_rpow_sub_le{,_of_le}` | `MomentRecursion.lean` |
| Theorem 15.4 | `eLpNorm_posPart_sub_integral_sq_le_const`, `eLpNorm_sub_integral_le_const` | `Probability/Moments/EfronSteinMoments.lean` |
| Exercise 15.1 | `Real.rpow_mul_one_add_mul_rpow_le_one` | `MeasureTheory/Integral/Moment/RecursiveBoundConst.lean` |
| Theorems 15.5–15.7, Exercise 15.3 | `eLpNorm_posPart_sub_integral_sq_le{,_of_le,_max,_max_of_sub_le}` | `Probability/Moments/EfronSteinMoments.lean` |
| Corollary 15.8, Exercise 15.4 (corrected) | `eLpNorm_le_of_sum_sq_le_mul` and the two theorems after it | `Probability/Moments/SelfBoundingMoments.lean` |
| Theorems 15.9, 15.11, Exercise 15.5 | `eLpNorm_sum_le_of_abs_le`, `eLpNorm_posPart_sum_le`, `eLpNorm_sum_le_eLpNorm_sum_sq` | `Probability/Moments/IndependentSum/CenteredSumMoments.lean` |
| Theorems 15.10, 15.13 | `eLpNorm_iSup_sum_le`, `eLpNorm_sum_le_two_mul_add_mul` | `…/IndependentSum/NonnegativeSupremumMoments.lean` |
| Theorem 15.10 for `q = 1` | `iIndepFun.integral_max_sum_sub_integral_le`, `integral_max_integral_sub_sum_le` | `…/IndependentSum/NonnegativeSumMeanDeviation.lean` |
| Exponents 1 ≤ p ≤ 2 (needed in 15.11) | `lintegral_rpow_sum_le_of_le_two` | `…/IndependentSum/NonnegativeSumMoments.lean` |
| Theorem 15.12, first bound of 15.14 | `eLpNorm_posPart_iSup_sum_sub_integral_le_of_centered` and others | `…/IndependentSum/CenteredSupremumMoments.lean` |
| Example 3.12, Theorem 15.15 | `evariance_rademacherAverage_le`, `eLpNorm_rademacherAverage_le` and others | `…/IndependentSum/RademacherAverageMoments.lean` |
| Counterexamples to 15.4 and 15.15 as printed | `not_eLpNorm_le_integral_of_const_neg_one`, `eLpNorm_posPart_rademacherAverage_ne_zero_of_sup_eq_zero` | `Probability/Moments/MomentInequalityCounterexamples.lean` |
| Corollary 14.10 | `entropy_sq_pi_bool_le`, `Real.tendsto_twoPointSobolevConstant_div` | `Bernoulli.lean`, `TwoPointPhiSobolev.lean` |

Generality of Chapter 10: Lemma 10.6 holds on arbitrary probability spaces, for `ℓʳ` norms with
`r ≥ 1` and any class of functions closed under averages. Theorem 10.8 needs no monotonicity, and each bit has its own
parameter. The constants of the two-point inequalities depend on the Gaussian profile, so `I` is
fixed there; `apply_integral_pi_bool_le` takes any function in its place.

The steps of the proofs of 10.13 and 10.14 that do not use the Gaussian measure are now in
`BobkovTypeInequality.lean` and `IsoperimetricBoundaryMeasure.lean`, for any continuous nonnegative
function in place of the Gaussian profile. The Gaussian theorems and the Cheeger constant of a
product both follow from them. The definition `cheegerConstant` is for any measure on a pseudo-metric
space. Open idea: Cheeger's inequality `Var f ≤ (4 / κ ^ 2) ∫ f' ^ 2`, which could be compared with
the bounds for laws with a hazard rate in `Moments/HazardRatePoincare.lean`.

Theorem 10.13 is for locally Lipschitz functions on any Euclidean space. Theorems 10.14, 10.15 and
10.17 are first proved for any probability measure on a normed space that satisfies Bobkov's
inequality for Lipschitz functions, and for sets that need not be measurable. The hypothesis is
written out in each theorem, because a definition for it would have no other use. The proof of 10.15
uses the bound for the boundary measure of closed sets and the general form of Exercise 10.7, so
Proposition 10.16 and Vitali's theorem are not needed. Exercise 10.7 needs only a comparison
principle for increasing functions with jumps, `ContinuousOn.le_of_monotoneOn_of_frequently_le`; `F`
need not be monotone and `c` can have any sign. Kept: probability measures; for a finite measure
divide `μ` and `F` by the total mass. `measureReal_stdGaussian_le_infDist_le` now holds for all
`t > 0` with the bound `exp (-t ^ 2 / 2) / 2`; before it was `2 exp (-t ^ 2 / 8)` for `t ≥ 4`.

(Historical: these three names no longer exist in LML.) The cutoff functions `NTK.cutoff_eq_one`,
`NTK.abs_cutoff_sub_le` and `NTK.norm_cutoff_smul_sub_le`
have a small Lipschitz constant `1 / A`, which the NTK proof uses. They are kept next to
`exists_seq_lipschitzWith_hasCompactSupport_eventuallyEq_one`.

Generality: the values are in a Banach space, the factors of the product are arbitrary probability
spaces, and `Φ` needs a jointly convex Bregman divergence on a closed convex set, not two
derivatives. The Sobolev inequalities take a subgradient and two Lipschitz constants instead of
derivatives of `Φ` and `η`, because Chapter 15 needs `η(z) = (z - m)_+ ^ α` with the value `0`.

Generality of Chapter 15: `q` is real, except where the constant `K = 1 / (e - √e)` comes from an
induction over integers (15.4 and its consequences 15.9, 15.12, second bound of 15.10). No bound
assumes that `Z` is integrable. The Rademacher averages take values in a normed space, and the
weights are any centered variables with `|ε i| ≤ 1`. The index sets of the suprema are countable,
because the supremum must be measurable.

Generality of Theorem 6.9: any functions `g i ≤ f + b` that do not depend on the coordinate `i`
instead of the supremum (`f ≤ g i` is not needed), almost sure assumptions, and no integrability
assumption. `f` is measurable, since the entropy is tensorized over the coordinates.

Generality of Lemmas 6.22 and 6.26 and Theorems 6.20 and 6.21: the comparison lemma allows any real
`a` and `b` in the weight `a X + b`. The lower tail of 6.20 holds for all
`r ≥ 0` and for the larger range `t < 6`, `a t < 2`. Kept: the self-bounding conditions are for
every point, because Tau Ceti's structure `IsWeaklySelfBounding` has them so. The bound `1` for the
increments is not a restriction: divide `f` by the bound. Corollary 6.24 needs `|g i| ≤ |f|`.

Generality of Theorems 6.16 and 6.27–6.29: any majorant of `V⁺` or `V⁻`, any bound `b` for the
single changes, almost sure assumptions, and `f` need not be assumed integrable. The entropy bounds
`entropy_exp_pi_le_of_sum_lintegral_le` and `entropy_exp_pi_le_of_sum_lintegral_rise_le` come from
the one-sided symmetrization `phiEntropy_le_integral_sub_max` and have `s² / 2` where Theorem 6.15
of the book and Tau Ceti give `s²`. The decoupling step is the old lemma
`cgf_le_of_entropy_le_integral_mul`.

One-sided symmetrization: `phiEntropy_le_integral_sub_max` holds for every `Φ` with a concave
continuous derivative on an interval. Convexity of `Φ` is not needed. Kept: `Z` has values in a
compact interval, since the proof differentiates in the truncation level; the exponential form
`ofReal_entropy_exp_le_lintegral_drop` removes this by truncation, and no other unbounded `Φ` has a
caller.

Generality of Theorem 4.21: `ofReal_klBin_le_sum_klDiv` has any weights, a reference law for every
index and events that need not be measurable or disjoint. Tau Ceti's proof of Fano's inequality
(`fano_average_of_klDiv_ne_top`) contains the case of equal weights and one reference law; it could
use this theorem (noted in the list of candidates for Tau Ceti).

Generality of Section 4.5: classes of functions with finitely many values instead of classes of
sets, and any hereditary property instead of increasing subsequences. The class must be countable
for the bound of the variance, because the number of traces must be measurable. The second example
keeps the base `2`, since a set of indices is a vector of bits.

Unified with older code:

- `integrable_and_integral_exp_le_of_ae_tendsto` (Fatou's lemma for exponential moments) no longer
  assumes that the limit is integrable; this is now a conclusion.
- The square integrability in `QuadraticMeanDifferences.lean` was a private lemma with two-sided
  bounds. It is now `memLp_and_variance_pi_le_integral_of_sum_sq_sub_le` with lower bounds only.
- The Loomis–Whitney inequality for finite sets was a step inside `LatticeIsoperimetry.lean`. It is
  now `Finset.card_pow_pred_le_prod_card_image_restrict_erase` (`Combinatorics/LoomisWhitney.lean`),
  used there and by the combinatorial entropies.
- `splitIntegral_add_le` and `convexOn_splitIntegral` (`Group/ConvolutionSplit.lean`) were proved
  for `x log x` only. They now hold for every jointly convex Bregman divergence.
- `ae_eq_integral_of_ae_integral_le` and `ae_eq_integral_of_ae_le_integral` (`AeEqIntegral.lean`)
  are used by the first-order condition for measures and by Jensen's inequality on the line.
- `integral_piecewise_const` (`IndicatorConst.lean`) is used by the integral of a function of an
  indicator and by the `Φ`-entropy of a function with two values.

Kept separate, with the reason:

- `variance_le_half_sum_integral_sq_sub` (`EfronSteinLindeberg.lean`) follows from Theorem 14.1 and
  Lemma 14.4 for `Φ x = x ^ 2`. The file formalizes another proof, by the Lindeberg replacement,
  which is the exercise it cites.
- `ConvexOpt.smooth_upper_bound`, `norm_sub_sub_fderiv_le_of_lipschitz_fderiv` and
  `norm_sub_sub_smul_le_of_norm_deriv_sub_le_mul_abs` are quadratic bounds for a function with a
  derivative and without convexity. `sub_sub_subgradient_le_mul_sq` needs a subgradient and no
  derivative. Neither implies the other.
- `ConvexOn.map_integral_le_of_real` is for the real line, where the convex set need not be closed.
  Mathlib's `ConvexOn.map_integral_le` is for Banach spaces and closed sets.

- `phiEntropy_pi_bool_le` and `entropy_sq_pi_bool_le` are for `Bool`, because Tau Ceti's two-point
  inequalities and its formula for the variance are. The laws may differ between the coordinates.
- Lemmas 15.1 and 15.2 are stated with lower integrals on the right side, so the increments of `Z`
  need no integrability. The hypothesis `E (Z - m)_+ ^ q < ∞` is kept there. Theorems 15.4–15.8 do not
  have it: it is removed by truncation of `Z`, the Efron–Stein inequality and Fatou's lemma.
- `TauCeti.integral_norm_sum_smul_pow_le_doubleFactorial_mul` is Khintchine's inequality for random
  signs with the best constant, for even moments. Theorem 15.9 is for all integers `q ≥ 2` and for
  any bounded centered variables, with a larger constant. Neither implies the other.
- `measurable_iSup_sum` is a private lemma of three lines in the two files on suprema. A public
  lemma would only combine `Measurable.iSup` and `Finset.measurable_fun_sum`.

- `concaveOn_log_cosh_mul_sqrt_add` and `convexOn_cosh_sqrt_mul` are not derived from
  `convexOn_comp_sqrt`. The first follows in one line from its strict version, which has callers, and
  the criterion gives no strict concavity. The second is a power series with nonnegative
  coefficients; the criterion would need the monotonicity of `sinh (x s) / s` instead.
- The rewriting `sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul` stays where it is used. In most
  of the 69 places it is combined with other steps, so a lemma would save almost nothing.
- The private lemmas `integral_exp_mul_sq_le` in `LogSobolevMoments.lean` and
  `QuadraticExponentialMoment.lean` are not copies of Tau Ceti's theorem: one is Hölder's inequality,
  the other uses the convexity of the cumulant function.

### Section 11.2: the largest of many averages (2026-12-30)

- `tendsto_integral_iSup_average` holds for any function of any random variable and any `θ ≥ 0` in the
  interior of the domain of the cumulant generating function. No nondegeneracy is needed.
- Kept: a finite second moment. It bounds the negative part of the maximum. A finite first moment
  is enough by uniform integrability of averages; there is no caller.
- Kept: the bounds for a general speed as separate statements for one exponent, because the limit
  statement for them needs an awkward condition on the rate function.

### Section 13.6: random projections (2026-12-30)

- `hasSubgaussianMGF_sub_integral_of_measureReal_abs_ge_le` (`SubGaussian/GaussianTail.lean`) is the
  general step from a Gaussian tail to chaining, with any mean.
- `isotropic_rows_of_iIndepFun_entries` is shared by the Johnson-Lindenstrauss lemma for finite sets
  and by the version for arbitrary sets.
- Kept: `GaussianSetEmbedding.lean`. For Gaussian entries the bound by the Gaussian width is stronger
  and has better constants. The width for sub-Gaussian rows would need generic chaining over the set
  (the majorizing measure theorem in `Gaussian/MajorizingMeasure.lean`); there is no caller.
- Kept: the constant is linear in the variance proxy `c`, as in Vershynin's `K ^ 2`. The sharp
  dependence `K √(log K)` is a separate paper and has no caller.

### Section 6.10: Poisson and Bernoulli variables (2026-12-30)

- One theorem gives the Poincaré inequality and the modified logarithmic Sobolev inequality of
  compound Poisson laws: `HasJointlyConvexBregman.ofReal_phiEntropy_compoundPoissonMeasure_le`. The
  earlier proofs (Stein's equation for the Poisson law, the law of total variance for the compound
  law) are deleted.
- Kept: the function has values in a compact subset of the interior of the domain. Every caller
  truncates a real function. For values in a Banach space there is no truncation that decreases every
  Bregman divergence, and there is no caller.
- `variance_poissonMeasure_le_of_abs_succ_sub_le` (`Shift.lean`) stays: it is one line from the
  inequality for an arbitrary law on `ℕ`.
- `entropy_le_variance_div_integral` replaces the special bound `Ent f ≤ 𝔼 (f - a)² / m` for `f ≥ m`.

## Deviations from the book, and errata

Each erratum has an entry in the errata section of the blueprint chapter. The counterexamples are in
Lean, except two that are proved in the blueprint only: the one for Exercise 15.4, which is asymptotic
(central limit theorem), and the one for Exercise 15.10.

- **Section 4.5.** The base `b` must be greater than `1`, and an uncountable class of sets needs a
  measurability assumption.
- **Theorem 5.3, lower tail.** False: `exists_flip_drop_le_and_exp_lt_measureReal`, for five signs.
- **Theorem 4.21, first inequality.** `a ≤ h(a, (1 - a) / N)` is false for `a = 1 / (N + 1)`:
  `klBin_inv_natCast_add_one`. The bound `a * log (N + 1)` for `a ≥ 2e / (2e + 1)` replaces it.
- **Remark 14.6.** The function `|x| ^ p` with `1 < p < 2` is not in the class on the real line,
  only `x ^ p` on `[0, ∞)`: `sum_integral_phiEntropy_lt_phiEntropy_abs_rpow` and
  `not_hasJointlyConvexBregman_abs_rpow`.
- **Theorem 14.7.** For a nonincreasing function the weight must be taken at a point below `Z`, not
  only below the `Z_i`: `integral_deriv_sq_lt_phiEntropy_sq`.
- **Lemma 15.1, first inequality.** The condition `Z_i ≤ Z` is missing:
  `integral_posPart_pow_three_counterexample`.
- **Proof of Theorem 14.9.** The displayed `y_0` is wrong; the blueprint gives the correct value.
- **Theorem 15.4, second bound.** `E Z` must be `|E Z|`:
  `not_eLpNorm_le_integral_of_const_neg_one`.
- **Exercise 15.4.** The first term needs `‖W‖_q`, not `‖M‖_q`. Counterexample: the square of a sum
  of random signs.
- **Theorem 15.10** is stated for `q ≥ 1`, but its proof covers `q ≥ 2`. The last bound is proved for
  all real `q ≥ 1`; the other two also for `q = 1`, with smaller constants
  (`IndependentSum/NonnegativeSumMeanDeviation.lean`, by truncation at `E max X i`).
- **Proof of Theorem 15.11.** Theorem 15.10 is applied to the exponent `q / 2`, which may be below
  `2`. The gap is closed by `lintegral_rpow_sum_le_of_le_two`.
- **Theorem 15.15.** `M` must be the supremum of `|f (X i)|`:
  `eLpNorm_posPart_rademacherAverage_ne_zero_of_sup_eq_zero`.
- **Exercise 13.31.** `EZ ≤ 2σ√(2 log d)` fails for `d = 1`; `Var Z ≤ σ²` is false (Lean example with
  `σ² = 16/5` and `Var Z = 207/64`), and `2σ²` holds; `σ²` is missing in the exponent of the tail.
- **Exercise 13.37.** The summand `κ V σ² log (e / σ)` must be `κ V log (e / σ)`; Lean counterexample for
  `n = 1`, `V = 1` and every `κ`.
- **Exercise 15.10.** The condition `n ≥ 2` is missing. Counterexample for `n = 1`: a centered
  exponential variable (blueprint remark, not formalized).
