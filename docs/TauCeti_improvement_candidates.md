# Tau Ceti improvement candidates

LML declarations that are strictly more general, shorter-proof, or absent in the pinned Tau Ceti
revision (`a7a9ff35`). Never duplicate or edit Tau Ceti directly; keep these here until
upstreamed to `TauCetiProject/TauCeti`.

| LML declaration | File | Tau Ceti counterpart | Why LML is better / different |
| --- | --- | --- | --- |
| `ProbabilityTheory.integrable_and_integral_sum_range_infinitePi` | `ForMathlib/Probability/Distributions/RandomSum.lean` | None (Poisson-only special cases) | Wald's identity for any law of the number of terms and any Banach-space valued summand (also `memLp_and_variance_sum_range_infinitePi`). |
| `tendsto_of_isGreatest_isFixedPt` | `ForMathlib/Dynamics/FixedPoints/Limit.lean` | None | Convergence of fixed points `u b ∈ K` to the greatest fixed point of `T b₀` in a compact metric space with a closed order, along any filter. |
| `ProbabilityTheory.HasSubexponentialMGF` | `ForMathlib/Probability/Moments/SubExponential.lean` | `TauCeti.Probability.HasSubexponentialMGF` (`Probability/Moments/SubExponential.lean`) | Two independent parameters `(V, b)` with `b = 0` recovering `HasSubgaussianMGF`, sharp Bernstein tail bounds, plus kernel and conditional (`HasCondSubexponentialMGF`) versions. (Tau Ceti's one-parameter `K > 0` version allows uncentered variables.) |
| `ProbabilityTheory.exists_median` | `ForMathlib/Probability/Median.lean` | None | Existence of a median for every real random variable on a probability space. |
| `ProbabilityTheory.integral_posterior_pi_eq_integral_pi_succ` | `ForMathlib/Probability/Bayes/Estimation.lean` | None | General Nishimori identity for any finite family of conditionally independent posterior replicas on arbitrary `StandardBorelSpace` priors and Banach-space valued integrable observables (no continuity/boundedness assumed). |
| `ProbabilityTheory.integral_abs_sub_median_le` | `ForMathlib/Probability/Bayes/Estimation.lean` | None | Median minimizes `L¹` risk for any integrable finite measure on `ℝ` (including atoms, non-unique medians, and the zero measure), plus joint-law version `integral_abs_sub_condMedian_le`. |
| `ProbabilityTheory.measureReal_ne_posterior_le_of_forall_le` | `ForMathlib/Probability/Bayes/Estimation.lean` | None | Optimal Bayesian decision (0--1 loss optimality of maximizing posterior mass) on any countable discrete parameter space and finite measure. |
| `ProbabilityTheory.integral_log_sum_exp_sum_comp_le_of_abs_le` | `ForMathlib/Probability/Moments/SubGaussian/HoeffdingLogSumExp.lean` | None | Expected log-sum-exp of finitely many sums of i.i.d. bounded coordinates is at most the largest mean up to `log K / t` and a Hoeffding term `N M² t / 2` (product measure, any probability law). |
| `ProbabilityTheory.integrable_log_sum_exp_sum_comp` | `ForMathlib/Probability/Moments/SubGaussian/HoeffdingLogSumExp.lean` | None | Integrability of `x ↦ log ∑_b exp (∑_i ψ_b (x_i) + d_b)` for bounded measurable `ψ_b` on a product measure. |
| `Real.abs_prod_one_sub_sub_exp_neg_sum_le` | `ForMathlib/Analysis/SpecialFunctions/ExpProductApproximation.lean` | `Real.exp_neg_mul_sub_one_sub_pow_le` (`Analysis/SpecialFunctions/Exp/BinomialApproximation.lean`) | Heterogeneous factors in the closed unit interval, with error at most half the sum of their squared step sizes. The subset theorem permits a changed field and extra indices. |
| `Finset.norm_prod_sub_prod_le_sum_prod_erase_mul` | `ForMathlib/Algebra/BigOperators/ProductPerturbation.lean` | `TauCeti.norm_prod_sub_prod_le_pow_mul_sum_norm_sub` | Uses the same seminormed ring class and bounds each factor using its own radius. |
| `MeasureTheory.Measure.ext_of_lintegral_exp_neg_nat_mul` | `ForMathlib/MeasureTheory/Measure/LaplaceTransformENNReal.lean` | None found | A finite measure on `[0, ∞]` is determined by its Laplace transform at the natural numbers. |
| `ProbabilityTheory.resolventTransform_semicircleReal` | `ForMathlib/Probability/Distributions/Semicircle.lean` | `TauCeti.Probability.resolventTransform_semicircleReal_quadratic_eq_zero` | Gives the transform itself, as the root of smaller modulus, also at real points outside the support; Tau Ceti has the quadratic equation. |
| `ConvexDistance.sum_mul_exp_convexDist_sq_le_of_fintype` | `ForMathlib/Probability/Concentration/ConvexDistance/Reindex.lean` | Definition of the convex distance only | Talagrand’s convex-distance inequality. |
| `LinearRegression.DoubleDescent.exists_tendsto_measure_norm_inv_gram`, `measure_le_norm_inv_gram_le` | `Optimization/LinearRegression/DoubleDescent/GramSmallestSingularValue.lean` | `TauCeti.Probability.exists_measureReal_singularValues_card_sub_one_lt_le_of_card_le` (`Probability/RandomMatrix/LeastSingularValue/Basic.lean`) | For a `p × r` standard Gaussian matrix with `r / p → ρ < 1`, `‖(WᵀW)⁻¹‖ ≤ C / p`, i.e. a least singular value of order `√p`. Tau Ceti covers sub-Gaussian entries, but its threshold `ρ √(p - r + 1) / √r` stays bounded at a fixed aspect ratio. Gaussian entries only. Not tied to regression: it belongs under `ForMathlib` when upstreamed. |
| `ContinuousLinearMap.opNorm_le_eight_mul_of_symmetric_of_net`, `Matrix.PosSemidef.l2_opNorm_le_eight_mul_of_net` | `ForMathlib/Analysis/Normed/UnitBallNet.lean` | `ContinuousLinearMap.norm_apply_bounds_of_net` (`Analysis/Normed/Operator/Basic.lean`) | Norm of a symmetric operator, or a positive semidefinite matrix, from bounds on its quadratic form on a `1/2`-net. Tau Ceti's lemma asks for two-sided bounds `1 - δ < ‖T v‖ < 1 + δ` with `δ ≤ 1/6`. |
| `ProbabilityTheory.measure_le_abs_two_mul_dotProduct_add_quadForm_pi` | `ForMathlib/Probability/Moments/IndependentSum/QuadraticFormVariance.lean` | None found | Chebyshev tail of a linear plus centred quadratic form in independent coordinates, assuming only fourth moments `≤ 3 + κ`. |
| `Matrix.fermionCreation`, its anticommutation relations and bond identities | ForMathlib/LinearAlgebra/Matrix/JordanWigner.lean | None (no Jordan–Wigner or fermion operators) | Fermion operators on `Finset ι` for any finite ordered set of modes over any commutative ring, with the bilinear bond identities. |
| `Matrix.PosSemidef.tendsto_log_pow_apply_div` | ForMathlib/Analysis/Matrix/PowDiagLimit.lean | Power iteration with a spectral gap (`Analysis/InnerProductSpace/Orthonormal/Eigenbasis.lean`) | `(1/m) log (A^m)ⱼⱼ → log r` for `0 ≤ A ≤ r` from one eigenvector with `vⱼ ≠ 0`; no spectral gap or diagonalisation. |
| `exists_tendsto_inv_prod_smul_of_norm_update_add_sub_le` | ForMathlib/Analysis/NearlyAdditive.lean | `Analysis/Subadditive.lean` (one variable) | Fekete lemma for almost additive functions of finitely many side lengths, valued in a Banach space. |
| `Matrix.exp_smul_of_mul_self_eq_one`, `Matrix.prod_cosh_add_sinh_eq_exp_sum` | ForMathlib/Analysis/Matrix/ExpInvolution.lean | None | Exponential of a multiple of an involution as `cosh + sinh`, and products over commuting involutions. |
| `IsPrimitiveRoot.sum_apply_single_antiperiodic` | ForMathlib/LinearAlgebra/AntiperiodicMomenta.lean | Uses `IsPrimitiveRoot.sum_pow_pow_eq`; no antiperiodic form | Diagonalisation by antiperiodic plane waves of the shifted sum of any bilinear map. |
| `Ising.tendsto_log_partitionFunction_square_div` | ForMathlib/Probability/LatticeFieldTheory/IsingOnsager.lean | None | Onsager's formula for the pressure on free boxes, couplings of either sign. |
| `TauCeti.LatticeFieldTheory.hamiltonian_nearestNeighbourCoupling` | ForMathlib/Probability/LatticeFieldTheory/NearestNeighbour.lean | `hamiltonian_eq_sum_sum` (any coupling) | Energy as a sum over directed unit bonds, any finite set of sites in any dimension. |
| `Real.integral_log_sub_mul_cos` | ForMathlib/Analysis/SpecialFunctions/IntegralLogSubCos.lean | None found | Closed form of `∫ log (a - b cos θ)` for `\|b\| ≤ a`, including the critical case. |
| `tendsto_sum_smul_tagged_intervalIntegral` | ForMathlib/MeasureTheory/Integral/RiemannSumTagged.lean | None found | Riemann sums with arbitrary tags for continuous Banach-valued functions. |
| `Ising.sum_prod_mul_prod_cut_ne_zero`, `Ising.norm_eq_one_of_sum_pow_card_mul_prod_cut_eq_zero` | ForMathlib/Probability/LatticeFieldTheory/LeeYang.lean | `leeYang` (since `main-2026-12-26`; ferromagnetic couplings, one complex field per site) | The Lee–Yang circle theorem on any finite set of sites and bonds, weights in `[-1, 1]`, by Asano contraction. |
| `Ising.exists_log_sum_pow_card_mul_prod_cut_eq` | ForMathlib/Probability/LatticeFieldTheory/LeeYang.lean | None | The ferromagnetic partition function in a field through its Lee–Yang zeros, `log (1 - 4t/(1+t)² λ)` with `λ ∈ [0, 1]`. |
| `Ising.exists_highField_series_of_tendsto`, `Ising.exists_highField_series` | ForMathlib/Probability/LatticeFieldTheory/IsingHighFieldSeries.lean | None | The high-field series with remainder bound `w^(N+1)/√N`, for any convergent sequence of ferromagnets and for `ℤ^d`. |
| `sum_div_le_sqrt_pi_div`, `exists_tendsto_of_tendsto_sub_tsum_moments` | ForMathlib/Analysis/SpecialFunctions/MomentSeries.lean | None found | A Tauberian tail bound for non-increasing coefficients, and convergence of moments from convergence of their series. |
| `eq_zero_of_frequently_hasSum_mul_pow_zero` | ForMathlib/Analysis/Analytic/PowerSeriesZero.lean | None found | A bounded-coefficient power series with zeros accumulating at `0` has vanishing coefficients. |
| `TauCeti.Probability.nonsingularWishartMeasure_eq_tilted` | ForMathlib/Probability/Distributions/Gaussian/MatrixGIG.lean | `nonsingularWishartMeasure` (`Probability/RandomMatrix/Wishart`, density form only) | The Wishart law as an exponential tilt of symmetric Lebesgue measure restricted to the positive definite cone, with integrability; further tilts then compose by `tilted_tilted` (matrix generalized inverse Gaussian laws). |
| `Matrix.inv_add_vecMulVec_mulVec` | ForMathlib/LinearAlgebra/Matrix/ShermanMorrison.lean | `Matrix.inv_add_vecMulVec` (`LinearAlgebra/Matrix/SchurComplement/Basic`, the matrix identity only) | The Sherman--Morrison update applied to the added vector, `(A + u vᵀ)⁻¹ u = (1 + vᵀA⁻¹u)⁻¹ A⁻¹u`, over any commutative ring. |

| `MeasureTheory.not_contDiffAt_two_integral_log` | ForMathlib/MeasureTheory/Integral/Parametric/LogSingularity.lean | None found | A two-dimensional logarithmic singularity `∫∫ log (t + B u(x) + C u(y))` is not `C²` where `t` vanishes to second order. |
| `MeasureTheory.hasDerivAt_integral_of_continuousOn_of_ae_mem` | ForMathlib/MeasureTheory/Integral/Parametric/DerivUnderIntegralCompact.lean | `intervalIntegral.hasDerivAt_integral_of_continuousOn_deriv` (intervals only) | Differentiation under the integral for a finite measure carried by a compact set of any Hausdorff space. |
| `Ising.not_contDiffAt_two_of_tendsto_pressure` | ForMathlib/Probability/LatticeFieldTheory/IsingCriticality.lean | None | The phase transition of the anisotropic square-lattice Ising model. |
| `Finset.moebius_mul_eq_zero`, `Finset.moebius_coeff_eq_zero_of_lt_card`, `Finset.moebius_eq_zero_of_union` | ForMathlib/Combinatorics/ClusterDecomposition.lean | `Finset.sum_subset_eq_iff` (inversion only) | Cluster decomposition: degrees of set functions add under products, and the logarithmic derivative of a set partition function is carried by small connected sets. |
| `Ising.coeff_logDeriv_cayley_eq` | ForMathlib/Probability/LatticeFieldTheory/CayleyCluster.lean | None found | Volume independence of the cluster coefficients on Cayley graphs of finite abelian groups. |
| `Ising.exists_sum_exp_eq_high_temperature` | ForMathlib/Probability/LatticeFieldTheory/IsingHighTemperature.lean | None found | High-temperature expansion on any finite graph with bond couplings and site fields. |
| `Polynomial.rootMultiplicity_comp_of_rootMultiplicity_eq_one` | ForMathlib/Algebra/Polynomial/RootMultiplicityComp.lean | None found | Root multiplicity of `p.comp q` at a simple point of `q`; a Mathlib candidate. |
| `TauCeti.IsCompletelyMonotoneSeq.of_tendsto`, `TauCeti.isCompletelyMonotoneSeq_sum_pow_div` | ForMathlib/Analysis/SpecialFunctions/MomentSeries.lean | None found | Closure under limits and the moments of finite families; belong next to `IsCompletelyMonotoneSeq`. |
| `Real.tendsto_sum_range_div_rpow_of_tendsto_one_sub_rpow_mul_tsum`, `Real.tendsto_rpow_mul_of_antitone` | ForMathlib/Analysis/Asymptotics/PowerSeriesTauberian.lean | None found (Karamata for regularly varying functions and Cesàro results only) | Power-series Tauberian theorem of any index and the monotone density theorem; also Mathlib candidates. |
| `Real.tendsto_tsum_nat_add_div`, `Real.tendsto_sqrt_mul_tsum_nat_add` | ForMathlib/Analysis/Asymptotics/TailRatio.lean | None found (Octo, LeanExplore) | Stolz-Cesàro for tails of series; Mathlib candidate. |
| `SimpleGraph.card_le_pow_of_forall_preconnected` | ForMathlib/Combinatorics/SimpleGraph/ConnectedSubsetsCard.lean | None found (Octo, LeanExplore) | Lattice-animal bound in bounded degree; Mathlib candidate. |
| `SimpleGraph.eq_of_closed_subset_edgeBoundary` | ForMathlib/Combinatorics/SimpleGraph/EdgeBoundaryConnected.lean | None found | Timár's connectivity of minimal cuts through a generating family of cycles. |
| `SimpleGraph.sum_minus_le_sum_contour_mul`, `TauCeti.sum_contour_exp_le` | ForMathlib/Probability/LatticeFieldTheory/Peierls.lean, BoxContours.lean | Peierls for bond percolation on the square lattice only | Ising Peierls estimate on any graph and contour bound in every dimension `d ≥ 2`. |
| `TauCeti.isingCriticalBeta_lt_top` | ForMathlib/Probability/LatticeFieldTheory/IsingCriticalBeta.lean | `isingCriticalBeta`, `isingCriticalBeta_pos` (TauCeti/Probability/Gibbs/Ising) | Finiteness of the critical inverse temperature for `d ≥ 2`, the missing half of the phase transition. |
| `Real.tendsto_logb_secondDifference_ratio` | ForMathlib/Analysis/Asymptotics/SecondDifferenceExponent.lean | `TauCeti.exists_hasDerivAt_add_sub_two_mul_eq` (used here) | Exponent of a power-law second derivative from second differences of the function. |
| `TauCeti.existsUnique_isIsingGibbs_of_lt_criticalBeta`, `TauCeti.IsPlusState.integral_spin_mono`, `TauCeti.integral_gibbsDistribution_isingPotential_bot` | ForMathlib/Probability/LatticeFieldTheory/IsingUniqueness.lean | `isingCriticalBeta` (its docstring records uniqueness below `β_c` as not proved) | Uniqueness criterion, monotone magnetization, and the two sides of the critical temperature. |
| `TauCeti.IsPlusState.hasDerivWithinAt_pressure_Ioi`, `TauCeti.differentiableAt_isingPressure_iff_existsUnique`, `TauCeti.existsUnique_isIsingGibbs_of_ne_zero` | ForMathlib/Probability/LatticeFieldTheory/IsingPressureDerivative.lean, IsingUniquenessField.lean | Tau Ceti `PlusState`, `isingKernel_map_smul`, `isingKernel_plus_antitone` | Lebowitz–Martin-Löf: pressure derivatives are the plus and minus magnetizations; uniqueness in a nonzero field. Tau Ceti has no Ising pressure. |
| `Polynomial.sum_pow_mul_eval_pow_mul` | ForMathlib/Algebra/Polynomial/RootsOfUnityFilter.lean | `IsPrimitiveRoot.pow_eq_one_iff_dvd`, `geom_sum_mul` | Roots-of-unity filter for polynomial coefficients. Not found in Mathlib or Tau Ceti; a Mathlib candidate. |
| `MeasureTheory.Current.tsum_switching_subset`, `tsum_switching`, `tsum_current_mul_sub`, `tsum_pair_eq_mul_of_disjoint`, `hasSum_current`, `card_prod_eq` | ForMathlib/Probability/Gibbs/RandomCurrent.lean | `TauCeti.LatticeFieldTheory.switching_lemma`, `hasSum_currentWeight` (`Ising/RandomCurrent`) | Generalizes Tau Ceti's switching lemma: arbitrary `±1` characters (hypergraphs, fields) instead of vertex sets, bounded real weights, and a second current on a subset of the edges, which the Simon–Lieb inequality needs. Offer as a generalization of theirs, not as new material. |
| `SimpleGraph.exists_subset_odd_card_filter_iff_reachable` | ForMathlib/Combinatorics/SimpleGraph/OddDegreeReachable.lean | `Walk.IsTrail.even_countP_edges_iff`, double counting | `T`-joins for two vertices, any vertex type. A Mathlib candidate. |
| `Ising.prod_spinCharacter_pow_eq_iff`, `Ising.exists_le_prod_spinCharacter_eq_iff_reachable` | ForMathlib/Probability/LatticeFieldTheory/IsingCurrent.lean | `MeasureTheory.Current.tsum_switching`, `SimpleGraph.exists_subset_odd_card_filter_iff_reachable` (both above) | Sources and connectivity of Ising currents with a ghost site (Aizenman). Compare with `Ising/RandomCurrent/Connectivity.lean` of Tau Ceti before offering; it treats sources and components without a ghost site. |
| `Finset.eq_of_erase_eq_of_even_card_iff` | ForMathlib/Data/Finset/EraseParity.lean | `Finset.card_erase_eq_ite` | A finite set is determined by the parity of its cardinality and all elements but one. Not found in Mathlib; a small Mathlib candidate. |
| `MeasureTheory.Current.integral_tilted_count_character`, `tsum_pair_mul_tsum_eq`, `tsum_pair_mul_tsum_le` | ForMathlib/Probability/Gibbs/RandomCurrentCorrelation.lean | `MeasureTheory.abs_integral_tilted_character_le`, the factorization of double currents | Correlations as ratios of current sums; the two claims behind the Duminil-Copin–Tassion differential inequality. Offer after the switching lemma. |
| `Ising.sum_cluster_mul_le`, `Ising.truncated_eq_add`, `Ising.sum_cluster_eq`, `Ising.character_current_flip` | ForMathlib/Probability/LatticeFieldTheory/IsingDifferentialInequality.lean, IsingCurrentCluster.lean | the two claims on double currents, `SimpleGraph.Reachable` | Finite-volume differential inequality of Duminil-Copin and Tassion on any finite graph. Offer after the random current files. |
| `Ising.concaveOn_magnetization`, `Ising.sum_mul_truncated_le` | ForMathlib/Probability/LatticeFieldTheory/IsingDifferentialInequality.lean | none found | Concavity of the magnetization in the field and the susceptibility bound, from GHS. |
| `SimpleGraph.integral_tilted_isingEnergy_induce_of_subset`, `SimpleGraph.integral_tilted_isingEnergy_induce_mono` | ForMathlib/Probability/Gibbs/IsingVolume.lean | `TauCeti.Potential.integral_gibbsDistribution_bot_mono_volume` | Free-boundary correlations increase with the volume on any graph. |
| `SimpleGraph.mul_one_sub_sq_le_mul_deriv_induce` | ForMathlib/Probability/LatticeFieldTheory/IsingSharpnessInequality.lean | none found | Duminil-Copin–Tassion Lemma 2.6 in a finite volume of any locally finite graph; the route to sharpness. |
| `SimpleGraph.ghs_inequality_isingEnergy`, `SimpleGraph.concaveOn_integral_spin_isingEnergy`, `SimpleGraph.mul_one_sub_sq_le_mul_deriv_isingEnergy` | ForMathlib/Probability/LatticeFieldTheory/IsingGraphInequalities.lean | `SimpleGraph.integral_tilted_isingEnergy_mul_integral_le` | Correlation inequalities for the Ising model on any finite graph in a nonnegative field. |
| `Ising.ghs_inequality` | ForMathlib/Probability/LatticeFieldTheory/IsingDifferentialInequality.lean | `TauCeti.LatticeFieldTheory.integral_prod_mul_integral_prod_le` (Griffiths II) | The GHS inequality for any finite ferromagnet with nonnegative fields. |
| `Ising.mul_one_sub_sq_le_mul_deriv`, `MeasureTheory.hasDerivAt_integral_tilted_linear_path` | ForMathlib/Probability/LatticeFieldTheory/IsingDifferentialInequality.lean, Probability/Gibbs/IBPLinear.lean | `MeasureTheory.hasFDerivAt_integral_tilted_linear` | The Duminil-Copin–Tassion differential inequality on any finite graph, and the derivative of a Gibbs average along a path of parameters. |
| `MeasureTheory.Current.tsum_current_mul_le_sum_boundary`, `integral_tilted_count_character_le_sum_boundary`, `SimpleGraph.integral_spin_mul_spin_le_sum_boundary_isingEnergy` | ForMathlib/Probability/Gibbs/RandomCurrent*.lean, LatticeFieldTheory/IsingGraphInequalities.lean | `switching_lemma` (`Ising/RandomCurrent/Switching.lean`) | The Simon–Lieb inequality with weights `J`. Tau Ceti has no form of it. |
| `SimpleGraph.Reachable.exists_adj_boundary` | ForMathlib/Combinatorics/SimpleGraph/FirstExit.lean | Mathlib `Walk.exists_boundary_dart` | The first edge leaving a set, with the walk before it inside the set. A Mathlib candidate. |
| `SimpleGraph.integral_spin_mul_spin_le_pow_induce` | ForMathlib/Probability/LatticeFieldTheory/IsingDecay.lean | `integral_spin_mul_spin_le_sum_boundary_isingEnergy` (above) | Exponential decay of Ising correlations from a finite set with small boundary flux, on any locally finite graph. Offer after Simon–Lieb. |
| `SimpleGraph.one_sub_sq_mul_log_le_sq` | ForMathlib/Probability/LatticeFieldTheory/IsingMagnetizationBound.lean | `TauCeti.isingCriticalBeta` (no lower bound for the magnetization) | Duminil-Copin–Tassion's magnetization lower bound on any countable graph of bounded degree. |
| `SimpleGraph.integral_tilted_isingEnergy_iso` | `LeanMachineLearning/ForMathlib/Probability/Gibbs/IsingEnergy.lean` | `SimpleGraph.isingEnergy_iso` (energy only) | Relabelling the Gibbs expectation along a graph isomorphism, for any fields, couplings and Banach-valued observable. |
| `integral_spin_le_sum_boundary_isingEnergy`, `sum_flux_map_iso`, `integral_spin_le_div_of_flux_lt_one`, `exists_lt_integral_spin_of_one_le_flux` | `…/LatticeFieldTheory/IsingGraphInequalities.lean`, `IsingSharpness.lean` | none found in Tau Ceti | Duminil-Copin–Tassion sharpness criterion on vertex-transitive graphs. |
| `TauCeti.exists_integral_spin_mul_spin_le_pow_of_lt_criticalBeta`, `TauCeti.exists_flux_lt_one_of_lt_criticalBeta` | `…/LatticeFieldTheory/IsingSharpnessLattice.lean` | `TauCeti.existsUnique_isIsingGibbs_of_tanh` (high temperature only) | Sharpness of the Ising phase transition on `ℤ^d`, up to `isingCriticalBeta`. |
| `MeasureTheory.integral_tilted_sub_le_log_integral_exp_sub` | `…/Moments/LogMeanExp/CGFConvex.lean` | none found | Gradient inequality for log-partition functions. |
| `Function.Even.not_differentiableAt_zero` | `…/Analysis/Calculus/EvenKink.lean` | none found | An even function with a linear lower bound at `0` has a kink. |
| `Matrix.norm_det_one_add_sub_le`, `Matrix.exists_tendsto_det_one_add` | `LeanMachineLearning/ForMathlib/LinearAlgebra/Matrix/DetOneAdd.lean` | trace-class ideal (`Analysis/OperatorIdeal`), no determinant | `ℓ¹` continuity of `det (1 + A)` and the determinant of `1 + K` for a summable infinite matrix. |
| `PowerSeries.det_coeffToeplitzRingHom`, `PowerSeries.det_toeplitz_factorized` | `LeanMachineLearning/ForMathlib/LinearAlgebra/Matrix/ToeplitzWienerHopf.lean` | `RingTheory/PowerSeries/Matrix/Toeplitz` | Determinant of `coeffToeplitzRingHom` and the finite Wiener–Hopf determinant identity. |
| `Complex.exists_tendsto_det_toeplitz_fourierCoeffOn` | `LeanMachineLearning/ForMathlib/Analysis/Fourier/ToeplitzHolomorphicSymbol.lean` | `Analysis/Fourier/Hardy/Widom`, `Analysis/OrthogonalPolynomials/UnitCircle/ToeplitzDeterminant` | Toeplitz determinants of a holomorphically factorized symbol converge. |
| `Matrix.tendsto_det_one_add_mul`, `Matrix.tendsto_det_one_add_tsum_mul_comm` | `LeanMachineLearning/ForMathlib/LinearAlgebra/Matrix/DetOneAdd.lean` | `LinearAlgebra/Matrix` (with `exists_tendsto_det_one_add`) | Multiplicativity and Sylvester identity for the determinant of `1 + K`, `K` summable. |
| the matrix entries of `∑ ψₙ Rⁿ`, `∑ φₙ Sⁿ` and `PowerSeries.tendsto_det_toeplitz_factorized_mul` | `LeanMachineLearning/ForMathlib/LinearAlgebra/Matrix/ToeplitzMultiplicative.lean` | `Analysis/Normed/Lp/Shift` | Triangular Toeplitz operators on `ℓ¹` as series in the shifts (the entry lemmas are private now). |
| `Complex.tendsto_det_toeplitz_fourierCoeffOn_exp` | `LeanMachineLearning/ForMathlib/Analysis/Fourier/StrongSzego.lean` | `Analysis/OrthogonalPolynomials/UnitCircle/ToeplitzDeterminant` (positive measures; no strong limit) | Szegő's strong limit theorem for holomorphically factorized symbols. |
| `Matrix.norm_det_one_add_sub_one_sub_trace_le` | `LeanMachineLearning/ForMathlib/LinearAlgebra/Matrix/DetOneAdd.lean` | `Analysis/Matrix/DeterminantBound` (first order only) | `det (1 + A) = 1 + tr A + O(‖A‖₁²)`, uniformly in the size. |
| `Module.End.wick` | `LeanMachineLearning/ForMathlib/LinearAlgebra/Matrix/Wick.lean` | `LinearAlgebra/Matrix/Pfaffian` (no Wick theorem) | Fermionic Wick theorem in any module over a commutative ring. |
| `TauCeti.tendsto_sInf_highField_partialSum`, `tsum_mul_natCast_div_succ_pow_le_sum_range` | `LeanMachineLearning/ForMathlib/Probability/LatticeFieldTheory/IsingCriticalSeries.lean` | none | The critical inverse temperature as the limit of roots of partial sums of the high-field coefficients. |
| `SimpleGraph.lebowitz_inequality_isingEnergy`, `SimpleGraph.sum_integral_spin_mul_spin_le_div_induce` | `LeanMachineLearning/ForMathlib/Probability/LatticeFieldTheory/IsingGraphInequalities.lean`, `IsingDecay.lean` | none | Lebowitz' inequality; bounded susceptibility from a finite set of small flux. |
| `MeasureTheory.integral_tilted_count_pin` | `LeanMachineLearning/ForMathlib/Probability/Gibbs/RandomCurrentCorrelation.lean` | none | A spin-flip invariant model is the model with one spin pinned. |
| `deriv_deriv_le_of_concaveOn_sub` | `LeanMachineLearning/ForMathlib/Analysis/Convex/DerivLimitSupremum.lean` | none | Concavity of `f - C x^2 / 2` bounds `f''`, without differentiability of `f`. |
| `TauCeti.isingCriticalBeta_two_le` | `LeanMachineLearning/ForMathlib/Probability/LatticeFieldTheory/IsingCriticalPointPlane.lean` | none | `beta_c(2) <= log(1 + sqrt 2)/2`. |
| `PowerSeries.aeval_iterate_derivative_ne_zero_of_natDegree_growth`, `MvPolynomial.aeval_add_sub_sum_pderiv_mem`, `Polynomial.exists_forall_le_natDegree_sum_mul_iterate_derivative` | `LeanMachineLearning/ForMathlib/RingTheory/PowerSeries/DifferentialTranscendence.lean` | `RingTheory/PowerSeries/DFinite` (no differential algebraicity) | A criterion for differential transcendence from convex degree growth, for `∂_t`, the Euler derivative or any coefficientwise operator with bounded degree drop, with a Taylor formula modulo the square of an ideal and the bounded degree drop of linear differential operators. |
| `Finset.pow_mul_card_pow_le_sum_card_exit_pow` | `LeanMachineLearning/ForMathlib/Combinatorics/LatticeIsoperimetry.lean` | `InformationTheory/LabelEntropy/Shearer` (provides Loomis-Whitney) | Edge isoperimetry of `Z^d` with the sharp constant: `(2d)^d |S|^(d-1) <= |boundary|^d`. |
| `LinearIndependent.ringHom_comp`, `AlgebraicIndependent.powerSeries_map` | `LeanMachineLearning/ForMathlib/RingTheory/AlgebraicIndependent/ChangeOfConstants.lean` | none | Linear independence of coordinate vectors, and algebraic independence of power series over the polynomials, survive an injective homomorphism of domains applied to the coefficients. |
| `PowerSeries.coeff_mem_of_mul_eq_X_mul_derivative` and companions | `LeanMachineLearning/ForMathlib/RingTheory/PowerSeries/FilteredLogDeriv.lean` | none | A filtration that adds up under products passes from a series to its logarithmic derivative, with the leading part. Gives degree and order bounds for free energies. |
| `PowerSeries.algebraicIndependent_iterate_derivative_of_transpose` | `LeanMachineLearning/ForMathlib/RingTheory/PowerSeries/Transpose.lean` | none | Exchanging the two variables of series with polynomial coefficients transfers differential transcendence. |
| `AlgebraicIndependent.smul_add_aeval_of_wellFounded` | `LeanMachineLearning/ForMathlib/RingTheory/AlgebraicIndependent/Triangular.lean` | `MvPolynomial.IsTriangular` (units only) | Extends the triangular independence theorem to nonzero leading coefficients over a domain. |
| `PowerSeries.algebraicIndependent_iterate_derivative_of_subst`, `AlgebraicIndependent.of_forall_mem_adjoin` | `LeanMachineLearning/ForMathlib/RingTheory/PowerSeries/SubstTranscendence.lean` | none | Differential transcendence survives an algebraic change of variable. |
| `AlgebraicIndependent.iterate_of_iterate_succ` | `LeanMachineLearning/ForMathlib/RingTheory/AlgebraicIndependent/Derivation.lean` | none | Independence of `Dx, …, Dʳx` gives that of `x, …, Dʳ⁻¹x`, for any derivation over a domain of characteristic zero. |
| `Submodule.sum_prod_sum_addChar_mul` | `LeanMachineLearning/ForMathlib/InformationTheory/WeightedMacWilliams.lean` | `Submodule.natCard_mul_weightEnumerator_euclideanDual` (equal weights) | MacWilliams with a weight on each coordinate, a short corollary of `Submodule.sum_sum_addChar_dotProduct_smul`; the weight enumerator identity could be derived from it. |
| `Matrix.trace_pow_fin_two_of_add_of_mul` | `LeanMachineLearning/ForMathlib/LinearAlgebra/Matrix/TracePowFinTwo.lean` | `Matrix.trace_pow_add_two_fin_two` (the recursion) | `tr Aⁿ = aⁿ + bⁿ` for a `2 × 2` matrix over a commutative ring, whenever `a + b = tr A` and `a b = det A`. |
| `Ising.sum_exp_chain`, `Ising.sum_spin_mul_spin_exp_chain_div`, `Ising.analyticOn_log_chainEigenvalue` | `LeanMachineLearning/ForMathlib/Probability/LatticeFieldTheory/IsingChain.lean` | `Examples/LatticeFieldTheory` (3-site chain); `Ising/OneDimension` (uniqueness) | The periodic chain of any length: partition function, free energy, analyticity, zero-field correlations. |
| `RandomCluster.sum_mul_prod_bond`, `RandomCluster.sum_two_point_mul_prod_bond` | `LeanMachineLearning/ForMathlib/Probability/RandomCluster/EdwardsSokal.lean` | `Graph.pottsPartition_eq_fkPartition` (partition function only) | The Edwards-Sokal expansion with any observable; Potts two-point functions as connection probabilities. |
| `TauCeti.isingCriticalBeta_eq_neg_log_one_sub_randomClusterCriticalPoint` | `LeanMachineLearning/ForMathlib/Probability/LatticeFieldTheory/IsingRandomCluster.lean` | none | `β_c = -log (1 - p_c) / 2` for `d ≥ 2`, with the ghost-vertex identity `RandomCluster.integral_spin_tilted_bonds`. |
| `RandomCluster.card_clusters_add_le`, `RandomCluster.fkg`, `RandomCluster.sum_weight_mul_div_le_of_le` | `LeanMachineLearning/ForMathlib/Probability/RandomCluster/FKG.lean` | `TauCeti.fkg_of_monotone` (used) | The number of clusters is supermodular; FKG and monotonicity in the bond weights for the random-cluster model with `q ≥ 1`. |
| `SimpleGraph.natCard_connectedComponent_eq_of_surjective` | `LeanMachineLearning/ForMathlib/Combinatorics/SimpleGraph/ConnectedFibers.lean` | none found | A surjection of vertex sets with connected fibres that preserves and lifts adjacency up to reachability preserves the number of connected components. |
| `TauCeti.measureReal_infinite_cluster_eq_wiredPercolationDensity`, `TauCeti.wiredMean_inter_wiredBonds_le` | `LeanMachineLearning/ForMathlib/Probability/LatticeFieldTheory/IsingRandomClusterInfinite.lean` | none found (percolation is Bernoulli only) | The wired random-cluster model with `q = 2` on `ℤ^d`: comparison of volumes, the infinite-volume measure from the plus state, and the percolation density. |
| `TauCeti.isingCriticalBeta_two_eq` | `LeanMachineLearning/ForMathlib/Probability/LatticeFieldTheory/IsingDualBox.lean` | `TauCeti.isingCriticalBeta`, `isingCriticalBeta_lt_top` | `β_c = log (1 + √2) / 2` on the square lattice (Kramers–Wannier, Onsager), from sharpness, duality and the surface-tension inequality |
| `Ising.sum_exp_seam_div_le_exp`, `MeasureTheory.abs_integral_tilted_character_cross_le` | `LeanMachineLearning/ForMathlib/Probability/Gibbs/{IsingSurfaceTension,GriffithsInequalities}.lean` | none | Lebowitz–Pfister surface-tension bound on any finite graph with a ghost; Ginibre's two-system inequality |
| `RandomCluster.integral_spin_mul_ghost_tilted_bonds` | `LeanMachineLearning/ForMathlib/Probability/RandomCluster/Ising.lean` | none | Gauge fixing of the ghost spin |
| `SimpleGraph.IsBlockMultiplicative`, `SimpleGraph.egf_connected_sum_eq_X_mul_exp` | `LeanMachineLearning/ForMathlib/Combinatorics/SimpleGraph/BlockMultiplicative.lean` | `TauCeti.egf_connectedGraphCount` (exponential formula only) | Husimi–Mayer relation between connected and two-connected graph sums, for any weight multiplicative over one-point joins |
| `Finset.noncommProd_smul` | `LeanMachineLearning/ForMathlib/Data/Finset/NoncommProdSmul.lean` | none found (Mathlib has the commutative `Finset.prod_smul`) | Scalars in a noncommutative product |
| `PowerSeries.isAlgebraic_derivative_of_eq_X_mul_exp`, `PowerSeries.algebraicIndependent_iterate_derivative_sub`, `SimpleGraph.sum_marked_gas_eq` | `LeanMachineLearning/ForMathlib/RingTheory/PowerSeries/InversionTranscendence.lean`, `.../SimpleGraph/MayerExpansion.lean` | none found | Closure of differential transcendence; marked cluster expansion |
| `GasRecursion.sum_powerset_biUnion`, `GasRecursion.sum_powerset_biUnion_root` | `LeanMachineLearning/ForMathlib/Combinatorics/SimpleGraph/GasRecursion.lean` | none found | Branching recursion of the partition polynomial of a gas with a pair weight |
| `SimpleGraph.clusterWeight_map` | `LeanMachineLearning/ForMathlib/Combinatorics/SimpleGraph/CayleyCluster.lean` | none found | Cluster sums commute with ring homomorphisms |
| `PowerSeries.algebraicIndependent_iterate_derivative_of_eq_X_mul_exp`, `PowerSeries.algebraicIndependent_iterate_derivative_rescale`, `Derivation.isAlgebraic_apply` | `LeanMachineLearning/ForMathlib/RingTheory/PowerSeries/InversionTranscendence.lean` | `PowerSeries.isAlgebraic_rescale`, `PowerSeries.IsDFinite.rescale` (algebraic and D-finite series only) | Differential transcendence under rescaling and through `F = X exp (Φ F)` |
| `SimpleGraph.X_mul_derivative_gas`, `SimpleGraph.sum_prod_one_add_eq_factorial_smul` | `LeanMachineLearning/ForMathlib/Combinatorics/SimpleGraph/MayerExpansion.lean` | none found | Cluster expansion of `z Z’ / Z` for a lattice gas on a finite set with any pair weight |
| `SimpleGraph.sum_eq_sum_finpartition`, `SimpleGraph.sum_prod_edgeSet_eq_prod_one_add`, `SimpleGraph.egf_mayer_eq_exp` | `LeanMachineLearning/ForMathlib/Combinatorics/SimpleGraph/MayerExpansion.lean` | `TauCeti.egf_connectedGraphCount` (counts only) | Weighted form: a graph as a partition with connected graphs, and the Mayer expansion of a finite gas with vertex activities |
| `SimpleGraph.clusterWeight`, `SimpleGraph.isBlockMultiplicative_clusterWeight` | `LeanMachineLearning/ForMathlib/Combinatorics/SimpleGraph/CayleyCluster.lean` | none found | Cluster sums of a translation-invariant pair weight on a group (Mayer): independent of the root and multiplicative over one-point joins |
| `Ising.tendsto_row_correlation`, `Ising.tendsto_det_mcCoyWu_symbol` | `LeanMachineLearning/ForMathlib/Probability/LatticeFieldTheory/IsingWidthLimit.lean` | none found | Row correlations of the square-lattice Ising cylinder at infinite width, and Yang's long-distance value `(1 - (sinh 2K₁ sinh 2K₂)⁻²) ^ (1/4)`. It rests on the fermion transfer-matrix files and `StrongSzego.lean` |
| `exp_log_sub_log_conj_div_two` (private) | same file | none found by Octo or LeanExplore | `exp ((log w - log w̄) / 2) = w / ‖w‖` in the right half plane; make public when a second file needs it |
| `SimpleGraph.integral_spin_mul_spin_le_mul_plus`, `SimpleGraph.integral_tilted_isingEnergy_le_plus` | `LeanMachineLearning/ForMathlib/Probability/Gibbs/IsingEnergy.lean` | none found by Octo or LeanExplore | In a ferromagnet, a pair correlation across two disjoint regions joined by no edge is at most the product of the two plus magnetizations (Griffiths 1967). |
| `TauCeti.rpow_le_sq_integral_spin_isPlusState` | `LeanMachineLearning/ForMathlib/Probability/LatticeFieldTheory/IsingYang.lean` | none found by Octo or LeanExplore | Yang's value bounds the squared spontaneous magnetization of the planar Ising model from below. |
| `Matrix.sum_mul_prod_mul_apply_eq_sum`, `Matrix.tendsto_sum_mul_sq_pow_mulVec_div` | `LeanMachineLearning/ForMathlib/LinearAlgebra/Matrix/TransferMatrix.lean`, `PerronGrowth.lean` | none found; Tau Ceti has the convergence of normalised powers (`Matrix.IsPrimitive.tendsto_inv_pow_smul_pow`) | Transfer-matrix chain with an observable at one site, and its limit as the chain grows. |
| `TauCeti.sq_integral_spin_isPlusState_eq` | `LeanMachineLearning/ForMathlib/Probability/LatticeFieldTheory/IsingYang.lean` | none found by Octo or LeanExplore | Yang's spontaneous magnetization of the square lattice for the plus state. |
| `TauCeti.tendsto_sub_integral_spin_mul_spin_of_differentiableAt` | `LeanMachineLearning/ForMathlib/Probability/LatticeFieldTheory/IsingFreePlus.lean` | none found | Lebowitz: free and plus pair correlations agree where the pressure is differentiable, in every dimension. |
| `SimpleGraph.sub_integral_spin_mul_spin_mul_prod_le_sum`, `SimpleGraph.abs_integral_tilted_isingEnergy_cross_le` | `LeanMachineLearning/ForMathlib/Probability/Gibbs/IsingFreePlus.lean`, `IsingEnergy.lean` | none found | Finite-volume form of Lebowitz's argument on any graph. |
| `SimpleGraph.integral_tilted_isingEnergy_indicator_eq_comap`, `SimpleGraph.integral_exp_isingEnergy_iso` | `LeanMachineLearning/ForMathlib/Probability/Gibbs/IsingEnergy.lean` | none found by Octo or LeanExplore | Ising averages depend only on the part of the graph where the couplings are; partition functions are invariant under graph isomorphisms. |
| `MeasureTheory.sq_integral_integral_mul_exp_neg_norm_sq_le` | `LeanMachineLearning/ForMathlib/Probability/LatticeFieldTheory/GaussianDomination.lean` | none found by LeanExplore or a search of the local tree | Reflection positivity of the Gaussian kernel, for any two measure spaces. |
| `SimpleGraph.integral_exp_neg_sum_norm_sq_le_of_bondReflection`, `TauCeti.integral_exp_neg_sum_norm_sq_torus_le` | `LeanMachineLearning/ForMathlib/Probability/LatticeFieldTheory/GaussianDomination.lean`, `TorusGaussianDomination.lean` | none found | Fröhlich–Simon–Spencer Gaussian domination, on any finite bond set with reflections and on the even torus. |
| `SimpleGraph.integral_sq_add_sq_le_of_addChar`, `SimpleGraph.hasSubgaussianMGF_sum_inner_of_bondReflection`, `TauCeti.integral_sq_add_sq_le_torus` | `LeanMachineLearning/ForMathlib/Probability/LatticeFieldTheory/InfraredBound.lean` | none found by Octo or LeanExplore; Tau Ceti has the Cayley adjacency eigenvectors (`adjMatrix_addCayley_mulVec_addChar_eq`) | The infrared bound, and Gaussian domination as sub-Gaussianity. |
| `sum_piFinset_Icc_inv_sum_sq_le`, `sum_inv_le_of_injOn_momenta` | `LeanMachineLearning/ForMathlib/Analysis/LatticeSum.lean` | none found; Mathlib's `ZLattice` bounds need `r < -d` | The inverse square summed over a cube of `ℤ^d`, `d ≥ 3`, is `O(R^(d-2))`. |
| `AddChar.sum_sum_sub_eq_sum_norm_sq_mul`, `AddChar.sum_norm_sq_sum_apply` | `LeanMachineLearning/ForMathlib/Probability/LatticeFieldTheory/IsingInfrared.lean` | none found; Tau Ceti has `AddChar.star_dotProduct_circulant_mulVec` and Plancherel over finite modules | Quadratic form of a translation-invariant kernel in Fourier variables; Parseval for indicators. Move next to the circulant file when offered. |
| `SimpleGraph.exists_induce_image_iso` | `LeanMachineLearning/ForMathlib/Combinatorics/SimpleGraph/InducedImage.lean` | Mathlib's `Iso.induce` needs an isomorphism of the whole graphs | Induced graphs along a map that is injective and adjacency-preserving on a finite set. |
| `TauCeti.integral_sq_sum_spin_criticalBeta_le` | `LeanMachineLearning/ForMathlib/Probability/LatticeFieldTheory/IsingCriticalDecay.lean` | none found; no roadmap target | Decay of the critical free two-point function on average, `d ≥ 3`. |
| `SimpleGraph.card_trifurcation_le`, `SimpleGraph.IsAcyclic.card_three_le_degree_le` | `LeanMachineLearning/ForMathlib/Combinatorics/SimpleGraph/Trifurcation.lean` | none found by Octo or grep | The counting step of Burton–Keane; a finite forest has no more branching vertices than leaves. |
| `TauCeti.measure_three_infinite_clusters_eq_zero` | `LeanMachineLearning/ForMathlib/Probability/Percolation/BurtonKeane.lean` | Tau Ceti's percolation files have no uniqueness result | Burton–Keane: invariant insertion-tolerant bond percolation on `ℤ^d` has no three infinite clusters. |
| `SimpleGraph.reachable_map_iff` | `LeanMachineLearning/ForMathlib/Combinatorics/SimpleGraph/InducedImage.lean` | none found by Octo, LeanExplore or grep | Reachability in the image of a graph under an embedding. A Mathlib candidate. |
| `TauCeti.eventually_real_reachable_outside_le` | `LeanMachineLearning/ForMathlib/Probability/Percolation/NoPercolation.lean` | none found; no roadmap target | Uniform absence of percolation from insertion tolerance, asymptotic invariance and vanishing average connections. |
| `TauCeti.IsPlusState.integral_spin_eq_zero_of_free_decay`, `TauCeti.existsUnique_isIsingGibbs_criticalBeta` | `LeanMachineLearning/ForMathlib/Probability/LatticeFieldTheory/IsingContinuity.lean` | newer Tau Ceti has the criterion `existsUnique_isIsingGibbs_iff_integral_spin_eq_zero`, not the critical result | Continuity of the magnetization for `d ≥ 3` (Aizenman, Duminil-Copin and Sidoravicius). Needs the double current and infrared bound first. |
| `TauCeti.continuousWithinAt_integral_spin_Ici` | `LeanMachineLearning/ForMathlib/Probability/LatticeFieldTheory/IsingContinuity.lean` | newer Tau Ceti has right-continuity in the field only (`plusState_magnetization_mono_continuousWithinAt`) | Right-continuity of the plus magnetization in `β`. |
| `SimpleGraph.continuous_integral_tilted_isingEnergy` | `LeanMachineLearning/ForMathlib/Probability/Gibbs/IsingEnergy.lean` | newer Tau Ceti has `continuous_integral_isingKernel_field` (fields, lattice kernel) | Continuity in any family of fields and couplings on a finite graph. |
| `MeasureTheory.analyticAt_integral_log` | `LeanMachineLearning/ForMathlib/Analysis/Complex/AnalyticIntegralLog.lean` | real-parameter corollary of `TauCeti.analyticOnNhd_integral_of_dominated`; a search of Mathlib and Tau Ceti found no such statement |
| `ZMod.card_filter_card_exit_eq_one`, `ZMod.four_mul_card_le_sq`, `ZMod.card_filter_card_eq_sq_div_four` | `LeanMachineLearning/ForMathlib/Data/ZMod/Perimeter.lean` | `Data/ZMod/Induction` (used here); `Grid.cIco` has cyclic arcs, no counting | Cyclic intervals as the sets with one exit, isoperimetry and the minimal sets of the periodic square lattice. |
| `SimpleGraph.sum_prod_isIndepSet_ne_zero`, `SimpleGraph.norm_sum_prod_isIndepSet_sub_le` | `LeanMachineLearning/ForMathlib/Combinatorics/SimpleGraph/IndependencePolynomial.lean` | none found (Mathlib, Tau Ceti) | Dobrushin's zero-free polydisc for the independence polynomial of a locally finite graph; the base of cluster expansions and of the local lemma. |
| `Finset.sum_prod_even_eq_sum_prod_isIndepSet`, `Finset.norm_sum_prod_even_bounds` | `LeanMachineLearning/ForMathlib/Combinatorics/ParityCheckGas.lean` | none found (Mathlib, Tau Ceti) | Contour (polymer) representation of the weight enumerator of a binary parity-check code, and volume-uniform zero-free bounds for low density checks. |
| `SimpleGraph.sum_prod_edgeBoundary_eq_sum_even`, `TauCeti.norm_sum_prod_boundary_bounds` | `LeanMachineLearning/ForMathlib/Probability/LatticeFieldTheory/{Peierls,BoxContours}.lean` | none found (Mathlib, Tau Ceti) | Low temperature contour representation with plus boundary, and the zero-free region for complex bond-dependent couplings. |
| `Complex.analyticAt_of_exp_comp_eventuallyEq`, `Complex.exists_analyticOnNhd_eqOn_exp_comp` | `LeanMachineLearning/ForMathlib/Analysis/Complex/AnalyticLog.lean` | one variable only: `TauCeti.differentiableAt_of_continuousOn_exp_comp`, `TauCeti.exists_differentiableOn_eqOn_exp_comp` | Analytic logarithms on any complex normed space; it would replace the one variable upgrade in `BranchLogRoot.lean`. |
| `Complex.exists_analyticOnNhd_tendstoLocallyUniformlyOn_polydisc`, `Complex.tendstoLocallyUniformlyOn_ball_of_norm_le` | `LeanMachineLearning/ForMathlib/Analysis/Complex/VitaliPolydisc.lean` | one variable only: `TauCeti.vitali` | Vitali in several complex variables, from data at positive real points. |
| `SimpleGraph.pow_sum_prod_edgeBoundary_le` | `LeanMachineLearning/ForMathlib/Probability/LatticeFieldTheory/Peierls.lean` | Gluing inequality: plus boundary partition functions are supermultiplicative over disjoint copies, for nonnegative weights in an ordered semiring. |
| `Complex.norm_le_of_re_le_on_ball`, `Complex.exists_analyticOnNhd_tendstoLocallyUniformlyOn_of_re_le` | `LeanMachineLearning/ForMathlib/Analysis/Complex/VitaliPolydisc.lean` | Borel-Caratheodory along complex lines; convergence of holomorphic logarithms from real parts bounded above and positive real points. |
| `Complex.im_eq_zero_of_exp_eq_ofReal` | `LeanMachineLearning/ForMathlib/Analysis/Complex/AnalyticLog.lean` | A continuous logarithm of a positive function on a preconnected set, real at one point, is real. |
| `TendstoLocallyUniformlyOn.tendsto_mvTaylorCoeff`, `TauCeti.coeff_mul_eq_mvTaylorCoeff`, `TauCeti.coeff_log_subst_eq_mvTaylorCoeff` | `LeanMachineLearning/ForMathlib/Analysis/Complex/PolydiscTaylor.lean` | Several variable Taylor coefficients: convergence under locally uniform limits, products, polynomials and analytic logarithms as formal power series. Extends Tau Ceti's `mvTaylorCoeff`. |
| `exists_tendsto_div_pow_of_pow_mul_le` | `LeanMachineLearning/ForMathlib/Analysis/NearlyAdditive.lean` | One sided Fekete lemma for cubes in dimension `d`. |
| `MvPowerSeries.coeff_log_subst_eval_one` | `LeanMachineLearning/ForMathlib/RingTheory/PowerSeries/LogEvalOne.lean` | Removing a grading from a formal logarithm, as in cluster expansions. |
| `Polynomial.tendsto_coeff_of_tendsto_eval_of_infinite` | `LeanMachineLearning/ForMathlib/Topology/Algebra/Polynomial/ConvergenceOn.lean` | Generalizes `TauCeti.tendsto_coeff_of_tendsto_eval`: convergence on an infinite set suffices. |
| `MvPowerSeries.coeff_log_subst_sum_sub_one`, `PowerSeries.natCast_mul_coeff_logOf_of_mul_eq_X_mul_derivative` | `LeanMachineLearning/ForMathlib/RingTheory/PowerSeries/LogEvalOne.lean` | Logarithm of a partition function from its grading by cluster size; `t F'/F` against `log F`. Complements Tau Ceti's exponential formula over set partitions. |
| `PowerSeries.algebraicIndependent_of_sum_coeff_notMem_closure`, `RatFunc.algebraicIndependent_of_forall_exists_pole` | `LeanMachineLearning/ForMathlib/RingTheory/PowerSeries/PoleTranscendence.lean` | Differential transcendence from new coefficients or new poles; Tau Ceti has `regularSubring` but no independence criterion on top of it. |
| `PowerSeries.coeff_aeval_mem_subring` | same file | Subrings are preserved by polynomial substitution in power series. |
| `Finset.weakOrderSum_univ_eq_prod` | `LeanMachineLearning/ForMathlib/Combinatorics/TreeWeakOrder.lean` | Product formula for P-partitions of tree posets; Tau Ceti's `PPartition` library has only the sum over linear extensions. |
| `exists_sub_eq_of_card_add_one` | `LeanMachineLearning/ForMathlib/Combinatorics/OddTreeAmplitude.lean` | A connected directed graph with one arc less than vertices realizes every system of differences (vanishing first cohomology of a tree), stated without a graph structure. |
| `SimpleGraph.IsTree.sum_card_branch_add_one`, `SimpleGraph.IsTree.card_branch_add_card_branch` | `LeanMachineLearning/ForMathlib/Combinatorics/SimpleGraph/Branch.lean` | Branch sizes at a vertex and across an edge; compare with Tau Ceti's `SimpleGraph.edgeSide`. |
| `SimpleGraph.IsTree.treeAmplitude_eq_prod` | `LeanMachineLearning/ForMathlib/Combinatorics/OddTreeAmplitude.lean` | Li–Li–Qi–Sun Lemma A.6; an application of the tree poset product formula. |
| `Matrix.trace_list_ofFn_prod` (Tau Ceti) | `TauCeti/Analysis/Matrix/Z2Transfer.lean` | Its one-dimensional Ising computations can be stated through the site-dependent trace identity, as LML's `IsingChain.lean` does. |
| `Matrix.exists_isIdempotentElem_of_map_eq_single`, `Matrix.exists_pow_apply_sub_mem_pow` | `LeanMachineLearning/ForMathlib/LinearAlgebra/Matrix/DominantEigenvalue.lean` | Lifting a simple eigenvalue and its projector over a Henselian pair. Tau Ceti lifts idempotents (`IsAdicComplete.exists_isIdempotentElem_sub_mem`) but not ones commuting with a given matrix. |
| `Finset.sum_neg_one_pow_card_mul_card_translates` | `LeanMachineLearning/ForMathlib/Combinatorics/BoxTranslates.lean` | The alternating difference over shrunk boxes counts each translation class once, in `ℤ ^ ι`. |
| `MvPowerSeries.killCompl_logOf`, `MvPowerSeries.coeff_logOf_rename_mul_rename_eq_zero` | `LeanMachineLearning/ForMathlib/RingTheory/MvPowerSeries/LogSupport.lean` | Belong next to `logOf_subst` and `logOf_mul` in `TauCeti/RingTheory/MvPowerSeries/Log.lean`. |
| `MvPowerSeries.coeff_logOf_eq_of_sub_mem_pow` | `LeanMachineLearning/ForMathlib/RingTheory/MvPowerSeries/LogPowApply.lean` | Continuity of the logarithm for the adic topology; belongs next to `MvPowerSeries.logOf`. |
| `Matrix.pow_convolution_apply` | `LeanMachineLearning/ForMathlib/LinearAlgebra/Matrix/ConvolutionPow.lean` | Path expansion for weighted convolution matrices; complements `Matrix.list_ofFn_prod_apply`. |
| `AddSubgroup.existsUnique_of_linear_approx`, `IsNilpotent.existsUnique_exp_conj_mem` | `LeanMachineLearning/ForMathlib/Algebra/BlockDiagonalization.lean` | Degree by degree solution in a filtered group, and unique block diagonalization by `exp S` in a nilpotently filtered algebra. Companion to `TauCeti.existsUnique_formalBlockSplitting`. |
| `Matrix.existsUnique_exp_conj_charge`, `Matrix.exp_conj_charge_kronecker` | `LeanMachineLearning/ForMathlib/Algebra/MatrixBlockDiagonalization.lean` | Block diagonalization of a perturbed diagonal matrix over a nilpotent ideal, and its compatibility with tensor products. |
| `Matrix.log_kronecker` | `LeanMachineLearning/ForMathlib/Algebra/NormalFormGenerator.lean` | Missing next to `TauCeti/RingTheory/Nilpotent/Log.lean`: the logarithm of a tensor product. |
| `Finset.sum_filter_prod_eq_of_injective`, `Matrix.reindex_exp_conj_charge` | `LeanMachineLearning/ForMathlib/Algebra/ConvolutionConnectedSupport.lean` | Sums over sets of bonds only see the bonds with nonzero weight; transport of `exp`/`log` conjugations along a reindexing. |
| `Matrix.weight_eq_of_coeff_exp_conj_convolution_ne_zero` | `LeanMachineLearning/ForMathlib/Algebra/ConvolutionBoundaryGrading.lean` | Reading a grading off a uniquely determined object through the group algebra, without characters. |
| `Finsupp.hammingNorm_weight_boundary_le_degree_add_one` | `LeanMachineLearning/ForMathlib/Combinatorics/SimpleGraph/ConnectedDegree.lean` | The `ZMod 2` boundary of an unsplittable edge multiset has weight at most its size plus one. |
| `Matrix.apply_eq_weakOrderSum_of_mul_eq_mul` | `LeanMachineLearning/ForMathlib/Algebra/ConvolutionMinimalTransition.lean` | Transition amplitude of a block diagonalized convolution matrix over variables with vanishing squares. |
| `Matrix.exists_exp_conj_apply_eq_weakOrderSum` and its private helpers | `LeanMachineLearning/ForMathlib/Algebra/ConvolutionTreeNormalForm.lean` | Candidate once a second caller exists: the quotient by the squares of the variables. |
| `Matrix.eigenvalue_sub_second_order_mem_pow` | `LeanMachineLearning/ForMathlib/LinearAlgebra/Matrix/EigenvaluePerturbation.lean` | Second order perturbation theory of an eigenvalue over any commutative ring, modulo powers of an ideal; no topology. |
| `Matrix.subalgebraOfSubmodules` with `exp`, `log` and block diagonality | `LeanMachineLearning/ForMathlib/LinearAlgebra/Matrix/SubmoduleFamily.lean` | Matrices filtered or graded by a multiplicative family of submodules; next to `Ideal.matrix`, which takes one ideal. Three uses in LML. |
| `Matrix.exp_apply_sub_apply_mem_pow`, `Matrix.log_apply_mem`, `Matrix.exp_apply_sub_one_apply_mem` | `ForMathlib/LinearAlgebra/Matrix/SubmoduleFamily.lean`, `ForMathlib/Algebra/NormalFormGenerator.lean` | Nilpotent `exp` and `log` of matrices modulo powers of an ideal; next to Tau Ceti's `RingTheory/Nilpotent/Log`. |
| `Matrix.eigenvalue_sub_mem_pow_of_isUnit`, `Matrix.exists_mulVec_eq_smul_of_isUnit_sub` | `ForMathlib/LinearAlgebra/Matrix/EigenvaluePerturbation.lean`, `ForMathlib/Algebra/NormalFormGenerator.lean` | Existence and uniqueness of the eigenpair near a simple diagonal entry over a ring with a nilpotent ideal. |
| `TauCeti.RationalSpecialization.exists_mul_eq_of_regularEval_eq_zero`, `…exists_eq_mul_coeff_logOf` | `ForMathlib/FieldTheory/RatFuncSimpleRoot.lean` | Division by a polynomial with a simple root among regular functions; a first simple pole passes to the logarithm. Belongs next to `ker_regularEval`. |
| `MvPowerSeries.coeff_logOf_eq_add_coeff_sub`, `MvPowerSeries.exists_coeff_logOf_eq_add` | `ForMathlib/RingTheory/MvPowerSeries/CurryLog.lean` | The logarithm in the lowest degree of a difference. Belongs next to `coeff_logOf_eq_coeff` in `TauCeti/RingTheory/MvPowerSeries/Log.lean`. |
| `MvPowerSeries.curryRingHom`, `MvPowerSeries.coeff_coeff_logOf_curry` | `ForMathlib/RingTheory/MvPowerSeries/CurryLog.lean` | Separating one variable, as a ring map, and its compatibility with `logOf`. |
| `hammingNorm_sum_pi_single`, `sum_pi_single_apply_ne_zero_iff` | `ForMathlib/InformationTheory/HammingSingle.lean` | Support and Hamming norm of a sum of `Pi.single` at distinct points. |
| `Matrix.eigenvalue_eq_of_sub_diagonal_mem` | `ForMathlib/LinearAlgebra/Matrix/EigenvaluePerturbation.lean` | Uniqueness of the eigenvalue near a simple diagonal entry over a ring with a nilpotent ideal. |
| `Finsupp.eq_one_of_hammingNorm_weight_boundary_eq` | `ForMathlib/Combinatorics/SimpleGraph/ConnectedDegree.lean` | A connected multigraph with `degree + 1` odd vertices is a spanning tree; a graph theory lemma with no model in it. |
| `IsPrimitiveRoot.isUnit_pow_sub_pow` | `ForMathlib/RingTheory/PrimitiveRootPow.lean` | Powers of a primitive root with exponents different modulo its order differ by a unit; small, general, used three times. |
| `Matrix.transpose_convolution`, `Matrix.weight_mul_normalForm_symm` | `ForMathlib/Algebra/ConvolutionBlockDiagonalization.lean`, `ForMathlib/Algebra/NormalFormGenerator.lean` | Symmetry of convolution matrices over elementary abelian 2-groups, and of their resonant normal form up to the weights. |
| `Finsupp.injOn_sum_boundary_powerset`, `Finsupp.ne_of_injOn_sum_boundary` | `ForMathlib/Combinatorics/SimpleGraph/ConnectedDegree.lean` | The boundary map modulo two of a tree of bonds is injective: the cycle space of a forest is zero, stated for multigraphs given by end maps. |
| `hammingNorm_extend_zero`, `sum_pi_single_apply_ne_zero_iff` | `ForMathlib/InformationTheory/HammingSingle.lean` | Hamming norm of an extension by zero and of a sum of single values; general, next to Mathlib `hammingNorm_comp`. |
| `IntermediateField.algebraicIndependent_jets_of_mem_adjoin`, `card_le_of_isAlgebraic_adjoin` | `ForMathlib/FieldTheory/DifferentialJets.lean` | Independence of jets passes to differential extensions (Ritt; Li, Li, Qi and Sun, Lemma 2.3); general differential algebra. |
| `Derivation.exists_commute_extension`, `Derivation.algebraMap_mem_range_of_isFractionRing`, `Derivation.exists_int_coe_eq` | `ForMathlib/RingTheory/PowerSeries/DifferentialJets.lean` | Commuting derivations stay commuting on a localization; belongs next to Tau Ceti `Derivation.extendOfIsLocalization`. |
| `PowerSeries.mapCoeffsPowerSeries_exp_subst` | `ForMathlib/RingTheory/PowerSeries/DifferentialJets.lean` | Chain rule for the exponential under a coefficientwise derivation; extends Tau Ceti `mapCoeffsPowerSeries_rescale_exp`. |
| `TauCeti.Probability.measureReal_minimalStretch_le_sqrt_sub_sqrt_sub_le` | `ForMathlib/Probability/RandomMatrix/GaussianMinimalStretch.lean` | Lower tail of the smallest singular value of a Gaussian matrix (Davidson and Szarek, Theorem II.13); belongs next to `Ginibre/LeastSingularValue`, stated for every deviation level `t ≥ 0`. |
| `Matrix.det_eq_sum_matchings`, `Equiv.Perm.sum_matchings_prod_add`, `Equiv.Perm.natCast_card_matchings_fibers` | `ForMathlib/LinearAlgebra/Matrix/CharTwoMatching.lean` | Matching sums in characteristic two (Pfaffians without signs); Tau Ceti has no Pfaffian. |
| `Matrix.det_halfEdge_eq_sum_even`, `Matrix.pow_mul_sum_even_eq_det_vertex` | `ForMathlib/Combinatorics/EvenSubgraphDeterminant.lean` | The even subgraph polynomial of a multigraph modulo two is the Ihara–Bass determinant; pure graph theory. |
| `PowerSeries.linearIndependent_map_of_free`, `PowerSeries.linearIndependent_of_linearIndependent_map` | `ForMathlib/RingTheory/PowerSeries/LinearIndependent.lean` | Linear independence of series over polynomials under free extensions and from the residue field; general commutative algebra. |
| `Matrix.derivative_det_one_sub_X_smul` | `ForMathlib/LinearAlgebra/Matrix/DetOneSubXSmul.lean` | Newton's identity over any commutative ring, two lines from `Derivation.leibniz_det`; belongs next to it. |
| `Matrix.trace_of_card_step_pow` | `ForMathlib/Combinatorics/CayleyWalks.lean` | Traces of powers of Cayley adjacency matrices count closed words. |
| `PowerSeries.X_pow_dvd_sub_of_derivative_eq_mul`, `PowerSeries.X_pow_dvd_sub_of_pow`, `PowerSeries.exists_X_pow_dvd_map_sub_of_pow`, `PowerSeries.exists_sq_eq_of_derivative_eq_zero` | `ForMathlib/RingTheory/PowerSeries/Truncation.lean` | Identities of power series up to a given order; general. |
| `PowerSeries.card_le_of_linearIndependent_hasseDeriv_map` | `ForMathlib/RingTheory/PowerSeries/HasseDerivReduction.lean` | A criterion modulo `p` for non D-finiteness; belongs next to `RingTheory/PowerSeries/DFinite`. |
| `PowerSeries.linearIndependent_map_of_free` | `ForMathlib/RingTheory/PowerSeries/LinearIndependent.lean` | Generalizes `PowerSeries.exists_equation_of_equation_map` from derivatives to any family and from fields to free extensions. |
| `Ising.exists_torus_free_energy` | `ForMathlib/Probability/LatticeFieldTheory/IsingEvenSubgraphCluster.lean` | The high temperature series of the free energy per site exists with integer coefficients, in every dimension. |
| `Matrix.det_halfEdge_eq_sum_prod` | `ForMathlib/Combinatorics/EvenSubgraphDeterminant.lean` | The weighted even subgraph polynomial of a finite multigraph is a determinant in characteristic two. |
| `IsSeparable.of_derivation`, `LaurentSeries.isSeparable_of_isAlgebraic` | `ForMathlib/FieldTheory/SeparableOfDerivation.lean` | Positive characteristic companion of `PowerSeries.exists_aeval_eq_zero_aeval_derivative_ne_zero_of_isAlgebraic` (`RingTheory/PowerSeries/Eisenstein`), which assumes characteristic zero. |
| `PowerSeries.transcendental_finitelyManyDenominators_of_derivative_eq_mul` | `ForMathlib/RingTheory/PowerSeries/LogTranscendental.lean` | The logarithm of an integer power series other than `1` is transcendental over the series with finitely many denominator primes, hence over `ℚ(X)`. |
| `PowerSeries.mem_finitelyManyDenominators_of_isAlgebraic`, `PowerSeries.coeff_mem_of_aeval_eq_zero` | `ForMathlib/RingTheory/PowerSeries/AlgebraicCoeff.lean` | Eisenstein's theorem with power series coefficients in place of polynomials: the recursion for a simple root over any subring of any field. Generalizes the integrality results of `RingTheory/PowerSeries/Eisenstein`. |
| `Polynomial.exists_eval₂_eq_zero_and_derivative_eval₂_ne_zero` | `ForMathlib/RingTheory/PowerSeries/AlgebraicCoeff.lean` | In characteristic zero a root is a simple root of some polynomial, over any domain and any injective ring map. In that characteristic it is more general than `PowerSeries.exists_aeval_eq_zero_aeval_derivative_ne_zero_of_isAlgebraic`, which also covers positive characteristic. Belongs in a file about polynomials. |
| `LaurentSeries.exists_eval_eq_zero_of_coeff_mem_closure` | `ForMathlib/RingTheory/PowerSeries/ConstantExtension.lean` | Descent of a polynomial relation from the compositum with a field of constants. Companion of `HahnSeries.exists_mul_eval₂_C_eq_eval₂_C_of_mapRingHom` (`RingTheory/HahnSeries/Map`), which descends relations with constant coefficients; belongs next to it. |
| `Algebra.trdeg_adjoin_insert` | `ForMathlib/RingTheory/PowerSeries/AdjoinTranscendental.lean` | Adjoining a transcendental element raises the transcendence degree by one. A Mathlib statement; not found there. |
| `TauCeti.isingCriticalBeta_le_lintegral`, `TauCeti.inv_two_mul_le_isingCriticalBeta` | `ForMathlib/Probability/LatticeFieldTheory/IsingCriticalBounds.lean` | Explicit bounds for `TauCeti.isingCriticalBeta`: the infrared upper bound and `1/(2d)` from below. |
| `StrictMonoOn.exists_continuous_rightInverse_Icc` | `ForMathlib/Topology/StrictMonoInverse.lean` | A continuous strictly increasing function on a segment has a globally continuous right inverse; order topology only. |
| `Matrix.PosDef.diag_smul_sub_vecMulVec_posSemidef` | `ForMathlib/LinearAlgebra/Matrix/PosSemidef.lean` | `Gᵢᵢ G - gᵢ gᵢᴴ ≥ 0` over `RCLike`, the matrix form of Cauchy–Schwarz for a column. |
| `MeasureTheory.integral_rpow_div_one_add_rpow` | `ForMathlib/MeasureTheory/Integral/PowerLawSpectrum.lean` | `∫₀^∞ x^q/(1+x^p) = (π/p)/sin(π(q+1)/p)`; short proof by Tonelli and the reflection formula. |

## Analytic tools behind the arithmetic algebraization criterion (2027-01-01)

Proved in `LeanMachineLearning/ForMathlib/Analysis/Complex/`; each is independent of the Ising model.

- `Complex.exists_forall_norm_le_of_norm_prod_le` (`TwoConstants`): if a product of functions bounded by `1` is small
  on a circle, one factor is small on the half disk.
- `Polynomial.IsSeparableFamily` (`RootBranches`): holomorphic root branches of a separable family, and transfer of
  smallness over a connected component of the root space. Tau Ceti's `SimpleRoots.Covering` is what it rests on.
- `TauCeti.RiemannSurface.MeromorphicFunction.{poles, regularOn, evalRegular, exists_isClosed_countable_poles}`
  (`MeromorphicRelation`): joint evaluation of finitely many meromorphic functions off their poles, and `CharZero`.
- `Complex.natCast_le_analyticOrderAt_of_norm_le_pow` (`RootBranches`): a converse to Tau Ceti's Schwarz lemma at
  higher order.
- `Complex.norm_iteratedDeriv_div_factorial_le_of_re_le` (`LogCoeffBound`): all Taylor coefficients from a bound on
  the real part, combining Borel–Carathéodory with Cauchy's estimate.
- `PowerSeries.norm_coeff_le_of_zero_free_pow` (`LogCoeffBound`): radius of convergence of a free energy from zero
  free finite volume polynomials.

| `AntitoneOn.tendsto_of_tendsto_comp` | `ForMathlib/Topology/Order/ParametricRoot.lean` | `f (g i) → f c` gives `g i → c` for a decreasing `f` taking the value `f c` once; linear orders, no continuity. |
| `AntitoneOn.sum_div_mem_Icc_integral` | `ForMathlib/Analysis/RiemannSumAntitone.lean` | Right Riemann sum on `[0, 1]` of an antitone function, with error `(f 0 - f 1) / n`. |

## Closed walk counts (2027-01-01)

- `Nat.card_words_sum_eq_sumElim` (`ForMathlib/Combinatorics/ClosedWalkCount.lean`): the number of words with a
  prescribed sum for steps on `α ⊕ β` in `G × H` is the binomial convolution of the two numbers; any additive
  commutative monoids. Gives the closed walks of `ℤ^2`, `ℤ^3`.
- `Nat.sum_choose_sq_mul_centralBinom_recurrence`: the Apéry-like recurrence of case C of Zagier's list.

## Resolvents of positive semidefinite matrices (2027-01-01)

- `Matrix.PosSemidef.abs_ridge_bias_sub_le` (`ForMathlib/LinearAlgebra/Matrix/RidgeResolvent.lean`):
  Lipschitz dependence of the ridge bias `|κ (M + κ)⁻¹ θ|²` on the penalty, dimension free.
- `ProbabilityTheory.measureReal_le_abs_quadForm_sub_trace`
  (`ForMathlib/Probability/RandomMatrix/OrthogonalInvariance.lean`): Chebyshev bound for `wᵀ B w / d`
  around `tr B / d` at a standard Gaussian vector, with constant `2 ‖B‖² / (d δ²)`.
## Level-raised E2 combinations (2027-01-01)

`EisensteinSeries.exists_modularForm_sum_divisors_correctedE2`: every `sum_{t | N} w t (E2 - t E2(t .))` is a weight two
form on `Gamma0 N`, with its Fourier expansion. It belongs next to `correctedE2`, and `oddSigmaForm` is the case
`N = 4`.

## Laplace's method with concave exponents (2027-01-01)

- `ConcaveOn.sub_le_of_sphere`, `MeasureTheory.integrable_exp_neg_norm_sub`,
  `MeasureTheory.tendsto_integral_tilted_mul_of_concaveOn`
  (`ForMathlib/MeasureTheory/Measure/TiltedLaplaceConcave.lean`): the last belongs near
  `TauCeti/MeasureTheory/Measure/Tilted.lean`.

## Lattice graph translations (2027-01-01)

`TauCeti.latticeGraph` has no lemma for the neighbour set of a translate (`N(v + u) = N(v) + u`) and no bundled
translation isomorphism of induced finite volumes. Both are reproved in several LML Ising files.

## Logarithm of a gamma variable (2027-01-01)

- `ProbabilityTheory.map_log_gammaMeasure` (`ForMathlib/Probability/Distributions/GammaProductTilt.lean`):
  `(gammaMeasure a r).map log` has density `r ^ a / Γ a * exp (a t - r exp t)`, for all `a r`.
  Belongs in `TauCeti/Probability/Distributions/Gamma/`.

## Plus states on locally finite graphs (LML, 1 January 2027)

`TauCeti.exists_isPlusState` is for the lattice with equal couplings. The same argument (antitone correlations plus
`exists_tendsto_iff_forall_exists_tendsto_cylinder`) works on any countable locally finite graph with nonnegative
site and bond dependent fields and couplings: LML `SimpleGraph.exists_tendsto_plusMeasure` and
`SimpleGraph.integral_character_plus_anti`. A gauge covariance lemma (`SimpleGraph.integral_tilted_isingEnergy_gauge`)
transfers results to antiferromagnets on bipartite graphs.


## Chi-squared average as a gamma law (2027-01-01)

- The average `χ²_m / m`, that is `‖g‖² / m` for `g` standard Gaussian in `ℝ^m`, has law
  `gammaMeasure (m / 2) (m / 2)`. A one-line statement next to `map_sum_sq_pi_gaussianReal` would
  save composing it with `gammaMeasure_map_const_mul`.

## From every deterministic sequence to a random environment (2027-01-01)

`MeasureTheory.tendsto_lintegral_of_forall_seq`
(`LeanMachineLearning/ForMathlib/MeasureTheory/Integral/UniformSequence.lean`): if `f k ≤ C`, the good
sets `G k` have probability tending to one and `f k (x k) → 0` for every eventually good sequence,
then `∫⁻ f k → 0`, with spaces depending on `k` and no measurability. Useful for any conditional
limit theorem in random matrix theory or high-dimensional statistics. Checked only against the LML
tree; search Tau Ceti again before proposing it.

## Bounds for `M (M + t)⁻¹`, `M ≥ 0` (2027-01-01)

In `LeanMachineLearning/ForMathlib/LinearAlgebra/Matrix/RidgeResolvent.lean`:
`Matrix.PosSemidef.norm_mul_inv_add_smul_one_le_one` (`‖M (M + t)⁻¹‖ ≤ 1`) and
`norm_mul_inv_add_smul_one_sub_le` (Lipschitz in `(M, t)` for `t ≥ λ`). Both are model-independent.
A local grep of Tau Ceti's `Analysis/Matrix` found no counterpart; LeanExplore was down, so search
again before proposing.

## Ising critical point and lattice walks (2027-01-01)

- `TauCeti.le_isingCriticalBeta` (Tau Ceti `Probability/Gibbs/Ising/CriticalBeta.lean`) asks
  `2 d tanh β < 1`. LML proves `β ≤ β_c(d)` from `(2 d - 1) tanh β ≤ 1`
  (`TauCeti.le_isingCriticalBeta_of_mul_tanh_le_one`), through Fisher's non-backtracking bound on any
  finite graph (`ForMathlib/Probability/LatticeFieldTheory/IsingFisher.lean`).
- `integral_sum_exp_pow` (`ForMathlib/Analysis/Fourier/TorusWalkMoments.lean`): the moments of the
  characteristic polynomial of any finite step set in `ℤ^ι` count closed walks. A local grep found no
  counterpart in Tau Ceti; search again before proposing it.
- `ConvexOn.integral_sqrt_smul_pi_rademacherMeasure_le_integral_gaussian`
  (`ForMathlib/Probability/Moments/RademacherGaussian.lean`): `𝔼 F(√(2/π) ε) ≤ 𝔼 F(g)` for every
  convex `F`, random signs `ε` and standard Gaussians `g`. Tau Ceti has both product laws; search for
  this comparison before proposing it.
- `MeasureTheory.exists_integral_log_sum_exp_add_le`
  (`ForMathlib/Analysis/SpecialFunctions/LogSumExpMax.lean`): if the average over `t` of
  `exp (g t a)` is at most `C` for every `a`, then some `g t` increases `𝔼 log ∑ₐ exp (H a)` by at
  most `log C`. Octo finds no counterpart in Mathlib or LML (2 January 2027).
- `ProbabilityTheory.exp_half_norm_sq_le_four_mul_integral_indicator`
  (`ForMathlib/Probability/Distributions/Gaussian/StandardVector/SquareLinearizationBall.lean`): the
  identity `exp (‖u‖² / 2) = 𝔼 exp ⟪u, z⟫` for a standard Gaussian vector `z`, as an inequality with
  `z` restricted to a box and a ball.
- `MeasureTheory.eq_of_tendsto_integral_norm_sub`
  (`ForMathlib/MeasureTheory/Integral/MeanSquareConvergence.lean`): limits in mean are unique, also
  for random variables on varying probability spaces.
- `IsCompact.exists_mem_Ioo_forall_lt` is already in Tau Ceti. It gives a uniform gap below a value
  that a continuous function does not reach on a compact set; `exists_pos_forall_le_sub_of_isCompact`
  in LML now follows from it. The form with a unique maximizer and a neighbourhood could be added
  next to it.

## Gaussian vectors, maxima and one-dimensional comparison (2027-01-02)

- `ProbabilityTheory.measurePreserving_ofLp_stdGaussian_pi`
  (`ForMathlib/Probability/Distributions/Gaussian/MaxNormSignedSum.lean`): the coordinates of a
  standard Gaussian vector in an `ℓ²` sum of Euclidean spaces are independent standard Gaussian
  vectors. Tau Ceti has `measurePreserving_ofLp_stdGaussian` for real coordinates; this contains it.
- `MeasureTheory.integral_max_add_le_integral_max_prod`
  (`ForMathlib/Analysis/SpecialFunctions/LogSumExpMax.lean`): adding an independent family with a
  common mean `c` increases the mean of the maximum by at least `c`.
- `Real.mul_integral_inv_sub_mul`
  (`ForMathlib/Analysis/SpecialFunctions/LogKernelIntegral.lean`): the integral of the inverse of an
  affine function.
- `ConcaveOn.strictMonoOn_of_forall_exists_lt`
  (`ForMathlib/Analysis/Convex/MonotoneConcave.lean`): a monotone concave function of one variable
  without a largest value is strictly increasing.
- `eventually_forall_le_of_hasDerivAt_lt` (`ForMathlib/Analysis/Calculus/EulerComparison.lean`): an
  explicit Euler scheme stays above a strict subsolution, for a right side that is only monotone.
- We searched only LML and Mathlib for these with Octo. Search Tau Ceti before proposing them.

## Atoms, tails and convex sets in the plane (2027-01-02)

- `MeasureTheory.exists_finset_integral_le_sum_and_sum_le`
  (`ForMathlib/MeasureTheory/Measure/FiniteAtomsBelow.lean`): finitely many atoms whose sums bound
  the integrals of all nonincreasing `g ≤ 0` from above, and are close to the integral of one
  continuous function. Possible generalization: a linear order with a countable dense set.
- `concaveOn_log_measureReal_Ici` (`ForMathlib/MeasureTheory/Measure/LogConcaveSublevel.lean`): the
  logarithm of the tail `ν [t, ∞)` is concave for a measure with the Prékopa–Leindler property.
- `Convex.exists_forall_snd_le_add_mul` (`ForMathlib/Analysis/Convex/HalfLine.lean`): a line above
  a convex set in the plane. It gives supporting lines of concave functions with the value `-∞`.
- `ConvexOn.sub_mul_le_of_sub_mul_log` (same file): a convex function plus a logarithm falls slowly.
- A text search of Tau Ceti and Mathlib for similar names found no match.

## Counting pairs, weak laws and the softmax (2027-01-02)

- `ProbabilityTheory.measureReal_forall_notMem_le_sum_div_sq` and
  `ProbabilityTheory.measureReal_pi_forall_ne_notMem_le`
  (`ForMathlib/Probability/Moments/PairSecondMoment.lean`): the second moment method for a finite
  family of events, and for the pairs of independent variables that lie in given sets.
- `ProbabilityTheory.tendsto_measureReal_pi_lt_norm_sum_sub`
  (`ForMathlib/Probability/SampleMeanL1.lean`): the weak law of large numbers for integrable
  variables with values in a Banach space on finite products over any index types. Tau Ceti has the bound for square-integrable
  variables (`TauCeti.meas_ge_le_variance_div_card_mul_sq_pi`).
- `InformationTheory.measureReal_lt_one_sub_weight_le` and
  `InformationTheory.measureReal_lt_weight_le`
  (`ForMathlib/InformationTheory/NoisyCueRetrieval.lean`): Shannon's bounds for random codes, for a
  general joint density.
- `TauCeti.softmax_le_half_of_le` (`ForMathlib/Analysis/SpecialFunctions/SoftmaxBounds.lean`): a
  softmax weight is at most one half if another score is at least as large.
- Searched with Octo in LML only. The search of Tau Ceti was down on 2 January 2027; repeat it before
  proposing them.
- `ConvexOn.isMinOn_of_hasFDerivWithinAt_zero_of_le` and `ConvexOn.of_tendsto`
  (`ForMathlib/Analysis/Convex/SupportMinimum.lean`, 2 January 2027): a convex function has a minimum
  at a point where a lower function that touches it is flat, and pointwise limits of convex functions
  are convex.
- `ProbabilityTheory.div_three_le_measureReal_gaussianReal_Icc`
  (`ForMathlib/Probability/Distributions/Gaussian/Hyperbolic/TanhSecondMomentLower.lean`): a standard
  Gaussian lies in [-s, s] with probability at least s/3 for s in [0, 1].

- **Few vectors of an almost obtuse family correlate with a given vector** (2 January 2027). In a real inner product space, if ‖x_a‖ ≤ 1, ⟨x_a, x_b⟩ ≤ c for a ≠ b and ‖y‖√(2c) ≤ t with t > 0 and c ≤ 1, then at most 1/c − 1 indices have ⟨y, x_a⟩ ≥ t (`ProbabilityTheory.card_filter_le_inv_of_inner_le`). It is a Bessel-type inequality that needs only an upper bound on the inner products; Mathlib has only the orthonormal case.
- **Gaussian integration by parts of any order with a dimension-free constant** (2 January 2027). For a standard Gaussian vector g and a C^k function U with bounded derivatives, |E D^k U(g)(v_1, …, v_k)| ≤ √(k!) ∏‖v_i‖ sup|U|, through multi-direction Wick polynomials with E W² ≤ k! ∏‖v_i‖² (`ProbabilityTheory.abs_integral_iteratedFDeriv_stdGaussian_le`, `ProbabilityTheory.integral_gaussianWick_sq_le`). It extends Tau Ceti's one-direction `wickPower` and Hermite orthogonality.

- **A ratio whose denominator is rarely small** (2 January 2027). If |X| ≤ C Z^k, Z > 0 and E max(b, Z)^(-2k) ≤ K, then E|X / Z^k| ≤ √(K E X²) + C K b^(2k) (`ProbabilityTheory.integral_abs_div_pow_le_sqrt_add`). It combines Cauchy–Schwarz and Markov and has no model in it. Tau Ceti not yet searched.
