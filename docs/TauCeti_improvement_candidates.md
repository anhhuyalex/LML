# Tau Ceti improvement candidates

LML declarations that are strictly more general, shorter-proof, or absent in the pinned Tau Ceti
revision (`a7a9ff35`). Never duplicate or edit Tau Ceti directly; keep these here until
upstreamed to `TauCetiProject/TauCeti`.

| LML declaration | File | Tau Ceti counterpart | Why LML is better / different |
| --- | --- | --- | --- |
| `ProbabilityTheory.integral_sub_pow_two_mul_gaussianReal` | `ForMathlib/Probability/Moments/GaussianCentralMoments.lean` | `TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal` (`Probability/Distributions/Gaussian/Moments.lean`) | Same statement; Stein-recursion proof is ~1/3 the length and avoids the Gamma function and chi distribution. |
| `ProbabilityTheory.integral_sub_pow_two_mul_add_one_gaussianReal` | `ForMathlib/Probability/Moments/GaussianCentralMoments.lean` | `TauCeti.Probability.integral_sub_pow_two_mul_add_one_gaussianReal` (`Probability/Distributions/Gaussian/Moments.lean`) | Same statement; proved in the same induction as the even moments via Stein's recursion. |
| `ProbabilityTheory.integrable_and_integral_sum_range_infinitePi` | `ForMathlib/Probability/Distributions/RandomSum.lean` | None (Poisson-only special cases) | Wald's identity for any law of the number of terms and any Banach-space valued summand (also `memLp_and_variance_sum_range_infinitePi`). |
| `tendsto_of_isGreatest_isFixedPt` | `ForMathlib/Dynamics/FixedPoints/Limit.lean` | None | Convergence of fixed points `u b ∈ K` to the greatest fixed point of `T b₀` in a compact metric space with a closed order, along any filter. |
| `ProbabilityTheory.HasSubexponentialMGF` | `ForMathlib/Probability/Moments/SubExponential.lean` | `TauCeti.Probability.HasSubexponentialMGF` (`Probability/Moments/SubExponential.lean`) | Two independent parameters `(V, b)` with `b = 0` recovering `HasSubgaussianMGF`, sharp Bernstein tail bounds, plus kernel and conditional (`HasCondSubexponentialMGF`) versions. (Tau Ceti's one-parameter `K > 0` version allows uncentered variables.) |
| `ProbabilityTheory.exists_median` | `ForMathlib/Probability/Median.lean` | None | Existence of a median for every real random variable on a probability space. |
| `ProbabilityTheory.integral_posterior_pi_eq_integral_pi_succ` | `ForMathlib/Probability/Bayes/Estimation.lean` | None | General Nishimori identity for any finite family of conditionally independent posterior replicas on arbitrary `StandardBorelSpace` priors and Banach-space valued integrable observables (no continuity/boundedness assumed). |
| `ProbabilityTheory.integral_abs_sub_median_le` | `ForMathlib/Probability/Bayes/Estimation.lean` | None | Median minimizes `L¹` risk for any integrable finite measure on `ℝ` (including atoms, non-unique medians, and the zero measure), plus joint-law version `integral_abs_sub_condMedian_le`. |
| `ProbabilityTheory.measureReal_ne_posterior_le_of_forall_le` | `ForMathlib/Probability/Bayes/Estimation.lean` | None | Optimal Bayesian decision (0--1 loss optimality of maximizing posterior mass) on any countable discrete parameter space and finite measure. |
