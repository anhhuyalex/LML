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
