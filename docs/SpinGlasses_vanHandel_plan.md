# van Handel, *Probability in High Dimension*: formalization plan

Source: `docs/SpinGlasses_vanHandel_source_text.md` (version of December 21, 2016). Blueprint:
`blueprint/src/chapters/probability_vanhandel.tex`. Branch `vanhandel`.

**State on 2026-12-31: complete.** Every numbered theorem, lemma, proposition, corollary, definition,
example and problem of the notes is cited in the blueprint chapter, and all 560 formal statements of the
chapter have a Lean proof. The parts that are not formalized are named in blueprint remarks and below.
They are results that the notes quote without a proof, weaker rates (Problem 5.8 (b)), and the
construction of diffusions and Brownian motion. The remarks of the notes that the chapter does not cite
are commentary.

## Done (2026-12-25 and 26)

| Statement | Lean | File |
| --- | --- | --- |
| Multilinear extension and its derivative (Owen) | `multilinearExtension`, `HasDerivWithinAt.multilinearExtension` | `ForMathlib/Analysis/Calculus/MultilinearExtension.lean` |
| Russo's formula for products of convex combinations | `MeasureTheory.hasDerivWithinAt_integral_pi_convexCombination` | `ForMathlib/Probability/RussoFormula.lean` |
| Birnbaum's formula for reliability functions | `TauCeti.Reliability.hasDerivWithinAt_reliability` | `ForMathlib/Probability/Reliability.lean` |
| Poincaré inequality on the biased cube (Cor. 2.4) | `multilinearExtension_sq_sub_sq_le` | `ForMathlib/Probability/Moments/BiasedCubePoincare.lean` |
| Lemma 2.32 and Theorem 2.18 (4 ⇒ 2, 5 ⇒ 3), for time in any commutative monoid | `LinearMap.norm_sq_apply_add_le`, `LinearMap.norm_apply_le_norm_mul_exp` | `ForMathlib/Analysis/InnerProductSpace/SymmetricSemigroup.lean` |
| Theorem 2.18, 1 ⇔ 2: decay with constant one iff `⟪Ax,x⟫ ≤ -α‖x‖²`; on Banach spaces iff `A + α` is dissipative | `…norm_apply_le_exp_iff_inner_generator_le`, `…norm_apply_le_exp_iff_isDissipative` | `ForMathlib/Analysis/Semigroups/DissipativeDecay.lean` |
| The operator of a Markov kernel from `L^p(κ ∘ₘ μ)` to `L^p(μ)`, and for an invariant measure the strongly continuous semigroup of a family of kernels (Lemma 2.7) | `ProbabilityTheory.Kernel.lpOperator`, `ProbabilityTheory.Kernel.lpSemigroup` | `ForMathlib/Probability/Kernel/LpOperator.lean`, `ForMathlib/Probability/MarkovChain/KernelSemigroup.lean` |
| Lemma 2.22 on `L^p(γ)` in dimension `n`; Theorem 2.25 on the domain of the generator; Corollary 2.30 for every `f ∈ L²(γ)` | `ProbabilityTheory.toLp_mem_graph_generator_ouLpSemigroup`, `ProbabilityTheory.variance_le_neg_inner_generator_ouLpSemigroup`, `ProbabilityTheory.exists_integral_neg_two_mul_inner_ouLpSemigroup_eq_variance` | `ForMathlib/Probability/OrnsteinUhlenbeck/LpSemigroup.lean` |
| Example 9.13 for any Gaussian measure | `ProbabilityTheory.isGaussian_iff_forall_integral_stein`, `ProbabilityTheory.IsGaussian.eq_iff_forall_integral_stein` | `ForMathlib/Probability/Distributions/Gaussian/SteinCharacterization.lean` |
| Theorem 2.18, 1 ⇔ 2, and Corollary 2.30 for transition kernels | `ProbabilityTheory.Kernel.variance_integral_le_exp_iff`, `ProbabilityTheory.Kernel.exists_integral_neg_two_mul_inner_eq_variance` | `ForMathlib/Probability/MarkovChain/KernelSemigroup.lean` |
| Theorem 2.18, 1 ⇔ 2, for the variance along a Markov semigroup on `L²(μ)`; Corollary 2.30 for the variance | `…variance_apply_le_exp_iff`, `…exists_integral_neg_two_mul_inner_eq_variance` | `ForMathlib/Probability/MarkovChain/SemigroupVariance.lean` |
| The same for a contraction semigroup and any subspace of fixed vectors | `…norm_starProjection_orthogonal_le_exp_iff`, `ContinuousLinearMap.inner_apply_eq_inner_of_apply_eq_self` | `ForMathlib/Analysis/Semigroups/FixedSubspace.lean` |
| Corollary 2.30, for every `x` and a symmetric generator | `…exists_integral_neg_two_mul_inner_eq`, `…realOperator_mem_generator_domain` | `ForMathlib/Analysis/Semigroups/SymmetricSmoothing.lean` |
| Corollary 2.30, for `x` in the domain and any limit of `‖S t x‖²` | `…integral_neg_two_mul_inner_generator_eq` | same |
| Entropy number form of Dudley's bound on any pseudometric space (§6.4) | `ProbabilityTheory.lintegral_iSup_ofReal_sub_le_tsum_radius` | `ForMathlib/Probability/Moments/GenericChaining.lean` |
| Dudley's entropy integral on any pseudometric space, constant 9 (Corollary 5.25) | `ProbabilityTheory.lintegral_iSup_ofReal_sub_le_lintegral_coveringNumber` | `ForMathlib/Probability/Moments/EntropyChaining.lean` |
| Chaining with any maximal inequality for the increments, and with a cumulant bound (Problem 5.10) | `ProbabilityTheory.expectedSup_le_lintegral_externalCoveringNumber`, `…expectedSup_le_lintegral_iInf_log_externalCoveringNumber` | `ForMathlib/Probability/Moments/EntropyChaining.lean` |
| Chaining tail inequality (Theorem 5.29), along nets and in entropy integral form | `ProbabilityTheory.measure_exists_lt_sub_le_of_admissible`, `measure_exists_lintegral_coveringNumber_lt_sub_le` | `ForMathlib/Probability/Moments/ChainingTail.lean`, `DudleyEntropyIntegral.lean` |
| Small deviations around the median (Lemmas 7.37, 7.51) | `MeasureTheory.Measure.IsMedian.lintegral_abs_sub_rpow_le` | `ForMathlib/Probability/Moments/MedianSmallDeviation.lean` |
| Separated classes shatter many `ε`-cubes (Theorems 7.32, 7.50, Corollary 7.33) | `FunctionClass.exists_finset_shattersCube_of_separated`, `card_rpow_le_sum_choose_of_separated` | `ForMathlib/Combinatorics/FatShattering.lean` |
| Extraction (Lemma 7.17), any finite family bounded in `[c, d]` | `MeasureTheory.exists_forall_mul_lt_sum_of_le_integral` | `ForMathlib/Probability/Moments/SampleExtraction.lean` |
| Packing and covering numbers from the combinatorial dimension, `L^p`, `p ≥ 2` (Theorem 7.30, bounded case of 7.45) | `FunctionClass.log_card_le_of_separated`, `exists_finset_cover_of_shatters_card_le` | `ForMathlib/Combinatorics/FatShatteringCovering.lean` |
| Lower bound (Lemma 7.40) | `FunctionClass.exists_finset_separated_of_shatters` | same |
| Entropy integral for Rademacher sums over any countable set of vectors; symmetrization of absolute deviations | `ProbabilityTheory.sum_iSup_labelSign_le_lintegral_coveringNumber`, `lintegral_iSup_abs_sum_sub_integral_le_two_mul` | `ForMathlib/Probability/Moments/RademacherChaining.lean`, `CombinatorialUniformLaw.lean` |
| Uniform law and empirical Rademacher complexity (any class) from the combinatorial dimension, and Corollary 7.18 with `vc + 1` (the rate `sqrt (vc / n)` is false for `vc = 0`) | `…lintegral_iSup_abs_sum_sub_integral_le_of_shatters`, `integral_iSup_abs_average_indicator_sub_le` | `CombinatorialUniformLaw.lean` |
| Theorem 6.24, generic chaining, constant 5, any index set, no metric; and the underlying bound over arbitrary finite sets of sub-Gaussian links with arbitrary levels | `ProbabilityTheory.lintegral_iSup_ofReal_sub_le_of_admissible`, `…lintegral_iSup_ofReal_sum_le` | `ForMathlib/Probability/Moments/GenericChaining.lean` |
| Lemma 8.5 (Margulis–Russo), all three expressions | `IsUpperSet.hasDerivWithinAt_setBernoulli_real` and two independence lemmas | `ForMathlib/Probability/Combinatorics/MargulisRusso.lean` |
| Existence and uniqueness of `p_ε` | `IsUpperSet.strictMono_setBernoulli_real`, `exists_setBernoulli_real_eq` | same |
| Corollary 8.6 (Bollobás–Thomason), constant `((1-ε)/ε)² - 1` | `IsUpperSet.sub_le_mul_min_of_setBernoulli_real_eq` | same |
| Theorem 2.18 and Corollary 2.30 for finite chains | `ProbabilityTheory.Kernel.Invariant.variance_heatSemigroup_mulVec_le`, `…integral_two_mul_dirichletForm_heatSemigroup_mulVec` | `ForMathlib/Probability/MarkovChain/Hypercontractivity.lean` |
| Theorem 8.9 (Gross), both directions; Lemma 8.12 | `…IsReversible.lpNorm_heatSemigroup_mulVec_le`, `…mul_entropy_sq_le_dirichletForm_of_forall_lpNorm_le`, `…four_mul_mul_entropy_le_dirichletBilinForm_log` | same |
| Theorem 8.17 on finite product spaces, constant `2/α` | `ProbabilityTheory.variance_pi_le_sum_lpNorm_sq_div_log` | `ForMathlib/Probability/MarkovChain/L1L2Inequality.lean` |
| Corollary 8.19 (every function and influence forms), Problem 8.10, Theorem 8.24, Corollary 8.25 and Problem 8.8 (constants `1` and `2 log((1-ε)/ε)`) | `…variance_pi_bernoulli_le_sum_div_log`, `…exists_setBernoulli_real_mul_log_card_le`, `…setBernoulli_real_mul_one_sub_mul_log_le_sum_pivotalSet`, `IsUpperSet.sub_mul_log_card_le_of_setBernoulli_real_mem_Icc` | `ForMathlib/Probability/Combinatorics/FriedgutKalai.lean` |
| Problem 8.12: the improved Poincaré inequality from the logarithmic Sobolev inequality and martingale increments, for products of finite spaces | `MeasureTheory.integral_sq_mul_log_le_entropy_sq`, `ProbabilityTheory.mul_integral_sq_mul_log_le_sum_integral_sq`, `ProbabilityTheory.mul_variance_mul_log_le_sum_integral_sq` | `ForMathlib/Probability/MartingaleLogSobolev.lean`, `ForMathlib/MeasureTheory/Integral/Pi/CoordinateAverage.lean` |
| Problem 8.13: Friedgut's junta theorem, for products of finite spaces and for families of sets | `ProbabilityTheory.mul_integral_indicator_sub_sq_mul_log_le`, `ProbabilityTheory.exists_dependsOn_mul_symmDiff_mul_log_le`, `ProbabilityTheory.exists_setBernoulli_real_symmDiff_mul_log_le`, `ProbabilityTheory.exists_setBernoulli_real_symmDiff_lt` | `ForMathlib/Probability/JuntaApproximation.lean`, `ForMathlib/Probability/Combinatorics/FriedgutJunta.lean` |
| Problem 8.1(b): every continuous function is a limit of probabilities | `ProbabilityTheory.exists_tendsto_setBernoulli_real`, `ProbabilityTheory.exists_abs_setBernoulli_real_sub_bernsteinApproximation_le` | `ForMathlib/Probability/Combinatorics/BernsteinFamilies.lean` |
| Problem 8.2: the sets with at least `k` elements have the sharpest transition; influences and critical window of the majority | `ProbabilityTheory.setBernoulli_real_le_setOf_le_encard`, `ProbabilityTheory.sqrt_mul_variance_le_sum_pivotalSet_majority`, `ProbabilityTheory.sub_mul_sqrt_le_of_setBernoulli_real_majority_mem_Icc`, `ProbabilityTheory.setBernoulli_real_sub_le_sqrt_card_mul` | `ForMathlib/Probability/Combinatorics/{CardinalityThreshold,MajorityTransition}.lean` |
| Problems 8.9 and 8.10(c): the tribes function, with the exact limit of the critical window; the size rounded up is a counterexample to 8.9(b) | `ProbabilityTheory.tendsto_setBernoulli_real_tribes`, `ProbabilityTheory.tendsto_card_mul_sub_of_tribes`, `ProbabilityTheory.tendsto_half_of_tribes_logb`, `ProbabilityTheory.eventually_ceil_logb_eq_and_tendsto_tribes` | `ForMathlib/Probability/Combinatorics/{Tribes,TribesTransition}.lean` |
| Lemma 7.6 (Panchenko) | `MeasureTheory.measure_ge_le_of_lintegral_ofReal_rpow_sub_le` | `ForMathlib/Probability/Moments/ConvexDomination.lean` |
| Lemma 7.4, Rademacher half, under any convex increasing `Φ` | `ProbabilityTheory.integral_comp_iSup_sum_sub_integral_le` | `ForMathlib/Probability/Moments/Symmetrization.lean` |
| Lemma 7.4, Gaussian half | `ProbabilityTheory.integral_iSup_sum_sub_integral_le_sqrt_mul_integral_iSup_gaussian` | `ForMathlib/Probability/Moments/RademacherGaussian.lean` |
| Problem 7.1: contraction principle for any convex function; `r(T)` and `g(T)` agree up to `√(log n)`, sharp for the `ℓ¹` ball; sums of sets; equal rates for random signs and symmetric multipliers | `ConvexOn.sum_comp_labelSign_mul_le_of_abs_le`, `ProbabilityTheory.integral_gaussian_le_sqrt_mul_average_labelSign`, `ProbabilityTheory.integral_pi_le_integral_concaveOn`, `ProbabilityTheory.integral_iSup_sum_mul_le_mul_rpow` | `ForMathlib/Analysis/Convex/SignAverage.lean`, `ForMathlib/MeasureTheory/Integral/SublinearJensen.lean`, `ForMathlib/Probability/Moments/{SymmetricSublinear,RademacherGaussian,SymmetricMultiplierRate}.lean`, `ForMathlib/Probability/Distributions/Gaussian/SupNormMean.lean` |
| Self-normalized sums (Problem 7.3 (a)–(c)); conditional Cauchy–Schwarz inequality; conditional expectations in the convex order and on a product space | `ProbabilityTheory.iIndepFun.measureReal_mul_sqrt_sum_le_sum_le_exp`, `MeasureTheory.measure_sqrt_mul_condExp_le_condExp_le`, `MeasureTheory.sq_condExp_le_condExp_mul_condExp`, `MeasureTheory.condExp_prod_comap_fst` | `ForMathlib/Probability/Moments/SelfNormalizedSum.lean`, `ForMathlib/MeasureTheory/ConditionalExpectation/{CauchySchwarz,ConvexOrder,Product}.lean` |
| Contraction principle (Problem 7.4): Gaussian case for any coefficients with smaller Euclidean distances; Rademacher case for any convex increasing function of the supremum; empirical process of squares | `ProbabilityTheory.expectedSup_dotProduct_pi_gaussianReal_le`, `ConvexOn.sum_comp_iSup_sum_labelSign_mul_le`, `ProbabilityTheory.integral_comp_iSup_sum_sub_integral_le_of_abs_sub_le`, `ProbabilityTheory.integral_iSup_sum_sq_sub_integral_le`; parts (b)–(d) are `TauCeti.sum_iSup_sum_labelSign_mul_le` | `ForMathlib/Probability/Moments/RademacherContraction.lean`, `ForMathlib/Probability/Distributions/Gaussian/StandardVector/LinearFormComparison.lean` |
| Glivenko–Cantelli classes (Problem 7.2): weak ⇔ strong, random signs, Gaussian multipliers, and random entropy, with inequalities for every sample size | `ProbabilityTheory.glivenkoCantelli_tfae`, `ProbabilityTheory.ae_tendsto_iSup_abs_sum_div_iff`, `ProbabilityTheory.integral_iSup_abs_sum_labelSign_mul_le`, `ProbabilityTheory.integral_pi_le_mul_average_labelSign_add` | `ForMathlib/Probability/{GlivenkoCantelli,UniformDeviationConvergence}.lean`, `ForMathlib/Probability/Moments/{SignedSumEntropy,SymmetricTruncation,Desymmetrization,Symmetrization}.lean` |
| Necessity of finite VC dimension (Problem 7.9): Gilbert–Varshamov for any alphabets, exponential lower bound for the covering numbers of a class which shatters, at every scale below `γ / 2`; lower bounds for the uniform deviation for every sample size; two characterizations; counterexample for dimension one | `ProbabilityTheory.exp_le_card_of_ae_exists_sum_le`, `Finset.exp_le_card_of_forall_exists_hammingDist_le`, `FunctionClass.Shatters.ofReal_exp_le_canonicalCoveringNumber`, `Set.vcDimSet_ne_top_tfae_canonicalCoveringNumber`, `ProbabilityTheory.exists_isProbabilityMeasure_le_expectedSup`, `ProbabilityTheory.vcDimSet_ne_top_tfae`, `ProbabilityTheory.iIndepFun.integral_sum_pow_four` | `ForMathlib/Probability/{ProductCovering,ShatteringCoveringNumber,UniformLawLowerBound,UniformGlivenkoCantelli}.lean`, `ForMathlib/InformationTheory/HammingCovering.lean`, `ForMathlib/Probability/Moments/IndependentSum/SumFourthMoment.lean` |
| Glivenko–Cantelli classes of functions and sets through shattered sample points (Problem 7.10(a), (b)); all convex sets in a finite-dimensional space, almost surely, by bracketing (Problem 7.10(c)–(i)); sample points in convex position; the classical theorem for distribution functions | `ProbabilityTheory.glivenkoCantelli_iff_shatters`, `ProbabilityTheory.glivenkoCantelli_iff_vcDimSet`, `ProbabilityTheory.ae_tendstoUniformly_inv_mul_sum_of_brackets`, `ProbabilityTheory.ae_tendstoUniformly_inv_mul_sum_indicator_Iic`, `MeasureTheory.exists_finset_brackets_convex`, `ProbabilityTheory.ae_tendstoUniformlyOn_inv_mul_sum_indicator_convex`, `ProbabilityTheory.ae_forall_eventually_vcDimSet_le` | `ForMathlib/Probability/{GlivenkoCantelliShattering,BracketingStrongLaw,GlivenkoCantelliConvex}.lean`, `ForMathlib/Analysis/Convex/Thickening.lean`, `ForMathlib/MeasureTheory/Measure/ConvexBrackets.lean` |
| VC dimensions of level sets, half-spaces, balls and compact convex sets (Problem 7.5(a)–(c), (e), (f)); triangles and intersections of half-planes (Problem 7.5(d)); pseudodimension (Problem 7.12); compression to a lower set (Problem 7.8; Problem 7.7 is Mathlib's `Finset.card_le_card_shatterer`) | `Set.vcDimSet_image_setOf_nonneg_add`, `Set.vcDimSet_range_closedBall`, `Set.vcDimSet_setOf_isCompact_convex_eq_top`, `Set.vcDimSet_setOf_iInter_convex_le`, `Set.vcDimSet_setOf_convexHull_range_eq_seven`, `FunctionClass.vcDimSet_subgraph_eq_iSup`, `Finset.exists_isLowerSet_card_eq_shatterer_subset` | `ForMathlib/Combinatorics/{VCDimLevelSets,VCDimConvexSets,VCDimPolygons,Pseudodimension,DownCompression}.lean` |
| Covering numbers of VC classes with the exponent `2 vc` (Haussler), and its optimality (Theorem 7.16, Problem 7.6) | `Set.exists_finset_cover_of_vcDimSet_le`, `Set.exists_isProbabilityMeasure_rpow_le_card_of_cover` | `ForMathlib/Combinatorics/{VCDimCovering,SmallSetsCovering}.lean` |
| Donsker's theorem for the empirical distribution function, for unbounded Lipschitz functionals and every law on `ℝ`, and the limit law of the Kolmogorov–Smirnov statistic (Problem 7.11) | `ProbabilityTheory.tendsto_outerIntegral_empiricalProcess_indicator_Iic`, `ProbabilityTheory.isDonsker_indicator_Iic`, `ProbabilityTheory.tendstoInDistribution_sqrt_mul_ksStatistic`, `MeasureTheory.tendsto_outerIntegral_comp_of_marginal`, `ProbabilityTheory.integral_iSup_abs_average_indicator_sub_le_of_measureReal_le` | `ForMathlib/Probability/{EmpiricalDistributionDonsker,KolmogorovSmirnovLimit}.lean`, `ForMathlib/MeasureTheory/Integral/FiniteApproximationOuterConvergence.lean`, `ForMathlib/Probability/Moments/CombinatorialUniformLaw.lean` |
| Corollary 7.7, constant `c₁ e^{1 - c₂u²}` (the notes: `3 c₁`) | `ProbabilityTheory.measure_iSup_sum_sub_integral_ge_le` | `ForMathlib/Probability/Moments/SymmetrizationTail.lean` |
| Weak extraction: a sample preserving `L^p` separation under an `L^{2p}` bound (Lemma 7.53, Proposition 7.54) | `MeasureTheory.exists_sample_lp_separated`; Lemma 7.53 is false without a bound on the mass, `…exists_lintegral_gt_and_tail_le_of_mass_gt_one` | `ForMathlib/Probability/Moments/LpSampleExtraction.lean` |
| Cube counting for classes bounded in `L^1` (Corollary 7.52) | `FunctionClass.card_rpow_le_of_separated_of_sum_abs_le` | `ForMathlib/Combinatorics/FatShattering.lean` |
| Covering numbers under an `L^{β p}` bound, `p ≥ 1`, `β > 1`, and the iteration method (Theorem 7.45, Remark 7.46, Example 7.44, Corollaries 7.47 to 7.49, Problems 7.15 and 7.16(e)) | `FunctionClass.log_card_le_of_separated_of_moment_le`, `…exists_card_eq_of_separated_of_moment_eq`, `…log_card_le_of_separated_iterate`, `…log_card_le_of_separated_of_decay`, `…lintegral_sqrt_log_card_le`, `…lintegral_sqrt_dim_le` | `ForMathlib/Combinatorics/{FatShatteringMomentCovering,FatShatteringIteration}.lean` |
| Sanov's theorem: upper bound for compact sets with an explicit constant (Problem 4.12), and the full large deviation principle for tight laws (exponential tightness, good rate function) | `ProbabilityTheory.exists_forall_pi_empiricalMeasure_mem_le`, `…hasLDP_map_empiricalMeasure`, `…isGoodRateFunction_klDiv` | `ForMathlib/Probability/SanovUpperBound.lean`, `ForMathlib/Probability/Sanov.lean` |
| Lower bound of Sanov's theorem (Theorem 4.32), second countable spaces; the change-of-measure bound behind it | `ProbabilityTheory.neg_iInf_klDiv_le_liminf_log_pi_empiricalMeasure`, `…eventually_exp_le_pi_of_klDiv_ne_top` | `ForMathlib/Probability/SanovLowerBound.lean` |
| Gozlan's theorem (Theorem 4.31, all three equivalent conditions), Polish spaces, no moment assumption | `ProbabilityTheory.tfae_quadratic_transport_dimension_free_concentration`, `ProbabilityTheory.sq_wassersteinEDist_le_mul_klDiv_of_forall_measureReal_le` | `ForMathlib/Probability/DimensionFreeConcentration.lean` |
| Marton's tensorization (Theorem 4.15) for convex functions depending on the coordinate; adapts Tau Ceti's square case | `MeasureTheory.iInf_sum_comp_lintegral_pi_le_mul_klDiv` | `ForMathlib/Probability/TransportTensorization.lean` |
| Tensorization of `W_p ^ p ≤ c D` (Corollary 4.30 is `p = 2`); transportation inequalities contain a moment bound | `TauCeti.wassersteinEDist_rpow_map_toLp_pi_le`, `TauCeti.hasFiniteMoment_of_forall_wassersteinEDist_ne_top` | `ForMathlib/Probability/WassersteinEntropyInequality.lean` |
| Strong law and Jensen's inequality for `[0, ∞]`-valued functions | `ProbabilityTheory.strong_law_ae_lintegral_infinitePi`, `ConvexOn.map_lintegral_le` | `ForMathlib/Probability/StrongLawLintegral.lean`, `ForMathlib/MeasureTheory/Integral/LintegralJensen.lean` |
| Weak transport cost, measurable selection of an almost optimal kernel, tensorization of both orders (Proposition 4.27) | `ProbabilityTheory.weakTransportCost`, `…exists_kernel_twoSidedTransportCost_le`, `…twoSidedTransportCost_pi_le`, `…weakTransportCost_pi_left_le`, `…weakTransportCost_pi_right_le` | `ForMathlib/Probability/WeakTransportCost.lean`, `ForMathlib/Probability/TwoSidedTransportCost.lean`, `ForMathlib/Probability/WeakTransportTensorization.lean` |
| Cost of moving mass in closed form (Lemma 4.28, any monotone cost, no equivalence of the laws), asymmetric Pinsker and Marton inequalities (Theorem 4.24) | `ProbabilityTheory.weakTransportCost_comp_measure_ne`, `…twoSidedTransportCost_ne_sq_le`, `…twoSidedTransportCost_pi_ne_sq_le`, `…weakTransportCost_pi_ne_sq_le`, `…weakTransportCost_ne_sq_pi_le` | `ForMathlib/Probability/AsymmetricTransport.lean` |
| Talagrand's concentration inequality (Theorem 4.20) and its two tails (Remark 4.25) | `ProbabilityTheory.hasSubgaussianMGF_sub_integral_pi`, `…measureReal_integral_add_le_pi`, `…measureReal_le_integral_sub_pi` | `ForMathlib/Probability/Concentration/OneSidedLipschitz.lean` |
| Convex Lipschitz functions of independent bounded variables (Corollary 4.23) | `ConvexOn.hasSubgaussianMGF_sub_integral_pi_of_lipschitzWith` | `ForMathlib/Probability/Concentration/ConvexLipschitz.lean` |
| Suprema of linear forms (Problem 4.6) and the largest eigenvalue (Example 4.22, constant 8 for signs instead of 16) | `ProbabilityTheory.hasSubgaussianMGF_iSup_inner_sub_integral_pi`, `…hasSubgaussianMGF_iSup_quadraticForm_sub_integral_pi` | `ForMathlib/Probability/Concentration/SupLinearForm.lean` |
| Expected supremum over any index set, in `[0, ∞]`; entropy integral bound (Corollary 5.25) | `ProbabilityTheory.expectedSup`, `…expectedSup_le_lintegral_sqrt_log_externalCoveringNumber` | `ForMathlib/Probability/Moments/ExpectedSup.lean` |
| Generic chaining with labelled nets (Theorem 6.24) | `Metric.chainingFunctional`, `ProbabilityTheory.expectedSup_le_chainingFunctional` | `ForMathlib/Probability/Moments/LabelledChaining.lean` |
| Super-Sudakov inequality (Theorem 6.11) | `ProbabilityTheory.IsGaussianProcess.hasSeparatedGrowthAt_expectedSup` | `ForMathlib/Probability/Distributions/Gaussian/SuperSudakov.lean` |
| Partitioning scheme for any functional with the growth condition (Theorem 6.38) | `Metric.chainingFunctional_le_of_hasSeparatedGrowthAt` | `ForMathlib/Topology/MetricSpace/PartitioningScheme.lean` |
| Majorizing measure theorem (Theorem 6.21) and sub-Gaussian comparison (Corollary 6.26) | `ProbabilityTheory.IsGaussianProcess.chainingFunctional_le_expectedSup`, `…expectedSup_le_of_hasSubgaussianMGF` | `ForMathlib/Probability/Distributions/Gaussian/MajorizingMeasure.lean` |
| Packing trees and the dual theorem (Theorem 6.36) | `Metric.packingFunctional`, `ProbabilityTheory.IsGaussianProcess.packingFunctional_le_expectedSup`, `ProbabilityTheory.expectedSup_le_packingFunctional` | `ForMathlib/Topology/MetricSpace/PackingTree.lean`, `MajorizingMeasure.lean`, `LabelledChaining.lean` |
| Admissible partitions, both directions (Theorem 6.30, Problem 6.11 b) | `Metric.exists_admissible_partitions`, `Metric.chainingFunctional_le_of_admissible_partitions` | `ForMathlib/Topology/MetricSpace/AdmissiblePartitions.lean` |
| Stationary Gaussian processes on an abelian group (Example 6.14) and random Fourier series for any characters (Example 6.15); Gaussian series with square-summable coefficients | `ProbabilityTheory.IsGaussianProcess.lintegral_sqrt_log_externalCoveringNumber_le_of_stationary`, `ProbabilityTheory.exists_isGaussianProcess_randomFourierSeries`, `ProbabilityTheory.exists_isGaussianProcess_tendsto_eLpNorm_sum` | `ForMathlib/Probability/Distributions/Gaussian/{StationaryEntropyIntegral,RandomFourierSeries,SquareSummableSeries}.lean`, `ForMathlib/Analysis/InnerProductSpace/OrthogonalFamilySum.lean` |
| Sharp threshold of monotone graph properties (Example 8.27) | `IsUpperSet.sub_mul_log_choose_le_of_binomialRandom_real_mem_Icc` | `ForMathlib/Probability/Combinatorics/GraphPropertyThreshold.lean` |
| Modified logarithmic Sobolev inequalities (Examples 3.21, 3.23) | `MeasureTheory.entropy_le_covariance_log`, `MeasureTheory.Measure.LogSobolevInequality.entropy_le_integral_sq_norm_fderiv_div` | `ForMathlib/Probability/ModifiedLogSobolev.lean` |
| Fernique's theorem (Theorem 6.16) and Sudakov–Fernique for expected suprema | `ProbabilityTheory.IsGaussianProcess.lintegral_sqrt_log_externalCoveringNumber_le_expectedSup`, `…expectedSup_le_of_canonicalDist_le` | `ForMathlib/Probability/Distributions/Gaussian/StationaryEntropyIntegral.lean`, `ForMathlib/Topology/MetricSpace/EntropyIntegralLowerBound.lean` |
| Width of convex hulls of sequences and the converse (Lemma 6.31, Corollary 6.32, Theorem 6.33) | `ProbabilityTheory.expectedSup_range_le_of_dist_mul_sqrt_log_le`, `…gaussianWidth_le_of_subset_closure_convexHull`, `…IsGaussianProcess.exists_seq_range_subset_closure_convexHull` | `ForMathlib/Probability/Distributions/Gaussian/WidthConvexHull.lean`, `ForMathlib/Analysis/Convex/AdmissiblePartitionsConvexHull.lean` |
| Derivatives of `x ↦ τ (p (A x))` for a trace `τ` on any normed algebra (proof of Lemma 9.26) | `ContinuousLinearMap.norm_fderiv_map_aeval_le`, `…norm_iteratedFDeriv_two_map_aeval_le` | `ForMathlib/Analysis/Calculus/TracialPolynomial.lean` |
| Theorem 9.20 for functions which are not standardized, and the bound for traces of polynomials (Lemma 9.26) | `ContDiff.wassersteinEDist_map_standardize_stdGaussian_le`, `ProbabilityTheory.wassersteinEDist_map_standardize_map_aeval_le` | `ForMathlib/Probability/Distributions/Gaussian/TraceNormalApproximation.lean`, `ForMathlib/Probability/Distributions/Gaussian/NormMoments.lean` |
| Mean norm of any random operator with sub-Gaussian bilinear forms (Example 5.10) | `ProbabilityTheory.memLp_and_integral_opNorm_le_of_hasSubgaussianMGF` | `ForMathlib/Probability/Distributions/Gaussian/Matrix/GaussianMatrixNormMoment.lean` |
| Covariance and variance of products of functions of independent variables (Lemma 9.27, for symmetric laws) | `ProbabilityTheory.covariance_prod_eval_pi`, `…covariance_prod_pow_pi_nonneg`, `…sum_sq_mul_variance_le_variance_sum` | `ForMathlib/Probability/Moments/ProductCovariance.lean` |
| Variance of Gaussian polynomials with nonnegative coefficients | `ProbabilityTheory.sum_sq_le_variance_sum_mul_prod_pow_pi_gaussianReal` | `ForMathlib/Probability/Distributions/Gaussian/MonomialVariance.lean` |
| Central limit theorem with rate `C / n` for `Tr p(X / √n)` (Example 9.24, Proposition 9.25) | `ProbabilityTheory.exists_wassersteinEDist_trace_aeval_wigner_le` | `ForMathlib/Probability/RandomMatrix/WignerTraceNormalApproximation.lean`, `GaussianTraceNormalApproximation.lean` |
| The same rate for the GOE and GUE and every nonconstant polynomial (generalization of Proposition 9.25) | `ProbabilityTheory.exists_wassersteinEDist_re_trace_aeval_gaussianEnsemble_le`, `ProbabilityTheory.exists_pos_le_variance_re_trace_aeval_gaussianEnsemble` | `ForMathlib/Probability/RandomMatrix/GaussianEnsembleNormalApproximation.lean` |
| Lower semicontinuity of the variance under convergence in distribution | `MeasureTheory.TendstoInDistribution.evariance_le_liminf` | `ForMathlib/Probability/Moments/EVarianceLowerSemicontinuity.lean` |
| Normal approximation of Gaussian quadratic forms, and Problem 9.11(a) for any permutation | `ProbabilityTheory.wassersteinEDist_map_quadForm_pi_gaussianReal_le`, `…wassersteinEDist_map_sum_mul_comp_perm_pi_gaussianReal_le` | `ForMathlib/Probability/Distributions/Gaussian/QuadraticFormNormalApproximation.lean` |
| Potential of the Ornstein–Uhlenbeck semigroup: Definition 9.10 and Lemma 9.11, all four items, for every Lipschitz function | `ProbabilityTheory.ouPotential`, `…contDiff_ouPotential`, `…norm_fderiv_fderiv_ouPotential_le`, `…ouGenerator_ouPotential`, `…norm_iteratedFDeriv_ouPotential_le` | `ForMathlib/Probability/OrnsteinUhlenbeck/Smoothing.lean`, `Potential.lean`, `PotentialDerivatives.lean` |
| Stein's method in any dimension (Corollary 9.12) and the characterization of the Gaussian law (Example 9.13) | `ProbabilityTheory.wassersteinEDist_stdGaussian_le_iSup`, `…eq_stdGaussian_iff_forall_integral_ouGenerator_eq_zero` | `ForMathlib/Probability/OrnsteinUhlenbeck/SteinMethod.lean`, `ForMathlib/MeasureTheory/Measure/WassersteinOneDuality.lean` |
| The Gaussian law is the only law invariant under `P_t`, for one `t > 0` (Problem 9.6(a)) | `ProbabilityTheory.invariant_ouKernel_iff_eq_stdGaussian`, `…Kernel.Invariant.eq_of_forall_tendsto` | `ForMathlib/Probability/OrnsteinUhlenbeck/Stationary.lean` |
| A measure is stationary iff `∫ L f dμ = 0` on the domain of the generator, for Feller semigroups (Problem 9.6(b)); invariant continuous linear maps of a semigroup | `ProbabilityTheory.Kernel.forall_invariant_iff_integral_generator_eq_zero`, `…StronglyContinuousSemigroup.comp_eq_iff_forall_generator` | `ForMathlib/Probability/Kernel/FellerStationary.lean`, `ForMathlib/Analysis/Semigroups/InvariantMap.lean` |
| Jensen's inequality for Markov kernels and the generator, every subgradient, values in a Banach space (Problem 2.6(b), (c)) | `ProbabilityTheory.Kernel.ae_hasSubgradientWithinAt_apply_le_of_tendstoInMeasure`, `…ae_deriv_mul_le_of_tendstoInMeasure` | `ForMathlib/Probability/Kernel/ConvexGenerator.lean` |
| The martingale `f (X t) - ∫ L f (X s) ds` for stationary and Feller processes (Problem 2.6(d)) | `ProbabilityTheory.martingale_sub_integral_generator` and two corollaries | `ForMathlib/Probability/Martingale/Generator.lean` |
| Variance of the supremum of a Gaussian process (Problem 2.8(b)); variance at most the variance proxy (Problem 3.1(a)) | `ProbabilityTheory.IsGaussianProcess.variance_iSup_le`, `…HasSubgaussianMGF.variance_le` | `ForMathlib/Probability/Distributions/Gaussian/SupremumVariance.lean`, `…/Moments/SubGaussian/Variance.lean` |
| Poincaré inequalities of the Gamma, exponential and Laplace laws and the Dirichlet forms (Problem 2.9), from a weighted inequality on the line and from a bound on the hazard rate | `ProbabilityTheory.evariance_le_setLIntegral_deriv_sq_mul`, `…evariance_le_lintegral_deriv_sq_of_tail_le` | `ForMathlib/Probability/Moments/{WeightedPoincareReal,HazardRatePoincare}.lean`, `…/Distributions/{GammaPoincare,LaplacePoincare}.lean` |
| Poincaré inequality for weakly dependent variables (Problem 2.10), any measurable spaces | `ProbabilityTheory.one_sub_spectralRadius_mul_variance_le_sum_integral_variance` | `ForMathlib/Probability/DobrushinPoincare.lean` |
| Products in a geometric sum (Lemma 6.25) | `ENNReal.one_sub_mul_tsum_pow_mul_sqrt_log_prod_le` | `ForMathlib/Topology/Algebra/InfiniteSum/GeometricPartialSums.lean` |
| Entropy integral between two sums over entropy numbers (Remark 6.28), any decreasing `N`, with a counterexample to the printed upper bound | `Metric.tsum_mul_iInf_sub_iInf_le_lintegral`, `Metric.lintegral_le_tsum_mul_iInf_sub_iInf` | `ForMathlib/Topology/MetricSpace/EntropyNumberIntegralBounds.lean` |
| The logarithmic Sobolev constant tends to `0` for laws with a rare state (Remark 8.16) | `ProbabilityTheory.Kernel.tendsto_logSobolevConstant_const` | `ForMathlib/Probability/MarkovChain/LogSobolevDegeneration.lean` |
| Nelson's theorem (Theorem 8.9 with Example 8.13) for every function, real or with values in a normed space | `ProbabilityTheory.eLpNorm_integral_ouKernel_le_eLpNorm`, `…eLpNorm_ouSemigroup_le_eLpNorm_of_le` | `ForMathlib/Probability/OrnsteinUhlenbeck/Hypercontractivity.lean` |
| Derivative of an `Lᵖ` norm with a moving exponent, on any finite measure space; Gross's criterion; extension of kernel bounds from bounded functions to all functions | `MeasureTheory.hasDerivWithinAt_lpNorm_ofReal`, `…antitoneOn_lpNorm_ofReal`, `ProbabilityTheory.Kernel.Invariant.eLpNorm_integral_le_of_forall_mem_Icc` | `ForMathlib/MeasureTheory/Function/LpNormDerivative.lean`, `ForMathlib/Probability/Kernel/HypercontractiveExtension.lean` |
| Variance as an integral along the Ornstein–Uhlenbeck semigroup (Lemma 2.28 and Corollary 2.30), for Lipschitz functions | `ProbabilityTheory.variance_eq_integral_Ioi_ouSemigroup` | `ForMathlib/Probability/OrnsteinUhlenbeck/VarianceRepresentation.lean` |
| Gaussian `L¹`–`L²` inequality, constant 6/5 (Corollary 8.18), and the variance of the maximum, at most `12 / (5 (2 + log n))` (Example 8.20) | `ProbabilityTheory.variance_stdGaussian_le_sum_lpNorm_sq_div_log`, `…variance_iSup_stdGaussian_le` | `ForMathlib/Probability/OrnsteinUhlenbeck/L1L2Inequality.lean`, `ForMathlib/Probability/Distributions/Gaussian/MaximumVariance.lean` |
| Problem 8.11: when the Poincaré inequality can be improved; the variance is at least the squared norm of the mean gradient | `Real.concaveOn_inv_one_sub_log_div_two`, `ProbabilityTheory.variance_stdGaussian_le_sum_lpNorm_sq_div_log_sum`, `ProbabilityTheory.sq_norm_integral_fderiv_le_variance_stdGaussian`, `ProbabilityTheory.sum_sq_lpNorm_one_fderiv_le_variance_stdGaussian`, `ProbabilityTheory.sq_integral_fderiv_apply_le_variance_mul_variance` | `ForMathlib/Analysis/SpecialFunctions/InverseLogConcavity.lean`, `ForMathlib/Probability/OrnsteinUhlenbeck/L1L2Inequality.lean`, `ForMathlib/Probability/Distributions/Gaussian/IntegrationByParts/VarianceLowerBound.lean` |
| Abstract `L¹`–`L²` inequality (Theorem 8.17) for every finite reversible chain, constant `12 / (5 c)` | `ProbabilityTheory.Kernel.IsReversible.variance_le_sum_lpNorm_sq_div_log`, `…_of_abs_le` | `ForMathlib/Probability/MarkovChain/L1L2Inequality.lean` |
| Modulus of continuity of a sub-Gaussian process (Theorem 5.32, Remarks 5.33 and 5.34, Proposition 5.35), for all pairs at once and with no lower bound on covering numbers | `ProbabilityTheory.measure_exists_setLIntegral_coveringNumber_lt_sub_le`, `lintegral_iSup_ofReal_sub_div_setLIntegral_coveringNumber_le` | `ForMathlib/Probability/Moments/ModulusOfContinuity.lean` |
| Lipschitz processes: maximal inequalities (Lemmas 5.1 and 5.7) and improved chaining (Theorem 5.31) | `ProbabilityTheory.expectedSup_le_mul_lintegral_add_sqrt_log`, `…expectedSup_le_mul_lintegral_add_lintegral_sqrt_log` | `ForMathlib/Probability/Moments/LipschitzProcess.lean` |
| Entropy numbers against the entropy integral, whole and local, for any function in place of the covering number; nets | `Metric.tsum_sqrt_two_pow_mul_le_lintegral_sqrt_log`, `Metric.exists_nets_forall_exists_level_le` | `ForMathlib/Topology/MetricSpace/EntropyNumbers.lean` |
| Lévy's modulus of continuity of Brownian motion, upper bound (Example 5.37), from a modulus `δ ^ α √(log (c δ ^ (-d)))` for any space with a covering exponent | `ProbabilityTheory.IsBrownianReal.ae_exists_forall_abs_sub_le`, `ProbabilityTheory.measure_exists_rpow_mul_sqrt_log_lt_sub_le` | `ForMathlib/Probability/BrownianMotion/LevyModulus.lean`, `ForMathlib/Probability/Moments/HolderModulusOfContinuity.lean` |
| Maximum of `N` independent Gaussian variables from below, with probability `1 - exp (-N ^ b)` (Problem 5.1); Lévy's theorem with the sharp constant (Example 5.37) | `ProbabilityTheory.exists_measureReal_pi_gaussianReal_forall_lt_le`; Tau Ceti `ProbabilityTheory.IsBrownianReal.ae_tendsto_iSup_abs_sub_div_sqrt_mul_log` | `ForMathlib/Probability/Distributions/Gaussian/MaximumLowerBound.lean`; Tau Ceti `Probability/BrownianMotion/UniformModulus.lean` |
| Wasserstein law of large numbers on the line with rate `n ^ (-1/2)`, for pairwise independent variables of any law (Examples 5.15 and 5.28) | `MeasureTheory.lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le`, `…_le_of_Icc` | `ForMathlib/MeasureTheory/Measure/WassersteinEmpiricalRate.lean` |
| Variance of the maximum of `n` Gaussian variables from below, `1 / (100 log (4n))` (Example 8.20) | `ProbabilityTheory.inv_log_le_variance_iSup_stdGaussian` | `ForMathlib/Probability/Distributions/Gaussian/MaximumVarianceLowerBound.lean` |
| VC dimension `2 d` of the boxes in a product of `d` linear orders (Example 7.14); shattering by convex classes (Problem 7.13(a), (b)); combinatorial dimension of a linear space of functions (Example 7.28), of the functions of bounded variation on a linear order (Example 7.29), of the indicators of points (Example 7.41) and of the Lipschitz functions on a metric space (Example 7.42) | `Set.vcDimSet_range_Icc_pi`, `FunctionClass.shatters_iff_of_convex`, `FunctionClass.shatters_lipschitzWith_Icc_iff`, `FunctionClass.Shatters.card_le_finrank`, `FunctionClass.shatters_eVariationOn_le_iff` | `ForMathlib/Combinatorics/VCDimBoxes.lean`, `ForMathlib/Combinatorics/FatShatteringExamples.lean` |
| Bakry–Émery criterion, gradient bound and local Poincaré inequality are equivalent, for every real curvature (Problems 2.12, 2.13, Theorem 2.35); Poincaré inequality for finite chains | `tfae_bakryEmery`, `mul_self_sub_le_of_bakryEmery`, `ProbabilityTheory.Kernel.variance_le_of_bakryEmery` | `ForMathlib/Analysis/Semigroups/BakryEmery.lean`, `ForMathlib/Probability/MarkovChain/BakryEmery.lean` |
| Entropy of the Lipschitz functions (Lemma 5.16) for metric spaces with a linked net, and the exponential lower bound (Remark 5.17) from shattering | `BoundedContinuousFunction.coveringNumber_lipschitzWith_le`, `…two_pow_card_le_packingNumber_of_shatters` | `ForMathlib/Topology/MetricSpace/LipschitzEntropy.lean` |
| Fluctuations of first passage times for a family of paths with symmetries, and the circumference of a random torus in every dimension (Example 8.21) | `ProbabilityTheory.variance_firstPassageTime_le`, `…variance_torus_circumference_le_div_log` | `ForMathlib/Probability/Combinatorics/FirstPassagePercolation.lean` |
| Maxima under any cumulant bound `ψ` (Lemmas 5.1 and 5.2) | `ProbabilityTheory.integral_sup'_le_of_log_card_lt`, `…measureReal_exists_ge_le_of_log_card_add_lt` | `ForMathlib/Probability/Moments/CumulantMaximum.lean` |
| Bounded differences for blocks, vertex exposure and the chromatic number (Problem 3.10) | `ProbabilityTheory.iIndepFun.hasSubgaussianMGF_of_block_differences`, `SimpleGraph.measureReal_abs_chromaticNumber_sub_integral_ge_le` | `ForMathlib/Probability/Moments/BlockDifferences.lean`, `ForMathlib/Probability/Combinatorics/VertexExposure.lean` |
| Transport-entropy inequalities in dual form and as inf-convolution inequalities, for two measures and a general cost (Problem 4.14(b)) | `TauCeti.forall_transportCost_le_klDiv_iff`, `…_iff_iInf`, `TauCeti.forall_wassersteinEDist_rpow_le_iff_iInf` | `ForMathlib/Probability/InfConvolutionInequality.lean` |
| `T₂` implies a Poincaré inequality, on metric spaces with any bound for the descending slope (Problem 4.14(d)) | `TauCeti.evariance_le_of_forall_sq_wassersteinEDist_two_le`, `TauCeti.poincareInequality_of_forall_sq_wassersteinEDist_two_le` | `ForMathlib/Probability/TransportPoincare.lean` |
| Uniformly log-concave measures on a convex set, any norm: weighted Prékopa–Leindler, the `T₂` inequality, the log-Sobolev inequality and Gaussian concentration (Problem 3.19(d)) | `MeasureTheory.lintegral_exp_rpow_mul_lintegral_exp_rpow_le_of_strongConvexOn`, `MeasureTheory.sq_wassersteinEDist_two_le_of_strongConvexOn`, `MeasureTheory.integrable_and_hasSubgaussianMGF_of_strongConvexOn` | `ForMathlib/Probability/Moments/LogConcave/{WeightedPrekopaLeindler,TransportInequality,LogSobolev}.lean` |
| The Otto–Villani theorem by Gozlan's theorem; `T₂` implies logarithmic Sobolev inequalities for convex and concave functions, on metric spaces; concentration of concave functions (Problem 4.13) | Tau Ceti `MeasureTheory.Measure.LogSobolevInequality.wassersteinEDist_sq_le_klDiv`, `TauCeti.klDiv_tilted_le_of_forall_sub_le_left_mul_dist`, `…_right_mul_dist`, `ConcaveOn.hasSubgammaMGF_of_forall_sq_wassersteinEDist_two_le` | `ForMathlib/Probability/LogSobolevTransport.lean` |
| Expected supremum of a sum with sub-Gaussian weights and the combinatorial dimension, both directions (Problem 7.13(d), (e)); the dimension of a convex hull (Problem 7.13(f)) and of the hull of the point indicators (Problem 7.13(c)) | `ProbabilityTheory.expectedSup_sum_mul_le_of_shatters`, `FunctionClass.Shatters.ofReal_sum_integral_abs_le_expectedSup`, `…card_le_div_sq_of_convexHull`, `FunctionClass.shatters_convexHull_indicator_singleton_iff` | `ForMathlib/Probability/Moments/CombinatorialExpectedSup.lean`, `ForMathlib/Combinatorics/FatShatteringConvexHull.lean`, `…/FatShatteringExamples.lean` |
| Elton's theorem (Problem 7.14), for signs and for any sub-Gaussian vector of weights | `exists_finset_mul_sum_abs_le_norm_sum_smul`, `FunctionClass.shatters_strongDual_iff`, `ProbabilityTheory.expectedSup_strongDual_closedBall` | `ForMathlib/Combinatorics/EltonTheorem.lean`, `ForMathlib/Probability/Moments/ExpectedNorm.lean` |
| Expected maximum of i.i.d. variables, Gaussian case (Lemma 6.4) and Sudakov's inequality (Theorem 6.5) with the best constants | `ProbabilityTheory.iIndepFun.mul_one_sub_exp_sub_integral_negPart_le_integral_sup'`, `…sqrt_log_card_div_le_integral_sup'`, `…IsGaussianProcess.mul_sqrt_log_card_div_le_integral_sup'` | `ForMathlib/Probability/Distributions/Gaussian/ExpectedMaximum.lean`, `…/SharpExpectedMaximum.lean` |
| Majorizing measures in discrete and integral form (Problem 6.10) | `Metric.chainingFunctional_le_iSup_tsum_sqrt_log_measure`, `…chainingFunctional_le_iSup_lintegral_sqrt_log_measure`, `…iInf_iSup_lintegral_sqrt_log_measure_le_chainingFunctional`, `ProbabilityTheory.expectedSup_le_iSup_lintegral_sqrt_log_measure`, `…IsGaussianProcess.iInf_iSup_lintegral_sqrt_log_measure_le_expectedSup` | `ForMathlib/Topology/MetricSpace/MajorizingMeasure.lean`, `ForMathlib/Probability/Moments/LabelledChaining.lean`, `ForMathlib/Probability/Distributions/Gaussian/MajorizingMeasure.lean` |
| Super-Sudakov inequality for all radii up to a quarter of the separation (Problem 6.4), with sorted remainders (Corollary 6.17); super-chaining (Proposition 6.18, Lemma 6.19) | `ProbabilityTheory.IsGaussianProcess.mul_integral_sup'_add_le_integral_sup'_biUnion`, `…hasSeparatedGrowthAt_expectedSup`, `Metric.HasSeparatedGrowthOn.exists_equiv_fin`, `ProbabilityTheory.expectedSup_iUnion_le`, `…IsGaussianProcess.expectedSup_iUnion_le_iSup_sqrt_log` | `ForMathlib/Probability/Distributions/Gaussian/SeparatedUnion.lean`, `…/SuperSudakov.lean`, `ForMathlib/Topology/MetricSpace/PartitioningScheme.lean`, `ForMathlib/Probability/Moments/SuperChaining.lean` |
| Wasserstein law of large numbers in any dimension, upper bounds (Problem 5.11(d)) and lower bounds (Problem 5.11(e), (f)) | `MeasureTheory.wassersteinEDist_one_le_sum_mul_sum_abs_sub`, `…lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_setLIntegral`, `…_le_of_two_lt`, `…rpow_mul_rpow_le_wassersteinQuantizationError` | `ForMathlib/MeasureTheory/Measure/WassersteinMultiscale.lean`, `…EmpiricalCovering.lean`, `…EmpiricalDimension.lean`, `…QuantizationLowerBound.lean` |
| Covering numbers of intervals and images (Problems 5.5(b), 5.7), necessity of the dimension in Johnson-Lindenstrauss (5.4), entropy integral and sum (5.9) | `Real.coveringNumber_Icc`, `Metric.coveringNumber_image_le`, `Orthonormal.log_card_le_finrank_mul_log`, `MeasureTheory.mul_tsum_zpow_mul_le_setLIntegral_Ioi_and_le` | `ForMathlib/Topology/MetricSpace/CoveringNumberInterval.lean`, `…/CoveringNumberImage.lean`, `ForMathlib/Analysis/Normed/Module/DistortionLowerBound.lean`, `ForMathlib/MeasureTheory/Integral/GeometricRiemannSum.lean` |
| Maxima of independent variables with any laws: union, tail, mean (Problem 5.1(a)–(d)), Gaussian tail (e), limit in probability (g) | `ProbabilityTheory.iIndepSet.mul_min_one_sum_le_measureReal_biUnion`, `…iIndepFun.mul_one_sub_exp_neg_sum_sub_le_integral_sup'`, `…exp_neg_mul_sq_div_le_measureReal_Ici`, `…tendstoInMeasure_sup'_div_sqrt_two_mul_log` | `ForMathlib/Probability/IndependentUnion.lean`, `ForMathlib/Probability/Distributions/Gaussian/MaximumConvergence.lean` |
| Johnson–Lindenstrauss lemma in any real inner product space (Problem 5.3), from Tau Ceti's lemma for vectors | `exists_continuousLinearMap_forall_norm_sub_le` | `ForMathlib/Analysis/InnerProductSpace/JohnsonLindenstrauss.lean` |
| Entropy of the Lipschitz functions on a connected space and in dimension `d` (Problem 5.8(a)); numbering of a finite closed cover | `BoundedContinuousFunction.coveringNumber_lipschitzWith_eq_zero_le_exp`, `Finset.exists_enumeration_of_iUnion_eq_univ` | `ForMathlib/Topology/MetricSpace/LipschitzEntropy.lean`, `ForMathlib/Topology/Connected/FiniteClosedCover.lean` |
| Covering numbers at small radii and divergence of the entropy integral (Problem 5.11(b), (c)) | `Metric.tendsto_externalCoveringNumber_nhdsGT_zero`, `BoundedContinuousFunction.lintegral_sqrt_log_externalCoveringNumber_lipschitzWith_eq_zero_eq_top` | `ForMathlib/Topology/MetricSpace/CoveringNumberSmallRadius.lean`, `…/EntropyIntegralDivergence.lean` |
| Sums of products of independent variables over overlapping index sets: joint moments, variance, normal approximation (Problem 9.8(a)–(e), stated there for triangles) | `ProbabilityTheory.iIndepFun.integral_prod_abs_sub_le`, `…variance_sum_prod_eq`, `…wassersteinEDist_map_sum_prod_le` | `ForMathlib/Probability/Moments/OverlappingProducts.lean`, `ForMathlib/Probability/Distributions/Gaussian/OverlappingProductsNormalApproximation.lean` |
| Cliques of `G(n, p)`: mean and variance for any size; triangles: rate `C / (n p)`, and the central limit theorem holds if and only if `n p → ∞` (Problem 9.8(a), (e)–(g)) | `SimpleGraph.variance_ncard_cliqueSet_binomialRandom`, `SimpleGraph.wassersteinEDist_ncard_cliqueSet_three_le`, `SimpleGraph.tendstoInDistribution_ncard_cliqueSet_three_iff` | `ForMathlib/Probability/Combinatorics/CliqueCount.lean`, `…/TriangleCountNormalApproximation.lean` |
| Weak limits of laws on separated sets; convergence in `W_p` implies weak convergence, without moments | `MeasureTheory.ProbabilityMeasure.not_tendsto_of_pairwise_le_edist`, `MeasureTheory.tendsto_probabilityMeasure_of_tendsto_wassersteinEDist` | `ForMathlib/MeasureTheory/Measure/SeparatedSupport.lean`, `…/WassersteinWeakConvergence.lean` |
| Stein–Chen method (Problem 9.9): law and generator of the immigration-death process, Stein equation for sequences with bounded increments, Poisson approximation in `W₁` and total variation, law of small numbers | `ProbabilityTheory.immigrationDeathLaw`, `…hasDerivAt_integral_immigrationDeathLaw_exp_neg`, `…exists_poisson_stein_solution`, `…iIndepFun.wassersteinEDist_one_sum_bernoulli_le` | `ForMathlib/Probability/Distributions/Poisson/ImmigrationDeath.lean`, `…/SteinLipschitz.lean` |
| Normal approximation under local dependence with third moments; multilinear sums of independent variables; Problem 9.11(b), (c) for any permutation without short cycles | `ProbabilityTheory.wassersteinEDist_map_sum_le_of_isDependencyGraph`, `…iIndepFun.wassersteinEDist_map_sum_mul_finsetProd_le`, `…tendstoInDistribution_sum_mul_comp_perm` | `ForMathlib/Probability/Distributions/Gaussian/LocalDependenceThirdMoment.lean`, `…/MultilinearNormalApproximation.lean`, `ForMathlib/Probability/Moments/MultilinearMonomials.lean` |
| Bounded perturbations (Problem 3.20): entropy and variance under a change of measure, Holley–Stroock theorem on any normed space, potentials close to a quadratic function in any dimension | `MeasureTheory.Measure.entropy_le_mul_entropy_of_le_smul`, `…LogSobolevInequality.tilted`, `…PoincareInequality.tilted`, `MeasureTheory.logSobolevInequality_tilted_volume_of_mem_Icc` | `ForMathlib/Probability/BoundedPerturbation.lean`, `ForMathlib/MeasureTheory/Measure/TiltedComparison.lean` |
| One-sided Efron–Stein inequality; convex Poincaré and modified log-Sobolev inequalities (Problems 2.5, 3.15) for vectors in convex sets of any normed spaces; Lipschitz functions of sums of independent vectors and Hoeffding's inequality in a Hilbert space (Problems 2.1, 3.9) | `ProbabilityTheory.evariance_pi_le_sum_lintegral_sq_max`, `ProbabilityTheory.memLp_and_variance_pi_le_sum_integral_of_convexOn_update`, `ProbabilityTheory.memLp_and_variance_pi_le_of_convexOn_update`, `ProbabilityTheory.iIndepFun.variance_comp_sum_le`, `…iIndepFun.measureReal_le_norm_sum_le` | `ForMathlib/Probability/OneSidedEfronStein.lean`, `…/ConvexPoincare.lean`, `…/Moments/IndependentSum/NormSumConcentration.lean` |
| Azuma–Hoeffding with random widths, also uniformly in time (Problem 3.11); converse of Herbst's argument (3.12); modified log-Sobolev inequality with the constant 1/8 and bounded differences in quadratic mean (3.13 (d)); exponential Poincaré inequality (3.16) | `ProbabilityTheory.measureReal_exists_le_sum_range_and_sum_sq_le_le`, `ProbabilityTheory.HasSubgaussianMGF.entropy_exp_mul_le`, `ProbabilityTheory.hasSubgaussianMGF_sub_integral_pi_of_mem_Icc`, `ProbabilityTheory.integral_exp_sub_integral_le_of_entropy_le` | `ForMathlib/Probability/Moments/SubGaussian/AzumaPredictable.lean`, `…/Moments/EntropyExpBounds.lean`, `…/QuadraticMeanDifferences.lean` |
| Norms of Gaussian vectors in a separable Banach space: sub-Gaussian with the largest variance as proxy, exact exponent in the Landau–Shepp–Marcus–Fernique theorem, mean and medians (Problem 3.18) | `ProbabilityTheory.IsGaussian.hasSubgaussianMGF_norm_sub_integral`, `ProbabilityTheory.IsGaussian.integrable_exp_mul_sq_norm_iff`, `ProbabilityTheory.HasSubgaussianMGF.abs_sub_le_of_isMedian` | `ForMathlib/Probability/Distributions/Gaussian/NormConcentration.lean`, `…/Moments/MaximalVariance.lean`, `…/Moments/SubGaussian/Quantile.lean` |
| Tail bounds, quadratic exponential moments and the sub-Gaussian property (Problem 3.1); maxima of sub-Gaussian variables (3.5); order statistics and spacings (2.4); bin packing (2.3, 3.6) | `MeasureTheory.integral_exp_mul_le_of_measureReal_le`, `ProbabilityTheory.hasSubgaussianMGF_of_integral_exp_sq_div_le`, `ProbabilityTheory.tendsto_measureReal_exists_ge_of_hasSubgaussianMGF`, `ProbabilityTheory.memLp_and_variance_orderStatistic_le`, `ProbabilityTheory.hasSubgaussianMGF_binPackingNumber` | `ForMathlib/Probability/Moments/IntegrableExpOfTail.lean`, `…/Moments/SubGaussian/QuadraticExponentialMoment.lean`, `…/Moments/SubGaussian/MaximumTail.lean`, `…/OrderStatisticVariance.lean`, `…/Combinatorics/BinPacking.lean` |
| Sharpness of Hoeffding's lemma (Problem 3.2); moment bounds against Chernoff bounds (3.3); suprema of functions with bounded differences, uniform deviations (3.7, 3.8); balls and bins (4.7) | `ProbabilityTheory.hasSubgaussianMGF_two_point_iff`, `ProbabilityTheory.iInf_moment_le_exp_mul_mgf`, `ProbabilityTheory.hasSubgaussianMGF_iSup_of_bounded_differences`, `ProbabilityTheory.hasSubgaussianMGF_card_image`, `ProbabilityTheory.hasSubgaussianMGF_card_compl_image` | `ForMathlib/Probability/Moments/SubGaussian/HoeffdingSharp.lean`, `…/Moments/MomentChernoff.lean`, `…/SupremumBoundedDifferences.lean`, `…/Combinatorics/DistinctValues.lean` |
| Isoperimetric inequalities and concentration of Lipschitz functions; tails about the mean and about a median (Problem 4.2) | `MeasureTheory.forall_measureReal_compl_thickening_le_iff`, `MeasureTheory.measureReal_integral_add_le_le_of_median`, `MeasureTheory.measureReal_median_add_le_le_of_integral` | `ForMathlib/Probability/Concentration/Isoperimetry.lean` |
| Positive association and Harris' inequality for products over any index set (a step towards Problem 2.11 (c)) | `ProbabilityTheory.IsPositivelyAssociated.infinitePi`, `ProbabilityTheory.IsPositivelyAssociated.measure_mul_le_of_isUpperSet`, `MeasureTheory.Integrable.tendsto_integral_norm_integral_piecewise_sub` | `ForMathlib/Probability/PositiveAssociation.lean`, `ForMathlib/MeasureTheory/Function/FiniteCoordinateApproximation.lean` |
| Criteria for positive association; Pitt's theorem: a Gaussian vector is positively associated if and only if its covariances are nonnegative (Problem 2.11 (c)) | `ProbabilityTheory.IsPositivelyAssociated.of_forall_continuous`, `ProbabilityTheory.integral_mul_integral_le_multivariateGaussian_of_sum_nonneg`, `ProbabilityTheory.HasGaussianLaw.isPositivelyAssociated_map_iff` | `ForMathlib/Probability/PositiveAssociationCriteria.lean`, `ForMathlib/Probability/Distributions/Gaussian/PositiveAssociation.lean` |
| Positive association follows from the finite-dimensional marginals, any index set; Pitt's theorem for Gaussian processes | `ProbabilityTheory.IsPositivelyAssociated.of_forall_map_restrict`, `ProbabilityTheory.IsGaussianProcess.isPositivelyAssociated_map` | `ForMathlib/Probability/PositiveAssociationMarginals.lean` |
| Shortest closed tour through random points: `16`-subgaussian in the unit square for every `n`, mean of order `√n` (Problem 4.8) | `ProbabilityTheory.iIndepFun.hasSubgaussianMGF_minTourLength`, `ProbabilityTheory.sqrt_card_div_le_integral_minTourLength`, `ProbabilityTheory.integral_minTourLength_le` | `ForMathlib/Probability/Combinatorics/TravellingSalesman.lean` |
| Comparison of the shortest tours of two families of points in a pseudometric space (Problem 4.8(f), (g)) | `minTourLength_le_add_two_mul_sum`, `minTourLength_sub_le_sum_indicator` | `ForMathlib/Topology/MetricSpace/ShortestTour.lean` |
| Tours with a bounded sum of squared steps in triangles and rectangles (Problem 4.8(c)-(e)) | `exists_perm_sum_dist_sq_le_of_triangle`, `exists_perm_sum_dist_sq_le_of_rectangle` | `ForMathlib/Analysis/InnerProductSpace/SquaredTour.lean` |
| Convexity is needed for dimension-free concentration of random signs: the distance to a half cube has variance at least `3/64 √n` (Problem 4.9) | `ProbabilityTheory.le_variance_infDist_halfCube`, `ProbabilityTheory.not_exists_forall_lipschitzWith_hasSubgaussianMGF` | `ForMathlib/Probability/Concentration/DistanceToHalfCube.lean` |
| Sub-Gaussian variables under a mixture; Azuma's inequality and the martingale method along a trajectory; bounded differences for Markov chains, with time-dependent weights and contraction rates (Problem 4.5) | `ProbabilityTheory.HasSubgaussianMGF.comp_of_ae`, `ProbabilityTheory.hasSubgaussianMGF_sub_integral_partialTraj`, `ProbabilityTheory.hasSubgaussianMGF_sub_integral_chainPath`, `…_of_doeblin` | `ForMathlib/Probability/Moments/SubGaussian/Mixture.lean`, `ForMathlib/Probability/Kernel/IonescuTulcea/PartialTrajStep.lean`, `ForMathlib/Probability/Concentration/MarkovChainBoundedDifferences.lean` |
| Kantorovich duality and the Bobkov–Götze theorem for the weighted Hamming cost; the transportation inequality for Markov chains (Problem 4.5(c)) | `MeasureTheory.isLUB_ofReal_integral_sub_integral_of_bounded_differences`, `ProbabilityTheory.forall_hasSubgaussianMGF_iff_forall_transportCost_le`, `ProbabilityTheory.iInf_sum_measure_ne_chainPath_le_of_doeblin` | `ForMathlib/Probability/Concentration/BoundedDifferencesTransport.lean`, `ForMathlib/Probability/Concentration/MarkovChainBoundedDifferences.lean` |
| Measurable maximal couplings of kernels, the coupling of three kernels, one step of the coupling of a Markov chain with an arbitrary process (Problem 4.5(a), (b)) | `ProbabilityTheory.Kernel.exists_isCoupling_measure_ne_eq`, `ProbabilityTheory.Kernel.exists_isMarkovKernel_isCoupling_isCoupling`, `ProbabilityTheory.Kernel.exists_isMarkovKernel_measureReal_ne_le_of_doeblin` | `ForMathlib/Probability/Kernel/MaximalCoupling.lean` |
| The dual logarithmic Sobolev inequality characterizes sub-Gaussian variables, with the optimal constant (Problem 4.1) | `ProbabilityTheory.hasSubgaussianMGF_sub_iff_sq_integral_sub_mul_exp_le` | `ForMathlib/Probability/Moments/EntropyExpBounds.lean` |
| Dual Sudakov inequality for bounded sets, covering by translates of a convex body, mean width; Sudakov's inequality from it with the constant 27 (Problem 6.3); norms of Gaussian matrices from below (6.1 (a)) | `ProbabilityTheory.exists_finset_subset_add_smul_log_card_le`, `ProbabilityTheory.exists_finset_forall_norm_sub_le_log_card_le`, `TauCeti.Probability.sqrt_card_add_card_div_pi_le_integral_l2_opNorm_toMatrix` | `ForMathlib/Probability/Distributions/Gaussian/DualSudakov.lean`, `ForMathlib/MeasureTheory/Measure/MaximalDisjointFamily.lean`, `ForMathlib/Probability/RandomMatrix/GaussianSingularValues.lean` |
| `L^q` Poincaré inequalities from the logarithmic Sobolev inequality, for measures on normed spaces, reversible chains, products and the cube (Problem 8.5); concentration of functions with a bounded higher derivative (8.6) | `MeasureTheory.Measure.LogSobolevInequality.memLp_and_lpNorm_sub_integral_sq_le`, `ProbabilityTheory.lpNorm_sub_integral_pi_bool_sq_le`, `ProbabilityTheory.measureReal_le_abs_sub_integral_le_exp_of_iteratedDeriv` | `ForMathlib/Probability/LogSobolevMoments.lean`, `ForMathlib/Probability/MarkovChain/LogSobolevMoments.lean`, `ForMathlib/Probability/HigherOrderConcentration.lean` |
| Replacement of the factors of a product measure on any measurable spaces; the Lindeberg method of any order, with moments which need not be equal (Problems 9.1 (a), 9.2 (a)); fast rates in the central limit theorem (9.2 (b)); integrability from the pure partial derivatives of order `m` | `MeasureTheory.norm_integral_pi_sub_integral_pi_le_sum`, `ProbabilityTheory.norm_integral_pi_sub_integral_pi_le_of_norm_iteratedDeriv_le`, `ProbabilityTheory.norm_integral_comp_inv_sqrt_mul_sum_sub_integral_gaussianReal_le`, `exists_forall_norm_le_mul_prod_one_add_abs_pow` | `ForMathlib/MeasureTheory/Measure/PiReplacement.lean`, `ForMathlib/Probability/Moments/IndependentSum/LindebergMoments.lean`, `ForMathlib/Probability/Distributions/Gaussian/MomentMatchingCLT.lean`, `ForMathlib/Analysis/Calculus/SeparateGrowth.lean` |
| Universality of the ground state energy of the Sherrington–Kirkpatrick model with the rate `n^(-1/6)` (Problem 9.3 (b)) | `SpinGlasses.abs_integral_min_sk_sub_gaussian_le` | `SpinGlasses/GroundStateUniversality.lean` |
| Problem 3.17: the relative entropy at time `t` through the reversed chain, and the equivalence of a modified logarithmic Sobolev inequality with its decay, without reversibility; the output density of a kernel is the posterior mean | `ProbabilityTheory.Kernel.Invariant.forall_mul_entropy_le_iff_klDiv_le`, `ProbabilityTheory.comp_withDensity_eq_withDensity_posterior`, `MeasureTheory.Measure.klDiv_withDensity_ofReal_eq_ofReal_entropy` | `ForMathlib/Probability/MarkovChain/RelativeEntropyDecay.lean`, `ForMathlib/Probability/Kernel/PosteriorDensity.lean`, `ForMathlib/InformationTheory/KullbackLeibler/Entropy.lean` |
| Problem 5.14: the law of the iterated logarithm, upper half for sub-Gaussian submartingales and equality for Gaussian variables; the sub-Gaussian maximal inequality; convex functions of Banach-valued martingales | `MeasureTheory.ae_eventually_lt_mul_sqrt_log_log`, `ProbabilityTheory.iIndepFun.ae_limsup_sum_gaussian_div_sqrt_log_log_eq_one`, `MeasureTheory.Submartingale.measureReal_exists_mem_le_le_exp`, `MeasureTheory.Martingale.submartingale_comp_convexOn` | `ForMathlib/Probability/IteratedLogarithm.lean`, `ForMathlib/Probability/Martingale/{SubGaussianMaximal,ConvexFunction}.lean` |
| Problem 5.15: penalized maxima, with the exact condition for additive penalties (part (b) is false as stated) | `ProbabilityTheory.iIndepFun.ae_bddAbove_range_gaussian_div_iff`, `…ae_bddAbove_range_gaussian_sub_iff`, `…not_ae_bddAbove_range_gaussian_sub_sqrt_log`, `…ae_bddAbove_range_iff` | `ForMathlib/Probability/Distributions/Gaussian/PenalizedMaximum.lean`, `ForMathlib/Probability/Independence/AlmostSureUpperBound.lean` |
| Problem 6.5(a),(b),(d): the corners of a rectangle: width, entropy integral, Sudakov's bound | `OrthonormalBasis.gaussianWidth_abs_inner_eq`, `….lintegral_sqrt_log_coveringNumber_abs_inner_eq_le`, `….mul_sqrt_log_coveringNumber_abs_inner_eq_le` | `ForMathlib/Probability/Distributions/Gaussian/RectangleProcess.lean` |
| Problems 6.6, 6.7(c), 6.9: the sequence `g n / √(1 + log n)`: bounded supremum, infinite global and local entropy integrals, a labelled net | `ProbabilityTheory.expectedSup_logarithmicSequence_le`, `….iSup_lintegral_sqrt_log_externalCoveringNumber_logarithmicSequence_eq_top`, `….chainingFunctional_logarithmicSequence_le` | `ForMathlib/Probability/Distributions/Gaussian/LogarithmicSequence.lean`, `ForMathlib/Topology/MetricSpace/OrthogonalSequenceEntropy.lean` |
| Problems 6.7(a), 6.8: chaining with local covering numbers; the chaining functional is bounded by entropy integrals | `ProbabilityTheory.expectedSup_le_iSup_lintegral_sqrt_log_externalCoveringNumber_closedBall`, `Metric.chainingFunctional_le_iSup_lintegral_externalCoveringNumber_closedBall` | `ForMathlib/Topology/MetricSpace/LocalEntropyChaining.lean`, `ForMathlib/Probability/Moments/LabelledChaining.lean` |
| Problem 6.7(b): a Gaussian process for which the local entropy bound is sharp and the entropy integral is not | `ProbabilityTheory.exists_isGaussianProcess_local_entropy_sharp`, `Metric.lintegral_sqrt_log_externalCoveringNumber_closedBall_le_of_cluster`, `Metric.ofReal_div_four_le_lintegral_sqrt_log_externalCoveringNumber_of_cluster` | `ForMathlib/Topology/MetricSpace/ClusterEntropy.lean`, `ForMathlib/Probability/Distributions/Gaussian/ClusteredProcess.lean` |
| Problem 7.16(a)-(d): covering numbers in the supremum norm from the fat-shattering dimension | `FunctionClass.log_card_le_of_forall_exists_le_abs_sub`, `FunctionClass.exists_finset_cover_forall_abs_sub_lt`, `MeasureTheory.Measure.IsMedian.lintegral_abs_sub_rpow_le` | `ForMathlib/Combinatorics/FatShatteringSupNorm.lean`, `ForMathlib/Probability/Moments/MedianSmallDeviation.lean` |
| Problem 7.17: iteration of Sudakov's inequality over the scales | `Metric.HasSeparatedGrowthAt.log_externalCoveringNumber_le`, `ProbabilityTheory.IsGaussianProcess.log_externalCoveringNumber_le_sum_expectedSup`, `ProbabilityTheory.log_externalCoveringNumber_le_of_subset_closedBall` | `ForMathlib/Topology/MetricSpace/EntropyIteration.lean`, `ForMathlib/Probability/Distributions/Gaussian/LocalModulusEntropy.lean` |
| Problem 9.4(a)-(d): convergence through subsequences, vague compactness | `tendsto_of_forall_strictMono_tendsto_eq`, `MeasureTheory.exists_strictMono_hasVagueLimit`, `MeasureTheory.hasVagueLimit_of_forall_strictMono` | `ForMathlib/Topology/SubseqTendsto.lean`, `ForMathlib/MeasureTheory/Measure/VagueSubsequence.lean` |
| Lemma 9.21, Problem 9.10: the covariance identity for the Ornstein-Uhlenbeck potential | `ProbabilityTheory.covariance_eq_integral_inner_gradient_ouPotential`, `….lintegral_sq_enorm_fderiv_ouPotential_le` | `ForMathlib/Probability/OrnsteinUhlenbeck/CovariancePotential.lean` |
| Problem 6.12: separated trees are equivalent to packing trees and to the chaining functional | `Metric.packingFunctional_le_separatedFunctional`, `Metric.separatedFunctional_le_chainingFunctional`, `Metric.separatedFunctional_le_packingFunctional` | `ForMathlib/Topology/MetricSpace/SeparatedTree.lean` |
| Problem 6.13(a),(b): nested families of sets and ultrametrics | `PseudoMetric.exists_isUltra_of_nested`, `PseudoMetric.exists_isUltra_of_finite_nested`, `IsUltrametricDist.diam_closedBall_dist` | `ForMathlib/Topology/MetricSpace/UltrametricTree.lean` |
| Problem 6.13(c): the size of a Gaussian process comes from a finite set close to an ultrametric space | `Metric.chainingFunctional_le_iSup_hasUltrametricDistortion`, `ProbabilityTheory.IsGaussianProcess.exists_hasUltrametricDistortion_le`, `ProbabilityTheory.iIndepFun.mul_expectedSup_finset_lt_expectedSup` | `ForMathlib/Topology/MetricSpace/UltrametricSubset.lean`, `ForMathlib/Probability/Distributions/Gaussian/UltrametricSubset.lean` |
| Problem 5.12(e) is false with `o_P`; the empirical law of a uniform sample is far from the law with high probability | `ProbabilityTheory.exists_isCompact_rpow_le_integral_of_isMinOn_empiricalMean`, `ProbabilityTheory.one_sub_exp_le_measureReal_exists_le_frequency_sub` | `ForMathlib/Probability/{EmpiricalRiskRateSharp,UniformLawLowerTail}.lean` |
| Problems 5.12, 5.13: empirical risk minimization, excess risk under a margin condition | `ProbabilityTheory.measure_exists_excess_lt_le`, `ProbabilityTheory.measure_exists_rpow_lt_excess_le`, `ProbabilityTheory.measure_pi_exists_rpow_lt_excessRisk_le`, `ProbabilityTheory.lintegral_excessRisk_le` | `ForMathlib/Probability/ExcessRisk.lean`, `ForMathlib/Probability/EmpiricalRiskMinimization.lean`, `ForMathlib/Probability/Moments/ContinuousProcessChaining.lean` |
## Available already (not redone)

Tau Ceti: Efron–Stein (Theorem 2.3), Gaussian Poincaré (Cor. 2.27), Gaussian log-Sobolev
(Theorem 3.24), Herbst, Bobkov–Götze (Theorem 4.8), transportation and Marton, Kantorovich duality,
Talagrand's convex distance, Slepian and Sudakov–Fernique (Theorem 6.8), Gordon, Sudakov
minoration (Theorem 6.5), Dudley (Theorem 5.24), Borell–TIS, Sauer–Shelah and VC dimension,
Lindeberg replacement (Theorem 9.2), second-order Poincaré (Theorem 9.20), uniform Boolean cube
(hypercontractivity, KKL, Friedgut), Markov diffusion triples and the Ornstein–Uhlenbeck semigroup.
For Chapter 9 also: Wigner's semicircle law under Lindeberg's condition
(`wigner_semicircle_in_probability_of_lindeberg`, sharper than Theorem 9.4), Proposition 9.8
(`RandomMatrix/ResolventReplacement.lean`), Stein's method in dimension one (Problem 9.7, Proposition 9.17:
`Gaussian/Stein/`), and the limit form of Proposition 9.25 with its variance
(`gaussianEnsemble_linear_statistic_clt`).
LML: the mean form with the empirical Rademacher complexity
(`integral_iSup_gap_le_two_mul_integral_empiricalRademacherComplexity`), now a corollary of the above.

## Unifications made

* `MeasureTheory.hasDerivWithinAt_integral_pi_mixture` (derivative along `(1-ε)Q + εQ'`) is now a
  corollary of the general Russo formula; `tendsto_integral_pi_piecewise_mixture`, used only by the
  old proof, is deleted.
* `TauCeti.Reliability.reliability` is identified with the multilinear extension of an indicator.
* The Margulis–Russo file works through the cube representation, so the derivative, the Poincaré
  inequality and the independence statement are each one application of a general lemma.

* The private swap lemma of `RademacherGeneralization.lean` was a copy of Tau Ceti's
  `measurePreserving_swapCoordsEquiv`; it is deleted.
* `abs_iSup_le`, `abs_iSup_sub_iSup_le` and `bddAbove_range_of_abs_le` are in
  `ForMathlib/Order/ConditionallyCompleteLattice/RealSupBounds.lean`, replacing private copies.

* Three proofs that the supremum of a countable dominated family is integrable are now one lemma,
  `MeasureTheory.integrable_iSup_of_abs_le`, with an integrable envelope
  (`ForMathlib/MeasureTheory/Integral/IntegrableISup.lean`).
* Private copies of sum bounds in the symmetrization files now use
  `ForMathlib/Data/Finset/SumBound.lean`, and the sign invariance of symmetric product laws uses
  `MeasureTheory.measurePreserving_units_zsmul_pi`.
* The private Hoeffding lemma of `SampleExtraction.lean` was a copy of
  `hasSubgaussianMGF_sum_comp_pi`; it is deleted, and that lemma now asks only for an
  a.e.-measurable function.
* Two hand-built empirical measures are Tau Ceti's `empiricalFiniteMeasure`.
* Countably many bounded functions attain their suprema on a countable subset of the index set
  (`exists_countable_forall_ciSup_eq`, `ForMathlib/Topology/Order/CountableSubfamilySup.lean`).
* The passage from a bound on separated finite sets to a finite cover is one lemma for any
  symmetric irreflexive relation (`exists_finset_cover_of_log_card_le`,
  `ForMathlib/Data/Finset/MaximalPairwise.lean`), used for the bounded covering numbers and for the
  iteration.
* The partial sums of `√(2 ^ n)` are bounded once, in
  `ForMathlib/Topology/Algebra/InfiniteSum/SqrtTwoPow.lean`; the private copy in the entropy integral
  file is deleted.
* The super-Sudakov, partitioning and packing arguments meet in one growth condition,
  `Metric.HasSeparatedGrowthAt`, for functionals on subsets of any pseudometric space.
* The number of multi-indices of degree at most `m` is proved once
  (`Finset.card_biUnion_range_succ_piAntidiag`), used by the depth chapter and by the count of
  lattice points of the `ℓ¹` ball.
* The count of ordered pairs above an unordered pair is proved once (`Sym2.card_filter_mk_eq_le_two`,
  `ForMathlib/Algebra/BigOperators/Sym2Sum.lean`); `SupLinearForm.lean` had it inline.
* The mean norm of Gaussian matrices is one bound for random operators with sub-Gaussian bilinear
  forms, whatever the dependence between the entries; it follows from the moment bound of the
  same file, and replaces a separate treatment of linear images of Gaussian vectors.
* `NTK.integral_quadForm_sq_stdGaussian` is derived from `variance_quadForm_pi_gaussianReal`, which is
  itself Tau Ceti's variance of a Gaussian quadratic form
  (`Gaussian/StandardVector/QuadraticFormMoments.lean`).
* Differentiation under the integral with a global bound (`DominatedFDeriv.lean`) uses
  `contDiff_one_integral_of_dominated`, and the growth bound of Lipschitz functions uses
  `LipschitzWith.norm_le_max_mul_one_add_norm`.
* `UnitBallNet.lean`: the packing bound and the net of a ball are deleted, since Tau Ceti has both
  (`card_le_of_le_dist_of_subset_closedBall`, `exists_finset_isCover_of_subset_closedBall`); the
  net of `5 ^ d` points and the operator norm bounds are derived from them.
* The covering number of a snowflaked space in `HolderModulusOfContinuity.lean` is a case of
  `Metric.coveringNumber_image_le`.
* The numbering of a finite cover (`FiniteClosedCover.lean`) is a case of a lemma on relations,
  `Finset.exists_enumeration_of_forall_ssubset`.
* The bound for the maximum of independent variables holds for events `X t ∈ B t` in any measurable
  spaces. `Real.prod_one_sub_le_exp_neg_sum`, for factors `1 - p i` with `p i ≤ 1`, replaces the
  same estimate in `IndependentUnion.lean` and `PiHitting.lean`.
* `iIndepFun.integral_finsetProd`, the mean of a finite product of independent variables, now
  also proves `integral_prod_infinitePi`.
* `tendsto_probabilityMeasure_of_tendsto_transportCost_edist_sq` is the case `p = 2` of the statement
  for `W_p`, and no longer needs a countably generated filter.
* The number of clauses that meet the removed sites in one site (Talagrand, Section 6.4) follows
  from `Finset.card_filter_powersetCard_inter_eq`, which counts the subsets with a given trace.

## Kept, with reasons

* The normal approximation for overlapping products applies to the copies of any fixed graph; only
  triangles are carried out. Weights in front of the products have no caller. The constants are not
  optimized, and the condition uses sets of at most `3 k` indices, which the proof needs.
* The factors have values in `[0, 1]`, since the proof compares a product with the product over a
  larger set. The exact covariance needs the values `0` and `1`, for which `ξ ^ 2 = ξ`.
* `integral_ncard_edgeSet_binomialRandom` (number of edges) is close to the case `r = 2` of the
  mean number of cliques. It is kept with its own short proof, because edges are not stated as cliques.
* The numbering of a finite cover is for closed sets, which the closed balls of the covering numbers
  need. The version for open sets has no caller.
* The constant `18` in the entropy of the Lipschitz functions in dimension `d` is not optimized.

* The multi-scale Wasserstein bound is for `W_1`, by duality. Boissard and Le Gouic (Proposition
  1.1) have `W_p`, which needs an explicit coupling along the tree; no caller.
* The one-scale bound `lintegral_transportCost_edist_empiricalMeasure_le`
  (`TransportCostEmpiricalLLN.lean`) is kept: it is for pseudo-emetric spaces and has callers. In a
  metric space the multi-scale bound improves its factor `m` (number of cells) to `√m`.

* Symmetrization: the class is countable (measurability of the suprema). The functions have
  integrable envelopes, and `Φ` of the signed suprema must be integrable for the right-hand side to
  be meaningful.
* Symmetrization: all coordinates take values in one type `Z` (as Tau Ceti's swap lemma does).
  Coordinates of different types are covered by `Z := Σ i, Z i`; not stated, no caller.
* Symmetrization: finitely many coordinates and uniform signs.

* Tau Ceti's `eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow` replaces the interpolation inequality that
  was first written here.
* `LpNormInterpolation.lean` supplies `sq_lpNorm_two_eq_integral_norm_sq` to the Markov chain and
  cube files; variance decay uses `gronwall_exponential_decay_Icc`.
* `map_inter_setBernoulli` moved from `BinomialRandomGraph.lean` to
  `ForMathlib/Probability/Distributions/SetBernoulli.lean`, next to the new
  `map_image_setBernoulli` (any injective map).
* `4 (√a - √b)² ≤ (a - b) (log a - log b)` is a public lemma in `SqrtSub.lean`.
* The influence form of the `L¹`–`L²` inequality is the indicator case of the form for every
  function on the cube.

* Gross's theorem, variance decay and the `L¹`–`L²` inequality are for finite state spaces: the
  semigroup, log-Sobolev and Dirichlet form results of Tau Ceti that they use are finite. General
  Markov semigroups are not attempted.
* `L¹`–`L²`: the factors are finite; countable or general factors need the abstract version.
* `hasDerivAt_sum_prod_update` and `sum_prod_update_smul_eq` (`HypercubeAverage*.lean`) are the
  `±1` form of the multilinear extension over a field of characteristic zero. Their proofs are
  about ten lines; deriving them through the equivalence `(ι → ℤˣ) ≃ (ι → Bool)` would be longer.
* `p ≤ q` in Bollobás–Thomason: needed for `ε > 1/2` (majority of many coordinates, `p = 0.51`,
  `q = 0.49`).
* `ε ≤ 1/2` in the three-point form: for `ε > 1/2` the constant `((1-ε)/ε)² - 1` is negative.
* `1 ≤ c₁` in Panchenko's lemma: it gives the bound for `s < 1/c₂`.
* `IsZeroOrProbabilityMeasure` and `AEMeasurable X` there: used for the trivial range and Markov.
* `Countable ι` in the sharp-threshold file: Mathlib's `setBernoulli` facts need it. The set `u`
  is finite, as in the notes.
* Derivatives of parameter curves are over `ℝ` in Russo's formula (parameters live in `[0, 1]`).
  A Fréchet-derivative version is declined: no caller.
* Sanov and Gozlan: the change-of-measure lower bound takes its inequality from Statlib
  (`measure_sub_le_measure_mul_exp`) and the product log-likelihood ratio from `llr_pi`. The
  product-density lemmas are Statlib's; the law of large numbers is Statlib's.
* `eventually_exp_le_measure_of_tilted_ge` (`GartnerEllis.lean`) keeps its own change of measure:
  there the density is bounded only on the event, not outside a small set. It could drop the
  measurability of the event and the finiteness of the measures; no caller needs it.
* Jensen for the lower integral keeps lower semicontinuity: it fails at `∞` without it. At finite
  points it could be dropped; no caller. Statlib's `DivFunction.map_lintegral_le` needs `φ 1 = 0` and
  a finite integral, so neither statement contains the other.
* The moment lemma and the tensorization need standard Borel spaces, for gluing and disintegration.
* Weak transport (Section 4.3): standard Borel spaces, for disintegration and the selection of the
  kernel. The source and the target of the tensorization are the same type; two types need no new idea
  and have no caller. The one-sided Lipschitz weights need not be measurable or nonnegative, and the
  integrability of the function is proved, not assumed.
* Sanov's theorem assumes that `μ` is tight and that weakly open sets of laws are measurable. Both
  hold on Polish spaces; exponential tightness itself needs only a Hausdorff Borel space.
* Gozlan's theorem is for `W₂` only: the Sanov rate is linear in `n`, which matches the Gaussian
  tail only for the exponent `2`. The concentration hypothesis is for every `n`, as it must be.
* Growth condition: the scale ratio `α ≤ 1/4` and the constant `1/16` in the super-Sudakov inequality come
  from separated pieces (Problem 6.4) and the bound `√(log n / (π log 2))` for the maximum of `n` Gaussian
  variables, which is the best possible one (Tau Ceti has `√(log n) / 110`). It would allow `1/6`; the
  constants of four later files use `1/16`. The older route by concentration (`integral_sup'_add_le_integral_sup'_biUnion`,
  `α ≤ 1/500`) is kept, since it needs neither centring nor separation. The bound
  `α ≤ 1/2` in the partitioning scheme comes from the geometric sums. The scale
  is a free real number, so no integer powers appear in the statements.
* Majorizing measures: the metric is the canonical metric of the process. Labels start at `0` and the
  functional has the weight `1 + √(log (label + 1))`, which changes constants only. Packing trees are finite.
* Fernique's theorem asks that translations preserve distances, not that the law be stationary.
* Converse of Theorem 6.30: the partition of level `0` must be trivial. Partitions need not be nested.

* Proposition 9.25 is for polynomials, as in the notes. Other test functions need a functional
  calculus derivative; no caller. The uniform rate asks for nonnegative coefficients, which give the
  lower bound for the variance. Without them the bound is `C / (n V)`.
* The constants `16` and `36` of the operator norm bounds come from the net argument.
* Problem 9.11(a) excludes cycles of length `1` and `2`: they change the mean or the variance. The
  general quadratic form theorem covers them.
* Problem 9.9: the process is given by its laws at fixed times, not constructed, and no coupling is used.
  The sequences take values in a normed space of finite dimension, since the derivative of a Poisson
  mean in the rate is known there only.
* Third-moment bound for dependency graphs: the variables are real, as in Tau Ceti's definition of a
  dependency graph. The constant `135` in Problem 9.11(c) is `5 D³` with `D = 3`. For Gaussian
  variables the quadratic form theorem has the smaller constant `4 √2`, so both are kept.
* `MultilinearMonomials.lean` contains the orthonormality of coordinates (`integral_mul_eval_pi`) and
  of Walsh functions (`expect_walsh_mul_walsh`) as special cases. These two are stated for product
  measures and for averages over signs, and have short proofs, so they stay.
* Problem 3.20: `integral_tilted_le_exp_mul_of_abs_sub_le` and
  `abs_integral_tilted_le_mul_integral_of_exp_le_mul` (`ForMathlib/Probability/Gibbs/`) also bound tilted
  integrals. The first one compares two energies and is a case of the statement for several replicas. The second
  one treats signed functions. Neither proof would become shorter with `tilted_le_smul`, so they stay.
* Problem 3.9(c) of the notes is false for small levels (random sign, `n = 1`); see the errata in the blueprint.
* `NormSumConcentration.lean` is stated for normed groups, not seminormed ones: the subtraction lemma for `MemLp`
  asks for a norm, and there is no caller. Separability makes the sums measurable.
* `MeasureTheory.variance_le_half_sum_integral_sq_sub` (`EfronSteinLindeberg.lean`, coordinates in `Fin n` with one
  space) is contained in `integral_sq_sub_integral_le_half_sum_integral_update`. It is kept, because it is the
  proof of an exercise by another method, with an own blueprint entry.
* `cgf_le_of_entropy_le_integral_mul` repeats an argument inside `TauCeti.log_mgf_le_of_efronStein_of_le`. It cannot
  be derived from it, since that theorem is for product measures and assumes a bound on differences, not on
  the entropy. A general form in Tau Ceti would remove the repetition; it is in the candidates file.
* `entropy_exp_le_of_mem_Icc` and `log_integral_exp_add_le_of_mem_Icc` (`Gibbs/LogPartitionConvexity.lean`) both use
  Hoeffding's lemma for a tilted measure. For `g = -f` the second gives the first, but the first is five lines from
  its sub-Gaussian form, which is more general than both, so both stay.
* `integral_exp_sub_integral_le_of_entropy_le` assumes that `exp X` is integrable. The entropy hypothesis is about
  one fixed function, so the truncation argument that removes this for product measures is not available.
* Problem 3.18 is stated for a measure `μ` with `IsGaussian μ`, centred or not. Separability of the space stays: it
  gives the countable norming set and the weak-* compactness that the notes assume or use. The largest variance is
  written as a supremum over the unit ball of the dual, and not as `‖covarianceBilinDual μ‖`, because Lean does not find
  the norm on that type.
* `integral_exp_mul_le_of_tail_le` (a bounded variable, the constant `3 C`) was deleted. Its caller uses
  `integral_exp_mul_le_of_measureReal_le`, which needs no bound and has the constant `μ univ + C c / (η - c)`.
  `tendsto_measureReal_exists_ge_gaussian` is now the Gaussian case of the sub-Gaussian statement.
* `binPackingNumber` stays real-valued with bins of size 1: the sizes are divided by the size of a bin otherwise.
* The bounds for order statistics use `Fin n` and real variables, as Tau Ceti's `orderStatistic` is indexed by `Fin n`.
  The combinatorial lemmas are for any linear order.
* Problem 4.7 is stated for the number of distinct values of independent variables in a standard Borel space, which
  Talagrand's inequality needs here; the bound from McDiarmid's inequality needs a measurable diagonal only. All
  variables have values in the same space, since values of different variables are compared.
* `iInf_moment_le_exp_mul_mgf` is for `s > 0` and exponents `p > 0`; for `s = 0` the Chernoff bound is trivial.
* Problem 4.5: the martingale method replaces the coupling of the notes, with the same constant. The transportation
  inequality of part (c) follows from it by duality, for standard Borel state spaces: `BoundedDifferencesTransport.lean`
  proves the Bobkov–Götze theorem for the weighted Hamming cost on a finite product of standard Borel spaces, where Tau
  Ceti's `satisfiesT1_iff` needs a separable metric. The couplings of parts (a) and (b) are in
  `Probability/Kernel/MaximalCoupling.lean`, as kernels in the past of the processes; the proof of (c) does not use them. The state space `E` does not depend on the time, as in `chainPath`; the
  martingale method (`hasSubgaussianMGF_sub_integral_partialTraj`) allows a different space for every time. The
  hypothesis `α ≤ 1` is needed for `T = 0` only, where there are no transitions.
* `forall_hasSubgaussianMGF_iff_forall_transportCost_le` is for a finite product: a function with bounded differences on an
  infinite product need not be bounded or measurable for a finite set of coordinates. The spaces may depend on the coordinate,
  so it also applies to the martingale method for processes with a general past; there is no caller for that case. The spaces
  are standard Borel because the duality needs a Polish topology. The coupling of two kernels needs a countably generated space
  with a measurable diagonal only, the coupling of three kernels a standard Borel space for the conditional laws.
* Integrability from a bounded oscillation is one lemma, `MeasureTheory.integrable_of_ae_forall_sub_le`, for every finite measure.
* Problem 4.8 is for points with arbitrary, different laws. The length of a tour is Tau Ceti's `List.tourLength`. The comparison of two
  shortest tours holds in every pseudometric space and for every map `π` that leads all indices to the common points, not only for the
  predecessor in a tour. The lower bound of the mean is for pairwise independent points of any metric space. Kept: the triangle has
  legs of positive length, since the ratio of the two smaller triangles is used; the tour with short squared steps is for rectangles
  only, since a box of dimension `d ≥ 3` needs `d`-th powers of the steps and another construction.
* Problem 4.9 is for uniform signs on any finite index set. The probability bound `3/32` holds for every `n ≥ 1`, by the
  Paley–Zygmund inequality for symmetric variables, instead of a lower limit by the central limit theorem.
* Problem 4.2 (a), (b) are proved for every rate function and pseudometric space, and (c), (d) for every random
  variable. The neighbourhoods are open (`Metric.thickening`), which gives the bound for `t ≤ f - m` without a
  continuity assumption on the rate.
* `Real.le_sqrt_two_mul_log_of_le_mul_exp` inverts a Gaussian tail bound; the quantiles in Problems 3.18 (b) and
  4.2 (d) are both derived from it.
* Done on 2026-12-29: the number of distinct values and the longest increasing subsequence are the size of a largest configuration
  (`Concentration/LargestConfiguration.lean`, Talagrand's configuration functions). Such functions are self-bounding, so the variance is
  at most the mean, and both tails depend on the mean. The lower tail no longer needs a standard Borel space. Only the variance proxy
  `sup N` (Talagrand's inequality) needs it. Subsequences are for any measurable relation and a partial order on the indices.
* Done on 2026-12-29: configurations of items that use several coordinates (`Concentration/LargestPacking.lean`), by the same lemma
  on the largest configuration without a coordinate. They are weakly self-bounding. Example: the longest common subsequence of two random
  words (`Combinatorics/LongestCommonSubsequence.lean`; Talagrand 1995, Theorem 7.2.1), with `Var L ≤ 2 E L`.
* Kept: the lower tail for packings needs standard Borel spaces, because it uses Talagrand's inequality; Tau Ceti has only the upper tail
  for weakly self-bounding functions. For one coordinate per item (`LargestConfiguration.lean`) the entropy method gives both tails.
* `IsPositivelyAssociated` asks for measurable functions; almost everywhere strongly measurable increasing functions
  would be slightly more general. The
  inequality for smooth functions keeps the class `BoundedC2` (bounded functions); Kahane's comparison only needs
  bounded second derivatives, but no caller needs unbounded functions.
* Kept: `ProbabilityTheory.fderiv_fderiv_pair_mul` (`Gaussian/Interpolation/Covariance.lean`) is the case of two coordinate
  projections of `iteratedFDeriv_two_mul_apply`, but a proof from the general lemma is longer than the present one.
* `IsPositivelyAssociated.infinitePi` is kept next to `IsPositivelyAssociated.of_forall_map_restrict`: the first needs no
  topology; the second needs no independence but needs ordered Polish factors, because its proof uses compact sets.
* Corollary 2.30 and the first covariance identity of Problem 2.11 hold for every vector when the generator is symmetric
  (`Analysis/Semigroups/SymmetricSmoothing.lean`): such a semigroup maps every vector into the domain at positive times. The energy
  identity itself needs only that the orbit is in the domain for `t > 0`. The smoothing statement is now Tau Ceti's
  `apply_mem_generator_domain_of_isFormalAdjoint`, with the bound `‖A S t x‖ ≤ ‖x‖ / t` (`norm_generator_apply_le_div`), for every symmetric
  semigroup; `realOperator_mem_generator_domain` is deleted (31 December). Kept: `two_mul_sq_mul_norm_sq_realOperator_generator_le`, because its
  constant `1/√2` is better for contractions. Kept: the second identity
  (`∫ -⟪A x, S t y⟫`) and the identity without symmetry are for vectors in the domain, since `A x` and `A S t x` occur in them.
* One ball covers a subset of it: `Metric.externalCoveringNumber_le_one_of_subset_closedEBall` replaces two private copies. Bounds that hold
  for almost every coordinate use Tau Ceti's `Measure.ae_pi_of_ae` in place of two private copies.
* The variance form of Theorem 2.18 is the case of the constants in `Analysis/Semigroups/FixedSubspace.lean`, where `K` is any subspace of
  fixed vectors with an orthogonal projection. That `μ` is stationary is not assumed: it follows from contraction and `S t 1 = 1`.
* `ProbabilityTheory.Kernel.lpOperator` takes two spaces and any finite measure `μ`, with a variable for the image `κ ∘ₘ μ`; invariance is the
  case where both are `μ`. `HypercontractiveExtension.lean` uses its lemmas in place of inline proofs. Open: the adjoint is the
  operator of the posterior kernel (needs standard Borel spaces; no caller).
* `ProbabilityTheory.Kernel.lpSemigroup` is for functions with values in any normed space and any finite `p`. Kept: the invariant measure
  is finite (a function in `L^p` must be integrable), and convergence as `t → 0` is assumed on bounded continuous functions, almost
  everywhere. Possible next step: the Ornstein–Uhlenbeck kernels as an instance, with the identification of the generator.
* The Ornstein–Uhlenbeck results are on `EuclideanSpace ℝ ι`, where Tau Ceti defines the semigroup.
  The derivative of a Gaussian average in its location is on any finite-dimensional inner product space.
* Higher derivatives of the potential: the derivatives of lower order are assumed bounded. They serve
  only to differentiate under the integral, and do not enter the bound.
* Potential: `f` is Lipschitz. Convergence of the integral needs decay of `P_t f - ∫ f dγ`, which
  holds for polynomial growth too; no caller.
* Gaussian `L¹`–`L²` inequality: `f` is Lipschitz. Locally Lipschitz functions with a square
  integrable gradient need a cutoff that keeps the `L¹` norms of the partial derivatives; no caller.
* Extension of kernel bounds: `μ` is a probability measure. For `p ≠ q` the bound is not invariant
  under scaling of `μ`, so nothing is gained from finite measures.
* Abstract `L¹`–`L²` inequality: the space is finite, because Dirichlet forms and Gross's theorem are
  stated for finite chains. The time integral lemmas are on any probability space, and serve the
  Gaussian case too. The product theorem is kept beside it, since its constant is better by `2`.
* Maximum of Gaussian variables: independent and standard. Unequal variances or correlations need
  the probabilities of the events that a coordinate is the maximizer.
* Modulus of continuity: the index set is countable, for the measurability of the event and to pass
  from finite sets. The constants `360`, `60` and `480` are not optimized, and `x ≥ 1` (for smaller
  `x` a constant in front of the exponential is needed).
* Improved chaining: the process is centred, as for the expected supremum in Dudley's bound. The
  constant is `9` (the notes: `12`), and any maximal inequality for the increments is allowed.
* Chaining with a maximal inequality is on a pseudometric space, since the radii are finite; a
  pseudo-emetric version has no caller. The sub-Gaussian case assumes a probability measure or the
  zero measure, because the maximal inequality it uses does. In Problem 5.10 `ψ` is only increasing,
  not convex.
* `tendsto_measureReal_forall_lt_gaussian` (random energy model) is now a corollary of the bound with
  a rate, without its hypothesis `0 < s`.
* Wasserstein law of large numbers: through the distribution functions, not through the entropy of the
  Lipschitz functions, so Lemma 5.16 is not used there; it is proved in
  `LipschitzEntropy.lean` for its own sake. The mean deviation bound in
  `TransportCostEmpiricalLLN.lean` now follows from the exact variance of the empirical mass.
* Lemma 5.1 for a general `ψ` is stated with the dual function, not with its inverse, so `ψ` need not be
  convex.
* Hölder form of the modulus: the variance proxy is `dist ^ (2 α)` without a factor; divide the
  process by a constant for the general case. The constant `√2` in the upper half
  of Lévy's theorem is open.
* Bakry–Émery criterion: the generator is bounded, because the proof differentiates `Γ(P_s f, P_s f)`
  in `s`. The setting is an ordered commutative Banach algebra, which contains finite chains and
  bounded continuous functions. Neither reversibility nor `L 1 = 0` is assumed.
* `le_of_hasDerivAt_nonneg` (monotonicity for values in an ordered Banach space) assumes a continuous
  derivative, because it integrates. A proof with functionals would not need this; no caller does.
* Lemma 5.16: the constant `8` in `exp (8 / ε)` is not optimized, and the net is linked with steps `ε / (4 L)`,
  so that the centres lie in the class. The notes use steps `ε / 2` and centres outside the class.
* First passage percolation: two values `a`, `b` for the weights, because the `L¹`-`L²` inequality used is the
  one for the cube. `variance_pi_le_sum_lpNorm_sq_div_log` would give any law on a finite set; no caller.
* Vertex exposure uses `|V|` blocks; `|V| - 1` are enough (order the vertices), which improves `exp (-2 t²)`
  only by a factor `|V| / (|V| - 1)` in the exponent.
* Problem 4.14(b): Polish spaces, because Tau Ceti's duality theorem for lower semicontinuous costs needs them; the
  implication from the transport inequality holds on any measurable space. Parts (a) and (c) are in Tau Ceti.
* Problem 4.14(d): `f` is Lipschitz in the metric version. For locally Lipschitz `f` one needs cutoffs, hence a
  proper space; the smooth case on `ℝ^d` is covered by Tau Ceti's `PoincareInequality`.
* Problem 3.19(a)–(c): not formalized. An operator on all bounded continuous functions whose carré du champ satisfies the chain
  rule is zero (`BoundedContinuousFunction.eq_zero_of_carreDuChamp_mul_self`), so an abstract statement for the bounded generators of
  `BakryEmery.lean` would have no examples; part (d) has a direct proof by Prékopa–Leindler.
* `LogConcave/Poincare.lean` and `Herbst.lean` assume strong convexity at midpoints only, which is the hypothesis of Talagrand's Theorem 3.1.4.
  They are not corollaries of the new log-Sobolev inequality, which needs `StrongConvexOn`.
* Problem 4.13(a) is for inner product spaces, because Tau Ceti's tensorization of the log-Sobolev inequality is. The
  `T₂` inequality for uniformly log-concave measures has its own proof, which works for every norm.
* The bounds for sums with weights assume variance proxy `1`; other proxies follow by scaling
  (`expectedSup_const_mul`). `CombinatorialUniformLaw.lean` keeps its own chaining step, because it treats absolute
  values without the term with the Lipschitz constant; the covering and integral lemmas are now shared.

* Problem 8.5: `0 ≤ C` is kept, a negative constant is degenerate. The logarithmic Sobolev inequality implies the
  Poincaré inequality on every normed space (`memLp_two_and_variance_le`); Tau Ceti's version needs finite dimension.
* Problem 8.6 is for the line, as in the notes. In higher dimension the iteration needs the `L^q` inequality for functions
  with values in a Hilbert space.
* Problem 9.2: the replacement theorem for random vectors keeps the hypothesis that `f` is integrable. For real
  variables it is proved from the pure partial derivatives of order `m`, by interpolation at `m` nodes. In infinite
  dimension finitely many nodes do not suffice. Blocks in `ℝ^d` would need interpolation on a grid; no caller.
* `LindebergReplacement.lean` (order 3, equal moments) is kept beside the general theorem, because its callers
  use a quadratic approximation with an error constant that depends on the other blocks. Both use `PiReplacement.lean`.

* Problem 7.1: the results are stated for sublinear functionals on `ι → ℝ`, so no index set and no countability appear.
  Only the empirical process form needs a countable class with an integrable envelope, for measurability. The integrability
  of `φ (n ℙ(|g| ≥ x))` is kept: it fails if `φ 0 > 0`. The theorem of Bednorz and Latała is not formalized.

* Problem 7.3: part (a) needs only a law invariant under sign changes, and part (b) any sub-σ-algebra. The event that the
  normalization is positive is kept, because the printed inequality fails for zero variables. The variables are real: a
  version with values in a Hilbert space has no caller.

* Problem 7.4: the coefficients are arbitrary families, compared through their increments, so no Lipschitz function appears.
  The condition `|u t i| ≤ |v t i|` is needed for a convex function of the supremum (one-point class, `Φ = exp`). The
  classes in the symmetrized form are countable, for measurability.

* Problem 7.2: the class is countable, for measurability. Part (a) holds for independent samples with any laws; the
  desymmetrized bound needs one law, because the means would otherwise form a new class of vectors.
  `hasSubgaussianMGF_iSup_abs_sum` is kept next to `hasSubgaussianMGF_iSup_abs_average_sub`: the first allows functions
  and bounds that depend on the coordinate, the second has the constant for the oscillation of one function.
  In the (de)symmetrization lemmas the samples have one state space, because Tau Ceti's `swapCoords` is stated for it.

* Problem 7.9: the lower bounds hold for the uniform law on the shattered set and any class of measurable functions on any
  measurable space. The characterization of uniform Glivenko–Cantelli classes needs a countable class, for the measurability
  of the supremum; the one for covering numbers does not. The comparison with a Gaussian process in parts (e), (f) is not
  formalized: the direct bound holds for every `n ≥ vc` and has no limit. The constant `1 / 40` is not optimized.
  The fourth-moment formula asks for all variables of the independent family to be in `L⁴`, not only the summed ones,
  because the independence of a partial sum and the next variable is stated in Mathlib for a.e.-measurable families.
  The claimed lower bound `K √vc` is false for `vc = 1` (`vcDimSet_pair_and_iSup_abs_average_eq_zero`).
* Problem 7.10: the criterion with shattered sample points needs a countable class, like Problem 7.2. The convex sets are
  therefore treated by brackets, which need neither countability nor measurability of suprema. The compactness proof of
  the brackets gives no rate; the explicit bound `(1 - 3⁻ᵈ)ᵐ` of part (g) is not formalized and has no other use.
  `Convex.compl_thickening_compl_subset_interior` needs finite dimension (interior of the closure of a convex set);
  the cancellation lemma `Convex.mem_closure_of_ball_subset_thickening` is the case of balls of Rådström's law
  `Convex.subset_closure_of_add_subset_closure_add`, which holds in every locally convex space.

* The sharp threshold of graph properties is stated for graphs. For `r`-uniform hypergraphs the same argument works,
  because the permutations of the vertices act transitively on the sets with `r` elements; no caller.
* Random Fourier series are a case of the general `L²` series of independent Gaussian variables. Only convergence in
  `L²` for each `t` is claimed; Tau Ceti's `IsGaussianProcess.tsum_mul` is for series which converge almost surely.
* Problem 7.5(d): the upper bound `2 k + 1` holds for intersections of `k` convex sets with convex complements. The
  matching lower bound for every `k ≥ 1` is `Set.vcDimSet_setOf_iInter_halfSpace` (done 2026-12-29, points on a parabola). The polygon lemmas
  are over `ℝ`, because one corner is separated from the others with the Hahn–Banach theorem.
* `IsGaussianProcess.hasSubgaussianMGF_fun_sub_nnDist` (increments of a Gaussian process in its canonical distance are
  sub-Gaussian) replaces three copies of the same argument.
* Problem 7.5: part (e) as stated gives only the bound 4 for discs; the
  version with a fixed function `g` gives the exact value 3. Level sets are stated over any linearly ordered field, balls
  in Euclidean spaces, compact convex sets in any real topological vector space of dimension at least two.
* Problem 7.6: the exponent is `2 d`, by Haussler's packing lemma (Boucheron, Lemma 13.6), instead of `(2 + δ) d`. The lower bound needs only uniform laws on finite sets, and
  it counts arbitrary approximating sets, not only sets of the class.
* Problem 7.12(a) follows from the combinatorial dimension (this is part (c)), not from subgraphs under a product measure.
* Problem 7.11: the general theorem for classes of functions takes the law of the limit process as given. For arbitrary VC
  classes one still has to construct a Brownian bridge with bounded paths. The finite sets of part (d)
  are inside the proof. The claim of part (d) for every law is false (`not_tendstoInDistribution_sqrt_mul_ksStatistic_dirac`).
  The constants are `42 √3` and `42` (Haussler's covering numbers, 2027-01-01).
* `norm_integral_sub_integral_le_of_norm_sub_le` (integrable functions) is kept, because it has 13 callers. The
  version for a.e. strongly measurable functions was the same as a lemma of Tau Ceti and was removed (2027-01-01). The private lemmas on sample vectors in `CombinatorialUniformLaw.lean`
  and `CombinatorialExpectedSup.lean` are kept apart: a common form would double a constant.

* Problem 8.2(a): Tau Ceti's `integral_le_integral_thresholdTest_of_monotone_likelihood_ratio` is more general than the
  comparison in `CardinalityThreshold.lean`. The direct proof for finite sums is kept: it includes the end points of the
  parameter interval and needs no densities. The constants `√(2 n)` and `√n` of the majority are not optimal: the sum of the
  influences at `p = 1/2` is asymptotic to `√(2 n / π)`.
* The growth of the odds of an increasing event (`IsUpperSet.setBernoulli_real_odds_mul_exp_sub_le`) now has an arbitrary
  lower bound for the influences; the Bollobás–Thomason, Friedgut–Kalai and majority windows are three cases.
* `TauCeti.Reliability.setBernoulli_real_image_coe_eq_reliability` keeps its own short proof beside
  `ProbabilityTheory.setBernoulli_real_eq_sum_powerset`: it is stated through a product over all components.
* Problems 8.1(a) and 5.6 are in Tau Ceti and Mathlib, and are linked in the blueprint.

* Problems 8.12 and 8.13 are stated for products of finite spaces. A logarithmic Sobolev inequality with a variance on the
  right side, `α Ent (g²) ≤ Var g` for all `g`, forces the measure to be a finite sum of atoms, so finite spaces are the
  natural generality. The averages over coordinates are shared with the proof of the `L¹`–`L²` inequality.
* The constants in Theorem 8.24 and Corollary 8.25 come from Problem 8.12 instead of the `L¹`–`L²` inequality: `1` and `2`
  instead of `4` and `8`. The junta theorem holds for all families and all `p`; monotonicity is only used to make the
  approximating family increasing. Its rounding step is stated for every conditional probability
  (`MeasureTheory.measureReal_symmDiff_half_le_condExp_le`).
* Problem 8.11(c): `sq_norm_integral_fderiv_le_variance_stdGaussian` is for Lipschitz functions on Euclidean space, by the
  semigroup; the version for Gaussian vectors in Banach spaces needs a differentiable function. Neither implies the other.

* Problem 5.14: the lower half of the law of the iterated logarithm is for Gaussian variables, because it needs a lower
  bound for the tail that is exact on the exponential scale. The upper half needs only a maximal inequality.
  The bound of `AzumaPredictable` for random widths, uniform in time, does not follow from the sub-Gaussian maximal
  inequality, so both are kept.
* Problem 5.15: the exact conditions are for independent Gaussian variables, for the same reason; the sufficient
  conditions are for sub-Gaussian variables without independence.
* Problem 3.17(b) is on finite spaces because `heatSemigroup` is a matrix. The law `ν P_t` is given by its point
  masses instead of a new definition. Part (a) for one step holds for every finite kernel.

* Problem 6.5(c) contains no statement. Problem 6.7(b): the metric part holds for any finite space of clusters with the
  given distances and sizes. The sizes `exp (4 ^ k)` are fixed, because the scales `2 ^ (-k)` and the sizes must match.
* Problems 6.6-6.9: orthonormal variables are enough, so no Gaussian law is assumed; the upper bound is for
  sub-Gaussian variables without independence. The metric statements are for a space with an enumeration
  `z : ℕ ≃ T`, because `ℕ` has its own metric.
* Problems 7.15, 7.16(c)-(e): the weights are `n ^ (1 / s)` with `s ≥ 2` and `p ≤ s ^ m`, `m` a natural number, in place of
  `p ^ δ`; `s = p`, `m = 1` gives the constants of the notes back. The covering bound under an `L^{β p}` bound
  comes from the bounded case by truncation; Proposition 7.54 is kept as a result but no longer used.
* The constants 80, 256, 9, 2048 and 1024 in Problems 6.5, 6.7 and 7.17 are not optimized.
* Problem 9.10: the Poincaré inequality is not stated again, because
  `memLp_and_variance_le_integral_norm_fderiv_sq_stdGaussian` has it for more functions.
* The two private tail sums `tsum_exp_sqrt_log_le` (`SuperChaining`, `WidthConvexHull`) are kept apart: the levels
  start at 1 and at 2, and the constants 3 and 4 of the two theorems depend on the different sums.

* Problem 6.12: the separations are arbitrary real numbers, not powers of `α`, and the parameters of the separated
  trees and of the chaining functional are different. The bound is proved for every measure of mass at most 1.
* Problem 6.13(c): false for one finite set if the expected supremum is infinite; the constants 11264, 22528 and the
  distortion 16 are not optimized.
* The growth condition of the partitioning scheme is needed only for sets of diameter at most `2 ε / α`
  (`Metric.HasSeparatedGrowthOn`); the version for all sets is a corollary.

* Problems 5.12, 5.13: the sample points have the same law and are indexed by `Fin n`, as in
  `TauCeti.empiricalMean`; different laws have no caller. Approximate minimizers are not treated.
* Problem 5.12(e) has `o_P` in the notes (checked in the PDF); proved with `O_P` (explicit tail). The statement with `o_P` is
  false: `exists_isCompact_rpow_le_integral_of_isMinOn_empiricalMean` has a compact class and a probability which tends to one.
  Sample sizes along a sequence are enough for this; a lower bound for every large `n` would need scales which are not so sparse.

* Problem 2.6(d) is proved for any Banach space of observables which is mapped to `L¹(P)` by uniformly bounded maps; the
  stationary and the Feller case are corollaries.
* Problem 2.9(a) has the constant `2` in the notes; `1` is enough and is sharp (`f x = x`).
* Problem 2.9(c), (d): only the generators are used; the diffusions need stochastic calculus.
* Problem 2.10: Tau Ceti's Glauber kernel is for countable alphabets, so the conditional laws are given as Markov kernels.
  The bound for the total variation has a factor `2`, because `tvDist` is the total mass of the difference.
* `lintegral_prod_sq_sub_eq_two_mul_evariance` already gives twice the variance as a double integral; the weighted inequality uses it.
* `HasSubgaussianMGF.variance_le` replaced the same three lines in `BinPacking.lean`, `DistanceToHalfCube.lean` and
  `SideChannelVariance.lean`.
* Octo and Lean Explore searches on 2026-12-27 for the exponential Poincaré inequality, integration by parts for densities, the
  martingale of a generator, Jensen for kernels and the variance of a Gaussian maximum found no duplicates.

* `ENNReal.tsum_pow_mul_sum_range_succ` moved from `MajorizingMeasure.lean` to `GeometricPartialSums.lean`, with a shorter proof
  by the sum over antidiagonals.
* `MeasureTheory.volume_ofReal_lt_inter_Ioi` (`NthLargestAtom.lean`) and an inline copy in `EntropyNumbers.lean` were deleted in favour
  of Tau Ceti's `ENNReal.volume_restrict_Ioi_setOf_ofReal_lt`.
* The generator inequality (Problem 2.6(c)) holds along any countably generated filter, not only for sequences.
* `OneSidedEfronStein.lean`, `PositiveAssociation.lean`, `DobrushinPoincare.lean` and `Moments/HerbstIteration.lean` proved the
  properties of the truncation `max (-n) (min n x)` again; they now use `Algebra/Order/Clamp.lean`.
* The private `memLp_two_of_lipschitzWith` of `VarianceRepresentation.lean` is replaced by
  `LipschitzWith.memLp_comp_of_isFiniteMeasure`.
* Kept: the Hardy inequality from a hazard rate only for the exponent `2` and real functions (no caller for `L^p`); the integration by
  parts `integral_Ioi_mul_deriv_mul_add_of_abs_le` only for bounded real functions (no caller); the weighted Poincaré inequality only for
  the variance, not as a covariance identity.
* `Measure.ae_forall_pi_of_ae` (`PiAeMem.lean`, 30 uses) was a special case of Tau Ceti's `Measure.ae_pi_of_ae` and is deleted. The
  strict inequality `sq_integral_tanh_lt_integral_tanh_sq_gaussianReal` follows from `variance_pos_of_continuous`.
* Scheffé's lemma was proved twice in the library (`Integral/Pratt.lean`, `SpecificLimits/Scheffe.lean`). Both files now use Tau Ceti's
  versions. New: `tendsto_integral_smul_of_tendsto_integral` (bounded functions against converging densities), used for Girsanov's
  theorem in Problem 4.11.
* Kept: Itô's formula in the draft for Problem 4.11 has no drift and no time dependence (no caller; the vector formula is open in Tau
  Ceti #58513). `tendsto_variance_clamp` and `tendsto_integral_sq_sub_truncation` are different statements (a limit of variances, and
  convergence in `L²`).
* The definitions, and the statements made in remarks and examples, are listed in the blueprint section "Definitions and remarks of
  the notes".
* Problem 4.11 (the Gaussian T2 inequality by stochastic calculus) is done
  (`ForMathlib/Probability/BrownianMotion/Ito/`). It needs Tau Ceti `main-2026-12-29`, so it reaches `main` with the new pin. The proof uses
  approximation by bounded densities, the entropy identity and the Borel-Cantelli lemma; no stopping times and no maximal inequality.
  Part (a) as printed is false for densities with zeros: the density is a stochastic exponential if and only if `N(0, T) ≪ ν`.
* Search round for Problem 4.11 (2026-12-29, Octo on LML and Tau Ceti). No duplicates were found of the limits of laws under converging
  densities, the reduction to equivalent laws, and the truncation of integrals. Own versions were dropped for `summable_norm_of_tsum_eLpNorm_ne_top`
  (Mathlib), `tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub`, `integral_sq_eq_toReal_lintegral_enorm`, `TauCeti.enorm_integral_mul_le`
  (Tau Ceti) and `klDiv_withDensity_comp_map` (LML).
  - Generalized: `le_mul_klDiv_of_forall_equivalent` holds for every lower semicontinuous functional on every topological space, not only
    for the Wasserstein distance; `tendsto_sum_smul_integral_timeMeasure_sub` is vector-valued.
  - Kept: the rate `1 / 16` in `exists_seq_density` (no other caller); real-valued Brownian motion (Tau Ceti has only this).
* Done: Tau Ceti's exact modulus of Brownian motion replaces the lower half in `LevyModulus.lean`; the blueprint
  states Lévy's theorem with the sharp constant.
* `ProbabilityTheory.IndepFun.measure_prodMk_mem_le_lintegral` (`Probability/Independence/SectionBound.lean`): an event of two
  independent variables is bounded by its sections. It replaces the Gaussian case `gaussianInit_measure_le_lintegral_of_section` of
  the NTK chapter (50 lines), and gives the lower bound for the mean tour.
* `FatShatteringIteration.lean` uses Mathlib's `Real.rpow_sum_le_sum_rpow`, and `LocalShiftCLT.lean` the public
  `integral_exp_mul_gaussianReal_zero_one`, in place of private copies.
* Remark 7.39 follows by grouping `j` steps of the tail bound of Lemma 7.37: they have the exponent `s ^ j ≥ 2`. So the theorems on
  controlled splitting have the parameter `j` and hold for every `s > 1`; the count for the covering numbers uses `j = 1`.

## To do

1. Chapter 2, semigroups: done (Theorem 2.18, 1 ⇔ 2, and Corollary 2.30 for the variance, from transition kernels).
   The Ornstein–Uhlenbeck semigroup is an instance on `L^p(γ)`, with its generator on `C²` functions (`LpSemigroup.lean`).
   Open: that these functions are a core of the generator (no caller).
2. Section 8.3 is done: Theorem 8.17 for finite reversible chains, for products and for the Gaussian
   law, and the lower bound of Example 8.20. Example 8.21 (first passage
   percolation) is done too.
3. Stein's characterization of a Gaussian law with any mean and covariance is done, also on Banach spaces
   (`SteinCharacterization.lean`). The bound on `W_1` for another covariance is only a corollary of the standard one: for an
   invertible `A`, `W_1(A μ, A γ) ≤ ‖A‖ W_1(μ, γ)`. It has no caller and is not stated. Proposition 9.25 is done, also
   for every nonconstant polynomial and the GOE and GUE (`GaussianEnsembleNormalApproximation.lean`): the variance is bounded below
   by its limit from Tau Ceti's `gaussianEnsemble_linear_statistic_clt`. Kept: `β ∈ {1, 2}`, because that theorem has no other `β`; for
   Wigner matrices with general weights the coefficients of `p` are nonnegative, because the limit variance is not available.
   The bound of a limit of variances by the limit inferior is now `evariance_le_liminf_of_ae_tendsto`
   (`ForMathlib/Probability/Moments/EVarianceLowerSemicontinuity.lean`); `evariance_le_ofReal_of_ae_tendsto` no longer exists.
- Problem 8.10(c) at `p = 1/2` with the tribe size rounded up: the notes claim that `I_i` has the order
  `(log n / n) Var`. `tendsto_sum_pivotalSet_tribes_div` assumes that `k / 2 ^ l` converges. With rounding this ratio is
  bounded but oscillates, so the two-sided bound needs its own statement.

## Duplicates and generalizations still open

* `tendsto_variance_clamp` is deleted (2026-12-29): the weak dependence Poincaré inequality needs only that a variance bound passes to
  an almost everywhere limit, which is `memLp_two_and_variance_le_of_ae_tendsto`. A dominated convergence theorem for variances has no
  other caller.

* The chaining tail inequality (done) is stated for `x ≥ 1`; the range `0 ≤ x < 1` needs only a
  constant in front of the exponential. Its constants `60` and `15` are not optimized.
* Dudley's entropy integral (done) has the constant `9`; the notes and Tau Ceti have `12` for
  a second-order field. It takes suprema over countable sets; passing to all
  of `T` for separable or continuous processes is not done (no caller). The index could be a
  pseudo-emetric space; no caller.
* Chaining: countably many links. Uncountably many values of a net are not needed by any caller.
* Section 7.4: the constants `15`, `120`, `240`, `2856`, `14` and the shattering scales `ε / 34`, `ε / 68`
  are not optimized. Theorem 7.45 is stated for a finite separated set; the lower half of Corollary 7.49
  needs, at each scale, a shattered set of the size `d` which is integrated.
* Cubes have levels in `ε ℤ`, as in Definition 7.31: the counting bound needs finitely many
  levels. The counting principle itself holds for any "lower/upper" sets with disjointness; no
  caller.
* The separation constant `17` is what the constant `3` of the small deviation lemma gives.
* Covering bounds for bounded functions take the bound `1`; a bound `a` is the same statement for
  `F / a`. `p ≥ 2`: smaller `p` is bounded by the `p = 2` case.
* Uniform law (done): the class is countable (measurability of the supremum) and bounded by `1`;
  the constant `42 = 18 · 7/3` comes from `9` in the entropy integral and Haussler's covering numbers.
  The step from nets on the samples to the bound holds for any entropy function
  (`lintegral_iSup_abs_sum_sub_integral_le_of_entropy_radius`); the VC and fat-shattering bounds are cases.
* The lower bound has `2^{n/8}` functions (Tau Ceti's Varshamov–Gilbert bound), the notes
  `e^{n/8}`.

* The McDiarmid bound in `RademacherGeneralization.lean` keeps a uniform bound, which its
  bounded differences need. Its expected gap bound could use envelopes; no caller.
* Hypercontractivity without reversibility is proved for `p ≥ 2`. For `1 < p < 2` it needs the
  time reversed chain and duality; no caller.
* The fluctuation moments are stated on `Bool` coordinates; the same identity holds for any law
  with two atoms.
* The variance decay for finite chains and `ProbabilityTheory.Kernel.variance_integral_le_exp_iff` are the same theorem. The finite one
  is proved by differentiating a finite sum. Deriving it from the general one needs the heat semigroup as a family of kernels and its
  generator, which is longer than the present proof; kept.
* Interpolation between `L¹` and `L²` for `p₁ = ∞` and general endpoints of
  `sq_lpNorm_le_sq_lpNorm_two_mul_exp`; no caller.
* Symmetrization of absolute deviations takes functions bounded by `1` and one law for all
  coordinates; the one-sided lemma already allows envelopes and separate laws. No caller.
* Kept: `ForMathlib/Data/Finset/SumBound.lean` states its bounds over ordered rings, for example `ℚ`. Versions with norms would not cover
  them, since such a ring need not be normed. For vectors there is `norm_inv_natCast_smul_sum_le`; the other bounds have no vector caller.
* Corollary 7.52 (`card_rpow_le_of_separated_of_sum_abs_le`) is for the uniform counting measure
  on a finite `X`; a general probability on a finite `X` is the same argument, no caller.
* Theorem 7.45 and its corollaries are for real-valued functions: shattering uses the order.
* Searched on 2026-12-26 (Octo on LML and Mathlib): the helpers of Sections 7.3 and 7.4 have no
  public duplicate. `sum_sqrt_le` of `BayesRegretTS.lean` is Cauchy-Schwarz, the reverse of the
  subadditivity bound in `FatShatteringIteration.lean`. `ConvexOpt.azuma_hoeffding` is already a
  corollary of Tau Ceti's inequality. The two union-bound steps of the sample extraction files
  have different numeric forms; their common part is three lines.

* Exponential decay along a flow (`FunctionalInequalityDecay.lean`, done): the variance and entropy
  statements for finite chains use it. Gradient flow has the Polyak-Lojasiewicz form
  (`gf_obj_convergence_of_mul_sub_le_norm_gradient_sq`); the converse (decay implies PL) is the
  flow theorem applied to a global flow map, which no caller has. `DissipativeDecay.lean` gets
  its equivalence from Lumer-Phillips and is not rewired.
* The modified logarithmic Sobolev results (Theorem 3.20, Lemma 3.28) are for finite state spaces.
  A general Markov semigroup needs a core of the generator on which the entropy can be
  differentiated; no caller.
* Azuma-Hoeffding with predictable bounds (Corollary 3.9, done) is indexed by the natural
  numbers; another index order needs no new idea and has no caller.
* `hasSubgaussianMGF_id_gaussianReal` (LML) is a special case of Tau Ceti's
  `hasSubgaussianMGF_sub_gaussianReal`.
* Tau Ceti's one-dimensional `iSup_steinClass_eq_top_of_not_hasFiniteMoment` could follow from
  `TauCeti.wassersteinEDist_one_le_of_forall_integrable_lipschitzWith`.
* The finite chain version of Gross's theorem differentiates norms with Tau Ceti's lemma for finite
  spaces, `MeasureTheory.hasDerivAt_lpNorm_ofReal`; `hasDerivWithinAt_lpNorm_ofReal` contains it for
  functions bounded away from `0`, as they are there.
* Done on 2026-12-29: `Talagrand/Gardner/ZeroThreshold.lean` uses `stdGaussian_submodule_eq_zero`.
* Done on 2026-12-29: the law of the preactivations of one neuron was computed twice with characteristic functions
  (`NTK/Initialization/MultilayerNNGP.lean`, `Renormalization/InducedLaw.lean`). Both proofs now use
  `map_toLp_dotProduct_add_mul_prod_gaussianReal` (`GaussianGram.lean`): the law of `r ↦ a r ⬝ᵥ ξ + d r * b` for independent
  centered Gaussian variables with arbitrary variances. Both covariances are positive semidefinite by
  `Matrix.posSemidef_of_const_add_const_mul_dotProduct`. Theorem 1 of the NTK chapter also uses the Gram matrix form.
* Done on 2026-12-29: the derivative bounds `abs_fderiv_pair_mul_le`, `abs_fderiv_fderiv_pair_mul_le` are shared by the two
  covariance inequalities; `isGaussianProcess_mul_inner_stdGaussian` was a case of `isGaussianProcess_strongDual`.
* Kept: the means are zero in the new theorems; no caller has other means, and Tau Ceti's affine map theorem gives that case.
* `hasDerivAt_integral_comp_add_mul_gaussianReal_of_ae_bounded` (dimension one) asks for a bound almost
  everywhere, `hasFDerivAt_integral_comp_add_smul_stdGaussian` for exponential growth everywhere.

## Problem 2.12(c), (d): infinitely divisible laws (2026-12-29)

* Done: `Distributions/Poisson/{Poincare,CompoundPoincare}.lean`, `InfinitelyDivisible/{PoincareLimit,Poincare}.lean`, and
  `evariance_gaussianReal_le` in `GaussianPoincare.lean`. Blueprint section `sec:vanhandel:infinitely-divisible`.
* More general than the source: compound Poisson laws on every commutative monoid; every Lévy measure instead of `∫ (1 ∧ |y|) dν < ∞`;
  laws with a Gaussian part; the gamma law instead of the exponential law; both sides may be infinite.
* Kept on the real line: the infinitely divisible case, because Tau Ceti's `LevyTriplet` is one-dimensional. The limit lemma
  `evariance_le_of_conv_eq` holds on every proper normed group and does not have to change for a vector version.
* Not formalized: the derivation of the Gaussian case from the semigroup of Brownian motion (the library's variance identity is for
  bounded generators). The inequality itself is proved for every mean and variance.
* Unified: the truncation step of four variance inequalities is now `evariance_le_of_forall_truncation_le`.
* `variance_prod_poissonMeasure_log_sum_exp_add_sum_range_le` (`PoissonCloudLogPartition.lean`) has the constant `2 C² r`. For terms `g j`
  that depend on `j` this is optimal (remark in the blueprint after `cor:vanhandel:poisson-sum-bounded-increments`), so it stays. For i.i.d.
  terms the constant is `C² r`: `variance_prod_poissonMeasure_comp_sum_range_le` (`CompoundPoincare.lean`), for any commutative monoid.
  Done on 2026-12-29: the perceptron files, whose patterns are i.i.d., use it (`…_le_of_iid`), so their variance bounds have `C² r`.
* `GaussianSeries.lean` and `GaussianSeriesLaw.lean` stay two files (moments; law). Their hypothesis `∑ ‖a p‖ < ∞` cannot be weakened to
  `∑ ‖a p‖² < ∞`: `∑' p, a p ⬝ᵥ g p` is an unordered sum, so it needs absolute convergence, which for independent Gaussian terms
  holds almost surely exactly when `∑ ‖a p‖ < ∞`.
* `variance_poissonMeasure_le_of_abs_succ_sub_le` (`Shift.lean`) is a special case of `evariance_poissonMeasure_le`. Its present proof is
  short; kept.

## Example 9.14: universality by Stein's method (2026-12-29)

* Done: `OrnsteinUhlenbeck/SteinUniversality.lean`, constant `1/2`; it reuses the approximate integration by parts of
  `LindebergReplacement.lean`, `norm_integral_pi_sub_le_of_update` and the bound `1/3` for the third derivatives of the potential.
* Kept: variance one for all coordinates (another variance needs another generator; rescale the coordinates), and scalar
  coordinates (Lindeberg's method in `LindebergReplacement.lean` has the form for normed spaces).
* Done: LML's two integrability lemmas for the powers of a Poisson variable are replaced by
  `TauCeti.Probability.integrable_natCast_poissonMeasure` and `…integrable_natCast_pow_poissonMeasure` in 15 files.
* Done: `log det A ≤ tr A - n` is Tau Ceti's `Matrix.PosDef.log_re_det_le_re_trace_sub_card`. The tangent form
  `Matrix.PosDef.log_det_sub_log_det_le` is kept with a proof of six lines, because three proofs use the form `tr (A⁻¹ (B - A))`.
* `PolygonDiagonals.lean` keeps `LinearMap.exists_extend`: it extends an isomorphism of a kernel, not values on a family of vectors.
* Triangles keep their own proof of the lower bound (128 cases): three half-planes need not bound a triangle, so
  `Set.le_vcDimSet_setOf_iInter_halfSpace` does not give it directly.
* Problem 5.8(b) is not formalized: it asks for the rate `n^{-1/(d+2)}` of the one-scale method, which is weaker than the proved rates.
* Duplicate statements between LML, Tau Ceti and Mathlib (`agent/tools/duplicate_statements`, 2026-12-29, whole library). Six LML
  copies were deleted for Tau Ceti's versions: the Chen–Stein identity for the Poisson law (Tau Ceti's needs no integrability, so
  `integral_sum_range_poissonMeasure_of_swap` lost a hypothesis), the extension of a permutation along an injection, the continuity
  of the entropy on a finite space, the bound for the Ornstein–Uhlenbeck semigroup, the size of a Bernoulli random set, and the
  scaled standard Gaussian. Ten more were replaced after the user agreed to the small edits in files of other authors:
  `Int.units_cast_sq`, `integrable_abs_id_gaussianReal`, `inner_timeMeasureExtendLp_of_ae_eq`, `tendstoInMeasure_of_tendsto`,
  `ae_tendsto_inv_smul_sum_infinitePi`, `iIndepFun.indepFun_set_of_disjoint`, `indepFun_map_iff`, `measurable_sigma_fst`,
  `measurableEmbedding_sigmaMk`, `eq_dirac_of_subsingleton'`. Tau Ceti's strong law needs no measurability, so
  `ae_tendsto_mean_infinitePi` and 20 theorems on neural tangent kernels and message passing lost that hypothesis.
  Kept: `klDiv_compProd_comap`, which needs no countability and is more general than Tau Ceti's theorem of the same name.
  The six pairs `MORE GENERAL A >= B` with both theorems in LML (`embeddingSum_mul_erase_erase_le`, `exists_overlap_inequality`,
  `exists_tendsto_log_integral_skPartition_pow`, …) are no duplicates: `B` is a step in the proof of `A`.
* Weaker assumptions, tested by machine (`agent/tools/weaken_assumptions`, 2026-12-29): in the 292 files that cite van Handel each type
  class assumption was replaced by a weaker one (`IsProbabilityMeasure` by `IsFiniteMeasure`, `BorelSpace` by `OpensMeasurableSpace`,
  `NormedAddCommGroup` by `SeminormedAddCommGroup`, `StandardBorelSpace`, `Countable`, `CompleteSpace`, … by less or nothing). 17 files
  were changed. Kept: private lemmas, and `IsPositivelyAssociated.prod`, where only one of the two factors could be a finite measure.
  The other replacements that were tried do not compile with the present proofs.
  Explicit hypotheses were tested in the same way (587 variants, `<` against `≤`): Elton's theorem now allows `δ = 0`, and
  `HasUltrametricDistortion.biUnion` allows `ε = 0` and distances equal to `ε`.
* Duplicate search of 2026-12-29 (Poincaré inequalities, Stein universality, half-spaces): no new duplicates. The bound of
  Example 9.14 stays next to `norm_integral_pi_sub_integral_pi_le_of_hasFDerivAt` (Lindeberg): the proofs are different, and
  Lindeberg's theorem compares any two product laws with equal first and second moments, not only with the Gaussian law.
* The identification of independent standard Gaussian coordinates with `stdGaussian` is now Tau Ceti's pair
  `measurePreserving_toLp_pi_gaussianReal`, `measurePreserving_ofLp_stdGaussian` (2026-12-29). The restated equation
  `pi_gaussianReal_eq_map_stdGaussian` is deleted (15 uses), and so are the proofs built by hand from Mathlib's `map_pi_eq_stdGaussian`.
  Kept: two AMP files, which belong to another project, and plain rewrites with Mathlib's equation, which are as short.
* Suprema over countable dense sets, compared on 2026-12-29: the reductions in `ContinuousProcessChaining.lean`, `GordonProcess.lean`,
  `LevyModulus.lean` and `NormConcentration.lean` are different (dense indices, one index of two, pairs of times, the dual of a normed
  space), and their common part is Mathlib's `Dense.ciSup'` or `Dense.exists_mem_open`. No shared lemma is missing.
* Tau Ceti pull request 75006 (open, 2026-12-29) proves the bounds `20 √(d/n)` for the Rademacher complexity of a family of sets of VC
  dimension at most `d`, and `40 √(d/n)` for the expected uniform deviation of countable families. When it is merged and in the pinned
  version, compare it with `ShatteringCoveringNumber.lean` and `CombinatorialUniformLaw.lean`, and drop what it covers.

## Coverage count (2026-12-29)

Numbered statements of the notes that the blueprint chapter cites: all 43 theorems, 25 corollaries, 9 propositions, 64 lemmas and 116
problems (3.19(a)-(c) and 5.8(b) are left out for the reasons above). Lemmas 4.3, 6.10, 7.3, 9.1, 9.6, 9.7 and Proposition 9.9 were already
available and are now cited in the list at the end of the chapter. Of the examples 30 of 50 are cited, of the remarks 15 of 60.

- [x] Read the uncited examples and remarks one by one. The precise claims (Examples 2.5, 3.10, 3.19, 4.14, 7.9, 8.7, 8.10, Remark 5.18) were
  already covered and are now in the section on definitions and remarks. Example 7.9 has a slip for n = 1 (errata section). The rest is
  motivation or informal discussion. Remark 2.6 (the variance of the largest eigenvalue is of order n^(-1/3)) and Remark 8.22 (a conjecture on
  first passage percolation) quote results or conjectures from outside the notes, without a proof there; they are not formalized.
- [x] Stated once: for random probability measures on any space with `μ i → ρ` weakly in probability, `E ‖∫ f dμ i - ∫ f dρ‖ → 0` for bounded
  continuous `f` with values in a normed space (`tendsto_integral_norm_integral_sub_of_tendsto_measure_notMem_nhds`). Octo search: no
  duplicate. `RandomMeasureConvergence.lean` treats unbounded `f` and starts from this conclusion, so the two fit together.
- [x] Compare `StieltjesInversion.lean` and `StieltjesContinuity.lean` with Tau Ceti's `MeasureTheory/Measure/ResolventTransform/`. The
  continuity theorem for random measures now follows from Tau Ceti's `InProbability.lean` (about 100 lines of proof became 40, and the
  filter need not be countably generated). Kept: the inversion formula against bounded continuous functions and at continuity points, which
  Tau Ceti has only for intervals, and the quantitative comparison of two measures.
- [x] Vague convergence (Problem 9.4(e)): the deterministic theorem is now proved directly, along any filter. New:
  `ProbabilityMeasure.isInducing_integral_compactlySupported` (the integrals of compactly supported functions induce the weak topology). The
  statement for random measures follows from it by Tau Ceti's `Topology.IsInducing.tendsto_measure_notMem_nhds_iff`, and real test functions
  are enough: the separate hypothesis for `E`-valued test functions is gone.
- [x] `RandomMeasureConvergence.lean`: functions with values in a normed space, by Tau Ceti's radial retraction. Kept: the bounded test functions
  have values in the same space, because the measures may be zero there (empirical measures of an empty family), so the theorem on random
  probability measures does not apply.
- In `StieltjesContinuityHalfLine.lean` the theorem `tendsto_integral_norm_integral_sub_of_inv_add` no longer has the
  assumptions `[l.IsCountablyGenerated]` and `[CompleteSpace E]` (changed with approval). Not changed, for the owners: its two private
  lemmas on the span and its closure (about 80 lines) could be replaced by `ProbabilityMeasure.tendsto_of_dense_span` and the theorem on weak
  convergence in probability, applied to the image measures on `[0, 1]`.
* Later cleanup of this chapter's files (2026-12-29): products of absolute values use one lemma instead of repeated proofs, sign
  conditions that no proof used were removed, and the four spectral theorems are stated for general filters. With the owner's approval
  two unused assumptions were removed in `StieltjesContinuityHalfLine.lean`.
