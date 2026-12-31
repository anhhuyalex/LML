# Plan: STAT 260, Mean Field Asymptotics in High-Dimensional Statistics (Song Mei, Spring 2021)

Source: <https://www.stat.berkeley.edu/~songmei/Teaching/STAT260_Spring2021/schedule.html>.
Local copies (not committed, 205 MB): `docs/literature/STAT260_Mei2021/`.
Blueprint chapter: `blueprint/src/chapters/inference_mei.tex`.

## Coverage by lecture

"Covered" means a Lean declaration already states the result, possibly more generally.

| Lecture | Content | Status |
|---|---|---|
| 1 | LASSO, restricted strong convexity bound | covered by Tau Ceti (`lasso_restrictedEigenvalue`) |
| 12 | existence and uniqueness for the lasso state evolution equation | new: `SoftThresholdStateEvolution.lean`; calibration to the penalty in `SoftThresholdCalibration.lean` |
| 1, 12 | Bayati–Montanari asymptotic risk | new, in the restricted isometry regime and in probability: `AMPCompressedSensingLassoRisk.lean`; the general case is open (below) |
| 2 | derivatives of the free energy | covered |
| 3 | Curie–Weiss free entropy | covered |
| 4 | Bayes estimator, `Z2` synchronization | Mathlib `bayesRisk`; spiked Wigner covered |
| 5, 6 | BBP values and overlaps, Gaussian concentration | covered |
| 7 | convexity implies concentration of the magnetization | covered |
| 8–11 | replica method, 1RSB | heuristic in the notes; rigorous RS limits covered |
| 13 | Sudakov–Fernique, `E‖A‖ ≤ √m + √n` | covered by Tau Ceti |
| 13 | Kahane's lemma | covered; new unbounded-Hessian form |
| 14 | Gordon inequality, CGMT | covered |
| 14 | `E σ_min ≥ √m − √n` | new: `GaussianSingularValues.lean` |
| 15, 16 | CGMT analysis of the LASSO, double descent | ridge and ridgeless limits covered |
| 17 | Stieltjes transform, semicircle, Hanson–Wright | covered |
| 18 | Lindeberg principle, universality of the SK free energy | covered |
| 18 | universality of the ground state | new: `ExpectedMaxUniversality.lean` |
| 19 | ISTA and FISTA rates | smooth case cited from Tau Ceti; composite rates proved in `ProximalGradient.lean` (item 4) |
| 20 | belief propagation on trees | covered (`GraphicalModel/PairwiseTree.lean`) |
| 21 | derivation of AMP from BP | heuristic in the notes |
| 22 | AMP state evolution, Bolthausen conditioning | covered |
| 22 | state evolution in compressed sensing | new: `AMPCompressedSensing.lean` (smooth), `…Lipschitz.lean` |
| 22 | state evolution of the lasso iteration (soft thresholding) | new: `AMPCompressedSensingSoftThreshold.lean` |
| 24 | TAP theorem, random features asymptotics | research theorems, not formalized (below) |

## To do: duplicates and generalizations (ahead of new source material)

1. [x] Slepian's lemma (`integral_comp_le_of_covariance_le`) assumed equal variances. It is now a
   corollary of `integral_comp_le_of_sum_covariance_mul_nonneg` (Kahane).
2. [x] Ground state universality, stated for an arbitrary finite configuration space rather than SK.
3. [x] `E σ_min(G) ≥ √m − √n` from `TauCeti.Probability.gordon_integral`, over Tau Ceti's sphere
   nets and its monotonicity of `√k − E‖g_k‖`. The operator norm proof could not be shared: it
   uses Sudakov–Fernique and `private` lemmas.
6. [x] Generalize (3) from the whole sphere to any compact set of unit vectors: Gordon's escape
   through a mesh, with Tau Ceti's `Set.gaussianWidth`. The restriction lemma it needs is now public
   (`measurePreserving_stdGaussian_comp_of_injective`).
7. [ ] Upstream to Tau Ceti: `GaussianSingularValues.lean` and `StandardVector/Restrict.lean`.
8. [x] The fixed point theorem of (Lecture 12) holds for a signal in any space with a continuous
   real scalar action and any bounded continuous `ρ` increasing along rays (group lasso and
   matrix-valued AMP have this shape).
9. [ ] Upstream to Tau Ceti: evenness, derivative and monotonicity of `softThresholdRisk`.
10. [x] The rectangular AMP theorems let a denoiser read the signal entry of its coordinate
    (`IsAmpSideDenoiser`); the former statements are the case where it does not.
11. [x] Denoisers which are only Lipschitz, soft thresholding included: smoothing and stability of
    the iteration (`AMPCompressedSensing{Stability,Lipschitz,SoftThreshold}.lean`).
12. [x] Unbounded signal and noise with finite second moment:
    `tendsto_measureReal_csAmp_of_memLp` (truncation, with `exists_forall_norm_csAmp_sub_le` and
    `tendsto_csStateEvolution_map`). Kept: smooth denoisers with one bound `L` on the derivatives
    (`exists_forall_norm_csAmp_le_of_norm_le` takes a uniform `L`), and one time and one
    observation. Follow-ups are items 45 and 46.
13. [x] Kept: the clamp `max (-|R|) (min |R| s)` is the value of `Set.projIcc (-|R|) |R|`; using
    the Mathlib function would add an order proof at each occurrence and a coercion.
14. [ ] Upstream to Tau Ceti: `softThreshold_eq_max_sub_max` and `lipschitzWith_softThreshold`.
15. [x] The Lipschitz theorem asks only that `τ_s > 0` for `s < t`, not that the noise is nonzero.
16. [x] The private norm helpers of the stability file now use `PiLp.lipschitzWith_toLp_comp` and
    `PiLp.norm_le_norm_of_forall_norm_le`.
17. [ ] The stability lemmas for `csAmp` use the `ℓ²` norm of real vectors; matrix-valued AMP needs
    `PiLp 2` of a normed space per coordinate (no caller).
18. [ ] `isLassoSolution_iff_eq_softThreshold_of_residual` has `Fin n` rows because
    `TauCeti.IsLassoSolution` does; generalize upstream first.
19. [ ] The proximal form `Lasso.isLassoMinimizer_iff_eq_softThreshold` (quadratic form `M`) and
    Tau Ceti's lasso are two conventions for the same problem; a bridge lemma would let the
    fixed point theorem follow from either (no caller).
4. [x] Lecture 19: the composite ISTA and FISTA rates are in
    `ForMathlib/Analysis/Optimization/ProximalGradient.lean`, from the descent inequality of the
    proximal gradient step and the pinned `TauCeti.fista_rate_of_descent`. Current Tau Ceti has
    these rates: replace the file by its theorems when the dependency is updated.
5. [ ] Upstream to Tau Ceti: the Kahane form in (1) contains
   `integral_le_integral_multivariateGaussian_of_sum_nonneg` as the bounded-Hessian case.
20. [x] Calibration of the lasso threshold. New general lemmas:
    `continuousOn_of_strictAntiOn_apply_eq` (`ParametricRoot.lean`) and
    `integral_sq_softThreshold_mul_add_mul_sub`. Kept on `ℝ`: the signal, which is a coordinate
    of the unknown vector; kept Gaussian: the noise, which enters through Mills' inequality.
21. [x] Lasso stability (`LassoStability.lean`). Kept: coordinates `EuclideanSpace ℝ ι`, because the
    `ℓ¹` norm needs them; the codomain is any real inner product space. Reuses Tau Ceti's
    `restrictedLpNorm_compl_le` and `exists_card_eq_and_forall_abs_le`.
22. [x] Increment inequality for Lipschitz functions (`GaussianPoincare.lean`). The `C²`, bounded
    estimate `abs_integral_comp_mul_comp_sub_le_mul_integral_deriv_sq` follows from a different
    argument and also bounds the covariance for general equal variance pairs.
23. [x] `abs_integral_comp_mul_comp_sub_le_mul_integral_deriv_sq` now takes a Lipschitz `f`
    (no `C²` or boundedness): the difference is half the mean squared increment of
    `integral_sq_comp_add_sub_comp_sub_le`, with the same constant.
24. [x] Duplicate search: a private Gaussian linear combination law repeated
    `map_mul_add_mul_prod_gaussianReal` (removed); the measurability of
    `x ↦ P(θ < |f x + g Z|)` is now `measurable_measureReal_lt_abs_add`.
25. [ ] `integral_sq_comp_add_sub_comp_sub_le` uses only that `V` is symmetric and satisfies a
    Poincaré inequality, and that `aU + bv` avoids the non-differentiability set: state it for such
    laws (Tau Ceti `PoincareInequality`) and Hilbert valued `f`. Kept Gaussian: no other caller.
26. [x] `norm_le_of_penalized_objective_le` states the lasso stability for an arbitrary penalty
    with `E` a seminormed space; the `ℓ¹` theorem is derived from it through
    `mul_sum_abs_le_l1_gap` and Stechkin's bound.
27. [x] Closed without a new lemma: the proofs in `SoftThresholdCalibration.lean` already apply
    Mathlib's `tendsto_integral_filter_of_dominated_convergence`, which takes `∀ᶠ` bounds. Two of
    them share only the three line bound `p.1 < q.1 + 1` on a neighbourhood.
28. [x] Several times for Lipschitz denoisers (`tendsto_measureReal_csAmp_joint_of_approximation`).
    Bounded signal and noise remain: the change of variables uses a common bound for the side
    information of `rectAmpField`.
30. [x] Duplicate search: a reindexing lemma for `multivariateGaussian` and negation invariance
    are Tau Ceti's `map_comp_multivariateGaussian` and `IsGaussian.map_neg_eq_self`; the copies
    were deleted.
31. [x] Negation invariance of centered multivariate and standard Gaussian vectors is now two
    instances in `PiNeg.lean`; callers use Mathlib's `Measure.map_neg_eq_self` and
    `Measure.measurePreserving_neg`. `stdGaussian_map_neg` is removed. Upstream candidate.
33. [x] `csStateCovariance_self`, `posSemidef_of_csStateCovariance` asked for smooth denoisers;
    they now ask only for Lipschitz ones.
32. [x] Shared convergence proof for covariance and scalar noise-level variation.
    `MeasureTheory.tendsto_integral_comp_clm_of_polynomial_growth`
    (`MeasureTheory/Integral/BoundedContinuousComp.lean`) now supplies both
    `tendsto_integral_prod_multivariateGaussian` and the private `tendsto_integral_field`.
    Arbitrary input and output normed spaces over any nontrivially normed field, any measure
    with an integrable growth bound and input moment, and countably generated filters.
    The growth coefficient may have either sign. The Gaussian callers retain their existing
    interfaces, and bounded side information remains in the AMP chain.
34. [x] Continuity-set step: Octo found Mathlib's bounded Lipschitz Portmanteau criterion and
    null-frontier convergence. The former assumes a countably generated filter. New
    `tendsto_measureReal_of_null_frontier_of_tendsto_lipschitz_integral` works along arbitrary
    filters of finite measures; total mass convergence follows from the constant test.
    `tendsto_asymptoticallyLikely_iff_measureReal` connects the dependent probability spaces
    to filter convergence. The AMP continuity-set theorem uses these with Tau Ceti's
    `empiricalFiniteMeasure`, including empty populations.
35. [x] Duplicate clamp searches: `max_neg_min_left_eq_self` repeated Tau Ceti's
    `max_neg_min_eq_self_of_abs_le` and is removed. Kept: `abs_max_neg_min_left_le` and
    `abs_max_neg_min_right_le` state the bound `a` for `0 ≤ a`, where Tau Ceti states `|a|`.
38. [x] `abs_lassoGradient_le_of_amp` holds for a linear map between any two real inner product
    spaces. Kept coordinates in `norm_sub_le_of_amp_of_lasso_minimizer`: the `ℓ¹` norm.
39. [ ] The private `abs_div_le_one_and_mul_softThreshold` is the case `g = λ|·|` of Tau Ceti's
    `inv_smul_sub_prox_mem_subdifferential`; a proximal map version of the two lasso theorems
    would cover group and nuclear norms together with to-do 26.
36. [x] The Gaussian field avoids null sets through Mathlib's `Measure.conv_absolutelyContinuous`.
    The one-dimensional field lemma in `AMPCompressedSensingLipschitz` now uses
    `absolutelyContinuous_map_add_mul_prod_gaussianReal` and accepts measurable sets.
    Kept standard Gaussian and scaling since all callers use them; general additive convolution
    absolute continuity already exists in Mathlib.
37. [x] Exact magnitude of the symmetric clamp in any linearly ordered additive commutative group
    (`abs_max_neg_min_eq_min_abs`), and the saturation criterion
    `le_abs_div_sub_softThreshold_iff`. The radius is nonnegative for the clamp equality
    (a negative radius gives a negative right side); the soft-threshold level is positive
    since division at zero would give an incorrect equivalence. The subgradient cutoff
    may be negative but must be at most one.
29. [ ] The local notations `𝐜`, `𝐟`, `𝐟'`, `𝐠` of `AMPCompressedSensingChain.lean` are written out
    in `AMPCompressedSensing.lean`. State the chain lemmas through hypotheses on the denoisers so
    that neither form is needed.
40. [x] `tendsto_asymptoticallyLikely_iff_measureReal` uses
    `eventually_asymptoticallyLikely_iff_measureReal`. The helper in `AMPAdaptive.lean` concludes
    Tau Ceti's `TendstoInProbability`, not a statement about the filter, so it stays.
41. [ ] The sparse lasso assembly is stated for i.i.d. Gaussian designs and bounded signal and noise.
    Only the design hypothesis is abstract. The other two enter through the state evolution of the
    iteration; generalize them there first.
42. [ ] Group and nuclear norm instances of `norm_le_of_penalized_objective_le`: each needs only its
    decomposability bound `g (x + r) - g x - σ ≥ M ‖u‖` (no caller).
43. [ ] `tendsto_integral_comp_softThreshold` uses of `softThreshold` only that it is 1-Lipschitz,
    vanishes at `0` and depends continuously on the threshold: state it for such a family of
    denoisers (no second caller yet).
44. [x] The covariance estimate `abs_integral_comp_mul_comp_sub_le_mul_integral_fderiv_sq` now
    takes a Lipschitz `f` on a finite dimensional inner product space, through the new law
    `map_smul_add_smul_prod_stdGaussian`; the scalar `map_mul_add_mul_prod_gaussianReal` is its
    case `E = ℝ`.
45. [ ] Finite second moments for Lipschitz denoisers (through `IsAmpApproximation`) and for the
    joint law of several times.
46. [x] Duplicates removed: the private average-square norm bound of the truncation file was
    `EuclideanSpace.norm_toLp_le_of_average_sq_le`, and `measureReal_pi_average_le_ge_one_sub`
    now follows from `measureReal_le_average_comp_le`. Kept: the private `norm_le_sqrt_card_mul` of
    the stability file, a bound from entrywise estimates.
47. [x] Duplicates from item 12 removed: the truncation lemmas now use `TauCeti.abs_max_min_le_abs`,
    `Clamp.lean` and the new `tendsto_max_neg_min_natCast`; the private definition `truncation` of
    `IMMSEFiniteMoment.lean` is now a local notation; pseudo-Lipschitz continuity and growth are
    `continuous_of_pseudoLipschitz` and `norm_le_of_pseudoLipschitz`, on any seminormed groups, and
    `tendsto_apply_of_pseudoLipschitz` follows from the first.
48. [x] `abs_average_sub_le_of_pseudoLipschitz` and `tendsto_apply_of_pseudoLipschitz` now take
    arguments in any seminormed group instead of `A → ℝ`. Kept with `(A → ℝ) × S`: the lemmas
    which truncate coordinate by coordinate or bound `∑ a, x a ^ 2`
    (`tendsto_measureReal_average_of_pseudoLipschitz`, `abs_average_sub_le_of_norm_sub_le`).
    Kept real-valued: the averages are compared with integrals of real test functions.
49. [x] Shared lemma `MeasureTheory.tendstoWithGrowth_map_of_norm_le` (maps not increasing the
    norm), used by the square-moment limits of `tendsto_csStateEvolution_map` and of
    `IMMSEFiniteMoment.lean`; `tendstoWithGrowth_map` now needs only a.e. measurable maps and a.e.
    convergence. Kept: the recursion step of `tendsto_csStateEvolution_map`, whose integrand
    depends on the index through the noise level as well as through the map.
50. [x] Duplicates of the deformed semicircle work removed: the empirical probability instance is
    Tau Ceti's, resolvent norm bounds use `norm_resolvent_ofReal_le`, the empirical transform is
    `resolventTransform_empiricalFiniteMeasure` (which now proves the eigenvalue form), and weak
    continuity and the Cauchy–Schwarz bound moved to `StieltjesContinuity.lean`.
51. [ ] Deformed row estimate with a deterministic diagonal for a general variance profile
    (`ResolventRow.lean`): the shift of the spectral parameter works whenever `s_kk ≠ 0`, so it
    would give the deformed Marchenko–Pastur and block-profile laws.
52. [ ] Deformed semicircle law for noise of variance `t` (`D + √t W`, Pastur equation with `t`);
    the stability lemma already has `t`. No caller.
53. [ ] Complex Hermitian noise for the deformed law and for Wigner (the row estimates are real).
54. [x] Shared `AEMeasurable.normalizedResolventTrace` and
    `AEMeasurable.integrable_normalizedResolventTrace` (`ResolventTraceIntegrable.lean`), the
    measurable-family versions of Tau Ceti's continuous ones, now used by the semicircle, deformed
    semicircle and Marchenko–Pastur convergence files. Also removed `Matrix.measurable_nonsing_inv`
    (`MatrixInverse.lean`), an exact duplicate of `TauCeti.measurable_matrix_inv`. Kept:
    `measurable_resolvent_coord_apply`, a single entry of the resolvent.
55. [ ] Free convolution limit without compact support of `μ` (needs Tau Ceti's free convolution
    for general probability measures).
56. [ ] Generalize: "iterates of a holomorphic family of maps, contracting for large `Im ξ`, give a
    holomorphic solution on `C+` by Vitali and the identity theorem" is the argument of
    `RandomFeatureFixedPoint.lean`; the semicircle iteration of `ReciprocalIteration.lean`
    (`tendstoUniformlyOn_iterate_neg_inv_add`) and variance-profile equations are instances. State
    it once for maps into `ℂ^κ` when a second caller needs the continuation.

## Kept specific, and why

* `abs_integral_max_sum_mul_sub_gaussian_le` takes a finite configuration space: the sandwich
  between `max` and log-sum-exp costs `log |S|`, which has no analogue for an infinite space
  without a covering argument (no caller).
* The escape theorem takes `K` compact: the net argument needs total boundedness, and the minimum
  over a general bounded `K` equals the one over its closure (no caller).
* `measurePreserving_stdGaussian_shcherbinaTirozziDisorder` and its cavity analogue are not derived
  from the restriction lemma: their targets are products of product measures, not `stdGaussian`.
* `tendsto_measureReal_lasso_sub_csAmp` needs `0 < ∫ w²`: without noise the effective noise level
  can vanish and the saturation sets are no longer boundary-null.
* The state evolution equation needs `σ > 0`: without noise `τ = 0` also solves it.
* Kahane's lemma is stated on `κ → ℝ`, matching `hasDerivAt_integral_comp_trig`.

## Not formalized, with reasons

* **Replica method and RSB heuristics** (Lectures 8–12): the computations exchange limits and take
  the number of replicas to zero; there is no statement to prove. The rigorous replica symmetric
  limits in the library are linked in the blueprint.
* **Derivation of AMP from belief propagation** (Lecture 21): a heuristic expansion. The rigorous
  object is state evolution (Lecture 22), which is covered.
* **Bayati–Montanari LASSO risk** (Lectures 1, 12, 19): state evolution of the lasso iteration
  (`tendsto_measureReal_csAmp_softThreshold`) and the fact that its fixed points solve the lasso
  (`isLassoSolution_iff_eq_softThreshold_of_residual`) are done, and so is the deterministic
  stability step (`norm_le_of_lasso_objective_le`, a sharper form of Lemma 3.1). For the convergence of the iterates to the minimizer
  in the sparse regime see the next item; needed for the general case: the lower bound on Gaussian matrices restricted to
  the nearly saturated coordinates (their Lemmas 3.2–3.4) and `‖x^{t+1} − x^t‖ → 0`. For the
  latter the deterministic contraction is done (`softThreshold_stateEvolution_increment_contraction`);
  the state evolution of the iterates at several times is done for smooth denoisers
  (`tendsto_measureReal_csAmp_joint`, `tendsto_measureReal_csAmp_increment`; Bayati–Montanari
  Theorem 4.2) and for the soft threshold (`tendsto_measureReal_csAmp_joint_softThreshold`,
  `tendsto_measureReal_csAmp_increment_softThreshold`). `‖x^{t+1} − x^t‖ → 0` is done for
  convergent thresholds and variances (`tendsto_integral_softThreshold_increment`,
  `eventually_tendsto_measureReal_csAmp_increment`; their Lemma 4.3), without their Lemma C.1 or
  the Jacobian argument. `τ_t² → τ*²` for `θ_t = a τ_t` is done from the monotonicity of the state evolution map
  (`monotoneOn_mul_softThresholdRisk_inv_sqrt`, `tendsto_csStateEvolution_softThreshold`;
  their Proposition 1.3 without concavity), so the calibrated iteration stops moving
  (`eventually_tendsto_measureReal_csAmp_increment_of_calibration`). Left there: the exponential
  rate. Possible
  next project; the alternative route is the
  CGMT argument of Lecture 15, using `StandardGaussianOperator.lean`. The calibration of the
  threshold `α` to the penalty `λ` (second equation of Lecture 12) is done
  (`exists_softThreshold_stateEvolution_calibration`); uniqueness of `α` follows in the source from
  the risk limit, so it waits for it.
* Sparse regime of the lasso risk: done. `tendsto_measureReal_lasso_sub_csAmp` shows that for
  large `t` every lasso solution is close to the iterate `x^t` under a restricted isometry
  hypothesis of order `ρn` with `ρ` above the limiting saturated fraction, and
  `exists_tendsto_measureReal_lasso_sub_csAmp_gaussian` discharges it for Gaussian designs when `ρ`
  is small (`exists_tendsto_measureReal_not_hasRIP_gaussian`). The risk formula (their Theorem 1.5,
  in probability) is `tendsto_measureReal_lasso_risk`. Left: every saturated fraction (their
  Lemmas 3.2–3.4) and almost sure convergence.
* Lecture 24, done: TAP and mean field stationarity (`forall_hasDerivAt_spinFreeEnergy_iff`), the
  linear pencil (`Matrix.hasDerivAt_deriv_log_det_fromBlocks`); the Pastur equation is Tau Ceti's.
  Kept: `J` symmetric (otherwise `(J + Jᵀ)/2`), the pencil over `ℝ` (Jacobi's formula holds over any
  normed field; only `log` is real).
* Lecture 24, done: the "free probability heuristics" lemma for `D + W`, with a rate, for general
  independent entries, and the distance to the Pastur solution
  (`integral_norm_trace_resolvent_diagonal_add_sub_pastur_le`,
  `TauCeti.Probability.IsPasturSolution.norm_sub_le`); the Wigner theorem is now its case `D = 0`.
  The bound is uniform in `D`, and the spectral measures of `D + W` converge to `μ ⊞ sc`
  (`tendsto_integral_norm_integral_eigenvalues_sub_freeConv`). Kept: `μ` compactly supported, as in
  Tau Ceti's free convolution.
  Left for the TAP proof: the determinant `E |det(D + W)|`, which needs control of the smallest
  singular values, and the low rank perturbation.
* **Fan–Mei–Montanari TAP theorem** (Lecture 24): a Kac–Rice complexity computation. Tau Ceti has
  only the Kac–Rice upper bound.
* **Mei–Montanari random features asymptotics** (Lecture 24): a linear pencil analysis; the
  ridgeless limit that is available is `tendsto_randomFeatures_ridgeless`. Done: existence and
  uniqueness for large `Im ξ` of the solution of the two self-consistent equations of Definition 1
  (`Complex.exists_forall_existsUnique_randomFeatures_fixedPoint`), and its analytic solution on the
  whole upper half plane (`Complex.exists_analytic_randomFeatures_fixedPoint`, Definition 1).
  Done: concentration of the resolvent trace of the pencil, as a case of matrices with
  `H a b = h a b (x a) (x b)`
  (`measureReal_norm_normalizedResolventTrace_kernel_sub_integral_ge_le`); the Gram concentration
  is now a corollary of the same rank theorem.
  Done: by symmetry the mean trace is one diagonal entry per block
  (`integral_normalizedResolventTrace_kernel_eq_sum_types`).
  Done for Gaussian data: the fluctuation of a quadratic form of Lipschitz features
  (`variance_bilinear_self_comp_stdGaussian_le`). Kept: Gaussian rather than spherical data (no
  Poincaré inequality on the sphere in the library).
  Open: the leave-one-out equations for those two entries, and so the limit of the mean of the
  Stieltjes transform of the pencil (their Proposition 8.4) and the derivative
  identities giving the bias and the variance. Kept: uniqueness among solutions in the closed upper
  half plane (the contraction uses `Im νₖ ≥ 0`).

## Errata found

* Lecture 24 (random features), linear pencil slide: the lower left block must be `−Zᵀ`, not `Zᵀ`.
* Lecture 24 (TAP), mean field slide: the free energy omits `−(λ/2) Σ Y_ii (1 − m_i²)`.

* Bayati–Montanari (LASSO risk), Proposition 1.4: `λ(α) → −∞` at the left end holds only for
  `δ < 1`; for `δ ≥ 1` the limit is `0`. Minor: every `λ > 0` is still attained.
* Lecture 9, solution text: states `λ < 1` where `λ > 1` is meant.

## 2026-12-24 convergence refactor verification

Written for: the STAT260 formalization runner. Worktree based on `208b15c4` (concurrent changes
may move HEAD). Octo scope `repo:anhhuyalex/LML` returned
`tendsto_integral_prod_multivariateGaussian`, `TendstoWithGrowth.tendsto_integral`,
`hasDerivAt_integral_comp_add_mul_of_dominated`, and empirical-measure convergence lemmas.
Lean Explore returned an unknown-tool error for `search_summary`; local Mathlib and Tau Ceti
source search provided the fallback.

- Q1 checked: Mathlib provides dominated convergence and continuous linear evaluation; the new
  result supplies the polynomial-growth dominator rather than restating that theorem.
- Q2 changed: both Gaussian integral proofs use this one dominator; local Tau Ceti searches for
  composition and polynomial moment integral convergence found no equivalent result.
- Q3 changed: no finite-measure, probability, Gaussian, real-domain or nonnegative-growth-
  coefficient hypothesis in the shared result. Countably generated filters retained for
  Mathlib's dominated convergence (general nets need not obey dominated convergence).
  Integrability of the two growth terms is needed for nonzero integrals: an uncontrolled
  escaping concentration can have pointwise limit zero and an integral staying positive.
- Q4 checked: the helper extends the existing composition-convergence module with no new
  definition, root import, or public dependency on AMP.
- Q5 checked: the helper and migrated proof fragments are short. The standalone slow-proofs
  runner at the documented `agent/tools/slow_proofs` location is absent locally.

Current-module Lean compilation succeeded for the composition, Gaussian covariance, and AMP
Lipschitz modules. Logs: `/tmp/stat260-growth-base.log`, `/tmp/stat260-growth-gauss.log`,
`/tmp/stat260-growth-amp.log`. Axiom audit `/tmp/stat260-growth-axioms.log` confirms only
`propext`, `Classical.choice`, `Quot.sound` for the shared theorem, covariance theorem, and
both Lipschitz AMP state evolution theorems. Full-tree build pending. The three changed declarations were measured at 2,532, 9,820, and
2,090 heartbeats respectively in `/tmp/STAT260GrowthCount.log`,
`/tmp/STAT260GaussCount.log`, and `/tmp/STAT260AMPCount.log`.

### Empirical frequency and saturation progress

- The new `AMPCompressedSensingFrequency.lean` isolates empirical frequencies from the smooth
  approximation argument. `tendsto_measureReal_csAmp_frequency_of_approximation` proves
  the fixed-time limit for an arbitrary measurable set of observation/signal pairs whose
  frontier has zero mass. The original state evolution only tested pseudo-Lipschitz functions.
- Q1 checked: reused Mathlib's `tendsto_integral_thickenedIndicator_of_isClosed`,
  `measure_closure_of_null_frontier`, complement real-mass formula and `Measure.conv_absolutelyContinuous`.
  The existing bounded-Lipschitz Portmanteau converse assumes a countably generated filter.
- Q2 checked: Octo and local search found Tau Ceti empirical finite measures and the LML
  `forall_tendsto_measureReal_le_dist_iff`. The latter converts real to extended-real tails,
  and the new equivalence connects the real tails to the asymptotically likely filter.
  The private Gaussian null-set proof is now a consequence of the shared absolute continuity
  result. Clamp duplicate follow-up recorded above.
- Q3 changed: finite measures suffice for the continuity-set result, total mass is derived, and
  the index filter is unrestricted. The null-frontier hypothesis is necessary (point masses at
  positive numbers tending to zero can give zero mass to the singleton zero in every approximant).
  Measurability of the test set ensures the complement formula for every approximating measure.
  The positive Gaussian noise level excludes atoms at an absolute threshold; without noise a
  signal atom at the threshold is possible.
- Q4 checked: no public wrapper definitions added. The frequency theorem lives separately from
  the underlying AMP convergence proof.
- Q5 checked: the proofs use the general bounded-test convergence, empirical-measure integration
  and Gaussian absolute continuity; each proof is under 50 lines.

Initial module checks for the general continuity-set theorem and the AMP frequency theorem passed,
with standard axioms in `/tmp/stat260-frequency-axioms.log`. The source then moved into its own
module and gained the absolute-threshold and soft-threshold saturated-frequency theorems.
All three compile together in `/tmp/stat260-final-frequency.log`; the relocated Lipschitz
module and the soft-threshold dependency also compile (`/tmp/stat260-final-lipschitz.log`,
`/tmp/stat260-soft-threshold-module.log`). The general frequency, boundary-null, absolute
threshold, and saturated threshold proofs cost 4,302, 673, 1,271 and 837 heartbeats
(`/tmp/STAT260FrequencyCount.log`). The two arbitrary-filter Portmanteau proofs cost 1,612
and 1,460 heartbeats (`/tmp/STAT260PortCount.log`), the affine Gaussian proof 647, the
filter equivalence 141, the clamp equality 654, and the saturation criterion 1,083.
Final axiom audit in `/tmp/stat260-final-axioms.log` confirms only standard axioms for all
ten new public declarations audited. The final frequency module recompiled after moving the
helper within the proof to respect the line length convention. Blueprint statements and registry
entries were updated. The full library build is pending.

Next source step: use the limit of `csStateEvolution` together with convergence of the
Gaussian threshold probabilities as the scales and thresholds tend to their calibrated limits.
Search found `TendstoInDistribution.tendsto_measure_preimage_of_null_frontier` in Tau Ceti and
`tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure` in Mathlib. These supply the
large-time continuity step; the bounded Lipschitz criterion is only needed for the empirical
AMP limit. Then use the strict calibration gap to choose a positive margin and transfer the
fixed-time frequency result to the sparse restricted-isometry stability bound.
