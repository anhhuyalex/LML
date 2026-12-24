# Plan: formalizing the Loureiro lecture notes

Source: [SpinGlasses_Loureiro_source_text.md](SpinGlasses_Loureiro_source_text.md) (3346 lines). Conventions:
[portkey_autoformalization_prompt.md](portkey_autoformalization_prompt.md). Blueprint chapter:
`blueprint/src/chapters/inference_loureiro.tex` (to be written; input after the two Zdeborova chapters).

Every item of this plan appears in the blueprint chapter, with links to existing declarations. Every statement of the notes gets one of three outcomes in the blueprint: a link to existing Lean code, a new proof, or
a remark saying why it is not formalized (heuristic derivation, simulation, or cited result with no proof in the notes).

## What already exists (link, do not reprove)

| Notes | Lean |
|---|---|
| Curie-Weiss large deviations (Theorem 1), free entropy, variational formula | `ForMathlib` and `SpinGlasses/Talagrand/Hopfield/CurieWeiss`; `curieWeiss_ldp_upper`, `curieWeiss_ldp_lower` |
| Binomial bounds `e^{dH}/(d+1) <= C(d,k) <= e^{dH}` (2.12) | `TauCeti.choose_le_exp_mul_binEntropy`, `Nat.exp_mul_binEntropy_lt_succ_mul_choose` |
| Spinodal field, stability | blueprint `prop:inference-zk:spinodal` |
| Nishimori identity (Gaussian channels) | `SpikeNishimori.lean` |
| Bias-variance decomposition of a linear estimator (7.6-7.8) | `LinearRegression.DoubleDescent.linearEstimator_bias_variance_isotropic` |
| Hermite basis of `L^2(gamma)`, Parseval, expansion, product basis, rotation average (Appendix A) | Tau Ceti `gaussianHermiteHilbertBasis`, `gaussianHermitePiBasis`, `gaussianVectorHermite`, `integral_aeval_hermite_mul_add_mul_gaussianReal`; Mathlib `Polynomial.derivative_hermite` |
| Proximal map (used by the Moreau envelope) | Tau Ceti `TauCeti.prox`, `eq_prox_iff`, `lipschitzWith_prox` |
| Marchenko-Pastur law and Stieltjes transform (Corollary 2) | `ForMathlib/Probability/Distributions/MarchenkoPastur.lean`, `RandomMatrix/MarchenkoPastur*` |
| Block matrix inverse (B.4) | Mathlib `Matrix.invOf_fromBlocks₁₁_eq`, `invOf_fromBlocks₂₂_eq` |
| State evolution of AMP | `AMPStateEvolution.lean`, `AMPRectangular.lean` (bounded denoisers) |

## Work packages, in order

- **A. Leftover AMP items (first, as requested).**
  A1: denoisers with linear growth (Lipschitz) and pseudo-Lipschitz tests of order 2, by truncation and the
  Gaussian operator-norm bound (`GaussianMatrixNorm.lean`). Lecture 3 needs this: ridge regression uses linear
  denoisers. A2: matrix-valued AMP by interleaving the columns in time, and the joint limit of the two rectangular
  chains.
  Status: matrix-valued AMP is done (`AMPMatrix.lean`, an instance of the denoisers of linear combinations of the
  past in `AMPLinear.lean`). The joint limit is done: both chains are read off one iteration whose denoisers read
  the iterate one step back (`rectAmpDelay`), see `tendsto_measureReal_rectAmpField_{fst,snd}_joint`.
  A1 is done for symmetric matrices (`AMPLipschitz.lean`,
  `tendsto_measureReal_ampMemField_goeAction_of_lipschitz`). Open: the rectangular form for Lipschitz denoisers. Kept open because no source text and no
theorem of the library calls it. The route: (i) state evolution for Lipschitz denoisers multiplied
by factors `s_n → 1` (the reduction uses `√((n+m)/n)`), from the fixed-denoiser theorem and
`norm_ampMemField_sub_le`; (ii) in `AMPRectangular.lean`, apply it to the clamped signal and replace
the boundedness of `IsAmpDenoiser` by linear growth in the integrability arguments. The
identification lemmas of `AMPRecursion.lean` now assume positive semidefinite covariances instead of
bounded denoisers, so they already apply to Lipschitz denoisers.
- **L1 (done, `RidgeSelfConsistent.lean`, for any finite measure on `[0, inf)`). Ridge self-consistent equation (7.14-7.27, C.9-C.11, E.22-E.37).** For a finite family of eigenvalues
  `s_i >= 0`: the degrees of freedom `sum (s_i/(s_i+nu))^a`, existence and uniqueness of `nu` with
  `alpha nu - lambda = nu/p * sum s_i/(s_i+nu)`, monotonicity, the ridgeless limit, the explicit isotropic solution.
- **L2 (done, `CoResolvent.lean`). Matrix identities and ridge algebra (8.4, 8.8, B.1-B.3, E.18, E.30, E.41-E.45).** Push-through, the two forms
  of the ridge estimator, the resolvent identities that turn (E.19) into (E.32) and (E.46).
- **L3 (done, `ReplicaSymmetric.lean`). Exercise 2 (4.35-4.37).** Inverse and determinant of the replica-symmetric bordered matrix, over any finite
  replica index type.
- **L4 (done, `MoreauEnvelope.lean`). Exercise 5 (4.89).** Gradient of the Moreau envelope in `x` and derivative in the step, on a Hilbert space,
  on top of `TauCeti.prox`. Model independent: `ForMathlib`.
- **L5 (done, `HermiteCorrelation.lean`; one dimension, as used by the notes). Gaussian expansions (A.6, 8.11-8.14).** `E f(Z) g(Z') = sum_n mu_n(f) mu_n(g) rho^n` for `rho`-correlated
  standard Gaussians, its special cases for Hermite polynomials, and the feature moments of (8.11-8.14).
- **L6 (done, `RidgeClassicalLimit.lean`, any square-integrable rows). Exercise 6 limits (7.9-7.10).** `n -> infinity` at fixed `d`, by the strong law for `X^T X`.
- **L7 (done, `MarchenkoPasturRidge.lean`, `RidgeProportional.lean`). Isotropic proportional asymptotics of ridge
  regression (7.15-7.16, E.35).** From the Marchenko-Pastur convergence already in the library. Kept: the bias is
  averaged over the signal (a fixed signal needs rotation invariance of a Gaussian design; no caller).
- **L8 (done, `GaussianSmoothingLogDeriv.lean`, `FixedPointStability.lean`). Denoiser identities (D.14-D.15) and
  Lemma 1 (on any normed space).** D.20-D.21 are Mathlib's `integral_tilted_mul_self` and `variance_tilted_mul`.
  Not formalized: (6.23)-(6.25), which need regularity of the likelihood that the notes do not state (phase
  retrieval has a Dirac likelihood).
- **Exercises 3 and 4** (missed in the first version of this plan). Exercise 4: its Gaussian differentiation is
  `GaussianPrice.lean`; the formulas with the integral over `y` are not formalized (regularity not stated).
  Exercise 3 is part of the replica computation.
- **L9 (Theorem 2 done, `DeterministicEquivalent.lean`, `RidgeResolvent.lean`).** Silverstein-Bai at `z = -lambda`:
  finite-size mean square bound against any bounded matrix, any `B` with `Sigma = B B^T`, independent entries with
  fourth moments. Not done: complex `z`, the isotropic form of Definition 8, almost sure convergence, (C.15) for
  general `A`.
- **L9b (done). Corollary 1 (C.22-C.24).** `DeterministicEquivalentDeriv.lean`: mean square convergence passes to
  derivatives (`MeanSquareDeriv.lean`), with `nu'` from `RidgeSelfConsistentDeriv.lean` (any finite spectral measure)
  and the resolvent derivatives of `ResolventDeriv.lean`. Kept: `z = -lambda` real negative; test matrices general.
  Result 1 stays not formalized: it rests on the Gaussian equivalence principle, which is not a theorem of the notes.
- **L10. Blueprint chapter, errata remarks, full checks, report.** Nodes are added with each package, not at the end.

## Recorded as not formalized (with the reason)

- Replica method (Section 4): analytic continuation in the number of replicas and exchange of limits are not
  justified in the notes. Only its exact algebraic steps are formalized (L3, L4).
- Belief propagation to GAMP and the heuristic state evolution (Appendix D): approximations without error bounds.
  The rigorous statement is the AMP state evolution theorem.
- Gaussian equivalence principle (Definition 1): the notes state it as a principle, not a theorem.
- Figures and finite-size simulations.

## Errata found so far (each to be rechecked in Lean before it goes in the blueprint)

1. (7.27) and (E.37): the isotropic ridgeless bias for `alpha < 1` is `rho (1 - alpha)`, not `alpha^2 rho/(1-alpha)`
   or `(1-alpha)/alpha^2`. Derivation: `nu = 1/alpha - 1` in (E.35).
2. (7.26)-(7.27): the range is `alpha < 1`, not `alpha > 1`.
3. After (7.19): `nu >= lambda/alpha`, not `nu >= lambda`.
4. (4.83), (4.91): the Moreau envelope is `min_z f(z) + |z - x|^2/(2 tau)`.
5. (3.8): the posterior weights are `exp(-beta loss)` and `exp(-beta penalty)`.
6. (2.17): the maximum is over `m` in `[-1, 1]`.
7. (A.10): the sum is over all `j >= 0`, and the term is `f_j g_j / j!` for the unnormalised coefficients.
8. (B.2): the correction term is `+(n-d)/z^2`.
9. (E.45), first line: the last term is `- nu nu~`.
10. (7.7) omits the factor `1/d` of the covariance `Omega/d`; in (7.10) the variance is `sigma^2/(alpha d) Tr(...)`,
    not `sigma^2 alpha/d Tr(...)` (checked in Lean: `n` times the variance trace converges).
11. Lemma 1: the conditions are `|f'(x*)| < 1` and `|f'(x*)| > 1`.
12. (6.20): the integrand is `Z f^2`; (6.24)-(6.25): the square is outside the expectation and there is a factor
    `1/rho^2` (checked on paper only).
13. (4.57): the integrand is `Z f_* f_y`, not `Z f_y` (follows from Price's theorem; checked on paper for the
    integral over `y`).

## Generalization and de-duplication to-do list

Done:
- `cast_choose_le_exp_mul_binEntropy` deleted; callers use `TauCeti.choose_le_exp_mul_binEntropy`.
- Denoisers of linear combinations of the past (`AMPLinear.lean`): one theorem for every choice of matrices `Q`;
  matrix-valued AMP is one choice.
- The linearisation trace identity of `BorderedInverse.lean` is derived from `CoResolvent.lean`
  (`trace_inv_mul_sub_smul_one` with `z = w²`) instead of being proved a second time.
- The one-dimensional Gaussian rotation lemma of `HermiteCorrelation.lean` is replaced by
  `IsGaussian.measurePreserving_smul_add_smul` (any centred Gaussian measure on a separable Banach space), which
  `IsGaussian.map_add_cos_smul_add_sin_smul` now uses as well.

To do:
- G5. `GaussianSmoothingPath.lean` (heat equation along a path) is the one-row case of
  `GaussianPrice.lean`; it is kept because it allows Banach values and polynomial growth. The cos/sin interpolation of
  `Interpolation/Covariance.lean` could be derived from `GaussianPrice.lean` for Gaussian vectors written as linear
  images of standard ones; not done, since its statement is for abstract independent Gaussian families.
- G6. `GaussianSmoothingLogDeriv.lean` assumes a bounded likelihood; exponential growth would suffice (no caller).
- G1 (done). The block iteration did not need the selection matrix of `AMPLinear.lean`: a delayed denoiser is
  enough (`ampDelayField`, `ampStateEvolutionAt`, `ampCovarianceAt`, joint theorem
  `tendsto_measureReal_ampDelayField_goeAction_joint`). The iteration without memory is the case `p = Fin.last`.
- G7. Duplicate search (Octo, scope `repo:anhhuyalex/LML` and Mathlib; queries on mixtures of product measures,
  marginals of multivariate Gaussians, Lipschitz evaluation, state evolution): no duplicate of the new lemmas.
  `integral_mixture_block` is an application of `MeasureTheory.integral_sum_smul_prod`. `lipschitzWith_eval_comp`
  (a restatement of `LipschitzWith.eval`) is deleted.
- G8. Duplicate search for the A1 helpers (Octo, `repo:anhhuyalex/LML` and Mathlib: pseudo-Lipschitz averages and
  transport cost, block strong law, mean-square closeness, clamping). Removed: a one-block strong law that restated
  `ae_tendsto_mean_infinitePi`, and private clamp bounds that restated `ForMathlib/Algebra/Order/Clamp.lean`.
  Not used: `TendstoWithGrowth` (`GrowthConvergence.lean`) tests against continuous functions of all variables,
  while the AMP labels live in a bare measurable space and the limit is in probability.
- G9. `tendsto_measureReal_average_of_pseudoLipschitz` is for `A → ℝ` and order 2. A finite-dimensional normed
  space in place of `A → ℝ` needs a radial truncation, and order `p` needs the `p`-th moments; no caller for either.
- G10. `tendsto_average_sq_of_close` (`AMPSecondMoment.lean`, private) is model independent and holds in any inner
  product space: move it to `ForMathlib/MeasureTheory` or `Topology` when a second caller appears
  (the truncation argument for Lipschitz denoisers is the likely one).
- G2. State `AMPLinear` for matrices with a finite column type (`Matrix (κ τ) (Fin τ) ℝ`) instead of `Fin (d τ)`, if a
  caller needs it: matrix-valued AMP over an arbitrary finite column type then avoids the `finProdFinEquiv` reindexing.
- G3 (closed). G1 did not need a selection matrix, so `sum_block_smul` has no second user.
- G4. For each new Loureiro theorem (L1-L8): finite index types instead of `Fin p`, inner product spaces instead of
  `R^N` (L4), arbitrary finite measures for spectra instead of finite eigenvalue families (L1, if the proofs allow).
- G11 (done). Searches made while proving A1 (Octo, `repo:anhhuyalex/LML` and Mathlib: norm monotonicity, limits of
  positive semidefinite matrices, Gaussian square-root representation, operator norm of Gaussian matrices, smooth
  truncation): the arctan truncation facts moved to `ForMathlib/Analysis/SpecialFunctions/ArctanTruncation.lean`;
  the two Gaussian product lemmas moved to `ForMathlib/Probability/Moments/GaussianContinuity.lean`, now for vector
  valued integrands of polynomial growth; the coordinatewise domination bound is `PiLp.norm_le_mul_sum_norm`;
  positive semidefiniteness of limits uses Mathlib `isClosed_setOfPred_posSemidef`;
  `exists_measureReal_l2_opNorm_gaussian_gt_le_exp` is universe polymorphic.
- G13 (done). `ForMathlib/LinearAlgebra/Matrix/TraceCfc.lean` was an exact copy of Tau Ceti's
  `Matrix.IsHermitian.trace_cfc`; deleted.
- G14. `ResolventTraceConcentration.lean` (complex `z`, McDiarmid, exponential tails, independent columns) and the
  private variance bound of `DeterministicEquivalent.lean` (real `lambda`, Efron-Stein) prove concentration of the same
  trace by two routes; one statement for complex `z` with test matrices would serve both, if complex `z` is added.
- G12 (done). Octo searches on the A1 helpers: `sqrt_inv_mul_sum_sq_eq_norm_div` moved from `AMPAverages.lean` to
  `PiLpLipschitz.lean` (namespace `EuclideanSpace`), and `norm_toLp_le_of_average_sq_le` is now derived from it.
  Kept: the private set-covering bounds of `AMPLipschitz.lean` and `PseudoLipschitzAverage.lean` (different shapes,
  one caller each); `NTK.integral_quadForm_sq_stdGaussian` is a Gaussian case of `QuadraticFormVariance.lean`
  with its own exact formula, left in place.
- G13 (done). `ForMathlib/LinearAlgebra/Matrix/TraceCfc.lean` was an exact copy of Tau Ceti's
  `Matrix.IsHermitian.trace_cfc`; deleted.
- G14. `ResolventTraceConcentration.lean` (complex `z`, McDiarmid, exponential tails, independent columns) and the
  private variance bound of `DeterministicEquivalent.lean` (real `lambda`, Efron-Stein) prove concentration of the same
  trace by two routes; one statement for complex `z` with test matrices would serve both, if complex `z` is added.
- G12 (done). Octo searches on the A1 helpers: `sqrt_inv_mul_sum_sq_eq_norm_div` moved from `AMPAverages.lean` to
  `PiLpLipschitz.lean` (namespace `EuclideanSpace`), and `norm_toLp_le_of_average_sq_le` is now derived from it.
  Kept: the private set-covering bounds of `AMPLipschitz.lean` and `PseudoLipschitzAverage.lean` (different shapes,
  one caller each); `NTK.integral_quadForm_sq_stdGaussian` is a Gaussian case of `QuadraticFormVariance.lean`
  with its own exact formula, left in place.
- Kept in A1: pseudo-Lipschitz tests of order 2 only (the second-moment limit is what is available), real valued
  iterates, denoised values with mean 0, bounded signal, denoisers Lipschitz with constants independent of the size.

Checked and kept:
- `ReplicaSymmetric.lean` and `inv_fromBlocks_replicate` (`BorderedInverse.lean`) both invert bordered matrices, but
  the second assumes the upper-left block invertible, which would add the hypothesis `r + (s - 1) q ≠ 0` to the first.
- `smul_one_add_vecMulVec_mul_eq_one` is a rank-one case of Mathlib's `add_mul_mul_inv_eq_sub` (Woodbury); it is
  kept because it gives the inverse of `a • 1 + b • J` in closed form and only needs the two scalar conditions.
- `HermiteCorrelation.lean` is stated for scalar Gaussians. A version on `R^d` would use `gaussianHermitePiBasis`
  (Tau Ceti); it has no caller.
- The joint convergence of integrals (weakly convergent measures, uniformly convergent integrands) is a general
  lemma, `FiniteMeasure.tendsto_integral_of_tendsto`; the Stieltjes transform of the Marchenko-Pastur law as a real
  integral is now public and used by the log-integral formula instead of being proved inside it.
- `MoreauEnvelope.lean` is already stated on a Hilbert space, `RidgeSelfConsistent.lean` for a finite measure.

Checked after L6-L8 and Exercise 4:
- Price's theorem is stated for any finite Gaussian vector and family of matrices, not for a correlated pair.
- The fixed point stability lemmas hold over any nontrivially normed field.
- Joint convergence of integrals is stated for integrands with values in a normed space.
- The classical limit of ridge regression holds for any square integrable rows (no Gaussianity).

## Findings from the duplicate search

Queries (scope `repo:anhhuyalex/LML`, some with `mathlib`): ridge bias-variance; Moreau envelope; Hermite basis;
Curie-Weiss; phase retrieval state evolution; random features; deterministic equivalent; Gaussian correlation
expansion. No existing ridge self-consistent equation, Moreau envelope gradient, or Hermite correlation expansion was
found.
`cast_choose_le_exp_mul_binEntropy` restated `TauCeti.choose_le_exp_mul_binEntropy`; it has been deleted.

- G15 (done): the deterministic equivalent is stated for independent samples `x_i : ℝ^d` with a common second moment
  matrix `S`, `E x_i^T C x_i = tr(C S)` and `Var(x_i^T C x_i) <= v ||C||^2` (no identical distribution, no linear
  model). `x_i = B z_i` with independent entries is a corollary (`v = (2+kappa) d s^2`). Arbitrary sample spaces
  need no extra statement: push the law forward to `ℝ^d`. Kept: `ℝ` rather than `RCLike` and a real negative
  spectral argument (positivity of `M + lambda` gives the resolvent bound and `q_i >= 0`; no caller needs complex
  `z`); finite dimension (the bound divides by `d`).
- G16 (done): `norm_deriv_le_of_norm_deriv_deriv_le` and mean square convergence of derivatives hold for functions
  with values in any real normed space. My matrix resolvent derivative restated Mathlib's
  `hasDerivAt_resolvent_const_left` and was deleted. The two integrability lemmas became
  `integrable_comp_resolvent` (any continuous function of the resolvent). Octo found no existing Landau-type bound.
