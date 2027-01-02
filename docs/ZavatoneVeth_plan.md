# Formalization plan: J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks* (Harvard, 2024)

Source: `docs/SpinGlasses_ZavatoneVeth_source_text.md`.

## Rules for this plan

* Where the thesis argues heuristically (replica method, Edgeworth series, conjectures), find the
  strongest rigorous statement available from other sources, Tau Ceti and LML, with as few
  hypotheses as possible, and say in the blueprint what differs from the thesis.
* Search Octo and LeanExplore (for Tau Ceti, which Octo does not index) before writing a lemma.

## Work packages

| Package | Thesis part | Targets |
|---|---|---|
| P1 | Ch. 2, App. A: exact priors | scale-mixture representation of the deep linear prior; moments (2.17); characteristic function (2.10); ReLU mixture (2.16), (2.18); large-width limit (§2.4.3); tail parameter (2.19) |
| P2 | Ch. 16, App. J: volume elements | Cauchy–Binet form of the finite-width volume element; infinite-width metric determinant |
| P3 | Ch. 7: Hebbian committee | error probability |
| P4 | Ch. 14, 15: sampling | Langevin / Ornstein–Uhlenbeck sampling in a chosen geometry; fixed-point stability |
| P5 | Ch. 10–13: linear Bayesian networks | scale mixtures; ridgeless learning curves; Lemma 12.2.1 |
| P6 | Ch. 4–6: Gardner capacity | the rigorous pieces (Hermite expansion of the kernel and its derivative) |

Chapters 3, 8, 9 are to be surveyed when reached.

## P1 design

`MLPShape.deepLinearOutputLaw` equals the law of
`√(C_W^(d) · (‖x‖²/dIn) · ∏_ℓ ‖g_ℓ‖²/n_ℓ) · g` with independent standard Gaussian vectors
`g_ℓ ∈ ℝ^{n_ℓ}`, `g ∈ ℝ^{dOut}`, where `d` is the number of layers. No positivity assumption on
widths. Induction on `MLPShape`.

**Done:** the representation (`ScaleMixture.deepLinearOutputLaw_eq_map_scaleMixture`) and the
Gaussian limit under `∑ 1/n_ℓ → 0` (varying depth). Upstream commit `15bd7e42` proved the former
`sorry`s of `DeepLinear/`; its fixed-depth limit is now derived from ours.

Also done: moments of every real order (`integral_sumSq_rpow_deepLinearOutputLaw`).

Also done: the characteristic function at any depth and (2.10).

Also done: the positive-part mixture (`MeasureTheory.lintegral_comp_posPart_sq_pi`), the tool for
(2.16).

Done: the scale mixture, moments and characteristic function for every positively homogeneous
activation, and the ReLU layer factor (2.18).

Done: the Gaussian limit for every positively homogeneous `σ`
(`tendsto_map_eval_gaussianInit_of_tendsto_sum_inv_hiddenWidths`), from the model-independent
`ForMathlib/Probability/Moments/ProdSampleMean`.

Done: the measure-level ReLU mixture (2.16)
(`DeepLinear/ReLUMixture.map_eval_relu_gaussianInit_eq_sum`).

Done: the tail parameter (2.19) (`DeepLinear/Tails`): matching bounds `exp(-c ρ^{2/d})` for every
positively homogeneous activation and the resulting equivalence `θ ≥ d/2`. The thesis's bound needs a
rate constant inside the exponent.

Done: the Bessel-`K` density (2.11) (`DeepLinear/BesselDensity`), from Tau Ceti's Macdonald integral
and the generic density of a Gaussian scale mixture.

Done: the Meijer `G` density (2.14) as the Mellin--Barnes integral that defines it
(`map_eval_linear_eq_withDensity_mellinBarnes`), from the inversion theorem for any Gaussian scale
mixture (`ScaleMixtureMellin`) and the complex chi-squared moments (`GammaComplexMoments`). Done:
(2.13), the same form for the characteristic function (`charFun_eval_linear_eq_mellinBarnes`), from
the Mellin--Barnes form of the Laplace transform of any positive variance
(`integral_exp_neg_mul_eq_mellinInv`). Kept: linear activation in the Meijer form
(the ReLU prior is the mixture (2.16) over widths); a `G`-function definition has no second caller.
The large-width
correction (2.21) is done for the characteristic function, with an `O((Σ 1/n)²)` error uniform in
depth (`exists_norm_charFun_map_eval_sub_le`). Open: the corresponding expansion of the density.

Generalisation notes for (2.21):
* `abs_prod_one_add_sub_le` (private) bounds `∏ (1 + u)` uniformly in the number of factors; LML
  `Asymptotics.isBigO_finset_prod_sub_one_add` is asymptotic with a fixed index set, so both stay.
* The blocks share one law `ν`; block-dependent laws (mixed activations) would replace `τ s` by
  `Σ τ_ℓ / n_ℓ`. No caller yet.

**Kept specific:** the mixture is for ReLU. A leaky ReLU does not switch units off, so its layer is
a sum of two differently scaled chi-squared variables and the components are not linear networks.

**Generalizations not yet done:**

* Batches of inputs: the scalar mixture holds for one input only; for several inputs the output is
  conditionally a matrix Gaussian with a random Gram covariance (Ch. 1, Ch. 3).
* Non-zero bias variance breaks the homogeneity and is not covered.

## Chapter 3 (spectra of Wishart products)

**Done:** (3.10)/(3.11) at real negative spectral argument, by iterating a sample covariance with a
random population (`RandomMatrix/RandomPopulation`, `RandomMatrix/GaussianProduct`). No replicas.

**Open:**
* Done: the limiting eigenvalue distribution and its Stieltjes transform (3.4)/(3.5) at every
  depth (`exists_measure_tendsto_eigenvalues_gaussianProduct`), from a continuity theorem on the
  half line that needs the negative axis only (`StieltjesContinuityHalfLine`); weak convergence
  gives the upper half plane by the existing continuity theorem. Open: that the limit law has a
  density. Done since: the polynomial equation (3.10) at complex `z` off the negative axis
  (`productEquation_of_mem_slitPlane`).
* Structured factors (§3.2.3): the step theorem takes any population, so row and column
  correlations need only a product with deterministic square roots between the layers.
* Extreme eigenvalues (§3.3), without replicas. Done: the right edge of the limit law is exactly
  `inf (1 + 1/A) ∏ (1 + c A)` (`exists_measure_productEdge_gaussianProduct`), from compact support,
  the lower bound, and the general edge lemma
  `MeasureTheory.exists_lt_measure_Ioi_eq_zero_of_deriv_ne_zero`. (3.48)-(3.50): `isLeast_productEdge`,
  `isLeast_productEdge_equalWidth`. The lower edge when all `c_ℓ < 1` is
  `sup (1 - 1/B) ∏ (1 - c B)`, with the closed form (3.51), (3.52) (`GaussianProductLowerEdge`). Open: no outliers for the finite
  matrices; the lower edge of the nonzero spectrum when some `c_ℓ ≥ 1` (atom at zero). The edge lemma could also give the
  Marchenko-Pastur edges; no caller yet.
* Non-Gaussian layers: the step theorem only needs four moments for the new layer, but the norm
  bound of the previous product is proved for Gaussian entries.
* The widths hypothesis `n₀ → ∞`, `n₀/n_ℓ → c_ℓ` matches the thesis.

## Chapter 6 (kernel at nearly collinear inputs)

**Done:** (6.4) exists in `[0, ∞]` for every `f ∈ L²` of the Gaussian and equals `∑ n cₙ² / n!`
(`Gaussian/Moments/KernelLeftDerivative`); it equals `E f'(Z)²` for locally Lipschitz `f` with
`f, f' ∈ L²` (so it is finite for ReLU). Generic parts: the left derivative of a nonnegative power
series (`SpecificLimits/PowerSeriesLeftDerivative`) and Stein's identity for locally Lipschitz
functions (`IntegrationByParts/LocallyLipschitz`).

**Sobolev criterion (done):** (6.4) is finite iff `f` is a.e. a primitive of `g ∈ L²`, with value
`E g²` (`Moments/KernelSobolev`), so every jump gives divergence. Generic parts: Stein's identity for
primitives and a Gaussian Hardy inequality (`IntegrationByParts/Primitive`), from which the locally
Lipschitz results are now derived.

**Open:**
* A `(1 - q)^(-1/2)` rate for a general jump (done only for `sign`, by the arcsine law; no caller).
* Possible generalisations (no caller): the criterion on `ℝⁿ` by Tau Ceti's multivariate Hermite
  basis; variance `v ≠ 1`.
* Appendix C.6: the `sign` and `erf` kernels and `E erf'(Z)²` are done
  (`Gaussian/SignCorrelation`); the ReLU kernel is `NTK.expected_relu_mul_relu_bivariate`. The
  constants of the quadratic, hyperbolic tangent, Swish and Mish activations (numerical) are not.
* The capacity statement itself (Chapters 4, 5) is a replica computation.

## Chapter 7 (Hebbian committee machines)

**Done:** the sequential limit (`Optimization/StorageCapacity/HebbianCommittee`): Gaussian
crosstalks for fixed width with a.e. continuous activation; Gaussian internal field and the margin
probability (7.9) as the width grows, for `g ∈ L⁴` of the Gaussian. Generic parts: the shifted
Gaussian mean to second order and the CLT with slightly shifted arguments
(`Gaussian/LocalShiftCLT`).

**Open:**
* Joint limits with `K = O(N)`: done for `C⁴` activations (see "Section 7.3: joint limits"); less
  smooth or unbounded activations are open.
* Done: the reduction from random patterns to independent signs is
  `SpinGlasses.iIndepFun_hasLaw_uniform_mul_column_of_ne` (blueprint link).
* The perceptron (7.10) alone is the classical CLT and has no separate statement.
* `L⁴` could be lowered to uniform integrability of the shifted squares; no caller needs it.

## Chapter 8 (perturbation theory for finite Bayesian networks)

**Done:** Conjecture 8.3.1, leading posterior mean, as an inequality with an explicit remainder
(`Optimization/Renormalization/LinearReadoutPosterior`). With `δ = S θ - S₀`, `E‖δ‖⁴ ≤ ε²` and
`sd O ≤ a`, the error is `2aε(C + ‖DΦ‖² + ‖DΦ‖C√ε)`; if `a, ‖δ‖ = O(width^{-1/2})` this is
`O(width^{-3/2})` against a leading term `O(width^{-1})`. The bracket of (8.5) is `DΦ` with
`Γ = S₀ + β⁻¹`, unit readout variance, and `YᵀY = n_d G_yy`. Generic parts:
`Moments/TiltedFirstOrder` and the second order bounds for `tr (A+H)⁻¹G` and `log det (A+H)`
(`Matrix/RidgeResolvent`).

**Open:**
* `E‖S - S₀‖⁴ = O(width⁻²)` is proved for one hidden layer with any activation
  (`Moments/IndependentAverageFourthMoment`). Done since: deeper priors with `|φ|, |φ'|, |φ''| ≤ B`
  (`Renormalization/FeatureKernelConcentration`, `exists_integral_featureKernel_sub_pow_four_le`).
  Lipschitz activations (ReLU included) are done at every depth
  (`Renormalization/FeatureKernelConcentrationLipschitz`), for infinite width covariances with
  positive variances, so collinear inputs are covered
  (`Gaussian/Moments/KernelCorrelationLipschitz`: Price-type Lipschitz dependence on the correlation
  up to `±1`). Generalisations not done: inputs of zero variance; polynomial growth activations
  (the Hermite argument gives it for `f, f' ∈ L²`, but the covariance bound needs control of `f`
  uniformly over standard deviations, and the kernel fluctuations need higher moments); the square
  root perturbation bound (`InnerProductSpace/SqrtSub`) for bounded self-adjoint operators on
  Hilbert spaces (the proof uses an eigenbasis). Kept: `exists_abs_integral_multivariateGaussian_sub_le`
  (positive definite `T`, any pseudo-Lipschitz test function of the whole vector), which now has no
  Lean caller; the bounded activation theorem, which needs no definiteness.
* The higher order terms of Appendix D. Done: the second order term for a bounded tilt of any
  probability measure (`Gibbs/TiltedSecondOrder`,
  `abs_integral_tilted_sub_sub_covariance_sub_le`). To do: tilts that are only bounded above (needs
  sixth moments of the kernel fluctuation), and the order general in `n` through cumulants.
  (The posterior covariance to first order is
  `abs_covariance_tilted_sub_sub_le`, for bounded-above tilts; its correction is the third joint
  cumulant. Kept: real observables with `D₁D₂ ∈ L²`, needed by the Cauchy--Schwarz remainder.)
* Section 8.4 is done: (8.8) is `tendsto_mul_likelihood_kernel_sub`; the convolutional case is
  `mixedLinearLaw` with spatial shifts as mixing maps (with the (D.112) error recorded); (8.15),
  (8.16) are `integral_mean_pi`, `covariance_mean_pi`. The temperature limits (8.6), (8.7),
  (8.9) are done, including a singular limiting kernel
  (`ForMathlib/Analysis/Normed/Ring/ShiftedResolvent`). Done: the projector `p`
  exists for every normal operator in finite dimensions (`InnerProductSpace/KernelProjection`). Kept:
  finite dimension (on a Hilbert space one needs closed range).
* Vector valued observables: apply the scalar statement to each linear functional.
* The evidence is written with `det` and `trace` of matrices, not of operators: the Gaussian
  integral used (`multivariateGaussian`) is a matrix statement.

## Chapter 9 (drift and dimensionality)

**Done:** (9.6)-(9.7) with explicit remainders, in a general inner product space
(`InnerProductSpace/ParticipationRatio`). The constant 48 is not optimised.

**Open:**
* Done: (9.11)-(9.13) were already covered by `tendsto_mul_covariance_mixedLinearLaw` and
  `integral_normalizedGram_mul_normalizedGram_eval_linear`; (9.8) at the last hidden layer
  (`DeepLinear/KernelPosteriorLikelihood`, over `fderiv_regression_likelihood`). The hypothesis
  that `Cw^ℓ G` is positive semidefinite is kept (automatic for a nonempty family of widths).
* Done: (9.9), corrected (`tendsto_mul_likelihood_dimensionality_sub`): the thesis drops the
  kernel fluctuations, which are of the same order (blueprint remark).
* (9.8), (9.9) at earlier layers need the joint law of two layers.

## Chapters 11-13 (linear Bayesian learning curves)

**Done:** the two facts behind Lemma 12.2.1: the law of `Z A` depends only on `AᵀA`
(`GaussianCholesky`), and anisotropic ridge is isotropic ridge after whitening (`RidgeResolvent`).
Lemma 12.2.1 itself (`RandomFeatureWhitening`, `Matrix.mul_eq_mul_of_chain`): the features are
`D G C⁻¹` with `G` any measurable function of the layer products, so widths may vary and no sign
condition on the ridge parameter is needed. Kept: real entries and Gaussian data (the reduction is
Gaussian rotation invariance).
Done: the matrix measurability lemmas moved from `NTK` to
`ForMathlib/MeasureTheory/MeasurableSpace/MatrixOps`, over any measurable semiring. They are the
composed forms; `TauCeti.measurable_matrix_mul` is the statement for the multiplication map.

**Open:**
* (12.25) at `L = 1` is rigorous from the double descent theorems (blueprint
  `thm:zv:unstructuredCurves`). At every depth the cases `α_min < 1` are rigorous
  (`DoubleDescent/DeepFeatures.lean`, `thm:zv:deepUnstructured`). The third case of (12.23) holds for any
  structured covariances (`risk_structured_eq`). The second case holds with arbitrary weight
  covariances when `R C₀ᵀ` is a multiple of an orthogonal matrix (`StructuredDeepFeatures.lean`); the
  other spectra are reduced (`…_of_residual`) to
  `dist (Rθ, col (R C₀ᵀ G))² → κψ(κ)`, open: an anisotropic Marchenko-Pastur limit of a quadratic form
  (ridge limit `λ → 0`). The first case is rigorous for any deterministic features with a bounded
  nonzero spectrum (`DoubleDescent/LowRankRidgeless.lean`,
  `tendsto_measure_lowRankRisk_sub_equivalent`, blueprint `thm:zv:lowRankRisk`). Open: apply it to
  random layers at `L ≥ 2`. Done: lower bounds for products of Gaussian layers
  (`DoubleDescent/GaussianProductSingularValue.lean`). To do: an asymptotic form in the
  proportional regime, the transfer to random `M` (uniformity over a good event), and
  (spectrum bounds, using
  `exists_tendsto_measure_norm_inv_gram`, and the limits of `κ`, `S/p` from products of Wishart
  matrices).

**Reuse and generalization pass after the low rank case:**
* `dotProduct_mulVec_le_of_l2_opNorm_le` duplicated `Matrix.abs_dotProduct_mulVec_le`; removed.
* Tau Ceti's least singular value bounds (`LeastSingularValue/Basic`) cover sub-Gaussian entries but
  give a threshold of order 1 at a fixed aspect ratio; the risk argument needs order `√p`. Kept.
* To do: sub-Gaussian entries in the order `√p` bound (the chi-squared step is Gaussian only); move
  it under `ForMathlib`; general index types in place of `Fin` there and in the low rank theorems;
  check `TauCeti.meas_gt_le_div_sq_of_integral_sq_le` for the tail bound
  `measure_le_abs_two_mul_dotProduct_add_quadForm_pi`.
* Kept: `MMᵀ = U diag s Uᵀ` is a representation of `M` (spectral theorem) with `s ∈ [s₀, s₁]` a
  real assumption; `hp0 : 0 < p k` is used for the ratios at every `k`, to weaken to `∀ᶠ`.
* Propositions 12.3.1, 12.3.2, 12.6.1, 13.1.1 are replica predictions. Rigorous routes to look at:
  `L = 0` from the ridge regression results in `Optimization/LinearRegression`; `L ≥ 1` from free
  probability for products of Wishart matrices (see the Chapter 3 section above).
* Done: the spectrum inequalities behind Lemmas 12.4.1 and 12.4.2 (`RidgeSelfConsistent`). The
  formula (12.23) they are inserted into is not formalized.

## Chapters 14-15 (sampling in spiking networks)

**Done:** `W₂² = tr (√S - √T)²` for commuting covariances, giving (14.14) and (14.15)
(`Gaussian/WassersteinCommute`, over Tau Ceti's Bures formula).

**Open:**
* Done: the law at time `t` of the linear sampler (14.13) and invariance of its Gaussian target
  (`BrownianMotion/LinearLangevinLaw`, `hasLaw_langevin`, `conv_map_affine_langevin`, over Tau
  Ceti's Gaussian affine image and convolution). Tau Ceti's `invariant_ouKernel` is the case
  `A = C = 1`; a transition kernel for general `A` would subsume both (no caller yet).
* Infinitesimal invariance under the "complete recipe" (14.12) is done
  (`Integral/CompleteRecipe`, locally Lipschitz potentials on open sets). As printed, (14.12) has
  the wrong sign on the correction `Φ` for state dependent matrices. Open: invariance under the
  semigroup (existence: see below for constant matrices).
* Done: Chapter 15 concavity of the log-posterior for Gamma shapes `≥ 1`
  (`PoissonCompressedSensing`, `Analysis/Convex/LogAffine`);
  critical points are maxima by Tau Ceti's
  `ConvexOn.isMinOn_of_hasFDerivWithinAt_of_forall_apply_sub_nonneg`;
  shapes below one give an unbounded density (blueprint remark). Monotonicity of the preconditioned
  flow is `ConvexOpt.hasDerivAt_comp_of_neg_gradient` for `g ↦ f (Γ g)`. Done: the trajectory converges to a MAP estimate
  (`PoissonSensing.exists_tendsto_gradientFlow`, from the general
  `ForwardGFTrajectory.exists_tendsto_of_convex`; `gf_convex_convergence` now only asks for
  differentiability along the trajectory and the gradient inequality against `z`). Existence of the
  solution is done for shapes `> 1` (section "Chapter 15: global existence"). The sampler's infinitesimal
  invariance is done (section "Invariance of the samplers").

* Done: pathwise existence, uniqueness, stability and measurability for any Lipschitz drift with a
  continuous forcing in a Banach space (`Analysis/ODE/AdditiveForcing.lean`): (14.11), and (14.12)
  with constant matrices, when `grad U` is Lipschitz.
* Done: forward existence, uniqueness and measurability for a locally Lipschitz, one-sided Lipschitz
  drift on a finite dimensional inner product space (semiconvex `U`), via the time-dependent form
  of `exists_forall_nonneg_hasDerivAt_of_isCompact`. Kept: finite dimension (compactness of balls;
  a Hilbert space with `b` Lipschitz on balls would need a truncation argument, no caller), and a
  one-sided bound on all of `E`. Still open: drifts on an open domain (Poisson likelihood with a
  Gamma prior), state dependent noise; the
  law of the solution (invariance under the semigroup, needs the Fokker-Planck equation).
  To do: derive the existence part of the linear sampler from it where that shortens `LinearLangevin`.

**Appendix I.3 (MAP circuit stability), done:** linear stability of the `(q, p)` circuit for all time
constants (`Matrix/DampedStability`), which the thesis leaves open. Done: nonlinear global stability
of the full `(g, p, z)` circuit with positive `p`, `z`
(`PoissonSensing.exists_circuit_solution_tendsto`, from `PrimalDualCircuit.exists_solution_tendsto`).
Zero counts are covered (`s k = 0`, via `0 ≤ us i`). Open: noise.

## Chapter 16 (representational geometry)

**Done:** the second moment identity behind the infinite width metric (16.13), for any measurable
activation derivative (`StandardVector/RidgeSecondMoment`). (16.9) is Tau Ceti's
`Matrix.factorial_mul_det_mul_diagonal_mul_conjTranspose`; (16.14) is the matrix determinant lemma.
The second coefficient is identified with `2Ω' e^Ω` by the derivative of a Gaussian average in the
variance (`Gaussian/VarianceDerivative`), with no regularity of the function.

**Open:**
* Done: `g = E[φ'² w wᵀ]` by differentiating under the expectation
  (`ForMathlib/MeasureTheory/Integral/FeatureKernelDeriv.lean`), for Lipschitz activations
  differentiable at the preactivations; the ReLU case is
  `fderiv_fderiv_integral_comp_mul_comp_of_absolutelyContinuous`. The general theorem needs only a
  Lipschitz bound and derivatives at the two points.
* Ricci scalar (16.15): done by the Appendix J.3 radial curvature (below). The finite width
  closed formula (16.10) is done: `det_sq_mul_coordinateScalarCurvature_shallowMetric`
  (`Optimization/Renormalization/ShallowCurvature.lean`), from the general rank one formula
  `scalarCurvatureOfJet_sum_vecMulVec` (`ForMathlib/Geometry/Manifold/RankOneSumCurvature.lean`).
  The thesis prefactor `-3/n³` is wrong; it is `-1/n³`. The Riemann tensor at finite width is
  `riemannOfJet_sum_vecMulVec`.

## Duplicate and generalization pass after Appendix J.5.1 and D.3

Done: the likelihood bounds now reuse `norm_sub_sub_smul_le_of_norm_deriv_sub_le_mul_abs`,
`PosSemidef.l2_opNorm_inv_add_smul_one_le` and Tau Ceti's `PosSemidef.det_le_det_add`; the private
one layer mean in `DeepLinear/Moments.lean` is `integral_normalizedGram_layer`.

To do:
* Done: `norm_sub_sub_fderiv_le_of_lipschitz_fderiv` moved from `NTK` to
  `ForMathlib/Analysis/Calculus/QuadraticTaylor.lean`. Kept beside Tau Ceti's
  `LipschitzOnWith.norm_sub_sub_fderiv_le`: it has the sharp constant `L / 2` instead of `L` and
  needs the Lipschitz estimate only at the base point.
* Done: the mean and covariance of an i.i.d. sample mean (`SampleMeanWeight.lean`) are public.
  Kept private: integrability and convex membership (no second caller).
* `DeepLinear/Moments.lean` is over 1000 lines; its two coordinate integrability lemmas are special
  cases of the `L⁴` marginals used in `KernelMoments.lean`.
* Generalizations: `B` vector valued in the finite width expansion; general even moments of the
  layer kernel (Wishart); a non Gaussian `Q`-free likelihood with any uniformly `C^{1,1}` weight is
  already `tendsto_mul_integral_mean_mul_comp_mean_div_sub`.

**(J.174) at `β = ∞`, done for `y ≠ 0`** (`tendsto_mul_integral_mean_mul_zeroTemperature_sub`):
the weight is bounded, so the general expansion applies through
`ContDiffAt.exists_norm_sub_sub_fderiv_le_mul_sq`. `y = 0` is done
(`IndependentSum/SampleMeanNegativeMoment`, `tendsto_mul_integral_mean_mul_rpow_mean_div_sub`),
assuming a finite negative moment at one width; blueprint remark: the ReLU violates it. Generic
parts: `E f(mean)` decreases in the sample size for convex `f`, and the exponential lower tail of a
nonnegative mean. A small ball bound `P(A ≤ t) ≤ (t/x₀)^β` now suffices
(`..._of_measureReal_le`, over `integrable_rpow_neg_of_measureReal_le_le`), and it holds with
`β = 1/2` for a linear activation (`measureReal_gaussianReal_sq_le_le_rpow`).
Kept: `measurePreserving_pi_comp_injective` (LML), the identical-law case of Tau Ceti's
`measurePreserving_pi_comp_embedding`, with some sixty callers.

## Second duplicate and generalization pass (spiking to depth two)

Done: two duplicates removed (the filtered spike limit is `TauCeti.tendsto_one_add_mul_pow`, the
decay of `(K + t)⁻¹` is Mathlib's `resolvent_tendsto_cobounded`); the hand proved Hölder triples use
the existing instances; the square root expansion is now a corollary of the second order delta
method `tendsto_mul_integral_comp_mean_sub` (Tau Ceti has the delta method in distribution only).

To do (no caller yet):
* the delta method and `tendsto_mul_integral_comp_mean_sub` for Hilbert space valued `A` with a
  bilinear second derivative (needs the cross terms of two independent coordinates);
* the Sylvester identity for `x : F →L[ℝ] E` between two spaces (rectangular matrices);
* the Wick covariance of coordinate products in `DepthTwoKernel.lean` is model independent; move it
  to `ForMathlib` when a second file needs it, with `Ψ + Ψᵀ` in place of symmetric `Ψ`;
* the spike increment identity holds for any symmetric quadratic form over a commutative ring.

## Appendices not covered

* A, E, G.1, G.3: derivations behind the chapter results listed above; not separate targets.
* B, C.2-C.5, C.7, F, G.1: replica computations; C.8, H.5, I.6-I.8, J.7: numerics and data.
* C.1, D.1: Hermite polynomials, Isserlis, matrix series; in Mathlib, Tau Ceti or LML.
* D.3.1: done exactly (`DeepLinear/KernelMoments.lean`), all widths, second moments of the output
  kernel; mean (D.87) and cross layer covariance (D.88). Third cumulants are
  `O(width⁻²)` at every depth and for any mixing (`DeepLinear/MixedCumulants.lean`); cumulants of
  order five and higher are not bounded (no caller).
* D.7.3: the zero temperature limits (D.250)-(D.253) are done (`DeepLinear/ZeroTemperature.lean`),
  from the Gaussian process formulas. The `1/n` predictor corrections (D.236)-(D.239) and their
  low temperature limits (D.241)-(D.247) are done (`DeepLinear/PredictorCorrection.lean`).
* D.3.2, D.5: the one layer mean and second moment for convolutional and skip layers, given the
  earlier layers (`normalizedGram_sqrt_mul_sigma` with `integral_normalizedGram_layer`).
* D.8 and (D.176) at depth two: done (`DeepLinear/DepthTwoKernel.lean`).
* D.3.2 unrolled: done (`DeepLinear/MixedKernelMoments.lean`), exact mean and second moment
  recursions at all widths for any mixing (convolution, skip). **(D.112) is false from depth two
  on** (`variance_kernel_depthTwo_shift`): position shifts are shared between the two factors. The
  posterior corrections for convolutional networks that use it need the shared-shift formula.
  Kept: the law is over a finite input batch of coordinates `Fin (n ℓ)`, as in `MLPShape`.
* D.4 at all depths: (D.176) (`DeepLinear/MixedCovariance.lean`); the perturbative partition
  functions D.4.1-D.4.3 are formal expansions, only their consequences are formalized.
* D.6: done (`DeepLinear/Comparisons.lean`): the linearized Aitchison recursion and the
  `α → 0` limit of the Li-Sompolinsky root. Their formula (D.220) itself is not formalized.
* D.5: done for arbitrary skip connections (`DeepLinear/SkipKernel.lean`, `SkipCovariance.lean`):
  mean kernels `k t • G`, fourth moment concentration, covariance limit
  `g l l' (G_ac G_bd + G_ad G_bc)`, posterior correction `g ℓ T • G (Φ + Φᵀ) G / w`.
* F.6: done (`Optimization/LinearRegression/ReplicaArchitecture.lean`), as statements about the
  replica formulas: global optimal widths, optimal depth, the two layer NN model, the bottleneck
  regime. Two errors found (blueprint `rem:zv:errorRfNnGap`, `rem:zv:errorBottleneckMonotone`).
  Kept: two layers in the NN comparisons (the thesis does the same).
* G.5: done (`ForMathlib/Probability/RandomMatrix/Ridge/RidgeSelfConsistentLargeLoad.lean`):
  the first terms of the large width expansion of the self consistent equation, with only a
  finite second moment (blueprint `rem:zv:errorWidthFactor` for a typo in (G.176)). (G.180) and
  (G.181) substitute these into replica formulas. The remainder of (G.174) is bounded with a third moment
  (`abs_sub_add_div_le_of_ridgeless_selfConsistent`). (G.179) has the
  explicit remainder `2 (m₃ + m₂² / m₁) α / κ³` (`abs_mul_integral_sq_sub_div_le_…`).
* H.2 and H.3.1: done (`Optimization/SpikingNetwork.lean`): spike increment and Metropolis
  acceptance (over Tau Ceti), membrane dynamics, decay limit and variance limits. H.3.2, H.3.4 and
  (H.74) are substitutions into the membrane dynamics plus the modelling step `θ ← Γr`. Not
  formalized: the nonlinear stochastic differential equations of H.3.2-H.3.4 as processes (they
  need an existence theory for the spiking term `o`).
  Kept: `ℝ` valued matrices and vectors, since the model is stated coordinatewise.
* H.4: done. The finite time and two time covariances for any drift
  (`ForMathlib/Analysis/Normed/Algebra/ExpSylvester.lean`), the process (H.81) with its covariance
  and stationary limit (`ForMathlib/Probability/BrownianMotion/`, on Tau Ceti's Wiener integral
  and vector Brownian motion), the `W₂` formulas, and the KL formulas (section "Gaussian KL
  divergence" below). (H.87)-(H.89) lose a complex conjugate (blueprint
  `rem:zv:errorNormalDrift`). (H.81) solves the integrated form of (H.80)
  (`langevin_eq_sub_integral`, integration by parts and variation of constants, no stochastic
  Fubini theorem).
  Kept: deterministic integrands in the vector lemma (adapted integrands have no caller); the
  entrywise covariance (Mathlib's `cov` is scalar).
* H.2.5 (first spike as `ρ ↑ 1`) is `EquicorrelationLimit.lean`; the later time steps are
  heuristic in the thesis. Kept: `Ψ` with unit variance and a `ρ` independent `Γ`.
* I.4: a modelling variant (Gaussian noise); gradient ascent of a quadratic, nothing to prove.
* I.5: done (`ForMathlib/Probability/Distributions/SpikeAndSlab.lean`): soft thresholding a Laplace
  variable gives the spike and slab prior, the same for posteriors, and the drift in `u`. (I.93)
  misses `sign u` (blueprint `rem:zv:errorSpikeDrift`). Invariance of the posterior under the corrected
  sampler is done. Not done: existence of the dynamics and convergence to the posterior. Kept: a common rate and weight for all coordinates.
* J.2.3-J.2.4: the two dimensional Ricci formula (J.34) is done (with (16.10)), and its specialisation
  (J.35) to three units (`…_shallowMetric_three`, prefactor `2/27` for the thesis's `2/9`),
  (J.97) is the existing `hasDerivAt_integral_comp_affine_gaussianReal_of_bounded`.

## Appendix J.3: the Gaussian evaluation (J.94)-(J.96) (done)

* `integral_inner_mul_inner_mul_comp_inner_stdGaussian_of_hasDerivAt` is Stein's lemma to second
  order, on any finite dimensional inner product space; (J.96) is the case `h = φ'²`. It sits next
  to the derivative free form of the same second moment used for (16.13).
* Derivatives of exponential growth (covers monomial activations); the bias is a constant, to be
  integrated by the caller.

## Appendix J.4: the tangent kernel metric (J.143)-(J.152) (done)

* `fderiv_fderiv_integral_inner` (features in any real inner product space; replaces the scalar
  version) applied to `(f, c, c • x)` in `fderiv_fderiv_integral_mul_add_mul_one_add_inner`; the
  shallow network is `f = φ(z)`, `c = ξφ'(z)`. The second layer weight enters only through `ξ² =
  E v²`, so it is not integrated over.
* Kept: `φ''` bounded (the thesis says "suitably regular"; weak derivatives would cover ReLU
  features but not `c = φ'`). Bounded `U` is needed because the features contain `c x • x`.
* Thesis typo: the last term of (J.150) has `x_μ` for `x_ν`.
* (J.153)-(J.157) are `integral_tangentKernelMetric_stdGaussian` (bias fixed, derivatives up to
  order four of exponential growth); the thesis formula checks. (J.158) still assumes bounds
  (its Price lemma takes polynomial growth).
* (J.158) is `hasDerivAt_tangentKernelMetric_isotropic`, from Price's theorem in variance form;
  (J.159)-(J.160) restate (J.157) with it. Needs `σ ≠ 0` and `s > 0` (square root).
* Burges' formula (J.93), used by the thesis to define every metric and proved in no section of it,
  is `half_fderiv_fderiv_diag_sub_eq_mixed`; (J.233) is `fderiv_fderiv_bilin_features`.

## Appendix J.2.2, J.6.1, J.6.2: finite width volume and kernel metrics (done)

* (J.41) is Tau Ceti's `Matrix.factorial_mul_det_mul_diagonal_mul_conjTranspose`.
* `ForMathlib/Analysis/Calculus/KernelMetric.lean`: (J.204) and (J.217), uses Tau Ceti's
  `HasFDerivAt.smul_of_eq_zero_right`.

## Appendix J.5.1: finite width correction

* The thesis expansion (J.172) is formal. Rigorous form: `SampleMeanWeight.lean`,
  `n (E[B̄ h(Ā)] / E h(Ā) - E B) → Cov(L A, B) / h(a)` with `Ā` in a separable Hilbert space and
  `L` the derivative of `h` at `a`; for the Gaussian likelihood and any number of datapoints it
  is `(m / 2) Cov(tr (Ψ A), B)`. No networks in the statement. The uniform Taylor bound is
  `ForMathlib/Analysis/Matrix/GaussianLikelihoodTaylor.lean` (`Q` arbitrary).
* (J.161)-(J.162) are Tau Ceti's Jacobi formula; (J.176)-(J.177) are `SampleMeanVolume.lean`.
* Kept: an inner product on `F` (the moment bound is `integral_norm_average_pow_le`); `B` real,
  apply entrywise; `c > 0`, since the bounds grow like powers of `1 / c`.
* The output weights are integrated out in `Renormalization/LinearReadoutPosterior`.
* **Thesis error, (J.175):** `⟨√det g⟩` and `√det ⟨g⟩` differ at order `1/n`, not `1/n²`
  (`tendsto_mul_integral_sqrt_mean_sub`, one dimension, prior). (J.176) expands the latter.

## Appendix J.5.2: monomial magnification factor (done)

* `Optimization/Renormalization/MonomialMagnification.lean`: `χ` strictly increasing on `[0, 1]`,
  `χ ≥ d + 2q`, and (J.197). Uses Tau Ceti's Chu-Vandermonde and Gauss polynomial derivative.
* `ForMathlib/Algebra/Order/SingleSignChange.lean`: the one sign change bound.
* (J.191)-(J.192) are the cases `(q, q)`, `(q, q - 1)` of
  `integral_pow_two_mul_mul_pow_two_mul_correlated` (all pairs of even powers), by Mehler and
  `integral_hermite_mul_pow_gaussianReal`. Kept: unit variances (scale the powers for others).
  Odd powers give `₂F₁(-a, -b; 3/2; ρ²)`; no caller.

## Appendix J.1 and J.3: curvature of shallow network metrics (done)

* `ForMathlib/Geometry/Manifold/HessianCurvature.lean`: curvature of a Hessian metric jet
  (Shima 2007, Proposition 3.2), over Tau Ceti's `riemannOfJet`, for any finite index type.
* `ForMathlib/Geometry/Manifold/RadialHessianCurvature.lean`: scalar curvature of
  `F(|x|²) I + 2 F'(|x|²) x xᵀ`, then (J.112), (J.117), (J.135) with the thesis's spurious factor
  `3` removed (checked numerically in dimensions 2, 3, 4 as well).
  Source of the factor: the sign of the quadratic Christoffel terms in (J.3).
* Kept: the statements about metric functions are on `EuclideanSpace ℝ (Fin n)` because Tau Ceti's
  `coordinateScalarCurvature` is; the jet statements are for any finite index type.
* (J.138)-(J.140) are correct and done in `MonomialCurvature`; uniqueness of the turning point for
  every `d ≥ 2`, `q > 1/2`, which the thesis only suggests. `1 < d < 2` is not covered (the cubic
  has a negative leading coefficient; no integer case).

## Duplicates and generalizations (to do)

Second pass, over the kernel metric, Stein and monomial curvature files.

* Done: the second derivative along an affine map in `KernelMetric` is now
  `TauCeti.fderiv_fderiv_comp`.
* To do: a product rule for the mixed derivative of `K₁ x y * K₂ x y`. It would contain
  `fderiv_fderiv_conformal_kernel` and the factor `1 + ⟪x, y⟫` of the tangent kernel, and it is the
  step of the deep tangent kernel recursion. No second caller yet.
* Done: Stein's lemma to first and second order along linear forms and the Gaussian tangent kernel
  metric allow exponential growth (`HasGaussianLaw.memLp_comp_of_abs_le_exp`).
* Kept: `norm_toLp_two_le` (Mathlib gives the norm as a square root, not this bound);
  `integral_add_const_mul_sum_four` (private bookkeeping); the Gram kernel theorem and the neuron
  theorem of `FeatureKernelDeriv` (the latter needs one derivative of `φ`, the tangent kernel two).

Pass over the Appendix J files.

* Done: the kernel differentiation theorem is stated for arbitrary square integrable features on a
  normed space (no finite measure, hypotheses almost everywhere); the neuron case is derived from it.
* `FeatureKernelDeriv`: Hilbert space valued features (inner product kernel) have no caller.
* `MonomialMagnification`: `(j + 1/2)ₙ` in double factorials is a private helper; Tau Ceti has the
  product form `two_pow_mul_ascPochhammer_eval_div_two` only. Real degree `q` gives non
  terminating series: kept.
* `RadialHessianCurvature`: `EuclideanSpace ℝ (Fin n)` because of `coordinateScalarCurvature`; a
  general inner product space version needs Tau Ceti's definition generalized first.
* `KernelMetric`, `SingleSignChange`: already on normed spaces and ordered rings.

Found with Octo (`repo:anhhuyalex/LML`, `mathlib`):

* `Approximation.Sampling.maureySampling` is the case `k = 1` of
  `integral_norm_average_pow_le` with the sharp constant `1` in place of `4`: both kept.
* `integral_norm_average_pow_le` is stated for a common bound `M` on the moments; a sum of
  individual moments is possible but has no caller. The matrix version is fourth moment only (the
  caller's), and could be stated for all even orders and rectangular matrices.
* The Jensen bounds of `RidgeSelfConsistent` are for measures on `ℝ` (the file's convention
  `ξ = id`); a spectrum on a general space follows by pushing the measure forward.
* `integral_inner_mul_inner_mul_comp_inner_stdGaussian` could allow vector valued `f` and a general
  Gaussian measure in place of the standard one.
* `wassersteinEDist_two_multivariateGaussian_rpow_two_of_commute` is for centred laws; with means
  one adds `‖m₁ - m₂‖²` (no caller).

Pass over the files of Chapters 9, 14, 16, Appendix C.6 and I.3:

* Done: three private helpers duplicated Tau Ceti and are replaced by
  `Matrix.PosDef.map_ofReal`, `LinearMap.trace_comp_eq_zero_of_inner_left_eq_neg` and
  `TauCeti.measurable_real_sign`.
* Done: the quadratic pencil statement is public (`Matrix.PosDef.re_neg_of_quadratic_pencil`); an
  `RCLike` or operator version on an inner product space has no caller.
* `ParticipationRatio`: `⟪e, K⟫` could be any continuous linear functional on a normed space, but
  `‖K‖²` needs the inner product in the expansion: kept.
* `VarianceDerivative` is one dimensional. The multivariate statement in the covariance is Tau
  Ceti's `hasDerivAt_integral_multivariateGaussian_interpolate`, which assumes `f ∈ C²`; the
  version without regularity is open.
* `SignCorrelation`: `E [erf (a X + b) erf (c Y + d)]` with offsets has no closed arcsine form;
  scalings are covered since `X`, `Y` are arbitrary: kept.
* `CompleteRecipe` is on a vector space; the manifold version would use Tau Ceti's divergence
  theorem (no caller).

* Done: `map_dotProduct_eq_of_gram_eq` allows different numbers of Gaussians on the two sides.

* `abs_integral_tilted_sub_sub_covariance_le` (bounded tilt and observable) and
  `Moments/TiltedFirstOrder` (square integrable) expand the same tilted mean; the first could be
  derived from the second with worse constants: both kept.

* Done: `tr M(M+ν)⁻¹ = d - ν tr (M+ν)⁻¹` is stated over a commutative ring
  (`Matrix.trace_mul_inv_add_smul_one_eq_card_sub`).
* Done: `PosSemidef.trace_mul_inv_add_smul_one` is derived from the Hermitian version.
* `integral_id_smul_gaussianReal_eq` needs a derivative everywhere; it could be derived from the
  locally Lipschitz argument when the function is real and `C¹`, but it is vector valued: kept.
* `GaussianProduct` uses Gaussian entries only through the operator norm bound; sub-Gaussian
  entries would work with `measureReal_opNorm_gt_le_of_hasSubgaussianMGF`.
* `RandomPopulation` is stated for a real negative spectral argument and `c > 0`.
* Done: `gaussianReal_scaling` (`DeepLinear/GaussianLayer`), a copy of
  `gaussianReal_zero_eq_map_sqrt_mul`, is deleted.

Found with LeanExplore, statements checked in Tau Ceti `ab545a05` (the pin after the merge):

* `TauCeti.Probability.gaussianReal_zero_one_map_const_mul` covers the two lemmas above.
* `TauCeti.Probability.pi_gaussianReal_zero_eq_map_smul` is the product form; compare
  `map_toLp_pi_gaussianReal` (`ForMathlib/.../Gaussian/PiStdGaussian`), which is its `toLp` version
  and should be derived from it or replaced.
* `TauCeti.Probability.hasLaw_mulVec_pi_gaussianReal` (Gaussian matrix applied to a vector): check
  `map_toLp_dotProduct_pi_pi_gaussianReal` and `oneLayerOutputLaw_eq_pi_gaussianReal` against it.
* `TauCeti.Probability.stdGaussian_map_norm_sq` (`‖g‖²` is chi-squared), with
  `mgf_chiSquaredMeasure`: use for the Laplace transform and moments in P1; check the two
  `integral_sumSq_pow_*` variants (`DeepLinear/GaussianLayer`, `ForMathlib/Probability/StdGaussianRadial`)
  against the chi-squared moments.
* For later packages: `hasSum_gaussianHermite_expansion` (P6), `det_mul_transpose_eq_sum_plucker_mul`
  and `Matrix.det_mul_eq_sum_prod_mul_det_submatrix` (P2), `invariant_ouKernel` and
  `isReversible_ouKernel` (P4).

Other:

* Done: a private copy of `pi_gaussianReal_eq_withDensity_prod_gaussianPDF` in
  `Gaussian/Channel/Posteriors` now uses Tau Ceti's theorem.
* Done: `NTK.variance_average_pi` had no callers and is a case of `TauCeti.variance_finiteMean_pi`;
  deleted.
* Done: `NTK.chebyshev_average_pi` is no longer in the library.
* `iidGaussianProbabilityMeasure` (`DeepLinear/Limits`) against `Measure.pi` of `gaussianReal`.

## Gaussian KL divergence (H.99), (H.101), (H.114)

Done: `ForMathlib/Probability/Distributions/Gaussian/KLDivCovariance.lean` proves the general
formula with two means and two positive definite covariances (Tau Ceti had only the isotropic
case), and the form `-(tr E + log det (1 - E)) / 2` for covariances `(1 - E) S` and `S`.
Positive definiteness of `(1 - E) S` is a hypothesis. The 2-Wasserstein formulas (H.100),
(H.102), (H.115) follow from `Gaussian/WassersteinCommute` (same displays as (14.14), (14.15)).

## Duplicate and reuse pass with the remote deep linear library (to do)

From Octo, LeanExplore and grep after merging `origin/main`:
* `NeuralNetwork.integral_normalizedGram_preactivation` (remote `DeepLinear/BatchCovariance`, with
  biases) is the mean part of `integral_normalizedGram_layer`: derive ours from it or drop it.
* The remote `DeepLinear/ScaleMixture` (biases, general widths) supersedes the linear case of our
  scale mixture; keep only the positively homogeneous activations and port them onto it.
* The kernel of one layer is a Wishart matrix over the width: Tau Ceti's
  `memLp_coe_apply_wishartGramMeasure` can replace `memLp_eval_layer`, and
  `integrable_prod_pow_sub_multivariateGaussian` the integrability half of
  `integral_pow_eight_eval`.
* `sum_mul_pow_four_le` is a power mean inequality (`TauCeti.powerMean_le_powerMean`, unnormalized
  weights); replace it if the normalization is not longer than the proof.
* Split `integral_succ_sub_pow_four_le` (76 lines).
* Generalize `exists_integral_sub_pow_four_mixedLinearLaw_le` to moments of order `2k`
  (Marcinkiewicz-Zygmund is already stated for every `k`) and to layers with biases.
* Tau Ceti's delta method is in distribution; `tendsto_mul_reweighted_mean_sub` is about means and
  is not covered by it. Its scalar `F` could be Hilbert valued.

## Port to the remote deep linear library (merge with origin, 2026-12-24)

The remote removed the batch and output law definitions, `hyperparams` and `normalizedEnergy`.
Theorems are now stated over the parameter measure; `normalizedEnergy` is Mathlib's `𝔼 i, x i ^ 2`
(with `Finset.measurable_expect` in ForMathlib). The earlier entries above that name
`deepLinearOutputLaw` or `..._deepLinearBatchLaw` refer to these replacements:
`map_eval_linear_gaussianInit` (remote) for the linear scale mixture and
`integral_normalizedGram_(mul_normalizedGram_)eval_linear` for the kernel moments. The linear
specializations of the Gaussian limit and of the characteristic function were dropped.

Reuse and generalization to-dos from the port:
- `Finset.measurable_expect` (ForMathlib): add the `AEMeasurable` and `StronglyMeasurable` forms
  when a caller needs them. Tau Ceti has `measurable_blockAverage` and `measurable_prefixAverage`,
  which are cases of it.
- `integral_normalizedGram_mul_normalizedGram_eval_linear` assumes one weight variance and no
  biases; allow layer-dependent variances (only a product of them changes), then biases.
- The mean part of `integral_normalizedGram_layer` repeats `integral_normalizedGram_preactivation`;
  derive it from that lemma and state the second moments over the parameter measure only.
- Older entries of the deep linear files still write `.1`/`.2` and long `rw` chains; apply the
  conventions of the portkey prompt when a declaration is next touched.

## (D.176) at every depth (done, `DeepLinear/MixedCovariance.lean`)

`tendsto_mul_covariance_mixedLinearLaw` (limit of `r Cov(K_ab, K_cd)` by the layer recursion, any
mixing, any filter) and `tendsto_mul_reweighted_kernel_sub_mixedLinearLaw` (first order posterior
mean kernel for any reweighting bounded on PSD matrices and `C²` at the mean kernel). New helpers:
`Pi.norm_pow_le_sum_norm_pow` (ForMathlib), `measurable_normalizedGram_apply` moved to
`DeepLinear/Basic.lean` (it was private in one file and re-proved inline in another).
Kept: finite batch in the posterior theorem (sup norm on `A → A → ℝ`), widths bounded below at all
layers (the concentration constant is stated that way), Gaussian weights with no biases (inherited
from `mixedLinearLaw`).

## Predictor corrections (D.7.1): general observable (done)

`tendsto_mul_integral_comp_sub` and `tendsto_mul_reweighted_mean_comp_sub` (second order delta
method, `ForMathlib/.../ReweightedMean.lean`, Taylor remainder from Tau Ceti, quadratic growth via
`ContDiffAt.exists_norm_sub_sub_fderiv_le_mul_sq_of_growth`) and
`tendsto_mul_reweighted_observable_sub_mixedLinearLaw` (any `C²` kernel observable, any depth).
The matrix formulas and their low temperature limits are done, below.
Checked (reuse): the growth version `exists_norm_sub_sub_fderiv_le_mul_sq_of_growth` already calls
the bounded one, so nothing is duplicated. To do: `tendsto_mul_reweighted_mean_sub` and the delta
method share the denominator limit; check whether the former is a corollary.

### (D.236)-(D.239): done, at every depth

`tendsto_mul_reweighted_predictor_sub` and `tendsto_mul_reweighted_predictor_covariance`
(`DeepLinear/PredictorCorrection.lean`). Both thesis formulas are correct.

Refactor made on the way: writing the conditional mean with `t(e₂, e₁)` makes every derivative a
sandwich `P u Z`, so one private expansion and `ForMathlib/LinearAlgebra/Matrix/
WishartContraction.lean` replace the separate contraction lemmas of the first version, and the
covariance of two observables is a general theorem in `MixedCovariance.lean`.

Searched (Octo on LML and Mathlib, LeanExplore on Tau Ceti): matrix curve product rule, inverse and
determinant derivatives, second order product rule (Tau Ceti has all four; reused), Gaussian
process regression derivatives and Wishart contractions (not found).

Kept concrete, and why: real scalars and finite `B` (the kernel is a point of `B → B → ℝ`); one
channel without mixing in the two predictor theorems (the two kernel-observable theorems hold with
mixing, but `W` then has no rank one form to contract).

Duplicates removed afterwards: two private copies of the coordinate inclusion identity (Tau Ceti
`submatrix_mul_mul_submatrix`), seven re-proofs of the symmetry of a positive semidefinite kernel
(Mathlib `IsHermitian.isSymm`), the continuity of `t ↦ t(e₁, e₁) + c`.

To do / kept:
- `tendsto_mul_reweighted_covariance_mixedLinearLaw` is really a property of any concentrating
  family (`ForMathlib/.../ReweightedMean.lean`). Kept at network level: derived from the mean
  theorem it would need the individual limits of `E D²g` and `E Dg Dw` as hypotheses, and there is
  no second caller. A general version should prove it by its own Taylor estimate without them;
- the four derivative proofs in `GaussianProcessRegression.lean` repeat the rewritings
  `u(e_i, e_j) = E_iᵀ u E_j`; a `have` for general `i j` in each would shorten them.

### (D.241)-(D.244): done

`tendsto_predictor_mean_zero_ridge`, `tendsto_predictor_covariance_zero_ridge`. Invertibility of
the train block is needed here (and only here). (D.245)-(D.247) are traces of these and are stated
in the blueprint without separate declarations. (D.249)-(D.253) were already formalized.

## Reuse and generalization notes for the third cumulants

* The induction step is stated for one Gaussian layer with random inputs over any probability
  space; the bounds on moments of mixtures and shifts are in `ForMathlib/Probability/Moments/ThirdMoment.lean`.
* Kept: the third moment is written directly and not through `ProbabilityTheory.jointCumulant`
  (only third order is needed, where the two agree for centred variables).
* To do: `integral_normalizedGram_layer_third` and the second moment formula are the orders three
  and two of one statement about `n` independent output units; a general order would give the
  cumulants of order five and higher.

## Reuse and generalization notes for the skip connections

* To do: `skipLinearLaw` with `v t l = δ_tl` is the fully connected network, so the covariance
  limit and posterior theorem of `MixedCovariance.lean` with trivial `τ` are special cases; with
  mixing `τ` and skips together the two laws have a common generalization (input of layer `t + 1`
  indexed by `(l, c)`), whose covariance is a general four index recursion.
* Done: the expansions of linear maps on `A → A → ℝ` in the entries are
  `LinearMap.apply_eq_sum_sum_single`.
* Kept: `A` is finite in the posterior theorem (the reweighting is a `C²` function of the kernel).
* Checked: `SpikeAndSlab.lean` uses the one sided `max (|u| - t) 0` (a nonnegative slab), not the
  signed `TauCeti.softThreshold`; no duplicate.
* Hypotheses of the skip connection theorems that are needed, with counterexamples: `0 ≤ v t l`
  (for `v 0 0 = -1` the weight `√` is zero, so the kernel is `0`, not `-G`); positive widths (a
  layer of width `0` has kernel `0 ≠ k t • G`); `w` nonzero at the limit (for `w = 0` the
  reweighted mean is `0`, and `r i • (0 - k ℓ • G)` diverges).
* Hypotheses kept without a counterexample: `w` bounded on positive semidefinite kernels (growth
  conditions would need moments of the kernel of all orders), one Gram matrix `G` for all `i` (no
  caller with a converging one), widths comparable to `r` (used by the fourth moment bound).

## Generalization pass after H.80-H.81, F.6 and G.5

* Done: the large load limits take a spectrum `ξ ≥ 0` on any measure space (they had a finite
  measure on `ℝ`), and reuse `integral_div_add_pos_iff` and `Integrable.div_add_const`; the
  Weierstrass product inequality is Tau Ceti's `Finset.one_sub_sum_le_prod`.
* Kept: `add_integral_exp_smul_eq_add_integral` has a constant generator over `ℝ` (the time
  dependent version would use `TauCeti.propagator`; no caller). `langevin_eq_sub_integral` has
  `z 0 = 0`, as (H.81). `Matrix.piCLMAlgHom` is for square matrices (an algebra map is needed to
  commute with `exp`). The NN comparisons of F.6 are for two layers, as in the thesis.
* To do (no caller yet): the large load limits for `effectiveRegularization` as the sample number
  tends to `0`; a remainder rate under a finite third moment.

## Duplicate pass after Lemma 12.2.1, (14.13), Chapter 15 and `sign` (done, with to-dos)

* Removed: a critical-point lemma for concave functions (Tau Ceti's variational inequality gives
  it); a hand proof of the correlated Gaussian pair (`hasGaussianLaw_prodMk_mul_add_sqrt_mul`).
* Kept: `concaveOn_sum_mul_log_affineMap_add` (Tau Ceti's `LogConcave` is closed under products
  only; no weighted powers), the composed `Measurable.matrix_*` forms (upstream has the pair map).
* Declined: deriving the mean of `integral_normalizedGram_layer` from
  `integral_normalizedGram_preactivation` (two lines from the Wishart moments already used);
  `TauCeti.powerMean_le_powerMean` for `sum_mul_pow_four_le` (needs normalized weights). The split
  of `integral_succ_sub_pow_four_le` is done.
* To do (no caller): `hasLaw_langevin` for a general initial law and as a Markov kernel, which would
  contain Tau Ceti's `invariant_ouKernel`; `map_randomFeatureRidgeError_eq` for rotation invariant
  (not only Gaussian) layers.

## Duplicate and generalization pass after the circuit, (9.8), (9.9) (to do)

* Done: `norm_likelihood_le` uses `Matrix.pow_card_le_det_add_smul_one` (now public);
  `measurable_likelihood` uses `Matrix.measurable_nonsing_inv`. To do (no caller): one public
  measurability lemma shared with `SampleMeanWeight`.
* To do (no caller): the two forms of the likelihood (`det ^ (-n/2) exp (-tr (Yᵀ Γ⁻¹ Y) / 2σ²)`
  in `GaussianProcessRegression`, `exp (n/2 (-log det - tr (Γ⁻¹ Q)))` in
  `GaussianLikelihoodTaylor`) agree for `Q = Y Yᵀ / (n σ²)`; one definition-free bridge lemma
  would let the Taylor bound serve both.
* To do (no caller): `norm_dimensionality_le` is `⟪1, K⟫² / ‖K‖² ≤ ‖1‖²` for the Frobenius inner
  product (`ParticipationRatio`); it is proved directly because `A → A → ℝ` carries the sup norm.
* To do (no caller): the Hessian of `d` for a general reweighting with both kernel observables, and
  (9.8), (9.9) with several readout layers.
* Kept: `ForwardGFTrajectory.exists_tendsto_of_convex` is in proper spaces; in Hilbert spaces the
  convergence is only weak (compare `TauCeti.tendsto_toWeakSpace_gradientDescent_of_convex`).

## Duplicate and generalization pass after (2.14) and (3.5) (to do)

From Octo, LeanExplore and grep:
* Done: a private complex power of a product duplicated `TauCeti.ofReal_prod_cpow`; the eigenvalue
  theorem no longer takes the Hermitian proof as a hypothesis.
* To do: `resolventCM_mul_mem_closure` and the density of the resolvents in `C([0, 1])` are private;
  make the density public if a second caller appears (Stieltjes inversion on the half line).
* Done: (3.10) at complex `z` on the slit plane (`productEquation_of_mem_slitPlane`), by the
  identity theorem (`AnalyticOnNhd.eqOn_slitPlane_of_ofReal_pos_eq`, Tau Ceti; a private copy was
  written first and removed); holomorphy from `TauCeti.hasDerivAt_integral_inv_add`.
* Kept: `MeasureTheory.differentiableOn_integral_inv_add_slitPlane` is stated on `ℝ` with support in
  `[0, ∞)`; Tau Ceti states the derivative for measures on `ℝ≥0`.
* To do (no caller): `exists_measure_tendsto_eigenvalues_gaussianProduct` asks `0 < n k 0` for
  every `k`; eventual positivity suffices (compare the `comap` argument in `SpectralConvergence`).
* To do (no caller): Marchenko-Pastur and ridge limits at negative arguments could use the half line
  theorem in place of the upper half plane one.
* Kept: the continuity theorem is for `[0, ∞)`; a half line `[a, ∞)` is a translation.
* Kept: `scaleMixtureRadialDensity_eq_mellinInv` is for scalar variance; a matrix variance has no
  Mellin form.


Unification after (2.13): the Gamma--Laplace identity `E Y^{-s} Γ(s) = M[E e^{-tY}](s)` is stated once
at a complex exponent (`mellin_integral_exp_neg_mul_eq_Gamma_mul`, `Moments/NegativeMoment`). The real
form (Talagrand, Exercise 7.4.10) and the variance form used by (2.13) are derived from it; the real
form now needs only an s-finite measure. Kept: the `ℝ≥0∞` form, which needs no integrability.

## Duplicate and generalization pass after the deep kernel concentration (to do)

* Done: three derivative lemmas for `y ↦ φ(y_p) φ(y_q)` written first duplicated
  `abs_integral_comp_mul_comp_sub_le` (`Interpolation/Covariance`) and were removed.
* To do: `abs_integral_dotProduct_sub_le` (LML) and `abs_integral_sub_integral_multivariateGaussian_le`
  (Tau Ceti, `Gaussian/Interpolation`) are the same interpolation bound in two coordinates; derive
  the LML one from Tau Ceti's if it keeps its callers' constants.
* To do: `DeepLinear.mixedLinearLaw` with one feature map is `featureLaw` with the identity activation
  (not covered by the rate, which needs `φ` bounded). A common law over an activation would serve both.
* Done: (8.5) for a deep prior with a rate (`Renormalization/DeepReadoutPosterior`).
* Done: unbounded `φ` (Lipschitz), from moment bounds on the kernel diagonals.

## Duplicate and generalization pass after the deep readout, third order and Section 8.4

* Done: two duplicates removed. The moment inequality `E|A| E A² ≤ E|A|³` is
  `integral_mul_integral_le_integral_mul` (Chebyshev), and the Frobenius bound on the operator norm
  is `Matrix.l2_opNorm_sq_le_sum_sum_norm_sq` (Tau Ceti).
* Searched, no duplicate: the square root perturbation bound (Tau Ceti and Mathlib have the scalar
  Lipschitz bound, norms of square roots, and smooth families only).
* To do (no caller): the third order expansion with integrability of `|A|³` and a one sided bound on
  `A` instead of `|A| ≤ a`; its general order in terms of cumulants.
* To do (no caller): `norm_pow_four_le_card_mul_sum` for rectangular matrices and any even power.
* To do (no caller): `posSemidef_infiniteKernel` for any square integrable feature map of a Gaussian,
  not only a Lipschitz activation applied coordinatewise.
* Kept: the deep readout theorem is stated for `featureLaw`; its proof uses only the fourth moment
  bound, and the general prior version already exists
  (`abs_posteriorMean_sub_sub_covariance_le`).

## Duplicate and generalization pass after (J.174) at zero target, (G.179) and the Riemann tensor

Octo, LeanExplore and grep.
* Done: the private Cauchy-Schwarz lemma for rare events duplicated
  `integral_mul_le_mul_integral_add_sqrt_sqrt_mul`; removed. The squared Gaussian small ball bound
  moved to `Distributions/Gaussian/SquareSmallBall.lean`.
* To do: `lintegral_ofReal_comp_mean_pi_le` uses only that the laws of subfamilies are equal, so it
  holds for exchangeable families (Tau Ceti `ExchangeableFamily.isRelativeCondExp_sampleMean` and
  conditional Jensen would give it); no caller.
* To do: the expansion at zero target takes a real observable; a Hilbert space valued one should
  work with the same proof.
* Done: `measureReal_pi_gaussianReal_sum_sq_le_le_prod` (exponent `d / 2`, over the general box bound
  `measureReal_pi_setOf_sum_le_le_prod`). Kept: product coordinates; no caller for a general covariance.
* Resolved: `NTK.gaussianReal_Icc_bound` is no longer in the merged tree.
* Done: `scalarCurvatureOfJet_sum_vecMulVec` is the contraction of `riemannOfJet_sum_vecMulVec`,
  and now holds for every symmetric metric (the weights `a` are gone).

## Chapter 15: global existence of the preconditioned circuit (done)

`PoissonSensing.exists_gradientFlow_tendsto_isMinOn` removes both assumptions on the trajectory of
`exists_tendsto_gradientFlow` (positive baselines, nonnegative sensing matrix, shapes `> 1`, any
`Γ`). General tools: `ConvexOpt.exists_forwardGFTrajectory_of_isCompact` (open domain, closed
subspace of gradients; over Tau Ceti `odeMaximalSolution`), the `OrthogonalKer` lemmas and
`Real.mul_log_sub_mul_le`.

Duplicate check (Octo, grep): `exists_forward_flow` (ForMathlib `ForwardFlow`) is for fields defined
and Lipschitz on balls of the whole space, not for an open domain; Tau Ceti's `GlobalSolution` needs
a globally Lipschitz field. Kept: real scalar field `f` (gradient flow); shapes `> 1` (at `1` there is
no barrier; only the conditional theorem applies). Done next:
the existence lemma for a general locally Lipschitz field on an open domain of a Banach space,
`exists_forall_nonneg_hasDerivAt_of_isCompact`; the gradient version is derived from it.

## Duplicate and generalization pass after the circuit stability theorem

Searches: Octo (barrier bounds, relative entropy Lyapunov function, integrable derivative), LeanExplore
and grep. Done: the two copies of the box bound from `a log c - b c` are now
`Real.mem_Icc_of_le_mul_log_sub_mul`; the integrable dissipation lemma is public in
`Calculus/Barbalat`. Tau Ceti `isGloballyAsymptoticallyStable_of_lyapunov` (Barbashin-Krasovskii)
needs a globally `C¹` field and an isolated equilibrium, so it does not apply here.

To do:
* In the variables `u = exp y` the circuit field is globally `C¹`; when the `a i` span `E`, Tau
  Ceti's theorem would then give Lyapunov stability of the equilibrium as well as attractivity.
* The primal part could be any convex gradient field in place of `-b`
  (`τ₀ g' = -∇φ g + ∑ u i • a i`), with the same Lyapunov function; no caller.

## Invariance of the samplers (Chapter 15, I.3, I.5)

Done: the Poisson and spike and slab samplers, as instances of the complete recipe with constant
matrices (`MeasureTheory.integral_completeRecipe_generator_mul_exp_eq_zero`). Not done: existence of
the diffusion on the positive domain, uniqueness and convergence; the circuit with positive `τ_p`,
`τ_z`.

A separate file for constant matrices was written first and removed as a duplicate of
`Integral/CompleteRecipe`; its Lipschitz argument now generalizes that theorem. The Octo query for it
did not return the existing theorem: grep for the source authors as well.

To do (no caller): `D`, `S` only locally Lipschitz; with `f` quadratic this gives another proof of
the invariance part of `hasLaw_langevin`.

## Convergence of the linear samplers (H.3.3, H.4)

Done: `Matrix.tendsto_exp_smul_neg_of_isObservable`, `…_completeRecipe` (over Tau Ceti's Lyapunov
criteria), which supply the hypothesis `e^(-tA) → 0` of `tendsto_covariance_langevin`. H.3.3 claims
convergence for every positive semidefinite `D`, which is false (blueprint
`rem:zv:errorSemidefiniteD`). To do (no caller): the converse (stability forces observability).


## Duplicate and generalization pass after the samplers and circuit (to do)

Octo and grep found no duplicate of `integral_exp_mul_fderiv_add_eq_zero` (the integration by parts
results in `Gaussian/IntegrationByParts` and `Gibbs/` are for specific densities).

* To do: a `LocallyLipschitzOn.prodMk` lemma would shorten the composition arguments in
  `CompleteRecipe` and `PoissonCompressedSensing` (Mathlib `LocallyLipschitzOn.mul` is for normed
  groups, Tau Ceti `LocallyLipschitzOn.comp` alone is not enough).
* To do (no second caller): the term bound `0 ≤ u - a - a log (u / a)`, strict for `u ≠ a`, in
  `PrimalDualCircuit.lyapunov_pos_of_ne` is `a * klFun (u / a)`; state it next to
  `Real.mul_log_sub_mul_le` if reused.
* To do (no caller): the circuit with any convex gradient field in place of `-b`; the sampler results
  with state dependent `D`, `S` (already allowed by the recipe theorem).
* To do (no caller): the converse of `Matrix.tendsto_exp_smul_neg_of_isObservable`.

## Section 7.3: joint limits (done)

`Optimization/StorageCapacity/HebbianCommitteeJointLimit.lean` disproves "all limits with `K = O(N)`
coincide" (blueprint rem:zv:errorJointLimits). The central binomial asymptotic comes from Tau Ceti's
de Moivre–Laplace theorem. Kept concrete: `K = N = P`, Heaviside `g`, label `1` (a counterexample).
The positive joint limit of the mean for `g ∈ C⁴` and every `r ≥ 1` is done
(`ForMathlib/.../RademacherSmoothShift.lean`, on Tau Ceti's `abs_integral_pi_sub_integral_pi_le`).
The joint law of the internal field is done for bounded derivatives up to order four
(`tendstoInDistribution_hebbianCommittee_joint`, via Tau Ceti's CLT for bounded summands).
Open: less smooth or unbounded `g`; the margin probability as a corollary (Portmanteau). Kept: `C⁴` (the rate `1 / n`
needs the fourth-order remainder), real-valued `g`, Rademacher inputs (the thesis' model). To do:
`LindebergReplacement.lean` (normed spaces, order 2) and Tau Ceti (real line, any order) overlap;
a normed-space version of any order would subsume both.

## Duplicate pass after the joint limit (done)

Octo, LeanExplore and grep found that four new lemmas existed already; all were deleted:
`map_sum_div_sqrt_pi_gaussianReal` (Tau Ceti `map_sum_mul_pi_gaussianReal`), an integrability
helper (`MeasureTheory.integrable_of_norm_le_one_add_norm_pow`), a growth helper
(`ProbabilityTheory.norm_le_mul_one_add_abs_pow_of_hasDerivAt`), `tendsto_mul_comp_add_sub`
(Mathlib `HasFDerivWithinAt.lim`); the Slutsky lemma is now Tau Ceti
`TendstoInDistribution.prodMk_of_tendstoInProbability`, which also gives `add_tendsto_const` on any
filter. To do: `tendstoInDistribution_sum_comp_eval_div_sqrt` (private) is a reusable CLT for
independent bounded functions on a product space; make it public if a second caller appears.
`LindebergReplacement.lean` (order 2, normed spaces) and Tau Ceti `Moments/Lindeberg` (any order,
real line) overlap.

## Margin probability in the joint limit (done)

`tendsto_measureReal_hebbianCommittee_margin_joint` (thesis (7.9) with `K ≤ N`). The Portmanteau step shared with
the fixed-load margin theorem is now `TendstoInDistribution.tendsto_measureReal_preimage_of_hasLaw` (any space with
outer approximation of closed sets, any limit law).

## Duplicate pass after the Sobolev criterion (done)

Reused Tau Ceti's `integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul` (rebuilt three times by hand).
Stein's identity for primitives and the `L²` bound for primitives are now vector-valued. Not duplicates: the
Stein identities of Tau Ceti and `GaussianStein` require differentiability everywhere. To do:
`integral_id_smul_comp_affine_gaussianReal` (`GaussianStein`) is a special case of the primitive version up to
its weaker integrability hypotheses; deriving it needs `Primitive` to stop importing `GaussianStein` (only for
`hasDerivAt_gaussianPDFReal_zero`).

Generalised with the Sobolev tools: the correlation Lipschitz bound now holds for all of `H¹(γ)`
(`abs_integral_mul_gaussianReal_correlated_sub_le_of_primitive`). To do: the Lipschitz activation hypotheses of
`exists_abs_integral_comp_mul_comp_multivariateGaussian_sub_le` also control the variance dependence, so they
are kept.

## Duplicate pass for the depth-`L` learning curves (done)

Searched Octo (4 queries). Reused `exists_orthonormal_factor`, the Gaussian rotation-invariance and full-rank
lemmas, `eq_leftInverse_of_norm_residual_le`, and made `continuous_matrixProduct` and
`measurePreserving_split_last` (`GaussianProduct`) public instead of rewriting them. No existing lemma on the
law of the column space of a product of Gaussian matrices was found.

Generalisations kept for later (no caller): `lintegral_transpose_matrixProduct` and the two full-rank lemmas
are statements on random matrices and could move to `ForMathlib` together with the rotation-invariance
lemmas they use (which still live under `LinearRegression`); `mulVec_eq_of_isMinOn_leastSquaresLoss_mul`
could be stated for any loss depending on the parameter through `B β`. The narrowest-layer split is stated
with two independent chains of layers, which is the law of one network but not proved as a single product
measure. (Done, 2027-01-01: `exists_measurePreserving_join_matrixProduct` is now one measurable
equivalence, with the deterministic identity `matrixProduct_add`, and
`ae_mulVec_eq_of_isMinOn_network` states the predictor for one network. `measurePreserving_pi_sum_split`
was generalized to coordinates with different spaces and laws.)

To do from that pass:
* The entry law in the join is Gaussian only because `Γ[n, L]` is; the split holds for any σ-finite
  laws per layer. Kept: every caller is Gaussian.
* `measurePreserving_split_last` and `measurePreserving_snoc_layer` are two directions of one
  equivalence and could be derived from `measurePreserving_pi_sum_split` with `finSumFinEquiv`.
* `measurePreserving_finSuccProd` (`PiSnoc.lean`) is another special case of the same split.
* Done: `measurePreserving_pi_sum_split_prod`, `_prodAssoc`, `_inl`, `_inr` take families of laws.

## Generalisation pass for structured layers (done)

The layer peeling step is now one lemma for `B W C M` with `M` any independent random matrix
(`lintegral_gaussianLayer_transpose_mul`); the isotropic and structured column space theorems both use it.
Kept: `B`, `C`, `R` invertible (the thesis takes positive definite covariances); the isotropic theorem is not
derived from the structured one because it also covers zero layers.

## Generalisation pass for feature distributions (done)

`FeatureResidual.lean` states the feature regime limit for any law of the feature matrix. To do:
`tendsto_measure_featureBias_deviation` and `tendsto_measure_featureVariance_deviation`
(`FeatureBottleneckLimits`) are its Gaussian case and could be derived from it
(with `tendsto_measure_resid_deviation`); not done since they are upstream files with callers.

## Duplicate and generalisation pass for the (12.23) files (done, with to-dos)

Searched Octo (8 queries). Replaced a hand-built injectivity argument by `isUnit_det_gram_iff_injective`.
No existing lemma for: the column space law of a product of Gaussian matrices, least squares under a
surjective reparametrisation, the ridge-to-projector limit. To do:
* Move to `ForMathlib` the statements that are not about regression: `map_gaussianMatrix_*`,
  `ae_isUnit_det_gram_gaussianMatrix`, `isUnit_det_gram_iff_injective`, `exists_orthonormal_factor`
  (`LinearRegression.DoubleDescent`), then `lintegral_gaussianLayer_transpose_mul` and the column space
  theorems. Not done: many callers, shared with the other session.
* (Done: `tendsto_measure_featureBias_deviation` is now derived from the general
  `tendsto_measure_bias_deviation_of_residual`, moved to `FeatureBottleneckLimits`.)
* `measure_featureBias_joint_le` is the case `a` fixed of the private `measure_bias_sandwich_le`
  up to two tolerances; kept, as it is public and cited by the blueprint.
* (Done: the variance bound for any feature law is `measure_variance_trace_le`, and
  `measure_featureVariance_joint_le` is now its Gaussian case.)
* The `local notation` for Gaussian matrix laws `γ[a, b]`, `Γ[n, L]` is repeated in four files; a shared
  scoped notation would be a thin wrapper, so it is kept local.

## Anisotropic features (done, with to-dos)

`AnisotropicResidual.lean` proves the limit of the distance to the span of `diag(sqrt s) G` and of the
ridgeless risk on these features with a Gaussian random target. New general lemmas in `ForMathlib`:
inverse antitonicity, the push-through identity, ridge against least squares residual, Chebyshev for
quadratic forms, `||C||_F^2 <= d ||C||^2`, `||C|| <= c` gives `C <= c`. Kept and why:
* Gaussian `G`: the rank statement and `tr (G^T G)^{-1}` use Gaussianity; the deterministic
  equivalent itself holds for any independent entries with a bounded fourth moment.
* Random target: a fixed target needs the rotation invariance of the law in an isotropic setting.
Done after this: any invertible feature covariance, by the spectral theorem and rotation invariance.
The diagonal risk theorem was replaced by the general one.
To do:
* (Done: `StructuredAnisotropic.lean` composes with the column space law of the deep model, giving
  the second case of (12.23) at any depth with any covariances, for a Gaussian random target.)
* (Done: a fixed target in the second case of (12.23) with a general spectrum, at any depth,
  `DoubleDescent/AnisotropicFixedTarget.lean`. No general-position hypothesis is needed, contrary to
  the earlier note here.)
* (Done: `exists_spectral_factor` now uses Tau Ceti's
  `Matrix.exists_unitary_mul_diagonal_mul_unitary` instead of rebuilding it.)
* (Done: `NTK.gaussianInit_traceForm_chebyshev` is now the Gaussian case, weight `B ⊗ₖ A`, of
  `measure_abs_quadForm_sub_trace_ge_le_pi`; no separate matrix version was needed. Kept:
  `integral_traceForm_sq_gaussianInit`, an exact second moment that the bound does not give.)

## Corollary 12.3.5 (large width)

Done: `tendsto_mul_one_sub_div_of_ridgeless_selfConsistent`, the coefficient of `1/α_ℓ` in (12.28)
(blueprint `thm:zv:widthCoefficient`). Kept: the remainder is `o(1/α)`; the thesis's `O(α⁻²)` needs a
third moment and no statement uses it.

## Fixed target on anisotropic features (done, with to-dos)

`GramProjectorRow.lean`, `ProdSection.lean`, `AnisotropicProjector{,Limit}.lean`,
`AnisotropicFixedTarget.lean`, and a lower bound on the least singular value in `GordonEscape.lean`.
Reused after searching Octo, Tau Ceti (LeanExplore) and the tree: `Matrix.inv_add_vecMulVec`,
`map_gaussianMatrix_orthogonal_mul` (the row sign flips), the first two moments of a Gaussian linear
form. Kept and why:
* Gaussian `G`: the least singular value bound (Gordon), the sign symmetry and the rotation from
  diagonal to general covariance; the first two hold more widely (symmetric entries, bounded
  eighth moment), with no caller.
* `s_i` in `[s0, s1]`: the constants `(s1/s0)^3` and `s1/c` depend on both ends.
To do:
* (Done: the new bound replaced the ridge and deterministic equivalent proof of
  `tendsto_measure_trace_residual_deviation`, applied column by column. `0 < rho` and
  `r -> infinity` are gone, `H` may be rectangular, and only its columns need bounded norm, which
  is weaker than `||H H^T|| <= h`. Chebyshev for varying spaces is now
  `MeasureTheory.tendsto_measure_le_abs_sub_of_tendsto_integral_sq`.)
  Kept: a uniform column bound; an average bound `tr (H H^T) / m <= h` would need uniform
  integrability, with no caller.
* (Done: `Matrix.inv_add_vecMulVec_mulVec` is now stated for any invertible matrix over a
  commutative ring (`ShermanMorrison.lean`), and `PosSemidef.inv_add_smul_vecMulVec_mulVec` is
  derived from it.)
* The matched-teacher corollary for a fixed isotropic target.

## Bias and variance of anisotropic minimum norm interpolation (done, with to-dos)

`DoubleDescent/AnisotropicRidgeless.lean`: Hastie et al., Theorem 2 (bias and variance), from the
projector bound by concavity in a perturbation of the variances. No limit of the spectrum, no
differentiability and no existence of the effective regularisation is assumed: the formulas are
finite-size ones, the perturbed equation is solved (`existsUnique_sum_div_add_eq`), and the
difference quotients are controlled by an exact identity, uniformly in the size. Searched: Octo and
LeanExplore found no such theorem. Kept and why:
* diagonal covariance: a general one follows by rotation as in `AnisotropicFixedTarget`, no caller.
* Gaussian covariates: the projector bound uses Gordon's inequality and Gaussian independence.
* variances in `[s0, s1]` with `s0 > 0`: the constants of the projector bound depend on both.
To do:
* With the variance and the component of the target outside the column space of the layers, the
  first case of (12.23) at depth `L >= 2` (`n_0, n_min > p`) reduces to the spectrum of the product
  of the layers.
* Derive `dotProduct_one_sub_gramProjector_mulVec_le` from `Submodule.starProjection_minimal` if
  the bridge is short.
* Matched-teacher corollary for a fixed isotropic target.
* The isotropic `tendsto_measure_trace_inv_gram_deviation` (`InverseGramTrace`, with `p := d`,
  `m := r`) is the case `s = 1` of `tendsto_measure_trace_inv_anisotropicGram_deviation`, where
  `kappa = d / r - 1`. Kept: it allows `m = p` and sits below the anisotropic files in the import
  order; deriving it would need those files moved down.
* Done: finite-size forms of the earlier anisotropic risk theorems (`AnisotropicEquivalent`), by a
  subsequence argument. Kept: the ratios `r / mm -> delta` and `r / d -> rho` still converge (they
  define the regime). Audited by search over the double descent, renormalization
  and committee machine files: the other limit hypotheses define the regime (size ratios,
  `sum 1 / n_l -> r`, the empirical order parameters of the committee machines) or sit in transfer
  lemmas. Possible later: finite size forms of the depth limits and of `RidgeProportional`
  (spectral measure convergence; that file is shared with the other session).

**First case of (12.23) with random layers** (`DoubleDescent/LowRankRandomLayers.lean`, blueprint
`thm:zv:lowRankLayers`): proved up to the evaluation of the spectral quantities. Open:
* the limits of `κ`, `S/p` and `|κ (K + κ)⁻¹ θ|²` for Gaussian products (Chapter 3 results on
  products of Wishart matrices);
* the case of several asymptotically narrowest layers (`hmin` assumes one);
* the joint (annealed) statement needs a measurable choice of `κ`.

**Reuse and generalization pass after the random layer case:**
* A private operator norm bound duplicated Tau Ceti's `Matrix.mulVec_dotProduct_mulVec_self_le`;
  removed.
* (Done: `Matrix.transpose_mulVec_dotProduct_self_le` removed; its callers use Tau Ceti's
  `Matrix.forall_sum_norm_sq_mulVec_le_iff_conjTranspose`.)
* Kept: `Matrix.exists_frame_diagonal_of_le` (thin frame). Tau Ceti's
  `exists_unitary_conjTranspose_mul_eq_singularValueDiagonal` gives square unitaries with a
  rectangular diagonal, and extracting the thin frame is not shorter.
* To do: `exists_frame_diagonal_of_le` over `RCLike`; `exists_width_bounds` and the two ratio lemmas
  of `LowRankRandomLayers` under `ForMathlib` when a second caller appears.

## Proposition 12.6.1 (thermal variance of the Gibbs estimator)

Done: the exact posterior (`GaussianPosterior.lean`), the zero-temperature decomposition, the case
`rank K ≤ p`, the proportional limit `thermal / p = κ + o(1)` for deterministic `K` and for random
layers (`GibbsThermalVariance.lean`).

Open:
* (done) `lim κ` for unstructured Gaussian products (`GaussianProductRidge.lean`), giving
  `∏ (1 - 1/α_ℓ)`; structured weight covariances remain;
* (done) `S / p` and `|κ (K + κ)⁻¹ θ|²` for unstructured weights, hence (12.25) at every depth;
* `exists_ridgeParameter_layers` and the frame-to-sup transfer are used by two theorems here and one
  in `LowRankRandomLayers.lean`; unify when a fourth use appears;
* exchange of the limits `β → ∞` and `p → ∞`;
* (done) Lemma 12.6.1, as a statement about the formula (12.34);
* `ρ = 0` in `tendsto_measure_thermalVariance_sub`: kept `ρ > 0` because the distance-to-span
  theorem controls the trace only to precision `o(r)`, not `o(p)`;
* random layers in the case `rank < p`: needs almost sure full rank of `Uᵀ G` for the random `U`.

Reuse pass: `tilted_stdGaussian_sq_residual_eq_multivariateGaussian` is stated for any finite index
types. Kept: the standard prior (a covariance is absorbed into `M` and `A`) and real matrices (no
`RCLike` caller). `continuousAt_inv_smul_one_add` is private; move it to ForMathlib when a second
file needs it.

## Reuse pass after the Gibbs estimator results (Octo, LeanExplore, grep)

Done: the private push-through lemma of `GibbsThermalVariance.lean` now comes from
`Matrix.inv_mul_sub_smul_one_mul` (`CoResolvent.lean`).

To do:
* **Rotation invariance.** `BiasProjector.lean` (reflection `Matrix.exists_orthogonal_mulVec_eq`,
  then an independent Gaussian direction and Fubini) proves invariance for one function. State it
  once, for any conjugation-invariant random matrix and its quadratic form at a fixed vector, in
  ForMathlib; use it there and in the bias term of (12.23).
* `continuousAt_inv_smul_one_add` and `smul_inv_one_add_smul_mul_transpose` are model-independent:
  move to `ForMathlib/LinearAlgebra/Matrix` when a second file needs them.
* `tilted_stdGaussian_sq_residual_eq_multivariateGaussian`: LeanExplore lists
  `TauCeti.bayesPosterior_linearGaussian` (general prior covariance) in a Tau Ceti newer than both
  our pin and the pin of `origin/main`. Replace ours by it once the pin has it.
* `tendsto_measureReal_ridgeParameter_gaussianProduct`: kept standard Gaussian layers; the
  random-population theorem it rests on allows independent entries with bounded fourth moment, so
  generalize once `tendsto_integral_abs_trace_resolvent_sub_gaussianProduct` does.
* Structured weight covariances: the same trap argument applies to any limit equation with a
  strictly monotone solution; abstract it (`g_k → m`, `g_k` antitone) when a second model appears.


## Equation (12.25) at every depth: the second trace

Proved: `tr ((K (K + κ)⁻¹)²) / p → D / (1 + D)`, `D = ∑_{j ≤ L} 1 / (α_j - 1)`
(`tendsto_measureReal_secondTrace_gaussianProduct`). No derivative of the random trace is taken:
`PosSemidef.trace_sq_mul_inv_add_smul_one_mem` traps the second trace between difference quotients.

Next: join this with `exists_tendsto_measure_lowRankRisk_layers` for the first case of (12.25) with
unstructured weights. The bias `|κ (K + κ)⁻¹ θ|²` uses
`measure_le_abs_quadForm_div_sub_trace_of_orthogonalInvariant`, which needs the invariance of the law
of `K` under orthogonal conjugation.

Kept: the four-point bracket is stated for positive semidefinite matrices rather than for a general
measure of eigenvalues (no caller for the latter).

## Equation (12.25): the bias term, and reuse notes

Proved: `|κ (K + κ)⁻¹ θ|² = |θ|² (1 - (2 + D) / (α₀ (1 + D))) + o(1)`
(`tendsto_measureReal_ridgeBias_gaussianProduct`). Next: combine with
`exists_tendsto_measure_lowRankRisk_layers` for (12.25) itself.

Done for reuse: the shrinkage facts are matrix lemmas in `RidgeResolvent.lean`
(`smul_inv_add_smul_one_facts`, `norm_smul_inv_add_smul_one_sq_sub_le`);
`map_gaussianMatrix_mul_orthonormal` moved to `ForMathlib` (`PiMulVec.lean`).

To do (generalize):
* Done: conjugation invariance of the law of `f K`, for `f` commuting with the conjugation, is
  `map_conj_comp_gram_matrixProduct`; the shrinkage matrix is an instance.
* The bias concentration uses only the second trace of `f(K) = (λ (K + λ)⁻¹)²`; a second caller
  should take `f` as an argument.
* `BiasProjector.lean` and `map_frame_gaussianMatrix` (`LowRankRidgeless.lean`) argue rotation
  invariance separately; try to derive them from the two general lemmas.

## Equation (12.25) proved at every depth (unstructured weights)

`exists_tendsto_measure_lowRankRisk_sub_limit` (`LowRankRandomLayersLimit.lean`).
`exists_ridgeParameter_layers` moved there from `GibbsThermalVariance.lean`; the pull-back of a
vanishing event is now `MeasurePreserving.tendsto_measure_preimage_zero`.

Kept, and why:
* unique strictly narrowest width: the frame decomposition of `K` needs a gap between `r = n_l` and
  the other widths. The thesis only assumes `α_min > 1`; ties are open.
* isotropic layers and features: structured covariances are the next item.

To do: the second clause of `ResidualConcentration.tendsto_measure_preimage_of_le_lintegral_min_one`
looks related to the pull-back lemma; compare.

## Proposition 12.6.1 (unstructured) and Lemma 12.6.1

Done: `exists_tendsto_measure_gibbsRisk_sub_limit` and, in `RidgeSelfConsistent.lean`,
`tendsto_add_prod_ridgeless_div_prod_scale` with the homogeneity
`eq_const_mul_of_integral_div_add_map_eq`. The homogeneity is for the ridgeless equation; the
ridge equation with penalty scales as `(λ, ν, spectrum) ↦ (cλ, cν, c·spectrum)`: add it when a
caller appears.

Open for Lemma 12.6.1: (12.34) itself for structured weight covariances.

## Section 13.4: zero-temperature posterior of deep linear Bayesian networks (done)

`ForMathlib/Probability/Distributions/Gaussian/ScaleMixturePosterior.lean`: the evidence of a
Gaussian linear model, and the limits of the posterior mean and squared error under a Gaussian
scale mixture prior. Error found in (13.113): the factor `1 - 1/α₀` needs an isotropic effective
covariance (blueprint remark).

Kept, and why:
* `A Aᵀ` positive definite for `p < n₀`, and `Aᵀ A` positive definite for `p > n₀`
  (13.110)–(13.111), both done;
* `y ≠ 0`: at `y = 0` the weights are `s ^ (-p / 2)`, which need not be integrable;
* real matrices: the Gaussian API used is real.

To do (generalize):
* done: the end-to-end weight `U f` is this mixture (`map_prod_gaussianMatrix_mulVec` in
  `PiMulVec.lean`); layer normalizations and prior covariances enter by a linear change of
  variables of `A`, not stated;
* the thermodynamic limit in (13.113), i.e. concentration of `s̄`;
* done: the diagonal-form lemmas are public in `OrthogonalDiagonalization.lean`, reusing
  `inv_transpose_mul_mul_orthogonal`; Tau Ceti has `PosDef.exists_unitary_mul_diagonal_mul_conjTranspose`
  only in a later version than the pin.

## Duplicate pass after Sections 12.6 and 13.4 (Octo, LeanExplore, grep)

To do (generalize):
* Done: `continuousOn_of_integral_div_add_eq` is derived from `continuousOn_of_strictAntiOn_apply_eq`
  (`Topology/Order/ParametricRoot.lean`), which already states the general fact.
* `tendsto_prod_atTop_atTop` (private, `RidgeSelfConsistent.lean`) is model independent; Mathlib has
  no such statement. Move to `ForMathlib/Order` on the second use.
* `tendsto_integral_mul_div_integral` (private, `ScaleMixturePosterior.lean`) is a dominated
  convergence theorem for weighted averages; `ForMathlib/MeasureTheory/Integral/IntegralRatio.lean`
  has only the bound. Move it there on the second use.

## Lemma 13.1.1, Bayesian network half

Done in `RidgeSelfConsistent.lean`: existence of a solution of (13.2) for large weight scales (not in
the thesis) and the large-scale limit of any solution. Kept: the case `alpha_0 <= 1` or
`alpha_min <= 1` (limit zero) and uniqueness of `q`; Proposition 13.1.1 itself is a replica claim.
The hypotheses are for general finite measures on `[0, inf)`, not spectra of matrices.

## Section 13.3 and Corollary 13.1.1

Done in `RidgeSelfConsistentExpansion.lean` for bounded spectra, roots of either sign.
`Asymptotics.isBigO_finset_prod_sub_one_add` was generalized from `a i * u` to any `h i = O(b)`
and its two callers updated. Kept: bounded spectra (needed for negative roots; for positive roots
a third moment would suffice, using `abs_sub_add_div_le_of_ridgeless_selfConsistent`, not done);
`c < P` with unbounded spectra. (Done, 2027-01-01: existence of `q` and the roots at large width for
bounded spectra and every `c ≠ P`, `eventually_exists_selfConsistentVariance_of_bounded`. At `c = P`
the roots are infinite, so that case is excluded. It uses
`StrictMonoOn.exists_continuous_rightInverse_Icc` (`ForMathlib/Topology/StrictMonoInverse.lean`), a
candidate for Tau Ceti.)

## Section 13.2.2, small prior scale

Done: bound on every solution and non-existence for a thin upper edge
(`RidgeSelfConsistentExpansion.lean`). Kept: existence of solutions under an infinite edge
integral; the thermal bias-variance identity (13.73), a property of any posterior.

## Duplicate pass after Sections 13.2, 13.3 and (13.110)

To do (generalize):
* `integrable_pow_of_le` (private, `RidgeSelfConsistentExpansion.lean`): powers of a bounded
  nonnegative integrable function are integrable on any measure; Tau Ceti's
  `integrable_pow_of_ae_norm_le` needs a finite measure. Move to `IntegrableOfBound.lean` on a
  second use.
* `tendsto_integral_mul_div_integral` (now in `IntegralRatio.lean`) could be derived from Tau Ceti's
  `tendsto_integral_smul_of_tendsto_ae`; a candidate to upstream there.

## Chapter 10: scale-averaging (10.13)-(10.19), (10.37) (done)

Done: `Gaussian/DesignMixturePosterior`, over the general disintegration
`MeasureTheory.integral_tilted_prod` (now `integral_tilted_prod_fst_smul` is a corollary) and the
dual-form lemmas in `GaussianPosterior`; `sqrt_smul_posteriorMean` is derived from them. The thesis
assumes the joint train-test Gram matrix invertible; not needed. Error: (10.9) is infinite for
depth three (`not_integrable_exp_mul_mul_mul_gaussianReal`, blueprint `rem:zv:errorScaleMGF`).
Searched: Tau Ceti `tilted_compProd_eq_fst_compProd` needs a fibre tilt independent of the outer
variable, so it does not apply.
Kept: finite index types (matrices); Gaussian first layer.
Zero temperature and large width: see the two sections below.

## Chapter 10: zero temperature, (10.27)-(10.31) (done)

`Gaussian/DesignMixtureZeroTemperature.lean`: uniform bound on the rescaled evidence, the limit of
any evidence-weighted scale average, and the limits of the predictive mean and second moments. The
thesis only expects the interchange of limit and average; here it needs `Y` of full column rank and
`L` with integrable diagonal. Open: the case `n_d > p`, where the bound near `L = 0` fails for this
argument.

Duplicate and generalization pass (Octo and grep): the hand-written measurability of `det` and the
inverse duplicated Tau Ceti and Mathlib and was replaced; hypotheses are now `Measurable A`. The lower
bound for a positive definite form is Tau Ceti's `exists_pos_mul_sum_sq_le_dotProduct_mulVec`
(a copy written here was deleted). Moved to `RidgeResolvent`: `PosSemidef.abs_apply_le_add_div_two`
(now from Tau Ceti's `normSq_le`), `PosSemidef.abs_smul_inv_add_smul_one_mulVec_apply_le`. Kept private: the dual mean and covariance
bounds, stated for arbitrary matrices with `B Aᵀ = R (A Aᵀ)` (one caller file).

## Chapter 10: the mode equation (10.42)-(10.44) (done)

`Matrix/QuadraticEquation.lean` (model-independent): the unique positive definite solution of
`L * L - a • L = C` and the push-through identity behind the kernel. Open: that the posterior of
`L` concentrates at the mode (10.40, 10.41, 10.43 are saddle point approximations), and the MGIG
density (10.32)-(10.33). Searched Octo, LeanExplore and Tau Ceti (discrete Riccati equations only).

(10.39) is `tendsto_kernelCorrection_kronecker` in `DesignMixtureZeroTemperature.lean`. It is the
almost sure limit at fixed `L`; averaging it over the posterior of `L` needs `E L⁻¹`, which is open.

## Chapter 10: concentration at the mode (Section 10.5, done for fixed parameters)

`Analysis/Matrix/LogDetTraceMinimizer.lean`: coercivity of `b tr L + tr (C L⁻¹) - a log det L`,
uniqueness of the minimizer and Laplace concentration, over the general
`tendsto_integral_tilted_mul_atTop`. Open: parameters `C_n, a_n` that only converge; the error term
of (10.40); the average output kernel limits as statements about the network posterior, which need
the law of `L` as a measure on matrices (Tau Ceti `nonsingularWishartPDF`).
Kept: real matrices (the Frobenius pairing and `log det` are used as real numbers). Searched Octo,
LeanExplore and Tau Ceti: only scalar and fixed-exponent Laplace results.

## Chapter 10: the matrix GIG density (10.32)-(10.33) (done)

`Gaussian/MatrixGIG.lean`: the Wishart law is a tilt of Lebesgue measure on the cone, and tilting
by the zero temperature evidence gives the density (10.32). The thesis's MGIG moment generating
function in matrix Bessel functions is not formalized.

## Duplicate and generalization pass after Section 10.5 and (10.32) (Octo, LeanExplore, grep)

Done: three duplicates removed. The derivative of the inverse is Tau Ceti's
`HasDerivAt.matrix_inv` (also now used in `LogDetPencil`, which had its own copy of the proof);
openness of positive definiteness along a line is `isOpen_setOf_posDef_add_smul`; the eigenvalue
lower bound is Mathlib's `algebraMap_le_iff_le_spectrum`. The Kronecker quadratic form, proved by
hand twice, is now `kronecker_mulVec_vec` with `vec_dotProduct_vec` at both sites.

To do:
- `MatrixGIG` is indexed by `Fin d` because Tau Ceti's Wishart law is; generalize when it is.
- `LogDetTraceMinimizer` is over `ℝ`; a Hermitian version needs `re tr` throughout (no caller).
- `nonsingularWishartMeasure_eq_tilted` is a candidate for Tau Ceti.

## Chapter 10: concentration with converging parameters (done)

`tendsto_integral_tilted_neg_mul_of_abs_sub_le` is the zero temperature limit for costs with
`|E_q - E| <= eta_q (1 + E - e0)`; the fixed cost theorem is now its instance. From it,
`tendsto_integral_tilted_trace_sub_log_det_of_tendsto` and the finite width statement
`tendsto_integral_tilted_nonsingularWishartMeasure_evidence`.

To do:
- Converging parameters with `b = 0` or `C = 0` (no caller; the trace bound needs another argument).
- (Done: observables of linear growth in `tr L + tr L^{-1}` at finite width, through
  `integrable_exp_neg_trace_sub_log_det_smul`.) (Done: the average of (10.39) itself, see below.)


## Chapter 10: averaging (10.39) over the posterior (done, 2027-01-01)

`tendsto_posteriorKernelCorrection_kronecker` (`DesignMixtureKernelCorrection.lean`, split from
`DesignMixtureZeroTemperature.lean`). No new dominated convergence theorem was needed:
`tendsto_integral_tilted_of_dominated` already takes a majorant of weight times observable. The
trace bound `Matrix.PosDef.two_mul_abs_trace_mul_single_kronecker_le` is real and asks `G` positive
definite (Mathlib's Cauchy-Schwarz `star_dotProduct_mulVec_mul_le` does); the only caller is real.
The column lemma `diag_smul_sub_vecMulVec_posSemidef` is over `RCLike`. To do: drop definiteness of
`G` by a limit, if a caller appears. Original idea:

With `S = β⁻¹ + G ⊗ L`, the quadratic term of the correction is at most `(G_μμ + G_νν)/2 · yᵀS⁻¹y`
(since `G χ G` has rank one; Mathlib's `star_dotProduct_mulVec_mul_le` gives the Cauchy-Schwarz
step) and the trace term is bounded, so evidence times correction is bounded uniformly in `L` and
`β`. Then `tendsto_integral_tilted_of_dominated` gives the average with no moment of `L⁻¹`; it also
generalizes `tendsto_integral_tilted_evidence` to domination of weight times observable.

## Duplicate and generalisation pass after the merge of `main` at 49d3a3041 (to do)

* Done in the merge: `Matrix.inv_add_vecMulVec_mulVec` (this branch) is now in Tau Ceti, without the
  hypothesis that `1 + vᵀA⁻¹u` is a unit; `ShermanMorrison.lean` is deleted.
* Done in the merge: `GordonEscape.lean` was deleted on `main` (Tau Ceti has it). The lower tail of
  the smallest singular value moved to `RandomMatrix/GaussianMinimalStretch.lean`.
* Done: that tail is stated for every `t ≥ 0`, `P(σ_min(G) ≤ √m - √n - t) ≤ exp (-t²/2)`, from
  the one sided Gaussian concentration (so the factor 2 is gone, also in the projector bounds that
  use it), with no `n ≤ m`.
* To do: `Matrix.smul_one_add_vecMulVec_mul_eq_one` (`ReplicaSymmetric.lean`, over a field) is the case
  `A = a • 1` of Tau Ceti's `Matrix.inv_add_vecMulVec` (over a commutative ring, `IsUnit` hypotheses).
  Derive it, or restate its two callers (`EquicorrelationLimit`, `RadialHessianCurvature`) with
  Tau Ceti's lemma.

**Done (2027-01-01):** `Matrix.smul_one_add_vecMulVec_mul_eq_one` is now over a commutative ring and
is the rank one case of `smul_one_add_mul_smul_one_sub_smul_eq_one`
(`ForMathlib/Algebra/MulSelfEqSmul.lean`), which needs only `x * x = t • x` in an algebra. Tau Ceti's
`Matrix.inv_add_vecMulVec` was not used: at each caller `(a • 1)⁻¹` would have to be computed first.
Searched Octo and grepped Mathlib and Tau Ceti; LeanExplore was unreachable.

## Corollary 12.5.1, power law spectra

Done (`ForMathlib/MeasureTheory/Integral/PowerLawSpectrum.lean`): existence and uniqueness of the
ridge parameter of the spectrum `zeta u^(-p)`, both ends of the approximation (12.32), and the
convergence of the ridge parameters of the finite spectra `zeta (n/j)^p`. Open: any error bound for
(12.32) between the ends. The integral `∫ x^q / (1 + x^p)` is a candidate for Mathlib.

## Route to (12.27), first case, with structured data at depth one (next)

With `x ~ N(0, Σ)`, `s0 ≤ Σ ≤ s1`, and one unstructured Gaussian layer of width `r < d`, `p < r`
samples, the features in whitened coordinates are `M = Σ^{1/2} G / √r` (the risk depends only on
their column space), so `K = M Mᵀ = Ĉ` is the sample covariance of `r` samples from `N(0, Σ)`.

Derivation, checked by hand against the thesis. Let `df(ν) = tr Σ (Σ + ν)⁻¹`, `T = (Σ + ν)⁻¹`,
`Υ = tr (Σ T Σ T) / r`.
* At a fixed ridge `λ`, `tr Ĉ (Ĉ + λ)⁻¹ ≈ df(ν)` with `λ = ν (1 - df(ν) / r)`.
* So the `κ` with `p` degrees of freedom is `≈ ν (1 - p / r)`, `df(ν) = p`.
* `S = tr (Ĉ (Ĉ + λ)⁻¹)² ≈ p - (1 - p/r) ν tr (Σ T²) / (1 - Υ)`.
* Bias, averaged over `θ = Σ^{1/2} w`: `κ² tr (R Σ R) ≈ ν² tr (Σ T²) / (1 - Υ)`.
* Hence `p / (p - S) * bias ≈ p ν / (1 - p/r)`, and `p / (p - S) - 1 = (1 - μ0)/μ0 + 1/(α1 - 1)`,
  `μ0 = 1 - tr (Σ T Σ T) / p`, `α1 = r / p`. This is (12.27), first case, exactly.

Ingredients: `integral_sq_trace_resolvent_add_sub_le` (`P = 0`),
`tendsto_integral_sq_trace_cov_resolvent_sq_sub` (`A = 1`), `tendsto_integral_abs_ridge_bias_sub`
(`A = 1`), `tendsto_measure_lowRankRisk_sub_resolvent`. The equivalents need a fixed `λ`, while
`ν (1 - p/r)` moves with the size: pass to a convergent subsequence and use the Lipschitz dependence
on `λ`; then trap the random `κ` by monotonicity. A fixed target is out of reach of these tools: it
needs a quadratic form `θᵀ R θ`, that is `A` of rank one and norm `d`.

## Duplicate and generalization pass after the power law and forward existence results

Searched Octo (reflection of limits by a monotone function; Riemann sums of monotone functions).
Done: the trap argument for a solution of `F x = y_k` is now `AntitoneOn.tendsto_of_tendsto_comp`
(`Topology/Order/ParametricRoot.lean`), linear orders, no continuity.
To do:
* `exists_ridgeParameter_layers` and the trap in `GaussianProductRidge.lean` trap random roots with
  a probability bound; see whether a version of the lemma for a filter on the product serves them.
* `AntitoneOn.sum_div_mem_Icc_integral`: on `[a, b]`, for monotone `f`, and with values in an ordered
  Banach space; no caller yet.
* `integral_rpow_div_one_add_rpow`: complex exponents (the Mellin transform of `1 / (1 + x)`); no
  caller.
* `exists_forall_nonneg_hasDerivAt_of_forall_isCompact`: maximal time for a field on an open subset
  of `ℝ × E` (not a product); no caller.
* `ODE.existsUnique_forward_eq_forcing_add_integral`: a Hilbert space with `b` Lipschitz on balls.

Progress and two simplifications found for the route to (12.27):
* Done: the sample moment conditions for `w = M g`
  (`Gaussian/StandardVector/LinearImageQuadForm.lean`, any rectangular `M`).
* No subsequence is needed: rescale the samples by `1/√λ_k`, `λ_k = ν_k (1 - p/r)`. Then the ridge
  is the constant `1` and the equivalent `ν' = 1 / (1 - p/r)` exactly, for a size dependent `S'`,
  which the theorems allow.
* No second ridge is needed to trap the random `κ`: on the event that the nonzero spectrum of `Ĉ'`
  lies in `[x0, x1]`, `tr Ĉ' (Ĉ' + λ)⁻¹` decreases in `λ` with slope of order `r`, and
  `tr T²` and the bias are Lipschitz in `λ` with constants of order `r`.
Next: the three statistics at `λ = 1`, then the trap, then
`tendsto_measure_lowRankRisk_sub_resolvent`.

Done (2027-01-01): the three statistics at a fixed ridge, for Gaussian samples `M g` with general
`M`, in `DoubleDescent/GaussianSamplesStatistics.lean`. `integrable_comp_resolvent` and
`sampleCovariance_mul_resolvent_sq` are now public, to be reused there. Next: the trap in the ridge
`λ`, then `tendsto_measure_lowRankRisk_sub_resolvent`.

Design of the final step (checked by hand, 2027-01-01). With `q = p/r`, `lam = ν(1-q)`,
`M' = M/√lam`, `S' = S/lam` and ridge `1`, one has `ν' = 1/(1-q)`, `T' = (S'+ν')⁻¹ = lam (S+ν)⁻¹` and
`S'T' = Q := S(S+ν)⁻¹`, so `tr Q = p`, `tr Q² = p(1-μ0)` and `tr (T'S'T') = lam p μ0/ν`. The two
statistics then give `tr(T²)/p → 1 - μ0(1-q)/(1-q(1-μ0))` and a bias `ν p μ0/(d(1-q(1-μ0)))`, which
reproduce the thesis risk `pν/(d(1-q)) + σ²((1-μ0)/μ0 + q/(1-q))` exactly.

Remaining pieces:
1. Good sets on `(G, w)` with `δ_k → 0`, chosen with `Filter.Tendsto.exists_seq_tendsto_of_curry`.
2. The frame of `M G/√r`: make `exists_frame_of_layer_bounds` (LowRankRandomLayers) public; the
   smallest singular value is `measure_not_forall_le_mulVec_gaussian`.
3. Concentration of `wᵀ Mᵀ R² M w / d` by Chebyshev (`integral_sq_quadForm_sub_trace_map_mulVec_le`).
4. Uniformity over the good sets with `ENNReal.tendsto_biSup_of_forall_tendsto` and an index shift, as in
   `exists_tendsto_measure_lowRankRisk_layers`.

Done (2027-01-01): the structured one layer risk,
`exists_tendsto_measure_structuredLowRankRisk` in `DoubleDescent/LowRankStructuredData.lean`, split
into proofs of at most 50 lines. `measureReal_le_abs_quadForm_sub_trace` is reused for both Chebyshev
bounds, and `Matrix.PosSemidef.abs_ridge_bias_sub_le` is in ForMathlib.

Generalization and duplicate to do (2027-01-01):
- Non Gaussian layers: the statistics follow from
  `tendsto_integral_sq_trace_resolvent_sub_of_independent_entries`; what stays Gaussian is the bound on
  the smallest singular value (`exists_tendsto_measure_not_singularBounds`).
- `exists_tendsto_measure_not_singularBounds` mentions no data covariance: move it to ForMathlib.
- `tendsto_equivalent_sub` and `dotProduct_target_le` are model free: move when a second caller appears.
- Kept: `M` symmetric and square (no loss, take `M = S^(1/2)`; a rectangular `M` has no caller yet);
  `beta = d/r = 1` is excluded: the smallest singular value of a square Gaussian matrix tends to zero.
- Correction (2027-01-01): the first version assumed `r ≤ ρ' d`, which is only part of the first case
  of (12.27) (the thesis orders neither `d` nor `r`). The theorem now covers both orders.
- Depth above one needs the statistics conditionally on the previous layers.

## Laplace's method with converging exponents (2027-01-01)

Done: `MeasureTheory.tendsto_integral_tilted_mul_of_concaveOn` in
`ForMathlib/MeasureTheory/Measure/TiltedLaplaceConcave.lean`, over any finite dimensional normed space
and Haar measure, for concave exponents converging locally uniformly.

Next: Proposition 13.1.1 for unstructured weights at every depth. The squared norm of the feature
vector is a product of independent chi-squared averages `R`; in `t = log r` the exponent
`∑ (a_ℓ (t_ℓ - exp t_ℓ)) - ∑ t_ℓ - s exp (-∑ t_ℓ)` is strictly concave and its critical point is
`R = ∏ (1 + (s / R - 1) / a_ℓ)`, which is (13.2).

Generalization and duplicate to do:
- The fixed-exponent `tendsto_integral_tilted_mul_atTop` (`TiltedLaplace`) needs no concavity, so
  neither statement implies the other. A common form would assume a uniform gap off a neighbourhood.
- Apply the converging-exponent lemma to the Section 10.5 posterior with parameters `C_n, a_n` that
  only converge (open there): needs concavity of `b tr L + tr (C L⁻¹) - a log det L` in suitable
  coordinates.
- `integrable_exp_neg_norm_sub` only uses a Haar measure; Mathlib candidate.

## (13.2) for identity covariances without replicas (2027-01-01)

Done (`LogProductLaplace`): existence and uniqueness of the root, and the Laplace limit of the mean
of the product under the tilt. Next: show the norm of the feature vector of a deep linear network
with Gaussian weights has the law of a product of `χ²_n / n`, change variables `t = log r`, and
connect with the Section 13.4 posterior results.

Done (`GammaProductTilt`): the change of variables and the evidence-weighted limit for independent
`χ²_n / n` variables. Remaining for Proposition 13.1.1: `‖f‖²` of an unstructured deep linear
network has the law of the product (induct with `map_prod_gaussianMatrix_mulVec` and
`map_sum_sq_pi_gaussianReal`), then connect with the scale averages of `DesignMixtureZeroTemperature`.

Done (`ProductScaleZeroTemperature`): zero-temperature second moments for weights `√R g` and
their large-width limit. Remaining: law of the end-to-end weights (`map_prod_gaussianMatrix_mulVec`,
`map_sum_sq_pi_gaussianReal`); limit of `s = yᵀ(XXᵀ)⁻¹y/p` for Gaussian designs.

Done (`GaussianProductVector`, `tendsto_posteriorSecondMoment_deepLinear`): the end-to-end weights
have the law of `√R g`, so Proposition 13.1.1 holds for unstructured weights with deterministic
design. Next: limit of `yᵀ(XXᵀ)⁻¹y/p` for Gaussian designs with a linear teacher; Proposition 12.3.1.

## Duplicate and generalization pass (2027-01-01, after Proposition 13.1.1)

- Done: the deep-network posterior now reuses `integral_tilted_comp_of_map_eq`.
- To do: `existsUnique_eq_prod_one_add_div_sub_one` (`LogProductLaplace`) and
  `existsUnique_productEquation` (`GaussianProduct`) are the same equation in `m = 1 - σ / R`,
  `c = 1 / α`, with right side `σ` resp. `λ m`. A common lemma: `(1 - m) ∏ (1 - c ℓ m) = h m` has
  one root for `h` monotone and nonnegative.
- To do: move `dotProduct_self_inv_gram_mulVec_le` (`TeacherEvidenceScale`, private) next to
  `gramProjector`; it holds for any finite index types over `ℝ` and `ℂ`.
- Kept concrete: `GaussianProductVector` uses `Fin` widths because `matrixProduct` does.

Done (`TeacherEvidenceScale`): `s → q + η²α/(α-1)` for Gaussian data and the in-probability form of
Proposition 13.1.1. Next: Proposition 12.3.1.

## Proposition 12.3.1: finite ridge (2027-01-01)

Done. `L = 0` with an isotropic random target is `LinearRegression.tendsto_integral_abs_ridge_bias_sub`
and `..._variance_sub`. Every depth, conditionally on the features:
`tendsto_lintegral_ridge_{bias,variance}_randomFeatures` (features `M g`, `M` random and independent of
the samples; no assumption on its law beyond `‖M Mᵀ‖ ≤ s` with high probability).
General helper: `MeasureTheory.tendsto_lintegral_of_forall_seq`.
`tendsto_measure_gaussianSamples_ridge_bias` now takes a bounded signal covariance `A` (was `1`).

Open, in order:
1. A teacher in input space: `y = x·w + ξ` with features `M x`. Split `w` into its projection on the
   row space of `M` and the orthogonal part, which acts as extra noise. Needs the independence of the
   two parts of the Gaussian input.
2. DONE for unstructured weights: `tendsto_measureReal_secondTrace_resolvent_gaussianProduct` and
   `tendsto_lintegral_ridge_{variance,bias}_gaussianFeatures` (every depth, every `λ > 0`, isotropic
   signal in feature space; `m` solves the product equation with `α` as one more factor).
3. Structured layer covariances.

Kept concrete in `GaussianFeatureRidge`: `Fin` widths (`matrixProduct` uses them) and the Gaussian
layer law (the product resolvent limit needs it). `tendsto_measureReal_spectral_statistic` takes any
`Ψ` continuous at the limit, so further statistics of `K` at the effective ridge need no new proof.

## Teacher on the inputs (done) and duplicate / generalization pass (2027-01-01)

Done: `tendsto_lintegral_ridge_bias_inputTeacher` (all hidden widths above the input width).
Reuse found by Octo: the push-through identity is `Matrix.inv_mul_sub_smul_one_mul`
(`CoResolvent.lean`, `z = -t`); no second copy. `antitoneOn_trace_mul_inv_add_smul_one_pow` now gives
the first-power lemma; it and `mul_trace_inv_mul_self_mul_inv` are in `RidgeResolvent.lean`.

To do:
1. Widths below the input width (`c ℓ ≥ 1`): the same limit should hold; `G` is then singular.
   Perturb `G` by `ε` (the error is continuous in `G`) or split the Gaussian input.
2. The limit `λ ↓ 0` of the closed forms (`m → min 1 (1/α) …`), which gives (12.23)/(12.25).
3. Done: `tendsto_lintegral_of_good` is deleted, and `MeasureTheory.tendsto_lintegral_of_root` is in
   `ForMathlib/Probability/RandomMatrix/RidgeRootStatistic.lean`. The finding was: `tendsto_lintegral_of_root` and
   `tendsto_lintegral_of_good` overlap: the first is the case `G = fun _ _ => True`. Merge them and move the result to `ForMathlib` next to
   `tendsto_lintegral_of_forall_seq`.
4. `exists_tendsto_measure_norm_gram` and `exists_tendsto_measure_not_le_gram` are statements about
   `matrixProduct`: move them next to `exists_tendsto_measureReal_opNorm_matrixProduct`.
5. `GaussianFeatureRidge.lean` is about 930 lines: split off the teacher on the inputs after 3 and 4.
6. `norm_inputTeacher_le` contains a general fact (`M ≥ b` as a quadratic form gives `‖M⁻¹‖ ≤ b⁻¹`):
   state it in `RidgeResolvent.lean`.
Kept concrete: `Fin` widths and Gaussian layers (`matrixProduct` and the product resolvent limit).

## Ridgeless limit of the closed forms (done, 2027-01-01)

To-do (2) above is done: `GaussianFeatureRidgeless.lean` (limits as `λ ↓ 0` of the variance and of
both biases, all three regimes of (12.25)) and the model-independent
`tendsto_of_tendsto_prod_one_sub_mul` (`ForMathlib/Topology/Order/ProductPoleLimit.lean`, any finite
family of factors over an ordered field). Searched Octo and Tau Ceti, no counterpart. Not covered:
the limit taken jointly with the dimensions. Ties are now covered (`tendsto_ridgeless_of_eq`,
`tendsto_ridgeless_teacherBias_of_eq_one`): the variance diverges; at `α = 1` the teacher bias tends
to `k / (k + 2)` with `k` the number of layers of the input width.
Kept concrete: the three factor types `1`, `α`, `c ℓ`, because `σ` treats `α` differently.

## Teacher on the latent variables; bottlenecks done (2027-01-01)

`LatentTeacherRidge.lean` proves the error formula for any random positive semidefinite latent Gram
matrix, singular or not, by perturbing `G` to `G + η`. The input-teacher curve of
`GaussianFeatureRidge.lean` now holds for all `c ℓ > 0`. This closes to-dos (1), (3) and (6) above:
`tendsto_lintegral_of_good` and the smallest-eigenvalue argument are deleted, and
`norm_inputTeacher_le` is now used with `b = η`.

Done (a): the sample-covariance bound is now
`ProbabilityTheory.exists_tendsto_measure_l2_opNorm_sampleSecondMoment_gt` in `GaussianMatrixNorm`,
over any filter and without nonemptiness of the sample type. Tau Ceti's
`norm_sampleCovariance_sub_le` is the finite-size sub-Gaussian statement; ours is not derived from it.
Still to do from this pass: (b) the perturbation lemmas for `G (G + t)⁻¹`
(`abs_ridgeRoot_sub_le`, private in `LatentTeacherRidge.lean`; `norm_resolvent_sub_le` is gone) are model-independent and could move to
`ForMathlib/LinearAlgebra/Matrix`; no second caller yet.

## Structured data covariance: first trace (done, 2027-01-01)

`tendsto_integral_abs_trace_resolvent_sub_gaussianProduct_population` gives the spectrum of
`(Y H)ᵀ (Y H)` for any bounded `H` whose population transform converges. The unstructured theorem and
`existsUnique_productEquation` are now special cases or share its lemmas (the separate base case and
existence proof are deleted).

Next for Proposition 12.3.1 with data covariance: (i) the second trace
`tr (F²) / n₀` from the derivative of the first in `λ` (needs `g` differentiable); (ii) then apply
`tendsto_lintegral_ridge_latentTeacher` with `G = (Y H)ᵀ (Y H)`. Structured hidden layers need a
separable-covariance equivalent, which the library does not have.

## The learning curve from one trace (done)

Searches: Octo (`repo:anhhuyalex/LML`) for the second trace from the first and for limits of spectral
transforms; LeanExplore was down (Cloudflare tunnel error), so Tau Ceti was grepped locally. No
duplicates. Added, all model-independent:

- `ForMathlib/.../SecondTraceOfFirst.lean`: second trace = `g lam + lam g'`.
- `ForMathlib/.../RidgeRootStatistic.lean`: any statistic at the effective ridge concentrates;
  `tendsto_lintegral_of_root`.
- `DoubleDescent/LatentTeacherLearningCurve.lean`: ridge curve from the limit of the first trace.
- `RidgeResolvent.lean`: `‖M (M+t)⁻¹‖ ≤ 1`, its Lipschitz bound and the bounds `tr F² ≤ tr F`.

The Gaussian-product second trace, spectral statistic and input teacher are now instances;
`GaussianFeatureRidge.lean` shrank from 600 to 399 lines.

Still open and generalisable:

- Apply the curve to structured data, `G = (Y H)ᵀ (Y H)`. The first trace is done. The limit `m(t)`
  must be *proved* differentiable: represent the population limit `g` as `∫ σ/(σ+ν) dμ`
  (`exists_measure_of_tendsto_integral_inv_add`), then invert `ν ↦ λ`.
- `exists_ridge_bracket` and `secondTrace_limit_le` are private with one caller each.
- `tendsto_measureReal_ridgeRoot_statistic` assumes `α > 0`; `α = 0` (many samples) is not covered
  and would need the traces to be normalised separately.
- `exists_resolventLimit_productEquation` and `exists_bracket`-type arguments for other ensembles
  (orthogonal or rectangular layers) would only need the first trace now.

## Learning curve with data covariance (done for the teacher isotropic in latent coordinates)

- `DoubleDescent/StructuredFeatureRidge.lean`: curve at every ridge; the population ridge exists and
  is unique; differentiability of the population limit is proved.
- `ForMathlib/LinearAlgebra/Matrix/SpectralTransformDeriv.lean` and
  `ForMathlib/Topology/Order/ProductRidge.lean`, both model-independent.
- Deduplicated: the latent error identity `tr (Bᵀ B) = λ² tr (Pᵀ P)` is now one lemma;
  `integral_inv_add_empirical` left `GaussianProduct.lean` for ForMathlib.

To do:
- General teacher on the data (thesis 12.3.1): needs the weighted equivalent `tr (F A F)` for
  deterministic `A`.
- Done: the input-teacher theorem is now the case `H = 1` of the structured curve; the two
  inversions of the ridge map are one lemma, `exists_inverse_mul_prod_one_sub`; `‖1‖ ≤ 1` and
  `tr (1 (1 + ν)⁻¹)` are shared lemmas.
- Kept: `existsUnique_populationEquation` is not derived from `existsUnique_mul_prod_one_sub_eq`.
  It takes `g` as a function of `λ / ∏` with monotonicity of `ν g ν` and `m ≥ 0`, without
  continuity, so neither hypothesis set contains the other.
- The bias and variance theorems for a teacher on the features in `GaussianFeatureRidge.lean` still
  use their own spectral statistic; they are instances of `tendsto_measureReal_ridgeRoot_statistic`
  already, but could share the choice of `g` and `σ` with the structured curve.

## General teacher on the latent variables (route checked on paper, not formalised)

Teacher second moment `C ⪰ 0`, bounded. The ridge error is `λ² tr(P C Pᵀ) / n`, with
`P = (G Σ̂ + λ)⁻¹`.

* With `G` replaced by `G + η`, apply
  `ProbabilityTheory.tendsto_integral_abs_trace_two_resolvents_sub` to samples of second moment
  `G`, with `A = G^{-1/2} C G^{-1/2}` and `B = G`.
* The equivalent is `ν² tr(C (G + ν)⁻²) / n / (1 − tr F² / p)` with `F = G (G + ν)⁻¹`. At `C = 1`
  it agrees with the proved formula.
* Then let `η ↓ 0` with Lipschitz bounds.
* Missing for Gaussian products: the limit of `tr(C (K + ν)⁻²) / n` for a deterministic `C`.
  It is not in the library when `L ≥ 1`.

## Fixed teacher on unstructured data (done)

`tendsto_lintegral_ridge_bias_fixedInputTeacher` (`DoubleDescent/FixedTeacherRidge.lean`) gives the
curve of Corollary 12.3.2 for every deterministic teacher, as the thesis states it. The tool is
model independent: `tendsto_measure_le_abs_quadForm_div_sub_trace_of_orthogonalInvariant`, any
index types and filter. So the "general teacher" route above (two-resolvent equivalent) is only
needed for structured data, where rotational invariance fails.

Deduplicated: the Gram bound is now public, `exists_tendsto_measure_norm_gram_matrixProduct` in
`GaussianProduct.lean` (to-do 4 of the input-teacher pass).

To do: the same invariance argument for the variance and for a random teacher with bounded second
moment; the norm bound of `StructuredFeatureRidge.lean` is the case `H` of the Gram bound and could
use it.
