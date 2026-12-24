# Plan: B. Loureiro, *Statistical physics of two-layer neural networks* (HDR)

Source: `docs/SpinGlasses_Loureiro_HDR_source_text.md`. Blueprint chapter:
`blueprint/src/chapters/hdr_loureiro.tex`. Conventions: `docs/portkey_autoformalization_prompt.md`.

The source is a survey: most theorems are stated informally and attributed to research papers. Every
numbered statement gets a blueprint entry. It is formalized when it can be stated precisely and its
proof is within reach; otherwise the entry says why not and links what the library has.

## Work packages

- **H1 (done). Spectrum condition of the ridge equation.** Generalize `RidgeSelfConsistent.lean` from finite
  measures to `∫ s/(s+1) ∂μ < ∞`, which covers the counting measure of a trace-class covariance.
- **H2 (done). Random features equation (2.13)-(2.16).** It is equivalent to
  `λ = ν (n - df₁ ν) (1 - df₁ ν / p)` with `df₁ ν < min n p`. Existence and uniqueness; kernel limit
  (Cor. 2.1.1), approximation limit (Cor. 2.1.2), ridgeless limit (2.43); limits of `Υ` and `χ`.
- **H3 (done). Optimal rate exponents (Cor. 2.3.1, 2.3.2, (2.53)-(2.59)).** The optimization of the
  exponents `γ_B`, `γ_V`.
- **H4 (done). Uninformed fixed point (Lemma 4.2.1, Lemma 4.2.2).** The stability operator
  `M ↦ E[G M Gᵀ]` preserves positive semidefinite matrices; its Frobenius norm is attained on them.
  State it for positive maps, not for this operator only.
- **H5 (done). Rademacher bound (Theorem 1.2.2).** Search Mathlib, Tau Ceti and Octo first.
- **H6 (done, blueprint links only). Hermite statements (3.21), (3.29).** Gaussian integration by parts and Bessel's inequality;
  reuse existing lemmas.
- **H7 (done). Blueprint chapter, errata, checks, report.**
- **H8 (done). Excess risk rates (Theorems 2.3.1, 2.3.2).** Two-sided bounds in `RidgeRates.lean`, rates in
  `n` in `RidgeRatesAsymptotic.lean`, order lemmas in `ForMathlib/Analysis/Asymptotics/RpowTheta.lean`.

## Generality audit

- Kept: spectra are measures on `ℝ`. A spectrum indexed by any measurable space reduces to this by
  pushing the measure forward.
- Kept: `RidgeSelfConsistentDeriv.lean` and the rank statements of `RidgeSelfConsistent.lean` assume
  a finite measure. The derivative proofs would go through under `∫ s/(s+1) ∂μ < ∞` with a different
  dominating function; no statement needs it yet.
- Searched (Octo, LML and Mathlib): convergence of roots of monotone equations; effective dimension
  of a spectrum measure. Nothing existing to reuse.

- Done: the Rademacher bound is stated for countable classes and independent, not necessarily
  identically distributed, samples. Kept: the sample is indexed by `Fin n`, as Tau Ceti's Rademacher
  complexity is; countability is what makes the suprema measurable.
- Done: Lemma 4.2.2 is stated for any 2-positive real linear map between matrix algebras over
  `ℝ` or `ℂ`. Kept: matrices, not operators on a Hilbert space; the Frobenius norm needs a trace.
- Done: the exponent optimisation is stated over any ordered field.
- Done: LML's `Matrix.posSemidef_integral_of_(ae_)posSemidef` duplicated
  `TauCeti.posSemidef_integral`; both removed.
- Searched (Octo, LML, Mathlib, Tau Ceti): symmetrisation and uniform generalisation bounds;
  trace of a product of positive semidefinite matrices; Gaussian integration by parts (exists).

- Done: the bounds on `Υ` and `χ` are stated for any numbers `d₁`, `d₂` with `c d₁ ≤ d₂ ≤ (1 - c) d₁`,
  and the order of `ν` for any `m ≤ n`, so kernel and random features ridge regression share them.
- Kept: the orders of `d₁`, `d₂` and of the target sums are for the exact power law `s_k = k^(-α)`.
  Spectra comparable to a power law would need the power-law sum theorems with comparable weights; no
  statement of the thesis needs it.
- Kept: the logarithmic cases `r = 1`, `r = 1/2` are bounds on the target sums only, not rates in `n`.

## Errata found so far

- Theorem 1.2.1: zero mean and finite variance of the noise are not enough (noiseless rate `n^{-2/d}`).
- §2.2: in the underparametrised regime `Υ = p/n`, not `n/p`.
- (2.25): the bias has `⟨θ, (Σ+ν)⁻² θ⟩` as in (2.23), not `⟨θ, Σ (Σ+ν)⁻² θ⟩`.
- (2.87): `v = Tr{Ω (λ + v̂ Ω)⁻¹}`, not the square.
- §2.3: the penalty scaling must be `λ = Θ(n^{-(ℓ-1)})`, as in (2.55), not `Θ(n^{-ℓ-1})`.
- (2.53): `q̂ = q⋆ ∨ 1/(α+1)` fails for `r > 1/2`.
- (2.59): holds for `1/2 ≤ r ≤ 1` only; the difference vanishes at `r = 1`.
- Theorems 2.3.1, 2.3.2: at `r = 1` (and `r = 1/2` for random features) the bias has a logarithm.
- Theorem 2.3.2: at `p = n` and `ℓ > α` the variance tends to infinity, so there is no plateau.

## Not planned (research-level results quoted without proof)

Theorems 2.1.1, 2.4.1, 2.5.1, 2.5.2, 2.7.1, 3.2.1, 3.2.2, 3.3.1, 3.4.1, 3.4.2, 4.2.2, 4.4.1;
Lemmas 3.4.1, 3.4.2, 4.1.1; Proposition 4.3.1; Conjectures 2.7.1, 3.3.1, 4.2.1.

## Second pass: fewer unformalized results (papers in `docs/literature/Loureiro_HDR`)

- **S1 (done).** Low signal-to-noise expansion of the Gaussian channel (`ForMathlib/.../Gaussian/LowSNR.lean`).
  It needs only a square-exponential moment of the posterior, no smoothness of the output channel, so it is
  stronger than Lemma D.2 of Troiani et al. (which assumes `g_out` is `C²` with bounded derivatives).
- **S2 (done).** `FixedPointStability.lean`: derivative within an invariant set; instability from one
  expanding block of a commuting projection.
- **S3 (done).** `FixedPointStability.lean`: instability for a self-adjoint derivative `T` with `‖T‖ > 1`
  in finite dimension, along every direction attaining the norm (commit `b0da30ff`).
- **S4 (done).** `Optimization/MultiIndex/Stability.lean`: the map preserves overlaps, its derivative at zero
  is `M ↦ α E[G M G]` (equation (4.17)), and the threshold `α_c = 1/‖T‖` (Lemma 4.2.2). The output channel is
  arbitrary. The model-independent channel inequality is in `ForMathlib/.../Gaussian/LinearEstimator.lean`.
- **S5 (done).** Proposition 2.1.1 for a general covariance, from the anisotropic deterministic equivalent:
  `TwoResolventEquivalent.lean` (general regulariser, two resolvents) and `RidgeAnisotropic.lean` (bias and
  variance). Differences from the thesis: convergence in `L¹`, not almost sure; the bias is averaged over the
  signal (a fixed signal needs an isotropic local law); entries of the samples need not be independent.
- **S6 (done).** Theorem 1.2.1: `ForMathlib/Probability/RegressionLowerBound.lean` (any design law, any
  noise whose shifts have quadratic relative entropy, any bumps with disjoint supports; Assouad's lemma and the
  tensorisation of relative entropy are Tau Ceti's) and `Optimization/Approximation/LipschitzMinimax.lean`
  (the cube, explicit constant). Kept: Gaussian noise in the second file (the caller), deterministic
  estimators (the thesis's class).
- **S7 (done).** The first gradient step (Section 3.2.1): `Optimization/MultiIndex/OneStep.lean` (population
  gradient, concentration) and `abs_integral_mul_inner_stdGaussian_le_of_forall_lt` (order of the signal).
  Erratum: (3.7) omits the term `ρ E[g s']`. Reused: Tau Ceti's Stein identity and sample-mean variance, LML's
  Mehler expansion. Open: Theorem 3.2.1 itself (normalised overlap of the updated weights, lower bound).
  Kept: noiseless targets and bounded label weight in the concentration bound (no caller needs more).
- To check for reuse: `SeparableMMSE.lean` and `IMMSE.lean` differentiate free entropies in the
  signal-to-noise ratio; `LowSNR` could give their second derivative at zero.

## To do: one Gaussian path derivative (Price and Talagrand Lemma 1.3.1)

`hasDerivAt_integral_comp_mulVec_pi_gaussianReal` (Price, `IntegrationByParts/GaussianPrice.lean`) and
`hasDerivAt_integral_comp_trig` (`Interpolation/Covariance.lean`, via `Interpolation/Parameter.lean`)
are two separate integration-by-parts proofs of one formula,
`d/ds E F(Z_s) = (1/2) Σ (d/ds E Z_s(l) Z_s(k)) E ∂_k ∂_l F(Z_s)`.
Price with the block matrix `A s = [cos s • A_X | sin s • A_Y]` gives the trigonometric path, and
`[√t • A_u | √(1-t) • A_v]` gives Talagrand (1.40) on `0 < t < 1`. Not yet checked in Lean.
Needed: write a centered Gaussian vector as `A *ᵥ ξ` in law (square root of the covariance), and
a version of Price with `F` depending on `s`, which the parameter lemma provides and Price lacks.
Then the trigonometric lemmas become corollaries. Lemma 1.4.2
(`hasDerivAt_integral_replica_trig`, `Gibbs/Gaussian/InterpolationReplica.lean`) does not currently go
through either one: it differentiates the Gibbs average at fixed disorder and then integrates by
parts. It could be derived from the unified lemma with `F` a Gibbs average, at the cost of computing
the Hessian of that `F`; keep the existing proof unless that computation turns out shorter.

## Route through the whole source

The blueprint states the routes (remark `rem:hdr:workplan`); keep the two in step. Order of work, by what
unlocks the most statements for the least new analysis:

1. Dimension-count lower bound for Theorem 2.4.1. Done
   (`ForMathlib/Analysis/InnerProductSpace/OrthonormalSubspace.lean`; Bessel, no sphere).
2. Convex Gaussian minimax theorem: done (`Gaussian/Matrix/StandardGaussianOperator.lean`; the Gordon half was
   already there; localization `measureReal_exists_isMinimax_le` added; no CGMT in Tau Ceti). Reuse for the next
   steps: `TauCeti.fenchelConjugate`, `TauCeti.fenchelRockafellar_of_continuousAt`, `TauCeti.prox`,
   `TauCeti.eq_prox_iff`, `TauCeti.lipschitzWith_prox`, `TauCeti.strongConvex_exists_forall_le`.
   Next for Theorems 2.5.1, 2.5.2: the min-max form of convex risk minimization, compactness of
   the minimizers, and the scalar reduction of the auxiliary problem. Then 3.4.1, 3.4.2.
3. Lemma 4.1.1 (route below), then Theorem 4.2.2 on the iterates.
4. Corollary 3.2.1 and Lemma 3.4.1 (concentration, no new theory).
5. Proposition 4.3.1 (conditional linearization).
   - Done: the garbling step for Definition 4.3.1
     (`MeasureTheory.condExp_prodMk_ae_eq_zero_iff_frequently_add_smul`, file
     `ForMathlib/MeasureTheory/Function/ConditionalExpectation/NoisyObservation.lean`). Stated for an
     arbitrary integrable `X`, arbitrary measurable `Y` and any independent noise. Kept: `X` is real,
     because the caller applies it to the scalar `⟨v, z⟩`. The determining-class step uses Mathlib's
     `ext_of_forall_integral_eq_of_IsFiniteMeasure` and `Measure.ext_prod`, so `Y` needs no topology
     (Tau Ceti's product test function lemma would require one).
   - Not formalized: `⟨v, g_out⟩ = E[⟨v,z⟩ | y, ω]` for `v ∈ U^⊥`, and the Gaussian
     reparametrization of `ω` as `z_U` plus noise.
   - Remaining: linearize state evolution at a nonzero fixed point.
6. Theorem 2.1.1 in the proportional regime.
Not reachable as theorems: Conjectures 2.7.1, 3.3.1, 4.2.1.

Generalisations and duplicates (to do):
- Search LML before planning a tool from a library one level down: the CGMT half built on `TauCeti` Gordon was
  already in LML.
- `IsStandardGaussianOperator.measureReal_exists_forall_le_inner_le` and its sibling are stated for `ψ`
  continuous; the minimax form only needs semicontinuity in each variable. Kept: the comparison needs joint
  continuity.
- `Orthonormal.card_sub_finrank_le_sum_norm_sub_sq` has a weighted form (`∑ λᵢ` minus the `dim U` largest
  `λᵢ`) through `TauCeti` singular values; no caller yet (it would give the spectrum form of the lower bound).

## Route to Lemma 4.1.1 (state evolution for the multi-index model)

Existing: `tendsto_measureReal_ampMemField_matrix_goeAction` (symmetric, `q` columns, bounded denoisers),
`tendsto_measureReal_ampMemField_goeAction_of_lipschitz` (Lipschitz denoisers of the whole history),
`AMPRectangularChain.lean` (rectangular from symmetric, scalar iterates).

1. **Matrix-valued rectangular iteration.** Done: the recursion (`ampMemField_block_matrix_succ`) and its limit
   (`tendsto_measureReal_ampMemField_block_matrix_goeAction`), for any finite number of blocks with their own
   denoisers and a converging scale. Kept: the denoisers `f` do not depend on `n` (no caller; uniform convergence
   of bounded `f_n` would suffice), and they are bounded with Lipschitz derivative (inherited from the matrix
   theorem; a Lipschitz version needs `tendsto_measureReal_ampMemField_goeAction_of_lipschitz`).
   Empirical parameters in the denoisers: `..._of_tendsto_random_lipschitz` (AMPLipschitzStability.lean) allows
   denoisers depending on the realisation which converge in probability.
   Matrix-valued and block iterations with Lipschitz (unbounded) random denoisers:
   `tendsto_measureReal_ampMemField_goeAction_of_random_mulVec` (AMPLipschitzLinear.lean), for any linear readings
   of the past. Self-tuned parameters converge (AMPAdaptive.lean, `tendstoInProbability_ampAdaptiveParameter`). To do:
   instantiate it with the `V_t`, `A_t` of the algorithm; kept: one parameter space `κ → ℝ` for all times, the
   dependence on the parameters is globally Lipschitz (an inverse `V^{-1}` needs clipping); an indexed corollary for test functions of the `(k, a)` columns if a caller needs it.
2. **Teacher as a column.** Done: `ampMemField_block_matrix_succ_of_deriv_eq_zero` (a constant column is exactly
   the noise applied to the teacher). Next: the denoisers of the multi-index model on the two blocks, with the
   mean term `(avg ∂_z g_out) w⋆` of the `d`-side iterate carried as one more self-tuned parameter.
3. **Overlaps (4.8).** Take the test functions `b bᵀ` and `b w⋆ᵀ` (pseudo-Lipschitz of order 2), and the Bayes
   identity `M = Q` as for the linear channel.

Obstacles:
- `g_out` needs bounded, Lipschitz derivatives in `ω`. Settled for a scalar channel at fixed `V > 0`: it
  suffices that `log P(y|·)` has bounded oscillation, uniformly in `y`
  (`exists_abs_iteratedDeriv_log_integral_exp_comp_add_gaussianReal_le`, all orders). Lipschitz dependence on
  `s = √V ∈ [a, b]`: `exists_lipschitzOnWith_deriv_log_integral_exp_comp_add_gaussianReal`; the self-tuned
  parameter theorem then needs `V` clipped to `[a², b²]`. Joint measurability in `(ω, y)`, with all the
  hypotheses of `isAmpLipschitzDenoisers_ampAt`:
  `exists_measurable_bounds_deriv_log_integral_exp_comp_add_gaussianReal`. Open: `r > 1`. A
  noiseless sign link does not satisfy the hypothesis.
- Dependence on the label: `exists_lipschitzWith_label_deriv_log_integral_exp_comp_add_gaussianReal` (needs
  `log P(y|z)` Lipschitz in `y`). So the denoiser can depend on the teacher field through `y = φ(z, noise)` with
  `φ` Lipschitz in `z`. To do: feed `g_out(ω, φ(z, ε))` to the Lipschitz AMP theorem. Being Lipschitz in
  `(ω, z)` is not enough: `IsAmpLipschitzDenoisers` asks for all partial derivatives, Lipschitz, because of the
  Onsager term of the teacher column. So `(ω, z) ↦ g_out` must be `C^{1,1}`: bounded second and third
  derivatives of `log ∫ exp ψ(φ(z, ε), ω + s ξ)` jointly in `(ω, z)`, for `ψ` and `φ` with bounded derivatives
  (the cumulants of `(ξ, ∂_z ψ)` under the posterior). The other route is to smooth the dependence on `z` and use
  a stability lemma. A label which is discontinuous in `z` is not covered.
- Kept: `exists_abs_iteratedDeriv_log_le` is for functions of one real variable (the file's existing quotient
  rule; a vector version needs partial derivatives and has no caller yet).
- The Lipschitz theorem asks `|f k s 0| ≤ C` uniformly in the side information, so a Gaussian teacher needs
  either a bounded prior or a weakening of this to square integrability.
- `V_t` and `A_t` in (4.7) are empirical averages inside the denoisers. State the result first with their state
  evolution limits, then compare the two iterations with a stability lemma (`AMPStability.lean`).

## Duplicate and generalisation findings from the fourth pass

Done:
- `maureySampling` and `pointwise_maurey_bound` repeated Tau Ceti's sample-mean bound. Both are now short
  corollaries, and their private helpers are gone.
- `SampleMeanPi.lean` states the variance bound `integral_norm_sub_integral_sq_le` once.
- The block recursion was generalised from two alternating blocks to any blocks and any schedule.

To do:
- `AMPRectangularChain.lean` (scalar iterates, two chains) is a special case of the block recursion; rewrite
  its `rectAmpChainField_eq` from it.
- Done: the unused `iid_pi` lemma in `Sampling.lean` (Mathlib's `iIndepFun_pi`) is gone, and the `L²(P)` form of
  Maurey's lemma now uses Mathlib's product `L²` lemmas. `maureySamplingExistence_of_iid` is kept: it is the
  statement of the source for a Bochner mean.
- To do: `Sampling.lean` still has more than 1000 lines and two proofs over 50 lines
  (`maureySamplingSignedMeasure`, `barronSamplingBound`); split off the signed-measure part.
- `SampleMeanPi.lean` could be stated for pairwise independent variables on one space, which would absorb the
  body of `maureySampling`; kept because Tau Ceti's lemma already states that case.
- The block recursion keeps one denoiser family for all blocks, real matrices and no spike: no caller needs more.

## Duplicate and generalisation findings from the third pass

Done:
- The bump functions of Theorem 1.2.1 are in `ForMathlib/Topology/MetricSpace/SeparatedBumps.lean`, for any
  pseudometric space.
- The regression lower bound takes responses and noise in any second countable normed space, and has a form
  for any metric measure space (`exists_lipschitzWith_le_lintegral_sq_sub_of_separated`). The cube theorem is a
  corollary.
- `Covariance.lean` has the kernel of a second-moment matrix (`mulVec_eq_zero_iff_of_integral_mul`). The
  trivial subspace theorem uses it, and its private lemma, which partly repeated
  `integral_dotProduct_mul_dotProduct`, is gone.

Kept as it is, and to do:
- The packing theorem is for real-valued regression functions: the cube is its only caller.
- Estimators are deterministic (the thesis's class), and the cube theorem has Gaussian noise.
- To do: `tendsto_zero_of_forall_pos_le_mul_add` (private in `TwoResolventEquivalent.lean`) is generic and could
  move to ForMathlib once it has a second caller.
- Kept: the private integrability lemmas for normalised traces bound different matrices; the shared step is
  Mathlib's `Integrable.of_bound`.

## Duplicate and generalisation findings from the second pass

Done:
- `integral_inner_mul_inner_stdGaussian` already existed; the copy in `LowSNR` was removed.
- The measurability of second moments of posterior means moved from `LowSNR` (private) to `LinearEstimator`
  and now takes arbitrary measurable functions of the signal.
- The channel inequality allows different signal and observation spaces and any `L²` function of the signal.
- `LowSNR`'s private integrability lemma now follows from the channel lemma.
- `integral_condition` in `MultiIndex/Stability.lean` now uses Mathlib's `Measure.comp` integrability lemmas.
- The local Frobenius inner product instance there duplicated Tau Ceti's scoped
  `Matrix.frobeniusInnerProductSpace`; it was removed.

To do:
- Instance search does not find the operator norm on `Matrix →L Matrix` with the Frobenius norm (product
  topology against norm topology, definitionally equal). `Stability.lean` names the instance explicitly.

Found while doing S5:
- Done: the parallel sum lemma `Matrix.PosSemidef.sub_mul_inv_add_mul` is in ForMathlib; the resolvent identity
  uses Mathlib's `Matrix.inv_sub_inv`; the finite-size bound of the deterministic equivalent was extracted as
  `tendsto_resolvent_trace_bound`; Cauchy–Schwarz reuses `integrable_and_integral_abs_le_sqrt`.
- Done: the bound `|tr (A X) / d| ≤ ‖A‖ ‖X‖` is `Matrix.abs_trace_mul_div_card_le` in ForMathlib.

Kept as it is:
- Two resolvents and ridge are stated for real matrices with the sample covariance: the deterministic
  equivalent they rest on is stated so. The common second moment matrix is needed for one `κ`.
- The multi-index map is stated for matrices, not operators on a general inner product space: the second
  moments are entrywise integrals and `TwoPositiveNorm` is matrix based.
- `E[z | y] = 0` is needed for the fixed point to exist, and `α ≥ 0` for the map to preserve overlaps.

## Generalisations and duplicates found after the self-tuned parameter and one step results

To do:
- `tendstoInProbability_ampAdaptiveParameter`: each time has its own finite set of real parameters. Kept: real
  coordinates, since the parameters are empirical averages (no caller needs a general metric space).
- `ae_exists_le_average_inner_condExp_mul_inner`: `F` finite dimensional is used for uniformity in `v`; the
  pointwise convergence holds in any Hilbert space. Move `exists_pos_mul_norm_sq_le` to ForMathlib if a second
  caller appears (compare the compactness arguments in `Stability.lean`).
- `tendsto_measureReal_..._goeAction_*` repeat the long limit expression `ampMemMean σ + Gaussian` in every
  statement. A definition would be a one-expression wrapper, which the conventions forbid; a scoped notation
  shared by the AMP files would shorten all of them.

## Generalisations and duplicates found after the output denoiser and ridge results (to do)

- The output denoiser results are for a scalar `ω`. For `r > 1`: `exists_abs_iteratedDeriv_log_le` needs a vector
  version (partial derivatives), and the heat-equation step needs the `ℝ^r` Gauss–Weierstrass integral. Kept: no
  theorem consumes a matrix `V` yet.
- `exists_lipschitzOnWith_deriv_log_integral_exp_comp_add_gaussianReal` states only the first derivative. The same
  proof gives every order (`∂ₜ ∂ₓⁿ V = ∂ₓⁿ (∂ₓ² V + (∂ₓ V)²)`). Kept: no caller for `n ≥ 2`.
- `ContDiffAt.hasDerivAt_fderiv_apply_snd` is stated on `ℝ × ℝ`; the proof works on `E × F` with two directions.
  Kept: no caller.
- `integral_inner_add_apply_add_apply_stdGaussian` contains `integral_inner_mul_inner_stdGaussian` as the case
  `F = ℝ`. Kept: the latter is the input of the former's proof.
- `integral_order_parameters_ridge_stdGaussian` is finite dimensional; an infinite dimensional `Ω` needs a trace
  class hypothesis and a Gaussian with that covariance. Kept: no caller.
