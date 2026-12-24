# Plan for L5: the upper bound for the spike-Wigner free entropy (Zdeborová, Chapter 8, Section 8.4)

## Status (22 December 2026): L5, L6 and Exercises 8.1, 8.2 (model 1) are done

All work packages P1-P8 are implemented, compile, and are in the blueprint (`thm:inference-zk:spike-upper-bound`,
`spike-limit`, `spike-thresholds`). The route taken differs from the draft below in three ways that are worth
recording: (i) the reference measure of a bin is `ν.restrict S` (no `ProbabilityTheory.cond`); (ii) negative bins are
handled by reflecting the hidden signal and paying the prior mismatch by a Gibbs inequality
(`integral_log_scalarChannelZ_le_of_prior`, `integral_log_scalarChannelZ_neg_le`, `ScalarChannelMismatch.lean`)
instead of by the symmetric case; (iii) the finite-`N` bound has the explicit form `S + λε²/2 + λR⁴/(2N) +
2 log K/(N t) + c t` (`exists_card_integral_log_spikeWignerZ_le`), and `limsup_integral_log_spikeWignerZ_le` follows
with `t = 1/√(N+1)`. L6 (`tendsto_integral_log_spikeWignerZ`) is the squeeze with the lower bound.
Thin wrappers were removed afterwards (see the runner prompt). The 243-line proof was split into helper lemmas
(generic one: `integrable_log_sum_exp_sum_comp`), and the clamp/a.e.-coordinate logic is shared with
`SpikeEndpoints.lean`. **Kept as is, with reasons:** the `SeparableChannel.lean` lemmas stay for probability reference
measures (bins are handled by `separableLogZ_restrict_le`, so no caller needs finite measures);
`gaussianPrior_scalarChannelPosteriorMean` is a direct density computation (the Chapter 7 Gaussian posterior lemma
is in kernel form). The remaining `nlinarith` calls are gone and the main L5 proof is about 50 lines. **Open:** the Wishart
analogue only (optional). **Hypotheses audited against the book:** the prior is bounded (the book needs finite moments;
bounded features are needed for the Gaussian integration by parts), `λ ≥ 0`; no hypothesis assumes a conclusion of
the book (no overlap concentration, no Nishimori input beyond the lower bound).

## Context

`SpikeEndpoints.lean` proves the lower half of the Chapter 8 theorem: for every `N`, `m ≥ 0` and a prior supported
in `[-R, R]`,
`Φ_den(λm) − λm²/4 ≤ (1/N)·E log Z_B`. L5 is the matching upper bound
`limsup_N (1/N)·E log Z_B ≤ sup_{m ≥ 0} [Φ_den(λm) − λm²/4]`, which with the lower bound gives the limit
theorem L6. The book proves L5 by fixing the magnetization `M = x*·x/N` with a `δ`-function and then says "by the
Laplace method (we are a bit sloppy)". This plan replaces both informal steps by finite arguments.
Nothing here needs the Nishimori identity, an ODE, or overlap concentration (those belong to the Lelarge–Miolane /
adaptive-interpolation route, which is much longer and is not recommended).

## The mathematical route (checked on paper, including sign conventions)

Fix the hidden signal `x* ∈ [-R,R]^N` and a bin `S = {x : |x*·x/N − M| ≤ ε}`, with `M ≥ 0` (negative `M` below).
Let `ν_S = ν.restrict S`, a finite nonzero measure when `ν(S) > 0`.
Then `Z_B^S = ∫_S e^{E_B} dν`, and its tilted measure is a probability supported on the bin.

1. **Interpolate with the same angle `θ` as in `SpikeGuerra.lean`, but with reference measure `ν_S` and fixed hidden
   signal `x*`.** The derivative lemma `hasDerivAt_integral_separableLogZ`
   (`SeparableChannel.lean`) takes a finite nonzero measure `ν` and a hidden point `ξ` as independent arguments. Its value is `∑_k a_k a_k' ∫_z (2 u_k(ξ)⟨u_k⟩ − ⟨u_k⟩²)` (no Nishimori yet).
2. **Pointwise bound on the derivative** (for every noise `z`, with `⟨·⟩` the posterior of `ν_S`, `m = M`).
   With `Q = x^{(1)}·x^{(2)}` two replicas and `q̂ = Q/N`:
   `(λ/N)∑_{i≤j}(2x*_ix*_j⟨x_ix_j⟩ − ⟨x_ix_j⟩²) − λM∑_i(2x*_i⟨x_i⟩ − ⟨x_i⟩²)`
   `= λN[⟨(q_*−M)²⟩ − M² + M⟨q̂⟩ − ½⟨q̂²⟩] + (diagonal terms ≤ λR⁴)`,
   where `q_* = x*·x/N` is the planted overlap. The replica contribution is
   `M²/2 − ½⟨(q̂−M)²⟩ ≤ M²/2`, and the bin gives `⟨(q_*−M)²⟩ ≤ ε²`.
   This gives `−λNM²/2 + λNε² + λR⁴`. The second moment of the planted overlap is needed even if its mean is exactly `M`.
3. **Monotonicity.** Subtract half of this derivative coefficient times `sin²θ` from the
   expected log-partition function and apply `antitoneOn_of_deriv_nonpos`. Therefore
   `E_ξ log Z_B^S ≤ E_ω log Z_A(x*) − λNM²/4 + λNε²/2 + λR⁴/2`.
   Compare the restricted and full scalar integrals by monotonicity. If `ν(S) = 0`, the bin contributes zero to the partition sum.
4. **The scalar endpoint at fixed `x*`.** `E_ω log Z_A(x*) = ∑_i φ_{λM}(x*_i)` with
   `φ_s(a) = E_z log ∫ e^{√s z x + s a x − s x²/2} dμ`; this is the coordinate computation already in
   `SpikeModel.lean` (`log_spikeScalarZ_eq_sum`, `measurePreserving_spikeScalar_coord`) before integrating over
   `x*`. Averaging over `x* ~ μ^N` gives `N Φ_den(λM)` for positive bins.
5. **Sum over bins.** `[−R², R²]` is covered by at most `K = 1 + 2⌈R²/ε⌉` bins, so `Z_B ≤ ∑_b Z_B^{S_b}` and
   `log Z_B ≤ log ∑_b exp(Y_b + m_b)` with `Y_b = log Z_b − E_ξ log Z_b` and `m_b = E_ξ log Z_b`.
6. **Maximal inequality instead of the Laplace method.** Conditionally on `x*`, `log Z_b` is a
   `log ∫ exp(Gaussian process)` of the pair noises `ξ`, hence `Y_b` is sub-Gaussian with parameter `v = O(λR⁴N)`:
   `hasSubgaussianMGF_log_integral_exp` (`Moments/GaussianLogIntegralExpConcentration.lean`). Then
   `integral_log_sum_exp_le_of_hasSubgaussianMGF` (`Moments/GaussianLogSumExpConcentration.lean`) gives
   `E_ξ log ∑_b e^{Y_b} ≤ log K/t + v t/2`; take `t = 1/√N`: error `O(√N)`, i.e. `O(1/√N)` per site.
   So `E log Z_B ≤ E_{x*} max_b m_b(x*) + O(√N·log K)`.
7. **Second maximal step in `x*`.** `m_b(x*) ≤ ∑_i φ_{λM_b}(x*_i) − λNM_b²/4 + errors`. The maximum over `b` of
   these empirical means of the i.i.d. bounded variables `φ(x*_i)` is handled by the same two lemmas
   (Mathlib `HasSubgaussianMGF` for bounded variables, `HasSubgaussianMGF.sum_of_iIndepFun`), again `O(√N log K)`.
   Result: `(1/N) E log Z_B ≤ max_b [Φ_den(λM_b) − λM_b²/4] + c ε + O(log K/√N) + O(1/N)`.
8. **Negative bins.** Hold the candidate and its prior fixed and replace the hidden point by
   `−x*`. This preserves the matrix observation and changes the overlap sign. The scalar endpoint
   now evaluates the likelihood ratio of the output law for `μ` under the output law for
   `μ⁻ = map Neg.neg μ`. For scalar output laws `P_s` from `μ`, `P_s⁻` from `μ⁻`, and standard
   Gaussian law `γ`, its mean is
   `∫ log(dP_s/dγ) dP_s⁻ = KL(P_s⁻ || γ) − KL(P_s⁻ || P_s) ≤ Φ_den(μ, s)`.
   The last step uses Gaussian reflection invariance. Integrability of both log partition factors
   follows from bounded support. The two concentration steps must use the resulting mismatched
   scalar function for negative bins. Joint reflection preserves the sign of the overlap.
9. **Limit.** Let `N → ∞`, then `ε → 0`; the grid values `M_b ∈ [0, R²]` are among the allowed `m`, so
   `limsup ≤ sup_{m ∈ [0,R²]} [Φ_den(λm) − λm²/4]`. No continuity in `m` is needed.

Why this route and not the others: the book's `δ`-function and Laplace step are replaced by a finite union over bins
plus an off-the-shelf maximal inequality for sub-Gaussian variables; the Nishimori identity, the `m(t)` ODE of adaptive
interpolation, and overlap concentration (perturbation by a vanishing side channel) are all avoided.

## Implementation status

*Update, 22 December 2026:* P1–P8 are done. The limit theorem is `tendsto_integral_log_spikeWignerZ`
(`SpikePhaseTransition.lean`), for a prior with bounded support. The text below was written during the work and
describes P4–P8 as they stood then.

P1–P3 are implemented. `hasDerivAt_integral_separableLogZ_spikeStrength` and the matched
derivative share the angular pair/site sum calculation. `spike_derivative_integrand_le`
keeps the planted coordinates independent of the reference measure. The generic mass-centered
estimate is `MeasureTheory.abs_log_integral_exp_sub_log_measureReal_le`. The finite nonzero
measure hypothesis is needed to interpret the log partition and ensure the posterior
has mass one.

The interpolation part of P4 is proved as
`ProbabilityTheory.integral_separableLogZ_spikeStrength_pi_div_two_le` in
`SpikeUpperBound.lean`, with blueprint node `prop:inference-zk:spike-fixed-overlap`.
It applies to any finite nonzero reference measure carried by the bin. It gives the
unnormalized error `λNε²/2 + λR⁴/2`. The endpoint comparison uses
`Real.sub_le_half_of_deriv_le`, and the lower-bound file now uses its counterpart
`Real.neg_half_le_sub_of_le_deriv`. These apply with arbitrary real derivative coefficients,
including the negative coefficient at zero bin radius. P4 still needs the identification
with the scalar product endpoint and monotonicity under replacing the restricted measure
by the full product prior.
For the monotonicity step, use Mathlib's `integral_mono_measure` with
`Measure.restrict_le_self`, followed by `Real.log_le_log` and the existing
`integral_exp_pos_of_ae_le`. This also works for any dominated nonzero reference measure
with integrable exponential energy. The Octo and Lean Explore searches for monotonicity
under restriction found no direct partition theorem in the pinned sources.

The fixed-signal endpoint identities are now in `SeparableChannelEndpoints.lean`. The
zero-strength identities integrate out the unused block for any common probability noise law.
`separableLogZ_congr_ae` handles replacing clamped features by the original features when
they agree at the hidden signal and almost everywhere under the reference measure. The
signal-averaged free entropy uses the same proofs.

P5 has reusable concentration and summation bounds. `hasSubgaussianMGF_log_integral_exp_add` applies to a
Gaussian process with a uniform second-moment bound and any deterministic bias whose
exponential is integrable against the nonzero reference measure. The finite measure used by
the concentration theorem is derived from this density, so the original measure need not be
finite. `hasSubgaussianMGF_log_integral_exp_gaussianSignalEnergy` gives the bound for
an arbitrary measurable signal with finitely many coordinates and a uniform squared-norm
bound. Completing the square gives the integrable bias for every deterministic observation.
`integral_log_sum_exp_le_of_hasSubgaussianMGF_sub_integral` converts the centered
concentration bounds into a log-sum-exp estimate using a common bound on the bin means.
Applying these results to the Wigner field and assembling the positive-mass bins is open,
as are P6–P8.

## Work packages (each is a separate compiled file; keep the library building after each)

- **P1 (done, in `SpikeGuerra.lean`).**
  The fixed-`ξ` analogue of `hasDerivAt_spikeFreeEntropy`: `HasDerivAt (θ ↦ ∫ z, separableLogZ ν (spikeStrength lam m θ)
  (spikeFeature v) ξ z) (…) θ` for arbitrary `ξ` and probability `ν`, from `hasDerivAt_integral_separableLogZ`.
  Reuse the algebra of `hasDerivAt_spikeFreeEntropy` (the `e1`, `e2`, `s1`, `s2` rewriting); factor that algebra into a
  shared lemma used by both files instead of copying it.
- **P2 (done, in `SpikeGuerra.lean`).** The inequality of step 2 as a lemma about any probability
  measure `T` (the posterior), bounded `v`, and a constraint `|⟨x*·x⟩/N − M| ≤ ε`: generalise
  `neg_div_two_le_sum_symPairs_sq_integral_sub` (`SpikeGuerra.lean`) to the version with the `x*` terms.
  Uses `two_mul_sum_symPairs_eq` (`SpikeModel.lean`) for the diagonal remainder.
- **P3 (finite nonzero reference measures supported).** Use the finite measure `ν.restrict S` as reference measure (see the Octo
  findings): its Gibbs measure is a probability measure carried by `S` by existing lemmas; generalise the
  `SeparableChannel.lean` lemmas to finite nonzero reference measures.
- **P4 one bin.** Combine P1–P3 with `antitoneOn_of_deriv_nonpos` to get the per-bin inequality of step 3, stated
  for fixed `x*`: `E_ξ log Z_B^S(x*, ξ) ≤ ∑_i φ_{λM}(x*_i) − λNM²/4 + Nλcε + 2λR⁴`.
  Clamp the features exactly as in `scalarChannelFreeEntropy_sub_le_integral_log_spikeWignerZ` and use
  `separableFreeEntropy_congr_ae`-style a.e. replacement at fixed `ξ`.
- **P5 concentration and the sum over bins.** Steps 5–7. A generic lemma (put it in `ForMathlib`, model-independent):
  for bounded features, `x ↦ log ∫ exp(∑_p c ξ_p u_p(x) + d(x)) dν_S` has sub-Gaussian fluctuations in the standard
  Gaussian `ξ` with parameter depending only on the bounds; then `E log ∑_b Z_b ≤ max_b E log Z_b + log K/t + v t/2` with `v` the sub-Gaussian parameter.
- **P6 reflection (step 8).** Reflect the hidden signal, keeping the candidate prior fixed. Bound the mismatched
  scalar likelihood using the relative entropy of the two output laws.
- **P7 assembly (L5 theorem) and L6.** `limsup_{N} (1/N) E log Z_B ≤ sup_{m ∈ [0,R²]}[…]` and, with
  `scalarChannelFreeEntropy_sub_le_integral_log_spikeWignerZ`, the limit theorem
  `Tendsto (N ↦ (1/N) E log Z_B) atTop (𝓝 (sup_m [Φ_den(λm) − λm²/4]))` for `ι = Fin (N+1)`; then stationarity
  `m = E x² − MMSE(λm)` (from `hasDerivAt_scalarChannelFreeEntropy`) and Exercise 8.1 (a, b) for the Gaussian prior.
  The Gaussian prior is unbounded, so Exercise 8.1 is stated for the scalar channel only (exact formulas), not through
  the bounded-prior theorem; record this in the comparison remark.
- **P8 blueprint and verification (L8).** Nodes for L5 and L6 in `inference_zdeborova.tex`, updated comparison remark
  (bounded prior; the book's `δ`-function and Laplace step replaced by bins and a sub-Gaussian maximal inequality;
  the explicit finite-`N` error), `lean_decls`, `xelatex`, build, lint, `checkdecls`, `mk_all --check`, both blueprint
  scripts. Report with Q1–Q5 lines and the Octo queries; `VerifyRepository` is not available.

## Reuse and refactoring while doing this (the standing rule)

- Search Octo (`["repo:anhhuyalex/LML"]`) and Tau Ceti before each lemma; known candidates: `ProbabilityTheory.cond`
  lemmas, `integrable_of_measurable_bound`, `integral_log_sum_exp_le_of_hasSubgaussianMGF`,
  `hasSubgaussianMGF_log_integral_exp`, Mathlib's Hoeffding lemma and `HasSubgaussianMGF.sum_of_iIndepFun`.
- The per-bin and the Guerra-lower-bound derivative computations share all their algebra: extract one lemma
  parametrised by "the `x*`-terms" rather than a second copy (P1 above).
- Generality: the maximal-inequality lemma of P5 and the fixed-signal derivative of P1 do not mention spikes
  (arbitrary finite family of bounded features); the Wishart spike follows by choosing other features.
  Record in the plan what is kept spike-specific and why.
- Hypotheses to audit against the book: the prior is bounded (book: finite moments), `λ ≥ 0`; no hypothesis may
  assume what the book derives (e.g. overlap concentration or a limit).

## Octo duplicate/generalisation findings (to do; added after searches on 2026-12-21)

Queries: expected log-sum-exp of sub-Gaussian variables; conditioned / restricted tilted measures; log partition
function over a partition of the range into bins.
- **P3 simplifies: use `ν.restrict S`, not `cond`.** `MeasureTheory.Measure.cond_tilted` (`MeasureTheory/Measure/TiltedCond.lean`),
  `isProbabilityMeasure_tilted_restrict` and `ae_mem_of_tilted_restrict` (`Probability/Moments/LogConcave/Concentration.lean`)
  and `isProbabilityMeasure_tilted_of_ae_le` (`MeasureTheory/Integral/Tilted/BoundedTilted.lean`, any finite nonzero base
  measure) already say that the Gibbs measure of `ν.restrict S` is a probability measure carried by `S`. Taking the
  reference measure `ν.restrict S` (finite, not normalised) makes the factor `ν(S)` part of `Z` automatically, so the
  cancellation of step 3 is free and no `ProbabilityTheory.cond` lemma is needed. To-do: **generalise the
  `SeparableChannel.lean` lemmas from `[IsProbabilityMeasure ν]` to `[IsFiniteMeasure ν] [NeZero ν]`** (the bounds
  then carry `|log ν(univ)|`, cf. `MeasureTheory.abs_log_partition_le` in `Gibbs/LogPartition.lean`); this is also a
  generalisation of the existing theorems that the Chapter 8 lower bound does not need but L5 does.
- **P5 needs no new maximal inequality.** `hasSubgaussianMGF_log_integral_exp` (Gaussian process, integral over a
  measure) and `hasSubgaussianMGF_log_sum_exp` (finite) give the sub-Gaussian `Y_b`; `integral_log_sum_exp_le_of_hasSubgaussianMGF`
  (`Moments/GaussianLogSumExpConcentration.lean`) gives the bound over the bins. Use these; do not write another.
  For the second maximal step (empirical means of `φ(x*_i)`) use the same lemma with Mathlib's
  `HasSubgaussianMGF` for bounded variables and `HasSubgaussianMGF.sum_of_iIndepFun`.
- **Bins and a single log-partition function.** `log_sum_exp_comp_mem_Icc` (`Analysis/SpecialFunctions/LogSumExp.lean`)
  is the finite-sum version of "log of a sum over levels is the largest level up to log of the number of levels";
  check whether a version for an integral over a measurable partition (`∫ = ∑_b ∫_{S_b}`) exists in `Gibbs/` before
  proving the covering step by hand (`MeasureTheory.integral_finset_biUnion` is the Mathlib route).
- **Duplicated `have` blocks to remove while writing P1/P2:** the algebra `e1, e2, s1, s2` in
  `hasDerivAt_spikeFreeEntropy` (`SpikeGuerra.lean`) will be needed again for the fixed-signal derivative: extract it
  once. The two-replica overlap inequality should be stated for an arbitrary probability measure `T` once and used by
  both the Nishimori form (lower bound) and the constrained form (upper bound).
- **Generalisations to record or do:** (1) the fixed-signal derivative and the bin argument are about two families of
  features, not spikes: state them for `SymPairs ι ⊕ ι` replaced by an arbitrary finite index `K` with a "pair/site"
  structure only where `two_mul_sum_symPairs_eq` is used, so that the Wishart spike (rectangular pairs `ι₁ × ι₂`)
  reuses the proof; (2) the clamping to `[-R, R]` is a general "bounded a.e. features" device
  (`separableFreeEntropy_congr_ae`): keep it in one lemma, not re-done per bin; (3) the reflection `(x, x*) ↦ (−x, −x*)`
  is a special case of a change of variables by a measure-preserving map of the prior; state it that way.

## Risks and fallbacks

- **Conditional measure plumbing (P3)** is the most likely source of friction: the bin depends on `x*`, so measurability
  of `(x*, x) ↦ 1_S` and of `x* ↦ log Z_b` must be shown. Fallback: replace the indicator by a Lipschitz cutoff
  (smooth bin), which keeps everything measurable and the derivative argument unchanged up to a constant.
- **Sub-Gaussian parameter** (P5): needs `∫ g² ≤ v` uniformly in the bin measure; this is a bounded-feature estimate,
  not delicate. If `hasSubgaussianMGF_log_integral_exp` does not apply directly because the process has a
  deterministic part, absorb the bias into the finite measure via the exponential density. The bias depends on the candidate, so shifting the log-partition by a constant does not account for it.
- **Size.** Expect about 800–1200 lines across P1–P7; P4 and P5 are the heaviest. Keep each file under 1000 lines and
  each proof under 50 lines.

## Verification

After each package: `lake build <module>`, then at the end the full `lake build`, `lake lint`,
`lake exe checkdecls blueprint/lean_decls`, `lake exe mk_all --check`, `python3 scripts/check_blueprint_decls.py
--no-lake`, `python3 scripts/check_blueprint_uses.py`, and the blueprint `xelatex` build. Sanity check on paper for a
point mass prior: both bounds give `λ/4·(1 + O(1/N))`, matching `F = λ(N+1)/4N`.

## Review of the commits `7e3ddc0d..d5abb796` against this plan (2026-12-21, night)

**Verdict: the commits follow the plan, and in two places improve it.** Checked on the tree at `d5abb796`: full
`lake build` (16587 jobs), `lake lint`, `checkdecls`, `mk_all --check`, both blueprint scripts pass; no `sorry`, no
`set_option`, no `nlinarith`, no over-long lines (the two reported are import lines).

*Done and conforming.* P1/P2 (`SpikeGuerra.lean`, fixed-signal derivative and the constrained overlap inequality);
P3 (reference measures generalised to `[IsFiniteMeasure] [NeZero]`, `ν.restrict S` route as recommended; the explicit
`[IsProbabilityMeasure ν]` is kept only where the ξ-integrated bound and Nishimori need it, which is correct);
the interpolation half of P4 (`SpikeUpperBound.lean`:
`integral_separableLogZ_spikeStrength_pi_div_two_le`, reusing `sub_le_half_of_deriv_le` from `SinCosEndpoint.lean` instead
of a second monotonicity argument); the drop-out/`congr_ae` lemmas moved to the model-independent file
`SeparableChannelEndpoints.lean`; P5's reusable pieces (`SignalConcentration.lean`,
`SubGaussian/LogSumExp.lean`: `integral_log_sum_exp_le_of_hasSubgaussianMGF_sub_integral`).
*Improvements over the plan.* (1) The bin error is `λNε²/2`, not `O(λNε)`: with `M' = ⟨x*·x⟩/N`, `M'² − 2MM' = (M'−M)² − M²`.
(2) The bin hypothesis is stated as `∀ᵐ x ∂T, |∑ v ξ_i v x_i − N m| ≤ N ε`, directly on the reference measure, so no
separate support lemma is needed.

*Feedback for the implementer.*
1. *(Done: the integrability facts are now the private lemma `integrable_spike_derivative_term`.)* `integral_spike_derivative_integrand_le` (`SpikeUpperBound.lean`) was 51 lines; split off the integrability facts
   `hi, hleft, hright` into one lemma (they are the same three facts as in `neg_le_spike_derivative_value`).
2. The two proofs `hasDerivAt_integral_separableLogZ` (53) and `hasDerivAt_integral_integral_separableLogZ` (57) in
   `SeparableChannel.lean` *(done: helpers `abs_two_mul_mul_le_of_abs_le`, `abs_integral_separableLogZ_le`)* were over 50 lines.
3. *(`Gaussian/Interpolation/Covariance.lean` done: it now calls `Real.neg_half_le_sub_of_le_deriv` with `K = 0` for the sign-only case.)* *(`Moments/GaussianLogSumExpConcentration.lean` done too, also removing an `nlinarith`.)* Old text: the argument was written out in
   `GaussianLogSumExpConcentration.lean:535`; it should call
   `sub_le_half_of_deriv_le` / `neg_half_le_sub_of_le_deriv` (`SinCosEndpoint.lean`). Check the other callers of the
   pattern (`SKReplicaSymmetricBound.lean:197`, `Gibbs/Gaussian/FreeEnergyComparison.lean:108` already do).
4. `SpikeUpperBound.lean` is specific to `SymPairs ι ⊕ ι`; the Wishart spike needs the same bound with rectangular
   pairs. Record in the file docstring that only `two_mul_sum_symPairs_eq` is symmetric-specific.

*Generality and hypotheses audit.* `T` is an arbitrary finite nonzero measure on any measurable space; `v` arbitrary bounded
measurable; hypotheses: `0 ≤ λ`, `0 ≤ m`, `[Nonempty ι]` (numeric constants `√(λ/N)`, `√(λ m)`), `0 ≤ R`: all appear in
the book's setting. The bin constraint is the book's fixed-magnetization constraint. No hypothesis assumes a
conclusion of the book (no overlap concentration, no Nishimori in the upper bound). The bounded prior (book: finite
moments) is the known, recorded deviation.

*Deviation to check.* P6 was changed in the plan from the reflection `(x, x*) ↦ (−x, −x*)` to "reflect the hidden signal,
keep the candidate prior fixed, bound the mismatched scalar likelihood by a relative entropy". The mismatched problem
has extra terms; before building on it, write the one-line inequality that replaces `Φ_den(μ⁻, s) = Φ_den(μ, s)`
and say in the plan why it is not simply the symmetric case (the reflection route needs only a change of variables).

*P4 done (this session):* `SpikeBin.lean` proves `integral_separableLogZ_spike_restrict_le`: at a fixed hidden signal
`x₀ ∈ [-R,R]^N` and a measurable bin `S` of positive mass with `|∑ x₀ᵢ xᵢ − N m| ≤ N ε` on `S`,
`E_z log Z_B^S ≤ ∑_i φ_{λm}(x₀ᵢ) − λNm²/4 + λNε²/2 + λR⁴/2`, with `φ_s(a) = E_ω log scalarChannelZ μ s (√s a + ω)`.
Its ingredients (all new, all generic): `separableLogZ_restrict_le`/`integral_separableLogZ_restrict_le`
(restricting the reference measure decreases the log-partition function), `integrable_separableLogZ`,
`abs_separableEnergy_le`, `integral_separableLogZ_site_eq_sum`, `integrable_log_scalarChannelZ_gaussian`, and
`integral_sum_integral_log_scalarChannelZ_eq` (`∫ ∑_i φ(x*_i) = N Φ_den(s)`). The truncation `v` is any measurable
map fixing the cube, not only the clamp.

*Still open (L5):* P5 assembly over the bins (log-sum-exp over `K` bins, then the second maximal step for
`x ↦ ∑_i φ_{λM_b}(x_i)` with Mathlib sub-Gaussian sums, then pass from `E max` to the bin value); P6 (negative bins);
P7 (the limsup bound, then L6); P8.

### Octo findings of 2026-12-22 (while writing `ScalarChannelMismatch.lean` and the bin assembly)

Queries: Gibbs inequality via Jensen for the logarithm; finite measurable partitions of an interval into bins
of small radius; coordinate integrals under a product Gaussian.
- **Duplicate to unify (to do):** `integral_log_scalarChannelZ_le_of_prior` (mismatched prior is worse than the true
  prior) is the scalar case of a statement for any Gaussian channel with a vector hidden signal
  (`Channel.lean`, `gaussianChannelZ` on `EuclideanSpace ℝ ι`); state it there once (Jensen for the logarithm,
  `JensenLog.lean`, plus the Gaussian average of the likelihood ratio being one) and derive the scalar case.
  Related existing statements: `InformationTheory.integral_sub_integral_llr_le_log_integral_exp`
  (`GibbsVariational.lean`) and `integral_log_integral_comp_le` (`LogAverageTruncation.lean`); neither gives the
  mismatched-prior inequality directly, but the proof there of "`𝔼 log (average) ≤ log K`" is the same Jensen step.
- **Bins: do not rebuild a grid by hand.** `MeasureTheory.exists_partition_edist_le_of_totallyBounded`
  (`TransportCostEmpiricalLLN.lean`) gives, for a totally bounded space and `δ > 0`, finitely many measurable pairwise
  disjoint pieces covering the space, each within `δ` of its center; `sum_restrict_partition`
  (`TransportCostPartition.lean`) says `∑ i, μ.restrict (P i) = μ`. Apply them to the compact `Icc (-R²) (R²)` and pull
  the pieces back by the (clamped) overlap `x ↦ (∑ x₀ᵢ xᵢ)/N`; the number of pieces depends only on `ε`, which is all the
  `N → ∞` then `ε → 0` limit needs. This replaces a `Nat.floor` grid and the a.e. cover by an exact partition.
  `Measure.le_sum_restrict_of_ae_mem` (new, `SeparableChannelCover.lean`) is then only needed for the a.e. cube.
- **Coordinate integrals:** `measurePreserving_eval` / `integral_comp_of_aestronglyMeasurable` are the right tools
  (used in `SpikeEndpoints.lean`); `NTK.integral_gaussianRowMeasure_eq_integral_stdGaussian` is the
  `EuclideanSpace` form and is not needed here.
- **Generalization to record:** the reflection `scalarChannelFreeEntropy_map_neg` and
  `integral_log_scalarChannelZ_neg_le` are about `x ↦ -x`; the same proofs work for any measure-preserving involution of
  the Gaussian noise composed with a symmetry of the energy, but there is no second caller, so they stay scalar.

## Audit of the last 10 commits (`171b6df7..0ae87be4`, 2026-12-22)

*Conformance with this plan.* P1-P8 were implemented in the planned order. Two deliberate deviations are
recorded above (reference measure `ν.restrict S`; reflection with a Gibbs mismatch bound instead of the symmetric
case). `d5abb796`, `679adc89` and `2d10e5f2` follow P1-P2 and P5; `3504bb0b` is P6; `1c3db300` and `0ae87be4` are
P4, P5, P7 and L6. The refactor commits (`171b6df7`, `3cf05871`, `5590275d`) did what the plan asked
(`IsFiniteMeasure` log-partition estimates, shared integrability lemmas, `sub_le_half_of_deriv_le`).

*Generality.* The channel lemmas (`SeparableChannel*.lean`, `SignalChannel.lean`, `SignalConcentration.lean`,
`HoeffdingLogSumExp.lean`) are stated for an arbitrary measurable space, finite feature family and bounded
features; only `SpikeModel/SpikeGuerra/SpikeBins/SpikeUpperBoundLimit/SpikePhaseTransition` are spike-specific.
Kept specific, with reason: the Gibbs mismatch inequality is for the scalar channel only (no vector caller); the
Rademacher section uses `ℛ` on `ℝ` rather than `ℤˣ` because the scalar channel is real-valued.

*Hypotheses against the book.* The Lean theorems assume: a bounded prior `|x| ≤ R` a.e. (the book needs finite
moments; the present proof uses boundedness for Gaussian integration by parts and for Hoeffding, recorded in the
comparison remarks), `λ ≥ 0`, `N ≥ 1`, and, for the bound, a real `S` dominating `Φ_den(λ m) - λ m²/4` on `[0, R²]` (an
input, not the conclusion: the limit theorem instantiates it with the maximum). Nothing assumes a quantity the
book derives (no overlap concentration, no Nishimori input beyond the lower bound, no limit).

*Duplicated `have` blocks.* Found and removed: the clamp/a.e.-coordinate block (now `measurable_clamp_coord`,
`abs_clamp_le`, `clamp_eq_of_abs_le`, `Measure.ae_forall_pi_of_ae`), the integrability bounds in the VectorSpins
files and `Channel.lean` (`integrable_of_measurable_bound`), and the repeated `tanh² < 1` arguments
(`tanh_sq_lt_one`). Recorded, not done: see item 3 of the runner prompt.

*Tau Ceti conventions.* New generic lemmas were added to `docs/TauCeti_improvement_candidates.md`. `origin/main`
(`adae3601`) only changes the SubVerso pin and the build script, so no Mathlib or Tau Ceti pin changed (G30 holds).
