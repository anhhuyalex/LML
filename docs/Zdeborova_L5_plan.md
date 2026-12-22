# Plan for L5: the upper bound for the spike-Wigner free entropy (Zdeborová, Chapter 8, Section 8.4)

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
Let `ν_S = ν(· | S)` (Mathlib `ProbabilityTheory.cond`, a probability measure when `ν(S) > 0`) and
`Z_B^S = ∫_S e^{E_B} dν = ν(S) · ∫ e^{E_B} dν_S`.

1. **Interpolate with the same angle `θ` as in `SpikeGuerra.lean`, but with reference measure `ν_S` and fixed hidden
   signal `x*`.** The derivative lemma already has this shape: `hasDerivAt_integral_separableLogZ`
   (`SeparableChannel.lean`) takes an arbitrary probability measure `ν` and an arbitrary hidden point `ξ` as two
   independent arguments. Its value is `∑_k a_k a_k' ∫_z (2 u_k(ξ)⟨u_k⟩ − ⟨u_k⟩²)` (no Nishimori yet).
2. **Pointwise bound on the derivative** (for every noise `z`, with `⟨·⟩` the posterior of `ν_S`, `m = M`).
   With `Q = x^{(1)}·x^{(2)}` two replicas and `q̂ = Q/N`:
   `(λ/N)∑_{i≤j}(2x*_ix*_j⟨x_ix_j⟩ − ⟨x_ix_j⟩²) − λM∑_i(2x*_i⟨x_i⟩ − ⟨x_i⟩²)`
   `= λN[(M' )² − 2MM' + M⟨q̂⟩ − ½⟨q̂²⟩] + (diagonal terms ≤ 2λR⁴)`, where `M' = ⟨x*·x⟩/N ∈ [M−ε, M+ε]`
   because the posterior lives on `S`. Since `M⟨q̂⟩ − ½⟨q̂²⟩ = M²/2 − ½⟨(q̂−M)²⟩ ≤ M²/2`, the bracket is
   `≤ λN(−M²/2 + c·ε) + 2λR⁴`. This is exactly the reflection of the lower bound, but now the `x*`-terms are
   evaluated by the constraint instead of the Nishimori identity, and the replica term has the favourable sign.
   Reuse `sum_sum_sq_integral_mul_sub_nonneg` (`TwoReplicaOverlap.lean`) for `⟨(q̂−M)²⟩ ≥ 0`.
3. **Monotonicity.** `θ ↦ F(θ) + (λNM²/4)(1 − c ε') sin²θ` is non-increasing on `[0, π/2]` (mirror of the
   `monotoneOn_of_deriv_nonneg` argument in `separableFreeEntropy_spike_zero_sub_le`, using
   `antitoneOn_of_deriv_nonpos`). Hence
   `E_ξ log Z_B^S ≤ E_ω log Z_A(x*) − λNM²/4 + Nλ c ε + 2λR⁴`.
   The factor `ν(S)` cancels exactly: `log Z_B^S = log ν(S) + F_B^{S}` and `∫e^{E_A}dν_S ≤ ν(S)⁻¹ Z_A`.
   No lower bound on `ν(S)` is needed (it enters with the good sign). If `ν(S) = 0`, `Z_B^S = 0` and the bin is
   dropped from the sum.
4. **The scalar endpoint at fixed `x*`.** `E_ω log Z_A(x*) = ∑_i φ_{λM}(x*_i)` with
   `φ_s(a) = E_z log ∫ e^{√s z x + s a x − s x²/2} dμ`; this is the coordinate computation already in
   `SpikeModel.lean` (`log_spikeScalarZ_eq_sum`, `measurePreserving_spikeScalar_coord`) before integrating over
   `x*`. Averaging over `x* ~ μ^N` gives `N Φ_den(λM)`.
5. **Sum over bins.** `[−R², R²]` is covered by `K = ⌈R²/ε⌉` bins, so `Z_B ≤ ∑_b Z_B^{S_b}` and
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
8. **Negative bins.** For `M_b < 0` use the joint reflection `(x, x*) ↦ (−x, −x*)`: the pair features `x_ix_j` are
   even, `Z_B^{S}(μ, x*, ξ) = Z_B^{−S}(μ⁻, −x*, ξ)`, the law of `−x*` is `(μ⁻)^N`, and
   `Φ_den(μ⁻, s) = Φ_den(μ, s)` (change of variables `y ↦ −y`, the Gaussian noise is symmetric). So run steps 1–7
   for `μ⁻` on bins with `M ≥ 0`. Bins straddling `0` use `m = 0`.
9. **Limit.** Let `N → ∞`, then `ε → 0`; the grid values `M_b ∈ [0, R²]` are among the allowed `m`, so
   `limsup ≤ sup_{m ∈ [0,R²]} [Φ_den(λm) − λm²/4]`. No continuity in `m` is needed.

Why this route and not the others: the book's `δ`-function and Laplace step are replaced by a finite union over bins
plus an off-the-shelf maximal inequality for sub-Gaussian variables; the Nishimori identity, the `m(t)` ODE of adaptive
interpolation, and overlap concentration (perturbation by a vanishing side channel) are all avoided.

## Work packages (each is a separate compiled file; keep the library building after each)

- **P1 `ForMathlib/Probability/Distributions/Gaussian/SpikeFixedSignal.lean` (fixed-signal Guerra derivative).**
  The fixed-`ξ` analogue of `hasDerivAt_spikeFreeEntropy`: `HasDerivAt (θ ↦ ∫ z, separableLogZ ν (spikeStrength lam m θ)
  (spikeFeature v) ξ z) (…) θ` for arbitrary `ξ` and probability `ν`, from `hasDerivAt_integral_separableLogZ`.
  Reuse the algebra of `hasDerivAt_spikeFreeEntropy` (the `e1`, `e2`, `s1`, `s2` rewriting); factor that algebra into a
  shared lemma used by both files instead of copying it.
- **P2 `…/SpikeUpperBound.lean`, pointwise bound.** The inequality of step 2 as a lemma about any probability
  measure `T` (the posterior), bounded `v`, and a constraint `|⟨x*·x⟩/N − M| ≤ ε`: generalise
  `neg_div_two_le_sum_symPairs_sq_integral_sub` (`SpikeGuerra.lean`) to the version with the `x*` terms.
  Uses `two_mul_sum_symPairs_eq` (`SpikeModel.lean`) for the diagonal remainder.
- **P3 constrained reference measure.** Use the finite measure `ν.restrict S` as reference measure (see the Octo
  findings): its Gibbs measure is a probability measure carried by `S` by existing lemmas; generalise the
  `SeparableChannel.lean` lemmas to finite nonzero reference measures.
- **P4 one bin.** Combine P1–P3 with `antitoneOn_of_deriv_nonpos` to get the per-bin inequality of step 3, stated
  for fixed `x*`: `E_ξ log Z_B^S(x*, ξ) ≤ ∑_i φ_{λM}(x*_i) − λNM²/4 + Nλcε + 2λR⁴`.
  Clamp the features exactly as in `scalarChannelFreeEntropy_sub_le_integral_log_spikeWignerZ` and use
  `separableFreeEntropy_congr_ae`-style a.e. replacement at fixed `ξ`.
- **P5 concentration and the sum over bins.** Steps 5–7. A generic lemma (put it in `ForMathlib`, model-independent):
  for bounded features, `x ↦ log ∫ exp(∑_p c ξ_p u_p(x) + d(x)) dν_S` has sub-Gaussian fluctuations in the standard
  Gaussian `ξ` with parameter depending only on the bounds; then `E log ∑_b Z_b ≤ max_b E log Z_b + log K/t + v t/2`.
- **P6 reflection (step 8).** `Z_B` invariance under `(x, x*) ↦ (−x, −x*)`, the reflected prior, and
  `scalarChannelFreeEntropy μ⁻ s = scalarChannelFreeEntropy μ s`.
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
  and `isProbabilityMeasure_tilted_of_ae_le` (`MeasureTheory/Integral/BoundedTilted.lean`, any finite nonzero base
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
  deterministic part, shift by the constant (a constant shift does not change the centred variable).
- **Size.** Expect about 800–1200 lines across P1–P7; P4 and P5 are the heaviest. Keep each file under 1000 lines and
  each proof under 50 lines.

## Verification

After each package: `lake build <module>`, then at the end the full `lake build`, `lake lint`,
`lake exe checkdecls blueprint/lean_decls`, `lake exe mk_all --check`, `python3 scripts/check_blueprint_decls.py
--no-lake`, `python3 scripts/check_blueprint_uses.py`, and the blueprint `xelatex` build. Sanity check on paper for a
point mass prior: both bounds give `λ/4·(1 + O(1/N))`, matching `F = λ(N+1)/4N`.
