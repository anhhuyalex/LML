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

- §2.2: in the underparametrised regime `Υ = p/n`, not `n/p`.
- (2.25): the bias has `⟨θ, (Σ+ν)⁻² θ⟩` as in (2.23), not `⟨θ, Σ (Σ+ν)⁻² θ⟩`.
- (2.87): `v = Tr{Ω (λ + v̂ Ω)⁻¹}`, not the square.
- §2.3: the penalty scaling must be `λ = Θ(n^{-(ℓ-1)})`, as in (2.55), not `Θ(n^{-ℓ-1})`.
- (2.53): `q̂ = q⋆ ∨ 1/(α+1)` fails for `r > 1/2`.
- (2.59): holds for `1/2 ≤ r ≤ 1` only; the difference vanishes at `r = 1`.
- Theorems 2.3.1, 2.3.2: at `r = 1` (and `r = 1/2` for random features) the bias has a logarithm.
- Theorem 2.3.2: at `p = n` and `ℓ > α` the variance tends to infinity, so there is no plateau.

## Not planned (research-level results quoted without proof)

Theorems 1.2.1, 2.1.1, 2.4.1, 2.5.1, 2.5.2, 2.7.1, 3.2.1, 3.2.2, 3.3.1, 3.4.1, 3.4.2, 4.2.2, 4.4.1;
Lemmas 3.4.1, 3.4.2, 4.1.1; Proposition 4.3.1; Conjectures 2.7.1, 3.3.1, 4.2.1.
