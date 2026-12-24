# Plan: B. Loureiro, *Statistical physics of two-layer neural networks* (HDR)

Source: `docs/SpinGlasses_Loureiro_HDR_source_text.md`. Blueprint chapter:
`blueprint/src/chapters/hdr_loureiro.tex`. Conventions: `docs/portkey_autoformalization_prompt.md`.

The source is a survey: most theorems are stated informally and attributed to research papers. Every
numbered statement gets a blueprint entry. It is formalized when it can be stated precisely and its
proof is within reach; otherwise the entry says why not and links what the library has.

## Work packages

- **H1. Spectrum condition of the ridge equation.** Generalize `RidgeSelfConsistent.lean` from finite
  measures to `∫ s/(s+1) ∂μ < ∞`, which covers the counting measure of a trace-class covariance.
- **H2. Random features equation (2.13)-(2.16).** It is equivalent to
  `λ = ν (n - df₁ ν) (1 - df₁ ν / p)` with `df₁ ν < min n p`. Existence and uniqueness; kernel limit
  (Cor. 2.1.1), approximation limit (Cor. 2.1.2), ridgeless limit (2.43); limits of `Υ` and `χ`.
- **H3. Optimal rate exponents (Cor. 2.3.1, 2.3.2, (2.53)-(2.59)).** The optimization of the
  exponents `γ_B`, `γ_V`.
- **H4. Uninformed fixed point (Lemma 4.2.1, Lemma 4.2.2).** The stability operator
  `M ↦ E[G M Gᵀ]` preserves positive semidefinite matrices; its Frobenius norm is attained on them.
  State it for positive maps, not for this operator only.
- **H5. Rademacher bound (Theorem 1.2.2).** Search Mathlib, Tau Ceti and Octo first.
- **H6. Hermite statements (3.21), (3.29).** Gaussian integration by parts and Bessel's inequality;
  reuse existing lemmas.
- **H7. Blueprint chapter, errata, checks, report.**

## Generality audit

- Kept: spectra are measures on `ℝ`. A spectrum indexed by any measurable space reduces to this by
  pushing the measure forward.
- Kept: `RidgeSelfConsistentDeriv.lean` and the rank statements of `RidgeSelfConsistent.lean` assume
  a finite measure. The derivative proofs would go through under `∫ s/(s+1) ∂μ < ∞` with a different
  dominating function; no statement needs it yet.
- Searched (Octo, LML and Mathlib): convergence of roots of monotone equations; effective dimension
  of a spectrum measure. Nothing existing to reuse.

## Errata found so far

- §2.2: in the underparametrised regime `Υ = p/n`, not `n/p`.
- (2.25): the bias has `⟨θ, (Σ+ν)⁻² θ⟩` as in (2.23), not `⟨θ, Σ (Σ+ν)⁻² θ⟩`.
- (2.87): `v = Tr{Ω (λ + v̂ Ω)⁻¹}`, not the square.
- §2.3: the penalty scaling must be `λ = Θ(n^{-(ℓ-1)})`, not `Θ(n^{-ℓ-1})` (check against Cui et al.).

## Not planned (research-level results quoted without proof)

Theorems 1.2.1, 2.1.1, 2.4.1, 2.5.1, 2.5.2, 2.7.1, 3.2.1, 3.2.2, 3.3.1, 3.4.1, 3.4.2, 4.2.2, 4.4.1;
Lemmas 3.4.1, 3.4.2, 4.1.1; Proposition 4.3.1; Conjectures 2.7.1, 3.3.1, 4.2.1.
The rate theorems 2.3.1 and 2.3.2 are decided after H2, using the power-law sums of
`ridge_equivalents.tex`.
