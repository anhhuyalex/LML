# van Handel, *Probability in High Dimension*: formalization plan

Source: `docs/SpinGlasses_vanHandel_source_text.md` (version of December 21, 2016). Blueprint:
`blueprint/src/chapters/probability_vanhandel.tex`. Branch `vanhandel`.

## Done (2026-12-25)

| Statement | Lean | File |
| --- | --- | --- |
| Multilinear extension and its derivative (Owen) | `multilinearExtension`, `HasDerivWithinAt.multilinearExtension` | `ForMathlib/Analysis/Calculus/MultilinearExtension.lean` |
| Russo's formula for products of convex combinations | `MeasureTheory.hasDerivWithinAt_integral_pi_convexCombination` | `ForMathlib/Probability/RussoFormula.lean` |
| Birnbaum's formula for reliability functions | `TauCeti.Reliability.hasDerivWithinAt_reliability` | `ForMathlib/Probability/Reliability.lean` |
| Poincaré inequality on the biased cube (Cor. 2.4) | `multilinearExtension_sq_sub_sq_le` | `ForMathlib/Probability/Moments/BiasedCubePoincare.lean` |
| Lemma 2.32 and Theorem 2.18 (4 ⇒ 2, 5 ⇒ 3), for time in any commutative monoid | `LinearMap.norm_sq_apply_add_le`, `LinearMap.norm_apply_le_norm_mul_exp` | `ForMathlib/Analysis/InnerProductSpace/SymmetricSemigroup.lean` |
| Theorem 2.18, 1 ⇔ 2: decay with constant one iff `⟪Ax,x⟫ ≤ -α‖x‖²`; on Banach spaces iff `A + α` is dissipative | `…norm_apply_le_exp_iff_inner_generator_le`, `…norm_apply_le_exp_iff_isDissipative` | `ForMathlib/Analysis/Semigroups/DissipativeDecay.lean` |
| Corollary 2.30, for `x` in the domain and any limit of `‖S t x‖²` | `…integral_neg_two_mul_inner_generator_eq` | same |
| Entropy number form of Dudley's bound on any pseudometric space (§6.4) | `ProbabilityTheory.lintegral_iSup_ofReal_sub_le_tsum_radius` | `ForMathlib/Probability/Moments/GenericChaining.lean` |
| Theorem 6.24, generic chaining, constant 5, any index set, no metric; and the underlying bound over arbitrary finite sets of sub-Gaussian links with arbitrary levels | `ProbabilityTheory.lintegral_iSup_ofReal_sub_le_of_admissible`, `…lintegral_iSup_ofReal_sum_le` | `ForMathlib/Probability/Moments/GenericChaining.lean` |
| Lemma 8.5 (Margulis–Russo), all three expressions | `IsUpperSet.hasDerivWithinAt_setBernoulli_real` and two independence lemmas | `ForMathlib/Probability/Combinatorics/MargulisRusso.lean` |
| Existence and uniqueness of `p_ε` | `IsUpperSet.strictMono_setBernoulli_real`, `exists_setBernoulli_real_eq` | same |
| Corollary 8.6 (Bollobás–Thomason), constant `((1-ε)/ε)² - 1` | `IsUpperSet.sub_le_mul_min_of_setBernoulli_real_eq` | same |
| Lemma 7.6 (Panchenko) | `MeasureTheory.measure_ge_le_of_lintegral_ofReal_rpow_sub_le` | `ForMathlib/Probability/Moments/ConvexDomination.lean` |
| Lemma 7.4, Rademacher half, under any convex increasing `Φ` | `ProbabilityTheory.integral_comp_iSup_sum_sub_integral_le` | `ForMathlib/Probability/Moments/Symmetrization.lean` |
| Lemma 7.4, Gaussian half | `ProbabilityTheory.integral_iSup_sum_sub_integral_le_sqrt_mul_integral_iSup_gaussian` | `ForMathlib/Probability/Moments/RademacherGaussian.lean` |
| Corollary 7.7, constant `c₁ e^{1 - c₂u²}` (the notes: `3 c₁`) | `ProbabilityTheory.measure_iSup_sum_sub_integral_ge_le` | `ForMathlib/Probability/Moments/SymmetrizationTail.lean` |

## Available already (not redone)

Tau Ceti: Efron–Stein (Theorem 2.3), Gaussian Poincaré (Cor. 2.27), Gaussian log-Sobolev
(Theorem 3.24), Herbst, Bobkov–Götze (Theorem 4.8), transportation and Marton, Kantorovich duality,
Talagrand's convex distance, Slepian and Sudakov–Fernique (Theorem 6.8), Gordon, Sudakov
minoration (Theorem 6.5), Dudley (Theorem 5.24), Borell–TIS, Sauer–Shelah and VC dimension,
Lindeberg replacement (Theorem 9.2), second-order Poincaré (Theorem 9.20), uniform Boolean cube
(hypercontractivity, KKL, Friedgut), Markov diffusion triples and the Ornstein–Uhlenbeck semigroup.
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

## Kept, with reasons

* Symmetrization: the class is countable and uniformly bounded (measurability and integrability
  of the suprema). An integrable envelope instead of the bound is possible; no caller.
* Symmetrization: all coordinates take values in one type `Z` (as Tau Ceti's swap lemma does).
  Coordinates of different types are covered by `Z := Σ i, Z i`; not stated, no caller.
* Symmetrization: finitely many coordinates and uniform signs.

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

## To do

1. Chapter 2, semigroups: the mean-zero restriction of a Markov semigroup on `L²(μ)`, so that the
   two results above read as statements about variance and Dirichlet form; Corollary 2.30 for
   every `x`, not only in the domain.
2. Section 8.2–8.3: biased hypercontractivity, then Friedgut–Kalai (Cor. 8.25).
3. Chapter 6.3–6.4: the majorizing measure lower bound (Theorem 6.21), labelled and admissible
   nets (Theorem 6.30), partitioning schemes (Theorem 6.38). The upper bound is done.
4. Section 7.3–7.4: combinatorial dimension and iteration (missing).

## Duplicates and generalizations still open

* From the link bound: the entropy integral form of Dudley's bound on any pseudometric space (the
  entropy number form is done; Tau Ceti's
  `ofReal_integral_sup'_sub_le_entropyIntegral_of_hasSubgaussianMGF` takes the metric from a
  second-order field), the labelled-net form through Lemma 6.25, and a tail bound from the tail of
  the excess variable.
* Chaining: countably many links. Uncountably many values of a net are not needed by any caller.

* Symmetrization with an integrable envelope instead of a uniform bound
  (`integrable_iSup_of_abs_le` already allows it).
* `ForMathlib/Data/Finset/SumBound.lean` states its bounds over ordered rings; norm versions in a
  seminormed group would cover both.
