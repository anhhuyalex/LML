# Plan for M14 and M12: Ising perceptron and AT line

Dec 23, 2026 · @Alex Nguyen

*Synced with the Claude Doc https://claude.ai/artifact/KVKLgjgjr8H4BunNq4KVNK on 23 December 2026. The section "Detailed progress by stage", the reviews and audits under "How the code should be written" and the section "Status of the Lean work" come from the repository and are not in the doc.*

## Summary

Both main theorems were proved in LML on 22 December 2026: the Parisi formula for the Ising perceptron (M14) and the replica-symmetric formula for the SK model up to the AT line (M12, Route A). The O(1/N) rate of M12 and the overlap CLT followed on 23 December, so Route A of M12 is finished. The priority now is the extensions of M14, in the order of the to-do list. From “What LML already has” on, this document is the original plan, kept as the design record.

- **M14 (size XL): theorem proved.** The proof follows OpenAI’s *The free energy of the Ising random perceptron* (24 Sep 2026), with a simpler lower bound. The Lean theorem covers more than the paper’s Theorem 2.3: every measurable f of linear growth, not only bounded ones. Theorems 8.3 (integrable f) and 8.5 (random-sign patterns) are in too.
- **M12 (size M–L): the limit is proved by Route A.** It holds for all real β and h with α ≤ 1, so Lopatto’s hypothesis h > 0 is gone. The proof follows Kusuoka–Nakajima with a shorter, explicit coercivity argument. Their O(1/N) rate is proved on compact sets with h ≠ 0 and α < 1, and their overlap CLT for h ≠ 0 and α < 1. Route B, Lopatto’s own proof through the Parisi measure, stays deferred to full RSB (Phase 3b).
- **Shared first step (size M): done 17 December.** The finite Parisi recursion with weights in \[0, 1\], its first variations in the path, and the Gaussian heat-semigroup identities. Route B can reuse them.
- **Hypothesis removals.** Five of the seven in the table below are done, including the two that matter most: Talagrand’s coupled limit ψ(λ) now exists by proof, and the AT-line theorem has no condition on h. Open: the field h in the Parisi formula (for Route B) and Wiener measure in OpenAI’s spherical theorem.

## To-do list

M12 is finished. The extensions of M14 follow, ordered by how much they give LML for the effort. Sizes are estimates.

### 1. Finish M12

- [x] **12.5, the O(1/N) rate.** Done 23 December.
- [x] **12.7, the overlap CLT.** Done 23 December. For h ≠ 0 and α < 1, √N (R₁₂ − q) converges in distribution to a centred Gaussian with the variance of Kusuoka–Nakajima, Theorem 1.2. The overlaps of finitely many replicas converge jointly. The theorems of `OverlapCLT/` now hold on every uniformly replica symmetric set of parameters (`IsUniformlyReplicaSymmetric`), so there is one proof for 4β² < 1 and for the region up to the AT line.
- [x] **Review and axiom check, M12 and M14.** Done 23 December. A second reader compared the main statements with their sources and found no error. The 16 main theorems and the overlap CLT use only `propext`, `Classical.choice` and `Quot.sound`, and the full build passes.

Not needed to call M12 finished: the rate and the CLT at h = 0 for 1/4 ≤ β² < 1, the CLT for almost every disorder, the second moment inside the smart path, and Route B, which waits for Phase 3b.

### 2. Extensions of M14, in order

The number in brackets is the item under “Results to aim for after M14”.

- [x] **1. Capacity upper bound, general statement \[1\].** Done 23 December (`CapacityUpperBound.lean`, `CapacityBelowFirstMoment.lean`). If the replica-symmetric value at some r ≥ 0 is negative, a solution exists with probability at most A e^(−N/A), for all M ≥ αN. For every measurable C with ∫\_C x dγ ≠ 0 this holds at some density strictly below the first-moment threshold; for the half-space at margin 0, at some α < 1. Random-sign patterns are covered when the boundary of C is null. The proof gives no numerical value (step 6).
- [x] **2. Literature check (S).** Done 23 December. AT(α) agrees term by term with Bolthausen–Nakajima–Sun–Xu ([arXiv:2111.02855](https://arxiv.org/abs/2111.02855), Eq. (3.18)) and, for the half-space at margin 0, with Obuchi–Kabashima ([arXiv:0910.2281](https://arxiv.org/abs/0910.2281), Eq. (34) at n = 0). A limited search found no proof of steps 4, 5 or 9. Read [arXiv:2610.39141](https://arxiv.org/abs/2610.39141) before claiming that they are new.
- [x] **3. Entropy equality \[4\].** Done 23 December: the spin increments converge to S(p). The theorems with `_le_` in their names became equalities: `isingEntropy_eq_of_tendsto_isingFieldFunctional`, `exists_tendsto_isingEntropy_eq_of_fresh_spin`, `exists_tendsto_isingEntropy_eq_spin_increment`. Older notes below use the old names.
- [x] **4. AT(α) > 1 rules out a constant minimizer \[2\].** Done 23 December (`ReplicaSymmetricInstability.lean`): `perceptronParisiValue_lt_perceptronRSFunctional_of_one_lt`, for measurable f of bounded oscillation and every r ≥ 0; the second replica-symmetric equation is not needed. The second variations hold for paths with any number of steps (`RecursionSecondVariation.lean`, `StepPathSecondVariation.lean`), so Phase 3b can reuse them. Not covered: the hard half-space, where f = −∞ on a half-line.
- [x] **5. Limiting overlaps minimize the formula \[3\] (M).** Done 23 December (`LimitingOverlapMinimizer.lean`): `exists_sizes_forall_limiting_overlap_isMinimizer`, for the perturbed model along sizes of density one. Two corollaries assume that the minimizer is unique. The uniqueness is proved for bounded f with 500 e^(10B) α ≤ 1, so there the overlap concentrates without that assumption (`OverlapConcentrationLowDensity.lean`). Turns the free-energy formula into a statement about typical configurations. The paper proof is written: it holds for the perturbed model, along system sizes of density one, for smooth f with compact support.
- [x] **6. Certified numbers \[1\] (M).** Done 23 December. Above the density α, a solution exists with probability at most A e^(−N/A): α = 0.8331 at margin 0, 0.7812 at margin 1/20 and 1.5578 at margin −9/20 (`HalfSpaceCapacity.lean` and the two margin files). The entries only need mean 0, variance 1 and a finite third moment. `HardConstraintCapacity.lean` has the criterion for every measurable constraint set. The numbers are checked by the Lean kernel, with an enclosure library for Gaussian averages in `ForMathlib/Numerics/Interval/`. For f(x) = log cosh(βx) with αβ⁴ > 1, no constant path is a minimizer (`EvenActivationInstability.lean`); more generally, for even f no constant path q ∈ (0, 1] is one. Not proved: lower bounds, and any statement at the conjectured capacities themselves.
- [x] **7. Random activations \[7\] (M).** Done 23 December for ±1 spins (`RandomActivationFormula.lean`): the Parisi formula when every pattern has its own random activation function f\_θ. The hypotheses are joint measurability and three integrability conditions; no continuity is needed. They hold if |f\_θ(y)| ≤ k(θ) + L(θ)|y| with k integrable and L square integrable, which contains Fu–Sohn’s Theorem 1.1 for ±1 spins. The formula for one activation is now the case of a constant family. Not treated: spherical spins.
- [x] **8. Large deviations of the pattern fields \[6\] (M–L).** Done 23 December (`FieldLargeDeviations.lean`), Fu–Sohn’s Theorem 1.5 for ±1 spins. For α > 0 and almost every sequence of patterns, the empirical distribution of the fields satisfies the large-deviation principle in the weak topology, at speed M\_N, with the good rate function sup\_g(∫g dν − 𝒫(g)/α). The entries may be any independent sub-Gaussian variables with mean 0 and variance 1, for example random signs. The limiting free energy is differentiable in f (`PressureDifferentiability.lean`), for all f of linear growth. The Gärtner–Ellis theorem for a vector space of test functions is general (`GartnerEllisTestFunctions.lean`). Not treated: spherical spins and α = 0.
- [ ] **9. When is a constant path the minimizer? \[2\] (L).** In progress. The first question, whether AT(α) ≤ 1 is enough, has the answer no (23 December, proof on paper, checked by a second reader, not yet in Lean): there are smooth convex even f with AT(α) as small as we like and no constant minimizer. Planned theorems: a constant path is a minimizer if αL² ≤ 1, where L bounds the second derivatives in the recursion (sharp for log cosh(βx)); and for convex f an exact criterion Ψ ≥ 0 with a function Ψ of one variable, whose second derivative at the constant is the AT condition.
- [x] **10. Hard constraints \[5\] (L).** Done 23 December (`HardConstraintThreshold.lean`), for Gaussian patterns, every Borel set C that contains a half-line [τ, ∞), and every density. The logarithm of the number of solutions, divided by N, converges in mean to max(0, log 2 + 𝒫\_C(α)), with no cut-off. If γ(C) < 1 there is a threshold α\_c ∈ (0, log 2/(−log γ(C))]: below it a solution exists with probability tending to 1, above it with exponentially small probability. The main idea is Fu–Sohn’s Proposition 8.6; C need not be closed. Not proved: existence at α\_c itself, sets with no half-line, the limit for other pattern laws, and the numerical value of α\_c.
- [ ] **11. Learning with labels \[8\] (L–XL).** After step 7.
- [ ] **12. Overlap gaps \[9\] (XL).** Exploratory.

### 3. Duplicates and generalizations (23 December)

Found by the agents while they worked. This list has priority over new theorems. Tick an item when it is done, or write why it was kept.

- [ ] ∫ z² dγ = 1 is proved again in `PatternLawUniversality.lean`, `IidLogSumExp.lean` and `GaussianMomentBound.lean`. Use `integral_sq_gaussianReal_zero_one` (`InnerPowMoments.lean`) or Tau Ceti’s `integral_sq_gaussianReal`. *Done except `PatternLawUniversality.lean`.*
- [x] `one_sub_tanh_sq_le_four_mul_exp_neg` (`TanhRootEstimates.lean`) is Tau Ceti’s `one_sub_tanh_sq_le`. *Done: one line from Tau Ceti. Delete it when the Hopfield files are free.*
- [x] `gaussianReal_Ici_zero` (`Gaussian/ChangeOfVariables.lean`) is Tau Ceti’s `gaussianReal_zero_Ici_zero`. *Done: one caller is left, `CapacityBelowFirstMoment.lean`.*
- [x] `integral_sq_le_four_mul_integral_sq_mul_measureReal_ge` (`PaleyZygmund.lean`) looks like the case θ = 1/2 of Tau Ceti’s `one_sub_sq_mul_sq_integral_le_integral_sq_mul_measureReal_lt`. Check. *Done.*
- [x] LML’s Mills ratio lemmas overlap Tau Ceti’s `MillsRatio`. *Done: ours are derived from Tau Ceti’s. Both files stay, because LML has more results on tails.*
- [x] `continuous_integral_tilted_gaussianReal` (`GaussianLogMeanExpContinuity.lean`) should follow from the more general `continuous_integral_tilted_gaussianReal_of_abs_le_exp` (`GaussianTiltedVariance.lean`). *Done.*
- [ ] The identity (√N)⁻¹ Σ x_i σ_i = `patternField` is proved both in `ncard_patternField_mem_le` and in `log_sum_exp_eq_perceptronFreeEnergy_add`. Make it one lemma.
- [ ] `strictMonoOn_integral_tanh_sq_sqrt`, `exists_pos_and_eq_of_eventually_lt` and `abs_tanh_lt_abs` do not mention the perceptron. Move them to `ForMathlib`, or replace them if Mathlib or Tau Ceti has them.
- [x] `abs_div_sub_div_le` and `norm_inv_smul_sub_inv_smul_le` (`RatioBound.lean`) share their names with different lemmas of Tau Ceti. Rename them. *Done.*
- [x] `lintegral_edist_sq_eq_ofReal_integral`: LML and Tau Ceti have two special cases of a statement for X, Y : Ω → E. *Done.*
- [x] Gaussian comparison: LML’s `integral_comp_le_of_covariance_le` needs equal variances and one sign for all pairs. Tau Ceti’s principle needs only that the weighted sum of second derivatives is nonnegative, but asks for bounded second derivatives. State one version with both advantages. *Kept: LML’s version allows exponential growth, Tau Ceti’s needs bounded second derivatives.*
- [ ] The theorems in `Moments/LogConcave/` (Poincaré, Brascamp–Lieb, concentration) assume `MeasurableSet C` next to `Convex ℝ C`. In finite dimension a convex set is null-measurable (`Convex.nullMeasurableSet`), so the first hypothesis can go, as in `isProbabilityMeasure_and_exp_sq_tilted_restrict`. *Done in four files. Six theorems still have the hypothesis, because files in use by other agents pass it.*
- [x] The hypothesis “∫ exp(β (f − ∫ f)²) dG ≤ 4 for every 1-Lipschitz f” is written out in about eight statements of `LipschitzConcentrationOverlap.lean` and `LogConcaveHalfspaceMass.lean`. Decide whether a structure with an API makes them more readable. Compare the resulting variance bound with `ConcaveOn.memLp_and_variance_tilted_le`. *Kept: it is weaker than log-concavity.*
- [x] `JensenLogVariance.lean` belongs with `JensenLog.lean`; merge them if the imports allow it. *Done.*
- [x] Hanen’s theorems (Section 1.11) assume 4β₀² < 1. Extend them to uniformly replica symmetric sets, as was done for Section 1.10. *Done: for every uniformly replica symmetric set, and on compact sets below the AT line (`ATLine/SpinCovarianceMoments.lean`).*
- [ ] Proofs longer than 100 lines in `ReplicaSymmetricVariational`, `CascadeEnrichedModel`, `ContactPointUpperBound`, `TwoReplicaBound`, `EnrichedModel`, `ReplicaProduct`, `Coercivity`, `SmoothEnergyUniversality`, `GaussianVector`, `SKCavityTaylor`, `FreeEnergyRate`, `SKSpinProductExpansion`, and the older proofs of `OverlapCLT/` and `Hanen/`. *Partly done. 263 proofs over 100 lines were counted on 23 December; the longest, 400 to 760 lines, are in `ReplicaConfinedStein`, `EmpiricalVarianceHighMoments`, `TiltedSteinRatio` and `ReplicaSymmetricIncrement`.*
- [ ] Eleven older Hopfield files repeat `let G := …` and `let mag := …` in their statements. Use the notations of `Hopfield/AveragedOverlaps.lean`, starting with `exists_const_replicaSymmetric_equations`.
- [ ] `integrable_exp_sq_sum_mul_div_and_integral_le` (`SubGaussian/WeightedSum.lean`) has no caller any more. Compare it with `integral_exp_mul_sq_sum_units_le` and with Tau Ceti’s `HasSubgaussianMGF.integral_exp_mul_sq_le`, and keep one general statement.
- [ ] `EntropySemicontinuity.lean:163-170` repeats the lower semicontinuity that is now in `isingEntropy_le_of_ae_tendsto` (`PathFunctionalSemicontinuity.lean`).
- [ ] `gaussianReal_Ioi_le` (`SparseVectorMMSE.lean`) and `hprob` (`SparseVectorDenoisingAppendix.lean`) repeat `measureReal_Ici_gaussianReal_le`.
- [ ] `map_normalize_stdGaussian_eq` (`StdGaussianDirection.lean`) is close to Tau Ceti’s `stdGaussian_map_sphereDirection`. The confinement envelope in `QuadraticTilt.lean` could use `hasDerivAt_log_integral_exp_of_confining`.
- [ ] Three proofs of 75 to 117 lines in `HardConstraintUniqueness.lean`, and two of 100 and 52 lines in `Hopfield/MaxMagnetization.lean`.
- [ ] `integrable_log_gaussianTail` (`Gardner/SphereFormula.lean`, private) is `integrable_log_cdf_affine_gaussianReal` with the upper tail. `have hlog` in `RegularFreeEntropy.lean` is `Real.log_one_add_exp_neg_two_mul`. `hasDerivAt_gaussianPDFReal_zero` is a case of Tau Ceti’s `hasDerivAt_gaussianPDFReal`.
- [x] `isBigO_of_oscillation` (`ReplicaSymmetricInstability.lean`) and `isBigO_one_add_abs_of_oscillation` (`EvenActivationInstability.lean`) are the same private lemma. Make one public. *Done.*
- [x] The Gaussian Poincaré inequality exists in `GaussianPoincare.lean`, `GaussianPoincareRademacher.lean` and Tau Ceti’s `Poincare.lean`. Keep the most general one. *Done: the locally Lipschitz version of LML is the most general, and the one-dimensional case follows from it.*
- [ ] Two Hanen statements still use `let`: `sk_hanen_truncated_pairings_sum_approx` and `prod_spin_sub_mul_blockProduct_rect_eq_sum_powerset`, as their neighbours do. Introduce a notation for all of them.
- [ ] `perceptronParisiValue_le_stepPathRecursion_add_isingEntropy` (new) replaces inline proofs in `ReplicaSymmetricFormula.lean` and `ReplicaSymmetricInstability.lean`. `IsStepPath.weight_sub_nonneg` replaces many inline proofs. `tendsto_natCeil_mul_div` (`CapacityUpperBound.lean`, private) is proved again in two places.
- [ ] The notation `overlap[` is declared in both `PerturbedIncrement.lean` and `AizenmanSimsStarrApproximation.lean`. The concavity part of `LogSmoothing.lean:541` is a case of `concaveOn_logMeanExp_comp_add_gaussianReal`.
- [ ] `exists_pos_forall_of_finite` (`SKHanenRectEval.lean`) is a case of `Finite.exists_ge_forall_of_monotone`. `Measure.measurePreserving_prefixMap` is a case of `measurePreserving_restrict_infinitePi` (both in `ExchangeableMixture.lean`). `integral_exp_mul_gaussianReal_zero_one` (`GaussianPiExp.lean`) is a case of Tau Ceti’s `integral_exp_mul_gaussianReal`. Unused: `snd_compProd_prodMkRight` (`MeasureCompProd.lean`).
- [ ] The three theorems of `LowerBound.lean` are the case of one type of the theorems in `FamilyIncrements.lean` and `RandomActivationLowerBound.lean`. First generalize `IncrementsAtGoodParameters.lean` to families, then derive them.
- [ ] Joint measurability of the perturbation is proved in `PerturbedFreeEnergy.lean`, `PerturbationFamily.lean` and `FamilyIncrements.lean`. One lemma would serve all three.
- [ ] The step from |g(x)| ≤ C(1 + |x|) to `IsBigO` is repeated in `StepPathApproximation`, `FiniteFreeEnergy`, `PatternLawUniversality` and `PressureDifferentiability`. The bound 𝒫 ≤ αV + S for one path is repeated in `VariationalFormula` and `PressureDifferentiability`; use `perceptronParisiValue_le_stepPathRecursion_add_isingEntropy`.
- [ ] Check whether the theorems of `GartnerEllisFinite.lean` follow from `GartnerEllisTestFunctions.lean`.
- [x] `tendsto_measureReal_le_abs_log_ncard_sub` (`HardConstraintThreshold.lean`) and `tendsto_measureReal_ncard_div_notMem_Icc` (`HardConstraint.lean`) prove Markov’s inequality by hand. Done: the first uses `tendsto_measureReal_le_abs_of_tendsto_integral_abs` (`MeanSquareConvergence.lean`); the second is replaced by the next item.
- [x] `TruncatedLogConvergence.lean` (`ForMathlib`): if (1/a) log max(e^(−κa), Z) converges in mean to ℓ > −κ, then Z lies between e^(a(ℓ−ε)) and e^(a(ℓ+ε)) with probability tending to 1. It holds for any random variables Z, any κ and any scale a > 0 along any filter, and replaces the lemma for the number of solutions with κ = 1/112.
- [x] `measureReal_uniformOn_le_sum_units_mul_le` (`SignSumTail.lean`) is a case of Mathlib’s `HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`. Kept: the sharper Chernoff bound with log cosh, which Mathlib does not have, is needed anyway for rates up to log 2, and the Gaussian bound follows from it without a separate proof of independence.
- [ ] `tendsto_measureReal_exists_feasible_configuration_zero` (`Talagrand/Perceptron/FirstMoment.lean`, α > 1) follows from the bound at 0.8331 in `HalfSpaceCapacity.lean`. Keep it as the book’s short first-moment proof, and say so in its docstring.
- [ ] `EnrichedModel.lean` (1574 lines) and `CascadeTruncationLimit.lean` (1543 lines) are longer than 1500 lines, and fourteen files of `ParisiFormula/` have older proofs over 50 lines.
- [x] Unused simp arguments: `SumCountable.lean:60`, `FiniteTilted.lean:150`, `GaussianVector.lean:991`, `HamiltonianBridge.lean:51`, `CovarianceDependence.lean:173`. *Done.*

## Progress, 23 December

At LML commit `0f2bd0c4`, all 130 statements of the perceptron chapter and all 21 of the new AT-line chapter are formalized. We read the main statements in Lean and found no `sorry`, `axiom` or `native_decide` in the text of `SpinGlasses/` or `ForMathlib/`. We did not compile them.

### What is now proved

| Theorem | Lean name | Hypotheses |
| --- | --- | --- |
| Perceptron formula (OpenAI Thm 2.3): mean free energy → 𝒫\_f(α); also in mean square and in probability | `tendsto_integral_perceptronFreeEnergy` and two companions | f measurable with linear growth, α ≥ 0, M\_N/N → α |
| Integrable f (Thm 8.3) | `tendsto_integral_perceptronFreeEnergy_of_integrable` | f(G) and e^f(G) integrable |
| General patterns (Thm 8.5) | `tendsto_integral_perceptronFreeEnergy_of_moments` | Entries with mean 0, variance 1, finite third moment; f bounded and continuous almost everywhere |
| Thm 8.5 needs its continuity condition (Remark 8.6) | `not_tendsto_integral_perceptronFreeEnergy_rademacher_indicator_rat` | Counterexample: f the indicator of the rationals, random signs |
| Small α: the infimum is attained at a constant path | `exists_unique_rs_fixed_point_and_perceptronParisiValue_eq` | Three bounded derivatives, α ≤ 1/K |
| SK free energy is replica symmetric for α(β, h) ≤ 1 | `tendsto_sk_free_energy_of_almeidaThouless_le_one` | β and h real; q any solution of the fixed-point equation |
| P(\|R₁₂ − q\| ≥ ε) ≤ Ce^(−cN), uniformly on the path | `exists_forall_smart_path_overlap_tail_le_of_almeidaThouless_lt_one` | h > 0, α < 1 |
| N·ν((R₁₂ − q)²) converges to an explicit constant; the replicon formula, KN (1.12) | `tendsto_mul_sk_overlap_second_moments_of_almeidaThouless_lt_one` | h > 0, α < 1 |
| \|F\_N − RS\| ≤ C/N, uniformly on compact sets (Kusuoka–Nakajima (1.11), for both signs of h) | `exists_forall_mem_abs_sk_free_energy_sub_rsFunctional_le_of_isCompact` | h ≠ 0 and α < 1 on the compact set |
| √N (R₁₂ − q) converges to a centred Gaussian, also jointly for finitely many replicas (Kusuoka–Nakajima, Theorem 1.2) | `tendsto_integral_sk_overlap_of_almeidaThouless_lt_one`, `tendsto_integral_sk_overlaps_of_almeidaThouless_lt_one` | h ≠ 0, α < 1 |

### Status by stage

| Stage | Status, 23 Dec | Main files |
| --- | --- | --- |
| 14.0–14.4 Statement to upper bound | Done (17–20 Dec), but the second-reader review of the statement is not recorded | `VariationalFormula.lean`, `ContactPointUpperBound.lean` |
| 14.5 Restored covariances | Done (22 Dec): Prop. 6.2 | `RestoredCovariance.lean` |
| 14.6 Lower bound | Done (22 Dec): Prop. 7.3 | `SpinIncrement.lean`, `SpinIncrementLimit.lean`, `LowerBound.lean` |
| 14.7 General activations | Done (22 Dec): Thms 2.3, 8.3 and 8.5, Remark 8.6. Not done: Remark 8.4 (f(s) = s⁴ has infinite pressure) | `FreeEnergyLimit.lean`, `IntegrableActivation.lean`, `PatternLawUniversality.lean` |
| 14.8 Cross-checks | Done (22 Dec) | `ReplicaSymmetricFormula.lean` in `Perceptron/ParisiFormula/` |
| 12.1–12.4, 12.6 | Done (22–23 Dec) | `ATLine/`: `TwoReplicaBound.lean`, `Coercivity.lean`, `OverlapLocalization.lean`, `BoundaryApproximation.lean`, `ReplicaSymmetricFormula.lean` |
| 12.5 Cavity bootstrap | Done for the SK model itself (23 Dec): limits of the second moments, a uniform C/N bound, and the O(1/N) rate of the free energy. The second moment inside the smart path is open and not needed | `OverlapSecondMomentLimit.lean`, `OverlapConcentration.lean`, `OverlapSecondMomentBound.lean`, `FreeEnergyRate.lean` |
| 12.7 Overlap CLT | Done (23 Dec) for h ≠ 0 and α < 1, and for 4β² < 1 with any h | `ATLine/OverlapCentralLimit.lean`, `ATLine/UniformReplicaSymmetry.lean`, `OverlapCLT/OverlapCentralLimit.lean` |
| 12.0 RSAT audit; Route B | Not started. The audit is no longer needed for the proof | — |

### Where the proofs differ from the papers

- **Perceptron lower bound.** Spins are added one at a time; the paper adds L at once and then lets L → ∞. Lean proves only the half of Proposition 7.2 that the lower bound uses, S(p) ≤ lim. The final theorem loses nothing: the upper bound (Prop. 5.1) is proved separately, and the two bounds together give the exact limit.
- **AT-line coercivity.** Hoeffding’s inequality gives a bound that is quadratic in the multiplier λ. The constant is explicit, and no compactness argument is needed.
- **AT-line boundary.** β and h move together with β√q held fixed. Lopatto’s Proposition 1.2, which describes the line as a curve, is not needed and is not formalized.
- **AT-line rate.** Kusuoka and Nakajima integrate the error over the smart path, which needs cavity equations for random site fields. Lean moves the parameters (β, h) of the SK model instead, so the existing equations for a constant field are enough.

The team’s detailed progress table, reviews and design notes follow later in this file.

## Results to aim for after M14

The first target is an upper bound on the storage capacity at the Krauth–Mézard value. It follows from theorems already in LML and needs no numerical condition. The most original target is a criterion for replica symmetry beyond small α.

“Not found” below means that a literature and web search on 22 December 2026 did not turn it up. It is not a proof of novelty. Items 1–3 were worked out by hand and need a second reader. All numbers are floating-point, not certified.

| # | Result | Size | Known on paper? | In Lean? |
| --- | --- | --- | --- | --- |
| 1 | Capacity upper bound, no numerical condition | S, plus M to certify the number | Value known under conditions; this route not found | No; all inputs are in LML |
| 2 | Criterion for replica symmetry beyond small α | M–L | Not found for the Ising perceptron | No |
| 3 | Limiting overlaps minimize the formula | M | Weaker analogue known for vector spin glasses | No |
| 4 | Entropy equality | S | Yes | Half, in LML |
| 5 | Hard constraints: entropy and capacity | L | Yes, for sets containing a half-line | No |
| 6 | Large deviations of the pattern fields | M–L | Yes | No; Gärtner–Ellis is in LML |
| 7 | Random activations | M | Yes | No |
| 8 | Non-convex learning with labels | L–XL | Partly | Only without labels, spherical weights |
| 9 | Overlap gaps from two-replica bounds | XL | Not found by this route | No; the SK two-replica bound is in LML |

### What the two routes in LML give

Throughout, α is the number of patterns per spin, the limit of M/N. It is not the α(β, h) of the AT-line chapter.

|  | Talagrand (Thm 2.4.2) | OpenAI (Thm 2.3) |
| --- | --- | --- |
| Range of α | α ≤ 1/K, with K depending on the bounds for f | every α ≥ 0 |
| Activation f | f and three derivatives bounded | measurable, linear growth |
| The limit | explicit, in two numbers q and r | a minimum over all overlap paths |
| Rate for the mean | yes | no |

For small α, LML proves that the two limits agree and that the constant path q attains the minimum. For larger α, it proves only that the replica-symmetric value is an upper bound. The formula alone does not say which path attains the minimum. Items 2 and 3 are about that question.

### What would be worth publishing

- **Main paper: items 2 and 3 together.** A checkable condition on f and α for replica symmetry, and a proof that the overlap concentrates when it holds. This would tell people when the two-number formula can be trusted.
- **Smaller paper, lower risk: item 1 with one certified failure of replica symmetry.** Both follow from trial paths.
- **Groundwork, of little interest alone:** a minimizer exists and satisfies first-order equations.

For most cases physics already predicts the answer, so the value is in the proofs. Before starting, search for recent work on minimizers of the perceptron formula. We have not done that search.

### 1. Capacity upper bound

**Statement.** Let C be a measurable set, and let f be 0 on C and −β off it. If the replica-symmetric value RS\_f(α, r) is negative for some r ≥ 0, then with probability tending to 1 no configuration satisfies all M patterns, where M/N → α.

**Why it follows.**

1. If some configuration satisfies every pattern, the pressure is at least −log 2, because one configuration has weight 2^(−N).
2. The pressure converges in probability to 𝒫\_f(α) (`tendsto_measureReal_perceptronFreeEnergy_sub`).
3. 𝒫\_f(α) ≤ RS\_f(α, r) − log 2 for every α and r (`perceptronParisiValue_le_perceptronRSFunctional_sub_log_two`).

```lean
-- Sketch, not compiled.
theorem tendsto_measureReal_exists_forall_patternField_mem {C : Set ℝ} (hC : MeasurableSet C)
    {α β r s : ℝ} {M : ℕ → ℕ} (hα : 0 ≤ α) (hr : 0 ≤ r)
    (hs : s = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (hneg : perceptronRSFunctional (Cᶜ.indicator fun _ => -β) α r s < 0)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => patternLaw[M N, N].real
      {x | ∃ σ : Fin N → ℤˣ, ∀ a, patternField[N, σ, x a] ∈ C}) atTop (𝓝 0)
```

**Numerical check.** We minimized the β → ∞ bound over r in floating point. The first moment method gives 1 at margin 0.

| Margin κ, for C = \[κ, ∞) | This bound | Best published interval for α⋆(κ) |
| --- | --- | --- |
| 0 | 0.8330786 | \[0.833078599, 0.833078600\] (Huang, from Ding–Sun) |
| 0.05 | 0.7810743 | \[0.781073068, 0.781074776\] (Zenodo 23329766) |
| −0.45 | 1.5576524 | \[1.557652103, 1.557654133\] (Zenodo 23329766) |

For the constraint |x| ≥ K, better trial paths lower the bound:

| K | First moment | Best constant path | Best one-jump path |
| --- | --- | --- | --- |
| 1.5 | 0.3444 | 0.3399 | 0.3373 |
| 2 | 0.2243 | 0.2134 | 0.2075 |

A one-jump path beats every constant path here, so replica symmetry should fail just below these capacities. For the half-space at margin 0, our search over one-jump paths found nothing better than the constant path.

- **Known?** The value is known, but conditionally. [Huang (2024)](https://arxiv.org/abs/2404.18902) proves the bound if an explicit two-variable function is maximized at (1, 0). [Shmalo (July 2026)](https://arxiv.org/abs/2607.11010) reports a computer-assisted check of that condition; it is not peer reviewed. A [follow-up record](https://zenodo.org/records/24181576) certifies Huang’s conditions at five nonzero margins. The route above has no such condition.
- **Closest result.** Fu–Sohn, Theorem 1.8, gives the capacity as an infimum over paths, so any constant path yields this bound. They state that they do not evaluate it. The best earlier unconditional bound we know is [0.847](https://arxiv.org/abs/2401.15092). The matching lower bound is [Ding–Sun](https://arxiv.org/abs/1809.07742), under a condition of the same kind.
- **What would be new.** A proof with no global numerical condition, at every margin and for every measurable C. With OpenAI’s Theorem 8.5, it also covers random-sign patterns when the boundary of C has measure 0.
- **Lean.** None found. Certifying 0.8331 needs verified bounds on two Gaussian integrals at one rational r, which is a good first use of interval arithmetic.

### 2. Replica symmetry beyond small α

**Question.** For which f and α is the infimum attained at a constant path? This is the perceptron analogue of M12.

**Candidate criterion.** Let (q, r) solve the replica-symmetric equations, and let F be f after smoothing by the unshared part of the field, F(x) = log E exp f(x + √(1 − q) ξ). Define

AT(α) = α · E\[F″(√q z)²\] · E\[(1 − tanh²(z√r))²\].

- **AT(α) > 1: the constant path q is not a minimizer (M, the first target).** Split the constant path into two nearby values and expand to second order. LML has the first variations of both recursions.
- **AT(α) ≤ 1: is the constant path the minimizer?** Not in general (23 December, on paper). For f(x) = log(1 − ρ + ρ cosh(bx) e^(−b²/2)), b² = 8 log(8/√ρ) and α = 2/ρ, the solution is (q, r) = (0, 0) and AT(α) = 128 ρ log²(8/√ρ) → 0 as ρ → 0. But the path that is 0 on half of [0, 1] and 1 on the other half has value at most log 2 − 1 < 0, while the constant path has value 0. The local test fails because a distant path wins. For convex f, a global test with a function of one variable replaces it. For concave f, and so for the half-space, only the necessary half of that test is available.

**Numerical test (23 December, floating point).** We used f(x) = log cosh(βx + b), which corresponds to a hidden layer of ±1 spins with a field, and compared the constant path with the best one-jump path found.

| β, b | AT(α) = 1 at | Below that α | Above that α: gain of a one-jump path |
| --- | --- | --- | --- |
| 1.5, 0.5 | α ≈ 0.86 | no gain at 0.5; within numerical error at 0.8 | 2·10⁻⁴ at α = 1.5; 6·10⁻³ at α = 4 |
| 1.5, 1 | α ≈ 2.08 | no gain at 1 | 6·10⁻⁴ at α = 4; 6·10⁻³ at α = 8 |
| 1, 0.5 | α ≈ 5.78 | no gain at 4 | 9·10⁻⁴ at α = 12 |

With hard constraints, AT is 0.54 for the half-space at α = 0.833, so the criterion predicts replica symmetry there. It is 1.8 for |x| ≥ 1.5 at α = 0.33 and 2.9 for |x| ≥ 2 at α = 0.2, which agrees with the failure seen in item 1.

**A route that does not work.** An earlier version of this plan fixed the field at the constant r and asked whether q minimizes α V\_f + (r/2)∫q. It does not: moving part of the path away from q lowers this quantity, and it did so in every case we tested. The field has to respond to the path. The earlier hope that convexity of f settles the question also fails, because the entropy term is not convex in the Parisi measure in any way we know.

**Possible routes to the open half.**

- Adapt M12 Route A: a two-replica bound for the perceptron, then coercivity and Gronwall. LML has every step for SK.
- For the half-space, success up to capacity would give the lower half of Krauth–Mézard, together with item 5. We have no strategy specific to that case.

Notes:

- **Known?** Replica symmetry is proved only for small α: Talagrand’s Theorem 2.4.2, and [Bolthausen–Nakajima–Sun–Xu](https://arxiv.org/abs/2111.02855) for a wider class of activations. In physics, an AT condition for the Ising perceptron is standard; [this paper](https://arxiv.org/abs/0910.2281) states one. Our AT(α) agrees with theirs and with Eq. (3.18) of Bolthausen–Nakajima–Sun–Xu, who prove only that their AMP recursion converges under it.
- **Closest results.** For SK, Lopatto and Kusuoka–Nakajima (M12). For several species, [an AT surface](https://arxiv.org/abs/2509.18066) when the variance profile is positive semidefinite, which the bipartite profile is not. For minimizing non-convex losses, [a replica-symmetric formula under a replicon condition](https://arxiv.org/abs/2502.20003). For the equations themselves, [Nakajima](https://arxiv.org/abs/2512.23195) proves uniqueness of the solution for κ ≥ 0.
- **Lean.** LML has the small-α case (`exists_unique_rs_fixed_point_and_perceptronParisiValue_eq`) and the SK analogue. Nakajima’s uniqueness theorem has a Lean proof in njimaMath/research\_public. Nothing found for larger α, or for an AT condition for the perceptron.

### 3. Limiting overlaps minimize the formula

**Statement.** Outside a sparse set of system sizes, every limiting overlap path of the perturbed model attains the infimum in 𝒫\_f(α). If the minimizer is unique, this identifies the limiting overlap law.

**Idea.** Each cavity step gains at least 𝒫\_f(α) in the limit, while the average gain is exactly 𝒫\_f(α). So almost every step is tight. With item 2, a unique constant minimizer gives concentration of the overlap.

- **Known?** Not found for the perceptron. Fu–Sohn say that they do not identify optimizers.
- **Closest result.** [Chen–Mourrat](https://arxiv.org/abs/2311.08980): for vector spin glasses, limiting overlap laws are critical points of the functional, up to a small perturbation. Here they would be minimizers. When the interaction is convex, [the Parisi measure is unique](https://arxiv.org/abs/2504.15818).
- **Lean.** None found. LML has the inputs (`exists_tendsto_isingEntropy_eq_of_fresh_spin`, the limit theorem), and for generic mixed p-spin models it has convergence of the overlap law (Panchenko §3.7).

### 4. Entropy equality

**Statement.** S(p) equals the limit of the spin increments. Both halves are proved (23 December). The half that was missing is the easy one: S(p) is a supremum over step fields, and the approximating fields are step fields.

- **Known?** Yes: OpenAI, Proposition 7.2.
- **Closest results.** OpenAI presents it as the analogue of relations in Chen–Mourrat (2025, Propositions 7.2–7.3) and [Chen–Issa–Mourrat](https://arxiv.org/abs/2606.16636) (Theorem 6.1) for Gaussian spin glasses.
- **Lean.** In LML: `isingEntropy_eq_of_tendsto_isingFieldFunctional` and `exists_tendsto_isingEntropy_eq_spin_increment`.

### 5. Hard constraints

**Statement.** The number of configurations satisfying every constraint grows at the rate given by the formula with f = −∞ off C, and the capacity is the point where that rate reaches zero. Item 1 is the upper half of the capacity statement.

- **Known?** Yes, for closed sets containing a half-line: Fu–Sohn, Theorems 1.7–1.8 (unrefereed, partly AI-generated). For |x| ≤ K, [Abbe–Li–Sly](https://arxiv.org/abs/2102.13069) prove a lognormal limit for the number of solutions.
- **Closest open case.** Sets with no half-line, such as the square wave, which Fu–Sohn exclude. Item 1 already gives an upper bound there.
- **Lean.** None found.

### 6. Large deviations of the pattern fields

**Statement.** For fixed patterns, the empirical distribution of the fields g·σ/√N satisfies a large-deviation principle, with rate function the Legendre transform of the pressure in f.

- **Known?** Yes: Fu–Sohn, Theorem 1.5. They note that at M = N it proves a conjecture of [Bolthausen–Kistler](https://arxiv.org/abs/1011.5686) for Gaussian patterns.
- **Lean.** None found for this model. LML has the Gärtner–Ellis theorem and the pressure for every measurable f of linear growth. The missing step is that the limit is differentiable in f.

### 7. Random activations

**Statement.** Each pattern has its own i.i.d. potential u\_θ, and V\_f is replaced by its average over θ.

- **Known?** Yes: Fu–Sohn, Theorem 1.1, for potentials with a common Lipschitz constant and an integrable value at 0.
- **What could be new.** Measurable potentials of linear growth, as in M14, with no Lipschitz condition.
- **Lean.** None found. It is also the first step towards item 8.

### 8. Non-convex learning with labels

**Statement.** A Parisi formula for the minimum of a non-convex loss when labels come from a teacher.

- **Known?** Partly. [Montanari–Zhou](https://arxiv.org/abs/2606.28573) state it as a conjecture and prove what AMP achieves. Fu–Sohn, Theorem 1.6, claims the case of one learned direction with spherical weights. [Vilucchio et al.](https://arxiv.org/abs/2502.20003) prove the replica-symmetric case and leave symmetry breaking open.
- **What could be new.** Ising weights with a teacher. We did not search this case thoroughly.
- **Lean.** OpenAI’s spherical perceptron theorem, without labels, assumes the law of Brownian motion as a hypothesis. Nothing found with labels.

### 9. Overlap gaps from two-replica bounds

**Question.** Can a two-replica version of the upper bound, with well-chosen trial paths, rule out pairs of solutions at intermediate distances at lower densities than moment methods do?

- **Known?** Not found by this route.
- **Closest results.** Overlap gaps by moment methods: [Gamarnik–Kızıldağ–Perkins–Xu](https://arxiv.org/abs/2203.15667) for the symmetric perceptron, and [Li–Schramm–Zhou](https://arxiv.org/abs/2408.00796) as κ → −∞. [A March 2026 paper](https://arxiv.org/abs/2604.00328) shows, without overlap gaps, that stable algorithms cannot reliably find isolated solutions.
- **Lean.** LML has the two-replica Guerra bound for SK (`integral_log_sum_exp_pair_le`). No overlap-gap result found in Lean.

**Other Lean projects checked.** [or4nge19/SpinGlass](https://github.com/or4nge19/SpinGlass) (commit `dc1d382`, 12 September 2026) formalizes parts of Talagrand’s two volumes, but its README lists Gardner’s problem as open and no Lean file mentions the perceptron. OpenAI’s Lean code covers the spherical formula and finiteness of the Ising variational value.

## Detailed progress by stage

Work on M14 started on 17 December, in blueprint chapter 30, *The Variational Formula of the Ising Perceptron*. The Lean files are in `SpinGlasses/Perceptron/ParisiFormula/`; those of M12 are in `SpinGlasses/ATLine/`.

| Stage | Status | Main declarations or files |
| --- | --- | --- |
| 14.0 Statement | Done. Finiteness for every measurable f of linear growth, stronger than OpenAI’s comparator (bounded continuous f); −αC ≤ 𝒫 ≤ α log E e^f; constant paths give `perceptronRSFunctional` up to log 2 | `perceptronParisiValue`, `coe_perceptronParisiValue`, `perceptronRSFunctional_eq_stepPathRecursion_add` |
| 14.1 Ultrametricity | Done, stronger than planned. The identities hold for every measurable f with E e^{\|f(G)\|} < ∞, from Var F ≤ M E e^{\|f(G)\|}; no bound on f or f’ | `exists_parameters_forall_isGhirlandaGuerraOverlapLaw_perceptron`, `variance_perceptronFreeEnergy_le` |
| 14.2 Recursions | Done. `parisiRecursion` now allows weight 0 (one object, as planned). First variation, tail order, L¹ continuity, independence of the partition, concavity of ℓ without second derivatives, extension to monotone paths, Cor. 3.3 | `WeightedGaussianRecursion.lean`, `StepPath*.lean`, `FieldFunctional*.lean`, `MonotonePath*.lean` |
| 14.3 Arrays and cascades | Done in the form that 14.5 and 14.6 use. Lemma 4.6 (cascades) and Lemma 4.8 (one fresh pattern, for measurable f of linear growth) done. The continuous-functional form of Lemma 4.7 is proved. Its evaluation on cascades with restored Gaussian fields is proved for any finite numbers of replicas and fields (`exists_continuousMap_integral_tilted_cascade_gaussian`, 22 Dec) | `CascadeStepPath.lean`, `FreshPattern.lean`, `PatternIncrement.lean` |
| Synchronization | Done for two overlaps (Lemma 5.6): ultrametricity of R, T and R + T rules out crossing, with no use of Panchenko’s general theorem | `GhirlandaGuerra.ae_prod_not_crossing`, `GhirlandaGuerra.map_prodMk_eq_of_monotoneOn` |
| 14.4 Upper bound | **Done (Proposition 5.1, 20 Dec).** `eventually_integral_perceptronFreeEnergy_le` and `limsup_integral_perceptronFreeEnergy_le` (`ContactPointUpperBound.lean`) hold for every bounded measurable `f`, `α ≥ 0`, and `M N / N → α` (only standard axioms). Also added general `Portmanteau.lean` helpers for closed/finite-set indicators and extracted `isGhirlandaGuerraOverlapLaw_map_fst` in `FreshPattern.lean`. `GhirlandaGuerraAtMinimizers.lean` also ensures truncation penalty `≤ 1` for `N ≥ 1` | `EnrichedModel.lean`, `CascadeEnrichedModel.lean`, `CascadeTruncationLimit.lean`, `FullCascadeInvariance.lean`, `FullCascadeVariance.lean`, `GhirlandaGuerraAtMinimizers.lean`, `ContactPointUpperBound.lean`, `ContactPointPerturbation.lean`; `PoissonCloudLogPartition.lean` |
| 14.5 Restored covariances | **Done (22 Dec).** Proposition 6.2 is `exists_good_parameters_forall_restored_covariance` (`RestoredCovariance.lean`). Ingredients: Lemma 4.7 as continuous functionals of the array law (`BoundedReweighting.lean`), uniform good parameter sets for Lemma 6.1 (`ParameterSelection.lean`, `PerturbedGibbsMeasures.lean`, `PerturbedIndependentTerms.lean`), Helly selection (`ForMathlib/Topology/Order/MonotoneSelection.lean`), atom-preserving grid rounding (`OverlapLawRounding.lean`), prefix second moments (`PrefixSecondMoment.lean`), conditional-mean identification (`ForMathlib/Probability/ConditionalMeanIdentification.lean`). In the blueprint since 20 Dec (section `sec:pp:restore-ingredients`, Lemma 6.1 in `thm:pp:finite-gg`). See the review of 20 December and the follow-up paragraph after it | see review |
| 14.6 Lower bound | **Done (22 Dec).** Proposition 7.3 is `eventually_le_integral_perceptronFreeEnergy_of_contDiff` (`LowerBound.lean`), for `f` in C³ with compact support, `α ≥ 0` and `M N / N → α`. See "Stage 14.6: design and status" | `SpinIncrement.lean`, `LastSpinExchangeability.lean`, `SpinIncrementLimit.lean`, `LowerBound.lean`; `TwoParameterGrowth.lean`, `ParameterSelection.lean`, `SplitIndependentEnergyTerms.lean` |
| 14.7 General activations | **Theorem 2.3 done (22 Dec):** `tendsto_integral_perceptronFreeEnergy` (mean), `tendsto_integral_sq_perceptronFreeEnergy_sub` (mean square), `tendsto_measureReal_perceptronFreeEnergy_sub` (in probability), for measurable `f` of linear growth. **Theorem 8.3 done:** `f(G)` and `e^{f(G)}` integrable, with (8.6) uniform over the paths and L¹ continuity. **Theorem 8.5 done** for every law of the entries with mean 0, variance 1 and a finite third moment, and Remark 8.6 as a counterexample. Talagrand's class (2.7) is bounded, so it is a special case | `FreeEnergyLimit.lean`, `StepPathApproximation.lean`, `FiniteFreeEnergy.lean` |
| 14.8 Cross-checks | **Done (22 Dec).** For small α the variational value is the replica-symmetric value of Talagrand's Theorem 2.4.2 and a constant path is a minimizer. The replica-symmetric upper bound holds for every α ≥ 0 | `ReplicaSymmetricFormula.lean` |
| M12 | **Route A: the limit is done (22 Dec).** `tendsto_sk_free_energy_of_almeidaThouless_le_one`: the SK free energy converges to the replica symmetric value for all real β and h with α ≤ 1. This is Lopatto’s Theorem 1.1 without the hypothesis h > 0. Stages 12.1–12.4 and 12.6 are done, with the error bound L (log (N + 1) / (N θ) + θ) in the open region. The rate 1/N (12.5) was added on 23 December: `exists_forall_mem_abs_sk_free_energy_sub_rsFunctional_le_of_isCompact`. The overlap CLT (12.7) was added on the same day. Not done: Route B. Thm 1.9.6 is unconditional | `ATLine/` (11 files), `SKFreeEnergyParameters.lean`, `SKFreeEnergyCurve.lean`, `SKSpinProductExpansion.lean`, `LevelSetFreeEnergy.lean`, `SKCoupledLimit.lean` |

The chapter’s errata section finds no false statement in the parts formalized. A review on 19 December checked the signs and constants of (5.4) and (5.7)–(5.12) against the paper. It found one place where the code assumed a fact the paper derives, a bound on S\_q, which now comes from the definition of S\_I. It also relaxed the perturbation weights from b > 0 to b ≥ 0, which admits the paper’s own weights.

**Sequence as of 22 December, after the limit theorem.** Stages 14.7 and 14.8 are done, so M14 is complete except for the review items below. The limit of M12, Route A, was finished on the same day. Stage 12.5 (the rate 1/N) was finished on 23 December. Stage 12.7, the overlap CLT in the region α < 1, was finished on 23 December as well.

**Earlier sequence (20 December, completed).** The cascade-averaged concentration and defect bound are in place and Proposition 5.1 is proved. Finish Step 14.5 by evaluating the moments of the restored fields and passing the exchangeability identities to the limit. Then proceed to Section 7 and assemble Theorem 2.3. The M12 proof still follows the route described below.

The detailed status, including updates after 19 December, is in the reviews below and in “Status of the Lean work.”

## What LML already has

At commit 55f2db57, most ingredients of M12 Route A and the model-free half of M14 already exist in LML. The table lists the reusable pieces; paths are under `LeanMachineLearning/SpinGlasses/`.

| LML asset | What it proves | M14 use | M12 use |
| --- | --- | --- | --- |
| `Panchenko/ParisiFormula/ParisiFunctional.lean` (`parisiRecursion`) | Finite Parisi recursion x ↦ ζ⁻¹ log E exp(ζ g(x + δη)), Lipschitz bounds, cascade representation (Lemma 3.1) | The pattern recursion V\_f and the field recursion ℓ of OpenAI Def. 2.1 are this recursion, with terminal f and log cosh | RS and 1RSB functionals |
| `Panchenko/ParisiFormula/PerturbationFamily.lean` | Ghirlanda–Guerra defect bound for **any** random energy on a finite set; the only model input is L¹ concentration of the perturbed free energy | Ultrametricity of the perturbed perceptron; OpenAI §4–§5 identities | — |
| `Panchenko/RuelleCascade/`, `PoissonDirichlet/`, §§2.4–2.5 | Cascades, Bolthausen–Sznitman, positivity, ultrametricity, uniqueness of the overlap law | OpenAI Thm 4.2 and Lemma 4.5 restate these | — |
| `Panchenko/ParisiFormula/GuerraBound.lean` | Guerra’s RSB upper bound through cascades | Template for OpenAI §5’s affine comparison | Template for the 2-replica Guerra–Talagrand bound (Kusuoka–Nakajima App. A) |
| `Panchenko/AizenmanSimsStarr/` | Aizenman–Sims–Starr representation | Template for OpenAI §7 cavity increments | — |
| `Panchenko/ParisiFormula/ParisiFormula.lean`, `ParisiDifferentiability.lean` | Parisi formula (Thm 3.1, all p ≥ 1); differentiability in the coefficients | — | Route B starting point, after adding a deterministic field h (the current statement has none) |
| `Panchenko/ParisiFormula/DisorderUniversality.lean` | §3.8 universality by matching moments | OpenAI §8, random-sign patterns | — |
| `Talagrand/Perceptron/` (53 files, about 35,000 lines) | Talagrand ch. 2: model, smart path, cavity in M (`ConstraintCavity*`), RS functional `perceptronRSFunctional`, Thm 2.4.2 at small α | Model definitions, cavity in M, consistency check of the formula at constant paths | — |
| `Talagrand/OverlapConcentration/` (`SKLatala*`), `GuerraReplicaSymmetric/`, `CavityMethod/` | Latała’s argument, Guerra’s RS bound, the SK fixed point q, Talagrand’s cavity estimates | — | Kusuoka–Nakajima §3–§5 (smart path ν\_s, cavity bootstrap ν(Q²) ≤ Cν(\|Q\|³) + C/N) |
| `Talagrand/BeyondATLine/` (`SKCoupledFreeEnergy.lean` and 9 others) | Talagrand §1.9: coupled two-replica free energy, its convexity, derivative and concentration | — | The coupled pressure p⁽²⁾ of Kusuoka–Nakajima (1.14) |
| `ForMathlib/Probability/Moments/LogConcave/`, `GaussianConvexConcentration.lean` | Poincaré inequality, Lipschitz concentration for Gaussian measures | Free-energy concentration for the perceptron | Lopatto’s conditional Poincaré step (his Prop. 4.1) |

Two things LML lacks matter for the plan. It has no Itô calculus or Brownian motion. Neither target needs them, because every SDE step in the relevant papers can be written with finite Gaussian integrals (next section). Synchronization, which OpenAI’s upper bound uses, was missing too; the two-overlap case it needs was formalized on 17 December (Lemma 5.6).

### Stochastic calculus: use the existing libraries, do not build a roadmap

LML should not start its own Itô-calculus roadmap. A usable stack now exists outside LML, and neither M12 nor M14 needs it.

- **What exists.** Degenne, Ledvinka, Marion and Pfaffelhuber constructed Brownian motion in Lean in late 2025 (the `BrownianMotion` package, [arXiv:2511.20118](https://arxiv.org/abs/2511.20118)). [arXiv:2606.15089](https://arxiv.org/abs/2606.15089) builds the Itô integral on top of it as a continuous L² martingale and proves Itô’s formula for C³ functions with bounded derivatives. The `formal-mathfin` library adds Girsanov (bounded drifts only), L² solutions of Lipschitz SDEs and a two-dimensional Itô formula, with no `sorry` in the library itself.
- **What M12 and M14 need instead.** Their sources already work in finite steps. OpenAI’s perceptron formula and Kusuoka–Nakajima’s proof use finite recursions and Gaussian integration by parts. Lopatto’s SDE for the RS measure has an explicit Gaussian law, which he also writes through the heat semigroup (his Prop. 5.4).
- **Where stochastic calculus would really be needed.** Two places on the roadmap: (1) the Auffinger–Chen stochastic-control representation of the Parisi PDE, if Phase 3b treats general Parisi measures directly; (2) continuous-time Langevin dynamics and diffusion models in Phases 7 and 8. Both need a Girsanov theorem for unbounded drifts and a verification theorem for control problems, which no Lean library has.
- **Decision.** Phase 3b should first try finite-step results plus Guerra’s Lipschitz estimate in ζ, extended to all measures by density. Use the control representation only if that fails. Phases 7–8 should add `BrownianMotion` as a Lake dependency when their first continuous-time theorem is scheduled, after checking that it builds on LML’s toolchain (v4.38.0-rc2).

**Is the Gaussian rewriting a research contribution?** Mostly no. Rewriting one SDE step as a Gaussian integral is how Talagrand, Panchenko and OpenAI already argue. Two by-products could be worth a short note, after a literature check:

- an SDE-free proof of the Jagannath–Tobasco optimality criterion for finite-step Parisi functionals, with its passage to general measures;
- convexity of the finite-step functional in its weights (the Auffinger–Chen statement) proved by a finite recursion argument.

The research value of M12 and M14 lies elsewhere: independent verification of unrefereed results, and the hypothesis removals listed below.

## M14: the Ising perceptron formula

**Target statement.** OpenAI’s Theorem 2.3 says the following. Fix α > 0 and a bounded Borel f : ℝ → ℝ. Let g¹, …, g^M with M = ⌊αN⌋ be independent standard Gaussian vectors in ℝ^N, and let ν\_N be the uniform measure on {−1, 1}^N. Then the pressure p\_N(f) = N⁻¹ log ∫ exp(Σ\_a f(gᵃ·x/√N)) ν\_N(dx) converges in expectation and in probability to

```latex
\mathcal P_f(\alpha) = \inf_{q \in \mathcal Q} \bigl\{ \alpha V_f(q) + S_I(q) \bigr\},
\qquad
S_I(q) = \sup_{h} \Bigl\{ \ell(h) + \tfrac12 \int_0^1 h(u)\, q(u)\, du \Bigr\}.
```

Here q ranges over nondecreasing overlap paths (0, 1) → \[0, 1\], and h over nondecreasing nonnegative step fields. V\_f(q) is the finite Gaussian recursion started from f, and ℓ(h) the same recursion started from log cosh x − h/2. For constant paths this reduces to Talagrand’s replica-symmetric functional, which LML has as `perceptronRSFunctional`. Writing f = βu covers Talagrand’s class (2.7) at every temperature and density.

**Why OpenAI’s paper is the blueprint.**

- It is the only complete, self-contained proof available here. Fu and Sohn’s 70-page preprint (hexagonmath.org/2610.00154) describes itself as primarily AI-generated and only partly checked by a human; it is now in the literature folder and is compared with OpenAI’s proof below. Chen and Mourrat (arXiv:2611.20870) prove the limit only for Gaussian-mixture activations.
- Its formula is stated with finite step paths and the same recursion as LML’s `parisiRecursion`. The Lean statement can therefore be written now, against definitions LML already has.
- OpenAI’s Lean work covers only finiteness of the Ising variational value (`IsingFiniteness.lean`; its scope note says it “does not assert convergence of the finite-system pressure”). LML now proves the limit itself. In our searches we found no other machine-checked proof.

**Proof structure (OpenAI §1.3).** The paper first proves the theorem for smooth compactly supported f, then removes smoothness.

1. **Recursions (§3).** First variations of both recursions (Lemma 3.1), continuity and tail order of V\_f (Prop. 3.2), reduction to finite trials (Cor. 3.3), and concavity of ℓ with a supporting field (Thm 3.5). Thm 3.5 is the Chen–Issa–Mourrat path-convexity theorem, which the paper reproves for finite steps.
2. **Overlap arrays and cascades (§4).** Positivity and ultrametricity under Ghirlanda–Guerra (Thm 4.2), ordered quantization, uniqueness of the cascade law, the marked-cascade transformation (Lemma 4.6), and evaluation of one fresh pattern (Lemma 4.8).
3. **Upper bound (§5, Prop. 5.1).** Enrich the spins with cascade labels and hierarchical Gaussian fields, and Poissonize the number of patterns. If the upper bound fails, an affine comparison function has a negative minimum. A quadratic perturbation penalty yields joint Ghirlanda–Guerra identities at that minimum (Lemma 5.5). Synchronization then orders spin and tree overlaps together (Lemma 5.6), which contradicts the density derivative. This is Mourrat’s contact-point strategy for nonconvex interactions.
4. **Restored covariances (§6, Prop. 6.2).** Remove two patterns, enforce the overlap identities, and restore the patterns as Gaussian marks. The empirical gradient covariance becomes a deterministic function of the limiting overlap.
5. **Lower bound (§7, Prop. 7.2–7.3).** Add a fixed number of Ising coordinates (Lemma 7.1, cavity comparison) and show the cavity field attains the entropy dual. Averaging over perturbation parameters and telescoping give the matching lower bound, as in Aizenman–Sims–Starr.
6. **General activations (§8).** Approximation from smooth f to bounded Borel f, integrable unbounded f, and random-sign patterns.

**Where LML stands on each step.** All six are formalized as of 22 December. Steps 3–5 carried most of the effort, as expected. The two ingredients judged riskiest beforehand, synchronization and the joint spin–label identities, were in place by 20 December.

## M14 roadmap

The stages run in order, with two exceptions: 14.1 can run at any time, and 14.3 can run alongside 14.2. Each stage ends with a sorry-free blueprint chapter section and a CI axiom audit of its main theorems. Sizes use the roadmap’s scale (S, M, L, XL) and are estimates.

| Stage | Paper source | Reuse from LML | New work | Size | Exit criterion |
| --- | --- | --- | --- | --- | --- |
| 14.0 Statement | OpenAI §2; `IsingFiniteness.lean` | `parisiRecursion`, Talagrand ch. 2 model | Define V\_f, ℓ, S\_I and 𝒫\_f(α). Prove that constant paths give `perceptronRSFunctional`, tracking the log 2 shift and Talagrand’s N + 1 spins. Prove finiteness, −α‖f‖∞ ≤ 𝒫\_f(α) ≤ α log E e^f(G) | S | Second reader signs off the statement against OpenAI’s Theorem 2.3 and Talagrand (2.7) |
| 14.1 Early result: ultrametricity | Panchenko §3.2, §§2.4–2.5 | `PerturbationFamily`, cascades | L¹ concentration of the perturbed perceptron free energy (Gaussian Lipschitz bound, \|u’\| bounded); then apply the existing defect bound | S | Every limit of the perturbed perceptron overlap array satisfies the Ghirlanda–Guerra identities and is ultrametric, at every α and β |
| 14.2 Recursion analysis | OpenAI §3 | `parisiRecursion`, Lipschitz lemmas | Extend the recursion to weights in \[0, 1\], including the expectation step at weight 0. Prove the heat identities (3.2)–(3.3), first variations (Lemma 3.1), tail order (Prop. 3.2), reduction to finite trials (Cor. 3.3) and concavity of ℓ (Thm 3.5) | M | §3 complete; shared with M12 Route B |
| 14.3 Arrays and cascades | OpenAI §4 | Panchenko ch. 1–2, `RuelleCascade/` | Ordered quantization (Lemma 4.4), marked-cascade transformation (4.6), bounded reweighting (4.7), one fresh pattern (4.8), Gaussian differentiation (4.9) | M | Lemma 4.8 proved |
| 14.4 Upper bound | OpenAI §5; Mourrat 2020 §4; Panchenko 2015 (synchronization) | `GuerraBound`, `PerturbationFamily` | Enrichment by labels and hierarchical fields, Poissonized pattern count, affine comparison, coercive field cap (Lemma 5.4), joint identities at minimizers (5.5), ordered coupling of spin and tree overlaps (5.6) | L | Prop. 5.1: lim sup E p\_N ≤ 𝒫\_f(α) for smooth compactly supported f |
| 14.5 Restored covariances | OpenAI §6 | 14.3 | Two omitted patterns restored as marks; deterministic covariance and cavity correction (Prop. 6.2) | M–L | Prop. 6.2 proved |
| 14.6 Lower bound | OpenAI §7 | `AizenmanSimsStarr/`, `ConstraintCavity*` | Cavity comparison (Lemma 7.1), entropy attainment (Prop. 7.2), telescoping (Prop. 7.3) | L | lim inf E p\_N ≥ 𝒫\_f(α); with 14.4, the theorem for smooth f |
| 14.7 General activations | OpenAI §8 | `DisorderUniversality` | Smooth-to-bounded-Borel approximation (Lemma 8.1), convergence in probability, random-sign patterns | M | Theorem 2.3 as stated, and Talagrand’s class (2.7) as a corollary |
| 14.8 Cross-checks | Talagrand Thm 2.4.2 | `ReplicaSymmetricFreeEnergy` | At small α, combine with LML’s Thm 2.4.2 to show the infimum is attained at a constant path | S | Corollary proved; a published-statement comparison note in the blueprint |

**Decision gate before 14.4 (resolved 17 Dec).** Keep OpenAI’s contact-point route. Its two risky ingredients are formalized: synchronization of two overlaps (Lemma 5.6) and the identities at one parameter (Lemma 5.5, finite state spaces). Fu–Sohn’s Guerra-type bound stays the fallback if the countable-label version of Lemma 5.5 turns out to be hard.

**Fu–Sohn compared with OpenAI (read 17 Dec).** Fu and Sohn (hexagon 2610.00154, 70 pages, “generated through discussions with ChatGPT 5.6 Pro”) prove the same kind of formula by a different upper bound. Their paper settles the gate question only partly: **both proofs use synchronization**. Fu–Sohn §6.3 applies Panchenko’s synchronization theorem to the joint spin–ancestry array. LML formalized the two-overlap case on 17 December, so synchronization no longer needs its own stage.

|  | OpenAI (Ising paper) | Fu–Sohn |
| --- | --- | --- |
| Potentials | One deterministic f, bounded Borel; extensions to integrable unbounded f and random signs | i.i.d. random potentials u\_θ, Lipschitz with ∫\|u\_θ(0)\| dν < ∞; bounded potentials give a.s. and L^p convergence |
| Spins | Ising (spherical in a companion paper) | Ising and spherical in one proof |
| Functional | Finite step recursions V\_f, ℓ; S\_I as a supremum over step fields | Parisi PDE ∂\_t f + ½(f\_xx + γ f\_x²) = 0, defined by stochastic control and, for step paths, by the Cole–Hopf recursion (their Lemma 8.1); A\_I(q) = sup\_a {S\_I(a) + ½⟨a, q⟩} |
| Upper bound | Contact-point (Mourrat) argument at a minimum of an affine comparison | Guerra interpolation X\_{k,t} = √t h\_k + √(1−t) Y\_k with cascade fields Y\_k (their (43)), closed by an overlap equation (Prop. 2.3) |
| Lower bound | Cavity in N with two restored patterns | Cavity in M (Prop. 2.1) and in N (Prop. 2.4), Aizenman–Sims–Starr |
| Regularity during the proof | Smooth compactly supported f, removed in §8 | u\_θ ∈ C³ with bounded derivatives (their (24)), removed later |
| Extras | Random-sign universality | Quenched LDP for projections; Aubin–Perkins–Zdeborová sharp threshold; negative spherical perceptron; Montanari–Zhou formulas; hard constraints as limits (§8.4) |

What this means for the plan:

- **Upper bound (14.4).** Fu–Sohn’s Guerra interpolation has the same structure as LML’s `GuerraBound`: both interpolate cascade fields. OpenAI’s contact-point argument needs no overlap equation. With synchronization and Lemma 5.5 in, OpenAI’s route is the default and Fu–Sohn’s Prop. 2.3 the fallback. Both papers are unrefereed and partly AI-generated, so the gate should also weigh which proof survives a second reader.
- **Still no Itô calculus.** For general paths, Fu–Sohn define the functional as the uniform limit of step-path (Cole–Hopf) values, with the stability estimate (106). That is the finite-step-plus-density route chosen above, so the stochastic-control form is never needed in Lean.
- **Stronger final statement.** Combining the two papers suggests a theorem for i.i.d. random activations that are bounded **or** Lipschitz with an integrable value at 0. This becomes a stage 14.7 target and a hypothesis to remove.
- **Lower bound.** Fu–Sohn’s cavity in M (Prop. 2.1) matches Talagrand’s §2.3, which LML already has as `ConstraintCavity*`. That makes it the more natural lower-bound route for LML.

**Statement risk.** OpenAI’s paper is unrefereed. 14.0 should check its normalizations against Talagrand ch. 2 and against Franchini–Concetti–Bardella, who report that their formula matches OpenAI’s “up to log 2”. A disagreement found by Lean would itself be a result worth reporting, as with the six errata already found.

## M12: replica symmetry up to the AT line

**Target statement.** Lopatto’s Theorem 1.1 (arXiv:2604.11921, v2, 27 Sep 2026, 14 pages) covers the SK model at inverse temperature β > 0 with external field h > 0. Let q be the unique solution of q = E tanh²(β√q Z + h), and suppose α(β, h) = β² E sech⁴(β√q Z + h) ≤ 1. Then the limiting free energy equals the replica-symmetric formula Φ\_RS(β, h). Combined with Auffinger–Chen uniqueness, the Parisi measure is δ\_q (his Remark 6.2).

**Two published proofs.**

|  | Lopatto (2604.11921) | Kusuoka–Nakajima (2608.23413) |
| --- | --- | --- |
| Region | α ≤ 1, boundary included | Compact subsets of α < 1; the boundary “follows by continuity” (their footnote 1) |
| Conclusion | F = Φ\_RS | N·ν\_s(Q₁₂²) ≤ C\_K, \|φ\_N − φ\_RS\| = O(1/N), replicon formula, overlap CLT |
| Method | First-order optimality of the Parisi measure (Jagannath–Tobasco), checked by explicit Gaussian computations for μ = δ\_q | Coupled two-replica pressure, a 1RSB Guerra–Talagrand bound, “flatness” adapted from Lopatto, Gronwall, Talagrand’s cavity bootstrap |
| Uses the Parisi formula | Yes (Talagrand) | No |
| Lean | None | RSAT, sorry-free by the artifact’s own scan; Lean and Mathlib v4.32.1; some `native_decide` |

**Lopatto’s proof, step by step.** The goal is to show that G(t) = ∫\_t^1 (β²/2)(E\[u\_x(s, X\_s)²\] − s) ds is minimized at t = q when μ = δ\_q.

1. Black boxes. These are well-posedness of the Parisi PDE with |u\_x| ≤ 1 and 0 < u\_xx ≤ 1 (Prop. 2.1, Jagannath–Tobasco 2016), the Parisi formula (Thm 2.2), the SDE representation (6), and the optimality criterion (Prop. 2.3, Jagannath–Tobasco 2017, Cor. 3.6): μ minimizes the Parisi functional if and only if supp μ lies in the minimum set of G\_μ.
2. §3. For μ = δ\_q everything is explicit. On \[0, q\] u solves the backward heat equation, and on \[q, 1\] u = log cosh x + β²(1 − t)/2. The drift is 0 on \[0, q) and tanh(X\_t) on \[q, 1\].
3. §4 (t ≤ q). A conditional Gaussian Poincaré inequality gives E\[u\_x²\] − t ≥ (1 − α)(q − t) ≥ 0.
4. §5 (t ≥ q). With m\_t = tanh X\_t, a martingale, show E\[m\_t²\] ≤ t. There are two cases. If β²(1 − q) ≤ 1, use monotonicity. If β²(1 − q) > 1, prove h < β²q, then use a cosh-reweighted (Doob-transform) law of X\_t and the decay bound E(1 − m\_t²)² ≤ e^{−β²(t−q)/2} E(1 − m\_q²)².
5. §6. G\_{δ\_q} is minimized at q, so δ\_q is optimal, and 𝒫(δ\_q) = Φ\_RS.

Steps 2–4 need no stochastic calculus once the law of X\_t is written as a Gaussian reweighted by cosh(X\_t)/cosh(X\_q). Step 1 is the expensive part: Jagannath–Tobasco’s criterion rests on convexity of the Parisi functional over all measures (Auffinger–Chen). LML’s Parisi formula is an infimum over finite-step order parameters only.

**Consequence for the plan.** The cheapest Lean route to Lopatto’s full statement is Kusuoka–Nakajima on the open region, plus a continuity argument at the boundary. The boundary step needs no limit theorem: φ\_N is 1-Lipschitz in h for every N, so the O(1/N) bound at (β, h + ε) transfers to (β, h). Lopatto’s own route becomes an independent second proof, and it shares its expensive step with full RSB (Lopatto 2607.11756), which also works through the Parisi measure.

## M12 roadmap

Route A delivers Lopatto’s statement. Route B, Lopatto’s own proof, waits for Phase 3b. Each stage carries the same exit rule as M14: sorry-free blueprint section, second-reader statement review, CI axiom audit.

**Route A: Kusuoka–Nakajima on LML’s SK model, then the boundary**

| Stage | Paper source | Reuse from LML | New work | Size | Exit criterion |
| --- | --- | --- | --- | --- | --- |
| 12.0 Statement and RSAT audit | KN Thm 1.1; RSAT `Main.lean` | `Talagrand/SKModel/` (fixed point q, smart path) | State Lopatto’s Thm 1.1 and KN’s Thm 1.1 for LML’s SK model. Build RSAT on Lean v4.32.1, run its `verify.sh`, and list where it uses `native_decide` | S | Statements reviewed; written note on RSAT’s definitions against LML’s |
| 12.1 RS region facts | Lopatto App. (Prop. 1.2); KN §2.1 | `FixedPoint*.lean` | Uniqueness of q for h > 0 (RSAT has it: `replicaSymmetricFixedPointClaim_of_pos_field`); α(β, ·) strictly decreasing in h near the AT line | S | Every point with α = 1 is a limit of points with α < 1 (done, with β′ → β) |
| 12.2 Two-replica Guerra–Talagrand bound | KN (1.15), App. A | `GuerraBound.lean`, `SKCoupledFreeEnergy.lean` | Finite-volume bound p⁽²⁾\_{N,s}(u) ≤ 𝔓\_s(u) + o(1) for the coupled pressure, with a 1RSB functional 𝔓\_s; Price’s theorem (App. B) | M | **Done (22 Dec):** `integral_log_sum_exp_pair_le`, an explicit bound without an o(1) term |
| 12.3 Flatness and coercivity | KN §2 (“adapting Lopatto”) | `ForMathlib` Gaussian Poincaré, `ReplicaSymmetricVariational`-style calculus | 𝔓\_s(u) = 𝔓\_s(0) for small u > 0: explicit 1RSB Gaussian estimates. This is Lopatto’s analysis in finite-step form | M | **Done (22 Dec):** `exists_pos_forall_pairGuerraBound_le`, at each fixed (β, h), uniform on the path |
| 12.4 Gronwall and weak concentration | KN §1.3, §3 | `SKLatala*`, Gaussian Lipschitz concentration | D\_N(s) = 𝔓\_s(0) − φ\_N(s); differential inequality; tail bound ν\_s(\|Q₁₂\| ≥ δ) ≤ Ce^{−cN} | S–M | **Done.** The mean of (R₁₂ − q)² on 22 Dec; the exponential tail bound (KN Corollary 3.3), uniform in N and on the path, on 23 Dec: `exists_forall_smart_path_overlap_tail_le_of_almeidaThouless_lt_one` |
| 12.5 Cavity bootstrap | KN §4, Talagrand ch. 1 | `CavityMethod/`, `OverlapConcentration/` | ν\_s(Q₁₂²) ≤ C(ν\_s(\|Q₁₂\|³) + 1/N), uniformly in s and on K | M | **Done for the SK model itself, s = 1 (23 Dec):** N·ν(Q₁₂²) converges to an explicit constant, and KN (1.12) holds. **The rate \|F\_N − RS\| ≤ C\_K/N is proved (23 Dec)** for every compact set K of parameters with h ≠ 0 and α < 1. The proof does not use the estimates for s < 1, which stay open (KN (1.10) on the whole path) |
| 12.6 Boundary | — (new, three lines on paper) | 12.1, 12.5 | 1-Lipschitz dependence of φ\_N on h; continuity of φ\_RS | S | **Done (22 Dec):** Lopatto’s Theorem 1.1 for α ≤ 1, for all real h |
| 12.7 Optional extras | KN (1.12), Thm 1.2 | `OverlapCLT/`, `FreeEnergyCLT/` | Replicon formula and overlap CLT in the strict region | M | KN Thm 1.2 |

RSAT should be used as a line-by-line guide, not vendored. Its model lives on a countable Gaussian product space, configurations are `Fin N → Bool`, and it builds on Lean v4.32.1 against LML’s v4.38.0-rc2. A native proof also lets 12.5 reuse LML’s Talagrand chapter 1 instead of duplicating it.

**Route B: Lopatto’s Parisi-measure proof (deferred to Phase 3b)**

| Stage | Content | Size |
| --- | --- | --- |
| 12.B1 Field h in the Parisi formula | Add a deterministic field: terminal function log 2cosh(h + y) in `parisiFunctional`, and the matching Aizenman–Sims–Starr and Guerra steps | S–M |
| 12.B2 Finite-step optimality | Convexity of the Parisi functional in its weights on a fixed grid (Auffinger–Chen), and its first variation, giving "δ\_q is optimal if G\_{δ\_q} is minimized at q" for every finite-step competitor. The first variation is the same computation as OpenAI Lemma 3.1 (14.2) | L |
| 12.B3 Explicit RS computations | Lopatto §§3–5 with the cosh-reweighted Gaussian law in place of the SDE: Prop. 4.1 by conditional Poincaré, Props. 5.2–5.6 by the heat equation | M |
| 12.B4 Conclusion and uniqueness | Lopatto §6; Parisi measure equals δ\_q, which needs Auffinger–Chen uniqueness | M |

Route B is worth doing when Phase 3b starts. 12.B2 and the Parisi PDE estimates are exactly what Lopatto’s full-RSB paper (2607.11756) and the Jagannath–Tobasco phase-diagram results need.

## Hypotheses to weaken or remove

Seven hypotheses in the relevant Lean code, LML’s own and the external artifacts, are stronger than the mathematics needs. Removing them is cheap relative to M14 and M12, and each removal is a result in its own right. The largest is the coupled-limit hypothesis in Talagrand’s Theorem 1.9.6: LML assumes as a hypothesis what Talagrand calls a theorem, and LML already has the tool that proves it.

| Where | Hypothesis now | What the mathematics allows | How to remove it | Size | Value |
| --- | --- | --- | --- | --- | --- |
| LML `sk_coupled_limit_not_differentiableAt` (Talagrand Thm 1.9.6; the open item in the roadmap’s ledger) | `hlim`: the limit ψ(λ) = lim ψ\_N(λ) exists for \|λ\| < r | Talagrand states existence as part of the theorem and cites \[76\] for it | **Done 17 Dec** (`SKCoupledLimit.lean`). Plain superadditivity is not known for two copies, so the Guerra–Toninelli argument first proposed here does not apply. The proof restricts to pairs with a given overlap, where superadditivity holds, and uses that at most 2N + 1 overlaps occur (`exists_tendsto_inv_mul_integral_log_sum_exp_of_type`) | S–M | Theorem 1.9.6 becomes unconditional; closes the ledger |
| RSAT `strictAT_main`; Lopatto Thm 1.1 | h > 0; compact subsets of α < 1 | The free-energy identity should hold at every (β, h) with α ≤ 1: h < 0 by the symmetry σ ↦ −σ, and h = 0 means β ≤ 1 | 12.6 for the boundary; symmetry for h < 0; at h = 0, LML’s high-temperature results plus continuity in β (φ\_N is Lipschitz in β on compacts) | S | **Done (22 Dec):** one statement for the whole AT region. The O(1/N) overlap bound must stay strict: Kusuoka–Nakajima’s CLT variance diverges at α = 1 |
| LML `mixedPSpin_tendsto_parisiInfimum` | No deterministic field; Σ\|β\_p\| < ∞ together with Σ pβ\_p² < ∞ | Panchenko’s book includes models with a field; Σ\|β\_p\| may only serve to define H as a pointwise sum | Add h (12.B1). Find where Σ\|β\_p\| is used; if only for pointwise convergence, define H as an L² limit | S–M | Needed by Route B; a weaker summability condition than the book’s Σ 2^pβ\_p² |
| LML perceptron, `SmartPathPotential` and (2.7): \|u^(j)\| ≤ D for j ≤ 3 | Smoothness on every perceptron theorem | Talagrand’s O(1/N) rates need it. Limit statements need only boundedness (OpenAI §8) | Done in chapter 30, whose results take measurable f of linear growth. For the limit theorem: state M14 for measurable f; derive Talagrand’s class only as a corollary (14.7). Do not thread `SmartPathPotential` into 14.0–14.6 | — | The final theorem covers threshold-like and discontinuous activations |
| `PerturbationFamily` input `hv` (L¹ concentration), when used for the perceptron (14.1) | Proving it by Gaussian Lipschitz concentration needs \|u’\| ≤ D | Replacing one pattern changes log Z by at most 2‖f‖∞ (the step OpenAI uses in Lemma 5.2) | Done 17 Dec, more strongly: Var F ≤ M E e^{\|f(G)\|} (\`variance\_perceptronFreeEnergy\_le\`), so every measurable f with E e^{\|f(G)\|} < ∞ works, unbounded f included | S | Ultrametricity of the perturbed perceptron for every bounded measurable u, not only smooth u |
| OpenAI `IsingFiniteness.lean` | f continuous and bounded | The paper claims bounded Borel f, via its continuous extension (Lemma 8.1) | Done 17 Dec: \`coe\_perceptronParisiValue\` for measurable f of linear growth | S | A strictly stronger statement than OpenAI’s machine-checked one |
| OpenAI spherical `main` (`PerceptronFreeEnergy.lean`) | `hB : IsBrownianReal brownianEval P`, i.e. P is assumed to be Wiener measure | Wiener measure exists; the hypothesis only fixes P | Construct Wiener measure on C(ℝ≥0, ℝ), or quote a Mathlib-compatible construction, then instantiate `main` | M | Makes OpenAI’s spherical theorem unconditional; relevant only to the 14.8 comparison |

**Rules for new statements in M12 and M14.** These go on the second reader’s checklist (12.0, 14.0).

- No hypothesis asserts that a limit exists when the method can prove existence: superadditivity, the Parisi formula, or monotonicity.
- Fixed points are defined, not assumed: use the canonical q (existence and uniqueness for h ≠ 0 are already proved) instead of passing q with `hfix` as a hypothesis.
- An activation hypothesis covers only what the proof uses. Smooth classes appear as corollaries.
- No hypothesis asserts that a standard object exists (Wiener measure, a Gaussian process with a given covariance); construct it or avoid it, as the finite-step recursions do.
- Parameter ranges are closed where a continuity argument allows, and symmetric cases come from the symmetry.
- Every remaining hypothesis is labelled *intrinsic* (true restriction of the theorem), *technical* (used by this proof only) or *open* (a ledger item), in the blueprint.

## How the code should be written

Both targets follow LML’s conventions in `docs/portkey_autoformalization_prompt.md`. The guiding rule there: a short general lemma in `ForMathlib` plus a short instance beats a long model-specific proof. The plan applies it in five ways.

**1. General statements first, models as instances.** Most of the new mathematics does not mention a spin-glass Hamiltonian, so it goes in `ForMathlib` with the generality the proof allows.

| General lemma (ForMathlib) | Instances in M12 / M14 |
| --- | --- |
| One tilted Gaussian step W = d⁻¹ log E e^{dU(x + √s G)} for d ∈ \[0, 1\], with d = 0 meaning E U: the heat identities (3.2)–(3.3), derivative in U, Lipschitz bound | V\_f and ℓ (OpenAI), Panchenko’s functional, the 1RSB functional of Kusuoka–Nakajima, Lopatto’s RS computation |
| Path concavity of a finite recursion (OpenAI Thm 3.5) | Ising entropy S\_I (14.2); finite-step convexity (12.B2) |
| Bounded differences for log Σ exp over independent blocks | Free-energy concentration of the perceptron for bounded measurable f (14.1) |
| Guerra–Toninelli superadditivity on a product of configuration spaces, with a term additive over blocks | Existence of Talagrand’s coupled limit ψ(λ); the free-energy limits of 14.7 |
| Conditional Gaussian Poincaré inequality; the cosh-reweighted Gaussian law of a tanh martingale | Lopatto §§4–5 (12.3, 12.B3) |

**2. One object, one name.** No parallel definitions.

- Extend `parisiRecursion` to weights in \[0, 1\] instead of adding a second recursion. Every caller is updated in the same change.
- V\_f and ℓ are `parisiRecursion` with terminal functions f and log cosh x − h/2, so they are not new definitions.
- New definitions are kept to objects with at least three users and a reason: S\_I, 𝒫\_f(α), the coupled two-replica pressure p⁽²⁾, the 1RSB functional 𝔓\_s.
- The perceptron energy has no shared definition in LML today; ch. 2 writes it inline or through the smart path. 14.0 checks whether three users now exist (Talagrand ch. 2, M14, universality). If they do, it introduces one definition and migrates the ch. 2 callers. If they do not, it uses a scoped notation.

**3. Files and names describe content.** Proposed layout under `SpinGlasses/`:

- M14 in `Perceptron/ParisiFormula/`: `IsingEntropy.lean`, `VariationalFormula.lean`, `MarkedCascades.lean`, `ContactPointUpperBound.lean`, `RestoredPatterns.lean`, `CavityLowerBound.lean`, `BoundedActivations.lean`.
- M12 in `ATLine/`: `CoupledPressureBound.lean`, `OneStepFlatness.lean`, `OverlapTailBound.lean`, `CavityBootstrap.lean`, `ReplicaSymmetricRegion.lean`.
- Theorem names state the conclusion, never a paper number. For example, `tendsto_pressure_perceptronVariationalValue` for OpenAI Thm 2.3, and `freeEnergy_eq_replicaSymmetric_of_stabilityIndex_le_one` for Lopatto Thm 1.1. Paper numbers go in docstrings and in `\talsource`-style references.
- Banned suffixes (`_main`, `_aux`, `_core`, …) also apply to anything adapted from RSAT, whose `strictAT_main` would need renaming.

**4. Proofs read like the paper.** Each numbered step of OpenAI §§3–8, Kusuoka–Nakajima §§2–5 and Lopatto §§3–6 becomes its own lemma, with only the hypotheses it uses. Main proofs cite these steps and stay under about 50 lines. Computations are `calc` blocks. The two halves of OpenAI’s argument that mirror each other share one lemma, parameterized by the varying part. The same applies to Kusuoka–Nakajima’s two directions in s, which are proved by one Gronwall lemma.

**5. Hypotheses audited against the source.** For every main theorem, the stage’s report and a blueprint remark answer the four questions of the conventions:

1. Does the paper assume each Lean hypothesis?
2. Is each one needed, or can it be weakened?
3. Does Lean prove something stronger or shorter?
4. Is every difference recorded, including normalization: uniform versus counting measure, N versus N + 1 spins, ⌊αN⌋, open versus closed ranges?

The hypothesis table above is the starting list. Activation bounds such as `SmartPathPotential` appear only in corollaries. Integrability and positivity facts needed to make sense of a logarithm or integral are proved, not assumed. Findings about the papers go into an “Errata and differences” section kept last in each new chapter, as for Talagrand.

**External code.**

- RSAT and OpenAI’s Lean files are read as guides, never copied wholesale. Their definitions differ from LML’s (`Fin N → Bool` spins, a countable Gaussian product space, Brownian paths).
- RSAT uses `native_decide`. That adds the `Lean.ofReduceBool` axiom, which LML’s audit (only `propext`, `Classical.choice`, `Quot.sound`) rejects. Replace those steps by `decide` or `norm_num`.
- LML itself uses no `native_decide`: the word occurs only in comments in `Optimization/Renormalization/`.

**Blueprint and verification.**

- New chapters: `spinglasses_perceptron_parisi.tex` and `spinglasses_at_line.tex`. They are not Talagrand chapters, so the Typst book converter does not apply, but the proof style of the perceptron chapter does: named objects, numbered steps, a display per step, and only what the Lean proof does.
- New proofs are developed in scratch `module` files outside `LeanMachineLearning/`, because the working tree is committed automatically. A library file is moved in only once it compiles without `sorry`.
- Each stage ends with `lake build` of the touched modules, `#print axioms`, the two blueprint checkers and the naming grep. A `VerifyRepository` run comes once the stage’s Lean work is done. The status lines in this plan record declaration names, exact hypotheses, the Git revision and log paths.

- Review of the thin definitions in `Perceptron/ParisiFormula/` (18 December 2026). Every helper lemma was kept.
  - Removed: `cascadePathWeight`. It was the one-line partition `0, ζ 0, …, ζ (r − 1), 1` of the step path of a cascade. Its 2 callers now write the `if` expression.
  - Kept: `stepPathRecursion` (V\_f) and its companion `stepPathDerivSecondMoment`. They do not rename anything: they turn a path (ζ, q, T) into the weights and the standard deviations √(q (p + 1) − q p) of `parisiRecursion`, with the last level of variance T − q k. Written out, this is `parisiRecursion f (k + 1) ζ (fun p => √(Function.update q (k + 1) T (p + 1) - q p)) 0`. It has about 80 uses, and along a segment q + a (q′ − q) the written-out form takes three lines inside a sum. This departs from the bullet on V\_f above.
  - Kept: `isingFieldFunctional` (ℓ, about 60 uses), `fieldDerivSecondMoment` (the numbers ρ of Eq. (3.6), in the statements of Lemma 3.1 and Theorem 3.5) and `fieldOverlapPath` (the path ρ\_h). They are named objects of the paper. Writing them out would put the terminal function and the total variance h k into every statement about segments.
  - Kept: `stepPath`, `monotonePathRecursion`, `monotoneFieldFunctional`, `isingEntropy`, `perceptronParisiValue`, `perceptronFreeEnergy`. These are genuine constructions (a sum of steps, an infimum, a supremum, a free energy), not wrappers.
  - Possible later unification: ρ (the numbers) and ρ\_h (the path) are one object. The statements could use `fieldOverlapPath k ζ h (ζ p)` instead of `fieldDerivSecondMoment k ζ h (p + 1)`. That would need the overlap path to be defined before the first variation of ℓ.
- Generality review of the code added on 18 December (searches with octo in LML and Mathlib).
  - The Poisson comparison and the integrability of sequences with bounded increments are now special cases of two statements about Lipschitz maps on a pseudometric space (`LipschitzWith.integrable_of_integrable_dist`, `LipschitzWith.norm_integral_sub_le_integral_dist`, in `ForMathlib/MeasureTheory/Function/LipschitzIntegrable.lean`). LML's transport-cost lemmas (`enorm_integral_sub_le_of_coupling`) give the same bound through the product coupling with a Dirac mass, but they need the integrability of g for both measures and work with extended norms, so the direct proof is shorter.
  - `lipschitzWith_of_norm_succ_sub_le` (any seminormed group) replaces three copies of the same conversion from `lipschitzWith_of_dist_succ_le`.
  - Kept: `hasDerivAt_integral_poissonMeasure_of_norm_succ_sub_le` assumes `FiniteDimensional ℝ E`, because the general Poisson derivative `hasDerivAt_integral_poissonMeasure` does. Removing it there means redoing the series argument in a Banach space; there is no caller with an infinite-dimensional E.
  - Kept: the primitive lemmas of `MonotonePrimitive.lean` are for the Lebesgue measure on ℝ. Convexity of x ↦ ∫ₐˣ p uses that chord slopes are averages of p, which is false for a general measure.
  - The perceptron lemmas of Section 5.2 are now instances of model-free lemmas in `PoissonCloudLogPartition.lean` (section on a base energy): for any finite state space, any base energy B with 𝔼\|log ∑ e^B\| < ∞ and terms of size at most C with any joint law, the mean of log ∑\_σ exp(B σ + ∑\_{j<n} ε\_j σ) at a Poisson count is within C(√r + \|r − m\|) of its value at m, and its derivative in the mean is the mean increment. The enriched model of Section 5.1 is another instance (B = the hierarchical field, the perturbation and the cascade weights), so (5.8) and the comparison with ⌊αN⌋ patterns will hold for it without new work. Four perceptron-specific helper lemmas were deleted.
- The perceptron energy has no shared definition in LML today; ch. 2 writes it inline or through the smart path. 14.0 checks whether three users now exist (Talagrand ch. 2, M14, universality). If they do, it introduces one definition and migrates the ch. 2 callers. If they do not, it uses a scoped notation.

- Audit of the runner commits of 18 December (c2399cd9, d2e8f318) against the paper, for duplicates and for generality. Three read-only reviews; no statement contradicts the paper, and the signs and constants of (5.4), (5.7)–(5.12) match.
  - Fixed: `cascadeComparisonFunctional_zero_t_ge` assumed ℓ(h) + ½∑ w\_i q\_i h\_i ≤ S\_q, which the paper derives from the definition of S\_I. New corollary `cascadeComparisonFunctional_isingEntropy_zero_t_ge` with S\_q = S\_I(q) and only the paper's hypotheses (q nondecreasing, q\_0 ≥ 0, S\_I(q) < ∞), through `isStepPath_extendFieldPath` and `integral_stepPath_extendFieldPath_mul`. The general form is kept (S\_q a parameter). The top-face bound's `0 ≤ S_q` is `isingEntropy_nonneg` and is noted in its docstring.
  - Fixed: Lemma 5.5 (`abs_perturbation_defect_le_of_second_difference`) and `abs_enriched_ghirlandaGuerra_defect_le` assumed `0 < b q` for every q. They now need `0 ≤ b q` and `0 < b p` at the tested index, so the paper's weights (zero beyond N) are allowed.
  - Fixed, duplicates: the Poisson t-derivative of the enriched model is now `hasDerivAt_integral_poissonMeasure_log_sum_exp_add_sum_range`; `hmemLp_u` is `memLp_two_log_sum_exp_add_sum_range_prod` (about 55 lines); `isClosed_monotone`; `dotProduct_units_cast_self`, `inv_mul_units_dotProduct_self`, `abs_inv_mul_units_dotProduct_le_one` from `SpinGlasses/Basic.lean`; Mathlib's `hasDerivWithinAt_Ici_of_tendsto_deriv` replaces a mean value argument in `CovarianceDependence.lean`; `Set.Ici_sdiff_left` (three copies); new `Real.abs_log_sum_le_abs_log_of_hasSum_one` (`LogTsum.lean`) replaces two copies of a pointwise bound; one `IsStepPath` construction reused.
  - Generalized: `variance_le_mul_variance_natCast_of_abs_succ_sub_le` and `variance_prod_le_of_abs_succ_sub_le` hold for any law of the count with a finite second moment; the Poisson lemmas are corollaries.
  - Recorded: the docstrings of (5.8) and (5.9) now say what is proved (the step before (5.8); J\_N with parameters S\_q, V\_q, penalty weights, finitely many free coordinates); the differences of the perturbation from (5.2) (all pairs (p, d), the constant monomial, any summable b ≥ 0, the shifted T) and why they are harmless are in the module docstring of `EnrichedModel.lean` and in `rem:pp:enriched-model-diff`, now in the errata section.
  - Fixed (2026-12-18):
    - Item 1: `cascadeComparisonFunctional` now uses `Function.extend` with `enum : Fin m ↪ ℕ × ℕ`, inlined cascade weights, and shared `abs_extend_perturbation_le_two` / `abs_extend_perturbation_sub_le_dist`.
    - Item 2: `MomentCriterion.lean` now proves `ghirlandaGuerra_pi_of_integral_prod_pow_mul_pow`, `integral_pi_prod_pow_mul_pow_eq_of_tendsto`, and `ghirlandaGuerra_pi_of_tendsto` for arrays in `ι → ℝ` (`Fintype ι`), deriving the scalar (`Unit`) and pair (`Bool`) versions as corollaries.
    - Item 5: `Variance.lean` extracts `ae_memLp_two_and_memLp_two_integral_prod_right`, uses it in `variance_prod_eq` and `variance_prod_le_add_integral_variance`, and cites `TauCeti.Probability.evariance_prod_le`.
    - Item 7: `PoissonCloudLogPartition.lean` extracts `abs_log_sum_exp_add_sum_range_sub_zero_le` and reuses it in `integrable_log_sum_exp_add_sum_range`, `memLp_two_log_sum_exp_add_sum_range`, and `memLp_two_log_sum_exp_add_sum_range_prod`.
    - Item 3: unified `treeGramVec` and `hierarchicalFieldVec` through a single `weightedTreeVec` and `dotProduct_weightedTreeVec` in `EnrichedModel.lean`, and simplified `hcard` in `dotProduct_treeGramVec` via `Fin.card_Iio`.
    - Item 4 (partial): extracted private `memLp_two_baseLogPartition`, `aemeasurable_patternTerm`, and `norm_integral_enrichedLogPartition_succ_sub_le` in `EnrichedModel.lean` and used them in `hasDerivAt_integral_poissonMeasure_enrichedLogPartition` and `abs_enrichedMeanLogPartition_sub_t_le`.
    - Wrappers (Task 2): removed `shiftedTreeOverlap`, `leafPrefixes`, `JointPerturbIndex`, `fieldDisorderLaw`, `jointPerturbLaw`, `enrichedJointOverlap`, `enrichedGibbs` in `EnrichedModel.lean` (replaced the two disorder laws with `scoped notation "fieldLaw[N, L]"` and `scoped notation "perturbLaw[N, L]"`). Kept `extendFieldPath` (used in 10+ statements and proofs in `CascadeEnrichedModel.lean`, with `isStepPath_extendFieldPath` and `integral_stepPath_extendFieldPath_mul`), type abbreviations (`TreeGramIndex`, `FieldDisorder`, `JointPerturbDisorder`), Gram vectors, model objects, and `truncatedCascadeWeight`.
    - Item 8: extracted `norm_integral_poissonMeasure_add_mean_sub_le_of_bound` in `MeanContinuity.lean` and derived both `norm_integral_poissonMeasure_add_mean_sub_le` (`MeanContinuity.lean`) and `norm_integral_poissonMeasure_sub_integral_poissonMeasure_le_of_norm_succ_sub_le` (`Shift.lean`) from it.
    - Item 9: unified `integrable_log_toReal_of_tail` / `memLp_two_log_toReal_of_tail` via `memLp_log_toReal_of_tail` (`LogSum.lean`), `integrable_log_lintegral_of_blocks` / `memLp_two_log_lintegral_of_blocks` via `memLp_log_lintegral_of_blocks` (`LogSum.lean`), and `HasLaw.integrable_log_tsum` / `HasLaw.memLp_two_log_tsum` via `HasLaw.memLp_log_tsum` (`RankedPointsMarks.lean`).
  - Open, to do (in order of value):
    4. (Remaining) Deduplicate remaining `have`s in `EnrichedModel.lean` (reordering equivalence, Gaussian law covariance export) and `CascadeEnrichedModel.lean` (`hfull_int`, restriction map `e`, pulling a constant out of `log ∑ exp`).
    6. `variance_log_sum_exp_add_sum_le_of_abs_le` belongs with `IndependentEnergyTerms.lean`; comparing with the free energy without one term gives C²|ι| instead of 2C²|ι|; a general bounded-differences Efron–Stein lemma is missing from the library.
    10. Model-free lemmas in perceptron files: `truncatedCascadeWeight` and the cascade-weight integrability lemmas belong in `RuelleCascade/`; `integral_spin_mul_indicator_tree_ge_eq_tail_integral` next to `Synchronization.lean`; `hasDerivWithinAt_Ici_enrichedMeanLogPartition_h` and two other fixed-weight lemmas belong in `EnrichedModel.lean` (for any leaf type `V`); the right derivative of an integral with a dominated slope is a general lemma.
    11. `tendsto_integral_neg_log_sum_cascadeWeight` is a special case of `integrable_log_tsum_and_tendsto_integral_log_sum` (`LogTsum.lean`) once the summability of the mean weights is shown.
    12. Long proofs: `abs_enrichedMeanLogPartition_sub_hu_le` (about 250 lines), `abs_enriched_ghirlandaGuerra_defect_le` (200), `hasDerivWithinAt_Ici_enrichedMeanLogPartition_h` (210), `enrichedMeanLogPartition_zero_t_zero_u_le_siteField` (140), and six more over 80 lines. Items 4 and 10 remove much of this.
    13. Thin wrappers: see the runner prompt (task 1); `penalty_le_of_min_and_abs_sub_le` and `second_difference_le_of_isMinOn_quadratic` are single `linarith` steps, and the second does not assume `IsMinOn`.
  - Kept, with reasons: `abs_perceptronFreeEnergy_succ_sub_le` (the paper's "one pattern changes X₀ by at most ‖f‖∞", cited in the blueprint); `0 ∈ L` (needed to dominate −log ∑\_L v by \|log v₀\|; `L.Nonempty` would need the integrability of log u\_n for every ranked n); `hB0` in `variance_prod_poissonMeasure_log_sum_exp_add_sum_range_le` (not implied by the variance bound, since `Var` is 0 when the variance is infinite); `Fin r → ℕ` leaves in the cascade-averaged file (`labelLaw` and `cascadeLaw` use them); `Fin N → ℤˣ` spins (the model; the `Basic.lean` lemmas already allow any index type, so this is cheap if a caller appears).

**3. Files and names describe content.** Proposed layout under `SpinGlasses/`:

- M14 in `Perceptron/ParisiFormula/`: `IsingEntropy.lean`, `VariationalFormula.lean`, `MarkedCascades.lean`, `ContactPointUpperBound.lean`, `RestoredPatterns.lean`, `CavityLowerBound.lean`, `BoundedActivations.lean`.
- M12 in `ATLine/`: `CoupledPressureBound.lean`, `OneStepFlatness.lean`, `OverlapTailBound.lean`, `CavityBootstrap.lean`, `ReplicaSymmetricRegion.lean`.
- Theorem names state the conclusion, never a paper number. For example, `tendsto_pressure_perceptronVariationalValue` for OpenAI Thm 2.3, and `freeEnergy_eq_replicaSymmetric_of_stabilityIndex_le_one` for Lopatto Thm 1.1. Paper numbers go in docstrings and in `\talsource`-style references.
- Banned suffixes (`_main`, `_aux`, `_core`, …) also apply to anything adapted from RSAT, whose `strictAT_main` would need renaming.

**4. Proofs read like the paper.** Each numbered step of OpenAI §§3–8, Kusuoka–Nakajima §§2–5 and Lopatto §§3–6 becomes its own lemma, with only the hypotheses it uses. Main proofs cite these steps and stay under about 50 lines. Computations are `calc` blocks. The two halves of OpenAI’s argument that mirror each other share one lemma, parameterized by the varying part. The same applies to Kusuoka–Nakajima’s two directions in s, which are proved by one Gronwall lemma.

**5. Hypotheses audited against the source.** For every main theorem, the stage’s report and a blueprint remark answer the four questions of the conventions:

1. Does the paper assume each Lean hypothesis?
2. Is each one needed, or can it be weakened?
3. Does Lean prove something stronger or shorter?
4. Is every difference recorded, including normalization: uniform versus counting measure, N versus N + 1 spins, ⌊αN⌋, open versus closed ranges?

The hypothesis table above is the starting list. Activation bounds such as `SmartPathPotential` appear only in corollaries. Integrability and positivity facts needed to make sense of a logarithm or integral are proved, not assumed. Findings about the papers go into an “Errata and differences” section kept last in each new chapter, as for Talagrand.

**External code.**

- RSAT and OpenAI’s Lean files are read as guides, never copied wholesale. Their definitions differ from LML’s (`Fin N → Bool` spins, a countable Gaussian product space, Brownian paths).
- RSAT uses `native_decide`. That adds the `Lean.ofReduceBool` axiom, which LML’s audit (only `propext`, `Classical.choice`, `Quot.sound`) rejects. Replace those steps by `decide` or `norm_num`.
- LML itself uses no `native_decide`: the word occurs only in comments in `Optimization/Renormalization/`.

**Blueprint and verification.**

- New chapters: `spinglasses_perceptron_parisi.tex` and `spinglasses_at_line.tex`. They are not Talagrand chapters, so the Typst book converter does not apply, but the proof style of the perceptron chapter does: named objects, numbered steps, a display per step, and only what the Lean proof does.
- New proofs are developed in scratch `module` files outside `LeanMachineLearning/`, because the working tree is committed automatically. A library file is moved in only once it compiles without `sorry`.
- Each stage ends with `lake build` of the touched modules, `#print axioms`, the two blueprint checkers and the naming grep. A `VerifyRepository` run comes once the stage’s Lean work is done. The status lines in this plan record declaration names, exact hypotheses, the Git revision and log paths.

### Review of the commits up to 3924accb (2026-12-19)

Scope: the M14 commits ce171902, 18dc35a6, f9b5bb0f, c2399cd9, d2e8f318, 1567ea8a and 3924accb. The first six were audited on 18 December (entry "Audit of the runner commits of 18 December" above), so this review concentrates on 3924accb. The code was read against the paper (text file, lines 1549–1700) and searched with Octo (scope `repo:anhhuyalex/LML`, served revision 3924accb, and Mathlib v4.37.0-rc1) and with `grep`. Nothing was compiled.

**Plan conformance.**

- d2e8f318 and 1567ea8a follow the recommended design (finitely many leaves, a Poisson number of patterns) in the planned order.
- 3924accb does the planned next step, the passage L ↑ ℕ^r for fixed N. `CascadeTruncationLimit.lean` proves the limits of the mean pressure (`tendsto_cascadeTruncatedMeanLogPartition`), of every bounded Gibbs average of finitely many replicas (`tendsto_cascade_integral_gibbs_replica`), of the t-derivative (`tendsto_cascade_time_derivative`) and of the L¹ deviation at a fixed cascade realization (`tendsto_integral_abs_enrichedLogPartition_sub_mean`). The same commit closes the audit items 1, 2, 3, 5, 7, 8 and 9, part of 4, and the wrapper removal, and it generalizes the fixed-weight lemmas of `EnrichedModel.lean` to any leaf type `V`.
- `FullCascadeInvariance.lean` is unfinished. It has never been compiled and is not registered. Its module docstring announces `variance_fullCascade_logPartition_le` (Lemma 5.2), which is not in the file.
- The two new files describe the same model. `measurePreserving_assembleFullDisorder` maps the vertex marks onto `fullFieldLaw[r, N] ⊗ fullPerturbLaw[r, N]`, the law used in `CascadeTruncationLimit.lean`. The left side of `fullCascade_treeOverlap_ge_eq` is exactly the limit in `tendsto_cascade_integral_gibbs_replica` with `J = Fin 2` and Φ the indicator of `k ≤ γ¹ ∧ γ²`. The field matches the paper (lines 1575–1580: a root increment of variance h₀ and vertex increments of variance hᵢ − hᵢ₋₁). The perturbation uses the shifted tree overlap (ℓ + 1)/(r + 1), which is already recorded in `rem:pp:enriched-model-diff`. (5.5) is stated in cumulative form, P(γ¹ ∧ γ² ≥ k) = 1 − ζ(k − 1). This is equivalent to the paper's E⟨1{γ¹ ∧ γ² = i}⟩ = wᵢ, because Lean's `ζ p` is the paper's ζ\_{p+1}. The Lean hypotheses are weaker than the paper's: bounded measurable f instead of smooth f with compact support, and any summable b ≥ 0 with \|u\| ≤ K instead of (5.2).
- Not part of this plan: a51fefad, 2102e998 and cc5a985e (clean-up of Talagrand Chapter 1), b46ed68c (Theorem 1.9.6, the first row of the hypothesis table, done), and the Krzakala–Zdeborová commits (reviewed in `docs/Zdeborova_plan.md`).

**A gap in the design of Proposition 5.1 (settle it before task 3).** The L¹ deviation proved so far is taken at a fixed cascade realization: the mean is over the pattern count, the fields, the perturbations and the patterns only. The paper's Ghirlanda–Guerra identities hold for E⟨·⟩ with E over all the disorder, cascade included. Identities proved at a fixed cascade and then averaged over it differ from those by the covariance, over the cascade, of the conditional Gibbs averages. The model-free lemma `abs_perturbation_defect_le_of_second_difference` (`ContactPointPerturbation.lean`) takes any base law P₀, so no new theory is needed. Take P₀ to include `cascadeLaw(ζ)` and put the logarithm of the truncated weight into the base energy H. The input `hv` of that lemma is then the L¹ deviation over all the disorder. Bounding it needs the cascade part of Lemma 5.2: in the paper, E[(L\_N − X₀)² | root data] ≤ C\_ζ. The work is in three steps:
  (a) state the deviation limit with the mean over the cascade, the count and the disorder jointly, against `cascadeTruncatedMeanLogPartition`. **Done 2026-12-19** in `FullCascadeVariance.lean` (blueprint `thm:pp:truncated-deviation`): `eventually_integral_abs_cascade_enrichedLogPartition_sub_le` gives, for every ε > 0 and all large finite L, E|L\_{N,L} − cascadeTruncatedMeanLogPartition| ≤ √(N h\_r + K² ∑ b² + 2C²Nt) + 2√(Var log W) + ε over the cascade, the count, the disorder and the patterns; `memLp_two_cascade_enrichedLogPartition_truncatedCascadeWeight` and `integral_cascade_enrichedLogPartition_truncatedCascadeWeight` give the joint square integrability and identify the joint mean. The route below was followed, centred directly at the joint mean (so no factor 2 is lost); the split uses the existing `integral_norm_sub_integral_prod_le` (MeanAbsoluteDeviation.lean). New general lemmas: `tendsto_integral_norm_sub_integral_of_ae_tendsto` (bounded convergence of the mean absolute deviation, normed values, finite measure), `memLp_two_prod_of_ae_variance_le` (converse of `ae_memLp_two_and_memLp_two_integral_prod_right`), `measurable_enrichedBaseEnergy_uncurry` and `measurable_enrichedLogPartition_uncurry` (weights depending measurably on a parameter; the fixed-weight `measurable_enrichedBaseEnergy` is now its corollary and the duplicated `hjoint` block in `measurable_enrichedMeanLogPartition_truncatedCascadeWeight` is gone), `integral_abs_enrichedLogPartition_sub_le_poisson`, `integral_abs_integral_log_tsum_fullLeafEnergy_sub_le`, and `ae_cascadeLaw_cascadeWeight_pos_and_hasSum` (replaces 14 calls of `ae_cascadeWeight_pos_and_hasSum … (HasLaw.id (μ := cascadeLaw(ζ)))`, which left `id u_c` in hypotheses and broke rewrites);
  (b) prove the full-cascade variance bound with `variance_prod_eq`, `variance_enrichedLogPartition_poisson_le` and `memLp_two_and_variance_log_tsum_cascade_mul_le`. **Done 2026-12-19** in `FullCascadeVariance.lean` (blueprint `thm:pp:full-cascade-variance`): `memLp_two_and_variance_cascade_log_tsum_fullLeafEnergy_le` gives Var ≤ N h\_r + K² ∑ b² + 2C²Nt + 4 Var(log W) over the cascade, the count, the disorder and the patterns. Route: at a fixed cascade, the finite-leaf bound passes to the limit by `evariance_le_liminf_of_ae_tendsto` (no positivity or normalization of the weights is needed at finite L); the cascade part averages out the root data and the vertex marks (`variance_integral_prod_right_le`, new `variance_integral_prod_right_le_variance`) and applies `memLp_two_and_variance_log_tsum_cascade_mul_le` at almost every root datum (new `ae_lintegral_leafSpinPartition_lt_top_prod`, with the general `Measure.ae_prod_of_forall_ae` for a countable first factor);
  (c) derive the defect bound for the cascade-averaged model from the model-free lemma, not from the fixed-weight `abs_enriched_ghirlandaGuerra_defect_le`. **Done 2026-12-19** (blueprint `thm:pp:cascade-gg-defect`): `abs_enriched_ghirlandaGuerra_defect_le_of_random_weights` (EnrichedModel) is the old proof with the base space `μ ⊗ (Po ⊗ (field ⊗ patterns))` for weights `w ω_c` depending measurably on a parameter with any probability law `μ`; its hypotheses are joint integrability, the joint deviation bound `v` at `u_p`, `u_p ± s`, and the joint second difference `κ` (the hypotheses `|u_p ± s| ≤ K` are not needed there). The fixed-weight `abs_enriched_ghirlandaGuerra_defect_le` keeps its statement and is now the case `μ = dirac ()` (via `Measure.dirac_prod` and `measurableEmbedding_prodMk_left`). `eventually_abs_cascade_enriched_ghirlandaGuerra_defect_le` (FullCascadeVariance) applies it with `μ = cascadeLaw(ζ)`, `w = truncatedCascadeWeight L` and step (a) at the three parameter vectors: for all large L the cascade-averaged defect is at most (log 2 + Δ²\_L + 3(√(N h\_r + K² ∑ b² + 2C²Nt) + 2√(Var log W) + ε)) / (s u\_p b\_p²), with Δ²\_L the second difference of `cascadeTruncatedMeanLogPartition`. The proof body of the random-weight theorem is 80 lines (one reordering plus one application of the model-free lemma, as before); the reordering differs from the one in `enrichedMeanLogPartition_mem_Icc_of_perturbation`, so there was no shared equivalence to extract.
  Planned route for (a) at finite L, which avoids a second limit theorem: for any constant c, E|F\_L − c| ≤ E\_u E|F\_L − m\_L(u)| + E\_u|m\_L(u) − c|, where m\_L(u) is the mean at the cascade realization u. The first term is at most √(N h\_r + K² ∑ b² + 2C²Nt) by `variance_enrichedLogPartition_poisson_le` and `integral_abs_sub_integral_le_sqrt_variance`. The second tends, by dominated convergence (`tendsto_enrichedMeanLogPartition_truncatedCascadeWeight`, uniform bound `abs_enrichedMeanLogPartition_le_of_prob`), to E|m(u) − c|, which is at most 2√(Var log W) for c = E m by `variance_integral_log_tsum_fullLeafEnergy_le`. The defect lemma needs the deviation from the mean, which is at most twice the deviation from any constant.

**Conventions broken in the new code.**

- `let` in statements. Every main theorem of `CascadeTruncationLimit.lean` (from `hasGaussianLaw_fullRandomField` on) and of `FullCascadeInvariance.lean` has one, and so do `variance_enrichedLogPartition_poisson_le` and `abs_enriched_ghirlandaGuerra_defect_le` in `EnrichedModel.lean`. The pattern law `Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1` is written out about 40 times in the four files. Fix: add one scoped notation `patternLaw[N]` next to `fieldLaw[N, L]` and write the product measures inline. Effort S–M (mechanical).
- `unfold`: 1 in `EnrichedModel.lean`, 9 in `CascadeEnrichedModel.lean`, 3 in `CascadeTruncationLimit.lean`, 7 in `FullCascadeInvariance.lean`. Add `_def` lemmas (`enrichedBaseEnergy_def`, `enrichedLogPartition_def`, `enrichedMeanLogPartition_def`, `cascadeTruncatedMeanLogPartition_def`), or use `fun_prop` where the `unfold` only serves a measurability goal. Effort S.
- `classical` appears three times in `CascadeTruncationLimit.lean` and twice in `CascadeEnrichedModel.lean`. The membership tests are on types that have `DecidableEq` instances. Delete each one, rebuild, and keep it only if the proof fails. Effort S.
- Proofs longer than 80 lines: nine in `CascadeTruncationLimit.lean` (the longest are `integral_abs_enrichedLogPartition_sub_mean_le_n` with 211 lines, `tendsto_integral_abs_enrichedLogPartition_sub_full_n` 179, `tendsto_cascade_integral_gibbs_replica` 171, `tendsto_integral_gibbs_replica_truncatedCascadeWeight` 170 and `tendsto_cascade_time_derivative` 165). Six in `FullCascadeInvariance.lean` (`fullCascade_treeOverlap_ge_eq_fixed` 207, `measurePreserving_assembleFullDisorder` 174, `integral_cascade_block_sq_div_eq` 132). Items C1–C7 below remove most of this length.
- Docstrings. "untitled" should read "untilted" in `integral_tilted_cascade_overlap_ge` (`ParisiRecursion.lean`) and in `integral_cascade_block_sq_div_eq` ("Untitled cascade block-sum identity"). The comments in `ae_lintegral_leafSpinPartition_lt_top` end with "!". The "Helper:" docstrings of private lemmas should say what the lemma proves.

**Reuse and refactoring to-dos.** For each item: the file and declaration, what to do, the existing lemma to reuse, and the effort.

- C1. `FullCascadeInvariance.lean`, `abs_tsum_twoReplica_overlap_le_one` (60 lines). Its main case is `abs_tsum_prod_pi_mul_le_bound` (`ForMathlib/Topology/Algebra/InfiniteSum/PiProd.lean`) with the weights w x / Z. The integrability of such replica averages is `ProbabilityTheory.integrable_tsum_prod_div_tsum_mul` (`ForMathlib/Probability/ReplicaSeries.lean`). Effort S.
- C2. `CascadeTruncationLimit.lean`, `tendsto_integral_gibbs_replica_truncatedCascadeWeight`, the block `hbound` (about 45 lines): the same lemma `abs_tsum_prod_pi_mul_le_bound`, with the weights `if x ∈ univ ×ˢ L then g x / Z_L else 0`. Effort S.
- C3. `FullCascadeInvariance.lean`, `integral_cascade_block_sq_div_eq`. Its inner block `hnn` repeats, step by step, the private `ennreal_block_sq_div_eq_tsum_overlap` written below it. Move the private lemma up and call it. The three block-sum lemmas (with `ennreal_block_sq_div_le_one`) do not involve the perceptron. Move them to `RuelleCascade/GhirlandaGuerra.lean`, next to `measureReal_cascade_lt_overlap`. Then `integral_tilted_cascade_overlap_ge` can state the value `if k = 0 then 1 else 1 - ζ (k - 1)` directly. Effort S–M.
- C4. `FullCascadeInvariance.lean`: the inline Fubini statements `hfubini` and `hfubini2` (28 and 22 lines, about three probability measures and a bounded integrand). Make them one lemma in `ForMathlib/MeasureTheory/Integral/`: for f integrable on A × (B × C), the iterated integrals in the orders (a, (b, c)) and (b, (a, c)) agree. Prove it with `integral_prod` and the measure-preserving equivalences `MeasurableEquiv.prodAssoc` and `prodComm`. The bounded case then follows with `MeasureTheory.integrable_of_measurable_bound` (`IntegrableOfBound.lean`). Octo found only the two-factor versions (`integral_integral_swap`, `integral_prod_symm`) in Mathlib. Effort S.
- C5. Boilerplate for bounded integrands.
  - The pattern `norm_integral_le_of_norm_le_const …; rwa [probReal_univ, one_mul]` (7 copies) is `MeasureTheory.norm_integral_le_of_forall_norm_le` (`TiltedBound.lean`).
  - `Integrable.of_bound … (by rw [Real.norm_eq_abs] …)` is `integrable_of_measurable_bound`.
  - `hint_un` in `fullCascade_treeOverlap_ge_eq` is `integrable_integral_of_bound`.
  - Effort S.
- C6. Measurability.
  - The sum ω ↦ ∑\_{j<n} f(x̂ · ω.2 j) is shown measurable inline 21 times in `CascadeTruncationLimit.lean`, 8 times in `EnrichedModel.lean` and 3 times in `CascadeEnrichedModel.lean`, although `EnrichedModel.lean` has the private `aemeasurable_patternTerm`. Make that lemma public (measurable, not only a.e.) and use it everywhere.
  - In `FullCascadeInvariance.lean` the measurability of the path field is proved three times (`measurable_pathRandomField`, `hmeas_prod`, `hmeas_spin`). Prove joint measurability in (η₀, θ) once and compose it with `leafLabel`.
  - The 13-line block `hcw` (measurability of the cascade weight) is `by fun_prop`, as in `measurable_truncatedCascadeWeight`.
  - The private `measurable_fullLeafEnergy` belongs next to `fullLeafEnergy` in `CascadeTruncationLimit.lean`, and should be public.
  - Effort S–M.
- C7. The bound \|g n − g 0\| ≤ C n is proved by induction three more times: `hdiff` in `tendsto_enrichedMeanLogPartition_truncatedCascadeWeight`, `hdiff_n` in `integral_abs_enrichedLogPartition_sub_mean_le_n`, and `hstep` in `hasDerivWithinAt_Ici_enrichedMeanLogPartition_h` (`CascadeEnrichedModel.lean`, lines 1066–1087). The last one is literally `abs_log_sum_exp_add_sum_range_sub_zero_le` (`PoissonCloudLogPartition.lean`). Add its integral form next to `abs_integral_log_sum_exp_add_sum_range_succ_sub_le`, proved by `LipschitzWith.dist_le_mul` applied to `lipschitzWith_of_norm_succ_sub_le` (`Shift.lean`), and derive the pointwise form the same way. The two copies of \|∫ L\_n\| ≤ B + C n in `CascadeTruncationLimit.lean` then become one lemma. Effort S.
- C8. `vertexMarkLaw` is a one-line product of two standard Gaussian laws. Replace it by a scoped notation, like `fieldLaw[N, L]`; the probability instance then comes for free. `pathRandomField` repeats the formula of `fullRandomField` with the marks along one branch. Consider defining `fullRandomField` through `pathRandomField`, so that `fullRandomField_assembleFullDisorder` becomes definitional and the formula exists once. Effort S.
- C9. Old item 10 continued: `truncatedCascadeWeight`, `integrable_log_cascadeWeight_zero`, `integrable_neg_log_sum_cascadeWeight` and `tendsto_integral_neg_log_sum_cascadeWeight` (`CascadeEnrichedModel.lean`) belong in `RuelleCascade/`, together with the block-sum lemmas of C3. Effort M.
- C10. `parisiRecursionENNReal` (`ParisiRecursion.lean`) is a second recursion next to `parisiRecursion`. Keep it: it is a genuine construction, for any measures τ and with values in [0, ∞], and `integral_tilted_cascade_overlap_ge` takes the recursion as a hypothesis. Its docstring should say how it relates to `parisiRecursion` (Gaussian τ, Y = exp of the real recursion). Low value.

**Next steps for the student, in order.**

1. Compile `FullCascadeInvariance.lean`. While fixing the errors, apply C1, C3, C4 and C5 (together about 250 lines fewer). Remove the `let`s, register the file by hand, and add the blueprint node and the `lean_decls` entries.
2. Add the corollary that joins `tendsto_cascade_integral_gibbs_replica` (with `J = Fin 2` and Φ the indicator) and `fullCascade_treeOverlap_ge_eq`: the truncated tree-overlap law tends to 1 − ζ(k − 1). This is the (5.5) up to 1/N that task 2 of the runner prompt needs.
3. Steps (a)–(c) of the gap paragraph above: Lemma 5.2 over all the disorder (done, step (b)), the deviation over all the disorder (done, step (a)), and the cascade-averaged defect bound (done, step (c)). Steps (i)–(iv)(first half) of the design note below are **done 2026-12-19**; see the status paragraph there.
4. Then the choice of L\_N and Proposition 5.1. Do C2 and C6–C9 when the files are touched anyway.
   *Design note for step 4 (2026-12-19).* The threshold for L in `eventually_integral_abs_cascade_enrichedLogPartition_sub_le` depends on the parameters (t, h, u), but the minimizer of `cascadeComparisonFunctional` depends on L, so L\_N cannot be chosen from the pointwise statement. Planned route: (i) show that the cascade deviation D\_L(x) = E\_{u\_c}|m\_L(u\_c, x) − E m\_L(x)| is Lipschitz in x = (t, h, u) on the box, uniformly in L, from the pathwise bounds behind `abs_enrichedMeanLogPartition_sub_t_le` and `abs_enrichedMeanLogPartition_sub_hu_le` (|D\_L(x) − D\_L(x')| ≤ 2 E|m\_L(x) − m\_L(x')|); (ii) pointwise convergence plus equicontinuity on the compact box gives uniform convergence (Mathlib's `EquicontinuousOn.tendsto_uniformOnFun_iff_pi'` or a direct finite-net argument), so for large L the step (a) bound holds at every x of the box at once; (iii) at a minimizer x\_L of J\_L whose coordinate u\_j ± s stays in [1, 2], minimality gives Δ²\_L ≤ 2 N pen\_j s² (one `linarith` from J(x ± s e\_j) ≥ J(x), with `Function.extend` of an updated vector equal to the update of the extension at `enum j`); (iv) feed both into `eventually_abs_cascade_enriched_ghirlandaGuerra_defect_le` (restated uniformly) and choose L\_N with the error below 1/N.

   *Status 2026-12-19.* Done, all in `FullCascadeVariance.lean` unless noted, and all with only the standard axioms:
   - Step (a) is split into a deterministic bound at every L, `integral_abs_cascade_enrichedLogPartition_sub_le_add` (E|F\_L − c̄| ≤ √V + D\_L), and the pointwise limit `eventually_integral_abs_cascade_enrichedMeanLogPartition_sub_le` (D\_L ≤ 2√Var log W + ε for large L). `eventually_integral_abs_cascade_enrichedLogPartition_sub_le` is now an 8-line corollary.
   - (i) `integral_abs_cascade_enrichedMeanLogPartition_sub_le_add_mul_dist`: D\_L(x) ≤ D\_L(y) + 2(CN + 3/2 N + 4∑b²)·dist x y on the box, for every nonempty L. It uses the box Lipschitz bounds `abs_enrichedMeanLogPartition_sub_le_mul_dist` (`EnrichedModel.lean`) and `abs_cascadeTruncatedMeanLogPartition_sub_le_mul_dist` (`CascadeEnrichedModel.lean`).
   - (ii) New general lemma `IsCompact.eventually_forall_le_add` (`ForMathlib/Topology/MetricSpace/EventuallyUniformOnCompact.lean`): a one-sided Lipschitz family with pointwise eventual upper bounds on a compact set is eventually bounded uniformly, up to ε. Mathlib's Ascoli lemmas need convergence to a limit function, so they were not used. Applied in `eventually_forall_comparisonBox_integral_abs_cascade_enrichedMeanLogPartition_sub_le`.
   - (iii) `cascadeComparisonFunctional_update_sub` and `second_difference_cascadeTruncatedMeanLogPartition_le` (`CascadeEnrichedModel.lean`). The hypothesis is only J(x) ≤ J(x ± s e\_j), not minimality on a box. `update_mem_comparisonBox` (`EnrichedModel.lean`) gives the box membership of the displaced points.
   - (iv), first half. Step (c) is split into the fixed-L lemma `abs_cascade_enriched_ghirlandaGuerra_defect_le` (any joint deviation bound D at u and u ± s e\_p). The pointwise `eventually_abs_cascade_enriched_ghirlandaGuerra_defect_le` is now a corollary. The uniform form is `eventually_forall_comparisonBox_abs_cascade_enriched_ghirlandaGuerra_defect_le`, and the minimizer form is `eventually_forall_isMinOn_abs_cascade_enriched_ghirlandaGuerra_defect_le`: for all large L, at every minimizer x of J\_L on the box and every j with 1 ≤ v\_j − s, v\_j + s ≤ 2 and b\_{enum j} > 0, the defect is at most (log 2 + 2N pen\_j s² + 3(√(N h\_r + 4∑b² + 2C²Nt) + 2√Var log W + ε))/(s v\_j b²\_{enum j}).
   - Deduplication: the idiom `eventually_ge_atTop {0}` followed by `Finset.singleton_subset_iff.1 hL` (20 copies in `CascadeTruncationLimit.lean`, `FullCascadeVariance.lean`, `ParisiDifferentiability.lean`, `WeightedSetInterpolation.lean`) is replaced by Mathlib's `Filter.eventually_finset_mem_atTop`, which gives the membership directly.
   - Kept: the uniform defect theorem is 103 lines, but 45 of them are the statement (the defect expression with three Gibbs integrals). The proof is about 55 lines.

   *Remaining for Proposition 5.1.* (a) Choose L\_N and s\_N; the threshold for L is now uniform over the box, so a single L\_N per N works. (b) The bound (5.12) at fixed N is **done 2026-12-19**: `sum_penalty_le_of_le_cascadeComparisonFunctional` (`CascadeEnrichedModel.lean`) gives ∑ pen\_j (v\_j − 3/2)² ≤ 2(∑ b²)/N whenever J(x) ≤ J(t, h, 3/2·1). With it, `eventually_forall_isMinOn_abs_cascade_enriched_ghirlandaGuerra_defect_le_of_penalty` (`FullCascadeVariance.lean`) replaces the hypotheses 1 ≤ v\_j − s, v\_j + s ≤ 2 by 0 < pen\_j, s ≤ 1/2 and 2(∑ b²)/N ≤ pen\_j (1/2 − s)², which do not mention the minimizer. `0 < pen_j` is a hypothesis because the repository has no lemma giving summability of b² from that of b (the paper's 2^{-j} are positive). `cascadeComparisonFunctional_update_sub` is now derived from the new general `cascadeComparisonFunctional_perturbation_sub`. Still open: fixing the N-dependence of b and pen (the paper's e\_N), so that s\_N = N^{-1/4} satisfies the penalty condition for each fixed j and large N. (c) Make the defect bound o(1) along N: with s\_N = N^{-1/4} and the paper's scale b\_{enum j} = √N e\_N 2^{-j} (its a\_{N,j}, e\_N = N^{-1/16}), the numerator log 2 + 2N pen\_j s² + 3D is O(√N) and the denominator s v\_j b² is of order N^{5/8}, so the bound should be O(N^{-1/8}). This estimate is not yet checked in Lean. The paper's route through (5.13)–(5.19) is not needed: the contact-point theorem (`mul_abs_gibbs_replica_defect_le_of_second_difference`) already gives the finite-N defect from the second difference and the deviation. Then pass to subsequential limits of the arrays. (d) Lemma 5.6 and the derivative contradiction.

   *Overlap-array form (done 2026-12-19).* `eventually_forall_isMinOn_abs_overlapArray_ghirlandaGuerra_defect_le` (`FullCascadeVariance.lean`) states the defect bound for the law Λ of the sampled array of pairs (R, T), averaged over the cascade and the rest of the disorder, in exactly the form of the hypothesis of `ghirlandaGuerra_prod_of_tendsto` (`MomentCriterion.lean`), for every n, k and test monomial. It goes through the generic `integral_pi_ghirlandaGuerra_defect_eq` (`RandomMeasure.lean`), which already allowed a kernel with values in any measurable space, so no new array machinery was needed. To make one L work for all test functions, the replica type R and the index r₀ now sit inside the `∀ᶠ L` of the three uniform defect theorems (the threshold never depended on them). New supporting lemmas: `measurable_enrichedEnergy_uncurry` (the energy at a configuration is jointly measurable; `measurable_enrichedLogPartition_uncurry` is now a two-line corollary) and `measurable_enrichedGibbs_uncurry` (`EnrichedModel.lean`); `abs_pow_mul_pow_le_one`, `Finset.abs_prod_pow_le_one`, `Finset.abs_prod_pow_mul_pow_le_one` (`ForMathlib/Algebra/Order/BigOperators/MonomialBound.lean`), which also replace inline proofs in `PerturbedGibbsMeasures.lean` and `GenericModels.lean`.
   *Lemma 5.5 in the limit (done 2026-12-19).* New file `GhirlandaGuerraAtMinimizers.lean`, blueprint node `thm:pp:gg-at-minimizers`. (i) `exists_ghirlandaGuerra_overlapArray_limit_of_isMinOn` (moved from `FullCascadeVariance.lean`) does not fix the scaling: b, pen, enum, s and ε are arbitrary sequences in N. It assumes only that each pair p ≠ (0, 0) is eventually perturbed under the penalty condition and that the defect bound at p, with the box constants H, α and v\_j ≥ 1, tends to 0. It chooses L\_N for N ≠ 0 from the uniform theorem and concludes the joint identities for every weak limit ν of Λ\_N along any filter l ≤ atTop (so subsequences included) via `ghirlandaGuerra_prod_of_tendsto`. The laws Λ\_N enter as a sequence of probability measures equal to the explicit bind-map expression. (ii) `exists_ghirlandaGuerra_overlapArray_limit_of_isMinOn_dyadic` is the paper's perturbation: pairs indexed by `Nat.pair`, b\_N(p) = a\_N 2^{-j} for 1 ≤ j ≤ N and 0 otherwise, pen = 2^{-j}, enum\_N(i) = `Nat.unpair (i + 1)`. b, pen and enum are variables with defining equations, which keeps the statement readable. The amplitude and the step stay general, under four limits: s → 0, a²/N → 0, N s/a² → 0, √N/(s a²) → 0. The helpers are `eventually_dyadic_perturbation_conditions` and `tendsto_dyadic_defect_bound`. (iii) `tendsto_rpow_perturbation_scaling` checks the four limits for a\_N = √N N^{-γ}, s\_N = N^{-β} whenever 0 < γ, 2γ < β, β + 2γ < 1/2. The paper's γ = 1/16, β = 1/4 is one case, and the rate O(N^{-1/8}) of (c) is confirmed. Model-free helpers are in the new `ForMathlib/Analysis/SpecificLimits/GeometricPairing.lean`: `Nat.one_le_pair`, `summable_and_tsum_sq_le_of_abs_le_pow_pair` (∑ b² ≤ 4a²/3 by `Nat.pairEquiv.tsum_eq`) and `abs_le_of_eq_ite_pow_pair`. Deduplication: `abs_prefixOverlap_add_one_div_le_one` (`EnrichedModel.lean`) replaces the inline proof of |T| ≤ 1 in `abs_dotProduct_jointMonomialVec_le_one` (now three lines via `abs_pow_mul_pow_le_one`) and in the overlap-array theorem. Kept as is: the dyadic weights 2^{-j} (generalizing to arbitrary summable positive weights has no caller) and ε\_N = 1 in (ii) (any bounded positive sequence works).
   *Inputs of Lemma 5.6 in the limit (done 2026-12-19).* The conclusion of both Lemma 5.5 theorems now also states that every limit ν is invariant under finite permutations and carried by the arrays whose R and T components are positive semidefinite with diagonal 1. Together with the identities, these are exactly the hypotheses `hgg`, `hexch`, `hpsd`, `hdiag` of `integral_spin_mul_indicator_tree_ge_eq_tail_integral` (`EnrichedModel.lean`). The new `exchangeable_and_ae_posSemidef_of_tendsto_overlapArray` holds for any eventually nonempty leaf sets and any parameters. It rests on `overlapArray_ae_mem_and_exchangeable` (at fixed N, for any measurable family of Gibbs measures) and on two general tools. `ProbabilityTheory.annealed_array` (`GramArrayLaw.lean`) is the generalization of `annealed_gram_array` to kernels with values in any measurable space and any measurable set of arrays that contains all arrays of the kernel; `annealed_gram_array` is now its corollary. `isCompact_setOf_posSemidef_pair_diag_mem` (same file) proves that pair arrays with positive semidefinite components form a compact set, as the image of a product of two elliptopes. The leaf sets of Lemma 5.5 now contain the root leaf 0, so that the Gibbs measures are probability measures.
   *The tree-overlap law (5.5) in the limit (done 2026-12-19).* Both Lemma 5.5 theorems now also conclude `hT`: in every limit ν, the law of T₀₁ is the law of `stepPath (r + 1) cascadePartition[r, ζ] (fun i => i / (r + 1))` at a uniform point. The chain of new results, all in `GhirlandaGuerraAtMinimizers.lean` unless noted: (a) `abs_integral_gibbs_replica_sub_hu_le`, a Lipschitz bound in (h, u) for Gibbs averages of n replicas, with the constant n(2n+1)M(Nδh + 2Kδu∑b²), which does not depend on the leaves; it combines the Gaussian covariance comparison `abs_integral_pi_count_tilted_sub_le_of_covariance` with `abs_enrichedCovariance_sub_le` (made public). (b) `ProbabilityTheory.norm_integral_integral_poissonMeasure_sub_le` (`Poisson/MeanContinuity.lean`), a general bound for Poisson mixtures over an independent parameter, and with it `abs_integral_poisson_gibbs_replica_sub_le` (any measurable random leaf weights) and the box form `abs_integral_poisson_gibbs_replica_sub_le_mul_dist`. (c) `eventually_forall_comparisonBox_abs_cascade_treeOverlap_ge_sub_le`: the truncated (5.5) holds up to ε uniformly on the box for large L, by `IsCompact.eventually_forall_le_add`. (d) The law at fixed N: `MeasureTheory.Measure.integral_bind_infinitePi_count_tilted_pair_eq_sum` (`Gibbs/AnnealedReplicaSymmetry.lean`) computes the annealed law of any finitely-valued statistic of two replicas from its tail probabilities, and `integral_overlapArray_treeOverlap_eq_sum` applies it, with `integral_prod_enrichedGibbs_replica_eq` for the product-to-iterated step. (e) The limit: `MeasureTheory.ProbabilityMeasure.map_eq_sum_dirac_of_tendsto` (`ProbabilityMeasureLimit.lean`) shows that finitely supported laws with converging masses pass to weak limits, and `map_treeOverlap_eq_stepPath_of_tendsto` combines it with `IsStepPath.map_stepPath`. (f) The assembly chooses `L N` with the extra condition that the bound of (c) holds with ε = 1/(N+1) for all k ≤ r. The choice is now made with `choose L hL using ∀ N, ∃ L₀, N ≠ 0 → …`, which removed the dependent `L N hN` and the `generalize` steps. Side changes: the values of the step path in `integral_spin_mul_indicator_tree_ge_eq_tail_integral` are now `i / (r + 1)` instead of `if i = 0 then 0 else i / (r + 1)` (equal at 0), with the new general `isStepPath_natCast_div` (`StepPathRecursion.lean`) in place of an inline construction.
   *Quantile path and tail identity in the limit (done 2026-12-19).* `exists_isQuantilePath_map_fst` (`FreshPattern.lean`): the R-component of a joint law with the identities (via `GhirlandaGuerra.map`), finite-permutation invariance and Gram structure with unit diagonal has a quantile path; the set of positive semidefinite arrays with unit diagonal is measurable as a compact elliptope. `exists_isQuantilePath_integral_spin_mul_indicator_eq` (`GhirlandaGuerraAtMinimizers.lean`) takes exactly the conclusions of the Lemma 5.5 theorems and gives p together with the tail identity ∫ R₀₁ 1{T₀₁ ≥ (j+1)/(r+1)} dν = ∫ p over [ζ_{j-1}, 1].
   *Duplicate search for the 2026-12-19 lemmas (Octo, 2026-12-20).* No duplicates were found. `norm_integral_integral_poissonMeasure_sub_le` is the mixed form of `norm_integral_poissonMeasure_sub_le` and is proved from it. `map_eq_sum_dirac_of_tendsto` has no counterpart (the nearest are `map_sum_dirac` and `map_eq_of_tendsto`, which say different things). The Lipschitz bound in (h, u) already reuses `abs_integral_pi_count_tilted_sub_le_of_covariance`. The telescoping identity inside `integral_bind_infinitePi_count_tilted_pair_eq_sum` (f m = Σ_k (1{k ≤ m} − 1{k+1 ≤ m}) f k) does not match `Fin.sum_ite_lt_succ_sub_castSucc` or `Finset.sum_filter_lt_sub_filter_le` in shape; it is a three-line `Finset.sum_ite_eq` argument, so it stays inline. `integral_prod_enrichedGibbs_replica_eq` is two applications of `integral_prod` with the bound `abs_integral_pi_count_tilted_le`; the triple-product lemmas of `TripleProduct.lean` need a factorized integrand and do not apply.
   *Superseded (20 Dec): Proposition 5.1 was assembled in `ContactPointUpperBound.lean`, see the review of 20 December.* Old note: Assemble Proposition 5.1. Pass (5.7) at the minimizers to the limit: T takes finitely many values, so the indicator of T ≥ c is continuous on its support. That gives (5.20) and the tail order. Last comes the t-derivative with Lemma 4.8. Also check that minimizers x\_N exist (`exists_isMinOn_enriched_box`) and that a weakly convergent subsequence exists (`exists_tendsto_exchangeable_arrays`, which uses the same compact set).

### Generality audit (2026-12-19)

Scope: the perceptron, Poisson and cascade code of the last 25 commits (up to 3924accb). Every new theorem was checked for concrete types and hypotheses that the proof does not need, and the `have` blocks were compared with the repository (Octo, scope `repo:anhhuyalex/LML`, and Mathlib) and with `grep`. All changes below build (`lake build LeanMachineLearning`), and the blueprint checkers pass.

**Generalized or deduplicated (old → new).**

- Efron–Stein with leave-one-out comparisons, new general lemma `MeasureTheory.variance_pi_le_sum_sq_of_abs_sub_le` (`EfronStein.lean`): if ψ i does not depend on the coordinate i and \|φ − ψ i\| ≤ c i, then Var φ ≤ ∑ c\_i². It needs no integrability hypothesis, because the variance of a function that is not square integrable is 0 in Mathlib.
- `variance_log_sum_exp_add_sum_le_of_abs_le` moved from `PoissonCloudLogPartition.lean` to `IndependentEnergyTerms.lean` (old item 6) and now follows from the lemma above, with the free energy without the term a as the comparison. The bound improves from 2C²\|ι\| to C²\|ι\|. Downstream, `variance_log_sum_exp_add_sum_range_infinitePi_le_of_abs_le` gives C² n, `variance_prod_poissonMeasure_log_sum_exp_add_sum_range_le` gives V\_B + 2C² r instead of V\_B + 3C² r, and the same change was made in `variance_enrichedLogPartition_poisson_le` and `abs_enriched_ghirlandaGuerra_defect_le` and in the blueprint (`lem:pp:poisson-variance`, whose proof now notes the paper's constant 3).
- `Real.abs_log_sum_le_abs_log_of_hasSum_one` → `Real.abs_log_sum_le_abs_log_of_tsum_le_one`: it needs w ≥ 0, ∑ w ≤ 1 and w a > 0 only at the tested index, instead of w > 0 everywhere and ∑ w = 1. New `Real.abs_log_sum_le_abs_log_add_tsum` is the pointwise bound that `integrable_log_tsum_and_tendsto_integral_log_sum` and `tendsto_integral_abs_log_sum_sub_log_tsum` (`LogTsum.lean`) each proved inline.
- Old item 11: new model-free `MeasureTheory.tendsto_integral_log_sum_of_hasSum_one` (`LogTsum.lean`): for random probability weights with one weight whose logarithm is integrable, 𝔼 log ∑\_{a ∈ F} w a → 0. `tendsto_integral_neg_log_sum_cascadeWeight` is now a five-line instance (it was a 35-line dominated-convergence proof).
- Old item 13: the one-step `linarith` lemmas `penalty_le_of_min_and_abs_sub_le` and `second_difference_le_of_isMinOn_quadratic` had no caller and were deleted (also from the blueprint and `lean_decls`). The blueprint proof already says that (5.12) and (5.16) are rearrangements of minimality.
- `CascadeTruncationLimit.lean`: the integrability of the enriched log-partition function was proved inline seven times (`hB0` with `hi`), and the one-pattern step bound three more times. New public lemmas `memLp_two_enrichedLogPartition` and `integrable_enrichedLogPartition` in `EnrichedModel.lean` (any leaf weights w, real C), and `norm_integral_enrichedLogPartition_succ_sub_le` is now public; all copies use them. The four copies of the measure-preserving restriction of the disorder are the new `measurePreserving_restrictDisorder_prod` (any third factor μ). About 120 lines fewer.
- `ParisiRecursion.lean`: new `MeasureTheory.measurable_finSnoc` (`PiFinConsSnoc.lean`, dependent types) replaces an inline proof and is reused by `measurePreserving_finSnoc`; `ENNReal.rpow_rpow_inv` replaces a hand-written `hsimp`; `lintegral_pos_iff_support` replaces an eight-line contradiction argument; five `by_cases` measurability blocks for `if Fin.take k hk α = x then … else 0` are `Measurable.ite (.const _)`.
- Three lines over 100 characters in `MomentCriterion.lean` were wrapped.

**Kept, with reasons.**

- `parisiRecursionENNReal` (second recursion next to `parisiRecursion`): its only users are `FullCascadeInvariance.lean`; see C10 above.
- `hasDerivAt_integral_poissonMeasure_of_norm_succ_sub_le` keeps `FiniteDimensional ℝ E` (already recorded above).
- `variance_prod_poissonMeasure_log_sum_exp_add_sum_range_le` keeps `hB0` (recorded above). The constant 2C² r cannot be lowered with this proof: C² r comes from the conditional variances and C² r from the variance of the mean in the Poisson count.
- `Fin N → ℤˣ` spins, `Fin r → ℕ` leaves and the standard Gaussian laws in `EnrichedModel.lean`, `CascadeEnrichedModel.lean` and `CascadeTruncationLimit.lean`: they are the model of the paper, and the model-free parts are already in `PoissonCloudLogPartition.lean`, `IndependentEnergyTerms.lean` and `LogTsum.lean`.
- `identDistrib_tsum_cascade_mul_pair_prod` and `integral_tilted_cascade_overlap_ge` are for `ℝ≥0∞`-valued Y and any label laws τ; this is the generality of the Bolthausen–Sznitman argument, nothing to weaken. `parisiRecursionENNReal_pos_and_lt_top` assumes Y\_r > 0 everywhere; an almost-everywhere version would need the measure of the zero set at every level, and no caller needs it.
- Not done, left to the runner: the `let`s in statements and the notation `patternLaw[N]`, the 21 inline measurability proofs of the pattern sum (C6), the induction \|g n − g 0\| ≤ C n (C7), and the long proofs of `CascadeTruncationLimit.lean`.

### Source audit of the hypotheses (2026-12-19)

The statements of the last 25 commits were compared with the paper (Section 5). No statement contradicts it.
- Fixed: the blueprint's Lemma 5.2 constant `2 C² r_Po` was smaller than the committed Lean bound (`3 C² r_Po`); the generality audit above sharpened the Lean bound to `2 C² r_Po`, so the two now agree (the paper's proof gives 3).
- Fixed: stale text in the blueprint (`rem:pp:missing`, item "Finite leaves" of `rem:pp:enriched-model-diff`) now says what `CascadeTruncationLimit.lean` proves; the typo "untitled" (for "untilted") is corrected in three Lean docstrings and two blueprint sentences.
- Open, and needed for Proposition 5.1: `tendsto_integral_abs_enrichedLogPartition_sub_mean` is at a fixed realization of the cascade and centred at the mean given that realization. The paper's (5.17)–(5.18) need the deviation from the full mean, cascade included (Lemma 5.2 has the cascade term `C_ζ`, paper lines 1660–1668). Averaging per-cascade Ghirlanda–Guerra defects gives `E_u[E⟨Φ⟩ E⟨M⟩]`, not `E⟨Φ⟩ E⟨M⟩`. See step (a)–(c) of the review above.
- Open: `FullCascadeInvariance.lean` states (5.5) faithfully (`fullCascade_treeOverlap_ge_eq`), but its module docstring announces Lemma 5.2 (`variance_fullCascade_logPartition_le`), which is not in the file.
- Kept: `cascadeComparisonFunctional_top_face_ge` takes `0 ≤ S_q` for a general parameter `S_q`. For the paper's `S_q = S_I(q).toReal` it is `EReal.toReal_nonneg (isingEntropy_nonneg _)`, named in the docstring; a separate corollary would be a one-line wrapper.
- Kept: `(fun _ => 0) ∈ L` in the finite-leaf theorems (technical; the paper does not truncate). Weakening it to `L.Nonempty` needs the integrability of `log v_β` for every leaf, which only exists for the zero leaf (`integrable_log_cascadeWeight_zero`); `L` grows to the whole tree anyway.
- Kept, to be discharged at assembly: `integral_spin_mul_indicator_tree_ge_eq_tail_integral` assumes the law of `T` (`hT`), which the paper derives from (5.5); at assembly it comes from `fullCascade_treeOverlap_ge_eq` and `tendsto_cascade_integral_gibbs_replica`.
- Talagrand (outside M14): `sk_coupled_limit_not_differentiableAt` and `exists_sk_coupled_limit_not_differentiableAt` take a fixed point `q` (`hfix`); for `h ≠ 0` it is unique (`existsUnique_fixedPoint`), so this is harmless; stating them with the canonical fixed point is optional.

### Clean-up of the Section 5 files, second pass (2026-12-19)

Done (all four files build without warnings):
- C1: the private `abs_tsum_twoReplica_overlap_le_one` (60 lines) is gone; `fullCascade_treeOverlap_ge_eq` uses `abs_tsum_prod_div_mul_le_of_nonneg` (`PiProd.lean`), which also covers a total mass of 0.
- C4: the inline `hfubini` and `hfubini2` are replaced by three new general lemmas in `ForMathlib/MeasureTheory/Integral/TripleProduct.lean`, for any s-finite measures and any Banach-space valued integrable f: `measurePreserving_prod_left_comm`, `Integrable.integral_integral_prod_left_comm` (orders (a, (b, c)) and (b, (a, c))) and `Integrable.integral_integral_prod_eq_integral_integral_integral` (order c, a, b).
- C6 (the `FullCascadeInvariance.lean` part): joint measurability is proved once, `measurable_pathRandomField_uncurry` and `measurable_leafSpinPartition_uncurry`; `measurable_pathRandomField`, `measurable_leafSpinPartition`, the new `measurable_leafSpinPartition_leafLabel` (with the existing `measurable_leafLabel`) and the former blocks `hmeas_prod` and `hmeas_spin` (33 lines) follow by composition. `measurable_fullRandomField` is `simp only` plus `fun_prop`.
- `let` in statements: removed from every theorem of `CascadeTruncationLimit.lean` and `FullCascadeInvariance.lean` and from all but three theorems of `EnrichedModel.lean` and `CascadeEnrichedModel.lean`. The measures are named by scoped notations: `patternSeqLaw[N]` (the pattern sequence, written out about 40 times before), `disorderLaw[N, L]`, `enrichedLaw[N, L]`, `fullDisorderLaw[r, N]`, `fullEnrichedLaw[r, N]`, `siteFieldLaw[N]` (root vector and labelled tree), and the parameter box `comparisonBox[r, m, α, H]` of (5.9). The proofs start with `set` in place of `intro`.
- The four `unfold`s and eight long lines of `FullCascadeInvariance.lean` are gone; its module docstring no longer announces Lemma 5.2.
- C3: the block-sum identity is now a general fact about the fibers of any map g : X → Y with weights in ℝ≥0∞ (`ENNReal.tsum_sq_tsum_ite_fiber`, `_le`, `_div`, new file `ForMathlib/Topology/Algebra/InfiniteSum/FiberSquares.lean`). The two copies of the 60-line argument are gone, and the three cascade lemmas (`ennreal_block_sq_div_eq_tsum_overlap`, `ennreal_block_sq_div_le_one`, `integral_cascade_block_sq_div_eq`) moved to the new `RuelleCascade/TwoLeafOverlap.lean`. `FullCascadeInvariance.lean` went from 1203 to about 900 lines.
- Blueprint: new node `thm:pp:full-cascade-overlap` for (5.5) with the whole cascade; `rem:pp:missing` updated.
- Next step 2 of the review (the corollary for finitely many leaves) is done: `tendsto_cascade_treeOverlap_ge` (end of `FullCascadeInvariance.lean`) joins `tendsto_cascade_integral_gibbs_replica` (J = Fin 2, Φ the overlap indicator) with `fullCascade_treeOverlap_ge_eq`. Next: steps (a)–(c).
- Pitfall met: `Measurable.aestronglyMeasurable` on these large product types, and `_`-arguments to a hypothesis about a `let`-bound function, can exhaust the heartbeats of a long proof. Use `.aemeasurable.aestronglyMeasurable` and give the arguments explicitly.

Kept, with reasons: none of the three statement `let`s is left; see "Long proofs, second pass" below.

Done later the same day:
- C2: two general lemmas in `PiProd.lean`, `tsum_prod_pi_ite_mem_mul` (a replica series against weights supported on a finite set s is the finite sum over the configurations in s) and `abs_tsum_prod_ite_mem_div_mul_le` (the Gibbs average for weights restricted to s and normalized there is bounded by the bound of the observable; no positivity of the mass of s is needed). They replace the 45-line `hbound` block of `tendsto_integral_gibbs_replica_truncatedCascadeWeight` and two copies of the "terms outside s vanish" argument. A third lemma, `sum_prod_pi_comp_eq_tsum_ite_mem` (a replica sum over a finite type B embedded in α by an injective e is the series over α with the weights restricted to the image of e), replaces the 25-line bijection argument in both `integral_gibbs_replica_eq_full_truncated` (CascadeTruncationLimit) and `ProbabilityTheory.integral_pi_count_tilted_subtype` (`ForMathlib/Probability/Gibbs/Gaussian/IntegrationByPartsCountable.lean`).
- C5: the three `norm_integral_le_of_norm_le_const … probReal_univ` blocks use `norm_integral_le_of_forall_norm_le`.
- C6: the pattern-sum measurability (22 inline proofs in the four files) is now `fun_prop`; for an `AEStronglyMeasurable` goal it is `Measurable.aestronglyMeasurable (by fun_prop)`, and after `measurable_from_prod_countable_right` a `dsimp only` is needed first. `measurable_fullRandomField` and `measurable_fullLeafEnergy` are public and sit next to their definitions in `CascadeTruncationLimit.lean`; two inline proofs there use them.
- C7: `norm_sub_zero_le_of_norm_succ_sub_le` and `abs_sub_zero_le_of_abs_succ_sub_le` (`Poisson/Shift.lean`) replace the four inductions proving |g n − g 0| ≤ C n.
- C8: `vertexMarkLaw` is the scoped notation `vertexMarkLaw[N]`. Kept: `fullRandomField` is not redefined through `pathRandomField`, because the 15-line bridge `fullRandomField_assembleFullDisorder` is enough and a redefinition would change every caller of `fullRandomField` in `CascadeTruncationLimit.lean`.
- C9: new file `RuelleCascade/TruncatedCascadeWeight.lean` with `ae_cascadeWeight_pos_and_hasSum` (moved from `ParisiFormula/ParisiFunctional.lean`), `truncatedCascadeWeight` and its lemmas, and the truncation-penalty lemmas. They involve the cascade only.
- C10: the docstring of `parisiRecursionENNReal` explains its relation to `parisiRecursion` and why the identification is not formalized (no caller needs it).
- `unfold`: all thirteen are gone from the four files (`simp only [def]`; in `continuousOn_cascadeComparisonFunctional` the unfolding was not needed at all). `classical`: the two in `CascadeEnrichedModel.lean` were not needed and are deleted; the three in `CascadeTruncationLimit.lean` are needed (`DecidableEq J` for the replica index type, used by `Fintype.piFinset`).

Long proofs, first pass (same day). Two new model-free lemmas: `MeasureTheory.integral_abs_sub_integral_le_of_ae_abs_sub_le` (`MeanAbsoluteDeviation.lean`: if |X − Y| ≤ c almost surely, the mean absolute deviation of X is at most that of Y plus 2c) and `ProbabilityTheory.norm_integral_poissonMeasure_le_of_norm_le` (`Poisson/Moments.lean`: if ‖g n‖ ≤ B + C n, then ‖∫ g dPo(r)‖ ≤ B + C r, for g with values in any normed space). In `CascadeTruncationLimit.lean`, two private lemmas collect repeated blocks: `abs_integral_enrichedLogPartition_truncated_le` (the bound |∫ L_n| ≤ B + C n, two copies before) and `integrable_fullCascade_leafWeights` (integrability of the full-cascade leaf weights, three copies of about 40 lines before). `tendsto_integral_enrichedLogPartition_n` moved up and now replaces the identical 60-line block `hlim_n` of `tendsto_enrichedMeanLogPartition_truncatedCascadeWeight`. The file went from 1737 to 1573 lines; `integral_abs_enrichedLogPartition_sub_mean_le_n` from 186 to about 100 lines.

Long proofs, second pass (same day):
- No statement in the Section 5 files has a `let` any more. New scoped notations name the remaining objects: `enrichedField[h, b, u]` (the Gaussian field of the enriched model; `hasGaussianLaw_enrichedField_add_perturb` now also states the covariance), `enrichedGibbs[N, f, w, h, b, u, n, ω]` (the Gibbs measure of `enrichedLogPartition f w h b u n ω`, written out 16 times before), `overlapMonomial[N, r, p, x, y]` (R^{p.1} T^{p.2}, the right side of `dotProduct_jointMonomialVec`), `cascadePartition[r, ζ]` (the partition 0, ζ 0, …, ζ (r − 1), 1, written out 19 times in `CascadeStepPath`, `FreshPattern` and `CascadeEnrichedModel`), and `patternField[N, σ, x]` (the field N^{-1/2} σ · x; it was a `local notation` defined twice, in `FiniteFreeEnergy` and `PatternIncrement`, and is now one scoped notation used about 60 times). The two private lemmas of `FullCascadeInvariance.lean` with statement `let`s now take the normalization as a variable: `fullCascade_gibbs_overlap_ge_eq_pair_tsum` holds for any `Z ≥ 0` and nonnegative weights, and `pair_tsum_overlap_eq_ennreal_ratio` for any normalization `W ∈ (0, ∞)` (it cancels).
- New general lemmas: `ProbabilityTheory.hasDerivWithinAt_Ici_integral_integral_log_sum_exp_of_covariance_of_diag` (`CovarianceDependence.lean`: when the covariance increment K has a constant diagonal c, the right derivative is ½ (c − 𝔼⟨K(σ¹, σ²)⟩)); `SpinGlasses.memLp_two_enrichedLogPartition_poisson` (L_N is square integrable under Po(r) × the disorder; it replaces a 45-line block of `hasDerivWithinAt_Ici_enrichedMeanLogPartition_h` and a block of the defect lemma); `SpinGlasses.integrable_integral_enrichedLogPartition_poissonMeasure`; `SpinGlasses.abs_dotProduct_jointMonomialVec_le_one`; `SpinGlasses.truncatedCascadeWeight_of_pos` (replaces five `simp only [truncatedCascadeWeight, hS, ↓reduceIte]`). The private `abs_enrichedCovariance_sub_le` holds the deterministic covariance comparison.
- Lengths now: `abs_enrichedMeanLogPartition_sub_hu_le` 257 → 113 lines, `hasDerivWithinAt_Ici_enrichedMeanLogPartition_h` 206 → 157, `abs_enriched_ghirlandaGuerra_defect_le` 186 → about 125, `hasDerivWithinAt_Ici_integral_hierarchicalField_sub` 129 → under 80, `enrichedMeanLogPartition_mem_Icc_of_perturbation` 121 → 92. The three bounded-update blocks of the defect lemma are one `Function.forall_update_iff`.

Duplicate sweep (same day; a script listed every `have` statement that occurs twice in the Section 5 files, and Octo was searched for each new lemma):
- `enrichedLogPartition_restrict_truncatedCascadeWeight` (CascadeTruncationLimit, public): on the restricted full-tree disorder, the truncated log-partition function is the cascade log-partition function on `L` minus `log ∑_{β ∈ L} cascadeWeight`. It replaces two identical 20-line `hpt` blocks.
- `measurable_fullLeafEnergy_of_patterns` (fixed patterns, any `f`) replaces two inline proofs in FullCascadeInvariance; in `ae_summable_cascadeWeight_mul_exp_fullLeafEnergy` the integrability of `exp (fullRandomField …)` and the energy bound are proved once instead of twice; the two copies of the measurability of a cascade leaf term in `fullCascade_treeOverlap_ge_eq_fixed` are one `have`.
- New file `ForMathlib/Dynamics/Ergodic/MeasurePreserving.lean`: `MeasurePreserving.of_comp` (g preserves the measures if g ∘ f does, for a measure preserving f) and `MeasurePreserving.of_leftInverse` (a measurable left inverse of a measure preserving map is measure preserving), both from Mathlib's `map_of_comp`. They replace five `map_map`/`map_id` computations in FullCascadeInvariance. The unzip and swap steps of `measurePreserving_assembleFullDisorder` are now the private lemmas `measurePreserving_unzipVertexMarks` and `measurePreserving_swapPerturbIndex`; the theorem went from 172 to 88 lines.
- Kept: the `abs_mul, abs_unit_intCast, abs_unit_intCast` rewrite chains (37 places in other chapters). Each is one line on terms of different shapes (`|a * (u * v)|`, `|x * u * v|`, `|u * v|`), so a named lemma would save nothing; `Int.abs_mul_units_cast_mul_units_cast` covers the one common shape. The other `map_eq`/`map_map` computations of the library prove equalities of image measures, not measure preservation, and are left as they are.

Third pass (same day, with step (b)): `ae_summable_cascadeWeight_mul_exp_fullLeafEnergy` now ends with the existing `ae_summable_and_integrable_tsum_of_nonneg` (`TsumNonneg.lean`) instead of a 23-line lintegral argument; the measurability of the cascade weights and of the leaf products in `FullCascadeInvariance.lean` is `fun_prop`; `variance_prod_le_add_integral_variance` is now `variance_prod_eq` plus the extracted `variance_integral_prod_right_le`; `integrable_fullCascade_leafWeights` (CascadeTruncationLimit) is public, since step (b) uses it.

Kept for now (over 80 lines, no repeated block left inside): `abs_enriched_ghirlandaGuerra_defect_le_of_random_weights` (proof body 80 lines, replaces the old 126-line fixed-weight proof); `integral_gibbs_replica_eq_full_truncated`, `tendsto_integral_gibbs_replica_truncatedCascadeWeight`, `tendsto_cascade_integral_gibbs_replica`, `tendsto_integral_abs_enrichedLogPartition_sub_full_n`, `tendsto_cascade_time_derivative` (CascadeTruncationLimit); `fullCascade_treeOverlap_ge_eq_fixed` (FullCascadeInvariance, 138 lines); `abs_enrichedMeanLogPartition_sub_hu_le` (EnrichedModel: one transport along a reordering of the product disorder plus one application of a general lemma); `hasDerivWithinAt_Ici_enrichedMeanLogPartition_h`, `enrichedMeanLogPartition_zero_t_zero_u_le_siteField`, `cascadeTruncatedMeanLogPartition_zero_t_zero_u_le` (CascadeEnrichedModel). Splitting them further means cutting a single argument into steps with long statements about the same big types, which does not make them clearer.

### Review of the commits 11beb3db..43eb1413 (2026-12-20)

Reviewed commits: 11beb3db, 916da233, c217ddcc, 92b994f8, 59bac092, d98d7f6a, 7d6a2f10, 91160599, 2aa6d02a, 18478df9, 43eb1413. 59bac092 holds the Lemma 5.5 limit work of 19 December (hT, quantile path, tail identity); it was checked before the commit (full build, lint, `\lean` names, `\uses`, `mk_all --check` all passed). The review below concerns the other new code. Duplicates were searched with Octo (`repo:anhhuyalex/LML`, served revision c217ddcc, so newer declarations were checked with grep) and with lean-explore for Mathlib.

**Accordance with the plan.** The order of the plan was followed: Proposition 5.1 was assembled first (7d6a2f10), then work on Section 6 began (91160599, 2aa6d02a, 18478df9). The assembly follows the proof in the paper step by step: test point and Lemma 5.4 (`exists_fieldCap_of_isMinOn`), (5.7) at the minimizer for the tail directions 1{i ≥ j} (`sum_tail_le_integral_overlap_of_isMinOn`), (5.8) from the left (`le_freshPattern_of_isMinOn_t`), (5.20) in the limit through the new Portmanteau lemmas and the tail identity of 19 December, then Proposition 3.2 and Lemma 4.8. The directions in the derivative arguments were checked: the right derivative of J in h is ½N⁻¹E⟨R λ⟩ − ½Σwqλ ≥ 0 at a minimizer with h_r < H, and the left derivative in t is −d + V_q + δ ≤ 0 at a minimizer with t > 0. Both match the paper.

**Hypotheses against the source (Task 3).** Nothing stronger than the paper was found.
- Proposition 5.1 (`eventually_integral_perceptronFreeEnergy_le`, `limsup_…`): the paper assumes f ∈ C_c^∞, α > 0 and M_N = ⌊αN⌋. Lean assumes f bounded measurable, α ≥ 0 and M_N/N → α, which is weaker on all three counts. The exit criterion of 14.4 ("for smooth compactly supported f") is met with room to spare.
- The facts t_N > 0 and h_{N,r} < H, which the paper derives from Lemma 5.4, are derived in Lean too (`exists_fieldCap_of_isMinOn`). They enter `sum_tail_le_…` and `le_freshPattern_…` only as hypotheses of intermediate steps, which is correct. The truncation bound 𝔼[−log Σ_{β∈L} v_β] ≤ 1 is a property of the chosen L_N, not an assumption on the model.
- The step-path hypotheses (q_k < 1, finite entropy) are those of the paper ("for every step trial with q_{k−1} < 1 and finite entropy").
- Lemma 4.7 (`BoundedReweighting.lean`): A continuous with 0 < c ≤ A ≤ C, as in the paper; φ only needs to be continuous on [c, C], which is more general. Not formalized from Lemma 4.7: the "independent finite-spin averages" and the quantized-cascade evaluation in its last sentences. Record them as open when Proposition 6.2 needs them.
- `exists_subseq_monotoneOn_tendsto_ae` (Helly) has a hypothesis the mathematics does not need; see item 6.

**Feedback for the student, in order of priority.**
1. *Proof length (convention: under about 80 lines).* `eventually_integral_perceptronFreeEnergy_le_cascade_stepPath` is 342 lines and `sum_tail_le_integral_overlap_of_isMinOn` is 181. Also over the limit: `exists_subseq_monotoneOn_tendsto_ae` (164), `exists_continuousMap_integral_mul_integral_pi_gaussian` (167), `integral_leafLabel_mul_eq_prefixSecondMoment` (280), `prefixSecondMoment_le_succ` (129), `ae_eq_comp_of_forall_integral_mul_eq` (112), `hasLaw_labelLaw_pi_two_prod` (102), `exists_cascade_of_roundedCascadeMeasure` (88) and `le_freshPattern_of_isMinOn_t` (81). Natural cuts for the 342-line proof: (a) the choice of the dyadic parameters and of L_N; (b) existence of the minimizers and the subsequence; (c) `hint_ev`, eventually t > 0 and h_r < H; (d) `hVp_le`, which is (5.20) to V_f(p) ≤ V_q; (e) `hle_Vp`, which is (5.8) to V_q + δ ≤ V_f(p). Steps (d) and (e) only need the minimizers, the limit ν and its four properties, so they can be stated as lemmas about an arbitrary sequence of minimizers.
2. *Repeated overlap-array law.* The expression `(((cascadeLaw(ζ).prod ((poissonMeasure …).prod enrichedLaw[N, L])).bind …).map fun σ l l' => (…, …))` is written out about eight times in `ContactPointUpperBound.lean` and several times in `GhirlandaGuerraAtMinimizers.lean`. The measurability term `measurable_array_of_uncurry (K := fun a a' => …) (measurable_of_finite _)` is repeated five times, and the `IsProbabilityMeasure` proof of the law twice (in `hμ_prob` and inside `overlapArray_ae_mem_and_exchangeable`). Introduce a scoped notation `cascadeOverlapLaw[N, L, ζ, f, x, b, enum]` in the style of `enrichedGibbs[…]` (a notation, not a one-line def). Add one lemma `measurable_cascadeOverlapArray` and one instance or lemma for the probability property, then use them in both files.
3. *A fixed-N law computation done twice.* `hμ_eq` inside `sum_tail_le_…` (about 80 lines) computes ∫ R₀₁ 1{T₀₁ ≥ c} dμ_N as an iterated Gibbs integral. `integral_overlapArray_treeOverlap_eq_sum` and `integral_prod_enrichedGibbs_replica_eq` (`GhirlandaGuerraAtMinimizers.lean`) do the same for functions of T₀₁. Extract one lemma: for bounded Φ on pairs of configurations, ∫ Φ(B 0 1) dμ_N = ∫∫∫ Φ(K(τ0, τ1)) d(Gibbs²) dP. Both proofs then become short.
4. *`IsProbabilityMeasure` haves.* The block `have : ∀ q', IsProbabilityMeasure (enrichedGibbs[…]) := fun _ => isProbabilityMeasure_tilted .of_finite` appears about eight times. The instance `MeasureTheory.instIsProbabilityMeasureTiltedCount_leanMachineLearning` (`ForMathlib/MeasureTheory/Integral/FiniteTilted.lean`, for `[Finite α] [Nonempty α]`) should find it once `Nonempty L` is in context. Try deleting the haves; keep one only where instance search really fails, and record why.
5. *First-derivative test written by hand twice.* `hnonneg` in `sum_tail_le_…` and `hnonpos` in `le_freshPattern_…` reprove "at a minimum the right derivative is ≥ 0 and the left one is ≤ 0" from slopes. Current Mathlib has `IsLocalMinOn.hasDerivWithinAt_Ici_nonneg` and `IsLocalMinOn.hasDerivWithinAt_Iic_nonpos`; the pinned Mathlib of LML does not yet have them (checked by grep). Add the two lemmas to `ForMathlib/Analysis/Calculus/` with the Mathlib names and statements, so they can be dropped at the next Mathlib bump, and use them in both places. Also, the inner `hsum` of `hlin` is identical to `hlin` and can be deleted.
6. *Helly selection is stated more weakly than it is.* `exists_subseq_monotoneOn_tendsto_ae` assumes a σ-finite μ carried by [a, b] and gives μ-a.e. convergence. Helly's theorem gives convergence at every point of [a, b] with no measure at all: diagonalize over the rationals, then over the countably many discontinuities of the limit (instead of the atoms of μ). The proof already has both steps. Restate it without μ, with pointwise convergence on [a, b], and derive the a.e. form in one line if a caller wants it. If μ is kept, the 15-line proof that the atoms are countable is `Measure.countable_meas_level_set_pos measurable_id` (Mathlib, `Typeclasses/SFinite.lean`), which only needs `[SFinite μ]`. Also reuse `tendsto_apply_of_monotone_of_tendsto_dense` (`ForMathlib/Topology/Order/MonotoneTendstoOfRat.lean`) for the step "convergence on a dense set gives convergence at continuity points of the limit".
7. *Gaussian continuity proved again.* The `hG_cont` block of `exists_boundedContinuousFunction_gaussianExpectation` (`BoundedReweighting.lean`, about 40 lines: CFC square root, `stdGaussian`, dominated convergence) repeats the proof of `continuousOn_integral_multivariateGaussian` (`ForMathlib/Probability/Moments/GaussianContinuity.lean`), which the file already imports. It is repeated because the integrand also depends on the parameter Q. Generalize the GaussianContinuity lemma to an integrand g(p, x) that is jointly continuous and bounded, with continuity on {(p, S) | S PSD}, and derive both the old lemma and this block from it. Also do the to-do item already listed: drop the unused `[DecidableEq R]`/`[DecidableEq κ]` and use `[Finite κ]`. Compare too with `exists_continuousMap_integral_pi_tilted` (`GramApproximation/TiltedReplicaAverage.lean`) and `exists_continuousMap_cavityMean_eq` (`Panchenko/SpinDistributions/CavityOverlapFunctional.lean`). These prove the same kind of statement ("a replica average is a continuous functional of the law of the overlap array") for Gaussian tilts. State in the docstring of `BoundedReweighting.lean` how the new lemmas differ (reweighting by a bounded A instead of exp g), and reuse their reduction to finitely many replicas (`integral_map_bind_infinitePi_comp`) if it is not already shared.
8. *Model-free lemma in a model folder.* `ae_eq_comp_of_forall_integral_mul_eq` (`Panchenko/RuelleCascade/OverlapLawRounding.lean`) is about random variables only and belongs in `ForMathlib/MeasureTheory/ConditionalExpectation/`. Its proof (112 lines, positive parts and `withDensity`) can be shortened. First, the hypothesis for bounded continuous D gives P[B | σ(R)] = a(R) (Mathlib `ae_eq_condExp_of_forall_setIntegral_eq`, with indicators approximated by bounded continuous functions; compare `map_eq_map_of_forall_integral_comp_eq`). Then 𝔼(B − a(R))² = 𝔼B² − 𝔼a(R)² = 0, by `integral_mul_condExp_of_aestronglyMeasurable` (`ForMathlib/MeasureTheory/ConditionalExpectation/L2Projection.lean`). This route also weakens "bounded by M" to "B and a(R) in L²".
9. *Blueprint and registry.* None of the declarations of 91160599, 2aa6d02a or 18478df9 are in `blueprint/lean_decls` or the TeX, for example `exists_good_parameters_forall_ghirlandaGuerra`, `exists_measurableSet_tendsto_one_and_forall_tendsto_of_tendsto_integral_abs`, `exists_continuousMap_integral_tilted_pi_gaussian`, `roundedCascadeMeasure`, `exists_subseq_monotoneOn_tendsto_ae` and `integral_leafLabel_mul_eq_prefixSecondMoment`. Add nodes for Lemma 4.7 (part of 14.3, which the plan lists as missing), Lemma 6.1 and the ingredients of Proposition 6.2, with `\uses` to the existing nodes. Also add Lemma 4.7 to the 14.3 status row.
10. *Smaller points.* (a) In the module docstring of `PrefixSecondMoment.lean`, item 2 described the rounding with a nonexistent `roundGrid`; this was fixed in this review by pointing to `OverlapLawRounding.lean`. (b) `exists_parameters_forall_ghirlandaGuerra` and `exists_good_parameters_forall_ghirlandaGuerra` share twelve hypotheses; the second should be derived from the first, or both from one lemma, so that the hypothesis list is written once. (c) `integral_perceptronFreeEnergy_le_mul` (private) restates a bound ±C M that follows from `integral_perceptronFreeEnergy_mem_Icc`; if more callers appear, make it public next to that lemma. (d) `tail_sum_eq_integral_stepPath` (private) is close to `integral_stepPath_extendFieldPath_mul` (`CascadeEnrichedModel.lean`); state one as a corollary of the other. (e) `sum_tail_le_…` is stated only for the tail directions 1{i ≥ j}. The paper states (5.7) for every nonnegative nondecreasing λ, and the proof works for any λ with `0 ≤ λ 0`, `Monotone λ` and `|λ| ≤ 1`. Generalizing is easy once item 3 is done; tails are all that Proposition 5.1 uses, so this is optional.

**Fixes made during the review, and verification.** The fixes: removed the unused `[DiscreteMeasurableSpace κ]` from `integral_pi_gaussian_eq_integral_multivariateGaussian` and from the `ContinuousFunctionals` variable block of `BoundedReweighting.lean` (it made `lake lint` fail); split a 101-character line in `GhirlandaGuerraAtMinimizers.lean`; replaced the unused binder in `D : J → ∀ i : ι, …` by `ι → …` in `PerturbedGibbsMeasures.lean`; corrected the module docstring of `PrefixSecondMoment.lean`. The verification, on top of 43eb1413 with these edits: full `lake build` OK (11478 jobs), `lake lint` passed, all `\lean` names in the TeX resolve, `check_blueprint_uses.py` OK, `mk_all --check` reported no update. `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound` for `limsup_integral_perceptronFreeEnergy_le`, `eventually_integral_perceptronFreeEnergy_le`, `exists_continuousMap_integral_mul_integral_pi_gaussian`, `exists_subseq_monotoneOn_tendsto_ae`, `exists_cascade_of_roundedCascadeMeasure` and `integral_leafLabel_mul_eq_prefixSecondMoment`. The `DecidableEq`/`Fintype` warnings of `BoundedReweighting.lean` (item 7) remain. The `sorry` warnings in `Optimization/Approximation/BarronNorm.lean` predate these commits and are outside the M14 scope.

**Follow-up: the feedback items carried out (20 Dec, afternoon).**
- Item 2: instead of a notation for the whole law, the repeated map is now the scoped notation `enrichedOverlap[N, r]` (the pair kernel) and `enrichedOverlapArray[N, r]` (the array map), declared once in `EnrichedModel.lean`, with `measurable_enrichedOverlapArray` and `abs_enrichedOverlap_le_one` (both entries of the pair are at most 1 in absolute value). They are used in `FullCascadeVariance.lean`, `GhirlandaGuerraAtMinimizers.lean` and `ContactPointUpperBound.lean`; `ae_map_enrichedOverlapArray_mem` (CPUB) gives the support of the law (|R| ≤ 1 and T on the grid (i+1)/(r+1)) for any law of the configurations.
- Item 3: `integral_prod_enrichedGibbs_replica_eq_integral_integral` (Fubini for the disorder) and `integral_overlapArray_eq_integral_replica_pair` (for measurable g, ∫ g(B 0 1) dΛ is the iterated integral of g(enrichedOverlap(τ0, τ1)) over two Gibbs replicas) are in `GhirlandaGuerraAtMinimizers.lean`; `integral_prod_enrichedGibbs_replica_eq` and `sum_tail_le_integral_overlap_of_isMinOn` use them. Item 10(e) is done too: `sum_mul_le_integral_overlap_of_isMinOn` states (5.7) for every λ with `0 ≤ λ 0` and `Monotone λ` (no bound on λ; a continuity argument keeps h + aλ in the box for small a), read off the tree overlap through any measurable g with g((k+1)/(r+1)) = λ k. `sum_tail_le_integral_overlap_of_isMinOn` is now its corollary for λ = 1{· ≥ j} (93 + 25 lines instead of 181).
- Item 1: the main proof `eventually_integral_perceptronFreeEnergy_le_cascade_stepPath` went from 342 to 179 lines by extracting `exists_isMinOn_cascadeComparisonFunctional` (a minimizer exists on the box; for N = 0 the functional is explicit and continuous), `tendsto_inv_mul_one_add_two_mul_tsum_sq` (N⁻¹(1 + 2Σb²) → 0 from Σ b_N(p)² ≤ c a_N² and a_N²/N → 0, any index type), `abs_inv_mul_integral_poissonMeasure_perceptronFreeEnergy_sub_le` (in `FiniteFreeEnergy.lean`: replacing M patterns by Po(Nα) patterns changes the free energy per spin by at most C(√α/√N + |α − M/N|)), `ae_map_enrichedOverlapArray_mem`, and Lemma 4.8 for labelled spins (see the next point). Steps (d) and (e) are now the lemmas `monotonePathRecursion_le_of_isMinOn_tendsto` ((5.7) in the limit gives V_f(p) ≤ V_q, given the tail identity of Lemma 5.5) and `le_monotonePathRecursion_of_isMinOn_tendsto` ((5.8) and Lemma 4.8 give V_q + δ ≤ V_f(p)), for any sequence of minimizers along any filter, with the shared hypotheses in one `variable` block (section `MinimizerLimits`). The main proof is now 141 lines; what remains is the choice of a_N, s_N, b, pen, enum and L_N, the minimizers, the subsequence and the test-point bound, which all depend on the concrete dyadic scaling, so they were kept inline. The long proofs listed here were split afterwards (see "Long proofs and duplicates, second pass" below).
- Lemma 4.8 duplicate: the extraction first produced a second lemma named `tendsto_integral_log_integral_exp_patternField` (the full build caught the clash with `PatternIncrement.lean`). Both were thin specializations of `tendsto_integral_log_integral_exp_monotonePathRecursion`. Now `PatternIncrement.lean` has one general lemma, `tendsto_integral_log_integral_exp_patternField_comp`: random Gibbs measures on any finite measurable spaces `S i` (measurable singletons) with a map `spin i : S i → Fin (N i) → ℤˣ`, and laws of the arrays `overlap[N i, spin i (σ k), spin i (σ k')]`. The perturbed-perceptron lemma is the case `spin = id`, and the upper bound uses `spin = Prod.fst`.
- Item 4: the `IsProbabilityMeasure` haves are gone from `ContactPointUpperBound.lean`, `GhirlandaGuerraAtMinimizers.lean`, `FullCascadeVariance.lean`, `FiniteFreeEnergy.lean` and `PatternIncrement.lean`; instance search finds them. The one in `perturbation_defect_ghirlandaGuerra` stays because there `G` is abstract and only equal to a tilt by the hypothesis `hG`.
- Item 5: `IsLocalMinOn.hasDerivWithinAt_Ici_nonneg` and `IsLocalMinOn.hasDerivWithinAt_Iic_nonpos` in `ForMathlib/Analysis/Calculus/DerivSign.lean`, used in both places (committed earlier).
- Item 6: Helly restated without a measure (see the file map entry for `MonotoneSelection.lean`), the file moved from `ForMathlib/MeasureTheory/Function/` to `ForMathlib/Topology/Order/` because nothing in it is about measures any more, and it reuses `tendsto_apply_of_monotone_of_tendsto_rat`.
- Item 7: `continuousOn_integral_multivariateGaussian_prod` (`GaussianContinuity.lean`): for g bounded and jointly continuous on P × ℝ^κ, P first countable, (p, S) ↦ ∫ g(p, x) dN(0, S) is continuous on P × {S PSD}. The old lemma is the case P = Unit, and the `hG_cont` block of `BoundedReweighting.lean` is one application. The instance warnings are fixed: the section uses `[Finite κ]`, `[DecidableEq R]`/`[DecidableEq κ]` are gone, and `posSemidef_blockMatrix_of_isGaussianProcess` and the private `hasGaussianLaw_comp_of_isGaussianProcess` take `[Finite …]`. Part (1) keeps `[Fintype R]` because its statement uses `Measure.pi`. Kept apart, with the reason: `exists_continuousMap_integral_log_integral_comp` and `exists_continuousMap_integral_pi_tilted` (`GramApproximation/`) treat one scalar field and weights of exponential growth (φ ≤ K e^{|x|}) by Gram approximation, while Lemma 4.7 treats a vector of fields, base observables and bounded weights c ≤ A ≤ C. Neither statement implies the other; merging them would need a vector-valued Gram approximation.
- Item 8: `ae_eq_comp_of_forall_integral_mul_eq` moved to the new file `ForMathlib/Probability/ConditionalMeanIdentification.lean` and was rewritten (112 → 25 lines) on top of a new general helper, `integral_comp_mul_eq_of_forall_boundedContinuousFunction`: for integrable B, C on any measure space and R with values in a Borel space with `HasOuterApproxClosed`, equal integrals against D(R) for bounded continuous D give equal integrals for bounded measurable D (write B − C = f₁ − f₂ with nonnegative integrable f₁, f₂ and compare the images of the measures with densities f₁, f₂). The lemma now assumes `MemLp B 2 P` and `[IsFiniteMeasure P]` instead of |B| ≤ M and a probability measure, and R may take values in any such space instead of ℝ. No conditional expectation is needed, so the `condExp` route was not taken.
- Item 9: the blueprint now has the section `sec:pp:restore-ingredients` (nodes `thm:pp:bounded-reweighting` for Lemma 4.7, `lem:pp:helly`, `thm:pp:rounded-cascade`, `thm:pp:prefix-second-moment`, `lem:pp:conditional-mean`). Lemma 6.1 is a new paragraph of `thm:pp:finite-gg`, the Poisson per-spin estimate is part (3) of `thm:pp:finite-estimates`, and the new helper lemmas are listed in `thm:pp:pattern-increment`, `thm:pp:gg-at-minimizers` and `prop:pp:upper-bound`. 48 names were added to `blueprint/lean_decls`. `rem:pp:missing` says which parts of Section 6 are proved.
- Item 10(b): already done, since both parameter theorems are derived from the private `perturbation_defect_ghirlandaGuerra`, which carries the hypothesis list once.
- Verification: full `lake build` OK (11480 jobs), `lake lint` passed, `mk_all --check` no update, `check_blueprint_uses.py` OK, `check_blueprint_decls.py --no-lake` OK, `leanblueprint pdf` OK, `#print axioms` only the three standard axioms for the 17 main declarations touched.

**Long proofs and duplicates, second pass (20 Dec, evening).**
- `PrefixSecondMoment.lean`: `integral_leafLabel_mul_eq_prefixSecondMoment` 280 → 70 lines. The induction step now uses the private lemmas `prefixCondMean_cons` (conditioning h(t, ·) on k coordinates is conditioning h on k + 1), `integral_prefixSecondMoment_cons` (averaging over the root label raises the level by one), `sq_integral_integral_cons_eq_prefixSecondMoment_zero`, `integral_leafLabel_cons_mul` (root decomposition of two leaf paths) and the existing `integral_infinitePi_mul_of_ne` (two distinct coordinates of an infinite product are independent), which replaced a hand-made independence argument. `prefixSecondMoment_le_succ` 129 → 60 lines with `prefixCondMean_eq_integral_snoc` (the tower identity) and `sq_prefixCondMean_le`. `prefixSecondMoment_le` lost its hypothesis `0 ≤ M` (it follows from |h| ≤ M; no caller). `abs_prefixCondMean_le` is now the existing `abs_integral_le_of_forall_abs_le`. The imports were reduced from four heavy modules to the ones used (`CascadeLaw`, `CommonPrefix`, `Integral.InfinitePi`, `MeasurableSpace.Constructions`, `Analysis.Convex.Integral`).
- `hasLaw_labelLaw_pi_two_prod` 102 → 9 lines: the law is computed as a chain of image measures instead of proving independence and combining. New general lemmas in `ForMathlib/Probability/InfinitePiZip.lean`: `infinitePi_prod_map_unzip` (splitting ⊗ᵢ(μᵢ ⊗ νᵢ) gives (⊗ᵢμᵢ) ⊗ (⊗ᵢνᵢ), converse of the existing zip lemma), `infinitePi_pi_map_transpose` (for any finite replica set R, the replicas of independent vectors x_i : R → X with i.i.d. coordinates are R independent copies of ⊗ᵢμᵢ; proved from Mathlib's curry and reindexing lemmas) and its case R = Fin 2, `infinitePi_pi_two_map_unzip`.
- `exists_continuousMap_integral_mul_integral_pi_gaussian` (Lemma 4.7 (2)) 168 → about 75 lines. New file `ForMathlib/MeasureTheory/Integral/PolynomialApproximation.lean`: `integrable_comp_smul_of_continuousOn` and `norm_integral_comp_smul_sub_sum_coeff_smul_le` (if Z ∈ [c, C], ‖W‖ ≤ B with W in any real normed space, and |p − φ| ≤ ε on [c, C], then ‖∫ φ(Z) • W − Σₖ pₖ • ∫ Zᵏ • W‖ ≤ ε B ν(Y)). φ ∘ Z is measured through `Set.IccExtend`, which replaces the Tietze extension used before (the Tietze import is gone). Measurability of the two integrals in (d, ω) is the private `stronglyMeasurable_normalizer_replicaAverage`, built on the existing `StronglyMeasurable.integral_of_measurable` instead of two hand-made kernels.
- Duplicates removed: the private `abs_prod_le_pow_card` of `BoundedReweighting.lean` (now `Finset.abs_prod_le_pow_card` of `ForMathlib/Data/Finset/SumBound.lean`, which needs no `0 ≤ C`); three hand-written bounds |∫ f| ≤ M (in `PrefixSecondMoment.lean`, `SKHanenEndpointBound.lean`, `GibbsMeanFluctuation.lean`) now use `abs_integral_le_of_forall_abs_le`; the two hand-made almost-sure bounds on overlap arrays (`ae_map_enrichedOverlapArray_mem` in CPUB and a block of `exists_ghirlandaGuerra_overlapArray_limit_of_isMinOn`) now use the new `ae_map_enrichedOverlapArray_mem_of_forall` (`EnrichedModel.lean`: the entries lie almost surely in every measurable set containing all values of the overlap kernel).
- Searched without finding a duplicate: the unzip and transpose lemmas, the polynomial approximation, the bounded-continuous-to-bounded-measurable step of `ConditionalMeanIdentification.lean`, the optimality inequality (5.7). `measurable_fin_cons_const` has no counterpart in Mathlib or the repo.
- Kept over 80 lines, with reasons: `exists_ghirlandaGuerra_overlapArray_limit_of_isMinOn` (93): its two remaining pieces, the choice of the leaf sets L_N and the comparison of the defect bounds, would need restating conclusions of 15 to 20 lines as separate lemmas. `eventually_integral_perceptronFreeEnergy_le_cascade_stepPath` (141): see above. `exists_cascade_of_roundedCascadeMeasure` was 88 lines and is now under 80: its step "almost every point of the finite grid is an atom of positive mass" became the general lemma `MeasureTheory.ae_mem_and_measure_singleton_ne_zero` (new file `ForMathlib/MeasureTheory/Measure/CountableSupport.lean`; any measure on any measurable space carried by a countable set; an Octo search found no Mathlib or repository version). Older long proofs outside this pass: `EnrichedModel.lean` (85–115 lines, five proofs), `SKHanenEndpointBound.lean` (93), `GibbsMeanFluctuation.lean` (99).

**Toward Proposition 6.2 (20 Dec, night).**
- Duplicates between the "parameters" and "good sets" theorems (review item 10(b)) are gone. The new general lemma `MeasureTheory.exists_eventually_mem_of_tendsto_measureReal_one` (`ParameterSelection.lean`; blueprint `lem:sg:parameter-selection` (3)) picks points that eventually lie in sets of measure tending to 1 and at which a function bounded below is near its mean. With it, `exists_parameters_forall_ghirlandaGuerra` and `exists_parameters_forall_ghirlandaGuerra_of_independent_terms` are six-line corollaries of their `exists_good_parameters_…` versions.
- The exact finite-size identity behind (6.14) is proved. `ProbabilityTheory.integral_integral_tilted_field_mul_deriv_eq` (new file `ForMathlib/Probability/Gibbs/LinearFieldStein.lean`) is Stein's identity for a field S = Σᵢ cᵢwᵢ linear in finitely many standard Gaussian coordinates of any disorder law, for a Gibbs measure on any finite measure space whose energy moves with slope wᵢu′(S): 𝔼⟨S u′(S)⟩ = 𝔼[⟨|w|²(u″(S) + u′(S)²)⟩ − Σᵢ⟨wᵢu′(S)⟩²]. It is assembled from the existing one-coordinate lemma `IsStdGaussianCoord.integral_mul_integral_tilted_mul`. The perceptron form `SpinGlasses.integral_patternField_mul_deriv_eq` (new file `Perceptron/ParisiFormula/PatternIntegrationByParts.lean`) is 𝔼⟨b u′(b)⟩ = 𝔼⟨u″(b) + u′(b)²⟩ − 𝔼⟨R₁₂ u′(b(σ¹)) u′(b(σ²))⟩ for one standard Gaussian pattern and an energy u(b) + H(q, ·) with q independent; u bounded above with u′, u″ bounded, which is weaker than the paper's f ∈ C_c^∞. The helper `hasDerivAt_dotProduct_update` (in `ForMathlib/Analysis/Calculus/DerivUpdate.lean`, any nontrivially normed field) is new. Blueprint: `lem:pp:pattern-ibp`.
- Step (a) done. `integral_patternField_mul_deriv_eq` now takes all M patterns at once (energy Σ_b u(b_b) + H(q, ·), identity for pattern a), so no rearrangement of the pattern law was needed. `SpinGlasses.integral_patternCorrection_add_patternCovariance_eq` is the paper's exact identity 𝔼⟨C_N(σ¹) + B_N(σ¹, σ¹)⟩ = 𝔼⟨R₁₂ B_N(σ¹, σ²)⟩ with B_N, C_N written out as in (6.4)–(6.5) (blueprint `lem:pp:pattern-ibp` (3)). New general lemmas in `LinearFieldStein.lean`: `integral_sum_mul_mul_eq_sum_mul_integral` (averaging is linear in the coefficients of the field) and `integrable_integral_tilted_field_mul` (⟨S Y⟩ is integrable when S is linear in integrable coordinates). Reused instead of re-proved: `integrable_integral_tilted_of_abs_le` (SingleReplica), `integrable_integral_pi_count_tilted_of_bound` (FiniteReplicaTilted), `measurable_integral_tilted_dep` with `abs_integral_tilted_le_of_forall_abs_le` (replacing a local bound in the Stein proof), `stronglyMeasurable_of_forall_hasDerivAt` (replacing two measurable_deriv blocks), `abs_inv_mul_units_dotProduct_le_one`.
- Step (d), identification part, done as a general lemma: `ProbabilityTheory.ae_eq_of_moments_and_add_eq_integral` (`ConditionalMeanIdentification.lean`, blueprint `lem:pp:conditional-mean` (4)). From 𝔼[D(R)B] = ∫ D a dμ, 𝔼B² = ∫ a² dμ, the first two moments of constants for B_d and C, and 𝔼[C + B_d] = 𝔼[ρ(R)B], it gives B = a(R), B_d = a_d, C = c a.s. and c + a_d = ∫ ρ a dμ, i.e. (6.13) for one pair and (6.14). R may take values in any Borel space with `HasOuterApproxClosed`; ρ is any measurable weight (ρ = id in the paper). New helper `ae_eq_const_of_integral_sq_eq_sq` (zero variance; no Mathlib lemma with this statement was found, Mathlib only has `evariance_eq_zero_iff`).
- Pattern exchangeability, the finite-size half of the identification step, done. General lemmas in the new file `ForMathlib/Probability/Gibbs/ExchangeableDisorder.lean` (any i.i.d. disorder coordinates y and independent q, any energy invariant under permutations of y, any finite replica set, values in any Banach space): `integral_integral_pi_tilted_comp_perm`, `integral_integral_pi_tilted_comp_injective` (uses Mathlib's `Equiv.Perm.exists_extending_pair`), `sum_integral_integral_pi_tilted_eq_card_smul` and `sum_sum_integral_integral_pi_tilted_eq`. They are built on the existing `integral_integral_pi_tilted_comp_equiv` and `exists_measurePreserving_comp_perm_pi`. Perceptron forms in the new file `Perceptron/ParisiFormula/PatternExchangeability.lean`: `integral_sum_pattern_eq_card_mul` and `integral_sum_sum_pattern_eq`, which give 𝔼⟨D(R₁₂)B_N⟩ = (M/N)𝔼⟨D(R₁₂)A_{a₀}⟩ and 𝔼⟨B_N²⟩ = M(M−1)/N² 𝔼⟨A_{a₀}A_{a₁}⟩ + O(1/N). Blueprint `lem:pp:pattern-exchangeability`. The Talagrand smart-path permutation API (`SmartPathExchangeable.lean`) is specific to its state type and was not reused.
- Next for Proposition 6.2 (what is still missing, in order):
  - (b1) Two-row restoration at finite N: the full Gibbs average is the omitted one tilted by exp(f(b*₁) + f(b*₂)), i.e. ⟨Φ⟩_full = ⟨Φ e^F⟩_omit / ⟨e^F⟩_omit. No new lemma is needed: Mathlib's `tilted_tilted` ((μ.tilted E).tilted F = μ.tilted (E + F) when e^F is integrable, automatic on the finite configuration space) and `integral_tilted` give it; the replica version is `pi_tilted_tilted_eq` (`TiltedQuadraticShift.lean`).
  - (b2) Lemma 4.7 for the two restored rows (`BoundedReweighting.lean` has the continuous-functional form) to pass the restored averages to the limit of the omitted array law.
  - (b3) Correction (21 Dec): the two-field marked cascade transformation is already formalized. Lemma 4.6 is Panchenko's Theorem 4.4 in `Panchenko/RuelleCascade/DensityWeight.lean`: `exists_perm_identDistrib_cascade_densityWeight` (the weights keep their law up to a tree-preserving permutation and are independent of the marks, which get the tilted kernels (4.17)), `integral_cascade_densityWeight` (replica averages), and `integral_cascade_densityWeight_pi` (several independent mark components with a product density: the components stay independent and each gets its own kernel, the last sentence of Lemma 4.6). `exists_measurable_transition_density` writes the tilted kernels as images of the uniform law on [0, 1]. What remains for (b) is the assembly: round the omitted limit law (`exists_cascade_of_roundedCascadeMeasure`), realize the two restored Gaussian rows as marks (shared tree field plus a residual on each visit, (4.19)), apply `integral_cascade_densityWeight_pi` and Lemma 4.7 (`BoundedReweighting.lean`), and let the rounding vanish.
    *Done 22 Dec: restoration preserves a Ghirlanda–Guerra overlap law.* `exists_continuousMap_integral_tilted_pi_gaussian_eq_integral` (`FreshPattern.lean`, blueprint `thm:pp:restoration-overlap-law`) gives, for f bounded and Lipschitz, any finite set ι of restored fields and any bounded continuous test F of the overlaps of n replicas, one continuous Ψ on laws of arrays with (1) Ψ(Λ) = the mean of F under the random measure G tilted by exp(∑ᵢ f(gᵢ)), for any G and any independent centred Gaussian fields gᵢ with covariance 1{i = j} q, and (2) Ψ(Γ) = ∫ F dΓ at every law Γ with the Ghirlanda–Guerra identities and diagonal 1. The rounding is not done by hand: (2) uses the existing cascade approximation `exists_tendsto_cascade_overlapLaw` (whose top level is q_r = 1, so no residual per visit is needed) and Panchenko's (4.36) through the new corollary `integral_cascade_tilt_gaussian_overlap_eq` (`GaussianCascadeDensity.lean`: for tests of the overlaps only, the tilt changes nothing). New general lemmas in `LeafField.lean`: `isGaussianProcess_leafField_pi`, `integral_leafField_pi`, `integral_leafField_pi_mul` (the coordinates of vector labels give independent copies of the leaf field), and `integral_sqrt_leafField_pi_mul` (`FreshPattern.lean`, covariance 1{i = j} q(α ∧ β) with the increments √(q(p+1) − q p)). Kept: f bounded and Lipschitz (Lemma 4.7 needs the factor between two positive constants, and the cascade formula needs Lipschitz; both hold for f ∈ C_c^∞); the spaces in (1) are in `Type` (as in `exists_continuousMap_eq_monotonePathRecursion`, since Ψ is fixed before the cascade spaces are chosen).
    *Done for the unmarked overlap law.* Commit `7c2b9abc` supplied the finite restoration identity and equality of the two weak limits for two restored patterns. `PatternRestoration.lean` now proves `integral_eq_of_tendsto_overlapArray_patterns_add` and `eq_of_tendsto_overlapArray_patterns_add` for any fixed number `m` of added patterns, including none. The old two-pattern declarations were special cases without callers and were deleted on 22 December. The limit now follows from `tendsto_integral_integral_patterns_add`, which also covers tests of the fields of the restored patterns, for any functional with `IsRestoredMean`. The finite identity and limit lemmas share the notation `perturbedPerceptronOverlapLaw` with the finite-free-energy and pattern-increment statements. The proof uses the existing model-free Gaussian restoration functional and `Measure.ext_of_forall_integral_block_eq`; the concrete Ising configurations and the Gaussian pattern law are needed to identify the covariance of each fresh field with the spin overlap. Bounded Lipschitz `f` is enough here: boundedness controls the reweighting and Lipschitz continuity is used by the marked-cascade input. The proof fixes `m` so that one continuous functional applies along the whole filter. Both weak limits are supplied as in the paper after subsequence extraction. A convergence theorem for the full law from the omitted law alone is a separate generalization. One route is to use the compact support of the overlap arrays and show that finite-block tests identify every cluster point.

    *Done for good parameter sets.* `exists_good_parameters_forall_ghirlandaGuerra_perceptron_finset` applies Lemma 6.1 to any nonempty finite family of pattern-count sequences, on the same spin counts and with the same perturbation scale. `MeasureTheory.tendsto_measureReal_biInter_finset_of_tendsto_univ` works along arbitrary filters on varying finite measure spaces whose total masses converge, including the empty family. The model theorem uses nonemptiness to inherit containment in the parameter box from a member of the family. For the paper take the two counts `M` and `M - 2`; the latter's ratio to `s ^ 4` tends to zero by comparison with the full count. Lemma 6.1 itself only requires good parameters for the omitted system. The finite-family statement also gives the identities for limits of the full system. The assumption `N i ≠ 0` remains because the normalized self-overlap must be one.

    *Done for a finite cascade:* `exists_measurable_integral_pi_cascade_tilt_gaussian` in `GaussianCascadeDensity.lean` evaluates bounded measurable tests of both prefix overlaps and field values against products of normalized cascade measures. It fixes arbitrary deterministic root terms and permits any finite replica and mark types. The earlier overlap-only theorem is its zero-root specialization with a field-independent test. The finite path length stays because it is the depth of the cascade, and the normalizer uses the cardinality of the replica set. The probability kernels need only agree with the cascade weights almost everywhere. The theorem reuses the existing Gaussian change of density and the countable-product integral formula.

    *Done for continuity and rounding:* `exists_continuousMap_integral_tilted_cascade_gaussian` in `FreshPattern.lean` uses Lemma 4.7 to represent every bounded continuous test of overlaps and restored fields by one continuous function of the array law. Its values on finite cascades are the replica means with transformed marks. The unmarked restoration proof uses it with the projection onto overlaps. `exists_tendsto_roundedCascade_overlapLaw` lifts the atom-preserving rounded marginals to convergence of the full array laws using the closed embedding in `OverlapLawSpace.lean`. The test theorem permits arbitrary finite replica types and any monotone cascade levels starting at zero. Diagonal one is only needed for the rounding theorem on the unit interval. The mark-index measurable space is used in joint measurability, and discreteness makes the joint cascade field measurable coordinate by coordinate. `tendsto_integral_roundedCascadeMeasure_of_ae_tendsto` handles varying uniformly bounded moment tests after pullback by the grid, including subsequences, and absorbs the added endpoint masses. Its countably generated filter is the hypothesis of Mathlib's dominated convergence theorem. Ordinary weak convergence of the rounded measures is now a special case.

    *Done for weighted replica sampling:* `PrefixSecondMoment.lean` now factors the means for any finite set of independent label components, using `Measure.infinitePi_pi_map_transpose` and the finite-product integral formula. The old two-component square identities are specializations. For arbitrary finite sampling measures and measurable visits, `integral_integral_labelLaw_pi_pair_eq_prefixSecondMoment` replaces each component's pair test by its prefix second moment, and `integral_integral_labelLaw_pi_visit_eq_prod_integral` replaces its one-visit test by its mean. The common weight may depend on the full sample. Bounds ensure integrability for Fubini, and the sample need not be a finite-dimensional spin space.

    *Done for a common choice of transformed fields:* `exists_continuousMap_integral_tilted_cascade_gaussian` now takes an arbitrary family of bounded continuous tests. Each test has its own continuous functional on array laws, and all those functionals are evaluated on each finite cascade by the same transformation. In particular, the first- and second-moment tests use the same transformed field.

    *Done 22 Dec: the restored moments at a Ghirlanda–Guerra law* (new file `Perceptron/ParisiFormula/RestoredPairMoment.lean`, blueprint `thm:pp:restored-pair-moment`).
    - `exists_continuousMap_restoredPairMoment`: for f bounded and Lipschitz and h bounded continuous (the paper's h = f′), one continuous Ψ(s, D, b) on array laws per finite set s of restored patterns, bounded continuous weight D and replica b ∈ {0, 1}. Part (1) is the tilted two-replica mean of D(q(σ⁰, σᵇ)) ∏_{i∈s} h(g_i(σ⁰)) h(g_i(σᵇ)). Part (2): at every law Γ with the identities and diagonal 1 there is one nondecreasing a with values in [0, ‖h‖²], independent of s and D, with Ψ(s, D, 1)(Γ) = ∫ D a^{|s|} dΓ₁₂ and Ψ(s, D, 0)(Γ) = D(1) a(1)^{|s|}. So a_d = a(1) ≥ a on [0, 1], and the bound a_d ≤ ‖f′‖² holds. These are the moments 𝔼[D(R)B], 𝔼B², 𝔼B_d, 𝔼B_d² that `ae_eq_of_moments_and_add_eq_integral` needs, after the exchangeability identities turn B_N into one or two fixed patterns.
    - `exists_continuousMap_restoredVisitMoment`: the one-replica tests ∏_{i∈s} k(g_i(σ)) for bounded continuous k. At Γ there is a constant e_k with |e_k| ≤ ‖k‖ and value e_k^{|s|}. With k = u″ − x u′ this gives 𝔼C = c and 𝔼C² = c².
    - General lemmas: `StrictMono.exists_monotone_comp_eq` (new file `ForMathlib/Order/MonotoneExtension.lean`; any finite chain with ⊥, any preorders, `[Finite ι]`), `MeasureTheory.integral_prod_integral_eq_integral_integral_integral` (Fubini when the inner measure is a random measure indexed by the first factor; `ForMathlib/Probability/Kernel/Composition/IntegralCompProd.lean`), `integral_integral_prod_labelLaw_pi_pair_eq` and `integral_integral_prod_labelLaw_pi_visit_eq` (pair and one-visit moments for any random measure on the leaves, any finite replica type; new file `RuelleCascade/RandomTreePairMoment.lean`), `exists_monotone_integral_prod_labelLaw_pi_pair_eq` (the pair moments as one monotone step function of the overlap, plus the diagonal), and in `OverlapLawRounding.lean` `floor_div_grid_one`, `tendsto_floor_div_grid` (now also used by `tendsto_roundedCascadeMeasure`) and `exists_monotone_integral_eq_of_tendsto_roundedCascadeMeasure` (Helly plus rounding for any jointly continuous tests Φ(x, φ(x)), bounded for second arguments in [c, B]; also returns the subsequence and the pointwise limits).
    - Kept: ι : Type and the spaces in Type, inherited from `exists_continuousMap_integral_tilted_cascade_gaussian`. The functions a and φ are real functions on ℝ because Helly's theorem (`exists_subseq_monotone_tendsto`) is stated for ℝ → ℝ. D and h are bounded continuous because the selection needs continuity of D at almost every point and the functional Ψ needs bounded continuous tests.
    *Still open in (b):* combine these with the exchangeability identities (`integral_sum_pattern_eq_card_mul`, `integral_sum_sum_pattern_eq`) and the restoration of the two omitted patterns at finite N, to obtain the six moment hypotheses of `ae_eq_of_moments_and_add_eq_integral` for the limit law Λ′, and then the planned statement.
  - (c) Done as far as the cascade is concerned: `exists_integral_pathMark_mul_eq_prefixSecondMoment` (`PrefixSecondMoment.lean`) gives 𝔼[h(marks to α) h(marks to β)] = d at the common level for marks generated along paths from i.i.d. labels, with d nondecreasing, ≥ 0 and ≤ ‖h‖²_∞ (existing `monotone_prefixSecondMoment`, `prefixSecondMoment_le`). With `exists_measurable_transition_density` the tilted marks are of this form with uniform labels. The same lemma gives the product mean d_i² for two independent restored components generated by the same functions (from `integral_leafLabel_pi_two_mul_eq_sq`). The same lemma now also gives the one-visit means (21 Dec): at a single leaf the mean of h is ∫ g dτ^r, the same for every leaf, and over two independent components the product mean is its square. With h the residual-averaged (tilted) mean of f′² or of g(z) = f″(z) − z f′(z) on the final visit (4.19), these are d_d, e, d_d² and e². The bound d_i ≤ d_d is done at the cascade level (21 Dec): `prefixSecondMoment_le_integral_of_sq_le` gives d_i ≤ ∫ k dτ^r for any integrable k ≥ h², and with h the residual mean of f′ and k the residual mean of f′² the hypothesis h² ≤ k is Jensen's inequality for the residual's tilted law. Still to do at the model level: write the residual-averaged observables as bounded measurable functions of the path marks, and check h² ≤ k for them.
  - (d) Remaining: the monotone selection of a (`MonotoneSelection.lean`) and the passage of the finite identities (`integral_patternCorrection_add_patternCovariance_eq`, `integral_sum_pattern_eq_card_mul`, `integral_sum_sum_pattern_eq`) to the array limit, feeding `ae_eq_of_moments_and_add_eq_integral`.
    *Done 22 Dec for (6.14):* `integral_patternArray_correction_add_covariance_eq` (`PatternIntegrationByParts.lean`) reads the finite identity on the law Λ_N of the sampled arrays, written with the new scoped notation `patternArray[N, u', u'', x, σ]` (the pair of the two-replica array (R, B_N) and the one-replica array C_N, the shape of the planned statement). `integral_patternArray_correction_add_covariance_eq_of_tendsto` passes it to any weak limit along a filter when M/N is eventually bounded: 𝔼_Λ[C₁ + B₁₁] = 𝔼_Λ[R₁₂ B₁₂], which is the hypothesis on C + B_d of `ae_eq_of_moments_and_add_eq_integral`. The one extra hypothesis is that x u′(x) is bounded, true for f ∈ C_c^∞. New general lemmas: `Measure.integral_bind_map_infinitePi_comp` (observables of a random sample that also depend on the randomness; the existing `integral_bind_infinitePi_comp` is now its special case), `Measure.measurable_map_of_measurable_of_measurable_uncurry` (proved from Tau Ceti's `measurable_map_finiteMeasure_of_measurable_uncurry`; named apart from Tau Ceti's fixed-measure `measurable_map_of_measurable_uncurry`), `Measure.ae_bind_map_of_forall` (all in `ExchangeableMixture.lean`) and `ProbabilityMeasure.integral_eq_of_tendsto_integral_sub` (`Portmanteau.lean`; errors tending to 0 are allowed, as needed for the O(1/N) exchangeability identities). Still open in (d): the two exchangeability identities and the monotone selection of a. The exchangeability identities cannot be passed to the limit of Λ alone: they turn the moments of B_N into moments of one or two fixed patterns, which are then computed by restoring those patterns on the omitted system. So they wait for step (b), which is now the bottleneck of Proposition 6.2.
  - **Proposition 6.2 is proved (22 Dec).** `RestoredCovariance.lean`, blueprint `prop:pp:restored-covariance`: `ae_restored_covariance_of_tendsto` (any additional energy independent of the patterns, when the omitted overlap laws converge to a Ghirlanda–Guerra law) and `exists_good_parameters_forall_restored_covariance` (the paper's statement, with the good parameter sets of Lemma 6.1). The systems have `M i + 2` and `M i` patterns, which avoids the subtraction `M - 2`. `f` is C² with compact support, the function `a` is monotone on ℝ, and `a_d = a 1`. The moments of the empirical means are in `PatternMeanMoments.lean`; `moments_of_tendsto_patternArray` handles B and C with one lemma. `integral_eq_of_tendsto_overlapArray_patterns_add` and `eq_of_tendsto_overlapArray_patterns_add` now hold for any independent additional energy, not only for the perturbation. Kept: the disorder spaces `Ω i` are in `Type`, because `IsRestoredMean` fixes this universe; `u''` is continuous, because the restored moment functionals need continuous tests. The text and the draft statement below are kept as a record.
  - Statement: Proposition 6.2 itself is not yet in the library. It needs the joint law of (R_lm, B_N(x^l, x^m), C_N(x^l)) under the perturbed Gibbs measure and of the omitted system; write it as a notation in the style of `enrichedGibbs[…]`, not as a one-line def.
  *Correction (22 Dec): N → ∞ is a hypothesis.* The first draft of the statement omitted it. It is needed: `OneSpinCounterexample.lean` proves that for N = 1, a fixed number M ≥ 1 of patterns and an odd continuous u' ≠ 0, the diagonal B₁₁ = ∑ₐ u'(xₐ)² is not almost surely constant in any weak limit, for every perturbation (`not_ae_patternArray_one_spin_eq_const_of_tendsto`), and that such limits exist (`exists_tendsto_patternArray_one_spin_not_ae_eq_const`). Blueprint: `lem:pp:one-spin`, `rem:pp:spins-to-infinity` and the errata section. The compactness of the sampled arrays, which the proof of Proposition 6.2 can also use, is `exists_tendsto_subseq_patternArray` (`PatternArrayCompactness.lean`), for all N i, M i with M i / N i bounded. The law of a statistic that does not depend on the sample is the general lemma `Measure.map_bind_map_eq_map_of_forall` (`ExchangeableMixture.lean`).
  *Planned statement (22 Dec).* The draft below type-checks against the library (with `sorry`, in a scratch file only; it is not in the library). Design choices: the full system's sampled arrays are a pair, the two-replica array (R_lm, B_N(x^l, x^m)) and the one-replica array C_N(x^l), so the law lives on `(ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ)`. (Arrays with values in `ℝ × ℝ × ℝ` would also be natural, but instance search fails to find the weak topology on `ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ × ℝ)`, although it finds it for `ℕ → ℕ → ℝ × ℝ` and for `ℝ × ℝ × ℝ`.) The arrays depend on the patterns, so the replicas are mapped inside the `bind` over the disorder. The omitted system is the same perceptron with `M i - 2` patterns. The good parameter sets are existential, as in Lemma 6.1 (`exists_good_parameters_forall_ghirlandaGuerra_perceptron`), so the theorem holds for every parameter sequence eventually in them and along every subsequence `l' ≤ l`. The function `a` is monotone on a set `T` of full measure for the two-replica overlap law, as in the paper ("a µ-full ordered subset"); the bound `a_d ≤ α‖f′‖²_∞` is stated for every bound `D` of `|f′|`, to avoid a `⨆`. The paper's hypotheses are `f ∈ C_c^∞` and `M_N/N → α`; once the proof is written, check which of them it really uses.
```lean
theorem planned_restored_covariance_perceptron {ι : Type*} {l : Filter ι}
    {N M : ι → ℕ} (hN : ∀ i, N i ≠ 0) (hM : ∀ i, 2 ≤ M i) {α : ℝ}
    (hNtop : Tendsto N l atTop) (hα : Tendsto (fun i => (M i : ℝ) / N i) l (𝓝 α))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {s : ι → ℝ} (hs0 : ∀ i, 0 < s i) (hst : Tendsto s l atTop)
    (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0)) :
    ∃ S : ι → Set (ℕ → ℝ), (∀ i, MeasurableSet (S i)) ∧
      Tendsto (fun i => uniformParameters[ℕ].real (S i)) l (𝓝 1) ∧
      ∀ (y : ι → ℕ → ℝ), (∀ᶠ i in l, y i ∈ S i) →
      ∀ {l' : Filter ι} [l'.NeBot] {Λ : ι → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
        {Λ' : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
        {Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Λo' : ProbabilityMeasure (ℕ → ℕ → ℝ)},
        l' ≤ l → Tendsto Λ l' (𝓝 Λ') → Tendsto Λo l' (𝓝 Λo') →
        (∀ i, (Λ i).toMeasure = (patternLaw[M i, N i].prod tensorField[N i]).bind fun z =>
          (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
            ∑ a, f patternField[N i, σ, z.1 a] + perturbation[N i, s i, y i, σ, z.2]).map
              fun σ => (fun k k' => (overlap[N i, σ k, σ k'],
                (N i : ℝ)⁻¹ * ∑ a, deriv f patternField[N i, σ k, z.1 a] *
                  deriv f patternField[N i, σ k', z.1 a]),
                fun k => (N i : ℝ)⁻¹ * ∑ a, (deriv (deriv f) patternField[N i, σ k, z.1 a] -
                  patternField[N i, σ k, z.1 a] * deriv f patternField[N i, σ k, z.1 a]))) →
        (∀ i, (Λo i).toMeasure = ((patternLaw[M i - 2, N i].prod tensorField[N i]).bind fun z =>
          Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
            ∑ a, f patternField[N i, σ, z.1 a] + perturbation[N i, s i, y i, σ, z.2]).map
              fun σ k k' => overlap[N i, σ k, σ k']) →
        (Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))).map (fun X k k' => (X.1 k k').1) = Λo' ∧
        ∃ (a : ℝ → ℝ) (ad c : ℝ) (T : Set ℝ),
          (Λo' : Measure (ℕ → ℕ → ℝ)).map (fun X => X 0 1) Tᶜ = 0 ∧ MonotoneOn a T ∧
          (∀ r ∈ T, 0 ≤ a r ∧ a r ≤ ad) ∧
          (∀ D, (∀ x, |deriv f x| ≤ D) → ad ≤ α * D ^ 2) ∧
          c + ad = ∫ r, r * a r ∂(Λo' : Measure (ℕ → ℕ → ℝ)).map (fun X => X 0 1) ∧
          ∀ᵐ X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), ∀ k k',
            (k ≠ k' → (X.1 k k').2 = a (X.1 k k').1) ∧ (X.1 k k).2 = ad ∧ X.2 k = c := by
```

**Duplicate removed (21 Dec).** `exists_parameters_forall_isGhirlandaGuerraOverlapLaw_perceptron` (`FiniteFreeEnergy.lean`, stage 14.1) repeated the 20-line setup of `exists_good_parameters_forall_ghirlandaGuerra_perceptron` (Lemma 6.1). It is now a seven-line corollary of it, through `exists_eventually_mem_of_tendsto_measureReal_one` with the zero function, in the same way as review item 10(b) did for the model-free theorems.

**Kept as is, with reasons.** The concrete types `Fin N → ℤˣ`, `Fin r → ℕ` and the Gaussian pattern law in `ContactPointUpperBound.lean` are the model of the paper; the model-free parts are already in `Portmanteau.lean` (closed and finite supports, general `NormalSpace` targets, any filter). The new Portmanteau lemmas are general and well placed; `ae_mem_of_tendsto_of_isClosed` was also used to shorten `tendsto_integral_of_ae_abs_le`, which is good reuse.

### Review of the commits f050071b..2c0eabd1 (2026-12-22)

This review covers the perceptron part of the last 50 commits. The statements were read in Lean; the proofs were only sampled. Hypotheses against the source text and the generality of single lemmas were covered by two separate reviews, whose results are at the end of this section.

**Verdict.** The commits follow the plan. Stage 14.5 is finished, and steps 1 to 8 of Stage 14.6 are proved in the planned order. The main theorems of steps 7 and 8, Proposition 6.2 and `exists_forall_ising_spin_rotation_le` use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

**What was done.**

- Proposition 6.2 (`exists_good_parameters_forall_restored_covariance`): on sets of parameters of probability tending to 1, the restored covariance is `a(R)` off the diagonal and `a(1)` on it, with `a` nondecreasing, and `c + a(1) = ∫ r a(r)`.
- One fresh spin (`exists_tendsto_isingEntropy_le_of_fresh_spin`) and the exchangeability of the spins (`integral_mul_spin_mul_spin_perturbedPerceptron`).
- Tools for steps 9 and 10 that this plan had not recorded: `RotationIncrement.lean`, `IsingSpinRotation.lean`, `MeanSquareEnergyComparison.lean`, `SplitIndependentEnergyTerms.lean`, `IndependentLinearForms.lean`, `TwoParameterGrowth.lean`. The main theorems of `IsingSpinRotation.lean` and `TwoParameterGrowth.lean` have no caller yet.

**Deviations from the paper.** The three simplifications listed under "Stage 14.6: design and status" are sound for a lower bound. By (6.14), the limit of the spin increment is `c / 2 + L ≥ S(p)`, so the inequality of step 7 is enough.

**To do, in order.** (Items 1 to 6 are done, see "Stage 14.6: design and status". Item 7 was finished on 22 December.)

1. *Rotation identity.* No lemma yet connects `patternField` on `N + 1` spins with the rotation in `IsingSpinRotation.lean`. The following statement was compiled in a scratch file:

   ```lean
   theorem inv_sqrt_mul_dotProduct_snoc_eq_rotation {N : ℕ} (hN : N ≠ 0) (σ x : Fin N → ℝ) (z t : ℝ) :
       (fun i => (√((N + 1 : ℕ) : ℝ))⁻¹ * (Fin.snoc σ z : Fin (N + 1) → ℝ) i) ⬝ᵥ
           (Fin.snoc x t : Fin (N + 1) → ℝ) =
         Real.cos (Real.arctan (√(N : ℝ))⁻¹) * ((fun i => (√(N : ℝ))⁻¹ * σ i) ⬝ᵥ x) +
           Real.sin (Real.arctan (√(N : ℝ))⁻¹) * (z * t)
   ```

2. *Two-sided bound for one spin.* Hypothesis `hC` of `Eventually.sub_le_inv_mul_of_le_add_mul` needs `|F (n+1) m - F n m| ≤ C`, but `exists_forall_ising_spin_rotation_le` bounds the increment only from below. The upper bound should follow from Jensen's inequality and `exists_forall_integral_exp_sum_rotation_sub_le` with `c = 1`.
3. *Mean-square input.* Derive `𝔼⟨(C_N - c)²⟩ → 0` from `C_k = c` in Proposition 6.2 and boundedness. This is the integral on the left of the smallness hypothesis of `exists_forall_ising_spin_rotation_le`.
4. *Swap of the perturbation.* Reuse `abs_integral_log_sum_exp_sub_le_of_covariance`, `abs_integral_pi_count_tilted_sub_le_of_covariance` and `Filter.exists_tendsto_atTop_and_tendsto_sq_sub_sq`.
5. *Fit to `FreshSpin.lean`.* The kernel `q i : S i → S i → ℝ × ℝ` is deterministic, but the field covariance depends on the patterns. So `S i` must contain the patterns. The hypothesis `hv` is required for every `i`, while `M / N ≤ α + 1` holds only eventually: weaken it to `∀ᶠ i in l`, or reindex.
6. *Index ranges.* Proposition 6.2 uses `M i + 2` patterns. For `α = 0` the filter of `TwoParameterGrowth.lean` contains pairs with fewer than two patterns, so `α = 0` needs a separate argument.
7. *Clean-up.* (Done on 22 December; the numbers below are from the audit.)
   - `integral_count_tilted_prod_units` is the case `L = 0` of `integral_count_tilted_cavity_units` (`IsingCavityIdentity.lean`). Checked in a scratch file: after `isProbabilityMeasure_tilted`, `simpa using integral_count_tilted_cavity_units H 0 fun a ε => ψ (a, ε)` proves it.
   - `memLp_two_prod_of_forall` belongs in a measure theory file. The working tree already contains a more general replacement, `memLp_prod_of_forall_section`.
   - Split the longest proofs: `exists_forall_ising_spin_rotation_le` (about 173 lines), `Eventually.sub_le_inv_mul_of_le_add_mul` (167), `exists_tendsto_isingEntropy_le_of_fresh_spin` (146), `exists_forall_integral_sq_sum_rotation_sub_le` (118), `exists_forall_abs_comp_rotation_sub_le` (113), `ae_restored_covariance_of_tendsto` (111), `exists_continuousMap_integral_tilted_pi_gaussian_of_integral_sq_le` (105).
     **Status (22 December).** The line counts include the statement. `Eventually.sub_le_inv_mul_of_le_add_mul` has 62 lines. The others that were split are:
     `exists_forall_abs_comp_rotation_sub_le` 116 → 65 (`norm_third_deriv_comp_rotation_le`, for any three bounded functions);
     `exists_forall_integral_sq_sum_rotation_sub_le` 128 → 89 (`sq_sum_rotation_sub_le`, pointwise);
     `exists_continuousMap_integral_tilted_pi_gaussian_of_integral_sq_le` 128 → 94 (`abs_min_sub_le_sq_div` in an ordered field, `integrable_prod_and_integral_le_of_integral_le`, and `abs_inv_pow_mul_integral_pi_min_sub_le` for any probability measure);
     `exists_forall_ising_spin_rotation_le` 173 → 108 (`exists_forall_rotation_energy_sub_linear_le`, for any probability measure on a finite set and any signs);
     `exists_tendsto_isingEntropy_le_of_fresh_spin` 174 → 108;
     `eventually_isingEntropy_le_spin_increment` 146 → below 60 (`exists_tendsto_isingEntropy_le_cavity_field`, for any activation with a bounded derivative).
     Kept: `ae_restored_covariance_of_tendsto` (137 lines). It assembles facts that are already separate lemmas, and a split would restate their conclusions.
   - Four lines have more than 100 characters: `IsingSpinRotation.lean` 102 and 250, `StarCavity.lean` 168, `CascadeFieldOverlap.lean` 25 (numbers at 2c0eabd1).
   - The blueprint and `lean_decls` do not name the main results of the six files listed above, nor `exists_continuousMap_integral_cosh_tilt_overlap` and `integral_cascade_overlap_eq_integral_stepPath`.

**Update after f7a182cc and b1666151 (same day).** These commits already carry out part of the to-do list above. `exists_forall_spin_increment_le` (`SpinIncrement.lean`) contains the rotation identity of item 1 (`patternField_snoc`) and the swap of the perturbation of item 4, both for the free energy (lower bound) and for tests of two replicas. Item 3 (the mean-square input) and the use of the theorem in item 5 are still open, because its error is stated in terms of `𝔼⟨(C_N - c)²⟩`. `integral_count_tilted_prod_units` was moved to `IsingCavityIdentity.lean`. The redundant hypotheses `hN0`, `hs0`, `hBi` and `[Nonempty X]` found by the source audit are removed.

**Hypotheses against the source texts.** No compared statement contradicts its source, is vacuous, or assumes the final conclusion of the source. Two hypotheses need attention:

- **Discharged (22 Dec)** by `tendsto_integral_cosh_tilt_fresh_spin_sub`: `hexch` in `exists_tendsto_isingEntropy_le_of_fresh_spin` (`FreshSpin.lean`) is derived in the paper from (7.17) and Lemma 7.1. It may stay in this auxiliary theorem, but Proposition 7.3 must discharge it.
- **Removed (22 Dec):** `hC` in `Eventually.sub_le_inv_mul_of_le_add_mul` bounds the increments in `n` on both sides, while Lemma 7.1 gives a lower bound only. The lower half follows from `h` and `hB`. The upper half can probably be dropped as well, by averaging `F n` over a window that moves at speed `α`; this argument is on paper only (estimate: 100 to 150 lines). Either this or the upper bound of item 2 is enough. Choose the shorter one.

The cascade files were not compared line by line with Panchenko's book.

**Generality: improvements still to apply.** (All nine items were applied on 22 December, commit 775bb7e5.) The first fourteen findings of the audit were checked in scratch files, and most are applied in b1666151. The following are open. The proofs are in `docs/agent_reports/20261222_audit_last_50_commits/` of the outer repository (`lean/RoundTwo.lean`, `lean/QuantileGen.lean`); the numbers are those of the report there.

1. (15, 16) `MonotoneLawConvergence.lean`: for monotone functions on `(0, 1)`, convergence of the laws gives almost everywhere convergence of the whole family, without a subsequence and without a common bound. The construction of a monotone function with a given law takes three lines with Tau Ceti's `Measure.quantile`. The subsequence in `FreshSpin.lean` should then be unnecessary.
2. (17) `QuadraticTaylor.lean`, the bound from `‖f' t‖ ≤ C |t - x₀| ^ n`: two lines with `TauCeti.norm_image_sub_le_of_norm_deriv_le_mul_abs_sub_pow`.
3. (18) `LogCoshStrongLaw.lean`: the strong law, simultaneous in a parameter, holds for every observable that is Lipschitz in a parameter from a separable pseudometric space, with values in a Banach space.
4. (19) `ExchangeableMixture.lean`: the equivalence `ae_bind_map_iff`; the present lemma is a corollary.
5. (22) `MeasurePreservingSymmetry.lean`: only one term must be integrable.
6. (23) `SinCosEndpoint.lean`: a corollary for a nonnegative derivative, used in `Interpolation/Covariance.lean` and `GaussianLogSumExpConcentration.lean`.
7. (24) `GaussianPiLinearForm.lean`: one integrability lemma for products of Wick exponentials instead of the same proof twice.
8. (26) `FiniteFreeEnergy.lean`, theorem for a finite set `A` of parameters: `A.Nonempty` is not needed. The scratch proof is for the statement at 2c0eabd1 and must be adapted.
9. (27, 28) Low value: `TwoReplicaOverlap.lean` for features in `L²`; `ConditionalMeanIdentification.lean` with `R` almost everywhere measurable.

**Kept as they are, with the reason.**

- `integral_tilted_cascade_overlap_ge` and `integral_cascade_tilt_gaussian_overlap_eq`: from the statements, neither implies the other. The first allows any marks but only one event; the second allows any bounded function of the overlaps but only Gaussian marks. No common generalization was attempted.
- Prefix moments: the marks of all levels keep one law, since no caller has different laws.
- Restored moments and covariance: two replicas, since only pairs are used.
- `TwoParameterGrowth`, `ComonotoneSum`, `MonotoneExtension`: they use floors, the metric and the order of `ℝ`.
- `DiagonalQuadraticForm`: the constant `1/4` is numeric, and the Gaussian moment bound depends on it. The constants of `RotationIncrement` are used in later bounds.
- `integral_mul_spin_mul_spin_eq_integral_mul_overlap`: already valid for any replica type and any law invariant under permutations of the sites.
- `OneSpinCounterexample`: one spin and odd `u'` are the content of the counterexample.
- `QuadraticTaylor.lean`, second-order bounds: Tau Ceti's versions need the last derivative Lipschitz on the whole interval, while ours need the bound at the base point only.
- `exists_subseq_isMonotonePath_tendsto`: Helly's theorem; the search found no version in Mathlib.
- `IntegralCompProd.lean`, bounded version: both callers have bounds and not integrability.

## Sequencing, shared work and risks

**Status, 23 December.** Both main theorems, the O(1/N) rate (12.5) and the overlap CLT (12.7) are proved. The order of the remaining work, the extensions of M14, is in the to-do list near the top. Route B waits for Phase 3b.

Stage graph (arrows mean "feeds"; the two deliverables, 14.7-14.8 and 12.6, are proved; still open is Route B, which is deferred to Phase 3b):

```text
M14:      14.0-14.1 Statement, ultrametric -> 14.3 Cascades, marks -> [Gate: OpenAI route]
          -> 14.4 Upper bound (hardest) -> 14.5-14.6 Covariances, lower bound
          -> 14.7-14.8 Theorem 2.3, every f
Shared:   14.2 Finite recursions (weights in [0, 1], variations, heat identities, concavity)
          -> feeds 14.4 and 12.B2
M12 B:    12.B1 Field h in the formula -> 12.B2 Finite-step optimality
          -> 12.B3 Explicit RS estimates -> 12.B4 delta_q is the minimizer
M12 A:    12.0-12.1 Statement, RS facts -> 12.2 Two-replica Guerra bound -> 12.3 Flatness of 1RSB
          -> 12.4 Gronwall, tail bound -> 12.6 Lopatto Thm 1.1, alpha <= 1
          12.4 -> 12.5 O(1/N) rate -> 12.7 Overlap CLT
Link:     12.B3 and 12.3 share the same Gaussian estimates
```

The dashed link marks the one place where the two M12 routes overlap: Kusuoka–Nakajima’s flatness step (12.3) is Lopatto’s explicit Gaussian analysis in one-step form, so 12.B3 can reuse it.

**Shared infrastructure, built once.**

- **Done (17 Dec).** Finite Parisi recursion with weights in \[0, 1\], including the expectation step at weight 0: `parisiRecursion` itself was generalized (`WeightedGaussianRecursion.lean`). Used by OpenAI §3; available to Lopatto §3.
- **Done (17 Dec).** First variations of the recursion in the path (`StepPathFirstVariation.lean`, `RecursionFirstVariation.lean`, `RecursionTerminalVariation.lean`). Used by OpenAI Lemma 3.1; available to Route B’s optimality step.
- **Partly done.** Tilted Gaussian chains and their means (`RecursionTiltedMean.lean`, Panchenko’s tilted kernels in `DensityWeight.lean`) are in. The cosh-reweighted law of X\_t that replaces Lopatto’s SDE in §5 is not; it is needed only by Route B.
- **Done (17 Dec).** Concavity along paths of a finite recursion (OpenAI Thm 3.5), proved by supermodularity and a general translation-submodularity lemma, with no second derivatives. A candidate tool for the Auffinger–Chen convexity in Route B.
- **Done, differently.** Free-energy concentration came from a general Efron–Stein lemma (`variance_pi_le_sum_sq_of_abs_sub_le`): Var ≤ Σcᵢ² for leave-one-out comparisons, with no Lipschitz bound on the activation. It serves 14.1 and Lemma 5.2, and can serve the tail bound of 12.4.

**Risks and fallbacks.**

| Risk | Where | Fallback |
| --- | --- | --- |
| A mistake in a statement or definition, since both sources are unrefereed and no second-reader sign-off is recorded | 14.0, 12.0 | Review before announcing: 𝒫\_f(α), S\_I and the log 2 shift for M14; the free energy and the condition α ≤ 1 for M12 |
| Route B’s convexity over all measures is out of reach | 12.B2 | Keep Route B finite-step; Route A already delivers the theorem |
| Long proofs slow later reuse | all of M14 | Split them when a file is next touched; `exists_forall_spin_increment_le` still has 196 lines |
| Resolved: the limit passage of §6 and the size of §7 | 14.5, 14.6 | Done 22 Dec; Fu–Sohn’s alternatives were not needed |
| Resolved: duplicating RSAT | 12.2–12.4 | The proof is native to LML’s SK model and has its own coercivity argument |
| Resolved: synchronization, Lemma 5.5 for countably many labels, and normalizations (log 2, N vs N + 1, ⌊αN⌋) | 14.0, 14.4 | Done 17–20 Dec |

## Literature in LML/docs and sources

Twenty-six files are saved in `LML/docs/literature/`, under `M12_AT_line/` and `M14_Ising_perceptron/`. `README.md` there says why each file is included. Fu and Sohn’s preprint was added by hand afterwards, making 27 files. Originally it could not be fetched: Fu and Sohn’s preprint is on hexagonmath.org, which this session’s network settings block, so it needs a manual download. OpenAI’s Lean comparator is saved as `.lean.txt` so Lake never builds it. The text of the OpenAI Ising paper, extracted with `pdftotext` on 18 December, is `M14_Ising_perceptron/OpenAI_2026_free_energy_Ising_random_perceptron.txt`; cite line numbers of that file.

**Main targets**

- [OpenAI, The free energy of the Ising random perceptron (24 Sep 2026)](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-free-energy-of-the-Ising-random-perceptron-September-24-2026/The-free-energy-of-the-Ising-random-perceptron-September-24-2026.pdf)
- [OpenAI, Lean scope note for the perceptron papers](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/docs/222.md)
- [P. Lopatto, Replica symmetry up to the de Almeida–Thouless line in the SK model (arXiv:2604.11921)](https://arxiv.org/abs/2604.11921)
- [S. Kusuoka, S. Nakajima, A quantitative replica-symmetric bound for SK in the entire AT region (arXiv:2608.23413)](https://arxiv.org/abs/2608.23413)
- [RSAT Lean artifact, njimaMath/research\_public](https://github.com/njimaMath/research_public/tree/main/RSAT) (commit e2d8af0, 2 Dec 2026)

**M14 background**

- [D. Fu, Y. Sohn, Parisi formula for Ising and spherical perceptrons (hexagon 2610.00154)](https://hexagonmath.org/2610.00154v1)
- [H.-B. Chen, J.-C. Mourrat, On Hamilton–Jacobi equations and perceptron models (arXiv:2611.20870)](https://arxiv.org/abs/2611.20870)
- [E. Bolthausen, S. Nakajima, N. Sun, C. Xu, Gardner formula for Ising perceptron models at small densities (arXiv:2111.02855)](https://arxiv.org/abs/2111.02855)
- [S. Nakajima, Uniqueness of the RS saddle point for the Ising perceptron (arXiv:2512.23195)](https://arxiv.org/abs/2512.23195); its Lean proof is in the same repository, under `perceptronFixed/`
- [Y. Shmalo, The storage capacity of the Ising perceptron (arXiv:2607.11010)](https://arxiv.org/abs/2607.11010)
- [S. Franchini, F. Concetti, G. Bardella, The constructive cavity method for the Ising perceptron (arXiv:2610.39141)](https://arxiv.org/abs/2610.39141)
- [J.-C. Mourrat, Nonconvex interactions in mean-field spin glasses (arXiv:2004.01679)](https://arxiv.org/abs/2004.01679)
- [D. Panchenko, Free energy in the mixed p-spin models with vector spins (arXiv:1512.04441)](https://arxiv.org/abs/1512.04441)

**M12 background**

- [A. Jagannath, I. Tobasco, Some properties of the phase diagram for mixed p-spin glasses (arXiv:1504.02731)](https://arxiv.org/abs/1504.02731)
- [A. Jagannath, I. Tobasco, A dynamic programming approach to the Parisi functional (arXiv:1502.04398)](https://arxiv.org/abs/1502.04398)
- [A. Auffinger, W.-K. Chen, The Parisi formula has a unique minimizer (arXiv:1402.5132)](https://arxiv.org/abs/1402.5132)
- [W.-K. Chen, On the AT line in the SK model with centered Gaussian external field (arXiv:2103.04802)](https://arxiv.org/abs/2103.04802)
- [J.-C. Mourrat, A. Schertzer, On the local nature of the AT line for mixed p-spin glasses (arXiv:2602.04383)](https://arxiv.org/abs/2602.04383)
- [P. Lopatto, Full replica symmetry breaking in the SK model (arXiv:2607.11756)](https://arxiv.org/abs/2607.11756)

**Related LML docs**

- [Formalization roadmap](https://claude.ai/artifact/4q7GK3bXfZ7oMZKJqRDq8u) (milestones M12 and M14)
- [Panchenko’s methods applied to Talagrand’s models](https://claude.ai/artifact/YK5WCR2WgWcoF9kYZVFepj)

## Status of the Lean work

Updated 17 December 2026; the rows for 14.4, the file table and "Open: the limit theorem" were brought up to commit 3924accb on 19 December 2026. The code described here is **installed in the library** (in the working tree on top of commit 0f11454f). **The limit theorem (Theorem 2.3) was proved on 22 December 2026**, without extra conditions (`tendsto_integral_perceptronFreeEnergy`).

| Stage | Status |
| --- | --- |
| 14.0 Statement | Definitions and first properties proved. The second reader has not signed off the statement yet. |
| 14.1 Identities in the limit | Proved: the Ghirlanda-Guerra identities for the perturbed perceptron, for every measurable `f` with 𝔼 exp\|f(G)\| < ∞. |
| 14.2 Recursion analysis | Proved: Lemma 3.1, Proposition 3.2, Corollary 3.3, Lemma 3.4 and Theorem 3.5, also for general monotone paths and for measurable `f` with linear growth. (3.7) needs a Lipschitz `f`. |
| 14.3 Cascade limits | Proved for one fresh pattern (Lemma 4.8), and Lemma 4.7 for families of tests with any finite numbers of replicas and restored fields (`exists_continuousMap_integral_tilted_cascade_gaussian`, used in 14.5). |
| 14.4 Upper bound | **Done (Proposition 5.1, 20 Dec).** All Section 5 ingredients and the full assembly of Proposition 5.1 (`ContactPointUpperBound.lean`, `prop:pp:upper-bound`) are installed and verified with only standard axioms (`propext`, `Classical.choice`, `Quot.sound`): `integral_enrichedLogPartition_succ_sub_eq_freshPattern`, `cascadeComparisonFunctional_test_le`, `exists_fieldCap_of_isMinOn`, `sum_tail_le_integral_overlap_of_isMinOn`, `le_freshPattern_of_isMinOn_t`, `eventually_integral_perceptronFreeEnergy_le_cascade_stepPath`, `eventually_integral_perceptronFreeEnergy_le_stepPath`, `eventually_integral_perceptronFreeEnergy_le`, and `limsup_integral_perceptronFreeEnergy_le`. Holds for every bounded measurable `f`, `α ≥ 0`, and `M N / N → α` (covers `M N = ⌊α N⌋` and `N + 1` spins). |
| 14.5 Restored pattern | **Done (22 Dec).** Ingredients for Lemma 6.1 and Proposition 6.2 (see the review of 20 December), and the exact finite-size identity behind (6.14), summed over the patterns (`integral_patternCorrection_add_patternCovariance_eq`, 20 Dec). **Proposition 6.2 proved on 22 Dec** (`exists_good_parameters_forall_restored_covariance`). |
| 14.6 Lower bound | **Done (22 Dec);** see "Stage 14.6: design and status" below. |
| 14.7 Assembly | **Theorems 2.3, 8.3 and 8.5 proved (22 Dec),** `FreeEnergyLimit.lean`, `IntegrableStepPath.lean`, `IntegrableActivation.lean`, `PatternLawUniversality.lean`, `SignPatternCounterexample.lean`. |
| 14.8 | **Done (22 Dec),** `ReplicaSymmetricFormula.lean`. |
| M12 | 12.1–12.4 and 12.6 done (22 December), with the exponential tail bound (23 December). 12.5 is done for the SK model itself (23 December): the limits of the second moments, the bound C/N for the second moment near every point, and the rate 1/N of the free energy on compact sets. The second moment for the systems inside the smart path is open and is not needed for the rate. 12.7 is done (23 December). Route B is not started. Route B (12.B2) can use the recursion lemmas below. |

The whole library builds and passes `lake lint` with this code. The main theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`. The blueprint chapter is `spinglasses_perceptron_parisi.tex`. It has full proofs, the planned limit theorem as a remark, and a last section on the differences from the paper.

**Files and main declarations.** Paths are relative to `LeanMachineLearning/`. Declarations without a namespace below are in `SpinGlasses` or `ProbabilityTheory`.

| Content | Declarations | Files | Hypotheses |
| --- | --- | --- | --- |
| One tilted step, (2.3), (3.2), (3.3) | `logMeanExp`, `monotoneOn_logMeanExp`, `continuousOn_logMeanExp`, `hasFDerivAt_logMeanExp_of_dominated`, `hasDerivAt_logMeanExp_comp_add`, `hasDerivAt_logMeanExp_sqrt_gaussianReal` | `ForMathlib/Probability/Moments/LogMeanExp.lean`, `LogMeanExpNoise.lean`, `GaussianLogMeanExp*.lean` | Any measure and random variable for the operator; (3.3) needs `U` twice differentiable with bounded derivatives and variance > 0 |
| Recursion with any real weights | `parisiRecursion` (definition changed in place), `parisiRecursion_le_parisiRecursion`, `parisiRecursion_eq_of_forall_sum_eq` | `SpinGlasses/Panchenko/ParisiFormula/WeightedGaussianRecursion.lean` | `f` measurable with linear growth |
| V\_f, ℓ, S\_I, 𝒫\_f(α) | `stepPathRecursion f 1`, `isingFieldFunctional`, `isingEntropy`, `perceptronParisiValue` | `SpinGlasses/Perceptron/ParisiFormula/StepPathRecursion.lean`, `VariationalFormula.lean` | — |
| Independence of the partition | `stepPathRecursion_eq_of_ae_eq`, `isingFieldFunctional_eq_of_ae_eq` | same | `f` measurable with linear growth |
| (2.10) and finiteness | `mul_integral_le_perceptronParisiValue`, `perceptronParisiValue_le`, `coe_perceptronParisiValue` | `VariationalFormula.lean` | `f` measurable with linear growth, α ≥ 0 |
| Constant paths: F(α, r, q) = log 2 + αV\_f(q) + ℓ(r) + rq/2 | `perceptronRSFunctional_eq_stepPathRecursion_add` | `VariationalFormula.lean` | r, q ≥ 0 |
| Lemma 3.1, (3.4) and (3.5) | `hasDerivWithinAt_stepPathRecursion_segment`, `hasDerivWithinAt_isingFieldFunctional_segment` | `StepPathFirstVariation.lean`, `FieldFunctionalVariation.lean` | (3.4): `f` twice differentiable, f′ and f″ bounded |
| Proposition 3.2, (3.7) to (3.9) | `abs_stepPathRecursion_sub_le`, `stepPathRecursion_le_of_forall_integral_le`, `abs_isingFieldFunctional_sub_le` | `StepPathOrder.lean`, `FieldFunctionalVariation.lean` | (3.7): `f` Lipschitz; (3.9): `f` measurable with linear growth |
| Corollary 3.3, (3.11) | `perceptronParisiValue_eq_iInf_lt_one` | `InfimumBelowOne.lean` | `f` measurable with linear growth, α any real number |
| Lemma 3.4 | `integral_tilted_comp_add_mul_gaussianReal_le_of_abs_le` | `ForMathlib/Probability/Moments/GaussianTiltedAbsMonotone.lean` | U even, A nondecreasing in \|x\|, exponential integrability; U need not be convex |
| (3.13), (3.16) | `stepPathDerivSecondMoment_le_of_eq_off`, `fieldDerivSecondMoment_le_of_add_const` | `FieldSecondMomentOrder.lean` | (3.13): `f` even, convex, f′ and f″ bounded |
| Theorem 3.5 | `isingFieldFunctional_le_sub_integral` (3.12), `isingFieldFunctional_concave` | `FieldFunctionalConcavity.lean`, `FieldOverlapPath.lean` | Any two step paths, with any partitions |
| Entropy of the overlap path | `isingEntropy_fieldOverlapPath` | `FieldOverlapPath.lean` | Any step field |
| General monotone paths | `IsMonotonePath`, `monotonePathRecursion`, `tendsto_stepPathRecursion_monotonePathRecursion`, `monotoneFieldFunctional_concave`, `perceptronParisiValue_eq_iInf_isMonotonePath` | `MonotonePath.lean`, `MonotonePathFormula.lean` | `f` measurable with linear growth |
| Lemma 8.1 | `exists_contDiff_forall_abs_perceptronFreeEnergy_sub_le` | `FiniteFreeEnergy.lean`, `StepPathApproximation.lean` | `f` measurable with linear growth |
| Lemma 4.10, (8.4) | `variance_perceptronFreeEnergy_le`, `integral_perceptronFreeEnergy_mem_Icc` | `FiniteFreeEnergy.lean` | `f` measurable, 𝔼 exp\|f(G)\| < ∞ |
| Section 4.1 | `exists_parameters_forall_isGhirlandaGuerraOverlapLaw_perceptron` | `FiniteFreeEnergy.lean` | same |
| Lemma 4.6 for one field | `integral_integral_log_integral_exp_cascade` | `CascadeStepPath.lean` | `f` Lipschitz |
| Lemma 4.8 | `exists_continuousMap_eq_monotonePathRecursion`, `tendsto_meanLogZ_succ_pattern_sub` | `FreshPattern.lean`, `PatternIncrement.lean` | `f` measurable with linear growth |
| Lemma 5.6 | `GhirlandaGuerra.map_prodMk_eq_of_monotoneOn` | `ForMathlib/Probability/Exchangeable/GhirlandaGuerra/Synchronization.lean` | Two overlaps |
| Lemma 5.5 | `abs_perturbation_defect_le_of_second_difference` | `SpinGlasses/Panchenko/ParisiFormula/ContactPointPerturbation.lean` | Finite state space |
| (5.10) | `isingFieldFunctional_le_sqrt_mul_add_sub` | `FieldFunctionalGrowth.lean` | Any step field |
| End of the proof of Prop. 5.1: (5.20) at the nodes ⇒ (5.21) | `IsStepPath.integral_le_of_forall_node`, `monotonePathRecursion_le_stepPathRecursion_of_forall_node`; general: `MonotoneOn.convexOn_intervalIntegral_right`, `MonotoneOn.concaveOn_intervalIntegral_left`, `nonneg_of_forall_concaveOn_Icc_succ` | `MonotonePath.lean`, `ForMathlib/Analysis/Convex/MonotonePrimitive.lean` | p nondecreasing on (0, 1) and integrable; f measurable with linear growth |
| (5.8), Poisson differentiation | `ProbabilityTheory.hasDerivAt_integral_poissonMeasure` (already in the library) | `ForMathlib/Probability/Distributions/Poisson/ParameterDerivative.lean` | F integrable for a Poisson law with a larger mean |
| Lemma 4.10 & 5.2 (Poisson, Efron–Stein, cascade variance) | `evariance_le_mul_evariance_of_abs_sub_le`, `variance_prod_eq`, `variance_prod_le_add_integral_variance`, `variance_poissonMeasure_le_of_abs_succ_sub_le`, `variance_prod_poissonMeasure_le`, `variance_log_sum_exp_add_sum_le_of_abs_le`, `variance_prod_poissonMeasure_log_sum_exp_add_sum_range_le`, `memLp_two_log_tsum_cascade`, `memLp_two_and_variance_log_tsum_cascade_mul_le` | `ForMathlib/Probability/Moments/EVarianceLowerSemicontinuity.lean`, `Variance.lean`, `Distributions/Poisson/Shift.lean`, `Gibbs/PoissonCloudLogPartition.lean`, `PointProcess/PoissonDirichlet/LogSum.lean`, `RankedPointsMarks.lean`, `SpinGlasses/Panchenko/RuelleCascade/ParisiRecursion.lean` | Square-integrable on product space; bounded increments `|g(n+1)-g(n)| ≤ C`; cascade `0 < ζ_p < 1` strictly increasing |
| Eq. (5.4) and (5.7) (enriched model at `t = 0`, right derivative in covariance) | `integral_log_tsum_cascadeWeight_mul_siteField_sub_eq_isingFieldFunctional`, `hasDerivWithinAt_Ici_integral_log_sum_exp_of_covariance`, `hasDerivWithinAt_Ici_integral_integral_log_sum_exp_of_covariance` | `SpinGlasses/Perceptron/ParisiFormula/CascadeStepPath.lean`, `ForMathlib/Probability/Gibbs/Gaussian/CovarianceDependence.lean` | `C, K` positive semidefinite; random bias `B` independent of `Z_a`; cascade `0 < ζ_p < 1` strictly increasing, `h` nondecreasing with `h 0 = 0` |
| Joint Ghirlanda–Guerra from mixed moments | `ghirlandaGuerra_prod_of_integral_prod_pow_mul_pow`, `ghirlandaGuerra_prod_of_tendsto` | `ForMathlib/Probability/Exchangeable/GhirlandaGuerra/MomentCriterion.lean` | Off-diagonal pairs `(R, T)` bounded by `K` in both coordinates |
| Finite-leaf enriched model (Section 5.1, Lemmas 5.2–5.6, (5.7)–(5.20)) | `weightedTreeVec`, `dotProduct_weightedTreeVec`, `treeGramVec`, `dotProduct_treeGramVec`, `jointMonomialVec`, `dotProduct_jointMonomialVec`, `dotProduct_jointMonomialVec_self`, `hierarchicalFieldVec`, `dotProduct_hierarchicalFieldVec`, `dotProduct_hierarchicalFieldVec_self`, `enrichedBaseEnergy`, `enrichedLogPartition`, `hasGaussianLaw_enrichedField_add_perturb`, `variance_enrichedBaseEnergy_add_le`, `variance_enrichedLogPartition_poisson_le`, `hasDerivAt_integral_poissonMeasure_enrichedLogPartition`, `hasDerivWithinAt_Ici_integral_hierarchicalField_sub`, `exists_fieldCap_coercive`, `exists_isMinOn_enriched_box`, `penalty_le_of_min_and_abs_sub_le`, `second_difference_le_of_isMinOn_quadratic`, `enrichedMeanLogPartition`, `abs_enrichedMeanLogPartition_sub_t_le`, `enrichedMeanLogPartition_mem_Icc_of_perturbation`, `abs_enrichedMeanLogPartition_sub_hu_le`, `enrichedMeanLogPartition_zero_eq_poisson_perceptronFreeEnergy`, `abs_enriched_ghirlandaGuerra_defect_le`, `integral_spin_mul_indicator_tree_ge_eq_tail_integral` | `SpinGlasses/Perceptron/ParisiFormula/EnrichedModel.lean` | Finite nonempty leaf set `L`, `N ≠ 0`, `0 ≤ h 0` monotone `h`, summable `b ≥ 0` (`0 < b p` at tested `p` for GG defect), bounded `|u| ≤ K`, bounded measurable `|f| ≤ C` |
| Tilted cascade overlap invariance (Section 5.1, Eq. (5.5)) | `lintegral_one_sub_exp_neg_pair_mul_zetaPoissonMeasure`, `lintegral_exp_neg_tsum_ranked_pair`, `identDistrib_tsum_ranked_pair`, `tsum_cascade_block_sq_succ`, `identDistrib_tsum_cascade_mul_pair_prod`, `integral_tilted_cascade_overlap_ge` | `ForMathlib/Probability/PointProcess/PoissonDirichlet/RankedPointsMarks.lean`, `SpinGlasses/Panchenko/RuelleCascade/ParisiRecursion.lean` | Cascade `0 < ζ p < 1` strictly increasing, `Y` satisfying the Parisi recursion with `0 < Y 0 Fin.elim0 < ∞` |
| Cascade-averaged finite-leaf enriched model, derivatives, and comparison functional (Section 5.1–5.2, Eqs. (5.4), (5.7)–(5.9), (5.11)) | `HasLaw.integrable_log_zero`, `truncatedCascadeWeight`, `integrable_log_cascadeWeight_zero`, `integrable_neg_log_sum_cascadeWeight`, `tendsto_integral_neg_log_sum_cascadeWeight`, `extendFieldPath`, `enrichedMeanLogPartition_zero_t_zero_u_le_siteField`, `abs_enrichedMeanLogPartition_le_of_prob`, `cascadeTruncatedMeanLogPartition`, `cascadeTruncatedMeanLogPartition_zero_eq_poisson_perceptronFreeEnergy`, `abs_cascadeTruncatedMeanLogPartition_sub_t_le`, `abs_cascadeTruncatedMeanLogPartition_sub_hu_le`, `cascadeTruncatedMeanLogPartition_mem_Icc_of_perturbation`, `cascadeTruncatedMeanLogPartition_zero_t_zero_u_le`, `hasDerivAt_cascadeTruncatedMeanLogPartition_t`, `hasDerivWithinAt_Ici_enrichedMeanLogPartition_h`, `hasDerivWithinAt_Ici_cascadeTruncatedMeanLogPartition_h`, `cascadeComparisonFunctional`, `continuousOn_cascadeComparisonFunctional`, `cascadeComparisonFunctional_zero_t_ge`, `cascadeComparisonFunctional_isingEntropy_zero_t_ge`, `cascadeComparisonFunctional_top_face_ge` | `ForMathlib/Probability/PointProcess/PoissonDirichlet/RankedPointsMarks.lean`, `SpinGlasses/Perceptron/ParisiFormula/CascadeEnrichedModel.lean` | Cascade `0 < ζ p < 1` strictly increasing, finite leaf set `L` containing `0`, `N ≠ 0`, `0 ≤ h 0` monotone `h`, summable `b ≥ 0`, bounded `|u| ≤ K`, bounded measurable `|f| ≤ C` |
| Convergence of finite-leaf enriched model to full cascade (`L ↑ ℕ^r`, Section 5.1–5.2) | `measurePreserving_piMap_infinitePi`, `tendsto_integral_abs_log_sum_sub_log_tsum`, `FullTreeIndex`, `FullFieldDisorder`, `fullHierarchicalField`, `FullPerturbDisorder`, `restrictFieldDisorder`, `measurePreserving_restrictFieldDisorder`, `restrictPerturbDisorder`, `measurePreserving_restrictPerturbDisorder`, `fullPerturbTerm`, `fullRandomField`, `fullLeafEnergy`, `hasGaussianLaw_fullRandomField`, `tendsto_enrichedMeanLogPartition_truncatedCascadeWeight`, `tendsto_cascadeTruncatedMeanLogPartition`, `tendsto_integral_gibbs_replica_truncatedCascadeWeight`, `tendsto_cascade_integral_gibbs_replica`, `tendsto_cascade_time_derivative`, `tendsto_integral_abs_enrichedLogPartition_sub_mean` | `ForMathlib/MeasureTheory/Constructions/Pi.lean`, `ForMathlib/MeasureTheory/Integral/LogTsum.lean`, `SpinGlasses/Perceptron/ParisiFormula/CascadeTruncationLimit.lean` | Cascade `0 < ζ p < 1` strictly increasing, `N ≠ 0`, `0 ≤ h 0` monotone `h`, summable `b ≥ 0`, bounded `|u| ≤ K`, bounded measurable `|f| ≤ C`, bounded observable `|Φ| ≤ M` on `J` replicas |
| (5.5) for the full cascade (registered and used in Proposition 5.1) | `VertexMark`, `vertexMarkLaw`, `assembleFullDisorder`, `measurePreserving_assembleFullDisorder`, `pathRandomField`, `leafSpinPartition`, `integral_cascade_block_sq_div_eq`, `fullCascade_treeOverlap_ge_eq`; in `ParisiRecursion.lean` (compiled): `parisiRecursionENNReal` and its lemmas | `SpinGlasses/Perceptron/ParisiFormula/FullCascadeInvariance.lean` | Same as the row above; `k ≤ r` |

**The proof of Theorem 3.5 differs from the paper.** It uses no second derivative of ℓ. The sign conditions on the Hessian become two inequalities for finite changes of the path, and a general lemma (`two_mul_midpoint_le_of_translationSubmodular`) turns them into midpoint concavity. Equal path values and the value 0 need no perturbation.

**The approximation of `f` differs from the paper.** The paper bounds a density by exp(2‖f‖). The library uses that V\_f is convex in `f` and lies between 𝔼 f(G) and log 𝔼 exp f(G) (`tendstoUniformly_of_convexOn_of_tendsto_ae`). This needs no bound on `f`.

**The limit theorem (Theorem 2.3) is proved (22 Dec),** in `FreeEnergyLimit.lean`. The proved statement differs from the statement planned below in three ways. It is for the canonical law `patternLaw[M N, N]` of the patterns, and not for a family of independent variables on any space. It has `N` spins and `M N / N → α`. It allows linear growth instead of a bound on `f`.

**Planned Lean statement of the limit theorem.** It allows α = 0 and any sequence M\_N with M\_N/(N+1) → α. The paper has α > 0 and M\_N = ⌊αN⌋.

```lean
∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (g : ℕ → ℕ → Ω → ℝ), iIndepFun (fun a : ℕ × ℕ => g a.1 a.2) P →
  (∀ j i, HasLaw (g j i) (gaussianReal 0 1) P) →
  ∀ {f : ℝ → ℝ} {C α : ℝ}, Measurable f → (∀ x, |f x| ≤ C) → 0 ≤ α →
  ∀ M : ℕ → ℕ, Tendsto (fun N => (M N : ℝ) / (N + 1)) atTop (𝓝 α) →
  let p : ℕ → Ω → ℝ := fun N ω => (N + 1 : ℝ)⁻¹ * Real.log ((2 ^ (N + 1) : ℝ)⁻¹ *
    ∑ σ : Fin (N + 1) → ℤˣ, Real.exp (∑ j ∈ Finset.range (M N),
      f ((√(N + 1))⁻¹ * ∑ i : Fin (N + 1), g j i ω * ((σ i : ℤ) : ℝ))))
  Tendsto (fun N => ∫ ω, p N ω ∂P) atTop (𝓝 (perceptronParisiValue f α)) ∧
    TendstoInMeasure P p atTop fun _ => perceptronParisiValue f α
```

**Kept less general, and why.**

- The theorems on Ruelle cascades keep `0 < ζ p`, because a cascade needs weights in (0, 1).
- (3.4) keeps bounded f′ and f″, because the proof uses the heat identity.
- The field functional ℓ is extended to bounded monotone paths, as in the paper.
- The theorems on fresh patterns use spaces in `Type`, because the functional theorem of the library fixes the universe levels.
- The recursion is for functions on ℝ. The order in \|x\| is used only there.

### Stage 14.6: design and status (22 December 2026)

**Simplifications compared with Section 7 of the paper.**

- *One spin at a time.* The paper adds `L` spins at once. Here they are added one by one, with the number of patterns fixed. Every step keeps the same limit law of the overlaps, so the increments add up.
- *An inequality is enough.* The paper proves that the limit of the spin increments equals the entropy `S(p)`. The lower bound for the free energy only needs `S(p) ≤ lim`. This avoids the extension of the field functional to all fields.
- *One array instead of a pair.* The limits of the overlap `R` and of the field covariance `B = a(R)` are both continuous functions of `S = (R + a(R)) / (1 + a(1))`. So the approximation by cascades is needed only for the single array `S`.

**Steps.**

| Step | Status |
|---|---|
| 1. Expansion of one pattern field under the rotation that adds one spin | **Done:** `exists_forall_abs_comp_rotation_sub_le`; moments in `DiagonalQuadraticForm.lean` |
| 2. Limit functionals for the weight `cosh`, which is unbounded | **Done:** `exists_continuousMap_integral_tilted_pi_gaussian_of_integral_sq_le` |
| 3. Second moments of the fields on a cascade after the change of density | **Done:** `RecursionChain.lean`, and as an extra conclusion of `exists_measurable_integral_densityWeight_gaussian` and of the two theorems that follow from it |
| 4. `S(p) ≤ lim S(ρ_n)`, where `p` is only known as the conditional mean of the limit of `ρ_n` | **Done:** `isingEntropy_le_of_tendsto_comp` (`EntropySemicontinuity.lean`) |
| 5. For `f = log cosh`, identify the second moments of step 3 with `fieldOverlapPath` | **Done:** `integral_cascade_tilt_cosh_pair_eq_integral_fieldOverlapPath` (`CascadeFieldOverlap.lean`): the average of `D(q(k ∧ l)) tanh tanh` under the `cosh` density is `∫₀¹ D(q) ρ_h` |
| 6. Write `(R, a(R))` as two continuous nondecreasing functions of `S` | **Done** in general: `MonovaryOn.exists_monotone_comp_add_eq` (`ComonotoneSum.lean`). Two comonotone real functions on any set are nondecreasing `1`-Lipschitz functions of their sum. No bound and no continuity of `a` is needed |
| 7. Limit theorem for one fresh spin (steps 2 to 6 together) | **Done:** `exists_tendsto_isingEntropy_le_of_fresh_spin` (`FreshSpin.lean`): `S(p) ≤ L + (𝔼 R₁₂ a(R₁₂) - a(1)) / 2`, where `L` is the limit of `𝔼 log ⟨cosh g⟩` |
| 8. Exchangeability of the spins: `𝔼⟨D(R) z¹ z²⟩ = 𝔼⟨D(R) R⟩` for the perturbed perceptron | **Done:** `integral_mul_spin_mul_spin_perturbedPerceptron` (`SpinExchangeability.lean`) |
| 9. Comparison of the systems with `N` and `N + 1` spins, and the swap of the perturbation | **Done:** `exists_forall_spin_increment_le` (`SpinIncrement.lean`), `tendsto_integral_cosh_tilt_fresh_spin_sub` (`LastSpinExchangeability.lean`), `eventually_isingEntropy_le_spin_increment` (`SpinIncrementLimit.lean`) |
| 10. Sum over the spins and patterns, Proposition 7.3 | **Done:** `eventually_le_integral_perceptronFreeEnergy_of_contDiff` (`LowerBound.lean`) |

**How steps 9 and 10 fit together.**

- The increment for one spin plus `α` times the increment for one pattern is taken for the same system. `Eventually.sub_le_inv_mul_of_le_add_mul` turns the bound for this sum into the growth rate, with a window that moves at the real speed `α`. So the second limit `L → ∞` of the paper is not needed.
- The systems have `M + 2` patterns, as in Proposition 6.2. The two extra patterns change the free energy by a bounded amount. This also covers `α = 0`, with no separate argument.
- The step from good parameters to the mean over the parameters is a general lemma, `MeasureTheory.eventually_sub_le_integral_of_forall_seq` (`ParameterSelection.lean`).
- The proof of the lower bound needs the increments to be bounded below uniformly in the parameters. This is `exists_forall_neg_le_meanLogZ_succ_spin_sub`.

**Generalization review of steps 9 and 10 (Octo, 22 December).** Searched: selection of parameters, increments of log-partition functions, convergence in mean square and in probability.

- **Done.** `integral_log_sum_exp_sum_split_sub` follows from the existing `integral_log_sum_exp_add_prod_eq` (`FreeEnergySplitting.lean`).
- **Done.** Mean square convergence implies convergence in measure on spaces that vary with the index: `tendsto_measureReal_le_abs_of_tendsto_integral_sq` (`MeanSquareConvergence.lean`). The limit in probability is a corollary.
- **Done.** `integral_pi_map` (`Integral/Pi.lean`): change of variables in a finite product for measurable maps that depend on the coordinate.
- **Done.** `eventually_le_integral_of_forall_isGhirlandaGuerraOverlapLaw` (`PerturbedOverlapLaw.lean`) uses `eventually_sub_le_integral_of_forall_seq` instead of its own contradiction argument. For this, `exists_parameters_forall_ghirlandaGuerra_of_hasGaussianLaw` was replaced by `exists_good_parameters_forall_ghirlandaGuerra_of_hasGaussianLaw`, which gives sets of parameters.
- **Done.** The transfer from `patternSeqLaw` to `patternLaw` is written once, in `ContactPointUpperBound.lean`.
- **Done.** The measurability of the perturbation is the lemma `measurable_perturbation` (`PerturbedIncrement.lean`). For the energy with the pattern sum it is `measurable_perturbedPerceptron_energy`.
- **Kept.** The lower bound is for `f` in C³ with compact support, because the rotation expansion needs three derivatives. The general case follows from the approximation of `f`.

### Stages 14.7 and 14.8: design and review (22 December 2026)

**Theorem 8.3.** The recursion is meaningful for integrable `f`, so `V_f` is defined directly and (8.6) is a theorem. The errors of the two truncations are bounded by inductions over the levels, without cascades (`parisiRecursion_sub_le_of_integrable`, `exp_parisiRecursion_sub_le_of_integrable`). The bounds do not depend on the path.

**Theorem 8.5.** The replacement of the entries is a general theorem for energies that are smooth in each entry (`SmoothEnergyUniversality.lean`). The laws may depend on the entry.

**Stage 14.8.** If `q = 𝔼 tanh² (z √r)`, the constant field path `r` is a maximizer in the entropy of the constant path `q`. This gives the upper bound for every α. Equality at small α follows from the limit theorem, Talagrand's Theorem 2.4.2 along `⌊α N⌋ / N`, and the existing differentiable branch of solutions.

**Generalizations and duplicates (Octo).**

- **Done.** `exists_integrable_abs_log_sum_exp_sub_le` replaces independent energy terms one at a time. The older L¹ bound is a corollary.
- **Done.** `log_integral_exp_max_sub_mem_Icc` follows from the one-step inequality `logMeanExp_sub_le_exp_mul_integral` at the weight 1.
- **Done.** `Real.deriv_log_cosh` and `stepPath_const` replace inline proofs.
- **Kept.** The finite third moment in Theorem 8.5. Truncation of the entries would need only a finite variance; the paper has signs, so there is no caller.
- **Kept.** Standard Gaussian noise in the recursion of an integrable function, because the sum of the levels must again be Gaussian.
- **Kept.** Three bounded derivatives in the small-α theorem. They come from Talagrand's rate of convergence. The upper bound needs only integrability.
- **Open.** Remark 8.4 (`f(s) = s⁴`, infinite pressure) is not formalized.

**Duplicate search (Octo, commits f5d1463c and f94d0a47, 22 December).** Searched: normalized replica averages, densities as tilts, exponential and second moments of Gaussian quadratic forms, tail orders and Chebyshev inequalities, second moments along the Parisi recursion, tests by bounded continuous functions, permutations of the sites.

- **Done.** `integral_sq_sum_mul_sq_sub_one_pi_gaussianReal` repeated a special case of `integral_sq_quadForm_sub_trace_eq_pi`. There is now a version for any independent coordinates with fourth moments, `integral_sq_sum_mul_sq_sub_one_pi`, and the Gaussian statement follows from it in three lines.
- **Done.** `abs_inv_pow_mul_integral_pi_le` now follows from `norm_inv_integral_smul_integral_smul_le`. It no longer needs an integrable weight or a positive normalizer.
- **Done.** `integral_comp_mul_eq_of_forall_boundedContinuousFunction` now takes an almost everywhere measurable variable. It replaces a planned approximation of indicators in step 4.
- **Done.** `isingEntropy_mono` was stated for the pointwise order. The tail order is weaker and is the natural order here: `isingEntropy_le_of_forall_integral_le`. The old statement is a corollary.
- **Reuse, nothing to write.** The invariance of Gibbs averages under permutations of the sites (step 8) has two general forms. `integral_integral_pi_tilted_comp_equiv` (`ReplicaTransport.lean`) needs measure-preserving maps of the disorder and of the configurations. `measurePreserving_bind_infinitePi_count_tilted_of_identDistrib` (`AnnealedReplicaSymmetry.lean`) needs only that the energy, as a random function, has the same law after the permutation. The second form fits the perturbed perceptron, because the Gaussian perturbation is determined by its covariance, which depends only on the overlap.
- **Done.** The scratch lemma on the second moments of `f'` along the chain is not needed. Step 5 uses `parisiRecursionMean_sq_deriv_eq_parisiDerivSecondMoment`, a statement about the recursion alone.
- **Done.** The averaging step of the exchangeability argument is general: `integral_eq_integral_average_of_perm_equivariant` (`MeasurePreservingSymmetry.lean`), for a finite family of integrable functions with values in any normed space. The replacement of two spins by the overlap, `integral_mul_spin_mul_spin_eq_integral_mul_overlap`, holds for every law of the replicas with the site symmetry, and not only for the perceptron.
- **Done.** `integral_integral_cascade_pair_eq_sum` (`GhirlandaGuerra.lean`) gives the average of any function of the overlap level of two replicas, for any probability space that carries the cascade and with values in any Banach space. Completeness is needed, because Bochner integrals are `0` by convention in spaces that are not complete.
- **Done.** `integral_cascade_tilt_gaussian_pair_eq` (`GaussianCascadePairMoment.lean`) holds for every Lipschitz `f` and every bounded measurable `A`, with any finite numbers of replicas and fields. Only the last theorem of step 5 fixes `f = log cosh`, because `fieldOverlapPath` is defined for this function.

**Generalization review of step 7 (Octo, commit a18e56c7, 22 December).** Searched: conditional means tested by functions, Ghirlanda–Guerra laws under maps, comonotone pairs of arrays, convergence of quantile functions, Gaussian moments of `cosh`, positive semidefinite infinite arrays, `𝔼 log ⟨cosh g⟩` as a functional of the covariance.

- **Done.** `posSemidef_iff_forall_finset` duplicated Mathlib's `Matrix.posSemidef_iff_submatrix_finset`. It is deleted, and its callers use Mathlib's lemma.
- **Done.** `posSemidef_of_integral_mul_eq` no longer needs a finite index type.
- **Done.** The parametrization by `S` is a statement about laws of arrays and not about perceptrons: `exists_isGhirlandaGuerraOverlapLaw_map_prodMk_eq` (`ForMathlib/.../GhirlandaGuerra/ComonotonePair.lean`). It uses `IsGhirlandaGuerraOverlapLaw.map`, for any measurable function.
- **Done.** The convergence of the quantile paths of converging laws was written inside the proof of the fresh pattern theorem. It is now `IsQuantilePath.tendsto_integral_abs_sub`, used in both files, with `IsQuantilePath.exists_seq_tendsto_ae` and `IsQuantilePath.comp`.
- **Kept.** The two functional theorems of `FreshSpin.lean` repeat the quantifiers over the space, the random measure and the field from `FreshPattern.lean`. A structure for these data would hide the hypotheses of the main theorems, and each theorem is used once.
- **Kept.** The diagonal is `1` in the parametrization, because the approximation by cascades is stated for the diagonal `1`.
- **Kept.** The arrays have values in `ℝ × ℝ` and the spaces are in `Type`, because the functional theorem of the library fixes the universe levels.

**Refactoring & generalization to-do list (spotted during Stage 14.5 searches, 20 Dec).**

- *22 Dec, octo searches during step (b):*
  - `integral_leafLabel_pi_two_mul_eq_sq` and `integral_leafLabel_pi_two_eq_sq` (`PrefixSecondMoment.lean`) looked like duplicates of the general pair and visit lemmas. **Checked, kept:** they are already two-line corollaries of `integral_labelLaw_pi_prod` and are used by `exists_integral_pathMark_mul_eq_prefixSecondMoment`.
  - `integral_cascade_tilt_gaussian_overlap_eq` (`GaussianCascadeDensity.lean`) and `integral_tilted_cascade_overlap_ge` (`ParisiRecursion.lean`) express the same principle ("a tilt by the leaf field does not change the overlap law") in two settings. Open: check whether one can be derived from the other.
  - `exists_subseq_monotone_tendsto` (Helly) is stated for `ℝ → ℝ`. Open: generalize the domain to a linear order with a countable dense subset (the proof only uses ℚ as a dense countable set and countably many jumps). Then the monotone limit `a` above could live on any such order.
  - The `if i ∈ s then H else 1` padding was written twice in `RandomTreePairMoment.lean`. **Done:** `integral_labelLaw_pi_prod`, `integral_integral_labelLaw_pi_prod` and the pair and visit lemmas of `PrefixSecondMoment.lean` now take a product over any `Finset` of components (through the existing `MeasureTheory.integral_finset_prod_pi`); the old statements are the case `univ`. `RandomTreePairMoment.lean` lost about 90 lines and the helper `prefixSecondMoment_const_one` was deleted.
  - `StrictMono.exists_monotone_comp_eq` is new; octo found nothing equivalent in Mathlib or LML (Mathlib has only `Monotone.IicExtend`/`IciExtend` for intervals). Candidate for Tau Ceti.

- `BoundedReweighting.lean`: drop unused `[DecidableEq κ]`/`[DecidableEq R]` and weaken `[Fintype κ]` → `[Finite κ]`. **Checked 20 Dec, kept:** the remaining instances are needed. `multivariateGaussian` on `R × κ` needs `DecidableEq (R × κ)` (removing the instances breaks five uses), and the statements mention `Fintype.card R` and integrals over `EuclideanSpace ℝ (R × κ)`, which need `Fintype`. The theorems that only need finiteness already take `[Finite κ]`.
- `PerturbedGibbsMeasures.lean` / `PerturbedIndependentTerms.lean`: unify the shared `b i p = s i * (1 / 2) ^ (p + 1)` / `hroot` setup between `exists_parameters_forall_ghirlandaGuerra_of_hasGaussianLaw` and `tendsto_root_independent_terms` (only `V i` vs `√(∑ k, C i k)` differs). **Done differently, 20 Dec.** The real duplication was between the "parameters" theorems and the "good sets" theorems (review item 10(b)). The independent-terms pair repeated the same 20-line setup. A new general lemma, `MeasureTheory.exists_eventually_mem_of_tendsto_measureReal_one` (`ParameterSelection.lean`), picks points that eventually lie in sets of measure tending to 1 and at which a given function is near its mean; it is `exists_le_integral_add_sqrt_and_le` for the indicator of the complement. With it, `exists_parameters_forall_ghirlandaGuerra` and `exists_parameters_forall_ghirlandaGuerra_of_independent_terms` are proved in six lines each from their `exists_good_parameters_…` versions, and the setup is written once. The Gaussian `hroot` is kept: it is a different limit (V/s⁴ + 3/s² instead of √3/s + √(S/s⁴)), it is used once, and sharing it would need a lemma longer than the two computations. `exists_forall_tendsto_of_tendsto_integral_abs` (Panchenko, Lemma 3.3) no longer has callers. It is kept because it is the book's lemma and needs no measurability of the functions D, while the good-sets route does.
- `ForMathlib/Topology/Order/MonotoneSelection.lean`: Helly's selection theorem without any measure. `exists_subseq_tendsto_of_countable` (countable index set, values in a compact subset of a pseudo-metrizable space), `exists_subseq_monotone_tendsto` (monotone `ℝ → ℝ` with values in `[c, B]`, convergence at every point) and `exists_subseq_monotoneOn_tendsto` (monotone on `[a, b]`, no hypothesis `a ≤ b` or `c ≤ B`). The earlier `exists_subseq_monotoneOn_tendsto_ae` (σ-finite `μ`, a.e. convergence) had no callers and was removed.
- `ForMathlib` / `RestoredCascade.lean` (in scratch): generalize `prefixCondMean` / `prefixSecondMoment` from `unitInterval` to an arbitrary probability space `(E, τ)`. **Done:** `PrefixSecondMoment.lean` states them for any probability measure `τ` on any measurable space `E`.
- `OverlapLawExistence.lean`: consider exposing the atom-preserving monotone grid rounding cascade approximation alongside `exists_tendsto_sum_dirac_parameters`, since the grid rounding of `roundedCascadeMeasure` preserves atoms for conditional-expectation limits (Proposition 6.2). **Done:** the rounding is public in `OverlapLawRounding.lean` (`roundedCascadeMeasure`, `tendsto_roundedCascadeMeasure`, `exists_cascade_of_roundedCascadeMeasure`), next to `exists_tendsto_sum_dirac_parameters`, and is waiting for its use in Proposition 6.2.
- `FieldOverlapPath.lean` / `StepPathFirstVariation.lean` (pre-existing note): unify `fieldDerivSecondMoment k ζ h (p + 1)` with `fieldOverlapPath k ζ h (ζ p)`. **Done:** `fieldOverlapPath_of_mem_Ico` states that the overlap path equals `fieldDerivSecondMoment k ζ h (i + 1)` on `[ζ i, ζ (i + 1))`; it now has a docstring.
- Remove the raised heartbeat limit (requested 20 Dec). **Done 20 Dec (approved):** the two lines are deleted, the build and lint pass, and the nine measured slow proofs of the audit were repaired as well. `Optimization/Renormalization/Quartic.lean`, line 1246, has `set_option maxHeartbeats 800000 in` (and the comment under it) on the private lemma `four_external_wick_sum`. Measured on 20 Dec with `#count_heartbeats`: 11,538 heartbeats, about 6% of the default 200,000, and a copy of the file without the `set_option` line compiles without errors. Delete both lines, rebuild the module and run the lint. The file is under `Optimization/`, so confirm with the user before editing. See `docs/LML_slow_proofs_audit.md` in the outer repository for the audit that found it.


- `PatternRestoration.lean`: **done**. Replace the repeated concrete overlap law by scoped notation and derive the two-pattern theorems from the finite-number versions.
- `ParameterSelection.lean`: **done for the common good sets**. Octo at `f5adb9c7` found `NTK.measureReal_inter_ge_of_ge` for the lower bound and `Measure.ext_of_forall_integral_block_eq` for finite-block tests. Use Mathlib's `measureReal_union_add_inter` for the limit lemma, keeping the proof independent of NTK. The similar proof in `Optimization/NTK/Foundations/Concentration.lean` can also be shortened with that Mathlib identity when that file is next touched.
- `FiniteFreeEnergy.lean`: **done**. Declare the shared overlap-law notation here and use it in the Ghirlanda--Guerra, restoration, and pattern-increment statements. Octo also found `integral_dotProduct_mul_dotProduct_pi_pi`, the existing arbitrary finite row and column covariance formula. `integral_patternField_mul_patternField_pi` already uses it and retains the model normalization that identifies the result as the Ising overlap.
- `FreshPattern.lean` / `GaussianCascadeDensity.lean`: **continuous evaluation and rounded array convergence done**. The covariance kernel remains general in `BoundedReweighting.lean`, and the cascade specializes it to independent copies of one leaf field. The missing step is to evaluate the marked moments on these arrays and pass the prefix moments to the original overlap law.
- `OverlapLawExistence.lean`: **done**. `exists_kernel_cascade_of_map_apply_zero_one_eq` factors the repeated reconstruction of a normalized cascade kernel from matching two-replica marginals in the scalar fresh-pressure, restored-overlap and Parisi proofs. It uses the actual top level `q r` and the uniqueness of probability laws from their two-replica marginal.

- `PrefixSecondMoment.lean`: **done**. Share the two-component computations through finite-product transposition and weighted sample evaluation. Octo found the existing pair and path moment computations and the kernel Fubini identities. The fixed-sample integration uses Mathlib's `integral_integral_swap`; for the additional cascade-disorder average, `Measure.measurable_pi_const` makes the replica measure a kernel and `integral_integral_integral_kernel_comm` gives Fubini with the independent label law.

### M12 Route A: proof design (22 December 2026, carried out)

This follows Kusuoka–Nakajima, with a shorter coercivity argument. All constants are explicit, so no compactness argument is needed. The free-energy limit needs steps I–III and the boundary step IV; the cavity bootstrap (12.5) is needed only for the rate 1/N.

**Notation.** c = β² cos² t and a = β² sin² t · q on LML's trigonometric smart path, w² = a + c q = β² q, X = w Z + h, δ = 1 − α, P\*(c) = log 2 + 𝔼 log cosh X + c (1 − q)²/4, v = R₁₂. T\_t φ(x) = e^{−t/2} 𝔼[φ(x + √t Z) cosh(x + √t Z)] / cosh x.

**I. Finite-volume bound (replaces KN Appendix A).** Reuse the Gaussian comparison with a constant error (`integral_log_sum_exp_add_sub_le_half_of_covariance`) and a Ruelle cascade of depth 1 with weight m ∈ (0, 1). One theorem covers all cases: the overlap matrix is [[q, u], [u, q]] at the root and gains d · [[1, ι], [ι, 1]] at the leaves (|u| ≤ q, d ≥ 0, ι = ±1). On the pairs with R₁₂ = v the diagonal error is the constant N c [(1 − q − d)² + (v − u − ι d)²]. The level m = 1 of the paper is this constant, so it needs no recursion step.

**II. Coercivity (replaces KN Lemma 2.3 – Prop. 2.5).** Done in `ATLine/CoshStepOverlap.lean` and `ATLine/Coercivity.lean`. Hoeffding's inequality for the two spins and for the tilted Gaussian average gives, for every λ, a bound that is quadratic in λ. So no derivative in λ is needed. The cascade parameter is always m = ½. Let A = 𝔼 sech⁴ X.

- |v| ≤ q (d = 0, u = v): the gap is ½ (1 − K A)² (q − v)², by the Gaussian interpolation between the covariances for v and q.
- v > q (u = q, d = v − q): the overlap after the step is at most q + s² B, where s² = c d and K B < 1. The gap is (4/9)(1 − K B)² (v − q)².
  - If |h| ≤ w², then B = A. This is an association inequality for the reversible kernel T\_t (reversible measure cosh² x dx).
  - If |h| > w², then B = 1 − q, which holds for every law of X. Here w² (1 − q) < q, by the Nishimori identity at the field w² and the variance inequality. The design had a separate estimate near q; it is not needed.
- v < −q: let y = |v| − q.
  - If c y² ≤ 2 q² δ², the bound with d = 0 and u = −q is sufficient.
  - Otherwise use u = −q, d = y, λ = 0 and opposite steps. The gap is at least (1 − e^{−c y / 2})² (𝔼 tanh X)².

**III. Gronwall (12.4).** Done in `LevelSetFreeEnergy.lean` (general), `ATLine/OverlapLocalization.lean` and `ATLine/ReplicaSymmetricFormula.lean`. Sum over the N + 1 values of v (Gaussian concentration), then Jensen. This gives A(t) ≤ C (P\* − φ\_N(t) + error), where A(t) is the mean of (R₁₂ − q)², and `exists_sk_smart_path_profile` gives the derivative of φ\_N.

**Exponential tail (KN Corollary 3.3).** Done on 23 December. For every ε > 0 there are c > 0 and C with 𝔼⟨1{|R₁₂ − q| ≥ ε}⟩ ≤ C e^{−cN} for all N ≥ 1 and all t on the path. KN bound the deviation of the free energies separately. Here min(1, a) ≤ a^ℓ, together with the sub-Gaussian bound for the difference of two free energies, gives the estimate in one step. The general statement is `integral_tilted_real_setOf_le_le_exp` in `LevelSetFreeEnergy.lean`: any Gaussian field on a finite set, any reward b.

**V. Second moments (12.5, endpoint).** Done on 23 December in `ATLine/OverlapSecondMomentLimit.lean`. For h > 0 and α < 1, N 𝔼⟨(R₁₂ − q)²⟩ converges to an explicit constant, N 𝔼⟨((σ¹ − σ²)·(σ³ − σ⁴)/N)²⟩ converges to 4 c₂ / (1 − α), and N 𝔼⟨|R₁₂ − q|³⟩ → 0. The cavity equations with a cubic remainder were already proved for every β for Talagrand’s Section 1.9. Only the absorption of the third moment was new.

**VI. The rate 1/N (12.5).** Done on 23 December in `ATLine/OverlapConcentration.lean`, `ATLine/OverlapSecondMomentBound.lean` and `ATLine/FreeEnergyRate.lean`. KN integrate the error over the smart path. This needs the cavity equations for independent Gaussian site fields, while the cavity files are stated for a constant field (about 2500 lines). The proof here moves the parameters of the SK model instead, so it needs the cavity equations only for a constant field.

1. *Uniform concentration.* The free energy of two replicas with any additional energy is Lipschitz in (β², h), uniformly in N. So the exponential bound for {|R₁₂ − q| ≥ ε} holds with the same constants for all (β', h') near (β, h).
2. *Uniform second moment.* The remainder of the cavity equations has a constant that depends only on a bound for β² and on a lower bound for the two denominators. Together with step 1, ν((R₁₂ − q')²) ≤ C/N for all solutions (β', h', q') near (β, h, q).
3. *First moments.* The second order cavity expansion of ν(ε₁⋯ε_n) gives |ν(R₁₂²) − q²| ≤ C/N and |ν(ε₁) − 𝔼 tanh| ≤ C/N.
4. *Movement of the parameters.* Use the coordinates (w, h), w = β √q. Every point with h ≠ 0 belongs to exactly one solution. The derivative of RS − F\_N along a curve is a combination of the two errors of step 3. So the error of the formula changes by O(1/N) on every segment inside the region (`IsPreconnected.induction₂`). Two segments lead from (w, h) to a point with w = 0, where β = 0 and the formula is exact: first h increases, then w decreases.

*Not covered.* The rate for h = 0 and β² < 1, and KN (1.10) for the systems inside the smart path. For h = 0 the point q = 0 is singular for the coordinates (w, h), and step 1 needs h > 0.

**VII. All even moments (12.7, first step).** Done on 23 December in `BeyondATLine/SKOverlapPowerRows.lean` and `ATLine/OverlapMomentBound.lean`. For h > 0, α < 1 and every k there is a constant C with ν((R₁₂ − q')^{2k}) ≤ C/N^k for all solutions (β', h', q') near (β, h, q) and all N. The cavity system for the pairs of overlaps holds with an arbitrary weight φ(R\_{ac}) in place of R\_{ac} − q: same matrix, another source. The weight (x − q)^{2k+1} has no source, and the uniform exponential tail absorbs the odd moment.

**VIII. Overlap CLT up to the AT line (12.7, KN Theorem 1.2).** Done on 23 December. The CLT files of LML used the hypothesis 4β₀² < 1 for two facts only: the moment bounds, which are available in the whole region, and lower bounds for the two denominators. The predicate `IsUniformlyReplicaSymmetric` now states these facts and replaces the hypothesis. The old theorems are the high-temperature case (`isUniformlyReplicaSymmetric_of_sq_le`), so the cavity and Stein argument of RSAT does not have to be ported. The constant A + 2B + C of LML equals the variance of Kusuoka–Nakajima (`sk_overlap_component_variances_add`). Hanen’s theorems (Section 1.11) still assume 4β₀² < 1, and older proofs in `OverlapCLT/` and `Hanen/` are longer than 50 lines.

**IV. Boundary (12.6).** Done. `exists_tendsto_almeidaThouless_lt_one` now holds for every solution q, including q = 0, where β' = β / (1 + h'). |F\_N(β, h) − F\_N(β', h')| ≤ |β² − β'²| / 2 + |h − h'| for every N (`abs_sk_free_energy_sub_le`). Negative fields follow from σ ↦ −σ.

**Generalizations and duplicates (Octo, 22 and 23 December).**

Items from the proof of the even moments (23 December):

- **Done.** The cavity estimates `sk_pair_taylor`, `sk_old_spin_compare` and `sk_row_equation` hold for arbitrary conjugate exponents. The copies for the exponents (3, 3/2) of Section 1.9 are deleted, and `sk_cov_row_bound`, `sk_cov_row_bound_three` and `sk_cov_system` follow from the general theorems. `SKCovarianceRows.lean` is 400 lines shorter.
- **Done.** `abs_sk_weighted_row_sub_le` and `abs_sk_weighted_system_sub_le`: the row and the system for any weight φ : ℝ → ℝ.
- **Done.** `sk_nu_overlap_class` holds for a product of any two functions of the overlaps.
- **Done.** `average_abs_pow_succ_le_add_indicator` holds for every exponent and every level, and replaces `cubic_average_le_add_indicator`.
- **Done.** `LinearMap.abs_sub_apply_le`: |L f − L g| ≤ L h if |f − g| ≤ h, for any positive linear functional with values in an ordered group. `sk_nu_abs_le` and `abs_sk_avg_sub_avg_le` are instances.
- **Done.** The estimates for powers (`abs_pow_le_of_abs_sub_le`, `abs_pow_succ_sub_pow_succ_le_of_abs_sub_le`, `abs_pow_succ_le_add_indicator`) hold in any linearly ordered commutative ring.
- **Kept.** `mul_rpow_three_halves_le`, `abs_sub_pow_three_le` and `add_pow_three_le`: their constants are better than those of the general lemmas, and they enter the explicit constants of the cubic row.
- **Kept.** `sk_overlap_moment_le` (4β² < 1): its proof gives all exponential moments with explicit constants, also for h = 0.

Items from the proof of the rate 1/N (23 December):

- **Done.** `norm_le_mul_one_add_norm_pow_of_norm_fderiv_le`: polynomial growth of a function from the growth of its derivative, on any real normed space. The lemma for functions on ℝ (`norm_le_mul_one_add_abs_pow_of_hasDerivAt`) is now a corollary.
- **Done.** `contDiff_one_integral_comp_add_smul`: (m, σ) ↦ ∫ f(m + σ X) dμ is C¹ for any finite measure, any normed spaces and any X with enough moments. It is applied to one Gaussian variable.
- **Done.** `hasDerivAt_integral_comp_mul_add_gaussianReal_curve`: the derivative of a Gaussian average along a curve of means and standard deviations, for vector-valued f. The derivative in the standard deviation alone is now a corollary.
- **Done.** `hasDerivAt_rsFunctional_curve`: the derivative of RS along any curve (β, h, q), without the fixed point equation. The derivative in q (Talagrand, after (1.75)) and the formula at a fixed point are corollaries.
- **Done.** `integral_comp_mul_add_neg_gaussianReal`: a Gaussian average of an even function is even in the shift. It replaces the same argument in three proofs.
- **Done.** `integral_one_sub_tanh_sq` replaces an inline computation in `SKFixedPointRS.lean`.
- **Done.** `hasDerivAt_integral_log_sum_exp_sum_mul`: the mean free energy of a finite system as a function of several parameters, for integrable observables and any finite measure.
- **Done.** `abs_integral_log_sum_exp_replicas_sub_le_of_covariance_of_bias`: the Lipschitz bound for several coupled replicas of any Gaussian field on a finite set. `abs_sk_free_energy_sub_le` is the case of one replica.
- **Done.** `IsCompact.exists_forall_mem_of_eventually_of_monotone`: a bound with a constant that holds near every point of a compact set holds with one constant. Mathlib has only the case of a locally bounded function. The parameter can be in any directed order.
- **Done.** The remainder of the cavity equations (`exists_forall_sk_overlap_second_moments_remainders`) has a constant that is uniform in the parameters.
- **Kept.** The Lipschitz bound for a family of functions with locally uniform derivative bounds on a compact convex set was proved and then deleted, because the final proof has no caller for it.
- **Kept.** The concrete form of F\_N is written in the statements, as in the other files. A definition of F\_N would shorten them, but every existing theorem would need a rewriting step.
- **Kept.** The number 2 of replicas in `exists_pos_eventually_sk_pair_free_energy_gap_le_of_almeidaThouless_lt_one`: the two-replica bound behind it is specific to pairs.
- **To do.** `hasGaussianLaw_pair_and_integral_sq_le` (`OverlapLocalization.lean`, private) could follow from `HasGaussianLaw.sum_comp_of_centered`.
- **Done.** `hasDerivAt_sk_free_energy_beta` has a short proof from `hasDerivAt_integral_log_sum_exp_add_mul_random`.
- **Kept.** `hasDerivAt_integral_log_sum_exp_add_mul_random` is not a corollary of the theorem for several parameters, since its base energy is only almost everywhere measurable.

Earlier items:

- **Done (23 December).** `sk_overlap_second_moments_remainders` replaces `sk_beyond_at_remainders`. The hypothesis α > 1 is replaced by α ≠ 1 and β²(1 − 4q + 3q̂) ≠ 1, and the leading constant is explicit. So one theorem serves both sides of the line.
- **Done (23 December).** `cubic_average_le_add_indicator`: the splitting ν(|X|³) ≤ (δ/2) ν(X²) + 8 ν(1{|X| ≥ δ/2}), extracted from `indicator_lower_bound_of_cubic`. Both sides of the line use it. (Now the case n = 2 of `average_abs_pow_succ_le_add_indicator`.)
- **Done (23 December).** `Filter.tendsto_zero_of_le_add_mul_of_forall_le_mul`: absorption of a small remainder along any filter, in any ordered field with the order topology.
- **Done (23 December).** `map_pi_fin_two_tilted` (`TiltedProd.lean`): two replicas of a Gibbs measure as a pair, for any s-finite reference measure. It uses the existing `Measure.count_prod_count` and `Measure.tilted_prod_tilted` instead of a computation with finite sums.
- **Done (23 December).** `integral_integral_tilted_le_integral_log_sum_exp_sub`: Jensen’s inequality for the Gibbs average of any reward. The level-set theorem is now a corollary.
- **Done.** `integral_integral_tilted_comp_le_of_forall_level`: a free energy bound for each level set of any statistic gives a bound for its Gibbs average. It is stated for Gaussian fields on a finite set, not for spins.
- **Done.** `continuous_integral_comp_mul_add`: joint continuity of ∫ f (r z + h) dμ for Lipschitz f with values in a normed space and any finite measure with a first moment. Two older continuity proofs are now corollaries.
- **Done.** The backward Grönwall lemma holds on every interval [a, b], not only on [0, 1].
- **Done.** `Real.abs_tanh_le_abs_tanh`, `Real.abs_tanh_lt_abs_tanh` and `Real.abs_tanh_sq_le_one` replace private copies in five files. Three private copies in `SpikePhaseTransition.lean` are deleted.
- **Done.** `units_dotProduct_eq_card_sub_two_mul` (`SpinGlasses/Basic.lean`) holds for every finite index type.
- **Done.** The hypothesis q ≥ 0 is removed from the new theorems. It follows from the fixed-point equation.
- **Done.** `sq_integral_mul_le_integral_sq_mul_variance`: (𝔼 X Y)² ≤ 𝔼 X² Var Y for centered X, on any finite measure space. It replaces a completed square in `CoshStepOverlap.lean`.
- **Done.** `abs_integral_log_sum_exp_sub_le_of_covariance_of_bias`: the free energy of any Gaussian field on a finite set is Lipschitz in the covariance and in the bias. The Lipschitz bound of the SK model is an instance.
- **Done.** The covariance on the smart path uses the existing `HasGaussianLaw.cos_sin_combination` and `integral_lincomb_mul_lincomb`.
- **Done.** The coercivity proof is split into one lemma for each range of the overlap.
- **Done.** `integral_log_sum_exp_pair_add_le` (`TwoReplicaBound.lean`) went from 180 to 132 lines. The error of the interpolation and the covariance of the pair field are separate lemmas, and the constant in the bias is handled by the existing `integral_log_sum_exp_add_add_const`.
- **Done.** `exists_forall_spin_increment_le` (`SpinIncrement.lean`) went from 281 to 196 lines. The expansion for one value of the disorder is the new `exists_forall_spin_rotation_sub_le`, for any finite set of configurations, any energy and any fields. Jensen's inequality for the square root was already in `SqrtCauchySchwarz.lean`.
- **Done.** `exists_tendsto_isingEntropy_le_of_fresh_spin` (`FreshSpin.lean`) went from 174 to 108 lines. The approximation of a pair (`R`, `a(R)`) by Ruelle cascades is the new `exists_tendsto_cascade_pair_overlapLaw`, which does not involve the fresh spin.
- **Done.** `ProductLogPartition.lean`: the log-partition function on `S × U` is `log |U|` plus the one on `S` plus the logarithm of a Gibbs average, pointwise and in the mean, for all finite `S` and `U`.
- **Done.** `HasCompactSupport.exists_forall_abs_deriv_deriv_sub_mul_deriv_le`: `f'' - x f'` is bounded. It replaces five copies of the same block.
- **Done.** `abs_enrichedMeanLogPartition_sub_hu_le` (`EnrichedModel.lean`) uses the comparison with two biases; the 46 lines that handled the shift of the bias by hand are now 19.
- **Kept.** `tendsto_sk_free_energy_of_lt` (β² < 1/4) is a special case of the new limit. It is kept because it has the rate K / N and is Talagrand's Theorem 1.4.10.
- **Kept.** The statement of the limit is for the SK model with a constant field. A random field would need the coercivity estimate for a mixture of the fields. The case |h| ≤ w² of step II uses that the field is constant.

