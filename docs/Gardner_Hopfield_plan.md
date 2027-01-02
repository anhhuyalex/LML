# Plan for the Gardner formulas and the advanced Hopfield results

Dec 26, 2026 · @Alex Nguyen

*Synced on 2 January 2027 with the Claude Doc https://claude.ai/artifact/PHwWXfNs11QqPNRsLVVw23*

This plan covers chapters 8–10 of Talagrand’s Volume II: the Gardner formula on the sphere, the Gardner formula on the discrete cube, and the Hopfield model. **Most of it was proved in Lean on 23 December** (LML commit `d69cc7c7`): the sphere formula with emptiness above the critical density, the cube formula at small density, the Hopfield free energy, and Hopfield overlaps with error K/N.

Later the same day came the interpolator theorem (step 9), the Hopfield free energy with error K/N (12b), random signs on the sphere (14), a second reading (15), and negative thresholds at density below 1 (17). On 24 December a review read the main statements again and found no error, and the constant in Theorem 8.4.1 was shown to depend on ε (step 20). Two larger items are open: densities from 1 up to the critical one (step 16), and the larger Hopfield region (12c). On 29 December (LML commit f8b54ee71) the Hopfield model with Gaussian patterns was solved at every temperature and load (step 22). The boundary of step 10 is settled too. On 30 December (commit d13559815) the Hopfield model with random signs followed, also at every temperature and load (step 13). By 31 December (commit 76e589624) this was extended to patterns whose entries have any bounded laws, up to a limit that is still missing (step 26). What is left for Hopfield is the overlaps (steps 12c and 25). We did not compile the library.

**Checked against Volume II on 23 December.** The book is now in `docs/SpinGlasses_Talagrand_lowtemp_source_text.md` (chapter 8 from line 191, chapter 9 from line 2047, chapter 10 from line 5148). A second reader compared every target below with it and checked the convexity argument for G4. The full report, with the complete proof and the order of the constants, is `docs/Gardner_G4_second_reading.md`.

- **G4 uses the convexity argument.** It is correct on paper once one step is added (step 6 below). It gives the full strength of the book’s Theorem 8.3.1: exponential probability, uniformly in κ, h and M/N ≤ α₀ < 2. It also covers h ≠ 0, for which the book does not prove its Proposition 8.3.6. The book’s own proof (sections 8.2 and 8.3) avoids Gordon but looks longer in Lean.
- **Section 8.2 is kept for the cube**, whose proof in chapter 9 needs it.
- **Emptiness above α\_c** is Conjecture 8.4.4 in the book, not a theorem. It is proved in LML (23 December) with Gordon’s inequality, with an explicit exponential rate. The result is due to Stojnic (2013).
- **Statements to aim for:** Theorems 8.3.1 and 8.4.1 for the sphere, Theorem 9.6.1 and Corollary 9.6.2 for the cube, Theorems 10.2.1, 10.7.1 and 10.8.1 for Hopfield. The constant K of Theorem 8.3.1 must also depend on τ, which the book omits.

## To-do list

Order for what is left: step 16 first, because its hard part is done; then the first item of step 21, which is short. The larger Hopfield region (12c) comes last: since step 13 it is no longer needed for the free energy. The clean-up that 12c waited for is done: one structure, `IsPivotSignArray`, now holds the hypotheses on the patterns. Step 26 is longer; its reduction and upper bound are done, its lower bound is not. As of 2 January 2027 (commit 4af20256c) step 24 is done and was strengthened the same night; step 25 was done the next morning, and steps 16, 21 and 12c have not moved since 24 December. Nothing blocks them any more: by the team’s count, no proof in SpinGlasses/ is over 50 lines. Sizes are estimates (S: days, M: weeks, L: a month or more, XL: longer). The code in brackets is the stage in the sections below.

### Do first

- [x] **1. Freeze the statements (S).** Done 23 December: `docs/Gardner_G4_second_reading.md`, section B1.
- [x] **2. Sphere: statement and upper bound \[G1, G2\] (S).** Done 23 December (`Gardner/SphereVolume.lean`, `SphereFormula.lean`, `SphereUpperBound.lean`). Both follow quickly from Theorem 3.3.2 of Volume I, which is in LML.
- [x] **3. Hopfield: limits of the overlaps and the free energy \[H1, H2\] (S–M).** Done on 23 December: `ReplicaSymmetricSolution.lean`, `ReplicaSymmetricConvergence.lean` (error K/N, h > 0) and `FreeEnergyLimit.lean` (h ≥ 0). Open: the limits of the overlaps at h = 0. Turns the finished chapter 4, which stops at approximate equations, into a formula.
- [x] **4. Cube: upper bound at every density, and emptiness at some density below 1 \[C1\].** Done 23 December, with exponential probability bounds, together with step 1 of the extensions in the M14 plan (`CapacityUpperBound.lean`, `CapacityBelowFirstMoment.lean`).

### The main result

- [x] **5. Gordon’s comparison inequality \[G3\].** Done 23 December, starting from the finite version in Tau Ceti: thresholds that vary, compact index sets, standard Gaussian operators, and both consequences for a Gaussian matrix. G4 uses `exists_forall_measureReal_pi_not_forall_exists_le_exp` in `Gaussian/RandomHalfspaces.lean`. The probability bound is 4e^(−c′N).
- [x] **6. Sphere: lower bound for hard constraints \[G4\] (M).** Done 23 December (`ShcherbinaTirozzi/HardConstraintLowerBound.lean`), for every external field h. The main step. The second reader confirmed the argument on 23 December.
- [x] **7. Sphere: the Gardner formula \[G5\] (M).** Done 23 December (`Gardner/SphereLowerBound.lean`): Theorem 8.4.1 with failure probability K·exp(−N/K). K depends on ε; whether it must is open. Passes from Gaussian confinement to the sphere.
- [x] **8. Sphere: collapse and emptiness at the critical density \[G6\] (S–M).** Done 23 December: the formula tends to −∞, the volume is smaller than every exponential from the critical density on (8.78), and there are no solutions above it (`SphereEmptiness.lean`), which is a conjecture in the book. At τ = 0 Wendel’s exact formula is proved, for all independent, symmetric rows in general position. For Gaussian rows a nonzero solution exists with probability tending to 1 below density 2 and to 0 above it, and with probability exactly 1/2 at M = 2N (`Gardner/ZeroThreshold.lean`).

### Then

- [x] **9. Abundance of interpolators \[G7\] (M–L).** The link to current research on structured data. First part done 23 December: the Shcherbina–Tirozzi model has one potential for each constraint, and for soft constraints the free energy converges to a max–min formula at density below 1 (`ShcherbinaTirozzi/ReplicaSymmetricMinMax.lean`). The lower bound for hard constraints with a different threshold for each constraint is also proved: the hard partition function is at least the exponential of the free energy of steep penalties (`exists_measureReal_hardPartition_lt_exp_le_of_le_freeEnergy`). The value of the hard constraints is now proved for density below 1 and any bounded thresholds of any sign: under a Gaussian confinement, (1/N) log Z is sup over ρ of inf over q of the replica-symmetric functional, up to ε, outside an exponentially small event (`exists_hardConstraint_minimax`, `HardConstraintMinimax.lean`). The functional takes a finite measure of thresholds. The volume of the solutions in balls is now proved for the same densities and thresholds: outside one exponentially small event, (1/N) log of the volume in the ball ‖σ‖² ≤ ρN is inf over q of the functional plus ½ log(2πe), up to ε, for all ρ in a compact interval at once (`exists_measureReal_volume_ball_not_le`, `HardConstraintBallVolume.lean`). It needs a lower bound for the infimum at a slightly smaller radius. The log-volume is concave in the level and in a parameter together, for any convex set (`ConvexOn.logConcave_measure_sublevel_prodMk`). The slices of the sphere are done (23 December): for hard constraints with a convex function, the overlaps with a positive value form an interval, whose end points are the only two zeros (`exists_hardConstraint_overlap_endpoints`), and volume bounds in balls pass to slices of the sphere (`uniformSphereMeasure_overlap_mul_volume_le`). Theorem 3.1 of Chen and El Alaoui is proved too (23 December). For rows S e + G, where S² has an exponential moment, and density α < 1, the uniform measure of the solutions with an overlap in an interval I is exp(N(L ± ε)), and the overlap of a random solution has the corresponding rate, outside an event of probability K exp(−N/K) (`exists_measureReal_not_exp_le_uniformSphereMeasure_le_exp`, `exists_measureReal_not_exp_le_cond_uniformSphereMeasure_le_exp`, `HardConstraintRandomOverlaps.lean`). Both models of the paper are covered: the Gaussian mixture and the logistic model (`HardConstraintDataModels.lean`). If only 𝔼S² is finite, the limits hold in probability. For numbers S_k that are not random it is enough that their empirical measures converge with quadratic growth (`MeasureTheory.TendstoWithGrowth`). The first claim of the theorem is also proved for the paper’s area on the sphere of radius √d, for both models (`gaussianMixture_area_interpolators`, `logistic_area_interpolators`, `HardConstraintSphereArea.lean`). The exponential moment is needed for the exponential error probability: without one for the negative part of S, and for overlaps bounded away from 0, there is no solution with a probability that is not exponentially small (`frequently_lt_measureReal_hardConstraint_overlap_eq_empty`, `HardConstraintExponentialMoment.lean`). Open: density 1 and above (step 16).
- [x] **10. Hopfield: the high-temperature region \[H3\] (M).** Done on 23 December: `AnnealedFreeEnergy.lean`. The boundary β(1 + √α) = 1 and the converse followed on 29 December (step 22): for β < 1 the limit is annealed exactly when β(1 + √α) ≤ 1. Independent of everything else here.
- [x] **11. Cube: the formula at small density \[C2, C3\] (L).** Done 23 December (`HardConstraintReplicaSymmetric.lean`): if 2·10⁹(1 + τ²)α ≤ 1, the logarithm of the share of solutions, cut off at e^(−N/112) and divided by N, converges in mean to Gardner’s formula with its two fixed-point equations. The share itself lies between e^(N(ℓ−ε)) and e^(N(ℓ+ε)) with probability tending to one. For bounded penalties and for concave ones, the minimizer is a constant path and is unique (`ReplicaSymmetricMinimizer.lean`). Only the idea of Section 9.2 is used; M14’s formula and a convexity argument replace Sections 9.3–9.5. Not proved: the rate L/N in (9.103), the exponential inequality (9.107), the overlap estimate (9.66), and (done 2 January 2027) that the equations (9.106) have only one solution: `SpinGlasses.existsUnique_halfspace_fixed_point`. A solution is forced into c ≤ 1/4 by 1 − c ≥ 1/(9(1 + √r)), and is then a zero-slope point of the convex functional. *To do:* the constant 2·10⁹ is inherited from the convexity step; the same argument should give uniqueness for any concave constraint function with a small enough α. *Concentration (2 January 2027, `HardConstraintConcentration.lean`):* at every density, P(|N⁻¹ log max(e^(−κN), share) − limit| ≥ η) ≤ 2e^(−cN) for 0 ≤ κ < log 2 (`exists_forall_eventually_measureReal_le_abs_log_max_ncard_sub_le_exp`), also for sub-Gaussian patterns of variance 1. *Generalization (a) done the same day* (`SeparatedHalfspaceConcentration.lean`): the concentration holds for every reference measure whose independent points rarely nearly agree; the cube theorem is an application. *To do:* apply it to products with an external field and to Potts spins. *Possible generalizations (to do):* (b) the sphere and product densities: `ProductReferencePartitionConcentration.lean` and `HalfspacePartitionUniversality.lean` have the concentration, but no combined bound around the limit at every density; (c) the dependence of c on η, which (9.107) has as min(t, t²). *Kept:* C contains a half-line, because the tail lemma is for half-spaces. *Quantitative chapter 9 (started 2 January 2027; toward (9.66) and (9.107)):* Lemma 9.2.2 and Proposition 9.2.6 are done for any separated reference measure (`HalfspacePartitionConcentration.lean`, `CubeConcentration.lean`), and Section 9.3 up to Proposition 9.3.5 (`WeaklyCorrelatedCount.lean`). *Possible generalizations (to do):* (i) Proposition 9.3.5 for a general jointly Gaussian process instead of linear forms of a standard Gaussian vector, and variances in [b, d] instead of 1 (no caller yet); (ii) the explicit concentration for sub-Gaussian rows: this needs Lemma 9.2.2 with a universal constant for them, and the present tail lemma loses powers of τ; (iii) `integral_exp_div_one_add_sq_le` (private) is a general exponential-moment bound from a tail on a bounded range, to be moved to `Probability/Moments` when a second caller appears.
- [ ] **12. Hopfield: rate 1/N and the larger region \[H4\] (L).** Volume II’s chapter 10 proper. Three parts:
  - [x] **12a. Rate K/N for the overlaps** (23 December). For β > 1, h > 0 and M ≤ m⁴N/(Lβ), the magnetization, the noise and the overlap of two replicas have mean square distance at most K/N to their replica-symmetric values (`exists_const_overlap_sub_replicaSymmetric_sq_le`, Theorem 10.7.1), and the mean overlaps are within K/N of the solution. The proof uses strong concavity and the Efron–Stein inequality instead of the book’s interpolation.
  - [x] **12b. Free energy with error K/N** (Theorem 10.8.1). Done 23 December (`Hopfield/FreeEnergyRate.lean`, `exists_const_abs_hopfield_freeEnergy_sub_le`), in the region M ≤ m⁴N/(Lβ). All patterns except k₀ are scaled by a parameter from Curie–Weiss to Hopfield, and the overlaps have error K/N uniformly on the way. The older N^(−1/4) chain is deleted (24 December): ten files, 4,453 lines, from `CavityDecomposition.lean` to `ReplicaSymmetricEquations.lean`. The K/N theorems prove more under the same hypotheses, and nothing else used the chain. The last commit that contains it is `f328888e`. To do: the proofs above 50 lines that are left; one kernel lemma that is a special case of `integral_integral_sub_mean_sq_le_sub_const_sq`; the parallel proofs of the moment theorems for one and two replicas. Clean-up already done: one transfer lemma for one and two replicas (`integral_integral_le_integral_integral_cond_add_exp_mul_sqrt`), the consequences of the load condition in one file (`LoadCondition.lean`), and no `let` in the statements of the newer files.
  - [ ] **12c. The larger region (10.1).** Only large β is new, and only for the overlaps: the free energy is known everywhere (step 13). It needs Theorem 10.3.1 (localization around a random centre) and a curvature bound on that ball. The part about the equations is ready: contraction, a unique solution, and its dependence on h hold in the whole region.
- [x] **14. Sphere with random signs (L).** Section 8.5 of Volume II: the same theorems when the Gaussian entries are replaced by independent signs. It was missing from the first version of this plan. Steps 1–3 of 8 are done (23 December): the mass of a random half-space is rarely very small also when single coordinates of the vectors are large, which the sphere needs (`exists_forall_measureReal_halfspace_le_exp_of_abs_le` for bounded entries, `exists_forall_measureReal_halfspace_le_rpow` for a third moment). The theorem for the cube is a special case and no longer assumes 0 ≤ c. Steps 4 and 5 are done too: all factors can be replaced at once for rows with independent entries, and the hypotheses hold for every product reference measure with bounded densities and Gaussian tails, at every exponential rate of the truncation (`exists_forall_integral_log_max_sub_log_max_prod_pi_le_of_moments`, `ProductReferenceFactorReplacement.lean`). The weights need not be log-concave. Steps 6 and 7 are done as well: with a Gaussian confinement and below density 2, the hard-constraint formula holds for all independent entries with mean 0, variance 1 and bounded third absolute moments, in mean and in probability, and with exponentially small errors for bounded entries such as signs (`RandomPatternHardPartition.lean`). There is no external field, which the sphere does not need. Step 8 is done (23 December): the passage from the Gaussian confinement to the sphere is one theorem for any random rows (`exists_forall_measureReal_gardnerVolume_le_of_confined`, `Gardner/SphereFromConfinement.lean`). It gives Gardner’s formula on the sphere for independent entries with mean 0, variance 1 and bounded third moments, with exponentially small errors for bounded entries such as signs, and emptiness from the critical density on (`Gardner/RandomPatternSphere.lean`). The Gaussian theorems of items 2 and 7 now follow from the same passage. Two misprints of Section 8.5 are recorded in the blueprint: the factor in (8.141) and (8.143), with a counterexample in Lean, and the scale after (8.144), without a Lean proof. **Sub-Gaussian entries (23 December):** all the exponential bounds above now hold for independent sub-Gaussian entries with a common variance proxy; bounded entries and Gaussian entries are special cases, and the four Gaussian theorems on the sphere are derived from the general one.
- [x] **15. Second reading and axiom check (S).** Done 23 December: no false statement, and only the three standard axioms. The findings are items 17 and 18. For steps 3, 7, 8, 9, 11 and 12a. All six were proved in one day, so an independent look at the statements is worth more than another theorem.
- [x] **Remove the definition `axisScaling` (S).** Requested and done 23 December: the map was written out, with a scoped notation. Changed on 24 December with the approval of the user: the map is now one definition for every subspace with an orthogonal projection, over ℝ and ℂ, `Submodule.orthogonalScaling` in `ForMathlib/Analysis/InnerProductSpace/OrthogonalScaling.lean`. The 25 files that use it need 36% fewer heartbeats than with the notation.
- [x] **16. Interpolators at density 1 and above (M).** Step 9 assumes α < 1, and it is not known whether that is necessary. [Camilli, Contucci and Mingione](https://arxiv.org/abs/2612.04291) (preprint) prove the max–min formula for soft concave constraints at every density, but with one penalty shared by all constraints. Their lower bound uses adaptive interpolation, the tool M10 needs. Their lower bound allows one penalty per constraint; their upper bound does not. *Plan of 23 December:* extend the chain to density below 2, with the adaptive interpolation for both bounds, for monotone concave penalties (the penalties for half-spaces are monotone). The upper bound is a new argument, which was recomputed once and is not in Lean. The riskiest step comes first: a positive lower bound for the confinement on the whole path. It uses that the half-spaces have a common cone below density 2, so density 2 and above is not covered. *Done 23 December, the first part at t = 0:* below density 2 the confinement can be chosen so that the mean self-overlap has any prescribed value, with bounds that do not depend on N (`exists_confinement_integral_selfOverlap_eq`). *Done as well:* the overlaps along the path, the choice of confinement along the path, and both bounds, so the minimax formula holds for soft constraints below density 2, with error K/√N (`exists_free_energy_minimax_bounds_of_load_lt_two`, `PathMinimax.lean`). *Done 2 January 2027:* hard constraints, the volume in balls, the sphere and the interpolator theorem, all for densities below 2.
  - *State at `f328888e`:* the max–min formula for soft constraints is proved at every load below 2, with error O(N^(−1/2)) and one penalty for each constraint (`PathMinimax.lean`, `exists_abs_free_energy_sub_iSup_iInf_le`). From load 1 on, each penalty must be bounded below on one half-line.
  - *State on 2 January 2027:* every theorem of step 9 and step 17 now assumes density below 2 in place of density below 1. Two arguments are new, and we found no source for them. (a) *Concavity in the radius* (`convex_setOf_forall_le_thresholdLawHardFunctional`, `HardFunctionalRadiusConcavity.lean`). Above load 1 the functional is not concave along the rays that the paper uses. Instead, repeat each constraint many times in the model. Then the infimum over q is a limit of minima of affine functions of the radius. (b) *A lower bound at a slightly larger radius* (`exists_forall_sub_le_thresholdLawHardFunctional_of_gap`, `HardFunctionalRadius.lean`). It uses that the Gaussian tail is log-concave in the threshold. Generic lemmas went to ForMathlib: finitely many atoms below a finite measure (`exists_finset_integral_le_sum_and_sum_le`), a line above a convex set in the plane (`Convex.exists_forall_snd_le_add_mul`), log-concavity of tails (`concaveOn_log_measureReal_Ici`).
  - *Open:* density 2 and above with negative thresholds. Kept special: the thresholds lie in ℝ and the vectors are Gaussian, since the soft formula is proved only there.
    Status on 2 January 2027. Done: Section 9.3 up to Corollary 9.3.6, Proposition 9.3.11, Lemma 9.4.1 and Propositions 9.4.3–9.4.4, each stated without the perceptron model. Left for the proof of Theorem 9.5.1, whose interpolating system they concern: Lemma 9.3.8, Lemma 9.3.9, Proposition 9.3.10, Proposition 9.4.5 and Proposition 9.4.6.

State of Theorem 9.5.1 (2 January 2027). In Lean: existence of a solution of (9.65) for any measurable weight between the indicator of `[τ, ∞)` and 1, the quotient bound (9.68), Propositions 9.4.5 (for the uniform measure) and 9.4.6, and the model-free core of (9.85)-(9.86). Left for Proposition 9.5.2:

- Lemma 9.3.8 is in Lean: `exists_forall_measureReal_ncard_halfspace_le_exp` (9.39) and `measureReal_patternLaw_exists_sqrt_lt_abs_le` (9.40).
- Lemma 9.3.9 and Proposition 9.3.10 are in Lean without the model: `sum_mul_mul_card_sq_le`. They are applied to the interpolating system in `sum_smartPath_weight_mul_card_sq_le`. (9.47) is in Lean: `sum_smartPath_weight_overlap_le`, with the probability of a bad disorder in `exists_forall_measureReal_bad_disorder_le`.
- (9.81) is in Lean: `exists_forall_integral_max_average_rpow_neg_le`, for 0 ≤ q ≤ 1/97. Next (9.83).
- Propositions 9.4.4-9.4.5 for the interpolating system are in Lean: `exists_forall_measureReal_pi_smartPath_not_widelySpread_le`. `Interpolation.lean` is at 740 lines: put (9.83)-(9.86) in a new file.
- (9.85)-(9.86) are in Lean: `exists_forall_abs_integral_replica_iteratedFDeriv_le` (`DerivativeBound.lean`).
- (9.83)-(9.84) are in Lean: `exists_forall_integral_abs_replica_prod_div_pow_le` (`SquaredBound.lean`), the mean of one ratio of (9.77) for any total derivative order at most four. Next: write the terms of `hasDerivAt_cavity_v_ibp` in this form, which gives (9.75).

Open generalizations of the Section 9.4 and (9.68) tools, each without a caller so far:

- `NTK.integral_gaussianRowMeasure_eq_integral_stdGaussian` (`Fin d` only) and the private `integral_prod_stdGaussian` (`Interpolation.lean`) are the same change of coordinates; one lemma for a finite index type and a product with any measure, next to `ProbabilityTheory.pi_gaussianReal_eq_map_stdGaussian`, would serve both.
- `exists_forall_abs_integral_replica_iteratedFDeriv_le` uses the cube only through `exists_forall_measureReal_pi_smartPath_not_widelySpread_le`, and the Gibbs measure of the model only through independent samples. It could take any replica law with a bound on the probability of not being widely spread; that is `abs_integral_integral_mul_iteratedFDeriv_le_of_widelySpread`, so nothing is to be done there.
- The lemmas on the interpolating system assume `u ≤ 0`, `u = 0` on `[τ, ∞)`. Several only use `exp ∘ u ∈ [0, 1]`, equal to one on `[τ, ∞)`, as `exists_forall_integral_max_noisy_halfspace_rpow_neg_le` does. Stating them for such a weight `f` would also cover hard constraints. Kept because the smart path is defined with `u`.

- The overlap count behind (9.47) is proved for sign vectors from the one-sided bound. A two-sided form of `measureReal_prod_uniformOn_le_overlap_le`, for any symmetric reference measure, would replace the private count.

- `MeasureTheory.integral_pi_sum_type` (`FreshReplicas.lean`) covers a jointly integrable integrand; on a product of two functions it is `TauCeti.integral_pi_sum_mul`, which needs no integrability and allows dependent factors. The private `integral_pi_mul_integral_pi` of `SquaredBound.lean` only reindexes the latter.
- `iteratedFDeriv_prod_comp_apply_pi_single` is for real variables. It holds for factors on any normed spaces and values in a commutative normed algebra; `ProbabilityTheory.fderiv_prod_comp_apply_pi_single` is its first-order case. No caller for the general form.
- `exists_forall_integral_abs_replica_prod_div_pow_le` is stated for six replicas and order four, as in (9.77). Fewer replicas follow by multiplying numerator and denominator by the same power. More would need (9.81) for a higher power than 12.
- `sum_mul_mul_card_sq_le` has a field on one sign. Several commuting involutions would give a product of `cosh`, and a measure-preserving involution would give an integral version. No caller.
- Integrability of polynomially bounded functions under a Gaussian measure on a Banach space. Today there is a private finite-dimensional lemma in `IntegrationByParts/Wick.lean` and a public one-dimensional `integrable_gaussianReal_of_norm_le_pow`.
- Wick integration by parts for a Gaussian measure with any covariance, for polynomial growth instead of bounded derivatives, and for vector-valued functions.
- The widely-spread sampling bound (Proposition 9.4.4) in a normed space, with the distance to the span in the statement.
- The tilted-mean bound for any mean and variance.

- [x] **17. Gardner’s formula for negative thresholds (M).** Done 23 December for density below 1, and on 2 January 2027 for density below 2: `exists_measureReal_gardnerVolume_notMem_Ico_le_of_lt_two` in `SphereThresholdLaw.lean`, for every real threshold and every density below 2 and below the critical density. A form with a law of thresholds of any sign is proved too. The proof compares the sphere with the ball, so it needs no argument about overlaps. It answers Research Problem 8.4.3 of Volume II for density below 2. Below density 1 the result on paper is due to Chen and El Alaoui; for densities in [1, 2) we found no source. Open: τ < 0 and densities from 2 to the critical density.

- [x] **18. Small points from the second reading (S).** Done 23 December. `exists_threshold_patternField_mem` now says that log 2 + 𝒫_C(α), the growth rate of the number of solutions, is positive below α_c and negative above α_c. The blueprint remark `rem:pp:cube-gardner-comparison` compares the cube theorem with Theorem 9.6.1: Lean allows a larger region for large thresholds, and the book has a better error bound.
- [x] **19. A reader for the newest theorems (S).** Done 24 December for the statements of 12b and 16. No error was found.
- [x] **20. An erratum to Theorem 8.4.1.** Done 24 December (`Gardner/SphereMeanVolume.lean`). The book says that K depends only on τ and α₀. For every τ ≥ 0 no such K exists; it must depend on ε too, as in our version. The proof compares the Gardner formula with the mean volume, which is exactly P(z ≥ τ)^M.
- [ ] **21. Dense associative memories, next results (S–M).** See the section “Dense associative memories” below. Done 2 January 2027: one attention step returns every stored pattern, and the converse for signs and for Gaussian patterns (items 1 and 2 there). Left: items 3 to 5.
- [x] **22. Hopfield with Gaussian patterns, at every temperature and load.** Done 29 December; step 57 of the [Formalization roadmap](https://claude.ai/artifact/4q7GK3bXfZ7oMZKJqRDq8u).
  - **The free energy.** For every β ≥ 0 and α > 0 the limit is the minimum over the paths q of (αβ/2) ∫ dt/D(t) + S(q), with D(t) = 1 − β ∫ (1 − max(q, t)), among the paths with D(0) > 0 (`QuadraticFreeEnergyLimit.lean`). The minimizer is unique. For β ≥ 1 the proof uses that Gaussian patterns are invariant under orthogonal combinations, so the fields share the energy equally.
  - **The exact high-temperature phase.** For β < 1 the limit is the annealed value −(α/2) log(1 − β) exactly when β(1 + √α) ≤ 1, also for random signs (`GaussianHopfield.lean`).
  - **Other patterns.** Independent sub-Gaussian entries with parameter v have the same limit if vβ ≤ 1; for random signs v = 1.
- [x] **23. Gaussian patterns below the critical temperature.** Done 29 December; steps 63 and 64 of the roadmap. For α > 0 and β(1 + √α) > 1 the minimizer of step 22 is not a constant path, so replica symmetry fails in the whole phase (`GaussianHopfieldInstability.lean`). The largest energy per spin converges to a number of at most ½(√α + √(2/π))² (`GaussianHopfieldGroundState.lean`). This is a phase without retrieval; retrieval needs patterns that are not Gaussian (step 25).
- [x] **24. Random signs beat Gaussian patterns: an explicit region (S).** Step 71 of the roadmap. The largest energy per spin for random signs converges, by the proof of step 23 with the limit of step 13. It is at least (1 + α)/2, the energy of a stored pattern, and for Gaussian patterns it is at most ½(√α + √(2/π))². So the two limits differ for α < (π − 2)²/(8π) ≈ 0.0519 and β > 2 log 2 / (1 + α − (√α + √(2/π))²). This is Proposition 1.6 of Ali et al. At α = 0.01 the condition is β > 6.8. *Done 2 January 2027* (`HopfieldGroundState.lean`), for all entry laws with bounded exponential moments and one pattern of signs. Strengthened the same day: two-sided bounds for both limits, which meet for α → 0, and a comparison of signs with Gaussians with the optimal factor π/2 for every M and N. Still open: a sharp upper bound for signs at a large load ((1 + √α)²/2 needs the limit of the norm of a sign matrix; the present bound grows like πα/4), and a region of α beyond (π − 2)²/(8π), which needs a better upper bound for Gaussian patterns than the one from constant paths (step 27). Open generalisations:
  - the bound `E ≥ (1 + α)/2` uses one stored pattern. A better configuration (one step of the zero-temperature dynamics from a pattern) would enlarge the region;
  - the comparison with Gaussian patterns uses `E_G ≤ ½(√α + √(2/π))²`, a bound by constant paths. A sharper bound for `E_G` enlarges the region;
  - the largest energy is proved for the quadratic energy only. The same argument works for every activation whose free energy has a limit at all `b`.
- [x] **27. A larger region for step 24 (S).** Step 85 of the roadmap. *Done 2 January 2027* (`GaussianHopfieldOneStepBound.lean`). Use a path with one step instead of a constant one. *The bound:* for 0 < μ < 1 − c < 1, the largest energy per spin for Gaussian patterns is at most αA + B. Here A = −log(1 − μ/(1 − c))/(2μ), and B is the supremum over x ≥ 0 of (log 2Φ(x) − c x²/(2μ))/μ, with the normal distribution function Φ. *Proof:* in the variational formula of step 23 take the path with the values 0 and 1 − c/β and the jump at μ/β. The quadratic term is αAβ. The entropy term is βB up to a bounded error, because log 2cosh(y) ≤ |y| + log 2. Divide by β and let β → ∞. As μ → 0 the bound becomes α/(2(1 − c)) + 1/(πc), and the best c gives the bound in Lean. *One pair is enough:* the bound and (1 + α)/2 are both affine in α. At c = 0.68, μ = 0.16 we get A ≈ 2.166 and B ≈ 0.408 < 1/2, and the two lines cross at α ≈ 0.0551. So signs have the larger energy for every 0 < α < 0.055. *Certificate:* log 2Φ is concave, so B is bounded by one tangent line. *How much is left:* numerically, two steps give 0.0564, and infinitely many give α\* ≈ 0.0567, where the method ends. *Proved (step 85 of the roadmap):* there is one threshold α\*, with 0.055 < α\* < 0.229, below which E\_G < (1 + α)/2 and above which E\_G > (1 + α)/2 (`GaussianHopfieldThreshold.lean`); the value 0.0567 is numerical. *Correction to the proof above:* the Lean path has the value 1 − c/(β − μ) after the jump, not 1 − c/β, so that the entropy is at most βB without an error term. A single step that starts at about 0.56 instead of 0 gives 0.0561, but its bound is harder to prove. The table and the argument that α\* is sharp are in step 85 of `Formalization_Roadmap.md`. The energy for signs itself is hardly above (1 + α)/2 here: the best set of flipped spins near a stored pattern gains about 10⁻⁶.
  - **Changed in the proof.** The path has the value 1 − c/(β − μ) after the jump, not 1 − c/β. Then the denominator at 0 is exactly 1 − c − μ, and the entropy term is at most βB with no bounded error, because cosh(y)^m ≤ e^(m|y|) and E e^(u|G|) = 2 e^(u²/2) Φ(u). The certificate compares Taylor polynomials of Φ and exp instead of using a tangent line.
  - **Generalised.** `isingEntropy_zero_top` is the exact entropy of every path with the values 0 and v, as a supremum over one number; the old bound for the values 0 and 1 is a corollary. `quadraticPathValue_twoValues` is the value for any two values a ≤ v, so it also covers a start at 0.56. The theorems on the free energy and on retrieval now have one hypothesis, βE_G + log 2 < β(1 + α)/2; the region of Ali et al. and the new one are two cases of it. `sub_half_le_sub_half_of_tendsto_integral_abs_max`: E(α) − α/2 is nondecreasing for all independent entries with mean 0 and variance 1, so the region is an interval (0, α\*). Its finite form `integral_max_sum_add_le_integral_max_sum` holds for any finite set of configurations and independent terms with different laws.
  - **Kept.** The numbers c = 0.68 and μ = 0.16 are fixed in the certificate. The optimum 0.05515 is only 0.00015 higher.
  - **The limit α\*.** `GaussianHopfieldThreshold.lean`: there is one threshold α\*, with 0.055 < α\* < 0.229, so that E\_G < (1 + α)/2 exactly for α < α\* and E\_G > (1 + α)/2 exactly for α > α\*. By `GaussianHopfieldEnergyPaths.lean`, E\_G < y holds if and only if one step path at one finite β proves it, so no path goes beyond α\*. This replaces the older text above, where the end of the region was only numerical. The value 0.0567 is still numerical.
  - **Generalised.** The lemmas behind the upper bound have no spins or patterns in them: `eventually_forall_le_of_hasDerivAt_lt` compares an Euler scheme with a strict subsolution for any nondecreasing right side, and `MaxNormSignedSum.lean` treats signed sums of Gaussian vectors in any Euclidean space. The entropy of a path with two values, and its pattern term, now have one statement for every jump point; the older lemmas for the jump point 1/2 and for constant paths follow from it or were removed.
  - **Kept.** The lower bound for E\_G is for Gaussian patterns only. For other entries, the mean of |V·x| for a new column x depends on V. The statement for step paths is not derived from `iInf_isMonotonePath_eq_of_tendsto`, because the pattern term is continuous only at paths with a positive denominator.
  - **Open.** Certificates with two or more steps.
- [x] **25. When is a pattern retrieved? (S–M).** Step 72 of the roadmap. *Done 2 January 2027* (`HopfieldRetrieval.lean`, `HopfieldUniqueField.lean`, `HopfieldVanishingOverlap.lean`). If the limit for random signs is larger than the one for Gaussian patterns, some pattern has an overlap of at least η > 0 with the spins, except on a set of exponentially small Gibbs weight. If h = 0 is the only maximizer in step 13, all overlaps with the patterns tend to 0; this includes β ≤ 1 at every load. With step 24 this gives retrieval at explicit loads, without the unspecified constant L of the condition α ≤ m⁴/(Lβ). It does not give the values of the overlaps, as steps 3 and 12 do. Item L of the [M14/M12 plan](https://claude.ai/artifact/KVKLgjgjr8H4BunNq4KVNK) has the proof.
  - **Generalised.** Both statements hold for independent entries with mean 0, variance 1 and a common bound, with constants that do not depend on their laws. The upper bounds for the restricted partition functions fail only with probability e^(−dN). The retained patterns can have their own coefficient c, and the linear-form bounds hold for finite families with weights.
  - **Kept.** The entries are bounded, because the upper tail of the log-partition function needs it. Unbounded entries would need a truncation, as in the proof for the free energy. The probability of the whole event only tends to 1, because the hypothesis on the free energy is convergence in L¹; an exponential rate needs a lower tail bound for the free energy.
  - **Open.** The points where the two limits are equal and a second maximizer exists, the value of the overlap, and the retrieval of only one pattern.
- [ ] **26. Patterns with general laws of the entries (M–L).** Step 77 of the roadmap. A pattern with a large overlap acts on the spins like an external field, and the effect depends on the whole law of its entries. So step 13 does not cover other laws. *Done 30 and 31 December:* for independent bounded entries of any laws, the free energy equals, up to ε, the largest free energy of finitely many models with Gaussian patterns in random external fields, minus a quadratic term (`HopfieldRetainedLowerBound.lean`, `HopfieldRetainedFields.lean`, `HopfieldExternalField.lean`). The upper bound in a random field is proved as well (`ExternalFieldUpperBound.lean`). *Left:* the variational value for a law of the fields, and the lower bound. The steps V1–V4 are in the repository copy of the [M14/M12 plan](https://claude.ai/artifact/KVKLgjgjr8H4BunNq4KVNK).
- [x] **13. Hopfield: all densities and temperatures \[H5\].** Done 30 December; step 65 of the roadmap. For random signs, every β > 0 and every α > 0, the free energy per spin converges in L¹ and almost surely to the largest value of F(h) − h²/(2β) over |h| ≤ β. Here F(h) is the limit for Gaussian patterns with the energy h Σ σᵢ. This is Corollary 1.5 of [Ali et al.](https://arxiv.org/abs/2611.03306) On 29 December this step was still “XL, do not start”.
  - *A uniform field.* A case of the formula with a teacher (`UniformField.lean`). For f(y) = βy²/2 and β ≥ 1 the truncation of step 22 allows the field (`QuadraticUniformField.lean`).
  - *Lower bound.* One pattern of signs is kept, and the others are truncated from below and replaced by Gaussian ones (`HopfieldCondensedPattern.lean`).
  - *Upper bound.* A Gaussian integral makes the energy linear in the patterns. At most a fixed number of patterns have a large coefficient; they are kept, and all others are replaced by Gaussian ones (`HopfieldBoundedPatternLimit.lean`). Several retained patterns are no better than one vector, and one vector is no better than a uniform field (`HopfieldRetainedPatterns.lean`, `VectorOverlapUpperBound.lean`). This part differs from the paper.
  - *Other patterns.* Independent entries with mean 0, variance 1 and bounded exponential moments of every order, if one pattern has entries ±1 (`HopfieldExponentialMomentLimit.lean`).

## Review of the commits of 23 December 2026 (up to f328888e)

Written on 24 December. The review read the Lean statements of the main theorems of the Gardner part, the free-energy theorem of step 12b, and the minimax theorem of step 16. It did not read the proofs, and it did not compile the library. The statements of the rest of the Hopfield part were read in a second pass, without the ten files of the older cavity route.

**What was done.** Steps 1–9, 14, 15 and 17 are supported by the Lean statements. Two results were missing from this plan:

- Step 12b is finished: `exists_const_abs_hopfield_freeEnergy_sub_le` (`Hopfield/FreeEnergyRate.lean`), in a smaller region than Theorem 10.8.1 of the book.
- The main part of step 16 is finished for soft constraints: `exists_free_energy_minimax_bounds_of_load_lt_two` (`ShcherbinaTirozzi/PathMinimax.lean`).

**Deviations.** Step 16 proves the formula for concave, nonpositive potentials with two bounded derivatives, one for each constraint. From density 1 on, each potential must also be bounded below on a half-line, [0, ∞) or (−∞, 0]. This is weaker than the monotone potentials of the plan. The error is K/√N.

**To do, in this order.**

1. - [x] Done 2 January 2027. Step 16: carry the minimax formula over to hard constraints and to the volume in balls, for densities in [1, 2). No such theorem was found. It would remove the condition α < 1 from step 9.
2. - [x] Done 24 December: the notations are in `ShcherbinaTirozzi/DisorderNotation.lean`, scope `SpinGlasses.DisorderNotation`. The item was: use the existing notation file. `ShcherbinaTirozzi/OverlapNotation.lean` has scoped notations for `ℝ^n` and `Dis[N, M]`, but about 40 files in `ShcherbinaTirozzi/` and 5 in `Gardner/` declare `ℝ^n` again, and 10 declare `Dis[N, M]` again. Move into it also the cavity field `cfield[…]` (declared in 14 files), `cavLaw[…]` (9 files), `auxLaw[…]` and `AuxDis[…]` (8 files each), and `pathLaw[…]` (6 files).
3. - [x] Done 24 December (`exists_path_derivative_continuousOn_and_abs_sub_le`, `isProbabilityMeasure_memLp_gibbs_and_abs_smoothed_le`, `strictAntiOn_integral_second_moment_and_sub_mul_le`). The item was: rename three lemmas whose names end in `_facts`: `path_derivative_facts` (`PathSumRule.lean`, line 307), `gibbs_facts` (`ForMathlib/Probability/Gibbs/RandomConstraintPathVariance.lean`, line 218) and `confined_second_moment_facts` (`ForMathlib/Probability/Gibbs/PrescribedSecondMoment.lean`, line 53). The name should state the conclusion.

**Hopfield part (second pass).** H1 is proved for h > 0, H2 for h ≥ 0, and H3 for β(1 + √α) < 1, for the pattern array of the book and for independent signs. Steps 12a and 12b are proved for M ≤ m⁴N/(Lβ).

For step 12c, the part about the equations is ready. The contraction, the existence and uniqueness of the solution, and its dependence on h hold in the whole region (10.1): `exists_const_hopfieldRSMap_contraction`, `exists_const_existsUnique_isHopfieldRSSolution` and `exists_const_hopfieldRS_field_curve`. Missing are the localization (Theorem 10.3.1) and the curvature bound for large β.

**To do for the Hopfield part and the files it shares.**

1. - [x] Done 24 December (`IsPivotSignArray`, `Hopfield/PivotSignArray.lean`, in 118 statements). The item was: bundle the three hypotheses on the pattern array (column k₀ is one, the other entries are independent, and they are uniform signs) in one structure.
2. - [x] Done 26 December. In `OverlapSecondMoments.lean` and `SmoothedTransfer.lean`, prove the bounds for two replicas and deduce the ones for one replica.
3. - [x] Done: the general theorem is in `BoundedTilted.lean`. The item was: move `hasDerivAt_integral_tilted_moving_of_ae_envelope` to `BoundedTilted.lean` and deduce it from `hasDerivAt_integral_tilted_moving_of_dominated`. The same theorem gives `hasDerivAt_integral_tilted_of_forall_exists_envelope`. Both deductions compile.
4. - [x] Done 26 December (`pathField`, `pathEnergy` in `PathConfinement.lean`). The item was: give the energy on the path of step 16 a name; its definition was repeated as a hypothesis in four files of `ShcherbinaTirozzi/`.

### Search for duplicates of the new general lemmas (24 December 2026)

Searched by meaning in LML and Mathlib. None of the new lemmas has to be merged with an older one.

- `Asymptotics.isBigO_principal_of_forall_nhdsWithin` (from local bounds to one bound on a compact set): Mathlib has only the comparison with a constant, `ContinuousOn.isBigO_principal`.
- `TendstoInMeasure.exists_isCountablyGenerated`: used by `tendsto_integral_of_tendstoInMeasure_of_bounded`, which therefore holds for every filter.
- `tendsto_mul_one_sub_cdf_gaussianReal_atTop`: `MillsRatio.lean` has the inequality `v P(ξ ≥ v) ≤ p(v)`; the new lemma is the limit, and its proof uses the bound of Tau Ceti.
- The characterization of a Dirac mass by integrals replaces `NeuralNetwork.selfAveragingAt_iff_eq_dirac`.

Second search, for the lemmas of audit round 17 (`LipschitzWith.integral_dist_comp_pow_le`, `abs_prod_tiltedDeriv_le`, `norm_deriv_le_of_norm_deriv_deriv_le`):

- `abs_deriv_le_div_add_mul` is the bound on the whole line and is already derived from `norm_deriv_le_of_norm_deriv_deriv_le`.
- `SpinGlasses.abs_derivProd_le_of_bound` allows exponential growth of the derivatives, so it is not a copy of `abs_prod_tiltedDeriv_le`.
- [x] `MeasureTheory.sq_integral_comp_sub_le_of_lipschitz` assumed `0 ≤ f ≤ 1`. This was unnecessary, because `f ∘ X` is integrable if and only if `f ∘ Y` is. It is now `LipschitzWith.norm_integral_comp_sub_sq_le`, for maps from a pseudometric space to a normed space (audit round 19).

Third search, for the lemmas of audit round 18 and of the deep linear networks. Four items:

- [x] Done. `SpinGlasses.cosh_pow_le_exp_bound` should follow from the new `Real.cosh_pow_le_cosh_nat_mul`, since `cosh y ^ n ≤ cosh (n y)`. (`hopfield`)
- [x] Done. `MeasureTheory.hasDerivAt_integral_inner_prod_self` is stated on `EuclideanSpace ℝ ι` with derivatives of the coordinates. The natural form is on a Hilbert space, with the derivative of the barycenter as the hypothesis. The coordinate form is then a corollary. (`sphere`)
- [x] `pi_gaussianReal_eq_map_sqrt_mul` was Tau Ceti's `pi_gaussianReal_zero_eq_map_smul` and is deleted;
  `ProbabilityTheory.map_toLp_pi_gaussianReal` is now derived from the Tau Ceti lemma.
- [x] Done (`Real.tendsto_prod_one_add_exp_of_norm_le`). `tendsto_prod_one_add_div_of_tendsto_sum_inv` is stated for numbers `c / n`. The general statement: if the largest `|a|` tends to `0`, the sums of `|a|` stay bounded and the sums of `a` tend to `r`, then `∏ (1 + a)` tends to `exp r`. Mathlib has no such statement for finite families that change with the index. (`chaos`)

Checked and kept: `isProbabilityMeasure_ofReal_smul_add` (Mathlib's instance is for coefficients of the form `p` and `1 - p` in the unit interval, not for two real numbers).

## What LML already has

Chapters 2, 3 and 4 of Volume I are formalized, so the condition “if chapter 4 is done” is met. We read the statements at commit `a9ec7771` and did not compile them. A text search found no `sorry` in `SpinGlasses/` or `ForMathlib/`.

| Chapter | Files | Strongest result for this plan | Where it stops |
| --- | --- | --- | --- |
| 2. Binary perceptron | `Talagrand/Perceptron/`, about 34,300 lines | Replica-symmetric formula for smooth bounded u and α ≤ 1/K(D), `exists_unique_rs_fixed_point_and_perceptronParisiValue_eq` | K(D) grows with the derivatives of u, so half-spaces are out of reach |
| M14 | `Perceptron/ParisiFormula/` | Variational formula for every α and every f of linear growth; replica-symmetric upper bound `perceptronParisiValue_le_perceptronRSFunctional_sub_log_two` | f must be finite, so no hard constraints |
| 3. Shcherbina–Tirozzi | `Talagrand/ShcherbinaTirozzi/`, about 25,500 lines | Theorems 3.3.1 and 3.3.2: the soft-constraint free energy tends to the hard value, for α < 2 and τ ≥ 0, `exists_hard_point_and_abs_shcherbinaTirozzi_freeEnergy_sub_le_of_large` | Takes N → ∞ before the constraint becomes hard; Gaussian confinement, not the sphere |
| 4. Hopfield | `Talagrand/Hopfield/`, about 14,300 lines | Replica-symmetric equations with error K N^(−1/4) for β > 1, h > 0, α ≤ m⁴/(Lβ); replaced on 23 December by the error K/N, `exists_const_abs_mean_sub_integral_tanh_le` and `exists_const_abs_noise_equations_le` | At the time of this plan: did not solve the equations; no free energy; not the expected rate |

General tools in `ForMathlib` that help: Prékopa–Leindler, Brascamp–Lieb and concentration for log-concave measures, Gärtner–Ellis, Gaussian interpolation, and AMP state evolution. Tau Ceti has Gordon’s inequality for finite families, which the first version of this plan missed.

## The Gardner formula on the sphere

**Target.** Let g₁, …, g\_M be independent standard Gaussian vectors in ℝ^N, with M/N → α. For a threshold τ ≥ 0, let V\_N be the fraction of the sphere |σ| = √N on which g\_k·σ/√N ≥ τ for every k. For α below the critical density α\_c(τ), N⁻¹ log V\_N converges in probability to

```latex
\min_{0\le q<1}\Bigl\{\alpha\,\mathbb E\log\mathcal N\Bigl(\frac{\tau-z\sqrt q}{\sqrt{1-q}}\Bigr)+\frac12\frac{q}{1-q}+\frac12\log(1-q)\Bigr\},
\qquad
\alpha_c(\tau)=\frac{1}{\mathbb E\,(z+\tau)_+^2}.
```

Here z is a standard Gaussian and 𝒩 is the Gaussian tail. For α ≥ α\_c(τ), N⁻¹ log V\_N tends to −∞.

This is Theorem 8.4.1 of Volume II, due to Shcherbina and Tirozzi ([math-ph/0112003](https://arxiv.org/abs/math-ph/0112003)). The book proves more: a deviation of size ε has probability at most e^(−N/K), for all M ≤ α₀N at once. Aim for that form, but let K depend on ε as well as on τ and α₀. The printed claim, K depending on τ and α₀ only, is false (step 20). We evaluated the formula numerically: α\_c(0) = 2, and at α = 0.3, τ = 0 it gives −0.218, against −0.209 from a small simulation at N = 30.

**A statement without surface measure.** The constraints do not change along rays, so V\_N is a Gaussian probability:

```lean
-- Sketch, not compiled.
/-- The fraction of the sphere of radius √N cut out by the constraints. -/
noncomputable def gardnerVolume (τ : ℝ) (g : Fin M → EuclideanSpace ℝ (Fin N)) : ℝ :=
  (stdGaussian (EuclideanSpace ℝ (Fin N))).real {x | ∀ k, τ * ‖x‖ ≤ ⟪g k, x⟫}
```

A short lemma then identifies it with Mathlib’s surface measure.

### The step that is missing

Theorem 3.3.2 replaces the constraint x ≥ τ by a smooth penalty e^(u(x)), lets N → ∞, and only then sharpens u. The Gardner volume needs a sharp constraint at finite N.

- **Upper bound: immediate.** The indicator of x ≥ τ is at most e^u, so the hard volume is at most the soft one.
- **Lower bound: the real work.** Shcherbina–Tirozzi, and Chen–El Alaoui after Talagrand, sharpen the constraints with delicate tail estimates. We propose a shorter argument that uses the convexity of the constraint set.

**Argument for the lower bound.** We worked this out by hand and did not find it in the papers we opened. A second reader confirmed it.

1. Take a typical point σ of the soft Gibbs measure and let a\_k = (τ − x\_k(σ))₊ be its violations. Since the soft partition function is at least e^(−CN) with C independent of u, the sum of the a\_k is at most ηN, where η → 0 as u sharpens.
2. The fourth moments of the a\_k are bounded uniformly in u. The variance of x\_k is bounded by Brascamp–Lieb, and the penalty can only raise the mean of x\_k above its value with constraint k removed, which is Gaussian given the rest. So the sum of the a\_k² is also at most η′N, with η′ → 0.
3. (Proved in Lean.) By Gordon’s inequality, with probability 1 − 4e^(−c′N) the following holds for all v ≥ 0 with |v| ≤ c√N at once: some point ρ of norm at most R√N has x\_k(ρ) ≥ τ + δ + v\_k for every k. The condition is α E(τ + Rz)₊² < R², which holds for large R because α < 2.
4. Choose v\_k ≥ a\_k/λ where a\_k is not small, and v\_k = 0 elsewhere. Then (1 − λ)σ + λρ satisfies every hard constraint.
5. Rounding v to a grid leaves only e^(θN) choices of ρ, where θ → 0 as u sharpens. So the typical soft set is covered by e^(θN) affine copies of the hard set, each scaled by 1/(1 − λ). The hard volume is therefore at least the soft volume times e^(−εN).
6. Steps 1 to 5 hold for a set of disorders of probability at least 1/2. By Gaussian concentration of the distance to that set, all but an e^(−cN) fraction of disorders are within t√N of it, and the hard set of the nearby disorder can replace the soft typical set in steps 3 to 5.

Step 2 matters: a bound that is uniform over all σ is false, because one constraint can absorb the whole norm of σ.

### From Gaussian confinement to the sphere

Theorem 3.3.2 weights σ by e^(−κ|σ|²). Let P(κ) be the limiting hard free energy with h = 0, and ρ₀(κ) the replica-symmetric value of |σ|²/N.

1. The free energies are convex in κ and P′(κ) = −ρ₀(κ), so |σ|²/N concentrates at ρ₀(κ).
2. For τ ≥ 0, a point that satisfies the constraints still satisfies them when moved outward. So the fraction of the sphere of radius r is nondecreasing in r, and thin shells on either side of radius √N bound V\_N.
3. For α < α\_c(τ), choose κ with ρ₀(κ) = 1. The value P(κ) + κ − ½ log(2πe) is then the formula above.

### Stages

| Stage | Work | Reuses | Size | Done when |
| --- | --- | --- | --- | --- |
| G1 Statement | `gardnerVolume`, link to surface measure, the formula and α\_c(τ) | `shcherbinaTirozziHardFunctional` | S | Matches Theorem 8.4.1, with K depending on ε too |
| G2 Upper bound | Hard ≤ soft; the soft free energy concentrates | Theorem 3.3.2, disorder concentration in chapter 3 | S | lim sup proved for α < 2, κ > 0 |
| G3 Gordon | Done 23 December: `GordonProcess.lean`, `StandardGaussianOperator.lean`, `LinearInequalities.lean`, `RandomHalfspaces.lean` in `ForMathlib/Probability/Distributions/Gaussian/` | Tau Ceti’s finite Gordon inequality | M | Emptiness above α\_c, which needs the opposite inequality |
| G4 Lower bound | Done 23 December. The six steps above | G3, Brascamp–Lieb, chapter 3 moments | M | Theorem 8.3.1, with h ≠ 0 included |
| G5 Sphere | ρ₀ is continuous with the right range; shells; the formula | `exists_branch_hasDerivAt_shcherbinaTirozziHardFunctional`, Gärtner–Ellis | M | The target for α < α\_c(τ) |
| G6 Collapse | The formula tends to −∞ as α ↑ α\_c, and V\_N decreases when constraints are added. Separately: the set is empty above α\_c, by Gordon alone (the book’s Conjecture 8.4.4) | G3, G5 | S–M | Both statements; at τ = 0, agreement with Wendel’s exact count |
| G7 Interpolators | Theorem 3.1 of Chen–El Alaoui | G4, G5 | M–L | See below. Done 23 December, for density below 1 |
| G8 Random signs | Entries ±1 instead of Gaussian, on the sphere | G5 | M | Section 8.5. Done 23 December |

### Why this serves current research

[Chen and El Alaoui, *How abundant are good interpolators?*](https://arxiv.org/abs/2606.06469) (June 2026, revised 15 December) study linear classifiers that fit all the training data. They find the proportion with a given test performance, on an exponential scale, for Gaussian-mixture and logistic data. The proof adds one direction, the alignment with the signal, to the spherical Gardner problem and follows Talagrand.

- **What carries over.** For margin κ ≥ 0, fixing the alignment leaves a Gardner problem with random thresholds. State G4 for thresholds τ\_k that vary with k from the start; its proof hardly changes. The soft limit does not come for free: Theorem 3.3.2 in LML has one threshold, and extending it is the main work of G7.
- **What does not.** Negative margins (κ < 0) lose the “moving outward” property and Volume I’s uniqueness proof. The first version of the paper assumed a small density there. That is not necessary: density below 1 is enough. For the sphere without a signal, `SphereThresholdLaw.lean` proves Gardner’s formula in Lean for every real threshold and every density α < 2 below the critical density (2 January 2027). For negative margins, densities from 2 up to the critical density are open here.
- **Update, 23 December (reported by the agent that works on G7).** Version 2 of the paper states Theorem 3.1 for every margin κ and 0 < α < 1 with α·E(κ − Z)₊² < 1. The next item describes the older version. After fixing the alignment, the thresholds have both signs even for κ ≥ 0, so Theorem 3.3.1 (τ ≥ 0) does not apply; the condition α < 1 takes its place. The route is a soft limit for one concave potential per row, checked on paper only.
- **Range.** The paper’s Theorem 3.1 needs α below c₀(λ)/(1 + κ²) when κ ≥ 0. Whether the convexity argument extends that range is worth a look.

## The Gardner formula on the discrete cube

**Target: Theorem 9.6.1 and Corollary 9.6.2.** Let S\_N be the set of σ in {−1, 1}^N with g\_k·σ/√N ≥ τ for every k. There is a universal constant L such that, for every real τ and every density with Lα e^(Lτ²) ≤ 1, N⁻¹ log |S\_N| is close to the replica-symmetric value, with an explicit exponential bound on the probability of a deviation. The corollary: at τ = 0, S\_N is typically empty for some densities α below 1. The book’s value is relative to 2^(−N) |S\_N|, so it is ours minus log 2.

The convexity argument for the sphere does not apply, because an average of two points of the cube is not in the cube.

**The corollary is within reach now, at every density.** M14 gives the upper bound without any small-density condition. At τ = 0 and α = 1 the annealed bound is exactly 0. Moving the overlap from 0 to a small q lowers the replica-symmetric value by about q/π, while the entropy changes only at order q². So the value is negative at α = 1, and by continuity just below 1. This needs no certified numerics. It gives emptiness with probability tending to 1; the book also has the rate 1 − L e^(−N/L).

### Routes to the lower bound

| Route | Idea | For | Against |
| --- | --- | --- | --- |
| A. Talagrand, chapter 9 (chosen) | Cavity method with penalties that have very large derivatives | Continues chapter 2; also the source of the general CLT method. Section 8.2, which it needs, is proved in LML (23 December) in every finite-dimensional inner product space | About 47 pages (sections 8.2 and 9.2–9.6). LML’s chapter 2 estimates have constants that depend on the derivatives of u, so they must be restated |
| B. [Bolthausen–Nakajima–Sun–Xu](https://arxiv.org/abs/2111.02855) | First and second moments, conditioned on an AMP iteration | Self-contained; covers half-spaces and other log-concave constraints; reuses LML’s AMP library | 85 pages; needs AMP for rectangular matrices with joint laws across iterations and unbounded denoisers, and a local CLT, all missing in LML |
| C. Limit of M14 | Let the penalty tend to infinity in the variational formula | Shares work with item 5 of the M14 extensions | Gives a variational value; still needs replica symmetry at small α, uniformly in the penalty |

**What was done (23 December): a mix of A and C.** M14’s variational formula gives the limit for each concave penalty at α small, independently of how steep the penalty is. A convexity argument shows that the minimizers are constant paths, and the penalty then tends to the hard constraint. Only the idea of section 9.2 was needed from the book. The rest of chapter 9 is worth formalizing only if the rate or the overlap estimate is needed.

### Stages

| Stage | Work | Size | Done when |
| --- | --- | --- | --- |
| C1 Upper bound | Done 23 December. For every α: the count is at most the replica-symmetric value for each penalty. Corollary: S\_N is empty with high probability for some α < 1 | S | Both proved; shared with the M14 plan |
| C2 Bounded penalties (done) | Replica-symmetric formula for bounded measurable u, with α₀ depending only on the bound on \|u\| | M | Theorem 9.8.1; removes the derivative bounds in LML’s small-α theorem |
| C3 Half-spaces (done, without a rate) | The target: concentration of log \|S\_N\| when the penalty is infinite, then the second-moment bound | L | Theorem 9.6.1 |
| C4 Random signs | The limit is proved (23 December): the truncated free energy per spin has the same limit as for Gaussian entries, at every density, for every law with mean 0, variance 1 and a finite third moment, and every weight that is continuous almost everywhere and at least the indicator of a half-line (`WeightPatternLawUniversality.lean`). The number of solutions and the capacity threshold are also the Gaussian ones, if the boundary of the constraint set has Gaussian measure 0 (`HardConstraintPatternLaw.lean`). A counterexample in Lean shows that this condition is needed. Done | M | Theorem 9.9.4: the same limit, without a rate (open in the book) |

## The Hopfield model

LML’s chapter 4 shows that the overlaps nearly satisfy the replica-symmetric equations. Chapter 10 of Volume II goes further in three ways: it solves the equations, gets the correct rates of convergence, and covers a region of parameters of the correct shape.

### Cheap results from what is in LML

**H1. Limits of the overlaps (S–M).** Write μ for the overlap with the first pattern, q for the overlap of two replicas, r for the contribution of the other patterns, and D = 1 − β(1 − q). With Y = βz√r + βμ + h, the equations are

```latex
\mu=\mathbb E\tanh Y,\qquad q=\mathbb E\tanh^2 Y,\qquad r=\frac{\alpha q}{D^2}.
```

Volume I calls solving them elementary but tedious. For convergence we need less than uniqueness everywhere. Theorem 4.4.4, already in LML, puts the finite-N overlaps near (m, m²), where m = tanh(βm + h). So it is enough that the equations have one solution near that point when α ≤ m⁴/(Lβ). The natural proof is a contraction, using 1 − β(1 − m²) ≥ 2m²/3, which LML has for moderate β. Theorem 10.2.1 does exactly this: existence, and uniqueness only near that point. Its contraction factor is only 1 − m²/L, so the errors must be small compared with m².

**H2. The free energy (S, after H1).** Let F\_N be the free energy per spin. Its derivative in h is μ\_N, which converges by H1. The region α ≤ m⁴/(Lβ) only grows with h, because m increases with h. So integrate from h to infinity, where every spin equals 1:

```latex
\lim_{N\to\infty}\mathbb E F_N(\beta,h)=h+\frac{\beta(1+\alpha)}2+\int_h^\infty\bigl(1-\mu(\beta,h')\bigr)\,dh'.
```

This equals the Amit–Gutfreund–Sompolinsky value:

```latex
\mathbb E\log(2\cosh Y)-\frac{\beta\mu^2}2-\frac{\beta^2 r(1-q)}2-\frac\alpha2\log D+\frac{\alpha\beta q}{2D}.
```

By hand, the derivative in h matches, and so does the limit as h → ∞. We also checked both numerically at β = 1.8, α = 0.03. Letting h → 0 is safe for the free energy, since it is 1-Lipschitz in h, so the formula also holds at h = 0 for β > 1. Theorem 10.8.1 has the same formula for h > 0, with rate K/N, and does not treat h = 0; ours is a limit without a rate.

**Large fields.** The second reader pointed out that the part of the integral beyond a large H must be small uniformly in N. This can be shown directly; we did it by hand. By integrating back, that part equals

```latex
\frac1N\,\mathbb E\log\sum_\sigma\exp\Bigl(\frac{\beta N}2\bigl(\|m(\sigma)\|^2-\|m(\mathbf 1)\|^2\bigr)-2H\,d(\sigma)\Bigr),
```

where d(σ) is the number of spins equal to −1 and **1** is the configuration with every spin equal to 1. Let s be the operator norm of the pattern matrix divided by √N. The first term in the exponent is at most 2βs²√(dN), hence at most Hd + β²s⁴N/H. So the part beyond H is at most β² E s⁴/H + log(1 + e^(−H)). LML’s concentration of the pattern Gram matrix should bound E s⁴.

**H3. High temperature (M).** For β(1 + √α) < 1 and h = 0, the free energy equals its annealed value, log 2 − (α/2) log(1 − β). The first version of this plan said that a second-moment computation is enough and that chapter 4 is not needed. Both statements were wrong. For α > 0 and 1/2 ≤ β < 1 the pairs of equal configurations alone contribute 2^N·u_N(2β)^M to E Z², where u_N(b) = E exp(b S²/(2N)) for a sum S of N independent signs, and u_N(b) → ∞ for b ≥ 1. The proof therefore restricts the sum to configurations whose energy is close to its annealed mean, and it uses the concentration Lemma 4.4.5 to pass from an event of small probability to the mean.

### The chapter 10 results

**H4. Correct rates and a larger region (L).** Replace the Bovier–Gayrard localization, used in chapter 4, by the cavity method.

- **Rate.** Theorem 10.7.1 bounds the mean square deviation of every overlap from its limit by K/N; it is proved for M ≤ m⁴N/(Lβ) (step 12a). Theorem 10.9.1 has all moments.
- **Region.** Condition (10.1): h > 0, with α ≤ m⁴/L for 1 < β ≤ 2 and α ≤ 1/(L log β) for β ≥ 2. The gain over chapter 4 is all at large β, where 1/log β replaces 1/β.
- **Reuse.** The cavity decomposition and interpolation files of chapter 4, and the last-spin estimates of chapter 3.
- **First step.** Prove the rate inside the current region, where concentration is known. Enlarge the region afterwards.

### Recent work that changes the picture

Three 2026 results bear on this chapter. The two preprints are unrefereed.

- **[*Free energy of the Hopfield model*](https://arxiv.org/abs/2611.03306)** (November 2026) states a variational formula at every α and β for ±1 patterns. The authors report using AI tools in drafting.
- **[*The solution of the Hopfield model with Gaussian patterns*](https://arxiv.org/abs/2610.32618)** (October 2026) states a formula for Gaussian patterns and says replica symmetry fails everywhere below the glass temperature.
- **[*The Infinite Volume Limit of the Hopfield Neural Networks in the Replica-Symmetric Regime*](https://link.springer.com/article/10.1007/s00023-026-01770-4)** (published 14 October 2026) gives the same formula as H2 at h = 0, for every α and β, but only under an assumption: along the whole interpolation path, the fourth moments of the rescaled fluctuations of the overlaps stay bounded (its Theorem 3). The non-retrieved patterns are Gaussian. H2 is proved without such an assumption for ±1 patterns, but only in the region α ≤ m⁴/(Lβ). The paper credits Talagrand (1998) with replica symmetry in part of the parameter space, so H2 is new in Lean, not on paper. Its lower bound (4.7) needs no assumption on the overlaps.

These do not replace H1, H2 and H4, which describe the overlaps and give explicit values. They do lower the value of enlarging the region only to get the free energy. **H5**, the full formula, was proved on 30 December (step 13).

### Stages

| Stage | Reuses | Size | Done when |
| --- | --- | --- | --- |
| H1 Limits of the overlaps | `exists_const_abs_mean_sub_integral_tanh_le` and `exists_const_abs_noise_equations_le`, Theorem 4.4.4 | S–M | μ\_N, q\_N, r\_N converge to the solution near (m, m²) |
| H2 Free energy | H1, convexity in h | S | The formula above for β > 1, h ≥ 0, α < m⁴/(Lβ) |
| H3 High temperature | `ForMathlib` annealed tools | M | Annealed value for β(1 + √α) < 1 |
| H4 Rates and region | Cavity files of chapters 3 and 4 | L | Theorem 10.7.1. Rate K/N for the overlaps and the free energy done (Theorem 10.8.1); the region (10.1) open |
| H5 All parameters | Panchenko chapter, M14 | M–L | Done 30 December (step 13) |

## Dense associative memories

The files are in `SpinGlasses/AssociativeMemory/`, and the blueprint is the part of
`spinglasses_talagrand_hopfield.tex` with the labels `dam-`. The sources are Demircigil et al. 2017
(arXiv:1702.01929), Lucibello and Mézard 2024 (arXiv:2304.14964) and Ramsauer et al.
(arXiv:2008.02217).

| File | Content |
| --- | --- |
| `InteractionFunction` | Error of one update for a general interaction function |
| `PolynomialInteraction`, `ExponentialInteraction` | The capacities of Demircigil et al. |
| `SoftmaxRetrieval`, `RetrievalThreshold` | Threshold for one pattern, from the random energy model, and its closed forms |
| `SimultaneousRetrieval` | A sufficient condition for the retrieval of all patterns at once |
| `SignRetrievalThreshold`, `GaussianRetrievalThreshold` | Above the thresholds `(log 2 - H(ρ)) / 2` and `(log 2) / 4`, some pattern is not retrieved |
| `AttentionOneStep` | One attention step moves every cue exponentially close to its pattern |
| `AttentionEnergy` | One update is a row of attention and lowers the energy; the softmax weight bounds the error of a step |

**Open, in this order.**

1. - [x] Done 2 January 2027 (`AttentionOneStep.lean`). Combine the bound for one attention step with
   the retrieval theorems, for random signs and for Gaussian patterns.
2. - [x] Done 2 January 2027 (`SignRetrievalThreshold.lean`), for cues with a fraction `ρ` of wrong
   signs: not all patterns are retrieved if `2 α > log 2 - H(ρ)`. `GaussianRetrievalThreshold.lean` has
   the same for Gaussian patterns and `α > (log 2) / 4`.
3. The basins of attraction, and patterns on the sphere (Lucibello and Mézard).
4. Parts (1) of Theorems 1.1 and 1.2 of Demircigil et al., where a small fraction of errors is
   allowed.
5. Convergence of the iterates of the attention map (Ramsauer et al., Theorem 2).

**Limits of what is proved.** For signs the wrong signs of a query are
independent of the patterns; signs chosen by an adversary are not covered.

## Duplicate search of 24 December 2026

Two lemmas behind the concavity of Gaussian marginals were simplified (audit round 21).

- The lemma on a function whose derivative changes sign from plus to minus is gone. Mathlib's `isMaxOn_univ_of_deriv` has weaker hypotheses.
- The moment bound for a shifted Gaussian is now `integrable_norm_sub_pow_mul_exp_of_le_sub_mul_sq` (`QuadraticTilt.lean`), on finite-dimensional normed spaces with an additive Haar measure.

A second search looked at the general lemmas added in audit rounds 20 and 21. Its findings are carried out in round 22.

- `abs_log_clamp_le` and `abs_log_clamp_sub_le` (`LogAverageTruncation.lean`) follow from the bounds in `LogRatio.lean`.
- `List.prod_le_sum_div_length_pow` follows from Tau Ceti's `Real.prod_le_sum_div_card_pow`, which states the inequality for finite sets.
- Of the four lower bounds from Jensen's inequality, none is a special case that can be deleted. `exp_neg_integral_le_integral_exp` is now derived from `integral_le_log_integral_exp`.

No counterpart was found in Mathlib for `TendstoInDistribution.prodMap`, `variance_sum_le_mul_sq_sum` and `ConvexOn.add_le_add_of_add_eq`. They stay.

A third search looked at the general lemmas of audit rounds 22 to 24.

- **Maurey's lemma.** Tau Ceti has it for the convex hull (`TauCeti.maurey_convexHull`) and for a finite convex combination (`TauCeti.exists_norm_sub_inv_smul_sum_sq_le`). The proof of LML was replaced by it on 2026-12-24. The versions for random vectors have no counterpart in Tau Ceti; they are in `Optimization/Approximation/MaureySampling.lean`.
- **Taylor's theorem on a normed space.** Mathlib has the remainder in integral form (`map_add_eq_sum_add_integral_iteratedFDeriv`), not the Lagrange form. `ContDiff.exists_sub_sum_iteratedFDeriv_eq` stays. The point lies in `(0, 1]`; the docstring explains why `1` is needed for `r = 0`.
- **Chain rule in one coordinate.** Done in audit round 27: `hasDerivAt_comp_mul_update_add` (`DerivUpdate.lean`) replaces the three special lemmas of the V-statistics files.
- **Hölder's inequality for a pair of replicas.** The version for finite state spaces was a special case of `integral_integral_pair_holder_prob` (`ReplicaPairBound.lean`, any state space). It is deleted in round 25.

**Fourth search (rounds 24 and 25).**

- Done: `integral_apply_snd_mul_pi_prod_stdGaussian_eq` had no user and was a special case of `integral_apply_snd_smul_pi_prod_eq`; it is deleted.
- Partly done (round 30): `TiltedSecondOrder.lean` has one bound for an integrable exponent at most `a`, with constant `exp a` for `0 ≤ a`. The case `a = 0` in `LogPartitionSqrtPath.lean` is still to be derived from it.
- Done (round 30): the bounds on `exp t - 1` are in `ForMathlib/Analysis/SpecialFunctions/ExpSubOneBound.lean` and follow from Tau Ceti's lemmas.
- Done (round 31): `measurePreserving_smul_add_sub_inner_smul` is stated for `stdGaussian E`; the coordinate version follows from it, and `stdGaussian_eq_map_prod_orthogonal` follows from Tau Ceti.
- Done (round 31): `measurePreserving_units_zsmul_pi` holds for measures invariant under negation on additive groups.
- Checked (round 30): the derivative theorems for replica averages follow from the general ones where that is possible; the report `audit_hopfield.md` lists the others with the reason.
- Keep: `tendsto_integral_of_tendsto_integral_norm_sub` differs from Mathlib's `tendsto_integral_of_L1`, because the probability space varies.

**Fifth search (rounds 28 to 32).** Nine queries with octo-search (Mathlib and this repository), and a text search in Mathlib and Tau Ceti.

- Done: `map_comap_subtypeVal_of_measure_eq_one` in `TransportCostMomentLimitClosed.lean` is Tau Ceti's `Measure.map_comap_subtype_coe_eq_self`, which assumes that the complement has measure zero. Ours is deleted.
- Done: `integrable_integral_nat_of_abs_le` and `abs_integral_integral_sub_nat_le` in `Poisson/MixtureConvergence.lean` need the index `ℕ` only for measurability. Both names are gone (audit round 41).
- Optional: `norm_integral_poissonMeasure_le_of_norm_le_add_cube` treats one polynomial, `B n + C n ^ 3`. A bound by a finite sum of Poisson moments would contain it and `norm_integral_poissonMeasure_le_of_norm_le`. Only worth doing if a third case appears.
- Checked, no duplicate: `abs_integral_withDensity_sub_le_of_le_of_nonneg` already follows from `abs_integral_mul_sub_integral_mul_le_of_integral_eq`; the search found no version in Mathlib of `Measurable.finSnoc`, `ProbabilityMeasure.tendsto_map_iff_of_isInducing` or `norm_sub_le_two_of_ae_nonneg_of_integral_eq_one`.

**Sixth search (rounds 33 and 34).** Three queries with octo-search, and a text search in Mathlib and Tau Ceti.

- Done 24 December (`ForMathlib/Probability/Gibbs/ReplicaPairHolder.lean`; the file named here is deleted). The task was: the lemmas of `CavityMethod/SKCavityHolder.lean` (`sk_replica_holder`, `sk_replica_holder_dev_dev`, `sk_nested_replica_pair_sum_le`, `exists_replica_pair_weights`) are stated for spin configurations and Gaussian couplings, but their proofs use only a finite configuration space, a measurable random energy and a probability measure for the disorder. State them for these, with any nonnegative function of two configurations in place of the overlap deviation, in `ForMathlib/Probability/Gibbs/`, without `sk` in the names. The versions for the SK model then follow by inserting the energy, and are deleted if they have no use of their own.
- Checked, no duplicate: `Measure.exists_tilted_pi_sum_eq_pi` is used by the lemmas that need it; `ConcaveOn.exists_isFixedPt_of_mapsTo_Icc` has no version in Mathlib; `SpinGlasses.exists_tendsto_iterate_of_monotone` already follows from `MonotoneOn.exists_tendsto_iterate_of_apply_le`.

**Seventh search (rounds 35 to 37).** Six queries with octo-search (Mathlib and this repository).

- Done for the exponents 1 and 2: Tau Ceti has `MemLp.integral_sq_mul_integral_abs_le_integral_abs_pow_three`, and ours is deleted. Optional, no caller: the general form below. The lemma is a case of Chebyshev's association inequality. State it for all natural exponents and a function with values in a normed group, `E ‖X‖^p · E ‖X‖^q ≤ E ‖X‖^(p+q)`, prove it from `integral_mul_integral_le_integral_mul`, and put it in `ChebyshevAssociation.lean`.
- Done (deleted in round 41): `one_le_integral_abs_pow_three` had its own proof, but it is a case of Lyapunov's inequality `integral_rpow_le_integral_rpow_rpow`.
- Done (deleted in round 41): `abs_log_integral_le_of_bounds` (no use in Lean, one in the blueprint) is `abs_log_integral_exp_le_of_ae_abs_le` for the logarithm of the function.
- Done: `sum_ite_eq_dotProduct` is deleted. Kept: `abs_inv_factorial_mul_le` is a private lemma of one file, `SKHanenProductTaylor.lean`.
- Checked, keep: `Integrable.ae_eq_of_withDensity_ofReal_eq` is the real-valued form of Mathlib's `withDensity_eq_iff` and is proved from it; `integral_centered_mul_centered_pi` is proved from `integral_mul_four_eval_pi`; `abs_log_sum_gibbsWeight_mul_exp_le` is a two-line consequence of the bound for log-sum-exp.

**Eighth search (rounds 38 to 41).** Nine queries with octo-search (Mathlib and this repository).

- Done in round 44 (`variance_log_sum_exp_add_sum_le_sum_sq`): `variance_log_sum_exp_add_sum_le_of_abs_le` (`Gibbs/IndependentEnergyTerms.lean`) has one bound `C` for all energy terms. State it with a bound `C a` for each term and the result `∑ a, C a ^ 2`, like `hasSubgaussianMGF_log_sum_exp_add_sum_sub_integral`, and derive it from that theorem if possible.
- First part done in round 44: `SimpleGraph.abs_integral_integral_sub_le` (`BinomialRandomGraph.lean`) is a case of `norm_integral_integral_sub_le_mul_of_forall_norm_sub_le`. Delete it. The private lemma of the same name in `Hopfield/ReplicaSymmetricConvergence.lean` should follow from `norm_integral_sub_le_of_norm_sub_le`.
- Done in round 45: `sum_sq_integral_le` (bounded real functions) is a case of `sum_sq_norm_integral_le`. Use the general theorem and delete the special case.
- Checked, no duplicate found: `isLittleO_rpow_rpow_atTop` (Mathlib has the statement for natural exponents only), `IsCompact.eventually_forall_mem_of_forall_tendsto`, `tendsto_integral_norm_comp_sub_of_tendsto_ae`. `integral_log_sum_exp_sum_le_of_forall_integral` is already derived from the theorem for classes of configurations.

**Ninth search (rounds 42 and 43).** Four queries with octo-search, and a text search in Mathlib, Tau Ceti and this repository.

- Done in round 45: `sq_sign_rect_le` (`OverlapSecondMoments/SKSecondMoment.lean`) and `abs_flagged_factor_le` (`SKOverlapCLTFreshContractions.lean`) bound products of two differences of signs. Derive them from the lemmas on units in `ForMathlib/Data/Int/Order/Units.lean`, or use these lemmas directly.
- Done: `eq_of_hasDerivAt_zero_of_continuousOn` is stated on `[a, ∞)`. Mathlib's `constant_of_has_deriv_right_zero` also needs the derivative at the left end point, so the lemma is not a duplicate.
- Optional: `HasDerivAt.adjoint` is stated for real spaces. For complex spaces it holds for a real parameter. There is no caller for this at present.
- Checked, keep: `hasDerivAt_integral_integral_pi_tilted_of_confining` (Haar measure, confining energy) is not a case of `hasDerivAt_integral_integral_pi_tilted_of_integrable_envelope` (finite measure). No version in Mathlib or Tau Ceti was found of `HasDerivAt.adjoint`.

**Tenth search (rounds 44 to 46).** Twelve queries with octo-search on the general lemmas that are new in these rounds, and a text search in this repository.

- Done (round 50, `ForMathlib/MeasureTheory/Function/ConvergenceInMeasureCalculus.lean`): `NTK.tendsto_measure_of_eventually_good_events` and its corollary `tendsto_measure_exists_gt_of_good_events` do not mention a network. They are in `ForMathlib` now.
- Done (round 49): `Lasso.IsPositiveSemidefinite` is replaced by Mathlib's `Matrix.PosSemidef`, and `Lasso.exists_psd_range_inverse` by `Matrix.PosSemidef.exists_posSemidef_mul_mul_eq_self`.
- Done: `abs_inv_mul_sum_le_of_div_le`, a bound on a normalized finite sum, is in `ForMathlib/Data/Finset/SumBound.lean`.
- Done: the docstring of `Lasso.pseudoInverseSeminorm` describes the mathematics.
- Checked, keep: `LipschitzWith.dist_le_mul_sum_dist` (one Lipschitz constant, any metric spaces) is not a case of `dist_le_sum_of_dist_update_le` (one constant for each coordinate, a condition on a set, all coordinates in the same space). `variance_log_sum_exp_add_sum_le_of_abs_le` is the case of a constant bound of `variance_log_sum_exp_add_sum_le_sum_sq`, is derived from it, and has two callers. `integral_exp_sq_div_le_of_integral_exp_mul_sub_sq_le` starts from a bound around a point `m`, so the lemmas on `HasSubgaussianMGF` do not contain it.
- Checked, no earlier version found in Mathlib or in this repository: `Matrix.PosSemidef.exists_posSemidef_mul_mul_eq_self`, `charFun_map_prod` (Mathlib has only sums of independent variables), `integral_pi_prod_prod_smul_comp_fst`.

**Eleventh search (rounds 47 to 49).**

Thirteen queries with octo, on the general lemmas that are new in these rounds. The index of octo is
older than these rounds, so every hit was compared with the newest tree.

Done (checked 2 January 2027; the radial truncation is used from Tau Ceti since round 50, and the two
lemmas on signs are in `HypercubeProduct.lean`). The findings were:

- The radial truncation `x ↦ (b / max b ‖x‖) • x` has its lemmas in two places.
  `TransportCostMomentCompact.lean` proves that it has values in the ball and is continuous.
  `ForwardFlow.lean` proves that it is 2-Lipschitz, and proves the ball bound a second time inside
  `exists_lipschitzWith_eq_on_ball`. One file for this map, with weakest hypotheses.
- `coeff_eq_of_forall_signs` and `coeff_eq_and_const_eq_of_forall_signs` are statements of linear
  algebra inside the Talagrand folder. They belong next to the other sums over signs in
  `HypercubeProduct.lean`, for coefficients in a module where `2 • x = 0` implies `x = 0`.

Looked at and kept:

- `ext_of_Ioi_of_lt`: Mathlib has `ext_of_Ici` for finite measures and `ext_of_Ioc` for locally
  finite ones. Ours allows infinite mass near the left end point, which Poisson clouds need.
- `exists_tendsto_div_atTop_of_superadditive_or_subadditive`: follows from our Fekete lemma, and
  joins two cases that several limits of free energies need.
- `gronwall_exponential_decay_Icc` is already derived from Tau Ceti, and the backward version from it.
- `sum_exp_h_mul_spin` and `sum_exp_mul_add_shift` are already short corollaries of
  `Real.sum_exp_sum_units_mul_eq_prod`. Both have several uses.
- `integral_dev_mul_dev` is Mathlib's `covariance_eq_sub` with names for the means. It is used twice
  and is part of a blueprint entry.
- `measurePreserving_restrict_infinitePi`: the form of Mathlib's
  `Measure.map_infinitePi_infinitePi_of_inj` with a finite product as target; more than ten uses.
- `gd_potential_step` already contains the convex and the strongly convex step.

**Twelfth search (rounds 50 and 51).** Nine octo queries on the general lemmas new in these rounds,
with every hit checked in the current tree. Two duplicates remained; both are gone (checked 26 December). `map_pi_gaussianReal_sum_mul` and
`map_dotProduct_pi_gaussianReal` state the same law of a linear form in two notations; the
dot-product form stays, proved from Tau Ceti's version. `pow_two_mul_le_of_abs_sub_le` follows from
`abs_pow_le_of_abs_sub_le` and has one caller, so it can go. The remaining overlaps are kept on
purpose: `eq_of_withDensity_ofReal_eq` is the version for classes in `L¹`, and
`inv_add_integral_le_integral_inv_add` also gives integrability.

**Thirteenth search (rounds 53 and 54).** Seven octo queries and a text search of Tau Ceti on the
general lemmas new in these rounds. No exact duplicate. Five generalizations were planned, and all are done (26 December): one limit
`c / √(n + a) → 0` in place of two; quasiconvexity of a function that decreases and then increases,
in any linearly ordered module, with the derivative criterion as a corollary; the dual of
`Filter.Tendsto.limsup_curry` for the lower limit; differentiation of the mean of a random convex
function on any open set in place of `(0, ∞)`; and integrability of polynomials in the coordinates
under every Gaussian measure. The continuity of saddle points (`tendsto_and_tendsto_of_saddle`) stays
separate from Tau Ceti's Γ-convergence: there the minimizers must stay in a compact set, and here
quasiconvexity gives this.

**Fourteenth search (round 55).** Five octo queries and a text search, on exponential tilts, polynomials
under Gaussian measures, fourth moments of independent sums and restrictions of product measures. No
exact duplicate. (Done: `IsGaussian.memLp_eval_mvPolynomial`.) LML had three special cases of "a polynomial in the coordinates is in every `L^p` under
a Gaussian measure"; one general lemma is planned. That exponential tilts preserve "`f` is a convex
function of `g`" (`MeasureTheory.integral_tilted_mul_slope_le`) was not found elsewhere. It holds for every
measure on the line and every strictly increasing `g`. The kernel `exp (x y)` is kept, although the
argument works for kernels that are totally positive of order three, because no other kernel is used.

**Fifteenth search (25 December 2026).** Five octo queries and a text search on the lemmas of rounds 55 to 57 (quasiconvexity from monotone pieces, derivatives in a parameter, sums over graphs, pairings, universality of networks). No duplicate in Mathlib was found; Tau Ceti is not indexed by octo and was searched only by the agents. Three points inside LML, listed as JJ1, JJ2 and JJ4 in the audit list, are settled (26 December): the joint measurability of a derivative is stated for real values only, two special lemmas on measurable derivatives may be cases of the general one, and the networks in `Approximation/Basic.lean` may be possible on any real inner product space.

## Risks

| Risk | Stage | What to do |
| --- | --- | --- |
| The convexity argument fails in Lean at a point missed on paper | G4 | Did not happen: G4 is done in Lean. Fallback: sections 8.2 and 8.3 of Volume II |
| The book has slips; the second reader lists eight | all | Use the corrected forms in the report. For route A, use the Gaussian probability instead of Lebesgue measure in Lemmas 8.3.7 and 8.3.10. Record each slip in the blueprint’s errata |
| Gordon takes longer than planned (did not happen; G3 is done) | G3 | — |
| Constants in chapter 3 depend on the penalty u | G4 | Only the soft limit itself is used for fixed u. The bounds in steps 1 and 2 must not depend on u; prove them separately |
| Two groups of files for one perceptron | C1–C3 | Use M14’s definitions, not chapter 2’s |

## Rules for the code

The conventions are those of `docs/portkey_autoformalization_prompt.md`. For this plan in particular:

- **General lemmas first.** Gordon, the shell argument and the covering step of G4 do not mention a perceptron, so they go in `ForMathlib`.
- **No hypothesis that can be proved.** Critical points come from LML’s existence and uniqueness theorems. Convergence of the soft free energy is Theorem 3.3.2, not an assumption.
- **Logarithms of zero.** State limits in probability, or with the logarithm cut off at −AN. In Lean, `Real.log 0 = 0`, which would make a statement about an empty set wrong.
- **Names describe the result.** For example `tendsto_inv_mul_log_gardnerVolume`, with paper numbers in docstrings.
- **Finish.** Each stage ends with a build, `#print axioms`, a blueprint section, and a second reader for main statements.

## Sources

- M. Talagrand, *Mean Field Models for Spin Glasses*, Volumes I and II (texts in `docs/`)
- [M. Shcherbina, B. Tirozzi, Rigorous solution of the Gardner problem](https://arxiv.org/abs/math-ph/0112003)
- [A. Y. Chen, A. El Alaoui, How abundant are good interpolators?](https://arxiv.org/abs/2606.06469)
- [E. Bolthausen, S. Nakajima, N. Sun, C. Xu, Gardner formula for Ising perceptron models at small densities](https://arxiv.org/abs/2111.02855)
- [M. Stojnic, Another look at the Gardner problem](https://arxiv.org/abs/1306.3979), for the use of Gordon’s inequality
- [F. Camilli, P. Contucci, E. Mingione, The replica-symmetric formula for the Shcherbina–Tirozzi model](https://arxiv.org/abs/2612.04291), for step 16
- [Free energy of the Hopfield model](https://arxiv.org/abs/2611.03306)
- [The solution of the Hopfield model with Gaussian patterns](https://arxiv.org/abs/2610.32618)
- [Formalization roadmap](https://claude.ai/artifact/4q7GK3bXfZ7oMZKJqRDq8u), Phase 2
- [Plan for M14 and M12](https://claude.ai/artifact/KVKLgjgjr8H4BunNq4KVNK)
- [E. Agliari, A. Barra, P. Bianco, A. Fachechi, D. Pallara, The Infinite Volume Limit of the Hopfield Neural Networks in the Replica-Symmetric Regime](https://link.springer.com/article/10.1007/s00023-026-01770-4) (PDF in `docs/literature/Gardner_Hopfield/`)
