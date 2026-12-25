# Plan: STAT 260, Mean Field Asymptotics in High-Dimensional Statistics (Song Mei, Spring 2021)

Source: <https://www.stat.berkeley.edu/~songmei/Teaching/STAT260_Spring2021/schedule.html>.
Local copies (not committed, 205 MB): `docs/literature/STAT260_Mei2021/`.
Blueprint chapter: `blueprint/src/chapters/inference_mei.tex`.

## Coverage by lecture

"Covered" means a Lean declaration already states the result, possibly more generally.

| Lecture | Content | Status |
|---|---|---|
| 1 | LASSO, restricted strong convexity bound | covered by Tau Ceti (`lasso_restrictedEigenvalue`) |
| 12 | existence and uniqueness for the lasso state evolution equation | new: `SoftThresholdStateEvolution.lean`; calibration to the penalty in `SoftThresholdCalibration.lean` |
| 1, 12 | Bayati–Montanari asymptotic risk | not formalized (below) |
| 2 | derivatives of the free energy | covered |
| 3 | Curie–Weiss free entropy | covered |
| 4 | Bayes estimator, `Z2` synchronization | Mathlib `bayesRisk`; spiked Wigner covered |
| 5, 6 | BBP values and overlaps, Gaussian concentration | covered |
| 7 | convexity implies concentration of the magnetization | covered |
| 8–11 | replica method, 1RSB | heuristic in the notes; rigorous RS limits covered |
| 13 | Sudakov–Fernique, `E‖A‖ ≤ √m + √n` | covered by Tau Ceti |
| 13 | Kahane's lemma | covered; new unbounded-Hessian form |
| 14 | Gordon inequality, CGMT | covered |
| 14 | `E σ_min ≥ √m − √n` | new: `GordonEscape.lean` |
| 15, 16 | CGMT analysis of the LASSO, double descent | ridge and ridgeless limits covered |
| 17 | Stieltjes transform, semicircle, Hanson–Wright | covered |
| 18 | Lindeberg principle, universality of the SK free energy | covered |
| 18 | universality of the ground state | new: `ExpectedMaxUniversality.lean` |
| 19 | ISTA and FISTA rates | upstream Tau Ceti; not in the pinned version |
| 20 | belief propagation on trees | covered (`GraphicalModel/PairwiseTree.lean`) |
| 21 | derivation of AMP from BP | heuristic in the notes |
| 22 | AMP state evolution, Bolthausen conditioning | covered |
| 22 | state evolution in compressed sensing | new: `AMPCompressedSensing.lean` (smooth), `…Lipschitz.lean` |
| 22 | state evolution of the lasso iteration (soft thresholding) | new: `AMPCompressedSensingSoftThreshold.lean` |
| 24 | TAP theorem, random features asymptotics | research theorems, not formalized (below) |

## To do: duplicates and generalizations (ahead of new source material)

1. [x] Slepian's lemma (`integral_comp_le_of_covariance_le`) assumed equal variances. It is now a
   corollary of `integral_comp_le_of_sum_covariance_mul_nonneg` (Kahane).
2. [x] Ground state universality, stated for an arbitrary finite configuration space rather than SK.
3. [x] `E σ_min(G) ≥ √m − √n` from `TauCeti.Probability.gordon_integral`, over Tau Ceti's sphere
   nets and its monotonicity of `√k − E‖g_k‖`. The operator norm proof could not be shared: it
   uses Sudakov–Fernique and `private` lemmas.
6. [x] Generalize (3) from the whole sphere to any compact set of unit vectors: Gordon's escape
   through a mesh, with Tau Ceti's `Set.gaussianWidth`. The restriction lemma it needs is now public
   (`measurePreserving_stdGaussian_comp_of_injective`).
7. [ ] Upstream to Tau Ceti: `GordonEscape.lean` and `StandardVector/Restrict.lean`.
8. [x] The fixed point theorem of (Lecture 12) holds for a signal in any space with a continuous
   real scalar action and any bounded continuous `ρ` increasing along rays (group lasso and
   matrix-valued AMP have this shape).
9. [ ] Upstream to Tau Ceti: evenness, derivative and monotonicity of `softThresholdRisk`.
10. [x] The rectangular AMP theorems let a denoiser read the signal entry of its coordinate
    (`IsAmpSideDenoiser`); the former statements are the case where it does not.
11. [x] Denoisers which are only Lipschitz, soft thresholding included: smoothing and stability of
    the iteration (`AMPCompressedSensing{Stability,Lipschitz,SoftThreshold}.lean`).
12. [ ] Unbounded signal and noise with finite second moment (truncate, then use
    `norm_csAmp_succ_sub_le` with perturbed data; the stability lemmas assume equal `y`).
13. [x] Kept: the clamp `max (-|R|) (min |R| s)` is the value of `Set.projIcc (-|R|) |R|`; using
    the Mathlib function would add an order proof at each occurrence and a coercion.
14. [ ] Upstream to Tau Ceti: `softThreshold_eq_max_sub_max` and `lipschitzWith_softThreshold`.
15. [x] The Lipschitz theorem asks only that `τ_s > 0` for `s < t`, not that the noise is nonzero.
16. [x] The private norm helpers of the stability file now use `PiLp.lipschitzWith_toLp_comp` and
    `PiLp.norm_le_norm_of_forall_norm_le`.
17. [ ] The stability lemmas for `csAmp` use the `ℓ²` norm of real vectors; matrix-valued AMP needs
    `PiLp 2` of a normed space per coordinate (no caller).
18. [ ] `isLassoSolution_iff_eq_softThreshold_of_residual` has `Fin n` rows because
    `TauCeti.IsLassoSolution` does; generalize upstream first.
19. [ ] The proximal form `Lasso.isLassoMinimizer_iff_eq_softThreshold` (quadratic form `M`) and
    Tau Ceti's lasso are two conventions for the same problem; a bridge lemma would let the
    fixed point theorem follow from either (no caller).
4. [ ] Lecture 19: the pinned Tau Ceti (`main-2026-12-23`) has `TauCeti.fista_rate_of_descent`
   and `TauCeti.apply_prox_add_le`; `main-2026-12-24` adds `TauCeti.proxGradient_rate` and
   `ConvexOn.fista_rate`. Cite them after the bump; do not reprove them in LML.
5. [ ] Upstream to Tau Ceti: the Kahane form in (1) contains
   `integral_le_integral_multivariateGaussian_of_sum_nonneg` as the bounded-Hessian case.
20. [x] Calibration of the lasso threshold. New general lemmas:
    `continuousOn_of_strictAntiOn_apply_eq` (`ParametricRoot.lean`) and
    `integral_sq_softThreshold_mul_add_mul_sub`. Kept on `ℝ`: the signal, which is a coordinate
    of the unknown vector; kept Gaussian: the noise, which enters through Mills' inequality.
21. [x] Lasso stability (`LassoStability.lean`). Kept: coordinates `EuclideanSpace ℝ ι`, because the
    `ℓ¹` norm needs them; the codomain is any real inner product space. Reuses Tau Ceti's
    `restrictedLpNorm_compl_le` and `exists_card_eq_and_forall_abs_le`.
22. [x] Increment inequality for Lipschitz functions (`GaussianPoincare.lean`). The `C²`, bounded
    estimate `abs_integral_comp_mul_comp_sub_le_mul_integral_deriv_sq` follows from a different
    argument and also bounds the covariance for general equal variance pairs.
23. [ ] Derive the latter estimate for Lipschitz `f` from `integral_sq_comp_add_sub_comp_sub_le`
    and drop its `C²` and boundedness hypotheses if its callers allow.
24. [x] Duplicate search: a private Gaussian linear combination law repeated
    `map_mul_add_mul_prod_gaussianReal` (removed); the measurability of
    `x ↦ P(θ < |f x + g Z|)` is now `measurable_measureReal_lt_abs_add`.
25. [ ] `integral_sq_comp_add_sub_comp_sub_le` uses only that `V` is symmetric and satisfies a
    Poincaré inequality, and that `aU + bv` avoids the non-differentiability set: state it for such
    laws (Tau Ceti `PoincareInequality`) and Hilbert valued `f`. Kept Gaussian: no other caller.
26. [ ] `norm_le_of_lasso_objective_le` uses of the `ℓ¹` norm only its subgradient gap off the
    saturated coordinates and Stechkin's bound: group and nuclear norm versions would share it.
27. [ ] `SoftThresholdCalibration.lean` repeats dominated convergence with a locally bounded
    dominating function; a parameter continuity lemma with `∀ᶠ` bounds would shorten it.
28. [x] Several times for Lipschitz denoisers (`tendsto_measureReal_csAmp_joint_of_approximation`).
    Bounded signal and noise remain: the change of variables uses a common bound for the side
    information of `rectAmpField`.
30. [x] Duplicate search: a reindexing lemma for `multivariateGaussian` and negation invariance
    are Tau Ceti's `map_comp_multivariateGaussian` and `IsGaussian.map_neg_eq_self`; the copies
    were deleted.
31. [x] Negation invariance of centered multivariate and standard Gaussian vectors is now two
    instances in `PiNeg.lean`; callers use Mathlib's `Measure.map_neg_eq_self` and
    `Measure.measurePreserving_neg`. `stdGaussian_map_neg` is removed. Upstream candidate.
33. [x] `csStateCovariance_self`, `posSemidef_of_csStateCovariance` asked for smooth denoisers;
    they now ask only for Lipschitz ones.
32. [ ] `tendsto_csStateCovariance_approx` and the private `tendsto_integral_field` of
    `AMPCompressedSensingLipschitz.lean` both pass to the limit in a Gaussian integral. Derive the
    second from `tendsto_integral_prod_multivariateGaussian`.
29. [ ] The local notations `𝐜`, `𝐟`, `𝐟'`, `𝐠` of `AMPCompressedSensingChain.lean` are written out
    in `AMPCompressedSensing.lean`. State the chain lemmas through hypotheses on the denoisers so
    that neither form is needed.

## Kept specific, and why

* `abs_integral_max_sum_mul_sub_gaussian_le` takes a finite configuration space: the sandwich
  between `max` and log-sum-exp costs `log |S|`, which has no analogue for an infinite space
  without a covering argument (no caller).
* The escape theorem takes `K` compact: the net argument needs total boundedness, and the minimum
  over a general bounded `K` equals the one over its closure (no caller).
* `measurePreserving_stdGaussian_shcherbinaTirozziDisorder` and its cavity analogue are not derived
  from the restriction lemma: their targets are products of product measures, not `stdGaussian`.
* The state evolution equation needs `σ > 0`: without noise `τ = 0` also solves it.
* Kahane's lemma is stated on `κ → ℝ`, matching `hasDerivAt_integral_comp_trig`.

## Not formalized, with reasons

* **Replica method and RSB heuristics** (Lectures 8–12): the computations exchange limits and take
  the number of replicas to zero; there is no statement to prove. The rigorous replica symmetric
  limits in the library are linked in the blueprint.
* **Derivation of AMP from belief propagation** (Lecture 21): a heuristic expansion. The rigorous
  object is state evolution (Lecture 22), which is covered.
* **Bayati–Montanari LASSO risk** (Lectures 1, 12, 19): state evolution of the lasso iteration
  (`tendsto_measureReal_csAmp_softThreshold`) and the fact that its fixed points solve the lasso
  (`isLassoSolution_iff_eq_softThreshold_of_residual`) are done, and so is the deterministic
  stability step (`norm_le_of_lasso_objective_le`, a sharper form of Lemma 3.1). Missing for the
  convergence of the iterates to the minimizer: the lower bound on Gaussian matrices restricted to
  the nearly saturated coordinates (their Lemmas 3.2–3.4) and `‖x^{t+1} − x^t‖ → 0`. For the
  latter the deterministic contraction is done (`softThreshold_stateEvolution_increment_contraction`);
  the state evolution of the iterates at several times is done for smooth denoisers
  (`tendsto_measureReal_csAmp_joint`, `tendsto_measureReal_csAmp_increment`; Bayati–Montanari
  Theorem 4.2) and for the soft threshold (`tendsto_measureReal_csAmp_joint_softThreshold`,
  `tendsto_measureReal_csAmp_increment_softThreshold`). `‖x^{t+1} − x^t‖ → 0` is done for
  convergent thresholds and variances (`tendsto_integral_softThreshold_increment`,
  `eventually_tendsto_measureReal_csAmp_increment`; their Lemma 4.3), without their Lemma C.1 or
  the Jacobian argument. `τ_t² → τ*²` for `θ_t = a τ_t` is done from the monotonicity of the state evolution map
  (`monotoneOn_mul_softThresholdRisk_inv_sqrt`, `tendsto_csStateEvolution_softThreshold`;
  their Proposition 1.3 without concavity), so the calibrated iteration stops moving
  (`eventually_tendsto_measureReal_csAmp_increment_of_calibration`). Left there: the exponential
  rate. Possible
  next project; the alternative route is the
  CGMT argument of Lecture 15, using `StandardGaussianOperator.lean`. The calibration of the
  threshold `α` to the penalty `λ` (second equation of Lecture 12) is done
  (`exists_softThreshold_stateEvolution_calibration`); uniqueness of `α` follows in the source from
  the risk limit, so it waits for it.
* Sparse regime of the lasso risk: stability now follows from restricted isometry
  (`norm_le_of_lasso_objective_le_of_hasRIP`, with Tau Ceti's `rip_of_subgaussian`). Still needed:
  the limit of the fraction of nearly saturated coordinates from state evolution, and the assembly
  in probability (the operator norm tail is `measureReal_l2_opNorm_gaussian_gt_le`). Done: the
  deterministic bridge `norm_sub_le_of_amp_of_lasso_minimizer` from successive increments to the
  distance to a lasso solution, for any matrix.
* Lecture 24, done: TAP and mean field stationarity (`forall_hasDerivAt_spinFreeEnergy_iff`), the
  linear pencil (`Matrix.hasDerivAt_deriv_log_det_fromBlocks`); the Pastur equation is Tau Ceti's.
  Kept: `J` symmetric (otherwise `(J + Jᵀ)/2`), the pencil over `ℝ` (Jacobi's formula holds over any
  normed field; only `log` is real).
* **Fan–Mei–Montanari TAP theorem** (Lecture 24): a Kac–Rice complexity computation. Tau Ceti has
  only the Kac–Rice upper bound.
* **Mei–Montanari random features asymptotics** (Lecture 24): a linear pencil analysis; the
  ridgeless limit that is available is `tendsto_randomFeatures_ridgeless`.

## Errata found

* Lecture 24 (random features), linear pencil slide: the lower left block must be `−Zᵀ`, not `Zᵀ`.
* Lecture 24 (TAP), mean field slide: the free energy omits `−(λ/2) Σ Y_ii (1 − m_i²)`.

* Bayati–Montanari (LASSO risk), Proposition 1.4: `λ(α) → −∞` at the left end holds only for
  `δ < 1`; for `δ ≥ 1` the limit is `0`. Minor: every `λ > 0` is still attained.
* Lecture 9, solution text: states `λ < 1` where `λ > 1` is meant.
