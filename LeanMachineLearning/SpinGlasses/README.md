# SpinGlasses: directory layout

The directory is organized by topic. The original topic split preserved Lean namespaces
(`SpinGlasses`) and declaration names; only module paths changed
(for example `LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityFreeEnergy`).
The later vector-spin review also replaced numbered and unclear declaration names with
descriptive names; its current names and milestones are in the vector-spin formalization plan.
A new file goes in the directory of the topic it treats, and must be added to
`LeanMachineLearning.lean` (run `lake exe mk_all`).

Blueprint chapters: `blueprint/src/chapters/spinglasses.tex` (Panchenko) and
`blueprint/src/chapters/spinglasses_talagrand.tex` (Talagrand, *Spin Glasses*, Vol. I, Chapter 1) and
`blueprint/src/chapters/spinglasses_talagrand_perceptron.tex` (Talagrand, Sections 2.1-2.3).

## Shared tools

* `Basic.lean`: configurations, overlaps.

The other shared tools do not mention a spin-glass model, so they are in `ForMathlib/Probability/`:

* `Distributions/Gaussian/Interpolation/`: Gaussian interpolation for the log-partition function and
  for smooth functions of a Gaussian vector.
* `Gibbs/Gaussian/`: Gaussian integration by parts for finite and countable Gibbs measures, and
  derivatives of replica averages along a Gaussian interpolation.
* `Gibbs/`: finite Gibbs measures (`FiniteGibbsMeasure.lean`), nested averages, replica marginals,
  the cavity identities for one added spin.
* `Moments/GaussianLogSumExpConcentration.lean` and `Moments/GaussianLogIntegralExpConcentration.lean`:
  concentration of log-partition functions.

## `Panchenko/` (blueprint chapter `chap:sg`)

* `Foundations/`: SK Hamiltonian, free energy, mixed `p`-spin models, zero-temperature limit,
  Guerra-Toninelli theorem, concentration of the free energy.
* `AizenmanSimsStarr/`: the Aizenman-Sims-Starr scheme and Gram-matrix approximation.
* `AsymptoticGibbs/`: overlap exchangeability and the asymptotic Gibbs measure.
* `PoissonDirichlet/`: the Poisson-Dirichlet process: Gibbs averages with Gaussian marks (Lemma 2.3),
  the Ghirlanda-Guerra identities (Theorem 2.7, the case of depth one of the cascade) and
  `Uniqueness/` (characterization by those identities, Theorem 2.8).
* `RuelleCascade/`: Ruelle probability cascades given by their laws (`cascadeLaw`, `labelLaw`), the
  Parisi recursion, the Bolthausen-Sznitman invariance, the Ghirlanda-Guerra identities and the
  coalescent.
* `ParisiFormula/` (Chapter 3): the Ghirlanda-Guerra perturbation, the positivity principle, the
  Parisi functional, Guerra's bound, the Parisi formula, generic models and universality in the
  disorder.

The results of the book that do not mention a spin-glass model are in `ForMathlib/Probability/`:

* `Exchangeable/`: de Finetti's theorem, the Aldous-Hoover representations (`AldousHoover/`) and the
  Dovbysh-Sudakov representation (`DovbyshSudakov/`).
* `PointProcess/Poisson/` and `PointProcess/PoissonDirichlet/`: Poisson processes and the
  Poisson-Dirichlet process.
* `Distributions/Gaussian/GramApproximation/`: the approximation theorem for Gram matrices
  (Theorem 1.3).

## `Talagrand/` (blueprint chapter `chap:sg-talagrand`, high-temperature SK model)

* `SKModel/`: the shared SK layer used by every section: the coupling index set `FinPairs`, the
  energy `skGibbsEnergy`, the notation macros (`skReplicaAverage%`, `skEnergy%`, cavity-path
  macros), the calculus of replica averages, site symmetry, the matrix/pair Hamiltonian bridge,
  and the replica-symmetric fixed point `q` (existence, bounds, uniqueness, Lemma 1.9.3).
* `DecoupledSystems/`: decoupled systems and first moments.
* `GuerraReplicaSymmetric/`: Guerra's smart path and the replica-symmetric bound (the
  Latala-Guerra lemma is `ForMathlib/Probability/Distributions/Gaussian/Hyperbolic/LatalaGuerra.lean`).
* `OverlapConcentration/`: Latala's overlap concentration and the Aizenman-Lebowitz-Ruelle
  formula; `FreeEnergyCLT/` holds the central limit theorem for the free energy.
* `SpinDecorrelation/`: spin decorrelation, asymptotic product measures, random projections.
* `CavityMethod/`: the cavity method and the overlap contraction estimates.
* `GaussianFluctuation/`: the Gaussian fluctuation principle, local magnetizations, TAP equations.
* `OverlapSecondMoments/`: second moments of overlaps, the `T`-basis and the Almeida-Thouless line.
* `BeyondATLine/`: instability beyond the AT line, coupled replicas, non-differentiability.
* `OverlapCLT/`: the central limit theorem for the overlaps: `HigherOrderCavity/`, `Contractions/`,
  `GibbsMoments/`, and the three inductions `Pair/`, `Single/`, `Global/`.
* `VectorSpins/`: the SK model with bounded vector spins and an arbitrary probability spin law.
  `Geometry.lean` gives coordinate and overlap estimates; `Model/` contains the energy, Gaussian
  fields, disorder and replica averages; `Cavity/` contains interpolation and overlap concentration;
  `FixedPoint/` contains the matrix fixed-point equations and their solution; `FreeEnergy/` contains
  log-partition derivatives, replica-symmetric pressure and the thermodynamic limit.
  Module and declaration names describe the mathematics; book theorem numbers belong in comments.
* `Perceptron/` (blueprint chapter `chap:sg-talagrand-perceptron`, Talagrand Sections 2.1-2.3): the Gaussian
  binary perceptron. `GaussianFields.lean` gives the laws of the constraint fields of fixed spins and
  `FirstMoment.lean` the expected number of feasible configurations and the emptiness bound for
  `M / N → α > 1`; `ExponentialPenalty.lean` the fixed-size limit of exponential penalties, and
  `BoundedPotential.lean` finite-size energy, pressure and derivative-product bounds, and
  `RandomNormals.lean` the invariance of the feasible spins under normalizing the Gaussian normals
  (the uniform-direction law itself is `ForMathlib/Probability/Distributions/Gaussian/StandardVector/StdGaussianDirection.lean`).
  `GaussianFieldSplit.lean` transfers the fixed-spin laws to old and last coordinates without
  repeating Gaussian moment calculations. `GibbsAverages.lean` supplies integrability and bounds
  for disorder-dependent replica observables.
  `AuxiliaryMarginal.lean` integrates the auxiliary Gaussian coordinates of the smart path, reusing
  `ForMathlib/MeasureTheory/Integral/Tilted/ProductTiltedMarginal.lean`. `SmartPathDecoupling.lean` proves
  both zero-endpoint factorization identities. `SmartPathFields.lean` gives the constant-variance
  prior law; `SmartPathBounds.lean` gives measurable probability Gibbs laws and bounded-average
  integrability from an upper-bounded potential, and `SmartPathEndpoints.lean` recovers the original
  Gibbs law at one. `SmartPathDifferentiation.lean` proves the pointwise field/energy derivatives
  and their Gaussian envelope. `SmartPathGibbsDerivative.lean` differentiates the fixed-disorder
  replica average, with one fresh replica. `SmartPathDisorderDerivative.lean` passes that
  derivative through the shared-disorder expectation, using the generic
  `ForMathlib/MeasureTheory/Integral/Tilted/ExpectedTilted.lean`. `SmartPathModel.lean` defines the named
  objects with equation lemmas, `SmartPathIBP.lean` and `SmartPathAssembly.lean` prove the three-term
  expansion and the Gaussian integration-by-parts cancellation (Proposition 2.2.3), and
  `SmartPathExchangeable.lean` and `SmartPathNoAux.lean` the constraint-symmetric form and the
  path without auxiliary spins (Exercise 2.2.4). The Gaussian-row corollaries derive the row
  symmetry directly from the product law.
  Section 2.3 (the cavity in `M`): `ConstraintCavityDecomposition.lean` removes the last constraint
  and proves the ratio identity (2.32); `ConstraintCavityPath.lean` is the interpolating system
  (2.35) and its `v = 1` endpoint; `ConstraintCavityEndpoint.lean` is Lemma 2.3.1 (the `v = 0`
  endpoint), using the replica factorizations of
  `ForMathlib/Probability/Gibbs/ReplicaProdFactorization.lean`; `ConstraintCavityCovariance.lean`
  gives the covariance relations (2.50)-(2.51) and the overlap `R^t` as dot products of
  coefficient vectors. `ConstraintCavityRotationDerivative.lean` and
  `ConstraintCavityOverlapBound.lean` give the disorder-averaged angle derivative and its four-group
  Hölder bounds in split cavity coordinates, allowing observables of the old disorder and old
  auxiliary coordinates. `ConstraintCavityInterpolationBound.lean` converts these to Talagrand's
  `v = cos² s` coordinate to prove Lemma 2.3.2 (Eq. (2.40)). `ConstraintCavityTimeCovariance.lean`
  proves the full Gaussian time covariances (2.60) and Exercise 2.3.3 (one-step Stein formula and
  recovery of term I of (2.23)) for a general field energy. `ConstraintCavityComparison.lean` proves Lemma 2.3.4 (Eq. (2.61))
  and Proposition 2.3.5 (Eq. (2.62)), and `SmartPathCavityBound.lean` proves Proposition 2.3.6
  (Eq. (2.66)) and Lemma 2.3.7 (Eq. (2.67)).
