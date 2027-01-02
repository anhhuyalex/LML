# The 2D and 3D Ising solutions in LML

Target: re-create in LML (a) Onsager's formula for the square lattice and (b) the zero-temperature
field series for the cubic lattice of arXiv 2612.02396 / 2612.31314. Companion survey:
`docs/Atlas_3D_Ising_reuse_plan.md` (its Tau Ceti roadmap to-dos are out of scope here).

## Sources and attribution

- **3D repository**: <https://github.com/DavetheSlayer/3d-ising-formalization-evidence> at commit
  `3c6e9293e33e4cb5f704ebbdc4cbae9515d0adb4`, Lean 4.37.0-rc1. It has no licence file; reuse rests
  on its authors' agreement (22 December 2026). Every adapted declaration says
  "Adapted from <URL> at commit <sha>, file `<path>` (`<declaration>`)".
- **Atlas** <https://github.com/facebookresearch/atlas-lean> (Apache 2.0): a second proof of the
  equal-coupling case, `Atlas/TheoryOfProbability/code/IsingModel`. Not needed so far.

## Conventions

Tau Ceti's: spins `s : V → ℤˣ`, couplings `J : Sym2 V → ℝ`, `H = -∑ J s s`, weight `exp (-H)`, so
`J ≥ 0` is ferromagnetic (`TauCeti.LatticeFieldTheory.partitionFunction J ρ`). The source uses
finite sets of minus spins (`spin S x`); translate at the boundary and keep no second convention.
Tau Ceti's partition function is `2^{-|V|}` times the sum over configurations
(`toReal_partitionFunction_rademacherMeasure`).

## Stage 0: the pressure exists (done)

`ForMathlib/Analysis/NearlyAdditive.lean` and
`ForMathlib/Probability/LatticeFieldTheory/PressureLimit.lean`. This replaces the source's
`p2N_psi_tendsto`, which goes through Lee–Yang zeros and series (about 4,900 lines outside the
`Planar` folder), and is more general: any dimension, any absolutely summable couplings of either
sign, any finite single-site measure of bounded support (so also an external field). Finite first
moment was assumed at first; it is removed by truncating the range.

## Stage 1: Onsager's formula for `K₁, K₂ ≥ 0`

Source: `3d-ising-lean/Ising/PaperII/Planar` (16 files, 4,605 lines), theorem `p2U_onsager`.
Port order, one commit per step, each step reusing the library where it can.

   Steps 1 and 2 are now covered for arbitrary layers by
   `ProbabilityTheory.sum_prod_exp_layered_eq` and `diagonal_exp_mul_walshMatrix`
   (`ForMathlib/Probability/Moments/SignSum/WalshTransfer.lean`), replacing `p2U_cyl_amp`.
1. Cylinder partition function and its transfer matrix (`Onsager/Definitions`, `Cyl`, `CylFree`).
   Generalise: a transfer-matrix trace/entry formula for any nearest-neighbour row system on a
   finite row-state type; compare `TauCeti/Analysis/Matrix/Z2Transfer`.
   Done: the generic identity `Matrix.sum_mul_prod_mul_eq_dotProduct_pow_mulVec`
   (`ForMathlib/LinearAlgebra/Matrix/TransferMatrix.lean`). Next: the square cylinder with row states
   `Fin n → ℤˣ`, compared with the free box by `abs_log_partitionFunction_sub_le` (error
   `|K₁| (m+1)`, replacing the source's `p2U_cyl_free`).
   Traced on 25 December: only 2,188 of the 4,605 lines are used by `p2U_onsager`
   (`Derivatives` and most of `Clifford`, `SpinOperators`, `Strip` are not).
2. Done: the fermion layer is `ForMathlib/LinearAlgebra/Matrix/JordanWigner.lean` (any finite
   ordered set of modes, any commutative ring), written anew in place of the source's `cubAU_*`
   operators. Remaining: spin flips `X_j` in these terms, and the Walsh-character form of the row
   transfer matrix.
   The source layer it replaces: spin and Majorana operators on `Finset (Fin n)` (`TransferMatrices/*`). Check first against
   Tau Ceti `Algebra/TemperleyLieb/EvenClifford` and Mathlib `CliffordAlgebra`.
Done for step 3: `FermionPair.hamiltonian_smul` (`ForMathlib/Algebra/FermionPair.lean`), the action
of one pair Hamiltonian, for abstract modes; the momentum modes and the sum of the bonds as a sum of
pair Hamiltonians (`LinearAlgebra/AntiperiodicMomenta.lean`, `Matrix/FermionRow.lean`); product
states of pairs, the number-operator weight and the vacuum component (`Matrix/FermionPairState.lean`).
Step 3 is done: `Ising.sum_exp_cylinder_eq_prod`
(`Probability/LatticeFieldTheory/IsingCylinder.lean`) is the exact product formula for every size and
all real couplings (the source assumes `0 ≤ K₁, K₂` further on, for the limits). Kept specific and
why: the two-layer-row geometry (periodic rows of even length `q + q`, uniform `K₁`, `K₂`), since the
momentum decomposition needs translation invariance in the row. Of step 4, the limit in the number
of rows is done (`Ising.tendsto_log_sum_exp_cylinder_div`, all real couplings, with the generic
`Matrix.PosSemidef.tendsto_log_pow_apply_div`). Left: the limit in the row length, the comparison
with the free box, and the angular integral.

3. Free-fermion factorisation over momenta (`Onsager/Fermi*`, `CylAmp`). Check against Tau Ceti
   `LinearAlgebra/Matrix/Pfaffian`.
4. Limits and the angular integral (`Onsager/Analysis`, `Main`). Use Stage 0 for the box limit.
5. Statement: `lim (1/|Λ|) log ∑_s exp (-H) = log 2 + (1/8π²) ∬ log A`.

**Stage 1 is done (2026-12-26), for couplings of either sign.**
`Ising.tendsto_log_partitionFunction_square_div`
(`ForMathlib/Probability/LatticeFieldTheory/IsingOnsager.lean`) gives the pressure of free boxes with
Rademacher spins, `(1/8π²)∫∫ log(cosh 2K₀ cosh 2K₁ − sinh 2K₁ cos θ − sinh 2K₀ cos φ)`.
The boundary comparison is needed only for even row lengths, because the existence of the pressure
identifies the limit from a subsequence of box shapes.

## Stage 2: the cubic-lattice field series

Source: `PaperII/Results/Pressure/FieldSeriesAndRemainder.lean`, `pressure_in_magnetic_field`
(closure about 1,500 files and 366,000 lines). Before porting, trace which declarations the theorem
really uses (as was done for Stage 1, where the file closure of 298,000 lines shrank to the planar
folder plus one limit theorem). Stage 0 already covers existence of the pressure in a field.

## β_c = random-cluster critical point (q = 2, d ≥ 2)

- [x] Edwards-Sokal for any finite family of bonds and any number of colours
  (`RandomCluster/EdwardsSokal.lean`).
- [x] Ghost vertex: magnetization = connection probability (`RandomCluster/Ising.lean`).
- [x] `β_c = -log (1 - p_c) / 2` with `θ(p)` the limit of the box connection probabilities
  (`LatticeFieldTheory/IsingRandomCluster.lean`).
- [x] FKG and monotonicity in the bond weights for `q ≥ 1` (`RandomCluster/FKG.lean`).
- [x] Infinite volume: the wired measure as the plus state percolated, and `θ(p)` = probability that
  the origin lies in an infinite cluster (`LatticeFieldTheory/IsingRandomClusterInfinite.lean`;
  Grimmett, Proposition 5.11, for `q = 2`). The Atlas states `p_c` this way.
- [ ] Comparison of volumes and the limit are for `ℤ^d` and `q = 2` in the limit. The comparison
  `wiredMean_inter_wiredBonds_le` already holds for every `q ≥ 1`; the existence of the wired limit
  for general `q ≥ 1` follows from it and is not stated (no caller).
- [ ] Potts: `β_c` for `q` colours needs the wired random-cluster limit without spins (no caller).

## Random cluster: duplicates and generalisations

Searches (Octo on LML and Mathlib, LeanExplore on Tau Ceti and Mathlib):

- [ ] Tau Ceti `Finset.bernoulliPi` / `bernoulliPi_real_setOf` gives the finite marginals of the coins.
  It would replace `coins_real_filter_eq` and `integral_coins_filter` if the coupling
  `RandomCluster.sum_weight_mul` were stated as "toss all coins, keep the open bonds with equal ends".
- [x] `wiredBonds_eq_union` repeated the private bond splitting of `IsingPlusBoundary.lean`. Done 29 December:
  `wiredBonds` is defined there, and `sum_mul_add_sum_wiredBonds_eq_isingEnergy` serves both the plus boundary
  Hamiltonian and the random-cluster model.
- [ ] `card_clusters_add_le` also follows from the rank of Tau Ceti's graphic matroid
  (`eRk_add_numComponents`) and Mathlib's `card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix`
  gives the dimension count; our statement is for bond families with loops and parallel bonds. Kept.
- [ ] The wired volumes use only the neighbours in `latticeGraph d`; any locally finite graph would
  do. Kept on `ℤ^d`: Tau Ceti's Gibbs measures are stated there.
- [x] The cluster weight of the wired volumes is a parameter `q` (monotonicity in the volume for
  `q ≥ 1`); only the Ising identities need `q = 2`.

## To do: duplicates and generalisations

Paper I (arXiv 2612.02396). Theorem 3.1: the formal statement with `u ∂_u` and with `∂_u` is proved on
`ℤ × ℤ^d` for every `d ≥ 2` (`IsingTransverseSeries.lean`). Octo (LML, Mathlib) and LeanExplore (Tau Ceti,
Mathlib) show no earlier criterion for differential transcendence. Still open:

- [x] Theorem 3.1 with the ordinary derivative `∂_u`
  (`PowerSeries.aeval_iterate_derivative_self_ne_zero_of_natDegree_growth`).
- [ ] Algebraic independence form of the transverse theorem, through `PowerSeries.Transpose`.
- [x] The support bounds of Theorem 3.1: no terms below `u ^ d`, degree in `q` at most `(b / d) ^ (d / (d - 1))`.
- [x] The extremal coefficients of Theorem 3.1 for `d = 2`, through `ZMod.card_filter_card_eq_sq_div_four`
  (`ForMathlib/Data/ZMod/Perimeter.lean`). With this the formal part of Theorem 3.1 is complete.
- [ ] Extremal coefficients for `d ≥ 3` (expected `choose d r` for `⌊·⌋`-cuboids): needs the equality case of
  Loomis–Whitney on the torus. Not in the source, no caller.
- [x] Corollaries 3.2 and 3.3 (29 December): `Ising.exists_differentiallyTranscendental_log_box_transverse`, for
  `F`, `(u d/du)^k F` and any `G' = G F'`, at every `q = y` transcendental over `ℚ` (`y = q` in `ℂ(q)` is Corollary
  3.2). Generalised on the way: `PowerSeries.algebraicIndependent_iterate_derivative_of_isAlgebraic_derivative` (from `F`
  to any `H` with `F'` algebraic over derivatives of `H`; the subtraction lemma
  `algebraicIndependent_iterate_derivative_sub` is now a case of it). Kept: the source's full partition function carries the factor `q^(-1/4) u^(-1/2)`,
  which is not a power series in `u`, so only the partition function per site `exp F` is stated. The route of
  Theorem 3.1 (contour gas) was:
  - [x] zero-free polydisc for hard-core polymer gases (`SimpleGraph.sum_prod_isIndepSet_ne_zero`, Dobrushin);
  - [x] the gas of connected even sets for any system of parity checks, with a zero-free polydisc uniform in the
    volume (`ParityCheckGas.lean`, `Finset.norm_sum_prod_even_bounds`; radius `1 / (16 (Δ + 1)²)`, not optimised).
    Kept: finitely many points (the statements concern one finite volume);
  - [x] the plus-boundary partition function of a box as that gas, and Dobrushin's condition for small
    `exp (-2 β J)`, bond dependent (`SimpleGraph.sum_prod_edgeBoundary_eq_sum_even` and
    `norm_sum_prod_edgeBoundary_bounds` for any connected graph with cycle checks;
    `TauCeti.norm_sum_prod_boundary_bounds` for boxes, `d ≥ 2`). This is zero field (`u = 1`) only;
  - [x] analytic logarithm of each box, vanishing at zero, with `|Re ℓ| ≤ 8 t |E|`, for any classes of bonds
    (`TauCeti.exists_analytic_log_sum_prod_boundary`). `q`, `u` are the two couplings, not a field (an earlier
    entry here was wrong), and are covered in the variables `exp (-2 K)`;
  - [x] the variables `q = exp (-4 Kx)`, `u`, on a polydisc containing that of radius `exp (-24)`
    (`TauCeti.exists_analytic_log_sum_prod_boundary_sq`). Item 1 of the source's analytic statement is done,
    except that it is not yet stated that the logarithm has the formal series as its Taylor expansion;
  - [x] convergence per site, locally uniform on the whole polydisc
    (`TauCeti.exists_tendstoLocallyUniformlyOn_log_sum_prod_boundary`, `d ≥ 2`, any translation invariant classes of
    bonds): Vitali in several variables, Borel-Carathéodory along complex lines, gluing of boxes at real weights;
  - [x] physical pressure with plus boundary
    (`TauCeti.exists_analyticOnNhd_tendsto_log_sum_exp_boundary_div`), for any translation invariant classes of bonds;
  - [x] identification with the formal series (`TauCeti.exists_hasSum_formal_log_sum_prod_boundary`, with
    `ForMathlib/Analysis/Complex/PolydiscTaylor.lean` on Tau Ceti's `mvTaylorCoeff`). The source's series is the
    coefficientwise limit over the plus boundary cubes, so no periodic lattice is needed;
  - [x] item 4 of the source's analytic statement (no algebraic differential equation in `u`), 29 December:
    `Ising.exists_tendsto_coeff_log_box_transverse` (`IsingTransversePressure.lean`), for `ℤ^(r+1)` with `r ≥ 2`. It
    is about the same coefficient sequence as `TauCeti.exists_hasSum_formal_log_sum_prod_boundary`, so the analytic
    function of items 1 to 3 has these Taylor coefficients. Theorem 3.1 is complete. Kept: two classes of bonds, the
    first direction and the rest (the source's anisotropy).
    Generalised on the way: `MvPowerSeries.coeff_log_subst_sum_sub_one` (logarithm of any sum over subsets from its
    grading by size), `Polynomial.tendsto_coeff_of_tendsto_eval_of_infinite`,
    `TauCeti.sum_edgeFinset_cube_eq_sum_bonds` (no invariance of the summand), `Ising.injOn_box_periodic` (one proof
    in place of three). Left: `Ising.tendsto_coeff_logDeriv_box_div` is for nearest-neighbour bonds in the unit
    directions; a finite-range version needs `cut_image` for general generators.

After `IsingTransversePressure.lean` (Octo on LML and Mathlib, LeanExplore on Tau Ceti and Mathlib): no copy of the
new general lemmas. To do:
- [ ] `sum_boundary_config` (private): configurations with a fixed boundary value are subsets of the interior. State it
  for any finite type `α` and set of pinned sites, from `Fintype.sum_pi_bool` (`BoolPi.lean`), with no box or lattice.
- [ ] `prod_edgeFinset_box` and `card_bonds_box` (private) are for plus boundary boxes with two classes of bonds. The
  product identity holds for any finite set of reversed spins inside a region whose bonds all lie in the region, in
  any graph with a translation structure. No second caller.
- [ ] `exists_tendsto_coeff_log_box_transverse` uses two classes (first direction against the rest). Any translation
  invariant classes give convergence of the box coefficients; only differential transcendence needs the anisotropy.
  Split the convergence from the transcendence when a second anisotropy needs it.
- [ ] `tendsto_coeff_logDeriv_box_div` is for unit-vector bonds. Finite range needs `cut_image` for general generators.

Contour gas and analytic part: duplicates and generalisations (searches of 29 December: Octo on LML and
Mathlib, LeanExplore on Tau Ceti and Mathlib, grep):

- [x] The covering bound in `ParityCheckGas.lean` now uses Tau Ceti's `Finset.sum_biUnion_le`.
- [ ] The notation `∂ f` for the disagreeing edges is repeated in `Peierls.lean`, `EdgeBoundaryConnected.lean` and
  `BoxContours.lean`. One definition with its `mem` lemma would replace the three; Tau Ceti's
  `SimpleGraph.edgeBoundary` is the ordered-pair version for a set of vertices.
- [x] Convergence of `log Z_n / n^d` at nonnegative weights (`BoxPressure.lean`) needs no low temperature, no bound
  on the weights and no `d ≥ 2`: translation invariant weights take `d` values on the bonds.
- [ ] `exists_tendsto_div_pow_of_pow_mul_le` and `exists_tendsto_inv_prod_smul_of_norm_update_add_sub_le` are both
  Fekete lemmas for boxes. A statement for supermultiplicative functions of boxes with unequal sides would cover the
  first; no caller needs it.
Searches after the formal series theorem (Octo on LML and Mathlib, LeanExplore on Tau Ceti and Mathlib): no copy of
the new lemmas found. To do:
- [ ] `TauCeti.LatticeFieldTheory.exists_tendsto_log_partitionFunction_box_div` (`PressureLimit.lean`, free boundary,
  any translation invariant couplings) and `exists_tendsto_log_sum_prod_boundary_div` (plus boundary) are two
  pressure limits. Show they agree and derive one from the other by the surface bound.
- [ ] `Complex.norm_le_of_re_le_on_ball` extends Tau Ceti's one variable Borel-Carathéodory bounds; offer it there.
- [ ] The boxes of `BoxPressure.lean` could be any finite index of translation invariant bonds (finite range
  interactions) in place of nearest neighbours; the gluing argument only uses finite range. No caller.
- [ ] `exists_hasSum_formal_log_sum_prod_boundary` takes `Fin m` classes because Tau Ceti's Taylor expansion is
  stated for `Fin n`; reindex when a caller needs another index type.
- [ ] `exists_tendsto_of_forall_tendsto_pos_real`: the positive reals can be any sets with an accumulation point in
  each coordinate disc, and the radii can differ. Kept: the low temperature limit needs only this form.
- [ ] `tendstoLocallyUniformlyOn_ball_of_norm_le`: state it for any open set. No caller.
- [ ] `pow_sum_prod_edgeBoundary_le`: allow a different graph and boundary for each piece. No caller.
- [ ] `sum_prod_edgeBoundary_eq_sum_even` and the contour bounds: other spin alphabets (Potts). No caller.
- [ ] `sum_add_apply_add_eq_zero` holds in any ring of characteristic two. Private, one caller.
- [ ] The zero-free theorems on cubes: any finite region of `ℤ^d` with connected boundary. No caller.

- [ ] Dobrushin's criterion: soft-core interactions `W ∈ [0, 1]` (the full Theorem 5.1), and countably many
  polymers with `log Z`. No caller yet.
- [ ] Theorems 2.1 and 4.4–4.6 are not formalized. Theorem 4.1 is cited.
- [x] The step from the periodic partition series to the cluster coefficient is now one lemma,
  `Ising.map_coeff_logDeriv_periodic` (any number of directions, coefficient ring and homomorphism to `ℝ`), used by
  `IsingDropletDegree.lean` and `IsingTransverseSeries.lean`.
- [ ] The two polynomial cluster coefficients stay separate: the isotropic one has integer coefficients (from
  `exists_intPolynomial_cluster`), the anisotropic one only rational coefficients (from division by the volume).
  Integer coefficients in the anisotropic case would let the isotropic theorem follow by setting `Kx = Kp`.
- [ ] The transverse theorem with several longitudinal directions, and with the fugacity kept: the slice bound
  should hold on any product of an index set with a graph which has an isoperimetric inequality.

- [x] `two_mul_sum_prod_add_eq_of_dual` (Kramers–Wannier) now follows from the MacWilliams identity with coordinate
  weights (`Submodule.sum_prod_sum_addChar_mul`), a corollary of Tau Ceti's Poisson summation. Tau Ceti's weight
  enumerator identity is the case of equal monomial weights and stays where it is.
- `AlgebraicIndependent.iterate_of_iterate_succ` keeps `[CharZero B]`: in characteristic `p` it fails already for
  `r = 1` (`A = 𝔽_p(x^p)`, `B = 𝔽_p(x, y)`, `D x = y`, `D y = 0`: `x` is algebraic over `A`, `D x` is not).
  `[IsDomain B]` is kept because the proof divides by the derivative of a minimal relation.
- Power method (`Matrix.PosSemidef.tendsto_log_dotProduct_pow_mulVec_div`): now for every vector not
  orthogonal to a top eigenvector. Kept for real matrices: a self-adjoint positive operator on a
  Hilbert space would give the same statement (no second caller, and the Loewner bound would need a
  norm argument in place of the matrix functional calculus).
- `Real.integral_log_sub_mul_cos`: translation invariance should give
  `log (a - b cos θ - c sin θ)` with `b² + c² ≤ a²` (no caller).
- `tendsto_sum_smul_tagged_intervalIntegral`: multidimensional boxes, or Riemann integrable
  integrands, through Mathlib's `BoxIntegral` (no caller). `RiemannSumMonotone` is not a special case:
  it allows discontinuous integrands of bounded variation at left endpoints.
- `commute_mul_mul_of_anticommute`: Mathlib has it only for Clifford generators
  (`CliffordAlgebra.mul_ι_mul_ι_mul_comm_of_isOrtho`); the ring statement is the general one.

- Two Walsh developments: LML `ProbabilityTheory.walsh` on `ι → ℤˣ` (used here) and Tau Ceti
  `walsh` on `ι → ZMod 2` (`Analysis/Fourier/BooleanCube`). Relate them by the sign map, and see which
  LML facts follow from Tau Ceti's.

- `IsingCylinder.lean` has two model-independent private lemmas to move to a general file once a
  second caller exists: `commute_mul_mul_of_anticommute` (products of anticommuting pairs commute;
  any ring) and `map_ofReal_exp` (entrywise coercion commutes with the matrix exponential; extends to
  any continuous ring homomorphism).
- Odd row length `n` in the cylinder formula: the momentum lemmas are stated for `n = q + q`.

- [x] `symmDiff s {a}` as erase-or-insert: now Tau Ceti's `Finset.symmDiff_singleton`
  (`TauCeti/Data/Finset/Basic.lean`); LML's copy was deleted on 2026-12-29.
- [x] Row-link diagonalisation: no new lemma needed, it is
  `Real.sum_prod_units_mul_exp_sum_eq` (`ForMathlib/Algebra/BigOperators/HypercubeProduct.lean`).
- [x] `ProbabilityTheory.walsh_mul_walsh` added to `SignSum/SignCubeChaos.lean`.
- [ ] Tau Ceti has a second Walsh theory on `ι → Bool`
  (`TauCeti/Analysis/Fourier/BooleanCube`, `walshCoeff`). Restate
  `ProbabilityTheory.walshMatrix_transpose_mul_self` through it, or record why the sign-unit
  version is kept (LML's spins are `ι → ℤˣ`).
- [ ] `sum_prod_exp_layered_eq` assumes all layers carry the same weight; layer-dependent weights
  give an ordered product of matrices. No caller yet.
- [ ] `fermionCreation_sub_mul_add_mulVec_single` is stated for consecutive modes `i ⋖ j`. For any
  `i < j` the same bilinear flips `i`, `j` with the sign of the occupied modes between them; no
  caller yet. The closing bond of a periodic row is
  `fermionCreation_sub_mul_add_mulVec_single_of_isBot_of_isTop`.
- [ ] `Matrix.fermionCreation` assumes `Fintype ι`; only the sign needs the modes below `i` to be
  finite, so a locally finite order with a least element would allow infinitely many modes; no caller.

- [ ] Define the algebra map `CliffordAlgebra (cliffordForm (2N)) → Matrix (Finset (Fin N)) _ ℂ`
  sending `TauCeti.TemperleyLieb.creation`/`annihilation` to `Matrix.fermionCreation` and its
  transpose, so that Tau Ceti's quadratic-Hamiltonian results apply to the matrices.
  The Clifford relation it needs is now
  `Matrix.linearCombination_fermionCreation_add_transpose_mul_self`
  (`(c†(u) + c(w))² = u ⬝ᵥ w`), so only `CliffordAlgebra.lift` and the change of basis to
  `cliffordForm` remain. Tau Ceti also has `TauCeti.SpinPolarizationData.cliffordOperator`, the same
  representation on `ExteriorAlgebra`; an isomorphism to the occupation basis would let one transfer
  results, but transfer matrices need explicit entries, so the matrices are kept. No caller yet.

- [ ] `NTK.matrix_exp_smul_mulVec_of_eigenvector` (`Optimization/NTK/Training/GradientFlow/LinearDynamics`)
  duplicates `Matrix.exp_mulVec_of_mulVec_eq_smul` of Tau Ceti; replace it and its callers.
- [x] Plane-wave identities now use `IsPrimitiveRoot.sum_pow_pow_eq` of Tau Ceti instead of two
  hand-written geometric sums.
- [ ] `sum_apply_single_antiperiodic` fixes the twist `e_n = -e_0` and the offset `1`. A general
  twist `e_n = ω e_0` and offset `r` use the same dual-family lemma and would give the periodic
  sector (needed for a torus) and longer-range translation-invariant rows. No caller yet.
- [ ] Rows that are discrete tori of higher dimension (the 3D layers) need plane waves of a finite
  abelian group; compare `IsPrimitiveRoot.sum_prod_pow_mul_inv_pow_eq` of Tau Ceti.
- [ ] `Matrix.mulVec_fermionPairState_of_commute` uses only that the pair factors commute and that
  `H` commutes with the other ones; it could be stated for `Finset.noncommProd` in any ring acting
  on a module. No second caller yet.
- [x] Periodic form of the transfer-matrix identity: it is Tau Ceti `Matrix.trace_list_ofFn_prod`
  (site-dependent matrices). `IsingChain.lean` solves the periodic chain with it.
- [x] Restating the one-dimensional computations of `TauCeti/Analysis/Matrix/Z2Transfer` with
  `Matrix.trace_list_ofFn_prod` is a change to Tau Ceti, not to LML: recorded in
  `TauCeti_improvement_candidates.md`. `IsingChain.lean` does not reuse `z2Transfer`: its matrix has a field.
- [x] Chain: the correlation between any sites `i`, `j` (29 December,
  `Ising.sum_spin_mul_spin_exp_chain_div_sub`).
- [x] Chain: one and two point functions in a field and their limit (1 January 2027,
  `Ising.sum_spin_mul_spin_exp_chain_field_div`), from the spectral projections of the transfer
  matrix and `CompleteOrthogonalIdempotents.sum_smul_pow`. The zero field correlation is now its
  special case.
- [ ] The projections of `IsingChain.lean` are those of any symmetric `2 × 2` matrix; for larger
  symmetric matrices use `Matrix.IsHermitian.spectral_theorem` instead. No second caller yet.
- [x] Chain: the public theorems of `IsingChain.lean` have spins in `ℤˣ`, as the graph Ising model
  (29 December). The `2 × 2` matrix stays indexed by `Fin 2`.
- [ ] Compare `exists_tendsto_inv_prod_smul_of_norm_update_add_sub_le` with the one-dimensional
  lemmas of `ForMathlib/Analysis/Subadditive.lean`; those assume one-sided inequalities and are not
  special cases. A one-sided multidimensional version (superadditive, bounded above) has no caller.
- [ ] Unbounded spins (`φ⁴`): needs superstability estimates in place of `|φ| ≤ R`; no caller yet.
- [ ] Vector-valued spins (`O(n)` models): `TauCeti.LatticeFieldTheory.partitionFunction` is scalar.
- [ ] Boundary conditions: show periodic and fixed boundary conditions give the same pressure from
  `abs_log_partitionFunction_sub_le`. Stage 1 may need the cylinder case.
- [ ] Identify the Curie–Weiss and lattice limits' common interface
  (`TauCeti.CurieWeiss.tendsto_log_partitionFunction_div`).
- [ ] `boxEquiv` and the bond sums in `IsingOnsager.lean` are for two dimensions; a comparison of
  periodic and free boundary conditions in every dimension would replace `abs_cylinder_sub_box_le`.
- [ ] `tendsto_sum_smul_tagged_intervalIntegral` (continuous integrand, any tags) and
  `tendsto_sum_smul_intervalIntegral` (`RiemannSumMonotone.lean`: left endpoints, variation
  dominated by a monotone function) have different hypotheses; neither implies the other.
  Riemann integrability through `BoxIntegral` would cover both.

## Stage 2 result: the high-field series in every dimension (2026-12-26)

`Ising.exists_highField_series` proves the statement of the source's `pressure_in_magnetic_field`
for every translation-invariant summable ferromagnetic coupling on `ℤ^ι`. The route replaces the
source's cluster-expansion closure by: the Lee–Yang zero representation at finite volume,
existence of the pressure, magnetisation at most one (which bounds the tail of the series), and
compactness of the moments with uniqueness of power-series coefficients.

For nearest-neighbour couplings the coefficients are explicit (section below). For general
couplings they are limits of finite-volume moments.

Against the statements of the 3D repository:

| Source declaration | In LML |
| --- | --- |
| `pressure_in_magnetic_field` (series, error bound) | `Ising.explicit_highField_series_nearestNeighbour`; the bound `w^(N+1)/√N` gives uniform and absolute convergence |
| `magnetization_formula` | `Ising.hasDerivAt_highField_pressure` |
| `exists_leeYang_measure` | `Ising.exists_leeYang_measure` (any dimension and summable ferromagnetic coupling) |
| `p2U_onsager` | `Ising.tendsto_log_partitionFunction_square_div` |

### The ten target theorems of Paper II

The repository's `THEOREMS.md` lists ten targets for "An exact solution" (arXiv 2612.31314).

| Target | Content | Status in LML |
| --- | --- | --- |
| C8 (Thm 4.4) | `C_n = (1-y)^n B_n`, `B_n ∈ ℤ[y]`, degree `≤ 2n` | Done: `Ising.exists_intPolynomial_highField_coefficient` |
| C13 (Thm 6.1) | pressure series in a field, error bound | Done |
| C9 (Thm 4.5, eq. 1.6) | finite periodic cube: spin polynomial and coefficient traces | Done: one large cube gives every coefficient, and the root average of `a_{n,k}` is `Polynomial.sum_pow_mul_eval_pow_mul` with `q = 2n+1` (the field-trace phrasing is not restated) |
| C18 (Cor. 7.2) | magnetization; zero-field limit and remainder | Done, every dimension and summable ferromagnetic coupling (`IsingSpontaneousMagnetization.lean`) |
| C16 (Thm 6.2) | pressure germ and recovery of `B_n` | Done for the series: analytic on the disc, recovery from data accumulating anywhere in it. Recovery of the integer polynomials from a transcendental parameter is elementary and not restated |
| C65 (Thm 8.1) | polynomial bounds converging to `K_c` | Done for every `d ≥ 2` and every `a_N → ∞`, `a_N = o(√N)`: `Ising.tendsto_sInf_explicit_partialSum` |
| C67 (§8.2) | error of second differences of the pressure | Done, every dimension and anisotropic couplings: `Ising.abs_secondDifference_truncated_pressure_sub_le` |
| C106 (eq. 8.13) | three-term formula from finite rows | Done, under (8.10) as a hypothesis, with `α < 1` proved: `Ising.exists_tendsto_threeTerm_truncated_pressure` |
| C110 (eq. 8.12) | critical exponent from differences | Done, under (8.10) as a hypothesis: `Ising.exists_tendsto_logb_secondDifference_truncated_pressure` |
| C69 (Thm 6.6) | differential transcendence, block supports | Theorem 6.6 for the formal and actual pressure in the fugacity is done for every `d ≥ 2`: `Ising.exists_algebraicIndependent_iterate_derivative_lowTemperature`, `Ising.hasSum_fugacity_series_pressure`. The density `t f′(t)` is done: `Ising.exists_algebraicIndependent_iterate_derivative_density`. `B(ξ,y) = ξ ∂_ξ F` is done: `Ising.exists_algebraicIndependent_iterate_derivative_galoisVariable`. `F(ξ,y)` itself is done with the same theorem, by `AlgebraicIndependent.iterate_of_iterate_succ`. The difference with the tree of degree six is done: `Ising.algebraicIndependent_iterate_derivative_virialSeries_sub_tree`. The finite support of the rooted block sums is `SimpleGraph.finite_inter_support_finprod_edgeSet`, for any connected graph. The statements with `y` indeterminate are the theorems for a general field at `L = ℂ((y))`. Checked against `magnetic_transcendence_and_block_support` of the source repository (29 December) |

- [x] The Tauberian and monotone density theorems (`Analysis/Asymptotics/PowerSeriesTauberian.lean`).
- [ ] Tauberian: a version for measures and Laplace transforms, and slowly varying factors; kept to
  sequences and pure powers because the caller needs `ρ = 1/2`.
- [ ] Tauberian: weaken `0 ≤ a k` to `-C k^(ρ-1) ≤ a k` (Landau's one-sided condition).
- [ ] `TauCeti.isCompletelyMonotoneSeq_sum_pow_div` overlaps
  `TauCeti.Represents.isCompletelyMonotoneSeq` for empirical measures; the short direct proof is kept.
- [x] The integrality lemmas hold over any commutative ring, field family or injective ring map.
- [x] C18, in every dimension and for every summable ferromagnetic coupling:
  `Ising.exists_spontaneous_magnetization`.
- [x] Positivity of `m` at low temperature, `d ≥ 2`: `m ≥ 1/2` by Peierls
  (`IsingLowTemperature.lean`).
- [x] Calculus core of C110: the exponent from second differences
  (`SecondDifferenceExponent.lean`). Its two inputs for the pressure, the roots `y_N` of C65 and
  the error bound C67, are proved.
- [x] C110, under hypothesis (8.10), for any couplings `K' N → K` (not only the roots of C65).
- [ ] C67: the Lipschitz bound in the couplings is proved for nearest neighbour bonds of the box;
  it holds for any family of bonds with at most `C` bonds per site, with the constant `C`.
- [ ] Compare `Module.End.wick_det` (`Wick.lean`) with Tau Ceti's Wick theorem on the full Fock space,
  `FullFockSpace.vacuumState_prod_creation_add_annihilation`.
- [ ] Second differences only: higher differences `Δⁿ` follow the same way from
  `TauCeti.exists_dividedDifference_eq_iteratedDeriv`; no caller.
- [x] Phase transition for Tau Ceti's `isingCriticalBeta`: finite for `d ≥ 2`
  (`IsingCriticalBeta.lean`), positive by Tau Ceti.
- [x] Uniqueness for `β < β_c`, positive magnetization for `β > β_c`, and the uniqueness
  criterion at any field (`IsingUniqueness.lean`).
- [ ] Open there: the behaviour at `β = β_c`; uniqueness for `h ≠ 0` (needs equality of the plus
  and minus magnetizations, by Lee–Yang or GHS); identifying `⟨σ_0⟩₊` with the right derivative
  of the pressure in `IsingSpontaneousMagnetization.lean`.
- [x] The translated-cube Hamiltonian computation in `IsingCriticalBeta.lean` duplicated the
  plus-boundary identification; both now use one theorem (`IsingPlusBoundary.lean`) and the
  general graph lemma `exists_sum_piFinset_exp_isingEnergy_eq`.
- [ ] Two ordered measures on `I → Bool` with the same one-site marginals are equal
  (for a plus state and a Gibbs state, Tau Ceti has `IsPlusState.eq_iff_measure_plusOn_eq`;
  `eq_of_real_plusOn_singleton_eq` no longer exists): state it for any countable `I` in
  `ForMathlib`; one caller.
- [ ] The weighted Jensen bound `exp_mul_sum_le_sum_exp` in `IsingLowTemperature.lean` is
  general; one caller.
- [ ] `integral_gibbsDistribution_isingPotential_bot` is for `ℤ^d` and plus boundary; the same
  holds for any nearest-neighbour Ising potential on a locally finite graph and any boundary
  condition (fields `h + β ∑ ω_w`).
- [ ] Critical temperature: compare `½ log (512 d²)` with the sharp asymptotics; only finiteness
  is claimed. For `d = 2` see “A sharper Peierls bound in the plane” below.
- [ ] C18 extra: `m ≤ 1`.
- [ ] The edge set `{e | ¬(Sym2.map f e).IsDiag}` is a local notation in three files
  (`EdgeBoundaryConnected`, `Peierls`, `BoxContours`); a shared `SimpleGraph.edgeBoundary` upstream
  would replace them.
- [ ] Peierls: edge-dependent couplings `β e` (same flip argument); no caller.
- [ ] `TauCeti.latticeGraph` is over `Fin d`; an arbitrary finite index type would remove the
  restriction in `BoxContours.lean`. Rectangular boxes work the same way as cubes.
- [ ] Box connectivity is a case of connectivity of a product of path graphs; replace
  `reachable_update` if a `Π` box product reaches Mathlib.
- [ ] `exists_eq_boundary_of_even_plaquettes` is the vanishing of `H¹` of the cubical complex of a
  box over `ZMod 2`; compare with a cubical homology library when there is one.
- [ ] The constants `8 d` (degree of the plaquette graph) and `512 d²` are not sharp.
- [ ] `tendsto_sqrt_mul_tsum_nat_add` is the case `3/2`; tails of order `n^(-α)`, `α > 1`, by the
  same comparison, when a caller appears.
- [x] C16: analyticity on the unit disc and recovery (`PowerSeriesZero.lean`, `MomentSeries.lean`).
- [ ] `eq_zero_of_frequently_hasSum_mul_pow_zero_of_norm_lt_one` is over `RCLike`; over a general
  complete field only accumulation at `0` is available (no connectedness).
- [x] The plus-state magnetization is the right derivative of the pressure, and the Gibbs measure
  is unique exactly where the pressure is differentiable (`IsingPressureDerivative.lean`).
  Hence uniqueness for every `h ≠ 0` and a kink at `h = 0` above `β_c`
  (`IsingUniquenessField.lean`). This also shows that the threshold of C65, defined by the right
  derivative of the pressure, is Tau Ceti's `isingCriticalBeta` (to do: state it for the cubic
  lattice with C65's definition).
- [ ] Generalize the derivative theorem from `latticeGraph d` to amenable transitive graphs: it uses
  translation covariance and a Følner family only. Kept on `ℤ^d`: Tau Ceti's plus state is defined
  there.
- [x] C9: the root-average form (`RootsOfUnityFilter.lean`).
- [ ] C65, C67, C106, C110: critical temperature and specific heat. The source proof of C65 uses
  two consequences of Duminil-Copin–Tassion sharpness (their Theorem 2.1): finite susceptibility
  below `β_c`, and `M(β)² ≥ 1 - (β_c/β)²` above it. Steps:
  - [x] Random currents and the switching lemma, for any characters (`RandomCurrent.lean`).
  - [x] A sub-current with sources `{u, v}` exists iff `u`, `v` are connected
    (`OddDegreeReachable.lean`; any vertex type).
  - [ ] Generalize: the current representation from a finite group to a compact abelian group with
    Haar measure and `±1` characters (no caller yet); replace the bounded observable in
    `tsum_switching` by a summability hypothesis (no caller needs it). Octo and LeanExplore found
    no duplicate of the switching lemma or of the parity lemma.
  - [x] Sources and connectivity of Ising currents with a ghost site (`IsingCurrent.lean`). `[Finite V]`
    is kept: a character is identified by its values on the single flips, which needs finitely many sites.
  - [x] Truncated correlations as a double current, for any characters (`tsum_current_mul_sub`).
  - [x] Factorization of double currents over edge sets with independent characters
    (`tsum_pair_eq_mul_of_disjoint`). No graph is used; the cluster decomposition is a special case.
  - [x] Correlations as ratios of current sums and the two claims of the proof of Lemma 2.6, for any
    characters (`RandomCurrentCorrelation.lean`). Griffiths' inequality is the existing
    `abs_integral_tilted_character_le`.
  - [x] Lemma 2.6 on a finite graph (`IsingCurrentCluster.lean`, `IsingDifferentialInequality.lean`):
    one orientation of an edge, the truncated correlation as two orientations, the total cluster weight.
  - [x] The differential inequality `c (1 - M²) ≤ m M'` on a finite graph, along couplings `J + t J'`
    (`Ising.mul_one_sub_sq_le_mul_deriv`).
  - [ ] Remove the finite volume on `ℤ^d`: compare the flux `c` with `inf_S φ_β(S)` up to the boundary term.
    DCT remove this term with translation invariance and the GHS inequality (Remarks 2.2 and 2.3).
  - [x] The GHS inequality on a finite graph with nonnegative fields (`Ising.ghs_inequality`). Not found before in
    LML, Tau Ceti or Mathlib (Octo, LeanExplore, 27 December).
  - [x] Concavity of the magnetization in the field (`Ising.concaveOn_magnetization`) and the bound
    `h ∑_x ⟨σ_o ; σ_x⟩ ≤ M` (`Ising.sum_mul_truncated_le`, with the increment of `M` on the right, as needed
    for DCT Remark 2.3).
  - [x] The differential inequality with the boundary term `∑_x b_x ⟨σ_x ; σ_o⟩`.
  - [x] GHS, concavity, susceptibility and the differential inequality for `SimpleGraph.isingEnergy`
    (`IsingGraphInequalities.lean`).
  - [x] DCT Lemma 2.6 in a finite volume of any locally finite graph
    (`SimpleGraph.mul_one_sub_sq_le_mul_deriv_induce`). The restriction to `S` reuses
    `integral_tilted_isingEnergy_induce`.
  - [x] The magnetization lower bound `(1 - m²) log(β₂/β₁) ≤ m²` for `φ_β ≥ 1` (`one_sub_sq_mul_log_le_sq`),
    on any countable graph of bounded degree, uniformly in `h > 0`. One integration of the finite-volume
    inequality and dominated convergence replace the differential equation. Kept: countable vertex set (dominated
    convergence along the finite volumes), bounded degree (the boundary term), constant coupling.
  - [ ] Conclude on `ℤ^d`: translation invariance gives the two hypotheses on `m`; then the plus state has
    magnetization at least `√(L/(1+L))`, `L = log(β/β₁)`, so `isingCriticalBeta ≤ β₁`. With the decay, this gives
    sharpness for `isingCriticalBeta`.
  - [x] Lemma 2.6 for arbitrary couplings `J + t J'` and nonnegative fields, and volume monotonicity of
    correlations on any graph (`IsingVolume.lean`).
  - [x] Duplicate: `integral_tilted_isingEnergy_comap` now follows from the general relabelling lemma
    `SimpleGraph.integral_tilted_isingEnergy_iso` (any couplings, fields and Banach-valued observables).
  - [ ] `IsingVolume.lean` still relabels by hand where it could use that lemma.
  - [x] Sharpness criterion on vertex-transitive graphs, both sides (`IsingSharpness.lean`). Kept: one constant
    coupling and field (the flux and the differential inequality are stated for them), and vertex-transitivity
    (quasi-transitive graphs need a flux at each orbit; no caller). `DecidableEq` on the sites is used for the
    finite sets.
  - [x] **Mean-field lower bound at `β_c` of `ℤ^d`** (29 December): `m⁺(β) ≥ √(L/(1+L))`, `L = log(β/β_c)`
    (`IsPlusState.sqrt_le_integral_spin_of_criticalBeta_lt`). The private pressure bound `p h - p 0 ≥ c h / 2` became
    `p h - p 0 ≥ c h`.
  - [ ] Duminil-Copin and Tassion's constant is `√(1 - (β_c/β)²)`; ours is smaller (about half the square near `β_c`).
    It needs the factor `2/β` in the differential inequality of `IsingSharpness.lean`.
  - [x] **Sharpness on `ℤ^d`** for Tau Ceti's `isingCriticalBeta` (`IsingSharpnessLattice.lean`): below the
    critical point some flux is below `1` and the correlations decay exponentially, in every finite volume.
    No plus state and no susceptibility: the pressure's differentiability does the identification. Kept:
    nearest-neighbour coupling (the uniqueness criterion is stated for it); exponential decay is for the
    free boundary condition.
  - [ ] Not done: exponential decay for the plus and infinite-volume states; finiteness of the susceptibility
    below `β_c`. (Continuity of the magnetization at `β_c` in `d = 3` is done: `IsingContinuity.lean`.)
  - [ ] Generalize volume monotonicity to many-body interactions (characters of the configurations), through
    `abs_integral_tilted_character_le`; no caller.
  - [ ] Generalize concavity from a half-line of fields to the whole cone of nonnegative fields (segments with
    directions of mixed sign need the second derivative as a quadratic form; no caller).
  - [x] `MeasureTheory.summable_prod_pi` and `tsum_prod_pi` (`PiProd.lean`): no duplicate to remove (checked 29
    December). Both already apply Tau Ceti's `summable_norm_prod_of_summable_norm` and `prod_tsum_of_summable_norm`,
    and only drop the absolute value from the hypothesis for real series.
  - [ ] Generalize: the differential inequality holds on any finite graph. Many-body interactions are not covered,
    because the cluster argument needs edges between two sites.
  - [ ] The local notations for the edge characters are repeated in `IsingCurrent.lean`,
    `IsingCurrentCluster.lean` and `IsingDifferentialInequality.lean`; a shared definition of the edge
    character would replace them (a one-line definition, so not added under the current rule).
  - [ ] DCT Lemma 2.6 in its stated form: `dM²/dβ ≥ 2 c(Λ) [β⁻¹ inf φ_β(S) (1 - M²) - ε(Λ)]`.
  - [x] The Simon–Lieb inequality with weights `J` (`integral_spin_mul_spin_le_sum_boundary_isingEnergy`), from the
    switching lemma with the second current on a subset of the edges (`tsum_switching_subset`). It holds in a
    nonnegative field and for general `±1` characters. Kept: weights `J` and not `tanh J` (that needs a backbone
    expansion), which is the flux that the differential inequality uses; `z` a site and not the ghost.
  - [x] DCT Lemma 2.3 in finite volumes of any locally finite graph, with no transitivity
    (`integral_spin_mul_spin_le_pow_induce`): a set of radius less than `L` and flux at most `q` around every
    site gives `⟨σ_aσ_z⟩ ≤ q^⌊d(a,z)/L⌋`. On `ℤ^d` one set `S` serves every site by translation (not yet stated).
  - [ ] Duplicate: Tau Ceti (#20834) has random currents, the switching lemma and sources on components.
    `tsum_switching_subset` generalizes its `switching_lemma`; `IsingCurrent.lean` overlaps its
    `RandomCurrent/Connectivity.lean`. Either derive LML's from theirs where possible, or offer the general forms.
  - [x] Sharpness for `isingCriticalBeta d`; the roots of C65 (`IsingCriticalSeries.lean`, 27 December). The source's
    analyticity near zero field and its magnetization bound are not needed.
- [ ] C69, and Paper I (differential transcendence).
  - [x] Lemma G.2, the degree growth criterion (`DifferentialTranscendence.lean`).
  - [x] Lemma G.1, isoperimetry: `Finset.pow_mul_card_pow_le_sum_card_exit_pow`, from Tau Ceti's
    Shearer lemma. Stated on `ℤ^ι`; it holds for steps in any linearly ordered group (no caller).
  - [x] The degrees of the coefficients, with equality on cubes (`IsingDropletDegree.lean`, 27 December): the
    cluster polynomials have no terms below `y^(d m^((d-1)/d))` and have `y^(d ℓ^(d-1))` at `m = ℓ^d`.
    Isoperimetry now covers large tori, and `FilteredLogDeriv.lean` replaces
    `Finset.natDegree_coeff_le_of_mul_eq`. Kept: isotropic coupling, because one variable `y` counts the
    boundary.
  - [x] Lemma G.3, for any injective homomorphism of domains and any family of series
    (`ChangeOfConstants.lean`).
  - [x] Transposition (`Transpose.lean`, 28 December): from the criterion in `R[t][[y]]` to algebraic
    independence of the derivatives in `R[y][[t]]`.
  - [ ] Generalize: `AlgebraicIndependent.powerSeries_map` for `MvPowerSeries`; no caller.
  - [x] The private `tendsto_const_mul_nhdsGT_zero` is replaced by Tau Ceti's theorem of the same name.
  - [x] Theorem 6.6 of the source in every dimension `d ≥ 2`, for the low temperature series in `y`
    (`Ising.exists_differentiallyTranscendental_lowTemperature`): no algebraic differential equation in
    the fugacity. Kept: coefficients of bounded degree in `t`, as in the criterion, and the series is the
    formal free energy built from the cluster coefficients. Its analytic identification with the pressure
    at low temperature is not proved.
  - [x] The series is the pressure (`IsingFugacitySeries.lean`, 28 December): for `K_i ≥ 0` and `h > 0`,
    `p = ∑ K_i + h + ∑_m c_m t^m / m` with `|c_m| ≤ 1`, at every temperature, so the coefficients
    `c_m (y)` of the transcendence theorem are those of the pressure.
  - [ ] Generalize the fugacity series: complex `t` in the unit disc (analyticity); pair couplings on any
    transitive graph (the moment form holds by `exists_highField_series_of_tendsto`; only the cluster
    formula for `c_m` is special to nearest neighbours); non-abelian Cayley graphs (the abelian group is
    used by `coeff_logDeriv_cayley_eq`).
  - [ ] Conclude for the analytic function `t ↦ p`: by the identity theorem a differential equation on
    an interval is one for the formal series.
  - [ ] Duplicate: the box, torus, partition-polynomial and cluster-coefficient local notations are
    repeated in `IsingExplicitSeries.lean`, `IsingFugacitySeries.lean` and `IsingDropletDegree.lean`.
    Shared definitions would be one-line definitions, which the current rule excludes; decide on a
    definition of the cluster coefficient with API.
  - [x] Specialized to every `y` transcendental over `ℚ`
    (`Ising.exists_algebraicIndependent_iterate_derivative_lowTemperature`), the source's statement on
    the pressure at all but countably many temperatures.
  - [x] The source's consequences for the density and for `F(ξ,y)`, `B(ξ,y)`.
  - [x] Its Theorem 6.6 part
    on the difference with the regular tree of degree six. The difference is `I_y = Φ_{ℤ³} − Φ_{T₆}`, where
    `Φ` is the series of two-connected Mayer sums (arXiv:2612.31314, (6.21)–(6.22)). Design (2026-12-29):
    - [x] Husimi–Mayer (2026-12-29): `SimpleGraph.egf_connected_sum_eq_X_mul_exp`
      (`Combinatorics/SimpleGraph/BlockMultiplicative.lean`), for any weight with
      `SimpleGraph.IsBlockMultiplicative`. No block theory was missing in Tau Ceti.
      - [ ] Generalize: vertex types are in `Type 0`; the weight could be universe polymorphic (no caller).
      - [ ] Generalize: `Petal`-type data gives the dissymmetry theorem for unrooted sums (no caller).
      - [ ] `TauCeti.ComponentClosedGraphClass` counts graphs by components; a weighted version of it
        would contain `sum_connected_option`.
      - [ ] `reachable_comap_some`, `exists_reachable_deleteEdges_sym2` and
        `IsBlock.not_reachable_deleteEdges_sym2` are general graph lemmas, candidates for Tau Ceti.
    - [x] Instantiate (2026-12-29): `SimpleGraph.clusterWeight` and
      `SimpleGraph.isBlockMultiplicative_clusterWeight` (`Combinatorics/SimpleGraph/CayleyCluster.lean`),
      for a left-invariant weight of pairs on any group, finitely supported at `1`. This covers `ℤ^d`,
      the regular trees (free groups or free products of `ℤ/2`) and tori, so no torus limit is needed.
      - [ ] Generalize: a locally finite vertex-transitive graph instead of a Cayley graph; summable
        weights on infinite support, in a normed ring (long-range interactions). No caller.
    - [x] Mayer expansion (2026-12-29): `SimpleGraph.egf_mayer_eq_exp`, with vertex activities, and
      `SimpleGraph.sum_prod_edgeSet_eq_prod_one_add` (`Combinatorics/SimpleGraph/MayerExpansion.lean`).
    - [x] Identify `R` for `Γ = ℤ^ι` with the fugacity series (2026-12-29):
      `Ising.clusterCoefficient_eq_coeff_clusterWeight` (`IsingClusterSeries.lean`), for anisotropic
      couplings. No torus was needed: the coefficient is a Möbius sum over finite sets of `ℤ^ι`, and
      each term counts the placements with a given image.
      - [ ] Generalize: an arbitrary finite-range translation invariant pair interaction has the same
        Möbius form; only `cut_weight_eq` is specific to nearest neighbours (no caller).
    - [x] The virial series of `ℤ^ι`, `card ι ≥ 2`, is differentially transcendental (2026-12-29):
      `Ising.algebraicIndependent_iterate_derivative_virialSeries` (`IsingVirialSeries.lean`), from
      `PowerSeries.algebraicIndependent_iterate_derivative_of_eq_X_mul_exp`
      (`InversionTranscendence.lean`). Kept: isotropic couplings (the density theorem it uses is
      isotropic).
      - [ ] Generalize: anisotropic couplings with algebraically independent `q_i`, once the density
        theorem covers them.
      - [ ] Generalize: the transfer through `F = X exp (Φ F)` to any `F = G (X, Φ (F))` with `G`
        differentially algebraic (Ritt's closure under composition and inversion). No caller.
      - [ ] Unify: the pair weights `φ[a]` (`IsingClusterSeries.lean`) and `ψ[q]`
        (`IsingVirialSeries.lean`) are both local notations for a nearest neighbour weight on `ℤ^ι`.
    - [x] Tree: the density series of the tree of degree `2 card α` is algebraic, and Theorem 6.6
      for `ℤ^ι`, `card ι ≥ 2`, against any such tree (2026-12-29):
      `Ising.isAlgebraic_treeDensity`,
      `Ising.algebraicIndependent_iterate_derivative_virialSeries_sub_tree`
      (`IsingTreeSeries.lean`, `GasRecursion.lean`). Kept: even degree, because the tree is the
      Cayley graph of a free group.
      - [ ] Generalize: trees of odd degree, by the free product of copies of `ℤ/2`.
      - [ ] Unify: the weights `ψ[q]` on `ℤ^ι` and `χ[q]` on the free group are the nearest
        neighbour weight of a Cayley graph. State invariance, finite support and the locality of the
        ball (`exists_ball_density`) once, for any group with a finite generating set.
      - [ ] Generalize: the `X`-adic contraction argument of `exists_fixed_step` to a fixed point
        theorem for power series, if Mathlib has none.
    - Do not take `Φ := log (φ (τ r) / a)` (the source's (6.26)) as the definition: the content of the
      theorem is that `Φ` is the two-connected series.

To do:
- [x] Locality: `Ising.sum_pow_zeros_cayley` (the moment is independent of the side above `2k`).
- [ ] Spins with a general Lee–Yang single-site law (Griffiths–Simon approximation), e.g. `φ⁴`.
- [ ] Non-uniform fields `h_x ≥ 0` in the zero representation.
- [ ] Uniform convergence of the finite-volume pressures in `h`.
- [ ] Higher-order interactions and other graphs are covered by
  `exists_highField_series_of_tendsto` only when they are pair bonds with convergent pressure.

## The phase transition (2026-12-26)

`Ising.not_contDiffAt_two_of_tendsto_pressure`: for `K₀, K₁ > 0` the free energy along
`β ↦ βK` is not `C²` where `sinh 2βK₀ sinh 2βK₁ = 1`. The proof does not use the closed form of
the inner integral: `MeasureTheory.not_contDiffAt_two_integral_log` shows that the second
derivative tends to `+∞`, for any `C²` coefficients. No proof for unequal couplings was found in
the sources consulted.

To do:
- [x] Analyticity of the free energy away from the critical surface (29 December):
  `Ising.analyticAt_of_tendsto_pressure`, for `|sinh (2 β K₀) sinh (2 β K₁)| ≠ 1` and couplings of
  either sign, from `MeasureTheory.analyticAt_integral_log`
  (`ForMathlib/Analysis/Complex/AnalyticIntegralLog.lean`).
  - [ ] Generalize: a vector parameter (joint analyticity in `(K₀, K₁)`) needs the same lemma over a
    finite-dimensional space; Tau Ceti's holomorphy theorem already allows it. No caller.
- [ ] The rate `p'' ~ c log (1 / |β - β₀|)`; only the divergence is proved.
- [ ] Dimension one and three: `∫ (t + |x|²)⁻¹` behaves like `t^(-1/2)` and stays bounded, so
  the order of the singularity changes; no caller.
- [ ] Couplings of either sign (antiferromagnetic critical points). Onsager’s integral is even in each
  coupling (shift θ or φ by π), so `not_contDiffAt_two_of_tendsto_pressure` needs neither `0 < K i` nor
  `0 < β₀`: the condition `|sinh (2 β₀ K₀) * sinh (2 β₀ K₁)| = 1` is enough. Checked numerically on
  26 December for mixed signs and for negative `β₀`.

## A sharper Peierls bound in the plane (superseded, 2026-12-30)

`Ising.isingCriticalBeta_two_eq` gives the exact value `β_c(2) = ½ log (1 + √2)`, which implies both bounds below.
The two steps are kept only as a route that does not use self-duality.

**Target.** `0 < β_c(2) ≤ 0.88`: targets 5.2 and 5.3 of Tau Ceti's roadmap GibbsMeasuresAndTheIsingModel, after
Friedli and Velenik, (3.40) and Exercise 3.21. LML has `β_c(d) ≤ ½ log (512 d²)` for every `d ≥ 2`
(`TauCeti.isingCriticalBeta_le_log`), which is `½ log 2048 ≈ 3.81` for `d = 2`. The loss is only in the count of contours:
`card_contour_le` (`BoxContours.lean`) counts sets of edges that are connected through plaquettes, at most `k 256^(k-1)` for
`d = 2`. In the plane a contour is a closed loop, with at most three choices per step. The argument below is on paper;
nothing of it is in Lean yet.

Note (29 December): LML has the exact value `β_c(2) = ½ log (1 + √2) ≈ 0.4407`
(`TauCeti.isingCriticalBeta_two_eq`), which implies the bounds of steps 1 to 3. The steps are only needed to offer
Peierls' argument, with its own proof, to Tau Ceti.

- [ ] **Step 1 (S): the count, and `β_c(2) ≤ ½ log (9/2) ≈ 0.752`.**
  1. Let `R` be the region inside a contour around `x`. Move `x` to the origin and extend `R` to `ℤ²`. Let `G` be the
     lattice without the edges that leave `R`. The component of the origin in `G` is `R`, which is finite. So
     `SimpleGraph.exists_isCycle_surrounds_of_finite` (Tau Ceti, `LatticeGraph/Dual.lean`) gives a dual cycle around the
     origin that crosses only edges of `∂R`.
  2. The cycle crosses all of `∂R`. It meets every plaquette in an even number of edges, so the crossed edges are an edge
     boundary (`exists_eq_boundary_of_even_plaquettes`). A nonempty edge boundary inside `∂R` is `∂R`
     (`SimpleGraph.eq_edgeBoundary_of_subset`). So the cycle has the length `|∂R|` and determines `R`
     (`SimpleGraph.injOn_edgeBoundary_contour`).
  3. Turn the cycle so that it starts with the ray edge of index `j`. Its length `k` is at least `2j + 4`, and at most
     `3^(k-2)` such cycles exist (`TauCeti.encard_surroundingCyclesAt_le`, `Percolation/Peierls.lean`). So there are at
     most `(⌊k/2⌋ - 1) 3^(k-2)` contours of length `k` around a site.
  4. With `q = 3 e^(-2β) < 1` the contour sum is at most `q⁴ / (9 (1 - q) (1 - q²))`. For `q ≤ 2/3` this is at most
     `16/135 < 1/4`. This replaces `sum_contour_exp_le` for `d = 2`, and the later files use only the bound `1/4`
     (their hypothesis on `β`, stated with the old constant, must be changed). If the bound `1/2` is enough, `q = 3/4` gives `9/28` and `β_c(2) ≤ log 2 ≈ 0.693`.
  - Two lemmas are private and must be made public: `exists_eq_boundary_of_even_plaquettes` (LML) and
    `exists_mem_surroundingCyclesAt` (Tau Ceti). The laborious parts are the translation to a general site and the parity
    of a cycle at a plaquette.
  - Tau Ceti's roadmap states the bound with `δ(β) = (2/3) ∑_{k ≥ 4} k 3^k e^(-2βk)`. This follows term by term.
- [ ] **Step 2 (S–M): `β_c(2) ≤ ½ log 3 ≈ 0.549`** (Friedli and Velenik, hint to Exercise 3.21, with a segment instead of a
  box). Let `A₋` and `A₊` be the events that the spins at `(0,0), …, (m,0)` are all minus and all plus.
  1. On `A₋` one contour surrounds the whole segment, so it uses a ray edge of index at least `m`. Flip the spins inside it.
     This gives `P⁺(A₋) ≤ ε P⁺(A₊)` with `ε = q^(2m+4) / (9 (1 - q) (1 - q²))`, in every finite volume and for the plus state.
  2. If `q < 1`, then `ε < 1` for large `m`. If the Gibbs measure were unique, it would be invariant under the spin flip, so
     `A₋` and `A₊` would have the same probability. Then `P⁺(A₊) = 0`, but this probability is positive.
  - So the Gibbs measure is not unique for every `β` with `3 e^(-2β) < 1`. No numerical estimate is needed.
- [ ] **Step 3 (optional, M):** replace `3` by a better growth rate `μ` of self-avoiding walks; the bound is `½ log μ`. An
  automaton with three states that forbids unit squares gives `μ ≤ 2.8312` and `β_c(2) ≤ 0.521`. Couronné's `μ < 2.6623` gives
  `0.490`, from a computation with 430 million states and without certified error bounds.
- **Limit of the method.** The numbers of contours grow like `2.638^k` (numerical value of Clisby and Jensen), so the contour sum
  diverges below `β ≈ 0.485`. Onsager's value `½ log (1 + √2) ≈ 0.4407` cannot be reached in this way.
- **No dependence on the uniqueness criterion.** Tau Ceti's roadmap derives non-uniqueness from its target 4.3, which is in the open
  pull request #70770. LML's `not_existsUnique_isIsingGibbs_of_le` uses the flipped plus state as a second Gibbs measure and does not
  need 4.3.

Checked by enumeration on 26 December: the number of contours of length `k` around a site is 1, 4, 22, 124, 726, 4352, 26614, 165204,
1037672, 6580424 for `k = 4, 6, …, 22`. The bound of step 1 is 9 for `k = 4` and 34867844010 for `k = 22`.

Sources in `docs/literature/Ising`: Timár (0711.1713), Clisby and Jensen (1111.5877), Couronné (2211.16146). Friedli and Velenik,
chapter 3, is on the web page of the authors.

- [ ] Offer Peierls' argument to Tau Ceti (step 11 of `Formalization_Roadmap.md`; needs the user's approval to post
  anything upstream).

## The critical point in the plane (upper bound done, 2026-12-27)

**Target.** `β_c(2) ≤ ½ log (1 + √2) ≈ 0.4407`, where `β_c` is `TauCeti.isingCriticalBeta 2`: half of the equality of the two
critical points of LML in dimension 2. Proved as `TauCeti.isingCriticalBeta_two_le` (`IsingCriticalPointPlane.lean`). No source was looked up for this short form.
The Lean proof needs no decay: Simon–Lieb bounds the susceptibility directly, on any vertex-transitive graph.

- [x] **Lebowitz' inequality (S).** For couplings `≥ 0` and no field,
  `⟨σ_u σ_v σ_o σ_w⟩ - ⟨σ_u σ_v⟩⟨σ_o σ_w⟩ ≤ ⟨σ_u σ_o⟩⟨σ_v σ_w⟩ + ⟨σ_v σ_o⟩⟨σ_u σ_w⟩`. It follows from
  `SimpleGraph.ghs_inequality_isingEnergy`. Both sides of the GHS inequality are `0` without a field, so its right derivative in `h_w` at
  `0` has the same sign, and this derivative is the inequality above. The sites need not be distinct.
- [x] **A uniform bound for the second derivative (S).** Let `β₁ < β_c`. By sharpness one finite set has a flux below `1` at some
  `β > β₁`, and the flux is monotone in `β`. So `integral_spin_mul_spin_le_pow_induce` gives `⟨σ_a σ_z⟩ ≤ q^⌊d(a,z)/L⌋` for all `β ≤ β₁`
  and all finite volumes with free boundary. Sum Lebowitz' inequality over pairs of edges: the second derivative in `β` of the
  finite-volume pressure per site is at most a constant `C(β₁)`.
- [x] **Conclusion (S).** The derivative of the limiting pressure is then Lipschitz on `[0, β₁]`. But the second derivative of Onsager's
  formula tends to `+∞` at `½ log (1 + √2)` (`tendsto_deriv_deriv_integral_log_atTop`, used in `IsingCriticality.lean`). So this
  point is not in `(0, β_c)`.
- The same proof works for positive couplings `K₀ ≠ K₁`, on the line `β ↦ βK`, once sharpness is stated for them.
- **It is sharper than every Peierls bound.** Steps 2 and 3 of the section above are then not needed in LML. Step 1 is still the short
  route for Tau Ceti, which has neither Onsager's formula nor sharpness.
- [x] **The other half (done 2026-12-29): `β_c(2) ≥ ½ log (1 + √2)`.** It needs Kramers–Wannier duality and a reason why both phases cannot
  percolate at one temperature, or a direct computation with Onsager's method.
  Planned route (2026-12-28), which needs no percolation:
  - [x] Exponential decay of free correlations gives `β ≤ β_c`, in every dimension:
    `TauCeti.existsUnique_isIsingGibbs_of_forall_integral_spin_mul_spin_le`.
  - [x] Cuts are dual cycles, for any pair of connected incidences with orthogonal coboundaries and
    `|V| + |W| = |E| + 2`: `exists_add_eq_iff_forall_sum_mul_add_eq_zero`.
  - [x] Kramers–Wannier duality for any dual pair, with disorder variables: `Ising.sum_exp_disorder_mul_sum_exp_eq`.
    Spins are `ZMod 2` there; the graph models use `ℤˣ`.
  - [x] The cylinder with free ends and its dual satisfy the hypotheses (`Ising.sum_exp_seam_cylinder_mul_sum_exp_eq`): `Z_seam(K*) / Z(K*)` is the correlation at the dual
    couplings of the two spins obtained by joining each end to one site.
  - [x] Griffiths comparison: `Ising.integral_box_le_correlation_dualCylinder` puts a box correlation on the dual
    cylinder, and `Ising.tanh_mul_tanh_mul_sq_correlation_dualCylinder_le` bounds the latter, from the middle row to
    a pole-adjacent square, by the correlation of the poles. Still to do when the decay is known: apply the two to the
    boundary of the box (all four sides, by the symmetry of the box) and the flux criterion.
  - [x] Decay, by another route (2026-12-29): the Lebowitz–Pfister surface-tension inequality
    (`Ising.sum_exp_seam_div_le_exp`) on the box with wired boundary, whose dual is the free box of
    plaquettes. It gives `TauCeti.isingCriticalBeta_two_eq : β_c(2) = ½ log (1 + √2)` (`IsingDualBox.lean`).
    No seam product formula, four-side box comparison or flux criterion is needed, so those are dropped; the
    cylinder lemmas above keep no caller.
  - [ ] The exact correlation length (`Z_seam / Z` through a product over momenta) is still open; no caller.

Checked numerically on 27 December for a free `3 × 4` box and five values of `β`: Lebowitz' inequality holds for all pairs of edges.

## Explicit coefficients of the nearest-neighbour series (done, 2026-12-26)

`Ising.explicit_highField_series_nearestNeighbour`: on `ℤ^ι`, couplings `K i ≥ 0`,
`μ n = 4⁻ⁿ (C(2n,n) - 2 ∑_{m=1}^n C(2n,n+m) c m)`, `c m` an explicit sum over subsets of
`[-(m-1), m-1]^ι`. For `ι = 3`, isotropic, this is the source's `2 C_n(y) / 4ⁿ` with `G m = -c m`;
`Ising.coeff_logDeriv_cayley_eq` is its theorem `C3` (independence of the side).

* Generic part: `Combinatorics/ClusterDecomposition.lean` (any weight on finite sets).
* Kept general: any dimension, anisotropic couplings, any finite abelian group with generators.
* Kept special: nearest neighbours. For another finite-range coupling the cube
  `[-(m-1), m-1]^ι` and the relation radius `2m` grow with the range; no caller yet.
* `Ising.exists_polynomial_highField_coefficient`: `μ n = (1 - y)ⁿ Q(y)`, the source's theorem
  `C8` (`B_n` is a polynomial), by the high-temperature expansion and Newton's recursion. Every
  dimension, isotropic couplings only.

## Duplicates and generalisations (audit of 2026-12-26)

- [ ] Tau Ceti upstream (newer than the pinned `4cab2744`) has `TauCeti.LatticeFieldTheory.leeYang`
  (any complex fields) and a general Asano contraction. When the pin is bumped, delete the private
  contraction in `LeeYang.lean` and derive the circle theorem and
  `sum_exp_ne_zero_of_re_field_pos` from it; keep the zero representation. Bumping needs approval.
- [x] The parabola bound of `LogSingularity.lean` now uses
  `exists_pos_forall_abs_sub_lt_le_neg_mul_sq`.
- [ ] `sq_deriv_le_of_nonpos_of_neg_le_deriv_deriv` (global) and the local `t'² ≤ K t` of
  `LogSingularity.lean` are two forms of one inequality; a local version of the former would cover
  both.
- [ ] Differentiation under the integral has several LML and Tau Ceti variants
  (`hasDerivAt_integral_of_continuousOn_of_ae_mem`, Tau Ceti's interval and compact support
  versions, `hasDerivAt_integral_of_norm_deriv_le`); unify on Tau Ceti's.
- [ ] `not_contDiffAt_two_integral_log` is two-dimensional. For `[-r, r]^d` the second derivative
  diverges only for `d ≤ 2`; state `d = 1` (rate `t^(-1/2)`) when a caller appears. `u x` and `u y`
  could be two different functions; no caller.
- [ ] `log (t + B u(x) + C u(y))` could be a general `t + Q(x, y)` with `Q` comparable to
  `x² + y²`; no caller.
- [ ] `exists_highField_series_of_tendsto` assumes finite graphs; higher-order interactions need a
  Lee–Yang theorem for them.
- [x] Explicit coefficients use Tau Ceti's `Finset.sum_subset_eq_iff` (Möbius inversion). Newton's
  identities (`Multiset.mul_esymm_eq_sum`) were not needed: the logarithmic derivative gives the
  power sums directly.
* Lee–Yang zeros of weights on `Sym2` bonds only: a version for an indexed family of bonds would
  remove the injectivity-of-bonds argument in `IsingExplicitSeries.lean`.
- [x] High-temperature expansion stated with site-dependent fields
  (`Ising.exists_sum_exp_eq_high_temperature`).
- [x] Root multiplicity under composition with any polynomial having a simple zero
  (`Polynomial.rootMultiplicity_comp_of_rootMultiplicity_eq_one`); Mathlib has the linear and the
  `expand` cases only.
- [x] The polynomial and recursion steps of the divisibility proof are model independent and live
  in `Analysis/Polynomial/NewtonRecursion.lean`.
- [ ] Divisibility for anisotropic couplings: it becomes a statement on total degree in several
  variables `y_i`; no caller, and the source is isotropic.
- [ ] Cluster theorem and divisibility are nearest-neighbour; finite range would enlarge the cube
  and the relation radius.
- [ ] `exists_boundary` (in `IsingHighTemperature.lean`) and the source computation in
  `IsingCurrent.lean` compute the same spin parity characters. The first is for sets of bonds and gives
  an even set of bounded size, the second for currents and gives the set by degrees. Compare with the
  Walsh basis of `SignSum` and merge if one is added for general finite sets.
- [ ] `Finset` Möbius transform in `ClusterDecomposition.lean` versus the partition cumulants of
  `Optimization/Renormalization` (`Finpartition.cumulantTransform`): related, different lattices.

## After C65 (27 December): generalizations and what was kept

- [ ] `tendsto_sInf_highField_partialSum` uses only: a convex even pressure with the series form, a quadratic bound
  below the threshold and a corner above it. A statement for a family of such pressures would give the same for any
  amenable transitive graph; kept on `ℤ^d`, where Tau Ceti's `β_c` and the sharpness results live.
- [ ] Anisotropic couplings along a ray `β K`: same proof once sharpness is stated for them.
- [ ] C65: each `β_N` is a root of `X_N β = a_N` (continuity of `X_N` from `exists_polynomial_highField_coefficient`).
- [ ] The source's running-minimum upper bounds `β_N √(1 - (N+1)^(-1/2))` for `β_c` need the lower bound
  `M ≥ √(1 - (β_c/β)²)`.
- [ ] `partition_nearestNeighbour_relabel` (private) is invariance of the partition function under a relabelling of
  the sites; `isingEnergy_comap` is its graph form. State it once for arbitrary couplings if a second caller appears.
- [ ] `apply_zero_le_of_convexOn` (a convex even function is minimal at `0`) and
  `exists_le_deriv_of_not_differentiableAt` (private, `IsingCriticalSeries`) are general convex analysis: move to
  `ForMathlib/Analysis/Convex` when a second caller appears; compare with `Analysis/Calculus/EvenKink`.

## After the bound `β_c(2) ≤ ½ log (1+√2)` (27 December): generalizations and duplicates

- [ ] Anisotropic couplings `K₀, K₁ > 0` on the line `β ↦ βK`: needs sharpness for them. Kept: equal couplings,
  because Tau Ceti's `β_c` has one parameter.
- [ ] `variance_sum_edges_isingEnergy_le`: equal couplings and no field; state it for couplings bounded by `β`.
- [ ] Replace `convexOn_of_tendsto_inv_mul_cgf` and `convexOn_of_tendsto_log_lintegral_exp` proofs by
  `TauCeti.convexOn_of_tendsto` where it fits (done for the two pressure lemmas of the Ising files).
- [ ] `lake lint` on many modules in one call is killed (exit 137) on a 16 GB machine; lint one module per call.

## The critical point in the plane: duplicates and generalisations (2026-12-29)

- [ ] `odd_column_seam` / `odd_row_seam`, `columnWalk` / `rowWalk` and the two decay lemmas in
  `IsingDualBox.lean` are mirror images. A transpose symmetry of the box would give one from the other.
- [ ] `primalSite`/`dualSite` are the same embedding up to a shift; a box of `ℤ²` with arbitrary corner
  would serve both. A dual box in higher dimensions is a plaquette model, not an Ising model.
- Reused: Tau Ceti `AddChar.map_sum_eq_prod` and `TauCeti.prod_symmDiff` for the seam product.
- [x] Ginibre's mixed inequality is proved for any compact group and `±1` characters
  (`MeasureTheory.abs_integral_tilted_character_cross_le`); the one-factor duplication lemma now
  follows from the two-factor one.
- [x] The surface-tension bound is proved on any finite graph with any disjoint closed walks
  (`Ising.sum_exp_seam_div_le_exp`); only the choice of walks uses the box.
- [ ] Surface tension: constant couplings `β` on the bonds. Couplings `t J_e` need the same proof with
  `min J_e` in the bound; no caller.
- [ ] Surface tension: state the converse bound as an infinite-volume surface tension
  `τ ≥ 2 ∫ M²` once a surface tension is defined.
- [ ] `hasDerivAt_log_sum_exp` (private, `IsingSurfaceTension`) is the derivative of a finite log
  partition function; compare with `Gibbs/LogPartition.lean` and the pressure derivative lemmas.
- [ ] `IsingDualBox.lean`: isotropic coupling. Anisotropic `K₀, K₁` need two dual couplings and sharpness
  on the line `β ↦ βK`.
- [ ] Planar duality is used for boxes only; `Ising.sum_exp_disorder_mul_sum_exp_eq` covers any pair of
  dual incidences, so other planar lattices (triangular and hexagonal) need only their boxes. No caller.
- [ ] `zmodTwoEquivUnits` and the spin change of variables `ZMod 2 ≃ ℤˣ` (private in `IsingDualBox`):
  `KramersWannier.lean` states spins in `ZMod 2`, the graph models in `ℤˣ`; restate the former in `ℤˣ`
  if a second caller appears.
- [ ] The box bonds and walks for rows and columns are two mirrored proofs; a transposition of the box
  would give one from the other.

## The largest eigenvalue of the row transfer matrix (2026-12-29)

`Ising.exists_pos_mulVec_rowTransfer`: done, and shorter than planned. No diagonalization is needed: Perron–Frobenius (Tau Ceti)
and the limit of `(1/m) log Z` (`Ising.tendsto_log_sum_exp_cylinder_div`) identify the eigenvalue
(`Matrix.exists_pos_mulVec_eq_smul_tendsto_log`, for any matrix with positive entries). `Ising.exists_walsh_top_eigenvector` then identifies the Perron eigenvector with the fermion pair state of
`Ising.exists_transfer_eigenvector` and writes every correlation `⟨σ_B⟩` of one row as `⟨x, P_B x⟩ / ⟨x, x⟩`, with the symmetric form `x = D(K₁/2) H v`.
The first version used `H⁻¹ P_B H` and a weighted string; the symmetric split removes both and gives `⟨x, A_j A_k x⟩ = -δ_jk`
for free in Wick's theorem. `Matrix.fermionPairState_annihilator` gives the annihilators of the pair state.

## To-dos from the duplicate searches of 2026-12-29

Searched with Octo (`repo:anhhuyalex/LML` and Mathlib), LeanExplore and `grep`. No duplicate of the new
declarations was found.

- [ ] `exists_transfer_eigenvector` belongs to the largest eigenvalue: use Tau Ceti's Perron–Frobenius,
  `Matrix.spectralRadius_eq_of_mulVec_eq_smul` (`LinearAlgebra/Matrix/PerronFrobenius/Positive.lean`).
  Do not reprove it.
- [ ] `exists_transfer_eigenvector` needs `K₁, K₂ > 0`. At `K₂ = 0` the vector used vanishes; another
  eigenvector of the block has a nonzero vacuum component. No caller.
- [ ] Generalize: the rows of the cylinder are cycles. For layers that are discrete tori (3D) the pair
  states do not diagonalize the transfer operator, so this route is kept two-dimensional.
- [ ] Compare `GasRecursion` with the belief propagation recursion on trees,
  `SimpleGraph.IsTree.lintegral_pairWeight` (`GraphicalModel/PairwiseTree.lean`): a lattice gas is a
  pairwise model, so the tree recursion for finite balls may follow from it.
- [ ] Generalize: `SimpleGraph.clusterWeight` needs a group only for translation invariance; a vertex
  transitive locally finite graph would do.
- [ ] Publish `subst_injective_of_ne_zero` (`InversionTranscendence.lean`) if a second caller appears.
- [x] Generalized `LinearIndependent.sum_elim_smul_swap` to any invertible `2 × 2` change of basis per
  index, over a domain (`LinearIndependent.sum_elim_smul_add_smul`).
- [x] `PerronGrowth.lean` now uses Tau Ceti's `Matrix.IsPrimitive.tendsto_inv_pow_smul_pow` in place of
  two private comparison lemmas. Tau Ceti's `PerronFrobenius/Growth.lean` gives only the upper and lower
  exponential growth of the entry sums, so the limit for any positive vector is not a duplicate.
- [ ] Generalize the growth lemma from positive to primitive matrices once Tau Ceti has a positive
  eigenvector for them; the convergence theorem used already holds for primitive matrices.
- [ ] Generalize: `Matrix.dotProduct_symmetric_pow_mulVec` with
  `Matrix.exists_pos_mulVec_eq_smul_tendsto_log` holds for any finite set of layer states, also for the
  layers of a 3D model. State it as one theorem when a 3D caller exists.
- [x] Closed: `linearIndependent_planeWave` no longer exists (29 December, `85aa82b85`). It was close to Mathlib's
  `AddChar.linearIndependent`.
- [ ] `momentum_vector_sq_add_sq_ne_zero` (private) is an instance of: an invertible real matrix keeps
  the sum of the squares of a nonzero real vector nonzero over `ℂ`.
- [ ] `Matrix.sum_symmDiff_mul_div_eq_det` takes a real state with complex annihilators; any field
  embedding in place of `ℝ → ℂ` would do.

## Duplicate and generalization pass, momentum determinant (2026-12-29)

Searched with Octo (`repo:anhhuyalex/LML`, Mathlib), LeanExplore (Tau Ceti, Mathlib) and `grep`.

- [x] The inverse plane-wave basis partly repeated `AntiperiodicMomenta.lean`, which already has the
  completeness relation. The inverse, the linear independence and the sum over pairs of momenta are
  now there, over any field; two private proofs in the Ising files are gone.
- [ ] `Matrix.of_dotProduct_majorana_eq_of_annihilate`: the matrix is `-cayley (i G)` for Tau Ceti's
  `Matrix.cayley` (`Analysis/Matrix/Cayley.lean`). Its unitarity gives that the two-point matrix is
  orthogonal. Not rewritten: Tau Ceti's transform is over `ℂ` and this statement is real.
- [ ] Mathlib's `skewAdjoint.isUnit_one_add_of_mem` needs `IsSymmetricStarRing`, which has no instance
  for real matrices. Offer that instance upstream and drop the private `det_one_add_ne_zero`.
- [ ] `planeWave_mul_diagonal_mul_apply` (an antiperiodic circulant with conjugate eigenvalues) is
  general; move it to `AntiperiodicMomenta.lean` when a second caller appears.
- [x] Kept (29 December): no convention limits file length, and a split would make some twenty private helpers
  public. The item was: `IsingCylinder.lean` has 1050 lines. Split the transfer-operator eigenvector from the
  partition function.
- [ ] `IsingCylinder.lean` and `IsingRowTransfer.lean` repeat the entries `a`, `b`, `c` of the momentum
  matrix in `let` chains. Share one notation or a structure for the pair coefficients.
- [ ] Higher dimensions: the determinant rests on the Jordan-Wigner transform of a one-dimensional
  row. For layers that are tori there is no quadratic form in fermions; kept two-dimensional.


## The 2D magnetization by transfer matrix (29 December)

- [x] McCoy and Wu's symbol from the row state, the limit of infinite width at every temperature, and
  Yang's value below `T_c` by the strong Szegő theorem (`IsingRowTransfer.lean`, `IsingWidthLimit.lean`).
- [x] (Equal couplings.) Identify `(1 - (sinh 2K₁ sinh 2K₂)⁻²) ^ (1/4)` with the square of the spontaneous magnetization
  `⟨σ₀⟩₊²` of the infinite-volume plus state (step 6c of the Atlas plan). Two facts are needed: the
  cylinder correlations converge to the free infinite-volume correlations as the width grows, and these
  tend to `⟨σ₀⟩₊²` as the distance grows.
- [x] The lower half, `(1 - sinh⁻⁴ 2β) ^ (1/4) ≤ ⟨σ₀⟩₊²` for `β > ½ log (1 + √2)`, by Griffiths' inequalities for two
  disjoint regions (`IsingYang.lean`, `TauCeti.rpow_le_sq_integral_spin_isPlusState`, 29 December).
- [x] The upper half, and so `⟨σ₀⟩₊² = (1 - sinh⁻⁴ 2β) ^ (1/4)` (`TauCeti.sq_integral_spin_isPlusState_eq`, 29 December).
  It did not need random-cluster duality. Lebowitz (1977): Ginibre's inequality for the plus and the free box controls the
  difference of any pair correlation by the differences on the bonds of a walk; these vanish where the pressure is
  differentiable in `β` (`IsingFreePlus.lean`, every dimension), and Onsager's formula gives differentiability
  (`IsingSquareFreePlus.lean`).
  - [ ] Generalise `tendsto_sub_integral_spin_mul_spin_of_differentiableAt` from pairs to all even sets of spins.
  - [x] In every dimension it gives free = plus pair correlations at all but countably many `β > 0`, by convexity of
    the pressure (29 December, `IsingBoxFreePlus.lean`). The square-lattice theorem is now a case of the box theorem,
    and the pressure hypothesis is only asked for at `β > 0`. Left: that the exceptional set is at most `{β_c}`
    (Aizenman, Duminil-Copin and Sidoravicius for `d = 3`), not formalized.
  - [ ] The square-lattice statements have `K₁ = K₂`.
- Refactors after the proof (29 December): the box identification in `IsingYang.lean` is now a case of
  `SimpleGraph.integral_tilted_isingEnergy_indicator_eq_comap`; Griffiths' first inequality is
  `SimpleGraph.integral_tilted_isingEnergy_nonneg`; the partition function under graph isomorphisms is
  `SimpleGraph.integral_exp_isingEnergy_iso`; the exhaustion by cubes is Tau Ceti's `Pi.tendsto_Icc_neg_natCast_atTop`.
- Left to generalise:
  - [x] One coupling per direction, in fact any translation invariant `J ≥ 0` positive in the coordinate directions
    (`tendsto_sub_integral_spin_mul_spin_coupling_of_differentiableAt`, 1 January 2027). 
  - [x] Square lattice with `K₁ ≠ K₂ > 0`: free = plus off the line `sinh 2K₁ sinh 2K₂ = 1`
    (`tendsto_sub_integral_spin_mul_spin_square_anisotropic`, 1 January 2027).
  - [x] Yang with `K₁ ≠ K₂ > 0`, `sinh 2K₁ sinh 2K₂ > 1`: the squared plus magnetization of large boxes
    (`tendsto_sq_squareBoxMagnetization`, 1 January 2027). The equal-coupling theorem is now its corollary.
  - [ ] It takes the volumes to be finite subsets of `ℤ^d`. The argument uses a graph with a free-of-boundary vertex
    set, translations and bounded degree: state it for a Cayley graph of an amenable group when a second lattice is needed.
  - [ ] `IsingRandomClusterInfinite.lean` has its own `monotone_box`; compare with Tau Ceti's box lemmas.
  - [ ] The graph isomorphism `Δ ≃g Δ + u` of the lattice is written where it is used; name it if a third user appears.
  - [ ] `IsingEnergy.lean` is near 850 lines: split the comparison inequalities from the relabelling lemmas when next extended.
- To generalise (searches of 29 December with Octo and LeanExplore found no duplicate of the new lemmas):
  - [ ] Unequal couplings: identify the limit with the magnetization of an infinite-volume plus state. Kept as a limit
    of boxes: `IsPlusState` takes one `β`. `K₁ < 0` or `K₂ < 0` follows by flipping a sublattice; not formalized.
  - [ ] `IsingYang.lean` is near 860 lines: split the cylinder geometry from the theorem when next extended.
  - [ ] The identification of a box inside a finite graph with the lattice box (`integral_spin_plus_eq_lattice_box`) holds
    for every `d`; make it public when a second caller appears.
  - [ ] The cylinder graph is given by its set of bonds; it is the box product of a cycle and a path. Restate with
    `SimpleGraph.boxProd` if a second user of the cylinder appears, or in higher dimension (torus × path).
  - [ ] `IsingEnergy.lean` has `SimpleGraph.integral_spin_mul_spin_le_mul_plus` for two spins; the same proof should give
    two correlation functions supported in the two regions.
- Kept: `K₁, K₂ > 0`. The width limit uses the finite-width determinant, proved with `tanh K₂ ≠ 0`; the
  cases `K₁ = 0` or `K₂ = 0` are one-dimensional.
- [ ] `IsingRowTransfer.lean` has about 950 lines; split the traceless-part lemmas when next extended.

## Vanishing magnetization at `β_c` in `d = 3` (started 29 December)

Source: Aizenman, Duminil-Copin and Sidoravicius, *Random currents and continuity of Ising model's spontaneous
magnetization*, Comm. Math. Phys. 334 (2015). The 3D repository proves it in 205 files and 36,000 lines; LML formalizes it
in its own generality, in steps.

- [x] Cauchy–Schwarz inequality of the Gaussian kernel, any two measure spaces (`GaussianDomination.lean`).
- [x] Gaussian domination on any finite set of bonds with enough reflections (`SimpleGraph.BondReflection`), for any
  finite single-site measure and any vector-valued spin.
- [x] The reflections of the torus `(ℤ/2nℤ)^ι` (`TorusGaussianDomination.lean`).
- [x] The infrared bound (`InfraredBound.lean`): Gaussian domination is the sub-Gaussianity of `∑_b ⟪∇_b φ, g b⟫`, for any
  reflective bond set; then the bound for eigenfunctions of the Laplacian, for characters of a finite abelian group, and
  on the torus: `E |φ̂(χ)|² ≤ |G| ‖v‖² / λ(χ)`.
- [x] The magnetization of a set of sites on a Cayley graph with enough reflections (`IsingInfrared.lean`): its second
  moment is at most `(|A|/|G|)²` times that of the total magnetization plus the nonzero Fourier modes.
- [x] Uniformly in the side of the torus, for `d ≥ 3`: splitting the momenta at `δ`, the second moment of `∑_A σ` is at most
  `(|A|/|G|)² E(∑σ)² + |A|/(4βδ²) + d 3^(d-1) δ^(d-2) |A|² / (2^(d+1) β)` (`LatticeSum.lean`, `IsingCriticalDecay.lean`).
- [x] Free box correlations are at most torus correlations, and a set with flux below `1` bounds the susceptibility of
  large tori (`IsingTorusComparison.lean`).
- [x] **The critical free two-point function decays on average for every `d ≥ 3`**
  (`IsingCriticalDecay.lean`, `integral_sq_sum_spin_criticalBeta_le`), with explicit constants.
- [x] **The spontaneous magnetization vanishes and the Gibbs measure is unique at `β_c` for every `d ≥ 3`**
  (`IsingContinuity.lean`, 29 December). Parts:
  - [x] Trifurcation points of a finite graph are at most its boundary points (`Trifurcation.lean`).
  - [x] No three infinite clusters for a translation-invariant, insertion-tolerant bond percolation on `ℤ^d`, without
    ergodicity (`BurtonKeane.lean`).
  - [x] At most one infinite cluster under ergodicity (`measure_two_infinite_clusters_eq_zero`).
  - [x] The double current of a finite graph with fields (`Gibbs/IsingDoubleCurrent.lean`).
  - [x] No percolation from vanishing average connections, for a sequence of percolations
    (`Percolation/NoPercolation.lean`).
  - [x] Application (`IsingContinuity.lean`): average the double currents of the boxes of radius `2k` over the
    translations by the box of radius `k`.
  - This route replaces the two steps planned before (infinite-volume sourceless currents with their existence and
    ergodicity, and the limit of the switching identity). Averaging over translations gives invariance in the limit,
    Burton–Keane needs no ergodicity to exclude three clusters, and two clusters are harmless for the second moment.
    Not proved, because not needed: existence and ergodicity of the infinite-volume currents, and uniqueness of the
    infinite cluster for them.
- Kept: the bonds carry the Gaussian weight `exp (-‖φ x - φ y‖² / 2)`; the inverse temperature is absorbed into `φ`.
  Long-range couplings (for which reflection positivity also holds) are not treated.
- Duplicates and generalizations found (29 December):
  - [ ] Tau Ceti's `adjMatrix_addCayley_mulVec_addChar_eq` is the eigenvector identity for a symmetric step set without
    double edges; `InfraredBound.lean` needs a family of steps, with multiplicity (the torus of side 2 has double
    bonds), and coefficients in a vector space. A common lemma for the Laplacian of a multiset of steps would serve both.
  - [ ] Tau Ceti's `integral_exp_neg_mul_sq_norm_sub_prod` is the Fourier identity of the Gaussian kernel for two
    measures; ours allows signed weights, two different spaces and a shift. Offer the general form upstream.
  - [ ] The Cauchy–Schwarz inequality is stated for real weights and the Gaussian kernel; it holds for every
    positive-definite translation-invariant kernel (Bochner), with `stdGaussian` replaced by the spectral measure.
  - [ ] In `AddChar.sum_sum_sub_eq_sum_norm_sq_mul` the inner double sum is `|G|` times a Fourier coefficient of the
    kernel (Tau Ceti `AddChar.star_dotProduct_circulant_mulVec`); a statement with that coefficient, next to Tau Ceti's
    circulant file, is an upstream candidate. Kept here: the double sum, which is what the infrared bound controls.
  - [ ] `integral_sq_sum_spin_le_of_bondReflection` is stated for indicator weights; real weights on the sites have the
    same proof. No caller yet.
  - [ ] `integral_tilted_isingEnergy_indicator_eq_comap` builds the induced-image isomorphism inline; it relies on the
    definitional value of the map, which `exists_induce_image_iso` gives only propositionally. Kept.
  - [x] Closed: `continuous_integral_isingEnergy` is replaced by `SimpleGraph.continuous_integral_tilted_isingEnergy`. It was a finite-volume case of continuity of tilted averages;
    `continuous_integral_tilted_of_isFiniteMeasure` needs bounds uniform in the parameter. A locally uniform version
    would cover both.
  - [ ] `measure_three_infinite_clusters_eq_zero` uses `ℤ^d` only through the cube and shell counts; it holds on any
    amenable transitive graph with a Følner sequence. No caller yet, so kept on `ℤ^d`.
  - [ ] `NoPercolation.lean` and `IsingContinuity.lean` use `ℤ^d` through boxes: translation almost preserves a
    box, a finite set sits in a box, and the box is connected. The natural generality is an amenable transitive graph
    with a Følner sequence (Tau Ceti `HasFoelnerSets`, Mathlib `IsFoelner`). No caller yet, so kept on `ℤ^d`.
  - [ ] `BurtonKeane.lean` has private `measurable_adj`, `measurable_reachable`, `measurable_infinite`; Mathlib's
    `SimpleGraph.measurable_adj` and Tau Ceti's `measurableSet_setOf_reachable`,
    `measurableSet_setOf_supp_infinite` cover them.
  - [ ] `sq_sum_measureReal_le` and `limit_map_le` (private, `NoPercolation.lean`) are model-independent; make them
    public when a second caller appears.
  - [ ] The free two-point function is nonnegative (`integral_spin_mul_spin_nonneg`, private in
    `IsingContinuity.lean`); make it a public lemma of `IsingEnergy.lean` for any field `h ≥ 0`.
  - [ ] The infrared bound uses characters; a statement for any orthonormal eigenbasis of the bond Laplacian would
    cover non-abelian Cayley graphs.

## Critical point of `ℤ^d` (1 January 2027)

- [x] `1/(2d) ≤ β_c(d)` and, for `d ≥ 3`, `β_c(d) ≤ ∫ dθ/λ(θ)` (`IsingCriticalBounds.lean`, roadmap step 55).
- [x] `β_c(3) ≤ 0.2528` (`LatticeGreenFunction.lean`): return probabilities, Domb recurrence in the kernel,
  Gaussian tail.
- [x] `β_c(d) ≥ artanh(1/(2d-1))` (`IsingFisher.lean`); Tau Ceti has `artanh(1/(2d))`.
- [ ] Sharper lower bound: a flux criterion on a larger finite set, with a certified computation.
- [ ] Fisher's bound as a sum over self-avoiding paths, and with fields of one sign.
- [ ] The Green function bound for other `d ≥ 3`: `integral_sum_cos_div_pow_le` and
  `lintegral_inv_eigenvalue_le_tsum` hold for every `d`; the head needs the walk counts in that `d`.
- [ ] `integral_exp_neg_mul_one_sub_cos_le` asks `t ≥ 64`, which the constant `1/10` of the caller uses.
  A Bessel function library would state it for `I₀`.
- [ ] Integrability of `1/λ` for `d ≥ 3`. The bound is stated with a lower integral, so it is not needed.
- [ ] `tendsto_sum_fin_div_pow_integral` takes the right endpoints of the cells; tagged points need
  uniform continuity. No caller.

## Checklist against `Atlas_3D_Ising_reuse_plan.md` (29 December)

Every result of the two indexes and of "New work" in that plan. Tau Ceti roadmap items (to-dos 1–3, 5, 10) are out
of scope.

| Result of the source | In LML |
| --- | --- |
| Onsager, equal couplings; `K₁, K₂ ≥ 0` | `Ising.tendsto_log_partitionFunction_square_div` (all real couplings) |
| Limit exists, not analytic at `β_c` | `Ising.not_contDiffAt_two_of_tendsto_pressure` |
| Peierls bound on `ℤ²` | `IsingCriticalBeta.lean`, every `d ≥ 2`; sharp value `isingCriticalBeta_two_eq` |
| Sharpness: exponential decay, mean-field lower bound | `IsingSharpnessLattice.lean`; the constant of the lower bound is smaller than the source's |
| `β_c` = random-cluster critical point | `IsingRandomCluster.lean` |
| Lee–Yang on finite graphs; Lee–Yang measure of the pressure | `LeeYang.lean`, `Ising.exists_leeYang_measure` |
| GHS; Griffiths I and II | `IsingDifferentialInequality.lean`, `IsingEnergy.lean` |
| DLR states; uniqueness when plus = minus | Tau Ceti `existsUnique_isIsingGibbs_iff_integral_spin_eq_zero` (`Gibbs/Ising/Magnetization.lean`) |
| 1D chain by transfer matrix | `IsingChain.lean`, `TransferMatrix.lean` |
| Yang's magnetization, `β ≥ 0` (Atlas fork) | `TauCeti.IsPlusState.sq_integral_spin_two` (equal couplings, plus state) |
| Critical magnetization zero and continuous, `d ≥ 3` | `TauCeti.continuousAt_integral_spin_criticalBeta` (also `d = 2`) |
| 3D pressure series in a field | `Ising.explicit_highField_series_nearestNeighbour` |
| Bounds converging to `K_c` | `Ising.tendsto_sInf_explicit_partialSum` |
| Differential transcendence (paper I; C69) | the table of Stage 2 above |
| Interval arithmetic | skipped: LML has its own |
| 4D triviality, conformal invariance | open mathematics or not in any source repository; not attempted |

Items 6, 6a and 6b of that plan are closed (29 December): Yang's formula is proved independently of the fork
(`TauCeti.IsPlusState.integral_spin_two`). The two "sharper Peierls bound" steps above are
superseded by `β_c(2) = ½ log (1 + √2)`.

Duplicates and generalizations (29 December, after the continuity results):

- [x] Three proofs that a finite-volume Ising expectation is continuous in its parameters are now one lemma,
  `SimpleGraph.continuous_integral_tilted_isingEnergy` (`Gibbs/IsingEnergy.lean`), for any continuous family of
  fields and couplings.
- [x] Done, LML's copy is deleted and the pin contains the theorem: Tau Ceti (`Probability/Gibbs/Ising/Magnetization.lean`) has `existsUnique_isIsingGibbs_iff_integral_spin_eq_zero` under the same name as LML's, and
  right-continuity of the plus magnetization in the **field**.
  Ours in `β` (`continuousWithinAt_integral_spin_Ici`) is the complementary statement.
- [ ] Right-continuity in `β` is stated for `σ₀`. It holds for every increasing local event, by the same proof
  (compare Tau Ceti's `IsPlusState.continuousWithinAt_integral_field`). No caller yet.
- [ ] Right-continuity jointly in `(β, h)`: same proof. No caller yet.
- [ ] Continuity at `β_c` has equal couplings. Anisotropic ones need sharpness and the infrared bound for them.
  (Yang's formula has unequal couplings since 1 January: `exists_plusState_square_yang`.)
- [ ] The double current and `NoPercolation` take any couplings `J ≥ 0`; the application takes nearest neighbours.
  Finite-range and summable reflection-positive couplings need the infrared bound for them.
- [ ] `IsingContinuity.lean` is near 900 lines: split the general theorem (decay implies no magnetization) from the
  results at `β_c` when next extended.


### Theorem 2.1 of paper I (arXiv:2612.02396), 2026-12-29

- [x] The transcendence criterion of Section 2.4, without the Ising model: `PoleTranscendence.lean`. It reuses
  `TauCeti.RationalSpecialization.regularSubring` and shares `coeff_aeval_eq_neg_sum` and the minimal degree
  lemmas with `DifferentialTranscendence.lean`.
- [ ] The pole analysis (Proposition A.1, Lemmas A.2–A.6), in this order. In Lean: Lemma A.6 and the spectral step of Lemma A.2.
  1. [x] Lemma A.6, the product formula (29 December): `TreeWeakOrder.lean` (tree posets, in `ℝ≥0∞` and any
     commutative ring) and `OddTreeAmplitude.lean` (`SimpleGraph.IsTree.treeAmplitude_eq_prod`). The variables live
     on the arcs, not on the events. The duplicate search found `SimpleGraph.branch` already in LML, so the size
     lemmas went to `SimpleGraph/Branch.lean`, with `disjoint_branch` and `branch_union_branch` moved there from
     `PairwiseTree.lean`. Kept: degrees one or three (the six order identity at a vertex needs it), a field for
     `ζ` (the formula has inverses). Tau Ceti has Stanley's P-partition theory (`pPartitionMvGenFun`, a sum over
     linear extensions) but no product formula for trees.
  2. Lemma A.2 (stabilization). The spectral step is done without analysis (29 December):
     `DominantEigenvalue.lean`, `LogPowApply.lean` (affine dependence of the logarithm on the length, any matrix),
     `ConvolutionPow.lean` and `IsingHighTemperatureTransfer.lean` (the transfer matrix for any flips in a finite
     abelian group). Placement count: `BoxTranslates.lean`, any finite number of directions. The layer sum
     is the even subgraph sum of the box (`sum_longitudinal_eq_sum_cylinder`). The box difference is done in
     `LatticeBondCluster.lean`: for any translation invariant weight which factorizes over sets of bonds with no
     common site, the alternating sum over the boxes of sides `n_i` and `n_i - 1` of a coefficient of `log Z` does
     not depend on `n`. **Lemma A.2 is done** (`IsingBulkCoefficients.lean`,
     `Ising.exists_transverse_stabilization`, any number of transverse directions, one variable per direction).
     Not yet proved: that the constant of the box difference is the limit per site of the coefficient of `log Z`;
     Theorem 2.1 only uses the box difference.
     Pass on the Lemma A.2 files (29 December, Octo, LeanExplore, grep): `Finset.sum_powerset_union` of Tau Ceti
     replaces a proof by hand. Kept: the parity of a set of lattice bonds and the box bonds are written as local
     notation in both `LatticeBondCluster.lean` and `IsingBulkCoefficients.lean` (no one line definitions). To do:
     the even subgraphs of `IsingBulkCoefficients.lean` and of the graph high temperature expansion use two
     encodings of parity; no caller needs them to agree yet. The cluster file is specific to `Z^iota`; any
     lattice with a free translation action would do, but there is no second caller.
     Lemma A.3, algebraic core done (`BlockDiagonalization.lean`): `existsUnique_exp_conj_mem`, the conjugator
     `exp S` with `S` off block diagonal exists and is unique in any nilpotently filtered `Q`-algebra. No
     Baker-Campbell-Hausdorff series: uniqueness will give `S(A disjoint union B) = S_A tensor 1 + 1 tensor S_B`,
     hence additivity of the logarithm and, by Moebius inversion, connected supports. Still to do: the instance
     (matrices over power series modulo degree `> 2m`, blocks = states with charge in `rZ`, coefficients regular at
     the root of unity), that tensor step, and the degree bound `m` for a resonant transition.
     Done since (`MatrixBlockDiagonalization.lean`): the matrix instance over a nilpotent ideal and the tensor step
     (`Matrix.existsUnique_exp_conj_charge`, `Matrix.exp_conj_charge_kronecker`). Left: the Ising instance, the
     Moebius step to connected supports, and the degree bound.
     The graph theoretic core of the degree bound is done (`ConnectedDegree.lean`); it still needs the
     charge inequality `2 r |h| <= |boundary|` and the connected supports.
     Naturality and the gauge action are done (`exp_conj_charge_map`, `map_eq_of_exp_conj_charge`): killing
     variables and the boundary multigrading are the two instances, with Tau Ceti's `Units.conjRingEquiv`.
     The transfer matrix instance is done (`ConvolutionBlockDiagonalization.lean`): the existing high
     temperature matrix is `diagonal d * M` with `M` a convolution matrix, so no `artanh` change of variables is
     needed. Left for Lemma A.3: the coefficient ring (polynomials modulo degree `> 2m` over the functions regular
     at the root of unity), the reading of the grading on coefficients, connected supports, and the degree bound.
     Grading on coefficients done (`ConvolutionBoundaryGrading.lean`), for any ring presented as the truncated
     polynomials and any abelian state group, by comparing two maps into its group algebra. Lean note: state such
     results over an abstract presentation `pi`; with the quotient ring itself inside `AddMonoidAlgebra` the
     elaborator times out.
     Connected support done (`ConvolutionIndependence.lean`), in the form: for states `H1 x H2` no monomial mixes
     the two bond families. Left for Lemma A.3: apply it to a disconnected edge set of a finite graph (kill the
     variables outside the support and split the sites), then the degree bound from grading and
     `ConnectedDegree.lean`. Cleanup done: `M - 1` in `I` and the nilpotence of the truncation ideal are one lemma each
     (`convolution_sub_one_mem`, `Ideal.map_pow_eq_bot_of_le_ker`).
     The degree bound concerns the paper's generator `W' = log (d^-1 N)`, not `S`: `N` of a product is a tensor
     product and does mix the families. Done in `NormalFormGenerator.lean`: `W'` is additive over tensor products,
     natural and gauge covariant. Left: the monomial statements for `W'` (grading and no mixing), then the bound.
     Both monomial statements are done for `W'`. Left for the bound: apply the no mixing statement to a
     disconnected edge set of a graph, and add the charge inequality to `ConnectedDegree.lean`.
     Transport to arbitrary states and bonds done (`ConvolutionConnectedSupport.lean`). Left: instantiate on a
     graph (states `V -> ZMod 2`, `d = p ^ |s|` with `p ^ 2 = q`, charge `|s|` mod `2 r`, which is additive over a
     splitting of the sites, unlike `|s| / 2`), then the charge inequality.
     Duplicate and generalization pass (29 December, Octo, LeanExplore, grep), on the resonant normal form:
     - Done: Tau Ceti's `Matrix.kroneckerOneAlgHom`, `Matrix.oneKroneckerAlgHom` and `Units.conjRingEquiv`
       replace four hand built homomorphisms; one lemma for the nilpotence of `d^-1 N - 1` (five copies); one
       lift between truncated polynomial rings (`MvPolynomial.exists_truncation_hom`, three copies); the charge
       needs only a cancellative addition and the splitting theorem only finite, not enumerated, factors.
     - Kept: states a finite abelian group and `d` scalar on a commutative ring (no other caller); `Q`-algebra,
       used by `exp` and `log`. Mathlib's `Ideal.Quotient.lift` needs the quotient ring itself; the abstract
       presentation is what keeps elaboration fast.
     - Open: the hypotheses "unit differences of `d` after a homomorphism" are reproved in four places in three
       lines each; a general block structure (`S` preserving any idempotent splitting) would give the tensor and
       transport statements at once (no second caller).
     Pass on this file (29 December): the degree by degree solving is stated for filtered abelian groups. Kept:
     `Ideal.exp_sub_one_mem` of Tau Ceti is for ideals, the private lemma here for a filtration step;
     `TauCeti.existsUnique_formalBlockSplitting` is the differential equation analogue, with Sylvester equations.
     Open: derive `Matrix.exists_isIdempotentElem_of_map_eq_single` (projector of the dominant eigenvalue) from
     the block diagonalization; replace the `Q`-algebra and `exp` by a Cayley transform (no caller).
     Duplicate and generalization pass (29 December, Octo, LeanExplore, grep):
     - Done: the walk formula holds for any finite type of one step configurations with a flip map
       (`pow_convolution_fiber_apply`), and the reduction to a projector is a fact about convolution matrices
       (`map_convolution_eq_single`). `mem_span_range_X_iff` of Tau Ceti replaces a private lemma.
     - Related, kept: `Matrix.pow_succ_apply_eq_sum_prod` of Tau Ceti sums over interior vertices, not steps;
       `MvPowerSeries.coeff_subst_sub_subst_mem` would also give `coeff_logOf_eq_of_sub_mem_pow`, not shorter.
     - Open, no caller: several eigenvalues near one (a block projector) in `DominantEigenvalue.lean`; walk
       formulas over noncommutative groups; `BoxTranslates.lean` over products of other discrete orders.
     - Degree bound of Lemma A.3 (29 December): `IsingResonantDegree.lean`, for every finite set of sites and
       bonds and every modulus `m`; the graph part is `Finsupp.hammingNorm_weight_boundary_le_degree_add_one`.
       Searched Octo, Tau Ceti and LML for the boundary bound and for the splitting of the Hamming norm: none.
       (LeanExplore returned 502.) The splitting of the Hamming norm stays private: one caller.
     - To do: `IsingCylinder.lean` has the spin transfer matrix, the Fourier conjugate of the high temperature one.
       Prove the conjugacy instead of keeping the two unrelated.
     - To do: `IsingChain.lean` is the one site layer; a chain with any finite spin space is `trace_list_ofFn_prod`
       plus `DominantEigenvalue.lean`.
  3. Lemma A.3 (resonant normal form). The paper uses the Baker–Campbell–Hausdorff series for connected support.
     Possibly avoidable: set the variables outside a disconnected support to zero, so that the operators factor as a
     tensor product and the logarithm has no mixed term. To be checked on paper first.
  4. Lemmas A.4, A.5 and Proposition A.1 (witness tree `W_r`).
     - Lemma A.4, algebraic core done (29 December): `Matrix.apply_eq_weakOrderSum_of_mul_eq_mul`, with a shorter
       proof than the source (one column of `T V = V N` instead of two Schur complements).
     - Lemma A.4 in the normal form done (29 December): `Matrix.exists_exp_conj_apply_eq_weakOrderSum`
       (`ConvolutionTreeNormalForm.lean`), over `R[x] / (x_e^2)`. Searched Octo, Tau Ceti and LML for the
       square zero quotient: none; its helpers stay private, one caller.
     - Lemma A.4 on a tree done (29 December): `IsingMinimalTransition.lean`, for every all odd tree and every
       primitive root; `treeAmplitude_eq_prod` then gives (A.5) when the degrees are 1 or 3. The vertex set is
       that of the tree; A.5 needs the transport to the sites of a grid (the other spins stay empty), and
       uniqueness of `S` to compare with the normal form of the whole grid.
     - Lemma A.5, the resolvent step done (29 December): `Matrix.eigenvalue_sub_second_order_mem_pow`, any
       ideal, replacing the formal resolvent series. Searched Octo and LML: only Hensel existence
       (`DominantEigenvalue.lean`). Left for A.5: the normal form of the grid over the functions regular at
       the root of unity; `N s 0 in I ^ m` for resonant `s` (degree bound); zero couplings to the other
       states; then apply the lemma over the fraction field and read the residue.
     - Degree of the entries of `N` done (29 December): `Matrix.conj_apply_mem_pow_of_resonant`, through the
       new `Matrix.subalgebraOfSubmodules` (generic; not in Mathlib, Tau Ceti or LML). Left for A.5: the residue
       identity over the fraction field, the eigenvector of the grid from Lemma A.2, and the tree transport.
     - The residue identity done (29 December): `Matrix.mul_eigenvalue_sub_sum_hammingNorm_mem_pow`
       (`IsingFirstResidue.lean`), for any bond set, over any ring `B` with an eigenvector. Left for A.5: the
       instance over the rational functions, that is the ring `R` of functions regular at the root of unity, the
       eigenvector of the grid over the fraction field from Lemma A.2, and the tree transport.
     - The eigenvector (29 December): `Matrix.exists_mulVec_eq_smul_of_isUnit_sub` from the block
       diagonalization, and `Matrix.eigenvalue_sub_mem_pow_of_isUnit`. The stabilization theorem now exports
       the eigenvector of its `μ`, and `MvPowerSeries.eq_of_mulVec_eq_smul_of_map_eq_single` shows that any
       other eigenpair near the vacuum has the same eigenvalue. So the eigenvalue of the rational normal form is
       the `μ` of A.2 once its expansion at `q = 0` is an eigenvalue of the power series transfer matrix.
     - The first residue done (29 December): `Matrix.exists_eigenvalue_first_residue`, for any ring `R`, field
       `K` and residue ring `k`. Left for A.5: the instance `R` = `RationalSpecialization.regularSubring ζ`
       (Tau Ceti), `p` = `RatFunc.X`; then the couplings `N 0 s` at `ζ` as tree amplitudes on the grid.
     - Duplicate pass (29 December, after step (2)): `Matrix.log_apply_mem` moved next to
       `Matrix.exp_apply_sub_one_apply_mem`. To do: the proofs of these two and of
       `diagonal_inv_mul_exp_conj_sub_one_mem` all map the matrix to the quotient by `I`; one lemma on
       `IsNilpotent.exp`, `log` and `RingHom.mapMatrix` modulo an ideal would serve the three. The boundary
       lemmas of `ConnectedDegree.lean` are for edges with two ends; hyperedges are kept out, no caller.
     - Step (2) below done (29 December): `Matrix.tree_of_coeff_coupling_ne_zero`
       (`IsingResonantCoupling.lean`), over the ring `R`, so it applies before evaluating at the root. Steps (3)
       and (4) remain.
     - The couplings at the root of unity. (1) `g N` over `k` is the normal form
       with weight `ζ`, a primitive root of order `m + 1 = 2 r`, by uniqueness. (2) In degree `m` a monomial of
       `N 0 s`, `|s| = 2 r`, must be the edge set of an all odd spanning tree of `s`. (3) Its coefficient is that
       of the normal form of the tree alone (set the other variables to zero, the other spins stay empty).
       (4) Lemma A.4 there gives the tree amplitude; its `ζ` of order `r` is the square of the one here.
     - Step (3) done (29 December): `Matrix.coeff_coupling_eq_weakOrderSum`, for a bond set `F` whose
       subsets have distinct boundaries. Next: that hypothesis holds for a connected set with one site
       more than bonds; then the sum over trees in `N 0 t` and the first residue over `k(p)`.
     - Done (29 December): distinct boundaries of trees (`Finsupp.injOn_sum_boundary_powerset`), the sum
       over trees (`Matrix.coupling_sub_sum_trees_mem`, for `N t 0`), and `N 0 t = N t 0` at resonance
       (`Matrix.weight_mul_normalForm_symm`), so the first residue is a sum of squares. Next: the
       instance over `k(p)`, then nonvanishing of that sum.
     - Done (29 December): equation (A.6), `SimpleGraph.IsTree.exists_pos_treeAmplitude_exp`. Next for
       nonvanishing: the sum of weak orders of a bond set `F` is `treeAmplitude` of the graph of `F`.
     - Done (29 December): that bridge and the sign for bond sets
       (`Finset.exists_pos_weakOrderSum_boundary_exp`). Next: the instance over `k(p)`, then the bulk
       coefficient of grade `(r, r - 1)` from translation classes of the zigzag trees.
     - Done (29 December): the instance over `k(p)`, Lemma A.5 (A.7)
       (`Matrix.exists_eigenvalue_first_residue_sum_trees`).
     - Done (29 December): the sum of squares stays nonzero with one variable per direction
       (`Matrix.coeff_aeval_sum_sq_trees_ne_zero`, any lattice with at most four bonds per site). Next:
       (a) a zigzag tree in the grid for each `r`; (b) match the eigenvalue with bond variables to the
       transverse series `μ m` of `exists_transverse_stabilization`; (c) the box difference counts each
       translation class once; (d) apply the criterion.
     - Done (29 December): caterpillars are all-odd trees (`Finset.exists_allOdd_tree_of_caterpillar`),
       the combinatorial half of (a). Left of (a): place the caterpillar in the grid.
     - Done (30 December): (a), with a comb instead of the zigzag
       (`Ising.coeff_aeval_sum_sq_trees_grid_ne_zero`, grade `(r, r - 1)`, any set of sites containing
       `[0, r] × [0, 1]`). Left: (b), (c), (d). The bonds are an abstract finite type: stating the theorem
       over the filtered set of pairs made elaboration time out.
     - Done (30 December): (b) (`Ising.coe_coeff_eigenvalue_eq`). The uniqueness of the vacuum eigenvalue now
       covers matrices which are diagonal modulo the ideal; the earlier case is derived from it. Left: the
       instance on the cross sections `E[m]` of `exists_transverse_stabilization`, (c), (d).
     - Done (30 December): (c) on one lattice (`Matrix.sum_neg_one_pow_coeff_aeval_sum_sq_trees_ne_zero`).
       No translation class count: all terms have the same sign. Left for the bulk residue: (i) carry the tree
       sums of each smaller cross section into the large one; (ii) the coefficient of `log μ` differs from that
       of `μ` by regular terms; (iii) then (d).
     - Duplicate pass (29 December): the matrix algebra cut out entry by entry had three versions (a charge
       grading in `MatrixBlockDiagonalization.lean`, a monomial boundary grading in
       `ConvolutionTreeNormalForm.lean`, a family of ideals). All three are now `Matrix.subalgebraOfSubmodules`
       (`SubmoduleFamily.lean`). The sum over the edge sets of a given boundary now reuses
       `Finset.map_sum_filter_prod_eq_ite`.
- [x] Duplicate pass (30 December): a private inclusion–exclusion lemma repeated Mathlib's
  `Finset.inclusion_exclusion_sum_inf_compl`, and the last step of the logarithm lemma repeated Tau Ceti's
  `coeff_logOf_eq_coeff`; both replaced. The indicator lemmas moved to `InformationTheory/HammingSingle.lean`
  with arbitrary nonzero values. The logarithm lemma is stated for arbitrary variables and any pair of series.
- [ ] Generalize `curryRingHom` from one variable of `Fin (n + 1)` to `MvPowerSeries (σ ⊕ τ) R ≃+*
  MvPowerSeries σ (MvPowerSeries τ R)`; `MvPowerSeries.finSuccEquiv` would be a special case. Kept for now:
  one caller, which separates the longitudinal variable.
- [x] One cross section (30 December): `exists_coeff_logOf_eigenvalue_first_residue` gives the pole of
  `log μ` at degree `2m`. The pole-to-logarithm step is stated for any series and any polynomial with a
  simple root. Remaining: transport of the tree sums of smaller cross sections into the large one, the bulk
  pole (Proposition A.1), the criterion (d), and the transfer to the other three series.
- [x] Bulk coefficients (30 December): the box theorem needs side `i` larger than the exponent of the
  variable of direction `i` only, not than the degree. So one cross section serves every longitudinal degree
  in a fixed transverse degree, which the bulk pole needs. The paper states the degree condition.
- [x] Proposition A.1 (30 December): `Ising.exists_bulk_coeff_rational_with_pole` (`IsingBulkPole.lean`).
  Tree sums of the smaller cross sections are carried into the large one by `IsingResonantEmbedding.lean`.
  Kept: transverse dimension two (the sign of the product formula needs at most four bonds per site) and the
  field `ℂ` (positivity at `exp (π i / r)`); other characteristic zero fields by an embedding, when needed.
  Left for Theorem 2.1: apply `algebraicIndependent_of_forall_exists_pole`, then transfer to the other series.
- [x] Duplicate pass (30 December): the order bound on the tree sum existed twice; kept
  `Matrix.sum_trees_mem_pow`. The extension by zero norm lemma moved to `HammingSingle.lean`.
  LeanExplore timed out, so Tau Ceti was searched in the local tree only.
- [x] Theorem 2.1 for `F(p², u)` (30 December, `IsingHighTemperatureTranscendence.lean`), `p = tanh K₁`, `u = tanh K⊥` (the paper has `q = p²`; independence in the
  `p` derivatives over `ℂ(p, u)` gives it in the `q` derivatives). Criterion:
  `RatFunc.algebraicIndependent_of_forall_exists_pole` with `T j` the bulk coefficient of transverse degree
  `2 j`, `n = 2 N + 1`, and `S` the primitive roots of unity of order `2 (N + 1)`.
  1. Let `Ising.exists_pole_of_far_faces` take `dir : E → Fin r`. With `r = 1` both transverse directions share
     one variable, so no positivity argument for a sum over monomials is needed.
  2. Make public: below degree `2 m` the coefficients of `log μ` are rational and regular at `ζ`.
  3. Define `T j : RatFunc ℚ`. The vacuum eigenvalue over `ℚ` maps to the one over `ℂ`.
  4. A pole at `exp (π i / (N + 1))` of a rational function over `ℚ` gives a pole at every conjugate
     (irreducibility of the cyclotomic polynomial).
  5. Apply the criterion with `d / dp`.
- [ ] Split `IsingResonantCoupling.lean` (over 880 lines).
- [ ] Unify the three encodings of a bond step: `Pi.single a + Pi.single b` (`IsingResonantDegree.lean`), the
  edge incidence indicator (`IsingMinimalTransition.lean`), `δ[V, A]` (`IsingHighTemperatureTransfer.lean`).
- [ ] Private helpers with one caller, made public at the second: `map_mem_map_idealOfVars_pow`,
  `mk_mem_span_prod`, `hammingNorm_subtype_add_subtype`.
- [x] Apply the criterion to the Ising series.
- [x] The transfer to the pressure and the two exponentials (2026-12-30, `RingTheory/PowerSeries/DifferentialJets.lean`,
  `FieldTheory/DifferentialJets.lean`). Done for every differential extension; concrete for `exp (F - T 0)`.
  Not constructed: a differential field containing the pressure `P` itself (it needs `log (1 - p²)` adjoined).
- [ ] Generalizations kept for now, no caller: infinitely many series (apply the criterion to finite subfamilies);
  several commuting derivations (several transverse variables). Characteristic zero is needed
  (`MvPolynomial.exists_pderiv_ne_zero`).
- [ ] Possible unification: `aeval_mk_coeff_ne_zero_of_natDegree_growth` runs the same minimal degree induction
  with degree bounds in place of the subring argument. Check whether it follows from
  `algebraicIndependent_of_sum_coeff_notMem_closure`; degrees are not preserved by subring closure, so a common
  lemma would take a filtration as parameter.
- [x] Duplicate pass (29 December, after the sum over trees): the no-loop argument is
  `Finsupp.ne_of_injOn_sum_boundary`; symmetry of convolution matrices is `Matrix.transpose_convolution`;
  the tree predicate and the bond boundary are local notations in `IsingResonantCoupling.lean`.
- [ ] `IsingResonantCoupling.lean` has 880 lines: split the statements at a root of unity (tree coefficients,
  first residue, nonvanishing) from the combinatorial ones over a general ring before adding more.
- [ ] Generalizations kept for now: bonds with more than two ends (the tree and degree arguments use two,
  no caller); an arbitrary lattice is already allowed in `coeff_aeval_sum_sq_trees_ne_zero` up to four
  bonds per site (more bonds give degree five and no product formula); spins in `ZMod 2` only (the
  boundary arguments use characteristic two).

### Section 4 of Li, Li, Qi and Sun: the isotropic model (2026-12-31)

- [x] Proposition 4.2, finite volume identity (`Combinatorics/EvenSubgraphDeterminant.lean`), for multigraphs.
- [x] Proposition 4.2, the limit (`Probability/LatticeFieldTheory/IsingEvenSubgraphLimit.lean`), in every
  dimension, with `Φ` integral and `G` obtained from the determinant alone (no cluster expansion). Not done:
  identifying `G` with the reduction of the integral free energy `exp F` of the boxes.
- [x] Lemma 4.3, descent and reduction of linear dependence (`RingTheory/PowerSeries/LinearIndependent.lean`);
  `PowerSeries.exists_polynomial_mul_eq_of_map` is now its two element case.
- [x] Theorem 4.1, general half (`RingTheory/PowerSeries/HasseDerivReduction.lean`): an equation of order `r` allows
  at most `r` independent reductions of Hasse derivatives, for every prime.
- [ ] Theorem 4.1, the model half: the reduced Hasse derivatives of `G` generate an infinite extension (Proposition
  D.6, through the modular product for `G` and the cyclic Igusa tower).
- [x] Lemma C.1 for the tori (`IsingEvenSubgraphCluster.lean`, every dimension): `Ising.exists_torus_free_energy`
  gives `G ∈ ℤ⟦z⟧` with `E_L = G ^ (L ^ d)` up to order `N` for all `L > 2 N`, and `Ising.sq_map_torus_free_energy`
  identifies its reduction modulo two, so Theorem 4.1 for `G` is a statement about one explicit integer series.
  Generalization kept: the cluster lemmas are for Cayley multigraphs; only the transfer between sides uses the
  torus, so the free energy of any sequence of Cayley quotients with the same small balls would follow the same way.
- [x] Lemma D.4 (`ForMathlib/FieldTheory/SeparableOfDerivation.lean`), for every perfect field of
  characteristic `p`, through a criterion for any pair of compatible derivations.
- Appendix D, what the model half rests on: Bertin's Mahler measure theorem (the walk series of the cubic
  lattice as an eta product, D.2), theta series, the cyclic Igusa tower (D.2, D.3, D.5) and pole estimates
  (D.7–D.9). None of this is in Mathlib or Tau Ceti; Bertin's identity is the first and largest step.
- [x] Lemma E.4, the part over `ℚ(z)` (`ForMathlib/RingTheory/PowerSeries/LogTranscendental.lean`), and its
  consequence `Ising.transcendental_log_torus_free_energy`: for `d ≥ 2` the logarithm of `G` is transcendental
  over `ℚ(z)`. No modular input is needed.
- [x] Lemmas E.3 and E.4 for power series (`ForMathlib/RingTheory/PowerSeries/AlgebraicCoeff.lean`):
  `log G` satisfies no polynomial equation over series with finitely many denominator primes
  (`Ising.transcendental_finitelyManyDenominators_log_torus_free_energy`).
- [x] Lemmas E.3 and E.4 as stated, with Laurent series and any field of constants
  (`ConstantExtension.lean`, `Ising.eval_log_torus_free_energy_ne_zero_of_coeff_mem_compositum`). Open: that
  `H, H'` are algebraically independent (Proposition E.2, needs the modular product), hence the
  transcendence degree in Theorem 4.4, and the meromorphic functions of Theorem 4.6.
- [x] Proposition E.7, arithmetic algebraization (`ForMathlib/Analysis/Complex/Algebraization.lean`,
  `PowerSeries.isAlgebraic_of_meromorphic_relation`), by a route without Riemann surfaces: a Schwarz lemma for the
  product of the branches over a connected component, three circles and Siegel's lemma.
- [x] Theorem 4.6 for `F = log G`, every `d ≥ 2`
  (`Ising.not_meromorphic_relation_log_torus_free_energy`), with convergence proved from the zero free disk of the
  torus polynomials. Theorem 4.6 for `G` and `H` still needs Theorems 4.1 and 4.4.
- [x] Theorem 4.6 for `G`, reduced to one statement (1 January 2027,
  `Ising.not_meromorphic_relation_torus_free_energy_of_transcendental`): it follows from transcendence of
  `G mod 2` over `𝔽₂(z)`, by `PowerSeries.not_meromorphic_relation_of_transcendental_intCast` (any integer series).
- [ ] That statement itself. It is weaker than Theorem 4.1 (no derivatives), but no route without Bertin's
  identity is known to us.
#### Route to `G mod 2` (1 January 2027; replaces "none of this is in Mathlib or Tau Ceti")

That claim was wrong for the modular tools: Tau Ceti has the Sturm bound for finite index subgroups
(`ModularForms/SturmBound.lean`), the transformation law of `η` and the eta quotient criterion
(`ModularForms/DedekindEta/{Quotient,Nebentypus,QExpansion}.lean`). Bertin's identity is not there.

- [x] Recurrence of `b n = ∑ k, (n choose k)² (2k choose k)` (`Combinatorics/DombRecurrence.lean`).
- [x] Closed walks of length `2n` on `ℤ³` number `(2n choose n) b n`
  (`Combinatorics/ClosedWalkCount.lean`), from `Nat.card_words_sum_eq_sumElim`: words with a given sum on
  `α ⊕ β` in `G × H` are a binomial convolution.
- [x] The right side of the identity is a modular form of weight 2 on Gamma0(12)
  (`EisensteinSeries.exists_modularForm_gamma0_twelve`).
- [ ] Duplicate: the walk count macro `𝔚` is declared in both `IsingEvenSubgraphCluster.lean` and
  `IsingEvenSubgraphLimit.lean`; share one notation.
- [ ] Generalize `sum_range_two_mul_add_one` (a sum with vanishing odd terms) to a `Finset.sum_image` form in
  ForMathlib if a second caller appears.
- [x] Recurrence of the walk numbers and its uniqueness (`Nat.eq_of_cubicWalk_recurrence`).
- [x] Identified numerically (to order 60, not a proof): with `t = v / (1 + v ^ 2)`,
  `∑ W_n t^{2n} = -(E₂(2τ) - 2 E₂(4τ) + 3 E₂(6τ) - 6 E₂(12τ)) / 4`. So the weight 2 side needs only `E₂`,
  not further eta quotients.
- [ ] Bertin's eta quotients as modular forms of level 12 (eta quotient criterion).
- [ ] The Picard-Fuchs equation as a modular identity, by the Sturm bound.
- [ ] Integrate, reduce modulo two; then the cyclic Igusa tower and pole orders (not in any library).

- To generalize: `norm_coeff_le_of_zero_free_pow` to holomorphic `E` in place of polynomials (no caller);
  `norm_sum_pow_card_even_cayley` from Cayley multigraphs to every finite graph of maximal degree `Δ`.
- Generalizations to record for E.7: coefficients in a number field in place of `ℚ`; the transfer of smallness over
  any connected Riemann surface; `natCast_le_analyticOrderAt_of_norm_le_pow` for normed-space-valued functions.
- [x] Theorem 4.4, the step from `(F', F'')` to `(F, F', F'')`, for any set of derivatives and `d ≥ 2`
  (`Ising.trdeg_adjoin_insert_log_torus_free_energy`). Open: `trdeg (F', F'') = 2` (Proposition E.2).
- [ ] Theorems 4.4 and 4.6: need the modular product for `G`, the cyclic Igusa tower and ramification
  estimates. None of these is in Mathlib or Tau Ceti as far as searched; not started.

Generalizations to do or record:

- [x] Edge weights: `Matrix.det_halfEdge_eq_sum_prod` allows any weights on the half-edges (no hypothesis
  relating `h` and `σ h`). Open: the vertex form `pow_mul_sum_even_eq_det_vertex` with weights, which needs them
  constant on the edges of each class.
- [ ] `natCast_card_matchings_fibers` as a statement in `ℕ` (the count is odd exactly when all fibers are even),
  from which every ring of characteristic two follows.
- [ ] Corollary of the two determinant identities for `SimpleGraph`, with half-edges `G.Dart`.
- [ ] `exists_sq_eq_walk_exponential` for every Cayley multigraph with a sequence of finite quotients of odd order,
  in place of the tori `(ℤ/L)^d` (`sq_sum_even_cayley` already covers every finite one).
- Kept: characteristic two in `det_eq_sum_matchings` (the cancellation of `π` against `π⁻¹` needs it).

## Duplicates after the unequal coupling work (searches of 1 January 2027)

- [ ] The translate of a neighbour set, `N(v + u) = N(v) + u`, is proved inside `gap_translate` and
  `integral_spin_plus_translate` (`IsingFreePlus.lean`), and the shift `N(v) = v + N(0)` inside `sum_sum_sdiff_eq`.
  One lemma on `latticeGraph` would serve all three.
- [ ] `integral_spin_plus_translate` and `integral_spin_mul_spin_translate` are one statement for any function of the
  spins; `SimpleGraph.integral_tilted_isingEnergy_iso` (graph isomorphisms) gives it from the translation isomorphism
  of volumes, which is also built twice in `IsingBoxFreePlus.lean`.
- [ ] `integral_exp_isingEnergy_map_addRight` should be a case of the coupling version next to it (it allows a
  constant field, which the other does not).
- [x] `integral_spin_plus_anti` and `integral_spin_mul_spin_plus_anti` are corollaries of
  `SimpleGraph.integral_character_plus_anti` (any locally finite graph).
- [ ] Yang's theorem keeps `K₀, K₁ > 0` and the square lattice: the transfer matrix and Szegő's theorem need a
  one dimensional row.
- [x] Yang with unequal couplings is now intrinsic: `exists_hasDerivWithinAt_pressure_square`
  (`IsingPlusPressure.lean`) says the right derivative of the pressure at zero field is Yang's value.
- [ ] `IsPlusState.mul_integral_spin_le_pressure_sub`, `IsPlusState.hasDerivWithinAt_pressure_Ioi`,
  `abs_logZ_plus_sub_free_le` and `sum_card_neighbors_sdiff_le` (`IsingPressureDerivative.lean`, equal
  couplings) overlap with `IsingPlusPressure.lean` (general couplings). Derive the former from the latter
  once the isotropic pressure along boxes is matched with the one along cubes.
- [x] Negative couplings: gauge covariance on any finite graph (`IsingGauge.lean`) and Yang's theorem for either
  sign with the sign-pattern boundary condition (`IsingYangSigns.lean`).
- [x] Infinite volume plus state for unequal couplings: `SimpleGraph.exists_tendsto_plusMeasure` (any countable
  locally finite graph) and `exists_plusState_square_yang`. Kept: nonnegative couplings (GKS needs them).
- [x] DLR equations and invariance under graph automorphisms of that plus state (`IsingPlusState.lean`, any
  countable locally finite graph; DLR needs no sign condition).
- [ ] Express the DLR equations as Tau Ceti's `Specification.IsGibbs` for a graph potential, and derive
  `TauCeti.exists_isPlusState` (equal couplings, `Bool` spins) from the graph construction.
- [ ] `integral_tilted_isingEnergy_resample` is proved for Ising energies; the exchange argument works for any
  Gibbs weight that splits into a part inside `S` and a part outside. Kept: only caller is Ising.
