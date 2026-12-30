# Plan for reusing Atlas and the 3D Ising Lean code in LML

Dec 26, 2026 · @Alex Nguyen

*Synced on 29 December 2026 with the Claude Doc https://claude.ai/artifact/YGUP5ZXfmbgRAvtzrdCkVt. The big picture is in `Formalization_Roadmap.md` (Phase 9 and milestone M13); the plan for the proofs in LML is `Ising_solutions_plan.md`.*

**Onsager’s formula is done, and so are the phase transition and its sharpness.** On 26 December LML proved the formula for two couplings of either sign, following the 3D Ising repository’s fermion route. The phase transition, Peierls’ argument, uniqueness, Lee–Yang and random currents followed the same day, and sharpness on ℤ^d on 27 December. What is left is to give the results to Tau Ceti, and to bound the critical point of the cubic lattice. On 29 December LML proved the critical point in the plane, Yang’s magnetization, and continuity of the magnetization at β\_c for every d ≥ 2, so nothing has to be ported any more. Do not add Atlas or the 3D Ising repository as a dependency. This is a side track (steps 11 and 55 of the Formalization Roadmap): LML’s headline target, the replica formula for generalized linear models, does not need it.

- **What exists.** Atlas proves Onsager’s formula for equal couplings, sharpness of the Ising transition, the Peierls bound, and the Griffiths, GHS and Lee–Yang theorems. The 3D Ising repository proves a convergent series for the 3D pressure, and several classical theorems along the way.
- **The anisotropic formula.** The 3D Ising repository proves Onsager’s formula for all couplings K₁, K₂ ≥ 0 (`p2U_onsager`), by transfer matrices and free fermions. LML now has it for all real couplings (`Ising.tendsto_log_partitionFunction_square_div`).
- **What is still open.** 4D triviality and conformal invariance. Yang’s magnetization formula has been in LML since 29 December, for equal couplings; an Atlas fork has its own proof.
- **Reuse is cleared.** Both teams were asked about reuse and there is no objection (22 December). No audit result for Atlas is recorded in LML yet.
- **Tau Ceti is moving fast.** By 28 December it had proved Lee–Yang, Griffiths’ inequalities for general even spins, the switching lemma for random currents, and the uniqueness criterion (4.3, #70770). On 29 December we found no open pull request for Peierls’ argument (5.2). For Simon–Lieb (3.5) there is now #74820. LML has Peierls and Simon–Lieb, and Lebowitz for four points.

**Decisions made (22 December)**

- 3D Ising code: reuse agreed with the authors.
- Atlas code: the machine-learning notice was raised with the maintainers and does not stand in the way.
- Lattice Ising code goes directly to Tau Ceti, not into LML first. Changed on 25 December for Onsager’s formula, which was built in LML, in Tau Ceti’s conventions. The team’s own plan for it is docs/Ising\_solutions\_plan.md.

## To do

Ordered by value for the effort, after dependencies. The numbers are fixed names. Sizes are our estimates.

- [ ] **10. Offer Peierls, then Lebowitz and Simon–Lieb, to Tau Ceti (S–M).** Peierls is target 5.2 of GibbsMeasuresAndTheIsingModel, and LML’s proof uses Tau Ceti’s own definitions. The criterion that the roadmap’s proof of 5.2 uses was merged on 28 December, so 5.2 is now easy for others to start: register an intention first. The bound β\_c(2) ≤ 0.88 of 5.3 needs a sharper count of contours; the argument is in `docs/Ising_solutions_plan.md`. Lebowitz and Simon–Lieb belong to target 3.5 of ConstructiveFieldTheoryPhi4; Simon–Lieb is under way as pull request #74820 (29 December). LML covers part of it: Ising spins, and Lebowitz for four points only.
- [x] **11. Sharpness of the transition (done 29 Dec).** The finite-volume part of Duminil-Copin and Tassion’s proof was done in LML on 27 December, without Atlas: the GHS and Simon–Lieb inequalities, their differential inequality, exponential decay, and the magnetization lower bound. Done for the critical temperature of ℤ^d: exponential decay below it (27 Dec) and the lower bound √(L/(1+L)), L = log(β/β\_c), on the magnetization above it (29 Dec). The constant is smaller than Duminil-Copin and Tassion’s √(1 − (β\_c/β)²). Consequences: β\_c(2) ≤ ½ log(1 + √2), and a finite computation can bound the critical temperature of the cubic lattice from one side (`IsingSharpnessLattice.lean`).
- [x] **8. The phase transition: non-analyticity where sinh 2K₀ sinh 2K₁ = 1.** Done 26 December in LML (`Ising.not_contDiffAt_two_of_tendsto_pressure`): the free energy is not C² there, equal couplings or not.
- [x] **1. Claim Lee–Yang.** Closed 26 December: Tau Ceti has proved it itself (`leeYang`), with one complex field per site.
- [x] **2. Audit Atlas’s Lee–Yang theorem.** Closed 26 December: not needed any more.
- [x] **3. Contribute Lee–Yang.** Closed 26 December. The pin was updated on 27 December. LML keeps its circle theorem, which allows weights in `[-1, 1]`, and proves it with Tau Ceti’s Asano contraction.
- [x] **4. Cross-check Onsager’s formula (S).** Done 26 December: `Ising.tendsto_log_sum_exp_square_div_isotropic` states LML’s result at K₀ = K₁ = β in the form of Atlas’s `main_free_energy` (commit `59c15124`), and the right-hand sides agree. This compares the statements; Atlas’s proof was not built or audited.
- [ ] **5. Propose a follow-on Ising roadmap in Tau Ceti (S–M).** The section “Beyond this roadmap” of GibbsMeasuresAndTheIsingModel names results that a later roadmap should cover, and LML has already proved most of them: β\_c(d) < ∞ for d ≥ 3, a sharp threshold, and uniqueness in a nonzero field by Lee–Yang. It also names Onsager’s critical value and the magnetization, which LML has had since 29 December. Add sharpness, Onsager’s formula and the Lee–Yang circle theorem. With the roadmap accepted, LML’s proofs can be offered; the lemmas are listed in `docs/TauCeti_improvement_candidates.md`.
- [x] **6. Audit Yang’s magnetization in the Atlas fork (M).** It is the next classical result after the phase transition.
  - **Outcome (29 December):** LML proves Yang’s formula independently (`TauCeti.IsPlusState.integral_spin_two`,
    for `β ≥ 0`, the statement of the fork’s `ising2D_magnetization_eq_yang_of_nonneg`), so nothing is ported from
    the fork, and its axioms were not checked beyond the source scan below.
  - **Source read on 27 December** (not built), fork `ChironTheCentaur/atlas-lean` at `241a235c`, now under
    `PhyslibExt/CondensedMatter/IsingModel`. `ising2D_magnetization_eq_yang_of_nonneg`
    (`Onsager/YangCriticalPoint.lean`) states `magnetization 2 β = yangMagnetization β` for `β ≥ 0`, with the
    mean spin at the origin in the plus state, which is LML's notion. A text scan of its 428-file, 163,000-line
    import closure finds no `sorry`, axiom declaration, `native_decide`, `implemented_by` or `#eval`. This is a
    scan, not `#print axioms`.
  - [x] **6a. Port the strong Szegő theorem (M).** `strongSzego_geomLog` (`Onsager/StrongSzegoFredholm.lean`):
    `D_N(e^{∑ c_k e^{ikθ}}) / e^{N c₀} → exp (∑_{k ≥ 1} k c_k c_{-k})` for geometrically decaying `c`.
    With `StrongSzegoKreinAlgebra.lean` it is 3,200 lines of analysis that takes only the definitions of the
    Toeplitz determinant and of the symbol from the Ising files. Destination `ForMathlib/Analysis/Toeplitz`.
    Ten declarations are over 50 lines. Compare the Fredholm determinant with Tau Ceti's trace-class ideal and
    finite sections.
    - [x] `LinearAlgebra/Matrix/DetOneAdd.lean`: the `ℓ¹` continuity of `det (1 + A)` and the determinant of a
      summable infinite matrix, over normed fields and any index set (the fork: `ℂ`, initial segments of `ℕ`).
    - [x] `LinearAlgebra/Matrix/ToeplitzWienerHopf.lean`: the finite Wiener–Hopf identity and convergence, for
      power series over complete normed commutative rings (the fork: sequences in `ℂ` on `ℤ`).
    - [x] `Analysis/Fourier/ToeplitzHolomorphicSymbol.lean`: the determinants converge for every symbol
      `F(e^{iθ}) G(e^{-iθ})` with `F`, `G` holomorphic and nonvanishing on a disc of radius `> 1` and
      `F 0 = G 0 = 1` (the fork: only exponentials of a geometrically decaying series). `F 0 = G 0 = 1` loses
      nothing: constants scale the determinant by `(F 0 · G 0)^(n+1)`.
    - [x] Identify the limit (the Szegő constant `exp (∑ k c_k c_{-k})`). Yang's formula needs it. Steps:
      - [x] the infinite determinant is multiplicative (`Matrix.tendsto_det_one_add_mul`);
      - [x] `det (1 + X Y) = det (1 + Y X)` (`Matrix.tendsto_det_one_add_tsum_mul_comm`), hence conjugation
        invariance for any invertible `T` with summable rows and columns (the fork: unit triangular only);
      - [x] the limit is multiplicative in the factor `ψ` (`PowerSeries.tendsto_det_toeplitz_factorized_mul`);
        the matrices are series in the shifts on `ℓ¹(ℕ)` (Tau Ceti `lp.rightShift`, `lp.leftShift`), so no
        ring of infinite matrices is needed. Kept: `𝕜` a complete nontrivially normed field (operator
        norms), while the Wiener–Hopf identity holds over normed commutative rings;
      - Generalizations and upstreaming to do (searches of 2026-12-27):
        - the matrix of a composition of operators on `ℓ^p` (`p ≠ ∞`) is the matrix product, for any index type
          (`hasSum_entry_mul`, now private and on `ℓ¹(ℕ)`); "`ℓ¹` times row-bounded is `ℓ¹`" likewise
          (`summable_norm_entry_mul`);
        - `rightShift ^ n` on a single and `leftShift ^ n` entrywise belong in Tau Ceti's `Lp/Shift`;
        - `entry_kernel`, `det_toeplitz_factorized` and the multiplicativity could take weighted `ℓ¹` series
          (Krein algebra) instead of geometric bounds; no caller;
        - `ToeplitzMultiplicative` needs `𝕜` a field only for operator norms; a normed commutative ring version
          would need the algebra of row-bounded matrices; no caller.
      - [x] the same in `φ` by transposition (`det_toeplitz_factorized_comm`, `tendsto_det_toeplitz_factorized_pow`);
      - [x] **the strong limit theorem** (`Complex.tendsto_det_toeplitz_fourierCoeffOn_exp`,
        `Analysis/Fourier/StrongSzego.lean`), for `exp (f(e^{iθ}) + g(e^{-iθ}))` with `f`, `g` holomorphic on a disc
        of radius `> 1` and `f 0 = g 0 = 0`. The `N`-th root replaces the fork's analytic continuation in two
        parameters: the limit is `E_N ^ (N ^ 2)` and only the second-order term of `E_N` is needed.
    - Not needed, as `IsingWidthLimit.lean` applies the holomorphic form directly: a matrix form of a symbol given by its Laurent coefficients `c_k` with geometric decay
      (`f z = ∑_{k ≥ 1} c_k z^k`, `g z = ∑_{k ≥ 1} c_{-k} z^k`, factor `exp c₀`), if 6b produces the symbol
      in that form. It did not.
    - Generalizations to do: (i) block Toeplitz matrices (matrix coefficients, Widom's case):
      `coeffToeplitzRingHom` already takes any semiring, so only the determinant identity needs a block form;
      (ii) replace the geometric bounds by weighted `ℓ¹` conditions (Krein algebra), no caller yet;
      (iii) `norm_det_one_add_sub_one_sub_trace_le` is stated over `ℂ` (it uses the maximum principle): a
      Leibniz-formula proof would give it over normed commutative rings; no caller;
      (iv) `tsum_prod_add_eq_tsum_mul` (`∑_{i,r} h (i+r+1) = ∑_k k h k`) is private in `StrongSzego`; make it
      public over Banach spaces when a second caller appears;
      (v) `Real.tendsto_one_add_pow_exp_of_tendsto_mul` (LML `OneAddPow`) and Tau Ceti's
      `Complex.tendsto_one_add_pow_exp_of_tendsto_mul` have overlapping statements: derive or delete the real one.
    - Note: the triangular Toeplitz matrices are Tau Ceti's `coeffToeplitzRingHom`. Tau Ceti also has Widom's
      formula for Hardy-space finite sections (`zeroExtendedFiniteSection_toeplitz_mul`), over `ℂ`, without a
      determinant statement.
    The fork defines about 70 objects, many by one expression. They are not copied: each file is rewritten
    on Mathlib's notions as it comes in.
  - [x] **6b. The row correlation as a Toeplitz determinant**, through LML's fermion route where possible.
    Route through fermions (Schultz, Mattis, Lieb 1964), which does not use the fork's Pfaffians of the torus:
    - [x] Wick's theorem in Pfaffian form (`Module.End.wick`, `LinearAlgebra/Matrix/Wick.lean`), over any
      commutative ring and any module, on Tau Ceti's `Matrix.pfaffian`.
    - [x] Its determinant form for two alternating families, through Tau Ceti's `bipartiteSkew`: `Module.End.wick_det`.
    - [x] A product eigenvector of the symmetric transfer operator, a state of fermion pairs with nonzero
      vacuum component (`Ising.exists_transfer_eigenvector`, 2026-12-29). No Bogoliubov rotation is needed.
    - [x] The largest eigenvalue is the product over the momenta (`Ising.exists_pos_mulVec_rowTransfer`, 29 Dec),
      from Perron–Frobenius and the free energy of the long cylinder.
    - [x] The fermion state is the top eigenvector of the spin-basis transfer matrix, and each correlation of one row
      is a matrix element of its Walsh coefficients (`Ising.exists_walsh_top_eigenvector`, 29 Dec).
    - [x] `σ_0 σ_N` in the row as a product of `2 N` linear combinations of modes (`Matrix.dotProduct_prod_fermionBond_mulVec`, 29 Dec).
    - [x] Wick's theorem on any quasi-free state over a field of characteristic not two (`Matrix.fermion_wick_det`), and the annihilators of a pair state
      (`Matrix.fermionPairState_annihilator`).
    - [x] The row state is quasi-free, and `⟨σ₀σ_N⟩` in it is a determinant of nearest Majorana two-point
  functions (`Ising.exists_row_correlation_eq_det`).
    - [x] For a real state with `c_a x = ∑ G_ab c†_b x`, `G` antisymmetric, the Majorana two-point
      functions are `(G - 1)(G + 1)⁻¹` (`Matrix.of_dotProduct_majorana_eq_of_annihilate`).
    - [x] The entries as sums over momenta, a Toeplitz determinant at finite width
      (`Ising.exists_row_correlation_eq_det_momentum`).
    - [x] Width to infinity, at every temperature (`Ising.tendsto_row_correlation`).
    - [x] McCoy and Wu's symbol in closed form; the entries depend only on `j - k` already at finite
      width. The separate contractions `⟨A_j B_k⟩` were not needed.
    - [x] Strong Szegő limit below `T_c`: `(1 - (sinh 2K₁ sinh 2K₂)⁻²) ^ (1/4)`
      (`Ising.tendsto_det_mcCoyWu_symbol`, 29 December).
  - [x] **6c. Identify the limit with the square of the magnetization.** In the fork this uses random-cluster
    theory (40,000 lines); look first for a route through LML's uniqueness and sharpness results.
    Half is done (29 December): `(1 - sinh⁻⁴ 2β) ^ (1/4) ≤ ⟨σ₀⟩₊²` by Griffiths' inequalities
    (`TauCeti.rpow_le_sq_integral_spin_isPlusState`). The equality followed the same day, by Lebowitz's argument with
    Onsager's pressure and no random-cluster theory (`TauCeti.sq_integral_spin_isPlusState_eq`, equal couplings).
- [x] **7. Onsager’s formula with two couplings.** Done 26 December in LML, see Stage 3.
- [x] **9. Uniqueness criterion and Peierls (M).** Done 26 December in LML, for every d ≥ 2 (`IsingUniqueness.lean`, `IsingCriticalBeta.lean`).

## Index of Atlas

Read at commit [c9d567d5](https://github.com/facebookresearch/atlas-lean/tree/c9d567d5bb8fe078e5c2518fac2f20294e517544) (22 December 2026, Lean 4.36.0) and compared with [59c15124](https://github.com/facebookresearch/atlas-lean/tree/59c15124e53acaaffcf98f9888fad4b827fa182e) (23 December), the latest on 25 December. In the Ising folder 52 files changed, mostly by shortening; every declaration listed here is still in the same file. “Closure” counts a file and every Atlas file it imports, at the later commit, so it is an upper bound on what a port must touch.

### Lattice Ising model

Paths are under `library/PhyslibExt/CondensedMatter/`.

| Result | Main declarations | File | Closure | Action |
| --- | --- | --- | --- | --- |
| Onsager’s formula, equal couplings, β ≥ 0 | `main_free_energy` | `IsingModel/Onsager/OnsagerFormula.lean` | 246 files, 69,000 lines | Audit; do not port whole |
| The limit exists for every β and is not analytic at β\_c | `ising_2d_phase_transition` | `IsingModel/Onsager/PhaseTransition.lean` | 253 files, 70,000 lines | Audit |
| Peierls bound on ℤ², uniform in the box | `peierls_probOriginMinus_le_uniform` | `IsingModel/PeierlsSquareLattice.lean` | 97 files, 25,000 lines | Tau Ceti target 5.2 |
| Sharpness for d ≥ 2: mean-field lower bound, exponential decay | `ising_sharp_phase_transition` | `IsingModel/Sharpness/IsingSharpnessTheorem.lean` | 368 files, 110,000 lines | Guide only; LML has its own proof in finite volumes (27 Dec) |
| β\_c equals the random-cluster critical point for q = 2, d ≥ 2 | `isingBetaC_eq_fkPc_of_two_le` | `IsingModel/FKRepresentation/PcUpperAllDimensions.lean` | 337 files, 98,000 lines | Later |
| Lee–Yang circle theorem on finite graphs | `finiteGraph_hasLeeYangCircle`, `asanoContract_stable` | `IsingModel/LeeYang/LeeYangAsano.lean` | 86 files, 21,000 lines | First contribution (Stage 2); the folder itself is 2,200 lines |
| GHS inequality | `ghsL_threePoint` | `IsingModel/GHSLebowitz.lean` | 23 files, 7,700 lines | Skip; LML has it (27 Dec, IsingDifferentialInequality.lean). We found no Tau Ceti target for it |
| Griffiths inequalities I and II | `gks_first`, `gks_second` | `IsingModel/GKS.lean`, `GKS2.lean` | 4 files, 870 lines | Skip; LML’s version is more general |
| DLR states; uniqueness when the plus and minus states agree | `IsDLRState`, `gsi_gibbs_unique_of_phases_eq` | `IsingModel/GibbsSimplexInfinite.lean` | 14 files, 2,400 lines | Guide for Tau Ceti 4.3; 4.2 is done there |
| 1D chain by transfer matrix | `ising_chain_transfer_matrix_solution` | `IsingChainTransferMatrix.lean` | 3 files, 1,000 lines | Skip; we found no Tau Ceti target for it, and 1D uniqueness is already there |

### Spin glasses and Gaussian tools

Paths are under `library/MathlibExt/`.

| Result | File | Overlap with LML | Action |
| --- | --- | --- | --- |
| Guerra’s upper bound for SK, finite Parisi parameters | `Probability/SpinGlass/GuerraBound.lean` | LML has the full Parisi formula | Skip; use to cross-check definitions |
| SK Hamiltonian, free energy, Parisi functional | `Probability/SpinGlass/SherringtonKirkpatrick.lean` | Same model, other conventions | Skip |
| Kahane’s Gaussian interpolation inequality | `StatisticalMechanics/KahaneGaussianInterpolation.lean` | LML has its own interpolation; Tau Ceti has Slepian and Gordon | Compare before use |
| SK heat-bath dynamics (definitions and basic facts) | `Probability/SpinGlass/GaussianSKHeatBath.lean` | Not in the LML roadmap’s spin-glass chapters | Reference for a dynamics phase |
| Parisi formula | `WantedExt/Probability/ParisiFormulaWanted.lean` | Only a target in Atlas; proved in LML | LML could supply it |
| Approximate message passing (definitions of two iterations, added 23 December) | `Probability/SpinGlass/ApproximateMessagePassing.lean` | LML has the iterations and their state evolution, also for the lasso | Skip; use to cross-check definitions |

### Names that promise more than they prove

Some Atlas theorems carry a famous name but take the hard step as a hypothesis. Read the hypotheses before citing any of them.

- `beffaraDC_critical_point` assumes no percolation below the self-dual point and percolation above it.
- `aizenman_barsky_inequality` is documented in its own file as the conditional bound. The unconditional sharpness theorem is `ising_sharp_phase_transition`.
- `isingZ_self_dual_K4` is Kramers–Wannier duality for one graph, K₄. The general version needs an edge-crossing bijection as input.

### In a fork, not in Atlas

[Pull request 470](https://github.com/ChironTheCentaur/atlas-lean/pull/470) of an Atlas fork states Yang’s magnetization formula for β ≥ 0 (`ising2D_magnetization_eq_yang_of_nonneg`). It also states that the critical magnetization vanishes for d ≥ 3. The fork has merged it into its own main branch (last commit 19 December); Atlas itself does not contain it. A text search of the fork’s Ising folder finds no `sorry`, axiom or `native_decide`. Its earlier versions of the theorem take the strong Szegő theorem and a Toeplitz identity as hypotheses; the later one (`ising2D_magnetization_eq_yang_uncond`, β > β\_c) does not. We read the statements only, so treat it as a lead, not a source.

## Index of the 3D Ising repository

The [repository](https://github.com/DavetheSlayer/3d-ising-formalization-evidence) (commit `3c6e929`, Lean 4.37.0-rc1) has 2,022 proof files and about 505,000 lines. It accompanies [arXiv 2612.02396](https://arxiv.org/abs/2612.02396) (paper I) and [arXiv 2612.31314](https://arxiv.org/abs/2612.31314) (paper II). Paths are under `3d-ising-lean/Ising/`.

| Result | Declaration | File | Closure | Use |
| --- | --- | --- | --- | --- |
| Onsager’s formula for all K₁, K₂ ≥ 0 | `p2U_onsager` | `PaperII/Planar/Onsager/Main.lean` | 1,354 files, 298,000 lines | Best source for 9.5; the `Planar/` folder is 4,600 lines |
| Critical magnetization is 0 on ℤ³, and continuous there | `spontaneousMagnetization_criticalCoupling` | `Shared/Criticality/Magnetization/MagContinuity.lean` | 205 files, 36,000 lines | 9.7, the d = 3 half |
| Lee–Yang measure of the infinite-volume pressure | `exists_leeYang_measure` | `Shared/Pressure/LeeYang/LeeYangMeasure.lean` | 17 files, 2,000 lines | Small and self-contained |
| Convergent series for the 3D pressure in a field | `pressure_in_magnetic_field` | `PaperII/Results/Pressure/FieldSeriesAndRemainder.lean` | 1,557 files, 366,000 lines | Cite; do not port |
| Computable bounds converging to K\_c | `critical_temperature_bounds` | `PaperII/Results/CriticalPhenomena/TemperatureAndHeatBounds.lean` | Not measured | Compare with other K\_c bounds |
| No linear ODE with polynomial coefficients for the isotropic partition functions per site | Theorem 4.1 of paper I | `Challenges/PaperI.lean` (statement) | Not measured | Cite |
| Rational interval arithmetic with outward rounding | `QI`, `QI.mem_add`, … | `PaperII/Numerics/Estimates/IntervalArithmetic.lean` | 2 files, 320 lines | Skip; LML has its own (`ForMathlib/Numerics/Interval/`), built on Mathlib’s dyadic intervals and checked by the kernel |

The first three rows and the interval library are not among the 20 theorems the authors ran through their checker. We found no `sorry` in the import closures we measured, but nobody outside the project has confirmed the axioms, as far as we know.

The Onsager closure is large because the file imports paper II’s pressure theory. The argument itself needs only the planar folder, the existence of the free-boundary pressure, and basic definitions. A port should cut the rest.

## Differences in conventions

The largest trap is the sign of a Boolean spin: `true` is +1 in Atlas and −1 in Tau Ceti. A careless port would still typecheck.

### The model

| Choice | LML | Tau Ceti | Atlas | 3D Ising |
| --- | --- | --- | --- | --- |
| Configuration | `V → ℤˣ` | `V → Bool` | `V → Bool` (`ConfigSpace V`) | Finite set of minus spins; `ℤˣ` in the paper II statement file |
| Which value is −1 | the unit −1 | `true` | `false` | membership in the set |
| Weight | exp(+energy) | exp(−H) | exp(−βH) | exp(+energy) |
| Coupling | `J : Sym2 V → ℝ`, one per edge, β absorbed | β, one value | 1, multiplied by β | `K`, one per direction, β absorbed |
| Field in the exponent | `h : V → ℝ`, one per site | h | βh | h |
| Finite volume | any finite graph | finite subsets of ℤ^d with a boundary condition | finite graphs, boxes, tori | boxes with free boundary, tori |
| Expectation | integral against `Measure.tilted` | kernels and measures | finite sums; measures in infinite volume | finite sums |

In LML’s notation, Atlas’s `isingZ G β h` is the partition function with every coupling equal to β and every field equal to βh. A Tau Ceti configuration is the indicator of a 3D Ising configuration, so those two match with no sign change.

### Infinite volume

| Notion | Tau Ceti | Atlas | 3D Ising |
| --- | --- | --- | --- |
| 2D pressure | None found. LML has it on Tau Ceti’s partition function: limit over boxes with free boundary, all sides → ∞ | Limit over L × L tori | `limUnder` over boxes with free boundary, all sides → ∞ |
| Spontaneous magnetization | Planned (4.3), through the plus state | Mean spin at the origin in the plus state | Right derivative of the pressure at h = 0 |
| Critical point | Supremum in \[0, ∞\] of the β with a unique Gibbs measure | Infimum of the β with positive magnetization | Supremum of the β with summable two-point function |
| Plus state | Weak limit along every exhaustion (`IsPlusState`) | A chosen subsequential limit | Plus-boundary magnetizations of cubes |

LML’s lattice files already use Tau Ceti’s definitions (LatticeFieldTheory), with the spins under the symmetric ±1 law. LML has pressures but no infinite-volume measures. Two facts connect the columns:

- **Pressure.** Torus and free-boundary pressures agree in the limit, because the boundary terms are of lower order than the volume.
- **Critical point.** The three definitions agree only by theorems, including sharpness. Do not swap them silently.

### The SK model

| Choice | LML | Atlas |
| --- | --- | --- |
| Energy | +(β/√N) Σ\_{i\<j} g\_ij σ\_i σ\_j + h Σ σ\_i | −(β/√N) Σ\_{i\<j} g\_ij σ\_i σ\_j, with + h Σ σ\_i added in the exponent |
| Disorder index | `FinPairs N` (pairs only) | all `Fin N × Fin N`, using i < j |
| End of the Parisi recursion | log(2 cosh x) | log cosh x, with log 2 added outside |
| First Gaussian step | a separate integral with variance ξ′(q₀) | a recursion step with m₀ = 0 |

The sign does not change the law of the free energy, since g and −g have the same law.

### Code style

| Choice | LML | Tau Ceti | Atlas | 3D Ising |
| --- | --- | --- | --- | --- |
| Lean version | 4.38.0-rc2 | 4.38.0-rc2 at LML’s pin | 4.36.0 | 4.37.0-rc1 |
| Module system | yes | yes | yes | almost none (3 files) |
| Other dependencies | Statlib, Tau Ceti | Mathlib | CSLib, Physlib | Mathlib |
| Names | by content | by content, Mathlib style | mixed; prefixes such as `ons_`, `gsi_`, `acw_` | many stage codes, such as `p2U_`, `p2N_` |
| `theorem` or `lemma` | either | either | `theorem` only for well-known results | either |
| Proof limits | about 50 lines | no `maxHeartbeats` changes, file-length limit | 18 `maxHeartbeats` or `maxRecDepth` settings in the Ising folder | one `maxHeartbeats` setting |

## Licence and provenance

Reuse of both codebases was cleared on 22 December. Tau Ceti’s reviewers will want to see that, so keep a link to each reply and to any licence the 3D Ising authors add. The notes below describe the files as we read them that day.

- **Atlas.** The [licence file](https://github.com/facebookresearch/atlas-lean/blob/main/LICENSE) is the Apache 2.0 text with one line above it: “Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models”. The Apache terms themselves contain no such limit. The maintainers were asked about it.
- **3D Ising.** The repository still has no licence file on 25 December, and its documentation mentions none. Reuse therefore rests on the authors’ agreement, so a licence file in their repository is the best record of it.
- **Tau Ceti.** Its [porting guidance](https://github.com/TauCetiProject/TauCetiRoadmap#porting-existing-work) asks contributors to get the original authors’ agreement first. Failing that, it asks them to check that the licence permits the copying and to raise the plan on the Lean Zulip.

Each file that adapts existing code keeps the original copyright notice and names the source file and commit. Link the agreement in the pull request description.

## Work plan

The uniqueness criterion and the planar roadmap can start together.

```mermaid
flowchart LR
  A["1. Audit<br/>LML’s theorem: axioms, statement"] --> B["2. Uniqueness to Tau Ceti<br/>Its target 4.3, then Peierls"]
  B --> D["3b. Onsager upstream<br/>LML’s proof, to Tau Ceti"]
  C["3a. Planar Ising roadmap<br/>Proposed to TauCetiRoadmap"] --> D
```

Effort uses the roadmap’s sizes (S, M, L) and is our estimate.

### Why not a dependency

A Lean build uses one toolchain and one version of Mathlib. Atlas pins Lean and Mathlib 4.36.0 along with matching CSLib and Physlib; the 3D repository pins 4.37.0-rc1. Requiring either from LML would force every pin to move together, and LML already follows Tau Ceti’s tags. Contributing small slices to Tau Ceti avoids this.

### Stage 0: permission (done, 22 December)

Cleared with both teams. Only the record-keeping under *Licence and provenance* remains.

### Stage 1: audit (S–M, next)

Auditing needs no copying into LML. Build each project in its own checkout, on its own toolchain.

1. Build the target theorem at the pinned commit and run `#print axioms`. Accept only `propext`, `Classical.choice` and `Quot.sound`.
2. Write a short statement file that imports only Mathlib and restates the theorem in plain definitions. Prove it from the project’s theorem. The Lean evaluation problem’s statement already does this for the 2D phase transition.
3. Check each definition by hand on a small case: the sign of a spin, the 2 × 2 torus, h = 0, β = 0.
4. List every hypothesis, and mark any that carries the hard part.
5. Compare the two Onsager proofs. At K₁ = K₂ = β they must give the same integral, even though one uses tori and the other free boxes.

Order: `finiteGraph_hasLeeYangCircle` (it feeds Stage 2), `p2U_onsager`, `main_free_energy`, `spontaneousMagnetization_criticalCoupling`, `ising_sharp_phase_transition`.

### Stage 2: Lee–Yang as the pilot, in Tau Ceti (closed, 26 December)

Tau Ceti proved its target `leeYang` itself (status of 26 December), so this stage is not needed. The first result to offer is now Peierls’ argument (5.2), since 4.3 is done there too. The steps below are the plan for Lee–Yang, kept as a model.

1. **Claim it.** Open an Intention issue in TauCetiRoadmap naming only `leeYang`. Claims last 30 days unless you set another expiry.
2. **First pull request: the polynomial part.** Asano contraction keeps a multi-affine polynomial free of zeros in the open unit polydisc (`asanoContract_stable` in Atlas). This needs no Gibbs measure.
3. **Second pull request: the theorem.** The target is stronger than Atlas’s circle theorem: one complex field per site, with Re h\_x > 0, on any finite set with ferromagnetic couplings. It no longer has to wait: Tau Ceti has the finite-volume Ising measure (`LatticeFieldTheory/GibbsMeasure.lean`, `LatticeFieldTheory/Ising/`), also at LML’s pin.
4. **Prune.** Atlas’s file imports 40 random-cluster files. The contraction argument should need few of them.
5. **Replace.** Look for each helper lemma in Mathlib and Tau Ceti before adapting it.

The pilot also tests what it costs to bring a port into Tau Ceti.

### Stage 3: Onsager’s formula with two couplings (done in LML, 26 December)

The team built it in LML in two days, instead of adapting it for Tau Ceti first. Of the 4,605 lines of the 3D repository’s planar folder, 2,188 are used by `p2U_onsager`; most of that part was written anew and more generally. The three pieces, all proved:

- The transfer matrix of a cylinder, in the basis of characters (`WalshTransfer.lean`, `TransferMatrix.lean`).
- The free-fermion factorization over momenta: Jordan–Wigner fermions and the exact product formula for the cylinder (`JordanWigner.lean`, `IsingCylinder.lean`). It did not need Pfaffians.
- The limit: first the length of the cylinder, then its circumference (`IsingCylinderLimit.lean`, `IsingOnsagerIntegral.lean`, `IsingOnsager.lean`).

The existence of the pressure is proved without paper II’s machinery and much more generally: any dimension, any absolutely summable translation-invariant pair coupling of either sign, and any bounded spins, so also a field (`PressureLimit.lean`). The phase transition is proved too, for all positive couplings, from a general theorem on integrals with a logarithmic singularity (`IsingCriticality.lean`, `LogSingularity.lean`). **Left:** offer both to Tau Ceti once a roadmap exists. Two of its roadmaps name Onsager’s value of the critical point, both only under “Beyond this roadmap”.

### Stage 4: the remaining Tau Ceti targets (M–L, spread over time)

Tau Ceti accepts new mathematics only when it advances a roadmap in [TauCetiRoadmap](https://github.com/TauCetiProject/TauCetiRoadmap). Most of our targets already have one.

| Result | Tau Ceti roadmap | Status there | What to do |
| --- | --- | --- | --- |
| Plus and minus states, uniqueness criterion | GibbsMeasuresAndTheIsingModel, 4.2–4.3 | 4.2 done; 4.3 merged on 28 December (#70770) | Nothing to offer for 4.3. When LML’s pin moves past 28 December, delete its two theorems with the same names (step 41 of the Formalization Roadmap). Uniqueness in a nonzero field needs the follow-on roadmap (item 5) |
| Peierls bound, spontaneous magnetization in 2D | GibbsMeasuresAndTheIsingModel, 5.2–5.3 | No open pull request found on 29 December; of 5.3, only β\_c(2) ≤ 0.88 is left | LML has 5.2 for every d ≥ 2: offer it first. The bound 0.88 needs a sharper count of contours; LML’s is ½ log 2048 ≈ 3.8 |
| Lee–Yang, Griffiths inequalities | ConstructiveFieldTheoryPhi4, Layers 2–3 | Lee–Yang, Griffiths (3.1) and the switching lemma (3.4) done (status of 26 December). Next there: Lebowitz and Simon–Lieb (3.5) | Nothing to port. LML keeps its circle theorem and the zeros of the free energy; Tau Ceti also has Lee–Yang for block spins. Offer LML’s Simon–Lieb and four-point Lebowitz inequalities for 3.5 |
| Onsager’s β\_c(2), Yang’s magnetization | Listed under “Beyond this roadmap” | No roadmap | Propose the follow-on roadmap (item 5), then offer LML’s proofs of Onsager’s formula, the phase transition and β\_c(2) ≤ ½ log(1 + √2) |
| 4D triviality | Goals 8.1–8.2 of ConstructiveFieldTheoryPhi4, assigned to a Part II | Part II is named (ConstructiveFieldTheoryPhi4PartII), but we found no folder for it yet | Ask before starting |
| 3D pressure series | None | No roadmap | Do not propose yet |

The steps for each result:

1. Propose or cite the roadmap target. A new roadmap is a pull request, reviewed by people. It specifies the mathematics and does not follow the existing code.
2. Convert to Tau Ceti’s conventions: `Bool` with `true` = −1, `Site d = Fin d → ℤ`, and its Gibbs kernels.
3. Split into small pull requests that do not depend on each other’s unmerged code.
4. Pass its checks: no `sorry`, no extra axioms, no `maxHeartbeats` changes, and the roadmap line and quality pass in each description.
5. After the merge, move LML to a Tau Ceti tag that contains the result, and import it.

### The other direction: what LML could give

Two more Tau Ceti roadmaps have barely started (status of 21 December) and overlap with results that LML has proved. Neither needs Atlas. Compare the statements before offering anything: we matched the subjects, not the hypotheses.

| Tau Ceti roadmap | Not begun there | Related files in LML |
| --- | --- | --- |
| MeanFieldAndBeliefPropagation | Belief propagation on trees; the Bethe free entropy | `ForMathlib/Probability/GraphicalModel/` (`PairwiseTree`, `BetheVariational`, `BetheFreeEntropy`) |
| HopfieldModelThermodynamics | Free energy and overlaps with finitely many patterns; Glauber dynamics | `SpinGlasses/Talagrand/Hopfield/` (`FreeEnergyLimit`, `FreeEnergyRate`), for random patterns; nothing found for the dynamics |

## New work

4D triviality and conformal invariance are open. The anisotropic formula and its critical curve are done.

| Target | What exists | What is left | Effort |
| --- | --- | --- | --- |
| Anisotropic Onsager formula | In the 3D repository: the pressure formula for K₁, K₂ ≥ 0 (`p2U_onsager`). Also the critical curve: for K₁, K₂ > 0 the integrand vanishes only if sinh 2K₁ sinh 2K₂ = 1 (`p2N_A_zero`) | Nothing for positive couplings: LML has the pressure formula and the phase transition across that curve (26 December) | Done |
| Yang’s magnetization, exponent 1/8 | Proved in LML for equal couplings (29 December); an Atlas fork has its own proof, which we have not checked | Two different couplings | Done; the rest S–M |
| 4D triviality (9.7) | Random currents and the switching lemma in Atlas, Tau Ceti and LML; the goal is stated in a Tau Ceti roadmap | The Aizenman–Duminil-Copin argument itself | XL |
| Conformal invariance (9.8) | Nothing found in Atlas’s merged Ising files | Discrete complex analysis, s-holomorphic observables, convergence | XL |

**Recommended next piece of work:** offer Peierls’ argument to Tau Ceti (item 10) and propose the follow-on roadmap (item 5). In LML, bound the critical point of the cubic lattice: β\_c(3) ≤ 0.2528 should follow quickly from the infrared bound (step 55 of the Formalization Roadmap). The critical point in the plane was finished on 29 December.

For 4D triviality and conformal invariance, agree on a roadmap in Tau Ceti before writing Lean. LML’s spin-glass results need neither.

## Risks and limits of this review

- **Nothing was compiled.** The review read source files and searched for `sorry` and axioms. Our environment could not download Mathlib’s prebuilt files. Stage 1 closes this gap.
- **Closure sizes are upper bounds.** They count whole imported files, not the lemmas used.
- **Atlas changes daily.** Pin the commit before auditing. File paths may move. Between 22 and 23 December, 52 Ising files changed.
- **Tau Ceti may get there first.** Its automated workers respect claims, but otherwise take open targets. Register an intention before any port, and check the status page again on the day.
- **The code is very large.** A port that keeps either project’s structure would import its size too.
- **The papers behind the 3D code are new and unrefereed.** The classical results listed here do not depend on the papers’ claims, but they share the code base.
- **Benefit to LML is limited.** LML’s spin-glass results are mean-field and do not need the 2D or 3D lattice theorems. The main gain is a shared, reviewed Ising library, which is why the destination is Tau Ceti. Some tools built for Onsager’s formula are general, such as the Jordan–Wigner fermions and the existence of the pressure.

Versions read: LML `3e9c56282`, Tau Ceti `017645e` and TauCetiRoadmap `feeef11` on the evening of 26 December. On 25 December: Tau Ceti `ab545a05` (tag main-2026-12-23, LML’s pin that day) and the file list of its latest commit `5d07c806`; TauCetiRoadmap `290ff311`; Atlas `59c15124`; the Atlas fork `6531f6d2`; 3D Ising `3c6e929`, unchanged since 21 December. The first review, on 22 December, read Atlas `c9d567d5`, Tau Ceti `234714a1` and TauCetiRoadmap `c61d164`.
