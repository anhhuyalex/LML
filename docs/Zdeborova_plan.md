# Krzakala--Zdeborová chapter: plan and to-do list

Blueprint: [inference_zdeborova.tex](../blueprint/src/chapters/inference_zdeborova.tex).
Base revision for this round: `9e143a09` (part of the work is in `01c458b5`).
Duplicate searches: Octo (`repo:anhhuyalex/LML` and `mathlib`) and `rg` over `LeanMachineLearning`.
Octo indexes only what is on GitHub, so always run `rg` too.

## To do

### Source audit of the hypotheses (2026-12-19)

The statements of the last 25 commits were compared with the notes.
- Fixed: `integral_log_two_mul_cosh_add_sub_eq` (`SparseBetheFreeEntropy.lean`) no longer assumes `Integrable id ν`; it follows from the fixed-point equation, because `|artanh (tanh J tanh w)| ≤ |J|` (`abs_artanh_tanh_mul_tanh_le`).
- Fixed: `IsTree.potts_bethe` (`PottsBP.lean`) no longer assumes that the sums of the messages are nonzero and finite; on a tree the messages are positive and finite (`IsAcyclic.message_ne_zero_ne_top`), and the section already has `[Nonempty Λ]`. Blueprint wording updated.
- Fixed: new `exists_forall_eventually_integral_abs_magnetization_sub_lt_of_pos` (`SparseFerromagnet.lean`): belief propagation is correct for fields `f ≥ h_min > 0` without the hypothesis on the iterates of the recursion, which `exists_isFixedPt_tendsto_iterate_of_pos` proves. Added to `thm:inference-zk:bp-correct`.
- Recorded (erratum, `rem:inference-zk:potts-errata`): Section 6.6 claims `c_KS > c_ann` for `q ≥ 4` as `β → ∞`; at `q = 4`, `c_KS = 9 < c_ann = 2 log 4 / log(4/3) ≈ 9.64`. It holds from `q = 5` on. Done 2026-12-19: the counterexample is proved in Lean as `Potts.nine_lt_annealed_four` (`4⁷ < 3⁹`), and `Potts.annealed_lt_sq_sub_one` shows the claim holds for every `q ≥ 5` (it was `annealed_five_lt_sixteen` at `q = 5`); both are cited in the remark. The claim for every `q ≥ 5` is not formalized (no caller).
- Recorded (`rem:inference-zk:bethe-limit-scope`): the free-entropy limit assumes fields `f ≥ h_min > 0` and `G(n, p_n)`; the notes allow any field law and `G(n, M)`. The transfer to `G(n, M)` is `thm:inference-zk:fixed-edges`, formalized in `FixedCardinalityTransfer.lean` (cited by G4 above). That file existed only locally because `.gitignore` had `fix*`; fixed 2026-12-21 (`/fix*`). The file is tracked and registered, the node lists its four theorems with `\leanok`, and `rem:inference-zk:fixed-edges-comparison` records the comparison with the source.
- Checked and not an erratum: the sign in `β = −2β_MF/d` of Exercise 6.2 (b) is right (it turns (6.26) into `m = tanh(β_MF m)`).
- Open, optional: `hasDerivAt_betheFreeEntropy_psi` / `_chi` assume nonzero normalizations at every pair; only the differentiated pair needs it.

### Generality audit (2026-12-19)

Scope: the factor-graph, Potts, sparse-ferromagnet and compound-Poisson code of the last 25 commits (up to 3924accb). Every new theorem was checked for concrete types and unneeded hypotheses; searches with Octo (`repo:anhhuyalex/LML` and Mathlib) and `grep`. The changes build (`lake build LeanMachineLearning`).

**Generalized (old → new).**

- `abs_integral_prod_sub_sub_le` (`CouplingQuadratic.lean`), from M18: it held for couplings on `ℝ × ℝ` with the cost \|b − a\|. It now holds for couplings on any `X × X` and any cost `d : X → X → ℝ` that is integrable along the coupling (no sign or metric axiom is used). The caller `abs_integral_edge_sub_le` passes `d a b = |b - a|`.
- `integral_infinitePi_mul_of_ne` (`Integral/InfinitePi.lean`), from M18: from an i.i.d. family to independent coordinates with a law `μ i` per coordinate, on dependent types `X i` (Mathlib's `infinitePi_map_eval_prod` already allows this). The caller in `CompoundPoissonVariation.lean` passes `fun _ => π`.
- Three lines over 100 characters in `SparseBetheFreeEntropy.lean` and one in `CompoundPoissonVariation.lean` were wrapped.

**Kept, with reasons (the rest of M18).**

- The `SlopeNat` limits `tendsto_nat_succ_mul_div_add_one` and `tendsto_nat_mul_div_add_one` stay real-valued: the generalization to `𝕜 → F` changes `c * x` into `x • c`, and both callers (`PottsCurieWeiss.lean`, `PottsIsing.lean`) are real.
- `abs_sub_sub_sum_le_of_second_difference` stays for `ψ : ℝ → ℝ`: a normed-group version needs `‖·‖` in the hypothesis, and its only caller (`CompoundPoissonVariation.lean`) is real.
- The universes in the pairwise section of `FactorGraph.lean` were not changed (no caller needs `V : Type u`).
- `blueprint/lean_decls` has five names that no `\lean{}` list mentions (`FactorGraph.card_scope_eq_degree`, `MeasureTheory.measurePreserving_piMap_infinitePi`, `SimpleGraph.IsRegularOfDegree.two_mul_card_edgeFinset`, `SimpleGraph.IsTree.mul_prod_bpEdge_eq_prod_bpVertex_real`, `SimpleGraph.potts_ferromagnet_bethe_general`). CI regenerates `lean_decls` from the TeX files, so these entries disappear there; add them to the `\lean{}` lists if they should appear in the blueprint.

### Review of the commits up to 3924accb (2026-12-19)

Scope: the Krzakala–Zdeborová commits 87e2fb49 (G1), 0e552605 (G2), 378ca70e (G3), 6e2f35ae (G4, G5a), 48c2330d and 4b7fbd33 (G9–G11), 7b1b0d6d (G5b, G6, G12–G21) and the clean-up M1–M17 in 3924accb. Read-only review with Octo (scope `repo:anhhuyalex/LML`, served revision 3924accb, and Mathlib) and `grep`; nothing was compiled.

**Plan conformance.** The work follows this plan in its order. R1–R10 were done before G4–G6, as the plan asks. Chapter 5 reuses Chapter 4 through the incidence graph, as planned (G9, G10), instead of redoing the branch decomposition. Each item that was not formalized has a recorded reason (G7 and G8 have been done since): the exact `E_G[Z]` after (6.16) in G17 (now G27, two-sided), the mean recursion of G18, and the numerical curves of G20. The merge list M1–M17 is done as described; M18 is open and optional. The commits contain no `sorry`, no heartbeat override and no `unfold` in the factor-graph and Potts files. No new definition is a one-line wrapper (`compoundLaw`, `betheFreeEntropy` and `sparseBetheFreeEntropy` are kept, with reasons, in M6, G11 and M17).

**Open to-dos found in this review.** For each item: the file and declaration, what to do, the existing lemma to reuse, and the effort.

- [x] **Z1. `set_option quotPrecheck false` and duplicated notations (done 2026-12-20).** The three notations `𝒯[c, ρ, f, J]`, `rec[…]` and `⟪g⟫[G, f, J, ω]` are now declared once, as `scoped notation` in `SparseFerromagnet.lean`, with fully qualified names and no `quotPrecheck` override. The check rejects dot notation (`μ.prod ν`, `.map`) and numeric projections (`q.1.2`) in the right-hand side, so the notation uses `Measure.prod`, `Measure.map`, `Prod.fst`/`Prod.snd` and the ascription `(Prod.snd q : ℕ → ℝ) i`. The two copies in `SparseFreeEntropy.lean` are deleted, and `SparseBetheFreeEntropyLimit.lean` states its fixed point as `𝒯[c, ρ, f, J] ν = ν`.
- [x] **Z2. Proofs longer than 80 lines (done 2026-12-20; all 13 listed proofs are now at most 80 lines).** First round: `CompoundPoissonVariation.integral_sum_replace_compound` (91 → 66 lines) through the generic `integral_sum_range_poissonMeasure_of_swap` (Chen–Stein for exchangeable summands) and the private `integral_replace_term_swap`; `BetheFreeEntropy.hasDerivAt_betheFreeEntropy_chi` through `hasDerivAt_factorPartition_chi` and `hasDerivAt_edgePartition_chi`; `IsingBethe.exists_ising_bpFixedPoint` through `exists_isFixedPt_ising_cavity` (a fixed point of the cavity map, Knaster–Tarski). `RandomFieldCavity.exists_isFixedPt_zeroTemperature_magnetized` (275 → 185 lines) through `one_sub_exp_le_measureReal_Ici_neg_gaussianReal`, `measureReal_Ici_neg_one_gaussianReal_ge` and `integral_projIcc_add_ge`, reusing `gaussianReal_Ici_zero` and the new `Measure.measure_Iic_neg` instead of a hand-written symmetry argument, and by letting the one finite-sum lemma `hpi` serve both of its former copies. `FactorGraph.prod_edge_bethe_eq_prod_vertex_bethe` (194 → 125 lines) through `exists_pairwise_messages` (the pairwise messages of the incidence graph built from `R` and `V`), and `IsingEnergy.integral_tilted_isingEnergy_mul_le` (121 → 107 lines) through the generic `Finset.sum_piecewise_swap` and `Finset.sum_nonpos_of_forall_sum_piecewise_nonpos` (a sum over configurations is the average over `z` of the sums over `x` of `F (S.piecewise x z)`, for any dependent `∀ i, β i`; no earlier version existed in the repository or Mathlib). `SparseFerromagnet.tendsto_integral_magnetization_binomialRandom` (110 → 100 lines) through the generic `LipschitzWith.abs_sub_le_mul_sum_of_mem_Icc` (`ForMathlib/Analysis/Normed/LipschitzBracket.lean`: a `K`-Lipschitz function of a vector bracketed coordinatewise by `B ≤ M ≤ U` changes by at most `K ∑ (U - B)`; any finite index type, not `Fin m`). Second round (the lengths are in lines). (2026-12-24: `LipschitzWith.abs_sub_le_mul_sum_of_mem_Icc` and `LipschitzWith.abs_sub_le_mul_sum_add_mul_sum_ite` were replaced by the more general `LipschitzWith.dist_le_mul_sum_dist` in `ForMathlib/Topology/MetricSpace/LipschitzPi.lean`.)

  - `Bethe.prod_lintegral_bpProduct_le_of_correlation` (191 → 79) and `prod_sum_bpProduct_le_of_attractive` (142 → 65) through two private lemmas on the lifted edge product and through the public `exists_sign_forall_sum_units_mul_sub_pow_nonneg`, `exists_nonneg_correlation_units_ennreal` and `MeasureTheory.one_le_lintegral_pi_prod_mul_ofReal_prod_one_add` (`Probability/Moments/PositiveMoments.lean`).
  - `SparseFerromagnet`: the covariance and magnetization limits (164 and 110 → 76) through private lemmas on the tree covariance and the bracket, with the public `LipschitzWith.abs_sub_le_mul_sum_add_mul_sum_ite` and `SimpleGraph.tendsto_binomialRandom_real_edist_le`. (2026-12-24: `LipschitzWith.abs_sub_le_mul_sum_of_mem_Icc` and `LipschitzWith.abs_sub_le_mul_sum_add_mul_sum_ite` were replaced by the more general `LipschitzWith.dist_le_mul_sum_dist` in `ForMathlib/Topology/MetricSpace/LipschitzPi.lean`.)
  - `SparseFreeEntropy.tendsto_integral_pair_binomialRandom` (126 → 51) through the private `exists_lipschitz_extension_correlation`.
  - `PottsBP.IsTree.mul_prod_bpEdge_eq_prod_bpVertex_real` (87 → 75): it now applies `ENNReal.toReal` to the `ℝ≥0∞` formula, which needs no nonnegativity bookkeeping, and shares `SimpleGraph.sum_pairWeight_univ_eq_ofReal` (`PairwiseTree.lean`, dependent finite state types) with `AttractiveBethe.lean`, whose private copy is deleted.
  - `FactorGraphBethe.prod_edge_bethe_eq_prod_vertex_bethe` (111 → 72) through private lemmas for the two vertex terms and the edge term, valid for any messages.
  - `IsingEnergy.integral_tilted_isingEnergy_mul_le` (98 → 65) through private lemmas for the energy decomposition and the comparison with the plus boundary condition, with `mul_integral_count_tilted`.
  - `RandomFieldCavity.exists_isFixedPt_zeroTemperature_magnetized` (182 → 77): the three-atom law is now a `Measure.sum` of Dirac masses, so its threefold product is given by the existing `Measure.pi_sum_smul_dirac`, and the measurability and integrability steps disappear; the stochastic-order step is the private `le_sum_integral_projIcc_add_gaussianReal`.
  - Found on the way: `MeasureTheory.integral_sum_smul_dirac` (`WeightedSumExpRatioTilt.lean`) repeated Mathlib's `integral_sum_dirac` and is deleted.

  Proofs over 80 lines elsewhere in the library were not part of this item.
- [x] **Z3. `classical` (checked 2026-12-20; all occurrences are needed).** The `classical` tactic lines of `IsingRecursionBounds.lean` (5), `IsingEnergy.lean` (4) and `FactorGraphMatching.lean` (2) and the `open Classical in` lines of `SparseFerromagnet.lean` were deleted and the files rebuilt: every one fails (`DecidableEq V` for an arbitrary finite `V`; `Fintype G.edgeSet` for a graph `G` that varies in `∫ G, …`, which cannot carry a `DecidableRel` instance; `Fintype (incidence scope).edgeSet`). They stay, as R15 records for `IsingPairCorrelation.lean`; `SparseFreeEntropy.lean` (4) and `SparseBetheFreeEntropyLimit.lean` (1) have the same cause as `SparseFerromagnet.lean`.
- [x] **Z4. Rest of M12 (done 2026-12-20).** `integral_pi_fin_two_eq_integral_prod` now replaces `measurePreserving_finTwoArrow …integral_comp'` in `FreeEnergyComparison.lean` and `GaussianSmoothingPath.lean`. The other three call sites (`DovbyshSudakovLimit.lean` twice, `RandomParameterCounterexample.lean`) use the `MeasurePreserving` structure itself (integrability transfer, composition with `restrict_infinitePi`), not an equality of integrals, so the lemma does not apply.
- [x] **Z5. `unfold` outside the new files (done 2026-12-20).** `IsingEnergy.lean` now uses `simp only [isingEnergy_apply]; fun_prop`.
- [x] **Z6. `let` in statements (done 2026-12-20).** `IsTree.mul_prod_bpEdge_eq_prod_bpVertex_real` and `IsTree.potts_bethe` take `χ` and `hχ : ∀ i j s, χ i j s = (m i j s * (∫⁻ t, m i j t ∂count)⁻¹).toReal`, as `FactorGraph.prod_edge_bethe_eq_prod_vertex_bethe` does.

Two Octo searches (the Potts edge weight against a normalized message; the Bethe formula on a tree factor graph) returned only the declarations themselves and the pairwise theorems they are derived from, so no new duplicate was found there.

### Duplicates and generalizations found in the merge of `origin/main` at `7b1b0d6d` (2026-12-18): open

The merge brought in the factor-graph, Bethe and Potts files (Chapters 5 and 6) and the G5b files.
Two read-only reviews (Octo plus `grep`) compared them with the repository and Mathlib. Items already
settled in R17--R23 below are not repeated. Ordered by value; for each, fix it or record why it is kept.

Merge repairs (done in the merge commit `2fe71811`):
- Fixed (2026-12-18): `thm:inference-zk:fixed-edges` no longer claims `\leanok` or the four
  missing `FixedCardinalityTransfer` names (only the existing
  `ProbabilityTheory.integral_uniformOn_coe_finset` remains in `\lean{}`), and `lean_decls` was
  updated so `check_blueprint_decls.py` passes.
- Old names in the incoming code: `abs_intCast_units` is now `abs_unit_intCast`, and
  `integral_id_poissonMeasure` / `integrable_id_poissonMeasure` are now the `natCast` versions.

Done / Open:
- [x] **M1. Namespace of `CompoundPoissonVariation.lean`.** Moved into `namespace ProbabilityTheory`;
      updated `inference_zdeborova.tex` and `blueprint/lean_decls`.
- [x] **M2. "Almost every coordinate" lemmas.** Replaced `ae_forall_abs_sub_le_infinitePi` and
      inline blocks with `Measure.ae_forall_infinitePi` and a private `ae_forall_snd_infinitePi`.
- [x] **M3. Lipschitz facts that exist.** Replaced hand-written Lipschitz `have`s in
      `CompoundPoissonVariation.lean` with `LipschitzWith.norm_sub_le` and
      `LipschitzWith.integrable_comp`.
- [x] **M4. Weaker hypothesis for the first-order compound bound.** Weakened
      `integrable_compoundLaw_of_lipschitz` and `abs_integral_compoundLaw_sub_le_of_lipschitz` to
      `Integrable id ν` via Wald's identity (`integrable_and_integral_sum_range_infinitePi`),
      with bound `L * r * ∫ u, |u| ∂ν`. Updated callers in `SparseBetheFreeEntropy.lean`.
- [x] **M5. One-use or over-specific lemmas in `CompoundPoissonVariation.lean`.** Removed
      `sum_range_natCast_eq` (used `Finset.sum_range_id_mul_two`) and
      `integral_sum_range_poissonMeasure` (inlined via `integral_smul_poissonMeasure`); generalized
      `indepFun_sum_infinitePi`, private `measurable_of_countable_prod`, and private
      `integral_prod_prod`.
- [x] **M6. `compoundLaw`** Kept: it is used in ~15 statements across `CompoundPoissonVariation.lean`,
      `SparseBetheFreeEntropy.lean`, and `SparseBetheFreeEntropyLimit.lean`, and names the law of
      `f ω + ∑_{i<K} u_i` directly in the blueprint (`def:inference-zk:sparse-bethe`).
- [x] **M7. Hyperbolic facts re-proved in `PottsIsing.lean`.** Added `Real.cosh_add_mul_sinh_pos`
      in `Tanh.lean` and used `Real.mul_tanh_mem_Ioo` and `Real.cosh_add_mul_sinh` in
      `PottsIsing.lean`.
- [x] **M8. R20 is only half done.** Moved `Real.tanh_nat_mul_artanh` to `Artanh.lean` and updated
      blueprint/`lean_decls`. Kept the algebraic proofs of `two_mul_rhs_sub_one`,
      `neg_tanh_nat_mul_artanh`, and `ising_bp_iff` in `PottsIsing.lean`: `two_mul_rhs_sub_one` is
      purely algebraic (for all `β, m` with `|m| ≤ 1`, including `|m| = 1` where `cavityMagnetization_eq_tanh`
      cannot apply because its `hm0` requires strictly positive messages), and
      `neg_tanh_nat_mul_artanh` is 10 lines via `Real.tanh_nat_mul_artanh`; `neg_tanh_nat_mul_artanh_eq_ising`
      records the identification with the Ising update at `J = -β/2`.
- [x] **M9. Repeated blocks in `SparseBetheFreeEntropy.lean`.** Used `γ.fst`/`γ.snd`, shared
      coordinate block `hν_coord`, `Real.log_cosh_nonneg`, new `Real.abs_log_cosh_le_abs`
      (`Tanh.lean`), new `Real.abs_log_one_add_tanh_mul_tanh_div_le_log` and
      `Real.abs_log_one_add_tanh_mul_tanh_div_le` (`TanhSecondDifference.lean`), and added
      `sparseBetheFreeEntropy_def` (part of M17).
- [x] **M10. Repeated blocks in `SparseFerromagnet.lean`.** Extracted private
      `measurable_tanh_recursion_div` and `abs_tanh_div_tanh_le` and replaced all repeated inline
      blocks in `SparseFerromagnet.lean`. (The `exists_forall_eventually_integral_abs_magnetization_sub_lt`
      bracket bound is already shared via `tendsto_integral_integral_bracket`.)
- [x] **M11. Uses of the new `Real.tanh_nonneg` / `Real.tanh_pos` and a `Real.tanh_ne_zero`.**
      Added `Real.tanh_ne_zero` in `Tanh.lean`; used `Real.tanh_nonneg`, `Real.tanh_pos`,
      `Real.tanh_ne_zero`, and `Real.hasDerivAt_log_cosh` in `TanhSecondDifference.lean`,
      `FerromagneticCavity.lean`, `SparseBetheFreeEntropy.lean`, and `TanhAddition.lean`.
- [x] **M12. `integral_pi_fin_two_thermodynamic`** Extracted `MeasureTheory.integral_pi_fin_two_eq_integral_prod`
      in `MeasureTheory/Constructions/Pi.lean` and used it in `integral_pi_fin_two_of_integrable`
      and `SparseBetheFreeEntropyLimit.lean` (remaining 3 callers can be migrated later).
- [x] **M13. Matching factor graph.** Added `SimpleGraph.IsRegularOfDegree.two_mul_card_edgeFinset`
      in `ForMathlib/Combinatorics/SimpleGraph/ProdEdges.lean` and used it in both
      `PottsFerromagnet.lean` and `FactorGraphMatchingRegular.lean`. Added
      `FactorGraph.card_scope_eq_degree` via `G.incidenceFinset` and `G.card_incidenceFinset_eq_degree`,
      and proved `sum_card_scope_eq_two_mul_card_edgeFinset` in two lines from
      `G.sum_degrees_eq_twice_card_edges`. Kept the explicit `scope` / `hscope` parameters in the
      matching theorems so callers with any equivalent scope representation remain compatible.
- [x] **M14. Derivative blocks of `BetheFreeEntropy.lean`.** Added
      `hasDerivAt_sum_mul_ite_pred_mul` in `DerivUpdate.lean`, derived `hasDerivAt_sum_mul_ite_mul`
      as a corollary, and used it in `hasDerivAt_betheFreeEntropy_chi`.
- [x] **M15. Potts Bethe formulas.** Added `SimpleGraph.potts_ferromagnet_bethe_general` for any
      finite graph and derived `SimpleGraph.potts_ferromagnet_bethe` from it via
      `IsRegularOfDegree.two_mul_card_edgeFinset`. Kept `potts_paramagnet_bethe` independent
      (it holds for `q ≥ 1` without `2 ≤ q` or `DecidableEq Λ`, and is 12 lines), and kept the
      two-line local `0 < 1 - θ/q` in `PottsStability.lean` (which takes an arbitrary real `θ < q`,
      not `θ = 1 - exp(-β)`).
- [x] **M16. `IsTree.potts_bethe`** (`PottsBP.lean`) Extracted the general real-valued corollary
      `SimpleGraph.IsTree.mul_prod_bpEdge_eq_prod_bpVertex_real` for any nonnegative symmetric real
      weight `W : Λ → Λ → ℝ` on a finite alphabet `Λ`, and derived `IsTree.potts_bethe` from it.
- [x] **M17. Thin wrappers and `unfold`.** Added `FactorGraph.betheFreeEntropy_def` and
      `SimpleGraph.sparseBetheFreeEntropy_def` and replaced `unfold betheFreeEntropy` /
      `unfold sparseBetheFreeEntropy` and `unfold SimpleGraph.bpProduct`. Kept
      `FactorGraph.pairwiseWeight` (used in 12+ places across `FactorGraph.lean`,
      `FactorGraphBethe.lean`, `FactorGraphIndependentSet.lean`, and needed as the `ψ` argument to
      `PairwiseTree` with `State` dependent types), `lintegral_count_inr` (used twice to bridge
      `State scope Λ (.inr a)` with `scope a → Λ`), and the small helper
      `Potts.tendsto_one_sub_one_sub_exp_mul` (used twice in `PottsCurieWeiss.lean`).
- [x] **M18. Optional generality.** Settled 2026-12-19 (see "Generality audit (2026-12-19)" at the
      top of this section): the first two items were done, the other three kept.
      `integral_infinitePi_mul_of_ne` builds by hand the map of
      `measurePreserving_eval_pair_infinitePi` and could allow a measure `μ i` per coordinate;
      `CouplingQuadratic.abs_integral_prod_sub_sub_le` works for couplings on `X × X` with `dist`;
      the `SlopeNat` limits for `𝕜 → F`; `abs_sub_sub_sum_le_of_second_difference` for `ψ : E → F`;
      the universes of `ι` and `Λ` in the pairwise section of `FactorGraph.lean` (forces `V : Type`).
      Low value.

No duplicate was found for `MatchingBethe.lean`, `BoolPi.lean`, or the Curie--Weiss Potts limit. The
mixed second difference of `MixedSecondDifference.lean` is not the symmetric second difference of
Panchenko's Lemma 3.3 (`ContactPointPerturbation.lean`).

### Duplicates found in the merge of `origin/main` at `0f11454f` (2026-12-17): done

No declaration was added twice under one name. The overlaps in substance:

- [x] One-root argument for strictly concave functions: `StrictConcaveOn.neg_of_mem_openSegment`
      (`ForMathlib/Analysis/Convex/StrictConcaveSign.lean`, ordered modules), used in
      `TanhFixedPoint.lean` and `StrictConcaveUniqueMaximizer.lean`.
- [x] The `Real` facts about `log (2 cosh)` moved from `Integral/LogCoshShift.lean` to
      `SpecialFunctions/Tanh.lean`. (The sandwich in `rfim_rs_potential_sub_mul_mem_Icc` already
      used these lemmas; the first note about it was wrong.)
- [x] The local `have htanh : Measurable tanh` lines are gone (`continuous_tanh` is `fun_prop`).
- [x] The four `have hp` in `AnnealedReplicaSymmetry.lean` are gone: the instance for a tilted
      counting measure is in `Integral/FiniteTilted.lean`.
- [x] `IsGaussian.integrable_id` replaces `memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)`.
- Kept: `integrable_tanh_add` is the case `k = 1` of `integrable_tanh_pow`; deriving it would import
  `Integral/SqSub.lean` to save three lines. The first note, that several files prove it inline, was
  overstated.

### Review of the new results (2026-12-15, up to merge `168b4dd8`)

The work of Sections 1.5, 1.6, 2.1--2.3 and Appendices 1.A--1.C accords with this plan. The full report, with compiled Lean
for the items marked "A", is `docs/agent_reports/20261215_plan_conformance_review.md` in the autoform workspace. In order:

- [x] **Free-entropy limit without probability (A9, A10).** *Done 2026-12-15, `FreeEntropyLimitFixedFields.lean`; A10 holds for pairwise independent, identically distributed, integrable fields on any probability space.* The lower bound and the finite-cover upper bound of Section 2.3
  hold for every fixed field. If `N⁻¹ ∑ᵢ log 2cosh(β(hᵢ + m)) → Λ m` for every `m`, then
  `N⁻¹ log Z_N(h) → sup_m (Λ m - β m²/2)`. Consequences: almost sure convergence for every integrable field law,
  non-identical laws whenever the averages converge, and the Curie--Weiss pressure for `β ≥ 0` (constant field).
- [x] **Mean-field estimate with the variance (A11).** *Done 2026-12-15 for `|X| ≤ R`, with error `R|β|³ cosh(Rβ)² Var X`; the older bound is kept, also for `|X| ≤ R`.* Theorem 5 holds with error `|β|³ cosh(β)² Var(X)` instead of
  `2|β| cosh(|β|+|h|) √Var(X)`: order `1/N` instead of `1/√N` when the variance is of order `1/N`. Restate the Curie--Weiss
  corollary and add a blueprint remark.
- [x] **Conditional law of one spin for any energy (A12)** *Done 2026-12-16: `real_cond_pair_count_tilted`, `SpinGlasses.real_cond_spin_count_tilted`.*, of which `curieWeiss_spin_conditional_prob` is a case. Add a lemma
  that links it to the tilted measure; the present statement is only an identity between exponentials.
- [x] **Finite cover for a general energy (A6)** *Done 2026-12-16: `log_sum_exp_le_add_log_sum_sum_exp` (`LogSumExp.lean`); `log_rfimPartition_le` uses it.*: `log ∑ exp E ≤ ε + log ∑_j ∑ exp (T j)` if every configuration has a `j` with
  `E ≤ ε + T j`. It is the tool for the convex interaction and Potts items of Section 2.3.
- [x] **Lemma 5 in covariance form** *Done 2026-12-16: `abs_integral_mul_div_integral_sub_integral_le_sqrt_variance` (`ReweightedMean.lean`).*: `√Var(O) · √Var(W) / 𝔼 W`, without `|O| ≤ C`. Not compiled.
- [x] **Energy density** *Done 2026-12-16: `tendsto_inv_mul_integral_curieWeiss_exponent_of_nonneg`.*: derive the hypothesis `hc` of `tendsto_inv_mul_integral_curieWeiss_exponent` for `β ≥ 0`. Not compiled.
- [x] *Closed 2026-12-17: the runner prompt is maintained again (changed 2026-12-16), so it stays.* **Small repairs.** *Done 2026-12-15 except the old runner prompt.* Delete `SpinGlasses.integrable_comp_eval_pi` (it is Mathlib's `MeasureTheory.integrable_comp_eval`).
  In `FreeEnergyDensity.lean`, correct the name of a missing theorem in the module text and the docstring of
  `hasDerivAt_log_partition`. Delete or replace by a pointer the old runner prompt `docs/portkey_autoformalization_prompt.md`.

### Generality audit, 2026-12-15

Full report: `docs/agent_reports/20261215_generality_audit.md` in the autoform workspace.

Applied in this chapter's files:
- The replica trick (`ReplicaTrick.lean`) holds on any probability space for exponents with `|f a| ≤ C + R |Y|`, where `exp (ε |Y|)` is
  integrable. Independent real fields are the case `Y = ∑ |h i|`.
- The fluctuation--dissipation bound (`FluctuationDissipation.lean`) is `B - A` for values in `[A, B]` and any finite nonzero measure.
- The `L¹` law of large numbers (`SampleMeanL1.lean`) takes values in a Banach space and needs only integrability.
- `0 < β` became `0 ≤ β` in the two theorems that identify the limit with `sup inf`.
- The free-entropy limit for fixed fields, almost sure convergence, and the mean-field estimate that is linear in the variance are new.
- `sum_exp_sum_sum_eq_prod_prod_sum` allows an alphabet that depends on the site and the replica.

Kept, with the reason:
- `rfimPartition` uses `Fin N`. A finite type `ι` would need `Fintype.card ι` in the coupling, and no caller needs another index type.
- `Integrable id μ` for the fields is necessary (counterexample in the blueprint). `0 ≤ β` is necessary in the limit theorem.
- The limits of the log-cosh integrals at `±∞` stay for probability measures; the other lemmas of these files hold for finite measures.

To do (duplicates and possible generalizations; names, proposal, state):
- [x] *Done 2026-12-16: restated for any measure.* `FreeEnergyDensity.*` is stated for a sum over a finite type. The statements follow from the `cgf` of `-H` for any measure, on the
  interior of `integrableExpSet`.
- [x] *Done 2026-12-16 (A6).* `log_rfimPartition_le` is a finite-cover bound for a general energy (item A6 above). Prove A6 in `ForMathlib` and derive it.
- [ ] *Kept: the interpolation is the proof of the notes.* `inv_mul_sum_log_two_mul_cosh_sub_le_inv_mul_log_rfimPartition` also follows from `mean_field_energy_eq` without the interpolation.
  Keep the interpolation, because it is the proof of the notes.
- [x] *Done 2026-12-16: `LogSumExpDeriv.lean`.* The softmax identities in `GaussianLogSumExpVariance.lean` and `LogSumExpShift.lean` should share one definition-free lemma file.
- [x] *Done 2026-12-16.* `sq_integral_abs_le_integral_sq` belongs in `CauchySchwarz.lean`.
- [x] *Done 2026-12-16: duplicate deleted.* `integrable_comp_of_continuous_of_abs_le` (`QuenchedProductConcentration.lean`) is the case `E = J → ℝ` of the new
  `MeasureTheory.integrable_comp_of_continuous_of_ae_norm_le` (`IntegrableOfBound.lean`), which needs the bound only almost everywhere.
- [ ] *Kept 2026-12-16: the uniform integrability argument is no shorter than the two-sided bound it would replace.* `tendsto_inv_mul_integral_log_rfimPartition` (limit of the mean) may follow from the almost sure limit and uniform integrability.
  Not tried. It would remove `inv_mul_integral_log_rfimPartition_le`.

### CI: the Talagrand book build overflows the Lean stack

- [ ] *Still open: needs a CI run.* `scripts/build_talagrand_book.sh home_page/talagrand` fails on push with
  `Stack overflow detected. Aborting.` while evaluating 5208 `#check` commands in
  `book/typstverso/ExportLean.lean`. Reproduce locally, find the cause, fix it. The same builder
  makes the Zdeborova book, so it is checked too.
  *Review 2026-12-14:* commit `7f74f034` gives each pretty-printer run its own name-generator prefix (`withFreshBinderIds` in `book/typstverso/ExportLean.lean`, recorded in `VENDORED.md` and `lml-changes.patch`). Tick this item only after a CI run of the book build passes.
  *Local check 2026-12-14:* both books build in full with that commit (Talagrand about 135 minutes
  with 6 jobs, Zdeborová under 3).

### Review feedback (2026-12-14, plan conformance of `f530c5d0..87be8373`)

Source inspection only; nothing was compiled. Full report: `docs/agent_reports/20261214_agent1_plan_conformance_review.md` in the autoform workspace. Ranked:

- [x] **Curie–Weiss (4.14) proved twice.** *Done 2026-12-14 (agent 5): `gibbs_mass_le_of_le` in `Concentration.lean` now takes any `Fintype ι`; `gibbs_mass_le_of_le_card` deleted, its caller `curieWeiss_ldp_upper` and `tendsto_gibbs_mass_of_lt` use the one lemma. Still open: restating the `Fin N` `tendsto_gibbs_mass_*` theorems for families `ι n` along a filter and sharing the grid-point step with `curieWeiss_ldp_upper`.* `gibbs_mass_le_of_le` (`CurieWeiss/Concentration.lean:35`, `Fin N`) and `gibbs_mass_le_of_le_card` (`CurieWeiss/LargeDeviations.lean:42`, any `Fintype ι`) have the same statement and proof. Keep the `ι` version under the old name in `Concentration.lean`. Then restate the `Fin N`-only `tendsto_gibbs_mass_*` results for a family `ι n` along a filter. One core lemma can serve them and `curieWeiss_ldp_upper`: a uniform gap `φ ≤ Φ − c` on `S ∩ [−1, 1]` gives eventual mass `≤ exp (−N b)` for every `b < c`.
- [x] **One spelling for the magnetization law.** *Done 2026-12-14 (agent 5): `cwBoltzmann` (a one-line wrapper with one user) is inlined into `cwMagLaw`; `curieWeiss_ldp_upper`/`_lower` are now stated with `cwMagLaw (ι n) β h₀`; the private bridge is public as `cwMagLaw_apply` (mass = the ratio of sums of `Concentration.lean`). The `⊤` σ-algebra stays inside `cwMagLaw`: the default product σ-algebra on `ι → ℤˣ` (from `Units.instMeasurableSpace`) is not discrete, so `[DiscreteMeasurableSpace (ι → ℤˣ)]` binders would not be satisfiable by instance search.* `cwBoltzmann` and `cwMagLaw` (`LargeDeviations.lean:109, 117`) install `⊤` through `letI`. Meanwhile `curieWeiss_ldp_upper`/`_lower` inline the same `map`, and `Concentration` uses a ratio of sums. Delete the two definitions and state everything with `[MeasurableSpace (ι → ℤˣ)] [DiscreteMeasurableSpace (ι → ℤˣ)]` binders and the inline Mathlib expression, or keep one and use it everywhere.
- [x] **(1.14) statement carries no large-deviation content.** *Done 2026-12-16: `tendsto_inv_mul_log_integral_exp_mul_cwMagLaw` (Varadhan form).* `curieWeiss_freeEntropy_sub_eq_sSup_legendre` (`LargeDeviations.lean:377`) is an algebraic identity: `h'm − (Φ₀ − φ₀ m) = φ_{h'} m − Φ₀`. Prove it directly with `sSup_sub_add_const_image`, or restate it as the Varadhan limit of `N⁻¹ log ∫ exp (N h' m) d(law)`.
- [x] **Gibbs variational inequality in three forms.** *Done 2026-12-14 (agent 5): `MeasureTheory.integral_le_log_integral_exp` now assumes only `Integrable A` and `Integrable (exp ∘ A)` and lives in `CGFConvex.lean` as the `t = 1` case of `mul_integral_le_cgf`; the tilted form in `SplitDifference.lean` is now its corollary; the `GibbsVariational` docstring names both special cases. The tilted form was not derived from the general trial-measure theorem because that needs `SigmaFinite μ` and integrability of `e` under the tilt.* The forms are `InformationTheory.integral_sub_integral_llr_le_log_integral_exp` (`GibbsVariational.lean:65`, general trial measure), `MeasureTheory.integral_tilted_le_log_integral_exp_add_sub_log_integral_exp` (`SplitDifference.lean:74`) and `MeasureTheory.integral_le_log_integral_exp` (`TiltedSecondOrder.lean:70`, bounded `A`). Make the general theorem the reference and cross-reference the docstrings. Restate the third with integrability instead of boundedness, as the `t = 1` case of `ProbabilityTheory.mul_integral_le_cgf`.
- [x] **Small duplicates.** *Done 2026-12-14 (agent 5) (the `bddAbove` pair done the same day by agent 2: both now follow from the new `BddAbove.image_sub_of_bddBelow` in `ForMathlib/Algebra/Order/Group/BddAboveImageSub.lean`; the private `curieWeiss_zero_field_rate_bddAbove` in `CurieWeiss/Legendre.lean` is kept, since its proof is the two-line compact-image argument for a continuous function and does not go through either lemma): `eq_smul_id_real` deleted (its two uses in `sSup_sub_legendre_real_eq` use `map_smul` directly; the private GartnerEllis helper stays private); `cgf_tilted_eq_log_integral_exp_sub` deleted, callers and the diluted blueprint use `ProbabilityTheory.cgf_tilted`.* `eq_smul_id_real` (`Convex/Legendre.lean:348`) and the private `coe_continuousLinearMap_real_eq_mul` (`GartnerEllis.lean:742`) are both `ContinuousLinearMap.ext_ring`. `bddAbove_sub_of_isCompact_continuousOn_lowerSemicontinuousOn` (`VaradhanLDP.lean:39`) and `bddAbove_sub_image_of_isCompact` (`Legendre.lean:61`) should both follow from `BddAbove (g '' s) → BddBelow (f '' s) → BddAbove ((g − f) '' s)`. `cgf_tilted_eq_log_integral_exp_sub` (`LogPartitionRemovedTerm.lean:82`) is now an alias of `ProbabilityTheory.cgf_tilted`; move its two callers and its blueprint reference (`spinglasses_talagrand_diluted.tex`) to `cgf_tilted` and delete it.
- [x] **Removable hypothesis.** *Done 2026-12-16: `hf_top` removed (`ae_le_of_continuousAt_of_ae_separated`).* `hf_top : ∀ᵐ x ∂μ, f x ≤ f x₀` in `tendsto_integral_tilted_mul_atTop` (`TiltedLaplace.lean:82`) and its three ratio corollaries follows from `hf_cont` and `hsep`, as in `87be8373` for `LaplaceMethod`.
- [x] **Taylor file.** *Done 2026-12-14 (agent 5), partly: `isLittleO_sub_taylor_two_of_contDiffOn` is now a 10-line corollary of Mathlib's `taylor_isLittleO`. The `HasDerivWithinAt`/`HasDerivAt` forms are kept: they need `f''` only at `x₀` (Mathlib's Taylor theorem needs `C²`), and `Convex.isLittleO_pow_succ_real` is the first-order step lemma, not the same statement.* `isLittleO_sub_taylor_two_of_contDiffOn` (`QuadraticTaylor.lean:142`) is Mathlib's `taylor_isLittleO` at `n = 2`. The one-variable `isLittleO_sub_taylor_two_of_hasDerivWithinAt` (`:95`) is Mathlib's `Convex.isLittleO_pow_succ_real`. Keep only the Fréchet versions, which need second-order differentiability at the point only.
- [x] **Docstrings and placement.** *Done 2026-12-16, except the optional rename of `SpinGlasses/MeanField.lean` (kept: a rename changes no statement).* `tendsto_setIntegral_exp_mul_div_exp_mul_sqrt_atTop` (`LaplaceMethod.lean:144`) still mentions the bound removed in `87be8373`. `integral_pi_bernoulliMeasure_prod_spin` (`SpinGlasses/MeanField.lean:46`) is model-free and belongs in `ForMathlib` next to the Bernoulli lemmas of `LogLikelihoodRatio.lean`. Two files named `MeanField.lean` (`SpinGlasses/` and `CurieWeiss/`) are uninformative; consider `SpinGlasses/HypercubeMeanFieldBound.lean`.
- [ ] **Optional.** *Declined 2026-12-14 (agent 5): no theorem needs it yet; the real `sSup` conjugate (needs bounded-above images, used for Fenchel--Moreau on `[-1, 1]`) and the `EReal` rate function (allows `+∞`, needed by Gärtner--Ellis) are different objects.* Add a bridge lemma between the real `sSup` conjugate of `Convex/Legendre.lean` and the `EReal` `⨆` rate function of `GartnerEllis.lean`, plus a conversion between the LDP-bound shapes of `VaradhanLDP` and the Gärtner–Ellis conclusions. Then the two developments can be chained without restating.


### Section 1.5 (the field-theoretic computation): open items

- [x] **Exercise 1.3 and the complex saddle point.** *Done 2026-12-16: `ForMathlib/Analysis/Complex/SteepestDescent.lean`, blueprint `thm:inference-zk:steepest-descent`. The contour argument for the Curie--Weiss integral itself is still not formalized (the limit is proved by counting).* The contour deformation behind
  `Φ = extr g` is not formalized; the exact limit is proved by counting and agrees with the extremum
  of `g` (Theorem `action-extremum`). To do: Part I of the exercise (mean value property of
  holomorphic functions, so no local extrema; Mathlib has the maximum modulus principle and Cauchy
  integral formula), then the steepest-descent asymptotics of `∫_γ h e^{λ f}`.
- [x] **Dual representation on a finite state space** *Done 2026-12-16: `sum_negMulLog_real_singleton_eq_iInf` (`GibbsVariational.lean`).* (generalizes
  `Real.binEntropy_eq_iInf_mul_add_log_two_mul_cosh`, which is the case `Ω = ℤˣ`):
  `∑ a, negMulLog (p a) = ⨅ y : Ω → ℝ, (∑ a, p a * y a + log ∑ a, exp (-y a))`. The inequality is
  `integral_add_sum_negMulLog_le_log_sum_exp`; equality at `y = -log p` when `p > 0`; the infimum
  is approached on the boundary otherwise. Gives Potts and `q`-ary models. No caller yet.
- [ ] *Kept 2026-12-16: no caller.* **Vector order parameter** (higher dimension). `∑ i, binEntropy ((1 + m i) / 2) =
  ⨅ y : ι → ℝ, ∑ i, (y i * m i + log (2 cosh (y i)))` (an infimum of a separable sum), and the
  stationarity equations of `½ mᵀJm + h·m + ŷ·m + ∑ i log (2 cosh (ŷ i))` for symmetric `J`:
  `ŷ = -(J m + h)` and `m = tanh (J m + h)` coordinatewise. The scalar Curie--Weiss action is
  `J = (β/N)·𝟙𝟙ᵀ` restricted to constant `m`. This is the naive mean field of
  `SpinGlasses/MeanField.lean` (whose bound is the weak-duality half) and the TAP/Hopfield
  setting. No caller yet.
- [ ] *Kept 2026-12-16: no caller.* **Cramér form.** `binEntropy ((1 + t) / 2) = log 2 - I(t)` with `I = (log cosh)^*` the
  Cramér rate function of a fair sign (`+∞` outside `[-1, 1]`). State it with the `EReal` rate
  function of `GartnerEllis.lean` (the bridge item under Review feedback), then for a general
  two-point law through `klDiv`, then for a probability measure on a finite-dimensional space
  (Legendre transform of the cumulant generating function equals the least relative entropy at
  fixed mean).
- [ ] *Kept 2026-12-16: no caller.* **Fourier coefficients on the circle.** State `choose_mul_two_pi_eq_integral_cos_pow` with
  Mathlib's `fourierCoeff` on `AddCircle (2 * π)` instead of an interval integral, and for general
  site weights: `∑_σ 1[∑σ = k] ∏ w i (σ i)` is the `k`-th Fourier coefficient of
  `∏ i (w i 1 e^{iθ} + w i (-1) e^{-iθ})`. No caller yet.
- [x] **Finish the `log (2 cosh x)` clean-up.** *Done 2026-12-16.* `Real.log_two_mul_cosh` is now the one statement;
  inline copies remain in `Replica/Moments/RealMomentGuerra.lean`,
  `DecoupledSystems/SKFirstMoment.lean`, `Hopfield/CurieWeiss/PartitionBounds.lean`,
  `Hopfield/CurieWeiss/Cavity.lean` and the two `hl1`/`hl2` steps of
  `Real.log_two_sub_binEntropy_tanh`. Migrate them (each sits inside a larger `simp`/`rw`).
- [x] **Model-free one-spin sums.** *Done 2026-12-16: `Real.sum_units_int_exp_mul` is in `HypercubeProduct.lean`.* `Real.log_two_sub_binEntropy_tanh`'s file has private
  `log_sum_exp_oneSpin` and `oneSpin_gibbsFunctional`, which restate `sum_units_int_exp_mul`
  (`ForMathlib/Probability/Gibbs/NestedReplicaPair.lean`) and `integral_count_tilted_spin_eq_tanh`
  (`Talagrand/Hanen`). `ForMathlib` cannot import `SpinGlasses`, so move the model-free fact to
  `ForMathlib/Algebra/BigOperators/HypercubeProduct.lean` first (keeping the old name as an alias
  would be a parallel name; migrate callers instead).

### Hypothesis audit and further generalizations (Sections 1.5--2.1, 2026-12-15)

Audit: every Lean hypothesis of the theorems added for Sections 1.5, 1.6, Appendix 1.A--1.C and 2.1
was compared with the notes. Hypotheses that the notes derive or that the proof does not need were
removed:
- `abs_integral_sinh_div_integral_cosh_sub_tanh_le`: `MemLp X 2` is now derived from `|X| ≤ 1`; only
  measurability remains. The Curie--Weiss corollary needs no hypothesis.
- Lemma 5 (`ReweightedMean.lean`): `MemLp W 2` is now derived from `|W - c| ≤ D`, `D ∈ L²`.
- `Real.tanh_mul_add_eq_and_mul_one_sub_sq_eq_one_iff`: `1 < β` weakened to `0 < β`.
- `variance_log_sum_exp_inner_le` and the i.i.d. version: `Nonempty α` removed (empty sum gives `log 0 = 0`).
Kept: `|t| ≤ 1` in the dual entropy and `|m| ≤ 1` in the action (real `⨅` of an unbounded-below family
is `0`); `0 ≤ L` and `0 < a` in Lemma 5 (`L < 0` forces `W = c`, so the bound is true but needs a separate
argument; `a > 0` is the book's `cosh ≥ 1`); `0 < N` in Exercise 1.1 (equality at `N = 0`).
The assumptions of `tendsto_integral_last_spin_curieWeiss` (`hmax`, `huniq`) are the notes' "if `S̄`
concentrates"; the concentration itself is derived in `Concentration.lean`, not assumed.

- [ ] *Kept 2026-12-16: no caller.* **Self-averaging beyond Gaussian fields.** `variance_log_sum_exp_inner_le` holds for any Gaussian
  law on any finite-dimensional inner product space. Next: (i) the Gaussian concentration form
  `P(|F - 𝔼F| > t) ≤ 2 exp (-t² / (2 ‖T‖² R²))` (the notes' "exponentially low", `GaussianConvexConcentration.lean`
  has the machinery); (ii) fields with a general covariance `Γ` (`T = Γ^{1/2}`) and a non-centred mean `m`,
  already allowed by the lemma but not stated for `Measure.pi`; (iii) non-Gaussian i.i.d. fields
  (Efron--Stein: `Var ≤ ∑ᵢ 𝔼 Var_i`, Exercise 2.1), which needs the bounded-difference form
  `|F(h) - F(h')| ≤ β |h_i - h'_i|`; (iv) a spin system on any finite set (Potts, Hopfield patterns)
  is already covered by `α` arbitrary.
- [ ] *Kept 2026-12-16: no caller.* **Theorem 5 and Lemma 5 in higher dimension.** Vector `X` in a Hilbert space with the linear form
  `⟪w, X⟫`; replace `tanh` by the softmax for `q`-state spins (Potts cavity, Exercise 1.6 (c)).
- [x] *Done 2026-12-16: any measure.* **Free energy density.** `FreeEnergyDensity.*` is stated for `exp (-β H x)` on a finite type. Extend to
  a measure (`TiltedZeroTemperature.lean` has the derivative `hasDerivAt_log_integral_exp_neg_mul`) so that
  continuous spins and Gaussian models are covered.
- [x] **Duplicates seen while searching for Section 2.1 (resolved 2026-12-15).**
  (1) Done: `ProbabilityTheory.variance_log_sum_exp_le_of_hasGaussianLaw` (`GaussianLogSumExpVariance.lean`,
  variance `≤ v` for any centred jointly Gaussian family) now implies Panchenko's Theorem 1.2;
  `SpinGlasses.integral_sq_sub_integral_le_of_log_sum_exp` keeps its name and signature and is derived from it
  (its interpolation proof is gone). (2) Done: `logistic_eq_half_add_half_tanh` uses
  `Real.one_add_tanh_div_two_eq_sigmoid`; the private helpers were removed. In the same way
  `NeuralNetwork.tendsto_tanh_atTop/atBot` are now the one-line `Real.tendsto_tanh_atTop/atBot`
  (`TanhSigmoid.lean`, from Mathlib's `Real.tendsto_sigmoid_atTop`). (3) Checked, no change:
  `StdGaussianDirection.lean` and `ExpSq.lean` use `map_pi_eq_stdGaussian` only for the *standard* law
  (variance 1), so `map_toLp_pi_gaussianReal` (variance `v`) does not apply; the earlier claim was wrong.
  (4) Still open: the Gaussian Poincaré inequality has one caller (Theorem 7); `SKVariance`-type bounds
  elsewhere (`Perceptron/EmpiricalVariance.lean`) could use
  `variance_log_sum_exp_sum_mul_pi_gaussianReal_le`.

### Section 2.2 (the replica method): audit, duplicates, and generalizations (2026-12-15)

Done (see `rem:inference-zk:replica-comparison`): replica trick (`hasDerivAt_integral_rpow_zero`,
`tendsto_integral_rpow_sub_one_div_zero`, `ReplicaTrick.lean`, `rfimPartition` and one-site versions);
exact replicated sum and Hubbard--Stratonovich form (`ReplicatedPartition.lean`); action, critical points,
mean-field equation, `sup inf = Φ_RS(m*)`, existence of `m*`, large deviation function, Curie--Weiss as
`μ = δ_c`, energy envelope (2.2), zero temperature (2.3) (`ReplicaSymmetric.lean`, `LogCoshShift.lean`).
For Gaussian fields (2.2) holds at every `β > 0` (`SymmetricFieldEnergy.lean`), and `m*(β)` converges to the maximizer
at zero temperature (`ZeroTemperatureMagnetization.lean`).

Hypothesis audit (what the Lean statements assume that the book does not, and why):
- `Integrable id μ`: necessary (counterexample for the Cauchy law in `rem:inference-zk:replica-first-moment`);
  automatic for Gaussian fields. Replica trick: exponential moment `𝔼 exp(ε|h|) < ∞`, weakened from "all
  exponential moments" in this pass; necessary by the same remark.
- `β ≠ 0` for "every maximizer solves the mean-field equation" (at `β = 0` every `m` maximizes the constant
  `Φ_RS` but `m = 𝔼 tanh 0 = 0` fails); `β > 0` for existence of a maximizer; `β ≥ 0` for Hubbard--Stratonovich.
  The unused `0 ≤ R` hypothesis of the replica trick was removed.
- The existence of `m*` is a conclusion (`exists_sSup_iInf_rfim_action_eq`), not an assumption.
- `m ∈ [-1, 1]` in the supremum: for `|m| > 1` the infimum over `m̂` is `-∞`, which `⨅` on `ℝ` reads as `0`.
- `rfimPartition` is the only definition added (four users: variance bound, replicated sum, replica trick, HS).

Done from this list (2026-12-15): the potential results are stated for the law `ν` of the effective field
`βh` (`ReplicaSymmetric.lean`; covers `β = 0` where no maximizer is claimed, and the bridging lemmas
`integral_log_two_mul_cosh_map_mul`, `integrable_id_map_mul` give the notes' form); per-site laws
(`integral_sum_exp_replicas_eq_prod_integral`, `tendsto_integral_rfimPartition_rpow_sub_one_div` with
`Measure.pi μ`); the supremum over all `m ∈ ℝ` with an `EReal` infimum (`iSup_iInf_rfim_action_eq`; the proof
is shorter than the `[-1, 1]` version because `iInf_le` needs no `BddBelow` in `EReal`); the private
`abs_log_sum_exp_le` of `ReplicaTrick.lean` was a duplicate of `abs_log_sum_exp_le_of_forall` and was removed.

Decided against: deriving `iInf_curieWeiss_action_eq` from the RFIM statements. The Curie--Weiss lemma is the
primitive (it is the entropy duality `binEntropy_eq_iInf_mul_add_log_two_mul_cosh`), and
`iInf_rfim_action_dirac` is derived from it; the reverse would reprove the duality. Not a duplicate.

Checked, no duplicate: `SKFixedPointRS.lean` and `Perceptron/RSFixedPoint.lean` differentiate `𝔼 log cosh` in the
*Gaussian scale* (`√y`, via Gaussian integration by parts), not in a shift, so
`hasDerivAt_integral_log_two_mul_cosh_add` does not replace them. `integrable_log_sum_exp_linear_gaussian`
proves integrability of `log Z`, whereas `ReplicaTrick.zero_mem_interior_integrableExpSet_log_sum_exp` proves
integrability of `Z ^ t`; different statements (the shared bound `abs_log_sum_exp_le_of_forall` is reused).

Blueprint web rendering (plasTeX 3.1 in a scratch virtualenv, scratch copy of `blueprint/`): succeeded, the 2.2 nodes and
`prop:inference-zk:log-sum-exp-shift` appear in `chap-inference-zdeborova.html` and the dependency graph; only
bibliography/imager warnings. Not rendered in the repo's own CI toolchain.

Duplicate/generalization search after the vector shift file (2026-12-15, repo + Mathlib):
- [x] `integrable_log_sum_exp_add` duplicated `MeasureTheory.integrable_log_sum_exp` (`LogSumExpMax.lean`);
  now derived from it (coordinates of an integrable vector are integrable via `ContinuousLinearMap.proj`).
- [ ] *Kept 2026-12-16: a three-line proof; deriving it costs a change of alphabet.* `LogCoshShift.integrable_log_two_mul_cosh_add` is the `S = {±1}` case of the same statement; it could be
  derived from `integrable_log_sum_exp` too (rewrite `log (2 cosh x) = log ∑_{σ=±1} exp (σ x)`); left as is since its
  proof is three lines from `abs_log_two_mul_cosh_le`, but worth unifying once the vector `iSup_iInf` theorem exists.
- [ ] *Kept 2026-12-16: no caller.* `tendsto_integral_tanh_add_atTop/atBot` and `exists_integral_tanh_add_eq` (scalar) have vector analogues
  (softmax tends to a vertex; the gradient image is the open simplex) not yet formalized (same open item as below).
- No other duplicates of `log_sum_exp_add_tangent_le` / softmax measurability / softmax integrability found
  (`log_sum_exp_add_sub_ge` in `LogSumExpTilt.lean` is a tilt-on-a-subset bound, a different statement).

Still to do:
- [~] Vector spins (partly done 2026-12-15): `ForMathlib/MeasureTheory/Integral/LogIntegral/LogSumExpShift.lean` has the
  `|S|`-state shift calculus: `log_sum_exp_add_tangent_le`, `integrable_log_sum_exp_add`, `integrable_softmax`,
  `integral_log_sum_exp_add_tangent_le`, `hasDerivAt_integral_log_sum_exp_add_mul` (directional derivative, softmax
  weights), `integral_log_sum_exp_add_sub_inner_le` (a stationary point minimizes the Legendre functional; the
  vector form of `rfim_action_le_of_integral_tanh_eq`). Blueprint node `prop:inference-zk:log-sum-exp-shift`. The replicated sum over a general finite spin alphabet is
  `Real.sum_exp_sum_sum_eq_prod_prod_sum` (`sum_exp_replicas_eq_prod` is the `±1` case). Not rederiving the scalar
  `LogCoshShift` lemmas from these (`log (2 cosh x) = log ∑_{σ=±1} exp (σ x)`) because the scalar statements carry the
  `tanh` form used by every caller. Still open: the vector analogue of `iSup_iInf_rfim_action_eq`
  (Exercise 1.6 Potts and the vector Theorem 5). The proof of
  `iSup_iInf_rfim_action_eq` only uses the tangent inequality and the stationarity of `Φ_RS`, so it carries over;
  the existence of `m̂` with `∇Λ(m̂) = m` (the large deviation function) needs surjectivity of the gradient of a
  strictly convex function onto the open simplex.
- [x] The theorem the notes only claim, `lim N⁻¹ 𝔼 log Z_N = sup_m Φ_RS(m)`: proved in Section 2.3 below (by Guerra's
  interpolation and a finite cover of `[-1, 1]`, not by the Laplace principle).

### Section 2.3 (Guerra's interpolation): done, audit, and open items (2026-12-15)

Done (blueprint `sec:inference-zk:interpolation`, errata `rem:inference-zk:interpolation-gaps`, comparison with Talagrand
`rem:inference-zk:smart-path-comparison` and `rem:sg-tal:rfim-comparison`):
- `GuerraInterpolation.lean`: `rfimInterpolatedPartition` (endpoints `_zero`, `_one`, `_pos`), the `t`-derivative
  `hasDerivAt_inv_mul_log_rfimInterpolatedPartition`, the lower bound
  `inv_mul_sum_log_two_mul_cosh_sub_le_inv_mul_log_rfimPartition` (`β ≥ 0`, every `N ≠ 0`, `m`, `h`), and the
  deterministic upper bound by a finite family of decoupled models, `log_rfimPartition_le` with helpers
  `mean_field_energy_eq`, `exp_rfim_weight_le`.
- `FreeEntropyLimit.lean`: `tendsto_inv_mul_integral_log_rfimPartition` (`N⁻¹ 𝔼 log Z_N → ⨆ m, Φ_RS(m)`, i.i.d. fields,
  `Integrable id μ`, `0 ≤ β`) and `exists_tendsto_inv_mul_integral_log_rfimPartition_eq_iSup_iInf` (`0 < β`: the limit is
  `Φ_RS(m*)`, `m*` solves the mean-field equation, and it equals `⨆ m ⨅ y G` in `EReal`).
- `ConstrainedMagnetization.lean`: `rfimConstrainedPartition` (the notes' indicator version), the exact `t`-derivative
  `-β m²/2`, and the Chernoff half of the Gärtner--Ellis step.
- `ForMathlib/Probability/SampleMeanL1.lean`: `tendsto_integral_abs_inv_mul_sum_sub` (`L¹` law of large numbers for the
  sample mean, from `strong_law_Lp`).

Hypothesis audit (four questions):
- `Integrable id μ`: needed (the Cauchy counterexample of `rem:inference-zk:replica-first-moment`; `log Z_N` and `Φ_RS`
  are otherwise not integrable/finite); the notes' Gaussian fields satisfy it. `0 ≤ β` needed: for `β < 0`, `h = 0`
  the limit is `log 2` but `sup Φ_RS = +∞`. `N ≠ 0` needed (`N⁻¹` junk at `N = 0`).
- Removed in this pass: `Nonempty ι` (a consequence of the covering hypothesis at `s = -1`), any `β > 0` for the real
  limit (only the `EReal` corollary needed it; since 2026-12-15 it holds for `0 ≤ β`). `Measurable f` is gone from the sample-mean lemma.
- Constrained statements keep `hne : ∃ σ, ∑ σ_i = N m` (the constrained sum is empty otherwise); not derived from
  `|m| ≤ 1` and parity because no caller needs it. `exists_spins_sum_eq` would make it `∃ k ≤ N, N m = 2k - N`.
- Not assumed by Lean, assumed by the notes: the constraint `S̄ = m` in the interpolation (the notes' `Z_1 ≡ Z_RFIM` is
  false with the constraint; recorded in the errata remark).

Duplicates found and removed this round: `SKDecoupled.decoupled_partition_function_eq` reproved the Ising product formula;
it now follows from `sum_exp_sum_units_mul_eq_prod` (`GibbsMeasureNested.lean`), itself from the new
`Real.sum_exp_sum_eq_prod_sum` (`ExpSumReplicas.lean`, shared with `sum_exp_sum_sum_eq_prod_prod_sum`);
`abs_rfim_exponent_le` was private in `ReplicatedPartition.lean` and is now public in `SelfAveraging.lean`;
the long `hZ` block of the upper bound became `mean_field_energy_eq` and `exp_rfim_weight_le`.

Still to do (generalizations considered, none has a caller yet):
- [x] *(Done 2026-12-15.)* `tendsto_integral_abs_inv_mul_sum_sub`: drop `Measurable f` (use `hf.1.mk` and an a.e. equality of the coordinate
  marginals) and allow vector-valued `f` in a Banach space `E`; move
  `integral_inv_mul_sum_comp_eval` to `ForMathlib` for an arbitrary measurable space and normed `E`.
- [x] *(Done 2026-12-15: both theorems now assume `0 ≤ β`.)* The `EReal` corollary for `β = 0` (`ν = δ_0`, `m' = 0`, value `log 2`); the hypothesis `0 < β` can be `0 ≤ β`.
- [x] *(Done 2026-12-15.)* Almost sure convergence, and non-identical per-site laws: first item of the review list at the top of this file.
- [ ] *Kept 2026-12-16: no caller.* A convex mean-field interaction `N F(S̄)` (e.g. `p`-spin) instead of `S̄² / 2`, by tangent lines and convex duality
  (the proof only uses `F` convex and the decoupled comparison per cover element).
- [ ] *Kept 2026-12-16: no caller.* Potts/vector spins with a vector order parameter (needs the vector `iSup_iInf` item above).
- [ ] *Kept 2026-12-16: no caller.* The Gärtner--Ellis lower bound for the constrained free entropy (tilted measure, Chebyshev on a window, bad-event
  control by the `L¹` law of large numbers; windows need width at least `2/N`).
- Checks run for this block: module builds of the four new files; full tree build, `checkdecls`, axioms: see the report.
  Blueprint: `print.tex` compiled twice with `xelatex` in a scratch copy (no overfull box or undefined reference from the
  2.3 lines); converter unit tests: one failure remains, `check_nav_js` (`window is not defined` under Node 26.6.0 in
  `book/typstverso/templates/html/book-nav.js`, a file this work did not touch).

## Done

- [x] **Section 1.6 and Appendices 1.B, 1.C (2026-12-15).** Exercise 1.1 lower bound
  (`Nat.exp_mul_binEntropy_lt_succ_mul_choose`, from the Stirling form); Exercise 1.5 (a) heat-bath
  probability (`SpinGlasses.curieWeiss_spin_conditional_prob`, `Real.exp_add_div_exp_add_add_exp_sub`,
  `Real.one_add_tanh_div_two_eq_sigmoid`); spinodal double root
  (`Real.tanh_mul_add_eq_and_mul_one_sub_sq_eq_one_iff`); Lemma 5 for a dominating function
  (`ReweightedMean.lean`); Theorem 5 for any bounded variable and its Curie--Weiss corollary
  (`TanhMeanFieldEstimate.lean`, `CurieWeiss/MeanFieldEstimate.lean`, with `sinh`/`cosh` Lipschitz
  bounds in `LipschitzBounds.lean`); Lemma 6 for any bounded variable
  (`FluctuationDissipation.lean`, from Mathlib's `variance_tilted_mul`). Errata remarks
  `exercises-misprints`, `appendix-phase-misprints`, `appendix-cavity-misprints`. Checks recorded in
  the report of that date.

- Section 1.5: the dual representation of the entropy
  (`Real.binEntropy_eq_iInf_mul_add_log_two_mul_cosh`, including `t = ±1`), `lim N⁻¹ log Z_N =
  sup_m inf_m̂ g` for every real `β`, `h` and any family of finite index types
  (`SpinGlasses.tendsto_inv_card_mul_log_sum_exp_curieWeiss_eq_sSup_iInf`), the stationary points of
  `g` and its values `φ` and `φ̃`, and `C(N, j)` as a Fourier integral
  (`choose_mul_two_pi_eq_integral_cos_pow_mul_cos`), with blueprint section and two errata remarks.
  All new theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
- Duplicate removed: `integral_log_two_cosh_sqrt_eq` (Perceptron) re-proved the middle step of
  `perceptronRSFunctional_eq_log_two_add` and its integrability block; both now follow from the
  general `MeasureTheory.integral_log_two_mul_cosh` (any probability measure), and the lemma moved
  to the earlier file under the same name.
- Section 1.4: the one-added-spin identities (moved to the model-free `Gibbs/CavityIdentity.lean`),
  (1.18), the exact `⟨S₀⟩` and `Z_{N+1}/Z_N`, a law of large numbers for functions of the
  magnetization, `log (Z_{N+1}/Z_N) → Φ` for all real `β`, `h` (coexistence included),
  `⟨S₀⟩ → m*` under a unique maximizer, the Cesàro step, blueprint section and four errata.
  All new theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
- Section 1.4, kept as is: `Fin N` (a ratio `Z_{N+1}/Z_N` is a statement about a sequence);
  `max φ̃ = max φ` needs `β ≥ 0`. Appendix 1.C is not formalized: its conclusions are proved by
  the route above.
- Section 1.3: log-likelihood lemmas, Theorem 4 and Lemmas 3 and 4, the variational formula, the
  mean-field bounds, the Curie--Weiss ansatz with the corrected (1.17), blueprint section, errata.
  All new theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
- Duplicates removed: the two Jensen reruns now use `ProbabilityTheory.mul_integral_le_cgf`; the
  one-spin Gibbs principle in `BinaryEntropyTanh.lean` now comes from Theorem 4; the exponential
  bounds are `MeasureTheory.integral_exp_mem_Icc_of_ae_abs_le`; one `have hexp` became a lemma.
- Audit of Gärtner--Ellis, Laplace, Varadhan, Legendre and Curie--Weiss statements against the
  notes. Removed redundant hypotheses: the general Laplace forms no longer assume the maximum,
  continuity at `x₀` or `x₀` in the support; `convex_envelope_real_spec` no longer assumes a lower
  bound (it follows from boundedness at slope `0`).
- `lake build` was broken at `d1bd7ce1` in `Assignment/EmpiricalConcentration.lean` (wrong argument
  name and two unfinished goals). Repaired; no statement changed.

## Kept as is, and why

- Section 1.5: `iInf_curieWeiss_action_eq` keeps `|m| ≤ 1`. Outside it the infimum is `-∞`, and
  Lean's real `⨅` of an unbounded-below family is `0`, so the statement would be false. The theorem
  is already stated for all real `β` and `h`, and for families of finite index types instead of
  `Fin N`. The complex contour argument is not formalized (open item above).
- `tendsto_inv_mul_log_sum_exp_sq_add` keeps its grid-point proof. The mean-field bound would give a
  second lower bound, but `tendsto_inv_mul_log_of_le_of_le_sqrt_mul` would lose its only caller, and
  the per-fibre Stirling bound is still needed for the large deviation statements.
- The Curie--Weiss uniqueness lemmas keep `0 ≤ β`: the notes assume it, and dropping it needs a new
  version of `tanh_mul_add_eq_of_isMaxOn`.
- The real-line Gärtner--Ellis lower bounds keep probability laws, as in the notes. The dual-space
  versions already cover finite nonzero measures.
- The extended-real Gärtner--Ellis theorem assumes convexity and lower semicontinuity of the
  cumulant; it goes beyond the notes and the blueprint says so.

## Chapter 2 exercises (2.1--2.3): done, duplicates, and open items

Done (Lean, no `sorry`):

- Exercise 2.1 items 1--3 (Theorem 8, Efron--Stein by the independent-copy form, and the
  Lindeberg hybrid proof):
  `integral_sq_sub_integral_le_half_sum_integral_update` (`EfronStein.lean`). Item 4 (Rademacher
  bound): `variance_comp_sum_pi_bernoulli_le` (`EfronSteinBernoulliSum.lean`). The literal
  Lindeberg replacement proof (hybrid samples, swap equivalences, `|uv| ≤ (u²+v²)/2`) is
  `variance_le_half_sum_integral_sq_sub` (`EfronSteinLindeberg.lean`); the coordinatewise
  `integral_sq_sub_integral_le_half_sum_integral_update` stays the one used downstream, because it
  needs no product of two sample spaces.
- Exercise 2.2 (1): `rfimPartition_snoc_eq_sum`, `rfimPartition_snoc_eq`,
  `log_rfimPartition_snoc_eq` (the log form is `log_sum_exp_fin_snoc_cavity`, the same core as
  Talagrand's Eq. (1.176) / `log_sum_exp_sk_cavity_snoc`) and the pointwise `2 β / (N + 1)` error
  `abs_log_rfimPartition_snoc_sub_le`. (2): `integral_tilted_variance_le` (any finite measure and
  exponential family), `integral_gibbs_variance_le` (counting measure) and
  `integral_gibbs_variance_magnetization_le`. (4)+(5): `tendsto_inv_mul_integral_log_rfimPartition_add`.
- Exercise 2.3 (3): `StateEvolution.lean` (`ae_tendsto_iterate_inv_mul_sum` and the sign and tanh
  corollaries, `exists_tendsto_iterate_integral_comp_add`).

Duplicates found and what was done:

- `ae_tendsto_inv_mul_sum_infinitePi` (my first draft) duplicated `ae_tendsto_mean_infinitePi` in
  `StrongLawMixture.lean`: removed, the repo lemma is used.
- `hasDerivAt_sum_exp_mul_div_sum_exp_add_mul` (finite sums) was the counting-measure case of
  `hasDerivAt_integral_tilted_of_bounded` (`BoundedTilted.lean`): removed;
  `hasDerivAt_integral_tilted_add_mul` now states it for any finite measure, and
  `integral_gibbs_variance_le` is derived from `integral_tilted_variance_le` with `Measure.count`.
- The inline `hf` in `integral_sq_sub_integral_le_sum_update` is now `measurable_update_const`.

Status of the generalization and duplicate list for Chapter 2 (2026-12-15, after a second pass):

1. `SampleMeanL1`: done earlier. The statement is already for Banach-valued `f`, needs only
   `Integrable f μ`, and the identically-distributed step is now the shared
   `identDistrib_comp_eval_infinitePi` (`IidCoordinates.lean`), also used by
   `GaussianPoincareRademacher.lean` (the other call site of the pattern in the repo that builds
   `IdentDistrib` for coordinates of `infinitePi`).
2. `integral_prod_sq_sub_eq_two_mul_variance` and `variance_eq_integral_pi_two` are *not*
   duplicates: the first is `E (g - g')² = 2 Var g`, the second is `Var X = E (X(σ₀)² - X(σ₀)X(σ₁))`
   on `Fin 2 → β`. The first is already the one used by `integral_sq_sub_integral_update_eq`; the
   second is used only in the vector-spin Gibbs variance and has no use for the first. Kept.
3. `variance_comp_sum_pi_bernoulli_le`: not generalized (no caller needs vector-valued `f`, since
   `Var` is real valued, or another spin alphabet; the two-point law is the whole content).
4. `exists_integral_extAvg_overlap_sq_le_of_abs_deriv_le` (Talagrand) and
   `exists_const_integral_spinGibbs_overlap_sub_pow_le` (Hopfield) do not follow from
   `integral_tilted_variance_le`: they bound a *Gibbs average at one parameter* (`ν(R₁₂ - q)² ≤ K/N`,
   moments of order `2k`) by interpolation and convexity, whereas `integral_tilted_variance_le`
   bounds a variance *integrated over the field*. The disorder-averaged
   `integral_integral_sub_integral_sq_pi_count_tilted_le` is already a one-line corollary of the
   shared `integral_sub_integral_sq_le_integral_sub_const_sq` (`Moments/Variance.lean`). Kept.
5. `Fin.snoc` rewriting: the shared core is `log_sum_exp_fin_snoc_cavity`; the per-model sum
   rewrites (RFIM, SK, diluted SK) differ in the energy and are not mergeable without a typeclass
   for the model energy, which has no second user beyond these three. Kept.
6. State evolution: dropping the monotone hypothesis needs a different argument (new mathematics);
   non-identically distributed fields and the joint limit are not in the notes. Kept.
7. `|S̄| ≤ 1` inline copies: replaced by `SpinGlasses.abs_sum_units_div_le_one`
   (`SpinGlasses/Basic.lean`) in `OneAddedSpin`, `PlugInMagnetization` and
   `abs_sum_units_cast_le` in `MagnetizationConcentration`, and the two copies in
   `Talagrand/Hopfield/CurieWeiss/MeanFieldEstimate.lean` (found in a later search).
   - DONE (2026-12-22): exponential deviation bound, `measureReal_abs_rfim_free_entropy_sub_integral_ge_le`
     (constant 4 instead of the sharp 2; no sharp Gaussian Lipschitz concentration in the repository).
   - DONE (2026-12-22): Exercise 1.5 (II) one-step drift, `abs_mul_glauber_drift_sub_le`. The ODE itself is
     left out (needs concentration of the magnetization; false as stated from m = 0 when beta > 1).
   - DONE (2026-12-22): Exercise 3.1 almost surely, using Tau Ceti's rank and McDiarmid bounds.
     See the Chapter 3 status below.
   - DONE (2026-12-22): errata counterexamples and the infinite-entropy example
     (`ForMathlib/Analysis/{BertrandSeries,LaplaceObservableCounterexamples}.lean`).
   - DONE (2026-12-22): Exercise 1.6 (a), (b) (`CurieWeiss/PottsMeanField.lean`), from the general mean field
     equations `InformationTheory.eq_tilted_of_forall_meanField_update_le`. To do: derive the Curie--Weiss and
     random field mean field fixed point equations from the same theorem if a caller appears.
   - DONE (2026-12-22): Appendix 1.B Landau expansion and critical slowing down
     (`ForMathlib/Analysis/SpecialFunctions/TanhCritical.lean`). Chapter 1 has no open planned gap.
8. Done: `Gibbs.abs_log_integral_exp_sub_le` and `abs_log_integral_exp_sub_le_sqrt_variance` are
   stated for any probability measure, with only `Measurable (g ∘ t)` (no measurability of `g`);
   the finite-vector lemmas `abs_log_sum_mul_exp_sub_le(_sqrt)` are now corollaries through
   `Measure.count.withDensity`. The duplicate `Gibbs.abs_sum_mul_le` was removed in favour of
   `Weights.abs_sum_mul_le` (same statement over any ordered commutative ring).
8b. Duplicate search after merging the remote branch (2026-12-15): the remote files
   `CountWithDensity.lean` (`MeasureTheory.integral_count_withDensity_ofReal`, countable,
   Banach-valued) and my finite-type integral formula were the same statement; mine is now a
   three-line private specialization of the remote lemma (`PlugInLogMeanExp.lean`). Checked and
   not duplicates: `LogSumExpSlope.lean` (slope bounds of `log ∑ exp (a H)`) against
   `LogSumExpDeriv.lean` (derivative in the tilt); `Weights.abs_sum_mul_le` was already the single
   copy of the bounded-average lemma. Open generalization: the private
   `isProbabilityMeasure_count_withDensity_ofReal` holds for any countable type with a summable
   weight family, no caller needs it.
9. Hypothesis audit. Kept: `Measurable φ` in the independent-copy Efron--Stein (needed for the
   Fubini step); `0 < β` and `N ≠ 0` in the magnetization bound (`K = β N` degenerates otherwise);
   `NullSingletonClass μ` for the sign map (an atom at `0` breaks continuity of the population
   map); `0 ≤ β` in the external-field limit (the sup over `m` of a concave function needs it); `0 < β`
   in `integral_abs_freeEntropyIncrement_sub_plugIn_le` (`2 / (β N)`). Removed: the order
   `B₁ ≤ B₂` in the field-variance bound; upper bound `d ≤ D` is the only condition on the base
   energy; `Measurable f` in `variance_comp_sum_rademacher_le` (the domain is finite).

Exercise 2.1 item 5, done (`GaussianPoincareRademacher.lean`):
`variance_gaussianReal_le_integral_sq_deriv` (`f` differentiable, `f'` bounded and Lipschitz, so
`f` may grow linearly) from `variance_comp_sum_rademacher_le` (Efron--Stein for the first `m + 1` signs of
an i.i.d. sequence on `ℕ → ℤˣ`), a mean value estimate `abs_sq_slope_sub_sq_deriv_le`, and
Mathlib's central limit theorem for bounded `f`
(`variance_gaussianReal_le_integral_sq_deriv_of_bounded`); the general case truncates with
`R arctan (f / R)` (`hasDerivAt_mul_arctan_div`, `lipschitzWith_deriv_mul_arctan_div`,
`tendsto_mul_arctan_div`) and lets `R → ∞` by dominated convergence. The direct general proof
(`GaussianPoincare.lean`, every locally Lipschitz `f`) is kept as the main route; the CLT route
is the literal proof of the notes.

Exercise 2.2 (3), done (`PlugInLogMeanExp.lean`, `PlugInMagnetization.lean`,
`PlugInFreeEntropy.lean`, `IntervalIntegralBound.lean`): `Gibbs.abs_log_sum_mul_exp_sub_le_sqrt`
(for any finite probability vector, `|log ⟨e^{g(t)}⟩ - g(⟨t⟩)| ≤ L e^{2 L K} √Var t`),
`abs_log_rfim_cavity_sub_le`, `abs_freeEntropyIncrement_sub_plugIn_le` (one law),
`integral_abs_freeEntropyIncrement_sub_plugIn_le` and
`tendsto_integral_abs_freeEntropyIncrement_sub_plugIn` (`L¹([B₁,B₂])` convergence). The
notes' ``almost everywhere in `B`'' is only obtained along a subsequence (convergence in measure);
recorded in the blueprint remark. The generic Fubini step is
`intervalIntegral_integral_le_of_forall_le` (any probability space, bounded jointly measurable).
Duplicates noticed: `|S̄| ≤ 1` is re-proved inline in `OneAddedSpin` and
`MagnetizationConcentration` (`sum_spins_div_card_mem_Icc` in `Basic.lean` already covers it); the
new `abs_sum_units_div_le_one` is its `Fin N` form and should replace those copies (they sit
earlier in the import order, so the lemma would move to `SpinGlasses/Basic.lean`).

Open exercise items:

- 2.3 (1) explanation and (2) code are not formalizable; the blueprint says so.

## Chapter 3, Section 3.1 (The Stieltjes transform): done, duplicates, and open items

Done (Lean, no `sorry`; blueprint subsection 3.1 with `rem:inference-zk:stieltjes-comparison` and
the errata remark `rem:inference-zk:stieltjes-errata`):

- `StieltjesInversion.lean` (`ForMathlib/MeasureTheory/Measure`): `im_resolventTransform` (the
  imaginary part of Mathlib's `resolventTransform` is the Cauchy smoothing `π ∫ cauchyPDFReal l ε x dν`),
  `tendsto_integral_mul_integral_cauchyPDFReal` and `tendsto_integral_mul_im_resolventTransform`
  (weak inversion `ν = π⁻¹ lim Im S ν (· + i ε)` for any finite measure and bounded continuous test
  function), `tendsto_integral_mul_neg_im_inv` (Sokhotsky's formula).
- `StieltjesTransform.lean` (`ForMathlib/LinearAlgebra/Matrix`): `det_sub_smul_one_eq_prod`
  (`det (A - z) = ∏ (λᵢ - z)`), `resolventTransform_eigenvalues`
  (`S_A (z) = N⁻¹ ∑ (λᵢ - z)⁻¹`), `resolventTransform_eigenvalues_eq_neg_logDeriv`
  (`S_A (z) = -N⁻¹ ∂_z log det (A - z)`), and the matrix inversion formula.

Duplicates found and what was done:

- My first draft defined `spectralMeasure`, identical to `MeasureTheory.empiricalMeasure`
  (`Measure/Empirical.lean`); removed, the matrix results are stated for
  `empiricalMeasure hA.eigenvalues` and reuse `integral_empiricalMeasure` and the probability
  instance.
- The Stieltjes transform is Mathlib's `resolventTransform` (Mathlib has `hasDerivAt_resolventTransform`
  and analyticity off the support), and the kernel is `cauchyPDFReal`; no new definition was added.
- Mathlib's approximate identity theorems (`tendsto_integral_comp_smul_smul_of_integrable`,
  `PeakFunction.lean`) need an integrable `g`, so `tendsto_integral_mul_cauchyPDFReal` (bounded
  continuous `f`) was proved directly.

Status of the Section 3.1 list (2026-12-15, after a second pass; none of these has a caller in
Sections 1--3.1, and they belong to Sections 3.2--3.3):

1. Done: the approximate identity is now `tendsto_integral_comp_add_mul_mul` (any integrable kernel
   of integral one, bounded continuous test function, filter `𝓝 0`) and the rescaling is
   `integral_mul_inv_mul_comp_div`; the Cauchy lemmas `integral_mul_cauchyPDFReal` and
   `tendsto_integral_mul_cauchyPDFReal` are their instances. (Kept as separate names because the
   blueprint and the Stieltjes inversion theorem use them.) Upstream candidate to Mathlib's
   `PeakFunction.lean`.
2. Done for real symmetric matrices at a complex shift: `det_map_ofReal_sub_smul_one_eq_prod`
   (through the characteristic polynomial). The `RCLike 𝕜` version needs no new idea (`charpoly_eq`
   holds for any `RCLike 𝕜`) and has no caller. `S_A(z) = N⁻¹ tr (A - z)⁻¹` was done earlier.
3. Done. Complex (and Banach-space valued) test functions: the whole chain from
   `tendsto_integral_comp_add_mul_mul` to `tendsto_integral_mul_im_resolventTransform`, Sokhotsky and
   the matrix corollary is now stated for `f : ℝ → E` with `E` a complete real normed space, the
   kernel acting by scalar multiplication (names kept). Pointwise inversion at continuity points:
   `tendsto_integral_mul_cauchyPDFReal_of_integrable` (from Mathlib's
   `tendsto_integral_comp_smul_smul_of_integrable'`) and
   `tendsto_im_resolventTransform_withDensity` (`π⁻¹ Im S ν (x₀ + i ε) → g x₀` for `ν = g dx`,
   `g ≥ 0` integrable, continuous at `x₀`). Lebesgue points (almost every `x₀`) are outside the
   source: Section 3.1 of the notes states Sokhotsky's formula "in the sense of distributions" and
   the density as `ν_A(λ) = π⁻¹ lim Im S_A(λ + i ε)` for a finite matrix, which is the weak form
   (done); Section 3.2.3 inverts the Stieltjes transform of the semicircle law, whose density is
   continuous, so the continuity-point form is what is needed. The a.e. form needs a layer-cake
   Fubini for the Poisson kernel plus Mathlib's Lebesgue differentiation theorem (about two hundred
   lines, no caller); it is the one remaining optional strengthening.
4. Done: `tendsto_integral_comp_add_mul_mul` and `tendsto_integral_mul_cauchyPDFReal` hold along any
   countably generated filter for the centre `x` and the width `ε` together, so the smoothing
   converges jointly in `(x, ε) → (x₀, 0)` (take `𝓝 x₀ ×ˢ 𝓝 0`); locally uniform convergence for
   uniformly continuous `f` follows from this by the standard argument (no caller yet, so not
   formalized).
5. Hypothesis audit. Kept: `Nonempty n` in the matrix inversion (the empirical measure of an empty
   family is zero, so the limit is `0` and the statement is trivial, but the probability instance
   needs it); `hz : z ∉ spectrum` in the `logDeriv` form (otherwise both sides are `0` by Lean's
   convention and the equality fails); `ε ≠ 0` in the weak limit (for `ε = 0` the kernel is `0`).
   Removed: `hε` in `cauchyPDFReal_eq_scale` (true for `ε = 0`).

## Chapter 3, Section 3.2 (Replica computation for the Wigner matrix): done, duplicates, open items

Done (Lean, no `sorry`; blueprint subsection 3.2 with the comparison remark
`rem:inference-zk:replica-wigner-comparison` and the errata remarks
`rem:inference-zk:replica-formal`, `rem:inference-zk:wigner-root-choice`,
`rem:inference-zk:wigner-converse`). No thin definitions were introduced (the density, the
potential `Φ`, the functional `log q̂ - q q̂ - λ q - q²/2`, the root and the resolvent are written
explicitly in the statements), and every model-independent lemma lives in `ForMathlib`.

- `ForMathlib/Analysis/SpecialFunctions/GaussianIntegralPosDef.lean`: footnote 2,
  `integral_exp_neg_half_dotProduct_mulVec_of_posDef` (`∫ e^{-½ zᵀAz} = √((2π)^n / det A)`) and the
  normalized form `… / √(2π)^n = (√det A)⁻¹`. **Moved out of**
  `Optimization/Renormalization/Action.lean` (where it was a private lemma with eight private
  helpers: `map_toEuclideanCLM_volume`, `integral_comp_toEuclideanCLM`, `normSq_toEuclideanCLM`,
  `normSq_sqrt_inv`, `det_sqrt_sq`, `sqrt_two_pi_pow_div_det_eq`, …); `Action.lean` now imports it, restated
  without `quadraticAction`.
- `GaussianPiIntegral.lean`: `∫ x : ι → ℝ, e^{-(q/2)∑ xₐ²} / √(2π)^{card ι} = q^{-card ι / 2}` and
  its logarithm, for any finite `ι` (the first draft was for `Fin n`).
- `IntegralSqrtSubSq.lean`: the half-disc area `∫ √(r² - x²) = π r²/2` for every `r > 0` (first draft:
  `r = 2` only); `Semicircle.lean` is the case `r = 2` plus `IsProbabilityMeasure`.
- `ComplexSqrtBoundary.lean`: continuity of `z ↦ z ^ (1/2)` on the closed upper half plane;
  `ofReal_cpow_inv_two_of_nonneg/neg`. `ReciprocalQuadratic.lean`: the roots of `q² + b q + 1`.
- `DiagonalSums.lean` (over a commutative semiring, not only `ℝ`), `SymmetrizedQuadraticForm.lean`
  (over a commutative ring): the replica bookkeeping.
- `SpinGlasses/WignerMatrix/`: `GOEReplicaAverage` (the exact disorder average, in the repository's
  iterated Gaussian-matrix convention `Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1`,
  via `measurePreserving_curry_symm`), `ReplicaSymmetricGOE` (ansatz, saddle point equations,
  envelope theorem for any differentiable branch), `SemicircleResolvent` (closed form,
  boundary values at every real `λ` including `±2`), `SemicircleLaw` (the last two are now in
  `ForMathlib`).

Duplicate search (Octo, scope `repo:anhhuyalex/LML`, 2026-12-16): the positive-definite Gaussian
integral already existed privately in `Action.lean` (moved, see above); `GaussianFourier.integral_rexp_neg_mul_sq_norm`
(Mathlib) is the isotropic case on a Euclidean space; `hasDerivWithinAt_saddle_envelope`
(`SaddleEnvelope.lean`) is a min-max envelope theorem with only continuity of the maximizers, which
does not give the stationary-point chain rule used here; `map_gaussianMatrix_transpose`
(`DoubleDescent/RandomMatrixFoundations.lean`) fixes the iterated convention followed here, and
`Complex.sqrt` in Mathlib is the order-theoretic root of a nonnegative complex number, not the
principal branch. No semicircle, Stieltjes-closed-form, GOE or replica-symmetric statement existed.

Generalizations done: `Fin n → ι`, `ℝ → CommRing` for the Gram identities and the symmetrized
quadratic form, `ℝ → CommSemiring` for the diagonal sums, arbitrary radius for the half disc,
arbitrary differentiable branch `q` for the envelope theorem, iterated Gaussian matrices.

Open (to do), with reasons:

1. Done (G7): `hasFDerivAt_sub_bilinear_of_stationary`; the one-variable spherical envelope is a
   case of it.
2. Done (G5): `integral_exp_neg_half_dotProduct_mulVec_add_dotProduct_of_posDef`.
3. Done 2026-12-16: the resolvent transform of the semicircle law (since 2026-12-24 from Tau Ceti’s `semicircleReal`) and the Stieltjes continuity theorem
   give `tendsto_integral_norm_integral_eigenvalues_sub_semicircle`.
4. The `n → 0` limit and the saddle point evaluation (`rem:inference-zk:replica-formal`) are not
   rigorous in the notes and are not formalized.
5. Hypothesis audit. Kept: `N ≠ 0` in the Wigner scaling (for `N = 0` the scale `1/√0` is `0`; the
   statement is then still true but the corollary form divides by `N`); `0 < q` in the Gaussian
   integrals (for `q ≤ 0` the integral diverges, and Lean returns `0`). Removed: `0 < r` for the
   half disc (G9), `DecidableEq` from the diagonal sums. The stationarity equivalence now assumes
   `q̂ ≠ 0` (see the audit at the end of this file).

Traps found: `π` without `open scoped Real` is silently an auto-bound implicit variable in a
`module` file (the statement then elaborates and later goals show `π x : ℝ`); `lake exe checkdecls`
and `check_blueprint_decls.py` read the built root library, so new modules must be built through
`lake build LeanMachineLearning` before they can be checked.

## Chapter 3, Section 3.3 (cavity method for the Wigner matrix): plan

Source: notes lines 1839-1880. Two steps of the notes are heuristic: (i) the off-diagonal
resolvent entries are assumed `O(N^{-1/2})`, so that
`∑_{k,l} a_k a_l (R_N)_{kl} ≈ N⁻¹ Tr R_N`; (ii) the denominator `λ - A_{N+1,N+1} - ∑ a_k a_l R_kl`
is replaced by its mean inside `1/(·)`, that is `E[1/X] ≈ 1/E[X]`.

**Key observation: both heuristics are one quantitative statement, with no assumption on
`R_N`.** Take `Im z = η > 0`, so everything is bounded by `1/η`:

1. *Deterministic resolvent bounds* (ForMathlib, Hermitian `A` over `ℂ`, `R = (z - A)⁻¹`):
   `z - A` is invertible; Ward identity `Im R = -η R R^*`; hence `|R_kk| ≤ 1/η`,
   `∑_{kl} |R_kl|² = -Im Tr R / η ≤ N/η²`; `Im (v^* R v) = -η ‖R v‖² ≤ 0`; `Im Tr R ≤ 0`.
   No spectral theorem is used.
2. *Exact Schur identity* (ForMathlib, block `ι ⊕ Unit`): the last diagonal entry of `M⁻¹` is
   `(d - c ⬝ᵥ A⁻¹ *ᵥ b)⁻¹` (`Matrix.invOf_fromBlocks₂₂_eq` / `det_fromBlocks₁₁`) and
   `det M_{N+1} / det M_N` equals the same Schur complement (the notes' cofactor formula).
3. *Off-diagonal step, made rigorous.* For independent centred `a_k` with variance `σ²`
   (Gaussian case: `NTK.integral_quadForm_sq_stdGaussian`, split into real and imaginary parts):
   `E |a^* R a - σ² Tr R|² ≤ 2 σ⁴ ‖R‖_F²`, and `‖R‖_F² ≤ N/η²` from item 1. With `σ² = 1/N`
   this is `O(1/(N η²))`. So the off-diagonal entries are not assumed small: they only enter
   through `‖R‖_F`, and the bound shows the cross terms contribute `O(N^{-1/2})` to the
   denominator. The notes' `O(N^{-1/2})` claim becomes a consequence, not a hypothesis.
4. *`E[1/x] ≈ 1/E[x]`, quantitative* (ForMathlib, any normed field): if `‖X‖ ≥ η` and `‖m‖ ≥ η`
   then `‖1/X - 1/m‖ ≤ ‖X - m‖/η²`, hence `E‖1/X - 1/m‖ ≤ (E‖X-m‖²)^{1/2}/η²`. Here
   `Im X ≥ η` and `Im m ≥ η` come from item 1. Combined with item 3:
   `E |(R_{N+1})_{N+1,N+1} - 1/(z - N⁻¹ Tr R_N)| ≤ C/(η² √N)`.
5. *Fixed point iteration* `s ↦ -1/(z+s)` (deterministic): for real `λ<-2` monotone convergence
   from `0` to the Stieltjes root; for `Im z>0` the Möbius map has fixed points `p, 1/p` with
   multiplier `p²`, `|p|<1`, giving explicit geometric convergence `u_{N+1} = p² u_N` in the
   coordinate `u = (s-p)/(s-1/p)`; stability under additive errors `ε_N → 0`.
6. *Reuse of the replica result:* the fixed-point equation is `q² + z q + 1 = 0`, the same as
   `sq_add_mul_add_one_eq_zero_iff` and `sq_add_mul_add_one_eq_zero_of_cpow`.

Not formalized (recorded as errata/open): self-averaging of `N⁻¹ Tr R_N` around its mean
(Gaussian Poincaré on the entries gives `O(1/N²)` variance; needs the entry derivative of the
resolvent), exchangeability `E R_{N+1,N+1} = E (N+1)⁻¹ Tr R_{N+1}`, and the `N/(N+1)` rescaling
of the variance between `A_N` and the top-left block of `A_{N+1}` (ignored in the notes; it
tends to `1`).

### 3.3 duplicates and generalizations found (to do list; status in the next two subsections)

- `NTK.integral_quadForm_sq_stdGaussian` (`Optimization/NTK/Initialization/GaussianQuadraticVariance.lean`)
  is the model-independent second moment of a Gaussian quadratic form. The cavity step needs it
  for `a ~ 𝒩(0, σ² I)` and complex `R`. TODO: move it (and `integral_coord_four`) to
  `ForMathlib/Probability/Moments/`, generalize to variance `σ²`, and derive the complex case
  from real and imaginary parts. Then NTK imports it from ForMathlib.
- `NTK.integral_traceForm_gaussianInit` and `ProbabilityTheory.integral_inner_apply_self_eq_trace`
  (`ForMathlib/Probability/Moments/Covariance.lean`) are both `E[xᵀBx] = tr(BΓ)`. TODO: derive
  the NTK statement from the coordinate-free one.
- `MeasureTheory.integral_abs_div_sub_div_add_le` (`SmallDenominator.lean`) and
  `ProbabilityTheory.integral_sq_inv_one_add_sub_le` (`RandomWeightedSum.lean`) are real-valued
  `E[1/X]` versus `1/E[X]` estimates. The pointwise inequality is Mathlib's `dist_inv_inv₀`
  (`dist z⁻¹ w⁻¹ = dist z w / (‖z‖ ‖w‖)`), so the cavity step only needs its integrated form
  for normed fields: `E‖X⁻¹ - m⁻¹‖ ≤ η⁻² E‖X - m‖` when `‖X‖, ‖m‖ ≥ η`. TODO: check whether the two
  real-valued statements can reuse it.
- Resolvent convention: `StieltjesTransform.lean` uses `(A - z)⁻¹` (so `S_A = N⁻¹ tr (A - z)⁻¹`)
  while the notes use `(z - A)⁻¹`. `ResolventBounds.lean` follows the file convention; the
  sign flip is recorded in the blueprint comparison remark, not as a second definition.

### 3.3 generalizations done, and kept as they are

Done:
- Resolvent bounds are derived from `LinearMap.IsSymmetric.abs_im_mul_norm_le_norm_sub_smul`
  (`ForMathlib/Analysis/InnerProductSpace/SymmetricResolvent.lean`): `|Im z| ‖x‖ ≤ ‖T x - z x‖`
  on any complex inner product space, no completeness or boundedness.
- The quadratic-form variance holds for independent, not necessarily identically distributed,
  coordinates and any `κ ≥ 0` with `E y⁴ ≤ 3 + κ` (no Gaussianity). Searched Octo and `rg`:
  only the Gaussian special case `NTK.integral_quadForm_sq_stdGaussian` existed.

Kept, with the reason:
- `SymmetricResolvent` is not stated for unbounded symmetric operators on a domain
  (`LinearPMap`): no caller.
- `BorderedInverse` uses a one-element index type and a field: the general block case is
  Mathlib's `Matrix.invOf_fromBlocks₁₁_eq`; over a commutative ring there is no caller.
- The variance identity is for real coefficients; complex coefficients are split into real and
  imaginary parts at the call site (one caller).

Also done: `NTK.integral_quadForm_sq_stdGaussian` and `NTK.integral_coord_four` are now derived
from the independent-coordinates identity (`ProbabilityTheory.map_pi_eq_stdGaussian`), so NTK no
longer imports `Renormalization/Quartic.lean` for the four-point function.

## Chapter 3, Section 3.3: done (2026-12-16)

Lean, all without `sorry`:
- `ForMathlib/Analysis/InnerProductSpace/SymmetricResolvent.lean` (`|Im z| ‖x‖ ≤ ‖Tx - zx‖`).
- `ForMathlib/LinearAlgebra/Matrix/ResolventBounds.lean` (Ward identity, `1/η` and `N/η²` bounds).
- `ForMathlib/LinearAlgebra/Matrix/BorderedInverse.lean` (corner entry = Schur complement inverse,
  cofactor formula).
- `ForMathlib/Probability/Moments/IndependentSum/QuadraticFormVariance.lean` (four-point function, variance).
- `ForMathlib/MeasureTheory/Integral/InvSubInv.lean` (`E‖X⁻¹-Y⁻¹‖ ≤ η⁻² E‖X-Y‖`).
- `ForMathlib/Analysis/Normed/ReciprocalIteration.lean` (recursion `s ↦ -(z+s)⁻¹`).
- `ForMathlib/Probability/RandomMatrix/CavityResolvent.lean` (the cavity estimate and its `σ² = 1/N` form).

Blueprint: subsection "3.3 The cavity method" and two errata remarks.

Stability under vanishing errors is also done (`ForMathlib/Topology/PseudoOrbit.lean` for a
general pseudometric space, `Complex.tendsto_of_tendsto_add_neg_inv_add` for the recursion), with
the pointwise form `Complex.norm_sub_le_mul_norm_add_neg_inv_add`.

### Convergence of the Stieltjes transform (closes the three open items)

`ForMathlib/Probability/RandomMatrix/SemicircleConvergence.lean`, blueprint
`thm:inference-zk:wigner-resolvent-convergence`: independent entries indexed by `Sym2 ι`, no
common law, off the diagonal mean `0`, variance `1`, fourth moment `≤ 3 + κ`, diagonal second
moment `≤ τ`. For every row `E|R_kk - (-z - σ² tr R)⁻¹|` is bounded explicitly; at `σ² = 1/N`,
`E|S_N - p| ≤ C_p η⁻² (√(τ/N) + (√((2+κ)/N) + 1/N)/η)`, hence `→ 0`.

The route differs from the notes' recursion: the Schur identity is applied to every row of one
matrix. So the three links listed as open are not needed: (i) self-averaging is a consequence
(`p` is not random), (ii) exchangeability is replaced by the average over the rows, (iii) there is
only one size. New model-independent ingredients:
- `ForMathlib/LinearAlgebra/Matrix/BorderedResolvent.lean` (`|tr (B-z)⁻¹ - tr (A-z)⁻¹| ≤ 1/η`;
  the corner formula moved here from `CavityMethod.lean`);
- `Matrix.inv_fromBlocks_replicate`, `Matrix.trace_inv_fromBlocks_replicate`;
- `ProbabilityTheory.integral_norm_sq_quadForm_sub_trace_le_pi` (complex coefficients; two
  callers, so the split into real and imaginary parts moved out of `CavityMethod.lean`);
- `MeasureTheory.measurePreserving_pi_comp_prod_compl` (split a product measure along an
  injection of the index);
- `Matrix.measurable_nonsing_inv` (moved from `NTK.measurable_matrix_nonsing_inv`, real
  matrices only, and generalized to second-countable topological fields; callers migrated);
- `Matrix.IsHermitian.le_im_add_ofReal_mul_trace_inv`.

Duplicates found on the way: `measurePreserving_pi_comp_injective` (`Constructions/Pi.lean`) was a
second proof of `Measure.map_pi_comp_injective` and is now derived from it;
`measurePreserving_pi_comp_injective_of_ne` (`PiCompInjective.lean`) is the heterogeneous version.

Hypothesis audit. Kept: `E y⁴ ≤ 3 + κ` off the diagonal (the variance identity; a truncation
argument would be needed to drop it); a bounded second moment on the diagonal (no mean
assumption); `Nonempty ι` for the normalised trace (`N⁻¹` with `N = 0`); `σ ≥ 0` is not assumed
in the row estimate (it appears as `|σ|`). The variance hypothesis `Var = 1` off the diagonal
is now a variance profile (`ResolventRow.lean`, used for Wishart matrices).

Open, not required by Section 3.3:
- (done 2026-12-16, `StieltjesContinuity.lean`) weak convergence of the empirical spectral measures;
- complex Hermitian Wigner matrices need the variance of a sesquilinear form in complex
  coordinates;
- the two real-valued `E[1/X]` estimates were checked against `integral_norm_inv_sub_inv_le` and
  left alone: `SmallDenominator` has denominators that are not bounded below, and
  `RandomWeightedSum` bounds a mean *square* difference, a different estimate.

Also done: `NTK.integral_traceForm_gaussianInit` is now an instance of
`ProbabilityTheory.integral_quadForm_eq_trace_pi` (mean of a quadratic form in independent
coordinates; it replaces an inline proof in `integral_quadForm_sq_stdGaussian` too).

## Chapter 3, Section 3.4 (Exercise 3.1, Wishart matrices): done (2026-12-16)

Lean, without `sorry`; blueprint subsection 3.4 and `rem:inference-zk:wishart-comparison`.

- `ForMathlib/Probability/Distributions/MarchenkoPastur.lean`: since 2026-12-23 the law is Tau
  Ceti's `TauCeti.Probability.marchenkoPastur`. LML keeps what Tau Ceti lacks: the Stieltjes
  transform, the value at `λ < 0` of item 1, inversion at every `x ≠ 0`, and stability of the
  self-consistent equation.
- `ForMathlib/Probability/RandomMatrix/ResolventRow.lean`: the row estimate for a variance profile.
  Wigner is the constant profile, Wishart the block profile of the linearization.
- `ForMathlib/Probability/RandomMatrix/MarchenkoPasturConvergence.lean`: universality (independent
  entries, fourth moment `≤ 3 + κ`, no common law) and weak convergence in mean.
- `ForMathlib/Probability/RandomMatrix/MarchenkoPasturAlmostSure.lean` (2026-12-22):
  `ae_tendsto_empiricalFiniteMeasure_marchenkoPastur` gives weak convergence almost surely
  as convergence of finite measures. Matrices are on a common probability space with
  independent entries within each matrix, mean zero, variance one and a uniform fourth-moment
  bound. The limiting aspect ratio is positive, and `∑ exp (-a N_k)` is finite for every
  `a > 0`, for example if `N_k ≥ k`. The proof uses no independence across different sizes.
  The blueprint node is `thm:inference-zk:mp-almost-sure`.
- `ForMathlib/MeasureTheory/Measure/StieltjesContinuity.lean`: random probability measures on `ℝ`,
  test functions with values in a Banach space.
- `ForMathlib/Probability/Distributions/Gaussian/StandardVector/GaussianQuadraticExp.lean`: `E exp (-½ gᵀBg) = (√det (1 + B))⁻¹`,
  the disorder average of the replica computation.
- `SpinGlasses/WignerMatrix/ReplicaSymmetricWishart.lean`: ansatz, saddle point, envelope.

Unified with existing code: the Wigner and Wishart saddle point derivatives are the three lemmas of
`SphericalEnvelope.lean`; the semicircle row estimate is the constant-profile case of
`ResolventRow.lean`; `norm_trace_inv_fromBlocks_sub_le` is replaced by the weighted
`norm_sum_mul_inv_apply_sub_le`. The files of Section 3.3 and the semicircle law moved to
`ForMathlib` (they are model-independent).

Not formalized: the simulations of items 3 and 4.

Kept, with the reason:
- Complex Hermitian Wigner or Wishart matrices, and a deterministic shift: no caller.
- Almost sure convergence of the spectral measures: the notes assume self-averaging; the statements
  are in mean, and a concentration step would be needed.
- The fourth-moment bound: removing it needs truncation.
- A general variance profile in the Marchenko--Pastur convergence theorem (vector self-consistent
  equation): the row estimate already allows it; no caller for the limit.

## Generalization round for Sections 1.3 and 3.1--3.4 (2026-12-16)

Duplicate searches: Octo (`mathlib`, `repo:anhhuyalex/LML`) for the second-order chain rule, envelope
theorems, Legendre derivatives, Gaussian determinant integrals, weak convergence criteria, block
inverses, `Sym2` matrices and resolvent transforms. Found: Mathlib has the second-order chain rule
for one scalar field (`iteratedDeriv_vcomp_two`); LML has envelope theorems for unique maximizers
and saddle points (`UniqueMaximizerEnvelope`, `SaddleEnvelope`) but none for stationary points.

Done (all build):
- [x] G1. `integral_norm_cavity_resolvent_sub_le` takes a column profile `a_i = σ_i x_i`;
  `integral_norm_resolvent_apply_sub_le` integrates it over the other entries. Also
  `im_sum_mul_inv_apply_nonneg`, `le_norm_neg_sub_sum_mul_inv_apply`, `norm_inv_sub_inv_le_of_le`.
- [x] G2. `VagueConvergence.lean`: no loss of mass, on second countable locally compact spaces,
  random and deterministic.
- [x] G3. `ProbabilityMeasure.tendsto_iff_forall_tendsto_resolventTransform`.
- [x] G4. `tendsto_im_resolventTransform_of_notMem_support`, `resolventTransform_add_measure`.
- [x] G5. Gaussian integrals with a linear term: Lebesgue, standard Gaussian with `1 + B` positive
  definite, and `multivariateGaussian 0 S`. The `B = 0`-linear-term wrapper was removed.
- [x] G6. `hasDerivAt_deriv_comp_path` (`SecondDerivativeAlongPath.lean`); it replaces the
  critical-point lemma.
- [x] G7. `hasFDerivAt_sub_bilinear_of_stationary` (`StationaryEnvelope.lean`).
- [x] G8. Any finite index types along any filter (countably generated for the weak limits).
- [x] G9. `integral_sqrt_sq_sub_sq_smul`, for every real radius; the area formula lost `0 < r`.
- [x] G10. `LinearMap.IsSymmetric.im_mul_inner_sub_smul_self`.
- [x] G11. Wrapper removed; `isHermitian_of_sym2` takes any self-adjoint values.
- [x] G12. Stronger than planned: `Matrix.IsHermitian.measurable_eigenvalues`, over any `RCLike`
  field, from `measurable_apply_of_antitone_of_measurable_card` (`OrderStatistic.lean`).

Kept, with the reason:
- Removing a finite set of rows from a weighted resolvent trace (bound `c |s| / Im z`): no caller.
- Complex Hermitian entries: needs the variance of a sesquilinear form, a new identity; no caller.
- Continuity theorem for sub-probability limits (vague convergence), or from a set of `z` with an
  accumulation point: no caller, and the second needs Vitali's theorem, which Mathlib lacks.
- Steepest descent in several variables: there is no multivariate Laplace method with a sharp
  constant to build on.
- Marchenko--Pastur for entries of variance `σ²` (a dilation of the law): no caller.

## Hypothesis audit against the source text (2026-12-16)

Scope: the statements added since commit `ad7ab984` (chapters 1--3 of the notes). Question: does a
Lean statement assume something the notes do not, or derive?

Changed:

- [x] `replicaSymmetric_functional_stationary_iff`, `replicaSymmetric_wishart_stationary_iff`:
      assumed `q ≠ 0`, which the notes derive (`q̂ = 1/q`, then the quadratic). They now assume
      `q̂ ≠ 0`, the domain of `log q̂`.
- [x] `hasDerivAt_extremum_stieltjes_root`: assumed `λ < -2` and one root. Now both roots and
      `|λ| > 2`, as the notes write `q±`.
- [x] `hasDerivAt_extremum_marchenkoPastur_root`: assumed `α > 0`, `λ < 0` and one root. Now both
      roots, `α ≠ 0`, `λ ≠ 0`, `(λ - α - 1)² > 4α`.
- [x] The four large-`N` theorems (Stieltjes transform and spectral measure, Wigner and Wishart)
      assumed every matrix nonempty. This follows eventually from `N → ∞` (Wigner) and
      `M/N → α > 0` (Wishart), so it is no longer assumed.

Derived in Lean, not assumed (the notes assume or expect them): self-averaging of the Stieltjes
transform; off-diagonal resolvent entries being small; identical distribution of the diagonal
entries of the resolvent; convergence of the recursion `S_{N+1} = -1/(λ + S_N)`.

Kept, with the reason:

- Fourth moment `≤ 3 + κ`. The notes treat Gaussian entries (`κ = 0`); no common law is assumed.
  Removing the fourth moment needs a truncation argument.
- `κ ≥ 0`. The bound `(2 + κ) ∑ |Cᵢⱼ|²` is false for `κ < 0`; a larger `κ` can always be taken.
- Diagonal entries: second moment `≤ τ` and no mean assumption (the notes' diagonal has variance 2).
- Independent entries, as in the notes (i.i.d.).
- `Nonempty` in the finite-`N` bounds (`N ≥ 1`).
- Separation from the maximum (`hsep`) in the Laplace and steepest descent asymptotics on a general
  set: on an unbounded set a unique maximiser is not enough. On a compact interval it is derived
  (`tendsto_intervalIntegral_exp_mul_div_sqrt_atTop`).
- Interior maximiser: Exercise 1.2 of the notes allows an endpoint, where its formula is false
  (blueprint `rem:inference-zk:laplace-endpoint`).
- Constant phase along the path in the steepest descent theorem: it is what "steepest descent path"
  means in Exercise 1.3.
- `λ < 0` in `resolventTransform_marchenkoPastur_of_neg`: the sign of the square root depends on the
  side of the spectrum.
- The general envelope lemmas assume a differentiable branch; the Wigner and Wishart theorems derive
  it from the explicit roots.

## Chapter 4, Section 4.1 (the root of all cavity arguments): plan (2026-12-16)

Source: notes lines 1908--1957. Content: the random field Ising model on a graph, and the
magnetization of one new spin connected to `N` isolated spins, equation (4.1).

- [x] C1. General star: `MeasureTheory.map_fst_tilted_prod_pi` (dependent leaf spaces,
      sigma-finite base measures, only exponential integrability). `integral_pi_tilted_prod_sum`
      now uses it. This is the belief propagation update; Sections 4.2 and 5.2 will use it.
- [x] C2. Spins: `SpinGlasses.map_fst_tilted_star_units`, `integral_fst_tilted_star_units`, for
      arbitrary neighbour laws. Helpers: `integral_exp_mul_of_eq_one_or_neg_one` (any random
      sign on a probability space), `Real.log_one_add_eq_log_one_sub_sq_div_two_add_artanh`,
      `Real.artanh_neg_eq_neg_artanh`.
- [x] C3. (4.1) with edge dependent couplings: `SpinGlasses.integral_fst_count_tilted_star`.
- [x] C4. Blueprint section 4.1 and errata for two misprints: `(1+S m)/2` is missing a factor `2`
      in the denominator, and `m0 = (X+ - X-)/(X+ X-)` should have `X+ + X-` below.
- [x] C5. Duplicate: `decoupled_gibbs_spin_eq` now follows from `Measure.pi_tilted`; its two
      private-purpose sum lemmas (`decoupled_partition_function_eq_mul_erase`,
      `decoupled_sum_spin_mul_exp_eq`) had no other caller and were removed.
- [x] C6. Duplicate: `neZero_measure_pi` (constant family) against the dependent version proved
      inside C1. Replace both by one `NeZero (Measure.pi ..)` instance.

Kept, with reasons:

- The graph Hamiltonian of the chapter opening has no Lean definition: Section 4.1 only uses
  the star, and a definition would be a wrapper. Revisit when 4.2 needs general graphs.
- Spins are `ℤˣ` valued in C2 and C3 because the `artanh` form of the message is special to two
  values; the general alphabet statement is C1.
- `integral_pi_tilted_prod_sum` keeps one leaf space type and bounded potentials: its callers
  need no more.

## The large-N replica exponent for Wishart matrices: done (2026-12-16)

Asked for on 2026-12-16. Lean, without `sorry`; blueprint `thm:inference-zk:wishart-exponent` and the
table in `rem:inference-zk:wishart-comparison`.

- [x] `ProbabilityTheory.tendsto_log_integral_det_rpow_wishart`: for `lambda < 0`, `M/N -> alpha` and
      every real `t` (not only whole replica numbers),
      `(1/M) log E det(A - lambda)^(-t/2) -> (t/2) (1 + log q + lambda q - log(1 + alpha q)/alpha)`.
- [x] `ProbabilityTheory.tendsto_integral_log_det_wishart`: the quenched limit of
      `(1/M) E log det(A - lambda)`, for any independent standardised entries with four moments.
      This is what the `n -> 0` step computes.
- [x] Reusable pieces: `ProbabilityTheory.integral_log_add_marchenkoPastur` (logarithmic potential
      of the law), `Matrix.PosDef.log_det_sub_log_det_le`,
      `Matrix.lipschitzWith_log_det_smul_one_add_gram`, `LipschitzWith.of_sub_le_mul_norm_add_mul_sq`,
      `ConcaveOn.integral_exp_mul_sub_integral_tilted_stdGaussian_le`.

Route: the spectral measures converge (already proved), the logarithm is truncated using
`E tr A = M`, and `log det` concentrates because it is Lipschitz. No integral over overlap matrices
is analysed, so the saddle point *method* and concentration of the overlaps at `q 1` remain
unproved. There is no annealed analogue for the Wigner matrix: the expectation is infinite.

Kept, with reasons: the concentration step needs Gaussian entries (the tool is Gaussian
concentration); `lambda < 0` is needed for `A - lambda` to be positive definite.

## Chapter 4, Sections 4.2 and 4.2.1 (trees, belief propagation): plan (2026-12-16)

Source: notes lines 1959--2077.

- [x] D1. Lemmas on iterated marginals: `DependsOn.lmarginal`, factorization over disjoint blocks
      (`ForMathlib/MeasureTheory/Integral/Pi/MarginalProd.lean`, in the library).
- [x] D2. Branches of a tree and finite convergence of message passing
      (`ForMathlib/Combinatorics/SimpleGraph/Branch.lean`, in the library).
- [x] D3. Pairwise models on a tree (`ForMathlib/Probability/GraphicalModel/PairwiseTree.lean`,
      `ForMathlib/Combinatorics/SimpleGraph/ProdEdges.lean`): (4.4)--(4.9), vertex and edge
      marginals, normalized belief propagation and its convergence, the Bethe formula.
- [x] D4. Ising model: (4.2) on any graph and (4.3) on a tree
      (`ForMathlib/Probability/Gibbs/TreeCavity.lean`), reusing `StarCavity.lean`.
- [x] D5. Zero field: `Real.exists_ne_zero_tanh_mul_artanh_iff` (real degree parameter `n >= 0`,
      any `|a| < 1`) and `Real.one_lt_mul_tanh_iff` (`TanhFixedPoint.lean`).
- [x] D6. Blueprint section 4.2 and errata (`d = 2 c` should read `c = 2 d`).
- [x] D7. Duplicates found on the way (both done, verified by a full build):
      `neZero_measure_pi` replaced by the instance `Measure.pi.instNeZero` (C6); the two special
      cases of the disjoint-block product theorem removed in favour of
      `integral_pi_prod_of_disjoint_supports`.

Not formalized, as the notes give no proof: the lattice values of `beta`, that `beta_BP` bounds the
transition from above on every graph, the loopy belief propagation claims, the variational
parametrization and the zero temperature ground state. Factor graphs belong to Section 5.2.

### Thin wrappers removed (2026-12-17)

Removed definitions, with statements now written in the underlying terms: `bpStep`, `bpNormStep`
(the BP equations read `m i j = bpProduct ... (N i \ {j})`), `rfimCavityAverage`,
`rfimMagnetizationVariance`, `rfimPlugInAverage`, `rfimFreeEntropyIncrement`,
`rfimPlugInIncrement`, `signSum`, `signCoord`, `normalizedSignSum`, `lindebergReplace`,
`lindebergLaw`. Kept, because each carries its own API: `pairWeight`, `bpProduct`,
`SimpleGraph.branch`, `rademacher`, `rfimPartition`, `rfimGibbsWeight`,
`rfimMagnetization`, `rfimInterpolatedPartition`, `rfimConstrainedPartition`, `cwMagLaw`,
`lindebergHybrid`, `lindebergSwap`. Definitions are opened through named lemmas
(`bpProduct_apply`, `pairWeight_apply`, `rfimPartition_def`, ...) rather than `unfold`.

## Chapter 4, Section 4.3 (cavity on random graphs): plan (2026-12-17)

Source: notes lines 2078--2200.

- [x] E1. Binomial random graph (`ForMathlib/Probability/Combinatorics/BinomialRandomGraph.lean`,
      `Combinatorics/SimpleGraph/BallTree.lean`): probability of containing a given edge set, expected
      number of edges, degree law and its Poisson limit, local tree structure.
- [x] E2. Excess degree `P_e = P` for Poisson degrees:
      `ProbabilityTheory.lintegral_mul_poissonMeasure` (`Poisson/Moments.lean`); blueprint only.
- [x] E3. Site and link partition functions for independent neighbours (`Gibbs/StarCavity.lean`).
- [x] E4. Population dynamics. General form in
      `MeasureTheory/Measure/RecursiveDistributionalEquation.lean` (recursive distributional equations
      contracting on average, any countable number of copies, compact invariant set); Ising in
      `Gibbs/CavityPopulation.lean` (random couplings for the bias, fixed coupling for magnetizations).
- [x] E5. Stationarity. General pairwise form in `Gibbs/PopulationFreeEntropy.lean` (any message
      space, any link kernel, only the peeling property); Ising converse in
      `Gibbs/CavityStationarity.lean`. Model-independent pieces: `Measure/PiMixture.lean`,
      `Measure.ext_of_integral_pow_eq`, `Analysis/Analytic/PowerSeriesZero.lean`.
- [x] E6. The fully connected limit (`MeasureTheory.tendsto_isingPopulationFreeEntropy_dirac`).
- [x] E7. Blueprint section 4.3, erratum (the site term averages over `P`, not `P_e`), Octo searches.

Kept and why: `populationFreeEntropy` is a definition (the functional which the section is about);
the mixture derivative assumes a bounded link kernel and a linear growth of the site term (both hold
for the Ising model; an unbounded kernel would need moment hypotheses, no caller); the fixed coupling
in `existsUnique_isFixedPt_cavityMagnetization` is needed because with random couplings the law of
the magnetization does not determine that of the bias.

Not formalized, as the notes give no proof: the convergence of the cavity construction to the free
entropy of the random graph, the factorization of the cavity marginals, the upper bound
`Phi <= max_Q`, the lower bound of belief propagation for ferromagnets, Section 4.3.5.

## Chapter 4, Section 4.4 (exercises): done (2026-12-17)

Source: notes lines 2198--2282. Blueprint section 4.4.

- [x] F1. Exercise 4.1 (1): `G(n, M)` as `uniformOn {G | G.edgeSet.ncard = M}` — edge probability,
      hypergeometric degree law, Poisson limit
      (`ForMathlib/Probability/Combinatorics/UniformRandomGraph.lean`). General limit theorem:
      `ProbabilityTheory.tendsto_choose_mul_choose_div_choose`
      (`Poisson/HypergeometricLimit.lean`), with `Real.tendsto_one_add_pow_exp_of_tendsto_mul`
      (`Analysis/SpecialFunctions/OneAddPow.lean`).
- [x] F2. Exercise 4.1 (2)--(3): first end of a random dart; size-biasing a Poisson law is the shift
      (`ProbabilityTheory.withDensity_natCast_poissonMeasure`).
- [x] F3. Exercise 4.2 (1): `δ₀` is the only invariant law at zero field iff `d tanh J ≤ 1`
      (`Gibbs/CavityPopulation.lean`), criticality included.
- [x] F4. Exercise 4.2 (3): `Real.artanh_tanh_mul_tanh`, zero-temperature limit of the message.
- [x] F5. Errata: (4.11) normalization, the measurement loop of population dynamics.

Unification done with F: `abs_le_log_two_mul_cosh` moved from `Integral/LogCoshShift.lean` and
`cosh_add_mul_sinh`, `abs_log_cosh_add_mul_sinh_le` from `Gibbs/CavityStationarity.lean` to
`Analysis/SpecialFunctions/Tanh.lean`; `abs_artanh_tanh_mul_tanh_le` now follows from
`artanh_tanh_mul_tanh`.

Not formalized: Exercise 4.2 (2) and (4) are numerical experiments.

Kept and why: `tendsto_map_degree_binomialRandom` stays on `Fin (n + 1)` because Mathlib's Poisson
limit theorem is indexed by `ℕ` (the `G(n, M)` limit is over arbitrary finite vertex sets).
`ProbabilityTheory.cosh_add_mul_sinh_nonneg` (`Moments/TwoPointHoeffding.lean`) overlaps with the
positivity step inside `Real.abs_log_cosh_add_mul_sinh_le`; it stays since the Talagrand blueprint
cites it and its proof is three lines.

## Chapter 4: the claims not yet formalized (plan, 2026-12-17)

Scope: Exercise 4.2 (2) and (4), and the claims of Sections 4.2.1 and 4.3 that the notes state
without proof. Notes lines 2066--2282.

### What is already known

- **The repository proves part of this for another model.** `SpinGlasses/Talagrand/DilutedSK` has
  the pressure limit (6.4.13), the factorization of magnetizations (6.4.1) and the Franz--Leone
  upper bound (`franzLeone_diluted_free_energy_le`, 6.5.1) on a Poisson multigraph. It has no
  external field, so for pairwise Ising models all magnetizations vanish by spin flip symmetry, and
  the limit is proved only at very high temperature. It does not give the statements of the notes.
- **The direction of the upper bound depends on the sign of the couplings.** For symmetric or
  antiferromagnetic couplings, Franz--Leone gives `Phi <= Phi_RS(Q)` for *every* `Q`, more than the
  `max` of the notes (proved, zero field). For ferromagnets the interpolation has the wrong sign,
  and `Phi <= sup_Q Phi_RS(Q)` will follow from the limit theorem (G5).
- **Three regimes can be proved.** Here `c` is the mean number of children (`c` for Poisson
  degrees, `c - 1` for a regular graph) and `f(x) = artanh(tanh J tanh x)`.
  - R1, high temperature: `c tanh|J| < 1`, any signs of couplings and fields.
  - R2: ferromagnet `J >= 0` with fields `h >= 0`, every `c` and `J`.
  - R3: ferromagnet with fields of both signs and `c sup_x E f'(h + x) < 1` (large disorder).
- **Not covered:** ferromagnets with fields of both signs outside R1 and R3, which is most of the
  random field Ising phase diagram at low temperature, and spin glasses outside R1. I know of no
  proof to follow there. Search the literature before planning any work on it.

### Items, in order

G1, G2 and G3 are independent. G4 does not need G3. G5 needs G3 and G4. G6 needs G5.

- [x] **G1. Belief propagation is a lower bound, fields of one sign** (done 2026-12-17).
      `ForMathlib/Probability/Moments/PositiveMoments.lean`,
      `ForMathlib/Probability/GraphicalModel/Bethe.lean`,
      `ForMathlib/Probability/Gibbs/IsingBethe.lean`.
  - Proved more generally than planned: any state spaces, under the hypothesis that each edge belief
    is `beta_i beta_j (1 + r f_i f_j)` with `r >= 0` and nonnegative moments of the `f_i`. The loop
    expansion is the expansion of the product. Binary attractive potentials (not only Ising) are a
    corollary. `TreeCavity.lean`'s inline computation of the Ising weight became
    `pairWeight_univ_ising_eq`, used by both.
  - Kept: spins are `ℤˣ`, as in the Ising files. The existence theorem is stated for
    `h >= 0`; `h <= 0` follows by flipping spins (no caller).
    `IsTree.mul_prod_bpEdge_eq_prod_bpVertex` was not rederived from the reparametrization: it would
    need a new leaf induction, longer than the present proof.

- [x] **G2. Exercise 4.2 (2), (4): proved bounds on the phase boundary** (done 2026-12-17).
      `MeasureTheory/Integral/RadialAntitone.lean`,
      `MeasureTheory/Measure/MonotoneRecursiveDistributionalEquation.lean`,
      `Probability/Gibbs/RandomFieldCavity.lean`.
  - The contraction theorems now take only the averaged Lipschitz bound; the pointwise form was
    replaced, not kept beside it (one caller, updated).
  - Paramagnet: unique and symmetric invariant law when `n E w(h) < 1`; zero temperature for
    `2 n^2 < pi v` (`v > 18 / pi` for `n = 3`), positive temperature with the integral condition.
  - Ferromagnet: a general existence theorem for monotone recursions above a law `mu_0 <= T mu_0`;
    at zero temperature `n = 3`, `0 < v <= 1/8`, magnetization at least `4/5`.
  - Kept: the ferromagnetic threshold `1/8` (three atoms allow about `1.08`; a larger value needs
    finer bounds on the Gaussian distribution function); `Fin n` children in the monotone theorem
    (product monotonicity is by induction on `n`; random degrees have no caller); no finite
    population error and no figure (optional).

- [x] **G3. Correlation decay** (done 2026-12-17). `Analysis/Convex/MonotoneConcave.lean`,
      `Probability/Gibbs/FerromagneticCavity.lean`,
      `Probability/Gibbs/GriffithsInequalities.lean`, and the concave section of
      `MeasureTheory/Measure/MonotoneRecursiveDistributionalEquation.lean`.
  - R1: the difference after `n` sweeps is at most `q ^ n` times the number of walks of length `n`
    (all walks of the children relation; on a tree these are the paths).
  - R2: a general statement for monotone concave maps on an order interval; no minimal field on
    a graph is needed beyond `r J i <= f (h i)`.
  - Law level: unique invariant law on `[0, J]` for random degrees of finite mean, within
    `(J2 - J1) / r^2` for two couplings. Banach does not apply (no contraction), so
    `existsUnique_isFixedPt_of_transportCost_iterate` was added.
  - GKS for `±1` characters of any group with a finite invariant measure (Ginibre comparison).
  - Refactored: `map_prod_infinitePi_apply_eq_one` takes different input and output sets;
    `exists_lintegral_edist_cavityBias_le` extracted from `CavityPopulation.lean`.
  - Kept: the box `[0, b]` with scalar messages in the recursion theorem (only caller);
    `b > 0`, `J > 0` (the case `J = 0` is trivial).

- [x] **G4. Local limit of `G(N, c/N)` and factorization** (done 2026-12-17).
      `Combinatorics/SimpleGraph/SelfAvoidingRecursion.lean`,
      `Probability/Combinatorics/SparseLocalLimit.lean`, `.../FixedCardinalityTransfer.lean`,
      `Probability/Gibbs/IsingEnergy.lean`, `IsingRecursionBounds.lean`, `SparseFerromagnet.lean`.
  - Local limit for any measurable node function and any bounded measurable test function, without a
    Galton--Watson tree object.
  - Factorization (R2, `J > 0`, `f >= 0`): magnetizations of `m` distinct vertices become i.i.d. and
    `E cov(s_i, s_k) -> 0`, whenever the recursion converges to one law from both boundaries;
    proved for `f >= h_min > 0` at every `c`, `J`. This needs no bound on correlation decay.
  - `G(N, M)`: a general transfer for functions changing boundedly with each edge
    (`E_{G(n,p)} F - E_{G(n,M)} F = o(n)`).
  - Kept: factorization is not transferred to `G(N, M)` (one edge can change many magnetizations,
    so the transfer does not apply; it would need a monotone coupling; no caller); R1 and R3
    factorization (the sandwich between the two boundaries uses `J >= 0`, `h >= 0`; no caller yet).
    The `log Z` Lipschitz bound per edge is left to G5, where it is used.

- [x] **G5. The limit of the free entropy** (done 2026-12-18; large, given G3 and G4):
      `N^{-1} E log Z_N -> Phi_RS(Q*)` in R1, R2 and R3. Split in two (2026-12-17):
  - [x] **G5a. Thermodynamic integration** (done 2026-12-17; `tendsto_integral_integral_log_sum_exp_binomialRandom`) (new files `Probability/Gibbs/IsingPairCorrelation.lean`,
        `SparseFreeEntropy.lean`; R2 with fields `f >= hmin > 0`). Statement: `N^{-1} E log Z_N(J)`
        tends to `E log 2 cosh f + int_0^J (c/2) E g_{J'}(m m') dJ'`, with `m, m'` i.i.d. of law
        `tanh z / tanh J'`, `z ~ nu_{J'}` the invariant law and `g_t(x) = (x + tanh t) / (1 + x tanh t)`.
    Steps: (1) `d/dJ E log Z = E sum_{e in G} <s_i s_j>` and the fundamental theorem of calculus
    (`hasDerivAt_integral_log_sum_exp_add_mul_random` exists); (2) for a non-edge `ij`,
    `<s_i s_j>_{G + ij} = g_J(<s_i s_j>_G)` (a one-line tilting identity, no tree needed);
    (3) the indicator of an edge of `G(V, p)` is independent of the graph without it, so
    `E sum_{e in G} <.>_G = p sum_{pairs} E g_J(<s_i s_j>_{G - ij})`; (4) exchangeability reduces the
    sum over pairs to the pair `(0, 1)`; (5) the covariance and magnetization theorems of G4 give
    `E g_J(<s_0 s_1>) -> E g_J(m m')`, and removing the edge `01` changes the mean by at most `2 p`;
    (6) dominated convergence in `J'`.
    Done in `BinomialRandomGraph.lean` (`integral_sum_edgeFinset_binomialRandom`,
    `integral_integral_comap_equiv`, `abs_integral_sub_integral_le_of_forall_notMem`),
    `FiniteTilted.lean` (`integral_count_tilted_add_mul_sign`, `abs_integral_count_tilted_le_of_forall`),
    `TanhAddition.lean` (Lipschitz bound for `g_t`), `IsingPairCorrelation.lean` (steps 1--4 and the
    fundamental theorem of calculus `integral_integral_log_sum_exp_isingEnergy_eq`) and
    `SparseFreeEntropy.lean` (steps 5--6, `tendsto_integral_pair_binomialRandom`).
    Convention fixed when proving G5a: the vertex set is `Fin (n + 1)`, the edge probability `p (n + 1)`,
    the hypothesis `n p n -> c`. The first G4 statements took `e : forall n, Fin m -> Fin n`, which is
    vacuous (no such function at `n = 0`); `SparseLocalLimit.lean` and `SparseFerromagnet.lean` were
    restated on `Fin (n + 1)`.
    Kept: the family of laws `nu_x` is a hypothesis (existence for `f >= hmin > 0` is
    `exists_isFixedPt_tendsto_iterate_of_pos`; the corollary joining the two is not stated, no caller).
  - [x] **G5b. Identification with `Phi_RS(J, Q_J)`** (done 2026-12-18;
        `tendsto_integral_integral_log_sum_exp_binomialRandom_eq_sparseBetheFreeEntropy`): for fields
        `f >= hmin > 0` the free entropy of the sparse Ising ferromagnet tends to
        `Phi(J, nu) = E log 2 cosh (f + sum_{k<K} u_k) + (c/2) log cosh J - c E log cosh u
        - (c/2) E log (1 + tanh u tanh u' / tanh J)`, `nu` the invariant law of the incoming fields
        `u = artanh (tanh J tanh w)` on `[0, J]` (`sparseBetheFreeEntropy`; `Z^i = (cosh J)^K 2 cosh(f + sum u)
        / prod cosh u_k`, `Z^{ij} = cosh J (1 + m m' tanh J)`). Proof, one file per layer:
    - `Analysis/Calculus/MixedSecondDifference.lean`: a mixed second difference bounded by `M |a| |b|` gives
      `|psi (s + sum d_i) - psi s - sum (psi (s + d_k) - psi s)| <= M sum_k |sum_{i<k} d_i| |d_k|`.
    - `Probability/Gibbs/CompoundPoissonVariation.lean` (`compoundLaw`, the law of `f + sum_{i<K} u_i`):
      Chen--Stein for symmetric sums over a Poisson number of i.i.d. summands, and
      `abs_integral_compoundLaw_sub_le`: two laws of summands coupled by `pi` change `E psi` of the
      sum by `r E_pi[...]` up to `(r^2/2) M (E_pi |u' - u|)^2` (the second difference of `psi` is at most
      `M |a| |b|`); `abs_integral_compoundLaw_sub_le_of_lipschitz` for the first-order bound.
    - `MeasureTheory/Measure/CouplingQuadratic.lean`: the same for a symmetric quadratic functional
      `nu |-> E F(u, u')` (the edge term).
    - `Probability/Gibbs/SparseBetheFreeEntropy.lean`: stationarity at an invariant law
      (`integral_log_two_mul_cosh_add_sub_eq`: `log 2cosh(a + b) = log 2cosh a + log cosh b +
      log (1 + tanh a tanh b)` with `tanh (artanh (tanh J tanh w)) = tanh J tanh w` make the first
      variation vanish exactly), the second-order bound `abs_sparseBetheFreeEntropy_sub_le` in a
      coupling, its form in transport distance, the bound `3 c x` at small coupling, and
      `hasDerivAt_sparseBetheFreeEntropy` (the coupling derivative at a fixed law).
    - `Probability/Gibbs/SparseBetheFreeEntropyLimit.lean`: `F(x) = Phi(x, nu_x)` has derivative
      `(c/2) E g_x(m m')` (stationarity plus the Lipschitz dependence of `nu_x` on `x` from G3), is
      continuous at `0`, and the fundamental theorem of calculus (nonnegative derivative, so
      integrable without a bound) gives the integral of G5a; the final theorem joins G5a with
      `exists_isFixedPt_tendsto_iterate_of_pos` and uniqueness.
    - Generalized while proving it: `Real.log_two_mul_cosh_add` and the second-difference bounds
      (`TanhAddition.lean`, `TanhSecondDifference.lean`), `exists_coupling_lt_of_transportCost_lt`
      (`TransportCost.lean`), `MeasureTheory.artanh_tanh_mul_tanh_pos` made public, `map_compoundLaw`.
    - Kept: fields `f >= hmin > 0` (the transport bound needs it; `f >= 0` as in G5a would need a
      perturbation argument, no caller); the sum over a Poisson number of summands is stated for
      `compoundLaw` (`Omega`-valued fields, any summand law), not for the degree law of a general graph.
- Corollary: `Phi <= sup_Q Phi_RS(Q)` for these ferromagnets.

- [x] **G6. Section 4.3.5, when belief propagation is correct** (done 2026-12-18 for the first
  bullet; the rest is recorded as kept).
  - [x] In R2: `E |m_i^{BP, l} - <s_i>| -> 0` as `N -> infinity`, then `l -> infinity`
    (`exists_forall_eventually_integral_abs_magnetization_sub_lt`, `SparseFerromagnet.lean`): on tree
    balls `<s_i>` lies between the recursions from the boundaries `0` and `J`, so the error is at most
    their mean gap, which tends to the gap of `T^{l+1} delta_J` and `T^{l+1} delta_0`; the proof of the
    factorization theorem was split to share this limit (`tendsto_integral_integral_bracket`).
    R1 and R3 are kept: they have no local-limit theorem in the library (R1 is a random regular
    graph, G8; R3 needs the transfer to `G(N, M)` which is also recorded as kept in G4).
  - Zero field, `c tanh J > 1`: two invariant laws besides `delta_0`, and the free entropy is the
    value at either of them (fields `eps -> 0+` in G5). Kept, not formalized. The source text of
    Section 4.3.5 only says what we "expect" (no statement), so this is our own rigorous version.
    Recorded: (i) an invariant law `mu_0 <= T mu_0` with atoms at `0` and `x` cannot give the
    nontrivial zero-field fixed point from the monotone existence theorem
    (`P(Poisson(c p) >= j) ~ (c p)^j / j!` is smaller than `p` when the needed number of children is
    `j >= 2`), so the survival of the Galton--Watson tree is needed; (ii) the free entropy at
    `eps -> 0+` needs continuity of `Phi(J, nu_eps)` in `eps`, which the transport bound of G5b gives
    only for the family `nu_x` in the coupling, with `f >= hmin > 0` fixed (the field dependence has
    the same shape but it is not stated); no caller.
  - The paragraph on glasses and replica symmetry breaking states nothing precise; blueprint only.

- [x] **G7. The lower bound for fields of any sign (done 2026-12-20; Ruozzi 2012).** The route
      differs from the one first listed here: the `2k` functions theorem is not needed, and graph
      covers are handled as permutations of copies, with no cover as a graph.
      (1) `Finset.exists_modular_between` (`ForMathlib/Order/SupermodularSandwich.lean`, the sandwich
      theorem) and (2) `Finset.sum_le_pow_sum_of_le_prod_filter_lt_card`
      (`ForMathlib/Combinatorics/SetFamily/LogSupermodularCopies.lean`, Ruozzi's inequality on order
      statistics, by induction on the variables with the four functions theorem);
      (3) `Finset.sum_prod_perm_le_pow` (every lift has `Z_lift <= Z^M`) and
      `Finset.bethe_le_log_sum_prod` (average over the lifts, Vontobel 2013), in
      `LogSupermodularBethe.lean`; (4) `SimpleGraph.sum_bethe_terms_le_log_sum_prod` and
      `SimpleGraph.prod_sum_bpProduct_le_of_attractive_of_pos` (`AttractiveBethe.lean`);
      (5) `SimpleGraph.exists_ising_bethe_le` no longer assumes `h >= 0`, through
      `exists_isFixedPt_ising_cavity` (every field) and the new generic
      `MonotoneOn.exists_mem_Icc_isFixedPt` (`ForMathlib/Order/FixedPoints.lean`; Mathlib has only the
      continuous version on a linear order). `exists_nonneg_isFixedPt_ising_cavity` is gone.
      Reuse: the sum over ordered pairs of neighbours is `sum_sum_neighborFinset_sym2`, added to
      `ProdEdges.lean`; `Nat.tendsto_log_choose_div` also shortens `CurieWeiss/FiberMass.lean`.
      Kept, with the reason:
      * binary variables: log-supermodularity on larger alphabets needs a distributive lattice of
        states, and no caller;
      * strictly positive factors, pseudomarginals and messages: the proofs take logarithms. Fixed
        points with zeros are covered only for magnetizations of one sign
        (`prod_sum_bpProduct_le_of_attractive`), so both theorems are kept;
      * the passage from a fixed point to the bound is for pairwise models;
        `bethe_le_log_sum_prod` allows factors of any arity, but the library has no belief
        propagation on factor graphs in this finset form, and no caller;
      * `sum_prod_perm_le_pow` is stated for the lifts only.
      Blueprint: `lem:inference-zk:modular-sandwich` to `rem:inference-zk:attractive-comparison`.

- [x] **G8. Random regular graphs (configuration model) (reopened and closed 2026-12-20).**
      Exercise 4.2 is stated on `R(N, c)`; G4 for it needs the configuration model.
      Done (reuse, no new definition: the existing `Finpartition.Pairing` of the half-edge set
      is the pairing model, with its partner/erase equivalence `Pairing.eraseEquiv`):
      * `Pairing.card_eq_of_card_eq`: `#Pairing s` depends only on `|s|`;
      * `Pairing.card_partner_eq`, `Pairing.card_mul_card_partner_eq`: `a` is paired with each
        other half-edge in exactly `1/(|s|-1)` of the pairings;
      * `Pairing.card_insert_subset_parts`, `Pairing.card_subset_parts`: the pairings containing
        `k` prescribed disjoint pairs are in number `#Pairing t` for `|t| + 2k = |s|`, i.e. the
        probability is `(|s|-2k-1)!!/(|s|-1)!!` (with `Pairing.card_eq_factorial_div`).
      * `Finset.card_filter_powersetCard_two_eq_sum_choose` and
        `Pairing.card_sub_one_mul_sum_card_loops` (`ConfigurationModel.lean`): the mean number of
        loops of the configuration model is `(∑_v C(d_v, 2)) / (|H| - 1)`.
      * `Pairing.card_eq_pred_mul_card`, `Pairing.card_mul_card_mem_parts_pair` and
        `Pairing.card_sub_one_mul_card_sub_three_mul_sum_offDiag_parts`: the second factorial
        moment, `(|s| - 1)(|s| - 3) ∑_P ∑_{B ≠ B' ∈ P} f B B' = #P ∑_{B ∩ B' = ∅} f B B'`.
      * `Finset.card_filter_disjoint_image_eq_pair`, `Finset.card_filter_disjoint_image_eq_two`
        (`ConfigurationModel.lean`): the ordered disjoint pairs of two-element sets of half-edges
        joining the same two vertices `x ≠ y` number `d_x (d_x-1) d_y (d_y-1)`, hence
        `∑_{|S|=2} ∏_{x∈S} d_x (d_x-1)` in all (helpers `exists_eq_pair_of_image_eq_pair`,
        `eq_of_pair_eq_of_vert`); with the second moment this gives
        `Pairing.card_sub_one_mul_card_sub_three_mul_sum_card_parallel`, the mean number of
        double edges, and `…_of_regular` (`#Pairing · C(|V|, 2) (d (d-1))²`), with the loop count
        `Pairing.card_sub_one_mul_sum_card_loops_of_regular` (`|V| C(d, 2)`). Generality: any
        finite `H` and any `vert : H → V`, no graph or model hypothesis; the variable `vert`
        replaces the regular-degree assumption, which only enters the two `_of_regular` corollaries.
      * `ConfigurationModelLimit.lean`: `Pairing.card_ne_zero_of_even`, the exact means
        `Pairing.sum_card_loops_div_card_of_regular` (`|V| C(d, 2)/(|H| - 1)`) and
        `Pairing.sum_card_parallel_div_card_of_regular`, and their limits for any family of `d`-regular models (`d ≥ 1`) with `n → ∞` vertices, along any
        filter (so `Fin (2N) × Fin d` is one case, not a hypothesis): `Pairing.tendsto_sum_card_loops_div_card` (`→ (d - 1)/2`) and
        `Pairing.tendsto_sum_card_parallel_div_card` (`→ (d - 1)²/2` ordered pairs, `(d - 1)²/4`
        double edges). Generalized from the concrete `Fin (2N) × Fin d` after the merge review: the limits use only
        `|V_i| = n_i → ∞`, `d` half-edges per vertex and `|H_i|` even, through the new
        `tendsto_of_eventually_eq_comp_one_div` (a sequence `g (1/n_i)` with `g` continuous at
        `0`; three proofs used to repeat this step) and `Pairing.card_eq_mul_of_regular`.
      * `ConfigurationModelCycles.lean`: `Pairing.card_eq_prod_mul_card` (peeling `k` pairs),
        `Pairing.card_blocks_subset_parts` (for any injective `φ : ι × Bool → H` and any
        permutation `σ` of `ι`, the pairings containing the `|ι|` blocks
        `{φ (σ i, false), φ (i, true)}` number `#Pairing t`, `|t| + 2|ι| = |H|`; generality: `σ`
        arbitrary, the cycle is the case `σ = finRotate k`), `Pairing.rootedCycles` (a definition
        of the rooted directed cycle skeletons, not a wrapper: a predicate on tuples),
        `card_rootedCycles_of_regular` (`|V|^{\underline k} (d (d-1))^k`),
        `prod_mul_sum_card_filter_blocks_subset_parts` and
        `sum_card_rootedCycles_div_card_of_regular` (first moment), and
        `tendsto_sum_card_rootedCycles_div_card`: the mean number of rooted directed `k`-cycles
        tends to `(d - 1)^k`, i.e. `(d - 1)^k / (2k)` cycles. Not proved: that each cycle of the
        pairing graph is the skeleton of exactly `2k` tuples (needs the graph of a pairing).
      * Local limit (2026-12-20), so that G4 now holds for the configuration model:
        `Pairing.graph` (`ConfigurationModelGraph.lean`, the simple graph of a pairing),
        `Pairing.exists_mem_rootedCycles_of_adj`/`_of_isCycle` (a cycle of the graph is the vertex
        sequence of a rooted skeleton with its blocks in the pairing),
        `Pairing.ncard_subset_edgeSet_graph_mul_le` (at most `d^(2|E|)/∏_{j<|E|}(|H|-2j-1)` of the
        pairings contain the edges `E`; generality: degrees `≤ d`, not `= d`) and
        `Pairing.eventually_forall_ncard_not_isTree_ball_div_card_lt` (balls are trees w.h.p., uniformly
        in the centre; generality:
        `|V| ≤ C |H|`, `|H| → ∞`, any filter, no regularity or parity hypothesis). The union bound
        over small dense subgraphs, which was proved for `G(n, p)` only, is now the generic
        `SimpleGraph.measureReal_not_isTree_ball_le` and `eventually_forall_measureReal_not_isTree_ball_lt`
        (`LocallyTreeLike.lean`: any random graph with `P(E ⊆ G) ≤ q^|E|`); both `G(n, p)`
        theorems are corollaries. `iterate_finRotate_apply_ne`
        (`ForMathlib/Logic/Equiv/Fin/Rotate.lean`: the rotation of `Fin n` has no period
        `0 < m < n`). Kept: `Pairing.graph` is for pairings, not arbitrary families of blocks
        (one caller); the count of exactly `2k` skeletons per cycle is not proved (no caller, the
        local limit does not need it). The transfer to the uniform `d`-regular graph is below.
      * The free entropy of the ferromagnet (2026-12-20):
        `Pairing.tendsto_sum_log_partition_graph_div` (`RegularFreeEntropy.lean`): for `d ≥ 1`,
        `B > 0`, `J > 0` and `n → ∞`, `E[log Z] / n → Real.regularBethe J d B (B + (d-1) u)` with
        `u = artanh (tanh J tanh (B + (d-1) u))`, and
        `tendsto_sum_integral_tilted_graph_div`: the mean magnetization tends to `tanh (B + d u)`.
        Only single magnetizations are needed (no edge correlation): the derivative in `B` of
        `log Z` is `∑_v ⟨x_v⟩`, integrated from `B` to a large field.
        Reuse: `hasDerivAt_log_sum_exp_path`, the tree recursion bounds, the loop and double-edge
        limits, and the fixed-point machinery for concave recursions.
        New general helpers: `hasDerivAt_comp_prodMk_of_stationary` (any normed spaces over any
        nontrivially normed field; the envelope theorem for a path of stationary points),
        `Real.tanh_add`, `SimpleGraph.encard_setOf_edist_le_le` (ball size in a graph of bounded
        degree, infinite graphs allowed) and `card_filter_exists_edist_le_le`,
        `SimpleGraph.IsAcyclic.selfAvoidingRecursion_eq_iterate_of_degree` (any node function),
        and the two graph-level estimates
        `abs_log_sum_exp_isingEnergy_const_sub_le` (any finite graph with degrees `≤ d`, so it
        serves any graph model which is locally a `d`-regular tree).
        Kept: `J > 0` (`J = 0` is independent spins and `u = 0`; the contraction estimate
        `exists_isFixedPt_regularCavity` divides by `J`) and `d ≥ 1`; a uniform field and coupling
        (the limit is a single number only then). The pairing-level theorems are not restated for an
        abstract random graph ensemble: the graph-level estimates carry the generality, and there is
        one ensemble. Not used: the cycle-skeleton count limit
        `tendsto_sum_card_rootedCycles_div_card` has no caller.
      * Limits over dense sets of pairings, and the shared average step (2026-12-20): both Ising
        theorems and the matching theorems average over sets `S i` of pairings of density at least
        `c > 0`, through `Pairing.tendsto_sum_sum_graph_div` (`ConfigurationModelAverage.lean`: any
        bounded local vertex quantity), `tendsto_sum_div_card_mul_of_mul_card_le`
        (`SubfamilyAverage.lean`) and `tendsto_sub_of_tendsto_hasDerivAt`
        (`TendstoOfTendstoDeriv.lean`: complete normed space, countably generated filter).
      * Matchings, Exercise 6.3 (c) (2026-12-20): `SimpleGraph.matchingPartition` over any
        commutative semiring (`Combinatorics/SimpleGraph/Matchings.lean`; used by
        `FactorGraph.partition_matching` and `matching_bethe`), the Heilmann–Lieb vertex recursion,
        and, for `d ≥ 1` and every `x ≥ 0`, the limits of the uncovered probability, the density
        of matched edges and `E[log Z]/n` (`RegularMatching.lean`). The correlation decay is the
        two-step contraction `Real.tendsto_iterate_two_mul_inv_one_add`. Not proved: concentration
        of `|M|` (hence the count of matchings of a given size as `e^{N s}`), and perfect matchings
        (`λ = ∞`).
      * Uniform `d`-regular graphs (2026-12-20, `ConfigurationModelSimple.lean`): `P(simple)` is
        bounded below (`exists_mul_card_le_card_filter_isRegularOfDegree`, by switching, from the
        bounded means of loops and parallel pairs; the Poisson limit is not needed and not proved),
        each `d`-regular graph has `(d!)^|V|` pairings (`card_filter_graph_eq`), and
        `tendsto_sum_isRegularOfDegree_div` transfers any limit which holds over dense sets of
        pairings. The five corollaries `SimpleGraph.tendsto_sum_isRegularOfDegree_…` give the
        Ising and matching limits for uniform regular graphs. Kept: regular degree (the switching
        count uses only degrees `≤ d`, but the fibre count needs `= d`; no caller for a degree
        sequence).
        Reuse and merge: `Pairing.partner` and `existsUnique_partner` already existed;
        `partner_ne`, `partner_mem_parts`, `partner_partner`, `parts_eq_image_partner` and
        `exists_partner_eq` were added beside them for any finite set, and the duplicate
        `exists_pair_mem_parts` was removed.
      Consumers: nothing in the chapter's `G(N, c/N)` statements depends on it.

## Chapter 5: graphical models and the Bethe free entropy (plan, 2026-12-17)

Source: Sections 5.1--5.3 and Appendix 5.A. What is a claim and what is already in the library:

* 5.1 defines graphs, factor graphs and four examples (spin glass, coloring, SBM, generalized
  linear model). Definitions only.
* 5.2.1 derives, on a tree factor graph, the restricted partition functions `R^{j->a}`, `V^{a->i}`,
  the BP equations for the normalized messages `chi`, `psi`, the marginals `mu_i`, and the Bethe
  formula `Z = prod_i Z^i prod_a Z^a / prod_{(ia)} Z^{ia}` (5.1).
* 5.2.2 states homework: BP equations are the stationarity conditions of (5.1) under
  `sum_s chi = sum_s psi = 1` (Exercise 5.2).
* 5.2.3 and the informal paragraph on locally tree-like graphs: `d ~ log N / log c`; the rigorous
  version is G4 (`tendsto_binomialRandom_not_isTree_ball`).
* Exercise 5.1: write three models as factor graphs (p-spin, independent sets, matchings), with the
  BP equations and the Bethe free entropy.
* Appendix 5.A: BP for pairwise models node by node = Chapter 4.2 (already formalized,
  `PairwiseTree.lean`).

Key observation (search of the library, 2026-12-17): `PairwiseTree.lean` is stated for a different
state space `X i` and a different measure `mu i` at every vertex. A factor graph is therefore a
pairwise model on its **incidence graph** `V = iota + F`, with state space `Lambda` at a variable node
`i`, the local configurations `Lambda^{scope a}` at a factor node `a`, node weights `g_i`, `f_a`, and
edge weights `Psi_{ia}(s, y) = 1[y_i = s]`. Summing out the auxiliary `y_a` gives the factor model,
and the messages of the pairwise model are `chi^{i->a}` and (up to the sum over `y` with `y_i = s`)
`psi^{a->i}`. So Chapter 5 must reuse Chapter 4, not redo the branch decomposition.

- [x] **G9. Factor graphs and their incidence graph.** `Probability/GraphicalModel/FactorGraph.lean`:
      `incidence scope` (the bipartite graph on `iota + F`), the pairwise model `State`,
      `pairwiseWeight`, `pairwiseEdgeWeight`, and `lintegral_pairWeight_incidence`: the partition
      function of the pairwise model is `sum_x (prod_i g_i(x_i)) prod_a f_a(x|_{scope a})`.
      **No thin wrappers** (user feedback 2026-12-17): `Z`, `Z^i`, `Z^a`, `Z^{ia}`, `partial i`
      and the BP updates are written out in statements. The definitions kept are data the pairwise
      theory needs (`State` has to be an `abbrev` of `Sum.elim`, a `match` definition breaks the
      instances; the statements that mention `State (inl i)` take `s : Lambda` because `rw` works at
      reducible transparency, see `docs/papercuts.md`).
- [x] **G10. Belief propagation and the Bethe formula on tree factor graphs** (5.1):
      `FactorGraphBethe.lean`, `FactorGraph.prod_edge_bethe_eq_prod_vertex_bethe`:
      `Z prod_{(ia)} Z^{ia} = prod_i Z^i prod_a Z^a` from the restricted partition functions
      `R`, `V` and their normalizations `chi`, `psi`. It is
      `SimpleGraph.IsTree.mul_prod_bpEdge_eq_prod_bpVertex` on the incidence graph; the fixed-point
      trick (extend the messages on adjacent pairs to a full BP fixed point) avoids any hypothesis
      on non-adjacent pairs. Generalizations done: values in `ENNReal` (no finiteness of the
      masses needed, only `!= 0`), `h0`/`htop` of `PairwiseTree.lean` weakened to adjacent pairs,
      `IsAcyclic.message_ne_zero_ne_top` needs only `Psi i j s . != top` and one `t` with `!= 0`.
      Kept: finite `Lambda` with counting measure (the notes' setting); a general measure space needs
      `lintegral_pairwiseEdgeWeight_inl_inr` for a general `mu`, no caller. Marginals
      `mu_i(s) = g_i(s) prod psi / Z^i` are the pairwise (4.5) `bpProduct` evaluated at `State
      (inl i)`; no separate statement.
- [x] **G11. Exercise 5.2: BP is the stationarity condition of the Bethe free entropy.**
      `BetheFreeEntropy.lean`: `betheFreeEntropy` (real valued), the partial derivatives
      `hasDerivAt_betheFreeEntropy_psi` and `_chi`, the algebraic core
      `tfae_stationary_iff_normalized` and `betheFreeEntropy_psi_tfae`, `betheFreeEntropy_chi_tfae`:
      for normalized messages, `d Phi/d psi^{a->i}_s` constant in `s` (Lagrange multiplier)
      iff all zero (the multiplier vanishes because `sum_s psi_s (gradient)_s = 0`) iff the BP
      update holds. No tree needed. `betheFreeEntropy` is kept as a def (three statements and the
      notes' central object).
- [x] **G12. Exercise 5.1.** `FactorGraphIndependentSet.lean`: `partition_independentSet` (the
      factor graph with Boolean variables, weight `lam` per vertex and the edge factor
      `1[not (x_i and x_j)]` has partition function the independence polynomial
      `sum_{S independent} lam^{|S|}`, uniform at `lam = 1`) and `lintegral_pairWeight_independentSet`
      (the same through `lintegral_pairWeight_incidence`). Not formalized (same pattern, only
      different `g`, `f`; no caller): the matching problem (variables = edges, factors = vertices,
      `f_v(y) = 1[at most one y_e true]`; needs a bijection with `Subgraph.IsMatching`) and the
      3-spin model (`g_i(s) = exp(h_i s)`, `f_{ijk}(y) = exp(J y y y)`); recorded in the blueprint
      remark. `V : Type` because `Bool : Type`.
- [x] **G13. Blueprint section for Chapter 5**: theorems `bethe-factor-tree`, `bethe-stationary`,
      `independent-set-factor` and the remark `factor-graph-errata` in `inference_zdeborova.tex`
      (misprints `f^{j->a}` for `R` and `R_{s' -> a}`; the Lagrange multiplier vanishes; the claim
      `d ~ log N/log c` is only informal and is replaced by G4).

## Chapter 6: belief propagation for graph coloring (plan, 2026-12-17)

Source: lines 2898--3395 of the obsidian text (6.1--6.7, Exercises 6.1--6.3). Chapter 6 is the Potts
model `P(s) = Z^{-1} prod_{(ij) in E} exp(-beta 1[s_i = s_j])` with the pairwise weight
`Psi = exp(-beta delta)`, so everything deterministic is a corollary of `PairwiseTree.lean`
(state space `Lambda`, `Fintype`, counting measure) and `FactorGraphBethe.lean`; nothing about
random graphs is needed except 6.6 (annealed) and the excess-degree averages (6.21)--(6.24).
Write `theta = 1 - exp(-beta)` in statements only where it shortens them (no wrapper).

- [x] **G14. Potts BP and the Bethe free entropy (6.2, 6.3, Exercise 6.1).**
      `Probability/GraphicalModel/PottsBP.lean`: for normalized `chi` (`sum_s chi_s = 1`) the identity
      `sum_t exp(-beta [s = t]) chi_t = 1 - theta chi_s`; with it, the pairwise BP equations of
      `PairwiseTree.lean` for `Psi = exp(-beta delta)` are
      `chi^{j->i}_s = (1/Z) prod_{k in N j \ i} (1 - theta chi^{k->j}_s)`, and on a tree the Bethe
      formula reads `Z prod_{ij} Z^{(ij)} = prod_i Z^{(i)}` with
      `Z^{(i)} = sum_s prod_{k in N i} (1 - theta chi^{k->i}_s)`,
      `Z^{(ij)} = 1 - theta sum_s chi^{i->j}_s chi^{j->i}_s`. State for any `Fintype Lambda` and
      per-vertex states (generalization of `Fin q`; `q = card Lambda`). Exercise 6.1: the reduction
      from the factor-graph formula (5.1) is the elimination of `psi`, i.e. the lemma above.
      **Done** (`PottsBP.lean`): `Potts.sum_exp_neg_mul_ite_mul`, `lintegral_exp_neg_mul_ite_mul`, `SimpleGraph.IsTree.potts_bethe`. `Lambda` is any `Fintype` with counting measure (not `Fin q`); messages are `ℝ≥0∞`-valued with the hypotheses `h0` (positivity) and `htop` (finite mass): kept because the BP product lemma of `PairwiseTree.lean` needs them (no caller wants them removed).
- [x] **G15. Paramagnetic fixed point (6.4).** `chi = 1/q` is a BP fixed point on every graph (6.8);
      `Phi_Bethe = log q + (c/2) log(1 - theta/q)` for `c = 2|E|/N`; `e* = -dPhi/dbeta =
      (c/2) exp(-beta)/((q-1)+exp(-beta))` (`HasDerivAt` in `beta`) and `s(e*) = Phi + beta e*`.
      **Done** (`PottsParamagnet.lean`): `uniform_bp_fixed_point`, `SimpleGraph.potts_paramagnet_bethe`, `hasDerivAt_paramagnet_freeEntropy`. `s(e*)` is a Legendre transform of this derivative and is not stated separately (no caller).
- [x] **G16. Ferromagnetic fixed point (6.5).** For `d`-regular graphs the ansatz
      `chi_1 = a`, `chi_s = (1-a)/(q-1)` is a fixed point iff `a = RHS(a; beta, d, q)` (6.11); its
      Bethe free entropy (6.12); `d RHS/da` at `a = 1/q` equals `-(d-1)(1-exp(-beta))/(exp(-beta)+q-1)`
      (6.13) and `beta_stab = -log(1 + q/(d-2))`. The Onsager comparison (`beta = -log(1+sqrt 2)`) is a
      remark. Phase transition ordering `beta_stab < beta_c < beta_s` is numerical: not formalized.
      **Done** (`PottsFerromagnet.lean`): `ferromagnet_bp_iff`, `hasDerivAt_ferromagnet_rhs`, `neg_div_eq_one_iff` (generalized from integer degree to real `c > 1`), `SimpleGraph.potts_ferromagnet_bethe`. Not formalized: the Onsager remark and the numerical order `beta_stab < beta_c < beta_s`.
- [x] **G17. Annealed free entropy (6.6, (6.16)--(6.17)).** For independent edges with probability
      `p`: `E[Z_G] = q^N (1 - p theta/q)^{C(N,2)}` (and `q^N (1 - theta/q)^M` for a fixed number of
      distinct edges), `c_ann(beta) = -2 log q / log(1 - theta/q)`, `Phi_anneal = Phi_Bethe(1/q)`,
      and Jensen: `E log Z <= log E Z` (`Phi_quench <= Phi_anneal`) on any finite probability space.
      Reuse `SimpleGraph.binomialRandom`.
      **Done** (partly, in `PottsStability.lean`): the deterministic algebra `paramagnet_freeEntropy_eq_zero_iff` (`c_ann`, (6.17)). **Not formalized, recorded:** the exact formula `E_G[Z]` after (6.16) (the edge probability `1/q` holds only for balanced colorings; it is an upper bound; the two-sided bounds and the free entropy limit are G27 below, and (6.16) itself is the self-averaging of G26); `Phi_quench <= Phi_anneal` is the existing Jensen lemma `integral_log_le_log_integral` (used in `SKFirstMoment`, `FieldLogPartition`, `FreeEnergyAnnealedBound`), no new statement is needed.
- [x] **G18. Linear stability of the paramagnetic fixed point (6.18)--(6.24).** The derivative of the
      BP map at `1/q` is `T = -theta/(q-theta) (I - J/q)` (entries `a`, `b` of (6.19)), eigenvalue
      `lambda_max = -theta/(q-theta)` on mean-zero vectors and `0` on the constants; the mean
      recursion (6.21), the Kesten--Stigum value `c_KS = (q-theta)^2/theta^2 -> (q-1)^2` and
      `c_KS(q=3) = 4 < c_ann(q=3) = 5.4`.
      **Done** (`PottsStability.lean`): `hasDerivAt_bp_update_uniform`, `sum_stability_entry_mul`, `four_lt_annealed_three`, `tendsto_kestenStigum`. The mean recursion (6.21)--(6.23) over a random excess degree is a statement about branching processes, not formalized.
- [x] **G19. Exercise 6.2: fully connected limit.** For `q = 2` and `chi_pm = (1 +- m)/2` the BP
      fixed-point equation is `m = -tanh((d-1) atanh(m tanh(beta/2)))` (6.26) (printed (6.25) has
      `cosh beta` where `cosh(beta/2)` is meant: errata remark), and with `beta = -2 beta_MF/d`,
      `d -> infinity` it gives `m = tanh(beta_MF m)` (6.27); the Bethe free entropy `Phi(beta, m)`
      tends to the Curie--Weiss free entropy (1.22) up to the trivial term `beta_MF/2`.
      **Done** (`PottsIsing.lean`, `SlopeNat.lean`): (6.25) `two_mul_rhs_sub_one`, (6.26) `neg_tanh_nat_mul_artanh`, `ising_bp_iff` and (6.27) `tendsto_ising_bp_map`. Free-entropy part of (b): `PottsCurieWeiss.lean`, `tendsto_ising_bethe_freeEntropy` (limit `log 2cosh(beta_MF m) - beta_MF m^2/2 + beta_MF/2`, the trivial term explained in the blueprint). Generalization: the scaling limit `n f(x/(n+1)) -> f'(0) x` is `HasDerivAt.tendsto_nat_mul_div_add_one`, and `HasDerivAt.tendsto_slope_one_div_add_one` was moved from `AEStronglyMeasurableDeriv.lean` to `SlopeNat.lean` for it.
- [x] **G20. Exercise 6.3 (matchings).** The matching factor graph (variables on edges, factors at
      vertices with `1[sum <= 1]`), its partition function as the matching polynomial, and the
      BP equations; the numerical curves in (c) are not formalized, their analytic content on `d`-regular graphs is
      (`FactorGraphMatchingRegular.lean`, below).
      **Done** (2026-12-18, `FactorGraphMatchingRegular.lean`): for a graph of constant degree `d` and the
      uniform messages `p`, `q`: `betheFreeEntropy_matching_uniform` (closed form with `|E|`, `|V|`),
      `betheFreeEntropy_matching_regular` (per vertex, `2|E| = d|V|`) and
      `hasDerivAt_betheFreeEntropy_matching_uniform` (the uniform BP solution is a stationary point of
      `Φ`, by Exercise 5.2); generic helpers `card_filter_mem_scope`, `sum_matching_vertex_uniform`,
      and the handshake `sum_card_scope_eq_two_mul_card_edgeFinset`, extracted from the tree proof.
      Also done: the uniform solution is explicit in the odds `x = p/(1-p)`
      (`matching_odds_solves_bp`, `matching_odds_normalizations`: `p = x/(1+x)`,
      `q = 1/(2+(d-1)x)`, `λ = x(1+(d-1)x)`; `existsUnique_nonneg_mul_one_add_mul_eq` for existence
      and uniqueness of `x` given `λ`), `betheFreeEntropy_matching_odds`
      (`Φ/|V| = (d/2) log(1+(d-1)x) - (d/2-1) log(1+dx)`), `matching_odds_edge_marginal` (an edge is
      selected with probability `x/(1+dx)`), and, in `MatchingBethe.lean`, `hasDerivAt_matchingBethePhi`
      (`λ dφ/dλ = m`) and `hasDerivAt_matchingBetheEntropy` (`ds/dm = -log λ` for
      `s = φ - m log λ`, the matchings-versus-size curve of (c) in closed form).
      Done (2026-12-20): the numerical curves of (c) as tables, with the comparison against exact counts
      on random 3-regular graphs, are `scripts/matching_regular_table.py` and Remark
      `rem:inference-zk:matching-curves` (a table instead of a plot: the blueprint pipelines handle
      `tabular` but not `pgfplots`; the figure is numerical and is not formalized). That the Bethe
      values are the limits on random regular graphs is proved in Lean (G8).
      **Done** (`FactorGraphMatching.lean`): `FactorGraph.partition_matching` (matching polynomial). The subdivision of a tree is a tree (`isTree_incidence_matching`, via `card_edgeFinset_incidence`), the BP equations with their closed forms and the Bethe formula (b) are `matching_bethe`; (c), the curves of the number of matchings against their size, is a numerical drawing and is not formalized. New generic lemmas `Fintype.sum_pi_bool`, `Finset.prod_ite_bool_eq_pow_card` (`BoolPi.lean`), also used by `partition_independentSet` (deduplicated).
- [x] **G21. Blueprint section for Chapter 6**, `\lean`/`\uses`/`\zksource`, errata remarks
      ((6.25), `beta` sign convention, `Z^{(ij)}` second equality, `lambda_max` sign for `beta < 0`).

### Audit of Chapter 6 against the source text (2026-12-20)

Sections 6.1--6.7 and Exercises 6.1--6.3 read line by line against the blueprint. G14--G21 had
closed the chapter without these. In the source, `(6.16)` is the self-averaging statement
`Pr(|Φ_G - E Φ_G| > ε) → 0`; the formula for `E[Z_G]` after it is unnumbered. G17 and
`rem:inference-zk:potts-errata` label the latter `(6.16)`, so self-averaging was never treated.

- [x] **G22. §6.1, `(6.2)`--`(6.6)`: energy levels.** For a finite state space and an energy `H`:
      `log Z(β)` is within `log #(energy levels)` of `max_e (log N(e) - β e)`, and
      `d log Z / dβ = -⟨H⟩`. Reuse `hasDerivAt_log_sum_exp_path`; for `(6.5)`,
      `hasDerivAt_comp_prodMk_of_stationary`.
      **Done** (2026-12-21): `log_sum_mem_Icc_sup'_log` and `log_sum_exp_comp_mem_Icc` (`LogSumExp.lean`); `d log Z / dβ = -⟨H⟩` is the existing `MeasureTheory.hasDerivAt_log_sum_exp` (no new statement; a wrapper would only rename it).
- [x] **G23. Exercise 6.1 on a general graph.** The reduction of the factor-graph Bethe sum to
      `∑ log Z^(i) - ∑ log Z^(ij)` is an identity at any fixed point, not only on trees. Check
      `SimpleGraph.sum_bethe_terms_eq_sum_log_sub` first.
      **Done** (2026-12-21) with G36: `FactorGraph.betheFreeEntropy_coloring` (`PottsFactorGraph.lean`) for any factor graph with nonempty scopes and normalized messages, coefficient `|scope a| - 1` (`1` for graphs). `sum_bethe_terms_eq_sum_log_sub` is a different statement (functional of beliefs), kept.
- [x] **G24. §6.5: the ferromagnetic free entropy as a function of `a`.** Its derivative is a
      positive factor times `RHS(a) - a`, so stable fixed points are local maxima; for `q ≥ 3` a
      fixed point `a > 1/q` with larger free entropy exists already at `β_stab` (first order);
      for `q = 2` `a = 1/2` is the only fixed point iff `β ≥ β_stab` (second order; reuse
      `Real.exists_ne_zero_tanh_mul_artanh_iff`).
      **Done** (2026-12-21): `PottsTransition.lean` (`ferromagnetFreeEntropy`, `hasDerivAt_ferromagnetFreeEntropy`, `eventually_exists_fixedPt_ferromagnetFreeEntropy_lt`) and `PottsIsingTransition.lean` (`exists_ising_fixedPt_ne_zero_iff`, `q = 2`). `q` and `θ` are real parameters. Kept: `ferromagnetFreeEntropy` is a definition with three users (derivative, transition, two-color identity).
- [x] **G25. `(6.14)` for `q = 2` on random `d`-regular graphs, `β < 0`** (Dembo--Montanari): zero
      field, from the `B > 0` theorem and `B → 0+`.
      **Done** (2026-12-21): `Real.exists_isGreatest_fixedPt_regularCavity`, `SimpleGraph.exists_tendsto_sum_isRegularOfDegree_log_partition_zero_field` (`RegularZeroField.lean`) and `tendsto_sum_isRegularOfDegree_log_potts_two_div` (`PottsRegular.lean`); `continuous_regularBethe` and `one_add_tanh_mul_sq_pos` moved to `RegularBethe.lean`.
- [x] **G26. `(6.16)`: self-averaging on `G(N, c/N)`.** Efron--Stein over the pairs of vertices:
      `Var (log Z) ≤ N c β² / 2`. Reuse `variance_le_half_sum_integral_sq_sub`.
      **Done** (2026-12-21) through G32/G34: `SimpleGraph.variance_binomialRandom_le` and `tendsto_binomialRandom_real_free_entropy_sub` (`BinomialRandomGraphConcentration.lean`), for any filter of finite vertex types and any finite state spaces.
- [x] **G27. §6.6: the annealed free entropy.** `(1/N) log E[Z] → log q + (c/2) log (1 - θ/q)`
      for `β ≥ 0` on a random graph with `c N / 2` edges, i.e. `Φ_anneal = Φ_Bethe` at `1/q`.
      **Done** (2026-12-21): `PottsAnnealed.lean` (`expect_sum_prod_eq` via `Finset.expect_pow`, two-sided `annealed_partition_mem_Icc`, `tendsto_log_annealed_partition_div`). The model is `M` independent uniform ordered pairs, as the factorization needs; the comparison with `G(N, c/N)` is not formalized (recorded in `rem:inference-zk:chapter6-comparison`).
- [x] **G28. §6.6, `(6.21)`, `(6.23)` and `c_KS > c_ann`.** Mean and variance of a sum of a random
      number of i.i.d. messages (Wald identities); `2 log q / log (q/(q-1)) < (q-1)²` for all
      `q ≥ 5` (the erratum remark says this is not formalized).
      **Done** (2026-12-21): `integrable_and_integral_sum_range_infinitePi` and `memLp_and_variance_sum_range_infinitePi` (`Distributions/RandomSum.lean`), and `Potts.annealed_lt_sq_sub_one` for every real `q ≥ 5`.
- [x] **G29. Split the two proofs over 80 lines** (`tendsto_sum_log_partition_graph_div`,
      `ncard_subset_edgeSet_graph_mul_le`).
      **Done** (2026-12-21): `abs_sum_integral_tilted_units_div_le_one` and `card_filter_subset_parts_mul_le` extracted; both proofs now under 80 lines.
- [ ] **G30. Recheck after the merge of 2026-12-20** (Lean v4.38.0-rc2, Statlib): build, lint,
      declaration checks, and duplicates of our lemmas in Statlib and the new Mathlib.

#### Duplicates and generalizations (to-do list, 2026-12-21, after the merge)

Found by searching Octo (`repo:anhhuyalex/LML` and Mathlib) and by comparing declaration names
with the pinned Tau Ceti, at revision `a7a9ff35`. These come before the items above.

- [x] **G31. Names declared both in LML and in Tau Ceti** (a file cannot import both modules; CI's
      whole-library import fails at the first one). Found by a name scan of `TauCeti/` against
      `LeanMachineLearning/` and by the build. Deleted, importing Tau Ceti's instead (module named
      in the new `public import`): `Finpartition.IsPairing`, `Finpartition.part_restrict`,
      `Pairing.two_mul_card_parts` (now `IsPairing.card_eq_two_mul`); the Artanh lemmas
      (`hasDerivAt_artanh`, `add_pow_three_div_three_le_artanh`, `self_lt_artanh`, `deriv_artanh`,
      `continuousOn_artanh`, `strictConvexOn_artanh`, `strictMonoOn_artanh_div`,
      `artanh_neg_eq_neg_artanh`); `continuous_tanh`, `abs_tanh_sub_tanh_le`,
      `hasDerivAt_log_cosh`, `log_cosh_le_abs`, `tanh_add`, `tendsto_tanh_atTop/atBot`,
      `one_add_tanh_div_two_eq_sigmoid` (Tau Ceti's `one_add_tanh_div_two`),
      `one_add_sq_div_two_le_cosh`, `exp_le_one_add_add_sq_div_two_mul_exp_abs`,
      `mul_abs_log_sub_log_le`, `sqrt_add_le_add_sqrt`, the two one-sided derivative tests,
      `cast_units_mul_self`, `IsRegularOfDegree.two_mul_card_edgeFinset`,
      `card_filter_powersetCard_card_inter` (its one caller rewrites with `inter_eq_right`
      and `card_sdiff_of_subset`), `coe_prodCongr`, `coe_refl`, `CountablyGenerated.iSup`,
      seven Portmanteau lemmas, `Integrable.inner_fst_snd` (file `InnerProd.lean` deleted),
      `integral_eq_zero_of_odd` (file `IntegralOdd.lean` deleted; Tau Ceti's takes an almost-sure
      oddness, callers pass `ae_of_all _ h`), `measurable_restrict`, `measurable_sum`,
      `measurable_tilted`, `measurePreserving_prodProdProdComm`, `norm_resolventTransform_le`,
      `Orthonormal.countable_of_separableSpace`, `HasSubgaussianMGF.integral_sq_le`, `.mono`,
      `.measureReal_abs_ge_le`, `IsGaussianProcess.hasGaussianLaw_pi`,
      `hasLaw_sum_poissonMeasure`, `mgf_tilted_mul`, `integrableExpSet_tilted_mul`,
      `cgf_tilted_mul`, the first-countability instance and `measure_le_of_levyProkhorovEDist_map_lt`
      (file `LevyProkhorovMetric.lean` deleted). Kept under a name that says what differs:
      `IsCompact.tendsto_nhds_of_unique_preimage` (assumes uniqueness of the preimage of
      `f x₀` only, Tau Ceti's assumes `InjOn`), `Real.hasDerivAt_tanh_one_sub_sq` (the derivative
      as `1 - tanh²`; Tau Ceti's is `1 / cosh²`), `Real.one_add_tanh_div_two_eq_exp_div`,
      `Measure.pi_tilted_eq_tilted_sum` (no measurability hypothesis; Tau Ceti's `pi_tilted`
      needs `AEMeasurable`), `iIndepFun.hasLaw_tsum_natCast_poissonMeasure_of_tsum_eq` (also the
      non-summable case), `Matrix.mul_mul_transpose_apply_eq_dotProduct_mulVec`,
      `im_resolventTransform_ofReal_add_mul_I`, `HasSubgaussianMGF.toHasSubexponentialMGF`.
      Update for the tag `main-2026-12-23`: Tau Ceti has now the more general forms of
      `IsCompact.tendsto_nhds_of_unique_preimage` and of the extension of a finite injection to a
      permutation (`Equiv.Perm.exists_finite_compl_fixedBy_apply_eq_on_finset`), and it has
      `Real.abs_tanh`. The three LML copies are deleted.
      `Finpartition.Pairing` keeps the unfolded property `∀ B ∈ P.parts, #B = 2`, because Tau
      Ceti's `IsPairing` is opaque outside its module (`def` bodies are not exposed) and every
      caller applies the property to a block; `Finpartition.isPairing_iff` converts.
- [x] **G31b. Near-duplicates under other names** (same statement, different namespace or
      name; the name scan cannot see them). Deleted 2026-12-22: `integral_sub_pow_two_mul_gaussianReal` and its odd companion
      (`GaussianCentralMoments.lean`; the statements are identical to Tau Ceti's, by the
      portkey rule "same statement: keep one"; callers use `TauCeti.Probability.*`). Deleted 2026-12-21:
      `ProbabilityTheory.Kernel.measurable_tilted` (same statement and proof as
      `TauCeti.measurable_tilted`; four callers now use the Tau Ceti name; `TiltedMeasurable.lean`
      keeps only our integral theorems and its header is LML-only); and
      `HasSubgaussianMGF.lintegral_exp_mul_sq_le`, `integrable_exp_mul_sq_and_integral_le` and
      `lintegral_exp_sq_div_le` of `SubGaussian/Square.lean` (Tau Ceti's
      `HasSubgaussianMGF.integrable_exp_mul_sq` and `integral_exp_mul_sq_le` state the same bound
      with fewer hypotheses; `integrable_exp_sq_div_and_integral_le` is now the case
      `s = 1 / (4 c)` of them and the file imports `TauCeti.Probability.Moments.SubGaussian.
      ExponentialMoments`); `MeasureTheory.null_frontier_disjointed` of `Portmanteau.lean` (copy of
      `TauCeti.null_frontier_disjointed`, unused, deleted with the empty namespaces around it);
      `Real.one_sub_tanh_sq_eq_inv_cosh_sq` (Tau Ceti's `Real.one_sub_tanh_sq` is the same identity
      as `1 / cosh ^ 2`; five callers now rewrite with it and `one_div, ← inv_pow`). Kept:
      `deriv_tanh_eq` (the function equality `deriv tanh = fun y => 1 - tanh y ^ 2`, no Tau Ceti
      counterpart), `TransportCostCompleteness.lean` and `LowTemperature.lean` (name scan clean,
      statements differ). Kept: LML's `Kernel.HasSubexponentialMGF X V b κ ν` (a kernel, two parameters, the uncentered mgf
      bound `exp (V t^2/2)` for `b |t| <= 1`; `b = 0` is `Kernel.HasSubgaussianMGF`) against Tau Ceti's
      `HasSubexponentialMGF X K μ` (one measure, one parameter, centered mgf): different objects, LML's is
      more general; row in `TauCeti_improvement_candidates.md`.
      `TanhFixedPoint.lean` stays: it proves uniqueness of the root of `m = tanh (β m + h)` for any
      `β, h` from Tau Ceti's `Real.strictMonoOn_artanh_div`, while Tau Ceti's Curie--Weiss lemmas are about its
      `spontaneousMagnetization` only.
      `SpinGlasses.card_finPairs` was deleted in `f1172e4e` (trap 10; its callers now use
      `Fintype.card_product_filter_lt`).
- [x] **G32. Efron--Stein with a pointwise cost.** If
      `(φ ω - φ (update ω i c))² ≤ D i (ω i) c` then `Var φ ≤ ½ ∑_i ∫ D i d(μ_i × μ_i)`. Add to
      `EfronStein.lean` and derive G26 from it. `variance_pi_le_sum_sq_of_abs_sub_le` is the case
      of a constant cost up to the factor. `variance_comp_sum_pi_bernoulli_le` cannot use it: its
      cost depends on the other coordinates.
      **Done** (2026-12-21): `integral_sq_sub_integral_le_half_sum_of_sq_sub_le` in
      `EfronStein.lean`; `variance_binomialRandom_le` (G26) uses it.
- [x] **G33. `log` of a finite sum of nonnegative terms** lies within `[m, m + log #s]`, `m` the
      largest `log`. G22's statement about energy levels is one instance.
      **Done** (2026-12-21): `log_sum_mem_Icc_sup'_log` in `LogSumExp.lean`; `log_sum_exp_comp_mem_Icc` is derived from it. `max_le_inv_mul_log_sum_exp` and `inv_mul_log_sum_exp_le` (`LogSumExpMax.lean`) are kept: they are stated with `f.max` and an inverse temperature and are not shorter when derived.
- [x] **G34. Self-averaging along a filter** of finite vertex types with `card → ∞`, not only
      `Fin N`.
      **Done** (2026-12-21): see G26.
- [x] **G35. Limits of fixed points, without a model.** For `K` compact and `T` continuous in
      `(b, x)`: if `u b ∈ K` are fixed points of `T b` near `b₀`, `v ≤ u b`, and `v` is the
      greatest fixed point of `T b₀` in `K`, then `u b → v`. G25 is one instance.
      **Done** (2026-12-21): `tendsto_of_isGreatest_isFixedPt` and `IsFixedPt.of_mapClusterPt_of_tendstoUniformlyOn` (`Dynamics/FixedPoints/Limit.lean`), for a metric space with a closed order and a filter on the parameter; used by G25.
- [x] **G36. Exercise 6.1 should specialize `FactorGraph.betheFreeEntropy`**, not spell out its
      three sums again.
      **Done** (2026-12-21): see G23.
- [x] **G37. `𝔼_{f : Fin M → E} ∏_k w (f k) = (𝔼 w)^M` is `Finset.expect_pow`**; use it in G27.
      **Done** (2026-12-21): `expect_sum_prod_eq` is `Finset.expect_pow` summed over the colorings.
- [x] **G38. Replace special cases by the general results:** (a) [x] the Poisson compound-mean
      lemma `integrable_and_integral_sum_range_poisson_infinitePi` is replaced by Wald's identity
      `integrable_and_integral_sum_range_infinitePi` for any law of the number of terms and any
      Banach-space valued summand (new `Distributions/RandomSum.lean`, with the variance
      `memLp_and_variance_sum_range_infinitePi`); callers in `CompoundMean`,
      `CompoundPoissonVariation` and `DilutedPressureUnary` migrated, and the measurability
      hypotheses of `dilutedPressure_unary` and
      `dilutedPressure_eq_dilutedPressureFormula_unary` dropped (no longer needed). (b) [x]
      `Potts.annealed_five_lt_sixteen` is replaced by `Potts.annealed_lt_sq_sub_one` for all `q ≥ 5`. (c) [x] The second moment
      `Poisson/CompoundSecondMoment` bounds the second moment by lower integrals with no
      integrability and for measurable `b` only, which `memLp_and_variance_sum_range_infinitePi`
      (square integrable `b`, probability law for the number of terms) does not give: kept.

### Duplicates and generalizations found while doing Chapter 5 (audit of 2026-12-17, later)

      **Done** `thm:inference-zk:matching-factor`, `potts-bethe`, `potts-paramagnet`, `potts-ferromagnet`, `potts-stability`, `potts-ising`, `rem:inference-zk:potts-errata`.
- [x] **R12. `lintegral_count` + `tsum_fintype`.** The two-step rewrite for the integral against
      counting measure over a `Fintype` appears in `TreeCavity.lean` (2x), `MapCountTilted.lean`,
      `InterpTimeDerivative.lean`, `FactorGraphBethe.lean` (2x, `lintegral_count_inl/inr`). Mathlib has
      only `lintegral_fintype` (with `mu {x}`). Add `MeasureTheory.lintegral_count_fintype` to
      ForMathlib and use it everywhere.
- [x] **R13. `Function.update` coordinate lemmas.** `update_update_update_apply` (`BetheFreeEntropy.lean`)
      and `MeasureTheory.integral_prod_update_eq` (`PiUpdateL1Contraction.lean`) both treat a
      one-coordinate perturbation; the Bethe derivative lemmas could use a general
      `HasDerivAt` of a function of a coordinate perturbation.
      **Done/decided** `update_update_update_apply` is a pointwise lemma about nested `Function.update`; `integral_prod_update_eq` is an integral identity for a product measure, so they share no statement. What was common is the derivative of a sum with one entry pinned: `hasDerivAt_sum_mul_ite_mul` (`DerivUpdate.lean`) now replaces three copies in `BetheFreeEntropy.lean`.
- [x] **R14. Gradient of `log sum`.** `hasFDerivAt_log_sum_exp`, `fderiv_comp_log_sum_exp_single`
      and `hasDerivAt_betheFreeEntropy_*` compute the same type of derivative of `log (affine)`; a
      general `HasDerivAt (fun x => log (sum_s w_s * (if s = s0 then x else c_s))) ...` would shorten
      all of them.
      **Done/decided** examined: `hasFDerivAt_log_sum_exp` and `fderiv_comp_log_sum_exp_single` differentiate in the exponent coordinate (`w a + h a`), whereas the Bethe messages enter linearly, so `log (affine)` is not an instance without the substitution `x = exp w` and no line is saved. The shared piece, the derivative of the inner sum, is `hasDerivAt_sum_mul_ite_mul` (see R13).
- [x] **R15 (tried 2026-12-18, kept). `open Classical in`** is used in IsingPairCorrelation (9x), SparseFreeEntropy (4x),
      SparseFerromagnet (6x, two added by G5b/G6a: the bracket lemma and the BP theorem),
      SparseBetheFreeEntropyLimit (1x, the corollary of G5a, which states the same graph integral),
      BinomialRandomGraph (3x), against the conventions (explicit
      `DecidableEq` arguments).
      Tried on `IsingPairCorrelation.lean`: replacing it by an instance argument
      `[forall G : SimpleGraph V, DecidableRel G.Adj]` compiles for the statements but breaks proofs
      that rewrite with `(⊤ : SimpleGraph V).edgeFinset` (the `Fintype` instance of `⊤.edgeSet` is
      no longer the one in the goal), so every such rewrite would need an instance-agnostic version.
      Kept: the theorems quantify over all graphs `G` of `G(V, p)`, which needs `Fintype G.edgeSet`
      for every `G`, and `open Classical in` supplies exactly that; no caller wants the instance.
- [x] **R16 (kept). Real-valued Bethe free entropy for a general measure space `Lambda`** and for tangent
      directions (`fderiv` along all directions, not coordinates); kept coordinate-wise: the `ℝ≥0∞` Bethe
      formula of `FactorGraphBethe.lean` already holds on any `Fintype Λ` and the real-valued Exercise 5.2
      statements need `ℝ`-valued messages to differentiate; no caller needs a general measure space.

### Duplicates and generalizations (to-do list, audit of 2026-12-17)

Searched Octo (repository and Mathlib) and the source. Do these before going on with G4--G6.

- [x] **R1. One Ising energy.** `SimpleGraph.isingEnergy` with couplings `J : Sym2 V → ℝ`
      (`Probability/Gibbs/IsingEnergy.lean`). `pairWeight_univ_ising_eq`,
      `IsTree.integral_tilted_ising_eq_tanh`, `exists_ising_bpFixedPoint` and `exists_ising_bethe_le`
      use it and no longer assume symmetric couplings. Ginibre's comparison is stated for it (any
      correlation function; fields, couplings and graph), and so are the boundary-field bound
      `integral_tilted_isingEnergy_mul_le` (any couplings `J ≥ 0`, any vertex set) and the
      restriction to an induced graph.
- [x] **R2. Product of Dirac measures.** `SparseLocalLimit.lean` reproved it by hand; it follows
      from `Measure.infinitePi_eq_pi` and `Measure.infinitePi_dirac`, as `CavityStationarity.lean`
      already does.
- [x] **R3. Scheffé for series.** `tendsto_tsum_mul_of_tendsto_of_hasSum_one`: values in any
      Banach space, any convergent total mass instead of mass one. Not in Mathlib.
- [x] **R4. Masses of singletons.** `HasSum (fun a => μ.real {a}) (μ.real univ)` on a countable
      type is an inline `have`; make it a lemma.
- [x] **R5. The message function.** `0 ≤ artanh (tanh J * tanh x) ≤ J` for `J, x ≥ 0` is used by
      the ferromagnet arguments; state it once in `Artanh.lean`.

- [x] **R6. Neighbours in an induced graph.** A private lemma written for the recursion bounds is
      Mathlib's `map_neighborFinset_induce_of_neighborSet_subset`; removed.
- [x] **R7. Coordinates the energy ignores.** `integral_count_tilted_prod_fst` in
      `FiniteTilted.lean`, from `integral_count_tilted_fiber`.

- [x] **R8. One convergence lemma for Lipschitz observables.**
      `tendsto_integral_of_tendsto_transportCost` is now stated once, in `TransportCost.lean`, for
      Banach-valued integrable observables; the `|G| <= 1`, real-valued copy in
      `TransportCostMomentLimit.lean` is deleted and its two calls updated.
- [x] **R9. Derive the quadratic version** `tendsto_integral_of_tendsto_transportCost_edist_sq` from
      it (`W_1 ^ 2 <= Delta`).
- [x] **R10. Uniform law on a finite set.** `integral_uniformOn_coe_finset` added;
      `integral_uniformOn_univ` is now its corollary.

Possible generalizations, not done (reason):

- `selfAvoidingRecursion` with a function on each edge applied to the child's value (per-edge
  couplings). No caller: the local limit would also need marks on the edges.
- The local limit for other sparse graphs (configuration model, block model, hypergraphs) and
  for Banach-valued test functions. No caller.
- GKS for characters with values in the circle (Ginibre's clock models). A different duplication
  argument; no caller.
- Edge-dependent couplings in the recursion bounds (`IsingRecursionBounds.lean`): the comparison
  and boundary-field lemmas already allow them; the recursion does not (first item).
- Ferromagnets with other spins (XY, clock, Potts): the recursion bounds would need the matching
  correlation inequality. No caller.
- One cavity map for all three files (`IsingBethe.lean`, `FerromagneticCavity.lean`,
  `IsingRecursionBounds.lean`): after R5 the shared part is two lines each, and they index messages
  differently (directed edges, curried; arbitrary sites with sets of children). Kept.
- Factorization with bounded continuous test functions: the bounded Lipschitz ones already
  determine convergence in law.

Outside this list: the zero temperature remark of Section 4.2.1 (belief propagation finds the
ground state, Chertkov 2008).

### Duplicates and generalizations found while doing Chapter 6 (audit of 2026-12-18)

- [x] **R17. Boolean configurations as finsets.** `partition_independentSet` built the equivalence
      `(V -> Bool) ~ Finset V` inline and the matching polynomial needs it again; extracted
      `Fintype.sum_pi_bool` and `Finset.prod_ite_bool_eq_pow_card` (`BoolPi.lean`), both theorems use them.
- [x] **R23. Duplicate sweep of 2026-12-18 (Octo plus `rg`).** (i) The extraction of a coupling from
      `transportCost < r` was written inline four times (`simp only [transportCost, iInf_lt_iff]`):
      now `exists_coupling_lt_of_transportCost_lt` in `TransportCost.lean`, used in
      `ContinuousSpinCostBound`, `TransportCostCompleteness`, `TransportCostContraction`,
      `MeasurePreservingMatching` and the G5b files. (ii) About 35 inline `by simpa using
      Real.strictMono_tanh hx` / `monotone_tanh hx` became `Real.tanh_pos` / `Real.tanh_nonneg`
      (`Tanh.lean`); the bare-name uses of the same `simpa` shape in `TanhFixedPoint`, `TanhRootEstimates`,
      `IsingBethe` and `TanhSecondDifference` were converted too; the uses left are monotonicity
      steps `tanh a ≤ tanh b` (`strictMono_tanh.monotone`, `monotone_tanh h`), which are the
      lemmas themselves. (iv) Lint: the unused `[IsProbabilityMeasure θ]` of
      `tendsto_integral_of_tendsto_transportCost_edist_sq` was removed (a weaker hypothesis), and
      the two private lemmas of `SamplingOperatorCharFun` it exposed lost `[IsProbabilityMeasure η]`;
      `lake lint` is clean.
      (v) Second Octo sweep (2026-12-18, after the summary; math-only queries, scope
      `repo:anhhuyalex/LML`): the two lemmas of `CompoundPoissonVariation` about i.i.d. sequences
      were the infinite-index twins of existing finite-index lemmas (`integral_pi_comp_equiv`,
      `integral_pi_mul_of_ne_of_aestronglyMeasurable`). They are now the generic
      `integral_infinitePi_comp_equiv` (any `e : ι ≃ ι'`; the swap of two coordinates is
      `e = Equiv.swap`) and `integral_infinitePi_mul_of_ne` (any index type, `RCLike` values,
      `AEStronglyMeasurable`) in the new `MeasureTheory/Integral/Pi/InfinitePi.lean`, replacing the
      `ℕ`-only, real-valued, `Measurable` versions. No duplicate was found for the tanh second
      differences, `abs_integral_prod_sub_sub_le`, `compoundLaw` (the Wald identity
      `integrable_and_integral_sum_range_infinitePi` is the mean, `compoundLaw` the law),
      or `integral_pi_fin_two_thermodynamic`. Kept: `indepFun_sum_range_infinitePi` (no finite twin). (iii) `Poisson/CompoundSecondMoment`
      bounds the second moment of a compound sum and is related to, not a duplicate of,
      `abs_integral_compoundLaw_sub_le` (a first-order bound in `L^1` for Lipschitz test functions).
- [x] **R24. Duplicate and generalization sweep of 2026-12-20 (Octo, scopes `repo:anhhuyalex/LML`
      and Mathlib; math-only queries).** (i) Pairings of half-edges: `Finpartition.Pairing` with
      `eraseEquiv`, `card_erase` and `card_eq_factorial_div` already existed, so the
      configuration-model counts of G8 extend `PairingCardinality.lean` and add no definition.
      (ii) The first-moment formula `card_sub_one_mul_sum_sum_parts` and the pair count per fiber
      `card_filter_powersetCard_two_eq_sum_choose` have no twin in the repository or Mathlib
      (Mathlib has `Finset.sum_powersetCard`, which sums a function of the size only).
      (iii) `Pairing.card_eq_of_card_eq` states that the count depends on `|s|` only; kept for
      finsets (a `Fintype` version has no caller).
      (iv) `exists_isFixedPt_ising_cavity` and `integral_sum_range_poissonMeasure_of_swap`
      are the generic statements extracted from long proofs (Z2).
      (v) Generalization audit of the new theorems: `integral_sum_range_poissonMeasure_of_swap`
      was first written for `ℝ`-valued `a`; the proof only uses `integral_smul_poissonMeasure`, so it
      is now stated for any complete normed space `E` (the conclusion is `r • ∫ …`).
      (vi) The symmetry of Gaussian tails, `P(X ≤ -c) = P(X ≥ c)`, is not in Mathlib or the
      repository (Octo, both scopes; only `Measure.measure_neg` and `measure_Ici_zero_eq_inv_two`
      exist). It is now `Measure.measure_Iic_neg` and `Measure.measureReal_Iic_neg` in
      `ReflectionOrder.lean`, for any negation-invariant measure on any ordered additive group
      (not only `gaussianReal 0 v` on `ℝ`); the Gaussian-specific copy was deleted.
      Generalizations considered and kept: `one_sub_exp_le_measureReal_Ici_neg_gaussianReal` is
      one-dimensional (a half-space tail of a Gaussian vector reduces to it by projection; no
      caller); `integral_projIcc_add_ge` has three atoms `-1, 0, 1` (a finite chain of atoms is
      the same proof by induction; no caller); the counts of `PairingCardinality.lean` are for
      `Finset α` (a `Fintype`/`Set` form has no caller).
- [x] **R25. Merge review of 2026-12-20 (Octo, scopes `repo:anhhuyalex/LML` and Mathlib).** The
      merge of `origin/main` (80 files, +352/-275 lines) added no declaration that duplicates ours:
      it renames `*_core` helpers to descriptive names (Lasso `Bounds/Delta`, `Bounds/Energy`,
      `Theorems`; `DoubleDescent/GramInverse`; `NTK/.../CrossKernel`) and rewraps lines. Searches
      for the limit step of the configuration-model files (a sequence `g (1/n)` with `g`
      continuous at `0`) found only unrelated limits (`HasDerivAt.tendsto_nat_mul_div_add_one`,
      `tendsto_cutoff_mul`), so it became `tendsto_of_eventually_eq_comp_one_div`
      (`ForMathlib/Analysis/SpecificLimits/InvNat.lean`), used three times. Generalizations done:
      (i) the loop, double-edge and cycle limits are stated for any family of `d`-regular
      configuration models along any filter (`Fin (2N) × Fin d` was a hypothesis in disguise;
      the proofs only use `|V_i| = n_i → ∞`), with `Pairing.card_eq_mul_of_regular` for
      `|H| = |V| d`; (ii) `Finset.sum_nonpos_of_forall_sum_piecewise_nonpos`, extracted from
      `integral_tilted_isingEnergy_mul_le`, holds for any dependent `∀ i, β i` over any ordered
      field, not only `V → ℤˣ` over `ℝ`; (iii) `Pairing.card_blocks_subset_parts` holds for any
      permutation `σ` of the index set, not only the cyclic one. Kept: the `rootedCycles` count is
      for a `d`-regular model (the general count is `∑_{v injective} ∏_i d_{v_i}(d_{v_i}-1)`; no
      caller needs it); `exists_pairwise_messages` is for the pairwise model of a factor graph
      (no other caller of the construction).
- [x] **R18. Difference quotients along `1/(n+1)`.** `HasDerivAt.tendsto_slope_one_div_add_one` lived in a
      measurability file; moved to `ForMathlib/Analysis/Calculus/SlopeNat.lean` next to the new scaling
      limit `HasDerivAt.tendsto_nat_mul_div_add_one`.
- [x] **R19 (kept). Potts on a general finite measure space.** All Potts statements take `Fintype Lambda`
      with counting measure; `potts_bethe` could take any finite measure `mu` on the colour space with the
      weights integrated against `mu`. Kept: the coloring problem has `q` colours and no caller needs more.
- [x] **R20. `q = 2` Potts versus Ising.** `neg_tanh_nat_mul_artanh_eq_ising` (`PottsIsing.lean`) shows the
      `q = 2` update `-tanh (n artanh (m tanh (beta/2)))` is the Chapter 4 cavity update (4.2) with
      `J = -beta/2`, so `ising_bp_iff` is the zero-field case of `cavityMagnetization_eq_tanh`.
- [x] **R21. Closed forms of the vertex sums.** Matching factors: `Finset.sum_pi_bool_card_le_one` and its
      pinned version `sum_pi_bool_card_le_one_pin` (`BoolPi.lean`), generic over any commutative semiring.
- [x] **R22. Scaling limits.** `HasDerivAt.tendsto_nat_succ_mul_div_add_one` (`SlopeNat.lean`) is used by
      `tendsto_ising_bp_map` and by the free-entropy limit `tendsto_ising_bethe_freeEntropy`.

## Chapter 7: denoising, estimation and Bayes optimal inference (plan, 2026-12-21)

Source: `/Users/qanguyen/Documents/obsidian/Zdeborova Statistical Physics source text.md`,
lines 3395--4080 (Sections 7.1--7.3, Exercises 7.1--7.3, Appendices 7.A and 7.B).

Duplicate searches (local `rg` over `LeanMachineLearning/`, `.lake/packages/TauCeti/TauCeti/`, and
`.lake/packages/mathlib/`; note `OctoSearchLean`, `LeanExploreSearch`, `MathlibSearch` and
`VerifyRepository` are unavailable in this session):
- Bayes' formula & posterior kernels: Mathlib's `ProbabilityTheory.posterior`,
  `compProd_posterior_eq_map_swap`, `posterior_comp_self`; Tau Ceti's
  `TauCeti/Probability/Kernel/Posterior.lean` (`posterior_apply_of_ne_zero`,
  `posterior_apply_eq_of_withDensity_eq_smul`, `ae_eq_posterior_of_mul_eq_mul`) and
  `TauCeti/Probability/Distributions/Gaussian/Conditional/BayesUpdate.lean`
  (`compProd_gaussianKernel_eq_swap`).
- MMSE / conditional expectation in $L^2$: Tau Ceti's
  `TauCeti/MeasureTheory/Function/ConditionalExpectation/L2.lean`
  (`integral_norm_sub_sq_eq_add_condExp`, `lintegral_eNorm_sub_sq_eq_add_condExp`,
  `isMinOn_iff_ae_eq_of_eq_integral_add`) and `TauCeti/Probability/Moments/CondVar.lean`.
- Median existence: LML's `ForMathlib/Probability/Median.lean` (`ProbabilityTheory.exists_median`).
- Stein's lemma: LML's `ForMathlib/Probability/Distributions/Gaussian/IntegrationByParts/GaussianStein.lean`
  (`integral_id_smul_gaussianReal_eq`, `integral_id_mul_gaussianReal_eq`).
- Differential entropy and KL divergence: Tau Ceti's
  `TauCeti/InformationTheory/DifferentialEntropy/Gaussian.lean`
  (`differentialEntropy_multivariateGaussian`,
  `klDiv_multivariateGaussian_eq_sub_differentialEntropy`) and
  `TauCeti/InformationTheory/KullbackLeibler/ChainRule.lean` (`klDiv_compProd_eq_add_lintegral`,
  `klDiv_compProd_right`).
- Gaussian tail / Mills ratio: Tau Ceti's
  `TauCeti/Probability/Distributions/Gaussian/MillsRatio.lean` and LML's `Gaussian/MillsRatio.lean`.
- Gaussian denoiser, posterior, Tweedie's formula (HUGE reuse discovered during search!):
  `TauCeti/Probability/ScoreBasedDiffusion/Denoiser/Basic.lean` (`gaussianPosteriorMeasure`,
  `denoiser`, `posteriorCov`, `hasFDerivAt_denoiser`, `denoiser_multivariateGaussian`,
  `posteriorCov_multivariateGaussian`, `denoiser_smul_dirac_add_dirac_neg`,
  `posteriorCov_smul_dirac_add_dirac_neg`) and
  `TauCeti/Probability/DenoisingDiffusion/Tweedie.lean` (`gaussianPosterior`,
  `gaussianPosterior_ae_eq_posterior`, `condDistrib_ae_eq_gaussianPosterior`,
  `condExp_ae_eq_denoiser`, `tweedie`, `tweedie_covariance`) and
  `ConditionalError.lean` (`tweedie_condExp_norm_sub_sq`).

### Additional duplicates / generalizations spotted during Chapter 7 search (2026-12-21)

- [ ] **D1 (duplicate).** `ForMathlib/InformationTheory/KullbackLeibler/CompProd.lean`:
      `klDiv_compProd_comap` duplicates `TauCeti.klDiv_compProd_comap`
      (`TauCeti/InformationTheory/KullbackLeibler/ChainRule.lean:161`). Compare statements and
      deduplicate.
- [ ] **D2 (overlap).** `ForMathlib/Probability/Distributions/Gaussian/IntegrationByParts/GaussianStein.lean`
      (`integral_id_smul_gaussianReal_eq`, `integral_id_mul_gaussianReal_eq`,
      `integral_id_mul_comp_affine_gaussianReal`) overlaps with
      `TauCeti/Probability/Distributions/Gaussian/IntegrationByParts/Basic.lean`
      (`integral_sub_smul_eq_smul_integral_deriv_gaussianReal`,
      `integral_mul_eq_integral_deriv_gaussianReal`, `integral_mul_comp_affine_gaussianReal`) and
      `Multivariate.lean` (`gaussian_integration_by_parts`). Compare hypotheses and keep one.
- [ ] **D3 (overlap).** `ForMathlib/Probability/Distributions/Gaussian/Tail/MillsRatio.lean` overlaps
      with `TauCeti/Probability/Distributions/Gaussian/MillsRatio.lean`. Compare statements.
- [ ] **D4 (generalization candidate for Tau Ceti).** `ForMathlib/Probability/Median.lean`
      (`exists_median`) and our new `ForMathlib/Probability/Bayes/Estimation.lean` (Nishimori,
      finite-measure MMAE, OBD) have no counterparts in Mathlib or pinned Tau Ceti.
- [ ] **D5 (generalization in Chapter 7 plan).** Reuse Tau Ceti's `denoiser`, `posteriorCov`,
      `gaussianPosterior`, `gaussianPosterior_ae_eq_posterior`, `denoiser_multivariateGaussian`,
      `denoiser_smul_dirac_add_dirac_neg`, and `hasFDerivAt_denoiser` on `EuclideanSpace ℝ ι`
      directly in `Channel.lean` and `IMMSE.lean` instead of redefining a scalar posterior or
      denoiser from scratch!

### Items, in source order

- [x] **K1. Section 7.1, 7.2.2 & 7.2.4: Bayes estimation (MMSE, MMAE, OBD) and Nishimori identity.**
      New file: `ForMathlib/Probability/Bayes/Estimation.lean`.
  - Nishimori identity (Theorem 13, (7.40)) on arbitrary `StandardBorelSpace Ω`, `[Nonempty Ω]`,
    measurable `Y`, probability prior `μ`, Markov kernel `κ`, Banach-space valued `E`, requiring
    only `Integrable` (no continuity or boundedness):
    `integral_posterior_pi_eq_integral_pi_succ`, `integral_posterior_pair_eq_integral_prod`,
    `integral_inner_posterior_mean_eq_integral_norm_sq` (overlap `m = q` on any real inner product
    space `E`), `integral_mul_posterior_mean_eq_integral_sq` (scalar `ℝ`).
  - MMSE (Theorem 10, (7.17)--(7.18)): reuse Tau Ceti's `integral_norm_sub_sq_eq_add_condExp` to
    give `integral_norm_sub_sq_condExp_le`, `integral_norm_sub_sq_eq_condExp_iff`, and
    `integral_sub_sq_condExp_eq_integral_condVar` (`MMSE = 𝔼[Var[X | m]]`).
  - MMAE (Theorem 11, (7.23)): `integral_abs_sub_median_le` (any probability measure on `ℝ` with
    `Integrable id μ`, handling atoms and non-unique medians without Leibniz rule) and
    `integral_abs_sub_condMedian_le` (joint law `μ ⊗ₘ κ`).
  - OBD (Theorem 12, (7.28)): `measureReal_ne_le_of_forall_measure_singleton_le` and
    `measureReal_ne_posterior_le_of_forall_le` (any countable discrete `Ω`, measurable `Y`).
  - Stein's lemma (Lemma 7): reuse `integral_id_mul_gaussianReal_eq`; add non-centered shift
    `integral_sub_mul_gaussianReal_eq` if missing.
- [x] **K2. Section 7.2.1, 7.2.3 & Exercise 7.1: Gaussian channel, posteriors, KL, mutual info,
      differential entropy.** *Done (2026-12-21): `Channel.lean`, `Posteriors.lean`, blueprint
      `thm:inference-zk:gaussian-channel`, `thm:inference-zk:scalar-posteriors`. Names differ from the plan below:
      see the blueprint. Generic additions: `multivariateGaussian_eq_withDensity_ofReal`,
      `snd_compProd_gaussianKernel_eq_conv`, `memLp_two_{fst,snd}_compProd_gaussianKernel`,
      `integrable_inner_compProd_gaussianKernel`, `integral_inner_compProd_gaussianKernel`.*
      New file: `ForMathlib/Probability/Distributions/Gaussian/Channel/Basic.lean`.
  - Section 7.2.1 posteriors for any `Fintype ι` (`N = card ι`) and `Δ > 0`:
    `posterior_rademacher_gaussianObs` (7.7),
    `posterior_gaussian_gaussianObs` (7.9, general prior `gaussianReal m u`),
    `posterior_gaussBernoulli_gaussianObs` (7.10, general weight `ρ ∈ [0, 1]`, fixing the missing
    `1 / (2 Δ (N + Δ))` exponent in the printed first denominator).
  - Section 7.2.3 on `EuclideanSpace ℝ ι` (any `Fintype ι`, generalizing scalar `ℝ`):
    `gaussianChannelZ μ lam y = ∫ x, exp (lam * ⟪x, y⟫ - lam * ‖x‖² / 2) ∂μ`,
    `gaussianChannelFreeEntropy μ lam = 𝔼_{Y} [log Z(lam, Y)]`,
    `gaussianChannelMutualInfo μ lam = (lam / 2) * 𝔼[‖X‖²] - F(lam)`,
    `rnDeriv_gaussianChannel_eq_Z`, `klDiv_gaussianChannel_eq_freeEntropy` (7.34),
    `klDiv_joint_gaussianChannel_eq_mutualInfo` (7.39, noting sign typo in (7.38)),
    `differentialEntropy_gaussianChannel_eq` (7.35, via Tau Ceti's `differentialEntropy`).
  - Exercise 7.1: `differentialEntropy_gaussianReal` (`(1/2) log (2 π e v)`),
    `mutualInfo_eq_differentialEntropy_sub` / finite chain rule, and
    `lintegral_differentialEntropy_gaussianKernel` (`H(Y | X) = (1/2) log (2 π e Δ)`, noting the
    printed typo `H(X | Y)`).
- [x] **K3. Section 7.2.5 & Exercise 7.3: I-MMSE theorem, second derivative, and convexity.**
      *Done (2026-12-21).* The earlier draft of `IMMSE.lean` (51 errors, never compiled) was replaced by a
      rewrite in the observation coordinate `y` for the scalar channel `Y = sqrt lam * x0 + z`
      (the vector `Channel.lean` uses `Y = X + N(0, 1 / lam)`, so `y_here = sqrt lam * y_there`).
      Files: `MeasureTheory/Integral/Parametric/DerivUnderIntegralCompact.lean`
      (`hasDerivAt_integral_of_continuousOn_of_ae_mem`: differentiation under the integral for a
      compactly supported finite measure, no domination bound), `Probability/Distributions/Gaussian/Moments/GaussianExpGrowth.lean`
      (`IsExpBdd` growth class, `integral_id_mul_sub_gaussianReal_eq` = Stein's lemma for `y * H y - K y`),
      `Gaussian/ScalarChannel.lean` (energy, `Z`, unnormalized moments `P_k`, law transfer
      `integral_prod_comp_add_eq_integral`) and `Gaussian/IMMSE.lean` (F, q, MMSE, I and all theorems below).
      Statements (all for a probability prior with `∀ᵐ x ∂μ, |x| ≤ R`, `0 < lam`):
      `hasDerivAt_scalarChannelFreeEntropy` (F' = q/2, (7.43)), `integral_mul_scalarChannelPosteriorMean_eq_overlap`
      (Nishimori), `scalarChannelMMSE_eq`, `hasDerivAt_scalarChannelMutualInfo` (I' = MMSE/2, (7.42)),
      `hasDerivAt_scalarChannelOverlap_posteriorVar` (q' = E[Var(x | Y)^2]), `convexOn_scalarChannelFreeEntropy`,
      `concaveOn_scalarChannelMutualInfo`. Blueprint `thm:inference-zk:immse`. Since 24 December the plain names are the versions for a finite second moment (`IMMSEFiniteMoment.lean`). Since 1 January these are the one-feature case of the separable channel, and the versions for bounded priors are deleted, except the overlap derivative.
      *Kept, with reasons:* bounded support (the book needs a finite second moment; that needs a
      truncation argument, no caller yet); the scalar prior (the vector version would need the matrix
      Stein lemma, and K4 only needs the scalar free entropy of Gaussian noise); Nishimori proved in
      coordinates, not via `Bayes/Estimation.lean` (`integral_posterior_eq_integral_compProd` takes a kernel
      and a `posterior`; unifying them through `ae_eq_posterior_gaussianObs_of_mul_eq_mul` is an open
      refactor). The draft's "Gaussian prior check" is dropped (unbounded prior, not covered).
      Original plan:
  - For any probability prior `μ` on `ℝ` with bounded support (`∀ᵐ x ∂μ, |x| ≤ R`):
    `hasDerivAt_gaussianChannelFreeEntropy` (`F'(λ) = q(λ) / 2`, (7.43)),
    `hasDerivAt_gaussianChannelMutualInfo` (`I'(λ) = MMSE(λ) / 2`, (7.42)),
    `hasDerivAt_gaussianChannelOverlap` (`q'(λ) = 𝔼[Var(X | Y)²]`, Exercise 7.3),
    `convexOn_gaussianChannelFreeEntropy` and `concaveOn_gaussianChannelMutualInfo`.
  - Also explicit vector/multi-observation specialization (or `EuclideanSpace ℝ ι` version) used by
    sparse vector denoising, and explicit Gaussian prior check `F_N(λ) = λ/2 - (1/2) log(1+λ)`.
  - Record in the comparison remark why bounded support is assumed (unbounded `MemLp id 2 μ` needs
    an extra truncation/monotonicity approximation not yet formalized).
- [x] **K4. Section 7.3 & Appendices 7.A--7.B: denoising a sparse vector.** *Done (2026-12-21), including the
      MMSE phase transition (`SparseVectorMMSE.lean`, see below). Split into `SparseVectorDenoising.lean` (811 lines) and
      `SparseVectorDenoisingAppendix.lean`. Generic additions: `integral_Iic_log_one_add_exp_le`,
      `integral_Ioi_log_one_add_exp_le`, `integral_prod_exp_mul_pi_gaussianReal`,
      `sum_card_filter_eq_sq_eq_card_filter_eq`; Mathlib's `integrable_comp_eval` and
      `Fintype.sum_eq_add_sum_subtype_ne` replaced hand-written blocks. Blueprint
      `thm:inference-zk:sparse-vector-free-entropy`, `thm:inference-zk:sparse-vector-decay`.*
      New file: `ForMathlib/Probability/Distributions/Gaussian/Channel/SparseVectorDenoising.lean`.
  - Any `Fintype ι` (`Nonempty ι`, `d = card ι`), `c > 0`, `Δ > 0`, specializing to `d = 2^N`,
    `c = N`:
    `sparseVectorPartition`, `sparseVectorFreeEntropy`.
  - Lower bound (Lemma 8, (7.59); source mislabels it "Upper bound"):
    `max (1 / (2 * Δ) - log d / c) 0 ≤ Φ_N(Δ)`.
  - Upper bound (Lemma 9, (7.62); source mislabels it "Lower bound"): conditional Jensen (7.63)
    and Lipschitz bound (7.66).
  - Free entropy limit (Theorem 15, (7.57)--(7.58)): `Φ_N(Δ) → max (1 / (2 * Δ) - α) 0` when
    `log d_N / N → α` (specializing to `d = 2^N`, `α = log 2`, `Δ_c = 1 / (2 * log 2)`).
  - MMSE phase transition (`MMSE_N → 1` for `Δ > Δ_c`; `MMSE_N → 0` for `Δ < Δ_c`): **done, proved
    directly** in `SparseVectorMMSE.lean` instead of through convexity and I-MMSE. Lower bound: the Bayes
    risk is at least `E[∑ w_i − max w_i]` with `w_i = exp (a y_i − a²/2)` (Cameron–Martin for one
    coordinate, `pi_gaussianReal_map_add_smul_single`), splitting at `y_i ≤ t`; upper bound: the threshold
    estimator `1{y_j > t}` with Gaussian Chernoff tails. Non-asymptotic forms
    `ofReal_sub_le_sparseVectorMMSE_of_lt`, `sparseVectorMMSE_le_of_gt`; limits
    `tendsto_sparseVectorMMSE_one`, `tendsto_sparseVectorMMSE_zero` for any family with `card → ∞`
    (`d = 2^N`, `a² = N/Δ`). New generic lemma `gaussianReal_withDensity_exp_mul_sub`
    (`N(0,1).withDensity (exp (a g − a²/2)) = N(a,1)`), which also shortened
    `integral_gaussianReal_add_const_eq_smul`. Blueprint `thm:inference-zk:sparse-vector-mmse`.
  - Appendix 7.A (Lemma 10): exponential decay `N * Φ_N(Δ) ≤ exp (-K * N)` (eventually) for ALL
    `Δ > Δ_c`, fixing the printed proof bug in (7.75)--(7.77) (which only worked for `Δ > 3/(2 log 2)`
    when bounding `P(Z > b) ≤ exp(-b²/2)` with `b` negative).
  - Appendix 7.B: exact replicated moment identity (7.89) for all `n : ℕ`, `Fintype ι`, `c > 0`,
    `Δ > 0`, plus the exact counts/exponents of the three replica-symmetric classes (noting the
    printed `n²/Δ` vs `n²/(2Δ)` typo and the sign typo in (7.92)).
- [x] **K5. Exercise 7.2.** *Recorded as not formalized (the three posteriors are, K2).* Simulation and plotting of Rademacher, Gaussian, and Gauss--Bernoulli
      estimators; not formalized (recorded in blueprint).
- [x] **K6. Blueprint & verification.** *Done (2026-12-21): nodes for K1--K4, two comparison remarks, the errata remark with all eight items. Earlier partial note (2026-12-21, review): subsection "7. Chapter 7:
      Bayes-optimal point estimation and the Nishimori identity" of `inference_zdeborova.tex` with
      `thm:inference-zk:nishimori`, `mmse`, `mmae`, `obd`, the comparison remark
      `rem:inference-zk:chapter7-estimation-comparison` and the errata remark `rem:inference-zk:chapter7-errata`
      ((7.18), (7.22)), and the 13 K1 names in `lean_decls`. Missing: nodes for K2 (`Channel.lean`,
      `Posteriors.lean`), K3, K4, the remaining errata (items 1, 4--8 below), and the final verification.*
      Original item: Add Chapter 7 subsection, four-question comparison remark,
      and errata remark (`rem:inference-zk:chapter7-errata`) to
      `blueprint/src/chapters/inference_zdeborova.tex`, update `blueprint/lean_decls`, run
      `lake build`, `lake lint -- <changed>`, `check_blueprint_uses.py`, `check_blueprint_decls.py`.

### Review of the last ten commits `11056d99..642ff38b` (2026-12-21, after `642ff38b`)

Written for: the runner who continues Chapter 7. Method: `git show --stat` of the ten commits, a build of
the five Chapter 7 modules, `len.py`/`haves.py` scans, and four Octo searches
(`["repo:anhhuyalex/LML"]`, served revision `9a4e143a`, older than the working tree): "conditional
expectation minimizes mean squared error", "the median minimizes the expected absolute deviation",
"differential entropy of a Gaussian", "posterior of a signal observed through Gaussian noise is the
prior tilted by exp(linear - quadratic)", plus "integral over a finite product measure splits as an
iterated integral over one coordinate", "log of one plus exponential bound" and "derivative of the
expected log partition function in the SNR equals half the overlap". Octo works in this session (the
plan's statement that it is unavailable is out of date).

*What the commits did.* Seven commits are the Chapter 6 completion and the Tau Ceti deduplication of this
session (`563d6b63`, `c3b2eafa`, `ab42e448`, `1b9248dd`, and the three before): they follow the plan (G22--G38
done, G31b partly). Three commits are Chapter 7: `39570819` (K1, `Bayes/Estimation.lean`), `f1172e4e` (K2:
`Gaussian/Channel.lean`, `Gaussian/Posteriors.lean`; K4: `SparseVectorDenoising.lean`; it also deleted
`card_finPairs` as trap 10 requires and created `docs/TauCeti_improvement_candidates.md`) and `642ff38b` (K3,
`Gaussian/IMMSE.lean`, and a rewrite of the other two files).

*Findings, most serious first.*
1. **Four of the five Chapter 7 files are not in `LeanMachineLearning.lean`**: `Channel`, `Posteriors`,
   `SparseVectorDenoising` and `IMMSE` (`lake exe mk_all --check` fails). CI's whole-library import and
   `lake lint` never see them. Register each as soon as it compiles (portkey trap 1).
2. **`SparseVectorDenoising.lean` does not compile and contains `sorry`; `IMMSE.lean` contains `sorry`.**
   `lake build` of the module reports 12 errors between lines 706 and 841 (unknown identifiers
   `probReal_le_one`, `Iic_disjoint_Ioi`, `IsGaussian.integrable_id.const_mul`, `Function.neg_atTop`,
   `measureReal_Ici_gaussianReal_le` with a wrong argument name, and failed `rw`s). `sorry` at
   `SparseVectorDenoising.lean:515, 516, 543, 544` and `IMMSE.lean:272, 273, 282`
   (`scalarChannel_overlap_eq_mmse_identity`). The tree is committed automatically, so work in progress
   belongs in a scratch `module` file outside `LeanMachineLearning/` until it compiles and is sorry-free.
   K3 and K4 stay unticked.
3. **Not in the blueprint or `lean_decls` at all** (K6): no Chapter 7 node, no `\zksource{Chapter 7, ...}`, no
   four-question comparison remark, and the eight errata of the plan are not in a `rem:` yet. For K1, which is
   registered and builds, this is the only step missing: write the nodes now.
4. **Duplicates and generalizations found (add as to-do items; none was done).**
   - D6. `SparseVectorDenoising.lean:302` `integral_pi_split_coord` (private) re-proves what
     `MeasureTheory.integral_pi_snoc`, `integral_integral_pi_snoc` (`Integral/PiSnoc.lean`) and
     `integral_pi_eq_integral_integral_piEquivPiSubtypeProd_symm` (`Constructions/PiSubtypeProd.lean`) say.
   - D7 (done for `abs_log_sparseVectorPartition_le`/`abs_log_sparseVectorNullZ_le` through the new
     `abs_log_inv_card_mul_sum_exp_le`; the `max`/`log d` bounds are proved by Jensen on the planted term, which
     `max_le_inv_mul_log_sum_exp` does not give, so they stay). The bounds of the sparse-vector free entropy by `max` and `+ log d` (`max_sub_le_sparseVectorFreeEntropy`,
     `sparseVectorFreeEntropy_le_log_one_add_exp_add`, `abs_log_sparseVectorPartition_le`) should come from
     `log_sum_mem_Icc_sup'_log`, `max_le_inv_mul_log_sum_exp` and `abs_log_sum_exp_sub_le_of_forall`
     (`Analysis/SpecialFunctions/LogSumExp*.lean`): `sparseVectorPartition` is a finite sum of exponentials.
   - D8. `Posteriors.lean` redoes the completing of the square of a Gaussian times an exponential
     (`gaussianPDFReal_mul_exp_obs`, `posterior_gaussian_gaussianObs`). Reuse `gaussianPDF_zero_one_mul_exp`
     (`Gaussian/ChangeOfVariables.lean`), `volume_tilted_mul_sub_mul_sq_eq_gaussianReal`
     (`Convex/LogConcaveMarginal.lean`), `pi_gaussianReal_tilted_eq` (`Gaussian/TiltedQuadraticShift.lean`) and
     Tau Ceti's `denoiser_multivariateGaussian` and `gaussianPosterior_ae_eq_posterior` (D5 of the plan:
     `Channel.lean` imports `TauCeti...Tweedie` but `Posteriors.lean` does not).
   - D9. `integral_sub_integral_sq_le_integral_sub_const_sq` (`Moments/Variance.lean`) is
     `integral_norm_sub_sq_condExp_le` for the trivial sigma-algebra: derive it or state the general one only.
   - D10. `integral_sub_sq_condExp_eq_integral_condVar` and `integral_norm_sub_sq_condExp_le`
     (`Bayes/Estimation.lean`) are two-line wrappers around `condVar`/`integral_condExp` and Tau Ceti's
     `integral_norm_sub_sq_eq_add_condExp`; `integral_norm_sub_sq_eq_condExp_iff` may be Tau Ceti's
     `isMinOn_iff_ae_eq_of_eq_integral_add`. Keep a wrapper only if the blueprint cites it as the source
     result (Theorem 10); otherwise delete it and cite Tau Ceti.
   - D11. The I-MMSE derivative is the Gaussian interpolation derivative already proved for the Talagrand
     chapters (`hasDerivAt_integral_mul_exp_comp_add_gaussianReal` in `Gaussian/LogSmoothing.lean`;
     `hasDerivAt_skCoupledFreeEnergy`, `hasDerivAt_integral_log_integral_exp_field_q_eq_neg_half`). Use the
     first for the differentiation under the integral in `IMMSE.lean` rather than a new parametric
     argument.
5. **Hypotheses against the book (task 3).** `IMMSE.lean` assumes a bounded prior, `|x| <= R` a.e.; the
   book needs a finite second moment (the plan records this, keep that remark and add the weakening to
   `MemLp id 2 mu` as an item). `posterior_gaussBernoulli_gaussianObs` assumes `0 < rho < 1`, while the plan and
   the book allow `rho` in `[0, 1]` (the endpoints are Dirac masses): extend or record. `DecidableEq iota` is
   assumed but unused in `gaussianChannelZ_def`, `gaussianChannelZ_pos` and
   `measureReal_exists_ne_ge_le_sparseVector` (two copies); the linter warns, delete it. Nothing assumes a
   hypothesis that the book derives.
6. **Portkey conventions.** No `set_option`, numeric projections or underscore binders; the `foo_def` lemmas
   exist for every definition (good). To fix: 13 lines over 100 characters (`Channel.lean:391`,
   `SparseVectorDenoising.lean` at 191, 277, 425, 546, 569, 753, 785, 798, 805, 807, 833, 840); proofs over 50
   lines: `klDiv_compProd_gaussianKernel_eq_mutualInfo` (101, with `have`s of 21 lines),
   `mul_sparseVectorFreeEntropy_le_exp_neg` (103, `hI2` of 54 lines), `sparseVectorFreeEntropy_le_integral_log_one_add_exp`
   (78), `integral_pow_sparseVectorPartition` (77), `posterior_gaussian_gaussianObs` (71),
   `integral_log_sparseVectorPartition_eq_mul_log` (70), `scalarChannelZ_pos_and_abs_moment_le` (68),
   `integrable_exp_mul_log_sparseVectorNullZ` (65), and `hdom` (53 lines), `hpt` (48) in
   `SparseVectorDenoising.lean`; split them. Deprecated names (`dif_pos`, `dif_neg`, `if_neg`,
   `MeasureTheory.Measure.add_apply`, `smul_apply`) and about ten unused `simp` arguments
   (`Posteriors.lean:73-75, 439`, `Channel.lean:134, 221`, `SparseVectorDenoising.lean:360, 503, 721`) are
   reported by the build. `Channel.lean` lacks a `## References` or `## Main results` heading (one of the two).
   No Q1--Q5 lines were written for any new declaration.

*What was done in review.* The plan's K1 is ticked and correct; K2 is correctly unticked (Channel and
Posteriors build but are unregistered). Nothing in the Chapter 7 files was edited by the reviewer, because
the author may be working in them.

### Second review: commits `5a44e980..7f329119` (2026-12-21, 17:37)

Written for: the runner who continues Chapter 7. Build of the five Chapter 7 modules at `7f329119`; the
scans of the first review rerun; Octo as in the first review (no new queries were needed).

*Progress since the first review.* The four files are registered (`ba830c71`, `7f329119`;
`mk_all --check` passes). `Channel.lean` and `Posteriors.lean` build without warnings and `Posteriors.lean` was
split from `Channel.lean`. `SparseVectorDenoising.lean` has no `sorry` and builds, with eight over-long lines.
`IMMSE.lean` now has the derivative of the free entropy, mutual information and overlap, and convexity and
concavity, with no `sorry`. The Gauss--Bernoulli posterior takes the prior as the mixture
`(1 - rho) delta_0 + rho N(0, 1)` (the endpoints are allowed). D6 is partly done: the file uses Mathlib's
`measurePreserving_piEquivPiSubtypeProd`, but keeps its own `splitCoordEquiv`.

*Findings.*
1. **The committed tree does not build.** `IMMSE.lean` (registered) has 51 compile errors from line 76 on
   (`Function expected`, failed `rw`, unsolved goals, a placeholder that cannot be synthesized), so the root
   build, `lake lint`, `checkdecls` and CI fail at `7f329119`. The file was being edited at the time of review
   (modified at 17:36), so the reviewer did not touch it. Rule: a file is registered only when it compiles;
   develop in a scratch `module` file and copy it in when it builds, because every saved state is committed.
2. **Size and proof length.** `IMMSE.lean` has 1110 lines and `SparseVectorDenoising.lean` 1026 (new files
   have at most 1000). Proofs of 182 (`hasDerivAt_scalarChannelOverlap`), 161
   (`hasDerivAt_scalarChannelFreeEntropy`), 113 (`sparseVectorFreeEntropy_le_integral_log_one_add_exp`), 88
   (`klDiv_compProd_gaussianKernel_eq_mutualInfo`), 84 (`gaussianObs_joint_swap_apply_prod`,
   `integral_pow_sparseVectorPartition`), 81, 80, 78, 78, 71 lines; `have`s of 92 (`hpt`), 53 (`hdom`), 45
   (`hsum_int`), 35, 34, 33 lines. The two derivative proofs repeat one domination argument (`hdom`: a
   bound by `R (R + |z| / (2 sqrt (lam / 2))) + R^2 / 2`): state it once as a lemma over the integrand and
   apply it twice. The pattern "free entropy, overlap, mutual information" is the same differentiation
   under the integral three times; a general lemma `HasDerivAt (fun lam => integral of F lam) ...` with an
   integrable bound on the `lam`-derivative (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`, or
   `LogSmoothing.hasDerivAt_integral_mul_exp_comp_add_gaussianReal`) removes most of the length.
3. **Still open duplicates from the first review:** D7 (the `log` of a finite sum of exponentials bounds:
   `SparseVectorDenoising.lean` does not use `log_sum_mem_Icc_sup'_log`, `max_le_inv_mul_log_sum_exp` or
   `abs_log_sum_exp_sub_le_of_forall`), D8 (`Posteriors.lean` does not use `gaussianPDF_zero_one_mul_exp`,
   `volume_tilted_mul_sub_mul_sq_eq_gaussianReal` or Tau Ceti's `gaussianPosterior`), D9/D10 (the two wrappers
   of `Estimation.lean` and `integral_sub_integral_sq_le_integral_sub_const_sq`, which is used in
   `FreshFieldSecondOrder.lean` and `InterpolationReplica.lean`: derive it from
   `integral_norm_sub_sq_condExp_le` with the trivial sigma-algebra, or keep one), D11 (`IMMSE.lean` imports
   only `GaussianStein`, not `LogSmoothing`).
   - D12. `integral_posterior_pi_eq_integral_pi_succ` and `integral_posterior_pair_eq_integral_prod`
     (`Estimation.lean`) are one-line applications of `integral_posterior_eq_integral_compProd` with a
     different shape of `f`: they are wrappers in the sense of the portkey rule. Keep them only because the
     blueprint cites them as the named replica forms of (7.40); otherwise state the one general lemma.
4. **Hypotheses.** `IMMSE.lean` keeps the bounded prior `|x| <= R` a.e. in every theorem (`hR`, `hsupp`).
   The book only needs a finite second moment (its (7.42)--(7.43) are derived for such priors and the Gaussian
   prior example is covered); state the theorems for `MemLp id 2 mu` (domination by `x^2` and `|x| |z|` in place of
   `R`), or record in the blueprint comparison remark why the bounded case is the formalized one. No
   hypothesis is a conclusion of the book.
5. **Blueprint.** Still no Chapter 7 node, `lean_decls` entry or comparison remark (K6); the last blueprint
   edit is `ab42e448`. Do it for K1 and the finished files first; do not wait for `IMMSE.lean` to compile.
6. **Conventions.** Eight lines over 100 characters in `SparseVectorDenoising.lean` (133, 539, 547, 824, 863,
   931, 985, 992) and eleven in `IMMSE.lean` (664, 714, 913, 953, 956, 972 `rw` already closes the goal, 992, 1001,
   1006, 1034, 1081, 1089); no Q1--Q5 lines yet.

### Source-versus-Lean errata spotted before formalizing Chapter 7
1. (7.10) Gauss--Bernoulli posterior: first denominator drops `/ (2 Δ (N + Δ))` in the exponent;
   Figure 7.2.2 caption says "Gaussian prior" instead of "Gauss-Bernoulli prior".
2. (7.18) `Var_{P_{X|Y}}[X]` omits the outer expectation `𝔼_Y`.
3. (7.22) Optimal denoiser writes `X + R + Σ Z` instead of `X + Σ Z` at observation `R`.
4. (7.38) Middle equality writes `+F` instead of `-F_N`.
5. Lemma 8 and Lemma 9 swap the titles "Upper bound" and "Lower bound".
6. Exercise 7.1 writes `H(X | Y) = (1/2) log (2 π e Δ)` instead of `H(Y | X)`.
7. Appendix 7.A (7.75)--(7.77): `b = √(N Δ) f (1 - ε) - √(N / Δ)` is negative for
   `Δ ∈ (1/(2 log 2), 3/(2 log 2))`, so `P(Z > b) ≤ e^{-b²/2}` does not apply; also (7.69) drops
   `1/N` and writes `x²`, (7.70) drops `(1 - ε)`, (7.77) writes `e^{-ε N}` instead of `e^{-ε f N}`.
8. Appendix 7.B: case 1 writes `n²/Δ` instead of `n²/(2Δ)`; (7.92) flips the sign to
   `log 2 - 1/(2Δ)`; (7.93) writes `𝔼 Z^n = 0` instead of `(1/(nN)) log 𝔼 Z^n → 0`.

### Chapter 7 closing status and remaining refactors (2026-12-21)

All of K1--K6 are ticked. What was *kept* and why (Task 2/3 audit):
- `IMMSE.lean` assumes a bounded prior (`∀ᵐ x ∂μ, |x| ≤ R`): the book needs only a finite second moment; the
  weakening needs a truncation argument and no later result uses it. It is scalar: the vector version needs the
  matrix Stein lemma and nothing else needs it.
- `Channel.lean`: the hypothesis `Integrable (log Z)` is now derived from `MemLp id 2 μ`
  (`integrable_log_gaussianChannelZ`, with the bounds `log_gaussianChannelZ_le`, `neg_le_log_gaussianChannelZ`) and removed from (7.35)
  and (7.39). It stays only in (7.34), which has no moment hypothesis.
- `posterior_gaussBernoulli_gaussianObs` assumes `0 < ρ < 1`; the book allows `ρ ∈ [0, 1]`. The endpoints are the
  point mass and the Gaussian posterior (`posterior_gaussian_gaussianObs`); a two-line corollary is open.
- Scalar `ScalarChannel.lean` uses the observation `Y = √λ x₀ + z`; `Channel.lean` uses `Y = X + N(0, Δ I)`. Unify
  through `y_scalar = √λ y_channel` if a vector I-MMSE is ever needed (the MMSE phase transition did not need it).
- The scalar Nishimori identity (`integral_mul_scalarChannelPosteriorMean_eq_overlap`) is proved in the
  observation coordinate `Y = sqrt(lam) x0 + z` by `field_simp` (15 lines). Going through
  `Bayes/Estimation.lean` (`integral_mul_posterior_mean_eq_integral_sq`) would first need the scalar channel as a
  Markov kernel and the identification `kappa†mu y = mu.tilted (scalarChannelEnergy lam y)` almost everywhere,
  which is longer than the direct proof. *Kept: no gain.*
- `integrable_comp_eval` (Mathlib) replaced hand-written coordinate-integrability blocks in `CompoundMean`,
  `RareEventTotalCount`, `PiLogIntegralExpSum`, `PoissonCloudLogPartition`, `IndependentEnergyTerms`,
  `WishartLogDet`, and in the Chapter 7 files. The remaining occurrences of
  `(measurePreserving_eval ...).integrable_comp_of_integrable` in the spin-glass files are one-line uses that
  need the measure-preserving map for other purposes in the same proof; *kept, rewrite only when touched.*
- Done in the last pass: `abs_log_inv_card_mul_sum_exp_le` (new, `Analysis/SpecialFunctions/LogSumExp.lean`,
  `|log ((card a)⁻¹ ∑ exp u)| ≤ sup |u|`) replaced two copies of a 30-line argument in
  `SparseVectorDenoising.lean` and *sharpened* both bounds (the term `log d` is gone from
  `abs_log_sparseVectorPartition_le` and `abs_log_sparseVectorNullZ_le`); Mathlib's
  `measurePreserving_funUnique` replaced the 16-line `h2` of `measurePreserving_splitCoordEquiv`;
  `Real.tendsto_sqrt_atTop` replaced `hsqrt_top`; `toNNReal_eq_zero` replaced the two nonzero-variance
  lemmas of `Posteriors.lean`; two generic `ENNReal` odds-weight identities
  (`ofReal_mul_one_add_ofReal_mul_ofReal_one_div[_inv]`, private) replaced `h1`/`h2`;
  `rpow_neg_one_div_two_eq_inv_sqrt` (private) replaced the two `hpow` blocks in `Channel.lean`;
  all proofs of the Chapter 7 files are at most 50 lines, the longest `have` is 16 lines (`hpdf`, `Channel.lean`),
  and no `nlinarith` is left.

The MMSE phase transition of Section 7.3 is formalized (`SparseVectorMMSE.lean`, above). Open items: the
Exercise 7.2 simulations are numerical experiments and are not formalizable; the optional generalizations
listed above remain. `VerifyRepository` was not available.
Trap added: an unanchored `str.index` in a scripted edit duplicated half of `Posteriors.lean`; anchor every
slice after the declaration being edited.


## Chapter 8: the spike model, low-rank matrix factorization (plan, 2026-12-21)

Source: `Zdeborova Statistical Physics source text.md`, lines 4081--4618 (8.1 setting, 8.2 posterior as a partition
sum, 8.3 replica computation, 8.4 rigorous proof by Guerra interpolation, 8.5 Exercises 8.1--8.2). The theorem to
reach (the end of 8.4):
`lim (1/N) E log Z_B = max_m [Φ_den(λ m) − λ m²/4]`, where `Φ_den` is the scalar denoising free entropy
(`scalarChannelFreeEntropy`, `IMMSE.lean`).

**Status (2026-12-21, evening).** Done and building (no `sorry`): the spike model and its Gaussian-channel
posterior (`Gaussian/SpikeModel.lean`, `SignalChannel.lean`), and the **Guerra lower bound at the level of the generic
channel**: `SeparableChannel.lean` (observation `Y_k = a_k u_k(ξ) + z_k`, any standard Borel prior `ν`, any finite
`K`, bounded features; main result `hasDerivAt_separableFreeEntropy`: `d/dr F = ∑_k a_k a_k' E⟨u_k⟩²` after
Nishimori), `ForMathlib/MeasureTheory/Integral/Replica/TwoReplicaOverlap.lean` (the two-replica overlap identity and
`sum_sum_sq_integral_mul_sub_nonneg`), and `SpikeGuerra.lean` with the main theorem
`separableFreeEntropy_spike_zero_sub_le`: `F(θ=0) − λ N m²/4 ≤ F(θ=π/2)` for `K = SymPairs ι ⊕ ι`, features
`x_i x_j` and `x_i`, strengths `(√(λ/N) sin θ, √(λ m) cos θ)`, bounded prior, `λ, m ≥ 0`. It is proved with the
angle `θ` (so no `√t` endpoint problem) and **has no remainder**: the diagonal terms of the pair sum have the
favourable sign (`two_mul_sum_symPairs_eq`), so the book's `O(1/N)` of (c) is not needed (L3/L4 below are therefore
done in this form). The two endpoints are identified in `SpikeEndpoints.lean`. The Guerra material is new: the other
`Guerra*` files (`RandomFieldIsing/GuerraInterpolation`, `Talagrand/GuerraReplicaSymmetric/SKGuerraBound`,
`Panchenko/ParisiFormula/GuerraBound`, `Perceptron/ParisiFormula/*`) treat different models (Ising fields, SK, spin
trees), none is a Gaussian-channel/Nishimori interpolation; they share only the cavity-path derivative.

**Upper-bound progress.** The fixed-signal angular derivative and overlap-bin endpoint
comparison are proved. For a finite nonzero reference measure carried by a bin of radius
`ε` about `m ≥ 0`, the matrix endpoint is at most the scalar endpoint minus
`λNm²/4` plus `λNε²/2 + λR⁴/2`. The blueprint proposition is
`prop:inference-zk:spike-fixed-overlap`. See the L5 plan for the remaining endpoint,
concentration, negative-bin, and limit steps.

**Existing infrastructure to reuse (found with Octo and `rg`, 2026-12-21; do not write second copies).**
- Vector Gaussian channel, posterior, KL identity, `integrable_log_gaussianChannelZ`: `Gaussian/Channel.lean`.
  The spike-Wigner observation `Y_{ij} = √(λ/N) x_i x_j + ξ_{ij}` (`i ≤ j`) is this channel for the pushforward
  of the prior under `x ↦ (√(λ/N) x_i x_j)_{i≤j}`, so the posterior and the Nishimori identity
  (`Bayes/Estimation.lean`, `integral_mul_posterior_mean_eq_integral_sq`) apply without new proofs.
- Scalar denoising and I-MMSE: `ScalarChannel.lean`, `IMMSE.lean` (`hasDerivAt_scalarChannelFreeEntropy`,
  `scalarChannelOverlap`, `scalarChannelMMSE`).
- The Gaussian-interpolation derivative of the expected log-partition function,
  `MeasureTheory.hasDerivAt_integral_log_partition_cavity_path` (`Gibbs/LogPartitionCavity.lean`): Gaussian
  coefficients `s_k(r)` (here `√(tλ/N)` on the pair noises `ξ_{ij}` and `√((1−t)λm)` on the site noises `ω_i`) and
  deterministic coefficients `c_j(r)` (the `λ`-terms of (8.11)); the Gaussian integration by parts of the book's
  step (b) is inside it. Also `hasDerivAt_integral_log_partition_temperature` (`Gibbs/TemperatureDerivative.lean`)
  and the trigonometric path (`Gaussian/Interpolation/LogPartition.lean`). It needs bounded features
  (`|X_k a| ≤ B`), i.e. a **prior with bounded support**: the same hypothesis as `IMMSE.lean`; record it in the
  comparison remark (the book assumes only enough moments).
- Gaussian integration by parts: Tau Ceti `TauCeti.Probability.gaussian_integration_by_parts`,
  `integral_mul_eq_integral_deriv_gaussianReal`, and LML `Gibbs/Gaussian/IntegrationByParts*.lean`. Do not add
  a third copy.
- Finite sums over pairs `i ≤ j` or `i < j`: `sum_filter_lt_add_swap`, `sum_sum_offDiag_eq_two_sum_lt`
  (`ForMathlib/Algebra/BigOperators/OffDiag.lean`, any finite linear order), `SpinGlasses.FinPairs` (`Fin N`
  only; its cardinality is Tau Ceti's `card_finStrictUpper`). The identity (b) of 8.3,
  `∑_{i≤j} a_i a_j = ½ (∑ a_i)² + ½ ∑ a_i²`, is `sum_filter_lt_add_swap` plus the diagonal.
- Product structure of problem A: `IndependentEnergyTerms.lean`, `PiLogIntegralExpSum.lean`, `integral_comp_eval`.
- Concentration of the log-partition function under Gaussian disorder (needed by the upper bound below):
  `Moments/GaussianLogSumExpConcentration.lean`, `Moments/GaussianConvexConcentration.lean`,
  `Moments/LogConcave/Concentration.lean`, and Tau Ceti `Probability/Concentration/Poincare/Gaussian` (search it).

**Duplicates and generalizations spotted while planning (to do or to record).**
- `Fin N`-only pair lemmas (`SpinGlasses.sum_fin_symm_eq_diag_add_two_sum_finPairs`, `sum_finPairs_eq_half_sym`,
  `sum_sq_finPairs_eq_half_sym`) are special cases of the `LinearOrder ι` lemmas of `OffDiag.lean`; the spike
  model needs `i ≤ j` on an arbitrary finite index type, so state the pair sums once for `[Fintype ι] [LinearOrder ι]`
  and re-derive the `FinPairs` ones from them (check every caller before deleting).
- The scalar channel (`y = √λ x + z`) and the vector channel (`Y = X + N(0, Δ I)`) are two developments of one
  object (recorded under "Chapter 7 closing status"); Chapter 8 mixes both, so state the interpolation lemma for
  one Gaussian channel with a signal map `g : X → (E → ℝ)` and a side channel, and instantiate it for the Wigner
  spike (`E` = pairs), the Wishart spike (`E = M × N`) and the scalar side channel. Do this only if the
  instantiations are shorter than one specialized proof; otherwise record why.
- `integral_comp_eval`-style coordinate lemmas: use Mathlib's, not new ones.

**Refactoring to do (found by Octo while writing L3/L4; each is a small, safe cleanup, do them before L5).**
- [x] *Done: my `integrable_of_measurable_of_abs_le` duplicated `integrable_of_measurable_bound` (`IntegrableOfBound.lean`); deleted, the inline blocks in `SeparableChannel.lean` use it. `SignalChannel.lean` now uses `integral_exp_pos_of_ae_le` for its exponential energies. The vector-spin edits remain open.* `integrable_of_measurable_bound` replaces the inline `Integrable.mono'` +
  bounded-measurable pattern in `SeparableChannel.lean` (about 6 places), `SignalChannel.lean`, and the `hRint`
  blocks of `VectorSpins/FreeEnergy/{LogPartition,Stationarity}.lean`; apply it (or move it next to
  `integrable_integral_of_bound`, `IntegrableOfBound.lean`, if that file is the better home).
- [x] `integrable_integral_separablePosterior` uses `integrable_integral_of_bound` with the
  zero-or-probability instance of tilted measures. The observable bound suffices, including on
  an empty signal space, so the separate nonnegativity premise was dropped.
- [ ] I-MMSE derivative `hasDerivAt_scalarChannelFreeEntropy` is the `K = Unit`, `a r = √r`, `u = id` case of
  `hasDerivAt_separableFreeEntropy`; re-derive it from the separable one (delete the longer proof) if the result is
  shorter, and then relax I-MMSE's bounded prior only once, in the separable lemma.
- [ ] The cavity-path boilerplate (`hRint/hRcont/hRb/hRz`, about 100 lines each) is repeated in
  `VectorSpins/FreeEnergy/{LogPartition,Stationarity}.lean` and `SeparableChannel.lean`: extract one generic
  Gibbs-ratio helper next to `Gibbs/LogPartitionCavity.lean`.
- [x] *Done for `Variance.lean`: `integral_prod_sum_mul_eq_sum_sq_integral_of_integrable` was already general; the bounded version and the second-moment version in `TwoReplicaOverlap.lean` were two-line consequences of it; the bounded version had no caller left and is deleted (23 December). Open: `GramKernel.lean`'s `EuclideanSpace` version.* `MeasureTheory.integral_prod_sum_mul_eq_sum_sq_integral` (`Moments/Variance.lean`, finite `α`) and
  `integral_prod_inner_eq_sum_sq_integral_apply` (`GramKernel.lean`, `EuclideanSpace`) are the same statement as
  `integral_prod_sum_mul_eq_sum_sq_integral_of_bounded` for a general measurable space: keep the general one,
  derive or delete the others (check callers).
- [ ] Convention fixes in the new files: proofs over 50 lines (`hasDerivAt_integral_separableLogZ`,
  `hasDerivAt_integral_integral_separableLogZ`, `integral_integral_separable_term_eq`), ≤ 15-line `have`s; docstring of
  `SpikeModel.lean` mentions `ae_eq_posterior_gaussianSignal` as if local.
- *Generality, kept on purpose:* `α` arbitrary standard Borel and `K` arbitrary finite (no `ℝ^N`); bounded features
  (the cavity lemma needs them), `StandardBorelSpace α` (Nishimori), `λ, m ≥ 0` (square roots), `Nonempty ι`.
  The derivative-plus-overlap argument works for any two separable channels, so the Wishart spike (`ι₁ × ι₂` pairs)
  is the same proof with other features; add it only when L6 needs it.

- [x] **L1. Model and posterior (8.1, 8.2).** Index type `ι` with `[Fintype ι] [LinearOrder ι]` (`N = card ι`), a
  probability measure `μ` on `ℝ`, `x* ~ μ^ι`, `ξ_{ij}` i.i.d. `N(0,1)` for `i ≤ j` (diagonal included, as in the
  source), `Y_{ij} = √(λ/N) x*_i x*_j + ξ_{ij}`. Prove the posterior (8.2) as a tilted measure of the prior with
  energy `∑_{i≤j} [−λ/(2N) x_i² x_j² + √(λ/N) y_{ij} x_i x_j]`, and the Wishart-spike version (rectangular `M × N`,
  two priors) from the same channel lemma. No new definitions that only rename a Mathlib object.
- [x] **L2. Dictionary with Chapter 7.** *Done: `integral_log_spikeScalarZ_div_eq` (`SpikeModel.lean`) and `separableFreeEntropy_site_eq_mul` (`SpikeEndpoints.lean`).* `Φ_den(s) = scalarChannelFreeEntropy μ s` (check the normalization: the
  printed (8.4) has "−λ/2 x*" where the derivation gives `−λ/2 x²`); `E (1/N) log Z_A(m) = Φ_den(λ m)` for the
  `N` parallel scalar problems of (8.5)--(8.8).
- [x] **L3. Interpolation identity (8.11)--(8.15) at finite `N`.** `Z_t` for `H_t = H_A^{(1−t)} + H_B^{(t)}`,
  `Z_0 = Z_A`, `Z_1 = Z_B`. Apply `hasDerivAt_integral_log_partition_cavity_path` on `(0,1)` (condition on `x*`, which
  is independent of the Gaussians, and integrate afterwards); `√t` and `√(1−t)` are not differentiable at the
  endpoints, so use continuity of `t ↦ E log Z_t` on `[0,1]` and the fundamental theorem of calculus with the
  derivative on `(0,1)` only. Then Nishimori (`Bayes/Estimation.lean`) turns the `x*`-dependent terms into replica
  overlaps. Result: the exact finite-`N` formula
  `Φ_N(λ) = Φ_den(λ m) − λ m²/4 + (λ/4) ∫₀¹ E⟨(Q − m)²⟩_τ dτ + R_N`, `|R_N| ≤ C λ / N`, with `Q = (1/N) ∑ x_i^{(1)} x_i^{(2)}`
  and `R_N` the diagonal terms the book drops in (c); state `R_N` explicitly, not as `O(1/N)`.
  *Done in the angle form with no remainder (`SpikeGuerra.lean`, see Status).*
- [x] **L4. Lower bound (8.4, "Lower bound by Guerra's interpolation").** From L3, for every `m ≥ 0`:
  `Φ_N(λ) ≥ Φ_den(λ m) − λ m²/4 − C λ / N`. Statement at finite `N`, no limit. *Done as
  `separableFreeEntropy_spike_zero_sub_le` (with `C = 0`).*
- [x] **L4'. Identify the two endpoints.** *Done in `SpikeEndpoints.lean`: `separableFreeEntropy_elim_zero_left/right` (zero-strength coordinates drop out), `separableFreeEntropy_congr_ae`, `separableFreeEntropy_site_eq_mul`, `separableFreeEntropy_pairs_eq`, and the lower half of the theorem `scalarChannelFreeEntropy_sub_le_integral_log_spikeWignerZ`: `Φ_den(λ m) − λ m²/4 ≤ (1/N) E log Z_B` for every `N`, every `m ≥ 0`, prior supported in `[−R,R]` (clamped features). Original plan:* (i) `separableFreeEntropy ν (spikeStrength lam m 0)
  (spikeFeature v) = N · Φ_den(λ m)`: with zero strength on the pair coordinates their `z`-noise integrates out
  (generic lemma "a coordinate with zero strength drops out of the free entropy", via the marginal of `Measure.pi`
  and `MeasurableEquiv.sumPiEquivProdPi`), and the site channels are `N` independent copies of the scalar channel
  (`IndependentEnergyTerms.lean`, `PiLogIntegralExpSum.lean`, `integral_comp_eval`); (ii)
  `… (π/2) = E log spikeWignerZ` (the site noises drop out; compare with `SpikeModel.lean`). The prior is a product
  `ν = μ^ι` on `ι → ℝ`, the features bounded on its support: a prior on `Icc (−R) R` pushed to `ℝ` needs
  `Measure.pi_map_pi` with the type families given explicitly (see papercuts). Result: `(1/N) E log Z_B ≥
  Φ_den(λ m) − λ m²/4` for every `m ≥ 0`, the lower half of the theorem.
- [x] **L5. Upper bound (8.4, "Upper bound by fixed-magnetization models").** *Done 2026-12-22 (`SpikeUpperBoundLimit.lean`).* The source replaces the constraint by a
  `δ`-function and then says "by the Laplace method (we are a bit sloppy)": `Φ_MF = max_M Φ^fixed_MF(M)`.
  Make it rigorous without a `δ`: partition the range of `M = (1/N) ∑ x*_i x_i ∈ [−R², R²]` into `K = O(1/ε)` bins of
  width `ε`; `Z = ∑_bins Z_bin`; run the interpolation of 8.4 on each `Z_bin` (the constraint only changes the
  reference measure, so the derivative lemma still applies; the error from `M` varying inside a bin is `O(ε)`);
  `E log Z ≤ E max_bin log Z_bin + log K`, and `E max_bin log Z_bin ≤ max_bin E log Z_bin + C√(N log K)` by Gaussian
  concentration of each `log Z_bin` (it is `B√N`-Lipschitz in the Gaussian disorder `(ξ, ω)`; use the concentration
  files listed above). This is the step where the book's argument has a gap; if this route fails, record the
  obstruction in the plan and in the blueprint comparison remark rather than assuming concentration.
- [x] **L6. The theorem and consequences.** *Done 2026-12-22 in `SpikePhaseTransition.lean`: `tendsto_integral_log_spikeWignerZ`, `eq_second_moment_sub_mmse_of_isMaxOn`, Exercise 8.1 (a, b) `exists_pos_gaussianPrior_selfConsistent_iff`, Exercise 8.2 model 1 `exists_pos_rademacher_selfConsistent_iff`; blueprint nodes `thm:inference-zk:spike-limit`, `spike-thresholds`.* `(1/N) E log Z_B → sup_{m ≥ 0} [Φ_den(λ m) − λ m²/4]` (supremum over
  `m ∈ [0, R²]`, continuous in `m`, so a maximum). The stationarity condition at a maximizer is
  `m = E x² − MMSE(λ m)`, from `hasDerivAt_scalarChannelFreeEntropy` (`Φ_den'(s) = q(s)/2`); this is the
  self-consistent equation (8.2). Exercise 8.1 (a, b): for `P_X = N(0,1)` the posterior is Gaussian
  (`posterior_gaussian_gaussianObs`), `q(s) = s/(1+s)`, the equation `m = λ m/(1+λ m)` has the nonzero solution
  `m = 1 − 1/λ` iff `λ > 1`: prove it exactly (no numerics). Exercise 8.2, model 1 (Rademacher `±1`): the threshold
  `λ = 1` follows from the expansion of `q` at `0` and concavity; prove it if the proof allows. Not formalizable:
  the simulations of 8.1(c), the numerical solution and the first-order transition of model 2 in 8.2(b); record them.
- [x] **L7. Section 8.3 (replica method): only the exact parts.** *Done in `SpikeModel.lean`: `integral_pow_spikeWignerZ` (integer-`n` moment), `sum_symPairs_mul_eq` / `two_mul_sum_symPairs_eq` (identity (b)), `spikeNishiFreeEntropy_eq_spikeRSFreeEntropy` (algebra to `Φ_RS`). Blueprint nodes for these are still to write (L8).* The replica trick `n → 0`, the Fourier `δ`-functions
  and the Hubbard–Stratonovich transform with imaginary argument are not rigorous statements. Formalize
  (i) the exact moment identity `E Z^n = E_{x*} ∫ ∏_{α,i} P_X(dx_i^α) exp(…)` for integer `n` (Gaussian MGF,
  step (a); the pattern is `integral_pow_sparseVectorPartition` in Chapter 7), (ii) the identity (b) above, (iii) the
  algebra from `Φ_Nishi` to `Φ_RS(m) = Φ_den(λ m) − λ m²/4` with the sign convention made real (the book's
  `m̂ = −λ m` with `i√m̂ z` becomes `m̂ = λ m` with a real `z`); record the replica steps as "not formalized" and
  point to L6, which proves the same result.
- [x] **L8. Blueprint, errata, verification.** *Done 2026-12-22 (nodes `spike-upper-bound`, `spike-limit`, `spike-thresholds`, updated comparison remarks, full verification green except `VerifyRepository`, which is unavailable). Earlier partial state: node `thm:inference-zk:spike-lower-bound` and comparison remark `rem:inference-zk:spike-lower-bound-comparison` (end of `inference_zdeborova.tex`), nine names in `lean_decls`; `checkdecls`, both blueprint scripts, build and lint pass. Also done: node `thm:inference-zk:spike-models` (L1, L2, L7, with the `SpikeModel` names) and the errata remark `rem:inference-zk:chapter8-errata` ((8.4) `x*` for `x²`; the imaginary `m̂ = −λ m` step). Open: nodes for L5, L6, `xelatex`, the final verification.* Nodes for L1--L7 in `inference_zdeborova.tex`, a four-question
  comparison remark (hypotheses: bounded prior vs the book's moments; the book's sloppy Laplace step vs L5; stronger
  conclusions: finite-`N` bounds), errata for what you find (candidates to check against the source: (8.4)
  "−λ/2 x*"; the factor `i` in the Hubbard–Stratonovich step and `m̂ = −λ m`; signs in (8.12)--(8.15); `Y Y^Y` in the
  Wishart paragraph; "Φ_{MF}(λ) does not depend on m and M" refers to the final sandwich), `lean_decls`, plan.

**Audit of the commits up to `2f3efa90` (2026-12-21).**
Reviewed the last ten commits (`1b9248dd..2f3efa90`): Chapter 7 (`39570819`, `f1172e4e`, `642ff38b`, `10bcf4e0`,
`ba830c71`, `7f329119`, `f0fe3025`), Tau Ceti dedupes (`1b9248dd`, `5a44e980`), and the `origin/main` merge
(`2f3efa90`, using `TauCeti.card_finStrictUpper`).
- *Plan conformance & reuse.* Zero `sorry`, `admit`, `set_option`, or `native_decide` in the Chapter 7 files.
  Octo (`repo:anhhuyalex/LML`, served revision `9a4e143adaf57ef0eef5719085739f50d35cf318`) and `rg` over Tau Ceti
  confirmed existing infrastructure for Chapter 8 (`hasDerivAt_integral_log_partition_cavity_path`,
  `hasSubgaussianMGF_log_integral_exp`, `integral_log_sum_exp_le_of_hasSubgaussianMGF`, `sum_filter_lt_add_swap`,
  `TauCeti.Probability.gaussian_integration_by_parts`, `TauCeti.sum_symmetric_pairs`, and
  `Finset.sum_mul_sum_eq_sum_add_sum_filter_lt`). Two minor duplicates spotted:
  (1) `integral_exp_mul_sub_gaussianReal_zero_one` (`SparseVectorMMSE.lean:157`) repeats
  `TauCeti.Probability.integral_exp_mul_sub_gaussianReal 0 a 1` (already called in `SparseVectorDenoising.lean:134`);
  (2) `sum_fin_symm_eq_diag_add_two_sum_finPairs` and `sum_finPairs_mul_eq_sub_sum_sq_div_two` (`FinPairs.lean`)
  are `Fin n`, `ℝ` special cases of `TauCeti.sum_symmetric_pairs` and `Finset.sum_mul_sum_eq_sum_add_sum_filter_lt`.
  Also several lines exceed 100 chars in the Chapter 7 files (wrap when touched).
- *Generality.* `Channel.lean` uses arbitrary `EuclideanSpace ℝ ι` and derives `Integrable (log Z)` from
  `MemLp id 2 μ`; `Estimation.lean` works on arbitrary measurable spaces/Hilbert spaces; `IMMSE.lean` keeps the
  bounded-prior hypothesis (book: finite second moment) and `Posteriors.lean` keeps `0 < ρ < 1` (book: `[0, 1]`),
  both already recorded in `rem:inference-zk:chapter7-gaussian-comparison`.
- *Note on L5 (upper bound).* The book's fixed-magnetization upper bound chooses `m = M, q = M` with `Φ_den(λ M)`,
  which requires `M ≥ 0` (automatic for symmetric priors by `x ↦ -x` symmetry, but not for general asymmetric
  priors). The current L5 plan uses fixed-overlap bins and Gaussian concentration. Negative bins
  require a scalar likelihood comparison for a reflected hidden point, as recorded in the updated L5 plan.

**Audit of the commits of 2026-12-21 through `865e7eb3`.**
The ten entries inspected were `3a7092fe`, `8266a870`, `12d33172`, `e243173d`, `a13f1482`,
`f050071b`, `7e3ddc0d`, `dee76d9b`, `a51be155` and `865e7eb3`. The two merges bring
in earlier chapter work, including the Tau Ceti deduplication already recorded above.
`12d33172` is a workflow change. `3a7092fe` introduces the model and pair identities.
`8266a870` supplies the generic Gaussian posterior, which `e243173d` uses for the Nishimori
step following the cavity-path derivative. `7e3ddc0d` unifies bounded integration and
two-replica moment proofs. `dee76d9b` identifies the endpoint laws, with follow-up lint and
measure-class changes in `a51be155` and `865e7eb3`.

- The Gaussian posterior proof had two copies of the energy bound and exponential integrability.
  It now uses `gaussianSignalEnergy_le` and `integral_exp_pos_of_ae_le`. Positivity of the partition
  function follows from the finite nonzero prior, as required in the source's Bayes calculation.
- The fixed-hidden-signal derivative already admitted any finite nonzero reference measure at
  `865e7eb3`. The absolute log-partition bound now admits the same measures. Its mass term is
  needed even for zero energy, when the partition function is the mass of the measure.
  `LogPartition.lean` and the Gaussian channel use the common bounded-energy estimate.
- The Guerra derivative reorganizes the pair and site weights in one place for both the
  fixed-signal and the signal-averaged path. The fixed-signal path needs neither a standard
  Borel space nor a joint signal law. Those are part of the separate Nishimori step.
- Pair identities remain on arbitrary finite linear orders, with diagonal terms included.
  Tau Ceti's `sum_symmetric_pairs` and `sum_mul_sum_eq_sum_add_sum_filter_lt` use strict
  upper pairs, so their reuse here calls for an explicit bridge between the two index sets.
  The bin estimate uses the existing `sum_symPairs_mul_eq` and the same replica-square
  inequality as the lower bound. Bounded features control integrability and the diagonal
  term. A positive dimension is needed by the bound involving division by the dimension.
- Source lines 4487--4588 separate the hidden coupling from the side-channel variance in
  (8.16). The printed choice `m = q = M` cannot apply to negative `M` because of
  `√(λ q)`. The updated L5 plan reflects only the hidden point and adds a scalar
  likelihood comparison. The plan also uses the mean square of the centered overlap
  and assigns zero-mass bins zero weight in the partition sum.

Semantic search services were unavailable in this session. Local searches covered the
working tree, pinned Mathlib, and Tau Ceti `234714a1a489a8e5fb9e014c0882eb7973da31ee`.
No additional Tau Ceti imports were needed.

**Audit through `2d10e5f2` (2026-12-21).**
The last ten entries are `2d10e5f2`, `171b6df7`, `865e7eb3`, `a51be155`,
`dee76d9b`, `7e3ddc0d`, `f050071b`, `a13f1482`, `e243173d`, and `12d33172`.
The preceding audit covers the eight unchanged entries. The last two extend the
log-partition bound from probability measures to finite nonzero measures and add the
fixed-overlap endpoint comparison. The logarithm of the reference mass is necessary even
for zero energy. The comparison requires a coordinate bound for its explicit diagonal
error and positive dimension for the overlap normalization. The bin hypothesis is an
a.e. support statement against the restricted prior and follows from restriction when
the bin is measurable. The posterior normalization and derivative sign are proved.
The theorem concerns the fixed hidden signal in (8.21)–(8.22) and leaves the sum over bins
and the limit open. The two new opportunities for sharing are the centered finite-family
bound and the integrable exponential bias, implemented below.

**Next consolidation pass (before further source theorems).**

- [x] **Centered concentration and log-sum-exp.** The shared theorem
  `integral_log_sum_exp_le_of_hasSubgaussianMGF_sub_integral` applies to a nonempty finite
  family over any probability space. It takes a common upper bound on the means and a common
  bound on the sub-Gaussian parameters, with no independence or Gaussian-law assumptions.
  The existing Gaussian fiber comparison now uses it. The finite, nonempty index family
  ensures a finite positive sum of exponentials. For countably many bins, additional summable
  weights and integrability would be needed.
- [ ] **Compare finite-family bounds.** Tau Ceti's
  `integral_sup'_le_of_hasSubgaussianMGF` bounds an expected maximum directly and may give
  a simpler square-root error for assembling the bins. Compare
  `log K + √(2 v log K)` from the maximum bound against optimizing the present bound
  over `0 < t ≤ 1`. Keep the finite Gaussian fiber API available to its existing users.
- [ ] **Random Gibbs averages.** `IBPLinear.hasDerivAt_integral_gibbs_ratio_path`,
  `LogPartitionCavity`, and the vector-spin `FreeEnergy/{LogPartition,Stationarity}` files
  repeat continuity of a bounded Gibbs ratio, composition with random coefficients, and
  bounded integrability. Use a single result for measurable or a.e. measurable coefficient
  maps into finite products over arbitrary finite index types. Compare the existing
  `continuous_gibbs_ratio_linear`, `abs_gibbs_ratio_le`, `integrable_integral_of_bound`, and
  Mathlib's `Integrable.of_bound` before adding an API. The identities replacing the ratio by
  a tilted integral should use `integral_tilted_eq_div` at the point where the energies agree.
- [ ] **Log-partition integrability.** The noise envelope in
  `hasDerivAt_integral_integral_separableLogZ` is integrable by a finite sum of absolute
  Gaussian coordinate moments. Extract this calculation when adding the single-bin
  measure comparison, so the derivative and the endpoint share the same domination.
  The bound for probability measures drops the log-mass term. Keep that term when the
  reference measure is an unnormalized restriction.
- [ ] **Integrating the overlap.** `GramKernel.integral_prod_inner_eq_sum_sq_integral_apply`
  already derives the Euclidean identity from the Hilbert-space version. Keep that route.
  Inspect `integral_integral_finset_sum_mul_eq_sum_sq` in the same module and
  `integral_prod_sum_mul_eq_sum_sq_integral_of_integrable` in `Variance.lean` together.
  Fubini can share a proof when the measure is s-finite. The current iterated integral is
  available without s-finiteness, so replacing it outright would strengthen its hypotheses.
- [x] **Strict upper-triangular sums.** The pinned `TauCeti.sum_symmetric_pairs` has the same
  strict-pair subtype as `FinPairs` and works for any finite linear order and additive commutative
  monoid. Commit `281e5b4e` removed the duplicate and migrated both replica callers. The real
  square-of-sum identity stays because it isolates the off-diagonal quadratic sum and has callers.
- [ ] **One-dimensional specialization of the separable channel.** Try a unit-index channel
  with `ProbabilityTheory.hasDerivAt_separableFreeEntropy` on an open SNR neighbourhood of a
  positive point. Compare reusing the existing scalar posterior mean formula with integrating
  the bounded feature `id` on the support. Local path hypotheses would avoid a globally
  differentiable and bounded extension of `sqrt`. Such a change should also help exposures
  beyond the one-dimensional scalar channel.
- [ ] **Angular paths and higher-dimensional models.** The fixed-signal derivative already
  covers arbitrary measurable configuration spaces and finite feature families. The pair/site
  angle calculation has a further generalization to two unrelated finite index families and
  two nonnegative channel intensities, useful if a rectangular Wishart interpolation is added.
  The sharp fixed-overlap Wigner estimate retains `SymPairs ι` on an arbitrary finite linear
  order because its proof expands one overlap square into symmetric matrix entries and bounds
  the diagonal. A rectangular model has two overlaps and a product, so its sign estimate
  needs a separate mathematical argument.
- [ ] **A.e. bounds and dimension-zero endpoints.** The channel estimates could take a.e.
  bounded features in the reference measure and a separate pointwise bound at the fixed
  signal. This would remove the caller's clamping step. For the per-bin Wigner bound,
  `0 ≤ R` follows from the coordinate bound once the index set is nonempty. An empty index
  type has constant partition function and can be handled separately if an unconditional
  finite-index comparison is needed. The positive-dimensional proof divides by the cardinality.

**Semantic search in the resumed session (worktree based on `2d10e5f2`).**
Octo searched `repo:anhhuyalex/LML` at served revision
`a51be155a286dd93fdf5123b4cb2298bf42fdbaa`. Results were checked in the worktree and
against Tau Ceti `234714a1a4` and Mathlib `3b556f815b`.

- “Expected log sum exp of a finite family with subgaussian centered variables is bounded
  by the largest mean plus a logarithmic cardinality error” found LML's
  `integral_log_sum_exp_le_of_hasSubgaussianMGF`, reused in the new centered-family proof.
  Lean Explore found Tau Ceti's expected-maximum theorem in
  `Probability/Moments/SubGaussian/Maximum.lean`. That result concerns the expected maximum.
- “Integrability of a parameterized integral of a bounded jointly measurable real function
  under finite measures” found LML's `integrable_integral_of_bound`, now used for averaging
  posterior observables. Lean Explore's `SymmKernel.integrable_partialIntegral` is specific
  to graph kernels, while Mathlib's `integrableOn_of_bounded` has no inner averaging step.
- “Gaussian interpolation along a sine cosine path with two finite families of features
  and endpoint bounds from the derivative” found LML's `hasDerivAt_cavity_path`.
  Lean Explore found Tau Ceti's `hasDerivAt_integral_multivariateGaussian_interpolate`.
  The pinned theorem differentiates a fixed smooth test function along a covariance path.
  The separable channel also varies its deterministic coupling, so the current derivative
  continues to use the cavity path. The split into two arbitrary index families remains
  a candidate for reuse between Wigner and Wishart channels.
- “Gaussian concentration of the logarithm of a partition integral with a deterministic
  bias absorbed into an exponential density on the reference measure” found LML's
  `hasSubgaussianMGF_log_integral_exp`. Lean Explore returned log-partition definitions and
  Lipschitz tail bounds. Exact search found
  `TauCeti.MeasureTheory.integral_withDensity_ofReal` in
  `TauCeti.MeasureTheory.Integral.Bochner.WithDensity`. The biased concentration theorem
  imports this module and uses the general change-of-measure identity directly.
- “Gaussian process indexed by configurations formed by a finite sum of independent
  standard Gaussian coordinates multiplied by feature coefficients and its second moment”
  found `integral_sq_sum_mul_eq` in Octo and `IsGaussianProcess.sum_smul` in Lean Explore.
  The follow-up Octo query on a family of linear maps found
  `isGaussianProcess_pi_gaussianReal` and `IsGaussianProcess.sum_clm_comp`. The new
  `SignalConcentration.lean` uses those results and
  `integral_dotProduct_mul_dotProduct_pi_gaussianReal` for the second moment, followed by
  `gaussianSignalEnergy_le` to bound the deterministic bias. The reusable signal-channel
  theorem takes a squared-norm bound on arbitrary finite coordinate families, without
  reference to matrix shape or a particular signal prior. The Wigner application still
  needs a bound on the pair-feature squared norm over the prior support.
- “Integral of a separable Gaussian channel log partition over product Gaussian noise
  drops coordinates whose channel strength is zero with the signal fixed” found
  `separableLogZ_elim_zero_left/right`. Lean Explore returned a noising-kernel result
  and change-of-law identities. The existing product projections
  `measurePreserving_pi_sum_inl/inr` give the general fixed-signal identities for any
  common probability noise law. The reference measure remains finite to use
  `measurable_separableLogZ`. Its measurable-integral proof only uses s-finiteness,
  so weakening that condition is a candidate for a caller with an infinite reference measure.
  Feature congruence has no finiteness condition. It requires agreement at the fixed signal
  separately from a.e. agreement, since that signal can lie outside the reference support.

**Quality pass for the resumed consolidation.**

- Q1 checked — the proofs use Mathlib's product measure, logarithm, and exponential lemmas.
  Exact and semantic searches found no general Mathlib declaration with the new conclusions.
- Q2 changed — the Gaussian fiber comparison and the signal-averaged endpoint lemmas now
  use the shared proofs. The biased integral uses Tau Ceti's existing change of measure.
- Q3 changed — the posterior average drops the nonnegative-bound premise. Zero-strength
  marginalization allows any common probability noise law. The biased concentration theorem
  derives both measurability and finiteness of the exponential reweighting from integrability.
  The pointwise
  squared-norm premise matches the existing Gaussian-process concentration theorem.
- Q4 checked — the feature congruence uses neither a finite reference measure nor a
  probability law for the noise. The other new declarations carry the instances used
  by their statements and proofs.
- Q5 checked — the new proofs fit within 50 lines. The standalone heartbeat measurements
  for centered log-sum-exp, biased concentration and the finite Gaussian signal lemmas
  are below 3,000.

**Audit rules for Chapters 7 and 8 (apply to every commit of the run and to the last 10 commits before starting).**
1. *Plan conformance and reuse.* Compare the last 10 commits with this plan; for each new declaration search Octo
   (`["repo:anhhuyalex/LML"]`) and Tau Ceti for an existing lemma, and unify (delete ours when Tau Ceti's is at least
   as general; otherwise record in `docs/TauCeti_improvement_candidates.md`). Look at every `have` of more than a few
   lines for a Mathlib or earlier LML lemma that already says it.
2. *Generality.* For each theorem ask whether `ℝ^N`, `Fin N`, `volume`, a model Hamiltonian can be replaced by a
   Mathlib object (`Fintype ι` with `[LinearOrder ι]`, a general measure, a general finite set of edges) and whether
   a hypothesis can be removed or weakened; do it when the proof allows, otherwise record what was kept and why.
3. *Hypotheses against the book.* Every Lean hypothesis must be in the book or be a consequence of it; none may be
   a conclusion of the book (as `Integrable (log Z)` was in Chapter 7, now derived). Record each deviation in the
   blueprint comparison remark. Known open deviations: `0 < ρ < 1` (book: `ρ ∈ [0,1]`) in the Gauss–Bernoulli
   posterior, bounded prior (book: finite second moment) in I-MMSE; the Chapter 8 bounded-prior hypothesis is the same
   one.

## Review of the commits `7e3ddc0d..d5abb796` against this plan (2026-12-21, night)

**Verdict: the commits follow the plan, and in two places improve it.** Checked on the tree at `d5abb796`: full
`lake build` (16587 jobs), `lake lint`, `checkdecls`, `mk_all --check`, both blueprint scripts pass; no `sorry`, no
`set_option`, no `nlinarith`, no over-long lines (the two reported are import lines).

*Done and conforming.* P1/P2 (`SpikeGuerra.lean`, fixed-signal derivative and the constrained overlap inequality);
P3 (reference measures generalised to `[IsFiniteMeasure] [NeZero]`, `ν.restrict S` route as recommended; the explicit
`[IsProbabilityMeasure ν]` is kept only where the ξ-integrated bound and Nishimori need it, which is correct);
the interpolation half of P4 (`SpikeUpperBound.lean`:
`integral_separableLogZ_spikeStrength_pi_div_two_le`, reusing `sub_le_half_of_deriv_le` from `SinCosEndpoint.lean` instead
of a second monotonicity argument); the drop-out/`congr_ae` lemmas moved to the model-independent file
`SeparableChannelEndpoints.lean`; P5's reusable pieces (`SignalConcentration.lean`,
`SubGaussian/LogSumExp.lean`: `integral_log_sum_exp_le_of_hasSubgaussianMGF_sub_integral`).
*Improvements over the plan.* (1) The bin error is `λNε²/2`, not `O(λNε)`: with `M' = ⟨x*·x⟩/N`, `M'² − 2MM' = (M'−M)² − M²`.
(2) The bin hypothesis is stated as `∀ᵐ x ∂T, |∑ v ξ_i v x_i − N m| ≤ N ε`, directly on the reference measure, so no
separate support lemma is needed.

*Feedback for the implementer.*
1. *(Done: the integrability facts are now the private lemma `integrable_spike_derivative_term`.)* `integral_spike_derivative_integrand_le` (`SpikeUpperBound.lean`) was 51 lines; split off the integrability facts
   `hi, hleft, hright` into one lemma (they are the same three facts as in `neg_le_spike_derivative_value`).
2. The two proofs `hasDerivAt_integral_separableLogZ` (53) and `hasDerivAt_integral_integral_separableLogZ` (57) in
   `SeparableChannel.lean` *(done: helpers `abs_two_mul_mul_le_of_abs_le`, `abs_integral_separableLogZ_le`)* were over 50 lines.
3. *(`Gaussian/Interpolation/Covariance.lean` done: it now calls `Real.neg_half_le_sub_of_le_deriv` with `K = 0` for the sign-only case.)* *(`Moments/GaussianLogSumExpConcentration.lean` done too, also removing an `nlinarith`.)* Old text: the argument was written out in
   `GaussianLogSumExpConcentration.lean:535`; it should call
   `sub_le_half_of_deriv_le` / `neg_half_le_sub_of_le_deriv` (`SinCosEndpoint.lean`). Check the other callers of the
   pattern (`SKReplicaSymmetricBound.lean:197`, `Gibbs/Gaussian/FreeEnergyComparison.lean:108` already do).
4. `SpikeUpperBound.lean` is specific to `SymPairs ι ⊕ ι`; the Wishart spike needs the same bound with rectangular
   pairs. Record in the file docstring that only `two_mul_sum_symPairs_eq` is symmetric-specific.

*Generality and hypotheses audit.* `T` is an arbitrary finite nonzero measure on any measurable space; `v` arbitrary bounded
measurable; hypotheses: `0 ≤ λ`, `0 ≤ m`, `[Nonempty ι]` (numeric constants `√(λ/N)`, `√(λ m)`), `0 ≤ R`: all appear in
the book's setting. The bin constraint is the book's fixed-magnetization constraint. No hypothesis assumes a
conclusion of the book (no overlap concentration, no Nishimori in the upper bound). The bounded prior (book: finite
moments) is the known, recorded deviation.

*Deviation to check.* P6 was changed in the plan from the reflection `(x, x*) ↦ (−x, −x*)` to "reflect the hidden signal,
keep the candidate prior fixed, bound the mismatched scalar likelihood by a relative entropy". The mismatched problem
has extra terms; before building on it, write the one-line inequality that replaces `Φ_den(μ⁻, s) = Φ_den(μ, s)`
and say in the plan why it is not simply the symmetric case (the reflection route needs only a change of variables).

*P4 done (this session):* `SpikeBin.lean` proves `integral_separableLogZ_spike_restrict_le`: at a fixed hidden signal
`x₀ ∈ [-R,R]^N` and a measurable bin `S` of positive mass with `|∑ x₀ᵢ xᵢ − N m| ≤ N ε` on `S`,
`E_z log Z_B^S ≤ ∑_i φ_{λm}(x₀ᵢ) − λNm²/4 + λNε²/2 + λR⁴/2`, with `φ_s(a) = E_ω log scalarChannelZ μ s (√s a + ω)`.
Its ingredients (all new, all generic): `separableLogZ_restrict_le`/`integral_separableLogZ_restrict_le`
(restricting the reference measure decreases the log-partition function), `integrable_separableLogZ`,
`abs_separableEnergy_le`, `integral_separableLogZ_site_eq_sum`, `integrable_log_scalarChannelZ_gaussian`, and
`integral_sum_integral_log_scalarChannelZ_eq` (`∫ ∑_i φ(x*_i) = N Φ_den(s)`). The truncation `v` is any measurable
map fixing the cube, not only the clamp.

*L5 is done* (`SpikeUpperBoundLimit.lean`, see `docs/Zdeborova_L5_plan.md`). The style debt listed here earlier is settled
(checked 22 December 2026): `exists_card_integral_log_spikeWignerZ_le` is about 50 lines, the clamp lemmas are shared
with `SpikeEndpoints.lean`, and `SeparableChannel.lean` is stated for `[IsFiniteMeasure ν] [NeZero ν]`.

### Octo findings of 2026-12-22 (while writing `ScalarChannelMismatch.lean` and the bin assembly)

Queries: Gibbs inequality via Jensen for the logarithm; finite measurable partitions of an interval into bins
of small radius; coordinate integrals under a product Gaussian.
- **Duplicate to unify (to do):** `integral_log_scalarChannelZ_le_of_prior` (mismatched prior is worse than the true
  prior) is the scalar case of a statement for any Gaussian channel with a vector hidden signal
  (`Channel.lean`, `gaussianChannelZ` on `EuclideanSpace ℝ ι`); state it there once (Jensen for the logarithm,
  `JensenLog.lean`, plus the Gaussian average of the likelihood ratio being one) and derive the scalar case.
  Related existing statements: `InformationTheory.integral_sub_integral_llr_le_log_integral_exp`
  (`GibbsVariational.lean`) and `integral_log_integral_comp_le` (`LogAverageTruncation.lean`); neither gives the
  mismatched-prior inequality directly, but the proof there of "`𝔼 log (average) ≤ log K`" is the same Jensen step.
- **Bins: do not rebuild a grid by hand.** `MeasureTheory.exists_partition_edist_le_of_totallyBounded`
  (`TransportCostEmpiricalLLN.lean`) gives, for a totally bounded space and `δ > 0`, finitely many measurable pairwise
  disjoint pieces covering the space, each within `δ` of its center; `sum_restrict_partition`
  (`TransportCostPartition.lean`) says `∑ i, μ.restrict (P i) = μ`. Apply them to the compact `Icc (-R²) (R²)` and pull
  the pieces back by the (clamped) overlap `x ↦ (∑ x₀ᵢ xᵢ)/N`; the number of pieces depends only on `ε`, which is all the
  `N → ∞` then `ε → 0` limit needs. This replaces a `Nat.floor` grid and the a.e. cover by an exact partition.
  `Measure.le_sum_restrict_of_ae_mem` (new, `SeparableChannelCover.lean`) is then only needed for the a.e. cube.
- **Coordinate integrals:** `measurePreserving_eval` / `integral_comp_of_aestronglyMeasurable` are the right tools
  (used in `SpikeEndpoints.lean`); `NTK.integral_gaussianRowMeasure_eq_integral_stdGaussian` is the
  `EuclideanSpace` form and is not needed here.
- **Generalization to record:** the reflection `scalarChannelFreeEntropy_map_neg` and
  `integral_log_scalarChannelZ_neg_le` are about `x ↦ -x`; the same proofs work for any measure-preserving involution of
  the Gaussian noise composed with a symmetry of the energy, but there is no second caller, so they stay scalar.

**Quality pass for L5, L6 and the thin-wrapper cleanup (22 December 2026).**

- Q1 checked: Octo and `rg` found no Mathlib declaration with the new conclusions
  (`integrable_log_sum_exp_sum_comp`, `integral_log_sum_exp_sum_comp_le_of_abs_le`, the signed scalar-term bounds,
  `tendsto_integral_log_spikeWignerZ`). `Measure.ae_forall_pi_of_ae` already existed in LML and replaced a
  hand-written block.
- Q2 changed: the clamp lemmas are shared by `SpikeEndpoints.lean` and `SpikeUpperBoundLimit.lean`;
  `integral_map_rademacher` moved next to `integral_rademacher`; `integrable_of_measurable_bound` replaced hand-written
  bounded-integrability blocks in `Channel.lean` and `VectorSpins/FreeEnergy`. No Tau Ceti duplicate was found.
- Q3 checked: the bounded prior is the only hypothesis beyond `λ ≥ 0` and `N ≥ 1`; the book assumes finite moments,
  but Gaussian integration by parts and Hoeffding need bounded features (recorded in the comparison remarks). `S` is
  an input bound, not the conclusion. The unused `[Nonempty ι]` and `[Nonempty (Fin K)]` arguments of the new private
  lemmas were dropped when `lake lint` flagged them.
- Q4 checked: `lake lint` passes, so no new declaration picks up an unused section variable.
- Q5 changed: `exists_card_integral_log_spikeWignerZ_le` went from 243 to about 50 lines of proof; the other new
  proofs are under 50 lines too: the two Rademacher monotonicity proofs in `SpikePhaseTransition.lean`
  (`exists_pos_rademacher_selfConsistent_of_one_lt` and `rademacher_selfConsistent_eq_zero_of_le_one`) and
  `eq_second_moment_sub_mmse_of_isMaxOn` were split into private helper lemmas (the tanh² facts, the overlap bound
  `< 1`, the two boundary cases of the maximizer). No `nlinarith` remains in the `Spike*` files.
- Closed items (22 December 2026): the spike-Wishart model is only defined in the book's Chapter 8 (no theorem), and is
  formalized in `SpikeModel.lean`; the Gauss–Bernoulli endpoints `ρ = 0, 1` are covered by the point-mass prior and
  `posterior_gaussian_gaussianObs`; `IMMSE.lean` stays on bounded priors and the `f ≥ 0` Bethe limit stays recorded in
  `rem:inference-zk:bethe-limit-scope`, since no caller needs them.
- Duplicate list of `docs/Zdeborova_L5_plan.md`, status (22 December 2026): the `e1, e2, s1, s2` algebra is extracted once
  as `sum_spikeStrength_mul_deriv` (`SpikeGuerra.lean`) and used by both `hasDerivAt_spikeFreeEntropy` and
  `hasDerivAt_integral_separableLogZ_spikeStrength`; the latter (arbitrary finite measure, arbitrary hidden point)
  serves the lower bound and `SpikeUpperBound.lean`. The two-replica inequality
  `neg_div_two_le_sum_symPairs_sq_integral_sub` is stated for an arbitrary probability measure `T` and is used by the
  Nishimori form (`neg_le_spike_derivative_value`) and by the constrained form (`spike_derivative_integrand_le`).
  The remaining `e1`/`e2` names in `SpikePhaseTransition.lean` are the unrelated `cosh`/`sinh` rewrites.


## Chapter 9: status and open to-do list (2026-12-22)

Formalized: exact cavity decomposition (`SpikeCavity.lean`), the Wick identity (9.11), the scalar
denoiser and its Onsager expansion (`AmpDenoiser.lean`), and the state evolution recursion (9.45)
(`SpikeStateEvolution.lean`, `Topology/Order/MonotoneIterate.lean`).

### Open to-do list

1. DONE (2026-12-22, `hasDerivAt_gibbs_mean_magnetization`). (1.11), Curie--Weiss instance of the variance formula: the field derivative of the Gibbs mean of
   the magnetization is `beta N` times its variance. Prove the generic finite-sum statement
   (derivative of a Gibbs average in a tilt parameter) first, then specialise.
2. DONE (2026-12-22). One-sided Danskin (`hasDerivWithinAt_Ioi/Iio_sSup_image_add_mul`, no
   separation axiom), two-sided version from a unique maximal slope (replaces the unique-maximizer
   theorem and its compactness lemma), and the Curie--Weiss one-sided derivatives `+-m*`.
3. DONE (2026-12-22, `exists_integral_softmax_add_eq`). Potts large deviations (end of Section 2.2.3): the gradient of
   `Lambda y = E log (sum_s exp (g_s + y_s))` maps onto the open simplex. Route: minimise
   `Lambda y - <m, y>` over `sum_s y_s = 0`; it is coercive because every `m_s > 0`.
4. DONE (plans written; the proofs themselves are not started). Blueprint proof plans for the two Chapter 9 claims the book does not prove: (9.13)/(9.28) via
   overlap concentration, and Theorem 16 (AMP state evolution). Sources in
   `docs/literature/Zdeborova_ch9/`.
5. DONE. `IMMSE.lean`: replace the definition `scalarChannelPosteriorVar` by a scoped notation
   `postVar[mu, lam, y]` next to `postMean[...]`. The other four definitions stay (they are the
   quantities of Theorem 14 or have many callers).
6. DONE (2026-12-22). Free entropy at fixed magnetization, on windows `|S/N - m| < eps`:
   `SpinGlasses.ae_rfimWindowPartition_bounds` (file `RandomFieldIsing/ConstrainedFreeEntropy.lean`), from the new
   finite-sum Gartner--Ellis bound `ForMathlib/Probability/GartnerEllisFinite.lean` and the strong law
   `ForMathlib/Probability/LogCoshStrongLaw.lean` (also used by the unconstrained a.s. limit).
7. Remaining planned gaps (the same list, with the reasons for what is left out, is in the blueprint
   remark `rem:inference-zk:gap-status`; keep the two in step):
   Exercise 1.6 (mean-field Potts); Exercise 1.5(b) one-step drift identity; Appendix 1.B (Landau
   expansion, critical slowing down of `dm/dt = -m + tanh (beta m + h)`); errata counterexamples and
   the infinite-entropy example; exponential deviation bound for the RFIM free entropy (use
   `hasSubgaussianMGF_log_sum_exp`).

   DONE (2026-12-22): I-MMSE under a finite second moment (`IMMSEFiniteMoment.lean`). Route: continuity of
   `F` and of `E[phi(x0, <x>)]` jointly in (prior pushed forward by `a_i`, SNR), with Pratt's lemma
   (`ForMathlib/MeasureTheory/Integral/Pratt.lean`) and `E<x^2> = E x^2`; truncation transfers the
   bounded-support theorems. Kept: `q' = E Var^2` needs the bounded prior (fourth moments); the bounded theorems
   stay public because they are the base case of the limit.

   DONE (2026-12-22): step 5 of the overlap concentration plan,
   `quenchedPosterior_sq_sideOverlap_sub_le` (`OverlapSideChannel.lean`, any separable channel). Still open:
   steps 1-4 (fluctuations of `L` averaged over `t`) and 6 (cavity increments).

   Overlap concentration behind (9.13)/(9.28): reuse map (Octo, 2026-12-22), replacing new proofs in the
   blueprint plan's steps: step 3 (Var Phi <= C/N) from `variance_pi_le_sum_sq_of_abs_sub_le` (`EfronStein.lean`)
   and Gaussian concentration; step 4 (values to derivatives) from `integral_abs_pow_sub_deriv_le`
   (`Probability/Moments/ConvexDerivative/DerivativeFluctuation.lean`); step 2 from `hasDerivAt_integral_separableLogZ`. New:
   step 5, `E<(R - E<R>)^2> <= 4 E<(L - E<L>)^2>` (Barbier), for any separable Gaussian channel plus a site
   side channel (state it model-independently), and step 6.

   DONE (2026-12-22): overlap concentration (steps 1-5). `ConvexDerivativeVariance.lean` (fluctuations of the
   derivative of a random convex function, averaged over the parameter; no second-derivative bound, so
   `DerivativeFluctuationData` did not apply), `SideChannelConcentration.lean` (any separable channel),
   `SideChannelVariance.lean` (Gaussian concentration + Efron-Stein), `SpikeOverlapConcentration.lean`.
   Kept: fixed side-channel strength `s` (the cavity step would need `s_N -> 0`; no caller); bounded features
   (the convexification `-B sqrt t sum |z|` needs the bound); product prior only in the variance bound.
   Step 6 (cavity increments) is not formalized: its conclusion (9.28) is already proved by interpolation.
   DONE (2026-12-22): `lim E<(x.x*/N)^2> = m*^2` at a unique maximiser (`SpikeOverlapLimit.lean`), through
   `SeparableMMSE.lean` (any separable channel: monotone MMSE by degradation, convex free entropy in the SNR),
   `tendsto_deriv_of_convexOn_tendsto_of_mem_Ioo` and `hasDerivAt_sSup_image`. Kept: bounded prior (the limit of
   the free entropy needs it); unique maximiser (otherwise the limit need not exist); `lam > 0`.
   DONE (2026-12-22): the adaptive Gaussian conditioning step of Theorem 16 (`PredictableFrame.lean`, any
   finite-dimensional inner product space).
   Open: the rest of Theorem 16 (frame of the observed symmetric matrices, induction on the iterates, pseudo-Lipschitz
   law of large numbers, non-degeneracy of the Gram matrices).
   To do: `SideChannelConcentration.lean` is near the 1000-line limit; split off the energy and its
   derivatives before adding to it.

   The Wishart analogue of the spike limit is not a claim of the notes (Section 8.1 only defines the model);
   moved to group C of the gap remark.

   To do (duplicate): `tendsto_tsum_smul_of_tendsto_of_hasSum` (`Analysis/SpecificLimits/Scheffe.lean`) is the
   counting-measure case of Pratt's lemma; deriving it needs a countable-support step.

   DONE (2026-12-22): the variational parametrization of Section 4.2.1,
   `SimpleGraph.forall_hasDerivAt_betheFunctional_iff_exists_messages`
   (`GraphicalModel/BetheVariational.lean`). Added the definition `SimpleGraph.betheFunctional`, used
   also by the two theorems of `AttractiveBethe.lean`. Kept: pairwise models, one alphabet for all
   vertices (as in `betheFunctional`'s callers), strictly positive beliefs.

   DONE (2026-12-22): the two random graph models in Chapter 6. The general transfer was already
   `thm:inference-zk:fixed-edges`; what was missing is the book's annealed average over `G(N, M)`,
   now `Potts.annealed_fixedEdges_mem_Icc` and `Potts.tendsto_log_annealed_fixedEdges_div`. New
   generic bounds for sampling without replacement in
   `ForMathlib/Algebra/BigOperators/PowersetProd.lean`; the double counting that was private in
   `FixedCardinalityTransfer.lean` is now `Finset.sum_powersetCard_succ_sum_erase_eq_sum_sdiff`.

   DONE (2026-12-22): the zero-temperature limit of Section 4.2,
   `SimpleGraph.tendsto_sSup_betheValues_div` (`GraphicalModel/AttractiveGroundState.lean`), from
   the threshold rounding `exists_energy_le_localCost` (any finite set of pair factors, submodular
   binary costs). Kept: binary states; for a larger ordered alphabet one needs that the monotone
   coupling minimizes a submodular cost (a summation by parts, no caller). Not proved, and not
   claimed by the notes: convergence of the belief propagation iteration.

### Duplicates and generalizations, audit of 2026-12-22 (Octo, scope `repo:anhhuyalex/LML`)

8. DONE. Extract `hasDerivAt_sum_exp_add_mul_mul` (derivative of `sum exp (d + s b) * f`), used by both
   `hasDerivAt_log_sum_exp_add_mul` and `hasDerivAt_sum_exp_add_mul_mul_div`; drop `[Nonempty]`
   from the latter. `MeasureTheory.hasDerivAt_gibbs_ratio_path` covers it for bounded features over
   a finite measure; the finite-sum form is kept because it needs no bounds.
9. DONE. `LogSumExpShift.lean`: replace the repeated `Finset.sum_pos ... exp_pos` blocks by
   `sum_exp_add_pos`.
10. DONE. Danskin: one one-sided theorem for `F h t` with continuous `dF/dh` (right derivative = largest
    `dF/dh` over maximizers) implies the affine theorems and
    the former unique-maximizer theorem (with "unique maximizer" weakened to "one slope").
11. Surjectivity of mean Gibbs weights is the indicator case of: the gradient of
    `E log int exp (g + <y, phi>)` maps onto the interior of the convex hull of the features `phi`.
    Kept at the simplex case: no caller.
12. `integral_add_le_integral_log_sum_exp_add` and the two shift lemmas assume a probability
    measure; a finite measure works with `mu.real univ` factors. Kept: every caller has mass one.

### Second audit of 2026-12-22 (duplicates, aliases, generality)

13. DONE. Strong law simultaneously over a separable parameter space for an equi-Lipschitz family,
    Banach-valued (`ForMathlib/Probability/UniformStrongLaw.lean`), with "an average of `L`-Lipschitz
    functions is `L`-Lipschitz". The `log (2 cosh)` statement is now a short instance, kept because it
    discharges the measurability, Lipschitz and integrability conditions for two callers.
14. DONE. Deleted restatements of existing results and changed the callers:
    `isGaussian_pi_gaussianReal` (Tau Ceti `ProbabilityTheory.isGaussian_pi`), `hasGaussianLaw_pi_eval`,
    `hasGaussianLaw_pi_coord`, `hasGaussianLaw_gaussianInit_id` (`IsGaussian.hasGaussianLaw_id`),
    `NTK.iid_average_tendsto_integral` and its two Gaussian specialisations
    (`ae_tendsto_mean_infinitePi`), `Real.summable_one_div_mul_log_sq`.
15. DONE. `iterate_tanh_mul_le_pow_mul` uses Mathlib `le_geom`.
16. DONE. Exercise 1.6 uses `TauCeti.measurePreserving_eval_pair` and
    `Measure.prod_real_diagonal` for the agreement probability, replacing
    `integral_pi_ite_eq`. The latter Tau Ceti theorem already works for two finite
    measures on any space with measurable diagonal, including uncountable spaces.
17. DECLINED (2026-12-22): deriving the Curie--Weiss and random field mean field equations from
    `eq_tilted_of_forall_meanField_update_le` would add instances with no caller. The notes'
    Curie--Weiss equations are already `thm:inference-zk:cw-mean-field` and
    `thm:inference-zk:cavity-mean-field`.
18. Open: a repo-wide pass for theorems whose whole proof is one application of another theorem
    (this audit covered the Chapter 9 additions and what they led to).
    One concrete candidate is `MeasureTheory.measurePreserving_eval_pair` in
    `MeasurePreservingSymmetry.lean`. The Tau Ceti result only needs s-finiteness of each
    factor and probability mass one for the coordinates remaining after removing the pair.
    Migrate the six files that use the existing name and replace its blueprint references.
    DONE (2026-12-22): that candidate was migrated to Tau Ceti. A scan of `ForMathlib` found 551
    one-application proofs; most specialize or discharge a hypothesis. Deleted the nine real `|·|`
    copies of normed-space theorems and moved their callers to the normed versions. Kept
    `abs_sub_le_half_of_abs_deriv_le` and `abs_integral_sub_le_of_abs_integral_deriv_le`, which also
    evaluate the endpoints. Also deleted (2026-12-22) sixteen real or `RCLike` `*` copies of `•` theorems, among them
    `integral_count_tilted` and `integral_id_mul_gaussianReal_eq`; callers add `smul_eq_mul`.
    Kept the finite-type forms such as `integral_pi_fin_two` and `integral_pi_mul_pair_of_invariant`,
    which discharge integrability. Not done: the same pass outside `ForMathlib`.
19. Open (user request, 2026-12-22; do after items 17 and 18): split long theorems into documented
    lemmas of at most 50 proof lines, starting with `SpinGlasses/Talagrand/Perceptron/OverlapHighMoments.lean`
    (it has a command of over 200 lines, which the `longDeclaration` linter reports), then the other
    declarations the linter reports and the proofs over 50 lines in the files touched this month.
    Size at the start: a text scan finds 1307 proofs over 50 lines repo-wide, 85 of them over 200;
    `OverlapHighMoments.lean` has four (162, 179, 219 and 626 lines).
    Done for `OverlapHighMoments.lean` (2026-12-22). The two Gibbs averages of its statements are now
    named: `SpinGlasses.interpFieldAvg` (`ν_s`, in `InterpolatingOverlap.lean`, with linearity, site
    symmetry and `interpFieldAvg_exp_le`) and `interpSPAvg` (`ν_{s,t}`, in
    `InterpolatingSmartPathModel.lean`). The 626-line induction step is split into short lemmas in
    `InterpolatingOverlapStep.lean`, ending in `interpFieldAvg_partialOverlap_pow_le`;
    `integral_interpolating_two_replica_site_swap` is replaced by `interpFieldAvg_site_swap`. Every
    proof in these four files is at most 50 lines. Kept specific to `±1` spins: the step uses the
    bound `|σ¹σ² - q| ≤ 2` and the last-spin decoupling.
    Still open: the other declarations the `longDeclaration` linter reports (among them
    `InterpolatingCavityBound.lean` and `ForMathlib/Probability/Gibbs/IBPLinear.lean`), the proofs
    over 50 lines in the files touched this month, and restating the other perceptron theorems that
    still write `ν_s` out with `let E_s` in terms of `interpFieldAvg`.

### Exercise 3.1 reuse and generality audit, 2026-12-22

The baseline revision `7f0a55d1` failed to build because it redeclared
`MeasureTheory.norm_resolventTransform_sub_le`. Tau Ceti already proves it off the real axis
for any finite measure with an explicit mass factor. The general deterministic and almost
sure Stieltjes continuity theorems from `TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence`
replace the local dense-set argument, the duplicate deterministic equivalence, and the
main proof's separate countable-null-set step.

(Since 2026-12-23 the column bound and the column concentration are in
`ForMathlib/Probability/RandomMatrix/ResolventTraceConcentration.lean`.)
The column-change bound uses `Matrix.rank_sub_le_one_of_col_eq`,
`Matrix.rank_mul_conjTranspose_self_sub_mul_conjTranspose_self_le`, and
`Matrix.IsHermitian.norm_trace_inv_sub_smul_one_sub_le_rank` from
`TauCeti.LinearAlgebra.Matrix.Rank` and `TauCeti.Analysis.Matrix.Resolvent.RankBound`.
This deletes the unused rank-one trace and Cauchy–Schwarz declarations. Any real scale works:
the Gram matrices remain Hermitian and scaling preserves rank when the scale is nonzero.
The weak-convergence conclusion is stated in `FiniteMeasure ℝ` so it can be used
directly with any test-function theorem for that topology.

The proof also uses `iIndepFun_iff_hasLaw_pi_pi` from Mathlib, Tau Ceti's
`iIndepFun.matrix_col` and summable-tail Borel–Cantelli lemma from
`TauCeti.Probability.Independence.Matrix` and
`TauCeti.MeasureTheory.OuterMeasure.BorelCantelli`. The Gaussian hypothesis of the
exercise is unnecessary. The fourth-moment bound is retained for the mean convergence
theorem. The concentration steps now take arbitrary complex data matrices with independent
columns and real scales, including scales that vary with the matrix size. They use
`Matrix.normalizedResolventTrace` and
`Continuous.matrix_normalizedResolventTrace_of_isHermitian` from
`TauCeti.Analysis.Matrix.Resolvent.NormalizedTrace` in place of the repeated inverse-trace
measurability argument. A positive eventual lower bound on the aspect ratio suffices for
almost sure concentration. Its convergence is used in the Marchenko–Pastur limit itself. The
summability hypothesis supplies the almost sure statement even when the matrices at
different sizes are coupled arbitrarily.

Octo served LML revision `f94d0a47e8203a1162922f2c7d3c1ae40122baad`.
The query on dense-set convergence led to Mathlib equicontinuity through Lean Explore,
while exact search of the pinned Tau Ceti sources found the directly applicable resolvent
theorem. The query on a rank bound for the Hermitian resolvent trace found the pinned
rank estimate through Lean Explore. The query on almost sure Marchenko–Pastur convergence
found `TauCeti.Probability.marchenkoPastur_ae`. Its common-law infinite-array hypothesis
allows a finite second moment and complex entries. The LML theorem retains heterogeneous
real entry laws on arbitrarily coupled arrays of finite matrices with the stated fourth
moment and growth conditions.

Follow-up consolidation:

- [ ] Consider replacing the explicit trace expression in the mean-convergence file with
  `Matrix.normalizedResolventTrace` and using
  `Continuous.integrable_normalizedResolventTrace` from
  `TauCeti.Analysis.Matrix.Resolvent.Integrable` for the mean-integrability step. The
  concentration statements already use the normalized trace. The real mean proof still
  uses the existing bounds for its explicit trace.
- [ ] Compare the private `binomialRandom_real_le_of_bounded_differences` against
  `TauCeti.Probability.McDiarmid.RCLike` before adding any additional concentration API.

For Exercise 1.6, the Octo queries on equality of independent countably valued variables
and the measure of their diagonal found coordinate and singleton-fiber results. The second
Lean Explore query found `Measure.prod_diagonal` and `Measure.hasSum_prod_real_diagonal`.
Pinned source inspection found `Measure.prod_real_diagonal`, which handles the real-valued
sum directly. The Potts proof imports `TauCeti.MeasureTheory.Measure.Prod` and
`TauCeti.MeasureTheory.Constructions.Pi` to use these general results.

- Q1 checked — Mathlib's product laws, finite sums, and filter limit lemmas cover the
  elementary steps. Octo did not find a Mathlib theorem giving the Gram concentration bound.
- Q2 changed — replaced the duplicated Stieltjes continuity and Potts diagonal proofs
  with pinned Tau Ceti theorems and used Tau Ceti's general rank estimate for the
  column update bound.
- Q3 changed — the column bound permits any real scale, and the concentration statements
  permit complex data and arbitrary independent column laws. Almost sure concentration
  uses an eventual positive lower bound for the aspect ratio. The limit theorem itself
  keeps the full aspect-ratio limit and the hypotheses of the existing mean theorem.
- Q4 checked — the independent-column proof uses no row-index decidability, unlike
  the matrix-inverse statements. The concentration theorems use no entry moments.
- Q5 checked — the new and refactored proofs are under 50 lines. The standalone
  Marchenko–Pastur proofs each use fewer than 5,000 heartbeats.

Verification during this pass: `/tmp/lml-mp-base.log` records the baseline name collision,
`/tmp/lml-mp-axioms.log` records the axiom audit before the final concentration
generalization, and the final scratch elaboration and heartbeat checks use
`/tmp/lml-MPComplexSequence.lean` and `/tmp/lml-MPFinalHeartbeats.lean`.
At `d42b6e2c`, the full build (16,793 jobs), lint for the four touched modules,
`mk_all --check`, `checkdecls`, and both blueprint scripts passed. The final build and
lint logs are `/tmp/lml-mp-final-root.log` and `/tmp/lml-mp-final-lint.log`. The final
generalized concentration and Potts declaration axiom checks are in
`/tmp/lml-mp-axioms-scratch.log` and `/tmp/lml-potts-axioms-scratch.log`.

## Review of the commits f050071b..2c0eabd1 (2026-12-22)

This review covers the Chapter 1, 2, 8 and 9 parts of the last 50 commits. The main statements were read in Lean; the proofs were only sampled.

**Verdict.** The commits follow the plan, and the items marked DONE that were checked are established by the Lean statements. The seven checked theorems (`tendsto_integral_log_spikeWignerZ`, the two `selfConsistent_iff` theorems, `eq_second_moment_sub_mmse_of_isMaxOn`, the state evolution from the top, `ae_rfimWindowPartition_bounds`, `exists_integral_softmax_add_eq`) use only the standard axioms.

**What the statements say.**

- `tendsto_integral_log_spikeWignerZ`: for a bounded prior and `lam ≥ 0`, the mean free entropy per spin converges to the supremum of the replica-symmetric potential over `[0, R²]`.
- Exercises 8.1 and 8.2: a positive solution of the self-consistent equation exists if and only if `lam > 1`, for the Gaussian and the Rademacher prior. For the Gaussian prior this is a statement about the scalar equation only; the limit theorem above needs a bounded prior.
- Chapter 9: the cavity decomposition, the denoiser and the state evolution *recursion* are proved. That AMP follows this recursion (Theorem 16) and the cavity limits (9.13), (9.28) are not proved, as the file docstrings say.

**To do, in order.**

1. Add `rfimWindowPartition_def` (`ConstrainedFreeEntropy.lean`). The other new definition without an unfolding lemma, `symPairsWithBotEquiv`, is used only through `sum_symPairs_withBot`, which is enough.
2. Remove `let` from three statements: `sum_spikeWignerEnergy_withBot` (`SpikeCavity.lean`), `hasDerivAt_gibbs_mean_magnetization` and `hasDerivWithinAt_sSup_sq_add_binEntropy_zero_of_one_lt` (`Magnetization.lean`). For the second one, state it with `Measure.count.tilted` averages.
3. State the mismatched-prior inequality `integral_log_scalarChannelZ_le_of_prior` once for `gaussianChannelZ` (already listed as open in the Octo findings of 22 December).
4. `MonotoneIterate.lean`: Mathlib's `isFixedPt_of_tendsto_iterate` gives a similar fixed-point step, but it asks for `ContinuousAt`; ours has only `ContinuousOn`. Keep the present proof, or propose the `ContinuousWithinAt` version to Mathlib.
5. Three new proofs are over 50 lines, contrary to the Q5 entry above: `integral_log_scalarChannelZ_le_of_prior` (about 61), `exists_pos_rademacher_selfConsistent_of_one_lt` (57), `limsup_integral_log_spikeWignerZ_le` (53).
6. Add to the blueprint and `lean_decls`: the `ScalarChannelMismatch.lean` results, `HoeffdingLogSumExp.lean`, and the two theorems of `MonotoneIterate.lean`.

**Update after b1666151 (same day).** Items 1 and 2 above are done: `rfimWindowPartition_def` exists, and the `let`s are gone from `sum_spikeWignerEnergy_withBot`. Item 3 is in progress in the working tree (`integral_log_gaussianChannelZ_le_of_prior`). The missing factor `λ` in (9.4) of the book is recorded in the blueprint. The limit theorem with the supremum over all `m ≥ 0`, as in the book, and (8.2) at every maximizer over `[0, ∞)` are in `SpikePhaseTransition.lean`; the convergence of the state evolution from below and from above a fixed point is in `SpikeStateEvolution.lean`.

**Hypotheses against the book.** The one substantial extra hypothesis is the bounded prior `|x| ≤ R`. The book allows a general prior, and its Exercise 8.1 uses `N(0, 1)`, so the limit theorem does not cover that example. The present proof uses the bound for Gaussian integration by parts and for Hoeffding's inequality, but no counterexample is known for unbounded priors with enough moments. Removing it needs a truncation argument.

**Improvements still to apply.** The proofs are in `docs/agent_reports/20261222_audit_last_50_commits/lean/` of the outer repository.

- `RoundTwo.lean`: `integral_map_rademacher` without continuity; the variance bound for any almost everywhere measurable bounded variable; the log-partition function of a separable channel is monotone for every nonzero `ν' ≤ ν`, not only for restrictions. The callers of the last two were not compiled.

**Kept as they are.** The scalar and spike channels keep a prior on `ℝ` with bounded support, because the free entropy, the bins `[-R², R²]` and the thresholds use it. The integral bounds for `separableLogZ` keep probability measures, because every caller has one. `GartnerEllisFinite.lean` is stated for finite Gibbs sums, which is its only use.

## Status (22 December 2026): Theorem 16 proved

This replaces the earlier "open" entries on AMP state evolution (the Chapter 9 task list, the DONE note on adaptive conditioning
and the audit verdict above). Route (simpler than the plan from the literature: no non-degeneracy assumption and no
covariance between iterations):

1. `map_goeMul_adaptive`: a GOE matrix queried adaptively along orthonormal-or-zero vectors, in law.
2. Gram-Schmidt queries of the iterates, exact decomposition (`AMPIteration.lean`, `AMPStep.lean`); the Onsager
   term cancels exactly up to the error of its coefficient.
3. Induction with a strong law uniform over bounded coefficients and Stein's identity (`AMPStateEvolution.lean`).
4. Posterior-mean denoisers give `(mu, tau) = (sqrt lam m, sqrt m)`, `m' = q(lam m)` (`AMPBayes.lean`).

Kept hypotheses and why: bounded prior and denoisers (the uniform strong law uses a bounded `Psi`); derivative
Lipschitz (the Onsager coefficient is averaged by the same law); fixed number of iterations (the book claims no
more). Not done, no caller: pseudo-Lipschitz tests, side information, non-separable denoisers.


## Chapters 10--18: inventory and plan (23 December 2026)

Scope (user): finish up to the end of the source text. Line numbers refer to the source text.
`P` = prove; `R` = already in the library (cite it in the blueprint); `O` = leave out, with the reason
to be written in the blueprint gap remark.

### Chapter 10, stochastic block model (lines 4913--5252)
- Done (10.5)--(10.6): the heterogeneous independent-edge graph law, joint normalization,
  Bayes' rule at a positive-mass observation and the rescaling of present-edge factors at fixed
  graph. See `IndependentEdgeMeasure.lean`, `BlockModel.lean` and the part 3 blueprint.
- Done, finite expectation in (10.8): `ProbabilityTheory.compProd_apply_label_eq_estimator`.
  It allows any measurable label feature of the parameter and a finite observation kernel.
- Done, finite form of (10.9): `ProbabilityTheory.measureReal_prod_eq_perm_le` (rearrangement
  inequality for two independent samples). O: exchanging the maximum over permutations with the
  expectation as `N -> infinity` needs the concentration the text assumes.
- Done for (10.14)--(10.16) under explicit field and message-error bounds. The proof controls
  the normalized update in `ℓ¹`, with error at most `2 ε exp H`, where `ε` is the sum of
  the Taylor, message-change and omitted-vertex budgets and `H` bounds the field. The
  blueprint gives the `N⁻¹` specialization and states its additional hypotheses.
- Done (10.13): `BlockModel.sum_abs_normalizeWeights_mul_one_sub_sub_le` controls
  the change from omitting one factor by twice the maximum success probability.
- Done (10.30), (10.31), (10.33), (10.36)--(10.37): `BlockModelBP.lean` and
  `inference_zdeborova_part3.tex`. Chapter 6's Potts and Chapter 10's block-model derivatives now
  use one proof of `TauCeti.hasDerivAt_normalizeWeights_mul_prod`.
- R (10.35): the finite variance calculation reuses `IndepFun.variance_sum` and
  `variance_const_mul`. Lean Explore also found Tau Ceti's weighted-coordinate result.
  The finite result has an arbitrary actual leaf count and needs only pairwise independence.
- Done (10.39)--(10.41): `BlockModel.hasDerivAt_bpUpdate_dart`, the Kronecker product of the
  transposed `SimpleGraph.hashimotoMatrix` (Tau Ceti) and the transfer matrix.
- Done Exercise 10.1 (the finite estimate `Real.abs_neg_sum_log_one_sub_sub_sum_le`) and
  Exercise 10.2 (`BlockModelLearning.lean`). (10.23) writes the global term as `n^T c n / 2`; the
  stationarity identities are exact with the average marginal `m` in place of `n`, and with `n`
  the derivative in `n` has an extra term unless the degrees are balanced.
- O: exactness conjecture (10.24)--(10.26), phase diagram, numerics, spectral-method optimality.

Chapter 10 reuse audit. Octo at LML revision `f1bc3d4562ba9398cf77944da273f3336ad38096` returned
`Potts.hasDerivAt_bp_update_uniform` for “derivative of a normalized finite vector of weights with
respect to a single incoming belief propagation message” and `SimpleGraph.bpProduct` for “belief
propagation finite spin update normalized product of affinity weighted sums.” The latter uses
`ℝ≥0∞` integrals for dependent state spaces, so keep that measurable model for the tree proofs.
Lean Explore found `TauCeti.normalizeWeights_const_mul` for “normalized finite weights unchanged
by multiplying every weight by the same nonzero factor.” The pinned `NormalizeWeights.lean` also
provides the normalization operation itself. Removed `BlockModel.bpUpdate` and its unfolding lemma.

The common derivative works over any nontrivially normed field and any finite label alphabet.
Each incoming factor may have its own baseline and the remaining factors cancel. The block-model
fixed point works over a semifield with the single condition that the common factor is nonzero,
including the case of no incoming neighbors. The transfer-matrix statement uses a weighted sum
of one column in place of symmetry. Keep real logarithms and square roots in the free-entropy and
threshold statements. The coordinate derivative varies one message entry with the external field
held fixed, as in (10.33); the derivative of the endogenous field is a separate issue.
The equal-size transfer matrix is a scalar multiple of Tau Ceti's
`Matrix.centeringMatrix`; its action reuses `Matrix.centeringMatrix_mulVec_apply` rather than
recomputing the diagonal and off-diagonal sums. Octo's analogous action query returned
`Potts.sum_stability_entry_mul`; that statement allows an independent real parameter `q`
and stays available. The pinned centering matrix uses the actual cardinality of the alphabet.

For (10.5)--(10.6), Octo's independent-edge search returned only homogeneous
`SimpleGraph.binomialRandom` results. Lean Explore also found
`ProbabilityTheory.posterior_apply_singleton_eq_div` in the pinned
`TauCeti.Probability.Kernel.Posterior`, which directly supplies Bayes' rule at a positive-mass
graph. The new edge law uses Mathlib's Bernoulli product, recovers `binomialRandom` for constant
probabilities and takes arbitrary countable vertex types for the probability instance. The model
kernel accepts countable discrete labels, uses unordered label pairs for symmetry and takes a
product prior on a finite vertex type. The posterior uses a countable sum, which is a finite sum
when the label type is finite. The finite rescaling proof uses `normalizeWeights_const_mul`
again and only requires a nonzero scale when there is an edge. Use the existing general
posterior identities for the remaining finite-size overlap calculations.

The non-edge error bound grew out of searches for “absolute difference between two
finite products of factors in the unit interval bounded by sum of absolute differences of the
factors” and “quadratic bound for exp negative x minus one plus x for nonnegative real x”.

- Replaced the real common-bound `Finset.abs_prod_sub_prod_le_pow_mul_sum` with
  `TauCeti.norm_prod_sub_prod_le_pow_mul_sum_norm_sub` at three callers and in the
  blueprint. The distinct per-coordinate bound now works over `SeminormedCommRing`.
- Replaced `Real.exp_neg_le_one_sub_add_sq_div_two` with
  `Real.exp_le_one_add_add_sq_div_two_of_nonpos` at both row-sum negative-moment callers.
- Added `Real.abs_prod_one_sub_sub_exp_neg_sum_le` and its subset version.
  The pinned homogeneous binomial bound `Real.exp_neg_mul_sub_one_sub_pow_le` uses a common
  step with `u < 1` and bounds the error by `m u²/(1-u)`. The heterogeneous estimate allows
  terms in the closed unit interval and gives the sharper bound `∑ x_i²/2`.
- Octo at revision `f1bc3d4562ba9398cf77944da273f3336ad38096` returned the duplicate LML
  product and exponential lemmas for the two searches above. The finite product versus exponential
  search returned `Complex.tendsto_prod_one_add_exp`, a convergence theorem. Lean Explore returned
  the complex exponential-product bound used in the CLT, with different factors. It found
  `TauCeti.abs_prod_sub_prod_le_sum_abs_sub` and the nonpositive quadratic bound for the component
  errors. The L¹ normalization search returned the existing LML
  `MeasureTheory.integral_abs_div_integral_sub_div_integral_le`, which supplies normalization
  using counting measure on the label type.

Quality pass for the non-edge batch.

- changed — Q1. Used Mathlib's exponential sum formula and tangent bound. The existing
  measure-theoretic density perturbation lemma supplies the normalization argument.
- changed — Q2. Deleted the two overlapping declarations and migrated their callers to the
  pinned Tau Ceti normed-product and Taylor bounds.
- changed — Q3. Weakened the per-factor bound to seminormed rings using
  `Finset.norm_prod_le'`. The raw exponential estimate includes factors
  at the endpoints. The normalized estimate needs just one label of positive weight with
  strictly positive original factors, which ensures both normalizers are positive.
  The error budget is inferred to be nonnegative from the hypotheses.
- checked — Q4. Decidable equality is required to form an erased set or set difference.
  The underlying estimate with identical index sets needs neither an enumeration nor
  decidable equality.
- checked — Q5. Taylor error, subset error and normalization are separate proofs.
  The rate remark states explicitly the small-message-change assumption used to obtain
  the printed order. The normalized result handles the empty product.

Chapter 10 quality pass.

- checked — Q1. Mathlib's binomial graph is homogeneous. Its Bernoulli and product measure
  operations are sufficient for the new heterogeneous law. The derivative uses Mathlib's
  quotient rule.
- changed — Q2. Reused Tau Ceti normalization, centering and Bayes at atoms, and replaced
  a second model-specific quotient derivative by the same proof used by the Potts theorem.
- changed — Q3. Dropped symmetry from the derivative's hypotheses in favor of the required
  column moment. The heterogeneous law needs countability for the common probability-one
  event that every diagonal coordinate is absent. Strictly positive observation mass is needed
  because Bayes' rule does not determine a posterior at a null atom.
- checked — Q4. The graph kernel does not need an enumeration of vertices or labels.
  Enumeration remains for the finite products and for conversion of the rescaled posterior to
  finite real weights.
- checked — Q5. Separate proofs handle the graph law, posterior and edge rescaling. The common
  derivative proof and each application are below 50 proof lines.

Octo's finite overlap search found `integral_posterior_pair_eq_integral_prod` and
`measureReal_overlap_eq_integral_tsum_sq`. The latter already handles countable labels
through an infinitely exchangeable overlap array. For finite-graph marginals, the pair-product
diagonal formula `MeasureTheory.Measure.prod_real_diagonal` avoids creating an infinite array.
The selected-label formula follows from `compProd_posterior_eq_map_swap` and the sections of
the measurable agreement event. The maximum over permutations in (10.9) needs its own argument
before it can pass through posterior averaging. For each fixed permutation, the conditional mean of
`∑ᵢ μᵢ(π(sᵢ*))` is `∑ᵢ ∑ₐ μᵢ(a) μᵢ(π(a))`. Each inner sum is bounded by
`∑ₐ μᵢ(a)²`, since a permutation preserves the squared norm. The identity permutation
attains equality for the conditional means. Octo found `NTK.dotProduct_sq_le_mul_self`
and Lean Explore found `Matrix.dotProduct_sq_le_dotProduct_self_mul_dotProduct_self`.
This reduces the limit with maximum outside the sum to controlling the deviation from
its conditional mean uniformly over the finitely many permutations.

Verification of this batch. The six changed Lean modules built in an isolated output tree,
passed the Batteries lint driver, and the new mathematical declarations use only `propext`,
`Classical.choice` and `Quot.sound`. Import-list and blueprint dependency checks passed.
The full blueprint rendered after making the perceptron chapter's alpha heading safe in
PDF bookmarks. The final Chapter 10 excerpt rendered with the variance citation. The
repository-wide Lake build and compiled declaration registry check are pending. The book
suite still has the documented Node 26 navigation failure. The same navigation tests passed
in a temporary CommonJS directory.

### Chapter 11, the spin glass game (lines 5255--5568)
- P (11.1)--(11.3): the posterior is the Ising model, `p = 1 / (1 + e^{2 beta})`.
- P (11.9)--(11.20): the `atanh` form of the pair-factor BP update (reuse Chapter 6 Ising recursions).
- P (11.25)--(11.30): the linear stability threshold and its dense limit.
- P (11.31)--(11.46): the exact identity behind the Onsager term where possible; the Taylor steps
  are O (heuristic derivation; the algorithm is analysed by the state evolution theorem).
- R (11.59)--(11.65): state evolution (Gaussian noise: `ampStateEvolution_ampBayesDenoiser`);
  binary noise `J = +-1` instead of Gaussian is O (universality, not proved by the notes).

#### Chapter 11 status (23 December 2026)

Done, in `GraphicalModel/NoisyParity.lean` (blueprint `thm:inference-zk:noisy-parity`,
`thm:inference-zk:noisy-parity-threshold`): (11.1)--(11.3) for any finite set of configurations and
observed signs; `1 - 2p = tanh beta`; the corrected (11.26); (11.30).
Already covered: (11.9)--(11.20) by `SimpleGraph.IsTree.integral_tilted_ising_eq_tanh`;
(11.59)--(11.65) for Gaussian noise by `ampStateEvolution_ampBayesDenoiser`.
Not formalized: the linear stability argument (11.23)--(11.25) as a statement about the transition,
the Taylor expansion (11.31)--(11.46) (heuristic), binary noise in state evolution (universality).
Kept: the noise law lives on `{1, -1}`; other alphabets have no caller.

### Chapter 12, AMP and state evolution (lines 5570--6606)
- Covered, no new theorem (blueprint `rem:inference-zk:amp-covered`): (12.3)--(12.5) is the law of
  large numbers; Theorem 17 (12.10)--(12.11) is zero spike in
  `tendsto_measureReal_ampField_goeAction`; (12.81)--(12.82) is `integral_norm_sub_sq_condExp_le`;
  (12.85) is the Nishimori identity.
- Done (23 December) (12.15), (12.48): joint state evolution at any finite family of times,
  `tendsto_measureReal_ampField_goeAction_joint` with covariances `ampCovariance`; the single-time
  theorem is now its corollary. The induction is in `Gaussian/AMPInduction.lean`. Kept: the
  denoisers are bounded with bounded Lipschitz derivative and the signal is bounded (as for one
  time); the noise is Gaussian.
- Done (23 December) (12.49)--(12.55): `Moments/GaussianCovarianceMap.lean`: `gaussianCovMap` is
  increasing and convex, its left derivative is the map of `f'`, and it is nonexpansive iff
  `E f'(sqrt q Z)^2 <= 1` (both directions), for bounded `C^1` `f` with bounded derivative. Octo
  (`repo:anhhuyalex/LML`, `mathlib`, revision `39fb66e4`): Price/Mehler derivative; Gaussian
  smoothing semigroup; only the Lipschitz estimate `abs_integral_comp_mul_comp_sub_le_of_variance_eq`
  and a `logMeanExp` semigroup existed, both kept.
- Covered (12.56)--(12.62): the recursion is state evolution with `f = tanh`; the AT criterion is
  `lipschitzOnWith_one_gaussianCovMap_iff` (remark: the source omits `beta^2`).
- O (12.63)--(12.65): 1RSB state evolution, cited.
- Covered (blueprint `rem:inference-zk:amp-covered`) (12.66)--(12.80): `ampField` is already the
  spiked iteration; (12.83)--(12.84): `ampBayesDenoiser`; (12.171)--(12.172): definitions.
- Done (23 December) (12.87)--(12.100): `tendsto_measureReal_rectAmpField_fst`, `_snd`
  (`AMPRectangular.lean`, chain construction in `AMPRectangularChain.lean`), blueprint
  `thm:inference-zk:amp-rectangular`. It uses item G1 below (side information and blocks).
- Done (23 December) (12.107)--(12.109): `tendsto_measureReal_ampField_matrix_sq_error`
  (`AMPBayes.lean`), the matrix error tends to `rho^2 - q^2` in probability; (12.108) omits the
  square and a sum. New on the way: convergence to a constant on spaces that change with the index
  (`tendsto_measure_le_edist_comp_of_continuousWithinAt`, `_prodMk`,
  `forall_tendsto_measureReal_le_dist_iff`; the fixed-space continuous mapping theorem is now a
  corollary) and `Finset.sum_sum_sq_mul_sub_mul`. Octo (`repo:anhhuyalex/LML`, `mathlib`):
  continuous mapping in probability on varying spaces; only the Slutsky pair lemma existed.
  (12.110) is the MMSE inequality and is not restated.
- Done (23 December) (12.101)--(12.103): `SpikeMutualInfo.lean`. The spiked model is the Gaussian
  channel for `(x_i x_j / sqrt N)_{i<=j}`, so the existing `klDiv` identity and free entropy limit
  give `I/N -> lam rho^2/4 - sup f_RS`, for bounded priors and `lam > 0`. Octo
  (`repo:anhhuyalex/LML`, `mathlib`): spiked Wigner mutual information; scaled standard Gaussian
  (reused Tau Ceti `map_add_smul_multivariateGaussian`). `measurable_gaussianChannelZ` is now
  public.
- O (12.111)--(12.115): the area-theorem argument is not rigorous as written; its conclusion is
  `tendsto_integral_log_spikeWignerZ` plus I-MMSE.
- Done (12.116)--(12.129): AMP fixed points are eigenvectors (`LinearAlgebra/AMPFixedPoint.lean`,
  blueprint `thm:inference-zk:amp-eigenvector`); the maximiser on the sphere is Mathlib's
  `IsSelfAdjoint.hasEigenvector_of_isMaxOn`; (12.126)--(12.128) is `gaussianPrior_selfConsistent_iff`
  at `m = q^2`, so no new theorem. The BBP eigenvalue theorem is not formalized.
- (12.154) done (23 December): `Lasso.isLassoMinimizer_iff_eq_softThreshold`, an equivalence, for
  the library's existing signed lasso. Octo queries (`repo:anhhuyalex/LML`, `mathlib`, revision
  `dfb33397`): proximal fixed point as minimizer; subgradient of a proximal minimizer. Reused
  `IsLassoMinimizer` and Tau Ceti's `eq_softThreshold_iff`; the positive lasso already had KKT
  conditions (`LCP.lean`). Kept: coordinatewise proof for the lasso; the general
  `IsMinOn (f + h) <-> -grad f in subdifferential h` is
  `HasFDerivWithinAt.hasSubgradientWithinAt_add_iff`, which would need the derivative of the loss.
- Done (23 December): ridge formulas (12.161)--(12.168),
  `LinearRegression/RidgeStateEvolution.lean`, correcting (12.163) and (12.164). The limits hold
  along any shrinkage tending to `min alpha 1`. Octo (`repo:anhhuyalex/LML`, revision `a9ec7771`):
  the double descent files have the same curve for finite designs, not the state evolution fixed
  point; nothing to merge.

### Chapter 13, planted colouring (lines 6613--6807)
- Done (Section 13.2.3): the recursion is the coverage probability of independent samples,
  `MeasureTheory.measureReal_pi_forall_exists_mem` and `_of_disjoint` (`PiHitting.lean`), for any
  finite family of targets; blueprint `thm:inference-zk:coverage`.
- (13.9) is `BlockModel.one_lt_mul_sq_iff` after substituting `c_in`; remarked, not restated.
- Not formalized: the broadcast tree process, contiguity, clustering, `c_r = q log q (1 + o(1))`.

### Chapter 14 (lines 6809--7016)
- Covered (14.2): `Psi'(m) = Phi` is `hasDerivAt_sSup_image_add_mul` and
  `HasDerivAt.eq_of_isMaxOn_sSup_image_add_mul` (as for (15.49)); `Sigma'(Phi) = -m` is Fermat's
  condition at an interior maximum. (14.3) is a definition.
- Done, survey propagation messages: colour messages are `measureReal_pi_forall_exists_mem` with a
  forbidden set; the joker message is `measureReal_pi_two_le_card_missed`. **Erratum:** the notes'
  `n_*` omits the factor `|V| - 1`.
- Not formalized: that SP counts clusters, the colourability conjecture.
- Exercise 14.1(b) done (23 December): `RandomSubcube.tendsto_measureReal_exists_mem` and
  `_forall_notMem`, for any symbol law. The sampling step is `MeasureTheory.tendsto_measureReal_pi_*`
  (`PiHitting.lean`), which the maximum of Gaussians now uses too. Exercise 14.1(c) is done: `RandomSubcube.tendsto_measureReal_log_cluster_count`,
  `_exists_cluster`, `complexity_add_le`, `_eq`, `zero_le_complexity_iff`, from the general hit
  count `tendsto_measureReal_pi_log_ncard_div` (`PiHitting.lean`) and the two-point Gibbs
  inequality `Real.binEntropy_add_mul_log_add_le_log_add`. 14.1(a) is immediate (alpha_s = 1).
  Not formalized: that the total entropy is `max (Sigma + s)` over `Sigma >= 0` (overlaps between
  clusters).

### Chapter 15, random energy model (lines 7018--7471)
- P (15.3)--(15.12): the free energy of the REM, almost surely and in mean (both phases). Priority.
- P (15.17)--(15.20) moment formula and lower bound; (15.23)--(15.29) the 1RSB algebra.
- P (15.30)--(15.39): `E Y -> max 0 (1 - beta_c / beta)`; reuse the Poisson--Dirichlet files.
- P Exercise 15.1 (p-spin moments; decorrelation as `p -> infinity`), 15.2 (second moment of `Y`),
  15.3 (maximum of Gaussians; the denoising rule).
- O: Carleman remark beyond citation; replica manipulations at non-integer `n`.

#### Chapter 15 status (23 December 2026)

Done, in `Gaussian/IidLogSumExp.lean` for any index type with `log |I| -> infinity`:
- (15.11)--(15.12) in mean and in probability (blueprint `thm:inference-zk:rem-free-entropy`). The
  REM is `t = beta / (2 sqrt (log 2))`; no separate theorem, since it would only instantiate.
- Exercise 15.3, first part: the maximum of the Gaussians.
- (15.3)--(15.8) by another approach: we bound `Z` from both sides and do not construct the limit
  of the entropy density of each energy window.

- (15.13)--(15.19), (15.62): the integer moments of any Gaussian partition function,
  `integral_sum_exp_pow_of_hasGaussianLaw` (`Gibbs/Gaussian/PartitionMoment.lean`). (15.20) is its
  diagonal terms and is only remarked.
- (15.39)--(15.42): the mean participation ratio tends to `max 0 (1 - 1/t)`,
  `tendsto_integral_sum_sq_gibbs_gaussian` (`Gaussian/IidParticipation.lean`), by another
  approach: the derivative of the free energy, not the replica method.

Not formalized, and why: the continuation `n -> 0` and the RS/1RSB ansatz (15.21)--(15.38),
(15.63)--(15.65) are not proofs, and their conclusions for the REM are (15.11)--(15.12) and the
participation ratio above. (15.66) needs the Poisson--Dirichlet limit of the Gibbs weights.

(15.43)--(15.59): (15.49) and differentiability of the potential are the existing envelope theorems
of `UniqueMaximizerEnvelope.lean` with slope `l f = f` (blueprint
`rem:inference-zk:rem-complexity`); no new Lean. The decomposition into states is heuristic.

Exercise 15.1 part 4 is done: `SpinGlasses.tendsto_integral_purePSpin`, from the general
`tendsto_integral_dotProduct_pi_gaussianReal`. **Erratum:** antipodal configurations do not
decorrelate, since `H(-sigma) = (-1)^p H(sigma)`.

Almost sure convergence is done (`ae_tendsto_log_sum_exp_gaussian_div_log_card`), from the new
criterion `MeasureTheory.ae_tendsto_zero_of_summable_measureReal`, which the Marchenko--Pastur
almost sure theorem now uses too. The denoising part of 15.3 is done
(`tendsto_measureReal_forall_lt_spike_gaussian`, `_zero`); **source note:** with fixed noise
variance no O(1) signal is recoverable, so the statement uses variance `Delta / log Omega`, with
threshold `Delta = 1/2`. The limit in probability now uses the sub-Gaussian tail instead of the
variance bound.

Chapter 15 has no open provable item.

Refactor (23 December): `NTK/Initialization/GaussianAlgebra.lean` removed. Its model-independent
facts are in `GaussianGram.lean`; `stdGaussian_inner_family`, `stdGaussian_inner_pair` and
`gaussianMatrix_mulVec_pair` were thin wrappers and `map_pi_rows_eq_pi` was `Measure.pi_map_pi`.
The two LDP bounds used by Varadhan's lemma are now definitions (`LDPUpperBound`,
`LDPLowerBound`), and `tendsto_inv_mul_log_integral_exp_of_ldp` is derived from Tau Ceti's
`HasLDP.laplacePrinciple` through `hasLDP_comap_of_ldpBounds` (subtype `K`, rate shifted by its
lower bound). `RegularSpace` was dropped.

Second Chapter 15 audit (Octo, scope `repo:anhhuyalex/LML`, revision `a9ec7771`): derivative of
limits of convex functions; integer moments of a Gaussian partition function; participation ratio
from the derivative of the free energy; no sample in a set; derivative of a piecewise function.
- A first draft of the participation ratio re-proved convexity and derivative convergence; it now
  applies the existing `tendsto_mul_integral_covariance_sub_deriv`.
- `PiHitting.lean` is stated for independent samples with different laws and sets; callers changed.
- Kept: `integral_sk_partition_pow_eq` (SK) could be derived from the general moment formula, but
  still needs the covariance computation, so nothing is saved. The moment formula is for finite
  index sets; a measure space version needs Fubini and has no caller.

#### Duplicates and generalizations (Chapter 15 audit)

Octo queries (scope `repo:anhhuyalex/LML`): union bound for a maximum of sub-Gaussian variables;
lower tail of a number of successes; lower bound on the standard Gaussian tail; sub-Gaussianity of
a scaled Gaussian coordinate. Served revision `dfb33397`. Tau Ceti was searched with `grep`.

Done:
- A first draft proved its own Chebyshev bound on the number of successes; it was replaced by the
  existing and sharper `measureReal_sum_le_le_exp`.
- The finite lower bound holds for i.i.d. samples of any law, not only Gaussians.
- The Gaussian tail lower bounds are in `MillsRatio.lean`.
- New `HasSubgaussianMGF.measureReal_exists_ge_le`: union bound for a maximum, no independence.
- `NTK.hasSubgaussianMGF_id_gaussianReal_zero_one` duplicated `hasSubgaussianMGF_id_gaussianReal`;
  deleted, caller and blueprint changed.

Kept, and why:
- `measureReal_pi_log_sum_exp_lt_le` takes one law for all coordinates; no caller needs different
  laws.
- `NTK.prob_max_abs_gaussianReadout_ge_le` is two-sided and is not an instance of the one-sided
  union bound.
- The limit theorems are stated for the product measure; another i.i.d. standard Gaussian family
  has the same joint law.

### Chapter 16, linear estimation (lines 7479--8028)
- Done: (16.25) `gaussBernoulli_posteriorMean`, from the reweighting identity
  `integral_mul_exp_neg_sq_gaussianReal` (`Gaussian/QuadraticReweighting.lean`, blueprint
  `thm:inference-zk:gauss-bernoulli`).
- Covered (blueprint `rem:inference-zk:linear-estimation`): (16.10), (16.14) by
  `hasDerivAt_integral_tilted_mul_self`; soft threshold (16.84)--(16.89); binary input (16.31).
- Errata: (16.58) and (16.67) need `Sigma_i`, not its inverse, in front of the sum.
- Not formalized: the r-BP and G-AMP derivation (16.4)--(16.63) (uncontrolled expansions),
  (16.70) (cited).
- (16.29) is `setIntegral_Ici_id_gaussianReal` under `z = omega + sqrt V w`; not restated.

### Chapter 17, perceptron (lines 8030--8146)
- Covered (blueprint `rem:inference-zk:perceptron`): the zero-temperature limit of `Z(beta)` is
  `tendsto_sum_exp_neg_mul_atTop_card_filter_eq_zero`.
- Not formalized: replica formula and capacity `0.83` (open, as the notes say), `1.245`, `1.493`.

### Chapter 18, high-dimensional regression (lines 8148--end)
- Covered (blueprint `rem:inference-zk:regression`): Section 18.1 = Section 12.7; the `alpha > 1`
  least squares limit follows from `integral_trace_inv_gram_gaussianMatrix`; (18.32)--(18.33) is
  the Schur complement decomposition in Mathlib.
- Done (23 December): minimum-norm risk for `alpha < 1`, `DoubleDescent/MinimumNormRisk.lean`
  (`tendsto_measure_minNormRisk_deviation`); it agrees with the ridgeless state evolution value.
  Reuses the design limits of the random-feature regimes with feature matrix `1`.
- Not formalized: message passing for correlated covariates (18.26)--(18.31).

Source errors checked by hand (details in the runner prompt): Chapter 14 `n_*`; (16.58), (16.67); (11.26); the missing `beta^2` in (12.62);
(12.163) and the `alpha < 1` error `E` (correct: `E = 1 - alpha + alpha Delta / (1 - alpha)`); (12.164).

### Duplicates and generalizations in the Chapters 11--18 code (23 December 2026)

Octo queries (`repo:anhhuyalex/LML`, `mathlib`, revision `a9ec7771`): inclusion--exclusion for a
union of events; product of two Gaussian densities; derivative of a tilted mean; envelope theorem;
zero-temperature limit; least squares risk for a Gaussian design; Ising message update; BBP fixed
point; flip-probability channel.

Done:
- The coverage probability re-proved inclusion--exclusion with indicators; it now uses Mathlib's
  `measureReal_biUnion_eq_sum_powerset`.
- The AMP eigenvector lemma holds over any division ring.
- No new theorem where the statement is an instance of an existing one (BP update, soft threshold,
  Kesten--Stigum, (12.126), tilted-mean derivative): blueprint cross-references instead.

Kept, and why:
- The Gaussian reweighting identity is one dimensional; the multivariate version needs matrix
  inverses and has no caller. `gaussianPDFReal_zero_one_mul_exp_sq_add_mul` (`ExpSq.lean`)
  completes the square for the standard Gaussian with a tilt of either sign; neither identity
  contains the other.
- The posterior of noisy parities is for signs; other alphabets have no caller.
- The ridge formulas are for unit signal variance, as in the notes.

### Duplicates and generalizations in the Chapter 10 code (23 December 2026)

Octo queries (scopes `repo:anhhuyalex/LML`, some also `mathlib`): derivative of normalized weights;
l1 distance of normalized weights under relative errors; Bethe free entropy of a pairwise model;
random graph with independent heterogeneous edges; posterior atom as normalized prior times
likelihood; sum over vertices of `log (a * b ^ degree)`. Served revision `dfb33397`. Tau Ceti was
searched with `grep`.

Done:
- The three `sum_abs_normalizeWeights_*` bounds were model-independent; they moved from
  `BlockModelBP` to `NormalizedProduct.lean` (namespace `TauCeti`), and the one-sided one is public.
- The derivative of normalized product weights now perturbs all factors (needed for (10.39)).
- New generic `posterior_real_singleton_eq_normalizeWeights` (`Bayes/FinitePosterior.lean`);
  `BlockModel.posterior_graphKernel_apply_singleton`, a restatement of Tau Ceti's
  `posterior_apply_singleton_eq_div`, was deleted.
- `TauCeti.hasDerivAt_log_sum_of_logDeriv` (`LogSumExpDeriv.lean`) generalizes
  `hasDerivAt_log_sum_exp_add_mul`, which is now proved from it.
- New `SimpleGraph.sum_log_mul_pow_degree`, used by the Potts and block-model Bethe free entropies.

Kept, and why:
- `map_mem_edgeSet_binomialRandom` could be stated for `independentEdgeMeasure` (independent, not
  identically distributed edges). No caller needs different probabilities; do it when one appears.
- `Potts.hasDerivAt_bp_update_uniform` is not an instance of `BlockModel.hasDerivAt_bpUpdate_const`:
  the two updates agree only on normalized messages. Both use the general derivative.
- `compProd_graphKernel_apply_singleton` stays: it is (10.5) with the edge product written out.

### Duplicates and generalizations, Chapter 12 code (23 December)

Octo queries (`repo:anhhuyalex/LML`, `mathlib`, revision `39fb66e4`): pairs with equal fibre laws;
multivariate Gaussian with constant covariance; Gaussian smoothing semigroup; two independent
Gaussian increments; Price/Mehler derivative; continuous mapping in probability.

Done: `map_prodMk_prod_congr` is in `MapProdFiberLaw.lean` and gives `map_prod_fst_eq_prod`;
`sum_inner_gramSchmidtNormed_mul_inner` replaced the one-vector Parseval lemma; the single-time
state evolution is a corollary of the joint one; `GaussianCovarianceMap.lean` reuses
`integrable_and_integral_comp_add_mul_prod_gaussianReal`,
`hasDerivAt_integral_comp_add_mul_gaussianReal` and `abs_integral_le_of_forall_abs_le` instead of
its own copies.

To do:
- D1 (done): the whole of `TendstoInMeasureUtil.lean` is model-independent and is now
  `ForMathlib/MeasureTheory/Function/ConvergenceInMeasureCalculus.lean`, namespace `MeasureTheory`.
  Generalized on the way: any filter instead of `ℕ` with `atTop` (bounded convergence needs it to be
  countably generated); values in pseudo-metric spaces, seminormed groups or seminormed rings
  instead of `ℝ`; matrix inversion over a normed field; continuity at a point is the `s = univ` case
  of continuity within a set.
- D2 (done): `map_mul_add_mul_prod_gaussianReal` is derived from `map_prod_add_gaussianReal`.
- G1 (done, see the third pass below): AMP with side information.

Kept: `gaussianCovMap` is for one real function `f` (monotonicity needs the two arguments to use the
same function; no caller for vector values); `f` is bounded with bounded derivative (no caller for
polynomial growth). `ampStateEvolution` keeps scalar iterates (matrix-valued AMP has no caller).


### Duplicates and generalizations, Chapters 12 and 18 (second pass, 23 December)

Octo queries (`repo:anhhuyalex/LML`, served revision `4303d567`): convergence in probability to a
constant on different probability spaces; expected squared norm of a rank-one spike signal; trace
and bias of the minimum-norm interpolator.

Done:
- D3: `Measure/Deviation.lean` had three real-valued copies of its normed-space lemmas
  (`measureReal_abs_sub_ge_le`, `measure_add_mul_deviation_le`,
  `tendsto_measure_add_mul_deviation`). They are deleted and the callers use the general ones.
  The general ones now allow any filter and any seminormed module with bounded scalar action.
- Proofs over 50 lines split in `SpikeModel.lean`, `SpikeUpperBoundLimit.lean` and
  `SpikePhaseTransition.lean`.

- D4: `SlutskyTightness.lean` is model-independent and is now in `ForMathlib/Probability/`. The
  bound behind the varying-space Slutsky theorem was a separate lemma until audit round 46, which
  shortened the proof and removed it.

Kept: `tendsto_measure_add_smul_deviation` is a case of `tendsto_measure_le_edist_prodMk` and
continuous mapping, but it is stated with norms, as its callers are, and follows from the
finite-sample bound in one step. The spike mutual information is stated for the Wigner spike only
(no caller for the Wishart spike).


### Duplicates and generalizations, AMP with side information (third pass, 23 December)

Octo queries (`repo:anhhuyalex/LML` served revision `4303d567`, and `mathlib` `v4.37.0-rc1`):
uniform law of large numbers over finitely many blocks with different laws; subsequences along
which finitely many sequences increase; marginals of an infinite product along an injection;
integral against the product of a finite mixture; measurability of a derivative in a parameter;
pushforward of a standard Gaussian under a row-orthonormal map.

Done:
- G1: AMP takes side information in any measurable space, per-coordinate denoisers, finitely many
  blocks with their own laws, and signal strength and denoisers that depend on the size.
- D5: `map_pi_gaussianReal_mulVec` is model-independent and is now in
  `ForMathlib/Probability/Distributions/Gaussian/StandardVector/PiMulVec.lean`.
- D6: `PairPotential.measurable_partial₂` uses `measurable_uncurry_of_hasDerivAt`, which follows
  from `stronglyMeasurable_of_hasDerivAt_param`.
- D7: the two block steps of the rectangular embedding share `chain_step`.
- The statements for `u^k` and `v^k` share one private block theorem; `IsAmpDenoiser` bundles the
  denoiser hypotheses of one side, and `IsAmpParameters.of_mul` scales denoisers by a convergent
  factor.

To do (no caller yet, recorded):
- AMP with matrix-valued iterates, or with infinitely many blocks.
- AMP denoisers with polynomial growth instead of bounded ones.
- Joint state evolution of `u^k` and `v^l` across the two chains of the rectangular iteration.

### Duplicates and generalizations, AMP with full memory (fourth pass, 23 December)

Octo queries (`repo:anhhuyalex/LML` served revision `4303d567`, and `mathlib` `v4.37.0-rc1`):
bounded partial derivatives give a Lipschitz function; product of bounded Lipschitz functions;
average bounded by a bound on the terms; law of large numbers over blocks with limiting
proportions; expansion along normalised Gram-Schmidt vectors; `Fin.cons` at the last index;
Gaussian integration by parts for an affine image; numbering a finite type block by block.

Done:
- `Fin.cons_apply_last` duplicated Mathlib's `Fin.cons_last` and is deleted.
- `lipschitzWith_of_abs_partial_le` (any finite index type) and `LipschitzWith.mul_of_norm_le`
  (any non-unital seminormed ring) are in `ForMathlib/Analysis/Normed/LipschitzGrowth.lean`.
- `inv_card_mul_sum_le` (any linearly ordered field) is in `ForMathlib/Data/Finset/SumBound.lean`.
- The stability of weighted averages (any filter, values in a seminormed space) is in
  `ForMathlib/Topology/Algebra/AverageStability.lean`.
- `Fintype.exists_blockIndex` (sums with values in any commutative monoid) and
  `Fintype.card_subtype_isRight` are in `ForMathlib/Data/Fintype/BlockIndex.lean`.
- `integral_pi_gaussianReal_mul_comp_add_sum_mul` allows any finite index types.
- One-expression definitions of the AMP code are scoped notations; the block map of the
  rectangular embedding is Mathlib's `Sum.isRight`.

To do:
Nothing open. Done later the same day:
- G2: the averaging lemmas of `AMPAverages.lean` allow any finite index types.
- D8: the Gram-Schmidt facts are in
  `ForMathlib/Analysis/InnerProductSpace/GramSchmidtExpansion.lean`, for any `RCLike` scalar field
  and well-ordered index type, with the general expansion `sum_inner_smul_eq_of_mem_span`.

Kept:
- G3: `lipschitzWith_of_abs_partial_le` stays real-valued; no caller has vector values.
- G4: the stability of averages stays for counting averages over finite types; no caller averages
  against other measures.
