# Plan for M14 and M12: Ising perceptron and AT line

Dec 19, 2026 · @Alex Nguyen

*Exported from the Claude Doc https://claude.ai/artifact/KVKLgjgjr8H4BunNq4KVNK on 19 December 2026 and merged with the repository version (mtime of 19 December): the reviews and audits under "How the code should be written" and the section "Status of the Lean work" come from the repository and are not in the doc.*

## Summary

Make M14, the Ising perceptron formula, the headline target. Run a shortened M12 beside it. One finding from this review changes the balance between the two: **the strict-interior part of the AT-line theorem already has a Lean proof**. Kusuoka and Nakajima (arXiv:2608.23413) prove replica symmetry on every compact subset of the strict AT region, with O(1/N) overlap bounds, and their paper links a sorry-free Lean 4 artifact (`njimaMath/research_public/RSAT`: 63 files, about 67,000 lines, Lean v4.32.1). M14 has no Lean proof anywhere: OpenAI formalized only finiteness of the Ising variational value.

- **M14 (size XL).** Follow OpenAI’s *The free energy of the Ising random perceptron* (24 Sep 2026, about 45 pages). Its formula is built from the same finite Gaussian recursion LML already has as `parisiRecursion`. Its proof reuses LML’s cascades, Ghirlanda–Guerra and ultrametricity machinery, the perceptron cavity in M, and the §3.8 universality argument. The new work is the upper bound by contact points and synchronization (OpenAI §5), the restored-pattern covariances (§6) and the cavity lower bound (§7).
- **M12 (size M–L), in two routes.** Route A reproves Kusuoka–Nakajima natively on LML’s SK model, using RSAT as the guide. A continuity step then adds the boundary α = 1, which gives Lopatto’s full statement. Most ingredients are already in LML: Latała, Guerra’s RS bound, the cavity bootstrap, the coupled free energy of §1.9 and Gronwall. Route B is Lopatto’s own proof through the Parisi measure; nobody has formalized it. It is deferred and bundled with full RSB (Phase 3b), because both need the same Parisi-measure optimality theory.
- **Shared first step (size M).** Both targets need the finite Parisi recursion with weights in \[0, 1\] (including 0), its first variations in the path, and explicit Gaussian heat-semigroup identities. Build this once, before either main proof.
- **Hypothesis removals (each size S–M).** Seven Lean hypotheses are stronger than the mathematics needs (table below). The most valuable: the existence of Talagrand’s coupled limit ψ(λ) in Theorem 1.9.6, assumed in LML today, should follow from LML’s own Guerra–Toninelli superadditivity.

## Progress, 19 December

M14 started on 17 December and its first three stages are done (LML commit fed0665f). The new blueprint chapter 30, *The Variational Formula of the Ising Perceptron*, has 80 statements, all formalized (commit d4416677, 19 Dec); the Lean files are in `SpinGlasses/Perceptron/ParisiFormula/` (22 files, about 10,500 lines). The limit theorem itself is not stated yet. M12 has not started, but its ledger item (Talagrand Thm 1.9.6) is closed.

| Stage | Status | Main declarations or files |
| --- | --- | --- |
| 14.0 Statement | Done. Finiteness for every measurable f of linear growth, stronger than OpenAI’s comparator (bounded continuous f); −αC ≤ 𝒫 ≤ α log E e^f; constant paths give `perceptronRSFunctional` up to log 2 | `perceptronParisiValue`, `coe_perceptronParisiValue`, `perceptronRSFunctional_eq_stepPathRecursion_add` |
| 14.1 Ultrametricity | Done, stronger than planned. The identities hold for every measurable f with E e^{\|f(G)\|} < ∞, from Var F ≤ M E e^{\|f(G)\|}; no bound on f or f’ | `exists_parameters_forall_isGhirlandaGuerraOverlapLaw_perceptron`, `variance_perceptronFreeEnergy_le` |
| 14.2 Recursions | Done. `parisiRecursion` now allows weight 0 (one object, as planned). First variation, tail order, L¹ continuity, independence of the partition, concavity of ℓ without second derivatives, extension to monotone paths, Cor. 3.3 | `WeightedGaussianRecursion.lean`, `StepPath*.lean`, `FieldFunctional*.lean`, `MonotonePath*.lean` |
| 14.3 Arrays and cascades | Partly. Lemma 4.6 (cascades) and Lemma 4.8 (one fresh pattern, for measurable f of linear growth) done. The several-observable Lemma 4.7 is missing | `CascadeStepPath.lean`, `FreshPattern.lean`, `PatternIncrement.lean` |
| Synchronization | Done for two overlaps (Lemma 5.6): ultrametricity of R, T and R + T rules out crossing, with no use of Panchenko’s general theorem | `GhirlandaGuerra.ae_prod_not_crossing`, `GhirlandaGuerra.map_prodMk_eq_of_monotoneOn` |
| 14.4 Upper bound | **Done (Proposition 5.1, 20 Dec).** `eventually_integral_perceptronFreeEnergy_le` and `limsup_integral_perceptronFreeEnergy_le` (`ContactPointUpperBound.lean`) hold for every bounded measurable `f`, `α ≥ 0`, and `M N / N → α` (only standard axioms). Also added general `Portmanteau.lean` helpers for closed/finite-set indicators and extracted `isGhirlandaGuerraOverlapLaw_map_fst` in `FreshPattern.lean`. `GhirlandaGuerraAtMinimizers.lean` also ensures truncation penalty `≤ 1` for `N ≥ 1` | `EnrichedModel.lean`, `CascadeEnrichedModel.lean`, `CascadeTruncationLimit.lean`, `FullCascadeInvariance.lean`, `FullCascadeVariance.lean`, `GhirlandaGuerraAtMinimizers.lean`, `ContactPointUpperBound.lean`, `ContactPointPerturbation.lean`; `PoissonCloudLogPartition.lean` |
| 14.5–14.6 | Not started | — |
| 14.7 General activations | Partly. Reduction to C\_c^∞ for measurable f of linear growth, by convexity of V\_f in f, so no bound on the density is needed | `StepPathApproximation.lean`, `exists_contDiff_forall_abs_perceptronFreeEnergy_sub_le` |
| 14.8 Cross-checks | Partly. The constant-path link is done; the small-α corollary waits for the limit theorem | — |
| M12 | Not started. Thm 1.9.6 is now unconditional | `SKCoupledLimit.lean` |

The chapter’s errata section finds no false statement in the parts formalized. A review on 19 December checked the signs and constants of (5.4) and (5.7)–(5.12) against the paper. It found one place where the code assumed a fact the paper derives, a bound on S\_q, which now comes from the definition of S\_I. It also relaxed the perturbation weights from b > 0 to b ≥ 0, which admits the paper’s own weights.

**A design gap, now part of the plan.** The Ghirlanda–Guerra identities of the upper bound must hold for E⟨·⟩ averaged over all the disorder, the cascade included. The bounds proved so far fix the cascade realization, and averaging afterwards misses a covariance term. The fix needs no new theory. Put the cascade law into the base law of the model-free Lemma 5.5 (`abs_perturbation_defect_le_of_second_difference`). Then prove the cascade part of Lemma 5.2, E\[(L\_N − X₀)² | root\] ≤ C\_ζ, from the existing variance lemmas.

**Next, in order** (detailed in the repository’s copy of this plan, with clean-up items C1–C10):

1. Compile-check and blueprint `FullCascadeInvariance.lean`.
2. Prove that the truncated tree-overlap law tends to 1 − ζ(k − 1).
3. Prove Lemma 5.2 and the L¹ deviation over all the disorder, then the cascade-averaged defect bound.
4. Choose L\_N and assemble Proposition 5.1.
5. OpenAI §6 with Lemma 4.7, then §7.

The repository copy (`docs/M14_M12_perceptron_AT_line_plan.md`, sections “Status of the Lean work” and the reviews of 18–19 December) is now the detailed status record, with declarations, hypotheses and the planned Lean statement of the limit theorem; this doc keeps the plan and the summary.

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
- **Decision.** Phase 3b should first try finite-step results plus Guerra’s Lipschitz estimate in ζ, extended to all measures by density. Use the control representation only if that fails. Phases 7–8 should add `BrownianMotion` as a Lake dependency when their first continuous-time theorem is scheduled, after checking that it builds on LML’s toolchain (v4.36.0-rc2).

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
- OpenAI’s Lean work covers only finiteness of the Ising variational value (`IsingFiniteness.lean`; its scope note says it “does not assert convergence of the finite-system pressure”). An LML proof would be the first machine-checked one.

**Proof structure (OpenAI §1.3).** The paper first proves the theorem for smooth compactly supported f, then removes smoothness.

1. **Recursions (§3).** First variations of both recursions (Lemma 3.1), continuity and tail order of V\_f (Prop. 3.2), reduction to finite trials (Cor. 3.3), and concavity of ℓ with a supporting field (Thm 3.5). Thm 3.5 is the Chen–Issa–Mourrat path-convexity theorem, which the paper reproves for finite steps.
2. **Overlap arrays and cascades (§4).** Positivity and ultrametricity under Ghirlanda–Guerra (Thm 4.2), ordered quantization, uniqueness of the cascade law, the marked-cascade transformation (Lemma 4.6), and evaluation of one fresh pattern (Lemma 4.8).
3. **Upper bound (§5, Prop. 5.1).** Enrich the spins with cascade labels and hierarchical Gaussian fields, and Poissonize the number of patterns. If the upper bound fails, an affine comparison function has a negative minimum. A quadratic perturbation penalty yields joint Ghirlanda–Guerra identities at that minimum (Lemma 5.5). Synchronization then orders spin and tree overlaps together (Lemma 5.6), which contradicts the density derivative. This is Mourrat’s contact-point strategy for nonconvex interactions.
4. **Restored covariances (§6, Prop. 6.2).** Remove two patterns, enforce the overlap identities, and restore the patterns as Gaussian marks. The empirical gradient covariance becomes a deterministic function of the limiting overlap.
5. **Lower bound (§7, Prop. 7.2–7.3).** Add a fixed number of Ising coordinates (Lemma 7.1, cavity comparison) and show the cavity field attains the entropy dual. Averaging over perturbation parameters and telescoping give the matching lower bound, as in Aizenman–Sims–Starr.
6. **General activations (§8).** Approximation from smooth f to bounded Borel f, integrable unbounded f, and random-sign patterns.

**Where LML stands on each step.** Steps 2 and 6 are mostly in LML: Panchenko ch. 1–2 and §3.8. Step 1 extends existing code. Steps 3–5 are new and carry most of the effort. Of these, step 3 is the riskiest, because it needs synchronization and the joint spin–label identities, which LML had not formalized before 17 December. Both now exist, for two overlaps and for finite state spaces.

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
| 12.1 RS region facts | Lopatto App. (Prop. 1.2); KN §2.1 | `FixedPoint*.lean` | Uniqueness of q for h > 0 (RSAT has it: `replicaSymmetricFixedPointClaim_of_pos_field`); α(β, ·) strictly decreasing in h near the AT line | S | Every point with α = 1 is a limit of points with α < 1 at the same β |
| 12.2 Two-replica Guerra–Talagrand bound | KN (1.15), App. A | `GuerraBound.lean`, `SKCoupledFreeEnergy.lean` | Finite-volume bound p⁽²⁾\_{N,s}(u) ≤ 𝔓\_s(u) + o(1) for the coupled pressure, with a 1RSB functional 𝔓\_s; Price’s theorem (App. B) | M | (1.15) uniform on K × \[0, 1\] × \[−1, 1\] |
| 12.3 Flatness and coercivity | KN §2 (“adapting Lopatto”) | `ForMathlib` Gaussian Poincaré, `ReplicaSymmetricVariational`-style calculus | 𝔓\_s(u) = 𝔓\_s(0) for small u > 0: explicit 1RSB Gaussian estimates. This is Lopatto’s analysis in finite-step form | M | (1.16) proved on compact K |
| 12.4 Gronwall and weak concentration | KN §1.3, §3 | `SKLatala*`, Gaussian Lipschitz concentration | D\_N(s) = 𝔓\_s(0) − φ\_N(s); differential inequality; tail bound ν\_s(\|Q₁₂\| ≥ δ) ≤ Ce^{−cN} | S–M | (1.17) proved |
| 12.5 Cavity bootstrap | KN §4, Talagrand ch. 1 | `CavityMethod/`, `OverlapConcentration/` | ν\_s(Q₁₂²) ≤ C(ν\_s(\|Q₁₂\|³) + 1/N), uniformly in s and on K | M | N·ν\_s(Q₁₂²) ≤ C\_K and \|φ\_N − φ\_RS\| ≤ C\_K/N |
| 12.6 Boundary | — (new, three lines on paper) | 12.1, 12.5 | 1-Lipschitz dependence of φ\_N on h; continuity of φ\_RS | S | **Lopatto’s Theorem 1.1 for α ≤ 1** |
| 12.7 Optional extras | KN (1.12), Thm 1.2 | `OverlapCLT/`, `FreeEnergyCLT/` | Replicon formula and overlap CLT in the strict region | M | KN Thm 1.2 |

RSAT should be used as a line-by-line guide, not vendored. Its model lives on a countable Gaussian product space, configurations are `Fin N → Bool`, and it builds on Lean v4.32.1 against LML’s v4.36.0-rc2. A native proof also lets 12.5 reuse LML’s Talagrand chapter 1 instead of duplicating it.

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
| RSAT `strictAT_main`; Lopatto Thm 1.1 | h > 0; compact subsets of α < 1 | The free-energy identity should hold at every (β, h) with α ≤ 1: h < 0 by the symmetry σ ↦ −σ, and h = 0 means β ≤ 1 | 12.6 for the boundary; symmetry for h < 0; at h = 0, LML’s high-temperature results plus continuity in β (φ\_N is Lipschitz in β on compacts) | S | One statement for the whole AT region. The O(1/N) overlap bound must stay strict: Kusuoka–Nakajima’s CLT variance diverges at α = 1 |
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
   *Next.* Assemble Proposition 5.1. Pass (5.7) at the minimizers to the limit: T takes finitely many values, so the indicator of T ≥ c is continuous on its support. That gives (5.20) and the tail order. Last comes the t-derivative with Lemma 4.8. Also check that minimizers x\_N exist (`exists_isMinOn_enriched_box`) and that a weakly convergent subsequence exists (`exists_tendsto_exchangeable_arrays`, which uses the same compact set).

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

## Sequencing, shared work and risks

Start with the shared recursion layer (14.2) and M12 Route A at the same time. Route A has a Lean precedent and mostly reuses Talagrand chapter 1, so it should finish first. M14’s upper bound (14.4) is the critical path of the whole plan.

Stage graph (arrows mean "feeds"; the two deliverables are 14.7-14.8 and 12.6; Route B is deferred to Phase 3b):

```text
M14:      14.0-14.1 Statement, ultrametric -> 14.3 Cascades, marks -> [Gate: pick route]
          -> 14.4 Upper bound (hardest) -> 14.5-14.6 Covariances, lower bound
          -> 14.7-14.8 Theorem 2.3, every f
Shared:   14.2 Finite recursions (weights in [0, 1], variations, heat identities, concavity)
          -> feeds 14.4 and 12.B2
M12 B:    12.B1 Field h in the formula -> 12.B2 Finite-step optimality
          -> 12.B3 Explicit RS estimates -> 12.B4 delta_q is the minimizer
M12 A:    12.0-12.1 Statement, RS facts -> 12.2 Two-replica Guerra bound -> 12.3 Flatness of 1RSB
          -> 12.4 Gronwall, tail bound -> 12.5 Cavity bootstrap -> 12.6 Lopatto Thm 1.1, alpha <= 1
Link:     12.B3 and 12.3 share the same Gaussian estimates
```

The dashed link marks the one place where the two M12 routes overlap: Kusuoka–Nakajima’s flatness step (12.3) is Lopatto’s explicit Gaussian analysis in one-step form, so 12.B3 can reuse it.

**Shared infrastructure, built once.**

- Finite Parisi recursion with weights in \[0, 1\], including the expectation step at weight 0. LML’s `parisiRecursion` assumes positive weights in its lemmas. Used by OpenAI §3 and Lopatto §3.
- First variations of the recursion in the path, via the heat identities ∂\_s W = ½(W’’ + d(W’)²). Used by OpenAI Lemma 3.1 and Route B’s optimality step.
- Gaussian reweighting identities that replace SDEs: the law of X\_t after time q is Gaussian reweighted by cosh(X\_t)/cosh(X\_q). Used by Lopatto §5 and OpenAI’s tilted kernels (3.1).
- Concavity along paths of a finite recursion (Chen–Issa–Mourrat; OpenAI Thm 3.5). The same kind of statement underlies Auffinger–Chen convexity in Route B.
- Free-energy concentration for a non-Gaussian Hamiltonian that is Lipschitz in Gaussian disorder. This feeds `PerturbationFamily` for the perceptron (14.1) and the tail bound of 12.4.

**Risks and fallbacks.**

| Risk | Where | Fallback |
| --- | --- | --- |
| OpenAI’s upper bound needs Lemma 5.5 for countably many labels (synchronization: done 17 Dec) | 14.4 | Truncate to finitely many labels with a uniform error; else switch to Fu–Sohn’s Guerra-type bound |
| Unrefereed sources contain errors | 14.0, 12.0 | Second-reader review before work; report any refutation, as with the six errata found so far |
| Normalization mismatches (log 2, N vs N + 1, ⌊αN⌋) | 14.0 | Prove the constant-path reduction to `perceptronRSFunctional` first |
| Duplicating RSAT instead of reusing LML | 12.2–12.5 | Native proof on LML definitions, RSAT as a guide; record any shortcut taken from RSAT |
| Route B’s convexity over all measures is out of reach | 12.B2 | Keep Route B finite-step; Route A already delivers the theorem |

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

Updated 17 December 2026; the rows for 14.4, the file table and "Open: the limit theorem" were brought up to commit 3924accb on 19 December 2026. The code described here is **installed in the library** (in the working tree on top of commit 0f11454f). **The limit theorem (Theorem 2.3) is not proved**, and no conditional form of it is in the library.

| Stage | Status |
| --- | --- |
| 14.0 Statement | Definitions and first properties proved. The second reader has not signed off the statement yet. |
| 14.1 Identities in the limit | Proved: the Ghirlanda-Guerra identities for the perturbed perceptron, for every measurable `f` with 𝔼 exp\|f(G)\| < ∞. |
| 14.2 Recursion analysis | Proved: Lemma 3.1, Proposition 3.2, Corollary 3.3, Lemma 3.4 and Theorem 3.5, also for general monotone paths and for measurable `f` with linear growth. (3.7) needs a Lipschitz `f`. |
| 14.3 Cascade limits | Proved for one fresh pattern (Lemma 4.8). Open: Lemma 4.7 for several observables. |
| 14.4 Upper bound | **Done (Proposition 5.1, 20 Dec).** All Section 5 ingredients and the full assembly of Proposition 5.1 (`ContactPointUpperBound.lean`, `prop:pp:upper-bound`) are installed and verified with only standard axioms (`propext`, `Classical.choice`, `Quot.sound`): `integral_enrichedLogPartition_succ_sub_eq_freshPattern`, `cascadeComparisonFunctional_test_le`, `exists_fieldCap_of_isMinOn`, `sum_tail_le_integral_overlap_of_isMinOn`, `le_freshPattern_of_isMinOn_t`, `eventually_integral_perceptronFreeEnergy_le_cascade_stepPath`, `eventually_integral_perceptronFreeEnergy_le_stepPath`, `eventually_integral_perceptronFreeEnergy_le`, and `limsup_integral_perceptronFreeEnergy_le`. Holds for every bounded measurable `f`, `α ≥ 0`, and `M N / N → α` (covers `M N = ⌊α N⌋` and `N + 1` spins). |
| 14.5 Restored pattern, 14.6 Lower bound | Open |
| 14.7 Assembly | Proved: the reduction to smooth `f` (Lemma 8.1) and the variance of the pressure. The limit theorem is open. |
| 14.8 | Open |
| M12, all stages | Not started. Route B (12.B2) can use the recursion lemmas below. |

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
| Lemma 4.8 | `exists_continuousMap_eq_monotonePathRecursion`, `tendsto_integral_log_sum_exp_add_pattern_sub` | `FreshPattern.lean`, `PatternIncrement.lean` | `f` measurable with linear growth |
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
| **Unfinished, never compiled, not registered:** (5.5) for the full cascade | `VertexMark`, `vertexMarkLaw`, `assembleFullDisorder`, `measurePreserving_assembleFullDisorder`, `pathRandomField`, `leafSpinPartition`, `integral_cascade_block_sq_div_eq`, `fullCascade_treeOverlap_ge_eq`; in `ParisiRecursion.lean` (compiled): `parisiRecursionENNReal` and its lemmas | `SpinGlasses/Perceptron/ParisiFormula/FullCascadeInvariance.lean` | Same as the row above; `k ≤ r` |

**The proof of Theorem 3.5 differs from the paper.** It uses no second derivative of ℓ. The sign conditions on the Hessian become two inequalities for finite changes of the path, and a general lemma (`two_mul_midpoint_le_of_translationSubmodular`) turns them into midpoint concavity. Equal path values and the value 0 need no perturbation.

**The approximation of `f` differs from the paper.** The paper bounds a density by exp(2‖f‖). The library uses that V\_f is convex in `f` and lies between 𝔼 f(G) and log 𝔼 exp f(G) (`tendstoUniformly_of_convexOn_of_tendsto_ae`). This needs no bound on `f`.

**Open: the limit theorem (Theorem 2.3).** The planned Lean statement is below. It type-checks, and it is not in the library. These parts are missing. Together they are estimated to be more work than everything proved so far after Section 3.

1. *Upper bound (14.4, Section 5).* **Done (20 Dec).** `ContactPointUpperBound.lean` (`prop:pp:upper-bound`) proves Proposition 5.1 for every bounded measurable `f`, `α ≥ 0`, and `M N / N → α`.
2. *Restored pattern (14.5, Section 6).* Both moments of the restored pattern, and Lemma 4.7 for several observables.
3. *Lower bound (14.6, Section 7).* The expansion in one cavity spin, its evaluation, and the sum over the number of spins.
4. *Assembly (14.7 and 14.8).* Needs both bounds.

**Recommended next step: item 1 with finitely many leaves of the cascade.** The theorem on the identities at one parameter is for finite state spaces. For each N, keep finitely many leaves. The error in the mean free energy is at most a constant that depends on N, times the mean weight of the removed leaves relative to the kept ones, so the leaves can be chosen with an error that tends to 0. Use a Poisson number of patterns, as the paper does: then the derivative in its mean is exactly the increment for one fresh pattern at the same parameters. This design has been checked on paper only. An average over the perturbation parameters cannot replace the minimizer, because it would need that V\_f is concave.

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

**Refactoring & generalization to-do list (spotted during Stage 14.5 searches, 20 Dec).**

- `BoundedReweighting.lean`: drop unused `[DecidableEq κ]`/`[DecidableEq R]` and weaken `[Fintype κ]` → `[Finite κ]` in the 5 `ContinuousFunctionals` theorem signatures (and re-run `#print axioms`).
- `PerturbedGibbsMeasures.lean` / `PerturbedIndependentTerms.lean`: unify the shared `b i p = s i * (1 / 2) ^ (p + 1)` / `hroot` setup between `exists_parameters_forall_ghirlandaGuerra_of_hasGaussianLaw` and `tendsto_root_independent_terms` (only `V i` vs `√(∑ k, C i k)` differs).
- `ForMathlib` (`MonotoneSelection.lean`, in scratch): Helly monotone subsequence selection with atom diagonalization for any `[SigmaFinite μ]` on `[a, b]` and values in `[c, B]`.
- `ForMathlib` / `RestoredCascade.lean` (in scratch): generalize `prefixCondMean` / `prefixSecondMoment` from `unitInterval` to an arbitrary probability space `(E, τ)`.
- `OverlapLawExistence.lean`: consider exposing the atom-preserving monotone grid rounding cascade approximation alongside `exists_tendsto_sum_dirac_parameters`, since `roundGrid` preserves atoms for conditional-expectation limits (Proposition 6.2).
- `FieldOverlapPath.lean` / `StepPathFirstVariation.lean` (pre-existing note): unify `fieldDerivSecondMoment k ζ h (p + 1)` with `fieldOverlapPath k ζ h (ζ p)`.
