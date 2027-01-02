# Formalization Roadmap: From Talagrand to Modern Spin-Glass and Learning Theory

Dec 26, 2026 · @Alex Nguyen

*Synced on 2 January 2027 with the Claude Doc https://claude.ai/artifact/4q7GK3bXfZ7oMZKJqRDq8u. A few notes of the team are only in this file. The detailed plans are in this folder: `M14_M12_perceptron_AT_line_plan.md`, `Gardner_Hopfield_plan.md`, `Mori_long_range_spin_glass_plan.md`, `Structured_memory_capacity_plan.md`, `Deep_linear_networks_plan.md`, `Deep_linear_depth_training_time_plan.md`, `STAT260_plan.md`, `Zdeborova_plan.md`, `ZavatoneVeth_plan.md`, `Loureiro_plan.md`, `Loureiro_HDR_plan.md`, `Atlas_3D_Ising_reuse_plan.md`, `Ising_solutions_plan.md` and `SpinGlasses_vanHandel_plan.md`. The papers are in `literature/`, with a list in its README.*

## Summary

Five headline results are formalized: the Parisi formula with ultrametricity (17 December), the Parisi formula for the Ising perceptron (M14, 22 December), replica symmetry of the SK model exactly up to the AT line (M12 and its converse, 23 December), the Gardner formula on the sphere (M17, 23 December), and the replica formula for generalized linear models (M10, 1 January 2027). The evening of 23 December added the first inference results by adaptive interpolation, dense associative memories, propagation of chaos, and the Hopfield free energy with error K/N.

**New since 25 December.** *Ising model:* in the plane, Onsager’s formula, the critical point β\_c = ½ log(1 + √2), and Yang’s magnetization are proved. In every dimension d ≥ 2 the transition is sharp, and the magnetization is continuous at β\_c. *Perceptron:* the formula with a teacher (step 20); random restricted Boltzmann machines, with the exact region of replica symmetry (step 30); a unique minimizer for convex activations; the limit law of all overlaps, which is ultrametric; and the Hopfield model at every temperature and load, with Gaussian patterns (step 57) and with random signs (step 65). Since 31 December the Edwards–Anderson model is known to approach SK in large dimension, with a rate (steps 67–70). *High-dimensional probability:* van Handel’s lecture notes, now 560 statements, with Itô’s formula and Girsanov’s theorem, and 403 statements of the book of Boucheron, Lugosi and Massart. Seven sorries are left, all in `Optimization/`. **The headline target, the replica formula for generalized linear models (M10),** was proved on 1 January 2027, for Gaussian designs, every measurable channel with bounded densities, and priors with a finite second moment. Section 2 of the to-do list says what is left. The interpolators up to the critical density (step 2) have not moved since 23 December.

**Added on 27 December.** Phase 5 now covers two more families: restricted Boltzmann machines (5d) and two-layer networks (5e), with steps 30–37 of the to-do list.

**Added on 29 December.** Phase 6 now has a map from the open questions of learning mechanics to LML’s tools, with steps 42–54 of the to-do list.

**Added on 31 December.** The Edwards–Anderson model in large dimension is done (steps 66–70, Phase 3d). Four new steps grow out of its proof: a rate for a conjecture of Mori on power-law couplings (75, with its own plan), the overlap in large dimension (76), random external fields (77), and a rate of convergence for SK (78).

**Added on 1 January 2027.** The GLM formula is proved (steps 4–7), and so are steps 75 and 76. New steps complete the GLM theorem: general channels and priors (79), other designs (80), agreement with the perceptron formula with a teacher (81), and a sharp sample size (82). Committee machines (33) are the candidate for the next headline.

**Added on 2 January 2027.** Steps 8, 55, 71 and 79 are done: the GLM formula holds for linear and logistic regression and for noiseless labels, and the optimal errors are proved for regular channels. Four new steps strengthen results that are already in Lean: errors for every channel (83), a better rate for power-law couplings (84), a larger region for the Hopfield model (85), and sharper bounds for the cubic Ising model (86). The check on paper for committee machines (33) failed, so the next headline is step 82: when does a perceptron learn its teacher?

The blueprint holds all of Panchenko's book, Talagrand Volume I chapters 1–7, and chapters of its own for the perceptron formula and the AT line. The research frontier starts from here: GLMs and capacity (Phase 5), the structure of the Parisi measure (Phase 3b), algorithms built on AMP (Phase 4), and the independent tracks of Phases 6–9.

General infrastructure comes from Mathlib and, since the 9 December audit, from TauCeti, an AI-authored Lean library downstream of Mathlib. LML ports TauCeti's critical-path files now and keeps the spin-glass theorems as its own contribution (see Dependency strategy).

How Panchenko’s methods apply to Talagrand’s other models, and which of those results the 2026 literature already claims, is worked out in [Panchenko's methods applied to Talagrand's models](https://claude.ai/artifact/fd91762d-a965-4d44-8315-31ce5f201a34). Its tasks are listed under Priorities (“Tasks from the Panchenko–Talagrand report”) and as milestones M14–M15.

**Guiding principle: sort every target into one of three tiers before starting it.**

| Tier | What it is | What to formalize | Examples |
| --- | --- | --- | --- |
| A | Rigorous theorem with a complete proof | The theorem | Parisi formula, ultrametricity, Auffinger–Chen–Zeng, Paquette et al. phase diagram, REM condensation |
| B | Rigorous, but needs heavy analysis Mathlib lacks (PDE, stochastic calculus, random matrices) | Infrastructure first, then the theorem | Parisi PDE results, AMP state evolution, stochastic-localization sampling |
| C | Physics-level (replica, DMFT, numerics) | Definitions, the exactly solvable sub-results, and conjectures stated as `Prop` with no proof | Bordelon–Pehlevan DMFT, most of the Biroli–Mézard diffusion phase diagrams |

**One unusual opportunity.** Several 2026 results on the SK model are unrefereed preprints whose authors report substantial help from language models (Lopatto on full replica symmetry breaking and on the de Almeida–Thouless line; H.-B. Chen at zero temperature). A Lean proof would be an independent check of exactly the kind these papers need. They are long-range targets because they depend on Parisi-measure analysis (Phase 3). One more target does not depend on that analysis: spin-glass order with long-range couplings, whose proof is short and elementary (Phase 3d, step 26). A second lattice result, on the Edwards–Anderson model in large dimension, came with a Lean proof, which passed our check on 30 December. LML proved it again in a shorter way, with a better constant, on 31 December (steps 66–70).

## To-do list

Sections 1 to 3 hold the current work, from 2 January 2027. Everything else, done or still open, is under “Finished and set aside”. Each list is ordered by value for effort, after dependencies. The numbers are fixed names, so they need not appear in order. Value means what a result teaches and what it unlocks; the ranking is a judgment, not a score. Sizes are estimates (S: days, M: weeks, L: a month or more, XL: longer). M-numbers are the milestones under “Priorities, milestones and risks”. Two plans have their own detailed lists: [M14 and M12](https://claude.ai/artifact/KVKLgjgjr8H4BunNq4KVNK) and [Volume II](https://claude.ai/artifact/PHwWXfNs11QqPNRsLVVw23).

### 1. Short steps for this week

- [ ] **74. Restricted Boltzmann machines with biases on both layers (S).** The formula with a uniform field, proved on 30 December (`UniformField.lean`), allows random activations. A hidden unit with a bias is such an activation, and a uniform bias h on the visible units is the energy h Σ σᵢ. So the limit exists for ±1 visible units with one common bias and bounded hidden units with random biases. It is the largest value over the mean visible spin s of a variational value plus hs. State this with `bipartiteFreeEnergy`, next to step 30. It is the two-layer case with ±1 units and constant fields of [Boursier and Mourrat](https://arxiv.org/abs/2610.18350), by another proof and with a different formula. Compare the two formulas.
- [ ] **84. Power-law couplings: a better rate, and how sharp it is (S).** *Better rate.* `abs_integral_log_sub_le_trace_pow` is in Lean for every even power 2k, and step 75 uses only k = 1. For α = d the walk with steps w returns after 2k steps with probability at most C(k)/(log L)^(2k). So the distance to SK is at most of order (log L)^(−2k/(2k+3)) for every k, instead of (log L)^(−1/5). For a fixed α < d it is a power of 1/N. *How sharp:* for α = d and β < 1 the distance is at least of order β⁴/(log L)². So at high temperature the two sides differ by one factor log L at most, up to small powers. The proofs are in the [plan](https://claude.ai/artifact/S3yXUw2kRwyJEy9qMficmS).
- [ ] **31. Counting bounds for the storage of two-layer networks (S).** Take K sign units and a fixed Boolean output. By Cover’s count, which LML has (`SignPatternCount.lean`), P patterns in general position get at most C(P, N)^K labelings, and random labels need 2^P. So no more than α patterns per input can be stored, where h(1/α) = 1/K and h is the binary entropy in bits. This gives α ≈ 16.26 for K = 3. If each unit sees its own block of inputs (a tree), the bounds are 5.42 for K = 3 and 6.43 for K = 5. With ±1 weights the bound is one pattern per weight, for every architecture. Stojnic has sharper bounds for the tree, 4.02 and then 3.43 for K = 3, by Gaussian comparison and numerical evaluation. See Phase 5e.

  *Two-layer ReLU networks, on paper (added 2 January 2027).* Take K units on d inputs, with the output Σ aⱼ max(wⱼ·x, 0), and let S(P, d) = Σ C(P, i) over i ≤ d. By Sauer–Shelah, P points have at most S(P, d)^K activation patterns. For a fixed pattern the output is linear in the K vectors aⱼwⱼ, so there are at most S(P, Kd) labelings. So for K ≥ 2 the network shatters at most O(Kd log K) points. This holds for points in any position. `VCDimLevelSets.lean` has the VC dimension that it needs, and Tau Ceti has Sauer–Shelah. From three layers on this argument fails, and step 88 is the tool.

  *Weights with few bits (added 2 January 2027).* If each of W weights takes at most 2^b values, a fixed architecture computes at most 2^(bW) functions, so it stores at most b random labels per weight. The bound for ±1 weights is the case b = 1. [Vardi, Yehudai and Shamir](https://arxiv.org/abs/2110.03187) have the matching picture for deep ReLU networks: about √P weights are enough for P separated points, but they need about √P bits each.

  *Points on a curve, on paper.* Take inputs on the curve (t, t², …, tᵈ), and any network whose first layer has K threshold units. Each unit changes its sign at most d times along the curve, so the label changes at most Kd times, whatever the later layers do. So at most 2 Σ C(P − 1, i), over i ≤ Kd, labelings are possible. That is 2 patterns per weight, at every depth. And all labelings of P such points need K ≥ (P − 1)/d. [Kowalczyk 1993](https://papers.neurips.cc/paper_files/paper/1993/file/df263d996281d984952c07998dc54358-Paper.pdf) has the exact count. The proof needs only that a polynomial of degree d has at most d roots.
- [x] **87. Learning theory after Telgarsky’s notes: threshold networks (S).** Done 2 January 2027 (`Optimization/Depth/ThresholdNetworkVCDimension.lean`, `NetworkVCDimension.lean`, `ForMathlib/Combinatorics/VCDimComposition.lean`). Theorem 17.3 treats networks of threshold units with p parameters. They give at most (n + 1)^p labelings of n points, so their VC dimension is O(p log p). The proof goes layer by layer with the Sauer–Shelah lemma, which Tau Ceti has. It does not need Warren’s theorem. Theorem 17.4, on ReLU and piecewise polynomial networks, is done as well, with the count (nr + 2)^p of sign patterns in place of Warren’s (`SignPatternCount.lean`). Only Warren’s theorem itself is left, and it is step 88.
- [ ] **11. Give the Ising results to Tau Ceti (M13, S–M).** Updated 29 December, in this order. *Simon–Lieb (target 3.5 of ConstructiveFieldTheoryPhi4).* Under way: pull request #74820, opened on 29 December. *Peierls’ argument (targets 5.2 and 5.3).* We found no open pull request for it, so register an intention now. LML has the argument for every d ≥ 2. Its exact value of β\_c(2) already implies the bound 0.88 of target 5.3, but a proof by Peierls’ argument is much shorter to offer: ½ log(9/2) ≈ 0.752, on paper in `Ising_solutions_plan.md`. *A follow-on roadmap.* The Gibbs-measure roadmap ends with results for a later one: β\_c(d) < ∞ for d ≥ 3, a sharp threshold, uniqueness in a nonzero field, Onsager’s critical value, and the magnetization. LML now has all of them. Tau Ceti accepts only what a roadmap asks for, so propose this roadmap, with Onsager’s formula, Yang’s formula and continuity at β\_c in it. The lemmas are in `TauCeti_improvement_candidates.md`.

### 2. The headline: the GLM replica formula (M10) is proved; next, what it says about learning

**The theorem** (`IsRegularOutputChannel.tendsto_glmFreeEntropy`, file `GeneralizedLinearModelLimit.lean`). Take a signal with n independent coordinates of a bounded law, a Gaussian design, and m observations with m/n → α. If the output channel is regular, the free entropy per coordinate converges to sup over r ≥ 0 of inf over q of αΨ(q) + ψ(r) − rq/2. *Regular* means that the density of an observation is bounded above and below by functions of the observation alone, with two controlled derivatives. Since the evening of 1 January the formula also holds for measurable channels and unbounded priors, so for linear and logistic regression and for labels sign(s) (step 79). The theorems on the errors still need regular channels. What is left, in this order (the blueprint remark is `rem:inference-zk:glm-open`):

- [ ] **81. The two teacher formulas agree when the student knows the channel (S).** Take ±1 weights and use the log-likelihood as activation in step 20. Then the partition function of step 20 is 2ⁿ times that of the GLM. Both free energies converge, so sup over s of P(s) is log 2 plus the replica-symmetric formula. *Since step 79 this covers logistic regression:* its log-likelihood is continuous with linear growth, so `IsTeacherActivation.of_linear_growth` applies. Labels sign(s) without noise are not covered, because step 20 has no hard constraints. *What it says:* the formula of Parisi type, an infimum over all paths, reduces to one overlap. This is replica symmetry on the Nishimori line, proved by comparing two limits, with no analysis of the Parisi functional. *Then (S–M):* is the optimal s equal to the optimal overlap q, and is the constant path at q a minimizer?
- [ ] **83. Errors and predictions for every channel (S–M).** The formula holds for all channels, but the theorems on the overlap, the prediction and the matrix error still need regular channels and bounded priors. Write k(s) for the mean of a bounded function of an observation with the input s, Q for the overlap, and M(c) = 𝔼 k(S)k(S′) for Gaussian S, S′ of variance ρ and covariance c. *(a) The optimal generalization error (hours).* Proved: liminf 𝔼⟨k⟩² ≥ M(q), and 𝔼⟨k⟩² = 𝔼 M(Q) + o(1). Since M(Q) ≤ M(|Q|) and |Q| → q, the limit is M(q). *(b) Functions k that jump, such as sign (S).* For v ≤ 2ρ the density of N(0, v) is at most √(2ρ/v) times that of N(0, 2ρ). So if a continuous function is close to k in L¹ of N(0, 2ρ), then 𝔼 k(S)k(S′) changes little, for all covariances at once. Continuity of k is then not needed if ρ > 0. *(c) Measurable channels (S–M).* First prove the formula with a side channel for them, by the comparison of step 79. Then the proofs of step 8 should carry over, since they use the formula for mixtures of channels only. One hypothesis changes: the law of an observation must depend on s on a set of positive measure, not only at two points. *What it gives:* the optimal test error of logistic regression and of the perceptron with a teacher.
- [ ] **82. When does a perceptron learn its teacher exactly? (M). The next headline.** ±1 weights, Gaussian inputs, labels sign(s) without noise. The formula predicts a threshold of about 1.249 examples per weight. *First, possible now:* count the weight vectors that agree with the teacher on all m = αn examples. The mean logarithm of their number is n(log 2 + f(α)) + o(n), where f is the GLM formula; this is `tendsto_glmFreeEntropy_label`. Above the threshold f = −log 2, so only exp(o(n)) vectors agree. Below it there are exponentially many. *Second, with step 83:* above the threshold almost all weights are known. *The certificate:* show that the potential at every q < 1 is below its value at q = 1, which is −log 2. For each q it is enough to name one r, so this is an inequality in one variable, like the certificate for 0.8331. Near q = 1 take r of order (1 − q)^(−1/2). It would be LML’s first sharp sample size for learning.

### 3. A second headline: the exact capacity of memories with structured patterns

**The aim.** Find exactly how many patterns with a hidden structure a memory can recover from a noisy cue, and when an ideal diffusion model starts to copy its training data. Both follow from one short theorem (step 90) and the GLM formula of section 2. The proofs, the numbers and the literature are in the [plan for memories with structured patterns](https://claude.ai/artifact/YRBcxPfJjjSRfStxrfLSQr). Everything here is on paper, added 2 January 2027. N is the number of neurons, and e^(αN) the number of patterns.

- [x] **89. All patterns at once: two sharp thresholds (S for signs, S–M for Gaussian patterns).** *Done 2 January 2027:* both missing halves, in `SignRetrievalThreshold.lean` and `GaussianRetrievalThreshold.lean`. The positive halves are in `SimultaneousRetrieval.lean`. *Signs, with a fraction ρ of them wrong in the cue:* all patterns are recovered if 2α < log 2 − H(ρ), and not if 2α > log 2 − H(ρ). *Gaussian patterns:* the threshold is (log 2)/4. [Lucibello and Mézard](https://arxiv.org/abs/2304.14964) prove the lower bound and leave open whether it is sharp. Both new halves count pairs of patterns with the second moment method.
- [x] **90. One theorem for retrieval from a noisy cue (S–M).** *Done 2 January 2027* (`NoisyCueRetrieval.lean`), with bounds for finite M. `MemorylessChannel.lean` has the case of independent entries, where I is the mutual information, and `NoisyCueRademacher.lean` has signs with random flips, where I = log 2 − H(ρ). If the information density of pattern and cue, divided by N, converges to a constant I, then the stored pattern gets weight 1 for α < I and weight 0 for α > I. The proof is one page, in the manner of Shannon’s random codes. It contains step 50.
- [ ] **91. Sign patterns from a hidden manifold (S–M, after 90).** The patterns are sign(Fz/√D) with D hidden coordinates, and each sign of the cue is wrong with probability ρ. The threshold is h − H(ρ), where h is the entropy of the cue per neuron, given by the GLM formula (step 79). For D/N = 1/2 and ρ = 0.1 it is 0.301, against 0.368 for independent signs. [Achilli et al.](https://arxiv.org/abs/2503.09518) treat other patterns and clean cues with the replica method.
- [ ] **92. When a diffusion model starts to copy its data (M, after 90).** The data are φ(Fz/√D). [George, Veiga and Macris](https://arxiv.org/abs/2502.04339) have the formula for the collapse time through the GLM, and do not prove the concentration that it needs. Steps 79 and 90 would give a full proof, first for bounded φ and then for ReLU.
- [ ] **93. Ceiling and numbers (S, after 91).** The count of step 31 bounds the number of different patterns, and so h. Then certified values of h, as in step 82.
- [ ] **94. How many bits a memory needs (S–M).** At least H(ρ)/log 2 bits for each stored sign, for independent signs and any architecture. So exponentially many patterns are not much storage per weight. This is the link to step 31. Needs Fano’s inequality.
- [ ] **95. The wrong coupling (M, after 90).** The threshold at every coupling, for ±1 hidden coordinates, by the Parisi formula with a teacher (step 20). It tests whether the replica-symmetric formula of Achilli et al. is right.

### Finished and set aside

This part holds the open steps that are not for this week, and then the finished ones. An empty box means that the step is still open.

#### Still open: moderate return

- [ ] **78. A rate of convergence for the SK model (M).** [Aronow and Lopatto](https://arxiv.org/abs/2609.09103) (September 2026, unrefereed) prove 0 ≤ P(β) − p(N, β) ≤ Cβ N^(−1/2) for SK without a field. Here p(N, β) is the mean free energy per spin and P(β) the Parisi value. *Why now:* step 68 has already put the main tools in LML: the recursion on ℝᴺ, the comparison of its Hessian with the covariance of the spins, Brascamp–Lieb given one configuration, and the symmetry that removes the condition. *Missing:* the variational problem for finite N, the two conditions at its minimizer, and an average over quantiles. *What it gives:* the first rate in LML for a Parisi formula, a second proof of the lower bound without ultrametricity, and the same rate for the ground-state energy, because the bound grows only like β. We read the statements and the outline, not the proofs.
- [ ] **9. The Parisi measure of SK, next results (M).** The first-order condition is proved, with first facts about the support. Next: the ground-state formula, and the [October preprint](https://arxiv.org/abs/2610.00127) on the support in a field.
- [ ] **80. Designs that are not Gaussian (S–M, after step 79).** Independent entries with mean 0, variance 1 and a bounded third moment, as in Theorem 1 of the source. Replace the entries one at a time by Gaussian ones. LML has such replacement theorems for the perceptron (`PatternLawUniversality.lean`), for a fixed activation. Here the observations depend on the design too, so check this point first.
- [ ] **33. The replica formula for committee machines (L–XL; the check on paper failed).** With K hidden neurons the overlap is a K×K matrix. [Aubin et al.](https://arxiv.org/abs/1806.05451) prove a formula under an unproved Assumption 1. *Checked on 2 January 2027:* LML’s proof for one neuron does not carry over, for two reasons. *(i) Convexity.* The upper bound needs the output function Ψ to be convex in the overlap matrix. The paper claims this (Lemma A.6), but it is false. Take two neurons and the label sign(s₁) sign(s₂). Then Ψ = −log 2 at diag(a, 0) and at diag(0, a), because one known input says nothing about the label. At the midpoint Ψ is larger. In general the second derivative in a direction H is ½ 𝔼 tr(HDHD), where D is a Hessian without a sign. For the majority of three neurons we also found a negative second difference, numerically. *(ii) Change of variables.* The mean overlap increases in the order of matrices, but that does not make the map of the starting points expanding. This is their Assumption 1. *The formula itself may change:* for the label above, wrong with probability 1/4, Gaussian weights and α = 14, sup over r of inf over q is 0 and sup over q of inf over r is 0.011, numerically and measured from the value at q = 0. So state it as sup over q, inf over r. *Where (i) is no problem:* if the density of the label is log-concave in s, then Ψ is convex, by Prékopa’s theorem. This covers softmax labels and the label argmax. *Next:* read Reeves, *Information-theoretic limits for the matrix tensor product* (2020), which the authors cite as the way around Assumption 1, and the Hamilton–Jacobi method of [Dominguez and Mourrat](https://arxiv.org/abs/2311.08976). Not the next headline.
- [ ] **26. Spin-glass order with long-range couplings (M).** A [December preprint](https://arxiv.org/abs/2612.40486) proves order at low temperature in every dimension d, for Gaussian couplings of variance |x−y|^(−α) with d < α < 2d. The proof was checked line by line on 26 December, and no error was found. First prove its bound on negative overlaps (S–M). It holds for every finite Gibbs measure, and Tau Ceti has the main tool. Then prove the theorem on the lattice (S–M). Phase 3d has the plan.

  *Since 31 December:* step 75 treats the slower decay α ≤ d, where the model behaves like SK. Together the two steps cover every α < 2d. The definitions and the tools for finite graphs are now in `SpinGlasses/EdwardsAnderson/`.
- [ ] **86. Sharper bounds for β\_c by self-avoiding walks (S).** *Theorem (Fisher 1967):* on any finite graph with couplings J ≥ 0, ⟨σ\_a σ\_z⟩ is at most the sum over self-avoiding paths from a to z of the product of tanh J along the path. *Proof:* in the high-temperature expansion every set of edges with odd degree at a and z only contains such a path. Choose one and remove it. What remains is an even set, so the sum over the rest is at most the partition function. *Consequence:* let cₙ be the number of self-avoiding walks of n steps. If (tanh β)^(n−1) cₙ/(2d) < 1 for one n, then β ≤ β\_c(d). *Numbers, counted by program:* in d = 3, n = 6 (2,821 walks with a fixed first step) gives 0.2070, n = 7 gives 0.2077, and n = 12 gives 0.2102. In d = 2, n = 12 gives 0.374; the exact value is 0.4407. The first two are small enough for Lean’s kernel. The method cannot pass artanh(1/μ), where μ is the connective constant. *Not new:* [Qiu](https://arxiv.org/abs/2611.31872) (November 2026, unrefereed) has 0.21642 < β\_c(3) < 0.22940 with large computer certificates. We know that paper through an automatic summary only. *For the upper bound* it states a version for one site, e^(2β\_c) < √(1 + W) with Watson’s integral W ≈ 1.516. This would give 0.2308 from LML’s certified integral, instead of 0.2528. Read its proof first.
- [ ] **21. The depth law for all initial weights (M9, L).** The statement that would decide between the two papers, in the infinite-width limit: the same exponent without balance, smallness or randomness. The differences between layers are conserved, so the network should become balanced as its predictor grows. There is only a sketch. Then Gaussian weights in finite dimension. See stages 5 and 6 of Deep\_linear\_depth\_training\_time\_plan.md.
- [ ] **18. State evolution for multi-index models (S–M).** Lemma 4.1.1 of Loureiro’s thesis. Rectangular AMP with matrix iterates, self-tuned parameters and the teacher as a column are proved. Left: put in the denoisers of the model, and read off the overlaps. Together with the replica formula (steps 4–8) it would help show when AMP reaches the optimal error.
- [ ] **19. Convex empirical risk minimization (M).** The convex Gaussian minimax theorem is proved, with the localization of the minimizers. So is Gordon’s escape through a mesh, with E σ\_min ≥ √m − √n. Next: the min–max form of the risk and its scalar reduction, for Theorems 2.5.1 and 2.5.2 of Loureiro’s thesis. It is the usual route to max-margin classifiers and logistic regression.
- [ ] **73. The overlaps of the Hopfield model at low temperature (M).** The theorems on the law of all overlaps need exp f(G) to be integrable, which for f(y) = βy²/2 means β < 1. *First:* Gaussian patterns with β ≥ 1, by truncated activations as in step 57. *Then:* random signs. If no pattern is retrieved (step 72), the law should be the one for Gaussian patterns.
- [ ] **77. The perceptron in a random external field (M–L).** Independent fields with one law μ at the spins. The upper bound is proved, uniformly over all fields (`ExternalFieldUpperBound.lean`, 30 December). *Left:* the variational value for a law μ, and the lower bound, by a cavity argument or with finitely many types of sites. *What it gives:* Boltzmann machines with random biases on both layers (step 36), and the Hopfield model for every bounded law of the entries. For the second, LML already reduces the model to Gaussian patterns in finitely many random fields (`HopfieldExternalField.lean`). The team’s plan is in the repository copy of the M14/M12 plan (V1–V4).
- [ ] **10. Mean-field limit of two-layer networks (Phase 8b, S then M).** Propagation of chaos is proved for Lipschitz interactions. *First (S):* gradient flow with fixed bounded output weights, bounded inputs and labels, and a bounded activation with a bounded Lipschitz derivative. The drift of a neuron is then Lipschitz in its weight and in the law of the neurons, so the theorems apply. *Then (M):* trained output weights, where the drift is only locally Lipschitz, with the bounds of [Mei, Misiakiewicz and Montanari](https://arxiv.org/abs/1902.06015).
- [ ] **32. The landscape of networks with quadratic units (S–M).** With at least as many neurons as inputs, a convex C² loss and a ridge penalty, every local minimum is global ([Du and Lee](https://arxiv.org/abs/1803.01206), Theorem 3.1). The proof is linear algebra: the network is a quadratic form in the input, and the problem is convex in its matrix. It is the entry to the quadratic networks of Phase 5e, where the sharpest results on wide networks are proved.
- [ ] **35. Influence in ferromagnetic RBMs (S).** With nonnegative couplings and fields, the mean of one spin given that a set S of other spins is +1 is a submodular function of S. [Bresler, Koehler, Moitra and Mossel](https://arxiv.org/abs/1805.10262) derive it from the GHS inequality, which LML has, and it makes a greedy learning algorithm work. The learning theorem itself is M.
- [ ] **47. Learning curves of kernels from the input covariance (S–M, after step 3).** For Gaussian inputs with variances σ₁, …, σ\_d and a polynomial kernel h(⟨x, x′⟩), the eigenvalues are of order ∏ σᵢ^(βᵢ), one for each multi-index β ([Wortsman and Loureiro](https://arxiv.org/abs/2510.04780), Proposition 1). *First (S):* extend the rates of step 3 to spectra that are only comparable to a power law, which that step left open. *Then (S–M):* the proposition, and the rate as a function of the input covariance.
- [ ] **50. When an exact diffusion model memorizes (M).** Given a noisy view C of an image φ, take the posterior over N independent training images. [Hunt, Kamb and Ganguli](https://arxiv.org/abs/2607.08041) show that it spreads over many images if log N exceeds the information I(φ; C), and picks single ones if log N is below it, up to lower-order terms. This is the condensation of the random energy model with general energies. The spread phase is close to the soft-covering lemma of information theory. *In Lean:* state it for a sequence of channels whose information density concentrates. LML has the Gaussian case of the free energy (`IidLogSumExp.lean`). It would be the first item of Phase 7 after the random energy model. Since 2 January 2027 step 90 is this statement, for any noisy cue, and step 92 is the case of data on a manifold.
- [ ] **46. Learning in stages, proved for diagonal linear networks (M).** As the initial weights tend to 0, and time is rescaled by the logarithm of their size, gradient flow jumps from one sparse solution to the next. [Berthier](https://arxiv.org/abs/2208.14673) (Theorem 1) proves it for positive networks under conditions on the features; [Pesme and Flammarion](https://arxiv.org/abs/2304.00488) need almost none. LML has the time average of the flow and its link to the lasso path (`Optimization/Lasso/Theorems.lean`). Left: the flow itself. This is the rigorous core of the saddle-to-saddle picture.
- [ ] **54. Deep linear networks, one mode at a time (S, then M).** *First (S):* with whitened inputs and aligned, balanced weights, each singular value of a two-layer network follows a logistic equation, so larger modes are learned first ([Saxe, McClelland and Ganguli](https://arxiv.org/abs/1312.6120)). *Then (M):* from very small random weights, the first escape from the saddle at zero follows a network of width 1 ([Jacot et al.](https://arxiv.org/abs/2106.15933), Theorem 2). That the whole path goes from saddle to saddle with growing rank is their Conjecture 3; keep it as a `Prop`. LML has the gradient flow of these networks and its conservation law (`WeightFlow.lean`). With step 46, this covers what is proved about learning in stages for linear models.
- [ ] **53. How many samples it takes to find a feature (M, with step 37).** Online SGD looks for one hidden direction in dimension d. With information exponent k ≥ 3 it needs about d^(k−1) samples, up to logarithms, and fails with fewer; for k = 1 and k = 2 it needs about d ([Ben Arous, Gheissari and Jagannath](https://arxiv.org/abs/2003.10409), Theorems 1.3 and 1.4). LML has the expected gradient, its size at small overlap, and its fluctuations over a batch (`MultiIndex/OneStep.lean`). Left: the recursion for the overlap, with a bound on its martingale part. *Then (L):* many directions with power-law strengths, which gives a power law in the loss ([Ren, Nichani, Wu and Lee](https://arxiv.org/abs/2504.19983), Proposition 2.2).
- [ ] **48. Exact facts about landscapes and symmetry (S, then S–M).** *First (S):* a fixed point of a narrow network gives fixed points of every wider one, and equal, zero or proportional units stay so under gradient flow ([Zhang, Saxe and Latham](https://arxiv.org/abs/2512.20607), Theorems 1 and 3). *Then (S–M):* in a tree tensor network with squared loss and a realizable target, every local minimum of minimum norm is global ([Furman et al.](https://arxiv.org/abs/2609.13057), Theorem 4.3), and gradient flow preserves minimum norm. These networks can express parities, which are hard to learn, so a good landscape does not make learning fast. Close to step 32.
- [ ] **45. A deep network learns the random hierarchy model (M–L).** In this model a label is expanded L times, each symbol into s symbols by one of m rules. [Ren, Dandi, Krzakala and Lee](https://arxiv.org/abs/2601.19756) (Theorem 4.1) prove that a deep convolutional network with random features, trained layer by layer, learns it from about m^L samples, under non-degeneracy conditions. *First (S):* the statement for exact expectations: patches with the same meaning have the same conditional law of the label, so one regression per layer merges them. *Then:* ridge regression at each layer, and how errors pass from layer to layer. That shallow networks need m^(s^L) samples is a conjecture; keep it as a `Prop`.
- [ ] **34. Learning an RBM with few hidden units (M).** For a bounded number of hidden units and any data, the log-likelihood per visible unit has the same limit as that of a model with an explicit penalty ([Xu, Krzakala and Zdeborová](https://arxiv.org/abs/2505.18046), Theorem 1). *First (S–M)* this theorem, a limit theorem for the normalization constant. *Then* the state evolution of its message passing, which shares its tools with step 18. For more than one hidden unit it is open whether the stationary points found this way are global maxima.
- [ ] **37. Online SGD for two-layer networks (M).** With Gaussian inputs, a teacher and a fresh sample at each step, the overlaps of the neurons follow the ordinary differential equations of Saad and Solla. [Veiga et al.](https://arxiv.org/abs/2202.00293), Theorem 3.1, give the error under Lipschitz conditions. The proof is a stochastic approximation with a discrete Grönwall bound, and needs no stochastic calculus. It is the case of step 40 without memory, because no sample is used twice.
- [ ] **38. Loss curves of gradient descent: DMFT for a fixed number of steps (M11, M).** Split off from step 16 on 28 December. *Model:* a GLM with a Gaussian design, labels y = φ(Xw\*, ε) from a teacher, a loss with a Lipschitz derivative, and T steps of full-batch gradient descent, with T fixed and n/d → α. *Claim:* the training and test loss at every step converge to the values of a recursion in T×T correlation and response matrices. *Route* ([Celentano, Cheng and Montanari](https://arxiv.org/abs/2112.07572)): a change of variables turns gradient descent into message passing with memory, and LML has state evolution for that, with Lipschitz denoisers and the teacher as a column. *In order:* the recursion (S), the change of variables (S–M), state evolution (S–M), the loss curves (S). No stochastic calculus is needed. A preprint of December 2026 with Lean code covers gradient descent without such a teacher; see Phase 8d before starting.
- [ ] **39. The end of training against the static formula (M11, M; after steps 38 and 19).** For a strongly convex objective and a small step size, gradient descent converges at a rate that does not depend on n. So the limits T → ∞ and n → ∞ can be exchanged, and the end of the DMFT curve is the training loss of the minimizer, which step 19 computes by Gaussian comparison. Do ridge regression first, where both sides are explicit. The replica formula of steps 4–8 is a different end point: it describes samples from the posterior, so it is the limit of Langevin dynamics and not of gradient descent (step 16).
- [ ] **40. Mini-batches and two-layer networks (M11, M; after step 38).** [Gerbelot et al.](https://arxiv.org/abs/2210.06591) cover both, for a fixed number of neurons and batches that are a fixed fraction of the data. *Mini-batches:* random masks that change with time. *Two layers:* matrix-valued iterates, which LML has. With fixed output weights, bounded labels and a bounded activation with a bounded Lipschitz derivative, the update is Lipschitz in the preactivations, so step 38 should carry over. This gives the loss curve of a two-layer network when the data are reused; step 37 is the case of fresh data.
- [ ] **22. The risk of the lasso (S, then M).** Proved 25 December when few coordinates are selected (`AMPCompressedSensingLassoRisk.lean`): for a Gaussian design, averages over any lasso solution converge in probability to their values for a scalar soft-thresholding problem. This is Theorem 1.5 of Bayati and Montanari, in the regime where restricted isometry holds. Left, first (S): one corollary for a given penalty, without the restricted isometry hypothesis and without the calibration parameters as input. Both parts are proved separately (`exists_tendsto_measureReal_not_hasRIP_gaussian`, `exists_softThreshold_stateEvolution_calibration`). Then (M): every fraction of selected coordinates, by their Lemmas 3.2–3.4 or by the convex Gaussian minimax theorem.
- [ ] **51. One lemma behind four power laws (S, before steps 42 and 43).** Let μ be a finite measure on (0, ∞) with μ((0, p]) asymptotic to c p^b at 0, where b, c > 0, and let f be bounded, decreasing and integrable against u^(b−1). *Claim:* as t → ∞, ∫ f(tp) dμ(p) is asymptotic to b c t^(−b) ∫ u^(b−1) f(u) du. This gives the loss in step 42 and repeated attempts in step 43. It gives gradient flow for linear regression, with exponent B/A when the eigenvalues are k^(−A) and the signal has energy k^(−(1+B)). And it gives units learned one after another: if their use frequencies are k^(−(1+α)), the loss has the exponent α/(1+α) in the amount of data, as in the quantization model ([Michaud et al.](https://arxiv.org/abs/2303.13506)). For f(u) = e^(−u) the converse holds too. The constants were checked numerically. *First* look in `RidgeRates.lean` for sums of this kind.
- [ ] **42. The one-third law of softmax, and when it fails (S).** [Liu et al.](https://arxiv.org/abs/2602.03685) argue that the cross-entropy loss falls like t^(−1/3) in training time for generic data. *Claim:* for logistic regression on a population whose labels come from a linear teacher, the exponent is (1+a)/(3+a), where the density of the margin is like g^a near 0. So 1/3 needs a positive density at margin zero, and a gap gives 1/t. The calculation and its hypotheses are in Phase 6. *In Lean:* the flow stays on a line, two integrals by dominated convergence, and one scalar differential equation. *Then (S):* the loss of n classes at large inverse temperature β along the teacher’s direction, about (π²/12) p/β, where p is the density at 0 of the gap between the two largest logits.
- [ ] **43. The power law of repeated attempts (S).** A model solves a task with probability p per attempt, and p varies between tasks with distribution function F. *Claim:* the share of tasks unsolved after k attempts, E(1−p)^k, is asymptotic to c Γ(b+1) k^(−b) if and only if F(p) is asymptotic to c p^b at 0, for c, b > 0. [Schaeffer et al.](https://arxiv.org/abs/2502.17578) prove this when p has a regular density; no density is needed. One direction is dominated convergence. The other is Karamata’s argument, which LML has for power series (`PowerSeriesTauberian.lean`); here it is needed for a measure near 0, so the proof must be adapted, not just applied.
- [ ] **44. Hierarchical data: the reconstruction threshold on trees (S–M).** A random sign at the root is copied down a b-ary tree, each copy being right with probability (1+θ)/2. *Claim:* the leaves at depth h keep information on the root as h → ∞ if and only if bθ² > 1. The proof is on paper in Phase 6 and is short. LML has the exact recursion for the posterior (`IsTree.integral_tilted_ising_eq_tanh`). *Corollary (S):* for logistic loss on the population, equal weights are optimal among all linear readouts of the leaves, by symmetry and convexity. So a linear model stops at the sum of the leaves, while belief propagation uses the tree. [Garnier-Brun, Kulka and Lucibello](https://arxiv.org/abs/2611.28824) compute its learning curves with the replica method. This is the simplest exact model of hierarchical structure, and the first step on the essay’s main question.
- [ ] **52. What fixed features cannot do (S).** Let a method choose its answer in a space of dimension r that does not depend on the target, such as the span of K(·, x₁), …, K(·, x\_r) for a kernel K. *Claim:* if its mean squared error, averaged over N orthonormal targets, is at most ε, then r ≥ (1−ε)N ([Hsu](https://arxiv.org/abs/2508.13346), Theorem 1). So a kernel method needs at least (1−ε) C(d, k) samples to learn every parity of k out of d bits. The proof is a few lines with Bessel’s inequality. This is the exact form of the wall for fixed features that the essay describes, and the baseline for steps 45, 48 and 53.
- [ ] **88. Warren’s theorem, and what needs it (M).** Split off from step 87 on 2 January 2027. *The theorem:* n ≥ p polynomials of degree at most r in p variables have at most (c r n/p)^p sign patterns, for a constant c. Telgarsky’s notes quote it without proof. The proof counts zeros of polynomial systems with Bézout’s theorem, which LML does not have. Warren’s theorem is in neither Mathlib nor Tau Ceti. *What it gives:* the VC dimension of deep ReLU networks with W weights and L layers, of order WL log W ([Bartlett et al.](https://arxiv.org/abs/1703.02930)). From this follow lower bounds for approximation by ReLU networks ([Petersen and Zech](https://arxiv.org/abs/2407.18384), chapter 14), and the number of weights needed to memorize N points ([Vardi et al.](https://arxiv.org/abs/2110.03187)). *Why it waits:* bounds from the VC dimension do not explain why trained networks generalize, and no other step here needs the theorem. *Also left after the notes, without Warren’s theorem:* PAC-Bayes bounds and minimax lower bounds by Fano’s inequality ([Bach](https://www.di.ens.fr/~fbach/ltfp_book.pdf), chapters 14 and 15). We found neither PAC-Bayes nor Fano’s inequality in LML by a text search. For feature learning no textbook has full proofs, so steps 10 and 53 use the papers.
- [ ] **96. Baum’s construction (S–M, after step 31).** ⌈P/d⌉ threshold units in one hidden layer fit every labeling of P points in general position in dimension d. With the lower bound of step 31 this is sharp up to one unit. [Bubeck et al.](https://arxiv.org/abs/2006.02855) need four times as many ReLU units for real labels.
- [ ] **97. Deep networks fit P points with about √P weights (M).** The construction of [Vardi, Yehudai and Shamir](https://arxiv.org/abs/2110.03187) stores the data in long weights and reads them with Telgarsky’s triangle function, so it fits after the depth-separation results. The lower bound needs step 88. [Yang and Yang](https://arxiv.org/abs/2603.09589) have the trade-off between width and depth. Nothing else here needs it, except the open question of step 94.

#### Still open: large or uncertain

- [ ] **12. Montanari’s algorithm (M18, L–XL).** LML has the unique Parisi measure, its first-order condition, and AMP for Lipschitz denoisers with memory. Left: the zero-temperature functional, and regularity of the Parisi PDE.
- [ ] **13. Full replica symmetry breaking (M16, L–XL).** After step 9. It shares the Parisi PDE with step 12.
- [ ] **14. The larger Hopfield region (L).** Step 12c of the Volume II plan. Only large β is new. Step 65 gives the free energy everywhere, so this step now matters only for the explicit values of the overlaps and their rate.
- [ ] **36. Restricted Boltzmann machines with random biases on the visible units, and deep ones (XL).** What is left after step 74. Random visible biases are a random external field for the perceptron, which is step 77; its upper bound was proved on 30 December. *Deep machines and other bounded units:* the general formula is in preprints of October 2026, [Boursier and Mourrat](https://arxiv.org/abs/2610.18350) for ±1 units with fields and [Boursier et al.](https://arxiv.org/abs/2610.18744) for bounded units; both are unrefereed. Their proofs use the same recursion for coupled spins as step 68, which LML now has with finitely many levels.
- [ ] **23. The compute-optimal phase diagram of Paquette et al. (M9, L).**
- [ ] **49. Circuit size as a convex norm (M, value uncertain).** [Jacot](https://arxiv.org/abs/2511.20888) measures a function by how fast the size of a circuit must grow with the accuracy 1/ε, as ε^(−γ). For γ > 2 this measure is subadditive up to a constant (Theorem 4), by multilevel sampling; LML has the one-level case, Maurey’s lemma. The definitions of circuits over the reals are most of the work. The link to training is open.
- [ ] **16. DMFT in continuous time and at long times (M11, XL).** What is left after steps 38–40. *Continuous time:* the DMFT equations of gradient flow have a unique solution, and the discrete curves converge to it as the step size tends to 0. *Noise:* Langevin dynamics and stochastic gradient flow, which need stochastic differential equations. *Long times without convexity:* open in general, because training can get stuck above the static minimum.
- [ ] **17. The exact half-space capacity (XL, uncertain).** The numerical test passed on 23 December, so this route is still open. The constant path beats every path with two values that the test covers, for margins −0.5, 0, 0.5 and 1 up to the predicted capacity. A proof still needs an argument for concave activations, which nobody has.
- [ ] **62. The full law of the overlaps with no weak patterns (L–XL, uncertain).** [Aronow and Lopatto](https://arxiv.org/abs/2609.17442) (September 2026 preprint, 94 pages) claim this for SK and all mixed even p-spin models. They hold a few replicas near prescribed overlaps and bound the pressure of the group by interpolation. The sign of their error term comes from the convexity of ξ. The perceptron has no such term, so it needs a new bound for coupled replicas. First (M): read the paper and check it. Its result for SK would also be a target for LML.

#### Still open: further results, collected from the detailed plans

These are smaller than the steps above, or wait for a user of the result. Each names its plan.

- [ ] **Random fields.** All even moments, the rate and the central limit theorem of the overlap for α < 1; so far they are proved for constant fields (M14/M12 plan).
- [ ] **Parisi formula with a field.** Guerra’s bound with a field is proved for every N. The lower bound is open (M14/M12 plan, 12.B1). Since 30 December there is a second route, by weak patterns and the uniform field (item L).
- [ ] **Overlap gaps** of the perceptron (M14/M12 plan, step 12). Labels are step 20 above.
- [ ] **Two Parisi formulas for spherical spins.** Random activations and large deviations are proved for ±1 spins only (M14/M12 plan, steps 7 and 8).
- [ ] **Hopfield overlaps at h = 0** (Volume II plan, step 3). Steps 72 and 73 are about them at every load
- [ ] **More from the overlap theorem.** Poisson–Dirichlet weights of the clusters, the joint law of a pattern’s fields across replicas, the overlap of the hidden layer as a function of the visible one, Potts hidden units, and spherical spins (M14/M12 plan, item K).
- [ ] **Negative thresholds on the sphere** from density 2 up to the critical density (Volume II plan, step 17). Densities below 2 are done (step 2, 2 January 2027). Above 2 the formula itself is in doubt.
- [ ] **Rate of the cube formula.** The rate L/N in (9.103) and the dependence on t in the exponential inequality (9.107) (Volume II plan, step 11). *Done 2 January 2027* (`HardConstraintConcentration.lean`): for every density, every fixed deviation has a probability at most 2e^(−cN), also for sub-Gaussian patterns. Uniqueness for the equations (9.106) is done (2 January 2027): `SpinGlasses.existsUnique_halfspace_fixed_point`, if 2·10⁹(1 + τ²)α ≤ 1.
- [x] **One attention step returns every stored pattern.** *Done 2 January 2027* (`AttentionOneStep.lean`). A short corollary of `norm_attentionUpdate_sub_le`, found by the audit. Then the converse for signs above α = (log 2)/2 (Volume II plan, step 21), which is now part of step 89.
- [ ] **Superposition (S).** Any n unit vectors in dimension m have a mean squared overlap of at least (n−m)/(m(n−1)), the Welch bound, so about 1/m when n is much larger than m. It is the exact part of the argument of [Liu, Liu and Gore](https://arxiv.org/abs/2505.10465) that the loss falls like 1/m (Phase 6).
- [ ] **Curvature (S).** The central flow of [Cohen, Damian et al.](https://arxiv.org/abs/2410.24206) is well defined under a positivity condition (Lemma 1), and the loss decreases along it (Proposition 1). Of little use until someone proves that gradient descent follows it (Phase 6).
- [ ] **Loureiro’s notes.** A likelihood that is not bounded in (D.14) and (D.15) (both Loureiro plans).

#### Still open: upkeep, in slack time

- [ ] Remove the `gibbs-measure/` submodule, which Tau Ceti replaces.
- [ ] Clear the 7 sorries left in `Optimization/`, all in `Renormalization/`.
- [ ] Contribute to Tau Ceti: Gordon’s escape through a mesh, Kahane’s lemma, the soft-thresholding lemmas (`STAT260_plan.md`).

#### Finished steps, in detail

- [x] **72. When does the Hopfield model retrieve a pattern? (S–M).** *Done 2 January 2027* (`HopfieldRetrieval.lean`, `HopfieldUniqueField.lean`, `HopfieldVanishingOverlap.lean`). Let M/N → α > 0, and call N⁻¹|σ · x| the overlap of the spins σ with a pattern x. *Retrieval.* Let the limit of the free energy be strictly larger than the one for Gaussian patterns. Then some pattern has an overlap of more than some η > 0, except on a set of Gibbs weight at most e^(−cN), with probability tending to 1. This holds for independent bounded entries, and for random signs at the explicit loads and temperatures of step 71. *No retrieval.* If h = 0 is the only maximizer in step 65, then for every η > 0 the configurations with an overlap above η with any pattern have a Gibbs weight of at most e^(−dN). This includes every β ≤ 1, at every load. *New, as far as we found:* [Ali et al.](https://arxiv.org/abs/2611.03306) expect that the first case is the retrieval phase and do not prove it. *Open:* the points where the two limits are equal and a second maximizer exists; the value of the overlap; that only one pattern is retrieved.
- [x] **85. A larger region for step 71 (S).** *Done 2 January 2027* (`GaussianHopfieldOneStepBound.lean`, `GaussianHopfieldEnergyPaths.lean`, `GaussianHopfieldGreedyBound.lean`, `GaussianHopfieldThreshold.lean`): the bound with one step, and all of (a), (b) and (c) below. There is one threshold α\* with 0.055 < α\* < 0.229. Below it E\_G < (1 + α)/2, and above it E\_G > (1 + α)/2. So signs have the larger energy for every α < α\*. They also have the larger free energy, and a pattern is retrieved (step 72), as soon as β E\_G + log 2 < β(1 + α)/2. For α < 0.055 it is enough that β > log 2 / (0.091635 − 1.66609 α). *Changed in the proofs:* (1) The path with one step has the value 1 − c/(β − μ) after the jump. Then the entropy is at most βB without an error term. (2) E\_G(α) − α/2 does not decrease because new patterns can only help. This holds for all patterns with independent entries, and the argument with convexity is not needed for it. (3) For the upper bound we do not follow the greedy choice. The second moment of the largest norm of a signed sum of k Gaussian vectors satisfies the same recursion, and its variance is at most k. This gives E\_G ≥ r(1)/2 for every r with r(0) ≤ 0 and r′ < α + 2√(2r/π), and in closed form E\_G ≥ (α + (4/3)√(2α/π) + 4/(3π))/2. *Open:* certificates with two or more steps, so the value α\* ≈ 0.0567 is still numerical. The original text: The bound for Gaussian patterns comes from constant paths. A path with one step gives more. *Claim, on paper:* for 0 < μ < 1 − c < 1 the largest energy satisfies E\_G ≤ αA + B, with A = −log(1 − μ/(1 − c))/(2μ) and B = the supremum over x ≥ 0 of (log 2Φ(x) − c x²/(2μ))/μ, where Φ is the normal distribution function. *Proof:* put the path with the values 0 and 1 − c/β and the jump at μ/β into the variational formula, divide by β, and let β → ∞. As μ → 0 this is the bound now in Lean. *One certificate for the whole region:* the bound is affine in α, and so is (1 + α)/2. For c = 0.68 and μ = 0.16 we get A ≈ 2.166 and B ≈ 0.408 < 1/2. So the energy for signs is larger for every 0 < α < 0.055, instead of 0.0519. *How much is left:* more steps help, but less and less. With infinitely many steps the region is 0 < α < α\*, and no path goes further. Numerically α\* ≈ 0.0567 (see below). For signs, moving a few spins away from a stored pattern gains only about 10⁻⁶ at these loads, so the other side is not the place to look.

  *More steps (added 2 January 2027; numerical, not certified).* All paths in the table start at 0. The last column is the condition β > log 2 / ((1 + α)/2 − E\_G) of the theorem in Lean, with the better bound for E\_G.

  | Path | Signs win for α below | Bound for E\_G at α = 0.05 | β above, at α = 0.05 |
  | --- | --- | --- | --- |
  | constant (in Lean) | 0.05185 | 0.5217 | 211 |
  | 1 step (in Lean, for α < 0.055) | 0.05515 | 0.5163 | 80 |
  | 2 steps | 0.05645 | 0.5143 | 65 |
  | 3 steps | 0.05664 | 0.5140 | 63 |
  | 4 steps | 0.05669 | 0.5139 | 63 |
  | 6 steps | 0.05672 | 0.5139 | 62 |
  | infinitely many (extrapolated) | ≈ 0.05672 | – | – |

  *Two steps, with simple numbers:* the values 0, 3/4 and 1 − 1/(2β), with jumps at 1/(10β) and 1/β, give A ≈ 2.130 and B ≈ 0.408, so α < 0.0564. Here B is a supremum over two variables of a Gaussian integral.

  *The start of the path:* 0 is not the best start for one step. A start at about 0.56 gives α < 0.0561, but then B has two variables too.

  *First proved on paper, now in Lean:* (a) There is one threshold α\* such that E\_G < (1 + α)/2 exactly for 0 < α < α\*. E\_G is an infimum of affine functions of α, so (1 + α)/2 − E\_G is convex. It is at most 1/2 − 1/π, because (2/π + α)/2 ≤ E\_G (step 71). A convex function that is bounded above on (0, ∞) cannot increase. (b) For every α < α\* a path with finitely many steps, at a finite β, proves the inequality, and no path does for α ≥ α\*. The free energy divided by β is within (log 2)/β of E\_G, and in Lean it is a minimum over all monotone paths. Approximate the best path from below by step paths: the entropy does not increase, and the quadratic term converges. (c) 0.0518 < α\* < 0.229. The lower bound is step 71. For the upper bound choose the spins one at a time, each with the better sign. This gives E\_G ≥ r(1)/2, where r′ = α + 2√(2r/π) and r(0) = 0, and r(1)/2 reaches (1 + α)/2 at α ≈ 0.2286.

  *Only numerical:* the value α\* ≈ 0.0567. It comes from paths with up to 6 steps in floating point, and from an extrapolation. With verified arithmetic, one step would give α\* > 0.055 and two steps α\* > 0.0564. For an upper bound, fix the dual path in the entropy. We expect about 0.057 from this, but have not tried it.

  *Open:* where signs stop winning. Near a stored pattern the energy for signs is above (1 + α)/2 by about 10⁻⁶, so signs still win slightly beyond α\*.

  *Check:* for large α the model becomes SK. There the same method gives 0.76526 for one step with a free start, and 0.76317 in the limit, which are the known values.

  *Left:* only the certificate with two steps, which is optional.
- [x] **2. Interpolators from density 1 up to density 2 (S–M).** Done 2 January 2027. The volume in balls, Gardner’s formula on the sphere for a threshold of any sign, and the interpolator theorem of Chen and El Alaoui hold for all densities below 2 (the paper has density below 1). For thresholds τ ≥ 0 the critical density is at most 2, so nothing is left there. Open: negative thresholds and densities from 2 up to the critical density, where the formula itself may fail. Details: step 16 of `Gardner_Hopfield_plan.md`.
- [x] **79. The GLM formula without regular channels.** Done 1 January 2027. It now holds for the models people use, with Gaussian designs: *(a)* every measurable channel with bounded densities, so logistic regression and labels sign(s) without noise (`GeneralizedLinearModelMeasurableChannel.lean`); *(b)* outputs φ(s, A) + Gaussian noise with measurable φ of linear growth, so linear regression and ReLU, and of quadratic growth, so phase retrieval (`GeneralizedLinearModelGaussianNoise.lean`). The prior needs a finite second moment, or a fourth one for quadratic growth. *The proof is simpler than the one planned here:* x log x is Hölder continuous, so the entropy of the observations changes little if the channel changes little in L¹. Fano’s inequality is not needed. *Not new:* the theorem is that of Barbier et al., with somewhat different hypotheses.
- [x] **8. The optimal errors.** Done 1 January 2027. *Spiked matrices:* the optimal error and the threshold of the spiked Wishart model for priors with finite second moments, and the threshold of the spiked Wigner model. *GLM* (`GeneralizedLinearModelOverlapConvergence.lean`, `GeneralizedLinearModelMatrixError.lean`): if the formula has only one optimal overlap q, the overlap of the signal and a posterior sample tends to q in absolute value. The optimal error for the matrix XXᵀ tends to ρ² − q², and for products of k entries to ρᵏ − qᵏ, for even k. This is Theorem 2 of Barbier et al., for bounded priors and regular channels. Step 83 removes the two restrictions.
- [x] **4. State the theorem.** Done 31 December (`GeneralizedLinearModel.lean`), for any output channel given by a density. In the order sup over r, inf over q, both are finite; the order of the source is proved equivalent.
- [x] **5. The interpolating model and the derivative along the path.** Done 31 December and 1 January. The extra term is bounded by the variance of log Z. The derivative comes with two replicas directly, without the Nishimori identity of the source.
- [x] **6. Var log Z = O(n).** Done 31 December, with the inequality of Efron and Stein only (`GeneralizedLinearModelFreeEntropyVariance.lean`).
- [x] **7. The two end points, and the formula.** Done 1 January 2027. The ratio m/n need not converge: the free entropy is close to the formula at the actual ratio. The formula also holds when every coordinate is observed through a second, scalar Gaussian channel.
- [x] **71. Random signs beat Gaussian patterns: an explicit region (S).** *Done 2 January 2027* (`HopfieldGroundState.lean`). Let M/N → α. *The largest energy.* The largest value of |Xσ|²/(2N²) converges to a number E, the limit of P(β)/β, with P from step 65, and E ≥ (1 + α)/2, the energy of a stored pattern. This holds for all entry laws of step 65 with bounded exponential moments, not only for random signs. *The region.* For Gaussian patterns the value is at most ½(√α + √(2/π))². So for α < (π − 2)²/(8π) ≈ 0.0519 the energy for signs is the larger one, and so is the free energy for β > 2 log 2 / (1 + α − (√α + √(2/π))²). The region is Proposition 1.6 of [Ali et al.](https://arxiv.org/abs/2611.03306) *Sharper bounds (added 2 January 2027).* For the limits E (signs) and E_G (Gaussian): (2/π + α)/2 ≤ E_G and (1 + α)/2 ≤ E ≤ (π/2)·E_G ≤ ½(1 + √(πα/2))². So E → 1/2 and E_G → 1/π for α → 0. The comparison with the factor π/2 holds for all M and N, also for the free energy (signs at β against Gaussians at πβ/2), and π/2 is the best constant for the energy.
- [x] **55. Explicit bounds for the critical point of the cubic lattice.** *Done 1 January 2027* (`IsingCriticalBounds.lean`): 1/(2d) ≤ β\_c(d) for every d; β\_c(d) ≥ artanh(1/(2d − 1)) for d ≥ 2 (Fisher, `IsingFisher.lean`); β\_c(d) ≤ ∫ dθ/λ(θ) for d ≥ 3, where λ(θ) = Σ (2 − 2 cos 2πθᵢ). For d = 3, 0.2027 ≤ β\_c(3) ≤ 0.2528 (`LatticeGreenFunction.lean`); the numerical value is 0.2217. Step 86 has sharper bounds.
- [x] **75. Power-law couplings: Mori’s conjecture, with a rate.** Done 31 December (`EdwardsAnderson/LongRange.lean`); the [plan](https://claude.ai/artifact/S3yXUw2kRwyJEy9qMficmS) has the details and the literature. Take Gaussian couplings of variance proportional to |x − y|^(−α) on a torus of side L in dimension d, normalized at each site. For 0 ≤ α ≤ d the free energy converges to the Parisi value of SK at every temperature. The distance to SK is at most (1 + 4β²) (d^(d/2) / log(⌊L/2⌋ + 1))^(1/5). *Also proved:* the limit for every family of variances with transitive symmetries and small row sums of squares, and for every Gaussian energy with these variances, independent or not. *Not a new limit:* it follows from [Aronow, Lopatto, Marinari and Parisi](https://arxiv.org/abs/2612.47098) and from [Goel](https://zenodo.org/records/25542422), both of December 2026. The rate is ours, as far as we found. *Optional (S each):* steps 4 to 7 of the plan.
- [x] **76. The overlap itself in large dimension.** The first part was done 31 December (`EdwardsAnderson/SpinOverlap.lean`), for the couplings of steps 69 and 75. Add an SK term of strength λ ≠ 0 and let the variances become small. Then 𝔼⟨R²⟩ converges to ∫ q² dζ at the inverse temperature √(β² + λ²). As λ → 0 this tends to its value at β, which is positive exactly for β² > 1. *Not planned:* the law of |R| with small p-spin terms. [Aronow, Lopatto, Marinari and Parisi](https://arxiv.org/abs/2612.47098) have the law of the overlaps in windows, in a Gaussian random field and with nothing added. *Open:* any statement in a fixed dimension.
- [x] **68. A matrix bound for the fluctuations of the overlaps.** Done 31 December (`Gaussian/Tilted/OverlapMatrixInequality.lean`), for characters with values ±1 of any group with an invariant probability measure. This is Proposition 3.1 of [Marinari, Mourrat and Parisi](https://arxiv.org/abs/2612.39737) by a new proof: finitely many Gaussian levels replace the parabolic equation and the stochastic calculus. *On the way:* the Brascamp–Lieb inequality with the inverse Hessian in every finite dimension, and recursions of Parisi type for coupled spins on ℝᴺ. Steps 75, 76 and 78 use them again.
- [x] **69. The Edwards–Anderson model in large dimension.** Done 31 December (`EdwardsAnderson/LatticeComparison.lean`, `CompleteGraphComparison.lean`). The free energy per spin differs from that of SK by at most (1 + 6β²)√(log D / D) on tori of dimension D ≥ 3 and for the infinite-volume limit on ℤ^D, and by at most (1 + 4β²) z^(−1/5) on every vertex-transitive graph of degree z. The paper has 3/2 in place of 1. With the Parisi formula, the free energy tends to the Parisi value as z → ∞. These are LML’s first theorems about a spin glass with short-range couplings.
- [x] **70. The link overlap in large dimension.** Done 31 December (`EdwardsAnderson/LinkOverlap.lean`). As the degree tends to infinity, the mean link overlap converges to ∫ q² dζ, where ζ is the Parisi measure of SK, uniformly over all finite vertex-transitive graphs. The limit is positive exactly for β² > 1. The paper does not state this. It says nothing about order in a fixed dimension.
- [x] **66. Read the Lean code for the Edwards–Anderson model in large dimension.** Done 30 December; the report is `Marinari_Mourrat_Parisi_2026_Lean_audit.md` in `docs/literature/Ising/`. The [formalization](https://doi.org/10.5281/zenodo.25575328) of [Marinari, Mourrat and Parisi](https://arxiv.org/abs/2612.39737) passes. All 25 numbered statements match the paper, some in a stronger form, and the proofs use only the three standard axioms. It also proves that the SK free energy has a limit, but not the Parisi formula. It uses Lean 4.24.0 and LML uses 4.38.0-rc2, so its code cannot be imported and needs a port. The licence is CC BY 4.0.
- [x] **67. The Edwards–Anderson model on a finite graph: first facts.** Done 30 December (`EdwardsAnderson/FreeEnergy.lean`, `CompleteGraph.lean`), for degrees at most z, not only regular graphs. For small β the distance to SK is at least of order 1/z, and the free energy depends only weakly on the law of the couplings. *Also done:* the thermodynamic limit on ℤ^d for every centred integrable law, almost sure convergence for d ≥ 2, fluctuations of the largest possible order, and the Ghirlanda–Guerra identities for the link overlap on every finite graph, with a rate.
- [x] **65. The Hopfield model with random signs at every temperature and load.** Done 30 December (`HopfieldBoundedPatternLimit.lean`, `HopfieldFreeEnergyConcentration.lean`, `HopfieldExponentialMomentLimit.lean`). The free energy per spin converges in L¹ and almost surely to the largest value of F(h) − h²/(2β) over |h| ≤ β, where F(h) is the limit for Gaussian patterns in the uniform field h. This is Corollary 1.5 of [Ali et al.](https://arxiv.org/abs/2611.03306) (November 2026, unrefereed), with a different treatment of the patterns that have a large overlap. *More than planned:* one pattern of signs is enough. The other entries need mean 0, variance 1 and bounded exponential moments of every order. *Not covered:* laws for which no pattern has entries ±1; there the limit depends on the law.
- [x] **61. A perceptron with a mixed p-spin term.** Done 30 December (`WeakPatternMixedTerm.lean` to `WeakPatternMixedOverlapArray.lean`). Add N/ε² weak patterns of strength ε, and let N → ∞ and then ε → 0. The variational formula gets the new term ½(ξ(1) − ∫ξ(p)) with ξ(r) = ∫K(r), and the law of all overlaps converges to the ultrametric law of the minimizer. For convex Lipschitz activations and Lipschitz ξ there is exactly one minimizer. *Left:* the statement for a Gaussian p-spin energy itself, with N → ∞ alone (item L of the [M14/M12 plan](https://claude.ai/artifact/KVKLgjgjr8H4BunNq4KVNK)).
- [x] **57. The Hopfield model with Gaussian patterns, at every temperature and load.** Done 29 December, and more than planned. *The limit:* for every inverse temperature β ≥ 0 and load α > 0, the free energy per spin converges to the minimum of an explicit functional over one path, and the minimizer is unique (`QuadraticFreeEnergyLimit.lean`). *High temperature:* for β < 1 the limit is the annealed value exactly when β(1 + √α) ≤ 1. *Random signs:* the same limit holds for every load if β ≤ 1 (`SubGaussianEndpoint.lean`). For every β > 1 it is wrong at small load, and step 65 has the right one (`HopfieldSignPatternGap.lean`). Two preprints of October and November 2026 prove part of this in another way (Phase 5b).
- [x] **63. No replica symmetry in the Gaussian Hopfield model below its critical temperature.** Done 29 December (`GaussianHopfieldInstability.lean`). For α > 0 and β(1 + √α) > 1, also for β ≥ 1, no constant path is a minimizer. For β < 1 the law of all overlaps then has a random, ultrametric limit with weak patterns. The overlaps for β ≥ 1 are step 73.
- [x] **64. The largest energy of the Gaussian Hopfield model.** Done 29 December (`GaussianHopfieldGroundState.lean`). Let X be a Gaussian matrix with M rows and N columns, M/N → α. The largest value of |Xσ|²/(2N²) over sign vectors σ converges to a number E ≤ ½(√α + √(2/π))². With P(β) the limit of step 57, E lies between P(β)/β and (P(β) + log 2)/β for every β > 0. So the norm of X from ℓ∞ to ℓ², divided by N, converges too.
- [x] **56. Replica symmetry breaking in a two-layer machine.** Done 29 December (`WeakPatternRandomOverlap.lean`). For ±1 units in both layers and αβ⁴ > 1, the law of all overlaps converges to an ultrametric law, and one overlap is random in the limit. The same holds for every convex Lipschitz activation without a constant minimizer. The model has weak patterns, whose strength tends to 0 after N → ∞. Steps 58 and 60 are about the model without them, and about |R|.
- [x] **58. A sharp transition without weak patterns.** Done 29 December (`TwoLayerOverlap.lean`). Take ±1 units in both layers, and let R and Q be the overlaps of two replicas in the visible and in the hidden layer. Then 𝔼⟨R²⟩ → 0 if and only if αβ⁴ ≤ 1, and the same holds for 𝔼⟨RQ⟩. Nothing is added to the model. We know no source for this theorem. It does not give the full law of the overlap (step 62).
- [x] **59. The law of all overlaps without a unique minimizer.** Done 29 December (`WeakPatternSelection.lean`, `WeakPatternOverlapArray.lean`), for every integrable activation, also concave ones. There are strengths of the weak patterns, as close to 1 as we like, that select a minimizer p₀, and the law of all overlaps converges to the ultrametric law with the path p₀. The limit can depend on the strengths.
- [x] **60. Weak patterns that respect the spin-flip symmetry.** Done 29 December (`WeakPatternSquaredOverlap.lean`). With even weak activations, the arrays of R² and of |R| converge, and both limits are ultrametric. The activation f need not be even.
- [x] **20. The Ising perceptron with a teacher (M14).** Done 27 December (item H of the M14/M12 plan). *The formula:* for ±1 weights, Gaussian inputs and M/N → α > 0, the free energy per spin converges in L¹ to the largest of three numbers. One is the supremum, over the overlaps s in (−1, 1) with the teacher, of a variational value P(s) of Parisi type; the other two are the values of the teacher and of its negative. It holds for bounded measurable activations (`TeacherParisiFormula.lean`) and, under integrability conditions, for unbounded ones such as the squared error (`TeacherIntegrableFormula.lean`, `TeacherUpperTailsFormula.lean`). The conditions of the intermediate steps, the Ghirlanda–Guerra identities and the concentration of the overlap, are not hypotheses of the formula. *Also proved:* the limit of the smallest training loss (`TeacherTrainingLoss.lean`); for bounded activations, closed sets of overlaps in (−1, 1) where P(s) stays below the limit have an exponentially small Gibbs mass (`TeacherOverlapLimit.lean`); and the two values at ±teacher cannot be dropped in general (`TeacherFormulaSharpness.lean`). *Optional:* a rate of convergence in N, weaker conditions near the overlaps ±1, and a numerical evaluation of the formula. *A link to check on paper (S):* if the activation is the log-likelihood of the labels, the Gibbs measure is the posterior. The replica formula of M10 is now proved, so the comparison of the two limits settles this; see step 81.
- [x] **30. Random restricted Boltzmann machines (M14).** Done 27–29 December. *The formula:* for ±1 visible units and Gaussian couplings β/√N, the free energy converges to the perceptron formula for every law of the hidden units with E exp(β²t²/2) finite (`RestrictedBoltzmannMachine.lean`). Random biases, different laws for different units, and couplings that are not Gaussian are covered for bounded hidden units. *Replica symmetry:* it holds for units in an interval of length 2ℓ if αβ⁴ℓ⁴ ≤ 1. For bounded symmetric units with the GHS property it holds exactly when αβ⁴m² ≤ 1, and then the limit is the annealed value; m is the second moment of a hidden unit in the annealed model. *Symmetry of the layers:* 𝒫(α, β) = α 𝒫(1/α, β√α). Physics predicted the exact line; we know of no earlier proof beyond ±1 units. See item I of the [M14/M12 plan](https://claude.ai/artifact/KVKLgjgjr8H4BunNq4KVNK) and Phase 5d.
- [x] **AT condition at every solution.** Done 29 December: it is not sufficient. There is a smooth bounded activation whose replica-symmetric equations have only one solution, with AT number below 1, and still no constant path is a minimizer (`UniqueSolutionCounterexample.lean`)
- [x] **29. The critical point in the plane, and what happens there (M13).** Done 29 December. *The value:* β\_c(2) = ½ log(1 + √2) (`TauCeti.isingCriticalBeta_two_eq`), so Onsager’s critical point is the one where uniqueness fails. The lower bound uses Kramers–Wannier duality and the surface-tension inequality of Lebowitz and Pfister. *Yang’s formula:* the magnetization is (1 − sinh⁻⁴ 2β)^(1/8) above β\_c, for equal couplings (`TauCeti.IsPlusState.integral_spin_two`). *Continuity:* for every d ≥ 2 the magnetization vanishes at β\_c and the Gibbs measure is unique there (`IsingContinuity.lean`). For d ≥ 3 this uses the infrared bound, random currents and the uniqueness of the infinite cluster.
- [x] **28. Sharpness of the Ising transition (M13, S).** Done 27 December, on ℤ^d for every d, by Duminil-Copin and Tassion’s proof (`IsingSharpnessLattice.lean`). For 0 ≤ β < β\_c and no field, correlations decay exponentially in the distance, uniformly over all finite volumes with free boundary. The converse is proved too: such decay implies that the Gibbs measure is unique. A computation on one finite set now gives a lower bound for β\_c, also on the cubic lattice. Since 29 December the magnetization above β\_c is at least √(L/(1+L)), where L = log(β/β\_c).
- [x] **24. The phase transition of the two-dimensional Ising model (M13).** Done 26 December (`IsingCriticality.lean`). For positive couplings, the free energy is not twice continuously differentiable where sinh 2K₀ sinh 2K₁ = 1. For unequal couplings we found no earlier formal proof.
- [x] **25. The field series of the cubic Ising lattice.** Done 26 December, in every dimension and with explicit coefficients (`IsingExplicitSeries.lean`), by a much shorter route than the source. Since 29 December the differential transcendence is proved too: the free-energy series of the source papers satisfy no algebraic differential equation (`IsingTransversePressure.lean`, `IsingVirialSeries.lean`). Since 30 December this holds for the high-temperature series without a field too, in two coupling variables. One main part of the source papers is open: computable bounds that converge to the critical temperature. Step 55 is a first bound.
- [x] **15. Depth and training time in deep linear networks: balanced weights (M9, M).** Done 24 December (`WeightFlowRate.lean`). For data with power laws and task exponent 0 < p < 1, gradient flow on L balanced layers has a loss of order t^(−pL/(1+p(L−1))), exactly when the loss gets below that of the zero predictor. So more depth is faster on hard tasks. For three or more balanced layers this excludes the exponent 2p/(1+p), which Bordelon and Pehlevan predict at every depth for random weights. The exponent is due to [Watanabe, Karakida and Teramae](https://arxiv.org/abs/2610.35514), for Gaussian weights in finite dimension. The team found no earlier formal proof, and no source for the version with a general convex loss. Next: step 21.
- [x] **1. Write up the results (M).** Done 24 December in the blueprint, with full hypotheses, what is not proved, and the comparison with the literature. A paper is not started.
  - [x] When the replica-symmetric formula of the Ising perceptron is exact: the test for convex activations, and the counterexample to the AT condition at the best constant path (`sec:pp:main-results`). Montanari and Zhou ([arXiv:2606.28573](https://arxiv.org/abs/2606.28573), Lemma C.2) have a necessary and sufficient condition for weights on the sphere at temperature zero. There it reduces to a condition of AT type; for the Ising perceptron the counterexample excludes that
  - [x] The AT line is exact for the SK model with independent fields of any common law with finite mean (`sec:at:main-results`). Known before: constant fields (Lopatto) and centred Gaussian fields (Chen). New, as far as we know: general laws, and the inequality for large fields that can be averaged over the law. The method and the inequality for small fields are known (`rem:at:novelty`)
  - [x] Capacity bounds checked by Lean’s kernel (`sec:pp:main-capacity`). Shmalo’s 2026 preprints have sharper values, and the variational bound is known (Fu and Sohn). New, as far as we know: the formal proof and the short certificate (`rem:pp:certified-novelty`)
  - [x] The machine-checked Parisi and Gardner formulas, with the errata (`sec:sg:main-formulas`)
- [x] **3. Rates of ridge regression under power-law spectra (S).** Done 24 December, for kernel and random-features ridge regression (`RidgeRates.lean`, `RidgeRatesAsymptotic.lean`; Theorems 2.3.1 and 2.3.2 of Loureiro’s notes). The spectrum and the target follow exact power laws. The theorems give the orders of the deterministic bias and variance, not of the random risk. For random features they need 2d₁ ≤ max(n, p), which excludes the interpolation peak; at p = n with ℓ > α the variance is proved to tend to infinity. Left: spectra that are only comparable to a power law, and rates in the logarithmic cases r = 1 and r = 1/2 (r = 1/2 only for random features).
- [x] **41. Move the Tau Ceti pin past 28 December (S).** Done 29 December: the pin is `main-2026-12-29`, and LML’s copies of the uniqueness criterion are gone.
- [x] **27. Move to a newer Tau Ceti (S).** Done 27 December: the pin is `main-2026-12-26`. LML keeps its theorems on Lee–Yang, Griffiths’ inequalities and random currents, because none of them follows from Tau Ceti’s: LML allows weights in `[-1, 1]` for Lee–Yang, and any characters for the other two. Conversely, Tau Ceti’s versions cover cases that LML’s do not, such as one complex field per site and general even spins. LML now uses Tau Ceti’s Asano contraction and its lemmas on the heat semigroup, and its own copies are deleted. The blueprint compares the versions.
- [x] Clear the sorries in `DeepLinear/`, `Depth/` and `Approximation/` (24 Dec).

#### Finished since 17 December, in one line each

- [x] The GLM formula for every measurable channel, and the optimal errors for regular channels (steps 79 and 8; 1 Jan)
- [x] The largest energy of the Hopfield model with random signs (step 71; 2 Jan), and certified bounds for β\_c(3) (step 55; 1 Jan)
- [x] The replica formula for generalized linear models (M10, steps 4–7; 31 Dec and 1 Jan)
- [x] The optimal error of the spiked Wishart model, and the thresholds of the Wishart and Wigner models (part of step 8; 1 Jan)
- [x] Power-law couplings have the free energy of SK (step 75), and the site overlap with a weak SK term (step 76; 31 Dec)
- [x] Bounds for the critical point of the Ising model in every dimension (part of step 55), and Yang’s formula for unequal couplings (1 Jan)
- [x] The Edwards–Anderson model in large dimension: distance to SK, link overlap, thermodynamic limit (steps 67–70; 30 and 31 Dec)
- [x] Concentration Inequalities by Boucheron, Lugosi and Massart, 200 statements (29 to 31 Dec)
- [x] The high-temperature series of the 3D Ising model satisfies no algebraic differential equation (part of step 25; 30 Dec)
- [x] The Hopfield model with random signs at every temperature and load (step 65; 30 Dec)
- [x] The perceptron with a mixed p-spin term (step 61; 30 Dec) and in a uniform field (30 Dec)
- [x] A check of the authors’ Lean proof for the Edwards–Anderson model in large dimension (step 66; 30 Dec)
- [x] The exact transition of the overlaps for two layers of signs (step 58), and the law of the overlaps for every activation (steps 56, 59 and 60; 29 Dec)
- [x] The Gaussian Hopfield model: no constant minimizer below the critical temperature, and the largest energy (steps 63 and 64; 29 Dec)
- [x] The Hopfield model with Gaussian patterns at every temperature and load, and with random signs for β ≤ 1 (step 57; 29 Dec)
- [x] The critical point of the square lattice, Yang’s magnetization, and continuity at β\_c in every dimension d ≥ 2 (step 29; 29 Dec)
- [x] Random restricted Boltzmann machines, and when they are replica symmetric (step 30; 27 to 29 Dec)
- [x] The perceptron for convex activations: a unique minimizer, and an ultrametric limit law of the overlaps with weak patterns (29 Dec)
- [x] The phase transition of the two-dimensional Ising model, for unequal couplings too (step 24; 26 Dec)
- [x] The critical temperature of the Ising model in dimension d ≥ 2: it is positive and finite, with one Gibbs measure above it and a magnetization below it (26 Dec)
- [x] The series of the Ising pressure in a field, in every dimension (step 25; 26 Dec)
- [x] Van Handel’s lecture notes on probability in high dimension, 559 statements (26 to 29 Dec)
- [x] Onsager’s formula for the two-dimensional Ising model, for couplings of either sign (26 Dec)
- [x] The pressure exists for every absolutely summable, translation-invariant pair coupling and bounded spins, in any dimension (25 Dec)
- [x] The risk of the lasso when few coordinates are selected (first part of step 22; 25 Dec)
- [x] The training-time law of balanced deep linear networks at every depth (step 15, first half of M9; 24 Dec)
- [x] State evolution of AMP for compressed sensing and the lasso iteration (24 Dec)
- [x] The upper bound for the Ising perceptron with a teacher (24 Dec)
- [x] The write-up of the main results in the blueprint (step 1; 24 Dec)
- [x] Rates of kernel and random-features ridge regression (step 3; 24 Dec)
- [x] Deep linear networks: exact law of the output, and the limits in width and depth (24 Dec)
- [x] The convex Gaussian minimax theorem (24 Dec)
- [x] Talagrand’s Theorem 8.4.1: the constant must depend on ε (24 Dec)
- [x] The Parisi formula and ultrametricity (M2, M4, M8; 17 Dec), and the formula almost surely (23 Dec)
- [x] The Ising perceptron formula (M14; 22 Dec), and nine of its twelve extensions (23 Dec)
- [x] The SK model is replica symmetric exactly up to the AT line, also for random fields (M12, Toninelli’s converse, M15; 23 Dec)
- [x] The Gardner formula on the sphere, for Gaussian and sub-Gaussian entries (M17; 23 Dec)
- [x] The abundance of interpolators, Chen and El Alaoui’s Theorem 3.1 (23 Dec)
- [x] The Hopfield free energy with error K/N, at small load (23 Dec)
- [x] Uniqueness of the Parisi measure and its first-order condition (first part of M16; 23 Dec)
- [x] AMP state evolution: joint laws, rectangular and matrix-valued, memory, Lipschitz denoisers (M7; 23 Dec)
- [x] Adaptive interpolation, and the spiked Wishart model (first part of M10; 23 Dec)
- [x] The random energy model, and dense associative memories (M5; 23 Dec)
- [x] Propagation of chaos, and clustering of attention from a hemisphere (M6; 23 Dec)
- [x] The axiom check in CI (23 Dec)

## Where the blueprint stands (2 January 2027)

As of commit `4af20256c` (2 January 2027), the blueprint covers:

- Panchenko’s whole book (ch. 1–4 and Appendix A.1), with the uniqueness and the first-order condition of the Parisi measure;
- Talagrand Vol I ch. 1–7, with the main results of Volume II ch. 8–10 added to the chapters on the Shcherbina–Tirozzi and Hopfield models;
- the Ising perceptron, M14 and its extensions (441 statements, all formalized), and the Edwards–Anderson model, a new chapter (77 statements, all formalized);
- the AT line of the SK model, M12 and its converse (55 statements, all formalized);
- Krzakala–Zdeborová ch. 1–18, in their rigorous parts, and the GLM formula (429 statements, all formalized); heuristic steps are remarked, not formalized;
- a chapter on lattice Ising models (293 statements), a chapter on van Handel’s Probability in High Dimension (560 statements), one on Concentration Inequalities by Boucheron, Lugosi and Massart (403 statements with the exercises), and chapters on interacting particle systems (24 statements), ridge regression equivalents (18), Loureiro’s notes (17) and thesis (41), Zavatone-Veth’s thesis (264), and Mei’s lectures (STAT 260, 46), all formalized. The statements are the rigorous parts; the open theorems of the sources are listed in remarks.
- the chapters on learning theory, which now cover Telgarsky’s lecture notes except Warren’s theorem (Theorem 17.5), which the notes quote without proof. New since 1 January: margins and homogeneous networks (28 statements) and generalization of deep networks (19).

`SpinGlasses/` (1,096 files, about 308,000 lines) and `ForMathlib/` (2,811 files, about 586,000 lines) contain no sorries. The remaining 7 sorries in `LeanMachineLearning/` (4,236 files, about 999,000 lines) sit in `Optimization/`. The toolchain is Lean v4.38.0-rc2, with Tau Ceti pinned to its daily tag `main-2026-12-30`. These are text searches of the source; we did not compile it.

| Blueprint chapter | Content | Source | Status, 2 Jan 2027 |
| --- | --- | --- | --- |
| Panchenko | SK and mixed p-spin, Guerra–Toninelli, Aizenman–Sims–Starr, Dovbysh–Sudakov; Poisson–Dirichlet, Ruelle cascades, Parisi recursion, Bolthausen–Sznitman, cascade Ghirlanda–Guerra | Panchenko ch. 1–4 and Appendix A.1 | Done: all 312 statements of the book (335 blueprint statements in all, 330 with Lean; the other five are informal definitions), including the Parisi formula (Thm 3.1) for mixed p-spin models with all p ≥ 1, its differentiability, generic models, universality in the disorder (§3.8) and the structure of spin distributions (ch. 4). The three former gaps (the a\_N → 1 limit, Lemma 1.7 for a random measure, X\_l integrability) are closed, the book-form items (2.59)–(2.60) and Thm 2.11 are in, and §§2.4–2.5 prove positivity, ultrametricity (Thm 2.14), uniqueness (Thm 2.13) and existence (Thm 2.17) for random measures satisfying the Ghirlanda–Guerra identities. Added 17 Dec: the Parisi recursion with weight 0 (`WeightedGaussianRecursion.lean`), its first and terminal variations, comparison in the weights, and the Ghirlanda–Guerra identities at one parameter (`ContactPointPerturbation.lean`) |
| Talagrand ch. 1 | SK at high temperature, including vector spins, AT line, TAP equation with Onsager term | Talagrand Vol I ch. 1 | Done except unconditional §1.13 moment limits and part of §1.14 (417 of 420 statements). The case h = 0 of §1.9 (M15) was closed on 23 Dec with the Parisi formula: for β² > 1 the overlap stays away from every centre, uniformly in N (`SKZeroFieldOverlap.lean`) |
| Talagrand ch. 2 | Gaussian binary perceptron | Talagrand Vol I ch. 2 | Done |
| Talagrand ch. 3 | Shcherbina–Tirozzi model | Talagrand Vol I ch. 3 | Done; only Research Problem 3.2.13, open in the book, is left. Added 23 Dec, from Volume II ch. 8: hard constraints, the Gardner formula on the sphere for sub-Gaussian entries, emptiness above the critical density, thresholds of any sign at density below 2 (2 Jan), and the max–min formula for soft constraints at every load below 2. Added 24 Dec: the constant in Theorem 8.4.1 must depend on ε (237 statements) |
| Talagrand ch. 4 | Curie–Weiss, Hubbard–Stratonovich, Bovier–Gayrard localization, replica-symmetric equations | Talagrand Vol I ch. 4 | Done in the replica-symmetric regime (§§4.1–4.6). Added 23 Dec, from Volume II ch. 10: overlaps and free energy with error K/N at small load, and the annealed value at high temperature (173 of 175 statements, after the older route with error N^(−1/4) was deleted) |
| Talagrand ch. 5 | V-statistics model, on a smart-path engine generalized to any field energy | Talagrand Vol I ch. 5 | Done: all 123 blueprint statements formalized, including the variational formulas added on 12–14 Dec; the nine headline theorems pass an axiom audit. Left: optional exercises (5.3.1, 5.3.4, 5.4.1, 5.5.7, 5.5.9) and Research Problem 5.5.5, open in the book |
| Talagrand ch. 6 | Diluted SK model | Talagrand Vol I ch. 6 | Nearly done: 199 of 202 statements formalized, §§6.1–6.7 included (functional order parameter, replica-symmetric solution, Franz–Leone bound, continuous spins, concave Hamiltonians). Left: Lemma 6.4.3, Proposition 6.4.4 and the book’s form of the Franz–Leone bound; γ = 0 and p = 1 boundary cases of Thms 6.4.13, 6.7.9, 6.7.13; Exercise 6.5.2 in distributional form; the book's K/N rate in 6.4.8–6.4.9 (proved at N^(−1/2)); K-SAT appears only as a mark-law example |
| Talagrand ch. 7 | Random assignment problem: cavity ratios, uniform-cost weights, quadratic transportation cost | Talagrand Vol I ch. 7 | Done: all 81 statements, including the main Thm 7.1.2 (also with the Poisson formulas), a machine-checked refutation of the printed (7.13), and a corrected Thm 7.1.4 for small β (see Errata) |
| Ising perceptron (M14) | Variational formula of the Ising perceptron: step-path recursions, the entropy S, monotone paths, the fresh-pattern limit, synchronization | OpenAI 2026 (Ising perceptron); M14 | Done (22 Dec), with nine of twelve extensions (23 Dec); all 441 statements formalized. The mean free energy converges to the variational value for every measurable f of linear growth and every α ≥ 0. Extensions: random activations, hard constraints with a sharp threshold, no solutions above density 0.8331 for the half-space, large deviations, Gardner’s formula at small density, and a test that decides replica symmetry for convex f. The AT condition does not decide it, even at the best constant path. A second reader found no false statement in the extensions. Added 24 Dec: the minimal training loss with random labels, and an upper bound with a teacher. Added 26 Dec: concavity of the field functional at a fixed magnetization, a better upper bound with a teacher, and the increments of the matching lower bound. Added 27 Dec: the formula with a teacher, and the smallest training loss. Added 28 and 29 Dec: random restricted Boltzmann machines, a unique minimizer for convex f, the first-order condition, the limit law of all overlaps with weak patterns, a counterexample to the AT condition at every solution, and the Hopfield model with Gaussian patterns at every temperature. Added 30 Dec: a uniform field, the Hopfield model with random signs, p-spin terms, and the exact transition of the overlaps for two layers of signs. Added 31 Dec: the upper bound in any external field, and Hopfield patterns with general laws reduced to Gaussian patterns in random fields. Left: concave f |
| AT line (M12) | Replica symmetry of the SK model up to the de Almeida–Thouless line: two-replica Guerra bound, coercivity, exponential concentration and second moments of the overlap | Kusuoka–Nakajima 2026; Lopatto 2026 | Done (23 Dec); all 55 statements formalized. For all real β and h, the free energy tends to the replica-symmetric value exactly when α ≤ 1. The same holds for independent random fields of any law with a finite mean. For constant h ≠ 0 and α < 1 there are also the O(1/N) rate, all even moments, and the central limit theorem of the overlap. Left: Lopatto’s own proof through the Parisi measure |
| Krzakala–Zdeborová | Statistical physics of inference: Curie–Weiss, random field Ising, random matrices, BP and Bethe free entropy, graph colouring, Bayes-optimal denoising, the spike model, AMP | Krzakala–Zdeborová lecture notes | All 264 statements for ch. 1–9 and all 54 for ch. 10–18 (26 Dec); 429 statements by 2 Jan, all formalized. Newest: the replica formula for generalized linear models with any measurable channel, their optimal errors for regular channels, and the optimal errors and thresholds of the spiked Wishart and Wigner models for unbounded priors. Earlier: adaptive interpolation, AMP for Lipschitz denoisers, matrix-valued AMP, the random energy model, the spike-Wigner free entropy and overlap, joint and rectangular AMP, I-MMSE |
| Submodule | Lattice Gibbs specifications (`gibbs-measure`) | — | Added 4–5 Dec; superseded by TauCeti’s Gibbs measures, to be removed |
| Lattice Ising models | Existence of the pressure, Onsager’s formula and its critical curve, Peierls’ argument, the critical temperature, Lee–Yang zeros, the series in a field, random currents | Onsager 1944; Friedli–Velenik; the 3D Ising repository | New 25–29 Dec, 293 statements by 2 Jan, all formalized. In dimension 2, Onsager’s formula for two couplings of either sign, and the phase transition for positive ones. In every dimension d ≥ 2, a finite critical temperature, with one Gibbs measure above it and a magnetization below it. Since 27 Dec: sharpness on ℤ^d, and β\_c(2) ≤ ½ log(1 + √2). Since 29 Dec: equality, Yang’s magnetization, continuity at β\_c for every d ≥ 2, the infrared bound, and the random-cluster model. Since 1 Jan: Yang’s formula for unequal couplings, the plus state on any locally finite graph, and explicit bounds for β\_c(d), with 0.2027 ≤ β\_c(3) ≤ 0.2528. Left: 4D triviality |
| Probability in high dimension | Poincaré and log-Sobolev inequalities, transport and concentration, chaining and majorizing measures, combinatorial dimension, sharp thresholds, Stein’s method | van Handel, lecture notes (2016) | 26 to 31 Dec: all 560 statements formalized, now with the problems of chapter 5 and the central limit theorem for triangle counts. A few items are left, such as Stein’s method for a general covariance (SpinGlasses\_vanHandel\_plan.md) |
| Edwards–Anderson model | Free energy on finite graphs and on the lattice, distance to SK, link overlap, fluctuations, Ghirlanda–Guerra identities | Marinari, Mourrat and Parisi 2026 | New 30 and 31 Dec: all 77 statements formalized, with LML’s own proof, power-law couplings and the site overlap with a weak SK term. Left: disorder chaos |
| Concentration inequalities | Entropy method, isoperimetry, transport, suprema of empirical processes, sharp thresholds | Boucheron, Lugosi and Massart (2013) | 29 Dec to 1 Jan: 403 statements, now with most exercises, the inequalities of Klein and Rio and of Samson, Haussler’s packing lemma, and counterexamples to several misprints |

**Change since 22 December.** 23 commits (`ab56f887` to `dfb33397`, not counting merges) finished two headline targets and one library.

- **M14, the perceptron formula.** Proposition 6.2, the lower bound and Theorem 2.3 are proved, along with the general activations, general patterns and small-α check.
- **M12, the AT line.** Route A went from not started to the limit theorem in one day. It holds without Lopatto’s hypothesis h > 0. In the open region the overlap concentrates exponentially, and N times its second moment converges to an explicit constant.
- **M7, AMP.** State evolution is proved for the spiked Gaussian matrix, with bounded signals and bounded smooth denoisers. The proof needs no non-degeneracy assumption.
- **Inference.** The spike-Wigner free entropy and overlap limits are proved.
- **Elsewhere.** The variational form of the Bethe functional, the zero-temperature Bethe limit, and two random-graph models for Potts are in.

**Later on 23 December** (to `65d08776`).

- **M12.** The O(1/N) rate, then all even moments of the overlap for h > 0 and α < 1. The central limit theorem is the only theorem left.
- **Review.** A second reader compared the main statements of M12 and M14 with their sources and found no error; 16 main theorems use only the three standard axioms. The report is `docs/Gardner_G4_second_reading.md`.
- **Volume II.** Its text is now in `docs/`. The same reader confirmed our argument for the spherical Gardner formula and listed eight slips in the book.
- **Inference.** Krzakala–Zdeborová ch. 10–18, including the random energy model.

**Later still on 23 December** (`65d08776` to `d69cc7c7`, about 65 commits).

- **M12 is finished:** the central limit theorem of the overlap, up to the AT line.
- **M17 is finished:** the Gardner formula on the sphere, and no solutions above the critical density. The latter is Conjecture 8.4.4 in Talagrand’s book, known on paper since 2013.
- **Perceptron.** Nine of the twelve planned extensions of M14, and Gardner’s formula on the cube at small density.
- **Hopfield.** The free energy at small load, the high-temperature region, and overlaps with error K/N.
- **Parisi measure.** The functional is convex in the order parameter, and the minimizer is unique. The proof uses finite recursions only, so it did not need the Parisi PDE.
- **AMP.** Joint laws across iterations, and rectangular matrices.
- **Clean-up.** The largest proofs were split, and copies of Tau Ceti lemmas removed.

**The evening of 23 December** (`d69cc7c7` to `f328888e`).

- **SK model.** Toninelli’s converse, so replica symmetry holds exactly up to the AT line, for constant and for random fields. The case h = 0 of Volume I (M15) is closed.
- **Parisi measure.** The first-order condition, a unique minimizer for every law, and first facts about its support: 0 belongs to it without a field, and it stays away from 1.
- **Volume II.** Sub-Gaussian entries and thresholds of any sign on the sphere; the Hopfield free energy with error K/N; the max–min formula at every load below 2.
- **Inference.** Adaptive interpolation in a general form, and the spiked Wishart model.
- **AMP.** Lipschitz denoisers instead of bounded ones.
- **Associative memories.** The capacities of Krotov–Hopfield and Demircigil et al., the Lucibello–Mézard retrieval threshold, and the link to attention.
- **Particle systems.** Kac chaos, propagation of chaos, and exponential clustering of self-attention from a hemisphere.
- **Learning theory.** Deterministic equivalents of sample covariance resolvents, random-features ridge regression, and a Rademacher generalization bound.
- **Checks.** An axiom check of the headline theorems in CI, and a second reading that found no false statement. One counterexample proved less than its text said, and is now proved in full.

**On 24 December** (`f328888e` to `10815179`, about 140 commits).

- **Audits.** Repeated proofs are replaced by general lemmas.
- **Perceptron.** The minimal training loss of the Ising perceptron with random labels, for losses that need not be convex. Labels from a teacher are reduced to a fixed overlap.
- **Volume II.** The constant in Theorem 8.4.1 must depend on ε.
- **Deep linear networks.** The exact law of the output on one input at every width and depth, the log-normal limit when depth and width grow together, and exact moments of the kernels. At fixed width and critical weight variance the moments diverge with the depth, while the output itself collapses to zero.
- **Ridge regression.** Rates under power-law spectra, and the bias and variance for a general covariance.
- **Gaussian comparison.** The convex Gaussian minimax theorem, with the localization of the minimizers.
- **AMP.** Rectangular iterations with matrix iterates, and self-tuned parameters.
- **Multi-index models.** The weak recovery threshold of state evolution, and the first gradient step.
- **Zavatone-Veth’s thesis.** A new chapter: exact priors, finite-width corrections, metrics of wide networks, sampling. Several printed formulas needed a correction.
- **Tau Ceti.** LML was pinned to the daily tag `main-2026-12-23`. Three LML lemmas that Tau Ceti now has are deleted.
- **`Optimization/`.** Theorem 7.6 and Lemma 7.3 of Telgarsky are proved in full, and two ridge limits have weaker hypotheses.
- **Folders.** `Probability/Distributions/Gaussian`, `Probability/Moments` and `MeasureTheory/Integral` in `ForMathlib/` are split into subfolders (330 files). `scripts/folder_split/moves.tsv` lists the old and new module names. A branch with its own new files merges `main` and then runs `python3 scripts/folder_split/apply_moves.py . --names-only`.
- **Literature.** More than 70 papers added to `docs/literature`.

**The afternoon and evening of 24 December** (`10815179` to `7976e1dd`, about 70 commits).

- **Deep linear networks.** The balanced flow is a mirror flow in a changed time, which gives a rate for every convex loss and every depth. The exact exponent for power-law data follows, for weight matrices of any width. The team also found a start from which the loss never gets below that of the zero predictor.
- **Lasso and compressed sensing.** State evolution of AMP for Lipschitz denoisers and soft thresholding, at several times; the calibration of the threshold to the penalty; stability of approximate minimizers.
- **Perceptron.** The upper bound of the free energy with labels from a teacher.
- **Gaussian comparison.** Gordon’s escape through a mesh, Kahane’s lemma without the assumption of equal variances, and universality of the ground state.
- **Zavatone-Veth’s thesis.** Predictor corrections at every depth, skip connections, linear Langevin samplers. The chapter grew from 76 to 114 statements.
- **Approximation.** Barron’s representation, the multivariate folklore bound and Leshno’s theorem.
- **Audits.** Rounds 30 to 49. They also refute a coefficient printed in Talagrand’s (2.41).

**On 25 and 26 December** (`7976e1dd` to `d475d34f`, 133 commits without merges).

- **Ising model.** The pressure of lattice systems with bounded spins and any absolutely summable, translation-invariant pair coupling; Jordan–Wigner fermions; the exact partition function of a cylinder; and Onsager’s formula for free boxes. The first plan was to port the 3D Ising repository’s proof. The team followed its fermion route but wrote most of it anew, and dropped its condition that both couplings are nonnegative.
- **Lasso.** The solution is close to the message passing iterate, and its risk follows, when few coordinates are selected. State evolution for compressed sensing now allows a signal and noise with only a finite second moment. Rates of ISTA and FISTA.
- **Perceptron.** The field functional is concave at every fixed magnetization in (−1, 1), although it need not be at a fixed field. The sharp formula with a teacher needs this. The proof shows on the way that second moments of the Parisi recursion are convex functions of its slope.
- **Random matrices.** The limit of D + W for a deterministic D and a Wigner matrix W, the edges of products of Gaussian matrices, and the solution of the random-features equations.
- **Zavatone-Veth’s thesis.** The chapter grew from 114 to 168 statements: kernel concentration for deep networks, finite-width corrections with rates, spectral edges, sampling circuits.
- **Audits.** Rounds 50 to 58. False statements in the renormalization files were corrected, and nine of the 17 sorries are gone.

**Later on 26 December** (`d475d34f` to `3e9c56282`, 111 commits without merges).

- **Ising model.** The phase transition of Onsager’s formula, from a general theorem on integrals with a logarithmic singularity. Peierls’ argument in every dimension d ≥ 2, so the critical temperature that Tau Ceti defines is positive and finite. The Gibbs measure is unique exactly where the pressure is differentiable in the field, so it is unique in every nonzero field. The series of the pressure in a field has explicit coefficients in every dimension. Random currents and the switching lemma are the first step towards sharpness.
- **Perceptron with a teacher.** The upper bound chooses the external field after the field path. For the lower bound, the increments for one more pattern and one more spin are proved in the limit, if the overlap with the teacher concentrates.
- **Probability in high dimension.** Van Handel’s lecture notes: generic chaining and the majorizing measure theorem, Talagrand’s concentration inequality by transport, the theorems of Sanov, Gozlan, Gross and Nelson, sharp thresholds, and Stein’s method.
- **Clean-up.** Sixteen of the last twenty long proofs were split, and the open items of the duplicate searches are closed.

**On 27 December, before 02:15** (`3e9c56282` to `16ffc0c6a`, 30 commits without merges).

- **Ising model.** The finite-volume part of the proof of sharpness by Duminil-Copin and Tassion, on any countable graph of bounded degree: their differential inequality, the magnetization lower bound, and exponential decay from one finite set with a small boundary flux. On the way: the GHS inequality, the concavity of the magnetization in the field, and the Simon–Lieb inequality, all by random currents.
- **Probability in high dimension.** The problems of van Handel’s chapter 5: covering numbers, chaining with any maximal inequality, and the rate of the Wasserstein law of large numbers with matching lower bounds. The number of triangles of a random graph satisfies the central limit theorem exactly when np → ∞, for edge probabilities bounded away from 1. Dudley’s bound has the constant 9 in place of 100.
- **Tau Ceti.** The pin moved to 26 December (step 27).
- **Perceptron, AT line and Volume II.** No new Lean theorem. The blueprint now has the counterexamples for one more spin and one more pattern with a teacher, and a stronger concentration statement; they are not formalized.

**From 27 to 29 December** (`16ffc0c6a` to `f8b54ee71`, 334 commits without merges).

- **Ising model.** Sharpness on ℤ^d, the critical point of the square lattice, Yang’s magnetization, and continuity of the magnetization at β\_c in every dimension d ≥ 2. The last one brought reflection positivity, the infrared bound, double random currents and Burton and Keane’s theorem. Also new: the random-cluster model, with its critical point equal to the Ising one, and the differential transcendence of the series for the lattice in three and more dimensions.
- **Perceptron.** The formula with a teacher and the smallest training loss (27 December). Random restricted Boltzmann machines. For convex Lipschitz activations: the minimizer is unique, the first-order condition is necessary and sufficient, and the optimal field path is unique. The law of all overlaps converges to an ultrametric law, if the model has extra patterns whose strength then tends to 0. Two counterexamples: the AT condition at every solution does not give replica symmetry, and one more spin needs the Ghirlanda–Guerra identities. Entries may have a different law at every site.
- **Hopfield model.** With Gaussian patterns, the limit of the free energy at every temperature and load, with a unique minimizer. The high-temperature phase is exact, also for random signs. For random signs the limit is the Gaussian one for β ≤ 1, and a different one for β > 1 at small load. On the way: activations of quadratic growth, sub-Gaussian patterns, and one curvature criterion for all activations.
- **Probability in high dimension.** The chapter grew from 269 to 559 statements. New: Itô’s formula for functions of an Itô integral, Girsanov’s theorem when the density has mean one, the entropy of a change of drift, Markov semigroups on L^p, and Stein’s method for universality.
- **AT line and Volume II.** No new main theorem. The audits removed the hypothesis α ≥ 0 from 76 theorems, because it follows from the others.
- **Tau Ceti.** The pin moved to 29 December (step 41).

**From the evening of 29 December to 30 December** (`f8b54ee71` to `d13559815`, 160 commits without merges).

- **Hopfield model.** The free energy with random signs at every temperature and load, in L¹ and almost surely, also for unbounded entries if one pattern has entries ±1. With Gaussian patterns: a uniform field, the largest energy, and no constant minimizer below the critical temperature.
- **Perceptron.** The exact transition of the overlaps for two layers of signs, with nothing added to the model. The law of all overlaps for every integrable activation, for R² and |R|, and with an additional p-spin term. A uniform external field. The entropy of the path is strictly convex in its law, which gives unique minimizers in one step.
- **Probability in high dimension.** The book *Concentration Inequalities* of Boucheron, Lugosi and Massart, 96 statements so far: Φ-entropies, moment inequalities, the Gaussian isoperimetric theorem, Bobkov’s and Margulis’ inequalities, Janson’s inequality, and Bousquet’s and Nemirovski’s inequalities. Several misprints of the book have counterexamples in Lean. Four tools came from the Hopfield proof: the upper tail, the variance and all moments of a free energy, and an exchange of the entries when their coefficients are small.
- **Ising model.** The first resonance of the vacuum eigenvalue for the 3D series: its residue is a sum of squares over spanning trees and is not 0, and the logarithm of the eigenvalue has a pole there on one cross-section. The step to the bulk series is left.
- **Edwards–Anderson model.** The authors’ Lean proof for large dimension was checked and passes (step 66).
- **Clean-up.** Duplicates of Tau Ceti and Mathlib were removed, and a first audit of Mathlib’s conventions was written.

**From the evening of 30 December to 31 December** (`d13559815` to `76e589624`, 121 commits without merges).

- **Edwards–Anderson model.** A new chapter, with steps 67–70 of the to-do list: the distance to SK in large dimension, the limit of the link overlap, the thermodynamic limit, the order of the fluctuations, and the Ghirlanda–Guerra identities for the link overlap.
- **Tools for it.** Recursions of Parisi type for coupled spins on ℝᴺ, the Brascamp–Lieb inequality with the inverse Hessian, lower bounds of Cramér–Rao type, and the matrix bound for the overlaps.
- **Hopfield model with other patterns.** For bounded entries of any laws, the free energy equals, up to ε, the largest free energy of finitely many models with Gaussian patterns in random external fields. The upper bound for the perceptron in a random field is proved (step 77).
- **Concentration inequalities.** The chapter on Boucheron, Lugosi and Massart grew from 96 to 200 statements. New: Harper’s vertex isoperimetric theorem, the matrix deviation inequality and the Klartag–Mendelson theorem, model selection and the lasso with Gaussian noise, fast rates over VC classes, Cheeger constants of products, and sharp thresholds from small boundaries.
- **Ising model.** The high-temperature series of the 3D model without a field satisfies no algebraic differential equation (Theorem 2.1 of the source). Work on the isotropic case has started.
- **Tau Ceti.** The pin moved to 30 December, and more duplicates were removed.

**From the evening of 31 December to 1 January** (`76e589624` to `b3c5b44de`, 315 commits without merges; about 70 of them come from a branch of 25 and 26 December).

- **Generalized linear models.** The replica-symmetric formula for bounded priors, a Gaussian design and regular output channels (steps 4–7), also with a scalar side channel. The derivative of the formula, the limit of the mean overlap, an upper bound for the overlap in probability, and a lower bound for the optimal prediction. All observations are allowed to have any values, not only real ones.
- **Spiked matrices.** The optimal error of the spiked Wishart model for priors with finite second moments, and the thresholds of the Wishart and Wigner models.
- **Inference in general.** The concentration of the overlap for any likelihood, the exchange of observations that are partly garbled, and the comparison of two priors in every dimension.
- **Spin glasses.** Power-law couplings with α ≤ d have the free energy of SK, with a rate (step 75). The site overlap with a weak SK term (step 76). The Ghirlanda–Guerra identities of mixed p-spin models with explicit errors at finite size.
- **Ising model.** Yang’s formula for unequal couplings, the plus state and its DLR equations on any locally finite graph, 1/(2d) ≤ β\_c(d), and an upper bound for d ≥ 3. For the 3D series of the source, the logarithm of the free energy is not algebraic over the meromorphic functions; the case of the free energy itself is reduced to one statement modulo 2.
- **Concentration inequalities.** Most exercises of Boucheron, Lugosi and Massart, with counterexamples to several misprints; the chapter has 391 statements.
- **Zavatone-Veth’s thesis.** Learning curves of ridge regression on deep linear Gaussian features at every depth, and Bayesian deep linear networks at zero temperature. The chapter grew from 168 to 264 statements.

**From the evening of 1 January to the night of 2 January** (`b3c5b44de` to `4af20256c`, 40 commits without merges).

- **Generalized linear models.** The formula for every measurable channel with bounded densities, for densities with an integrable envelope, and for unbounded outputs with Gaussian noise; priors with a finite second moment (step 79). The convergence of the overlap, and the optimal error for even tensor powers of the signal, for regular channels (step 8).
- **Hopfield model.** The largest energy for random signs and an explicit region where it beats Gaussian patterns (step 71). Random signs are dominated by Gaussian patterns with the optimal factor π/2, for all sizes.
- **Ising model.** Fisher’s bound in every dimension and a certified value of the lattice integral, so 0.2027 ≤ β\_c(3) ≤ 0.2528 (step 55).
- **Learning theory (Telgarsky’s notes, Sections 4 and 8 to 16).** The universality of the tangent kernel of ReLU networks, gradient flow near the initialization, margin maximization for homogeneous networks without assuming a chain rule, Rademacher and covering bounds for deep networks, and counterexamples to several printed bounds.
- **Concentration inequalities.** Klein and Rio’s two tails for suprema, Samson’s lower tail, and Haussler’s packing lemma for VC classes.

**What these theorems do not cover yet:**

- the perceptron threshold is proved to exist, but its value is not: 0.8331 is only an upper bound for the half-space;
- the test for replica symmetry needs a convex activation, and the half-space is concave;
- for the Hopfield model with random signs and β > 1, the free energy is known at every load, but the overlaps only for α ≤ m⁴/(Lβ), with an unspecified constant L (steps 72 and 73);
- the interpolator theorem needs density below 1;
- the GLM formula needs a Gaussian design (step 80), and the theorems on the optimal errors also need a bounded prior and a channel whose density is bounded below; so the test error of logistic regression and of the perceptron with a teacher is not covered (step 83);
- AMP needs a bounded signal, except for compressed sensing with smooth denoisers at one time;
- the risk of the lasso needs a small fraction of selected coordinates, and bounded signal and noise;
- the perceptron formula with a teacher has no rate of convergence, and for losses without uniform lower tails it assumes continuity of the activation at the fields of ±teacher;
- for the Ising model, nothing is proved about critical exponents in three dimensions or about scaling limits;
- the limit law of the overlaps of the perceptron is proved with extra weak patterns, not for the model without them. Without them, the transition of 𝔼⟨R²⟩ is proved for two layers of signs (step 58).
- The theorems on the Edwards–Anderson model are about large degree, without a field. They say nothing about order in a fixed dimension, and they control the site overlap only with a weak SK term (step 76).

**Bridges already in the blueprint** (written by the wider Lean Machine Learning project):

- Ch. 12–13, gradient flow and two-layer lazy training; ch. 18, mean-field regime and particle systems: the starting point for Phases 6 and 8.
- Ch. 15, projections and Gaussian conditioning: the core tool of AMP state evolution (Phase 4) and of rigorous DMFT (Phase 8).
- Ch. 19, double descent in random-feature regression: the model class behind the solvable scaling-law papers (Phase 6) and the diffusion random-features analysis (Phase 7).
- Ch. 20, renormalization and deep linear networks: the setting of the 2026 dispute on whether depth speeds up training (Phase 6).

**Reusable ForMathlib infrastructure already built:** Gaussian integration by parts, comparison and interpolation; Gibbs measures as Mathlib's `Measure.tilted` with replica Stein identities; Talagrand's convex-distance concentration; Brascamp–Lieb, Herbst and Poincaré for log-concave measures; `TransportCost`; `Empirical`; `TiltedZeroTemperature`; `UltrametricEmbed`; de Finetti, Aldous–Hoover and Dovbysh–Sudakov.

**Conventions that shape the remaining work:** Poisson processes and cascades are block-indexed and order-free rather than ranked; the cavity runs N → N+1 with constants quantified before N; interpolations differentiate on open intervals; unproved external limits enter as explicit hypotheses; Gaussian integration by parts assumes growth at most C·e^(c‖y‖₁).

## Roadmap at a glance

**The GLM formula is done; next: when does a perceptron learn its teacher?** Top row and Phase 1: already in the blueprint. Arrows point from what is needed to what needs it.

```mermaid
flowchart TD
  PB["<b>Panchenko’s book</b><br/>Chapters 1–4: Parisi formula, spin laws"]
  TN["<b>Talagrand and notes</b><br/>Volume I ch. 1–7; Krzakala–Zdeborová ch. 1–18"]
  ML["<b>Earlier ML chapters</b><br/>NTK, mean field, random features, deep linear"]
  P1["<b>Phase 1: done 17 Dec</b><br/>Parisi formula, Ghirlanda–Guerra, ultrametricity"]
  P2["<b>Phase 2: Volume II</b><br/>Sphere, cube, Hopfield: main theorems done, with rates"]
  P3["<b>Phase 3: after 2011</b><br/>First-order condition done; next: ground state, FRSB"]
  P4["<b>Phase 4: algorithms</b><br/>Lasso risk (sparse) done; next: Montanari, overlap gap"]
  P5["<b>Phase 5: neural networks</b><br/>GLM and teacher formulas, RBMs, Hopfield done; next: the teacher threshold"]
  P6["<b>Phase 6: scaling laws</b><br/>Balanced depth law done; next: all initial weights"]
  P7["<b>Phase 7: generative</b><br/>REM free energy done; next: kernel density, diffusion"]
  P8["<b>Phase 8: mean field</b><br/>Chaos, clustering done; next: two-layer networks, DMFT"]
  P9["<b>Phase 9: classical Ising</b><br/>Critical point, Yang, continuity done; next: cubic bounds"]
  VT["<b>Verification targets</b><br/>AT line, Hopfield free energy done; next: FRSB"]
  PB --> P1
  TN --> P2
  ML --> P6
  ML --> P7
  ML --> P8
  P1 --> P3
  P1 --> P4
  P2 --> P5
  P3 --> VT
  P4 --> P5
```

Phase 9 has no prerequisites; Curie–Weiss (9.1) is done. It feeds Phases 3a and 7, and names the Onsager term in TAP and AMP (Phases 3c, 4).

Phase 1 was finished on 17 December, so nothing on this diagram waits on it any more: Phases 2–5 build on the formalized Parisi formula, Phases 6, 7 and 8 build on existing chapters, and Phase 9 needs nothing at all. Not drawn: Phase 7 also uses chapter 22’s Poisson-process tools for the REM, and Phase 3's Hamilton–Jacobi work feeds the mean-field PDE in Phase 6; Phase 8's rigorous DMFT (8d) also needs Phase 4's AMP library, which is now the main internal dependency left.

## Phase 1: finish the classical core

Goal: a Lean statement and proof of the Parisi formula for mixed p-spin models, together with Panchenko's ultrametricity theorem. **Met on 17 December 2026** for all p ≥ 1, odd and even; Phases 3–4 now build on it.

**Status (17 Dec).** Phase 1 is done. 1a and 1b are formalized through the Parisi formula for mixed p-spin models (Panchenko Theorem 3.1, all p ≥ 1), together with Panchenko §§3.7–3.8 and chapter 4. In 1c, chapters 3–5 and 7 are done and chapter 6 is nearly done. What the exit criterion still asks for is process, not mathematics: a second-reader review of the main statements and a CI axiom audit.

**TauCeti (9 Dec).** LML already proves the mapping, superposition and marking theorems for Poisson processes (ch. 22, poissonProcess\_marking), so 1b needs nothing from TauCeti for point processes. Its finite de Finetti and Aldous–Hoover results may shorten the Dovbysh–Sudakov step. Guerra, Ghirlanda–Guerra and ultrametricity themselves are not in TauCeti.

**1a. Close the gaps in the Panchenko chapter** (S–M)

1. **Done:** Poisson–Dirichlet Ghirlanda–Guerra identities (Thm 2.7) and uniqueness (Thm 2.8).
2. **Done 16 Dec: the a\_N = N/(N+1) → 1 limit.** (1.73) now holds as stated in the book: Theorem 1.3 is applied with the pairs (a\_N, R) as overlaps, so one function serves all N.
3. **Done 16 Dec: Lemma 1.7 for a random measure.** Proved up to an isometry on any separable Hilbert space. The book’s “orthogonal operator” version cannot hold (see Errata).
4. **Done 16 Dec: X\_l integrability.** If E e^(sX\_r) < ∞ then E e^(sX\_l) < ∞ for every l, so the Parisi functional is defined for every finite-step ζ with no extra hypothesis. The extension to every law on \[0, 1\] was added on 23 December (`ParisiFunctionalOfLaw.lean`).
5. **Done 16 Dec: interface.** The book-form items (2.59)–(2.60), Lemma 2.5 and Thm 2.11 are formalized, so chapter 3 can cite chapter 2 as printed.

**1b. Panchenko's proof of the Parisi formula, in dependency order** (L–XL)

1. **Done 17 Dec:** Guerra's replica-symmetry-breaking upper bound (§3.4).
2. **Done 17 Dec:** Ghirlanda–Guerra identities from a small Gaussian perturbation (§3.2), stated for any random energy on a finite set.
3. **Done:** Talagrand's positivity principle, under the exact identities (Thm 2.16) and for finite systems (§3.3).
4. **Done:** ultrametricity from the Ghirlanda–Guerra identities (Thm 2.14; Panchenko 2013, *Annals of Mathematics*), with uniqueness (Thm 2.13).
5. **Done 17 Dec:** the Aizenman–Sims–Starr representation (§3.5) and the Parisi formula (§3.6), plus differentiability of the formula, generic models (§3.7) and universality in the disorder (§3.8).
6. **Done 17 Dec:** Panchenko's chapter 4 (asymptotic spin distributions, regularizing perturbations, structure of spin distributions) and the cut-norm appendix.

**1c. Remaining Talagrand Volume I chapters, prioritized by where they lead** (check titles against your copy)

| Chapter (blueprint ch.) | Status, 16 Dec | What remains | Priority now |
| --- | --- | --- | --- |
| 1, SK at high temperature (23) | Done except §1.13 and part of §1.14 (§1.9 at h = 0 was closed on 23 Dec, M15) | Props 1.9.5, 1.9.7 and Thm 1.9.6 at h = 0, where the book's proof fails (see Errata); unconditional moment limits in §1.13 | Low by Volume I methods: at h = 0 the claim needs Parisi theory (Phase 1b or 3b) |
| 3, Shcherbina–Tirozzi (25) | Done | Research Problem 3.2.13 (open in the book) | — |
| 4, Hopfield model (26) | Done in the replica-symmetric regime (137 of 139) | A tail bound and a weighted binomial log-sum limit; beyond replica symmetry, see Phase 5b | Low |
| 5, V-statistics model (27) | Done (117 statements) | Optional exercises; Research Problem 5.5.5 (open in the book) | — |
| 6, Diluted SK and K-SAT (28) | Nearly done (190 of 193 statements) | Lemma 6.4.3, Prop 6.4.4, Exercise 6.5.2; γ = 0 and p = 1 boundary cases; the book's K/N rate in 6.4.8–6.4.9; a standalone K-SAT theorem; the stale status remark | Low |
| 7, An assignment problem (29) | Done (81 statements) | Thm 7.1.4 for large β | — |

Recommendation: with Volume I essentially done, nothing competes with the critical path. Put the main effort on Panchenko chapter 3 (M2, M4, M8), and make the Krzakala–Zdeborová notes (Phase 5c) the parallel reading track, since their later chapters feed Phases 4–5. Chapter 7 is done.

**Exit criterion for Phase 1:** a sorry-free theorem of the form "the free energy F\_N converges almost surely to the infimum of the Parisi functional over ζ", plus ultrametricity of the asymptotic Gibbs measure under the Ghirlanda–Guerra identities, with every limit hypothesis in the open-hypotheses ledger (see Priorities) discharged, the statement reviewed by a second reader against Panchenko's book, and a CI axiom audit showing only Lean's standard axioms. On 17 Dec the mathematical part is met; the review and the audit remain.

## Phase 2: Talagrand Volume II, selectively

Formalize the "advanced replica-symmetry" half of Volume II and skip most of the "low temperature" half, because Phase 1 already proves the Parisi formula by Panchenko's shorter route. Effort: L.

**Status (23 Dec).** The main theorems of chapters 8, 9 and 10 are proved, and Toninelli’s theorem from chapter 13. That covers the Gardner formula on the sphere for sub-Gaussian entries (M17), Gardner’s formula on the cube at small density, and the Hopfield overlaps and free energy with error K/N at small load. Left: rates on the cube, the larger Hopfield region, and densities from 1 up to the critical one for interpolators and for negative thresholds.

**Tau Ceti.** Gordon’s inequality came from its version for finite families, which LML extended to compact sets and Gaussian matrices. The extension is general, so it is a good candidate to contribute back.

**Shorter than the book.** Two proofs avoid most of the book’s estimates. On the sphere, a convexity argument with Gordon’s inequality replaces sections 8.2–8.3. On the cube, M14’s formula and convexity replace sections 9.3–9.5.

**Detailed plan.** The remaining steps and their order are in the [Plan for the Gardner formulas and the advanced Hopfield results](https://claude.ai/artifact/PHwWXfNs11QqPNRsLVVw23). Chen and El Alaoui’s theorem on the abundance of interpolators was proved on 23 December. The K/N rate for the Hopfield free energy followed the same evening. Next is the interpolator theorem from density 1 upwards.

- **Keep: the Gardner formulas** for the spherical perceptron and the discrete cube. They extend the Talagrand perceptron and Shcherbina–Tirozzi chapters directly. Recent work on structured data (the 2026 preprint *How abundant are good interpolators?*) explicitly follows Talagrand's proof of the spherical Gardner formula, so a Lean version would serve current research.
- **Keep: the advanced Hopfield material** (chapter 10). Its prerequisite, chapter 4 of Volume I, is done.
- **Skip, or do last:** Talagrand's own proof of the Parisi formula. It duplicates Phase 1 with heavier machinery.
- **Low priority:** the other four low-temperature chapters (12, 13, 15 and 16, listed below), except for one short theorem in chapter 13.

**The low-priority chapters.** Part II of Volume II (“Low Temperature”) has five chapters. Chapter 14, *The Parisi Formula*, is the one to skip or do last. The other four are:

| Chapter | Content | What LML already has | What would be new |
| --- | --- | --- | --- |
| 12. The Ghirlanda–Guerra Identities | The identities and their extended form, a positivity principle, the law of the overlaps at given disorder | The identities for any random energy whose perturbed free energy concentrates, and positivity, by Panchenko’s route | The law of the overlaps at given disorder (12.4) and large deviations (12.5) |
| 13. The High-Temperature Region of the SK Model | Toninelli’s theorem (13.3.1): replica symmetry fails beyond the AT line. Replica symmetry exactly where Guerra’s one-step bound gives nothing better (13.4.1) | Replica symmetry for α ≤ 1 (M12), which is stronger than 13.4.1 on that side | Toninelli’s theorem. **Done 23 Dec, also for random fields:** with M12 it gives the exact region, α ≤ 1 for h ≠ 0. M12 also answers Research Problem 13.3.5 |
| 15. The Parisi Solution | Pure states, Panchenko’s invariance and ultrametricity theorems for finitely many overlap values, bounds for several copies | Ultrametricity in general, uniqueness of the overlap law | Decomposition into pure states (15.4), bounds for several copies (15.7.3). Chaos appears only as conjectures |
| 16. The p-Spin Interaction Model | Odd p, where the methods of chapter 14 fail: one step of replica symmetry breaking for β up to exponentially large in p | The Parisi formula for every p, odd included | The description of the Gibbs measure as separate pure states |

**Chaos is not in this book.** Section 15.7 states it as a conjecture and an open problem. The disorder-chaos theorem that Phase 4 needs for its sampling lower bound must come from later papers.

**Chapter 11, *The SK Model Without External Field*: medium priority, after the sphere and Hopfield.** For β < 1 and h = 0 it gives sharp bounds for the partition function and the Aizenman–Lebowitz–Ruelle central limit theorem for log Z (Theorem 11.4.1), whose fluctuations are of order 1. It needs only the start of Volume I. Section 11.7, on β = 1, is mostly open problems.

## Phase 3: post-2011 rigorous spin-glass theory

Start with the Hamilton–Jacobi track (3a), because its book is self-contained and its infrastructure pays off in Phase 5. Then build Parisi-measure analysis (3b), which unlocks the 2026 verification targets. Tiers as in the summary.

**Status (23 Dec).** Three targets are done: SK is replica symmetric exactly up to the AT line, the Parisi measure of mixed p-spin models is unique, and the first-order condition characterizes it. LML also has first facts about its support. Every point of the support solves a fixed-point equation, 0 belongs to the support without a field, and the support stays away from 1. The entry points for the rest are in place: Curie–Weiss for 3a and the high-temperature TAP equation for 3c. Since 31 December LML also has the enriched free energy on ℝᴺ of the 3a literature, with finitely many levels (step 68). Before 3a, move from LML’s Gaussian integration by parts (e^(c‖y‖₁) growth) to TauCeti’s version.

**TauCeti (9 Dec).** Hopf–Lax, Legendre transforms, super-differentials and parabolic PDE/heat-kernel results exist in TauCeti, which serves 3a and the PDE side of 3b. LML now has its own Legendre–Fenchel library in locally convex spaces (Fenchel–Young, Fenchel–Moreau, convex envelopes; 14 Dec). Hopf–Lax and the viscosity comparison principle are still missing: build them in LML and offer them upstream.

**Panchenko complete (17 Dec).** The Parisi formula, its differentiability in each coefficient, generic models (convergence of the overlap law without perturbation) and universality in the disorder are formalized. Phase 3 now starts from a proved formula. The extension to general order parameters is done (23 Dec). So is the first-order condition for the minimizer. The next pieces are the ground-state formula (3b) and the Hamilton–Jacobi formulation (3a).

**3a. Hamilton–Jacobi approach** (Tier A/B, effort L)

- Domínguez & Mourrat, *Statistical mechanics of mean-field disordered systems: a Hamilton–Jacobi approach* (EMS Press; arXiv 2311.08976). The book is self-contained and needs no prior PDE knowledge. Its order suits formalization: Curie–Weiss, viscosity solutions, rank-one matrix inference, then spin glasses.
- Mourrat, *Parisi's formula is a Hamilton–Jacobi equation in Wasserstein space* (2019), and Chen & Xia on well-posedness. Here Phase 1's Parisi formula becomes a PDE statement.
- Later: vector spin glasses and Chen–Mourrat simultaneous RSB (2024 preprint).

**3b. Structure of the Parisi measure** (Tier B, effort XL; needs the Parisi PDE)

| Target | Reference | Notes |
| --- | --- | --- |
| Uniqueness of the Parisi minimizer | Auffinger & Chen, CMP 2015 | **Done 23 Dec**, for mixed p-spin models, without the Parisi PDE or stochastic control. The minimizer is unique exactly when some coefficient of order p ≥ 2 is positive |
| Ground-state Parisi formula | Auffinger & Chen, AoP 2017 | Zero-temperature limit; links to Phase 4's optimization |
| Infinitely many RSB steps at zero temperature | Auffinger, Chen & Zeng, CPAM 2020 | Refereed; good first deep target |
| FRSB just past β = 1 | Zhou 2025 (arXiv 2504.00269) | Preprint |
| **Verification:** full FRSB for all β > 1 | Lopatto 2026 (arXiv 2607.11756) | Unrefereed; acknowledges LLM help with arguments and drafting |
| **Verification:** replica symmetry up to the AT line | Lopatto 2026 (arXiv 2604.11921) | **Theorem proved 22 Dec** (M12), for all real h, by a different proof. Lopatto’s own argument, through the Parisi measure, is still unchecked |
| Verification: the SK Parisi measure in a field has an interval as its support | 2026 preprint (arXiv 2610.00127) | Added 23 Dec; not yet read in full. Every positive temperature and field. It builds on uniqueness and on the converse of the AT line |
| **Verification:** FRSB at zero temperature | H.-B. Chen 2026 (arXiv 2607.18032) | Unrefereed; proofs stated to be AI-generated |
| Verification: limiting free energy of the Hopfield model | Ali, Boursier, H.-B. Chen, Ho, Issa & Mourrat 2026 (arXiv 2611.03306) | Unrefereed. **Corollary 1.5 proved 30 Dec** (step 65), by a partly different proof; details in Phase 5b |

**Next in 3b.** The first-order condition is proved (`ParisiMeasureOptimality.lean`), without the Parisi PDE: a law is the Parisi measure exactly when its support consists of minimum points of its potential, the condition of Auffinger–Chen and [Jagannath–Tobasco](https://arxiv.org/abs/1504.02731). Two targets are now in reach. One is the ground-state formula of Auffinger–Chen. The other is the October 2026 preprint on the support in a field, which starts from such conditions. The FRSB targets further down also need regularity of the Parisi PDE.

**3c. TAP free energy** (Tier A/B, effort L)

- Chen, Panchenko & Subag, generalized TAP free energy for Ising mixed p-spin models (CPAM), building on Phase 1.
- Subag, *Free energy landscapes in spherical spin glasses*: the spherical TAP representation; pairs with the Shcherbina–Tirozzi and spherical perceptron work.
- Defer complexity (Kac–Rice) counts of critical points: they need random-matrix infrastructure (see Infrastructure).

**3d. Spin glasses on a lattice** (two verification targets, effort M and M–L; needs nothing else from Phase 3)

**The result.** Okuyama and Ohzeki ([arXiv 2612.40486](https://arxiv.org/abs/2612.40486), 24 December 2026, unrefereed, derivations made with a language model) take ±1 spins on {1, …, L}^d without a field, and independent centred Gaussian couplings of variance |x−y|^(−α). For d < α < 2d they show that E⟨Q²⟩ tends to 1 as β → ∞, uniformly in L, where Q is the overlap of two replicas. The spin-glass models now in LML are all mean-field.

**Its main lemma concerns any finite Gibbs measure.** Add a Gaussian field h·u(σ) with ‖u‖ ≤ 1 and variance V per coordinate. Then the mean negative part of u(σ¹)·u(σ²) is at most (8/√3)(log log V / log V)^(1/8), for every dimension and every reference measure. Panchenko suggested in [2007](https://arxiv.org/abs/0708.2453) that such a linear perturbation might suffice. LML’s `PositivityPrinciple.lean` uses perturbations of every order and gives no rate. It cannot replace the lemma, because the sum over scales needs a rate.

**Check of 26 December.** Both proofs were derived again from the source, with all constants, and no error or gap was found. Lemma 3 and Lemmas 5–8 also held in 120 random numerical examples with 2 to 5 configurations. Lemma 4 was checked only by hand, because it says something only for very large V. Three remarks:

- The proof never uses α > d. That condition only keeps the energy per spin bounded, so the Lean theorem should assume 0 < α < 2d.
- The result is qualitative. With the paper’s constants, d = 1 and α = 3/2 need log β of order 10^57.
- The theorem gives order at low temperature only. A phase transition also needs the absence of order at high temperature, which is a separate result.

**Plan**

1. **The smoothed Gibbs measure (S).** For h = w + z, average over z. This gives a law p, a reversible kernel K, and the error b = u − Ku. Prove ∇p = p·b, and that E Σ p‖b‖² increases with the variance of w. In `ForMathlib/Probability/Gibbs/Gaussian/`.
2. **Lemmas 7 and 8 (S–M), the heart of the proof.** Use two shortcuts. The Gibbs variational principle in LML (`integral_sub_integral_llr_le_log_integral_exp`) replaces the change of measure. The Gaussian log-Sobolev inequality in Tau Ceti (`logSobolevInequality_multivariateGaussian_smul_one`), applied to √p, bounds both entropy increments, so the paper’s entropy derivative (equation 2H′ = M) is not needed. It asks for a smooth function, so prove first that p is smooth in w.
3. **Lemmas 3–6 and the main lemma (S).** The spectral theorem is not needed. The differences of the sequence ⟨u, Kʲu⟩ have alternating signs, because K and I − K are positive. Summation by parts then gives both spectral bounds. State the lemma for a random Hamiltonian independent of h, as in `PositivityPrinciple.lean`.
4. **The lattice theorem (S–M).** In a new folder `SpinGlasses/LongRange/`: for every ε > 0 there is a β₀ such that E⟨Q²⟩ ≥ 1 − ε for all β ≥ β₀ and all L ≥ 1. Use Tau Ceti’s pair couplings on `Fin d → ℤ`. The distance must be Euclidean, and the default norm on that type is the maximum norm.

**When.** After the optimal errors of the GLM (step 8); the perceptron formula with a teacher (step 20) is done. Stages 1–3 depend on neither, so they can fill a gap earlier, and they are useful even without stage 4. If a stage fails, record the gap in the blueprint and write to the authors.

**Second target: the Edwards–Anderson model in large dimension** (steps 66–70). Marinari, Mourrat and Parisi ([arXiv 2612.39737](https://arxiv.org/abs/2612.39737), 23 December 2026, unrefereed) take ±1 spins on the vertices of a finite vertex-transitive graph of degree z. The couplings are independent Gaussians of variance 1/z on the edges, and there is no field. Three bounds for the distance to the SK free energy with the same number of spins, all for every β ≥ 0:

- (3/2 + 6β²)√(log D / D) on the torus of dimension D ≥ 3 and side L ≥ 3, uniformly in L, and on every D-th Cartesian power of a vertex-transitive graph, such as the hypercube.
- (3/2 + 4β²) z^(−1/5) on every vertex-transitive graph.
- (3/2 + 4β²) n^(−1/5) for the bipartite SK model with n spins on each side. This is a Boltzmann machine with ±1 units, equal layers and no biases, so it is a case of step 30 with a rate, but it says nothing about step 36.

**How it relates to the first target.** Okuyama and Ohzeki prove order and say nothing about the free energy. This paper is about the free energy and says nothing about order in a fixed dimension. The constants are large: at β = 1 the first bound falls below 0.1 only near D = 60,000. With LML’s constant this is about 53,000. Aronow and Lopatto proved the convergence earlier in 2026, with a field and for ground states but without a rate; we have not read that paper.

**The idea of the proof.** Interpolate between the lattice model and SK. The derivative in the interpolation parameter is (β²/4N) tr((K − Π)V). Here K is the transition matrix of the random walk on the graph, Π is the projection on constant vectors, and V is the covariance matrix of the site overlaps σᵢ¹σᵢ². A small auxiliary Gaussian field of size κ changes the free energy by at most 3κ/2. It makes V at most (5/(2κδ²)) Id + E, where E is positive semidefinite with diagonal entries at most 13δ. Most eigenvalues of K are small, so the trace is small.

**How LML proves it (30 and 31 December).** The paper uses a parabolic equation on ℝᴺ and stochastic calculus. LML uses n Gaussian levels with the weights j/n, and lets n grow at the end.

1. **Brascamp–Lieb with the inverse Hessian,** in every finite dimension and stated without an inverse matrix (`LogConcave/BrascampLieb.lean`).
2. **The recursion for coupled spins.** Its Hessian lies between the weight times the covariance of the spins and that covariance (`Gibbs/TiltedChainHessian.lean`).
3. **The response bound,** from an inequality of Cramér–Rao type for Gaussian steps (`Gaussian/Tilted/TiltedChainResponse.lean`).
4. **Removing the condition.** Given one sampled configuration the law is log-concave. Invariance under spin flips shows that the condition changes nothing (`Gibbs/SampledConfiguration.lean`).

**What is more general than in the paper.** Any symmetric matrix of variances with rows of sum 1 and a transitive group of symmetries; tori with different sides; the constant 1 in place of 3/2. The authors’ own Lean proof was checked on 30 December and passes, but LML does not use its code.

**What comes next.** Step 75: power-law couplings with α ≤ d behave like SK, now with a rate; the limit itself is known since December 2026. The first target of this phase covers d < α < 2d, so together they cover every α < 2d. Step 76: the overlap itself. *Smaller open results (M14/M12 plan, repository copy):* the overlap of the bonds is not chaotic when the couplings are perturbed (Chatterjee; Arguin and Hanson), and the Ghirlanda–Guerra identities for couplings that are not Gaussian. *Not in reach:* order in a fixed dimension with nearest-neighbour couplings.

## Phase 4: algorithms and hardness

Approximate message passing (AMP) now has joint state evolution across iterations, and a version for rectangular matrices. It is reused by Montanari’s algorithm, by sampling, by the Ising-perceptron proofs and by Bayes-optimal learning. Overlap-gap hardness comes second and depends on Phase 1.

**Status (26 Dec).** AMP is proved for the spiked Gaussian matrix at any finite set of times, with memory, side information, blocks and matrix-valued iterates, and for the spiked rectangular matrix, now also with matrix iterates. Denoisers only need to be Lipschitz, tests may grow quadratically, and the parameters of the denoisers may be tuned from the run itself. State evolution also holds for compressed sensing and the lasso iteration, at several times. The signal is still bounded, except for compressed sensing with smooth denoisers, where a finite second moment is enough. The risk of the lasso is proved when few coordinates are selected (25 Dec). The rest of the phase has not started. For Montanari’s algorithm, state full replica symmetry breaking as a hypothesis.

**TauCeti (9 Dec).** AMP is not in TauCeti. Its singular-covariance Gaussian tools help with the Gaussian conditioning step, and its Tweedie and denoising results help 4.5 stochastic localization.

1. **AMP and state evolution (Tier A).** Done 22–23 Dec, by adaptive Gaussian conditioning. Its Onsager correction term is the reaction term of the TAP equations (Phase 3c; history in Phase 9). Extensions:
   - **Joint law across iterations.** Done 23 Dec, at any finite set of times.
   - **Rectangular matrices.** Done 23 Dec, by a symmetric embedding (`AMPRectangular.lean`). Needed for GLMs and regression.
   - **Denoisers that depend on the whole history.** Done 23 Dec (`AMPParameters.lean`, `AMPStateEvolution.lean`). Montanari’s incremental AMP needs them.
   - **Lipschitz denoisers: done 23 Dec. Unbounded signals (S–M).** Done 25 Dec for compressed sensing with smooth denoisers at one time. Left: Lipschitz denoisers, several times, and the spiked models. Soft thresholding and linear denoisers are unbounded, and so are Gaussian signals.
2. **Montanari's algorithm for the SK ground state** (SIAM J. Comput. / FOCS 2019) and El Alaoui, Montanari & Sellke for mixed p-spin (AoP 2021). Tier A, effort L. The full-RSB assumption is still open for SK, so state it as an explicit hypothesis: the theorem then reads "no overlap gap implies a (1 − ε)-optimal algorithm".
3. **Overlap gap property, basic form** (Gamarnik; Gamarnik–Sudan). Tier A, effort M. A good first hardness proof.
4. **Branching overlap gap and Lipschitz hardness** (Huang & Sellke, FOCS 2022). Tier A, effort XL. It needs the extended Parisi variational formula (Phase 1) and the ultrametric tree.
5. **Sampling by algorithmic stochastic localization** (El Alaoui, Montanari & Sellke) for β < 1/2, and the matching "stable algorithms fail for β > 1" result from disorder chaos. Tier B: stochastic localization needs stochastic calculus. A discrete-time version may avoid this.

One caution: the sampling and optimization results interact with the 2026 preprints in Phase 3. Formalize statements with the structural assumption as a hypothesis, so they stay correct whatever happens to those preprints.

## Phase 5: neural-network models

The highest-value target here is the adaptive interpolation proof for generalized linear models (Barbier et al., PNAS 2019): it is a direct extension of the Guerra interpolation already in the blueprint (Talagrand §1.3), and it covers the teacher–student perceptron. Perceptron capacity follows from the Talagrand perceptron and Shcherbina–Tirozzi chapters, and Hopfield from Volume I chapter 4.

**Status (23 Dec).** The Ising perceptron formula is done, with random activations and hard constraints, and so are the Hopfield free energy (at small load on 23 Dec, everywhere on 30 Dec) and the capacities of dense associative memories. **The GLM replica formula** was proved on 1 January 2027 (steps 4–7). Its parts in LML:

- **Adaptive interpolation: done.** It is stated for any free energy and any rule for the slopes, and solves no differential equation (`AdaptivePath.lean`, `AdaptivePathPerturbation.lean`). It gave the spiked Wishart formula and the Shcherbina–Tirozzi formula at every load below 2.
- **The scalar channels: done.** I-MMSE for the prior, and a monotone, convex free entropy for the output channel (`OutputChannel.lean`).
- **Overlap concentration: done,** also when the observations depend on a random design.
- **The formula: done 1 January 2027** (`GeneralizedLinearModelLimit.lean`), with the interpolating model, the variance of log Z and the two end points. **Left:** the errors for every channel, and other designs (to-do steps 83 and 80). The channels and priors of applications were added the same evening (step 79), and the optimal errors for regular channels (step 8).

**TauCeti (9 Dec).** TauCeti's concentration results serve the perceptron proofs, and its singular-covariance Gaussian IBP may clear the growth restriction that blocks GLMs and the Hopfield free energy (M10).

| Target | Reference | Tier | Effort | Builds on |
| --- | --- | --- | --- | --- |
| Replica formula and optimal errors for GLMs | Barbier, Krzakala, Macris, Miolane & Zdeborová, PNAS 2019 | A | L | Talagrand §1.3 smart path; Phase 4 AMP for the algorithmic half |
| Hopfield replica-symmetric solution | Talagrand, PTRF 1998; Vol I ch. 4; Bovier–Gayrard | A | L | Done 23 Dec at small load, with error K/N; the larger region is left (Phase 2) |
| Ising-perceptron capacity lower bound | Ding & Sun (STOC 2019; PTRF 2025) | A, conditional | XL | Phase 4 AMP; second moment method |
| Ising-perceptron capacity upper bound | Huang 2024 (arXiv 2404.18902) | A, conditional | XL | Bound 0.8331 done 23 Dec by M14’s formula, without his condition. The exact value would need his toolkit |
| The numerical conditions both bounds assume | 2026 preprint (arXiv 2607.11010) | A, computer-assisted | M | Enclosures for Gaussian averages, in LML since 23 Dec |
| Gardner formula for Ising perceptrons at small density | Bolthausen, Nakajima, Sun & Xu, COLT 2022 | A | L | Done 23 Dec for half-spaces, by M14’s formula instead of AMP |
| Symmetric binary perceptron overlap gap | Gamarnik, Kızıldağ, Perkins & Xu, FOCS 2022 | A | L | Phase 4 OGP |
| Bayes-optimal extensive-width network | Maillard, Troiani, Martin, Krzakala & Zdeborová, NeurIPS 2024 | B | XL | Free probability and rank-extensive matrix denoising |

**Where the capacity stands.** Ding–Sun and Huang prove the Krauth–Mézard value under numerical conditions. A July 2026 preprint verifies those conditions by interval arithmetic, and calls itself a proof claim that has not been reproduced. LML proves the upper bound 0.8331, checked by Lean’s kernel, by evaluating a known variational bound (Fu and Sohn) at one path. Stojnic obtains 0.8330786 from a related comparison method, under assumptions and by numerical evaluation. The lower bound in Lean is open: either Ding–Sun’s second moment, or replica symmetry for the half-space up to that density. A necessary condition for the second passed a numerical test on 23 December, but nobody has an argument for the proof.

**Learning-theory side** (Tier A, effort S–M). Status on 16 Dec: neither LML nor Mathlib has Rademacher complexity, contraction or McDiarmid. TauCeti has empirical Rademacher complexity with the (signed) contraction lemma, Massart’s lemma, McDiarmid, Talagrand's convex-distance inequality for bounded coordinates, and PAC-Bayes bounds; LML has the convex-distance inequality for finite alphabets. Update of 23 December: symmetrization and the Rademacher generalization bound are in LML, for countable classes. The list as of 16 December, all fitting blueprint ch. 4 (concentration): import TauCeti’s Rademacher and McDiarmid files; port from Atlas, or prove, symmetrization for suprema and the standard generalization bound (risk ≤ empirical risk + 2·Rademacher complexity + a McDiarmid term); add the absolute-value Ledoux–Talagrand form if a later chapter needs it; Bousquet’s inequality for finite classes is now in TauCeti (see the infrastructure table).

**5b. Hopfield networks and dense associative memories**

This literature has three layers: a rigorous base (Talagrand Vol I ch. 4; Demircigil et al.), sharp capacity thresholds that reduce to the random energy model (Lucibello–Mézard), and the full free energy of the Hopfield model, claimed in two preprints of autumn 2026. The REM library from Phase 7.1 unlocks the middle layer. Until 2026, even convergence of the Hopfield free energy was not known.

**Status (23 Dec).** The first three rows below are done (`SpinGlasses/AssociativeMemory/`). LML has the polynomial capacity with explicit constants, the exponential capacity of Demircigil et al. for a fraction of wrong signs, and the Lucibello–Mézard threshold for one pattern in closed form. It also has a sufficient condition for retrieving all patterns at once, and the proof that one update is a row of attention and lowers the energy. The formalization found that an inequality in the published proof of the exponential capacity fails near the threshold, and repaired the proof.

**The full free energy (30 December).** LML has the limit at every temperature and load, for *Gaussian patterns* (step 57) and for *random signs* (step 65). [Camilli, Contucci and Mingione](https://arxiv.org/abs/2610.32618) announced the Gaussian case in October, with another formula and with replica symmetry breaking in the whole phase below T = 1 + √α; LML has now proved that no constant path is a minimizer there (step 63). [Ali et al.](https://arxiv.org/abs/2611.03306) (November, unrefereed) proved the case of random signs. LML confirms their Corollary 1.5, the reduction to Gaussian patterns with one uniform field. *What is new in LML, as far as we know:* one pattern of signs is enough, the entries may be unbounded, and the two limits differ for every β > 1 at small load. *What is open:* they expect that a pattern is retrieved exactly where the two limits differ. Step 72 has a proof on paper of the main part. The blueprint cites both papers.

| Target | Reference | Tier | Effort | Builds on |
| --- | --- | --- | --- | --- |
| Polynomial capacity of order N^(p−1) for Krotov–Hopfield networks | Demircigil, Heusel, Löwe, Upgang & Vermet (J. Stat. Phys. 2017) | A | S | Exponential Chebyshev bounds; ch. 4 concentration |
| Exponential storage capacity with near-classical basins of attraction | Same paper | A | S–M | Same |
| Typical-pattern retrieval threshold α₁ via an auxiliary REM | Lucibello & Mézard (PRL 2024) | A/C: the reduction to the REM looks provable | M | Phase 7.1 REM |
| Lower bounds on the all-pattern threshold αc (needs control of exponentially rare events) | Same paper | C | L | Phase 7.1 plus large deviations |
| Exponential capacity for binary and hidden-manifold patterns | Achilli, Ambrogioni, Lucibello, Mézard & Ventura (ICLR 2025 workshop) | C | — | Steps 89 to 95: a proof for noisy cues through the GLM formula |
| TAP and belief propagation for Hopfield; one TAP system serves every retrieved pattern | Mézard (PRE 2017) | C | — | A worked example for Phases 3c, 4 and 7.7 |
| Storage versus learning transition with random-feature patterns | Negri, Lauditi, Perugini, Lucibello & Malatesta (PRL 2023); Kalaj et al. (2024) | C | — | Ch. 19 random features; hidden-manifold model |
| Diffusion models as modern Hopfield networks above capacity | Ambrogioni (Entropy 2024); Pham, Raya, Negri, Zaki, Ambrogioni & Krotov (2025) | C, except the log-sum-exp energy identity (A, S) | — | Phase 7 |
| **Verification:** limit of the Hopfield free energy at every temperature and load | Ali, Boursier, H.-B. Chen, Ho, Issa & Mourrat (Nov 2026 preprint, unrefereed) | A | XL | **Done 30 Dec** (steps 57 and 65): Corollary 1.5, in L¹ and almost surely. Proposition 1.6 was added on 2 Jan (step 71). Not in Lean: their formula (1.7) with two parameters |

**One ladder from Hopfield to attention.** Classical Hopfield (Phase 1c) → Demircigil's rigorous exponential capacity → Lucibello–Mézard thresholds via the REM → modern Hopfield networks as attention (Phase 8c) → diffusion models as Hopfield networks above capacity (Phase 7). Formalizing the first three rungs gives a rigorous chain from Talagrand's chapter 4 to a transformer-relevant statement.

**5c. Krzakala–Zdeborová notes as the spine for Phases 4–5**

One blueprint chapter formalizes Krzakala & Zdeborová’s lecture notes, *Statistical Physics Methods in Optimization and Machine Learning*. As of 23 December, 255 of 257 statements for chapters 1–9 are formalized; the two open ones are in chapter 1 (the binary-entropy definition and a Gibbs-inequality lemma).

- **Chapters 1–3:** Curie–Weiss with the Gärtner–Ellis theorem and Laplace’s method; the random field Ising model, whose replica-symmetric free entropy is proved exact by Guerra interpolation; and the semicircle and Marchenko–Pastur laws, the latter also almost surely.
- **Chapters 4–6:** belief propagation, the Bethe free entropy with its stationary points and zero-temperature limit, Potts models and the configuration model.
- **Chapters 7–9:** the scalar Gaussian channel and I-MMSE; the spike-Wigner model, with its free-entropy limit, phase transition and overlap limit; and AMP state evolution, also for the Bayes-optimal denoiser.
- **Chapters 10–18:** mapped on 23 December, with their rigorous parts formalized (44 statements). Done for this roadmap: the REM free energy and condensation (chapter 15, M5), the ridge regression fixed point (chapters 12 and 18) and the Gauss–Bernoulli denoiser (chapter 16). Joint and rectangular state evolution (chapter 12, M7) are done too. Still open: message passing for correlated covariates (chapter 18).

These notes now play the role for Phases 4–5 that Panchenko’s book played for Phase 1. For each chapter, formalize the rigorous statements and record replica predictions as Prop-valued conjectures.

**5d. Restricted Boltzmann machines**

*Added 27 December 2026.* Summing out the hidden units of an RBM gives the visible units σ the weight ∏ₐ exp f(wₐ·σ/√N), where wₐ holds the couplings of hidden unit a and f(x) = log 𝔼ₕ exp(βxh). So the unit types decide the model: Gaussian hidden units give the Hopfield model, and ±1 hidden units give the Ising perceptron with f = log cosh. The hidden units play the part of the patterns.

**What LML has (29 December).** For ±1 visible units and random weights, step 30 is done. The free energy has a limit for every law of the hidden units with a finite Gaussian moment, also with random biases on bounded hidden units. For ±1 units without bias the annealed phase is exactly αβ⁴ ≤ 1. Beyond it no constant path is optimal, so replica symmetry fails, and the minimizer is unique. The two layers can be exchanged. For Gaussian hidden units, which give the Hopfield model, step 57 gives the limit at every load, for every strength of the couplings. Since 30 December a uniform bias on the visible units is covered as well (step 74), and for two layers of signs the overlaps vanish exactly if αβ⁴ ≤ 1 (step 58).

**When replica symmetry holds.** For hidden units h in an interval of length 2ℓ, a constant path is optimal if αβ⁴ℓ⁴ ≤ 1. For bounded symmetric h with the GHS property the exact condition is αβ⁴m² ≤ 1, with m = 𝔼\[h² exp(β²h²/2)\] / 𝔼\[exp(β²h²/2)\]. This is the line that Barra et al. (2018) predict by the replica method. Both are proved in Lean, with ±1, uniform, equally spaced and three-valued units as examples. Without the GHS property the condition can fail: LML’s counterexample to the AT condition is a hidden unit that is almost always 0. Item I of the [M14/M12 plan](https://claude.ai/artifact/KVKLgjgjr8H4BunNq4KVNK) has the proofs.

| Result | Reference | Tier | Effort | Status, or what it builds on |
| --- | --- | --- | --- | --- |
| Free energy with random weights and a bias on one layer | Fu & Sohn 2026 (hexagon:2610.00154), Corollary 1.3; M14 | A | S | Done 29 Dec (step 30) |
| The annealed phase | [Barra, Genovese & Guerra 2011](https://arxiv.org/abs/1012.1261), Theorem 3 | A | S | Done 27 Dec (step 30), with the converse |
| Biases on both layers; deep machines; any bounded units | [Boursier & Mourrat 2026](https://arxiv.org/abs/2610.18350); [Boursier et al. 2026](https://arxiv.org/abs/2610.18744); without biases [Chen, Issa & Mourrat 2026](https://arxiv.org/abs/2606.16636) | A, unrefereed | XL | Step 74 (S) for a uniform bias on ±1 visible units; step 36 for the rest |
| Deep machines on the Nishimori line | [Alberici et al. 2021](https://arxiv.org/abs/2012.13987), Theorem 1 | A | M | Adaptive interpolation, as in the spiked Wishart model |
| Retrieval and spin-glass phases for general units and weights | [Barra et al. 2017](https://arxiv.org/abs/1612.03132), [2018](https://arxiv.org/abs/1702.05882) | C | — | Replica-symmetric calculation |
| Compositional phase with sparse weights | [Tubiana & Monasson 2017](https://arxiv.org/abs/1611.06759) | C | — | Replica calculation |
| Likelihood, message passing and gradient descent with few hidden units | [Xu, Krzakala & Zdeborová 2025](https://arxiv.org/abs/2505.18046) | A; state evolution only sketched | M | Step 34 |
| Learning as a cascade of phase transitions | [Bachtis et al. 2024](https://arxiv.org/abs/2405.14689) | C | — | — |
| Learning ferromagnetic machines; hardness in general | [Bresler et al. 2018](https://arxiv.org/abs/1805.10262); [Goel, Klivans & Koehler 2020](https://arxiv.org/abs/2007.12815) | A, hardness conditional | S–M | Step 35 |
| Mixing of the layerwise Gibbs sampler | Tosh 2016; [Kwon et al. 2024](https://arxiv.org/abs/2410.08423); [Feng, Guo & Yang 2026](https://arxiv.org/abs/2604.00963) | A | S for small weights | One-step contraction if ‖W‖₁‖Wᵀ‖₁ < 4 for 0/1 units (Tosh, quoted from Feng et al.) |
| Universal approximation: 2^(n−1) − 1 hidden units suffice for n visible units | [Montúfar & Ay 2010](https://arxiv.org/abs/1005.1593) | A | S–M | Add one hidden unit at a time |

**Open questions**

- **Replica symmetry with biases or asymmetric units.** For a bias on the hidden units, αβ⁴ ≤ 1 is sufficient but not known to be necessary. For biases on both layers no exact region is known to us. [Genovese](https://arxiv.org/abs/2005.09424) conjectures a min–max formula in the replica-symmetric phase of deep machines.
- **Learning.** For more than one hidden unit it is not proved that the stationary points are global. A number of hidden units proportional to the visible ones is not covered by the theorem.
- **Retrieval with ±1 hidden units.** The phase diagram is a replica calculation. A proof at small load, as Talagrand’s for the Hopfield model, looks possible.
- **Sampling with random weights.** We found no mixing theorem for the Gibbs sampler up to αβ⁴ = 1.
- **Size for universal approximation.** The best general lower bound only counts parameters, 2^n/(n + 1) − 1 units. It is a factor of order log n below the best upper bound ([Montúfar’s review](https://arxiv.org/abs/1806.07066)).

**5e. Two-layer networks**

*Added 27 December 2026.* Several neurons share an input, and a second layer combines them. The results depend on the width K compared with the input dimension N. For a fixed K the network is a perceptron with a matrix-valued overlap. For K proportional to N the number of weights is of order N², and matrix models replace the perceptron. For K → ∞ at fixed N the neurons are particles (Phase 8b), or the network is a kernel method (chapter 12).

**What LML already has.** Lazy training and the tangent kernel; the network as an average over its neurons; propagation of chaos for Lipschitz interactions; the first gradient step on a multi-index target; state evolution with matrix iterates; and the margin of a Hebbian committee machine.

| Result | Reference | Tier | Effort | Status, or what it builds on |
| --- | --- | --- | --- | --- |
| Optimal learning of a committee machine, fixed K | [Aubin et al. 2018](https://arxiv.org/abs/1806.05451), Theorem 3.1; [Barbier 2020](https://arxiv.org/abs/1904.02808) | A, under an assumption | M–L | Step 33 |
| Storage capacity: counting bounds | Mitchison & Durbin 1989 | A | S | Step 31 |
| Storage capacity of trees: sharper upper bounds | [Stojnic 2023](https://arxiv.org/abs/2312.08244), [lifted](https://arxiv.org/abs/2312.08257) | A, evaluated numerically | M | Gaussian comparison, in LML |
| Capacity of wide trees with ReLU and other units | [Baldassi, Malatesta & Zecchina 2019](https://arxiv.org/abs/1907.07578); [Stojnic 2024](https://arxiv.org/abs/2402.05719) | C for the first | — | — |
| Quadratic units, K proportional to N: optimal error from order N² samples | [Maillard et al. 2024](https://arxiv.org/abs/2408.03733); proof by [Xu et al. 2025](https://arxiv.org/abs/2503.14121), Theorem 2.10 | A | XL | The GLM formula, plus denoising of matrices of extensive rank |
| Quadratic units: training loss, gradient flow, SGD | [Erba et al. 2025](https://arxiv.org/abs/2505.17958); [Martin, Biroli & Bach 2026](https://arxiv.org/abs/2601.10483); [Ben Arous et al. 2025](https://arxiv.org/abs/2508.03688) | A | L | Steps 19 and 32 |
| General units, K proportional to N | [Barbier et al. 2025](https://arxiv.org/abs/2505.24849) | C | — | Effective theory |
| Landscape: no bad local minima for wide quadratic networks, bad ones for narrow ReLU networks | [Soltanolkotabi, Javanmard & Lee 2018](https://arxiv.org/abs/1707.04926); [Du & Lee 2018](https://arxiv.org/abs/1803.01206); [Safran & Shamir 2018](https://arxiv.org/abs/1712.08968) | A; the last with computer assistance | S–M | Step 32 |
| Online SGD at finite width | [Goldt et al. 2019](https://arxiv.org/abs/1906.08632); [Veiga et al. 2022](https://arxiv.org/abs/2202.00293) | A | M | Step 37 |
| Learning a low-dimensional target: leap and generative exponents | [Abbe et al. 2023](https://arxiv.org/abs/2302.11055); [Damian et al. 2025](https://arxiv.org/abs/2506.05500); [Zhang et al. 2026](https://arxiv.org/abs/2511.15120); [survey](https://arxiv.org/abs/2504.05426) | A | L | Phase 4; the first gradient step is in LML |
| Mean-field limit and global convergence | Phase 8b; [Mei et al. 2019](https://arxiv.org/abs/1902.06015); [Bach & Chizat 2021](https://arxiv.org/abs/2110.08084) | A | S, then L | Step 10 |
| Mean-field Langevin dynamics converges exponentially | [Chizat 2022](https://arxiv.org/abs/2202.01009); [Nitanda, Wu & Suzuki 2022](https://arxiv.org/abs/2201.10469); [Suzuki, Wu & Nitanda 2023](https://arxiv.org/abs/2306.07221) | B | L | Log-Sobolev inequalities and a Fokker–Planck equation |
| Feature learning first, overfitting later | [Montanari & Urbani 2025](https://arxiv.org/abs/2502.21269) | C | — | Dynamical mean-field theory |
| Gradient methods fail on some small networks | [Goel et al. 2020](https://arxiv.org/abs/2006.12011) | A | M | A family of nearly orthogonal networks |

**Open questions**

- **Committee machines without the assumption.** Aubin et al. call Assumption 1 unproved. We found no paper that says it is removed.
- **The exact storage capacity** for two or more neurons. The replica values are predictions, and the proofs give upper bounds.
- **General units at extensive width.** The optimal error is proved for quadratic units only.
- **How fast training converges.** Noiseless mean-field training has global convergence only if it converges at all, and no general rate is known.
- **The leap conjecture.** Abbe et al. conjecture that online SGD needs about N^max(leap − 1, 1) steps. They prove it for special targets with layerwise training.
- **Training for a long time on proportional data** has no rigorous limit that covers both feature learning and overfitting (step 16).

## Phase 6: scaling laws, DMFT and transformers

Most of this literature is Tier C, so the plan is to formalize the rigorous anchors and state the rest as definitions and conjectures. Paquette et al. and the dimension-free deterministic equivalents of Misiakiewicz and coauthors are the main Tier A targets; a deep-linear-network theorem can settle a live 2026 disagreement. This phase depends only on the existing ML chapters, not on Phases 1–5, so it can start any time.

**Status (23 Dec).** The first anchor is in. LML proves the deterministic equivalent of a sample covariance resolvent, for independent samples with general covariance, and its derivative, with explicit error bounds. It also has the ridge and random-features equations with their limits, and the optimal exponents of a bias–variance rate. The orders of the deterministic bias and variance under power-law spectra followed on 24 December, and the equivalents with two resolvents for a general covariance. The dimension-free equivalents below are stronger and still open.

**TauCeti (9 Dec).** LML now proves Wigner’s semicircle law and Marchenko–Pastur universality itself (16 Dec): entries need only bounded fourth moments, not a common law, with L¹ error of order N^(−1/2). Stieltjes inversion, a cavity estimate for resolvents and a Wishart log-determinant are also in. The next random-matrix step is deterministic equivalents for structured covariances, in the dimension-free form of D1 below; TauCeti’s free probability and Dyson Brownian motion remain available.

**Rigorous anchors (Tier A)**

1. **Compute-optimal phase diagram for power-law random features** (Paquette, Paquette, Xiao & Pennington, NeurIPS 2024). The scaling exponents come with mathematical proof. Builds on ch. 19 (random-feature regression). Effort L.
2. **Depth and training-time scaling in deep linear networks** (Watanabe, Karakida & Teramae, 2026 preprint). It argues that a 2025 Bordelon–Pehlevan prediction extended a two-layer result to all depths without proof. Builds on the deep-linear modules in ch. 20, which are free of sorries since 24 December. The law is proved for balanced weights (24 December, step 15). The two papers take the limits in a different order, so this does not refute the earlier one. The law for all bounded initial weights would, together with a description of the infinite-width limit (step 21, effort L).
3. **Effective dynamics of SGD in high dimension** (Ben Arous, Gheissari & Jagannath, NeurIPS 2022). Rigorous limit theorems for summary statistics; stochastic-approximation tools. Effort L.
4. **Mean-field limit of two-layer networks** (Mei, Montanari & Nguyen, PNAS 2018). Extends ch. 18. Effort L; needs Wasserstein-space PDE (shared with Phase 3a).
5. **In-context learning by linear attention** (Lu, Letey, Zavatone-Veth, Maiti & Pehlevan, PNAS 2025). Sharp asymptotics; check which statements are proved before starting. Its 2026 extensions to nonlinear teachers and to classification are listed below the Misiakiewicz items. Effort L; needs random-matrix tools.

**Bordelon–Pehlevan programme (mostly Tier C)**

- *Self-consistent dynamical field theory* (J. Stat. Mech. 2023): formalize the definitions (kernel order parameters, the limiting stochastic process) and the deep-linear special case, where the kernels satisfy algebraic matrix equations. The field-theory derivation itself is not a proof; Phase 8d gives a rigorous discrete-time route to parts of it.
- *A dynamical model of neural scaling laws* (ICML 2024) and *How feature learning can improve neural scaling laws* (ICLR 2025): the random-feature loss formulas are Tier A once the dimension-free deterministic equivalents below (D1–D2) exist in Lean; the feature-learning exponents are Tier C.
- *Theory of scaling laws for in-context regression* (ICLR 2026): deep linear attention, so a candidate once item 5 is done.
- *Depthwise hyperparameter transfer*, *infinite limits of multi-head transformers*, *CompleteP*: state the parameterizations and the limit objects; the empirical results are out of scope.

**Dimension-free deterministic equivalents and regression scaling laws (Misiakiewicz and coauthors, Tier A)**

These papers prove scaling laws for ridge and random-feature regression. The bounds are non-asymptotic, and their constants do not depend on the feature dimension, so infinite-dimensional features are allowed. They also supply the deterministic equivalents that the Bordelon–Pehlevan random-feature formulas above need. All of them rest on one engine: formalize it once, and each paper adds one step of its own.

1. **D1. The shared engine** (effort L). Sources: Cheng & Montanari, *Dimension free ridge regression* (Ann. Statist. 2024), and Misiakiewicz & Saeed, *A non-asymptotic theory of kernel ridge regression* (2024). The pieces:
   - the effective regularization κ(λ), defined by a fixed-point equation in the spectrum of Σ, with existence, uniqueness and monotonicity (deterministic, effort S);
   - deterministic equivalents for the resolvent functionals, proved by leave-one-out (Sherman–Morrison, in TauCeti for Hermitian resolvents) and martingale concentration (Mathlib’s Azuma–Hoeffding);
   - the test-error equivalent for ridge regression, with multiplicative error.
2. **D2. Random-feature ridge regression** (Defilippis, Loureiro & Misiakiewicz, NeurIPS 2024; effort M on top of D1).
   - **The equivalent.** The test error is within a factor 1 ± Õ(n^(−1/2) + p^(−1/2)) of a closed form in the eigenvalues of the feature map. This holds with probability at least 1 − n^(−D) − p^(−D), with no Gaussian assumption: only quadratic forms of the features need to concentrate. The closed form is built from two coupled fixed points.
   - **The scaling laws.** Take eigenvalues k^(−α) and target coefficients k^(−(1+2αr)/2). The paper finds the optimal rate n^(−2α(r∧1)/(2α(r∧1)+1)) and the smallest number of features that reaches it. For r in \[1/2, 1) that number is smaller than Rudi–Rosasco’s.
   - **Payoff.** This is the item that makes the Bordelon–Atanasov–Pehlevan random-feature formulas Tier A.
3. **D3. Weak-to-strong generalization** (Wu, Chen, Misiakiewicz & Mondelli, ICML 2026; effort M after D2). A student, trained by random-feature ridge regression, learns from labels produced by a teacher trained the same way.
   - **New step.** Deterministic equivalents for rank-one and asymmetric resolvent functionals. The student’s equivalent has additive error; the paper conjectures a multiplicative one, which should go in as a `Prop`.
   - **Result.** The student can beat the teacher’s scaling exponent. For r ≤ 1 it reaches the minimax rate n^(−2αr/(1+2αr)), even when the teacher’s error does not decay at all.
4. **D4. Data mixtures** (Wu, Chen, Misiakiewicz & Mondelli, arXiv 2609.38011, unrefereed; effort M–L). Two sources share the regression vector but have different covariances and sample sizes. The paper proves three things:
   - **Minimax risk** over an ellipsoid, up to constant factors. The lower bound comes from a van Trees inequality, which reduces the problem to a Gaussian sequence model; the upper bound comes from an explicit linear estimator.
   - **A ridge equivalent** for commuting covariances, with additive error.
   - **When mixing helps.** Let δ = α₁ − α₂ be how much heavier the auxiliary spectrum’s tail is, and let the auxiliary sample size grow as n^γ₂. Mixing improves the exponent exactly when δ > 1 and γ₂ ∈ (γc, 1), where γc = 1 − δ/(1+2s) and s is the target regularity. Ridge regression attains the improved rate.
   - **New infrastructure:** the van Trees inequality (we found it in neither LML nor TauCeti; Sion’s minimax theorem is in Mathlib). The minimax half does not need D1, so it can start now.
5. **D5. Power-law sums** (effort S–M, shared). Every scaling law here, and Paquette et al.’s, comes from putting power-law spectra into a deterministic equivalent. That gives sums such as Σₖ k^(−a)/(1 + κ k^α)^b, whose order in κ must be found. Prove these once, for general exponents, as ForMathlib lemmas.

**Lean design.**

- **Dimension-free statements.** State everything in finite dimension d, with every constant independent of d and p. Infinite-dimensional versions then follow by a limit, so trace-class operators need not come first.
- **The concentration assumption.** Keep it as a hypothesis, as the papers do, but prove that Gaussian features satisfy it (Hanson–Wright, or concentration of Lipschitz functions). Then no Gaussian theorem has to assume it.
- **A check against ch. 19.** Ch. 19’s double descent (isotropic Gaussian, ridgeless, convergence in probability) is a proportional-regime special case, so D1 should recover its limits.
- **Order.** D5 and the κ fixed point come first, since both are deterministic; then D1, D2, D3. The minimax lower bound of D4 can run in parallel.

**In-context learning by linear attention beyond linear regression (Pehlevan group, 2026; Tier C with small rigorous pieces)**

Two October 2026 preprints extend the linear-attention theory of anchor 5 (Lu et al.) and of Letey et al. They use the same reduced model and the same regime: context length ℓ ∝ d, n ∝ d² pretraining prompts and k ∝ d tasks. Neither paper proves its main result. Each is a leading-order derivation that takes the linear theory as given. So the plan is to state their formulas as `Prop`-valued conjectures and formalize the exact pieces underneath.

- ***What can linear attention learn from nonlinear teachers in-context?*** (Letey, Rysmakhanov, Lu, Pehlevan & Zavatone-Veth, arXiv 2610.10761).
  - **Claim.** The targets are single-index, y = f(⟨w, x⟩) + noise. Linear attention keeps only the first Hermite coefficient a₁ of f, and the rest acts as extra noise. The error equals that of a linear task with task covariance scaled by a₁² and noise ρ + Σ\_{m≠1} a\_m². When a₁ = 0, the error depends only on τ = n/d².
  - **Status.** The second-moment calculations drop O(1/ℓ) terms. Replacing ⟨w, x⟩ by a standard Gaussian is called heuristic, and the linear formulas are imported without proof.
  - **Rigorous part (Tier A, effort S–M).** The exact Hermite second-moment identities, with explicit O(1/ℓ) and tr(C²)/d² error terms in place of ≈. Then the transfer itself, as a theorem conditional on the linear-theory asymptotics. TauCeti already has the Gaussian orthogonality of the Hermite polynomials, the Hermite expansion in L² and Hermite coefficients. This is reusable for Phase 5 GLMs.
- ***In-context classification: calibration and noise in linear attention with softmax readout*** (Rysmakhanov, Letey, Lu, Zavatone-Veth & Pehlevan, arXiv 2610.17061).
  - **Claim.** The task is logistic in-context classification, trained with a regularized logistic loss. A cavity-method prediction for the test logit splits it into three parts: calibration, test-context noise and parameter-estimation noise.
  - **Status.** The self-consistency equations are not shown to have a unique solution. The Gaussian-equivalence and self-averaging steps are assumed. The ridgeless separability threshold is stated as Conjecture 1, carried over heuristically from Koriyama–Bellec, whose theorem assumes Gaussian covariates.
  - **Rigorous parts.** First, strict convexity of the population objective for λ > 0, which gives a unique minimiser (effort S). Second, Cover’s function-counting theorem, whose capacity 2 is the zero-signal limit of Conjecture 1 (classical, effort S–M). Conjecture 1 itself becomes a `Prop`.
- **A possible rigorous route for both.** The reduced model fits a ridge (or logistic) readout on the features H. If H satisfies D1’s quadratic-form concentration assumption, D1 could make the linear theory itself rigorous. This is open, because H is not a vector with independent coordinates. Settle it before any Tier A claim here.

**Solvable attention models** (Tier A/C): Cui, Behrens, Krzakala & Zdeborová (J. Stat. Mech. 2025) characterize the global minimum of a dot-product attention loss in the high-dimensional limit; check which parts are proved.

### Learning mechanics: the open questions, and what LML can do (29 December)

The essay [Reflections on one year of learning mechanics](https://learningmechanics.pub/reflections-2026/) lists the open questions of a scientific theory of deep learning, with this year’s papers. Its authors see one main bottleneck: nobody can yet describe the hierarchical structure in data, or how deep networks extract it. Most of the papers are experiments or calculations at the level of physics. The table keeps what can become a theorem.

| Question | Proved in the papers | Not proved | What LML has | Steps |
| --- | --- | --- | --- | --- |
| Hierarchical data, and how it is learned | A deep network trained layer by layer learns the random hierarchy model from about m^L samples (Ren et al.). The reconstruction threshold on trees is classical | That shallow networks need m^(s^L) samples. The theory of similar representations by belief propagation is a calculation | Belief propagation is exact on trees; the cavity equations of the Ising model on a tree | 44, 45 |
| Learning in stages | Diagonal linear networks (Berthier; Pesme and Flammarion). Fixed points and invariant manifolds of general networks (Zhang et al.) | The jumps from saddle to saddle in general networks | The lasso path of diagonal networks; gradient flow and its conservation laws for deep linear networks | 46, 48 |
| Exponents of scaling laws | The power law of repeated attempts, for laws with a density. Multiclass logistic regression with power-law classes (Tsiolis et al.) | The one-third law of softmax. The exponents computed from text statistics. The laws of quadratic and diagonal networks rest on two conjectures (Defilippis et al.) | A Tauberian theorem; ridge rates; the lasso risk; the random energy model | 42, 43, 22 |
| Learning curves from statistics of the data | The kernel spectrum from the input covariance (Wortsman and Loureiro) | The Hermite ansatz for real data. The equivalents for linear diffusion models | Ridge rates for exact power laws; equivalents with one and two resolvents | 47 |
| Memorization in diffusion models | An information threshold, under concentration assumptions (Hunt et al.) | The same for trained networks | Condensation of the random energy model | 50 |
| What a feature is | One spectral step recovers directions from order d samples when the information exponent is at most 2 (Dandi et al.) | That trained networks follow this procedure | The first gradient step of a multi-index model, and its threshold for message passing; state evolution with matrix iterates | 18, 52, 53 |
| A measure of complexity for deep networks | The HTMC norm is convex up to a constant for γ > 2 (Jacot) | That training minimizes it | Maurey’s sampling lemma; depth separation | 49 |
| Learning unit by unit (quanta) | A power-law loss for online SGD on a network with many directions, learned one after another (Ren, Nichani et al.) | That large models learn this way; quanta have no formal definition yet | A Tauberian theorem; gradient flow of deep linear networks | 51, 53, 54 |
| Finite networks as approximations to infinite limits; removing hyperparameters | Large width and small steps for two-layer networks (Mei et al.; Veiga et al.) | The joint limit in width, depth and step size for deep networks that learn features | Propagation of chaos; state evolution with memory | 10, 37–40 |
| Curvature and optimizers | Facts about the central flow itself: it is well defined under a positivity condition, and the loss decreases along it (Cohen, Damian et al.) | That gradient descent follows the central flow. The derivation is informal; the numerical agreement is good | Nothing specific yet | list 5 |

**Where LML helps most.** It helps where a claim is a limit theorem or an exact identity: steps 42–44 are such claims, and each settles when a proposed law holds. LML cannot test whether real data or trained networks satisfy the assumptions, and it has no tools yet for curvature, optimizers or similar representations. For loss curves, the DMFT steps 38–40 are the main contribution.

**The full list of open directions.** The essay updates only some of the questions. The site has [twelve open directions](https://learningmechanics.pub/openquestions), each with its own page, and we read all of them. Three things follow for LML.

- *Several laws are one lemma.* The site lists competing origins of power laws: spectra of the data, units learned in turn, and softmax. In their simplest solvable form these are the same limit theorem with different measures (step 51). So a power law in the loss does not show which mechanism is at work; the exponents and their relations do.
- *The quantization model makes a relation that can be tested.* If the exponent in the number of parameters is α, the exponent in the data is α/(1+α), which is smaller. The [site’s own review](https://learningmechanics.pub/quanta) reports a refit of the Chinchilla data with 0.35 and 0.37, which contradicts it. Step 51 proves the implication, not the model.
- *Limits are where LML is strongest.* The direction on infinite limits is Phase 8 in other words: width is step 10, step size is step 37, and reused data are steps 38–40. The page gives no precise statement, so these steps would supply some.

**The one-third law, made precise.** Take inputs x = g w\* + z with |w\*| = 1 and E[z | g] = 0, labels sign(g), and gradient flow from zero on the population logistic loss. Then the weights stay on the line through w\*, so w = b(t) w\*, and everything depends on the law of the margin |g|. If its density is like κ g^a near 0, with a > −1, then the loss is of order b^(−(1+a)), and db/dt is of order b^(−(2+a)). So the loss decays like t^(−(1+a)/(3+a)). The exponent is 1/3 exactly when a = 0, that is, when the density at margin zero is positive and finite. If the margin is bounded below, the loss decays like 1/t. Liu et al. derive the case a = 0 and name this condition; the general exponent is our calculation, on paper, and a numerical solution agrees for a = −1/2, 0, 1 and 3. So the law is universal only among data with ambiguous examples at a positive rate.

**The threshold on trees.** The root has a random sign, and each vertex passes its sign to its b children, each copy being right with probability (1+θ)/2, where 0 < θ < 1. Let q\_h be the mean square of the posterior mean of the root, given the leaves at depth h. Two independent symmetric observations with posterior means ±u and ±v combine to a mean square (u² + v² − 2u²v²)/(1 − u²v²) ≤ u² + v². An edge multiplies the mean square by θ². So q\_{h+1} ≤ bθ² q\_h, and q\_h tends to 0 if bθ² < 1; at bθ² = 1 the deficit in the inequality gives the same. If bθ² > 1, the sum of the leaves alone gives q\_h ≥ (bθ² − 1)/((b − 1)θ²) for every h. This proof is on paper, and the result is classical ([Mossel’s survey](https://arxiv.org/abs/math/0406446)). With more than two symbols the threshold can be lower than b λ₂² = 1.

**Watch, but do not formalize yet:** deep polynomial regression, recursive feature machines, feedback between layers in Neural LoFi, invariant manifolds of attention, spectral outliers by DMFT, and universality of representations. Their central claims are ansätze or experiments. The papers are in `docs/literature/Learning_mechanics`.

## Phase 7: generative models (Biroli–Mézard programme)

The entry point is the random energy model (REM): its free energy and condensation transition are classical rigorous results, now in LML, and the Biroli–Mézard memorization picture reduces to them. Next comes the high-dimensional kernel density estimator, then the diffusion statements built on both.

**Status (23 Dec).** The REM free energy with its condensation transition is proved, in mean and in probability (`IidLogSumExp.lean`), along with the maximum of the energies and the mean participation ratio, which becomes positive below the transition (`IidParticipation.lean`). The pure p-spin model is shown to converge to the REM as p → ∞. This unlocks the Lucibello–Mézard thresholds in Phase 5b. Not done: the Poisson–Dirichlet limit of the Gibbs weights. Items 2–7 have not started.

**TauCeti (9 Dec).** TauCeti's Tweedie formula, denoising and score-based diffusion results give the Biroli–Mézard items a base, so this phase can run alongside the REM work in M5.

1. **Random energy model: free energy and condensation** (Tier A, effort M). Done 23 December. Powers the Lucibello–Mézard Hopfield capacity thresholds (Phase 5b).
2. **Kernel density estimators in large dimensions** (Biroli & Mézard, arXiv 2408.05807). Three bandwidth regimes: CLT, alpha-stable, and extreme-value. Tier A/C: the regimes are sums of i.i.d. heavy-tailed terms, so a rigorous version looks within reach. Effort M–L.
3. **Collapse as REM condensation under the manifold hypothesis** (Achilli, Ambrogioni, Lucibello, Mézard & Ventura, J. Stat. Mech. 2025). The paper states a proof that collapse is the REM condensation transition. Step 92 is a shorter route, through the GLM formula. Effort M.
4. **Speciation and collapse times** (Biroli & Mézard, J. Stat. Mech. 2023; Biroli, Bonnaire, De Bortoli & Mézard, Nature Communications 2024). Formalize the exactly solvable cases: Gaussian data and the Curie–Weiss model, which reuses Domínguez–Mourrat chapter 1 (Phase 3a). Tier A for those cases, C in general. The continuous-time reverse diffusion needs stochastic calculus; the empirical-score density at each time does not.
5. **Why diffusion models don't memorize** (Bonnaire, Urfin, Biroli & Mézard, NeurIPS 2025) and *First learn, then memorize* (2026 preprint). The random-features analysis is Tier B: it needs deterministic equivalents for Gram-matrix spectra. Formalize the two-bulk spectral statement once random-matrix tools exist.
6. **Speciation with general class structure** (Achilli, Benedetti, Biroli & Mézard, J. Stat. Mech. 2026): replica computation on a random-field Ising model, Tier C.
7. **Transformers and belief propagation on trees** (Garnier-Brun, Mézard, Moscato & Saglietti, ICML 2025). The empirical claims are out of scope. The underlying fact, that belief propagation is exact on tree-structured models, is Tier A, effort S–M, and reusable.

## Phase 8: mean-field particle systems and dynamical mean-field theory

Training a wide network and running a transformer's attention layers are both mean-field particle systems. Adding quenched disorder to such a system gives spin-glass dynamics and DMFT. Start with a short bridge chapter on propagation of chaos that reuses the Panchenko chapter’s exchangeability machinery. The particle-system half needs nothing from Phase 1; rigorous DMFT needs Phase 4's AMP library.

**Status (23 Dec).** 8a is done: Kac chaos, the Sznitman–Tanaka theorem, also with random limits as in spin glasses, and chaos of the SK local magnetizations and spins at high temperature. In 8b, the mean-field limit and propagation of chaos are proved for particles without noise and with a Lipschitz interaction, in every Wasserstein distance of order p. In 8c, self-attention started in an open hemisphere converges to one point at an exponential rate. Not started: noise, two-layer networks as an example, and DMFT (8d). The new blueprint chapter names the source of every statement.

**TauCeti (9 Dec).** Finite de Finetti allows a quantitative 8a (M6). Wasserstein/OT and EVI gradient flows serve 8b–8c. One-dimensional Itô calculus and constant-drift Girsanov help 8d, but multidimensional SDEs are still missing.

**8a. Bridge: propagation of chaos** (Tier A, effort S–M)

1. Kac's chaos and the Sznitman–Tanaka theorem: a symmetric sequence of laws is chaotic exactly when the empirical measures converge to a point mass. Reuses de Finetti and exchangeable sequences from the Panchenko chapter (Panchenko §1.4). State the contrast with Dovbysh–Sudakov explicitly: in a particle system the particles are exchangeable and the limit is deterministic, while in a spin glass the replicas are exchangeable and the limit (the asymptotic Gibbs measure) is random.
2. Restate Talagrand's asymptotically i.i.d. local magnetizations (§23.7.13) as a chaos statement for the high-temperature SK Gibbs measure.

**8b. Mean-field neural networks**

| Target | Reference | Tier | Effort | Builds on |
| --- | --- | --- | --- | --- |
| Mean-field limit of two-layer networks under gradient flow | Mei, Montanari & Nguyen (PNAS 2018); Chizat & Bach (NeurIPS 2018); Rotskoff & Vanden-Eijnden | A (noiseless version) | L | Ch. 12 and 18; Wasserstein gradient flows |
| Global convergence of the many-particle gradient flow | Chizat & Bach (NeurIPS 2018) | A | L | Previous row |
| Quantitative propagation of chaos by entropy hierarchy | Lacker (PMP 2023); Lacker & Le Flem, sharp uniform-in-time rate (PTRF 2023) | B | L | Needs SDEs |
| Uniform-in-time propagation of chaos for mean-field Langevin dynamics | Suzuki, Nitanda & Wu (ICLR 2023); Chen, Ren & Wang | B | L | Needs SDEs and log-Sobolev inequalities |
| Non-exchangeable propagation of chaos | Lacker, Yeung & Zhou (2024 preprint) | B | L | A step toward disordered couplings |

The noiseless gradient-flow statements avoid stochastic calculus entirely; prove those first.

**8c. Transformers as particle systems** (Tier A, effort M–L)

- Clustering of self-attention dynamics on the sphere (Geshkovski, Letrouit, Polyanskiy & Rigollet). A deterministic ODE system, so a self-contained first target with no stochastic calculus.
- Dynamic metastability: several clusters persist for exponentially long times before merging (Geshkovski, Koubbi, Polyanskiy & Rigollet 2024); the mean-field limit and a metastable manifold (Bruno, Pasqualotto & Agazzi, ICLR 2025).
- Use Rigollet's 2025 survey *The Mean-Field Dynamics of Transformers* as the chapter outline.

**8d. DMFT: particles with disorder** (Tier A/B, effort L–XL)

- **Most reachable:** discrete time, a fixed number of steps (to-do steps 38–40). Two proofs reuse Phase 4’s AMP tools: a change of variables to message passing with memory ([Celentano, Cheng & Montanari](https://arxiv.org/abs/2112.07572)), and direct Gaussian conditioning, also for SGD and momentum (Gerbelot, Troiani, Mignacco, Krzakala & Zdeborová, SIAM J. Math. Data Sci. 2024). We take the first, because LML’s state evolution then does most of the work.
- **Already in Lean elsewhere (checked 28 December).** [Bosch](https://arxiv.org/abs/2612.20275) (preprint, 12 December) proves DMFT at a fixed number of steps for gradient descent and SGD with smooth non-convex losses, with an error of order n^(−1/2), and gives a condition under which the limits in n and in time can be exchanged. The method is a new Gaussian comparison. The [Lean code](https://github.com/DBosch0/Gaussian-Comparison-Formalization) reports no `sorry` and only standard axioms for this paper; we have not run it. *Not covered:* the labels must be independent of the design, except for a linear teacher, so a GLM or a two-layer network with a teacher is out. The Lean code leaves out the DMFT equations in continuous time. *Before step 38:* compare the two routes, since extending this one to a teacher could be shorter. The repository uses Lean v4.37.0-rc1 and has no licence file, so ask the author before reusing code.
- Langevin dynamics in the spiked matrix model (Liang, Sen & Sur), a path-wise description of the overlap with the planted signal.
- SK Langevin dynamics: convergence of the empirical measure on path space to a non-Markovian limit (Ben Arous & Guionnet 1995–97), averaged and quenched propagation of chaos (Guionnet 1997), universality (Dembo, Lubetzky & Zeitouni 2021). Needs SDEs and large deviations: long range.
- Cugliandolo–Kurchan equations for spherical p-spin dynamics (Ben Arous, Dembo & Guionnet). Long range.
- **Payoff for Phase 6:** once discrete-time DMFT exists, the deep-linear case of Bordelon–Pehlevan's dynamical field theory and its agreement with Tensor Programs become Tier A targets.

**Shared geometry, not a shared theorem.** Wasserstein space appears in Phase 3a (Parisi's formula as a Hamilton–Jacobi equation) and in 8b–8c (Wasserstein gradient flows). Build its basic theory once for both.

## Phase 9: the classical Ising model (Onsager side track)

Onsager's 1944 solution is the low-dimensional counterpart of everything else on this roadmap. It is exact by algebra (transfer matrix, Lie algebra, free fermions) in dimension 2, where mean-field exponents fail; Talagrand's results are exact by probability on the complete graph, where they hold. This phase needs nothing from Phases 1–8, and its first two items feed Phases 3a and 7.

**Lean status (29 Dec): the planar Ising model is in LML, up to Yang’s magnetization.** `Ising.tendsto_log_partitionFunction_square_div` (`ForMathlib/Probability/LatticeFieldTheory/IsingOnsager.lean`) says that the pressure of free n₀ × n₁ boxes converges to (1/8π²) ∬ log(cosh 2K₀ cosh 2K₁ − sinh 2K₁ cos θ − sinh 2K₀ cos φ), for all real K₀ and K₁ and no field. The spins have the symmetric ±1 law; with the counting measure one adds log 2. The proof uses transfer matrices and fermions, after the 3D Ising repository, and the existence of the pressure is proved more generally than there. LML also has the phase transition for positive couplings, Peierls’ argument and a finite critical temperature for every d ≥ 2, uniqueness above it and in every nonzero field, the Lee–Yang circle theorem, random currents, and since 27 December sharpness on ℤ^d. On 29 December came the exact critical point in the plane, Yang’s magnetization for equal couplings, and continuity of the magnetization at β\_c for every d ≥ 2. Other proofs exist outside LML. Meta’s [Atlas library](https://github.com/facebookresearch/atlas-lean) (Lean 4.36.0) has a second proof, by the Kac–Ward–Sherman route, in about 38,000 lines. A text search of its Ising folder finds no `sorry`, axiom or `native_decide`; we have not compiled it or checked its axioms. In Atlas:

- **Free energy.** `main_free_energy`: for every β ≥ 0, the pressure on the L × L torus converges to Onsager's double integral. It covers equal couplings and zero field only.
- **Phase transition.** `ising_2d_phase_transition`: the limit exists for every real β and is not analytic at β\_c = ½ log(1 + √2). This has the form of the Lean evaluation problem. The problem’s page showed no solution when we read it.
- **Also in Atlas.** The 1D transfer matrix, the Peierls bound on ℤ², both Griffiths inequalities, the GHS inequality, the Lee–Yang circle theorem, random currents, and DLR states on ℤ^d.
- **In an Atlas fork, not in the main library.** [Pull request 470](https://github.com/ChironTheCentaur/atlas-lean/pull/470) states Yang’s magnetization formula for all β ≥ 0, with a strong Szegő theorem for the symbols it needs, and the vanishing of the critical magnetization for d ≥ 3. The fork has merged it; Atlas had not by 25 December. We read the statements, not the proofs.

**The plan: reuse the existing proofs.** For 9.5 the team reused the 3D repository’s route inside LML, and on 26 December it proved 9.3 and Lee–Yang there too. On 29 December LML proved Yang’s formula by its own route, so no proof is left to port. A separate document, [Plan for reusing Atlas and the 3D Ising Lean code in LML](Atlas_3D_Ising_reuse_plan.md), indexes what each codebase proves, explains how their conventions differ from ours, and sets out the work in stages.

**What we decided (22 December), and what changed:**

- **Reuse is cleared.** Both teams were asked, and there is no objection. Adapted files keep the original copyright notices and credit.
- **Lattice Ising code goes directly to Tau Ceti.** It already has roadmap targets for several of these results, and LML imports Tau Ceti. Changed on 25 December for Onsager’s formula: it was built in LML, in Tau Ceti’s conventions and on its partition function, so it can still move there. The same holds for the Ising theorems of 26 December.
- **Neither codebase becomes a dependency.** Atlas is on Lean 4.36.0, the 3D Ising repository on 4.37.0-rc1 and LML on 4.38.0-rc2, and a Lean build uses one version. We contribute small slices instead.
- **Audit before adapting.** We have read the statements but compiled nothing. Each theorem is built, its axioms are checked, and its statement is restated in plain Mathlib terms.
- **Lee–Yang needs no port.** Tau Ceti’s theorem was merged on 26 December (#20898) and is in LML’s pin. It allows one complex field per site, and it also covers block spins: sums, with nonnegative weights, of Ising spins with ferromagnetic couplings. LML has what Tau Ceti lacks: the circle theorem, and the free energy written through the zeros, which gives the series in a field and uniqueness in a nonzero field. Tau Ceti’s next targets are the product formula for block spins and the Griffiths–Simon class of their limits, which contains the φ⁴ spins. If LML needs Lee–Yang for such spins, wait for these targets instead of proving them twice.
- **Onsager’s formula followed the 3D Ising repository’s proof** (`p2U_onsager`), which is much shorter than Atlas’s. Done 26 December, also for negative couplings, which the source excludes. Tau Ceti still has no roadmap for it, so propose one before offering the code.

**What is left to prove.** The classical results in the plane are done (steps 24, 28 and 29), and so is continuity at β\_c in every dimension d ≥ 2. Explicit bounds for the cubic lattice (step 55) are done, and step 86 can sharpen them in a few days. Next come 4D triviality (9.7) and conformal invariance (9.8), which are both very large. This track is now ahead of what the rest of the roadmap needs, so it can wait.

**TauCeti (22 Dec).** The TauCeti version LML already depends on covers what the `gibbs-measure` submodule was added for: specifications, DLR equations, existence, extremal measures and Dobrushin uniqueness. It also has Ising Gibbs measures on ℤ^d: FKG, uniqueness when 2d tanh|β| < 1, exactly one Gibbs measure in dimension 1, and the plus and minus states. So plan to retire the submodule instead of clearing its 7 sorries; it is not checked out locally, so compare its statements with TauCeti’s before removing it. 9.1 Curie–Weiss is done in LML (the Curie–Weiss and Hopfield chapter, and Krzakala–Zdeborová chapter 1), and LML has its own Griffiths inequalities in Ginibre’s form (`GriffithsInequalities.lean`).

| Target | Reference | Tier | Effort | Links to the roadmap |
| --- | --- | --- | --- | --- |
| 9.1 Curie–Weiss free energy and mean-field exponents (magnetization exponent 1/2) | Classical; Domínguez–Mourrat ch. 1 | A | Done (LML) | Phase 3a entry point; Phase 7.4 speciation; the deterministic counterpart of SK |
| 9.2 1D Ising by transfer matrix: no phase transition | Ising 1925 | A | Done (Tau Ceti; the periodic chain in LML, 29 Dec) | Onsager's method in its simplest form; the 1D Ising mixtures in Phase 7.6 |
| 9.3 Peierls argument: a phase transition exists in 2D | Peierls 1936 | A | Done (LML, 26 Dec), for every d ≥ 2 | Existence without an exact solution |
| 9.4 Griffiths and Lee–Yang inequalities | Griffiths 1967; Lee & Yang 1952 | A | Done (LML and Tau Ceti) | Correlation inequalities behind 9.7 |
| 9.5 Onsager's free energy and critical point, sinh(2J/kT\_c) sinh(2J′/kT\_c) = 1 | Onsager 1944; Kaufman 1949; Kac–Ward | A | Done (LML, 26 Dec): the free energy for all real J, J′, and the critical point for J, J′ > 0 | Atlas has a second proof by the Kac–Ward route, for J = J′, with the phase transition in the form of the Lean evaluation problem |
| 9.6 Spontaneous magnetization, exponent 1/8 | Yang 1952 | A | Done (LML, 29 Dec), for equal couplings | Needs the Szegő limit theorem for Toeplitz determinants, the step Onsager would not publish unproved |
| 9.7 Continuity of the 3D transition; marginal triviality in 4D | Aizenman, Duminil-Copin & Sidoravicius; Aizenman & Duminil-Copin (Annals 2021, with corrigendum) | A | Continuity: done (LML, 29 Dec), for every d ≥ 2; 4D triviality: XL | Locates where mean-field theory becomes exact: above dimension 4 |
| 9.8 Conformal invariance of critical fermionic observables | Smirnov (Annals 2010); Chelkak & Smirnov (Inventiones 2012) | A | XL | Discrete complex analysis; descendants of Kaufman's free fermions |

**The direct link to Phases 3c and 4.** Onsager's reaction term (from his 1936 work on dielectrics) is the correction in the TAP equations that distinguishes them from naive mean field, and AMP's Onsager correction term is inherited from it. Formalizing TAP or AMP formalizes Onsager's reaction term.

**The 3D Ising model: a convergent series, with a Lean proof** (Li, Li, Qi & Sun, arXiv 2612.31314, 18 Dec 2026; unrefereed). The paper is titled “An exact solution to the three-dimensional Ising model”. We read its Lean statements to see what is proved.

- **What is proved.** Write y = e^(−4K) and ξ = (1 − y)/(4 cosh² h). For 0 < y ≤ 1 and every real field h, the infinite-volume pressure on the cubic lattice is log(2 cosh h) + 3K − Σ\_{n≥1} Pal\_n(y) ξⁿ/n. Each Pal\_n is a polynomial with integer coefficients and degree at most 2n. The series converges uniformly, including at the critical point, and cutting it at order N costs at most (sech² h)^(N+1)/√N.
- **What “exact” means here.** This is not a closed form like Onsager’s. Pal\_n is defined from the partition function of a finite cube of side 2n + 1, so computing it is a finite but fast-growing enumeration; the authors publish orders 1 to 34. At h = 0 the error bound is only 1/√N.
- **Critical quantities.** K\_c is obtained as the limit of computable bounds, with no closed form. The two formulas for the specific-heat exponent α assume that the power law holds, and the paper gives no value for α.
- **Strength of the evidence.** The [repository](https://github.com/DavetheSlayer/3d-ising-formalization-evidence) (Lean 4.37.0-rc1) has no `sorry` outside its statement files. The authors report that a sandboxed checker accepted all 20 selected theorems with only the three standard axioms. We did not rerun it. By hand, the published Pal₂ = 3 + 6y + 9y² + 8y³ + 7y⁴ agrees with the definition. We found no independent review yet.
- **Companion paper** (arXiv 2612.02396). In the isotropic case, the partition functions per site satisfy no linear differential equation with polynomial coefficients. This helps explain why no Onsager-type formula has been found. LML has the stronger statement for the series: no algebraic differential equation (29 December).
- **For LML** (Tier A). Done 26 December: the series in a field, in every dimension, with the same error bound and explicit coefficients (`IsingExplicitSeries.lean`). The proof does not use the source’s cluster expansion. First K\_c bounds are proved (step 55), and step 86 compares them with the November preprint in the watch list below. One thing to borrow: the source’s practice of keeping short, separate statement files that a checker compares with the proofs.

**Watch list (recent, mostly unrefereed).** Universality on s-embeddings: Chelkak (Ann. Sci. ENS 2023), Mahfouf (2025, scaling limits of Kadanoff–Ceva fermions and a link to quasiconformal maps), Park (2025, SLE(16/3) on Lorentz-maximal s-embeddings). High dimensions: Duminil-Copin & Panis (CMP 2025); FK-Ising has upper critical dimension 6, against at most 4 for Ising (2025). Three dimensions: two November 2026 preprints claiming rigorous bounds 0.2164203058 < K\_c < 0.2293910295 on ℤ³ and polynomial one-arm decay at criticality. If the K\_c bounds are computer-assisted, they are a candidate verification target, like the perceptron numerical conditions in Phase 5; check the method first.

## Infrastructure to build once

Seventeen libraries unlock most of the roadmap, and far fewer now need building. LML depends on TauCeti directly, so what TauCeti has is an import, not a port. At LML's current version (v4.38.0-rc2) that covers Gaussian integration by parts, concentration, Rademacher contraction, Bousquet’s inequality for finite classes, denoising, Wasserstein distances, Gibbs measures and Pfaffians. Atlas, which is not a dependency, adds Rademacher generalization bounds, a viscosity comparison principle, and the Kac–Ward and Onsager development.

AMP state evolution, which unlocks the most targets, is now in LML, with joint laws and rectangular matrices. One library is still LML's to build: the Parisi PDE. The REM, propagation of chaos and a first deterministic equivalent for general covariances are done. Stochastic calculus stays the largest gap: TauCeti has Itô’s formula for one-dimensional Brownian motion, but we found no multidimensional Itô formula and no general existence theorem for SDEs.

| Library | Unlocks | Starting point in the repo | Status, 23 Dec | Size |
| --- | --- | --- | --- | --- |
| Poisson point processes: mapping, superposition, marking | Phase 1b cascades (M4, M8), Phase 7.1–3 REM | `ForMathlib/Probability/PointProcess/Poisson/` (incl. `poissonProcess_marking`); `ForMathlib/Probability/Distributions/Poisson/`; `LaplaceLogLimit.lean` | Done in LML | — |
| Random-matrix laws and deterministic equivalents | Phase 6 scaling laws and in-context learning, Phase 7.5, Phase 5 extensive width, Phase 3c complexity | `ForMathlib/Probability/RandomMatrix/` (semicircle, Marchenko–Pastur, cavity resolvent, Wishart log-det); `StieltjesInversion`; Ch. 19 random features | Done in LML for Wigner and Wishart matrices (universality, rate N^(−1/2)); general covariances done 23 Dec in normalised trace, at a negative real argument; first target: the dimension-free equivalents of Cheng–Montanari and Misiakiewicz–Saeed (Phase 6, D1). TauCeti has the rank-one resolvent update (Sherman–Morrison) that D1 needs | S–M |
| Gaussian integration by parts under e^(a\|y\|²) growth (generalizing the current C·e^(c‖y‖₁) bound) | Phase 3a, Phase 5 GLMs, Phase 5b Hopfield free energy | `ForMathlib/Probability/Distributions/Gaussian/IntegrationByParts/GaussianVector.lean` (still the C·exp(c‖x‖) bound) | In TauCeti (`Gaussian/IntegrationByParts/Multivariate.lean`): singular covariances allowed, and integrability is assumed instead of a growth bound, so e^(a\|y\|²) growth is covered whenever the integrals exist. Import it (M3) | S |
| Concentration: Talagrand's convex-distance inequality, Hanson–Wright, sub-Gaussian matrices | Phase 2 Gardner, Phase 5 perceptron, diluted SK | `ForMathlib/Probability/Concentration/ConvexDistance/` (finite alphabets); `SubGaussian/` (Square, WeightedSum, Symmetrization); Efron–Stein for Bernoulli sums | Gordon’s inequality for compact sets and Gaussian matrices is done in LML (23 Dec, `GordonProcess.lean`, `RandomHalfspaces.lean`). Tau Ceti has Talagrand’s inequality for independent coordinates in intervals of length ≤ 1, Hanson–Wright, Efron–Stein, Slepian and Gordon for finite families; import the rest when needed (M3) | S |
| Rademacher complexity: contraction, Massart’s lemma | Phase 5a perceptron and GLM bounds; blueprint ch. 4 | None | In TauCeti (`Statistics/Learning/Rademacher/`): empirical complexity, signed contraction with no φ(0) = 0 condition, Massart’s lemma, kernel balls. The absolute-value Ledoux–Talagrand form is absent. Import | S |
| Generalization bounds: McDiarmid, symmetrization for suprema, expected Rademacher complexity | Phase 5a; blueprint ch. 4 | Mathlib’s Azuma–Hoeffding (`measure_sum_ge_le_of_hasCondSubgaussianMGF`) | McDiarmid and symmetrization for sums are in TauCeti. Atlas has population Rademacher complexity, high-probability generalization bounds and Dudley chaining (`CSLibExt/MachineLearning/RademacherGeneralization.lean`, `DudleyRademacher.lean`). Port, or reprove on TauCeti’s definitions | S |
| Talagrand–Bousquet inequality for suprema of empirical processes | Local Rademacher and fast-rate generalization bounds | None | Bousquet’s inequality for finite classes is in TauCeti (`EntropyMethod/Bousquet.lean`). Left: countable or separable classes, by a limit | S |
| AMP and state evolution | Phase 4.1–2, Phase 5 perceptron and GLM proofs, Phase 4.5 sampling, Phase 8d rigorous DMFT | Ch. 15 Gaussian conditioning; `SKTAPEquation.lean`; replica Stein identities; random field Ising state evolution (toy case) | Done 22–23 Dec: joint laws, memory, side information, matrix-valued iterates, rectangular matrices, and Lipschitz denoisers (`AMPStateEvolution.lean`, `AMPRectangular.lean`, `AMPMatrix.lean`, `AMPLipschitz.lean`). Unbounded signals for compressed sensing done 25 Dec. Left: unbounded signals elsewhere | M |
| Denoising and score-based diffusion (Tweedie's formula) | Phase 7, Phase 4.5 stochastic localization | None | In TauCeti (Tweedie, score matching, time reversal); LML already imports its Tweedie formula | S |
| Parisi PDE: existence, regularity, dependence on ζ | Phase 3b in full | `RuelleCascade/ParisiRecursion` for finite steps; `ParisiFunctionalOfLaw.lean` for every law, with continuity, convexity and a unique minimizer (23 Dec) | The PDE itself is not started, and uniqueness turned out not to need it. Still needed for FRSB and for Montanari’s algorithm; TauCeti’s parabolic PDE and heat-kernel results can help | M–L |
| Viscosity solutions of Hamilton–Jacobi equations, then on Wasserstein space | Phase 3a, Phase 6.4 mean-field PDE, Phase 8b–8c Wasserstein gradient flows | `ForMathlib/Analysis/Convex/Legendre.lean` (Legendre–Fenchel, Fenchel–Moreau); Wasserstein-1 (`TransportCost`, completeness, contraction); `TransportCostQuadratic` (quadratic cost, now on normed spaces); `Portmanteau`; `LevyProkhorovMetric` | Legendre done in LML. TauCeti has Hopf–Lax, the definitions of viscosity solutions, Wasserstein distances of every order p ≥ 1 and EVI gradient flows. Atlas has the comparison principle on bounded domains. Left: unbounded domains, and equations on Wasserstein space | M |
| Extreme-value statistics and the REM | Phase 7.1–3, Phase 5b Hopfield capacity | Poisson processes; `LaplaceLogLimit.lean`; `VaradhanLDP.lean`; `GartnerEllis.lean`; `LaplaceMethod.lean`; the Curie–Weiss large-deviation principle | REM free energy, maximum and participation ratio done 23 Dec (`IidLogSumExp.lean`, `IidParticipation.lean`), with hitting probabilities of independent samples (`PiHitting.lean`). Left: Poisson–Dirichlet limit of the Gibbs weights. TauCeti adds the Gumbel and generalized extreme-value laws | S |
| Propagation of chaos: Kac chaos, Sznitman–Tanaka, coupling and relative-entropy estimates | Phase 8a–8c | `ForMathlib/Probability/Exchangeable/` (de Finetti, Aldous–Hoover, Dovbysh–Sudakov); empirical-measure concentration (Talagrand ch. 7); Wasserstein-1 completeness; `Portmanteau`; `SKLocalMagnetizations` | Prerequisites ready. Done 23 Dec: Kac chaos, Sznitman–Tanaka, and propagation of chaos for Lipschitz interactions (`KacChaos.lean`, `PropagationOfChaos.lean`). Left: noise, and relative-entropy estimates | S–M |
| Gibbs measures: DLR equations, Dobrushin uniqueness | Phase 9.3 onward | TauCeti’s `Probability/Gibbs/` | Done in TauCeti, including Ising Gibbs measures on ℤ^d. Remove the `gibbs-measure/` submodule | — |
| Stochastic calculus (Itô integral, SDEs) | Continuous-time diffusion models, stochastic localization, Langevin dynamics, Phase 8b–8d diffusion limits | None | Extended in LML on 29 Dec, for van Handel’s notes: Itô’s formula for functions of an Itô integral, Girsanov’s theorem when the density has mean one, and the entropy of a change of drift, all in dimension one. This is enough to start on variational formulas with a drift, for example for the Parisi PDE. Do not build SDEs. TauCeti has Brownian motion, Girsanov and Itô’s formula for one-dimensional Brownian motion (C² functions, no growth bound), but we found no general SDE existence theorem there. For more, consume Degenne et al.’s BrownianMotion package (Brownian motion constructed, arXiv:2511.20118) and the Itô layer above it (arXiv:2606.15089; formal-mathfin: Girsanov for bounded drifts, L² Lipschitz SDEs). Add the dependency only when Phases 7–8 schedule a continuous-time theorem. M12 and M14 need none of it (see the M12/M14 plan) | L |
| Toeplitz determinants (Szegő limit theorem), Pfaffians and Kac–Ward matrices | Phase 9.5–9.6 | TauCeti’s `LinearAlgebra/Matrix/Pfaffian/`; Atlas’s `IsingModel/Onsager/` | Pfaffians in TauCeti; Kac–Ward matrices and Onsager’s formula in Atlas; strong Szegő for geometrically decaying symbols in an Atlas fork. Onsager’s formula is done in LML by Jordan–Wigner fermions, without Pfaffians or Kac–Ward matrices. 9.6 was done on 29 Dec with LML’s own strong Szegő theorem | S–M (audit, port) |
| Verified interval arithmetic | Phase 5 numerical conditions, Phase 9 3D Ising bounds | `ForMathlib/Numerics/Interval/` (Gaussian quadrature, the Gaussian distribution function and its logarithm, log(1 + e^x)) | Started 23 Dec: enclosures for one-dimensional Gaussian averages, checked by Lean’s kernel. Left: two-dimensional sweeps, for the capacity conditions. For the 3D Ising bounds, see Atlas and the 3D Ising repository | S–M |

Check Mathlib, TauCeti and nearby Lean projects before starting any row: coverage of these areas changes weekly. TauCeti entries in the Status column come from the 9 December audit and a 16 December check of TauCeti’s learning-theory and concentration files (commit 3950d3e); confirm each statement’s hypotheses before relying on it.

## Dependency strategy: TauCeti

LML depends on Tau Ceti directly, pinned to a tag. Spin-glass theorems, verification targets and the blueprint stay in LML.

**Current state (31 Dec).** The pin is the daily tag `main-2026-12-30`, on Lean v4.38.0-rc2. `scripts/sync_tauceti_pins.py` keeps the toolchain and the Mathlib commit equal to Tau Ceti’s, and CI downloads its compiled files. This settles policies 1 and 2 below, and files import Tau Ceti directly rather than through one adapter folder (policy 3). After each bump, repeat the axiom check of the headline theorems. Older files with inline adaptations can stay as they are (policy 5).

[TauCeti](https://lean-lang.org/use-cases/tau-ceti) is an open Lean 4 library downstream of Mathlib: AI agents write and review the proofs, and humans write the roadmaps. The Lean FRO and the Mathlib Initiative incubate it. Its [Reservoir page](https://reservoir.lean-lang.org/@TauCetiProject/TauCeti) sets the terms below: Apache 2.0 licence, tagged releases for downstream use, a Mathlib bump attempted every hour, and no stated guarantee that names stay stable.

**Policy**

1. **Port first.** Copy the two critical-path pieces (singular-covariance Gaussian IBP; Talagrand, Hanson–Wright and sub-Gaussian concentration) into `LML/ForTauCeti/`. Each file's header names its TauCeti source file and commit.
2. **Pin a tag later.** At LML's next toolchain bump, replace the copies with a Lake dependency pinned to a toolchain tag (such as `v4.36.0`) or a nightly tag (`main-YYYY-MM-DD`), never an untagged `main` commit. LML is on Lean v4.36.0-rc2 with Mathlib `6135ffb7`; TauCeti was on v4.37.0-rc1 with Mathlib `9a422c5b` at the audit, so both must share one Mathlib commit first.
3. **One adapter folder.** All TauCeti imports go through `LML/ForTauCeti/`, so a renamed TauCeti lemma changes one file.
4. **Check hypotheses before use.** Compare each TauCeti statement with what the LML proof needs. Example: TauCeti's Talagrand inequality assumes bounded variables, while Gardner-type arguments may need sub-Gaussian ones.
5. **No refactors for elegance.** Sorry-free LML code stays as it is, including the trigonometric path in `SpinGlasses/`. Port only what unblocks a milestone.
6. **Contribute general tools upstream.** Candidates: the Gaussian IBP growth generalization, Poisson–Dirichlet facts, and a viscosity comparison principle, which TauCeti lacks and Phase 3a needs.

**Not in TauCeti.** Guerra's bound, the Ghirlanda–Guerra identities, ultrametricity, the Parisi formula, the AT line, AMP, rigorous DMFT, Kac–Ward/Toeplitz methods and interval arithmetic. These remain LML's own work.

**Review practices adopted from TauCeti**

- **Statement review before "Done".** A second reader (a person or a separate agent that did not write the proof) checks each verification target and each ledger hypothesis against the source paper, looking specifically for mis-formalization.
- **Axiom audit in CI.** CI runs `#print axioms` on each headline theorem (Guerra bound, Ghirlanda–Guerra, Parisi formula, each verification target) and fails if anything beyond `propext`, `Classical.choice` and `Quot.sound` appears. The status table's "Done" entries are read from this check. Chapter 5's nine headline theorems passed it by hand on 12 December; script it so every chapter gets the same check.
- **Claims before work.** If others join, each contributor records the milestone they are taking before starting, so two people do not prove the same lemma.

## Priorities, milestones and risks

Phase 1, M5–M7, M10, M12, M14, M15, M17 and M19 are done, and the first half of M9. **Recommended headline: when does a perceptron learn its teacher (step 82),** with steps 81 and 83 on the way, two to four weeks. All three are consequences of theorems proved on 1 January. Together they give LML’s first statements about learning that a reader can check against simulations: the optimal test error, and the sample size at which the teacher is found. **After that, quantitative spin glasses:** the rate for SK (step 78) and the ground-state formula (step 9). Committee machines (step 33) wait, because the check on paper found a gap in the published proof. Independent tracks: the depth law for all initial weights (Phase 6), the risk of the lasso at every sparsity, convex risk minimization, DMFT for a fixed number of steps (step 38), and Montanari’s algorithm (M18).

**One caution.** The GLM formula took two days once it was started, because its tools were ready, and steps 8 and 79 took one evening. So the order of the work matters more than its size. One short step has waited since 30 December or longer: 74 (Boltzmann machines). Two others, 2 (interpolators above density 1) and 72 (Hopfield), were done on 2 January. Of the 40 commits since then, nine went to the GLM, eight to Telgarsky’s notes, and most of the others to the exercises of Boucheron, Lugosi and Massart. The exercises add little to the roadmap now. Give steps 81 to 83 priority over them.

**Code conventions apply to every phase.** Work follows `docs/portkey_autoformalization_prompt.md`.

- Generalize exactly where the proof stops using the model, putting model-free lemmas in `ForMathlib` and models as short instances.
- Keep one name per object, and name files and theorems by their content.
- Keep proofs under about 50 lines, split into the paper’s steps and written as `calc` computations.
- Audit each hypothesis against the source with the four questions: assumed by the source, needed, stronger or shorter, recorded.
- The axiom audit allows only `propext`, `Classical.choice` and `Quot.sound`, so `native_decide` is excluded.

The [M12/M14 plan](https://claude.ai/artifact/KVKLgjgjr8H4BunNq4KVNK) works these rules out for its targets: which lemmas go in `ForMathlib`, the file layout, theorem names and the hypotheses to remove.

**Update (23 Dec, evening).** Since 17 December: Panchenko’s Theorem 3.1 (M2, M4, M8), the Ising perceptron formula with its main extensions (M14), the exact AT line of SK (M12, M15), the Gardner formula on the sphere (M17), associative memories (M5), propagation of chaos (M6), AMP for Lipschitz denoisers (M7), and the first parts of M10 and M16. CI checks 87 headline theorems for non-standard axioms.

**Next steps.** See the to-do list near the top.

**Tasks from the Panchenko–Talagrand report** ([Panchenko's methods applied to Talagrand's models](https://claude.ai/artifact/fd91762d-a965-4d44-8315-31ce5f201a34), 16 Dec). Ordered as in the report; sizes as in the infrastructure table.

- [ ] **State Panchenko §3.2 for a general Hamiltonian (S–M; part of M4). Done 17 Dec in the general form; for the perceptron, what remains is to check that its perturbed free energy concentrates.** Prove the Ghirlanda–Guerra identities from the p-spin perturbation for any random Hamiltonian on {−1, +1}^N whose perturbed free energy concentrates, not for SK alone. Applied to Talagrand ch. 2, where concentration is already formalized, it gives ultrametricity of the perturbed perceptron Gibbs measure at every density and temperature.
- [x] **Close Talagrand §1.9 at h = 0 (S after M8; M15). Done 23 Dec.** Talagrand’s differentiability of the Parisi formula, ∂P/∂β = β(1 − ∫q² dζ), was formalized on 17 Dec; combine it with the Aizenman–Lebowitz–Ruelle bound already in LML: ζ\_P ≠ δ₀ for β > 1, so E⟨|R₁₂|⟩ stays away from 0.
- [ ] **Read the perceptron preprints and OpenAI’s Lean code (S).** Pick the cleanest upper-bound argument among Fu–Sohn, Chen–Mourrat and OpenAI. OpenAI’s spherical perceptron proof (about 71,000 lines) and Ising finiteness lemma (about 29,000 lines) use Lean v4.34.1 and Mathlib `d13f23b7`, and the spherical theorem assumes a Brownian measure as a hypothesis.
- [ ] **Ising perceptron Parisi formula for Talagrand’s class (2.7) (M14).** Done 22 Dec, for every measurable activation of linear growth; Talagrand’s class is a special case. In our searches we found no other Lean proof.
- [ ] **Compare with OpenAI’s machine-checked results (S–M).** The spherical perceptron (Talagrand ch. 3 with non-concave u) and the Mézard–Parisi formula for diluted even-arity models (Talagrand ch. 6) are already proved in Lean. Decide whether to port, restate against LML’s definitions, or cite.
- [ ] **Research Problems 2.5.5 and 2.5.6 in qualitative form (M).** Use Panchenko ch. 4 and Barbier–Panchenko–Sáenz; check first how much Bolthausen–Nakajima–Sun–Xu already proves.
- [ ] **Candidate new results (size open).** The V-statistics model at low temperature, and the assignment problem at every β (overlap concentration, corrected Thm 7.1.4 beyond small β). Run a targeted literature search before claiming novelty.
- [ ] **Zero-temperature perceptron log-count up to capacity (XL; after M14).** Talagrand’s Research Problem 2.1.1, part 2. The exchange of limits is done (hard constraints, 23 Dec), so the variational formula gives the log-count at every density. Left: show that it is replica symmetric for α < α\*, which means a concave activation.

**Milestones, in recommended order**

1. **M1. Close the Phase 1a gaps** (Phase 1a.2–1a.5): the a\_N → 1 limit, Lemma 1.7 for a random measure, X\_l integrability, and the interface check. Done 16 Dec.
2. **M2. Guerra RSB upper bound** for mixed p-spin (Phase 1b.1). Done 17 Dec.
3. **M3. Use the critical-path TauCeti tools** by direct import, now that LML depends on TauCeti: Gaussian integration by parts with singular covariance, and Talagrand and Hanson–Wright concentration (Poisson marking is already in LML). Check each one’s hypotheses at the point of use. Small; can run in parallel with other work. As of 22 Dec about 50 `ForMathlib` files import TauCeti, but none of these three is used there yet.
4. **M4. Ghirlanda–Guerra identities and ultrametricity** (Phase 1b.2–4), on LML's own point-process and Gaussian-concentration results; it does not wait on M3. The abstract half (Panchenko §§2.4–2.5) was done on 16 Dec; the model half (§3.2) was done on 17 Dec, stated for any random energy on a finite set, so it also covers the perceptron. `UltrametricEmbed` is ready.
5. **M5.** REM free energy and condensation (Phase 7.1), then dense associative memories (Phase 5b). **Done 23 Dec**, with the Lucibello–Mézard retrieval threshold and Demircigil’s capacities. Next: Biroli–Mézard speciation and collapse on TauCeti's Tweedie and score-diffusion results (Phase 7).
6. **M6. Quantitative propagation of chaos and transformer clustering** (Phase 8a, 8c). **Done 23 Dec** for Lipschitz interactions without noise, and for self-attention started in an open hemisphere. Left: noise, and other starting points.
7. **M7.** AMP state evolution (Phase 4.1). **Done 23 Dec** for Lipschitz denoisers and bounded signals: joint laws at finitely many times, side information, memory, matrix-valued iterates, rectangular matrices, and the Bayes-optimal case. Since 25 Dec also compressed sensing with a finite second moment, and the risk of the lasso when few coordinates are selected.
8. **M8. Parisi formula** (Phase 1b.5), with every ledger hypothesis it depends on discharged, its statement reviewed, and a clean CI axiom audit. Keystone. Formula done 17 Dec (Thm 3.1, all p ≥ 1, odd and even); review and audit still to do.
9. **M9. The deep-linear depth theorem, or the Paquette et al. phase diagram** (Phase 6). **Balanced weights done 24 Dec** (step 15). Next: all initial weights, then Gaussian weights in finite dimension (step 21).
10. **M10.** GLM replica formula (Phase 5). **Done 1 January 2027** for Gaussian designs, every measurable channel with bounded densities, and priors with a finite second moment, with the optimal errors for regular channels and the thresholds of the spiked matrix models. Left: the errors for every channel (step 83) and other designs (step 80).
11. **M11.** Rigorous DMFT (Phase 8d). Built on M7, whose joint law across iterations is now in LML. Split on 28 December: a fixed number of gradient descent steps (step 38), the end of training against the static formula (step 39), mini-batches and two-layer networks (step 40), and the rest (step 16).
12. **M12.** Lopatto's AT-line theorem. **Done 23 Dec**, for all real β and h with α ≤ 1, by Kusuoka–Nakajima’s route, with the O(1/N) rate and the central limit theorem of the overlap for h ≠ 0 and α < 1. Toninelli’s converse is done too, and the exact line for random fields. Lopatto’s own proof moves to M16.
13. **M13. The two-dimensional Ising model** (Phase 9.2–9.6). **Done 29 Dec in LML:** Onsager’s formula (26 Dec), the phase transition (step 24), sharpness (step 28), the exact critical point and Yang’s magnetization (step 29). Beyond the plane: continuity at β\_c for every d ≥ 2. Left: give the results to Tau Ceti (step 11).
14. **M14.** Ising perceptron Parisi formula (Phase 2/5). **Done 22 Dec**, for measurable f of linear growth, with OpenAI’s Theorems 8.3 and 8.5. Nine of twelve extensions done 23 Dec, among them hard constraints, random activations and certified capacity bounds. Left: replica symmetry for concave f, overlap gaps. Learning with labels was finished on 27 Dec, and random restricted Boltzmann machines on 29 Dec (step 30), the Hopfield model with Gaussian patterns the same day (step 57), and with random signs on 30 Dec (step 65). Two papers are ready to be written (M14/M12 plan).
15. **M15. Talagrand §1.9 at h = 0.** **Done 23 Dec:** δ₀ is a Parisi measure exactly when β² ≤ 1, and for β² > 1 the overlap stays away from every centre, uniformly in N.
16. **M16.** Structure of the Parisi measure (Phase 3b). **First part done 23 Dec:** the functional on general measures, its convexity, uniqueness of the minimizer, the first-order condition, and first facts about the support. Next: the ground-state formula, then the Parisi PDE. Lopatto’s own AT-line proof and the FRSB verification targets follow, as does the 2026 Hopfield preprint as a separate option (Phase 5b). Effort L–XL.
17. **M17. Gardner formula on the sphere** (Phase 2; Volume II, Theorem 8.4.1). **Done 23 Dec**, with failure probability K e^(−N/K), for independent sub-Gaussian entries such as signs, and with no solutions above the critical density (Conjecture 8.4.4). Reviewed. Left: negative thresholds from density 1 up to the critical one.
18. **M18. Montanari’s algorithm for the SK ground state** (Phase 4.2), under full replica symmetry breaking as a hypothesis. In LML: AMP with denoisers of the whole history, and the unique Parisi measure. To add: the zero-temperature functional, and regularity of the Parisi PDE. Effort L–XL.
19. **M19. The Edwards–Anderson model in large dimension** (Phase 3d). **Done 31 Dec:** distance to SK with a rate, and the limit of the link overlap (steps 67–70). Also done 31 Dec: power-law couplings (step 75) and the site overlap with a weak SK term (step 76).

Completed since 3 December: Curie–Weiss (old M3, first half), Talagrand ch. 3, 4 and 5, Talagrand ch. 6 apart from boundary cases (functional order parameter, replica-symmetric solution, Franz–Leone bound, continuous spins, concave Hamiltonians), Poisson–Dirichlet Ghirlanda–Guerra and uniqueness. Since 12 December: Krzakala–Zdeborová ch. 1 with the Curie–Weiss large-deviation principle, the evaluation (1.84) in Talagrand ch. 1, and Talagrand ch. 7 §§7.3–7.5 in part. Since 14 December: the three Phase 1a gaps, Panchenko §§2.4–2.5, the rest of Talagrand ch. 7 with the corrected Thm 7.1.4, and Krzakala–Zdeborová ch. 2–3. Since 16 December: Panchenko ch. 3–4 and Appendix A.1, including the Parisi formula. Since 22 December: M14 with most of its extensions, M12, M17, the cube formula at small density, the Hopfield free energy at small load, uniqueness of the Parisi measure, joint and rectangular AMP state evolution, and the spike-Wigner free-entropy and overlap limits.

**Errata found by the formalization.** These are research results in their own right: the table has the main ones. The blueprint has the complete lists, with a guide in `sec:sg:main-formulas`.

| Source | Book's claim | Finding | Lean status |
| --- | --- | --- | --- |
| Talagrand Thm 7.1.4, Eq. (7.13) | Free energy of the assignment problem equals −(1+α)∫log x dμ − ∫log x dν | False for every α > 0 and β ≤ α/4: it exceeds the annealed bound by at least 0.46. The telescoping drops the energy term e(β); the corrected formula subtracts it | Refutation formalized; corrected theorem proved for small β, with the energy limit |
| Talagrand Prop 1.9.5 (and Prop 1.9.7, Thm 1.9.6) | Holds for all β and h | The proof fails at h = 0, where Φ(0) = 0 gives a second fixed point. At h = 0 with q > 0 the claim says E⟨\|R₁₂\|⟩ stays away from 0 for β > 1, a Parisi-theory fact | The statement is true. The case h = 0 is proved from the Parisi formula and Toninelli’s theorem (M15, 23 Dec) |
| Panchenko Lemma 1.7, (1.102) | The reconstruction holds up to an orthogonal operator U | No map has the stated property if “orthogonal” means onto | Formalized up to an isometry, on any separable Hilbert space |
| Panchenko Thm 2.13, (2.116) | (2.115) equals (2.116) | False when the largest prescribed overlap occurs twice in the first replica’s row; the theorem is true and the proof is repaired with events {R ≥ t} | Formalized with the repaired proof |
| Talagrand Eqs. (5.69)–(5.80) | Error bound K/N | The argument gives K/√(N+1); a quadratic inequality recovers K/(N+1) in (5.83) | Formalized |
| Panchenko Theorem A.2 (Appendix A.1) | Cut-norm compactness for functions σ\_N(w, u, v) with a random parameter w | False as printed with a random parameter: a bounded sequence in L² need not have an almost-everywhere convergent subsequence, which the proof assumes before (A.27) | Counterexample formalized; the theorem is proved for functions of two variables, and Aldous–Hoover only by the method of §1.4 |
| Talagrand Vol. II, Thm 8.4.1 | K depends only on τ and α₀ | K must also depend on ε. For every τ ≥ 0 no constant serves all ε > 0, already for small M/N | Disproof formalized (24 Dec); the theorem is proved with K depending on ε |
| Panchenko (A.10) and (A.13) | Two forms of the cut norm are equal | They differ by a factor up to 4, and the factor 4 is attained | Formalized: the bound and the example |
| Loureiro’s thesis, Thm 2.3.2 (rates of random-features ridge regression) | The variance has a plateau for q ≥ 1, where p = Θ(n^q) | At p = n and ℓ > α the variance tends to infinity. At r = 1 and r = 1/2 the bias has an extra logarithm | Formalized (24 Dec): the rates away from these cases, and the divergence at p = n |
| Zavatone-Veth’s thesis, (D.112) | Kernel covariance of convolutional linear networks | False from depth two on: the two factors share their position shifts | Counterexample and the exact recursions formalized (24 Dec) |
| Talagrand (2.41) | The derivative of a cavity average has a term with coefficient −(n + 1) | The coefficient is −n | Explicit counterexample formalized (24 Dec) |

Loureiro’s notes have thirteen smaller misprints, listed in `Loureiro_plan.md`. The formula in (D.13)–(D.15) also lacks a factor 1/v in the exponent; the blueprint does not record this yet.

**Risks**

- *Parisi PDE analysis is heavy.* Mitigation: do everything possible with step-function ζ (already formalized via cascades) and pass to the limit only where a theorem requires it.
- *Stochastic calculus is only partly available.* TauCeti and LML have one-dimensional Itô calculus, with Girsanov’s theorem for general drifts since 29 December; multidimensional Itô calculus and SDE existence are missing. Mitigation: prefer discrete-time and fixed-time statements (empirical-score densities, discretized stochastic localization).
- *Preprints may be wrong.* For verification targets this is the point: record a failed formalization as a finding, with the step that fails.
- *Scope creep through Talagrand.* Do not formalize both Talagrand's and Panchenko's proofs of the Parisi formula.
- *TauCeti moves fast.* Names can change without deprecation and its Mathlib pin moves often. Mitigation: pin tagged releases only, keep all imports in `LML/ForTauCeti/`, and re-check hypotheses at each bump.

**Open-hypotheses ledger.** The repo proves conditional theorems when an external limit is missing. Track each hypothesis until something discharges it; the Phase 1 exit criterion needs the first three.

| Hypothesis | Where it is assumed | Expected to be discharged by |
| --- | --- | --- |
| Uniform a\_N → 1 convergence of F\_N on overlap matrices | Aizenman–Sims–Starr approximation (ch. 22) | Discharged 16 Dec |
| Lemma 1.7 for a random measure | Identifying the asymptotic overlap laws of G\_N and G′\_N | Discharged 16 Dec |
| X\_l integrability (Jensen–Hölder) | Parisi recursion, §2.4 | Discharged 16 Dec |
| Prop 1.9.5 at h = 0 (existence of lim ψ\_N(λ) was discharged 17 Dec) | Conditional Thm 1.9.6 (ch. 23) | Not by Volume I methods: the book's proof fails at h = 0 (see Errata). Lean statements now assume h ≠ 0; the h = 0 case was proved on 23 Dec from the Parisi formula (M15) |
| Real-moment limits | §1.13 replica computation | Open; low priority |
| Full replica symmetry breaking for SK | Montanari's algorithm (Phase 4.2) | Phase 3b verification targets, if the 2026 preprints hold |
| Numerical conditions of Ding–Sun and Huang | Ising-perceptron capacity (Phase 5) | Verified interval arithmetic |
| Boundary cases γ = 0 and p = 1; Exercise 6.5.2 in distributional form | Diluted SK Thms 6.4.13, 6.7.9, 6.7.13 and the Franz–Leone bound (ch. 28) | Open; low priority |
| Energy limit e(β) = lim E⟨βN c(N, σ(N))⟩ | Corrected Thm 7.1.4, assignment free energy (ch. 29) | Discharged 16 Dec for small β |

**Technical debt that gates tracks.**

- The 15 sorries in `Optimization/Renormalization/DeepLinear/` were cleared on 24 December, and the depth theorem for balanced weights (Phase 6) followed the same day.
- The 7 sorries in `gibbs-measure/Mathlib/` no longer gate Phase 9: TauCeti proves the DLR and Dobrushin material. Compare the statements, then remove the submodule rather than proving them.
- Gaussian integration by parts under C·e^(c‖y‖₁) growth only: generalize before Phases 3a, 5 (GLMs) and 5b (Hopfield free energy). Check TauCeti's singular-covariance IBP first.
- Book-form cascade statements skipped in ch. 22 ((2.59)–(2.60), Lemma 2.5 general exponents, Thm 2.11): backfill only if Phase 1b invokes them.
- 8 sorries in `Optimization/` on 26 December: 7 in `Renormalization/` and 1 in `NTK/`. Barron’s representation, the multivariate folklore bound and Leshno’s theorem (from Tau Ceti) were proved on 24 December, so `Approximation/` has none left. Those in ConvexOpt were closed on 23 December, and those in DeepLinear and `Depth/` on 24 December.
- Diluted SK Thm 6.4.8 and Lemma 6.4.9 are proved at rate N^(−1/2), where the book has K/N (K log N/N): sharpen only if a later phase needs the rate.
- The status remark `rem:sg-tal:diluted-status` still lists §§6.3–6.7 as next: refresh it.
- The status remark `rem:inference-zk:status` still describes only the introduction, chapters 1–3 and §4.1, although the chapter now reaches chapter 9 of the notes: refresh it.

**Out of scope as theorems.** Field-theory (DMFT) derivations, replica calculations, and empirical results such as fitted scaling laws, precision scaling laws and CompleteP's compute savings. For these, formalize the definitions and state the predictions as `Prop`-valued conjectures, so later rigorous work has a precise target.

## Sources

**The blueprint**

- [Lean Machine Learning blueprint](https://anhhuyalex.github.io/LML/blueprint/)
- LML status report at commit `b6a17162` (12 December 2026, Alex Nguyen's internal report): commit delta since `412451bc`, chapter 5–6 completion and axiom audit, remaining sorries.
- Local check of the LML repository at commit `9ac9c5ed` (14 December 2026): file, line and sorry counts, leanok marks per blueprint chapter, TauCeti citations, and the Panchenko diff since `412451bc`.
- Local check of the LML repository at commit `76dfdf54` (16 December 2026): the 120 commits since `9ac9c5ed`, file and sorry counts, leanok marks per blueprint chapter, and the status and errata remarks of the Panchenko, Talagrand ch. 7 and Krzakala–Zdeborová chapters.
- [Panchenko's methods applied to Talagrand's models](https://claude.ai/artifact/fd91762d-a965-4d44-8315-31ce5f201a34) (16 December 2026), with the 2026 perceptron literature and the coverage of OpenAI's Lean code.
- Local check of the LML repository at commit `55f2db57` (17 December 2026): the 39 commits since `76dfdf54`, the Panchenko chapter (312 of 312 statements, status and errata remarks), and file and sorry counts.
- Local check of the LML repository at commit dfb33397 (23 December 2026): the 23 commits since ab56f887, the main statements of M7, M12, M14 and the spike-Wigner limits read in Lean, statement counts per chapter, and file and sorry counts. Nothing was compiled.

**Phases 1–2**

- [Panchenko, The Sherrington–Kirkpatrick Model (Springer, 2013)](https://link.springer.com/978-1-4899-9373-1)
- [Panchenko, Introduction to the SK model (CDM 2014)](https://arxiv.org/abs/1412.0170)
- [Talagrand, Mean Field Models for Spin Glasses, Vol. II](https://link.springer.com/book/10.1007/978-3-642-22253-5)
- [*How abundant are good interpolators?* (2026 preprint)](https://arxiv.org/abs/2606.06469)

**Phase 3**

- [Domínguez & Mourrat, Hamilton–Jacobi approach (book)](https://arxiv.org/abs/2311.08976)
- [Mourrat, Parisi's formula is a Hamilton–Jacobi equation in Wasserstein space](https://arxiv.org/abs/1906.08471)
- [Chen & Xia, Hamilton–Jacobi equations from mean-field spin glasses](https://arxiv.org/abs/2201.12732)
- [Auffinger, Chen & Zeng, infinite-step RSB at zero temperature (CPAM 2020)](https://arxiv.org/abs/1703.06872)
- [Zhou, FRSB at low temperature (2025)](https://arxiv.org/abs/2504.00269)
- [Lopatto, Full RSB in the SK model (2026)](https://arxiv.org/abs/2607.11756)
- [Okuyama & Ohzeki, Spin-glass phase with long-range interactions (2026)](https://arxiv.org/abs/2612.40486)
- [Marinari, Mourrat & Parisi, The Edwards–Anderson model in large dimension (2026)](https://arxiv.org/abs/2612.39737)
- [Aronow, Lopatto, Marinari & Parisi, The local overlap law for the Edwards–Anderson model in high dimension (2026)](https://arxiv.org/abs/2612.47098)
- [Goel, Parisi’s replica symmetry breaking proved for fixed-range spin glasses in high dimensions (2026)](https://zenodo.org/records/25542422)
- [Mori, Instability of the mean-field states and generalization of phase separation in long-range interacting systems (2011)](https://arxiv.org/abs/1106.4920)
- [Okuyama & Ohzeki, Mean-field theory is exact for Ising spin glass models with Kac potential in non-additive limit on Nishimori line (2023)](https://arxiv.org/abs/2301.13051)
- [Franz & Toninelli, The Kac limit for finite-range spin glasses (2004)](https://arxiv.org/abs/cond-mat/0310356)
- [Aronow & Lopatto, Quantitative Parisi formulas and fluctuations in the Sherrington–Kirkpatrick model (2026)](https://arxiv.org/abs/2609.09103)
- [Aronow & Lopatto, Overlap structure of mixed even p-spin models (2026)](https://arxiv.org/abs/2609.17442)
- [Panchenko, A note on Talagrand’s positivity principle (2007)](https://arxiv.org/abs/0708.2453)
- [Lopatto, Replica symmetry up to the AT line (2026)](https://arxiv.org/abs/2604.11921)
- [H.-B. Chen, FRSB at zero temperature (2026)](https://arxiv.org/abs/2607.18032)
- [Subag, Free energy landscapes in spherical spin glasses](https://arxiv.org/abs/1804.10576)

**Phase 4**

- [Montanari, Optimization of the SK Hamiltonian](https://arxiv.org/abs/1812.10897)
- [El Alaoui, Montanari & Sellke, Optimization of mean-field spin glasses](https://arxiv.org/abs/2001.00904)
- [Huang & Sellke, Tight Lipschitz hardness](https://arxiv.org/abs/2110.07847)
- [Gamarnik, The overlap gap property (PNAS 2021)](https://arxiv.org/abs/2109.14409)
- [El Alaoui, Montanari & Sellke, Sampling via stochastic localization](https://arxiv.org/abs/2203.05093)
- [Montanari, Optimization of random cost functions and statistical physics (survey)](https://arxiv.org/abs/2401.11348)

**Phase 5**

- [Barbier et al., Optimal errors and phase transitions in GLMs (PNAS 2019)](https://arxiv.org/abs/1708.03395)
- [Talagrand, Rigorous results for the Hopfield model (PTRF 1998)](https://link.springer.com/article/10.1007/s004400050148)
- [Ding & Sun, Capacity lower bound for the Ising perceptron](https://dspace.mit.edu/handle/1721.1/164235)
- [Huang, Capacity threshold for the Ising perceptron](https://arxiv.org/abs/2404.18902)
- [Verification of the outstanding numerical conditions (2026)](https://arxiv.org/abs/2607.11010)
- [Bolthausen, Nakajima, Sun & Xu, Gardner formula at small densities](https://arxiv.org/abs/2111.02855)
- [Gamarnik, Kızıldağ, Perkins & Xu, symmetric binary perceptron](https://arxiv.org/abs/2203.15667)
- [Maillard et al., Bayes-optimal extensive-width network](https://arxiv.org/abs/2408.03733)

**Added 23 December**

- [A. Jagannath, I. Tobasco, Some properties of the phase diagram for mixed p-spin glasses](https://arxiv.org/abs/1504.02731), for the first-order condition
- [Parisi measure of the Sherrington–Kirkpatrick model with external field](https://arxiv.org/abs/2610.00127)
- [F. Camilli, P. Contucci, E. Mingione, The replica-symmetric formula for the Shcherbina–Tirozzi model](https://arxiv.org/abs/2612.04291)
- [Y. Shmalo, The storage capacity of the Ising perceptron: verification of the outstanding numerical conditions](https://arxiv.org/abs/2607.11010)
- [Y. Shmalo, The Ising perceptron at nonzero margin](https://zenodo.org/records/24147531)

**Phase 5b (Hopfield and dense associative memories)**

- [Demircigil et al., On a model of associative memory with huge storage capacity](https://arxiv.org/abs/1702.01929)
- [Lucibello & Mézard, The exponential capacity of dense associative memories (PRL 2024)](https://arxiv.org/abs/2304.14964)
- [Achilli et al., Capacity of modern Hopfield networks under the data manifold hypothesis](https://arxiv.org/abs/2503.09518)
- [Mézard, Mean-field message-passing equations in the Hopfield model (PRE 2017)](https://arxiv.org/abs/1608.01558)
- [Negri et al., Storage and learning phase transitions in the random-features Hopfield model (PRL 2023)](https://arxiv.org/abs/2303.16880)
- [Kalaj et al., Random features Hopfield networks generalize retrieval to unseen examples](https://arxiv.org/abs/2407.05658)
- [Ambrogioni, Generative diffusion models are associative memory networks (Entropy 2024)](https://arxiv.org/abs/2309.17290)
- [Pham et al., Memorization to generalization: diffusion models from associative memory](https://arxiv.org/abs/2505.21777)
- [Fachechi et al., The thermodynamic limit in mean field neural networks (2024)](https://arxiv.org/abs/2409.10145)
- [Ali, Boursier, Chen, Ho, Issa & Mourrat, Free energy of the Hopfield model (2026)](https://arxiv.org/abs/2611.03306)
- [Camilli, Contucci & Mingione, The solution of the Hopfield model with Gaussian patterns (2026)](https://arxiv.org/abs/2610.32618)

**Phase 5d (restricted Boltzmann machines)** — all stored papers are in `docs/literature/Restricted_Boltzmann_machines`

- [Barra, Genovese & Guerra, Equilibrium statistical mechanics of bipartite spin systems (2011)](https://arxiv.org/abs/1012.1261)
- [Barra et al., Phase transitions in RBMs with generic priors (2017)](https://arxiv.org/abs/1612.03132)
- [Boursier & Mourrat, Non-convex multi-species Ising spin glasses with external fields (2026)](https://arxiv.org/abs/2610.18350)
- [Boursier, Chen, Ho, Issa & Mourrat, Free energy of non-convex vector spin glasses (2026)](https://arxiv.org/abs/2610.18744)
- [Alberici et al., The deep Boltzmann machine on the Nishimori line (2021)](https://arxiv.org/abs/2012.13987)
- [Xu, Krzakala & Zdeborová, Learning with RBMs (2025)](https://arxiv.org/abs/2505.18046)
- [Bresler, Koehler, Moitra & Mossel, Learning RBMs via influence maximization (2018)](https://arxiv.org/abs/1805.10262)
- [Feng, Guo & Yang, Rapid mixing in positively weighted RBMs (2026)](https://arxiv.org/abs/2604.00963)
- [Montúfar & Ay, Refinements of universal approximation results (2010)](https://arxiv.org/abs/1005.1593)

**Phase 5e (two-layer networks)** — all stored papers are in `docs/literature/Two_layer_networks`

- [Aubin et al., The committee machine (2018)](https://arxiv.org/abs/1806.05451)
- [Barbier, Overlap matrix concentration in optimal Bayesian inference (2020)](https://arxiv.org/abs/1904.02808)
- [Xu, Maillard, Zdeborová & Krzakala, Fundamental limits of matrix sensing (2025)](https://arxiv.org/abs/2503.14121)
- [Stojnic, Capacity of the treelike sign perceptrons (2023)](https://arxiv.org/abs/2312.08244)
- [Du & Lee, Over-parametrization in networks with quadratic activation (2018)](https://arxiv.org/abs/1803.01206)
- [Veiga et al., Phase diagram of SGD in high-dimensional two-layer networks (2022)](https://arxiv.org/abs/2202.00293)
- [Abbe, Boix-Adserà & Misiakiewicz, Leap complexity (2023)](https://arxiv.org/abs/2302.11055)
- [Bruna & Hsu, Survey on algorithms for multi-index models (2025)](https://arxiv.org/abs/2504.05426)
- [Mei, Misiakiewicz & Montanari, Dimension-free bounds and kernel limit (2019)](https://arxiv.org/abs/1902.06015)

**Phase 6**

- [Paquette et al., 4+3 phases of compute-optimal scaling laws](https://arxiv.org/abs/2405.15074)
- [Watanabe, Karakida & Teramae, depth in deep linear networks (2026)](https://arxiv.org/abs/2610.35514)
- [Ben Arous, Gheissari & Jagannath, effective dynamics of SGD](https://arxiv.org/abs/2206.04030)
- [Mei, Montanari & Nguyen, mean-field view of two-layer networks](https://arxiv.org/abs/1804.06561)
- [Lu et al., in-context learning by linear attention](https://arxiv.org/abs/2405.11751)
- [Bordelon & Pehlevan, self-consistent dynamical field theory](https://arxiv.org/abs/2205.09653)
- [Bordelon, Atanasov & Pehlevan, dynamical model of scaling laws](https://arxiv.org/abs/2402.01092)
- [Bordelon, Atanasov & Pehlevan, feature learning and scaling laws](https://arxiv.org/abs/2409.17858)
- [Bordelon, Letey & Pehlevan, scaling laws for in-context regression](https://arxiv.org/abs/2510.01098)
- [Cui, Behrens, Krzakala & Zdeborová, positional vs semantic attention](https://arxiv.org/abs/2402.03902)
- [Cheng & Montanari, Dimension free ridge regression (Ann. Statist. 2024)](https://arxiv.org/abs/2210.08571)
- [Misiakiewicz & Saeed, A non-asymptotic theory of kernel ridge regression (2024)](https://arxiv.org/abs/2403.08938)
- [Defilippis, Loureiro & Misiakiewicz, dimension-free deterministic equivalents and scaling laws for random feature regression (NeurIPS 2024)](https://arxiv.org/abs/2405.15699)
- [Wu, Chen, Misiakiewicz & Mondelli, improved scaling laws via weak-to-strong generalization in RFRR (ICML 2026)](https://arxiv.org/abs/2603.05691)
- [Wu, Chen, Misiakiewicz & Mondelli, when do data mixtures improve scaling laws? (2026)](https://arxiv.org/abs/2609.38011)
- [Letey, Rysmakhanov, Lu, Pehlevan & Zavatone-Veth, what can linear attention learn from nonlinear teachers in-context? (2026)](https://arxiv.org/abs/2610.10761)
- [Rysmakhanov, Letey, Lu, Zavatone-Veth & Pehlevan, in-context classification with linear attention and softmax readout (2026)](https://arxiv.org/abs/2610.17061)

**Phase 6, learning mechanics** — stored papers are in `docs/literature/Learning_mechanics`

- [Reflections on one year of learning mechanics (2026)](https://learningmechanics.pub/reflections-2026/)
- [Liu, Liu, Pehlevan & Gore, Universal one-third time scaling (2026)](https://arxiv.org/abs/2602.03685)
- [Tsiolis et al., SGD in multiclass logistic regression (2026)](https://arxiv.org/abs/2609.07868)
- [Schaeffer et al., How do large language monkeys get their power (laws)? (2025)](https://arxiv.org/abs/2502.17578)
- [Defilippis et al., Scaling laws and spectra of shallow networks (2025)](https://arxiv.org/abs/2509.24882)
- [Mossel, Survey: information flow on trees (2004)](https://arxiv.org/abs/math/0406446)
- [Cagnetta et al., The random hierarchy model (2023)](https://arxiv.org/abs/2307.02129)
- [Ren, Dandi, Krzakala & Lee, Provable learning of random hierarchy models (2026)](https://arxiv.org/abs/2601.19756)
- [Garnier-Brun, Kulka & Lucibello, Linear classification on hierarchical tree data (2026)](https://arxiv.org/abs/2611.28824)
- [Berthier, Incremental learning in diagonal linear networks (2022)](https://arxiv.org/abs/2208.14673)
- [Pesme & Flammarion, Saddle-to-saddle dynamics in diagonal linear networks (2023)](https://arxiv.org/abs/2304.00488)
- [Zhang, Saxe & Latham, Saddle-to-saddle dynamics across architectures (2025)](https://arxiv.org/abs/2512.20607)
- [Furman et al., Benign loss landscapes can coexist with worst-case hardness (2026)](https://arxiv.org/abs/2609.13057)
- [Wortsman & Loureiro, Kernel ridge regression under power-law data (2025)](https://arxiv.org/abs/2510.04780)
- [Karkada et al., Predicting kernel regression learning curves (2025)](https://arxiv.org/abs/2510.14878)
- [Dandi et al., Neural low-degree filtering (2026)](https://arxiv.org/abs/2605.13612)
- [Hunt et al., Generalization phase transitions in Bayesian diffusion models (2026)](https://arxiv.org/abs/2607.08041)
- [Jacot, Deep learning as a convex paradigm of computation (2025)](https://arxiv.org/abs/2511.20888)
- [Learning mechanics, the twelve open directions](https://learningmechanics.pub/openquestions)
- [Michaud et al., The quantization model of neural scaling (2023)](https://arxiv.org/abs/2303.13506)
- [Ren, Nichani, Wu & Lee, Emergence and scaling laws in SGD learning (2025)](https://arxiv.org/abs/2504.19983)
- [Ben Arous, Gheissari & Jagannath, Online SGD on non-convex losses (2020)](https://arxiv.org/abs/2003.10409)
- [Hsu, Dimension lower bounds for linear approaches (2025)](https://arxiv.org/abs/2508.13346)
- [Saxe, McClelland & Ganguli, Exact solutions of deep linear networks (2013)](https://arxiv.org/abs/1312.6120)
- [Jacot et al., Saddle-to-saddle dynamics in deep linear networks (2021)](https://arxiv.org/abs/2106.15933)
- [Liu, Liu & Gore, Superposition yields robust neural scaling (2025)](https://arxiv.org/abs/2505.10465)
- [Cohen, Damian et al., Central flows (2024)](https://arxiv.org/abs/2410.24206)

**Phase 7**

- [Biroli & Mézard, Kernel density estimators in large dimensions](https://arxiv.org/abs/2408.05807)
- [Achilli et al., memorization under the manifold hypothesis](https://arxiv.org/abs/2502.09578)
- [Biroli & Mézard, Generative diffusion in very large dimensions](https://arxiv.org/abs/2306.03518)
- [Biroli, Bonnaire, De Bortoli & Mézard, Dynamical regimes of diffusion models](https://arxiv.org/abs/2402.18491)
- [Bonnaire, Urfin, Biroli & Mézard, Why diffusion models don't memorize](https://arxiv.org/abs/2505.17638)
- [Urfin, Bonnaire, Biroli & Mézard, First learn, then memorize](https://arxiv.org/abs/2609.35377)
- [Achilli, Benedetti, Biroli & Mézard, speciation with general class structure](https://arxiv.org/abs/2602.04404)
- [Garnier-Brun, Mézard, Moscato & Saglietti, How transformers learn structured data](https://arxiv.org/abs/2408.15138)

**Phase 8**

- [Chaintron & Diez, Propagation of chaos: a review of models, methods and applications](https://arxiv.org/abs/2106.14812)
- [Chizat & Bach, Global convergence via optimal transport (NeurIPS 2018)](https://arxiv.org/abs/1805.09545)
- [Rotskoff & Vanden-Eijnden, Neural networks as interacting particle systems](https://arxiv.org/abs/1805.00915)
- [Lacker, Hierarchies, entropy, and quantitative propagation of chaos](https://arxiv.org/abs/2105.02983)
- [Lacker & Le Flem, Sharp uniform-in-time propagation of chaos (PTRF 2023)](https://doi.org/10.1007/s00440-023-01192-x)
- [Suzuki, Nitanda & Wu, Uniform-in-time propagation of chaos for mean-field Langevin (ICLR 2023)](https://iclr.cc/virtual/2023/poster/10723)
- [Chen, Ren & Wang, Uniform-in-time propagation of chaos for mean field Langevin dynamics](https://arxiv.org/abs/2212.03050)
- [Lacker, Yeung & Zhou, Non-exchangeable diffusions via first-passage percolation](https://arxiv.org/abs/2409.08882)
- [Geshkovski, Letrouit, Polyanskiy & Rigollet, A mathematical perspective on Transformers](https://arxiv.org/abs/2312.10794)
- [Geshkovski, Koubbi, Polyanskiy & Rigollet, Dynamic metastability in the self-attention model](https://arxiv.org/abs/2410.06833)
- [Bruno, Pasqualotto & Agazzi, Meta-stable clustering in mean-field transformers (ICLR 2025)](https://arxiv.org/abs/2410.23228)
- [Rigollet, The Mean-Field Dynamics of Transformers (2025)](https://arxiv.org/abs/2512.01868)
- [Gerbelot et al., Rigorous DMFT for stochastic gradient descent methods](https://arxiv.org/abs/2210.06591)
- [Celentano, Cheng & Montanari, The high-dimensional asymptotics of first order methods with random data](https://arxiv.org/abs/2112.07572)
- [Bosch, A frozen Gaussian comparison for high-dimensional training dynamics (2026)](https://arxiv.org/abs/2612.20275), with Lean code
- [Liang, Sen & Sur, Langevin dynamics in spiked matrix models](https://arxiv.org/abs/2204.04476)
- [Ben Arous & Guionnet, Symmetric Langevin spin glass dynamics (AoP 1997)](https://projecteuclid.org/euclid.aop/1024404517)
- [Guionnet, Averaged and quenched propagation of chaos for spin glass dynamics (PTRF 1997)](https://link.springer.com/doi/10.1007/s004400050130)
- [Ben Arous, Dembo & Guionnet, Cugliandolo–Kurchan equations for spin-glass dynamics](https://arxiv.org/abs/math/0409273)
- [Dembo, Lubetzky & Zeitouni, Universality for Langevin-like spin glass dynamics](https://arxiv.org/abs/1911.08001)

**Phase 9**

- [Baxter, Onsager and Kaufman's calculation of the spontaneous magnetization](https://arxiv.org/abs/1103.3347)
- [Duminil-Copin, 100 years of the (critical) Ising model on the hypercubic lattice (ICM 2022)](https://arxiv.org/abs/2208.00864)
- [Kardar, MIT 8.334 lecture: critical behavior of the 2D Ising model](https://www.mit.edu/~8.334/lectures/lec19.pdf)
- [Yang, The spontaneous magnetization of a two-dimensional Ising model (1952)](https://doi.org/10.1103/PhysRev.85.808)
- [Kauers & Zeilberger, A simple re-derivation of Onsager's solution](https://arxiv.org/abs/1805.09057)
- [Lean evaluation problem: Onsager's 2D Ising phase transition](https://lean-lang.org/eval/problems/ising_2d_phase_transition/)
- [Atlas library (Meta): Onsager’s solution and the Ising model in Lean 4](https://github.com/facebookresearch/atlas-lean)
- [Li, Li, Qi & Sun, An exact solution to the three-dimensional Ising model: the arithmetic construction (2026)](https://arxiv.org/abs/2612.31314)
- [Li, Li, Qi & Sun, Differential transcendence and non-holonomicity of the three-dimensional Ising model (2026)](https://arxiv.org/abs/2612.02396)
- [Lean 4 Ising model project](https://phasetr.github.io/ising-model/)
- [Smirnov, Holomorphic fermions in the Ising model (Annals 2010)](https://annals.math.princeton.edu/2010/172-2/p15)
- [Chelkak & Smirnov, Universality in the 2D Ising model](https://arxiv.org/abs/0910.2045)
- [Duminil-Copin & Smirnov, Conformal invariance of lattice models (lecture notes)](https://arxiv.org/abs/1109.1549)
- [Chelkak, Ising model and s-embeddings of planar graphs](https://arxiv.org/abs/2006.14559)
- [Mahfouf, From the planar Ising model to quasiconformal mappings](https://arxiv.org/abs/2512.20361)
- [Park, Conformal invariance of FK-Ising on Lorentz-maximal s-embeddings](https://arxiv.org/abs/2512.10142)
- [Aizenman & Duminil-Copin, Marginal triviality of critical 4D Ising (Annals 2021)](https://annals.math.princeton.edu/2021/194-1/p03)
- [One-arm exponents of the high-dimensional Ising model](https://arxiv.org/abs/2510.23423)
- [Upper and lower bounds for the critical point of the 3D Ising model (2026 preprint)](https://arxiv.org/abs/2611.31872)
- [Cavity method: message passing from a physics perspective (TAP and the Onsager reaction term)](https://arxiv.org/abs/1409.3048)

**Dependency strategy (TauCeti)**

- [Tau Ceti use case](https://lean-lang.org/use-cases/tau-ceti), Lean FRO (contributed by Kim Morrison): goals, human roadmaps, relation to Mathlib.
- [TauCeti on Reservoir](https://reservoir.lean-lang.org/@TauCetiProject/TauCeti): repositories, review process, Mathlib bumps, axiom audits, licence, tagged releases for downstream use.
- TauCeti audit of the LML roadmap (9 December 2026, Alex Nguyen's internal report): library inventory and toolchain versions used in the infrastructure table.
