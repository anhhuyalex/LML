# Plan for step 75: Mori’s conjecture on long-range spin glasses

*Synced on 2 January 2027 with the Claude Doc https://claude.ai/artifact/S3yXUw2kRwyJEy9qMficmS*

The conjecture follows from LML’s comparison theorem in about one page, with an explicit rate. It is not a new theorem: at least three works of June to December 2026 already imply the limit, although none that we read names Mori. LML has a short Lean proof with a rate since 31 December. It is a corollary, not a paper of its own.

## The conjecture

**Model.** Put N = Lᵈ spins ±1 on a torus of side L in dimension d. The couplings are independent centred Gaussians. The variance between the sites x and y is β² w(x − y), where w(x) is proportional to |x|^(−α) and w sums to 1. So every spin sees the same total variance β², whatever α is. For α = 0 this is the SK model.

**Statement.** For 0 ≤ α < d the free energy per spin converges to that of SK as L → ∞, at every temperature and in every dimension.

**Convention.** Physicists use the exponent σ of the coupling itself: J is of size |x|^(−σ), so its variance decays with α = 2σ. Mori’s condition is σ < d/2 in the abstract calculation and σ ≤ d/2 in the text. In our notation this is α < d or α ≤ d. This plan covers both.

**Why α = d is the border.** The sum of |x|^(−α) over the lattice diverges exactly for α ≤ d. Then the normalization makes every single coupling vanish as L → ∞, and each spin interacts weakly with very many others. For α > d the nearest neighbours keep a fixed share of the variance, so the model is no longer of mean-field type.

**Why Mori believed it.** With n replicas and an integer n, the average of Zⁿ is the partition function of a model without disorder. Its spins are the vectors of products of two replicas, and its interaction is w ≥ 0. Mori had shown that such ferromagnetic models have exactly the mean-field free energy if the interaction is non-additive. The step from integer n to n → 0 is the replica method, so this is not a proof.

**Why it was hard to prove.** The usual interpolation gives one inequality for every w. The other one needs w to be positive semidefinite, that is, to have a Fourier transform ≥ 0. For power laws on a torus this is known for d = 1, by convexity. In d ≥ 2 it can fail.

## What is already known

The limit for every α ≤ d follows from two recent works on general variance matrices, and for α < d also from a third. None of them mentions Mori or power laws in the parts we read. All three are unrefereed. Write s = Σ w(x)² for the sum of the squared variances at one site.

| Work | What it proves | What it gives for power laws |
| --- | --- | --- |
| [Aronow, Lopatto, Marinari and Parisi](https://arxiv.org/abs/2612.47098), 29 December 2026, Theorem 3.1 | SK limit at every temperature if the row sums tend to 1 and s → 0, both in the mean, with bounded row sums; also with a Gaussian random field | Every α ≤ d, with no rate |
| [Goel](https://zenodo.org/records/25542422), 17 to 22 December 2026, with a Lean companion (summary read only) | SK limit for every symmetric stochastic variance matrix whose largest entry tends to 0 | Every α ≤ d; no rate stated in the summary |
| [Chen, Issa and Mourrat](https://arxiv.org/abs/2606.16636), June 2026, Corollary 9.4 | Balanced models with finitely many species have the free energy of one species | α < d, after cutting the torus into blocks (see below); no rate |
| [Marinari, Mourrat and Parisi](https://arxiv.org/abs/2612.39737), 23 December 2026, Theorem 1.2 | Distance of order z^(−1/5) on vertex-transitive graphs of degree z | The method; equal variances on the edges only |
| [Okuyama and Ohzeki](https://doi.org/10.1088/1751-8121/ace6e4), 2023 | Mori’s conjecture on the Nishimori line; for centred couplings at β < 1, or if w has a Fourier transform ≥ 0 | d = 1 at every temperature; d ≥ 2 left open for β ≥ 1 |
| [Hachem](https://arxiv.org/abs/2604.25535), April 2026 | High temperature (β² < log 2), for general variance matrices with small entries | Every α ≤ d at high temperature |
| [Bates and Sohn](https://arxiv.org/abs/2507.06522), 2025 | One inequality for balanced models with several species, without convexity | One of the two bounds |

**The block argument for α < d** is our remark, on paper. For α < d the rescaled function w is integrable on the unit cube. So it can be replaced by its averages over finitely many equal cubes, with a small error in L¹. This changes the free energy by at most β²/4 times that error. The new model has finitely many species of equal size and is balanced, so Corollary 9.4 applies. At α = d the argument fails, because all the mass concentrates near x = 0 after rescaling.

**Older work to cite.** [Mori 2011](https://doi.org/10.1103/PhysRevE.84.031128) for the conjecture, and [Mori 2010](https://doi.org/10.1103/PhysRevE.82.060103) (not read in full) for ferromagnets. [Wittmann and Young 2012](https://doi.org/10.1103/PhysRevE.85.041104) test it by simulations in one dimension. [Kotliar, Anderson and Stein 1983](https://doi.org/10.1103/PhysRevB.27.602) (not read in full) introduced the one-dimensional model. For the Kac limit, where the range grows after the volume: [Fröhlich and Zegarlinski 1987](https://doi.org/10.1007/BF01225372), [Bovier 1998](https://doi.org/10.1023/A:1023064826485), [Guerra and Toninelli 2003](https://doi.org/10.1088/0305-4470/36/43/022), [Franz and Toninelli 2004](https://doi.org/10.1103/PhysRevLett.92.030602) (none of the four read in full).

## The proof with LML’s tools

Theorems A and B and the limit are in Lean since 31 December (`SpinGlasses/EdwardsAnderson/VarianceComparison.lean` and `LongRange.lean`).

**The idea.** Compare w with the constant matrix 1/N of SK along a straight line. The derivative of the free energy is a trace of (w − 1/N) against the covariance matrix V of the site overlaps. LML shows that V is at most a constant times the identity, up to a small error, once a weak auxiliary field is added. So no single direction carries much. Only the few large eigenvalues of w could matter, namely the slow Fourier modes, and they are too few. The sign of the eigenvalues plays no role, which is why positivity is not needed.

**Theorem A (general variances).** Let w ≥ 0 be symmetric with rows of sum 1, invariant under a transitive group of permutations of the N sites. Then the free energy per spin differs from that of SK with N spins by at most (1 + 4β²) s^(1/5), for every β.

1. `abs_integral_log_sub_le_of_diagonalization` gives the bound η + (β²/4)(13/K + B) for all η > 0 and integers K ≥ 1. Here B bounds N⁻¹ Σ |lᵢ| uᵢ over the eigenvalues lᵢ of w, for all weights 0 ≤ uᵢ ≤ 5K²/(2η) with sum at most N.
2. Since Σ lᵢ² = tr w² = N s, the Cauchy–Schwarz inequality gives B = √(5K² s/(2η)).
3. Put x = s^(−1/5), which is at least 1. Take η = 1/x and K = ⌈x⌉, and let r = K/x, so 1 ≤ r ≤ 2. Then 13/K + B = (13/r + √2.5 r)/x ≤ 16/x. This is the claim.

**Theorem B (power laws).** Let 0 ≤ α ≤ d and L ≥ 3, and let w(x) be proportional to |x|^(−α) on the torus of side L. The distance to SK is at most (1 + 4β²) (d^(d/2) / log(⌊L/2⌋ + 1))^(1/5). The bound is the same for all α in \[0, d\].

1. Since w sums to 1, s is at most the largest value of w. That value is at most 1/S(α), where S(α) is the sum of |x|^(−α) over the torus without 0.
2. All distances are at least 1, so S(α) ≥ S(d) for α ≤ d.
3. For 1 ≤ r < L/2 there are at least r^(d−1) sites with largest coordinate r. Their Euclidean norm is at most √d · r. So S(d) ≥ d^(−d/2) Σ 1/r ≥ d^(−d/2) log(L/2).

**Better rates for a fixed α.** With N = L^d, s is of order 1/N for α < d/2, (log N)/N for α = d/2, N^(−2(1−α/d)) for d/2 < α < d, and (log N)^(−2) for α = d. We checked these orders numerically for d = 1, 2, 3. For α > d, s stays away from 0, and the method says nothing.

**With the Parisi formula,** which is in LML, the free energy tends to the Parisi value for every α ≤ d.

## Steps in Lean

Steps 1 to 3 were the goal and are done since 31 December 2026. The rest is optional, a day or so each. Main file: `SpinGlasses/EdwardsAnderson/LongRange.lean`.

- [x] **1. Theorem A (S).** **Done 31 December**: `abs_integral_log_sub_le_rpow_sum_sq` and, with traces of powers, `abs_integral_log_sub_le_trace_pow`. The theorem for graphs is a case of it. Generalize `abs_edwardsAndersonFreeEnergy_sub_top_le_trace_pow` and `…_rpow_degree` from graphs to a function w on unordered pairs. The proofs carry over. The lemma for the choice of K must hold for real x ≥ 1, not only for x = z^(1/5) with an integer z. The theorem for graphs becomes the case s = 1/z.
- [x] **2. The sums over the torus (S).** **Done 31 December** for the sup norm (`ForMathlib/Combinatorics/TorusShellSum.lean`): the sum of |x|^(−α) is at least log(⌊L/2⌋ + 1) for α ≤ d. The lower bound S(d) ≥ d^(−d/2) log(L/2), by counting sites with a given largest coordinate. For the statement, use the sup norm or the Euclidean norm of the representative closest to 0.
- [x] **3. Theorem B and the limit (S).** **Done 31 December**: `abs_integral_log_torus_sub_le` and `tendsto_integral_log_torus_parisiInfimum`, and Theorem B with the Euclidean distance, `abs_integral_log_torus_euclidean_sub_le` (with log(⌊L/2⌋ + 1) instead of log(L/2), for L ≥ 2), for all variances proportional to a function f with 0 ≤ f ≤ M and f(x) ≥ c |x|^(−α) in the sup norm. The bound is (1 + 4β²) (M / (c log(⌊L/2⌋ + 1)))^(1/5). For the Euclidean norm take c = d^(−d/2) and M = 1; this is `abs_integral_log_torus_euclidean_sub_le`. The better rates are also not written out (step 8). The files are not called `PowerLaw.lean`, because the general theorems are for any finite group. The explicit bound, uniform in α ∈ \[0, d\], then convergence to the Parisi value. Name it after the statement and cite Mori in the docstring, with the works in the table above.
- [ ] **4. The weighted link overlap (S).** The mean of Σ w(x − y) q(x) q(y) / N, where q(x) is the overlap at x, tends to ∫ q² dζ. The proof is that of `tendsto_edwardsAndersonLinkOverlap`, by the derivative in β.
- [ ] **5. Other laws of the couplings (S).** Replace the Gaussians by any centred law with variance 1 and a finite third moment. The error is at most of order β³ times the square root of the largest entry of w. `abs_integral_log_integral_exp_sum_mul_sub_gaussian_le` already allows different strengths.
- [ ] **6. Ground-state energy (S).** Divide the bound by β and take β = s^(−1/10). The largest energy per spin then differs from that of SK with N spins by at most 6 s^(1/10). This also gives 6 z^(−1/10) for the Edwards–Anderson model on graphs of degree z.
- [ ] **7. Kac potentials (S).** w(x) proportional to φ(γx), with φ ≥ 0 bounded and integrable and no condition on its Fourier transform. The largest entry is of order γ^d, so the error is of order γ^(d/5), uniformly in the volume.
- [ ] **8. The better rate and the lower bound (S).** Theorems C and D below. *For C:* the choice of η and K in `abs_integral_log_sub_le_rpow_sum_sq`, for a general power; then the bound for convolutions of |x|^(−d) on the torus, which is the only new part. *For D:* the proof of `neg_log_two_sub_sq_add_le_edwardsAndersonFreeEnergy` with the weights w instead of 1/z, and the limit of SK for β < 1.

## What can still be new

**Ours, as far as we found:** the explicit rate for power laws, one bound for all α ≤ d, and the remark that recent theorems settle Mori’s conjecture. This is enough for a remark or a short note. It is not enough for a paper of its own, because the limit is a corollary of work by others.

**A better rate, and how sharp it is (S; added 2 January 2027).** Step 84 of the roadmap. On paper, checked by hand and with numbers in dimension 1. Step 8 in the list above has the Lean side.

**Theorem C (any even power).** Let p be the probability that the walk with steps w is back at its start after 2k steps, for some k ≥ 1. Then the distance to SK is at most (1 + 4.1β²) p^(1/(2k+3)).

1. `abs_integral_log_sub_le_trace_pow` gives the bound η + (β²/4)(13/K + (5K²p/(2η))^(1/(2k))).
2. Put x = p^(−1/(2k+3)) ≥ 1, η = 1/x and K = ⌈x⌉ ≤ 2x. Since x³p = x^(−2k), the last term is at most 10^(1/(2k))/x ≤ 3.2/x. For k = 1 this is Theorem A, with almost the same constant.

**Corollary for α = d.** The distance is at most C(k)(1 + β²)(log L)^(−2k/(2k+3)) for every k. So every exponent below 1 is possible, instead of 1/5.

1. Let f(x) = |x|^(−d) for x ≠ 0, f(0) = 0, and S = Σ f, which is at least a constant times log L. Let Fⱼ be the j-fold convolution of f on the torus.
2. *Claim:* Fⱼ(x) ≤ Bⱼ (1 + |x|)^(−d) (1 + log(1 + |x|))^(j−1), with Bⱼ independent of L. Argue by induction on j. In the sum over y of Fⱼ(y) f(x − y), the points near 0 and the points near x each give |x|^(−d) times one more logarithm. The points with |y| > 2|x| give a sum of |y|^(−2d) with logarithms, which is smaller.
3. So F₂ₖ(0) = Σ F₂ₖ₋₁(y) f(y) is at most Σ |y|^(−2d) with logarithms, which converges. Hence p ≤ C(k)/S^(2k).

**For a fixed α < d,** put θ = 1 − α/d. The same argument gives p of order N^(−2kθ) if 2kθ < 1, and of order 1/N if 2kθ > 1. So the distance is a power of 1/N, with exponent 2kθ/(2k + 3) or 1/(2k + 3). The best real value of 2k would be 1/θ, with exponent θ/(1 + 3θ); this needs fractional powers of |w|.

**Theorem D (a lower bound at high temperature).** Let α = d and 0 < β < 1. Then the SK free energy is larger, and the distance is at least (β⁴/8 − o(1)) s, which is at least of order 1/(log L)².

1. Average over the signs of the couplings inside the logarithm. The free energy per spin for w is at most the mean of Σ log cosh over the edges, divided by N. This is at most β²/4 − β⁴s/8 + β⁶ Σ w³/6.
2. Σ w³ is at most s times the largest entry of w, which tends to 0.
3. For β < 1 the SK free energy is β²/4 up to an error that is a negative power of N, which is much smaller than s.

**What is sharp.** For α = d and β < 1 the distance lies between a constant over (log L)² and (log L)^(−1+ε). *Open:* is it of order s for every β < 1? A bound of 𝔼⟨σₓσᵧ⟩² by the sum of (β²w)ʲ(x, y) over j ≥ 1 would prove it. Below the critical temperature we know no lower bound.

**In numbers.** For d = 1, α = 1, β = 1 and L = 10⁶ the theorem in Lean gives 2.99. The best choice of k up to 6 gives 0.33. If the distance is of order s, the truth is near 0.004.

**Free boundary conditions.** For α < d the rows of w then have different sums, even in the limit, so one should not expect SK. At α = d almost all rows have nearly the same sum. There the theorem of Aronow, Lopatto, Marinari and Parisi applies. For us, a comparison with the torus should be enough.

**A constant external field.** The method does not cover it, because it uses the symmetry under spin flips. Aronow, Lopatto, Marinari and Parisi allow Gaussian random fields.

**Diluted couplings.** Wittmann and Young suggest that sparse power-law models with a fixed mean degree behave like the Viana–Bray model for α < d. This is a different limit, and our method does not reach it. We did not search for later work on it.

**The other side, d < α < 2d,** is step 26 of the [roadmap](https://claude.ai/artifact/4q7GK3bXfZ7oMZKJqRDq8u): order at low temperature, by another method.

**Before publishing anything:** read the proofs of the works in the table, compare Goel’s Lean statements with ours, and search again.

## How the sources were read

In the papers themselves: the statements and introductions of Aronow–Lopatto–Marinari–Parisi and Marinari–Mourrat–Parisi, Section 9 of Chen–Issa–Mourrat, the statements of Okuyama–Ohzeki, Section VI of Mori 2011, and parts of Wittmann–Young. Hachem and Bates–Sohn were read through an automatic summary of the full text. For Goel we saw only the abstract and the summary page of the [Lean companion](https://github.com/david44hello/paper_high-dimensional-spin-glass-frsb), which does not say whether the Parisi formula is assumed there. Aronow and Lopatto’s earlier [preprint](https://hexagonmath.org/2610.00155v1) on the lattice in high dimension was read as an abstract only. We checked no proof.
