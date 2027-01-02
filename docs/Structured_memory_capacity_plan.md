# Plan for the capacity of memories with structured patterns

*Synced on 2 January 2027 with the Claude Doc https://claude.ai/artifact/YRBcxPfJjjSRfStxrfLSQr. Steps 89 to 95 of `Formalization_Roadmap.md`.*

**The aim.** Prove the exact number of structured patterns that a memory can recover from a noisy cue, and the exact noise level at which an ideal diffusion model starts to copy its training data. Both follow from one short theorem and the replica formula for generalized linear models (GLM), which LML has since 1 January 2027.

**Status.** Steps 89 and 90 are in Lean (2 January 2027). The other proofs below are on paper. These are steps 89 to 95 of the [roadmap](https://claude.ai/artifact/4q7GK3bXfZ7oMZKJqRDq8u).

**Notation.** N is the number of neurons or pixels, and M = e^(αN) the number of stored patterns. H(ρ) = −ρ log ρ − (1 − ρ) log(1 − ρ), with natural logarithms. A memory with coupling λ gives the pattern ξ the softmax weight exp(λ ξ·y) / Σ exp(λ ξ′·y) for the cue y. The pattern is retrieved if its weight tends to 1.

## Steps, in order of priority

The order is by value for effort, after dependencies. Sizes: S is days, M is weeks.

- [x] **89. All patterns at once: two sharp thresholds (S for signs, S–M for Gaussian patterns).** LML has the positive halves. The missing halves are counts of pairs. For Gaussian patterns this settles a question that Lucibello and Mézard leave open. It needs nothing else from this plan, so it comes first. *Done 2 January 2027.*
- [x] **90. One theorem for retrieval from a noisy cue (S–M).** The threshold is the information per neuron that the cue has about the pattern. One page of proof. Steps 91 and 92 are applications. *Done 2 January 2027.*
- [ ] **91. Sign patterns from a hidden manifold (S–M, after 90).** The threshold is h − H(ρ), with h from the GLM formula. Left after step 90: a variance bound and the translation of the formula.
- [ ] **92. When a diffusion model starts to copy its data (M, after 90).** The collapse time for data φ(Fz/√D). The formula is known from physics arguments; a full proof is not, as far as we found. First bounded φ, then ReLU.
- [ ] **93. Ceiling and numbers (S, after 91).** The counting bound h ≤ (1/N) log S(N, D), with S as in step 31, and certified values of h.
- [ ] **94. How many bits a memory needs (S–M).** At least M·N·H(ρ)/log 2 bits for independent signs, whatever the architecture. This is the link to step 31.
- [ ] **95. The wrong coupling (M, after 90).** The threshold for every λ, for ±1 hidden coordinates, by the Parisi formula with a teacher (step 20). It tests the replica-symmetric formula of Achilli et al.

**If time is short:** do 89, 90 and 91. They give a complete story: sharp thresholds for independent patterns, and the first one for structured patterns.

## Step 89: all patterns at once (done, 2027-01-02)

### Independent signs

**Status:** Done in `SpinGlasses/AssociativeMemory/SignRetrievalThreshold.lean`:
- Negative half: `SpinGlasses.tendsto_measureReal_pi_exists_softmax_le_half_rademacher` (for `ρ ∈ [0, 1]`, `M ≥ exp (a N)`, `2 a > log 2 - H(ρ)`, fixed signs `d` with `∑ d ≤ N - 2 ⌊ρ N⌋`, every `λ > 0`).
- Positive half in entropy form: `SpinGlasses.exists_tendsto_measureReal_pi_exists_softmax_le_rademacher_of_artanh_le` (for `ρ ∈ (0, 1/2)`, `λ ≥ artanh (1 - 2 ρ)`) and `SpinGlasses.exists_tendsto_measureReal_pi_exists_softmax_le_rademacher_of_lt_binEntropy` (for `ρ ∈ [0, 1/2)`, large `λ`).
- Gaussian negative half: `SpinGlasses.tendsto_measureReal_pi_exists_softmax_le_half_gaussian` in `GaussianRetrievalThreshold.lean` (uses `ForMathlib/Probability/Distributions/Gaussian/DominatingInnerProduct.lean` and `ForMathlib/Probability/Moments/PairSecondMoment.lean`: `p ≥ c (2 + s)^(-N/2)` and `q ≤ 3^(-N/2)`, noting `2^3 < 3^2`).
- One attention step: `SpinGlasses.exists_tendsto_measureReal_exists_lt_norm_attentionUpdate_sub`, `SpinGlasses.exists_tendsto_measureReal_attentionUpdate_rademacher_of_artanh_le` and `SpinGlasses.exists_tendsto_measureReal_attentionUpdate_gaussian` in `AttentionOneStep.lean`.

### Independent signs (original notes)

**Claim.** Let the cue of each pattern be the pattern with k = ⌊ρN⌋ signs reversed, 0 ≤ ρ < 1/2, at fixed places that may depend on the pattern. For λ ≥ artanh(1 − 2ρ) (every large λ if ρ = 0), all patterns are retrieved if 2α < log 2 − H(ρ). For every λ > 0, some pattern is not retrieved if 2α > log 2 − H(ρ).

*First half:* in Lean, `exists_tendsto_measureReal_pi_exists_softmax_le_rademacher`.

*Second half.* Write sᵛ for the cue of ξᵛ. Count the ordered pairs (ν, μ), ν ≠ μ, for which ξᵘ differs from sᵛ in at most k places (here u stands for μ). For such a pair the weight of ν is at most 1/2.

1. sᵛ and ξᵘ are independent and uniform, so each pair occurs with probability p = exp(−N(log 2 − H(ρ)) + o(N)).
2. The events of two different pairs are independent, unless one pair is the other reversed. If they share one index, condition on that pattern; the other two are still uniform and independent.
3. So the number X of pairs has Var X ≤ 2 𝔼X. By Chebyshev, P(X = 0) ≤ 2/𝔼X, and 𝔼X = M(M − 1)p → ∞.

With k − εN in place of k the weight is even exponentially small, because H is continuous. For ρ = 0 the count is that of equal patterns, as in the birthday problem, and the weight is then at most 1/2. This case was already planned, in step 21 of the Volume II plan.

**Not covered.** This is about the softmax memory. For the sign update of Demircigil et al. the positive half is in Lean with the same condition. The negative half needs one more argument, because other patterns also act on the signs.

### Gaussian patterns

**Claim.** Let the cue be the pattern itself. All patterns are retrieved if α < (log 2)/4 and λ ≥ 1. For every λ > 0, some pattern is not retrieved if α > (log 2)/4.

*The open question.* For large λ, [Lucibello and Mézard](https://arxiv.org/abs/2304.14964) call all patterns retrieved if |ξᵘ|² > ξᵘ·ξᵛ for all pairs (their Eq. (F1)). Their simulations put the threshold near (log 2)/4, and they leave open whether it is there. The count below is about exactly this event.

*First half:* in Lean, `exists_tendsto_measureReal_pi_exists_softmax_le_gaussian_of_one_le`.

*Why (log 2)/4.* The pattern ν fails if ξᵘ·ξᵛ ≥ |ξᵛ|² for some μ. Given ξᵛ this has probability about exp(−|ξᵛ|²/2), and 𝔼 exp(−|ξᵛ|²/2) = 2^(−N/2). So the mean number of bad pairs is M² 2^(−N/2). It is carried by short patterns, with |ξᵛ|² near N/2.

*Second half.* Use one half of the patterns as ν and the other half as μ. Count only pairs with |ξᵛ|²/N in a small window below 1/2.

1. A given ν is in the window with probability e^(−N(log 2 − 1/2)/2 + o(N)), about e^(−0.097N). So for α > 0.097 there are exponentially many such ν.
2. Two pairs with the same ν are independent given ξᵛ. Their part of the variance, divided by (𝔼X)², is at most one over the number of such ν.
3. Two pairs with the same μ: if both occur, then ξᵘ·(ξᵛ + ξᵛ′) ≥ |ξᵛ|² + |ξᵛ′|². With c the cosine of the angle of ξᵛ and ξᵛ′, this has probability about e^(−N/(2(1 + c))), and the cosine c has density about (1 − c²)^(N/2). So their part is at most e^(−αN + gN), with g the maximum over c of ½ log(1 − c²) − 1/(2(1 + c)) + 1/2. Numerically g ≈ 0.0686, which is below (log 2)/4 ≈ 0.1733.
4. So Var X / (𝔼X)² → 0, and bad pairs exist as soon as 𝔼X → ∞.

Replacing |ξᵛ|² by (1 + ε)|ξᵛ|² makes the weight exponentially small. The bound g < 0.17 needs a short certificate: an inequality in one variable.

**Check by simulation.** Probability that some pattern is beaten, from 40 to 200 samples each:

| N | α = 0.10 | 0.14 | 0.173 | 0.21 | 0.25 |
| --- | --- | --- | --- | --- | --- |
| 20 | 0.01 | 0.03 | 0.07 | 0.37 | 0.83 |
| 35 | 0.00 | 0.01 | 0.07 | 0.68 | 1.00 |
| 50 | 0.00 | 0.00 | 0.07 | – | – |

## Step 90: one theorem for retrieval from a noisy cue (done, 2027-01-02)

**Status:** the theorem is in `ForMathlib/InformationTheory/NoisyCueRetrieval.lean`. For finite M: `InformationTheory.measureReal_lt_one_sub_weight_le` and `InformationTheory.measureReal_lt_weight_le`. In the limit: `InformationTheory.exists_tendsto_measureReal_lt_one_sub_weight` and `InformationTheory.exists_tendsto_measureReal_lt_weight`. For patterns with independent entries, `ForMathlib/InformationTheory/MemorylessChannel.lean` gives the threshold as the mutual information of an entry and its output (`InformationTheory.exists_tendsto_measureReal_pi_lt_one_sub_weight`, `InformationTheory.exists_tendsto_measureReal_pi_lt_weight`), if the information density is integrable. `SpinGlasses/AssociativeMemory/NoisyCueRademacher.lean` has uniform signs with independent flips, where I = log 2 − H(ρ), for the softmax weight at a coupling λ. The theorem has no random environment F: to treat one, apply the bounds for finite M for each value of F and take the mean. Steps 91 and 92 need this.

**Setting.** For each N there is a random environment F. Given F, the patterns ξ¹, …, ξᴹ are independent with one law, and M = e^(αN + o(N)). The cue y is drawn from a density p(y | ξ¹). Write P(y) for the mean of p(y | ξ) over a fresh pattern ξ, given F, and i = log(p(y | ξ¹)/P(y)) for the information density. For κ > 0 the weight of ξ¹ is w = p(y | ξ¹)^κ / Σ p(y | ξᵘ)^κ.

**Theorem (on paper).** Suppose i/N → I in probability, for a constant I.

- If α < I and κ ≥ 1, then 1 − w ≤ e^(−cN) for some c > 0, with probability tending to 1.
- If α > I and κ > 0, then w ≤ e^(−cN) for some c > 0, with probability tending to 1.

*Proof of the first part.* Given F, ξ¹ and y, the other patterns are fresh. So the mean of Σ p(y | ξᵘ)/p(y | ξ¹) over μ ≥ 2 is (M − 1)e^(−i). By Markov’s inequality the sum is at most e^(−cN). For κ ≥ 1 the sum of the powers is at most the power of the sum.

*Proof of the second part.* Given F and y, draw ξ′ with density p(y | ξ)/P(y) relative to the law of a fresh pattern.

1. By Bayes’ rule, (F, ξ′, y) has the same law as (F, ξ¹, y). So the information density of ξ′ is also close to NI. Let A be the set of patterns whose information density is within εN of NI. Then ξ′ lies in A with conditional probability tending to 1.
2. Changing back to the law of a fresh pattern costs a factor e^(−i). So a fresh pattern lies in A with probability at least ½ e^(−N(I + ε)).
3. So the number of patterns μ ≥ 2 in A is binomial with mean at least e^(N(α − I − 2ε)). By a Chernoff bound it is at least half of that.
4. For each of them p(y | ξᵘ) ≥ e^(−2εN) p(y | ξ¹), because P(y) is the same. So 1/w ≥ ¼ e^(N(α − I − 2ε − 2κε)). Take ε small.

**What it replaces.** The theorems in `IidLogSumExpLargeDeviations.lean` need the cumulant generating function at every θ in an interval. Here one value is enough, because the cue comes from the same channel. This is also the statement that step 50 of the roadmap asks for.

**First test.** For independent signs and a cue with flips of rate ρ, I = log 2 − H(ρ). This is the known threshold for one pattern (`RetrievalThreshold.lean`), and the Shannon capacity of the channel.

## Step 91: sign patterns from a hidden manifold

**Model.** F is an N × D matrix with independent standard Gaussian entries, D/N → δ > 0, and the patterns are ξ = sign(Fz/√D) with independent standard Gaussian z in D dimensions. The cue is a stored pattern in which each sign is flipped independently with probability ρ, 0 < ρ < 1/2. Let P(y) be the probability of the cue y given F.

**Claim.** −(1/N) log P(y) converges in probability to a number h(δ, ρ), given by the GLM formula. For every λ ≥ λ\* = artanh(1 − 2ρ), the stored pattern is retrieved if α < h − H(ρ). For every λ > 0 it is not retrieved if α > h − H(ρ).

*Proof from step 90.* p(y | ξ) is proportional to exp(λ\* ξ·y), so the weight with coupling λ is the weight of step 90 with κ = λ/λ\*. It remains to show that i/N converges.

1. (1/N) log p(y | ξ¹) → −H(ρ), by the law of large numbers.
2. The mean of log P(y) is the free entropy of a GLM with a Gaussian prior, N observations and D weights. The output is sign(s) with flips. Its limit is `tendsto_glmFreeEntropy_count`. LML divides by D, so h = −δ times the formula at 1/δ observations per weight.
3. Given the hidden vector z of the stored pattern, the pairs (row of F, flip) are independent. Changing one pair changes P(y) by a factor of at most (1 − ρ)/ρ. So the conditional variance of log P(y) is at most N log²((1 − ρ)/ρ).
4. The conditional mean does not depend on z. A rotation of z can be absorbed in F and in the Gaussian prior, and the signs do not change if z is scaled.

So no new concentration theorem for the GLM is needed.

**Formula for the numbers.** h = −sup over 0 ≤ q < 1 of (δ/2)(q + log(1 − q)) + Ψ(q). Here Ψ(q) is the mean of p₊ log p₊ + p₋ log p₋, with p± = ρ + (1 − 2ρ)Φ(±G√(q/(1 − q))), G standard Gaussian and Φ its distribution function. In Lean the formula has the form sup over r, inf over q; the two agree after r is eliminated, which is part of step 93.

| D/N | Counting ceiling | h at ρ = 0 | Threshold, ρ = 0.05 | ρ = 0.1 | ρ = 0.2 |
| --- | --- | --- | --- | --- | --- |
| 0.1 | 0.325 | 0.248 | 0.209 | 0.179 | 0.121 |
| 0.25 | 0.562 | 0.402 | 0.316 | 0.256 | 0.154 |
| 0.5 | 0.693 | 0.516 | 0.386 | 0.301 | 0.171 |
| 1 | 0.693 | 0.596 | 0.434 | 0.331 | 0.181 |
| 2 | 0.693 | 0.643 | 0.463 | 0.348 | 0.187 |
| ∞ (independent signs) | 0.693 | 0.693 | 0.495 | 0.368 | 0.193 |

These numbers are floating point, not certified.

**Checks.** A direct simulation of −(1/N) log P(y) with N from 8 to 32 and ρ = 0.1 agrees with the formula at five settings, within the statistical error or about two standard errors. The mean weight of the stored pattern at λ\*, for D/N = 1/2 and ρ = 0.1 (predicted threshold 0.301):

| N | α = 0.10 | 0.20 | 0.25 | 0.30 | 0.35 | 0.40 |
| --- | --- | --- | --- | --- | --- | --- |
| 16 | 0.96 | 0.84 | 0.74 | 0.65 | 0.47 | 0.30 |
| 28 | 1.00 | 0.91 | 0.81 | 0.62 | 0.39 | 0.20 |
| 40 | 0.99 | 0.93 | 0.73 | 0.56 | 0.28 | 0.17 |

**Clean cues.** At ρ = 0 and finite λ the cue does not match the coupling. That is step 95. As λ → ∞ the natural limit is h(δ, 0), the entropy of the pattern.

## Step 92: when a diffusion model copies its data

**Model.** The training images are φ(Fzᵘ/√D), u = 1, …, M, with F and z as in step 91. At time t the model sees y = e^(−t) φ(Fz/√D) + √(1 − e^(−2t)) g, with Gaussian noise g. An ideal model that has learnt the empirical score exactly gives each training image its posterior weight. This is the weight of step 90 with κ = 1, so here the coupling is always the right one. Along the exact reverse process y has the law of a noisy training image, so the cue of step 90 is the right one too.

**Claim.** Let I(t) be the limit of the mutual information of y and the image, per pixel, given F. If α < I(t), one training image has weight tending to 1: the model copies. If α > I(t), the weight of the image that y came from tends to 0. I(t) decreases in t, so there is one collapse time.

**Formula.** With a² = e^(−2t)/(1 − e^(−2t)), I(t) = (a²/2) 𝔼 φ(G)² − lim (1/N) 𝔼 log Z. Here Z is the partition function of a GLM with the output aφ(s) plus standard Gaussian noise. LML has the limit for bounded φ (`tendsto_glmFreeEntropy_nonlinearKernel`) and for φ of linear growth, which includes ReLU (`GeneralizedLinearModelGaussianNoise.lean`).

**What is left after step 90: concentration of log Z.**

1. *Bounded φ.* Given z, the rows of F with their noise are independent. Changing one row changes log Z by at most C(1 + |yᵢ| + |yᵢ′|). So the variance is O(N) by the Efron–Stein inequality.
2. *Dependence on z.* By rotation the conditional mean depends only on the length of z, which is close to √D. It changes little, because log Z is Lipschitz in each yᵢ, and 𝔼|φ(rG) − φ(r′G)| is small for r near r′.
3. *ReLU.* The change of one row is no longer bounded. By Jensen’s inequality it is at most a posterior mean, and the Nishimori identity bounds its moments. This must be written out.

**Tests.** For linear φ and a matrix F with orthogonal columns, George, Veiga and Macris give t = ½ log(1 + 1/(e^(2α/δ) − 1)). For Gaussian F the answer is an integral over the Marchenko–Pastur law.

**What this does not say.** It is about the exact empirical score. Real models are smoother, and may copy less.

## Steps 93 to 95

### 93. Ceiling and numbers

**Ceiling.** Given F, the pattern sign(Fz/√D) is the sign vector of N linear functions of z. By the Sauer–Shelah lemma there are at most S(N, D) = Σ C(N, j) over j ≤ D of them. The entropy of a pattern is at most the logarithm of this number, so h(δ, 0) ≤ lim (1/N) log S(N, D). For δ ≤ 1/2 the limit is H(δ), and for δ ≥ 1/2 it is log 2. This is the count of step 31, with neurons in the role of data points and hidden coordinates in the role of inputs. The table shows that h is clearly below the ceiling.

**Certified values.** A lower bound for h needs, for every r, one q with a small value of the potential. This is an inequality in one variable, like the certificate of step 82. Do one point first: δ = 1/2 and ρ = 0.1.

### 94. How many bits a memory needs

**Claim.** Consider any memory whose weights hold B bits in total, and any way to read it. Suppose that, for a stored pattern chosen at random, it recovers the pattern from the noisy cue with probability tending to 1. Then B ≥ (1 − o(1)) M·N·H(ρ)/log 2 for independent signs, and B ≥ (1 − o(1)) M·N·(h(δ, 0) − I)/log 2 for the patterns of step 91, with I = h(δ, ρ) − H(ρ).

*Proof.* Given its cue, a pattern still has N·H(ρ) nats of entropy, or N(h(δ, 0) − I) in the second case. The patterns are independent given F. By Fano’s inequality the weights must supply all of this, up to o(N) for each pattern, and the contributions add up.

**Meaning.** Exponentially many patterns do not mean much storage per weight. At ρ = 0.1 the bound is 0.47 bits per stored sign for independent patterns, and 0.31 bits for D/N = 1/2. The softmax memory stores one bit per sign.

**Link to step 31.** For ±1 weights and a fixed architecture, step 31 gives one pattern per weight, because the weights hold only one bit each. Here the same count is applied to whole patterns.

**Missing in LML.** Fano’s inequality. A weaker bound by counting does not need it and can come first.

**Open.** Can a small deep network reach this bound and still correct errors? Random binning should reach it with an exhaustive search. Vardi, Yehudai and Shamir show that depth saves weights when the cue is exact.

### 95. The wrong coupling

**Model.** As in step 91, but with hidden coordinates z = ±1, a bounded φ, a clean cue y = ξ¹ and any λ > 0.

**Claim, on paper.** Let L(θ) be the limit of (1/N) log of the mean of exp(θ Σ φ(sᵢ)φ(sᵢ\*)) over z, where s and s\* are the fields of z and of the stored pattern. The Parisi formula with a teacher (step 20) gives L(θ) for every θ, with the activation θφ(s)φ(s\*). The pattern is retrieved if α < θ 𝔼φ(G)² − L(θ) for some θ in (0, λ\].

**Left.** The other direction. `IidLogSumExpLargeDeviations.lean` asks for L to be differentiable, which can fail at a transition of the overlap. A subgradient should be enough; check this first.

**Question.** Is L(θ) replica symmetric? If not, the formula of Achilli et al. is wrong there. Start with a numerical check of the stability condition at the replica-symmetric point.

## Further questions, not planned yet

- All patterns at once for a hidden manifold. The pairs are no longer independent given F, so step 89 does not carry over directly.
- Patterns made by a network with two layers. This needs the formula for committee machines, which is step 33 and is blocked.
- Features F that are learned or correlated. Step 80, on designs that are not Gaussian, is the first step.

## What LML has

| Result | File | Used in |
| --- | --- | --- |
| The GLM formula for every measurable channel with bounded densities | `GeneralizedLinearModelMeasurableChannel.lean` | 91 |
| The GLM formula for φ(s) plus Gaussian noise, φ of linear growth | `GeneralizedLinearModelGaussianNoise.lean` | 92 |
| The threshold for one pattern: signs and Gaussian patterns | `SoftmaxRetrieval.lean`, `RetrievalThreshold.lean` | 90, as a test |
| All patterns are retrieved below the thresholds of step 89 | `SimultaneousRetrieval.lean` | 89 |
| Exponential capacity of the sign update (Demircigil et al.) | `ExponentialInteraction.lean` | 89, for comparison |
| Sums of exponentials of independent variables | `IidLogSumExpLargeDeviations.lean` | 90, 95 |
| Variance for bounded differences; the Efron–Stein inequality | `BoundedDifferencesVariance.lean`, `EfronSteinLindeberg.lean` | 91, 92 |
| The second moment method | `PaleyZygmund.lean` | 89 |
| VC dimension of sign sets of linear functions | `VCDimLevelSets.lean` | 93 |
| The Parisi formula with a teacher | `TeacherParisiFormula.lean` | 95 |

**Where new files go.** Steps 89, 91, 94 and 95 in `SpinGlasses/AssociativeMemory/`. Step 90 is general, so it belongs in `ForMathlib/Probability/` or `ForMathlib/InformationTheory/`.

**Hypotheses to keep weak.** State step 90 for a family of finite index sets and a general filter, as in the files above. The only hypothesis on the channel is that i/N converges in probability. Do not assume independent coordinates, and do not assume concentration where steps 91 and 92 prove it.

**Possible generalizations of steps 89 and 90 (to do, 2 January 2027).**

- [ ] `InformationTheory.exists_tendsto_measureReal_pi_lt_one_sub_weight` and its converse have one law τ for all entries. With a law τ\_j for each entry, the threshold is the mean of the mutual informations. This needs a weak law for independent variables with different laws.
- [ ] A Gaussian channel, y = x + σg, as a second example. With the prior of the patterns Gaussian too, the threshold is log(1 + 1/σ²)/2. The weight is then a softmax of λ⟨ξ, y⟩ − λ|ξ|²/2, which is not the softmax memory unless all patterns have the same norm.
- [ ] `ProbabilityTheory.tendsto_measureReal_pi_lt_abs_sum_sub` is for real variables. The L¹ law behind it holds in any Banach space, so the weak law does too.

*Kept:* the patterns of step 89 have independent entries, because the two exponents (binomial coefficients, and 2 against 3 for Gaussian patterns) are computed from them. The pair count behind them (`PairSecondMoment.lean`) has no such assumption: it is for any independent variables and any measurable sets of pairs.

## What is new, as far as we found

This rests on a few searches on 2 January 2027, and on reading the papers mostly through automatic summaries. Repeat the search before any claim in print.

| Result | Known | Possibly new |
| --- | --- | --- |
| 89, signs | Demircigil et al. 2017: the positive half for the sign update | The matching negative half |
| 89, Gaussian | [Lucibello and Mézard](https://arxiv.org/abs/2304.14964): the lower bound (log 2)/4, simulations near it, and the remark that the true value is open | The proof that (log 2)/4 is sharp for the softmax memory |
| 90 | The ideas are those of Shannon’s random codes. [Hunt, Kamb and Ganguli](https://arxiv.org/abs/2607.08041) have a theorem on the entropy of the posterior, under conditions on its rate function | At most the form: both directions, every power κ, one hypothesis |
| 91 | [Achilli et al.](https://arxiv.org/abs/2503.09518): ReLU, linear and tanh, clean cues, by the replica method. [A numerical study](https://arxiv.org/abs/2607.29554) of sign patterns | The exact threshold for noisy cues, with proof |
| 92 | [George, Veiga and Macris](https://arxiv.org/abs/2502.04339): the same formula through the GLM. They write that they expect the concentration, and do not prove it. [Achilli et al.](https://arxiv.org/abs/2502.09578) study the same transition | The first full proof for nonlinear φ |
| 94 | The argument is standard | The comparison for structured patterns |
| 95 | The replica-symmetric formula of Achilli et al. | The exact threshold at every λ |

**For step 92, cite George, Veiga and Macris for the formula.** Our part would be the proof.

## Sources

In `docs/literature/Associative_memories`: Demircigil et al. 2017; Lucibello and Mézard 2024; Achilli et al. 2025 (two papers); George, Veiga and Macris 2025; Hunt, Kamb and Ganguli 2026. In `docs/literature/Two_layer_networks`: Vardi, Yehudai and Shamir 2021; Bubeck et al. 2020; Yang and Yang 2026. Not stored: [Kowalczyk 1993](https://papers.neurips.cc/paper_files/paper/1993/file/df263d996281d984952c07998dc54358-Paper.pdf), used in step 31.
