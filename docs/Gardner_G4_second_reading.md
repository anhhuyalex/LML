# Second-reader report (`review`)

Tags: **confirmed** = I checked the argument or the text myself; **suspected** = I have a reason but no
complete check. Book = `LML/docs/SpinGlasses_Talagrand_lowtemp_source_text.md` (Talagrand, Volume II).
Plan = `LML/docs/Gardner_Hopfield_plan.md`.

## A1. Axiom check

Done on 23 December at commit `2a1b3fbd`, **with the old Tau Ceti version**, by elaborating
`review-notes/Axioms.lean` against the main tree. Complete log: `review-notes/axioms.log`.

All 16 theorems depend on `propext`, `Classical.choice`, `Quot.sound` and nothing else. The 16 are the
theorems of the table "What is now proved" with their companions (mean square, in probability),
`perceptronParisiValue_le_perceptronRSFunctional_sub_log_two`, the even-moment theorem and the O(1/N)
rate theorem.

Not checked: I ran no build. When I ran the check, five source files were newer than the root `.olean`
(`PiHitting`, `RandomSubcube`, `IidLogSumExp`, `ProximalFixedPoint`, `SoftThreshold`); none is in
`SpinGlasses/`. The check has to be repeated on the build with the new Tau Ceti version.

## B1. The [check] items against Volume II

| Plan | Book | Difference |
| --- | --- | --- |
| Sphere: for tau >= 0 and alpha < alpha_c(tau) = 1/E(z+tau)_+^2, N^-1 log V_N converges in probability to the minimum over q | **Theorem 8.4.1**, (8.75)-(8.77), line 1109 | Same formula, threshold and range. The book is stronger: probability of a deviation at most exp(-N/K), with one N for all M <= alpha_0 N. State it that way |
| Sphere: for alpha >= alpha_c(tau) the limit is -infinity | **(8.78)**, line 1127; proof through Lemma 8.4.8, line 1308 | Same, again with exponential probability, uniformly in M/N >= alpha(tau) |
| G6, "the set is empty above alpha_c" | **Conjecture 8.4.4** (Level 2), line 1139 | Not a theorem of the book. It does follow from Gordon, see B2 |
| Gaussian confinement (G4) | **Theorem 8.3.1**, (8.38), line 638 | Uniform over kappa_0 <= kappa <= kappa_1, h <= h_0, M <= alpha_0 N with alpha_0 < 2; exponential probability. The book proves the key Proposition 8.3.6 **only for h = 0** (line 797) and says so |
| From the confinement to the sphere (G5) | Section 8.4, lines 1143-1555 | Same argument as the plan (convexity in kappa, tau >= 0 gives vC inside C for v >= 1, kappa with rho_0 = 1). h = 0 is enough here |
| Cube: some alpha_0(tau) > 0, convergence in probability | **Theorem 9.6.1**, (9.107), line 3528 | Explicit region L alpha exp(L tau^2) <= 1, any real tau, and a rate: L exp(-min(N, Nt/(1+tau^2), N^2 t^2/(M(1+tau^2)^2))/L) for every t >= 0. The value (9.108) is relative to 2^-N card, so it is the plan's value minus log 2 |
| Cube, tau = 0: S_N typically empty for some alpha < 1 | **Corollary 9.6.2**, (9.109), line 3551 | Same statement, with probability at least 1 - L exp(-N/L). The book needs Theorem 9.6.1 at a small alpha_1 and then a first moment for the other constraints; the plan's route through M14 avoids Theorem 9.6.1. In the plan's route, convergence in probability gives no rate |
| C4, random signs on the cube | **Theorem 9.9.4**, (9.201), line 4955 | Same limit and the same kind of region (L M exp(L tau^2) <= N), but only for N > N(eps, tau): no rate in N (Research Problem 9.9.5). The book also does random signs for the sphere, Section 8.5 (line 1557), which the plan does not mention |
| H1, solving the equations | **Theorem 10.2.1**, line 5200; bounds in Lemma 10.2.2, line 5241; proof in Section 10.12, line 8967 | Existence, and uniqueness **only among solutions with** abs(q - m*^2) <= m*^2/(L_1 beta^2), abs(mu - m*) <= m*/L_2. The book does not know whether there are others, as the plan expects. Its contraction factor is only 1 - m*^2/L, and it needs all errors of order m*^2/L |
| H4, region | **(10.1)**, line 5169 | h > 0 and: alpha <= m*^4/L_0 if 1 < beta <= 2; alpha <= 1/(L_0 log beta) if beta >= 2. For beta <= 2 this is the plan's region up to a constant. The whole gain is at large beta: 1/log beta instead of 1/beta |
| H4, rate | **Theorem 10.7.1**, line 6727 | nu((R12-q)^2), nu((n_1-mu)^2), nu((S12-r)^2), nu((S11-rho)^2) <= K/N, K depending on beta and h. This is a second-moment bound, not only an O(1/N) error in the equations; Theorem 10.9.1 (line 7429) has all moments |
| H2, the free energy | **Theorem 10.8.1**, (10.174)-(10.175), line 7213 | The formula agrees with the plan's term by term (confirmed by hand). The book has h > 0 in the region (10.1) and rate K/N; K depends on h, and uniformity for h near 0 is Research Problem 10.8.2. The plan's h = 0 case, by the Lipschitz bound, is not in the book and is a limit without rate |

Further consequences for the plan:
- H2 by integration in h from infinity needs a bound of 1 - mu_N(h') that is integrable at infinity
  uniformly in N. The plan does not mention it. A bound C/h'^2 follows from E||m||^2-type estimates
  (suspected, not written out).
- Lemma 9.5.12, used for the rate L/N of the free energy, is proved only in Section 9.7 (central limit
  theorems). Without it one still gets the limit: abs(phi'(0)) <= (r-hat/2) nu(abs(R12-q)) <= L/sqrt N.

### Misprints and gaps in the book (for the errata remarks)

1. **Line 595, proof of Theorem 8.2.7, confirmed.** c = <R12> + 3/K_0 and b = <R11> - 3/K_0 with
   <R11> - <R12> >= 1/K_0 only gives b - c >= -5/K_0. It must be 1/(3K_0) in both; then
   b - c >= 1/(3K_0), which is the claimed 1/(b-c) <= 3K_0.
2. **Lines 602-603, confirmed.** (8.21) and (8.22) are interchanged: the bound on R12 gives (8.22).
3. **Lemmas 8.3.7 and 8.3.10 are applied outside their hypotheses, confirmed.** They need arguments
   in [0, 1], but W_m (line 836) and Z_m (line 973) can exceed 1 when kappa < pi.
   Counterexample to the inequality used: W = 0, W_m = e^5; the left side is 5 + aN and the right
   side aN. Repair: replace Lebesgue measure by the Gaussian probability (kappa/pi)^(N/2)
   exp(-kappa|s|^2) ds, which only shifts a. **Do this in the Lean statement from the start.**
4. **Theorem 8.3.1, dependence of K, confirmed.** The book lists kappa_0, kappa_1, h_0, alpha_0, eps.
   K must also depend on tau. For M = 1, h = 0 the quantity is a constant plus
   N^-1 log N(tau sqrt(2 kappa N)/|g|), which for fixed N and tau -> infinity is about
   -kappa tau^2/|g|^2; its law spreads out, so the probability of being within eps of any constant
   tends to 0. Proposition 8.3.6 does list tau.
5. **Theorem 8.4.1, "K depends on tau and alpha_0 only", suspected false.** The proof uses (8.100),
   whose K depends on eps. A shift of all patterns by a small multiple of one direction costs
   exp(-c t^2 N) and seems to raise the volume exponent by order t^2, which would exclude a rate
   independent of eps. State K(tau, alpha_0, eps).
6. **(9.108), line 3538, confirmed.** E log ch(z sqrt q) must be E log ch(z sqrt r); compare (9.102).
7. **Exercise 9.6.3, confirmed.** RS'(0) is log N(tau), not N(tau).
8. **End of the proof of Corollary 9.6.2, confirmed.** The exponent M - M' - (2 delta + alpha_1)N
   lacks + N.

## B2. The convexity argument for G4

**Verdict: correct (checked on paper), after small precisions. It gives the full strength of Theorem
8.3.1, including the exponential probability, uniformly in kappa, h, M/N <= alpha_0, and it covers
h != 0, which the book leaves out.** Gordon's inequality is in Tau Ceti
(`TauCeti/Probability/Distributions/Gaussian/Gordon.lean`).

Corrections to the plan's text:
- Step 5: the number of choices is e^(theta' N) with theta' -> 0 as u sharpens, not e^(o(N)) for
  fixed u. This is harmless.
- Step 2 bounds an expectation over the disorder, so by itself it gives only a probability close to 1.
  The exponential probability needs the extra step 6 below.
- The rounding needs the margin delta of step 3, and v_k = 0 is allowed when a_k <= lambda delta.
- The argument never uses tau >= 0. That hypothesis enters only through Theorem 3.3.2 and G5.

### Setting and order of the constants

Fix the box kappa_0 <= kappa <= kappa_1, |h| <= h_0, M <= alpha_0 N, alpha_0 < 2, and tau, eps.
S_k(s) = g_k.s/sqrt N; g_0 is the vector of the linear term; W(s) = exp(-kappa|s|^2 + h g_0.s);
Z_u = int exp(sum u(S_k)) W; Z = int over {S_k >= tau for all k} of W; u <= 0 is concave, u = 0 on
[tau, inf), exp u(tau - d) <= d. Choose in this order:
1. C_0 with RSG >= -C_0 + 1 on the box;
   C_2 = C_0 + (1/2)log^+(2 pi/kappa_0) + 2 h_0^2/kappa_0; C_1 = C_2 + 1; rho = 2 C_2/kappa_0.
2. R >= 1, delta, c in (0, 1), from alpha_0 and tau (step 3).
3. lambda, then theta, from eps (step 5).
4. eta' = min(theta (lambda delta)^2, (lambda c)^2).
5. d, hence u, so that step 2 gives eta'. 6. N_0, depending on u.

Good event B: Z_u >= e^(-C_0 N) and |g_0|^2 <= 4N. For fixed u it has probability 1 - e^(-N/K(u)), by
Theorem 3.3.2 and concentration of log Z_u.

### Proof

**Step 1.** On B, completing the square,
<exp(kappa|s|^2/2)> <= e^(C_0 N)(2 pi/kappa)^(N/2) exp(h^2|g_0|^2/(2 kappa)) <= e^(C_2 N). So
<|s|^2> <= rho N, and |s|^2 <= 2 rho N outside mass e^(-C_2 N). In the same way
sum |u(S_k)| <= C_1 N outside mass e^(-N). With a_k = (tau - S_k)_+, concavity gives
|u(tau - a)| >= a l_d for a >= d, where l_d = log(1/d)/d. Hence
sum a_k <= eta N, eta = alpha_0 d + C_1/l_d -> 0 as d -> 0.

**Step 2.** Let <.>_k be the Gibbs average without constraint k. u is nondecreasing (concave, and 0 on
[tau, inf)), so adding exp u(S_k) raises the mean of S_k: <S_k> >= <S_k>_k. Therefore
a_k <= |tau| + |S_k - <S_k>| + |<S_k>_k|.
- Brascamp-Lieb: S_k - <S_k> is sub-Gaussian with variance proxy |g_k|^2/(2 kappa N), so its fourth
  moment is at most 16 times the square; averaging over g_k gives at most 12/kappa_0^2.
- g_k is independent of <.>_k. Let B_k be the event Z_u^(k) >= e^(-C_0 N), |g_0|^2 <= 4N. It contains
  B because u <= 0, and it does not depend on g_k. On B_k, |<s>_k|^2 <= rho N, so
  E 1_(B_k) <S_k>_k^4 <= 3 rho^2.
So E 1_B <sum a_k^4> <= C_4 M with C_4 = 27(tau^4 + 12/kappa_0^2 + 3 rho^2), **independent of u**. By
Markov twice, with probability >= 7/8 - P(B^c), sum a_k^4 <= 32 C_4 alpha_0 N outside mass 1/4. By
Hoelder, sum a_k^2 <= (sum a_k)^(2/3) (sum a_k^4)^(1/3) <= eta^(2/3) (32 C_4 alpha_0)^(1/3) N, and
this is <= eta' N once d is small. The set Typ of s satisfying all of this has mass >= 1/2.

**Step 3.** Claim: with probability >= 1 - exp(-c^2 N/(2R^2)), for all v >= 0 with |v| <= c sqrt N there
is rho_v with |rho_v| <= R sqrt N and S_k(rho_v) >= tau + delta + v_k for all k.
Put F(G) = min over lambda >= 0, |lambda| = 1 of R|G^T lambda| - (tau + delta) sum lambda_k. By
minimax on the ball times {lambda >= 0, |lambda| <= 1}, v is feasible iff
R|G^T lambda| >= sum lambda_k(tau + delta + v_k) for all these lambda. Since lambda.v <= c sqrt N,
**one event, F >= c sqrt N, serves all v at once**. Gordon gives
E F >= R E|gamma_N| - E|(R gamma_M + (tau + delta)1)_+|
    >= sqrt N (R - R/N - sqrt(alpha_0 E(Rz + tau + delta)_+^2)).
This is >= 2c sqrt N for large N, for some delta, c > 0, exactly when **alpha_0 E(tau + Rz)_+^2 < R^2**.
Dividing by R^2, the left side tends to alpha_0/2 < 1 as R -> infinity, so such an R exists. F is
R-Lipschitz in the Frobenius norm, which gives the probability.

**Step 4.** For s in Typ put n_k = floor(a_k/(lambda delta)) and v = delta n. Then
lambda(delta + v_k) >= a_k, and |v|^2 <= sum a_k^2/lambda^2 <= c^2 N. So
S_k((1-lambda)s + lambda rho_v) >= (1-lambda)(tau - a_k) + lambda(tau + delta + v_k) >= tau.

**Step 5.** sum n_k <= sum n_k^2 <= theta N, so the number of vectors n is at most
binom(M + m, m), m = floor(theta N), which is <= exp(N theta log(e(alpha_0 + theta)/theta)). On
D_v = {s in Typ : v(s) = v} the map T_v s = (1-lambda)s + lambda rho_v is affine and injective, with
Jacobian (1-lambda)^N, and maps into the hard set. By convexity |T_v s|^2 <= |s|^2 + lambda R^2 N, and
|h g_0.(T_v s - s)| <= 2 h_0 lambda (sqrt(2 rho) + R) N. The D_v cover Typ, so one of them has at least
the average mass, and u <= 0 gives int over D_v of W >= int over D_v of exp(sum u(S_k)) W. Hence

  N^-1 log Z >= N^-1 log Z_u - [ log(1/(1-lambda)) + kappa_1 lambda R^2 + 2 h_0 lambda(sqrt(2 rho)+R)
                + theta log(e(alpha_0+theta)/theta) + (log 2)/N ].

The bracket is <= eps by the choice of lambda and theta. The volume comparison is therefore right: the
maps need not have disjoint images, because one v is enough.

**Step 6, exponential probability (not in the plan).** By steps 1-5 the set A of disorders with
N^-1 log Z >= RSG - 2 eps and |g_0|^2 <= 4N has probability >= 1/2 for N >= N_0. By Gaussian
concentration of the distance to A, outside probability exp(-t^2 N/2) the disorder G is within t sqrt N
(Frobenius) of some G' in A. If s satisfies the hard constraints of G' and |s|^2 <= 2 rho N, its
violations for G satisfy sum a_k^2 <= |G - G'|^2 |s|^2/N <= 2 rho t^2 N. Take 2 rho t^2 <= eta' and
apply steps 3-5 to G, with these s in place of Typ. This gives N^-1 log Z(G) >= RSG - 3 eps, up to a
term 2 h_0 t sqrt(2 rho) from the change of g_0, outside probability e^(-t^2 N/2) + e^(-c^2 N/(2R^2)).
The upper bound is Z <= Z_u and concentration of log Z_u for the fixed u. All constants depend only on
the box, tau and eps. This is (8.38), with K(tau) as in misprint 4.

**Thresholds tau_k that vary with k (for G7).** Steps 1, 2, 4, 5 change only by
sum tau_k^4 <= C N. In step 3 the condition becomes
limsup N^-1 sum_k E(tau_k + Rz)_+^2 < R^2, which again holds for large R when alpha_0 < 2 and
N^-1 sum tau_k^2 is bounded; signs of tau_k do not matter. What is missing is the **soft limit** with
varying thresholds: Theorem 3.3.2 in LML has one u and one tau. That is the real work in G7.

### Emptiness above alpha_c (book's Conjecture 8.4.4)

**Confirmed on paper.** The other side of Gordon, with no convexity, gives
E min over |x| = 1 of max over lambda >= 0, |lambda| = 1 of (tau sum lambda_k - lambda.Gx)
>= sqrt N ( sqrt(alpha E(z+tau)_+^2) - 1 ) - o(sqrt N) for M/N = alpha. It is positive when
alpha > alpha(tau), and Lipschitz concentration gives probability 1 - exp(-N/K). So the sphere misses
the constraints for M/N >= alpha_0 > alpha(tau). (Known since Stojnic 2013; the method is short.)
It needs alpha tending to a limit or a monotonicity step in M, because more constraints only help.

### Would it be shorter in Lean?

**Yes, I think clearly so for G4 alone (estimate, not measured).**
- Book: lines 229-1099, about 870 lines of source. Lemmas 8.2.1-8.2.6, Theorem 8.2.7 (which repeats
  the moment proof of Theorem 3.1.11 for a general convex set), a Bernstein inequality for martingale
  differences with conditional exponential moments, and two replacement arguments.
- Convexity: the page above. Pieces: one-dimensional tilt (step 2), Brascamp-Lieb and
  log-concave concentration (in `ForMathlib/Probability/Moments/LogConcave/`), a minimax or Farkas
  step, stars and bars, an affine change of variables, Gaussian concentration.
- Tau Ceti's `gordon` is for finite index sets, centred families and **one common threshold**. The
  row-dependent shift (tau + delta) sum lambda_k can be removed by rescaling each lambda by its positive
  threshold (tau + delta) sum lambda_k + c sqrt N, since `gordon` allows variances that differ between
  rows. A net for the compact sets is still needed; the auxiliary |lambda| gamma costs a factor 2.
- Against it: if route A is chosen for the cube, Section 8.2 (up to Proposition 8.2.6 and Lemma 8.3.8)
  is needed there anyway, because (9.13) and (9.27) use it.

## B3. The cube: route A (chapter 9) against route B

**Recommendation: change the plan from B to A.**

- **Length.** Theorem 9.6.1 needs Sections 9.2-9.6, pages 52-90 (38 pages; source lines 2152-3767),
  and Section 8.2 (9 pages). Section 9.7 is not needed for the limit. Route B is arXiv:2111.02855,
  85 pages, including a local central limit theorem (Section 6) and its own concentration theorem
  (Section 7).
- **What A needs that LML lacks.** (a) Section 8.2, and the sharpening (9.27)-(9.36), which gives twelve
  negative moments of the partition ratio; (b) integration by parts for "widely spread" Gaussian
  families, Section 9.4; (c) the cavity derivative bound (9.75), whose constant does not depend on the
  derivatives of u; (d) the martingale concentration of Proposition 9.2.6. The smart path, the cavity
  in M and Theorems 2.4.2 and 2.5.1 are in LML's chapter 2 but have constants K(D), so their
  estimates must be restated, not only reused. LML has Paley-Zygmund and the comparison lemma.
- **What B needs that LML lacks.** AMP for rectangular matrices with joint laws of many iterates,
  conditioning on the iterates, first and second moments given them, the local CLT. LML's AMP file is
  for the symmetric spiked matrix with bounded denoisers, and the half-space denoiser is unbounded.
- **Range.** A gives L alpha exp(L tau^2) <= 1 with an explicit rate. B covers more activations
  (log-concave, compactly supported, or bounded below), without a rate in the main theorem.
- **Possible saving in A (suspected).** For the limit alone it seems enough to have the soft formula for
  each fixed smooth u with N >= N(u) and a range of alpha that does not depend on u, and then the
  replacement argument of Proposition 8.3.9 / 9.9.7. The exponentially large derivatives (9.63) are
  then not needed, but (a)-(c) still are.
- Size: L for both; I would guess A at one half to two thirds of B. C2 (all bounded measurable u) also
  comes from A, through Section 9.8 (Theorem 9.8.1, line 4569).

## A2. Statements against their sources (by reading only)

Files are under `LeanMachineLearning/SpinGlasses/`. No Lean was run for this part. "Matches" means that I
unfolded the definitions named and compared them with the formula in the source.
**No error, vacuous hypothesis or harmful junk value was found.**

### M14 (OpenAI, *The free energy of the Ising random perceptron*)

- **Free energy, matches (2.1).** `perceptronFreeEnergy` is the log of the *uniform mean* over
  configurations, as in the paper, so the limit has no log 2. `patternField` is (1/sqrt N) sigma . x.
  At N = 0 the value is junk but cannot affect a limit.
- **Paths and recursion, match (2.2)–(2.5).** `IsStepPath`, `stepPath`, `stepPathRecursion`
  (`Perceptron/ParisiFormula/StepPathRecursion.lean`): the last level has weight 1 and variance T - q_k, and
  the value depends only on the path as a function (`stepPathRecursion_eq_of_ae_eq`).
- **Step paths or all paths: settled.** The definition takes the infimum over step paths; the paper takes it
  over all nondecreasing paths. `perceptronParisiValue_eq_iInf_isMonotonePath`
  (`MonotonePathFormula.lean`, l. 249) proves that the values agree, under the same linear growth as the
  theorem.
- **`toReal`: not junk.** `coe_perceptronParisiValue` (linear growth) and
  `coe_perceptronParisiValue_of_integrable` prove that the infimum is finite.
- **Theorem 2.3** (`FreeEnergyLimit.lean`, l. 65, 100, 119): more general than the source (linear growth
  instead of bounded, alpha = 0 allowed, any M_N/N -> alpha instead of floor(alpha N)). Mean-square
  convergence is extra.
- **Theorem 8.3** (`IntegrableActivation.lean`, l. 191, 208): the hypotheses are exactly (8.5). One
  difference: the paper *defines* V_f as the iterated limit of truncations (8.6), Lean uses the
  recursion for f itself. The theorem cannot be wrong for this reason, because the paper's limit and
  Lean's limit are limits of the same sequence of free energies. I did not look for a Lean proof of
  (8.6) itself or of the continuity of V_f in L1 for these f.
- **Theorem 8.5** (`PatternLawUniversality.lean`, l. 235, 272, 291): the random-sign case is the paper's. The version for
  general laws with a finite third moment is stronger than the source; the docstring says "for general laws".
- **Remark 8.6** (`SignPatternCounterexample.lean`, l. 71): proves nonconvergence for M = N. The paper's
  argument is the same; Lean uses N = 4n+3 where the paper uses odd nonsquare N.
- **Small alpha** (`ReplicaSymmetricFormula.lean`, l. 84, 100): the functional and the pair of equations
  match Talagrand's Theorem 2.4.2. The "- log 2" is right, because the perceptron value uses the uniform mean
  and `perceptronRSFunctional` contains log 2cosh. K depends only on D, as the docstring says.

### M12 (Lopatto; Kusuoka–Nakajima, "KN")

- **Hamiltonian, matches.** Lean and Lopatto use beta/sqrt N times the sum over i < j. KN use beta/sqrt(2N)
  times the sum over all i, j. The off-diagonal parts have the same law, and KN's diagonal term is a centred constant
  in sigma, so the Gibbs measures and E log Z agree exactly.
- **q.** Lean takes any solution of q = E tanh^2(beta sqrt q Z + h). For h != 0 it is unique. A negative q is impossible,
  so sqrt of a negative number does not occur.
- **AT condition.** E(1 - tanh^2)^2 = E sech^4; matches Lopatto (2) and KN (1.3).
- **Formula** (`Talagrand/ATLine/ReplicaSymmetricFormula.lean`, l. 420): matches Lopatto, Theorem 1.1, and also covers
  h <= 0 and beta <= 0. At h = 0 it is the case beta^2 <= 1; a solution q > 0 at h = 0, beta > 1 is covered by the
  statement, but there the hypothesis should never hold, since RS fails for beta > 1. This does no harm.
- **Overlap tail** (l. 329): KN, Corollary 3.3, with s = cos^2 t. Lean fixes (beta, h); KN are uniform on
  compact sets K. The docstring claims only what is proved.
- **Second moments** (`OverlapSecondMomentLimit.lean`, l. 64): the replicon limit is 4 times KN (1.12) at s = 1, and the 4 is
  right: (sigma1 - sigma2).(sigma3 - sigma4)/M = R13 - R14 - R23 + R24, whose second moment is
  4(A - 2B + C). Lean has the limit at a fixed point and s = 1 only, as its header says.
- **The constant V is KN's sigma^2.** V agrees with sigma^2 of KN, Theorem 1.2, to 12 or more digits at four points
  (beta, h) = (0.5, 0.3), (1.2, 0.6), (2, 1.7), (1, 0.1). This is numerical, not a proof. It is worth a remark, because the CLT needs this identity.
- **System size.** The theorem on N + 1 spins multiplies by N + 1 and divides the overlap by N + 1, so there is no mismatch.
- **Rate** (`FreeEnergyRate.lean`, l. 309): KN (1.11), on compact sets, for both signs of h. KN also
  state RS - F_N >= 0; Lean has it separately (`sk_replica_symmetric_upper_bound`). Lean proves the rate
  for s = 1 only, as its header says.
- **Even moments** (`OverlapMomentBound.lean`, l. 69): all orders; KN Theorem 1.1 has only the second moment. The file gives
  that theorem as its reference without saying that the higher moments go beyond it (suggestion, not an error).
- **`skReplicaAverage%`**: this hypothesis defines nu as the Gibbs average, so it can always be satisfied.

## C. Literature check for step 2 of the extensions

### The AT condition: the plan's formula is already published

AT(alpha) = alpha E[F''(sqrt q z)^2] E[(1 - tanh^2(z sqrt r))^2] agrees term by term with two published conditions.

1. **Bolthausen–Nakajima–Sun–Xu, arXiv:2111.02855, Lemma 3.11, Eq. (3.18).**
   AT(alpha; U) = alpha E[(F_q)'(sqrt q Z)^2] E[th'(sqrt psi Z)^2] <= 1, for a general activation U.
   Dictionary: U = e^f, psi = r, and their F_q is the *first derivative* of the plan's F (their (1.3), (1.4)), so
   (F_q)' = F''. The equations (1.5) for (q, psi) are the plan's. Identical, even in name.
2. **Obuchi–Kabashima, arXiv:0910.2281, Eq. (34)**, half-space at margin 0, with replica number n. At n = 0 it reads
   alpha/(1-q)^2 * int Dz (E''/E - (E'/E)^2)^2 * int Dz cosh^{-4}(sqrt(qhat) z) <= 1, with argument sqrt(q/(1-q)) z.
   Here F(x) = log E(x/sqrt(1-q)), so F'' = (log E)''/(1-q). Its square gives the factor 1/(1-q)^2, and qhat = r. Identical.
   I read the formula from the rendered page. They refer to their [14] for the derivation, which I did not read.

Also, Ding–Sun (arXiv:1809.07742), condition (5), is the same quantity in another form (the slope of the fixed-point map), and they
call it "essentially" the AT condition. I did not verify this by a separate calculation.

**The plan's numbers are confirmed** by an independent floating-point computation (`review-notes/at.py`):
0.544 (half-space, 0.833; q = 0.5639, as in Ding–Sun), 1.765 (|x| >= 1.5, 0.33), 2.939 (|x| >= 2, 0.2). For the half-space at margin 0, AT = 1 at alpha = 1.0147, above the
capacity 0.833 and consistent with the AT line at n = 0 in Figure 4 of arXiv:0910.2281.

**Changes suggested to the plan:** replace "We derived AT(alpha) by hand and have not compared it" by a citation of (3.18) and (34).
AT(alpha) itself is not new. BNSX prove only that their AMP recursion converges when AT <= 1; they do not prove replica symmetry up to that line.

### Minimizers of the perceptron formula

I found no published proof that (a) AT(alpha) > 1 rules out a constant minimizer, (b) AT(alpha) <= 1 gives a constant minimizer, or
(c) limiting overlaps minimize the formula. So steps 4, 5 and 9 look open. This is absence from a limited search, not a proof of novelty:
arXiv listings for "perceptron" with "Parisi", "Thouless" or "replica symmetry", and "Ising perceptron"; and web searches.

- **Fu–Sohn, hexagon:2610.00154** (local copy): state that they do "not identify a constant-path optimizer" and "do not determine optimizer structure".
- **Franchini–Concetti–Bardella, arXiv:2610.39141 (29 Oct 2026), not in the plan.** Derives a Parisi-type functional for the Ising perceptron
  and recovers Gardner's formula as its replica-symmetric case. Its abstract mentions neither minimizers nor the AT condition. **I read
  only the abstract page; someone should read the paper before steps 4 and 5 are called new.**
- **Huang–Sellke–Sun, arXiv:2608.29416 (Aug 2026)**: algorithmic thresholds for perceptrons by stochastic control. Related, not about the minimizer (listing only).
- **Du–Gong–Huang–Li, arXiv:2610.31736 (Oct 2026)**: free-energy CLT for *symmetric* perceptrons (listing only).
- **Issa, arXiv:2407.13846**: uniqueness of optimizers for some permutation-invariant models; not the perceptron (listing only).
- **Zhao–Qiu–Xie–Huang, arXiv:2111.13302**: physics; equates an algorithmic instability with the RS instability of the binary perceptron.

A caution for step 9: for general mixed p-spin models the AT condition does not characterize the RS region (counterexamples in Mourrat–Schertzer,
arXiv:2602.04383, cited by Lopatto). So AT(alpha) <= 1 may fail to be enough for some f, as the plan already says.

## Not checked

- Axioms on the new build (new Tau Ceti version): the coordinator has not given the go-ahead. `git diff 2a1b3fbd HEAD` shows no
  change under `SpinGlasses/` at 4b01ce77, but dependencies changed, so A1 must be repeated.
- A full build. Proofs were not read line by line in A2, only statements and definitions.
- Reference [14] of arXiv:0910.2281; the full texts marked "listing only" or "abstract page".
