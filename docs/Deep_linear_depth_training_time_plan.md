# Does depth shorten the training time of deep linear networks? Reading and plan

Date: 24 December 2026. This is the detailed plan for direction 5 of `Deep_linear_networks_plan.md` (roadmap item 15).

Throughout, `L` is the number of **trainable weight matrices**. Bordelon and Pehlevan write `L` for the number of hidden layers, which is `L - 1` here.

## 1. Answer in short

- The two papers make incompatible predictions for hard tasks as soon as there are three trainable matrices. With task exponent `0 < p < 1` the loss should decay like
  `t^(-2p/(1+p))` for every depth `L >= 2` (Bordelon and Pehlevan, 2025), or like `t^(-pL/(1+p(L-1)))` (Watanabe, Karakida and Teramae, 2026). For `L = 2` the two exponents agree.
- The question is the same: population gradient flow, squared loss, a network with random initial weights, power-law data. The limits are taken in a different order, so the second paper alone does not
  refute the first one. The first derivation is heuristic, the second is a written proof.
- I read the whole second paper with its appendices and found no error. I expect the depth law to hold in both orders of limits. Then the claim of the first paper for `L >= 3` is wrong. **This is not proved yet.**
  Stage 5 below is the theorem that decides it in the infinite-width limit, together with a known theorem on that limit.
- There is a short proof of the depth law for balanced weights, different from the one in the paper, which works for every convex loss and for all large times. It is the core of the plan.

## 2. The two papers

### Watanabe, Karakida, Teramae, "Depth improves training-time scaling for difficult tasks in deep linear networks", arXiv 2610.35514v1 (26 October 2026)

| Item | What the paper assumes |
|---|---|
| Model | `f(x) = theta . x` with `theta^T = W_L ... W_1`, one output, hidden widths `n_k` of the same order as the input dimension `d` (Section 3) |
| Data | population loss `1/2 |Sigma^(1/2) (beta - theta)|^2`, `Sigma = diag(c i^(-a))`, `beta_i = c' i^(-b)`, no label noise (equations (1), (2)) |
| Task exponent | `p = (a + 2b - 1)/a > 0`; hard means `p < 1` |
| Training | gradient flow on all layers with the same rate, time `t` (equation (4)) |
| Initialization | independent `N(0, s^2/n_(k-1))` entries. Small initialization, Assumption B.1: `s^2 <= delta` for `p < 1`, `s^2 <= delta (log d)^(-(L-1)/L)` for `p = 1`, `s^2 <= delta d^(-a(p-1))` for `p > 1`. For `p < 1` also `s = 1` |
| Limits | `L` fixed; `d` large and finite, widths of order `d`; the law holds on a window of times that ends at `tau = c_0 d^a`, where `tau` is the integral of `|theta|^(2(L-1)/L)`. The window becomes infinite with `d` |
| Time | small initialization: `t` counted from the time `t_e` when the network has left the neighbourhood of zero; `t_e` is of order `1`, `log(1/s)`, `s^(-(L-2))` for `L = 1`, `L = 2`, `L > 2` (Corollary B.4) |

Results. Theorem 4.5 is the informal and Theorem F.1 the precise statement: with probability at least `1 - C exp(-c d)`, uniformly on the window, the loss is of order

- `t^(-pL/(1+p(L-1)))` for `p < 1`,
- `t^(-1) (log t)^(-(L-1)/L)` for `p = 1`,
- `t^(-p)` for `p > 1`.

Corollary 5.1 (precise: Corollary F.2) gives the first line for the standard initialization `s = 1`, with `t` counted from 0. Status: a rigorous proof in Appendices A to F. The authors state that they used
generative AI tools also for writing and formalizing proofs, and that they verified the result. I followed the proofs step by step and found no gap; I did not check every constant.

### Bordelon, Pehlevan, "Deep linear network training dynamics from random initialization", arXiv 2502.02531v3 (16 June 2025), ICML 2025, PMLR 267

| Item | What the paper assumes |
|---|---|
| Model | equation (1): one output, `L - 1` hidden layers of equal width `N`, output divided by a further factor of order `N^(1/2) gamma_0` (mean-field scaling); the function at time 0 is subtracted (equation (106)) |
| Data | Section 4 and Appendix E: Gaussian inputs with `lambda_k ~ k^(-alpha)`, `(w*_k)^2 lambda_k ~ k^(-alpha beta - 1)` (equation (20)). So their `alpha, beta` are `a, p` above |
| Training | gradient descent or online SGD; the scaling law is for "the gradient flow limit" |
| Initialization | all entries `N(0, 1)` before the scaling factors, so of order one, with the parameter `gamma_0` fixed; the ansatz (113) is written for `gamma_0 -> 0` |
| Limits | input dimension infinite, then `N` and the batch size to infinity at fixed time, then `t` large |

Claim, equation (21) and (116): the limit `N -> infinity` of the loss behaves like `t^(-2 beta/(1+beta))` for `beta < 1` and like `t^(-beta)` for `beta >= 1`. The text after (21) says: "our theory shows that this
improved exponent for the hard task regime due to non-lazy dynamics is in fact the same for deeper networks as well." There is no theorem.
Status: heuristic. Appendix E.1 takes `d v_k/dt = -lambda_k K(t) v_k` with one scalar kernel (112), assumes `K(t) = 1 + gamma_0^2 t^(chi-1)` for small `gamma_0` (113), and then "Following the
self-consistency argument, we find that the kernel must scale as `K(t) ~ t^(1-beta chi)`", hence `chi = 2/(1+beta)` (115). The depth does not enter anywhere.

### Where the argument uses two layers

When the weights are close to balanced, all `L` matrices have the size `|theta|^(1/L)`, and the kernel is of order `|theta|^(2(L-1)/L)`. With `|theta|^2` of order `t^(chi(1-p))`, the self-consistency condition is
`chi - 1 = chi (1-p)(L-1)/L`, so `chi = L/(1+p(L-1))`. The condition used in the paper, `chi - 1 = 1 - p chi`, is this one for `L = 2` and differs from it for `L >= 3`. This is also the criticism in Section 2 of the
second paper. For small `gamma_0` the ansatz describes at best the time during which `gamma_0 |theta|` is small, and then the kernel is still close to its initial value (my estimate, not a proof).

The numerical evidence of the first paper does not decide the question. Figure 6(c) has `L = 4` hidden layers, online SGD with batch size 16 and times up to about `10^3`, compared with the line `t^(-2 beta/(1+beta))`; the caption does not
give `beta`. For `beta = 0.6` the two candidate exponents for five matrices are 0.75 and 0.88.

### Verdict

They answer the same question in two orders of limits, and for `L >= 3` at most one answer can hold in a given order. The later authors write that the two settings "are therefore not directly comparable"; this is correct for the theorems as
stated, because width and dimension grow together in one paper and the dimension is infinite in the other. The question is well posed.

There is a rigorous description of the infinite-width limit: Chizat, Colombo, Fernandez-Real, Figalli, "Infinite-width limit of deep linear neural networks", arXiv 2211.16980v1, Theorem 2.2. For three trainable matrices, fixed input
dimension and a fixed number of gradient descent steps, the predictors converge to those of a deterministic linear network on the sequence space `l^2`, whose first matrix starts as an isometry and whose middle matrix starts as
a fixed bounded operator. For more matrices their Section 6 gives the same picture, which they call "formal". So a theorem about **all** linear networks with bounded weights on Hilbert spaces covers the infinite-width limit as well.

## 3. Proposed statements

### 3.1 The core: balanced weights, any convex loss

Let `H` be a real Hilbert space, `f : H -> R` convex and differentiable, `L >= 1`. If the weights are balanced, meaning `W_k W_k^T = W_(k+1)^T W_(k+1)`, the network is described by one vector `z` in `H` with `|z| = |theta|^(1/L)`,
`theta = |z|^(L-1) z`, and
`dz/dt = -|z|^(L-1) grad f(theta)`   (equation (7) of the second paper without its error term, for the squared loss).

**Theorem A (energy inequality).** With `s(t)` the integral of `|z|^(L-1)` over `[0, t]`, for every `u` in `H`

`s(t) (f(theta(t)) - f(u)) + D(u, z(t)) <= D(u, z(0))`, where `D(u, z) = L/(L+1) |u|^((L+1)/L) + 1/(L+1) |z|^(L+1) - <z, u> >= 0`.

For `L = 1` this is the classical inequality for gradient flow, in the library as `ConvexOpt.gf_convex_convergence`. The reason: in the time `s` the balanced flow is a mirror flow with the potential `L/(L+1) |theta|^((L+1)/L)`.
For `L = 2` the potential `|theta|^(3/2)` is in Azulay et al., arXiv 2102.09769, Proposition 1.

**Theorem B (rate).** Suppose `f >= 0` and for some `q > 0` and all large `R` the infimum of `f` over the ball of radius `R` is of order `R^(-q)`.
- Lower bound, for every `z(0)`: the loss is at least `c t^(-qL/(qL+2))` for all large `t`.
- Upper bound, **if the loss at some time is smaller than `f(0)`**: the loss is at most `C t^(-qL/(qL+2))` for all large `t`.

For `L >= 2` the condition in the upper bound is also necessary: if it fails, the loss stays above `f(0) > 0` for ever. It is sufficient because the loss decreases, so `theta` stays in a set `f <= f(0) - delta`, which has a positive distance
from 0, and `s(t)` grows at least linearly. The lower bound needs only an upper bound on `|theta|`, and a small `|theta|` makes the loss larger.
For `L = 1` the time `s` is `t` and no condition is needed.

**Why "nonzero `z(0)`" is not enough** (an error in the first version of this plan, found by the coordinator). In the time `s` the flow can pass through `z = 0` with positive speed, and in the time `t` it needs infinitely long to get there.
Example with all hypotheses of Theorem B, `H = R`, `L = 2`, `q = 1`: let `f(x) = 2 - x` for `x <= 1` and `f(x) = 1/x` for `x >= 1`. This `f` is convex and differentiable, and its infimum over the ball of radius `R >= 1` is `1/R`.
The balanced flow from `z(0) = -1` is `z(t) = -exp(-t)`, so `theta(t) = -exp(-2t)` and the loss `2 + exp(-2t)` tends to `f(0) = 2`, not to 0.
The same happens for the squared loss: with `f(x) = (1-x)^2/2` and `z(0) = -1` the solution is `z(t) = -(2 exp(2t) - 1)^(-1/2)` and the loss tends to `1/2`.

So the exponent grows with the depth and tends to 1. The whole information about the task is the number `q`.

**Theorem C (power-law tasks).** For `lambda_i` of order `i^(-a)`, `beta_i` of order `i^(-b)`, infinitely many coordinates and `0 < p < 1`, one has `q = 2p/(1-p)`, and the rate of Theorem B is `t^(-pL/(1+p(L-1)))`. The upper bound inherits the condition that the loss at some time is smaller than the loss `f(0)` of the zero predictor.
Here `beta` itself is not in `l^2`; the loss is defined all the same and its infimum 0 is not attained.
**Corollary.** For `L >= 3` and every balanced start for which the loss gets below `f(0)`, the product of the loss and `t^(2p/(1+p))` tends to 0. So the exponent `2p/(1+p)` is false for these balanced networks with three or more matrices, whatever their width. (Such starts exist: `z(0)` a small positive multiple of `Sigma beta`.) Bordelon and
Pehlevan do not treat balanced networks. So the corollary says that `2p/(1+p)` is not the exponent of balanced networks with `L >= 3`. It is not a counterexample to equation (21), because random weights of order one are not balanced.

Numerical check of the balanced flow, `10^7` coordinates, `a = 2`, local exponent at `t = 10^4`:

| `p` | `L = 1` | `L = 2` | `L = 3` | `L = 5` |
|---|---|---|---|---|
| 0.4 | 0.400 (law 0.400) | 0.572 (0.571) | 0.668 (0.667) | 0.773 (0.769) |
| 0.6 | 0.600 (0.600) | 0.752 (0.750) | 0.820 (0.818) | 0.885 (0.882) |

### 3.2 The statement that settles the point

**Theorem D (goal; not proved, only sketched).** Let `L >= 2`, let `H_0 = l^2`, let `H_1, ..., H_(L-1)` be any nonzero real Hilbert spaces and `H_L = R`. Let `W_k(t) : H_(k-1) -> H_k` be bounded operators that solve the gradient flow of the squared loss for a power-law task with
`0 < p < 1`. Suppose that the loss at some time is smaller than the loss of the zero predictor. Then the loss is of order `t^(-pL/(1+p(L-1)))` as `t -> infinity`.

- No smallness, no balance, no randomness, no condition on the width. The only exception are networks that never get below the loss of the zero predictor.
- It contains all networks of finite width with bounded first matrix, and the infinite-width limit of Theorem 2.2 of Chizat and coauthors in the version with infinitely many coordinates.
- With constants that depend only on the size of the initial weights and the gap in the loss, it also gives the window of the second paper for finite `d` and `s` of order one.

The idea: the matrices `W_k W_k^T - W_(k+1)^T W_(k+1)` do not change in time, so they stay bounded, while `|theta|` tends to infinity because `beta` is not in `l^2`. So the network becomes relatively balanced, and Theorem A holds with an error of
relative size `|theta|^(-2/L)`. **I have only a sketch of this argument, not a proof.** The statement may still need changes.

### 3.3 What must be said with care

- Theorem D does not speak about infinite input dimension at finite width with entries of variance `1/N` in the first matrix. That matrix is not a bounded operator on `l^2`, and there the finite width slows down the training (Figure 6 of the first paper).
- Equation (21) takes `N -> infinity` at fixed `t` and then large `t`. To refute it literally one also needs the infinite-width limit for infinitely many coordinates in continuous time. The published theorem has a fixed dimension, discrete steps and three matrices.
- For `p >= 1` the depth does not change the power. Theorem B does not apply, and the sharp rate needs the argument of Appendix E of the second paper.

### 3.4 What already follows from our files on deep linear networks

Only the random start: `MLPShape.map_eval_linear_gaussianInit` and `MLPShape.map_meanSq_eval_linear_gaussianInit` give the exact law of the initial predictor on one input as a product of chi-square factors, which is the content of equations (69) to (71)
of the second paper. Nothing on training follows from them. From the rest of the library: `ConvexOpt.gf_convex_convergence` (the case `L = 1`), `ConvexOpt.IsConvex`, and bounds for the norm of Gaussian matrices in
`ForMathlib/Probability/Distributions/Gaussian/Matrix/GaussianMatrixNorm.lean`.

### 3.5 Does the second paper treat starts with a loss above that of the zero predictor?

Yes. I checked this point in the proof of Corollary F.2 (standard Gaussian weights, `s = 1`, one output), after the counterexample above.
- Lemma A.5, equation (65): with probability at least `1 - C exp(-c min(1, eta^2) d)` the loss at time 0 is at most `f(0) + C (eta r + eta^2 r^2)`, where `r = |theta(0)|` is of order one and `eta > 0` is a fixed small number.
  So such starts are allowed, but the excess is small. The reason is that `theta(0)` has a uniformly random direction, which is almost orthogonal to `Sigma beta` in high dimension, and `trace Sigma = o(d)`.
- Equation (66): on the same event the gradient at time 0 is at least a constant that does not depend on `eta`.
- Lemma B.7, equations (115) to (120): during a fixed short time the gradient and the product `W_L ... W_2` stay bounded below, so the loss drops by a fixed amount. This is more than the excess when `eta` is small. So the loss gets below `f(0)` by a constant,
  and then `|theta|` stays bounded below for all later times.

The choice of the constants is not circular: the drop does not depend on `eta`. Starts from which the network runs into 0 have positive probability for each fixed `d`; they are in the exceptional event of probability `C exp(-c d)`. For small initialization
the same point is in Proposition B.2, equations (80) to (90). I see no gap here.

## 4. Novelty

Searched on 24 December 2026: web search on depth and training-time exponents, on mirror flow and balanced deep linear networks, and on Lean proofs; Lean search over Mathlib.
- The depth law for quadratic power-law tasks is due to Watanabe, Karakida and Teramae.
- Mirror flow with a change of time for linear networks is known for `L = 2` (Azulay et al.).
- I did not find: Theorem B for general convex losses with the exponent `qL/(qL+2)`; the law for all large times and all bounded initial weights (Theorem D); a formal proof of any of these. I do not claim that they are new. Theorem A for general `L` is a short
  computation that experts may consider known.

## 5. Lean stages

State on 24 December 2026: stages 1 to 4 are written. Open are stages 5 and 6.

| Stage | Content | Effort | Useful by itself |
|---|---|---|---|
| 1 | Theorem A: the balanced flow, `D >= 0`, monotone loss, the energy inequality, the counterexample of Section 3.1; the bound `s(t) (f(theta(t)) - f(u)) <= D(u, z(0))` | S | yes: a convergence theorem for every convex loss and every depth |
| 2 | Theorem B: upper and lower bound | M | yes: the general depth law |
| 3 | Theorem C and its corollary: the approximation numbers of a power-law task on `l^2`, comparison of the exponents | M | yes: disproof of the depth-free exponent for balanced networks |
| 4 | Networks: gradient flow of the product of `L` operators, the conserved differences, balanced start gives stage 1; existence of the solutions for all times | M | yes: conservation law for general networks |
| 5 | Theorem D: bounds for unbalanced weights (their Lemma A.3 and Proposition A.4), the energy inequality with error | L | the decisive statement |
| 6 | Finite dimension with Gaussian initial weights: Corollary F.2 of the second paper, from stage 5 with explicit constants, the norm bounds and the law of the initial predictor | L | the published theorem for `p < 1` |

Stage 3 is written: `PowerLawTask.lean` and `PowerLawRate.lean` in the same folder. The bounds for the eigenvalues and the target coefficients are two-sided, not exact powers. The Lean theorems contain the rate with the
exponent `pL/(1+p(L-1))`, the comparison with `2p/(1+p)` for `L >= 3`, and the existence of a flow with this rate from a start with one coordinate. For `p >= 1` (that is `b >= 1/2`) the infimum of the loss over the ball of radius `R` is smaller
than every power of `R`. This is proved too, so Theorem B cannot be applied there.

Stage 4 is written: `WeightFlow.lean` and `WeightFlowRate.lean`. The layers are bounded operators between real Hilbert spaces of any dimension, and the network has one output. The differences `W_(k+1)^T W_(k+1) - W_k W_k^T` are constant along gradient flow
(Arora, Cohen and Hazan, arXiv 1802.06509, Theorem 1 with equations (7) to (9)). Balanced weights have rank one and stay balanced, and the predictor is `|z|^(L-1) z` with a solution `z` of the balanced flow. This step needs no assumption on `f`.
Gradient flow exists for every balanced start with a loss below `f(0)`, and Theorems B and C hold for the matrices. Such starts exist for all hidden spaces that are not zero.

The existence and the uniqueness of the balanced flow are written: `BalancedFlowExistence.lean`. The assumptions are a loss that is bounded below and a gradient that is Lipschitz on balls. The proof uses the flow theorem in `Optimization/NTK/Foundations/ODE.lean`.

Stage 2 is written: `Optimization/Renormalization/DeepLinear/BalancedFlowRate.lean`, with `ForMathlib/Analysis/Calculus/RpowDerivBound.lean` for the differential inequalities. The Lean theorem says that the exact rate holds if and only if the loss at some time is below `f(0)`.
The upper bound of Theorem B uses both bounds for the infimum of `f` over balls, not only the upper one, and so does the lower bound of Theorem B. With only the upper bound for the infimum the weaker rate `s^(-qL/(qL+L+1))` in the time `s` is proved.

Stage 1 is written: `Optimization/Renormalization/DeepLinear/BalancedFlow.lean` and `ForMathlib/Analysis/InnerProductSpace/NormPowSMul.lean`. The derivation of the balanced flow from the matrices is in stage 4.

Not planned now: `p >= 1`, small initialization with the time `t_e`, stochastic gradients, the infinite-width limit itself.

After stage 4 one can say: `2p/(1+p)` is not the exponent of balanced networks with `L >= 3`. After stage 5 one can say: the conclusion of the first paper fails in the infinite-width limit as described by Chizat and coauthors.

## 6. Papers

| Paper | Read | Licence, copy |
|---|---|---|
| arXiv 2610.35514v1 | completely, with appendices | arXiv non-exclusive licence: no copy in the repository |
| arXiv 2502.02531v3 | main text except parts of Section 3, Appendix E in full; the derivation of the mean-field equations in Appendices A to D not read | CC BY 4.0: `docs/literature/Neural_networks/` |
| arXiv 2211.16980v1 | introduction, Section 2, start of Section 6; proofs not read | arXiv non-exclusive licence: no copy |
| arXiv 1802.06509v2 (Arora, Cohen, Hazan) | Section 5 (Theorem 1, Claim 2), start of the proof in Appendix A.1 | arXiv licence not checked: no copy |
| arXiv 2102.09769v1 | Section 5, Proposition 1 with proof | arXiv non-exclusive licence: no copy |

A simulation of the case in between, random weights of order one, width 600 and an isometric first matrix, was started with `p = 0.4`. For two matrices the local exponent rises from 0.44 to 0.56 up to `t = 3000`, towards the common value 0.571.
The runs with three and four matrices were repeated on the cluster with a longer time limit and are still running. The local exponent of the loss on a time interval `[t/2, t]` is so far:

| Interval | three matrices (depth law 0.667) | four matrices (depth law 0.727) |
|---|---|---|
| [16, 32] | 0.578 | 0.590 |
| [32, 64] | 0.592 | 0.607 |
| [64, 128] | 0.593 | 0.643 |
| [128, 256] | 0.606 | 0.669 |
| [256, 512] | 0.622 | 0.666 |
| [512, 1024] | 0.630 | not finished |
| [1024, 2048] | 0.631 | not finished |

The later values are above the depth-free exponent 0.571 and below the depth law. The last two values for three matrices are almost equal, and the last value for four matrices is slightly smaller than the one before, so the runs do not show that the exponent reaches the depth law. The values are closer to the depth law than to the depth-free one for the last intervals. But it is one random start, one width and a short range of times, so it is a hint and not a test.

The published versions were not compared with the arXiv versions.
