# Deep linear networks and current mathematics: a plan

Date: 24 December 2026. Setting: a network without activation function, `z = W_L ... W_1 x`, with independent Gaussian weights at initialization, hidden widths `n_l`,
weight variances `C_l / n_(l-1)`, and possibly biases. `Q(x)` is the mean square of the coordinates of `x`.

## Recommendation in short

1. Finish directions 1 and 2 now. They are classical, short, and they correct a misleading picture: at fixed width the moments diverge with the depth while the
   network itself collapses to zero. (No choice needed; I am proving them.)
2. Next, choose direction 5, the depth theorem for training time. It is the only direction where two recent papers seem to disagree, and I found no
   formal proof of either claim. Start with the balanced case, which is a clean theorem about ordinary differential equations.
3. Direction 4, the exact Bayesian posterior, is the best second choice. It is exact finite-width mathematics and uses what we have, but the results are known.
4. Direction 3, distances between laws, is useful for the library; as mathematics it is mostly known.

What we have in Lean: for one input the output has the law of `sqrt(V) g`, where `g` is a standard Gaussian vector and, without biases,
`V = (prod C_l) Q(x) prod r_l` with independent factors `r_l` distributed as `chi^2(n_l) / n_l`. This exact formula holds for every depth and all widths and is the source
of directions 1 and 2. On several inputs we have the covariance, the dependence on the Gram matrix only, a bound for the characteristic function, and weak limits.

## 1. Depth and width growing together: the log-normal limit

**Known.** Hanin and Nica, "Products of many large random matrices and gradients in deep neural networks" (arXiv 1812.05994), Theorem 1: for weights with a symmetric law without
atoms and all moments finite, the logarithm of the normalized squared norm of the output is close to the Gaussian law with mean `-b/2` and variance `b`. For a linear
network with Gaussian weights `b = 2 sum 1/n_l`. The error in the Kolmogorov distance is of order `(sum 1/n_l^2)^(1/5)` for `b` in a compact set away from 0. For Gaussian weights
and equal widths they note in Section 1.1 that the limit follows from the chi-square formula and the central limit theorem.
For several inputs, Li, Nica and Roy, "The neural covariance SDE" (arXiv 2206.02768), Propositions 3.4 (iii) and 3.10 (iii), describe the limit of the covariance matrix
by the driftless stochastic differential equation `dV = Sigma(V)^(1/2) dB`.

**The hint is true.** If `sum 1/n_l -> r` and all widths tend to infinity, `log prod r_l` tends to `N(-r, 2r)`. This agrees with our limits of the moments, `exp(k (k-1) r)`.
The moments alone do not prove it, because a log-normal law is not determined by its moments (Tau Ceti has a proof of this fact).

**In Lean.** Proved today, not yet built with the library: a general theorem. If the independent positive factors `X_j` have mean one, the variances sum to `v` in the limit
and the fourth central moments sum to zero, then `sum log X_j` tends to `N(-v/2, v)`. No identical laws are assumed. The proof has no truncation of the logarithm near zero.
**Missing.** The step from the factors to the output of the network. Effort S.

**Open or not found.** I found no Lean or other formal proof. The optimal rate in the Kolmogorov distance for Gaussian weights is a possible small new result: the
exponent 1/5 is not optimal for exact chi-square factors. There the classical Berry-Esseen theorem should give an error of order `sum n_l^(-3/2)` while `b` stays bounded away from 0: for `n` layers of
width `n` this is `n^(-1/2)`, against `n^(-1/5)` from Theorem 1. This is my own estimate on paper, not a proof. Effort M. I did
not search exhaustively for such a result.

## 2. Fixed width, growing depth: moments and typical behaviour disagree

**Known.** This is the law of large numbers for `log r_l`. Hanin and Nica state in Section 1.1 that `(1/d) log` of the squared norm converges almost surely. The constants are the
Lyapunov exponents of products of Gaussian matrices (Newman; I saw his formula only as quoted in later papers).

**The hint is true.** Put `lambda_n = E log(chi^2_n / n) = log(2/n) + psi(n/2)`, with the digamma function `psi`. Jensen's inequality gives `lambda_n < 0`. For equal widths `n`
and one weight variance `C`, `(1/h) log V` tends to `log C + lambda_n` almost surely. So at the critical value `C = 1`, where the covariance is constant, the output tends to
zero in probability, while every moment of order at least four tends to infinity. The network is stable in the typical sense only at `C = exp(-lambda_n) > 1`.

**Possible misprint in the source.** The arXiv text of Hanin and Nica, Section 1.1, says that for bounded widths `log Z_d` tends to plus infinity almost surely. By the
computation above it tends to minus infinity in their normalization. I read only the arXiv file, not the journal version.

**Missing in Lean.** Integrability of `log` under the chi-square law, strict Jensen, the strong law on our product space, transfer to the network. Effort S.

## 3. Distances between the output law and the Gaussian law

**Known.** Favaro, Hanin, Marinucci, Nourdin and Peccati, "Quantitative CLTs in deep neural networks" (arXiv 2307.06092, version 5): Theorem 3.3 gives the rate `1/n` in total variation and
Wasserstein-1 distance for one input and one output, with matching lower bounds; Theorem 3.6 gives `n^(-1/2)` in the convex distance for finitely many inputs. The paper conjectures `1/n` there. Trevisan
(arXiv 2312.11737) has `1/n` in Wasserstein-2 distance for finitely many inputs when the limiting covariance is invertible; I know this only from the abstract and a table in a later paper.
The constants in these theorems depend on the depth in a way that is not explicit.

**In Lean.** For the characteristic function on several inputs an error of order `sum 1/n_l`, with explicit constants for every depth, and a proof that the order is optimal.

**Next step.** For one input the exact formula gives an explicit total variation bound: the distance between two centred Gaussian laws in dimension `N` is controlled by the ratio of the variances, and `V` has
variance of order `sum 1/n_l`. This gives the order `(sum 1/n_l)^(1/2)` at once; the order `sum 1/n_l` needs a second-order expansion of the Gaussian density. An explicit dependence on the depth would be a
modest improvement for linear networks. Effort M. Nothing here needs new theory.

## 4. Bayesian deep linear networks

**Known.** Hanin and Zlokapa, "Bayesian interpolation with deep linear networks" (arXiv 2212.14457), Theorem 3.1: for one output and noiseless data, the evidence and the posterior
are explicit in Meijer G-functions, for all depths and widths. Theorems 3.4, 3.6 and 3.8 give limits; the parameter `L P / N` (depth times number of data points over width) governs them.
Bassetti, Gherardi, Ingrosso, Pastore and Rotondo (JMLR 26, 2025; arXiv 2406.03260), Proposition 1: with `D` outputs and widths larger than `D`, the joint law of the outputs on any batch is a mixture of
Gaussian laws whose mixing law is built from independent `D x D` Wishart matrices. Proposition 6 is the posterior for Gaussian noise; Propositions 8 and 10 are large deviation principles.

**What this means for us.** For `D = 1` the Wishart matrices are our chi-square factors. So without biases the outputs of one neuron on a whole batch are `sqrt(prod r_l)` times one
Gaussian vector with the infinite-width covariance. We have this for one input; the extension to a batch is short (effort S) and gives the exact prior.
From there the posterior variance for Gaussian noise is a quotient of two integrals over `prod r_l` (effort M). Meijer G-functions are not in Mathlib as far as I know; one can state the results as integrals.
Wishart laws for `D > 1`: effort L.

**Open according to these papers.** Exact results with nonlinear activations; the first paper treats one output only.

## 5. Depth and training time (roadmap item 15)

**Known.** Watanabe, Karakida and Teramae, "Depth improves training-time scaling for difficult tasks in deep linear networks" (arXiv 2610.35514, October 2026). Data covariance with eigenvalues `i^(-a)`, target coefficients
`i^(-b)`, difficulty `p = (a + 2b - 1)/a > 0`, population gradient flow for the squared loss, `L` layers, small random initialization. The time `t` is counted from the moment `t_e` when the network leaves the neighbourhood of zero. Theorem 4.5 (precise form: Theorem F.1, under Assumption B.1) says: with high
probability, for large input dimension `d` and on a finite window of times whose end is given by `tau = c d^a`, the loss is up to constants
- `t^(-p L / (1 + p (L-1)))` for `p < 1`, so faster with more layers;
- `t^(-1) (log t)^(-(L-1)/L)` for `p = 1`;
- `t^(-p)` for `p > 1`, independent of the depth.
Proposition 4.4 (precise form: Proposition E.6): in the time `tau` with `d tau = |theta|^(2(L-1)/L) dt` the loss is of order `tau^(-p)` for every depth.

Bordelon and Pehlevan, "Deep linear network training dynamics from random initialization" (arXiv 2502.02531), predict an exponent that does not depend on the depth.

**Is it a contradiction?** Watanabe and coauthors say that the earlier argument uses a scaling relation of the two-layer network for all depths without proving it. They also say that the two settings
"are therefore not directly comparable". So a Lean proof would settle the new theorem in its own setting. It would not refute the earlier paper as such. Our roadmap says "would settle which claim holds"; that is too strong.
I have read the main text of the new paper and the statements of its appendix, not checked the proofs, and I have read only the abstract of the earlier one.

**What our Lean gives.** The deep linear files concern initialization, not training. They help only in the last step, random initialization.

**Proposal, in three steps.**
1. The balanced flow: `d theta/dt = |theta|^(2 - 2/L) (I + (L-1) P) Sigma (beta - theta)`, where `P` is the projection onto `theta`. Prove the change of time and the law `tau^(-p)`, then
   the three cases. This contains the whole depth effect. In infinite dimension one can hope for all large times instead of a window; I have not proved this. Effort M.
2. Gradient flow of the layers: the conserved differences `W_k W_k^T - W_(k+1)^T W_(k+1)` give step 1 up to an error (their Proposition A.4). Effort M.
3. Small random initialization in high dimension with probability bounds (their Lemma A.5 and Assumption B.1). Effort L.
Step 1 alone already shows that the exponent depends on the depth for `p < 1`.

## 6. Not verified

- The journal versions of all papers; I read arXiv files; for the paper of Favaro and coauthors I saw the statements only through a web reading tool. Theorem numbers may differ.
- The proofs in arXiv 2610.35514.
- Newman's paper, and Trevisan's theorem in the original.
- Whether a rate better than the exponent 1/5 in direction 1 has been published.
