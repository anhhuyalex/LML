# Plan: M. Telgarsky, *Deep learning theory lecture notes* (2021)

Source text: `docs/DeepLearning_Telgarsky_source_text.md` (line numbers below refer to it).
Status words: **done** (Lean and blueprint), **link** (the result exists in LML, Mathlib or Tau Ceti;
the blueprint gets a short description with the equation of the source and a link), **open**.

## Statements

| Section | Statement | Status | Where, or what is missing |
| --- | --- | --- | --- |
| 2 | approximation by networks | done | `approximation.tex` |
| 3 | Barron, Maurey | done | `barron.tex` |
| 4 | NTK, Theorem 4.1, §4.3 | done | `ntk*.tex`; Theorem 4.1 on 2027-01-01 |
| 5 | Theorems 5.1–5.4, Lemmas 5.1–5.5 | done | `depth.tex` |
| 7 | Theorems 7.1–7.8, Lemmas 7.1–7.3 | done | `optimization.tex` |
| 8 | Lemmas 8.1–8.3, Theorem 8.1 (l. 2368–2560) | done | `ConvexOpt/{GradientDominance,NonlinearLeastSquares}.lean`; weaker condition on `α`, no largest singular value. Remark 8.3: the constants for shallow networks are in the NTK files |
| 9 | Lemma 9.2 (l. 2774) | done | `Clarke/EulerIdentity.lean`; any normed space, any real degree, no Rademacher theorem. Lemma 9.1 is Jensen's inequality, Mathlib `ConvexOn.map_integral_le` |
| 9 | Lemma 9.3 (l. 2803) | done | `Clarke/FlowConservation.lean`; only invariance under opposite scaling of two layers, no chain rule |
| 9 | Lemma 9.4 (l. 2864) | done | `ConvexOpt/HomogeneousModel.lean`; convex loss with `(ℓ')² ≤ ℓ`, any generalized gradients and step sizes |
| 9 | Chain rule, minimum norm path, stationary points (l. 2652–2675) | done | `Clarke/{PathDifferentiable,MinimumNormFlow}.lean`; stated without proof in the source |
| 10 | Propositions 10.1, 10.2 | done | `ImplicitBias/SmoothedMargin.lean` |
| 10 | Lemma 10.1, Theorems 10.1, 10.2 | done | `ImplicitBias/LinearSeparable.lean`, better bounds for all positive times; `EqualExamples.lean`: sharpness and counterexamples to the printed bounds |
| 10 | Lemma 10.2, Theorem 10.3 | done | `ImplicitBias/{HomogeneousFlow,HomogeneousNetwork}.lean`; no chain rule assumed, applied to deep ReLU networks |
| 12 | Theorems 12.1–12.3, Corollary 12.1 | done (links) | `generalization_networks.tex`, `rem:gen:links` |
| 13 | Theorems 13.1–13.5, Lemmas 13.1–13.5 | done | links in `generalization_networks.tex`; new in `RademacherGeneralization.lean`: separable spaces of parameters, margin bound (13.4). Example 13.2: `LinearPredictorGeneralization.lean`, any Lipschitz loss, separable inner product spaces |
| 14 | Lemma 14.1 | done | `RademacherComplexityOperations.lean`; also the closed convex hull |
| 14 | Theorem 14.1 (l. 3706) | done | `Depth/RademacherLayerPeeling.lean`; stronger bound without `2^L`; the printed bound is false for `d = 1` |
| 14 | Lemma 14.2, Theorem 14.2 (l. 3802), Remark 14.6 | done | same file; margin bound for networks in `Depth/NetworkMarginBound.lean` |
| 14 | Lemma 14.3 | done | `RademacherNormSum.lean`; every normed space |
| 15 | Theorems 15.1, 15.2 | done | `RademacherCovering.lean`; external covering numbers, no finiteness hypothesis |
| 16 | Theorem 16.1 | done | `PiecewiseConstantCover.lean`; fewer cells than printed; the printed bound is false for `ρ = 0` |
| 16 | Lemma 16.1 | done | `MaureyCovering.lean` (general), `Depth/SpectralCoveringNumber.lean`; reference matrix, exponent rounded down |
| 16 | Lemma 16.2, Theorem 16.2 | done | `CoveringNumberComposition.lean` (general step), `Depth/SpectralCoveringNumber.lean`; external covers |
| 16 | Remark 16.2 | done | explicit constants: `n R ≤ 12 K (1 + log⁺ (√n / 3))`; margin bound in `NetworkMarginBound.lean` |
| 17 | Theorem 17.1, Lemma 17.1 | done | `RademacherVCDimension.lean`; any fixed set of labels, samples with different laws |
| 17 | Lemma 17.2 (Sauer–Shelah), Lemma 17.3 (Radon), Theorem 17.2 | done (links) | Tau Ceti `VCDimSet.lean`, `VCDimTraces.lean`; new: `n ^ d + 1` and `(n + 1) ^ d`; Mathlib `radon_partition`; `VCDimLevelSets.lean` |
| 17 | Theorem 17.3, Remark 17.6 (threshold networks) | done | `VCDimComposition.lean`; `p ≥ 2` in place of `p ≥ 12`, any features, ordered fields, nodes with levels in any linear order; shatter coefficient stated separately. `Optimization/Depth/ThresholdNetworkVCDimension.lean`: layered networks (`MLPSpec`), a check that the abstract hypothesis can be satisfied. User decision 2027-01-01: Warren's theorem is not needed here, and the count for two-layer ReLU networks belongs to roadmap step 31 |
| 17 | Theorem 17.4, Remark 17.9 (ReLU networks) | done | `SignPatternCount.lean`, `Depth/NetworkVCDimension.lean`; `p L ≥ 3`; piecewise polynomial activations of degree `r`. Not proved: the printed count `(12 n L)^{pL}` |
| 17 | Theorem 17.5 (Warren) | not proved | quoted without proof in the source; replaced by the bound `(n r + 2)^p` |

Order of work: 9.2, 9.3, 9.4; 8; 10; 15.1, 14, 16; 12 and 13 as links; 17.

## Suspected errors of the source (each needs a counterexample before it becomes an erratum)

- Section 10: settled, see the errata section of `optimization.tex` and `rem:marginErrata`.
- Theorem 14.1: settled, `rem:gen:one-input`. Theorem 12.2 (centering) and Example 12.2: in the errata section.
- Section 17: settled, `rem:gen:vc`, `rem:gen:linear-vc`, `rem:gen:relu-vc`. `ln Sh ≤ VC · ln(n + 1)` is correct.

## Review answers

**Universality of the ReLU NTK (commit e05937494).** Q1: no equivalent in Mathlib, Tau Ceti or LML; Octo
and text searches on 2027-01-01 for the series, the sum over `Option`, the domination lemma and the
universality criterion were negative. Q2: the criterion holds for every compact space, every real inner
product space of features and every index type of powers; the domination lemma holds over `RCLike`.
Kept: the function `1` must come from a bias vector; without it, infinitely many even and infinitely many
odd powers are needed on a sphere, which no result here uses. Q3: general parts are in `ForMathlib`.
Q4: each proof is at most 45 lines. Q5: `NTK.isUniversal` uses all of them.

**Section 9 (Lemmas 9.2–9.4).** Q1: Mathlib has Euler's identity only for differentiable functions; Tau Ceti
and LML have no version for Clarke's differential and no conserved quantity for nonsmooth flows. The tangent
line of the logistic loss comes from Tau Ceti's `ConvexOn.inner_gradient_sub_le`. Q2: the identity holds for
every family of maps with a velocity, and Lemma 9.3 is the case of two projections in
`norm_sq_sub_norm_sq_eq_of_clarke_flow`. Kept: models of degree one in Lemma 9.4, because for degree `L ≠ 1`
the linear model at `w i` does not have the value `m k (w i)`. Q3: `ForMathlib` for the general parts. Q4: the
squared-distance identity `norm_sub_sq_eq_add_sum_of_step` is shared with `sum_sub_le_of_approxGD`, whose
induction was removed. Q5: Euler's identity is used in Lemma 9.3, Lemma 9.4 and is needed again in Section 10.

**Sections 9 (introduction) and 10 (2027-01-01).** Q1: Octo searches for the length of a gradient flow, for
monotone absolutely continuous functions and for the smooth minimum found no equivalent. Two duplicates were
removed: `bound_of_deriv_bound` (Lasso) follows from `AbsolutelyContinuousOnInterval.monotoneOn_of_ae_nonneg`,
and `inner_apply_self` was replaced by `absolutelyContinuousOnInterval_inner`. Q2: Euler's identity now covers
smooth functions of a homogeneous vector-valued map, so Lemma 10.2 needs no chain rule. The distance bound
`mul_norm_sub_le_sub_of_flow` holds for every speed factor, so it serves both flows. The network may depend
linearly on the parameters (shared weights). Kept: gradient flow from `0` in Theorems 10.1 and 10.2, because the
constant `log n` is the logarithm of the loss at `0`; the exponential loss, because its logarithm is used. Q3:
the general parts are in `ForMathlib/Analysis/Calculus/Clarke` and in the namespace `ConvexOpt`. Q4: all proofs
have at most 45 lines. Q5: path differentiability is used in Theorem 10.3 and in the theorem on networks.
Possible addition: continuous convex functions are path differentiable. No result here needs it.

**Section 8 (2027-01-01).** Q1: Octo and text searches found no curve-length bound of this form; Mathlib's
fencing theorems need a derivative at the left endpoint. Tau Ceti's `ContinuousLinearMap.hasGradientAt_leastSquares`
is the case of a linear model. Q2: the curve-length lemma holds in every normed space, and it gives both the
distance in Section 8 and the path length in Section 10. The model maps between Hilbert spaces, and the lower
bound for the adjoint is only needed in a ball. Q3: `ForMathlib/Analysis/Calculus/CurveLength.lean` is general,
the rest is in `ConvexOpt`. Q4: the case of a positive potential is a separate private lemma. Q5: used in
`LinearSeparable.lean`.
Unified on 2027-01-01: `NTK.hasGradientAt_mseLoss` now follows from `hasGradientAt_norm_sub_sq_div_two`, and
`NTK.residual_norm_*_timeVarying_Icc` from `norm_sub_le_mul_exp_of_hasDerivAt`; `NTK.hasFDerivAt_sq_diff` had no
other use and was deleted. Kept: `NTK.lazy_training_displacement_bound`, because it assumes differentiability
only along the curve, while `norm_sub_le_and_sub_le_of_ball` needs it in the ball.

**Sections 12–15 (2027-01-01).** Q1: Octo and text searches (selections, contraction with absolute values,
moments to mean, finite chaining, covering bounds, generalization over separable classes) found no equivalent.
The sum of `r F(r)` over geometric scales existed for `[0, ∞]`-valued functions in `GeometricRiemannSum.lean`;
the version for real functions, possibly negative, is now next to it. Q2: the operations hold for classes
with any index type and infinite suprema; the union rule keeps finitely many classes, because `EReal` has no
useful infinite sums. The exponential moment of the norm holds in every normed space. The chaining bound only needs
`N(R) ≤ 1`, not `0 ∈ U` and not `U ⊆ [-1, 1]^n`. The generalization bound holds for every separable, first
countable space of parameters; first countability is needed for dominated convergence. Peeling is for finite
classes: every choice of a network for each sign vector has finitely many values. Q3: general parts are in
`ForMathlib`, networks in `Optimization/Depth`. Q4: proofs have at most 50 lines. Q5: the margin bound for
networks uses the contraction, peeling, operations and generalization files.

**Section 16 (2027-01-01).** Q1: text searches in LML, Tau Ceti and Mathlib. Reused: Tau Ceti's Maurey step
`sum_mul_norm_add_sub_sq`, `norm_metricProj_sub_le`, `LipschitzWith.withLpPiMap`, `Fin.partialProd_last` (this
replaced a private copy in `RademacherLayerPeeling.lean`), LML's `externalCoveringNumber_image_le`. Q2: the covering
bounds of Section 15 now use external covering numbers, which are smaller and are what the proof of Theorem 16.2
gives. The sampling lemma holds for `k = 0` and every start vector. The layer lemma is for combinations `∑ W i j • v i j` in any
inner product space. The composition step is for Lipschitz maps on any complete convex set; convexity is used to
project the centers. Networks: any activations between Euclidean spaces, reference matrices, no definition of the
class (an index type and the recursion). Kept: Euclidean spaces for the layers, because the `(2,1)` norm needs
coordinates; one `1`-Lipschitz output functional per input, because a union over outputs would change the covering
number. Q3: general parts in `ForMathlib`. Q4: proofs have at most 50 lines. Q5: the margin theorem for networks is now
proved from any bound for the complexity, and both norms use it.

**Generalization round after Sections 13 and 17 (2027-01-01).** The layer-by-layer count of activation patterns is now a lemma
about polynomials, `MvPolynomial.encard_range_pi_le_of_forall_exists_nonneg_eval`. In `LinearPredictorGeneralization` feature maps
need no extra statement (take `P` as the image law); the inner product is kept because the bound uses `∑ ‖z i‖²`. Kept apart:
`ThresholdNetwork.add_one_pow_lt_two_pow` (`p ≥ 2`) and the private `mul_add_two_pow_lt_two_pow` (`a ≥ 3`), because the first is
sharper. Possible later: the exponent `∑ i, ∑ j ≤ i, p j` in place of `p * L`.

**Warren's theorem (Theorem 17.5), assessment of 2027-01-01.** The notes state it without proof. Our count `(N r + 2) ^ p` uses the
critical points of one polynomial of degree `N r + 2`, so it cannot give the factor `1 / p` in the base. Two other routes were
considered. (1) Sauer's lemma with the count for small subfamilies gives a larger exponent than `p`, so it is worse. (2) Minimize a
generic function on each cell and count the minimizers by their set of active constraints, which has at most `p` elements. This gives
the factor `1 / p`, but it needs a generic choice of the function (a form of Sard's theorem) and a Bézout bound for systems with
Lagrange multipliers; `TauCeti.card_le_prod_of_eval_eq_pow` covers only systems with pure powers as leading terms. With the multipliers
as extra variables the base contains `r ^ 2` in place of `r`. Decision: not needed for any statement about networks in the notes, and
kept as an open item.

**Section 17 (2027-01-01).** Q1: Octo and text searches (sign patterns of polynomials, traces, `(n + 1) ^ d`, Massart's
lemma for a finite range, symmetric differences). The closest result is `Module.Dual.ncard_signPatterns` (exact count for
linear functionals in general position). Reused: `TauCeti.card_le_prod_of_eval_eq_pow`, `MvPolynomial.totalDegree_*` and
`vcDimSet` of Tau Ceti, `vcDimSet_image_setOf_nonneg_add`, `measureReal_not_forall_gap_le_le`. Q2: threshold networks have weights
in any linearly ordered field, any features and any order of the nodes; the counting lemma holds for any functions. The VC
theorem has a fixed measurable set `B` in place of labels. Kept: real numbers for sign patterns of polynomials, because the
proof uses compactness; `MLPSpec` for networks with polynomial pieces, because the induction uses its layers; countable
classes in the VC theorem, because of measurability; `p L ≥ 3`, because the bound for `(n a + 2) ^ q` needs it. Q3: general parts are in
`ForMathlib`. Q4: proofs have at most 50 lines. Q5: Theorem 17.4 uses the sign patterns and the counting in stages; the VC theorem uses
`(n + 1) ^ d`. Later: the exponent `∑ i, ∑ j ≤ i, p j` in place of `p L`, and Warren's theorem.

Sorted numberings of a finite type: use `Fintype.exists_equiv_fin_monotone_comp_symm` and `…_antitone_…` of Tau Ceti
(done in `VCDimComposition.lean`, `LogSupermodularCopies.lean`). Kept: `PartitioningScheme.lean` numbers a `Finset` by `N.card`, and
`OddTreeAmplitude.lean` sorts inside fixed `Fin 3`, where the lemma would need casts.

Kept, or to do later:
- `NTK…TransportNetwork.sum_iSup_labelSign_mul_relu_le` uses the contraction and the bound for the norm of signed
  sums directly. Kept: it needs the sum without normalization.
- `exists_countable_iSup_labelSign_eq` and `empiricalRademacherComplexity_le_of_entropy` in
  `CombinatorialUniformLaw.lean` could use the reduction to selections and the covering bounds. Countability and
  boundedness would then not be needed.
- The private lemmas `lintegral_signLaw` and `uniformOn_bool_singleton` in `RademacherChaining.lean` could use
  `UniformOn.lean`.
- `measureReal_not_forall_gap_le_le` is the case of a countable class with the discrete topology of
  `measureReal_not_forall_gap_le_le_of_continuous`. Both are kept: the second is proved from the first.
