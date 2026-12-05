
## Phase 2 batch 2 (2026-12-05)

- `AddPowEstimates`: dropped the unneeded `1 ≤ k` from `add_pow_two_mul_le`, `sub_pow_two_mul_le`,
  `add_pow_four_two_mul_le` and `abs_add_pow_two_mul_le` (the `k = 0` cases are trivial).
  `abs_add_pow_two_mul_le` now holds in any linearly ordered field: the bound
  `(1 + 1/(4k))^(2k-1) ≤ 2` is the new lemma `one_add_inv_four_mul_pow_le_two`, proved by Bernoulli's
  inequality for `1 - 1/(4k)` instead of the exponential.
- `SqSub`:
  - dropped `1 ≤ k` from both `L^{2k}` three-term inequalities; the real form
    `integral_pow_le_of_abs_le_add_add` now takes an a.e. bound;
  - new `integral_norm_add_add_sq_le` (normed group), with `integral_sq_add_add_le` as its real corollary;
  - `integral_norm_sub_sq` now for `RCLike` inner product spaces, with `integral_norm_sub_sq_real`;
  - `Measurable` replaced by `AEStronglyMeasurable` in `integrable_sub_pow_of_integrable_abs_pow`,
    `integrable_pow_of_abs_le` and `integrable_sq_of_abs_le` (12 call sites updated);
  - binders changed from `{mΩ : MeasurableSpace Ω}` to `[MeasurableSpace Ω]`.
- Kept on purpose: `integral_pow_four_sub_two_mul_add_eq` (an RCLike version would turn `μ.real univ`
  into a coercion and gain nothing); the tanh lemmas (they are about the real tanh).
- Triage of the 27 ForMathlib integrability lemmas that take `Measurable` plus a real absolute-value
  bound: none changed.
  - Most compose the function with another map (`F (A *ᵥ ξ)`, `f (y + c ξ)`, `F ∘ X`, rescaling),
    or need joint measurability in `(ω, σ)` for a parametric integral. Almost-everywhere
    measurability does not survive either.
  - `integrable_pi_mul_exp_of_confining` and `integrable_pi_tilted_prod_gaussianReal_of_poly` are
    real-valued wrappers of `integrable_pi_exp_smul_of_confining` / `integrable_pi_tilted_of_confining`,
    which already take `AEStronglyMeasurable`.
  - `integrable_exp_linear` shares section variables with lemmas that need measurable `D`, `X`.
  - `integrable_of_measurable_bound` (59 uses) is kept as the real-valued, pointwise-bound shorthand
    for `Integrable.of_bound`.
- `variance_le_integral_sub_const_sq` and `integral_sub_integral_sq_le_integral_sub_const_sq` take
  `AEStronglyMeasurable X μ` instead of `MemLp X 2 μ` (without square integrability both sides are 0);
  6 call sites updated.
