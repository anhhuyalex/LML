# Krzakala--Zdeborová chapter: plan and to-do list

Blueprint: [inference_zdeborova.tex](../blueprint/src/chapters/inference_zdeborova.tex).
Base revision for this round: `9e143a09`.
Duplicate searches: Octo (`repo:anhhuyalex/LML` and `mathlib`) and `rg` over `LeanMachineLearning`.
Octo indexes only what is on GitHub, so always run `rg` too.

## To do

### CI: the Talagrand book build overflows the Lean stack

- [ ] `scripts/build_talagrand_book.sh home_page/talagrand` fails on push with
  `Stack overflow detected. Aborting.` while evaluating 5208 `#check` commands in
  `book/typstverso/ExportLean.lean`. Reproduce locally, find the cause, fix it. The same builder
  makes the Zdeborova book, so it is checked too.

### Section 1.3 (Gibbs variational principle)

- [ ] Generic log-likelihood lemmas (restricted, product, counting and two-point measures) in
  `ForMathlib/MeasureTheory/Measure/LogLikelihoodRatio.lean`.
- [ ] Theorem 4, Lemmas 3 and 4 on a general measure space, the variational formula as a supremum,
  product and finite forms, in
  `ForMathlib/InformationTheory/KullbackLeibler/GibbsVariational.lean`.
- [ ] Mean-field bound for any spin Hamiltonian, and the pairwise Ising form, in
  `SpinGlasses/MeanField.lean`.
- [ ] Curie--Weiss instance, with the corrected (1.17) and a two-sided form of (1.6), in
  `SpinGlasses/Talagrand/Hopfield/CurieWeiss/MeanField.lean`.
- [ ] Blueprint section, errata remarks, `blueprint/lean_decls`, `LeanMachineLearning.lean`.

### Duplicated lemmas and `have` statements

- [ ] Jensen `∫ f ≤ log ∫ exp f` is proved several times. The general form is
  `ProbabilityTheory.mul_integral_le_cgf` (`Probability/Moments/CGFConvex.lean`, integrability only).
  - `MeasureTheory.integral_le_log_integral_exp` (`Probability/Gibbs/TiltedSecondOrder.lean`) proves
    the bounded case again by hand: derive it from the general form.
  - `integral_tilted_le_log_integral_exp_add_sub_log_integral_exp`
    (`MeasureTheory/Integral/SplitDifference.lean`) reruns Jensen under a tilt: derive it too.
- [ ] `mul_sub_log_cosh_le_log_two_sub_binEntropy` and `eq_tanh_of_mul_sub_log_cosh_eq`
  (`Analysis/SpecialFunctions/BinaryEntropyTanh.lean`) prove the one-spin Gibbs principle by hand
  (`have gibbs`, then a derivative argument): derive both from Theorem 4.
- [ ] `exp (-B) ≤ ∫ exp f ≤ exp B` for `|f| ≤ B` is proved inside `have hlower` of
  `abs_log_integral_exp_le_of_ae_abs_le` (`MeasureTheory/Integral/BoundedTilted.lean`) and again
  inside `have hlow` of `tilted_density_mem_Icc` (`Probability/Gibbs/SingleReplicaVariational.lean`):
  make it one lemma.
- [ ] `SingleReplicaVariational.lean` writes the same `have hexp` (bounded measurable energy has an
  integrable exponential) twice: make it one private lemma or use `integrable_exp_of_ae_le` directly.

### Audit of recent Lean statements against the source text

- [ ] Compare the Gärtner--Ellis, Laplace, Varadhan, Legendre and Curie--Weiss statements added by
  commits `f530c5d0` to `d8d68b98` with the notes: hypotheses the notes do not assume, hypotheses that
  are conclusions in the notes, and hypotheses that can be weakened cheaply.

## Kept as is, and why

- `tendsto_inv_mul_log_sum_exp_sq_add` keeps its grid-point proof. The mean-field bound would give a
  second lower bound, but `tendsto_inv_mul_log_of_le_of_le_sqrt_mul` would lose its only caller, and
  the per-fibre Stirling bound is still needed for the large deviation statements.
