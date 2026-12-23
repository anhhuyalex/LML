/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Median
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.L2
public import TauCeti.Probability.Moments.CondVar

/-!
# Bayesian point estimation and the Nishimori identity

This file develops the model-free Bayesian estimation results from Chapter 7 of
Krzakala--Zdeborová, *Statistical physics of inference*:

* **Nishimori identity** (Theorem 13, Eq. (7.40)): for a prior `μ` on a standard Borel space `Ω`,
  a Markov observation channel `κ : Kernel Ω Y`, and posterior kernel `κ†μ`, drawing one sample
  `X*` from the prior jointly with `Y` has the same law as drawing `X'` from the posterior
  `κ†μ(Y)`. Consequently, any integrable function of `(Y, X^{(1)}, …, X^{(k)}, X*)` with `k`
  conditionally independent posterior replicas has the same expectation when `X*` is replaced by a
  `(k + 1)`-st posterior replica. In a real inner product space, the overlap with the truth equals
  the overlap between two replicas (`m = q`).
* **Minimum mean squared error (MMSE)** (Theorem 10, Eqs. (7.17)--(7.18)): derived from Tau Ceti's
  Pythagorean identity `TauCeti.MeasureTheory.integral_norm_sub_sq_eq_add_condExp`, showing that
  the conditional expectation minimizes the squared error in any Hilbert space, uniquely a.e., and
  that the scalar MMSE equals the expected conditional variance.
* **Minimum mean absolute error (MMAE)** (Theorem 11, Eq. (7.23)): every median minimizes
  `a ↦ ∫ |x - a| ∂μ` for any integrable probability measure `μ` on `ℝ` (including measures with
  atoms and non-unique medians), with a joint-law version for posterior kernels.
* **Optimal Bayesian decision (OBD)** (Theorem 12, Eq. (7.28)): maximizing the posterior mass
  minimizes the 0--1 error probability on any countable discrete parameter space.

## Main results

* `ProbabilityTheory.integral_posterior_eq_integral_compProd`
* `ProbabilityTheory.integral_posterior_pi_eq_integral_pi_succ`
* `ProbabilityTheory.integral_posterior_pair_eq_integral_prod`
* `ProbabilityTheory.measureReal_prod_eq_perm_le`: two independent samples of a label agree most
  often when no permutation of the labels is applied (the finite form of (10.9)).
* `ProbabilityTheory.integral_inner_posterior_mean_eq_integral_norm_sq`
* `ProbabilityTheory.integral_mul_posterior_mean_eq_integral_sq`
* `ProbabilityTheory.integral_norm_sub_sq_condExp_le`
* `ProbabilityTheory.integral_norm_sub_sq_eq_condExp_iff`
* `ProbabilityTheory.integral_sub_sq_condExp_eq_integral_condVar`
* `ProbabilityTheory.integral_abs_sub_median_le`
* `ProbabilityTheory.integral_abs_sub_condMedian_le`
* `ProbabilityTheory.measureReal_ne_le_of_forall_measure_singleton_le`
* `ProbabilityTheory.measureReal_ne_posterior_le_of_forall_le`

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 7, Sections 7.1,
  7.2.2, and 7.2.4.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-! ### The Nishimori identity -/

section Nishimori

variable {Ω Y E : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  [StandardBorelSpace Ω] [Nonempty Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω} [IsFiniteMeasure μ] {κ : Kernel Ω Y} [IsMarkovKernel κ]

/-- **One-sample Nishimori identity:** for a finite prior `μ` and a Markov channel `κ`,
`𝔼_{(X*, Y) ∼ μ ⊗ₘ κ} [f(Y, X*)] = 𝔼_{Y ∼ κ ∘ₘ μ} [∫ x, f(Y, x) ∂(κ†μ)(Y)]` for every
integrable `f : Y × Ω → E`. This follows directly from `compProd_posterior_eq_map_swap`. -/
theorem integral_posterior_eq_integral_compProd {f : Y × Ω → E}
    (hf : Integrable f ((μ ⊗ₘ κ).map Prod.swap)) :
    ∫ p, f (p.2, p.1) ∂(μ ⊗ₘ κ) = ∫ y, ∫ x, f (y, x) ∂(κ†μ) y ∂(κ ∘ₘ μ) := by
  have hcomp : (κ ∘ₘ μ) ⊗ₘ (κ†μ) = (μ ⊗ₘ κ).map Prod.swap :=
    compProd_posterior_eq_map_swap (κ := κ) (μ := μ)
  have hf' : Integrable f ((κ ∘ₘ μ) ⊗ₘ (κ†μ)) := hcomp ▸ hf
  calc ∫ p, f (p.2, p.1) ∂(μ ⊗ₘ κ)
      = ∫ p, f p ∂((μ ⊗ₘ κ).map Prod.swap) :=
        (integral_map measurable_swap.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ p, f p ∂((κ ∘ₘ μ) ⊗ₘ (κ†μ)) := by rw [← hcomp]
    _ = ∫ y, ∫ x, f (y, x) ∂(κ†μ) y ∂(κ ∘ₘ μ) := Measure.integral_compProd hf'

/-- **General Nishimori identity** (Krzakala--Zdeborová, Theorem 13, Eq. (7.40)): given a finite
family `ι` of conditionally independent replicas from the posterior `κ†μ` given `Y`, replacing the
true signal `X*` by one more posterior replica preserves the expectation of every integrable
Banach-space valued observable `f : Y × (ι → Ω) × Ω → E`. No continuity or boundedness is
assumed. -/
theorem integral_posterior_pi_eq_integral_pi_succ {ι : Type*} [Fintype ι]
    {f : Y × (ι → Ω) × Ω → E}
    (hf : Integrable
      (fun p : Y × Ω => ∫ xs, f (p.1, xs, p.2) ∂Measure.pi fun _ : ι => (κ†μ) p.1)
      ((μ ⊗ₘ κ).map Prod.swap)) :
    ∫ p, (∫ xs, f (p.2, xs, p.1) ∂Measure.pi fun _ : ι => (κ†μ) p.2) ∂(μ ⊗ₘ κ) =
      ∫ y, ∫ x', ∫ xs, f (y, xs, x')
        ∂Measure.pi (fun _ : ι => (κ†μ) y) ∂(κ†μ) y ∂(κ ∘ₘ μ) :=
  integral_posterior_eq_integral_compProd hf

/-- **Two-replica Nishimori identity:** for any integrable `f : Ω × Ω → E`,
`𝔼_{(X*, Y)} [∫ x, f(X*, x) ∂(κ†μ)(Y)] = 𝔼_Y [∫ x₁, ∫ x₂, f(x₁, x₂) ∂(κ†μ)(Y) ∂(κ†μ)(Y)]`. -/
theorem integral_posterior_pair_eq_integral_prod {f : Ω × Ω → E}
    (hf : Integrable (fun p : Y × Ω => ∫ x, f (p.2, x) ∂(κ†μ) p.1) ((μ ⊗ₘ κ).map Prod.swap)) :
    ∫ p, (∫ x, f (p.1, x) ∂(κ†μ) p.2) ∂(μ ⊗ₘ κ) =
      ∫ y, ∫ x₁, ∫ x₂, f (x₁, x₂) ∂(κ†μ) y ∂(κ†μ) y ∂(κ ∘ₘ μ) :=
  integral_posterior_eq_integral_compProd hf

/-- **Inner-product overlap identity from Nishimori (`m = q`):** on a real inner product space `H`,
for a finite prior `μ` with `MemLp id 2 μ` and a Markov channel `κ`, the expected inner product
between the true signal and the posterior mean equals the expected squared norm of the posterior
mean. -/
theorem integral_inner_posterior_mean_eq_integral_norm_sq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
    {μ : Measure H} [IsFiniteMeasure μ] {κ : Kernel H Y} [IsMarkovKernel κ]
    (hμ : MemLp id 2 μ) :
    ∫ p, inner ℝ p.1 (∫ x, x ∂(κ†μ) p.2) ∂(μ ⊗ₘ κ) =
      ∫ y, ‖∫ x, x ∂(κ†μ) y‖ ^ 2 ∂(κ ∘ₘ μ) := by
  have hsnd : ((κ ∘ₘ μ) ⊗ₘ (κ†μ)).snd = μ := by
    rw [compProd_posterior_eq_map_swap, Measure.snd_map_swap, Measure.fst_compProd]
  have hL2 : MemLp (fun p : Y × H => p.2) 2 ((κ ∘ₘ μ) ⊗ₘ (κ†μ)) :=
    hμ.comp_measurePreserving ⟨measurable_snd, hsnd⟩
  have h1 : Integrable (fun p : Y × H => p.2) ((κ ∘ₘ μ) ⊗ₘ (κ†μ)) := hL2.integrable one_le_two
  have hm_meas : AEStronglyMeasurable (fun y : Y => ∫ x, x ∂(κ†μ) y) (κ ∘ₘ μ) :=
    h1.aestronglyMeasurable.integral_kernel_compProd
  have hae_int : ∀ᵐ y ∂(κ ∘ₘ μ), Integrable (fun x : H => x) ((κ†μ) y) :=
    ((integrable_compProd_iff h1.aestronglyMeasurable).1 h1).1
  have hae_sq : ∀ᵐ y ∂(κ ∘ₘ μ), Integrable (fun x : H => ‖x‖ ^ 2) ((κ†μ) y) :=
    ((integrable_compProd_iff (hL2.integrable_norm_pow two_ne_zero).aestronglyMeasurable).1
      (hL2.integrable_norm_pow two_ne_zero)).1
  have hm_L2 : MemLp (fun y : Y => ∫ x, x ∂(κ†μ) y) 2 (κ ∘ₘ μ) := by
    have hnorm : ∀ᵐ y ∂(κ ∘ₘ μ), ‖∫ x, x ∂(κ†μ) y‖ ^ 2 ≤ ∫ x, ‖x‖ ^ 2 ∂(κ†μ) y := by
      filter_upwards [hae_int, hae_sq] with y hy hy2
      have hvar : 0 ≤ Var[fun x : H => ‖x‖; (κ†μ) y] := variance_nonneg _ _
      have hcs : (∫ x, ‖x‖ ∂(κ†μ) y) ^ 2 ≤ ∫ x, ‖x‖ ^ 2 ∂(κ†μ) y := by
        have hmem : MemLp (fun x : H => ‖x‖) 2 ((κ†μ) y) :=
          (memLp_two_iff_integrable_sq_norm hy.aestronglyMeasurable.norm).2 (by simpa using hy2)
        rw [variance_eq_sub hmem] at hvar
        simpa [Pi.pow_apply] using sub_nonneg.1 hvar
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans hcs
    exact (memLp_two_iff_integrable_sq_norm hm_meas).2 <|
      (hL2.integrable_norm_pow two_ne_zero).integral_compProd.mono'
        (hm_meas.norm.pow 2) (hnorm.mono fun y hy => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  have hint_inner : Integrable (fun p : Y × H => inner ℝ p.2 (∫ x, x ∂(κ†μ) p.1))
      ((μ ⊗ₘ κ).map Prod.swap) := by
    rw [← compProd_posterior_eq_map_swap]
    have hfst : ((κ ∘ₘ μ) ⊗ₘ (κ†μ)).fst = κ ∘ₘ μ := Measure.fst_compProd _ _
    exact memLp_one_iff_integrable.1 <| hL2.of_bilin (fun u v => inner ℝ u v) 1
      (hm_L2.comp_measurePreserving ⟨measurable_fst, by rw [← Measure.fst, hfst]⟩) continuous_inner
      (.of_forall fun p => by simpa using nnNorm_inner_le_nnNorm _ _)
  rw [integral_posterior_eq_integral_compProd
    (f := fun p : Y × H => inner ℝ p.2 (∫ x, x ∂(κ†μ) p.1)) hint_inner]
  refine integral_congr_ae ?_
  filter_upwards [hae_int] with y hy
  have h := (innerSL ℝ (∫ x, x ∂(κ†μ) y)).integral_comp_comm hy
  simpa [real_inner_comm, real_inner_self_eq_norm_sq] using h

/-- **Scalar overlap identity from Nishimori (`m = q`):** for a finite prior `μ` on `ℝ` with
`MemLp id 2 μ` and a Markov channel `κ`, `𝔼[X* ⟨X⟩_Y] = 𝔼[⟨X⟩_Y²]`. -/
theorem integral_mul_posterior_mean_eq_integral_sq
    {μ : Measure ℝ} [IsFiniteMeasure μ] {κ : Kernel ℝ Y} [IsMarkovKernel κ]
    (hμ : MemLp id 2 μ) :
    ∫ p, p.1 * (∫ x, x ∂(κ†μ) p.2) ∂(μ ⊗ₘ κ) =
      ∫ y, (∫ x, x ∂(κ†μ) y) ^ 2 ∂(κ ∘ₘ μ) := by
  simpa [mul_comm, Real.norm_eq_abs, sq_abs] using
    integral_inner_posterior_mean_eq_integral_norm_sq (κ := κ) hμ

end Nishimori

/-! ### MMSE estimator (Theorem 10) -/

section MMSE

variable {Ω H : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **MMSE optimality of the conditional expectation** (Krzakala--Zdeborová, Theorem 10,
Eqs. (7.17)--(7.18)): in any complete real inner product space, `μ[X | m]` minimizes the mean
squared error among all square-integrable a.e. `m`-measurable estimators `T`. -/
theorem integral_norm_sub_sq_condExp_le (hm : m ≤ mΩ) {X T : Ω → H}
    (hT : AEStronglyMeasurable[m] T μ) (hT₂ : MemLp T 2 μ) (hX : MemLp X 2 μ) :
    ∫ ω, ‖μ[X | m] ω - X ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖T ω - X ω‖ ^ 2 ∂μ := by
  rw [TauCeti.MeasureTheory.integral_norm_sub_sq_eq_add_condExp hm hT hT₂ hX]
  exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)

/-- **A.e. uniqueness of the MMSE estimator:** a square-integrable a.e. `m`-measurable estimator
`T` achieves the minimum mean squared error if and only if `T =ᵐ[μ] μ[X | m]`. -/
theorem integral_norm_sub_sq_eq_condExp_iff (hm : m ≤ mΩ) {X T : Ω → H}
    (hT : AEStronglyMeasurable[m] T μ) (hT₂ : MemLp T 2 μ) (hX : MemLp X 2 μ) :
    ∫ ω, ‖T ω - X ω‖ ^ 2 ∂μ = ∫ ω, ‖μ[X | m] ω - X ω‖ ^ 2 ∂μ ↔ T =ᵐ[μ] μ[X | m] := by
  rw [TauCeti.MeasureTheory.integral_norm_sub_sq_eq_add_condExp hm hT hT₂ hX,
    add_eq_right]
  have hdiff : Integrable (fun ω => ‖T ω - μ[X | m] ω‖ ^ 2) μ :=
    (hT₂.sub (hX.condExp one_le_two)).integrable_norm_pow two_ne_zero
  rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hdiff]
  refine ⟨fun h => h.mono fun ω hω => ?_, fun h => h.mono fun ω hω => by simp [hω]⟩
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hω))

/-- **Scalar MMSE equals the expected conditional variance:**
`𝔼[(X - μ[X | m])²] = 𝔼[Var[X; μ | m]]`. -/
theorem integral_sub_sq_condExp_eq_integral_condVar {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] {X : Ω → ℝ} :
    ∫ ω, (X ω - μ[X | m] ω) ^ 2 ∂μ = ∫ ω, Var[X; μ | m] ω ∂μ := by
  rw [condVar, integral_condExp hm]
  rfl

end MMSE

/-! ### MMAE estimator (Theorem 11) -/

section MMAE

/-- Pointwise excess absolute loss at `a` relative to `m`, for `m ≤ a`. -/
private theorem abs_sub_sub_abs_sub_ge_of_le {x m a : ℝ} (hma : m ≤ a) :
    (a - m) * ((Iic m).indicator (1 : ℝ → ℝ) x - (Ioi m).indicator (1 : ℝ → ℝ) x) ≤
      |x - a| - |x - m| := by
  by_cases hxm : x ≤ m
  · have hx : x ∈ Iic m := hxm
    have hx' : x ∉ Ioi m := not_lt.2 hxm
    simp only [indicator_of_mem hx, indicator_of_notMem hx', Pi.one_apply, sub_zero, mul_one,
      abs_of_nonpos (sub_nonpos.2 (hxm.trans hma)), abs_of_nonpos (sub_nonpos.2 hxm)]
    linarith
  · have hlt : m < x := lt_of_not_ge hxm
    have hx : x ∉ Iic m := hxm
    have hx' : x ∈ Ioi m := hlt
    simp only [indicator_of_notMem hx, indicator_of_mem hx', Pi.one_apply, zero_sub, mul_neg_one,
      abs_of_pos (sub_pos.2 hlt)]
    rcases le_total x a with hxa | hax
    · rw [abs_of_nonpos (sub_nonpos.2 hxa)]; linarith
    · rw [abs_of_nonneg (sub_nonneg.2 hax)]; linarith

/-- **Optimality of the median for the `L¹` loss** (Krzakala--Zdeborová, Theorem 11, Eq. (7.23)):
for any finite measure `μ` on `ℝ` with `Integrable id μ`, any median `m` of `μ` (satisfying
`μ univ / 2 ≤ μ (Iic m)` and `μ univ / 2 ≤ μ (Ici m)`) minimizes `a ↦ ∫ x, |x - a| ∂μ`. This holds
without any density assumption, including atoms, non-unique medians, and the zero measure. -/
theorem integral_abs_sub_median_le {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ)
    {m : ℝ} (hlo : μ univ / 2 ≤ μ (Iic m)) (hhi : μ univ / 2 ≤ μ (Ici m)) (a : ℝ) :
    ∫ x, |x - m| ∂μ ≤ ∫ x, |x - a| ∂μ := by
  suffices ∀ {ν : Measure ℝ} [IsFiniteMeasure ν] {m a : ℝ}, Integrable id ν →
      m ≤ a → ν univ / 2 ≤ ν (Iic m) →
      ∫ x, |x - m| ∂ν ≤ ∫ x, |x - a| ∂ν by
    rcases le_total m a with hma | ham
    · exact this hμ hma hlo
    · have hμ' : Integrable id (μ.map Neg.neg) := by
        rw [integrable_map_measure (by fun_prop) (by fun_prop)]
        exact hμ.neg
      have hlo' : (μ.map Neg.neg) univ / 2 ≤ (μ.map Neg.neg) (Iic (-m)) := by
        rw [Measure.map_apply measurable_neg MeasurableSet.univ,
          Measure.map_apply measurable_neg measurableSet_Iic, Set.preimage_univ]
        convert hhi using 2; ext x; simp
      have h := this hμ' (neg_le_neg ham) hlo'
      rw [integral_map measurable_neg.aemeasurable (by fun_prop),
        integral_map measurable_neg.aemeasurable (by fun_prop)] at h
      simpa only [show ∀ x c : ℝ, |-x - -c| = |x - c| from fun x c => by
        rw [show -x - -c = -(x - c) by ring, abs_neg]] using h
  intro ν _ m a hν hma hlow
  have hint (c : ℝ) : Integrable (fun x : ℝ => |x - c|) ν := (hν.sub (integrable_const c)).norm
  have h1 : Integrable ((Iic m).indicator (1 : ℝ → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have h2 : Integrable ((Ioi m).indicator (1 : ℝ → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have hIic : ν.real univ / 2 ≤ ν.real (Iic m) := by
    have := ENNReal.toReal_mono (measure_ne_top ν _) hlow
    simpa [Measure.real, ENNReal.toReal_div] using this
  have hIoi : ν.real (Ioi m) ≤ ν.real univ / 2 := by
    have hsum : ν.real (Iic m) + ν.real (Ioi m) = ν.real univ := by
      rw [← measureReal_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Iic_union_Ioi]
    linarith
  have hnn : 0 ≤ ∫ x, (a - m) *
      ((Iic m).indicator (1 : ℝ → ℝ) x - (Ioi m).indicator (1 : ℝ → ℝ) x) ∂ν := by
    rw [integral_const_mul, integral_sub h1 h2, integral_indicator_one measurableSet_Iic,
      integral_indicator_one measurableSet_Ioi]
    exact mul_nonneg (sub_nonneg.2 hma) (by linarith)
  have hmono : ∫ x, (a - m) *
        ((Iic m).indicator (1 : ℝ → ℝ) x - (Ioi m).indicator (1 : ℝ → ℝ) x) ∂ν ≤
      ∫ x, (|x - a| - |x - m|) ∂ν :=
    integral_mono ((h1.sub h2).const_mul (a - m)) ((hint a).sub (hint m))
      fun x => abs_sub_sub_abs_sub_ge_of_le hma
  rw [integral_sub (hint a) (hint m)] at hmono
  linarith

/-- **MMAE optimality for a joint law** (Krzakala--Zdeborová, Theorem 11, Eq. (7.23)): if `m(y)`
is a posterior median for `ν`-a.e. `y`, then `m(Y)` minimizes the expected absolute error
`𝔼[|X - T(Y)|]` among all estimators `T` for which both errors are integrable. -/
theorem integral_abs_sub_condMedian_le {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {Q : Kernel Y ℝ} [IsMarkovKernel Q]
    {m T : Y → ℝ}
    (hm_int : Integrable (fun p : Y × ℝ => |p.2 - m p.1|) (ν ⊗ₘ Q))
    (hT_int : Integrable (fun p : Y × ℝ => |p.2 - T p.1|) (ν ⊗ₘ Q))
    (hX_int : ∀ᵐ y ∂ν, Integrable id (Q y))
    (hlo : ∀ᵐ y ∂ν, (1 / 2 : ℝ≥0∞) ≤ Q y (Iic (m y)))
    (hhi : ∀ᵐ y ∂ν, (1 / 2 : ℝ≥0∞) ≤ Q y (Ici (m y))) :
    ∫ p, |p.2 - m p.1| ∂(ν ⊗ₘ Q) ≤ ∫ p, |p.2 - T p.1| ∂(ν ⊗ₘ Q) := by
  rw [Measure.integral_compProd hm_int, Measure.integral_compProd hT_int]
  refine integral_mono_ae hm_int.integral_compProd hT_int.integral_compProd ?_
  filter_upwards [hX_int, hlo, hhi] with y hy hly hhy
  exact integral_abs_sub_median_le hy (by simpa using hly) (by simpa using hhy) (T y)

end MMAE

/-- A label estimator agrees with the true label with the average posterior mass it assigns
to its selected label. The label can be any measurable feature of the parameter. -/
theorem compProd_apply_label_eq_estimator {Ω Y A : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableEq A]
    {μ : Measure Ω} [IsFiniteMeasure μ] {κ : Kernel Ω Y} [IsFiniteKernel κ]
    {label : Ω → A} (hlabel : Measurable label) {est : Y → A} (hest : Measurable est) :
    (μ ⊗ₘ κ) {p | label p.1 = est p.2} =
      ∫⁻ y, (κ†μ) y (label ⁻¹' {est y}) ∂(κ ∘ₘ μ) := by
  have hs : MeasurableSet {p : Y × Ω | label p.2 = est p.1} :=
    measurableSet_eq_fun (hlabel.comp measurable_snd) (hest.comp measurable_fst)
  have hpre : Prod.swap ⁻¹' {p : Y × Ω | label p.2 = est p.1} =
      {p : Ω × Y | label p.1 = est p.2} := rfl
  rw [← hpre, ← Measure.map_apply measurable_swap hs, ← compProd_posterior_eq_map_swap,
    Measure.compProd_apply hs]
  rfl

/-! ### Optimal Bayesian decision (Theorem 12) -/

section OBD

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [MeasurableSpace Y]

/-- **Optimal Bayesian decision under a discrete distribution** (Krzakala--Zdeborová, Theorem 12,
Eq. (7.28)): an element `a` maximizing the singleton mass `μ {a}` minimizes the 0--1 error
probability `μ.real {x | x ≠ a}`. -/
theorem measureReal_ne_le_of_forall_measure_singleton_le
    {μ : Measure Ω} [IsFiniteMeasure μ] {a : Ω}
    (ha : ∀ b, μ {b} ≤ μ {a}) (b : Ω) :
    μ.real {x | x ≠ a} ≤ μ.real {x | x ≠ b} := by
  have hcomp (c : Ω) : μ.real {x | x ≠ c} = μ.real univ - μ.real {c} := by
    have : {x : Ω | x ≠ c} = {c}ᶜ := by ext x; simp
    rw [this, measureReal_compl (measurableSet_singleton c)]
  rw [hcomp a, hcomp b]
  exact sub_le_sub_left (ENNReal.toReal_mono (measure_ne_top μ _) (ha b)) _

/-- **Optimal Bayesian decision for a joint law** (Krzakala--Zdeborová, Theorem 12, Eq. (7.28)):
on a countable discrete parameter space `Ω`, if `a(y)` maximizes the posterior mass `Q y {b}` for
`ν`-a.e. `y`, then `a(Y)` minimizes the probability of misclassification `ℙ(T(Y) ≠ X)`. -/
theorem measureReal_ne_posterior_le_of_forall_le [Countable Ω]
    {ν : Measure Y} [IsFiniteMeasure ν] {Q : Kernel Y Ω} [IsMarkovKernel Q]
    {a T : Y → Ω} (ha_meas : Measurable a) (hT_meas : Measurable T)
    (ha : ∀ᵐ y ∂ν, ∀ b, Q y {b} ≤ Q y {a y}) :
    (ν ⊗ₘ Q).real {p | p.2 ≠ a p.1} ≤ (ν ⊗ₘ Q).real {p | p.2 ≠ T p.1} := by
  have hset (f : Y → Ω) (hf : Measurable f) : MeasurableSet {p : Y × Ω | p.2 ≠ f p.1} :=
    (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)).compl
  have hle : (ν ⊗ₘ Q) {p | p.2 ≠ a p.1} ≤ (ν ⊗ₘ Q) {p | p.2 ≠ T p.1} := by
    rw [Measure.compProd_apply (hset a ha_meas), Measure.compProd_apply (hset T hT_meas)]
    refine lintegral_mono_ae (ha.mono fun y hy => ?_)
    have hs (f : Y → Ω) : Prod.mk y ⁻¹' {p : Y × Ω | p.2 ≠ f p.1} = {f y}ᶜ := by ext x; simp
    rw [hs a, hs T, prob_compl_eq_one_sub (measurableSet_singleton _),
      prob_compl_eq_one_sub (measurableSet_singleton _)]
    exact tsub_le_tsub_left (hy (T y)) 1
  exact ENNReal.toReal_mono (measure_ne_top _ _) hle

end OBD

/-! ### Permutations of the labels -/

/-- **No relabelling improves the agreement of two independent samples** (the finite form of
Krzakala--Zdeborová, (10.9)): if `x` and `x'` are independent with the same law and `ℓ` takes
finitely many values, then `ℙ(ℓ x = π (ℓ x')) ≤ ℙ(ℓ x = ℓ x')` for every permutation `π`. For two
posterior samples, and hence by the Nishimori identity for the truth and a posterior sample, the
maximum over permutations in the overlap is attained at the identity. -/
theorem measureReal_prod_eq_perm_le {Ω L : Type*} [MeasurableSpace Ω] [Finite L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (μ : Measure Ω) [IsFiniteMeasure μ]
    {ℓ : Ω → L} (hℓ : Measurable ℓ) (π : Equiv.Perm L) :
    (μ.prod μ).real {p | ℓ p.1 = π (ℓ p.2)} ≤ (μ.prod μ).real {p | ℓ p.1 = ℓ p.2} := by
  have := Fintype.ofFinite L
  have h (σ : Equiv.Perm L) : (μ.prod μ).real {p | ℓ p.1 = σ (ℓ p.2)} =
      ∑ a, μ.real (ℓ ⁻¹' {σ a}) * μ.real (ℓ ⁻¹' {a}) := by
    have hset : {p : Ω × Ω | ℓ p.1 = σ (ℓ p.2)} = ⋃ a, (ℓ ⁻¹' {σ a}) ×ˢ (ℓ ⁻¹' {a}) := by
      ext p
      simp
    rw [hset, measureReal_iUnion_fintype]
    · simp only [measureReal_prod_prod]
    · exact fun a b hab => Disjoint.set_prod_right
        (Disjoint.preimage _ (disjoint_singleton.2 hab)) _ _
    · exact fun a => (hℓ (measurableSet_singleton _)).prod (hℓ (measurableSet_singleton _))
  have h1 := h 1
  simp only [Equiv.Perm.one_apply] at h1
  rw [h π, h1]
  exact (monovary_self fun a => μ.real (ℓ ⁻¹' {a})).sum_comp_perm_mul_le_sum_mul

end ProbabilityTheory
