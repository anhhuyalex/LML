/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqSub
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.PowSum
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Variance and centered moments

* `MeasureTheory.integral_add_prod`: `𝔼 (X + Y) = 𝔼 X + 𝔼 Y` for functions `X`, `Y` of the two
  factors of a product space;
* `MeasureTheory.integral_add_mul_add_prod`: `𝔼 (X + Y) (X' + Y') = 𝔼 X X' + 𝔼 Y Y'` for
  independent `(X, X')` and `(Y, Y')` with `Y`, `Y'` centered.
* `MeasureTheory.integral_sq_add_prod`: `𝔼 (X + Y)² = 𝔼 X² + 𝔼 Y²` for independent `X`, `Y` with
  `𝔼 Y = 0`;
* `MeasureTheory.memLp_and_integral_sq_sum_pi`: `𝔼 (∑ X i)² = ∑ 𝔼 (X i)²` for finitely many
  independent centered variables;
* `MeasureTheory.integral_integral_sq_sub_integral_sq_eq_integral_variance`, the two-replica
  identity `MeasureTheory.integral_prod_sum_mul_eq_sum_sq_integral_of_integrable` and the bounds
  `MeasureTheory.integral_prod_sum_mul_nonneg_and_le_of_memLp`;
* `ProbabilityTheory.ae_memLp_two_and_memLp_two_integral_prod_right` and its converse
  `ProbabilityTheory.memLp_two_prod_of_ae_variance_le`: square integrability on a product space
  and of the sections;
* `ProbabilityTheory.variance_prod_eq`: the law of total variance on a product space;
* `ProbabilityTheory.variance_integral_prod_right_le`,
  `ProbabilityTheory.variance_integral_prod_right_le_variance`: averaging out a variable does not
  increase the variance;
* `ProbabilityTheory.variance_integral_le_integral_variance_of_measurePreserving`: moving an
  independent part of the averaged variable from the mean to the variance;
* `ProbabilityTheory.variance_prod_le_add_integral_variance`,
  `ProbabilityTheory.variance_prod_le_add_of_ae_variance_le`: subadditivity of variance on a
  product space;
* `ProbabilityTheory.integral_add_const_sq`: the second moment of a centered variable after a
  translation;
* `ProbabilityTheory.variance_le_integral_sub_const_sq`: the variance is the least mean square
  deviation from a constant;
* `ProbabilityTheory.integral_mul_variance_sqrt_le`: `𝔼 X · Var √X ≤ Var X` for `X ≥ 0`;
* `ProbabilityTheory.integral_sub_const_sq_le_of_moment_errors`: control of the mean square
  deviation from two moment errors;
* `ProbabilityTheory.ae_eq_const_of_integral_sq_eq_sq`: with no moment error the variable is
  almost surely constant;
* `ProbabilityTheory.integral_prod_inner_sub_mean_pow_le`,
  `ProbabilityTheory.integral_integral_sub_pow_le_of_center`: even moments around a moving center;
* `ProbabilityTheory.variance_pos_of_continuous`: a nonconstant continuous function has positive
  variance under a measure with full support.
-/

@[expose] public section

namespace MeasureTheory

open ProbabilityTheory

/-- **The mean of a sum on a product space**: `𝔼 (X + Y) = 𝔼 X + 𝔼 Y` for functions `X` and `Y` of
the two factors. -/
theorem integral_add_prod {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω₁ → E} {Y : Ω₂ → E} (hX : Integrable X μ) (hY : Integrable Y ν) :
    ∫ z, (X z.1 + Y z.2) ∂(μ.prod ν) = ∫ ω, X ω ∂μ + ∫ ω, Y ω ∂ν := by
  rw [integral_add (hX.comp_fst ν) (hY.comp_snd μ), integral_fun_fst, integral_fun_snd]
  rw [probReal_univ, probReal_univ, one_smul, one_smul]

/-- **The covariance of sums on a product space**: `𝔼 (X + Y) (X' + Y') = 𝔼 X X' + 𝔼 Y Y'` if
`(X, X')` and `(Y, Y')` are independent, given as functions on the two factors, and `Y`, `Y'` are
centered. -/
theorem integral_add_mul_add_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X X' : Ω₁ → ℝ} {Y Y' : Ω₂ → ℝ} (hX : MemLp X 2 μ) (hX' : MemLp X' 2 μ) (hY : MemLp Y 2 ν)
    (hY' : MemLp Y' 2 ν) (h0 : ∫ ω, Y ω ∂ν = 0) (h0' : ∫ ω, Y' ω ∂ν = 0) :
    ∫ z, (X z.1 + Y z.2) * (X' z.1 + Y' z.2) ∂(μ.prod ν) =
      ∫ ω, X ω * X' ω ∂μ + ∫ ω, Y ω * Y' ω ∂ν := by
  have hi₁ := (hX.integrable_mul hX').comp_fst ν
  have hi₂ := (hY.integrable_mul hY').comp_snd μ
  have hi₃ := (hX.integrable one_le_two).mul_prod (hY'.integrable one_le_two)
  have hi₄ := (hX'.integrable one_le_two).mul_prod (hY.integrable one_le_two)
  calc ∫ z, (X z.1 + Y z.2) * (X' z.1 + Y' z.2) ∂(μ.prod ν)
      = ∫ z, (X z.1 * X' z.1 + Y z.2 * Y' z.2 + (X z.1 * Y' z.2 + X' z.1 * Y z.2)) ∂(μ.prod ν) := by
        congr with z; ring
    _ = ∫ z, X z.1 * X' z.1 ∂(μ.prod ν) + ∫ z, Y z.2 * Y' z.2 ∂(μ.prod ν) +
          (∫ z, X z.1 * Y' z.2 ∂(μ.prod ν) + ∫ z, X' z.1 * Y z.2 ∂(μ.prod ν)) := by
        rw [integral_add (by exact hi₁.add hi₂) (by exact hi₃.add hi₄)]
        exact congrArg₂ _ (integral_add hi₁ hi₂) (integral_add hi₃ hi₄)
    _ = _ := by
        rw [integral_prod_mul, integral_prod_mul, h0]
        rw [h0',
          integral_fun_fst (μ := μ) (ν := ν) fun ω => X ω * X' ω,
          integral_fun_snd (μ := μ) (ν := ν) fun ω => Y ω * Y' ω]
        simp

/-- **The second moment of a sum on a product space**: `𝔼 (X + Y)² = 𝔼 X² + 𝔼 Y²` for independent
`X` and `Y`, given as functions on the two factors, if `Y` is centered. -/
theorem integral_sq_add_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 ν) (h0 : ∫ ω, Y ω ∂ν = 0) :
    ∫ z, (X z.1 + Y z.2) ^ 2 ∂(μ.prod ν) = ∫ ω, X ω ^ 2 ∂μ + ∫ ω, Y ω ^ 2 ∂ν := by
  simpa only [sq] using integral_add_mul_add_prod hX hX hY hY h0 h0

/-- **The second moment of a sum of independent centered variables:** if every `X i` is square
integrable with mean `0`, then `∑ i, X i (x i)` is square integrable for the product measure, and
`𝔼 (∑ i, X i) ^ 2 = ∑ i, 𝔼 (X i) ^ 2`. -/
theorem memLp_and_integral_sq_sum_pi {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ∀ i, Ω i → ℝ} (hX : ∀ i, MemLp (X i) 2 (μ i)) (h0 : ∀ i, ∫ y, X i y ∂μ i = 0) :
    MemLp (fun x => ∑ i, X i (x i)) 2 (Measure.pi μ) ∧
      ∫ x, (∑ i, X i (x i)) ^ 2 ∂Measure.pi μ = ∑ i, ∫ y, X i y ^ 2 ∂μ i := by
  have hL (i : ι) : MemLp (fun x : ∀ i, Ω i => X i (x i)) 2 (Measure.pi μ) :=
    (hX i).comp_measurePreserving (measurePreserving_eval μ i)
  have hS : MemLp (fun x : ∀ i, Ω i => ∑ i, X i (x i)) 2 (Measure.pi μ) :=
    memLp_finsetSum _ fun i _ => hL i
  refine ⟨hS, ?_⟩
  have hm : ∫ x, ∑ i, X i (x i) ∂Measure.pi μ = 0 := by
    rw [integral_finsetSum _ fun i _ => (hL i).integrable one_le_two]
    exact Finset.sum_eq_zero fun i _ =>
      (integral_comp_eval (hX i).aestronglyMeasurable).trans (h0 i)
  have hv := variance_sum_pi hX
  rw [Finset.sum_fn, variance_of_integral_eq_zero hS.aestronglyMeasurable.aemeasurable hm] at hv
  exact hv.trans (Finset.sum_congr rfl fun i _ =>
    variance_of_integral_eq_zero (hX i).aestronglyMeasurable.aemeasurable (h0 i))

/-- The average conditional variance is the mean second moment minus the mean squared
conditional mean. Only almost everywhere square integrability of the sections is needed. -/
theorem integral_integral_sq_sub_integral_sq_eq_integral_variance
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
    {G : Ω → Measure α} [∀ d, IsProbabilityMeasure (G d)] {X : α → ℝ}
    (hX : ∀ᵐ d ∂P, MemLp X 2 (G d))
    (hm : AEStronglyMeasurable (fun d => ∫ x, X x ∂(G d)) P)
    (hsq : Integrable (fun d => ∫ x, X x ^ 2 ∂(G d)) P) :
    Integrable (fun d => Var[X; G d]) P ∧
      (∫ d, ∫ x, X x ^ 2 ∂(G d) ∂P) - (∫ d, (∫ x, X x ∂(G d)) ^ 2 ∂P) =
        ∫ d, Var[X; G d] ∂P := by
  have hmean : Integrable (fun d => (∫ x, X x ∂(G d)) ^ 2) P :=
    hsq.mono' (hm.pow 2) (hX.mono fun d hd => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [Real.norm_eq_abs, sq_abs] using sq_norm_integral_le_integral_sq_norm hd)
  have he : (fun d => (∫ x, X x ^ 2 ∂(G d)) - (∫ x, X x ∂(G d)) ^ 2) =ᵐ[P]
      fun d => Var[X; G d] := hX.mono fun _ hd => (variance_eq_sub hd).symm
  refine ⟨(hsq.sub hmean).congr he, ?_⟩
  rw [← integral_sub hsq hmean]
  exact integral_congr_ae he

/-- **Two independent replicas.** For an s-finite measure and integrable `f_k` valued in any
`RCLike` field, the two-replica average of the overlap `∑_{k ∈ s} f_k(x¹) f_k(x²)` is the sum of
the squared one-replica means. -/
theorem integral_prod_sum_mul_eq_sum_sq_integral_of_integrable {α κ 𝕜 : Type*} [RCLike 𝕜]
    [MeasurableSpace α] (μ : Measure α) [SFinite μ] (s : Finset κ) (f : κ → α → 𝕜)
    (hf : ∀ k ∈ s, Integrable (f k) μ) :
    ∫ x, ∑ k ∈ s, f k x.1 * f k x.2 ∂(μ.prod μ) = ∑ k ∈ s, (∫ a, f k a ∂μ) ^ 2 := by
  rw [integral_finsetSum _ fun k hk => (hf k hk).mul_prod (hf k hk)]
  exact Finset.sum_congr rfl fun k _ => by rw [integral_prod_mul, sq]

/-- **Two-replica overlap bounds.** For a probability measure and square-integrable `f_k`, the
two-replica average of `∑_{k ∈ s} f_k(x¹) f_k(x²)` lies between `0` and the one-replica average of
`∑_{k ∈ s} f_k²` (the difference is a sum of variances). -/
theorem integral_prod_sum_mul_nonneg_and_le_of_memLp {α κ : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Finset κ) (f : κ → α → ℝ)
    (hf : ∀ k ∈ s, MemLp (f k) 2 μ) :
    0 ≤ ∫ x, ∑ k ∈ s, f k x.1 * f k x.2 ∂(μ.prod μ) ∧
      ∫ x, ∑ k ∈ s, f k x.1 * f k x.2 ∂(μ.prod μ) ≤ ∫ a, ∑ k ∈ s, f k a ^ 2 ∂μ := by
  rw [integral_prod_sum_mul_eq_sum_sq_integral_of_integrable μ s f
      fun k hk => (hf k hk).integrable one_le_two,
    integral_finsetSum _ fun k hk => (hf k hk).integrable_sq]
  refine ⟨Finset.sum_nonneg fun k _ => sq_nonneg _, Finset.sum_le_sum fun k hk => ?_⟩
  simpa only [Real.norm_eq_abs, sq_abs] using sq_norm_integral_le_integral_sq_norm (hf k hk)

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

/-- For `F ∈ L²(μ ⊗ ν)` on a product of probability spaces, almost every section `F (a, ·)` is in
`L²(ν)` and the section mean `a ↦ ∫ b, F (a, b) ∂ν` is in `L²(μ)`. -/
theorem ae_memLp_two_and_memLp_two_integral_prod_right {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {F : α × β → ℝ} (hF : MemLp F 2 (μ.prod ν)) :
    (∀ᵐ a ∂μ, MemLp (fun b => F (a, b)) 2 ν) ∧
      MemLp (fun a => ∫ b, F (a, b) ∂ν) 2 μ := by
  have hF2 := hF.integrable_sq
  have hsec : ∀ᵐ a ∂μ, MemLp (fun b => F (a, b)) 2 ν := by
    filter_upwards [hF2.prod_right_ae, hF.aestronglyMeasurable.prodMk_left] with a ha hm
    exact (memLp_two_iff_integrable_sq hm).2 ha
  have hm : AEStronglyMeasurable (fun a => ∫ b, F (a, b) ∂ν) μ :=
    hF.aestronglyMeasurable.integral_prod_right'
  have hmsq : Integrable (fun a => (∫ b, F (a, b) ∂ν) ^ 2) μ :=
    hF2.integral_prod_left.mono' (hm.pow 2) (hsec.mono fun a ha => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [Real.norm_eq_abs, sq_abs] using sq_norm_integral_le_integral_sq_norm ha)
  exact ⟨hsec, (memLp_two_iff_integrable_sq hm).2 hmsq⟩

/-- **Square integrability on a product from the sections**: if almost every section `F (a, ·)` is
square integrable, with variance at most `V` and mean at most `B` in absolute value, then `F` is
square integrable on `μ ⊗ ν`. A converse of `ae_memLp_two_and_memLp_two_integral_prod_right`. -/
theorem memLp_two_prod_of_ae_variance_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    {F : α × β → ℝ} (hF : AEStronglyMeasurable F (μ.prod ν)) {V B : ℝ}
    (h : ∀ᵐ a ∂μ, MemLp (fun b => F (a, b)) 2 ν ∧ Var[fun b => F (a, b); ν] ≤ V ∧
      |∫ b, F (a, b) ∂ν| ≤ B) :
    MemLp F 2 (μ.prod ν) := by
  refine (memLp_two_iff_integrable_sq hF).2 ((integrable_prod_iff (hF.pow 2)).2
    ⟨h.mono fun a ha => ha.1.integrable_sq, ?_⟩)
  refine Integrable.of_bound (hF.pow 2).norm.integral_prod_right' (V + B ^ 2)
    (h.mono fun a ⟨hmem, hvar, hmean⟩ => ?_)
  have heq := variance_eq_sub hmem
  simp only [Pi.pow_apply] at heq
  simp only [Pi.pow_apply, Real.norm_eq_abs, abs_pow, sq_abs]
  rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  nlinarith [sq_abs (∫ b, F (a, b) ∂ν), abs_nonneg (∫ b, F (a, b) ∂ν)]

/-- **The law of total variance on a product space**: the variance of a square-integrable `F` is
the mean variance of its sections plus the variance of their means. TauCeti proves the
extended-variance form without square integrability (`TauCeti.Probability.evariance_prod_eq`). -/
theorem variance_prod_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F : α × β → ℝ}
    (hF : MemLp F 2 (μ.prod ν)) :
    Var[F; μ.prod ν] = ∫ a, Var[fun b => F (a, b); ν] ∂μ + Var[fun a => ∫ b, F (a, b) ∂ν; μ] := by
  have hF2 := hF.integrable_sq
  obtain ⟨hsec, hmL⟩ := ae_memLp_two_and_memLp_two_integral_prod_right hF
  have hvar : (fun a => Var[fun b => F (a, b); ν]) =ᵐ[μ]
      fun a => (∫ b, F (a, b) ^ 2 ∂ν) - (∫ b, F (a, b) ∂ν) ^ 2 :=
    hsec.mono fun a ha => variance_eq_sub ha
  rw [variance_eq_sub hF, variance_eq_sub hmL, integral_congr_ae hvar,
    integral_sub hF2.integral_prod_left hmL.integrable_sq]
  simp only [Pi.pow_apply]
  rw [integral_prod _ hF2, integral_prod _ (hF.integrable one_le_two)]
  ring

/-- **Averaging out a variable does not increase the variance**: for `F ∈ L²(μ ⊗ ν)`, the variance
of the partial mean `a ↦ ∫ b, F (a, b) ∂ν` is at most the mean over `b` of the variances of the
sections `F (·, b)`. The square-integrable case of Tau Ceti's
`MeasureTheory.Integrable.evariance_integral_prod_le`. -/
theorem variance_integral_prod_right_le {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {F : α × β → ℝ} (hF : MemLp F 2 (μ.prod ν)) :
    Var[fun a => ∫ b, F (a, b) ∂ν; μ] ≤ ∫ b, Var[fun a => F (a, b); μ] ∂ν := by
  obtain ⟨-, hmL⟩ := ae_memLp_two_and_memLp_two_integral_prod_right hF
  have hF_swap : MemLp (fun p : β × α => F (p.2, p.1)) 2 (ν.prod μ) :=
    hF.comp_measurePreserving Measure.measurePreserving_swap
  obtain ⟨hsec, hmL'⟩ := ae_memLp_two_and_memLp_two_integral_prod_right hF_swap
  have hi : Integrable (fun b => Var[fun a => F (a, b); μ]) ν :=
    (hF_swap.integrable_sq.integral_prod_left.sub hmL'.integrable_sq).congr
      (hsec.mono fun b hb => (variance_eq_sub hb).symm)
  have h := (hF.integrable one_le_two).evariance_integral_prod_le
  rw [measure_univ, one_mul] at h
  rw [← hmL.ofReal_variance_eq,
    lintegral_congr_ae (hsec.mono fun b hb => hb.ofReal_variance_eq.symm),
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => variance_nonneg _ _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => variance_nonneg _ _)).1 h

/-- **Averaging out a variable of a product space does not increase the variance**: the variance
of the partial mean `a ↦ ∫ b, F (a, b) ∂ν` is at most the variance of `F` on `μ ⊗ ν`. This is the
law of total variance `variance_prod_eq` without its first term. -/
theorem variance_integral_prod_right_le_variance {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {F : α × β → ℝ} (hF : MemLp F 2 (μ.prod ν)) :
    Var[fun a => ∫ b, F (a, b) ∂ν; μ] ≤ Var[F; μ.prod ν] := by
  rw [variance_prod_eq hF]
  exact le_add_of_nonneg_left (integral_nonneg fun _ => variance_nonneg _ _)

/-- **The variance of a partial mean when the averaged variable has an independent part**: let `Q`
be the image of `ν ⊗ κ` under `Ψ`. For `F ∈ L²(μ ⊗ Q)`, the variance over `a` of `∫ d, F (a, d) ∂Q`
is at most the mean over `c` of the variances of `(a, b) ↦ F (a, Ψ (b, c))` on `μ ⊗ ν`. A variable
`b` can therefore be moved from the inner mean to the variance. -/
theorem variance_integral_le_integral_variance_of_measurePreserving {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {μ : Measure α} {ν : Measure β} {κ : Measure γ} {Q : Measure δ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] {Ψ : β × γ → δ}
    (hΨ : MeasurePreserving Ψ (ν.prod κ) Q) {F : α × δ → ℝ} (hF : MemLp F 2 (μ.prod Q)) :
    Var[fun a => ∫ d, F (a, d) ∂Q; μ] ≤
      ∫ c, Var[fun q : α × β => F (q.1, Ψ (q.2, c)); μ.prod ν] ∂κ := by
  have : IsProbabilityMeasure Q := by
    rw [← hΨ.map_eq]
    exact Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable |>.2 inferInstance
  have hΦ : MeasurePreserving (fun x : (α × β) × γ => (x.1.1, Ψ (x.1.2, x.2)))
      ((μ.prod ν).prod κ) (μ.prod Q) :=
    ((MeasurePreserving.id μ).prod hΨ).comp (measurePreserving_prodAssoc μ ν κ)
  have hF' : MemLp (fun x : (α × β) × γ => F (x.1.1, Ψ (x.1.2, x.2))) 2 ((μ.prod ν).prod κ) :=
    hF.comp_measurePreserving hΦ
  have hmean : (fun a => ∫ d, F (a, d) ∂Q) =ᵐ[μ] fun a => ∫ b, ∫ c, F (a, Ψ (b, c)) ∂κ ∂ν := by
    filter_upwards [(ae_memLp_two_and_memLp_two_integral_prod_right hF).1] with a ha
    have hi : Integrable (fun p : β × γ => F (a, Ψ p)) (ν.prod κ) :=
      (ha.comp_measurePreserving hΨ).integrable one_le_two
    rw [← hΨ.integral_comp_of_aestronglyMeasurable ha.aestronglyMeasurable]
    exact integral_prod _ hi
  have h1 := variance_integral_prod_right_le_variance
    (ae_memLp_two_and_memLp_two_integral_prod_right hF').2
  have h2 := variance_integral_prod_right_le hF'
  rw [variance_congr hmean]
  exact h1.trans h2

/-- **Subadditivity of variance on a product space**: for `F ∈ L²(μ ⊗ ν)`,
`Var_{μ ⊗ ν} F ≤ ∫ a, Var_ν (F (a, ·)) ∂μ + ∫ b, Var_μ (F (·, b)) ∂ν`.
It combines the law of total variance `variance_prod_eq` with `variance_integral_prod_right_le`.
TauCeti proves the extended-variance form (`TauCeti.Probability.evariance_prod_le`). -/
theorem variance_prod_le_add_integral_variance {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {F : α × β → ℝ} (hF : MemLp F 2 (μ.prod ν)) :
    Var[F; μ.prod ν] ≤
      ∫ a, Var[fun b => F (a, b); ν] ∂μ + ∫ b, Var[fun a => F (a, b); μ] ∂ν := by
  rw [variance_prod_eq hF]
  exact add_le_add le_rfl (variance_integral_prod_right_le hF)

/-- **The variance on a product space is at most the sum of the bounds in each variable**: if
`Var_μ (F (·, y)) ≤ a` for almost every `y` and `Var_ν (F (x, ·)) ≤ b` for almost every `x`, then
`Var_{μ ⊗ ν} F ≤ a + b`. -/
theorem variance_prod_le_add_of_ae_variance_le {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {F : α × β → ℝ} (hF : MemLp F 2 (μ.prod ν)) {a b : ℝ}
    (ha : ∀ᵐ y ∂ν, Var[fun x => F (x, y); μ] ≤ a) (hb : ∀ᵐ x ∂μ, Var[fun y => F (x, y); ν] ≤ b) :
    Var[F; μ.prod ν] ≤ a + b := by
  have h₁ := integral_mono_of_nonneg (.of_forall fun _ => variance_nonneg _ _)
    (integrable_const a) ha
  have h₂ := integral_mono_of_nonneg (.of_forall fun _ => variance_nonneg _ _)
    (integrable_const b) hb
  rw [integral_const, probReal_univ, one_smul] at h₁ h₂
  linarith [variance_prod_le_add_integral_variance hF]

/-- **Second moment on a product space, bounded one variable at a time**: if
`‖f (x, y)‖² ≤ g x + h y` almost everywhere with integrable `g` and `h`, then `f` is square
integrable and `∫ ‖f‖² ≤ ∫ g + ∫ h`. -/
theorem memLp_two_and_integral_norm_sq_le_of_norm_sq_le_add {α β V : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup V] {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : α × β → V}
    (hf : AEStronglyMeasurable f (μ.prod ν)) {g : α → ℝ} {h : β → ℝ} (hg : Integrable g μ)
    (hh : Integrable h ν) (hle : ∀ᵐ p ∂μ.prod ν, ‖f p‖ ^ 2 ≤ g p.1 + h p.2) :
    MemLp f 2 (μ.prod ν) ∧ ∫ p, ‖f p‖ ^ 2 ∂μ.prod ν ≤ ∫ x, g x ∂μ + ∫ y, h y ∂ν := by
  have hi := (hg.comp_fst ν).add (hh.comp_snd μ)
  refine ⟨(memLp_two_iff_integrable_sq_norm hf).2 (hi.mono' (hf.norm.pow 2)
    (hle.mono fun p hp => (Real.norm_of_nonneg (sq_nonneg _)).trans_le hp)), ?_⟩
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hi hle).trans_eq ?_
  refine (integral_add (hg.comp_fst ν) (hh.comp_snd μ)).trans ?_
  rw [integral_fun_fst, integral_fun_snd, probReal_univ, probReal_univ]
  simp only [one_smul]

/-- If the first two moments approximate those of a constant, the mean-square error is small.
No sign hypotheses on the target or the stated error bounds are needed. -/
theorem integral_sub_const_sq_le_of_moment_errors {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hμ : μ.real Set.univ ≤ 1)
    {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {G ε₁ ε₂ : ℝ} (h₁ : |(∫ ω, X ω ∂μ) - G| ≤ ε₁)
    (h₂ : |(∫ ω, X ω ^ 2 ∂μ) - G ^ 2| ≤ ε₂) :
    (∫ ω, (X ω - G) ^ 2 ∂μ) ≤ ε₂ + 2 * |G| * ε₁ := by
  have hc : |2 * G * ((∫ ω, X ω ∂μ) - G)| ≤ 2 * |G| * ε₁ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  have hsecond := (le_abs_self _).trans h₂
  have hcross := (abs_le.mp hc).1
  have he := integral_sq_sub hX.integrable_sq (integrable_const (G ^ 2))
    ((hX.integrable one_le_two).mul_const G)
  simp only [integral_mul_const, integral_const, smul_eq_mul] at he
  rw [he]
  have hm := mul_le_mul_of_nonneg_right hμ (sq_nonneg G)
  nlinarith only [hsecond, hcross, hm]

/-- The second moment of a centered variable after a translation. -/
theorem integral_add_const_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 2 P) (h0 : ∫ ω, Y ω ∂P = 0) (b : ℝ) :
    ∫ ω, (Y ω + b) ^ 2 ∂P = ∫ ω, Y ω ^ 2 ∂P + b ^ 2 := by
  simpa only [sub_neg_eq_add, h0, zero_add, variance_of_integral_eq_zero hY.aemeasurable h0] using
    integral_sub_sq_eq_variance_add hY (-b)

/-- The variance of `X` is bounded by the mean-square distance to any constant `G`. No square
integrability is needed: without it both sides are `0` by the junk-value conventions. -/
theorem variance_le_integral_sub_const_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (G : ℝ) : variance X μ ≤ ∫ ω, (X ω - G) ^ 2 ∂μ := by
  calc variance X μ = variance (fun ω => X ω - G) μ := (variance_sub_const hX G).symm
    _ ≤ ∫ ω, (X ω - G) ^ 2 ∂μ := variance_le_expectation_sq (hX.sub aestronglyMeasurable_const)

/-- **The variance of the square root** of a nonnegative variable is at most the variance divided by
the mean. The bound is stated without a division, so it also holds if the mean is `0`. -/
theorem integral_mul_variance_sqrt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) (h0 : 0 ≤ᵐ[μ] X) :
    (∫ ω, X ω ∂μ) * variance (fun ω ↦ √(X ω)) μ ≤ variance X μ := by
  have hm : 0 ≤ ∫ ω, X ω ∂μ := integral_nonneg_of_ae h0
  set m := ∫ ω, X ω ∂μ with hmdef
  have hs : AEStronglyMeasurable (fun ω ↦ √(X ω)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hX.aestronglyMeasurable
  rw [variance_eq_integral hX.aemeasurable, ← hmdef]
  refine (mul_le_mul_of_nonneg_left (variance_le_integral_sub_const_sq hs √m) hm).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ by positivity)
    (hX.sub (memLp_const m)).integrable_sq (h0.mono fun ω hω ↦ ?_)
  -- `X - m = (√X - √m) (√X + √m)`, and the square of the second factor is at least `m`.
  have hfac : X ω - m = (√(X ω) - √m) * (√(X ω) + √m) := by
    linear_combination -Real.sq_sqrt hω + Real.sq_sqrt hm
  have hle : m ≤ (√(X ω) + √m) ^ 2 := by
    calc m = √m ^ 2 := (Real.sq_sqrt hm).symm
      _ ≤ (√(X ω) + √m) ^ 2 := by
        gcongr
        exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  simp only [hfac, mul_pow]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)

/-- The mean-square distance to the mean is bounded by the mean-square distance to any constant
(only a.e. strong measurability is needed). -/
theorem integral_sub_integral_sq_le_integral_sub_const_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) (G : ℝ) :
    ∫ ω, (X ω - ∫ y, X y ∂μ) ^ 2 ∂μ ≤ ∫ ω, (X ω - G) ^ 2 ∂μ := by
  rw [← variance_eq_integral hX.aemeasurable]
  exact variance_le_integral_sub_const_sq hX G

open scoped RealInnerProductSpace in
/-- The mean squared distance to the overall mean of a two-level law is at most its
uncentered second moment. The state and disorder measures are probability laws. -/
theorem integral_integral_norm_sub_mean_sq_le {Ω α H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → Measure α}
    [∀ d, IsProbabilityMeasure (G d)] {X : Ω → α → H} (hX : ∀ᵐ d ∂P, MemLp (X d) 2 (G d))
    (h1m : AEStronglyMeasurable (fun d => ∫ x, X d x ∂G d) P)
    (h2 : Integrable (fun d => ∫ x, ‖X d x‖ ^ 2 ∂G d) P) {m : H}
    (hm : m = ∫ d, ∫ x, X d x ∂G d ∂P) :
    Integrable (fun d => ∫ x, ‖X d x - m‖ ^ 2 ∂G d) P ∧
      ∫ d, ∫ x, ‖X d x - m‖ ^ 2 ∂G d ∂P ≤ ∫ d, ∫ x, ‖X d x‖ ^ 2 ∂G d ∂P := by
  by_cases hH : CompleteSpace H
  swap
  · simp only [hm, integral_of_not_completeSpace hH, sub_zero]
    exact ⟨h2, le_rfl⟩
  have h1 : Integrable (fun d => ∫ x, X d x ∂G d) P := by
    refine ((integrable_const (1 : ℝ)).add h2).mono' h1m (hX.mono fun d hd => ?_)
    have hj := sq_norm_integral_le_integral_sq_norm hd
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖∫ x, X d x ∂G d‖ - 1), norm_nonneg (∫ x, X d x ∂G d)]
  have he : ∀ᵐ d ∂P, ∫ x, ‖X d x - m‖ ^ 2 ∂G d
      = (∫ x, ‖X d x‖ ^ 2 ∂G d) - 2 * ⟪m, ∫ x, X d x ∂G d⟫ + ‖m‖ ^ 2 := by
    refine hX.mono fun d hd => ?_
    have hi := hd.integrable one_le_two
    have hsq : Integrable (fun x => ‖X d x‖ ^ 2) (G d) := hd.norm.integrable_sq
    have hin : Integrable (fun x => 2 * ⟪m, X d x⟫) (G d) := (hi.const_inner m).const_mul 2
    simp only [norm_sub_sq_real, real_inner_comm m]
    rw [integral_add (hsq.sub' hin) (integrable_const _), integral_sub hsq hin,
      integral_const_mul]
    rw [integral_inner hi, integral_const, probReal_univ, one_smul]
  have hin : Integrable (fun d => 2 * ⟪m, ∫ x, X d x ∂G d⟫) P := (h1.const_inner m).const_mul 2
  have h12 : Integrable (fun d => (∫ x, ‖X d x‖ ^ 2 ∂G d)
      - 2 * ⟪m, ∫ x, X d x ∂G d⟫) P := h2.sub' hin
  have hi : Integrable (fun d => (∫ x, ‖X d x‖ ^ 2 ∂G d)
      - 2 * ⟪m, ∫ x, X d x ∂G d⟫ + ‖m‖ ^ 2) P := h12.add (integrable_const _)
  refine ⟨hi.congr (he.mono fun d hd => hd.symm), ?_⟩
  rw [integral_congr_ae he, integral_add h12 (integrable_const _), integral_sub h2 hin]
  rw [integral_const_mul, integral_inner h1, integral_const]
  rw [probReal_univ, one_smul, ← hm]
  rw [real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖m‖]

/-- **The mean is the best constant, for a two-level law.** The mean square distance of `X` to its
overall mean `∫ d, ∫ x, X d x ∂G d ∂P` is at most its mean square distance to any constant. -/
theorem integral_integral_sub_mean_sq_le_sub_const_sq {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → Measure α}
    [∀ d, IsProbabilityMeasure (G d)] {X : Ω → α → ℝ} (hX : ∀ᵐ d ∂P, MemLp (X d) 2 (G d))
    (h1 : Integrable (fun d => ∫ x, X d x ∂G d) P) (c : ℝ)
    (h2 : Integrable (fun d => ∫ x, (X d x - c) ^ 2 ∂G d) P) :
    ∫ d, ∫ x, (X d x - ∫ d, ∫ x, X d x ∂G d ∂P) ^ 2 ∂G d ∂P ≤
      ∫ d, ∫ x, (X d x - c) ^ 2 ∂G d ∂P := by
  have hm : (fun d => ∫ x, (X d x - c) ∂G d) =ᵐ[P] fun d => ∫ x, X d x ∂G d - c :=
    hX.mono fun d hd => by
      simp only [integral_sub (hd.integrable one_le_two) (integrable_const c), integral_const,
        probReal_univ, one_smul]
  have h := (integral_integral_norm_sub_mean_sq_le (X := fun d x => X d x - c)
    (hX.mono fun d hd => hd.sub (memLp_const c))
    ((h1.sub (integrable_const c)).congr hm.symm).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs, sq_abs] using h2) rfl).2
  rw [integral_congr_ae hm, integral_sub h1 (integrable_const c), integral_const] at h
  rw [probReal_univ, one_smul] at h
  simpa only [Real.norm_eq_abs, sq_abs, sub_sub_sub_cancel_right] using h

/-- **A random variable with the moments of a constant is that constant.** If `𝔼B = m` and
`𝔼B² = m²` for a square integrable `B` on a probability space, then `B = m` almost surely: its
variance `𝔼B² - (𝔼B)²` is zero. -/
theorem ae_eq_const_of_integral_sq_eq_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → ℝ}
    (hB : MemLp B 2 P) {m : ℝ} (h1 : ∫ ω, B ω ∂P = m) (h2 : ∫ ω, B ω ^ 2 ∂P = m ^ 2) :
    B =ᵐ[P] fun _ => m := by
  have hv : evariance B P = 0 := by
    rw [← hB.ofReal_variance_eq, variance_eq_sub hB]
    simp [Pi.pow_apply, h1, h2]
  have h := (evariance_eq_zero_iff hB.aestronglyMeasurable.aemeasurable).1 hv
  rwa [h1] at h

section

open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- **The variance of the overlap of two replicas.** Let `T` be a random vector with `‖T‖ ≤ D`,
such that `Var ⟪v, T⟫ ≤ V ‖v‖²` in every fixed direction `v`. For two independent copies, the
variance of `⟪T¹, T²⟫` is at most `2 V D²`. The dimension of the space does not appear. -/
theorem variance_prod_inner_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] {T : Y → E} (hT : AEStronglyMeasurable T μ) {D V : ℝ} (hV0 : 0 ≤ V)
    (hD : ∀ᵐ y ∂μ, ‖T y‖ ≤ D) (hV : ∀ v, Var[fun y => ⟪v, T y⟫; μ] ≤ V * ‖v‖ ^ 2) :
    Var[fun p : Y × Y => ⟪T p.1, T p.2⟫; μ.prod μ] ≤ 2 * (V * D ^ 2) := by
  have hmem : MemLp (fun p : Y × Y => ⟪T p.1, T p.2⟫) 2 (μ.prod μ) :=
    MemLp.of_bound (hT.comp_fst.inner hT.comp_snd) (D * D) <| by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hD,
        Measure.quasiMeasurePreserving_snd.ae hD] with p h1 h2
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))
  have hle : ∀ᵐ y ∂μ, V * ‖T y‖ ^ 2 ≤ V * D ^ 2 := hD.mono fun y hy =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) hV0
  have key : ∫ a, Var[fun b => ⟪T a, T b⟫; μ] ∂μ ≤ V * D ^ 2 :=
    (integral_mono_of_nonneg (ae_of_all _ fun _ => variance_nonneg _ _) (integrable_const _)
      (hle.mono fun a ha => (hV _).trans ha)).trans_eq (by simp)
  refine (variance_prod_le_add_integral_variance hmem).trans ?_
  have hsymm : ∫ b, Var[fun a => ⟪T a, T b⟫; μ] ∂μ = ∫ a, Var[fun b => ⟪T a, T b⟫; μ] ∂μ := by
    simp only [real_inner_comm]
  rw [hsymm]
  linarith

/-- Common conditional-centering argument for a scaled inner product of two independent samples. -/
theorem integral_prod_inner_sub_mean_pow_le (μ : Measure E) [IsProbabilityMeasure μ] (s : ℝ)
    {k : ℕ} (hk : k ≠ 0) {A B : ℝ} (hA : 0 ≤ A)
    (hnorm : Integrable (fun x : E => ‖x‖ ^ (2 * k)) μ)
    (hB : ∫ x : E, ‖x‖ ^ (2 * k) ∂μ ≤ B)
    (hproj : ∀ a : E, Integrable (fun x => (s * ⟪a, x⟫ - s * ⟪a, ∫ y, y ∂μ⟫) ^ (2 * k)) μ ∧
      ∫ x, (s * ⟪a, x⟫ - s * ⟪a, ∫ y, y ∂μ⟫) ^ (2 * k) ∂μ ≤ A * ‖a‖ ^ (2 * k)) :
    Integrable (fun p : E × E =>
      (s * ⟪p.1, p.2⟫ - ∫ q : E × E, s * ⟪q.1, q.2⟫ ∂(μ.prod μ)) ^ (2 * k)) (μ.prod μ) ∧
    ∫ p : E × E, (s * ⟪p.1, p.2⟫ - ∫ q : E × E, s * ⟪q.1, q.2⟫ ∂(μ.prod μ)) ^ (2 * k)
      ∂(μ.prod μ) ≤ 4 ^ k * (A * B) := by
  have hn : 1 ≤ 2 * k := by omega
  let p : ℝ≥0∞ := Nat.cast (2 * k)
  have hp1 : 1 ≤ p := by
    dsimp only [p]
    exact_mod_cast hn
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpt : p ≠ ∞ := ENNReal.natCast_ne_top _
  have hpow : p.toReal = ((2 * k : ℕ) : ℝ) := by simp [p]
  have hmem : MemLp (fun x : E => x) p μ :=
    (integrable_norm_rpow_iff aestronglyMeasurable_id hp0 hpt).1
      (by simpa only [id_eq, hpow, Real.rpow_natCast] using hnorm)
  let b : E := ∫ x, x ∂μ
  have hid := hmem.integrable hp1
  have hb : ‖b‖ ^ (2 * k) ≤ B := by
    have hb' := norm_integral_rpow_le_integral_norm_rpow hp1 hpt hmem
    have hj : ‖b‖ ^ (2 * k) ≤ ∫ x : E, ‖x‖ ^ (2 * k) ∂μ := by
      simpa only [b, hpow, Real.rpow_natCast] using hb'
    exact hj.trans hB
  have hmean : ∫ q : E × E, s * ⟪q.1, q.2⟫ ∂(μ.prod μ) = s * ⟪b, b⟫ := by
    rw [integral_const_mul]
    exact congrArg (s * ·) (integral_prod_bilin (innerSL ℝ) hid hid)
  let X : E × E → ℝ := fun p => s * ⟪p.1, p.2⟫ - s * ⟪p.1, b⟫
  let Y : E → ℝ := fun x => s * ⟪b, x⟫ - s * ⟪b, b⟫
  have hXm : Measurable X := by fun_prop
  have hYm : Measurable Y := by fun_prop
  have heven : Even (2 * k) := even_two_mul k
  obtain ⟨hXi, hXI⟩ := TauCeti.integrable_and_integral_prod_le
    (hXm.pow_const (2 * k)).aestronglyMeasurable (ae_of_all _ fun p => heven.pow_nonneg (X p))
    (hnorm.const_mul A) (ae_of_all _ hproj)
  rw [integral_const_mul] at hXI
  replace hXI := hXI.trans (mul_le_mul_of_nonneg_left hB hA)
  have hYi : Integrable (fun p : E × E => Y p.1 ^ (2 * k)) (μ.prod μ) :=
    (hproj b).1.comp_fst μ
  have hYI : ∫ p : E × E, Y p.1 ^ (2 * k) ∂(μ.prod μ) ≤ A * B := by
    rw [integral_fun_fst (fun x => Y x ^ (2 * k)), probReal_univ, one_smul]
    exact (hproj b).2.trans (mul_le_mul_of_nonneg_left hb hA)
  have hsum := integral_add_pow_two_mul_le_four_pow_mul (μ := μ.prod μ) (X := X)
    (Y := fun p => Y p.1) hXm.aestronglyMeasurable (hYm.comp measurable_fst).aestronglyMeasurable
    (by omega) hXi hYi hXI hYI
  have e (p : E × E) : s * ⟪p.1, p.2⟫ - s * ⟪b, b⟫ = X p + Y p.1 := by
    dsimp [X, Y]
    rw [real_inner_comm p.1 b]
    ring
  simp_rw [hmean, e]
  exact hsum

end

/-- Combine an even moment around an environment-dependent center with the moment of
the displacement of that center from a fixed target. -/
theorem integral_integral_sub_pow_le_of_center {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {G : Ω → Measure α}
    [∀ d, IsProbabilityMeasure (G d)] {R : α → ℝ} (hR : Measurable R) {k : ℕ} (hk : k ≠ 0)
    {center : Ω → ℝ}
    (c : ℝ) (hm : Measurable fun d => ∫ σ, (R σ - c) ^ (2 * k) ∂(G d))
    (hfix : ∀ d, Integrable (fun σ => (R σ - center d) ^ (2 * k)) (G d))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1i : Integrable (fun d => ∫ σ, (R σ - center d) ^ (2 * k) ∂(G d)) P)
    (h1 : ∫ d, ∫ σ, (R σ - center d) ^ (2 * k) ∂(G d) ∂P ≤ a ^ k)
    (h2i : Integrable (fun d => (center d - c) ^ (2 * k)) P)
    (h2 : ∫ d, (center d - c) ^ (2 * k) ∂P ≤ b ^ k) :
    Integrable (fun d => ∫ σ, (R σ - c) ^ (2 * k) ∂(G d)) P ∧
      ∫ d, ∫ σ, (R σ - c) ^ (2 * k) ∂(G d) ∂P ≤ (4 * (a + b)) ^ k := by
  have heven : Even (2 * k) := even_two_mul k
  have hpt : ∀ d, ∫ σ, (R σ - c) ^ (2 * k) ∂(G d) ≤ 2 ^ (2 * k - 1) *
      ((∫ σ, (R σ - center d) ^ (2 * k) ∂(G d)) +
        (center d - c) ^ (2 * k)) := fun d => by
    have h := (integral_add_pow_two_mul_le (μ := G d)
      (X := fun σ => R σ - center d) (Y := fun _ => center d - c)
      (hR.sub_const _).aestronglyMeasurable aestronglyMeasurable_const (hfix d)
      (integrable_const _)).2
    simpa only [sub_add_sub_cancel, integral_const, probReal_univ, one_smul] using h
  have hdom := (h1i.add h2i).const_mul (2 ^ (2 * k - 1) : ℝ)
  have hi : Integrable (fun d => ∫ σ, (R σ - c) ^ (2 * k) ∂(G d)) P :=
    Integrable.mono' hdom hm.aestronglyMeasurable (ae_of_all _ fun d => by
      rw [Real.norm_of_nonneg (integral_nonneg fun σ => heven.pow_nonneg _)]
      exact hpt d)
  refine ⟨hi, (integral_mono hi hdom hpt).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add h1i h2i]
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)).trans ?_
  have h4 : (2 : ℝ) ^ (2 * k - 1) ≤ 4 ^ k := by
    rw [show (4 : ℝ) ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num]
    exact pow_le_pow_right₀ one_le_two (by omega)
  rw [mul_pow]
  exact mul_le_mul h4 (pow_add_pow_le ha hb hk) (by positivity) (by positivity)

/-- **The variance of a random variable with values in `[-R, R]` lies in `[0, R²]`.** -/
theorem variance_mem_Icc_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {R : ℝ}
    (h : ∀ᵐ ω ∂P, |X ω| ≤ R) : variance X P ∈ Set.Icc 0 (R ^ 2) :=
  ⟨variance_nonneg _ _, (variance_le_sq_of_bounded (h.mono fun _ => abs_le.1) hX).trans_eq
    (by ring)⟩

/-- **A nonconstant continuous function of a random variable with full support has positive
variance.** -/
theorem variance_pos_of_continuous {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {f : X → ℝ} (hf : Continuous f)
    (h2 : MemLp f 2 μ) {x y : X} (hxy : f x ≠ f y) : 0 < Var[f; μ] := by
  refine (variance_nonneg f μ).lt_of_ne' fun h => hxy ?_
  have h := (hf.ae_eq_iff_eq μ continuous_const).1 (ae_eq_integral_of_variance_eq_zero h2 h)
  rw [h]

end ProbabilityTheory
