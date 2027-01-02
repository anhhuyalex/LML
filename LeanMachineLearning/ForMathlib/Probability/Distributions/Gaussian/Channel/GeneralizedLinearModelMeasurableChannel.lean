/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModel
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelUniformBounds
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.RegularOutputChannel
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.Analysis.Convex.MonotoneFamilySupInf
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.EmpiricalGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelComparison
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelInputLimit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelLimit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelSideChannelComparison
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.RegularOutputChannelApproximation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.RegularOutputChannelFreeEntropy
import LeanMachineLearning.ForMathlib.Probability.SampleMeanL1
import LeanMachineLearning.ForMathlib.Topology.UniformSpace.LimitInterchange
import TauCeti.Algebra.Order.Group.MinMax

/-!
# The replica-symmetric formula for measurable output channels

The signal has `n` independent coordinates with the law `μ`, the design has independent standard
Gaussian entries, and an observation has the density `f · s` with respect to a finite measure `ν`,
where `s` is the input. The replica-symmetric formula for the limit of the free entropy per
coordinate is proved in `GeneralizedLinearModelLimit.lean` for priors with bounded support and for
regular output channels, whose densities are smooth in the input and bounded below. Here the prior
only needs a finite second moment, and the densities only need to be jointly measurable and bounded.
So the observation can be the sign of the input, without noise. The signal can also be observed
through a Gaussian side channel, and the formula without it is the case of the signal-to-noise ratio
zero.

The proof has two steps, and in each step the free entropy per coordinate and the formula change
only a little, uniformly in the size of the model. First the prior of a model with a regular channel
is replaced by its truncation to `[-L, L]`. Then the measurable channel is replaced by a regular
one, which is close in `L¹` for a Gaussian input.

## Main results

* `ProbabilityTheory.tendsto_glmSideFreeEntropy_sub_of_measurable`: the formula with a side channel,
  if the number of observations per coordinate is bounded.
* `ProbabilityTheory.tendsto_glmFreeEntropy_sub_of_measurable`: the formula without a side channel.
* `ProbabilityTheory.tendsto_glmFreeEntropy_of_measurable`: the limit if this number converges.
* `ProbabilityTheory.tendsto_glmFreeEntropy_count`: finitely many possible outputs, for example
  logistic regression.
* `ProbabilityTheory.tendsto_glmFreeEntropy_label`: labels without noise, for example the signs of
  the inputs.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Theorem 1. The theorem there has other hypotheses. The design need not be Gaussian and the outputs
  can have Gaussian noise, but the prior has a finite third moment, and the output is continuous in
  the input almost everywhere.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f g : Y → ℝ → ℝ} {K : ℝ}

/-- **The mean distance in `L¹` of the densities of a regular channel for two inputs** is at most a
constant times the distance of the inputs. -/
theorem IsRegularOutputChannel.integral_abs_density_sub_le {C m M : Y → ℝ}
    (hg : IsRegularOutputChannel ν g C m M) (s t : ℝ) :
    ∫ y, |g y s - g y t| ∂ν ≤ (∫ y, C y * M y ∂ν) * |s - t| := by
  rw [← integral_mul_const]
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (hg.integrable_derivBound_mul_upper.mul_const _) (.of_forall fun y => ?_)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := g y) (C := C y * M y)
    (s := univ) (x := t) (y := s) (fun x _ => (hg.hasLogBoundedDerivs y).differentiable x)
    (fun x _ => ((hg.hasLogBoundedDerivs y).abs_deriv_le x).trans
      (mul_le_mul_of_nonneg_left (hg.mem_Icc y x).2 (hg.derivBound_nonneg y))) convex_univ
      (mem_univ _) (mem_univ _)
  exact h

/-- **The mean distance in `L¹` of the densities of a regular channel for two Gaussian inputs** with
the standard deviations `|a|` and `|b|`, which are multiples of the same variable. -/
theorem IsRegularOutputChannel.integral_integral_abs_density_mul_sub_le {C m M : Y → ℝ}
    (hg : IsRegularOutputChannel ν g C m M) (a b : ℝ) :
    ∫ z, ∫ y, |g y (a * z) - g y (b * z)| ∂ν ∂gaussianReal 0 1 ≤
      (∫ y, C y * M y ∂ν) * |a - b| * ∫ z, |z| ∂gaussianReal 0 1 := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    ((memLp_id_gaussianReal 1 |>.integrable le_rfl).abs.const_mul _) (.of_forall fun z => ?_)
  refine (hg.integral_abs_density_sub_le _ _).trans_eq ?_
  beta_reduce
  rw [← sub_mul, abs_mul, mul_assoc]

/-- In the replica-symmetric formula the overlap can be written as a fraction of its maximum. -/
private theorem glmSideRSFreeEntropy_eq_iSup_iInf_fraction (μ : Measure ℝ) (ν : Measure Y)
    (f : Y → ℝ → ℝ) (α γ : ℝ) {ρ : ℝ} (hρ : ∫ x, x ^ 2 ∂μ = ρ) {S : Set ℝ}
    (h : glmSideRSFreeEntropy μ ν f α γ = ⨆ r : S, ⨅ q : Icc 0 (∫ x, x ^ 2 ∂μ),
      (α * outputFreeEntropy ν f (∫ x, x ^ 2 ∂μ) q + scalarChannelFreeEntropy μ (γ + r) -
        1 / 2 * r * q)) :
    glmSideRSFreeEntropy μ ν f α γ = ⨆ r : S, ⨅ t : Icc (0 : ℝ) 1,
      (α * outputFreeEntropy ν f ρ (t * ρ) + scalarChannelFreeEntropy μ (γ + r) -
        1 / 2 * r * (t * ρ)) := by
  have hρ0 : 0 ≤ ρ := hρ ▸ integral_nonneg fun _ => sq_nonneg _
  rw [hρ] at h
  rw [h]
  refine iSup_congr fun r => ?_
  have hs : Function.Surjective fun t : Icc (0 : ℝ) 1 =>
      (⟨t * ρ, mul_nonneg t.property.1 hρ0, mul_le_of_le_one_left hρ0 t.property.2⟩ : Icc 0 ρ) := by
    rintro ⟨q, hq⟩
    rcases hρ0.eq_or_lt with h0 | h0
    · exact ⟨⟨0, le_rfl, zero_le_one⟩, Subtype.ext (by
        have : q = 0 := le_antisymm (hq.2.trans_eq h0.symm) hq.1
        simp [this])⟩
    · exact ⟨⟨q / ρ, div_nonneg hq.1 hρ0, div_le_one_of_le₀ hq.2 hρ0⟩,
        Subtype.ext (div_mul_cancel₀ q h0.ne')⟩
  exact (hs.iInf_comp fun q : Icc 0 ρ =>
    α * outputFreeEntropy ν f ρ q + scalarChannelFreeEntropy μ (γ + r) - 1 / 2 * r * q).symm

/-- **Comparison of two replica-symmetric formulas with the same prior** and the same side channel.
If the free entropies of the two output channels differ by at most `W` for every known fraction `t`
of the variance of the input, then the formulas for `a` observations per coordinate differ by at
most `a * W`. -/
theorem abs_glmSideRSFreeEntropy_sub_le {Y' : Type*} [MeasurableSpace Y'] {ν' : Measure Y'}
    {h : Y' → ℝ → ℝ} (μ : Measure ℝ) {a W : ℝ} (ha : 0 ≤ a) (γ : ℝ)
    (hW : ∀ t ∈ Icc (0 : ℝ) 1, |outputFreeEntropy ν f (∫ x, x ^ 2 ∂μ) (t * ∫ x, x ^ 2 ∂μ) -
      outputFreeEntropy ν' h (∫ x, x ^ 2 ∂μ) (t * ∫ x, x ^ 2 ∂μ)| ≤ W) :
    |glmSideRSFreeEntropy μ ν f a γ - glmSideRSFreeEntropy μ ν' h a γ| ≤ a * W := by
  rw [glmSideRSFreeEntropy_eq_iSup_iInf_fraction μ ν f a γ rfl (glmSideRSFreeEntropy_def μ ν f a γ),
    glmSideRSFreeEntropy_eq_iSup_iInf_fraction μ ν' h a γ rfl (glmSideRSFreeEntropy_def μ ν' h a γ)]
  have : Nonempty (Ici (0 : ℝ)) := ⟨⟨0, le_rfl⟩⟩
  refine abs_iSup_iInf_sub_iSup_iInf_le fun r t => ?_
  rw [sub_sub_sub_cancel_right, add_sub_add_right_eq_sub, ← mul_sub]
  rw [abs_mul, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (hW t t.property) ha

/-- The mean absolute value of the input of one observation is at most the square root of the second
moment of the coordinates of the signal. -/
private theorem integral_integral_abs_sum_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : Ω → ℝ} (hV : MemLp V 2 P) (ι : Type*) [Fintype ι] [Nonempty ι] :
    Integrable (fun p : (ι → ℝ) × (ι → Ω) => (√(Fintype.card ι))⁻¹ * ∑ i, p.1 i * V (p.2 i))
      ((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => P)) ∧
    ∫ u : ι → ℝ, ∫ ω : ι → Ω, |(√(Fintype.card ι))⁻¹ * ∑ i, u i * V (ω i)|
      ∂(Measure.pi fun _ => P) ∂(Measure.pi fun _ => gaussianReal 0 1) ≤
        √(∫ ω, V ω ^ 2 ∂P) := by
  have h1 : Integrable (fun p : (ι → ℝ) × (ι → Ω) => (√(Fintype.card ι))⁻¹ * ∑ i, p.1 i * V (p.2 i))
      ((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => P)) :=
    (integrable_finsetSum _ fun i _ => ((measurePreserving_eval (fun _ : ι => gaussianReal 0 1)
      i).integrable_comp_of_integrable (memLp_id_gaussianReal 1 |>.integrable le_rfl)).mul_prod
        ((measurePreserving_eval (fun _ : ι => P) i).integrable_comp_of_integrable
          (hV.integrable one_le_two))).const_mul _
  have h2 : Integrable (fun ω : ι → Ω => (Fintype.card ι : ℝ)⁻¹ • ∑ i, V (ω i) ^ 2)
      (Measure.pi fun _ => P) := by
    have h : Integrable (fun ω : ι → Ω => ∑ i, V (ω i) ^ 2) (Measure.pi fun _ => P) :=
      integrable_finsetSum _ fun i _ => (measurePreserving_eval (fun _ : ι => P)
        i).integrable_comp_of_integrable hV.integrable_sq
    exact h.smul (Fintype.card ι : ℝ)⁻¹
  have h3 (ω : ι → Ω) : 0 ≤ (Fintype.card ι : ℝ)⁻¹ • ∑ i, V (ω i) ^ 2 :=
    smul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨h1, ?_⟩
  rw [integral_integral_swap (f := fun (u : ι → ℝ) (ω : ι → Ω) =>
    |(√(Fintype.card ι))⁻¹ * ∑ i, u i * V (ω i)|) h1.abs, ←
    integral_inv_card_smul_sum_comp_eval (ι := ι) hV.integrable_sq]
  refine le_trans ?_ (integral_sqrt_le_sqrt_integral_of_integrable h2 (.of_forall h3))
  refine integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    ((memLp_two_sqrt_of_integrable h2 (.of_forall h3)).integrable one_le_two)
    (.of_forall fun ω => ?_)
  -- given the signal, the input is a centered Gaussian variable
  have h4 : ∫ z, |z| ∂gaussianReal 0 1 ≤ 1 := by
    have h : (∫ z, |z| ∂gaussianReal 0 1) ^ 2 ≤ ∫ z, |z| ^ 2 ∂gaussianReal 0 1 :=
      sq_integral_le_integral_sq (memLp_id_gaussianReal (μ := 0) (v := 1) 2).abs.integrable_sq
    have h' := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero aemeasurable_id integral_id_gaussianReal] at h'
    simp only [sq_abs] at h
    exact (sq_le_one_iff₀ (integral_nonneg fun _ => abs_nonneg _)).1 (h.trans_eq h')
  beta_reduce
  rw [integral_comp_sum_mul_pi_gaussianReal (F := fun s => |s|) (by fun_prop)]
  simp only [abs_mul, abs_of_nonneg (sqrt_nonneg _), integral_const_mul, smul_eq_mul]
  exact mul_le_of_le_one_right (sqrt_nonneg _) h4

/-- **The replica-symmetric formula is continuous in the prior**, for a regular output channel with
the densities at most `K`. The numbers `ρ` and `ρ'` are the second moments of the two priors, which
are the laws of `X` and `X'`. -/
private theorem abs_glmSideRSFreeEntropy_map_sub_le [IsFiniteMeasure ν] {C m : ℝ} (hK : 1 ≤ K)
    (hg : IsRegularOutputChannel ν g (fun _ => C) (fun _ => m) fun _ => K) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X X' : Ω → ℝ} (hX : Measurable X)
    (hX' : Measurable X') (h2 : MemLp X 2 P) (h2' : MemLp X' 2 P) {α γ ρ ρ' D : ℝ} (hα : 0 ≤ α)
    (hγ : 0 ≤ γ)
    (hρ : ∫ ω, X ω ^ 2 ∂P = ρ) (hρ' : ∫ ω, X' ω ^ 2 ∂P = ρ') (hle : ρ' ≤ ρ)
    (hD : ∫ ω, (X ω - X' ω) ^ 2 ∂P = D) :
    |glmSideRSFreeEntropy (P.map X) ν g α γ - glmSideRSFreeEntropy (P.map X') ν g α γ| ≤
      α * ((1 + √K * (1 + log K)) * √(ν.real univ) *
        √((∫ _ : Y, C * K ∂ν) * |√ρ - √ρ'| * ∫ z, |z| ∂gaussianReal 0 1)) +
      ((γ + α * ∫ _ : Y, C ^ 2 * K ∂ν) * (√ρ * √D) +
        (α * ∫ _ : Y, C ^ 2 * K ∂ν) * (1 / 2 * (ρ - ρ'))) := by
  have := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable (μ := P)).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff hX'.aemeasurable (μ := P)).2 inferInstance
  have hm {V : Ω → ℝ} (hV : Measurable V) : ∫ x, x ^ 2 ∂P.map V = ∫ ω, V ω ^ 2 ∂P :=
    integral_map hV.aemeasurable (by fun_prop)
  have hi {V : Ω → ℝ} (hV : Measurable V) (h : MemLp V 2 P) :
      Integrable (fun x => x ^ 2) (P.map V) :=
    (integrable_map_measure (by fun_prop) hV.aemeasurable).2 h.integrable_sq
  have hg0 (y : Y) (s : ℝ) : g y s ∈ Icc 0 K := ⟨(hg.density_pos y s).le, (hg.mem_Icc y s).2⟩
  have hρ0 : 0 ≤ ρ' := hρ' ▸ integral_nonneg fun _ => sq_nonneg _
  have hRS {V : Ω → ℝ} (hV : Measurable V) (h : MemLp V 2 P)
      [IsProbabilityMeasure (P.map V)] := hg.glmSideRSFreeEntropy_eq_iSup_Icc (hi hV h) hα hγ
        (R := α * ∫ _ : Y, C ^ 2 * K ∂ν) le_rfl
  rw [glmSideRSFreeEntropy_eq_iSup_iInf_fraction _ ν g α γ ((hm hX).trans hρ) (hRS hX h2),
    glmSideRSFreeEntropy_eq_iSup_iInf_fraction _ ν g α γ ((hm hX').trans hρ') (hRS hX' h2')]
  have hR0 : 0 ≤ α * ∫ _ : Y, C ^ 2 * K ∂ν :=
    mul_nonneg hα (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (zero_le_one.trans hK))
  have : Nonempty (Icc 0 (α * ∫ _ : Y, C ^ 2 * K ∂ν)) := ⟨⟨0, le_rfl, hR0⟩⟩
  refine abs_iSup_iInf_sub_iSup_iInf_le fun r t => ?_
  have h3 := abs_outputFreeEntropy_sub_le_of_density hK hg.measurable_density hg.measurable_density
    hg0 hg0 hg.integral_eq_one hg.integral_eq_one √ρ √ρ' t.property
  rw [sq_sqrt (hρ0.trans hle), sq_sqrt hρ0] at h3
  have h4 := abs_scalarChannelFreeEntropy_map_sub_le hX hX' h2 h2'
    (add_nonneg hγ r.property.1) hρ.le
    (hρ'.trans_le hle) hD.le
  have h5 := hg.integral_integral_abs_density_mul_sub_le √ρ √ρ'
  have hc : 0 ≤ (1 + √K * (1 + log K)) * √(ν.real univ) := by
    have := log_nonneg hK
    positivity
  have h6 := mul_le_mul_of_nonneg_left
    (h3.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h5) hc)) hα
  have h7 : (γ + r) * (√ρ * √D) ≤ (γ + α * ∫ _ : Y, C ^ 2 * K ∂ν) * (√ρ * √D) :=
    mul_le_mul_of_nonneg_right (add_le_add_right r.property.2 γ) (by positivity)
  have h7' : (r : ℝ) * (1 / 2 * (ρ - ρ')) ≤ (α * ∫ _ : Y, C ^ 2 * K ∂ν) * (1 / 2 * (ρ - ρ')) :=
    mul_le_mul_of_nonneg_right r.property.2 (by linarith)
  have h8 : |1 / 2 * (r : ℝ) * (t * ρ) - 1 / 2 * r * (t * ρ')| ≤ r * (1 / 2 * (ρ - ρ')) := by
    have h9 : 1 / 2 * (r : ℝ) * (t * ρ) - 1 / 2 * r * (t * ρ') = t * (r * (1 / 2 * (ρ - ρ'))) := by
      ring
    have h10 : 0 ≤ (r : ℝ) * (1 / 2 * (ρ - ρ')) := mul_nonneg r.property.1 (by linarith)
    rw [h9, abs_of_nonneg (mul_nonneg t.property.1 h10)]
    exact mul_le_of_le_one_left h10 t.property.2
  rw [← abs_of_nonneg hα, ← abs_mul, mul_sub, abs_of_nonneg hα] at h6
  rw [abs_le] at h4 h6 h8 ⊢
  constructor <;> linarith [h4.1, h4.2, h6.1, h6.2, h8.1, h8.2]

/-- **The free entropy of a generalized linear model is continuous in the prior**, for a regular
output channel with the densities at most `K` and a side channel with the signal-to-noise ratio
`γ`. -/
private theorem abs_glmSideFreeEntropy_map_sub_le_of_regular [IsFiniteMeasure ν] {C m : ℝ}
    (hK : 1 ≤ K) (hg : IsRegularOutputChannel ν g (fun _ => C) (fun _ => m) fun _ => K) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X X' : Ω → ℝ} (hX : Measurable X)
    (hX' : Measurable X') (h2 : MemLp X 2 P) (h2' : MemLp X' 2 P) {γ : ℝ} (hγ : 0 ≤ γ)
    (κ ι : Type*) [Fintype κ] [Fintype ι] [Nonempty ι] :
    |glmSideFreeEntropy κ ι (P.map X) ν g (√(Fintype.card ι))⁻¹ 0 √γ 0 -
        glmSideFreeEntropy κ ι (P.map X') ν g (√(Fintype.card ι))⁻¹ 0 √γ 0| ≤
      Fintype.card κ * ((1 + √K * (1 + log K)) * √(ν.real univ) *
        √((∫ _ : Y, C * K ∂ν) * √(∫ ω, (X ω - X' ω) ^ 2 ∂P))) +
      Fintype.card ι * (γ * (√(∫ ω, X ω ^ 2 ∂P + ∫ ω, X' ω ^ 2 ∂P) *
        √(∫ ω, (X ω - X' ω) ^ 2 ∂P))) := by
  have hg0 (y : Y) (s : ℝ) : g y s ∈ Icc 0 K := ⟨(hg.density_pos y s).le, (hg.mem_Icc y s).2⟩
  have hc : 0 ≤ (1 + √K * (1 + log K)) * √(ν.real univ) := by
    have := log_nonneg hK
    positivity
  refine (abs_glmSideFreeEntropy_map_sub_le hK hg.measurable_density hg.measurable_density hg0 hg0
    hg.integral_eq_one hg.integral_eq_one hX hX' h2 h2' _ _).trans ?_
  rw [sq_sqrt hγ]
  refine add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) hc) (Nat.cast_nonneg _)) _
  obtain ⟨h3, h4⟩ := integral_integral_abs_sum_mul_le (h2.sub h2') ι
  have hC : 0 ≤ ∫ _ : Y, C * K ∂ν :=
    integral_nonneg fun y => mul_nonneg (hg.derivBound_nonneg y) (zero_le_one.trans hK)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 hC)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ =>
    integral_nonneg fun _ => abs_nonneg _) (h3.abs.integral_prod_left.const_mul _)
    (h3.abs.prod_right_ae.mono fun u hu => ?_)
  beta_reduce
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    (hu.const_mul _) (.of_forall fun ω => ?_)
  refine (hg.integral_abs_density_sub_le _ _).trans_eq ?_
  simp only [← mul_sub, ← Finset.sum_sub_distrib, Pi.sub_apply]

/-- The comparison of two models, for the free entropies per coordinate. The free entropies `F` and
`F'` differ by at most `W` per observation plus `V` per coordinate, and the number of observations
per coordinate is at most `A + 1`. -/
theorem abs_inv_card_mul_sub_le {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]
    {F F' A W V α : ℝ} (hW : 0 ≤ W) (hα : α ≤ A)
    (h : |F - F'| ≤ Fintype.card κ * W + Fintype.card ι * V)
    (hκ : (Fintype.card κ : ℝ) / Fintype.card ι - α ≤ 1) :
    |(Fintype.card ι : ℝ)⁻¹ * F - (Fintype.card ι : ℝ)⁻¹ * F'| ≤ (A + 1) * W + V := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hn)]
  refine (mul_le_mul_of_nonneg_left h (inv_pos.2 hn).le).trans ?_
  rw [mul_add, inv_mul_cancel_left₀ hn.ne', ← mul_assoc, inv_mul_eq_div]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (by linarith) hW) V

section Limit

variable [IsFiniteMeasure ν] {μ : Measure ℝ} [IsProbabilityMeasure μ] {T : Type*} {l : Filter T}
  {κ ι : T → Type*} [∀ i, Fintype (κ i)] [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)] {A : ℝ}
  {α γ : T → ℝ} {Γ : ℝ}

/-- **The error of a truncation of the prior.** The prior `μ` is replaced by its image under a
function `τ` with `|τ x| ≤ |x|`. Then the difference between the free entropy per coordinate and the
replica-symmetric formula changes by at most `E D ρ'`, where `D` is the mean of `(x - τ x) ^ 2` and
`ρ'` is the second moment of the new prior. This error is small if `D` is small and `ρ'` is close to
the second moment of `μ`. -/
private theorem exists_truncation_error {C m : ℝ} (hK : 1 ≤ K)
    (hg : IsRegularOutputChannel ν g (fun _ => C) (fun _ => m) fun _ => K)
    (h2 : Integrable (fun x => x ^ 2) μ) (hα : ∀ᶠ i in l, α i ∈ Icc 0 A)
    (hγ : ∀ᶠ i in l, γ i ∈ Icc 0 Γ)
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i) - α i) l (𝓝 0)) :
    ∃ E : ℝ × ℝ → ℝ, Continuous E ∧ E (0, ∫ x, x ^ 2 ∂μ) = 0 ∧ ∀ τ : ℝ → ℝ, Measurable τ →
      (∀ x, |τ x| ≤ |x|) → ∀ᶠ i in l,
        dist ((Fintype.card (ι i) : ℝ)⁻¹ * glmSideFreeEntropy (κ i) (ι i) (μ.map τ) ν g
          (√(Fintype.card (ι i)))⁻¹ 0 √(γ i) 0 -
          glmSideRSFreeEntropy (μ.map τ) ν g (α i) (γ i)) ((Fintype.card (ι i) : ℝ)⁻¹ *
            glmSideFreeEntropy (κ i) (ι i) μ ν g
          (√(Fintype.card (ι i)))⁻¹ 0 √(γ i) 0 - glmSideRSFreeEntropy μ ν g (α i) (γ i)) ≤
          E (∫ x, (x - τ x) ^ 2 ∂μ, ∫ x, τ x ^ 2 ∂μ) := by
  have hid : MemLp (fun x : ℝ => x) 2 μ :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 h2
  obtain ⟨c, hc0, hc⟩ : ∃ c, 0 ≤ c ∧ (1 + √K * (1 + log K)) * √(ν.real univ) = c := by
    refine ⟨_, ?_, rfl⟩
    have := log_nonneg hK
    positivity
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, ∫ _ : Y, C * K ∂ν = Λ := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, ∫ _ : Y, C ^ 2 * K ∂ν = S := ⟨_, rfl⟩
  have hS0 : 0 ≤ S :=
    hS ▸ integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (zero_le_one.trans hK)
  obtain ⟨W, hW⟩ : ∃ W, ∫ z, |z| ∂gaussianReal 0 1 = W := ⟨_, rfl⟩
  generalize hρ : ∫ x, x ^ 2 ∂μ = ρ
  refine ⟨fun p => (A + 1) * (c * √(Λ * √p.1)) + Γ * (√(ρ + ρ) * √p.1) +
    (A * (c * √(Λ * |√ρ - √p.2| * W)) + ((Γ + A * S) * (√ρ * √p.1) +
      A * S * (1 / 2 * (ρ - p.2)))), by fun_prop, by simp, fun τ hτ hτx => ?_⟩
  have hτ2 : MemLp τ 2 μ := hid.mono hτ.aestronglyMeasurable (.of_forall hτx)
  have hle : ∫ x, τ x ^ 2 ∂μ ≤ ρ :=
    hρ ▸ integral_mono hτ2.integrable_sq h2 fun x => sq_le_sq.2 (hτx x)
  filter_upwards [hα, hγ, hlim.eventually_le_const one_pos] with i hi hγi hκ
  have h3 := abs_glmSideFreeEntropy_map_sub_le_of_regular hK hg measurable_id' hτ hid hτ2 hγi.1
    (κ i) (ι i)
  have h4 := abs_glmSideRSFreeEntropy_map_sub_le hK hg measurable_id' hτ hid hτ2 hi.1 hγi.1 hρ rfl
    hle rfl
  simp only [Measure.map_id', hc, hΛ, hS, hW, hρ] at h3 h4
  have h5 := abs_inv_card_mul_sub_le (by positivity) hi.2 h3 hκ
  have h6 := mul_le_mul_of_nonneg_right hi.2
    (by positivity : 0 ≤ c * √(Λ * |√ρ - √(∫ x, τ x ^ 2 ∂μ)| * W))
  have h7 : (γ i + α i * S) * (√ρ * √(∫ x, (x - τ x) ^ 2 ∂μ)) ≤
      (Γ + A * S) * (√ρ * √(∫ x, (x - τ x) ^ 2 ∂μ)) :=
    mul_le_mul_of_nonneg_right (add_le_add hγi.2 (mul_le_mul_of_nonneg_right hi.2 hS0))
      (by positivity)
  have h8 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi.2 hS0)
    (by linarith : 0 ≤ 1 / 2 * (ρ - ∫ x, τ x ^ 2 ∂μ))
  have h9 : γ i * (√(ρ + ∫ x, τ x ^ 2 ∂μ) * √(∫ x, (x - τ x) ^ 2 ∂μ)) ≤
      Γ * (√(ρ + ρ) * √(∫ x, (x - τ x) ^ 2 ∂μ)) :=
    mul_le_mul hγi.2 (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (add_le_add_right hle ρ))
      (sqrt_nonneg _)) (by positivity) (hγi.1.trans hγi.2)
  rw [dist_comm, dist_eq, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (h5.trans (add_le_add_right h9 _))
    (h4.trans (add_le_add h6 (add_le_add h7 h8))))

/-- **The replica-symmetric formula for a prior with a finite second moment**, and for a regular
output channel with constant bounds. The prior is replaced by its truncation to `[-L, L]`, and then
`L` tends to infinity. -/
private theorem tendsto_glmSideFreeEntropy_sub_of_const_bounds {C m : ℝ} (hK : 1 ≤ K)
    (hg : IsRegularOutputChannel ν g (fun _ => C) (fun _ => m) fun _ => K)
    (h2 : Integrable (fun x => x ^ 2) μ) (hα : ∀ᶠ i in l, α i ∈ Icc 0 A)
    (hγ : ∀ᶠ i in l, γ i ∈ Icc 0 Γ)
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i) - α i) l (𝓝 0))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ * glmSideFreeEntropy (κ i) (ι i) μ ν g
          (√(Fintype.card (ι i)))⁻¹ 0 √(γ i) 0 -
      glmSideRSFreeEntropy μ ν g (α i) (γ i)) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  obtain ⟨E, hE, hE0, herr⟩ := exists_truncation_error hK hg h2 hα hγ hlim
  have h3 : Tendsto (fun L : ℝ => E (∫ x, (x - max (-L) (min L x)) ^ 2 ∂μ,
      ∫ x, max (-L) (min L x) ^ 2 ∂μ)) atTop (𝓝 0) := by
    have h4 := (tendstoWithGrowth_map_truncation h2).tendsto_integral (f := fun x => x ^ 2)
      (by fun_prop) (C := 1) fun x => by
        rw [abs_of_nonneg (sq_nonneg x)]
        linarith
    have h5 (L : ℝ) : ∫ x, x ^ 2 ∂μ.map (fun t => max (-L) (min L t)) =
        ∫ x, max (-L) (min L x) ^ 2 ∂μ := integral_map (by fun_prop) (by fun_prop)
    simp only [h5] at h4
    exact hE0 ▸ (hE.tendsto _).comp ((tendsto_integral_sq_sub_truncation h2).prodMk_nhds h4)
  have h6 := tendsto_dist_of_tendsto_dist_of_forall_dist_le (p := (atTop : Filter ℝ)) (l := l)
    (b := fun _ => (0 : ℝ)) (b₀ := 0)
    (a := fun L i => (Fintype.card (ι i) : ℝ)⁻¹ *
      glmSideFreeEntropy (κ i) (ι i) (μ.map fun t => max (-L) (min L t)) ν g
          (√(Fintype.card (ι i)))⁻¹ 0 √(γ i) 0 -
        glmSideRSFreeEntropy (μ.map fun t => max (-L) (min L t)) ν g (α i) (γ i))
    (a₀ := fun i => (Fintype.card (ι i) : ℝ)⁻¹ * glmSideFreeEntropy (κ i) (ι i) μ ν g
          (√(Fintype.card (ι i)))⁻¹ 0 √(γ i) 0 -
      glmSideRSFreeEntropy μ ν g (α i) (γ i)) ?_ ?_ tendsto_const_nhds
  · exact tendsto_iff_dist_tendsto_zero.2 h6
  · filter_upwards [eventually_ge_atTop 0] with L hL
    have hm : Measurable fun t : ℝ => max (-L) (min L t) := by fun_prop
    have := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable (μ := μ)).2 inferInstance
    refine tendsto_iff_dist_tendsto_zero.1 (hg.tendsto_glmSideFreeEntropy_sub (B := L) ?_ hα hγ hlim
      hcard)
    refine (ae_map_iff hm.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))).2
      (.of_forall fun x => ?_)
    exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · intro ε hε
    filter_upwards [h3.eventually_le_const hε, eventually_ge_atTop 0] with L hL hL0
    have hm : Measurable fun t : ℝ => max (-L) (min L t) := by fun_prop
    filter_upwards [herr _ hm fun x => TauCeti.abs_max_min_le_abs hL0 x] with i hi
    exact hi.trans hL

/-- **The error of a change of the output channel.** Let the densities `f, g ≤ K` of two output
channels have the mean distance `η > 0` in `L¹`, for a Gaussian input whose variance is the second
moment of the prior. Then the difference between the free entropy per coordinate and the
replica-symmetric formula changes at most by a constant times `√(2 η)`, if the number of coordinates
is large. -/
private theorem eventually_dist_glmSideFreeEntropy_sub_le (hK : 1 ≤ K)
    (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g))
    (hf : ∀ y s, f y s ∈ Icc 0 K) (hg : ∀ y s, g y s ∈ Icc 0 K) (hf1 : ∀ s, ∫ y, f y s ∂ν = 1)
    (hg1 : ∀ s, ∫ y, g y s ∂ν = 1) (h2 : Integrable (fun x => x ^ 2) μ)
    (hα : ∀ᶠ i in l, α i ∈ Icc 0 A)
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i) - α i) l (𝓝 0))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) {η : ℝ} (hη : 0 < η)
    (hfg : ∫ z, ∫ y, |f y (√(∫ x, x ^ 2 ∂μ) * z) - g y (√(∫ x, x ^ 2 ∂μ) * z)| ∂ν
      ∂gaussianReal 0 1 ≤ η) : ∀ᶠ i in l,
      dist ((Fintype.card (ι i) : ℝ)⁻¹ * glmSideFreeEntropy (κ i) (ι i) μ ν g
          (√(Fintype.card (ι i)))⁻¹ 0 √(γ i) 0 -
        glmSideRSFreeEntropy μ ν g (α i) (γ i)) ((Fintype.card (ι i) : ℝ)⁻¹ *
          glmSideFreeEntropy (κ i) (ι i) μ ν f
          (√(Fintype.card (ι i)))⁻¹ 0 √(γ i) 0 - glmSideRSFreeEntropy μ ν f (α i) (γ i)) ≤
        (2 * A + 1) * ((1 + √K * (1 + log K)) * √(ν.real univ) * √(2 * η)) := by
  have hc : 0 ≤ (1 + √K * (1 + log K)) * √(ν.real univ) := by
    have := log_nonneg hK
    positivity
  have hm : Measurable fun s => ∫ y, |f y s - g y s| ∂ν :=
    (continuous_abs.measurable.comp ((hfm.comp measurable_swap).sub
      (hgm.comp measurable_swap))).integral_prod_right'
  have h3 := tendsto_integral_comp_sum_mul_gaussianReal (ι := ι) h2 hm (K := K * ν.real univ)
    (fun s => by
      rw [← norm_eq_abs]
      exact norm_integral_le_of_norm_le_const (.of_forall fun y => (abs_abs _).trans_le
        (abs_sub_le_of_nonneg_of_le (hf _ _).1 (hf _ _).2 (hg _ _).1 (hg _ _).2))) hcard
  have hρ : 0 ≤ ∫ x, x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h4 {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
      |glmSideRSFreeEntropy μ ν f a x - glmSideRSFreeEntropy μ ν g a x| ≤
        a * ((1 + √K * (1 + log K)) * √(ν.real univ) * √(2 * η)) := by
    refine abs_glmSideRSFreeEntropy_sub_le μ ha x fun t ht => ?_
    have h5 := abs_outputFreeEntropy_sub_le_of_density hK hfm hgm hf hg hf1 hg1
      √(∫ x, x ^ 2 ∂μ) √(∫ x, x ^ 2 ∂μ) ht
    rw [sq_sqrt hρ] at h5
    exact h5.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hfg.trans (by linarith))) hc)
  filter_upwards [hα, hlim.eventually_le_const one_pos,
    h3.eventually_le_const (hfg.trans_lt (by linarith : η < 2 * η))] with i hi hκ h5
  have hA : 0 ≤ A := hi.1.trans hi.2
  have hid : MemLp (fun x : ℝ => x) 2 μ :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 h2
  have h6 := abs_glmSideFreeEntropy_map_sub_le (κ := κ i) (ι := ι i) hK hfm hgm hf hg hf1 hg1
    (P := μ) measurable_id' measurable_id' hid hid (√(Fintype.card (ι i)))⁻¹ √(γ i)
  simp only [Measure.map_id', sub_self, zero_pow two_ne_zero, integral_zero, sqrt_zero,
    mul_zero] at h6
  have h7 := abs_inv_card_mul_sub_le (V := 0)
    (W := (1 + √K * (1 + log K)) * √(ν.real univ) * √(2 * η)) (by positivity) hi.2
    (by simpa only [mul_zero, add_zero] using h6.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h5) hc)
        (Nat.cast_nonneg _)) _)) hκ
  rw [add_zero] at h7
  have h8 := (h4 hi.1 (γ i)).trans (mul_le_mul_of_nonneg_right hi.2 (by positivity))
  rw [dist_comm, dist_eq, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add h7 h8).trans_eq (by ring))

/-- **The replica-symmetric formula for generalized linear models with a measurable output
channel.** Let `ν` be a finite measure, and let `f · s` be probability densities with respect to
`ν`, which are jointly measurable and at most `K`. Let the second moment of the prior `μ` be finite.
If the number of coordinates of the signal tends to infinity and the number of observations per
coordinate minus `α i ∈ [0, A]` tends to zero, then the difference between the free entropy per
coordinate and the replica-symmetric formula for `α i` and `γ i` tends to zero. Here `γ i ∈ [0, Γ]`
is the signal-to-noise ratio of a Gaussian side channel for every coordinate of the signal.

The density need not be continuous in the input, it may be zero, and the prior may be unbounded.
For example, the observations can be the signs of the inputs. -/
theorem tendsto_glmSideFreeEntropy_sub_of_measurable (hfm : Measurable (Function.uncurry f))
    (hf : ∀ y s, f y s ∈ Icc 0 K) (hf1 : ∀ s, ∫ y, f y s ∂ν = 1)
    (h2 : Integrable (fun x => x ^ 2) μ) (hα : ∀ᶠ i in l, α i ∈ Icc 0 A)
    (hγ : ∀ᶠ i in l, γ i ∈ Icc 0 Γ)
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i) - α i) l (𝓝 0))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ * glmSideFreeEntropy (κ i) (ι i) μ ν f
          (√(Fintype.card (ι i)))⁻¹ 0 √(γ i) 0 -
      glmSideRSFreeEntropy μ ν f (α i) (γ i)) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hA : 0 ≤ A := hα.exists.elim fun i hi => hi.1.trans hi.2
  have hfK (y : Y) (s : ℝ) : f y s ∈ Icc 0 (max K 1) :=
    ⟨(hf y s).1, (hf y s).2.trans (le_max_left _ _)⟩
  choose! g C m hg hfg using fun (η : ℝ) (hη : 0 < η) =>
    exists_isRegularOutputChannel_integral_abs_sub_le hfm hfK hf1 √(∫ x, x ^ 2 ∂μ) hη
  have h3 := tendsto_dist_of_tendsto_dist_of_forall_dist_le (p := 𝓝[>] (0 : ℝ)) (l := l)
    (b := fun _ => (0 : ℝ)) (b₀ := 0)
    (a := fun η i => (Fintype.card (ι i) : ℝ)⁻¹ * glmSideFreeEntropy (κ i) (ι i) μ ν (g η)
          (√(Fintype.card (ι i)))⁻¹ 0 √(γ i) 0 -
      glmSideRSFreeEntropy μ ν (g η) (α i) (γ i))
    (a₀ := fun i => (Fintype.card (ι i) : ℝ)⁻¹ * glmSideFreeEntropy (κ i) (ι i) μ ν f
          (√(Fintype.card (ι i)))⁻¹ 0 √(γ i) 0 -
      glmSideRSFreeEntropy μ ν f (α i) (γ i)) ?_ ?_ tendsto_const_nhds
  · exact tendsto_iff_dist_tendsto_zero.2 h3
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact tendsto_iff_dist_tendsto_zero.1
      (tendsto_glmSideFreeEntropy_sub_of_const_bounds (le_max_right K 1) (hg η hη) h2 hα hγ hlim
        hcard)
  · intro ε hε
    have h4 : Tendsto (fun η => (2 * A + 1) * ((1 + √(max K 1) * (1 + log (max K 1))) *
        √(ν.real univ) * √(2 * η))) (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous fun η => (2 * A + 1) * ((1 + √(max K 1) * (1 + log (max K 1))) *
        √(ν.real univ) * √(2 * η)) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [h4.eventually_le_const hε, self_mem_nhdsWithin] with η h5 hη
    exact (eventually_dist_glmSideFreeEntropy_sub_le (le_max_right K 1) hfm
      (hg η hη).measurable_density hfK (fun y s => ⟨((hg η hη).density_pos y s).le,
        ((hg η hη).mem_Icc y s).2⟩) hf1
      (hg η hη).integral_eq_one h2 hα hlim hcard hη (hfg η hη)).mono fun i hi => hi.trans h5

/-- **The replica-symmetric formula without a side channel**, for a measurable output channel and a
prior with a finite second moment. This is the case `γ i = 0` of
`ProbabilityTheory.tendsto_glmSideFreeEntropy_sub_of_measurable`. -/
theorem tendsto_glmFreeEntropy_sub_of_measurable (hfm : Measurable (Function.uncurry f))
    (hf : ∀ y s, f y s ∈ Icc 0 K) (hf1 : ∀ s, ∫ y, f y s ∂ν = 1)
    (h2 : Integrable (fun x => x ^ 2) μ) (hα : ∀ᶠ i in l, α i ∈ Icc 0 A)
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i) - α i) l (𝓝 0))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ * glmFreeEntropy (κ i) (ι i) μ ν f -
      glmRSFreeEntropy μ ν f (α i)) l (𝓝 0) := by
  simpa only [sqrt_zero, glmSideFreeEntropy_inv_sqrt_card_of_le hfm hf hf1 h2,
    glmSideRSFreeEntropy_zero] using tendsto_glmSideFreeEntropy_sub_of_measurable (Γ := 0)
      (γ := fun _ => 0) hfm hf hf1 h2 hα (.of_forall fun _ => ⟨le_rfl, le_rfl⟩) hlim hcard

/-- **The limit of the free entropy with a side channel**, for a measurable output channel and a
prior with a finite second moment, if the number of observations per coordinate of the signal tends
to `a`. The signal-to-noise ratio of the side channel is `x ≥ 0`. -/
theorem tendsto_glmSideFreeEntropy_of_measurable (hfm : Measurable (Function.uncurry f))
    (hf : ∀ y s, f y s ∈ Icc 0 K) (hf1 : ∀ s, ∫ y, f y s ∂ν = 1)
    (h2 : Integrable (fun x => x ^ 2) μ) {a x : ℝ} (hx : 0 ≤ x)
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 a))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ * glmSideFreeEntropy (κ i) (ι i) μ ν f
      (√(Fintype.card (ι i)))⁻¹ 0 √x 0) l (𝓝 (glmSideRSFreeEntropy μ ν f a x)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have ha : 0 ≤ a := ge_of_tendsto' hlim fun i => by positivity
  refine tendsto_sub_nhds_zero_iff.1 (tendsto_glmSideFreeEntropy_sub_of_measurable (A := a)
    (Γ := x) hfm hf hf1 h2 (.of_forall fun _ => ⟨ha, le_rfl⟩) (.of_forall fun _ => ⟨hx, le_rfl⟩)
      ?_ hcard)
  simpa using hlim.sub_const a

/-- **The limit of the free entropy of a generalized linear model with a measurable output
channel**, if the number of observations per coordinate of the signal tends to `a`. The hypotheses
are those of `ProbabilityTheory.tendsto_glmFreeEntropy_sub_of_measurable`. -/
theorem tendsto_glmFreeEntropy_of_measurable (hfm : Measurable (Function.uncurry f))
    (hf : ∀ y s, f y s ∈ Icc 0 K) (hf1 : ∀ s, ∫ y, f y s ∂ν = 1)
    (h2 : Integrable (fun x => x ^ 2) μ) {a : ℝ}
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 a))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ * glmFreeEntropy (κ i) (ι i) μ ν f) l
      (𝓝 (glmRSFreeEntropy μ ν f a)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have ha : 0 ≤ a := ge_of_tendsto' hlim fun i => by positivity
  have h := tendsto_glmFreeEntropy_sub_of_measurable (A := a) (α := fun _ => a) hfm hf hf1 h2
    (.of_forall fun _ => ⟨ha, le_rfl⟩) (by simpa using hlim.sub_const a) hcard
  simpa using h.add_const (glmRSFreeEntropy μ ν f a)

/-- **The limit of the free entropy for finitely many possible outputs.** Let `p y s` be the
probability of the output `y` for the input `s`, which is measurable in `s`. Then the
replica-symmetric formula holds for every prior with a finite second moment. Logistic regression is
the case of two outputs with the probabilities `(1 + exp (-s))⁻¹` and `(1 + exp s)⁻¹`. -/
theorem tendsto_glmFreeEntropy_count [Fintype Y] [MeasurableSingletonClass Y] {p : Y → ℝ → ℝ}
    (hpm : ∀ y, Measurable (p y)) (hp : ∀ y s, 0 ≤ p y s) (hp1 : ∀ s, ∑ y, p y s = 1)
    (h2 : Integrable (fun x => x ^ 2) μ) {a : ℝ}
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 a))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ * glmFreeEntropy (κ i) (ι i) μ .count p) l
      (𝓝 (glmRSFreeEntropy μ .count p a)) :=
  tendsto_glmFreeEntropy_of_measurable (K := 1) (measurable_from_prod_countable_right hpm)
    (fun y s => ⟨hp y s, hp1 s ▸ Finset.single_le_sum (fun y _ => hp y s) (Finset.mem_univ y)⟩)
    (fun s => by rw [integral_count, hp1]) h2 hlim hcard

/-- **The limit of the free entropy for labels without noise.** The observations are the values
`φ s` of a measurable function with finitely many values. An example is the perceptron with a
teacher, where `φ s` is the sign of `s`. -/
theorem tendsto_glmFreeEntropy_label [Finite Y] [MeasurableSingletonClass Y] [DecidableEq Y]
    {φ : ℝ → Y} (hφ : Measurable φ) (h2 : Integrable (fun x => x ^ 2) μ) {a : ℝ}
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 a))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ *
      glmFreeEntropy (κ i) (ι i) μ .count fun y s => if φ s = y then 1 else 0) l
        (𝓝 (glmRSFreeEntropy μ .count (fun y s => if φ s = y then 1 else 0) a)) := by
  have := Fintype.ofFinite Y
  exact tendsto_glmFreeEntropy_count
    (fun y => .ite (hφ (measurableSet_singleton y)) measurable_const measurable_const)
    (fun y s => by split_ifs <;> simp) (fun s => by simp) h2 hlim hcard

end Limit

end ProbabilityTheory
