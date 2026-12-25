/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Integral.Scheffe

/-!
# Composition with convergent maps is continuous in the mean

Let `X i` converge to `X` almost everywhere, and let the laws of `X i` converge to the law of `X`
when they are tested against bounded measurable functions. Then `g (X i)` converges to `g X` in the
mean for every bounded measurable function `g`. No continuity of `g` is needed. This applies to the
variables `a i + b i x`, where `x` is a standard Gaussian variable and `b i` has a limit that is not
zero.

## Main results

* `MeasureTheory.tendsto_integral_norm_comp_sub_of_tendsto_ae`: the general statement.
* `ProbabilityTheory.tendsto_integral_comp_add_mul_gaussianReal`: the mean of a bounded measurable
  function of `a + b x` is continuous in `(a, b)` for `b ≠ 0`.
* `ProbabilityTheory.tendsto_integral_abs_comp_add_mul_sub_gaussianReal`: the convergence in the
  mean.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal BoundedContinuousFunction

namespace MeasureTheory

/-- **A measurable function of converging random variables.** Let `X i → X₀` almost surely, and let
the means of every bounded measurable function of `X i` converge to its mean at `X₀`. Then
`g (X i) → g (X₀)` in the mean for every bounded measurable function `g`, although `g` need not be
continuous. -/
theorem tendsto_integral_norm_comp_sub_of_tendsto_ae {Ω 𝒳 E ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [TopologicalSpace 𝒳] [NormalSpace 𝒳] [MeasurableSpace 𝒳]
    [BorelSpace 𝒳] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopologyEither 𝒳 E] {l : Filter ι} [l.IsCountablyGenerated] {X : ι → Ω → 𝒳}
    {X₀ : Ω → 𝒳} (hX : ∀ i, AEMeasurable (X i) μ)
    (hX₀ : AEMeasurable X₀ μ) [(μ.map X₀).WeaklyRegular]
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun i => X i ω) l (𝓝 (X₀ ω)))
    (hlaw : ∀ (ψ : 𝒳 → ℝ) (K : ℝ), Measurable ψ → (∀ x, |ψ x| ≤ K) →
      Tendsto (fun i => ∫ ω, ψ (X i ω) ∂μ) l (𝓝 (∫ ω, ψ (X₀ ω) ∂μ)))
    {g : 𝒳 → E} (hg : StronglyMeasurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    Tendsto (fun i => ∫ ω, ‖g (X i ω) - g (X₀ ω)‖ ∂μ) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have : IsFiniteMeasure (μ.map X₀) := inferInstance
  obtain ⟨u, hu, -⟩ := (Integrable.of_bound (μ := μ.map X₀) hg.aestronglyMeasurable C
    (ae_of_all _ hC)).exists_boundedContinuous_integral_sub_le (by positivity : 0 < ε / 4)
  have hψ : StronglyMeasurable fun x => ‖g x - u x‖ :=
    (hg.sub u.continuous.stronglyMeasurable).norm
  have hψK x : |‖g x - u x‖| ≤ C + ‖u‖ := by
    rw [abs_norm]; exact (norm_sub_le _ _).trans (add_le_add (hC x) (u.norm_coe_le_norm x))
  rw [integral_map hX₀ hψ.aestronglyMeasurable] at hu
  have hI {Y : Ω → 𝒳} (hY : AEMeasurable Y μ) : Integrable (fun ω => ‖g (Y ω) - u (Y ω)‖) μ :=
    .of_bound (hψ.aestronglyMeasurable.comp_aemeasurable hY) (C + ‖u‖) (ae_of_all _ fun ω => hψK _)
  have hum {Y : Ω → 𝒳} (hY : AEMeasurable Y μ) : AEStronglyMeasurable (fun ω => u (Y ω)) μ :=
    u.continuous.stronglyMeasurable.aestronglyMeasurable.comp_aemeasurable hY
  have huI i : Integrable (fun ω => ‖u (X i ω) - u (X₀ ω)‖) μ :=
    .of_bound ((hum (hX i)).sub (hum hX₀)).norm (‖u‖ + ‖u‖) (ae_of_all _ fun ω => by
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (u.norm_coe_le_norm _) (u.norm_coe_le_norm _)))
  -- the continuous function `u`
  have hu' : Tendsto (fun i => ∫ ω, ‖u (X i ω) - u (X₀ ω)‖ ∂μ) l (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (fun _ => ‖u‖ + ‖u‖)
      (F := fun i ω => ‖u (X i ω) - u (X₀ ω)‖) (f := fun _ => 0) (μ := μ) (l := l)
      (.of_forall fun i => (huI i).aestronglyMeasurable)
      (.of_forall fun i => ae_of_all _ fun ω => by
        rw [norm_norm]
        exact (norm_sub_le _ _).trans (add_le_add (u.norm_coe_le_norm _) (u.norm_coe_le_norm _)))
      (integrable_const _) (hlim.mono fun ω hω => by
        simpa using (((u.continuous.tendsto _).comp hω).sub_const (u (X₀ ω))).norm)
    simpa using h
  filter_upwards [hu'.eventually_lt_const (by positivity : 0 < ε / 4),
    (hlaw _ _ hψ.measurable hψK).eventually_lt_const (hu.trans_lt (by linarith : ε / 4 < ε / 3))]
    with i h1 h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  calc ∫ ω, ‖g (X i ω) - g (X₀ ω)‖ ∂μ
      ≤ ∫ ω, (‖g (X i ω) - u (X i ω)‖ + ‖u (X i ω) - u (X₀ ω)‖ + ‖g (X₀ ω) - u (X₀ ω)‖) ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (((hI (hX i)).add (huI i)).add (hI hX₀)) (ae_of_all _ fun ω => ?_)
        have h3 := norm_sub_le_norm_sub_add_norm_sub (g (X i ω)) (u (X i ω)) (g (X₀ ω))
        have h4 := norm_sub_le_norm_sub_add_norm_sub (u (X i ω)) (u (X₀ ω)) (g (X₀ ω))
        rw [norm_sub_rev (u (X₀ ω))] at h4
        exact h3.trans (by linarith)
    _ < ε := by
        have h3 : Integrable (fun ω => ‖g (X i ω) - u (X i ω)‖ + ‖u (X i ω) - u (X₀ ω)‖) μ :=
          (hI (hX i)).add (huI i)
        rw [integral_add h3 (hI hX₀), integral_add (hI (hX i)) (huI i)]
        linarith

end MeasureTheory

namespace ProbabilityTheory

/-- The mean of a bounded measurable function of `a + b x`, for a standard Gaussian variable `x`, is
continuous in `(a, b)` for `b ≠ 0`. -/
theorem tendsto_integral_comp_add_mul_gaussianReal {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {a b : ι → ℝ} {a₀ b₀ : ℝ} (ha : Tendsto a l (𝓝 a₀))
    (hb : Tendsto b l (𝓝 b₀)) (hb₀ : b₀ ≠ 0) {ψ : ℝ → ℝ} (hψ : Measurable ψ) {K : ℝ}
    (hK : ∀ x, |ψ x| ≤ K) :
    Tendsto (fun i => ∫ x, ψ (a i + b i * x) ∂gaussianReal 0 1) l
      (𝓝 (∫ x, ψ (a₀ + b₀ * x) ∂gaussianReal 0 1)) := by
  have hval (c d : ℝ) (hd : d ≠ 0) : ∫ x, ψ (c + d * x) ∂gaussianReal 0 1 =
      ∫ y, gaussianPDFReal c (d ^ 2).toNNReal y * ψ y := by
    have hm : (gaussianReal 0 1).map (fun x => c + d * x) =
        gaussianReal c (d ^ 2).toNNReal := by
      have hcomp : (fun x => c + d * x) = (fun x => c + x) ∘ fun x => d * x := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
        gaussianReal_map_const_add]
      simp [Real.toNNReal_of_nonneg (sq_nonneg d)]
    rw [← integral_map (φ := fun x => c + d * x) (f := ψ) (by fun_prop) hψ.aestronglyMeasurable,
      hm, integral_gaussianReal_eq_integral_smul (by simpa using hd)]
    rfl
  have hne := hb.eventually_ne hb₀
  have hpdf : Tendsto (fun i => ∫ y, ‖gaussianPDFReal (a i) (b i ^ 2).toNNReal y -
      gaussianPDFReal a₀ (b₀ ^ 2).toNNReal y‖) l (𝓝 0) := by
    refine tendsto_integral_norm_sub_of_tendsto_integral
      (fun i => integrable_gaussianPDFReal _ _) (integrable_gaussianPDFReal _ _)
      (fun i => ae_of_all _ fun y => gaussianPDFReal_nonneg _ _ y) (ae_of_all _ fun y => ?_) ?_
    · simp only [gaussianPDFReal, Real.coe_toNNReal _ (sq_nonneg _)]
      have h2 : (2 * b₀ ^ 2) ≠ 0 := by positivity
      have h3 : √(2 * Real.pi * b₀ ^ 2) ≠ 0 := by positivity
      exact (((hb.pow 2).const_mul _).sqrt.inv₀ h3).mul (Real.continuous_exp.tendsto _ |>.comp
        ((((tendsto_const_nhds.sub ha).pow 2).neg).div ((hb.pow 2).const_mul 2) h2))
    · have h1 (c d : ℝ) (hd : d ≠ 0) : ∫ y, gaussianPDFReal c (d ^ 2).toNNReal y = 1 :=
        integral_gaussianPDFReal_eq_one _ (by simpa using hd)
      rw [h1 _ _ hb₀]
      exact tendsto_const_nhds.congr' (hne.mono fun i hi => (h1 _ _ hi).symm)
  have hint c v : Integrable fun y => gaussianPDFReal c v y * ψ y :=
    (integrable_gaussianPDFReal c v).mul_bdd (c := K) hψ.aestronglyMeasurable
      (ae_of_all _ fun x => hK x)
  rw [hval _ _ hb₀, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hne.mono fun i hi => ?_)
    (by simpa using hpdf.mul_const K)
  rw [hval _ _ hi, ← integral_sub (hint _ _) (hint _ _), ← integral_mul_const]
  refine norm_integral_le_of_norm_le (((integrable_gaussianPDFReal _ _).sub
    (integrable_gaussianPDFReal _ _)).norm.mul_const K) (ae_of_all _ fun y => ?_)
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hK y) (norm_nonneg _)

/-- For a bounded measurable function `g` and a standard Gaussian variable `x`, the function
`g (a + b x)` is continuous in `(a, b)`, `b ≠ 0`, for the convergence in the mean. -/
theorem tendsto_integral_abs_comp_add_mul_sub_gaussianReal {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {a b : ι → ℝ} {a₀ b₀ : ℝ} (ha : Tendsto a l (𝓝 a₀))
    (hb : Tendsto b l (𝓝 b₀)) (hb₀ : b₀ ≠ 0) {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) :
    Tendsto (fun i => ∫ x, |g (a i + b i * x) - g (a₀ + b₀ * x)| ∂gaussianReal 0 1) l (𝓝 0) :=
  tendsto_integral_norm_comp_sub_of_tendsto_ae (fun i => by fun_prop) (by fun_prop)
    (ae_of_all _ fun x => ha.add (hb.mul_const x))
    (fun ψ K hψ hK => tendsto_integral_comp_add_mul_gaussianReal ha hb hb₀ hψ hK)
    hg.stronglyMeasurable hC

end ProbabilityTheory
