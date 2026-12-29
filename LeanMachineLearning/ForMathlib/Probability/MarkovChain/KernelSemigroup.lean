/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Kernel.LpOperator
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.Separation.Regular
public import TauCeti.Analysis.Semigroups.Generator.Basic
import LeanMachineLearning.ForMathlib.Probability.MarkovChain.SemigroupVariance
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import TauCeti.Analysis.Normed.Operator.Dense.Basic
import TauCeti.Analysis.Semigroups.Generator.Symmetric
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import Mathlib.Tactic.Positivity.Finset

/-!
# The semigroup of a Markov process on `L^p`

Let `κ t`, `t ≥ 0`, be Markov kernels with `κ (s + t) = κ t ∘ₖ κ s`, and let `μ` be a finite measure
that is invariant under all of them. If `∫ g dκ t (x) → g x` as `t → 0` for every bounded continuous
function `g` and almost every `x`, then the operators `f ↦ (x ↦ ∫ f dκ t (x))` are a strongly
continuous contraction semigroup on `L^p(μ)` for `1 ≤ p < ∞`. The hypothesis holds if the paths of
the process are right-continuous.

For a probability measure `μ` and `p = 2`, exponential decay of the variance is equivalent to the
Poincaré inequality for the generator of this semigroup.

## Main definitions

* `ProbabilityTheory.Kernel.lpSemigroup`: the semigroup.

## Main results

* `ProbabilityTheory.Kernel.toLp_mem_graph_generator_lpSemigroup`: a criterion for a function to be
  in the domain of the generator.
* `ProbabilityTheory.Kernel.variance_integral_le_exp_iff`: the Poincaré inequality is equivalent to
  exponential decay of the variance.
* `ProbabilityTheory.Kernel.isFormalAdjoint_generator_lpSemigroup`: the generator is symmetric if
  the kernels are reversible.
* `ProbabilityTheory.Kernel.exists_integral_neg_two_mul_inner_eq_variance`: the variance as an
  integral of the Dirichlet form.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Lemma 2.7,
  Theorem 2.18, `1 ⇔ 2`, and Corollary 2.30.
-/

public section

open MeasureTheory Filter TauCeti.Semigroups
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory.Kernel

variable {α E : Type*} [MeasurableSpace α] [TopologicalSpace α] [NormalSpace α] [BorelSpace α]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopologyEither α E]
  {κ : ℝ≥0 → Kernel α α} [∀ t, IsMarkovKernel (κ t)] {μ : Measure α} [IsFiniteMeasure μ]
  [μ.WeaklyRegular] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The operators of the kernels converge to the identity as `t → 0`. -/
private lemma tendsto_lpOperator (hp : p ≠ ∞) (hinv : ∀ t, (κ t).Invariant μ)
    (hcont : ∀ g : α →ᵇ E, ∀ᵐ x ∂μ, Tendsto (fun t => ∫ y, g y ∂κ t x) (𝓝 0) (𝓝 (g x)))
    (f : Lp E p μ) : Tendsto (fun t => lpOperator (hinv t).def f) (𝓝 0) (𝓝 f) := by
  refine ContinuousLinearMap.tendsto_apply_of_dense (g := .id ℝ (Lp E p μ)) (C := 1)
    (BoundedContinuousFunction.toLp_denseRange E μ ℝ hp)
    (.of_forall fun t => norm_lpOperator_le_one (hinv t).def) ?_ f
  rintro _ ⟨g, rfl⟩
  have hmem : MemLp g p μ := g.memLp_top.mono_exponent le_top
  have hLp : BoundedContinuousFunction.toLp p μ ℝ g = hmem.toLp g :=
    Lp.ext ((BoundedContinuousFunction.coeFn_toLp p μ ℝ g).trans hmem.coeFn_toLp.symm)
  simp only [ContinuousLinearMap.id_apply, hLp, lpOperator_toLp]
  rw [tendsto_iff_edist_tendsto_0]
  simp only [Lp.edist_toLp_toLp]
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto_of_eNorm_le hp
    (.of_forall fun t =>
      (memLp_integral_of_comp_eq (hinv t).def Fact.out hmem).aestronglyMeasurable)
    (M := fun _ => ‖g‖ₑ) (memLp_const_eNorm eNorm_ne_top) (.of_forall fun t => ?_) (hcont g)
  refine .of_forall fun x => ?_
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (g.norm_integral_le_norm (κ t x))

/-- **The semigroup of a Markov process on `L^p(μ)`**, `1 ≤ p < ∞`, for a finite invariant measure
`μ`: the operator at time `t` is `f ↦ (x ↦ ∫ f dκ t (x))`. -/
noncomputable def lpSemigroup (hp : p ≠ ∞) (hinv : ∀ t, (κ t).Invariant μ)
    (hadd : ∀ s t, κ (s + t) = κ t ∘ₖ κ s)
    (hcont : ∀ g : α →ᵇ E, ∀ᵐ x ∂μ, Tendsto (fun t => ∫ y, g y ∂κ t x) (𝓝 0) (𝓝 (g x))) :
    StronglyContinuousSemigroup (Lp E p μ) where
  toFun t := lpOperator (hinv t).def
  map_zero' := ContinuousLinearMap.ext fun f =>
    tendsto_nhds_unique (tendsto_pure_nhds (fun t => lpOperator (hinv t).def f) 0)
      ((tendsto_lpOperator hp hinv hcont f).mono_left (pure_le_nhds 0))
  map_add' s t := by
    have h := (hinv (s + t)).def
    simp only [hadd] at h ⊢
    exact lpOperator_comp (hinv s).def (hinv t).def h
  continuousAt_zero' f := by
    exact continuousAt_of_tendsto_nhds (tendsto_lpOperator hp hinv hcont f)

section

variable (hp : p ≠ ∞) (hinv : ∀ t, (κ t).Invariant μ) (hadd : ∀ s t, κ (s + t) = κ t ∘ₖ κ s)
  (hcont : ∀ g : α →ᵇ E, ∀ᵐ x ∂μ, Tendsto (fun t => ∫ y, g y ∂κ t x) (𝓝 0) (𝓝 (g x)))

/-- The operators of the semigroup of a Markov process. -/
theorem lpSemigroup_apply (t : ℝ≥0) :
    lpSemigroup hp hinv hadd hcont t = lpOperator (hinv t).def :=
  (rfl)

/-- The values of the semigroup of a Markov process. -/
theorem coeFn_lpSemigroup (t : ℝ≥0) (f : Lp E p μ) :
    lpSemigroup hp hinv hadd hcont t f =ᵐ[μ] fun x => ∫ y, f y ∂κ t x :=
  coeFn_lpOperator (hinv t).def f

/-- **Functions in the domain of the generator.** If the difference quotients
`t⁻¹ (∫ f dκ t (x) - f x)` converge to `g x` as `t → 0⁺` for almost every `x`, and are bounded by a
fixed function of `L^p(μ)` for small `t`, then `f` is in the domain of the generator of the
semigroup on `L^p(μ)`, and its image is `g`. -/
theorem toLp_mem_graph_generator_lpSemigroup {f g : α → E} (hf : MemLp f p μ) (hg : MemLp g p μ)
    {M : α → ℝ≥0∞} (hM : MemLp M p μ)
    (hle : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, ∀ᵐ x ∂μ, ‖(t : ℝ)⁻¹ • (∫ y, f y ∂κ t x - f x)‖ₑ ≤ M x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (∫ y, f y ∂κ t x - f x)) (𝓝[>] 0)
      (𝓝 (g x))) :
    (hf.toLp f, hg.toLp g) ∈ (lpSemigroup hp hinv hadd hcont).generator.graph := by
  have hmem (t : ℝ≥0) : MemLp (fun x => (t : ℝ)⁻¹ • (∫ y, f y ∂κ t x - f x)) p μ :=
    ((memLp_integral_of_comp_eq (hinv t).def Fact.out hf).sub hf).const_smul _
  rw [StronglyContinuousSemigroup.mem_graph_generator_iff_tendsto, ← NNReal.coe_zero,
    ← NNReal.map_coe_nhdsGT]
  rw [tendsto_map'_iff, tendsto_iff_edist_tendsto_0]
  refine (TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto_of_eNorm_le hp
    (.of_forall fun t => (hmem t).aestronglyMeasurable) hM hle hlim).congr fun t => ?_
  rw [Lp.edist_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_smul (t : ℝ)⁻¹ (lpOperator (hinv t).def (hf.toLp f) - hf.toLp f),
    Lp.coeFn_sub (lpOperator (hinv t).def (hf.toLp f)) (hf.toLp f), hf.coeFn_toLp, hg.coeFn_toLp,
    coeFn_lpOperator (hinv t).def (hf.toLp f),
    ae_integral_congr_of_comp_eq (hinv t).def hf.coeFn_toLp] with x h1 h2 h3 h4 h5 h6
  simp only [Function.comp_apply, StronglyContinuousSemigroup.realOperator_coe, lpSemigroup_apply,
    Pi.sub_apply, h1, Pi.smul_apply, h2, h3, h4, h5, h6, one_div]

/-- The semigroup of a Markov process consists of contractions. -/
theorem norm_lpSemigroup_le_one (t : ℝ≥0) : ‖lpSemigroup hp hinv hadd hcont t‖ ≤ 1 :=
  norm_lpOperator_le_one (hinv t).def

end

/-- **Poincaré inequality and exponential decay for a Markov process.** Let `μ` be an invariant
probability measure and `A` the generator of the semigroup on `L²(μ)`. The variance of
`x ↦ ∫ f dκ t (x)` is at most `e^{-2 α t} Var f` for all `t` and all square integrable `f` if and
only if `α Var f ≤ -⟪A f, f⟫` for all `f` in the domain of `A`. -/
theorem variance_integral_le_exp_iff [SecondCountableTopologyEither α ℝ] [IsProbabilityMeasure μ]
    (hinv : ∀ t, (κ t).Invariant μ) (hadd : ∀ s t, κ (s + t) = κ t ∘ₖ κ s)
    (hcont : ∀ g : α →ᵇ ℝ, ∀ᵐ x ∂μ, Tendsto (fun t => ∫ y, g y ∂κ t x) (𝓝 0) (𝓝 (g x)))
    (a : ℝ) :
    (∀ (t : ℝ≥0) (f : α → ℝ), MemLp f 2 μ →
      Var[fun x => ∫ y, f y ∂κ t x; μ] ≤ Real.exp (-(2 * a) * t) * Var[f; μ]) ↔
    ∀ f : (lpSemigroup ENNReal.ofNat_ne_top hinv hadd hcont).generator.domain,
      a * Var[(f : Lp ℝ 2 μ); μ] ≤
        -⟪(lpSemigroup ENNReal.ofNat_ne_top hinv hadd hcont).generator f, (f : Lp ℝ 2 μ)⟫ := by
  rw [← StronglyContinuousSemigroup.variance_apply_le_exp_iff
    (norm_lpSemigroup_le_one _ hinv hadd hcont) fun t => lpOperator_const (hinv t).def 1]
  refine forall_congr' fun t => ⟨fun h f => ?_, fun h f hf => ?_⟩
  · rw [variance_congr (coeFn_lpSemigroup _ hinv hadd hcont t f)]
    exact h f (Lp.memLp f)
  · have := h (hf.toLp f)
    rwa [variance_congr (coeFn_lpSemigroup _ hinv hadd hcont t _),
      variance_congr (ae_integral_congr_of_comp_eq (hinv t).def hf.coeFn_toLp),
      variance_congr hf.coeFn_toLp] at this

/-- The generator of the semigroup on `L²(μ)` of a reversible Markov process is symmetric. -/
theorem isFormalAdjoint_generator_lpSemigroup [SecondCountableTopologyEither α ℝ]
    (hrev : ∀ t, (κ t).IsReversible μ) (hadd : ∀ s t, κ (s + t) = κ t ∘ₖ κ s)
    (hcont : ∀ g : α →ᵇ ℝ, ∀ᵐ x ∂μ, Tendsto (fun t => ∫ y, g y ∂κ t x) (𝓝 0) (𝓝 (g x))) :
    (lpSemigroup (p := 2) ENNReal.ofNat_ne_top (fun t => (hrev t).invariant) hadd
      hcont).generator.IsFormalAdjoint
    (lpSemigroup (p := 2) ENNReal.ofNat_ne_top (fun t => (hrev t).invariant) hadd
      hcont).generator := by
  rw [← StronglyContinuousSemigroup.isSelfAdjoint_iff_isFormalAdjoint_generator]
  exact fun t => ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (hrev t).inner_lpOperator_left

/-- **Integral representation of the variance** for a reversible Markov process: if the averages
`∫ f dκ t (x)` tend to the mean of `f` in `L²(μ)`, then `Var f = 2 ∫₀^∞ -⟪A S t f, S t f⟫ dt`, where
`S` is the semigroup on `L²(μ)` and `A` is its generator. -/
theorem exists_integral_neg_two_mul_inner_eq_variance [SecondCountableTopologyEither α ℝ]
    [IsProbabilityMeasure μ] (hrev : ∀ t, (κ t).IsReversible μ)
    (hadd : ∀ s t, κ (s + t) = κ t ∘ₖ κ s)
    (hcont : ∀ g : α →ᵇ ℝ, ∀ᵐ x ∂μ, Tendsto (fun t => ∫ y, g y ∂κ t x) (𝓝 0) (𝓝 (g x)))
    {f : Lp ℝ 2 μ} (hf : Tendsto (fun t => eLpNorm (fun x => ∫ y, f y ∂κ t x - ∫ y, f y ∂μ) 2 μ)
      atTop (𝓝 0)) :
    let S := lpSemigroup (p := 2) ENNReal.ofNat_ne_top (fun t => (hrev t).invariant) hadd hcont
    ∃ u : ℝ → Lp ℝ 2 μ, (∀ t, 0 < t → (S.realOperator t f, u t) ∈ S.generator.graph) ∧
      IntegrableOn (fun t => -2 * ⟪u t, S.realOperator t f⟫) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, -2 * ⟪u t, S.realOperator t f⟫ = Var[f; μ] := by
  intro S
  refine S.exists_integral_neg_two_mul_inner_eq_variance (norm_lpSemigroup_le_one _ _ hadd hcont)
    (isFormalAdjoint_generator_lpSemigroup hrev hadd hcont) ?_
  have hS : Tendsto (fun t => S t f) atTop (𝓝 (Lp.const 2 μ (∫ x, f x ∂μ))) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine hf.congr fun t => ?_
    rw [Lp.edist_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [coeFn_lpSemigroup _ (fun t => (hrev t).invariant) hadd hcont t f,
      Lp.coeFn_const 2 μ (∫ x, f x ∂μ)] with x h1 h2
    rw [Pi.sub_apply, h1, h2, Function.const_apply]
  simp only [S.realOperator_def]
  exact hS.comp Real.tendsto_toNNReal_atTop

end ProbabilityTheory.Kernel
