/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Prod

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTiltedDerivative
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.ParametricIntegral
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
public import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.IntegrationByParts
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Interpolation.LogPartition

/-!
# Derivative of replica averages along a Gaussian interpolation

Talagrand, Lemma 1.4.2: along an interpolation of two independent Gaussian energy fields the
derivative of the expected `n`-replica Gibbs average `𝔼⟨f⟩` is a combination of the replica
averages of the covariance difference `U`.  This module proves it for the (smooth) trigonometric
path `s ↦ cos s X + sin s Y + h` (see `GaussianComparison.lean`).

The proof has three steps:
1. `hasDerivAt_integral_pi_count_tilted_path`: at a fixed disorder the derivative of a replica
   average along a path of energies `f_s` is `⟨Ψ (∑ᵣ f'(σʳ) - n ⟨f'⟩)⟩`;
2. dominated differentiation under the expectation;
3. two applications of the replica Gaussian integration by parts
   (`integral_gibbs_replica_average_gaussian_option`), one for each of the two kinds of terms.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Lemma 1.4.2.
-/

@[expose] public section

open MeasureTheory Filter Finset Function
open scoped Topology

namespace ProbabilityTheory

variable {α R : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Derivative of a replica average along a path of energies.**  If the energies `f s a` have
derivatives `f' a` at `t`, the derivative of `s ↦ ⟨Ψ⟩_{f s}` is
`⟨Ψ (∑ᵣ f'(σʳ) - n ⟨f'⟩)⟩`, where the average `⟨f'⟩` is over an extra independent replica. -/
theorem hasDerivAt_integral_pi_count_tilted_path [Finite α] [Nonempty α] [Fintype R]
    (Ψ : (R → α) → ℝ) (f : ℝ → α → ℝ) (f' : α → ℝ) (t : ℝ)
    (hf : ∀ a, HasDerivAt (fun s => f s a) (f' a) t) :
    HasDerivAt (fun s => ∫ σ, Ψ σ ∂(Measure.pi fun _ : R => Measure.count.tilted (f s)))
      (∫ σ, Ψ σ * (∑ r, f' (σ r) - Fintype.card R * ∫ τ, f' τ ∂(Measure.count.tilted (f t)))
        ∂(Measure.pi fun _ : R => Measure.count.tilted (f t))) t := by
  simpa [mul_comm] using hasDerivAt_integral_pi_count_tilted_smul (Ψ := fun _ => Ψ) (Ψ' := 0)
    (fun σ => hasDerivAt_const _ _) hf

/-- **Derivative of a replica average of a moving observable along a path of energies.**
If, in addition, the observable `Ψ s σ` has derivative `Ψ' σ` at `t`, the derivative of
`s ↦ ⟨Ψ s⟩_{f s}` gains the term `⟨Ψ'⟩`. -/
theorem hasDerivAt_integral_pi_count_tilted_path_moving [Finite α] [Nonempty α] [Fintype R]
    (Ψ : ℝ → (R → α) → ℝ) (Ψ' : (R → α) → ℝ) (f : ℝ → α → ℝ) (f' : α → ℝ) (t : ℝ)
    (hΨ : ∀ σ, HasDerivAt (fun s => Ψ s σ) (Ψ' σ) t)
    (hf : ∀ a, HasDerivAt (fun s => f s a) (f' a) t) :
    HasDerivAt (fun s => ∫ σ, Ψ s σ ∂(Measure.pi fun _ : R => Measure.count.tilted (f s)))
      (∫ σ, Ψ t σ * (∑ r, f' (σ r) - Fintype.card R * ∫ τ, f' τ ∂(Measure.count.tilted (f t)))
        ∂(Measure.pi fun _ : R => Measure.count.tilted (f t)) +
        ∫ σ, Ψ' σ ∂(Measure.pi fun _ : R => Measure.count.tilted (f t))) t := by
  simpa only [smul_eq_mul, mul_comm (Ψ t _)] using
    hasDerivAt_integral_pi_count_tilted_smul hΨ hf

section Path

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Differentiation of the expected replica average of a moving observable along a path of
random energies**, by dominated differentiation under the integral. -/
theorem hasDerivAt_integral_replica_path_moving [Finite α] [Nonempty α] [Fintype R]
    [IsFiniteMeasure μ]
    {Ψ Ψ' : ℝ → (R → α) → ℝ} {M M' : ℝ} {S : Set ℝ} {t : ℝ} (hS : S ∈ 𝓝 t)
    (hΨ : ∀ s ∈ S, ∀ σ, HasDerivAt (fun s => Ψ s σ) (Ψ' s σ) s)
    (hM : ∀ s ∈ S, ∀ σ, |Ψ s σ| ≤ M) (hM' : ∀ s ∈ S, ∀ σ, |Ψ' s σ| ≤ M')
    {f f' : ℝ → Ω → α → ℝ} (hmeas : ∀ s a, AEMeasurable (fun ω => f s ω a) μ)
    (hmeas' : ∀ a, AEMeasurable (fun ω => f' t ω a) μ)
    (hderiv : ∀ ω, ∀ s ∈ S, ∀ a, HasDerivAt (fun s => f s ω a) (f' s ω a) s)
    {B : Ω → ℝ} (hB : Integrable B μ) (hbound : ∀ ω, ∀ s ∈ S, ∀ a, |f' s ω a| ≤ B ω) :
    HasDerivAt (fun s => ∫ ω, ∫ σ, Ψ s σ
        ∂(Measure.pi fun _ : R => Measure.count.tilted (f s ω)) ∂μ)
      (∫ ω, (∫ σ, Ψ t σ * (∑ r, f' t ω (σ r) - Fintype.card R *
          ∫ τ, f' t ω τ ∂(Measure.count.tilted (f t ω)))
        ∂(Measure.pi fun _ : R => Measure.count.tilted (f t ω)) +
        ∫ σ, Ψ' t σ ∂(Measure.pi fun _ : R => Measure.count.tilted (f t ω))) ∂μ) t := by
  have := Fintype.ofFinite α
  have htS : t ∈ S := mem_of_mem_nhds hS
  have hF_meas : ∀ s, AEStronglyMeasurable (fun ω => ∫ σ, Ψ s σ
      ∂(Measure.pi fun _ : R => Measure.count.tilted (f s ω))) μ := fun s =>
    (aemeasurable_integral_pi_count_tilted (R := R) (hmeas s)
      (Θ := fun _ σ => Ψ s σ) fun σ => aemeasurable_const).aestronglyMeasurable
  have hF_int : Integrable (fun ω => ∫ σ, Ψ t σ
      ∂(Measure.pi fun _ : R => Measure.count.tilted (f t ω))) μ :=
    integrable_integral_of_bound (hF_meas t) M (ae_of_all _ fun _ => ae_of_all _ (hM t htS))
  have hinner : ∀ ω s, s ∈ S → |∫ τ, f' s ω τ ∂(Measure.count.tilted (f s ω))| ≤ B ω :=
    fun ω s hs => abs_integral_le_of_forall_abs_le _ (hbound ω s hs)
  have hF'_bound : ∀ ω s, s ∈ S → ‖∫ σ, Ψ s σ * (∑ r, f' s ω (σ r) - Fintype.card R *
      ∫ τ, f' s ω τ ∂(Measure.count.tilted (f s ω)))
        ∂(Measure.pi fun _ : R => Measure.count.tilted (f s ω)) +
        ∫ σ, Ψ' s σ ∂(Measure.pi fun _ : R => Measure.count.tilted (f s ω))‖ ≤
      M * (2 * Fintype.card R * B ω) + M' := fun ω s hs => by
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ (abs_integral_pi_count_tilted_le _ (hM' s hs)))
    exact abs_integral_pi_count_tilted_le _ fun σ => abs_mul_le_mul_of_abs_le (hM s hs σ)
      (Finset.abs_sum_sub_card_mul_le_of_abs_le _ _ _ (fun r => hbound ω s hs _) (hinner ω s hs))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hS (Eventually.of_forall hF_meas)
    hF_int (F' := fun s ω => ∫ σ, Ψ s σ * (∑ r, f' s ω (σ r) - Fintype.card R *
        ∫ τ, f' s ω τ ∂(Measure.count.tilted (f s ω)))
          ∂(Measure.pi fun _ : R => Measure.count.tilted (f s ω)) +
        ∫ σ, Ψ' s σ ∂(Measure.pi fun _ : R => Measure.count.tilted (f s ω)))
    ?_ (bound := fun ω => M * (2 * Fintype.card R * B ω) + M')
    (ae_of_all _ fun ω s hs => hF'_bound ω s hs) ?_
    (ae_of_all _ fun ω s hs => ?_)).2
  · refine AEStronglyMeasurable.add ?_ ?_
    · refine aemeasurable_integral_pi_count_tilted (hmeas t) (fun σ => ?_) |>.aestronglyMeasurable
      refine aemeasurable_const.mul ?_
      refine (Finset.aemeasurable_fun_sum _ fun r _ => hmeas' (σ r)).sub ?_
      refine aemeasurable_const.mul ?_
      simp_rw [integral_count_tilted_smul, smul_eq_mul]
      exact Finset.aemeasurable_fun_sum _ fun a _ => (aemeasurable_gibbsWeight (hmeas t) a).mul
        (hmeas' a)
    · exact (aemeasurable_integral_pi_count_tilted (R := R) (hmeas t)
        (Θ := fun _ σ => Ψ' t σ) fun σ => aemeasurable_const).aestronglyMeasurable
  · exact ((hB.const_mul _).const_mul M).add (integrable_const M')
  · exact hasDerivAt_integral_pi_count_tilted_path_moving (fun s' => Ψ s') (Ψ' s) (fun s => f s ω)
      (f' s ω) s (fun σ => hΨ s hs σ) (fun a => hderiv ω s hs a)

/-- **Differentiation of the expected replica average along a path of random energies**
(fixed observable). -/
theorem hasDerivAt_integral_replica_path [Finite α] [Nonempty α] [Fintype R] [IsFiniteMeasure μ]
    {Ψ : (R → α) → ℝ} {M : ℝ} (hΨ : ∀ σ, |Ψ σ| ≤ M) {S : Set ℝ} {t : ℝ} (hS : S ∈ 𝓝 t)
    {f f' : ℝ → Ω → α → ℝ} (hmeas : ∀ s a, AEMeasurable (fun ω => f s ω a) μ)
    (hmeas' : ∀ a, AEMeasurable (fun ω => f' t ω a) μ)
    (hderiv : ∀ ω, ∀ s ∈ S, ∀ a, HasDerivAt (fun s => f s ω a) (f' s ω a) s)
    {B : Ω → ℝ} (hB : Integrable B μ) (hbound : ∀ ω, ∀ s ∈ S, ∀ a, |f' s ω a| ≤ B ω) :
    HasDerivAt (fun s => ∫ ω, ∫ σ, Ψ σ ∂(Measure.pi fun _ : R => Measure.count.tilted (f s ω)) ∂μ)
      (∫ ω, ∫ σ, Ψ σ * (∑ r, f' t ω (σ r) - Fintype.card R *
          ∫ τ, f' t ω τ ∂(Measure.count.tilted (f t ω)))
        ∂(Measure.pi fun _ : R => Measure.count.tilted (f t ω)) ∂μ) t := by
  have h := hasDerivAt_integral_replica_path_moving (μ := μ) (Ψ := fun _ => Ψ)
    (Ψ' := fun _ _ => 0) (M := M) (M' := 0) hS (fun s _ σ => hasDerivAt_const s (Ψ σ))
    (fun _ _ σ => hΨ σ) (fun _ _ _ => by simp) hmeas hmeas' hderiv hB hbound
  simpa using h

end Path

section Trig

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : α → Ω → ℝ}

/-- The replica average of `Φ χ(σ^{r})` is integrable in the disorder when `χ` is, and `Φ` is
bounded. -/
theorem integrable_integral_pi_count_tilted_mul_eval [Finite α] [Nonempty α] [Fintype R]
    {g χ : α → Ω → ℝ} (hg : ∀ a, AEMeasurable (fun ω => g a ω) P)
    (hχm : ∀ a, AEMeasurable (χ a) P) (hχ : ∀ a, Integrable (χ a) P) {Φ : (R → α) → ℝ} {M : ℝ}
    (hΦ : ∀ σ, |Φ σ| ≤ M) (r : R) :
    Integrable (fun ω => ∫ σ, Φ σ * χ (σ r) ω
      ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => g a ω)) P := by
  have := Fintype.ofFinite α
  have hmeas := aemeasurable_integral_pi_count_tilted (R := R) (g := fun ω a => g a ω)
    (Θ := fun ω σ => Φ σ * χ (σ r) ω) hg fun σ => aemeasurable_const.mul (hχm (σ r))
  refine Integrable.mono' ((integrable_finsetSum (Finset.univ : Finset α)
    fun a _ => (hχ a).abs).const_mul M) hmeas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  have h := abs_integral_pi_count_tilted_mul_eval_le (fun a => g a ω) (fun a => χ a ω) r hΦ
  rw [Real.norm_eq_abs]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ ((abs_nonneg _).trans (hΦ (fun _ =>
    Classical.arbitrary α))))
  have := norm_integral_count_tilted_le (fun a => g a ω) (fun a => |χ a ω|)
  simpa using (le_abs_self _).trans (by simpa using this)

/-- The replica average of `Φ ⟨χ⟩` (the extra replica integrated out) is integrable in the
disorder. -/
theorem integrable_integral_pi_count_tilted_mul_integral [Finite α] [Nonempty α] [Fintype R]
    {g χ : α → Ω → ℝ} (hg : ∀ a, AEMeasurable (fun ω => g a ω) P)
    (hχm : ∀ a, AEMeasurable (χ a) P) (hχ : ∀ a, Integrable (χ a) P) {Φ : (R → α) → ℝ} {M : ℝ}
    (hΦ : ∀ σ, |Φ σ| ≤ M) :
    Integrable (fun ω => ∫ σ, Φ σ * ∫ a, χ a ω ∂(Measure.count.tilted fun a => g a ω)
      ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => g a ω)) P := by
  have := Fintype.ofFinite α
  have hmeas := aemeasurable_integral_pi_count_tilted (R := R) (g := fun ω a => g a ω)
    (Θ := fun ω σ => Φ σ * ∫ a, χ a ω ∂(Measure.count.tilted fun a => g a ω)) hg fun σ => by
      refine aemeasurable_const.mul ?_
      simp_rw [integral_count_tilted_smul, smul_eq_mul]
      exact Finset.aemeasurable_fun_sum _ fun a _ =>
        (aemeasurable_gibbsWeight (g := fun ω a => g a ω) hg a).mul (hχm a)
  refine Integrable.mono' ((integrable_finsetSum (Finset.univ : Finset α)
    fun a _ => (hχ a).abs).const_mul M) hmeas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  have hM : 0 ≤ M := (abs_nonneg _).trans (hΦ (fun _ => Classical.arbitrary α))
  refine abs_integral_pi_count_tilted_le _ fun σ => ?_
  rw [abs_mul]
  refine mul_le_mul (hΦ σ) ?_ (abs_nonneg _) hM
  simpa using norm_integral_count_tilted_le (fun a => g a ω) (fun a => χ a ω)

/-- **Integrated Jensen for a finite random Gibbs state, disorder-dependent observable.** For a
bounded observable `Φ ω σ` that may depend on the disorder and any constant `q`,
`𝔼 (⟨Φ⟩ - q)² ≤ 𝔼 ⟨(Φ - q)²⟩`. -/
theorem integral_sq_integral_pi_count_tilted_sub_le_of_bound {α R Ω : Type*} [Finite α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype R] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {E : α → Ω → ℝ}
    (hE : ∀ a, AEMeasurable (E a) P) {Φ : Ω → (R → α) → ℝ}
    (hΦm : ∀ σ, AEMeasurable (fun ω => Φ ω σ) P) {C : ℝ} (hΦ : ∀ᵐ ω ∂P, ∀ σ, |Φ ω σ| ≤ C)
    (q : ℝ) :
    ∫ ω, (∫ σ : R → α, Φ ω σ ∂(Measure.pi fun _ : R =>
      Measure.count.tilted fun a => E a ω) - q) ^ 2 ∂P ≤
    ∫ ω, ∫ σ : R → α, (Φ ω σ - q) ^ 2 ∂(Measure.pi fun _ : R =>
      Measure.count.tilted fun a => E a ω) ∂P := by
  have hm : AEMeasurable (fun ω => ∫ σ : R → α, Φ ω σ ∂(Measure.pi fun _ : R =>
      Measure.count.tilted fun a => E a ω)) P :=
    aemeasurable_integral_pi_count_tilted (R := R) (g := fun ω a => E a ω) hE hΦm
  have hi : Integrable (fun ω => ∫ σ : R → α, (Φ ω σ - q) ^ 2 ∂(Measure.pi fun _ : R =>
      Measure.count.tilted fun a => E a ω)) P :=
    (memLp_integral_pi_count_tilted_of_bound 1 (fun ω a => E a ω) hE
      (fun ω σ => (Φ ω σ - q) ^ 2) (fun σ => ((hΦm σ).sub_const q).pow_const 2)
      ((C + |q|) ^ 2) (hΦ.mono fun ω h σ => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add (h σ) le_rfl)) 2)).integrable le_rfl
  have hpt : ∀ ω, (∫ σ : R → α, Φ ω σ ∂(Measure.pi fun _ : R =>
      Measure.count.tilted fun a => E a ω) - q) ^ 2 ≤
      ∫ σ : R → α, (Φ ω σ - q) ^ 2 ∂(Measure.pi fun _ : R =>
        Measure.count.tilted fun a => E a ω) := fun ω => by
    have hsub : ∫ σ : R → α, Φ ω σ ∂(Measure.pi fun _ : R =>
          Measure.count.tilted fun a => E a ω) - q =
        ∫ σ : R → α, (Φ ω σ - q) ∂(Measure.pi fun _ : R =>
          Measure.count.tilted fun a => E a ω) := by
      simp only [integral_sub_const_of_isProbabilityMeasure _ _ _ Integrable.of_finite]
    rw [hsub]
    exact sq_integral_le_integral_sq Integrable.of_finite
  refine integral_mono_ae (hi.mono' ((hm.sub_const q).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)) hi (ae_of_all _ hpt)
  simpa only [Real.norm_eq_abs, abs_sq] using hpt ω

/-- **Integrated Jensen for a finite random Gibbs state.** The squared mean of any
deterministic replica observable is bounded in expectation by its second moment. -/
theorem integral_sq_integral_pi_count_tilted_le {α R Ω : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype R] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {E : α → Ω → ℝ}
    (hE : ∀ a, AEMeasurable (E a) P) (Φ : (R → α) → ℝ) :
    ∫ ω, (∫ σ : R → α, Φ σ ∂(Measure.pi fun _ : R =>
      Measure.count.tilted fun a => E a ω)) ^ 2 ∂P ≤
    ∫ ω, ∫ σ : R → α, Φ σ ^ 2 ∂(Measure.pi fun _ : R =>
      Measure.count.tilted fun a => E a ω) ∂P := by
  classical
  have := Fintype.ofFinite α
  simpa only [sub_zero] using integral_sq_integral_pi_count_tilted_sub_le_of_bound (P := P)
    hE (Φ := fun _ => Φ) (fun _ => aemeasurable_const) (C := ∑ σ, |Φ σ|)
    (ae_of_all _ fun _ σ =>
      Finset.single_le_sum (f := fun τ => |Φ τ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)) 0

/-- **Integrated Gibbs variance for a finite random Gibbs state, disorder-dependent
observable.** For a bounded observable `Φ ω σ` that may depend on the disorder,
`𝔼 ⟨(Φ - ⟨Φ⟩)²⟩ ≤ 𝔼 ⟨(Φ - q)²⟩` for every constant `q`. -/
theorem integral_integral_sub_integral_sq_pi_count_tilted_le_of_bound {α R Ω : Type*} [Finite α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype R]
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {E : α → Ω → ℝ}
    (hE : ∀ a, AEMeasurable (E a) P) {Φ : Ω → (R → α) → ℝ}
    (hΦm : ∀ σ, AEMeasurable (fun ω => Φ ω σ) P) {C : ℝ} (hΦ : ∀ᵐ ω ∂P, ∀ σ, |Φ ω σ| ≤ C)
    (q : ℝ) :
    ∫ ω, ∫ σ : R → α, (Φ ω σ - ∫ τ : R → α, Φ ω τ ∂(Measure.pi fun _ : R =>
        Measure.count.tilted fun a => E a ω)) ^ 2
      ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => E a ω) ∂P ≤
    ∫ ω, ∫ σ : R → α, (Φ ω σ - q) ^ 2
      ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => E a ω) ∂P := by
  refine integral_mono_of_nonneg
    (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _)
    ((memLp_integral_pi_count_tilted_of_bound 1 (fun ω a => E a ω) hE
      (fun ω σ => (Φ ω σ - q) ^ 2) (fun σ => ((hΦm σ).sub_const q).pow_const 2)
      ((C + |q|) ^ 2) (hΦ.mono fun ω h σ => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add (h σ) le_rfl)) 2)).integrable le_rfl)
    (ae_of_all _ fun ω => ?_)
  exact integral_sub_integral_sq_le_integral_sub_const_sq
    (measurable_of_finite _).aestronglyMeasurable q

/-- **Integrated Gibbs variance for a finite random Gibbs state.** For the product Gibbs measure
`G_ω` of any a.e. measurable energy `E`, the expected Gibbs variance of a deterministic replica
observable `Φ` is at most its expected mean-square distance to any constant `q`:
`𝔼 ⟨(Φ - ⟨Φ⟩)²⟩ ≤ 𝔼 ⟨(Φ - q)²⟩`.  No normalization or Gaussianity of the disorder law `P`
is used. -/
theorem integral_integral_sub_integral_sq_pi_count_tilted_le {α R Ω : Type*} [Finite α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype R]
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {E : α → Ω → ℝ}
    (hE : ∀ a, AEMeasurable (E a) P) (Φ : (R → α) → ℝ) (q : ℝ) :
    ∫ ω, ∫ σ : R → α, (Φ σ - ∫ τ : R → α, Φ τ ∂(Measure.pi fun _ : R =>
        Measure.count.tilted fun a => E a ω)) ^ 2
      ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => E a ω) ∂P ≤
    ∫ ω, ∫ σ : R → α, (Φ σ - q) ^ 2
      ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => E a ω) ∂P := by
  classical
  have := Fintype.ofFinite α
  exact integral_integral_sub_integral_sq_pi_count_tilted_le_of_bound hE (Φ := fun _ => Φ)
    (fun _ => aemeasurable_const) (C := ∑ σ, |Φ σ|)
    (ae_of_all _ fun _ σ =>
      Finset.single_le_sum (f := fun τ => |Φ τ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)) q

variable [Finite α] [Nonempty α] [Fintype R]

/-- **Gaussian integration by parts for a replica difference.** Let `x, y` be jointly Gaussian with
`x` centered and `C a b = 𝔼 x_a y_b`. For the Gibbs law with energy `y + h`, the mean replica
difference of `Φ` in the direction `x` is the average of `Φ` times a combination of the `C(σʳ, σʳ')`
over the replicas of `Φ` and two fresh ones. -/
theorem integral_replicaDiff_pi_count_tilted_gaussian {x y : α → Ω → ℝ}
    (hxy : HasGaussianLaw (fun ω s => Sum.elim x y s ω) P) (hx : ∀ a, ∫ ω, x a ω ∂P = 0)
    (C : α → α → ℝ) (hC : ∀ a b, C a b = ∫ ω, x a ω * y b ω ∂P) (h : α → ℝ)
    (Φ : (R → α) → ℝ) :
    ∫ ω, replicaDiff (Measure.count.tilted fun a => y a ω + h a) Φ (fun a => x a ω) ∂P =
      ∫ ω, ∫ τ : Option (Option R) → α, Φ (fun r => τ (some (some r))) *
          ((∑ r, ∑ r', C (τ (some (some r))) (τ (some (some r')))) -
            Fintype.card R * ∑ r, C (τ (some (some r))) (τ (some none)) -
            Fintype.card R * ∑ r, C (τ (some none)) (τ (some (some r))) -
            Fintype.card R * C (τ (some none)) (τ (some none)) +
            Fintype.card R * (Fintype.card R + 1) * C (τ (some none)) (τ none))
        ∂(Measure.pi fun _ => Measure.count.tilted fun a => y a ω + h a) ∂P := by
  classical
  have hP := hxy.isProbabilityMeasure
  have hyh (a : α) : AEMeasurable (fun ω => y a ω + h a) P :=
    (hxy.eval (Sum.inr a)).aemeasurable.add_const _
  have hx' (a : α) : HasGaussianLaw (x a) P := hxy.eval (Sum.inl a)
  obtain ⟨M, hM⟩ := exists_abs_le_of_finite Φ
  -- the averages over `|R| + 2` replicas form a linear functional of the observable
  have hdet := integrable_integral_pi_count_tilted_det (R := Option (Option R)) hyh
  let L : ((Option (Option R) → α) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun Θ => ∫ ω, ∫ τ, Θ τ
        ∂(Measure.pi fun _ => Measure.count.tilted fun a => y a ω + h a) ∂P
      map_add' := fun Θ Θ' => by
        simp only [Pi.add_apply]
        rw [← integral_add (hdet Θ) (hdet Θ')]
        exact integral_congr_ae (ae_of_all _ fun ω =>
          integral_add Integrable.of_finite Integrable.of_finite)
      map_smul' := fun c Θ => by
        simp only [Pi.smul_apply, integral_smul, RingHom.id_apply] }
  let T (i j : Option (Option R)) : ℝ :=
    L fun τ => Φ (fun r => τ (some (some r))) * C (τ i) (τ j)
  have hterm (o : Option R) : ∫ ω, ∫ σ : Option R → α, Φ (fun r => σ (some r)) * x (σ o) ω
      ∂(Measure.pi fun _ => Measure.count.tilted fun a => y a ω + h a) ∂P =
      ∑ o', T (some o) (some o') - (Fintype.card R + 1) * T (some o) none := by
    rw [integral_gibbs_replica_average_gaussian_option x y hxy hx C hC h o
      fun ρ : Option R → α => Φ fun r => ρ (some r)]
    simp only [T, ← map_sum, ← smul_eq_mul, ← map_smul, ← map_sub]
    refine integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun τ => ?_))
    simp [mul_sub, mul_add, Finset.mul_sum, mul_left_comm]
  have hswap (r : R) : T (some (some r)) none = T (some (some r)) (some none) :=
    integral_congr_ae (ae_of_all _ fun ω => integral_replica_swap_fresh
      (Measure.count.tilted fun a => y a ω + h a) Φ (measurable_of_finite _)
      (measurable_of_finite _) r)
  have hi (o : Option R) := integrable_integral_pi_count_tilted_mul_eval (R := Option R) hyh
    (fun a => (hx' a).aemeasurable) (fun a => (hx' a).integrable)
    (Φ := fun ρ => Φ fun r => ρ (some r)) (fun ρ => hM _) o
  simp only [replicaDiff_eq]
  rw [integral_sub (integrable_finsetSum _ fun r _ => hi _) ((hi _).const_mul _),
    integral_finsetSum _ fun r _ => hi _, integral_const_mul]
  simp only [hterm]
  trans ∑ r, ∑ r', T (some (some r)) (some (some r')) -
      Fintype.card R * ∑ r, T (some (some r)) (some none) -
      Fintype.card R * ∑ r, T (some none) (some (some r)) -
      Fintype.card R * T (some none) (some none) +
      Fintype.card R * (Fintype.card R + 1) * T (some none) none
  · simp only [hswap, Fintype.sum_option, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    ring
  · simp only [T, ← map_sum, ← smul_eq_mul, ← map_smul, ← map_sub, ← map_add]
    refine integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun τ => ?_))
    simp [Finset.mul_sum, mul_sub, mul_add, mul_left_comm]

/-- **Key identity of Lemma 1.4.2:** the two Gaussian integrations by parts turn the derivative
`𝔼⟨Φ (∑ᵣ u'(σʳ) - n ⟨u'⟩)⟩` of the replica average into the covariance combination. -/
theorem integral_replica_trig_derivative_eq_covariance_sum
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ a, ∫ ω, X a ω ∂P = 0) (hY : ∀ a, ∫ ω, Y a ω ∂P = 0)
    (h0 : ∀ a b, ∫ ω, X a ω * Y b ω ∂P = 0) (U : α → α → ℝ)
    (hU : ∀ a b, U a b = ∫ ω, Y a ω * Y b ω ∂P - ∫ ω, X a ω * X b ω ∂P) (h : α → ℝ)
    (Φ : (R → α) → ℝ) (t : ℝ) :
    (∫ ω, ∫ σ, Φ σ * (∑ r, (-Real.sin t * X (σ r) ω + Real.cos t * Y (σ r) ω) -
        Fintype.card R * ∫ τ, (-Real.sin t * X τ ω + Real.cos t * Y τ ω)
          ∂(Measure.count.tilted fun a => Real.cos t * X a ω + Real.sin t * Y a ω + h a))
      ∂(Measure.pi fun _ : R =>
          Measure.count.tilted fun a => Real.cos t * X a ω + Real.sin t * Y a ω + h a) ∂P) =
      Real.sin t * Real.cos t * ∫ ω, ∫ τ : Option (Option R) → α,
        Φ (fun r => τ (some (some r))) *
          ((∑ r, ∑ r', U (τ (some (some r))) (τ (some (some r')))) -
            2 * Fintype.card R * ∑ r, U (τ (some (some r))) (τ (some none)) -
            Fintype.card R * U (τ (some none)) (τ (some none)) +
            Fintype.card R * (Fintype.card R + 1) * U (τ (some none)) (τ none))
        ∂(Measure.pi fun _ : Option (Option R) =>
          Measure.count.tilted fun a => Real.cos t * X a ω + Real.sin t * Y a ω + h a) ∂P := by
  have hXi (a : α) : Integrable (X a) P := (hXY.eval (Sum.inl a)).integrable
  have hYi (a : α) : Integrable (Y a) P := (hXY.eval (Sum.inr a)).integrable
  have hUsymm (a b : α) : U a b = U b a := by simp only [hU, mul_comm]
  -- the derivative is the replica difference of `u' = -sin t X + cos t Y`
  have hdiff (ω : Ω) := replicaDiff_eq_integral_sub_card_mul
    (Measure.count.tilted fun a => Real.cos t * X a ω + Real.sin t * Y a ω + h a) (F := Φ)
    Integrable.of_finite (h := fun a => -Real.sin t * X a ω + Real.cos t * Y a ω)
    Integrable.of_finite fun _ => Integrable.of_finite
  simp only [← hdiff]
  rw [integral_replicaDiff_pi_count_tilted_gaussian (hasGaussianLaw_sumElim_lincomb hXY _ _ _ _)
    (integral_lincomb_eq_zero hX hY hXi hYi _ _) (fun a b => Real.sin t * Real.cos t * U a b)
    (fun a b => ?_) h Φ, ← integral_const_mul]
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    simp only [← mul_sum, hUsymm (τ (some none)) (τ (some (some _)))]
    ring
  · rw [integral_lincomb_mul_lincomb (fun i => (hXY.eval i).memLp_two) h0, hU]
    ring

omit [Finite α] [Nonempty α] [Fintype R] in
/-- **Conditional Gaussian derivative of a log partition function.**  This is the natural
Fubini form of `hasDerivAt_integral_log_sum_exp_trig`: a base energy may depend on independent
base disorder `η`, while the two interpolated Gaussian fields remain independent of it.  The only
condition on the base energy is that each `B · a` is integrable: the conditional derivative is
bounded, since the configuration set is finite. -/
theorem hasDerivAt_integral_conditional_log_sum_exp_trig
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : α → Ω → ℝ} [Fintype α] [Nonempty α]
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ a, ∫ ω, X a ω ∂P = 0) (hY : ∀ a, ∫ ω, Y a ω ∂P = 0)
    (h0 : ∀ a b, ∫ ω, X a ω * Y b ω ∂P = 0) (B : Ω₀ → α → ℝ)
    (hB : ∀ a, Integrable (fun η => B η a) P₀) (t : ℝ) :
    HasDerivAt (fun s => ∫ η, ∫ ω,
      Real.log (∑ a, Real.exp (Real.cos s * X a ω + Real.sin s * Y a ω + B η a)) ∂P ∂P₀)
      (∫ η, ∫ ω, ∫ p : α × α,
        Real.sin t * Real.cos t *
          ((∫ ω', Y p.1 ω' * Y p.1 ω' ∂P - ∫ ω', X p.1 ω' * X p.1 ω' ∂P) -
            (∫ ω', Y p.1 ω' * Y p.2 ω' ∂P - ∫ ω', X p.1 ω' * X p.2 ω' ∂P))
          ∂((Measure.count.tilted fun a => Real.cos t * X a ω + Real.sin t * Y a ω + B η a).prod
            (Measure.count.tilted fun a =>
              Real.cos t * X a ω + Real.sin t * Y a ω + B η a)) ∂P ∂P₀) t := by
  have := hXY.isProbabilityMeasure
  have hF (s : ℝ) : Integrable (fun η => ∫ ω,
      Real.log (∑ a, Real.exp (Real.cos s * X a ω + Real.sin s * Y a ω + B η a)) ∂P) P₀ :=
    (integrable_log_sum_exp (μ := P₀.prod P)
      (H := fun (x : Ω₀ × Ω) a => Real.cos s * X a x.2 + Real.sin s * Y a x.2 + B x.1 a) fun a =>
        (((hXY.eval (Sum.inl a)).integrable.comp_snd P₀).const_mul _).add
          (((hXY.eval (Sum.inr a)).integrable.comp_snd P₀).const_mul _) |>.add
            ((hB a).comp_fst P)).integral_prod_left
  obtain ⟨M, hM⟩ := Real.exists_forall_abs_sin_mul_cos_mul_le fun p : α × α =>
    (∫ ω', Y p.1 ω' * Y p.1 ω' ∂P - ∫ ω', X p.1 ω' * X p.1 ω' ∂P) -
      (∫ ω', Y p.1 ω' * Y p.2 ω' ∂P - ∫ ω', X p.1 ω' * X p.2 ω' ∂P)
  exact hasDerivAt_integral_of_norm_deriv_le_const (μ := P₀) M (fun s => (hF s).1) (hF t)
    (ae_of_all _ fun η s => abs_integral_integral_le_of_forall_le P _ _ (hM s))
    (ae_of_all _ fun η s => hasDerivAt_integral_log_sum_exp_trig hXY hX hY h0 (B η) s)

omit [Fintype R] in
/-- **Conditional Gaussian derivative of a log cosh Gibbs average.**  This is the conditional
Fubini form of `hasDerivAt_integral_log_integral_cosh_trig`: a base energy `A` may depend on
independent base disorder `η`, while the two Gaussian fields remain independent of it.  Only a.e.
measurability of the base energy is needed. -/
theorem hasDerivAt_integral_conditional_log_integral_cosh_trig
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : α → Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ a, ∫ ω, X a ω ∂P = 0) (hY : ∀ a, ∫ ω, Y a ω ∂P = 0)
    (h0 : ∀ a b, ∫ ω, X a ω * Y b ω ∂P = 0) (A : Ω₀ → α → ℝ)
    (hA : ∀ a, AEMeasurable (fun η => A η a) P₀) (h : α → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∫ η, ∫ ω,
      Real.log (∫ a, Real.cosh (Real.cos s * X a ω + Real.sin s * Y a ω + h a)
        ∂Measure.count.tilted (A η)) ∂P ∂P₀)
      (∫ η, ∫ ω, ∫ p : (α × ℤˣ) × (α × ℤˣ),
        Real.sin t * Real.cos t *
          ((∫ ω', (p.1.2 : ℝ) * Y p.1.1 ω' * ((p.1.2 : ℝ) * Y p.1.1 ω') ∂P -
              ∫ ω', (p.1.2 : ℝ) * X p.1.1 ω' * ((p.1.2 : ℝ) * X p.1.1 ω') ∂P) -
            (∫ ω', (p.1.2 : ℝ) * Y p.1.1 ω' * ((p.2.2 : ℝ) * Y p.2.1 ω') ∂P -
              ∫ ω', (p.1.2 : ℝ) * X p.1.1 ω' * ((p.2.2 : ℝ) * X p.2.1 ω') ∂P))
          ∂((Measure.count.tilted fun x : α × ℤˣ =>
            Real.cos t * ((x.2 : ℝ) * X x.1 ω) +
            Real.sin t * ((x.2 : ℝ) * Y x.1 ω) + A η x.1 + (x.2 : ℝ) * h x.1).prod
            (Measure.count.tilted fun x : α × ℤˣ =>
              Real.cos t * ((x.2 : ℝ) * X x.1 ω) +
              Real.sin t * ((x.2 : ℝ) * Y x.1 ω) + A η x.1 + (x.2 : ℝ) * h x.1)) ∂P ∂P₀) t := by
  have := hXY.isProbabilityMeasure
  have hL (s : ℝ) (a : α) :
      Integrable (fun ω => Real.cos s * X a ω + Real.sin s * Y a ω + h a) P :=
    (((hXY.eval (Sum.inl a)).integrable.const_mul _).add
      ((hXY.eval (Sum.inr a)).integrable.const_mul _)).add (integrable_const _)
  have hF (s : ℝ) := integrable_integral_log_integral_cosh_count_tilted P₀ P hA (hL s)
  obtain ⟨M, hM⟩ := Real.exists_forall_abs_sin_mul_cos_mul_le fun p : (α × ℤˣ) × (α × ℤˣ) =>
    (∫ ω', (p.1.2 : ℝ) * Y p.1.1 ω' * ((p.1.2 : ℝ) * Y p.1.1 ω') ∂P -
        ∫ ω', (p.1.2 : ℝ) * X p.1.1 ω' * ((p.1.2 : ℝ) * X p.1.1 ω') ∂P) -
      (∫ ω', (p.1.2 : ℝ) * Y p.1.1 ω' * ((p.2.2 : ℝ) * Y p.2.1 ω') ∂P -
        ∫ ω', (p.1.2 : ℝ) * X p.1.1 ω' * ((p.2.2 : ℝ) * X p.2.1 ω') ∂P)
  exact hasDerivAt_integral_of_norm_deriv_le_const (μ := P₀) M (fun s => (hF s).1) (hF t)
    (ae_of_all _ fun η s => abs_integral_integral_le_of_forall_le P _ _ (hM s))
    (ae_of_all _ fun η s => hasDerivAt_integral_log_integral_cosh_trig hXY hX hY h0 (A η) h s)

/-- The replica-derivative term `𝔼⟨Ψ (∑ᵣ f'(σʳ) - n ⟨f'⟩)⟩` is integrable in the disorder when
`f'` is dominated by an integrable function. -/
theorem integrable_replica_derivative_term {g χ : α → Ω → ℝ}
    (hg : ∀ a, AEMeasurable (fun ω => g a ω) P) (hχm : ∀ a, AEMeasurable (χ a) P)
    {B : Ω → ℝ} (hB : Integrable B P) (hχ : ∀ ω a, |χ a ω| ≤ B ω) {Ψ : (R → α) → ℝ} {M : ℝ}
    (hΨ : ∀ σ, |Ψ σ| ≤ M) :
    Integrable (fun ω => ∫ σ, Ψ σ * (∑ r, χ (σ r) ω - Fintype.card R *
        ∫ a, χ a ω ∂(Measure.count.tilted fun a => g a ω))
      ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => g a ω)) P := by
  have := Fintype.ofFinite α
  have hM : 0 ≤ M := (abs_nonneg _).trans (hΨ (fun _ => Classical.arbitrary α))
  have hmeas := aemeasurable_integral_pi_count_tilted (R := R) (g := fun ω a => g a ω)
    (Θ := fun ω σ => Ψ σ * (∑ r, χ (σ r) ω - Fintype.card R *
      ∫ a, χ a ω ∂(Measure.count.tilted fun a => g a ω))) hg fun σ => by
      refine aemeasurable_const.mul ((Finset.aemeasurable_fun_sum _ fun r _ => hχm (σ r)).sub ?_)
      refine aemeasurable_const.mul ?_
      simp_rw [integral_count_tilted_smul, smul_eq_mul]
      exact Finset.aemeasurable_fun_sum _ fun a _ =>
        (aemeasurable_gibbsWeight (g := fun ω a => g a ω) hg a).mul (hχm a)
  refine Integrable.mono' ((hB.const_mul (Fintype.card R : ℝ)).add
    (hB.const_mul (Fintype.card R : ℝ)) |>.const_mul M) hmeas.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  refine abs_integral_pi_count_tilted_le _ fun σ => ?_
  rw [abs_mul]
  refine mul_le_mul (hΨ σ) ?_ (abs_nonneg _) hM
  have hin : |∫ a, χ a ω ∂(Measure.count.tilted fun a => g a ω)| ≤ B ω := by
    have := norm_integral_le_of_norm_le_const (μ := Measure.count.tilted fun a => g a ω)
      (f := fun a => χ a ω) (C := B ω)
      (ae_of_all _ fun a => by simpa [Real.norm_eq_abs] using hχ ω a)
    simpa using this
  calc |∑ r, χ (σ r) ω - Fintype.card R * ∫ a, χ a ω ∂(Measure.count.tilted fun a => g a ω)|
      ≤ |∑ r, χ (σ r) ω| + |(Fintype.card R : ℝ) *
          ∫ a, χ a ω ∂(Measure.count.tilted fun a => g a ω)| := abs_sub _ _
    _ ≤ Fintype.card R * B ω + Fintype.card R * B ω := by
        refine add_le_add ?_ ?_
        · exact Finset.abs_sum_le_card_mul_of_abs_le _ fun r => hχ ω _
        · rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left hin (Nat.cast_nonneg _)

/-- **Lemma 1.4.2 with a moving observable.**  If the observable `Φ s` of the `n` replicas also
depends smoothly on the interpolation parameter, the derivative of `s ↦ 𝔼⟨Φ s⟩_s` is the
derivative of Lemma 1.4.2 for `Φ t` plus `𝔼⟨Φ' t⟩_t`. -/
theorem hasDerivAt_integral_replica_trig_moving
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ a, ∫ ω, X a ω ∂P = 0) (hY : ∀ a, ∫ ω, Y a ω ∂P = 0)
    (h0 : ∀ a b, ∫ ω, X a ω * Y b ω ∂P = 0) (U : α → α → ℝ)
    (hU : ∀ a b, U a b = ∫ ω, Y a ω * Y b ω ∂P - ∫ ω, X a ω * X b ω ∂P) (h : α → ℝ)
    {Φ Φ' : ℝ → (R → α) → ℝ} {M M' : ℝ}
    (hΦ : ∀ s σ, HasDerivAt (fun s => Φ s σ) (Φ' s σ) s) (hM : ∀ s σ, |Φ s σ| ≤ M)
    (hM' : ∀ s σ, |Φ' s σ| ≤ M') (t : ℝ) :
    HasDerivAt (fun s => ∫ ω, ∫ σ, Φ s σ ∂(Measure.pi fun _ : R =>
        Measure.count.tilted fun a => Real.cos s * X a ω + Real.sin s * Y a ω + h a) ∂P)
      (Real.sin t * Real.cos t * ∫ ω, ∫ τ : Option (Option R) → α,
        Φ t (fun r => τ (some (some r))) *
          ((∑ r, ∑ r', U (τ (some (some r))) (τ (some (some r')))) -
            2 * Fintype.card R * ∑ r, U (τ (some (some r))) (τ (some none)) -
            Fintype.card R * U (τ (some none)) (τ (some none)) +
            Fintype.card R * (Fintype.card R + 1) * U (τ (some none)) (τ none))
        ∂(Measure.pi fun _ : Option (Option R) =>
          Measure.count.tilted fun a => Real.cos t * X a ω + Real.sin t * Y a ω + h a) ∂P +
        ∫ ω, ∫ σ, Φ' t σ ∂(Measure.pi fun _ : R =>
          Measure.count.tilted fun a => Real.cos t * X a ω + Real.sin t * Y a ω + h a) ∂P) t := by
  have := Fintype.ofFinite α
  have hP := hXY.isProbabilityMeasure
  have hXm : ∀ a, AEMeasurable (X a) P := fun a => (hXY.eval (Sum.inl a)).aemeasurable
  have hYm : ∀ a, AEMeasurable (Y a) P := fun a => (hXY.eval (Sum.inr a)).aemeasurable
  have hXi : ∀ a, Integrable (X a) P := fun a => (hXY.eval (Sum.inl a)).integrable
  have hYi : ∀ a, Integrable (Y a) P := fun a => (hXY.eval (Sum.inr a)).integrable
  have hpath := hasDerivAt_integral_replica_path_moving (μ := P) (t := t) (S := Set.univ) (R := R)
    (Ψ := Φ) (Ψ' := Φ') (M := M) (M' := M') Filter.univ_mem (fun s _ σ => hΦ s σ)
    (fun s _ σ => hM s σ) (fun s _ σ => hM' s σ)
    (f := fun s ω a => Real.cos s * X a ω + Real.sin s * Y a ω + h a)
    (f' := fun s ω a => -Real.sin s * X a ω + Real.cos s * Y a ω)
    (fun s a => ((hXm a).const_mul _).add ((hYm a).const_mul _) |>.add_const _)
    (fun a => ((hXm a).const_mul _).add ((hYm a).const_mul _))
    (fun ω s _ a => Real.hasDerivAt_cos_mul_add_sin_mul (X a ω) (Y a ω) (h a) s)
    (B := fun ω => ∑ a, (|X a ω| + |Y a ω|))
    (integrable_finsetSum _ fun a _ => (hXi a).abs.add (hYi a).abs)
    (fun ω s _ a => Real.abs_neg_sin_mul_add_cos_mul_le_sum (fun b => X b ω) (fun b => Y b ω) s a)
  refine hpath.congr_deriv ?_
  have hint1 := integrable_replica_derivative_term (R := R) (P := P)
    (g := fun a ω => Real.cos t * X a ω + Real.sin t * Y a ω + h a)
    (χ := fun a ω => -Real.sin t * X a ω + Real.cos t * Y a ω)
    (fun a => ((hXm a).const_mul _).add ((hYm a).const_mul _) |>.add_const _)
    (fun a => ((hXm a).const_mul _).add ((hYm a).const_mul _))
    (B := fun ω => ∑ a, (|X a ω| + |Y a ω|))
    (integrable_finsetSum _ fun a _ => (hXi a).abs.add (hYi a).abs)
    (fun ω a => Real.abs_neg_sin_mul_add_cos_mul_le_sum (fun b => X b ω) (fun b => Y b ω) t a)
    (Ψ := Φ t) (hM t)
  have hint2 := integrable_integral_pi_count_tilted_det (R := R) (P := P)
    (g := fun a ω => Real.cos t * X a ω + Real.sin t * Y a ω + h a)
    (fun a => ((hXm a).const_mul _).add ((hYm a).const_mul _) |>.add_const _)
    (Φ' t)
  rw [integral_add hint1 hint2,
    integral_replica_trig_derivative_eq_covariance_sum hXY hX hY h0 U hU h (Φ t) t]

/-- **Lemma 1.4.2 (replica derivative along a Gaussian interpolation), trigonometric form.**
Let `(X, Y)` be a centered jointly Gaussian pair of fields with `𝔼 X Y = 0` and let
`U(a, b) = 𝔼 Y_a Y_b - 𝔼 X_a X_b`.  For a bounded observable `Φ` of `n = |R|` replicas, the
derivative of `s ↦ 𝔼⟨Φ⟩_s`, where `⟨·⟩_s` is the Gibbs average of `cos s X + sin s Y + h`, is
`sin t cos t · 𝔼⟨Φ (∑_{ℓ,ℓ'≤n} U(σˡ, σˡ') - 2n ∑_{ℓ≤n} U(σˡ, σ^{n+1}) - n U(σ^{n+1}, σ^{n+1})
  + n(n+1) U(σ^{n+1}, σ^{n+2}))⟩_t`
at `s = t`, the replicas `σ^{n+1}`, `σ^{n+2}` being the `some none` and `none` of
`Option (Option R)`. -/
theorem hasDerivAt_integral_replica_trig
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ a, ∫ ω, X a ω ∂P = 0) (hY : ∀ a, ∫ ω, Y a ω ∂P = 0)
    (h0 : ∀ a b, ∫ ω, X a ω * Y b ω ∂P = 0) (U : α → α → ℝ)
    (hU : ∀ a b, U a b = ∫ ω, Y a ω * Y b ω ∂P - ∫ ω, X a ω * X b ω ∂P) (h : α → ℝ)
    (Φ : (R → α) → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R =>
        Measure.count.tilted fun a => Real.cos s * X a ω + Real.sin s * Y a ω + h a) ∂P)
      (Real.sin t * Real.cos t * ∫ ω, ∫ τ : Option (Option R) → α,
        Φ (fun r => τ (some (some r))) *
          ((∑ r, ∑ r', U (τ (some (some r))) (τ (some (some r')))) -
            2 * Fintype.card R * ∑ r, U (τ (some (some r))) (τ (some none)) -
            Fintype.card R * U (τ (some none)) (τ (some none)) +
            Fintype.card R * (Fintype.card R + 1) * U (τ (some none)) (τ none))
        ∂(Measure.pi fun _ : Option (Option R) =>
          Measure.count.tilted fun a => Real.cos t * X a ω + Real.sin t * Y a ω + h a) ∂P) t := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ σ, |Φ σ| ≤ M :=
    (Set.finite_range fun σ => |Φ σ|).bddAbove.imp fun M hM σ => hM ⟨σ, rfl⟩
  simpa using hasDerivAt_integral_replica_trig_moving hXY hX hY h0 U hU h (Φ := fun _ => Φ)
    (Φ' := fun _ _ => 0) (M' := 0) (fun s σ => hasDerivAt_const s _) (fun _ => hM) (by simp) t

end Trig

end ProbabilityTheory
