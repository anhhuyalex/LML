/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiCountable
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Finite replica averages of a random tilted counting measure

Measurability, bounded Lp membership and finite-sum linearity for parameter-dependent finite Gibbs
expectations. Continuity is in `ForMathlib/Probability/Gibbs/ReplicaAverageContinuity.lean`. Neither
the energy nor the observable is required to be Gaussian. Replica types may be empty. No
model-specific definition is introduced.

The last section treats observables that do not depend on the disorder: such a replica average is
integrable in the disorder (`integrable_integral_pi_count_tilted_det`), and the two- and
three-level averages `𝔼 ⟨·⟩` and `𝔼₀ 𝔼 ⟨·⟩` are linear (`integral_gibbs_finset_sum`,
`integral_nested_gibbs_finset_sum`), monotone (`integral_gibbs_mono`,
`integral_nested_gibbs_mono`) and dominated by the average of a pointwise bound
(`abs_integral_nested_gibbs_le`).
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace MeasureTheory

variable {α R : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Replica average as an explicit sum:** under the `R`-fold product of the Gibbs measure
`count.tilted f`, `∫ Ψ = ∑_σ (∏_r exp (f (σ r)) / Z) • Ψ(σ)`, for an observable `Ψ` valued in any
real Banach space. -/
theorem integral_pi_count_tilted_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Fintype α] [Fintype R] [DecidableEq R] (f : α → ℝ) (Ψ : (R → α) → E) :
    ∫ σ, Ψ σ ∂(Measure.pi fun _ : R => Measure.count.tilted f) =
      ∑ σ : R → α, (∏ r, Real.exp (f (σ r)) / ∑ b, Real.exp (f b)) • Ψ σ := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Measure.real_pi_singleton]
  congr 1
  exact Finset.prod_congr rfl fun r _ => real_count_tilted_singleton f (σ r)

/-- **Replica average as an explicit sum:** under the `R`-fold product of the Gibbs measure
`count.tilted f`, `∫ Ψ = ∑_σ (∏_r exp (f (σ r)) / Z) Ψ(σ)`. The real case of
`integral_pi_count_tilted_smul`. -/
theorem integral_pi_count_tilted [Fintype α] [Fintype R] [DecidableEq R] (f : α → ℝ)
    (Ψ : (R → α) → ℝ) :
    ∫ σ, Ψ σ ∂(Measure.pi fun _ : R => Measure.count.tilted f) =
      ∑ σ : R → α, (∏ r, Real.exp (f (σ r)) / ∑ b, Real.exp (f b)) * Ψ σ :=
  integral_pi_count_tilted_smul f Ψ

/-- **Replica average for a factorized weight.** If `exp (E a) = w a * ψ a`, the `R`-replica Gibbs
average of `Ψ` is `(∑_σ Ψ σ ∏_r w (σ r) ψ (σ r)) / (∑_a w a ψ a) ^ |R|`. -/
theorem integral_pi_count_tilted_eq_sum_div [Fintype α] [Fintype R] [DecidableEq R]
    {E w ψ : α → ℝ} (hE : ∀ a, Real.exp (E a) = w a * ψ a) (Ψ : (R → α) → ℝ) :
    ∫ σ, Ψ σ ∂(Measure.pi fun _ : R => Measure.count.tilted E) =
      (∑ σ : R → α, Ψ σ * ∏ r, (w (σ r) * ψ (σ r))) / (∑ a, w a * ψ a) ^ Fintype.card R := by
  rw [integral_pi_count_tilted, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp_rw [hE]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  ring

section Parameter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The Gibbs weight of a state depends measurably on a random energy. -/
theorem aemeasurable_gibbsWeight [Fintype α] {g : Ω → α → ℝ}
    (hg : ∀ a, AEMeasurable (fun ω => g ω a) μ) (a : α) :
    AEMeasurable (fun ω => Real.exp (g ω a) / ∑ b, Real.exp (g ω b)) μ := by
  simp_rw [div_eq_mul_inv]
  exact (hg a).exp.mul (Finset.aemeasurable_fun_sum _ fun b _ => (hg b).exp).inv

/-- A replica average of a random observable, valued in any real Banach space, against the
Gibbs measure of a random energy is a.e. strongly measurable in the disorder. -/
theorem aestronglyMeasurable_integral_pi_count_tilted {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Finite α] [Fintype R] {g : Ω → α → ℝ}
    (hg : ∀ a, AEMeasurable (fun ω => g ω a) μ) {Θ : Ω → (R → α) → E}
    (hΘ : ∀ σ, AEStronglyMeasurable (fun ω => Θ ω σ) μ) :
    AEStronglyMeasurable
      (fun ω => ∫ σ, Θ ω σ ∂(Measure.pi fun _ : R => Measure.count.tilted (g ω))) μ := by
  have := Fintype.ofFinite α
  classical
  simp_rw [integral_pi_count_tilted_smul]
  exact Finset.aestronglyMeasurable_fun_sum _ fun σ _ =>
    (Finset.aemeasurable_fun_prod _ fun r _ =>
      aemeasurable_gibbsWeight hg (σ r)).aestronglyMeasurable.smul (hΘ σ)

/-- A replica average of a random observable against the Gibbs measure of a random energy is
measurable in the disorder. The observable may take values in any second-countable real Banach
space with its Borel σ-algebra. -/
theorem aemeasurable_integral_pi_count_tilted {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [Finite α] [Fintype R] {g : Ω → α → ℝ}
    (hg : ∀ a, AEMeasurable (fun ω => g ω a) μ) {Θ : Ω → (R → α) → E}
    (hΘ : ∀ σ, AEMeasurable (fun ω => Θ ω σ) μ) :
    AEMeasurable (fun ω => ∫ σ, Θ ω σ ∂(Measure.pi fun _ : R => Measure.count.tilted (g ω))) μ :=
  (aestronglyMeasurable_integral_pi_count_tilted hg fun σ =>
    (hΘ σ).aestronglyMeasurable).aemeasurable

/-- A replica average of a random observable, valued in any real Banach space, against the
Gibbs measure of a random energy is strongly measurable in the disorder. -/
theorem stronglyMeasurable_integral_pi_count_tilted {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Finite α] [Fintype R] {g : Ω → α → ℝ}
    (hg : ∀ a, Measurable fun ω => g ω a) {Θ : Ω → (R → α) → E}
    (hΘ : ∀ σ, StronglyMeasurable fun ω => Θ ω σ) :
    StronglyMeasurable
      fun ω => ∫ σ, Θ ω σ ∂(Measure.pi fun _ : R => Measure.count.tilted (g ω)) := by
  have := Fintype.ofFinite α
  classical
  simp_rw [integral_pi_count_tilted_smul]
  exact Finset.stronglyMeasurable_fun_sum _ fun σ _ =>
    (Finset.measurable_fun_prod _ fun r _ => (hg (σ r)).exp.div
      (Finset.measurable_fun_sum _ fun a _ => (hg a).exp)).stronglyMeasurable.smul (hΘ σ)

/-- The measurable version of `aemeasurable_integral_pi_count_tilted`, for observables valued in
any second-countable real Banach space with its Borel σ-algebra. -/
theorem measurable_integral_pi_count_tilted {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [Finite α] [Fintype R] {g : Ω → α → ℝ}
    (hg : ∀ a, Measurable fun ω => g ω a) {Θ : Ω → (R → α) → E}
    (hΘ : ∀ σ, Measurable fun ω => Θ ω σ) :
    Measurable fun ω => ∫ σ, Θ ω σ ∂(Measure.pi fun _ : R => Measure.count.tilted (g ω)) :=
  (stronglyMeasurable_integral_pi_count_tilted hg fun σ => (hΘ σ).stronglyMeasurable).measurable

end Parameter

/-- An `L^p` envelope for a random finite Gibbs observable, valued in any real Banach space, also
dominates its replica average. The disorder measure need not be finite and the envelope need not
be constant. -/
theorem memLp_integral_pi_count_tilted_of_norm_le {Ω α R E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [Finite α] [Nonempty α] [Fintype R]
    [MeasurableSpace α] [MeasurableSingletonClass α] {p : ℝ≥0∞}
    (f : Ω → α → ℝ) (hf : ∀ a, AEMeasurable (fun ω => f ω a) μ)
    (Φ : Ω → (R → α) → E) (hΦ : ∀ σ, AEStronglyMeasurable (fun ω => Φ ω σ) μ)
    {B : Ω → ℝ} (hB : MemLp B p μ) (hbound : ∀ᵐ ω ∂μ, ∀ σ, ‖Φ ω σ‖ ≤ B ω) :
    MemLp (fun ω => ∫ σ, Φ ω σ
      ∂(Measure.pi fun _ : R => Measure.count.tilted (f ω))) p μ :=
  memLp_integral_of_norm_le
    (κ := fun ω => Measure.pi fun _ : R => Measure.count.tilted (f ω))
    (aestronglyMeasurable_integral_pi_count_tilted hf hΦ) hB
    (hbound.mono fun _ hω => ae_of_all _ fun σ => hω σ)

/-- An `L^p` envelope for a random finite Gibbs observable also dominates its replica
average. The disorder measure need not be finite and the envelope need not be constant. The real
case of `memLp_integral_pi_count_tilted_of_norm_le`. -/
theorem memLp_integral_pi_count_tilted_of_dominated {Ω α R : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Finite α] [Nonempty α] [Fintype R]
    [MeasurableSpace α] [MeasurableSingletonClass α] {p : ℝ≥0∞}
    (f : Ω → α → ℝ) (hf : ∀ a, AEMeasurable (fun ω => f ω a) μ)
    (Φ : Ω → (R → α) → ℝ) (hΦ : ∀ σ, AEMeasurable (fun ω => Φ ω σ) μ)
    {B : Ω → ℝ} (hB : MemLp B p μ) (hbound : ∀ᵐ ω ∂μ, ∀ σ, |Φ ω σ| ≤ B ω) :
    MemLp (fun ω => ∫ σ, Φ ω σ
      ∂(Measure.pi fun _ : R => Measure.count.tilted (f ω))) p μ :=
  memLp_integral_pi_count_tilted_of_norm_le f hf Φ (fun σ => (hΦ σ).aestronglyMeasurable) hB
    (by simpa only [Real.norm_eq_abs] using hbound)

/-- A bounded random finite Gibbs observable has a replica average in every `L^p`
for a finite disorder measure. Energies and observables need only be a.e. measurable. -/
theorem memLp_integral_pi_count_tilted_of_bound {Ω α R : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [Finite α] [Nonempty α] [Fintype R]
    [MeasurableSpace α] [MeasurableSingletonClass α] (p : ℝ≥0∞)
    (f : Ω → α → ℝ) (hf : ∀ a, AEMeasurable (fun ω => f ω a) μ)
    (Φ : Ω → (R → α) → ℝ) (hΦ : ∀ σ, AEMeasurable (fun ω => Φ ω σ) μ)
    (M : ℝ) (hM : ∀ᵐ ω ∂μ, ∀ σ, |Φ ω σ| ≤ M) :
    MemLp (fun ω => ∫ σ, Φ ω σ
      ∂(Measure.pi fun _ : R => Measure.count.tilted (f ω))) p μ :=
  memLp_integral_pi_count_tilted_of_dominated f hf Φ hΦ (memLp_const M) hM

/-- **A bounded replica average is integrable in the disorder.** If the energies and the
observable are measurable in the disorder `ω` and the observable is bounded, then
`ω ↦ ∫ Φ ω d(count.tilted (f ω))^{⊗R}` is integrable for a finite measure. -/
theorem integrable_integral_pi_count_tilted_of_bound {Ω α R : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [Finite α] [Nonempty α] [Fintype R]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : Ω → α → ℝ) (hf : ∀ a, Measurable fun ω => f ω a)
    (Φ : Ω → (R → α) → ℝ) (hΦ : ∀ σ, Measurable fun ω => Φ ω σ) (M : ℝ)
    (hM : ∀ ω σ, |Φ ω σ| ≤ M) :
    Integrable (fun ω => ∫ σ, Φ ω σ ∂(Measure.pi fun _ : R => Measure.count.tilted (f ω))) μ := by
  exact (memLp_integral_pi_count_tilted_of_bound 1 f (fun a => (hf a).aemeasurable)
    Φ (fun σ => (hΦ σ).aemeasurable) M (ae_of_all _ hM)).integrable le_rfl

/-- The replica average of `a - Φ`, for a constant `a` and a function `Φ` of the replicas. -/
theorem integral_integral_const_sub_pi_count_tilted {Ω α R : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Finite α] [Nonempty α] [Fintype R]
    [MeasurableSpace α] [MeasurableSingletonClass α] {f : Ω → α → ℝ}
    (hf : ∀ a, AEMeasurable (fun ω => f ω a) μ) (a : ℝ) (Φ : (R → α) → ℝ) :
    ∫ ω, ∫ σ, (a - Φ σ) ∂(Measure.pi fun _ : R => Measure.count.tilted (f ω)) ∂μ =
      a - ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => Measure.count.tilted (f ω)) ∂μ := by
  have : ∀ ω, IsProbabilityMeasure (Measure.count.tilted (f ω)) := fun ω =>
    isProbabilityMeasure_tilted .of_finite
  obtain ⟨M, hM⟩ := Finite.exists_le fun σ => |Φ σ|
  simp only [integral_sub (integrable_const a) Integrable.of_finite, integral_const, probReal_univ,
    one_smul]
  rw [integral_sub (integrable_const _) ((memLp_integral_pi_count_tilted_of_bound 1 f hf
    (fun _ => Φ) (fun _ => aemeasurable_const) M (ae_of_all _ fun _ => hM)).integrable le_rfl)]
  simp

/-- **A finite sum of dominated replica averages can be integrated termwise in the disorder.**
The observables may take values in any real Banach space. Energies and observables need only be
a.e. (strongly) measurable, each observable having an integrable envelope; the disorder measure is
arbitrary. -/
theorem integral_integral_pi_count_tilted_finset_sum_of_norm_le {Ω α R ι E : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [Finite α] [Nonempty α] [Fintype R]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : Ω → α → ℝ) (hf : ∀ a, AEMeasurable (fun ω => f ω a) μ) (t : Finset ι)
    (Φ : ι → Ω → (R → α) → E)
    (hΦ : ∀ i ∈ t, ∀ σ, AEStronglyMeasurable (fun ω => Φ i ω σ) μ)
    {B : ι → Ω → ℝ} (hB : ∀ i ∈ t, Integrable (B i) μ)
    (hbound : ∀ i ∈ t, ∀ᵐ ω ∂μ, ∀ σ, ‖Φ i ω σ‖ ≤ B i ω) :
    ∫ ω, ∫ σ, ∑ i ∈ t, Φ i ω σ ∂(Measure.pi fun _ : R => Measure.count.tilted (f ω)) ∂μ =
      ∑ i ∈ t, ∫ ω, ∫ σ, Φ i ω σ ∂(Measure.pi fun _ : R => Measure.count.tilted (f ω)) ∂μ :=
  integral_integral_finset_sum_dep μ
    (fun ω => Measure.pi fun _ : R => Measure.count.tilted (f ω)) t Φ
    (fun _ _ _ => Integrable.of_finite)
    fun i hi => memLp_one_iff_integrable.1 <| memLp_integral_pi_count_tilted_of_norm_le f hf
      (Φ i) (hΦ i hi) (memLp_one_iff_integrable.2 (hB i hi)) (hbound i hi)

/-- **A finite sum of dominated replica averages can be integrated termwise in the disorder.**
Energies and observables need only be a.e. measurable, each observable having an integrable
envelope; the disorder measure is arbitrary. The real case of
`integral_integral_pi_count_tilted_finset_sum_of_norm_le`. -/
theorem integral_integral_pi_count_tilted_finset_sum_of_dominated {Ω α R ι : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [Finite α] [Nonempty α] [Fintype R]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : Ω → α → ℝ) (hf : ∀ a, AEMeasurable (fun ω => f ω a) μ) (t : Finset ι)
    (Φ : ι → Ω → (R → α) → ℝ) (hΦ : ∀ i ∈ t, ∀ σ, AEMeasurable (fun ω => Φ i ω σ) μ)
    {B : ι → Ω → ℝ} (hB : ∀ i ∈ t, Integrable (B i) μ)
    (hbound : ∀ i ∈ t, ∀ᵐ ω ∂μ, ∀ σ, |Φ i ω σ| ≤ B i ω) :
    ∫ ω, ∫ σ, ∑ i ∈ t, Φ i ω σ ∂(Measure.pi fun _ : R => Measure.count.tilted (f ω)) ∂μ =
      ∑ i ∈ t, ∫ ω, ∫ σ, Φ i ω σ ∂(Measure.pi fun _ : R => Measure.count.tilted (f ω)) ∂μ :=
  integral_integral_pi_count_tilted_finset_sum_of_norm_le f hf t Φ
    (fun i hi σ => (hΦ i hi σ).aestronglyMeasurable) hB
    fun i hi => by simpa only [Real.norm_eq_abs] using hbound i hi

/-- **A finite sum of bounded replica averages can be integrated termwise in the disorder.** -/
theorem integral_integral_pi_count_tilted_finset_sum {Ω α R ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [Finite α] [Nonempty α] [Fintype R]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : Ω → α → ℝ) (hf : ∀ a, Measurable fun ω => f ω a) (t : Finset ι)
    (Φ : ι → Ω → (R → α) → ℝ) (hΦ : ∀ i σ, Measurable fun ω => Φ i ω σ) (M : ℝ)
    (hM : ∀ i ω σ, |Φ i ω σ| ≤ M) :
    ∫ ω, ∫ σ, ∑ i ∈ t, Φ i ω σ ∂(Measure.pi fun _ : R => Measure.count.tilted (f ω)) ∂μ =
      ∑ i ∈ t, ∫ ω, ∫ σ, Φ i ω σ ∂(Measure.pi fun _ : R => Measure.count.tilted (f ω)) ∂μ :=
  integral_integral_pi_count_tilted_finset_sum_of_dominated f
    (fun a => (hf a).aemeasurable) t Φ (fun i _ σ => (hΦ i σ).aemeasurable)
    (B := fun _ _ => M) (fun _ _ => integrable_const M)
    fun i _ => ae_of_all _ (hM i)

/-- **Additivity of the bounded replica average in the disorder.** -/
theorem integral_integral_pi_count_tilted_add {Ω α R : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [Finite α] [Nonempty α] [Fintype R]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : Ω → α → ℝ) (hf : ∀ a, Measurable fun ω => f ω a) (Φ Ψ : Ω → (R → α) → ℝ)
    (hΦ : ∀ σ, Measurable fun ω => Φ ω σ) (hΨ : ∀ σ, Measurable fun ω => Ψ ω σ)
    (M : ℝ) (hMΦ : ∀ ω σ, |Φ ω σ| ≤ M) (hMΨ : ∀ ω σ, |Ψ ω σ| ≤ M) :
    ∫ ω, ∫ σ, (Φ ω σ + Ψ ω σ) ∂(Measure.pi fun _ : R => Measure.count.tilted (f ω)) ∂μ =
      (∫ ω, ∫ σ, Φ ω σ ∂(Measure.pi fun _ : R => Measure.count.tilted (f ω)) ∂μ) +
      ∫ ω, ∫ σ, Ψ ω σ ∂(Measure.pi fun _ : R => Measure.count.tilted (f ω)) ∂μ := by
  have h := integral_integral_pi_count_tilted_finset_sum (μ := μ) f hf Finset.univ
    (fun b : Bool => bif b then Φ else Ψ) (fun b => by cases b <;> assumption) M
    (fun b => by cases b <;> assumption)
  simpa only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] using h

/-! ### Deterministic observables and linearity of nested replica averages -/

/-- A replica average is bounded by any bound on the observable. -/
theorem abs_integral_pi_count_tilted_le [Finite α] [Nonempty α] [Fintype R] (f : α → ℝ)
    {Ψ : (R → α) → ℝ} {C : ℝ}
    (hΨ : ∀ σ, |Ψ σ| ≤ C) : |∫ σ, Ψ σ ∂(Measure.pi fun _ : R => Measure.count.tilted f)| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : R => Measure.count.tilted f)
    (f := Ψ) (C := C) (ae_of_all _ hΨ)
  simpa using h

/-- A replica average of a deterministic observable is integrable in the disorder. -/
theorem integrable_integral_pi_count_tilted_det {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Finite α] [Fintype R] [IsFiniteMeasure P] {g : α → Ω → ℝ}
    (hg : ∀ a, AEMeasurable (fun ω => g a ω) P)
    (Θ : (R → α) → ℝ) :
    Integrable (fun ω => ∫ σ, Θ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => g a ω))
      P := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp_rw [Subsingleton.elim (Measure.count.tilted _) (0 : Measure α)]
    exact integrable_const _
  have := Fintype.ofFinite α
  obtain ⟨M, hM⟩ : ∃ M, ∀ σ, |Θ σ| ≤ M :=
    (Set.finite_range fun σ => |Θ σ|).bddAbove.imp fun M hM σ => hM ⟨σ, rfl⟩
  exact Integrable.of_bound (aemeasurable_integral_pi_count_tilted (R := R)
    (g := fun ω a => g a ω) (Θ := fun _ σ => Θ σ) hg (fun _ => aemeasurable_const)
    |>.aestronglyMeasurable) M (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact abs_integral_pi_count_tilted_le _ hM)

/-- The inner average of a nested replica Gibbs average is integrable over the middle disorder,
for every value of the outer disorder. -/
theorem integrable_integral_nested_gibbs_inner {Ω₀ Ω : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] {R α : Type*} [Fintype R] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (E : Ω₀ → Ω → α → ℝ)
    (hE : ∀ a, Measurable (fun x : Ω₀ × Ω => E x.1 x.2 a)) (G : (R → α) → ℝ) (η : Ω₀) :
    Integrable (fun ω => ∫ τ, G τ ∂(Measure.pi fun _ : R => Measure.count.tilted (E η ω))) P :=
  integrable_integral_pi_count_tilted_det (P := P) (g := fun (a : α) (ω : Ω) => E η ω a)
    (fun a => ((hE a).comp measurable_prodMk_left).aemeasurable) G

/-- The middle average of a nested replica Gibbs average is integrable over the outer disorder. -/
theorem integrable_integral_integral_nested_gibbs {Ω₀ Ω : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] (P₀ : Measure Ω₀) [IsFiniteMeasure P₀] (P : Measure Ω)
    [IsFiniteMeasure P] {R α : Type*} [Fintype R] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (E : Ω₀ → Ω → α → ℝ)
    (hE : ∀ a, Measurable (fun x : Ω₀ × Ω => E x.1 x.2 a)) (G : (R → α) → ℝ) :
    Integrable (fun η => ∫ ω, ∫ τ, G τ
      ∂(Measure.pi fun _ : R => Measure.count.tilted (E η ω)) ∂P) P₀ :=
  (integrable_integral_pi_count_tilted_det (P := P₀.prod P)
    (g := fun (a : α) (x : Ω₀ × Ω) => E x.1 x.2 a) (fun a => (hE a).aemeasurable)
    G).integral_prod_left

/-- **Linearity of a two-level replica average.**  The disorder average of the Gibbs average of a
finite combination of observables is the combination of the averages.  The energies need only be
a.e. measurable in the disorder. -/
theorem integral_gibbs_finset_sum {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsFiniteMeasure P₀] {R α ι : Type*} [Fintype R] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (E : Ω₀ → α → ℝ)
    (hE : ∀ a, AEMeasurable (fun η => E η a) P₀) (s : Finset ι) (c : ι → ℝ)
    (G : ι → (R → α) → ℝ) :
    ∫ η, ∫ τ, ∑ j ∈ s, c j * G j τ ∂(Measure.pi fun _ : R => Measure.count.tilted (E η)) ∂P₀ =
      ∑ j ∈ s, c j * ∫ η, ∫ τ, G j τ
        ∂(Measure.pi fun _ : R => Measure.count.tilted (E η)) ∂P₀ := by
  have h3 (j : ι) : Integrable (fun η => ∫ τ, G j τ
      ∂(Measure.pi fun _ : R => Measure.count.tilted (E η))) P₀ :=
    integrable_integral_pi_count_tilted_det (g := fun (a : α) (η : Ω₀) => E η a) hE (G j)
  have e1 (η : Ω₀) : ∫ τ, ∑ j ∈ s, c j * G j τ
        ∂(Measure.pi fun _ : R => Measure.count.tilted (E η)) =
      ∑ j ∈ s, c j * ∫ τ, G j τ ∂(Measure.pi fun _ : R => Measure.count.tilted (E η)) := by
    rw [integral_finsetSum _ fun j _ => Integrable.of_finite.const_mul (c j)]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  simp_rw [e1]
  rw [integral_finsetSum _ fun j _ => (h3 j).const_mul (c j)]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _


/-- **Monotonicity of a two-level replica average.** -/
theorem integral_gibbs_mono {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsFiniteMeasure P₀] {R α : Type*} [Fintype R] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (E : Ω₀ → α → ℝ) (hE : ∀ a, AEMeasurable (fun η => E η a) P₀)
    {G H : (R → α) → ℝ} (hGH : ∀ τ, G τ ≤ H τ) :
    ∫ η, ∫ τ, G τ ∂(Measure.pi fun _ : R => Measure.count.tilted (E η)) ∂P₀ ≤
      ∫ η, ∫ τ, H τ ∂(Measure.pi fun _ : R => Measure.count.tilted (E η)) ∂P₀ :=
  integral_mono (integrable_integral_pi_count_tilted_det (g := fun a η => E η a) hE G)
    (integrable_integral_pi_count_tilted_det (g := fun a η => E η a) hE H)
    fun _ => integral_mono Integrable.of_finite Integrable.of_finite hGH

/-- **A nested replica average is one average over the product disorder:** averaging over `ω` and
then over `η` is averaging over `(η, ω)` with law `P₀ ⊗ P` (Fubini's theorem). The statements for
nested averages below are the statements for one disorder integral, read on the product space. -/
theorem integral_prod_integral_pi_count_tilted {Ω₀ Ω : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] (P₀ : Measure Ω₀) [IsFiniteMeasure P₀] (P : Measure Ω) [IsFiniteMeasure P]
    {R α : Type*} [Fintype R] [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (E : Ω₀ → Ω → α → ℝ) (hE : ∀ a, Measurable (fun x : Ω₀ × Ω => E x.1 x.2 a))
    (G : (R → α) → ℝ) :
    ∫ x : Ω₀ × Ω, ∫ τ, G τ ∂(Measure.pi fun _ : R => Measure.count.tilted (E x.1 x.2))
        ∂(P₀.prod P) =
      ∫ η, ∫ ω, ∫ τ, G τ ∂(Measure.pi fun _ : R => Measure.count.tilted (E η ω)) ∂P ∂P₀ :=
  integral_prod _ (integrable_integral_pi_count_tilted_det (P := P₀.prod P)
    (g := fun a (x : Ω₀ × Ω) => E x.1 x.2 a) (fun a => (hE a).aemeasurable) G)

/-- **Linearity of a nested replica average.** The three-level average of a finite combination of
observables is the combination of the averages. -/
theorem integral_nested_gibbs_finset_sum {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    (P₀ : Measure Ω₀) [IsFiniteMeasure P₀] (P : Measure Ω) [IsFiniteMeasure P]
    {R α ι : Type*} [Fintype R] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (E : Ω₀ → Ω → α → ℝ)
    (hE : ∀ a, Measurable (fun x : Ω₀ × Ω => E x.1 x.2 a)) (s : Finset ι) (c : ι → ℝ)
    (G : ι → (R → α) → ℝ) :
    ∫ η, ∫ ω, ∫ τ, ∑ j ∈ s, c j * G j τ ∂(Measure.pi fun _ : R => Measure.count.tilted (E η ω))
        ∂P ∂P₀ =
      ∑ j ∈ s, c j * ∫ η, ∫ ω, ∫ τ, G j τ
        ∂(Measure.pi fun _ : R => Measure.count.tilted (E η ω)) ∂P ∂P₀ := by
  simp only [← integral_prod_integral_pi_count_tilted P₀ P E hE]
  exact integral_gibbs_finset_sum (P₀.prod P) (fun x => E x.1 x.2)
    (fun a => (hE a).aemeasurable) s c G

/-- Two nested Gibbs averages with a relative factor: `⟨F - c G⟩ = ⟨F⟩ - c ⟨G⟩`. -/
theorem integral_nested_gibbs_sub_mul {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    (P₀ : Measure Ω₀) [IsFiniteMeasure P₀] (P : Measure Ω) [IsFiniteMeasure P]
    {R α : Type*} [Fintype R] [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (E : Ω₀ → Ω → α → ℝ) (hE : ∀ a, Measurable (fun x : Ω₀ × Ω => E x.1 x.2 a)) (c : ℝ)
    (F G : (R → α) → ℝ) :
    ∫ η, ∫ ω, ∫ τ, (F τ - c * G τ) ∂(Measure.pi fun _ : R => Measure.count.tilted (E η ω))
        ∂P ∂P₀ =
      ∫ η, ∫ ω, ∫ τ, F τ ∂(Measure.pi fun _ : R => Measure.count.tilted (E η ω)) ∂P ∂P₀ -
        c * ∫ η, ∫ ω, ∫ τ, G τ
          ∂(Measure.pi fun _ : R => Measure.count.tilted (E η ω)) ∂P ∂P₀ := by
  simpa [← sub_eq_add_neg] using integral_nested_gibbs_finset_sum P₀ P E hE Finset.univ
    (fun u : Bool => if u then 1 else -c) fun u => if u then F else G

/-- **Monotonicity of a nested replica average.** -/
theorem integral_nested_gibbs_mono {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    (P₀ : Measure Ω₀) [IsFiniteMeasure P₀] (P : Measure Ω) [IsFiniteMeasure P]
    {R α : Type*} [Fintype R] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (E : Ω₀ → Ω → α → ℝ)
    (hE : ∀ a, Measurable (fun x : Ω₀ × Ω => E x.1 x.2 a)) {G H : (R → α) → ℝ}
    (hGH : ∀ τ, G τ ≤ H τ) :
    ∫ η, ∫ ω, ∫ τ, G τ ∂(Measure.pi fun _ : R => Measure.count.tilted (E η ω)) ∂P ∂P₀ ≤
      ∫ η, ∫ ω, ∫ τ, H τ ∂(Measure.pi fun _ : R => Measure.count.tilted (E η ω)) ∂P ∂P₀ := by
  simp only [← integral_prod_integral_pi_count_tilted P₀ P E hE]
  exact integral_gibbs_mono (P₀.prod P) (fun x => E x.1 x.2) (fun a => (hE a).aemeasurable) hGH

/-- **Domination of a nested replica average.** A pointwise bound `|G| ≤ H` on an observable of
`R` replicas passes through the Gibbs average of any measurable random energy, with an arbitrary
base disorder `P₀` and the cavity Gaussian disorder `ω`. -/
theorem abs_integral_nested_gibbs_le {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    (P₀ : Measure Ω₀) [IsFiniteMeasure P₀] (P : Measure Ω) [IsFiniteMeasure P]
    {R α : Type*} [Fintype R] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (E : Ω₀ → Ω → α → ℝ)
    (hE : ∀ a, Measurable (fun x : Ω₀ × Ω => E x.1 x.2 a)) {G H : (R → α) → ℝ}
    (hGH : ∀ τ, |G τ| ≤ H τ) :
    |∫ η, ∫ ω, ∫ τ, G τ ∂(Measure.pi fun _ : R => Measure.count.tilted (E η ω)) ∂P ∂P₀| ≤
      ∫ η, ∫ ω, ∫ τ, H τ ∂(Measure.pi fun _ : R => Measure.count.tilted (E η ω)) ∂P ∂P₀ := by
  exact abs_integral_integral_integral_le P₀ P
    (fun η ω => Measure.pi fun _ : R => Measure.count.tilted (E η ω))
    (G := fun _ _ τ => G τ) (H := fun _ _ τ => H τ) (fun _ _ τ => hGH τ)
    (fun _ _ => Integrable.of_finite) (integrable_integral_nested_gibbs_inner P E hE H)
    (integrable_integral_integral_nested_gibbs P₀ P E hE H)

/-- **Linearity of the averaged replica average for observables that depend on the disorder through
a bounded parameter.** Let `m ω` be a measurable function of the disorder with values in a compact
set (a vector of Gibbs means, for example), and let each `P i · σ` be continuous. Then finite linear
combinations of the observables `P i (m ω) σ` can be averaged termwise. -/
theorem integral_integral_pi_count_tilted_sum_mul_comp {Ω α R ι E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [Finite α] [Nonempty α] [Fintype R]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (f : Ω → α → ℝ) (hf : ∀ a, Measurable fun ω => f ω a) {m : Ω → E} (hm : Measurable m)
    {K : Set E} (hK : IsCompact K) (hmK : ∀ ω, m ω ∈ K) (t : Finset ι) (w : ι → ℝ)
    (P : ι → E → (R → α) → ℝ) (hP : ∀ i σ, Continuous fun x => P i x σ) :
    ∫ ω, ∫ σ, ∑ i ∈ t, w i * P i (m ω) σ ∂(Measure.pi fun _ : R => Measure.count.tilted (f ω)) ∂μ =
      ∑ i ∈ t, w i * ∫ ω, ∫ σ, P i (m ω) σ
        ∂(Measure.pi fun _ : R => Measure.count.tilted (f ω)) ∂μ := by
  have hint (i : ι) : Integrable (fun ω => ∫ σ, P i (m ω) σ
      ∂(Measure.pi fun _ : R => Measure.count.tilted (f ω))) μ := by
    choose B hB using fun σ => hK.exists_bound_of_continuousOn (hP i σ).continuousOn
    obtain ⟨M, hM⟩ := Finite.exists_le B
    exact integrable_integral_pi_count_tilted_of_bound f hf (fun ω => P i (m ω))
      (fun σ => (hP i σ).measurable.comp hm) M fun ω σ => (hB σ _ (hmK ω)).trans (hM σ)
  have hinner (ω : Ω) := integral_finsetSum (μ := Measure.pi fun _ : R =>
    Measure.count.tilted (f ω)) t (f := fun i σ => w i * P i (m ω) σ) fun _ _ =>
      Integrable.of_finite
  simp_rw [hinner, integral_const_mul]
  rw [integral_finsetSum _ fun i _ => (hint i).const_mul _]
  simp_rw [integral_const_mul]

end MeasureTheory
