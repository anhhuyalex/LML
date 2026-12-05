/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound

/-!
# Finite replica averages of a random tilted counting measure

Measurability, continuity, bounded Lp membership and finite-sum linearity for parameter-dependent
finite Gibbs expectations. Neither the energy nor the observable is required to
be Gaussian. Replica types may be empty. No model-specific definition is introduced.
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
  rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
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

/-- **A finite replica average is continuous in a parameter** when the energy and the observable
are: by `integral_pi_count_tilted_smul` it is a finite sum of Gibbs weights times values of the
observable. The observable may take values in any real Banach space, and the state space may be
empty. -/
theorem continuous_integral_pi_count_tilted {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : Type*} [TopologicalSpace T] [Finite α]
    [Fintype R] {g : T → α → ℝ} (hg : ∀ a, Continuous fun p => g p a)
    {Θ : T → (R → α) → E} (hΘ : ∀ σ, Continuous fun p => Θ p σ) :
    Continuous fun p => ∫ σ, Θ p σ ∂(Measure.pi fun _ : R => Measure.count.tilted (g p)) := by
  have := Fintype.ofFinite α
  classical
  simp_rw [integral_pi_count_tilted_smul]
  exact continuous_finsetSum _ fun σ _ => (continuous_finsetProd _ fun r _ =>
    (Real.continuous_exp.comp (hg (σ r))).div
      (continuous_finsetSum _ fun a _ => Real.continuous_exp.comp (hg a)) fun p =>
      (Finset.sum_pos (fun a _ => Real.exp_pos _) ⟨σ r, Finset.mem_univ _⟩).ne').smul (hΘ σ)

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

end MeasureTheory
