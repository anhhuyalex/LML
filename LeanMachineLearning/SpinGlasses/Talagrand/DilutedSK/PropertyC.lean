/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Disorder
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PureState
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RareEvent
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegralRatio
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanLeTail
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MulExpMoment
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Subtype
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.FinsetTelescope
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSubtypeProd
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Compound
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.EnergyDecomposition
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSwap

/-!
# The diluted SK model: Property `C` and the induction step (Proposition 6.2.6)

Talagrand's Property `C(N, γ₀, B, B*)` (Definition 6.2.1) is an approximate independence
property of the Gibbs measure: for two functions `f ≥ 0` and `f'` of `n` replicas that depend on
`k` sites, with `|f'| ≤ Q f` and `f'` changing sign when two replicas are swapped at one site `i`,

`E |⟨f'⟩ / ⟨f⟩| ≤ (k B + B*) Q / N`.

The disorder is the per-clause representation of `DilutedSK/Model.lean`: every clause (a
`p`-subset of the sites) carries an independent Poisson count of mean `λ` and i.i.d. parameters of
law `ν`, so that `γ = λ binom(N - 1, p - 1)` is the mean number of terms through a given site. The
property quantifies over all finite linearly ordered site types of size `N` (so the cavity system
on the sites `≠ i` is again covered), all finite replica types, and all rates with `γ ≤ γ₀`. The
functions `f` are measurable and bounded (on Talagrand's `Σ_N^n` every function is), and Gibbs
averages enter only through the ratio `⟨f'⟩ / ⟨f⟩` of unnormalized integrals.

## Main declarations

* `SpinGlasses.DilutedPropertyC`: Property `C(N, γ₀, B, B*)`, Definition 6.2.1;
  `DilutedPropertyC.integral_abs_gibbs_ratio_le_of_finite` drops the measurability and
  boundedness hypotheses on a finite spin space.
* `SpinGlasses.abs_gibbs_ratio_le`, `SpinGlasses.integral_abs_gibbs_ratio_le`: the crude bound
  (6.23), for any measure and without integrability hypotheses.
* `SpinGlasses.integral_abs_gibbs_ratio_eq_cavity`: the cavity form (6.22) of `E |⟨f'⟩ / ⟨f⟩|`.
* `SpinGlasses.DilutedBanachPropertyC.integral_norm_gibbs_ratio_le_of_piecewise_swap`: Property
  `C` for a function that changes sign when the replicas are swapped at all sites of a set.
* `SpinGlasses.integral_abs_cavity_ratio_le_of_propertyC`: the induction hypothesis applied off the
  rare event, through Lemmas 6.2.4, 6.2.5 and the decomposition (6.31).
* `SpinGlasses.integral_abs_gibbs_ratio_le_of_propertyC`: Proposition 6.2.6, without the book's
  second rare event `Ω₂` and with the Poisson expectation `E r² V^{r - 1}` in closed form.

The moment facts `E e^{4S} < ∞`, `1 ≤ E e^{4S} ≤ 1 + 4 E S e^{4S}` are model-free and live in
`ForMathlib/MeasureTheory/Integral/Moment/MulExpMoment.lean`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.2,
  Definition 6.2.1, (6.22)–(6.27), Proposition 6.2.6.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal


namespace SpinGlasses

universe u v w

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]

/-- **Property `C(N, γ₀, B, B*)` for functions with values in a real Banach space `E`**
(Talagrand, Definition 6.2.1 for `E = ℝ`; Theorem 6.6.3 needs `E = L¹(λ)`). For every site type `ι`
of size `N`, every finite replica type `κ`, and every rate `λ` with
`γ = λ binom(N - 1, p - 1) ≤ γ₀`: if `f ≥ 0` is measurable and bounded, `f'` is strongly measurable
with values in `E`, both depend only on the sites of `K`, `f'` changes sign when the replicas `a`
and `b` are swapped at the site `i`, and `‖f'‖ ≤ Q f`, then `E ‖⟨f'⟩ / ⟨f⟩‖ ≤ (|K| B + B*) Q / N`.
Here `⟨·⟩` is the unnormalized replica Gibbs integral for the disorder `ω` (clause counts
`(ω I).1`, parameters `(ω I).2`), and `E` is over i.i.d. clauses with law `Po(λ) ⊗ ν^ℕ`. -/
def DilutedBanachPropertyC (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (θ : T → (Fin p → X) → ℝ) (ν : Measure T) (η : Measure X) (N : ℕ)
    (γ₀ B B' : ℝ) : Prop :=
  ∀ (ι : Type u) [Fintype ι] [LinearOrder ι], Fintype.card ι = N →
  ∀ (κ : Type v) [Fintype κ] [DecidableEq κ] (lam : ℝ≥0),
    (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀ →
  ∀ (K : Finset ι) (i : ι) (a b : κ) {f : (ι → κ → X) → ℝ} {f' : (ι → κ → X) → E} {Q : ℝ},
    0 ≤ Q → Measurable f → (∃ M, ∀ σ, f σ ≤ M) → (∀ σ, 0 ≤ f σ) → StronglyMeasurable f' →
    (∀ σ σ', (∀ j ∈ K, σ j = σ' j) → f σ = f σ') →
    (∀ σ σ', (∀ j ∈ K, σ j = σ' j) → f' σ = f' σ') →
    (∀ σ, f' (Function.update σ i (σ i ∘ Equiv.swap a b)) = -f' σ) →
    (∀ σ, ‖f' σ‖ ≤ Q * f σ) →
    ∫ ω, ‖(∫ σ, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) • f σ ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η)⁻¹ •
        ∫ σ, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) • f' σ ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η‖
      ∂dilutedDisorder ι p ν lam ≤
      (K.card * B + B') * Q / N

/-- **Property `C(N, γ₀, B, B*)`** (Talagrand, Definition 6.2.1). For every site type `ι` of size
`N`, every finite replica type `κ`, and every rate `λ` with `γ = λ binom(N - 1, p - 1) ≤ γ₀`: if
`f ≥ 0` is measurable and bounded, `f'` is measurable, both depend only on the sites of `K`, `f'`
changes sign when the replicas `a` and `b` are swapped at the site `i`, and `|f'| ≤ Q f`, then
`E |⟨f'⟩ / ⟨f⟩| ≤ (|K| B + B*) Q / N`. Here `⟨·⟩` is the unnormalized replica Gibbs integral for
the disorder `ω` (clause counts `(ω I).1`, parameters `(ω I).2`), and `E` is over i.i.d. clauses
with law `Po(λ) ⊗ ν^ℕ`. It is the case `E = ℝ` of `DilutedBanachPropertyC`
(`dilutedPropertyC_iff_dilutedBanachPropertyC_real`). -/
def DilutedPropertyC (p : ℕ) (θ : T → (Fin p → X) → ℝ) (ν : Measure T) (η : Measure X)
    (N : ℕ) (γ₀ B B' : ℝ) : Prop :=
  ∀ (ι : Type u) [Fintype ι] [LinearOrder ι], Fintype.card ι = N →
  ∀ (κ : Type v) [Fintype κ] [DecidableEq κ] (lam : ℝ≥0),
    (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀ →
  ∀ (K : Finset ι) (i : ι) (a b : κ) {f f' : (ι → κ → X) → ℝ} {Q : ℝ}, 0 ≤ Q →
    Measurable f → (∃ M, ∀ σ, f σ ≤ M) → (∀ σ, 0 ≤ f σ) → Measurable f' →
    (∀ σ σ', (∀ j ∈ K, σ j = σ' j) → f σ = f σ') →
    (∀ σ σ', (∀ j ∈ K, σ j = σ' j) → f' σ = f' σ') →
    (∀ σ, f' (Function.update σ i (σ i ∘ Equiv.swap a b)) = -f' σ) →
    (∀ σ, |f' σ| ≤ Q * f σ) →
    ∫ ω, |(∫ σ, f' σ * exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η) /
        ∫ σ, f σ * exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η|
      ∂dilutedDisorder ι p ν lam ≤
      (K.card * B + B') * Q / N

/-- **Property `C` is Property `C` for real-valued `f'`.** The scalar Property `C` of Definition
6.2.1 is `DilutedBanachPropertyC` for `E = ℝ`: `‖·‖ = |·|`, `x • y = x * y` and the inverse is the
division. (The converse direction is the content of the vector-valued Theorem 6.2.2.) -/
theorem dilutedPropertyC_iff_dilutedBanachPropertyC_real {p : ℕ} {θ : T → (Fin p → X) → ℝ}
    {ν : Measure T} {η : Measure X} {N : ℕ} {γ₀ B B' : ℝ} :
    DilutedPropertyC.{u, v} p θ ν η N γ₀ B B' ↔
      DilutedBanachPropertyC.{u, v, 0} ℝ p θ ν η N γ₀ B B' := by
  refine forall_congr' fun ι => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun κ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun lam => forall_congr' fun _ => forall_congr' fun K => forall_congr' fun i =>
    forall_congr' fun a => forall_congr' fun b => ?_
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    intro f f' Q hQ hfm hb hf0 hf'm hfK hf'K hf'i hf'
  · simpa only [smul_eq_mul, Real.norm_eq_abs, inv_mul_eq_div, mul_comm (exp _)] using
      h hQ hfm hb hf0 hf'm.measurable hfK hf'K hf'i hf'
  · simpa only [smul_eq_mul, Real.norm_eq_abs, inv_mul_eq_div, mul_comm (exp _)] using
      h hQ hfm hb hf0 hf'm.stronglyMeasurable hfK hf'K hf'i hf'

/-- **Property `C` on a finite spin space.** For a finite spin space with measurable singletons
(Talagrand's `Σ_N^n`: Ising spins), every function of the configurations is measurable and
bounded, so Property `C` applies to every pair `f ≥ 0`, `f'` as in Definition 6.2.1. -/
theorem DilutedPropertyC.integral_abs_gibbs_ratio_le_of_finite [Finite X]
    [MeasurableSingletonClass X] {p : ℕ} {θ : T → (Fin p → X) → ℝ} {ν : Measure T}
    {η : Measure X} {N : ℕ} {γ₀ B B' : ℝ} (h : DilutedPropertyC.{u, v} p θ ν η N γ₀ B B')
    {ι : Type u} [Fintype ι] [LinearOrder ι] (hN : Fintype.card ι = N) {κ : Type v} [Fintype κ]
    [DecidableEq κ] (lam : ℝ≥0) (hlam : (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀) (K : Finset ι)
    (i : ι) (a b : κ) {f f' : (ι → κ → X) → ℝ} {Q : ℝ} (hQ : 0 ≤ Q) (hf0 : ∀ σ, 0 ≤ f σ)
    (hfK : ∀ σ σ', (∀ j ∈ K, σ j = σ' j) → f σ = f σ')
    (hf'K : ∀ σ σ', (∀ j ∈ K, σ j = σ' j) → f' σ = f' σ')
    (hf'i : ∀ σ, f' (Function.update σ i (σ i ∘ Equiv.swap a b)) = -f' σ)
    (hf' : ∀ σ, |f' σ| ≤ Q * f σ) :
    ∫ ω, |(∫ σ, f' σ * exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η) /
        ∫ σ, f σ * exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η|
      ∂dilutedDisorder ι p ν lam ≤
      (K.card * B + B') * Q / N := by
  obtain ⟨M, hM⟩ := (Set.finite_range f).bddAbove
  exact h ι hN κ lam hlam K i a b hQ (measurable_of_countable f) ⟨M, fun σ => hM ⟨σ, rfl⟩⟩ hf0
    (measurable_of_countable f') hfK hf'K hf'i hf'

section Integrability

variable {ι κ E : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

omit [MeasurableSpace T] in
/-- A bounded function times the replica Boltzmann factor is integrable for any finite measure:
the energy of a fixed disorder is bounded. -/
theorem integrable_mul_exp_sum_dilutedEnergy (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : ∀ t, Measurable (θ t)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {G : α → ℝ}
    {y : α → ι → κ → X} (hG : AEStronglyMeasurable G μ) (hy : Measurable y) {M : ℝ}
    (hGb : ∀ x, |G x| ≤ M) :
    Integrable (fun x => G x * exp (∑ l, dilutedEnergy p θ r t fun j => y x j l)) μ := by
  simpa only [smul_eq_mul, mul_comm] using
    integrable_smul_exp_sum_dilutedEnergy p hθm hθ r t (g := fun _ => 1) (c := M)
      (integrable_const 1) hG hy fun x => by simpa using hGb x

omit [MeasurableSpace T] in
/-- **The crude bound (6.23).** If `‖f'‖ ≤ Q f` with `Q ≥ 0`, then `‖⟨f'⟩ / ⟨f⟩‖ ≤ Q` for every
disorder and every measure on the configurations. No measurability, boundedness or integrability
is needed: if `f ℰ` is not integrable, its integral is `0` and so is the ratio. -/
theorem norm_gibbs_ratio_le (p : ℕ) (θ : T → (Fin p → X) → ℝ) (μ : Measure (ι → κ → X))
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    {f : (ι → κ → X) → ℝ} {f' : (ι → κ → X) → E} {Q : ℝ} (hQ : 0 ≤ Q)
    (hf' : ∀ σ, ‖f' σ‖ ≤ Q * f σ) :
    ‖(∫ σ, exp (∑ l, dilutedEnergy p θ r t fun j => σ j l) • f σ ∂μ)⁻¹ •
      ∫ σ, exp (∑ l, dilutedEnergy p θ r t fun j => σ j l) • f' σ ∂μ‖ ≤ Q :=
  norm_inv_integral_smul_integral_le hQ <| .of_forall fun σ => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _), smul_eq_mul]
    calc _ ≤ exp (∑ l, dilutedEnergy p θ r t fun j => σ j l) * (Q * f σ) :=
          mul_le_mul_of_nonneg_left (hf' σ) (exp_pos _).le
      _ = _ := by ring

omit [MeasurableSpace T] in
/-- The real form of `norm_gibbs_ratio_le`. -/
theorem abs_gibbs_ratio_le (p : ℕ) (θ : T → (Fin p → X) → ℝ) (μ : Measure (ι → κ → X))
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    {f f' : (ι → κ → X) → ℝ} {Q : ℝ} (hQ : 0 ≤ Q) (hf' : ∀ σ, |f' σ| ≤ Q * f σ) :
    |(∫ σ, f' σ * exp (∑ l, dilutedEnergy p θ r t fun j => σ j l) ∂μ) /
      ∫ σ, f σ * exp (∑ l, dilutedEnergy p θ r t fun j => σ j l) ∂μ| ≤ Q := by
  simpa only [smul_eq_mul, Real.norm_eq_abs, inv_mul_eq_div, mul_comm (exp _)] using
    norm_gibbs_ratio_le (E := ℝ) p θ μ r t hQ hf'

/-- The ratio `‖⟨f'⟩ / ⟨f⟩‖` is an integrable function of the disorder, bounded by `Q`. -/
theorem integrable_norm_gibbs_ratio (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : Measurable (Function.uncurry θ))
    (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T))) [IsFiniteMeasure P]
    (μ : Measure (ι → κ → X)) [SFinite μ] {f : (ι → κ → X) → ℝ} {f' : (ι → κ → X) → E} {Q : ℝ}
    (hQ : 0 ≤ Q) (hfm : Measurable f) (hf'm : StronglyMeasurable f')
    (hf' : ∀ σ, ‖f' σ‖ ≤ Q * f σ) :
    Integrable (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      ‖(∫ σ, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) • f σ ∂μ)⁻¹ •
        ∫ σ, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) • f' σ ∂μ‖) P :=
  (integrable_const Q).mono' ((((stronglyMeasurable_integral_smul_exp_dilutedEnergy p hθm
    hfm.stronglyMeasurable μ).measurable.inv.stronglyMeasurable).smul
    (stronglyMeasurable_integral_smul_exp_dilutedEnergy p hθm hf'm μ)).norm.aestronglyMeasurable)
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_norm]
      exact norm_gibbs_ratio_le p θ μ _ _ hQ hf')

/-- The ratio `|⟨f'⟩ / ⟨f⟩|` is an integrable function of the disorder, bounded by `Q`. -/
theorem integrable_abs_gibbs_ratio (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : Measurable (Function.uncurry θ))
    (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T))) [IsFiniteMeasure P]
    (μ : Measure (ι → κ → X)) [SFinite μ] {f f' : (ι → κ → X) → ℝ} {Q : ℝ}
    (hQ : 0 ≤ Q) (hfm : Measurable f) (hf'm : Measurable f') (hf' : ∀ σ, |f' σ| ≤ Q * f σ) :
    Integrable (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      |(∫ σ, f' σ * exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) ∂μ) /
        ∫ σ, f σ * exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) ∂μ|) P := by
  simpa only [smul_eq_mul, Real.norm_eq_abs, inv_mul_eq_div, mul_comm (exp _)] using
    integrable_norm_gibbs_ratio p hθm P μ hQ hfm hf'm.stronglyMeasurable hf'

/-- **The crude bound (6.23) in expectation:** `E ‖⟨f'⟩ / ⟨f⟩‖ ≤ Q`. -/
theorem integral_norm_gibbs_ratio_le (p : ℕ) (θ : T → (Fin p → X) → ℝ)
    (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T))) [IsProbabilityMeasure P]
    (μ : Measure (ι → κ → X)) {f : (ι → κ → X) → ℝ} {f' : (ι → κ → X) → E} {Q : ℝ}
    (hQ : 0 ≤ Q) (hf' : ∀ σ, ‖f' σ‖ ≤ Q * f σ) :
    ∫ ω, ‖(∫ σ, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) • f σ ∂μ)⁻¹ •
        ∫ σ, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) • f' σ ∂μ‖ ∂P ≤ Q :=
  (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const Q)
    (ae_of_all _ fun ω => norm_gibbs_ratio_le p θ μ _ _ hQ hf')).trans (by simp)

/-- **The crude bound (6.23) in expectation:** `E |⟨f'⟩ / ⟨f⟩| ≤ Q`. -/
theorem integral_abs_gibbs_ratio_le (p : ℕ) (θ : T → (Fin p → X) → ℝ)
    (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T))) [IsProbabilityMeasure P]
    (μ : Measure (ι → κ → X)) {f f' : (ι → κ → X) → ℝ} {Q : ℝ}
    (hQ : 0 ≤ Q) (hf' : ∀ σ, |f' σ| ≤ Q * f σ) :
    ∫ ω, |(∫ σ, f' σ * exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) ∂μ) /
        ∫ σ, f σ * exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) ∂μ| ∂P ≤ Q := by
  simpa only [smul_eq_mul, Real.norm_eq_abs, inv_mul_eq_div, mul_comm (exp _)] using
    integral_norm_gibbs_ratio_le (E := ℝ) p θ P μ hQ hf'

end Integrability

section Cavity

variable {ι κ E : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

omit [MeasurableSpace T] in
/-- **The cavity identity for a glued disorder.** Glue a disorder `ω₀` of the clauses avoiding `A`
and a disorder `ω₁` of the clauses meeting `A`. The Gibbs integral of `g` is the Gibbs integral, for
the cavity system with disorder `ω₀`, of the cavity average of `ℰ • g`, where `ℰ` only depends on
`ω₁` (the parameters of the clauses avoiding `A`, which carry no term of `ℰ`, are replaced by
any `t₀`). The function `g` takes values in a real normed space. -/
theorem integral_mul_exp_dilutedEnergy_glue_eq_cavity (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : ∀ t, Measurable (θ t)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (η : Measure X) [IsProbabilityMeasure η] (A : Finset ι) (t₀ : ℕ → T)
    (ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T))
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T))
    {g : (ι → κ → X) → E} {Mg : ℝ} (hgm : StronglyMeasurable g) (hgb : ∀ σ, ‖g σ‖ ≤ Mg) :
    ∫ σ, exp (∑ l, dilutedEnergy p θ
        (fun I => ((fun I => if h : Disjoint I.val A then
          ω₀ ((restrictClauseEquiv p A).symm ⟨I, h⟩) else ω₁ ⟨I, h⟩) I).1)
        (fun I => ((fun I => if h : Disjoint I.val A then
          ω₀ ((restrictClauseEquiv p A).symm ⟨I, h⟩) else ω₁ ⟨I, h⟩) I).2)
        fun j => σ j l) • g σ ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => η) =
    ∫ ρ, exp (∑ l, dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2) fun j => ρ j l) •
        ∫ τ, exp (∑ l, dilutedEnergy p θ
            (fun I => if h : Disjoint I.val A then 0 else (ω₁ ⟨I, h⟩).1)
            (fun I => if h : Disjoint I.val A then t₀ else (ω₁ ⟨I, h⟩).2) fun j =>
              (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
                (ρ, τ) j l) •
          g ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm (ρ, τ))
          ∂Measure.pi (fun _ : {j // ¬ j ∉ A} => Measure.pi fun _ : κ => η)
        ∂Measure.pi fun _ : {j // j ∉ A} => Measure.pi fun _ : κ => η := by
  set ω := fun I : {I : Finset ι // I.card = p} => if h : Disjoint I.val A then
    ω₀ ((restrictClauseEquiv p A).symm ⟨I, h⟩) else ω₁ ⟨I, h⟩
  have hr : (fun I => (ω I).1) ∘ restrictClause A = fun J => (ω₀ J).1 :=
    funext fun J => congrArg Prod.fst (dite_disjoint_restrictClause p A ω₀ ω₁ J)
  have ht : (fun I => (ω I).2) ∘ restrictClause A = fun J => (ω₀ J).2 :=
    funext fun J => congrArg Prod.snd (dite_disjoint_restrictClause p A ω₀ ω₁ J)
  have hE : ∀ y : ι → X, dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else (ω I).1)
      (fun I => (ω I).2) y = dilutedEnergy p θ
        (fun I => if h : Disjoint I.val A then 0 else (ω₁ ⟨I, h⟩).1)
        (fun I => if h : Disjoint I.val A then t₀ else (ω₁ ⟨I, h⟩).2) y := fun y => by
    have hr' : (fun I => if Disjoint I.val A then 0 else (ω I).1) =
        fun I => if h : Disjoint I.val A then 0 else (ω₁ ⟨I, h⟩).1 := by
      funext I; by_cases h : Disjoint I.val A <;> simp [ω, h]
    rw [hr']
    refine dilutedEnergy_congr_param p θ _ (fun I k hk => ?_) _
    by_cases h : Disjoint I.val A
    · simp [h] at hk
    · simp [ω, h]
  rw [integral_mul_exp_dilutedEnergy_eq_cavity p θ _ _ A η
    (integrable_smul_exp_sum_dilutedEnergy p hθm hθ _ _ (g := fun _ => 1) (c := Mg)
      (integrable_const 1) hgm.aestronglyMeasurable measurable_id fun σ => by simpa using hgb σ),
    hr, ht]
  simp_rw [hE]

/-- **The cavity form (6.22) of `E ‖⟨f'⟩ / ⟨f⟩‖`.** Removing a set `A` of sites, the expectation
over the disorder splits into the expectation over the clauses meeting `A` (outer) and over the
clauses of the remaining sites (inner); the ratio of Gibbs integrals becomes a ratio of Gibbs
integrals of the cavity system of the cavity averages `Av (ℰ • f')` and `Av (ℰ • f)`. The
parameters of the clauses avoiding `A` are irrelevant in `ℰ` and are replaced by any `t₀`. -/
theorem integral_abs_gibbs_ratio_eq_cavity (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (ν : Measure T) [IsProbabilityMeasure ν] (η : Measure X) [IsProbabilityMeasure η]
    (lam : ℝ≥0) (A : Finset ι) (t₀ : ℕ → T) {f : (ι → κ → X) → ℝ} {f' : (ι → κ → X) → E}
    {Q M : ℝ} (hQ : 0 ≤ Q) (hfm : Measurable f) (hf'm : StronglyMeasurable f')
    (hfb : ∀ σ, |f σ| ≤ M) (hf' : ∀ σ, ‖f' σ‖ ≤ Q * f σ) :
    ∫ ω, ‖(∫ σ, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) • f σ ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η)⁻¹ •
        ∫ σ, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) • f' σ ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η‖
      ∂dilutedDisorder ι p ν lam =
    ∫ ω₁, ∫ ω₀,
      ‖(∫ ρ, exp (∑ l, dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2)
            fun j => ρ j l) •
          ∫ τ, exp (∑ l, dilutedEnergy p θ
              (fun I => if h : Disjoint I.val A then 0 else (ω₁ ⟨I, h⟩).1)
              (fun I => if h : Disjoint I.val A then t₀ else (ω₁ ⟨I, h⟩).2) fun j =>
                (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
                  (ρ, τ) j l) •
            f ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm (ρ, τ))
            ∂Measure.pi (fun _ : {j // ¬ j ∉ A} => Measure.pi fun _ : κ => η)
          ∂Measure.pi fun _ : {j // j ∉ A} => Measure.pi fun _ : κ => η)⁻¹ •
        ∫ ρ, exp (∑ l, dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2)
            fun j => ρ j l) •
          ∫ τ, exp (∑ l, dilutedEnergy p θ
              (fun I => if h : Disjoint I.val A then 0 else (ω₁ ⟨I, h⟩).1)
              (fun I => if h : Disjoint I.val A then t₀ else (ω₁ ⟨I, h⟩).2) fun j =>
                (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
                  (ρ, τ) j l) •
            f' ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm (ρ, τ))
            ∂Measure.pi (fun _ : {j // ¬ j ∉ A} => Measure.pi fun _ : κ => η)
          ∂Measure.pi fun _ : {j // j ∉ A} => Measure.pi fun _ : κ => η‖
      ∂Measure.pi (fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
      ∂Measure.pi (fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) := by
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  have hf'b : ∀ σ, ‖f' σ‖ ≤ Q * M := fun σ =>
    (hf' σ).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hfb σ)) hQ)
  set μ := Measure.pi fun _ : ι => Measure.pi fun _ : κ => η
  have hint := integrable_norm_gibbs_ratio p hθm (Measure.pi fun _ =>
    (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) μ hQ hfm hf'm hf'
  rw [dilutedDisorder, integral_pi_clause_eq_integral_integral p A _ hint]
  refine integral_congr_ae (ae_of_all _ fun ω₁ => integral_congr_ae (ae_of_all _ fun ω₀ => ?_))
  simp only
  rw [integral_mul_exp_dilutedEnergy_glue_eq_cavity p hθm' hθ η A t₀ ω₀ ω₁ hf'm hf'b,
    integral_mul_exp_dilutedEnergy_glue_eq_cavity p hθm' hθ η A t₀ ω₀ ω₁ hfm.stronglyMeasurable
      hfb]

end Cavity

section Combinatorics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Double counting through the site `i`.** A clause through `i` contains `p - 1` other sites, so
summing over the sites `v ≠ i` the weights of the clauses through `v` counts each clause through
`i` exactly `p - 1` times. -/
theorem sum_sum_filter_mem_clause_eq {M : Type*} [AddCommMonoid M] (p : ℕ) (i : ι)
    {x : {I : Finset ι // I.card = p} → M} (hx : ∀ I, x I ≠ 0 → i ∈ I.val) :
    ∑ v : {j // j ∉ ({i} : Finset ι)}, ∑ I with v.val ∈ I.val, x I = (p - 1) • ∑ I, x I := by
  rw [sum_comm' (t' := univ) (s' := fun I => {v : {j // j ∉ ({i} : Finset ι)} | v.val ∈ I.val})
    (by intro v I; simp), smul_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [sum_const]
  by_cases h : x I = 0
  · simp [h]
  congr 1
  rw [← card_map (Function.Embedding.subtype _)]
  have hmap : ({v : {j // j ∉ ({i} : Finset ι)} | v.val ∈ I.val} : Finset _).map
      (Function.Embedding.subtype _) = I.val.erase i := by
    ext j; simp [and_comm]
  rw [hmap, card_erase_of_mem (hx I h), I.property]

/-- If every clause carrying a term passes through `i`, at most `(p - 1) r` sites `v ≠ i` lie in
a clause carrying a term, where `r` is the number of terms. -/
theorem card_filter_exists_mem_clause_le (p : ℕ) (i : ι) {r : {I : Finset ι // I.card = p} → ℕ}
    (hr : ∀ I, r I ≠ 0 → i ∈ I.val) :
    #{v : {j // j ∉ ({i} : Finset ι)} | ∃ I, r I ≠ 0 ∧ v.val ∈ I.val} ≤ (p - 1) * ∑ I, r I := by
  rw [← smul_eq_mul, ← sum_sum_filter_mem_clause_eq p i hr, card_eq_sum_ones]
  refine (sum_le_sum fun v hv => ?_).trans (sum_le_sum_of_subset (subset_univ _))
  obtain ⟨I, hI, hvI⟩ := (mem_filter.1 hv).2
  exact (Nat.one_le_iff_ne_zero.2 hI).trans
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ I, hvI⟩))

/-- A clause carrying a term consists of sites of `A` and of sites outside `A` which lie in a clause
carrying a term. -/
theorem subset_map_filter_exists_mem_clause {p : ℕ} (A : Finset ι)
    {r : {I : Finset ι // I.card = p} → ℕ} {I : {I : Finset ι // I.card = p}} (hI : r I ≠ 0) :
    I.val ⊆ ({v | ∃ I, r I ≠ 0 ∧ v.val ∈ I.val} : Finset {j // j ∉ A}).map
      (Function.Embedding.subtype _) ∪ A := by
  intro j hj
  by_cases hjA : j ∈ A
  · exact mem_union_right _ hjA
  · exact mem_union_left _ (mem_map.2 ⟨⟨j, hjA⟩, mem_filter.2 ⟨mem_univ _, I, hI, hj⟩, rfl⟩)

end Combinatorics


section CavityAverage

variable {ι κ E : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

omit [MeasurableSpace T] in
/-- The cavity average `ρ ↦ ∫ τ, ℰ(ρ, τ) • g(ρ, τ)` of a strongly measurable function `g` is
strongly measurable. -/
theorem stronglyMeasurable_integral_smul_exp_dilutedEnergy_glue (p : ℕ)
    {θ : T → (Fin p → X) → ℝ} (hθm : ∀ t, Measurable (θ t))
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (A : Finset ι) (η : Measure X) [IsProbabilityMeasure η] {g : (ι → κ → X) → E}
    (hg : StronglyMeasurable g) :
    StronglyMeasurable fun ρ : {j // j ∉ A} → κ → X =>
      ∫ τ, exp (∑ l, dilutedEnergy p θ r t fun j =>
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
            (ρ, τ) j l) •
        g ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm (ρ, τ))
        ∂Measure.pi fun _ : {j // ¬ j ∉ A} => Measure.pi fun _ : κ => η := by
  have he := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm.measurable
  exact StronglyMeasurable.integral_prod_right'
    (f := fun z => exp (∑ l, dilutedEnergy p θ r t fun j =>
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm z j l) •
      g ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm z))
    (((measurable_exp_sum_dilutedEnergy p hθm r t).comp he).stronglyMeasurable.smul
      (hg.comp_measurable he))

omit [MeasurableSpace T] in
/-- The cavity average of a function with values in `[0, M]` takes values in `[0, e^{n S} M]`, `n`
the number of replicas and `S` the sum of the bounds of the terms. -/
theorem integral_smul_exp_dilutedEnergy_glue_mem_Icc (p : ℕ) {θ : T → (Fin p → X) → ℝ} {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (r : {I : Finset ι // I.card = p} → ℕ)
    (t : {I : Finset ι // I.card = p} → ℕ → T) (A : Finset ι)
    (μ : Measure ({j // ¬ j ∉ A} → κ → X)) [IsProbabilityMeasure μ] {f : (ι → κ → X) → ℝ} {M : ℝ}
    (hf0 : ∀ σ, 0 ≤ f σ) (hfb : ∀ σ, f σ ≤ M) (ρ : {j // j ∉ A} → κ → X) :
    ∫ τ, exp (∑ l, dilutedEnergy p θ r t fun j =>
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm (ρ, τ) j l) •
        f ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm (ρ, τ)) ∂μ ∈
      Set.Icc 0 (exp (Fintype.card κ * ∑ I, ∑ k ∈ range (r I), Sθ (t I k)) * M) := by
  refine ⟨integral_nonneg fun τ => smul_nonneg (exp_pos _).le (hf0 _), ?_⟩
  refine (integral_mono_of_nonneg (ae_of_all _ fun τ => smul_nonneg (exp_pos _).le (hf0 _))
    (integrable_const (exp (Fintype.card κ * ∑ I, ∑ k ∈ range (r I), Sθ (t I k)) * M))
    (ae_of_all _ fun τ => ?_)).trans (by simp)
  exact mul_le_mul (exp_sum_dilutedEnergy_le p θ r t hθ _) (hfb _) (hf0 _) (exp_pos _).le

omit [MeasurableSpace T] in
/-- The cavity average `ρ ↦ ∫ τ, ℰ(ρ, τ) • g(ρ, τ)` of a function `g` that depends only on the sites
of `K`, for an energy whose terms live on the clauses `I` with `r I ≠ 0`, depends on `ρ` only
through the sites in `K` and in these clauses. -/
theorem integral_smul_exp_dilutedEnergy_glue_congr (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (A : Finset ι) (μ : Measure ({j // ¬ j ∉ A} → κ → X)) {K : Finset ι}
    {g : (ι → κ → X) → E} (hgK : ∀ σ σ', (∀ j ∈ K, σ j = σ' j) → g σ = g σ')
    {ρ ρ' : {j // j ∉ A} → κ → X}
    (hρ : ∀ j : {j // j ∉ A}, (j.val ∈ K ∨ ∃ I, r I ≠ 0 ∧ j.val ∈ I.val) → ρ j = ρ' j) :
    ∫ τ, exp (∑ l, dilutedEnergy p θ r t fun j =>
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
            (ρ, τ) j l) •
        g ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm (ρ, τ)) ∂μ =
      ∫ τ, exp (∑ l, dilutedEnergy p θ r t fun j =>
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
            (ρ', τ) j l) •
        g ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm (ρ', τ))
        ∂μ := by
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)
  have hglue : ∀ τ, ∀ j : ι, (j ∈ K ∨ ∃ I, r I ≠ 0 ∧ j ∈ I.val) →
      e.symm (ρ, τ) j = e.symm (ρ', τ) j := fun τ j hj => by
      by_cases hjA : j ∉ A
      · rw [piEquivPiSubtypeProd_symm_comp_val (α := fun _ : ι => κ → X) _ ρ τ ⟨j, hjA⟩,
          piEquivPiSubtypeProd_symm_comp_val (α := fun _ : ι => κ → X) _ ρ' τ ⟨j, hjA⟩]
        exact hρ ⟨j, hjA⟩ hj
      · simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, not_not.1 hjA]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  simp only
  rw [hgK _ _ fun j hj => hglue τ j (Or.inl hj)]
  congr 3
  funext l
  exact dilutedEnergy_congr_spin p θ r t fun I hI j hj =>
    congrFun (hglue τ j (Or.inr ⟨I, hI, hj⟩)) l

end CavityAverage

section Induction

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Property `C` for a sign change at a set of sites** (the decomposition (6.31)-(6.33)). If `f'`
changes sign when the replicas `a` and `b` are swapped at all the sites of `J`, and the increment
of `f'` when the site `v ∈ J` is added to the swapped sites below it is at most `Q v * f`, then
Property `C` gives `E ‖⟨f'⟩ / ⟨f⟩‖ ≤ ½ ∑_{v ∈ J} (|K| B + B*) Q v / N`. -/
theorem DilutedBanachPropertyC.integral_norm_gibbs_ratio_le_of_piecewise_swap {p : ℕ}
    {θ : T → (Fin p → X) → ℝ} {ν : Measure T} {η : Measure X} [IsProbabilityMeasure η]
    {N : ℕ} {γ₀ B B' : ℝ} (hC : DilutedBanachPropertyC.{u, v, w} E p θ ν η N γ₀ B B')
    [IsProbabilityMeasure ν] (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) {ι : Type u} [Fintype ι] [LinearOrder ι]
    (hN : Fintype.card ι = N) {κ : Type v} [Fintype κ] [DecidableEq κ] (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀) (K J : Finset ι) (a b : κ)
    {f : (ι → κ → X) → ℝ} {f' : (ι → κ → X) → E} {Q : ι → ℝ} {M : ℝ} (hQ : ∀ v ∈ J, 0 ≤ Q v)
    (hfm : Measurable f) (hfb : ∀ σ, f σ ≤ M) (hf0 : ∀ σ, 0 ≤ f σ) (hf'm : StronglyMeasurable f')
    (hfK : ∀ σ σ', (∀ j ∈ K, σ j = σ' j) → f σ = f σ')
    (hf'K : ∀ σ σ', (∀ j ∈ K, σ j = σ' j) → f' σ = f' σ')
    (hanti : ∀ σ, f' (J.piecewise (fun j => σ j ∘ Equiv.swap a b) σ) = -f' σ)
    (hstep : ∀ v ∈ J, ∀ σ, ‖f' ({x ∈ J | x < v}.piecewise (fun j => σ j ∘ Equiv.swap a b) σ) -
      f' ({x ∈ J | x ≤ v}.piecewise (fun j => σ j ∘ Equiv.swap a b) σ)‖ ≤ Q v * f σ) :
    ∫ ω, ‖(∫ σ, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) • f σ ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η)⁻¹ •
        ∫ σ, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) • f' σ ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η‖
      ∂dilutedDisorder ι p ν lam ≤
      (∑ v ∈ J, (K.card * B + B') * Q v / N) / 2 := by
  set g : ι → (ι → κ → X) → E := fun v σ =>
    f' ({x ∈ J | x < v}.piecewise (fun j => σ j ∘ Equiv.swap a b) σ) -
      f' ({x ∈ J | x ≤ v}.piecewise (fun j => σ j ∘ Equiv.swap a b) σ) with hg
  have hgm (v) : StronglyMeasurable (g v) :=
    (hf'm.comp_measurable (measurable_piecewise_swap _ _ _)).sub
      (hf'm.comp_measurable (measurable_piecewise_swap _ _ _))
  have hpw (S : Finset ι) (σ σ' : ι → κ → X) (h : ∀ j ∈ K, σ j = σ' j) (j) (hj : j ∈ K) :
      S.piecewise (fun j => σ j ∘ Equiv.swap a b) σ j =
        S.piecewise (fun j => σ' j ∘ Equiv.swap a b) σ' j := by
    by_cases hjS : j ∈ S <;> simp [hjS, h j hj]
  have hdec (σ) : f' σ = (2 : ℝ)⁻¹ • ∑ v ∈ J, g v σ := eq_sum_piecewise_swap_sub_div_two a b hanti σ
  have hint (v) (hv : v ∈ J) (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :=
    integrable_smul_exp_sum_dilutedEnergy p (fun t => hθm.comp measurable_prodMk_left) hθ
      (fun I => (ω I).1) (fun I => (ω I).2) (c := Q v * M) (G := g v) (y := id)
      (μ := Measure.pi fun _ : ι => Measure.pi fun _ : κ => η) (integrable_const 1)
      (hgm v).aestronglyMeasurable measurable_id fun σ => (hstep v hv σ).trans
        ((mul_le_mul_of_nonneg_left (hfb σ) (hQ v hv)).trans_eq (mul_one _).symm)
  have hrat (v) (hv : v ∈ J) := integrable_norm_gibbs_ratio p hθm (dilutedDisorder ι p ν lam)
    (Measure.pi fun _ : ι => Measure.pi fun _ : κ => η) (hQ v hv) hfm (hgm v) (hstep v hv)
  simp only [hdec]
  refine (integral_norm_smul_integral_smul_sum_le J (2 : ℝ)⁻¹ _ _ hint hrat).trans ?_
  rw [abs_of_pos (by norm_num), ← div_eq_inv_mul]
  refine div_le_div_of_nonneg_right (sum_le_sum fun v hv => ?_) zero_le_two
  exact hC ι hN κ lam hlam K v a b (hQ v hv) hfm ⟨M, hfb⟩ hf0 (hgm v) hfK
    (fun σ σ' h => congrArg₂ (· - ·) (hf'K _ _ (hpw _ σ σ' h)) (hf'K _ _ (hpw _ σ σ' h)))
    (fun σ => by convert piecewise_swap_filter_sub_update hv a b f' σ) (hstep v hv)

/-- The arithmetic of Proposition 6.2.6 on the good event: each cavity clause contains `i` and
`p - 1` other sites, so the sites of the cavity clauses are at most `(p - 1) r` many and the sum
over them of the bounds of the terms through a site is at most `(p - 1) S`. -/
theorem sum_mul_sum_filter_mem_clause_le {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ)
    (K : Finset ι) (i : ι) {r : {I : Finset ι // I.card = p} → ℕ} (hr : ∀ I, r I ≠ 0 → i ∈ I.val)
    {S : {I : Finset ι // I.card = p} → ℝ} (hS0 : ∀ I, 0 ≤ S I) (hS : ∀ I, r I = 0 → S I = 0)
    {B B' Q e D : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B') (hQ : 0 ≤ Q) (he : 0 ≤ e) (hD : 0 ≤ D) :
    (∑ v ∈ ({v | ∃ I, r I ≠ 0 ∧ v.val ∈ I.val} : Finset {j // j ∉ ({i} : Finset ι)}),
        (#(K.subtype (· ∉ ({i} : Finset ι)) ∪
            ({v | ∃ I, r I ≠ 0 ∧ v.val ∈ I.val} : Finset {j // j ∉ ({i} : Finset ι)})) * B + B') *
          (4 * Q * (∑ I with v.val ∈ I.val, S I) * e) / D) / 2 ≤
      2 * Q * (p - 1 : ℕ) / D * ((K.card + (p - 1 : ℕ) * ∑ I, (r I : ℝ)) * B + B') * e *
        ∑ I, S I := by
  set J : Finset {j // j ∉ ({i} : Finset ι)} := {v | ∃ I, r I ≠ 0 ∧ v.val ∈ I.val}
  have hsum : ∑ v ∈ J, ∑ I with v.val ∈ I.val, S I ≤ (p - 1 : ℕ) * ∑ I, S I := by
    refine (sum_le_univ_sum_of_nonneg fun v => sum_nonneg fun I _ => hS0 I).trans_eq ?_
    rw [sum_sum_filter_mem_clause_eq p i fun I hI => hr I fun h => hI (hS I h), nsmul_eq_mul]
  have hcard : (#(K.subtype (· ∉ ({i} : Finset ι)) ∪ J) : ℝ) ≤
      K.card + (p - 1 : ℕ) * ∑ I, (r I : ℝ) := by
    have hK : #(K.subtype (· ∉ ({i} : Finset ι))) ≤ K.card :=
      (card_subtype _ _).trans_le (card_filter_le _ _)
    exact_mod_cast (card_union_le _ _).trans
      (add_le_add hK (card_filter_exists_mem_clause_le p i hr))
  have h1 : 0 ≤ ∑ v ∈ J, ∑ I with v.val ∈ I.val, S I :=
    sum_nonneg fun v _ => sum_nonneg fun I _ => hS0 I
  calc _ = (#(K.subtype (· ∉ ({i} : Finset ι)) ∪ J) * B + B') * (2 * Q * e / D) *
        ∑ v ∈ J, ∑ I with v.val ∈ I.val, S I := by
        rw [mul_sum, sum_div]
        exact sum_congr rfl fun v _ => by ring
    _ ≤ ((K.card + (p - 1 : ℕ) * ∑ I, (r I : ℝ)) * B + B') * (2 * Q * e / D) *
        ((p - 1 : ℕ) * ∑ I, S I) := by gcongr
    _ = _ := by ring

/-- **Proposition 6.2.6 on the good event.** Remove the site `i`, and let the cavity energy (counts
`rc`, parameters `tc`) consist of clauses through `i` that avoid the other sites of `K` (the
complement of Talagrand's rare event `Ω`). If Property `C` holds for the systems of `N - 1` sites,
then `E₋ ‖⟨Av ℰ • f'⟩₋ / ⟨Av ℰ • f⟩₋‖ ≤ 2 Q (p - 1) ((k + (p - 1) r) B + B*) e^{4S} S / (N - 1)`,
where `r` is the number of cavity terms and `S` the sum of their bounds. Two terms may share a
site: the book's second rare event `Ω₂` is not needed, because Lemma 6.2.5 bounds the effect of a
swap at `v` by the bounds of all the terms through `v`. The function `f'` takes values in a real
Banach space (`ℝ` for the book). -/
theorem integral_abs_cavity_ratio_le_of_propertyC (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (ν : Measure T) [IsProbabilityMeasure ν] (η : Measure X) [IsProbabilityMeasure η]
    {γ₀ B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B') {ι : Type u} [Fintype ι] [LinearOrder ι]
    {κ : Type v} [Fintype κ] [DecidableEq κ]
    (hC : DilutedBanachPropertyC.{u, v, w} E p θ ν η (Fintype.card ι - 1) γ₀ B B')
    (lam : ℝ≥0) (hlam : (lam : ℝ) * (Fintype.card ι - 1 - 1).choose (p - 1) ≤ γ₀)
    (K : Finset ι) (i : ι) (a b : κ) {f : (ι → κ → X) → ℝ} {f' : (ι → κ → X) → E} {Q M : ℝ}
    (hQ : 0 ≤ Q)
    (hfm : Measurable f) (hfb : ∀ σ, f σ ≤ M) (hf0 : ∀ σ, 0 ≤ f σ) (hf'm : StronglyMeasurable f')
    (hfK : ∀ σ σ', (∀ j ∈ K, σ j = σ' j) → f σ = f σ')
    (hf'K : ∀ σ σ', (∀ j ∈ K, σ j = σ' j) → f' σ = f' σ')
    (hf'i : ∀ σ, f' (Function.update σ i (σ i ∘ Equiv.swap a b)) = -f' σ)
    (hf' : ∀ σ, ‖f' σ‖ ≤ Q * f σ)
    (rc : {I : Finset ι // I.card = p} → ℕ) (tc : {I : Finset ι // I.card = p} → ℕ → T)
    (hrc : ∀ I, rc I ≠ 0 → i ∈ I.val ∧ Disjoint (I.val.erase i) K) :
    ∫ ω₀, ‖(∫ ρ, exp (∑ l, dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2)
            fun j => ρ j l) •
          ∫ τ, exp (∑ l, dilutedEnergy p θ rc tc fun j =>
              (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X)
                (· ∉ ({i} : Finset ι))).symm (ρ, τ) j l) •
            f ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X)
              (· ∉ ({i} : Finset ι))).symm (ρ, τ))
            ∂Measure.pi fun _ : {j // ¬ j ∉ ({i} : Finset ι)} => Measure.pi fun _ : κ => η
          ∂Measure.pi fun _ : {j // j ∉ ({i} : Finset ι)} => Measure.pi fun _ : κ => η)⁻¹ •
        ∫ ρ, exp (∑ l, dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2)
            fun j => ρ j l) •
          ∫ τ, exp (∑ l, dilutedEnergy p θ rc tc fun j =>
              (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X)
                (· ∉ ({i} : Finset ι))).symm (ρ, τ) j l) •
            f' ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X)
              (· ∉ ({i} : Finset ι))).symm (ρ, τ))
            ∂Measure.pi fun _ : {j // ¬ j ∉ ({i} : Finset ι)} => Measure.pi fun _ : κ => η
          ∂Measure.pi fun _ : {j // j ∉ ({i} : Finset ι)} => Measure.pi fun _ : κ => η‖
      ∂Measure.pi (fun _ : {J : Finset {j // j ∉ ({i} : Finset ι)} // J.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      2 * Q * (p - 1 : ℕ) / (Fintype.card ι - 1 : ℕ) *
        ((K.card + (p - 1 : ℕ) * ∑ I, (rc I : ℝ)) * B + B') *
        exp (4 * ∑ I, ∑ k ∈ range (rc I), Sθ (tc I k)) * ∑ I, ∑ k ∈ range (rc I), Sθ (tc I k) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure η
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => Classical.arbitrary X)
  have hcard : Fintype.card {j // j ∉ ({i} : Finset ι)} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, card_singleton]
  -- the sites of the cavity clauses, other than `i`
  set J : Finset {j // j ∉ ({i} : Finset ι)} := {j | ∃ I, rc I ≠ 0 ∧ j.val ∈ I.val} with hJ
  have hJK (j) (hj : j ∈ J) : j.val ∉ K := fun hjK => by
    obtain ⟨I, hI, hjI⟩ := (mem_filter.1 hj).2
    exact disjoint_left.1 (hrc I hI).2 (mem_erase.2 ⟨fun h => j.property (by simp [h]), hjI⟩) hjK
  have hf'J (S) (hS : S ⊆ J) (σ) : f' ((S.map (Function.Embedding.subtype _)).piecewise
      (fun j => σ j ∘ Equiv.swap a b) σ) = f' σ :=
    hf'K _ _ fun j hj => Finset.piecewise_eq_of_notMem _ _ _ fun hjS => by
      obtain ⟨x, hx, rfl⟩ := mem_map.1 hjS
      exact hJK x (hS hx) hj
  have hmem (j : {j // j ∉ ({i} : Finset ι)}) (hj : j.val ∈ K ∨ ∃ I, rc I ≠ 0 ∧ j.val ∈ I.val) :
      j ∈ K.subtype (· ∉ ({i} : Finset ι)) ∪ J :=
    mem_union.2 (hj.imp mem_subtype.2 fun h => mem_filter.2 ⟨mem_univ _, h⟩)
  have hF := integral_smul_exp_dilutedEnergy_glue_mem_Icc p hθ rc tc {i}
    (Measure.pi fun _ : {j // ¬ j ∉ ({i} : Finset ι)} => Measure.pi fun _ : κ => η) hf0 hfb
  -- Lemma 6.2.4 and Lemma 6.2.5
  have hanti := integral_mul_exp_dilutedEnergy_piecewise_swap_eq_neg p θ rc tc {i} η J a b
    (hf'J J subset_rfl) (fun σ => by rw [Finset.piecewise_singleton]; exact hf'i σ)
    fun _ => subset_map_filter_exists_mem_clause {i}
  have hstep (v) (hv : v ∈ J) (ρ) :=
    abs_integral_mul_exp_dilutedEnergy_piecewise_swap_sub_le p hθm' rc tc hθ {i} η
      {x ∈ J | x < v} v a b hf'm hf' (hf'J _ (filter_subset _ _))
      (hf'J _ (insert_subset hv (filter_subset _ _))) ρ
      ((integrable_const M).mono' (hfm.comp ((MeasurableEquiv.measurable _).comp
        measurable_prodMk_left)).aestronglyMeasurable (ae_of_all _ fun τ =>
          (Real.norm_of_nonneg (hf0 _)).trans_le (hfb _)))
  have key := hC.integral_norm_gibbs_ratio_le_of_piecewise_swap hθm hθ hcard lam hlam
    (K.subtype (· ∉ ({i} : Finset ι)) ∪ J) J a b (Q := fun v => 4 * Q *
      (∑ I with v.val ∈ I.val, ∑ k ∈ range (rc I), Sθ (tc I k)) *
        exp (4 * ∑ I, ∑ k ∈ range (rc I), Sθ (tc I k)))
    (fun v _ => mul_nonneg (mul_nonneg (by positivity)
      (sum_nonneg fun I _ => sum_nonneg fun k _ => hS0 _)) (exp_pos _).le)
    (stronglyMeasurable_integral_smul_exp_dilutedEnergy_glue p hθm' rc tc {i} η
      hfm.stronglyMeasurable).measurable (fun ρ => (hF ρ).2) (fun ρ => (hF ρ).1)
    (stronglyMeasurable_integral_smul_exp_dilutedEnergy_glue p hθm' rc tc {i} η hf'm)
    (fun ρ ρ' h => integral_smul_exp_dilutedEnergy_glue_congr p rc tc {i} _ hfK fun j hj =>
      h j (hmem j hj))
    (fun ρ ρ' h => integral_smul_exp_dilutedEnergy_glue_congr p rc tc {i} _ hf'K fun j hj =>
      h j (hmem j hj)) (fun ρ => by convert hanti ρ)
    (fun v hv ρ => by
      rw [Finset.filter_le_eq_insert_filter_lt_of_mem hv]
      convert hstep v hv ρ)
  exact key.trans (sum_mul_sum_filter_mem_clause_le p K i (fun I hI => (hrc I hI).1)
    (fun I => sum_nonneg fun k _ => hS0 _) (fun I hI => by simp [hI]) hB hB' hQ (exp_pos _).le
    (Nat.cast_nonneg _))

/-- **Proposition 6.2.6, for a fixed disorder of the clauses through `i`.** On Talagrand's rare
event `Ω` (some cavity term meets another site of `K`) the inner expectation is at most `Q`; off
it, it is bounded through Property `C` for the cavity system
(`integral_abs_cavity_ratio_le_of_propertyC`). The bound is written in the form of the compound
Poisson functional `lintegral_ofReal_affine_mul_prod_mul_sum_pi_poisson_infinitePi`. -/
theorem integral_abs_cavity_ratio_le_indicator_add (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (ν : Measure T) [IsProbabilityMeasure ν] (η : Measure X) [IsProbabilityMeasure η]
    {γ₀ B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B') {ι : Type u} [Fintype ι] [LinearOrder ι]
    {κ : Type v} [Fintype κ] [DecidableEq κ]
    (hC : DilutedBanachPropertyC.{u, v, w} E p θ ν η (Fintype.card ι - 1) γ₀ B B')
    (lam : ℝ≥0) (hlam : (lam : ℝ) * (Fintype.card ι - 1 - 1).choose (p - 1) ≤ γ₀)
    (K : Finset ι) (i : ι) (a b : κ) {f : (ι → κ → X) → ℝ} {f' : (ι → κ → X) → E} {Q M : ℝ}
    (hQ : 0 ≤ Q) (hfm : Measurable f) (hfb : ∀ σ, f σ ≤ M) (hf0 : ∀ σ, 0 ≤ f σ)
    (hf'm : StronglyMeasurable f')
    (hfK : ∀ σ σ', (∀ j ∈ K, σ j = σ' j) → f σ = f σ')
    (hf'K : ∀ σ σ', (∀ j ∈ K, σ j = σ' j) → f' σ = f' σ')
    (hf'i : ∀ σ, f' (Function.update σ i (σ i ∘ Equiv.swap a b)) = -f' σ)
    (hf' : ∀ σ, ‖f' σ‖ ≤ Q * f σ) (t₀ : ℕ → T)
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val {i}} → ℕ × (ℕ → T)) :
    ∫ ω₀, ‖(∫ ρ, exp (∑ l, dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2)
            fun j => ρ j l) •
          ∫ τ, exp (∑ l, dilutedEnergy p θ
              (fun I => if h : Disjoint I.val {i} then 0 else (ω₁ ⟨I, h⟩).1)
              (fun I => if h : Disjoint I.val {i} then t₀ else (ω₁ ⟨I, h⟩).2) fun j =>
                (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X)
                  (· ∉ ({i} : Finset ι))).symm (ρ, τ) j l) •
            f ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X)
              (· ∉ ({i} : Finset ι))).symm (ρ, τ))
            ∂Measure.pi fun _ : {j // ¬ j ∉ ({i} : Finset ι)} => Measure.pi fun _ : κ => η
          ∂Measure.pi fun _ : {j // j ∉ ({i} : Finset ι)} => Measure.pi fun _ : κ => η)⁻¹ •
        ∫ ρ, exp (∑ l, dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2)
            fun j => ρ j l) •
          ∫ τ, exp (∑ l, dilutedEnergy p θ
              (fun I => if h : Disjoint I.val {i} then 0 else (ω₁ ⟨I, h⟩).1)
              (fun I => if h : Disjoint I.val {i} then t₀ else (ω₁ ⟨I, h⟩).2) fun j =>
                (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X)
                  (· ∉ ({i} : Finset ι))).symm (ρ, τ) j l) •
            f' ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X)
              (· ∉ ({i} : Finset ι))).symm (ρ, τ))
            ∂Measure.pi fun _ : {j // ¬ j ∉ ({i} : Finset ι)} => Measure.pi fun _ : κ => η
          ∂Measure.pi fun _ : {j // j ∉ ({i} : Finset ι)} => Measure.pi fun _ : κ => η‖
      ∂Measure.pi (fun _ : {J : Finset {j // j ∉ ({i} : Finset ι)} // J.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      {ω | ∃ C, (ω C).1 ≠ 0 ∧ ¬ Disjoint (C.val.val.erase i) K}.indicator (fun _ => Q) ω₁ +
        2 * Q * (p - 1 : ℕ) / (Fintype.card ι - 1 : ℕ) *
          ((K.card * B + B' + (p - 1 : ℕ) * B * ∑ C, (ω₁ C).1) *
            (∏ C, ∏ k ∈ range (ω₁ C).1, exp (4 * Sθ ((ω₁ C).2 k))) *
            ∑ C, ∑ k ∈ range (ω₁ C).1, Sθ ((ω₁ C).2 k)) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure η
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => Classical.arbitrary X)
  have hbound : 0 ≤ 2 * Q * (p - 1 : ℕ) / (Fintype.card ι - 1 : ℕ) *
      ((K.card * B + B' + (p - 1 : ℕ) * B * ∑ C, (ω₁ C).1) *
        (∏ C, ∏ k ∈ range (ω₁ C).1, exp (4 * Sθ ((ω₁ C).2 k))) *
        ∑ C, ∑ k ∈ range (ω₁ C).1, Sθ ((ω₁ C).2 k)) := by
    have h1 : 0 ≤ ∑ C, ∑ k ∈ range (ω₁ C).1, Sθ ((ω₁ C).2 k) :=
      sum_nonneg fun C _ => sum_nonneg fun k _ => hS0 _
    positivity
  by_cases hΩ : ∃ C, (ω₁ C).1 ≠ 0 ∧ ¬ Disjoint (C.val.val.erase i) K
  · -- the crude bound (6.23)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hΩ, ↓reduceIte]
    refine le_add_of_le_of_nonneg ?_ hbound
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const Q)
      (ae_of_all _ fun ω₀ => ?_)).trans (by simp)
    simp only
    rw [← integral_mul_exp_dilutedEnergy_glue_eq_cavity p hθm' hθ η {i} t₀ ω₀ ω₁ hf'm
        (fun σ => (hf' σ).trans (mul_le_mul_of_nonneg_left (hfb σ) hQ)),
      ← integral_mul_exp_dilutedEnergy_glue_eq_cavity p hθm' hθ η {i} t₀ ω₀ ω₁
        hfm.stronglyMeasurable fun σ => (abs_of_nonneg (hf0 σ)).trans_le (hfb σ)]
    exact norm_gibbs_ratio_le p θ _ _ _ hQ hf'
  · -- off the rare event: Property `C` for the cavity system
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hΩ, ↓reduceIte, zero_add]
    have hrc : ∀ I, (if h : Disjoint I.val {i} then 0 else (ω₁ ⟨I, h⟩).1) ≠ 0 →
        i ∈ I.val ∧ Disjoint (I.val.erase i) K := fun I hI => by
      by_cases h : Disjoint I.val {i}
      · simp [h] at hI
      · rw [dite_eq_right h] at hI
        refine ⟨by simpa [disjoint_singleton_right] using h, ?_⟩
        by_contra hK
        exact hΩ ⟨⟨I, h⟩, hI, hK⟩
    refine (integral_abs_cavity_ratio_le_of_propertyC p hθm hθ ν η hB hB' hC lam hlam K i a b hQ
      hfm hfb hf0 hf'm hfK hf'K hf'i hf' _ _ hrc).trans_eq ?_
    have hsum {g : ℕ → (ℕ → T) → ℝ} (hg : ∀ t, g 0 t = 0) :
        ∑ I : {I : Finset ι // I.card = p},
          g (if h : Disjoint I.val {i} then 0 else (ω₁ ⟨I, h⟩).1)
            (if h : Disjoint I.val {i} then t₀ else (ω₁ ⟨I, h⟩).2) =
          ∑ C, g (ω₁ C).1 (ω₁ C).2 := by
      rw [← Fintype.sum_dite_eq_sum_subtype (fun I : {I : Finset ι // I.card = p} =>
        ¬ Disjoint I.val {i}) fun C => g (ω₁ C).1 (ω₁ C).2]
      exact sum_congr rfl fun I _ => by by_cases h : Disjoint I.val {i} <;> simp [h, hg]
    have hE : exp (4 * ∑ C, ∑ k ∈ range (ω₁ C).1, Sθ ((ω₁ C).2 k)) =
        ∏ C, ∏ k ∈ range (ω₁ C).1, exp (4 * Sθ ((ω₁ C).2 k)) := by
      rw [mul_sum, exp_sum]
      simp_rw [mul_sum, exp_sum]
    rw [hsum (g := fun r _ => (r : ℝ)) fun _ => Nat.cast_zero,
      hsum (g := fun r t => ∑ k ∈ range r, Sθ (t k)) fun _ => sum_range_zero _, hE]
    push_cast
    ring

/-- The bound of the compound Poisson expectation in Proposition 6.2.6 is increasing in the
parameter `Λ`. -/
theorem affine_mul_mul_exp_mul_le {a b U V Λ γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hU : 0 ≤ U)
    (hV : 1 ≤ V) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ γ) :
    (a + b * (1 + Λ * V)) * Λ * U * exp (Λ * (V - 1)) ≤
      (a + b * (1 + γ * V)) * γ * U * exp (γ * (V - 1)) := by
  have hV0 : 0 ≤ V := zero_le_one.trans hV
  have hV1 : 0 ≤ V - 1 := sub_nonneg.2 hV
  have hγ : 0 ≤ γ := hΛ0.trans hΛ
  gcongr

/-- **Proposition 6.2.6** (Talagrand (6.39), sharpened). Assume Property `C(N - 1, γ₀, B, B*)`,
`N ≥ 2`, and `γ = λ binom(N - 1, p - 1) ≤ γ₀` (any upper bound `γ` of the mean number of terms
through a site may be used). For `f`, `f'` as in Definition 6.2.1, depending on the sites of `K`,

`E |⟨f'⟩ / ⟨f⟩| ≤ Q (p - 1) / (N - 1) · (|K| γ + 2 c γ U e^{γ (V - 1)})`,
`c = |K| B + B* + (p - 1) B (1 + γ V)`,

with `U = E S e^{4S}` and `V = E e^{4S}`. Compared with (6.39), the term `p γ²` coming from the
book's second rare event `Ω₂` is absent; the closed form
`E r² V^{r - 1} = γ (1 + γ V) e^{γ (V - 1)}` is evaluated; and `e^{γ (V - 1)} ≤ e^{4D}` is left to
the induction (Theorem 6.2.2). -/
theorem integral_abs_gibbs_ratio_le_of_propertyC (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hSm : Measurable Sθ)
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν) (η : Measure X)
    [IsProbabilityMeasure η] {γ₀ B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B') {ι : Type u} [Fintype ι]
    [LinearOrder ι] (hN : 2 ≤ Fintype.card ι) {κ : Type v} [Fintype κ] [DecidableEq κ]
    (hC : DilutedBanachPropertyC.{u, v, w} E p θ ν η (Fintype.card ι - 1) γ₀ B B')
    (lam : ℝ≥0) {γ : ℝ} (hγ : (lam : ℝ) * (Fintype.card ι - 1).choose (p - 1) ≤ γ)
    (hγ₀ : γ ≤ γ₀) (K : Finset ι) (i : ι) (a b : κ) {f : (ι → κ → X) → ℝ}
    {f' : (ι → κ → X) → E} {Q M : ℝ} (hQ : 0 ≤ Q) (hfm : Measurable f)
    (hfb : ∀ σ, f σ ≤ M) (hf0 : ∀ σ, 0 ≤ f σ)
    (hf'm : StronglyMeasurable f') (hfK : ∀ σ σ', (∀ j ∈ K, σ j = σ' j) → f σ = f σ')
    (hf'K : ∀ σ σ', (∀ j ∈ K, σ j = σ' j) → f' σ = f' σ')
    (hf'i : ∀ σ, f' (Function.update σ i (σ i ∘ Equiv.swap a b)) = -f' σ)
    (hf' : ∀ σ, ‖f' σ‖ ≤ Q * f σ) :
    ∫ ω, ‖(∫ σ, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) • f σ ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η)⁻¹ •
        ∫ σ, exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) • f' σ ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η‖
      ∂dilutedDisorder ι p ν lam ≤
      Q * (p - 1 : ℕ) / (Fintype.card ι - 1 : ℕ) * (K.card * γ +
        2 * (K.card * B + B' + (p - 1 : ℕ) * B * (1 + γ * ∫ t, exp (4 * Sθ t) ∂ν)) * γ *
          (∫ t, Sθ t * exp (4 * Sθ t) ∂ν) * exp (γ * ((∫ t, exp (4 * Sθ t) ∂ν) - 1))) := by
  have : Nonempty T := nonempty_of_isProbabilityMeasure ν
  have : Nonempty X := nonempty_of_isProbabilityMeasure η
  have hS0 (t) : 0 ≤ Sθ t := (abs_nonneg _).trans (hθ t fun _ => Classical.arbitrary X)
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hγ
  have hVi := integrable_exp_mul_of_integrable_mul_exp hSm.aemeasurable (ae_of_all _ hS0) 4 hU
  have hUU : ∫ t, exp (4 * Sθ t) * Sθ t ∂ν = ∫ t, Sθ t * exp (4 * Sθ t) ∂ν :=
    integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)
  have hU0 : 0 ≤ ∫ t, Sθ t * exp (4 * Sθ t) ∂ν :=
    integral_nonneg fun t => mul_nonneg (hS0 t) (exp_pos _).le
  have hV1 := one_le_integral_exp_mul (by norm_num) (ae_of_all _ hS0) hVi
  have hlam' : (lam : ℝ) * (Fintype.card ι - 1 - 1).choose (p - 1) ≤ γ₀ :=
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_choose _ (Nat.sub_le _ _))
      (NNReal.coe_nonneg _)) (hγ.trans hγ₀)
  -- the compound Poisson expectation, whose parameter `Λ` is at most `γ`
  have hcomp := lintegral_ofReal_affine_mul_prod_mul_sum_pi_poisson_infinitePi ν
    (fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val {i}} => lam)
    (a := K.card * B + B') (b := (p - 1 : ℕ) * B) (by positivity) (by positivity) hSm
    (measurable_exp.comp (hSm.const_mul 4)) hS0 (fun _ => (exp_pos _).le) hVi
    (by simpa only [Function.comp_apply, mul_comm] using hU)
  simp only [Function.comp_apply, hUU] at hcomp
  have hΛ : ((∑ _C : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val {i}}, lam : ℝ≥0) : ℝ) ≤
      γ := by
    calc _ = (lam : ℝ) * Fintype.card {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val {i}} :=
          by simp only [sum_const, card_univ, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
            mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (by exact_mod_cast card_clause_not_disjoint_singleton_le p i) (NNReal.coe_nonneg _)
      _ ≤ γ := hγ
  have hmono := affine_mul_mul_exp_mul_le (a := K.card * B + B') (b := (p - 1 : ℕ) * B)
    (by positivity) (by positivity) hU0 hV1 (NNReal.coe_nonneg _) hΛ
  have hY0 := (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (NNReal.coe_nonneg _)) hU0)
    (exp_pos _).le).trans hmono
  have hc₀ : 0 ≤ 2 * Q * (p - 1 : ℕ) / (Fintype.card ι - 1 : ℕ) := by positivity
  rw [integral_abs_gibbs_ratio_eq_cavity p hθm hθ ν η lam {i} (fun _ => Classical.arbitrary T) hQ
    hfm hf'm (fun σ => (abs_of_nonneg (hf0 σ)).trans_le (hfb σ)) hf']
  refine (integral_le_mul_measureReal_add_of_le_indicator_add hQ (mul_nonneg hc₀ hY0) (ae_of_all _
    (integral_abs_cavity_ratio_le_indicator_add p hθm hθ ν η hB hB' hC lam hlam' K i a b hQ
      hfm hfb hf0 hf'm hfK hf'K hf'i hf' fun _ => Classical.arbitrary T)) ?_).trans ?_
  · simp only [ENNReal.ofReal_mul hc₀]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hcomp]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hmono) zero_le
  · refine (add_le_add_left (mul_le_mul_of_nonneg_left
      (measureReal_exists_clause_ne_zero_not_disjoint_le p ν lam i K hN hγ) hQ) _).trans_eq ?_
    ring

end Induction

end SpinGlasses
