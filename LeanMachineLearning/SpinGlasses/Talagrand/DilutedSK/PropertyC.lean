/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Disorder
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PureState
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RareEvent
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegralRatio
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MulExpMoment
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Subtype
public import TauCeti.MeasureTheory.Integral.Bochner.Basic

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
  set A : Finset ι := {i}
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)
  set μτ := Measure.pi fun _ : {j // ¬ j ∉ A} => Measure.pi fun _ : κ => η
  set μρ := Measure.pi fun _ : {j // j ∉ A} => Measure.pi fun _ : κ => η
  set P := Measure.pi (fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
    (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
  set s := ∑ I, ∑ k ∈ range (rc I), Sθ (tc I k)
  set Ec : (ι → κ → X) → ℝ := fun σ => exp (∑ l, dilutedEnergy p θ rc tc fun j => σ j l)
  have hEc0 : ∀ σ, 0 < Ec σ := fun σ => exp_pos _
  have hEcb : ∀ σ, Ec σ ≤ exp (Fintype.card κ * s) := fun σ =>
    exp_sum_dilutedEnergy_le p θ rc tc hθ σ
  -- the cavity averages `Av (ℰ • f')` and `Av (ℰ • f)`
  set F' : ({j // j ∉ A} → κ → X) → E := fun ρ =>
    ∫ τ, Ec (e.symm (ρ, τ)) • f' (e.symm (ρ, τ)) ∂μτ
  set F : ({j // j ∉ A} → κ → X) → ℝ := fun ρ =>
    ∫ τ, Ec (e.symm (ρ, τ)) • f (e.symm (ρ, τ)) ∂μτ
  have hFm : Measurable F :=
    (stronglyMeasurable_integral_smul_exp_dilutedEnergy_glue p hθm' rc tc A η
      hfm.stronglyMeasurable).measurable
  have hF'm : StronglyMeasurable F' :=
    stronglyMeasurable_integral_smul_exp_dilutedEnergy_glue p hθm' rc tc A η hf'm
  have hF0 : ∀ ρ, 0 ≤ F ρ := fun ρ => integral_nonneg fun τ => smul_nonneg (hEc0 _).le (hf0 _)
  have hFb : ∀ ρ, F ρ ≤ exp (Fintype.card κ * s) * M := fun ρ => by
    refine (integral_mono_of_nonneg (ae_of_all _ fun τ => smul_nonneg (hEc0 _).le (hf0 _))
      (integrable_const (exp (Fintype.card κ * s) * M)) (ae_of_all _ fun τ => ?_)).trans
      (by simp)
    simp only [smul_eq_mul]
    exact mul_le_mul (hEcb _) (hfb _) (hf0 _) (exp_pos _).le
  have hfτ : ∀ ρ, Integrable (fun τ => f (e.symm (ρ, τ))) μτ := fun ρ =>
    (integrable_const M).mono' (hfm.comp (e.symm.measurable.comp
      measurable_prodMk_left)).aestronglyMeasurable
      (ae_of_all _ fun τ => by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]; exact hfb _)
  -- the sites of the cavity clauses, other than `i`
  set J : Finset {j // j ∉ A} := {j | ∃ I, rc I ≠ 0 ∧ j.val ∈ I.val}
  set K' : Finset {j // j ∉ A} := K.subtype (· ∉ A)
  have hJK : ∀ j ∈ J, j.val ∉ K := fun j hj hjK => by
    obtain ⟨I, hI, hjI⟩ := (mem_filter.1 hj).2
    exact disjoint_left.1 (hrc I hI).2 (mem_erase.2 ⟨fun h => j.property (by simp [A, h]), hjI⟩) hjK
  have hf'J : ∀ S ⊆ J, ∀ σ, f' ((S.map (Function.Embedding.subtype _)).piecewise
      (fun j => σ j ∘ Equiv.swap a b) σ) = f' σ := fun S hS σ =>
    hf'K _ _ fun j hj => Finset.piecewise_eq_of_notMem _ _ _ fun hjS => by
      obtain ⟨x, hx, rfl⟩ := mem_map.1 hjS
      exact hJK x (hS hx) hj
  have hact : ∀ I, rc I ≠ 0 → I.val ⊆ J.map (Function.Embedding.subtype _) ∪ A :=
      fun I hI j hj => by
    by_cases hji : j ∈ A
    · exact mem_union_right _ hji
    · exact mem_union_left _ (mem_map.2 ⟨⟨j, hji⟩, mem_filter.2 ⟨mem_univ _, I, hI, hj⟩, rfl⟩)
  -- Lemma 6.2.4 and the decomposition (6.31)
  have hanti : ∀ ρ, F' (J.piecewise (fun j => ρ j ∘ Equiv.swap a b) ρ) = -F' ρ := fun ρ =>
    integral_mul_exp_dilutedEnergy_piecewise_swap_eq_neg p θ rc tc A η J a b (hf'J J subset_rfl)
      (fun σ => by rw [Finset.piecewise_singleton]; exact hf'i σ) hact ρ
  obtain ⟨Fv, hFv⟩ : ∃ Fv : {j // j ∉ A} → ({j // j ∉ A} → κ → X) → E, ∀ v ρ, Fv v ρ =
      F' ({x ∈ J | x < v}.piecewise (fun j => ρ j ∘ Equiv.swap a b) ρ) -
        F' ({x ∈ J | x ≤ v}.piecewise (fun j => ρ j ∘ Equiv.swap a b) ρ) :=
    ⟨_, fun _ _ => rfl⟩
  have hdec : ∀ ρ, F' ρ = (2 : ℝ)⁻¹ • ∑ v ∈ J, Fv v ρ := fun ρ => by
    rw [eq_sum_piecewise_swap_sub_div_two (J := J) a b (F := F') hanti ρ]
    simp only [hFv]
  have hFvm : ∀ v, StronglyMeasurable (Fv v) := fun v => by
    rw [show Fv v = _ from funext (hFv v)]
    exact (hF'm.comp_measurable (measurable_piecewise_swap _ _ _)).sub
      (hF'm.comp_measurable (measurable_piecewise_swap _ _ _))
  -- Lemma 6.2.5: the increments are bounded by `Q_v F`
  obtain ⟨Sv, hSv⟩ : ∃ Sv : {j // j ∉ A} → ℝ, ∀ v,
      Sv v = ∑ I with v.val ∈ I.val, ∑ k ∈ range (rc I), Sθ (tc I k) := ⟨_, fun _ => rfl⟩
  have hSv0 : ∀ v, 0 ≤ Sv v := fun v => by
    rw [hSv]; exact sum_nonneg fun I _ => sum_nonneg fun k _ => hS0 _
  have hQv0 : ∀ v, 0 ≤ 4 * Q * Sv v * exp (4 * s) := fun v => by
    have := hSv0 v; positivity
  have hFvb : ∀ v ∈ J, ∀ ρ, ‖Fv v ρ‖ ≤ 4 * Q * Sv v * exp (4 * s) * F ρ := fun v hv ρ => by
    have hins : insert v {x ∈ J | x < v} = {x ∈ J | x ≤ v} := by
      ext x; simp only [mem_filter, mem_insert]
      constructor
      · rintro (rfl | ⟨hx, hxv⟩); exacts [⟨hv, le_rfl⟩, ⟨hx, hxv.le⟩]
      · rintro ⟨hx, hxv⟩; exact hxv.eq_or_lt.imp id fun h => ⟨hx, h⟩
    have h := abs_integral_mul_exp_dilutedEnergy_piecewise_swap_sub_le p hθm' rc tc hθ A η
      (S := {x ∈ J | x < v}) (j := v) (by simp) a b hf'm hf' (hf'J _ (filter_subset _ _))
      (hf'J _ (by rw [hins]; exact filter_subset _ _)) ρ (hfτ ρ)
    rw [hins] at h
    rw [hFv, hSv]
    exact h
  -- the functions depend only on the sites of `K' ∪ J`
  have hmem : ∀ j : {j // j ∉ A}, (j.val ∈ K ∨ ∃ I, rc I ≠ 0 ∧ j.val ∈ I.val) → j ∈ K' ∪ J :=
    fun j hj => by
    rcases hj with hjK | ⟨I, hI, hjI⟩
    · exact mem_union_left _ (mem_subtype.2 hjK)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, I, hI, hjI⟩)
  have hF'K : ∀ ρ ρ', (∀ j ∈ K' ∪ J, ρ j = ρ' j) → F' ρ = F' ρ' := fun ρ ρ' hρ =>
    integral_smul_exp_dilutedEnergy_glue_congr p rc tc A μτ hf'K fun j hj => hρ j (hmem j hj)
  have hFK : ∀ ρ ρ', (∀ j ∈ K' ∪ J, ρ j = ρ' j) → F ρ = F ρ' := fun ρ ρ' hρ =>
    integral_smul_exp_dilutedEnergy_glue_congr p rc tc A μτ hfK fun j hj => hρ j (hmem j hj)
  have hpw : ∀ (S : Finset {j // j ∉ A}) (ρ ρ' : {j // j ∉ A} → κ → X),
      (∀ j ∈ K' ∪ J, ρ j = ρ' j) → ∀ j ∈ K' ∪ J,
      S.piecewise (fun j => ρ j ∘ Equiv.swap a b) ρ j =
        S.piecewise (fun j => ρ' j ∘ Equiv.swap a b) ρ' j := fun S ρ ρ' hρ j hj => by
    by_cases hjS : j ∈ S
    · simp [Finset.piecewise_eq_of_mem _ _ _ hjS, hρ j hj]
    · simp [Finset.piecewise_eq_of_notMem _ _ _ hjS, hρ j hj]
  have hFvK : ∀ v ρ ρ', (∀ j ∈ K' ∪ J, ρ j = ρ' j) → Fv v ρ = Fv v ρ' := fun v ρ ρ' hρ => by
    rw [hFv, hFv, hF'K _ _ (hpw _ ρ ρ' hρ), hF'K _ _ (hpw _ ρ ρ' hρ)]
  have hFvanti : ∀ v ∈ J, ∀ ρ, Fv v (Function.update ρ v (ρ v ∘ Equiv.swap a b)) = -Fv v ρ :=
    fun v hv ρ => by
      simp only [hFv]
      exact piecewise_swap_filter_sub_update hv a b F' ρ
  -- Gibbs integrals of the cavity system
  obtain ⟨w, hw⟩ : ∃ w : ({J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T)) →
      ({j // j ∉ A} → κ → X) → ℝ, ∀ ω₀ ρ,
      w ω₀ ρ = exp (∑ l, dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2)
        fun j => ρ j l) := ⟨_, fun _ _ => rfl⟩
  simp only [← hw]
  have hwint : ∀ ω₀ {g : ({j // j ∉ A} → κ → X) → E} {Mg : ℝ}, StronglyMeasurable g →
      (∀ ρ, ‖g ρ‖ ≤ Mg) → Integrable (fun ρ => w ω₀ ρ • g ρ) μρ := fun ω₀ g Mg hg hgb => by
    simp only [hw]
    exact integrable_smul_exp_sum_dilutedEnergy p hθm' hθ _ _ (g := fun _ => 1) (c := Mg)
      (integrable_const 1) hg.aestronglyMeasurable measurable_id fun ρ => by simpa using hgb ρ
  have hFvabs : ∀ v ∈ J, ∀ ρ, ‖Fv v ρ‖ ≤ 4 * Q * Sv v * exp (4 * s) *
      (exp (Fintype.card κ * s) * M) := fun v hv ρ =>
    (hFvb v hv ρ).trans (mul_le_mul_of_nonneg_left (hFb ρ) (hQv0 v))
  have hden : StronglyMeasurable fun ω₀ => ∫ ρ, w ω₀ ρ • F ρ ∂μρ := by
    simp only [hw]
    exact stronglyMeasurable_integral_smul_exp_dilutedEnergy p hθm hFm.stronglyMeasurable μρ
  have hnum : ∀ {g : ({j // j ∉ A} → κ → X) → E}, StronglyMeasurable g →
      StronglyMeasurable fun ω₀ => ∫ ρ, w ω₀ ρ • g ρ ∂μρ := fun {g} hg => by
    simp only [hw]
    exact stronglyMeasurable_integral_smul_exp_dilutedEnergy p hθm hg μρ
  -- each ratio is bounded, hence integrable in the disorder
  have hratio : ∀ v ∈ J, ∀ ω₀, ‖(∫ ρ, w ω₀ ρ • F ρ ∂μρ)⁻¹ • ∫ ρ, w ω₀ ρ • Fv v ρ ∂μρ‖ ≤
      4 * Q * Sv v * exp (4 * s) := fun v hv ω₀ =>
    norm_inv_integral_smul_integral_le (hQv0 v) <| .of_forall fun ρ => by
      have hw0 : 0 < w ω₀ ρ := by rw [hw]; exact exp_pos _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw0, smul_eq_mul]
      calc w ω₀ ρ * ‖Fv v ρ‖ ≤ w ω₀ ρ * (4 * Q * Sv v * exp (4 * s) * F ρ) :=
            mul_le_mul_of_nonneg_left (hFvb v hv ρ) hw0.le
        _ = _ := by ring
  have hratioint : ∀ v ∈ J, Integrable (fun ω₀ =>
      ‖(∫ ρ, w ω₀ ρ • F ρ ∂μρ)⁻¹ • ∫ ρ, w ω₀ ρ • Fv v ρ ∂μρ‖) P := fun v hv =>
    (integrable_const (4 * Q * Sv v * exp (4 * s))).mono'
      (((hden.measurable.inv.stronglyMeasurable).smul (hnum (hFvm v))).norm.aestronglyMeasurable)
      (ae_of_all _ fun ω₀ => by rw [Real.norm_eq_abs, abs_norm]; exact hratio v hv ω₀)
  -- the decomposition of `⟨Av ℰ • f'⟩₋`
  have hsplit : ∀ ω₀, ‖(∫ ρ, w ω₀ ρ • F ρ ∂μρ)⁻¹ • ∫ ρ, w ω₀ ρ • F' ρ ∂μρ‖ ≤
      (∑ v ∈ J, ‖(∫ ρ, w ω₀ ρ • F ρ ∂μρ)⁻¹ • ∫ ρ, w ω₀ ρ • Fv v ρ ∂μρ‖) / 2 := fun ω₀ => by
    have h : ∫ ρ, w ω₀ ρ • F' ρ ∂μρ = (2 : ℝ)⁻¹ • ∑ v ∈ J, ∫ ρ, w ω₀ ρ • Fv v ρ ∂μρ := by
      calc ∫ ρ, w ω₀ ρ • F' ρ ∂μρ = ∫ ρ, (2 : ℝ)⁻¹ • ∑ v ∈ J, w ω₀ ρ • Fv v ρ ∂μρ :=
            integral_congr_ae (ae_of_all _ fun ρ => by
              simp only
              rw [hdec ρ, smul_comm, Finset.smul_sum])
        _ = _ := by
            rw [integral_smul, integral_finsetSum _ fun v hv => hwint ω₀ (hFvm v) (hFvabs v hv)]
    rw [h, smul_comm, Finset.smul_sum, norm_smul, norm_inv, Real.norm_ofNat, div_eq_inv_mul]
    gcongr
    exact norm_sum_le _ _
  -- Property `C` for the cavity system
  have hcard : Fintype.card {j // j ∉ A} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, card_singleton]
  have hIH : ∀ v ∈ J, ∫ ω₀, ‖(∫ ρ, w ω₀ ρ • F ρ ∂μρ)⁻¹ • ∫ ρ, w ω₀ ρ • Fv v ρ ∂μρ‖ ∂P ≤
      ((K' ∪ J).card * B + B') * (4 * Q * Sv v * exp (4 * s)) / (Fintype.card ι - 1 : ℕ) :=
    fun v hv => by
      have h := hC {j // j ∉ A} hcard κ lam hlam (K' ∪ J) v a b (hQv0 v) hFm ⟨_, hFb⟩ hF0
        (hFvm v) hFK (hFvK v) (fun ρ => by convert hFvanti v hv ρ) (hFvb v hv)
      simp only [← hw] at h
      exact h
  -- counting
  have hsumS : ∑ v ∈ J, Sv v ≤ (p - 1 : ℕ) * s := by
    refine (sum_le_univ_sum_of_nonneg fun v => hSv0 v).trans_eq ?_
    simp only [hSv]
    rw [sum_sum_filter_mem_clause_eq p i fun I hI => (hrc I fun h => hI ?_).1, nsmul_eq_mul]
    simp [h]
  have hcardKJ : ((K' ∪ J).card : ℝ) ≤ K.card + (p - 1 : ℕ) * ∑ I, (rc I : ℝ) := by
    have hJ := card_filter_exists_mem_clause_le p i fun I hI => (hrc I hI).1
    have hK' : K'.card ≤ K.card := by rw [card_subtype]; exact card_filter_le _ _
    exact_mod_cast (card_union_le _ _).trans (add_le_add hK' hJ)
  set c := ((K.card + (p - 1 : ℕ) * ∑ I, (rc I : ℝ)) * B + B')
  have hc : 0 ≤ c := add_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg
    (Nat.cast_nonneg _) (sum_nonneg fun I _ => Nat.cast_nonneg _))) hB) hB'
  set D : ℝ := ((Fintype.card ι - 1 : ℕ) : ℝ)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  calc ∫ ω₀, ‖(∫ ρ, w ω₀ ρ • F ρ ∂μρ)⁻¹ • ∫ ρ, w ω₀ ρ • F' ρ ∂μρ‖ ∂P
      ≤ ∫ ω₀, (∑ v ∈ J, ‖(∫ ρ, w ω₀ ρ • F ρ ∂μρ)⁻¹ • ∫ ρ, w ω₀ ρ • Fv v ρ ∂μρ‖) / 2 ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          ((integrable_finsetSum _ hratioint).div_const 2) (ae_of_all _ hsplit)
    _ = (∑ v ∈ J, ∫ ω₀, ‖(∫ ρ, w ω₀ ρ • F ρ ∂μρ)⁻¹ • ∫ ρ, w ω₀ ρ • Fv v ρ ∂μρ‖ ∂P) / 2 := by
        rw [integral_div, integral_finsetSum _ hratioint]
    _ ≤ (∑ v ∈ J, c * (4 * Q * Sv v * exp (4 * s)) / D) / 2 :=
        div_le_div_of_nonneg_right (sum_le_sum fun v hv => (hIH v hv).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (add_le_add (mul_le_mul_of_nonneg_right hcardKJ hB) le_rfl) (hQv0 v)) hD))
          two_pos.le
    _ = c * 4 * Q * exp (4 * s) / D * (∑ v ∈ J, Sv v) / 2 := by
        rw [Finset.mul_sum J (fun v => Sv v) (c * 4 * Q * exp (4 * s) / D)]
        congr 1
        exact sum_congr rfl fun v _ => by ring
    _ ≤ c * 4 * Q * exp (4 * s) / D * ((p - 1 : ℕ) * s) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsumS (div_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg hc (by norm_num)) hQ) (exp_pos _).le) hD))
          two_pos.le
    _ = _ := by ring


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
  have hfabs : ∀ σ, |f σ| ≤ M := fun σ => by rw [abs_of_nonneg (hf0 σ)]; exact hfb σ
  have hf'b : ∀ σ, ‖f' σ‖ ≤ Q * M := fun σ =>
    (hf' σ).trans (mul_le_mul_of_nonneg_left (hfb σ) hQ)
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
    rw [← integral_mul_exp_dilutedEnergy_glue_eq_cavity p hθm' hθ η {i} t₀ ω₀ ω₁ hf'm hf'b,
      ← integral_mul_exp_dilutedEnergy_glue_eq_cavity p hθm' hθ η {i} t₀ ω₀ ω₁
        hfm.stronglyMeasurable hfabs]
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
    have hR : ∑ I, (((if h : Disjoint I.val {i} then 0 else (ω₁ ⟨I, h⟩).1 : ℕ)) : ℝ) =
        ∑ C, ((ω₁ C).1 : ℝ) := by
      rw [← Fintype.sum_dite_eq_sum_subtype (fun I : {I : Finset ι // I.card = p} =>
        ¬ Disjoint I.val {i}) fun C => ((ω₁ C).1 : ℝ)]
      exact sum_congr rfl fun I _ => by by_cases h : Disjoint I.val {i} <;> simp [h]
    have hS : ∑ I, ∑ k ∈ range (if h : Disjoint I.val {i} then 0 else (ω₁ ⟨I, h⟩).1),
        Sθ ((if h : Disjoint I.val {i} then t₀ else (ω₁ ⟨I, h⟩).2) k) =
        ∑ C, ∑ k ∈ range (ω₁ C).1, Sθ ((ω₁ C).2 k) := by
      rw [← Fintype.sum_dite_eq_sum_subtype (fun I : {I : Finset ι // I.card = p} =>
        ¬ Disjoint I.val {i}) fun C => ∑ k ∈ range (ω₁ C).1, Sθ ((ω₁ C).2 k)]
      exact sum_congr rfl fun I _ => by by_cases h : Disjoint I.val {i} <;> simp [h]
    have hE : exp (4 * ∑ C, ∑ k ∈ range (ω₁ C).1, Sθ ((ω₁ C).2 k)) =
        ∏ C, ∏ k ∈ range (ω₁ C).1, exp (4 * Sθ ((ω₁ C).2 k)) := by
      rw [mul_sum, exp_sum]
      simp_rw [mul_sum, exp_sum]
    rw [hR, hS, hE]
    push_cast
    ring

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
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => Classical.arbitrary X)
  have hfabs : ∀ σ, |f σ| ≤ M := fun σ => by rw [abs_of_nonneg (hf0 σ)]; exact hfb σ
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hγ
  have hhm : Measurable fun t => exp (4 * Sθ t) := measurable_exp.comp (hSm.const_mul 4)
  have hVi := integrable_exp_mul_of_integrable_mul_exp hSm.aemeasurable (ae_of_all _ hS0) 4 hU
  have hUi : Integrable (fun t => exp (4 * Sθ t) * Sθ t) ν := by
    simp_rw [mul_comm (exp _)]; exact hU
  set U := ∫ t, Sθ t * exp (4 * Sθ t) ∂ν with hUdef
  set V := ∫ t, exp (4 * Sθ t) ∂ν with hVdef
  have hUU : ∫ t, exp (4 * Sθ t) * Sθ t ∂ν = U :=
    integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)
  have hU0 : 0 ≤ U := integral_nonneg fun t => mul_nonneg (hS0 t) (exp_pos _).le
  have hV1 : 1 ≤ V := one_le_integral_exp_mul (by norm_num) (ae_of_all _ hS0) hVi
  have hlam' : (lam : ℝ) * (Fintype.card ι - 1 - 1).choose (p - 1) ≤ γ₀ :=
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_choose _ (Nat.sub_le _ _))
      lam.val_nonneg) (hγ.trans hγ₀)
  have hpt := integral_abs_cavity_ratio_le_indicator_add p hθm hθ ν η hB hB' hC lam hlam' K i a b hQ
    hfm hfb hf0 hf'm hfK hf'K hf'i hf' (fun _ => Classical.arbitrary T)
  set D : ℝ := ((Fintype.card ι - 1 : ℕ) : ℝ) with hDdef
  have hD : 0 < D := Nat.cast_pos.2 (by omega)
  set q : ℝ := ((p - 1 : ℕ) : ℝ)
  have hq : 0 ≤ q := Nat.cast_nonneg _
  rw [integral_abs_gibbs_ratio_eq_cavity p hθm hθ ν η lam {i} (fun _ => Classical.arbitrary T) hQ
    hfm hf'm hfabs hf']
  set Pm := Measure.pi (fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val {i}} =>
    (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
  set Ω₁ := {ω : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val {i}} → ℕ × (ℕ → T) |
    ∃ C, (ω C).1 ≠ 0 ∧ ¬ Disjoint (C.val.val.erase i) K}
  have hΩm : MeasurableSet Ω₁ := by
    have h : Ω₁ = ⋃ C ∈ (univ.filter fun C : {I : {I : Finset ι // I.card = p} //
        ¬ Disjoint I.val {i}} => ¬ Disjoint (C.val.val.erase i) K), {ω | (ω C).1 ≠ 0} := by
      ext ω; simp [Ω₁, and_comm]
    rw [h]
    exact Finset.measurableSet_biUnion _ fun C _ =>
      (measurable_fst.comp (measurable_pi_apply C)) (measurableSet_singleton 0).compl
  obtain ⟨Xf, hXf⟩ : ∃ Xf : ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val {i}} →
      ℕ × (ℕ → T)) → ℝ, ∀ ω, Xf ω = (K.card * B + B' + q * B * ∑ C, (ω C).1) *
        (∏ C, ∏ k ∈ range (ω C).1, exp (4 * Sθ ((ω C).2 k))) *
        ∑ C, ∑ k ∈ range (ω C).1, Sθ ((ω C).2 k) := ⟨_, fun _ => rfl⟩
  have hX0 : ∀ ω, 0 ≤ Xf ω := fun ω => by
    rw [hXf]
    have h1 : 0 ≤ ∑ C, ∑ k ∈ range (ω C).1, Sθ ((ω C).2 k) :=
      sum_nonneg fun C _ => sum_nonneg fun k _ => hS0 _
    positivity
  simp only [← hXf] at hpt
  set c₀ := 2 * Q * q / D
  have hc₀ : 0 ≤ c₀ := by positivity
  -- the compound Poisson expectation
  have hcomp := lintegral_ofReal_affine_mul_prod_mul_sum_pi_poisson_infinitePi ν
    (fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val {i}} => lam)
    (a := K.card * B + B') (b := q * B) (by positivity) (by positivity) hSm hhm hS0
    (fun _ => (exp_pos _).le) hVi hUi
  simp only [← hXf, hUU] at hcomp
  set Λ : ℝ := ((∑ _C : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val {i}}, lam : ℝ≥0) : ℝ)
  have hΛ : Λ ≤ γ := by
    refine le_trans ?_ hγ
    simp only [Λ, NNReal.coe_sum, sum_const, card_univ, nsmul_eq_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_clause_not_disjoint_singleton_le p i)
      lam.val_nonneg
  have hΛ0 : 0 ≤ Λ := NNReal.coe_nonneg _
  -- the rare event (nonnegativity is proved by hand below: `positivity` is slow in this context)
  have hKqγ : 0 ≤ K.card * q * γ / D :=
    div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hq) hγ0) hD.le
  have hP : Pm Ω₁ ≤ ENNReal.ofReal (K.card * q * γ / D) := by
    have h := measure_exists_clause_ne_zero_not_disjoint_le p ν lam i K
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hKqγ]
    have h' := ENNReal.toReal_mono (by finiteness) h
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal] at h'
    rw [le_div_iff₀ hD]
    have hK : ((K.erase i).card : ℝ) ≤ K.card := by exact_mod_cast card_erase_le
    calc (Pm Ω₁).toReal * D = D * (Pm Ω₁).toReal := mul_comm _ _
      _ ≤ lam * ((K.erase i).card * ((p - 1 : ℕ) * (Fintype.card ι - 1).choose (p - 1)) : ℕ) :=
          h'
      _ = (K.erase i).card * q * ((lam : ℝ) * (Fintype.card ι - 1).choose (p - 1)) := by
          push_cast; ring
      _ ≤ K.card * q * γ := mul_le_mul (mul_le_mul_of_nonneg_right hK hq) hγ
          (mul_nonneg lam.val_nonneg (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) hq)
  -- the bracket `c = |K| B + B* + (p - 1) B (1 + Λ V)` is nonnegative and monotone in `Λ`
  have hV0 : 0 ≤ V := by linarith
  have hc0 : 0 ≤ K.card * B + B' + q * B * (1 + Λ * V) :=
    add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) hB')
      (mul_nonneg (mul_nonneg hq hB) (add_nonneg zero_le_one (mul_nonneg hΛ0 hV0)))
  have hc : K.card * B + B' + q * B * (1 + Λ * V) ≤ K.card * B + B' + q * B * (1 + γ * V) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hΛ hV0)) (mul_nonneg hq hB))
  have hY : 0 ≤ (K.card * B + B' + q * B * (1 + γ * V)) * γ * U * exp (γ * (V - 1)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (hc0.trans hc) hγ0) hU0) (exp_pos _).le
  have hmono : (K.card * B + B' + q * B * (1 + Λ * V)) * Λ * U * exp (Λ * (V - 1)) ≤
      (K.card * B + B' + q * B * (1 + γ * V)) * γ * U * exp (γ * (V - 1)) :=
    mul_le_mul (mul_le_mul (mul_le_mul hc hΛ hΛ0 (hc0.trans hc)) le_rfl hU0
      (mul_nonneg (hc0.trans hc) hγ0))
      (exp_le_exp.2 (mul_le_mul_of_nonneg_right hΛ (sub_nonneg.2 hV1)))
      (exp_pos _).le (mul_nonneg (mul_nonneg (hc0.trans hc) hγ0) hU0)
  have htarget : 0 ≤ Q * q / D * (K.card * γ + 2 * (K.card * B + B' + q * B * (1 + γ * V)) *
      γ * U * exp (γ * (V - 1))) :=
    mul_nonneg (div_nonneg (mul_nonneg hQ hq) hD.le)
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ0) (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg zero_le_two (hc0.trans hc)) hγ0) hU0) (exp_pos _).le))
  rw [← ENNReal.ofReal_le_ofReal_iff htarget]
  refine TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans ?_
  calc _ ≤ ∫⁻ ω₁, (Ω₁.indicator (fun _ => ENNReal.ofReal Q) ω₁ +
        ENNReal.ofReal c₀ * ENNReal.ofReal (Xf ω₁)) ∂Pm := by
        refine lintegral_mono fun ω₁ => (ENNReal.ofReal_le_ofReal (hpt ω₁)).trans_eq ?_
        rw [ENNReal.ofReal_add (Set.indicator_nonneg (fun _ _ => hQ) ω₁)
          (mul_nonneg hc₀ (hX0 ω₁)), ENNReal.ofReal_mul hc₀]
        congr 1
        rw [Set.indicator_apply, Set.indicator_apply]
        split_ifs <;> simp
    _ = ENNReal.ofReal Q * Pm Ω₁ + ENNReal.ofReal c₀ *
        ENNReal.ofReal ((K.card * B + B' + q * B * (1 + Λ * V)) * Λ * U * exp (Λ * (V - 1))) := by
        rw [lintegral_add_left (measurable_const.indicator hΩm), lintegral_indicator_const hΩm,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hcomp]
    _ ≤ ENNReal.ofReal Q * ENNReal.ofReal (K.card * q * γ / D) + ENNReal.ofReal c₀ *
        ENNReal.ofReal ((K.card * B + B' + q * B * (1 + γ * V)) * γ * U * exp (γ * (V - 1))) :=
        add_le_add (mul_le_mul_of_nonneg_left hP zero_le)
          (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hmono) zero_le)
    _ = _ := by
        rw [← ENNReal.ofReal_mul hQ, ← ENNReal.ofReal_mul hc₀,
          ← ENNReal.ofReal_add (mul_nonneg hQ hKqγ) (mul_nonneg hc₀ hY)]
        refine congrArg ENNReal.ofReal ?_
        simp only [c₀]
        ring

end Induction

end SpinGlasses
