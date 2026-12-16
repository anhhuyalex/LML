/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhSigmoid
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Integral.Prod
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedSmul
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedMeasurable

/-!
# Exponential tilts of counting measure on a finite space

Finite Gibbs expectations, their product and fiber formulas, and measurability in
an external parameter. The statements concern Mathlib's tilted counting measure;
there is no spin model, Gaussian assumption or separate Gibbs-measure definition.
-/

@[expose] public section

open ProbabilityTheory Finset

namespace MeasureTheory

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The partition function is the moment-generating function of the energy for the counting
measure: `Z(β) = ∑ₐ exp (β H a)`. -/
lemma mgf_count (H : α → ℝ) (β : ℝ) :
    mgf H Measure.count β = ∑ a, Real.exp (β * H a) :=
  integral_count _

/-- **The Gibbs average:** the expectation of an observable `g`, valued in any real Banach space,
under the tilt of the counting measure by `f` is `∑ₐ (exp (f a) / ∑ᵦ exp (f b)) • g(a)`. -/
theorem integral_count_tilted_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : α → ℝ) (g : α → E) :
    ∫ a, g a ∂(Measure.count.tilted f) =
      ∑ a, (Real.exp (f a) / (∑ b, Real.exp (f b))) • g a := by
  rw [integral_tilted, integral_count, integral_count]

/-- **The Gibbs average** of a real observable: the expectation of `g` under the tilt of the
counting measure by `f` is `∑ₐ (exp (f a) / ∑ᵦ exp (f b)) g(a)`.  For `f = β H` this is the Gibbs
average at inverse temperature `β`; for `f = y + h` it is the average under a random field `y` and
a deterministic bias `h`.  See `integral_count_tilted_smul` for observables valued in a normed
space. -/
theorem integral_count_tilted (f g : α → ℝ) :
    ∫ a, g a ∂(Measure.count.tilted f) =
      ∑ a, Real.exp (f a) / (∑ b, Real.exp (f b)) * g a :=
  integral_count_tilted_smul f g

omit [Fintype α] in
/-- **Equivariance of finite Gibbs averages.**  Reindexing a finite configuration space along an
equivalence transports both the energy and the observable.  This packages the algebra needed to
move a distinguished coordinate to or from a product type, without introducing a model-specific
Gibbs measure. -/
theorem integral_count_tilted_equiv {β E : Type*} [Finite α] [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [NormedAddCommGroup E] [NormedSpace ℝ E] (e : α ≃ β)
    (f : β → ℝ) (g : β → E) :
    ∫ b, g b ∂(Measure.count.tilted f) =
      ∫ a, g (e a) ∂(Measure.count.tilted fun a => f (e a)) := by
  let ψ : α ≃ᵐ β :=
    { toEquiv := e
      measurable_toFun := measurable_of_finite _
      measurable_invFun := measurable_of_finite _ }
  exact (MeasurePreserving.integral_tilted_comp (e := ψ) (measurePreserving_count_equiv e) f g).symm

/-- **Disintegrating a finite Gibbs average over a finite fibre.**  If the energy on
`α × ε` is `A a + B a e`, its Gibbs average is the quotient of the corresponding fibrewise
weighted sums.  This is deliberately stated for arbitrary finite types: a last Ising spin is
the specialization `ε = ℤˣ`, while the same identity also applies to Potts spins and finite
latent variables. -/
theorem integral_count_tilted_fiber (A : α → ℝ) {ε : Type*} [Fintype ε]
    [MeasurableSpace ε] [MeasurableSingletonClass ε] (B : α → ε → ℝ)
    (g : α → ε → ℝ) :
    ∫ x : α × ε, g x.1 x.2 ∂(Measure.count.tilted fun x => A x.1 + B x.1 x.2) =
      (∑ a, Real.exp (A a) * ∑ e, Real.exp (B a e) * g a e) /
        (∑ a, Real.exp (A a) * ∑ e, Real.exp (B a e)) := by
  rw [integral_count_tilted]
  simp only [Fintype.sum_prod_type, Real.exp_add]
  have hden :
      (∑ a, ∑ e, Real.exp (A a) * Real.exp (B a e)) =
        ∑ a, Real.exp (A a) * ∑ e, Real.exp (B a e) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum]
  rw [hden]
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  calc
    _ = ∑ e, (Real.exp (A a) * (Real.exp (B a e) * g a e)) *
        (∑ a, Real.exp (A a) * ∑ e, Real.exp (B a e))⁻¹ := by
      apply Finset.sum_congr rfl
      intro e he
      ring
    _ = (∑ e, Real.exp (A a) * (Real.exp (B a e) * g a e)) *
        (∑ a, Real.exp (A a) * ∑ e, Real.exp (B a e))⁻¹ := by
      rw [Finset.sum_mul]
    _ = _ := by rw [Finset.mul_sum]

/-- **Two replicas of a Gibbs measure as a double sum.**  A function of two independent replicas
integrates against the product of two Gibbs measures to the double sum with the Gibbs weights
`exp (f a) / ∑_b exp (f b)`. -/
theorem integral_pi_fin_two_count_tilted (f : α → ℝ) (Θ : α → α → ℝ) :
    ∫ σ : Fin 2 → α, Θ (σ 0) (σ 1) ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted f) =
      ∑ x, ∑ y, Real.exp (f x) / (∑ b, Real.exp (f b)) *
        (Real.exp (f y) / ∑ b, Real.exp (f b)) * Θ x y := by
  rw [integral_pi_fin_two]
  simp_rw [integral_count_tilted, Finset.mul_sum, mul_assoc]

/-- **The Gibbs weight:** the tilt of the counting measure by `f` gives mass
`exp (f a) / ∑ᵦ exp (f b)` to `a`. -/
theorem real_count_tilted_singleton (f : α → ℝ) (a : α) :
    (Measure.count.tilted f).real {a} = Real.exp (f a) / ∑ b, Real.exp (f b) := by
  rw [Measure.real, tilted_apply_eq_ofReal_integral' _ (measurableSet_singleton a),
    ENNReal.toReal_ofReal (by positivity), integral_singleton]
  simp

/-- **The Gibbs mass of a finite set is a ratio of sums:**
`(count.tilted f).real A = (∑ a ∈ A, exp (f a)) / ∑ b, exp (f b)`. -/
theorem real_count_tilted_finset (f : α → ℝ) (A : Finset α) :
    (Measure.count.tilted f).real (A : Set α) =
      (∑ a ∈ A, Real.exp (f a)) / ∑ b, Real.exp (f b) := by
  rw [← sum_measureReal_singleton A, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => real_count_tilted_singleton f a

omit [Fintype α] in
/-- The mean of a single Ising spin with energy `s y` is `tanh y`. -/
theorem integral_count_tilted_units_int_eq_tanh (y : ℝ) :
    (∫ s : ℤˣ, (s : ℝ) ∂Measure.count.tilted (fun s : ℤˣ => (s : ℝ) * y)) = Real.tanh y := by
  rw [integral_count_tilted, sum_units_int, sum_units_int]
  simp only [Units.val_one, Units.val_neg, Int.cast_neg, Int.cast_one, one_mul, neg_one_mul,
    mul_one, mul_neg_one]
  rw [Real.tanh_eq]
  ring

omit [Fintype α] in
/-- **The two-point conditional law of a Gibbs measure:** given that the configuration is `a` or
`b`, it is `a` with probability `(1 + tanh ((f a - f b) / 2)) / 2`. -/
theorem real_cond_pair_count_tilted [Finite α] (f : α → ℝ) {a b : α} (hab : a ≠ b) :
    ((Measure.count.tilted f)[|{a, b}]).real {a} = (1 + Real.tanh ((f a - f b) / 2)) / 2 := by
  classical
  have := Fintype.ofFinite α
  have : Nonempty α := ⟨a⟩
  have hZ : 0 < ∑ c, Real.exp (f c) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hinter : ({a, b} : Set α) ∩ {a} = {a} := by simp
  have hpair : (Measure.count.tilted f).real {a, b} =
      (Real.exp (f a) + Real.exp (f b)) / ∑ c, Real.exp (f c) := by
    rw [← Finset.coe_pair, real_count_tilted_finset, Finset.sum_pair hab]
  rw [measureReal_def, ProbabilityTheory.cond_apply (Set.toFinite _).measurableSet, hinter,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, hpair,
    real_count_tilted_singleton, inv_div, div_mul_div_cancel₀' hZ.ne',
    ← Real.exp_add_div_exp_add_add_exp_sub ((f a + f b) / 2)]
  ring_nf

omit [Fintype α] in
/-- **The Gibbs measure depends measurably on the disorder:** if the energies `f ω a` are
measurable in the parameter `ω` for each state `a`, then so is `ω ↦ Measure.count.tilted (f ω)`
(as a map into `Measure α`). This specializes TauCeti's measurable-tilting argument via
`Measure.measurable_tilted`. -/
theorem measurable_count_tilted [Finite α] {Ω : Type*} [MeasurableSpace Ω] (f : Ω → α → ℝ)
    (hf : ∀ a, Measurable fun ω => f ω a) :
    Measurable fun ω => (Measure.count : Measure α).tilted (f ω) :=
  (Measure.count : Measure α).measurable_tilted (measurable_from_prod_countable_left hf)

omit [Fintype α] in
/-- **A Gibbs average of a parameter-dependent observable is measurable in the parameter:** on a
countable space, if the energies `f ω a` and the observables `φ ω a` are measurable in `ω` for each
state `a`, so is `ω ↦ ∫ φ ω d(count.tilted (f ω))`. No integrability is needed. The observables
may take values in any second-countable real normed space with its Borel σ-algebra. The proof
uses TauCeti's measurable-tilting argument via `stronglyMeasurable_integral_tilted_dep`. -/
theorem measurable_integral_count_tilted_dep [Countable α] {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (f : Ω → α → ℝ) (hf : ∀ a, Measurable fun ω => f ω a) (φ : Ω → α → E)
    (hφ : ∀ a, Measurable fun ω => φ ω a) :
    Measurable fun ω => ∫ a, φ ω a ∂(Measure.count.tilted (f ω)) := by
  have hf' : Measurable fun z : Ω × α => f z.1 z.2 := measurable_from_prod_countable_left hf
  have hφ' : Measurable fun z : Ω × α => φ z.1 z.2 := measurable_from_prod_countable_left hφ
  exact (stronglyMeasurable_integral_tilted_dep hf' hφ'.stronglyMeasurable).measurable

omit [Fintype α] in
/-- **A Gibbs average is measurable in the disorder:** on a countable space, if the energies
`f ω a` are measurable in `ω`, so is `ω ↦ ∫ φ d(count.tilted (f ω))` for every observable `φ`,
valued in any second-countable real normed space with its Borel σ-algebra. -/
theorem measurable_integral_count_tilted [Countable α] {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (f : Ω → α → ℝ) (hf : ∀ a, Measurable fun ω => f ω a) (φ : α → E) :
    Measurable fun ω => ∫ a, φ a ∂(Measure.count.tilted (f ω)) :=
  measurable_integral_count_tilted_dep f hf (fun _ => φ) fun _ => measurable_const

omit [Fintype α] in
instance [Finite α] [Nonempty α] (f : α → ℝ) : IsProbabilityMeasure (Measure.count.tilted f) :=
  isProbabilityMeasure_tilted Integrable.of_finite

omit [MeasurableSingletonClass α] in
/-- The average of a vector-valued `g` over a probability measure on a finite space is at most
`∑ₐ ‖g a‖` in norm. -/
theorem norm_integral_le_sum_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure α) [IsProbabilityMeasure μ] (g : α → E) :
    ‖∫ a, g a ∂μ‖ ≤ ∑ a, ‖g a‖ := by
  refine (norm_integral_le_of_norm_le_const (C := ∑ a, ‖g a‖) (ae_of_all _ fun a => ?_)).trans ?_
  · exact Finset.single_le_sum (f := fun b => ‖g b‖) (fun _ _ => norm_nonneg _) (mem_univ a)
  · simp

/-- The Gibbs average of `g` is at most `∑ₐ |g a|` in absolute value. -/
theorem norm_integral_count_tilted_le [Nonempty α] (f g : α → ℝ) :
    ‖∫ a, g a ∂(Measure.count.tilted f)‖ ≤ ∑ a, |g a| := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_sum_norm (Measure.count.tilted f) g

end MeasureTheory
