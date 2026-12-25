/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiWithDensity
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Exponential tilts of finite product measures

* `MeasureTheory.Measure.pi_tilted_eq_tilted_sum`: the product of the tilts `(ν j).tilted (e j)` is
  the tilt of the product law by `∑ j, e j (x j)`; `MeasureTheory.pi_tilted_eq_tilted_pi` is the
  case of equal factors (replicas of one Gibbs law).
* `MeasureTheory.Measure.exists_tilted_pi_sum_eq_pi`: a tilt by a sum over a subset of the
  coordinates is a product law as well.
* `MeasureTheory.tilted_pi_count_tilted`, `MeasureTheory.integral_exp_pi_count_tilted_eq_div`,
  `MeasureTheory.log_integral_exp_pi_count_tilted`: an interaction added to independent Gibbs laws
  on a finite set, and its partition function.
-/

@[expose] public section

open MeasureTheory Finset

namespace MeasureTheory

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}

/-- The product of copies of the zero measure over a nonempty finite index type is zero. -/
theorem pi_const_zero_eq_zero {α J : Type*} [MeasurableSpace α] [Fintype J] [Nonempty J] :
    Measure.pi (fun _ : J => (0 : Measure α)) = 0 :=
  Measure.measure_univ_eq_zero.mp (by
    simp [Measure.pi_univ, Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary J))])

/-- A finite product of measures each of which is zero or a probability measure is zero or a
probability measure. Every tilted measure `μ.tilted E` is of this kind, so its replica products
are too, with no normalization hypothesis on `E`. -/
instance isZeroOrProbabilityMeasure_pi {J : Type*} [Fintype J] {β : J → Type*}
    [∀ j, MeasurableSpace (β j)] (ν : ∀ j, Measure (β j)) [∀ j, IsZeroOrProbabilityMeasure (ν j)] :
    IsZeroOrProbabilityMeasure (Measure.pi ν) := by
  rw [isZeroOrProbabilityMeasure_iff, Measure.pi_univ]
  by_cases h : ∃ j, ν j Set.univ = 0
  · obtain ⟨j, hj⟩ := h
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  · refine Or.inr (Finset.prod_eq_one fun j _ => ?_)
    exact (IsZeroOrProbabilityMeasure.measure_univ (μ := ν j)).resolve_left fun hj => h ⟨j, hj⟩

/-- The partition function of a product of replicas is the product of partition functions. -/
theorem integral_pi_exp_sum [SigmaFinite μ] (E : α → ℝ) :
    ∫ σ : ι → α, Real.exp (∑ i, E (σ i)) ∂(Measure.pi fun _ => μ) =
      (∫ a, Real.exp (E a) ∂μ) ^ Fintype.card ι := by
  simp_rw [Real.exp_sum]
  exact integral_fintype_prod_eq_pow (fun a => Real.exp (E a))

/-- For a finite family of σ-finite base measures, the product of their exponential tilts
is the tilt of the product base law by the sum of the coordinate energies. This uses
the product-density formula `Measure.pi_withDensity`. -/
theorem Measure.pi_tilted_eq_tilted_sum {J : Type*} [Fintype J] {A : J → Type*}
    [∀ j, MeasurableSpace (A j)] (ν : ∀ j, Measure (A j)) [∀ j, SigmaFinite (ν j)]
    (e : ∀ j, A j → ℝ) :
    Measure.pi (fun j => (ν j).tilted (e j)) =
      (Measure.pi ν).tilted (fun x => ∑ j, e j (x j)) := by
  let Z (j : J) := ∫ a, Real.exp (e j a) ∂ν j
  let w (j : J) (a : A j) := ENNReal.ofReal (Real.exp (e j a) / Z j)
  have hw (j : J) : AEMeasurable (w j) (ν j) := by
    by_cases hj : Integrable (fun a => Real.exp (e j a)) (ν j)
    · exact (hj.aemeasurable.div_const _).ennreal_ofReal
    · simp only [w, Z, integral_undef hj, div_zero, ENNReal.ofReal_zero]
      exact aemeasurable_const
  have : ∀ j, SigmaFinite ((ν j).withDensity (w j)) := fun j =>
    inferInstanceAs (SigmaFinite ((ν j).tilted (e j)))
  have hZ : (∫ x, Real.exp (∑ j, e j (x j)) ∂Measure.pi ν) = ∏ j, Z j := by
    simp_rw [Real.exp_sum]
    exact integral_fintype_prod_eq_prod (μ := ν) fun j a => Real.exp (e j a)
  change Measure.pi (fun j => (ν j).withDensity (w j)) =
    (Measure.pi ν).withDensity (fun x =>
      ENNReal.ofReal (Real.exp (∑ j, e j (x j)) /
        ∫ y, Real.exp (∑ j, e j (y j)) ∂Measure.pi ν))
  rw [Measure.pi_withDensity hw, hZ]
  congr 1
  funext x
  simp only [w, Real.exp_sum]
  rw [← Finset.prod_div_distrib]
  have hnonneg (j : J) : 0 ≤ Real.exp (e j (x j)) / Z j :=
    div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
  exact (ENNReal.ofReal_prod_of_nonneg fun j _ => hnonneg j).symm

/-- **A product law tilted by a sum over a set of coordinates is a product law**: if the energy is
`∑ j ∈ s, e j (x j)`, the coordinates `j ∈ s` stay independent with laws `(ν j).tilted (e j)`, and
the factors outside `s` are unchanged up to a normalization. -/
theorem Measure.exists_tilted_pi_sum_eq_pi {J : Type*} [Fintype J] {A : J → Type*}
    [∀ j, MeasurableSpace (A j)] (ν : ∀ j, Measure (A j)) [∀ j, IsProbabilityMeasure (ν j)]
    {s : Finset J} (e : ∀ j, A j → ℝ)
    (he : ∀ j ∈ s, Integrable (fun a => Real.exp (e j a)) (ν j)) :
    ∃ ρ : ∀ j, Measure (A j), (∀ j, IsProbabilityMeasure (ρ j)) ∧
      (∀ j ∈ s, ρ j = (ν j).tilted (e j)) ∧
      (Measure.pi ν).tilted (fun x => ∑ j ∈ s, e j (x j)) = Measure.pi ρ := by
  classical
  refine ⟨fun j => (ν j).tilted (if j ∈ s then e j else 0), fun j => ?_, fun j hj => by simp [hj],
    ?_⟩
  · refine isProbabilityMeasure_tilted ?_
    by_cases hj : j ∈ s
    · simpa only [hj, ite_true] using he j hj
    · simp [hj]
  · rw [Measure.pi_tilted_eq_tilted_sum]
    congr 1
    funext x
    simp [ite_apply, Finset.sum_ite_mem]

/-- **Replica product of Gibbs measures.** The `ι`-fold product of `μ.tilted E` is the tilt of the
product base law by the energy summed over replicas, by TauCeti's product-density argument
in `Measure.pi_tilted_eq_tilted_sum`. -/
theorem pi_tilted_eq_tilted_pi [SigmaFinite μ] {E : α → ℝ} :
    Measure.pi (fun _ : ι => μ.tilted E) =
      (Measure.pi fun _ : ι => μ).tilted (fun σ => ∑ i, E (σ i)) :=
  Measure.pi_tilted_eq_tilted_sum (fun _ : ι => μ) (fun _ => E)

/-- Adding an interaction to independent finite Gibbs laws gives the Gibbs law of the sum
of the one-site energies and the interaction, relative to counting measure. -/
theorem tilted_pi_count_tilted {A I : Type*} [Finite A] [Fintype I]
    [MeasurableSpace A] [MeasurableSingletonClass A] (f : A → ℝ) (E : (I → A) → ℝ) :
    (Measure.pi fun _ : I => Measure.count.tilted f).tilted E =
      Measure.count.tilted (fun σ => (∑ i, f (σ i)) + E σ) := by
  rw [pi_tilted_eq_tilted_pi, Measure.pi_count, tilted_tilted Integrable.of_finite]
  rfl

section Counting

variable {A I : Type*} [Fintype A] [Fintype I] [MeasurableSpace A]
  [MeasurableSingletonClass A]

/-- The partition integral relative to independent normalized Gibbs laws is a counting sum
divided by the product of the one-site normalizing sums. Empty site types are allowed. -/
theorem integral_exp_pi_count_tilted_eq_div [DecidableEq I] (f : A → ℝ) (E : (I → A) → ℝ) :
    (∫ σ, Real.exp (E σ) ∂(Measure.pi fun _ : I => Measure.count.tilted f)) =
      (∑ σ : I → A, Real.exp ((∑ i, f (σ i)) + E σ)) /
        (∑ a, Real.exp (f a)) ^ Fintype.card I := by
  rw [pi_tilted_eq_tilted_pi, Measure.pi_count, integral_exp_tilted,
    integral_count]
  congr 1
  rw [← Measure.pi_count]
  simpa only [integral_count] using
    integral_pi_exp_sum (μ := Measure.count) (ι := I) f

/-- Logarithmic form of the product-law partition normalization. The one-site normalizing
sum contributes once per site, without a restriction on the interaction or its sign. -/
theorem log_integral_exp_pi_count_tilted [DecidableEq I] [Nonempty A]
    (f : A → ℝ) (E : (I → A) → ℝ) :
    Real.log (∫ σ, Real.exp (E σ) ∂(Measure.pi fun _ : I => Measure.count.tilted f)) =
      Real.log (∑ σ : I → A, Real.exp ((∑ i, f (σ i)) + E σ)) -
        (Fintype.card I : ℝ) * Real.log (∑ a, Real.exp (f a)) := by
  rw [integral_exp_pi_count_tilted_eq_div,
    Real.log_div (by positivity) (by positivity), Real.log_pow]

end Counting

end MeasureTheory
