/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.GibbsMeanTrick
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaMarginal
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiFinMul
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
import Mathlib.Probability.Moments.Variance

/-!
# The overlap covariances in the `T`-basis (Talagrand, Eq. (1.246) and Theorem 1.8.12)

Let `μ` be a probability measure on a finite set `Ω` (in the book the Gibbs measure
`count.tilted A` on `Fin M → ℤˣ`), let `φ_i : Ω → ℝ` (`i ∈ ι`, a finite index set) be real
coordinates (the spins `σ_i`) with moments `m_ij = ⟨φ_iφ_j⟩`, means `b_i = ⟨φ_i⟩` and covariance
`C_ij = m_ij - b_ib_j`, and let `κ` be a scale (the book's `M⁻¹`) and `q` a number.  With the
generalized overlap `R_{ℓℓ'} = κ ∑_i φ_i(σ^ℓ) φ_i(σ^ℓ')`, the three overlap covariances of
independent replicas are exactly

* `U = ⟨(R_{12} - q)²⟩ = a + 2 B + c`,
* `V = ⟨(R_{12} - q)(R_{13} - q)⟩ = B + c`,
* `W = ⟨(R_{12} - q)(R_{34} - q)⟩ = c`,

where `a = κ² ∑_{ij} C_ij²` (this is `⟨T_{12}²⟩`), `B = κ² ∑_{ij} C_ij b_ib_j` (`⟨T_1²⟩`) and
`c = (κ ∑_i b_i² - q)²` (`T²`).  These are the Gibbs-level forms of the cross-term
cancellations of Propositions 1.8.8 and 1.8.10 and of the decomposition (1.246); they reduce
Theorem 1.8.12 to the three asymptotic values of `a`, `B` and `c` (Propositions 1.8.7, 1.8.10,
1.8.11).

## Implementation notes

The state space is finite, so all integrals are finite sums and integrability is free; the
identities hold for any probability measure with fourth moments, but every user is a Gibbs
measure on `{±1}^M`.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Theorem 1.8.12.
-/

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators

namespace SpinGlasses

/-- Expansion of a product of two centered overlaps. -/
theorem overlap_prod_expand {ι : Type*} [Fintype ι] (κ q : ℝ) (u v : ι → ℝ) :
    (κ * ∑ i, u i - q) * (κ * ∑ j, v j - q) =
      κ ^ 2 * ∑ i, ∑ j, u i * v j - q * κ * ∑ i, u i - q * κ * ∑ j, v j + q ^ 2 := by
  rw [← Finset.sum_mul_sum]
  ring

/-- The average of a product of two centered overlaps over a finite probability space. -/
theorem integral_overlap_prod {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (P : Measure Ω) [IsProbabilityMeasure P] (κ q : ℝ)
    (u v : ι → Ω → ℝ) :
    ∫ ω, (κ * ∑ i, u i ω - q) * (κ * ∑ j, v j ω - q) ∂P =
      κ ^ 2 * ∑ i, ∑ j, ∫ ω, u i ω * v j ω ∂P -
        q * κ * ∑ i, ∫ ω, u i ω ∂P - q * κ * ∑ j, ∫ ω, v j ω ∂P + q ^ 2 := by
  simp_rw [overlap_prod_expand]
  have hA : ∫ ω, ∑ i, ∑ j, u i ω * v j ω ∂P = ∑ i, ∑ j, ∫ ω, u i ω * v j ω ∂P := by
    rw [integral_finsetSum _ fun i _ => Integrable.of_finite]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_finsetSum _ fun j _ => Integrable.of_finite
  have hB : ∀ w : ι → Ω → ℝ, ∫ ω, ∑ i, w i ω ∂P = ∑ i, ∫ ω, w i ω ∂P := fun w =>
    integral_finsetSum _ fun i _ => Integrable.of_finite
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite]
  simp only [integral_const_mul, hA, hB, integral_const, probReal_univ, one_smul]

section Covariances

variable {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω] [Fintype ι]
  (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : ι → Ω → ℝ) (κ q : ℝ) (b : ι → ℝ)
  (hb : ∀ i, b i = ∫ y, φ i y ∂μ) (m : ι → ι → ℝ) (hm : ∀ i j, m i j = ∫ y, φ i y * φ j y ∂μ)

include hb hm in
/-- **`U = a + 2 B + c`:** `⟨(R_{12} - q)²⟩ = κ² ∑ C_ij² + 2 κ² ∑ C_ij b_ib_j + (κ ∑ b_i² - q)²`
where `C_ij = m_ij - b_ib_j`. -/
theorem integral_overlap_sq_eq :
    ∫ τ : Fin 2 → Ω, (κ * ∑ i, φ i (τ 0) * φ i (τ 1) - q) ^ 2 ∂(Measure.pi fun _ : Fin 2 => μ) =
      κ ^ 2 * ∑ i, ∑ j, (m i j - b i * b j) ^ 2 +
        2 * (κ ^ 2 * ∑ i, ∑ j, (m i j - b i * b j) * (b i * b j)) +
        (κ * ∑ i, b i * b i - q) ^ 2 := by
  have h2 := integral_overlap_prod (Measure.pi fun _ : Fin 2 => μ) κ q
    (fun i τ => φ i (τ 0) * φ i (τ 1)) (fun i τ => φ i (τ 0) * φ i (τ 1))
  simp_rw [sq]
  rw [h2]
  have e1 : ∀ i j, ∫ τ : Fin 2 → Ω,
      φ i (τ 0) * φ i (τ 1) * (φ j (τ 0) * φ j (τ 1)) ∂(Measure.pi fun _ : Fin 2 => μ) =
        m i j * m i j := fun i j => by
    have := integral_pi_fin_two_mul_fun μ (fun y => φ i y * φ j y) (fun y => φ i y * φ j y)
    rw [← hm i j] at this
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    ring
  have e2 : ∀ i, ∫ τ : Fin 2 → Ω, φ i (τ 0) * φ i (τ 1)
      ∂(Measure.pi fun _ : Fin 2 => μ) = b i * b i := fun i => by
    have := integral_pi_fin_two_mul_fun μ (φ i) (φ i)
    rw [← hb i] at this
    exact this
  simp only [e1, e2]
  have hsq : (∑ i, b i * b i) * (∑ j, b j * b j) = ∑ i, ∑ j, b i * b i * (b j * b j) :=
    Finset.sum_mul_sum _ _ _ _
  have hsplit : ∑ i, ∑ j, m i j * m i j = ∑ i, ∑ j, (m i j - b i * b j) * (m i j - b i * b j) +
      2 * ∑ i, ∑ j, (m i j - b i * b j) * (b i * b j) + ∑ i, ∑ j, b i * b i * (b j * b j) := by
    have : ∀ i j, m i j * m i j = (m i j - b i * b j) * (m i j - b i * b j) +
        2 * ((m i j - b i * b j) * (b i * b j)) + b i * b i * (b j * b j) := fun i j => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit, ← hsq]
  ring

include hb hm in
/-- **`V = B + c`:** `⟨(R_{12} - q)(R_{13} - q)⟩ = κ² ∑ C_ij b_ib_j + (κ ∑ b_i² - q)²`. -/
theorem integral_overlap_mul_overlap_eq :
    ∫ τ : Fin 3 → Ω,
        (κ * ∑ i, φ i (τ 0) * φ i (τ 1) - q) *
          (κ * ∑ j, φ j (τ 0) * φ j (τ 2) - q)
        ∂(Measure.pi fun _ : Fin 3 => μ) =
      κ ^ 2 * ∑ i, ∑ j, (m i j - b i * b j) * (b i * b j) +
        (κ * ∑ i, b i * b i - q) ^ 2 := by
  have h2 := integral_overlap_prod (Measure.pi fun _ : Fin 3 => μ) κ q
    (fun i τ => φ i (τ 0) * φ i (τ 1))
    (fun i τ => φ i (τ 0) * φ i (τ 2))
  rw [h2]
  have hone : ∫ _ : Ω, (1 : ℝ) ∂μ = 1 := by simp
  have e1 : ∀ i j, ∫ τ : Fin 3 → Ω,
      φ i (τ 0) * φ i (τ 1) * (φ j (τ 0) * φ j (τ 2))
      ∂(Measure.pi fun _ : Fin 3 => μ) = m i j * b i * b j := fun i j => by
    have := integral_pi_fin_three_mul_fun μ (fun y => φ i y * φ j y) (φ i) (φ j)
    rw [← hm i j, ← hb i, ← hb j] at this
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    ring
  have e2 : ∀ i, ∫ τ : Fin 3 → Ω, φ i (τ 0) * φ i (τ 1)
      ∂(Measure.pi fun _ : Fin 3 => μ) = b i * b i := fun i => by
    have := integral_pi_fin_three_mul_fun μ (φ i) (φ i) (fun _ => 1)
    rw [← hb i, hone] at this
    simpa using this
  have e3 : ∀ j, ∫ τ : Fin 3 → Ω, φ j (τ 0) * φ j (τ 2)
      ∂(Measure.pi fun _ : Fin 3 => μ) = b j * b j := fun j => by
    have := integral_pi_fin_three_mul_fun μ (φ j)
      (fun _ => 1) (φ j)
    rw [← hb j, hone] at this
    simpa using this
  simp only [e1, e2, e3]
  have hsq : (∑ i, b i * b i) * (∑ j, b j * b j) = ∑ i, ∑ j, b i * b i * (b j * b j) :=
    Finset.sum_mul_sum _ _ _ _
  have hsplit : ∑ i, ∑ j, m i j * b i * b j = ∑ i, ∑ j, (m i j - b i * b j) * (b i * b j) +
      ∑ i, ∑ j, b i * b i * (b j * b j) := by
    have : ∀ i j, m i j * b i * b j = (m i j - b i * b j) * (b i * b j) +
        b i * b i * (b j * b j) := fun i j => by ring
    simp only [this, Finset.sum_add_distrib]
  rw [hsplit, ← hsq]
  ring

include hb in
/-- **`W = c`:** `⟨(R_{12} - q)(R_{34} - q)⟩ = (κ ∑ b_i² - q)²`. -/
theorem integral_overlap_mul_overlap_disjoint_eq :
    ∫ τ : Fin 4 → Ω,
        (κ * ∑ i, φ i (τ 0) * φ i (τ 1) - q) *
          (κ * ∑ j, φ j (τ 2) * φ j (τ 3) - q)
        ∂(Measure.pi fun _ : Fin 4 => μ) =
      (κ * ∑ i, b i * b i - q) ^ 2 := by
  have h2 := integral_overlap_prod (Measure.pi fun _ : Fin 4 => μ) κ q
    (fun i τ => φ i (τ 0) * φ i (τ 1))
    (fun i τ => φ i (τ 2) * φ i (τ 3))
  rw [h2]
  have hone : ∫ _ : Ω, (1 : ℝ) ∂μ = 1 := by simp
  have e1 : ∀ i j, ∫ τ : Fin 4 → Ω,
      φ i (τ 0) * φ i (τ 1) * (φ j (τ 2) * φ j (τ 3))
      ∂(Measure.pi fun _ : Fin 4 => μ) = b i * b i * (b j * b j) := fun i j => by
    have := integral_pi_fin_four_mul_fun μ (φ i) (φ i) (φ j) (φ j)
    rw [← hb i, ← hb j] at this
    rw [show b i * b i * (b j * b j) = b i * b i * b j * b j by ring, ← this]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    ring
  have e2 : ∀ i, ∫ τ : Fin 4 → Ω, φ i (τ 0) * φ i (τ 1)
      ∂(Measure.pi fun _ : Fin 4 => μ) = b i * b i := fun i => by
    have := integral_pi_fin_four_mul_fun μ (φ i) (φ i) (fun _ => 1) (fun _ => 1)
    rw [← hb i, hone] at this
    simpa using this
  have e3 : ∀ j, ∫ τ : Fin 4 → Ω, φ j (τ 2) * φ j (τ 3)
      ∂(Measure.pi fun _ : Fin 4 => μ) = b j * b j := fun j => by
    have := integral_pi_fin_four_mul_fun μ (fun _ => 1) (fun _ => 1) (φ j) (φ j)
    rw [← hb j, hone] at this
    simpa using this
  simp only [e1, e2, e3]
  have hsq : (∑ i, b i * b i) * (∑ j, b j * b j) = ∑ i, ∑ j, b i * b i * (b j * b j) :=
    Finset.sum_mul_sum _ _ _ _
  rw [← hsq]
  ring

include hb hm in
/-- **Overlaps of one pair of distinct replicas among any finite set of replicas:**
`⟨(R_{ab} - q)²⟩ = a + 2B + c` (`integral_overlap_sq_eq` for the replicas `a ≠ b` of `R`). -/
theorem integral_overlap_sq_eq_of_ne {R : Type*} [Fintype R] {x y : R} (hxy : x ≠ y) :
    ∫ τ : R → Ω, (κ * ∑ i, φ i (τ x) * φ i (τ y) - q) ^ 2 ∂(Measure.pi fun _ : R => μ) =
      κ ^ 2 * ∑ i, ∑ j, (m i j - b i * b j) ^ 2 +
        2 * (κ ^ 2 * ∑ i, ∑ j, (m i j - b i * b j) * (b i * b j)) +
        (κ * ∑ i, b i * b i - q) ^ 2 := by
  have hρ : Function.Injective (![x, y] : Fin 2 → R) := Matrix.injective_pair_iff_ne.2 hxy
  have := integral_pi_comp_injective μ hρ
    (fun σ : Fin 2 → Ω => (κ * ∑ i, φ i (σ 0) * φ i (σ 1) - q) ^ 2)
    (measurable_of_finite _).aestronglyMeasurable
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
  rw [this]
  exact integral_overlap_sq_eq μ φ κ q b hb m hm

include hb hm in
/-- **Two overlaps sharing one replica, among any finite set of replicas:**
`⟨(R_{st} - q)(R_{st'} - q)⟩ = B + c`. -/
theorem integral_overlap_mul_overlap_eq_of_ne {R : Type*} [Fintype R] {s t t' : R}
    (hst : s ≠ t) (hst' : s ≠ t') (htt' : t ≠ t') :
    ∫ τ : R → Ω,
        (κ * ∑ i, φ i (τ s) * φ i (τ t) - q) *
          (κ * ∑ j, φ j (τ s) * φ j (τ t') - q)
        ∂(Measure.pi fun _ : R => μ) =
      κ ^ 2 * ∑ i, ∑ j, (m i j - b i * b j) * (b i * b j) +
        (κ * ∑ i, b i * b i - q) ^ 2 := by
  have hρ : Function.Injective (![s, t, t'] : Fin 3 → R) := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [Ne.symm hst, Ne.symm hst', Ne.symm htt']
  have := integral_pi_comp_injective μ hρ
    (fun σ : Fin 3 → Ω =>
      (κ * ∑ i, φ i (σ 0) * φ i (σ 1) - q) *
        (κ * ∑ j, φ j (σ 0) * φ j (σ 2) - q))
    (measurable_of_finite _).aestronglyMeasurable
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at this
  rw [this]
  exact integral_overlap_mul_overlap_eq μ φ κ q b hb m hm

include hb in
/-- **Two overlaps of disjoint pairs of replicas among any finite set of replicas:**
`⟨(R_{ab} - q)(R_{a'b'} - q)⟩ = c`. -/
theorem integral_overlap_mul_overlap_disjoint_eq_of_ne {R : Type*} [Fintype R] {x y x' y' : R}
    (hxy : x ≠ y) (hxx' : x ≠ x') (hxy' : x ≠ y') (hyx' : y ≠ x') (hyy' : y ≠ y')
    (hx'y' : x' ≠ y') :
    ∫ τ : R → Ω,
        (κ * ∑ i, φ i (τ x) * φ i (τ y) - q) *
          (κ * ∑ j, φ j (τ x') * φ j (τ y') - q)
        ∂(Measure.pi fun _ : R => μ) =
      (κ * ∑ i, b i * b i - q) ^ 2 := by
  have hρ : Function.Injective (![x, y, x', y'] : Fin 4 → R) := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      simp_all [Ne.symm hxy, Ne.symm hxx', Ne.symm hxy', Ne.symm hyx', Ne.symm hyy',
        Ne.symm hx'y']
  have := integral_pi_comp_injective μ hρ
    (fun σ : Fin 4 → Ω =>
      (κ * ∑ i, φ i (σ 0) * φ i (σ 1) - q) *
        (κ * ∑ j, φ j (σ 2) * φ j (σ 3) - q))
    (measurable_of_finite _).aestronglyMeasurable
  have h3 : (![x, y, x', y'] : Fin 4 → R) 3 = y' := rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, h3] at this
  rw [this]
  exact integral_overlap_mul_overlap_disjoint_eq μ φ κ q b hb

end Covariances

end SpinGlasses
