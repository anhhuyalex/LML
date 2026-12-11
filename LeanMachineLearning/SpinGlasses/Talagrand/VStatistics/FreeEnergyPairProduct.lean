/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyDerivativeQ
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.TripleSum
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTripleSum

/-!
# Section 5.5: the pair product as a triple sum (5.102)

The two-replica average of the pair product of (5.101) is `c³` times the triple sum, over
`k₁`, `k₂ ≠ k₁`, `k₃ ≠ k₁`, of the two-replica averages of
`w(θ¹_{k₁}, θ¹_{k₂}) w(θ²_{k₁}, θ²_{k₃})`.

## Main declarations

* `SpinGlasses.measurable_pairProduct_term`: measurability of one term.
* `SpinGlasses.abs_mul_le_sq_of_abs_le`: a product of two bounded factors is at most `D²`.
* `SpinGlasses.isProbabilityMeasure_tilted_pairFieldEnergy`: the Gibbs laws are probability
  measures.
* `SpinGlasses.integral_integral_decoupledPairProduct_eq_sum`: the triple sum expansion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped SpinGlasses.FieldEnergyNotation SpinGlasses.FreeEnergyNotation

namespace SpinGlasses

/-- The product of two pair potentials along two replicas is measurable. -/
theorem measurable_pairProduct_term {w : ℝ → ℝ → ℝ} (hw : Measurable (uncurry w)) {M : ℕ} (q : ℝ)
    (k₁ k₂ k₃ : Fin M) :
    Measurable fun p : (Fin M → ℝ) × (Fin 2 → Fin M → ℝ) =>
      w (√q * p.1 k₁ + √(1 - q) * p.2 0 k₁) (√q * p.1 k₂ + √(1 - q) * p.2 0 k₂) *
        w (√q * p.1 k₁ + √(1 - q) * p.2 1 k₁) (√q * p.1 k₃ + √(1 - q) * p.2 1 k₃) :=
  (hw.comp (f := fun p : (Fin M → ℝ) × (Fin 2 → Fin M → ℝ) =>
      (√q * p.1 k₁ + √(1 - q) * p.2 0 k₁, √q * p.1 k₂ + √(1 - q) * p.2 0 k₂))
      (by fun_prop)).mul
    (hw.comp (f := fun p : (Fin M → ℝ) × (Fin 2 → Fin M → ℝ) =>
      (√q * p.1 k₁ + √(1 - q) * p.2 1 k₁, √q * p.1 k₃ + √(1 - q) * p.2 1 k₃)) (by fun_prop))

/-- The product of two bounded pair potentials is at most `D²`. -/
theorem abs_mul_le_sq_of_abs_le {a b D : ℝ} (ha : |a| ≤ D) (hb : |b| ≤ D) : |a * b| ≤ D ^ 2 := by
  rw [abs_mul, sq]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- The Gibbs law of the pair energy `V(√q z + √(1-q) ξ)` is a probability measure for each `z`. -/
theorem isProbabilityMeasure_tilted_pairFieldEnergy {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) {M : ℕ} (c q : ℝ) (z : Fin M → ℝ) :
    IsProbabilityMeasure ((Measure.pi fun _ : Fin M => gaussianReal 0 1).tilted
      fun ξ => pairFieldEnergy c u (fun k => √q * z k + √(1 - q) * ξ k)) := by
  have hV := hu.toField (M := M) c
  have hθm : Measurable fun ξ : Fin M → ℝ => fun k : Fin M => √q * z k + √(1 - q) * ξ k := by
    fun_prop
  exact isProbabilityMeasure_tilted_of_ae_le (hV.measurable.comp hθm).aemeasurable
    (ae_of_all _ fun _ => hV.le _)

/-- **The pair product is a triple sum of two-replica averages.** The two-replica average of the
decoupled pair product of (5.101) is `c³ ∑_{k₁} ∑_{k₂ ≠ k₁} ∑_{k₃ ≠ k₁}` of the averages of
`w(θ¹_{k₁}, θ¹_{k₂}) w(θ²_{k₁}, θ²_{k₃})`; every one of these averages is at most `D²` in
absolute value. -/
theorem integral_integral_decoupledPairProduct_eq_sum {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) (N M : ℕ) (q : ℝ) :
    (𝔼ξ₂⟨decoupledPairProduct N M w q z τ⟩[z, τ : Fin M;
        pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q]) =
      (1 / ((N : ℝ) + 1)) ^ 3 * ∑ k₁, ∑ k₂ ∈ Finset.univ.erase k₁, ∑ k₃ ∈ Finset.univ.erase k₁,
        ∫ z : Fin M → ℝ, ∫ τ : Fin 2 → Fin M → ℝ,
          w (√q * z k₁ + √(1 - q) * τ 0 k₁) (√q * z k₂ + √(1 - q) * τ 0 k₂) *
            w (√q * z k₁ + √(1 - q) * τ 1 k₁) (√q * z k₃ + √(1 - q) * τ 1 k₃)
          ∂(Measure.pi fun _ : Fin 2 => (Measure.pi fun _ : Fin M => gaussianReal 0 1).tilted
            fun ξ => pairFieldEnergy (1 / ((N : ℝ) + 1)) u (fun k => √q * z k + √(1 - q) * ξ k))
          ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / ((N : ℝ) + 1) := ⟨_, rfl⟩
  simp only [decoupledPairProduct, ← hc]
  have hV := hu.toField (M := M) c
  have hθm : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) =>
      fun k : Fin M => √q * p.1 k + √(1 - q) * p.2 k := by fun_prop
  have hEm : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) =>
      pairFieldEnergy c u (fun k => √q * p.1 k + √(1 - q) * p.2 k) := hV.measurable.comp hθm
  have hprob (z : Fin M → ℝ) : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin M => gaussianReal 0 1).tilted
        fun ξ => pairFieldEnergy c u (fun k => √q * z k + √(1 - q) * ξ k)) :=
    isProbabilityMeasure_tilted_of_ae_le
      (hEm.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (ae_of_all _ fun _ => hV.le _)
  obtain ⟨f, hf⟩ : ∃ f : Fin M → Fin M → Fin M → (Fin M → ℝ) → (Fin 2 → Fin M → ℝ) → ℝ,
      ∀ k₁ k₂ k₃ z τ, f k₁ k₂ k₃ z τ =
        w (√q * z k₁ + √(1 - q) * τ 0 k₁) (√q * z k₂ + √(1 - q) * τ 0 k₂) *
          w (√q * z k₁ + √(1 - q) * τ 1 k₁) (√q * z k₃ + √(1 - q) * τ 1 k₃) :=
    ⟨_, fun _ _ _ _ _ => rfl⟩
  have hfm (k₁ k₂ k₃ : Fin M) : Measurable fun p : (Fin M → ℝ) × (Fin 2 → Fin M → ℝ) =>
      f k₁ k₂ k₃ p.1 p.2 := by
    have : (fun p : (Fin M → ℝ) × (Fin 2 → Fin M → ℝ) => f k₁ k₂ k₃ p.1 p.2) = fun p =>
        w (√q * p.1 k₁ + √(1 - q) * p.2 0 k₁) (√q * p.1 k₂ + √(1 - q) * p.2 0 k₂) *
          w (√q * p.1 k₁ + √(1 - q) * p.2 1 k₁) (√q * p.1 k₃ + √(1 - q) * p.2 1 k₃) :=
      funext fun p => hf _ _ _ _ _
    rw [this]
    exact measurable_pairProduct_term hu.measurable_partial q k₁ k₂ k₃
  have hfb (k₁ k₂ k₃ : Fin M) (z : Fin M → ℝ) (τ : Fin 2 → Fin M → ℝ) :
      |f k₁ k₂ k₃ z τ| ≤ D ^ 2 := by
    rw [hf]
    exact abs_mul_le_sq_of_abs_le (hu.abs_partial_le _ _) (hu.abs_partial_le _ _)
  have key := integral_integral_pi_tilted_const_mul_sum_sum_erase_sum_erase (Ω := Fin M → ℝ)
    (α := Fin M → ℝ) (ι := Fin M) (R := Fin 2)
    (μ := Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (P := Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (E := fun z ξ => pairFieldEnergy c u (fun k => √q * z k + √(1 - q) * ξ k)) hEm hprob
    (f := f) hfm (C := D ^ 2) hfb (c ^ 3)
  have hfeq : f = fun k₁ k₂ k₃ z τ =>
      w (√q * z k₁ + √(1 - q) * τ 0 k₁) (√q * z k₂ + √(1 - q) * τ 0 k₂) *
        w (√q * z k₁ + √(1 - q) * τ 1 k₁) (√q * z k₃ + √(1 - q) * τ 1 k₃) :=
    funext fun k₁ => funext fun k₂ => funext fun k₃ => funext fun z => funext fun τ =>
      hf k₁ k₂ k₃ z τ
  subst hfeq
  exact key

end SpinGlasses
