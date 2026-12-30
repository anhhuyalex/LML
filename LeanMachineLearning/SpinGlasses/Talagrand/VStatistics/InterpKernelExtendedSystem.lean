/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ProductTiltedFiber
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairAverageTriple
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityBgNotation
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointSymmetry
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpTimeDerivativeIntegrated
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.PairTripleKernelBound
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import Statlib.ForMathlib.MeasureTheory.Measure.Prod
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpTimeDerivative
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEstimates
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathDisorderDerivative

/-!
# Kernel of the interpolating system as an extended-system kernel, and (5.22) for it

Talagrand, *Mean Field Models for Spin Glasses*, Section 5.5 (proof of Corollary 5.5.3 for the
interpolating system (5.86)). The derivative of the interpolating average is a sum over the
constraints `k` of pair averages of the kernel `U_k` of the effective energy. This file moves it to
the extended system of `cavityFieldEnergyBg`, where the triple-term exchangeability argument of
(5.20)-(5.22) applies.

## Main declarations

* `SpinGlasses.replicaPairAverage_interpKernel_eq`: kernel of `interpEff` equals `cos² φ` times the
  extended-system kernel.
* `SpinGlasses.integral_replicaPairAverage_cavityBg_tripleKernel_perm`: exchangeability of the
  triple terms of the extended system under permutations of the constraints.
* `SpinGlasses.measurable_cavityBg_tripleKernel`, `SpinGlasses.abs_cavityBg_tripleKernel_le`: the
  triple kernel of the extended system is jointly measurable and bounded by `D²`.
* `SpinGlasses.abs_mul_sum_integral_replicaPairAverage_cavityBg_sub_le`: (5.22) for the extended
  system.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal SpinGlasses.FieldEnergyNotation SpinGlasses.InterpTimeNotation

namespace SpinGlasses

variable {N M : ℕ}


/-- **The interpolating kernel is `s` times the extended-system kernel (the cavity step of
(5.86)).** Let `cos φ = √s`, `sin φ = √(1-s)`. At fixed disorder `ω` and fixed Gaussian field `z`,
the pair average, in the smart-path Gibbs law of the effective energy `interpEff`, of the kernel
`U_k` of the effective energy is `cos² φ = s` times the pair average, in the Gibbs law of the
extended energy `cavityFieldEnergyBg` (whose state also contains the integrated-out Gaussian layer
`ξ`), of `(ε ∂_kV(Y)) (ε' ∂_kV(Y'))` for the field vector `Y` of `cavityFieldVecBg`. The proof is
the generic fiber identity `replicaPairAverage_tilted_prod_add_fiber_mul`: integrating out `ξ` in
the product Gibbs law turns the extended energy into the effective one. -/
theorem replicaPairAverage_interpKernel_eq {R : Type*} [Fintype R] [LinearOrder R]
    {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {ρ : Measure (PerceptronSpin N)}
    [IsFiniteMeasure ρ] [NeZero ρ] {s φ : ℝ} (hc : Real.cos φ = Real.sqrt s)
    (hs : Real.sin φ = Real.sqrt (1 - s)) (t q : ℝ) (ω : SmartPathDisorder N M)
    (z : Fin M → ℝ) (k : Fin M) (f : (R → PerceptronSpin N) → ℝ) :
    replicaPairAverage
        ((smartBase[ρ, M]).tilted (smartPathFieldEnergy interpEff[M, V, q, s, z] t ω))
        (fun σ : R → SmartPathState N M => f (fun r => (σ r).1))
        (smartPathFieldKernel interpEffPartial[M, V, V', q, s, z] t ω k) =
      Real.cos φ ^ 2 * replicaPairAverage
        (((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergyBg V ∅ t q φ φ ω z))
        (fun σ : R → SmartPathState N M × (Fin M → ℝ) => f (fun r => (σ r).1.1))
        (fun X Y => (((X.1.1.2 : ℤ) : ℝ) * V' k (cavityFieldVecBg ∅ t q φ φ ω z X)) *
          (((Y.1.1.2 : ℤ) : ℝ) * V' k (cavityFieldVecBg ∅ t q φ φ ω z Y))) := by
  obtain ⟨Cf, hCf⟩ := Finite.exists_le fun x ↦ |f x|
  have hYm : Measurable fun x : SmartPathState N M × (Fin M → ℝ) =>
      cavityFieldVecBg ∅ t q φ φ ω z x :=
    measurable_cavityFieldVecBg_comp ∅ t q φ φ measurable_const measurable_const measurable_id
  have hH : Measurable fun x : SmartPathState N M × (Fin M → ℝ) =>
      ((x.1.1.2 : ℤ) : ℝ) * V' k (cavityFieldVecBg ∅ t q φ φ ω z x) :=
    Measurable.mul (by fun_prop) ((hV.measurable_partial k).comp hYm)
  have hHb (x : SmartPathState N M × (Fin M → ℝ)) :
      |((x.1.1.2 : ℤ) : ℝ) * V' k (cavityFieldVecBg ∅ t q φ φ ω z x)| ≤ D := by
    rw [abs_mul, abs_unit_intCast, one_mul]
    exact hV.abs_partial_le _ _
  have h := replicaPairAverage_tilted_prod_add_fiber_mul (R := R) (μ := smartBase[ρ, M])
    (ν := Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (D := fun a : SmartPathState N M => ((a.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2)
    (by fun_prop) (M₀ := |Real.sqrt (1 - t) * ω.2|)
    (fun a => (le_abs_self _).trans_eq (by rw [mul_assoc, abs_mul, abs_unit_intCast, one_mul]))
    (W := fun x => V (cavityFieldVecBg ∅ t q φ φ ω z x)) (hV.measurable.comp hYm)
    (fun x => hV.le _) (f := fun a : R → SmartPathState N M => f (fun r => (a r).1))
    (measurable_spin_only f) (fun a => hCf _) hH hH hHb hHb
  refine Eq.trans ?_ (congrArg (Real.cos φ ^ 2 * ·) h.symm)
  rw [← replicaPairAverage_const_mul, ← hc, ← hs]
  congr 1
  funext x y
  rw [smartPathFieldKernel_effectiveFieldPartial]
  have hY (x : SmartPathState N M × (Fin M → ℝ)) : cavityFieldVecBg ∅ t q φ φ ω z x = fun j =>
      Real.cos φ * smartPathField t ω x.1 j +
        Real.sin φ * (Real.sqrt q * z j + Real.sqrt (1 - q) * x.2 j) := by
    funext j
    simp only [cavityFieldVecBg_def, ite_self]
  simp only [integral_const_mul, hY]
  ring

/-- **Exchangeability of the triple terms of the extended system.** For a field energy
`pairFieldEnergy` invariant under permutations of the constraints and exchangeable old rows, the
expected pair average of the triple term of `(k₁, k₂, k₃)` in the extended Gibbs law of
`cavityFieldEnergyBg` equals that of `(π k₁, π k₂, π k₃)`. -/
theorem integral_replicaPairAverage_cavityBg_tripleKernel_perm {R : Type*} [Fintype R]
    [LinearOrder R] {u w : ℝ → ℝ → ℝ} {ρ : Measure (PerceptronSpin N)}
    (t q φ : ℝ) (v : ℝ≥0) {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (hP : ∀ π : Equiv.Perm (Fin M),
      Pold.map (fun g : Fin M → Fin N → ℝ => fun l => g (π l)) = Pold)
    (π : Equiv.Perm (Fin M)) (k₁ k₂ k₃ : Fin M) (f : (R → PerceptronSpin N) → ℝ) :
    ∫ p, replicaPairAverage
        (((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) ∅ t q φ φ p.1 p.2))
        (fun σ : R → SmartPathState N M × (Fin M → ℝ) => f fun r => (σ r).1.1)
        (fun X Y => (((X.1.1.2 : ℤ) : ℝ) * ((Y.1.1.2 : ℤ) : ℝ)) *
          (w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X k₁) (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X k₂) *
            w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y k₁)
              (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y k₃)))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) =
      ∫ p, replicaPairAverage
        (((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) ∅ t q φ φ p.1 p.2))
        (fun σ : R → SmartPathState N M × (Fin M → ℝ) => f fun r => (σ r).1.1)
        (fun X Y => (((X.1.1.2 : ℤ) : ℝ) * ((Y.1.1.2 : ℤ) : ℝ)) *
          (w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X (π k₁))
              (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X (π k₂)) *
            w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y (π k₁))
              (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y (π k₃))))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) := by
  obtain ⟨cz, hcz, hczm⟩ := exists_measurePreserving_comp_perm_pi (ι := Fin M) (gaussianReal 0 1) π
  have hczf : ∀ z : Fin M → ℝ, cz z = fun l => z (π l) := fun z => funext (hcz z)
  refine integral_replicaPairAverage_tilted_comp_equiv
    (μ := (smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (E := fun p x => cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) ∅ t q φ φ
      p.1 p.2 x)
    (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (F := fun σ : R → SmartPathState N M × (Fin M → ℝ) => f fun r => (σ r).1.1)
    (U := fun p X Y => (((X.1.1.2 : ℤ) : ℝ) * ((Y.1.1.2 : ℤ) : ℝ)) *
          (w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X k₁) (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X k₂) *
            w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y k₁)
              (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y k₃)))
    (U' := fun p X Y => (((X.1.1.2 : ℤ) : ℝ) * ((Y.1.1.2 : ℤ) : ℝ)) *
          (w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X (π k₁))
              (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X (π k₂)) *
            w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y (π k₁))
              (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y (π k₃))))
    ((smartPathDisorderPerm π).prodCongr cz)
    ((smartPathStatePerm π).prodCongr cz) ?_ ?_ ?_ ?_ ?_
  · exact (measurePreserving_smartPathDisorderPerm v π (hP π)).prod hczm
  · exact ((MeasurePreserving.id ρ).prod
      (measurePreserving_pi_comp_injective (gaussianReal 0 1) π.injective)).prod hczm
  · intro p a
    refine Eq.trans ?_
      (cavityFieldEnergyBg_perm π (pairFieldEnergy_comp_perm _ u π) t q φ p.1 p.2 a.1 a.2)
    rw [← hczf, ← hczf]
    rfl
  · intro σ
    rfl
  · intro p a b
    have hy : ∀ (x : SmartPathState N M × (Fin M → ℝ)) (k : Fin M),
        cavityFieldVecBg ∅ t q φ φ (((smartPathDisorderPerm π).prodCongr cz) p).1
          (((smartPathDisorderPerm π).prodCongr cz) p).2
          (((smartPathStatePerm π).prodCongr cz) x) k =
        cavityFieldVecBg ∅ t q φ φ p.1 p.2 x (π k) := fun x k => by
      have h := cavityFieldVecBg_perm (N := N) t q φ π p.1 p.2 x.1 x.2 k
      rw [← hczf, ← hczf] at h
      exact h
    simp only [hy]
    rfl

/-- The triple kernel of the extended system is jointly measurable. -/
theorem measurable_cavityBg_tripleKernel {w : ℝ → ℝ → ℝ} (hw : Measurable (uncurry w))
    (t q φ ψ : ℝ) (k₁ k₂ k₃ : Fin M) :
    Measurable fun b : (SmartPathDisorder N M × (Fin M → ℝ)) ×
        (SmartPathState N M × (Fin M → ℝ)) × (SmartPathState N M × (Fin M → ℝ)) =>
      (((b.2.1.1.1.2 : ℤ) : ℝ) * ((b.2.2.1.1.2 : ℤ) : ℝ)) *
        (w (cavityFieldVecBg ∅ t q φ ψ b.1.1 b.1.2 b.2.1 k₁)
            (cavityFieldVecBg ∅ t q φ ψ b.1.1 b.1.2 b.2.1 k₂) *
          w (cavityFieldVecBg ∅ t q φ ψ b.1.1 b.1.2 b.2.2 k₁)
            (cavityFieldVecBg ∅ t q φ ψ b.1.1 b.1.2 b.2.2 k₃)) := by
  have h₁ := measurable_pi_iff.1 (measurable_cavityFieldVecBg_comp (N := N) (M := M) ∅ t q φ ψ
    (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
    (measurable_fst.comp measurable_snd :
      Measurable fun b : (SmartPathDisorder N M × (Fin M → ℝ)) ×
        (SmartPathState N M × (Fin M → ℝ)) × (SmartPathState N M × (Fin M → ℝ)) => b.2.1))
  have h₂ := measurable_pi_iff.1 (measurable_cavityFieldVecBg_comp (N := N) (M := M) ∅ t q φ ψ
    (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
    (measurable_snd.comp measurable_snd :
      Measurable fun b : (SmartPathDisorder N M × (Fin M → ℝ)) ×
        (SmartPathState N M × (Fin M → ℝ)) × (SmartPathState N M × (Fin M → ℝ)) => b.2.2))
  exact Measurable.mul (by fun_prop) ((hw.comp ((h₁ k₁).prodMk (h₁ k₂))).mul
    (hw.comp ((h₂ k₁).prodMk (h₂ k₃))))

/-- The triple kernel of the extended system is bounded by `D²`. -/
theorem abs_cavityBg_tripleKernel_le {w : ℝ → ℝ → ℝ} {D : ℝ}
    (hw : ∀ x y, |w x y| ≤ D) (t q φ ψ : ℝ) (k₁ k₂ k₃ : Fin M)
    (p : SmartPathDisorder N M × (Fin M → ℝ)) (X Y : SmartPathState N M × (Fin M → ℝ)) :
    |(((X.1.1.2 : ℤ) : ℝ) * ((Y.1.1.2 : ℤ) : ℝ)) *
        (w (cavityFieldVecBg ∅ t q φ ψ p.1 p.2 X k₁) (cavityFieldVecBg ∅ t q φ ψ p.1 p.2 X k₂) *
          w (cavityFieldVecBg ∅ t q φ ψ p.1 p.2 Y k₁)
            (cavityFieldVecBg ∅ t q φ ψ p.1 p.2 Y k₃))| ≤ D ^ 2 := by
  have h : |((X.1.1.2 : ℤ) : ℝ) * ((Y.1.1.2 : ℤ) : ℝ)| = 1 := by
    rw [abs_mul, abs_unit_intCast, abs_unit_intCast, one_mul]
  rw [abs_mul, h, one_mul, sq]
  exact abs_mul_le_mul_of_abs_le (hw _ _) (hw _ _)

/-- **Equation (5.22) for the extended system.** For the extended Gibbs law of
`cavityFieldEnergyBg` (exchangeable old rows `Pold`), the normalized sum over the constraints `k`
of the expected pair averages of `U_k = (ε ∂_kV(Y)) (ε' ∂_kV(Y'))` differs from
`a³` times the expected pair average of the triple term of three fixed distinct constraints by at
most `8 n² D² a² /(N+1)` times the expected `ν(|F|)`, `a = M/(N+1)`, `n` the number of replicas.
It is the abstract (5.20) of `abs_mul_sum_integral_replicaPairAverage_sub_le_of_perm` applied to
the extended system, with exchangeability by
`integral_replicaPairAverage_cavityBg_tripleKernel_perm`. -/
theorem abs_mul_sum_integral_replicaPairAverage_cavityBg_sub_le {R : Type*} [Fintype R]
    [LinearOrder R] {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (hu : PairPotential u w w₁ D)
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] (t q φ : ℝ) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold]
    (hP : ∀ π : Equiv.Perm (Fin M),
      Pold.map (fun g : Fin M → Fin N → ℝ => fun l => g (π l)) = Pold)
    {j₀ j₁ j₂ : Fin M} (h₀₁ : j₀ ≠ j₁) (h₀₂ : j₀ ≠ j₂) (h₁₂ : j₁ ≠ j₂)
    (f : (R → PerceptronSpin N) → ℝ) :
    |1 / ((N : ℝ) + 1) * ∑ k, ∫ p, replicaPairAverage
          (((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            (cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) ∅ t q φ φ p.1 p.2))
          (fun σ : R → SmartPathState N M × (Fin M → ℝ) => f fun r => (σ r).1.1)
          (fun X Y => (((X.1.1.2 : ℤ) : ℝ) * pairFieldPartial (1 / ((N : ℝ) + 1)) w k
              (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X)) *
            (((Y.1.1.2 : ℤ) : ℝ) * pairFieldPartial (1 / ((N : ℝ) + 1)) w k
              (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y)))
          ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) -
        ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 * ∫ p, replicaPairAverage
          (((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            (cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) ∅ t q φ φ p.1 p.2))
          (fun σ : R → SmartPathState N M × (Fin M → ℝ) => f fun r => (σ r).1.1)
          (fun X Y => (((X.1.1.2 : ℤ) : ℝ) * ((Y.1.1.2 : ℤ) : ℝ)) *
            (w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X j₀) (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X j₁) *
              w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y j₀)
                (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y j₂)))
          ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))| ≤
      8 * (Fintype.card R : ℝ) ^ 2 * D ^ 2 * ((M : ℝ) / ((N : ℝ) + 1)) ^ 2 / ((N : ℝ) + 1) *
        𝔼νBg⟨|f (fun r => (σ r).1.1)|⟩[p, σ; ρ, R, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, ∅, t,
          q, φ, φ, (smartPathDisorder Pold v).prod
            (Measure.pi fun _ : Fin M => gaussianReal 0 1)] := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun x ↦ |f x|
  have h := abs_mul_sum_integral_replicaPairAverage_sub_le_of_perm
    (μ := (smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (E := fun p => cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) ∅ t q φ φ p.1 p.2)
    (measurable_cavityFieldEnergyBg (N := N) (hu.toField (M := M) _).measurable ∅ t q φ φ)
    (F := fun σ : R → SmartPathState N M × (Fin M → ℝ) => f fun r => (σ r).1.1)
    ((measurable_of_finite f).comp (by fun_prop)) (fun σ => hC _)
    (fun k₁ k₂ k₃ p X Y => (((X.1.1.2 : ℤ) : ℝ) * ((Y.1.1.2 : ℤ) : ℝ)) *
      (w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X k₁) (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X k₂) *
        w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y k₁) (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y k₃)))
    (measurable_cavityBg_tripleKernel hu.measurable_partial t q φ φ)
    (abs_cavityBg_tripleKernel_le hu.abs_partial_le t q φ φ)
    (fun π k₁ k₂ k₃ => integral_replicaPairAverage_cavityBg_tripleKernel_perm t q φ v hP π k₁ k₂
      k₃ f)
    (fun k p X Y => (((X.1.1.2 : ℤ) : ℝ) * pairFieldPartial (1 / ((N : ℝ) + 1)) w k
        (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X)) *
      (((Y.1.1.2 : ℤ) : ℝ) * pairFieldPartial (1 / ((N : ℝ) + 1)) w k
        (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y)))
    (one_div_nonneg.2 (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1))
    (fun k p X Y => by
      rw [mul_mul_mul_comm, pairFieldPartial_mul_pairFieldPartial, mul_left_comm]
      simp only [Finset.mul_sum]) h₀₁ h₀₂ h₁₂
  rw [mul_one_div] at h
  exact h.trans_eq (by ring)

end SpinGlasses
