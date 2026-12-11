/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ProductTiltedFiber
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairAverageTriple
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityBgNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointSymmetry
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpTimeDerivativeIntegrated
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.PairTripleKernelBound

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
  obtain ⟨Cf, hCf⟩ := exists_abs_le_of_finite f
  have hfm : Measurable fun a : SmartPathState N M => (0 : ℝ) := measurable_const
  have hF₁ : Measurable fun a : R → SmartPathState N M => f (fun r => (a r).1) :=
    measurable_spin_only f
  have hY : ∀ x : SmartPathState N M × (Fin M → ℝ), cavityFieldVecBg ∅ t q φ φ ω z x =
      fun j => Real.cos φ * smartPathField t ω x.1 j +
        Real.sin φ * (Real.sqrt q * z j + Real.sqrt (1 - q) * x.2 j) := fun x => by
    funext j
    simp only [cavityFieldVecBg_def, ite_self]
  have hker : smartPathFieldKernel interpEffPartial[M, V, V', q, s, z] t ω k = fun x y =>
      Real.cos φ ^ 2 * ((((x.1.2 : ℤ) : ℝ) *
          ∫ ξ, V' k (fun j => Real.cos φ * smartPathField t ω x j +
          Real.sin φ * (Real.sqrt q * z j + Real.sqrt (1 - q) * ξ j))
          ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1).tilted (fun ξ => V fun j =>
            Real.cos φ * smartPathField t ω x j +
              Real.sin φ * (Real.sqrt q * z j + Real.sqrt (1 - q) * ξ j))) *
        (((y.1.2 : ℤ) : ℝ) * ∫ ξ, V' k (fun j => Real.cos φ * smartPathField t ω y j +
          Real.sin φ * (Real.sqrt q * z j + Real.sqrt (1 - q) * ξ j))
          ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1).tilted (fun ξ => V fun j =>
            Real.cos φ * smartPathField t ω y j +
              Real.sin φ * (Real.sqrt q * z j + Real.sqrt (1 - q) * ξ j)))) := by
    funext x y
    rw [smartPathFieldKernel_effectiveFieldPartial, ← hc, ← hs]
    ring
  rw [hker, replicaPairAverage_const_mul, ← hc, ← hs]
  congr 1
  have hε : ∀ x : SmartPathState N M × (Fin M → ℝ), |((x.1.1.2 : ℤ) : ℝ)| ≤ 1 := fun x => by
    rw [abs_units_cast_eq_one]
  have hW : Measurable fun x : SmartPathState N M × (Fin M → ℝ) =>
      V (cavityFieldVecBg ∅ t q φ φ ω z x) :=
    hV.measurable.comp (measurable_cavityFieldVecBg_comp ∅ t q φ φ measurable_const
      measurable_const measurable_id)
  have hH : Measurable fun x : SmartPathState N M × (Fin M → ℝ) =>
      ((x.1.1.2 : ℤ) : ℝ) * V' k (cavityFieldVecBg ∅ t q φ φ ω z x) :=
    (by fun_prop : Measurable fun x : SmartPathState N M × (Fin M → ℝ) => ((x.1.1.2 : ℤ) : ℝ)).mul
      ((hV.measurable_partial k).comp (measurable_cavityFieldVecBg_comp ∅ t q φ φ measurable_const
        measurable_const measurable_id))
  have hHb : ∀ x : SmartPathState N M × (Fin M → ℝ),
      |((x.1.1.2 : ℤ) : ℝ) * V' k (cavityFieldVecBg ∅ t q φ φ ω z x)| ≤ D := fun x => by
    rw [abs_mul, abs_units_cast_eq_one, one_mul]
    exact hV.abs_partial_le _ _
  have hD : Measurable fun a : SmartPathState N M => ((a.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2 :=
    by fun_prop
  have h := replicaPairAverage_tilted_prod_add_fiber_mul (R := R) (μ := smartBase[ρ, M])
    (ν := Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (D := fun a : SmartPathState N M => ((a.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2) hD
    (M₀ := Real.sqrt (1 - t) * |ω.2|) (fun a => by
      calc _ ≤ |((a.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2| := le_abs_self _
        _ = _ := by
          rw [abs_mul, abs_mul, abs_units_cast_eq_one, one_mul,
            abs_of_nonneg (Real.sqrt_nonneg _)])
    (W := fun x => V (cavityFieldVecBg ∅ t q φ φ ω z x)) hW (C := B) (fun x => hV.le _)
    (f := fun a : R → SmartPathState N M => f (fun r => (a r).1)) hF₁ (Cf := Cf)
    (fun a => hCf _) hH hH hHb hHb
  have e1 : cavityFieldEnergyBg V ∅ t q φ φ ω z =
      fun x : SmartPathState N M × (Fin M → ℝ) =>
        ((x.1.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2 +
          V (cavityFieldVecBg ∅ t q φ φ ω z x) := rfl
  rw [e1, h]
  congr 1
  funext a
  funext a'
  simp only [integral_const_mul, hY]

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
  obtain ⟨cz, hcz, hczm⟩ := exists_measurePreserving_perm_gaussian (M := M) π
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
    change cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) ∅ t q φ φ
      (smartPathDisorderPerm π p.1) (cz p.2) (smartPathStatePerm π a.1, cz a.2) = _
    rw [hczf, hczf]
    exact cavityFieldEnergyBg_perm π (pairFieldEnergy_comp_perm _ u π) t q φ p.1 p.2 a.1 a.2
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
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] (t q φ : ℝ) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold]
    (hP : ∀ π : Equiv.Perm (Fin M),
      Pold.map (fun g : Fin M → Fin N → ℝ => fun l => g (π l)) = Pold)
    {j₀ j₁ j₂ : Fin M} (h₀₁ : j₀ ≠ j₁) (h₀₂ : j₀ ≠ j₂) (h₁₂ : j₁ ≠ j₂)
    (f : (R → PerceptronSpin N) → ℝ) :
    let ν (p : SmartPathDisorder N M × (Fin M → ℝ)) :=
      ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) ∅ t q φ φ p.1 p.2)
    let F (σ : R → SmartPathState N M × (Fin M → ℝ)) := f fun r => (σ r).1.1
    let P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    |1 / ((N : ℝ) + 1) * ∑ k, ∫ p, replicaPairAverage (ν p) F
          (fun X Y => (((X.1.1.2 : ℤ) : ℝ) * pairFieldPartial (1 / ((N : ℝ) + 1)) w k
              (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X)) *
            (((Y.1.1.2 : ℤ) : ℝ) * pairFieldPartial (1 / ((N : ℝ) + 1)) w k
              (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y))) ∂P -
        ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 * ∫ p, replicaPairAverage (ν p) F
          (fun X Y => (((X.1.1.2 : ℤ) : ℝ) * ((Y.1.1.2 : ℤ) : ℝ)) *
            (w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X j₀) (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X j₁) *
              w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y j₀)
                (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y j₂))) ∂P| ≤
      8 * (Fintype.card R : ℝ) ^ 2 * D ^ 2 * ((M : ℝ) / ((N : ℝ) + 1)) ^ 2 / ((N : ℝ) + 1) *
        ∫ p, ∫ σ, |F σ| ∂(Measure.pi fun _ : R => ν p) ∂P := by
  intro ν F P
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu.abs_partial_le 0 0)
  have hV := hu.toField (M := M) (1 / ((N : ℝ) + 1))
  have hVm := hV.measurable
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite f
  have hFm : Measurable F :=
    (measurable_of_finite f).comp (measurable_pi_iff.2 fun r =>
      measurable_fst.comp (measurable_fst.comp (measurable_pi_apply r)))
  have hY (k : Fin M) : Measurable fun r : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) => cavityFieldVecBg ∅ t q φ φ r.1.1 r.1.2 r.2 k :=
    (measurable_pi_apply k).comp (measurable_cavityFieldVecBg ∅ t q φ φ)
  have hε : Measurable fun r : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) => ((r.2.1.1.2 : ℤ) : ℝ) := by fun_prop
  have hYm : ∀ (k : Fin M) (g : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) × (SmartPathState N M × (Fin M → ℝ)) →
        SmartPathState N M × (Fin M → ℝ)), Measurable g →
      Measurable fun b => cavityFieldVecBg ∅ t q φ φ b.1.1 b.1.2 (g b) k := fun k g hg =>
    (measurable_pi_apply k).comp (measurable_cavityFieldVecBg_comp ∅ t q φ φ
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) hg)
  have hεm : ∀ g : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) × (SmartPathState N M × (Fin M → ℝ)) →
        SmartPathState N M × (Fin M → ℝ), Measurable g →
      Measurable fun b => ((((g b).1.1.2 : ℤˣ) : ℤ) : ℝ) := fun g hg =>
    (measurable_of_countable (fun a : PerceptronSpin N => (((a.2 : ℤˣ) : ℤ) : ℝ))).comp
      (measurable_fst.comp (measurable_fst.comp hg))
  obtain ⟨Tr, hTr⟩ : ∃ Tr : Fin M → Fin M → Fin M → SmartPathDisorder N M × (Fin M → ℝ) →
      SmartPathState N M × (Fin M → ℝ) → SmartPathState N M × (Fin M → ℝ) → ℝ,
      ∀ k₁ k₂ k₃ p X Y, Tr k₁ k₂ k₃ p X Y =
        (((X.1.1.2 : ℤ) : ℝ) * ((Y.1.1.2 : ℤ) : ℝ)) *
          (w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X k₁) (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X k₂) *
            w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y k₁)
              (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y k₃)) := ⟨_, fun _ _ _ _ _ _ => rfl⟩
  have hTrm : ∀ k₁ k₂ k₃, Measurable fun b : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) × (SmartPathState N M × (Fin M → ℝ)) =>
      Tr k₁ k₂ k₃ b.1 b.2.1 b.2.2 := fun k₁ k₂ k₃ => by
    simp only [hTr]
    exact ((hεm _ (measurable_fst.comp measurable_snd)).mul
      (hεm _ (measurable_snd.comp measurable_snd))).mul
      ((hu.measurable_partial.comp ((hYm k₁ _ (measurable_fst.comp measurable_snd)).prodMk
        (hYm k₂ _ (measurable_fst.comp measurable_snd)))).mul
      (hu.measurable_partial.comp ((hYm k₁ _ (measurable_snd.comp measurable_snd)).prodMk
        (hYm k₃ _ (measurable_snd.comp measurable_snd)))))
  have hTrb : ∀ k₁ k₂ k₃ p X Y, |Tr k₁ k₂ k₃ p X Y| ≤ D ^ 2 := fun k₁ k₂ k₃ p X Y => by
    rw [hTr, abs_mul, abs_mul, abs_mul, abs_units_cast_eq_one, abs_units_cast_eq_one, one_mul,
      one_mul, sq]
    exact mul_le_mul (hu.abs_partial_le _ _) (hu.abs_partial_le _ _) (abs_nonneg _) hD
  have hprob : ∀ p : SmartPathDisorder N M × (Fin M → ℝ), IsProbabilityMeasure
      (((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) ∅ t q φ φ p.1 p.2)) := fun p =>
    isProbabilityMeasure_tilted_cavityFieldEnergyBg hVm (fun S => hV.le S) ∅ t q φ φ p
  have hE := measurable_cavityFieldEnergyBg (N := N) hVm ∅ t q φ φ
  have hperm : ∀ (π : Equiv.Perm (Fin M)) (k₁ k₂ k₃ : Fin M),
      ∫ p, replicaPairAverage (ν p) F (Tr k₁ k₂ k₃ p) ∂P =
        ∫ p, replicaPairAverage (ν p) F (Tr (π k₁) (π k₂) (π k₃) p) ∂P := by
    intro π k₁ k₂ k₃
    have h := integral_replicaPairAverage_cavityBg_tripleKernel_perm (u := u) (w := w) (ρ := ρ)
      t q φ v hP π k₁ k₂ k₃ f
    simp only [← hTr] at h
    exact h
  obtain ⟨Uk, hUk⟩ : ∃ Uk : Fin M → SmartPathDisorder N M × (Fin M → ℝ) →
      SmartPathState N M × (Fin M → ℝ) → SmartPathState N M × (Fin M → ℝ) → ℝ,
      ∀ k p X Y, Uk k p X Y = (((X.1.1.2 : ℤ) : ℝ) * pairFieldPartial (1 / ((N : ℝ) + 1)) w k
              (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X)) *
            (((Y.1.1.2 : ℤ) : ℝ) * pairFieldPartial (1 / ((N : ℝ) + 1)) w k
              (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y)) := ⟨_, fun _ _ _ _ => rfl⟩
  have hUk' : ∀ k p X Y, Uk k p X Y = (1 / ((N : ℝ) + 1)) ^ 2 *
      ∑ k₂ ∈ Finset.univ.erase k, ∑ k₃ ∈ Finset.univ.erase k, Tr k k₂ k₃ p X Y := by
    intro k p X Y
    simp only [hUk, hTr, pairFieldPartial_def]
    rw [show ∀ a b c A B : ℝ, (a * (c * A)) * (b * (c * B)) = c ^ 2 * (a * b) * (A * B)
      from fun a b c A B => by ring, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₃ _ => ?_
    ring
  have key := abs_mul_sum_integral_replicaPairAverage_sub_le_of_perm (μ :=
    (smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) (P := P)
    (E := fun p => cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) ∅ t q φ φ
      p.1 p.2) (F := F) (C := C) (B₀ := D ^ 2) (Tr := Tr) (Uk := Uk) (c := 1 / ((N : ℝ) + 1))
    (hE := hE) (hprob := fun p => by exact hprob p) (hF := hFm) (hFb := fun σ => hC _)
    (hTrm := hTrm)
    (hTrb := hTrb) (hperm := hperm) (hc := by positivity) (hUk := hUk') (h₀₁ := h₀₁)
    (h₀₂ := h₀₂) (h₁₂ := h₁₂)
  have e1 : ∀ k p, Uk k p = fun X Y => (((X.1.1.2 : ℤ) : ℝ) * pairFieldPartial
      (1 / ((N : ℝ) + 1)) w k (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X)) *
        (((Y.1.1.2 : ℤ) : ℝ) * pairFieldPartial (1 / ((N : ℝ) + 1)) w k
          (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y)) := fun k p => funext₂ (hUk k p)
  have e2 : ∀ p, Tr j₀ j₁ j₂ p = fun X Y => (((X.1.1.2 : ℤ) : ℝ) * ((Y.1.1.2 : ℤ) : ℝ)) *
      (w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X j₀) (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X j₁) *
        w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y j₀)
          (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y j₂)) := fun p => funext₂ (hTr j₀ j₁ j₂ p)
  simp only [e1, e2] at key
  have e3 : (M : ℝ) * (1 / ((N : ℝ) + 1)) = (M : ℝ) / ((N : ℝ) + 1) := mul_one_div _ _
  rw [e3] at key
  refine key.trans_eq ?_
  ring

end SpinGlasses
