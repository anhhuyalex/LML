/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiNeg
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.PiMulVec
import LeanMachineLearning.SpinGlasses.OverlapNotation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFreeEnergy
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.Probability.IdentDistrib
import LeanMachineLearning.SpinGlasses.Basic

/-!
# Labels given by a teacher: reduction to a fixed overlap

The labels of the patterns are functions of `N^{-1/2} τ · x` and of independent noise `θ`, where
`τ ∈ {±1}^N` is a hidden vector, the teacher. The energy of a configuration `σ` for one pattern is
`f θ (N^{-1/2} τ · x) (N^{-1/2} σ · x)`. This file reduces the free energy to the case of labels
that are independent of the patterns, at a fixed overlap of `σ` and `τ`.

* The law of the free energy does not depend on the teacher.
* The field `z = N^{-1/2} τ · x` can be replaced by an independent standard Gaussian variable. The
  field of `σ` then is `R z + N^{-1/2} (σ - R τ) · x`, where `R` is the overlap of `σ` and `τ`. So
  `(θ, z)` is a random type that is independent of the vector `x`.
* The free energy is the largest of the free energies restricted to one value of the overlap, up to
  an error `log (N + 1)`.

The limit of the free energy, the Parisi formula with a teacher, is proved in
`TeacherParisiFormula.lean`.

## Main results

* `SpinGlasses.isingPatternFreeEnergy_teacher_mul`,
  `SpinGlasses.identDistrib_isingPatternFreeEnergy_teacher`: change of the teacher.
* `SpinGlasses.exists_measurePreserving_teacherEnergy_resampled`,
  `SpinGlasses.identDistrib_isingPatternFreeEnergy_resampled`: the independent type.
* `SpinGlasses.log_sum_exp_mem_Icc_sup'_overlap`: the restriction to one overlap.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

/-- The energy `f θ (N^{-1/2} τ · y) (N^{-1/2} σ · y)` of a pattern `(θ, y)` at the
configuration `σ` for the teacher `τ`. -/
scoped notation "teacherEnergy[" N ", " f ", " τ "]" =>
  (fun (σ : Fin N → ℤˣ) y => f (Prod.fst y) patternField[N, τ, Prod.snd y]
    patternField[N, σ, Prod.snd y])

/-- The energy of a pattern `((θ, z), y)` at the configuration `σ`, where the field of the teacher
`τ` is the variable `z`, and `y` is independent of `z`. The field of `σ` is
`R z + N^{-1/2} (σ - R τ) · y`, where `R` is the overlap of `τ` and `σ`. -/
scoped notation "resampledEnergy[" N ", " f ", " τ "]" =>
  (fun (σ : Fin N → ℤˣ) y => f (Prod.fst (Prod.fst y)) (Prod.snd (Prod.fst y))
    (overlap[N, τ, σ] * Prod.snd (Prod.fst y) +
      (patternField[N, σ, Prod.snd y] - overlap[N, τ, σ] * patternField[N, τ, Prod.snd y])))

variable {Θ : Type*} {f : Θ → ℝ → ℝ → ℝ} {N M : ℕ}

/-! ### Change of the teacher -/

/-- Signs can be moved from the configuration to the pattern. -/
theorem patternField_mul (σ s : Fin N → ℤˣ) (y : Fin N → ℝ) :
    patternField[N, s * σ, y] = patternField[N, σ, fun i => ((s i : ℤ) : ℝ) * y i] := by
  simp only [dotProduct, Pi.mul_apply, Units.val_mul, Int.cast_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The overlap does not change if both configurations are multiplied by the same signs. -/
theorem overlap_mul_mul (s τ σ : Fin N → ℤˣ) : overlap[N, s * τ, s * σ] = overlap[N, τ, σ] := by
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]

/-- **Change of the teacher, for every sample.** The free energy for the teacher `s τ` is the free
energy for the teacher `τ` and the patterns with the signs `s`. -/
theorem isingPatternFreeEnergy_teacher_mul (f : Θ → ℝ → ℝ → ℝ) (s τ : Fin N → ℤˣ)
    (x : Fin M → Θ × (Fin N → ℝ)) :
    isingPatternFreeEnergy teacherEnergy[N, f, s * τ] x =
      isingPatternFreeEnergy teacherEnergy[N, f, τ]
        fun a => ((x a).1, fun i => ((s i : ℤ) : ℝ) * (x a).2 i) := by
  simp only [isingPatternFreeEnergy_def, ← patternField_mul]
  exact congrArg (fun r => Real.log ((2 ^ N)⁻¹ * r)) (Fintype.sum_equiv (Equiv.mulLeft s⁻¹) _ _
    fun σ => by simp only [Equiv.coe_mulLeft, mul_inv_cancel_left])

variable [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]

theorem measurable_teacherEnergy (hf : Measurable fun p : Θ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
    (τ σ : Fin N → ℤˣ) : Measurable (teacherEnergy[N, f, τ] σ) :=
  hf.comp (by fun_prop : Measurable fun y : Θ × (Fin N → ℝ) =>
    (y.1, patternField[N, τ, y.2], patternField[N, σ, y.2]))

/-- The joint law of the types and the patterns does not change if the entries of all patterns are
multiplied by the same signs, for independent entries with a symmetric law. -/
theorem measurePreserving_signs_mul_patterns {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] (s : Fin N → ℤˣ) :
    MeasurePreserving
      (fun (x : Fin M → Θ × (Fin N → ℝ)) a => ((x a).1, fun i => ((s i : ℤ) : ℝ) * (x a).2 i))
      (Measure.pi fun _ : Fin M => ν.prod (Measure.pi fun _ : Fin N => μ))
      (Measure.pi fun _ : Fin M => ν.prod (Measure.pi fun _ : Fin N => μ)) :=
  measurePreserving_pi _ _ fun _ => (MeasurePreserving.id ν).prod (by
    simpa only [zsmul_eq_mul] using measurePreserving_units_zsmul_pi (fun _ => μ) s)

/-- **The law of the free energy does not depend on the teacher,** if the entries of the patterns
are independent with a symmetric law. -/
theorem identDistrib_isingPatternFreeEnergy_teacher {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] (hf : Measurable fun p : Θ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
    (τ τ' : Fin N → ℤˣ) :
    IdentDistrib (fun x => isingPatternFreeEnergy teacherEnergy[N, f, τ] x)
      (fun x => isingPatternFreeEnergy teacherEnergy[N, f, τ'] x)
      (Measure.pi fun _ : Fin M => ν.prod (Measure.pi fun _ : Fin N => μ))
      (Measure.pi fun _ : Fin M => ν.prod (Measure.pi fun _ : Fin N => μ)) := by
  have h1 := (measurePreserving_signs_mul_patterns (M := M) (ν := ν) (μ := μ)
    (τ * τ'⁻¹)).identDistrib_comp
    (measurable_isingPatternFreeEnergy (measurable_teacherEnergy hf τ'))
  simp only [Function.comp_def, ← isingPatternFreeEnergy_teacher_mul, inv_mul_cancel_right] at h1
  exact h1

/-! ### An independent field of the teacher -/

/-- The unit vectors `N^{-1/2} σ` and `N^{-1/2} τ` have the scalar product `overlap σ τ`. -/
theorem patternField_inv_sqrt_mul {N : ℕ} (σ τ : Fin N → ℤˣ) :
    patternField[N, σ, fun i => (√(N : ℝ))⁻¹ * ((τ i : ℤ) : ℝ)] = overlap[N, σ, τ] := by
  have hs : (√(N : ℝ))⁻¹ * (√(N : ℝ))⁻¹ = (N : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt N.cast_nonneg]
  simp only [dotProduct, Finset.mul_sum, ← hs]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The field of `σ` for a pattern whose field for the teacher `τ` is replaced by `z`. -/
theorem patternField_smul_add_sub_smul (τ σ : Fin N → ℤˣ) (z : ℝ) (y : Fin N → ℝ) :
    patternField[N, σ, z • (fun i => (√(N : ℝ))⁻¹ * ((τ i : ℤ) : ℝ)) +
        (y - patternField[N, τ, y] • fun i => (√(N : ℝ))⁻¹ * ((τ i : ℤ) : ℝ))] =
      overlap[N, τ, σ] * z +
        (patternField[N, σ, y] - overlap[N, τ, σ] * patternField[N, τ, y]) := by
  have h : patternField[N, σ, fun i => (√(N : ℝ))⁻¹ * ((τ i : ℤ) : ℝ)] = overlap[N, τ, σ] := by
    rw [patternField_inv_sqrt_mul, dotProduct_comm]
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, h, smul_eq_mul]
  ring

/-- **The field of the teacher can be resampled.** There is a measure preserving map from the
patterns `((θ, z), y)` with independent `θ`, `z` and `y` to the patterns `(θ, y)`, such that `z` is
the field of the teacher in the new pattern. The map depends neither on the activation function nor
on the configuration. So the joint law of the energies of all configurations, for several activation
functions, does not change. -/
theorem exists_measurePreserving_teacherEnergy_resampled (ν : Measure Θ) [IsProbabilityMeasure ν]
    (hN : N ≠ 0) (τ : Fin N → ℤˣ) (M : ℕ) :
    ∃ T : (Fin M → (Θ × ℝ) × (Fin N → ℝ)) → Fin M → Θ × (Fin N → ℝ),
      MeasurePreserving T
        (Measure.pi fun _ : Fin M => typedPatternLaw[ν.prod (gaussianReal 0 1), N])
        (Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) ∧
      ∀ (f : Θ → ℝ → ℝ → ℝ) (x : Fin M → (Θ × ℝ) × (Fin N → ℝ)) (σ : Fin N → ℤˣ) (i : Fin M),
        teacherEnergy[N, f, τ] σ (T x i) = resampledEnergy[N, f, τ] σ (x i) := by
  have hself : overlap[N, τ, τ] = 1 := inv_mul_units_dotProduct_self (by simp) (by positivity) τ
  have he : (fun i : Fin N => (√(N : ℝ))⁻¹ * ((τ i : ℤ) : ℝ)) ⬝ᵥ
      (fun i => (√(N : ℝ))⁻¹ * ((τ i : ℤ) : ℝ)) = 1 := by
    have h := patternField_smul_add_sub_smul τ τ 1 0
    simpa [hself] using h
  refine ⟨_, measurePreserving_pi _ _ fun _ => ((MeasurePreserving.id ν).prod
    (measurePreserving_smul_add_sub_smul he)).comp (measurePreserving_prodAssoc _ _ _),
      fun f x σ i => ?_⟩
  simp only [Function.comp_def, MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk,
    Equiv.prodAssoc_apply, Prod.map_apply, id_eq, patternField_smul_add_sub_smul, hself, one_mul,
    sub_self, add_zero]

/-- **The field of the teacher as an independent type.** For Gaussian patterns, the free energy has
the same law as the free energy of patterns `((θ, z), y)` with independent `θ`, `z` and `y`, where
`z` is the field of the teacher. The field of `σ` is `R z + N^{-1/2} (σ - R τ) · y`, and `R` is the
overlap of `σ` and the teacher `τ`. -/
theorem identDistrib_isingPatternFreeEnergy_resampled (hN : N ≠ 0)
    (hf : Measurable fun p : Θ × ℝ × ℝ => f p.1 p.2.1 p.2.2) (τ : Fin N → ℤˣ) :
    IdentDistrib (fun x => isingPatternFreeEnergy resampledEnergy[N, f, τ] x)
      (fun x => isingPatternFreeEnergy teacherEnergy[N, f, τ] x)
      (Measure.pi fun _ : Fin M => typedPatternLaw[ν.prod (gaussianReal 0 1), N])
      (Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) := by
  obtain ⟨T, hT, h⟩ := exists_measurePreserving_teacherEnergy_resampled ν hN τ M
  simpa only [Function.comp_def, isingPatternFreeEnergy_def, h] using
    hT.identDistrib_comp (measurable_isingPatternFreeEnergy (measurable_teacherEnergy hf τ))

/-! ### Restriction to one overlap -/

/-- The overlap with a fixed configuration has at most `N + 1` values. -/
theorem card_image_overlap_le (τ : Fin N → ℤˣ) :
    (Finset.univ.image fun σ : Fin N → ℤˣ => overlap[N, τ, σ]).card ≤ N + 1 := by
  refine (Finset.card_le_card (t := (Finset.range (N + 1)).image fun k : ℕ =>
    (N : ℝ)⁻¹ * (N - 2 * k)) ?_).trans (Finset.card_image_le.trans_eq (Finset.card_range _))
  refine Finset.image_subset_iff.2 fun σ _ => Finset.mem_image.2
    ⟨(Finset.univ.filter fun i => τ i ≠ σ i).card, Finset.mem_range_succ_iff.2
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N)), ?_⟩
  rw [units_dotProduct_eq_card_sub_two_mul, Fintype.card_fin]

/-- **The free energy is the largest free energy at one overlap,** up to `log (N + 1)`. Here `E` is
any energy, and `τ` is a fixed configuration. -/
theorem log_sum_exp_mem_Icc_sup'_overlap (τ : Fin N → ℤˣ) (E : (Fin N → ℤˣ) → ℝ) :
    Real.log (∑ σ, Real.exp (E σ)) ∈
      Set.Icc ((Finset.univ.image fun σ : Fin N → ℤˣ => overlap[N, τ, σ]).sup'
          (Finset.univ_nonempty.image _) fun r =>
            Real.log (∑ σ with overlap[N, τ, σ] = r, Real.exp (E σ)))
        ((Finset.univ.image fun σ : Fin N → ℤˣ => overlap[N, τ, σ]).sup'
          (Finset.univ_nonempty.image _) (fun r =>
            Real.log (∑ σ with overlap[N, τ, σ] = r, Real.exp (E σ))) + Real.log (N + 1)) := by
  have h := log_sum_exp_mem_Icc_sup'_fiber (fun σ : Fin N → ℤˣ => overlap[N, τ, σ]) E
  refine ⟨h.1, h.2.trans (add_le_add_right (Real.log_le_log ?_ ?_) _)⟩
  · exact Nat.cast_pos.2 (Finset.univ_nonempty.image _).card_pos
  · exact_mod_cast card_image_overlap_le τ

end SpinGlasses
