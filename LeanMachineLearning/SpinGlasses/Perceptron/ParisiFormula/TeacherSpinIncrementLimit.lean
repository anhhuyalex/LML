/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherAddedSpinLimit
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherSpinAverages
import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticTaylor
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RestrictedReplicaLimit
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivBounds
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherRestoredCovariance
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MagnetizationFieldFunctional
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.RotationIncrement
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Probability.ReplicaArrayLimit
import LeanMachineLearning.SpinGlasses.Basic

/-!
# The free energy of one more spin in the perceptron with a teacher, in the limit

This file combines the lower bound for one more spin (`TeacherSpinLowerBound.lean`), the limits of
the covariances and of the corrections (`TeacherRestoredCovariance.lean`), the averages of the new
spin (`TeacherSpinAverages.lean`) and the free energy of an added spin
(`TeacherAddedSpinLimit.lean`). If the overlap with the teacher concentrates at `m` and the overlap
arrays converge to a Ghirlanda–Guerra law, then one more spin increases the mean of `log ∑ exp`
asymptotically by at least `log 2 + S + ψ m`, where `S` is the conjugate of the field functional at
the magnetization `m`.

The proof removes the configurations whose overlap with the teacher is larger than a number `ρ` with
`|m| < ρ < 1`. In the remaining system the residual fields are a bounded distance away from a
degenerate field. The limit is first taken along an ultrafilter, where all laws of arrays converge.

## Main results

* `SpinGlasses.exists_tendsto_zero_and_forall_sub_le_teacher_increment`: the increment is at least
  the increment for a separate new spin in the restricted system, up to an error that tends to zero.
* `SpinGlasses.exists_stepPathConjugate_eq_and_forall_eventually_le_teacher_increment`: the lower
  bound in the limit.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Proposition 7.2, treats the case
  without a teacher. The version with a teacher is not in that paper.
* D. Fu and Y. Sohn, *Parisi formula for Ising and Spherical Perceptrons*, 2026, Theorem 1.6,
  has a formula with a teacher for spherical weights at zero temperature.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped BoundedContinuousFunction Matrix

namespace SpinGlasses

open scoped IsingPerturbation

/-- The mean of `log ∑ exp` for the perceptron with the teacher `τ`, over the configurations
that are not `± τ`. -/
scoped notation "teacherMeanLogZ[" ν ", " M ", " N ", " f ", " τ ", " ψ ", " s ", " y "]" =>
  ∫ z, Real.log (∑ σ : nonTeacher[N, τ], Real.exp teacherEnergy[N, f, τ, ψ, s, y, z, σ.val])
    ∂teacherLaw[ν, M, N]

variable {Θ : Type} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} {ν : Measure Θ} [IsProbabilityMeasure ν]

section

variable {ι : Type*} {U : Ultrafilter ι} {N M : ι → ℕ} {τ : ∀ i, Fin (N i) → ℤˣ} {z₀ : ι → ℤˣ}
  {R D r ρ : ℝ} [∀ i, Nonempty awayTeacher[N i, τ i, ρ]] {ψ ψ' : ℝ → ℝ} {L : ℝ}
  {s s' : ι → ℝ} {y : ι → ℕ → ℝ} {m c : ℝ}

/-- If the overlap concentrates at `m` with `|m| < ρ`, then the configurations with `ρ < |R|` have a
vanishing mean Gibbs weight, and the overlap concentrates at `m` in the restricted system. -/
private theorem tendsto_mass_and_concentration_awayTeacher {l : Filter ι} {M : ι → ℕ}
    (hfm : Measurable (uncurry f)) (hm : |m| < ρ)
    (hconc : Tendsto (fun i => ∫ z, ∫ σ : nonTeacher[N i, τ i], (overlap[N i, τ i, σ.val] - m) ^ 2
      ∂(Measure.count.tilted fun σ : nonTeacher[N i, τ i] =>
        teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val]) ∂teacherLaw[ν, M i, N i]) l (𝓝 0)) :
    Tendsto (fun i => ∫ z, (Measure.count.tilted fun σ : nonTeacher[N i, τ i] =>
      teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val]).real {σ | ¬ |overlap[N i, τ i, σ.val]| ≤ ρ}
        ∂teacherLaw[ν, M i, N i]) l (𝓝 0) ∧
      Tendsto (fun i => ∫ z, ∫ σ : awayTeacher[N i, τ i, ρ], (overlap[N i, τ i, σ.val.val] - m) ^ 2
        ∂(Measure.count.tilted fun σ : awayTeacher[N i, τ i, ρ] =>
          teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val.val]) ∂teacherLaw[ν, M i, N i]) l
            (𝓝 0) := by
  have hH (i) (σ : nonTeacher[N i, τ i]) :=
    measurable_perturbedTeacherEnergy hfm (N i) (M i) (τ i) ψ (s i) (y i) σ.val
  have hS (i) : Nonempty nonTeacher[N i, τ i] :=
    (inferInstance : Nonempty awayTeacher[N i, τ i, ρ]).map Subtype.val
  have hprob (i) (E : nonTeacher[N i, τ i] → ℝ) : IsProbabilityMeasure (Measure.count.tilted E) :=
    isProbabilityMeasure_tilted .of_finite
  have hprob' (i) (E : awayTeacher[N i, τ i, ρ] → ℝ) :
      IsProbabilityMeasure (Measure.count.tilted E) := isProbabilityMeasure_tilted .of_finite
  have h1 := tendsto_integral_real_count_tilted_not_abs_le (P := fun i => teacherLaw[ν, M i, N i])
    hH (D := fun i (σ : nonTeacher[N i, τ i]) => overlap[N i, τ i, σ.val]) (K := 1)
    (fun i σ => abs_inv_mul_units_dotProduct_le_one (by simp) _ _) hm hconc
  have hr (i) : (range (Subtype.val : awayTeacher[N i, τ i, ρ] → nonTeacher[N i, τ i]))ᶜ =
      {σ | ¬ |overlap[N i, τ i, σ.val]| ≤ ρ} := by
    rw [Subtype.range_coe_subtype]; rfl
  refine ⟨h1, ?_⟩
  have h2 := tendsto_integral_integral_pi_count_tilted_comp_sub hH
    (fun i => Subtype.val_injective (p := fun σ : nonTeacher[N i, τ i] =>
      |overlap[N i, τ i, σ.val]| ≤ ρ)) (by simpa only [hr] using h1) Unit
    (F := fun i σ => (overlap[N i, τ i, (σ ()).val] - m) ^ 2) (K := (1 + |m|) ^ 2) fun i σ => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add_left
        (abs_inv_mul_units_dotProduct_le_one (by simp) _ _) _)) 2
  have e1 (i) (E : nonTeacher[N i, τ i] → ℝ) := integral_pi_eval (Measure.count.tilted E) ()
    (fun σ : nonTeacher[N i, τ i] => (overlap[N i, τ i, σ.val] - m) ^ 2)
      StronglyMeasurable.of_discrete.aestronglyMeasurable
  have e2 (i) (E : awayTeacher[N i, τ i, ρ] → ℝ) := integral_pi_eval (Measure.count.tilted E) ()
    (fun σ : awayTeacher[N i, τ i, ρ] => (overlap[N i, τ i, σ.val.val] - m) ^ 2)
      StronglyMeasurable.of_discrete.aestronglyMeasurable
  simp only [comp_def, e1, e2] at h2
  simpa only [sub_add_cancel, add_zero] using h2.add hconc

/-- **The free energy of one more spin is at least the free energy of a separate new spin**, up to
an error that tends to zero. -/
theorem exists_tendsto_zero_and_forall_sub_le_teacher_increment {l : Filter ι}
    (hN : Tendsto N l atTop) (hNρ : ∀ i, 2 ≤ (1 - ρ) * N i) (hMN : ∀ i, (M i : ℝ) / N i ≤ r)
    (hρ : ρ < 1) (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (hψ : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc (-1 : ℝ) 1,
      |ψ x' - ψ x - ψ' x * (x' - x)| ≤ L * (x' - x) ^ 2)
    (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, 0 ≤ s' i)
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) l (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0)) (hy : ∀ i q, |y i q| ≤ 2)
    (hc : Tendsto (fun i => ∫ z, ∫ σ : awayTeacher[N i, τ i, ρ],
      (residualCorrection[N i, f, τ i, Prod.fst z, σ.val.val] - c) ^ 2
        ∂(Measure.count.tilted fun σ : awayTeacher[N i, τ i, ρ] =>
          teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val.val]) ∂teacherLaw[ν, M i, N i]) l (𝓝 0))
    (hmass : Tendsto (fun i => ∫ z, (Measure.count.tilted fun σ : nonTeacher[N i, τ i] =>
      teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val]).real {σ | ¬ |overlap[N i, τ i, σ.val]| ≤ ρ}
        ∂teacherLaw[ν, M i, N i]) l (𝓝 0))
    {B : ∀ i, (Fin (M i) → Θ × (Fin (N i) → ℝ)) × ((q : ℕ) → (Fin (q + 1) → Fin (N i)) → ℝ) →
      (Fin (M i) → ℝ) → awayTeacher[N i, τ i, ρ] × ℤˣ → ℝ}
    (hB : ∀ i z t x, B i z t x =
      newSpinEnergy[N i, f, τ i, ψ, ψ', c, Prod.fst z, t, x.1.val.val, x.2]) :
    ∃ δ : ι → ℝ, Tendsto δ l (𝓝 0) ∧ ∀ i,
      ∫ z, ∫ t, Real.log (∑ x : awayTeacher[N i, τ i, ρ] × ℤˣ,
          Real.exp (teacherEnergy[N i, f, τ i, ψ, s i, y i, z, x.1.val.val] + B i z t x))
            ∂(Measure.pi fun _ : Fin (M i) => gaussianReal 0 1) ∂teacherLaw[ν, M i, N i] -
        ∫ z, Real.log (∑ σ : awayTeacher[N i, τ i, ρ],
          Real.exp teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val.val])
            ∂teacherLaw[ν, M i, N i] - δ i ≤
        teacherMeanLogZ[ν, M i, N i + 1, f, addSpin[τ i, z₀ i], ψ, s' i, y i] -
          teacherMeanLogZ[ν, M i, N i, f, τ i, ψ, s i, y i] := by
  obtain ⟨b, hψb, -⟩ := exists_forall_abs_le_mul_abs_sub_of_abs_sub_sub_le
    (Metric.isBounded_Icc (-1 : ℝ) 1) hψ
  obtain ⟨K, -, hpert⟩ :=
    exists_forall_abs_integral_perturbation_add_overlap_snoc_sub_le.{0, 0}
  set r₀ := max |r| (max |c| (3 * b)) with hr₀
  obtain ⟨C, -, hinc⟩ := exists_forall_residualField_spin_increment_ge hfm hf hR hD
    ((abs_nonneg r).trans (le_max_left _ _) : 0 ≤ r₀) hρ
  have hN0 (i) : N i ≠ 0 := fun h => by have := hNρ i; norm_num [h] at this
  have hS (i) : Nonempty nonTeacher[N i, τ i] :=
    (inferInstance : Nonempty awayTeacher[N i, τ i, ρ]).map Subtype.val
  have hninv : Tendsto (fun i => ((N i : ℝ))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hnat : Tendsto (fun i => ((N i : ℝ) + 1)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.comp hN).atTop_add tendsto_const_nhds)
  have hq (i) (x : nonTeacher[N i, τ i] × ℤˣ) : |ψ overlap[N i, τ i, x.1.val] +
      ψ' overlap[N i, τ i, x.1.val] * (((x.2 : ℤ) : ℝ) - overlap[N i, τ i, x.1.val])| ≤ r₀ :=
    (abs_add_mul_spin_sub_overlap_le hψb _ _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have key (i) := hinc (N i) (M i) (hNρ i) ((hMN i).trans ((le_abs_self r).trans (le_max_left _ _)))
    (τ i) (z₀ i) ν tensorField[N i] tensorField[N i + 1]
    (fun w σ => perturbation[N i, s i, y i, σ, w] + N i * ψ overlap[N i, τ i, σ])
    (fun w σ => perturbation[N i + 1, s' i, y i, σ, w] +
      ((N i + 1 : ℕ) : ℝ) * ψ overlap[N i + 1, addSpin[τ i, z₀ i], σ])
    (fun σ => (integrable_perturbation (hN0 i) (hs i) (hy i) σ).add (integrable_const _))
    (fun σ => (integrable_perturbation (N i).succ_ne_zero (hs' i) (hy i) σ).add
      (integrable_const _)) _ (hq i) _ (fun h => by
        have h1 := (abs_le.1 (hpert (N i) (hN0 i) (s i) (s' i) (hs i) (hs' i) (y i) (hy i) ψ ψ' L hψ
          (τ i) (z₀ i) (nonTeacher[N i, τ i] × ℤˣ) (fun x => x.1.val) (fun x => x.2) h).1).1
        rw [neg_le_sub_iff_le_add] at h1
        simpa only [Nat.cast_add, Nat.cast_one] using h1) c
    ((le_max_left _ _).trans (le_max_right _ _)) _ (fun _ => rfl)
    (fun z σ => teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val]) (fun _ _ => rfl)
    (fun x σ a => residualField[N i, τ i, overlap[N i, τ i, σ.val], σ.val, (x a).2])
    (fun _ _ _ => rfl) _ (fun _ _ => rfl) _ rfl
  simp only [add_assoc] at key
  simp only [hB, add_assoc]
  refine ⟨_, ?_, fun i => (le_of_eq (sub_sub _ _ _).symm).trans (key i)⟩
  have h := ((((Real.continuous_sqrt.tendsto _).comp (hc.add hninv)).add hmass).const_mul C).add
    (((hss.abs.add hsN).const_mul K).add (hnat.const_mul (4 * L)))
  rw [show C * (√(0 + 0) + 0) + (K * (|0| + 0) + 4 * L * 0) = 0 by simp] at h
  exact h

/-- The laws of the overlap arrays of the restricted system have the same limit as those of the
system with all configurations, if the configurations with `ρ < |R|` have a vanishing weight. -/
private theorem exists_tendsto_overlapArray_awayTeacher {l : Filter ι}
    (hfm : Measurable (uncurry f))
    (hmass : Tendsto (fun i => ∫ z, (Measure.count.tilted fun σ : nonTeacher[N i, τ i] =>
      teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val]).real {σ | ¬ |overlap[N i, τ i, σ.val]| ≤ ρ}
        ∂teacherLaw[ν, M i, N i]) l (𝓝 0))
    {Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛo : ∀ i, (Λo i : Measure (ℕ → ℕ → ℝ)) =
      (teacherLaw[ν, M i, N i].bind fun z => Measure.infinitePi fun _ : ℕ =>
        Measure.count.tilted fun σ : nonTeacher[N i, τ i] =>
          teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val]).map
            fun σ k k' => overlap[N i, (σ k).val, (σ k').val])
    (hlimo : Tendsto Λo l (𝓝 Γ)) :
    ∃ Λr : ι → ProbabilityMeasure (ℕ → ℕ → ℝ), (∀ i, (Λr i : Measure (ℕ → ℕ → ℝ)) =
      (teacherLaw[ν, M i, N i].bind fun z => Measure.infinitePi fun _ : ℕ =>
        Measure.count.tilted fun σ : awayTeacher[N i, τ i, ρ] =>
          teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val.val]).map
            fun σ k k' => overlap[N i, (σ k).val.val, (σ k').val.val]) ∧ Tendsto Λr l (𝓝 Γ) := by
  have hH (i) (σ : nonTeacher[N i, τ i]) :=
    measurable_perturbedTeacherEnergy hfm (N i) (M i) (τ i) ψ (s i) (y i) σ.val
  have hr (i) : (range (Subtype.val : awayTeacher[N i, τ i, ρ] → nonTeacher[N i, τ i]))ᶜ =
      {σ | ¬ |overlap[N i, τ i, σ.val]| ≤ ρ} := by
    rw [Subtype.range_coe_subtype]; rfl
  exact exists_tendsto_map_pairArray_count_tilted_comp (P := fun i => teacherLaw[ν, M i, N i])
    (H := fun i z (σ : nonTeacher[N i, τ i]) => teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val])
    hH (T := fun i => awayTeacher[N i, τ i, ρ]) (e := fun i => Subtype.val)
    (fun i => Subtype.val_injective) (q := fun i σ σ' => overlap[N i, σ.val, σ'.val])
    isCompact_Icc (fun i σ σ' => overlap_mem_Icc σ.val σ'.val) (by simpa only [hr] using hmass)
    hΛo hlimo

/-- **The covariances of the derivatives and the corrections of the restricted system along an
ultrafilter.** The system has `M i + 2` patterns and the configurations with `|R| ≤ ρ`. The overlap
concentrates at `m` in the systems with `M i` and with `M i + 2` patterns, and the laws `Λo` of the
overlap arrays of the systems with `M i` patterns converge to a Ghirlanda–Guerra law `Γ`. -/
private theorem exists_covariance_limit_awayTeacher (hN : Tendsto N U atTop) (hN0 : ∀ i, N i ≠ 0)
    (hMN : ∀ i, ((M i + 2 : ℕ) : ℝ) / N i ≤ r) {α : ℝ}
    (hα : Tendsto (fun i => ((M i + 2 : ℕ) : ℝ) / N i) U (𝓝 α)) (hρ : ρ < 1)
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ)) (hR : ∀ θ x, R < ‖x‖ → f θ x = 0)
    (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D) (hm : |m| < ρ)
    (hconc : Tendsto (fun i => ∫ z, ∫ σ : nonTeacher[N i, τ i], (overlap[N i, τ i, σ.val] - m) ^ 2
      ∂(Measure.count.tilted fun σ : nonTeacher[N i, τ i] =>
        teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val]) ∂teacherLaw[ν, M i, N i]) U (𝓝 0))
    {Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛo : ∀ i, (Λo i : Measure (ℕ → ℕ → ℝ)) =
      (teacherLaw[ν, M i, N i].bind fun z => Measure.infinitePi fun _ : ℕ =>
        Measure.count.tilted fun σ : nonTeacher[N i, τ i] =>
          teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val]).map
            fun σ k k' => overlap[N i, (σ k).val, (σ k').val])
    (hlimo : Tendsto Λo U (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ))) :
    ∃ (Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)) (Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ))
      (a : ℝ → ℝ) (c : ℝ),
      (∀ i, (Λ i : Measure (ℕ → ℕ → ℝ × ℝ)) = teacherLaw[ν, M i + 2, N i].bind fun z =>
        (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : awayTeacher[N i, τ i, ρ] =>
          teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val.val]).map fun σ k k' =>
            (overlap[N i, (σ k).val.val, (σ k').val.val],
              derivField[N i, f, τ i, z.1, (σ k).val.val] ⬝ᵥ
                derivField[N i, f, τ i, z.1, (σ k').val.val] / (N i * (1 - m ^ 2)))) ∧
      Tendsto Λ U (𝓝 Λ') ∧
      (Λ' : Measure (ℕ → ℕ → ℝ × ℝ)).map (fun X k k' => (X k k').1) = Γ ∧
      Monotone a ∧ 0 ≤ a 0 ∧
      c = ∫ R, R 0 1 * a (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ)) - a 1 +
          m ^ 2 * (a 1 - ∫ R, a (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ))) ∧
      (∀ᵐ X ∂(Λ' : Measure (ℕ → ℕ → ℝ × ℝ)), ∀ k,
        (∀ k', k ≠ k' → (X k k').2 = a (X k k').1) ∧ (X k k).2 = a 1) ∧
      Tendsto (fun i => ∫ z, ∫ σ : awayTeacher[N i, τ i, ρ],
        (residualCorrection[N i, f, τ i, Prod.fst z, σ.val.val] - c) ^ 2
          ∂(Measure.count.tilted fun σ : awayTeacher[N i, τ i, ρ] =>
            teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val.val]) ∂teacherLaw[ν, M i + 2, N i]) U
              (𝓝 0) := by
  obtain ⟨K, D₁, D₂, hK, hD₁, -, hD₂⟩ :=
    exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  obtain ⟨hmass, hcr⟩ := tendsto_mass_and_concentration_awayTeacher (y := y) hfm hm hconc
  have hd (θ) : Differentiable ℝ (f θ) := (hf θ).differentiable (by norm_num)
  have hd' (θ) : ContDiff ℝ 2 (deriv (f θ)) := ((contDiff_succ_iff_deriv (n := 2)).1 (hf θ)).2.2
  have hxf (θ x) : |x * deriv (f θ) x| ≤ |R| * D₁ :=
    norm_smul_deriv_le_of_forall_lt_norm (hR θ) (hD₁ θ) x
  obtain ⟨Λr, hΛr, hlimr⟩ := exists_tendsto_overlapArray_awayTeacher (y := y) hfm hmass hΛo hlimo
  obtain ⟨Λ, Λ', a, c, hΛ, hlim, hΛΓ, ha, hab, hc, haΛ, hcorr⟩ :=
    exists_restored_covariance_of_teacher (ν := ν) (Q := fun i => tensorField[N i])
      (S := fun i => awayTeacher[N i, τ i, ρ]) (spin := fun i σ => σ.val.val)
      (H := fun i w σ => perturbation[N i, s i, y i, σ.val.val, w] +
        N i * ψ overlap[N i, τ i, σ.val.val]) hN hN0
      (fun i σ => (sq_lt_one_iff_abs_lt_one _).2 σ.val.property)
      ((sq_lt_one_iff_abs_lt_one _).2 (hm.trans hρ)) hMN hα
      (fun i σ => (measurable_perturbation (s i) (y i) σ.val.val).add_const _) hfm
      (fun θ x => (hd θ x).hasDerivAt)
      (fun θ x => ((hd' θ).differentiable (by norm_num) x).hasDerivAt)
      (fun θ => (hd' θ).continuous_deriv (by norm_num)) hK hD₁ (D₂ := D₂ + |R| * D₁)
      (fun θ x => by
        have h := (abs_add_le _ _).trans (add_le_add (hD₂ θ x) (hxf θ x))
        rwa [sub_add_cancel] at h) hxf hcr hΛr hlimr hΓ
  exact ⟨Λ, Λ', a, c, hΛ, hlim, hΛΓ, ha, (hab 0).1, hc, haΛ, hcorr⟩

/-- **The free energy of the separate new spin converges to `log 2 + S + ψ m`**, where `S` is the
conjugate of the field functional at the magnetization `m` and at the quantile path of `Γ`. The
hypotheses are the conclusions of `exists_covariance_limit_awayTeacher` and of
`tendsto_teacher_new_spin_averages`. -/
private theorem exists_tendsto_new_spin_increment_awayTeacher {l : Filter ι} [l.NeBot]
    (hN : Tendsto N l atTop) (hN0 : ∀ i, N i ≠ 0) (hMN : ∀ i, (M i : ℝ) / N i ≤ r) (hρ : ρ < 1)
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ)) (hR : ∀ θ x, R < ‖x‖ → f θ x = 0)
    (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (hψ : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc (-1 : ℝ) 1,
      |ψ x' - ψ x - ψ' x * (x' - x)| ≤ L * (x' - x) ^ 2)
    (hs : ∀ i, 0 ≤ s i) (hy : ∀ i q, |y i q| ≤ 2) (hm : |m| < ρ)
    (hconc : Tendsto (fun i => ∫ z, ∫ σ : awayTeacher[N i, τ i, ρ],
      (overlap[N i, τ i, σ.val.val] - m) ^ 2 ∂(Measure.count.tilted
        fun σ : awayTeacher[N i, τ i, ρ] => teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val.val])
          ∂teacherLaw[ν, M i, N i]) l (𝓝 0))
    {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)} {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)}
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ × ℝ)) = teacherLaw[ν, M i, N i].bind fun z =>
      (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : awayTeacher[N i, τ i, ρ] =>
        teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val.val]).map fun σ k k' =>
          (overlap[N i, (σ k).val.val, (σ k').val.val],
            derivField[N i, f, τ i, z.1, (σ k).val.val] ⬝ᵥ
              derivField[N i, f, τ i, z.1, (σ k').val.val] / (N i * (1 - m ^ 2))))
    (hlim : Tendsto Λ l (𝓝 Λ')) {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hΛΓ : (Λ' : Measure (ℕ → ℕ → ℝ × ℝ)).map (fun X k k' => (X k k').1) = Γ) {a : ℝ → ℝ}
    (ha : Monotone a) (ha0 : 0 ≤ a 0)
    (haΛ : ∀ᵐ X ∂(Λ' : Measure (ℕ → ℕ → ℝ × ℝ)), ∀ k,
      (∀ k', k ≠ k' → (X k k').2 = a (X k k').1) ∧ (X k k).2 = a 1)
    (hc : c = ∫ R, R 0 1 * a (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ)) - a 1 +
      m ^ 2 * (a 1 - ∫ R, a (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ))))
    {B : ∀ i, (Fin (M i) → Θ × (Fin (N i) → ℝ)) × ((q : ℕ) → (Fin (q + 1) → Fin (N i)) → ℝ) →
      (Fin (M i) → ℝ) → awayTeacher[N i, τ i, ρ] × ℤˣ → ℝ}
    (hB : ∀ i z t x, B i z t x =
      newSpinEnergy[N i, f, τ i, ψ, ψ', c, Prod.fst z, t, x.1.val.val, x.2])
    (hmean : Tendsto (fun i => ∫ z, ∫ t, ∫ x, ((x.2 : ℤ) : ℝ)
      ∂(Measure.count.tilted fun x : awayTeacher[N i, τ i, ρ] × ℤˣ =>
        teacherEnergy[N i, f, τ i, ψ, s i, y i, z, x.1.val.val] + B i z t x)
      ∂(Measure.pi fun _ : Fin (M i) => gaussianReal 0 1) ∂teacherLaw[ν, M i, N i]) l (𝓝 m))
    (hexch : ∀ D E : ℝ →ᵇ ℝ, (∀ x ∈ Icc (-1 : ℝ) 1, E x = D x * x) →
      Tendsto (fun i => ∫ z, ∫ t, ∫ σ : Fin 2 → awayTeacher[N i, τ i, ρ] × ℤˣ,
          D overlap[N i, (σ 0).1.val.val, (σ 1).1.val.val] *
            ((((σ 0).2 : ℤ) : ℝ) * (((σ 1).2 : ℤ) : ℝ))
          ∂(Measure.pi fun _ => Measure.count.tilted fun x : awayTeacher[N i, τ i, ρ] × ℤˣ =>
            teacherEnergy[N i, f, τ i, ψ, s i, y i, z, x.1.val.val] + B i z t x)
          ∂(Measure.pi fun _ : Fin (M i) => gaussianReal 0 1) ∂teacherLaw[ν, M i, N i] -
        ∫ z, ∫ t, ∫ σ : Fin 2 → awayTeacher[N i, τ i, ρ] × ℤˣ,
          E overlap[N i, (σ 0).1.val.val, (σ 1).1.val.val]
          ∂(Measure.pi fun _ => Measure.count.tilted fun x : awayTeacher[N i, τ i, ρ] × ℤˣ =>
            teacherEnergy[N i, f, τ i, ψ, s i, y i, z, x.1.val.val] + B i z t x)
          ∂(Measure.pi fun _ : Fin (M i) => gaussianReal 0 1) ∂teacherLaw[ν, M i, N i]) l (𝓝 0))
    {p : ℝ → ℝ} (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    ∃ S : ℝ, stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) p =
        (S : EReal) ∧ Tendsto (fun i =>
      ∫ z, ∫ t, Real.log (∑ x : awayTeacher[N i, τ i, ρ] × ℤˣ,
          Real.exp (teacherEnergy[N i, f, τ i, ψ, s i, y i, z, x.1.val.val] + B i z t x))
            ∂(Measure.pi fun _ : Fin (M i) => gaussianReal 0 1) ∂teacherLaw[ν, M i, N i] -
        ∫ z, Real.log (∑ σ : awayTeacher[N i, τ i, ρ],
          Real.exp teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val.val])
            ∂teacherLaw[ν, M i, N i]) l (𝓝 (Real.log 2 + S + ψ m)) := by
  obtain ⟨K, D₁, -, hK, hD₁, -⟩ :=
    exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  obtain ⟨b, hψb, hψL⟩ := exists_forall_abs_le_mul_abs_sub_of_abs_sub_sub_le
    (Metric.isBounded_Icc (-1 : ℝ) 1) hψ
  have hNi (i) : (0 : ℝ) < N i := by have := hN0 i; positivity
  have hr (i) : (M i : ℝ) * D₁ ^ 2 ≤ max b (r * D₁ ^ 2) * N i :=
    calc _ ≤ r * N i * D₁ ^ 2 :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ (hNi i)).1 (hMN i)) (sq_nonneg _)
      _ ≤ _ := (mul_right_comm _ _ _).trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (hNi i).le)
  have hym (i) (σ : awayTeacher[N i, τ i, ρ]) :
      Measurable fun z : (Fin (M i) → Θ × (Fin (N i) → ℝ)) ×
        ((q : ℕ) → (Fin (q + 1) → Fin (N i)) → ℝ) => derivField[N i, f, τ i, z.1, σ.val.val] :=
    have h := measurable_derivField hfm (fun θ => (hf θ).differentiable (by norm_num)) (N i) (M i)
      (τ i) σ.val.val
    h.comp measurable_fst
  have hHm (i) (σ : awayTeacher[N i, τ i, ρ]) :=
    measurable_perturbedTeacherEnergy hfm (N i) (M i) (τ i) ψ (s i) (y i) σ.val.val
  have hHi (i) (σ : awayTeacher[N i, τ i, ρ]) :=
    integrable_residualEnergy_add hfm hK ν (M i) (τ i) σ.val.val
      ((integrable_perturbation (hN0 i) (hs i) (hy i) σ.val.val).add
        (integrable_const (N i * ψ overlap[N i, τ i, σ.val.val])))
  refine exists_tendsto_stepPathConjugate_eq_of_teacher_spin
    (n := fun i => (N i : ℝ)) (tendsto_natCast_atTop_atTop.comp hN) hNi
    (μ := fun i => teacherLaw[ν, M i, N i]) (K := fun i => Fin (M i))
    (S := fun i => awayTeacher[N i, τ i, ρ])
    (R := fun i σ σ' => overlap[N i, σ.val.val, σ'.val.val])
    (H := fun i z σ => teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val.val])
    (r := max b (r * D₁ ^ 2)) hρ hm.le
    (u := fun i (σ : awayTeacher[N i, τ i, ρ]) => overlap[N i, τ i, σ.val.val])
    (fun i σ => σ.property) (y := fun i z σ => derivField[N i, f, τ i, z.1, σ.val.val])
    hym (fun i z σ => (derivField_dotProduct_self_le hD₁ (N i) (τ i) σ.val.val z.1).trans (hr i))
    hHm hHi
    hconc hΛ hlim hΓ hΛΓ ha ha0 haΛ hc (ψ := ψ) (ψ' := ψ') (fun x hx => ?_) hB hmean hexch hp
  have h1 : x ∈ Icc (-1 : ℝ) 1 := abs_le.1 (hx.trans hρ.le)
  have h2 : m ∈ Icc (-1 : ℝ) 1 := abs_le.1 (hm.trans hρ).le
  exact ⟨⟨(hψb x h1).1.trans (le_max_left _ _), (hψb x h1).2.trans (le_max_left _ _)⟩,
    (hψL m h2 x h1).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)),
    (hψL m h2 x h1).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))⟩

/-- The limit along an ultrafilter, if the bounds hold for all indices. -/
private theorem exists_tendsto_and_forall_le_teacher_increment (hN : Tendsto N U atTop)
    (hNρ : ∀ i, 2 ≤ (1 - ρ) * N i) (hMN : ∀ i, ((M i + 2 : ℕ) : ℝ) / N i ≤ r) {α : ℝ}
    (hα : Tendsto (fun i => ((M i + 2 : ℕ) : ℝ) / N i) U (𝓝 α)) (hρ : ρ < 1)
    (hτ : ∀ i, ∀ π : Equiv.Perm (Fin (N i + 1)), addSpin[τ i, z₀ i] ∘ π = addSpin[τ i, z₀ i])
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (hψ : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc (-1 : ℝ) 1,
      |ψ x' - ψ x - ψ' x * (x' - x)| ≤ L * (x' - x) ^ 2)
    (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, 0 ≤ s' i)
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) U (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) U (𝓝 0)) (hy : ∀ i q, |y i q| ≤ 2)
    (hm : |m| < ρ)
    (hconc : Tendsto (fun i => ∫ z, ∫ σ : nonTeacher[N i, τ i], (overlap[N i, τ i, σ.val] - m) ^ 2
      ∂(Measure.count.tilted fun σ : nonTeacher[N i, τ i] =>
        teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val]) ∂teacherLaw[ν, M i, N i]) U (𝓝 0))
    (hconc₂ : Tendsto (fun i => ∫ z, ∫ σ : nonTeacher[N i, τ i], (overlap[N i, τ i, σ.val] - m) ^ 2
      ∂(Measure.count.tilted fun σ : nonTeacher[N i, τ i] =>
        teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val]) ∂teacherLaw[ν, M i + 2, N i]) U (𝓝 0))
    (hconc' : Tendsto (fun i => ∫ z, ∫ σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]],
      (overlap[N i, τ i, fun j => σ.val j.castSucc] - m) ^ 2
        ∂(Measure.count.tilted fun σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]] =>
          teacherEnergy[N i + 1, f, addSpin[τ i, z₀ i], ψ, s' i, y i, z, σ.val])
            ∂teacherLaw[ν, M i + 2, N i + 1]) U (𝓝 0))
    {Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛo : ∀ i, (Λo i : Measure (ℕ → ℕ → ℝ)) =
      (teacherLaw[ν, M i, N i].bind fun z => Measure.infinitePi fun _ : ℕ =>
        Measure.count.tilted fun σ : nonTeacher[N i, τ i] =>
          teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val]).map
            fun σ k k' => overlap[N i, (σ k).val, (σ k').val])
    (hlimo : Tendsto Λo U (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    {p : ℝ → ℝ} (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    ∃ S : ℝ, stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) p =
        (S : EReal) ∧ ∃ a : ι → ℝ, Tendsto a U (𝓝 (Real.log 2 + S + ψ m)) ∧
      ∀ i, a i ≤ teacherMeanLogZ[ν, M i + 2, N i + 1, f, addSpin[τ i, z₀ i], ψ, s' i, y i] -
        teacherMeanLogZ[ν, M i + 2, N i, f, τ i, ψ, s i, y i] := by
  have hN0 (i) : N i ≠ 0 := fun h => by have := hNρ i; norm_num [h] at this
  obtain ⟨hmass, hcr⟩ := tendsto_mass_and_concentration_awayTeacher (y := y) hfm hm hconc₂
  obtain ⟨Λ, Λ', a, c, hΛ, hlim, hΛΓ, ha, ha0, hc, haΛ, hcorr⟩ :=
    exists_covariance_limit_awayTeacher hN hN0 hMN hα hρ hfm hf hR hD hm hconc hΛo hlimo hΓ
  obtain ⟨B, hB⟩ : ∃ B : ∀ i, (Fin (M i + 2) → Θ × (Fin (N i) → ℝ)) ×
      ((q : ℕ) → (Fin (q + 1) → Fin (N i)) → ℝ) → (Fin (M i + 2) → ℝ) →
        awayTeacher[N i, τ i, ρ] × ℤˣ → ℝ, ∀ i z t x, B i z t x =
          newSpinEnergy[N i, f, τ i, ψ, ψ', c, Prod.fst z, t, x.1.val.val, x.2] :=
    ⟨_, fun _ _ _ _ => rfl⟩
  obtain ⟨δ, hδ, hle⟩ := exists_tendsto_zero_and_forall_sub_le_teacher_increment (z₀ := z₀) hN hNρ
    hMN hρ hfm hf hR hD hψ hs hs' hss hsN hy hcorr hmass hB
  obtain ⟨hmean, hexch⟩ := tendsto_teacher_new_spin_averages hN hNρ hMN hρ hτ hfm hf hR hD hψ hs hs'
    hss hsN hy hm hcorr hconc' hB
  obtain ⟨S, hS, hlimS⟩ := exists_tendsto_new_spin_increment_awayTeacher hN hN0 hMN hρ hfm hf hR hD
    hψ hs hy hm hcr hΛ hlim hΓ hΛΓ ha ha0 haΛ hc hB hmean hexch hp
  exact ⟨S, hS, _, by simpa only [sub_zero] using hlimS.sub hδ, hle⟩

/-- The overlap concentrates at the same number if finitely many patterns are added. -/
private theorem tendsto_overlap_teacher_patterns_add {l : Filter ι} (hfm : Measurable (uncurry f))
    {K : ℝ} (hK : ∀ θ x, |f θ x| ≤ K) (hS : ∀ i, Nonempty nonTeacher[N i, τ i]) (k : ℕ)
    (hconc : Tendsto (fun i => ∫ z, ∫ σ : nonTeacher[N i, τ i], (overlap[N i, τ i, σ.val] - m) ^ 2
      ∂(Measure.count.tilted fun σ : nonTeacher[N i, τ i] =>
        teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val]) ∂teacherLaw[ν, M i, N i]) l (𝓝 0)) :
    Tendsto (fun i => ∫ z, ∫ σ : nonTeacher[N i, τ i], (overlap[N i, τ i, σ.val] - m) ^ 2
      ∂(Measure.count.tilted fun σ : nonTeacher[N i, τ i] =>
        teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val]) ∂teacherLaw[ν, M i + k, N i]) l
          (𝓝 0) := by
  have hprob (i) (E : nonTeacher[N i, τ i] → ℝ) : IsProbabilityMeasure (Measure.count.tilted E) :=
    isProbabilityMeasure_tilted .of_finite
  have hlim := hconc.const_mul (Real.exp (2 * Fintype.card Unit * (k * K)))
  rw [mul_zero] at hlim
  refine squeeze_zero (fun i => integral_nonneg fun z => integral_nonneg fun σ => sq_nonneg _)
    (fun i => ?_) hlim
  have h := integral_integral_pi_patterns_add_le (κ := typedPatternLaw[ν, N i])
    (θ := Prod.fst) (g := teacherField[N i, τ i, Subtype.val]) (Q := tensorField[N i])
    (H := fun w (σ : nonTeacher[N i, τ i]) => perturbation[N i, s i, y i, σ.val, w] +
      N i * ψ overlap[N i, τ i, σ.val]) hfm measurable_fst (fun σ => by fun_prop)
    (fun σ => (measurable_perturbation (s i) (y i) σ.val).add_const _) hK (M i) k (J := Unit)
    (F := fun σ => (overlap[N i, τ i, (σ ()).val] - m) ^ 2) fun σ => sq_nonneg _
  have e (E : nonTeacher[N i, τ i] → ℝ) := integral_pi_eval (Measure.count.tilted E) ()
    (fun σ : nonTeacher[N i, τ i] => (overlap[N i, τ i, σ.val] - m) ^ 2)
      StronglyMeasurable.of_discrete.aestronglyMeasurable
  simp only [e] at h
  exact h

/-- If `|m| < ρ` and the overlap with the teacher of all `N + 1` spins concentrates at `m`, then so
does the overlap of the first `N` spins. -/
private theorem tendsto_overlap_castSucc_teacher {l : Filter ι} (hN : Tendsto N l atTop)
    (hfm : Measurable (uncurry f))
    (hS : ∀ i, Nonempty nonTeacher[N i + 1, addSpin[τ i, z₀ i]])
    (hconc : Tendsto (fun i => ∫ z, ∫ σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]],
      (overlap[N i + 1, addSpin[τ i, z₀ i], σ.val] - m) ^ 2
        ∂(Measure.count.tilted fun σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]] =>
          teacherEnergy[N i + 1, f, addSpin[τ i, z₀ i], ψ, s' i, y i, z, σ.val])
            ∂teacherLaw[ν, M i, N i + 1]) l (𝓝 0)) :
    Tendsto (fun i => ∫ z, ∫ σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]],
      (overlap[N i, τ i, fun j => σ.val j.castSucc] - m) ^ 2
        ∂(Measure.count.tilted fun σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]] =>
          teacherEnergy[N i + 1, f, addSpin[τ i, z₀ i], ψ, s' i, y i, z, σ.val])
            ∂teacherLaw[ν, M i, N i + 1]) l (𝓝 0) := by
  have hprob (i) (E : nonTeacher[N i + 1, addSpin[τ i, z₀ i]] → ℝ) :
      IsProbabilityMeasure (Measure.count.tilted E) := isProbabilityMeasure_tilted .of_finite
  have hδ : Tendsto (fun i => 2 * ((N i : ℝ) + 1)⁻¹) l (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.comp hN).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ))))).const_mul 2
  exact Measure.tendsto_integral_integral_sq_sub_of_abs_sub_le
    (P := fun i => teacherLaw[ν, M i, N i + 1])
    (fun i => measurable_count_tilted (fun z (σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]]) =>
      teacherEnergy[N i + 1, f, addSpin[τ i, z₀ i], ψ, s' i, y i, z, σ.val]) fun σ =>
        measurable_perturbedTeacherEnergy hfm (N i + 1) (M i) _ ψ (s' i) (y i) σ.val)
    (D := fun i σ => overlap[N i, τ i, fun j => σ.val j.castSucc])
    (D' := fun i σ => overlap[N i + 1, addSpin[τ i, z₀ i], σ.val])
    (fun i => measurable_of_countable _) (fun i => measurable_of_countable _) (K := 1)
    (fun i σ => abs_inv_mul_units_dotProduct_le_one (by simp) _ _)
    (fun i σ => abs_inv_mul_units_dotProduct_le_one (by simp) _ _) hδ (fun i σ => by
      have h := abs_overlap_sub_overlap_addSpin_le (τ i) (fun j => σ.val j.castSucc) (z₀ i)
        (σ.val (Fin.last _))
      rwa [show addSpin[fun j => σ.val j.castSucc, σ.val (Fin.last _)] = σ.val from
        Fin.snoc_init_self σ.val] at h) hconc

/-- **One more spin in the perceptron with a teacher.** Let the number `N i` of spins tend to
infinity and let `M i / N i → α`. The teachers `(τ i, z₀ i)` of the systems with `N i + 1` spins are
invariant under the permutations of the sites, so they are constant. The energy of a configuration
is the sum over the patterns of `f` of the residual fields, a perturbation of the size `s i` or
`s' i`, and `N ψ(R)` for the overlap `R` with the teacher; the configurations `±τ` are excluded.
The functions `f θ` are of class `C³`, vanish outside a common ball and have a common bound for the
third derivative, and `ψ` has a first-order expansion with a quadratic error on `[-1, 1]`. Assume:

* the overlap with the teacher concentrates at a number `m` with `|m| < 1`, in the system with
  `N i` spins and `M i` patterns and in the system with `N i + 1` spins and `M i + 2` patterns;
* the laws `Λo i` of the overlap arrays of the first system converge to a law `Γ` with the
  Ghirlanda–Guerra identities.

Then the conjugate of the field functional at the magnetization `m` and at the quantile path `p` of
`Γ` is a real number `S`, and one more spin in the system with `M i + 2` patterns increases the mean
of `log ∑ exp` asymptotically by at least `log 2 + S + ψ m`. -/
theorem exists_stepPathConjugate_eq_and_forall_eventually_le_teacher_increment {l : Filter ι}
    [l.NeBot] {α : ℝ} (hN : Tendsto N l atTop)
    (hα : Tendsto (fun i => (M i : ℝ) / N i) l (𝓝 α))
    (hτ : ∀ i, ∀ π : Equiv.Perm (Fin (N i + 1)), addSpin[τ i, z₀ i] ∘ π = addSpin[τ i, z₀ i])
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (hψ : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc (-1 : ℝ) 1,
      |ψ x' - ψ x - ψ' x * (x' - x)| ≤ L * (x' - x) ^ 2)
    (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, 0 ≤ s' i)
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) l (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0)) (hy : ∀ i q, |y i q| ≤ 2)
    (hm : |m| < 1)
    (hconc : Tendsto (fun i => ∫ z, ∫ σ : nonTeacher[N i, τ i], (overlap[N i, τ i, σ.val] - m) ^ 2
      ∂(Measure.count.tilted fun σ : nonTeacher[N i, τ i] =>
        teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val]) ∂teacherLaw[ν, M i, N i]) l (𝓝 0))
    (hconc' : Tendsto (fun i => ∫ z, ∫ σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]],
      (overlap[N i + 1, addSpin[τ i, z₀ i], σ.val] - m) ^ 2
        ∂(Measure.count.tilted fun σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]] =>
          teacherEnergy[N i + 1, f, addSpin[τ i, z₀ i], ψ, s' i, y i, z, σ.val])
            ∂teacherLaw[ν, M i + 2, N i + 1]) l (𝓝 0))
    {Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛo : ∀ i, (Λo i : Measure (ℕ → ℕ → ℝ)) =
      (teacherLaw[ν, M i, N i].bind fun z => Measure.infinitePi fun _ : ℕ =>
        Measure.count.tilted fun σ : nonTeacher[N i, τ i] =>
          teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val]).map
            fun σ k k' => overlap[N i, (σ k).val, (σ k').val])
    (hlimo : Tendsto Λo l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    {p : ℝ → ℝ} (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    ∃ S : ℝ, stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) p =
        (S : EReal) ∧ ∀ ε > 0, ∀ᶠ i in l, Real.log 2 + S + ψ m - ε ≤
      teacherMeanLogZ[ν, M i + 2, N i + 1, f, addSpin[τ i, z₀ i], ψ, s' i, y i] -
        teacherMeanLogZ[ν, M i + 2, N i, f, τ i, ψ, s i, y i] := by
  obtain ⟨K, -, -, hK, -⟩ := exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  obtain ⟨ρ, hmρ, hρ⟩ := exists_between (max_lt hm one_half_lt_one)
  obtain ⟨hmρ, hρ2⟩ := max_lt_iff.1 hmρ
  have hNr : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have hα₂ : Tendsto (fun i => ((M i + 2 : ℕ) : ℝ) / N i) l (𝓝 α) := by
    simpa [add_mul, div_eq_mul_inv] using hα.add ((tendsto_inv_atTop_zero.comp hNr).const_mul 2)
  -- it suffices to consider ultrafilters, and the indices with a large number of spins
  have key (U : Ultrafilter ι) (hU : (U : Filter ι) ≤ l) : ∃ S : ℝ,
      stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) p = (S : EReal) ∧
        ∀ ε > 0, ∀ᶠ i in (U : Filter ι), Real.log 2 + S + ψ m - ε ≤
          teacherMeanLogZ[ν, M i + 2, N i + 1, f, addSpin[τ i, z₀ i], ψ, s' i, y i] -
            teacherMeanLogZ[ν, M i + 2, N i, f, τ i, ψ, s i, y i] := by
    let J := {i | 2 ≤ (1 - ρ) * N i ∧ ((M i + 2 : ℕ) : ℝ) / N i ≤ α + 1}
    have hJ : range ((↑) : J → ι) ∈ U := by
      rw [Subtype.range_coe]
      exact hU (((hNr.const_mul_atTop (sub_pos.2 hρ)).eventually_ge_atTop 2).and
        (hα₂.eventually_le_const (lt_add_one α)))
    let V : Ultrafilter J := U.comap Subtype.val_injective hJ
    have hV : Filter.map ((↑) : J → ι) V = U := by
      rw [Ultrafilter.coe_comap]; exact map_comap_of_mem hJ
    have hV' : Tendsto ((↑) : J → ι) V l := hV.le.trans hU
    have hNJ (i : J) : N i ≠ 0 := fun h => by have := i.property.1; norm_num [h] at this
    have hne (i : J) := nonempty_awayTeacher (i.property.1.trans
      (mul_le_mul_of_nonneg_right (by linarith) (N i).cast_nonneg)) hρ (τ i)
    obtain ⟨S, hS, a, ha, hle⟩ := exists_tendsto_and_forall_le_teacher_increment (U := V)
      (N := fun i : J => N i) (M := fun i : J => M i) (τ := fun i : J => τ i)
      (z₀ := fun i : J => z₀ i) (s := fun i : J => s i) (s' := fun i : J => s' i)
      (y := fun i : J => y i) (Λo := fun i : J => Λo i) (hN.comp hV') (fun i => i.property.1)
      (fun i => i.property.2) (hα₂.comp hV') hρ (fun i => hτ i) hfm hf hR hD hψ (fun i => hs i)
      (fun i => hs' i) (hss.comp hV') (hsN.comp hV') (fun i => hy i) hmρ (hconc.comp hV')
      (tendsto_overlap_teacher_patterns_add hfm hK (fun i => (hne i).map Subtype.val) 2
        (hconc.comp hV'))
      (tendsto_overlap_castSucc_teacher (hN.comp hV') hfm (fun i =>
        nonempty_nonTeacher_addSpin (hNJ i) ((hne i).map Subtype.val) (z₀ i)) (hconc'.comp hV'))
      (fun i => hΛo i) (hlimo.comp hV') hΓ hp
    refine ⟨S, hS, fun ε hε => hV ▸ eventually_map.2 ?_⟩
    exact (ha.eventually_const_le (sub_lt_self _ hε)).mono fun i hi => hi.trans (hle i)
  obtain ⟨S, hS, -⟩ := key (Ultrafilter.of l) (Ultrafilter.of_le l)
  refine ⟨S, hS, fun ε hε => mem_iff_ultrafilter.2 fun U hU => ?_⟩
  obtain ⟨S', hS', h⟩ := key U hU
  obtain rfl : S = S' := EReal.coe_injective (hS.symm.trans hS')
  exact h ε hε

end

end SpinGlasses
