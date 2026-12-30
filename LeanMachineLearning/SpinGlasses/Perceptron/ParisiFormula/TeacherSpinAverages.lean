/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherExchangeability
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherSpinLowerBound
import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticTaylor
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RestrictedReplicaLimit
import LeanMachineLearning.ForMathlib.Probability.ReplicaArrayLimit
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Probability.IdentDistribProd
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.SpinExchangeability

/-!
# The averages of a new spin in the perceptron with a teacher

Consider the perceptron with a teacher whose additional energy is the perturbation plus `N ψ(R)`,
where `R` is the overlap with the teacher. One more spin acts like an independent spin `ε` with the
energy `ψ(R) + ψ'(R) (ε - R) + B`, where `B` is a linear Gaussian energy with a correction term.
This file compares the averages of replicas in the two systems when the number of spins tends to
infinity. The spins of the larger system are exchangeable. So the mean of `ε` converges to the
typical overlap `m` with the teacher, and in the averages of two replicas the product `ε₁ ε₂` can be
replaced by the overlap of the two replicas.

## Main results

* `SpinGlasses.identDistrib_teacherEnergy_comp_perm`: the symmetry of the law of the energy.
* `SpinGlasses.tendsto_integral_teacher_replicas_snoc_sub`: the averages of an observable of
  finitely many replicas in the two systems.
* `SpinGlasses.tendsto_teacher_new_spin_averages`: the mean of the new spin and the product of the
  new spins of two replicas. These are the hypotheses on the new spin in
  `SpinGlasses.exists_tendsto_stepPathConjugate_eq_of_teacher_spin`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 7, treats the case without
  a teacher. The version with a teacher is not in that paper.
* D. Fu and Y. Sohn, *Parisi formula for Ising and Spherical Perceptrons*, 2026, Theorem 1.6,
  has a formula with a teacher for spherical weights at zero temperature.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped BoundedContinuousFunction Matrix

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} {ν : Measure Θ} [IsProbabilityMeasure ν]

/-- The law of `M` typed patterns and of the independent Gaussian variables of the perturbation. -/
scoped notation "teacherLaw[" ν ", " M ", " N "]" =>
  Measure.prod (Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) tensorField[N]

/-- The energy of the configuration `σ` in the perceptron with the teacher `τ`: the energy of the
residual fields of the patterns `z.1`, the perturbation `z.2` of the size `s`, and `N ψ(R)` for the
overlap `R` with the teacher. -/
scoped notation "teacherEnergy[" N ", " f ", " τ ", " ψ ", " s ", " y ", " z ", " σ "]" =>
  residualEnergy[N, f, τ, Prod.fst z, σ] +
    (perturbation[N, (s : ℝ), (y : ℕ → ℝ), σ, Prod.snd z] + ((N : ℕ) : ℝ) * ψ overlap[N, τ, σ])

/-- **The law of the energy with a teacher is invariant under the permutations of the sites that
preserve the teacher.** The energy consists of the energy of the patterns, the perturbation and any
function of the overlap with the teacher. -/
theorem identDistrib_teacherEnergy_comp_perm (hf : Measurable (uncurry f)) (N M : ℕ)
    (ψ : ℝ → ℝ) (s : ℝ) (y : ℕ → ℝ) {τ : Fin N → ℤˣ} {π : Equiv.Perm (Fin N)} (hτ : τ ∘ π = τ) :
    IdentDistrib (fun z (σ : Fin N → ℤˣ) => teacherEnergy[N, f, τ, ψ, s, y, z, σ ∘ π])
      (fun z σ => teacherEnergy[N, f, τ, ψ, s, y, z, σ]) teacherLaw[ν, M, N]
        teacherLaw[ν, M, N] := by
  have h := (identDistrib_residualEnergy_comp_perm (M := M) hf ν hτ).add_prod
    ((identDistrib_perturbation_comp_perm s y π).comp (u := fun (h : (Fin N → ℤˣ) → ℝ) σ =>
      h σ + N * ψ overlap[N, τ, σ]) (by fun_prop))
  simp only [overlap_comp_perm hτ] at h ⊢
  exact h

/-- The symmetry of `identDistrib_teacherEnergy_comp_perm` for the energy on the set of the
configurations that are not `±` the teacher. -/
theorem identDistrib_nonTeacher_energy_comp_perm (hf : Measurable (uncurry f)) (N M : ℕ)
    (ψ : ℝ → ℝ) (s : ℝ) (y : ℕ → ℝ) {τ : Fin N → ℤˣ} {π : Equiv.Perm (Fin N)} (hτ : τ ∘ π = τ) :
    IdentDistrib (fun z (σ : nonTeacher[N, τ]) => teacherEnergy[N, f, τ, ψ, s, y, z, σ.val ∘ π])
      (fun z σ => teacherEnergy[N, f, τ, ψ, s, y, z, σ.val]) teacherLaw[ν, M, N]
        teacherLaw[ν, M, N] :=
  (identDistrib_teacherEnergy_comp_perm hf N M ψ s y hτ).comp
    (u := fun (h : (Fin N → ℤˣ) → ℝ) (σ : nonTeacher[N, τ]) => h σ.val) (by fun_prop)

omit [IsProbabilityMeasure ν] in
/-- The energy of a configuration in the perceptron with a teacher is measurable. -/
theorem measurable_perturbedTeacherEnergy (hf : Measurable (uncurry f)) (N M : ℕ) (τ : Fin N → ℤˣ)
    (ψ : ℝ → ℝ) (s : ℝ) (y : ℕ → ℝ) (σ : Fin N → ℤˣ) :
    Measurable fun z : (Fin M → Θ × (Fin N → ℝ)) × ((q : ℕ) → (Fin (q + 1) → Fin N) → ℝ) =>
      teacherEnergy[N, f, τ, ψ, s, y, z, σ] :=
  .add (Finset.measurable_fun_sum _ fun a _ => hf.comp (g := uncurry f) (by fun_prop :
    Measurable fun z : (Fin M → Θ × (Fin N → ℝ)) × ((q : ℕ) → (Fin (q + 1) → Fin N) → ℝ) =>
      ((z.1 a).1, residualField[N, τ, overlap[N, τ, σ], σ, (z.1 a).2])))
    (((measurable_perturbation s y σ).comp measurable_snd).add_const _)

/-- The energy `ψ(R) + ψ'(R) (ε - R)` of a new spin `ε` is at most `3 b` in absolute value, if `ψ`
and `ψ'` are at most `b` on `[-1, 1]`. -/
theorem abs_add_mul_spin_sub_overlap_le {ψ ψ' : ℝ → ℝ} {b : ℝ}
    (hψ : ∀ x ∈ Icc (-1 : ℝ) 1, |ψ x| ≤ b ∧ |ψ' x| ≤ b) {N : ℕ} (τ σ : Fin N → ℤˣ) (ε : ℤˣ) :
    |ψ overlap[N, τ, σ] + ψ' overlap[N, τ, σ] * (((ε : ℤ) : ℝ) - overlap[N, τ, σ])| ≤ 3 * b := by
  obtain ⟨h1, h2⟩ := hψ _ (overlap_mem_Icc τ σ)
  have h3 : |((ε : ℤ) : ℝ) - overlap[N, τ, σ]| ≤ 1 + 1 := (abs_sub _ _).trans
    (add_le_add (Int.abs_units_cast_le_one _) (abs_inv_mul_units_dotProduct_le_one (by simp) _ _))
  calc _ ≤ b + b * (1 + 1) := (abs_add_le _ _).trans (add_le_add h1 (by
        exact abs_mul_le_mul_of_abs_le h2 h3))
    _ = 3 * b := by ring

/-- The derivatives of the energies of the patterns `x` at the residual fields of `σ`. -/
scoped notation "derivField[" N ", " f ", " τ ", " x ", " σ "]" =>
  fun a => deriv (f (Prod.fst (x a))) residualField[N, τ, overlap[N, τ, σ], σ, Prod.snd (x a)]

/-- The correction term of the configuration `σ`: the mean over the patterns of
`f'' g - g f' g` at the residual field `g`. -/
scoped notation "residualCorrection[" N ", " f ", " τ ", " x ", " σ "]" =>
  ((N : ℕ) : ℝ)⁻¹ * ∑ a, (deriv (deriv (f (Prod.fst (x a))))
      residualField[N, τ, overlap[N, τ, σ], σ, Prod.snd (x a)] -
    residualField[N, τ, overlap[N, τ, σ], σ, Prod.snd (x a)] *
      deriv (f (Prod.fst (x a))) residualField[N, τ, overlap[N, τ, σ], σ, Prod.snd (x a)])

/-- The energy of a new spin `ε` at the configuration `σ`, for the Gaussian vector `t`: the change
of `N ψ(R)` to the first order, the Gaussian linear energy with the coefficients `f' g`, and the
term of the second order with the constant `c` in place of the correction. -/
scoped notation "newSpinEnergy[" N ", " f ", " τ ", " ψ ", " ψ' ", " c ", " x ", " t ", " σ
    ", " ε "]" =>
  ψ overlap[N, τ, σ] + ψ' overlap[N, τ, σ] * (((ε : ℤˣ) : ℤ) - overlap[N, τ, σ]) +
    ((((ε : ℤˣ) : ℤ) - overlap[N, τ, σ]) / (√(((N : ℕ) : ℝ) + 1) * √(1 - overlap[N, τ, σ] ^ 2)) *
        (derivField[N, f, τ, x, σ] ⬝ᵥ t) +
      ((N : ℕ) : ℝ) * ((1 - (((ε : ℤˣ) : ℤ) : ℝ) * overlap[N, τ, σ]) /
        (√(((N : ℕ) : ℝ) + 1) * √(1 - overlap[N, τ, σ] ^ 2))) ^ 2 * c / 2)

omit [IsProbabilityMeasure ν] in
/-- The vector of the derivatives of the energies of the patterns is measurable. -/
theorem measurable_derivField (hfm : Measurable (uncurry f)) (hf : ∀ θ, Differentiable ℝ (f θ))
    (N M : ℕ) (τ σ : Fin N → ℤˣ) :
    Measurable fun x : Fin M → Θ × (Fin N → ℝ) => derivField[N, f, τ, x, σ] :=
  measurable_pi_iff.2 fun a => (stronglyMeasurable_uncurry_of_hasDerivAt hfm.stronglyMeasurable
    fun θ x => (hf θ x).hasDerivAt).measurable.comp (g := uncurry fun θ => deriv (f θ))
      (by fun_prop : Measurable fun x : Fin M → Θ × (Fin N → ℝ) =>
        ((x a).1, residualField[N, τ, overlap[N, τ, σ], σ, (x a).2]))

omit [MeasurableSpace Θ] in
/-- The squared norm of the vector of the derivatives is at most the number of patterns times
`D₁ ^ 2`, if the derivatives are at most `D₁`. -/
theorem derivField_dotProduct_self_le {D₁ : ℝ} (hD₁ : ∀ θ x, |deriv (f θ) x| ≤ D₁) (N : ℕ) {M : ℕ}
    (τ σ : Fin N → ℤˣ) (x : Fin M → Θ × (Fin N → ℝ)) :
    derivField[N, f, τ, x, σ] ⬝ᵥ derivField[N, f, τ, x, σ] ≤ M * D₁ ^ 2 := by
  refine (Finset.sum_le_sum fun a _ => ?_).trans_eq
    ((Finset.sum_const (D₁ ^ 2)).trans (by rw [Finset.card_fin, nsmul_eq_mul]))
  rw [← sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hD₁ _ _) 2

/-- The product of two spins is at most `1` in absolute value. -/
private theorem abs_cast_units_mul_le_one (e e' : ℤˣ) :
    |((e : ℤ) : ℝ) * ((e' : ℤ) : ℝ)| ≤ 1 := by
  simpa only [Units.val_mul, Int.cast_mul] using Int.abs_units_cast_le_one (R := ℝ) (e * e')

/-- A spin multiplied twice by the same spin does not change. -/
private theorem cast_units_self_mul_mul (e z : ℤˣ) :
    ((z : ℤ) : ℝ) * (((e * z : ℤˣ) : ℤ) : ℝ) = ((e : ℤ) : ℝ) :=
  (mul_comm _ _).trans (cast_units_mul_mul_self e z)

/-- Two spins have the product `e e'` if both are multiplied by the same spin. -/
private theorem cast_units_mul_mul_mul_self (e e' z : ℤˣ) :
    (((e * z : ℤˣ) : ℤ) : ℝ) * (((e' * z : ℤˣ) : ℤ) : ℝ) = ((e : ℤ) : ℝ) * ((e' : ℤ) : ℝ) := by
  rcases Int.units_eq_one_or z with rfl | rfl <;> simp

/-- If some configurations of `N` spins are not `±` the teacher, then the same holds for the teacher
with one more spin. -/
theorem nonempty_nonTeacher_addSpin {N : ℕ} (hN : N ≠ 0) {τ : Fin N → ℤˣ}
    (h : Nonempty nonTeacher[N, τ]) (z₀ : ℤˣ) : Nonempty nonTeacher[N + 1, addSpin[τ, z₀]] :=
  h.map fun σ => ⟨addSpin[σ.val, 1 * z₀], abs_overlap_snoc_lt_one hN _ _ _ σ.property⟩

section Averages

variable {ι : Type*} {l : Filter ι} {N M : ι → ℕ} {τ : ∀ i, Fin (N i) → ℤˣ} {z₀ : ι → ℤˣ}
  {R D r ρ : ℝ} [∀ i, Nonempty awayTeacher[N i, τ i, ρ]] {ψ ψ' : ℝ → ℝ} {L : ℝ}
  {s s' : ι → ℝ} {y : ι → ℕ → ℝ} {m c : ℝ}

/-- In the system with one more spin, the mean Gibbs weight of the configurations whose first `N i`
spins have an overlap larger than `ρ` with the teacher tends to zero. -/
private theorem tendsto_mass_first_spins_teacher (hfm : Measurable (uncurry f))
    (hN0 : ∀ i, N i ≠ 0) (hm : |m| < ρ)
    (hconc : Tendsto (fun i => ∫ z, ∫ σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]],
      (overlap[N i, τ i, fun j => σ.val j.castSucc] - m) ^ 2
        ∂(Measure.count.tilted fun σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]] =>
          teacherEnergy[N i + 1, f, addSpin[τ i, z₀ i], ψ, s' i, y i, z, σ.val])
            ∂teacherLaw[ν, M i, N i + 1]) l (𝓝 0)) :
    Tendsto (fun i => ∫ z, (Measure.count.tilted
      fun σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]] =>
        teacherEnergy[N i + 1, f, addSpin[τ i, z₀ i], ψ, s' i, y i, z, σ.val]).real
          {σ | ¬ |overlap[N i, τ i, fun j => σ.val j.castSucc]| ≤ ρ}
            ∂teacherLaw[ν, M i, N i + 1]) l (𝓝 0) := by
  have hne (i) := nonempty_nonTeacher_addSpin (hN0 i)
    ((inferInstance : Nonempty awayTeacher[N i, τ i, ρ]).map Subtype.val) (z₀ i)
  have hH (i) (σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]]) :=
    measurable_perturbedTeacherEnergy hfm (N i + 1) (M i) addSpin[τ i, z₀ i] ψ (s' i) (y i) σ.val
  exact tendsto_integral_real_count_tilted_not_abs_le
    (P := fun i => teacherLaw[ν, M i, N i + 1]) hH
    (D := fun i (σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]]) =>
      overlap[N i, τ i, fun j => σ.val j.castSucc])
    (K := 1) (fun i σ => abs_inv_mul_units_dotProduct_le_one (by simp) _ _) hm hconc

/-- **The averages in the system with one more spin and a teacher.** Let `N i → ∞`, with at most
`r N i` patterns. The additional energies of the systems with `N i` and `N i + 1` spins are the
perturbations of the sizes `s i` and `s' i`, with `s' i ^ 2 - s i ^ 2 → 0` and
`s i ^ 2 / (N i + 1) → 0`, plus the number of spins times `ψ(R)`. The function `ψ` has a
first-order expansion with a uniform quadratic error on `[-1, 1]`. Assume:

* `hc`: in the system with `N i` spins and `|R| ≤ ρ`, the correction term converges to the constant
  `c` in mean square;
* `hconc`: in the system with `N i + 1` spins, the overlap of the first `N i` spins with the teacher
  converges to `m` in mean square, where `|m| < ρ < 1`.

Then the averages of a bounded observable of finitely many replicas of the system with `N i + 1`
spins have the same limit as the averages for the configurations `(σ, ε z₀)` with the energy
`H σ + B (σ, ε)`, where `B` is the energy of the new spin `ε`. -/
theorem tendsto_integral_teacher_replicas_snoc_sub (hN : Tendsto N l atTop)
    (hNρ : ∀ i, 2 ≤ (1 - ρ) * N i) (hMN : ∀ i, (M i : ℝ) / N i ≤ r) (hρ : ρ < 1)
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (hψ : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc (-1 : ℝ) 1,
      |ψ x' - ψ x - ψ' x * (x' - x)| ≤ L * (x' - x) ^ 2)
    (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, 0 ≤ s' i)
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) l (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0)) (hy : ∀ i q, |y i q| ≤ 2)
    (hm : |m| < ρ)
    (hc : Tendsto (fun i => ∫ z, ∫ σ : awayTeacher[N i, τ i, ρ],
      (residualCorrection[N i, f, τ i, Prod.fst z, σ.val.val] - c) ^ 2
        ∂(Measure.count.tilted fun σ : awayTeacher[N i, τ i, ρ] =>
          teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val.val]) ∂teacherLaw[ν, M i, N i]) l (𝓝 0))
    (hconc : Tendsto (fun i => ∫ z, ∫ σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]],
      (overlap[N i, τ i, fun j => σ.val j.castSucc] - m) ^ 2
        ∂(Measure.count.tilted fun σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]] =>
          teacherEnergy[N i + 1, f, addSpin[τ i, z₀ i], ψ, s' i, y i, z, σ.val])
            ∂teacherLaw[ν, M i, N i + 1]) l (𝓝 0))
    {B : ∀ i, (Fin (M i) → Θ × (Fin (N i) → ℝ)) × ((q : ℕ) → (Fin (q + 1) → Fin (N i)) → ℝ) →
      (Fin (M i) → ℝ) → awayTeacher[N i, τ i, ρ] × ℤˣ → ℝ}
    (hB : ∀ i z t x, B i z t x =
      newSpinEnergy[N i, f, τ i, ψ, ψ', c, Prod.fst z, t, x.1.val.val, x.2])
    (J : Type*) [Fintype J] {F : ∀ i, (J → Fin (N i + 1) → ℤˣ) → ℝ} {A : ℝ}
    (hF : ∀ i σ, |F i σ| ≤ A) :
    Tendsto (fun i => ∫ z, ∫ σ : J → nonTeacher[N i + 1, addSpin[τ i, z₀ i]],
          F i (fun k => (σ k).val) ∂(Measure.pi fun _ => Measure.count.tilted
            fun σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]] =>
              teacherEnergy[N i + 1, f, addSpin[τ i, z₀ i], ψ, s' i, y i, z, σ.val])
          ∂teacherLaw[ν, M i, N i + 1] -
        ∫ z, ∫ t, ∫ σ : J → awayTeacher[N i, τ i, ρ] × ℤˣ,
          F i (fun k => addSpin[(σ k).1.val.val, (σ k).2 * z₀ i]) ∂(Measure.pi fun _ =>
            Measure.count.tilted fun x : awayTeacher[N i, τ i, ρ] × ℤˣ =>
              teacherEnergy[N i, f, τ i, ψ, s i, y i, z, x.1.val.val] + B i z t x)
          ∂(Measure.pi fun _ : Fin (M i) => gaussianReal 0 1) ∂teacherLaw[ν, M i, N i])
      l (𝓝 0) := by
  obtain ⟨b, hψb, -⟩ := exists_forall_abs_le_mul_abs_sub_of_abs_sub_sub_le
    (Metric.isBounded_Icc (-1 : ℝ) 1) hψ
  obtain ⟨K, -, hpert⟩ := exists_forall_abs_integral_perturbation_add_overlap_snoc_sub_le
  set r₀ := max r (max |c| (3 * b)) with hr₀
  obtain ⟨C, -, hrep⟩ :=
    exists_forall_abs_integral_residualField_replicas_sub_le hfm hf hR hD r₀ hρ
  have hN0 (i) : N i ≠ 0 := fun h => by have := hNρ i; norm_num [h] at this
  have hnat : Tendsto (fun i => ((N i : ℝ) + 1)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.comp hN).atTop_add tendsto_const_nhds)
  have hninv : Tendsto (fun i => ((N i : ℝ))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hmass := tendsto_mass_first_spins_teacher hfm hN0 hm hconc
  have hq (i) (x : awayTeacher[N i, τ i, ρ] × ℤˣ) : |ψ overlap[N i, τ i, x.1.val.val] +
      ψ' overlap[N i, τ i, x.1.val.val] *
        (((x.2 : ℤ) : ℝ) - overlap[N i, τ i, x.1.val.val])| ≤ r₀ := by
    exact (abs_add_mul_spin_sub_overlap_le hψb _ _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have key (i) := hrep (N i) (M i) (hNρ i) ((hMN i).trans (le_max_left _ _)) (τ i) (z₀ i) ν
    tensorField[N i] tensorField[N i + 1]
    (fun w σ => perturbation[N i, s i, y i, σ, w] + N i * ψ overlap[N i, τ i, σ])
    (fun w σ => perturbation[N i + 1, s' i, y i, σ, w] +
      ((N i + 1 : ℕ) : ℝ) * ψ overlap[N i + 1, addSpin[τ i, z₀ i], σ])
    (fun σ => (integrable_perturbation (hN0 i) (hs i) (hy i) σ).add (integrable_const _))
    (fun σ => (integrable_perturbation (N i).succ_ne_zero (hs' i) (hy i) σ).add
      (integrable_const _)) _ (hq i) J (F i) A (hF i) _ (fun h => by
        have h1 := (hpert (N i) (hN0 i) (s i) (s' i) (hs i) (hs' i) (y i) (hy i) ψ ψ' L hψ (τ i)
          (z₀ i) (awayTeacher[N i, τ i, ρ] × ℤˣ) (fun x => x.1.val.val) (fun x => x.2) h).2 J
          (fun σ => F i fun k => addSpin[(σ k).1.val.val, (σ k).2 * z₀ i]) A fun σ => hF i _
        rw [abs_sub_comm] at h1
        simpa only [Nat.cast_add, Nat.cast_one] using h1) c
    ((le_max_left _ _).trans (le_max_right _ _)) _ (fun _ => rfl)
    (fun z σ => teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val.val]) (fun _ _ => rfl)
    (fun z σ => teacherEnergy[N i + 1, f, addSpin[τ i, z₀ i], ψ, s' i, y i, z, σ.val])
    (fun _ _ => rfl)
    (fun x σ a => residualField[N i, τ i, overlap[N i, τ i, σ.val.val], σ.val.val, (x a).2])
    (fun _ _ _ => rfl) _ (fun _ _ => rfl) _ rfl
  simp only [add_assoc] at key
  simp only [hB, add_assoc]
  refine squeeze_zero_norm (fun i => (Real.norm_eq_abs _).trans_le (key i)) ?_
  have hη : Tendsto (fun i => Real.exp (2 * Fintype.card J * (4 * L / ((N i : ℝ) + 1))) - 1) l
      (𝓝 0) := by
    have h := (((hnat.const_mul (4 * L)).const_mul (2 * Fintype.card J : ℝ)).rexp).sub_const 1
    simpa only [mul_zero, Real.exp_zero, sub_self, ← div_eq_mul_inv] using h
  have hd := (((hc.add hninv).sqrt).const_mul C).const_mul 4
  have h := ((((hmass.const_mul (Fintype.card J : ℝ)).const_mul (2 * A)).add
    ((((hss.abs.add hsN).const_mul K).const_mul
      (Fintype.card J * (2 * Fintype.card J + 1) * A : ℝ)).add (hη.const_mul (2 * A)))).add
        ((hd.const_mul (Fintype.card J : ℝ)).const_mul A))
  simpa only [abs_zero, add_zero, mul_zero, Real.sqrt_zero, add_assoc] using h

/-- **The mean of the new spin and the product of the new spins of two replicas.** The hypotheses
are those of `tendsto_integral_teacher_replicas_snoc_sub`, and all permutations of the `N i + 1`
sites preserve the teacher, that is, its spins are equal. Give the pair `(σ, ε)` the energy
`H σ + B (σ, ε)`, where `B` is the energy of the new spin `ε`. Then the mean of `ε` converges to
`m`. For two replicas, the difference of the means of `D(R₁₂) ε₁ ε₂` and of `E(R₁₂)` tends to `0`,
where `R₁₂` is their overlap and `D`, `E` are bounded continuous functions with `E x = D x * x` on
`[-1, 1]`. -/
theorem tendsto_teacher_new_spin_averages (hN : Tendsto N l atTop)
    (hNρ : ∀ i, 2 ≤ (1 - ρ) * N i) (hMN : ∀ i, (M i : ℝ) / N i ≤ r) (hρ : ρ < 1)
    (hτ : ∀ i, ∀ π : Equiv.Perm (Fin (N i + 1)), addSpin[τ i, z₀ i] ∘ π = addSpin[τ i, z₀ i])
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (hψ : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc (-1 : ℝ) 1,
      |ψ x' - ψ x - ψ' x * (x' - x)| ≤ L * (x' - x) ^ 2)
    (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, 0 ≤ s' i)
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) l (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0)) (hy : ∀ i q, |y i q| ≤ 2)
    (hm : |m| < ρ)
    (hc : Tendsto (fun i => ∫ z, ∫ σ : awayTeacher[N i, τ i, ρ],
      (residualCorrection[N i, f, τ i, Prod.fst z, σ.val.val] - c) ^ 2
        ∂(Measure.count.tilted fun σ : awayTeacher[N i, τ i, ρ] =>
          teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val.val]) ∂teacherLaw[ν, M i, N i]) l (𝓝 0))
    (hconc : Tendsto (fun i => ∫ z, ∫ σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]],
      (overlap[N i, τ i, fun j => σ.val j.castSucc] - m) ^ 2
        ∂(Measure.count.tilted fun σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]] =>
          teacherEnergy[N i + 1, f, addSpin[τ i, z₀ i], ψ, s' i, y i, z, σ.val])
            ∂teacherLaw[ν, M i, N i + 1]) l (𝓝 0))
    {B : ∀ i, (Fin (M i) → Θ × (Fin (N i) → ℝ)) × ((q : ℕ) → (Fin (q + 1) → Fin (N i)) → ℝ) →
      (Fin (M i) → ℝ) → awayTeacher[N i, τ i, ρ] × ℤˣ → ℝ}
    (hB : ∀ i z t x, B i z t x =
      newSpinEnergy[N i, f, τ i, ψ, ψ', c, Prod.fst z, t, x.1.val.val, x.2]) :
    Tendsto (fun i => ∫ z, ∫ t, ∫ x, ((x.2 : ℤ) : ℝ)
        ∂(Measure.count.tilted fun x : awayTeacher[N i, τ i, ρ] × ℤˣ =>
          teacherEnergy[N i, f, τ i, ψ, s i, y i, z, x.1.val.val] + B i z t x)
        ∂(Measure.pi fun _ : Fin (M i) => gaussianReal 0 1) ∂teacherLaw[ν, M i, N i]) l (𝓝 m) ∧
      ∀ D E : ℝ →ᵇ ℝ, (∀ x ∈ Icc (-1 : ℝ) 1, E x = D x * x) →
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
            ∂(Measure.pi fun _ : Fin (M i) => gaussianReal 0 1) ∂teacherLaw[ν, M i, N i])
          l (𝓝 0) := by
  have hN0 (i) : N i ≠ 0 := fun h => by have := hNρ i; norm_num [h] at this
  have hrep (J : Type) [Fintype J] {F : ∀ i, (J → Fin (N i + 1) → ℤˣ) → ℝ} {A : ℝ}
      (hF : ∀ i σ, |F i σ| ≤ A) := tendsto_integral_teacher_replicas_snoc_sub hN hNρ hMN hρ hfm hf
    hR hD hψ hs hs' hss hsN hy hm hc hconc hB J hF
  have hne (i) := nonempty_nonTeacher_addSpin (hN0 i)
    ((inferInstance : Nonempty awayTeacher[N i, τ i, ρ]).map Subtype.val) (z₀ i)
  have hprob (i) (E : nonTeacher[N i + 1, addSpin[τ i, z₀ i]] → ℝ) :
      IsProbabilityMeasure (Measure.count.tilted E) := isProbabilityMeasure_tilted .of_finite
  have hp (i) (π : Equiv.Perm (Fin (N i + 1))) (σ : Fin (N i + 1) → ℤˣ) :
      |overlap[N i + 1, addSpin[τ i, z₀ i], σ ∘ π]| < 1 ↔
        |overlap[N i + 1, addSpin[τ i, z₀ i], σ]| < 1 := by rw [overlap_comp_perm (hτ i π)]
  have hinv (i) (π : Equiv.Perm (Fin (N i + 1))) := identDistrib_nonTeacher_energy_comp_perm
    (ν := ν) hfm (N i + 1) (M i) ψ (s' i) (y i) (hτ i π)
  refine ⟨?_, fun D E hDE => ?_⟩
  · have h1 := tendsto_integral_last_spin_teacher_sub (P := fun i => teacherLaw[ν, M i, N i + 1])
      (H := fun i z (σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]]) =>
        teacherEnergy[N i + 1, f, addSpin[τ i, z₀ i], ψ, s' i, y i, z, σ.val]) hN hτ hp hinv
    have h2 := hrep Unit (F := fun i σ => ((z₀ i : ℤ) : ℝ) * ((σ () (Fin.last (N i)) : ℤ) : ℝ))
      (A := 1) (fun i σ => abs_cast_units_mul_le_one _ _)
    have h3 := Measure.tendsto_integral_integral_of_tendsto_integral_sq_sub
      (fun i => measurable_count_tilted _ fun σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]] =>
        measurable_perturbedTeacherEnergy hfm (N i + 1) (M i) _ ψ (s' i) (y i) σ.val)
      (fun i => measurable_of_countable _) (K := 1)
      (fun i σ => abs_inv_mul_units_dotProduct_le_one (by simp) _ _) hconc
    have e1 (i) (E : nonTeacher[N i + 1, addSpin[τ i, z₀ i]] → ℝ) := integral_pi_eval
      (Measure.count.tilted E) () (fun σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]] =>
        ((z₀ i : ℤ) : ℝ) * ((σ.val (Fin.last (N i)) : ℤ) : ℝ))
          StronglyMeasurable.of_discrete.aestronglyMeasurable
    have e2 (i) (E : awayTeacher[N i, τ i, ρ] × ℤˣ → ℝ) := integral_pi_eval
      (Measure.count.tilted E) () (fun x : awayTeacher[N i, τ i, ρ] × ℤˣ => ((x.2 : ℤ) : ℝ))
          StronglyMeasurable.of_discrete.aestronglyMeasurable
    simp only [e1, Fin.snoc_last, cast_units_self_mul_mul, e2] at h2
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at h1
    have h := (h1.sub h2).add h3
    simp only [sub_zero, zero_add] at h
    exact h.congr fun i => by ring
  · have h1 := tendsto_integral_last_spin_replicas_sub (P := fun i => teacherLaw[ν, M i, N i + 1])
      (H := fun i z (σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]]) =>
        teacherEnergy[N i + 1, f, addSpin[τ i, z₀ i], ψ, s' i, y i, z, σ.val]) hN hτ hp hinv D E hDE
    have h2 := hrep (Fin 2) (F := fun i σ => D overlap[N i, fun j : Fin (N i) => σ 0 j.castSucc,
      fun j : Fin (N i) => σ 1 j.castSucc] * (((σ 0 (Fin.last (N i)) : ℤ) : ℝ) *
        ((σ 1 (Fin.last (N i)) : ℤ) : ℝ))) (A := ‖D‖) fun i σ => (abs_mul _ _).trans_le
      ((mul_le_of_le_one_right (abs_nonneg _) (abs_cast_units_mul_le_one _ _)).trans
        (D.norm_coe_le_norm _))
    have h3 := hrep (Fin 2) (F := fun i σ => E overlap[N i, fun j : Fin (N i) => σ 0 j.castSucc,
      fun j : Fin (N i) => σ 1 j.castSucc]) fun i σ => E.norm_coe_le_norm _
    simp only [Fin.snoc_last, Fin.snoc_castSucc, cast_units_mul_mul_mul_self] at h2 h3
    have h := (h1.sub h2).add h3
    simp only [sub_zero, add_zero] at h
    exact h.congr fun i => by ring

end Averages

end SpinGlasses
