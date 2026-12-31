/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherFreshPattern
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherSpinIncrementLimit
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ParameterSelection
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SplitIndependentEnergyTerms
import LeanMachineLearning.ForMathlib.Probability.ReplicaArrayLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherFreeEnergyIncrement
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticTaylor
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.RotationIncrement
import LeanMachineLearning.ForMathlib.Topology.Metrizable.PiCountable
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedFreeEnergy
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedIndependentTerms

/-!
# The increments for one more spin and one more pattern with a teacher

Consider the Ising perceptron with a teacher, with `N` spins, `M` patterns and the additional energy
`N ψ(R)`, where `R` is the overlap with the teacher. Let `M / N → α`. The lower bound for the free
energy adds the increment for one more spin and `α` times the increment for one more pattern.
Suppose that `R` concentrates at a number `m`. This file bounds the sum of the two increments from
below by the infimum, over the paths `p`, of
`log 2 + S(p) + ψ m + α ∫ V_{f θ}(max ((p - m²) / (1 - m²)) 0) dν(θ)`,
where `S(p)` is the conjugate of the field functional at the magnetization `m`.

The Gibbs measures contain the perturbation of the Ghirlanda–Guerra identities. The bound holds for
the mean over the parameters of the perturbation. For good parameters the limiting overlaps satisfy
the identities, and the set of the good parameters has asymptotically the full measure. The
increments also have a lower bound that is uniform in the parameters, so the other parameters do not
matter in the limit.

## Main results

* `SpinGlasses.exists_good_parameters_forall_ghirlandaGuerra_teacher`: the good parameters.
* `SpinGlasses.tendsto_teacherMeanLogZ_succ_pattern_sub`: the limit of the increment for one more
  pattern.
* `SpinGlasses.exists_stepPathConjugate_eq_and_forall_eventually_le_teacher_increments`: the lower
  bound for the sum of the two increments, if the laws of the overlaps converge.
* `SpinGlasses.exists_forall_neg_le_teacher_spin_increment`: the uniform lower bound for the
  increment for one more spin.
* `SpinGlasses.eventually_le_integral_teacher_increments`: the lower bound for the mean over the
  parameters of the perturbation.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 7, treats the case without
  a teacher. The version with a teacher is not in that paper.
* D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013, Sections 3.2 and 3.5.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped Matrix
namespace SpinGlasses
open scoped IsingPerturbation
variable {Θ : Type} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} {ν : Measure Θ} [IsProbabilityMeasure ν]
  {ι : Type*} {l : Filter ι} {N M : ι → ℕ} {τ : ∀ i, Fin (N i) → ℤˣ} {ψ ψ' : ℝ → ℝ}

/-- **Good parameters for the perceptron with a teacher.** Consider the perceptron with the teacher
`τ i`, `N i` spins, `M i` patterns with random types, bounded activations, the additional energy
`N ψ(R)` and a perturbation of the size `s i`, where `s i → ∞` and `M i / (s i)⁴ → 0`. There are
sets of parameters whose probability tends to `1`, such that for all parameters that are eventually
in these sets, every weak limit of the laws of the overlap arrays satisfies the Ghirlanda–Guerra
identities. The function `ψ` is arbitrary, because the energy `N ψ(R)` is not random. -/
theorem exists_good_parameters_forall_ghirlandaGuerra_teacher
    (hN : ∀ᶠ i in l, N i ≠ 0) [∀ i, Nonempty nonTeacher[N i, τ i]]
    (hfm : Measurable (uncurry f)) {K : ℝ} (hK : ∀ θ x, |f θ x| ≤ K) (ψ : ℝ → ℝ) {s : ι → ℝ}
    (hst : Tendsto s l atTop) (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0)) :
    ∃ S : ι → Set (ℕ → ℝ), (∀ i, MeasurableSet (S i)) ∧
      Tendsto (fun i => uniformParameters[ℕ].real (S i)) l (𝓝 1) ∧
      ∀ y : ι → ℕ → ℝ, (∀ᶠ i in l, y i ∈ S i) →
        ∀ {l' : Filter ι} [l'.NeBot] {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
          {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}, l' ≤ l → Tendsto Λ l' (𝓝 Γ) →
          (∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) =
            (teacherLaw[ν, M i, N i].bind fun z => Measure.infinitePi fun _ : ℕ =>
              Measure.count.tilted fun σ : nonTeacher[N i, τ i] =>
                teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val]).map
                  fun σ k k' => overlap[N i, (σ k).val, (σ k').val]) →
          IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) := by
  have hm (i) (σ : nonTeacher[N i, τ i]) : Measurable fun x : Θ × (Fin (N i) → ℝ) =>
      f x.1 residualField[N i, τ i, overlap[N i, τ i, σ.val], σ.val, x.2] :=
    hfm.comp (g := uncurry f) (by fun_prop : Measurable fun x : Θ × (Fin (N i) → ℝ) =>
      (x.1, residualField[N i, τ i, overlap[N i, τ i, σ.val], σ.val, x.2]))
  have hle (i) (σ : nonTeacher[N i, τ i]) (x : Θ × (Fin (N i) → ℝ)) : Real.exp
      |f x.1 residualField[N i, τ i, overlap[N i, τ i, σ.val], σ.val, x.2]| ≤ Real.exp K :=
    Real.exp_le_exp.2 (hK _ _)
  have hint (i) (σ : nonTeacher[N i, τ i]) : Integrable (fun x : Θ × (Fin (N i) → ℝ) => Real.exp
      |f x.1 residualField[N i, τ i, overlap[N i, τ i, σ.val], σ.val, x.2]|)
        typedPatternLaw[ν, N i] :=
    .of_bound (continuous_abs.measurable.comp (hm i σ)).exp.aestronglyMeasurable (Real.exp K)
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle i σ x)
  obtain ⟨S, hS, -, hS1, h⟩ :=
    exists_good_parameters_forall_ghirlandaGuerra_of_independent_terms (l := l)
      (κ := fun i => Fin (M i)) (μ := fun i _ => typedPatternLaw[ν, N i])
      (g := fun i _ (σ : nonTeacher[N i, τ i]) x =>
        f x.1 residualField[N i, τ i, overlap[N i, τ i, σ.val], σ.val, x.2])
      (K := fun i σ σ' => overlap[N i, σ.val, σ'.val]) (c := fun i σ p => tensor[N i, σ.val, p])
      (fun i _ σ => hm i σ) (.of_forall fun i _ σ => hint i σ) (C := fun _ _ => Real.exp K)
      (.of_forall fun i _ σ => (integral_mono (hint i σ) (integrable_const _)
        (hle i σ)).trans_eq (by simp)) (fun i σ => N i * ψ overlap[N i, τ i, σ.val]) hst
      (by simpa [mul_div_right_comm] using hMs.mul_const (Real.exp K))
      (fun i σ σ' p => tensor_dotProduct_tensor σ.val σ'.val p)
      (hN.mono fun i hi σ => inv_mul_units_dotProduct_self (by simp) (Nat.cast_ne_zero.2 hi) _)
      (G := fun i y z => Measure.count.tilted fun σ : nonTeacher[N i, τ i] =>
        teacherEnergy[N i, f, τ i, ψ, s i, y, z, σ.val])
      (fun i y z => congrArg _ (funext fun σ => by ring))
  exact ⟨S, hS, hS1, h⟩

/-- **One more pattern in the perceptron with a teacher.** If the overlap with the teacher
concentrates at `m`, and if the laws of the overlap arrays converge to a Ghirlanda–Guerra law with
the quantile path `p`, then the increment for one more pattern converges to the mean over the types
of the value of the recursion at the path `max ((p - m²) / (1 - m²)) 0`. -/
theorem tendsto_teacherMeanLogZ_succ_pattern_sub [l.IsCountablyGenerated] (hN : ∀ i, N i ≠ 0)
    [∀ i, Nonempty nonTeacher[N i, τ i]]
    (hfm : Measurable (uncurry f)) {K : ℝ} (hK : ∀ θ x, |f θ x| ≤ K) {s : ι → ℝ}
    (hs : ∀ i, 0 ≤ s i) {y : ι → ℕ → ℝ} (hy : ∀ i q, |y i q| ≤ 2) {m : ℝ} (hm : |m| < 1)
    (hconc : Tendsto (fun i => ∫ z, ∫ σ : nonTeacher[N i, τ i], (overlap[N i, τ i, σ.val] - m) ^ 2
      ∂(Measure.count.tilted fun σ : nonTeacher[N i, τ i] =>
        teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val]) ∂teacherLaw[ν, M i, N i]) l (𝓝 0))
    {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) =
      (teacherLaw[ν, M i, N i].bind fun z => Measure.infinitePi fun _ : ℕ =>
        Measure.count.tilted fun σ : nonTeacher[N i, τ i] =>
          teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val]).map
            fun σ k k' => overlap[N i, (σ k).val, (σ k').val])
    (hlim : Tendsto Λ l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    {p : ℝ → ℝ} (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    Tendsto (fun i => teacherMeanLogZ[ν, M i + 1, N i, f, τ i, ψ, s i, y i] -
        teacherMeanLogZ[ν, M i, N i, f, τ i, ψ, s i, y i]) l
      (𝓝 (∫ θ, monotonePathRecursion (f θ) 1
        (fun u => max ((p u - m ^ 2) / (1 - m ^ 2)) 0) ∂ν)) := by
  have (i) (z : (Fin (M i) → Θ × (Fin (N i) → ℝ)) ×
      (∀ q : ℕ, (Fin (q + 1) → Fin (N i)) → ℝ)) :
      IsProbabilityMeasure (Measure.count.tilted fun σ : nonTeacher[N i, τ i] =>
        teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val]) := isProbabilityMeasure_tilted .of_finite
  have hG (i : ι) := measurable_count_tilted (fun (z : (Fin (M i) → Θ × (Fin (N i) → ℝ)) ×
      (∀ q : ℕ, (Fin (q + 1) → Fin (N i)) → ℝ)) (σ : nonTeacher[N i, τ i]) =>
        teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val])
      fun σ => measurable_perturbedTeacherEnergy hfm (N i) (M i) (τ i) ψ (s i) (y i) σ.val
  have hτ (k : ℕ) := tendsto_asymptoticallyLikely_eval_of_tendsto_integral_sq_sub
    (μ := fun i => teacherLaw[ν, M i, N i]) hG (D := fun i σ => overlap[N i, τ i, σ.val])
    (fun i => measurable_of_countable _) (K := 1) (fun i σ => σ.property.le) hconc k
  have h := tendsto_integral_log_sum_exp_succ_residualField_sub (Q := fun i => tensorField[N i])
    (S := fun i => nonTeacher[N i, τ i]) (spin := fun i σ => σ.val) (M := M) (τ := τ) (u := f)
    (H := fun i w σ => perturbation[N i, s i, y i, σ.val, w] + N i * ψ overlap[N i, τ i, σ.val])
    hN ((sq_lt_one_iff_abs_lt_one _).2 hm) hfm hK
    (fun i σ => (measurable_perturbation (s i) (y i) σ.val).add_const _)
    (fun i σ => (integrable_perturbation (hN i) (hs i) (hy i) σ.val).add (integrable_const _))
    (fun i σ => (sq_lt_one_iff_abs_lt_one _).2 σ.property) hτ hΛ hlim hΓ hp
  exact h

/-- **One more spin lowers the free energy by at most a constant.** The constant does not depend on
the numbers `N` and `M ≤ r N`, on the teacher, on the parameters of the perturbation, or on the
functions `ψ`, `ψ'` with the bound `b` and the error `L` of the first-order expansion. -/
theorem exists_forall_neg_le_teacher_spin_increment {R D : ℝ}
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D) (r L b : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ ψ ψ' : ℝ → ℝ, (∀ x ∈ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc (-1 : ℝ) 1,
        |ψ x' - ψ x - ψ' x * (x' - x)| ≤ L * (x' - x) ^ 2) →
      (∀ x ∈ Icc (-1 : ℝ) 1, |ψ x| ≤ b ∧ |ψ' x| ≤ b) →
      ∀ N M : ℕ, 4 ≤ N → (M : ℝ) / N ≤ r → ∀ (τ : Fin N → ℤˣ) (z₀ : ℤˣ) [Nonempty nonTeacher[N, τ]]
        (s s' : ℝ), 0 ≤ s → 0 ≤ s' → |s' ^ 2 - s ^ 2| ≤ 1 → s ^ 2 / ((N : ℝ) + 1) ≤ 1 →
        ∀ y : ℕ → ℝ, (∀ q, |y q| ≤ 2) →
          -C ≤ teacherMeanLogZ[ν, M, N + 1, f, addSpin[τ, z₀], ψ, s', y] -
            teacherMeanLogZ[ν, M, N, f, τ, ψ, s, y] := by
  obtain ⟨K₁, hK₁, hpert⟩ :=
    exists_forall_abs_integral_perturbation_add_overlap_snoc_sub_le.{0, 0}
  obtain ⟨K, -, -, hK, -⟩ :=
    exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  obtain ⟨C, hC, h⟩ := exists_forall_teacher_spin_increment_bounds hfm hf hR hD
    (r := max |r| (3 * b)) (ρ := 1 / 2) ((abs_nonneg r).trans (le_max_left _ _)) (by norm_num)
  refine ⟨C + (K₁ * 2 + 4 * |L|), by positivity,
    fun ψ ψ' hψ hψb N M hN hMN τ z₀ _ s s' hs hs' h1 h2 y hy => ?_⟩
  have hN0 : N ≠ 0 := by omega
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hη : K₁ * (|s' ^ 2 - s ^ 2| + s ^ 2 / (N + 1)) + 4 * L / (N + 1) ≤ K₁ * 2 + 4 * |L| := by
    refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) hK₁) ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [le_abs_self L, abs_nonneg L]
  have hU (σ : Fin N → ℤˣ) := (integrable_perturbation hN0 hs hy σ).add
    (integrable_const (N * ψ overlap[N, τ, σ]))
  have hU' (σ : Fin (N + 1) → ℤˣ) := (integrable_perturbation N.succ_ne_zero hs' hy σ).add
    (integrable_const (((N + 1 : ℕ) : ℝ) * ψ overlap[N + 1, addSpin[τ, z₀], σ]))
  have h3 := (h N M (by linarith) (hMN.trans ((le_abs_self r).trans (le_max_left _ _))) τ z₀ ν
    tensorField[N] tensorField[N + 1] (fun w σ => perturbation[N, s, y, σ, w] +
      N * ψ overlap[N, τ, σ]) (fun w σ => perturbation[N + 1, s', y, σ, w] +
        ((N + 1 : ℕ) : ℝ) * ψ overlap[N + 1, addSpin[τ, z₀], σ]) hU hU' nonTeacher[N, τ]
    (fun σ => σ.val) (fun σ => σ.property) (fun x => ψ overlap[N, τ, x.1.val] +
      ψ' overlap[N, τ, x.1.val] * (((x.2 : ℤ) : ℝ) - overlap[N, τ, x.1.val]))
    (fun x => (abs_add_mul_spin_sub_overlap_le hψb _ _ _).trans (le_max_right _ _)) _
    (fun h => by
      have h4 := ((hpert N hN0 s s' hs hs' y hy ψ ψ' L hψ τ z₀ (nonTeacher[N, τ] × ℤˣ)
        (fun x => x.1.val) (fun x => x.2) h).1).trans hη
      rw [abs_sub_comm] at h4
      simpa only [Nat.cast_add, Nat.cast_one] using h4) _ rfl).1
  obtain ⟨ι, hι, hιv⟩ := exists_injective_nonTeacher_addSpin hN0 τ z₀
  have h5 := integral_log_sum_exp_comp_le_of_injective (fun σ : nonTeacher[N + 1, addSpin[τ, z₀]] =>
    integrable_residualEnergy_add hfm hK ν M addSpin[τ, z₀] σ.val (hU' σ.val)) hι
  simp only [Pi.add_apply, hιv] at h5
  exact h3.trans (sub_le_sub_right h5 _)

/-- **The sum of the increments for one more spin and one more pattern.** Under the hypotheses of
`exists_stepPathConjugate_eq_and_forall_eventually_le_teacher_increment`, the increment for one more
spin, in the system with `M i + 2` patterns, plus `α` times the increment for one more pattern, in
the system with `M i` patterns, is asymptotically at least
`log 2 + S + ψ m + α ∫ V_{f θ}(max ((p - m²) / (1 - m²)) 0) dν(θ)`. -/
theorem exists_stepPathConjugate_eq_and_forall_eventually_le_teacher_increments
    [l.IsCountablyGenerated] [l.NeBot] {z₀ : ι → ℤˣ} {R D L α m : ℝ} {s s' : ι → ℝ}
    {y : ι → ℕ → ℝ} (hN : Tendsto N l atTop) (hN0 : ∀ i, N i ≠ 0)
    [∀ i, Nonempty nonTeacher[N i, τ i]]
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
    {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) =
      (teacherLaw[ν, M i, N i].bind fun z => Measure.infinitePi fun _ : ℕ =>
        Measure.count.tilted fun σ : nonTeacher[N i, τ i] =>
          teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val]).map
            fun σ k k' => overlap[N i, (σ k).val, (σ k').val])
    (hlim : Tendsto Λ l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    {p : ℝ → ℝ} (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    ∃ S : ℝ, stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) p =
        (S : EReal) ∧ ∀ ε > 0, ∀ᶠ i in l, Real.log 2 + S + ψ m +
            α * ∫ θ, monotonePathRecursion (f θ) 1
              (fun u => max ((p u - m ^ 2) / (1 - m ^ 2)) 0) ∂ν - ε ≤
      teacherMeanLogZ[ν, M i + 2, N i + 1, f, addSpin[τ i, z₀ i], ψ, s' i, y i] -
        teacherMeanLogZ[ν, M i + 2, N i, f, τ i, ψ, s i, y i] +
      α * (teacherMeanLogZ[ν, M i + 1, N i, f, τ i, ψ, s i, y i] -
        teacherMeanLogZ[ν, M i, N i, f, τ i, ψ, s i, y i]) := by
  obtain ⟨K, -, -, hK, -⟩ := exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  obtain ⟨S, hS, h⟩ := exists_stepPathConjugate_eq_and_forall_eventually_le_teacher_increment hN hα
    hτ hfm hf hR hD hψ hs hs' hss hsN hy hm hconc hconc' hΛ hlim hΓ hp
  refine ⟨S, hS, fun ε hε => ?_⟩
  filter_upwards [h (ε / 2) (half_pos hε), ((tendsto_teacherMeanLogZ_succ_pattern_sub hN0 hfm hK hs
    hy hm hconc hΛ hlim hΓ hp).const_mul α).eventually_const_le (sub_lt_self _ (half_pos hε))]
    with i h1 h2
  linarith

/-- The mean of `log ∑ exp` is an integrable function of the parameters of the perturbation, and the
perturbation increases its mean over the parameters by at most `s²`. -/
theorem integrable_teacherMeanLogZ_and_integral_mem_Icc (hfm : Measurable (uncurry f)) {K : ℝ}
    (hK : ∀ θ x, |f θ x| ≤ K) {N : ℕ} (hN : N ≠ 0) (M : ℕ) (τ : Fin N → ℤˣ)
    [Nonempty nonTeacher[N, τ]] (ψ : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun y => teacherMeanLogZ[ν, M, N, f, τ, ψ, s, y]) uniformParameters[ℕ] ∧
      ∫ y, teacherMeanLogZ[ν, M, N, f, τ, ψ, s, y] ∂uniformParameters[ℕ] ∈
        Icc (∫ z, Real.log (∑ σ : nonTeacher[N, τ], Real.exp (residualEnergy[N, f, τ, z, σ.val] +
          N * ψ overlap[N, τ, σ.val])) ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]))
        (∫ z, Real.log (∑ σ : nonTeacher[N, τ], Real.exp (residualEnergy[N, f, τ, z, σ.val] +
          N * ψ overlap[N, τ, σ.val])) ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) +
            s ^ 2) := by
  obtain ⟨h1, h2, -⟩ := integral_integral_log_sum_exp_perturbation_mem_Icc
    (P₀ := Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])
    (c := fun (σ : nonTeacher[N, τ]) q => tensor[N, σ.val, q]) (fun σ q => by
      rw [tensor_dotProduct_tensor, inv_mul_units_dotProduct_self (by simp) (by positivity),
        one_pow])
    (((summable_nat_add_iff 1).2 summable_geometric_two).mul_left s) (fun q => by positivity)
    ae_forall_abs_le_two_uniformParameters (W := fun σ z => residualEnergy[N, f, τ, z, σ.val] +
      N * ψ overlap[N, τ, σ.val]) fun σ =>
        (integrable_residualEnergy hfm hK ν M τ σ.val).add (integrable_const _)
  simp only [add_assoc, add_comm (N * ψ _)] at h1 h2
  refine ⟨h1, h2.1, h2.2.trans (add_le_add_right ?_ _)⟩
  rw [(hasSum_sq_mul_half_pow_succ s).tsum_eq]
  linarith [sq_nonneg s]

/-- The lower bound for the sum of the increments along a sequence of systems, for good parameters
of the perturbation. The number `c` is at most the variational expression at `m`, for every path.
The bound holds for infinitely many systems, because the laws of the overlaps converge only along a
subsequence. -/
theorem exists_good_parameters_forall_frequently_le_teacher_increments {N M : ℕ → ℕ}
    {τ : ∀ j, Fin (N j) → ℤˣ} {z₀ : ℕ → ℤˣ} {R D L α m : ℝ} {s s' : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hN0 : ∀ j, N j ≠ 0) [∀ j, Nonempty nonTeacher[N j, τ j]]
    (hα : Tendsto (fun j => (M j : ℝ) / N j) atTop (𝓝 α))
    (hτ : ∀ j, ∀ π : Equiv.Perm (Fin (N j + 1)), addSpin[τ j, z₀ j] ∘ π = addSpin[τ j, z₀ j])
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (hψ : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc (-1 : ℝ) 1,
      |ψ x' - ψ x - ψ' x * (x' - x)| ≤ L * (x' - x) ^ 2)
    (hs : ∀ j, 0 ≤ s j) (hs' : ∀ j, 0 ≤ s' j) (hst : Tendsto s atTop atTop)
    (hMs : Tendsto (fun j => M j / s j ^ 4) atTop (𝓝 0))
    (hss : Tendsto (fun j => s' j ^ 2 - s j ^ 2) atTop (𝓝 0))
    (hsN : Tendsto (fun j => s j ^ 2 / ((N j : ℝ) + 1)) atTop (𝓝 0)) (hm : |m| < 1)
    {c : ℝ} (hc : ∀ p, IsMonotonePath 1 p → ((c - (Real.log 2 + ψ m +
      α * ∫ θ, monotonePathRecursion (f θ) 1
        (fun u => max ((p u - m ^ 2) / (1 - m ^ 2)) 0) ∂ν) : ℝ) : EReal) ≤
          stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) p) :
    ∃ S : ℕ → Set (ℕ → ℝ), (∀ j, MeasurableSet (S j)) ∧
      Tendsto (fun j => uniformParameters[ℕ].real (S j)) atTop (𝓝 1) ∧
      ∀ y : ℕ → ℕ → ℝ, (∀ j q, |y j q| ≤ 2) → (∀ᶠ j in atTop, y j ∈ S j) →
        Tendsto (fun j => ∫ z, ∫ σ : nonTeacher[N j, τ j], (overlap[N j, τ j, σ.val] - m) ^ 2
          ∂(Measure.count.tilted fun σ : nonTeacher[N j, τ j] =>
            teacherEnergy[N j, f, τ j, ψ, s j, y j, z, σ.val]) ∂teacherLaw[ν, M j, N j]) atTop
              (𝓝 0) →
        Tendsto (fun j => ∫ z, ∫ σ : nonTeacher[N j + 1, addSpin[τ j, z₀ j]],
          (overlap[N j + 1, addSpin[τ j, z₀ j], σ.val] - m) ^ 2
            ∂(Measure.count.tilted fun σ : nonTeacher[N j + 1, addSpin[τ j, z₀ j]] =>
              teacherEnergy[N j + 1, f, addSpin[τ j, z₀ j], ψ, s' j, y j, z, σ.val])
                ∂teacherLaw[ν, M j + 2, N j + 1]) atTop (𝓝 0) →
        ∀ ε > 0, ∃ᶠ j in atTop, c - ε ≤
          teacherMeanLogZ[ν, M j + 2, N j + 1, f, addSpin[τ j, z₀ j], ψ, s' j, y j] -
            teacherMeanLogZ[ν, M j + 2, N j, f, τ j, ψ, s j, y j] +
          α * (teacherMeanLogZ[ν, M j + 1, N j, f, τ j, ψ, s j, y j] -
            teacherMeanLogZ[ν, M j, N j, f, τ j, ψ, s j, y j]) := by
  obtain ⟨K, -, -, hK, -⟩ := exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  obtain ⟨S, hS, hS1, hgood⟩ := exists_good_parameters_forall_ghirlandaGuerra_teacher (ν := ν)
    (N := N) (M := M) (τ := τ) (l := atTop) (.of_forall hN0) hfm hK ψ hst hMs
  refine ⟨S, hS, hS1, fun y hy hyS hconc hconc' ε hε => ?_⟩
  have hG (j : ℕ) := measurable_count_tilted (fun (z : (Fin (M j) → Θ × (Fin (N j) → ℝ)) ×
      (∀ q : ℕ, (Fin (q + 1) → Fin (N j)) → ℝ)) (σ : nonTeacher[N j, τ j]) =>
      teacherEnergy[N j, f, τ j, ψ, s j, y j, z, σ.val])
      fun σ => measurable_perturbedTeacherEnergy hfm (N j) (M j) (τ j) ψ (s j) (y j) σ.val
  have (j) (z : (Fin (M j) → Θ × (Fin (N j) → ℝ)) ×
      (∀ q : ℕ, (Fin (q + 1) → Fin (N j)) → ℝ)) : IsProbabilityMeasure
        (Measure.count.tilted fun σ : nonTeacher[N j, τ j] =>
          teacherEnergy[N j, f, τ j, ψ, s j, y j, z, σ.val]) :=
    isProbabilityMeasure_tilted .of_finite
  have hval (j) : Measurable fun (σ : ℕ → nonTeacher[N j, τ j]) k => (σ k).val :=
    .of_eval fun k => measurable_subtypeVal.comp (measurable_pi_apply k)
  have hq (j) : Measurable fun (σ : ℕ → nonTeacher[N j, τ j]) k k' =>
      overlap[N j, (σ k).val, (σ k').val] :=
    (by fun_prop : Measurable fun (σ : ℕ → Fin (N j) → ℤˣ) k k' => overlap[N j, σ k, σ k']).comp
      (hval j)
  obtain ⟨Λ, φ, Γ, hΛ, hφ, hlim⟩ := Measure.exists_subseq_tendsto_map_bind_infinitePi
    (P := fun j => teacherLaw[ν, M j, N j]) hG hq
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    fun j σ k _ k' _ => overlap_mem_Icc (σ k).val (σ k').val
  have hφt := hφ.tendsto_atTop
  have hΓ := hgood y hyS (l' := map φ atTop) hφt (tendsto_map'_iff.2 hlim) hΛ
  obtain ⟨p, hp⟩ := exists_isQuantilePath hΓ
  obtain ⟨S₀, hS₀, h⟩ := exists_stepPathConjugate_eq_and_forall_eventually_le_teacher_increments
    (N := fun j => N (φ j)) (M := fun j => M (φ j)) (τ := fun j => τ (φ j))
    (z₀ := fun j => z₀ (φ j)) (s := fun j => s (φ j)) (s' := fun j => s' (φ j))
    (y := fun j => y (φ j)) (hN.comp hφt) (fun j => hN0 _) (hα.comp hφt) (fun j => hτ _) hfm hf hR
    hD hψ (fun j => hs _) (fun j => hs' _) (hss.comp hφt) (hsN.comp hφt) (fun j => hy _) hm
    (hconc.comp hφt) (hconc'.comp hφt) (fun j => hΛ (φ j)) hlim hΓ hp
  have h3 := EReal.coe_le_coe_iff.1 ((hc p hp.isMonotonePath).trans_eq hS₀)
  exact hφt.frequently ((h ε hε).mono fun j hj => by linarith).frequently

/-- One more pattern changes the mean of `log ∑ exp` by at most `sup |f|`. -/
theorem abs_teacherMeanLogZ_succ_pattern_sub_le (hfm : Measurable (uncurry f)) {K : ℝ}
    (hK : ∀ θ x, |f θ x| ≤ K) {N : ℕ} (hN : N ≠ 0) (M : ℕ) (τ : Fin N → ℤˣ)
    [Nonempty nonTeacher[N, τ]] (ψ : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) {y : ℕ → ℝ}
    (hy : ∀ q, |y q| ≤ 2) :
    |teacherMeanLogZ[ν, M + 1, N, f, τ, ψ, s, y] - teacherMeanLogZ[ν, M, N, f, τ, ψ, s, y]| ≤ K :=
  abs_integral_log_sum_exp_succ_sub_le (S := nonTeacher[N, τ]) M typedPatternLaw[ν, N]
    tensorField[N] (u := fun σ x => f x.1 residualField[N, τ, overlap[N, τ, σ.val], σ.val, x.2])
    (fun σ => hfm.comp (g := uncurry f) (by fun_prop : Measurable fun x : Θ × (Fin N → ℝ) =>
      (x.1, residualField[N, τ, overlap[N, τ, σ.val], σ.val, x.2]))) (fun _ _ => hK _ _)
    (H := fun w σ => perturbation[N, s, y, σ.val, w] + N * ψ overlap[N, τ, σ.val])
    fun σ => (integrable_perturbation hN hs hy σ.val).add (integrable_const _)

/-- **The lower bound for the mean of the increments over the parameters of the perturbation.** Let
`N i → ∞` and `M i / N i → α`. Suppose that for all parameters of the perturbation in `[-2, 2]` the
overlap with the teacher concentrates at the same number `m` with `|m| < 1`, in the systems with
`N i` and with `N i + 1` spins. This is assumed along every sequence. If the number `c` is at most
`log 2 + S(p) + ψ m + α ∫ V_{f θ}(max ((p - m²) / (1 - m²)) 0) dν(θ)` for every path `p`, then the
mean of the increment for one more spin plus `α` times the increment for one more pattern is
eventually at least `c - ε`. -/
theorem eventually_le_integral_teacher_increments [l.IsCountablyGenerated] {z₀ : ι → ℤˣ}
    {R D L α m : ℝ} {s s' : ι → ℝ} (hN : Tendsto N l atTop)
    (hα : Tendsto (fun i => (M i : ℝ) / N i) l (𝓝 α))
    (hτ : ∀ i, ∀ π : Equiv.Perm (Fin (N i + 1)), addSpin[τ i, z₀ i] ∘ π = addSpin[τ i, z₀ i])
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (hψ : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc (-1 : ℝ) 1,
      |ψ x' - ψ x - ψ' x * (x' - x)| ≤ L * (x' - x) ^ 2)
    (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, 0 ≤ s' i) (hst : Tendsto s l atTop)
    (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0))
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) l (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0)) (hm : |m| < 1)
    (hconc : ∀ n : ℕ → ι, Tendsto n atTop l → ∀ y : ℕ → ℕ → ℝ, (∀ j q, |y j q| ≤ 2) →
      Tendsto (fun j => ∫ z, ∫ σ : nonTeacher[N (n j), τ (n j)],
        (overlap[N (n j), τ (n j), σ.val] - m) ^ 2
          ∂(Measure.count.tilted fun σ : nonTeacher[N (n j), τ (n j)] =>
            teacherEnergy[N (n j), f, τ (n j), ψ, s (n j), y j, z, σ.val])
              ∂teacherLaw[ν, M (n j), N (n j)]) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ z, ∫ σ : nonTeacher[N (n j) + 1, addSpin[τ (n j), z₀ (n j)]],
        (overlap[N (n j) + 1, addSpin[τ (n j), z₀ (n j)], σ.val] - m) ^ 2
          ∂(Measure.count.tilted fun σ : nonTeacher[N (n j) + 1, addSpin[τ (n j), z₀ (n j)]] =>
            teacherEnergy[N (n j) + 1, f, addSpin[τ (n j), z₀ (n j)], ψ, s' (n j), y j, z, σ.val])
              ∂teacherLaw[ν, M (n j) + 2, N (n j) + 1]) atTop (𝓝 0))
    {c : ℝ} (hc : ∀ p, IsMonotonePath 1 p → ((c - (Real.log 2 + ψ m +
      α * ∫ θ, monotonePathRecursion (f θ) 1
        (fun u => max ((p u - m ^ 2) / (1 - m ^ 2)) 0) ∂ν) : ℝ) : EReal) ≤
          stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) p)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, c - ε ≤ ∫ y,
      (teacherMeanLogZ[ν, M i + 2, N i + 1, f, addSpin[τ i, z₀ i], ψ, s' i, y] -
        teacherMeanLogZ[ν, M i + 2, N i, f, τ i, ψ, s i, y] +
      α * (teacherMeanLogZ[ν, M i + 1, N i, f, τ i, ψ, s i, y] -
        teacherMeanLogZ[ν, M i, N i, f, τ i, ψ, s i, y])) ∂uniformParameters[ℕ] := by
  rcases l.eq_or_neBot with rfl | _
  · exact eventually_bot
  obtain ⟨K, -, -, hK, -⟩ := exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  obtain ⟨b, hψb, -⟩ := exists_forall_abs_le_mul_abs_sub_of_abs_sub_sub_le
    (Metric.isBounded_Icc (-1 : ℝ) 1) hψ
  have hα0 : 0 ≤ α := ge_of_tendsto' hα fun i => by positivity
  have hNr : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have hα₂ : Tendsto (fun i => ((M i + 2 : ℕ) : ℝ) / N i) l (𝓝 α) := by
    simpa [add_mul, div_eq_mul_inv] using hα.add ((tendsto_inv_atTop_zero.comp hNr).const_mul 2)
  obtain ⟨C, -, hC⟩ := exists_forall_neg_le_teacher_spin_increment (ν := ν) hfm hf hR hD (α + 1) L b
  have hne (i) (hi : 4 ≤ N i) : Nonempty nonTeacher[N i, τ i] :=
    nonempty_nonTeacher_of_four_le hi (τ i)
  have hne' (i) (hi : 4 ≤ N i) : Nonempty nonTeacher[N i + 1, addSpin[τ i, z₀ i]] :=
    nonempty_nonTeacher_addSpin (by omega) (hne i hi) (z₀ i)
  refine eventually_sub_le_integral_of_forall_seq (m := -C + α * -K)
    ((hN.eventually_ge_atTop 4).and ((hα₂.eventually_le_const (lt_add_one α)).and
      ((hss.abs.eventually_le_const (u := 1) (by simp)).and
        (hsN.eventually_le_const one_pos))))
    (fun i hi => ?_) (fun _ => ae_forall_abs_le_two_uniformParameters)
    (fun i hi y hy => ?_) (fun n hn hq => ?_) hε
  · have := hne i hi.1
    have := hne' i hi.1
    have h (M) := (integrable_teacherMeanLogZ_and_integral_mem_Icc (ν := ν) hfm hK (N := N i)
      (by omega) M (τ i) ψ (hs i)).1
    exact (((integrable_teacherMeanLogZ_and_integral_mem_Icc (ν := ν) hfm hK (N i).succ_ne_zero
      (M i + 2) addSpin[τ i, z₀ i] ψ (hs' i)).1.sub (h _)).add (((h _).sub (h _)).const_mul α))
  · have := hne i hi.1
    exact add_le_add (hC ψ ψ' hψ hψb _ _ hi.1 hi.2.1 _ _ _ _ (hs i) (hs' i) hi.2.2.1 hi.2.2.2 y hy)
      (mul_le_mul_of_nonneg_left (neg_le_of_abs_le (abs_teacherMeanLogZ_succ_pattern_sub_le hfm hK
        (by omega) (M i) (τ i) ψ (hs i) hy)) hα0)
  have := fun j => hne (n j) (hq j).1
  obtain ⟨S, hS, hS1, h⟩ := exists_good_parameters_forall_frequently_le_teacher_increments (ν := ν)
    (N := fun j => N (n j)) (M := fun j => M (n j)) (τ := fun j => τ (n j))
    (z₀ := fun j => z₀ (n j)) (s := fun j => s (n j)) (s' := fun j => s' (n j)) (hN.comp hn)
    (fun j => by have := (hq j).1; omega) (hα.comp hn) (fun j => hτ _) hfm hf hR hD hψ
    (fun j => hs _) (fun j => hs' _) (hst.comp hn) (hMs.comp hn) (hss.comp hn) (hsN.comp hn) hm hc
  exact ⟨S, hS, hS1, fun y hy hyS => h y hy hyS (hconc n hn y hy).1 (hconc n hn y hy).2⟩

end SpinGlasses
