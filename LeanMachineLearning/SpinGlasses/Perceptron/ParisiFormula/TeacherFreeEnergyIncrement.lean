/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherSpinLowerBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RestrictedIncrement

/-!
# The increment of the free energy for one more spin is bounded, with a teacher

One more spin changes the mean of `log ∑ exp` of the perceptron with a teacher by a bounded amount.
The lower bound holds for all configurations that are not `±` the teacher. The upper bound is proved
for sets of configurations whose overlap with the teacher is at most `ρ < 1` in absolute value.

So the free energies per spin of the systems with `N` and with `N + 1` spins have the same limits.
These limits determine the value at which the overlap with the teacher concentrates.

## Main results

* `SpinGlasses.integrable_and_abs_integral_log_sum_exp_rotation_sub_le`: the change of variables.
* `SpinGlasses.exists_forall_teacher_spin_increment_bounds`: both bounds, for any set of
  configurations.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 7, treats the case without
  a teacher. The version with a teacher is not in that paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} {f : Θ → ℝ → ℝ}

/-- The energy of the rotated residual fields plus an independent random energy is integrable. -/
private theorem integrable_add_sum_rotated_fields [MeasurableSpace Θ] (hf : Measurable (uncurry f))
    {K : ℝ} (hK : ∀ θ x, |f θ x| ≤ K) (ν : Measure Θ) [IsProbabilityMeasure ν] {N : ℕ} (M : ℕ)
    (τ σ : Fin N → ℤˣ) (θ e : ℝ) {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {u : Ω → ℝ} (hu : Integrable u Q) :
    Integrable (fun p : ((Fin M → Θ × (Fin N → ℝ)) × Ω) × (Fin M → ℝ) => u p.1.2 +
      ∑ a, f (p.1.1 a).1 (Real.cos θ * residualField[N, τ, overlap[N, τ, σ], σ, (p.1.1 a).2] +
        Real.sin θ * (e * p.2 a)))
      (((Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]).prod Q).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
  ((hu.comp_snd _).comp_fst _).add (integrable_finsetSum _ fun a _ => .of_bound
    (hf.comp (g := uncurry f) (by fun_prop :
      Measurable fun p : ((Fin M → Θ × (Fin N → ℝ)) × Ω) × (Fin M → ℝ) => ((p.1.1 a).1,
        Real.cos θ * residualField[N, τ, overlap[N, τ, σ], σ, (p.1.1 a).2] +
          Real.sin θ * (e * p.2 a)))).aestronglyMeasurable K (.of_forall fun _ => hK _ _))

/-- **The change of variables for one more spin,** for the mean of `log ∑ exp`. The energy of the
system with `N + 1` spins is replaced by the energy of the rotated fields, with an error of at most
`η` from the additional energies. The configurations are `σ x`, `x ∈ S`. -/
theorem integrable_and_abs_integral_log_sum_exp_rotation_sub_le [MeasurableSpace Θ]
    (hf : Measurable (uncurry f)) {K : ℝ} (hK : ∀ θ x, |f θ x| ≤ K) {N : ℕ} (hN : N ≠ 0) (M : ℕ)
    (τ : Fin N → ℤˣ) (z₀ : ℤˣ) (ν : Measure Θ) [IsProbabilityMeasure ν]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {Q' : Measure Ω'} [IsProbabilityMeasure Q'] {S : Type*} [Fintype S] [Nonempty S]
    {σ : S → Fin N → ℤˣ} (hσ : ∀ x, |overlap[N, τ, σ x]| < 1) {U : Ω → S × ℤˣ → ℝ}
    {U' : Ω' → S × ℤˣ → ℝ} (hU : ∀ x, Integrable (fun z => U z x) Q)
    (hU' : ∀ x, Integrable (fun z => U' z x) Q') {η : ℝ}
    (hη : ∀ h : S × ℤˣ → ℝ, |∫ z, Real.log (∑ x, Real.exp (U z x + h x)) ∂Q -
      ∫ z, Real.log (∑ x, Real.exp (U' z x + h x)) ∂Q'| ≤ η)
    {w : S × ℤˣ → ℝ} (hw : ∀ x, w x = (1 - ((x.2 : ℤ) : ℝ) * overlap[N, τ, σ x.1]) /
      (√(N + 1) * √(1 - overlap[N, τ, σ x.1] ^ 2)))
    {E : (Fin M → Θ × (Fin N → ℝ)) × Ω → (Fin M → ℝ) → S × ℤˣ → ℝ}
    (hE : ∀ z t x, E z t x = U z.2 x + ∑ a, f (z.1 a).1 (Real.cos (Real.arctan (w x)) *
      residualField[N, τ, overlap[N, τ, σ x.1], σ x.1, (z.1 a).2] +
        Real.sin (Real.arctan (w x)) * (((x.2 : ℤ) : ℝ) * t a))) :
    Integrable (fun z => ∫ t, Real.log (∑ x, Real.exp (E z t x))
        ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1))
      ((Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]).prod Q) ∧
    |∫ z, ∫ t, Real.log (∑ x, Real.exp (E z t x)) ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1)
        ∂((Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]).prod Q) -
      ∫ z, Real.log (∑ x : S × ℤˣ, Real.exp (residualEnergy[N + 1, f, addSpin[τ, z₀],
        z.1, addSpin[σ x.1, x.2 * z₀]] + U' z.2 x))
          ∂((Measure.pi fun _ : Fin M => typedPatternLaw[ν, N + 1]).prod Q')| ≤ η := by
  have hEi (x : S × ℤˣ) : Integrable (fun p : ((Fin M → Θ × (Fin N → ℝ)) × Ω) × (Fin M → ℝ) =>
      E p.1 p.2 x) (((Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]).prod Q).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)) := by
    simp only [hE]
    exact integrable_add_sum_rotated_fields hf hK ν M τ _ _ _ (hU x)
  refine ⟨Integrable.integral_prod_left (f := fun p : ((Fin M → Θ × (Fin N → ℝ)) × Ω) ×
    (Fin M → ℝ) => Real.log (∑ x, Real.exp (E p.1 p.2 x))) (integrable_log_sum_exp hEi), ?_⟩
  simp only [hE]
  have hΨ : Measurable fun h : S × ℤˣ → ℝ => Real.log (∑ x, Real.exp (h x)) := by fun_prop
  have hΨc (h : S × ℤˣ → ℝ) := abs_log_sum_exp_le_of_forall h fun x =>
    Finset.single_le_sum (f := fun x => |h x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  -- the inequality for a general functional, used for `log ∑ exp` with both signs
  have key {Ψ : (S × ℤˣ → ℝ) → ℝ} := integral_comp_rotation_le_integral_comp_residualEnergy
    (Ψ := Ψ) hf hK hN M τ z₀ ν (σ := fun x : S × ℤˣ => σ x.1) (fun x => hσ x.1) (fun x => x.2)
    hU hU'
  have h1 := key hΨ hΨc (η := η) (fun h => by linarith [(abs_le.1 (hη h)).2]) hw
  have h2 := key hΨ.neg (fun h => (abs_neg _).trans_le (hΨc h)) (η := η) (fun h => by
    simp only [Pi.neg_apply, integral_neg]; linarith [(abs_le.1 (hη h)).1]) hw
  simp only [Pi.neg_apply, integral_neg] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **One more spin with a teacher changes the mean of `log ∑ exp` by a bounded amount.** The
system with `N` spins has the energy of the residual fields of `M` patterns and an independent
random energy `U`, and the configurations are `σ x`, `x ∈ S`, different from `±` the teacher `τ`.
The system with `N + 1` spins has the energies `U'` and the configurations `(σ x, ε z₀)` with a new
spin `ε`, where `z₀` is the new spin of the teacher. Up to an error `η`, the energy `U'` can be
replaced by `U + q` with `|q| ≤ r`. The increment `J` is at least `-(C + η)`. It is at most `C + η`
if all overlaps with the teacher are at most `ρ` in absolute value. The constant depends only on
`f`, `r` and `ρ`. -/
theorem exists_forall_teacher_spin_increment_bounds [MeasurableSpace Θ] {R D : ℝ}
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    {r ρ : ℝ} (hr : 0 ≤ r) (hρ : ρ < 1) : ∃ C, 0 ≤ C ∧
      ∀ (N M : ℕ), 2 ≤ (1 - ρ) * N → (M : ℝ) / N ≤ r → ∀ (τ : Fin N → ℤˣ) (z₀ : ℤˣ)
        (ν : Measure Θ) [IsProbabilityMeasure ν] {Ω Ω' : Type*}
        [MeasurableSpace Ω] [MeasurableSpace Ω'] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (Q' : Measure Ω') [IsProbabilityMeasure Q'] (U : Ω → (Fin N → ℤˣ) → ℝ)
        (U' : Ω' → (Fin (N + 1) → ℤˣ) → ℝ), (∀ σ, Integrable (fun z => U z σ) Q) →
        (∀ σ, Integrable (fun z => U' z σ) Q') → ∀ (S : Type*) [Fintype S] [Nonempty S]
        (σ : S → Fin N → ℤˣ), (∀ x, |overlap[N, τ, σ x]| < 1) →
        ∀ q : S × ℤˣ → ℝ, (∀ x, |q x| ≤ r) → ∀ η, (∀ h : S × ℤˣ → ℝ,
          |∫ z, Real.log (∑ x, Real.exp (U z (σ x.1) + q x + h x)) ∂Q -
            ∫ z, Real.log (∑ x, Real.exp (U' z addSpin[σ x.1, x.2 * z₀] + h x)) ∂Q'| ≤ η) →
        ∀ J, J = ∫ z, Real.log (∑ x : S × ℤˣ, Real.exp (residualEnergy[N + 1, f, addSpin[τ, z₀],
            z.1, addSpin[σ x.1, x.2 * z₀]] + U' z.2 addSpin[σ x.1, x.2 * z₀]))
              ∂((Measure.pi fun _ : Fin M => typedPatternLaw[ν, N + 1]).prod Q') -
          ∫ z, Real.log (∑ x, Real.exp (residualEnergy[N, f, τ, z.1, σ x] + U z.2 (σ x)))
            ∂((Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]).prod Q) →
        -(C + η) ≤ J ∧ ((∀ x, |overlap[N, τ, σ x]| ≤ ρ) → J ≤ C + η) := by
  obtain ⟨C, hC, h₁⟩ := exists_forall_abs_teacher_spin_increment_le hf hR hD hr hρ
  obtain ⟨K, -, -, hK, -⟩ :=
    exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  refine ⟨C, hC, fun N M hN hMN τ z₀ ν _ Ω Ω' _ _ Q _ Q' _ U U' hU hU' S _ _ σ hσ q hq η hη J hJ =>
    ?_⟩
  have hN0 : N ≠ 0 := by rintro rfl; norm_num at hN
  obtain ⟨w, hw⟩ : ∃ w : S × ℤˣ → ℝ, ∀ x, w x = (1 - ((x.2 : ℤ) : ℝ) * overlap[N, τ, σ x.1]) /
    (√(N + 1) * √(1 - overlap[N, τ, σ x.1] ^ 2)) := ⟨_, fun _ => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : (Fin M → Θ × (Fin N → ℝ)) × Ω → S → ℝ, ∀ z x,
    H z x = residualEnergy[N, f, τ, z.1, σ x] + U z.2 (σ x) := ⟨_, fun _ _ => rfl⟩
  -- the change of the energy for given patterns
  obtain ⟨A, hA⟩ : ∃ A : (Fin M → Θ × (Fin N → ℝ)) × Ω → (Fin M → ℝ) → S × ℤˣ → ℝ, ∀ z t x,
      A z t x = ∑ a, (f (z.1 a).1 (Real.cos (Real.arctan (w x)) *
        residualField[N, τ, overlap[N, τ, σ x.1], σ x.1, (z.1 a).2] +
          Real.sin (Real.arctan (w x)) * (((x.2 : ℤ) : ℝ) * t a)) -
            f (z.1 a).1 residualField[N, τ, overlap[N, τ, σ x.1], σ x.1, (z.1 a).2]) :=
    ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨hi1, hcv⟩ := integrable_and_abs_integral_log_sum_exp_rotation_sub_le hfm hK hN0 M τ z₀ ν
    hσ (U := fun z x => U z (σ x.1) + q x) (U' := fun z x => U' z addSpin[σ x.1, x.2 * z₀])
    (fun x => (hU _).add (integrable_const _)) (fun x => hU' _) hη hw
    (E := fun z t x => H z x.1 + (q x + A z t x)) fun z t x => by
      rw [hH, hA, Finset.sum_sub_distrib]; ring
  have hbd (z) := h₁ N M hN hMN S (fun a => (z.1 a).1) (H z) q
    (fun x a => residualField[N, τ, overlap[N, τ, σ x], σ x, (z.1 a).2]) _ hq hσ w hw (A z) (hA z)
      _ rfl
  have hi0 : Integrable (fun z => Real.log (∑ x, Real.exp (H z x)))
      ((Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]).prod Q) :=
    integrable_log_sum_exp fun x => by
      simp only [hH]
      exact integrable_residualEnergy_add hfm hK ν M τ (σ x) (hU _)
  have hd := integral_sub hi1 hi0
  obtain ⟨h3, h4⟩ := abs_le.1 hcv
  simp only [← hH] at hJ
  refine ⟨?_, fun h => ?_⟩
  · have h5 := integral_mono (integrable_const _) (hi1.sub hi0) fun z => (hbd z).1
    simp only [integral_const, probReal_univ, one_smul, Pi.sub_apply] at h5
    linarith
  · have h5 := integral_mono (hi1.sub hi0) (integrable_const _) fun z => (hbd z).2 h
    simp only [integral_const, probReal_univ, one_smul, Pi.sub_apply] at h5
    linarith

end SpinGlasses
