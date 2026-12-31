/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherSpinLowerBound
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RestrictedIncrement
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.RotationIncrement
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherSpinIncrement

/-!
# The increment of the free energy for one more spin is bounded, with a teacher

One more spin changes the mean of `log ∑ exp` of the perceptron with a teacher by a bounded amount.
The lower bound holds for all configurations that are not `±` the teacher. The upper bound is proved
for sets of configurations whose overlap with the teacher is at most `ρ < 1` in absolute value.

If the additional energy is `N ψ(R)` and `ψ` is small enough near `±1`, the configurations with an
overlap larger than `ρ` in absolute value do not matter. Then both bounds hold for the system with
all configurations except `±` the teacher. So the free energies per spin of the systems with `N` and
with `N + 1` spins have the same limits. These limits determine the value at which the overlap with
the teacher concentrates.

## Main results

* `SpinGlasses.integrable_and_abs_integral_log_sum_exp_rotation_sub_le`: the change of variables.
* `SpinGlasses.exists_forall_teacher_spin_increment_bounds`: both bounds, for any set of
  configurations.
* `SpinGlasses.log_sum_exp_nonTeacher_succ_le`: the configurations with an overlap larger than `ρ`
  carry at most one half of the partition function if `ψ` is small near `±1`.
* `SpinGlasses.exists_forall_abs_teacher_free_energy_succ_sub_le`: the free energies of the systems
  with `N` and `N + 1` spins differ by a bounded amount.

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

/-- The Lipschitz constant of a function on `[-1, 1]` is nonnegative. -/
theorem lipschitz_constant_nonneg {ψ : ℝ → ℝ} {L : ℝ}
    (hψL : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ x' ∈ Set.Icc (-1 : ℝ) 1, |ψ x' - ψ x| ≤ L * |x' - x|) :
    0 ≤ L := by
  have h := (abs_nonneg _).trans (hψL 1 (by simp) (-1) (by simp))
  norm_num at h
  exact h

/-- One more spin changes `N ψ(R)` by a bounded amount if `ψ` is Lipschitz and bounded. -/
theorem abs_succ_mul_overlap_addSpin_sub_le {ψ : ℝ → ℝ} {L B : ℝ}
    (hψL : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ x' ∈ Set.Icc (-1 : ℝ) 1, |ψ x' - ψ x| ≤ L * |x' - x|)
    (hψB : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |ψ x| ≤ B) {N : ℕ} (τ σ : Fin N → ℤˣ) (z₀ z : ℤˣ) :
    |(N + 1) * ψ overlap[N + 1, addSpin[τ, z₀], addSpin[σ, z]] - N * ψ overlap[N, τ, σ]| ≤
      B + 2 * L := by
  have hL := lipschitz_constant_nonneg hψL
  have h1 := hψL _ (overlap_mem_Icc addSpin[τ, z₀] addSpin[σ, z]) _ (overlap_mem_Icc τ σ)
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (abs_overlap_sub_overlap_addSpin_le τ σ z₀ z) hL)
  have h3 : N * (L * (2 * ((N : ℝ) + 1)⁻¹)) ≤ 2 * L := by
    rw [← div_eq_mul_inv]
    calc _ = 2 * L * (N / (N + 1)) := by ring
      _ ≤ 2 * L := mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith)
        (by positivity))
  calc _ = |ψ overlap[N + 1, addSpin[τ, z₀], addSpin[σ, z]] - N * (ψ overlap[N, τ, σ] -
        ψ overlap[N + 1, addSpin[τ, z₀], addSpin[σ, z]])| := by congr 1; ring
    _ ≤ B + N * (L * (2 * ((N : ℝ) + 1)⁻¹)) := (abs_sub _ _).trans (add_le_add
        (hψB _ (overlap_mem_Icc _ _)) (by
          rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left h2 N.cast_nonneg))
    _ ≤ _ := add_le_add_right h3 B

/-- **The configurations with an overlap close to `±1` do not matter if `ψ` is small there.** Let
`E` be an energy of the patterns with `|E| ≤ e N`, in the system with `N + 1` spins. If `ψ x` is
smaller than `ψ s₀` by more than `2 e + log 2 + 1` for `ρ < |x| ≤ 1`, then the configurations whose
first `N` spins have an overlap of at most `ρ` with the teacher carry at least one half of the
partition function. -/
theorem log_sum_exp_nonTeacher_succ_le {ψ : ℝ → ℝ} {L e ρ s₀ : ℝ}
    (hψL : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ x' ∈ Set.Icc (-1 : ℝ) 1, |ψ x' - ψ x| ≤ L * |x' - x|)
    (hρ : ρ < 1) (hgap : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ρ < |x| → ψ x + (2 * e + Real.log 2 + 1) ≤ ψ s₀)
    {N : ℕ} (hN : 2 ≤ (ρ - |s₀|) * N) (hLN : 8 * L ≤ N) (τ : Fin N → ℤˣ) (z₀ : ℤˣ)
    {E : (Fin (N + 1) → ℤˣ) → ℝ} (hE : ∀ σ, |E σ| ≤ e * N) :
    Real.log (∑ σ : nonTeacher[N + 1, addSpin[τ, z₀]], Real.exp (E σ.val +
      (N + 1) * ψ overlap[N + 1, addSpin[τ, z₀], σ.val])) ≤ Real.log 2 +
        Real.log (∑ x : awayTeacher[N, τ, ρ] × ℤˣ, Real.exp (E addSpin[x.1.val.val, x.2 * z₀] +
          (N + 1) * ψ overlap[N + 1, addSpin[τ, z₀], addSpin[x.1.val.val, x.2 * z₀]])) := by
  have hL := lipschitz_constant_nonneg hψL
  have hN0 : N ≠ 0 := by rintro rfl; norm_num at hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hN0)
  have hN2 : 2 / (N : ℝ) ≤ ρ - |s₀| := (div_le_iff₀ (by linarith)).2 hN
  have hN3 : 0 < 2 / (N : ℝ) := by positivity
  have hs : |s₀| ≤ 1 := by linarith
  obtain ⟨σ₀, h0, h1⟩ := exists_overlap_mem_Icc hN0 τ (abs_le.1 hs)
  have hσ₀ : |overlap[N, τ, σ₀]| ≤ ρ :=
    abs_le.2 ⟨by linarith [neg_abs_le s₀], by linarith [le_abs_self s₀]⟩
  obtain ⟨ι, hι, hιv, hιr⟩ := exists_injective_awayTeacher_addSpin hN0 τ z₀ hρ
  have h := log_sum_exp_le_log_two_add_of_notMem_range hι (fun σ => E σ.val +
    (N + 1) * ψ overlap[N + 1, addSpin[τ, z₀], σ.val]) (t₀ := (⟨⟨σ₀, hσ₀.trans_lt hρ⟩, hσ₀⟩, 1))
      fun σ hσ => ?_
  · simpa only [hιv] using h
  have hσ' : ρ < |overlap[N, τ, fun i => σ.val i.castSucc]| := not_le.1 (hιr.le hσ)
  have hcard : Real.log (Fintype.card nonTeacher[N + 1, addSpin[τ, z₀]]) ≤
      (N + 1) * Real.log 2 := by
    simpa using log_card_nonTeacher_le addSpin[τ, z₀]
  -- the energies of `ψ` for the two configurations
  have h2 : ψ overlap[N + 1, addSpin[τ, z₀], σ.val] ≤
      ψ overlap[N, τ, fun i => σ.val i.castSucc] + L * (2 * ((N : ℝ) + 1)⁻¹) := by
    have h3 := abs_overlap_sub_overlap_addSpin_le τ (fun i => σ.val i.castSucc) z₀
      (σ.val (Fin.last N))
    rw [show addSpin[fun i => σ.val i.castSucc, σ.val (Fin.last N)] = σ.val from
      Fin.snoc_init_self σ.val, abs_sub_comm] at h3
    linarith [le_of_abs_le (hψL _ (overlap_mem_Icc τ fun i => σ.val i.castSucc) _
      (overlap_mem_Icc addSpin[τ, z₀] σ.val)), mul_le_mul_of_nonneg_left h3 hL]
  have h4 : ψ s₀ ≤ ψ overlap[N + 1, addSpin[τ, z₀], addSpin[σ₀, 1 * z₀]] +
      L * (2 / N + 2 * ((N : ℝ) + 1)⁻¹) := by
    have h3 : |s₀ - overlap[N + 1, addSpin[τ, z₀], addSpin[σ₀, 1 * z₀]]| ≤
        2 / N + 2 * ((N : ℝ) + 1)⁻¹ := (abs_sub_le _ overlap[N, τ, σ₀] _).trans (add_le_add
      (abs_le.2 ⟨by linarith, by linarith⟩) (abs_overlap_sub_overlap_addSpin_le τ σ₀ z₀ _))
    linarith [le_of_abs_le (hψL _ (overlap_mem_Icc addSpin[τ, z₀] addSpin[σ₀, 1 * z₀]) _
      (abs_le.1 hs)), mul_le_mul_of_nonneg_left h3 hL]
  have h5 := mul_le_mul_of_nonneg_left (add_le_add h2 (add_le_add h4
    (hgap _ (overlap_mem_Icc τ _) hσ'))) (by positivity : (0 : ℝ) ≤ N + 1)
  have h6 : (N + 1) * (L * (2 * ((N : ℝ) + 1)⁻¹)) = 2 * L := by field_simp
  have h7 : (N + 1) * (L * (2 / N)) ≤ 4 * L := by
    calc _ = 2 * L * (1 + 1 / N) := by field_simp
      _ ≤ 2 * L * (1 + 1) := by gcongr; exact div_le_one_of_le₀ hN1 (by positivity)
      _ = 4 * L := by ring
  rw [hιv]
  have he : 0 ≤ e := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hE σ.val)) (by linarith)
  linarith [le_of_abs_le (hE σ.val), neg_le_of_abs_le (hE addSpin[σ₀, 1 * z₀])]

/-- The bounds of `exists_forall_teacher_spin_increment_bounds` for the additional energy `N ψ(R)`,
where `ψ` is Lipschitz and bounded on `[-1, 1]`. -/
theorem exists_forall_teacher_spin_increment_bounds_of_overlap [MeasurableSpace Θ] {R D : ℝ}
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    {r ρ L B : ℝ} (hr : 0 ≤ r) (hρ : ρ < 1) : ∃ C, 0 ≤ C ∧
      ∀ ψ : ℝ → ℝ, (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ x' ∈ Set.Icc (-1 : ℝ) 1,
          |ψ x' - ψ x| ≤ L * |x' - x|) → (∀ x ∈ Set.Icc (-1 : ℝ) 1, |ψ x| ≤ B) →
        ∀ (N M : ℕ), 2 ≤ (1 - ρ) * N → (M : ℝ) / N ≤ r → ∀ (τ : Fin N → ℤˣ) (z₀ : ℤˣ)
          (ν : Measure Θ) [IsProbabilityMeasure ν] (S : Type) [Fintype S] [Nonempty S]
          (σ : S → Fin N → ℤˣ), (∀ x, |overlap[N, τ, σ x]| < 1) →
        ∀ J, J = ∫ z, Real.log (∑ x : S × ℤˣ, Real.exp (
              residualEnergy[N + 1, f, addSpin[τ, z₀], z, addSpin[σ x.1, x.2 * z₀]] +
                (N + 1) * ψ overlap[N + 1, addSpin[τ, z₀], addSpin[σ x.1, x.2 * z₀]]))
              ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N + 1]) -
            ∫ z, Real.log (∑ x, Real.exp (residualEnergy[N, f, τ, z, σ x] +
              N * ψ overlap[N, τ, σ x])) ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) →
          -C ≤ J ∧ ((∀ x, |overlap[N, τ, σ x]| ≤ ρ) → J ≤ C) := by
  obtain ⟨C, hC, h⟩ := exists_forall_teacher_spin_increment_bounds hfm hf hR hD
    (r := r) (ρ := ρ) hr hρ
  refine ⟨C + |B + 2 * L|, by positivity,
    fun ψ hψL hψB N M hN hMN τ z₀ ν _ S _ _ σ hσ J hJ => ?_⟩
  -- the additional energies are not random
  refine h N M hN hMN τ z₀ ν (Measure.dirac ()) (Measure.dirac ())
    (fun _ σ => N * ψ overlap[N, τ, σ]) (fun _ σ => (N + 1) * ψ overlap[N + 1, addSpin[τ, z₀], σ])
    (fun _ => integrable_const _) (fun _ => integrable_const _) S σ hσ 0
    (fun _ => by simpa using hr) |B + 2 * L| (fun h => ?_) J (hJ.trans ?_)
  · simp only [integral_const, probReal_univ, one_smul, Pi.zero_apply, add_zero]
    rw [abs_sub_comm]
    exact abs_log_sum_exp_sub_le_of_forall h _ _ fun x =>
      (abs_succ_mul_overlap_addSpin_sub_le hψL hψB τ _ z₀ _).trans (le_abs_self _)
  · refine congrArg₂ (· - ·) (Eq.symm ?_) (Eq.symm ?_)
    · exact (integral_fun_fst (ν := Measure.dirac ()) fun z : Fin M → Θ × (Fin (N + 1) → ℝ) =>
        Real.log (∑ x : S × ℤˣ, Real.exp (
          residualEnergy[N + 1, f, addSpin[τ, z₀], z, addSpin[σ x.1, x.2 * z₀]] +
            (N + 1) * ψ overlap[N + 1, addSpin[τ, z₀], addSpin[σ x.1, x.2 * z₀]]))).trans (by
              rw [probReal_univ, one_smul])
    · exact (integral_fun_fst (ν := Measure.dirac ()) fun z : Fin M → Θ × (Fin N → ℝ) =>
        Real.log (∑ x, Real.exp (residualEnergy[N, f, τ, z, σ x] +
          N * ψ overlap[N, τ, σ x]))).trans (by rw [probReal_univ, one_smul])

/-- **The free energies of the systems with `N` and `N + 1` spins differ by a bounded amount,** for
the perceptron with a teacher and the additional energy `N ψ(R)`. The function `ψ` is Lipschitz and
bounded on `[-1, 1]`, and it is smaller for `ρ < |x|` than at a point `s₀` with `|s₀| < ρ`, by an
amount that depends on the bound `K` of `f` and on the bound `r` of `M / N`. -/
theorem exists_forall_abs_teacher_free_energy_succ_sub_le [MeasurableSpace Θ] {R D K : ℝ}
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (hK : ∀ θ x, |f θ x| ≤ K) {r ρ L B : ℝ} (hr : 0 ≤ r) (hρ : ρ < 1) : ∃ C, 0 ≤ C ∧
      ∀ ψ : ℝ → ℝ, (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ x' ∈ Set.Icc (-1 : ℝ) 1,
          |ψ x' - ψ x| ≤ L * |x' - x|) → (∀ x ∈ Set.Icc (-1 : ℝ) 1, |ψ x| ≤ B) →
        ∀ s₀, (∀ x ∈ Set.Icc (-1 : ℝ) 1, ρ < |x| → ψ x + (2 * (K * r) + Real.log 2 + 1) ≤ ψ s₀) →
        ∀ (N M : ℕ), 2 ≤ (1 - ρ) * N → 2 ≤ (ρ - |s₀|) * N → 8 * L ≤ N → (M : ℝ) / N ≤ r →
          ∀ (τ : Fin N → ℤˣ) (z₀ : ℤˣ) (ν : Measure Θ) [IsProbabilityMeasure ν],
        |∫ z, Real.log (∑ σ : nonTeacher[N + 1, addSpin[τ, z₀]], Real.exp (
              residualEnergy[N + 1, f, addSpin[τ, z₀], z, σ.val] +
                (N + 1) * ψ overlap[N + 1, addSpin[τ, z₀], σ.val]))
              ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N + 1]) -
          ∫ z, Real.log (∑ σ : nonTeacher[N, τ], Real.exp (residualEnergy[N, f, τ, z, σ.val] +
            N * ψ overlap[N, τ, σ.val])) ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])| ≤
          C := by
  obtain ⟨C, hC, h⟩ := exists_forall_teacher_spin_increment_bounds_of_overlap hfm hf hR hD
    (r := r) (ρ := ρ) (L := L) (B := B) hr hρ
  refine ⟨Real.log 2 + C, by have := Real.log_nonneg one_le_two; positivity,
    fun ψ hψL hψB s₀ hgap N M hN1 hN hLN hMN τ z₀ ν _ => ?_⟩
  have hN0 : N ≠ 0 := by rintro rfl; norm_num at hN
  have hN0' : (0 : ℝ) < N := by positivity
  have hMN' : (M : ℝ) ≤ r * N := (div_le_iff₀ hN0').1 hMN
  obtain ⟨θ⟩ := ν.nonempty_of_neZero
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK θ 0)
  have hE {N' : ℕ} (τ' σ : Fin N' → ℤˣ) (z : Fin M → Θ × (Fin N' → ℝ)) :
      |residualEnergy[N', f, τ', z, σ]| ≤ K * r * N := by
    calc _ ≤ (Fintype.card (Fin M) : ℝ) * K :=
          Finset.abs_sum_le_card_mul_of_abs_le _ fun a => hK _ _
      _ ≤ _ := by rw [Fintype.card_fin]; nlinarith
  -- the configurations with an overlap of at most `ρ`
  have hne := nonempty_awayTeacher (hN.trans (mul_le_mul_of_nonneg_right
    (sub_le_self ρ (abs_nonneg s₀)) N.cast_nonneg)) hρ τ
  have hne' : Nonempty nonTeacher[N, τ] := hne.map Subtype.val
  obtain ⟨ι, hι, hιv⟩ := exists_injective_nonTeacher_addSpin hN0 τ z₀
  have hne'' : Nonempty nonTeacher[N + 1, addSpin[τ, z₀]] := hne'.map fun σ => ι (σ, 1)
  have hi {N' : ℕ} (τ' σ : Fin N' → ℤˣ) (u : ℝ) :=
    (integrable_residualEnergy hfm hK ν M τ' σ).add (integrable_const u)
  have h1 := (h ψ hψL hψB N M hN1 hMN τ z₀ ν awayTeacher[N, τ, ρ] (fun σ => σ.val.val)
    (fun σ => σ.val.property) _ rfl).2 fun σ => σ.property
  have h2 := (h ψ hψL hψB N M hN1 hMN τ z₀ ν nonTeacher[N, τ] (fun σ => σ.val)
    (fun σ => σ.property) _ rfl).1
  have h3 := integral_mono (integrable_log_sum_exp fun σ : nonTeacher[N + 1, addSpin[τ, z₀]] =>
      hi addSpin[τ, z₀] σ.val ((N + 1) * ψ overlap[N + 1, addSpin[τ, z₀], σ.val]))
    ((integrable_const (Real.log 2)).add (integrable_log_sum_exp
      fun x : awayTeacher[N, τ, ρ] × ℤˣ => hi addSpin[τ, z₀] addSpin[x.1.val.val, x.2 * z₀]
        ((N + 1) * ψ overlap[N + 1, addSpin[τ, z₀], addSpin[x.1.val.val, x.2 * z₀]]))) fun z =>
    log_sum_exp_nonTeacher_succ_le hψL hρ hgap hN hLN τ z₀ (E := fun σ =>
      residualEnergy[N + 1, f, addSpin[τ, z₀], z, σ]) fun σ => hE _ _ _
  have h4 := integral_log_sum_exp_comp_le_of_injective (fun σ : nonTeacher[N, τ] =>
    hi τ σ.val (N * ψ overlap[N, τ, σ.val])) (ι := fun σ : awayTeacher[N, τ, ρ] => σ.val)
      Subtype.val_injective
  have h5 := integral_log_sum_exp_comp_le_of_injective (fun σ : nonTeacher[N + 1, addSpin[τ, z₀]] =>
    hi addSpin[τ, z₀] σ.val ((N + 1) * ψ overlap[N + 1, addSpin[τ, z₀], σ.val])) hι
  simp only [Pi.add_apply, hιv] at h3 h4 h5
  have h6 := integral_add (integrable_const (Real.log 2)) (integrable_log_sum_exp
    fun x : awayTeacher[N, τ, ρ] × ℤˣ => hi addSpin[τ, z₀] addSpin[x.1.val.val, x.2 * z₀]
      ((N + 1) * ψ overlap[N + 1, addSpin[τ, z₀], addSpin[x.1.val.val, x.2 * z₀]]))
  simp only [Pi.add_apply, integral_const, probReal_univ, one_smul] at h6
  rw [h6] at h3
  have h7 := Real.log_nonneg one_le_two
  exact abs_le.2 ⟨by linarith, by linarith⟩

end SpinGlasses
