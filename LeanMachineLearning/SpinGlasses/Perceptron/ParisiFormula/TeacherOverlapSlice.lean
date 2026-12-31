/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherLabels
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherSpinLowerBound
import LeanMachineLearning.ForMathlib.Analysis.Matrix.LipschitzMulVec
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpFiber
import LeanMachineLearning.ForMathlib.InformationTheory.HammingBall
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Matrix.GaussianMatrixNormMoment
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiNeg
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
public import Mathlib.Analysis.CStarAlgebra.Matrix
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogSumExpShift
import LeanMachineLearning.SpinGlasses.Basic

/-!
# The free energy at one overlap with the teacher

Consider the Ising perceptron with a teacher `τ`, `N` spins and `M` patterns. The overlap `R` of a
configuration with the teacher is one of `N + 1` numbers at the distance `2 / N`. This file compares
the free energy of all configurations with `|R - s| ≤ ρ`, for a fixed `ρ`, to the free energy of the
configurations with `s ≤ R ≤ s + 2 / N`. The second set has one or two values of the overlap.

Each configuration of the first set is changed in at most `ρ N` spins, so that its overlap is in
`[s, s + 2 / N]`. This has two costs.

* *The number of configurations.* At most `exp (N ρ (1 - log ρ))` configurations are changed into
  the same one, because they are in a Hamming ball of radius `ρ N`.
* *The energy.* If the activation is Lipschitz in the field of the configuration, then the energy
  changes by at most a constant times `√(M ρ) ‖Y‖`, where `‖Y‖` is the operator norm of the matrix
  of the patterns. Its mean is of order `√(N + M)`.

Both costs per spin tend to zero as `ρ → 0`, uniformly in `N`, if `M / N` is bounded.

## Main results

* `SpinGlasses.exists_hammingDist_le_overlap_mem_Icc`: the change of a configuration.
* `SpinGlasses.abs_sum_teacherEnergy_sub_le`: the change of the energy.
* `SpinGlasses.integral_log_sum_exp_window_le_slice`: the comparison of the free energies.
* `SpinGlasses.integral_log_sum_exp_add_mem_teacher_eq`: the free energy of the configurations with
  an overlap in a set does not depend on the teacher, also with an additional energy of the overlap.
* `SpinGlasses.integral_log_sum_exp_add_overlap_eq`: reduction to the teacher `1` with an
  independent field.

## References

* No source is known for these statements. The argument is a standard entropy estimate.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Set
open scoped Matrix Matrix.Norms.L2Operator

namespace SpinGlasses

open scoped IsingPerturbation

/-- The configurations whose overlap with the teacher `τ` is in `[a, b]`. -/
scoped notation "overlapSlice[" N ", " τ ", " a ", " b "]" =>
  {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ Set.Icc a b}

/-! ### The change of a configuration -/

/-- The overlap counts the spins that differ. -/
theorem overlap_eq_one_sub_hammingDist {N : ℕ} (hN : N ≠ 0) (τ σ : Fin N → ℤˣ) :
    overlap[N, τ, σ] = 1 - 2 * hammingDist τ σ / N := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [units_dotProduct_eq_card_sub_two_mul, Fintype.card_fin, hammingDist]
  field_simp

/-- There is a configuration that differs from `τ` in one spin. Its overlap with `τ` is
`1 - 2 / N`. -/
theorem exists_overlap_eq_one_sub_two_div {N : ℕ} (hN : N ≠ 0) (τ : Fin N → ℤˣ) :
    ∃ σ : Fin N → ℤˣ, overlap[N, τ, σ] = 1 - 2 / N := by
  let i : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
  refine ⟨update τ i (-τ i), ?_⟩
  have h : hammingDist τ (update τ i (-τ i)) = 1 := by
    rw [hammingDist, Finset.card_eq_one]
    refine ⟨i, Finset.ext fun k => ?_⟩
    rcases eq_or_ne k i with rfl | hk
    · simp
    · simp [hk]
  rw [overlap_eq_one_sub_hammingDist hN, h, Nat.cast_one, mul_one]

/-- **A configuration with an overlap near `s` can be moved to the overlap `s`.** If the overlap of
`σ` with `τ` is at most `ρ` away from `s ∈ [-1, 1]`, then a change of at most `ρ N` spins of `σ`
gives an overlap in `[s, s + 2 / N]`, if `N ≥ 2 / ρ`. -/
theorem exists_hammingDist_le_overlap_mem_Icc {N : ℕ} (hN : N ≠ 0) {s ρ : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) (hρ : 2 ≤ ρ * N) (τ : Fin N → ℤˣ) {σ : Fin N → ℤˣ}
    (hσ : |overlap[N, τ, σ] - s| ≤ ρ) :
    ∃ σ' : Fin N → ℤˣ, overlap[N, τ, σ'] ∈ Icc s (s + 2 / N) ∧ (hammingDist σ σ' : ℝ) ≤ ρ * N := by
  have hN' : (0 : ℝ) < N := by positivity
  have : Nontrivial ℤˣ := ⟨1, -1, by decide⟩
  obtain ⟨σ₀, hσ₀⟩ := exists_overlap_mem_Icc hN τ hs
  obtain ⟨σ', h1, h2⟩ := exists_hammingDist_eq_and_hammingDist_eq τ σ
    (hammingDist_le_card_fintype (x := τ) (y := σ₀))
  have e (σ : Fin N → ℤˣ) : (hammingDist τ σ : ℝ) = N * (1 - overlap[N, τ, σ]) / 2 := by
    rw [overlap_eq_one_sub_hammingDist hN]
    field_simp
    ring
  have h3 : overlap[N, τ, σ'] = overlap[N, τ, σ₀] := by
    rw [overlap_eq_one_sub_hammingDist hN, overlap_eq_one_sub_hammingDist hN, h1]
  refine ⟨σ', h3 ▸ hσ₀, ?_⟩
  have h4 : (hammingDist σ σ' : ℝ) = |(hammingDist τ σ : ℝ) - hammingDist τ σ₀| := by
    rw [h2]
    rcases le_total (hammingDist τ σ) (hammingDist τ σ₀) with h | h
    · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm]
      exact (abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))).symm
    · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
        abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))]
  have h5 : |overlap[N, τ, σ₀] - overlap[N, τ, σ]| ≤ ρ + 2 / N := by
    rw [abs_le] at hσ ⊢
    constructor <;> linarith [hσ.1, hσ.2, hσ₀.1, hσ₀.2, (by positivity : 0 ≤ 2 / (N : ℝ))]
  have h6 : (hammingDist τ σ : ℝ) - hammingDist τ σ₀ =
      N / 2 * (overlap[N, τ, σ₀] - overlap[N, τ, σ]) := by
    rw [e, e]
    ring
  rw [h4, h6, abs_mul, abs_of_pos (by positivity : 0 < (N : ℝ) / 2)]
  calc _ ≤ (N : ℝ) / 2 * (ρ + 2 / N) := by gcongr
    _ = ρ * N / 2 + 1 := by field_simp
    _ ≤ ρ * N := by linarith

/-! ### The change of the energy -/

/-- **The energy is Lipschitz in the configuration,** with a constant that depends on the patterns
only through the operator norm of their matrix. If `f` is Lipschitz with the constant `L` in the
field of the configuration, and `σ` and `σ'` differ in at most `d` spins, then their energies differ
by at most `2 L √(M d / N) ‖Y‖`. -/
theorem abs_sum_teacherEnergy_sub_le {Θ : Type*} {f : Θ → ℝ → ℝ → ℝ} {L d : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ θ z y y', |f θ z y - f θ z y'| ≤ L * |y - y'|) {N M : ℕ} (τ σ σ' : Fin N → ℤˣ)
    (hd : (hammingDist σ σ' : ℝ) ≤ d) (x : Fin M → Θ × (Fin N → ℝ)) :
    |∑ i, teacherEnergy[N, f, τ] σ (x i) - ∑ i, teacherEnergy[N, f, τ] σ' (x i)| ≤
      2 * L * (√M * √(d / N)) * ‖Matrix.of fun i => (x i).2‖ := by
  set v : (Fin N → ℤˣ) → EuclideanSpace ℝ (Fin N) := fun σ =>
    WithLp.toLp 2 fun j => (√(N : ℝ))⁻¹ * ((σ j : ℤ) : ℝ) with hv
  have hv2 : ‖v σ - v σ'‖ ≤ 2 * √(d / N) := by
    have h1 (j) : (v σ - v σ') j ^ 2 = (N : ℝ)⁻¹ * (4 * if σ j ≠ σ' j then 1 else 0) := by
      have hs : (√(N : ℝ))⁻¹ ^ 2 = (N : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt N.cast_nonneg]
      simp only [hv, PiLp.sub_apply]
      rw [← mul_sub, mul_pow, hs]
      rcases Int.units_eq_one_or (σ j) with h | h <;> rcases Int.units_eq_one_or (σ' j) with h' | h'
        <;> simp [h, h'] <;> norm_num
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt
      (div_nonneg ((Nat.cast_nonneg _).trans hd) N.cast_nonneg)]
    simp only [h1, ← Finset.mul_sum, Finset.sum_boole]
    calc _ = 4 * ((hammingDist σ σ' : ℝ) / N) := by rw [hammingDist]; ring
      _ ≤ 4 * (d / N) := by gcongr
      _ = _ := by norm_num
  have h := Matrix.abs_sum_comp_mulVec_sub_le (φ := fun i => f (x i).1 patternField[N, τ, (x i).2])
    (fun i => hL _ _) (Matrix.of fun i => (x i).2) (v σ) (v σ')
  have hfield (σ : Fin N → ℤˣ) (i) : patternField[N, σ, (x i).2] =
      ((Matrix.of fun i => (x i).2) *ᵥ (v σ).ofLp) i := dotProduct_comm _ _
  simp only [← hfield, Fintype.card_fin] at h
  refine h.trans ?_
  calc _ ≤ √M * (L * ‖Matrix.of fun i => (x i).2‖ * (2 * √(d / N))) := by gcongr
    _ = _ := by ring

/-! ### The comparison of the free energies -/

/-- **The free energy near an overlap, for given patterns.** The free energy of the configurations
with `|R - s| ≤ ρ` is at most the free energy of those with `s ≤ R ≤ s + 2 / N`, up to an entropy
term and the change of the energy. -/
theorem log_sum_exp_window_le_slice {Θ : Type*} {f : Θ → ℝ → ℝ → ℝ} {L s ρ : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ θ z y y', |f θ z y - f θ z y'| ≤ L * |y - y'|) (hs : s ∈ Icc (-1 : ℝ) 1) (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1) {N M : ℕ} (hρ : 2 ≤ ρ * N) (τ : Fin N → ℤˣ) (x : Fin M → Θ × (Fin N → ℝ)) :
    Real.log (∑ σ : overlapSlice[N, τ, s - ρ, s + ρ],
        Real.exp (∑ i, teacherEnergy[N, f, τ] σ.val (x i))) ≤
      Real.log (∑ σ : overlapSlice[N, τ, s, s + 2 / N],
        Real.exp (∑ i, teacherEnergy[N, f, τ] σ.val (x i))) +
          (N * (ρ * (1 - Real.log ρ)) +
            2 * L * (√M * √ρ) * ‖Matrix.of fun i => (x i).2‖) := by
  have hN : N ≠ 0 := by
    rintro rfl
    norm_num at hρ
  have hN' : (0 : ℝ) < N := by positivity
  choose φ hφ hφd using fun σ : overlapSlice[N, τ, s - ρ, s + ρ] =>
    exists_hammingDist_le_overlap_mem_Icc hN hs hρ τ (σ := σ.val)
      (abs_le.2 ⟨by linarith [σ.property.1], by linarith [σ.property.2]⟩)
  have : Nonempty overlapSlice[N, τ, s - ρ, s + ρ] := by
    obtain ⟨σ, hσ⟩ := exists_overlap_mem_Icc hN τ hs
    refine ⟨σ, by linarith [hσ.1], hσ.2.trans ?_⟩
    have := (div_le_iff₀ hN').2 hρ
    linarith
  refine log_sum_exp_le_add_of_card_fiber_le
    (φ := fun σ => (⟨φ σ, hφ σ⟩ : overlapSlice[N, τ, s, s + 2 / N])) (fun σ' => ?_) fun σ => ?_
  · have h := Nat.hammingBallVolume_le_exp 2 hρ0 hρ1
      (Nat.floor_le (by positivity : 0 ≤ ρ * (N : ℝ)))
    have hc := TauCeti.card_hammingBall σ'.val ⌊ρ * N⌋₊
    rw [Fintype.card_fin, Fintype.card_units_int] at hc
    rw [← hc] at h
    norm_num at h
    refine le_trans (Nat.cast_le.2 ?_) h
    rw [← Fintype.card_coe]
    refine Fintype.card_le_of_injective (fun σ => ⟨σ.val.val, ?_⟩) fun σ₁ σ₂ h =>
      Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_floor ?_⟩
    rw [hammingDist_comm, ← congrArg Subtype.val σ.property]
    exact hφd σ.val
  · have h := (abs_le.1 (abs_sum_teacherEnergy_sub_le hL0 hL τ σ.val (φ σ) (hφd σ) x)).2
    rw [mul_div_cancel_right₀ _ hN'.ne'] at h
    exact sub_le_iff_le_add'.1 h

section Integral

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {f : Θ → ℝ → ℝ → ℝ} {B : ℝ}

/-- The energy of a bounded activation is integrable. -/
theorem integrable_sum_teacherEnergy (hf : Measurable fun p : Θ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
    (hB : ∀ θ z y, |f θ z y| ≤ B) {N : ℕ} (M : ℕ) (τ σ : Fin N → ℤˣ) :
    Integrable (fun x : Fin M → Θ × (Fin N → ℝ) => ∑ i, teacherEnergy[N, f, τ] σ (x i))
      (Measure.pi fun _ => typedPatternLaw[ν, N]) :=
  integrable_finsetSum _ fun i _ => .of_bound (((measurable_teacherEnergy hf τ σ).comp
    (measurable_pi_apply i)).aestronglyMeasurable) B (.of_forall fun _ => hB _ _ _)

/-- The mean free energy with the weight `2 ^ (-N)` and the mean of `log ∑ exp`. -/
theorem integral_isingPatternFreeEnergy_teacher_eq
    (hf : Measurable fun p : Θ × ℝ × ℝ => f p.1 p.2.1 p.2.2) (hB : ∀ θ z y, |f θ z y| ≤ B) {N M : ℕ}
    (τ : Fin N → ℤˣ) :
    ∫ x, isingPatternFreeEnergy teacherEnergy[N, f, τ] x
        ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) =
      (∫ x, Real.log (∑ σ, Real.exp (∑ i, teacherEnergy[N, f, τ] σ (x i)))
        ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])) - N * Real.log 2 := by
  simp only [isingPatternFreeEnergy_eq_log_sum_exp, add_comm (-Real.log (2 ^ N)),
    Finset.log_sum_exp_add_const _ Finset.univ_nonempty]
  rw [integral_add (integrable_log_sum_exp fun σ => integrable_sum_teacherEnergy hf hB M τ σ)
    (integrable_const _), Real.log_pow, sub_eq_add_neg]
  simp only [integral_const, probReal_univ, one_smul]

/-- The free energy of the configurations with an overlap in a set, with an additional energy
`e σ` that does not depend on the patterns, is a measurable function of the patterns. -/
theorem measurable_log_sum_exp_add_mem (hf : Measurable fun p : Θ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
    {N M : ℕ} (τ : Fin N → ℤˣ) (I : Set ℝ) [DecidablePred (· ∈ I)]
    (e : (Fin N → ℤˣ) → ℝ) :
    Measurable fun x : Fin M → Θ × (Fin N → ℝ) => Real.log (
      ∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I},
        Real.exp (e σ.val + ∑ i, teacherEnergy[N, f, τ] σ.val (x i))) :=
  Real.measurable_log.comp (Finset.measurable_sum _ fun σ _ => Real.measurable_exp.comp
    ((Finset.measurable_sum _ fun i _ => (measurable_teacherEnergy hf τ σ.val).comp
      (measurable_pi_apply i)).const_add _))

/-- The free energy of the configurations with an overlap in a set is a measurable function of the
patterns. -/
theorem measurable_log_sum_exp_mem (hf : Measurable fun p : Θ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
    {N M : ℕ} (τ : Fin N → ℤˣ) (I : Set ℝ) [DecidablePred (· ∈ I)] :
    Measurable fun x : Fin M → Θ × (Fin N → ℝ) => Real.log (
      ∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I},
        Real.exp (∑ i, teacherEnergy[N, f, τ] σ.val (x i))) := by
  simpa only [zero_add] using measurable_log_sum_exp_add_mem hf τ I fun _ => 0

/-- **The mean free energy is monotone in the set of the overlaps,** if the smaller set contains an
overlap. The energies need to be integrable only for the configurations with an overlap in the
larger set. -/
theorem integral_log_sum_exp_mem_mono {N M : ℕ} {τ : Fin N → ℤˣ} {I J : Set ℝ}
    [DecidablePred (· ∈ I)] [DecidablePred (· ∈ J)] (hE : ∀ σ : Fin N → ℤˣ, overlap[N, τ, σ] ∈ J →
      Integrable (fun x : Fin M → Θ × (Fin N → ℝ) => ∑ i, teacherEnergy[N, f, τ] σ (x i))
        (Measure.pi fun _ => typedPatternLaw[ν, N])) (hIJ : I ⊆ J)
    [Nonempty {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I}] :
    ∫ x, Real.log (∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I},
        Real.exp (∑ i, teacherEnergy[N, f, τ] σ.val (x i)))
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) ≤
      ∫ x, Real.log (∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ J},
        Real.exp (∑ i, teacherEnergy[N, f, τ] σ.val (x i)))
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) := by
  exact integral_log_sum_exp_comp_le_of_injective
    (H := fun (x : Fin M → Θ × (Fin N → ℝ)) (σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ J}) =>
      ∑ i, teacherEnergy[N, f, τ] σ.val (x i)) (fun σ => hE _ σ.property)
    (ι := fun σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I} => ⟨σ.val, hIJ σ.property⟩)
    fun _ _ h => Subtype.ext (Subtype.mk.inj h)

/-- **The mean free energy near an overlap.** Let `f` be bounded, and Lipschitz in the field of the
configuration with the constant `L`. Then the mean free energy of the configurations with
`|R - s| ≤ ρ` is at most the mean free energy of those with `s ≤ R ≤ s + 2 / N`, up to
`N (ρ (1 - log ρ))` and `32 L √(M ρ (1 + N + M))`. -/
theorem integral_log_sum_exp_window_le_slice
    (hf : Measurable fun p : Θ × ℝ × ℝ => f p.1 p.2.1 p.2.2) (hB : ∀ θ z y, |f θ z y| ≤ B)
    {L s ρ : ℝ} (hL0 : 0 ≤ L) (hL : ∀ θ z y y', |f θ z y - f θ z y'| ≤ L * |y - y'|)
    (hs : s ∈ Icc (-1 : ℝ) 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {N M : ℕ} (hρ : 2 ≤ ρ * N)
    (τ : Fin N → ℤˣ) :
    ∫ x, Real.log (∑ σ : overlapSlice[N, τ, s - ρ, s + ρ],
        Real.exp (∑ i, teacherEnergy[N, f, τ] σ.val (x i)))
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) ≤
      (∫ x, Real.log (∑ σ : overlapSlice[N, τ, s, s + 2 / N],
        Real.exp (∑ i, teacherEnergy[N, f, τ] σ.val (x i)))
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])) +
            (N * (ρ * (1 - Real.log ρ)) + 32 * L * (√M * √ρ) * √(1 + N + M)) := by
  have hT : MeasurePreserving (fun (x : Fin M → Θ × (Fin N → ℝ)) i => (x i).2)
      (Measure.pi fun _ => typedPatternLaw[ν, N])
      (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_snd
  obtain ⟨h1, h2⟩ := integrable_and_integral_l2_opNorm_gaussian_le (ι := Fin N) (κ := Fin M)
  have hI := (hT.integrable_comp h1.aestronglyMeasurable).2 h1
  have h3 := hT.integral_comp_of_aestronglyMeasurable h1.aestronglyMeasurable
  have hE (a b : ℝ) := integrable_log_sum_exp fun σ : overlapSlice[N, τ, a, b] =>
    integrable_sum_teacherEnergy (ν := ν) hf hB M τ σ.val
  have h4 := integral_mono (hE _ _) ((hE _ _).add ((integrable_const _).add (hI.const_mul _)))
    fun x => log_sum_exp_window_le_slice hL0 hL hs hρ0 hρ1 hρ τ x
  refine h4.trans ?_
  rw [integral_add' (hE _ _) ((integrable_const _).add (hI.const_mul _)),
    integral_add' (integrable_const _) (hI.const_mul _)]
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul]
  refine add_le_add_right (add_le_add_right ?_ _) _
  rw [Fintype.card_fin, Fintype.card_fin] at h2
  calc _ ≤ 2 * L * (√M * √ρ) * (16 * √(1 + N + M)) :=
        mul_le_mul_of_nonneg_left (h3.trans_le h2) (by positivity)
    _ = _ := by ring

/-- **The field of the teacher as an independent type,** for the free energy of the configurations
with an overlap in a set. An energy `e σ` that does not depend on the patterns is added. -/
theorem integral_log_sum_exp_add_mem_resampled_eq
    (hf : Measurable fun p : Θ × ℝ × ℝ => f p.1 p.2.1 p.2.2) {N : ℕ} (hN : N ≠ 0) (M : ℕ)
    (τ : Fin N → ℤˣ) (I : Set ℝ) [DecidablePred (· ∈ I)] (e : (Fin N → ℤˣ) → ℝ) :
    ∫ x, Real.log (∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I},
        Real.exp (e σ.val + ∑ i, resampledEnergy[N, f, τ] σ.val (x i)))
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν.prod (gaussianReal 0 1), N]) =
      ∫ x, Real.log (∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I},
        Real.exp (e σ.val + ∑ i, teacherEnergy[N, f, τ] σ.val (x i)))
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) := by
  obtain ⟨T, hT, hTr⟩ := exists_measurePreserving_teacherEnergy_resampled ν hN τ M
  rw [← hT.integral_comp_of_aestronglyMeasurable
    (measurable_log_sum_exp_add_mem hf τ I e).aestronglyMeasurable]
  simp only [hTr]

/-- The field of the teacher as an independent type, without an energy of the overlap. -/
theorem integral_log_sum_exp_mem_resampled_eq
    (hf : Measurable fun p : Θ × ℝ × ℝ => f p.1 p.2.1 p.2.2) {N : ℕ} (hN : N ≠ 0) (M : ℕ)
    (τ : Fin N → ℤˣ) (I : Set ℝ) [DecidablePred (· ∈ I)] :
    ∫ x, Real.log (∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I},
        Real.exp (∑ i, resampledEnergy[N, f, τ] σ.val (x i)))
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν.prod (gaussianReal 0 1), N]) =
      ∫ x, Real.log (∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I},
        Real.exp (∑ i, teacherEnergy[N, f, τ] σ.val (x i)))
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) := by
  simpa only [zero_add] using integral_log_sum_exp_add_mem_resampled_eq hf hN M τ I fun _ => 0

/-- **The free energy of the configurations with an overlap in a set does not depend on the
teacher,** for Gaussian patterns. A function `h` of the overlap is added to the energy. -/
theorem integral_log_sum_exp_add_mem_teacher_eq
    (hf : Measurable fun p : Θ × ℝ × ℝ => f p.1 p.2.1 p.2.2) {N : ℕ} (M : ℕ) (τ τ' : Fin N → ℤˣ)
    (I : Set ℝ) [DecidablePred (· ∈ I)] (h : ℝ → ℝ) :
    ∫ x, Real.log (∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I},
        Real.exp (h overlap[N, τ, σ.val] + ∑ i, teacherEnergy[N, f, τ] σ.val (x i)))
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) =
      ∫ x, Real.log (∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ', σ] ∈ I},
        Real.exp (h overlap[N, τ', σ.val] + ∑ i, teacherEnergy[N, f, τ'] σ.val (x i)))
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) := by
  set r := τ * τ'⁻¹ with hr
  have hτ : τ = r * τ' := by rw [hr, inv_mul_cancel_right]
  have hT : MeasurePreserving
      (fun (x : Fin M → Θ × (Fin N → ℝ)) a => ((x a).1, fun i => ((r i : ℤ) : ℝ) * (x a).2 i))
      (Measure.pi fun _ => typedPatternLaw[ν, N]) (Measure.pi fun _ => typedPatternLaw[ν, N]) :=
    measurePreserving_pi _ _ fun _ => (MeasurePreserving.id ν).prod (by
      simpa only [zsmul_eq_mul] using
        measurePreserving_units_zsmul_pi (fun _ => gaussianReal 0 1) r)
  rw [← hT.integral_comp_of_aestronglyMeasurable
    (measurable_log_sum_exp_add_mem hf τ' I fun σ => h overlap[N, τ', σ]).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun x => congrArg Real.log ?_)
  have ho (σ : Fin N → ℤˣ) : overlap[N, r * τ', r * σ] = overlap[N, τ', σ] := by
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rcases Int.units_eq_one_or (r i) with h | h <;> simp [h]
  refine (Fintype.sum_equiv ((Equiv.mulLeft r).subtypeEquiv fun σ => ?_) _ _ fun σ => ?_).symm
  · rw [hτ, Equiv.coe_mulLeft, ho]
  · simp only [hτ, Equiv.subtypeEquiv_apply, Equiv.coe_mulLeft, patternField_mul, ho]

/-- The free energy of the configurations with an overlap in a set does not depend on the teacher:
the case without an energy of the overlap. -/
theorem integral_log_sum_exp_mem_teacher_eq
    (hf : Measurable fun p : Θ × ℝ × ℝ => f p.1 p.2.1 p.2.2) {N : ℕ} (M : ℕ) (τ τ' : Fin N → ℤˣ)
    (I : Set ℝ) [DecidablePred (· ∈ I)] :
    ∫ x, Real.log (∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I},
        Real.exp (∑ i, teacherEnergy[N, f, τ] σ.val (x i)))
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) =
      ∫ x, Real.log (∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ', σ] ∈ I},
        Real.exp (∑ i, teacherEnergy[N, f, τ'] σ.val (x i)))
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) := by
  simpa only [zero_add] using integral_log_sum_exp_add_mem_teacher_eq hf M τ τ' I fun _ => 0

/-- **Total free energy: the teacher `1` with an independent field.** For every teacher `τ` the mean
free energy with an additional energy `h (R)` of the overlap is the one for the teacher `1`, where
the field of the teacher is an independent type. -/
theorem integral_log_sum_exp_add_overlap_eq
    (hf : Measurable fun p : Θ × ℝ × ℝ => f p.1 p.2.1 p.2.2) {N : ℕ} (hN : N ≠ 0) (M : ℕ)
    (τ : Fin N → ℤˣ) (h : ℝ → ℝ) :
    ∫ x, Real.log (∑ σ, Real.exp (h overlap[N, τ, σ] + ∑ i, teacherEnergy[N, f, τ] σ (x i)))
        ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) =
      ∫ x, Real.log (∑ σ, Real.exp (h overlap[N, (1 : Fin N → ℤˣ), σ] +
        ∑ i, resampledEnergy[N, f, (1 : Fin N → ℤˣ)] σ (x i)))
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν.prod (gaussianReal 0 1), N]) := by
  have h1 := (integral_log_sum_exp_add_mem_teacher_eq (ν := ν) hf M τ 1 univ h).trans
    (integral_log_sum_exp_add_mem_resampled_eq hf hN M 1 univ fun σ =>
      h overlap[N, (1 : Fin N → ℤˣ), σ]).symm
  refine (integral_congr_ae (.of_forall fun x => congrArg Real.log ?_)).trans
    (h1.trans (integral_congr_ae (.of_forall fun x => congrArg Real.log ?_)))
  · exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun _ => mem_univ _) _ _ fun _ => rfl).symm
  · exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun _ => mem_univ _) _ _ fun _ => rfl

end Integral

end SpinGlasses
