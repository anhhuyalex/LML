/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedIncrement
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherSpinIncrement
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.IntegrableFiniteFunctional
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormSubLe
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.TripleProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.FreeEnergyComparison
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RestrictedReplicas
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.SpinIncrement
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherResidualField
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.RotationIncrement
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.CovarianceDependence
import LeanMachineLearning.SpinGlasses.Basic

/-!
# A lower bound for the increment of the free energy for one more spin, with a teacher

The perceptron with a teacher `τ` has the energy `∑ a, f (t a) (g a σ) + U σ`. Here `t a` are random
types, `g a σ` is the residual field of the pattern `a`, and `U` is an additional random energy that
is independent of the patterns. The configurations are those with `|m σ| < 1`, where `m σ` is the
overlap with the teacher. This file bounds the increment of the free energy for one more spin from
below by the free energy of a linear energy on the configurations with `|m σ| ≤ ρ < 1`.

## Main results

* `SpinGlasses.exists_forall_teacher_spin_increment_ge`: the bound for arbitrary random energies and
  fields on a finite set. It combines the restriction to `|m σ| ≤ ρ`
  (`exists_forall_teacher_spin_increment_subtype_le`) with the comparison of the rotated fields and
  the linear energy (`exists_forall_integral_teacher_spin_rotation_le`).
* `SpinGlasses.abs_overlap_sub_overlap_addSpin_le`: one more spin changes an overlap by at most
  `2 / (N + 1)`.
* `SpinGlasses.exists_overlap_mem_Icc`: a configuration with a given overlap with a teacher, up to
  an error of at most `2 / N`.
* `SpinGlasses.integral_comp_rotation_le_integral_comp_residualEnergy`: the change of variables for
  one more spin.
* `SpinGlasses.exists_forall_residualField_spin_increment_ge`: the bound for the perceptron with a
  teacher. The additional energy may depend on the number of spins.
* `SpinGlasses.exists_forall_abs_integral_residualField_replicas_sub_le`: the averages over replicas
  of the system with one more spin are close to those of the linear energy.
* `SpinGlasses.exists_forall_abs_integral_perturbation_add_overlap_snoc_sub_le`: the condition of
  this bound for the additional energy that the proof of the lower bound needs. It is a small
  perturbation plus `N ψ(R)` for the overlap `R` with the teacher.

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

/-- The increments of the energies of the patterns are integrable over the product of the disorder
and the new Gaussian variables. -/
private theorem integrable_sum_rotation_sub {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ} (hB : ∀ θ x, |f θ x| ≤ B) {τ : Ω → Fin M → Θ}
    (hτ : ∀ a, Measurable fun p : Ω × ℝ => f (τ p.1 a) p.2) {b : Ω → Fin M → ℝ} (hb : Measurable b)
    (θ e : ℝ) :
    Integrable (fun p : Ω × (Fin M → ℝ) => ∑ a, (f (τ p.1 a) (Real.cos θ * b p.1 a +
      Real.sin θ * (e * p.2 a)) - f (τ p.1 a) (b p.1 a)))
        (P.prod (Measure.pi fun _ => gaussianReal 0 1)) :=
  integrable_finsetSum _ fun a _ => .of_bound (Measurable.aestronglyMeasurable
    (.sub ((hτ a).comp (g := fun p : Ω × ℝ => f (τ p.1 a) p.2) (by fun_prop :
        Measurable fun p : Ω × (Fin M → ℝ) =>
          (p.1, Real.cos θ * b p.1 a + Real.sin θ * (e * p.2 a))))
      ((hτ a).comp (g := fun p : Ω × ℝ => f (τ p.1 a) p.2)
        (by fun_prop : Measurable fun p : Ω × (Fin M → ℝ) => (p.1, b p.1 a))))) (B + B)
    (.of_forall fun p => (norm_sub_le _ _).trans (add_le_add (hB _ _) (hB _ _)))

/-- **A lower bound for one more spin with a teacher.** The increment of the free energy for all
configurations is at least the increment for the linear energy `B` on the configurations with
`|m σ| ≤ ρ < 1`. The error is a constant times the sum of `e`, which is the root mean square of
`N⁻¹ ∑ a, (f'' - x f') (b a) - c` for the configurations with `|m σ| ≤ ρ`, and of the mean Gibbs
weight of the other configurations. The energy `H`, the fields `b` and the types `τ` are arbitrary
random functions. The new spin may have an energy `q` with `|q| ≤ r`. -/
theorem exists_forall_teacher_spin_increment_ge {R D : ℝ} (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    {r ρ : ℝ} (hr : 0 ≤ r) (hρ : ρ < 1) : ∃ C, 0 ≤ C ∧
      ∀ (N M : ℕ), 2 ≤ (1 - ρ) * N → (M : ℝ) / N ≤ r → ∀ (S : Type*) [Fintype S] [Nonempty S]
        [MeasurableSpace S] [MeasurableSingletonClass S] {Ω : Type*} [MeasurableSpace Ω]
          (P : Measure Ω) [IsProbabilityMeasure P] (τ : Ω → Fin M → Θ) (H : Ω → S → ℝ)
          (q : S × ℤˣ → ℝ) (b : Ω → S → Fin M → ℝ) (m : S → ℝ), (∀ x, |q x| ≤ r) →
          (∀ σ, |m σ| < 1) → (∀ σ, Integrable (fun z => H z σ) P) →
          (∀ a, Measurable fun p : Ω × ℝ => f (τ p.1 a) p.2) → (∀ σ, Measurable fun z => b z σ) →
          ∀ c, |c| ≤ r → ∀ w : S × ℤˣ → ℝ, (∀ x, w x =
            (1 - ((x.2 : ℤ) : ℝ) * m x.1) / (√(N + 1) * √(1 - m x.1 ^ 2))) →
          ∀ A B : Ω × (Fin M → ℝ) → S × ℤˣ → ℝ,
            (∀ p x, A p x = ∑ a, (f (τ p.1 a) (Real.cos (Real.arctan (w x)) * b p.1 x.1 a +
              Real.sin (Real.arctan (w x)) * (((x.2 : ℤ) : ℝ) * p.2 a)) -
                f (τ p.1 a) (b p.1 x.1 a))) →
            (∀ p x, B p x = (((x.2 : ℤ) : ℝ) - m x.1) / (√(N + 1) * √(1 - m x.1 ^ 2)) *
              ((fun a => deriv (f (τ p.1 a)) (b p.1 x.1 a)) ⬝ᵥ p.2) + N * w x ^ 2 * c / 2) →
          ∀ e, e = √(∫ z, ∫ σ : {σ // |m σ| ≤ ρ}, ((N : ℝ)⁻¹ * ∑ a,
            (deriv (deriv (f (τ z a))) (b z σ a) - b z σ a * deriv (f (τ z a)) (b z σ a)) - c) ^ 2
              ∂(Measure.count.tilted fun σ : {σ // |m σ| ≤ ρ} => H z σ) ∂P + (N : ℝ)⁻¹) →
      ∫ z, ∫ t, Real.log (∑ x : {σ // |m σ| ≤ ρ} × ℤˣ,
            Real.exp (H z x.1 + q (x.1, x.2) + B (z, t) (x.1, x.2)))
              ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) ∂P -
          ∫ z, Real.log (∑ σ : {σ // |m σ| ≤ ρ}, Real.exp (H z σ)) ∂P -
            C * (e + ∫ z, (Measure.count.tilted (H z)).real {σ | ¬ |m σ| ≤ ρ} ∂P) ≤
        ∫ z, ∫ t, Real.log (∑ x : S × ℤˣ, Real.exp (H z x.1 + q x + A (z, t) x))
            ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) ∂P -
          ∫ z, Real.log (∑ σ, Real.exp (H z σ)) ∂P := by
  obtain ⟨C₁, hC₁, h₁⟩ :=
    exists_forall_integral_teacher_spin_rotation_le.{_, _, _, 0} hf hR hD r hρ
  obtain ⟨C₂, hC₂, h₂⟩ := exists_forall_teacher_spin_increment_subtype_le hf hR hD hr hρ
  obtain ⟨K, -, -, hK, -⟩ :=
    exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  refine ⟨C₁ + C₂, by positivity, fun N M hN hMN S _ _ _ _ Ω _ P _ τ H q b m hq hm hHi hτ hbm c hc
    w hw A B hA hB e he => ?_⟩
  set γ := Measure.pi fun _ : Fin M => gaussianReal 0 1
  have he0 : 0 ≤ e := he ▸ Real.sqrt_nonneg _
  have hE (x : S × ℤˣ) : Integrable (fun p => H p.1 x.1 + q x + A p x) (P.prod γ) := by
    simp only [hA]
    exact (((hHi x.1).add (integrable_const _)).comp_fst γ).add
      (integrable_sum_rotation_sub hK hτ (hbm x.1) _ _)
  have hG := integrable_real_count_tilted (fun σ => (hHi σ).aemeasurable) {σ | ¬ |m σ| ≤ ρ}
  have hG0 : 0 ≤ ∫ z, (Measure.count.tilted (H z)).real {σ | ¬ |m σ| ≤ ρ} ∂P :=
    integral_nonneg fun _ => ENNReal.toReal_nonneg
  -- the restriction to the configurations with `|m σ| ≤ ρ`
  have hI₁ := (integrable_log_sum_exp hE).integral_prod_left
  have hI₂ := (integrable_log_sum_exp fun x : {σ // |m σ| ≤ ρ} × ℤˣ =>
    hE (x.1, x.2)).integral_prod_left
  have hL₁ := integrable_log_sum_exp hHi
  have hL₂ := integrable_log_sum_exp fun σ : {σ // |m σ| ≤ ρ} => hHi σ
  have k₂ := integral_mono ((hI₂.sub hL₂).sub (hG.const_mul C₂)) (hI₁.sub hL₁) fun z =>
    h₂ N M hN hMN S (τ z) (H z) q (b z) m hq hm w hw (fun t => A (z, t)) fun t x => hA (z, t) x
  rw [integral_sub' (hI₂.sub hL₂) (hG.const_mul C₂), integral_sub' hI₂ hL₂, integral_sub' hI₁ hL₁,
    integral_const_mul] at k₂
  -- the linear energy
  have k₁ : ∫ z, ∫ t, Real.log (∑ x : {σ // |m σ| ≤ ρ} × ℤˣ,
        Real.exp (H z x.1 + q (x.1, x.2) + B (z, t) (x.1, x.2))) ∂γ ∂P -
      ∫ z, ∫ t, Real.log (∑ x : {σ // |m σ| ≤ ρ} × ℤˣ,
        Real.exp (H z x.1 + q (x.1, x.2) + A (z, t) (x.1, x.2))) ∂γ ∂P ≤ C₁ * e := by
    cases isEmpty_or_nonempty {σ // |m σ| ≤ ρ}
    · simpa using mul_nonneg hC₁ he0
    · exact (le_abs_self _).trans (h₁ N M hN hMN {σ // |m σ| ≤ ρ} P τ (fun z σ => H z σ)
        (fun x => q (x.1, x.2)) (fun z σ => b z σ) (fun σ => m σ) (fun x => hq _)
        (fun σ => σ.property) (fun σ => hHi σ) hτ (fun σ => hbm σ) c hc (fun x => w (x.1, x.2))
        (fun x => hw _)
        (fun p x => A p (x.1, x.2)) (fun p x => B p (x.1, x.2)) (fun p x => hA p _)
        (fun p x => hB p _) e he).1
  linarith [mul_nonneg hC₁ hG0, mul_nonneg hC₂ he0]

/-- The configurations that are different from the teacher `τ` and from `-τ`. -/
scoped notation "nonTeacher[" N ", " τ "]" => {σ : Fin N → ℤˣ // |overlap[N, τ, σ]| < 1}

/-- The configurations whose overlap with the teacher `τ` is in `[-ρ, ρ]`, as a subset of those that
are not `± τ`. -/
scoped notation "awayTeacher[" N ", " τ ", " ρ "]" =>
  {σ : nonTeacher[N, τ] // |overlap[N, τ, σ.val]| ≤ ρ}

/-- The configuration `σ` with one more spin `e` at the end. -/
scoped notation "addSpin[" σ ", " e "]" => Fin.snoc (α := fun _ => ℤˣ) σ e

/-- The energy of the patterns `x` at the configuration `σ`: the sum of `f` of the residual
fields. -/
scoped notation "residualEnergy[" N ", " f ", " τ ", " x ", " σ "]" =>
  ∑ a, f (Prod.fst (x a)) residualField[N, τ, overlap[N, τ, σ], σ, Prod.snd (x a)]

/-- If `|f| ≤ K`, then the energy of `M` patterns is at most `M K` in absolute value. -/
theorem abs_residualEnergy_le {K : ℝ} (hK : ∀ θ x, |f θ x| ≤ K) {N M : ℕ} (τ σ : Fin N → ℤˣ)
    (z : Fin M → Θ × (Fin N → ℝ)) : |residualEnergy[N, f, τ, z, σ]| ≤ M * K :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ K fun _ _ => hK _ _).trans_eq (by simp))

/-- The logarithm of the number of configurations different from `± τ` is at most `N log 2`. -/
theorem log_card_nonTeacher_le {N : ℕ} (τ : Fin N → ℤˣ) :
    Real.log (Fintype.card nonTeacher[N, τ]) ≤ N * Real.log 2 := by
  rcases isEmpty_or_nonempty nonTeacher[N, τ] with _ | _
  · rw [Fintype.card_eq_zero, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg N.cast_nonneg (Real.log_nonneg one_le_two)
  · have h := log_card_spin_configurations (ι := Fin N)
    rw [Fintype.card_fin] at h
    exact (Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos)
      (Nat.cast_le.2 (Fintype.card_subtype_le _))).trans_eq h

/-- The energy of the patterns is integrable. -/
theorem integrable_residualEnergy [MeasurableSpace Θ] (hf : Measurable (uncurry f))
    {K : ℝ} (hK : ∀ θ x, |f θ x| ≤ K) (ν : Measure Θ) [IsProbabilityMeasure ν] {N : ℕ} (M : ℕ)
    (τ σ : Fin N → ℤˣ) : Integrable (fun z : Fin M → Θ × (Fin N → ℝ) =>
      residualEnergy[N, f, τ, z, σ]) (Measure.pi fun _ => typedPatternLaw[ν, N]) :=
  integrable_finsetSum _ fun a _ => .of_bound (hf.comp (g := uncurry f) (by fun_prop :
    Measurable fun z : Fin M → Θ × (Fin N → ℝ) => ((z a).1, residualField[N, τ,
      overlap[N, τ, σ], σ, (z a).2]))).aestronglyMeasurable K (.of_forall fun _ => hK _ _)

/-- The energy of the patterns plus an independent random energy is integrable. -/
theorem integrable_residualEnergy_add [MeasurableSpace Θ] (hf : Measurable (uncurry f))
    {K : ℝ} (hK : ∀ θ x, |f θ x| ≤ K) (ν : Measure Θ) [IsProbabilityMeasure ν] {N : ℕ} (M : ℕ)
    (τ σ : Fin N → ℤˣ) {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {u : Ω → ℝ} (hu : Integrable u Q) :
    Integrable (fun z : (Fin M → Θ × (Fin N → ℝ)) × Ω => residualEnergy[N, f, τ, z.1, σ] + u z.2)
      ((Measure.pi fun _ => typedPatternLaw[ν, N]).prod Q) :=
  ((integrable_residualEnergy hf hK ν M τ σ).comp_fst _).add (hu.comp_snd _)

/-- The energy of the rotated residual fields is integrable. -/
private theorem integrable_rotatedEnergy [MeasurableSpace Θ] (hf : Measurable (uncurry f))
    {K : ℝ} (hK : ∀ θ x, |f θ x| ≤ K) (ν : Measure Θ) [IsProbabilityMeasure ν] {N : ℕ} (M : ℕ)
    (τ σ : Fin N → ℤˣ) (θ e : ℝ) :
    Integrable (fun p : (Fin M → Θ × (Fin N → ℝ)) × (Fin M → ℝ) => ∑ a, f (p.1 a).1
      (Real.cos θ * residualField[N, τ, overlap[N, τ, σ], σ, (p.1 a).2] +
        Real.sin θ * (e * p.2 a)))
      ((Measure.pi fun _ => typedPatternLaw[ν, N]).prod (Measure.pi fun _ => gaussianReal 0 1)) :=
  integrable_finsetSum _ fun a _ => .of_bound (hf.comp (g := uncurry f) (by fun_prop :
    Measurable fun p : (Fin M → Θ × (Fin N → ℝ)) × (Fin M → ℝ) => ((p.1 a).1,
      Real.cos θ * residualField[N, τ, overlap[N, τ, σ], σ, (p.1 a).2] +
        Real.sin θ * (e * p.2 a)))).aestronglyMeasurable K (.of_forall fun _ => hK _ _)

/-- The product of a sign with the square of another sign. -/
theorem cast_units_mul_mul_self (e z : ℤˣ) :
    (((e * z : ℤˣ) : ℤ) : ℝ) * ((z : ℤ) : ℝ) = ((e : ℤ) : ℝ) := by
  rcases Int.units_eq_one_or z with rfl | rfl <;> simp

/-- The overlap with the teacher after one more spin. -/
private theorem succ_mul_overlap_addSpin {N : ℕ} (τ σ : Fin N → ℤˣ) (z₀ z : ℤˣ) :
    (N + 1) * overlap[N + 1, addSpin[τ, z₀], addSpin[σ, z]] =
      N * overlap[N, τ, σ] + ((z : ℤ) : ℝ) * ((z₀ : ℤ) : ℝ) := by
  rw [overlap_snoc, mul_div_cancel₀ _ (by positivity), mul_comm ((z₀ : ℤ) : ℝ)]

/-- One more spin changes the overlap by at most `2 / (N + 1)`. -/
theorem abs_overlap_sub_overlap_addSpin_le {N : ℕ} (τ σ : Fin N → ℤˣ) (z₀ z : ℤˣ) :
    |overlap[N, τ, σ] - overlap[N + 1, addSpin[τ, z₀], addSpin[σ, z]]| ≤ 2 * ((N : ℝ) + 1)⁻¹ := by
  have hN : (0 : ℝ) < N + 1 := by positivity
  have h1 : overlap[N, τ, σ] - overlap[N + 1, addSpin[τ, z₀], addSpin[σ, z]] =
      (overlap[N, τ, σ] - (((z * z₀ : ℤˣ) : ℤ) : ℝ)) * ((N : ℝ) + 1)⁻¹ := by
    have h2 := succ_mul_overlap_addSpin τ σ z₀ z
    rw [← div_eq_mul_inv, eq_div_iff hN.ne', Units.val_mul, Int.cast_mul]
    linear_combination -h2
  rw [h1, abs_mul, abs_of_pos (inv_pos.2 hN)]
  refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (inv_pos.2 hN).le
  exact (add_le_add (abs_inv_mul_units_dotProduct_le_one (by simp) _ _)
    (Int.abs_units_cast_le_one _)).trans_eq one_add_one_eq_two

/-- For every teacher and every `s ∈ [-1, 1]` there is a configuration whose overlap with the
teacher is in `[s, s + 2 / N]`: change `⌊N (1 - s) / 2⌋` spins of the teacher. -/
theorem exists_overlap_mem_Icc {N : ℕ} (hN : N ≠ 0) (τ : Fin N → ℤˣ) {s : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ σ : Fin N → ℤˣ, overlap[N, τ, σ] ∈ Set.Icc s (s + 2 / N) := by
  have hN' : (0 : ℝ) < N := by positivity
  have h0 : 0 ≤ N * (1 - s) / 2 := div_nonneg (mul_nonneg hN'.le (sub_nonneg.2 hs.2)) two_pos.le
  set k := ⌊N * (1 - s) / 2⌋₊
  have hk1 : (k : ℝ) ≤ N * (1 - s) / 2 := Nat.floor_le h0
  have hk2 : N * (1 - s) / 2 < k + 1 := Nat.lt_floor_add_one _
  have hkN : k ≤ N := Nat.cast_le.1 (hk1.trans (by nlinarith [hs.1]))
  refine ⟨fun j => τ j * if (j : ℕ) < k then -1 else 1, ?_⟩
  have h : (fun j => ((τ j : ℤ) : ℝ)) ⬝ᵥ (fun j => (((τ j * if (j : ℕ) < k then -1 else 1 : ℤˣ) :
      ℤ) : ℝ)) = N - 2 * k := by
    have h1 (j : Fin N) : ((τ j : ℤ) : ℝ) * (((τ j * if (j : ℕ) < k then -1 else 1 : ℤˣ) :
        ℤ) : ℝ) = 1 - 2 * if (j : ℕ) < k then 1 else 0 := by
      have h2 : ((τ j : ℤ) : ℝ) * ((τ j : ℤ) : ℝ) = 1 := by
        exact_mod_cast Int.units_coe_mul_self (τ j)
      split_ifs <;> push_cast
      · linear_combination -h2
      · linear_combination h2
    simp only [dotProduct, h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right hkN]
  have h3 : (N : ℝ)⁻¹ * (N - 2 * k) = s + 2 / N * (N * (1 - s) / 2 - k) := by field_simp; ring
  rw [h, h3]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.2 hk1)),
    add_le_add_right (mul_le_of_le_one_right (by positivity) (by linarith)) s⟩

/-- A configuration that is not `±τ` stays different from `±` the teacher if a spin is added. -/
theorem abs_overlap_snoc_lt_one {N : ℕ} (hN : N ≠ 0) (τ : Fin N → ℤˣ) (z₀ e : ℤˣ)
    {σ : Fin N → ℤˣ} (hσ : |overlap[N, τ, σ]| < 1) :
    |overlap[N + 1, addSpin[τ, z₀], addSpin[σ, e * z₀]]| < 1 := by
  have hN' : (0 : ℝ) < N := by positivity
  have h := mul_one_sub_abs_overlap_le_snoc (n := N) (s := overlap[N, τ, σ])
    (s' := overlap[N + 1, addSpin[τ, z₀],
      addSpin[σ, e * z₀]])
    (e := ((e : ℤ) : ℝ)) hN'.le (by rcases Int.units_eq_one_or e with h | h <;> simp [h]) (by
      rw [succ_mul_overlap_addSpin, cast_units_mul_mul_self])
  have h1 : 0 < N * (1 - |overlap[N, τ, σ]|) := mul_pos hN' (sub_pos.2 hσ)
  exact sub_pos.1 (pos_of_mul_pos_right (h1.trans_le h) (by positivity))

/-- The configurations `(σ, ε z₀)` for `σ` different from `±τ` are different from `±` the teacher
with one more spin. -/
theorem exists_injective_nonTeacher_addSpin {N : ℕ} (hN : N ≠ 0) (τ : Fin N → ℤˣ) (z₀ : ℤˣ) :
    ∃ ι : nonTeacher[N, τ] × ℤˣ → nonTeacher[N + 1, addSpin[τ, z₀]], Injective ι ∧
      ∀ x, (ι x).val = addSpin[x.1.val, x.2 * z₀] := by
  refine ⟨fun x => ⟨addSpin[x.1.val, x.2 * z₀], abs_overlap_snoc_lt_one hN τ z₀ x.2 x.1.property⟩,
    fun x y h => ?_, fun _ => rfl⟩
  have h1 := Fin.snoc_injective2 (α := fun _ => ℤˣ) (Subtype.ext_iff.1 h)
  exact Prod.ext (Subtype.ext h1.1) (mul_right_cancel h1.2)

/-- The configurations `(σ, ε z₀)` with `|m σ| ≤ ρ` in the system with one more spin: they are all
configurations whose first `N` spins have an overlap of at most `ρ`. -/
theorem exists_injective_awayTeacher_addSpin {N : ℕ} (hN : N ≠ 0) (τ : Fin N → ℤˣ) (z₀ : ℤˣ)
    {ρ : ℝ} (hρ : ρ < 1) : ∃ ι : awayTeacher[N, τ, ρ] × ℤˣ → nonTeacher[N + 1, addSpin[τ, z₀]],
      Injective ι ∧ (∀ x, (ι x).val = addSpin[x.1.val.val, x.2 * z₀]) ∧
        (Set.range ι)ᶜ = {σ | ¬ |overlap[N, τ, fun i => σ.val i.castSucc]| ≤ ρ} := by
  obtain ⟨ι, hι, hιv⟩ := exists_injective_nonTeacher_addSpin hN τ z₀
  refine ⟨ι ∘ Prod.map Subtype.val id, hι.comp (Subtype.val_injective.prodMap injective_id),
    fun x => hιv _, Set.ext fun σ => not_congr ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨x, rfl⟩
    simpa only [comp_apply, hιv, Prod.map_fst, Fin.snoc_castSucc] using x.1.property
  · refine ⟨(⟨⟨fun i => σ.val i.castSucc, h.trans_lt hρ⟩, h⟩, σ.val (Fin.last N) * z₀),
      Subtype.ext ?_⟩
    simp only [comp_apply, hιv, Prod.map_fst, Prod.map_snd, id_eq, mul_assoc, Int.units_mul_self,
      mul_one]
    exact Fin.snoc_init_self σ.val

/-- If `2 ≤ ρ N` and `ρ < 1`, some configurations have an overlap in `[-ρ, ρ]` with the teacher. -/
theorem nonempty_awayTeacher {N : ℕ} {ρ : ℝ} (hN : 2 ≤ ρ * N) (hρ : ρ < 1) (τ : Fin N → ℤˣ) :
    Nonempty awayTeacher[N, τ, ρ] := by
  have hN0 : N ≠ 0 := by rintro rfl; norm_num at hN
  obtain ⟨σ, h0, h1⟩ := exists_overlap_mem_Icc hN0 τ (s := 0) (by simp)
  have h2 : |overlap[N, τ, σ]| ≤ ρ := by
    rw [abs_of_nonneg h0]
    exact h1.trans ((zero_add _).trans_le ((div_le_iff₀ (by positivity)).2 hN))
  exact ⟨⟨⟨σ, h2.trans_lt hρ⟩, h2⟩⟩

/-- For at least four spins there are configurations other than `±` the teacher. -/
theorem nonempty_nonTeacher_of_four_le {N : ℕ} (hN : 4 ≤ N) (τ : Fin N → ℤˣ) :
    Nonempty nonTeacher[N, τ] :=
  (nonempty_awayTeacher (ρ := 1 / 2) (by
    have : (4 : ℝ) ≤ N := by exact_mod_cast hN
    linarith) (by norm_num) τ).map Subtype.val

/-- **The change of variables for one more spin with a teacher.** Let `Ψ` be a functional of the
energies of the configurations `(σ x, ε x z₀)`, `x ∈ X`, of the system with `N + 1` spins, where
`z₀` is the new spin of the teacher. The mean of `Ψ` for this system is at least the mean of `Ψ` for
the rotated fields of the system with `N` spins, if the additional energy `U'` is replaced by `U`.
The error `η` bounds the effect of this replacement for every energy `h` that is independent of `U`
and `U'`. The functional grows at most linearly. -/
theorem integral_comp_rotation_le_integral_comp_residualEnergy [MeasurableSpace Θ]
    (hf : Measurable (uncurry f)) {K : ℝ} (hK : ∀ θ x, |f θ x| ≤ K) {N : ℕ} (hN : N ≠ 0) (M : ℕ)
    (τ : Fin N → ℤˣ) (z₀ : ℤˣ) (ν : Measure Θ) [IsProbabilityMeasure ν]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {Q' : Measure Ω'} [IsProbabilityMeasure Q'] {X : Type*} [Fintype X] {σ : X → Fin N → ℤˣ}
    (hσ : ∀ x, |overlap[N, τ, σ x]| < 1) (ε : X → ℤˣ) {U : Ω → X → ℝ} {U' : Ω' → X → ℝ}
    (hU : ∀ x, Integrable (fun z => U z x) Q) (hU' : ∀ x, Integrable (fun z => U' z x) Q')
    {Ψ : (X → ℝ) → ℝ} (hΨ : Measurable Ψ) {c : ℝ} (hΨc : ∀ h, |Ψ h| ≤ c + ∑ x, |h x|) {η : ℝ}
    (hη : ∀ h : X → ℝ, ∫ z, Ψ (fun x => U z x + h x) ∂Q ≤ ∫ z, Ψ (fun x => U' z x + h x) ∂Q' + η)
    {w : X → ℝ} (hw : ∀ x, w x = (1 - ((ε x : ℤ) : ℝ) * overlap[N, τ, σ x]) /
      (√(N + 1) * √(1 - overlap[N, τ, σ x] ^ 2))) :
    ∫ z, ∫ t, Ψ (fun x => U z.2 x + ∑ a, f (z.1 a).1 (Real.cos (Real.arctan (w x)) *
          residualField[N, τ, overlap[N, τ, σ x], σ x, (z.1 a).2] +
            Real.sin (Real.arctan (w x)) * (((ε x : ℤ) : ℝ) * t a)))
        ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1)
        ∂((Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]).prod Q) - η ≤
      ∫ z, Ψ (fun x => residualEnergy[N + 1, f, addSpin[τ, z₀], z.1, addSpin[σ x, ε x * z₀]] +
        U' z.2 x) ∂((Measure.pi fun _ : Fin M => typedPatternLaw[ν, N + 1]).prod Q') := by
  set γ := Measure.pi fun _ : Fin M => gaussianReal 0 1
  obtain ⟨T, hT, hTr⟩ := exists_measurePreserving_typed_residualField_snoc hN τ z₀ ν M
  -- the energy of the rotated fields
  set k : ((Fin M → Θ × (Fin N → ℝ)) × (Fin M → ℝ)) → X → ℝ := fun p x =>
    ∑ a, f (p.1 a).1 (Real.cos (Real.arctan (w x)) *
      residualField[N, τ, overlap[N, τ, σ x], σ x, (p.1 a).2] +
        Real.sin (Real.arctan (w x)) * (((ε x : ℤ) : ℝ) * p.2 a)) with hk
  have hki (x : X) : Integrable (fun p => k p x)
      ((Measure.pi fun _ => typedPatternLaw[ν, N]).prod γ) :=
    integrable_rotatedEnergy hf hK ν M τ (σ x) _ _
  have hE (x : X) (p) :
      residualEnergy[N + 1, f, addSpin[τ, z₀], T p, addSpin[σ x, ε x * z₀]] = k p x := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(hTr p a).1, (hTr p a).2 (σ x) (ε x * z₀) _ _ (w x) rfl
      ((sq_lt_one_iff_abs_lt_one _).2 (hσ x)) (succ_mul_overlap_addSpin _ _ _ _)
      (by rw [cast_units_mul_mul_self, hw]), cast_units_mul_mul_self]
  have hI := integrable_comp_of_norm_le_add_sum_norm hΨ.stronglyMeasurable hΨc fun x =>
    integrable_residualEnergy_add hf hK ν M addSpin[τ, z₀] addSpin[σ x, ε x * z₀] (hU' x)
  have h1 : Integrable (fun p : ((Fin M → Θ × (Fin N → ℝ)) × (Fin M → ℝ)) × Ω =>
      Ψ fun x => U p.2 x + k p.1 x) (((Measure.pi fun _ => typedPatternLaw[ν, N]).prod γ).prod Q) :=
    integrable_comp_of_norm_le_add_sum_norm hΨ.stronglyMeasurable hΨc fun x =>
    ((hU x).comp_snd ((Measure.pi fun _ => typedPatternLaw[ν, N]).prod γ)).add
      ((hki x).comp_fst Q)
  have h2 : Integrable (fun p : ((Fin M → Θ × (Fin N → ℝ)) × (Fin M → ℝ)) × Ω' =>
      Ψ fun x => U' p.2 x + k p.1 x)
      (((Measure.pi fun _ => typedPatternLaw[ν, N]).prod γ).prod Q') :=
    integrable_comp_of_norm_le_add_sum_norm hΨ.stronglyMeasurable hΨc fun x =>
    ((hU' x).comp_snd ((Measure.pi fun _ => typedPatternLaw[ν, N]).prod γ)).add
      ((hki x).comp_fst Q')
  -- the system with one more spin, in the new variables
  have h3 : ∫ z, Ψ (fun x => residualEnergy[N + 1, f, addSpin[τ, z₀], z.1,
        addSpin[σ x, ε x * z₀]] + U' z.2 x)
          ∂((Measure.pi fun _ : Fin M => typedPatternLaw[ν, N + 1]).prod Q') =
      ∫ p, ∫ z, Ψ (fun x => U' z x + k p x) ∂Q'
        ∂((Measure.pi fun _ => typedPatternLaw[ν, N]).prod γ) := by
    rw [integral_prod _ hI, ← hT.map_eq, integral_map hT.aemeasurable
      (by rw [hT.map_eq]; exact hI.integral_prod_left.aestronglyMeasurable)]
    simp only [hE, add_comm (k _ _)]
    rfl
  have h4 := integral_mono h1.integral_prod_left
    (h2.integral_prod_left.add (integrable_const η)) fun p => hη (k p)
  rw [← integral_prod _ h1, h1.integral_prod_prod_right_comm,
    integral_add' h2.integral_prod_left (integrable_const η)] at h4
  simp only [integral_const, probReal_univ, one_smul] at h4
  exact sub_le_iff_le_add.2 (h4.trans_eq (by rw [← h3]))

/-- The change of variables for the mean free energy: the system with `N + 1` spins has at least
the mean free energy of the configurations `(σ, ε z₀)`. -/
private theorem integral_rotation_le_integral_log_sum_exp_residualEnergy [MeasurableSpace Θ]
    (hf : Measurable (uncurry f)) {K : ℝ} (hK : ∀ θ x, |f θ x| ≤ K) {N : ℕ} (hN : N ≠ 0) (M : ℕ)
    (τ : Fin N → ℤˣ) (z₀ : ℤˣ) [Nonempty nonTeacher[N, τ]] (ν : Measure Θ) [IsProbabilityMeasure ν]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {Q' : Measure Ω'} [IsProbabilityMeasure Q'] {U : Ω → (Fin N → ℤˣ) → ℝ}
    {U' : Ω' → (Fin (N + 1) → ℤˣ) → ℝ} (hU : ∀ σ, Integrable (fun z => U z σ) Q)
    (hU' : ∀ σ, Integrable (fun z => U' z σ) Q') (q : nonTeacher[N, τ] × ℤˣ → ℝ) {η : ℝ}
    (hη : ∀ h : nonTeacher[N, τ] × ℤˣ → ℝ,
      ∫ z, Real.log (∑ x, Real.exp (U z x.1 + q x + h x)) ∂Q ≤ ∫ z, Real.log (∑ x,
        Real.exp (U' z addSpin[x.1.val, x.2 * z₀] + h x)) ∂Q' + η)
    {w : nonTeacher[N, τ] × ℤˣ → ℝ} (hw : ∀ x, w x =
      (1 - ((x.2 : ℤ) : ℝ) * overlap[N, τ, x.1.val]) /
        (√(N + 1) * √(1 - overlap[N, τ, x.1.val] ^ 2))) :
    ∫ z, ∫ t, Real.log (∑ x : nonTeacher[N, τ] × ℤˣ, Real.exp (U z.2 x.1 + q x +
        ∑ a, f (z.1 a).1 (Real.cos (Real.arctan (w x)) *
          residualField[N, τ, overlap[N, τ, x.1.val], x.1.val, (z.1 a).2] +
            Real.sin (Real.arctan (w x)) * (((x.2 : ℤ) : ℝ) * t a))))
        ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1)
        ∂((Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]).prod Q) - η ≤
      ∫ z, Real.log (∑ σ : nonTeacher[N + 1, addSpin[τ, z₀]],
        Real.exp (residualEnergy[N + 1, f, addSpin[τ, z₀], z.1, σ.val] + U' z.2 σ))
          ∂((Measure.pi fun _ : Fin M => typedPatternLaw[ν, N + 1]).prod Q') := by
  -- the configurations `(σ, ε z₀)` of the system with one more spin
  obtain ⟨ι, hι, hιv⟩ := exists_injective_nonTeacher_addSpin hN τ z₀
  have hI' (σ : nonTeacher[N + 1, addSpin[τ, z₀]]) :=
    integrable_residualEnergy_add hf hK ν M addSpin[τ, z₀] σ.val (hU' σ.val)
  have h0 := integral_log_sum_exp_comp_le_of_injective (ι := ι) hI' hι
  have hΨ : Measurable fun h : nonTeacher[N, τ] × ℤˣ → ℝ => Real.log (∑ x, Real.exp (h x)) := by
    fun_prop
  have hΨc (h : nonTeacher[N, τ] × ℤˣ → ℝ) := abs_log_sum_exp_le_of_forall h fun x =>
    Finset.single_le_sum (f := fun x => |h x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  have hq (x : nonTeacher[N, τ] × ℤˣ) : Integrable (fun z => U z x.1.val + q x) Q :=
    (hU x.1.val).add (integrable_const _)
  have h1 := integral_comp_rotation_le_integral_comp_residualEnergy hf hK hN M τ z₀ ν
    (σ := fun x : nonTeacher[N, τ] × ℤˣ => x.1.val) (fun x => x.1.property) (fun x => x.2)
    (U' := fun z x => U' z addSpin[x.1.val, x.2 * z₀]) hq (fun x => hU' _) hΨ hΨc hη hw
  simp only [hιv] at h0
  exact h1.trans h0

/-- **A lower bound for one more spin in the perceptron with a teacher.** The energy of the system
with `N` spins is `H (x, z) = ∑ a, f (t a) (g a) + U z`, where `t a` are the types and `g a` the
residual fields of the patterns `x`. The additional energies `U` and `U'` of the systems with `N`
and `N + 1` spins are independent of the patterns. In the bound, the new spin `ε` has the energy
`q (σ, ε)` and the linear energy `B`, and only the configurations with overlap `|m σ| ≤ ρ < 1` are
counted. The error has three parts:
* `e` is the root mean square of `N⁻¹ ∑ a, (f'' - x f') (g a) - c`, plus a term of the order
  `N^{-1/2}`;
* the mean Gibbs weight of the configurations with `ρ < |m σ|`;
* `η` is the effect of replacing `U'` by `U + q` in the mean of `log ∑ exp`. -/
theorem exists_forall_residualField_spin_increment_ge [MeasurableSpace Θ] {R D : ℝ}
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    {r ρ : ℝ} (hr : 0 ≤ r) (hρ : ρ < 1) : ∃ C, 0 ≤ C ∧
      ∀ (N M : ℕ), 2 ≤ (1 - ρ) * N → (M : ℝ) / N ≤ r → ∀ (τ : Fin N → ℤˣ) (z₀ : ℤˣ)
        [Nonempty nonTeacher[N, τ]] (ν : Measure Θ) [IsProbabilityMeasure ν] {Ω Ω' : Type*}
        [MeasurableSpace Ω] [MeasurableSpace Ω'] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (Q' : Measure Ω') [IsProbabilityMeasure Q'] (U : Ω → (Fin N → ℤˣ) → ℝ)
        (U' : Ω' → (Fin (N + 1) → ℤˣ) → ℝ), (∀ σ, Integrable (fun z => U z σ) Q) →
        (∀ σ, Integrable (fun z => U' z σ) Q') → ∀ q : nonTeacher[N, τ] × ℤˣ → ℝ,
        (∀ x, |q x| ≤ r) → ∀ η, (∀ h : nonTeacher[N, τ] × ℤˣ → ℝ,
          ∫ z, Real.log (∑ x, Real.exp (U z x.1 + q x + h x)) ∂Q ≤
            ∫ z, Real.log (∑ x, Real.exp (U' z addSpin[x.1.val, x.2 * z₀] + h x)) ∂Q' + η) →
        ∀ c, |c| ≤ r → ∀ w : nonTeacher[N, τ] × ℤˣ → ℝ, (∀ x, w x =
          (1 - ((x.2 : ℤ) : ℝ) * overlap[N, τ, x.1.val]) /
            (√(N + 1) * √(1 - overlap[N, τ, x.1.val] ^ 2))) →
        ∀ H : (Fin M → Θ × (Fin N → ℝ)) × Ω → nonTeacher[N, τ] → ℝ,
          (∀ z σ, H z σ = residualEnergy[N, f, τ, z.1, σ.val] + U z.2 σ) →
        ∀ g : (Fin M → Θ × (Fin N → ℝ)) → nonTeacher[N, τ] → Fin M → ℝ,
          (∀ x σ a, g x σ a = residualField[N, τ, overlap[N, τ, σ.val], σ.val, (x a).2]) →
        ∀ B : ((Fin M → Θ × (Fin N → ℝ)) × Ω) × (Fin M → ℝ) → nonTeacher[N, τ] × ℤˣ → ℝ,
          (∀ p x, B p x = (((x.2 : ℤ) : ℝ) - overlap[N, τ, x.1.val]) /
            (√(N + 1) * √(1 - overlap[N, τ, x.1.val] ^ 2)) *
              ((fun a => deriv (f (p.1.1 a).1) (g p.1.1 x.1 a)) ⬝ᵥ p.2) + N * w x ^ 2 * c / 2) →
        ∀ e, e = √(∫ z, ∫ σ : {σ : nonTeacher[N, τ] // |overlap[N, τ, σ.val]| ≤ ρ}, ((N : ℝ)⁻¹ *
            ∑ a, (deriv (deriv (f (z.1 a).1)) (g z.1 σ a) -
              g z.1 σ a * deriv (f (z.1 a).1) (g z.1 σ a)) - c) ^ 2
                ∂(Measure.count.tilted fun σ : {σ : nonTeacher[N, τ] // |overlap[N, τ, σ.val]| ≤ ρ}
                  => H z σ) ∂((Measure.pi fun _ => typedPatternLaw[ν, N]).prod Q) + (N : ℝ)⁻¹) →
      ∫ z, ∫ t, Real.log (∑ x : {σ : nonTeacher[N, τ] // |overlap[N, τ, σ.val]| ≤ ρ} × ℤˣ,
            Real.exp (H z x.1 + q (x.1, x.2) + B (z, t) (x.1, x.2)))
              ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1)
              ∂((Measure.pi fun _ => typedPatternLaw[ν, N]).prod Q) -
          ∫ z, Real.log (∑ σ : {σ : nonTeacher[N, τ] // |overlap[N, τ, σ.val]| ≤ ρ},
            Real.exp (H z σ)) ∂((Measure.pi fun _ => typedPatternLaw[ν, N]).prod Q) -
          C * (e + ∫ z, (Measure.count.tilted (H z)).real {σ | ¬ |overlap[N, τ, σ.val]| ≤ ρ}
            ∂((Measure.pi fun _ => typedPatternLaw[ν, N]).prod Q)) - η ≤
        ∫ z, Real.log (∑ σ : nonTeacher[N + 1, addSpin[τ, z₀]],
            Real.exp (residualEnergy[N + 1, f, addSpin[τ, z₀], z.1, σ.val] + U' z.2 σ))
              ∂((Measure.pi fun _ : Fin M => typedPatternLaw[ν, N + 1]).prod Q') -
          ∫ z, Real.log (∑ σ, Real.exp (H z σ))
            ∂((Measure.pi fun _ => typedPatternLaw[ν, N]).prod Q) := by
  obtain ⟨C, hC, h⟩ := exists_forall_teacher_spin_increment_ge hf hR hD hr hρ
  obtain ⟨K, -, -, hK, -⟩ :=
    exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  refine ⟨C, hC, fun N M hN hMN τ z₀ _ ν _ Ω Ω' _ _ Q _ Q' _ U U' hU hU' q hq η hη c hc w hw H hH
    g hg B hB e he => ?_⟩
  have hN0 : N ≠ 0 := by rintro rfl; norm_num at hN
  have h1 := integral_rotation_le_integral_log_sum_exp_residualEnergy hfm hK hN0 M τ z₀ ν hU hU' q
    hη hw
  have h2 := h N M hN hMN nonTeacher[N, τ] ((Measure.pi fun _ => typedPatternLaw[ν, N]).prod Q)
    (fun z a => (z.1 a).1) H q (fun z => g z.1) (fun σ => overlap[N, τ, σ.val]) hq
    (fun σ => σ.property)
    (fun σ => by simpa only [hH] using integrable_residualEnergy_add hfm hK ν M τ σ.val (hU σ))
    (fun a => hfm.comp (g := uncurry f) (by fun_prop : Measurable
      fun p : ((Fin M → Θ × (Fin N → ℝ)) × Ω) × ℝ => ((p.1.1 a).1, p.2)))
    (fun σ => measurable_pi_iff.2 fun a => by simp only [hg]; fun_prop) c hc w hw _ B
    (fun _ _ => rfl) hB e he
  have hsum (z : (Fin M → Θ × (Fin N → ℝ)) × Ω) (x : nonTeacher[N, τ] × ℤˣ) (S : ℝ)
      (k : Fin M → ℝ) : H z x.1 + S + ∑ a, (k a - f (z.1 a).1 (g z.1 x.1 a)) =
        U z.2 x.1 + S + ∑ a, k a := by
    rw [hH, Finset.sum_sub_distrib]
    simp only [hg]
    ring
  simp only [hsum] at h2
  simp only [hg] at h2
  linarith

/-- The change of variables for the averages of an observable of replicas. -/
private theorem abs_integral_replicas_residualEnergy_sub_rotation_le [MeasurableSpace Θ]
    (hf : Measurable (uncurry f)) {K₀ : ℝ} (hK₀ : ∀ θ x, |f θ x| ≤ K₀) {N : ℕ} (hN : N ≠ 0) (M : ℕ)
    (τ : Fin N → ℤˣ) (z₀ : ℤˣ) (ν : Measure Θ) [IsProbabilityMeasure ν]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {Q' : Measure Ω'} [IsProbabilityMeasure Q'] {X : Type*} [Finite X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {σ : X → Fin N → ℤˣ}
    (hσ : ∀ x, |overlap[N, τ, σ x]| < 1) (ε : X → ℤˣ) {U : Ω → X → ℝ} {U' : Ω' → X → ℝ}
    (hU : ∀ x, Integrable (fun z => U z x) Q) (hU' : ∀ x, Integrable (fun z => U' z x) Q')
    {K : Type*} [Fintype K] {F : (K → X) → ℝ} {A : ℝ} (hF : ∀ σ, |F σ| ≤ A) {η : ℝ}
    (hη : ∀ h : X → ℝ,
      |∫ z, ∫ σ, F σ ∂(Measure.pi fun _ : K => Measure.count.tilted fun x => U z x + h x) ∂Q -
        ∫ z, ∫ σ, F σ ∂(Measure.pi fun _ : K => Measure.count.tilted fun x => U' z x + h x) ∂Q'| ≤
          η)
    {w : X → ℝ} (hw : ∀ x, w x = (1 - ((ε x : ℤ) : ℝ) * overlap[N, τ, σ x]) /
      (√(N + 1) * √(1 - overlap[N, τ, σ x] ^ 2))) :
    |∫ z, ∫ σ', F σ' ∂(Measure.pi fun _ : K => Measure.count.tilted fun x =>
          residualEnergy[N + 1, f, addSpin[τ, z₀], z.1, addSpin[σ x, ε x * z₀]] + U' z.2 x)
          ∂((Measure.pi fun _ : Fin M => typedPatternLaw[ν, N + 1]).prod Q') -
      ∫ z, ∫ t, ∫ σ', F σ' ∂(Measure.pi fun _ : K => Measure.count.tilted fun x =>
          U z.2 x + ∑ a, f (z.1 a).1 (Real.cos (Real.arctan (w x)) *
            residualField[N, τ, overlap[N, τ, σ x], σ x, (z.1 a).2] +
              Real.sin (Real.arctan (w x)) * (((ε x : ℤ) : ℝ) * t a)))
        ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1)
        ∂((Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]).prod Q)| ≤ η := by
  have := Fintype.ofFinite X
  have hm : Measurable fun h : X → ℝ =>
      ∫ σ, F σ ∂(Measure.pi fun _ : K => Measure.count.tilted h) :=
    measurable_integral_pi_count_tilted (fun x => measurable_pi_apply x) fun _ => measurable_const
  -- the change of variables for the average and for its negative
  have key (s : ℝ) (hs : |s| ≤ 1) := integral_comp_rotation_le_integral_comp_residualEnergy hf hK₀
    hN M τ z₀ ν hσ ε hU hU'
    (Ψ := fun h => s * ∫ σ, F σ ∂(Measure.pi fun _ : K => Measure.count.tilted h))
    (hm.const_mul s) (c := A)
    (fun h => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans
        ((abs_integral_pi_count_tilted_le _ hF).trans
          (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))))
    (η := η) (fun h => by
      rw [integral_const_mul, integral_const_mul, ← sub_le_iff_le_add', ← mul_sub]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (hη h)) hw
  have h1 := key 1 (by simp)
  have h2 := key (-1) (by simp)
  simp only [one_mul, neg_mul, integral_neg] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Replicas of the system with one more spin and a teacher.** Consider the mean average of an
observable `|F| ≤ A` of finitely many replicas of the system with `N + 1` spins, with the notation
of `exists_forall_residualField_spin_increment_ge`. It is close to the average for the energy
`H + q + B` of the configurations `(σ, ε z₀)` with `|m σ| ≤ ρ`. The error has three parts:
* `e` is the root mean square of `N⁻¹ ∑ a, (f'' - x f') (g a) - c`, plus a term of the order
  `N^{-1/2}`;
* the mean Gibbs weight, in the system with `N + 1` spins, of the configurations whose first `N`
  spins have an overlap with `ρ < |m σ|`;
* `η` is the effect of replacing `U'` by `U + q` in the mean average of `F`. -/
theorem exists_forall_abs_integral_residualField_replicas_sub_le [MeasurableSpace Θ] {R D : ℝ}
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (r : ℝ) {ρ : ℝ} (hρ : ρ < 1) : ∃ C, 0 ≤ C ∧
      ∀ (N M : ℕ), 2 ≤ (1 - ρ) * N → (M : ℝ) / N ≤ r → ∀ (τ : Fin N → ℤˣ) (z₀ : ℤˣ)
        [Nonempty {σ : nonTeacher[N, τ] // |overlap[N, τ, σ.val]| ≤ ρ}] (ν : Measure Θ)
        [IsProbabilityMeasure ν] {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
        (Q : Measure Ω) [IsProbabilityMeasure Q] (Q' : Measure Ω') [IsProbabilityMeasure Q']
        (U : Ω → (Fin N → ℤˣ) → ℝ) (U' : Ω' → (Fin (N + 1) → ℤˣ) → ℝ),
        (∀ σ, Integrable (fun z => U z σ) Q) → (∀ σ, Integrable (fun z => U' z σ) Q') →
        ∀ q : {σ : nonTeacher[N, τ] // |overlap[N, τ, σ.val]| ≤ ρ} × ℤˣ → ℝ, (∀ x, |q x| ≤ r) →
        ∀ (K : Type*) [Fintype K] (F : (K → Fin (N + 1) → ℤˣ) → ℝ) (A : ℝ), (∀ σ, |F σ| ≤ A) →
        ∀ η, (∀ h : {σ : nonTeacher[N, τ] // |overlap[N, τ, σ.val]| ≤ ρ} × ℤˣ → ℝ,
          |∫ z, ∫ σ, F (fun k => addSpin[(σ k).1.val.val, (σ k).2 * z₀])
              ∂(Measure.pi fun _ : K => Measure.count.tilted fun x =>
                U z x.1.val + q x + h x) ∂Q -
            ∫ z, ∫ σ, F (fun k => addSpin[(σ k).1.val.val, (σ k).2 * z₀])
              ∂(Measure.pi fun _ : K => Measure.count.tilted fun x =>
                U' z addSpin[x.1.val.val, x.2 * z₀] + h x) ∂Q'| ≤ η) →
        ∀ c, |c| ≤ r → ∀ w : {σ : nonTeacher[N, τ] // |overlap[N, τ, σ.val]| ≤ ρ} × ℤˣ → ℝ,
          (∀ x, w x = (1 - ((x.2 : ℤ) : ℝ) * overlap[N, τ, x.1.val.val]) /
            (√(N + 1) * √(1 - overlap[N, τ, x.1.val.val] ^ 2))) →
        ∀ H : (Fin M → Θ × (Fin N → ℝ)) × Ω →
            {σ : nonTeacher[N, τ] // |overlap[N, τ, σ.val]| ≤ ρ} → ℝ,
          (∀ z σ, H z σ = residualEnergy[N, f, τ, z.1, σ.val.val] + U z.2 σ.val) →
        ∀ H' : (Fin M → Θ × (Fin (N + 1) → ℝ)) × Ω' → nonTeacher[N + 1, addSpin[τ, z₀]] → ℝ,
          (∀ z σ, H' z σ = residualEnergy[N + 1, f, addSpin[τ, z₀], z.1, σ.val] + U' z.2 σ) →
        ∀ g : (Fin M → Θ × (Fin N → ℝ)) →
            {σ : nonTeacher[N, τ] // |overlap[N, τ, σ.val]| ≤ ρ} → Fin M → ℝ,
          (∀ x σ a, g x σ a =
            residualField[N, τ, overlap[N, τ, σ.val.val], σ.val.val, (x a).2]) →
        ∀ B : ((Fin M → Θ × (Fin N → ℝ)) × Ω) × (Fin M → ℝ) →
            {σ : nonTeacher[N, τ] // |overlap[N, τ, σ.val]| ≤ ρ} × ℤˣ → ℝ,
          (∀ p x, B p x = (((x.2 : ℤ) : ℝ) - overlap[N, τ, x.1.val.val]) /
            (√(N + 1) * √(1 - overlap[N, τ, x.1.val.val] ^ 2)) *
              ((fun a => deriv (f (p.1.1 a).1) (g p.1.1 x.1 a)) ⬝ᵥ p.2) + N * w x ^ 2 * c / 2) →
        ∀ e, e = √(∫ z, ∫ σ, ((N : ℝ)⁻¹ * ∑ a, (deriv (deriv (f (z.1 a).1)) (g z.1 σ a) -
              g z.1 σ a * deriv (f (z.1 a).1) (g z.1 σ a)) - c) ^ 2
                ∂(Measure.count.tilted (H z))
                  ∂((Measure.pi fun _ => typedPatternLaw[ν, N]).prod Q) + (N : ℝ)⁻¹) →
      |∫ z, ∫ σ, F (fun k => (σ k).val) ∂(Measure.pi fun _ : K => Measure.count.tilted (H' z))
            ∂((Measure.pi fun _ : Fin M => typedPatternLaw[ν, N + 1]).prod Q') -
          ∫ z, ∫ t, ∫ σ, F (fun k => addSpin[(σ k).1.val.val, (σ k).2 * z₀])
            ∂(Measure.pi fun _ : K => Measure.count.tilted fun x => H z x.1 + q x + B (z, t) x)
              ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1)
              ∂((Measure.pi fun _ => typedPatternLaw[ν, N]).prod Q)| ≤
        2 * A * (Fintype.card K * ∫ z, (Measure.count.tilted (H' z)).real
            {σ | ¬ |overlap[N, τ, fun i => σ.val i.castSucc]| ≤ ρ}
              ∂((Measure.pi fun _ : Fin M => typedPatternLaw[ν, N + 1]).prod Q')) + η +
          A * (Fintype.card K * (4 * (C * e))) := by
  obtain ⟨C, hC, h⟩ := exists_forall_integral_teacher_spin_rotation_le hf hR hD r hρ
  obtain ⟨K₀, -, -, hK₀, -⟩ :=
    exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  refine ⟨C, hC, fun N M hN hMN τ z₀ _ ν _ Ω Ω' _ _ Q _ Q' _ U U' hU hU' q hq K _ F A hF η hη c hc w
    hw H hH H' hH' g hg B hB e he => ?_⟩
  have hN0 : N ≠ 0 := by rintro rfl; norm_num at hN
  obtain ⟨ι, hι, hιv, hιr⟩ := exists_injective_awayTeacher_addSpin hN0 τ z₀ hρ
  have hS : Nonempty nonTeacher[N + 1, addSpin[τ, z₀]] := (inferInstance : Nonempty
    ({σ : nonTeacher[N, τ] // |overlap[N, τ, σ.val]| ≤ ρ} × ℤˣ)).map ι
  -- the restriction to the configurations with `|m σ| ≤ ρ`
  have k₁ := abs_integral_integral_pi_count_tilted_comp_sub_le (R := K) (H := H')
    (P := (Measure.pi fun _ : Fin M => typedPatternLaw[ν, N + 1]).prod Q') (fun σ => by
      simpa only [hH'] using (integrable_residualEnergy_add hfm hK₀ ν M addSpin[τ, z₀] σ.val
        (hU' σ.val)).aemeasurable) hι (F := fun σ => F fun k => (σ k).val) (fun σ => hF _)
  -- the change of variables
  have k₂ := abs_integral_replicas_residualEnergy_sub_rotation_le hfm hK₀ hN0 M τ z₀ ν (Q := Q)
    (Q' := Q') (fun x : {σ : nonTeacher[N, τ] // |overlap[N, τ, σ.val]| ≤ ρ} × ℤˣ =>
      x.1.val.property) (fun x => x.2) (U := fun z x => U z x.1.val + q x)
    (U' := fun z x => U' z addSpin[x.1.val.val, x.2 * z₀])
    (fun x => (hU x.1.val.val).add (integrable_const _)) (fun x => hU' _)
    (F := fun σ => F fun k => addSpin[(σ k).1.val.val, (σ k).2 * z₀]) (fun σ => hF _) hη hw
  -- the linear energy
  have k₃ := (h N M hN hMN {σ : nonTeacher[N, τ] // |overlap[N, τ, σ.val]| ≤ ρ}
    ((Measure.pi fun _ => typedPatternLaw[ν, N]).prod Q) (fun z a => (z.1 a).1) H q
    (fun z => g z.1) (fun σ => overlap[N, τ, σ.val.val]) hq (fun σ => σ.property)
    (fun σ => by
      simpa only [hH] using integrable_residualEnergy_add hfm hK₀ ν M τ σ.val.val (hU σ.val))
    (fun a => hfm.comp (g := uncurry f) (by fun_prop : Measurable
      fun p : ((Fin M → Θ × (Fin N → ℝ)) × Ω) × ℝ => ((p.1.1 a).1, p.2)))
    (fun σ => measurable_pi_iff.2 fun a => by simp only [hg]; fun_prop) c hc w hw _ B
    (fun _ _ => rfl) hB e he).2 K (fun σ => F fun k => addSpin[(σ k).1.val.val, (σ k).2 * z₀]) A
      fun σ => hF _
  have hsum (z : (Fin M → Θ × (Fin N → ℝ)) × Ω)
      (x : {σ : nonTeacher[N, τ] // |overlap[N, τ, σ.val]| ≤ ρ} × ℤˣ) (S : ℝ) (k : Fin M → ℝ) :
      H z x.1 + S + ∑ a, (k a - f (z.1 a).1 (g z.1 x.1 a)) = U z.2 x.1.val + S + ∑ a, k a := by
    rw [hH, Finset.sum_sub_distrib]
    simp only [hg]
    ring
  simp only [hsum] at k₃
  simp only [hg] at k₃
  simp only [hιr, Function.comp_def, hH', hιv] at k₁
  rw [abs_sub_comm] at k₁
  exact (abs_sub_le _ _ _).trans (add_le_add ((abs_sub_le _ _ _).trans (add_le_add k₁ k₂)) k₃)

/-- **The condition on the additional energies holds for a perturbation and a function of the
overlap with the teacher.** Let the additional energy of the system with `N` spins be the
perturbation of the size `s` plus `N ψ(R)`, where `R` is the overlap with the teacher `τ`, and
similarly for `N + 1` spins and the size `s'`. If `ψ` has a first-order expansion with the error
`L (y - x)²`, one more spin `ε z₀` changes the energy `N ψ(R)` by `ψ R + ψ' R (ε - R)`, up to
`4 L / (N + 1)`. The perturbation changes the mean of `log ∑ exp` by at most a constant times
`|s'² - s²| + s² / (N + 1)`. The mean averages of an observable of finitely many replicas are close
in the same way. The index set `A` of the configurations is any finite set. -/
theorem exists_forall_abs_integral_perturbation_add_overlap_snoc_sub_le : ∃ K, 0 ≤ K ∧
    ∀ (N : ℕ), N ≠ 0 → ∀ (s s' : ℝ), 0 ≤ s → 0 ≤ s' → ∀ y : ℕ → ℝ, (∀ q, |y q| ≤ 2) →
      ∀ (ψ ψ' : ℝ → ℝ) (L : ℝ), (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ x' ∈ Set.Icc (-1 : ℝ) 1,
        |ψ x' - ψ x - ψ' x * (x' - x)| ≤ L * (x' - x) ^ 2) →
      ∀ (τ : Fin N → ℤˣ) (z₀ : ℤˣ) (A : Type*) [Fintype A] [Nonempty A]
        (σ : A → Fin N → ℤˣ) (ε : A → ℤˣ) (h : A → ℝ),
      |∫ ω, Real.log (∑ a, Real.exp (perturbation[N + 1, s', y, addSpin[σ a, ε a * z₀], ω] +
            (N + 1) * ψ overlap[N + 1, addSpin[τ, z₀], addSpin[σ a, ε a * z₀]] + h a))
              ∂tensorField[N + 1] -
          ∫ ω, Real.log (∑ a, Real.exp (perturbation[N, s, y, σ a, ω] + N * ψ overlap[N, τ, σ a] +
            (ψ overlap[N, τ, σ a] + ψ' overlap[N, τ, σ a] *
              (((ε a : ℤ) : ℝ) - overlap[N, τ, σ a])) + h a)) ∂tensorField[N]| ≤
        K * (|s' ^ 2 - s ^ 2| + s ^ 2 / (N + 1)) + 4 * L / (N + 1) ∧
      ∀ [MeasurableSpace A] [MeasurableSingletonClass A] (R : Type*) [Fintype R]
        (F : (R → A) → ℝ) (B : ℝ), (∀ x, |F x| ≤ B) →
        |∫ ω, ∫ x, F x ∂(Measure.pi fun _ : R => Measure.count.tilted fun a =>
              perturbation[N + 1, s', y, addSpin[σ a, ε a * z₀], ω] +
                (N + 1) * ψ overlap[N + 1, addSpin[τ, z₀], addSpin[σ a, ε a * z₀]] + h a)
              ∂tensorField[N + 1] -
            ∫ ω, ∫ x, F x ∂(Measure.pi fun _ : R => Measure.count.tilted fun a =>
              perturbation[N, s, y, σ a, ω] + N * ψ overlap[N, τ, σ a] +
                (ψ overlap[N, τ, σ a] + ψ' overlap[N, τ, σ a] *
                  (((ε a : ℤ) : ℝ) - overlap[N, τ, σ a])) + h a) ∂tensorField[N]| ≤
          Fintype.card R * (2 * Fintype.card R + 1) * B *
              (K * (|s' ^ 2 - s ^ 2| + s ^ 2 / (N + 1))) +
            2 * B * (Real.exp (2 * Fintype.card R * (4 * L / (N + 1))) - 1) := by
  obtain ⟨K, hK, hcov⟩ := exists_forall_abs_integral_perturbation_snoc_sub_le
  refine ⟨K, hK, fun N hN s s' hs hs' y hy ψ ψ' L hψ τ z₀ A _ _ σ ε h => ?_⟩
  obtain ⟨g₁, g₁0, -⟩ := hasGaussianLaw_perturbation N.succ_ne_zero hs' hy
    fun a => addSpin[σ a, ε a * z₀]
  obtain ⟨g₂, g₂0, -⟩ := hasGaussianLaw_perturbation hN hs hy σ
  have hc (a b : A) := hcov N hN s s' hs hs' y hy (σ a, ε a * z₀) (σ b, ε b * z₀)
  simp only [add_assoc]
  suffices hb : ∀ a, |(N + 1) * ψ overlap[N + 1, addSpin[τ, z₀], addSpin[σ a, ε a * z₀]] + h a -
      (N * ψ overlap[N, τ, σ a] + (ψ overlap[N, τ, σ a] + (ψ' overlap[N, τ, σ a] *
        (((ε a : ℤ) : ℝ) - overlap[N, τ, σ a]) + h a)))| ≤ 4 * L / (N + 1) from
    ⟨abs_integral_log_sum_exp_sub_le_of_covariance_of_bias g₂ g₁ g₂0 g₁0 hc hb,
      fun R _ F B hF => abs_integral_pi_count_tilted_sub_le_of_covariance_of_bias g₂ g₁ g₂0 g₁0
        hc hb hF⟩
  intro a
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  have hR := succ_mul_overlap_addSpin τ (σ a) z₀ (ε a * z₀)
  rw [cast_units_mul_mul_self] at hR
  have h1 : overlap[N, τ, σ a] ∈ Set.Icc (-1 : ℝ) 1 := overlap_mem_Icc _ _
  have h2 : overlap[N + 1, addSpin[τ, z₀], addSpin[σ a, ε a * z₀]] ∈ Set.Icc (-1 : ℝ) 1 :=
    overlap_mem_Icc _ _
  have h3 := hψ _ h1 _ h2
  set R := overlap[N, τ, σ a]
  set R' := overlap[N + 1, addSpin[τ, z₀], addSpin[σ a, ε a * z₀]]
  have hd : R' - R = (((ε a : ℤ) : ℝ) - R) / (N + 1) := by
    rw [eq_div_iff hN1.ne']
    linear_combination hR
  have he : (((ε a : ℤ) : ℝ) - R) ^ 2 ≤ 4 := by
    rcases Int.units_eq_one_or (ε a) with h | h <;> rw [h] <;> push_cast <;>
      nlinarith [h1.1, h1.2]
  have hL : 0 ≤ L := by simpa using (abs_nonneg _).trans (hψ 0 (by simp) 1 (by simp))
  have h4 : (N + 1) * ψ R' + h a - (N * ψ R + (ψ R + (ψ' R * (((ε a : ℤ) : ℝ) - R) + h a))) =
      (N + 1) * (ψ R' - ψ R - ψ' R * (R' - R)) := by
    rw [hd]
    field_simp
    ring
  calc _ = (N + 1) * |ψ R' - ψ R - ψ' R * (R' - R)| := by rw [h4, abs_mul, abs_of_pos hN1]
    _ ≤ (N + 1) * (L * (R' - R) ^ 2) := by gcongr
    _ = L * (((ε a : ℤ) : ℝ) - R) ^ 2 / (N + 1) := by rw [hd]; field_simp
    _ ≤ 4 * L / (N + 1) := div_le_div_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_left he hL]) hN1.le

end SpinGlasses
