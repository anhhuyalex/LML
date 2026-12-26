/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.MeanRotationEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherResidualField
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingCavityIdentity

/-!
# One more spin in a perceptron with a teacher

Let `m σ` be the overlap of the configuration `σ` with the teacher. One more spin `ε` rotates the
part of the field of `σ` that is orthogonal to the teacher by the angle `arctan w` with
`w = (1 - ε m σ) / √((N + 1) (1 - (m σ)²))` (`residualField_snoc`, for the teacher with the new spin
`1`). This file compares the energy of the rotated fields with a linear energy. In the linear energy
the new spin enters as `ε - m σ`, and not as `ε`. The reason is `ε (1 - ε m) = ε - m`.

## Main results

* `SpinGlasses.exists_forall_integral_teacher_spin_rotation_le`: the comparison of the mean free
  energies and of the mean averages over replicas. The error is the root mean square of
  `N⁻¹ ∑ a, (f'' - x f') (b a) - c`, plus a term of the order `N^{-1/2}`, as without a teacher
  (`exists_forall_integral_spin_rotation_sub_le`).

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 7, treats the case without
  a teacher. The version with a teacher is not in that paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix

namespace SpinGlasses

variable {Θ : Type*} {f : Θ → ℝ → ℝ}

/-- The mean of `exp ((ε - m) h)` over a uniform sign `ε` is at least `1 / 2` if `|m| ≤ 1`. -/
private theorem one_le_exp_one_sub_mul_add {m : ℝ} (hm : |m| ≤ 1) (h : ℝ) :
    1 ≤ Real.exp ((1 - m) * h) + Real.exp ((-1 - m) * h) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hm
  rcases le_total 0 h with h0 | h0
  · linarith [Real.one_le_exp (mul_nonneg (sub_nonneg.2 h2) h0), Real.exp_pos ((-1 - m) * h)]
  · linarith [Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (by linarith : -1 - m ≤ 0) h0),
      Real.exp_pos ((1 - m) * h)]

/-- The partition function of the energy `(ε - m σ) g σ + c (σ, ε)`, for a configuration `σ` with
the energy `H` and a uniform sign `ε`, is at least `exp (-K) / 2` if `|m| ≤ 1` and `-K ≤ c`. -/
private theorem half_exp_neg_le_integral_exp_sub_mul_count_tilted {S : Type*} [Finite S]
    [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S] (H g : S → ℝ) {m : S → ℝ}
    (hm : ∀ σ, |m σ| ≤ 1) {c : S × ℤˣ → ℝ} {K : ℝ} (hc : ∀ x, -K ≤ c x) :
    Real.exp (-K) / 2 ≤ ∫ x, Real.exp ((((x.2 : ℤ) : ℝ) - m x.1) * g x.1 + c x)
      ∂Measure.count.tilted fun x : S × ℤˣ => H x.1 := by
  have := Fintype.ofFinite S
  have := isProbabilityMeasure_tilted (μ := (Measure.count : Measure S)) (f := H) .of_finite
  rw [integral_count_tilted_prod_units]
  refine (by simp : Real.exp (-K) / 2 = ∫ _, Real.exp (-K) / 2 ∂Measure.count.tilted H).le.trans
    (integral_mono .of_finite .of_finite fun σ => ?_)
  have h1 (z : ℤˣ) : Real.exp (-K) * Real.exp ((((z : ℤ) : ℝ) - m σ) * g σ) ≤
      Real.exp ((((z : ℤ) : ℝ) - m σ) * g σ + c (σ, z)) := by
    rw [← Real.exp_add, add_comm]
    exact Real.exp_le_exp.2 (add_le_add le_rfl (hc _))
  have h2 := h1 1
  have h3 := h1 (-1)
  have h4 := mul_le_mul_of_nonneg_left (one_le_exp_one_sub_mul_add (hm σ) (g σ))
    (Real.exp_pos (-K)).le
  push_cast at h2 h3 ⊢
  linarith

/-- **The expansion of the system with one more spin, with a teacher.** The set `S` of the
configurations is finite, and the overlaps `m σ` with the teacher satisfy `|m σ| ≤ ρ < 1`. The
energy `H`, the fields `b` and the types `τ` are arbitrary random functions, and `ε` is the new
spin. The constant depends only on `f`, `r` and `ρ`. -/
theorem exists_forall_integral_teacher_spin_rotation_le {R D : ℝ} (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (r : ℝ) {ρ : ℝ} (hρ : ρ < 1) : ∃ C, 0 ≤ C ∧
      ∀ (N M : ℕ), 2 ≤ (1 - ρ) * N → (M : ℝ) / N ≤ r → ∀ (S : Type*) [Fintype S] [Nonempty S]
        [MeasurableSpace S] [MeasurableSingletonClass S] {Ω : Type*} [MeasurableSpace Ω]
          (P : Measure Ω) [IsProbabilityMeasure P] (τ : Ω → Fin M → Θ) (H : Ω → S → ℝ)
          (b : Ω → S → Fin M → ℝ) (m : S → ℝ), (∀ σ, |m σ| ≤ ρ) →
          (∀ σ, Integrable (fun z => H z σ) P) →
          (∀ a, Measurable fun p : Ω × ℝ => f (τ p.1 a) p.2) → (∀ σ, Measurable fun z => b z σ) →
          ∀ c, |c| ≤ r → ∀ w : S × ℤˣ → ℝ, (∀ x, w x =
            (1 - ((x.2 : ℤ) : ℝ) * m x.1) / (√(N + 1) * √(1 - m x.1 ^ 2))) →
          ∀ A B : Ω × (Fin M → ℝ) → S × ℤˣ → ℝ,
            (∀ p x, A p x = ∑ a, (f (τ p.1 a) (Real.cos (Real.arctan (w x)) * b p.1 x.1 a +
              Real.sin (Real.arctan (w x)) * (((x.2 : ℤ) : ℝ) * p.2 a)) -
                f (τ p.1 a) (b p.1 x.1 a))) →
            (∀ p x, B p x = (((x.2 : ℤ) : ℝ) - m x.1) / (√(N + 1) * √(1 - m x.1 ^ 2)) *
              ((fun a => deriv (f (τ p.1 a)) (b p.1 x.1 a)) ⬝ᵥ p.2) + N * w x ^ 2 * c / 2) →
          ∀ e, e = √(∫ z, ∫ σ, ((N : ℝ)⁻¹ * ∑ a, (deriv (deriv (f (τ z a))) (b z σ a) -
            b z σ a * deriv (f (τ z a)) (b z σ a)) - c) ^ 2 ∂(Measure.count.tilted (H z)) ∂P +
              (N : ℝ)⁻¹) →
      |∫ z, ∫ t, Real.log (∑ x : S × ℤˣ, Real.exp (H z x.1 + B (z, t) x))
            ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) ∂P -
          ∫ z, ∫ t, Real.log (∑ x : S × ℤˣ, Real.exp (H z x.1 + A (z, t) x))
            ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) ∂P| ≤ C * e ∧
      ∀ (K : Type*) [Fintype K] (F : (K → S × ℤˣ) → ℝ) (Q : ℝ), (∀ σ, |F σ| ≤ Q) →
        |∫ z, ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : K => Measure.count.tilted fun x : S × ℤˣ =>
              H z x.1 + A (z, t) x) ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) ∂P -
          ∫ z, ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : K => Measure.count.tilted fun x : S × ℤˣ =>
              H z x.1 + B (z, t) x) ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) ∂P| ≤
                Q * (Fintype.card K * (4 * (C * e))) := by
  set k := 2 / (1 - ρ) with hk_def
  have hρ' : 0 < 1 - ρ := sub_pos.2 hρ
  obtain ⟨C, hC, h⟩ := exists_forall_integral_rotation_energy_proportional_le hf hR hD r
    (by positivity : 0 ≤ k)
  refine ⟨(Real.exp (-(k * r / 2)) / 2)⁻¹ * C, by positivity, fun N M hN hMN S _ _ _ _ Ω _ P _ τ H b
    m hm hHi hτ hbm c hc w hw A B hA hB e he => ?_⟩
  have hN0 : (0 : ℝ) < N := by nlinarith
  have hsq (z : ℤˣ) : ((z : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or z with h | h <;> simp [h]
  have hw2 (x : S × ℤˣ) : w x ^ 2 ≤ 2 / ((1 - ρ) * N) :=
    hw x ▸ sq_rotation_slope_le hN0 (hsq x.2) (hm x.1) hρ
  have hwk (x : S × ℤˣ) : N * w x ^ 2 ≤ k := (mul_le_mul_of_nonneg_left (hw2 x) hN0.le).trans_eq (by
    rw [hk_def]; field_simp)
  have hw0 (x : S × ℤˣ) : 0 ≤ w x := by
    have h1 : ((x.2 : ℤ) : ℝ) * m x.1 ≤ |m x.1| := (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_of_le_one_left (abs_nonneg _) (Int.abs_units_cast_le_one x.2)))
    exact hw x ▸ div_nonneg (by linarith [hm x.1]) (by positivity)
  have hw1 (x : S × ℤˣ) : w x ≤ 1 := (sq_le_one_iff₀ (hw0 x)).1
    ((hw2 x).trans (div_le_one_of_le₀ hN (by positivity)))
  have hB' (p : Ω × (Fin M → ℝ)) (x : S × ℤˣ) : B p x = ((x.2 : ℤ) : ℝ) * (w x *
      ((fun a => deriv (f (τ p.1 a)) (b p.1 x.1 a)) ⬝ᵥ p.2)) + N * w x ^ 2 * c / 2 := by
    rw [hB, ← mul_assoc]
    congr 2
    rw [hw, ← mul_div_assoc]
    congr 1
    linear_combination m x.1 * hsq x.2
  -- the lower bound of the partition function of the linear energy
  have hκ (p : Ω × (Fin M → ℝ)) : Real.exp (-(k * r / 2)) / 2 ≤
      ∫ x, Real.exp (B p x) ∂Measure.count.tilted fun x : S × ℤˣ => H p.1 x.1 := by
    simp only [hB, div_mul_eq_mul_div, mul_div_assoc _ _ (√(N + 1) * _)]
    refine half_exp_neg_le_integral_exp_sub_mul_count_tilted (H p.1) (fun σ =>
      ((fun a => deriv (f (τ p.1 a)) (b p.1 σ a)) ⬝ᵥ p.2) / (√(N + 1) * √(1 - m σ ^ 2)))
      (fun σ => (hm σ).trans hρ.le) (c := fun x => N * w x ^ 2 * c / 2) fun x => ?_
    have h3 := abs_mul (N * w x ^ 2) c
    rw [abs_of_nonneg (by positivity : 0 ≤ N * w x ^ 2)] at h3
    have h4 := mul_le_mul (hwk x) hc (abs_nonneg c) (by positivity)
    linarith [neg_abs_le (N * w x ^ 2 * c)]
  obtain ⟨h1, h2⟩ := h (S × ℤˣ) (Fin M) P (fun z x => H z x.1) τ (fun z x => b z x.1)
    (fun x => ((x.2 : ℤ) : ℝ)) w N c (Real.exp (-(k * r / 2)) / 2) (fun x => hHi x.1) hτ
    (fun x => hbm x.1) (fun x => hsq x.2) (fun x => ⟨hw0 x, hw1 x⟩) hN0 hwk
    (by rw [Fintype.card_fin]; exact (div_le_iff₀ hN0).1 hMN) hc A B hA hB' (by positivity)
    hκ e (by simp only [he, integral_count_tilted_prod_units, add_self_div_two])
  refine ⟨h1.trans_eq (mul_assoc _ _ _).symm, fun K _ F Q hF => ?_⟩
  simpa only [mul_assoc] using h2 K F Q hF

end SpinGlasses
