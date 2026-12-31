/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.MeanRotationEnergy
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherResidualField
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RestrictedIncrement
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplica
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingCavityIdentity
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.RotationIncrement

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
* `SpinGlasses.exists_forall_teacher_rotation_energy_bounds`: bounds for the mean and
  the exponential moments of the change of the energy of one configuration.
* `SpinGlasses.exists_forall_abs_teacher_spin_increment_le`: the increment is bounded, for given
  patterns.
* `SpinGlasses.exists_forall_teacher_spin_increment_subtype_le`: the increment of the free energy
  for all configurations with `|m σ| < 1` is at least the increment for those with `|m σ| ≤ ρ`,
  up to a constant times the Gibbs weight of the others. The first set is stable when a spin is
  added, and the comparison above needs the second one.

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
theorem half_exp_neg_le_integral_exp_sub_mul_count_tilted {S : Type*} [Finite S]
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

/-- The slope of the rotation for the new spin `e` is nonnegative. -/
private theorem rotation_slope_nonneg (n : ℝ) {m : ℝ} (hm : |m| ≤ 1) (e : ℤˣ) :
    0 ≤ (1 - ((e : ℤ) : ℝ) * m) / (√(n + 1) * √(1 - m ^ 2)) :=
  have h : ((e : ℤ) : ℝ) * m ≤ |m| := (le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_of_le_one_left (abs_nonneg _) (Int.abs_units_cast_le_one e)))
  div_nonneg (by linarith) (by positivity)

/-- The angle of a rotation with a small slope. -/
private theorem arctan_mem_Icc_and_sq_le {v : ℝ} (h0 : 0 ≤ v) (h1 : v ^ 2 ≤ 1) :
    Real.arctan v ∈ Icc (0 : ℝ) 1 ∧ Real.arctan v ^ 2 ≤ v ^ 2 :=
  have h := Real.arctan_nonneg.2 h0
  ⟨⟨h, (Real.arctan_le_self h0).trans ((sq_le_one_iff₀ h0).1 h1)⟩,
    pow_le_pow_left₀ h (Real.arctan_le_self h0) 2⟩

/-- **The expansion of the system with one more spin, with a teacher.** The set `S` of the
configurations is finite, and the overlaps `m σ` with the teacher satisfy `|m σ| ≤ ρ < 1`. The
energy `H`, the fields `b` and the types `τ` are arbitrary random functions, and `ε` is the new
spin. The new spin may have an energy `q (σ, ε)` with `|q| ≤ r`. The constant depends only on `f`,
`r` and `ρ`. -/
theorem exists_forall_integral_teacher_spin_rotation_le {R D : ℝ} (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (r : ℝ) {ρ : ℝ} (hρ : ρ < 1) : ∃ C, 0 ≤ C ∧
      ∀ (N M : ℕ), 2 ≤ (1 - ρ) * N → (M : ℝ) / N ≤ r → ∀ (S : Type*) [Fintype S] [Nonempty S]
        [MeasurableSpace S] [MeasurableSingletonClass S] {Ω : Type*} [MeasurableSpace Ω]
          (P : Measure Ω) [IsProbabilityMeasure P] (τ : Ω → Fin M → Θ) (H : Ω → S → ℝ)
          (q : S × ℤˣ → ℝ) (b : Ω → S → Fin M → ℝ) (m : S → ℝ), (∀ x, |q x| ≤ r) →
          (∀ σ, |m σ| ≤ ρ) →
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
      |∫ z, ∫ t, Real.log (∑ x : S × ℤˣ, Real.exp (H z x.1 + q x + B (z, t) x))
            ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) ∂P -
          ∫ z, ∫ t, Real.log (∑ x : S × ℤˣ, Real.exp (H z x.1 + q x + A (z, t) x))
            ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) ∂P| ≤ C * e ∧
      ∀ (K : Type*) [Fintype K] (F : (K → S × ℤˣ) → ℝ) (Q : ℝ), (∀ σ, |F σ| ≤ Q) →
        |∫ z, ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : K => Measure.count.tilted fun x : S × ℤˣ =>
              H z x.1 + q x + A (z, t) x) ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) ∂P -
          ∫ z, ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : K => Measure.count.tilted fun x : S × ℤˣ =>
              H z x.1 + q x + B (z, t) x) ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) ∂P| ≤
                Q * (Fintype.card K * (4 * (C * e))) := by
  set k := 2 / (1 - ρ) with hk_def
  have hρ' : 0 < 1 - ρ := sub_pos.2 hρ
  obtain ⟨C, hC, h⟩ := exists_forall_integral_rotation_energy_proportional_le hf hR hD r
    (by positivity : 0 ≤ k)
  set κ := (Real.exp (2 * r))⁻¹ * (Real.exp (-(k * r / 2)) / 2) with hκ_def
  refine ⟨κ⁻¹ * C, by positivity, fun N M hN hMN S _ _ _ _ Ω _ P _ τ H q b m hq hm hHi hτ hbm c hc
    w hw A B hA hB e he => ?_⟩
  have hN0 : (0 : ℝ) < N := by nlinarith
  have hsq (z : ℤˣ) : ((z : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or z with h | h <;> simp [h]
  have hw2 (x : S × ℤˣ) : w x ^ 2 ≤ 2 / ((1 - ρ) * N) :=
    hw x ▸ sq_rotation_slope_le hN0 (hsq x.2) (hm x.1) hρ
  have hwk (x : S × ℤˣ) : N * w x ^ 2 ≤ k := (mul_le_mul_of_nonneg_left (hw2 x) hN0.le).trans_eq (by
    rw [hk_def]; field_simp)
  have hw0 (x : S × ℤˣ) : 0 ≤ w x :=
    hw x ▸ rotation_slope_nonneg _ ((hm x.1).trans hρ.le) x.2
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
  have hκ (p : Ω × (Fin M → ℝ)) : κ ≤
      ∫ x, Real.exp (B p x) ∂Measure.count.tilted fun x : S × ℤˣ => H p.1 x.1 + q x := by
    rw [hκ_def, inv_mul_le_iff₀ (Real.exp_pos _)]
    refine le_trans ?_ (integral_tilted_le_exp_mul_of_abs_sub_le (μ := Measure.count)
      (E₁ := fun x : S × ℤˣ => H p.1 x.1) .of_finite .of_discrete
        (fun x => by simpa using hq x) (fun x => (Real.exp_pos _).le) .of_finite)
    simp only [hB, div_mul_eq_mul_div, mul_div_assoc _ _ (√(N + 1) * _)]
    refine half_exp_neg_le_integral_exp_sub_mul_count_tilted (H p.1) (fun σ =>
      ((fun a => deriv (f (τ p.1 a)) (b p.1 σ a)) ⬝ᵥ p.2) / (√(N + 1) * √(1 - m σ ^ 2)))
      (fun σ => (hm σ).trans hρ.le) (c := fun x => N * w x ^ 2 * c / 2) fun x => ?_
    have h3 := abs_mul (N * w x ^ 2) c
    rw [abs_of_nonneg (by positivity : 0 ≤ N * w x ^ 2)] at h3
    have h4 := mul_le_mul (hwk x) hc (abs_nonneg c) (by positivity)
    linarith [neg_abs_le (N * w x ^ 2 * c)]
  obtain ⟨h1, h2⟩ := h (S × ℤˣ) (Fin M) P (fun z x => H z x.1 + q x) (fun z x => H z x.1) τ
    (fun z x => b z x.1) (fun x => ((x.2 : ℤ) : ℝ)) w N c κ
    (fun x => (hHi x.1).add (integrable_const _)) (fun x => (hHi x.1).aemeasurable)
    (fun z x => by simpa using hq x) hτ
    (fun x => hbm x.1) (fun x => hsq x.2) (fun x => ⟨hw0 x, hw1 x⟩) hN0 hwk
    (by rw [Fintype.card_fin]; exact (div_le_iff₀ hN0).1 hMN) hc A B hA hB' (by positivity)
    hκ e (by simp only [he, integral_count_tilted_prod_units, add_self_div_two])
  refine ⟨h1.trans_eq (mul_assoc _ _ _).symm, fun K _ F Q hF => ?_⟩
  simpa only [mul_assoc] using h2 K F Q hF

/-- If the new spin has the sign of the overlap with the teacher, the angle of the rotation is at
most `(N + 1)^{-1/2}`, also for overlaps close to `±1`. -/
theorem exists_units_rotation_slope_sq_le {n m : ℝ} (hn : 0 ≤ n) (hm : |m| < 1) :
    ∃ e : ℤˣ, 0 ≤ (1 - ((e : ℤ) : ℝ) * m) / (√(n + 1) * √(1 - m ^ 2)) ∧
      ((1 - ((e : ℤ) : ℝ) * m) / (√(n + 1) * √(1 - m ^ 2))) ^ 2 ≤ (n + 1)⁻¹ := by
  obtain ⟨e, he⟩ : ∃ e : ℤˣ, ((e : ℤ) : ℝ) * m = |m| := by
    rcases le_total 0 m with h | h
    · exact ⟨1, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1, by simp [abs_of_nonpos h]⟩
  have h1 : 0 < 1 - |m| := sub_pos.2 hm
  have h2 : 1 - m ^ 2 = (1 - |m|) * (1 + |m|) := by rw [← sq_abs]; ring
  refine ⟨e, rotation_slope_nonneg n hm.le e, ?_⟩
  have h3 : (√(n + 1) * √(1 - m ^ 2)) ^ 2 = (n + 1) * ((1 - |m|) * (1 + |m|)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), h2, Real.sq_sqrt (by positivity)]
  rw [he, div_pow, h3]
  refine (div_le_iff₀ (by positivity)).2 ?_
  rw [inv_mul_cancel_left₀ (by positivity)]
  nlinarith [abs_nonneg m]

/-- The sum of the increments of bounded functions under a rotation, and its exponential, are
integrable. -/
theorem integrable_and_integrable_exp_sum_rotation_sub {M : ℕ} (hf : ∀ θ, Continuous (f θ))
    {B : ℝ} (hB : ∀ θ x, |f θ x| ≤ B) (τ : Fin M → Θ) (b : Fin M → ℝ) (θ z : ℝ) :
    Integrable (fun t : Fin M → ℝ => ∑ a, (f (τ a) (Real.cos θ * b a + Real.sin θ * (z * t a)) -
        f (τ a) (b a))) (Measure.pi fun _ => gaussianReal 0 1) ∧
      Integrable (fun t : Fin M → ℝ => Real.exp (∑ a, (f (τ a) (Real.cos θ * b a +
        Real.sin θ * (z * t a)) - f (τ a) (b a)))) (Measure.pi fun _ => gaussianReal 0 1) := by
  have hc (a : Fin M) := hf (τ a)
  refine ⟨(memLp_sum_rotation_sub (fun a => hf (τ a)) (fun a => hB (τ a)) θ z b 1).integrable
      le_rfl,
    .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (Real.exp (∑ _ : Fin M, (B + B)))
      (.of_forall fun t => ?_)⟩
  rw [Real.norm_eq_abs, Real.abs_exp]
  exact Real.exp_le_exp.2 (Finset.sum_le_sum fun a _ => (le_abs_self _).trans
    ((abs_sub _ _).trans (add_le_add (hB _ _) (hB _ _))))

/-- **The energy of one configuration after one more spin with a teacher.** Let `A` be the change of
the energy of `M` patterns under the rotation of a configuration with the overlap `m`. For one value
of the new spin the mean of `A` is at least `-C`. If `|m| ≤ ρ`, the exponential moments of `A` are
at most `exp C` for both values. The constant does not depend on the fields `b`. -/
theorem exists_forall_teacher_rotation_energy_bounds {R D : ℝ} (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    {r ρ : ℝ} (hr : 0 ≤ r) (hρ : ρ < 1) : ∃ C, 0 ≤ C ∧
      ∀ (N M : ℕ), 2 ≤ (1 - ρ) * N → (M : ℝ) / N ≤ r → ∀ (τ : Fin M → Θ) (b : Fin M → ℝ) (m : ℝ),
        |m| < 1 → ∀ w : ℤˣ → ℝ, (∀ e, w e =
          (1 - ((e : ℤ) : ℝ) * m) / (√(N + 1) * √(1 - m ^ 2))) →
        ∀ A : (Fin M → ℝ) → ℤˣ → ℝ, (∀ t e, A t e = ∑ a, (f (τ a) (Real.cos (Real.arctan (w e)) *
          b a + Real.sin (Real.arctan (w e)) * (((e : ℤ) : ℝ) * t a)) - f (τ a) (b a))) →
        (∃ e, -C ≤ ∫ t, A t e ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1)) ∧
          (|m| ≤ ρ → ∀ e, ∫ t, Real.exp (A t e) ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) ≤
            Real.exp C) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_abs_integral_sum_rotation_sub_le hf hR hD
  obtain ⟨C₂, hC₂, h₂⟩ := exists_forall_integral_exp_sum_rotation_sub_le hf hR hD 1
  have hρ' : 0 < 1 - ρ := sub_pos.2 hρ
  refine ⟨C₁ * r + C₂ * (2 / (1 - ρ) * r), by positivity,
    fun N M hN hMN τ b m hm w hw A hA => ⟨?_, fun hmρ e => ?_⟩⟩
  all_goals
    have hN0 : (0 : ℝ) < N := by nlinarith
    have hMN' : (M : ℝ) ≤ r * N := (div_le_iff₀ hN0).1 hMN
    have hsq (z : ℤˣ) : ((z : ℤ) : ℝ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or z with h | h <;> simp [h]
    simp only [hA]
  · obtain ⟨e, he0, he⟩ := exists_units_rotation_slope_sq_le hN0.le hm
    rw [← hw e] at he0 he
    obtain ⟨h3, h4⟩ := arctan_mem_Icc_and_sq_le he0
      (he.trans (inv_le_one_of_one_le₀ (by linarith)))
    refine ⟨e, neg_le_of_abs_le ((h₁ _ h3 (Fin M) τ b ((e : ℤ) : ℝ) (hsq e)).trans ?_)⟩
    calc C₁ * Fintype.card (Fin M) * Real.arctan (w e) ^ 2 ≤ C₁ * (r * N) * (N : ℝ)⁻¹ := by
          rw [Fintype.card_fin]
          gcongr
          exact h4.trans (he.trans (inv_anti₀ hN0 (by linarith)))
      _ = C₁ * r := by field_simp
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have h1 : w e ^ 2 ≤ 2 / ((1 - ρ) * N) := hw e ▸ sq_rotation_slope_le hN0 (hsq e) hmρ hρ
    obtain ⟨h3, h4⟩ := arctan_mem_Icc_and_sq_le (hw e ▸ rotation_slope_nonneg _ hm.le e)
      (h1.trans (div_le_one_of_le₀ hN (by positivity)))
    have h5 := h₂ _ h3 (Fin M) τ b ((e : ℤ) : ℝ) (hsq e)
    simp only [one_mul, Fintype.card_fin] at h5
    refine h5.trans (Real.exp_le_exp.2 ?_)
    calc C₂ * M * Real.arctan (w e) ^ 2 ≤ C₂ * (r * N) * (2 / ((1 - ρ) * N)) := by
          gcongr
          exact h4.trans h1
      _ = C₂ * (2 / (1 - ρ) * r) := by field_simp
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- **One more spin changes `log ∑ exp` by a bounded amount in the mean,** for given patterns.
Let `H` be any energy on a finite set `S`, `A` the change of the energy of the patterns under
the rotation by the new spin, and `q` an energy with `|q| ≤ r`. The increment `J` is at least
`-C`. It is at most `C` if `|m σ| ≤ ρ` for all `σ`. The constant depends only on `f`, `r` and
`ρ`. -/
theorem exists_forall_abs_teacher_spin_increment_le {R D : ℝ} (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    {r ρ : ℝ} (hr : 0 ≤ r) (hρ : ρ < 1) : ∃ C, 0 ≤ C ∧
      ∀ (N M : ℕ), 2 ≤ (1 - ρ) * N → (M : ℝ) / N ≤ r → ∀ (S : Type*) [Fintype S] [Nonempty S]
        (τ : Fin M → Θ) (H : S → ℝ) (q : S × ℤˣ → ℝ) (b : S → Fin M → ℝ) (m : S → ℝ),
          (∀ x, |q x| ≤ r) → (∀ σ, |m σ| < 1) → ∀ w : S × ℤˣ → ℝ, (∀ x, w x =
            (1 - ((x.2 : ℤ) : ℝ) * m x.1) / (√(N + 1) * √(1 - m x.1 ^ 2))) →
          ∀ A : (Fin M → ℝ) → S × ℤˣ → ℝ,
            (∀ t x, A t x = ∑ a, (f (τ a) (Real.cos (Real.arctan (w x)) * b x.1 a +
              Real.sin (Real.arctan (w x)) * (((x.2 : ℤ) : ℝ) * t a)) - f (τ a) (b x.1 a))) →
          ∀ J, J = ∫ t, Real.log (∑ x : S × ℤˣ, Real.exp (H x.1 + (q x + A t x)))
              ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) - Real.log (∑ σ, Real.exp (H σ)) →
            -C ≤ J ∧ ((∀ σ, |m σ| ≤ ρ) → J ≤ C) := by
  obtain ⟨C, hC, h₁⟩ := exists_forall_teacher_rotation_energy_bounds hf hR hD hr hρ
  obtain ⟨B, -, -, hB, -⟩ :=
    exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  refine ⟨Real.log 2 + (r + C), by positivity,
    fun N M hN hMN S _ _ τ H q b m hq hm w hw A hA J hJ => ?_⟩
  have hAi (x : S × ℤˣ) := integrable_and_integrable_exp_sum_rotation_sub
    (fun θ => (hf θ).continuous) hB τ (b x.1) (Real.arctan (w x)) ((x.2 : ℤ) : ℝ)
  simp only [← hA] at hAi
  have hbd (σ : S) := h₁ N M hN hMN τ (b σ) (m σ) (hm σ) (fun e => w (σ, e)) (fun e => hw (σ, e))
    (fun t e => A t (σ, e)) fun t e => hA t (σ, e)
  have hi (x : S × ℤˣ) := (integrable_const (q x)).add (hAi x).1
  have hie (x : S × ℤˣ) : Integrable (fun t => Real.exp (q x + A t x))
      (Measure.pi fun _ : Fin M => gaussianReal 0 1) := by
    simpa only [Real.exp_add] using (hAi x).2.const_mul _
  subst hJ
  refine ⟨le_trans (by linarith) (neg_le_integral_log_sum_exp_add_sub (C := r + C) hi
    fun σ => ?_), fun h => (integral_log_sum_exp_add_sub_le_of_integral_exp_le (C' := r + C)
      (by positivity) hi hie fun x => ?_).trans_eq (by simp)⟩
  · obtain ⟨e, he⟩ := (hbd σ).1
    refine ⟨e, ?_⟩
    rw [integral_add (integrable_const _) (hAi _).1, integral_const, probReal_univ, one_smul]
    linarith [neg_le_of_abs_le (hq (σ, e))]
  · simp only [Pi.add_apply, Real.exp_add, integral_const_mul]
    exact mul_le_mul (Real.exp_le_exp.2 ((le_abs_self _).trans (hq _))) ((hbd x.1).2 (h x.1) x.2)
      (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le

/-- **The configurations with an overlap close to `±1` can be left out,** up to a constant times
their Gibbs weight. The increment of the free energy for all configurations is at least the
increment for the configurations with `|m σ| ≤ ρ`. The constant depends only on `f`, `r` and `ρ`,
the energy `H` and the fields `b` are arbitrary, and the new spin may have an energy `q` with
`|q| ≤ r`. -/
theorem exists_forall_teacher_spin_increment_subtype_le {R D : ℝ} (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    {r ρ : ℝ} (hr : 0 ≤ r) (hρ : ρ < 1) : ∃ C, 0 ≤ C ∧
      ∀ (N M : ℕ), 2 ≤ (1 - ρ) * N → (M : ℝ) / N ≤ r → ∀ (S : Type*) [Fintype S] [Nonempty S]
        [MeasurableSpace S] [MeasurableSingletonClass S] (τ : Fin M → Θ) (H : S → ℝ)
          (q : S × ℤˣ → ℝ) (b : S → Fin M → ℝ) (m : S → ℝ), (∀ x, |q x| ≤ r) →
          (∀ σ, |m σ| < 1) → ∀ w : S × ℤˣ → ℝ, (∀ x, w x =
            (1 - ((x.2 : ℤ) : ℝ) * m x.1) / (√(N + 1) * √(1 - m x.1 ^ 2))) →
          ∀ A : (Fin M → ℝ) → S × ℤˣ → ℝ,
            (∀ t x, A t x = ∑ a, (f (τ a) (Real.cos (Real.arctan (w x)) * b x.1 a +
              Real.sin (Real.arctan (w x)) * (((x.2 : ℤ) : ℝ) * t a)) - f (τ a) (b x.1 a))) →
      ∫ t, Real.log (∑ x : {σ // |m σ| ≤ ρ} × ℤˣ, Real.exp (H x.1 + q (x.1, x.2) + A t (x.1, x.2)))
            ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) -
          Real.log (∑ σ : {σ // |m σ| ≤ ρ}, Real.exp (H σ)) -
            C * (Measure.count.tilted H).real {σ | ¬ |m σ| ≤ ρ} ≤
        ∫ t, Real.log (∑ x : S × ℤˣ, Real.exp (H x.1 + q x + A t x))
            ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) -
          Real.log (∑ σ, Real.exp (H σ)) := by
  obtain ⟨C, hC, h₁⟩ := exists_forall_teacher_rotation_energy_bounds hf hR hD hr hρ
  obtain ⟨B, -, -, hB, -⟩ :=
    exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  refine ⟨2 * (1 + (C + r) + Real.log (Fintype.card ℤˣ) + (r + C)),
    by positivity, fun N M hN hMN S _ _ _ _ τ H q b m hq hm w hw A hA => ?_⟩
  have hAi (x : S × ℤˣ) := integrable_and_integrable_exp_sum_rotation_sub
    (fun θ => (hf θ).continuous) hB τ (b x.1) (Real.arctan (w x)) ((x.2 : ℤ) : ℝ)
  simp only [← hA] at hAi
  have hbd (σ : S) := h₁ N M hN hMN τ (b σ) (m σ) (hm σ) (fun e => w (σ, e)) (fun e => hw (σ, e))
    (fun t e => A t (σ, e)) fun t e => hA t (σ, e)
  simp only [add_assoc (H _)]
  refine integral_log_sum_exp_subtype_sub_le (p := fun σ => |m σ| ≤ ρ)
    (Q := fun t x => q x + A t x) (H := H) (C := C + r) (by positivity) (by positivity)
    (fun x => (integrable_const _).add (hAi x).1) (fun σ => ?_)
    (fun σ _ u => by simpa only [Real.exp_add] using (hAi _).2.const_mul _) fun σ hσ u => ?_
  · obtain ⟨e, he⟩ := (hbd σ).1
    refine ⟨e, ?_⟩
    rw [integral_add (integrable_const _) (hAi _).1, integral_const, probReal_univ, one_smul]
    linarith [neg_le_of_abs_le (hq (σ, e))]
  · simp only [Real.exp_add, integral_const_mul]
    exact mul_le_mul (Real.exp_le_exp.2 ((le_abs_self _).trans (hq _))) ((hbd σ).2 hσ u)
      (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le

end SpinGlasses
