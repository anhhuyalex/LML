/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherSpinIncrement
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingCavityIdentity
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LinearGaussianEnergy
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FreeEnergyParameterDerivative
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The linear energy of a new spin when the overlap with the teacher is constant

One more spin `ε` in a perceptron with a teacher has a linear Gaussian energy. Its coefficients are
functions of the overlap `R σ` with the teacher (`TeacherSpinIncrement.lean`). This file replaces
`R σ` by a constant `m` in these coefficients. The error is of the order of the root mean square of
`R σ - m` for the Gibbs measure.

## Main results

* `SpinGlasses.exists_forall_abs_integral_teacher_linear_energy_sub_le`: the comparison of the mean
  free energies and of the mean averages over replicas.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 7, treats the case without
  a teacher. The version with a teacher is not in that paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix

namespace SpinGlasses

/-- The slope `(ε - x) / √(1 - x²)` is bounded and Lipschitz on `[-ρ, ρ]` for `ρ < 1`. -/
private theorem exists_forall_abs_slope_le {ρ : ℝ} (hρ : ρ < 1) : ∃ L, 0 ≤ L ∧ ∀ e : ℤˣ,
    ∀ x, |x| ≤ ρ → |(((e : ℤ) : ℝ) - x) / √(1 - x ^ 2)| ≤ L ∧ ∀ x', |x'| ≤ ρ →
      |(((e : ℤ) : ℝ) - x) / √(1 - x ^ 2) - (((e : ℤ) : ℝ) - x') / √(1 - x' ^ 2)| ≤
        L * |x - x'| := by
  have hpos (x : ℝ) (hx : x ∈ Icc (-ρ) ρ) : 1 - x ^ 2 ≠ 0 :=
    (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 ((abs_le.2 hx).trans_lt hρ))).ne'
  have hc (e : ℤˣ) : ContDiffOn ℝ 1 (fun x : ℝ => (((e : ℤ) : ℝ) - x) / √(1 - x ^ 2))
      (Icc (-ρ) ρ) := by
    refine .div (by fun_prop) (.sqrt (by fun_prop) hpos) fun x hx => ?_
    exact (Real.sqrt_pos.2 (sub_pos.2
      ((sq_lt_one_iff_abs_lt_one _).2 ((abs_le.2 hx).trans_lt hρ)))).ne'
  choose L hL using fun e =>
    (hc e).exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  choose K hK using fun e => isCompact_Icc.exists_bound_of_continuousOn (hc e).continuousOn
  have hsum (g : ℤˣ → ℝ) (e : ℤˣ) : g e ≤ ∑ e, |g e| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun e => |g e|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ e))
  refine ⟨∑ e, |K e| + ∑ e, |(L e : ℝ)|, by positivity, fun e x hx => ⟨?_, fun x' hx' => ?_⟩⟩
  · exact ((hK e x (abs_le.1 hx)).trans (hsum K e)).trans (le_add_of_nonneg_right (by positivity))
  · refine ((hL e).dist_le_mul x (abs_le.1 hx) x' (abs_le.1 hx')).trans ?_
    rw [Real.dist_eq]
    exact mul_le_mul_of_nonneg_right ((hsum (fun e => (L e : ℝ)) e).trans
      (le_add_of_nonneg_left (by positivity))) (abs_nonneg _)

/-- The change of the coefficients of the linear energy when `x` is replaced by `m` and the factor
`s` by `1`. Here `p` and `p'` stand for the slopes at `x` and at `m`. -/
private theorem sq_add_mul_sq_le {L r δ ν s p p' q q' c Y : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hν : 0 ≤ ν) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hsν : 1 - s ≤ ν) (hp : |p| ≤ L) (hp' : |p'| ≤ L)
    (hpp : |p - p'| ≤ L * δ) (hq : |q - q'| ≤ 4 * r * δ) (hc : |c| ≤ r) (hY0 : 0 ≤ Y) (hY : Y ≤ r) :
    (q + (s * p) ^ 2 * c / 2 - (q' + p' ^ 2 * c / 2)) ^ 2 + (s * p - p') ^ 2 * Y ≤
      (2 * (4 * r + r * L ^ 2) ^ 2 + 2 * r * L ^ 2) * (δ ^ 2 + ν ^ 2) := by
  have hr : 0 ≤ r := hY0.trans hY
  have h1 : |s * p - p'| ≤ L * (δ + ν) := calc
    _ = |(p - p') - (1 - s) * p| := by congr 1; ring
    _ ≤ |p - p'| + |(1 - s) * p| := abs_sub _ _
    _ ≤ L * δ + ν * L := add_le_add hpp (by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hs1)]
        exact mul_le_mul hsν hp (abs_nonneg _) hν)
    _ = L * (δ + ν) := by ring
  have h2 : |s * p + p'| ≤ 2 * L := calc
    _ ≤ |s * p| + |p'| := abs_add_le _ _
    _ ≤ L + L := add_le_add (by
        rw [abs_mul, abs_of_nonneg hs0]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans hp) hp'
    _ = 2 * L := by ring
  have h3 : |q + (s * p) ^ 2 * c / 2 - (q' + p' ^ 2 * c / 2)| ≤
      (4 * r + r * L ^ 2) * (δ + ν) := calc
    _ = |(q - q') + (s * p - p') * (s * p + p') * (c / 2)| := by congr 1; ring
    _ ≤ |q - q'| + |s * p - p'| * |s * p + p'| * |c / 2| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ 4 * r * δ + L * (δ + ν) * (2 * L) * (r / 2) := by
        rw [abs_div, abs_two]
        gcongr
    _ ≤ (4 * r + r * L ^ 2) * (δ + ν) := by linarith [mul_nonneg hr hν]
  have h4 : (δ + ν) ^ 2 ≤ 2 * (δ ^ 2 + ν ^ 2) := by linarith [sq_nonneg (δ - ν)]
  calc _ ≤ ((4 * r + r * L ^ 2) * (δ + ν)) ^ 2 + (L * (δ + ν)) ^ 2 * r :=
        add_le_add (sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2)
          (mul_le_mul (sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2) hY hY0 (sq_nonneg _))
    _ = ((4 * r + r * L ^ 2) ^ 2 + r * L ^ 2) * (δ + ν) ^ 2 := by ring
    _ ≤ ((4 * r + r * L ^ 2) ^ 2 + r * L ^ 2) * (2 * (δ ^ 2 + ν ^ 2)) := by gcongr
    _ = _ := by ring

/-- The coefficients of the linear energy in terms of the slope `(e - x) / √(1 - x²)` and the factor
`√(n / (n + 1))`. -/
private theorem rotation_slope_eq {n x : ℝ} (hn : 0 < n) (hx : x ^ 2 < 1) (e : ℤˣ) :
    (((e : ℤ) : ℝ) - x) / (√(n + 1) * √(1 - x ^ 2)) =
        √(n / (n + 1)) * ((((e : ℤ) : ℝ) - x) / √(1 - x ^ 2)) * (√n)⁻¹ ∧
      n * ((1 - ((e : ℤ) : ℝ) * x) / (√(n + 1) * √(1 - x ^ 2))) ^ 2 =
        (√(n / (n + 1)) * ((((e : ℤ) : ℝ) - x) / √(1 - x ^ 2))) ^ 2 := by
  have h1 : 0 < 1 - x ^ 2 := sub_pos.2 hx
  have h2 : (1 - ((e : ℤ) : ℝ) * x) ^ 2 = (((e : ℤ) : ℝ) - x) ^ 2 := by
    rcases Int.units_eq_one_or e with h | h <;> rw [h] <;> push_cast <;> ring
  constructor
  · rw [Real.sqrt_div hn.le]
    field_simp
  · simp only [div_pow, mul_pow, h2, Real.sq_sqrt h1.le, Real.sq_sqrt (by positivity : 0 ≤ n + 1),
      Real.sq_sqrt (by positivity : 0 ≤ n / (n + 1))]
    field_simp

/-- The energy `ψ(x) + ψ'(x) (e - x)` of a sign `e` is bounded, and it changes by at most
`4 r |x - m|` if `x` is replaced by `m`. -/
private theorem abs_tangent_energy_le {r x m a b a' b' : ℝ} (hx : |x| ≤ 1) (e : ℤˣ)
    (ha : |a| ≤ r) (hb : |b| ≤ r) (hb' : |b'| ≤ r) (haa : |a - a'| ≤ r * |x - m|)
    (hbb : |b - b'| ≤ r * |x - m|) :
    |a + b * (((e : ℤ) : ℝ) - x)| ≤ 3 * r ∧
      |a + b * (((e : ℤ) : ℝ) - x) - (a' + b' * (((e : ℤ) : ℝ) - m))| ≤ 4 * r * |x - m| := by
  have h2 : |((e : ℤ) : ℝ) - x| ≤ 2 := (abs_sub _ _).trans
    ((add_le_add (Int.abs_units_cast_le_one e) hx).trans_eq one_add_one_eq_two)
  have h0 := abs_nonneg (x - m)
  constructor
  · refine (abs_add_le _ _).trans ((add_le_add ha (abs_mul_le_mul_of_abs_le hb h2)).trans_eq ?_)
    ring
  · calc _ = |(a - a') + (b - b') * (((e : ℤ) : ℝ) - x) - b' * (x - m)| := by congr 1; ring
      _ ≤ |a - a'| + |(b - b') * (((e : ℤ) : ℝ) - x)| + |b' * (x - m)| :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ r * |x - m| + r * |x - m| * 2 + r * |x - m| := add_le_add
          (add_le_add haa (abs_mul_le_mul_of_abs_le hbb h2)) (abs_mul_le_mul_of_abs_le hb' le_rfl)
      _ = 4 * r * |x - m| := by ring

/-- The coefficients `q + p² c / 2` and `p y / √n` of the linear energy are bounded. -/
private theorem abs_coefficient_le {ι : Type*} [Fintype ι] {n r q p c L : ℝ} {y : ι → ℝ}
    (hn : 0 < n) (hr : 0 ≤ r) (hq : |q| ≤ 3 * r) (hp : |p| ≤ L) (hc : |c| ≤ r)
    (hy : y ⬝ᵥ y ≤ r * n) :
    |q + p ^ 2 * c / 2| ≤ 3 * r + r * L ^ 2 ∧
      ((p * (√n)⁻¹) • y) ⬝ᵥ ((p * (√n)⁻¹) • y) ≤ 3 * r + r * L ^ 2 := by
  have hp2 : p ^ 2 ≤ L ^ 2 := sq_le_sq' (abs_le.1 hp).1 (abs_le.1 hp).2
  constructor
  · calc _ ≤ |q| + p ^ 2 * |c| / 2 := (abs_add_le _ _).trans_eq (by
          rw [abs_div, abs_mul, abs_two, abs_of_nonneg (sq_nonneg p)])
      _ ≤ 3 * r + L ^ 2 * r / 2 := by gcongr
      _ ≤ 3 * r + r * L ^ 2 := by linarith [mul_nonneg hr (sq_nonneg L)]
  · calc _ = p ^ 2 * (y ⬝ᵥ y / n) := by
          simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
          rw [div_eq_mul_inv, ← Real.sq_sqrt hn.le]
          simp only [Real.sqrt_sq (Real.sqrt_nonneg n)]
          ring
      _ ≤ L ^ 2 * r := mul_le_mul hp2 ((div_le_iff₀ hn).2 hy)
          (div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) hn.le) (sq_nonneg L)
      _ ≤ 3 * r + r * L ^ 2 := by linarith

/-- The root mean square of the difference of the coefficients `(a, (√n)⁻¹ p y)` of two linear
energies is at most `√C₀` times the root mean square of `R σ - m` and `ν`. -/
private theorem sqrt_integral_coefficient_sub_sq_le {S ι : Type*} [Finite S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → S → ℝ} {y : Ω → S → ι → ℝ} {R : S → ℝ}
    {n r m ν C₀ : ℝ} (hn : 0 < n) (hH : ∀ σ, Integrable (fun z => H z σ) P)
    (hy : ∀ z σ, y z σ ⬝ᵥ y z σ ≤ r * n) (hC₀ : 0 ≤ C₀) {p p' a a' : S × ℤˣ → ℝ}
    (hd : ∀ x Y, 0 ≤ Y → Y ≤ r → (a x - a' x) ^ 2 + (p x - p' x) ^ 2 * Y ≤
      C₀ * ((R x.1 - m) ^ 2 + ν ^ 2)) {e : ℝ}
    (he : e = √(∫ z, ∫ σ, (R σ - m) ^ 2 ∂Measure.count.tilted (H z) ∂P + ν ^ 2)) :
    √(∫ z, ∫ x : S × ℤˣ, ((a x - a' x) ^ 2 +
      ((p x * (√n)⁻¹) • y z x.1 - (p' x * (√n)⁻¹) • y z x.1) ⬝ᵥ
        ((p x * (√n)⁻¹) • y z x.1 - (p' x * (√n)⁻¹) • y z x.1))
      ∂Measure.count.tilted (fun x => H z x.1) ∂P) ≤ √C₀ * e := by
  have hY0 (z σ) : 0 ≤ y z σ ⬝ᵥ y z σ := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hprob (z : Ω) := isProbabilityMeasure_tilted (μ := (Measure.count : Measure S))
    (f := H z) .of_finite
  have hi : Integrable (fun z => ∫ σ, (R σ - m) ^ 2 ∂Measure.count.tilted (H z)) P :=
    integrable_integral_count_tilted_of_integrable (fun σ => (hH σ).aemeasurable)
      fun σ => integrable_const _
  rw [he, ← Real.sqrt_mul hC₀]
  refine Real.sqrt_le_sqrt ?_
  calc _ ≤ ∫ z, C₀ * (∫ σ, (R σ - m) ^ 2 ∂Measure.count.tilted (H z) + ν ^ 2) ∂P := by
        refine integral_mono_of_nonneg (.of_forall fun z => integral_nonneg fun x => add_nonneg
          (sq_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
          ((hi.add (integrable_const _)).const_mul _) (.of_forall fun z => ?_)
        calc _ ≤ ∫ x : S × ℤˣ, C₀ * ((R x.1 - m) ^ 2 + ν ^ 2)
              ∂Measure.count.tilted fun x => H z x.1 := by
              refine integral_mono .of_finite .of_finite fun x => ?_
              refine Eq.trans_le ?_ (hd x (y z x.1 ⬝ᵥ y z x.1 / n) (div_nonneg (hY0 _ _) hn.le)
                ((div_le_iff₀ hn).2 (hy _ _)))
              simp only [← sub_smul, ← sub_mul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
              rw [← mul_assoc, mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt hn.le]
              ring
          _ = _ := by
              rw [integral_count_tilted_prod_units]
              simp only [add_self_div_two]
              rw [integral_const_mul, integral_add .of_finite .of_finite, integral_const]
              simp
    _ = _ := by
        rw [integral_const_mul, integral_add hi (integrable_const _), integral_const]
        simp

/-- The comparison of two linear energies `q + p g + p² c / 2` of a configuration and a new spin,
where `g` is the Gaussian field `(y ⬝ᵥ t) / √n`. The hypothesis `hd` bounds the squared difference
of the coefficients by `(R σ - m)² + ν²`, and the slope `p'` is proportional to `ε - m`. -/
private theorem abs_integral_slope_energy_sub_le {S ι : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → S → ℝ} {y : Ω → S → ι → ℝ} {R : S → ℝ}
    {n r L c m b ν C₀ : ℝ} (hn : 0 < n) (hH : ∀ σ, Integrable (fun z => H z σ) P)
    (hym : ∀ σ, Measurable fun z => y z σ) (hy : ∀ z σ, y z σ ⬝ᵥ y z σ ≤ r * n) (hc : |c| ≤ r)
    (hm : |m| ≤ 1) {p p' q q' : S × ℤˣ → ℝ} (hp : ∀ x, |p x| ≤ L) (hp' : ∀ x, |p' x| ≤ L)
    (hq : ∀ x, |q x| ≤ 3 * r) (hq' : ∀ x, |q' x| ≤ 3 * r)
    (hpb : ∀ x, p' x = (((x.2 : ℤ) : ℝ) - m) * b) (hC₀ : 0 ≤ C₀)
    (hd : ∀ x Y, 0 ≤ Y → Y ≤ r → (q x + p x ^ 2 * c / 2 - (q' x + p' x ^ 2 * c / 2)) ^ 2 +
      (p x - p' x) ^ 2 * Y ≤ C₀ * ((R x.1 - m) ^ 2 + ν ^ 2)) {e κ : ℝ}
    (he : e = √(∫ z, ∫ σ, (R σ - m) ^ 2 ∂Measure.count.tilted (H z) ∂P + ν ^ 2))
    (hκ : κ = Real.exp (-(3 * r + r * L ^ 2)) / 2) :
    |∫ z, ∫ t, Real.log (∑ x, Real.exp (H z x.1 +
            (q' x + (p' x * ((√n)⁻¹ * (y z x.1 ⬝ᵥ t)) + p' x ^ 2 * c / 2))))
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∂P -
        ∫ z, ∫ t, Real.log (∑ x, Real.exp (H z x.1 +
            (q x + (p x * ((√n)⁻¹ * (y z x.1 ⬝ᵥ t)) + p x ^ 2 * c / 2))))
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∂P| ≤
        κ⁻¹ * (2 * Real.exp (2 * (3 * r + r * L ^ 2)) * √C₀) * e ∧
      ∀ (K : Type*) [Fintype K] (F : (K → S × ℤˣ) → ℝ) (A : ℝ), (∀ σ, |F σ| ≤ A) →
        |∫ z, ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : K => Measure.count.tilted fun x : S × ℤˣ =>
              H z x.1 + (q x + (p x * ((√n)⁻¹ * (y z x.1 ⬝ᵥ t)) + p x ^ 2 * c / 2)))
              ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∂P -
          ∫ z, ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : K => Measure.count.tilted fun x : S × ℤˣ =>
              H z x.1 + (q' x + (p' x * ((√n)⁻¹ * (y z x.1 ⬝ᵥ t)) + p' x ^ 2 * c / 2)))
              ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∂P| ≤ A * (Fintype.card K *
            (2 * (κ⁻¹ * (2 * Real.exp (2 * (3 * r + r * L ^ 2)) * √C₀) * e))) := by
  have hr : 0 ≤ r := (abs_nonneg c).trans hc
  have hY0 (z σ) : 0 ≤ y z σ ⬝ᵥ y z σ := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hlin (p q : ℝ) (z σ) (t : ι → ℝ) : q + (p * ((√n)⁻¹ * (y z σ ⬝ᵥ t)) + p ^ 2 * c / 2) =
      q + p ^ 2 * c / 2 + ((p * (√n)⁻¹) • y z σ) ⬝ᵥ t := by
    rw [smul_dotProduct, smul_eq_mul]
    ring
  have hb (z x) := abs_coefficient_le hn hr (hq x) (hp x) hc (hy z x.1)
  have hb' (z x) := abs_coefficient_le hn hr (hq' x) (hp' x) hc (hy z x.1)
  obtain ⟨h1, h2⟩ := abs_integral_linear_gaussian_energy_sub_le (fun x : S × ℤˣ => hH x.1)
    (a := fun _ x => q x + p x ^ 2 * c / 2) (a' := fun _ x => q' x + p' x ^ 2 * c / 2)
    (u := fun z x => (p x * (√n)⁻¹) • y z x.1) (u' := fun z x => (p' x * (√n)⁻¹) • y z x.1)
    (fun x => measurable_const) (fun x => measurable_const) (fun x => (hym x.1).fun_const_smul _)
    (fun x => (hym x.1).fun_const_smul _) (fun z x => (hb z x).1) (fun z x => (hb' z x).1)
    (fun z x => (hb z x).2) (fun z x => (hb' z x).2) (κ := κ) (by rw [hκ]; positivity)
    (fun z t => by
      refine hκ.trans_le ((half_exp_neg_le_integral_exp_sub_mul_count_tilted (H z)
        (fun σ => b * ((√n)⁻¹ * (y z σ ⬝ᵥ t))) (fun _ => hm)
        (c := fun x => q' x + p' x ^ 2 * c / 2) fun x => (abs_le.1 (hb' z x).1).1).trans_eq ?_)
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [smul_dotProduct, smul_eq_mul, hpb]
      ring_nf) rfl
  have hle := sqrt_integral_coefficient_sub_sq_le hn hH hy hC₀
    (a := fun x => q x + p x ^ 2 * c / 2) (a' := fun x => q' x + p' x ^ 2 * c / 2) hd he
  simp only [hlin]
  have hA0 : 0 ≤ κ⁻¹ := by rw [hκ]; positivity
  constructor
  · refine h1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity))
      hA0).trans_eq (by ring))
  · intro K _ F A hF
    have hA : 0 ≤ A := (abs_nonneg _).trans (hF fun _ => Classical.arbitrary _)
    calc _ ≤ _ := h2 K F A hF
      _ ≤ A * (Fintype.card K *
          (4 * (κ⁻¹ * (Real.exp (2 * (3 * r + r * L ^ 2)) * (√C₀ * e))))) := by gcongr
      _ = _ := by ring

/-- **The linear energy for a constant overlap with the teacher.** Let `y z σ` be random vectors
with `‖y‖² ≤ r n`, and let `t` be an independent standard Gaussian vector. The new spin `ε` has the
energy `ψ(R) + ψ'(R) (ε - R)`, a linear energy with the slope `(ε - R) / √(1 - R²)`, and the
variance term of the rotation. If the overlap `R σ` is replaced by the constant `m`, then the mean
free energy and the mean averages over replicas change by at most a constant times `e`. Here `e` is
the root mean square of `R σ - m`, plus a term of the order `n⁻¹`. The functions `ψ` and `ψ'` are
bounded by `r` on `[-ρ, ρ]`, and they satisfy a Lipschitz bound at `m` with the constant `r`. The
constant depends only on `r` and on `ρ < 1`. -/
theorem exists_forall_abs_integral_teacher_linear_energy_sub_le (r : ℝ) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ C, 0 ≤ C ∧ ∀ (n : ℝ), 0 < n → ∀ (S ι : Type*) [Fintype S] [Nonempty S] [MeasurableSpace S]
      [MeasurableSingletonClass S] [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (H : Ω → S → ℝ) (y : Ω → S → ι → ℝ) (R : S → ℝ) (m : ℝ),
      (∀ σ, Integrable (fun z => H z σ) P) → (∀ σ, Measurable fun z => y z σ) →
      (∀ z σ, y z σ ⬝ᵥ y z σ ≤ r * n) → (∀ σ, |R σ| ≤ ρ) → |m| ≤ ρ → ∀ ψ ψ' : ℝ → ℝ,
      (∀ x, |x| ≤ ρ → (|ψ x| ≤ r ∧ |ψ' x| ≤ r) ∧ |ψ x - ψ m| ≤ r * |x - m| ∧
        |ψ' x - ψ' m| ≤ r * |x - m|) → ∀ c, |c| ≤ r →
      ∀ B B₀ : Ω × (ι → ℝ) → S × ℤˣ → ℝ,
        (∀ p x, B p x = ψ (R x.1) + ψ' (R x.1) * (((x.2 : ℤ) : ℝ) - R x.1) +
          ((((x.2 : ℤ) : ℝ) - R x.1) / (√(n + 1) * √(1 - R x.1 ^ 2)) * (y p.1 x.1 ⬝ᵥ p.2) +
            n * ((1 - ((x.2 : ℤ) : ℝ) * R x.1) / (√(n + 1) * √(1 - R x.1 ^ 2))) ^ 2 * c / 2)) →
        (∀ p x, B₀ p x = ψ m + ψ' m * (((x.2 : ℤ) : ℝ) - m) +
          ((((x.2 : ℤ) : ℝ) - m) / √(1 - m ^ 2) * ((√n)⁻¹ * (y p.1 x.1 ⬝ᵥ p.2)) +
            ((((x.2 : ℤ) : ℝ) - m) / √(1 - m ^ 2)) ^ 2 * c / 2)) →
      ∀ e, e = √(∫ z, ∫ σ, (R σ - m) ^ 2 ∂Measure.count.tilted (H z) ∂P + n⁻¹ ^ 2) →
      |∫ z, ∫ t, Real.log (∑ x : S × ℤˣ, Real.exp (H z x.1 + B₀ (z, t) x))
            ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∂P -
          ∫ z, ∫ t, Real.log (∑ x : S × ℤˣ, Real.exp (H z x.1 + B (z, t) x))
            ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∂P| ≤ C * e ∧
      ∀ (K : Type*) [Fintype K] (F : (K → S × ℤˣ) → ℝ) (A : ℝ), (∀ σ, |F σ| ≤ A) →
        |∫ z, ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : K => Measure.count.tilted fun x : S × ℤˣ =>
              H z x.1 + B (z, t) x) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∂P -
          ∫ z, ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : K => Measure.count.tilted fun x : S × ℤˣ =>
              H z x.1 + B₀ (z, t) x) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∂P| ≤
            A * (Fintype.card K * (2 * (C * e))) := by
  obtain ⟨L, hL, hs⟩ := exists_forall_abs_slope_le hρ
  set r₁ := 3 * r + r * L ^ 2
  set C₀ := 2 * (4 * r + r * L ^ 2) ^ 2 + 2 * r * L ^ 2
  set κ := Real.exp (-r₁) / 2 with hκ
  refine ⟨κ⁻¹ * (2 * Real.exp (2 * r₁) * √C₀), by positivity, fun n hn S ι _ _ _ _ _ Ω _ P _ H y R m
    hH hym hy hR hm ψ ψ' hψ c hc B B₀ hB hB₀ e he => ?_⟩
  have hr : 0 ≤ r := (abs_nonneg c).trans hc
  have hρ1 {x : ℝ} (hx : |x| ≤ ρ) : x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (hx.trans_lt hρ)
  have hY0 (z σ) : 0 ≤ y z σ ⬝ᵥ y z σ := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  set s := √(n / (n + 1))
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 ((div_le_one (by positivity)).2 (by linarith))
  have hsn : 1 - s ≤ n⁻¹ := by
    have h1 : n / (n + 1) ≤ s := Real.le_sqrt_of_sq_le (pow_le_of_le_one (by positivity)
      ((div_le_one (by positivity)).2 (by linarith)) two_ne_zero)
    have h2 : 1 - n / (n + 1) = (n + 1)⁻¹ := by field_simp; ring
    linarith [inv_anti₀ hn (by linarith : n ≤ n + 1)]
  -- the coefficients of the two energies
  let p : S × ℤˣ → ℝ := fun x => s * ((((x.2 : ℤ) : ℝ) - R x.1) / √(1 - R x.1 ^ 2))
  let p' : S × ℤˣ → ℝ := fun x => (((x.2 : ℤ) : ℝ) - m) / √(1 - m ^ 2)
  let q : S × ℤˣ → ℝ := fun x => ψ (R x.1) + ψ' (R x.1) * (((x.2 : ℤ) : ℝ) - R x.1)
  let q' : S × ℤˣ → ℝ := fun x => ψ m + ψ' m * (((x.2 : ℤ) : ℝ) - m)
  have hp (x) : |p x| ≤ L := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans (hs x.2 _ (hR x.1)).1
  have hq (x : S × ℤˣ) := abs_tangent_energy_le ((hR x.1).trans hρ.le) x.2 (hψ _ (hR x.1)).1.1
    (hψ _ (hR x.1)).1.2 (hψ m hm).1.2 (hψ _ (hR x.1)).2.1 (hψ _ (hR x.1)).2.2
  have hq' (x : S × ℤˣ) := (abs_tangent_energy_le (m := m) (hm.trans hρ.le) x.2 (hψ m hm).1.1
    (hψ m hm).1.2 (hψ m hm).1.2 (hψ m hm).2.1 (hψ m hm).2.2).1
  have hBe (w : Ω × (ι → ℝ)) (x) : B w x =
      q x + (p x * ((√n)⁻¹ * (y w.1 x.1 ⬝ᵥ w.2)) + p x ^ 2 * c / 2) := by
    obtain ⟨h1, h2⟩ := rotation_slope_eq hn (hρ1 (hR x.1)) x.2
    rw [hB, h1, h2, mul_assoc _ (√n)⁻¹]
  simp only [hBe, hB₀]
  refine abs_integral_slope_energy_sub_le (p := p) (p' := p') (q := q) (q' := q') hn hH hym hy hc
    (hm.trans hρ.le) hp (fun x => (hs x.2 m hm).1) (fun x => (hq x).1) hq'
    (fun x => div_eq_mul_inv _ _) (by positivity) (fun x Y hY hYr => ?_) he hκ
  rw [← sq_abs (R x.1 - m)]
  exact sq_add_mul_sq_le hL (abs_nonneg _) (by positivity) (Real.sqrt_nonneg _) hs1 hsn
    (hs x.2 _ (hR x.1)).1 (hs x.2 m hm).1 ((hs x.2 _ (hR x.1)).2 m hm) (hq x).2 hc hY hYr

end SpinGlasses
