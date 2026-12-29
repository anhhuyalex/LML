/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.MeanRotationEnergy
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormSubLe
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FreeEnergyParameterDerivative
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingSpinRotation
import LeanMachineLearning.ForMathlib.Probability.Gibbs.MeanSquareEnergyComparison

/-!
# Gibbs averages of linear Gaussian energies depend continuously on the coefficients

Let `H` be an energy on a finite set `X`, and let `t` be a standard Gaussian vector. The linear
energy with the coefficients `a x` and `u x` is `a x + u x ⬝ᵥ t`. If the coefficients of two linear
energies are bounded and close in mean square for the Gibbs measure of `H`, then the mean free
energies are close, and so are the mean averages of bounded observables of replicas. In the
application the coefficients are functions of an overlap that converges to a constant, and the
overlap is replaced by the constant.

## Main results

* `ProbabilityTheory.integral_sq_add_dotProduct_gaussianReal`: `𝔼 (c + w ⬝ᵥ t)² = c² + ‖w‖²`.
* `ProbabilityTheory.abs_linear_gaussian_energy_sub_le`: the comparison for a fixed energy `H`.
* `ProbabilityTheory.abs_integral_linear_gaussian_energy_sub_le`: the comparison for a random energy
  `H` and random coefficients that are independent of `t`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace ProbabilityTheory

variable {X ι : Type*} [Fintype ι]

/-- An affine function of a standard Gaussian vector is square-integrable, with the second moment
`c² + ‖w‖²`. -/
theorem integral_sq_add_dotProduct_gaussianReal (c : ℝ) (w : ι → ℝ) :
    MemLp (fun t : ι → ℝ => c + w ⬝ᵥ t) 2 (Measure.pi fun _ => gaussianReal 0 1) ∧
      ∫ t : ι → ℝ, (c + w ⬝ᵥ t) ^ 2 ∂(Measure.pi fun _ => gaussianReal 0 1) =
        c ^ 2 + w ⬝ᵥ w := by
  have h := memLp_dotProduct_pi_gaussianReal w
  refine ⟨(memLp_const c).add h, ?_⟩
  have h1 := h.integrable one_le_two
  have h2 : Integrable (fun t : ι → ℝ => c ^ 2 + 2 * c * w ⬝ᵥ t)
      (Measure.pi fun _ => gaussianReal 0 1) := (integrable_const _).add (h1.const_mul _)
  simp only [add_sq]
  rw [integral_add h2 h.integrable_sq,
    integral_add (integrable_const _) (h1.const_mul _), integral_const_mul,
    integral_dotProduct_pi_gaussianReal]
  simp only [sq (w ⬝ᵥ _), integral_dotProduct_mul_dotProduct_pi_gaussianReal]
  simp

/-- The exponential of an affine function of a standard Gaussian vector has the second moment
`exp (2 c + 2 ‖w‖²)`. -/
private theorem memLp_two_exp_add_dotProduct {c r : ℝ} {w : ι → ℝ} (hc : c ≤ r) (hw : w ⬝ᵥ w ≤ r) :
    MemLp (fun t : ι → ℝ => Real.exp (c + w ⬝ᵥ t)) 2 (Measure.pi fun _ => gaussianReal 0 1) ∧
      ∫ t : ι → ℝ, Real.exp (c + w ⬝ᵥ t) ^ 2 ∂(Measure.pi fun _ => gaussianReal 0 1) ≤
        Real.exp (2 * r) ^ 2 := by
  obtain ⟨h1, h2⟩ := memLp_two_exp_dotProduct_and_integral_sq_eq w
  simp only [Real.exp_add, mul_pow]
  refine ⟨h1.const_mul _, ?_⟩
  rw [integral_const_mul, h2]
  simp only [← Real.exp_nsmul, ← Real.exp_add, nsmul_eq_mul, Nat.cast_ofNat]
  exact Real.exp_le_exp.2 (by linarith)

/-- **Two linear Gaussian energies in a Gibbs measure.** Let the coefficients satisfy `a, a' ≤ r`
and `‖u‖², ‖u'‖² ≤ r`, and let the partition function of the second energy be at least `κ > 0`. The
mean free energies and the mean averages over replicas differ by at most a constant times the root
mean square of the difference of the coefficients, for the Gibbs measure of `H`. -/
theorem abs_linear_gaussian_energy_sub_le [Finite X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (H : X → ℝ) {a a' : X → ℝ} {u u' : X → ι → ℝ} {r κ : ℝ}
    (ha : ∀ x, a x ≤ r) (ha' : ∀ x, a' x ≤ r) (hu : ∀ x, u x ⬝ᵥ u x ≤ r)
    (hu' : ∀ x, u' x ⬝ᵥ u' x ≤ r) (hκ : 0 < κ)
    (hκu : ∀ t, κ ≤ ∫ x, Real.exp (a' x + u' x ⬝ᵥ t) ∂Measure.count.tilted H) {e : ℝ}
    (he : e = √(∫ x, ((a x - a' x) ^ 2 + (u x - u' x) ⬝ᵥ (u x - u' x)) ∂Measure.count.tilted H)) :
    |∫ t, Real.log (∫ x, Real.exp (a' x + u' x ⬝ᵥ t) ∂Measure.count.tilted H)
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1) -
        ∫ t, Real.log (∫ x, Real.exp (a x + u x ⬝ᵥ t) ∂Measure.count.tilted H)
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1)| ≤ κ⁻¹ * (2 * Real.exp (2 * r) * e) ∧
      ∀ (R : Type*) [Fintype R] (F : (R → X) → ℝ) (K : ℝ), (∀ σ, |F σ| ≤ K) →
        |∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun x =>
              H x + (a x + u x ⬝ᵥ t)) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) -
          ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun x =>
              H x + (a' x + u' x ⬝ᵥ t)) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)| ≤
          K * (Fintype.card R * (4 * (κ⁻¹ * (Real.exp (2 * r) * e)))) := by
  have := Fintype.ofFinite X
  have hG : IsProbabilityMeasure (Measure.count.tilted H) := isProbabilityMeasure_tilted .of_finite
  have hsub (x : X) (t : ι → ℝ) : a x + u x ⬝ᵥ t - (a' x + u' x ⬝ᵥ t) =
      (a x - a' x) + (u x - u' x) ⬝ᵥ t := by rw [sub_dotProduct]; ring
  have h0 : 0 ≤ ∫ x, ((a x - a' x) ^ 2 + (u x - u' x) ⬝ᵥ (u x - u' x)) ∂Measure.count.tilted H :=
    integral_nonneg fun x => add_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  obtain ⟨hd, hdε⟩ := memLp_two_prod_and_integral_sq_le (G := Measure.count.tilted H)
    fun x => (integral_sq_add_dotProduct_gaussianReal (a x - a' x) (u x - u' x)).imp_right le_of_eq
  simp only [← hsub] at hd hdε
  rw [← Real.sq_sqrt h0, ← he] at hdε
  have hexp {b : X → ℝ} {v : X → ι → ℝ} (hb : ∀ x, b x ≤ r) (hv : ∀ x, v x ⬝ᵥ v x ≤ r) :
      MemLp (fun p : X × (ι → ℝ) => Real.exp (b p.1 + v p.1 ⬝ᵥ p.2)) 2
          ((Measure.count.tilted H).prod (Measure.pi fun _ => gaussianReal 0 1)) ∧
        ∫ p : X × (ι → ℝ), Real.exp (b p.1 + v p.1 ⬝ᵥ p.2) ^ 2
          ∂((Measure.count.tilted H).prod (Measure.pi fun _ => gaussianReal 0 1)) ≤
          Real.exp (2 * r) ^ 2 :=
    (memLp_two_prod_and_integral_sq_le (G := Measure.count.tilted H)
      fun x => memLp_two_exp_add_dotProduct (hb x) (hv x)).imp_right fun h => h.trans_eq (by simp)
  obtain ⟨hA, hAK⟩ := hexp ha hu
  obtain ⟨hB, hBK⟩ := hexp ha' hu'
  have he0 : 0 ≤ e := he ▸ Real.sqrt_nonneg _
  refine ⟨abs_integral_log_integral_exp_sub_le_of_integral_sq_le (Real.exp_pos _).le he0 hκ hd hA hB
    hdε hAK hBK (ae_of_all _ hκu) ?_, fun R _ F K hF =>
      abs_integral_integral_pi_tilted_add_sub_le (Real.exp_pos _).le he0 hκ (fun x => by fun_prop)
        (fun x => by fun_prop) hd hA hB hdε hAK hBK hκu hF⟩
  have hi := (integrable_log_sum_exp (μ := Measure.pi fun _ : ι => gaussianReal 0 1)
    (H := fun t x => H x + (a x + u x ⬝ᵥ t)) fun x => (integrable_const _).add
      ((integrable_const _).add ((memLp_dotProduct_pi_gaussianReal (u x)).integrable one_le_two)))
  refine (hi.sub (integrable_const (Real.log (∑ x, Real.exp (H x))))).congr
    (.of_forall fun t => sub_eq_of_eq_add'
      (log_sum_exp_add_eq_log_sum_exp_add_log_integral_exp H fun x => a x + u x ⬝ᵥ t))

/-- **Two linear Gaussian energies in a random Gibbs measure.** This is
`abs_linear_gaussian_energy_sub_le` for a random energy `H` and random coefficients that are
independent of the Gaussian vector `t`. The error is the root mean square of the difference of the
coefficients for the Gibbs measure of `H` and the disorder. -/
theorem abs_integral_linear_gaussian_energy_sub_le [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : Ω → X → ℝ} (hH : ∀ x, Integrable (fun z => H z x) P)
    {a a' : Ω → X → ℝ} {u u' : Ω → X → ι → ℝ} (ham : ∀ x, Measurable fun z => a z x)
    (ham' : ∀ x, Measurable fun z => a' z x) (hum : ∀ x, Measurable fun z => u z x)
    (hum' : ∀ x, Measurable fun z => u' z x) {r κ : ℝ} (ha : ∀ z x, |a z x| ≤ r)
    (ha' : ∀ z x, |a' z x| ≤ r) (hu : ∀ z x, u z x ⬝ᵥ u z x ≤ r)
    (hu' : ∀ z x, u' z x ⬝ᵥ u' z x ≤ r) (hκ : 0 < κ)
    (hκu : ∀ z t, κ ≤ ∫ x, Real.exp (a' z x + u' z x ⬝ᵥ t) ∂Measure.count.tilted (H z)) {e : ℝ}
    (he : e = √(∫ z, ∫ x, ((a z x - a' z x) ^ 2 + (u z x - u' z x) ⬝ᵥ (u z x - u' z x))
      ∂Measure.count.tilted (H z) ∂P)) :
    |∫ z, ∫ t, Real.log (∑ x, Real.exp (H z x + (a' z x + u' z x ⬝ᵥ t)))
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∂P -
        ∫ z, ∫ t, Real.log (∑ x, Real.exp (H z x + (a z x + u z x ⬝ᵥ t)))
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∂P| ≤ κ⁻¹ * (2 * Real.exp (2 * r) * e) ∧
      ∀ (R : Type*) [Fintype R] (F : (R → X) → ℝ) (K : ℝ), (∀ σ, |F σ| ≤ K) →
        |∫ z, ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun x =>
              H z x + (a z x + u z x ⬝ᵥ t)) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∂P -
          ∫ z, ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun x =>
              H z x + (a' z x + u' z x ⬝ᵥ t)) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∂P| ≤
          K * (Fintype.card R * (4 * (κ⁻¹ * (Real.exp (2 * r) * e)))) := by
  set d : Ω → X → ℝ := fun z x =>
    (a z x - a' z x) ^ 2 + (u z x - u' z x) ⬝ᵥ (u z x - u' z x) with hd
  have hd0 (z x) : 0 ≤ d z x :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  have hdr (z x) : d z x ≤ (r + r) ^ 2 + 4 * r := by
    refine add_le_add ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add (ha z x) (ha' z x))) 2)) ?_
    have h1 : 0 ≤ (u z x + u' z x) ⬝ᵥ (u z x + u' z x) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at h1 ⊢
    linarith [hu z x, hu' z x]
  have hdi : Integrable (fun z => ∫ x, d z x ∂Measure.count.tilted (H z)) P :=
    integrable_integral_count_tilted_of_integrable (fun x => (hH x).aemeasurable) fun x =>
      .of_bound (by have := ham x; have := ham' x; have := hum x; have := hum' x; fun_prop)
        ((r + r) ^ 2 + 4 * r)
        (ae_of_all _ fun z => (Real.norm_of_nonneg (hd0 z x)).trans_le (hdr z x))
  obtain ⟨hei, hem⟩ := integrable_sqrt_add_const_and_integral_le hdi
    (ae_of_all _ fun z => integral_nonneg fun x => hd0 z x) le_rfl
  simp only [add_zero] at hei hem
  replace hem := hem.trans_eq he.symm
  -- the two energies are integrable
  have hE {b : Ω → X → ℝ} {v : Ω → X → ι → ℝ} (hbm : ∀ x, Measurable fun z => b z x)
      (hvm : ∀ x, Measurable fun z => v z x) (hb : ∀ z x, |b z x| ≤ r)
      (hv : ∀ z x, v z x ⬝ᵥ v z x ≤ r) (x : X) :
      Integrable (fun p : Ω × (ι → ℝ) => H p.1 x + (b p.1 x + v p.1 x ⬝ᵥ p.2))
        (P.prod (Measure.pi fun _ => gaussianReal 0 1)) :=
    ((hH x).comp_fst _).add ((Integrable.comp_fst (.of_bound (hbm x).aestronglyMeasurable r
      (ae_of_all _ fun z => hb z x)) _).add (integrable_dotProduct_prod_pi_gaussianReal (D := √r)
        (hvm x) fun z i => Real.abs_le_sqrt ((sq _).trans_le ((Finset.single_le_sum
          (f := fun i => v z x i * v z x i) (fun _ _ => mul_self_nonneg _)
            (Finset.mem_univ i)).trans (hv z x)))))
  have hEa := hE ham hum ha hu
  have hEa' := hE ham' hum' ha' hu'
  have key (z : Ω) := abs_linear_gaussian_energy_sub_le (H z) (fun x => (abs_le.1 (ha z x)).2)
    (fun x => (abs_le.1 (ha' z x)).2) (hu z) (hu' z) hκ (hκu z) rfl
  refine ⟨?_, fun R _ F K hF => ?_⟩
  · refine (abs_integral_log_sum_exp_add_sub_le hH hEa' hEa ((hei.const_mul _).const_mul _)
      fun z => (key z).1).trans ?_
    simp only [integral_const_mul]
    gcongr
  · have hK : 0 ≤ K := (abs_nonneg _).trans (hF fun _ => Classical.arbitrary X)
    refine (norm_integral_integral_sub_le_of_forall_norm_sub_le
      (integrable_integral_pi_count_tilted_det (R := R) (fun x => (hEa x).aemeasurable) F)
      (integrable_integral_pi_count_tilted_det (R := R) (fun x => (hEa' x).aemeasurable) F)
      ((((hei.const_mul _).const_mul _).const_mul 4).const_mul (Fintype.card R : ℝ) |>.const_mul K)
      fun z => (key z).2 R F K hF).trans ?_
    simp only [integral_const_mul]
    gcongr

end ProbabilityTheory
