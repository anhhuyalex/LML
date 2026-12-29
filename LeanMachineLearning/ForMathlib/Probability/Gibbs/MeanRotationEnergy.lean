/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.FDerivProdMeasurable
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormSubLe
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FreeEnergyParameterDerivative
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingSpinRotation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplica
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.RotationIncrement
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Small rotations of random fields in a random Gibbs measure

A finite set `X` carries a random energy `H` and random fields `b x a`. The fields are rotated by
the small angles `arctan (w x)` towards fresh independent Gaussian variables `t a`. The angle, the
sign `z x` and the constant `c x` may depend on the point `x`, and the functions `f (τ a)` may also
be random. The mean free energy and the mean averages over replicas are compared with those of the
linear energy `z * w * ∑ a, f' (b a) * t a + c / 2`. The error is the root mean square of
`w ^ 2 * ∑ a, (f'' - x f') (b a) - c`, plus a term of the order of the largest angle.

In a perceptron, `X` is the set of the configurations with one more spin. The angle is
`arctan (1 / √N)` without a teacher. For the fields that are orthogonal to a teacher, it depends on
the overlap with the teacher and on the new spin.

## Main results

* `MeasureTheory.integrable_dotProduct_prod_pi_gaussianReal`: a bounded random vector times an
  independent Gaussian vector is integrable.
* `MeasureTheory.abs_integral_log_sum_exp_add_sub_le`: two perturbations of a random energy.
* `ProbabilityTheory.exists_forall_integral_rotation_energy_le`: the comparison.
* `ProbabilityTheory.exists_forall_integral_rotation_energy_proportional_le`: the comparison if
  `c x` is a constant multiple of `(w x) ^ 2`, with an error that does not contain the angles.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 7, treats one constant
  angle.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix

namespace MeasureTheory

open ProbabilityTheory

/-- The product of a bounded random vector and an independent standard Gaussian vector is
integrable. -/
theorem integrable_dotProduct_prod_pi_gaussianReal {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {v : Ω → ι → ℝ} (hv : Measurable v) {D : ℝ}
    (hD : ∀ z b, |v z b| ≤ D) :
    Integrable (fun p : Ω × (ι → ℝ) => v p.1 ⬝ᵥ p.2)
      (P.prod (Measure.pi fun _ : ι => gaussianReal 0 1)) :=
  integrable_finsetSum _ fun b _ => .bdd_mul (c := D)
    (Integrable.comp_snd (integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1)
      (i := b) (f := fun x : ℝ => x) IsGaussian.integrable_id) P)
    ((measurable_pi_iff.1 hv b).comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun _ => hD _ _)

/-- **Two perturbations of a random energy.** Let `A` and `B` be energies that also depend on an
independent variable `t`. If for every disorder `z` the means over `t` of the logarithms of the
Gibbs averages of `exp A` and `exp B` differ by at most `ε z`, then the mean log-partition functions
of `H + A` and `H + B` differ by at most the mean of `ε`. -/
theorem abs_integral_log_sum_exp_add_sub_le {X Ω T : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Ω] [MeasurableSpace T]
    {P : Measure Ω} {γ : Measure T} [IsProbabilityMeasure P] [IsProbabilityMeasure γ]
    {H : Ω → X → ℝ} {A B : Ω × T → X → ℝ} (hH : ∀ x, Integrable (fun z => H z x) P)
    (hA : ∀ x, Integrable (fun p => H p.1 x + A p x) (P.prod γ))
    (hB : ∀ x, Integrable (fun p => H p.1 x + B p x) (P.prod γ)) {ε : Ω → ℝ} (hε : Integrable ε P)
    (h : ∀ z, |∫ t, Real.log (∫ x, Real.exp (A (z, t) x) ∂Measure.count.tilted (H z)) ∂γ -
        ∫ t, Real.log (∫ x, Real.exp (B (z, t) x) ∂Measure.count.tilted (H z)) ∂γ| ≤ ε z) :
    |∫ z, ∫ t, Real.log (∑ x, Real.exp (H z x + A (z, t) x)) ∂γ ∂P -
      ∫ z, ∫ t, Real.log (∑ x, Real.exp (H z x + B (z, t) x)) ∂γ ∂P| ≤ ∫ z, ε z ∂P := by
  have hH' := (integrable_log_sum_exp hH).comp_fst γ
  have hi {E : Ω × T → X → ℝ} (hE : ∀ x, Integrable (fun p => H p.1 x + E p x) (P.prod γ)) :
      Integrable (fun p => Real.log (∫ x, Real.exp (E p x) ∂Measure.count.tilted (H p.1)))
        (P.prod γ) :=
    ((integrable_log_sum_exp hE).sub hH').congr (.of_forall fun p => sub_eq_of_eq_add'
      (log_sum_exp_add_eq_log_sum_exp_add_log_integral_exp (H p.1) (E p)))
  have key := norm_integral_integral_sub_le_of_forall_norm_sub_le (hi hA) (hi hB) hε h
  simp only [log_sum_exp_add_eq_log_sum_exp_add_log_integral_exp]
  refine le_of_eq_of_le ?_ key
  rw [Real.norm_eq_abs, integral_integral_add hH' (hi hA), integral_integral_add hH' (hi hB),
    add_sub_add_left_eq_sub]

end MeasureTheory

namespace ProbabilityTheory

/-- The mean square of `w ^ 2 * ∑ a, (v a - b a * u a) - c` in a random Gibbs measure is integrable,
if the terms of the sum are bounded. -/
private theorem integrable_integral_sq_rotation_correction {X ι Ω : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {H : Ω → X → ℝ} {b u v : Ω → X → ι → ℝ} {w c : X → ℝ}
    {D r : ℝ} (hH : ∀ x, AEMeasurable (fun ω => H ω x) P) (hb : ∀ x, Measurable fun ω => b ω x)
    (hu : ∀ x a, Measurable fun ω => u ω x a) (hv : ∀ x a, Measurable fun ω => v ω x a)
    (hD : ∀ x a ω, |v ω x a - b ω x a * u ω x a| ≤ D) (hD0 : 0 ≤ D)
    (hwr : ∀ x, Fintype.card ι * w x ^ 2 ≤ r) (hcr : ∀ x, |c x| ≤ r) :
    Integrable (fun ω => ∫ x, (w x ^ 2 * ∑ a, (v ω x a - b ω x a * u ω x a) - c x) ^ 2
      ∂Measure.count.tilted (H ω)) P := by
  have hba (x : X) (a : ι) : Measurable fun ω => b ω x a := measurable_pi_iff.1 (hb x) a
  refine integrable_integral_count_tilted_of_integrable (fun x => hH x) fun x =>
    .of_bound (by fun_prop) ((r * D + r) ^ 2) (ae_of_all _ fun ω => (norm_pow _ 2).trans_le <|
      pow_le_pow_left₀ (norm_nonneg _) ((abs_sub _ _).trans (add_le_add ?_ (hcr x))) 2)
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_card_mul_of_abs_le _ fun a =>
    hD x a ω) (sq_nonneg _)).trans ?_
  rw [← mul_assoc, mul_comm (w x ^ 2)]
  exact mul_le_mul_of_nonneg_right (hwr x) hD0

/-- The first two derivatives of a jointly measurable family of `C²` functions are measurable along
a measurable function. -/
private theorem measurable_deriv_comp_and_deriv_deriv_comp {Ω : Type*} [MeasurableSpace Ω]
    {g : Ω → ℝ → ℝ} (hg : Measurable fun p : Ω × ℝ => g p.1 p.2) (hg2 : ∀ ω, ContDiff ℝ 2 (g ω))
    {y : Ω → ℝ} (hy : Measurable y) : (Measurable fun ω => deriv (g ω) (y ω)) ∧
      Measurable fun ω => deriv (deriv (g ω)) (y ω) := by
  have h1 := measurable_uncurry_of_hasDerivAt hg
    fun ω x => ((hg2 ω).differentiable (by norm_num) x).hasDerivAt
  have h2 := measurable_uncurry_of_hasDerivAt h1 fun ω x =>
    ((contDiff_succ_iff_deriv (n := 1).1 (hg2 ω)).2.2.differentiable (by norm_num) x).hasDerivAt
  exact ⟨h1.comp (measurable_id.prodMk hy), h2.comp (measurable_id.prodMk hy)⟩

variable {Θ : Type*} {f : Θ → ℝ → ℝ} {R D : ℝ}

/-- **Small rotations of random fields in a random Gibbs measure.** The disorder is a random
variable on any probability space. The energy `H`, the fields `b` and the types `τ` are random. The
sign `z`, the angle `arctan (w x)` and the constant `c x` depend on the point `x` of the finite set
`X`. The constant `κ` is a lower bound of the Gibbs average of the exponential of the linear
energy. -/
theorem exists_forall_integral_rotation_energy_le (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (r : ℝ) : ∃ C, 0 ≤ C ∧
      ∀ (X ι : Type*) [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
        [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (H : Ω → X → ℝ) (τ : Ω → ι → Θ) (b : Ω → X → ι → ℝ) (z w c : X → ℝ) (δ κ : ℝ),
      (∀ x, Integrable (fun ω => H ω x) P) →
      (∀ a, Measurable fun p : Ω × ℝ => f (τ p.1 a) p.2) → (∀ x, Measurable fun ω => b ω x) →
      (∀ x, z x ^ 2 = 1) → (∀ x, w x ∈ Icc (0 : ℝ) 1) → (∀ x, w x ^ 2 ≤ δ) →
      (∀ x, Fintype.card ι * w x ^ 2 ≤ r) → (∀ x, |c x| ≤ r) → ∀ A B : Ω × (ι → ℝ) → X → ℝ,
        (∀ p x, A p x = ∑ a, (f (τ p.1 a) (Real.cos (Real.arctan (w x)) * b p.1 x a +
          Real.sin (Real.arctan (w x)) * (z x * p.2 a)) - f (τ p.1 a) (b p.1 x a))) →
        (∀ p x, B p x =
          z x * (w x * ((fun a => deriv (f (τ p.1 a)) (b p.1 x a)) ⬝ᵥ p.2)) + c x / 2) →
      0 < κ → (∀ p, κ ≤ ∫ x, Real.exp (B p x) ∂Measure.count.tilted (H p.1)) →
      ∀ e, e = √(∫ ω, ∫ x, (w x ^ 2 * ∑ a, (deriv (deriv (f (τ ω a))) (b ω x a) -
        b ω x a * deriv (f (τ ω a)) (b ω x a)) - c x) ^ 2 ∂Measure.count.tilted (H ω) ∂P + δ) →
      |∫ ω, ∫ t, Real.log (∑ x, Real.exp (H ω x + B (ω, t) x))
            ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∂P -
          ∫ ω, ∫ t, Real.log (∑ x, Real.exp (H ω x + A (ω, t) x))
            ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∂P| ≤ κ⁻¹ * (C * e) ∧
      ∀ (R : Type*) [Fintype R] (F : (R → X) → ℝ) (K : ℝ), (∀ σ, |F σ| ≤ K) →
        |∫ ω, ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun x =>
              H ω x + A (ω, t) x) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∂P -
          ∫ ω, ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun x =>
              H ω x + B (ω, t) x) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∂P| ≤
                K * (Fintype.card R * (4 * (κ⁻¹ * (C * e)))) := by
  obtain ⟨C, hC, h⟩ := exists_forall_arctan_rotation_energy_le hf hR hD r
  obtain ⟨M, D₁, D, hM, hD₁, hD0, hD⟩ :=
    exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  refine ⟨C, hC, fun X ι _ _ _ _ _ Ω _ P _ H τ b z w c δ κ hH hτ hb hz hw hwδ hwr hcr A B hA hB hκ
    hBκ e he => ?_⟩
  have hu (x : X) (a : ι) := measurable_deriv_comp_and_deriv_deriv_comp (g := fun ω => f (τ ω a))
    (hτ a) (fun _ => (hf _).of_le (by norm_num)) (measurable_pi_iff.1 (hb x) a)
  -- the mean square of the correction
  have hmi : Integrable (fun ω => ∫ x, (w x ^ 2 * ∑ a, (deriv (deriv (f (τ ω a))) (b ω x a) -
      b ω x a * deriv (f (τ ω a)) (b ω x a)) - c x) ^ 2 ∂Measure.count.tilted (H ω)) P :=
    integrable_integral_sq_rotation_correction (fun x => (hH x).aemeasurable) hb
      (fun x a => (hu x a).1) (fun x a => (hu x a).2) (fun _ _ _ => hD _ _) hD0 hwr hcr
  have hδ : 0 ≤ δ := (sq_nonneg _).trans (hwδ (Classical.arbitrary X))
  obtain ⟨hei, hem⟩ := integrable_sqrt_add_const_and_integral_le hmi
    (ae_of_all _ fun ω => integral_nonneg fun x => sq_nonneg _) hδ
  replace hem : κ⁻¹ * (C * _) ≤ κ⁻¹ * (C * e) := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hem.trans_eq he.symm) hC) (inv_nonneg.2 hκ.le)
  replace hei := (hei.const_mul C).const_mul κ⁻¹
  -- the two energies are integrable
  set γ := Measure.pi fun _ : ι => gaussianReal 0 1
  have hfi (a : ι) {u : Ω × (ι → ℝ) → ℝ} (hu : Measurable u) :
      Integrable (fun p => f (τ p.1 a) (u p)) (P.prod γ) :=
    .of_bound ((hτ a).comp (measurable_fst.prodMk hu)).aestronglyMeasurable M
      (ae_of_all _ fun _ => hM _ _)
  have hEA (x : X) : Integrable (fun p => H p.1 x + A p x) (P.prod γ) := by
    simp only [hA]
    exact .add ((hH x).comp_fst γ) (integrable_finsetSum _ fun a _ =>
      (hfi a (by fun_prop)).sub (hfi a (by fun_prop)))
  have hEB (x : X) : Integrable (fun p => H p.1 x + B p x) (P.prod γ) := by
    simp only [hB]
    exact .add ((hH x).comp_fst γ) ((((integrable_dotProduct_prod_pi_gaussianReal
      (measurable_pi_iff.2 fun a => (hu x a).1) fun _ _ => hD₁ _ _).const_mul _).const_mul _).add
        (integrable_const _))
  have key (ω : Ω) := h X ι (H ω) (τ ω) (b ω) z w c δ κ hz hw hwδ hwr hcr (fun x t => A (ω, t) x)
    (fun x t => B (ω, t) x) (fun x t => hA (ω, t) x) (fun x t => hB (ω, t) x) hκ
    (fun t => hBκ (ω, t)) _ rfl
  refine ⟨?_, fun R _ F K hF => ?_⟩
  · refine (abs_integral_log_sum_exp_add_sub_le hH hEB hEA hei fun ω => (key ω).1).trans ?_
    simp only [integral_const_mul]
    exact hem
  · have hK : 0 ≤ K := (abs_nonneg _).trans (hF fun _ => Classical.arbitrary X)
    refine (norm_integral_integral_sub_le_of_forall_norm_sub_le
      (integrable_integral_pi_count_tilted_det (R := R) (fun x => (hEA x).aemeasurable) F)
      (integrable_integral_pi_count_tilted_det (R := R) (fun x => (hEB x).aemeasurable) F)
      (((hei.const_mul 4).const_mul (Fintype.card R : ℝ)).const_mul K)
      fun ω => (key ω).2 R F K hF).trans ?_
    simp only [integral_const_mul]
    gcongr

/-- The mean square of the correction with the angles and of the one without them, for the Gibbs
measures of two energies that differ by at most `r`. -/
private theorem integral_sq_rotation_correction_tilted_le {X : Type*} [Finite X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {H H₀ w : X → ℝ} {n k r : ℝ}
    (hH : ∀ x, |H x - H₀ x| ≤ r) (hn : 0 < n) (hwk : ∀ x, n * w x ^ 2 ≤ k) (S : X → ℝ) (c₀ : ℝ) :
    ∫ x, (w x ^ 2 * S x - n * w x ^ 2 * c₀) ^ 2 ∂Measure.count.tilted H ≤
      ((k + 1) * Real.exp r) ^ 2 * ∫ x, (n⁻¹ * S x - c₀) ^ 2 ∂Measure.count.tilted H₀ := by
  have := isProbabilityMeasure_tilted (μ := (Measure.count : Measure X)) (f := H) .of_finite
  have h := integral_tilted_le_exp_mul_of_abs_sub_le (μ := Measure.count) (E₀ := H₀) (E₁ := H)
    .of_finite .of_discrete hH (f := fun x => (n⁻¹ * S x - c₀) ^ 2) (fun x => sq_nonneg _)
    .of_finite
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (sq_nonneg (k + 1))).trans_eq ?_)
  · rw [← integral_const_mul]
    refine integral_mono .of_finite .of_finite fun x => ?_
    beta_reduce
    rw [show w x ^ 2 * S x - n * w x ^ 2 * c₀ = n * w x ^ 2 * (n⁻¹ * S x - c₀) by field_simp,
      mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      ((hwk x).trans (by linarith)) 2) (sq_nonneg _)
  · rw [mul_pow, ← mul_assoc, ← Real.exp_natCast_mul]
    norm_cast

/-- **Small rotations with a constant that is proportional to the square of the slope.** Let
`c x = n (w x) ^ 2 c₀` with constants `c₀` and `n`, and let `n (w x) ^ 2 ≤ k`. Then the error in
`exists_forall_integral_rotation_energy_le` is governed by the mean square of
`n⁻¹ ∑ a, (f'' - x f') (b a) - c₀`, which does not contain the angles, and by `n⁻¹`. This mean
square can be taken for the Gibbs measure of any energy `H₀` with `|H - H₀| ≤ r`. -/
theorem exists_forall_integral_rotation_energy_proportional_le (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (r : ℝ) {k : ℝ} (hk : 0 ≤ k) : ∃ C, 0 ≤ C ∧
      ∀ (X ι : Type*) [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
        [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (H H₀ : Ω → X → ℝ) (τ : Ω → ι → Θ) (b : Ω → X → ι → ℝ) (z w : X → ℝ) (n c₀ κ : ℝ),
      (∀ x, Integrable (fun ω => H ω x) P) → (∀ x, AEMeasurable (fun ω => H₀ ω x) P) →
      (∀ ω x, |H ω x - H₀ ω x| ≤ r) →
      (∀ a, Measurable fun p : Ω × ℝ => f (τ p.1 a) p.2) → (∀ x, Measurable fun ω => b ω x) →
      (∀ x, z x ^ 2 = 1) → (∀ x, w x ∈ Icc (0 : ℝ) 1) → 0 < n → (∀ x, n * w x ^ 2 ≤ k) →
      Fintype.card ι ≤ r * n → |c₀| ≤ r → ∀ A B : Ω × (ι → ℝ) → X → ℝ,
        (∀ p x, A p x = ∑ a, (f (τ p.1 a) (Real.cos (Real.arctan (w x)) * b p.1 x a +
          Real.sin (Real.arctan (w x)) * (z x * p.2 a)) - f (τ p.1 a) (b p.1 x a))) →
        (∀ p x, B p x = z x * (w x * ((fun a => deriv (f (τ p.1 a)) (b p.1 x a)) ⬝ᵥ p.2)) +
          n * w x ^ 2 * c₀ / 2) →
      0 < κ → (∀ p, κ ≤ ∫ x, Real.exp (B p x) ∂Measure.count.tilted (H p.1)) →
      ∀ e, e = √(∫ ω, ∫ x, (n⁻¹ * ∑ a, (deriv (deriv (f (τ ω a))) (b ω x a) -
        b ω x a * deriv (f (τ ω a)) (b ω x a)) - c₀) ^ 2 ∂Measure.count.tilted (H₀ ω) ∂P + n⁻¹) →
      |∫ ω, ∫ t, Real.log (∑ x, Real.exp (H ω x + B (ω, t) x))
            ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∂P -
          ∫ ω, ∫ t, Real.log (∑ x, Real.exp (H ω x + A (ω, t) x))
            ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∂P| ≤ κ⁻¹ * (C * e) ∧
      ∀ (R : Type*) [Fintype R] (F : (R → X) → ℝ) (K : ℝ), (∀ σ, |F σ| ≤ K) →
        |∫ ω, ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun x =>
              H ω x + A (ω, t) x) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∂P -
          ∫ ω, ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun x =>
              H ω x + B (ω, t) x) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∂P| ≤
                K * (Fintype.card R * (4 * (κ⁻¹ * (C * e)))) := by
  obtain ⟨C, hC, h⟩ := exists_forall_integral_rotation_energy_le hf hR hD (r * k)
  obtain ⟨M, D₁, D, hM, hD₁, hD0, hD⟩ :=
    exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  refine ⟨C * ((k + 1) * Real.exp r), by positivity, fun X ι _ _ _ _ _ Ω _ P _ H H₀ τ b z w n c₀ κ
    hH hH₀ hHr hτ hb hz hw hn hwk hr hc A B hA hB hκ hBκ e he => ?_⟩
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hc
  have hu (x : X) (a : ι) := measurable_deriv_comp_and_deriv_deriv_comp (g := fun ω => f (τ ω a))
    (hτ a) (fun _ => (hf _).of_le (by norm_num)) (measurable_pi_iff.1 (hb x) a)
  obtain ⟨h1, h2⟩ := h X ι P H τ b z w (fun x => n * w x ^ 2 * c₀) (k * n⁻¹) κ hH hτ hb hz hw
    (fun x => by rw [← div_eq_mul_inv, le_div_iff₀' hn]; exact hwk x)
    (fun x => (mul_le_mul_of_nonneg_right hr (sq_nonneg _)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hwk x) hr0))
    (fun x => by
      rw [abs_mul, abs_of_nonneg (by positivity), mul_comm]
      exact mul_le_mul hc (hwk x) (by positivity) hr0) A B hA hB hκ hBκ _ rfl
  -- the error with the angles is at most a constant times the error without them
  have hle : √(∫ ω, ∫ x, (w x ^ 2 * ∑ a, (deriv (deriv (f (τ ω a))) (b ω x a) -
      b ω x a * deriv (f (τ ω a)) (b ω x a)) - n * w x ^ 2 * c₀) ^ 2
        ∂Measure.count.tilted (H ω) ∂P + k * n⁻¹) ≤ (k + 1) * Real.exp r * e := by
    have hs : √n⁻¹ ^ 2 = n⁻¹ := Real.sq_sqrt (by positivity)
    have hmi := integrable_integral_sq_rotation_correction (w := fun _ : X => √n⁻¹)
      (c := fun _ => c₀) hH₀ hb (fun x a => (hu x a).1)
      (fun x a => (hu x a).2) (fun _ _ _ => hD _ _) hD0
      (fun _ => by rw [hs, ← div_eq_mul_inv]; exact (div_le_iff₀ hn).2 hr) fun _ => hc
    simp only [hs] at hmi
    rw [he, ← Real.sqrt_sq (by positivity : 0 ≤ (k + 1) * Real.exp r)]
    rw [← Real.sqrt_mul (sq_nonneg _), mul_add, ← integral_const_mul]
    refine Real.sqrt_le_sqrt (add_le_add (integral_mono_of_nonneg (ae_of_all _ fun ω =>
      integral_nonneg fun x => sq_nonneg _) (hmi.const_mul _) (ae_of_all _ fun ω => ?_))
        (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    swap
    · have h3 : 1 ≤ Real.exp r := Real.one_le_exp hr0
      nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ k + 1)]
    exact integral_sq_rotation_correction_tilted_le (hHr ω) hn hwk _ c₀
  have hle' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hC) (inv_nonneg.2 hκ.le)
  rw [← mul_assoc C] at hle'
  refine ⟨h1.trans hle', fun R _ F K hF => (h2 R F K hF).trans ?_⟩
  have hK : 0 ≤ K := (abs_nonneg _).trans (hF fun _ => Classical.arbitrary X)
  gcongr

end ProbabilityTheory
