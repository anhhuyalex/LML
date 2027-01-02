/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivUpdate
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiFinMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiSum
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.TypedGaussianField
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LinearFieldStein
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Probability.Independence.IntegralIndepFun
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Gaussian integration by parts for a nonlinear energy of a Gaussian field

Let `y` be a centred Gaussian field with covariance `q` on a finite set of configurations, and let
the energy of a Gibbs measure be `u (y s) + h s`, for a smooth function `u`. Then
`𝔼⟨y u'(y)⟩ = 𝔼⟨q(s, s) (u''(y) + u'(y)²)⟩ - 𝔼⟨q(s¹, s²) u'(y(s¹)) u'(y(s²))⟩`.
A centred Gaussian vector is a linear image of a standard one, so this is the identity
`ProbabilityTheory.integral_integral_tilted_field_mul_deriv_eq` for linear fields. The function `u`
may depend on a random type that is independent of the field (`IsTypedGaussianField`), and the
energy may contain the terms of other independent fields.

## Main results

* `ProbabilityTheory.HasGaussianLaw.integral_integral_count_tilted_mul_deriv_eq`: the identity for a
  Gaussian vector.
* `ProbabilityTheory.IsTypedGaussianField.integral_integral_mul_deriv_eq`: the identity for a field
  with a random type.
* `ProbabilityTheory.IsTypedGaussianField.integral_integral_pi_mul_deriv_eq`: the identity for one
  of finitely many independent fields.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, proof of Proposition 6.2.
-/

@[expose] public section

open MeasureTheory Function
open scoped Matrix

namespace ProbabilityTheory

variable {S : Type*} [Finite S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The Gibbs averages on both sides of the identity are measurable in the disorder. -/
private theorem measurable_gibbs_averages {Ω : Type*} [MeasurableSpace Ω] {E y v w : Ω → S → ℝ}
    (hE : ∀ s, Measurable fun ω => E ω s) (hy : ∀ s, Measurable fun ω => y ω s)
    (hv : ∀ s, Measurable fun ω => v ω s) (hw : ∀ s, Measurable fun ω => w ω s)
    (q : S → S → ℝ) :
    Measurable (fun ω => ∫ s, y ω s * v ω s ∂Measure.count.tilted (E ω)) ∧
      Measurable fun ω => (∫ s, q s s * (w ω s + v ω s ^ 2) ∂Measure.count.tilted (E ω)) -
        ∫ τ : Fin 2 → S, q (τ 0) (τ 1) * v ω (τ 0) * v ω (τ 1) ∂Measure.pi fun _ =>
          Measure.count.tilted (E ω) := by
  have hE' : Measurable fun p : Ω × S => E p.1 p.2 := measurable_from_prod_countable_left hE
  refine ⟨measurable_integral_tilted_dep hE' (measurable_from_prod_countable_left fun s =>
    (hy s).mul (hv s)), (measurable_integral_tilted_dep hE' (measurable_from_prod_countable_left
      fun s => ((hw s).add ((hv s).pow_const 2)).const_mul (q s s))).sub ?_⟩
  let G : Kernel Ω (Fin 2 → S) := ⟨fun ω => Measure.pi fun _ : Fin 2 => Measure.count.tilted (E ω),
    Measure.measurable_pi_family fun _ : Fin 2 => measurable_count_tilted _ hE⟩
  have : IsMarkovKernel G := ⟨fun ω => inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Fin 2 => Measure.count.tilted (E ω)))⟩
  have hf : Measurable (uncurry fun ω (τ : Fin 2 → S) =>
      q (τ 0) (τ 1) * v ω (τ 0) * v ω (τ 1)) :=
    measurable_from_prod_countable_left fun τ => by simp only [uncurry]; fun_prop
  exact (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := G)).measurable

omit [Finite S] [MeasurableSingletonClass S] in
/-- The Gibbs average `⟨y w(y)⟩` for a bounded function `w` is at most `D ∑ s, |y s|`. -/
private theorem abs_integral_count_tilted_mul_le [Fintype S] (E y w : S → ℝ) {D : ℝ}
    (hw : ∀ s, |w s| ≤ D) :
    |∫ s, y s * w s ∂Measure.count.tilted E| ≤ D * ∑ s, |y s| := by
  have hD := (abs_nonneg _).trans (hw (Classical.arbitrary S))
  refine abs_integral_tilted_le_of_forall_abs_le (by positivity) fun s => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul (hw s) (Finset.single_le_sum (f := fun s => |y s|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ s)) (abs_nonneg _) hD

/-- An entry of a finite matrix is at most the sum of the absolute values of all entries. -/
private theorem abs_le_sum_sum_abs {S T : Type*} [Fintype S] [Fintype T] (q : S → T → ℝ) (s : S)
    (t : T) : |q s t| ≤ ∑ s, ∑ t, |q s t| :=
  (Finset.single_le_sum (f := fun t => |q s t|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ t)).trans (Finset.single_le_sum (f := fun s => ∑ t, |q s t|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s))

/-- The Gibbs averages on the right side of the identity are bounded. -/
private theorem abs_integral_sub_integral_pi_le [Fintype S] (E v w : S → ℝ) (q : S → S → ℝ)
    {D₁ D₂ : ℝ} (hv : ∀ s, |v s| ≤ D₁) (hw : ∀ s, |w s| ≤ D₂) :
    |(∫ s, q s s * (w s + v s ^ 2) ∂Measure.count.tilted E) -
      ∫ τ : Fin 2 → S, q (τ 0) (τ 1) * v (τ 0) * v (τ 1) ∂Measure.pi fun _ =>
        Measure.count.tilted E| ≤
      (∑ s, ∑ s', |q s s'|) * (D₂ + D₁ ^ 2) + (∑ s, ∑ s', |q s s'|) * D₁ * D₁ := by
  have hD := (abs_nonneg _).trans (hv (Classical.arbitrary S))
  have hD' := (abs_nonneg _).trans (hw (Classical.arbitrary S))
  have hq := abs_le_sum_sum_abs q
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine abs_integral_tilted_le_of_forall_abs_le (by positivity) fun s => ?_
    rw [abs_mul]
    refine mul_le_mul (hq _ _) ((abs_add_le _ _).trans (add_le_add (hw s) ?_)) (abs_nonneg _)
      (by positivity)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hv s) 2
  · refine (norm_integral_le_of_ae_norm_le (μ := Measure.pi fun _ : Fin 2 =>
      Measure.count.tilted E) (f := fun τ => q (τ 0) (τ 1) * v (τ 0) * v (τ 1))
        (.of_forall fun τ => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    gcongr
    exacts [hq _ _, hv _, hv _]

omit [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S] in
/-- A centred Gaussian vector with covariance `q` has the law of a linear image of a standard
Gaussian vector, for a matrix `A` with `A Aᵀ = q`. -/
private theorem HasGaussianLaw.exists_matrix_map_eq_and_sum_mul_eq [Fintype S] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {y : S → Ω → ℝ} (hy : HasGaussianLaw (fun ω s => y s ω) P)
    (hy0 : ∀ s, ∫ ω, y s ω ∂P = 0) {q : S → S → ℝ} (hq : ∀ s s', ∫ ω, y s ω * y s' ω ∂P = q s s') :
    ∃ A : Matrix S S ℝ,
      P.map (fun ω s => y s ω) = (Measure.pi fun _ : S => gaussianReal 0 1).map (A *ᵥ ·) ∧
        ∀ s s', ∑ j, A s j * A s' j = q s s' := by
  have := hy.isProbabilityMeasure
  obtain ⟨A, hA, hAq⟩ := exists_matrix_map_eq_pi_gaussianReal hy hy0
  refine ⟨A, hA, fun s s' => (Eq.trans ?_ (congrFun₂ hAq s s')).trans ?_⟩
  · simp only [Matrix.mul_apply, Matrix.transpose_apply]
  · rw [Matrix.of_apply, covariance_eq_sub (hy.eval s).memLp_two (hy.eval s').memLp_two, hy0]
    simpa using hq s s'

/-- **Gaussian integration by parts for a nonlinear energy.** Let `y` be a centred Gaussian vector
with covariance `q`, indexed by a finite set, and let `⟨·⟩` be the mean for the Gibbs measure with
the energy `u (y s) + h s`, where `u'` and `u''` are bounded. Then
`𝔼⟨y u'(y)⟩ = 𝔼⟨q(s, s) (u''(y) + u'(y)²)⟩ - 𝔼⟨q(s¹, s²) u'(y(s¹)) u'(y(s²))⟩`. -/
theorem HasGaussianLaw.integral_integral_count_tilted_mul_deriv_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {y : S → Ω → ℝ} (hy : HasGaussianLaw (fun ω s => y s ω) P)
    (hy0 : ∀ s, ∫ ω, y s ω ∂P = 0) {q : S → S → ℝ}
    (hq : ∀ s s', ∫ ω, y s ω * y s' ω ∂P = q s s') (h : S → ℝ) {u u' u'' : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : ∀ x, HasDerivAt u' (u'' x) x) {D₁ D₂ : ℝ}
    (hu'b : ∀ x, |u' x| ≤ D₁) (hu''b : ∀ x, |u'' x| ≤ D₂) :
    ∫ ω, ∫ s, y s ω * u' (y s ω) ∂Measure.count.tilted (fun s => u (y s ω) + h s) ∂P =
      ∫ ω, ((∫ s, q s s * (u'' (y s ω) + u' (y s ω) ^ 2)
          ∂Measure.count.tilted (fun s => u (y s ω) + h s)) -
        ∫ τ : Fin 2 → S, q (τ 0) (τ 1) * u' (y (τ 0) ω) * u' (y (τ 1) ω) ∂Measure.pi fun _ =>
          Measure.count.tilted (fun s => u (y s ω) + h s)) ∂P := by
  classical
  have := Fintype.ofFinite S
  have := hy.isProbabilityMeasure
  have hum : Measurable u := (continuous_iff_continuousAt.2 fun x => (hu x).continuousAt).measurable
  have hu'm := (stronglyMeasurable_of_forall_hasDerivAt hu).measurable
  have hu''m := (stronglyMeasurable_of_forall_hasDerivAt hu').measurable
  obtain ⟨A, hA, hcov⟩ := hy.exists_matrix_map_eq_and_sum_mul_eq hy0 hq
  -- both sides are means of functions of the vector, so the vector may be a linear image
  have htrans {F : (S → ℝ) → ℝ} (hF : Measurable F) :
      ∫ ω, F (fun s => y s ω) ∂P = ∫ ξ, F (A *ᵥ ξ) ∂(Measure.pi fun _ : S => gaussianReal 0 1) := by
    rw [← integral_map hy.aemeasurable hF.aestronglyMeasurable, hA,
      integral_map (by fun_prop) hF.aestronglyMeasurable]
  have hm := measurable_gibbs_averages (E := fun (v : S → ℝ) s => u (v s) + h s)
    (y := fun v s => v s) (v := fun v s => u' (v s)) (w := fun v s => u'' (v s))
    (fun s => by fun_prop) (fun s => by fun_prop) (fun s => by fun_prop) (fun s => by fun_prop) q
  have hAm (s : S) : Measurable fun ξ : S → ℝ => (A *ᵥ ξ) s := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  refine (htrans hm.1).trans ?_
  refine Eq.trans ?_ (htrans hm.2).symm
  have key := integral_integral_tilted_field_mul_deriv_eq (μ := (Measure.count : Measure S))
    (P := Measure.pi fun _ : S => gaussianReal 0 1) (c := fun j ξ => ξ j)
    (upd := fun j ξ r => update ξ j r)
    (fun j => IsStdGaussianCoord.pi (μ := fun _ : S => gaussianReal 0 1) (j := j)
      isStdGaussianCoord_gaussianReal)
    (fun j => integrable_comp_eval (μ := fun _ : S => gaussianReal 0 1) (i := j) (f := id)
      IsGaussian.integrable_id)
    (fun j ξ => update_eq_self j ξ) (E := fun ξ s => u ((A *ᵥ ξ) s) + h s)
    (S := fun ξ s => (A *ᵥ ξ) s)
    (measurable_from_prod_countable_left fun s => (hum.comp (hAm s)).add_const (h s))
    (measurable_from_prod_countable_left hAm) (fun _ => .of_finite)
    (w := fun j s => A s j) (fun j => measurable_of_finite _) (W := ∑ s, ∑ j, |A s j|)
    (fun j s => abs_le_sum_sum_abs A s j)
    (fun ξ s => by simp only [Matrix.mulVec, dotProduct, mul_comm]) hu'm hu''m hu'b hu''b hu'
    (fun j ξ s r => hasDerivAt_dotProduct_update (A s) ξ j r)
    (fun j ξ s r => by
      have h1 := (hu _).comp r (hasDerivAt_dotProduct_update (A s) ξ j r)
      rw [mul_comm] at h1
      exact h1.add_const (h s))
  refine key.trans (integral_congr_ae (.of_forall fun ξ => ?_))
  have hsq (s : S) : ∑ j, A s j ^ 2 = q s s := by simp only [← hcov, sq]
  have hov (τ : Fin 2 → S) : q (τ 0) (τ 1) * u' ((A *ᵥ ξ) (τ 0)) * u' ((A *ᵥ ξ) (τ 1)) =
      ∑ j, A (τ 0) j * u' ((A *ᵥ ξ) (τ 0)) * (A (τ 1) j * u' ((A *ᵥ ξ) (τ 1))) := by
    rw [← hcov, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [hsq, hov]
  rw [integral_finsetSum _ fun j _ => Integrable.of_finite]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [sq, ← integral_pi_fin_two_mul_fun]

namespace IsTypedGaussianField

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {κ : Measure X} {ν : Measure Θ}
  {θ : X → Θ} {g : S → X → ℝ} {q : S → S → ℝ} {u u' u'' : Θ → ℝ → ℝ} {D₁ D₂ : ℝ}

/-- **Gaussian integration by parts for an energy with a random type.** The field `g` is centred and
Gaussian with covariance `q`, and the energy is `u (θ x) (g s x) + h s`, for a type `θ x` that is
independent of the field. The derivatives are in the variable of the field. -/
theorem integral_integral_mul_deriv_eq (hg : IsTypedGaussianField κ ν θ g q) (h : S → ℝ)
    (hum : Measurable (uncurry u)) (hu : ∀ t x, HasDerivAt (u t) (u' t x) x)
    (hu' : ∀ t x, HasDerivAt (u' t) (u'' t x) x) (hu'b : ∀ t x, |u' t x| ≤ D₁)
    (hu''b : ∀ t x, |u'' t x| ≤ D₂) :
    ∫ x, ∫ s, g s x * u' (θ x) (g s x)
        ∂Measure.count.tilted (fun s => u (θ x) (g s x) + h s) ∂κ =
      ∫ x, ((∫ s, q s s * (u'' (θ x) (g s x) + u' (θ x) (g s x) ^ 2)
          ∂Measure.count.tilted (fun s => u (θ x) (g s x) + h s)) -
        ∫ τ : Fin 2 → S, q (τ 0) (τ 1) * u' (θ x) (g (τ 0) x) * u' (θ x) (g (τ 1) x)
          ∂Measure.pi fun _ => Measure.count.tilted (fun s => u (θ x) (g s x) + h s)) ∂κ := by
  have := Fintype.ofFinite S
  have := hg.isProbabilityMeasure
  have hu'm := (stronglyMeasurable_uncurry_of_hasDerivAt hum.stronglyMeasurable hu).measurable
  have hu''m := (stronglyMeasurable_uncurry_of_hasDerivAt hu'm.stronglyMeasurable hu').measurable
  have hgm : Measurable fun x s => g s x := measurable_pi_iff.2 hg.measurable_field
  have hlaw : HasGaussianLaw (fun x s => g s x) κ := hg.isGaussianProcess.hasGaussianLaw_pi
  have hc {w : Θ → ℝ → ℝ} (hw : Measurable (uncurry w)) (s : S) :
      Measurable fun p : Θ × (S → ℝ) => w p.1 (p.2 s) :=
    hw.comp (by fun_prop : Measurable fun p : Θ × (S → ℝ) => (p.1, p.2 s))
  have hm := measurable_gibbs_averages (E := fun (p : Θ × (S → ℝ)) s => u p.1 (p.2 s) + h s)
    (y := fun p s => p.2 s) (v := fun p s => u' p.1 (p.2 s)) (w := fun p s => u'' p.1 (p.2 s))
    (fun s => (hc hum s).add_const _) (fun s => by fun_prop) (hc hu'm) (hc hu''m) q
  -- the type is independent of the field, so both sides are iterated means
  have hsplit {F : Θ × (S → ℝ) → ℝ} (hF : Measurable F)
      (hFi : Integrable F ((κ.map θ).prod (κ.map fun x s => g s x))) :
      ∫ x, F (θ x, fun s => g s x) ∂κ = ∫ t, ∫ x, F (t, fun s => g s x) ∂κ ∂(κ.map θ) :=
    (hg.indepFun.integral_comp_prod hg.measurable_type.aemeasurable hgm.aemeasurable hFi).trans
      (integral_congr_ae (.of_forall fun t => integral_map hgm.aemeasurable
        (hF.comp measurable_prodMk_left).aestronglyMeasurable))
  have : IsProbabilityMeasure (κ.map θ) :=
    (Measure.isProbabilityMeasure_map_iff hg.measurable_type.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (κ.map fun x s => g s x) :=
    (Measure.isProbabilityMeasure_map_iff hgm.aemeasurable).2 inferInstance
  refine (hsplit hm.1 ?_).trans (Eq.trans ?_ (hsplit hm.2 (.of_bound hm.2.aestronglyMeasurable _
    (.of_forall fun p => abs_integral_sub_integral_pi_le _ _ _ q (fun s => hu'b _ _)
      fun s => hu''b _ _))).symm)
  · have hi : Integrable (fun v : S → ℝ => D₁ * ∑ s, |v s|) (κ.map fun x s => g s x) :=
      (integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop)) hgm.aemeasurable).2 <|
        (integrable_finsetSum _ fun s _ => ((hlaw.eval s).integrable).abs).const_mul D₁
    exact (hi.comp_snd (κ.map θ)).mono' hm.1.aestronglyMeasurable (.of_forall fun p =>
      abs_integral_count_tilted_mul_le _ _ _ fun s => hu'b _ _)
  · refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    exact hlaw.integral_integral_count_tilted_mul_deriv_eq hg.integral_eq_zero hg.integral_mul_eq h
      (hu t) (hu' t) (hu'b t) (hu''b t)

/-- **Gaussian integration by parts for one of several independent fields with random types.** The
energy is `∑ b, u (θ (x b)) (g s (x b)) + H z s`, for independent copies `x b` of the space of the
field and an independent additional disorder `z`. -/
theorem integral_integral_pi_mul_deriv_eq (hg : IsTypedGaussianField κ ν θ g q) {ι Ω : Type*}
    [Fintype ι] [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {H : Ω → S → ℝ}
    (hH : ∀ s, Measurable fun z => H z s) (hum : Measurable (uncurry u))
    (hu : ∀ t x, HasDerivAt (u t) (u' t x) x) (hu' : ∀ t x, HasDerivAt (u' t) (u'' t x) x)
    (hu'b : ∀ t x, |u' t x| ≤ D₁) (hu''b : ∀ t x, |u'' t x| ≤ D₂) (a : ι) :
    Integrable (fun ω : (ι → X) × Ω => ∫ s, g s (ω.1 a) * u' (θ (ω.1 a)) (g s (ω.1 a))
        ∂Measure.count.tilted (fun s => ∑ b, u (θ (ω.1 b)) (g s (ω.1 b)) + H ω.2 s))
        ((Measure.pi fun _ => κ).prod Q) ∧
    ∫ ω, ∫ s, g s (ω.1 a) * u' (θ (ω.1 a)) (g s (ω.1 a))
        ∂Measure.count.tilted (fun s => ∑ b, u (θ (ω.1 b)) (g s (ω.1 b)) + H ω.2 s)
        ∂((Measure.pi fun _ : ι => κ).prod Q) =
      ∫ ω, ((∫ s, q s s * (u'' (θ (ω.1 a)) (g s (ω.1 a)) + u' (θ (ω.1 a)) (g s (ω.1 a)) ^ 2)
          ∂Measure.count.tilted (fun s => ∑ b, u (θ (ω.1 b)) (g s (ω.1 b)) + H ω.2 s)) -
        ∫ τ : Fin 2 → S, q (τ 0) (τ 1) * u' (θ (ω.1 a)) (g (τ 0) (ω.1 a)) *
          u' (θ (ω.1 a)) (g (τ 1) (ω.1 a)) ∂Measure.pi fun _ => Measure.count.tilted
            (fun s => ∑ b, u (θ (ω.1 b)) (g s (ω.1 b)) + H ω.2 s))
        ∂((Measure.pi fun _ : ι => κ).prod Q) := by
  classical
  have := Fintype.ofFinite S
  have := hg.isProbabilityMeasure
  have hu'm := (stronglyMeasurable_uncurry_of_hasDerivAt hum.stronglyMeasurable hu).measurable
  have hu''m := (stronglyMeasurable_uncurry_of_hasDerivAt hu'm.stronglyMeasurable hu').measurable
  have hθ := hg.measurable_type
  have hgm := hg.measurable_field
  have hc {w : Θ → ℝ → ℝ} (hw : Measurable (uncurry w)) (b : ι) (s : S) :
      Measurable fun ω : (ι → X) × Ω => w (θ (ω.1 b)) (g s (ω.1 b)) :=
    hw.comp (by fun_prop : Measurable fun ω : (ι → X) × Ω => (θ (ω.1 b), g s (ω.1 b)))
  have hm := measurable_gibbs_averages
    (E := fun (ω : (ι → X) × Ω) s => ∑ b, u (θ (ω.1 b)) (g s (ω.1 b)) + H ω.2 s)
    (y := fun ω s => g s (ω.1 a)) (v := fun ω s => u' (θ (ω.1 a)) (g s (ω.1 a)))
    (w := fun ω s => u'' (θ (ω.1 a)) (g s (ω.1 a)))
    (fun s => (Finset.measurable_fun_sum _ fun b _ => hc hum b s).add ((hH s).comp measurable_snd))
    (fun s => by fun_prop) (hc hu'm a) (hc hu''m a) q
  have hgi (s : S) : Integrable (g s) κ := (hg.isGaussianProcess.hasGaussianLaw_eval s).integrable
  have hi1 := (((integrable_finsetSum Finset.univ fun s _ => (integrable_comp_eval
    (μ := fun _ : ι => κ) (i := a) (hgi s)).abs).const_mul D₁).comp_fst Q).mono'
      hm.1.aestronglyMeasurable (.of_forall fun ω =>
        abs_integral_count_tilted_mul_le _ _ _ fun s => hu'b _ _)
  have hi2 : Integrable _ ((Measure.pi fun _ : ι => κ).prod Q) := .of_bound
    hm.2.aestronglyMeasurable _ (.of_forall fun ω => abs_integral_sub_integral_pi_le _ _ _ q
      (fun s => hu'b _ _) fun s => hu''b _ _)
  refine ⟨hi1, ?_⟩
  -- integrate over the pattern `a` first, for fixed values of all other variables
  rw [integral_prod_symm _ hi1, integral_prod_symm _ hi2]
  refine integral_congr_ae ?_
  filter_upwards [hi1.prod_left_ae, hi2.prod_left_ae] with z h1 h2
  rw [integral_pi_eq_integral_update _ a h1, integral_pi_eq_integral_update _ a h2]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hE (y : X) (s : S) : ∑ b, u (θ (update x a y b)) (g s (update x a y b)) + H z s =
      u (θ y) (g s y) + (∑ b ∈ Finset.univ.erase a, u (θ (x b)) (g s (x b)) + H z s) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), update_self, add_assoc]
    congr 2
    exact Finset.sum_congr rfl fun b hb => by rw [update_of_ne (Finset.ne_of_mem_erase hb)]
  simp only [hE, update_self]
  exact hg.integral_integral_mul_deriv_eq _ hum hu hu' hu'b hu''b

end IsTypedGaussianField

end ProbabilityTheory
