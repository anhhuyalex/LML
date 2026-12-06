/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import LeanMachineLearning.ForMathlib.Probability.HasLaw
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.InnerPowMoments

/-!
# Gaussian processes from independent coordinates

Independent Gaussian variables indexed by an arbitrary type form a Gaussian process
(`isGaussianProcess_of_iIndepFun`, for any Gaussian laws and values in any finite-dimensional
real Banach space). The file also gives the first two moments and the covariances of independent
standard Gaussian coordinates and of their scaled copies.  These are the Gaussian inputs of the
countable Gaussian integration by parts used for the Poisson--Dirichlet process and the Ruelle
cascades (Panchenko, *The Sherrington--Kirkpatrick Model*, §2.2–2.5); nothing here depends on
those models.

## Main declarations

* `ProbabilityTheory.isGaussianProcess_of_iIndepFun`,
  `ProbabilityTheory.isGaussianProcess_of_iIndepFun_gaussianReal`,
  `ProbabilityTheory.isGaussianProcess_pi_gaussianReal`;
* `ProbabilityTheory.IsGaussianProcess.sum_elim_scaled`: a Gaussian process stays jointly Gaussian
  with a scaled copy of itself;
* `ProbabilityTheory.integral_gaussianReal_coordinate_scaled_mul_scaled`: the diagonal covariance
  of scaled independent standard Gaussians.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- **Independent Gaussian variables form a Gaussian process**, for any index type, any
Gaussian laws (not necessarily centered or of equal variance) and values in any finite-dimensional
real Banach space: every finite subfamily is jointly Gaussian by `iIndepFun.hasGaussianLaw`. -/
theorem isGaussianProcess_of_iIndepFun {α Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [CompleteSpace E] [BorelSpace E]
    [SecondCountableTopology E] {X : α → Ω → E} (hi : iIndepFun X P)
    (hlaw : ∀ a, HasGaussianLaw (X a) P) :
    IsGaussianProcess X P :=
  ⟨fun _ => (hi.precomp Subtype.val_injective).hasGaussianLaw fun a => hlaw a⟩

/-- Independent standard Gaussian coordinates form a Gaussian process even when the
sample space is not itself a single-coordinate product (the case of standard Gaussian laws of
`isGaussianProcess_of_iIndepFun`). This is the conditioning-friendly
version of `isGaussianProcess_pi_gaussianReal`. -/
theorem isGaussianProcess_of_iIndepFun_gaussianReal
    {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : α → Ω → ℝ} (hi : iIndepFun X P)
    (hlaw : ∀ a, HasLaw (X a) (gaussianReal 0 1) P) :
    IsGaussianProcess X P :=
  isGaussianProcess_of_iIndepFun hi fun a => (hlaw a).hasGaussianLaw

/-- A standard Gaussian process remains jointly Gaussian with any fixed scaled copy. -/
theorem IsGaussianProcess.sum_elim_scaled {α Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : α → Ω → ℝ} (h : IsGaussianProcess X P) (t : ℝ) :
    IsGaussianProcess (Sum.elim X (fun a ω => t * X a ω)) P := by
  have hsum := h.comp_right (fun s : α ⊕ α => Sum.elim id id s)
  have hscaled := hsum.smul (fun s : α ⊕ α => Sum.elim (fun _ => (1 : ℝ))
    (fun _ => t) s)
  convert hscaled using 1
  ext s ω
  cases s <;> simp [smul_eq_mul]

/-- Standard Gaussian coordinates have mean zero under any probability space with
the specified coordinate laws. -/
theorem integral_gaussianReal_coordinate
    {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : α → Ω → ℝ} (hlaw : ∀ a, HasLaw (X a) (gaussianReal 0 1) P)
    (a : α) : ∫ ω, X a ω ∂P = 0 := by
  simpa [integral_id_gaussianReal] using (hlaw a).integral_eq

/-- Standard Gaussian coordinates have unit second moment independently of their
ambient probability space. -/
theorem integral_gaussianReal_coordinate_sq
    {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : α → Ω → ℝ} (hlaw : ∀ a, HasLaw (X a) (gaussianReal 0 1) P)
    (a : α) : ∫ ω, X a ω ^ 2 ∂P = 1 :=
  ((hlaw a).integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)).trans
    integral_sq_gaussianReal_zero_one

/-- The second moment of a standard Gaussian variable about a constant `c` is `1 + c ^ 2`.  The
law makes `P` a probability measure, so this is not assumed. -/
theorem integral_gaussianReal_sub_const_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) (c : ℝ) :
    ∫ ω, (X ω - c) ^ 2 ∂P = 1 + c ^ 2 := by
  have := hX.hasGaussianLaw.isProbabilityMeasure
  have h1 : Integrable X P := hX.hasGaussianLaw.memLp_two.integrable (by norm_num)
  have h2 : Integrable (fun ω => X ω ^ 2) P := hX.hasGaussianLaw.memLp_two.integrable_sq
  have heq : (fun ω => (X ω - c) ^ 2) = fun ω => X ω ^ 2 - 2 * c * X ω + c ^ 2 := by
    funext ω
    ring
  have hsq := integral_gaussianReal_coordinate_sq (X := fun _ : Unit => X) (fun _ => hX) ()
  have hm := integral_gaussianReal_coordinate (X := fun _ : Unit => X) (fun _ => hX) ()
  have h3 : Integrable (fun ω => 2 * c * X ω) P := h1.const_mul _
  have h4 : Integrable (fun ω => X ω ^ 2 - 2 * c * X ω) P := h2.sub h3
  rw [heq, integral_add h4 (integrable_const _), integral_sub h2 h3, integral_const_mul]
  simp [hsq, hm]

/-- The covariance of scaled independent standard Gaussians is diagonal. -/
theorem integral_gaussianReal_coordinate_scaled_mul_scaled
    {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [DecidableEq α]
    {X : α → Ω → ℝ} (hi : iIndepFun X P)
    (hlaw : ∀ a, HasLaw (X a) (gaussianReal 0 1) P)
    (a b : α) (s t : ℝ) :
    ∫ ω, (s * X a ω) * (t * X b ω) ∂P = (s * t) * (if a = b then 1 else 0) := by
  by_cases hab : a = b
  · subst b
    have heq : (fun ω => (s * X a ω) * (t * X a ω)) = fun ω => (s * t) * X a ω ^ 2 := by
      funext ω; ring
    rw [heq, integral_const_mul, integral_gaussianReal_coordinate_sq hlaw]
    simp
  · have hprod : (fun ω => (s * X a ω) * (t * X b ω)) = fun ω => (s * t) * (X a ω * X b ω) := by
      funext ω; ring
    rw [hprod, integral_const_mul,
      (hi.indepFun hab).integral_fun_mul_eq_mul_integral
        (hlaw a).aemeasurable.aestronglyMeasurable
        (hlaw b).aemeasurable.aestronglyMeasurable,
      integral_gaussianReal_coordinate hlaw, zero_mul]
    simp [hab]


/-- The covariance of independent standard Gaussian coordinates and their scaled
copies is diagonal. -/
theorem integral_gaussianReal_coordinate_mul_scaled
    {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [DecidableEq α]
    {X : α → Ω → ℝ} (hi : iIndepFun X P)
    (hlaw : ∀ a, HasLaw (X a) (gaussianReal 0 1) P)
    (a b : α) (t : ℝ) :
    ∫ ω, X a ω * (t * X b ω) ∂P = t * (if a = b then 1 else 0) := by
  simpa using integral_gaussianReal_coordinate_scaled_mul_scaled hi hlaw a b 1 t

/-- An i.i.d. standard Gaussian field indexed by any type is a Gaussian process.
This provides the fixed-index Gaussian hypothesis needed after conditioning on
Poisson block counts and masses; no finite-dimensional truncation is needed. -/
theorem isGaussianProcess_pi_gaussianReal {α : Type*} :
    IsGaussianProcess (fun a (g : α → ℝ) => g a)
      (Measure.infinitePi fun _ : α => gaussianReal 0 1) :=
  isGaussianProcess_of_iIndepFun_gaussianReal
    (iIndepFun_infinitePi (P := fun _ : α => gaussianReal 0 1) (X := fun _ : α => id)
      (fun _ => measurable_id))
    (fun a => hasLaw_eval_infinitePi (fun _ : α => gaussianReal 0 1) a)

end ProbabilityTheory
