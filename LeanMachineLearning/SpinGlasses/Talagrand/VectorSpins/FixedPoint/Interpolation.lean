/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.ForMathlib.Probability.Gibbs.GaussianFieldDecoupling
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.FixedPoint.Bounds
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaCavity
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Model.Energy
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Geometry
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The interpolation behind the contraction (Talagrand, existence part of Theorem 1.12.2)

To move from one pair of matrices `(q, ρ)` to another `(q̂, ρ̂)` the book uses the path (1.386)
together with the Gaussian field `Y(t) = √t Y¹ + √(1-t) Y²`.  This file proves the Lipschitz
estimate for the expected replica Gibbs average of the field model: the derivative is bounded by
`2 (n+1)² β² M d ε` along the path, where `ε` bounds the Frobenius distance between the pairs.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators
namespace SpinGlasses

variable {α : Type*} [MeasurableSpace α]

/-- The `R`-replica Gibbs average of `F` for the field model (1.371) with Gaussian field `y`:
`∫ F d(μ_{y})^{⊗R}`, where `μ_y` is `μ` tilted by `skVectorFieldExponent`.  The fixed-point maps of
(1.372)--(1.373) are the disorder averages of these quantities for `F = ξᵤ(σ¹) ξᵥ(σ²)` and
`F = ξᵤ(σ¹) ξᵥ(σ¹)`. -/
noncomputable def skVectorFieldAverage {d : ℕ} {R : Type*} [Fintype R] (μ : Measure α)
    (ξ : α → Fin d → ℝ) (β : ℝ) (ρ q : Fin d → Fin d → ℝ) (F : (R → α) → ℝ)
    (y : Fin d → ℝ) : ℝ :=
  ∫ σ : R → α, F σ ∂(Measure.pi fun _ : R => μ.tilted (skVectorFieldExponent ξ β ρ q y))

/-- The defining formula of `skVectorFieldAverage`, for rewriting. -/
theorem skVectorFieldAverage_def {d : ℕ} {R : Type*} [Fintype R] (μ : Measure α) (ξ : α → Fin d → ℝ)
    (β : ℝ) (ρ q : Fin d → Fin d → ℝ) (F : (R → α) → ℝ) (y : Fin d → ℝ) :
    skVectorFieldAverage μ ξ β ρ q F y =
      ∫ σ : R → α, F σ ∂(Measure.pi fun _ : R => μ.tilted (skVectorFieldExponent ξ β ρ q y)) := rfl

omit [MeasurableSpace α] in
/-- The field exponent (1.371) as a linear combination of the products `ξᵤ ξᵥ`. -/
theorem skVectorFieldExponent_eq_sum_prod {D : Type*} [Fintype D] (ξ : α → D → ℝ) (β : ℝ)
    (ρ q : D → D → ℝ) (y : D → ℝ) (a : α) :
    skVectorFieldExponent ξ β ρ q y a = ∑ u, y u * ξ a u +
      ∑ j : D × D, β ^ 2 / 2 * (ρ j.1 j.2 - q j.1 j.2) * (ξ a j.1 * ξ a j.2) := by
  rw [skVectorFieldExponent_def, Fintype.sum_prod_type, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun u _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

omit [MeasurableSpace α] in
/-- The field exponent along the path (1.386), in the coefficient form of the replica derivative
theorem. -/
theorem skVectorFieldExponent_interpolation_eq {D : Type*} [Fintype D] (ξ : α → D → ℝ) (β : ℝ)
    (ρ q ρ' q' : D → D → ℝ) (z : D ⊕ D → ℝ) (r : ℝ) (a : α) :
    skVectorFieldExponent ξ β (fun u v => r * ρ u v + (1 - r) * ρ' u v)
        (fun u v => r * q u v + (1 - r) * q' u v)
        (fun x => √r * z (Sum.inl x) + √(1 - r) * z (Sum.inr x)) a =
      ∑ k : D ⊕ D, Sum.elim (fun _ r => √r) (fun _ r => √(1 - r)) k r * z k *
          ξ a (Sum.elim id id k) +
        ∑ j : D × D, β ^ 2 / 2 * ((r * ρ j.1 j.2 + (1 - r) * ρ' j.1 j.2) -
          (r * q j.1 j.2 + (1 - r) * q' j.1 j.2)) * (ξ a j.1 * ξ a j.2) := by
  simp only [skVectorFieldExponent_eq_sum_prod, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    id_eq, add_mul, Finset.sum_add_distrib]

/-- **The replica derivative of the field model for a matrix kernel.** For the Gibbs measures with
the field exponent (1.371) at a random field `y ω`, and the kernels `c ∑ᵤᵥ ξᵤ(x) ξᵥ(x') Δᵤᵥ`, and
`c ∑ᵤᵥ ξᵤ(x) ξᵥ(x) Δ¹ᵤᵥ` on the diagonal, the derivative expression of a bounded observable of `n`
replicas is at most `(4 n² C + 2 n C₁) M`, where `C`, `C₁` bound the two kernels. -/
theorem abs_two_mul_integral_replicaPairAverage_spin_kernel_add_le {d : ℕ} {Ω R : Type*}
    [MeasurableSpace Ω] [Fintype R] [LinearOrder R] (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → Fin d → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u))
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (β : ℝ) (ρ q : Fin d → Fin d → ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P] {y : Ω → Fin d → ℝ}
    (hy : ∀ u, Measurable fun ω => y ω u) {F : (R → α) → ℝ} (hF : Measurable F) {M : ℝ}
    (hFb : ∀ σ, |F σ| ≤ M) {c C C₁ : ℝ} {Δ Δ₁ : Fin d → Fin d → ℝ}
    (hΔ : ∀ a b, |c * ∑ u, ∑ v, ξ a u * ξ b v * Δ u v| ≤ C)
    (hΔ₁ : ∀ a, |c * ∑ u, ∑ v, ξ a u * ξ a v * Δ₁ u v| ≤ C₁) :
    |2 * ∫ ω, replicaPairAverage (μ.tilted (skVectorFieldExponent ξ β ρ q (y ω))) F
          (fun a b => c * ∑ u, ∑ v, ξ a u * ξ b v * Δ u v) ∂P +
        ∫ ω, replicaDiff (μ.tilted (skVectorFieldExponent ξ β ρ q (y ω))) F
          (fun a => c * ∑ u, ∑ v, ξ a u * ξ a v * Δ₁ u v) ∂P| ≤
      (4 * (Fintype.card R : ℝ) ^ 2 * C + 2 * Fintype.card R * C₁) * M :=
  abs_two_mul_integral_replicaPairAverage_add_le_mul
    (measurable_skVectorFieldExponent_uncurry ξ hξ β ρ q hy)
    (fun ω => isProbabilityMeasure_tilted
      (integrable_exp_skVectorFieldExponent μ ξ hξ hbound β ρ q (y ω))) hF hFb
    ((measurable_double_sum_spin_mul ξ hξ Δ).const_mul c) hΔ
    (((measurable_double_sum_spin_mul ξ hξ Δ₁).const_mul c).comp (f := fun x => (x, x))
      (by fun_prop)) hΔ₁

/-- **The derivative along the path (1.386)** (first step of the contraction): at every interior
time the expected replica Gibbs average has a derivative of absolute value at most
`2 (n+1)² β² M d ε`, where `ε` bounds the Frobenius distance of the two pairs of matrices. -/
theorem hasDerivAt_skVectorFieldAverage_interpolation {d : ℕ} {Ω R : Type*} [MeasurableSpace Ω]
    [Fintype R] (μ : Measure α) [IsProbabilityMeasure μ] (ξ : α → Fin d → ℝ)
    (hξ : ∀ u, Measurable (fun a => ξ a u)) (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (β : ℝ)
    (ρ q ρ' q' : Fin d → Fin d → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hρε : ∑ u, ∑ v, (ρ u v - ρ' u v) ^ 2 ≤ ε ^ 2)
    (hqε : ∑ u, ∑ v, (q u v - q' u v) ^ 2 ≤ ε ^ 2)
    (F : (R → α) → ℝ) (hF : Measurable F) {M : ℝ} (hM : 0 ≤ M) (hFb : ∀ σ, |F σ| ≤ M)
    {P : Measure Ω} {Z : Fin d ⊕ Fin d → Ω → ℝ}
    (hZ : HasGaussianLaw (fun ω k => Z k ω) P) (hZm : ∀ k, Measurable (Z k))
    (hmean : ∀ k, ∫ ω, Z k ω ∂P = 0)
    (hcov1 : ∀ x y, ∫ ω, Z (Sum.inl x) ω * Z (Sum.inl y) ω ∂P = β ^ 2 * q x y)
    (hcov2 : ∀ x y, ∫ ω, Z (Sum.inr x) ω * Z (Sum.inr y) ω ∂P = β ^ 2 * q' x y)
    (hcov12 : ∀ x y, ∫ ω, Z (Sum.inl x) ω * Z (Sum.inr y) ω ∂P = 0)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ V : ℝ, HasDerivAt (fun r => ∫ ω, skVectorFieldAverage μ ξ β
        (fun u v => r * ρ u v + (1 - r) * ρ' u v) (fun u v => r * q u v + (1 - r) * q' u v) F
        (fun x => √r * Z (Sum.inl x) ω + √(1 - r) * Z (Sum.inr x) ω) ∂P) V t ∧
      |V| ≤ 2 * ((Fintype.card R : ℝ) + 1) ^ 2 * β ^ 2 * M * (d : ℝ) * ε := by
  have := hZ.isProbabilityMeasure
  obtain ⟨_⟩ : Nonempty (LinearOrder R) :=
    ⟨LinearOrder.lift' (Fintype.equivFin R) (Fintype.equivFin R).injective⟩
  have h0 : √t ≠ 0 := (Real.sqrt_pos.2 ht0).ne'
  have h1 : √(1 - t) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 ht1)).ne'
  have hc := Real.hasDerivAt_sqrt_and_sqrt_one_sub ht0 ht1
  have hs (k l : Fin d ⊕ Fin d) : ∫ ω, Z k ω * Z l ω ∂P = ∫ ω, Z l ω * Z k ω ∂P :=
    integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
  have hcov21 (x y : Fin d) : ∫ ω, Z (.inr x) ω * Z (.inl y) ω ∂P = 0 := (hs _ _).trans (hcov12 y x)
  have hqs (u v : Fin d) : β ^ 2 / 2 * (q u v - q' u v) = β ^ 2 / 2 * (q v u - q' v u) := by
    linarith only [hcov1 u v, hcov1 v u, hs (.inl u) (.inl v), hcov2 u v, hcov2 v u,
      hs (.inr u) (.inr v)]
  have hd := hasDerivAt_integral_gibbs_replica_kernel_path (μ := μ) (P := P) (Z := Z) (F := F)
    (X := fun (k : Fin d ⊕ Fin d) a => ξ a (Sum.elim id id k))
    (Xs := fun (j : Fin d × Fin d) a => ξ a j.1 * ξ a j.2)
    (fun k => hξ _) (fun j => (hξ j.1).mul (hξ j.2))
    (fun k => ⟨_, fun a => abs_spin_le ξ hbound a _⟩)
    (fun j => ⟨_, fun a => abs_spin_mul_le ξ hbound a a _ _⟩) hF hFb hZ hZm hmean
    (s := Sum.elim (fun _ r => √r) fun _ r => √(1 - r))
    (s' := Sum.elim (fun _ r => 1 / (2 * √r)) fun _ r => -(1 / (2 * √(1 - r))))
    (c := fun (j : Fin d × Fin d) r => β ^ 2 / 2 * ((r * ρ j.1 j.2 + (1 - r) * ρ' j.1 j.2) -
      (r * q j.1 j.2 + (1 - r) * q' j.1 j.2)))
    (c' := fun j _ => β ^ 2 / 2 * ((ρ j.1 j.2 - ρ' j.1 j.2) - (q j.1 j.2 - q' j.1 j.2)))
    (H := fun x y => β ^ 2 / 2 * ∑ u, ∑ v, ξ x u * ξ y v * (q u v - q' u v))
    (H₁ := fun x => β ^ 2 / 2 * ∑ u, ∑ v, ξ x u * ξ x v * (ρ u v - ρ' u v)) (t := t)
    (Sum.rec (fun _ => hc.1.1) fun _ => hc.2.1) (Sum.rec (fun _ => hc.1.2) fun _ => hc.2.2)
    (fun j => Filter.Eventually.of_forall fun r => ?_) (fun j => continuousAt_const)
    (fun r ω a => skVectorFieldExponent_interpolation_eq ξ β ρ q ρ' q' (fun k => Z k ω) r a)
    (fun x y => ?_) (mul_double_sum_spin_mul_comm ξ hqs)
    (mul_double_sum_spin_mul_eq_add ξ _ _ _)
  · have hb (Δ : Fin d → Fin d → ℝ) (hΔ : ∑ u, ∑ v, Δ u v ^ 2 ≤ ε ^ 2) (x y : α) :
        |β ^ 2 / 2 * ∑ u, ∑ v, ξ x u * ξ y v * Δ u v| ≤ β ^ 2 / 2 * (d * ε) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ 2 / 2)]
      exact mul_le_mul_of_nonneg_left ((abs_sum_sum_spin_mul_le_sqrt ξ hbound x y Δ).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨hε, hΔ⟩) d.cast_nonneg)) (by positivity)
    refine ⟨_, hd, (abs_two_mul_integral_replicaPairAverage_spin_kernel_add_le μ ξ hξ hbound β _ _
      (y := fun ω x => √t * Z (Sum.inl x) ω + √(1 - t) * Z (Sum.inr x) ω) (fun u => by fun_prop)
      hF hFb (hb _ hqε) fun x => hb _ hρε x x).trans ?_⟩
    linarith [(by positivity : 0 ≤ β ^ 2 * M * d * ε * (3 * Fintype.card R + 2))]
  · have h (a b : ℝ) : HasDerivAt (fun r => r * a + (1 - r) * b) (a - b) r :=
      (((hasDerivAt_id r).mul_const a).add
        (((hasDerivAt_id r).const_sub 1).mul_const b)).congr_deriv (by ring)
    exact ((h _ _).sub (h _ _)).const_mul _
  · have e1 (a b : ℝ) : 1 / (2 * √t) * √t * (β ^ 2 * a) * b = β ^ 2 / 2 * (b * a) := by field_simp
    have e2 (a b : ℝ) : -(1 / (2 * √(1 - t))) * √(1 - t) * (β ^ 2 * a) * b =
        -(β ^ 2 / 2 * (b * a)) := by field_simp
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hcov1, hcov2, hcov12, hcov21,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, id_eq, e1, e2, mul_sub,
      Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    ring

/-- **The Lipschitz estimate along the path (1.386).**  The expected `R`-replica Gibbs averages of
the field models `(ρ, q)` and `(ρ', q')` (driven by the Gaussian fields `Z¹`, `Z²` of covariances
`β² q`, `β² q'`) differ by at most `2 (n+1)² β² M d ε` when the matrices differ by at most `ε` in
Frobenius norm. -/
theorem abs_skVectorFieldAverage_interpolation_sub_le {d : ℕ} {Ω R : Type*} [MeasurableSpace Ω]
    [Fintype R] (μ : Measure α) [IsProbabilityMeasure μ] (ξ : α → Fin d → ℝ)
    (hξ : ∀ u, Measurable (fun a => ξ a u)) (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (β : ℝ)
    (ρ q ρ' q' : Fin d → Fin d → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hρε : ∑ u, ∑ v, (ρ u v - ρ' u v) ^ 2 ≤ ε ^ 2)
    (hqε : ∑ u, ∑ v, (q u v - q' u v) ^ 2 ≤ ε ^ 2)
    (F : (R → α) → ℝ) (hF : Measurable F) {M : ℝ} (hM : 0 ≤ M) (hFb : ∀ σ, |F σ| ≤ M)
    {P : Measure Ω} {Z : Fin d ⊕ Fin d → Ω → ℝ}
    (hZ : HasGaussianLaw (fun ω k => Z k ω) P) (hZm : ∀ k, Measurable (Z k))
    (hmean : ∀ k, ∫ ω, Z k ω ∂P = 0)
    (hcov1 : ∀ x y, ∫ ω, Z (Sum.inl x) ω * Z (Sum.inl y) ω ∂P = β ^ 2 * q x y)
    (hcov2 : ∀ x y, ∫ ω, Z (Sum.inr x) ω * Z (Sum.inr y) ω ∂P = β ^ 2 * q' x y)
    (hcov12 : ∀ x y, ∫ ω, Z (Sum.inl x) ω * Z (Sum.inr y) ω ∂P = 0) :
    |(∫ ω, skVectorFieldAverage μ ξ β ρ q F (fun x => Z (Sum.inl x) ω) ∂P) -
      ∫ ω, skVectorFieldAverage μ ξ β ρ' q' F (fun x => Z (Sum.inr x) ω) ∂P| ≤
      2 * ((Fintype.card R : ℝ) + 1) ^ 2 * β ^ 2 * M * (d : ℝ) * ε := by
  have := hZ.isProbabilityMeasure
  have h := abs_sub_le_of_forall_Ioo_exists_hasDerivAt (Continuous.continuousOn
    (continuous_integral_gibbs_replica_path (μ := μ) (P := P) (Z := Z) (F := F)
      (X := fun (k : Fin d ⊕ Fin d) a => ξ a (Sum.elim id id k))
    (Xs := fun (j : Fin d × Fin d) a => ξ a j.1 * ξ a j.2)
      (fun k => hξ _) (fun j => (hξ j.1).mul (hξ j.2))
      (fun k => ⟨_, fun a => abs_spin_le ξ hbound a _⟩)
      (fun j => ⟨_, fun a => abs_spin_mul_le ξ hbound a a _ _⟩) hF hFb
      (fun k => (hZm k).aemeasurable) (s := Sum.elim (fun _ r => √r) fun _ r => √(1 - r))
      (c := fun (j : Fin d × Fin d) r => β ^ 2 / 2 * ((r * ρ j.1 j.2 + (1 - r) * ρ' j.1 j.2) -
        (r * q j.1 j.2 + (1 - r) * q' j.1 j.2)))
      (Sum.rec (fun _ => Real.continuous_sqrt)
        fun _ => Real.continuous_sqrt.comp (continuous_const.sub continuous_id))
      (fun j => by fun_prop) fun r ω a =>
        skVectorFieldExponent_interpolation_eq ξ β ρ q ρ' q' (fun k => Z k ω) r a))
    fun t ht => hasDerivAt_skVectorFieldAverage_interpolation μ ξ hξ hbound β ρ q ρ' q' hε hρε hqε F
      hF hM hFb hZ hZm hmean hcov1 hcov2 hcov12 ht.1 ht.2
  simpa only [← skVectorFieldAverage_def, Real.sqrt_one, Real.sqrt_zero, sub_self, sub_zero,
    one_mul, zero_mul, add_zero, zero_add] using h

end SpinGlasses
