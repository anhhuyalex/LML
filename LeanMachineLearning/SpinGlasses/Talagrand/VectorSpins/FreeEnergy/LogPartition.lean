/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionCavity
public import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Model.Energy
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.ForMathlib.Probability.Gibbs.CavityPath
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IBPLinear
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Geometry
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The replica-symmetric free energy for vector spins (Talagrand Eqs. (1.371), (1.387), (1.393))

For a probability spin law `μ` with bounded measurable coordinates `ξ`, matrices `ρ`, `q` and a
centered Gaussian vector `X` of covariance `q`, put `Y = βX` and
`ℰ(x) = exp(∑ᵤ xᵤ Yᵤ + (β²/2) ∑ᵤᵥ xᵤ xᵥ (ρᵤᵥ - qᵤᵥ))`.  The functional `𝔼 log ∫ ℰ dμ` is the
random part of the limiting pressure of Theorem 1.12.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators
namespace SpinGlasses

variable {α D Ω : Type*} [MeasurableSpace α] [Fintype D] [MeasurableSpace Ω]

/-- **The random part of the replica-symmetric free energy**, `𝔼 log ∫ ℰ(x) dμ(x)` with
`ℰ(x) = exp(β ∑ᵤ xᵤ Xᵤ + (β²/2) ∑ᵤᵥ xᵤ xᵥ (ρᵤᵥ - qᵤᵥ))`, Eq. (1.371) with `Y = β X`. -/
noncomputable def skVectorGaussianFreeEnergy (μ : Measure α) (ξ : α → D → ℝ) (ρ q : D → D → ℝ)
    (P : Measure Ω) (X : D → Ω → ℝ) (β : ℝ) : ℝ :=
  ∫ ω, Real.log (∫ a, Real.exp (β * ∑ u, X u ω * ξ a u +
    β ^ 2 / 2 * ∑ u, ∑ v, ξ a u * ξ a v * (ρ u v - q u v)) ∂μ) ∂P

/-- The defining formula of `skVectorGaussianFreeEnergy`, for rewriting. -/
theorem skVectorGaussianFreeEnergy_def (μ : Measure α) (ξ : α → D → ℝ) (ρ q : D → D → ℝ)
    (P : Measure Ω) (X : D → Ω → ℝ) (β : ℝ) :
    skVectorGaussianFreeEnergy μ ξ ρ q P X β =
      ∫ ω, Real.log (∫ a, Real.exp (β * ∑ u, X u ω * ξ a u +
      β ^ 2 / 2 * ∑ u, ∑ v, ξ a u * ξ a v * (ρ u v - q u v)) ∂μ) ∂P := rfl

section SpinPath

variable {K : Type*} [Fintype K] {μ : Measure α} {ξ : α → D → ℝ} {π : K → D} {Z : K → Ω → ℝ}
  {s : K → ℝ → ℝ} {C : D → D → ℝ → ℝ} {t : ℝ}

/-- The Gibbs law with the energy at the parameter `t`. -/
local notation "ν[" ω "]" => μ.tilted fun a =>
  (Finset.sum Finset.univ fun k => s k t * Z k ω * ξ a (π k)) +
    Finset.sum Finset.univ fun u => Finset.sum Finset.univ fun v => ξ a u * ξ a v * C u v t

/-- **The derivative of `𝔼 log ∫ e^H dμ` along a path of vector-spin energies.** The energy is
`H = ∑ₖ sₖ(r) Zₖ ξ_{π k} + ∑ᵤᵥ ξᵤ ξᵥ Cᵤᵥ(r)` with a centered Gaussian vector `Z` and a map `π` from
its indices to the spin coordinates. The coefficients are differentiable near `t`, with
bounded derivatives. This is the common part of Eq. (1.393) and of Lemma 1.12.6. -/
theorem hasDerivAt_integral_log_partition_spin_path [IsFiniteMeasure μ] [NeZero μ]
    (hξ : ∀ u, Measurable (fun a => ξ a u)) {r : ℝ}
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ r)
    {P : Measure Ω} (hZ : HasGaussianLaw (fun ω k => Z k ω) P)
    (hZ0 : ∀ k, ∫ ω, Z k ω ∂P = 0) {s' : K → ℝ → ℝ} {C' : D → D → ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hs : ∀ k, ∀ b ∈ Metric.ball t δ, HasDerivAt (s k) (s' k b) b)
    (hC : ∀ u v, ∀ b ∈ Metric.ball t δ, HasDerivAt (C u v) (C' u v b) b)
    (hs' : ∀ k, ∃ c, ∀ b ∈ Metric.ball t δ, |s' k b| ≤ c)
    (hC' : ∀ u v, ∃ c, ∀ b ∈ Metric.ball t δ, |C' u v b| ≤ c) :
    HasDerivAt (fun b => ∫ ω, Real.log (∫ a, Real.exp (∑ k, s k b * Z k ω * ξ a (π k) +
        ∑ u, ∑ v, ξ a u * ξ a v * C u v b) ∂μ) ∂P)
      (∑ k, ∑ l, s' k t * s l t * (∫ ω, Z k ω * Z l ω ∂P) *
          (∫ ω, ∫ a, ξ a (π k) * ξ a (π l) ∂ν[ω] ∂P -
            ∫ ω, (∫ a, ξ a (π k) ∂ν[ω]) * ∫ a, ξ a (π l) ∂ν[ω] ∂P) +
        ∑ u, ∑ v, C' u v t * ∫ ω, ∫ a, ξ a u * ξ a v ∂ν[ω] ∂P) t := by
  have := hZ.isProbabilityMeasure
  obtain ⟨a₀⟩ := Measure.nonempty_of_neZero μ
  have hr : 0 ≤ r := (Finset.sum_nonneg fun u _ => sq_nonneg _).trans (hbound a₀)
  have hB (k : K) (a : α) : |ξ a (π k)| ≤ Real.sqrt r + r :=
    (abs_spin_le ξ hbound a _).trans (le_add_of_nonneg_right hr)
  have hB' (j : D × D) (a : α) : |ξ a j.1 * ξ a j.2| ≤ Real.sqrt r + r :=
    (abs_spin_mul_le ξ hbound a a _ _).trans (le_add_of_nonneg_left (Real.sqrt_nonneg r))
  have hE (b : ℝ) (ω : Ω) (a : α) : 0 + ∑ l : K ⊕ D × D, Sum.elim (fun k => s k b * Z k ω)
      (fun j => C j.1 j.2 b) l * Sum.elim (fun k a => ξ a (π k))
        (fun (j : D × D) a => ξ a j.1 * ξ a j.2) l a =
      ∑ k, s k b * Z k ω * ξ a (π k) + ∑ u, ∑ v, ξ a u * ξ a v * C u v b := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, zero_add,
      mul_comm (C _ _ _)]
  have hXm : ∀ l, Measurable (Sum.elim (fun k a => ξ a (π k))
      (fun (j : D × D) a => ξ a j.1 * ξ a j.2) l) :=
    Sum.forall.2 ⟨fun k => hξ (π k), fun j => (hξ j.1).mul (hξ j.2)⟩
  have hzm := aemeasurable_cavity_path hZ.aemeasurable (fun k => s k t) fun j : D × D => C j.1 j.2 t
  have hm {Y : α → ℝ} {M : ℝ} (hY : Measurable Y) (hb : ∀ a, |Y a| ≤ M) :
      AEStronglyMeasurable (fun ω => ∫ a, Y a ∂ν[ω]) P := by
    have h := (continuous_integral_tilted_linear (μ := μ) (D := fun _ => 0) (Eb := 0)
      measurable_const hXm hY (fun _ => by simp) (Sum.forall.2 ⟨hB, hB'⟩)
      hb).measurable.comp_aemeasurable hzm
    simp only [Function.comp_def, hE] at h
    exact h.aestronglyMeasurable
  have hi (u v : D) : Integrable (fun ω => ∫ a, ξ a u * ξ a v ∂ν[ω]) P :=
    .of_bound (hm ((hξ u).mul (hξ v)) fun a => abs_spin_mul_le ξ hbound a a u v) r
      (ae_of_all _ fun ω => abs_integral_tilted_le_of_forall_abs_le hr fun a =>
        abs_spin_mul_le ξ hbound a a u v)
  have hξω (u : D) (ω : Ω) : |∫ a, ξ a u ∂ν[ω]| ≤ Real.sqrt r :=
    abs_integral_tilted_le_of_forall_abs_le (Real.sqrt_nonneg r) fun a => abs_spin_le ξ hbound a u
  have hi' (u v : D) : Integrable (fun ω => (∫ a, ξ a u ∂ν[ω]) * ∫ a, ξ a v ∂ν[ω]) P :=
    .of_bound ((hm (hξ u) fun a => abs_spin_le ξ hbound a u).mul
      (hm (hξ v) fun a => abs_spin_le ξ hbound a v)) (Real.sqrt r * Real.sqrt r)
      (ae_of_all _ fun ω => abs_mul_le_mul_of_abs_le (hξω u ω) (hξω v ω))
  choose c hc using hs'
  choose c' hc' using hC'
  have h := hasDerivAt_integral_log_partition_cavity_path (μ := μ) (P := P) (D := fun _ => 0)
    (X := fun k a => ξ a (π k)) (Xs := fun (j : D × D) a => ξ a j.1 * ξ a j.2) (Eb := 0)
    measurable_const (fun k => hξ (π k)) (fun j => (hξ j.1).mul (hξ j.2)) (fun _ => by simp) hB
    hB' hZ hZ0 (s := s) (s' := s') (c := fun j b => C j.1 j.2 b) (c' := fun j b => C' j.1 j.2 b)
    (C := ∑ k, |c k| + ∑ j : D × D, |c' j.1 j.2|) hδ hs (fun j => hC j.1 j.2)
    (fun k b hb => (hc k b hb).trans ((le_abs_self _).trans ((Finset.single_le_sum
      (f := fun k => |c k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)))))
    fun j b hb => (hc' j.1 j.2 b hb).trans ((le_abs_self _).trans ((Finset.single_le_sum
      (f := fun j : D × D => |c' j.1 j.2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _))))
  simp only [hE, integral_sub (hi _ _) (hi' _ _), Fintype.sum_prod_type] at h
  exact h

end SpinPath

/-- **Equation (1.393).**  If `(q, ρ)` satisfy the replica-symmetric equations (1.372)--(1.373) at
the inverse temperature `β`, then the partial derivative in `β` of `𝔼 log ∫ ℰ dμ`, with `q` and
`ρ` held fixed, is `β ∑ᵤᵥ (ρᵤᵥ² - qᵤᵥ²)`. No condition `β ≠ 0` is needed. -/
theorem hasDerivAt_skVectorGaussianFreeEnergy (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → D → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u)) {r : ℝ}
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ r) (ρ q : D → D → ℝ)
    {P : Measure Ω} {X : D → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω u => X u ω) P)
    (hX0 : ∀ u, ∫ ω, X u ω ∂P = 0) (hXcov : ∀ u v, ∫ ω, X u ω * X v ω ∂P = q u v)
    {β : ℝ}
    (hρ : ∀ u v, ρ u v = ∫ ω, ∫ a, ξ a u * ξ a v ∂(μ.tilted (skVectorFieldExponent ξ β ρ q
        (fun w => β * X w ω))) ∂P)
    (hq : ∀ u v, q u v = ∫ ω, (∫ a, ξ a u ∂(μ.tilted (skVectorFieldExponent ξ β ρ q
        (fun w => β * X w ω)))) *
      (∫ a, ξ a v ∂(μ.tilted (skVectorFieldExponent ξ β ρ q
        (fun w => β * X w ω)))) ∂P) :
    HasDerivAt (skVectorGaussianFreeEnergy μ ξ ρ q P X) (β * ∑ u, ∑ v, (ρ u v ^ 2 - q u v ^ 2)) β
      := by
  have hE (b : ℝ) (ω : Ω) (a : α) : ∑ k, b * X k ω * ξ a k +
      ∑ u, ∑ v, ξ a u * ξ a v * (b ^ 2 / 2 * (ρ u v - q u v)) =
        skVectorFieldExponent ξ b ρ q (fun w => b * X w ω) a := by
    simp only [skVectorFieldExponent_def, Finset.mul_sum, mul_left_comm]
  have h := hasDerivAt_integral_log_partition_spin_path (μ := μ) hξ hbound (π := id) hX hX0
    (s := fun _ b => b) (s' := fun _ _ => 1) (C := fun u v b => b ^ 2 / 2 * (ρ u v - q u v))
    (C' := fun u v b => b * (ρ u v - q u v)) (t := β)
    one_pos (fun _ b _ => hasDerivAt_id b)
    (fun u v b _ => (((hasDerivAt_pow 2 b).div_const 2).mul_const _).congr_deriv (by simp))
    (fun _ => ⟨|1|, fun _ _ => le_rfl⟩) fun u v => ⟨(|β| + 1) * |ρ u v - q u v|, fun b hb => by
      have h : |b - β| < 1 := hb
      rw [abs_mul]
      gcongr
      linarith only [abs_sub_abs_le_abs_sub b β, h]⟩
  simp only [hE, id_eq, ← hρ, ← hq, hXcov] at h
  simp only [funext (skVectorGaussianFreeEnergy_def μ ξ ρ q P X), ← skVectorFieldExponent_mul_left]
  refine h.congr_deriv ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

end SpinGlasses
