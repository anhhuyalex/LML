/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
public import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.FreeEnergy.LogPartition
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Stationarity of the replica-symmetric functional (Talagrand Lemma 1.12.6)

The partial derivatives of `Φ = -(β²/4) ∑ (ρᵤᵥ² - qᵤᵥ²) + 𝔼 log ∫ ℰ dμ` in the free parameters `ρ`
and `q` vanish exactly when Eqs. (1.373) and (1.372) hold.  The derivative in `ρ` is taken in an
arbitrary matrix direction; the derivative in `q` is taken along a segment between two covariance
matrices (a Gaussian interpolation, Proposition 1.3.2), which is how admissible directions are
described at singular covariances.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators
namespace SpinGlasses

variable {α D Ω : Type*} [MeasurableSpace α] [Fintype D] [MeasurableSpace Ω]

/-- **Lemma 1.12.6, the derivative in `ρ`.**  In every matrix direction `E` the derivative of
`𝔼 log ∫ ℰ dμ` with respect to `ρ` is `(β²/2) ∑ᵤᵥ Eᵤᵥ 𝔼⟨ξᵤ ξᵥ⟩`. -/
theorem hasDerivAt_skVectorGaussianFreeEnergy_rho (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → D → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u)) {r : ℝ}
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ r) (ρ q E : D → D → ℝ)
    {P : Measure Ω} {X : D → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω u => X u ω) P)
    (hX0 : ∀ u, ∫ ω, X u ω ∂P = 0) (β s₀ : ℝ) :
    HasDerivAt (fun s => skVectorGaussianFreeEnergy μ ξ (fun u v => ρ u v + s * E u v) q P X β)
      (β ^ 2 / 2 * ∑ u, ∑ v, E u v * ∫ ω, ∫ a, ξ a u * ξ a v ∂(μ.tilted
        (fun a => β * ∑ w, X w ω * ξ a w +
          β ^ 2 / 2 * ∑ w, ∑ w', ξ a w * ξ a w' * (ρ w w' + s₀ * E w w' - q w w'))) ∂P) s₀ := by
  have hE (b : ℝ) (ω : Ω) (a : α) : ∑ k, β * X k ω * ξ a k +
      ∑ u, ∑ v, ξ a u * ξ a v * (β ^ 2 / 2 * (ρ u v + b * E u v - q u v)) =
        β * ∑ w, X w ω * ξ a w +
          β ^ 2 / 2 * ∑ w, ∑ w', ξ a w * ξ a w' * (ρ w w' + b * E w w' - q w w') := by
    simp only [Finset.mul_sum, mul_left_comm, mul_assoc]
  have h := hasDerivAt_integral_log_partition_spin_path (μ := μ) hξ hbound (π := id) hX hX0
    (s := fun _ _ => β) (s' := fun _ _ => 0)
    (C := fun u v b => β ^ 2 / 2 * (ρ u v + b * E u v - q u v))
    (C' := fun u v _ => β ^ 2 / 2 * E u v) (t := s₀) one_pos (fun _ b _ => hasDerivAt_const b β)
    (fun u v b _ => ((((hasDerivAt_id b).mul_const (E u v)).const_add (ρ u v)).sub_const
      (q u v)).const_mul (β ^ 2 / 2) |>.congr_deriv (by rw [one_mul]))
    (fun _ => ⟨|0|, fun _ _ => le_rfl⟩) fun u v => ⟨|β ^ 2 / 2 * E u v|, fun _ _ => le_rfl⟩
  simp only [hE, id_eq, zero_mul, Finset.sum_const_zero, zero_add] at h
  simpa only [skVectorGaussianFreeEnergy_def, Finset.mul_sum, mul_assoc] using h

/-- **Lemma 1.12.6, the derivative in `q`** (Gaussian interpolation, Proposition 1.3.2).  Along the
segment `q(t) = t q₁ + (1 - t) q₀` between two covariance matrices, realized by the independent
Gaussian vectors `Z₁`, `Z₀`, the derivative of `𝔼 log ∫ ℰ dμ` at `0 < t < 1` is
`-(β²/2) ∑ᵤᵥ (q₁ - q₀)ᵤᵥ 𝔼 ⟨ξᵤ⟩⟨ξᵥ⟩`. -/
theorem hasDerivAt_skVectorSegment (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → D → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u)) {r : ℝ}
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ r) (ρ q₀ q₁ : D → D → ℝ)
    {P : Measure Ω} {Z : D ⊕ D → Ω → ℝ}
    (hZ : HasGaussianLaw (fun ω l => Z l ω) P)
    (hZ0 : ∀ l, ∫ ω, Z l ω ∂P = 0)
    (h11 : ∀ u v, ∫ ω, Z (.inl u) ω * Z (.inl v) ω ∂P = q₁ u v)
    (h00 : ∀ u v, ∫ ω, Z (.inr u) ω * Z (.inr v) ω ∂P = q₀ u v)
    (h10 : ∀ u v, ∫ ω, Z (.inl u) ω * Z (.inr v) ω ∂P = 0)
    {β : ℝ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun s => ∫ ω, Real.log (∫ a, Real.exp (skVectorFieldExponent ξ β ρ
        (fun u v => s * q₁ u v + (1 - s) * q₀ u v)
        (fun u => β * (Real.sqrt s * Z (.inl u) ω +
          Real.sqrt (1 - s) * Z (.inr u) ω)) a) ∂μ) ∂P)
      (-(β ^ 2 / 2) * ∑ u, ∑ v, (q₁ u v - q₀ u v) * ∫ ω,
        (∫ a, ξ a u ∂(μ.tilted (skVectorFieldExponent ξ β ρ
          (fun u v => t * q₁ u v + (1 - t) * q₀ u v)
          (fun u => β * (Real.sqrt t * Z (.inl u) ω +
            Real.sqrt (1 - t) * Z (.inr u) ω))))) *
        (∫ a, ξ a v ∂(μ.tilted (skVectorFieldExponent ξ β ρ
          (fun u v => t * q₁ u v + (1 - t) * q₀ u v)
          (fun u => β * (Real.sqrt t * Z (.inl u) ω +
            Real.sqrt (1 - t) * Z (.inr u) ω))))) ∂P) t := by
  have hE (b : ℝ) (ω : Ω) (a : α) : ∑ k, Sum.elim (fun _ b => β * Real.sqrt b)
      (fun _ b => β * Real.sqrt (1 - b)) k b * Z k ω * ξ a (Sum.elim id id k) +
      ∑ u, ∑ v, ξ a u * ξ a v * (β ^ 2 / 2 * (ρ u v - (b * q₁ u v + (1 - b) * q₀ u v))) =
        skVectorFieldExponent ξ β ρ (fun u v => b * q₁ u v + (1 - b) * q₀ u v)
          (fun u => β * (Real.sqrt b * Z (.inl u) ω + Real.sqrt (1 - b) * Z (.inr u) ω)) a := by
    simp only [skVectorFieldExponent_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, id_eq,
      ← Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm (β ^ 2 / 2)]
    exact Finset.sum_congr rfl fun u _ => congrArg (· + _) (by ring)
  have hm : 0 < min t (1 - t) / 2 := half_pos (lt_min ht0 (sub_pos.2 ht1))
  have hball (b : ℝ) (hb : b ∈ Metric.ball t (min t (1 - t) / 2)) :
      min t (1 - t) / 2 ≤ b ∧ min t (1 - t) / 2 ≤ 1 - b := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
    constructor <;> linarith only [hb.1, hb.2, min_le_left t (1 - t), min_le_right t (1 - t)]
  have h := hasDerivAt_integral_log_partition_spin_path (μ := μ) hξ hbound
    (π := Sum.elim id id) hZ hZ0
    (s := Sum.elim (fun _ b => β * Real.sqrt b) fun _ b => β * Real.sqrt (1 - b))
    (s' := Sum.elim (fun _ b => β * (1 / (2 * Real.sqrt b)))
      fun _ b => -(β * (1 / (2 * Real.sqrt (1 - b)))))
    (C := fun u v b => β ^ 2 / 2 * (ρ u v - (b * q₁ u v + (1 - b) * q₀ u v)))
    (C' := fun u v _ => -(β ^ 2 / 2 * (q₁ u v - q₀ u v))) (t := t) hm
    (Sum.forall.2 ⟨fun u b hb =>
        (Real.hasDerivAt_sqrt (hm.trans_le (hball b hb).1).ne').const_mul β,
      fun u b hb => (((Real.hasDerivAt_sqrt (hm.trans_le (hball b hb).2).ne').comp b
        ((hasDerivAt_id b).const_sub 1)).const_mul β).congr_deriv (by simp)⟩)
    (fun u v b _ => ((((hasDerivAt_id b).mul_const (q₁ u v)).add
      (((hasDerivAt_id b).const_sub 1).mul_const (q₀ u v))).const_sub (ρ u v)).const_mul
        (β ^ 2 / 2) |>.congr_deriv (by ring))
    (Sum.forall.2 ⟨fun u => ⟨|β| * (1 / (2 * Real.sqrt (min t (1 - t) / 2))), fun b hb => by
        rw [Sum.elim_inl, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (Real.abs_one_div_two_mul_sqrt_le hm (hball b hb).1) (abs_nonneg β)⟩,
      fun u => ⟨|β| * (1 / (2 * Real.sqrt (min t (1 - t) / 2))), fun b hb => by
        rw [Sum.elim_inr, abs_neg, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (Real.abs_one_div_two_mul_sqrt_le hm (hball b hb).2) (abs_nonneg β)⟩⟩)
    fun u v => ⟨_, fun _ _ => le_rfl⟩
  have h01 (u v : D) : ∫ ω, Z (.inr u) ω * Z (.inl v) ω ∂P = 0 := by
    simpa only [mul_comm] using h10 v u
  have hs0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht0).ne'
  have hs1 : Real.sqrt (1 - t) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 ht1)).ne'
  have c1 : β * (1 / (2 * Real.sqrt t)) * (β * Real.sqrt t) = β ^ 2 / 2 := by field_simp
  have c2 : -(β * (1 / (2 * Real.sqrt (1 - t)))) * (β * Real.sqrt (1 - t)) = -(β ^ 2 / 2) := by
    field_simp
  simp only [hE] at h
  refine h.congr_deriv ?_
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h11, h00, h10, h01, id_eq, mul_zero,
    zero_mul, add_zero, zero_add, c1, c2, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

/-- **Lemma 1.12.6 for `ρ`.**  The derivative in the matrix direction `E` of the replica-symmetric
functional `-(β²/4) ∑ᵤᵥ (ρᵤᵥ² - qᵤᵥ²) + 𝔼 log ∫ ℰ dμ` is `(β²/2) ∑ᵤᵥ Eᵤᵥ (𝔼⟨ξᵤ ξᵥ⟩ - ρᵤᵥ)`;
it vanishes in every direction exactly when `ρᵤᵥ = 𝔼⟨ξᵤ ξᵥ⟩`, which is Eq. (1.373). -/
theorem hasDerivAt_skVectorPressure_rho (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → D → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u)) {r : ℝ}
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ r) (ρ q E : D → D → ℝ)
    {P : Measure Ω} {X : D → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω u => X u ω) P)
    (hX0 : ∀ u, ∫ ω, X u ω ∂P = 0) (β s₀ : ℝ) :
    HasDerivAt (fun s => -(β ^ 2 / 4) * ∑ u, ∑ v, ((ρ u v + s * E u v) ^ 2 - q u v ^ 2) +
        skVectorGaussianFreeEnergy μ ξ (fun u v => ρ u v + s * E u v) q P X β)
      (β ^ 2 / 2 * ∑ u, ∑ v, E u v * ((∫ ω, ∫ a, ξ a u * ξ a v ∂(μ.tilted
        (fun a => β * ∑ w, X w ω * ξ a w +
          β ^ 2 / 2 * ∑ w, ∑ w', ξ a w * ξ a w' * (ρ w w' + s₀ * E w w' - q w w'))) ∂P) -
        (ρ u v + s₀ * E u v))) s₀ := by
  have hpoly : HasDerivAt (fun s => -(β ^ 2 / 4) * ∑ u, ∑ v, ((ρ u v + s * E u v) ^ 2 - q u v ^ 2))
      (-(β ^ 2 / 4) * ∑ u, ∑ v, (2 * (ρ u v + s₀ * E u v) * E u v)) s₀ := by
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun u _ => HasDerivAt.fun_sum fun v _ => ?_)
    have h := ((hasDerivAt_id s₀).mul_const (E u v)).const_add (ρ u v)
    simpa using (h.pow 2).sub_const (q u v ^ 2)
  refine (hpoly.add (hasDerivAt_skVectorGaussianFreeEnergy_rho μ ξ hξ hbound ρ q E hX hX0 β
    s₀)).congr_deriv ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_sub]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

/-- **Lemma 1.12.6 for `q`.**  Along the segment `q(s) = s q₁ + (1 - s) q₀` the derivative of the
replica-symmetric functional at `0 < t < 1` is
`(β²/2) ∑ᵤᵥ (q₁ - q₀)ᵤᵥ (q(t)ᵤᵥ - 𝔼 ⟨ξᵤ⟩⟨ξᵥ⟩)`; it vanishes when `q(t)` satisfies Eq. (1.372). -/
theorem hasDerivAt_skVectorPressure_segment (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → D → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u)) {r : ℝ}
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ r) (ρ q₀ q₁ : D → D → ℝ)
    {P : Measure Ω} {Z : D ⊕ D → Ω → ℝ}
    (hZ : HasGaussianLaw (fun ω l => Z l ω) P)
    (hZ0 : ∀ l, ∫ ω, Z l ω ∂P = 0)
    (h11 : ∀ u v, ∫ ω, Z (.inl u) ω * Z (.inl v) ω ∂P = q₁ u v)
    (h00 : ∀ u v, ∫ ω, Z (.inr u) ω * Z (.inr v) ω ∂P = q₀ u v)
    (h10 : ∀ u v, ∫ ω, Z (.inl u) ω * Z (.inr v) ω ∂P = 0)
    {β : ℝ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun s => -(β ^ 2 / 4) * ∑ u, ∑ v,
        (ρ u v ^ 2 - (s * q₁ u v + (1 - s) * q₀ u v) ^ 2) +
        ∫ ω, Real.log (∫ a, Real.exp (skVectorFieldExponent ξ β ρ
          (fun u v => s * q₁ u v + (1 - s) * q₀ u v)
          (fun u => β * (Real.sqrt s * Z (.inl u) ω +
            Real.sqrt (1 - s) * Z (.inr u) ω)) a) ∂μ) ∂P)
      (β ^ 2 / 2 * ∑ u, ∑ v, (q₁ u v - q₀ u v) *
        ((t * q₁ u v + (1 - t) * q₀ u v) - ∫ ω,
          (∫ a, ξ a u ∂(μ.tilted (skVectorFieldExponent ξ β ρ
            (fun u v => t * q₁ u v + (1 - t) * q₀ u v)
            (fun u => β * (Real.sqrt t * Z (.inl u) ω +
              Real.sqrt (1 - t) * Z (.inr u) ω))))) *
          (∫ a, ξ a v ∂(μ.tilted (skVectorFieldExponent ξ β ρ
            (fun u v => t * q₁ u v + (1 - t) * q₀ u v)
            (fun u => β * (Real.sqrt t * Z (.inl u) ω +
              Real.sqrt (1 - t) * Z (.inr u) ω))))) ∂P)) t := by
  have hpoly : HasDerivAt (fun s => -(β ^ 2 / 4) * ∑ u, ∑ v,
        (ρ u v ^ 2 - (s * q₁ u v + (1 - s) * q₀ u v) ^ 2))
      (-(β ^ 2 / 4) * ∑ u, ∑ v, (-(2 * (t * q₁ u v + (1 - t) * q₀ u v) *
        (q₁ u v - q₀ u v)))) t := by
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun u _ => HasDerivAt.fun_sum fun v _ => ?_)
    have h : HasDerivAt (fun s => s * q₁ u v + (1 - s) * q₀ u v) (q₁ u v - q₀ u v) t := by
      have := ((hasDerivAt_id t).mul_const (q₁ u v)).add
        ((((hasDerivAt_id t).const_sub 1)).mul_const (q₀ u v))
      refine this.congr_deriv ?_
      ring
    have := (h.pow 2).const_sub (ρ u v ^ 2)
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  refine (hpoly.add (hasDerivAt_skVectorSegment μ ξ hξ hbound ρ q₀ q₁ hZ hZ0 h11 h00 h10
    ht0 ht1)).congr_deriv ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_sub]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

/-- Eq. (1.372) makes the functional stationary along every admissible segment through `q`. -/
theorem hasDerivAt_skVectorPressure_segment_eq_zero (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → D → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u)) {r : ℝ}
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ r) (ρ q₀ q₁ : D → D → ℝ)
    {P : Measure Ω} {Z : D ⊕ D → Ω → ℝ}
    (hZ : HasGaussianLaw (fun ω l => Z l ω) P)
    (hZ0 : ∀ l, ∫ ω, Z l ω ∂P = 0)
    (h11 : ∀ u v, ∫ ω, Z (.inl u) ω * Z (.inl v) ω ∂P = q₁ u v)
    (h00 : ∀ u v, ∫ ω, Z (.inr u) ω * Z (.inr v) ω ∂P = q₀ u v)
    (h10 : ∀ u v, ∫ ω, Z (.inl u) ω * Z (.inr v) ω ∂P = 0)
    {β : ℝ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (h372 : ∀ u v, t * q₁ u v + (1 - t) * q₀ u v = ∫ ω,
          (∫ a, ξ a u ∂(μ.tilted (skVectorFieldExponent ξ β ρ
            (fun u v => t * q₁ u v + (1 - t) * q₀ u v)
            (fun u => β * (Real.sqrt t * Z (.inl u) ω +
              Real.sqrt (1 - t) * Z (.inr u) ω))))) *
          (∫ a, ξ a v ∂(μ.tilted (skVectorFieldExponent ξ β ρ
            (fun u v => t * q₁ u v + (1 - t) * q₀ u v)
            (fun u => β * (Real.sqrt t * Z (.inl u) ω +
              Real.sqrt (1 - t) * Z (.inr u) ω))))) ∂P) :
    HasDerivAt (fun s => -(β ^ 2 / 4) * ∑ u, ∑ v,
        (ρ u v ^ 2 - (s * q₁ u v + (1 - s) * q₀ u v) ^ 2) +
        ∫ ω, Real.log (∫ a, Real.exp (skVectorFieldExponent ξ β ρ
          (fun u v => s * q₁ u v + (1 - s) * q₀ u v)
          (fun u => β * (Real.sqrt s * Z (.inl u) ω +
            Real.sqrt (1 - s) * Z (.inr u) ω)) a) ∂μ) ∂P) 0 t := by
  have hd := hasDerivAt_skVectorPressure_segment (β := β) μ ξ hξ hbound ρ q₀ q₁ hZ hZ0 h11 h00 h10
    ht0 ht1
  have hzero : β ^ 2 / 2 * ∑ u, ∑ v, (q₁ u v - q₀ u v) *
        ((t * q₁ u v + (1 - t) * q₀ u v) - ∫ ω,
          (∫ a, ξ a u ∂(μ.tilted (skVectorFieldExponent ξ β ρ
            (fun u v => t * q₁ u v + (1 - t) * q₀ u v)
            (fun u => β * (Real.sqrt t * Z (.inl u) ω +
              Real.sqrt (1 - t) * Z (.inr u) ω))))) *
          (∫ a, ξ a v ∂(μ.tilted (skVectorFieldExponent ξ β ρ
            (fun u v => t * q₁ u v + (1 - t) * q₀ u v)
            (fun u => β * (Real.sqrt t * Z (.inl u) ω +
              Real.sqrt (1 - t) * Z (.inr u) ω))))) ∂P) = 0 := by
    have hsub : ∀ u v, ((t * q₁ u v + (1 - t) * q₀ u v) - ∫ ω,
          (∫ a, ξ a u ∂(μ.tilted (skVectorFieldExponent ξ β ρ
            (fun u v => t * q₁ u v + (1 - t) * q₀ u v)
            (fun u => β * (Real.sqrt t * Z (.inl u) ω +
              Real.sqrt (1 - t) * Z (.inr u) ω))))) *
          (∫ a, ξ a v ∂(μ.tilted (skVectorFieldExponent ξ β ρ
            (fun u v => t * q₁ u v + (1 - t) * q₀ u v)
            (fun u => β * (Real.sqrt t * Z (.inl u) ω +
              Real.sqrt (1 - t) * Z (.inr u) ω))))) ∂P) = 0 :=
      fun u v => by rw [h372 u v, sub_self]
    simp only [hsub, mul_zero, Finset.sum_const_zero]
  exact hd.congr_deriv (by rw [hzero])

end SpinGlasses
