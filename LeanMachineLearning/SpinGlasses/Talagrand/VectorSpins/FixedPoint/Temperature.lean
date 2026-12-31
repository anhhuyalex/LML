/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.FixedPoint.Interpolation
public import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.FixedPoint.Existence
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Model.Disorder
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaCavity
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Geometry

/-!
# Dependence of the fixed-point map on the inverse temperature

Writing the Gaussian field as `Y = b X` with `X` of covariance `q`, the field model has energy
`∑ b Xᵤ ξᵤ + (b²/2) ∑ ξᵤ ξᵥ (ρ - q)ᵤᵥ`.  The replica derivative theorem bounds the derivative of
`b ↦ 𝔼 ⟨F⟩` by `4 b D M (n+1)² d³`, which gives the Lipschitz dependence in `b` needed to show
that the fixed point of (1.372)--(1.373) is Lipschitz in `β` (Theorem 1.12.3).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators
namespace SpinGlasses

variable {α : Type*} [MeasurableSpace α]

/-- **Derivative of the replica Gibbs average in the inverse temperature.**  With `Z` a centered
Gaussian field of covariance `q` and the energy `∑ b Zₖ ξₖ + (b²/2) ∑ ξᵤ ξᵥ (ρ - q)ᵤᵥ`, the
expected `n`-replica Gibbs average of `F` is differentiable at `b > 0` with derivative of absolute
value at most `4 b (n+1)² M d³ (D_q + D_{ρ-q})`, where `D_q`, `D_{ρ-q}` bound the entries. -/
theorem hasDerivAt_skVectorFieldAverage_temperature {d : ℕ} {Ω R : Type*} [MeasurableSpace Ω]
    [Fintype R] (μ : Measure α) [IsProbabilityMeasure μ] (ξ : α → Fin d → ℝ)
    (hξ : ∀ u, Measurable (fun a => ξ a u)) (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d)
    (ρ q : Fin d → Fin d → ℝ) {Dq DA : ℝ} (hq : ∀ u v, |q u v| ≤ Dq)
    (hA : ∀ u v, |ρ u v - q u v| ≤ DA)
    (F : (R → α) → ℝ) (hF : Measurable F) {M : ℝ} (hM : 0 ≤ M) (hFb : ∀ σ, |F σ| ≤ M)
    {P : Measure Ω} {Z : Fin d → Ω → ℝ}
    (hZ : HasGaussianLaw (fun ω k => Z k ω) P) (hZm : ∀ k, Measurable (Z k))
    (hmean : ∀ k, ∫ ω, Z k ω ∂P = 0) (hcov : ∀ x y, ∫ ω, Z x ω * Z y ω ∂P = q x y)
    {b : ℝ} (hb : 0 < b) :
    ∃ V : ℝ, HasDerivAt (fun r => ∫ ω, skVectorFieldAverage μ ξ r ρ q F (fun k => r * Z k ω) ∂P)
      V b ∧
      |V| ≤ b * ((d : ℝ) * d * Dq *
          (4 * (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) * M * d) +
        (d : ℝ) * d * DA * (2 * ((Fintype.card R : ℝ) + 1) * M * d)) := by
  have := hZ.isProbabilityMeasure
  obtain ⟨_⟩ : Nonempty (LinearOrder R) :=
    ⟨LinearOrder.lift' (Fintype.equivFin R) (Fintype.equivFin R).injective⟩
  have hqs (u v : Fin d) : q u v = q v u := by
    rw [← hcov, ← hcov]
    exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
  have hd := hasDerivAt_integral_gibbs_replica_kernel_path (μ := μ) (P := P) (Z := Z) (F := F)
    (X := fun k a => ξ a k) (Xs := fun (j : Fin d × Fin d) a => ξ a j.1 * ξ a j.2) hξ
    (fun j => (hξ j.1).mul (hξ j.2)) (fun k => ⟨_, fun a => abs_spin_le ξ hbound a _⟩)
    (fun j => ⟨_, fun a => abs_spin_mul_le ξ hbound a a _ _⟩) hF hFb hZ hZm hmean
    (s := fun _ r => r) (s' := fun _ _ => 1)
    (c := fun j r => r ^ 2 / 2 * (ρ j.1 j.2 - q j.1 j.2))
    (c' := fun j r => r * (ρ j.1 j.2 - q j.1 j.2))
    (H := fun x y => b * ∑ u, ∑ v, ξ x u * ξ y v * q u v)
    (H₁ := fun x => b * ∑ u, ∑ v, ξ x u * ξ x v * ρ u v) (t := b)
    (fun _ => Filter.Eventually.of_forall hasDerivAt_id) (fun _ => continuousAt_const)
    (fun j => Filter.Eventually.of_forall fun r =>
      ((((hasDerivAt_id r).pow 2).div_const 2).mul_const _).congr_deriv (by simp))
    (fun j => by fun_prop)
    (fun r ω a => skVectorFieldExponent_eq_sum_prod ξ r ρ q (fun k => r * Z k ω) a)
    (fun x y => ?_) (mul_double_sum_spin_mul_comm ξ fun u v => congrArg _ (hqs u v))
    (mul_double_sum_spin_mul_eq_add ξ b q ρ)
  · have hb' {Δ : Fin d → Fin d → ℝ} {D : ℝ} (hΔ : ∀ u v, |Δ u v| ≤ D) (x y : α) :
        |b * ∑ u, ∑ v, ξ x u * ξ y v * Δ u v| ≤ b * (d * (d * (d * D))) := by
      rw [abs_mul, abs_of_pos hb]
      refine mul_le_mul_of_nonneg_left ((abs_double_sum_spin_mul_le ξ hbound x y Δ).trans ?_) hb.le
      exact (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (hΔ u v) d.cast_nonneg).trans_eq (by simp)
    refine ⟨_, hd, (abs_two_mul_integral_replicaPairAverage_spin_kernel_add_le μ ξ hξ hbound b ρ q
      (y := fun ω k => b * Z k ω) (fun u => by fun_prop) hF hFb (hb' hq)
      fun x => hb' (D := Dq + DA) (fun u v => ?_) x x).trans ?_⟩
    · rw [← add_sub_cancel (q u v) (ρ u v)]
      exact (abs_add_le _ _).trans (add_le_add (hq u v) (hA u v))
    · have h2 : 0 ≤ b * M * (d * (d * (d * (2 * Fintype.card R * Dq + 2 * DA)))) := by
        rcases Nat.eq_zero_or_pos d with rfl | h
        · simp
        · have h1 := (abs_nonneg _).trans (hq ⟨0, h⟩ ⟨0, h⟩)
          have h3 := (abs_nonneg _).trans (hA ⟨0, h⟩ ⟨0, h⟩)
          positivity
      linarith
  · simp only [hcov, one_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

/-- The `β`-dependence of the expected Gibbs average: for `0 < b₁ ≤ b₂` the average over the field
of
covariance `b² q` changes by at most `b₂ K₀ (b₂ - b₁)`. -/
theorem abs_skVectorFieldAverage_temperature_sub_le {d : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → Fin d → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u))
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (ρ q : Fin d → Fin d → ℝ)
    (hqpsd : (Matrix.of q).PosSemidef) {Dq DA : ℝ} (hDq : 0 ≤ Dq) (hDA : 0 ≤ DA)
    (hq : ∀ u v, |q u v| ≤ Dq) (hA : ∀ u v, |ρ u v - q u v| ≤ DA) (F : (Fin 2 → α) → ℝ) (hF :
        Measurable F) {M : ℝ}
    (hM : 0 ≤ M) (hFb : ∀ σ, |F σ| ≤ M) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₁₂ : b₁ ≤ b₂) :
    |(∫ y, skVectorFieldAverage μ ξ b₂ ρ q F y ∂(skVectorGaussianLaw b₂ q)) -
        ∫ y, skVectorFieldAverage μ ξ b₁ ρ q F y ∂(skVectorGaussianLaw b₁ q)| ≤
      b₂ * ((d : ℝ) * d * Dq * (4 * 2 * (2 + 1) * M * d) +
        (d : ℝ) * d * DA * (2 * (2 + 1) * M * d)) * (b₂ - b₁) := by
  have := isGaussian_skVectorGaussianLaw 1 q
  set P := skVectorGaussianLaw 1 q with hP
  have hZ : HasGaussianLaw (fun (y : Fin d → ℝ) (k : Fin d) => y k) P :=
    IsGaussian.hasGaussianLaw_id
  have hmean : ∀ k : Fin d, ∫ y : Fin d → ℝ, y k ∂P = 0 := fun k =>
    integral_skVectorGaussianLaw_coord 1 q k
  have hcov : ∀ x y : Fin d, ∫ ω : Fin d → ℝ, ω x * ω y ∂P = q x y := fun x y => by
    have := integral_skVectorGaussianLaw_mul 1 q hqpsd x y
    simpa using this
  have hlaw : ∀ b : ℝ, P.map (fun (ω : Fin d → ℝ) (u : Fin d) => b * ω u) = skVectorGaussianLaw b
    q :=
    fun b => map_eq_skVectorGaussianLaw b q (hZ.mul (fun _ => b)) (fun u => by
      rw [integral_const_mul, hmean, mul_zero]) (fun u v => by
      have : ∫ ω : Fin d → ℝ, b * ω u * (b * ω v) ∂P = b ^ 2 * ∫ ω, ω u * ω v ∂P := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
      rw [this, hcov])
  have hφ (b : ℝ) : ∫ y, skVectorFieldAverage μ ξ b ρ q F y ∂(skVectorGaussianLaw b q) =
      ∫ ω : Fin d → ℝ, skVectorFieldAverage μ ξ b ρ q F (fun k => b * ω k) ∂P :=
    (integral_skVectorFieldAverage_realization μ ξ hξ b ρ q F hF
      (Y := fun (u : Fin d) (ω : Fin d → ℝ) => b * ω u) (fun u => by fun_prop) (hlaw b)).symm
  have hder : ∀ r ∈ Set.Icc b₁ b₂, ∃ V, HasDerivWithinAt
      (fun r => ∫ ω : Fin d → ℝ, skVectorFieldAverage μ ξ r ρ q F (fun k => r * ω k) ∂P) V
      (Set.Icc b₁ b₂) r ∧ ‖V‖ ≤ b₂ * ((d : ℝ) * d * Dq * (4 * 2 * (2 + 1) * M * d) +
        (d : ℝ) * d * DA * (2 * (2 + 1) * M * d)) := fun r hr => by
    obtain ⟨V, hV, hVb⟩ := hasDerivAt_skVectorFieldAverage_temperature (R := Fin 2) μ ξ hξ hbound
      ρ q hq hA F hF hM hFb hZ measurable_pi_apply hmean hcov (hb₁.trans_le hr.1)
    refine ⟨V, hV.hasDerivWithinAt, (hVb.trans_eq (by simp only [Fintype.card_fin,
      Nat.cast_ofNat])).trans (mul_le_mul_of_nonneg_right hr.2 (by positivity))⟩
  choose! V hV hVb using hder
  have h := (convex_Icc b₁ b₂).norm_image_sub_le_of_norm_hasDerivWithin_le hV hVb
    (Set.left_mem_Icc.2 hb₁₂) (Set.right_mem_Icc.2 hb₁₂)
  rwa [Real.norm_eq_abs, Real.norm_of_nonneg (sub_nonneg.2 hb₁₂), ← hφ, ← hφ] at h

/-- **`β`-Lipschitz dependence of the fixed-point map.**  For `w` in the cone with entries bounded
by `Dq`, `DA` and `0 < b₁ ≤ b₂`, `T_{b₁} w` and `T_{b₂} w` are at sup-distance at most
`b₂ K₀ (b₂ - b₁)`. -/
theorem skVectorFixedPointMap_beta_dist_le {d : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → Fin d → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u))
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) {w : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)}
    (hw : (Matrix.of w.1).PosSemidef) {Dq DA : ℝ} (hDq : 0 ≤ Dq) (hDA : 0 ≤ DA)
    (hq : ∀ u v, |w.1 u v| ≤ Dq) (hA : ∀ u v, |w.2 u v - w.1 u v| ≤ DA) {b₁ b₂ : ℝ}
    (hb₁ : 0 < b₁) (hb₁₂ : b₁ ≤ b₂) :
    dist (skVectorFixedPointMap μ ξ b₁ w) (skVectorFixedPointMap μ ξ b₂ w) ≤
      b₂ * ((d : ℝ) * d * Dq * (4 * 2 * (2 + 1) * d * d) +
        (d : ℝ) * d * DA * (2 * (2 + 1) * d * d)) * (b₂ - b₁) := by
  have hr : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hxs : ∀ a b u v, |ξ a u * ξ b v| ≤ d := abs_spin_mul_le ξ hbound
  set K : ℝ := b₂ * ((d : ℝ) * d * Dq * (4 * 2 * (2 + 1) * d * d) +
        (d : ℝ) * d * DA * (2 * (2 + 1) * d * d)) * (b₂ - b₁) with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ b₂ := hb₁.le.trans hb₁₂
    have : 0 ≤ b₂ - b₁ := sub_nonneg.2 hb₁₂
    positivity
  have key : ∀ F : (Fin 2 → α) → ℝ, Measurable F → (∀ σ, |F σ| ≤ d) →
      |(∫ y, skVectorFieldAverage μ ξ b₂ w.2 w.1 F y ∂(skVectorGaussianLaw b₂ w.1)) -
        ∫ y, skVectorFieldAverage μ ξ b₁ w.2 w.1 F y ∂(skVectorGaussianLaw b₁ w.1)| ≤ K :=
    fun F hF hFb => abs_skVectorFieldAverage_temperature_sub_le μ ξ hξ hbound w.2 w.1 hw hDq hDA
      hq hA F hF hr
      hFb hb₁ hb₁₂
  have hF1 : ∀ u v, Measurable fun σ : Fin 2 → α => ξ (σ 0) u * ξ (σ 1) v := fun u v =>
    ((hξ u).comp (measurable_pi_apply 0)).mul ((hξ v).comp (measurable_pi_apply 1))
  have hF2 : ∀ u v, Measurable fun σ : Fin 2 → α => ξ (σ 0) u * ξ (σ 0) v := fun u v =>
    ((hξ u).comp (measurable_pi_apply 0)).mul ((hξ v).comp (measurable_pi_apply 0))
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · refine (dist_pi_le_iff hK0).2 fun u => (dist_pi_le_iff hK0).2 fun v => ?_
    rw [Real.dist_eq, abs_sub_comm]
    exact key _ (hF1 u v) fun σ => hxs _ _ u v
  · refine (dist_pi_le_iff hK0).2 fun u => (dist_pi_le_iff hK0).2 fun v => ?_
    rw [Real.dist_eq, abs_sub_comm]
    exact key _ (hF2 u v) fun σ => hxs _ _ u v

/-- **The fixed point of (1.372)--(1.373) is Lipschitz in `β`** (for `18 β² d² < 1`):
if `z₁`, `z₂` are fixed points of `T_{b₁}`, `T_{b₂}` in the cone with `0 < b₁ ≤ b₂`, then
`dist z₁ z₂ ≤ d b₂ K₀ (b₂ - b₁)/(1 - 18 b₁² d²)`. -/
theorem skVectorFixedPoint_beta_dist_le {d : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → Fin d → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u))
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₁₂ : b₁ ≤ b₂)
    (hκ : 18 * b₁ ^ 2 * (d : ℝ) ^ 2 < 1)
    {z₁ z₂ : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)} (hz₁ : z₁ ∈ skVectorFixedPointCone d)
    (hz₂ : z₂ ∈ skVectorFixedPointCone d) (hf₁ : skVectorFixedPointMap μ ξ b₁ z₁ = z₁)
    (hf₂ : skVectorFixedPointMap μ ξ b₂ z₂ = z₂) :
    dist z₁ z₂ ≤ d * (b₂ * ((d : ℝ) * d * d * (4 * 2 * (2 + 1) * d * d) +
        (d : ℝ) * d * (2 * d) * (2 * (2 + 1) * d * d)) * (b₂ - b₁)) /
      (1 - 18 * b₁ ^ 2 * (d : ℝ) ^ 2) := by
  have hr : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨hq2, hρ2⟩ := skVectorFixedPoint_sum_sq_le μ ξ hξ hbound b₂ hz₂ hf₂
  have hqb : ∀ u v, |z₂.1 u v| ≤ d := abs_entry_le_of_sum_sq_le z₂.1 hq2
  have hρb : ∀ u v, |z₂.2 u v| ≤ d := abs_entry_le_of_sum_sq_le z₂.2 hρ2
  have hAb : ∀ u v, |z₂.2 u v - z₂.1 u v| ≤ 2 * d := fun u v =>
    (abs_sub _ _).trans (by linarith [hqb u v, hρb u v])
  have h1 := skVectorFrobeniusDist_fixedPointMap_le μ ξ hξ hbound b₁ hz₁ hz₂
  have h2 := skVectorFixedPointMap_beta_dist_le μ ξ hξ hbound hz₂.1 (Dq := d) (DA := 2 * d) hr
    (by positivity) hqb hAb hb₁ hb₁₂
  rw [hf₁] at h1
  rw [hf₂] at h2
  have h2' := (skVectorFrobeniusDist_le_mul_dist _ _).trans (mul_le_mul_of_nonneg_left h2 hr)
  set B : ℝ := d * (b₂ * ((d : ℝ) * d * d * (4 * 2 * (2 + 1) * d * d) +
      (d : ℝ) * d * (2 * d) * (2 * (2 + 1) * d * d)) * (b₂ - b₁)) with hB
  have h3 : skVectorFrobeniusDist z₁ z₂ ≤ 18 * b₁ ^ 2 * (d : ℝ) ^ 2 * skVectorFrobeniusDist z₁ z₂
    + B := by
    calc skVectorFrobeniusDist z₁ z₂ ≤ skVectorFrobeniusDist z₁ (skVectorFixedPointMap μ ξ b₁ z₂) +
          skVectorFrobeniusDist (skVectorFixedPointMap μ ξ b₁ z₂) z₂ :=
            skVectorFrobeniusDist_triangle _ _ _
      _ ≤ _ := add_le_add h1 h2'
  rw [le_div_iff₀ (by linarith)]
  have h4 : dist z₁ z₂ ≤ skVectorFrobeniusDist z₁ z₂ := dist_le_skVectorFrobeniusDist _ _
  nlinarith

/-- **The fixed point is Lipschitz in `β` on `(0, β₁]`** (for `18 β₁² d² < 1`), with a constant that
does not depend on the two temperatures. -/
theorem dist_skVectorFixedPoint_le {d : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → Fin d → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u))
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) {b₁ b₂ β₁ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (h₁ : b₁ ≤ β₁) (h₂ : b₂ ≤ β₁) (hκ : 18 * β₁ ^ 2 * (d : ℝ) ^ 2 < 1)
    {z₁ z₂ : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)} (hz₁ : z₁ ∈ skVectorFixedPointCone d)
    (hz₂ : z₂ ∈ skVectorFixedPointCone d) (hf₁ : skVectorFixedPointMap μ ξ b₁ z₁ = z₁)
    (hf₂ : skVectorFixedPointMap μ ξ b₂ z₂ = z₂) :
    dist z₁ z₂ ≤ d * (β₁ * ((d : ℝ) * d * d * (4 * 2 * (2 + 1) * d * d) +
        (d : ℝ) * d * (2 * d) * (2 * (2 + 1) * d * d))) / (1 - 18 * β₁ ^ 2 * (d : ℝ) ^ 2) *
      |b₁ - b₂| := by
  wlog h : b₁ ≤ b₂ generalizing b₁ b₂ z₁ z₂
  · rw [dist_comm, abs_sub_comm]
    exact this hb₂ hb₁ h₂ h₁ hz₂ hz₁ hf₂ hf₁ (le_of_not_ge h)
  have hκ₁ : 18 * b₁ ^ 2 * (d : ℝ) ^ 2 ≤ 18 * β₁ ^ 2 * (d : ℝ) ^ 2 := by gcongr
  refine (skVectorFixedPoint_beta_dist_le μ ξ hξ hbound hb₁ h (hκ₁.trans_lt hκ) hz₁ hz₂ hf₁
    hf₂).trans ?_
  have h0 : 0 ≤ b₂ - b₁ := sub_nonneg.2 h
  have h1 : 0 < 1 - 18 * β₁ ^ 2 * (d : ℝ) ^ 2 := sub_pos.2 hκ
  have h2 : 0 ≤ β₁ := hb₁.le.trans h₁
  rw [abs_sub_comm, abs_of_nonneg h0]
  calc _ ≤ d * (β₁ * ((d : ℝ) * d * d * (4 * 2 * (2 + 1) * d * d) +
        (d : ℝ) * d * (2 * d) * (2 * (2 + 1) * d * d)) * (b₂ - b₁)) /
          (1 - 18 * β₁ ^ 2 * (d : ℝ) ^ 2) := by gcongr
    _ = _ := by ring

end SpinGlasses
