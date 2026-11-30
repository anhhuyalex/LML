/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.LastSpinTail
import LeanMachineLearning.ForMathlib.Probability.GibbsReplicaEquivariance

/-!
# Rescaling the Shcherbina--Tirozzi confinement

The change of variables `σ ↦ √κ • σ` puts the confinement at one, both in the
physical Gibbs measure and along the spin cavity path.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SpinGlasses

local notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

/-- Rescale the physical spin by `√κ` to obtain confinement one. -/
theorem map_shcherbinaTirozziGibbs_sqrt_smul {N M : ℕ} {κ h : ℝ} (hκ : 0 < κ)
    {u : ℝ → ℝ} (hu : Measurable u) (g : Fin M → Fin N → ℝ) (g₀ : Fin N → ℝ) :
    ((volume : Measure (ℝ^N)).tilted (fun σ =>
        -shcherbinaTirozziHamiltonian κ h u g g₀ σ)).map (Real.sqrt κ • ·) =
      volume.tilted fun x =>
        -shcherbinaTirozziHamiltonian 1 (h / Real.sqrt κ)
          (fun y => u (y / Real.sqrt κ)) g g₀ x := by
  have hc : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  have he : Measurable (fun σ => -shcherbinaTirozziHamiltonian κ h u g g₀ σ) :=
    (measurable_shcherbinaTirozziHamiltonian_apply κ h hu g g₀).neg
  rw [map_tilted_smul_of_isAddHaarMeasure volume hc.ne' he]
  congr 1
  funext x
  simp only [shcherbinaTirozziHamiltonian, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le),
    mul_pow, inv_pow, Real.sq_sqrt hκ.le, one_mul, mul_inv_cancel_left₀ hκ.ne']
  have hx (a : Fin N → ℝ) : (∑ j, a j * ((Real.sqrt κ)⁻¹ • x : ℝ^N) j) =
      (Real.sqrt κ)⁻¹ * ∑ j, a j * x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  simp_rw [hx]
  rw [show h * ((Real.sqrt κ)⁻¹ * ∑ j, g₀ j * x j) =
    h / Real.sqrt κ * ∑ j, g₀ j * x j by ring]
  have harg (k : Fin M) :
      (Real.sqrt N)⁻¹ * ((Real.sqrt κ)⁻¹ * ∑ j, g k j * x j) =
        ((Real.sqrt N)⁻¹ * ∑ j, g k j * x j) / Real.sqrt κ := by ring
  simp only [harg]

/-- Rescale a cavity path at fixed disorder, with the auxiliary field divided by `√κ`
and the two RS parameters divided by `κ`. -/
theorem map_shcherbinaTirozziCavityGibbs_sqrt_smul {N M : ℕ}
    {κ h r rBar t y : ℝ} (hκ : 0 < κ) {u : ℝ → ℝ} (hu : Measurable u)
    (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) :
    ((volume : Measure (ℝ^(N + 1))).tilted (fun σ =>
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ σ)).map (Real.sqrt κ • ·) =
      volume.tilted fun x => -shcherbinaTirozziCavityHamiltonian 1 (h / Real.sqrt κ)
        (r / κ) (rBar / κ) t (y / Real.sqrt κ) (fun z => u (z / Real.sqrt κ)) g g₀ x := by
  have hc : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  have he : Measurable (fun σ => -shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ σ) :=
    (measurable_shcherbinaTirozziCavityHamiltonian_apply κ h r rBar t y hu g g₀).neg
  rw [map_tilted_smul_of_isAddHaarMeasure volume hc.ne' he]
  congr 1
  funext x
  simp only [shcherbinaTirozziCavityHamiltonian, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hc.le), mul_pow, inv_pow, Real.sq_sqrt hκ.le,
    one_mul, mul_inv_cancel_left₀ hκ.ne', PiLp.smul_apply, smul_eq_mul]
  have hsum {ι : Type} [Fintype ι] (a b : ι → ℝ) :
      (∑ j, a j * ((Real.sqrt κ)⁻¹ * b j)) = (Real.sqrt κ)⁻¹ * ∑ j, a j * b j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have harg (k : Fin M) :
      (Real.sqrt (N + 1))⁻¹ *
        ((∑ i : Fin N, g k i.castSucc * ((Real.sqrt κ)⁻¹ * x i.castSucc)) +
          Real.sqrt t * (g k (Fin.last N) * ((Real.sqrt κ)⁻¹ * x (Fin.last N)))) =
      ((Real.sqrt (N + 1))⁻¹ *
        ((∑ i : Fin N, g k i.castSucc * x i.castSucc) +
          Real.sqrt t * (g k (Fin.last N) * x (Fin.last N)))) / Real.sqrt κ := by
    rw [hsum (fun i : Fin N => g k i.castSucc) (fun i : Fin N => x i.castSucc)]
    ring
  simp only [harg]
  rw [hsum g₀ (fun i : Fin (N + 1) => x i)]
  ring

/-- Rescaling the confinement to one multiplies the two physical overlaps by `κ`.
The disorder law is arbitrary. -/
theorem shcherbinaTirozzi_overlaps_confinement_one {N M : ℕ} {κ h : ℝ} (hκ : 0 < κ)
    {u : ℝ → ℝ} (hu : Measurable u)
    (P : Measure ((Fin M → Fin N → ℝ) × (Fin N → ℝ))) :
    let G (d : (Fin M → Fin N → ℝ) × (Fin N → ℝ)) :=
      (volume : Measure (ℝ^N)).tilted fun σ => -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ
    let G' (d : (Fin M → Fin N → ℝ) × (Fin N → ℝ)) :=
      (volume : Measure (ℝ^N)).tilted fun σ =>
        -shcherbinaTirozziHamiltonian 1 (h / Real.sqrt κ) (fun s => u (s / Real.sqrt κ))
          d.1 d.2 σ
    (∫ d, ∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂(G' d) ∂P) =
      κ * ∫ d, ∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂(G d) ∂P ∧
    (∫ d, (N : ℝ)⁻¹ * ∑ i, (∫ σ, σ i ∂(G' d)) ^ 2 ∂P) =
      κ * ∫ d, (N : ℝ)⁻¹ * ∑ i, (∫ σ, σ i ∂(G d)) ^ 2 ∂P := by
  intro G G'
  have hc : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  let e := LinearEquiv.smulOfNeZero ℝ (ℝ^N) (Real.sqrt κ) hc.ne'
  let T : ℝ^N ≃ᵐ ℝ^N := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hT (x : ℝ^N) : T x = Real.sqrt κ • x := rfl
  have hG (d) : G' d = (G d).map T :=
    (map_shcherbinaTirozziGibbs_sqrt_smul hκ hu d.1 d.2).symm
  have hcoord (d) (i : Fin N) :
      (∫ σ, σ i ∂(G' d)) = Real.sqrt κ * ∫ σ, σ i ∂(G d) := by
    rw [hG, integral_map_equiv T, ← integral_const_mul]
    simp_rw [hT, PiLp.smul_apply, smul_eq_mul]
  constructor
  · rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    dsimp only
    rw [hG, integral_map_equiv T, ← integral_const_mul]
    simp_rw [hT, norm_smul, Real.norm_of_nonneg hc.le, mul_pow, Real.sq_sqrt hκ.le]
    congr 1
    funext x
    ring
  · simp_rw [hcoord, mul_pow, Real.sq_sqrt hκ.le, ← Finset.mul_sum]
    rw [← integral_const_mul]
    congr 1
    funext d
    ring

/-- Rescaling the cavity law to confinement one multiplies any quadratic replica moment
by `κ`. The base disorder may have any s-finite law. -/
theorem integral_integral_pi_shcherbinaTirozziCavityGibbs_confinement_one
    {N M : ℕ} {κ h rBar t : ℝ} (hκ : 0 < κ) (r : ℝ≥0) {u : ℝ → ℝ} (hu : Measurable u)
    (P : Measure ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) [SFinite P]
    {R : Type*} [Fintype R] (F : (R → ℝ^(N + 1)) → ℝ)
    (hF : ∀ σ, F (fun i => Real.sqrt κ • σ i) = κ * F σ) :
    let a := Real.sqrt κ
    let r' : ℝ≥0 := r / ⟨κ, hκ.le⟩
    let G (y : ℝ) (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) :=
      (volume : Measure (ℝ^(N + 1))).tilted fun σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ σ
    let G' (y : ℝ) (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) :=
      (volume : Measure (ℝ^(N + 1))).tilted fun σ =>
        -shcherbinaTirozziCavityHamiltonian 1 (h / a) r' (rBar / κ) t y
          (fun z => u (z / a)) g g₀ σ
    (∫ d, ∫ σ, F σ ∂(Measure.pi fun _ : R => G' d.1 d.2.1 d.2.2)
      ∂((gaussianReal 0 r').prod P)) =
      κ * ∫ d, ∫ σ, F σ ∂(Measure.pi fun _ : R => G d.1 d.2.1 d.2.2)
        ∂((gaussianReal 0 r).prod P) := by
  intro a r' G G'
  have ha : 0 < a := Real.sqrt_pos.2 hκ
  let S := (Homeomorph.mulLeft₀ a⁻¹ (inv_ne_zero ha.ne')).toMeasurableEquiv
  have hS (x : ℝ) : S x = x / a := by
    change a⁻¹ * x = x / a
    rw [div_eq_mul_inv, mul_comm]
  have hmap : (gaussianReal 0 r).map S = gaussianReal 0 r' := by
    rw [show ⇑S = (· / a) from funext hS, gaussianReal_map_div_const, zero_div]
    exact congrArg (fun v : ℝ≥0 => gaussianReal 0 (r / v)) (NNReal.eq (Real.sq_sqrt hκ.le))
  let T := S.prodCongr (MeasurableEquiv.refl ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)))
  have hP : ((gaussianReal 0 r).prod P).map T = (gaussianReal 0 r').prod P := by
    change ((gaussianReal 0 r).prod P).map (Prod.map S id) = _
    rw [← Measure.map_prod_map _ _ S.measurable measurable_id, Measure.map_id, hmap]
  let e := LinearEquiv.smulOfNeZero ℝ (ℝ^(N + 1)) a ha.ne'
  let U := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hG (y : ℝ) (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) :
      G' (S y) g g₀ = (G y g g₀).map U := by
    rw [hS]
    exact (map_shcherbinaTirozziCavityGibbs_sqrt_smul hκ hu g g₀).symm
  rw [← hP, integral_map_equiv T, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  change (∫ σ, F σ ∂(Measure.pi fun _ : R => G' (S d.1) d.2.1 d.2.2)) =
    κ * ∫ σ, F σ ∂(Measure.pi fun _ : R => G d.1 d.2.1 d.2.2)
  rw [hG, integral_pi_map_equiv, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ hF)

end SpinGlasses
