/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.LastSpinTail
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityEndpoint

/-!
# Rescaling the Shcherbina--Tirozzi confinement

The change of variables `σ ↦ √κ • σ` puts the confinement at one, both in the
physical Gibbs measure and along the spin cavity path.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal SpinGlasses.DisorderNotation SpinGlasses.ConstraintOverlaps

namespace SpinGlasses

/-- Pointwise effect of scaling every spin by a real scalar. -/
theorem shcherbinaTirozziHamiltonian_smul {N M : ℕ} (κ h a : ℝ) (u : Fin M → ℝ → ℝ)
    (g : Fin M → Fin N → ℝ) (g₀ : Fin N → ℝ) (σ : ℝ^N) :
    shcherbinaTirozziHamiltonian κ h u g g₀ (a • σ) =
      shcherbinaTirozziHamiltonian (κ * a ^ 2) (h * a) (fun k y => u k (a * y)) g g₀ σ := by
  have hx (b : Fin N → ℝ) : (∑ j, b j * (a • σ : ℝ^N) j) = a * ∑ j, b j * σ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [PiLp.smul_apply, smul_eq_mul]; ring
  simp only [shcherbinaTirozziHamiltonian, hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    mul_left_comm _ a, mul_assoc]

/-- Pointwise scaling of the cavity Hamiltonian, including its last-spin field. -/
theorem shcherbinaTirozziCavityHamiltonian_smul {N M : ℕ} (κ h r rBar t y a : ℝ) (u : Fin M → ℝ → ℝ)
    (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) (σ : ℝ^(N + 1)) :
    shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ (a • σ) =
      shcherbinaTirozziCavityHamiltonian (κ * a ^ 2) (h * a) (r * a ^ 2) (rBar * a ^ 2) t (y * a)
        (fun k z => u k (a * z)) g g₀ σ := by
  have hx {ι : Type} [Fintype ι] (b c : ι → ℝ) :
      (∑ j, b j * (a * c j)) = a * ∑ j, b j * c j :=
    dotProduct_smul a b c
  have harg (k : Fin M) :
      (Real.sqrt (N + 1))⁻¹ *
        ((∑ i : Fin N, g k i.castSucc * (a * σ i.castSucc)) +
          Real.sqrt t * (g k (Fin.last N) * (a * σ (Fin.last N)))) =
      a * ((Real.sqrt (N + 1))⁻¹ *
        ((∑ i : Fin N, g k i.castSucc * σ i.castSucc) +
          Real.sqrt t * (g k (Fin.last N) * σ (Fin.last N)))) := by
    rw [hx (fun i : Fin N => g k i.castSucc) (fun i : Fin N => σ i.castSucc)]
    ring
  simp only [shcherbinaTirozziCavityHamiltonian, PiLp.smul_apply, smul_eq_mul, harg, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hx g₀ (fun i : Fin (N + 1) => σ i)]
  ring

/-- Any nonzero scalar and any confinement: no positivity and no measurability of `u`. -/
theorem map_shcherbinaTirozziGibbs_smul {N M : ℕ} (κ h : ℝ) {a : ℝ} (ha : a ≠ 0) (u : Fin M → ℝ → ℝ)
    (g : Fin M → Fin N → ℝ) (g₀ : Fin N → ℝ) :
    ((volume : Measure (ℝ^N)).tilted (fun σ =>
        -shcherbinaTirozziHamiltonian κ h u g g₀ σ)).map (a • ·) =
      volume.tilted fun x => -shcherbinaTirozziHamiltonian (κ * a⁻¹ ^ 2) (h * a⁻¹)
        (fun k y => u k (a⁻¹ * y)) g g₀ x := by
  rw [map_tilted_smul_of_isAddHaarMeasure volume ha]
  simp only [shcherbinaTirozziHamiltonian_smul]

/-- Push the cavity Gibbs law forward by any nonzero scalar. -/
theorem map_shcherbinaTirozziCavityGibbs_smul {N M : ℕ} (κ h r rBar t y : ℝ) {a : ℝ}
    (ha : a ≠ 0) (u : Fin M → ℝ → ℝ) (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) :
    ((volume : Measure (ℝ^(N + 1))).tilted (fun σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ σ)).map (a • ·) =
      volume.tilted fun x => -shcherbinaTirozziCavityHamiltonian (κ * a⁻¹ ^ 2) (h * a⁻¹)
        (r * a⁻¹ ^ 2) (rBar * a⁻¹ ^ 2) t (y * a⁻¹) (fun k z => u k (a⁻¹ * z)) g g₀ x := by
  rw [map_tilted_smul_of_isAddHaarMeasure volume ha]
  simp only [shcherbinaTirozziCavityHamiltonian_smul]

/-- Rescale the physical spin by `√κ` to obtain confinement one. -/
theorem map_shcherbinaTirozziGibbs_sqrt_smul {N M : ℕ} {κ h : ℝ} (hκ : 0 < κ)
    {u : Fin M → ℝ → ℝ} (g : Fin M → Fin N → ℝ) (g₀ : Fin N → ℝ) :
    ((volume : Measure (ℝ^N)).tilted (fun σ =>
        -shcherbinaTirozziHamiltonian κ h u g g₀ σ)).map (Real.sqrt κ • ·) =
      volume.tilted fun x =>
        -shcherbinaTirozziHamiltonian 1 (h / Real.sqrt κ)
          (fun k y => u k (y / Real.sqrt κ)) g g₀ x := by
  have ha : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
  simpa only [inv_pow, Real.sq_sqrt hκ.le, mul_inv_cancel₀ hκ.ne',
    div_eq_mul_inv, mul_comm (Real.sqrt κ)⁻¹] using
    map_shcherbinaTirozziGibbs_smul κ h ha u g g₀

/-- Rescale a cavity path at fixed disorder, with the auxiliary field divided by `√κ`
and the two RS parameters divided by `κ`. -/
theorem map_shcherbinaTirozziCavityGibbs_sqrt_smul {N M : ℕ}
    {κ h r rBar t y : ℝ} (hκ : 0 < κ) {u : Fin M → ℝ → ℝ}
    (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) :
    ((volume : Measure (ℝ^(N + 1))).tilted (fun σ =>
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ σ)).map (Real.sqrt κ • ·) =
      volume.tilted fun x => -shcherbinaTirozziCavityHamiltonian 1 (h / Real.sqrt κ)
        (r / κ) (rBar / κ) t (y / Real.sqrt κ) (fun k z => u k (z / Real.sqrt κ)) g g₀ x := by
  have ha : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
  simpa only [inv_pow, Real.sq_sqrt hκ.le, mul_inv_cancel₀ hκ.ne',
    div_eq_mul_inv, mul_comm (Real.sqrt κ)⁻¹] using
    map_shcherbinaTirozziCavityGibbs_smul κ h r rBar t y ha u g g₀

/-- Rescaling the confinement to one multiplies the two physical overlaps by `κ`.
The disorder law is arbitrary. -/
theorem shcherbinaTirozzi_overlaps_confinement_one {N M : ℕ} {κ h : ℝ} (hκ : 0 < κ)
    {u : Fin M → ℝ → ℝ}
    (P : Measure Dis[N, M]) :
    (∫ d, ∫ σ : ℝ^N, (N : ℝ)⁻¹ * ‖σ‖ ^ 2
        ∂gibbs[1, h / Real.sqrt κ, fun k s => u k (s / Real.sqrt κ), d] ∂P) =
      κ * ∫ d, ∫ σ : ℝ^N, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, u, d] ∂P ∧
    (∫ d, (N : ℝ)⁻¹ * ∑ i, (∫ σ : ℝ^N, σ i
        ∂gibbs[1, h / Real.sqrt κ, fun k s => u k (s / Real.sqrt κ), d]) ^ 2 ∂P) =
      κ * ∫ d, (N : ℝ)⁻¹ * ∑ i, (∫ σ : ℝ^N, σ i ∂gibbs[κ, h, u, d]) ^ 2 ∂P := by
  have hc : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  let T : ℝ^N ≃ᵐ ℝ^N := MeasurableEquiv.smul₀ (Real.sqrt κ) hc.ne'
  have hT (x : ℝ^N) : T x = Real.sqrt κ • x := rfl
  have hG (d : Dis[N, M]) : gibbs[1, h / Real.sqrt κ, fun k s => u k (s / Real.sqrt κ), d] =
      gibbs[κ, h, u, d].map T :=
    (map_shcherbinaTirozziGibbs_sqrt_smul hκ d.1 d.2).symm
  have hcoord (d : Dis[N, M]) (i : Fin N) :
      (∫ σ : ℝ^N, σ i ∂gibbs[1, h / Real.sqrt κ, fun k s => u k (s / Real.sqrt κ), d]) =
        Real.sqrt κ * ∫ σ : ℝ^N, σ i ∂gibbs[κ, h, u, d] := by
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

/-- The quenched replica transport for **every** nonzero scalar: no confinement or
measurability hypothesis, no homogeneity of the observable, any normed target. The printed
statement is `a = √κ` with a homogeneous `F`. -/
theorem integral_integral_pi_shcherbinaTirozziCavityGibbs_smul
    {N M : ℕ} (κ h rBar t : ℝ) {a : ℝ} (ha : a ≠ 0) (r : ℝ≥0) (u : Fin M → ℝ → ℝ)
    (P : Measure ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) [SFinite P]
    {R V : Type*} [Fintype R] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : (R → ℝ^(N + 1)) → V) :
    (∫ d, ∫ σ, F σ ∂(Measure.pi fun _ : R => volume.tilted fun σ =>
        -shcherbinaTirozziCavityHamiltonian (κ * a⁻¹ ^ 2) (h * a⁻¹) (r * a⁻¹ ^ 2)
          (rBar * a⁻¹ ^ 2) t d.1 (fun k z => u k (a⁻¹ * z)) d.2.1 d.2.2 σ)
      ∂((gaussianReal 0 (r / ⟨a ^ 2, sq_nonneg a⟩)).prod P)) =
      ∫ d, ∫ σ, F (fun i => a • σ i) ∂(Measure.pi fun _ : R => volume.tilted fun σ =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 u d.2.1 d.2.2 σ)
        ∂((gaussianReal 0 r).prod P) := by
  let S : ℝ ≃ᵐ ℝ := MeasurableEquiv.mulLeft₀ a⁻¹ (inv_ne_zero ha)
  have hmap : (gaussianReal 0 r).map S = gaussianReal 0 (r / ⟨a ^ 2, sq_nonneg a⟩) := by
    have hS : ⇑S = (· / a) := funext fun x => (div_eq_inv_mul x a).symm
    rw [hS, gaussianReal_map_div_const, zero_div]
    rfl
  let T := S.prodCongr (MeasurableEquiv.refl Dis[N + 1, M])
  have hT : MeasurePreserving T ((gaussianReal 0 r).prod P)
      ((gaussianReal 0 (r / ⟨a ^ 2, sq_nonneg a⟩)).prod P) :=
    MeasurePreserving.prod ⟨S.measurable, hmap⟩ (.id P)
  refine (hT.integral_comp T.measurableEmbedding _).symm.trans
    (integral_congr_ae (ae_of_all _ fun d => ?_))
  have hG := map_shcherbinaTirozziCavityGibbs_smul κ h r rBar t d.1 ha u d.2.1 d.2.2
  simp only [mul_comm d.1] at hG
  exact (congrArg (fun ν : Measure (ℝ^(N + 1)) => ∫ σ, F σ ∂(Measure.pi fun _ : R => ν))
    hG.symm).trans (integral_pi_map_equiv _ (MeasurableEquiv.smul₀ a ha) F)

/-- Rescaling the cavity law to confinement one multiplies any quadratic replica moment
by `κ`. The base disorder may have any s-finite law. -/
theorem integral_integral_pi_shcherbinaTirozziCavityGibbs_confinement_one
    {N M : ℕ} {κ h rBar t : ℝ} (hκ : 0 < κ) (r : ℝ≥0) {u : Fin M → ℝ → ℝ}
    (P : Measure ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) [SFinite P]
    {R : Type*} [Fintype R] (F : (R → ℝ^(N + 1)) → ℝ)
    (hF : ∀ σ, F (fun i => Real.sqrt κ • σ i) = κ * F σ) :
    (∫ d, ∫ σ, F σ ∂(Measure.pi fun _ : R => volume.tilted fun σ =>
        -shcherbinaTirozziCavityHamiltonian 1 (h / Real.sqrt κ) (r / ⟨κ, hκ.le⟩ : ℝ≥0) (rBar / κ)
          t d.1 (fun k z => u k (z / Real.sqrt κ)) d.2.1 d.2.2 σ)
      ∂((gaussianReal 0 (r / ⟨κ, hκ.le⟩)).prod P)) =
      κ * ∫ d, ∫ σ, F σ ∂(Measure.pi fun _ : R => volume.tilted fun σ =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 u d.2.1 d.2.2 σ)
        ∂((gaussianReal 0 r).prod P) := by
  have htransport := integral_integral_pi_shcherbinaTirozziCavityGibbs_smul
    κ h rBar t (Real.sqrt_pos.2 hκ).ne' r u P F
  simp only [inv_pow, Real.sq_sqrt hκ.le, mul_inv_cancel₀ hκ.ne', mul_comm (Real.sqrt κ)⁻¹,
    hF, integral_const_mul] at htransport
  exact htransport

end SpinGlasses
