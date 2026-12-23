/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.LastSpinTail
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance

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
    (P : Measure ((Fin M → Fin N → ℝ) × (Fin N → ℝ))) :
    let G (d : (Fin M → Fin N → ℝ) × (Fin N → ℝ)) :=
      (volume : Measure (ℝ^N)).tilted fun σ =>
        -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ
    let G' (d : (Fin M → Fin N → ℝ) × (Fin N → ℝ)) :=
      (volume : Measure (ℝ^N)).tilted fun σ =>
        -shcherbinaTirozziHamiltonian 1 (h / Real.sqrt κ) (fun k s => u k (s / Real.sqrt κ))
          d.1 d.2 σ
    (∫ d, ∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂(G' d) ∂P) =
      κ * ∫ d, ∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂(G d) ∂P ∧
    (∫ d, (N : ℝ)⁻¹ * ∑ i, (∫ σ, σ i ∂(G' d)) ^ 2 ∂P) =
      κ * ∫ d, (N : ℝ)⁻¹ * ∑ i, (∫ σ, σ i ∂(G d)) ^ 2 ∂P := by
  intro G G'
  have hc : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  let T : ℝ^N ≃ᵐ ℝ^N := MeasurableEquiv.smul₀ (Real.sqrt κ) hc.ne'
  have hT (x : ℝ^N) : T x = Real.sqrt κ • x := rfl
  have hG (d) : G' d = (G d).map T :=
    (map_shcherbinaTirozziGibbs_sqrt_smul hκ d.1 d.2).symm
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

/-- The quenched replica transport for **every** nonzero scalar: no confinement or
measurability hypothesis, no homogeneity of the observable, any normed target. The printed
statement is `a = √κ` with a homogeneous `F`. -/
theorem integral_integral_pi_shcherbinaTirozziCavityGibbs_smul
    {N M : ℕ} (κ h rBar t : ℝ) {a : ℝ} (ha : a ≠ 0) (r : ℝ≥0) (u : Fin M → ℝ → ℝ)
    (P : Measure ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) [SFinite P]
    {R V : Type*} [Fintype R] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : (R → ℝ^(N + 1)) → V) :
    let r' : ℝ≥0 := r / ⟨a ^ 2, sq_nonneg a⟩
    let G (y : ℝ) (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) :=
      (volume : Measure (ℝ^(N + 1))).tilted fun σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ σ
    let G' (y : ℝ) (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) :=
      (volume : Measure (ℝ^(N + 1))).tilted fun σ =>
        -shcherbinaTirozziCavityHamiltonian (κ * a⁻¹ ^ 2) (h * a⁻¹) (r * a⁻¹ ^ 2)
          (rBar * a⁻¹ ^ 2) t y (fun k z => u k (a⁻¹ * z)) g g₀ σ
    (∫ d, ∫ σ, F σ ∂(Measure.pi fun _ : R => G' d.1 d.2.1 d.2.2)
      ∂((gaussianReal 0 r').prod P)) =
      ∫ d, ∫ σ, F (fun i => a • σ i) ∂(Measure.pi fun _ : R => G d.1 d.2.1 d.2.2)
        ∂((gaussianReal 0 r).prod P) := by
  intro r' G G'
  let S : ℝ ≃ᵐ ℝ := MeasurableEquiv.mulLeft₀ a⁻¹ (inv_ne_zero ha)
  have hmap : (gaussianReal 0 r).map S = gaussianReal 0 r' := by
    rw [show ⇑S = (· / a) from funext fun x => by
      change a⁻¹ * x = x / a
      rw [div_eq_mul_inv, mul_comm], gaussianReal_map_div_const, zero_div]
    rfl
  let T := S.prodCongr (MeasurableEquiv.refl ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)))
  have hP : ((gaussianReal 0 r).prod P).map T = (gaussianReal 0 r').prod P :=
    ((⟨S.measurable, hmap⟩ : MeasurePreserving S (gaussianReal 0 r) (gaussianReal 0 r')).prod
      (MeasurePreserving.id P)).map_eq
  have hG (y : ℝ) (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) :
      G' (S y) g g₀ = (G y g g₀).map (MeasurableEquiv.smul₀ a ha) := by
    change G' (a⁻¹ * y) g g₀ = (G y g g₀).map (a • ·)
    simpa only [G, G', mul_comm a⁻¹] using
      (map_shcherbinaTirozziCavityGibbs_smul κ h r rBar t y ha u g g₀).symm
  rw [← hP, integral_map_equiv T]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  change (∫ σ, F σ ∂(Measure.pi fun _ : R => G' (S d.1) d.2.1 d.2.2)) =
    ∫ σ, F (fun i => a • σ i) ∂(Measure.pi fun _ : R => G d.1 d.2.1 d.2.2)
  rw [hG]
  exact integral_pi_map_equiv (G d.1 d.2.1 d.2.2) (MeasurableEquiv.smul₀ a ha) F

/-- Rescaling the cavity law to confinement one multiplies any quadratic replica moment
by `κ`. The base disorder may have any s-finite law. -/
theorem integral_integral_pi_shcherbinaTirozziCavityGibbs_confinement_one
    {N M : ℕ} {κ h rBar t : ℝ} (hκ : 0 < κ) (r : ℝ≥0) {u : Fin M → ℝ → ℝ}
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
          (fun k z => u k (z / a)) g g₀ σ
    (∫ d, ∫ σ, F σ ∂(Measure.pi fun _ : R => G' d.1 d.2.1 d.2.2)
      ∂((gaussianReal 0 r').prod P)) =
      κ * ∫ d, ∫ σ, F σ ∂(Measure.pi fun _ : R => G d.1 d.2.1 d.2.2)
        ∂((gaussianReal 0 r).prod P) := by
  intro a r' G G'
  have ha : a ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
  have ha₂ : a ^ 2 = κ := Real.sq_sqrt hκ.le
  have htransport := integral_integral_pi_shcherbinaTirozziCavityGibbs_smul
    κ h rBar t ha r u P F
  have hF' (σ : R → ℝ^(N + 1)) : F (fun i => a • σ i) = κ * F σ := hF σ
  simp only [inv_pow, ha₂, mul_inv_cancel₀ hκ.ne', mul_comm a⁻¹,
    hF', integral_const_mul] at htransport
  exact htransport

end SpinGlasses
