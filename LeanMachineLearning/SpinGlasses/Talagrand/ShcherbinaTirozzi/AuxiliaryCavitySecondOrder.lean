/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.DefinitionalFormulas
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.GibbsVariance
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSEquations

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityEndpoint
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavitySecondDerivative

/-!
# The Shcherbina--Tirozzi model: the second order estimate along the auxiliary path

Talagrand, *Spin Glasses*, Vol. I, Eqs. (3.119) and (3.120), for the observables of
Proposition 3.2.1: a product of last spins times a derivative of the new constraint.

## Main declarations

* `SpinGlasses.exists_abs_sub_sub_shcherbinaTirozziAuxCavity_prod_last_le`: Eq. (3.120), the
  increment of the marked average minus its derivative at zero is of order `1/(N+1)`.
* `SpinGlasses.exists_abs_sub_sub_shcherbinaTirozziAuxCavity_prod_last_le_of_confinement_le`:
  the same with the variance gap derived, for confinement in a bounded range.
* `SpinGlasses.exists_abs_sub_shcherbinaTirozziAuxCavity_prod_last_mul_overlap_le`: the
  comparison at `v = 0` and `v = 1` of the average with one extra centered overlap.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix NNReal Topology

namespace SpinGlasses

local notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

universe u

/-- **Eq. (3.120).** For a product of last spins and marks of total order at most two, the
increment of the auxiliary average minus its right derivative at zero is of order `1/(N+1)`. -/
theorem exists_abs_sub_sub_shcherbinaTirozziAuxCavity_prod_last_le
    {R : Type u} [Fintype R] (I : Type*) [Fintype I] (κ₀ h₀ D B_r B_diff : ℝ)
    (hκ₀ : 0 < κ₀) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {N M : ℕ} {κ h : ℝ}, κ₀ ≤ κ → |h| ≤ h₀ →
    ∀ (r : ℝ≥0) {rBar : ℝ}, rBar ≤ r → (r : ℝ) ≤ B_r → (r : ℝ) - rBar ≤ B_diff →
    ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 →
    ∀ {u : ℝ → ℝ}, ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
    (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
    (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
    ∀ (a : I → R) (d : R → ℕ), (∑ i, d i ≤ 2) →
    let P_full := (Measure.pi fun _ : Fin (M + 1) =>
      Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
    let G_full (p : (Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
      (volume : Measure (ℝ^(N + 1))).tilted fun x =>
        -shcherbinaTirozziHamiltonian κ h (fun _ => u) p.1 p.2 x
    let ρ := ∫ p, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G_full p) ∂P_full
    let q := ∫ p, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ x, x i ∂(G_full p)) ^ 2 ∂P_full
    δ₀ ≤ ρ - q →
    let J := shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u
      (fun σ => ∏ z, σ (a z) (Fin.last N)) d
    ∀ d₀ : ℝ, Tendsto (deriv J) (𝓝[>] 0) (𝓝 d₀) → |J 1 - J 0 - d₀| ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨K, hK, hw⟩ :=
    exists_mul_abs_iteratedDeriv_two_shcherbinaTirozziAuxCavity_prod_last_le (R := R)
      I κ₀ h₀ D B_r B_diff hκ₀ hδ₀
  obtain ⟨Q, _, hphys⟩ := exists_shcherbinaTirozzi_physical_parameter_bounds κ₀ h₀ D hκ₀
  refine ⟨K, hK, ?_⟩
  intro N M κ h hκ hh r rBar hrr hr hdiff t ht hM hN u hconc hu₀ huD₀ hud huD a d hd
    P_full G_full ρ q hδ J d₀ hlim
  have hκpos := hκ₀.trans_le hκ
  have hu1 : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hud 0 (by omega)
  have hu2 : Differentiable ℝ (deriv u) := by
    simpa only [iteratedDeriv_one] using hud 1 (by omega)
  have hDu : ∀ x, |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using huD 1 le_rfl (by omega)
  have hD₂ : ∀ x, |deriv (deriv u) x| ≤ D := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using huD 2 (by omega) (by omega)
  have hgrow := neg_mul_one_add_abs_le_of_abs_deriv_le hu1 hDu huD₀
  obtain ⟨hq, -, -, -⟩ := hphys N (M + 1) κ h D u hκ hh hM hconc hu₀ hgrow hu1 hu2 hDu hD₂
  let f (σ : R → ℝ^(N + 1)) := ∏ z, σ (a z) (Fin.last N)
  have hfm : Measurable f := Finset.measurable_prod _ fun z _ =>
    (PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).measurable.comp
      (measurable_pi_apply (a z))
  have hfb (σ : R → ℝ^(N + 1)) : |f σ| ≤ 1 * ∏ k, (1 + ‖σ k‖) ^ Fintype.card I :=
    abs_prod_apply_le_prod_one_add_norm_pow σ a
  have hd2 (i : R) : d i ≤ 2 :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)).trans hd
  have hcont : ContinuousOn J (Icc 0 1) :=
    continuousOn_shcherbinaTirozziAuxCavityMarked (n := 2) (D := D) hκpos r hrr ht.1 ht.2 q ρ hu₀
      (fun j hj => hud j (by omega)) (fun j h1 hj => huD j h1 (by omega)) hfm hfb d hd2
  have hδpos : 0 < ρ - q := hδ₀.trans_le hδ
  have h := norm_sub_sub_le_of_tendsto_deriv_of_weighted_iteratedDeriv_two (C := K / ((N : ℝ) + 1))
    zero_lt_one hcont hlim fun v hv => by
      have h2 := hasDerivAt_deriv_shcherbinaTirozziAuxCavityMarked (R := R) (n := 2) (D := D)
        (M := M) (h := h) hκpos r hrr ht.1 ht.2 hu₀ hud huD hfm hfb d hd2 hq hδpos hv
      exact ⟨h2.1, h2.2, hw hκ hh r hrr hr hdiff ht hM hN hconc hu₀ huD₀ hud huD a d hd hδ hv⟩
  simpa only [sub_zero, one_smul, mul_one, Real.norm_eq_abs] using h

/-- Eq. (3.120) without a premise on the variance gap: for confinement at most `κ₁` the gap is
bounded below by the variance estimate of the model. -/
theorem exists_abs_sub_sub_shcherbinaTirozziAuxCavity_prod_last_le_of_confinement_le
    {R : Type u} [Fintype R] (I : Type*) [Fintype I] (κ₀ κ₁ h₀ D B_r B_diff : ℝ)
    (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {N M : ℕ} {κ h : ℝ}, κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ →
    ∀ (r : ℝ≥0) {rBar : ℝ}, rBar ≤ r → (r : ℝ) ≤ B_r → (r : ℝ) - rBar ≤ B_diff →
    ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 →
    ∀ {u : ℝ → ℝ}, ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
    (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
    (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
    ∀ (a : I → R) (d : R → ℕ), (∑ i, d i ≤ 2) →
    let P_full := (Measure.pi fun _ : Fin (M + 1) =>
      Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
    let G_full (p : (Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
      (volume : Measure (ℝ^(N + 1))).tilted fun x =>
        -shcherbinaTirozziHamiltonian κ h (fun _ => u) p.1 p.2 x
    let ρ := ∫ p, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G_full p) ∂P_full
    let q := ∫ p, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ x, x i ∂(G_full p)) ^ 2 ∂P_full
    let J := shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u
      (fun σ => ∏ z, σ (a z) (Fin.last N)) d
    ∀ d₀ : ℝ, Tendsto (deriv J) (𝓝[>] 0) (𝓝 d₀) → |J 1 - J 0 - d₀| ≤ K / ((N : ℝ) + 1) := by
  let δ₀ := (2 * |κ₁| + 10 * |D| + 1)⁻¹
  have hδ₀ : 0 < δ₀ := by dsimp only [δ₀]; positivity
  obtain ⟨K, hK, hmain⟩ :=
    exists_abs_sub_sub_shcherbinaTirozziAuxCavity_prod_last_le (R := R) I κ₀ h₀ D B_r B_diff
      hκ₀ hδ₀
  refine ⟨K, hK, ?_⟩
  intro N M κ h hκ hκ₁ hh r rBar hrr hr hdiff t ht hM hN u hconc hu₀ huD₀ hud huD a d hd
    P_full G_full ρ q J
  have hκpos := hκ₀.trans_le hκ
  have hu1 : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hud 0 (by omega)
  have hu2 : Differentiable ℝ (deriv u) := by
    simpa only [iteratedDeriv_one] using hud 1 (by omega)
  have hDu : ∀ x, |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using huD 1 le_rfl (by omega)
  have hD₂ : ∀ x, |deriv (deriv u) x| ≤ D := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using huD 2 (by omega) (by omega)
  have hgap := inv_confinement_add_load_le_shcherbinaTirozzi_overlap_sub (N := N) (M := M + 1)
    (h := h) hκpos hM hu1 hu2 hu₀ hDu hD₂
  have hδ : δ₀ ≤ ρ - q := by
    refine le_trans ?_ hgap
    have hD0 : 0 ≤ D := (abs_nonneg _).trans (hDu 0)
    have hload : ((M + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) ≤ 10 := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast hM
    refine inv_anti₀ (add_pos_of_pos_of_nonneg (by positivity) (by positivity)) ?_
    have h1 : D * (((M + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) ≤ 10 * |D| := by
      rw [abs_of_nonneg hD0, mul_comm 10]
      exact mul_le_mul_of_nonneg_left hload hD0
    linarith [le_abs_self κ₁]
  exact hmain hκ hh r hrr hr hdiff ht hM hN hconc hu₀ huD₀ hud huD a d hd hδ

/-- The comparison of Eq. (3.119): with one more centered truncated overlap in the observable,
the averages at `v = 0` and `v = 1` differ by order `1/(N+1)`. -/
theorem exists_abs_sub_shcherbinaTirozziAuxCavity_prod_last_mul_overlap_le
    {R : Type u} [Fintype R] [DecidableEq R] (I : Type*) [Fintype I]
    (κ₀ h₀ D B_r B_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {N M : ℕ} {κ h : ℝ}, κ₀ ≤ κ → |h| ≤ h₀ →
    ∀ (r : ℝ≥0) {rBar : ℝ}, rBar ≤ r → (r : ℝ) ≤ B_r → (r : ℝ) - rBar ≤ B_diff →
    ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 →
    ∀ {u : ℝ → ℝ}, ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
    Differentiable ℝ u → Differentiable ℝ (deriv u) →
    (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
    ∀ (a : I → R) (i j : R),
    let P_full := (Measure.pi fun _ : Fin (M + 1) =>
      Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
    let G_full (p : (Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
      (volume : Measure (ℝ^(N + 1))).tilted fun x =>
        -shcherbinaTirozziHamiltonian κ h (fun _ => u) p.1 p.2 x
    let ρ := ∫ p, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G_full p) ∂P_full
    let q := ∫ p, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ x, x i ∂(G_full p)) ^ 2 ∂P_full
    let C (σ : R → ℝ^(N + 1)) :=
      ((N : ℝ) + 1)⁻¹ * ((∑ k : Fin N, σ i k.castSucc * σ j k.castSucc) +
        t * (σ i (Fin.last N) * σ j (Fin.last N))) - if i = j then ρ else q
    let J := shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u
      (fun σ => (∏ z, σ (a z) (Fin.last N)) * C σ) (fun _ => 0)
    |J 1 - J 0| ≤ K / ((N : ℝ) + 1) := by
  classical
  obtain ⟨Q, _, hphys⟩ := exists_shcherbinaTirozzi_physical_parameter_bounds κ₀ h₀ D hκ₀
  let T := Option (Option R)
  obtain ⟨K₀, hK₀, hmoment⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_abs_mul_prod_last_mul_overlap_mul_le
      (R := T) I κ₀ h₀ D B_r B_diff hκ₀
  let B := ((Fintype.card R : ℝ) + 1) ^ 2 *
    (1 + |(1 : ℝ)| + |(0 : ℝ)| + |(0 : ℝ)| + |D| + |D|) ^ (Fintype.card R + 2)
  let K := B * (Fintype.card T : ℝ) ^ 2 * K₀
  refine ⟨K, by dsimp only [K, B]; positivity, ?_⟩
  intro N M κ h hκ hh r rBar hrr hr hdiff t ht hM hN u hconc hu₀ huD₀ hu1 hu2 hDu hD₂ a i j
    P_full G_full ρ q C' J'
  let P := (gaussianReal 0 r).prod
    ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))
  let γ := gaussianReal 0 1
  let ν := (volume : Measure (ℝ^(N + 1))).prod γ
  let E₀ (ω₀ : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) (x : ℝ^(N + 1)) :=
    -shcherbinaTirozziCavityHamiltonian κ h r rBar t ω₀.1 (fun _ => u) ω₀.2.1 ω₀.2.2 x
  let S (v : ℝ) (ω : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) :=
    Real.sqrt v * ((Real.sqrt (N + 1))⁻¹ *
      ((∑ i : Fin N, ω (Sum.inl i.castSucc) * p.1 i.castSucc) +
        Real.sqrt t * (ω (Sum.inl (Fin.last N)) * p.1 (Fin.last N)))) +
      Real.sqrt (1 - v) * (Real.sqrt q * ω (Sum.inr ()) + Real.sqrt (ρ - q) * p.2)
  let C (i j : R) (σ : R → ℝ^(N + 1)) :=
    ((N : ℝ) + 1)⁻¹ * ((∑ k : Fin N, σ i k.castSucc * σ j k.castSucc) +
      t * (σ i (Fin.last N) * σ j (Fin.last N))) - if i = j then ρ else q
  let J (v : ℝ) :=
    ∫ ω₀, ∫ w, ∫ σ : R → ℝ^(N + 1) × ℝ,
      (∏ z, (σ (a z)).1 (Fin.last N)) * C i j (fun z => (σ z).1)
      ∂(Measure.pi fun _ : R => ν.tilted fun p => E₀ ω₀ p.1 + u (S v w p))
      ∂(Measure.pi fun _ : Fin (N + 1) ⊕ Unit => γ) ∂P
  have hJ : J' = J := funext fun v =>
    shcherbinaTirozziAuxCavityMarked_zero_order N M κ h r rBar t q ρ u _ v
  rw [hJ]
  have hκpos := hκ₀.trans_le hκ
  have hgrow := neg_mul_one_add_abs_le_of_abs_deriv_le hu1 hDu huD₀
  obtain ⟨hq, hqρ, hρQ, -⟩ := hphys N (M + 1) κ h D u hκ hh hM hconc hu₀ hgrow hu1 hu2 hDu hD₂
  let f (σ : R → ℝ^(N + 1)) := (∏ z, σ (a z) (Fin.last N)) * C i j σ
  obtain ⟨X, Y, -, -, -, hYY, hXX, hXm, hXb, -, -⟩ :=
    exists_auxCavity_field_coefficients N ht.1 ht.2 q
  have hC_eq (σ : R → ℝ^(N + 1)) :
      C i j σ = X (σ i) ⬝ᵥ X (σ j) - (Y ⬝ᵥ Y + (if i = j then ρ - q else 0)) := by
    rw [hXX, hYY, Real.mul_self_sqrt hq]
    dsimp only [C]
    split <;> ring
  have hC_m : Measurable (C i j) := by
    rw [show C i j = (fun σ => X (σ i) ⬝ᵥ X (σ j) -
      (Y ⬝ᵥ Y + (if i = j then ρ - q else 0))) from funext hC_eq]
    simp only [dotProduct_eq_sum]
    exact (Finset.measurable_sum _ fun k _ =>
      ((hXm k).comp (measurable_pi_apply i)).mul
        ((hXm k).comp (measurable_pi_apply j))).sub_const _
  have hl : Measurable (fun x : ℝ^(N + 1) => x (Fin.last N)) := by
    fun_prop
  have hfm : Measurable f :=
    (Finset.measurable_prod _ fun z _ => hl.comp (measurable_pi_apply (a z))).mul hC_m
  let C_b : ℝ := (∑ _ : Fin (N + 1) ⊕ Unit, |(1 : ℝ)| ^ 2) + (∑ k, Y k ^ 2) + |ρ - q|
  have hC_b (σ : R → ℝ^(N + 1)) : |C i j σ| ≤ C_b * ∏ k, (1 + ‖σ k‖) ^ 2 := by
    rw [hC_eq]
    exact abs_dotProduct_sub_dotProduct_add_le_mul_prod_one_add_norm_pow (Y := Y) hXb
      (s := if i = j then ρ - q else 0) (by split <;> simp) i j σ
  have hfb (σ : R → ℝ^(N + 1)) : |f σ| ≤
      (1 * C_b) * ∏ k, (1 + ‖σ k‖) ^ (Fintype.card I + 2) :=
    abs_mul_le_mul_prod_one_add_norm_pow (abs_prod_apply_le_prod_one_add_norm_pow σ a) (hC_b σ)
  have hcont : ContinuousOn J (Icc 0 1) := by
    simpa only [Finset.prod_const_one, mul_one] using
      continuousOn_shcherbinaTirozziAuxCavity (N := N) (M := M) (h := h) hκpos r hrr ht.1 ht.2 q ρ
        hu1 hu₀ hDu (fun _ : R => fun _ => 1) (fun _ => continuous_const)
        (M₀ := 1) (fun _ _ => by simp) hfm hfb
  have hd (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt J (deriv J v) v ∧ |deriv J v| ≤ K / ((N : ℝ) + 1) := by
    obtain ⟨L, hL, hb⟩ := exists_hasDerivAt_shcherbinaTirozziAuxCavity_abs_le
      (N := N) (M := M) (h := h) hκpos r hrr ht.1 ht.2 hq hqρ hu1 hu2 hu₀ hDu hD₂
      (fun _ : R => fun _ => 1) (fun _ => differentiable_const _)
      (by
        intro k
        change Differentiable ℝ (deriv (fun _ : ℝ => (1 : ℝ)))
        rw [show deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 from funext fun _ => deriv_const _ _]
        exact differentiable_const _)
      (M₀ := 1) (M₁ := 0) (M₂ := 0) (fun _ _ => by simp) (fun _ _ => by simp)
      (fun _ _ => by simp) hfm hfb hv
    have hL' : HasDerivAt J L v := by simpa only [Finset.prod_const_one, mul_one] using hL
    rw [hL'.deriv]
    refine ⟨hL', hb.trans ?_⟩
    let e (k : R) : T := some (some k)
    let C' (k l : T) (σ : T → ℝ^(N + 1) × ℝ) :=
      ((N : ℝ) + 1)⁻¹ * ((∑ s : Fin N, (σ k).1 s.castSucc * (σ l).1 s.castSucc) +
        t * ((σ k).1 (Fin.last N) * (σ l).1 (Fin.last N))) - if k = l then ρ else q
    let G (ω₀ : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)))
        (w : Fin (N + 1) ⊕ Unit → ℝ) :=
      ν.tilted fun p => E₀ ω₀ p.1 + u (S v w p)
    let I (k l : T) :=
      ∫ ω₀, ∫ w, ∫ σ : T → ℝ^(N + 1) × ℝ,
        |f (fun y => (σ (e y)).1)| * |C' k l σ|
        ∂(Measure.pi fun _ : T => G ω₀ w) ∂(Measure.pi fun _ : Fin (N + 1) ⊕ Unit => γ) ∂P
    change B * (∑ k : T, ∑ l : T, I k l) ≤ _
    have he : Function.Injective e :=
      (Option.some_injective (Option R)).comp (Option.some_injective R)
    have hI (k l : T) : I k l ≤ K₀ / ((N : ℝ) + 1) := by
      have hg (σ : T → ℝ^(N + 1) × ℝ) :
          C i j (fun y => (σ (e y)).1) = C' (e i) (e j) σ := by
        dsimp only [C, C']
        by_cases hij : i = j
        · simp only [hij, ite_true]
        · have hn : e i ≠ e j := fun h => hij (he h)
          rw [ite_eq_right hij, ite_eq_right hn]
      simp only [I, ← abs_mul, f, hg]
      exact hmoment hκ hh r hrr hr hdiff ht hM hN hconc hu₀ huD₀ hu1 hu2 hDu hD₂
        (fun z => e (a z)) (e i) (e j) k l (Ioo_subset_Icc_self hv)
    calc
      _ ≤ B * ∑ _ : T, ∑ _ : T, (K₀ / ((N : ℝ) + 1)) := by
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hI k l)
          (by dsimp only [B]; positivity)
      _ = _ := by
        dsimp only [K]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_two, div_eq_mul_inv]
        ring
  exact (norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo hcont
    (fun v hv => ⟨deriv J v, hd v hv⟩) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)).trans_eq (by rw [sub_zero, abs_one, mul_one])

end SpinGlasses
