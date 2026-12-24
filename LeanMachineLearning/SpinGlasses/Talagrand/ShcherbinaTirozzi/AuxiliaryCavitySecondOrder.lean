/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEstimates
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
open scoped Matrix NNReal Topology SpinGlasses.DisorderNotation

namespace SpinGlasses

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
  obtain ⟨Q, _, hphys⟩ := exists_shcherbinaTirozzi_physical_parameter_bounds κ₀ h₀ D hκ₀
  obtain ⟨K₀, hK₀, hmoment⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_abs_mul_prod_last_mul_overlap_mul_le
      (R := Option (Option R)) I κ₀ h₀ D B_r B_diff hκ₀
  refine ⟨((Fintype.card R : ℝ) + 1) ^ 2 *
    (1 + |(1 : ℝ)| + |(0 : ℝ)| + |(0 : ℝ)| + |D| + |D|) ^ (Fintype.card R + 2) *
      (((Fintype.card R : ℝ) + 2) ^ 2 * K₀), by positivity, ?_⟩
  intro N M κ h hκ hh r rBar hrr hr hdiff t ht hM hN u hconc hu₀ huD₀ hu1 hu2 hDu hD₂ a i j
    P_full G_full ρ q C J
  have hκpos := hκ₀.trans_le hκ
  obtain ⟨hq, hqρ, -, -⟩ := hphys N (M + 1) κ h D u hκ hh hM hconc hu₀
    (neg_mul_one_add_abs_le_of_abs_deriv_le hu1 hDu huD₀) hu1 hu2 hDu hD₂
  obtain ⟨T, -, hT, hTi⟩ := exists_contraction_inner_eq_truncated N ht.1 ht.2
  have hfb (σ : R → ℝ^(N + 1)) := abs_mul_le_mul_prod_one_add_norm_pow
    (abs_prod_apply_le_prod_one_add_norm_pow (j := Fin.last N) σ a)
    (abs_scaled_inner_sub_le_prod_one_add_norm hT ((N : ℝ) + 1)⁻¹ (if i = j then ρ else q) i j σ)
  simp only [hTi] at hfb
  have hfm : Measurable fun σ : R → ℝ^(N + 1) => (∏ z, σ (a z) (Fin.last N)) * C σ := by
    fun_prop
  have hJ : J = fun v => ∫ w, ∫ σ : R → ℝ^(N + 1) × ℝ,
      (∏ z, (σ (a z)).1 (Fin.last N)) * C (fun l => (σ l).1) * ∏ _l : R, (1 : ℝ)
      ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
      ∂auxLaw[N, M, r] := funext fun v => by
    simp only [Finset.prod_const_one, mul_one]
    exact shcherbinaTirozziAuxCavityMarked_zero_order N M κ h r rBar t q ρ u _ v
  have hcont : ContinuousOn J (Icc 0 1) := by
    rw [hJ]
    exact continuousOn_integral_shcherbinaTirozziAuxCavity (N := N) (M := M) (h := h) hκpos r hrr
      ht.1 ht.2 q ρ hu1 hu₀ hDu (ψ := fun _ _ => 1) (fun _ => continuous_const) (M₀ := 1)
      (by simp) hfm hfb
  refine (norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo hcont (fun v hv => ?_)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)).trans_eq
      (by rw [sub_zero, abs_one, mul_one])
  obtain ⟨d, hd, hdb⟩ := exists_hasDerivAt_integral_shcherbinaTirozziAuxCavity_abs_le
    (N := N) (M := M) (h := h) hκpos r hrr ht.1 ht.2 hq hqρ hu1 hu2 hu₀ hDu hD₂
    (ψ := fun _ _ => 1) (fun _ => differentiable_const _) (fun _ => by simp)
    (M₀ := 1) (M₁ := 0) (M₂ := 0) (by simp) (by simp) (by simp) hfm hfb hv
    (c := K₀ / ((N : ℝ) + 1)) fun k l => by
      have hb := hmoment hκ hh r hrr hr hdiff ht hM hN hconc hu₀ huD₀ hu1 hu2 hDu hD₂
        (fun z => some (some (a z))) (some (some i)) (some (some j)) k l (ρ := ρ) (q := q)
        rfl rfl (Ioo_subset_Icc_self hv)
      simp only [Option.some_inj, abs_mul] at hb
      simpa only [C, abs_mul] using hb
  rw [hJ]
  exact ⟨d, hd, hdb.trans_eq (by ring)⟩

end SpinGlasses
