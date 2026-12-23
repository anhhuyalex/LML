/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MulExpMoment
import LeanMachineLearning.ForMathlib.Probability.Gibbs.GaussianRowDecoupling

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ConstraintPotential
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ExponentialNormMoment
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RowSplitting

/-!
# One constraint of the Shcherbina--Tirozzi model with different potentials

The system has one potential `u j` for each constraint `j`. Let `ρ = 𝔼⟨R₁₁⟩` and `q = 𝔼⟨R₁₂⟩`. Up
to errors of order `1 / √N`, uniformly in the potentials,

* removing one constraint does not change `ρ` and `q`;
* the constraint `k` changes the expected logarithm of the partition function by
  `𝔼_z log 𝔼_ξ exp u_k (√q z + √(ρ - q) ξ)`;
* the field of the constraint `k` in several replicas behaves like `√q z + √(ρ - q) ξ_r` with the
  density `exp u_k`, where `z` is common to the replicas.

No cavity in the spins and no exchangeability of the constraints is used.

## Main declarations

* `SpinGlasses.exists_abs_overlap_sub_removeRow_le`
* `SpinGlasses.exists_abs_log_partition_increment_sub_le`
* `SpinGlasses.exists_abs_integral_replicas_row_sub_le`
-/

public section

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace Real

namespace SpinGlasses

open scoped ConstraintOverlaps

/-- The estimate `exists_weighted_overlap_error_le` for constraint potentials. -/
theorem IsConstraintPotential.exists_weighted_overlap_error_le (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ (K Q : ℝ) (N₀ : ℕ), 0 ≤ K ∧ 0 ≤ Q ∧ 0 < N₀ ∧
      ∀ (N M : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ),
      N₀ ≤ N → κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * N → (∀ j, IsConstraintPotential D (u j)) →
      ∀ ρ q : ℝ,
      ρ = selfOverlap[N, M, κ, h, u] → q = overlap[N, M, κ, h, u] →
      0 ≤ q ∧ q ≤ ρ ∧ ρ ≤ Q ∧
        (∀ d : Dis[N, M], Integrable (fun σ : ℝ^N => Real.exp (t * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2)))
          gibbs[κ, h, u, d]) ∧
        ∀ a b : ℝ, ∃ W : Dis[N, M] → ℝ, Integrable W law[N, M] ∧
          ∫ d, W d ∂law[N, M] ≤ K * ((Real.sqrt N)⁻¹ + |ρ - a| + |q - b|) ∧
          ∀ d : Dis[N, M],
          ((∫ σ : ℝ^N, |(N : ℝ)⁻¹ * ‖σ‖ ^ 2 - a| ∂gibbs[κ, h, u, d]) +
            ∫ p : ℝ^N × ℝ^N, |(N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - b|
              ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d])) *
            ∫ σ : ℝ^N, Real.exp (t * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2)) ∂gibbs[κ, h, u, d] ≤ W d := by
  obtain ⟨K, Q, N₀, hK, hQ, hN₀, hW⟩ := SpinGlasses.exists_weighted_overlap_error_le κ₀ h₀ D hκ₀ ht
  exact ⟨K, Q, N₀, hK, hQ, hN₀, fun N M κ h u hN hκ hh hM hu ρ q hρ hq => hW N M κ h u hN hκ hh hM
    (fun j => (hu j).concaveOn) (fun j => (hu j).nonpos) (fun j => (hu j).growth)
    (fun j => (hu j).differentiable) (fun j => (hu j).abs_deriv_le)
    (fun j => (hu j).abs_deriv_sub_le) ρ q hρ hq⟩

/-- The estimate `exists_weighted_overlap_error_sq_le` for constraint potentials. -/
theorem IsConstraintPotential.exists_weighted_overlap_error_sq_le (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ (K : ℝ) (N₀ : ℕ), 0 ≤ K ∧ 0 < N₀ ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ),
      N₀ ≤ N → κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * N → (∀ j, IsConstraintPotential D (u j)) →
      ∀ ρ q : ℝ,
      ρ = selfOverlap[N, M, κ, h, u] → q = overlap[N, M, κ, h, u] →
      ∃ W : Dis[N, M] → ℝ, Integrable W law[N, M] ∧ ∫ d, W d ∂law[N, M] ≤ K / N ∧
        ∀ d : Dis[N, M],
          ((∫ σ : ℝ^N, ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ) ^ 2 ∂gibbs[κ, h, u, d]) +
            ∫ p : ℝ^N × ℝ^N, ((N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q) ^ 2
              ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d])) *
            ∫ σ : ℝ^N, Real.exp (t * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2)) ∂gibbs[κ, h, u, d] ≤ W d := by
  obtain ⟨K, N₀, hK, hN₀, hW⟩ := SpinGlasses.exists_weighted_overlap_error_sq_le κ₀ h₀ D hκ₀ ht
  exact ⟨K, N₀, hK, hN₀, fun N M κ h u hN hκ hh hM hu ρ q hρ hq => hW N M κ h u hN hκ hh hM
    (fun j => (hu j).concaveOn) (fun j => (hu j).nonpos) (fun j => (hu j).growth)
    (fun j => (hu j).differentiable) (fun j => (hu j).abs_deriv_le)
    (fun j => (hu j).abs_deriv_sub_le) ρ q hρ hq⟩

/-- The energy is confined at each fixed disorder. -/
theorem exists_confinement_shcherbinaTirozziHamiltonian {N M : ℕ} (κ h : ℝ) {u : Fin M → ℝ → ℝ}
    (hu : ∀ k, Continuous (u k)) (hu0 : ∀ k x, u k x ≤ 0) (d : Dis[N, M]) :
    ∃ B c : ℝ, 0 ≤ B ∧
      (∀ σ, -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ ≤ B * ‖σ‖ - κ * ‖σ‖ ^ 2) ∧
      ∀ σ, ‖σ‖ ≤ 1 → -c ≤ -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ := by
  have hc : Continuous fun σ : ℝ^N => shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ := by
    simp only [shcherbinaTirozziHamiltonian]
    have (k : Fin M) : Continuous fun σ : ℝ^N => u k ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i) :=
      (hu k).comp (by fun_prop)
    fun_prop
  obtain ⟨c, hc'⟩ := (isCompact_closedBall (0 : ℝ^N) 1).bddAbove_image hc.continuousOn
  refine ⟨‖WithLp.toLp 2 (fun i => h * d.2 i)‖, c, norm_nonneg _, fun σ => ?_, fun σ hσ =>
    neg_le_neg (hc' ⟨σ, by simpa using hσ, rfl⟩)⟩
  have h1 := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) =>
    hu0 k ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i)
  have h2 := real_inner_le_norm (WithLp.toLp 2 (fun i => h * d.2 i)) σ
  rw [neg_shcherbinaTirozziHamiltonian_eq]
  linarith only [h1, h2]

/-- A function which is close to a constant has an integral close to the constant. -/
theorem abs_integral_sub_le_of_abs_sub_le {A : Type*} [MeasurableSpace A] {P : Measure A}
    [IsProbabilityMeasure P] {Φ W : A → ℝ} {c : ℝ} (hΦ : AEStronglyMeasurable Φ P)
    (hW : Integrable W P) (h : ∀ x, |Φ x - c| ≤ W x) : |(∫ x, Φ x ∂P) - c| ≤ ∫ x, W x ∂P := by
  have hi : Integrable (fun x => Φ x - c) P :=
    hW.mono' (hΦ.sub aestronglyMeasurable_const) (ae_of_all _ h)
  have hΦi : Integrable Φ P := (hi.add (integrable_const c)).congr (ae_of_all _ fun x =>
    sub_add_cancel (Φ x) c)
  have e : (∫ x, Φ x ∂P) - c = ∫ x, Φ x - c ∂P := by
    rw [integral_sub hΦi (integrable_const c), integral_const, probReal_univ, one_smul]
  rw [e]
  exact norm_integral_le_of_norm_le hW (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (h x))

/-- Collecting the constants in the error of the row estimates. -/
private theorem mul_mul_mul_le_of_mul_le {c I J E E' W : ℝ} (hc : 0 ≤ c) (hI : 0 ≤ I)
    (hJ : 0 ≤ J) (hE : 0 ≤ E) (hEE' : E ≤ E') (hW : I * J ≤ W) :
    c * (I * (E * J)) ≤ c * E' * W := by
  have h := mul_le_mul hEE' hW (mul_nonneg hI hJ) (hE.trans hEE')
  have h' := mul_le_mul_of_nonneg_left h hc
  linarith only [h']

/-- **Adding one constraint: the partition function.** For `N ≥ N₀`, the constraint `k` changes the
expected logarithm of the partition function by `𝔼_z log 𝔼_ξ exp u_k (√q z + √(ρ - q) ξ)` up to
`K / √N`, where `ρ` and `q` are the mean overlaps of the system without the constraint `k`. -/
theorem exists_abs_log_partition_increment_sub_le (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ (K : ℝ) (N₀ : ℕ), 0 ≤ K ∧ 0 < N₀ ∧
      ∀ (N M : ℕ) (κ h : ℝ) (u : Fin (M + 1) → ℝ → ℝ) (k : Fin (M + 1)),
      N₀ ≤ N → κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * N → (∀ j, IsConstraintPotential D (u j)) →
      ∀ ρ q : ℝ, ρ = selfOverlap[N, M, κ, h, fun j => u (k.succAbove j)] →
      q = overlap[N, M, κ, h, fun j => u (k.succAbove j)] →
      |((∫ d : Dis[N, M + 1], Real.log (∫ σ, Real.exp
            (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)) ∂law[N, M + 1]) -
          ∫ d : Dis[N, M], Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h
            (fun j => u (k.succAbove j)) d.1 d.2 σ)) ∂law[N, M]) -
        ∫ z, Real.log (∫ ξ, Real.exp (u k (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ))
          ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1)| ≤ K / Real.sqrt N := by
  obtain ⟨K, Q, N₀, hK, hQ, hN₀, hW⟩ := IsConstraintPotential.exists_weighted_overlap_error_le
    κ₀ h₀ D hκ₀ (t := (2 * D) ^ 2 / 2) (by positivity)
  refine ⟨|D + D ^ 2| * (2 * Real.exp (2 * D)) * Real.exp ((2 * D) ^ 2 / 2 * Q) * K, N₀,
    by positivity, hN₀, fun N M κ h u k hN hκ hh hM hu ρ q hρ hq => ?_⟩
  have hD := (hu 0).bound_nonneg
  have hκ0 := hκ₀.trans_le hκ
  obtain ⟨hq0, hqρ, hρQ, he, hW'⟩ := hW N M κ h (fun j => u (k.succAbove j)) hN hκ hh hM
    (fun j => hu _) ρ q hρ hq
  obtain ⟨W, hWi, hWle, hWd⟩ := hW' ρ q
  obtain ⟨hinc, hinc'⟩ := integral_log_partition_shcherbinaTirozzi_sub_removeRow (N := N) (h := h)
    hκ0 (fun j => (hu j).measurable) (fun j => (hu j).nonpos) (fun j => (hu j).growth) k
  rw [hinc']
  simp only [sub_self, abs_zero, add_zero] at hWle
  refine (abs_integral_sub_le_of_abs_sub_le hinc.aestronglyMeasurable (hWi.const_mul
    ((D + D ^ 2) * (2 * Real.exp (2 * D)) * Real.exp ((2 * D) ^ 2 / 2 * Q)))
      fun d => ?_).trans ?_
  · obtain ⟨B, c, hB, hconf, hlow⟩ := exists_confinement_shcherbinaTirozziHamiltonian κ h
      (u := fun j => u (k.succAbove j)) (fun j => (hu _).differentiable.continuous)
      (fun j => (hu _).nonpos) d
    have hs : (Real.sqrt N)⁻¹ ^ 2 = (N : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt N.cast_nonneg]
    have hx (x : ℝ^N) := Real.exp_sq_mul_add_div_two (2 * D) ((N : ℝ)⁻¹ * ‖x‖ ^ 2) ρ
    have h1 := abs_integral_log_integral_exp_row_sub_le (E₀ := fun σ =>
        -shcherbinaTirozziHamiltonian κ h (fun j => u (k.succAbove j)) d.1 d.2 σ) hκ0 hB
      (measurable_shcherbinaTirozziHamiltonian_apply κ h (fun j => (hu _).measurable) d.1 d.2).neg
      hconf hlow (s := (Real.sqrt N)⁻¹) hq0 hqρ (hu k).differentiable (hu k).differentiable_deriv
      (hu k).nonpos (hu k).growth (hu k).abs_deriv_le (hu k).abs_deriv_deriv_le
      (by simp only [hs, hx]; exact (he d).const_mul _)
    simp only [hs, hx, integral_const_mul] at h1
    refine h1.trans (le_of_eq_of_le ?_ (mul_mul_mul_le_of_mul_le
      (c := (D + D ^ 2) * (2 * Real.exp (2 * D))) (by positivity)
      (add_nonneg (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _))
      (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hρQ (by positivity))) (hWd d)))
    ring
  · rw [integral_const_mul, abs_of_nonneg (by positivity : 0 ≤ D + D ^ 2), mul_div_assoc,
      div_eq_mul_inv K]
    exact mul_le_mul_of_nonneg_left hWle (by positivity)

/-- The average over two replicas of a function of the first plus a function of the pair. -/
private theorem integrable_and_integral_pi_add_pair {A : Type*} [MeasurableSpace A] {P : Measure A}
    [IsProbabilityMeasure P] {f : A → ℝ} {φ : A × A → ℝ} (hf : Integrable f P)
    (hφ : Integrable φ (P.prod P)) :
    Integrable (fun σ : Fin 2 → A => f (σ 0) + φ (σ 0, σ 1)) (Measure.pi fun _ : Fin 2 => P) ∧
      ∫ σ : Fin 2 → A, f (σ 0) + φ (σ 0, σ 1) ∂(Measure.pi fun _ : Fin 2 => P) =
        (∫ x, f x ∂P) + ∫ p, φ p ∂(P.prod P) := by
  have h1 := measurePreserving_eval (fun _ : Fin 2 => P) 0
  have h2 := TauCeti.measurePreserving_eval_pair (fun _ : Fin 2 => P) (show (0 : Fin 2) ≠ 1 by simp)
  have hi₁ : Integrable (fun σ : Fin 2 → A => f (σ 0)) (Measure.pi fun _ : Fin 2 => P) :=
    h1.integrable_comp_of_integrable hf
  have hi₂ : Integrable (fun σ : Fin 2 → A => φ (σ 0, σ 1)) (Measure.pi fun _ : Fin 2 => P) :=
    h2.integrable_comp_of_integrable hφ
  refine ⟨hi₁.add hi₂, (integral_add hi₁ hi₂).trans (congrArg₂ _ ?_ ?_)⟩
  · exact h1.integral_comp_of_aestronglyMeasurable hf.aestronglyMeasurable
  · exact h2.integral_comp_of_aestronglyMeasurable hφ.aestronglyMeasurable

/-- The mean distances of the overlaps from two numbers, written with two replicas. -/
private theorem integrable_and_integral_abs_overlaps_sub {N M : ℕ} {κ h : ℝ} (hκ : 0 < κ)
    {u : Fin M → ℝ → ℝ} (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0) (ρ q : ℝ)
    (d : Dis[N, M]) :
    Integrable (fun σ : Fin 2 → ℝ^N => |(N : ℝ)⁻¹ * ‖σ 0‖ ^ 2 - ρ| + |(N : ℝ)⁻¹ * ⟪σ 0, σ 1⟫ - q|)
        (Measure.pi fun _ : Fin 2 => gibbs[κ, h, u, d]) ∧
      ∫ σ : Fin 2 → ℝ^N, |(N : ℝ)⁻¹ * ‖σ 0‖ ^ 2 - ρ| + |(N : ℝ)⁻¹ * ⟪σ 0, σ 1⟫ - q|
          ∂(Measure.pi fun _ : Fin 2 => gibbs[κ, h, u, d]) =
        (∫ σ : ℝ^N, |(N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ| ∂gibbs[κ, h, u, d]) +
          ∫ p : ℝ^N × ℝ^N, |(N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q|
            ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d]) := by
  have : IsProbabilityMeasure gibbs[κ, h, u, d] :=
    isProbabilityMeasure_shcherbinaTirozziGibbs hκ hu hu0 d.1 d.2
  obtain ⟨m1, m2⟩ := memLp_shcherbinaTirozzi_overlaps_sub (h := h) hκ hu hu0 d ρ q 2
  exact integrable_and_integral_pi_add_pair (m1.integrable one_le_two).abs
    (m2.integrable one_le_two).abs

/-- The mean distances of the overlaps from two numbers are integrable functions of the disorder,
if they are dominated with a factor that is at least one. -/
private theorem integrable_integral_abs_overlaps_sub {N M : ℕ} {κ h t : ℝ} (hκ : 0 < κ)
    (ht : 0 ≤ t) {u : Fin M → ℝ → ℝ} (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (ρ q : ℝ) {W : Dis[N, M] → ℝ} (hW : Integrable W law[N, M])
    (he : ∀ d : Dis[N, M], Integrable (fun σ : ℝ^N => Real.exp (t * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2)))
      gibbs[κ, h, u, d])
    (hWd : ∀ d : Dis[N, M], ((∫ σ : ℝ^N, |(N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ| ∂gibbs[κ, h, u, d]) +
      ∫ p : ℝ^N × ℝ^N, |(N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q|
        ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d])) *
      ∫ σ : ℝ^N, Real.exp (t * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2)) ∂gibbs[κ, h, u, d] ≤ W d) :
    Integrable (fun d : Dis[N, M] => ∫ σ : Fin 2 → ℝ^N,
      |(N : ℝ)⁻¹ * ‖σ 0‖ ^ 2 - ρ| + |(N : ℝ)⁻¹ * ⟪σ 0, σ 1⟫ - q|
        ∂(Measure.pi fun _ : Fin 2 => gibbs[κ, h, u, d])) law[N, M] := by
  have hm : Measurable fun d : Dis[N, M] => ∫ σ : Fin 2 → ℝ^N,
      |(N : ℝ)⁻¹ * ‖σ 0‖ ^ 2 - ρ| + |(N : ℝ)⁻¹ * ⟪σ 0, σ 1⟫ - q|
        ∂(Measure.pi fun _ : Fin 2 => gibbs[κ, h, u, d]) :=
    measurable_integral_pi_tilted (measurable_shcherbinaTirozziHamiltonian (N := N) κ h hu).neg
      (G := fun _ (σ : Fin 2 → ℝ^N) =>
        |(N : ℝ)⁻¹ * ‖σ 0‖ ^ 2 - ρ| + |(N : ℝ)⁻¹ * ⟪σ 0, σ 1⟫ - q|) (by fun_prop)
  refine hW.mono' hm.aestronglyMeasurable (ae_of_all _ fun d => ?_)
  have : IsProbabilityMeasure gibbs[κ, h, u, d] :=
    isProbabilityMeasure_shcherbinaTirozziGibbs hκ hu hu0 d.1 d.2
  have h0 : 0 ≤ ∫ σ : Fin 2 → ℝ^N, |(N : ℝ)⁻¹ * ‖σ 0‖ ^ 2 - ρ| + |(N : ℝ)⁻¹ * ⟪σ 0, σ 1⟫ - q|
      ∂(Measure.pi fun _ : Fin 2 => gibbs[κ, h, u, d]) := integral_nonneg fun σ => by positivity
  rw [Real.norm_of_nonneg h0]
  refine (le_mul_of_one_le_right h0
    (one_le_integral_exp_mul ht (ae_of_all _ fun σ => by positivity) (he d))).trans ?_
  rw [(integrable_and_integral_abs_overlaps_sub hκ hu hu0 ρ q d).2]
  exact hWd d

/-- In a system of `M + 1` constraints the mean distances of the overlaps from the mean overlaps
without the constraint `k` are of order `1 / √N`. -/
theorem exists_integral_abs_overlap_sub_removeRow_le (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ (K : ℝ) (N₀ : ℕ), 0 ≤ K ∧ 0 < N₀ ∧
      ∀ (N M : ℕ) (κ h : ℝ) (u : Fin (M + 1) → ℝ → ℝ) (k : Fin (M + 1)),
      N₀ ≤ N → κ₀ ≤ κ → |h| ≤ h₀ → M + 1 ≤ 10 * N → (∀ j, IsConstraintPotential D (u j)) →
      ∀ ρ q : ℝ, ρ = selfOverlap[N, M, κ, h, fun j => u (k.succAbove j)] →
      q = overlap[N, M, κ, h, fun j => u (k.succAbove j)] →
      ∃ V : Dis[N, M + 1] → ℝ, Integrable V law[N, M + 1] ∧
        ∫ d, V d ∂law[N, M + 1] ≤ K / Real.sqrt N ∧ ∀ d : Dis[N, M + 1],
          (∫ σ : ℝ^N, |(N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ| ∂gibbs[κ, h, u, d]) +
            ∫ p : ℝ^N × ℝ^N, |(N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q|
              ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d]) ≤ V d := by
  obtain ⟨K, Q, N₀, hK, hQ, hN₀, hW⟩ := IsConstraintPotential.exists_weighted_overlap_error_le
    κ₀ h₀ D hκ₀ (t := (2 * D) ^ 2 / 2) (by positivity)
  refine ⟨2 * Real.exp (2 * D) * K, N₀, by positivity, hN₀,
    fun N M κ h u k hN hκ hh hM hu ρ q hρ hq => ?_⟩
  have hD := (hu 0).bound_nonneg
  have hκ0 := hκ₀.trans_le hκ
  obtain ⟨-, -, -, he, hW'⟩ := hW N M κ h (fun j => u (k.succAbove j)) hN hκ hh (by omega)
    (fun j => hu _) ρ q hρ hq
  obtain ⟨W, hWi, hWle, hWd⟩ := hW' ρ q
  obtain ⟨-, -, -, hef, hWf⟩ := hW N (M + 1) κ h u hN hκ hh hM hu _ _ rfl rfl
  obtain ⟨Wf, hWfi, -, hWfd⟩ := hWf ρ q
  simp only [sub_self, abs_zero, add_zero] at hWle
  let F (σ : Fin 2 → ℝ^N) : ℝ := |(N : ℝ)⁻¹ * ‖σ 0‖ ^ 2 - ρ| + |(N : ℝ)⁻¹ * ⟪σ 0, σ 1⟫ - q|
  have hFm : Measurable F := by fun_prop
  have hum (j : Fin (M + 1)) := (hu j).measurable
  have hu0 (j : Fin (M + 1)) := (hu j).nonpos
  have hVi := integrable_integral_abs_overlaps_sub hκ0 (by positivity) hum hu0 ρ q hWfi hef hWfd
  refine ⟨_, hVi, ?_, fun d => (integrable_and_integral_abs_overlaps_sub hκ0 hum hu0 ρ q d).2.ge⟩
  obtain ⟨hs, hs'⟩ := integral_integral_pi_shcherbinaTirozziGibbs_eq_removeRow hum k
    (F := fun _ => F) (hFm.comp measurable_snd) hVi
  rw [hs']
  refine (integral_mono hs (hWi.const_mul (2 * Real.exp (2 * D))) fun d => ?_).trans ?_
  · have hN2 : (Real.sqrt N)⁻¹ ^ 2 = (N : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt N.cast_nonneg]
    have hx (x : ℝ^N) : Real.exp ((2 * D) ^ 2 * ((N : ℝ)⁻¹ * ‖x‖ ^ 2) / 2) =
        Real.exp ((2 * D) ^ 2 / 2 * ((N : ℝ)⁻¹ * ‖x‖ ^ 2)) := by rw [mul_div_right_comm]
    obtain ⟨f1, f2⟩ := integrable_and_integral_abs_overlaps_sub (h := h) hκ0
      (u := fun j => u (k.succAbove j)) (fun j => hum _) (fun j => hu0 _) ρ q d
    have h1 := integral_integral_pi_tilted_row_le (R := Fin 2) (E₀ := fun σ =>
        -shcherbinaTirozziHamiltonian κ h (fun j => u (k.succAbove j)) d.1 d.2 σ)
      (integrable_exp_neg_shcherbinaTirozziHamiltonian hκ0 (fun j => hum _) (fun j => hu0 _)
        d.1 d.2)
      (Real.sqrt N)⁻¹ (hum k) (hu0 k) (hu k).growth
      (by simp only [Fintype.card_fin, Nat.cast_ofNat, hN2, hx]; exact he d) (F := F)
      (fun σ => by positivity) hFm f1
    simp only [Fintype.card_fin, Nat.cast_ofNat, hN2, hx] at h1
    rw [f2, mul_assoc] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hWd d) (by positivity))
  · rw [integral_const_mul, mul_div_assoc, div_eq_mul_inv K]
    exact mul_le_mul_of_nonneg_left hWle (by positivity)

/-- **Adding one constraint: the overlaps.** For `N ≥ N₀`, the mean overlaps with and without the
constraint `k` differ by at most `K / √N`. -/
theorem exists_abs_overlap_sub_removeRow_le (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ (K : ℝ) (N₀ : ℕ), 0 ≤ K ∧ 0 < N₀ ∧
      ∀ (N M : ℕ) (κ h : ℝ) (u : Fin (M + 1) → ℝ → ℝ) (k : Fin (M + 1)),
      N₀ ≤ N → κ₀ ≤ κ → |h| ≤ h₀ → M + 1 ≤ 10 * N → (∀ j, IsConstraintPotential D (u j)) →
      |selfOverlap[N, M + 1, κ, h, u] - selfOverlap[N, M, κ, h, fun j => u (k.succAbove j)]| ≤
          K / Real.sqrt N ∧
        |overlap[N, M + 1, κ, h, u] - overlap[N, M, κ, h, fun j => u (k.succAbove j)]| ≤
          K / Real.sqrt N := by
  obtain ⟨K, N₀, hK, hN₀, hV⟩ := exists_integral_abs_overlap_sub_removeRow_le κ₀ h₀ D hκ₀
  refine ⟨K, N₀, hK, hN₀, fun N M κ h u k hN hκ hh hM hu => ?_⟩
  obtain ⟨V, hVi, hVle, hVd⟩ := hV N M κ h u k hN hκ hh hM hu _ _ rfl rfl
  have hκ0 := hκ₀.trans_le hκ
  have hum (j : Fin (M + 1)) := (hu j).measurable
  have hE := (measurable_shcherbinaTirozziHamiltonian (N := N) κ h hum).neg
  have hm₁ : Measurable fun d : Dis[N, M + 1] => ∫ σ : ℝ^N, (N : ℝ)⁻¹ * ‖σ‖ ^ 2
      ∂gibbs[κ, h, u, d] := measurable_integral_tilted hE (by fun_prop)
  have hdist {A : Type} [MeasurableSpace A] {P : Measure A} [IsProbabilityMeasure P] {f : A → ℝ}
      {a : ℝ} (hf : Integrable (fun x => f x - a) P) :
      |(∫ x, f x ∂P) - a| ≤ ∫ x, |f x - a| ∂P := by
    refine (abs_integral_sub_le_of_abs_sub_le ?_ hf.abs fun x => le_rfl)
    exact (hf.aestronglyMeasurable.add aestronglyMeasurable_const).congr
      (ae_of_all _ fun x => sub_add_cancel (f x) a)
  have hprob (d : Dis[N, M + 1]) : IsProbabilityMeasure gibbs[κ, h, u, d] :=
    isProbabilityMeasure_shcherbinaTirozziGibbs hκ0 hum (fun j => (hu j).nonpos) d.1 d.2
  have hL (d : Dis[N, M + 1]) (a b : ℝ) := memLp_shcherbinaTirozzi_overlaps_sub (h := h) hκ0
    hum (fun j => (hu j).nonpos) d a b 2
  have hm₂ : Measurable fun d : Dis[N, M + 1] => ∫ p : ℝ^N × ℝ^N, (N : ℝ)⁻¹ * ⟪p.1, p.2⟫
      ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d]) :=
    measurable_integral_prod_tilted_dep
      (e := fun (d : Dis[N, M + 1]) σ => -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ) hE
      (F := fun _ p => (N : ℝ)⁻¹ * ⟪p.1, p.2⟫) (by fun_prop) fun d => by
        simpa only [sub_zero] using (hL d 0 0).2.integrable one_le_two
  refine ⟨(abs_integral_sub_le_of_abs_sub_le hm₁.aestronglyMeasurable hVi fun d => ?_).trans hVle,
    (abs_integral_sub_le_of_abs_sub_le hm₂.aestronglyMeasurable hVi fun d => ?_).trans hVle⟩
  · exact (hdist ((hL d _ 0).1.integrable one_le_two)).trans
      ((le_add_of_nonneg_right (integral_nonneg fun _ => abs_nonneg _)).trans (hVd d))
  · exact (hdist ((hL d 0 _).2.integrable one_le_two)).trans
      ((le_add_of_nonneg_left (integral_nonneg fun _ => abs_nonneg _)).trans (hVd d))

/-- A replica average of a bounded function of the row `k` and the replicas is an integrable
function of the disorder. -/
private theorem integrable_integral_replicas_row {N M : ℕ} {R : Type*} [Fintype R] {κ h C : ℝ}
    (hκ : 0 < κ) {u : Fin (M + 1) → ℝ → ℝ} (hu : ∀ j, Measurable (u j)) (hu0 : ∀ j x, u j x ≤ 0)
    (k : Fin (M + 1)) {F : (Fin N → ℝ) → (R → ℝ^N) → ℝ}
    (hF : Measurable fun p : (Fin N → ℝ) × (R → ℝ^N) => F p.1 p.2) (hC : ∀ g σ, |F g σ| ≤ C) :
    Integrable (fun d : Dis[N, M + 1] => ∫ σ, F (d.1 k) σ
      ∂(Measure.pi fun _ : R => gibbs[κ, h, u, d])) law[N, M + 1] := by
  have hπ : Measurable fun p : Dis[N, M + 1] × (R → ℝ^N) => (p.1.1 k, p.2) :=
    ((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
  have hG : Measurable fun p : Dis[N, M + 1] × (R → ℝ^N) => F (p.1.1 k) p.2 := hF.comp hπ
  have hm : Measurable fun d : Dis[N, M + 1] => ∫ σ, F (d.1 k) σ
      ∂(Measure.pi fun _ : R => gibbs[κ, h, u, d]) :=
    measurable_integral_pi_tilted
      (E := fun (d : Dis[N, M + 1]) σ => -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)
      (measurable_shcherbinaTirozziHamiltonian (N := N) κ h hu).neg
      (G := fun d σ => F (d.1 k) σ) hG
  refine Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun d => ?_)
  have : IsProbabilityMeasure gibbs[κ, h, u, d] :=
    isProbabilityMeasure_shcherbinaTirozziGibbs hκ hu hu0 d.1 d.2
  exact (norm_integral_le_of_norm_le_const (C := C) (ae_of_all _ fun σ => hC _ _)).trans_eq
    (by rw [probReal_univ, mul_one])

/-- The sum of the errors in the next theorem. -/
private theorem mul_inv_add_add_le {K K' s x y : ℝ} (hK : 0 ≤ K) (hx : x ≤ K' / s)
    (hy : y ≤ K' / s) : K * (s⁻¹ + x + y) ≤ K * (1 + 2 * K') / s := by
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK
  rw [add_div, one_div, mul_div_assoc]
  linarith only [hx, hy]

/-- **Decoupling of one constraint.** For `N ≥ N₀`, averages over the disorder of replica averages
of functions of the field of the constraint `k` are those of the one-dimensional problem with the
potential `u k` and the field `√q z + √(ρ - q) ξ_r`, with `z` common to the replicas, up to
`K / √N`. Here `ρ` and `q` are the mean overlaps of the system. -/
theorem exists_abs_integral_replicas_row_sub_le (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) (R : Type*)
    [Fintype R] (M₀ M₁ M₂ : ℝ) :
    ∃ (K : ℝ) (N₀ : ℕ), 0 ≤ K ∧ 0 < N₀ ∧
      ∀ (N M : ℕ) (κ h : ℝ) (u : Fin (M + 1) → ℝ → ℝ) (k : Fin (M + 1)),
      N₀ ≤ N → κ₀ ≤ κ → |h| ≤ h₀ → M + 1 ≤ 10 * N → (∀ j, IsConstraintPotential D (u j)) →
      ∀ ψ : R → ℝ → ℝ, (∀ r, Differentiable ℝ (ψ r)) → (∀ r, Differentiable ℝ (deriv (ψ r))) →
      (∀ r x, |ψ r x| ≤ M₀) → (∀ r x, |deriv (ψ r) x| ≤ M₁) →
      (∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂) →
      ∀ ρ q : ℝ, ρ = selfOverlap[N, M + 1, κ, h, u] → q = overlap[N, M + 1, κ, h, u] →
      |(∫ d : Dis[N, M + 1], ∫ σ : R → ℝ^N, ∏ r, ψ r ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ r i)
          ∂(Measure.pi fun _ : R => gibbs[κ, h, u, d]) ∂law[N, M + 1]) -
        ∫ z, ∏ r, (∫ ξ, ψ r (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ) *
            Real.exp (u k (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ)) ∂(gaussianReal 0 1)) /
          ∫ ξ, Real.exp (u k (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ)) ∂(gaussianReal 0 1)
          ∂(gaussianReal 0 1)| ≤ K / Real.sqrt N := by
  obtain ⟨K, Q, N₁, hK, hQ, hN₁, hW⟩ := IsConstraintPotential.exists_weighted_overlap_error_le
    κ₀ h₀ D hκ₀ (t := ((Fintype.card R + 2 : ℕ) * D) ^ 2 / 2) (by positivity)
  obtain ⟨K', N₂, hK', hN₂, hshift⟩ := exists_abs_overlap_sub_removeRow_le κ₀ h₀ D hκ₀
  obtain ⟨C, hC, hdec⟩ := exists_abs_integral_pi_tilted_row_sub_le R D D D M₀ M₁ M₂
  refine ⟨C * Real.exp (((Fintype.card R + 2 : ℕ) * D) ^ 2 / 2 * Q) * (K * (1 + 2 * K')),
    max N₁ N₂, by positivity, hN₁.trans_le (le_max_left _ _),
    fun N M κ h u k hN hκ hh hM hu ψ hψ hψ' hM₀ hM₁ hM₂ ρ q hρ hq => ?_⟩
  obtain ⟨hNa, hNb⟩ : N₁ ≤ N ∧ N₂ ≤ N := by simpa only [max_le_iff] using hN
  have hκ0 := hκ₀.trans_le hκ
  have hum (j : Fin (M + 1)) := (hu j).measurable
  have hu0 (j : Fin (M + 1)) := (hu j).nonpos
  obtain ⟨-, -, -, he, hW'⟩ := hW N M κ h (fun j => u (k.succAbove j)) hNa hκ hh (by omega)
    (fun j => hu _) _ _ rfl rfl
  obtain ⟨W, hWi, hWle, hWd⟩ := hW' ρ q
  obtain ⟨hq0, hqρ, hρQ, -, -⟩ := hW N (M + 1) κ h u hNa hκ hh hM hu ρ q hρ hq
  obtain ⟨hs₁, hs₂⟩ := hshift N M κ h u k hNb hκ hh hM hu
  rw [← hρ, abs_sub_comm] at hs₁
  rw [← hq, abs_sub_comm] at hs₂
  have hF : Measurable fun p : (Fin N → ℝ) × (R → ℝ^N) =>
      ∏ r, ψ r ((Real.sqrt N)⁻¹ * ∑ i, p.1 i * p.2 r i) :=
    Finset.measurable_prod _ fun r _ => (hψ r).continuous.measurable.comp (by fun_prop)
  have hFi := integrable_integral_replicas_row (h := h) (C := ∏ _ : R, M₀) hκ0 hum hu0 k
    (F := fun g (σ : R → ℝ^N) => ∏ r, ψ r ((Real.sqrt N)⁻¹ * ∑ i, g i * σ r i)) hF fun g σ => by
      rw [Finset.abs_prod]
      gcongr with r
      exact hM₀ r _
  obtain ⟨hsp, hsp'⟩ := integral_integral_pi_shcherbinaTirozziGibbs_eq_removeRow hum k
    (F := fun g (σ : R → ℝ^N) => ∏ r, ψ r ((Real.sqrt N)⁻¹ * ∑ i, g i * σ r i)) hF hFi
  rw [hsp']
  refine (abs_integral_sub_le_of_abs_sub_le hsp.aestronglyMeasurable (hWi.const_mul
    (C * Real.exp (((Fintype.card R + 2 : ℕ) * D) ^ 2 / 2 * Q))) fun d => ?_).trans ?_
  · obtain ⟨B, c, hB, hconf, hlow⟩ := exists_confinement_shcherbinaTirozziHamiltonian κ h
      (u := fun j => u (k.succAbove j)) (fun j => (hu _).differentiable.continuous)
      (fun j => hu0 _) d
    have hN2 : (Real.sqrt N)⁻¹ ^ 2 = (N : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt N.cast_nonneg]
    have hx (x : ℝ^N) :=
      Real.exp_sq_mul_add_div_two ((Fintype.card R + 2 : ℕ) * D) ((N : ℝ)⁻¹ * ‖x‖ ^ 2) ρ
    have h1 := hdec (E₀ := fun σ =>
        -shcherbinaTirozziHamiltonian κ h (fun j => u (k.succAbove j)) d.1 d.2 σ) hκ0 hB
      (measurable_shcherbinaTirozziHamiltonian_apply κ h (fun j => hum _) d.1 d.2).neg
      hconf hlow (s := (Real.sqrt N)⁻¹) hq0 hqρ (hu k).differentiable (hu k).differentiable_deriv
      (hu0 k) (hu k).growth (hu k).abs_deriv_le (hu k).abs_deriv_deriv_le hψ hψ' hM₀ hM₁ hM₂
      (by simp only [hN2, hx]; exact (he d).const_mul _)
    simp only [hN2, hx, integral_const_mul] at h1
    exact h1.trans (mul_mul_mul_le_of_mul_le hC
      (add_nonneg (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _))
      (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hρQ (by positivity))) (hWd d))
  · rw [integral_const_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hWle.trans (mul_inv_add_add_le hK hs₁ hs₂)) (by positivity)

end SpinGlasses
