/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivBounds

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaNormalizedMarksEndpoint
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityMarked

/-!
# The Shcherbina--Tirozzi model: derivatives of the marked auxiliary average

Split a fixed part of the thermal variance off the auxiliary path. The smoothed marks give two
derivatives at interior times, the right derivative at zero and the limit of the interior
derivatives. At time zero the thermal Gaussians separate from the spins.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix NNReal Topology SpinGlasses.DisorderNotation

namespace SpinGlasses

universe u

/-- The right derivative of the marked auxiliary average at zero is the interior covariance
sum evaluated at zero. The interior derivatives tend to this value. -/
theorem hasDerivWithinAt_zero_shcherbinaTirozziAuxCavityMarked
    {R : Type u} [Fintype R] [DecidableEq R] {n : ℕ} {D : ℝ}
    {N M : ℕ} {κ h : ℝ} (hκ : 0 < κ) (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {u : ℝ → ℝ} (hu₀ : ∀ x, u x ≤ 0)
    (hud : ∀ j < n + 2, Differentiable ℝ (iteratedDeriv j u))
    (huD : ∀ j, 1 ≤ j → j ≤ n + 2 → ∀ x, |iteratedDeriv j u x| ≤ D)
    {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f)
    {C_f : ℝ} {m : ℕ} (hfb : ∀ σ, |f σ| ≤ C_f * ∏ i, (1 + ‖σ i‖) ^ m)
    (d : R → ℕ) (hd : ∀ i, d i ≤ n) {q ρ : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < ρ - q) :
    HasDerivWithinAt (shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u f d)
        ((1 / 2) * ∑ a : Option (Option R), ∑ b : Option (Option R), replicaPairCoeff R a b *
          shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u
            (fun σ => f (σ ∘ some ∘ some) *
              (cavOverlap[N, t, σ a, σ b] - if a = b then ρ else q))
            (fun i => Option.elim' 0 (Option.elim' 0 d) i +
              (if i = a then 1 else 0) + (if i = b then 1 else 0)) 0) (Ici 0) 0 ∧
      Tendsto (deriv (shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u f d)) (𝓝[>] 0)
        (𝓝 ((1 / 2) * ∑ a : Option (Option R), ∑ b : Option (Option R), replicaPairCoeff R a b *
          shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u
            (fun σ => f (σ ∘ some ∘ some) *
              (cavOverlap[N, t, σ a, σ b] - if a = b then ρ else q))
            (fun i => Option.elim' 0 (Option.elim' 0 d) i +
              (if i = a then 1 else 0) + (if i = b then 1 else 0)) 0)) := by
  have hu : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hud 0 (by omega)
  have hDu (x : ℝ) : |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using huD 1 le_rfl (by omega) x
  obtain ⟨A, hA, hA₁⟩ : ∃ A : ℝ, 0 < A ∧ A < 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨W, X, Y, B, -, ⟨hB, hW, hWd, hQb⟩, ⟨hOrth, hScaled, hXm, hXb⟩, hsplit⟩ :=
    exists_shcherbinaTirozziAuxCavity_split_path n D (M := M) (h := h) hκ r hrr ht₀ ht₁ hu₀
      hud huD hq hδ hA hA₁
  have hEndpoint :=
    hasDerivWithinAt_zero_integral_integral_pi_tilted_prod_gaussianReal_sqrt_iteratedDeriv_div
      (volume : Measure (ℝ^(N + 1))) cavLaw[N, M, r] hκ (fun _ => by positivity)
      (integrable_cavity_confinement_pow κ h r hrr (fun _ => u) ((abs_nonneg _).trans (hDu 0)))
      (measurable_cavity_exponent (fun _ => hu.continuous.measurable) t)
      (fun d σ => neg_shcherbinaTirozziCavityHamiltonian_le κ h d.1 hrr ht₀ ht₁ (fun _ => hu₀) d.2.1
        d.2.2 σ)
      (fun d _ hσ => le_neg_shcherbinaTirozziCavityHamiltonian_of_norm_le_one κ h d.1 hrr ht₀ ht₁
        (fun _ => hu) (fun _ => hDu) d.2.1 d.2.2 hσ)
      X Y hXm hXb hOrth (Real.sqrt (A * (ρ - q)))
      (W := W) (fun x => (hW x).1) (fun x => (hW x).2) (fun j hj => hWd j (by omega)) hB
      (fun j hj => hQb j (by omega)) d hd hf hfb ((hWd (n + 2) (by omega)).continuous)
  refine hasDerivWithinAt_zero_and_tendsto_deriv_of_eq_comp_mul_left hA
    (hsplit hf hfb d fun i => (hd i).trans (by omega)) ?_ hEndpoint.1 hEndpoint.2
  rw [smul_eq_mul, mul_left_comm, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_left_comm, ← shcherbinaTirozziAuxCavityMarked_const_mul]
  refine congrArg _ (Eq.trans (congrArg (shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u · _
    0) (funext fun σ => ?_)) ((hsplit (measurable_comp_mul_dotProduct_sub hXm hf
      (fun i => some (some i)) a b _) (abs_comp_mul_dotProduct_sub_le (Y := Y) hXb hfb
        ((Option.some_injective (Option R)).comp (Option.some_injective R))
        (s := if a = b then Real.sqrt (A * (ρ - q)) ^ 2 else 0)
        (B := Real.sqrt (A * (ρ - q)) ^ 2) (by split <;> simp) a b) _
      (elim'_add_ite_add_ite_le hd a b) 0 ⟨le_rfl, hA.le⟩).trans (by rw [mul_zero]; rfl)))
  exact (mul_left_comm _ _ _).trans (congrArg _ (hScaled (σ a) (σ b) (a = b)).symm)

/-- At an interior auxiliary time with positive thermal variance, both derivatives
of the marked average exist. The smoothed path supplies the two derivatives even
when the original potential has derivatives only through order `n+2`. -/
theorem hasDerivAt_deriv_shcherbinaTirozziAuxCavityMarked
    {R : Type u} [Fintype R] {n : ℕ} {D : ℝ}
    {N M : ℕ} {κ h : ℝ} (hκ : 0 < κ) (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {u : ℝ → ℝ} (hu₀ : ∀ x, u x ≤ 0)
    (hud : ∀ j < n + 2, Differentiable ℝ (iteratedDeriv j u))
    (huD : ∀ j, 1 ≤ j → j ≤ n + 2 → ∀ x, |iteratedDeriv j u x| ≤ D)
    {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f)
    {C_f : ℝ} {m : ℕ} (hfb : ∀ σ, |f σ| ≤ C_f * ∏ i, (1 + ‖σ i‖) ^ m)
    (d : R → ℕ) (hd : ∀ i, d i ≤ n) {q ρ : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < ρ - q) {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u f d) v₀ ∧
      DifferentiableAt ℝ
        (deriv (shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u f d)) v₀ := by
  classical
  have hu : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hud 0 (by omega)
  have hDu (x : ℝ) : |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using huD 1 le_rfl (by omega) x
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hDu 0)
  let A := (1 + v₀) / 2
  have hA : 0 < A := by dsimp only [A]; linarith [hv₀.1]
  have hAv : v₀ < A := by dsimp only [A]; linarith [hv₀.2]
  have hA₁ : A < 1 := by dsimp only [A]; linarith [hv₀.2]
  have hw₀ : A⁻¹ * v₀ ∈ Ioo (0 : ℝ) 1 := by
    rw [← div_eq_inv_mul]
    exact ⟨div_pos hv₀.1 hA, (div_lt_one hA).2 hAv⟩
  obtain ⟨W, X, Y, B, -, ⟨hB, hW, hWd, hQb⟩, ⟨hOrth, -, hXm, hXb⟩, hsplit⟩ :=
    exists_shcherbinaTirozziAuxCavity_split_path n D (M := M) (h := h) hκ r hrr ht₀ ht₁ hu₀
      hud huD hq hδ hA hA₁
  have hlocal := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hv₀.1 hAv) fun v hv =>
    hsplit hf hfb d (fun i => (hd i).trans (by omega)) v (Ioo_subset_Icc_self hv)
  have hFirst :=
    hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt_iteratedDeriv_div_sum
      (volume : Measure (ℝ^(N + 1))) cavLaw[N, M, r] hκ (fun _ => by positivity)
      (integrable_cavity_confinement_pow κ h r hrr (fun _ => u) hD₀)
      (measurable_cavity_exponent (fun _ => hu.continuous.measurable) t)
      (fun d σ => neg_shcherbinaTirozziCavityHamiltonian_le κ h d.1 hrr ht₀ ht₁ (fun _ => hu₀) d.2.1
        d.2.2 σ)
      (fun d _ hσ => le_neg_shcherbinaTirozziCavityHamiltonian_of_norm_le_one κ h d.1 hrr ht₀ ht₁
        (fun _ => hu) (fun _ => hDu) d.2.1 d.2.2 hσ)
      _ _ hXm hXb hOrth (Real.sqrt (A * (ρ - q))) (fun x => (hW x).1) (fun x => (hW x).2)
      (fun j hj => hWd j (by omega)) hB (fun j hj => hQb j (by omega)) d hd hf hfb hw₀
  have hSecond :=
    hasDerivAt_deriv_integral_integral_pi_tilted_prod_gaussianReal_sqrt_iteratedDeriv_div
      (volume : Measure (ℝ^(N + 1))) cavLaw[N, M, r] hκ (fun _ => by positivity)
      (integrable_cavity_confinement_pow κ h r hrr (fun _ => u) hD₀)
      (measurable_cavity_exponent (fun _ => hu.continuous.measurable) t)
      (fun d σ => neg_shcherbinaTirozziCavityHamiltonian_le κ h d.1 hrr ht₀ ht₁ (fun _ => hu₀) d.2.1
        d.2.2 σ)
      (fun d _ hσ => le_neg_shcherbinaTirozziCavityHamiltonian_of_norm_le_one κ h d.1 hrr ht₀ ht₁
        (fun _ => hu) (fun _ => hDu) d.2.1 d.2.2 hσ)
      _ _ hXm hXb hOrth (Real.sqrt (A * (ρ - q))) (fun x => (hW x).1) (fun x => (hW x).2)
      hWd hB hQb d hd hf hfb hw₀
  exact differentiableAt_and_differentiableAt_deriv_of_eventuallyEq_comp_mul_left hlocal
    hFirst.differentiableAt hSecond.differentiableAt

end SpinGlasses
