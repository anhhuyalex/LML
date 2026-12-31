/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.ExpIteratedDeriv
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivDiv
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.SmoothingDerivatives

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityGibbs

/-!
# The Shcherbina--Tirozzi model: marked averages along the auxiliary cavity path

The average `ν_{t,v}` of Talagrand, *Spin Glasses*, Vol. I, Eq. (3.91), with an observable of the
spins and a derivative `(e^u)^(k) / e^u` of the new constraint read on each replica. These are the
observables `f B_v` of Lemma 3.2.8 and of the second order estimate in Theorem 3.2.14.

## Main declarations

* `SpinGlasses.shcherbinaTirozziAuxCavityMarked`: the marked average.
* `SpinGlasses.exists_shcherbinaTirozziAuxCavity_split_path`: near any `v < A` the marked average
  is a marked average of the Gaussian smoothed weight on a path with a fixed thermal variance.
* `SpinGlasses.continuousOn_shcherbinaTirozziAuxCavityMarked`: continuity in `v` on `[0, 1]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal SpinGlasses.DisorderNotation

namespace SpinGlasses

universe u

/-- **The marked auxiliary cavity average** (Eq. (3.91)) for the system with `M + 1` constraints
and `N + 1` spins: the quenched replica average of `g` times the product over the replicas of
`(e^u)^(e i) / e^u` evaluated at the interpolated field of the new constraint. -/
noncomputable def shcherbinaTirozziAuxCavityMarked (N M : ℕ) (κ h : ℝ) (r : ℝ≥0)
    (rBar t q ρ : ℝ) (u : ℝ → ℝ) {L : Type u} [Fintype L] (g : (L → ℝ^(N + 1)) → ℝ)
    (e : L → ℕ) (v : ℝ) : ℝ :=
  ∫ w, ∫ σ : L → ℝ^(N + 1) × ℝ, g (fun i => (σ i).1) *
      ∏ i, iteratedDeriv (e i) (fun x => Real.exp (u x))
          (shcherbinaTirozziAuxField t v q ρ w (σ i)) /
        Real.exp (u (shcherbinaTirozziAuxField t v q ρ w (σ i)))
    ∂(Measure.pi fun _ : L => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w) ∂auxLaw[N, M, r]

/-- A constant factor of the spin observable comes out of the marked average. -/
theorem shcherbinaTirozziAuxCavityMarked_const_mul (N M : ℕ) (κ h : ℝ) (r : ℝ≥0)
    (rBar t q ρ : ℝ) (u : ℝ → ℝ) {L : Type u} [Fintype L] (g : (L → ℝ^(N + 1)) → ℝ)
    (e : L → ℕ) (v k : ℝ) :
    shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u (fun σ => k * g σ) e v =
      k * shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g e v := by
  simp only [shcherbinaTirozziAuxCavityMarked, mul_assoc, integral_const_mul]

/-- With all orders zero the marks are one: the marked average is the plain average along the
auxiliary path. -/
theorem shcherbinaTirozziAuxCavityMarked_zero_order (N M : ℕ) (κ h : ℝ) (r : ℝ≥0)
    (rBar t q ρ : ℝ) (u : ℝ → ℝ) {L : Type u} [Fintype L] (g : (L → ℝ^(N + 1)) → ℝ) (v : ℝ) :
    shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g (fun _ => 0) v =
      ∫ w, ∫ σ : L → ℝ^(N + 1) × ℝ, g (fun i => (σ i).1)
        ∂(Measure.pi fun _ : L => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
        ∂auxLaw[N, M, r] := by
  simp only [shcherbinaTirozziAuxCavityMarked, iteratedDeriv_zero, div_self (Real.exp_pos _).ne',
    Finset.prod_const_one, mul_one]

/-- **The split auxiliary path.** Fix `0 < A < 1` and smooth the Boltzmann weight at variance
`(1 - A) (ρ - q)`. The smoothed weight `W` is positive, at most one, and has `n + 4` controlled
derivatives. With two static Gaussian coordinates, the path coefficients are orthogonal, their
covariance differences are `A` times the original ones, and for `v ∈ [0, A]` the original marked
average equals the marked average of `W` at time `A⁻¹ v`. The field coefficients are `X`, `Y`. -/
theorem exists_shcherbinaTirozziAuxCavity_split_path
    (n : ℕ) (D : ℝ) {N M : ℕ} {κ h : ℝ} (hκ : 0 < κ) (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {u : ℝ → ℝ} (hu₀ : ∀ x, u x ≤ 0)
    (hud : ∀ j < n + 2, Differentiable ℝ (iteratedDeriv j u))
    (huD : ∀ j, 1 ≤ j → j ≤ n + 2 → ∀ x, |iteratedDeriv j u x| ≤ D)
    {q ρ A : ℝ} (hq : 0 ≤ q) (hδ : 0 < ρ - q) (hA : 0 < A) (hA₁ : A < 1) :
    ∃ (W : ℝ → ℝ) (X : ℝ^(N + 1) → (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 → ℝ)
      (Y : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 → ℝ) (B : ℝ),
      W = (fun x => ∫ z, Real.exp (u (x + Real.sqrt ((1 - A) * (ρ - q)) * z)) ∂(gaussianReal 0 1)) ∧
      (1 ≤ B ∧ (∀ x, 0 < W x ∧ W x ≤ 1) ∧
        (∀ j < n + 2 + 2, Differentiable ℝ (iteratedDeriv j W)) ∧
        ∀ j ≤ n + 2 + 2, ∀ x, |iteratedDeriv j W x / W x| ≤ B) ∧
      ((∀ x, X x ⬝ᵥ Y = 0) ∧
        (∀ x y (p : Prop) [Decidable p],
          X x ⬝ᵥ X y - (Y ⬝ᵥ Y + if p then Real.sqrt (A * (ρ - q)) ^ 2 else 0) =
            A * (cavOverlap[N, t, x, y] - if p then ρ else q)) ∧
        (∀ k, Measurable fun x => X x k) ∧
        ∀ k x, |X x k| ≤ (1 + Real.sqrt q) * (1 + ‖x‖) ^ 1) ∧
      ∀ {L : Type u} [Fintype L] {g : (L → ℝ^(N + 1)) → ℝ}, Measurable g →
        ∀ {C_g : ℝ} {m_g : ℕ}, (∀ σ, |g σ| ≤ C_g * ∏ i, (1 + ‖σ i‖) ^ m_g) →
        ∀ e : L → ℕ, (∀ i, e i ≤ n + 2) → ∀ v ∈ Icc (0 : ℝ) A,
          shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g e v =
            ∫ d, ∫ w, ∫ σ : L → ℝ^(N + 1) × ℝ, g (fun i => (σ i).1) *
                ∏ i, iteratedDeriv (e i) W (Real.sqrt (A⁻¹ * v) * (X (σ i).1 ⬝ᵥ w) +
                    Real.sqrt (1 - A⁻¹ * v) * (Y ⬝ᵥ w + Real.sqrt (A * (ρ - q)) * (σ i).2)) /
                  W (Real.sqrt (A⁻¹ * v) * (X (σ i).1 ⬝ᵥ w) +
                    Real.sqrt (1 - A⁻¹ * v) * (Y ⬝ᵥ w + Real.sqrt (A * (ρ - q)) * (σ i).2))
              ∂(Measure.pi fun _ : L =>
                ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted fun p =>
                  -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2
                      p.1 +
                    Real.log (W (Real.sqrt (A⁻¹ * v) * (X p.1 ⬝ᵥ w) +
                      Real.sqrt (1 - A⁻¹ * v) * (Y ⬝ᵥ w + Real.sqrt (A * (ρ - q)) * p.2))))
              ∂(Measure.pi fun _ : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 => gaussianReal 0 1)
              ∂cavLaw[N, M, r] := by
  have hu : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hud 0 (by omega)
  have hDu (x : ℝ) : |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using huD 1 le_rfl (by omega) x
  have hqρ : q ≤ ρ := sub_nonneg.mp hδ.le
  obtain ⟨B, hB, hReg⟩ := exists_differentiable_iteratedDeriv_and_abs_div_le_gaussian_smoothing
    (n + 2) (by omega) D (Real.sqrt_pos.2 (mul_pos (sub_pos.2 hA₁) hδ)).ne'
  obtain ⟨hW, hWd, hQb⟩ := hReg u hu₀ hud huD
  refine ⟨_, _, _, B, rfl, ⟨hB, fun x => ⟨(hW x).1, (hW x).2.trans_eq Real.exp_zero⟩, hWd, hQb⟩,
    auxCavity_split_field_coefficients N ht₀ ht₁ hq hqρ hA.le hA₁.le rfl rfl, ?_⟩
  intro L _ g hg C_g m_g hgb e he v hv
  have hw : A⁻¹ * v ∈ Icc (0 : ℝ) 1 := by
    rw [← div_eq_inv_mul]
    exact ⟨div_nonneg hv.1 hA.le, (div_le_one hA).2 hv.2⟩
  have hUm : Measurable fun y => Real.exp (u y) := hu.continuous.measurable.exp
  obtain ⟨K, -, hK⟩ := exists_abs_iteratedDeriv_exp_comp_le_of_forall_abs_le (n + 2) D
  have h := integral_shcherbinaTirozziAuxCavity_eq_split (M := M) (h := h) hκ r hrr ht₀ ht₁ hu hu₀
    hDu hg hgb (g := fun i y => iteratedDeriv (e i) (fun x => Real.exp (u x)) y / Real.exp (u y))
    (fun i => (hUm.iteratedDeriv (e i)).div hUm) (B := K) (fun i y => by
      rw [abs_div, Real.abs_exp]
      exact (div_le_iff₀ (Real.exp_pos (u y))).2 ((hK u hud huD).2 (e i) (he i) y))
    hqρ hA.le hA₁ hw rfl rfl rfl rfl
  simp only [mul_inv_cancel_left₀ hA.ne',
    integral_iteratedDeriv_exp_div_mul_exp (μ := gaussianReal 0 1) hu₀ hud huD (he _)] at h
  exact h

/-- The marked auxiliary average is continuous on `[0, 1]` when the potential has one more
bounded derivative than the largest order of the marks. -/
theorem continuousOn_shcherbinaTirozziAuxCavityMarked
    {L : Type u} [Fintype L] {n : ℕ} {D : ℝ} {N M : ℕ} {κ h : ℝ} (hκ : 0 < κ) (r : ℝ≥0)
    {rBar : ℝ} (hrr : rBar ≤ r) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (q ρ : ℝ)
    {u : ℝ → ℝ} (hu₀ : ∀ x, u x ≤ 0)
    (hud : ∀ j < n + 1, Differentiable ℝ (iteratedDeriv j u))
    (huD : ∀ j, 1 ≤ j → j ≤ n + 1 → ∀ x, |iteratedDeriv j u x| ≤ D)
    {g : (L → ℝ^(N + 1)) → ℝ} (hg : Measurable g) {C_g : ℝ} {m : ℕ}
    (hgb : ∀ σ, |g σ| ≤ C_g * ∏ i, (1 + ‖σ i‖) ^ m) (e : L → ℕ) (he : ∀ i, e i ≤ n) :
    ContinuousOn (shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g e) (Icc 0 1) := by
  have hu : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hud 0 (by omega)
  have hDu (x : ℝ) : |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using huD 1 le_rfl (by omega) x
  obtain ⟨C_U, -, hexp⟩ := exists_abs_iteratedDeriv_exp_comp_le_of_forall_abs_le (n + 1) D
  obtain ⟨hUd, hUb⟩ := hexp u hud huD
  let U (x : ℝ) := Real.exp (u x)
  have hUc (j : ℕ) (hj : j < n + 1) : Continuous (iteratedDeriv j U) := (hUd j hj).continuous
  have hU : Continuous U := by simpa only [iteratedDeriv_zero] using hUc 0 (by omega)
  have hψc (i : L) : Continuous fun y => iteratedDeriv (e i) U y / U y :=
    (hUc (e i) (Nat.lt_succ_of_le (he i))).div hU fun y => (Real.exp_pos (u y)).ne'
  have hψb (i : L) (y : ℝ) : |iteratedDeriv (e i) U y / U y| ≤ C_U := by
    have hpos : 0 < U y := Real.exp_pos (u y)
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact hUb (e i) ((he i).trans (Nat.le_succ n)) y
  exact continuousOn_integral_shcherbinaTirozziAuxCavity (N := N) (M := M) (h := h) hκ r hrr ht₀
    ht₁ q ρ hu hu₀ hDu hψc hψb hg hgb

end SpinGlasses
