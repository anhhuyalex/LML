/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.ExpIteratedDeriv
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.SmoothingDerivatives

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityDerivative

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
open scoped Matrix NNReal

namespace SpinGlasses

local notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

universe u

/-- **The marked auxiliary cavity average** (Eq. (3.91)) for the system with `M + 1` constraints
and `N + 1` spins: the quenched replica average of `g` times the product over the replicas of
`(e^u)^(e i) / e^u` evaluated at the interpolated field of the new constraint. -/
noncomputable def shcherbinaTirozziAuxCavityMarked (N M : ℕ) (κ h : ℝ) (r : ℝ≥0)
    (rBar t q ρ : ℝ) (u : ℝ → ℝ) {L : Type u} [Fintype L] (g : (L → ℝ^(N + 1)) → ℝ)
    (e : L → ℕ) (v : ℝ) : ℝ :=
  let P := (gaussianReal 0 r).prod
    ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))
  let γ := gaussianReal 0 1
  let ν := (volume : Measure (ℝ^(N + 1))).prod γ
  let E₀ (ω₀ : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) (x : ℝ^(N + 1)) :=
    -shcherbinaTirozziCavityHamiltonian κ h r rBar t ω₀.1 (fun _ => u) ω₀.2.1 ω₀.2.2 x
  let S (ω : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) :=
    Real.sqrt v * ((Real.sqrt (N + 1))⁻¹ *
      ((∑ i : Fin N, ω (Sum.inl i.castSucc) * p.1 i.castSucc) +
        Real.sqrt t * (ω (Sum.inl (Fin.last N)) * p.1 (Fin.last N)))) +
      Real.sqrt (1 - v) * (Real.sqrt q * ω (Sum.inr ()) + Real.sqrt (ρ - q) * p.2)
  let U (x : ℝ) := Real.exp (u x)
  ∫ ω₀, ∫ w, ∫ σ : L → ℝ^(N + 1) × ℝ, g (fun i => (σ i).1) *
      ∏ i, iteratedDeriv (e i) U (S w (σ i)) / U (S w (σ i))
    ∂(Measure.pi fun _ : L => ν.tilted fun p => E₀ ω₀ p.1 + u (S w p))
    ∂(Measure.pi fun _ : Fin (N + 1) ⊕ Unit => γ) ∂P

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
    let P := (gaussianReal 0 r).prod
      ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))
    let γ := gaussianReal 0 1
    let ν := (volume : Measure (ℝ^(N + 1))).prod γ
    let E₀ (ω₀ : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) (x : ℝ^(N + 1)) :=
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t ω₀.1 (fun _ => u) ω₀.2.1 ω₀.2.2 x
    let S (ω : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) :=
      Real.sqrt v * ((Real.sqrt (N + 1))⁻¹ *
        ((∑ i : Fin N, ω (Sum.inl i.castSucc) * p.1 i.castSucc) +
          Real.sqrt t * (ω (Sum.inl (Fin.last N)) * p.1 (Fin.last N)))) +
        Real.sqrt (1 - v) * (Real.sqrt q * ω (Sum.inr ()) + Real.sqrt (ρ - q) * p.2)
    shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g (fun _ => 0) v =
      ∫ ω₀, ∫ w, ∫ σ : L → ℝ^(N + 1) × ℝ, g (fun i => (σ i).1)
        ∂(Measure.pi fun _ : L => ν.tilted fun p => E₀ ω₀ p.1 + u (S w p))
        ∂(Measure.pi fun _ : Fin (N + 1) ⊕ Unit => γ) ∂P := by
  intro P γ ν E₀ S
  have h (x : ℝ) : Real.exp (u x) / Real.exp (u x) = 1 := div_self (Real.exp_pos _).ne'
  simp only [shcherbinaTirozziAuxCavityMarked, iteratedDeriv_zero, h, Finset.prod_const_one,
    mul_one]
  rfl

/-- **The split auxiliary path.** Fix `0 < A < 1` and smooth the Boltzmann weight at variance
`(1 - A) (ρ - q)`. The smoothed weight `W` is positive, at most one, and has `n + 4` controlled
derivatives. With two static Gaussian coordinates, the path coefficients are orthogonal, their
covariance differences are `A` times the original ones, and for `v ∈ [0, A]` the original marked
average equals the marked average of `W` at time `A⁻¹ v`. -/
theorem exists_shcherbinaTirozziAuxCavity_split_path
    (n : ℕ) (D : ℝ) {N M : ℕ} {κ h : ℝ} (hκ : 0 < κ) (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {u : ℝ → ℝ} (hu₀ : ∀ x, u x ≤ 0)
    (hud : ∀ j < n + 2, Differentiable ℝ (iteratedDeriv j u))
    (huD : ∀ j, 1 ≤ j → j ≤ n + 2 → ∀ x, |iteratedDeriv j u x| ≤ D)
    {q ρ A : ℝ} (hq : 0 ≤ q) (hδ : 0 < ρ - q) (hA : 0 < A) (hA₁ : A < 1) :
    let P := (gaussianReal 0 r).prod
      ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))
    let γ := gaussianReal 0 1
    let ν := (volume : Measure (ℝ^(N + 1))).prod γ
    let E₀ (ω₀ : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) (x : ℝ^(N + 1)) :=
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t ω₀.1 (fun _ => u) ω₀.2.1 ω₀.2.2 x
    let b := Real.sqrt ((1 - A) * (ρ - q))
    let W (x : ℝ) := ∫ z, Real.exp (u (x + b * z)) ∂γ
    let s := Real.sqrt (1 - A) * Real.sqrt q
    let X (x : ℝ^(N + 1)) (i : Fin (N + 1)) :=
      (Real.sqrt (N + 1))⁻¹ * ((if i = Fin.last N then Real.sqrt t else 1) * x i)
    let X' (x : ℝ^(N + 1)) : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 → ℝ :=
      Sum.elim (Real.sqrt A • Sum.elim (X x) (0 : Unit → ℝ)) ![s, 0]
    let Y' : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 → ℝ :=
      Sum.elim (Real.sqrt A • Sum.elim (0 : Fin (N + 1) → ℝ) (fun _ => Real.sqrt q)) ![0, s]
    let S' (v : ℝ) (ω : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 → ℝ) (p : ℝ^(N + 1) × ℝ) :=
      Real.sqrt v * (X' p.1 ⬝ᵥ ω) +
        Real.sqrt (1 - v) * (Y' ⬝ᵥ ω + Real.sqrt (A * (ρ - q)) * p.2)
    let J {L : Type u} [Fintype L] (g : (L → ℝ^(N + 1)) → ℝ) (e : L → ℕ) (v : ℝ) : ℝ :=
      ∫ ω₀, ∫ w, ∫ σ : L → ℝ^(N + 1) × ℝ, g (fun i => (σ i).1) *
          ∏ i, iteratedDeriv (e i) W (S' v w (σ i)) / W (S' v w (σ i))
        ∂(Measure.pi fun _ : L => ν.tilted fun p => E₀ ω₀ p.1 + Real.log (W (S' v w p)))
        ∂(Measure.pi fun _ : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 => γ) ∂P
    (∃ B : ℝ, 1 ≤ B ∧ (∀ x, 0 < W x ∧ W x ≤ 1) ∧
        (∀ j < n + 2 + 2, Differentiable ℝ (iteratedDeriv j W)) ∧
        ∀ j ≤ n + 2 + 2, ∀ x, |iteratedDeriv j W x / W x| ≤ B) ∧
      ((∀ x, X' x ⬝ᵥ Y' = 0) ∧
        (∀ x y (p : Prop) [Decidable p],
          X' x ⬝ᵥ X' y - (Y' ⬝ᵥ Y' + if p then Real.sqrt (A * (ρ - q)) ^ 2 else 0) =
            A * (((N : ℝ) + 1)⁻¹ * ((∑ i : Fin N, x i.castSucc * y i.castSucc) +
              t * (x (Fin.last N) * y (Fin.last N))) - if p then ρ else q)) ∧
        (∀ k, Measurable fun x => X' x k) ∧
        ∀ k x, |X' x k| ≤ (1 + Real.sqrt q) * (1 + ‖x‖) ^ 1) ∧
      ∀ {L : Type u} [Fintype L] {g : (L → ℝ^(N + 1)) → ℝ}, Measurable g →
        ∀ {C_g : ℝ} {m_g : ℕ}, (∀ σ, |g σ| ≤ C_g * ∏ i, (1 + ‖σ i‖) ^ m_g) →
        ∀ e : L → ℕ, (∀ i, e i ≤ n + 2) → ∀ v ∈ Icc (0 : ℝ) A,
          shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g e v =
            J g e (A⁻¹ * v) := by
  intro P γ ν E₀ b W s X X' Y' S' J
  have hu : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hud 0 (by omega)
  have hqρ : q ≤ ρ := sub_nonneg.mp hδ.le
  have hb : 0 < b := Real.sqrt_pos.2 (mul_pos (sub_pos.2 hA₁) hδ)
  obtain ⟨B, hB, hReg⟩ :=
    exists_differentiable_iteratedDeriv_and_abs_div_le_gaussian_smoothing
      (n + 2) (by omega) D hb.ne'
  obtain ⟨hW, hWd, hQb⟩ := hReg u hu₀ hud huD
  refine ⟨⟨B, hB, fun x => ⟨(hW x).1, (hW x).2.trans_eq Real.exp_zero⟩, hWd, hQb⟩,
    auxCavity_split_field_coefficients N ht₀ ht₁ hq hqρ hA.le hA₁.le, ?_⟩
  intro L _ g hg C_g m_g hgb e he v hv
  have hw : A⁻¹ * v ∈ Icc (0 : ℝ) 1 := by
    rw [← div_eq_inv_mul]
    exact ⟨div_nonneg hv.1 hA.le, (div_le_one hA).2 hv.2⟩
  have h := integral_integral_pi_shcherbinaTirozziAuxCavity_iteratedDeriv_exp_div_eq_split
    (M := M) (h := h) hκ r hrr ht₀ ht₁ hu.continuous.measurable hu₀ hg hgb hud huD e he
    hqρ hA.le hA₁ hw.1 hw.2
  simp only [mul_inv_cancel_left₀ hA.ne'] at h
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
  exact continuousOn_shcherbinaTirozziAuxCavity (N := N) (M := M) (h := h) hκ r hrr ht₀ ht₁ q ρ
    hu hu₀ hDu (fun i y => iteratedDeriv (e i) U y / U y) hψc hψb hg hgb

end SpinGlasses
