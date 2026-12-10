/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FreshReplicas
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathDecoupling
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityInterpolationBound
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityTriples
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointRS

/-!
# Section 5.5, second part: notations and bridges

Talagrand, *Spin Glasses* Vol. I, Section 5.5, preparation for Proposition 5.5.2, Corollary 5.5.3
and the uniqueness part of Theorem 5.5.4.

* `rStar[q, γ]`, `gObs[N, s, q]`, `GibbsOverlapVar[N, M, u, q]`: scoped notations (explicit
  arguments) for `r*` of (5.67), the observable `(ε₁ε₂ - q)(R⁻₁₂ - q)` of (5.84), and the overlap
  variance of the original Gibbs measure;
* `sqrt_integral_deleted_le`: Lemma 5.3.3 in square-root form;
* `integral_cavity_zero_eq_nu`, `integral_cavity_pairTripleWeight_zero_eq`: (5.34) at `s = 0`;
* `rStar_nonneg`, `rStar_le`: `0 ≤ r* ≤ (αD)²`;
* `sqrt_le_exp_eight_mul`, `abs_le_abs_sub_add`: small real-arithmetic steps.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

namespace FieldEnergyNotation

/-- The number `r*` of (5.67) for the fixed point `γ` at the overlap `q`:
`E_z (E_ξ γ'(θ) e^{γ(θ)} / E_ξ e^{γ(θ)})²`, `θ = √q z + √(1-q) ξ`. -/
scoped notation "rStar[" q ", " γ "]" =>
  ∫ z, (∫ ξ, deriv γ (√q * z + √(1 - q) * ξ)
    ∂(Measure.tilted (gaussianReal 0 1) fun ξ => γ (√q * z + √(1 - q) * ξ))) ^ 2
    ∂(gaussianReal 0 1)

/-- The observable `g = (ε₁ε₂ - q)(R⁻₁₂ - q)` of (5.84), `R⁻₁₂` the overlap of the first `N` spins
divided by `N + 1`. -/
scoped notation "gObs[" N ", " s ", " q "]" =>
  (((((s 0).2 : ℤ) : ℝ) * (((s 1).2 : ℤ) : ℝ)) - q) *
    ((∑ i : Fin N, (((s 0).1 i : ℤ) : ℝ) * (((s 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q)

/-- The overlap variance `ν((R₁₂ - q)²)` for the original Gibbs measure `ν` of the V-statistics
model (5.1)–(5.3) on `(Fin (N+1) → ℤˣ)`: two replicas, count measure tilted by the energy
`(1/(N+1)) ∑_{k₁<k₂} u(g_{k₁}·σ/√(N+1), g_{k₂}·σ/√(N+1))`, averaged over the Gaussian matrix `g`. -/
scoped notation "GibbsOverlapVar[" N ", " M ", " u ", " q "]" =>
  ∫ g : Fin M → Fin (N + 1) → ℝ,
    ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
      ((∑ i, (((σ 0 i : ℤˣ) : ℤ) : ℝ) * (((σ 1 i : ℤˣ) : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) ^ 2
    ∂(Measure.pi fun _ : Fin 2 =>
      Measure.tilted (Measure.count : Measure (Fin (N + 1) → ℤˣ))
        fun τ : Fin (N + 1) → ℤˣ =>
          1 / ((N : ℝ) + 1) * ∑ p : Fin M × Fin M with (Prod.fst p) < (Prod.snd p),
            u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g (Prod.fst p) i * ((τ i : ℤ) : ℝ))
              ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g (Prod.snd p) i * ((τ i : ℤ) : ℝ)))
    ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)

end FieldEnergyNotation

/-- **Lemma 5.3.3 (5.38), second part, in square-root form.** The expected second moment of a
spin observable in the deleted system `K` is at most `exp(2 n |c| |Kᶜ| M D)` times its average
in the full system `ν_t`; taking square roots halves the exponent. -/
theorem sqrt_integral_deleted_le {R : Type*} [Fintype R] {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) (c : ℝ) {N M : ℕ} (K : Finset (Fin M)) (t : ℝ) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold]
    (h : (R → PerceptronSpin N) → ℝ) (h0 : ∀ σ, 0 ≤ h σ) :
    √(𝔼ᴿ⟨h (fun r => (σ r).1)⟩[ω, σ; R, VK[c, u, K], t, smartPathDisorder Pold v]) ≤
      Real.exp (Fintype.card R * (|c| * ((Finset.univ \ K).card : ℝ) * M * D)) *
        √(𝔼ᴿ⟨h (fun r => (σ r).1)⟩[ω, σ; R, pairFieldEnergy c u, t,
          smartPathDisorder Pold v]) := by
  have h1 := integral_integral_pi_tilted_deleted_pairFieldEnergy_le_exp_mul hu c K t v
    (R := R) (Pold := Pold) h h0
  dsimp only at h1
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_mul (Real.exp_pos _).le] at h2
  have h3 : √(Real.exp (2 * Fintype.card R * (|c| * ((Finset.univ \ K).card : ℝ) * M * D))) =
      Real.exp (Fintype.card R * (|c| * ((Finset.univ \ K).card : ℝ) * M * D)) := by
    rw [← Real.exp_half]; congr 1; ring
  rw [h3] at h2
  exact h2

/-- **(5.34) for spin observables.** At the angle `s = 0` (the book's `v = 1`) the cavity average
of a spin observable is its smart-path average `ν_t`. -/
theorem integral_cavity_zero_eq_nu {ι : Type*} [Fintype ι] {N M : ℕ} (V : (Fin M → ℝ) → ℝ)
    (J : Finset (Fin M)) (t q : ℝ) {P : Measure (SmartPathDisorder N M)} [IsProbabilityMeasure P]
    (g : (ι → PerceptronSpin N) → ℝ) :
    𝔼ν⟨g (fun r => (σ r).1.1)⟩[p, σ; ι, V, J, t, q, 0,
        P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      𝔼ᴿ⟨g (fun r => (σ r).1)⟩[ω, σ; ι, V, t, P] :=
  integral_integral_pi_tilted_cavityFieldEnergy_zero_eq V J t q (P := P)
    (F := fun _ a => g (fun r => (a r).1))

/-- **(5.34) for the observable `B_1 ε_a ε_b F`.** At `s = 0` the product `B_0` of (5.36) is
`w(S_{k₀}^a, S_{k₁}^a) w(S_{k₀}^b, S_{k₂}^b)` at the smart-path fields, so
`ν_{t,1}(λ B_1 ε_a ε_b F) = λ C_{a,b}` (5.21), written with `pairTripleKernel`. -/
theorem integral_cavity_pairTripleWeight_zero_eq {ι : Type*} [Fintype ι] {N M : ℕ}
    (w : ℝ → ℝ → ℝ) (V : (Fin M → ℝ) → ℝ) (J : Finset (Fin M)) (k₀ k₁ k₂ : Fin M) (a b : ι)
    (t q lam : ℝ) {P : Measure (SmartPathDisorder N M)} [IsProbabilityMeasure P]
    (F : (ι → PerceptronSpin N) → ℝ) :
    𝔼ν⟨lam * pairTripleWeight w J t q 0 k₀ k₁ k₂ a b p σ *
        ((((σ a).1.1.2 : ℤ) : ℝ) * (((σ b).1.1.2 : ℤ) : ℝ) * F (fun r => (σ r).1.1))⟩[p, σ; ι, V,
        J, t, q, 0, P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      lam * 𝔼ᴿ⟨F (fun r => (σ r).1) * pairTripleKernel w t ω k₀ k₁ k₂ (σ a) (σ b)⟩[ω, σ; ι, V, t,
        P] := by
  have h := integral_integral_pi_tilted_cavityFieldEnergy_zero_eq V J t q (P := P) (R := ι)
    (F := fun ω a' => lam * (w (smartPathField t ω (a' a) k₀) (smartPathField t ω (a' a) k₁) *
      w (smartPathField t ω (a' b) k₀) (smartPathField t ω (a' b) k₂)) *
      ((((a' a).1.2 : ℤ) : ℝ) * (((a' b).1.2 : ℤ) : ℝ) * F (fun r => (a' r).1)))
  simp only [pairTripleWeight, cavityFieldVec_zero] at h ⊢
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [pairTripleKernel_def]
  ring

/-- `r* ≥ 0` (5.67). -/
theorem rStar_nonneg (q : ℝ) (γ : ℝ → ℝ) : 0 ≤ rStar[q, γ] :=
  integral_nonneg fun _ => sq_nonneg _

/-- **`r* ≤ (αD)²`** for a measurable fixed point of (5.46) of a two-body potential. -/
theorem rStar_le {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (hu : PairPotential u w w₁ D) {α q : ℝ}
    (hα : 0 ≤ α) {γ : ℝ → ℝ} (hγm : Measurable γ)
    (hγ : ∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
      (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) : rStar[q, γ] ≤ (α * D) ^ 2 := by
  have hθ : Measurable fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2 := by fun_prop
  have hum : ∀ x, Measurable (u · x) := fun x => (hu.lipschitzWith_fst x).continuous.measurable
  have hrs := integral_sq_integral_tilted_le (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
    (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (M := |α| * D) (g := deriv γ)
    (mul_nonneg (abs_nonneg _) hu.D_nonneg)
    (fun x => abs_deriv_le_of_tiltedFieldOperator_fixedPoint_pairPotential hu hum hθ hγm hγ x) γ
  rw [abs_of_nonneg hα] at hrs
  exact hrs.2

/-- `√a ≤ e⁸ √b` from `a ≤ e¹⁶ b`. -/
theorem sqrt_le_exp_eight_mul {a b : ℝ} (h : a ≤ Real.exp 16 * b) :
    √a ≤ Real.exp 8 * √b := by
  have h0 : √(Real.exp 16) = Real.exp 8 := by
    rw [show (16 : ℝ) = 8 * 2 by norm_num, Real.exp_mul]
    norm_num
    exact Real.sqrt_sq (Real.exp_pos _).le
  calc √a ≤ √(Real.exp 16 * b) := Real.sqrt_le_sqrt h
    _ = _ := by rw [Real.sqrt_mul (Real.exp_pos _).le, h0]

/-- `|a| ≤ c + d` from `|a - b| ≤ c` and `|b| ≤ d`. -/
theorem abs_le_abs_sub_add {a b c d : ℝ} (h1 : |a - b| ≤ c) (h2 : |b| ≤ d) : |a| ≤ c + d := by
  have := abs_add_le (a - b) b
  rw [sub_add_cancel] at this
  linarith

end SpinGlasses
