/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFirstMoment
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityBgNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityInterpolation
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityPath
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldEnergyNotation
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceCavity
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint

/-!
# Section 5.5: the `B_v`-weighted cavity increment (5.37) integrated along the angle

Talagrand, *Spin Glasses* Vol. I, Section 5.5 (used for Proposition 5.5.2). For the V-statistics
energy, the product `B_s` of (5.36) and a spin observable `g`, the cavity averages of `B_s g` at the
angles `s = π/2` and `s = 0` differ by at most
`Lⁿ D² ν_t(g²)^{1/2} ν_t((R₁₂ - q)²)^{1/2} + K/(N+1) ν_t(g²)^{1/2}`.

* `SpinGlasses.integral_integral_pi_tilted_cavityFieldEnergy_abs_le_sqrt`:
  `ν_{t,s}(|f|) ≤ ν_{t,s}(f²)^{1/2}`;
* `SpinGlasses.abs_sub_cavity_pairTripleWeight_le_card`: the increment with explicit constants,
  (5.37) integrated over `s ∈ [0, π/2]` (`∫ |sin s cos s| = 1/2`) with the comparison (5.38) of
  `ν_{t,s}` with `ν_t`;
* `SpinGlasses.exists_abs_sub_cavity_pairTripleWeight_le`: the same with the constants absorbed into
  `Lⁿ` and `K`, for a general weight `lam ≥ 0`;
* `SpinGlasses.exists_abs_sub_cavityBg_pairTripleWeight_le`: the same with a background angle `φ`
  and a spin law `ρ` (increment from `ψ = φ` to `ψ = π/2`), built on the field-observable bound
  `abs_sub_cavityBg_replicaFieldObservable_le` of `OverlapVarianceCavity`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

/-- **First moment from second moment for the cavity average.** For a spin observable `f`
and the cavity Gibbs law at angle `s`, `ν_{t,s}(|f|) ≤ ν_{t,s}(f²)^{1/2}`. -/
theorem integral_integral_pi_tilted_cavityFieldEnergy_abs_le_sqrt {N M : ℕ} {R : Type*}
    [Fintype R] {V : (Fin M → ℝ) → ℝ} (hVm : Measurable V)
    (J : Finset (Fin M)) (t q s : ℝ) {P : Measure (SmartPathDisorder N M × (Fin M → ℝ))}
    [IsProbabilityMeasure P] (f : (R → PerceptronSpin N) → ℝ) :
    ∫ p, ∫ σ, |f (fun r => (σ r).1.1)| ∂(Measure.pi fun _ : R =>
        ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) ∂P ≤
      √(∫ p, ∫ σ, f (fun r => (σ r).1.1) ^ 2 ∂(Measure.pi fun _ : R =>
        ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) ∂P) := by
  have h := integral_integral_pi_tilted_cavityFieldEnergyBg_abs_le_sqrt (ρ := Measure.count) hVm J t
    q 0 s (P := P) f
  have hE (ω : SmartPathDisorder N M) (z : Fin M → ℝ) : cavityFieldEnergyBg V J t q 0 s ω z =
      cavityFieldEnergy V J t q s ω z := (funext (cavityFieldEnergy_eq_bg V J t q s ω z)).symm
  simp only [hE] at h
  exact h

/-- **The `B_v`-weighted cavity increment with explicit constants** (5.37), integrated over the
angle `s ∈ [0, π/2]` (`n` replicas, `|J| ≤ 3`, `(M/(N+1)) D ≤ 1`). -/
theorem abs_sub_cavity_pairTripleWeight_le_card {ι : Type*} [Fintype ι]
    {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) {N M : ℕ} {k₀ k₁ k₂ : Fin M} {a b : ι}
    {J : Finset (Fin M)} (hJ : J.card ≤ 3)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold]
    (hstd : ∀ k ∈ J, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
      (fun g τ => update g k (update (g k) i τ)))
    (hint : ∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) (v : ℝ≥0) {t q : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hMD : (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1) (g : (ι → PerceptronSpin N) → ℝ) :
    |𝔼ν⟨pairTripleWeight w J t q (Real.pi / 2) k₀ k₁ k₂ a b p σ *
          g (fun r => (σ r).1.1)⟩[
          p, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J, t, q, Real.pi / 2,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] -
      𝔼ν⟨pairTripleWeight w J t q 0 k₀ k₁ k₂ a b p σ * g (fun r => (σ r).1.1)⟩[
          p, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J, t, q, 0,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]| ≤
      (Fintype.card ι * (2 * Fintype.card ι + 1) * 192 *
          Real.exp (6 * Fintype.card ι + 12)) * D ^ 2 *
        √(𝔼ᴿ⟨g (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
            smartPathDisorder Pold v]) *
        √(𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
            smartPathDisorder Pold v]) +
      (Fintype.card ι * (2 * Fintype.card ι + 1) * 192 * Real.exp (6 * Fintype.card ι) * D ^ 2) /
          ((N : ℝ) + 1) *
        √(𝔼ᴿ⟨g (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
            smartPathDisorder Pold v]) := by
  classical
  have hP := hu.toPairPotential
  have hV := hP.toField (M := M) (1 / ((N : ℝ) + 1))
  have hstd' : ∀ k ∈ J, ∀ i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold :=
    fun k _ i => hint k i
  obtain ⟨Φ', Φ'', C, C', C'', hΦ, hΦf, hΦ'f, hΦ''f⟩ :=
    exists_replicaFieldObservable_pairTriple (R := ι) (N := N) hu k₀ k₁ k₂ a b g
  have h := Real.abs_sub_le_half_of_abs_deriv_le (fun s =>
    (hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergyBg_field_eq (ρ := Measure.count) hV J
      ht hq 0 v hstd hstd' hΦ s).differentiableAt.hasDerivAt) fun s hs =>
    (abs_deriv_cavityBg_replicaFieldObservable_le hP hJ hstd hstd' v (ρ := Measure.count) (φ := 0)
      ht hq hMD g hΦ (A := 16 * D ^ 2) (by positivity) hΦf (fun k _ => hΦ'f k)
      (fun k _ => hΦ''f k) s).trans_eq (congrArg _ (abs_of_nonneg (mul_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (hs.2.trans (by linarith [Real.pi_pos])))
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩))))
  have hE (s : ℝ) (ω : SmartPathDisorder N M) (z : Fin M → ℝ) :
      cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) J t q 0 s ω z =
        cavityFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) J t q s ω z :=
    (funext (cavityFieldEnergy_eq_bg _ J t q s ω z)).symm
  have hA₁ := integral_integral_pi_tilted_smartPathFieldEnergy_zero_angle (ρ := Measure.count)
    (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q t
    (fun _ (σ : ι → SmartPathState N M) => g (fun r => (σ r).1) ^ 2)
    (smartPathDisorder Pold v)
  have hA₂ := integral_integral_pi_tilted_smartPathFieldEnergy_zero_angle (ρ := Measure.count)
    (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q t
    (fun _ (τ : Fin 2 → SmartPathState N M) => R₁₂[N, τ, q] ^ 2) (smartPathDisorder Pold v)
  simp only [hE, ← cavityFieldVec_eq_bg, smartPathBase_eq] at h ⊢
  rw [hA₁, hA₂] at h
  refine h.trans_eq ?_
  rw [Real.exp_add]
  ring

/-- The constant of (5.37) is at most `Lⁿ`, `L = 192 e¹² · 4 e⁶`. -/
theorem pairTripleConst_le_pow (n : ℕ) :
    (n : ℝ) * (2 * n + 1) * 192 * Real.exp (6 * n + 12) ≤
      (192 * Real.exp 12 * (4 * Real.exp 6)) ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ 192 * Real.exp 12 := by
      have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 12)
      linarith
    have h2 : (192 * Real.exp 12) ≤ (192 * Real.exp 12) ^ n := le_self_pow₀ h1 hn.ne'
    have h3 : (n : ℝ) * (2 * n + 1) ≤ 4 ^ n := by
      exact_mod_cast nat_mul_two_mul_add_one_le_four_pow n
    have h4 : Real.exp (6 * n + 12) = Real.exp 12 * Real.exp 6 ^ n := by
      rw [Real.exp_add, mul_comm, ← Real.exp_natCast_mul]
      ring_nf
    rw [mul_pow, h4]
    calc (n : ℝ) * (2 * n + 1) * 192 * (Real.exp 12 * Real.exp 6 ^ n)
        = ((n : ℝ) * (2 * n + 1)) * (192 * Real.exp 12) * Real.exp 6 ^ n := by ring
      _ ≤ 4 ^ n * (192 * Real.exp 12) * Real.exp 6 ^ n := by gcongr
      _ = (192 * Real.exp 12) * (4 ^ n * Real.exp 6 ^ n) := by ring
      _ ≤ (192 * Real.exp 12) ^ n * (4 ^ n * Real.exp 6 ^ n) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow]

/-- **Lemma 5.3.2, (5.37), integrated over the angle, for the observable `B_s g`.** For the
V-statistics energy, a set `J` of at most three removed constraints (in the application
`J = {k₀, k₁, k₂}`), the product `B_s` of (5.36) and a spin observable `g` (in the application
`g = ε_a ε_b F`), the cavity averages of `B_s g` at `s = π/2` (`v = 0`) and at `s = 0` (`v = 1`,
which is `ν_t(B_1 g)` by (5.34)) differ by at most
`Lⁿ D² ν_t(g²)^{1/2} ν_t((R₁₂ - q)²)^{1/2} + K/(N+1) ν_t(g²)^{1/2}`; the averages on the right
are over `ν_t`, not over the deleted system.
Proof: `abs_sub_cavity_pairTripleWeight_le_card`, with `g` replaced by `lam * g`. -/
theorem exists_abs_sub_cavity_pairTripleWeight_le :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → ∀ n : ℕ, ∃ Kc : ℝ, 0 ≤ Kc ∧
      ∀ {ι : Type*} [Fintype ι], Fintype.card ι = n → ∀ {N M : ℕ} {k₀ k₁ k₂ : Fin M} {a b : ι}
      {J : Finset (Fin M)}, J.card ≤ 3 →
      ∀ {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold],
      (∀ k ∈ J, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
        (fun g τ => update g k (update (g k) i τ))) →
      (∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) → ∀ (v : ℝ≥0) {t q : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1 →
      ∀ {lam : ℝ}, 0 ≤ lam → ∀ g : (ι → PerceptronSpin N) → ℝ,
      |𝔼ν⟨lam * pairTripleWeight w J t q (Real.pi / 2) k₀ k₁ k₂ a b p σ *
            g (fun r => (σ r).1.1)⟩[
            p, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J, t, q, Real.pi / 2,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] -
        𝔼ν⟨lam * pairTripleWeight w J t q 0 k₀ k₁ k₂ a b p σ * g (fun r => (σ r).1.1)⟩[
            p, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J, t, q, 0,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]| ≤
        lam * (L ^ n * D ^ 2 *
          √(𝔼ᴿ⟨g (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
              smartPathDisorder Pold v]) *
          √(𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
              smartPathDisorder Pold v]) +
        Kc / ((N : ℝ) + 1) *
          √(𝔼ᴿ⟨g (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
              smartPathDisorder Pold v])) := by
  refine ⟨192 * Real.exp 12 * (4 * Real.exp 6), by positivity,
    fun {u w w₁ w₂ w₁₁ w₁₂ w₂₂ D} hu n => ?_⟩
  refine ⟨n * (2 * n + 1) * 192 * Real.exp (6 * n) * D ^ 2, by
    have := (abs_nonneg (w 0 0)).trans (hu.abs_partial_le 0 0)
    positivity, ?_⟩
  intro ι _ hcard N M k₀ k₁ k₂ a b J hJ Pold _ hstd hint v t q ht hq hMD lam hlam g
  have h := abs_sub_cavity_pairTripleWeight_le_card hu (k₀ := k₀) (k₁ := k₁) (k₂ := k₂) (a := a)
    (b := b) hJ hstd hint v ht hq hMD (fun σ => lam * g σ)
  have e : ∀ x y : ℝ, lam * x * y = x * (lam * y) := fun x y => by ring
  simp only [e]
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 𝔼ᴿ⟨g (fun r => (σ r).1) ^ 2⟩[ω, σ; ι,
      pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t, smartPathDisorder Pold v] := ⟨_, rfl⟩
  have hl : 𝔼ᴿ⟨(lam * g (fun r => (σ r).1)) ^ 2⟩[ω, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u,
      t, smartPathDisorder Pold v] = lam ^ 2 * a₀ := by
    rw [ha₀]
    simp only [mul_pow, integral_const_mul]
  rw [hl, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam, hcard] at h
  rw [← ha₀]
  refine h.trans ?_
  have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
  have hCL := pairTripleConst_le_pow n
  have hs0 : 0 ≤ √a₀ * √(𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
      smartPathDisorder Pold v]) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCL hlam) (mul_nonneg hD2 hs0)]

/-- **Lemma 5.3.2, (5.37), with a background angle and a spin law, integrated over the angle, for
the observable `B_s g`.** For the V-statistics energy, a set `J` of at most three removed
constraints (in the application `J = {k₀, k₁, k₂}`), a finite nonzero spin law `ρ`, any real
background angle `φ`, the product `B_s` of (5.36) and a spin observable `g`, the cavity averages of
`lam · B_s g` at `ψ = π/2` on `J` and at `ψ = φ` (the interpolating system itself; the weight is
then `B_1`, by (5.34)) differ by at most
`lam (Lⁿ D² ν(g²)^{1/2} ν((R₁₂ - q)²)^{1/2} + K/(N+1) ν(g²)^{1/2})`, where `ν` is the spin
marginal of the interpolating system.  Proof: `abs_sub_cavityBg_replicaFieldObservable_le` for the
observable `B_s (lam g)` (`exists_replicaFieldObservable_pairTriple`, `A = 16 D²`), with the
constants absorbed into `Lⁿ` and `K`. -/
theorem exists_abs_sub_cavityBg_pairTripleWeight_le :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → ∀ n : ℕ, ∃ Kc : ℝ, 0 ≤ Kc ∧
      ∀ {ι : Type*} [Fintype ι], Fintype.card ι = n → ∀ {N M : ℕ} {k₀ k₁ k₂ : Fin M} {a b : ι}
      {J : Finset (Fin M)}, J.card ≤ 3 →
      ∀ {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold],
      (∀ k ∈ J, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
        (fun g τ => update g k (update (g k) i τ))) →
      (∀ k ∈ J, ∀ i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) → ∀ (v : ℝ≥0)
      {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {t q φ : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1 →
      ∀ {lam : ℝ}, 0 ≤ lam → ∀ g : (ι → PerceptronSpin N) → ℝ,
      |𝔼νBg⟨lam * (w (cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ a) k₀)
              (cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ a) k₁) *
            w (cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ b) k₀)
              (cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ b) k₂)) *
          g (fun r => (σ r).1.1)⟩[p, σ; ρ, ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J,
          t, q, φ, (Real.pi / 2),
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] -
        𝔼νBg⟨lam * (w (cavityFieldVecBg J t q φ φ p.1 p.2 (σ a) k₀)
              (cavityFieldVecBg J t q φ φ p.1 p.2 (σ a) k₁) *
            w (cavityFieldVecBg J t q φ φ p.1 p.2 (σ b) k₀)
              (cavityFieldVecBg J t q φ φ p.1 p.2 (σ b) k₂)) *
          g (fun r => (σ r).1.1)⟩[p, σ; ρ, ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J,
          t, q, φ, φ,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]| ≤
        lam * (L ^ n * D ^ 2 *
          √(𝔼ρ⟨g (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
              fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
              (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) *
          √(𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
              fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
              (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) +
        Kc / ((N : ℝ) + 1) *
          √(𝔼ρ⟨g (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
              fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
              (smartPathDisorder Pold v).prod
                (Measure.pi fun _ : Fin M => gaussianReal 0 1)])) := by
  obtain ⟨K₀, hK₀1, hK₀2⟩ : ∃ K₀ : ℝ, 1 ≤ K₀ ∧ 384 * Real.pi * Real.exp 12 ≤ K₀ :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  refine ⟨4 * K₀ * Real.exp 6, by positivity,
    fun {u w w₁ w₂ w₁₁ w₁₂ w₂₂ D} hu n => ?_⟩
  refine ⟨384 * Real.pi * ((n : ℝ) * (2 * n + 1)) * Real.exp (6 * n) * D ^ 2, by positivity, ?_⟩
  intro ι _ hcard N M k₀ k₁ k₂ a b J hJ Pold _ hstd hint v ρ _ _ t q φ ht hq hMD lam hlam g
  subst hcard
  obtain ⟨Φ', Φ'', C, C', C'', hΦ, hΦf, hΦ'f, hΦ''f⟩ :=
    exists_replicaFieldObservable_pairTriple (R := ι) (N := N) hu k₀ k₁ k₂ a b
      (fun σ => lam * g σ)
  have h := abs_sub_cavityBg_replicaFieldObservable_le hu.toPairPotential hJ hstd hint v
    (ρ := ρ) (t := t) (q := q) (φ := φ) ht hq hMD (fun σ => lam * g σ) hΦ
    (A := 16 * D ^ 2) (by positivity) (fun x Y => by simpa using hΦf x Y)
    (fun k _ r x Y => by simpa using hΦ'f k r x Y)
    (fun k _ r r' x Y => by simpa using hΦ''f k r r' x Y)
  simp only [show ∀ x y z : ℝ, lam * (x * y) * z = x * y * (lam * z) from fun x y z => by ring]
  refine (le_of_eq rfl).trans (h.trans ?_)
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = 𝔼ρ⟨g (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
      fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
      (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℝ, A₂ = 𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
      fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
      (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] := ⟨_, rfl⟩
  have hl : 𝔼ρ⟨(fun σ : ι → PerceptronSpin N => lam * g σ) (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
      fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
      (smartPathDisorder Pold v).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)] = lam ^ 2 * A₁ := by
    simp only [hA₁, mul_pow, integral_const_mul]
  have hls : √(lam ^ 2 * A₁) = lam * √A₁ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam]
  rw [hl, hls, ← hA₂, ← hA₁]
  have habs := mul_natCast_mul_two_mul_add_one_mul_exp_le_pow hK₀1 (Fintype.card ι)
  have hs0 : 0 ≤ √A₁ * √A₂ := by positivity
  calc Real.pi * (2 * (Fintype.card ι : ℝ) * (2 * (Fintype.card ι : ℝ) + 1) * (12 * (16 * D ^ 2)) *
        (Real.exp (6 * Fintype.card ι) * (lam * √A₁) * (Real.exp 12 * √A₂) +
          1 / ((N : ℝ) + 1) * (Real.exp (6 * Fintype.card ι) * (lam * √A₁))))
      = lam * ((384 * Real.pi * Real.exp 12 * ((Fintype.card ι : ℝ) * (2 * Fintype.card ι + 1)) *
          Real.exp (6 * Fintype.card ι)) * D ^ 2 * (√A₁ * √A₂) +
        384 * Real.pi * ((Fintype.card ι : ℝ) * (2 * Fintype.card ι + 1)) *
          Real.exp (6 * Fintype.card ι) * D ^ 2 / ((N : ℝ) + 1) * √A₁) := by ring
    _ ≤ lam * ((4 * K₀ * Real.exp 6) ^ Fintype.card ι * D ^ 2 * (√A₁ * √A₂) +
        384 * Real.pi * ((Fintype.card ι : ℝ) * (2 * Fintype.card ι + 1)) *
          Real.exp (6 * Fintype.card ι) * D ^ 2 / ((N : ℝ) + 1) * √A₁) := by
        refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) hlam
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg D)) hs0
        calc 384 * Real.pi * Real.exp 12 * ((Fintype.card ι : ℝ) * (2 * Fintype.card ι + 1)) *
              Real.exp (6 * Fintype.card ι)
            ≤ K₀ * ((Fintype.card ι : ℝ) * (2 * Fintype.card ι + 1)) *
              Real.exp (6 * Fintype.card ι) := by gcongr
          _ ≤ _ := habs
    _ = _ := by ring

end SpinGlasses
