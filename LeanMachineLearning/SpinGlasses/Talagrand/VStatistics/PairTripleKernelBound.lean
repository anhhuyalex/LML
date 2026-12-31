/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityBgNotation
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityInterpolationBound
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceBase
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceCavity
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceTriple
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointDerivative
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityEndpoint
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityGaussianCoordinates
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityInterpolationZero

/-!
# Proposition 5.5.2: the pair-triple kernel against `r* ν_t(ε_a ε_b F)`

Talagrand, *Spin Glasses* Vol. I, Section 5.5, Proposition 5.5.2, (5.77).  For `n` replicas, two
distinct replicas `a ≠ b`, three distinct constraints `k₀, k₁, k₂`, `K = {k₀, k₁, k₂}ᶜ` and the
fixed point `γ` of (5.46) for `α = |K|/(N+1)`, the quantity `α³ C_{a,b}` of (5.21) is within
`Lⁿ α² D ν_t(F²)^{1/2} ν_t((R₁₂ - q)²)^{1/2} + Kc/√(N+1) ν_t(F²)^{1/2}` of `α r* ν_t(ε_a ε_b F)`.

* `SpinGlasses.abs_mul_sub_mul_mul_le_of_approx_chain`,
  `SpinGlasses.abs_mul_sub_mul_mul_le_of_approx_chain_div`: the real-number bookkeeping chaining
  (5.70), (5.69), (5.37), (5.35);
* `SpinGlasses.two_mul_pow_add_two_mul_exp_sq_mul_pow_le_pow`,
  `SpinGlasses.mul_sq_mul_mul_le_of_le`: constants;
* `SpinGlasses.exists_abs_sub_pairTripleKernelBg_le`: **(5.77)** for the interpolating system
  with a background angle `φ` and a spin law `ρ`, assembled in
  `exists_abs_sub_pairTripleWeightBg_le` from `exists_abs_cavityBg_sub_deleted_le` ((5.69), (5.70),
  via Theorem 5.4.3 for the extended deleted system), `exists_abs_sub_cavityBg_pairTripleWeight_le`
  (5.37 integrated) and `exists_abs_sub_cavityBg_spin_le` (5.35 integrated);
* `SpinGlasses.exists_abs_sub_pairTripleKernel_le`: **(5.77)** for the smart path, the case
  `φ = 0`, `ρ` the counting measure.

The book has the error `K/N`; the correct bookkeeping of (5.69)/(5.70) gives `K/√N` (plan §10).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

/-- The law of the disorder `(ω, z)` for standard Gaussian rows. -/
local notation "Gω[" N ", " M ", " v "]" =>
  Measure.prod (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
    gaussianReal 0 1) v) (Measure.pi fun _ : Fin M => gaussianReal 0 1)

/-- **Lemma 5.3.3 (5.38), second part, for the effective energies of the interpolating system.**
The quenched second moment of a spin observable in the smart-path Gibbs law of the effective
energy of the deleted system `K` (background angle `φ`, spin law `ρ`) is at most
`exp (2 n |c| |Kᶜ| M D)` times its average for the full pair energy.  The effective energies are
the spin marginals (`…_self_marginal_spin`) of the extended systems at `ψ = φ`, which differ by
the oscillation `|c| |Kᶜ| M D` of `abs_pairFieldSum_sub_of_subset` (`VK` does not read `Kᶜ`). -/
theorem integral_integral_pi_tilted_bgEff_deleted_le_exp_mul {N M : ℕ} {R : Type*} [Fintype R]
    {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (hu : PairPotential u w w₁ D) (c : ℝ) (K : Finset (Fin M))
    (t q φ : ℝ) {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ]
    {P : Measure (SmartPathDisorder N M × (Fin M → ℝ))} [IsProbabilityMeasure P]
    (f : (R → PerceptronSpin N) → ℝ) (hf0 : ∀ σ, 0 ≤ f σ) :
    𝔼ρ⟨f (fun r => (σ r).1)⟩[p, σ; ρ, R, fun z => bgEff[M, VK[c, u, K], q, φ, z], t, P] ≤
      Real.exp (2 * Fintype.card R * (|c| * ((Finset.univ \ K).card : ℝ) * M * D)) *
        𝔼ρ⟨f (fun r => (σ r).1)⟩[p, σ; ρ, R,
          fun z => bgEff[M, pairFieldEnergy c u, q, φ, z], t, P] := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun x ↦ |f x|
  have hVK := hu.toFieldOn (M := M) c K
  have hpair := hu.toField (M := M) c
  have hG : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (R → SmartPathState N M × (Fin M → ℝ)) => f (fun r => (p.2 r).1.1) :=
    (measurable_of_finite f).comp (by fun_prop)
  rw [← integral_integral_pi_tilted_cavityFieldEnergyBg_self_marginal_spin hVK.measurable
    (fun S => hVK.le S) (Finset.univ \ K) t q φ P f,
    ← integral_integral_pi_tilted_cavityFieldEnergyBg_self_marginal_spin hpair.measurable
    (fun S => hpair.le S) (Finset.univ \ K) t q φ P f]
  refine integral_integral_pi_tilted_cavityFieldEnergyBg_le_exp_mul (R := R) (ρ := ρ)
    hpair.measurable hVK.measurable (fun S => hpair.le S) (J := Finset.univ \ K)
    (δ := |c| * ((Finset.univ \ K).card : ℝ) * M * D) (fun S S' hSS' => ?_) t q φ φ φ
    (P := P) (G := fun _ σ => f fun r => (σ r).1.1) hG (fun _ σ => hf0 _)
    (fun _ σ => (le_abs_self _).trans (hC _))
  have hKe : (c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)) =
      c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S' k₁) (S' k₂) := by
    refine congrArg (c / 2 * ·) (Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl
      fun k₂ hk₂ => ?_)
    have h1 := hSS' k₁ (by simpa using hk₁)
    have h2 := hSS' k₂ (by simpa using Finset.mem_of_mem_erase hk₂)
    rw [h1, h2]
  rw [hKe]
  have h := abs_pairFieldSum_sub_of_subset (c := c) hu.abs_le (Finset.subset_univ K) S'
  simpa [pairFieldEnergy_def, Fintype.card_fin, abs_sub_comm] using h

/-- **Chaining four approximations.** If `X₀ ≈ rs Y_d`, `Y₀ ≈ Y_d`, `X₀ ≈ C` and `Y₀ ≈ E` with the
errors of (5.70), (5.69), (5.37) and (5.35), then `|α C - α rs E|` is bounded by the sum of those
errors; this is the real-number part of Talagrand's Proposition 5.5.2. -/
theorem abs_mul_sub_mul_mul_le_of_approx_chain
    {α D rs a s s2 e A B Ad Bd C E X0 Y0 Yd L1 K1 L2 K2 : ℝ}
    (hα0 : 0 ≤ α) (hα2 : α ≤ 2) (hD : 0 ≤ D) (hαD : α * D ≤ 1) (haD : a * D ≤ 1)
    (ha0 : 0 ≤ a) (hrs0 : 0 ≤ rs) (hrs : rs ≤ (α * D) ^ 2) (hs2 : 0 ≤ s2) (hs : s2 ≤ s)
    (he : 0 ≤ e) (hA : 0 ≤ A) (hB : 0 ≤ B) (hBd0 : 0 ≤ Bd)
    (hAd : Ad ≤ e * A) (hBd : Bd ≤ e * B) (hL1 : 0 ≤ L1) (hK1 : 0 ≤ K1) (hL2 : 0 ≤ L2)
    (hK2 : 0 ≤ K2)
    (h70 : |X0 - rs * Yd| ≤ L1 * (α * D) * Ad * Bd + K1 * s * Ad)
    (h69 : |Y0 - Yd| ≤ L1 * (α * D) * Ad * Bd + K1 * s * Ad)
    (h37 : |X0 - C| ≤ α ^ 2 * (L2 * D ^ 2 * A * B + K2 * s2 * A))
    (h35 : |Y0 - E| ≤ L2 * (a * D) ^ 2 * A * B + K2 * s2 * A) :
    |α * C - α * rs * E| ≤
      (2 * L2 + 2 * e ^ 2 * L1) * α ^ 2 * D * (A * B) + (10 * K2 + 4 * K1 * e) * s * A := by
  have hrs1 : rs ≤ 1 := hrs.trans (pow_le_one₀ (by positivity) hαD)
  have hs0 : 0 ≤ s := hs2.trans hs
  -- the `(5.69)`/`(5.70)` errors in terms of the full-system moments
  have hT : L1 * (α * D) * Ad * Bd + K1 * s * Ad ≤
      e ^ 2 * L1 * (α * D) * (A * B) + K1 * e * s * A := by
    calc _ = L1 * (α * D) * (Ad * Bd) + K1 * s * Ad := by ring
      _ ≤ L1 * (α * D) * ((e * A) * (e * B)) + K1 * s * (e * A) := by gcongr
      _ = _ := by ring
  -- the errors of (5.37) and (5.35), multiplied by `α` and by `α rs`
  have h1 : α * (α ^ 2 * (L2 * D ^ 2 * A * B + K2 * s2 * A)) ≤
      L2 * α ^ 2 * D * (A * B) + 8 * K2 * s * A := by
    calc _ = α * D * (L2 * α ^ 2 * D * (A * B)) + α ^ 3 * (K2 * (s2 * A)) := by ring
      _ ≤ 1 * (L2 * α ^ 2 * D * (A * B)) + 2 ^ 3 * (K2 * (s * A)) := by gcongr
      _ = _ := by ring
  have h2 : α * (rs * (L2 * (a * D) ^ 2 * A * B + K2 * s2 * A)) ≤
      L2 * α ^ 2 * D * (A * B) + 2 * K2 * s * A := by
    calc _ = α * (rs * (L2 * (a * D) ^ 2 * (A * B))) + α * (rs * (K2 * (s2 * A))) := by ring
      _ ≤ α * ((α * D) ^ 2 * (L2 * 1 ^ 2 * (A * B))) + 2 * (1 * (K2 * (s * A))) := by gcongr
      _ = α * D * (L2 * α ^ 2 * D * (A * B)) + 2 * K2 * s * A := by ring
      _ ≤ 1 * (L2 * α ^ 2 * D * (A * B)) + 2 * K2 * s * A := by gcongr
      _ = _ := by ring
  have h3 : α * (K1 * e * s * A) ≤ 2 * (K1 * e * s * A) := by gcongr
  have hrsT : rs * |Y0 - Yd| ≤ e ^ 2 * L1 * (α * D) * (A * B) + K1 * e * s * A :=
    (mul_le_of_le_one_left (abs_nonneg _) hrs1).trans (h69.trans hT)
  have hsum : |C - rs * E| ≤ α ^ 2 * (L2 * D ^ 2 * A * B + K2 * s2 * A) +
      2 * (e ^ 2 * L1 * (α * D) * (A * B) + K1 * e * s * A) +
      rs * (L2 * (a * D) ^ 2 * A * B + K2 * s2 * A) := by
    calc |C - rs * E| = |-(X0 - C) + (X0 - rs * Yd) + -(rs * (Y0 - Yd)) + rs * (Y0 - E)| := by
          congr 1; ring
      _ ≤ |X0 - C| + |X0 - rs * Yd| + rs * |Y0 - Yd| + rs * |Y0 - E| := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add (abs_neg _).le le_rfl)) ?_)) ?_)
          · rw [abs_neg, abs_mul, abs_of_nonneg hrs0]
          · rw [abs_mul, abs_of_nonneg hrs0]
      _ ≤ _ := by linarith [h70.trans hT, mul_le_mul_of_nonneg_left h35 hrs0]
  rw [mul_assoc α rs, ← mul_sub, abs_mul, abs_of_nonneg hα0]
  refine (mul_le_mul_of_nonneg_left hsum hα0).trans ?_
  linarith

/-- **Chaining four approximations, size-dependent form.** As
`abs_mul_sub_mul_mul_le_of_approx_chain`, with the errors written as `K / √(N+1)` and
`K / (N+1)` (`sr = √(N+1)`, `m = N+1`); the four error constants of (5.70), (5.69), (5.37), (5.35)
are each bounded by a common one. -/
theorem abs_mul_sub_mul_mul_le_of_approx_chain_div {α D rs a sr m e A B Ad Bd C E X0 Y0 Yd : ℝ}
    {L1 K1 L2 K2 L1a K1a L1b K1b L2a K2a L2b K2b : ℝ}
    (hα0 : 0 ≤ α) (hα2 : α ≤ 2) (hD : 0 ≤ D) (hαD : α * D ≤ 1) (haD : a * D ≤ 1)
    (ha0 : 0 ≤ a) (hrs0 : 0 ≤ rs) (hrs : rs ≤ (α * D) ^ 2) (hsr : 0 < sr) (hsm : sr ≤ m)
    (he : 0 ≤ e) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAd0 : 0 ≤ Ad) (hBd0 : 0 ≤ Bd)
    (hAd : Ad ≤ e * A) (hBd : Bd ≤ e * B) (hL1 : 0 ≤ L1) (hK1 : 0 ≤ K1) (hL2 : 0 ≤ L2)
    (hK2 : 0 ≤ K2) (hL1a : L1a ≤ L1) (hK1a : K1a ≤ K1) (hL1b : L1b ≤ L1) (hK1b : K1b ≤ K1)
    (hL2a : L2a ≤ L2) (hK2a : K2a ≤ K2) (hL2b : L2b ≤ L2) (hK2b : K2b ≤ K2)
    (h70 : |X0 - rs * Yd| ≤ L1a * (α * D) * Ad * Bd + K1a / sr * Ad)
    (h69 : |Y0 - Yd| ≤ L1b * (α * D) * Ad * Bd + K1b / sr * Ad)
    (h37 : |X0 - C| ≤ α ^ 2 * (L2a * D ^ 2 * A * B + K2a / m * A))
    (h35 : |Y0 - E| ≤ L2b * (a * D) ^ 2 * A * B + K2b / m * A) :
    |α * C - α * rs * E| ≤
      (2 * L2 + 2 * e ^ 2 * L1) * α ^ 2 * D * (A * B) + (10 * K2 + 4 * K1 * e) / sr * A := by
  have e1 : ∀ K : ℝ, K / sr = K * (1 / sr) := fun K => by ring
  have e2 : ∀ K : ℝ, K / m = K * (1 / m) := fun K => by ring
  have hm0 : 0 < m := hsr.trans_le hsm
  have h70' : |X0 - rs * Yd| ≤ L1 * (α * D) * Ad * Bd + K1 / sr * Ad :=
    h70.trans (by gcongr)
  have h69' : |Y0 - Yd| ≤ L1 * (α * D) * Ad * Bd + K1 / sr * Ad := h69.trans (by gcongr)
  have h37' : |X0 - C| ≤ α ^ 2 * (L2 * D ^ 2 * A * B + K2 / m * A) := h37.trans (by gcongr)
  have h35' : |Y0 - E| ≤ L2 * (a * D) ^ 2 * A * B + K2 / m * A := h35.trans (by gcongr)
  have h := abs_mul_sub_mul_mul_le_of_approx_chain (s := 1 / sr) (s2 := 1 / m) hα0 hα2 hD hαD haD
    ha0 hrs0 hrs (by positivity) (one_div_le_one_div_of_le hsr hsm) he hA hB hBd0 hAd hBd hL1 hK1
    hL2 hK2 (by rw [e1] at h70'; exact h70') (by rw [e1] at h69'; exact h69')
    (by rw [e2] at h37'; exact h37') (by rw [e2] at h35'; exact h35')
  rw [e1]
  exact h

/-- The constants of Proposition 5.5.2 combine into one power: for `n ≥ 1`,
`2 Lₘ₂ⁿ + 2 (e⁶ⁿ)² Lₘ₁ⁿ ≤ (2 Lₘ₂ + 2 e¹² Lₘ₁)ⁿ`. -/
theorem two_mul_pow_add_two_mul_exp_sq_mul_pow_le_pow {Lm1 Lm2 : ℝ} (hLm1 : 0 ≤ Lm1)
    (hLm2 : 0 ≤ Lm2) {n : ℕ} (hn : 1 ≤ n) :
    2 * Lm2 ^ n + 2 * Real.exp (6 * n) ^ 2 * Lm1 ^ n ≤ (2 * Lm2 + 2 * Real.exp 12 * Lm1) ^ n := by
  have hn0 : n ≠ 0 := by omega
  have h2 : (2 : ℝ) ≤ 2 ^ n :=
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
  have e12 : Real.exp (6 * n) ^ 2 = Real.exp 12 ^ n := by
    rw [← Real.exp_natCast_mul n 12, ← Real.exp_natCast_mul 2 (6 * n)]; congr 1; push_cast; ring
  rw [e12]
  have a1 : 2 * Lm2 ^ n ≤ (2 * Lm2) ^ n := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hLm2 _)
  have a2 : 2 * Real.exp 12 ^ n * Lm1 ^ n ≤ (2 * Real.exp 12 * Lm1) ^ n := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2
      (pow_nonneg (Real.exp_pos _).le _)) (pow_nonneg hLm1 _)
  exact (add_le_add a1 a2).trans (pow_add_pow_le (mul_nonneg two_pos.le hLm2)
    (mul_nonneg (mul_nonneg two_pos.le (Real.exp_pos _).le) hLm1) hn0)

/-- Raising the constant: `c ≤ L` gives `c α² D (A B) ≤ L α² D A B` for `D, A, B ≥ 0`
(the last step of Proposition 5.5.2). -/
theorem mul_sq_mul_mul_le_of_le {c L α D A B : ℝ} (hc : c ≤ L) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hB : 0 ≤ B) : c * α ^ 2 * D * (A * B) ≤ L * α ^ 2 * D * A * B := by
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (sq_nonneg α)) hD) (mul_nonneg hA hB)
  linarith [this, show L * α ^ 2 * D * (A * B) = L * α ^ 2 * D * A * B by ring]

/-- **Square-root form of the deleted-system comparison for the effective energies.** -/
theorem sqrt_integral_bgEff_deleted_le {N M : ℕ} {R : Type*} [Fintype R]
    {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (hu : PairPotential u w w₁ D) (c : ℝ) (K : Finset (Fin M))
    (t q φ : ℝ) {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ]
    {P : Measure (SmartPathDisorder N M × (Fin M → ℝ))} [IsProbabilityMeasure P]
    (f : (R → PerceptronSpin N) → ℝ) (hf0 : ∀ σ, 0 ≤ f σ) :
    √(𝔼ρ⟨f (fun r => (σ r).1)⟩[p, σ; ρ, R, fun z => bgEff[M, VK[c, u, K], q, φ, z], t, P]) ≤
      Real.exp (Fintype.card R * (|c| * ((Finset.univ \ K).card : ℝ) * M * D)) *
        √(𝔼ρ⟨f (fun r => (σ r).1)⟩[p, σ; ρ, R,
          fun z => bgEff[M, pairFieldEnergy c u, q, φ, z], t, P]) := by
  have h1 := integral_integral_pi_tilted_bgEff_deleted_le_exp_mul hu c K t q φ (ρ := ρ) (P := P)
    f hf0
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_mul (Real.exp_pos _).le] at h2
  have h3 : √(Real.exp (2 * Fintype.card R * (|c| * ((Finset.univ \ K).card : ℝ) * M * D))) =
      Real.exp (Fintype.card R * (|c| * ((Finset.univ \ K).card : ℝ) * M * D)) := by
    rw [← Real.exp_half]; congr 1; ring
  rw [h3] at h2
  exact h2

/-- **The deleted system against the full system, square roots.** If at most three constraints `J`
are removed and `(M/(N+1)) D ≤ 1`, then the square root of the quenched average of `f ≥ 0` over at
most `n` replicas of the deleted system is at most `e^{6n}` times the one for the full system. -/
theorem sqrt_integral_bgEff_deleted_le_exp_six_mul {N M : ℕ} {R : Type*} [Fintype R] {n : ℕ}
    (hn : Fintype.card R ≤ n) {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (hu : PairPotential u w w₁ D)
    {J : Finset (Fin M)} (hJ : J.card ≤ 3) (haD : (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1) (t q φ : ℝ)
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ]
    {P : Measure (SmartPathDisorder N M × (Fin M → ℝ))} [IsProbabilityMeasure P]
    (f : (R → PerceptronSpin N) → ℝ) (hf0 : ∀ σ, 0 ≤ f σ) :
    √(𝔼ρ⟨f (fun r => (σ r).1)⟩[p, σ; ρ, R,
        fun z => bgEff[M, VK[1 / ((N : ℝ) + 1), u, Jᶜ], q, φ, z], t, P]) ≤
      Real.exp (6 * n) * √(𝔼ρ⟨f (fun r => (σ r).1)⟩[p, σ; ρ, R,
        fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t, P]) := by
  have hD : 0 ≤ D := hu.D_nonneg
  refine (sqrt_integral_bgEff_deleted_le hu (1 / ((N : ℝ) + 1)) Jᶜ t q φ f hf0).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.sqrt_nonneg _))
  rw [show Finset.univ \ Jᶜ = J by simp, abs_of_pos (by positivity)]
  have hn' : (Fintype.card R : ℝ) ≤ n := by exact_mod_cast hn
  have hJ' : (J.card : ℝ) ≤ 3 := by exact_mod_cast hJ
  calc _ = (Fintype.card R : ℝ) * (J.card * ((M : ℝ) / ((N : ℝ) + 1) * D)) := by ring
    _ ≤ n * (3 * 1) := by gcongr
    _ ≤ 6 * n := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- **(5.69) and (5.70) with their endpoints.** At the angle `π / 2` on `J = {k₀, k₁, k₂}`, the
quenched averages of `α² w(Y^a_{k₀}, Y^a_{k₁}) w(Y^b_{k₀}, Y^b_{k₂}) g` and of `g` for the pair
energy are `r* 𝔼ρ⟨g⟩` and `𝔼ρ⟨g⟩` for the deleted system, up to
`Lⁿ α D 𝔼ρ⟨g²⟩^{1/2} 𝔼ρ⟨(R₁₂ - q)²⟩^{1/2} + Kc/√(N+1) 𝔼ρ⟨g²⟩^{1/2}` (moments of the deleted system).
This is `exists_abs_integral_cavityBg_interp_sub_le` with the endpoints
`integral_integral_pi_tilted_interp_zero_pairTripleBg` and `…_spinBg`. -/
theorem exists_abs_cavityBg_sub_deleted_le :
    ∃ c₀ L : ℝ, 1 ≤ c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}, PairPotential u w w₁ D →
      (∀ x y, u x y = u y x) → ∀ n : ℕ, ∃ Kc : ℝ, 0 ≤ Kc ∧
      ∀ {ι : Type*} [Fintype ι], Fintype.card ι = n →
      ∀ {N M : ℕ} {k₀ k₁ k₂ : Fin M} {a b : ι} {J : Finset (Fin M)}, J = {k₀, k₁, k₂} →
      k₀ ≠ k₁ → k₀ ≠ k₂ → k₁ ≠ k₂ → a ≠ b → ∀ (v : ℝ≥0) {α : ℝ},
      α = (Jᶜ).card / ((N : ℝ) + 1) → α * D ≤ 1 → c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 →
      ∀ {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {t q φ : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ},
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      ∀ g : (ι → PerceptronSpin N) → ℝ,
      |𝔼νBg⟨α ^ 2 * (w (cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ a) k₀)
              (cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ a) k₁) *
            w (cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ b) k₀)
              (cavityFieldVecBg J t q φ (Real.pi / 2) p.1 p.2 (σ b) k₂)) * g (fun r => (σ r).1.1)⟩[
            p, σ; ρ, ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J, t, q, φ, Real.pi / 2,
            Gω[N, M, v]] -
        rStar[q, γ] * 𝔼ρ⟨g (fun r => (σ r).1)⟩[p, σ; ρ, ι,
              fun z => bgEff[M, VK[1 / ((N : ℝ) + 1), u, Jᶜ], q, φ, z], t, Gω[N, M, v]]| ≤
        L ^ n * (α * D) *
          √(𝔼ρ⟨g (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
              fun z => bgEff[M, VK[1 / ((N : ℝ) + 1), u, Jᶜ], q, φ, z], t, Gω[N, M, v]]) *
          √(𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
              fun z => bgEff[M, VK[1 / ((N : ℝ) + 1), u, Jᶜ], q, φ, z], t, Gω[N, M, v]]) +
        Kc / √((N : ℝ) + 1) *
          √(𝔼ρ⟨g (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
              fun z => bgEff[M, VK[1 / ((N : ℝ) + 1), u, Jᶜ], q, φ, z], t, Gω[N, M, v]]) ∧
      |𝔼νBg⟨g (fun r => (σ r).1.1)⟩[
            p, σ; ρ, ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J, t, q, φ, Real.pi / 2,
            Gω[N, M, v]] -
        𝔼ρ⟨g (fun r => (σ r).1)⟩[p, σ; ρ, ι,
              fun z => bgEff[M, VK[1 / ((N : ℝ) + 1), u, Jᶜ], q, φ, z], t, Gω[N, M, v]]| ≤
        L ^ n * (α * D) *
          √(𝔼ρ⟨g (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
              fun z => bgEff[M, VK[1 / ((N : ℝ) + 1), u, Jᶜ], q, φ, z], t, Gω[N, M, v]]) *
          √(𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
              fun z => bgEff[M, VK[1 / ((N : ℝ) + 1), u, Jᶜ], q, φ, z], t, Gω[N, M, v]]) +
        Kc / √((N : ℝ) + 1) *
          √(𝔼ρ⟨g (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
              fun z => bgEff[M, VK[1 / ((N : ℝ) + 1), u, Jᶜ], q, φ, z], t,
              Gω[N, M, v]]) := by
  obtain ⟨c₀, L, hc₀, hL, H⟩ := exists_abs_integral_cavityBg_interp_sub_le
  refine ⟨c₀, L, hc₀, hL, fun {u w w₁ D} hu hsymm n => ?_⟩
  obtain ⟨Kc, hKc, Hn⟩ := H hu hsymm n
  refine ⟨Kc, hKc, ?_⟩
  intro ι _ hcard N M k₀ k₁ k₂ a b J hJ h01 h02 h12 hab v α hα hαD hc ρ _ _ t q φ ht hq γ hγ g
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hγm : Measurable γ :=
    measurable_of_tiltedFieldOperator_fixedPoint_pairPotential hu (by fun_prop) hγ
  have H' {Φ : (ι → PerceptronSpin N) → (ι → Fin M → ℝ) → ℝ} (hΦ : Measurable (uncurry Φ))
      (hΦg : ∀ σ Y, |Φ σ Y| ≤ |g σ|) := Hn hcard rfl (by rw [hJ]; exact Finset.card_le_three)
    (fun π _ => gaussianRows_map_perm π) (fun k _ i => isStdGaussianCoord_gaussianRows k i)
    (fun k i => integrable_gaussianRows_entry k i) v hα hc (ρ := ρ) (φ := φ) ht hq hγ hΦ hΦg
  simp only [interpFieldEnergy_one] at H'
  constructor
  · have hm := hu.measurable_partial
    have hY (r : ι) (k : Fin M) : Measurable fun p : (ι → PerceptronSpin N) ×
        (ι → Fin M → ℝ) => p.2 r k := by fun_prop
    have hΦ : Measurable fun p : (ι → PerceptronSpin N) × (ι → Fin M → ℝ) =>
        α ^ 2 * (w (p.2 a k₀) (p.2 a k₁) * w (p.2 b k₀) (p.2 b k₂)) * g p.1 :=
      (measurable_const.mul ((hm.comp ((hY a k₀).prodMk (hY a k₁))).mul
        (hm.comp ((hY b k₀).prodMk (hY b k₂))))).mul ((measurable_of_finite g).comp measurable_fst)
    have h := H' (Φ := fun σ Y => α ^ 2 * (w (Y a k₀) (Y a k₁) * w (Y b k₀) (Y b k₂)) * g σ) hΦ
      fun σ Y => (abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg _)
        (abs_sq_mul_mul_le hu.abs_partial_le hαD hα0 _ _ _ _))
    rwa [integral_integral_pi_tilted_interp_zero_pairTripleBg hu hγ (by rw [hJ]; simp)
      (by rw [hJ]; simp) (by rw [hJ]; simp) h01 h02 h12 hab t φ g] at h
  · have h := H' (Φ := fun σ _ => g σ) (by fun_prop) fun σ Y => le_rfl
    rwa [integral_integral_pi_tilted_interp_zero_spinBg hu.measurable_uncurry hu.abs_le hγm
      (fun y => (hγ y ▸ abs_tiltedFieldOperator_le hα0 hu.abs_le _ y : |γ y| ≤ α * D)) J t q φ
      g] at h

/-- **Proposition 5.5.2 (5.77) with a background angle, for a spin observable `g`.** The statement
of `exists_abs_sub_pairTripleKernelBg_le` with `g` in place of `ε_a ε_b F`.

Proof: `α³ C - α r* E = α [(C' - X₀) + (X₀ - r* Y_d) + r*(Y_d - Y₀) + r*(Y₀ - E)]`, with the four
brackets (5.37), (5.70), (5.69), (5.35) in their background-angle forms
(`exists_abs_sub_cavityBg_pairTripleWeight_le`, `exists_abs_cavityBg_sub_deleted_le`,
`exists_abs_sub_cavityBg_spin_le`), the deleted moments compared by
`sqrt_integral_bgEff_deleted_le_exp_six_mul` and the arithmetic of
`abs_mul_sub_mul_mul_le_of_approx_chain_div`. -/
theorem exists_abs_sub_pairTripleWeightBg_le :
    ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) → ∀ n : ℕ,
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {ι : Type*} [Fintype ι], Fintype.card ι = n →
      ∀ {N M : ℕ} {k₀ k₁ k₂ : Fin M} {a b : ι} {J : Finset (Fin M)}, J = {k₀, k₁, k₂} →
      k₀ ≠ k₁ → k₀ ≠ k₂ → k₁ ≠ k₂ → a ≠ b → ∀ (v : ℝ≥0) {α : ℝ},
      α = (Jᶜ).card / ((N : ℝ) + 1) → c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 → 1 ≤ D →
      ∀ {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {t q φ : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ},
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      ∀ g : (ι → PerceptronSpin N) → ℝ,
      |α ^ 3 * 𝔼νBg⟨(w (cavityFieldVecBg J t q φ φ p.1 p.2 (σ a) k₀)
              (cavityFieldVecBg J t q φ φ p.1 p.2 (σ a) k₁) *
            w (cavityFieldVecBg J t q φ φ p.1 p.2 (σ b) k₀)
              (cavityFieldVecBg J t q φ φ p.1 p.2 (σ b) k₂)) * g (fun r => (σ r).1.1)⟩[
            p, σ; ρ, ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J, t, q, φ, φ, Gω[N, M, v]] -
        α * rStar[q, γ] * 𝔼ρ⟨g (fun r => (σ r).1)⟩[p, σ; ρ, ι,
              fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t, Gω[N, M, v]]| ≤
        L ^ n * α ^ 2 * D *
          √(𝔼ρ⟨g (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
              fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t, Gω[N, M, v]]) *
          √(𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
              fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t, Gω[N, M, v]]) +
        Kc / √((N : ℝ) + 1) *
          √(𝔼ρ⟨g (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
              fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
              Gω[N, M, v]]) := by
  obtain ⟨c0, L0, hc0, hL0, H76⟩ := exists_abs_cavityBg_sub_deleted_le
  obtain ⟨L3, hL3, H37⟩ := exists_abs_sub_cavityBg_pairTripleWeight_le
  obtain ⟨L4, hL4, H35⟩ := exists_abs_sub_cavityBg_spin_le
  refine ⟨c0, 2 * max L3 L4 + 2 * Real.exp 12 * L0, zero_lt_one.trans_le hc0, by positivity, ?_⟩
  intro u w w₁ w₂ w₁₁ w₁₂ w₂₂ D hu hsymm n
  have hP := hu.toPairPotential
  obtain ⟨K1, hK1, H76n⟩ := H76 hP hsymm n
  obtain ⟨K3, hK3, H37n⟩ := H37 hu n
  obtain ⟨K4, hK4, H35n⟩ := H35 hP n
  obtain ⟨Km, hKm, hK1m, hK3m, hK4m⟩ : ∃ Km : ℝ, 0 ≤ Km ∧ K1 ≤ Km ∧ K3 ≤ Km ∧ K4 ≤ Km :=
    ⟨max K1 (max K3 K4), by positivity, by simp, by simp, by simp⟩
  refine ⟨10 * Km + 4 * Km * Real.exp (6 * n), by positivity, ?_⟩
  intro ι _ hcard N M k₀ k₁ k₂ a b J hJ h01 h02 h12 hab v α hα hc hD1 ρ _ _ t q φ ht hq γ hγ g
  have hD : 0 ≤ D := hP.D_nonneg
  have hn2 : 2 ≤ n := hcard ▸ Fintype.one_lt_card_iff.2 ⟨a, b, hab⟩
  have hJ3 : J.card ≤ 3 := by rw [hJ]; exact Finset.card_le_three
  have haD : (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1 := (le_mul_of_one_le_left (by positivity) hc0).trans hc
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hαD : α * D ≤ 1 := (mul_le_mul_of_nonneg_right (hα.trans_le (div_le_div_of_nonneg_right
    (by exact_mod_cast (Finset.card_le_univ Jᶜ).trans_eq (by simp)) (by positivity))) hD).trans haD
  obtain ⟨h70, h69⟩ := H76n hcard hJ h01 h02 h12 hab v hα hαD hc (ρ := ρ) (φ := φ) ht hq hγ g
  have h37 := H37n (k₀ := k₀) (k₁ := k₁) (k₂ := k₂) (a := a) (b := b) hcard hJ3
    (fun k _ i => isStdGaussianCoord_gaussianRows (N := N) k i)
    (fun k _ i => integrable_gaussianRows_entry k i) v (ρ := ρ) (φ := φ) ht hq haD (lam := α ^ 2)
    (by positivity) g
  have h35 := H35n hcard hJ3 (fun k _ i => isStdGaussianCoord_gaussianRows (N := N) k i)
    (fun k _ i => integrable_gaussianRows_entry k i) v (ρ := ρ) (φ := φ) ht hq haD g
  have hV := hP.toField (M := M) (1 / ((N : ℝ) + 1))
  rw [integral_integral_pi_tilted_cavityFieldEnergyBg_self_marginal_spin hV.measurable hV.le J t q
    φ _ g] at h35
  simp only [mul_assoc (α ^ 2), integral_const_mul (α ^ 2)] at h37 h70
  rw [pow_succ', mul_assoc α]
  exact (abs_mul_sub_mul_mul_le_of_approx_chain_div (a := 1 / D) (L1 := L0 ^ n) (K1 := Km)
    (L2 := max L3 L4 ^ n) (K2 := Km) hα0 ((le_mul_of_one_le_right hα0 hD1).trans
      (hαD.trans one_le_two)) hD hαD (div_mul_cancel₀ _ (by positivity)).le (by positivity)
    (rStar_nonneg _ _) (rStar_le hP hα0 hγ) (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_le_self_iff.2 (Or.inr (le_add_of_nonneg_left (Nat.cast_nonneg N))))
    (Real.exp_pos _).le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (sqrt_integral_bgEff_deleted_le_exp_six_mul hcard.le hP hJ3 haD t q φ
      (fun s => g s ^ 2) fun _ => sq_nonneg _)
    (sqrt_integral_bgEff_deleted_le_exp_six_mul (by simpa using hn2) hP hJ3 haD t q φ
      (fun s : Fin 2 → PerceptronSpin N => Rov[N, s, q] ^ 2) fun _ => sq_nonneg _)
    (pow_nonneg hL0 _) hKm (by positivity) hKm le_rfl hK1m le_rfl hK1m
    (pow_le_pow_left₀ hL3 (le_max_left _ _) n) hK3m (pow_le_pow_left₀ hL4 (le_max_right _ _) n)
    hK4m h70 h69 h37
    (by simpa only [one_div, inv_mul_cancel₀ (by positivity : D ≠ 0), one_pow, mul_one] using
      h35)).trans (add_le_add (mul_sq_mul_mul_le_of_le
        (two_mul_pow_add_two_mul_exp_sq_mul_pow_le_pow hL0 (by positivity) (by omega)) hD
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) le_rfl)

/-- **Proposition 5.5.2 (5.77) for the interpolating system, with a background angle `φ` and a
spin law `ρ`, given Theorem 5.4.3 for the extended deleted system.**  The statement is the one of
`exists_abs_sub_pairTripleKernel_le` (its case `φ = 0`) with the cavity at the background angle
`φ`: with `ν` the
extended Gibbs law of `pairFieldEnergy` (fields `Y = cavityFieldVecBg J t q φ φ`) and the deleted
moments on the right those of the effective energy `bgEff[M, pairFieldEnergy, q, φ, z]`,
`|α³ ν(F ε_a ε_b w(Y^a_{k₀}, Y^a_{k₁}) w(Y^b_{k₀}, Y^b_{k₂})) - α r* 𝔼ρ⟨ε_a ε_b F⟩|` is at most
`Lⁿ α² D 𝔼ρ⟨F²⟩^{1/2} 𝔼ρ⟨(R₁₂ - q)²⟩^{1/2} + Kc/√(N+1) 𝔼ρ⟨F²⟩^{1/2}`, with `L`, `c₀` independent
of `φ`, `ρ`, `q`, `t`, `D` (`c₀`), and `Kc` of `n` and `D` only.

Hypotheses, against the book: `1 ≤ D` (the book's standing normalization (5.5); the older
`M/(N+1) ≤ 2` is not needed, `α ≤ 1/4` is derived inside), `c₀ (M/(N+1)) D ≤ 1` (the book's `αD`
small, with all `M` constraints), the Gaussian old rows, `[NeZero ρ]` (the spin law is nonzero so
that the Gibbs law exists).  `φ` is arbitrary real.  Theorem 5.4.3 for the extended deleted system
(the speed bound (5.65) of the interpolating deleted system) is
`exists_integral_integral_sq_empiricalFieldBg_le`, used through
`exists_abs_integral_cavityBg_interp_sub_le`; there is no further hypothesis.

Proof: `exists_abs_sub_pairTripleWeightBg_le` for `g = ε_a ε_b F`, whose square is `F²`. -/
theorem exists_abs_sub_pairTripleKernelBg_le :
    ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) → ∀ n : ℕ,
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {ι : Type*} [Fintype ι], Fintype.card ι = n →
      ∀ {N M : ℕ} {k₀ k₁ k₂ : Fin M} {a b : ι} {J K : Finset (Fin M)},
      J = {k₀, k₁, k₂} → K = Jᶜ → k₀ ≠ k₁ → k₀ ≠ k₂ → k₁ ≠ k₂ → a ≠ b → ∀ (v : ℝ≥0) {α : ℝ},
      α = K.card / ((N : ℝ) + 1) → c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 →
      1 ≤ D →
      ∀ {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {t q φ : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ},
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      ∀ F : (ι → PerceptronSpin N) → ℝ,
      |α ^ 3 * 𝔼νBg⟨F (fun r => (σ r).1.1) * ((((σ a).1.1.2 : ℤˣ) : ℝ) * (((σ b).1.1.2 : ℤˣ) : ℝ) *
            (w (cavityFieldVecBg J t q φ φ p.1 p.2 (σ a) k₀)
                (cavityFieldVecBg J t q φ φ p.1 p.2 (σ a) k₁) *
              w (cavityFieldVecBg J t q φ φ p.1 p.2 (σ b) k₀)
                (cavityFieldVecBg J t q φ φ p.1 p.2 (σ b) k₂)))⟩[
            p, σ; ρ, ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J, t, q, φ, φ,
            (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] -
        α * rStar[q, γ] * 𝔼ρ⟨((((σ a).1.2 : ℤ) : ℝ) * (((σ b).1.2 : ℤ) : ℝ)) *
            F (fun r => (σ r).1)⟩[p, σ; ρ, ι,
            fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
            (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]| ≤
        L ^ n * α ^ 2 * D *
          √(𝔼ρ⟨F (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
              fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
              (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
                gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) *
          √(𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
              fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
              (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
                gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) +
        Kc / √((N : ℝ) + 1) *
          √(𝔼ρ⟨F (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
              fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
              (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
                gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) := by
  obtain ⟨c₀, L, hc₀, hL, H⟩ := exists_abs_sub_pairTripleWeightBg_le
  refine ⟨c₀, L, hc₀, hL, fun {u w w₁ w₂ w₁₁ w₁₂ w₂₂ D} hu hsymm n => ?_⟩
  obtain ⟨Kc, hKc, Hn⟩ := H hu hsymm n
  refine ⟨Kc, hKc, ?_⟩
  intro ι _ hcard N M k₀ k₁ k₂ a b J K hJ hK h01 h02 h12 hab v α hα hc hD1 ρ _ _ t q φ ht hq
    γ hγ F
  have h := Hn hcard hJ h01 h02 h12 hab v (hK ▸ hα) hc hD1 (ρ := ρ) (φ := φ) ht hq hγ
    fun s => (((s a).2 : ℤ) : ℝ) * (((s b).2 : ℤ) : ℝ) * F s
  have hsq (x y : ℤˣ) (z : ℝ) : (((x : ℤ) : ℝ) * ((y : ℤ) : ℝ) * z) ^ 2 = z ^ 2 := by
    simp only [mul_pow, Int.cast_units_sq, one_mul]
  have hC (x y W : ℝ) (s : ι → PerceptronSpin N) : W * (x * y * F s) = F s * (x * y * W) := by ring
  simp only [hsq, hC] at h
  exact h

/-- **The triple kernel at the background angle 0.** For `φ = 0` the average of the pair kernel in
the extended cavity is the smart-path average of `pairTripleKernel`. -/
private theorem integral_cavityBg_zero_pairTripleKernel_eq {ι : Type*} [Fintype ι] {N M : ℕ}
    (V : (Fin M → ℝ) → ℝ) (w : ℝ → ℝ → ℝ) (J : Finset (Fin M)) (t q : ℝ)
    (F : (ι → PerceptronSpin N) → ℝ) (k₀ k₁ k₂ : Fin M) (a b : ι)
    {P : Measure (SmartPathDisorder N M)} [IsProbabilityMeasure P] :
    𝔼νBg⟨F (fun r => (σ r).1.1) * ((((σ a).1.1.2 : ℤˣ) : ℝ) * (((σ b).1.1.2 : ℤˣ) : ℝ) *
        (w (cavityFieldVecBg J t q 0 0 p.1 p.2 (σ a) k₀)
            (cavityFieldVecBg J t q 0 0 p.1 p.2 (σ a) k₁) *
          w (cavityFieldVecBg J t q 0 0 p.1 p.2 (σ b) k₀)
            (cavityFieldVecBg J t q 0 0 p.1 p.2 (σ b) k₂)))⟩[p, σ; Measure.count, ι, V, J, t, q,
        0, 0, P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      𝔼ᴿ⟨F (fun r => (σ r).1) * pairTripleKernel w t ω k₀ k₁ k₂ (σ a) (σ b)⟩[ω, σ; ι, V, t, P] := by
  have hE (p : SmartPathDisorder N M × (Fin M → ℝ)) :
      cavityFieldEnergyBg V J t q 0 0 p.1 p.2 = cavityFieldEnergy V J t q 0 p.1 p.2 :=
    funext fun x => (cavityFieldEnergy_eq_bg _ _ t q 0 p.1 p.2 x).symm
  have hF (p : SmartPathDisorder N M × (Fin M → ℝ)) (a : SmartPathState N M × (Fin M → ℝ))
      (k : Fin M) : cavityFieldVecBg J t q 0 0 p.1 p.2 a k = smartPathField t p.1 a.1 k :=
    (congrFun (cavityFieldVec_eq_bg J t q 0 p.1 p.2 a).symm k).trans
      (congrFun (cavityFieldVec_zero J t q p.1 p.2 a) k)
  simp only [hE, hF, pairTripleKernel_def]
  exact integral_integral_pi_tilted_cavityFieldEnergy_zero_eq (R := ι) V J t q (P := P)
    fun ω a' => F (fun r => (a' r).1) * ((((a' a).1.2 : ℤˣ) : ℝ) * (((a' b).1.2 : ℤˣ) : ℝ) *
      (w (smartPathField t ω (a' a) k₀) (smartPathField t ω (a' a) k₁) *
        w (smartPathField t ω (a' b) k₀) (smartPathField t ω (a' b) k₂)))

/-- **Proposition 5.5.2 (5.77), in the form needed for Corollary 5.5.3.**  For `n` replicas
(`ι` of cardinality `n`), two distinct replicas `a ≠ b`, three distinct constraints `k₀, k₁, k₂`
with `K = {k₀, k₁, k₂}ᶜ`, the fixed point `γ` of (5.46) for `α = |K|/(N+1)` and `r* = rStar[q, γ]`
(5.67),
`|α³ C_{a,b} - α r* ν_t(ε_a ε_b F)| ≤ Lⁿ α² D ν_t(F²)^{1/2} ν_t((R₁₂-q)²)^{1/2}
  + Kc/√(N+1) ν_t(F²)^{1/2}`,
where `C_{a,b} = ν_t(F ε_a ε_b w(S_{k₀}^a, S_{k₁}^a) w(S_{k₀}^b, S_{k₂}^b))` is the book's `C_{1,2}`
(5.21) (`pairTripleKernel`).  Two deviations from the book: the error carries `Kc/√(N+1)` (the
square root is the correct bookkeeping of (5.69)/(5.70)), and `α³ C` appears in place of
`α A_{1,2}`, because (5.22) is available in this form only for the whole pair combination.
Hypotheses, against the book: the density condition `c₀ (M/(N+1)) D ≤ 1` on all `M` constraints,
`1 ≤ D` (the book's standing normalization (5.5); it replaces the older `M/(N+1) ≤ 2`, `α ≤ 1/4`
is derived inside the Bg statement), and the Gaussian old rows.
Proof: the case `φ = 0`, `ρ` the counting measure of `exists_abs_sub_pairTripleKernelBg_le`; the
cavity at `φ = 0` is the smart-path cavity (`cavityFieldVec_eq_bg`, `cavityFieldEnergy_eq_bg`),
the effective energy is `V` (`bgEff_zero`), and the averages are identified by
`integral_integral_pi_tilted_cavityFieldEnergy_zero_eq` and
`integral_integral_pi_tilted_smartPathFieldEnergy_zero_angle`. -/
theorem exists_abs_sub_pairTripleKernel_le :
    ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) → ∀ n : ℕ,
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {ι : Type*} [Fintype ι], Fintype.card ι = n →
      ∀ {N M : ℕ} {k₀ k₁ k₂ : Fin M} {a b : ι} {J K : Finset (Fin M)},
      J = {k₀, k₁, k₂} → K = Jᶜ → k₀ ≠ k₁ → k₀ ≠ k₂ → k₁ ≠ k₂ → a ≠ b → ∀ (v : ℝ≥0) {α : ℝ},
      α = K.card / ((N : ℝ) + 1) → c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 →
      1 ≤ D → ∀ {t q : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
      ∀ {γ : ℝ → ℝ},
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      ∀ F : (ι → PerceptronSpin N) → ℝ,
      |α ^ 3 * 𝔼ᴿ⟨F (fun r => (σ r).1) * pairTripleKernel w t ω k₀ k₁ k₂ (σ a) (σ b)⟩[ω, σ; ι,
            pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
            smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v] -
        α * rStar[q, γ] * 𝔼ᴿ⟨((((σ a).1.2 : ℤ) : ℝ) * (((σ b).1.2 : ℤ) : ℝ)) *
            F (fun r => (σ r).1)⟩[ω, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
            smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v]| ≤
        L ^ n * α ^ 2 * D *
          √(𝔼ᴿ⟨F (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
            smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v]) *
          √(𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
            smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v]) +
        Kc / √((N : ℝ) + 1) *
          √(𝔼ᴿ⟨F (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
            smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v]) := by
  obtain ⟨c₀, L, hc₀, hL, H⟩ := exists_abs_sub_pairTripleKernelBg_le
  refine ⟨c₀, L, hc₀, hL, fun {u w w₁ w₂ w₁₁ w₁₂ w₂₂ D} hu hsymm n => ?_⟩
  obtain ⟨Kc, hKc, Hn⟩ := H hu hsymm n
  refine ⟨Kc, hKc, ?_⟩
  intro ι _ hcard N M k₀ k₁ k₂ a b J K hJ hK h01 h02 h12 hab v α hα hc hD1 t q ht hq γ hγ F
  have h := Hn hcard hJ hK h01 h02 h12 hab v hα hc hD1 (ρ := Measure.count) (t := t) (q := q)
    (φ := 0) ht hq hγ F
  obtain ⟨Pold, hPold⟩ : ∃ Pold : Measure (Fin M → Fin N → ℝ),
      Pold = Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1 := ⟨_, rfl⟩
  rw [← hPold] at h ⊢
  have : IsProbabilityMeasure Pold := by rw [hPold]; infer_instance
  have hA := integral_cavityBg_zero_pairTripleKernel_eq (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) w J
    t q F k₀ k₁ k₂ a b (P := smartPathDisorder Pold v)
  have hS : 𝔼ρ⟨((((σ a).1.2 : ℤ) : ℝ) * (((σ b).1.2 : ℤ) : ℝ)) *
            F (fun r => (σ r).1)⟩[p, σ; Measure.count, ι,
            fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, 0, z], t,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      𝔼ᴿ⟨((((σ a).1.2 : ℤ) : ℝ) * (((σ b).1.2 : ℤ) : ℝ)) * F (fun r => (σ r).1)⟩[ω, σ; ι,
        pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t, smartPathDisorder Pold v] :=
    integral_integral_pi_tilted_smartPathFieldEnergy_zero_angle (ρ := Measure.count)
      (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q t
      (fun _ τ => ((((τ a).1.2 : ℤ) : ℝ) * (((τ b).1.2 : ℤ) : ℝ)) * F (fun r => (τ r).1))
      (smartPathDisorder Pold v)
  have hF2 : 𝔼ρ⟨F (fun r => (σ r).1) ^ 2⟩[p, σ; Measure.count, ι,
              fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, 0, z], t,
              (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      𝔼ᴿ⟨F (fun r => (σ r).1) ^ 2⟩[ω, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
        smartPathDisorder Pold v] :=
    integral_integral_pi_tilted_smartPathFieldEnergy_zero_angle (ρ := Measure.count)
      (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q t (fun _ τ => F (fun r => (τ r).1) ^ 2)
      (smartPathDisorder Pold v)
  have hR : 𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; Measure.count, Fin 2,
              fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, 0, z], t,
              (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
        smartPathDisorder Pold v] :=
    integral_integral_pi_tilted_smartPathFieldEnergy_zero_angle (ρ := Measure.count)
      (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q t (fun ω τ => R₁₂[N, τ, q] ^ 2)
      (smartPathDisorder Pold v)
  rw [hA, hS, hF2, hR] at h
  exact h

end SpinGlasses
