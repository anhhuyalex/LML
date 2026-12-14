/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityBgNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityInterpolationBound
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceBase
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceCavity
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceTriple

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
  with a background angle `φ` and a spin law `ρ`, assembled from
  `exists_abs_integral_cavityBg_interp_sub_le` ((5.69), (5.70), via Theorem 5.4.3 for the extended
  deleted system), `exists_abs_sub_cavityBg_pairTripleWeight_le` (5.37 integrated) and
  `exists_abs_sub_cavityBg_spin_le` (5.35 integrated);
* `SpinGlasses.exists_abs_sub_pairTripleKernel_le`: **(5.77)** for the smart path, the case
  `φ = 0`, `ρ` the counting measure.

The book has the error `K/N`; the correct bookkeeping of (5.69)/(5.70) gives `K/√N` (plan §10).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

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
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite f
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
  have hAB : 0 ≤ A * B := mul_nonneg hA hB
  -- the bound `T1` on the `(5.69)`/`(5.70)` errors in terms of the full-system moments
  have hT1 : L1 * (α * D) * Ad * Bd + K1 * s * Ad ≤
      (e ^ 2 * L1) * (α * D) * (A * B) + (K1 * e) * s * A := by
    have h1 : Ad * Bd ≤ (e * A) * (e * B) := mul_le_mul hAd hBd hBd0 (by positivity)
    have h2 : L1 * (α * D) * Ad * Bd = L1 * (α * D) * (Ad * Bd) := by ring
    have hs0 : 0 ≤ s := hs2.trans hs
    calc L1 * (α * D) * Ad * Bd + K1 * s * Ad
        ≤ L1 * (α * D) * ((e * A) * (e * B)) + K1 * s * (e * A) := by
          rw [h2]
          gcongr
      _ = _ := by ring
  have hid : α * C - α * rs * E = α * ((C - X0) + (X0 - rs * Yd) +
      rs * (Yd - Y0) + rs * (Y0 - E)) := by ring
  set T1 := (e ^ 2 * L1) * (α * D) * (A * B) + (K1 * e) * s * A with hT1def
  have h37' : |C - X0| ≤ α ^ 2 * (L2 * D ^ 2 * A * B + K2 * s2 * A) := by
    rwa [abs_sub_comm]
  have h69' : |Yd - Y0| ≤ T1 := by rw [abs_sub_comm]; exact h69.trans hT1
  have hp1 := h37'
  have hp2 : |X0 - rs * Yd| ≤ T1 := h70.trans hT1
  have hp3 : |rs * (Yd - Y0)| ≤ rs * T1 := by
    rw [abs_mul, abs_of_nonneg hrs0]
    exact mul_le_mul_of_nonneg_left h69' hrs0
  have hp4 : |rs * (Y0 - E)| ≤ rs * (L2 * (a * D) ^ 2 * A * B + K2 * s2 * A) := by
    rw [abs_mul, abs_of_nonneg hrs0]
    exact mul_le_mul_of_nonneg_left h35 hrs0
  have hsum : |α * C - α * rs * E| ≤
      α * (α ^ 2 * (L2 * D ^ 2 * A * B + K2 * s2 * A) + T1 + rs * T1 +
        rs * (L2 * (a * D) ^ 2 * A * B + K2 * s2 * A)) := by
    rw [hid, abs_mul, abs_of_nonneg hα0]
    refine mul_le_mul_of_nonneg_left ?_ hα0
    have e1 := abs_add_le (C - X0) (X0 - rs * Yd)
    have e2 := abs_add_le (C - X0 + (X0 - rs * Yd)) (rs * (Yd - Y0))
    have e3 := abs_add_le (C - X0 + (X0 - rs * Yd) + rs * (Yd - Y0)) (rs * (Y0 - E))
    linarith
  refine hsum.trans ?_
  -- final polynomial bookkeeping
  have hαD2 : α * D * (α * D) ≤ α * D := mul_le_of_le_one_left (by positivity) hαD
  have hs0 : 0 ≤ s := hs2.trans hs
  have hα2' : α ^ 2 ≤ 4 := by nlinarith
  have hAs : s2 * A ≤ s * A := mul_le_mul_of_nonneg_right hs hA
  have hkey1 : α * (α ^ 2 * (L2 * D ^ 2 * A * B)) ≤ L2 * α ^ 2 * D * (A * B) := by
    have : α * (α ^ 2 * (L2 * D ^ 2 * A * B)) = (L2 * α ^ 2 * D * (A * B)) * (α * D) := by ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) hαD
  have hkey2 : α * (rs * (L2 * (a * D) ^ 2 * A * B)) ≤ L2 * α ^ 2 * D * (A * B) := by
    have h1 : α * (rs * (L2 * (a * D) ^ 2 * A * B)) ≤
        α * ((α * D) ^ 2 * (L2 * (a * D) ^ 2 * A * B)) := by
      gcongr
    have h2 : α * ((α * D) ^ 2 * (L2 * (a * D) ^ 2 * A * B)) =
        (L2 * α ^ 2 * D * (A * B)) * ((α * D) * (a * D) ^ 2) := by ring
    rw [h2] at h1
    refine h1.trans (mul_le_of_le_one_right (by positivity) ?_)
    calc (α * D) * (a * D) ^ 2 ≤ 1 * 1 :=
          mul_le_mul hαD (pow_le_one₀ (by positivity) haD) (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hkey3 : α * ((1 + rs) * ((e ^ 2 * L1) * (α * D) * (A * B))) ≤
      2 * (e ^ 2 * L1) * α ^ 2 * D * (A * B) := by
    have : α * ((1 + rs) * ((e ^ 2 * L1) * (α * D) * (A * B))) =
        (1 + rs) * ((e ^ 2 * L1) * α ^ 2 * D * (A * B)) := by ring
    rw [this]
    have h12 : (1 + rs) ≤ 2 := by linarith
    have hX : 0 ≤ (e ^ 2 * L1) * α ^ 2 * D * (A * B) := by positivity
    calc (1 + rs) * ((e ^ 2 * L1) * α ^ 2 * D * (A * B))
        ≤ 2 * ((e ^ 2 * L1) * α ^ 2 * D * (A * B)) := mul_le_mul_of_nonneg_right h12 hX
      _ = _ := by ring
  have hkey4 : α * (α ^ 2 * (K2 * s2 * A) + (1 + rs) * ((K1 * e) * s * A) +
      rs * (K2 * s2 * A)) ≤ (10 * K2 + 4 * K1 * e) * s * A := by
    have hZ : 0 ≤ K2 * s * A := by positivity
    have hW : 0 ≤ (K1 * e) * s * A := by positivity
    have hx0 : 0 ≤ K2 * s2 * A := by positivity
    have hxZ : K2 * s2 * A ≤ K2 * s * A := by
      have := mul_le_mul_of_nonneg_left hAs hK2
      calc K2 * s2 * A = K2 * (s2 * A) := by ring
        _ ≤ K2 * (s * A) := this
        _ = K2 * s * A := by ring
    have h1 : α ^ 2 * (K2 * s2 * A) ≤ 4 * (K2 * s * A) :=
      mul_le_mul hα2' hxZ hx0 (by norm_num)
    have h2 : (1 + rs) * ((K1 * e) * s * A) ≤ 2 * ((K1 * e) * s * A) :=
      mul_le_mul_of_nonneg_right (by linarith) hW
    have h3 : rs * (K2 * s2 * A) ≤ K2 * s * A :=
      (mul_le_of_le_one_left hx0 hrs1).trans hxZ
    have hsum' : α ^ 2 * (K2 * s2 * A) + (1 + rs) * ((K1 * e) * s * A) + rs * (K2 * s2 * A) ≤
        5 * (K2 * s * A) + 2 * ((K1 * e) * s * A) := by linarith
    calc α * (α ^ 2 * (K2 * s2 * A) + (1 + rs) * ((K1 * e) * s * A) + rs * (K2 * s2 * A))
        ≤ 2 * (5 * (K2 * s * A) + 2 * ((K1 * e) * s * A)) :=
          mul_le_mul hα2 hsum' (by positivity) (by norm_num)
      _ = _ := by ring
  have hexp : α * (α ^ 2 * (L2 * D ^ 2 * A * B + K2 * s2 * A) + T1 + rs * T1 +
        rs * (L2 * (a * D) ^ 2 * A * B + K2 * s2 * A)) =
      α * (α ^ 2 * (L2 * D ^ 2 * A * B)) + α * (rs * (L2 * (a * D) ^ 2 * A * B)) +
      α * ((1 + rs) * ((e ^ 2 * L1) * (α * D) * (A * B))) +
      α * (α ^ 2 * (K2 * s2 * A) + (1 + rs) * ((K1 * e) * s * A) + rs * (K2 * s2 * A)) := by
    rw [hT1def]; ring
  rw [hexp]
  linarith [hkey1, hkey2, hkey3, hkey4]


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
    rw [← Real.exp_nat_mul 12 n, ← Real.exp_nat_mul (6 * n) 2]; congr 1; push_cast; ring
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

Proof: `α³ C - α r* E = α [(C' - X₀) + (X₀ - r* Y_d) + r*(Y_d - Y₀) + r*(Y₀ - E)]`, with the
four brackets
(5.37), (5.70), (5.69), (5.35) in their background-angle forms
(`exists_abs_sub_cavityBg_pairTripleWeight_le`, `exists_abs_integral_cavityBg_interp_sub_le`
with the endpoints `integral_integral_pi_tilted_interp_zero_pairTripleBg`,
`…_spinBg`, and `exists_abs_sub_cavityBg_spin_le`), the deleted moments compared by
`sqrt_integral_bgEff_deleted_le` and the same real bookkeeping. -/
theorem exists_abs_sub_pairTripleKernelBg_le :
    ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) → ∀ n : ℕ,
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {ι : Type*} [Fintype ι], Fintype.card ι = n →
      ∀ {N M : ℕ} {k₀ k₁ k₂ : Fin M} {a b : ι} {J K : Finset (Fin M)},
      J = {k₀, k₁, k₂} → K = Jᶜ → k₀ ≠ k₁ → k₀ ≠ k₂ → k₁ ≠ k₂ → a ≠ b → ∀ (v : ℝ≥0) {α : ℝ},
      α = K.card / ((N : ℝ) + 1) → c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 →
      1 ≤ D →
      ∀ {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {t q φ : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ}, Measurable γ →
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
  obtain ⟨c0, L0, hc0, hL0, H76⟩ :=
    exists_abs_integral_cavityBg_interp_sub_le
  obtain ⟨L3, hL3, H37⟩ := exists_abs_sub_cavityBg_pairTripleWeight_le
  obtain ⟨L4, hL4, H35⟩ := exists_abs_sub_cavityBg_spin_le
  obtain ⟨Lm2, hLm2, hL3m, hL4m⟩ : ∃ Lm : ℝ, 0 ≤ Lm ∧ L3 ≤ Lm ∧ L4 ≤ Lm :=
    ⟨max L3 L4, hL3.trans (le_max_left _ _), le_max_left _ _, le_max_right _ _⟩
  refine ⟨c0, 2 * Lm2 + 2 * Real.exp 12 * L0, lt_of_lt_of_le one_pos hc0,
    add_nonneg (mul_nonneg two_pos.le hLm2)
      (mul_nonneg (mul_nonneg two_pos.le (Real.exp_pos _).le) hL0), ?_⟩
  intro u w w₁ w₂ w₁₁ w₁₂ w₂₂ D hu hsymm n
  have hP := hu.toPairPotential
  obtain ⟨K1, hK1, H76n⟩ := H76 hP hsymm n
  obtain ⟨K3, hK3, H37n⟩ := H37 hu n
  obtain ⟨K4, hK4, H35n⟩ := H35 hP n
  obtain ⟨Km, hKm, hK1m, hK3m, hK4m⟩ : ∃ Km : ℝ, 0 ≤ Km ∧ K1 ≤ Km ∧ K3 ≤ Km ∧ K4 ≤ Km :=
    ⟨max K1 (max K3 K4), hK1.trans (le_max_left _ _),
      le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨(10 * Km + 4 * Km * Real.exp (6 * n)), by positivity, ?_⟩
  intro ι _ hcard N M k₀ k₁ k₂ a b J K hJ hK h01 h02 h12 hab v α hα hc hD1 ρ _ _ t q φ ht hq
    γ hγm hγ F
  subst hK
  have hD : 0 ≤ D := hP.D_nonneg
  have hn2 : 2 ≤ n := by
    rw [← hcard]
    exact Fintype.one_lt_card_iff.2 ⟨a, b, hab⟩
  have hJcard : J.card = 3 := by
    rw [hJ]; exact Finset.card_eq_three.2 ⟨k₀, k₁, k₂, h01, h02, h12, rfl⟩
  have huK : Finset.univ \ Jᶜ = J := by simp
  have hKM : ((Jᶜ).card : ℝ) ≤ M := by
    exact_mod_cast (Finset.card_le_univ (Jᶜ)).trans_eq (by simp)
  have hm0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  obtain ⟨aM, haMdef⟩ : ∃ aM : ℝ, aM = (M : ℝ) / ((N : ℝ) + 1) := ⟨_, rfl⟩
  rw [← haMdef] at hc
  have haM0 : 0 ≤ aM := by rw [haMdef]; positivity
  have haD : aM * D ≤ 1 := (le_mul_of_one_le_left (mul_nonneg haM0 hD) hc0).trans hc
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hαa : α ≤ aM := by
    rw [hα, haMdef]; exact div_le_div_of_nonneg_right hKM hm0.le
  have hαD : α * D ≤ 1 := (mul_le_mul_of_nonneg_right hαa hD).trans haD
  have hα2 : α ≤ 2 := by
    have : α ≤ α * D := le_mul_of_one_le_right hα0 hD1
    linarith
  obtain ⟨Pold, hPold⟩ : ∃ Pold : Measure (Fin M → Fin N → ℝ),
      Pold = Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1 := ⟨_, rfl⟩
  rw [← hPold]
  have : IsProbabilityMeasure Pold := by rw [hPold]; infer_instance
  have hperm : ∀ π : Equiv.Perm (Fin M), (∀ k ∈ Jᶜ, π k ∈ Jᶜ) →
      Pold.map (fun g l => g (π l)) = Pold := fun π _ => by
    rw [hPold]; exact gaussianRows_map_perm π
  have hcoordK : ∀ k ∈ Jᶜ, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
      (fun g τ => update g k (update (g k) i τ)) := fun k _ i => by
    rw [hPold]; exact isStdGaussianCoord_gaussianRows k i
  have hcoordJ : ∀ k ∈ J, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
      (fun g τ => update g k (update (g k) i τ)) := fun k _ i => by
    rw [hPold]; exact isStdGaussianCoord_gaussianRows k i
  have hint : ∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold := fun k i => by
    rw [hPold]; exact integrable_gaussianRows_entry k i
  obtain ⟨g, hg⟩ : ∃ g : (ι → PerceptronSpin N) → ℝ,
      ∀ s, g s = (((s a).2 : ℤ) : ℝ) * (((s b).2 : ℤ) : ℝ) * F s := ⟨_, fun _ => rfl⟩
  have hsq : ∀ s, g s ^ 2 = F s ^ 2 := fun s => by
    rw [hg]
    calc _ = ((((s a).2 : ℤ) : ℝ)) ^ 2 * ((((s b).2 : ℤ) : ℝ)) ^ 2 * F s ^ 2 := by ring
      _ = _ := by rw [units_cast_sq, units_cast_sq]; ring
  have haD' : (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1 := by rw [← haMdef]; exact haD
  have hc' : c0 * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 := by rw [← haMdef]; exact hc
  have hum : Measurable (uncurry u) := hP.measurable_uncurry
  have hγb : ∀ y, |γ y| ≤ α * D := fun y => by
    rw [hγ y]
    exact abs_tiltedFieldOperator_le hα0 hP.abs_le _ y
  -- the four brackets
  have h69 := H76n hcard rfl (by rw [hJcard]) hperm hcoordK hint v hα hc' (ρ := ρ) (φ := φ) ht hq
    hγm hγ (Φ := fun σ _ => g σ) (f := g) (by fun_prop) (fun σ Y => le_rfl)
  have h70 := H76n hcard rfl (by rw [hJcard]) hperm hcoordK hint v hα hc' (ρ := ρ) (φ := φ) ht hq
    hγm hγ (Φ := fun σ Y => α ^ 2 * (w (Y a k₀) (Y a k₁) * w (Y b k₀) (Y b k₂)) * g σ) (f := g)
    (by
      have hm := hP.measurable_partial
      have hY (r : ι) (k : Fin M) : Measurable fun p : (ι → PerceptronSpin N) ×
          (ι → Fin M → ℝ) => p.2 r k := by fun_prop
      exact ((measurable_const.mul (((hm.comp ((hY a k₀).prodMk (hY a k₁))).mul
        (hm.comp ((hY b k₀).prodMk (hY b k₂)))))).mul
          ((measurable_of_finite g).comp measurable_fst)))
    (fun σ Y => by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (abs_sq_mul_mul_le hP.abs_partial_le hαD hα0 _ _ _ _))
  rw [interpFieldEnergy_one] at h69 h70
  have h7 := integral_integral_pi_tilted_interp_zero_spinBg (R := ι) (u := u)
    (c := 1 / ((N : ℝ) + 1)) hum hP.abs_le hγm hγb (ρ := ρ) J t q φ
    (P := smartPathDisorder Pold v) g
  have h3 := integral_integral_pi_tilted_interp_zero_pairTripleBg (c := 1 / ((N : ℝ) + 1))
    hP hγm hγ (J := J) (k₀ := k₀) (k₁ := k₁) (k₂ := k₂) (by rw [hJ]; simp) (by rw [hJ]; simp)
    (by rw [hJ]; simp) h01 h02 h12 hab t φ (ρ := ρ) (P := smartPathDisorder Pold v) g
  rw [h7] at h69
  rw [h3] at h70
  have h37 := H37n (k₀ := k₀) (k₁ := k₁) (k₂ := k₂) (a := a) (b := b) hcard
    (by rw [hJ]; exact Finset.card_le_three) (fun k hk i => hcoordJ k hk i) (fun k _ i => hint k i)
    v (ρ := ρ) (φ := φ) ht hq haD' (lam := α ^ 2) (by positivity) g
  have h35 := H35n hcard (J := J) (by rw [hJcard]) hcoordJ (fun k _ i => hint k i) v (ρ := ρ)
    (φ := φ) ht hq haD' g
  have hpairm := hP.toField (M := M) (1 / ((N : ℝ) + 1))
  have hz0 := integral_integral_pi_tilted_cavityFieldEnergyBg_self_marginal_spin (R := ι) (ρ := ρ)
    hpairm.measurable (fun S => hpairm.le S) J t q φ
    ((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) g
  have hCn : 𝔼νBg⟨α ^ 2 * (w (cavityFieldVecBg J t q φ φ p.1 p.2 (σ a) k₀)
              (cavityFieldVecBg J t q φ φ p.1 p.2 (σ a) k₁) *
            w (cavityFieldVecBg J t q φ φ p.1 p.2 (σ b) k₀)
              (cavityFieldVecBg J t q φ φ p.1 p.2 (σ b) k₂)) *
          g (fun r => (σ r).1.1)⟩[p, σ; ρ, ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J,
          t, q, φ, φ,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      α ^ 2 * 𝔼νBg⟨F (fun r => (σ r).1.1) * ((((σ a).1.1.2 : ℤˣ) : ℝ) * (((σ b).1.1.2 : ℤˣ) : ℝ) *
            (w (cavityFieldVecBg J t q φ φ p.1 p.2 (σ a) k₀)
                (cavityFieldVecBg J t q φ φ p.1 p.2 (σ a) k₁) *
              w (cavityFieldVecBg J t q φ φ p.1 p.2 (σ b) k₀)
                (cavityFieldVecBg J t q φ φ p.1 p.2 (σ b) k₂)))⟩[
            p, σ; ρ, ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J, t, q, φ, φ,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [hg]
    ring
  rw [hCn] at h37
  rw [hz0] at h35
  simp only [hsq] at h37 h35 h69 h70
  have hθ : Measurable fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2 := by fun_prop
  have hrs := integral_sq_integral_tilted_le (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
    (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (M := |α| * D) (g := deriv γ)
    (fun x => abs_deriv_le_of_tiltedFieldOperator_fixedPoint_pairPotential hP hθ hγm hγ x) γ
  rw [abs_of_nonneg hα0] at hrs
  have hexp : ∀ r : ℕ, r ≤ n → Real.exp (r * (|1 / ((N : ℝ) + 1)| *
      ((Finset.univ \ Jᶜ).card : ℝ) * M * D)) ≤ Real.exp (6 * n) := by
    intro r hr
    rw [huK, hJcard]
    refine Real.exp_le_exp.2 ?_
    rw [abs_of_pos (by positivity)]
    have e : 1 / ((N : ℝ) + 1) * ((3 : ℕ) : ℝ) * M * D = 3 * (aM * D) := by
      rw [haMdef]; push_cast; ring
    rw [e]
    have hr' : (r : ℝ) ≤ n := by exact_mod_cast hr
    have hn0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    calc (r : ℝ) * (3 * (aM * D)) ≤ r * (3 * 1) := by gcongr
      _ ≤ 6 * n := by linarith
  have hdA := sqrt_integral_bgEff_deleted_le (R := ι) hP (1 / ((N : ℝ) + 1)) (Jᶜ) t q φ (ρ := ρ)
    (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (fun s => F s ^ 2) (fun s => sq_nonneg _)
  have hdB := sqrt_integral_bgEff_deleted_le (R := Fin 2) hP (1 / ((N : ℝ) + 1)) (Jᶜ) t q φ
    (ρ := ρ) (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (fun s => (((∑ i, (((s 0).1 i : ℤ) : ℝ) * (((s 1).1 i : ℤ) : ℝ)) +
      (((s 0).2 : ℤ) : ℝ) * (((s 1).2 : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) ^ 2)
    (fun s => sq_nonneg _)
  beta_reduce at hdA hdB
  have hAd := hdA.trans (mul_le_mul_of_nonneg_right (hexp (Fintype.card ι) hcard.le)
    (Real.sqrt_nonneg _))
  have hBd := hdB.trans (mul_le_mul_of_nonneg_right
    (hexp (Fintype.card (Fin 2)) (by simpa using hn2)) (Real.sqrt_nonneg _))
  have hsm : √((N : ℝ) + 1) ≤ (N : ℝ) + 1 := by
    refine Real.sqrt_le_iff.2 ⟨hm0.le, ?_⟩
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hD0 : 0 < D := lt_of_lt_of_le one_pos hD1
  have haD1 : 1 / D * D = 1 := by field_simp
  have key := abs_mul_sub_mul_mul_le_of_approx_chain_div (α := α) (D := D) (a := 1 / D)
    (sr := √((N : ℝ) + 1)) (m := (N : ℝ) + 1) (e := Real.exp (6 * n)) (L1 := L0 ^ n)
    (K1 := Km) (L2 := Lm2 ^ n) (K2 := Km) hα0 hα2 hD hαD (by rw [haD1]) (by positivity) hrs.1
    (by simpa using hrs.2) (Real.sqrt_pos.2 hm0) hsm (Real.exp_pos _).le (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hAd hBd (pow_nonneg hL0 _) hKm
    (pow_nonneg hLm2 _) hKm le_rfl hK1m le_rfl hK1m (pow_le_pow_left₀ hL3 hL3m n) hK3m
    (pow_le_pow_left₀ hL4 hL4m n) hK4m h70 h69 h37
    (by simp only [haD1, one_pow, mul_one]; exact h35)
  have hE : 𝔼ρ⟨((((σ a).1.2 : ℤ) : ℝ) * (((σ b).1.2 : ℤ) : ℝ)) * F (fun r => (σ r).1)⟩[p, σ; ρ, ι,
      fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
      (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      𝔼ρ⟨g (fun r => (σ r).1)⟩[p, σ; ρ, ι,
        fun z => bgEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, φ, z], t,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] := by
    simp only [hg]
  rw [hE]
  have hrw : ∀ C0 rs E0 : ℝ, α ^ 3 * C0 - α * rs * E0 = α * (α ^ 2 * C0) - α * rs * E0 :=
    fun _ _ _ => by ring
  rw [hrw]
  refine key.trans (add_le_add ?_ le_rfl)
  exact mul_sq_mul_mul_le_of_le (two_mul_pow_add_two_mul_exp_sq_mul_pow_le_pow hL0 hLm2 (by omega))
    hD (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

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
      ∀ {γ : ℝ → ℝ}, Measurable γ →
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
  intro ι _ hcard N M k₀ k₁ k₂ a b J K hJ hK h01 h02 h12 hab v α hα hc hD1 t q ht hq γ hγm hγ F
  have h := Hn hcard hJ hK h01 h02 h12 hab v hα hc hD1 (ρ := Measure.count) (t := t) (q := q)
    (φ := 0) ht hq hγm hγ F
  obtain ⟨Pold, hPold⟩ : ∃ Pold : Measure (Fin M → Fin N → ℝ),
      Pold = Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1 := ⟨_, rfl⟩
  rw [← hPold] at h ⊢
  have : IsProbabilityMeasure Pold := by rw [hPold]; infer_instance
  have hE : ∀ p : SmartPathDisorder N M × (Fin M → ℝ),
      cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) J t q 0 0 p.1 p.2 =
        cavityFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) J t q 0 p.1 p.2 := fun p =>
    funext fun x => (cavityFieldEnergy_eq_bg _ _ t q 0 p.1 p.2 x).symm
  have hF : ∀ (p : SmartPathDisorder N M × (Fin M → ℝ)) (a : SmartPathState N M × (Fin M → ℝ))
      (k : Fin M), cavityFieldVecBg J t q 0 0 p.1 p.2 a k = smartPathField t p.1 a.1 k :=
    fun p a k => (congrFun (cavityFieldVec_eq_bg J t q 0 p.1 p.2 a).symm k).trans
      (congrFun (cavityFieldVec_zero J t q p.1 p.2 a) k)
  have hA : 𝔼νBg⟨F (fun r => (σ r).1.1) * ((((σ a).1.1.2 : ℤˣ) : ℝ) * (((σ b).1.1.2 : ℤˣ) : ℝ) *
            (w (cavityFieldVecBg J t q 0 0 p.1 p.2 (σ a) k₀)
                (cavityFieldVecBg J t q 0 0 p.1 p.2 (σ a) k₁) *
              w (cavityFieldVecBg J t q 0 0 p.1 p.2 (σ b) k₀)
                (cavityFieldVecBg J t q 0 0 p.1 p.2 (σ b) k₂)))⟩[
            p, σ; Measure.count, ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J, t, q, 0, 0,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      𝔼ᴿ⟨F (fun r => (σ r).1) * pairTripleKernel w t ω k₀ k₁ k₂ (σ a) (σ b)⟩[ω, σ; ι,
        pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t, smartPathDisorder Pold v] := by
    have h0 := integral_integral_pi_tilted_cavityFieldEnergy_zero_eq (R := ι)
      (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) J t q (P := smartPathDisorder Pold v)
      (fun ω a' => F (fun r => (a' r).1) * ((((a' a).1.2 : ℤˣ) : ℝ) * (((a' b).1.2 : ℤˣ) : ℝ) *
        (w (smartPathField t ω (a' a) k₀) (smartPathField t ω (a' a) k₁) *
          w (smartPathField t ω (a' b) k₀) (smartPathField t ω (a' b) k₂))))
    simp only [hE, hF]
    refine Eq.trans ?_ ((h0.trans ?_))
    · rfl
    · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      simp only [pairTripleKernel_def]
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
