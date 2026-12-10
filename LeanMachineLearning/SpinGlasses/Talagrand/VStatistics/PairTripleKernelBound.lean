/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceBase
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceCavity
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceTriple

/-!
# Proposition 5.5.2: the pair-triple kernel against `r* ν_t(ε_a ε_b F)`

Talagrand, *Spin Glasses* Vol. I, Section 5.5, Proposition 5.5.2, (5.77).  For `n` replicas, two
distinct replicas `a ≠ b`, three distinct constraints `k₀, k₁, k₂`, `K = {k₀, k₁, k₂}ᶜ` and the
fixed point `γ` of (5.46) for `α = |K|/(N+1)`, the quantity `α³ C_{a,b}` of (5.21) is within
`Lⁿ α² D ν_t(F²)^{1/2} ν_t((R₁₂ - q)²)^{1/2} + Kc/√(N+1) ν_t(F²)^{1/2}` of `α r* ν_t(ε_a ε_b F)`.

* `SpinGlasses.abs_sub_le_of_five_five_two_chain_aux`,
  `SpinGlasses.abs_sub_le_of_five_five_two_chain`: the real-number bookkeeping chaining (5.70),
  (5.69), (5.37), (5.35);
* `SpinGlasses.const_step_five_five_two`, `SpinGlasses.mul_step_five_five_two`: constants;
* `SpinGlasses.exists_abs_sub_pairTripleKernel_le`: **(5.77)**, assembled from
  `exists_abs_sub_integral_cavity_le_of_card` (5.69),
  `exists_abs_sub_integral_cavity_pairTriple_le_of_card` (5.70),
  `exists_abs_sub_cavity_pairTripleWeight_le` (5.37 integrated) and
  `exists_abs_sub_cavity_spin_le` (5.35 integrated).

The book has the error `K/N`; the correct bookkeeping of (5.69)/(5.70) gives `K/√N` (plan §10).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

/-- Real-number bookkeeping behind Proposition 5.5.2: chain (5.70), (5.69), (5.37), (5.35). -/
theorem abs_sub_le_of_five_five_two_chain_aux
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


/-- Real-number bookkeeping behind Proposition 5.5.2, with the errors written as `K / √(N+1)` and
`K / (N+1)` (`sr = √(N+1)`, `m = N+1`); the four error constants of (5.70), (5.69), (5.37), (5.35)
are each bounded by a common one. -/
theorem abs_sub_le_of_five_five_two_chain {α D rs a sr m e A B Ad Bd C E X0 Y0 Yd : ℝ}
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
  have h := abs_sub_le_of_five_five_two_chain_aux (s := 1 / sr) (s2 := 1 / m) hα0 hα2 hD hαD haD
    ha0 hrs0 hrs (by positivity) (one_div_le_one_div_of_le hsr hsm) he hA hB hBd0 hAd hBd hL1 hK1
    hL2 hK2 (by rw [e1] at h70'; exact h70') (by rw [e1] at h69'; exact h69')
    (by rw [e2] at h37'; exact h37') (by rw [e2] at h35'; exact h35')
  rw [e1]
  exact h

/-- Constant bookkeeping for Proposition 5.5.2: for `n ≥ 1`,
`2 Lₘ₂ⁿ + 2 (e⁶ⁿ)² Lₘ₁ⁿ ≤ (2 Lₘ₂ + 2 e¹² Lₘ₁)ⁿ`. -/
theorem const_step_five_five_two {Lm1 Lm2 : ℝ} (hLm1 : 0 ≤ Lm1) (hLm2 : 0 ≤ Lm2) {n : ℕ}
    (hn : 1 ≤ n) :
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

/-- Final multiplication step of Proposition 5.5.2. -/
theorem mul_step_five_five_two {c L α D A B : ℝ} (hc : c ≤ L) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hB : 0 ≤ B) : c * α ^ 2 * D * (A * B) ≤ L * α ^ 2 * D * A * B := by
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (sq_nonneg α)) hD) (mul_nonneg hA hB)
  linarith [this, show L * α ^ 2 * D * (A * B) = L * α ^ 2 * D * A * B by ring]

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
Hypotheses: the density condition `c₀ (M/(N+1)) D ≤ 1` on all `M` constraints (the repo's Prop 5.5.1
form), `M/(N+1) ≤ 2`, and the Gaussian old rows (so that the exchangeability and Gaussian-IBP
hypotheses of Prop 5.5.1 hold).
Proof: `α³ C - α r* E = α [(C' - X₀) + (X₀ - r* Y_d) + r*(Y_d - Y₀) + r*(Y₀ - E)]` with `X₀`
the cavity average of `α² B₀ g` at `s = π/2`, `Y₀` that of `g = ε_a ε_b F` and `Y_d` the deleted
average: the four brackets are (5.37) (`exists_abs_sub_cavity_pairTripleWeight_le`), (5.70), (5.69),
(5.35) (`exists_abs_sub_cavity_spin_le`); deleted moments are compared with `ν_t` by
`sqrt_integral_deleted_le`; real bookkeeping is `abs_sub_le_of_five_five_two_chain`. -/
theorem exists_abs_sub_pairTripleKernel_le :
    ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) → ∀ n : ℕ,
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {ι : Type*} [Fintype ι], Fintype.card ι = n →
      ∀ {N M : ℕ} {k₀ k₁ k₂ : Fin M} {a b : ι} {J K : Finset (Fin M)},
      J = {k₀, k₁, k₂} → K = Jᶜ → k₀ ≠ k₁ → k₀ ≠ k₂ → k₁ ≠ k₂ → a ≠ b → ∀ (v : ℝ≥0) {α : ℝ},
      α = K.card / ((N : ℝ) + 1) → c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 →
      (M : ℝ) / ((N : ℝ) + 1) ≤ 2 → ∀ {t q : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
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
  obtain ⟨c1, L1, hc1, hL1, H69⟩ := exists_abs_sub_integral_cavity_le_of_card
  obtain ⟨c2, L2, hc2, hL2, H70⟩ := exists_abs_sub_integral_cavity_pairTriple_le_of_card
  obtain ⟨L3, hL3, H37⟩ := exists_abs_sub_cavity_pairTripleWeight_le
  obtain ⟨L4, hL4, H35⟩ := exists_abs_sub_cavity_spin_le
  obtain ⟨Lm1, hLm1, hL1m, hL2m⟩ : ∃ Lm : ℝ, 0 ≤ Lm ∧ L1 ≤ Lm ∧ L2 ≤ Lm :=
    ⟨max L1 L2, hL1.trans (le_max_left _ _), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨Lm2, hLm2, hL3m, hL4m⟩ : ∃ Lm : ℝ, 0 ≤ Lm ∧ L3 ≤ Lm ∧ L4 ≤ Lm :=
    ⟨max L3 L4, hL3.trans (le_max_left _ _), le_max_left _ _, le_max_right _ _⟩
  refine ⟨max (max c1 c2) 1, 2 * Lm2 + 2 * Real.exp 12 * Lm1,
    lt_of_lt_of_le one_pos (le_max_right _ _),
    add_nonneg (mul_nonneg two_pos.le hLm2)
      (mul_nonneg (mul_nonneg two_pos.le (Real.exp_pos _).le) hLm1), ?_⟩
  intro u w w₁ w₂ w₁₁ w₁₂ w₂₂ D hu hsymm n
  have hP := hu.toPairPotential
  obtain ⟨K1, hK1, H69n⟩ := H69 hP hsymm n
  obtain ⟨K2, hK2, H70n⟩ := H70 hP hsymm n
  obtain ⟨K3, hK3, H37n⟩ := H37 hu n
  obtain ⟨K4, hK4, H35n⟩ := H35 hP n
  obtain ⟨Km, hKm, hK1m, hK2m, hK3m, hK4m⟩ : ∃ Km : ℝ, 0 ≤ Km ∧ K1 ≤ Km ∧ K2 ≤ Km ∧ K3 ≤ Km ∧
      K4 ≤ Km :=
    ⟨max (max K1 K2) (max K3 K4), hK1.trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨(10 * Km + 4 * Km * Real.exp (6 * n)), by positivity, ?_⟩
  intro ι _ hcard N M k₀ k₁ k₂ a b J K hJ hK h01 h02 h12 hab v α hα hc hM t q ht hq γ hγm hγ F
  have hD : 0 ≤ D := hP.D_nonneg
  have hn2 : 2 ≤ n := by
    rw [← hcard]
    exact Fintype.one_lt_card_iff.2 ⟨a, b, hab⟩
  have hJcard : J.card = 3 := by
    rw [hJ]; exact Finset.card_eq_three.2 ⟨k₀, k₁, k₂, h01, h02, h12, rfl⟩
  have huK : Finset.univ \ K = J := by rw [hK]; simp
  have hKM : (K.card : ℝ) ≤ M := by
    exact_mod_cast (Finset.card_le_univ K).trans_eq (by simp)
  have hm0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  obtain ⟨aM, haMdef⟩ : ∃ aM : ℝ, aM = (M : ℝ) / ((N : ℝ) + 1) := ⟨_, rfl⟩
  rw [← haMdef] at hc hM
  have haM0 : 0 ≤ aM := by rw [haMdef]; positivity
  have hc0 : 1 ≤ max (max c1 c2) 1 := le_max_right _ _
  have haD : aM * D ≤ 1 := (le_mul_of_one_le_left (mul_nonneg haM0 hD) hc0).trans hc
  have hc1' : c1 * (aM * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
      (mul_nonneg haM0 hD)).trans hc
  have hc2' : c2 * (aM * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
      (mul_nonneg haM0 hD)).trans hc
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hαa : α ≤ aM := by
    rw [hα, haMdef]; exact div_le_div_of_nonneg_right hKM hm0.le
  have hα2 : α ≤ 2 := hαa.trans hM
  have hαD : α * D ≤ 1 := (mul_le_mul_of_nonneg_right hαa hD).trans haD
  obtain ⟨Pold, hPold⟩ : ∃ Pold : Measure (Fin M → Fin N → ℝ),
      Pold = Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1 := ⟨_, rfl⟩
  rw [← hPold]
  have : IsProbabilityMeasure Pold := by rw [hPold]; infer_instance
  have hperm : ∀ π : Equiv.Perm (Fin M), (∀ k ∈ K, π k ∈ K) →
      Pold.map (fun g l => g (π l)) = Pold := fun π _ => by
    rw [hPold]; exact gaussianRows_map_perm π
  have hcoordK : ∀ k ∈ K, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
      (fun g τ => update g k (update (g k) i τ)) := fun k _ i => by
    rw [hPold]; exact isStdGaussianCoord_gaussianRows k i
  have hcoordJ : ∀ k ∈ J, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
      (fun g τ => update g k (update (g k) i τ)) := fun k _ i => by
    rw [hPold]; exact isStdGaussianCoord_gaussianRows k i
  have hint : ∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold := fun k i => by
    rw [hPold]; exact integrable_gaussianRows_entry k i
  have hε : ∀ x : ℤˣ, (((x : ℤ) : ℝ)) ^ 2 = 1 := fun x => by
    rcases Int.units_eq_one_or x with rfl | rfl <;> simp
  obtain ⟨g, hg⟩ : ∃ g : (ι → PerceptronSpin N) → ℝ,
      ∀ s, g s = (((s a).2 : ℤ) : ℝ) * (((s b).2 : ℤ) : ℝ) * F s := ⟨_, fun _ => rfl⟩
  have hsq : ∀ s, g s ^ 2 = F s ^ 2 := fun s => by
    rw [hg]
    calc _ = ((((s a).2 : ℤ) : ℝ)) ^ 2 * ((((s b).2 : ℤ) : ℝ)) ^ 2 * F s ^ 2 := by ring
      _ = _ := by rw [hε, hε]; ring
  have : IsProbabilityMeasure (smartPathDisorder Pold v) := by
    rw [smartPathDisorder_eq]; infer_instance
  have haD' : (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1 := by rw [← haMdef]; exact haD
  have hc1'' : c1 * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 := by rw [← haMdef]; exact hc1'
  have hc2'' : c2 * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 := by rw [← haMdef]; exact hc2'
  have h69 := H69n hcard hK (by rw [hJcard]) hperm hcoordK hint v hα hc1'' ht hq hγm hγ g
  have h70 := H70n hcard hJ hK h01 h02 h12 hab hperm hcoordK hint v hα hc2'' ht hq hγm hγ g
  have h37 := H37n (k₀ := k₀) (k₁ := k₁) (k₂ := k₂) (a := a) (b := b) hcard
    (by rw [hJ]; exact Finset.card_le_three) hcoordJ hint v ht hq haD' (lam := α ^ 2)
    (by positivity) g
  have h35 := H35n hcard (J := J) (by rw [hJcard]) hcoordJ hint v ht hq haD' g
  have hz : 𝔼ν⟨α ^ 2 * pairTripleWeight w J t q 0 k₀ k₁ k₂ a b p σ * g (fun r => (σ r).1.1)⟩[
        p, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, J, t, q, 0,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      α ^ 2 * 𝔼ᴿ⟨F (fun r => (σ r).1) * pairTripleKernel w t ω k₀ k₁ k₂ (σ a) (σ b)⟩[ω, σ; ι,
        pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t, smartPathDisorder Pold v] := by
    simpa only [hg] using integral_cavity_pairTripleWeight_zero_eq w
      (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) J k₀ k₁ k₂ a b t q (α ^ 2)
      (P := smartPathDisorder Pold v) F
  have hz0 := integral_cavity_zero_eq_nu (ι := ι) (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) J t q
    (P := smartPathDisorder Pold v) g
  rw [hz] at h37
  rw [hz0] at h35
  simp only [hsq] at h37 h35 h69 h70
  rw [← haMdef] at h35
  have hθ : Measurable fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2 := by fun_prop
  have hum : ∀ x, Measurable (u · x) := fun x => (hP.lipschitzWith_fst x).continuous.measurable
  have hrs := integral_sq_integral_tilted_le (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
    (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (M := |α| * D) (g := deriv γ)
    (mul_nonneg (abs_nonneg _) hD)
    (fun x => abs_deriv_le_of_tiltedFieldOperator_fixedPoint_pairPotential hP hum hθ hγm hγ x) γ
  rw [abs_of_nonneg hα0] at hrs
  have hexp : ∀ r : ℕ, r ≤ n → Real.exp (r * (|1 / ((N : ℝ) + 1)| *
      ((Finset.univ \ K).card : ℝ) * M * D)) ≤ Real.exp (6 * n) := by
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
  have hdA := sqrt_integral_deleted_le (R := ι) hP (1 / ((N : ℝ) + 1)) K t v (Pold := Pold)
    (fun s => F s ^ 2) (fun s => sq_nonneg _)
  have hdB := sqrt_integral_deleted_le (R := Fin 2) hP (1 / ((N : ℝ) + 1)) K t v (Pold := Pold)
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
  have key := abs_sub_le_of_five_five_two_chain (α := α) (D := D) (a := aM)
    (sr := √((N : ℝ) + 1)) (m := (N : ℝ) + 1) (e := Real.exp (6 * n)) (L1 := Lm1 ^ n)
    (K1 := Km) (L2 := Lm2 ^ n) (K2 := Km) hα0 hα2 hD hαD haD haM0 hrs.1
    (by simpa using hrs.2) (Real.sqrt_pos.2 hm0) hsm (Real.exp_pos _).le (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hAd hBd (pow_nonneg hLm1 _) hKm
    (pow_nonneg hLm2 _) hKm (pow_le_pow_left₀ hL2 hL2m n) hK2m (pow_le_pow_left₀ hL1 hL1m n) hK1m
    (pow_le_pow_left₀ hL3 hL3m n) hK3m (pow_le_pow_left₀ hL4 hL4m n) hK4m h70 h69 h37 h35
  have hE : 𝔼ᴿ⟨((((σ a).1.2 : ℤ) : ℝ) * (((σ b).1.2 : ℤ) : ℝ)) * F (fun r => (σ r).1)⟩[ω, σ; ι,
      pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t, smartPathDisorder Pold v] =
      𝔼ᴿ⟨g (fun r => (σ r).1)⟩[ω, σ; ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
        smartPathDisorder Pold v] := by simp only [hg]
  rw [hE]
  have hrw : ∀ C0 rs E0 : ℝ, α ^ 3 * C0 - α * rs * E0 = α * (α ^ 2 * C0) - α * rs * E0 :=
    fun _ _ _ => by ring
  rw [hrw]
  refine key.trans (add_le_add ?_ le_rfl)
  exact mul_step_five_five_two (const_step_five_five_two hLm1 hLm2 (by omega))
    hD (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end SpinGlasses
