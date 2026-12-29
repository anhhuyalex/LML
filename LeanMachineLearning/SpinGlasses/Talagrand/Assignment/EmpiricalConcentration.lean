/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.FiniteSizeConcentration
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LintegralAverage
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpiricalAverage
import LeanMachineLearning.ForMathlib.Topology.Instances.ENNReal.Lemmas
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.EmpiricalMeasures
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Empirical
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpirical
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
import LeanMachineLearning.ForMathlib.Probability.Distributions.ExpNegUniformMoments
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.MatrixExchangeability

/-!
# Empirical-measure concentration for the assignment problem (Talagrand, Section 7.5)

We formalize Section 7.5 of Talagrand's *Mean Field Models for Spin Glasses* (Volume I),
culminating in Theorem 7.5.1: for `α > 0`, sufficiently small `β ≤ β(α)` and column numbers `M(N)`
with `(1 + α / 2) N + 3 ≤ M(N) ≤ (1 + α) N` for large `N` (the book takes `M(N) = ⌊N(1 + α)⌋`),
the empirical measures `μ_N = M⁻¹ ∑_{j ≤ M} δ_{u_{N,M}(j)}` and
`ν_N = N⁻¹ ∑_{i ≤ N} δ_{w_{N,M}(i)}` concentrate around the deterministic laws `μ'_N` and `ν'_N`
in the quadratic transport cost `Δ`:
* `∫⁻ a, Δ(μ_N a, μ'_N) ∂P_N → 0`,
* `∫⁻ a, Δ(ν_N a, ν'_N) ∂P_N → 0`.

The estimates for a matrix of fixed size, with explicit constants, are in
`LeanMachineLearning/SpinGlasses/Talagrand/Assignment/FiniteSizeConcentration.lean`. The notation
for the four measures is in
`LeanMachineLearning/SpinGlasses/Talagrand/Assignment/EmpiricalMeasures.lean`.

## Main statements

1. **Corollary 7.5.6:** `tendsto_lintegral_transportCost_empirical_u_bar` and
   `tendsto_lintegral_transportCost_empirical_w_bar_trunc`, obtained from the Lipschitz bounds
   `integral_sq_empirical_sub_bar_u_le_uniformCost` and
   `integral_sq_empirical_sub_bar_w_le_uniformCost` via the generic tent-function partition bound
   `tendsto_lintegral_transportCost_edist_sq_of_tendsto_integral_sq`.
2. **Lemma 7.5.4 and Corollary 7.5.5 for every continuous function, as in the book:**
   `eventually_abs_integral_mul_sub_bar_u_le` (7.66) and
   `tendsto_integral_sq_integral_empirical_u_sub_bar_u` (7.68), with the truncated row versions
   `eventually_abs_integral_mul_sub_bar_w_trunc_le` and
   `tendsto_integral_sq_integral_empirical_w_sub_bar_w_trunc`. They are deduced from
   Corollary 7.5.6, so they are not used in its proof.
3. **Propositions 7.5.9 and 7.5.10:** `limsup_lintegral_transportCost_empirical_u_le` and
   `limsup_lintegral_transportCost_empirical_w_le`, via the merged permutation coupling
   `ae_transportCost_edist_sq_map_le_of_perm_invariant`, Lemma 7.5.3, Lemma 7.5.11, and
   the truncation estimate `transportCost_edist_sq_map_min_le` (7.80).
4. **Theorem 7.5.1:** `tendsto_lintegral_transportCost_empirical_u_and_w`, combining
   Propositions 7.5.9 and 7.5.10 with `eq_zero_of_le_mul_self`. Here `β ≤ min (α / 80) 1` and
   `384 (K₁ + K₂) β < 1`, with constants `K₁`, `K₂` that depend only on `α`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.5.
-/

@[expose] public section

open TauCeti.Probability

open TauCeti

open Finset MeasureTheory ProbabilityTheory Real Filter Topology
open scoped EmbeddingSum SpinGlasses.Assignment ENNReal

namespace SpinGlasses

/-! ### Section 1: Corollary 7.5.6 -/

section Corollary756

/-- **Size conditions for large `N`.** Let `M(N) = ⌊N(1 + α)⌋` with `α > 0`, and let `β > 0`. Then
eventually `1 ≤ β N`, `2 ≤ N`, `N + 2 ≤ M(N) ≤ (1 + α) N`, `α N / 2 + 3 ≤ M(N) - N`, and
`(M(N) - N) / M(N)` is at least `min α 1 / 4`. -/
theorem eventually_natFloor_mul_one_add_sizes {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) :
    ∀ᶠ N : ℕ in atTop,
      1 ≤ β * (N : ℝ) ∧ 2 ≤ N ∧ N + 2 ≤ ⌊(N : ℝ) * (1 + α)⌋₊ ∧
      (⌊(N : ℝ) * (1 + α)⌋₊ : ℝ) ≤ (1 + α) * N ∧
      α * (N : ℝ) / 2 + 3 ≤ (⌊(N : ℝ) * (1 + α)⌋₊ - N : ℕ) ∧
      min α 1 / 4 ≤ ((⌊(N : ℝ) * (1 + α)⌋₊ - N : ℕ) : ℝ) / (⌊(N : ℝ) * (1 + α)⌋₊ : ℝ) := by
  have h : ∀ {c : ℝ}, 0 < c → Tendsto (fun N : ℕ => c * (N : ℝ)) atTop atTop := fun hc =>
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  filter_upwards [(h hβ0).eventually_ge_atTop 1, eventually_ge_atTop 2,
    (h hα).eventually_ge_atTop 8] with N hγ hN2 hαN
  have hM_le : (⌊(N : ℝ) * (1 + α)⌋₊ : ℝ) ≤ (1 + α) * N :=
    (Nat.floor_le (by positivity)).trans_eq (mul_comm _ _)
  have hM_gt : (N : ℝ) * (1 + α) - 1 < (⌊(N : ℝ) * (1 + α)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  have hMN : N + 2 ≤ ⌊(N : ℝ) * (1 + α)⌋₊ := by
    have : ((N + 2 : ℕ) : ℝ) ≤ (⌊(N : ℝ) * (1 + α)⌋₊ : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hgap : α * (N : ℝ) / 2 + 3 ≤ (⌊(N : ℝ) * (1 + α)⌋₊ - N : ℕ) := by
    rw [Nat.cast_sub (by omega)]; linarith
  refine ⟨hγ, hN2, hMN, hM_le, hgap, ?_⟩
  rw [le_div_iff₀ (Nat.cast_pos.2 (by omega))]
  have hmin : min α 1 * (1 + α) ≤ 2 * α := by
    rw [mul_one_add]
    linarith [min_le_left α 1, mul_le_mul_of_nonneg_right (min_le_right α 1) hα.le]
  calc min α 1 / 4 * (⌊(N : ℝ) * (1 + α)⌋₊ : ℝ)
      ≤ min α 1 / 4 * ((1 + α) * N) := by gcongr
    _ = min α 1 * (1 + α) * (N / 4) := by ring
    _ ≤ 2 * α * (N / 4) := by gcongr
    _ ≤ (⌊(N : ℝ) * (1 + α)⌋₊ - N : ℕ) := by linarith

/-- For `α > 0` the number of columns `⌊N(1 + α)⌋` is eventually at least `(1 + α / 2) N + 3`. -/
theorem eventually_mul_add_three_le_natFloor_mul_one_add {α : ℝ} (hα : 0 < α) :
    ∀ᶠ N : ℕ in atTop, (1 + α / 2) * N + 3 ≤ (⌊(N : ℝ) * (1 + α)⌋₊ : ℝ) := by
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hα).eventually_ge_atTop 8] with N hN
  linarith [Nat.sub_one_lt_floor ((N : ℝ) * (1 + α))]

/-- If `M N ≥ (1 + α / 2) N + 3` for large `N`, then eventually `1 ≤ β N`, `2 ≤ N`, `N + 2 ≤ M N`
and `α N / 2 + 3 ≤ M N - N`. -/
theorem eventually_sizes_of_le {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) {M : ℕ → ℕ}
    (hM : ∀ᶠ N : ℕ in atTop, (1 + α / 2) * N + 3 ≤ M N) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ β * (N : ℝ) ∧ 2 ≤ N ∧ N + 2 ≤ M N ∧
      α * (N : ℝ) / 2 + 3 ≤ (M N - N : ℕ) := by
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hβ0).eventually_ge_atTop 1,
    eventually_ge_atTop 2, hM] with N hγ hN2 hMN
  have hαN : 0 ≤ α * N := by positivity
  have hle : N + 2 ≤ M N := by
    have : ((N + 2 : ℕ) : ℝ) ≤ M N := by push_cast; linarith
    exact_mod_cast this
  refine ⟨hγ, hN2, hle, ?_⟩
  rw [Nat.cast_sub (by omega)]
  linarith

/-- If `M N ≥ (1 + α / 2) N + 3` for large `N`, then `M N → ∞`. -/
private lemma tendsto_atTop_of_eventually_le {α : ℝ} (hα : 0 < α) {M : ℕ → ℕ}
    (hM : ∀ᶠ N : ℕ in atTop, (1 + α / 2) * N + 3 ≤ M N) : Tendsto M atTop atTop :=
  tendsto_atTop_mono' _ ((eventually_sizes_of_le hα one_pos hM).mono fun N h =>
    (by omega : N ≤ M N)) tendsto_id

/-- For `β ≤ α / 80` the gap `s = α N / 2` satisfies the condition `24 γ ≤ s` with `γ = β N`. -/
private lemma twentyfour_mul_natCast_le {α β : ℝ} (hα : 0 < α) (hβ : β ≤ α / 80) (N : ℕ) :
    24 * (β * (N : ℝ)) ≤ α * (N : ℝ) / 2 := by
  linarith [mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α := ℝ) N),
    mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) N)]

private lemma ae_ratios_mem_Icc (N M : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ᵐ a ∂weightMatrixLaw[Fin N, Fin M, γ], (∀ j, colRatio[a](univ, univ, j) ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ᵐ c ∂(Measure.pi fun _ : Fin N => weightLaw[γ]),
        (1 + ∑ k : Fin N, c k * rowRatio[a](univ, univ, k))⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
  refine (ae_forall_forall_pos_weightMatrixLaw hγ).mono fun a ha =>
    ⟨colRatio_mem_Icc ha univ univ, (ae_forall_pos_pi_weightLaw hγ).mono fun c hc => ?_⟩
  have h : 0 ≤ ∑ k, c k * rowRatio[a](univ, univ, k) :=
    sum_nonneg fun k _ => mul_nonneg (hc k).le (rowRatio_nonneg ha univ univ k)
  exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩

private lemma ae_min_ratios_mem_Icc (N M : ℕ) {γ b : ℝ} (hγ : 0 ≤ γ) (hb : 0 ≤ b) :
    ∀ᵐ a ∂weightMatrixLaw[Fin N, Fin M, γ],
      (∀ i, min (rowRatio[a](univ, univ, i)) b ∈ Set.Icc 0 b) ∧
      ∀ᵐ r ∂(Measure.pi fun _ : Fin M => weightLaw[γ]),
        min (∑ j : Fin M, r j * colRatio[a](univ, univ, j))⁻¹ b ∈ Set.Icc 0 b := by
  refine (ae_forall_forall_pos_weightMatrixLaw hγ).mono fun a ha =>
    ⟨fun i => ⟨le_min (rowRatio_nonneg ha univ univ i) hb, min_le_right _ _⟩,
      (ae_forall_pos_pi_weightLaw hγ).mono fun r hr => ⟨le_min ?_ hb, min_le_right _ _⟩⟩
  exact inv_nonneg.2 (sum_nonneg fun j _ =>
    mul_nonneg (hr j).le (colRatio_mem_Icc ha univ univ j).1)

/-- **Corollary 7.5.6 for `μ_N`, with a measurable upper envelope.**
For `α > 0` and `0 < β ≤ α / 80`, if `M(N) ≥ (1 + α / 2) N + 3` for large `N`, and
`γ(N) = β N`,
there exist measurable functions `g_N ≥ Δ(μ_N, μ̄_N)` a.e. (eventually) with `∫⁻ g_N ∂P_N → 0`. -/
theorem exists_measurable_ge_empirical_u_bar {α β : ℝ} (hβ0 : 0 < β)
    (hβ : β ≤ α / 80) {M : ℕ → ℕ}
    (hM : ∀ᶠ N : ℕ in atTop, (1 + α / 2) * N + 3 ≤ M N) :
    ∃ g : ∀ N, (Fin N → Fin (M N) → ℝ) → ℝ≥0∞,
      (∀ N, Measurable (g N)) ∧
      (∀ᶠ N in atTop, ∀ᵐ a ∂weightMatrixLaw[Fin N, Fin (M N), β * N],
        transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) colRatioEmpirical[a]
          ((Measure.pi fun _ : Fin N => weightLaw[β * N]).map fun c =>
            (1 + ∑ k, c k * rowRatio[a](Finset.univ, Finset.univ, k))⁻¹) ≤ g N a) ∧
      Tendsto (fun N => ∫⁻ a, g N a ∂weightMatrixLaw[Fin N, Fin (M N), β * N]) atTop (𝓝 0) := by
  have hα : 0 < α := by linarith
  let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
  let Q (N : ℕ) := Measure.pi fun _ : Fin N => weightLaw[β * N]
  have hfloor := tendsto_atTop_of_eventually_le hα hM
  have hae := fun N : ℕ => ae_ratios_mem_Icc N (M N) (γ := β * N) (by positivity)
  have hsizes := eventually_sizes_of_le hα hβ0 hM
  refine exists_measurable_ge_empirical_map_of_tendsto_integral_sq (P := P) (Q := Q) (K := M)
    (X := fun N a j => colRatio[a](Finset.univ, Finset.univ, j))
    (Y := fun N a c => (1 + ∑ k : Fin N, c k * rowRatio[a](Finset.univ, Finset.univ, k))⁻¹)
    zero_lt_one (hsizes.mono fun N h => (Nat.succ_pos _).trans_le h.2.2.1)
    (fun _ => measurable_colRatio _ _) (fun _ => by fun_prop)
    (fun N => (hae N).mono fun _ h => h.1) (fun N => (hae N).mono fun _ h => h.2)
    fun {f K} hfK hf01 => ?_
  let Cw := 6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6
  have hinv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  let D := 8 * (1 / (2 * β) + 1 / β ^ 2) * Cw / α
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt (D * (N : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using (hinv.const_mul D).sqrt
  have hMinv : Tendsto (fun N => (M N : ℝ)⁻¹) atTop (𝓝 0) := hinv.comp hfloor
  have hupper := hMinv.add (hsqrt.const_mul (2 * (K : ℝ) + 2 * K))
  rw [mul_zero, add_zero] at hupper
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
    hupper
  filter_upwards [hsizes] with N ⟨hγ, hN2, hMN, hs⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have heq : 4 * ((N : ℝ) / (2 * (β * N)) + (N / (β * N)) ^ 2) * (Cw / (α * N / 2)) =
      D * (N : ℝ)⁻¹ := by dsimp only [D]; field_simp; ring
  have hs' : α * (N : ℝ) / 2 + 2 ≤ (((univ : Finset (Fin (M N))).card - 2) -
      ((univ : Finset (Fin N)).card - 1) : ℕ) := by
    have hcard : #(univ : Finset (Fin (M N))) - 2 - (#(univ : Finset (Fin N)) - 1) =
        (M N - N) - 1 := by simp only [card_univ, Fintype.card_fin]; omega
    rw [hcard, Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  rw [← heq]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    integral_sq_empirical_sub_bar_u_le_uniformCost (S := (univ : Finset (Fin N)))
      (T := (univ : Finset (Fin (M N)))) hγ
      (by rw [card_univ, Fintype.card_fin]; omega) hs' (twentyfour_mul_natCast_le hα hβ N) hfK hf01

/-- **Corollary 7.5.6 for the column-ratio empirical measure `μ_N`.**
For `α > 0` and `0 < β ≤ α / 80`, if `M(N) ≥ (1 + α / 2) N + 3` for large `N`, and
`γ(N) = β N`,
`∫⁻ a, Δ(μ_N a, μ̄_N a) ∂P_N → 0` as `N → ∞`. -/
theorem tendsto_lintegral_transportCost_empirical_u_bar {α β : ℝ} (hβ0 : 0 < β)
    (hβ : β ≤ α / 80) {M : ℕ → ℕ}
    (hM : ∀ᶠ N : ℕ in atTop, (1 + α / 2) * N + 3 ≤ M N) :
    Tendsto (fun N => ∫⁻ a, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) colRatioEmpirical[a]
        ((Measure.pi fun _ : Fin N => weightLaw[β * N]).map fun c =>
          (1 + ∑ k, c k * rowRatio[a](Finset.univ, Finset.univ, k))⁻¹)
      ∂weightMatrixLaw[Fin N, Fin (M N), β * N]) atTop (𝓝 0) := by
  have hα : 0 < α := by linarith
  obtain ⟨g, _, hgle, hglim⟩ := exists_measurable_ge_empirical_u_bar hβ0 hβ hM
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hglim
    (Eventually.of_forall fun _ => zero_le) (hgle.mono fun N hN => lintegral_mono_ae hN)

/-- **Truncated Corollary 7.5.6 for `ν_{N,b}`, with a measurable upper envelope.**
For `α > 0`, `0 < β ≤ α / 80`, `b > 0`, if `M(N) ≥ (1 + α / 2) N + 3` for large `N`, and
`γ(N) = β N`,
there exist measurable functions `g_N ≥ Δ(ν_{N,b}, ν̄_{N,b})` a.e. (eventually) with
`∫⁻ g_N ∂P_N → 0`. -/
theorem exists_measurable_ge_empirical_w_bar_trunc {α β b : ℝ}
    (hβ0 : 0 < β) (hβ : β ≤ α / 80) (hb : 0 < b) {M : ℕ → ℕ}
    (hM : ∀ᶠ N : ℕ in atTop, (1 + α / 2) * N + 3 ≤ M N) :
    ∃ g : ∀ N, (Fin N → Fin (M N) → ℝ) → ℝ≥0∞,
      (∀ N, Measurable (g N)) ∧
      (∀ᶠ N in atTop, ∀ᵐ a ∂weightMatrixLaw[Fin N, Fin (M N), β * N],
        transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
          (empiricalFiniteMeasure fun i => min (rowRatio[a](Finset.univ, Finset.univ, i)) b)
          ((Measure.pi fun _ : Fin (M N) => weightLaw[β * N]).map fun r =>
            min (∑ j, r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹ b) ≤ g N a) ∧
      Tendsto (fun N => ∫⁻ a, g N a ∂weightMatrixLaw[Fin N, Fin (M N), β * N]) atTop (𝓝 0) := by
  have hα : 0 < α := by linarith
  let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
  let Q (N : ℕ) := Measure.pi fun _ : Fin (M N) => weightLaw[β * N]
  have hae := fun N : ℕ => ae_min_ratios_mem_Icc N (M N) (γ := β * N) (by positivity) hb.le
  refine exists_measurable_ge_empirical_map_of_tendsto_integral_sq (P := P) (Q := Q)
    (K := fun N => N)
    (X := fun N a i => min (rowRatio[a](Finset.univ, Finset.univ, i)) b)
    (Y := fun N a r =>
      min ((∑ j : Fin (M N), r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹) b)
    hb (eventually_gt_atTop 0) (fun _ i => (measurable_rowRatio _ _ i).min measurable_const)
    (fun _ => by fun_prop)
    (fun N => (hae N).mono fun _ h => h.1) (fun N => (hae N).mono fun _ h => h.2)
    fun {f K} hfK hf01 => ?_
  let Cw := 6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6
  have hinv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt (8 * Cw / α * (N : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using (hinv.const_mul (8 * Cw / α)).sqrt
  have hupper := hinv.add (hsqrt.const_mul (2 * (K : ℝ) + 2 * K))
  rw [mul_zero, add_zero] at hupper
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
    hupper
  filter_upwards [eventually_sizes_of_le hα hβ0 hM] with N ⟨hγ, hN2, hMN, hs⟩
  have heq : 4 * (Cw / (α * (N : ℝ) / 2)) = 8 * Cw / α * (N : ℝ)⁻¹ := by ring
  rw [← heq]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    integral_sq_empirical_sub_bar_w_le_uniformCost (S := (univ : Finset (Fin N)))
      (T := (univ : Finset (Fin (M N)))) hγ (by rwa [card_univ, Fintype.card_fin])
      (by rw [card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
          exact le_trans (by linarith) hs)
      (twentyfour_mul_natCast_le hα hβ N) (b := b) hfK hf01

/-- **Truncated Corollary 7.5.6 for the row-ratio empirical measure `ν_{N,b}`.**
For `α > 0`, `0 < β ≤ α / 80`, `b > 0`, if `M(N) ≥ (1 + α / 2) N + 3` for large `N`, and
`γ(N) = β N`,
`∫⁻ a, Δ(ν_{N,b} a, ν̄_{N,b} a) ∂P_N → 0` as `N → ∞`. -/
theorem tendsto_lintegral_transportCost_empirical_w_bar_trunc {α β b : ℝ}
    (hβ0 : 0 < β) (hβ : β ≤ α / 80) (hb : 0 < b) {M : ℕ → ℕ}
    (hM : ∀ᶠ N : ℕ in atTop, (1 + α / 2) * N + 3 ≤ M N) :
    Tendsto (fun N => ∫⁻ a, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        (empiricalFiniteMeasure fun i => min (rowRatio[a](Finset.univ, Finset.univ, i)) b)
        ((Measure.pi fun _ : Fin (M N) => weightLaw[β * N]).map fun r =>
          min (∑ j, r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹ b)
      ∂weightMatrixLaw[Fin N, Fin (M N), β * N]) atTop (𝓝 0) := by
  have hα : 0 < α := by linarith
  obtain ⟨g, _, hgle, hglim⟩ := exists_measurable_ge_empirical_w_bar_trunc hβ0 hβ hb hM
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hglim
    (Eventually.of_forall fun _ => zero_le) (hgle.mono fun N hN => lintegral_mono_ae hN)

end Corollary756

/-! ### Section 2: Lemma 7.5.4 and Corollary 7.5.5 for continuous test functions -/

section ContinuousTest

section Columns

variable {α β : ℝ} {M : ℕ → ℕ}

private lemma measurable_inv_one_add_sum_mul {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    Measurable fun c : ι → ℝ => (1 + ∑ k, c k * w k)⁻¹ := by fun_prop

/-- **Talagrand, Corollary 7.5.5 (7.68), for continuous test functions.** For `α > 0` and
`0 < β ≤ α / 80`, if `M(N) ≥ (1 + α / 2) N + 3` for large `N`, and the weight scale is
`β N`, let `μ_N` be the
empirical measure of the column ratios and `μ̄_N` the law of `(1 + ∑ k, c k * w(k))⁻¹` for fresh
weights `c`. Then `E (∫ f dμ_N - ∫ f dμ̄_N)² → 0` for every `f` continuous on `[0, 1]`. -/
theorem tendsto_integral_sq_integral_empirical_u_sub_bar_u (hβ0 : 0 < β)
    (hβ : β ≤ α / 80) (hM : ∀ᶠ N : ℕ in atTop, (1 + α / 2) * N + 3 ≤ M N)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    Tendsto (fun N => ∫ a, (∫ x, f x ∂colRatioEmpirical[a] -
        ∫ x, f x ∂((Measure.pi fun _ : Fin N => weightLaw[β * N]).map fun c =>
          (1 + ∑ k, c k * rowRatio[a](Finset.univ, Finset.univ, k))⁻¹)) ^ 2
      ∂weightMatrixLaw[Fin N, Fin (M N), β * N]) atTop (𝓝 0) := by
  have hα : 0 < α := by linarith
  have hae := fun N : ℕ => ae_ratios_mem_Icc N (M N) (γ := β * N) (by positivity)
  exact tendsto_integral_sq_integral_sub_of_continuousOn
    (P := fun N => weightMatrixLaw[Fin N, Fin (M N), β * N])
    (Q := fun N => Measure.pi fun _ : Fin N => weightLaw[β * N])
    (tendsto_atTop_of_eventually_le hα hM) (fun _ _ => measurable_inv_one_add_sum_mul _)
    (Eventually.of_forall fun N => (hae N).mono fun _ h => h.1)
    (Eventually.of_forall fun N => (hae N).mono fun _ h => h.2)
    (tendsto_lintegral_transportCost_empirical_u_bar hβ0 hβ hM) hf

/-- **Talagrand, Lemma 7.5.4 (7.66), for continuous test functions.** In the setting of
`tendsto_integral_sq_integral_empirical_u_sub_bar_u`, the covariance
`E (f(u(j₁)) - ∫ f dμ̄_N) (f(u(j₂)) - ∫ f dμ̄_N)` tends to `0`, uniformly over the pairs of
different columns `j₁`, `j₂`. The book takes the last two columns. -/
theorem eventually_abs_integral_mul_sub_bar_u_le (hβ0 : 0 < β)
    (hβ : β ≤ α / 80) (hM : ∀ᶠ N : ℕ in atTop, (1 + α / 2) * N + 3 ≤ M N)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ j₁ j₂ : Fin (M N), j₁ ≠ j₂ →
      |∫ a, (f (colRatio[a](Finset.univ, Finset.univ, j₁)) -
            ∫ x, f x ∂((Measure.pi fun _ : Fin N => weightLaw[β * N]).map fun c =>
              (1 + ∑ k, c k * rowRatio[a](Finset.univ, Finset.univ, k))⁻¹)) *
          (f (colRatio[a](Finset.univ, Finset.univ, j₂)) -
            ∫ x, f x ∂((Measure.pi fun _ : Fin N => weightLaw[β * N]).map fun c =>
              (1 + ∑ k, c k * rowRatio[a](Finset.univ, Finset.univ, k))⁻¹))
        ∂weightMatrixLaw[Fin N, Fin (M N), β * N]| ≤ ε := by
  have hα : 0 < α := by linarith
  have hae := fun N : ℕ => ae_ratios_mem_Icc N (M N) (γ := β * N) (by positivity)
  refine eventually_abs_integral_mul_sub_le_of_continuousOn
    (P := fun N => weightMatrixLaw[Fin N, Fin (M N), β * N])
    (Q := fun N => Measure.pi fun _ : Fin N => weightLaw[β * N])
    (U := fun N a j => colRatio[a](Finset.univ, Finset.univ, j))
    (tendsto_atTop_of_eventually_le hα hM) zero_le_one (fun _ _ => measurable_inv_one_add_sum_mul _)
    (Eventually.of_forall fun N => (hae N).mono fun _ h => h.1)
    (Eventually.of_forall fun N => (hae N).mono fun _ h => h.2)
    (tendsto_lintegral_transportCost_empirical_u_bar hβ0 hβ hM)
    (fun g hg C hC N j₁ j₂ hj => ?_) hf hε
  have h := integral_sq_average_colRatio_sub_eq (ι := Fin N) (β * N) (S := univ) (T := univ)
    (mem_univ j₁) (mem_univ j₂) hj hg hC
  rw [card_univ, Fintype.card_fin] at h
  exact h

end Columns

section Rows

variable {α β b : ℝ} {M : ℕ → ℕ}

private lemma measurable_min_inv_sum_mul {κ : Type*} [Fintype κ] (u : κ → ℝ) (b : ℝ) :
    Measurable fun r : κ → ℝ => min (∑ j, r j * u j)⁻¹ b := by fun_prop

/-- **Corollary 7.5.5 for the truncated row ratios and continuous test functions.** For `α > 0`,
`0 < β ≤ α / 80` and a truncation level `b > 0`, let `ν_{N,b}` be the empirical measure of the
values `min (w(i)) b` and `ν̄_{N,b}` the law of `min ((∑ j, r j * u(j))⁻¹) b` for fresh weights `r`.
Then `E (∫ f dν_{N,b} - ∫ f dν̄_{N,b})² → 0` for every `f` continuous on `[0, b]`. -/
theorem tendsto_integral_sq_integral_empirical_w_sub_bar_w_trunc (hβ0 : 0 < β)
    (hβ : β ≤ α / 80) (hb : 0 < b)
    (hM : ∀ᶠ N : ℕ in atTop, (1 + α / 2) * N + 3 ≤ M N) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 b)) :
    Tendsto (fun N => ∫ a,
        (∫ x, f x ∂(empiricalFiniteMeasure fun i =>
            min (rowRatio[a](Finset.univ, Finset.univ, i)) b) -
          ∫ x, f x ∂((Measure.pi fun _ : Fin (M N) => weightLaw[β * N]).map fun r =>
            min (∑ j, r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹ b)) ^ 2
      ∂weightMatrixLaw[Fin N, Fin (M N), β * N]) atTop (𝓝 0) := by
  have hα : 0 < α := by linarith
  have hae := fun N : ℕ => ae_min_ratios_mem_Icc N (M N) (γ := β * N) (by positivity) hb.le
  exact tendsto_integral_sq_integral_sub_of_continuousOn
    (P := fun N => weightMatrixLaw[Fin N, Fin (M N), β * N])
    (Q := fun N => Measure.pi fun _ : Fin (M N) => weightLaw[β * N]) tendsto_id
    (fun _ _ => measurable_min_inv_sum_mul _ b)
    (Eventually.of_forall fun N => (hae N).mono fun _ h => h.1)
    (Eventually.of_forall fun N => (hae N).mono fun _ h => h.2)
    (tendsto_lintegral_transportCost_empirical_w_bar_trunc hβ0 hβ hb hM) hf

/-- **Lemma 7.5.4 for the truncated row ratios and continuous test functions.** In the setting of
`tendsto_integral_sq_integral_empirical_w_sub_bar_w_trunc`, the covariance
`E (f(min (w(i₁)) b) - ∫ f dν̄_{N,b}) (f(min (w(i₂)) b) - ∫ f dν̄_{N,b})` tends to `0`, uniformly
over the pairs of different rows `i₁`, `i₂`. -/
theorem eventually_abs_integral_mul_sub_bar_w_trunc_le (hβ0 : 0 < β)
    (hβ : β ≤ α / 80) (hb : 0 < b)
    (hM : ∀ᶠ N : ℕ in atTop, (1 + α / 2) * N + 3 ≤ M N) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 b)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ i₁ i₂ : Fin N, i₁ ≠ i₂ →
      |∫ a, (f (min (rowRatio[a](Finset.univ, Finset.univ, i₁)) b) -
            ∫ x, f x ∂((Measure.pi fun _ : Fin (M N) => weightLaw[β * N]).map fun r =>
              min (∑ j, r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹ b)) *
          (f (min (rowRatio[a](Finset.univ, Finset.univ, i₂)) b) -
            ∫ x, f x ∂((Measure.pi fun _ : Fin (M N) => weightLaw[β * N]).map fun r =>
              min (∑ j, r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹ b))
        ∂weightMatrixLaw[Fin N, Fin (M N), β * N]| ≤ ε := by
  have hα : 0 < α := by linarith
  have hae := fun N : ℕ => ae_min_ratios_mem_Icc N (M N) (γ := β * N) (by positivity) hb.le
  refine eventually_abs_integral_mul_sub_le_of_continuousOn (K := id)
    (P := fun N => weightMatrixLaw[Fin N, Fin (M N), β * N])
    (Q := fun N => Measure.pi fun _ : Fin (M N) => weightLaw[β * N])
    (U := fun N a i => min (rowRatio[a](Finset.univ, Finset.univ, i)) b) tendsto_id hb.le
    (fun _ _ => measurable_min_inv_sum_mul _ b)
    (Eventually.of_forall fun N => (hae N).mono fun _ h => h.1)
    (Eventually.of_forall fun N => (hae N).mono fun _ h => h.2)
    (tendsto_lintegral_transportCost_empirical_w_bar_trunc hβ0 hβ hb hM)
    (fun g hg C hC N i₁ i₂ hi => ?_) hf hε
  have h := integral_sq_average_rowRatio_sub_eq (ι := Fin N) (κ := Fin (M N)) (β * N)
    (S := univ) (T := univ) (mem_univ i₁) (mem_univ i₂) hi
    (hg.comp (measurable_id.min measurable_const)) (f := fun x => g (min x b)) (fun x => hC _)
  rw [card_univ, Fintype.card_fin] at h
  exact h

end Rows

end ContinuousTest

/-! ### Section 3: Propositions 7.5.9, 7.5.10 and Theorem 7.5.1 -/

section Theorem751

/-- **Lemmas 7.5.7 and 7.5.8 at the scale `γ = β N`.** For almost every matrix `a`, the law `μ̄(a)`
is close to its mean law `μ'_N`. -/
theorem ae_transportCost_edist_sq_muBar_muPrime_le {β : ℝ} (hβ0 : 0 < β) {N M : ℕ} (hN : 0 < N) :
    ∀ᵐ a ∂weightMatrixLaw[Fin N, Fin M, β * N],
      transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        ((Measure.pi fun _ : Fin N => weightLaw[β * N]).map fun c =>
          (1 + ∑ k, c k * rowRatio[a](Finset.univ, Finset.univ, k))⁻¹)
        muPrime[Fin N, Fin M, β * N] ≤
      ENNReal.ofReal (1 / (2 * β) + 1 / β ^ 2) *
        ∫⁻ a', transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) rowRatioEmpirical[a]
          rowRatioEmpirical[a'] ∂weightMatrixLaw[Fin N, Fin M, β * N] := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 hN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h := ae_transportCost_edist_sq_map_inv_one_add_muPrime_le (ι := Fin N) (κ := Fin M)
    (mul_pos hβ0 hN0)
  rwa [Fintype.card_fin, show (N : ℝ) / (2 * (β * N)) + (N / (β * N)) ^ 2 =
    1 / (2 * β) + 1 / β ^ 2 by field_simp] at h

/-- **Lemma 7.5.12 at the scale `γ = β N`.** Let `M ≤ N (1 + α)` and `M - N ≥ α N / 2 + 2`. For
almost every matrix `a`, the law `ν̄(a)` is close to its mean law `ν'_N`, with a constant of order
`β³`. -/
theorem ae_transportCost_edist_sq_nuBar_nuPrime_le {α β : ℝ} (hβ0 : 0 < β)
    (hβ : β ≤ α / 80) {N M : ℕ} (hM : (M : ℝ) ≤ (1 + α) * N) (hγ : 1 ≤ β * (N : ℝ))
    (hs : α * (N : ℝ) / 2 + 2 ≤ (M - N : ℕ)) :
    ∀ᵐ a ∂weightMatrixLaw[Fin N, Fin M, β * N],
      transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        ((Measure.pi fun _ : Fin M => weightLaw[β * N]).map fun r =>
          (∑ j, r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹) nuPrime[Fin N, Fin M, β * N] ≤
      ENNReal.ofReal (2 * (2 * exp 1) ^ 4 * (1 + α) * β ^ 3 / (α / 2) ^ 4 +
          80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 4 / (α / 2) ^ 6) *
        ∫⁻ a', transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) colRatioEmpirical[a]
          colRatioEmpirical[a'] ∂weightMatrixLaw[Fin N, Fin M, β * N] := by
  have hα : 0 < α := by linarith
  have hN0 : (N : ℝ) ≠ 0 := fun h => by rw [h, mul_zero] at hγ; linarith
  refine (ae_transportCost_edist_sq_map_inv_sum_nuPrime_le (ι := Fin N) (κ := Fin M) hγ
    (twentyfour_mul_natCast_le hα hβ N)
    (by rwa [Fintype.card_fin, Fintype.card_fin])).mono fun a ha => ha.trans ?_
  gcongr ENNReal.ofReal ?_ * _
  rw [Fintype.card_fin]
  calc 2 * (2 * exp 1) ^ 4 * (M : ℝ) * (β * N) ^ 3 / (α * N / 2) ^ 4 +
        80 * (2 * exp 1) ^ 6 * (M : ℝ) ^ 2 * (β * N) ^ 4 / (α * N / 2) ^ 6
      ≤ 2 * (2 * exp 1) ^ 4 * ((1 + α) * N) * (β * N) ^ 3 / (α * N / 2) ^ 4 +
        80 * (2 * exp 1) ^ 6 * ((1 + α) * N) ^ 2 * (β * N) ^ 4 / (α * N / 2) ^ 6 := by gcongr
    _ = _ := by field_simp

/-- The fourth moment of the law `ν'_N` is at most a constant that depends only on `β / α`. -/
theorem lintegral_enorm_pow_four_nuPrime_natCast_le {α β : ℝ} (hβ0 : 0 < β)
    (hβ : β ≤ α / 80) {N M : ℕ} (hγ : 1 ≤ β * (N : ℝ))
    (hs : α * (N : ℝ) / 2 + 2 ≤ (M - N : ℕ)) :
    ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂nuPrime[Fin N, Fin M, β * N] ≤
      ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) := by
  have hα : 0 < α := by linarith
  have hN0 : (N : ℝ) ≠ 0 := fun h => by rw [h, mul_zero] at hγ; linarith
  refine (lintegral_enorm_rpow_nuPrime_le (ι := Fin N) (κ := Fin M) (s := α * N / 2) hγ four_pos
    (by linarith [twentyfour_mul_natCast_le hα hβ N])
    (by rw [Fintype.card_fin, Fintype.card_fin]; linarith)).trans_eq ?_
  rw [← rpow_natCast _ 4, Nat.cast_ofNat]
  congr 3; field_simp; ring

/-- **Proposition 7.5.9.** For `α > 0` and `0 < β ≤ α / 80`, with
`M(N) ≥ (1 + α / 2) N + 3` for large `N` and `γ(N) = β N`:
1. `limsup_N E Δ(μ_N, μ'_N) ≤ 2 (1 / (2β) + 1 / β²) * limsup_N E Δ(ν_N, ν_N~)`.
2. `limsup_N E Δ(μ_N, μ_N~) ≤ 8 (1 / (2β) + 1 / β²) * limsup_N E Δ(ν_N, ν_N~)`.

The book has `L / β²`, which is the same for bounded `β`. -/
theorem limsup_lintegral_transportCost_empirical_u_le {α β : ℝ} (hβ0 : 0 < β)
    (hβ : β ≤ α / 80) {M : ℕ → ℕ}
    (hM : ∀ᶠ N : ℕ in atTop, (1 + α / 2) * N + 3 ≤ M N) :
    limsup (fun N => ∫⁻ a, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) colRatioEmpirical[a]
        muPrime[Fin N, Fin (M N), β * N] ∂weightMatrixLaw[Fin N, Fin (M N), β * N]) atTop ≤
      ENNReal.ofReal (2 * (1 / (2 * β) + 1 / β ^ 2)) *
        limsup (fun N => ∫⁻ p, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
          rowRatioEmpirical[p.1] rowRatioEmpirical[p.2]
            ∂((weightMatrixLaw[Fin N, Fin (M N), β * N]).prod
              weightMatrixLaw[Fin N, Fin (M N), β * N])) atTop ∧
    limsup (fun N => ∫⁻ p, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
          colRatioEmpirical[p.1] colRatioEmpirical[p.2]
            ∂((weightMatrixLaw[Fin N, Fin (M N), β * N]).prod
              weightMatrixLaw[Fin N, Fin (M N), β * N])) atTop ≤
      ENNReal.ofReal (8 * (1 / (2 * β) + 1 / β ^ 2)) *
        limsup (fun N => ∫⁻ p, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
          rowRatioEmpirical[p.1] rowRatioEmpirical[p.2]
            ∂((weightMatrixLaw[Fin N, Fin (M N), β * N]).prod
              weightMatrixLaw[Fin N, Fin (M N), β * N])) atTop := by
  have hα : 0 < α := by linarith
  let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
  let C := ENNReal.ofReal (1 / (2 * β) + 1 / β ^ 2)
  have hX : ∀ N, Measurable fun (a : Fin N → Fin (M N) → ℝ) i => rowRatio[a](univ, univ, i) :=
    fun N => measurable_pi_iff.2 (measurable_rowRatio univ univ)
  obtain ⟨g, hgm, hgle, hglim⟩ := exists_measurable_ge_empirical_u_bar hβ0 hβ hM
  have hle : ∀ᶠ N in atTop, ∀ᵐ a ∂P N, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
      colRatioEmpirical[a] muPrime[Fin N, Fin (M N), β * N] ≤ 0 + 2 * (g N a + C *
        ∫⁻ a', transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) rowRatioEmpirical[a]
          rowRatioEmpirical[a'] ∂P N) := by
    filter_upwards [hgle, eventually_gt_atTop 0] with N hgN hN
    filter_upwards [hgN, ae_transportCost_edist_sq_muBar_muPrime_le hβ0 hN] with a hga hha
    rw [zero_add]
    exact (transportCost_edist_sq_le_two_mul_add _ _ _).trans
      (mul_le_mul_right (add_le_add hga hha) 2)
  have ⟨h1, h2⟩ := limsup_lintegral_transportCost_and_prod_le_of_copies
    (Eventually.of_forall fun N => inferInstance)
    (fun N => measurable_prod_transportCost_empiricalMeasure (measurable_edist.pow_const 2) (hX N)
      (hX N)) (fun _ => measurable_const) hgm ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top hle
    (Eventually.of_forall fun N => lintegral_zero.le) hglim
  have hc : (2 : ℝ≥0∞) * C = ENNReal.ofReal (2 * (1 / (2 * β) + 1 / β ^ 2)) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hc' : (4 : ℝ≥0∞) * (2 * C) = ENNReal.ofReal (8 * (1 / (2 * β) + 1 / β ^ 2)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← mul_assoc]; norm_num [C]
  rw [hc, add_zero] at h1
  rw [hc', mul_zero, add_zero] at h2
  exact ⟨h1, h2⟩

/-- If `a ≤ B + c / b²` for every `b > 0`, then `a ≤ B`. -/
private theorem le_of_forall_pos_le_add_ofReal_div_sq {a B : ℝ≥0∞} {c : ℝ}
    (h : ∀ b : ℝ, 0 < b → a ≤ B + ENNReal.ofReal (c / b ^ 2)) : a ≤ B := by
  have hlim := (ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := c)).div_atTop
    (tendsto_pow_atTop (α := ℝ) two_ne_zero))).const_add B
  rw [ENNReal.ofReal_zero, add_zero] at hlim
  exact ge_of_tendsto hlim ((eventually_gt_atTop 0).mono h)

/-- Average fourth-moment bound for the empirical row ratios `w_{N, M}(i)` under uniform costs. -/
private theorem lintegral_avg_pow_four_cavityW_le_uniformCost {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ : β ≤ α / 80) {N M : ℕ} (hN : 0 < N) (hγ : 1 ≤ β * (N : ℝ))
    (hs : α * (N : ℝ) / 2 + 2 ≤ (M - N : ℕ)) :
    ∫⁻ a, (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ, i) ^ 4)
        ∂weightMatrixLaw[Fin N, Fin M, β * N] ≤
      ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 hN
  have h := lintegral_inv_card_mul_sum_le (P := weightMatrixLaw[Fin N, Fin M, β * N])
    (F := fun i a => ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ, i) ^ 4))
    (fun i => ((measurable_rowRatio _ _ i).pow_const 4).ennreal_ofReal.aemeasurable) fun i =>
      lintegral_ofReal_pow_four_cavityW_le_uniformCost (s := α * N / 2) hγ (mem_univ i) (by
        have hle : (M - N : ℕ) ≤ M - (N - 1) := by omega
        simp only [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
        linarith [(Nat.cast_le (α := ℝ)).2 hle])
        (by linarith [twentyfour_mul_natCast_le hα hβ N])
  rw [Fintype.card_fin] at h
  refine h.trans_eq ?_
  congr 3; field_simp; ring

/-- The mean of the deterministic part of the bound of
`ae_transportCost_edist_sq_empirical_rowRatio_le`. -/
private lemma lintegral_truncation_error_le {α β b : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ : β ≤ α / 80) (hb : 0 < b) {N M : ℕ} (hN : 0 < N) (hγ : 1 ≤ β * (N : ℝ))
    (hs : α * (N : ℝ) / 2 + 2 ≤ (M - N : ℕ)) :
    ∫⁻ a, 2 * (((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, ENNReal.ofReal
        (rowRatio[a](Finset.univ, Finset.univ, i) ^ 4)) / ENNReal.ofReal (b ^ 2)) +
        4 * ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4 / b ^ 2)
      ∂weightMatrixLaw[Fin N, Fin M, β * N] ≤
      ENNReal.ofReal (6 * (2 * (4 * exp 1 * β / α) ^ 4) / b ^ 2) := by
  have hb2 : (ENNReal.ofReal (b ^ 2))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h6 : ENNReal.ofReal (6 * (2 * (4 * exp 1 * β / α) ^ 4) / b ^ 2) =
      (2 + 4) * ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4 / b ^ 2) := by
    rw [mul_div_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    norm_num
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, h6,
    add_mul]
  simp only [lintegral_const, measure_univ, mul_one, div_eq_mul_inv _ (ENNReal.ofReal (b ^ 2))]
  rw [lintegral_mul_const' _ _ hb2, ENNReal.ofReal_div_of_pos (by positivity), div_eq_mul_inv]
  gcongr
  exact lintegral_avg_pow_four_cavityW_le_uniformCost hα hβ0 hβ hN hγ hs

/-- Truncation error bound for the auxiliary row-ratio law `ν'_N` (Talagrand (7.80)). -/
private theorem transportCost_edist_sq_nuPrime_map_min_le {α β b : ℝ} (hβ0 : 0 < β)
    (hβ : β ≤ α / 80) (hb : 0 < b) {N M : ℕ} (hγ : 1 ≤ β * (N : ℝ))
    (hs : α * (N : ℝ) / 2 + 2 ≤ (M - N : ℕ)) :
    transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) nuPrime[Fin N, Fin M, β * N]
        (nuPrime[Fin N, Fin M, β * N].map (min · b)) ≤
      ENNReal.ofReal ((2 * (4 * exp 1 * β / α) ^ 4) / b ^ 2) := by
  refine (transportCost_edist_sq_map_min_le _ hb).trans ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.div_le_div_right ((lintegral_congr fun x => ?_).trans_le
    (lintegral_enorm_pow_four_nuPrime_natCast_le hβ0 hβ hγ hs)) _
  have h4 : ‖x‖ ^ (4 : ℝ) = x ^ 4 := by
    rw [rpow_ofNat, Real.norm_eq_abs, Even.pow_abs (by decide)]
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_four, h4]

/-- **The chain of Proposition 7.5.10 at a fixed size.** The empirical measure `ν(a)` of the row
ratios is compared with its truncation at `b`, with the law of the truncated
`(∑ j, r j * u(j))⁻¹` for a fresh row `r` (this step has the bound `g a`), with the mean of this
law, and with the law `ν'` without truncation. -/
private theorem ae_transportCost_edist_sq_empirical_rowRatio_le {α β b : ℝ}
    (hβ0 : 0 < β) (hβ : β ≤ α / 80) (hb : 0 < b) {N M : ℕ} (hN : 0 < N)
    (hM : (M : ℝ) ≤ (1 + α) * N) (hγ : 1 ≤ β * (N : ℝ))
    (hs : α * (N : ℝ) / 2 + 2 ≤ (M - N : ℕ)) {g : (Fin N → Fin M → ℝ) → ℝ≥0∞} :
    (∀ᵐ a ∂weightMatrixLaw[Fin N, Fin M, β * N], transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
      (empiricalFiniteMeasure fun i : Fin N => min (rowRatio[a](Finset.univ, Finset.univ, i)) b)
      ((Measure.pi fun _ : Fin M => weightLaw[β * N]).map fun r =>
        min ((∑ j : Fin M, r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹) b) ≤ g a) →
    ∀ᵐ a
      ∂weightMatrixLaw[Fin N, Fin M, β * N],
      transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) rowRatioEmpirical[a]
        nuPrime[Fin N, Fin M, β * N] ≤
      2 * (((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
          ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ, i) ^ 4)) / ENNReal.ofReal (b ^ 2)) +
        4 * ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4 / b ^ 2) +
        8 * (g a + ENNReal.ofReal (2 * (2 * exp 1) ^ 4 * (1 + α) * β ^ 3 / (α / 2) ^ 4 +
          80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 4 / (α / 2) ^ 6) *
          ∫⁻ a', transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
            colRatioEmpirical[a] colRatioEmpirical[a'] ∂weightMatrixLaw[Fin N, Fin M, β * N]) := by
  intro hg
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 hN
  have hmin : Measurable fun x : ℝ => min x b := measurable_id.min measurable_const
  have hlast := (transportCost_edist_sq_comm _ _).trans_le
    (transportCost_edist_sq_nuPrime_map_min_le hβ0 hβ hb hγ hs)
  filter_upwards [hg, ae_transportCost_edist_sq_nuBar_nuPrime_le hβ0 hβ hM hγ hs] with a hga hha
  have hfirst := transportCost_edist_sq_map_min_le rowRatioEmpirical[a] hb
  rw [map_coe_empiricalFiniteMeasure _ hmin,
      lintegral_empiricalFiniteMeasure_of_measurableSingletonClass, Fintype.card_fin] at hfirst
  have hthird := (transportCost_edist_sq_map_le one_ne_zero (LipschitzWith.id.min_const b)
    _ _).trans_eq (by rw [ENNReal.coe_one, one_pow, one_mul]) |>.trans hha
  simp only [id] at hthird
  rw [Measure.map_map hmin (by fun_prop)] at hthird
  rw [mul_add, add_assoc]
  exact (transportCost_edist_sq_le_of_chain _ _ _ _ _).trans (add_le_add
    (mul_le_mul_right hfirst 2) (add_le_add (mul_le_mul_right hlast 4)
      (add_le_add (mul_le_mul_right hga 8) (mul_le_mul_right hthird 8))))

/-- **Proposition 7.5.10 with the error of the truncation at `b`.** -/
private theorem limsup_lintegral_transportCost_empirical_w_le_add {α β b : ℝ} (hα : 0 < α)
    (hβ0 : 0 < β) (hβ : β ≤ α / 80) (hb : 0 < b) {M : ℕ → ℕ}
    (hM : ∀ᶠ N : ℕ in atTop, (1 + α / 2) * N + 3 ≤ M N)
    (hM' : ∀ᶠ N : ℕ in atTop, (M N : ℝ) ≤ (1 + α) * N) :
    limsup (fun N => ∫⁻ a, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) rowRatioEmpirical[a]
        nuPrime[Fin N, Fin (M N), β * N] ∂weightMatrixLaw[Fin N, Fin (M N), β * N]) atTop ≤
      ENNReal.ofReal (8 * (2 * (2 * exp 1) ^ 4 * (1 + α) * β ^ 3 / (α / 2) ^ 4 +
          80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 4 / (α / 2) ^ 6)) *
        limsup (fun N => ∫⁻ p, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
          colRatioEmpirical[p.1] colRatioEmpirical[p.2]
            ∂((weightMatrixLaw[Fin N, Fin (M N), β * N]).prod
              weightMatrixLaw[Fin N, Fin (M N), β * N])) atTop +
        ENNReal.ofReal (6 * (2 * (4 * exp 1 * β / α) ^ 4) / b ^ 2) ∧
    limsup (fun N => ∫⁻ p, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
          rowRatioEmpirical[p.1] rowRatioEmpirical[p.2]
            ∂((weightMatrixLaw[Fin N, Fin (M N), β * N]).prod
              weightMatrixLaw[Fin N, Fin (M N), β * N])) atTop ≤
      ENNReal.ofReal (32 * (2 * (2 * exp 1) ^ 4 * (1 + α) * β ^ 3 / (α / 2) ^ 4 +
          80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 4 / (α / 2) ^ 6)) *
        limsup (fun N => ∫⁻ p, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
          colRatioEmpirical[p.1] colRatioEmpirical[p.2]
            ∂((weightMatrixLaw[Fin N, Fin (M N), β * N]).prod
              weightMatrixLaw[Fin N, Fin (M N), β * N])) atTop +
        ENNReal.ofReal (24 * (2 * (4 * exp 1 * β / α) ^ 4) / b ^ 2) := by
  let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
  let Cν : ℝ := 2 * (2 * exp 1) ^ 4 * (1 + α) * β ^ 3 / (α / 2) ^ 4 +
          80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 4 / (α / 2) ^ 6
  have hX : ∀ N, Measurable fun (a : Fin N → Fin (M N) → ℝ) j => colRatio[a](univ, univ, j) :=
    fun N => measurable_pi_iff.2 (measurable_colRatio univ univ)
  obtain ⟨g, hgm, hgle, hglim⟩ := exists_measurable_ge_empirical_w_bar_trunc hβ0 hβ hb hM
  have hsizes := (eventually_sizes_of_le hα hβ0 hM).and hM'
  have hle := hsizes.mp (hgle.mono fun N hgN ⟨⟨hγ, hN2, _, hs⟩, hM⟩ =>
    ae_transportCost_edist_sq_empirical_rowRatio_le hβ0 hβ hb (by omega) hM hγ (by linarith) hgN)
  have hA : ∀ N, Measurable fun a : Fin N → Fin (M N) → ℝ => 2 * (((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
      ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ, i) ^ 4)) / ENNReal.ofReal (b ^ 2)) +
      4 * ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4 / b ^ 2) := fun N => by fun_prop
  have ⟨h₁, h₂⟩ := limsup_lintegral_transportCost_and_prod_le_of_copies
    (Eventually.of_forall fun N => inferInstance)
    (fun N => measurable_prod_transportCost_empiricalMeasure (measurable_edist.pow_const 2) (hX N)
      (hX N)) hA hgm ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top hle
    (hsizes.mono fun N ⟨⟨hγ, hN2, _, hs⟩, _⟩ =>
      lintegral_truncation_error_le hα hβ0 hβ hb (by omega) hγ (by linarith)) hglim
  have e₁ : (8 : ℝ≥0∞) * ENNReal.ofReal Cν = ENNReal.ofReal (8 * Cν) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have e₂ : (4 : ℝ≥0∞) * ENNReal.ofReal (8 * Cν) = ENNReal.ofReal (32 * Cν) := by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  have e₃ : (4 : ℝ≥0∞) * ENNReal.ofReal (6 * (2 * (4 * exp 1 * β / α) ^ 4) / b ^ 2) =
      ENNReal.ofReal (24 * (2 * (4 * exp 1 * β / α) ^ 4) / b ^ 2) := by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  rw [e₁] at h₁ h₂
  rw [e₂, e₃] at h₂
  exact ⟨h₁, h₂⟩

/-- **Proposition 7.5.10.** For `α > 0` and `0 < β ≤ α / 80`, with
`(1 + α / 2) N + 3 ≤ M(N) ≤ (1 + α) N` for large `N` and `γ(N) = β N`, writing
`C_ν(α, β) = 2 * (2e)⁴ * (1 + α) * β³ / (α/2)⁴ + 80 * (2e)⁶ * (1 + α)² * β⁴ / (α/2)⁶`:
1. `limsup_N E Δ(ν_N, ν'_N) ≤ 8 * C_ν(α, β) * limsup_N E Δ(μ_N, μ_N~)` (with the factor `4` from
   two applications of (7.72) for truncation + `2` for `ν_b` to `ν'_b`).
2. `limsup_N E Δ(ν_N, ν_N~) ≤ 32 * C_ν(α, β) * limsup_N E Δ(μ_N, μ_N~)`.
Crucially, `C_ν(α, β) = O_α(β³)`, so `8 (1 / (2β) + 1 / β²) * 32 * C_ν(α, β) = O_α(β) < 1` for
small `β`. -/
theorem limsup_lintegral_transportCost_empirical_w_le {α β : ℝ} (hβ0 : 0 < β)
    (hβ : β ≤ α / 80) {M : ℕ → ℕ}
    (hM : ∀ᶠ N : ℕ in atTop, (1 + α / 2) * N + 3 ≤ M N)
    (hM' : ∀ᶠ N : ℕ in atTop, (M N : ℝ) ≤ (1 + α) * N) :
    limsup (fun N => ∫⁻ a, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) rowRatioEmpirical[a]
        nuPrime[Fin N, Fin (M N), β * N] ∂weightMatrixLaw[Fin N, Fin (M N), β * N]) atTop ≤
      ENNReal.ofReal (8 * (2 * (2 * exp 1) ^ 4 * (1 + α) * β ^ 3 / (α / 2) ^ 4 +
          80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 4 / (α / 2) ^ 6)) *
        limsup (fun N => ∫⁻ p, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
          colRatioEmpirical[p.1] colRatioEmpirical[p.2]
            ∂((weightMatrixLaw[Fin N, Fin (M N), β * N]).prod
              weightMatrixLaw[Fin N, Fin (M N), β * N])) atTop ∧
    limsup (fun N => ∫⁻ p, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
          rowRatioEmpirical[p.1] rowRatioEmpirical[p.2]
            ∂((weightMatrixLaw[Fin N, Fin (M N), β * N]).prod
              weightMatrixLaw[Fin N, Fin (M N), β * N])) atTop ≤
      ENNReal.ofReal (32 * (2 * (2 * exp 1) ^ 4 * (1 + α) * β ^ 3 / (α / 2) ^ 4 +
          80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 4 / (α / 2) ^ 6)) *
        limsup (fun N => ∫⁻ p, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
          colRatioEmpirical[p.1] colRatioEmpirical[p.2]
            ∂((weightMatrixLaw[Fin N, Fin (M N), β * N]).prod
              weightMatrixLaw[Fin N, Fin (M N), β * N])) atTop :=
  have hα : 0 < α := by linarith
  ⟨le_of_forall_pos_le_add_ofReal_div_sq fun _ hb =>
      (limsup_lintegral_transportCost_empirical_w_le_add hα hβ0 hβ hb hM hM').1,
    le_of_forall_pos_le_add_ofReal_div_sq fun _ hb =>
      (limsup_lintegral_transportCost_empirical_w_le_add hα hβ0 hβ hb hM hM').2⟩

/-- The column ratios are in `[0, 1]`, so the distance of the empirical measures of two matrices
is at most `1`. -/
private lemma lintegral_transportCost_empirical_colRatio_le_one {N M : ℕ} (hM : 0 < M) {γ : ℝ}
    (hγ : 0 ≤ γ) :
    ∫⁻ p, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) colRatioEmpirical[p.1]
      colRatioEmpirical[p.2] ∂(weightMatrixLaw[Fin N, Fin M, γ].prod
        weightMatrixLaw[Fin N, Fin M, γ]) ≤ 1 := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.1 hM
  have hae : ∀ᵐ a
    ∂weightMatrixLaw[Fin N, Fin M, γ], ∀ᵐ x ∂colRatioEmpirical[a], x ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_forall_forall_pos_weightMatrixLaw hγ).mono fun a ha =>
      ae_empiricalMeasure_mem measurableSet_Icc fun j => colRatio_mem_Icc ha univ univ j
  refine (lintegral_mono_ae (g := 1) ?_).trans_eq (by simp)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae,
    Measure.quasiMeasurePreserving_snd.ae hae] with p h₁ h₂
  refine (TauCeti.transportCost_le_mul_of_ae_mem (η := 1)
    (fun x hx y hy => pow_le_one₀ zero_le ?_) h₁ h₂ ⟨_, TauCeti.isCoupling_prod _ _⟩).trans_eq
    (by simp [ENNReal.mul_inv_cancel, hM.ne'])
  rw [edist_dist]
  exact ENNReal.ofReal_le_one.2 (Real.dist_le_of_mem_Icc_01 hx hy)

/-- The product of the constants of Propositions 7.5.9 and 7.5.10 is less than `1` for small `β`. -/
private lemma mul_constants_lt_one {K₁ K₂ β : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hβ : β ≤ 1 / (384 * (K₁ + K₂) + 1)) :
    8 * (1 / (2 * β) + 1 / β ^ 2) * (32 * (K₁ * β ^ 3 + K₂ * β ^ 4)) < 1 := by
  have h := (le_div_iff₀ (by positivity)).1 hβ
  calc 8 * (1 / (2 * β) + 1 / β ^ 2) * (32 * (K₁ * β ^ 3 + K₂ * β ^ 4))
      = 256 * (β / 2 + 1) * (K₁ + K₂ * β) * β := by field_simp; ring
    _ ≤ 256 * (1 / 2 + 1) * (K₁ + K₂ * 1) * β := by gcongr
    _ < 1 := by linarith

/-- **Talagrand, Theorem 7.5.1 (7.62): concentration of the empirical measures `μ_N` and `ν_N`.**
For every `α > 0`, there exists `β₀ > 0` such that for every `β ∈ (0, β₀]` and every
sequence `M` with `(1 + α / 2) N + 3 ≤ M(N) ≤ (1 + α) N` for large `N` (the book takes
`M(N) = ⌊N(1 + α)⌋`), with the weight scale `γ(N) = β N`, the expected quadratic transport distances
`∫⁻ a, Δ(μ_N a, μ'_N) ∂P_N` and `∫⁻ a, Δ(ν_N a, ν'_N) ∂P_N` both converge to `0` as `N → ∞`.
The proof first shows that the expected costs between independent copies of the empirical
measures tend to zero. -/
theorem tendsto_lintegral_transportCost_empirical_u_and_w {α : ℝ} (hα : 0 < α) :
    ∃ β₀ > 0, ∀ β ∈ Set.Ioc 0 β₀, ∀ M : ℕ → ℕ,
      (∀ᶠ N : ℕ in atTop, (1 + α / 2) * N + 3 ≤ M N) →
      (∀ᶠ N : ℕ in atTop, (M N : ℝ) ≤ (1 + α) * N) →
      Tendsto (fun N => ∫⁻ a, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        colRatioEmpirical[a] muPrime[Fin N, Fin (M N), β * N]
          ∂weightMatrixLaw[Fin N, Fin (M N), β * N]) atTop (𝓝 0) ∧
      Tendsto (fun N => ∫⁻ a, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        rowRatioEmpirical[a] nuPrime[Fin N, Fin (M N), β * N]
          ∂weightMatrixLaw[Fin N, Fin (M N), β * N]) atTop (𝓝 0) := by
  let K₁ : ℝ := 2 * (2 * exp 1) ^ 4 * (1 + α) / (α / 2) ^ 4
  let K₂ : ℝ := 80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 / (α / 2) ^ 6
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  refine ⟨min (min (α / 80) 1) (1 / (384 * (K₁ + K₂) + 1)), by positivity, fun β ⟨hβ0, hβ⟩ => ?_⟩
  intro M hM hM'
  let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
  have hfloor := tendsto_atTop_of_eventually_le hα hM
  have hβ80 : β ≤ α / 80 := hβ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hβ1 : β ≤ 1 := hβ.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨hμ, hμμ⟩ := limsup_lintegral_transportCost_empirical_u_le hβ0 hβ80 hM
  obtain ⟨hν, hνν⟩ := limsup_lintegral_transportCost_empirical_w_le hβ0 hβ80 hM hM'
  set X := limsup (fun N => ∫⁻ p, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
    colRatioEmpirical[p.1] colRatioEmpirical[p.2] ∂((P N).prod (P N))) atTop
  have hX1 : X ≤ 1 := limsup_le_of_le (by isBoundedDefault)
    (hfloor.eventually_gt_atTop 0 |>.mono fun N hM =>
      lintegral_transportCost_empirical_colRatio_le_one hM (by positivity))
  -- the two propositions together give `X ≤ c X` with `c < 1`
  have hcontr := mul_constants_lt_one hK₁ hK₂ hβ0 hβ1 (hβ.trans (min_le_right _ _))
  rw [← ENNReal.ofReal_lt_one, ENNReal.ofReal_mul (by positivity)] at hcontr
  have hC : K₁ * β ^ 3 + K₂ * β ^ 4 = 2 * (2 * exp 1) ^ 4 * (1 + α) * β ^ 3 / (α / 2) ^ 4 +
      80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 4 / (α / 2) ^ 6 := by dsimp only [K₁, K₂]; ring
  rw [hC] at hcontr
  have hX0 : X = 0 := eq_zero_of_le_mul_self (ne_top_of_le_ne_top ENNReal.one_ne_top hX1) hcontr
    ((hμμ.trans (mul_le_mul_right hνν _)).trans_eq (mul_assoc _ _ _).symm)
  rw [hX0, mul_zero] at hν hνν
  exact ⟨tendsto_of_le_liminf_of_limsup_le zero_le (hμ.trans ((mul_le_mul_right hνν _).trans_eq
    (mul_zero _))), tendsto_of_le_liminf_of_limsup_le zero_le hν⟩

end Theorem751

end SpinGlasses
