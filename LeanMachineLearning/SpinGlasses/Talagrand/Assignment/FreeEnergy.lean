/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.FixedPoint
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.ExpDecay
import LeanMachineLearning.ForMathlib.Analysis.Cesaro
import LeanMachineLearning.ForMathlib.Analysis.Complex.Exponential
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpDeriv
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpTilt
import Mathlib.Analysis.Convex.Deriv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CoordinateAverageBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.JensenLog
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.Decoupling
public import LeanMachineLearning.ForMathlib.Probability.EmbeddingSumMoments

/-!
# Free energy of the assignment problem (Talagrand, Theorem 7.1.4 / Section 7.6)

We formalize milestone M10 of the Chapter 7 plan (gate G5; notes Section 1):

1. **Annealed upper bound (`eventually_freeEnergy_le_annealed_add`):**
   For every `α > 0` and `β > 0`, with `M(N) = ⌊N(1 + α)⌋` and `a(i, j) = exp (-β N c(i, j))`,
   `(1 / N) E log Z_{N, M(N)} ≤ A(α, β) + ε` eventually, for every `ε > 0`, where
   `A(α, β) = (1 + α) log (1 + α) - α log α - 1 - log β`. The proof is Jensen's inequality
   (`integral_log_embeddingSum_le`, through the exact mean `integral_embeddingSum_pi`) and an
   elementary bound on `log (M.descFactorial N)`.
2. **Unconditional refutation of the printed formula (7.13)**
   (`add_two_sub_mul_integral_le_neg_mul_integral_log_sub_integral_log`,
   `mul_integral_le_of_isRowRatioLimitLaw`, `not_tendsto_freeEnergy_of_moment_le`,
   `not_tendsto_freeEnergy_of_isRowRatioLimitLaw`): for every `α > 0`, `β > 0`, any probability
   measure `μ` on `(0, ∞)` with mean `p = α / (1 + α)` and any probability measure `ν` on `(0, ∞)`,
   `-(1 + α) ∫ log x dμ - ∫ log x dν ≥ A(α, β) + 2 - m * E_ν[x]` with `m = α / β`.
   For `β ≤ α / 4` (`m ≥ 4`), any row-ratio limit law `ν = A(μ)` (`IsRowRatioLimitLaw`) satisfies
   the first-moment bound `m * E_ν[x] ≤ 4/3 + m e^{-3m/4}/(m/2 - 1)` (notes Proposition 1 (c)),
   so the printed right-hand side of (7.13) exceeds `A(α, β) + 1/8` and is not the limit of
   `(1 / N) E log Z_{N, M(N)}` (notes Corollary 2).
3. **Exact row- and column-removal identities and telescoping step**
   (`integral_log_embeddingSum_sub_erase_row`, `integral_log_embeddingSum_sub_erase_col`,
   `assignment_freeEnergy_telescoping_step`): `E log Z(S, T) - E log Z(S - i, T)` is
   `-E log` of the row ratio and similarly for a column. Combining them gives the exact
   telescoping step `A_R - A_{R-1} = -E log w - ∑ E log u + D_R` of notes (1.1), including the
   weight-scale shift `D_R` (which the book drops).
4. **Corrected conditional free-energy formula and energy bound (1.1)**
   (`tendsto_freeEnergy_of_cavity_limits`,
   `tendsto_assignment_freeEnergy_of_cavity_and_scale_limits`,
   `log_embeddingSum_exp_sub_bounds`, `assignment_scale_shift_bounds`,
   `tendsto_assignment_freeEnergy_of_cavity_and_energy_limits`):
   from convexity of `γ ↦ log Z(exp (-γ c))` we derive the scale-shift energy bound (1.1) and
   restate the corrected formula with the notes' uniform energy-limit hypothesis (H2).
5. **Small-ball bounds, log-integrability, regularity-free refutation, (H1a), (H1b), and the
   energy-only corrected Theorem 7.1.4**
   (`measure_Iic_le_of_tendsto_transportCost_edist_sq`,
   `ae_pos_and_integrable_log_of_smallBall`, `measure_colRatio_lt_le_of_slack`,
   `measure_colRatio_lt_le_uniformCost`, `measure_rowRatio_lt_le_uniformCost`,
   `not_tendsto_freeEnergy_of_fixedPoint`,
   `tendsto_integral_log_of_tendsto_transportCost_edist_sq`,
   `tendsto_neg_integral_log_rowRatio_of_tendsto_transportCost`,
   `tendsto_neg_integral_log_colRatio_steps_of_tendsto_transportCost`,
   `tendsto_assignment_freeEnergy_of_fixedPoint_and_energy_limit`):
   proves the tightness bounds `P(u < t) ≤ K t` and `P(w < t) ≤ K t` (source line 17342),
   passes them to the `Δ`-limit laws `μ, ν` of Theorem 7.1.2 to obtain a.e. positivity and
   log-integrability, removes the regularity assumptions from the refutation of (7.13), proves
   both (H1a) (`-E log w_{n+1, M(n+1)}(last) → -∫ log dν`) and (H1b) (uniform convergence
   `-E log u_{n, M(n)+j+1}(last) → -∫ log dμ` over the column steps), and combines them into
   the corrected Theorem 7.1.4 assuming only (H2).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Theorem 7.1.4 and
  Section 7.6 (erratum: notes Section 1, finding F1).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped EmbeddingSum ENNReal SpinGlasses.Assignment

namespace SpinGlasses

/-! ### Section 1: Annealed upper bound -/

section AnnealedBound


/-- **`log Z` is integrable under i.i.d. weights in `[c, 1]`, `c > 0`:** almost surely
`(|T|.descFactorial |S|) c ^ |S| ≤ Z(S, T) ≤ |T|.descFactorial |S|` (`Finset.embeddingSum_mem_Icc`),
so `log Z(S, T)` is bounded. -/
theorem integrable_log_embeddingSum_pi {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {c : ℝ} (hc : 0 < c) (hρ_lo : ∀ᵐ x ∂ρ, c ≤ x) (hρ_hi : ∀ᵐ x ∂ρ, x ≤ 1)
    {S : Finset ι} {T : Finset κ} (hST : S.card ≤ T.card) :
    Integrable (fun a : ι → κ → ℝ => log (Z[a](S, T)))
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) := by
  have hlo : (0 : ℝ) < (T.card.descFactorial S.card : ℝ) * c ^ S.card :=
    mul_pos (Nat.cast_pos.2 (Nat.descFactorial_pos.2 hST)) (pow_pos hc _)
  refine Integrable.of_bound ((measurable_embeddingSum S T).log).aestronglyMeasurable
    (max |log ((T.card.descFactorial S.card : ℝ) * c ^ S.card)|
      |log (T.card.descFactorial S.card : ℝ)|)
    ((ae_forall_forall_pi_pi (hρ_lo.and hρ_hi)).mono fun a ha => ?_)
  obtain ⟨h1, h2⟩ := Finset.embeddingSum_mem_Icc hc.le fun x _ y _ => ha x y
  rw [one_pow, mul_one] at h2
  rw [Real.norm_eq_abs]
  exact abs_le_max_abs_abs (log_le_log hlo h1) (log_le_log (hlo.trans_le h1) h2)

/-- **Jensen's inequality for `log Z[a](S, T)`:**
`∫ a, log Z[a](S, T) ∂P ≤ log (|T|.descFactorial |S|) + |S| * log (∫ x, x ∂ρ)`. -/
theorem integral_log_embeddingSum_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {c : ℝ} (hc : 0 < c) (hρ_lo : ∀ᵐ x ∂ρ, c ≤ x) (hρ_hi : ∀ᵐ x ∂ρ, x ≤ 1)
    {S : Finset ι} {T : Finset κ} (hST : S.card ≤ T.card) :
    ∫ a : ι → κ → ℝ, log (Z[a](S, T))
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) ≤
      log (T.card.descFactorial S.card : ℝ) + (S.card : ℝ) * log (∫ x, x ∂ρ) := by
  set P := Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ
  have hρ_int : Integrable (fun x : ℝ => x) ρ :=
    Integrable.of_bound aestronglyMeasurable_id 1
      ((hρ_lo.and hρ_hi).mono fun x ⟨h1, h2⟩ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hc.le.trans h1)]; exact h2)
  have hdesc_pos : (0 : ℝ) < T.card.descFactorial S.card :=
    Nat.cast_pos.2 (Nat.descFactorial_pos.2 hST)
  have hmean_pos : 0 < ∫ x, x ∂ρ := by
    calc 0 < c := hc
      _ = ∫ _ : ℝ, c ∂ρ := by simp
      _ ≤ ∫ x, x ∂ρ := integral_mono_ae (integrable_const c) hρ_int hρ_lo
  have hbox := ae_forall_forall_pi_pi (ι := ι) (κ := κ) (hρ_lo.and hρ_hi)
  have hZ_int : Integrable (fun a : ι → κ → ℝ => Z[a](S, T)) P :=
    Integrable.of_bound (measurable_embeddingSum S T).aestronglyMeasurable
      (T.card.descFactorial S.card : ℝ) (hbox.mono fun a ha => by
        obtain ⟨h1, h2⟩ := Finset.embeddingSum_mem_Icc hc.le fun x _ y _ => ha x y
        rw [one_pow, mul_one] at h2
        rw [Real.norm_eq_abs, abs_of_nonneg ((by positivity : (0 : ℝ) ≤ _).trans h1)]
        exact h2)
  have hjensen := integral_log_le_log_integral_of_ae_pos
    (hbox.mono fun a ha => Finset.embeddingSum_pos (fun x _ y _ => hc.trans_le (ha x y).1) hST)
    hZ_int (integrable_log_embeddingSum_pi ρ hc hρ_lo hρ_hi hST)
  rw [integral_embeddingSum_pi ρ hρ_int S T, log_mul hdesc_pos.ne' (pow_pos hmean_pos _).ne',
    log_pow] at hjensen
  exact hjensen

/-- **Stirling-free elementary upper bound on `log (M.descFactorial N) / N`:**
Using `log k ≤ ∫_k^{k+1} log t dt` for `k ≥ 1`, we get the clean upper bound
`log (M! / (M - N)!) ≤ (M + 1) log (M + 1) - (M - N + 1) log (M - N + 1) - N`.
For `M = ⌊N(1+α)⌋`, dividing by `N` and subtracting `log (β N)` gives the exact annealed limit
`A(α, β) = (1 + α) log (1 + α) - α log α - 1 - log β`. -/
private theorem log_descFactorial_le_integral {M N : ℕ} (hNM : N ≤ M) :
    log (M.descFactorial N : ℝ) ≤
      (M + 1 : ℝ) * log (M + 1 : ℝ) - (M - N + 1 : ℝ) * log (M - N + 1 : ℝ) - N := by
  -- Write `M.descFactorial N = ∏ j ∈ Finset.range N, (M - j)`
  have hprod : (M.descFactorial N : ℝ) = ∏ j ∈ Finset.range N, ((M - N + 1 + j : ℕ) : ℝ) := by
    have hnat : M.descFactorial N = ∏ j ∈ Finset.range N, (M - N + 1 + j) := by
      rw [Nat.descFactorial_eq_prod_range]
      -- `∏ i ∈ range N, (M - i) = ∏ j ∈ range N, (M - N + 1 + j)` via `j = N - 1 - i`
      refine Finset.prod_bij (fun i _ => N - 1 - i) (fun i hi => by
        rw [Finset.mem_range] at hi ⊢; omega) (fun i₁ hi₁ i₂ hi₂ h => by
        rw [Finset.mem_range] at hi₁ hi₂; omega) (fun j hj => by
        rw [Finset.mem_range] at hj
        exact ⟨N - 1 - j, Finset.mem_range.2 (by omega), by omega⟩) (fun i hi => by
        rw [Finset.mem_range] at hi; omega)
    exact_mod_cast hnat
  rw [hprod, log_prod fun j _ => by positivity]
  -- Bound `log k ≤ (k + 1) log (k + 1) - k log k - 1` via `log (k / (k + 1)) ≤ k / (k + 1) - 1`.
  have hstep : ∀ k : ℕ, 0 < k →
      log (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * log (k : ℝ) - 1 := by
    intro k hk
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hlog := log_le_sub_one_of_pos (div_pos hk0 hk1)
    rw [log_div hk0.ne' hk1.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hk1.le
    have hrew : (k + 1 : ℝ) * ((k : ℝ) / (k + 1 : ℝ) - 1) = -1 := by field_simp; ring
    rw [hrew] at hmul
    push_cast
    linarith
  have hsum_le : ∑ j ∈ Finset.range N, log ((M - N + 1 + j : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.range N,
        ((((M - N + 1 + j + 1 : ℕ) : ℝ) * log ((M - N + 1 + j + 1 : ℕ) : ℝ) -
          ((M - N + 1 + j : ℕ) : ℝ) * log ((M - N + 1 + j : ℕ) : ℝ)) - 1) :=
    Finset.sum_le_sum fun j _ => by
      have := hstep (M - N + 1 + j) (by omega)
      linarith
  refine hsum_le.trans (le_of_eq ?_)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  congr 1
  let F : ℕ → ℝ := fun k => ((M - N + 1 + k : ℕ) : ℝ) * log ((M - N + 1 + k : ℕ) : ℝ)
  have htel := Finset.sum_range_sub F N
  have heq : ∑ j ∈ Finset.range N,
      (((M - N + 1 + j + 1 : ℕ) : ℝ) * log ((M - N + 1 + j + 1 : ℕ) : ℝ) -
        ((M - N + 1 + j : ℕ) : ℝ) * log ((M - N + 1 + j : ℕ) : ℝ)) = F N - F 0 := by
    rw [← htel]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [F, add_assoc]
  rw [heq]
  simp only [F, add_zero]
  have h1 : M - N + 1 + N = M + 1 := by omega
  rw [h1]; push_cast [Nat.cast_sub hNM]; ring

/-- `M(N) / N → a` for `M(N) = ⌊N a⌋`, `a ≥ 0` (Mathlib's `tendsto_nat_floor_mul_div_atTop`
along the integers). -/
theorem tendsto_natCast_floor_mul_div {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun N : ℕ => (⌊(N : ℝ) * a⌋₊ : ℝ) / N) atTop (𝓝 a) :=
  ((tendsto_nat_floor_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop).congr fun N => by
    rw [Function.comp_apply, mul_comm]

/-- The upper bound sequence of the annealed bound: with `M(N) = ⌊N(1 + α)⌋`,
`((M + 1) / N) log ((M + 1) / N) - ((M - N + 1) / N) log ((M - N + 1) / N) - 1 - log β` tends to
`A(α, β) = (1 + α) log (1 + α) - α log α - 1 - log β`. -/
private theorem tendsto_annealed_entropy_bound {α : ℝ} (hα : 0 < α) (β : ℝ) :
    let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
    Tendsto (fun N : ℕ => ((M N + 1 : ℝ) / N) * log ((M N + 1 : ℝ) / N) -
        ((M N - N + 1 : ℝ) / N) * log ((M N - N + 1 : ℝ) / N) - 1 - log β)
      atTop (𝓝 ((1 + α) * log (1 + α) - α * log α - 1 - log β)) := by
  intro M
  have h1N : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hM1_lim : Tendsto (fun N : ℕ => (M N + 1 : ℝ) / (N : ℝ)) atTop (𝓝 (1 + α)) := by
    have h := (tendsto_natCast_floor_mul_div (by positivity : (0 : ℝ) ≤ 1 + α)).add h1N
    rw [add_zero] at h
    exact h.congr fun N => by rw [add_div]
  have hMN1_lim : Tendsto (fun N : ℕ => (M N - N + 1 : ℝ) / (N : ℝ)) atTop (𝓝 α) := by
    have h := (hM1_lim.sub (tendsto_const_nhds (x := (1 : ℝ))))
    rw [show 1 + α - 1 = α by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    field_simp; ring
  exact (((hM1_lim.mul (hM1_lim.log (by positivity))).sub
    (hMN1_lim.mul (hMN1_lim.log hα.ne'))).sub tendsto_const_nhds).sub tendsto_const_nhds

/-- **Annealed upper bound for the assignment free energy** (notes Section 1.1):
For every `α > 0` and `β > 0`, with `M(N) = ⌊N(1 + α)⌋` and `a(i, j) = exp (-β N c(i, j))`,
for every `ε > 0`, eventually `(1 / N) E log Z_{N, M(N)} ≤ A(α, β) + ε`, where
`A(α, β) = (1 + α) log (1 + α) - α log α - 1 - log β`. -/
theorem eventually_freeEnergy_le_annealed_add {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * ∫ a : Fin N → Fin ⌊(N : ℝ) * (1 + α)⌋₊ → ℝ,
          log (Z[a](Finset.univ, Finset.univ))
          ∂weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N] ≤
        ((1 + α) * log (1 + α) - α * log α - 1 - log β) + ε := by
  let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
  let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
  change ∀ᶠ N : ℕ in atTop,
    (N : ℝ)⁻¹ * ∫ a : Fin N → Fin (M N) → ℝ, log (Z[a](Finset.univ, Finset.univ)) ∂(P N) ≤ _
  let A : ℝ := (1 + α) * log (1 + α) - α * log α - 1 - log β
  -- Upper bound sequence `U N → A`
  let U : ℕ → ℝ := fun N =>
    ((M N + 1 : ℝ) / N) * log ((M N + 1 : ℝ) / N) -
      ((M N - N + 1 : ℝ) / N) * log ((M N - N + 1 : ℝ) / N) - 1 - log β
  have hU_lim : Tendsto U atTop (𝓝 A) := tendsto_annealed_entropy_bound hα β
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / α)
  filter_upwards [eventually_ge_atTop (max N₁ 1),
    hU_lim.eventually (Iic_mem_nhds (lt_add_of_pos_right A hε))] with N hN hUle
  have hN_ge1 : (N₁ : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_left _ _) hN
  have hNpos : 0 < N := le_trans (le_max_right _ _) hN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hNpos
  have hαN : 2 < α * N := by
    have := (div_lt_iff₀ hα).1 (hN₁.trans_le hN_ge1); linarith
  have hMN : N ≤ M N := by
    have hfl : (N : ℝ) * (1 + α) - 1 < (M N : ℝ) := Nat.sub_one_lt_floor _
    have : (N : ℝ) < (M N : ℝ) := by nlinarith
    exact (Nat.cast_lt.1 this).le
  have : IsProbabilityMeasure weightLaw[β * (N : ℝ)] := isProbabilityMeasure_map_exp_neg_mul _
  have hγ0 : 0 < β * (N : ℝ) := mul_pos hβ hN0
  have hjensen := integral_log_embeddingSum_le (ι := Fin N) (κ := Fin (M N))
    weightLaw[β * (N : ℝ)] (exp_pos (-(β * (N : ℝ))))
    ((ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ h => h.1)
    ((ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ h => h.2)
    (S := Finset.univ) (T := Finset.univ) (by simpa using hMN)
  simp only [Finset.card_univ, Fintype.card_fin] at hjensen
  have hmean_pos : 0 < ∫ x, x ∂weightLaw[β * (N : ℝ)] := by
    have hlo : ∀ᵐ x ∂weightLaw[β * (N : ℝ)], exp (-(β * (N : ℝ))) ≤ x :=
      (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ h => h.1
    have hint : Integrable (fun x : ℝ => x) weightLaw[β * (N : ℝ)] :=
      Integrable.of_bound aestronglyMeasurable_id 1
        ((ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun x hx => by
          rw [Real.norm_eq_abs, abs_of_nonneg ((exp_pos _).le.trans hx.1)]; exact hx.2)
    calc 0 < exp (-(β * (N : ℝ))) := exp_pos _
      _ = ∫ _ : ℝ, exp (-(β * (N : ℝ))) ∂weightLaw[β * (N : ℝ)] := by simp
      _ ≤ ∫ x, x ∂weightLaw[β * (N : ℝ)] := integral_mono_ae (integrable_const _) hint hlo
  have hlog_mean : log (∫ x, x ∂weightLaw[β * (N : ℝ)]) ≤ -(log β + log N) := by
    have h1 := log_le_log hmean_pos (integral_map_exp_neg_mul_le hγ0)
    rw [one_div, log_inv, log_mul hβ.ne' hN0.ne'] at h1
    exact h1
  have hdesc := log_descFactorial_le_integral hMN
  have hbound : (N : ℝ)⁻¹ * ∫ a, log (Z[a](Finset.univ, Finset.univ)) ∂(P N) ≤ U N := by
    have hstep1 : ∫ a, log (Z[a](Finset.univ, Finset.univ)) ∂(P N) ≤
        ((M N + 1 : ℝ) * log (M N + 1 : ℝ) - (M N - N + 1 : ℝ) * log (M N - N + 1 : ℝ) - N) +
        (N : ℝ) * (-(log β + log N)) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_mean hN0.le
      linarith
    have hM1_pos : (0 : ℝ) < M N + 1 := by positivity
    have hMN1_pos : (0 : ℝ) < M N - N + 1 := by
      have : (N : ℝ) ≤ M N := Nat.cast_le.2 hMN; linarith
    have hlog_split : (M N + 1 : ℝ) * log (M N + 1 : ℝ) -
          (M N - N + 1 : ℝ) * log (M N - N + 1 : ℝ) - (N : ℝ) * log N =
        (M N + 1 : ℝ) * log ((M N + 1 : ℝ) / N) -
          (M N - N + 1 : ℝ) * log ((M N - N + 1 : ℝ) / N) := by
      rw [log_div hM1_pos.ne' hN0.ne', log_div hMN1_pos.ne' hN0.ne']; ring
    have hU_eq : (N : ℝ) * U N =
        ((M N + 1 : ℝ) * log (M N + 1 : ℝ) - (M N - N + 1 : ℝ) * log (M N - N + 1 : ℝ) - N) +
        (N : ℝ) * (-(log β + log N)) := by
      dsimp only [U]
      have hrew : (N : ℝ) * (((M N + 1 : ℝ) / N) * log ((M N + 1 : ℝ) / N) -
            ((M N - N + 1 : ℝ) / N) * log ((M N - N + 1 : ℝ) / N) - 1 - log β) =
          ((M N + 1 : ℝ) * log ((M N + 1 : ℝ) / N) -
            (M N - N + 1 : ℝ) * log ((M N - N + 1 : ℝ) / N)) - N - N * log β := by
        field_simp
      rw [hrew, ← hlog_split]; ring
    rw [← div_eq_inv_mul, div_le_iff₀' hN0, hU_eq]
    exact hstep1
  exact hbound.trans hUle

end AnnealedBound

/-! ### Section 2: Refutation of the printed formula (7.13) (notes Proposition 1 & Corollary 2) -/

section RefutationOfPrintedFormula

/-- **Refutation of the printed formula (7.13) (notes Proposition 1, abstract moment form).**
Let `α > 0`, `β > 0`, `p = α / (1 + α)`, `m = α / β`, and
`A(α, β) = (1 + α) log (1 + α) - α log α - 1 - log β` (the annealed limit).
Let `μ` be any probability measure on `(0, ∞)` with mean `∫ x dμ = p` (and `log` integrable),
and let `ν` be any probability measure on `(0, ∞)` with `x` and `log x` integrable.
Then
```
-(1 + α) * ∫ log x dμ - ∫ log x dν ≥ A(α, β) + 2 - m * ∫ x dν.
```
Proof:
1. By Jensen for `log` (`log (x / p) ≤ x / p - 1`), `-∫ log x dμ ≥ -log p = log ((1 + α) / α)`.
2. Applying `log (y / m⁻¹) ≤ y * m - 1` (i.e. `-log y ≥ log m + 1 - m y`) to `y ∼ ν` gives
   `-∫ log x dν ≥ log m + 1 - m * ∫ x dν`.
3. Adding `(1 + α)` times (1) and (2) gives
   `(1 + α) log ((1 + α) / α) + log (α / β) + 1 - m * ∫ x dν = A(α, β) + 2 - m * ∫ x dν`. -/
theorem add_two_sub_mul_integral_le_neg_mul_integral_log_sub_integral_log
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_pos : ∀ᵐ x ∂μ, 0 < x) (hμ_int : Integrable (fun x : ℝ => x) μ)
    (hμ_log : Integrable (fun x : ℝ => log x) μ)
    (hμ_mean : ∫ x, x ∂μ = α / (1 + α))
    (hν_pos : ∀ᵐ x ∂ν, 0 < x) (hν_int : Integrable (fun x : ℝ => x) ν)
    (hν_log : Integrable (fun x : ℝ => log x) ν) :
    ((1 + α) * log (1 + α) - α * log α - 1 - log β) + 2 - (α / β) * (∫ x, x ∂ν) ≤
      -(1 + α) * (∫ x, log x ∂μ) - ∫ x, log x ∂ν := by
  let A := (1 + α) * log (1 + α) - α * log α - 1 - log β
  change A + 2 - (α / β) * (∫ x, x ∂ν) ≤ _
  set p := α / (1 + α) with hp_def
  set m := α / β with hm_def
  have hp0 : 0 < p := by positivity
  have hm0 : 0 < m := by positivity
  -- Part (a): `-∫ log x dμ ≥ -log p` (tangent line of `log` at `p`)
  have hμ_lb : -log p ≤ -∫ x, log x ∂μ := by
    have h := integral_log_le_log_add_integral_div_sub_one hp0 hμ_pos hμ_int hμ_log
    rw [hμ_mean, div_self hp0.ne'] at h
    linarith
  -- Part (b): `-∫ log x dν ≥ log m + 1 - m * ∫ x dν` (tangent line of `log` at `m⁻¹`)
  have hν_lb : log m + 1 - m * ∫ x, x ∂ν ≤ -∫ x, log x ∂ν := by
    have h := integral_log_le_log_add_integral_div_sub_one (inv_pos.2 hm0) hν_pos hν_int hν_log
    rw [log_inv, div_inv_eq_mul] at h
    linarith
  -- Part (c): Combine and simplify `(1 + α) * (-log p) + log m + 1 = A + 2`
  have halg : (1 + α) * (-log p) + (log m + 1) = A + 2 := by
    dsimp only [A, p, m]
    rw [log_div hα.ne' (by positivity : (1 + α) ≠ 0), log_div hα.ne' hβ.ne']
    ring
  have hmul := mul_le_mul_of_nonneg_left hμ_lb (show (0 : ℝ) ≤ 1 + α by positivity)
  linarith

/-- **Quantitative refutation of (7.13) for `β ≤ α / 4` (notes Corollary 2):**
If `β ≤ α / 4` (`m = α / β ≥ 4`) and `m * ∫ x dν ≤ 4 / 3 + m * exp (-3 m / 4) / (m / 2 - 1)`
(as holds for `ν = A(μ)` by notes Proposition 1), then the printed right-hand side of (7.13)
strictly exceeds the annealed limit `A(α, β)` by more than `0.46`, and therefore
`-(1 + α) ∫ log x dμ - ∫ log x dν` CANNOT be the limit of `(1 / N) E log Z_{N, M(N)}`. -/
theorem not_tendsto_freeEnergy_of_moment_le
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβα : β ≤ α / 4)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_pos : ∀ᵐ x ∂μ, 0 < x) (hμ_int : Integrable (fun x : ℝ => x) μ)
    (hμ_log : Integrable (fun x : ℝ => log x) μ)
    (hμ_mean : ∫ x, x ∂μ = α / (1 + α))
    (hν_pos : ∀ᵐ x ∂ν, 0 < x) (hν_int : Integrable (fun x : ℝ => x) ν)
    (hν_log : Integrable (fun x : ℝ => log x) ν)
    (hν_moment : (α / β) * (∫ x, x ∂ν) ≤
      4 / 3 + (α / β) * exp (-(3 * (α / β) / 4)) / ((α / β) / 2 - 1)) :
    ¬ Tendsto (fun N : ℕ =>
        (N : ℝ)⁻¹ * ∫ a : Fin N → Fin ⌊(N : ℝ) * (1 + α)⌋₊ → ℝ,
          log (Z[a](Finset.univ, Finset.univ))
          ∂weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N])
      atTop (𝓝 (-(1 + α) * (∫ x, log x ∂μ) - ∫ x, log x ∂ν)) := by
  intro hlim
  set m := α / β with hm_def
  have hm4 : 4 ≤ m := by rw [hm_def, le_div_iff₀ hβ]; linarith
  have hm_frac : m / (m / 2 - 1) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hexp3 : (13 : ℝ) ≤ exp (3 * m / 4) := by
    have h3 : (3 : ℝ) ≤ 3 * m / 4 := by linarith
    have h1 := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1
    norm_num at h1
    exact h1.trans (exp_le_exp.2 h3)
  have herr : m * exp (-(3 * m / 4)) / (m / 2 - 1) ≤ 4 / 13 := by
    rw [exp_neg, ← div_eq_mul_inv, div_div, mul_comm (exp _), ← div_div]
    exact div_le_div₀ (by norm_num) hm_frac (by norm_num) hexp3
  have hgap : (1 / 4 : ℝ) < 2 - m * (∫ x, x ∂ν) := by linarith
  have hlb := add_two_sub_mul_integral_le_neg_mul_integral_log_sub_integral_log hα hβ hμ_pos
    hμ_int hμ_log hμ_mean
    hν_pos hν_int hν_log
  let A : ℝ := (1 + α) * log (1 + α) - α * log α - 1 - log β
  have hev_le := eventually_freeEnergy_le_annealed_add hα hβ (ε := 1 / 8) (by norm_num)
  have hev_gt := hlim.eventually (Ioi_mem_nhds (show A + 1 / 8 < -(1 + α) * (∫ x, log x ∂μ) -
    ∫ x, log x ∂ν by linarith))
  obtain ⟨N, hN1, hN2⟩ := (hev_le.and hev_gt).exists
  exact hN2.not_ge hN1


/-- Elementary Laplace lower bound for one uniform-cost weight on `[0, 1]`:
for `γ > 0`, `u ∈ [0, 1]`, and `0 < t ≤ 1`,
`E exp (-t a u) ≤ exp (-(u / γ) * ((1 - exp (-γ)) * t - t² / 4))`. -/
private theorem integral_exp_neg_mul_weightLaw_le_of_le_one {γ t u : ℝ} (hγ : 0 < γ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ht0 : 0 < t) :
    ∫ a, exp (-(t * (a * u))) ∂weightLaw[γ] ≤
      exp (-((u / γ) * ((1 - exp (-γ)) * t - t ^ 2 / 4))) := by
  rw [integral_map_exp_neg_mul (g := fun a => exp (-(t * (a * u)))) (by fun_prop)]
  have hcont : Continuous fun x : ℝ => exp (-(t * (exp (-(γ * x)) * u))) := by fun_prop
  have hle_exp : ∫ x in (0 : ℝ)..1, exp (-(t * (exp (-(γ * x)) * u))) ≤
      exp (-(∫ x in (0 : ℝ)..1, (1 - exp (-(t * (exp (-(γ * x)) * u)))))) := by
    have hsub : ∫ x in (0 : ℝ)..1, (1 - exp (-(t * (exp (-(γ * x)) * u)))) =
        1 - ∫ x in (0 : ℝ)..1, exp (-(t * (exp (-(γ * x)) * u))) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _)]
      simp
    rw [hsub]
    linarith [add_one_le_exp (-(1 - ∫ x in (0 : ℝ)..1, exp (-(t * (exp (-(γ * x)) * u)))))]
  refine hle_exp.trans (exp_le_exp.2 (neg_le_neg ?_))
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      u * (t * exp (-(γ * x)) - t ^ 2 / 2 * exp (-(2 * γ * x))) ≤
        1 - exp (-(t * (exp (-(γ * x)) * u))) := fun x _ => by
    have hz : 0 ≤ t * (exp (-(γ * x)) * u) := by positivity
    have h1 := Real.exp_neg_le_one_sub_add_sq_div_two hz
    have hu2 : u ^ 2 ≤ u := by nlinarith
    have hexp2 : exp (-(γ * x)) ^ 2 = exp (-(2 * γ * x)) := by
      rw [sq, ← exp_add]; congr 1; ring
    have hsq : (t * (exp (-(γ * x)) * u)) ^ 2 / 2 ≤ u * (t ^ 2 / 2 * exp (-(2 * γ * x))) := by
      rw [mul_pow, mul_pow, hexp2]
      have hnn : 0 ≤ t ^ 2 * exp (-(2 * γ * x)) := by positivity
      nlinarith
    linarith
  have hint1 : IntervalIntegrable
      (fun x : ℝ => u * (t * exp (-(γ * x)) - t ^ 2 / 2 * exp (-(2 * γ * x)))) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint1
    ((continuous_const.sub hcont).intervalIntegrable _ _) hpt
  refine le_trans ?_ hmono
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_neg_mul hγ.ne', integral_exp_neg_mul (by positivity : 2 * γ ≠ 0)]
  have hexp_pos : 0 < exp (-(2 * γ)) := exp_pos _
  have h2 : t ^ 2 / 2 * ((1 - exp (-(2 * γ))) / (2 * γ)) ≤ t ^ 2 / 4 / γ := by
    calc t ^ 2 / 2 * ((1 - exp (-(2 * γ))) / (2 * γ))
        ≤ t ^ 2 / 2 * (1 / (2 * γ)) := by gcongr; linarith
      _ = t ^ 2 / 4 / γ := by ring
  calc (u / γ) * ((1 - exp (-γ)) * t - t ^ 2 / 4)
      = u * (t * ((1 - exp (-γ)) / γ) - t ^ 2 / 4 / γ) := by ring
    _ ≤ u * (t * ((1 - exp (-γ)) / γ) -
          t ^ 2 / 2 * ((1 - exp (-(2 * γ))) / (2 * γ))) := by gcongr

/-- Elementary Laplace lower bound for one uniform-cost weight on `[1, exp γ]`:
for `γ > 0`, `u ∈ [0, 1]`, and `1 ≤ t ≤ exp γ`,
`E exp (-t a u) ≤ exp (-(u / γ) * (3 / 4 - t * exp (-γ) + (1 / 2) * log t))`. -/
private theorem integral_exp_neg_mul_weightLaw_le_of_one_le {γ t u : ℝ} (hγ : 0 < γ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ht1 : 1 ≤ t) (ht_hi : t ≤ exp γ) :
    ∫ a, exp (-(t * (a * u))) ∂weightLaw[γ] ≤
      exp (-((u / γ) * (3 / 4 - t * exp (-γ) + (1 / 2) * log t))) := by
  rw [integral_map_exp_neg_mul (g := fun a => exp (-(t * (a * u)))) (by fun_prop)]
  have hcont : Continuous fun x : ℝ => exp (-(t * (exp (-(γ * x)) * u))) := by fun_prop
  have hle_exp : ∫ x in (0 : ℝ)..1, exp (-(t * (exp (-(γ * x)) * u))) ≤
      exp (-(∫ x in (0 : ℝ)..1, (1 - exp (-(t * (exp (-(γ * x)) * u)))))) := by
    have hsub : ∫ x in (0 : ℝ)..1, (1 - exp (-(t * (exp (-(γ * x)) * u)))) =
        1 - ∫ x in (0 : ℝ)..1, exp (-(t * (exp (-(γ * x)) * u))) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _)]
      simp
    rw [hsub]
    linarith [add_one_le_exp (-(1 - ∫ x in (0 : ℝ)..1, exp (-(t * (exp (-(γ * x)) * u)))))]
  refine hle_exp.trans (exp_le_exp.2 (neg_le_neg ?_))
  set s := log t / γ with hs_def
  have hlog_nn : 0 ≤ log t := log_nonneg ht1
  have hlog_le : log t ≤ γ := (log_le_iff_le_exp (by linarith)).2 ht_hi
  have hs0 : 0 ≤ s := div_nonneg hlog_nn hγ.le
  have hs1 : s ≤ 1 := (div_le_one hγ).2 hlog_le
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (f := fun x : ℝ => 1 - exp (-(t * (exp (-(γ * x)) * u)))) (a := 0) (b := s) (c := 1)
    ((continuous_const.sub hcont).intervalIntegrable _ _)
    ((continuous_const.sub hcont).intervalIntegrable _ _)]
  -- On `[0, s]`: `t e^{-γx} ≥ 1`, so `1 - exp (-u t e^{-γx}) ≥ 1 - exp (-u) ≥ u / 2`
  have hpart1 : (u / 2) * s ≤
      ∫ x in (0 : ℝ)..s, (1 - exp (-(t * (exp (-(γ * x)) * u)))) := by
    have hconst := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := s)
      (g := fun x : ℝ => 1 - exp (-(t * (exp (-(γ * x)) * u)))) hs0
      (intervalIntegrable_const (μ := volume) (c := u / 2))
      ((continuous_const.sub hcont).intervalIntegrable _ _) fun x hx => ?_
    · simpa [div_mul_eq_mul_div, mul_comm] using hconst
    · have htx : 1 ≤ t * exp (-(γ * x)) := by
        have h1 : γ * x ≤ log t := by
          have := mul_le_mul_of_nonneg_left hx.2 hγ.le
          rwa [hs_def, mul_div_cancel₀ _ hγ.ne'] at this
        calc (1 : ℝ) = t * exp (-log t) := by
              rw [exp_neg, exp_log (by linarith), mul_inv_cancel₀ (by linarith)]
          _ ≤ t * exp (-(γ * x)) := by gcongr
      have h1 : exp (-u) ≤ 1 - u / 2 := by
        have h := Real.exp_neg_le_one_sub_add_sq_div_two hu0
        nlinarith
      have hmono : exp (-(t * (exp (-(γ * x)) * u))) ≤ exp (-u) :=
        exp_le_exp.2 (neg_le_neg (by nlinarith))
      linarith
  -- On `[s, 1]`: `1 - exp (-z) ≥ z - z² / 2` with `z = t u e^{-γx}` and `u² ≤ u`
  have hpart2 : (u / γ) * (3 / 4 - t * exp (-γ)) ≤
      ∫ x in s..1, (1 - exp (-(t * (exp (-(γ * x)) * u)))) := by
    have hpt : ∀ x ∈ Set.Icc s 1,
        u * (t * exp (-(γ * x)) - t ^ 2 / 2 * exp (-(2 * γ * x))) ≤
          1 - exp (-(t * (exp (-(γ * x)) * u))) := fun x _ => by
      have hz : 0 ≤ t * (exp (-(γ * x)) * u) := by positivity
      have h1 := Real.exp_neg_le_one_sub_add_sq_div_two hz
      have hu2 : u ^ 2 ≤ u := by nlinarith
      have hexp2 : exp (-(γ * x)) ^ 2 = exp (-(2 * γ * x)) := by
        rw [sq, ← exp_add]; congr 1; ring
      have hsq : (t * (exp (-(γ * x)) * u)) ^ 2 / 2 ≤ u * (t ^ 2 / 2 * exp (-(2 * γ * x))) := by
        rw [mul_pow, mul_pow, hexp2]
        have hnn : 0 ≤ t ^ 2 * exp (-(2 * γ * x)) := by positivity
        nlinarith
      linarith
    have hint1 : IntervalIntegrable
        (fun x : ℝ => u * (t * exp (-(γ * x)) - t ^ 2 / 2 * exp (-(2 * γ * x)))) volume s 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on hs1 hint1
      ((continuous_const.sub hcont).intervalIntegrable _ _) hpt
    refine le_trans ?_ hmono
    have hI1 : ∫ x in s..1, exp (-(γ * x)) = (t⁻¹ - exp (-γ)) / γ := by
      have hd : ∀ x ∈ Set.uIcc s 1,
          HasDerivAt (fun x : ℝ => -exp (-(γ * x)) / γ) (exp (-(γ * x))) x := fun x _ => by
        have h1 : HasDerivAt (fun x : ℝ => -(γ * x)) (-γ) x := by
          simpa [neg_mul] using (hasDerivAt_id x).const_mul (-γ)
        have h2 := h1.exp.neg.div_const γ
        convert h2 using 1; field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      have hgs : -(γ * s) = -log t := by rw [hs_def]; field_simp
      have hlogt : exp (-log t) = t⁻¹ := by rw [exp_neg, exp_log (by linarith)]
      rw [hgs, hlogt, mul_one]; ring
    have hI2 : ∫ x in s..1, exp (-(2 * γ * x)) = (t⁻¹ ^ 2 - exp (-(2 * γ))) / (2 * γ) := by
      have hd : ∀ x ∈ Set.uIcc s 1,
          HasDerivAt (fun x : ℝ => -exp (-(2 * γ * x)) / (2 * γ)) (exp (-(2 * γ * x))) x :=
        fun x _ => by
          have h1 : HasDerivAt (fun x : ℝ => -(2 * γ * x)) (-(2 * γ)) x := by
            simpa [neg_mul] using (hasDerivAt_id x).const_mul (-(2 * γ))
          have h2 := h1.exp.neg.div_const (2 * γ)
          convert h2 using 1; field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      have hgs : -(2 * γ * s) = -(2 * log t) := by rw [hs_def]; field_simp
      have hexp2 : exp (-(2 * log t)) = t⁻¹ ^ 2 := by
        rw [show -(2 * log t) = (-log t) + (-log t) by ring, exp_add, exp_neg,
          exp_log (by linarith), sq]
      rw [hgs, hexp2, mul_one]; ring
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hI1, hI2]
    have ht0 : t ≠ 0 := by linarith
    have ht_inv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
    have ht2_inv : t ^ 2 * t⁻¹ ^ 2 = 1 := by rw [← mul_pow, ht_inv, one_pow]
    have hcalc1 : t * ((t⁻¹ - exp (-γ)) / γ) = (1 - t * exp (-γ)) / γ := by
      rw [mul_div_assoc', mul_sub, ht_inv]
    have hcalc2 : t ^ 2 / 2 * ((t⁻¹ ^ 2 - exp (-(2 * γ))) / (2 * γ)) ≤ (1 / 4) / γ := by
      have hle : t ^ 2 * (t⁻¹ ^ 2 - exp (-(2 * γ))) ≤ 1 := by
        rw [mul_sub, ht2_inv]; linarith [mul_nonneg (sq_nonneg t) (exp_pos (-(2 * γ))).le]
      calc t ^ 2 / 2 * ((t⁻¹ ^ 2 - exp (-(2 * γ))) / (2 * γ))
          = (t ^ 2 * (t⁻¹ ^ 2 - exp (-(2 * γ)))) / (4 * γ) := by ring
        _ ≤ 1 / (4 * γ) := by gcongr
        _ = (1 / 4) / γ := by ring
    rw [hcalc1]
    calc (u / γ) * (3 / 4 - t * exp (-γ))
        = u * ((1 - t * exp (-γ)) / γ - (1 / 4) / γ) := by ring
      _ ≤ u * ((1 - t * exp (-γ)) / γ -
            t ^ 2 / 2 * ((t⁻¹ ^ 2 - exp (-(2 * γ))) / (2 * γ))) := by gcongr
  calc (u / γ) * (3 / 4 - t * exp (-γ) + 1 / 2 * log t)
      = (u / 2) * s + (u / γ) * (3 / 4 - t * exp (-γ)) := by rw [hs_def]; ring
    _ ≤ _ := add_le_add hpart1 hpart2

/-- Positivity and integrability of `(∑ l, a l * u l)⁻¹` under `weightLaw[γ]^M` when
`m * γ ≤ ∑ u` with `m > 2` and `γ ≥ 1`. -/
private lemma ae_pos_and_integrable_inv_sum_mul_weightLaw
    {M : ℕ} {γ : ℝ} (hγ : 1 ≤ γ) {u : Fin M → ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {m : ℝ} (hm_gt : 2 < m) (hm_le : m * γ ≤ ∑ l : Fin M, u l) :
    let Q := Measure.pi fun _ : Fin M => weightLaw[γ]
    (∀ᵐ a ∂Q, 0 < ∑ l : Fin M, a l * u l) ∧
    Integrable (fun a : Fin M → ℝ => (∑ l : Fin M, a l * u l)⁻¹) Q := by
  intro Q
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  let : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul γ
  have h01 : ∀ᵐ t ∂weightLaw[γ], t ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ h => ⟨(exp_pos _).le.trans h.1, h.2⟩
  have hind : iIndepFun (fun l (a : Fin M → ℝ) => a l) Q :=
    iIndepFun_pi fun _ => aemeasurable_id
  have hL : ∀ (l : Fin M) (t : ℝ), 1 ≤ t →
      mgf (fun a : Fin M → ℝ => a l) Q (-t) ≤ t ^ (-(2 * γ)⁻¹) := fun l t ht => by
    have hmp := measurePreserving_eval (fun _ : Fin M => weightLaw[γ]) l
    have hEq : mgf (fun a : Fin M → ℝ => a l) Q (-t) =
        ∫ x, exp (-(t * x)) ∂weightLaw[γ] := by
      simp only [mgf, neg_mul]
      have h := integral_map (μ := Q) hmp.measurable.aemeasurable
        (f := fun x : ℝ => exp (-(t * x))) (by fun_prop : Continuous _).aestronglyMeasurable
      rw [hmp.map_eq] at h
      exact h.symm
    rw [hEq]
    exact integral_exp_neg_mul_map_exp_neg_mul_le hγ ht
  have hmgf : ∀ t : ℝ, 1 ≤ t →
      mgf (fun a : Fin M → ℝ => ∑ l : Fin M, u l * a l) Q (-t) ≤ t ^ (-(m / 2)) := fun t ht => by
    have h := mgf_neg_sum_mul_le_rpow hind (fun l => (measurable_pi_apply l).aemeasurable)
      (fun l => (measurePreserving_eval (fun _ : Fin M => weightLaw[γ]) l).quasiMeasurePreserving
        |>.ae (h01.mono fun _ h => h.1))
      (by positivity : 0 ≤ (2 * γ)⁻¹) hL hu0 hu1 hm_le ht
    rwa [show (2 * γ)⁻¹ * (m * γ) = m / 2 by field_simp] at h
  have hS0 : 0 ≤ᵐ[Q] fun a : Fin M → ℝ => ∑ l : Fin M, u l * a l := by
    filter_upwards [ae_forall_mem_Icc_pi (ι := Fin M) h01] with a ha
    exact Finset.sum_nonneg fun l _ => mul_nonneg (hu0 l) (ha l).1
  have hSm : AEMeasurable (fun a : Fin M → ℝ => ∑ l : Fin M, u l * a l) Q :=
    (Finset.measurable_sum Finset.univ fun l _ =>
      measurable_const.mul (measurable_pi_apply l)).aemeasurable
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_pos_of_mgf_neg_le hSm hS0 (by linarith) hmgf] with a ha
    rwa [show (∑ l : Fin M, a l * u l) = ∑ l : Fin M, u l * a l from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  · refine (integrable_rpow_neg_of_mgf_neg_le hSm hS0 hmgf zero_lt_one (by linarith)).1.congr
      (ae_of_all _ fun a => ?_)
    dsimp only
    rw [rpow_neg_one, Finset.sum_congr rfl fun _ _ => mul_comm _ _]

/-- Three-regime Laplace transform bounds for `∑ l, a l * u l` under `weightLaw[γ]^M`:
on `(0, 1]`, `(1, exp (γ / 2)]`, and `[exp (γ / 2), ∞)`. -/
private lemma integral_exp_neg_mul_sum_mul_weightLaw_bounds
    {M : ℕ} {γ : ℝ} (hγ : 1 ≤ γ) {u : Fin M → ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {m : ℝ} (hm_le : m * γ ≤ ∑ l : Fin M, u l)
    {δ : ℝ} (hδ1 : δ < 1 / 4) (hγ_exp : exp (-γ / 2) ≤ δ) :
    let Q := Measure.pi fun _ : Fin M => weightLaw[γ]
    (∀ t : ℝ, 0 < t → t ≤ 1 →
      ∫ a, exp (-(t * ∑ l : Fin M, a l * u l)) ∂Q ≤ exp (-((3 / 4 - δ) * m * t))) ∧
    (∀ t : ℝ, 1 ≤ t → t ≤ exp (γ / 2) →
      ∫ a, exp (-(t * ∑ l : Fin M, a l * u l)) ∂Q ≤
        exp (-(3 / 4 - δ) * m) * t ^ (-(m / 2))) ∧
    (∀ t : ℝ, exp (γ / 2) ≤ t →
      ∫ a, exp (-(t * ∑ l : Fin M, a l * u l)) ∂Q ≤ t ^ (-(m / 2))) := by
  intro Q
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  let : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul γ
  have h01 : ∀ᵐ t ∂weightLaw[γ], t ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ h => ⟨(exp_pos _).le.trans h.1, h.2⟩
  have hLaplace : ∀ t : ℝ,
      ∫ a, exp (-(t * ∑ l : Fin M, a l * u l)) ∂Q =
        ∏ l : Fin M, ∫ x, exp (-(t * (x * u l))) ∂weightLaw[γ] := fun t => by
    have hprod : ∀ a : Fin M → ℝ,
        exp (-(t * ∑ l : Fin M, a l * u l)) = ∏ l : Fin M, exp (-(t * (a l * u l))) := fun a => by
      rw [← exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    simp_rw [hprod]
    exact integral_fintype_prod_eq_prod (μ := fun _ : Fin M => weightLaw[γ])
      (fun l x => exp (-(t * (x * u l))))
  refine ⟨fun t ht0 ht1 => ?_, fun t ht1 hthi => ?_, fun t hthi => ?_⟩
  · rw [hLaplace t]
    calc ∏ l : Fin M, ∫ x, exp (-(t * (x * u l))) ∂weightLaw[γ]
        ≤ ∏ l : Fin M, exp (-((u l / γ) * ((1 - exp (-γ)) * t - t ^ 2 / 4))) :=
          Finset.prod_le_prod₀ (fun l _ => integral_nonneg fun _ => (exp_pos _).le)
            (fun l _ => integral_exp_neg_mul_weightLaw_le_of_le_one hγ0 (hu0 l) (hu1 l) ht0)
      _ = exp (-(((∑ l : Fin M, u l) / γ) * ((1 - exp (-γ)) * t - t ^ 2 / 4))) := by
          rw [← exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_div]
      _ ≤ exp (-((3 / 4 - δ) * m * t)) := by
          refine exp_le_exp.2 (neg_le_neg ?_)
          have hexp_le : exp (-γ) ≤ δ :=
            (exp_le_exp.2 (by linarith : -γ ≤ -γ / 2)).trans hγ_exp
          have hcoef : (3 / 4 - δ) * t ≤ (1 - exp (-γ)) * t - t ^ 2 / 4 := by
            have hsq : t ^ 2 ≤ t := by nlinarith
            nlinarith
          have hS_div : m ≤ (∑ l : Fin M, u l) / γ := (le_div_iff₀ hγ0).2 hm_le
          calc (3 / 4 - δ) * m * t = m * ((3 / 4 - δ) * t) := by ring
            _ ≤ ((∑ l : Fin M, u l) / γ) * ((1 - exp (-γ)) * t - t ^ 2 / 4) :=
                mul_le_mul hS_div hcoef (mul_nonneg (by linarith) ht0.le)
                  (div_nonneg (Finset.sum_nonneg fun l _ => hu0 l) hγ0.le)
  · have ht0 : 0 < t := zero_lt_one.trans_le ht1
    have ht_expγ : t ≤ exp γ := hthi.trans (exp_le_exp.2 (by linarith))
    rw [hLaplace t]
    calc ∏ l : Fin M, ∫ x, exp (-(t * (x * u l))) ∂weightLaw[γ]
        ≤ ∏ l : Fin M, exp (-((u l / γ) * (3 / 4 - t * exp (-γ) + (1 / 2) * log t))) :=
          Finset.prod_le_prod₀ (fun l _ => integral_nonneg fun _ => (exp_pos _).le)
            (fun l _ => integral_exp_neg_mul_weightLaw_le_of_one_le hγ0 (hu0 l) (hu1 l) ht1 ht_expγ)
      _ = exp (-(((∑ l : Fin M, u l) / γ) * (3 / 4 - t * exp (-γ) + (1 / 2) * log t))) := by
          rw [← exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_div]
      _ ≤ exp (-(3 / 4 - δ) * m) * t ^ (-(m / 2)) := by
          rw [rpow_def_of_pos ht0, ← exp_add]
          refine exp_le_exp.2 ?_
          have htexp : t * exp (-γ) ≤ δ := by
            calc t * exp (-γ) ≤ exp (γ / 2) * exp (-γ) := by gcongr
              _ = exp (-γ / 2) := by rw [← exp_add]; congr 1; ring
              _ ≤ δ := hγ_exp
          have hlog_nn : 0 ≤ log t := log_nonneg ht1
          have hS_div : m ≤ (∑ l : Fin M, u l) / γ := (le_div_iff₀ hγ0).2 hm_le
          have hmul : m * (3 / 4 - δ + (1 / 2) * log t) ≤
              ((∑ l : Fin M, u l) / γ) * (3 / 4 - t * exp (-γ) + (1 / 2) * log t) :=
            mul_le_mul hS_div (by linarith) (by linarith)
              (div_nonneg (Finset.sum_nonneg fun l _ => hu0 l) hγ0.le)
          linarith
  · have ht1 : 1 ≤ t := (one_le_exp (by linarith : (0 : ℝ) ≤ γ / 2)).trans hthi
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    rw [hLaplace t]
    calc ∏ l : Fin M, ∫ x, exp (-(t * (x * u l))) ∂weightLaw[γ]
        ≤ ∏ l : Fin M, (t ^ (-(2 * γ)⁻¹)) ^ (u l) := by
          refine Finset.prod_le_prod₀ (fun l _ => integral_nonneg fun _ => (exp_pos _).le) ?_
          intro l _
          have hJ := integral_rpow_le_rpow_integral (hu0 l) (hu1 l)
            (ae_of_all _ fun x => (exp_pos (-(t * x))).le)
            (integrable_exp_neg_mul_of_ae_nonneg aemeasurable_id
              (h01.mono fun _ h => h.1) ht0.le |>.congr (ae_of_all _ fun x => by
                dsimp only [id]; ring_nf))
          have hEq : ∫ x, exp (-(t * (x * u l))) ∂weightLaw[γ] =
              ∫ x, exp (-(t * x)) ^ u l ∂weightLaw[γ] :=
            integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [← exp_mul]; congr 1; ring)
          rw [hEq]
          exact hJ.2.trans (rpow_le_rpow (integral_nonneg fun _ => (exp_pos _).le)
            (integral_exp_neg_mul_map_exp_neg_mul_le hγ ht1) (hu0 l))
      _ = t ^ (-((∑ l : Fin M, u l) / (2 * γ))) := by
          simp_rw [← rpow_mul ht0.le]
          rw [← rpow_sum_of_pos ht0]
          congr 1; rw [← Finset.mul_sum, neg_mul, div_eq_inv_mul]
      _ ≤ t ^ (-(m / 2)) := by
          refine rpow_le_rpow_of_exponent_le ht1 ?_
          rw [neg_le_neg_iff, div_le_div_iff₀ two_pos (by positivity)]
          linarith

/-- **Finite-`N` first-moment bound for the row-ratio sampling law** (notes Proposition 1 (c),
uniform-cost finite-`N` version): for `γ = β N ≥ 1`, `u : Fin M → [0, 1]` with `S₀ = ∑ u`,
writing `m = S₀ / γ`, if `m > 2` and `γ ≥ 2`, then
`∫ a, (∑ l, a l * u l)⁻¹ ∂(weightLaw[γ]^M) ≤ (1 / m) * (4/3 + ...) + o_{γ → ∞}(1)`.
More precisely, for any `δ ∈ (0, 1/4)` and `m > 2` with `m * γ ≤ ∑ u`, when `exp (-γ / 2) ≤ δ`
and `exp (-(m / 2 - 1) * (γ / 2)) / (m / 2 - 1) ≤ δ`,
`m * ∫ a, (∑ l, a l * u l)⁻¹ ≤ 4 / (3 - 4 * δ) + m * exp (-(3 / 4 - δ) * m) / (m / 2 - 1) + m * δ`.
-/
private theorem integral_inv_sum_mul_weightLaw_le
    {M : ℕ} {γ : ℝ} (hγ : 1 ≤ γ) {u : Fin M → ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {m : ℝ} (hm_gt : 2 < m) (hm_le : m * γ ≤ ∑ l : Fin M, u l)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hγ_exp : exp (-γ / 2) ≤ δ)
    (hγ_tail : exp (-(m / 2 - 1) * (γ / 2)) / (m / 2 - 1) ≤ δ) :
    let Q := Measure.pi fun _ : Fin M => weightLaw[γ]
    Integrable (fun a : Fin M → ℝ => (∑ l : Fin M, a l * u l)⁻¹) Q ∧
    m * ∫ a, (∑ l : Fin M, a l * u l)⁻¹ ∂Q ≤
      4 / (3 - 4 * δ) + m * exp (-(3 / 4 - δ) * m) / (m / 2 - 1) + m * δ := by
  intro Q
  have hm0 : 0 < m := by linarith
  let : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul γ
  obtain ⟨hS_pos, hint_inv⟩ := ae_pos_and_integrable_inv_sum_mul_weightLaw hγ hu0 hu1 hm_gt hm_le
  obtain ⟨hL_le1, hL_mid, hL_hi⟩ :=
    integral_exp_neg_mul_sum_mul_weightLaw_bounds hγ hu0 hu1 hm_le hδ1 hγ_exp
  have hS_nn : ∀ᵐ a ∂Q, 0 ≤ ∑ l : Fin M, a l * u l := hS_pos.mono fun _ h => h.le
  have hS_meas : Measurable (fun a : Fin M → ℝ => ∑ l : Fin M, a l * u l) := by fun_prop
  -- Express `∫⁻ (∑ a l * u l)⁻¹ = ∫⁻_{t > 0} L(t)` via Tonelli
  have hton : ∫⁻ a, ENNReal.ofReal ((∑ l : Fin M, a l * u l)⁻¹) ∂Q =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (∫ a, exp (-(t * ∑ l : Fin M, a l * u l)) ∂Q) := by
    have hinv_eq : ∀ᵐ a ∂Q, ENNReal.ofReal ((∑ l : Fin M, a l * u l)⁻¹) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (exp (-(t * ∑ l : Fin M, a l * u l))) := by
      filter_upwards [hS_pos] with a ha
      have hint : IntegrableOn (fun t : ℝ => exp (-(t * ∑ l : Fin M, a l * u l))) (Set.Ioi 0) := by
        simpa [neg_mul, mul_comm] using exp_neg_integrableOn_Ioi (0 : ℝ) ha
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => (exp_pos _).le)]
      congr 1
      have h := integral_exp_mul_Ioi (a := -(∑ l : Fin M, a l * u l)) (by linarith) 0
      simp only [mul_zero, exp_zero, neg_div_neg_eq, one_div] at h
      rw [← h]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by congr 1; ring
    rw [lintegral_congr_ae hinv_eq]
    have hmeas2 : Measurable (fun p : (Fin M → ℝ) × ℝ =>
        ENNReal.ofReal (exp (-(p.2 * ∑ l : Fin M, p.1 l * u l)))) :=
      (((measurable_snd.mul (hS_meas.comp measurable_fst)).neg).exp).ennreal_ofReal
    rw [lintegral_lintegral_swap hmeas2.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hint_a : Integrable (fun a : Fin M → ℝ => exp (-(t * ∑ l : Fin M, a l * u l))) Q := by
      simpa [neg_mul] using integrable_exp_neg_mul_of_ae_nonneg hS_meas.aemeasurable hS_nn ht.le
    exact (ofReal_integral_eq_lintegral_ofReal hint_a (ae_of_all _ fun _ => (exp_pos _).le)).symm
  -- Split `Ioi 0 = Ioc 0 1 ∪ Ioc 1 (exp (γ/2)) ∪ Ioi (exp (γ/2))`
  have hE1 : (1 : ℝ) ≤ exp (γ / 2) := one_le_exp (by linarith)
  have hsplit : Set.Ioi (0 : ℝ) =
      Set.Ioc 0 1 ∪ (Set.Ioc 1 (exp (γ / 2)) ∪ Set.Ioi (exp (γ / 2))) := by
    rw [Set.Ioc_union_Ioi_eq_Ioi hE1, Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  have hlin_le : ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (∫ a, exp (-(t * ∑ l : Fin M, a l * u l)) ∂Q) ≤
      ENNReal.ofReal (1 / ((3 / 4 - δ) * m)) +
      ENNReal.ofReal (exp (-(3 / 4 - δ) * m) / (m / 2 - 1)) +
      ENNReal.ofReal δ := by
    rw [hsplit, lintegral_union (measurableSet_Ioc.union measurableSet_Ioi)
        (Set.disjoint_union_right.2 ⟨Set.Ioc_disjoint_Ioc_of_le le_rfl,
          Set.Ioc_disjoint_Ioi hE1⟩),
      lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl), ← add_assoc]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · have hc : 0 < (3 / 4 - δ) * m := mul_pos (by linarith) hm0
      calc ∫⁻ t in Set.Ioc (0 : ℝ) 1,
              ENNReal.ofReal (∫ a, exp (-(t * ∑ l : Fin M, a l * u l)) ∂Q)
          ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (exp (-((3 / 4 - δ) * m * t))) :=
            setLIntegral_mono' measurableSet_Ioc fun t ht =>
              ENNReal.ofReal_le_ofReal (hL_le1 t ht.1 ht.2)
        _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (exp (-((3 / 4 - δ) * m * t))) :=
            lintegral_mono_set Set.Ioc_subset_Ioi_self
        _ = ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), exp (-((3 / 4 - δ) * m * t))) := by
            have hint : IntegrableOn (fun t : ℝ => exp (-((3 / 4 - δ) * m * t))) (Set.Ioi 0) := by
              simpa [neg_mul] using exp_neg_integrableOn_Ioi (0 : ℝ) hc
            exact (ofReal_integral_eq_lintegral_ofReal hint
              (ae_of_all _ fun _ => (exp_pos _).le)).symm
        _ = ENNReal.ofReal (1 / ((3 / 4 - δ) * m)) := by
            congr 1
            have h := integral_exp_mul_Ioi (a := -((3 / 4 - δ) * m)) (by linarith) 0
            simp only [mul_zero, exp_zero, neg_div_neg_eq] at h
            rw [← h]; exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by congr 1; ring
    · calc ∫⁻ t in Set.Ioc (1 : ℝ) (exp (γ / 2)),
              ENNReal.ofReal (∫ a, exp (-(t * ∑ l : Fin M, a l * u l)) ∂Q)
          ≤ ∫⁻ t in Set.Ioc (1 : ℝ) (exp (γ / 2)),
              ENNReal.ofReal (exp (-(3 / 4 - δ) * m) * t ^ (-(m / 2))) :=
            setLIntegral_mono' measurableSet_Ioc fun t ht =>
              ENNReal.ofReal_le_ofReal (hL_mid t ht.1.le ht.2)
        _ ≤ ∫⁻ t in Set.Ioi (1 : ℝ),
              ENNReal.ofReal (exp (-(3 / 4 - δ) * m) * t ^ (-(m / 2))) :=
            lintegral_mono_set Set.Ioc_subset_Ioi_self
        _ = ENNReal.ofReal (∫ t in Set.Ioi (1 : ℝ),
              exp (-(3 / 4 - δ) * m) * t ^ (-(m / 2))) := by
            have hint : IntegrableOn
                (fun t : ℝ => exp (-(3 / 4 - δ) * m) * t ^ (-(m / 2))) (Set.Ioi 1) :=
              (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
            exact (ofReal_integral_eq_lintegral_ofReal hint
              ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht =>
                mul_nonneg (exp_pos _).le (rpow_nonneg (zero_le_one.trans ht.le) _)))).symm
        _ = ENNReal.ofReal (exp (-(3 / 4 - δ) * m) / (m / 2 - 1)) := by
            congr 1
            rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,
              one_rpow, show -(m / 2) + 1 = -(m / 2 - 1) by ring]
            have hm2 : m / 2 - 1 ≠ 0 := by linarith
            field_simp
    · have hEpos : 0 < exp (γ / 2) := exp_pos _
      calc ∫⁻ t in Set.Ioi (exp (γ / 2)),
              ENNReal.ofReal (∫ a, exp (-(t * ∑ l : Fin M, a l * u l)) ∂Q)
          ≤ ∫⁻ t in Set.Ioi (exp (γ / 2)), ENNReal.ofReal (t ^ (-(m / 2))) :=
            setLIntegral_mono' measurableSet_Ioi fun t ht =>
              ENNReal.ofReal_le_ofReal (hL_hi t ht.le)
        _ = ENNReal.ofReal (∫ t in Set.Ioi (exp (γ / 2)), t ^ (-(m / 2))) := by
            have hint : IntegrableOn (fun t : ℝ => t ^ (-(m / 2))) (Set.Ioi (exp (γ / 2))) :=
              integrableOn_Ioi_rpow_of_lt (by linarith) hEpos
            exact (ofReal_integral_eq_lintegral_ofReal hint
              ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht =>
                rpow_nonneg (hEpos.trans ht).le _))).symm
        _ = ENNReal.ofReal (exp (γ / 2) ^ (-(m / 2 - 1)) / (m / 2 - 1)) := by
            congr 1
            rw [integral_Ioi_rpow_of_lt (by linarith) hEpos,
              show -(m / 2) + 1 = -(m / 2 - 1) by ring]
            have hm2 : m / 2 - 1 ≠ 0 := by linarith
            field_simp
        _ ≤ ENNReal.ofReal δ := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← exp_mul, show γ / 2 * -(m / 2 - 1) = -(m / 2 - 1) * (γ / 2) by ring]
            exact hγ_tail
  refine ⟨hint_inv, ?_⟩
  have h1_nn : 0 ≤ 1 / ((3 / 4 - δ) * m) := div_nonneg zero_le_one (mul_nonneg (by linarith) hm0.le)
  have h2_nn : 0 ≤ exp (-(3 / 4 - δ) * m) / (m / 2 - 1) := div_nonneg (exp_pos _).le (by linarith)
  have htoReal : ∫ a, (∑ l : Fin M, a l * u l)⁻¹ ∂Q ≤
      1 / ((3 / 4 - δ) * m) + exp (-(3 / 4 - δ) * m) / (m / 2 - 1) + δ := by
    rw [integral_eq_lintegral_of_nonneg_ae (hS_nn.mono fun _ h => inv_nonneg.2 h)
      hint_inv.aestronglyMeasurable, hton]
    refine ENNReal.toReal_le_of_le_ofReal (by linarith) (hlin_le.trans ?_)
    rw [← ENNReal.ofReal_add h1_nn h2_nn, ← ENNReal.ofReal_add (add_nonneg h1_nn h2_nn) hδ0.le]
  calc m * ∫ a, (∑ l : Fin M, a l * u l)⁻¹ ∂Q
      ≤ m * (1 / ((3 / 4 - δ) * m) + exp (-(3 / 4 - δ) * m) / (m / 2 - 1) + δ) :=
        mul_le_mul_of_nonneg_left htoReal hm0.le
    _ = 4 / (3 - 4 * δ) + m * exp (-(3 / 4 - δ) * m) / (m / 2 - 1) + m * δ := by
        have h34 : 3 - 4 * δ ≠ 0 := by linarith
        have hm2 : m / 2 - 1 ≠ 0 := by linarith
        field_simp

/-- Continuity selection for the finite-`N` first-moment bound: given `m ≥ 4` and `ε > 0`,
there exist `m' ∈ (2, m)` and `δ ∈ (0, 1 / 4)` whose finite-`N` upper bound lies within `ε / 2`
of `4 / 3 + m * exp (-(3 * m / 4)) / (m / 2 - 1)`. -/
private lemma exists_perturbed_firstMoment_params {m ε : ℝ} (hm4 : 4 ≤ m) (hε : 0 < ε) :
    ∃ m' δ : ℝ, 2 < m' ∧ m' < m ∧ 0 < δ ∧ δ < 1 / 4 ∧
      (m / m') * (4 / (3 - 4 * δ) + m' * exp (-(3 / 4 - δ) * m') / (m' / 2 - 1) + m' * δ) <
        4 / 3 + m * exp (-(3 * m / 4)) / (m / 2 - 1) + ε / 2 := by
  have hm0 : 0 < m := by linarith
  let Φ : ℝ → ℝ → ℝ := fun m' δ =>
    (m / m') * (4 / (3 - 4 * δ) + m' * exp (-(3 / 4 - δ) * m') / (m' / 2 - 1) + m' * δ)
  have hΦ_val : Φ m 0 = 4 / 3 + m * exp (-(3 * m / 4)) / (m / 2 - 1) := by
    dsimp only [Φ]
    rw [div_self hm0.ne', one_mul, mul_zero, mul_zero, add_zero, sub_zero, sub_zero,
      show -(3 / 4 : ℝ) * m = -(3 * m / 4) by ring]
  have hΦ_cont : ContinuousAt (fun p : ℝ × ℝ => Φ p.1 p.2) (m, 0) := by
    dsimp only [Φ]
    have h1 : (m : ℝ) ≠ 0 := hm0.ne'
    have h2 : (3 : ℝ) - 4 * 0 ≠ 0 := by norm_num
    have h3 : m / 2 - 1 ≠ 0 := by linarith
    fun_prop (disch := assumption)
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.1
    (hΦ_cont.eventually (gt_mem_nhds (by linarith : Φ m 0 < Φ m 0 + ε / 2)))
  set δ := min (r / 4) (1 / 8)
  set η := min (r / 4) (min ((m - 2) / 2) (m / 4))
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have hη0 : 0 < η := lt_min (by positivity) (lt_min (by linarith) (by positivity))
  refine ⟨m - η, δ, ?_, by linarith, hδ0, hδ1, ?_⟩
  · have : η ≤ (m - 2) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  · rw [← hΦ_val]
    refine hr (y := (m - η, δ)) ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hδ0,
      show m - η - m = -η by ring, abs_neg, abs_of_pos hη0]
    exact max_lt ((min_le_left _ _).trans_lt (by linarith))
      ((min_le_left _ _).trans_lt (by linarith))

/-- Along `M(N) = ⌊N(1 + α)⌋` and an empirical approximation `u` of `μ`, the sampling laws
`law_N` of `(∑ a_l u_l)⁻¹` converge to `ν` in `Δ` whenever `IsRowRatioLimitLaw … μ ν`. -/
private lemma tendsto_transportCost_rowRatioSampling_of_empirical
    {α α₀ κ β K₁ L₁ L₂ : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hα₀ : α₀ / 4 < α / (1 + α)) (hκ : 1 + α ≤ κ)
    {μ ν : Measure ℝ}
    (hμ_mean : ∫ x, x ∂μ = α / (1 + α))
    (hA : IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ ν)
    {u : ∀ k : ℕ, Fin (k + 1) → ℝ}
    (hu01 : ∀ k l, u k l ∈ Icc (0 : ℝ) 1)
    (huΔ : Tendsto (fun k =>
      transportCost (fun x y : ℝ => edist x y ^ 2) (empiricalMeasure (u k)) μ) atTop (𝓝 0))
    (humean : Tendsto (fun k => ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l : Fin (k + 1), u k l)
      atTop (𝓝 (α / (1 + α)))) :
    let M : ℕ → ℕ := fun N => ⌊(N : ℝ) * (1 + α)⌋₊
    Tendsto (fun N : ℕ =>
      transportCost (fun x y : ℝ => edist x y ^ 2) ν
        ((Measure.pi fun _ : Fin (M N - 1 + 1) => weightLaw[β * (N : ℝ)]).map
          fun a => (∑ l : Fin (M N - 1 + 1), a l * u (M N - 1) l)⁻¹)) atTop (𝓝 0) := by
  intro M
  have hM_tendsto : Tendsto M atTop atTop := tendsto_atTop_atTop.2 fun b => by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b : ℝ) / (1 + α))
    refine ⟨N₀, fun N hN => Nat.le_floor ?_⟩
    exact ((div_lt_iff₀ (by positivity)).1 (hN₀.trans_le (Nat.cast_le.2 hN))).le
  have hM_div : Tendsto (fun N : ℕ => (M N : ℝ) / (N : ℝ)) atTop (𝓝 (1 + α)) :=
    tendsto_natCast_floor_mul_div (by positivity)
  have hsub1 : Tendsto (fun N : ℕ => M N - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp hM_tendsto
  have hmean_N := humean.comp hsub1
  have hΔ_N : Tendsto (fun N : ℕ =>
      transportCost (fun x y : ℝ => edist x y ^ 2) μ (empiricalMeasure (u (M N - 1))))
      atTop (𝓝 0) := (huΔ.comp hsub1).congr fun N => transportCost_edist_sq_comm _ _
  let rhs (N : ℕ) : ℝ≥0∞ :=
    ENNReal.ofReal (K₁ * (1 / (N : ℝ) + |((M N - 1 + 1 : ℕ) : ℝ) / N - (1 + α)|) +
      L₁ * β ^ 2 * (∫ x, x ∂μ - ((M N - 1 + 1 : ℕ) : ℝ)⁻¹ *
        ∑ l : Fin (M N - 1 + 1), u (M N - 1) l) ^ 2) +
    ENNReal.ofReal (L₂ * β ^ 3) *
      transportCost (fun x y : ℝ => edist x y ^ 2) μ (empiricalMeasure (u (M N - 1)))
  have hrhs_lim : Tendsto rhs atTop (𝓝 0) := by
    have hM_eq : (fun N : ℕ => ((M N - 1 + 1 : ℕ) : ℝ) / (N : ℝ)) =ᶠ[atTop]
        fun N : ℕ => (M N : ℝ) / (N : ℝ) := by
      filter_upwards [hM_tendsto.eventually (eventually_ge_atTop 1)] with N hM1
      rw [Nat.sub_add_cancel hM1]
    have h1 : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Tendsto (fun N : ℕ => |((M N - 1 + 1 : ℕ) : ℝ) / N - (1 + α)|) atTop (𝓝 0) := by
      simpa using ((hM_div.congr' hM_eq.symm).sub_const (1 + α)).abs
    have h3 : Tendsto (fun N : ℕ =>
        (∫ x, x ∂μ - ((M N - 1 + 1 : ℕ) : ℝ)⁻¹ *
          ∑ l : Fin (M N - 1 + 1), u (M N - 1) l) ^ 2) atTop (𝓝 0) := by
      simpa [hμ_mean] using ((tendsto_const_nhds (x := α / (1 + α))).sub hmean_N).pow 2
    have hpart1 : Tendsto (fun N : ℕ =>
        ENNReal.ofReal (K₁ * (1 / (N : ℝ) + |((M N - 1 + 1 : ℕ) : ℝ) / N - (1 + α)|) +
          L₁ * β ^ 2 * (∫ x, x ∂μ - ((M N - 1 + 1 : ℕ) : ℝ)⁻¹ *
            ∑ l : Fin (M N - 1 + 1), u (M N - 1) l) ^ 2)) atTop (𝓝 0) := by
      have hreal : Tendsto (fun N : ℕ =>
          K₁ * (1 / (N : ℝ) + |((M N - 1 + 1 : ℕ) : ℝ) / N - (1 + α)|) +
          L₁ * β ^ 2 * (∫ x, x ∂μ - ((M N - 1 + 1 : ℕ) : ℝ)⁻¹ *
            ∑ l : Fin (M N - 1 + 1), u (M N - 1) l) ^ 2) atTop (𝓝 0) := by
        simpa using ((h1.add h2).const_mul K₁).add (h3.const_mul (L₁ * β ^ 2))
      simpa using ENNReal.tendsto_ofReal hreal
    have hpart2 : Tendsto (fun N : ℕ => ENNReal.ofReal (L₂ * β ^ 3) *
        transportCost (fun x y : ℝ => edist x y ^ 2) μ (empiricalMeasure (u (M N - 1))))
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hΔ_N (Or.inr ENNReal.ofReal_ne_top)
    simpa only [add_zero] using hpart1.add hpart2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim
    (Eventually.of_forall fun _ => zero_le) ?_
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / β)
  filter_upwards [eventually_ge_atTop (max N₁ 1), hM_tendsto.eventually (eventually_ge_atTop 1),
    hmean_N.eventually (Ioi_mem_nhds hα₀)] with N hN hM1 hmean_gt
  have hMeq : M N - 1 + 1 = M N := Nat.sub_add_cancel hM1
  have hβN : 1 ≤ β * (N : ℝ) := by
    have h1 : (N₁ : ℝ) ≤ N := Nat.cast_le.2 (le_trans (le_max_left _ _) hN)
    linarith [(div_lt_iff₀ hβ0).1 (hN₁.trans_le h1)]
  have hNM : N ≤ M N - 1 + 1 := by rw [hMeq]; exact Nat.le_floor (by nlinarith)
  have hMκ : ((M N - 1 + 1 : ℕ) : ℝ) ≤ κ * (N : ℝ) := by
    rw [hMeq]; exact (Nat.floor_le (by positivity)).trans (by nlinarith)
  exact hA hβN hNM hMκ (fun l => (hu01 (M N - 1) l).1) (fun l => (hu01 (M N - 1) l).2) hmean_gt.le

/-- **First-moment bound for the row-ratio limit law `ν = A(μ)` (notes Proposition 1 (c)):**
If `α > 0`, `0 < β ≤ α / 4` (so `m = α / β ≥ 4`), `μ` is a probability measure on `[0, 1]` with
mean `α / (1 + α)`, and `ν` satisfies `IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ ν` (with
`α₀ / 4 < α / (1 + α)` and `1 + α ≤ κ`), then
`(α / β) * ∫ x, x ∂ν ≤ 4 / 3 + (α / β) * exp (-(3 * (α / β) / 4)) / ((α / β) / 2 - 1)`. -/
theorem mul_integral_le_of_isRowRatioLimitLaw
    {α α₀ κ β K₁ L₁ L₂ : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβα : β ≤ α / 4)
    (hα₀ : α₀ / 4 < α / (1 + α)) (hκ : 1 + α ≤ κ)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_supp : μ (Icc (0 : ℝ) 1) = 1) (hμ_mean : ∫ x, x ∂μ = α / (1 + α))
    (hν_int : Integrable (fun x : ℝ => x) ν)
    (hA : IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ ν) :
    (α / β) * (∫ x, x ∂ν) ≤
      4 / 3 + (α / β) * exp (-(3 * (α / β) / 4)) / ((α / β) / 2 - 1) := by
  set m := α / β with hm_def
  have hm4 : 4 ≤ m := by rw [hm_def, le_div_iff₀ hβ0]; linarith
  have hm0 : 0 < m := by linarith
  obtain ⟨u, hu01, huΔ, humean⟩ := exists_empirical_approx_Icc hμ_supp
  rw [hμ_mean] at humean
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨m', δ, hm'_gt2, hm'_lt, hδ0, hδ1, hΦ_close⟩ :=
    exists_perturbed_firstMoment_params hm4 hε
  let M (N : ℕ) : ℕ := ⌊(N : ℝ) * (1 + α)⌋₊
  have hM_tendsto : Tendsto M atTop atTop := tendsto_atTop_atTop.2 fun b => by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b : ℝ) / (1 + α))
    refine ⟨N₀, fun N hN => Nat.le_floor ?_⟩
    exact ((div_lt_iff₀ (by positivity)).1 (hN₀.trans_le (Nat.cast_le.2 hN))).le
  have hM_div : Tendsto (fun N : ℕ => (M N : ℝ) / (N : ℝ)) atTop (𝓝 (1 + α)) :=
    tendsto_natCast_floor_mul_div (by positivity)
  have hmean_N : Tendsto (fun N : ℕ =>
      ((M N - 1 + 1 : ℕ) : ℝ)⁻¹ * ∑ l : Fin (M N - 1 + 1), u (M N - 1) l)
      atTop (𝓝 (α / (1 + α))) := humean.comp ((tendsto_sub_atTop_nat 1).comp hM_tendsto)
  have hratio_lim : Tendsto (fun N : ℕ =>
      (∑ l : Fin (M N - 1 + 1), u (M N - 1) l) / (β * (N : ℝ))) atTop (𝓝 m) := by
    have hprod := (hM_div.mul hmean_N).div_const β
    rw [mul_div_cancel₀ _ (by positivity : (1 + α) ≠ 0), ← hm_def] at hprod
    refine hprod.congr' ?_
    filter_upwards [hM_tendsto.eventually (eventually_ge_atTop 1), eventually_ge_atTop 1]
      with N hM1 hN1
    have hMeq : ((M N - 1 + 1 : ℕ) : ℝ) = (M N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM1
    have hM0 : (M N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [hMeq]; field_simp
  let law (N : ℕ) : Measure ℝ :=
    (Measure.pi fun _ : Fin (M N - 1 + 1) => weightLaw[β * (N : ℝ)]).map
      fun a => (∑ l : Fin (M N - 1 + 1), a l * u (M N - 1) l)⁻¹
  have hlaw_Δ := tendsto_transportCost_rowRatioSampling_of_empirical hα hβ0 hα₀ hκ hμ_mean hA
    hu01 huΔ humean
  have hγ_top : Tendsto (fun N : ℕ => β * (N : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hβ0 tendsto_natCast_atTop_atTop
  have hexp_lim : Tendsto (fun N : ℕ => exp (-(β * (N : ℝ)) / 2)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp <| (tendsto_neg_atTop_atBot.comp
      (Tendsto.atTop_div_const two_pos hγ_top)).congr fun N => by
        dsimp only [Function.comp_apply]; ring
  have htail_lim : Tendsto (fun N : ℕ =>
      exp (-(m' / 2 - 1) * (β * (N : ℝ) / 2)) / (m' / 2 - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => -(m' / 2 - 1) * (β * (N : ℝ) / 2)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp ((Tendsto.atTop_div_const two_pos hγ_top).const_mul_atTop
        (by linarith : 0 < m' / 2 - 1))).congr fun N => by dsimp only [Function.comp_apply]; ring
    simpa using (tendsto_exp_atBot.comp h1).div_const (m' / 2 - 1)
  have hΔ_small : ∀ᶠ N : ℕ in atTop,
      transportCost (fun x y : ℝ => edist x y ^ 2) ν (law N) ≤
        ENNReal.ofReal ((ε / (2 * m)) ^ 2) :=
    hlaw_Δ.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.2 (by positivity)))
  obtain ⟨N, ⟨⟨⟨⟨_, hγ1⟩, hratio⟩, hexp_δ⟩, htail_δ⟩, hΔ_lt⟩ :=
    (((((eventually_ge_atTop 1).and (hγ_top.eventually (eventually_ge_atTop 1))).and
      (hratio_lim.eventually (Ioi_mem_nhds hm'_lt))).and
      (hexp_lim.eventually (Iio_mem_nhds hδ0))).and
      (htail_lim.eventually (Iio_mem_nhds hδ0))).and hΔ_small |>.exists
  have hβN0 : 0 < β * (N : ℝ) := zero_lt_one.trans_le hγ1
  have hQ_prob : IsProbabilityMeasure weightLaw[β * (N : ℝ)] :=
    isProbabilityMeasure_map_exp_neg_mul (β * (N : ℝ))
  have hfm : Measurable (fun a : Fin (M N - 1 + 1) → ℝ =>
      (∑ l : Fin (M N - 1 + 1), a l * u (M N - 1) l)⁻¹) := by fun_prop
  have hlaw_prob : IsProbabilityMeasure (law N) := ⟨by
    dsimp only [law]
    rw [Measure.map_apply hfm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨hint_N, hmom_N⟩ := integral_inv_sum_mul_weightLaw_le hγ1
    (fun l => (hu01 (M N - 1) l).1) (fun l => (hu01 (M N - 1) l).2)
    hm'_gt2 ((le_div_iff₀ hβN0).1 hratio.le) hδ0 hδ1 hexp_δ.le htail_δ.le
  have hint_law : Integrable (fun x : ℝ => x) (law N) :=
    (integrable_map_measure aestronglyMeasurable_id hfm.aemeasurable).2 hint_N
  have hlaw_eq : ∫ x, x ∂(law N) =
      ∫ a, (∑ l : Fin (M N - 1 + 1), a l * u (M N - 1) l)⁻¹
        ∂(Measure.pi fun _ : Fin (M N - 1 + 1) => weightLaw[β * (N : ℝ)]) :=
    integral_map hfm.aemeasurable aestronglyMeasurable_id
  have hdiff_sq : (∫ x, x ∂ν - ∫ x, x ∂(law N)) ^ 2 ≤ (ε / (2 * m)) ^ 2 := by
    have h1 := ofReal_sq_integral_sub_le_transportCost (μ := ν) (ν := law N)
      LipschitzWith.id hν_int hint_law
    simp only [ENNReal.coe_one, one_pow, one_mul] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 (h1.trans hΔ_lt)
  have hdiff : ∫ x, x ∂ν - ∫ x, x ∂(law N) ≤ ε / (2 * m) := by
    have hsq : |∫ x, x ∂ν - ∫ x, x ∂(law N)| ^ 2 ≤ (ε / (2 * m)) ^ 2 := by rwa [sq_abs]
    have h1 : |∫ x, x ∂ν - ∫ x, x ∂(law N)| ≤ ε / (2 * m) := by
      nlinarith [abs_nonneg (∫ x, x ∂ν - ∫ x, x ∂(law N)),
        show (0 : ℝ) ≤ ε / (2 * m) by positivity]
    exact (le_abs_self _).trans h1
  calc m * ∫ x, x ∂ν
      ≤ m * ∫ x, x ∂(law N) + m * (ε / (2 * m)) := by
        linarith [mul_le_mul_of_nonneg_left hdiff hm0.le]
    _ = (m / m') * (m' * ∫ a, (∑ l : Fin (M N - 1 + 1), a l * u (M N - 1) l)⁻¹
          ∂(Measure.pi fun _ : Fin (M N - 1 + 1) => weightLaw[β * (N : ℝ)])) + ε / 2 := by
        rw [hlaw_eq]; field_simp
    _ ≤ (m / m') * (4 / (3 - 4 * δ) + m' * exp (-(3 / 4 - δ) * m') / (m' / 2 - 1) + m' * δ) +
          ε / 2 := by gcongr
    _ ≤ 4 / 3 + m * exp (-(3 * m / 4)) / (m / 2 - 1) + ε := by linarith

/-- **Unconditional refutation of the printed formula (7.13) for any row-ratio limit law
`ν = A(μ)` (notes Proposition 1 & Corollary 2):**
For every `α > 0` and `0 < β ≤ α / 4`, if `μ` is a probability measure on `[0, 1]` with
`μ`-a.e. positive values and mean `α / (1 + α)`, and `ν` is a probability measure on `(0, ∞)`
with `ν = A(μ)` (`IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ ν`), then
`-(1 + α) ∫ log x dμ - ∫ log x dν` is NOT the limit of `(1 / N) E log Z_{N, M(N)}`.
In particular, this refutes (7.13) unconditionally for the unique fixed point `(μ, ν)` of
Theorem 7.1.2 (`existsUnique_assignment_fixedPoint_and_tendsto`). -/
theorem not_tendsto_freeEnergy_of_isRowRatioLimitLaw
    {α α₀ κ β K₁ L₁ L₂ : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβα : β ≤ α / 4)
    (hα₀ : α₀ / 4 < α / (1 + α)) (hκ : 1 + α ≤ κ)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_supp : μ (Icc (0 : ℝ) 1) = 1) (hμ_pos : ∀ᵐ x ∂μ, 0 < x)
    (hμ_log : Integrable (fun x : ℝ => log x) μ) (hμ_mean : ∫ x, x ∂μ = α / (1 + α))
    (hν_pos : ∀ᵐ x ∂ν, 0 < x) (hν_int : Integrable (fun x : ℝ => x) ν)
    (hν_log : Integrable (fun x : ℝ => log x) ν)
    (hA : IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ ν) :
    ¬ Tendsto (fun N : ℕ =>
        (N : ℝ)⁻¹ * ∫ a : Fin N → Fin ⌊(N : ℝ) * (1 + α)⌋₊ → ℝ,
          log (Z[a](Finset.univ, Finset.univ))
          ∂weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N])
      atTop (𝓝 (-(1 + α) * (∫ x, log x ∂μ) - ∫ x, log x ∂ν)) := by
  have hμ_int : Integrable (fun x : ℝ => x) μ :=
    Integrable.of_bound aestronglyMeasurable_id 1
      ((ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hμ_supp)).mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
  exact not_tendsto_freeEnergy_of_moment_le hα hβ0 hβα hμ_pos hμ_int hμ_log hμ_mean
    hν_pos hν_int hν_log
    (mul_integral_le_of_isRowRatioLimitLaw hα hβ0 hβα hα₀ hκ hμ_supp hμ_mean hν_int hA)

end RefutationOfPrintedFormula

/-! ### Section 3: Exact telescoping identity and conditional corrected formula (notes Prop 3) -/

section TelescopingAndCorrectedFormula

/-- **Exact row-removal identity for `E log Z`** (notes Section 1.4):
`E log Z(S, T) - E log Z(S.erase i, T) = -E log w(S, T, i)`. -/
theorem integral_log_embeddingSum_sub_erase_row
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {c : ℝ} (hc : 0 < c) (hρ_lo : ∀ᵐ x ∂ρ, c ≤ x) (hρ_hi : ∀ᵐ x ∂ρ, x ≤ 1)
    {S : Finset ι} {T : Finset κ} {i : ι} (hST : S.card ≤ T.card) :
    (∫ a : ι → κ → ℝ, log (Z[a](S, T))
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ)) -
        (∫ a : ι → κ → ℝ, log (Z[a](S.erase i, T))
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ)) =
      -∫ a : ι → κ → ℝ, log (rowRatio[a](S, T, i))
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) := by
  set P := Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ
  have hP_box := ae_forall_forall_pi_pi (ι := ι) (κ := κ) (hρ_lo.and hρ_hi)
  have hST_er : (S.erase i).card ≤ T.card := (Finset.card_le_card (erase_subset _ _)).trans hST
  rw [← integral_sub (integrable_log_embeddingSum_pi ρ hc hρ_lo hρ_hi hST)
    (integrable_log_embeddingSum_pi ρ hc hρ_lo hρ_hi hST_er), ← integral_neg]
  refine integral_congr_ae (hP_box.mono fun a ha => ?_)
  have hZ1 : 0 < Z[a](S, T) :=
    Finset.embeddingSum_pos (fun x _ y _ => hc.trans_le (ha x y).1) hST
  have hZ2 : 0 < Z[a](S.erase i, T) :=
    Finset.embeddingSum_pos (fun x _ y _ => hc.trans_le (ha x y).1) hST_er
  dsimp only
  rw [log_div hZ2.ne' hZ1.ne']; ring

/-- **Exact column-removal identity for `E log Z`:**
`E log Z(S, T) - E log Z(S, T.erase j) = -E log u(S, T, j)`. -/
theorem integral_log_embeddingSum_sub_erase_col
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {c : ℝ} (hc : 0 < c) (hρ_lo : ∀ᵐ x ∂ρ, c ≤ x) (hρ_hi : ∀ᵐ x ∂ρ, x ≤ 1)
    {S : Finset ι} {T : Finset κ} {j : κ} (hST_er : S.card ≤ (T.erase j).card) :
    (∫ a : ι → κ → ℝ, log (Z[a](S, T))
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ)) -
        (∫ a : ι → κ → ℝ, log (Z[a](S, T.erase j))
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ)) =
      -∫ a : ι → κ → ℝ, log (colRatio[a](S, T, j))
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) := by
  set P := Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ
  have hST : S.card ≤ T.card := hST_er.trans (Finset.card_le_card (erase_subset _ _))
  have hP_box := ae_forall_forall_pi_pi (ι := ι) (κ := κ) (hρ_lo.and hρ_hi)
  rw [← integral_sub (integrable_log_embeddingSum_pi ρ hc hρ_lo hρ_hi hST)
    (integrable_log_embeddingSum_pi ρ hc hρ_lo hρ_hi hST_er), ← integral_neg]
  refine integral_congr_ae (hP_box.mono fun a ha => ?_)
  have hZ1 : 0 < Z[a](S, T) :=
    Finset.embeddingSum_pos (fun x _ y _ => hc.trans_le (ha x y).1) hST
  have hZ2 : 0 < Z[a](S, T.erase j) :=
    Finset.embeddingSum_pos (fun x _ y _ => hc.trans_le (ha x y).1) hST_er
  dsimp only
  rw [log_div hZ2.ne' hZ1.ne']; ring

/-- **Corrected conditional free-energy formula (notes Proposition 3, gate G5).**
Let `α > 0`, `M(N) = ⌊N(1 + α)⌋`, and let `A_N = G(N, M(N), β N)` be the free energy of the
`N × M(N)` system at weight scale `γ = β N`. Suppose we have the exact telescoping decomposition
`A_R - A_{R-1} = w_step(R) + ∑_{j=1}^{M(R)-M(R-1)} u_step(R, j) + D_R` (`R ≥ 1`, `A_0 = 0`), where:
* **(H1a)** `w_step(R) → -∫ log x dν` (row-removal log-cavity limit);
* **(H1b)** `u_step(R, j) → -∫ log x dμ` uniformly in the `M(R) - M(R - 1)` column steps;
* **(H2)** `D_R → -e` (limit of the weight-scale-shift energy term `D_R`).

Then `(1 / N) A_N → -(1 + α) ∫ log x dμ - ∫ log x dν - e`.

This theorem is explicitly conditional on (H1) and (H2), as required by gate G5. -/
theorem tendsto_freeEnergy_of_cavity_limits
    {α : ℝ} (hα : 0 < α)
    {A w_step D : ℕ → ℝ} {u_step : ℕ → ℕ → ℝ}
    {Iμ Iν e : ℝ}
    (hA0 : A 0 = 0)
    (htel : ∀ R : ℕ, 1 ≤ R →
      A R - A (R - 1) = w_step R +
        (∑ j ∈ Finset.range (⌊(R : ℝ) * (1 + α)⌋₊ - ⌊((R - 1 : ℕ) : ℝ) * (1 + α)⌋₊), u_step R j) +
        D R)
    (hH1a : Tendsto w_step atTop (𝓝 (-Iν)))
    (hH1b : ∀ ε > 0, ∀ᶠ R : ℕ in atTop,
      ∀ j < ⌊(R : ℝ) * (1 + α)⌋₊ - ⌊((R - 1 : ℕ) : ℝ) * (1 + α)⌋₊, |u_step R j - (-Iμ)| ≤ ε)
    (hH2 : Tendsto D atTop (𝓝 (-e))) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * A N) atTop (𝓝 (-(1 + α) * Iμ - Iν - e)) := by
  let M (n : ℕ) := ⌊(n : ℝ) * (1 + α)⌋₊
  have hM_mono : ∀ R, M (R - 1) ≤ M R := fun R =>
    Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le R 1)) (by positivity))
  -- Telescoping sum: `A N = ∑_{R=1}^N w_step R + ∑_{R=1}^N ∑_j u_step R j + ∑_{R=1}^N D R`
  have hA_eq : ∀ N : ℕ, A N =
      (∑ R ∈ Finset.Icc 1 N, w_step R) +
      (∑ R ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range (M R - M (R - 1)), u_step R j) +
      (∑ R ∈ Finset.Icc 1 N, D R) := fun N => by
    rw [Finset.eq_sum_Icc_sub_of_eq_zero hA0 N, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun R hR => htel R (Finset.mem_Icc.1 hR).1
  -- The column-block sizes telescope to `M N`
  have hsum_dM : ∀ N : ℕ, ∑ R ∈ Finset.Icc 1 N, ((M R - M (R - 1) : ℕ) : ℝ) = (M N : ℝ) :=
    fun N => by
      simp_rw [Nat.cast_sub (hM_mono _)]
      exact (Finset.eq_sum_Icc_sub_of_eq_zero (A := fun n => (M n : ℝ)) (by simp [M]) N).symm
  -- Terms 1 and 3 are Cesàro averages
  have h1 := hH1a.inv_mul_sum_Icc_one
  have h3 := hH2.inv_mul_sum_Icc_one
  -- Term 2: `u_step R j = (-Iμ) + (u_step R j - (-Iμ))`; the constant part sums to
  -- `(M N / N) (-Iμ) → -(1 + α) Iμ` and the remainder has vanishing averages
  have h2 : Tendsto (fun N : ℕ =>
      (N : ℝ)⁻¹ * ∑ R ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range (M R - M (R - 1)), u_step R j)
      atTop (𝓝 (-(1 + α) * Iμ)) := by
    have hsplit : ∀ N : ℕ,
        (N : ℝ)⁻¹ * ∑ R ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range (M R - M (R - 1)), u_step R j =
        ((M N : ℝ) / (N : ℝ)) * (-Iμ) +
        (N : ℝ)⁻¹ * ∑ R ∈ Finset.Icc 1 N,
          ∑ j ∈ Finset.range (M R - M (R - 1)), (u_step R j - (-Iμ)) := fun N => by
      have h1 : ∀ R, ∑ j ∈ Finset.range (M R - M (R - 1)), u_step R j =
          ((M R - M (R - 1) : ℕ) : ℝ) * (-Iμ) +
          ∑ j ∈ Finset.range (M R - M (R - 1)), (u_step R j - (-Iμ)) := fun R => by
        calc ∑ j ∈ Finset.range (M R - M (R - 1)), u_step R j
            = ∑ j ∈ Finset.range (M R - M (R - 1)), ((-Iμ) + (u_step R j - (-Iμ))) :=
              Finset.sum_congr rfl fun _ _ => by ring
          _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_dM, mul_add, div_eq_inv_mul,
        mul_assoc]
    simp_rw [hsplit]
    have hmain : Tendsto (fun N : ℕ => ((M N : ℝ) / (N : ℝ)) * (-Iμ))
        atTop (𝓝 (-(1 + α) * Iμ)) := by
      have h := (tendsto_natCast_floor_mul_div (by positivity : (0 : ℝ) ≤ 1 + α)).mul_const (-Iμ)
      rwa [show (1 + α) * -Iμ = -(1 + α) * Iμ by ring] at h
    have hrem := Filter.tendsto_inv_mul_sum_Icc_sum_range_of_abs_le
      (d := fun R => M R - M (R - 1)) (v := fun R j => u_step R j - (-Iμ)) (C := 1 + α)
      (fun N => (hsum_dM N).le.trans (by rw [mul_comm]; exact Nat.floor_le (by positivity)))
      hH1b
    simpa only [add_zero] using hmain.add hrem
  -- Combine all three terms
  have hall := (h1.add h2).add h3
  have hrew : ∀ N : ℕ, (N : ℝ)⁻¹ * A N =
      (N : ℝ)⁻¹ * (∑ R ∈ Finset.Icc 1 N, w_step R) +
      (N : ℝ)⁻¹ * (∑ R ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range (M R - M (R - 1)), u_step R j) +
      (N : ℝ)⁻¹ * (∑ R ∈ Finset.Icc 1 N, D R) := fun N => by
    rw [hA_eq N, mul_add, mul_add]
  simp_rw [hrew]
  rwa [show -Iν + -(1 + α) * Iμ + -e = -(1 + α) * Iμ - Iν - e by ring] at hall

/-- **Exact telescoping step for the assignment free energy** (notes Section 1.4, (1.1)):
For any `n, m, m' : ℕ` with `n ≤ m ≤ m'` and any `γ, γ' ≥ 0`, writing
`G(k, l, t) = ∫ a, log Z[a](univ, univ) ∂weightMatrixLaw[Fin k, Fin l, t]`,
the increment `G(n + 1, m', γ') - G(n, m, γ)` decomposes into:
1. the row-removal term `-∫ log w_{n + 1, m'}(last) ∂weightMatrixLaw[Fin (n + 1), Fin m', γ']`;
2. the column-removal telescoping sum
   `∑_{j < m' - m} (-∫ log u_{n, m + j + 1}(last) ∂weightMatrixLaw[Fin n, Fin (m + j + 1), γ'])`;
3. the weight-scale-shift term `G(n, m, γ') - G(n, m, γ)`. -/
theorem assignment_freeEnergy_telescoping_step {n m m' : ℕ} (hnm : n ≤ m) (hmm' : m ≤ m')
    (hnm' : n + 1 ≤ m') {γ γ' : ℝ} (hγ' : 0 ≤ γ') :
    (∫ a : Fin (n + 1) → Fin m' → ℝ, log (Z[a](Finset.univ, Finset.univ))
        ∂weightMatrixLaw[Fin (n + 1), Fin m', γ']) -
      (∫ a : Fin n → Fin m → ℝ, log (Z[a](Finset.univ, Finset.univ))
        ∂weightMatrixLaw[Fin n, Fin m, γ]) =
      (-∫ a : Fin (n + 1) → Fin m' → ℝ,
          log (rowRatio[a](Finset.univ, Finset.univ, Fin.last n))
          ∂weightMatrixLaw[Fin (n + 1), Fin m', γ']) +
      (∑ j ∈ Finset.range (m' - m),
        -∫ a : Fin n → Fin (m + j + 1) → ℝ,
          log (colRatio[a](Finset.univ, Finset.univ, Fin.last (m + j)))
          ∂weightMatrixLaw[Fin n, Fin (m + j + 1), γ']) +
      ((∫ a : Fin n → Fin m → ℝ, log (Z[a](Finset.univ, Finset.univ))
          ∂weightMatrixLaw[Fin n, Fin m, γ']) -
        (∫ a : Fin n → Fin m → ℝ, log (Z[a](Finset.univ, Finset.univ))
          ∂weightMatrixLaw[Fin n, Fin m, γ])) := by
  let G (k l : ℕ) (t : ℝ) : ℝ :=
    ∫ a : Fin k → Fin l → ℝ, log (Z[a](Finset.univ, Finset.univ))
      ∂weightMatrixLaw[Fin k, Fin l, t]
  change G (n + 1) m' γ' - G n m γ = _
  let : IsProbabilityMeasure weightLaw[γ'] := isProbabilityMeasure_map_exp_neg_mul γ'
  have hlo : ∀ᵐ x ∂weightLaw[γ'], exp (-γ') ≤ x :=
    (ae_map_exp_neg_mul_mem_Icc hγ').mono fun _ h => h.1
  have hhi : ∀ᵐ x ∂weightLaw[γ'], x ≤ 1 :=
    (ae_map_exp_neg_mul_mem_Icc hγ').mono fun _ h => h.2
  have hcard_eq : ∀ {a b c d : ℕ} {S : Finset (Fin a)} {T : Finset (Fin b)}
      {S' : Finset (Fin c)} {T' : Finset (Fin d)},
      S.card = S'.card → T.card = T'.card →
      (∫ x : Fin a → Fin b → ℝ, log (Z[x](S, T)) ∂weightMatrixLaw[Fin a, Fin b, γ']) =
        ∫ x : Fin c → Fin d → ℝ, log (Z[x](S', T')) ∂weightMatrixLaw[Fin c, Fin d, γ'] := by
    intro a b c d S T S' T' hS hT
    have hid := identDistrib_embeddingSum_of_card_eq (μ := weightLaw[γ'])
      (φ := fun x : ℝ => x) measurable_id hS hT
    exact (hid.comp measurable_log).integral_eq
  -- Step 1: Row removal `G(n + 1, m', γ') - G(n, m', γ') = -E log w_{n + 1, m'}(last)`
  have hrow : G (n + 1) m' γ' - G n m' γ' =
      -∫ a : Fin (n + 1) → Fin m' → ℝ,
        log (rowRatio[a](Finset.univ, Finset.univ, Fin.last n))
        ∂weightMatrixLaw[Fin (n + 1), Fin m', γ'] := by
    have h1 := integral_log_embeddingSum_sub_erase_row (ι := Fin (n + 1)) (κ := Fin m')
      weightLaw[γ'] (exp_pos (-γ')) hlo hhi (S := Finset.univ) (T := Finset.univ)
      (i := Fin.last n) (by simpa using hnm')
    have heq : ∫ a : Fin (n + 1) → Fin m' → ℝ,
          log (Z[a](Finset.univ.erase (Fin.last n), Finset.univ))
          ∂weightMatrixLaw[Fin (n + 1), Fin m', γ'] = G n m' γ' :=
      hcard_eq (by simp) rfl
    rw [heq] at h1
    exact h1
  -- Step 2: Column removal `G(n, m + j + 1, γ') - G(n, m + j, γ') = -E log u_{n, m + j + 1}(last)`
  have hcol : ∀ j : ℕ, G n (m + j + 1) γ' - G n (m + j) γ' =
      -∫ a : Fin n → Fin (m + j + 1) → ℝ,
        log (colRatio[a](Finset.univ, Finset.univ, Fin.last (m + j)))
        ∂weightMatrixLaw[Fin n, Fin (m + j + 1), γ'] := fun j => by
    have h1 := integral_log_embeddingSum_sub_erase_col (ι := Fin n) (κ := Fin (m + j + 1))
      weightLaw[γ'] (exp_pos (-γ')) hlo hhi (S := Finset.univ) (T := Finset.univ)
      (j := Fin.last (m + j)) (by simp; omega)
    have heq : ∫ a : Fin n → Fin (m + j + 1) → ℝ,
          log (Z[a](Finset.univ, Finset.univ.erase (Fin.last (m + j))))
          ∂weightMatrixLaw[Fin n, Fin (m + j + 1), γ'] = G n (m + j) γ' :=
      hcard_eq rfl (by simp)
    rw [heq] at h1
    exact h1
  -- Step 3: Telescope the column steps from `m` to `m'`
  have hcol_sum : G n m' γ' - G n m γ' =
      ∑ j ∈ Finset.range (m' - m),
        -∫ a : Fin n → Fin (m + j + 1) → ℝ,
          log (colRatio[a](Finset.univ, Finset.univ, Fin.last (m + j)))
          ∂weightMatrixLaw[Fin n, Fin (m + j + 1), γ'] := by
    have htel := Finset.sum_range_sub (fun j => G n (m + j) γ') (m' - m)
    rw [Nat.add_sub_of_le hmm', add_zero] at htel
    rw [← htel]
    exact Finset.sum_congr rfl fun j _ => by rw [← Nat.add_assoc, hcol j]
  linarith

/-- **Corrected conditional free-energy formula for the assignment model** (notes Proposition 3,
gate G5): derives the exact telescoping decomposition from `assignment_freeEnergy_telescoping_step`
and assumes only (H1a), (H1b) and (H2). -/
theorem tendsto_assignment_freeEnergy_of_cavity_and_scale_limits
    {α β Iμ Iν e : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hH1a : Tendsto (fun n : ℕ =>
      -∫ a : Fin (n + 1) → Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ → ℝ,
        log (rowRatio[a](Finset.univ, Finset.univ, Fin.last n))
        ∂weightMatrixLaw[Fin (n + 1), Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊,
          β * ((n + 1 : ℕ) : ℝ)]) atTop (𝓝 (-Iν)))
    (hH1b : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ∀ j < ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ - ⌊(n : ℝ) * (1 + α)⌋₊,
        |(-∫ a : Fin n → Fin (⌊(n : ℝ) * (1 + α)⌋₊ + j + 1) → ℝ,
            log (colRatio[a](Finset.univ, Finset.univ,
              Fin.last (⌊(n : ℝ) * (1 + α)⌋₊ + j)))
            ∂weightMatrixLaw[Fin n,
              Fin (⌊(n : ℝ) * (1 + α)⌋₊ + j + 1), β * ((n + 1 : ℕ) : ℝ)]) - (-Iμ)| ≤ ε)
    (hH2 : Tendsto (fun n : ℕ =>
      (∫ a : Fin n → Fin ⌊(n : ℝ) * (1 + α)⌋₊ → ℝ,
        log (Z[a](Finset.univ, Finset.univ))
        ∂weightMatrixLaw[Fin n, Fin ⌊(n : ℝ) * (1 + α)⌋₊, β * ((n + 1 : ℕ) : ℝ)]) -
      (∫ a : Fin n → Fin ⌊(n : ℝ) * (1 + α)⌋₊ → ℝ,
        log (Z[a](Finset.univ, Finset.univ))
        ∂weightMatrixLaw[Fin n, Fin ⌊(n : ℝ) * (1 + α)⌋₊, β * (n : ℝ)])) atTop (𝓝 (-e))) :
    Tendsto (fun N : ℕ =>
      (N : ℝ)⁻¹ * ∫ a : Fin N → Fin ⌊(N : ℝ) * (1 + α)⌋₊ → ℝ,
        log (Z[a](Finset.univ, Finset.univ))
        ∂weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N])
      atTop (𝓝 (-(1 + α) * Iμ - Iν - e)) := by
  let M (n : ℕ) : ℕ := ⌊(n : ℝ) * (1 + α)⌋₊
  let A (N : ℕ) : ℝ :=
    ∫ a : Fin N → Fin (M N) → ℝ, log (Z[a](Finset.univ, Finset.univ))
      ∂weightMatrixLaw[Fin N, Fin (M N), β * N]
  let w_step (R : ℕ) : ℝ :=
    match R with
    | 0 => 0
    | n + 1 =>
      -∫ a : Fin (n + 1) → Fin (M (n + 1)) → ℝ,
        log (rowRatio[a](Finset.univ, Finset.univ, Fin.last n))
        ∂weightMatrixLaw[Fin (n + 1), Fin (M (n + 1)), β * ((n + 1 : ℕ) : ℝ)]
  let u_step (R j : ℕ) : ℝ :=
    match R with
    | 0 => 0
    | n + 1 =>
      -∫ a : Fin n → Fin (M n + j + 1) → ℝ,
        log (colRatio[a](Finset.univ, Finset.univ, Fin.last (M n + j)))
        ∂weightMatrixLaw[Fin n, Fin (M n + j + 1), β * ((n + 1 : ℕ) : ℝ)]
  let D (R : ℕ) : ℝ :=
    match R with
    | 0 => 0
    | n + 1 =>
      (∫ a : Fin n → Fin (M n) → ℝ, log (Z[a](Finset.univ, Finset.univ))
          ∂weightMatrixLaw[Fin n, Fin (M n), β * ((n + 1 : ℕ) : ℝ)]) - A n
  have hA0 : A 0 = 0 := by
    simp [A, M]
  have htel : ∀ R : ℕ, 1 ≤ R →
      A R - A (R - 1) = w_step R +
        (∑ j ∈ Finset.range (M R - M (R - 1)), u_step R j) + D R := by
    intro R hR
    cases R with
    | zero => omega
    | succ n =>
      have hnm : n ≤ M n := Nat.le_floor (by nlinarith)
      have hmm' : M n ≤ M (n + 1) :=
        Nat.floor_mono
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) (by positivity))
      have hnm' : n + 1 ≤ M (n + 1) := Nat.le_floor (by nlinarith)
      simpa only [Nat.add_sub_cancel, A, w_step, u_step, D, M] using
        assignment_freeEnergy_telescoping_step hnm hmm' hnm' (γ := β * (n : ℝ))
          (γ' := β * ((n + 1 : ℕ) : ℝ)) (by positivity)
  have hH1a' : Tendsto w_step atTop (𝓝 (-Iν)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hH1a
  have hH1b' : ∀ ε > 0, ∀ᶠ R : ℕ in atTop,
      ∀ j < M R - M (R - 1), |u_step R j - (-Iμ)| ≤ ε := fun ε hε => by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hH1b ε hε)
    refine eventually_atTop.2 ⟨N₀ + 1, fun R hR => ?_⟩
    cases R with
    | zero => omega
    | succ n =>
      simpa only [Nat.add_sub_cancel, u_step, M] using hN₀ n (by omega)
  have hH2' : Tendsto D atTop (𝓝 (-e)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hH2
  exact tendsto_freeEnergy_of_cavity_limits hα hA0 htel hH1a' hH1b' hH2'

/-! ### Section 4: Convexity in weight scale and the energy bound (1.1) -/

/-- **Pointwise convexity and derivative of `γ ↦ log Z(exp (-γ c))`** (notes Section 1.4, (1.1)):
For `n ≤ m`, any cost matrix `c : Fin n → Fin m → ℝ`, and any `γ₀ < γ₁`,
the increment `log Z(γ₁) - log Z(γ₀)` is sandwiched between `-(γ₁ - γ₀) ⟨Σ c⟩_{γ₀}` and
`-(γ₁ - γ₀) ⟨Σ c⟩_{γ₁}`, where `⟨Σ c⟩_γ` is the Gibbs average of `σ ↦ ∑ i, c i (σ i)`. -/
theorem log_embeddingSum_exp_sub_bounds {n m : ℕ} (hnm : n ≤ m)
    (c : Fin n → Fin m → ℝ) {γ₀ γ₁ : ℝ} (hγ : γ₀ < γ₁) :
    -(γ₁ - γ₀) *
        ((∑ σ : Fin n ↪ Fin m, exp (-(γ₀ * ∑ i : Fin n, c i (σ i))) * ∑ i : Fin n, c i (σ i)) /
          ∑ σ : Fin n ↪ Fin m, exp (-(γ₀ * ∑ i : Fin n, c i (σ i)))) ≤
        log (Z[fun i j => exp (-(γ₁ * c i j))](Finset.univ, Finset.univ)) -
          log (Z[fun i j => exp (-(γ₀ * c i j))](Finset.univ, Finset.univ)) ∧
      log (Z[fun i j => exp (-(γ₁ * c i j))](Finset.univ, Finset.univ)) -
          log (Z[fun i j => exp (-(γ₀ * c i j))](Finset.univ, Finset.univ)) ≤
        -(γ₁ - γ₀) *
          ((∑ σ : Fin n ↪ Fin m, exp (-(γ₁ * ∑ i : Fin n, c i (σ i))) * ∑ i : Fin n, c i (σ i)) /
            ∑ σ : Fin n ↪ Fin m, exp (-(γ₁ * ∑ i : Fin n, c i (σ i)))) := by
  let E (σ : Fin n ↪ Fin m) : ℝ := ∑ i : Fin n, c i (σ i)
  let gibbsAvg (γ : ℝ) : ℝ :=
    (∑ σ : Fin n ↪ Fin m, exp (-(γ * E σ)) * E σ) /
      ∑ σ : Fin n ↪ Fin m, exp (-(γ * E σ))
  change -(γ₁ - γ₀) * gibbsAvg γ₀ ≤ _ ∧ _ ≤ -(γ₁ - γ₀) * gibbsAvg γ₁
  have : Nonempty (Fin n ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hnm)
  have hZeq : ∀ γ : ℝ,
      Z[fun i j => exp (-(γ * c i j))](Finset.univ, Finset.univ) =
        ∑ σ : Fin n ↪ Fin m, exp (0 + γ * (-E σ)) := fun γ => by
    let e_emb : ((Finset.univ : Finset (Fin n)) ↪ (Finset.univ : Finset (Fin m))) ≃
        (Fin n ↪ Fin m) :=
      Equiv.embeddingCongr (Equiv.subtypeUnivEquiv Finset.mem_univ)
        (Equiv.subtypeUnivEquiv Finset.mem_univ)
    refine Fintype.sum_equiv e_emb _ _ fun σ => ?_
    calc ∏ x : (Finset.univ : Finset (Fin n)), exp (-(γ * c x.1 (σ x).1))
        = ∏ i : Fin n, exp (-(γ * c i (e_emb σ i))) :=
          Fintype.prod_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ fun x => rfl
      _ = exp (0 + γ * (-E (e_emb σ))) := by
          rw [← exp_sum, zero_add, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
  simp_rw [hZeq]
  set f : ℝ → ℝ := fun γ => log (∑ σ : Fin n ↪ Fin m, exp (0 + γ * (-E σ)))
  have hconv : ConvexOn ℝ Set.univ f := convexOn_log_sum_exp_add_mul (fun _ => 0) (fun σ => -E σ)
  have hderiv : ∀ γ : ℝ, HasDerivAt f (-gibbsAvg γ) γ := fun γ => by
    have hd := hasDerivAt_log_sum_exp_add_mul (fun _ : Fin n ↪ Fin m => (0 : ℝ)) (fun σ => -E σ) γ
    refine hd.congr_deriv ?_
    have hnum : ∑ σ : Fin n ↪ Fin m, exp (0 + γ * -E σ) * -E σ =
        -(∑ σ : Fin n ↪ Fin m, exp (-(γ * E σ)) * E σ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun σ _ => by rw [zero_add, mul_neg, mul_neg]
    have hden : ∑ σ : Fin n ↪ Fin m, exp (0 + γ * -E σ) =
        ∑ σ : Fin n ↪ Fin m, exp (-(γ * E σ)) :=
      Finset.sum_congr rfl fun σ _ => by rw [zero_add, mul_neg]
    rw [hnum, hden, neg_div]
  have hlo := hconv.le_slope_of_hasDerivAt (Set.mem_univ γ₀) (Set.mem_univ γ₁) hγ (hderiv γ₀)
  have hhi := hconv.slope_le_of_hasDerivAt (Set.mem_univ γ₀) (Set.mem_univ γ₁) hγ (hderiv γ₁)
  rw [slope_def_field, le_div_iff₀ (sub_pos.2 hγ)] at hlo
  rw [slope_def_field, div_le_iff₀ (sub_pos.2 hγ)] at hhi
  exact ⟨by linarith, by linarith⟩

/-- **Expected scale-shift energy bound (notes (1.1)):**
For `n ≤ m` and `0 ≤ γ₀ < γ₁`, letting `G(γ) = ∫ log Z ∂weightMatrixLaw[Fin n, Fin m, γ]` and
`E_cost(γ) = ∫ c, ⟨∑ i, c i (σ i)⟩_γ ∂U^{n × m}` (expected Gibbs total cost), we have
`-(γ₁ - γ₀) * E_cost(γ₀) ≤ G(γ₁) - G(γ₀) ≤ -(γ₁ - γ₀) * E_cost(γ₁)`. -/
theorem assignment_scale_shift_bounds {n m : ℕ} (hnm : n ≤ m) {γ₀ γ₁ : ℝ}
    (hγ₀ : 0 ≤ γ₀) (hγ : γ₀ < γ₁) :
    -(γ₁ - γ₀) *
        (∫ c : Fin n → Fin m → ℝ,
          ((∑ σ : Fin n ↪ Fin m, exp (-(γ₀ * ∑ i : Fin n, c i (σ i))) * ∑ i : Fin n, c i (σ i)) /
            ∑ σ : Fin n ↪ Fin m, exp (-(γ₀ * ∑ i : Fin n, c i (σ i))))
          ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin m =>
            volume.restrict (Icc (0 : ℝ) 1))) ≤
        (∫ a : Fin n → Fin m → ℝ, log (Z[a](Finset.univ, Finset.univ))
            ∂weightMatrixLaw[Fin n, Fin m, γ₁]) -
          (∫ a : Fin n → Fin m → ℝ, log (Z[a](Finset.univ, Finset.univ))
            ∂weightMatrixLaw[Fin n, Fin m, γ₀]) ∧
      (∫ a : Fin n → Fin m → ℝ, log (Z[a](Finset.univ, Finset.univ))
          ∂weightMatrixLaw[Fin n, Fin m, γ₁]) -
        (∫ a : Fin n → Fin m → ℝ, log (Z[a](Finset.univ, Finset.univ))
          ∂weightMatrixLaw[Fin n, Fin m, γ₀]) ≤
        -(γ₁ - γ₀) *
          (∫ c : Fin n → Fin m → ℝ,
            ((∑ σ : Fin n ↪ Fin m,
                exp (-(γ₁ * ∑ i : Fin n, c i (σ i))) * ∑ i : Fin n, c i (σ i)) /
              ∑ σ : Fin n ↪ Fin m, exp (-(γ₁ * ∑ i : Fin n, c i (σ i))))
            ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin m =>
              volume.restrict (Icc (0 : ℝ) 1))) := by
  let U : Measure (Fin n → Fin m → ℝ) :=
    Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin m => volume.restrict (Icc (0 : ℝ) 1)
  let gibbsCost (γ : ℝ) (c : Fin n → Fin m → ℝ) : ℝ :=
    (∑ σ : Fin n ↪ Fin m, exp (-(γ * ∑ i : Fin n, c i (σ i))) * ∑ i : Fin n, c i (σ i)) /
      ∑ σ : Fin n ↪ Fin m, exp (-(γ * ∑ i : Fin n, c i (σ i)))
  change -(γ₁ - γ₀) * (∫ c, gibbsCost γ₀ c ∂U) ≤ _ ∧ _ ≤ -(γ₁ - γ₀) * (∫ c, gibbsCost γ₁ c ∂U)
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have : Nonempty (Fin n ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hnm)
  have hγ₁ : 0 ≤ γ₁ := hγ₀.trans hγ.le
  have hU_box : ∀ᵐ c ∂U, ∀ i j, c i j ∈ Icc (0 : ℝ) 1 :=
    ae_forall_forall_pi_pi (ae_restrict_mem measurableSet_Icc)
  have hmat_meas : ∀ γ : ℝ,
      Measurable (fun (c : Fin n → Fin m → ℝ) (i : Fin n) (j : Fin m) => exp (-(γ * c i j))) :=
    fun γ => by fun_prop
  have hlog_eq : ∀ γ : ℝ, 0 ≤ γ →
      (∫ a : Fin n → Fin m → ℝ, log (Z[a](Finset.univ, Finset.univ))
          ∂weightMatrixLaw[Fin n, Fin m, γ]) =
        ∫ c : Fin n → Fin m → ℝ,
          log (Z[fun i j => exp (-(γ * c i j))](Finset.univ, Finset.univ)) ∂U := fun γ _ => by
    have hmap : weightMatrixLaw[Fin n, Fin m, γ] = U.map (fun c i j => exp (-(γ * c i j))) := by
      have hφ : Measurable (fun x : ℝ => exp (-(γ * x))) := by fun_prop
      have hrow : Measure.pi (fun _ : Fin m => weightLaw[γ]) =
          (Measure.pi fun _ : Fin m => volume.restrict (Icc (0 : ℝ) 1)).map
            (fun r j => exp (-(γ * r j))) :=
        (Measure.pi_map_pi fun _ => hφ.aemeasurable).symm
      change Measure.pi (fun _ : Fin n => Measure.pi fun _ : Fin m => weightLaw[γ]) = _
      simp_rw [hrow]
      exact (Measure.pi_map_pi fun _ =>
        (by fun_prop : Measurable fun (r : Fin m → ℝ) (j : Fin m) =>
          exp (-(γ * r j))).aemeasurable).symm
    rw [hmap]
    exact integral_map (hmat_meas γ).aemeasurable
      ((measurable_embeddingSum _ _).log).aestronglyMeasurable
  have hint_log : ∀ γ : ℝ, 0 ≤ γ →
      Integrable (fun c : Fin n → Fin m → ℝ =>
        log (Z[fun i j => exp (-(γ * c i j))](Finset.univ, Finset.univ))) U := fun γ hγ0 => by
    have hlo : (0 : ℝ) < (m.descFactorial n : ℝ) * (exp (-γ)) ^ n :=
      mul_pos (Nat.cast_pos.2 (Nat.descFactorial_pos.2 hnm)) (pow_pos (exp_pos _) _)
    refine Integrable.of_bound
      (((measurable_embeddingSum _ _).comp (hmat_meas γ)).log).aestronglyMeasurable
      (max |log ((m.descFactorial n : ℝ) * (exp (-γ)) ^ n)| |log (m.descFactorial n : ℝ)|)
      (hU_box.mono fun c hc => ?_)
    have hmem : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ (Finset.univ : Finset (Fin m)),
        exp (-γ) ≤ exp (-(γ * c i j)) ∧ exp (-(γ * c i j)) ≤ 1 := fun i _ j _ =>
      ⟨exp_le_exp.2 (by nlinarith [(hc i j).2]),
        exp_le_one_iff.2 (by nlinarith [(hc i j).1])⟩
    obtain ⟨h1, h2⟩ := Finset.embeddingSum_mem_Icc (exp_pos (-γ)).le hmem
    simp only [Finset.card_univ, Fintype.card_fin, one_pow, mul_one] at h1 h2
    rw [Real.norm_eq_abs]
    exact abs_le_max_abs_abs (log_le_log hlo h1) (log_le_log (hlo.trans_le h1) h2)
  have hint_cost : ∀ γ : ℝ, Integrable (gibbsCost γ) U := fun γ => by
    have hmeas_E : ∀ σ : Fin n ↪ Fin m,
        Measurable (fun c : Fin n → Fin m → ℝ => ∑ i : Fin n, c i (σ i)) := fun σ =>
      Finset.measurable_sum Finset.univ fun i _ =>
        (measurable_pi_apply (σ i)).comp (measurable_pi_apply i)
    have hmeas_g : Measurable (gibbsCost γ) :=
      (Finset.measurable_sum Finset.univ fun σ _ =>
        ((measurable_const.mul (hmeas_E σ)).neg.exp).mul (hmeas_E σ)).div
        (Finset.measurable_sum Finset.univ fun σ _ => (measurable_const.mul (hmeas_E σ)).neg.exp)
    refine Integrable.of_bound hmeas_g.aestronglyMeasurable (n : ℝ) (hU_box.mono fun c hc => ?_)
    have hZpos : 0 < ∑ σ : Fin n ↪ Fin m, exp (-(γ * ∑ i : Fin n, c i (σ i))) :=
      Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty
    have hnum_nn : 0 ≤ ∑ σ : Fin n ↪ Fin m,
        exp (-(γ * ∑ i : Fin n, c i (σ i))) * ∑ i : Fin n, c i (σ i) :=
      Finset.sum_nonneg fun σ _ => mul_nonneg (exp_pos _).le
        (Finset.sum_nonneg fun i _ => (hc i (σ i)).1)
    have hnum_le : ∑ σ : Fin n ↪ Fin m,
        exp (-(γ * ∑ i : Fin n, c i (σ i))) * ∑ i : Fin n, c i (σ i) ≤
        (n : ℝ) * ∑ σ : Fin n ↪ Fin m, exp (-(γ * ∑ i : Fin n, c i (σ i))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [mul_comm (n : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      calc ∑ i : Fin n, c i (σ i) ≤ ∑ _i : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => (hc i (σ i)).2
        _ = (n : ℝ) := by simp
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nn hZpos.le)]
    exact (div_le_iff₀ hZpos).2 hnum_le
  rw [hlog_eq γ₁ hγ₁, hlog_eq γ₀ hγ₀, ← integral_sub (hint_log γ₁ hγ₁) (hint_log γ₀ hγ₀),
    ← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono ((hint_cost γ₀).const_mul _) ((hint_log γ₁ hγ₁).sub (hint_log γ₀ hγ₀))
      fun c => (log_embeddingSum_exp_sub_bounds hnm c hγ).1,
    integral_mono ((hint_log γ₁ hγ₁).sub (hint_log γ₀ hγ₀)) ((hint_cost γ₁).const_mul _)
      fun c => (log_embeddingSum_exp_sub_bounds hnm c hγ).2⟩

/-- **Corrected conditional free-energy formula with the notes' energy hypothesis (H2)**
(notes Proposition 3, using (1.1) to deduce `D_R → -e(β)` from uniform convergence of the energy
per site `e_n(β') = (1/n) E⟨β' n ∑ c(i, σ(i))⟩` on `[β, 2β]` and continuity of `e` at `β`). -/
theorem tendsto_assignment_freeEnergy_of_cavity_and_energy_limits
    {α β Iμ Iν : ℝ} {e : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (he_cont : ContinuousAt e β)
    (hH1a : Tendsto (fun n : ℕ =>
      -∫ a : Fin (n + 1) → Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ → ℝ,
        log (rowRatio[a](Finset.univ, Finset.univ, Fin.last n))
        ∂weightMatrixLaw[Fin (n + 1), Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊,
          β * ((n + 1 : ℕ) : ℝ)]) atTop (𝓝 (-Iν)))
    (hH1b : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ∀ j < ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ - ⌊(n : ℝ) * (1 + α)⌋₊,
        |(-∫ a : Fin n → Fin (⌊(n : ℝ) * (1 + α)⌋₊ + j + 1) → ℝ,
            log (colRatio[a](Finset.univ, Finset.univ,
              Fin.last (⌊(n : ℝ) * (1 + α)⌋₊ + j)))
            ∂weightMatrixLaw[Fin n,
              Fin (⌊(n : ℝ) * (1 + α)⌋₊ + j + 1), β * ((n + 1 : ℕ) : ℝ)]) - (-Iμ)| ≤ ε)
    (hH2_energy : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ β' ∈ Icc β (2 * β),
      |β' * (∫ c : Fin n → Fin ⌊(n : ℝ) * (1 + α)⌋₊ → ℝ,
          ((∑ σ : Fin n ↪ Fin ⌊(n : ℝ) * (1 + α)⌋₊,
              exp (-(β' * (n : ℝ) * ∑ i : Fin n, c i (σ i))) * ∑ i : Fin n, c i (σ i)) /
            ∑ σ : Fin n ↪ Fin ⌊(n : ℝ) * (1 + α)⌋₊,
              exp (-(β' * (n : ℝ) * ∑ i : Fin n, c i (σ i))))
          ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin ⌊(n : ℝ) * (1 + α)⌋₊ =>
            volume.restrict (Icc (0 : ℝ) 1))) - e β'| ≤ ε) :
    Tendsto (fun N : ℕ =>
      (N : ℝ)⁻¹ * ∫ a : Fin N → Fin ⌊(N : ℝ) * (1 + α)⌋₊ → ℝ,
        log (Z[a](Finset.univ, Finset.univ))
        ∂weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N])
      atTop (𝓝 (-(1 + α) * Iμ - Iν - e β)) := by
  refine tendsto_assignment_freeEnergy_of_cavity_and_scale_limits hα hβ hH1a hH1b ?_
  -- Deduce `D_n → -e β` from `assignment_scale_shift_bounds` (1.1) and `hH2_energy` + `he_cont`
  let M (n : ℕ) : ℕ := ⌊(n : ℝ) * (1 + α)⌋₊
  let U (n : ℕ) : Measure (Fin n → Fin (M n) → ℝ) :=
    Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin (M n) => volume.restrict (Icc (0 : ℝ) 1)
  let E_cost (n : ℕ) (γ : ℝ) : ℝ :=
    ∫ c : Fin n → Fin (M n) → ℝ,
      ((∑ σ : Fin n ↪ Fin (M n), exp (-(γ * ∑ i : Fin n, c i (σ i))) * ∑ i : Fin n, c i (σ i)) /
        ∑ σ : Fin n ↪ Fin (M n), exp (-(γ * ∑ i : Fin n, c i (σ i)))) ∂(U n)
  let e_n (n : ℕ) (β' : ℝ) : ℝ := β' * E_cost n (β' * (n : ℝ))
  -- Lower bound sequence `-e_n n β → -e β`
  have hlo_lim : Tendsto (fun n : ℕ => -e_n n β) atTop (𝓝 (-e β)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hH2_energy (ε / 2) (half_pos hε)] with n hn
    have h1 := hn β ⟨le_rfl, by linarith⟩
    rw [Real.dist_eq, show -e_n n β - -e β = -(e_n n β - e β) by ring, abs_neg]
    exact h1.trans_lt (half_lt_self hε)
  -- Upper bound sequence `-(n / (n + 1)) * e_n n (β * (n + 1) / n) → -e β`
  have hβ'_lim : Tendsto (fun n : ℕ => β * ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 β) := by
    have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      push_cast; field_simp
    simpa [mul_div_assoc] using h1.const_mul β
  have hhi_lim : Tendsto (fun n : ℕ =>
      -((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * e_n n (β * ((n + 1 : ℕ) : ℝ) / (n : ℝ)))
      atTop (𝓝 (-e β)) := by
    have hratio : Tendsto (fun n : ℕ => -((n : ℝ) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 (-1)) := by
      have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
        rw [add_zero] at h
        refine h.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        push_cast; field_simp
      have hinv := (h1.inv₀ one_ne_zero).neg
      rw [inv_one] at hinv
      exact hinv.congr fun n => by rw [inv_div]
    have he_lim : Tendsto (fun n : ℕ => e_n n (β * ((n + 1 : ℕ) : ℝ) / (n : ℝ)))
        atTop (𝓝 (e β)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [eventually_ge_atTop 1, hH2_energy (ε / 2) (half_pos hε),
        (he_cont.tendsto.comp hβ'_lim).eventually (Metric.ball_mem_nhds (e β) (half_pos hε))]
        with n hn1 hn_unif hn_cont
      set β' := β * ((n + 1 : ℕ) : ℝ) / (n : ℝ)
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      have hβ'_mem : β' ∈ Icc β (2 * β) := by
        refine ⟨(le_div_iff₀ hn0).2 (by push_cast; nlinarith),
          (div_le_iff₀ hn0).2 (by push_cast; nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1])⟩
      have h1 := hn_unif β' hβ'_mem
      have h2 : |e β' - e β| < ε / 2 := by
        simpa only [Metric.mem_ball, Real.dist_eq, Function.comp_apply, β'] using hn_cont
      rw [Real.dist_eq]
      calc |e_n n β' - e β| = |(e_n n β' - e β') + (e β' - e β)| := by ring_nf
        _ ≤ |e_n n β' - e β'| + |e β' - e β| := abs_add_le _ _
        _ < ε := by linarith
    simpa using hratio.mul he_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hnm : n ≤ M n := Nat.le_floor (by nlinarith)
    have hγlt : β * (n : ℝ) < β * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hstep := (assignment_scale_shift_bounds hnm (by positivity) hγlt).1
    have hdiff : β * ((n + 1 : ℕ) : ℝ) - β * (n : ℝ) = β := by push_cast; ring
    rw [hdiff] at hstep
    simpa only [e_n, E_cost, U, M, neg_mul] using hstep
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hnm : n ≤ M n := Nat.le_floor (by nlinarith)
    have hγlt : β * (n : ℝ) < β * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hstep := (assignment_scale_shift_bounds hnm (by positivity) hγlt).2
    have hdiff : β * ((n + 1 : ℕ) : ℝ) - β * (n : ℝ) = β := by push_cast; ring
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hγ'_eq : β * ((n + 1 : ℕ) : ℝ) / (n : ℝ) * (n : ℝ) = β * ((n + 1 : ℕ) : ℝ) :=
      div_mul_cancel₀ _ hn0
    have hcoef_eq : -((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * (β * ((n + 1 : ℕ) : ℝ) / (n : ℝ)) = -β := by
      field_simp
    rw [hdiff] at hstep
    refine hstep.trans_eq ?_
    dsimp only [e_n, E_cost, U, M]
    rw [hγ'_eq, ← mul_assoc, hcoef_eq]

end TelescopingAndCorrectedFormula

/-! ### Section 5: Small-ball bounds, log-integrability, and regularity-free refutation -/

section SmallBallAndRegularity

/-- **Small-ball bound from a `Δ`-limit:** if `Δ(θ_N, θ) → 0` for probability measures on `ℝ` and
eventually `θ_N (Iio t) ≤ ENNReal.ofReal (K * t)` for all `t > 0`, then
`θ (Icc 0 t) ≤ ENNReal.ofReal (K * t)` (and hence `θ (Iio t) ≤ ENNReal.ofReal (K * t)`) for
every `t > 0`. Proof: test against the `δ⁻¹`-Lipschitz tent
`f_{t, δ}(x) = max 0 (min 1 ((t + δ - x) / δ))`,
which satisfies `1_{(-∞, t]} ≤ f_{t, δ} ≤ 1_{(-∞, t + δ)}`, pass to the limit `N → ∞` via (7.61),
and let `δ → 0⁺`. -/
theorem measure_Iic_le_of_tendsto_transportCost_edist_sq
    {θs : ℕ → Measure ℝ} [∀ N, IsProbabilityMeasure (θs N)]
    {θ : Measure ℝ} [IsProbabilityMeasure θ]
    (hΔ : Tendsto (fun N => transportCost (fun x y : ℝ => edist x y ^ 2) (θs N) θ) atTop (𝓝 0))
    {K : ℝ} (hK : 0 ≤ K)
    (htail : ∀ t : ℝ, 0 < t → ∀ᶠ N : ℕ in atTop, θs N (Iio t) ≤ ENNReal.ofReal (K * t))
    {t : ℝ} (ht : 0 < t) :
    θ (Iic t) ≤ ENNReal.ofReal (K * t) := by
  -- For any `δ > 0`, show `θ.real (Iic t) ≤ K * (t + δ)`, then let `δ → 0⁺`.
  suffices hreal : θ.real (Iic t) ≤ K * t by
    calc θ (Iic t) = ENNReal.ofReal (θ.real (Iic t)) :=
          (ENNReal.ofReal_toReal (measure_ne_top θ _)).symm
      _ ≤ ENNReal.ofReal (K * t) := ENNReal.ofReal_le_ofReal hreal
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ : ℝ := ε / (K + 1)
  have hδ0 : 0 < δ := by positivity
  -- Define the `(1 / δ)`-Lipschitz tent `f(x) = max 0 (min 1 ((t + δ - x) / δ))`
  let f : ℝ → ℝ := fun x => max 0 (min 1 ((t + δ - x) / δ))
  have hf_bounds : ∀ x : ℝ, 0 ≤ f x ∧ f x ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  set K_lip : NNReal := ⟨δ⁻¹, inv_nonneg.2 hδ0.le⟩
  have hf_lip : LipschitzWith K_lip f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [Real.dist_eq]
    have h1 : |max (0 : ℝ) (min 1 ((t + δ - x) / δ)) - max (0 : ℝ) (min 1 ((t + δ - y) / δ))| ≤
        |min (1 : ℝ) ((t + δ - x) / δ) - min (1 : ℝ) ((t + δ - y) / δ)| := by
      rw [max_comm 0, max_comm 0]
      exact abs_max_sub_max_le_abs _ _ _
    have h2 : |min (1 : ℝ) ((t + δ - x) / δ) - min (1 : ℝ) ((t + δ - y) / δ)| ≤
        |(t + δ - x) / δ - (t + δ - y) / δ| := by
      set a := (t + δ - x) / δ; set b := (t + δ - y) / δ
      rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
      · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right ha, min_eq_right hb]
    have h3 : |(t + δ - x) / δ - (t + δ - y) / δ| = δ⁻¹ * |x - y| := by
      rw [show (t + δ - x) / δ - (t + δ - y) / δ = δ⁻¹ * (y - x) by field_simp; ring,
        abs_mul, abs_of_pos (inv_pos.2 hδ0), abs_sub_comm]
    exact (h1.trans h2).trans_eq h3
  have hf_int : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], Integrable f ρ := fun ρ _ =>
    Integrable.of_bound hf_lip.continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_bounds x).1]; exact (hf_bounds x).2)
  -- `θ.real (Iic t) ≤ ∫ f dθ` since `1_{Iic t} ≤ f`
  have hlo : θ.real (Iic t) ≤ ∫ x, f x ∂θ := by
    have h1 : ∫ x, (Iic t).indicator (1 : ℝ → ℝ) x ∂θ = θ.real (Iic t) :=
      integral_indicator_one measurableSet_Iic
    rw [← h1]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Iic) (hf_int θ)
      fun x => ?_
    by_cases hx : x ∈ Iic t
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      have hge1 : 1 ≤ (t + δ - x) / δ := (one_le_div hδ0).2 (by linarith [Set.mem_Iic.1 hx])
      dsimp only [f]
      rw [min_eq_left hge1, max_eq_right zero_le_one]
    · rw [Set.indicator_of_notMem hx]; exact (hf_bounds x).1
  -- For each `N`, `∫ f d(θs N) ≤ (θs N).real (Iio (t + δ))` since `f ≤ 1_{Iio (t + δ)}`
  have hhi : ∀ N, ∫ x, f x ∂(θs N) ≤ (θs N).real (Iio (t + δ)) := fun N => by
    have h1 : ∫ x, (Iio (t + δ)).indicator (1 : ℝ → ℝ) x ∂(θs N) =
        (θs N).real (Iio (t + δ)) := integral_indicator_one measurableSet_Iio
    rw [← h1]
    refine integral_mono (hf_int (θs N))
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iio) fun x => ?_
    by_cases hx : x ∈ Iio (t + δ)
    · rw [Set.indicator_of_mem hx, Pi.one_apply]; exact (hf_bounds x).2
    · rw [Set.indicator_of_notMem hx]
      have hle0 : (t + δ - x) / δ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [Set.mem_Iio.not.1 hx]) hδ0.le
      dsimp only [f]
      rw [max_eq_left ((min_le_right _ _).trans hle0)]
  -- By (7.61), `∫ f d(θs N) → ∫ f dθ`
  have hlim : Tendsto (fun N => ∫ x, f x ∂(θs N)) atTop (𝓝 (∫ x, f x ∂θ)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have hrad : 0 < ENNReal.ofReal ((δ * η / 2) ^ 2) := ENNReal.ofReal_pos.2 (by positivity)
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 hΔ) _ hrad] with N hN
    have hsq := ofReal_sq_integral_sub_le_transportCost (μ := θs N) (ν := θ)
      hf_lip (hf_int (θs N)) (hf_int θ)
    have hle : (∫ x, f x ∂(θs N) - ∫ x, f x ∂θ) ^ 2 ≤ (η / 2) ^ 2 := by
      have h1 : ENNReal.ofReal ((∫ x, f x ∂(θs N) - ∫ x, f x ∂θ) ^ 2) ≤
          ENNReal.ofReal ((η / 2) ^ 2) := by
        have hKeq : (K_lip : ℝ≥0∞) ^ 2 = ENNReal.ofReal (δ⁻¹ ^ 2) := by
          rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]; push_cast; rfl
        calc ENNReal.ofReal ((∫ x, f x ∂(θs N) - ∫ x, f x ∂θ) ^ 2)
            ≤ (K_lip : ℝ≥0∞) ^ 2 *
                transportCost (fun x y : ℝ => edist x y ^ 2) (θs N) θ := hsq
          _ ≤ ENNReal.ofReal (δ⁻¹ ^ 2) * ENNReal.ofReal ((δ * η / 2) ^ 2) := by
              rw [hKeq]; exact mul_le_mul_right hN _
          _ = ENNReal.ofReal ((η / 2) ^ 2) := by
              rw [← ENNReal.ofReal_mul (sq_nonneg _)]
              congr 1; field_simp
      exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 h1
    rw [Real.dist_eq]
    nlinarith [sq_abs (∫ x, f x ∂(θs N) - ∫ x, f x ∂θ),
      abs_nonneg (∫ x, f x ∂(θs N) - ∫ x, f x ∂θ)]
  -- Pick `N` large so `∫ f dθ ≤ ∫ f d(θs N) + δ` and `(θs N).real (Iio (t + δ)) ≤ K * (t + δ)`
  have hclose := hlim.eventually (Metric.ball_mem_nhds (∫ x, f x ∂θ) hδ0)
  obtain ⟨N, hN_close, hN_tail⟩ := (hclose.and (htail (t + δ) (by linarith))).exists
  have h1 : ∫ x, f x ∂θ ≤ ∫ x, f x ∂(θs N) + δ := by
    have := (Metric.mem_ball.1 hN_close).le
    rw [Real.dist_eq, abs_le] at this
    linarith
  have h2 : (θs N).real (Iio (t + δ)) ≤ K * (t + δ) :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK (by linarith)) hN_tail
  have hKδ : (K + 1) * δ = ε := mul_div_cancel₀ ε (by positivity)
  linarith [hhi N]

/-- **Log-integrability and a.e. positivity from a linear small-ball bound and finite moment:**
if `θ` is a probability measure supported on `[0, ∞)` with finite second moment and
`θ (Iic t) ≤ ENNReal.ofReal (K * t)` for all `t > 0`, then:
1. `∀ᵐ x ∂θ, 0 < x` (no atom at `0`);
2. `Integrable (fun x : ℝ => x) θ`;
3. `Integrable (fun x : ℝ => log x) θ`. -/
theorem ae_pos_and_integrable_log_of_smallBall
    {θ : Measure ℝ} [IsProbabilityMeasure θ]
    (hsupp : θ (Ici (0 : ℝ)) = 1)
    (hmom2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂θ < ⊤)
    {K : ℝ} (hK : 0 ≤ K)
    (hball : ∀ t : ℝ, 0 < t → θ (Iic t) ≤ ENNReal.ofReal (K * t)) :
    (∀ᵐ x ∂θ, 0 < x) ∧ Integrable (fun x : ℝ => x) θ ∧
      Integrable (fun x : ℝ => log x) θ := by
  have hae_nn : ∀ᵐ x ∂θ, 0 ≤ x :=
    ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Ici).2 hsupp)
  -- (1) `θ {0} = 0`, hence `0 < x` a.e.
  have hzero : θ ({0} : Set ℝ) = 0 := by
    refine le_antisymm ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rw [zero_add]
    have hε0 : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
    set t : ℝ := (ε : ℝ) / (K + 1)
    have ht0 : 0 < t := by positivity
    calc θ ({0} : Set ℝ) ≤ θ (Iic t) :=
          measure_mono fun x hx => by
            rw [Set.mem_singleton_iff] at hx
            rw [hx]; exact ht0.le
      _ ≤ ENNReal.ofReal (K * t) := hball t ht0
      _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal (by
          rw [show K * t = (K / (K + 1)) * (ε : ℝ) by dsimp only [t]; ring]
          exact mul_le_of_le_one_left hε0.le ((div_le_one (by positivity)).2 (by linarith)))
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  have hae_pos : ∀ᵐ x ∂θ, 0 < x := by
    have hne : ∀ᵐ x ∂θ, x ≠ 0 := by rwa [ae_iff, show {x : ℝ | ¬x ≠ 0} = {0} by ext; simp]
    filter_upwards [hae_nn, hne] with x hx0 hne0
    exact lt_of_le_of_ne hx0 (Ne.symm hne0)
  -- (2) `Integrable id θ` from finite second moment (`x ≤ 1 + x²`)
  have hint_id : Integrable (fun x : ℝ => x) θ := by
    refine ⟨aestronglyMeasurable_id, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hle : ∀ x : ℝ, ‖x‖ₑ ≤ 1 + ‖x‖ₑ ^ (2 : ℝ) := fun x => by
      rcases le_total ‖x‖ₑ 1 with h1 | h1
      · exact h1.trans le_self_add
      · refine le_trans ?_ le_add_self
        calc ‖x‖ₑ = ‖x‖ₑ ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
          _ ≤ ‖x‖ₑ ^ (2 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    exact (lintegral_mono hle).trans_lt (by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hmom2⟩)
  -- (3) `Integrable log θ`: `|log x| ≤ x + x ^ (-1/2)`, and `∫⁻ x^(-1/2) < ⊤` from `hball`
  have hint_neg : ∫⁻ x, ENNReal.ofReal (x ^ (-(1 / 2 : ℝ))) ∂θ < ⊤ := by
    have hf : Measurable fun x : ℝ => x ^ (-(1 / 2 : ℝ)) := measurable_id.pow_const _
    have hnn : ∀ᵐ x ∂θ, 0 ≤ x ^ (-(1 / 2 : ℝ)) := hae_nn.mono fun x hx => rpow_nonneg hx _
    rw [lintegral_eq_lintegral_meas_lt θ hnn hf.aemeasurable]
    have htail_t : ∀ t : ℝ, 0 < t →
        θ {x : ℝ | t < x ^ (-(1 / 2 : ℝ))} ≤ ENNReal.ofReal (K * t ^ (-2 : ℝ)) := fun t ht => by
      have hsub : {x : ℝ | t < x ^ (-(1 / 2 : ℝ))} ⊆ Iic (t ^ (-2 : ℝ)) := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx
        by_cases hx0 : x ≤ 0
        · exact hx0.trans (rpow_nonneg ht.le _)
        · push Not at hx0
          have h1 : x ^ (1 / 2 : ℝ) < t⁻¹ := by
            rw [rpow_neg hx0.le] at hx
            exact (lt_inv_comm₀ ht (rpow_pos_of_pos hx0 _)).1 hx
          have h2 : x < (t⁻¹) ^ (2 : ℝ) := by
            have := rpow_lt_rpow (rpow_nonneg hx0.le _) h1 two_pos
            rwa [← rpow_mul hx0.le, show (1 / 2 : ℝ) * 2 = 1 by norm_num, rpow_one] at this
          rw [inv_rpow ht.le, ← rpow_neg ht.le] at h2
          exact h2.le
      exact (measure_mono hsub).trans (hball _ (rpow_pos_of_pos ht _))
    calc ∫⁻ t in Ioi (0 : ℝ), θ {x : ℝ | t < x ^ (-(1 / 2 : ℝ))}
        ≤ (∫⁻ _t in Ioc (0 : ℝ) 1, θ Set.univ) +
            ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (K * t ^ (-2 : ℝ)) := by
          rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, lintegral_union measurableSet_Ioi
            (Ioc_disjoint_Ioi le_rfl)]
          exact add_le_add (lintegral_mono fun _ => measure_mono (Set.subset_univ _))
            (setLIntegral_mono' measurableSet_Ioi fun t ht => htail_t t (zero_lt_one.trans ht))
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨by simp,
          ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul K
            |>.lintegral_lt_top)⟩
  have hint_neg' : Integrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) θ :=
    (lintegral_ofReal_ne_top_iff_integrable (measurable_id.pow_const _).aestronglyMeasurable
      (hae_nn.mono fun x hx => rpow_nonneg hx _)).1 hint_neg.ne
  have hint_log : Integrable (fun x : ℝ => log x) θ := by
    refine Integrable.mono' ((hint_id.add (hint_neg'.const_mul 2)).add (integrable_const (1 : ℝ)))
      measurable_log.aestronglyMeasurable (hae_pos.mono fun x hx => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : log (x ^ (-(1 / 2 : ℝ))) ≤ x ^ (-(1 / 2 : ℝ)) :=
        (log_le_sub_one_of_pos (rpow_pos_of_pos hx _)).trans (by linarith)
      rw [log_rpow hx] at h1
      have : 0 ≤ x := hx.le
      linarith
    · have h1 : log x ≤ x := (log_le_sub_one_of_pos hx).trans (by linarith)
      have h2 : 0 ≤ x ^ (-(1 / 2 : ℝ)) := rpow_nonneg hx.le _
      linarith
  exact ⟨hae_pos, hint_id, hint_log⟩

/-- **General small-ball bound for a single column ratio `u_{N, M}(j)` at scale `γ`** (Talagrand,
Section 7.6, source line 17342): for any `N ≥ 1`, `M ≥ N + 1`, `γ ≥ 1`, slack `s > 0` with
`s ≤ (M - N : ℕ)` and `16 * γ ≤ s`, `j : Fin M`, and `t > 0`,
`P(u_{N, M}(j) < t) ≤ ENNReal.ofReal ((1 + (1 + 2 * (2 e γ / s) ^ 4) * N / γ) * t)`. -/
theorem measure_colRatio_lt_le_of_slack {N M : ℕ} {γ s : ℝ} (hN : 1 ≤ N) (hMN : N + 1 ≤ M)
    (hγ : 1 ≤ γ) (hs : s ≤ (M - N : ℕ)) (hγs : 16 * γ ≤ s) (j : Fin M) {t : ℝ} (ht : 0 < t) :
    weightMatrixLaw[Fin N, Fin M, γ] {a | colRatio[a](Finset.univ, Finset.univ, j) < t} ≤
      ENNReal.ofReal ((1 + (1 + 2 * (2 * exp 1 * γ / s) ^ 4) * (N : ℝ) / γ) * t) := by
  set P := weightMatrixLaw[Fin N, Fin M, γ]
  let M4 : ℝ := 2 * (2 * exp 1 * γ / s) ^ 4
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hs0 : 0 < s := by linarith
  have : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul _
  rcases le_or_gt 1 t with ht1 | ht1
  · calc P {a | colRatio[a](Finset.univ, Finset.univ, j) < t}
        ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal ((1 + (1 + M4) * (N : ℝ) / γ) * t) := ENNReal.ofReal_le_ofReal (by
          have : (0 : ℝ) ≤ (1 + M4) * (N : ℝ) / γ := by positivity
          nlinarith)
  have hpos_w : ∀ᵐ x ∂weightLaw[γ], 0 < x :=
    (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ h => (exp_pos _).trans_le h.1
  have hST_er : (Finset.univ : Finset (Fin N)).card ≤
      ((Finset.univ : Finset (Fin M)).erase j).card := by
    simp only [Finset.card_univ, Fintype.card_fin, card_erase_of_mem (Finset.mem_univ j)]; omega
  have hlaw := map_cavityU_insert_eq_map_inv_one_add (ι := Fin N) (κ := Fin M)
    (ρ := weightLaw[γ]) hpos_w (S := Finset.univ)
    (T := Finset.univ.erase j) (j := j) (notMem_erase j _) hST_er
  rw [insert_erase (Finset.mem_univ j)] at hlaw
  set Qu := Measure.pi fun _ : Fin N => weightLaw[γ]
  have hmeas_u :
      Measurable (fun a : Fin N → Fin M → ℝ => colRatio[a](Finset.univ, Finset.univ, j)) :=
    (measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)
  have hmeas_inv : Measurable (fun p : (Fin N → Fin M → ℝ) × (Fin N → ℝ) =>
      (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ.erase j, k))⁻¹) := by
    fun_prop
  have hmeas_eq : P {a | colRatio[a](Finset.univ, Finset.univ, j) < t} =
      (P.prod Qu) {p | (1 + ∑ k : Fin N, p.2 k *
        rowRatio[p.1](Finset.univ, Finset.univ.erase j, k))⁻¹ < t} := by
    have h1 := congrArg (fun ν : Measure ℝ => ν (Iio t)) hlaw
    rwa [Measure.map_apply hmeas_u measurableSet_Iio,
      Measure.map_apply hmeas_inv measurableSet_Iio] at h1
  rw [hmeas_eq]
  let S : (Fin N → Fin M → ℝ) × (Fin N → ℝ) → ℝ := fun p =>
    1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ.erase j, k)
  have hS_meas : Measurable S := by fun_prop
  have hae_P : ∀ᵐ a ∂P, ∀ x y, 0 < a x y := ae_all_iff.2 fun x => ae_all_iff.2 fun y =>
    ((measurePreserving_eval (fun _ : Fin M => weightLaw[γ]) y).comp
      (measurePreserving_eval (fun _ : Fin N =>
        Measure.pi fun _ : Fin M => weightLaw[γ]) x)).quasiMeasurePreserving.ae hpos_w
  have hae_Q : ∀ᵐ c ∂Qu, ∀ k, 0 < c k := ae_all_iff.2 fun k =>
    (measurePreserving_eval (fun _ : Fin N => weightLaw[γ]) k).quasiMeasurePreserving.ae hpos_w
  have hsub' : ∀ᵐ p ∂(P.prod Qu), (S p)⁻¹ < t → ENNReal.ofReal t⁻¹ ≤ ENNReal.ofReal (S p) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst.ae hae_P).and
      (Measure.quasiMeasurePreserving_snd.ae hae_Q)] with ⟨a, c⟩ ⟨ha, hc⟩ hp
    have hSp : 0 < S (a, c) := by
      dsimp only [S]
      have hsum_nn : 0 ≤ ∑ k : Fin N, c k * rowRatio[a](Finset.univ, Finset.univ.erase j, k) :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hc k).le
          (div_nonneg (Finset.embeddingSum_nonneg fun x _ y _ => (ha x y).le)
            (Finset.embeddingSum_nonneg fun x _ y _ => (ha x y).le))
      linarith
    exact ENNReal.ofReal_le_ofReal ((inv_lt_comm₀ hSp ht).1 hp).le
  have hmarkov : (P.prod Qu) {p | (S p)⁻¹ < t} ≤
      (∫⁻ p, ENNReal.ofReal (S p) ∂(P.prod Qu)) / ENNReal.ofReal t⁻¹ := by
    have h1 : (P.prod Qu) {p | (S p)⁻¹ < t} ≤
        (P.prod Qu) {p | ENNReal.ofReal t⁻¹ ≤ ENNReal.ofReal (S p)} :=
      measure_mono_ae (hsub'.mono fun _ h => h)
    refine h1.trans ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (inv_pos.2 ht)).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact mul_meas_ge_le_lintegral₀ (hS_meas.ennreal_ofReal.aemeasurable) _
  have hint_S : ∫⁻ p, ENNReal.ofReal (S p) ∂(P.prod Qu) ≤
      ENNReal.ofReal (1 + (1 + M4) * (N : ℝ) / γ) := by
    have hae_prod : ∀ᵐ p : (Fin N → Fin M → ℝ) × (Fin N → ℝ) ∂(P.prod Qu),
        ENNReal.ofReal (S p) = 1 + ∑ k : Fin N, ENNReal.ofReal (p.2 k) *
          ENNReal.ofReal (rowRatio[p.1](Finset.univ, Finset.univ.erase j, k)) := by
      filter_upwards [(Measure.quasiMeasurePreserving_fst.ae hae_P).and
        (Measure.quasiMeasurePreserving_snd.ae hae_Q)] with ⟨a, c⟩ ⟨ha, hc⟩
      have hterm_nn : ∀ k : Fin N, 0 ≤ c k * rowRatio[a](Finset.univ, Finset.univ.erase j, k) :=
        fun k => mul_nonneg (hc k).le (div_nonneg
          (Finset.embeddingSum_nonneg fun x _ y _ => (ha x y).le)
          (Finset.embeddingSum_nonneg fun x _ y _ => (ha x y).le))
      dsimp only [S]
      rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun k _ => hterm_nn k),
        ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg fun k _ => hterm_nn k]
      congr 1; refine Finset.sum_congr rfl fun k _ => ENNReal.ofReal_mul (hc k).le
    rw [lintegral_congr_ae hae_prod, lintegral_add_left measurable_const, lintegral_const,
      measure_univ, mul_one,
      lintegral_finsetSum _ fun k _ =>
        (by fun_prop : Measurable fun p : (Fin N → Fin M → ℝ) × (Fin N → ℝ) =>
          ENNReal.ofReal (p.2 k) *
            ENNReal.ofReal (rowRatio[p.1](Finset.univ, Finset.univ.erase j, k)))]
    have hc_le : ∀ k : Fin N, ∫⁻ c, ENNReal.ofReal (c k) ∂Qu ≤ ENNReal.ofReal (1 / γ) := fun k => by
      have hmp := measurePreserving_eval (fun _ : Fin N => weightLaw[γ]) k
      have hEq : ∫⁻ c, ENNReal.ofReal (c k) ∂Qu = ∫⁻ x, ENNReal.ofReal x ∂weightLaw[γ] := by
        have h := lintegral_map (μ := Qu) measurable_id.ennreal_ofReal hmp.measurable
        rw [hmp.map_eq] at h; exact h.symm
      rw [hEq]
      have hint_id : Integrable (fun x : ℝ => x) weightLaw[γ] :=
        Integrable.of_bound aestronglyMeasurable_id 1
          ((ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ h => by
            rw [Real.norm_eq_abs, abs_of_nonneg ((exp_pos _).le.trans h.1)]; exact h.2)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_id (hpos_w.mono fun _ h => h.le)]
      exact ENNReal.ofReal_le_ofReal (integral_map_exp_neg_mul_le hγ0)
    have hw_le : ∀ k : Fin N,
        ∫⁻ a, ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ.erase j, k)) ∂P ≤
          ENNReal.ofReal (1 + M4) := fun k => by
      have hs' : s ≤ (((Finset.univ : Finset (Fin M)).erase j).card -
          ((Finset.univ : Finset (Fin N)).erase k).card : ℕ) := by
        simp only [Finset.card_univ, Fintype.card_fin,
          card_erase_of_mem (Finset.mem_univ j), card_erase_of_mem (Finset.mem_univ k)]
        have hsub : M - 1 - (N - 1) = M - N := by omega
        rw [hsub]; exact hs
      have h4 := lintegral_ofReal_pow_four_cavityW_le_uniformCost (ι := Fin N) (κ := Fin M) hγ
        (S := Finset.univ) (T := Finset.univ.erase j) (i := k) (Finset.mem_univ k) hs' hγs
      have hpt : ∀ a : Fin N → Fin M → ℝ,
          ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ.erase j, k)) ≤
            1 + ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ.erase j, k) ^ 4) := fun a => by
        set x := rowRatio[a](Finset.univ, Finset.univ.erase j, k)
        rcases le_total x 1 with hx1 | hx1
        · exact (ENNReal.ofReal_le_one.2 hx1).trans le_self_add
        · refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self
          have hx2 : x ≤ x ^ 2 := by nlinarith
          have hx4 : x ^ 2 ≤ x ^ 4 := by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]; nlinarith
          exact hx2.trans hx4
      calc ∫⁻ a, ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ.erase j, k)) ∂P
          ≤ ∫⁻ a, (1 + ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ.erase j, k) ^ 4)) ∂P :=
            lintegral_mono hpt
        _ = 1 + ∫⁻ a, ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ.erase j, k) ^ 4) ∂P := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        _ ≤ 1 + ENNReal.ofReal M4 := add_le_add le_rfl h4
        _ = ENNReal.ofReal (1 + M4) := by
            rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
    have hprod_term : ∀ k : Fin N,
        ∫⁻ p : (Fin N → Fin M → ℝ) × (Fin N → ℝ),
          ENNReal.ofReal (p.2 k) *
            ENNReal.ofReal (rowRatio[p.1](Finset.univ, Finset.univ.erase j, k)) ∂(P.prod Qu) =
        (∫⁻ c, ENNReal.ofReal (c k) ∂Qu) *
          (∫⁻ a, ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ.erase j, k)) ∂P) :=
        fun k => by
      have hcomm : ∀ p : (Fin N → Fin M → ℝ) × (Fin N → ℝ),
          ENNReal.ofReal (p.2 k) *
            ENNReal.ofReal (rowRatio[p.1](Finset.univ, Finset.univ.erase j, k)) =
          ENNReal.ofReal (rowRatio[p.1](Finset.univ, Finset.univ.erase j, k)) *
            ENNReal.ofReal (p.2 k) := fun p => mul_comm _ _
      simp_rw [hcomm]
      rw [lintegral_prod_mul (f := fun a : Fin N → Fin M → ℝ =>
            ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ.erase j, k)))
          (g := fun c : Fin N → ℝ => ENNReal.ofReal (c k))
          (((measurable_embeddingSum _ _).div
            (measurable_embeddingSum _ _)).ennreal_ofReal.aemeasurable)
          ((measurable_pi_apply k).ennreal_ofReal.aemeasurable), mul_comm]
    simp_rw [hprod_term]
    calc 1 + ∑ k : Fin N, (∫⁻ c, ENNReal.ofReal (c k) ∂Qu) *
            (∫⁻ a, ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ.erase j, k)) ∂P)
        ≤ 1 + ∑ _k : Fin N, ENNReal.ofReal (1 / γ) * ENNReal.ofReal (1 + M4) := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => mul_le_mul' (hc_le k) (hw_le k))
      _ = 1 + (N : ℝ≥0∞) * ENNReal.ofReal ((1 + M4) / γ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; rw [one_div_mul_eq_div]
      _ = ENNReal.ofReal (1 + (1 + M4) * (N : ℝ) / γ) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
            ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
          congr 1; ring
  calc (P.prod Qu) {p | (S p)⁻¹ < t}
      ≤ (∫⁻ p, ENNReal.ofReal (S p) ∂(P.prod Qu)) / ENNReal.ofReal t⁻¹ := hmarkov
    _ ≤ ENNReal.ofReal (1 + (1 + M4) * (N : ℝ) / γ) / ENNReal.ofReal t⁻¹ :=
        ENNReal.div_le_div_right hint_S _
    _ = ENNReal.ofReal ((1 + (1 + M4) * (N : ℝ) / γ) * t) := by
        rw [ENNReal.ofReal_inv_of_pos ht, ENNReal.div_eq_inv_mul, inv_inv, mul_comm,
          ← ENNReal.ofReal_mul (by positivity)]

/-- **Small-ball bound for a single column ratio `u_{N, M}(j)`** (Talagrand, Section 7.6,
source line 17342): for `0 < β ≤ α / 80`, `β N ≥ 1`, `M = ⌊N(1 + α)⌋`, `j : Fin M`, and every
`t > 0`, `P(u_{N, M}(j) < t) ≤ ENNReal.ofReal (K_u * t)` with an explicit constant `K_u`
independent of `N` and `t`. -/
theorem measure_colRatio_lt_le_uniformCost {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ80 : β ≤ α / 80) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (j : Fin ⌊(N : ℝ) * (1 + α)⌋₊) (t : ℝ), 0 < t →
        weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N]
          {a | colRatio[a](Finset.univ, Finset.univ, j) < t} ≤ ENNReal.ofReal (K * t) := by
  let M4 : ℝ := 2 * (4 * exp 1 * β / α) ^ 4
  refine ⟨1 + (1 + M4) / β, by positivity, ?_⟩
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (1 / β) (max 2 (6 / α)))
  filter_upwards [eventually_ge_atTop (max N₁ 2)] with N hN
  set M := ⌊(N : ℝ) * (1 + α)⌋₊
  intro j t ht
  have hN_ge1 : (N₁ : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hγ : 1 ≤ β * (N : ℝ) := by
    have := (div_lt_iff₀ hβ0).1 (lt_of_lt_of_le ((le_max_left _ _).trans_lt hN₁) hN_ge1); linarith
  have hαN : 6 < α * N := (div_lt_iff₀ hα).1
    (lt_of_lt_of_le (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN₁) hN_ge1) |>.trans_eq
    (mul_comm _ _)
  have hM_ge : (N : ℝ) * (1 + α) - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
  have hMN1 : N + 1 ≤ M := by
    have : ((N + 1 : ℕ) : ℝ) < (M : ℝ) := by push_cast; nlinarith
    exact (Nat.cast_lt.1 this).le
  have hs : α * (N : ℝ) / 2 ≤ (M - N : ℕ) := by rw [Nat.cast_sub (by omega : N ≤ M)]; nlinarith
  have hbd := measure_colRatio_lt_le_of_slack (by omega) hMN1 hγ hs (by nlinarith) j ht
  refine hbd.trans_eq ?_
  congr 2
  have h1 : 2 * exp 1 * (β * (N : ℝ)) / (α * (N : ℝ) / 2) = 4 * exp 1 * β / α := by
    field_simp; ring
  rw [h1]; dsimp only [M4]; field_simp

/-- **Small-ball bound for a single row ratio `w_{N, M}(i)`** (Talagrand, Section 7.6,
source line 17342): for `0 < β`, `β N ≥ 1`, `M = ⌊N(1 + α)⌋`, `i : Fin N`, and every `t > 0`,
`P(w_{N, M}(i) < t) ≤ ENNReal.ofReal (((1 + α) / β) * t)`.
Proof: `w(i) = (∑_l a(i, l) u_{N-1, M}(l))⁻¹ < t` implies `∑_l a(i, l) u_{N-1, M}(l) > t⁻¹`;
since `u_{N-1, M}(l) ≤ 1`, Markov's inequality gives
`P(w(i) < t) ≤ t * E[∑_l a(i, l)] ≤ t * M / (β N) ≤ ((1 + α) / β) * t`. -/
theorem measure_rowRatio_lt_le_uniformCost {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (i : Fin N) (t : ℝ), 0 < t →
        weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N]
          {a | rowRatio[a](Finset.univ, Finset.univ, i) < t} ≤
            ENNReal.ofReal (((1 + α) / β) * t) := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / β)
  filter_upwards [eventually_ge_atTop (max N₁ 1)] with N hN i t ht
  set M := ⌊(N : ℝ) * (1 + α)⌋₊
  set P := weightMatrixLaw[Fin N, Fin M, β * N]
  have hNpos : 0 < N := by have := le_trans (le_max_right _ _) hN; omega
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hNpos
  have hγ : 1 ≤ β * (N : ℝ) := by
    have h1 : (N₁ : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_left _ _) hN
    linarith [(div_lt_iff₀ hβ0).1 (hN₁.trans_le h1)]
  have hγ0 : 0 < β * (N : ℝ) := zero_lt_one.trans_le hγ
  have hMN : N ≤ M := Nat.le_floor (by nlinarith)
  have hMle : (M : ℝ) ≤ (N : ℝ) * (1 + α) := Nat.floor_le (by positivity)
  have : IsProbabilityMeasure weightLaw[β * (N : ℝ)] := isProbabilityMeasure_map_exp_neg_mul _
  have hpos_w : ∀ᵐ x ∂weightLaw[β * (N : ℝ)], 0 < x :=
    (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ h => (exp_pos _).trans_le h.1
  have hST_er : ((Finset.univ : Finset (Fin N)).erase i).card ≤
      (Finset.univ : Finset (Fin M)).card := by
    simp only [Finset.card_univ, Fintype.card_fin, card_erase_of_mem (Finset.mem_univ i)]
    omega
  have hlaw := map_cavityW_insert_eq_map_inv_sum (ι := Fin N) (κ := Fin M)
    (ρ := weightLaw[β * (N : ℝ)]) hpos_w (S := Finset.univ.erase i)
    (T := Finset.univ) (i := i) (notMem_erase i _) hST_er
  rw [insert_erase (Finset.mem_univ i)] at hlaw
  set Qw := Measure.pi fun _ : Fin M => weightLaw[β * (N : ℝ)]
  have hmeas_w :
      Measurable (fun a : Fin N → Fin M → ℝ => rowRatio[a](Finset.univ, Finset.univ, i)) :=
    (measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)
  have hmeas_inv : Measurable (fun p : (Fin N → Fin M → ℝ) × (Fin M → ℝ) =>
      (∑ j : Fin M, p.2 j * colRatio[p.1](Finset.univ.erase i, Finset.univ, j))⁻¹) := by
    fun_prop
  have hmeas_eq : P {a | rowRatio[a](Finset.univ, Finset.univ, i) < t} =
      (P.prod Qw) {p | (∑ j : Fin M, p.2 j *
        colRatio[p.1](Finset.univ.erase i, Finset.univ, j))⁻¹ < t} := by
    have h1 := congrArg (fun ν : Measure ℝ => ν (Iio t)) hlaw
    rwa [Measure.map_apply hmeas_w measurableSet_Iio,
      Measure.map_apply hmeas_inv measurableSet_Iio] at h1
  rw [hmeas_eq]
  -- `∑ j, r j * u(j) ≤ ∑ j, r j` a.e., so `(∑ r u)⁻¹ < t` implies `t⁻¹ ≤ ∑ j, r j`
  let Rsum : (Fin N → Fin M → ℝ) × (Fin M → ℝ) → ℝ := fun p => ∑ j : Fin M, p.2 j
  have hR_meas : Measurable Rsum := by fun_prop
  have hae_P : ∀ᵐ a ∂P, ∀ x y, 0 < a x y := ae_all_iff.2 fun x => ae_all_iff.2 fun y =>
    ((measurePreserving_eval (fun _ : Fin M => weightLaw[β * (N : ℝ)]) y).comp
      (measurePreserving_eval (fun _ : Fin N =>
        Measure.pi fun _ : Fin M => weightLaw[β * (N : ℝ)]) x)).quasiMeasurePreserving.ae hpos_w
  have hae_Q : ∀ᵐ r ∂Qw, ∀ j, 0 < r j := ae_all_iff.2 fun j =>
    (measurePreserving_eval (fun _ : Fin M => weightLaw[β * (N : ℝ)]) j).quasiMeasurePreserving.ae
      hpos_w
  have hsub : ({p : (Fin N → Fin M → ℝ) × (Fin M → ℝ) |
      (∑ j : Fin M, p.2 j * colRatio[p.1](Finset.univ.erase i, Finset.univ, j))⁻¹ < t} : Set _)
      ≤ᵐ[P.prod Qw] {p | ENNReal.ofReal t⁻¹ ≤ ENNReal.ofReal (Rsum p)} := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst.ae hae_P).and
      (Measure.quasiMeasurePreserving_snd.ae hae_Q)] with ⟨a, r⟩ ⟨ha, hr⟩ hp
    have hZ : 0 < Z[a](Finset.univ.erase i, (Finset.univ : Finset (Fin M))) :=
      Finset.embeddingSum_pos (fun x _ y _ => ha x y) hST_er
    have hsum_u : ∑ j : Fin M, colRatio[a](Finset.univ.erase i, Finset.univ, j) =
        (M - (N - 1) : ℕ) := by
      simpa [Finset.card_univ, Fintype.card_fin, card_erase_of_mem (Finset.mem_univ i)]
        using sum_embeddingSum_erase_div (S := Finset.univ.erase i) (T := Finset.univ) a hZ.ne'
    have hSp : 0 < ∑ j : Fin M, r j * colRatio[a](Finset.univ.erase i, Finset.univ, j) := by
      have hmin_pos : 0 < Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ r :=
        (Finset.lt_inf'_iff _).2 fun j _ => hr j
      have hpos_sum : (0 : ℝ) < (M - (N - 1) : ℕ) := Nat.cast_pos.2 (by omega)
      calc 0 < (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ r) *
              ∑ j : Fin M, colRatio[a](Finset.univ.erase i, Finset.univ, j) := by
            rw [hsum_u]; exact mul_pos hmin_pos hpos_sum
        _ = ∑ j : Fin M, (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ r) *
              colRatio[a](Finset.univ.erase i, Finset.univ, j) := Finset.mul_sum _ _ _
        _ ≤ ∑ j : Fin M, r j * colRatio[a](Finset.univ.erase i, Finset.univ, j) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
              (Finset.inf'_le r (Finset.mem_univ j))
              (embeddingSum_erase_div_nonneg fun x _ y _ => (ha x y).le)
    have hle_R : ∑ j : Fin M, r j * colRatio[a](Finset.univ.erase i, Finset.univ, j) ≤
        Rsum (a, r) :=
      Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hr j).le
        (embeddingSum_erase_div_le_one fun x _ y _ => (ha x y).le)
    exact ENNReal.ofReal_le_ofReal (((inv_lt_comm₀ hSp ht).1 hp).le.trans hle_R)
  have hmarkov : (P.prod Qw) {p | (∑ j : Fin M, p.2 j *
        colRatio[p.1](Finset.univ.erase i, Finset.univ, j))⁻¹ < t} ≤
      (∫⁻ p, ENNReal.ofReal (Rsum p) ∂(P.prod Qw)) / ENNReal.ofReal t⁻¹ := by
    refine (measure_mono_ae hsub).trans ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (inv_pos.2 ht)).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact mul_meas_ge_le_lintegral₀ (hR_meas.ennreal_ofReal.aemeasurable) _
  have hint_R : ∫⁻ p, ENNReal.ofReal (Rsum p) ∂(P.prod Qw) ≤ ENNReal.ofReal ((1 + α) / β) := by
    have hae_R : ∀ᵐ p : (Fin N → Fin M → ℝ) × (Fin M → ℝ) ∂(P.prod Qw),
        ENNReal.ofReal (Rsum p) = ∑ j : Fin M, ENNReal.ofReal (p.2 j) :=
      (Measure.quasiMeasurePreserving_snd.ae hae_Q).mono fun ⟨_, r⟩ hr =>
        ENNReal.ofReal_sum_of_nonneg fun j _ => (hr j).le
    rw [lintegral_congr_ae hae_R,
      lintegral_finsetSum _ fun j _ =>
        (by fun_prop : Measurable fun p : (Fin N → Fin M → ℝ) × (Fin M → ℝ) =>
          ENNReal.ofReal (p.2 j))]
    have hr_le : ∀ j : Fin M,
        ∫⁻ p : (Fin N → Fin M → ℝ) × (Fin M → ℝ), ENNReal.ofReal (p.2 j) ∂(P.prod Qw) ≤
          ENNReal.ofReal (1 / (β * (N : ℝ))) := fun j => by
      rw [lintegral_prod _
        ((measurable_pi_apply j).comp measurable_snd).ennreal_ofReal.aemeasurable]
      simp only [lintegral_const, measure_univ, mul_one]
      have hmp := measurePreserving_eval (fun _ : Fin M => weightLaw[β * (N : ℝ)]) j
      have hEq : ∫⁻ r, ENNReal.ofReal (r j) ∂Qw =
          ∫⁻ x, ENNReal.ofReal x ∂weightLaw[β * (N : ℝ)] := by
        have h := lintegral_map (μ := Qw) measurable_id.ennreal_ofReal hmp.measurable
        rw [hmp.map_eq] at h
        exact h.symm
      rw [hEq]
      have hint_id : Integrable (fun x : ℝ => x) weightLaw[β * (N : ℝ)] :=
        Integrable.of_bound aestronglyMeasurable_id 1
          ((ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ h => by
            rw [Real.norm_eq_abs, abs_of_nonneg ((exp_pos _).le.trans h.1)]; exact h.2)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_id (hpos_w.mono fun _ h => h.le)]
      exact ENNReal.ofReal_le_ofReal (integral_map_exp_neg_mul_le hγ0)
    calc ∑ j : Fin M,
            ∫⁻ p : (Fin N → Fin M → ℝ) × (Fin M → ℝ), ENNReal.ofReal (p.2 j) ∂(P.prod Qw)
        ≤ ∑ _j : Fin M, ENNReal.ofReal (1 / (β * (N : ℝ))) := Finset.sum_le_sum fun j _ => hr_le j
      _ = ENNReal.ofReal ((M : ℝ) / (β * (N : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M), mul_one_div]
      _ ≤ ENNReal.ofReal ((1 + α) / β) := ENNReal.ofReal_le_ofReal (by
          rw [div_le_div_iff₀ (by positivity) hβ0]
          nlinarith)
  calc (P.prod Qw) {p | (∑ j : Fin M, p.2 j *
          colRatio[p.1](Finset.univ.erase i, Finset.univ, j))⁻¹ < t}
      ≤ (∫⁻ p, ENNReal.ofReal (Rsum p) ∂(P.prod Qw)) / ENNReal.ofReal t⁻¹ := hmarkov
    _ ≤ ENNReal.ofReal ((1 + α) / β) / ENNReal.ofReal t⁻¹ := ENNReal.div_le_div_right hint_R _
    _ = ENNReal.ofReal (((1 + α) / β) * t) := by
        rw [ENNReal.ofReal_inv_of_pos ht, ENNReal.div_eq_inv_mul, inv_inv, mul_comm,
          ← ENNReal.ofReal_mul (by positivity)]

/-- Small-ball bound for any `Δ`-limit `μ` of the column-ratio laws `L(u_{N, M(N)}(j))`. -/
private lemma exists_smallBall_of_tendsto_colRatio {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ80 : β ≤ α / 80) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hlim_u : ∀ (j : ∀ N : ℕ, 0 < ⌊(N : ℝ) * (1 + α)⌋₊ → Fin ⌊(N : ℝ) * (1 + α)⌋₊),
      Tendsto (fun N : ℕ =>
        if hM : 0 < ⌊(N : ℝ) * (1 + α)⌋₊ then
          transportCost (fun x y : ℝ => edist x y ^ 2)
            (weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N].map
              fun a => colRatio[a](Finset.univ, Finset.univ, j N hM)) μ
        else 0) atTop (𝓝 0)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → μ (Iic t) ≤ ENNReal.ofReal (K * t) := by
  obtain ⟨Ku, hKu0, hKu⟩ := measure_colRatio_lt_le_uniformCost hα hβ0 hβ80
  have hMpos : ∀ k : ℕ, 0 < ⌊((k + 1 : ℕ) : ℝ) * (1 + α)⌋₊ := fun k =>
    Nat.floor_pos.2 (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k])
  have hmeas : ∀ k : ℕ, Measurable (fun a : Fin (k + 1) → Fin ⌊((k + 1 : ℕ) : ℝ) * (1 + α)⌋₊ → ℝ =>
      colRatio[a](Finset.univ, Finset.univ, (⟨0, hMpos k⟩ : Fin ⌊((k + 1 : ℕ) : ℝ) * (1 + α)⌋₊))) :=
    fun _ => (measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)
  let θu (k : ℕ) : Measure ℝ :=
    weightMatrixLaw[Fin (k + 1), Fin ⌊((k + 1 : ℕ) : ℝ) * (1 + α)⌋₊, β * ((k + 1 : ℕ) : ℝ)].map
      fun a =>
        colRatio[a](Finset.univ, Finset.univ, (⟨0, hMpos k⟩ : Fin ⌊((k + 1 : ℕ) : ℝ) * (1 + α)⌋₊))
  have hprob : ∀ k, IsProbabilityMeasure (θu k) := fun k => by
    have : IsProbabilityMeasure weightLaw[β * ((k + 1 : ℕ) : ℝ)] :=
      isProbabilityMeasure_map_exp_neg_mul _
    exact ⟨by rw [Measure.map_apply (hmeas k) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hΔ : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) (θu k) μ)
      atTop (𝓝 0) :=
    ((hlim_u (fun _ hM => ⟨0, hM⟩)).comp (tendsto_add_atTop_nat 1)).congr fun k =>
      dite_eq_left (hMpos k)
  have htail : ∀ s : ℝ, 0 < s → ∀ᶠ k : ℕ in atTop, θu k (Iio s) ≤ ENNReal.ofReal (Ku * s) :=
    fun s hs => by
      filter_upwards [(tendsto_add_atTop_nat 1).eventually hKu] with k hk
      dsimp only [θu]
      rw [Measure.map_apply (hmeas k) measurableSet_Iio]
      exact hk ⟨0, hMpos k⟩ s hs
  exact ⟨Ku, hKu0, fun t ht =>
    measure_Iic_le_of_tendsto_transportCost_edist_sq hΔ hKu0 htail ht⟩

/-- Small-ball bound for any `Δ`-limit `ν` of the row-ratio laws `L(w_{N, M(N)}(i))`. -/
private lemma smallBall_of_tendsto_rowRatio {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hlim_w : ∀ (i : ∀ N : ℕ, 0 < N → Fin N),
      Tendsto (fun N : ℕ =>
        if hN : 0 < N then
          transportCost (fun x y : ℝ => edist x y ^ 2)
            (weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N].map
              fun a => rowRatio[a](Finset.univ, Finset.univ, i N hN)) ν
        else 0) atTop (𝓝 0))
    {t : ℝ} (ht : 0 < t) :
    ν (Iic t) ≤ ENNReal.ofReal (((1 + α) / β) * t) := by
  have hmeas : ∀ k : ℕ, Measurable (fun a : Fin (k + 1) → Fin ⌊((k + 1 : ℕ) : ℝ) * (1 + α)⌋₊ → ℝ =>
      rowRatio[a](Finset.univ, Finset.univ, (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)))) := fun _ =>
    (measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)
  let θw (k : ℕ) : Measure ℝ :=
    weightMatrixLaw[Fin (k + 1), Fin ⌊((k + 1 : ℕ) : ℝ) * (1 + α)⌋₊, β * ((k + 1 : ℕ) : ℝ)].map
      fun a => rowRatio[a](Finset.univ, Finset.univ, (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)))
  have hprob : ∀ k, IsProbabilityMeasure (θw k) := fun k => by
    have : IsProbabilityMeasure weightLaw[β * ((k + 1 : ℕ) : ℝ)] :=
      isProbabilityMeasure_map_exp_neg_mul _
    exact ⟨by rw [Measure.map_apply (hmeas k) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hΔ : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) (θw k) ν)
      atTop (𝓝 0) :=
    ((hlim_w (fun _ hN => ⟨0, hN⟩)).comp (tendsto_add_atTop_nat 1)).congr fun k => by
      dsimp only [Function.comp_apply]
      rw [dite_eq_left (Nat.succ_pos k)]
  have htail : ∀ s : ℝ, 0 < s → ∀ᶠ k : ℕ in atTop,
      θw k (Iio s) ≤ ENNReal.ofReal (((1 + α) / β) * s) := fun s hs => by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually
      (measure_rowRatio_lt_le_uniformCost hα hβ0)] with k hk
    dsimp only [θw]
    rw [Measure.map_apply (hmeas k) measurableSet_Iio]
    exact hk ⟨0, Nat.succ_pos k⟩ s hs
  exact measure_Iic_le_of_tendsto_transportCost_edist_sq hΔ (by positivity) htail ht

/-- **Regularity-free refutation of the printed formula (7.13) for the fixed point `(μ, ν)` of
Theorem 7.1.2** (notes Proposition 1 & Corollary 2, without assuming `hμ_pos`, `hμ_log`, `hν_pos`,
`hν_int`, `hν_log`): for every `α > 0`, `0 < β ≤ α / 80`, if `(μ, ν)` satisfies the conclusions of
Theorem 7.1.2 (`Δ`-convergence of `L(u_{N, M}(j)) → μ` and `L(w_{N, M}(i)) → ν`, together with
`ν = A(μ)` and finite second moment of `ν`), then:
1. `μ` and `ν` are a.e. positive, with integrable `x` and `log x`;
2. `-(1 + α) ∫ log x dμ - ∫ log x dν` is NOT the limit of `(1 / N) E log Z_{N, M(N)}`. -/
theorem not_tendsto_freeEnergy_of_fixedPoint
    {α α₀ κ β K₁ L₁ L₂ : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ80 : β ≤ α / 80)
    (hα₀ : α₀ / 4 < α / (1 + α)) (hκ : 1 + α ≤ κ)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_supp : μ (Icc (0 : ℝ) 1) = 1) (hμ_mean : ∫ x, x ∂μ = α / (1 + α))
    (hν_supp : ν (Ici (0 : ℝ)) = 1) (hν_mom2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν < ⊤)
    (hA : IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ ν)
    (hlim_u : ∀ (j : ∀ N : ℕ, 0 < ⌊(N : ℝ) * (1 + α)⌋₊ → Fin ⌊(N : ℝ) * (1 + α)⌋₊),
      Tendsto (fun N : ℕ =>
        if hM : 0 < ⌊(N : ℝ) * (1 + α)⌋₊ then
          transportCost (fun x y : ℝ => edist x y ^ 2)
            (weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N].map
              fun a => colRatio[a](Finset.univ, Finset.univ, j N hM)) μ
        else 0) atTop (𝓝 0))
    (hlim_w : ∀ (i : ∀ N : ℕ, 0 < N → Fin N),
      Tendsto (fun N : ℕ =>
        if hN : 0 < N then
          transportCost (fun x y : ℝ => edist x y ^ 2)
            (weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N].map
              fun a => rowRatio[a](Finset.univ, Finset.univ, i N hN)) ν
        else 0) atTop (𝓝 0)) :
    (∀ᵐ x ∂μ, 0 < x) ∧ Integrable (fun x : ℝ => log x) μ ∧
    (∀ᵐ x ∂ν, 0 < x) ∧ Integrable (fun x : ℝ => x) ν ∧ Integrable (fun x : ℝ => log x) ν ∧
    ¬ Tendsto (fun N : ℕ =>
        (N : ℝ)⁻¹ * ∫ a : Fin N → Fin ⌊(N : ℝ) * (1 + α)⌋₊ → ℝ,
          log (Z[a](Finset.univ, Finset.univ))
          ∂weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N])
      atTop (𝓝 (-(1 + α) * (∫ x, log x ∂μ) - ∫ x, log x ∂ν)) := by
  obtain ⟨Ku, hKu0, hball_u⟩ := exists_smallBall_of_tendsto_colRatio hα hβ0 hβ80 hlim_u
  have hball_w : ∀ t : ℝ, 0 < t → ν (Iic t) ≤ ENNReal.ofReal (((1 + α) / β) * t) := fun t ht =>
    smallBall_of_tendsto_rowRatio hα hβ0 hlim_w ht
  have hμ_supp' : μ (Ici (0 : ℝ)) = 1 :=
    le_antisymm prob_le_one (hμ_supp ▸ measure_mono fun _ hx => hx.1)
  have hμ_mom2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
    have hae : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 :=
      ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hμ_supp)
    calc ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂μ :=
          lintegral_mono_ae (hae.mono fun x hx => by
            rw [Real.enorm_eq_ofReal hx.1]
            exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_one.2 hx.2) (by norm_num)).trans
              (by simp))
      _ = 1 := by simp
      _ < ⊤ := ENNReal.one_lt_top
  obtain ⟨hμ_pos, -, hμ_log⟩ := ae_pos_and_integrable_log_of_smallBall hμ_supp' hμ_mom2 hKu0 hball_u
  obtain ⟨hν_pos, hν_int, hν_log⟩ :=
    ae_pos_and_integrable_log_of_smallBall hν_supp hν_mom2 (by positivity) hball_w
  exact ⟨hμ_pos, hμ_log, hν_pos, hν_int, hν_log,
    not_tendsto_freeEnergy_of_isRowRatioLimitLaw hα hβ0 (by linarith) hα₀ hκ
      hμ_supp hμ_pos hμ_log hμ_mean hν_pos hν_int hν_log hA⟩

/-- Clamped logarithm `x ↦ log (max δ (min R x))` is `δ⁻¹`-Lipschitz for `δ > 0`. -/
private lemma lipschitzWith_log_clamp {δ R : ℝ} (hδ0 : 0 < δ) :
    LipschitzWith ⟨δ⁻¹, inv_nonneg.2 hδ0.le⟩ (fun x : ℝ => log (max δ (min R x))) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [Real.dist_eq]
  set a := max δ (min R x); set b := max δ (min R y)
  have ha : δ ≤ a := le_max_left _ _
  have hb : δ ≤ b := le_max_left _ _
  have hlog_le_of : ∀ u v : ℝ, δ ≤ u → δ ≤ v → u ≤ v → |log u - log v| ≤ δ⁻¹ * |u - v| := by
    intro u v hu hv huv
    rw [abs_of_nonpos (sub_nonpos.2 (log_le_log (hδ0.trans_le hu) huv)),
      abs_of_nonpos (sub_nonpos.2 huv), neg_sub, neg_sub,
      ← log_div (hδ0.trans_le hv).ne' (hδ0.trans_le hu).ne']
    calc log (v / u) ≤ v / u - 1 :=
          log_le_sub_one_of_pos (div_pos (hδ0.trans_le hv) (hδ0.trans_le hu))
      _ = u⁻¹ * (v - u) := by field_simp [(hδ0.trans_le hu).ne']
      _ ≤ δ⁻¹ * (v - u) := mul_le_mul_of_nonneg_right (inv_anti₀ hδ0 hu) (sub_nonneg.2 huv)
  have hlog : |log a - log b| ≤ δ⁻¹ * |a - b| := by
    rcases le_total a b with hle | hle
    · exact hlog_le_of a b ha hb hle
    · rw [abs_sub_comm (log a), abs_sub_comm a]; exact hlog_le_of b a hb ha hle
  have hclamp : |a - b| ≤ |x - y| := by
    have h1 : |max δ (min R x) - max δ (min R y)| ≤ |min R x - min R y| := by
      rw [max_comm δ, max_comm δ]; exact abs_max_sub_max_le_abs _ _ _
    have h2 : |min R x - min R y| ≤ |x - y| := by
      rcases le_total R x with hx | hx <;> rcases le_total R y with hy | hy
      · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right hx, min_eq_right hy]
    exact h1.trans h2
  exact hlog.trans (mul_le_mul_of_nonneg_left hclamp (inv_nonneg.2 hδ0.le))

/-- Lower-tail layer-cake bound on `∫_{x < δ} (-log x) dρ` under a linear small-ball bound
`ρ (Iio t) ≤ K * t`. -/
private lemma integral_indicator_neg_log_le_of_smallBall
    {ρ : Measure ℝ}
    {K δ : ℝ} (hK : 0 ≤ K) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hρ_pos : ∀ᵐ x ∂ρ, 0 < x) (hρ_log : Integrable (fun x : ℝ => log x) ρ)
    (hρt : ∀ t : ℝ, 0 < t → ρ (Iio t) ≤ ENNReal.ofReal (K * t)) :
    ∫ x, (Iio δ).indicator (fun x : ℝ => -log x) x ∂ρ ≤ 2 * (K * (δ * (1 - log δ))) := by
  have hint_lo : Integrable ((Iio δ).indicator fun x : ℝ => -log x) ρ :=
    hρ_log.neg.indicator measurableSet_Iio
  have hnn : ∀ᵐ x ∂ρ, 0 ≤ (Iio δ).indicator (fun x : ℝ => -log x) x := by
    filter_upwards [hρ_pos] with x hx
    by_cases h1 : x < δ
    · rw [Set.indicator_of_mem h1]; linarith [log_nonpos hx.le (h1.le.trans hδ1)]
    · rw [Set.indicator_of_notMem h1]
  rw [integral_eq_lintegral_of_nonneg_ae hnn hint_lo.aestronglyMeasurable]
  have hlin : ∫⁻ x, ENNReal.ofReal ((Iio δ).indicator (fun x : ℝ => -log x) x) ∂ρ ≤
      ENNReal.ofReal (2 * (K * (δ * (1 - log δ)))) := by
    rw [lintegral_eq_lintegral_meas_lt ρ hnn hint_lo.aemeasurable]
    have hsub_t : ∀ s : ℝ, 0 < s →
        ρ {x | s < (Iio δ).indicator (fun x : ℝ => -log x) x} ≤
          ENNReal.ofReal (K * min δ (exp (-s))) := fun s hs => by
      have hsub : {x : ℝ | s < (Iio δ).indicator (fun x : ℝ => -log x) x} ⊆
          Iio (min δ (exp (-s))) := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx
        by_cases h1 : x < δ
        · rw [Set.indicator_of_mem h1] at hx
          refine Set.mem_Iio.2 (lt_min h1 ?_)
          by_cases hx0 : x ≤ 0
          · exact hx0.trans_lt (exp_pos _)
          · push Not at hx0
            rw [← log_lt_iff_lt_exp hx0]; linarith
        · rw [Set.indicator_of_notMem h1] at hx; linarith
      exact (measure_mono hsub).trans (hρt _ (lt_min hδ0 (exp_pos _)))
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 (-log δ) ∪ Set.Ioi (-log δ) :=
      (Set.Ioc_union_Ioi_eq_Ioi (neg_nonneg.2 (log_nonpos hδ0.le hδ1))).symm
    rw [hsplit, lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
    have hpart1 : ∫⁻ s in Set.Ioc (0 : ℝ) (-log δ),
          ρ {x | s < (Iio δ).indicator (fun x : ℝ => -log x) x} ≤
        ENNReal.ofReal (K * (δ * (-log δ))) := by
      calc ∫⁻ s in Set.Ioc (0 : ℝ) (-log δ),
              ρ {x | s < (Iio δ).indicator (fun x : ℝ => -log x) x}
          ≤ ∫⁻ _s in Set.Ioc (0 : ℝ) (-log δ), ENNReal.ofReal (K * δ) :=
            setLIntegral_mono' measurableSet_Ioc fun s hs =>
              (hsub_t s hs.1).trans (ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_left (min_le_left _ _) hK))
        _ = ENNReal.ofReal (K * δ) * ENNReal.ofReal (-log δ) := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
        _ = ENNReal.ofReal (K * (δ * (-log δ))) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg hK hδ0.le)]; congr 1; ring
    have hpart2 : ∫⁻ s in Set.Ioi (-log δ),
          ρ {x | s < (Iio δ).indicator (fun x : ℝ => -log x) x} ≤
        ENNReal.ofReal (K * δ) := by
      calc ∫⁻ s in Set.Ioi (-log δ),
              ρ {x | s < (Iio δ).indicator (fun x : ℝ => -log x) x}
          ≤ ∫⁻ s in Set.Ioi (-log δ), ENNReal.ofReal (K * exp (-s)) :=
            setLIntegral_mono' measurableSet_Ioi fun s hs =>
              (hsub_t s ((neg_nonneg.2 (log_nonpos hδ0.le hδ1)).trans_lt hs)).trans
                (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_right _ _) hK))
        _ = ENNReal.ofReal (∫ s in Set.Ioi (-log δ), K * exp (-s)) := by
            have hint : IntegrableOn (fun s : ℝ => K * exp (-s)) (Set.Ioi (-log δ)) := by
              have h1 : Integrable (fun s : ℝ => K * exp (-1 * s))
                  (volume.restrict (Set.Ioi (-log δ))) :=
                (exp_neg_integrableOn_Ioi (-log δ) zero_lt_one).const_mul K
              exact h1.congr (ae_of_all _ fun s => by simp only [neg_one_mul])
            exact (ofReal_integral_eq_lintegral_ofReal hint
              (ae_of_all _ fun s => mul_nonneg hK (exp_pos _).le)).symm
        _ = ENNReal.ofReal (K * δ) := by
            congr 1
            rw [integral_const_mul]
            have h := integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) (-log δ)
            simp only [neg_one_mul, neg_neg, exp_log hδ0, neg_div_neg_eq, div_one] at h
            rw [h]
    refine (add_le_add hpart1 hpart2).trans ?_
    rw [← ENNReal.ofReal_add
      (mul_nonneg hK (mul_nonneg hδ0.le (neg_nonneg.2 (log_nonpos hδ0.le hδ1))))
      (mul_nonneg hK hδ0.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnn_term : 0 ≤ K * (δ * (1 - log δ)) :=
      mul_nonneg hK (mul_nonneg hδ0.le (by linarith [log_nonpos hδ0.le hδ1]))
    linarith
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg zero_le_two (mul_nonneg hK (mul_nonneg hδ0.le
      (by linarith [log_nonpos hδ0.le hδ1])))) hlin

/-- Tail truncation error for `log` under a second-moment bound and a linear small-ball bound:
`|∫ log x dρ - ∫ log (max δ (min R x)) dρ| ≤ 2 K δ (1 - log δ) + M₂ / R`. -/
private lemma abs_integral_log_sub_clamped_le_of_smallBall
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {K M₂ δ R : ℝ}
    (hK : 0 ≤ K) (hM₂ : 0 ≤ M₂) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hR1 : 1 ≤ R)
    (hρs : ρ (Ici (0 : ℝ)) = 1)
    (hρm : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ρ ≤ ENNReal.ofReal M₂)
    (hρt : ∀ t : ℝ, 0 < t → ρ (Iio t) ≤ ENNReal.ofReal (K * t)) :
    |∫ x, log x ∂ρ - ∫ x, log (max δ (min R x)) ∂ρ| ≤
      2 * (K * (δ * (1 - log δ))) + M₂ / R := by
  have hρ_ball : ∀ t : ℝ, 0 < t → ρ (Iic t) ≤ ENNReal.ofReal (K * t) := fun t ht => by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε0 : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
    set η : ℝ := (ε : ℝ) / (K + 1)
    have hη0 : 0 < η := by positivity
    calc ρ (Iic t) ≤ ρ (Iio (t + η)) :=
          measure_mono fun x hx => Set.mem_Iio.2 (by linarith [Set.mem_Iic.1 hx])
      _ ≤ ENNReal.ofReal (K * (t + η)) := hρt (t + η) (by linarith)
      _ = ENNReal.ofReal (K * t) + ENNReal.ofReal (K * η) := by
          rw [mul_add, ENNReal.ofReal_add (mul_nonneg hK ht.le) (mul_nonneg hK hη0.le)]
      _ ≤ ENNReal.ofReal (K * t) + (ε : ℝ≥0∞) := by
          refine add_le_add le_rfl ?_
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (by
            rw [show K * η = (K / (K + 1)) * (ε : ℝ) by dsimp only [η]; ring]
            exact mul_le_of_le_one_left hε0.le ((div_le_one (by positivity)).2 (by linarith)))
  have hρ_mom_lt : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ρ < ⊤ := hρm.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨hρ_pos, -, hρ_log⟩ :=
    ae_pos_and_integrable_log_of_smallBall hρs hρ_mom_lt hK hρ_ball
  let g : ℝ → ℝ := fun x => log (max δ (min R x))
  have hg_int : Integrable g ρ :=
    Integrable.of_bound (lipschitzWith_log_clamp hδ0).continuous.aestronglyMeasurable
      (max |log δ| |log R|) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        have h1 : δ ≤ max δ (min R x) := le_max_left _ _
        have h2 : max δ (min R x) ≤ R := max_le (hδ1.trans hR1) (min_le_left _ _)
        exact abs_le_max_abs_abs (log_le_log hδ0 h1) (log_le_log (hδ0.trans_le h1) h2))
  rw [← integral_sub hρ_log hg_int]
  refine (abs_integral_le_integral_abs).trans ?_
  have hpt : ∀ᵐ x ∂ρ, |log x - g x| ≤
      (Iio δ).indicator (fun x => -log x) x + (Ioi R).indicator (fun x => x ^ 2 / R) x := by
    filter_upwards [hρ_pos] with x hx
    by_cases h1 : x < δ
    · have hmax : max δ (min R x) = δ := by
        rw [min_eq_right (h1.le.trans (hδ1.trans hR1)), max_eq_left h1.le]
      rw [Set.indicator_of_mem h1,
        Set.indicator_of_notMem (by simp only [Set.mem_Ioi, not_lt]; linarith),
        add_zero, show g x = log δ by simp only [g, hmax],
        abs_of_nonpos (sub_nonpos.2 (log_le_log hx h1.le))]
      linarith [log_nonpos hδ0.le hδ1]
    · push Not at h1
      by_cases h2 : R < x
      · have hmax : max δ (min R x) = R := by
          rw [min_eq_left h2.le, max_eq_right (hδ1.trans hR1)]
        rw [Set.indicator_of_notMem (by simp only [Set.mem_Iio, not_lt]; exact h1),
          Set.indicator_of_mem h2, zero_add, show g x = log R by simp only [g, hmax],
          abs_of_nonneg (sub_nonneg.2 (log_le_log (zero_lt_one.trans_le hR1) h2.le))]
        have hlog_le : log x - log R ≤ x / R := by
          rw [← log_div hx.ne' (zero_lt_one.trans_le hR1).ne']
          exact (log_le_sub_one_of_pos (div_pos hx (zero_lt_one.trans_le hR1))).trans (by linarith)
        exact hlog_le.trans (div_le_div_of_nonneg_right (by nlinarith [hR1.trans h2.le])
          (zero_le_one.trans hR1))
      · push Not at h2
        have hmax : max δ (min R x) = x := by rw [min_eq_right h2, max_eq_right h1]
        rw [Set.indicator_of_notMem (by simp only [Set.mem_Iio, not_lt]; exact h1),
          Set.indicator_of_notMem (by simp only [Set.mem_Ioi, not_lt]; exact h2),
          add_zero, show g x = log x by simp only [g, hmax], sub_self, abs_zero]
  have hint_lo : Integrable ((Iio δ).indicator fun x : ℝ => -log x) ρ :=
    hρ_log.neg.indicator measurableSet_Iio
  have hint_sq : Integrable (fun x : ℝ => x ^ 2) ρ := by
    refine ⟨(continuous_pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    refine (lintegral_mono fun x => ?_).trans_lt hρ_mom_lt
    rw [Real.enorm_eq_ofReal (sq_nonneg x), Real.enorm_eq_ofReal_abs, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]
  have hint_hi : Integrable ((Ioi R).indicator fun x : ℝ => x ^ 2 / R) ρ :=
    (hint_sq.div_const R).indicator measurableSet_Ioi
  refine (integral_mono_ae (hρ_log.sub hg_int).abs (hint_lo.add hint_hi) hpt).trans ?_
  change ∫ x, ((Iio δ).indicator (fun x : ℝ => -log x) x +
    (Ioi R).indicator (fun x : ℝ => x ^ 2 / R) x) ∂ρ ≤ _
  rw [integral_add hint_lo hint_hi]
  refine add_le_add (integral_indicator_neg_log_le_of_smallBall hK hδ0 hδ1 hρ_pos hρ_log hρt) ?_
  have hle_all : ∫ x, (Ioi R).indicator (fun x : ℝ => x ^ 2 / R) x ∂ρ ≤
      ∫ x, x ^ 2 / R ∂ρ :=
    integral_mono hint_hi (hint_sq.div_const R) fun x => by
      by_cases hx : x ∈ Ioi R
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]; positivity
  refine hle_all.trans ?_
  rw [integral_div]
  refine div_le_div_of_nonneg_right ?_ (zero_le_one.trans hR1)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    hint_sq.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal hM₂ ?_
  refine (lintegral_mono fun x => ?_).trans hρm
  rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]

/-- **Convergence of `∫ log x dθ_N → ∫ log x dθ` from `Δ`-convergence, a uniform second moment,
and a uniform linear small-ball bound:**
if `θs N` and `θ` are probability measures on `[0, ∞)` with `Δ(θs N, θ) → 0`,
`∫⁻ ‖x‖ₑ ^ 2 ∂(θs N) ≤ C₂` eventually, `∫⁻ ‖x‖ₑ ^ 2 ∂θ < ⊤`, and
`θs N (Iio t) ≤ ENNReal.ofReal (K * t)` eventually for every `t > 0`, then
`∫ x, log x ∂(θs N) → ∫ x, log x ∂θ`. -/
theorem tendsto_integral_log_of_tendsto_transportCost_edist_sq
    {θs : ℕ → Measure ℝ} [∀ N, IsProbabilityMeasure (θs N)]
    {θ : Measure ℝ} [IsProbabilityMeasure θ]
    (hθs_supp : ∀ᶠ N : ℕ in atTop, θs N (Ici (0 : ℝ)) = 1)
    (hθ_supp : θ (Ici (0 : ℝ)) = 1)
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hθs_mom2 : ∀ᶠ N : ℕ in atTop, ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(θs N) ≤ ENNReal.ofReal C₂)
    (hθ_mom2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂θ < ⊤)
    {K : ℝ} (hK : 0 ≤ K)
    (htail : ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, 0 < t → θs N (Iio t) ≤ ENNReal.ofReal (K * t))
    (hΔ : Tendsto (fun N => transportCost (fun x y : ℝ => edist x y ^ 2) (θs N) θ) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ x, log x ∂(θs N)) atTop (𝓝 (∫ x, log x ∂θ)) := by
  have hθ_ball : ∀ t : ℝ, 0 < t → θ (Iio t) ≤ ENNReal.ofReal (K * t) := fun t ht =>
    (measure_mono Set.Iio_subset_Iic_self).trans
      (measure_Iic_le_of_tendsto_transportCost_edist_sq hΔ hK
        (fun s hs => htail.mono fun _ h => h s hs) ht)
  set M₂ : ℝ := max C₂ (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂θ).toReal
  have hM₂0 : 0 ≤ M₂ := hC₂.trans (le_max_left _ _)
  have hθ_m2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂θ ≤ ENNReal.ofReal M₂ := by
    rw [← ENNReal.ofReal_toReal hθ_mom2.ne]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := min 1 ((ε / (36 * (K + 1))) ^ 2)
  have hδ0 : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ_mem : 2 * (K * (δ * (1 - log δ))) < ε / 6 := by
    have hsqrt_le : Real.sqrt δ ≤ ε / (36 * (K + 1)) := by
      rw [Real.sqrt_le_left (by positivity)]; exact min_le_right _ _
    have hlog_bd : -log δ ≤ 2 / Real.sqrt δ := by
      have h1 : log (Real.sqrt δ)⁻¹ ≤ (Real.sqrt δ)⁻¹ :=
        (log_le_sub_one_of_pos (inv_pos.2 (Real.sqrt_pos.2 hδ0))).trans (by linarith)
      rw [log_inv, Real.log_sqrt hδ0.le] at h1
      linarith [div_eq_mul_inv (2 : ℝ) (Real.sqrt δ)]
    have hδ_le_sqrt : δ ≤ Real.sqrt δ := by
      calc δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ0.le).symm
        _ ≤ 1 * Real.sqrt δ :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_one.2 hδ1) (Real.sqrt_nonneg _)
        _ = Real.sqrt δ := one_mul _
    have hterm : δ * (1 - log δ) ≤ 3 * Real.sqrt δ := by
      have hprod : δ * (-log δ) ≤ 2 * Real.sqrt δ := calc
        δ * (-log δ) ≤ δ * (2 / Real.sqrt δ) := mul_le_mul_of_nonneg_left hlog_bd hδ0.le
        _ = 2 * Real.sqrt δ := by
            have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ0.le
            have hne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.2 hδ0).ne'
            field_simp; linarith
      linarith
    calc 2 * (K * (δ * (1 - log δ)))
        ≤ 2 * (K * (3 * Real.sqrt δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hterm hK) zero_le_two
      _ = 6 * K * Real.sqrt δ := by ring
      _ ≤ 6 * K * (ε / (36 * (K + 1))) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = (K / (K + 1)) * (ε / 6) := by field_simp; ring
      _ < 1 * (ε / 6) := by gcongr; exact (div_lt_one (by positivity)).2 (by linarith)
      _ = ε / 6 := one_mul _
  set R : ℝ := max 1 (6 * M₂ / ε + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_small : M₂ / R < ε / 6 := by
    rw [div_lt_iff₀ (zero_lt_one.trans_le hR1)]
    have h1 : 6 * M₂ / ε < R := lt_of_lt_of_le (by linarith) (le_max_right 1 _)
    have h2 := (div_lt_iff₀ hε).1 h1
    linarith
  let g : ℝ → ℝ := fun x => log (max δ (min R x))
  set Kg : NNReal := ⟨δ⁻¹, inv_nonneg.2 hδ0.le⟩
  have hg_lip : LipschitzWith Kg g := lipschitzWith_log_clamp hδ0
  have hg_int : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], Integrable g ρ := fun ρ _ =>
    Integrable.of_bound hg_lip.continuous.aestronglyMeasurable (max |log δ| |log R|)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        have h1 : δ ≤ max δ (min R x) := le_max_left _ _
        have h2 : max δ (min R x) ≤ R := max_le (hδ1.trans hR1) (min_le_left _ _)
        exact abs_le_max_abs_abs (log_le_log hδ0 h1) (log_le_log (hδ0.trans_le h1) h2))
  have hθ_err := abs_integral_log_sub_clamped_le_of_smallBall hK hM₂0 hδ0 hδ1 hR1
    hθ_supp hθ_m2 hθ_ball
  have hΔ_ev := (ENNReal.tendsto_nhds_zero.1 hΔ) (ENNReal.ofReal ((δ * ε / 3) ^ 2))
    (ENNReal.ofReal_pos.2 (by positivity))
  filter_upwards [hθs_supp, hθs_mom2, htail, hΔ_ev] with N hNs hNm hNt hNΔ
  have hN_err := abs_integral_log_sub_clamped_le_of_smallBall hK hM₂0 hδ0 hδ1 hR1 hNs
    (hNm.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) hNt
  have hsq := ofReal_sq_integral_sub_le_transportCost (μ := θs N) (ν := θ)
    hg_lip (hg_int (θs N)) (hg_int θ)
  have hg_diff : |∫ x, g x ∂(θs N) - ∫ x, g x ∂θ| ≤ ε / 3 := by
    have hKeq : (Kg : ℝ≥0∞) ^ 2 = ENNReal.ofReal (δ⁻¹ ^ 2) := by
      rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]; push_cast; rfl
    have h1 : ENNReal.ofReal ((∫ x, g x ∂(θs N) - ∫ x, g x ∂θ) ^ 2) ≤
        ENNReal.ofReal ((ε / 3) ^ 2) := calc
      ENNReal.ofReal ((∫ x, g x ∂(θs N) - ∫ x, g x ∂θ) ^ 2)
          ≤ (Kg : ℝ≥0∞) ^ 2 * transportCost (fun x y : ℝ => edist x y ^ 2) (θs N) θ := hsq
      _ ≤ ENNReal.ofReal (δ⁻¹ ^ 2) * ENNReal.ofReal ((δ * ε / 3) ^ 2) := by
          rw [hKeq]; exact mul_le_mul_right hNΔ _
      _ = ENNReal.ofReal ((ε / 3) ^ 2) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; field_simp
    have h2 : |∫ x, g x ∂(θs N) - ∫ x, g x ∂θ| ^ 2 ≤ (ε / 3) ^ 2 := by
      rw [sq_abs]; exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 h1
    nlinarith [abs_nonneg (∫ x, g x ∂(θs N) - ∫ x, g x ∂θ)]
  rw [Real.dist_eq]
  have htri : |(∫ x, log x ∂(θs N)) - ∫ x, log x ∂θ| ≤
      |(∫ x, log x ∂(θs N)) - ∫ x, g x ∂(θs N)| +
      |(∫ x, g x ∂(θs N)) - ∫ x, g x ∂θ| +
      |(∫ x, log x ∂θ) - ∫ x, g x ∂θ| := by
    have hsplit : (∫ x, log x ∂(θs N)) - ∫ x, log x ∂θ =
        ((∫ x, log x ∂(θs N)) - ∫ x, g x ∂(θs N)) +
        ((∫ x, g x ∂(θs N)) - ∫ x, g x ∂θ) +
        ((∫ x, g x ∂θ) - ∫ x, log x ∂θ) := by ring
    rw [hsplit, abs_sub_comm (∫ x, log x ∂θ)]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- **(H1a) from Theorem 7.1.2:** along `M(N) = ⌊N(1 + α)⌋` and for `0 < β ≤ α / 80`, if
`Δ(L(w_{N, M(N)}(i)), ν) → 0` for every row selection `i` (as proved by Theorem 7.1.2) and
`ν` is supported on `[0, ∞)` with finite second moment, then
`-∫ log w_{n + 1, M(n + 1)}(Fin.last n) → -∫ log x dν`. -/
theorem tendsto_neg_integral_log_rowRatio_of_tendsto_transportCost
    {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ80 : β ≤ α / 80)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_supp : ν (Ici (0 : ℝ)) = 1) (hν_mom2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν < ⊤)
    (hlim_w : ∀ (i : ∀ N : ℕ, 0 < N → Fin N),
      Tendsto (fun N : ℕ =>
        if hN : 0 < N then
          transportCost (fun x y : ℝ => edist x y ^ 2)
            (weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N].map
              fun a => rowRatio[a](Finset.univ, Finset.univ, i N hN)) ν
        else 0) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
      -∫ a : Fin (n + 1) → Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ → ℝ,
        log (rowRatio[a](Finset.univ, Finset.univ, Fin.last n))
        ∂weightMatrixLaw[Fin (n + 1), Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊,
          β * ((n + 1 : ℕ) : ℝ)])
      atTop (𝓝 (-∫ x, log x ∂ν)) := by
  let M (N : ℕ) : ℕ := ⌊(N : ℝ) * (1 + α)⌋₊
  let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
  have hmeas : ∀ n : ℕ, Measurable (fun a : Fin (n + 1) → Fin (M (n + 1)) → ℝ =>
      rowRatio[a](Finset.univ, Finset.univ, Fin.last n)) := fun _ =>
    (measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)
  let θs (n : ℕ) : Measure ℝ :=
    (P (n + 1)).map fun a => rowRatio[a](Finset.univ, Finset.univ, Fin.last n)
  have hprob : ∀ n, IsProbabilityMeasure (θs n) := fun n => by
    have : IsProbabilityMeasure weightLaw[β * ((n + 1 : ℕ) : ℝ)] :=
      isProbabilityMeasure_map_exp_neg_mul _
    exact ⟨by rw [Measure.map_apply (hmeas n) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsupp : ∀ᶠ n : ℕ in atTop, θs n (Ici (0 : ℝ)) = 1 := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / β)
    filter_upwards [eventually_ge_atTop N₁] with n hn
    have hγ0 : 0 < β * ((n + 1 : ℕ) : ℝ) := by positivity
    have : IsProbabilityMeasure weightLaw[β * ((n + 1 : ℕ) : ℝ)] :=
      isProbabilityMeasure_map_exp_neg_mul _
    have hpos_w : ∀ᵐ x ∂weightLaw[β * ((n + 1 : ℕ) : ℝ)], 0 < x :=
      (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ h => (exp_pos _).trans_le h.1
    have hae_P : ∀ᵐ a ∂(P (n + 1)), ∀ x y, 0 < a x y := ae_all_iff.2 fun x => ae_all_iff.2 fun y =>
      ((measurePreserving_eval (fun _ : Fin (M (n + 1)) => weightLaw[β * ((n + 1 : ℕ) : ℝ)]) y).comp
        (measurePreserving_eval (fun _ : Fin (n + 1) =>
          Measure.pi fun _ : Fin (M (n + 1)) =>
            weightLaw[β * ((n + 1 : ℕ) : ℝ)]) x)).quasiMeasurePreserving.ae hpos_w
    dsimp only [θs]
    rw [Measure.map_apply (hmeas n) measurableSet_Ici,
      ← prob_compl_eq_zero_iff ((hmeas n) measurableSet_Ici)]
    change (P (n + 1)) {a | ¬(0 : ℝ) ≤ rowRatio[a](Finset.univ, Finset.univ, Fin.last n)} = 0
    rw [← ae_iff]
    filter_upwards [hae_P] with a ha
    exact div_nonneg (Finset.embeddingSum_nonneg fun x _ y _ => (ha x y).le)
      (Finset.embeddingSum_nonneg fun x _ y _ => (ha x y).le)
  let M4 : ℝ := 2 * (4 * exp 1 * β / α) ^ 4
  have hmom2 : ∀ᶠ n : ℕ in atTop, ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(θs n) ≤ ENNReal.ofReal (1 + M4) := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (1 / β) (max 2 (6 / α)))
    filter_upwards [eventually_ge_atTop (max N₁ 2)] with n hn
    set N := n + 1
    have hN_ge1 : (N₁ : ℝ) ≤ (N : ℝ) := by
      have : N₁ ≤ N := (le_max_left _ _).trans (hn.trans (Nat.le_succ n))
      exact_mod_cast this
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    have hγ : 1 ≤ β * (N : ℝ) := by
      have := (div_lt_iff₀ hβ0).1 (lt_of_lt_of_le ((le_max_left _ _).trans_lt hN₁) hN_ge1); linarith
    have hαN : 6 < α * N := (div_lt_iff₀ hα).1
      (lt_of_lt_of_le (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN₁) hN_ge1)
      |>.trans_eq (mul_comm _ _)
    have hM_ge : (N : ℝ) * (1 + α) - 1 < (M N : ℝ) := Nat.sub_one_lt_floor _
    have hMN : N ≤ M N := by
      have : (N : ℝ) < (M N : ℝ) := by nlinarith
      exact (Nat.cast_lt.1 this).le
    have hs' : α * (N : ℝ) / 2 ≤ ((Finset.univ : Finset (Fin (M N))).card -
        ((Finset.univ : Finset (Fin N)).erase (Fin.last n)).card : ℕ) := by
      simp only [Finset.card_univ, Fintype.card_fin, card_erase_of_mem (Finset.mem_univ _)]
      have hsub : M N - (N - 1) = M N - N + 1 := by omega
      rw [hsub, Nat.cast_add (M N - N) 1, Nat.cast_sub hMN, Nat.cast_one]
      have hNcast : (N : ℝ) = (n : ℝ) + 1 := by push_cast [N]; rfl
      rw [hNcast] at hM_ge hαN ⊢; nlinarith
    have hγs : 16 * (β * (N : ℝ)) ≤ α * (N : ℝ) / 2 := by nlinarith
    have : IsProbabilityMeasure weightLaw[β * (N : ℝ)] := isProbabilityMeasure_map_exp_neg_mul _
    have h4 := lintegral_ofReal_pow_four_cavityW_le_uniformCost (ι := Fin N) (κ := Fin (M N)) hγ
      (S := Finset.univ) (T := Finset.univ) (i := Fin.last n) (Finset.mem_univ _) hs' hγs
    have hM4_eq : 2 * (2 * exp 1 * (β * (N : ℝ)) / (α * (N : ℝ) / 2)) ^ 4 = M4 := by
      dsimp only [M4]; congr 2; field_simp [hN0]; ring
    rw [hM4_eq] at h4
    dsimp only [θs]
    rw [lintegral_map (continuous_enorm.measurable.pow_const _) (hmeas n)]
    have hpt : ∀ a : Fin N → Fin (M N) → ℝ,
        ‖rowRatio[a](Finset.univ, Finset.univ, Fin.last n)‖ₑ ^ (2 : ℝ) ≤
          1 + ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ, Fin.last n) ^ 4) := fun a => by
      set x := rowRatio[a](Finset.univ, Finset.univ, Fin.last n)
      rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]
      rcases le_total (x ^ 2) 1 with hx1 | hx1
      · exact (ENNReal.ofReal_le_one.2 hx1).trans le_self_add
      · refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self
        rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]; nlinarith
    calc ∫⁻ a, ‖rowRatio[a](Finset.univ, Finset.univ, Fin.last n)‖ₑ ^ (2 : ℝ) ∂(P N)
        ≤ ∫⁻ a, (1 + ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ, Fin.last n) ^ 4))
            ∂(P N) := lintegral_mono hpt
      _ = 1 + ∫⁻ a, ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ, Fin.last n) ^ 4)
            ∂(P N) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ 1 + ENNReal.ofReal M4 := add_le_add le_rfl h4
      _ = ENNReal.ofReal (1 + M4) := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  have htail : ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 < t →
      θs n (Iio t) ≤ ENNReal.ofReal (((1 + α) / β) * t) := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually
      (measure_rowRatio_lt_le_uniformCost hα hβ0)] with n hn t ht
    dsimp only [θs]
    rw [Measure.map_apply (hmeas n) measurableSet_Iio]
    exact hn (Fin.last n) t ht
  have hΔ : Tendsto (fun n => transportCost (fun x y : ℝ => edist x y ^ 2) (θs n) ν)
      atTop (𝓝 0) :=
    ((hlim_w (fun N hN => Fin.last (N - 1) |>.cast (by omega))).comp
      (tendsto_add_atTop_nat 1)).congr fun n => by
        dsimp only [Function.comp_apply, θs]
        rw [dite_eq_left (Nat.succ_pos n)]
        rfl
  have hlog_lim := tendsto_integral_log_of_tendsto_transportCost_edist_sq hsupp hν_supp
    (by positivity) hmom2 hν_mom2 (by positivity) htail hΔ
  refine hlog_lim.neg.congr fun n => ?_
  dsimp only [θs]
  rw [integral_map (hmeas n).aemeasurable measurable_log.aestronglyMeasurable]

/-- Measurability of `a ↦ colRatio[a](Finset.univ, Finset.univ, j)`. -/
private lemma measurable_colRatio_univ {N M : ℕ} (j : Fin M) :
    Measurable (fun a : Fin N → Fin M → ℝ => colRatio[a](Finset.univ, Finset.univ, j)) :=
  (measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)

/-- **Coupling a column ratio across one extra column** (from Talagrand (7.46)):
for `M ≥ 1` and `γ > 0`, removing one column `Fin.last M` shifts the law of any other column
ratio `u(j)` by `Δ(L(u_{N, M+1}(castSucc j)), L(u_{N, M}(j))) ≤ ENNReal.ofReal (1 / M)`. -/
private lemma transportCost_colRatio_erase_col_le {N M : ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    (j : Fin M) :
    let P := weightMatrixLaw[Fin N, Fin (M + 1), γ]
    let P' := weightMatrixLaw[Fin N, Fin M, γ]
    transportCost (fun x y : ℝ => edist x y ^ 2)
      (P.map fun a => colRatio[a](Finset.univ, Finset.univ, j.castSucc))
      (P'.map fun a => colRatio[a](Finset.univ, Finset.univ, j)) ≤
      ENNReal.ofReal (1 / (M : ℝ)) := by
  intro P P'
  have : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul _
  have hpos_w : ∀ᵐ t ∂weightLaw[γ], 0 < t :=
    (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ h => (exp_pos _).trans_le h.1
  let e : Fin M ↪ Fin (M + 1) := Fin.castSuccEmb
  have hrange : (Finset.univ : Finset (Fin M)).map e = Finset.univ.erase (Fin.last M) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, e,
      Fin.castSuccEmb_apply, Fin.ext_iff, Fin.val_castSucc]
    constructor
    · rintro ⟨y, hy⟩; refine ⟨?_, trivial⟩
      intro h; have h1 : (y : ℕ) = M := hy.trans (congrArg Fin.val h); omega
    · rintro ⟨hne, -⟩
      have hne' : (x : ℕ) ≠ M := fun h => hne (Fin.ext h)
      exact ⟨⟨x.1, by omega⟩, rfl⟩
  have hlaw_P' : P'.map (fun a => colRatio[a](Finset.univ, Finset.univ, j)) =
      P.map (fun a => colRatio[a](Finset.univ, Finset.univ.erase (Fin.last M), j.castSucc)) := by
    let restrict : (Fin N → Fin (M + 1) → ℝ) → (Fin N → Fin M → ℝ) := fun a i k => a i (e k)
    have hmp : MeasurePreserving restrict P P' :=
      measurePreserving_pi _ _ fun _ => measurePreserving_pi_comp_injective _ e.injective
    rw [← hmp.map_eq, Measure.map_map (measurable_colRatio_univ j) hmp.measurable]
    congr 1; ext a
    have hZ1 : Z[restrict a]((Finset.univ : Finset (Fin N)), Finset.univ) =
        Z[a](Finset.univ, Finset.univ.erase (Fin.last M)) := by
      have h := Finset.embeddingSum_comp (S := (Finset.univ : Finset (Fin N)))
        (T := (Finset.univ : Finset (Fin M))) (Equiv.refl (Fin N)).toEmbedding e a
      rw [Equiv.refl_toEmbedding, Finset.map_refl, hrange] at h; exact h
    have hZ2 : Z[restrict a]((Finset.univ : Finset (Fin N)), Finset.univ.erase j) =
        Z[a](Finset.univ, (Finset.univ.erase (Fin.last M)).erase j.castSucc) := by
      have h := Finset.embeddingSum_comp (S := (Finset.univ : Finset (Fin N)))
        (T := (Finset.univ : Finset (Fin M)).erase j) (Equiv.refl (Fin N)).toEmbedding e a
      rw [Equiv.refl_toEmbedding, Finset.map_refl, Finset.map_erase, hrange] at h; exact h
    simp only [Function.comp_apply, hZ1, hZ2]
  rw [hlaw_P']
  let X : (Fin N → Fin (M + 1) → ℝ) → ℝ :=
    fun a => colRatio[a](Finset.univ, Finset.univ, j.castSucc)
  let Y : (Fin N → Fin (M + 1) → ℝ) → ℝ :=
    fun a => colRatio[a](Finset.univ, Finset.univ.erase (Fin.last M), j.castSucc)
  have hXm : Measurable X := measurable_colRatio_univ j.castSucc
  have hYm : Measurable Y := (measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)
  refine (transportCost_le_lintegral (P := P) (X := X) (Y := Y)
    ⟨hXm.aemeasurable, rfl⟩ ⟨hYm.aemeasurable, rfl⟩ (measurable_edist.pow_const 2)).trans ?_
  have hpt : ∀ a, edist (X a) (Y a) ^ 2 = ENNReal.ofReal ((X a - Y a) ^ 2) := fun a => by
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp_rw [hpt]
  have hint : Integrable (fun a => (X a - Y a) ^ 2) P := by
    have hae := ae_forall_forall_pi_pi (ι := Fin N) (κ := Fin (M + 1)) hpos_w
    refine Integrable.of_bound ((hXm.sub hYm).pow_const 2).aestronglyMeasurable 1
      (hae.mono fun a ha => ?_)
    have ha0 : ∀ x ∈ (Finset.univ : Finset (Fin N)), ∀ y ∈ (Finset.univ : Finset (Fin (M + 1))),
        0 ≤ a x y := fun x _ y _ => (ha x y).le
    have h1 := embeddingSum_erase_div_nonneg (j := j.castSucc) ha0
    have h2 := embeddingSum_erase_div_le_one (j := j.castSucc) ha0
    have h3 := embeddingSum_erase_div_nonneg (S := Finset.univ)
      (T := Finset.univ.erase (Fin.last M)) (j := j.castSucc) fun x _ y _ => (ha x y).le
    have h4 := embeddingSum_erase_div_le_one (S := Finset.univ)
      (T := Finset.univ.erase (Fin.last M)) (j := j.castSucc) fun x _ y _ => (ha x y).le
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
  have hj_mem : j.castSucc ∈ (Finset.univ : Finset (Fin (M + 1))).erase (Fin.last M) := by
    rw [← hrange]; exact Finset.mem_map.2 ⟨j, Finset.mem_univ j, rfl⟩
  have h746 := integral_sq_sub_cavityU_erase_le (ι := Fin N) (κ := Fin (M + 1))
    (ρ := weightLaw[γ]) (S := Finset.univ) (T := Finset.univ) hpos_w
    (Finset.mem_univ (Fin.last M)) hj_mem
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    at h746
  exact ENNReal.ofReal_le_ofReal h746

/-- **Coupling a column ratio across one extra row** (from Talagrand (7.47)):
for `γ > 0`, removing one row shifts the law of any column ratio `u(j)`
by `Δ(L(u_{N+1, M}(j)), L(u_{N, M}(j))) ≤ ENNReal.ofReal (1 / M)`. -/
private lemma transportCost_colRatio_erase_row_le {N M : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (j : Fin M) :
    let P := weightMatrixLaw[Fin (N + 1), Fin M, γ]
    let P' := weightMatrixLaw[Fin N, Fin M, γ]
    transportCost (fun x y : ℝ => edist x y ^ 2)
      (P.map fun a => colRatio[a](Finset.univ, Finset.univ, j))
      (P'.map fun a => colRatio[a](Finset.univ, Finset.univ, j)) ≤
      ENNReal.ofReal (1 / (M : ℝ)) := by
  intro P P'
  have : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul _
  have hpos_w : ∀ᵐ t ∂weightLaw[γ], 0 < t :=
    (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ h => (exp_pos _).trans_le h.1
  let e : Fin N ↪ Fin (N + 1) := Fin.castSuccEmb
  have hrange : (Finset.univ : Finset (Fin N)).map e = Finset.univ.erase (Fin.last N) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, e,
      Fin.castSuccEmb_apply, Fin.ext_iff, Fin.val_castSucc]
    constructor
    · rintro ⟨y, hy⟩; refine ⟨?_, trivial⟩
      intro h; have h1 : (y : ℕ) = N := hy.trans (congrArg Fin.val h); omega
    · rintro ⟨hne, -⟩
      have hne' : (x : ℕ) ≠ N := fun h => hne (Fin.ext h)
      exact ⟨⟨x.1, by omega⟩, rfl⟩
  have hlaw_P' : P'.map (fun a => colRatio[a](Finset.univ, Finset.univ, j)) =
      P.map (fun a => colRatio[a](Finset.univ.erase (Fin.last N), Finset.univ, j)) := by
    let restrict : (Fin (N + 1) → Fin M → ℝ) → (Fin N → Fin M → ℝ) := fun a i k => a (e i) k
    have hmp : MeasurePreserving restrict P P' :=
      measurePreserving_pi_comp_injective _ e.injective
    rw [← hmp.map_eq, Measure.map_map (measurable_colRatio_univ j) hmp.measurable]
    congr 1; ext a
    have hZ1 : Z[restrict a]((Finset.univ : Finset (Fin N)), (Finset.univ : Finset (Fin M))) =
        Z[a](Finset.univ.erase (Fin.last N), Finset.univ) := by
      have h := Finset.embeddingSum_comp (S := (Finset.univ : Finset (Fin N)))
        (T := (Finset.univ : Finset (Fin M))) e (Equiv.refl (Fin M)).toEmbedding a
      rw [Equiv.refl_toEmbedding, Finset.map_refl, hrange] at h; exact h
    have hZ2 : Z[restrict a]((Finset.univ : Finset (Fin N)),
        (Finset.univ : Finset (Fin M)).erase j) =
        Z[a](Finset.univ.erase (Fin.last N), Finset.univ.erase j) := by
      have h := Finset.embeddingSum_comp (S := (Finset.univ : Finset (Fin N)))
        (T := (Finset.univ : Finset (Fin M)).erase j) e (Equiv.refl (Fin M)).toEmbedding a
      rw [Equiv.refl_toEmbedding, Finset.map_refl, hrange] at h; exact h
    simp only [Function.comp_apply, hZ1, hZ2]
  rw [hlaw_P']
  let X : (Fin (N + 1) → Fin M → ℝ) → ℝ := fun a => colRatio[a](Finset.univ, Finset.univ, j)
  let Y : (Fin (N + 1) → Fin M → ℝ) → ℝ :=
    fun a => colRatio[a](Finset.univ.erase (Fin.last N), Finset.univ, j)
  have hXm : Measurable X := measurable_colRatio_univ j
  have hYm : Measurable Y := (measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)
  refine (transportCost_le_lintegral (P := P) (X := X) (Y := Y)
    ⟨hXm.aemeasurable, rfl⟩ ⟨hYm.aemeasurable, rfl⟩ (measurable_edist.pow_const 2)).trans ?_
  have hpt : ∀ a, edist (X a) (Y a) ^ 2 = ENNReal.ofReal ((X a - Y a) ^ 2) := fun a => by
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp_rw [hpt]
  have hint : Integrable (fun a => (X a - Y a) ^ 2) P := by
    have hae := ae_forall_forall_pi_pi (ι := Fin (N + 1)) (κ := Fin M) hpos_w
    refine Integrable.of_bound ((hXm.sub hYm).pow_const 2).aestronglyMeasurable 1
      (hae.mono fun a ha => ?_)
    have ha0 : ∀ x ∈ (Finset.univ : Finset (Fin (N + 1))), ∀ y ∈ (Finset.univ : Finset (Fin M)),
        0 ≤ a x y := fun x _ y _ => (ha x y).le
    have h1 := embeddingSum_erase_div_nonneg (j := j) ha0
    have h2 := embeddingSum_erase_div_le_one (j := j) ha0
    have h3 := embeddingSum_erase_div_nonneg (S := Finset.univ.erase (Fin.last N))
      (T := Finset.univ) (j := j) fun x _ y _ => (ha x y).le
    have h4 := embeddingSum_erase_div_le_one (S := Finset.univ.erase (Fin.last N))
      (T := Finset.univ) (j := j) fun x _ y _ => (ha x y).le
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
  have h747 := integral_sq_sub_cavityU_erase_row_le (ι := Fin (N + 1)) (κ := Fin M)
    (ρ := weightLaw[γ]) (S := Finset.univ) (T := Finset.univ) hpos_w
    (Finset.mem_univ (Fin.last N)) (Finset.mem_univ j)
  simp only [Finset.card_univ, Fintype.card_fin] at h747
  exact ENNReal.ofReal_le_ofReal h747

/-- Column-ratio law is independent of the chosen column `j : Fin M` by column exchangeability. -/
private lemma map_colRatio_eq_of_fin {N M : ℕ} {γ : ℝ} (j₁ j₂ : Fin M) :
    weightMatrixLaw[Fin N, Fin M, γ].map (fun a => colRatio[a](Finset.univ, Finset.univ, j₁)) =
      weightMatrixLaw[Fin N, Fin M, γ].map
        (fun a => colRatio[a](Finset.univ, Finset.univ, j₂)) := by
  have : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul _
  let σ : Equiv.Perm (Fin M) := Equiv.swap j₁ j₂
  have hmp : MeasurePreserving (fun (a : Fin N → Fin M → ℝ) i k => a i (σ k))
      weightMatrixLaw[Fin N, Fin M, γ] weightMatrixLaw[Fin N, Fin M, γ] :=
    measurePreserving_pi _ _ fun _ => measurePreserving_pi_comp_injective _ σ.injective
  conv_lhs => rw [← hmp.map_eq]
  rw [Measure.map_map (measurable_colRatio_univ j₁) hmp.measurable]
  congr 1; ext a
  have hZ1 :
      Z[fun i k => a i (σ k)]((Finset.univ : Finset (Fin N)), (Finset.univ : Finset (Fin M))) =
      Z[a](Finset.univ, Finset.univ) := by
    have h := Finset.embeddingSum_comp (S := (Finset.univ : Finset (Fin N)))
      (T := (Finset.univ : Finset (Fin M))) (Equiv.refl (Fin N)).toEmbedding σ.toEmbedding a
    rw [Equiv.refl_toEmbedding, Finset.map_refl, Finset.map_univ_equiv] at h
    exact h
  have hZ2 : Z[fun i k => a i (σ k)]((Finset.univ : Finset (Fin N)),
      (Finset.univ : Finset (Fin M)).erase j₁) = Z[a](Finset.univ, Finset.univ.erase j₂) := by
    have h := Finset.embeddingSum_comp (S := (Finset.univ : Finset (Fin N)))
      (T := (Finset.univ : Finset (Fin M)).erase j₁) (Equiv.refl (Fin N)).toEmbedding
      σ.toEmbedding a
    rw [Equiv.refl_toEmbedding, Finset.map_refl, Finset.map_erase, Finset.map_univ_equiv,
      Equiv.coe_toEmbedding] at h
    have hσj : σ j₁ = j₂ := Equiv.swap_apply_left j₁ j₂
    rwa [hσj] at h
  simp only [Function.comp_apply, hZ1, hZ2]

/-- Law of the first column ratio `u_{N, m + 1}(0)` at weight scale `γ`. -/
private noncomputable def colRatioZeroLaw (N m : ℕ) (γ : ℝ) : Measure ℝ :=
  weightMatrixLaw[Fin N, Fin (m + 1), γ].map
    fun (a : Fin N → Fin (m + 1) → ℝ) =>
      colRatio[a]((Finset.univ : Finset (Fin N)), (Finset.univ : Finset (Fin (m + 1))),
        ⟨0, Nat.succ_pos m⟩)

private lemma isProbabilityMeasure_colRatioZeroLaw (N m : ℕ) (γ : ℝ) :
    IsProbabilityMeasure (colRatioZeroLaw N m γ) := by
  have : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul _
  exact ⟨by
    rw [colRatioZeroLaw, Measure.map_apply (measurable_colRatio_univ ⟨0, Nat.succ_pos m⟩)
      MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- **Iterated column-removal `Δ`-bound:** adding `d` columns to `(N, m + 1)` shifts the law of the
first column ratio by at most `4 ^ d * ENNReal.ofReal (1 / (m + 1))`. -/
private lemma transportCost_colRatio_add_cols_le {N : ℕ} {γ : ℝ} (hγ0 : 0 < γ) :
    ∀ (d m : ℕ),
      transportCost (fun x y : ℝ => edist x y ^ 2)
        (colRatioZeroLaw N (m + d) γ) (colRatioZeroLaw N m γ) ≤
        (4 : ℝ≥0∞) ^ d * ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)) := by
  intro d
  induction d with
  | zero =>
    intro m
    have : IsProbabilityMeasure (colRatioZeroLaw N m γ) :=
      isProbabilityMeasure_colRatioZeroLaw N m γ
    simp only [Nat.add_zero, pow_zero, one_mul]
    have hμ : transportCost (fun x y : ℝ => edist x y ^ 2)
        (colRatioZeroLaw N m γ) (colRatioZeroLaw N m γ) = 0 := by
      refine le_antisymm ?_ zero_le
      refine (transportCost_le_lintegral (P := colRatioZeroLaw N m γ) (X := id) (Y := id)
        ⟨measurable_id.aemeasurable, Measure.map_id⟩
        ⟨measurable_id.aemeasurable, Measure.map_id⟩
        (measurable_edist.pow_const 2)).trans (le_of_eq ?_)
      simp
    rw [hμ]; exact zero_le
  | succ d ih =>
    intro m
    have : IsProbabilityMeasure (colRatioZeroLaw N (m + d) γ) :=
      isProbabilityMeasure_colRatioZeroLaw N (m + d) γ
    have hstep : transportCost (fun x y : ℝ => edist x y ^ 2)
        (colRatioZeroLaw N (m + (d + 1)) γ) (colRatioZeroLaw N (m + d) γ) ≤
        ENNReal.ofReal (1 / ((m + d + 1 : ℕ) : ℝ)) :=
      transportCost_colRatio_erase_col_le (N := N) (M := m + d + 1) hγ0 ⟨0, Nat.succ_pos _⟩
    have hih := ih m
    refine (transportCost_edist_sq_le_two_mul_add _ (colRatioZeroLaw N (m + d) γ) _).trans ?_
    refine (mul_le_mul_right (add_le_add hstep hih) 2).trans ?_
    have hle1 : ENNReal.ofReal (1 / ((m + d + 1 : ℕ) : ℝ)) ≤
        ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)) :=
      ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.succ_pos m))
        (by exact_mod_cast (by omega : m + 1 ≤ m + d + 1)))
    have h1le4 : (1 : ℝ≥0∞) ≤ (4 : ℝ≥0∞) ^ d := by
      calc (1 : ℝ≥0∞) = 1 ^ d := (one_pow d).symm
        _ ≤ 4 ^ d := pow_le_pow_left' (by norm_num) d
    calc 2 * (ENNReal.ofReal (1 / ((m + d + 1 : ℕ) : ℝ)) +
            4 ^ d * ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)))
        ≤ 2 * (4 ^ d * ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)) +
            4 ^ d * ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ))) := by
          gcongr
          calc ENNReal.ofReal (1 / ((m + d + 1 : ℕ) : ℝ))
              ≤ 1 * ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)) := by rw [one_mul]; exact hle1
            _ ≤ 4 ^ d * ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)) := by gcongr
      _ = 4 ^ (d + 1) * ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)) := by
          rw [pow_succ, ← two_mul]; ring

/-- `Δ`-convergence of the off-lattice column-ratio law `colRatioZeroLaw n (M n + j) (β (n + 1))`
to `μ` for each fixed step `j < ⌈1 + α⌉₊ + 1`, by chaining at most `⌈1 + α⌉₊ + 1` column removals
and one row removal onto Theorem 7.1.2. -/
private lemma tendsto_transportCost_colRatioZeroLaw_step {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    {μ : Measure ℝ}
    (hlim_u : ∀ (j : ∀ N : ℕ, 0 < ⌊(N : ℝ) * (1 + α)⌋₊ → Fin ⌊(N : ℝ) * (1 + α)⌋₊),
      Tendsto (fun N : ℕ =>
        if hM : 0 < ⌊(N : ℝ) * (1 + α)⌋₊ then
          transportCost (fun x y : ℝ => edist x y ^ 2)
            (weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N].map
              fun a => colRatio[a](Finset.univ, Finset.univ, j N hM)) μ
        else 0) atTop (𝓝 0))
    {j : ℕ} (hjD : j < Nat.ceil (1 + α) + 1) :
    Tendsto (fun n : ℕ =>
      transportCost (fun x y : ℝ => edist x y ^ 2)
        (colRatioZeroLaw n (⌊(n : ℝ) * (1 + α)⌋₊ + j) (β * ((n + 1 : ℕ) : ℝ))) μ)
      atTop (𝓝 0) := by
  let M (N : ℕ) : ℕ := ⌊(N : ℝ) * (1 + α)⌋₊
  let D : ℕ := Nat.ceil (1 + α) + 1
  have hdiff_le : ∀ n : ℕ, M (n + 1) - M n ≤ D := fun n => by
    have h1 : (M (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (1 + α) := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) * (1 + α) - 1 < (M n : ℝ) := Nat.sub_one_lt_floor _
    have h3 : (1 + α : ℝ) ≤ Nat.ceil (1 + α) := Nat.le_ceil _
    have h4 : (M (n + 1) : ℝ) < (M n : ℝ) + (D : ℝ) := by push_cast [D] at h1 ⊢; linarith
    have h5 : M (n + 1) < M n + D := by exact_mod_cast h4
    omega
  have hM_succ_pos : ∀ n : ℕ, 0 < M (n + 1) := fun n => Nat.floor_pos.2 (by push_cast; nlinarith)
  let θ_row (n : ℕ) : Measure ℝ := colRatioZeroLaw (n + 1) (M (n + 1) - 1) (β * ((n + 1 : ℕ) : ℝ))
  let θ_mid (n : ℕ) : Measure ℝ := colRatioZeroLaw n (M (n + 1) - 1) (β * ((n + 1 : ℕ) : ℝ))
  have hθ_row_lim : Tendsto (fun n =>
      transportCost (fun x y : ℝ => edist x y ^ 2) (θ_row n) μ) atTop (𝓝 0) := by
    have h := (hlim_u (fun N hN => ⟨0, hN⟩)).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun n => ?_
    dsimp only [Function.comp_apply, θ_row, colRatioZeroLaw]
    rw [dite_eq_left (hM_succ_pos n)]
    have hsub : M (n + 1) - 1 + 1 = M (n + 1) := Nat.sub_add_cancel (hM_succ_pos n)
    generalize_proofs h1 h2
    revert h1 h2
    rw [hsub]
    intro h1 h2; rfl
  have hbound : ∀ᶠ n : ℕ in atTop,
      transportCost (fun x y : ℝ => edist x y ^ 2)
        (colRatioZeroLaw n (M n + j) (β * ((n + 1 : ℕ) : ℝ))) μ ≤
        2 * ((4 : ℝ≥0∞) ^ D * ENNReal.ofReal (1 / (M n : ℝ)) +
          2 * (ENNReal.ofReal (1 / (M (n + 1) : ℝ)) +
            transportCost (fun x y : ℝ => edist x y ^ 2) (θ_row n) μ)) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hMn_pos : 0 < M n := Nat.floor_pos.2 (by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith)
    have hMn_le : M n ≤ M (n + 1) := Nat.floor_mono (by push_cast; nlinarith)
    have hγ0 : 0 < β * ((n + 1 : ℕ) : ℝ) := by positivity
    have : IsProbabilityMeasure (θ_mid n) := isProbabilityMeasure_colRatioZeroLaw _ _ _
    have : IsProbabilityMeasure (θ_row n) := isProbabilityMeasure_colRatioZeroLaw _ _ _
    have hstep_row : transportCost (fun x y : ℝ => edist x y ^ 2) (θ_mid n) (θ_row n) ≤
        ENNReal.ofReal (1 / (M (n + 1) : ℝ)) := by
      rw [transportCost_edist_sq_comm]
      have h := transportCost_colRatio_erase_row_le (N := n) (M := M (n + 1) - 1 + 1) hγ0
        ⟨0, Nat.succ_pos _⟩
      refine h.trans_eq ?_
      rw [Nat.sub_add_cancel (hM_succ_pos n)]
    have hstep_col : transportCost (fun x y : ℝ => edist x y ^ 2)
        (colRatioZeroLaw n (M n + j) (β * ((n + 1 : ℕ) : ℝ))) (θ_mid n) ≤
        (4 : ℝ≥0∞) ^ D * ENNReal.ofReal (1 / (M n : ℝ)) := by
      have hadd_cols : ∀ (m₁ m₂ : ℕ), m₁ ≤ m₂ → m₂ - m₁ ≤ D → M n ≤ m₁ + 1 →
          transportCost (fun x y : ℝ => edist x y ^ 2)
            (colRatioZeroLaw n m₂ (β * ((n + 1 : ℕ) : ℝ)))
            (colRatioZeroLaw n m₁ (β * ((n + 1 : ℕ) : ℝ))) ≤
            (4 : ℝ≥0∞) ^ D * ENNReal.ofReal (1 / (M n : ℝ)) := by
        intro m₁ m₂ h12 hd hm_ge
        set d := m₂ - m₁
        have hm2_eq : m₂ = m₁ + d := by omega
        rw [hm2_eq]
        exact (transportCost_colRatio_add_cols_le (N := n) hγ0 d m₁).trans
          (mul_le_mul' (pow_le_pow_right₀ (by norm_num) hd)
            (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (Nat.cast_pos.2 hMn_pos)
              (by exact_mod_cast hm_ge))))
      rcases le_total (M n + j) (M (n + 1) - 1) with hle | hle
      · rw [transportCost_edist_sq_comm]
        exact hadd_cols (M n + j) (M (n + 1) - 1) hle
          (by have := hdiff_le n; omega) (by omega)
      · exact hadd_cols (M (n + 1) - 1) (M n + j) hle
          (by omega) (by omega)
    refine (transportCost_edist_sq_le_two_mul_add _ (θ_mid n) μ).trans ?_
    refine mul_le_mul_right (add_le_add hstep_col ?_) 2
    exact (transportCost_edist_sq_le_two_mul_add (θ_mid n) (θ_row n) μ).trans
      (mul_le_mul_right (add_le_add hstep_row le_rfl) 2)
  have hM_atTop : Tendsto (fun n : ℕ => (M n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => (Nat.sub_one_lt_floor _).le) ?_
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith : (0 : ℝ) < 1 + α)).atTop_add
      tendsto_const_nhds
  have hlim1 : Tendsto (fun n : ℕ => (4 : ℝ≥0∞) ^ D * ENNReal.ofReal (1 / (M n : ℝ)))
      atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ => (1 : ℝ) / (M n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hM_atTop
    have h := ENNReal.Tendsto.const_mul (a := (4 : ℝ≥0∞) ^ D)
      (by simpa using ENNReal.tendsto_ofReal hreal) (Or.inr (ENNReal.pow_ne_top (by norm_num)))
    simpa using h
  have hlim2 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (M (n + 1) : ℝ))) atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ => (1 : ℝ) / (M (n + 1) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hM_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using ENNReal.tendsto_ofReal hreal
  have hrhs : Tendsto (fun n : ℕ =>
      2 * ((4 : ℝ≥0∞) ^ D * ENNReal.ofReal (1 / (M n : ℝ)) +
        2 * (ENNReal.ofReal (1 / (M (n + 1) : ℝ)) +
          transportCost (fun x y : ℝ => edist x y ^ 2) (θ_row n) μ))) atTop (𝓝 0) := by
    have ha := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) (hlim2.add hθ_row_lim)
      (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    rw [zero_add, mul_zero] at ha
    have hb := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) (hlim1.add ha)
      (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    simpa using hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ => zero_le) hbound

/-- Uniform small-ball bound for `colRatioZeroLaw n (M n + j) (β (n + 1))`. -/
private lemma eventually_colRatioZeroLaw_step_lt_le {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ80 : β ≤ α / 80) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 < t →
      colRatioZeroLaw n (⌊(n : ℝ) * (1 + α)⌋₊ + j) (β * ((n + 1 : ℕ) : ℝ)) (Iio t) ≤
        ENNReal.ofReal ((1 + (1 + 2 * (8 * exp 1 * β / α) ^ 4) / β) * t) := by
  let M (N : ℕ) : ℕ := ⌊(N : ℝ) * (1 + α)⌋₊
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (1 / β) (max 2 (6 / α)))
  filter_upwards [eventually_ge_atTop (max N₁ 2)] with n hn t ht
  have hn_ge1 : (N₁ : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hγ : 1 ≤ β * ((n + 1 : ℕ) : ℝ) := by
    have h1 := (div_lt_iff₀ hβ0).1 (lt_of_lt_of_le ((le_max_left _ _).trans_lt hN₁) hn_ge1)
    push_cast; nlinarith
  have hαn : 6 < α * n := (div_lt_iff₀ hα).1
    (lt_of_lt_of_le (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN₁) hn_ge1)
    |>.trans_eq (mul_comm _ _)
  have hM_ge : (n : ℝ) * (1 + α) - 1 < (M n : ℝ) := Nat.sub_one_lt_floor _
  have hMN : n + 1 ≤ M n + j + 1 := by
    have : (n : ℝ) < (M n : ℝ) := by nlinarith
    have : n < M n := Nat.cast_lt.1 this
    omega
  have hs : α * (n : ℝ) / 2 ≤ ((M n + j + 1) - n : ℕ) := by
    rw [Nat.cast_sub (by omega : n ≤ M n + j + 1)]; push_cast; nlinarith
  have hγs : 16 * (β * ((n + 1 : ℕ) : ℝ)) ≤ α * (n : ℝ) / 2 := by
    have : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)]
    nlinarith
  have hbd := measure_colRatio_lt_le_of_slack (N := n) (M := M n + j + 1)
    (γ := β * ((n + 1 : ℕ) : ℝ)) (s := α * (n : ℝ) / 2)
    (by omega) hMN hγ hs hγs ⟨0, Nat.succ_pos _⟩ ht
  rw [colRatioZeroLaw, Measure.map_apply (measurable_colRatio_univ _) measurableSet_Iio]
  refine hbd.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ ht.le))
  have hratio1 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hn0]; push_cast
    linarith [show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)]
  have hratio2 : (n : ℝ) / (β * ((n + 1 : ℕ) : ℝ)) ≤ 1 / β := by
    rw [div_le_div_iff₀ (by positivity) hβ0]; push_cast; nlinarith
  have hbase : 2 * exp 1 * (β * ((n + 1 : ℕ) : ℝ)) / (α * (n : ℝ) / 2) ≤ 8 * exp 1 * β / α := by
    have heq : 2 * exp 1 * (β * ((n + 1 : ℕ) : ℝ)) / (α * (n : ℝ) / 2) =
        (4 * exp 1 * β / α) * (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by field_simp; ring
    rw [heq]
    calc (4 * exp 1 * β / α) * (((n + 1 : ℕ) : ℝ) / (n : ℝ))
        ≤ (4 * exp 1 * β / α) * 2 := mul_le_mul_of_nonneg_left hratio1 (by positivity)
      _ = 8 * exp 1 * β / α := by ring
  have hpow4 : (2 * exp 1 * (β * ((n + 1 : ℕ) : ℝ)) / (α * (n : ℝ) / 2)) ^ 4 ≤
      (8 * exp 1 * β / α) ^ 4 := pow_le_pow_left₀ (by positivity) hbase 4
  have hmul : (1 + 2 * (2 * exp 1 * (β * ((n + 1 : ℕ) : ℝ)) / (α * (n : ℝ) / 2)) ^ 4) *
      (n : ℝ) / (β * ((n + 1 : ℕ) : ℝ)) ≤ (1 + 2 * (8 * exp 1 * β / α) ^ 4) / β := by
    rw [mul_div_assoc]
    calc (1 + 2 * (2 * exp 1 * (β * ((n + 1 : ℕ) : ℝ)) / (α * (n : ℝ) / 2)) ^ 4) *
          ((n : ℝ) / (β * ((n + 1 : ℕ) : ℝ)))
        ≤ (1 + 2 * (8 * exp 1 * β / α) ^ 4) * (1 / β) :=
          mul_le_mul (by linarith) hratio2 (by positivity) (by positivity)
      _ = (1 + 2 * (8 * exp 1 * β / α) ^ 4) / β := by ring
  linarith

/-- **(H1b) from Theorem 7.1.2:** along `M(n) = ⌊n(1 + α)⌋` and for `0 < β ≤ α / 80`, if
`Δ(L(u_{N, M(N)}(j)), μ) → 0` for every column selection `j` (as proved by Theorem 7.1.2) and
`μ` is supported on `[0, 1]`, then uniformly over the column steps
`j < M(n + 1) - M(n)` at weight scale `β (n + 1)`,
`-E log u_{n, M(n) + j + 1}(last) → -∫ log x dμ`. -/
theorem tendsto_neg_integral_log_colRatio_steps_of_tendsto_transportCost
    {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ80 : β ≤ α / 80)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ_supp : μ (Icc (0 : ℝ) 1) = 1)
    (hlim_u : ∀ (j : ∀ N : ℕ, 0 < ⌊(N : ℝ) * (1 + α)⌋₊ → Fin ⌊(N : ℝ) * (1 + α)⌋₊),
      Tendsto (fun N : ℕ =>
        if hM : 0 < ⌊(N : ℝ) * (1 + α)⌋₊ then
          transportCost (fun x y : ℝ => edist x y ^ 2)
            (weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N].map
              fun a => colRatio[a](Finset.univ, Finset.univ, j N hM)) μ
        else 0) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ∀ j < ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ - ⌊(n : ℝ) * (1 + α)⌋₊,
        |(-∫ a : Fin n → Fin (⌊(n : ℝ) * (1 + α)⌋₊ + j + 1) → ℝ,
            log (colRatio[a](Finset.univ, Finset.univ,
              Fin.last (⌊(n : ℝ) * (1 + α)⌋₊ + j)))
            ∂weightMatrixLaw[Fin n,
              Fin (⌊(n : ℝ) * (1 + α)⌋₊ + j + 1), β * ((n + 1 : ℕ) : ℝ)]) -
          (-∫ x, log x ∂μ)| ≤ ε := by
  let M (N : ℕ) : ℕ := ⌊(N : ℝ) * (1 + α)⌋₊
  let D : ℕ := Nat.ceil (1 + α) + 1
  have hdiff_le : ∀ n : ℕ, M (n + 1) - M n ≤ D := fun n => by
    have h1 : (M (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (1 + α) := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) * (1 + α) - 1 < (M n : ℝ) := Nat.sub_one_lt_floor _
    have h3 : (1 + α : ℝ) ≤ Nat.ceil (1 + α) := Nat.le_ceil _
    have h4 : (M (n + 1) : ℝ) < (M n : ℝ) + (D : ℝ) := by push_cast [D] at h1 ⊢; linarith
    have h5 : M (n + 1) < M n + D := by exact_mod_cast h4
    omega
  have hμ_ici : μ (Ici (0 : ℝ)) = 1 :=
    le_antisymm prob_le_one (hμ_supp ▸ measure_mono fun _ hx => hx.1)
  have hμ_mom2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
    have hae : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 :=
      ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hμ_supp)
    calc ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂μ :=
          lintegral_mono_ae (hae.mono fun x hx => by
            rw [Real.enorm_eq_ofReal hx.1, ENNReal.rpow_two, ← ENNReal.ofReal_pow hx.1]
            exact ENNReal.ofReal_le_one.2 (by nlinarith [hx.1, hx.2]))
      _ = 1 := by simp
      _ < ⊤ := ENNReal.one_lt_top
  have hfixed : ∀ j : ℕ, j < D →
      Tendsto (fun n : ℕ =>
        -∫ a : Fin n → Fin (M n + j + 1) → ℝ,
          log (colRatio[a](Finset.univ, Finset.univ, Fin.last (M n + j)))
          ∂weightMatrixLaw[Fin n, Fin (M n + j + 1), β * ((n + 1 : ℕ) : ℝ)])
        atTop (𝓝 (-∫ x, log x ∂μ)) := by
    intro j hjD
    let θs (n : ℕ) : Measure ℝ := colRatioZeroLaw n (M n + j) (β * ((n + 1 : ℕ) : ℝ))
    have : ∀ n, IsProbabilityMeasure (θs n) := fun n => isProbabilityMeasure_colRatioZeroLaw _ _ _
    have hsupp : ∀ᶠ n : ℕ in atTop, θs n (Ici (0 : ℝ)) = 1 := by
      filter_upwards [eventually_ge_atTop 1] with n _
      have hγ0 : 0 < β * ((n + 1 : ℕ) : ℝ) := by positivity
      have : IsProbabilityMeasure weightLaw[β * ((n + 1 : ℕ) : ℝ)] :=
        isProbabilityMeasure_map_exp_neg_mul _
      have hae_P := ae_forall_forall_pi_pi (ι := Fin n) (κ := Fin (M n + j + 1))
        ((ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ h => (exp_pos _).trans_le h.1)
      dsimp only [θs, colRatioZeroLaw]
      rw [Measure.map_apply (measurable_colRatio_univ _) measurableSet_Ici,
        ← prob_compl_eq_zero_iff ((measurable_colRatio_univ _) measurableSet_Ici)]
      change weightMatrixLaw[Fin n, Fin (M n + j + 1), β * ((n + 1 : ℕ) : ℝ)]
        {a | ¬(0 : ℝ) ≤ colRatio[a](Finset.univ, Finset.univ, ⟨0, Nat.succ_pos _⟩)} = 0
      rw [← ae_iff]
      exact hae_P.mono fun a ha => embeddingSum_erase_div_nonneg fun x _ y _ => (ha x y).le
    have hmom2 : ∀ᶠ n : ℕ in atTop, ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(θs n) ≤ ENNReal.ofReal 1 := by
      filter_upwards [eventually_ge_atTop 1] with n _
      have hγ0 : 0 < β * ((n + 1 : ℕ) : ℝ) := by positivity
      have : IsProbabilityMeasure weightLaw[β * ((n + 1 : ℕ) : ℝ)] :=
        isProbabilityMeasure_map_exp_neg_mul _
      have hae_P := ae_forall_forall_pi_pi (ι := Fin n) (κ := Fin (M n + j + 1))
        ((ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ h => (exp_pos _).trans_le h.1)
      dsimp only [θs, colRatioZeroLaw]
      rw [lintegral_map (continuous_enorm.measurable.pow_const _) (measurable_colRatio_univ _),
        ENNReal.ofReal_one]
      calc ∫⁻ a, ‖colRatio[a](Finset.univ, Finset.univ, ⟨0, Nat.succ_pos _⟩)‖ₑ ^ (2 : ℝ)
              ∂weightMatrixLaw[Fin n, Fin (M n + j + 1), β * ((n + 1 : ℕ) : ℝ)]
          ≤ ∫⁻ _a, (1 : ℝ≥0∞)
              ∂weightMatrixLaw[Fin n, Fin (M n + j + 1), β * ((n + 1 : ℕ) : ℝ)] :=
            lintegral_mono_ae (hae_P.mono fun a ha => by
              have h0 := embeddingSum_erase_div_nonneg (S := Finset.univ) (T := Finset.univ)
                (j := ⟨0, Nat.succ_pos _⟩) fun x _ y _ => (ha x y).le
              have h1 := embeddingSum_erase_div_le_one (S := Finset.univ) (T := Finset.univ)
                (j := ⟨0, Nat.succ_pos _⟩) fun x _ y _ => (ha x y).le
              rw [Real.enorm_eq_ofReal h0, ENNReal.rpow_two, ← ENNReal.ofReal_pow h0]
              exact ENNReal.ofReal_le_one.2 (by nlinarith))
        _ = 1 := by rw [lintegral_const, measure_univ, one_mul]
    have hlog_lim := tendsto_integral_log_of_tendsto_transportCost_edist_sq hsupp hμ_ici
      zero_le_one hmom2 hμ_mom2 (by positivity)
      (eventually_colRatioZeroLaw_step_lt_le hα hβ0 hβ80 j)
      (tendsto_transportCost_colRatioZeroLaw_step hα hβ0 hlim_u hjD)
    refine hlog_lim.neg.congr fun n => ?_
    congr 1
    have hEq := map_colRatio_eq_of_fin (N := n) (M := M n + j + 1)
      (γ := β * ((n + 1 : ℕ) : ℝ)) ⟨0, Nat.succ_pos _⟩ (Fin.last (M n + j))
    dsimp only [θs, colRatioZeroLaw]
    rw [hEq, integral_map (measurable_colRatio_univ _).aemeasurable
      measurable_log.aestronglyMeasurable]
  intro ε hε
  have hall : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range D,
      |(-∫ a : Fin n → Fin (M n + j + 1) → ℝ,
          log (colRatio[a](Finset.univ, Finset.univ, Fin.last (M n + j)))
          ∂weightMatrixLaw[Fin n, Fin (M n + j + 1), β * ((n + 1 : ℕ) : ℝ)]) -
        (-∫ x, log x ∂μ)| ≤ ε := by
    rw [eventually_all_finset]
    intro j hj
    have h := (Metric.tendsto_nhds.1 (hfixed j (Finset.mem_range.1 hj)) ε hε)
    exact h.mono fun n hn => by rw [Real.dist_eq] at hn; exact hn.le
  filter_upwards [hall] with n hn j hj
  exact hn j (Finset.mem_range.2 (lt_of_lt_of_le hj (hdiff_le n)))

/-- **Corrected Theorem 7.1.4 (assuming only the uniform energy-limit hypothesis (H2)):**
for every `α > 0`, there exists `β₀ > 0` such that for every `β ∈ (0, β₀]`, if `(μ, ν)` is the
unique fixed-point pair of Theorem 7.1.2 (`existsUnique_assignment_fixedPoint_and_tendsto`) and
the energy per site `e_n(β')` converges uniformly on `[β, 2β]` to a function `e` continuous at
`β` (notes hypothesis (H2)), then
`(1 / N) E log Z_{N, M(N)} → -(1 + α) ∫ log dμ - ∫ log dν - e(β)`.
Both cavity-log hypotheses (H1a) and (H1b) are proved unconditionally from Theorem 7.1.2 and
the small-ball bounds; only (H2) remains as a hypothesis. -/
theorem tendsto_assignment_freeEnergy_of_fixedPoint_and_energy_limit
    {α β : ℝ} {e : ℝ → ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ80 : β ≤ α / 80)
    (he_cont : ContinuousAt e β)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_supp : μ (Icc (0 : ℝ) 1) = 1)
    (hν_supp : ν (Ici (0 : ℝ)) = 1) (hν_mom2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν < ⊤)
    (hlim_u : ∀ (j : ∀ N : ℕ, 0 < ⌊(N : ℝ) * (1 + α)⌋₊ → Fin ⌊(N : ℝ) * (1 + α)⌋₊),
      Tendsto (fun N : ℕ =>
        if hM : 0 < ⌊(N : ℝ) * (1 + α)⌋₊ then
          transportCost (fun x y : ℝ => edist x y ^ 2)
            (weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N].map
              fun a => colRatio[a](Finset.univ, Finset.univ, j N hM)) μ
        else 0) atTop (𝓝 0))
    (hlim_w : ∀ (i : ∀ N : ℕ, 0 < N → Fin N),
      Tendsto (fun N : ℕ =>
        if hN : 0 < N then
          transportCost (fun x y : ℝ => edist x y ^ 2)
            (weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N].map
              fun a => rowRatio[a](Finset.univ, Finset.univ, i N hN)) ν
        else 0) atTop (𝓝 0))
    (hH2_energy : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ β' ∈ Icc β (2 * β),
      |β' * (∫ c : Fin n → Fin ⌊(n : ℝ) * (1 + α)⌋₊ → ℝ,
          ((∑ σ : Fin n ↪ Fin ⌊(n : ℝ) * (1 + α)⌋₊,
              exp (-(β' * (n : ℝ) * ∑ i : Fin n, c i (σ i))) * ∑ i : Fin n, c i (σ i)) /
            ∑ σ : Fin n ↪ Fin ⌊(n : ℝ) * (1 + α)⌋₊,
              exp (-(β' * (n : ℝ) * ∑ i : Fin n, c i (σ i))))
          ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin ⌊(n : ℝ) * (1 + α)⌋₊ =>
            volume.restrict (Icc (0 : ℝ) 1))) - e β'| ≤ ε) :
    Tendsto (fun N : ℕ =>
      (N : ℝ)⁻¹ * ∫ a : Fin N → Fin ⌊(N : ℝ) * (1 + α)⌋₊ → ℝ,
        log (Z[a](Finset.univ, Finset.univ))
        ∂weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N])
      atTop (𝓝 (-(1 + α) * (∫ x, log x ∂μ) - (∫ x, log x ∂ν) - e β)) :=
  tendsto_assignment_freeEnergy_of_cavity_and_energy_limits hα hβ0 he_cont
    (tendsto_neg_integral_log_rowRatio_of_tendsto_transportCost hα hβ0 hβ80 hν_supp hν_mom2 hlim_w)
    (tendsto_neg_integral_log_colRatio_steps_of_tendsto_transportCost hα hβ0 hβ80 hμ_supp hlim_u)
    hH2_energy

end SmallBallAndRegularity

end SpinGlasses
