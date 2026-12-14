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
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CoordinateAverageBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.JensenLog
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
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
4. **Corrected conditional free-energy formula** (`tendsto_freeEnergy_of_cavity_limits`,
   `tendsto_assignment_freeEnergy_of_cavity_and_scale_limits`):
   deriving the telescoping decomposition from `assignment_freeEnergy_telescoping_step` and
   assuming only (H1) (convergence of the row and column log-cavity expectations) and (H2)
   (convergence of the weight-scale shift `D_R → -e`),
   `(1 / N) E log Z_{N, M(N)} → -(1 + α) ∫ log x dμ - ∫ log x dν - e` (notes Proposition 3).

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

/-- Elementary inequality `exp (-z) ≤ 1 - z + z² / 2` for `z ≥ 0`. -/
private theorem exp_neg_le_one_sub_add_sq_div_two {z : ℝ} (hz : 0 ≤ z) :
    exp (-z) ≤ 1 - z + z ^ 2 / 2 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ 1 - t + t ^ 2 / 2 - exp (-t) := by
    intro t ht
    have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) t,
        HasDerivWithinAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - exp (-x))
          (-1 + x + exp (-x)) (Set.Icc 0 t) x := fun x _ => by
      have hd1 : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2) (-1 + x) x := by
        have h := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
          ((hasDerivAt_pow 2 x).div_const 2)
        exact h.congr_deriv (by ring)
      have hd2 : HasDerivAt (fun x : ℝ => exp (-x)) (-exp (-x)) x := by
        simpa using (hasDerivAt_id x).neg.exp
      exact (hd1.sub hd2).congr_deriv (by ring) |>.hasDerivWithinAt
    have hmono : MonotoneOn (fun x : ℝ => 1 - x + x ^ 2 / 2 - exp (-x)) (Set.Icc 0 t) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
        (by fun_prop : Continuous fun x : ℝ => 1 - x + x ^ 2 / 2 - exp (-x)).continuousOn
        (fun x hx => (hderiv x (interior_subset hx)).mono interior_subset)
        (fun x hx => by linarith [add_one_le_exp (-x)])
    have h0 := hmono (Set.left_mem_Icc.2 ht) (Set.right_mem_Icc.2 ht) ht
    simpa using h0
  linarith [h1 z hz]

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
    have h1 := exp_neg_le_one_sub_add_sq_div_two hz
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
        have h := exp_neg_le_one_sub_add_sq_div_two hu0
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
      have h1 := exp_neg_le_one_sub_add_sq_div_two hz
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
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hm0 : 0 < m := by linarith
  let : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul γ
  have h01 : ∀ᵐ t ∂weightLaw[γ], t ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ h => ⟨(exp_pos _).le.trans h.1, h.2⟩
  -- Positivity and integrability of `(∑ a l * u l)⁻¹` from `integrable_rpow_neg_sum_mul`
  have hind : iIndepFun (fun l (a : Fin M → ℝ) => a l) Q :=
    iIndepFun_pi fun _ => aemeasurable_id
  have hpos_int : (∀ᵐ a ∂Q, 0 < ∑ l : Fin M, u l * a l) ∧
      Integrable (fun a : Fin M → ℝ => (∑ l : Fin M, u l * a l) ^ (-(1 : ℝ))) Q := by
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
    exact ⟨ae_pos_of_mgf_neg_le hSm hS0 (by linarith) hmgf,
      (integrable_rpow_neg_of_mgf_neg_le hSm hS0 hmgf zero_lt_one (by linarith)).1⟩
  -- Express `(∑ a l * u l)⁻¹ = ∫_{t ∈ Ioi 0} exp (-t * ∑ a l * u l) dt` via Tonelli
  have hS_pos : ∀ᵐ a ∂Q, 0 < ∑ l : Fin M, a l * u l := by
    filter_upwards [hpos_int.1] with a ha
    rwa [show (∑ l : Fin M, a l * u l) = ∑ l : Fin M, u l * a l from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  have hS_nn : ∀ᵐ a ∂Q, 0 ≤ ∑ l : Fin M, a l * u l := hS_pos.mono fun _ h => h.le
  have hS_meas : Measurable (fun a : Fin M → ℝ => ∑ l : Fin M, a l * u l) := by fun_prop
  -- Laplace transform `L(t) = ∫ a, exp (-t * ∑ a l * u l) ∂Q = ∏ l, ∫ x, exp (-t x u l)`
  have hLaplace : ∀ t : ℝ, 0 ≤ t →
      ∫ a, exp (-(t * ∑ l : Fin M, a l * u l)) ∂Q =
        ∏ l : Fin M, ∫ x, exp (-(t * (x * u l))) ∂weightLaw[γ] := fun t ht => by
    have hprod : ∀ a : Fin M → ℝ,
        exp (-(t * ∑ l : Fin M, a l * u l)) = ∏ l : Fin M, exp (-(t * (a l * u l))) := fun a => by
      rw [← exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    simp_rw [hprod]
    exact integral_fintype_prod_eq_prod (μ := fun _ : Fin M => weightLaw[γ])
      (fun l x => exp (-(t * (x * u l))))
  -- Bounds on `L(t)` on three intervals: `(0, 1]`, `(1, exp (γ / 2)]`, `(exp (γ / 2), ∞)`
  have hL_le1 : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∫ a, exp (-(t * ∑ l : Fin M, a l * u l)) ∂Q ≤ exp (-((3 / 4 - δ) * m * t)) :=
    fun t ht0 ht1 => by
    rw [hLaplace t ht0.le]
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
          have hcoef_nn : 0 ≤ (3 / 4 - δ) * t := mul_nonneg (by linarith) ht0.le
          calc (3 / 4 - δ) * m * t = m * ((3 / 4 - δ) * t) := by ring
            _ ≤ ((∑ l : Fin M, u l) / γ) * ((1 - exp (-γ)) * t - t ^ 2 / 4) :=
                mul_le_mul hS_div hcoef hcoef_nn
                  (div_nonneg (Finset.sum_nonneg fun l _ => hu0 l) hγ0.le)
  have hL_mid : ∀ t : ℝ, 1 ≤ t → t ≤ exp (γ / 2) →
      ∫ a, exp (-(t * ∑ l : Fin M, a l * u l)) ∂Q ≤
        exp (-(3 / 4 - δ) * m) * t ^ (-(m / 2)) := fun t ht1 hthi => by
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    have ht_expγ : t ≤ exp γ := hthi.trans (exp_le_exp.2 (by linarith))
    rw [hLaplace t ht0.le]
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
          have hinner : 3 / 4 - δ + (1 / 2) * log t ≤ 3 / 4 - t * exp (-γ) + (1 / 2) * log t := by
            linarith
          have hinner_nn : 0 ≤ 3 / 4 - δ + (1 / 2) * log t := by linarith
          have hmul : m * (3 / 4 - δ + (1 / 2) * log t) ≤
              ((∑ l : Fin M, u l) / γ) * (3 / 4 - t * exp (-γ) + (1 / 2) * log t) :=
            mul_le_mul hS_div hinner hinner_nn
              (div_nonneg (Finset.sum_nonneg fun l _ => hu0 l) hγ0.le)
          linarith
  have hL_hi : ∀ t : ℝ, exp (γ / 2) ≤ t →
      ∫ a, exp (-(t * ∑ l : Fin M, a l * u l)) ∂Q ≤ t ^ (-(m / 2)) := fun t hthi => by
    have ht1 : 1 ≤ t := (one_le_exp (by linarith : (0 : ℝ) ≤ γ / 2)).trans hthi
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    rw [hLaplace t ht0.le]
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
          congr 1
          rw [← Finset.mul_sum, neg_mul, div_eq_inv_mul]
      _ ≤ t ^ (-(m / 2)) := by
          refine rpow_le_rpow_of_exponent_le ht1 ?_
          rw [neg_le_neg_iff, div_le_div_iff₀ two_pos (by positivity)]
          linarith
  -- Now apply Tonelli to `∫⁻ a, ENNReal.ofReal ((∑ a l * u l)⁻¹) ∂Q`
  have hton : ∫⁻ a, ENNReal.ofReal ((∑ l : Fin M, a l * u l)⁻¹) ∂Q =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (∫ a, exp (-(t * ∑ l : Fin M, a l * u l)) ∂Q) := by
    have hinv_eq : ∀ᵐ a ∂Q, ENNReal.ofReal ((∑ l : Fin M, a l * u l)⁻¹) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (exp (-(t * ∑ l : Fin M, a l * u l))) := by
      filter_upwards [hS_pos] with a ha
      have hint : IntegrableOn (fun t : ℝ => exp (-(t * ∑ l : Fin M, a l * u l))) (Set.Ioi 0) := by
        simpa [neg_mul, mul_comm] using exp_neg_integrableOn_Ioi (0 : ℝ) ha
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun t => (exp_pos _).le)]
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
    · -- Integral over `(0, 1]`
      have hc : 0 < (3 / 4 - δ) * m := mul_pos (by linarith) hm0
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
            rw [← h]
            exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by congr 1; ring
    · -- Integral over `(1, exp (γ / 2)]`
      calc ∫⁻ t in Set.Ioc (1 : ℝ) (exp (γ / 2)),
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
    · -- Integral over `(exp (γ / 2), ∞)`
      have hEpos : 0 < exp (γ / 2) := exp_pos _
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
  -- Convert `lintegral` back to `integral`
  have hint_inv : Integrable (fun a : Fin M → ℝ => (∑ l : Fin M, a l * u l)⁻¹) Q := by
    refine hpos_int.2.congr (ae_of_all _ fun a => ?_)
    dsimp only
    rw [rpow_neg_one, Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  refine ⟨hint_inv, ?_⟩
  have h1_nn : 0 ≤ 1 / ((3 / 4 - δ) * m) := div_nonneg zero_le_one (mul_nonneg (by linarith) hm0.le)
  have h2_nn : 0 ≤ exp (-(3 / 4 - δ) * m) / (m / 2 - 1) :=
    div_nonneg (exp_pos _).le (by linarith)
  have htoReal : ∫ a, (∑ l : Fin M, a l * u l)⁻¹ ∂Q ≤
      1 / ((3 / 4 - δ) * m) + exp (-(3 / 4 - δ) * m) / (m / 2 - 1) + δ := by
    rw [integral_eq_lintegral_of_nonneg_ae (hS_nn.mono fun _ h => inv_nonneg.2 h)
      hint_inv.aestronglyMeasurable, hton]
    refine ENNReal.toReal_le_of_le_ofReal (by linarith) ?_
    refine hlin_le.trans ?_
    rw [← ENNReal.ofReal_add h1_nn h2_nn, ← ENNReal.ofReal_add (add_nonneg h1_nn h2_nn) hδ0.le]
  calc m * ∫ a, (∑ l : Fin M, a l * u l)⁻¹ ∂Q
      ≤ m * (1 / ((3 / 4 - δ) * m) + exp (-(3 / 4 - δ) * m) / (m / 2 - 1) + δ) :=
        mul_le_mul_of_nonneg_left htoReal hm0.le
    _ = 4 / (3 - 4 * δ) + m * exp (-(3 / 4 - δ) * m) / (m / 2 - 1) + m * δ := by
        have h34 : 3 - 4 * δ ≠ 0 := by linarith
        have hm2 : m / 2 - 1 ≠ 0 := by linarith
        field_simp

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
  -- For any `ε > 0`, we show `m * ∫ x, x ∂ν ≤ 4/3 + m * exp (-3m/4) / (m/2 - 1) + ε`.
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- By continuity at `(m, 0)`, choose `m' ∈ (2, m)` and `δ ∈ (0, 1/4)` close to `(m, 0)`.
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
  have hnhds : ∀ᶠ p : ℝ × ℝ in 𝓝 (m, (0 : ℝ)), Φ p.1 p.2 < Φ m 0 + ε / 2 :=
    hΦ_cont.eventually (gt_mem_nhds (by linarith))
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨r, hr0, hr⟩ := hnhds
  -- Choose `δ` and `m' < m` within `r / 2` of `(m, 0)` with `m' > 2`, `0 < δ < 1/4`
  set δ := min (r / 4) (1 / 8) with hδ_def
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  set η := min (r / 4) (min ((m - 2) / 2) (m / 4)) with hη_def
  have hη0 : 0 < η := lt_min (by positivity) (lt_min (by linarith) (by positivity))
  set m' := m - η with hm'_def
  have hm'_lt : m' < m := by linarith
  have hm'_gt2 : 2 < m' := by
    have : η ≤ (m - 2) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hm'_pos : 0 < m' := by linarith
  have hΦ_close : Φ m' δ < Φ m 0 + ε / 2 := by
    refine hr (y := (m', δ)) ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hδ0,
      show m' - m = -η by linarith, abs_neg, abs_of_pos hη0]
    exact max_lt ((min_le_left _ _).trans_lt (by linarith))
      ((min_le_left _ _).trans_lt (by linarith))
  -- Along `M(N) = ⌊N(1 + α)⌋` (for `N` large), `M(N) ≥ 1`, so `u (M N - 1) : Fin (M N) → [0, 1]`.
  let M (N : ℕ) : ℕ := ⌊(N : ℝ) * (1 + α)⌋₊
  have hM_tendsto : Tendsto M atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b => ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b : ℝ) / (1 + α))
    refine ⟨N₀, fun N hN => Nat.le_floor ?_⟩
    have h1 : (b : ℝ) < (N : ℝ) * (1 + α) :=
      (div_lt_iff₀ (by positivity)).1 (hN₀.trans_le (Nat.cast_le.2 hN))
    exact h1.le
  -- `((M N : ℝ) / N) → 1 + α`, and the empirical mean of `u (M N - 1)` tends to `α / (1 + α)`.
  have hM_div : Tendsto (fun N : ℕ => (M N : ℝ) / (N : ℝ)) atTop (𝓝 (1 + α)) :=
    tendsto_natCast_floor_mul_div (by positivity)
  have hsub1 : Tendsto (fun N : ℕ => M N - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp hM_tendsto
  have hmean_N : Tendsto (fun N : ℕ =>
      ((M N - 1 + 1 : ℕ) : ℝ)⁻¹ * ∑ l : Fin (M N - 1 + 1), u (M N - 1) l)
      atTop (𝓝 (α / (1 + α))) := humean.comp hsub1
  have hΔ_N : Tendsto (fun N : ℕ =>
      transportCost (fun x y : ℝ => edist x y ^ 2) μ (empiricalMeasure (u (M N - 1))))
      atTop (𝓝 0) := by
    have h := huΔ.comp hsub1
    exact h.congr fun N => transportCost_edist_sq_comm _ _
  -- Hence `(∑ l, u (M N - 1) l) / (β * N) → (1 + α) * (α / (1 + α)) / β = m > m'`.
  have hratio_lim : Tendsto (fun N : ℕ =>
      (∑ l : Fin (M N - 1 + 1), u (M N - 1) l) / (β * (N : ℝ))) atTop (𝓝 m) := by
    have hprod := (hM_div.mul hmean_N).div_const β
    have hlim_val : (1 + α) * (α / (1 + α)) / β = m := by
      rw [mul_div_cancel₀ _ (by positivity : (1 + α) ≠ 0), hm_def]
    rw [hlim_val] at hprod
    refine hprod.congr' ?_
    filter_upwards [hM_tendsto.eventually (eventually_ge_atTop 1), eventually_ge_atTop 1]
      with N hM1 hN1
    have hMeq : ((M N - 1 + 1 : ℕ) : ℝ) = (M N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM1
    have hM0 : (M N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [hMeq]; field_simp
  -- For large `N`, `Δ(ν, law_N) → 0` by `IsRowRatioLimitLaw`.
  let law (N : ℕ) : Measure ℝ :=
    (Measure.pi fun _ : Fin (M N - 1 + 1) => weightLaw[β * (N : ℝ)]).map
      fun a => (∑ l : Fin (M N - 1 + 1), a l * u (M N - 1) l)⁻¹
  have hlaw_Δ : Tendsto (fun N : ℕ =>
      transportCost (fun x y : ℝ => edist x y ^ 2) ν (law N)) atTop (𝓝 0) := by
    let rhs (N : ℕ) : ℝ≥0∞ :=
      ENNReal.ofReal (K₁ * (1 / (N : ℝ) + |((M N - 1 + 1 : ℕ) : ℝ) / N - (1 + α)|) +
        L₁ * β ^ 2 * (∫ x, x ∂μ - ((M N - 1 + 1 : ℕ) : ℝ)⁻¹ *
          ∑ l : Fin (M N - 1 + 1), u (M N - 1) l) ^ 2) +
      ENNReal.ofReal (L₂ * β ^ 3) *
        transportCost (fun x y : ℝ => edist x y ^ 2) μ (empiricalMeasure (u (M N - 1)))
    have hrhs_lim : Tendsto rhs atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have h2 : Tendsto (fun N : ℕ => |((M N - 1 + 1 : ℕ) : ℝ) / N - (1 + α)|) atTop (𝓝 0) := by
        have hM_eq : (fun N : ℕ => ((M N - 1 + 1 : ℕ) : ℝ) / (N : ℝ)) =ᶠ[atTop]
            fun N : ℕ => (M N : ℝ) / (N : ℝ) := by
          filter_upwards [hM_tendsto.eventually (eventually_ge_atTop 1)] with N hM1
          rw [Nat.sub_add_cancel hM1]
        have h := ((hM_div.congr' hM_eq.symm).sub_const (1 + α)).abs
        simpa using h
      have h3 : Tendsto (fun N : ℕ =>
          (∫ x, x ∂μ - ((M N - 1 + 1 : ℕ) : ℝ)⁻¹ *
            ∑ l : Fin (M N - 1 + 1), u (M N - 1) l) ^ 2) atTop (𝓝 0) := by
        have h := ((tendsto_const_nhds (x := α / (1 + α))).sub hmean_N).pow 2
        simpa [hμ_mean] using h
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
      have := (div_lt_iff₀ hβ0).1 (hN₁.trans_le h1)
      linarith
    have hNM : N ≤ M N - 1 + 1 := by
      rw [hMeq]; exact Nat.le_floor (by nlinarith)
    have hMκ : ((M N - 1 + 1 : ℕ) : ℝ) ≤ κ * (N : ℝ) := by
      rw [hMeq]
      exact (Nat.floor_le (by positivity)).trans (by nlinarith)
    exact hA hβN hNM hMκ (fun l => (hu01 (M N - 1) l).1) (fun l => (hu01 (M N - 1) l).2)
      hmean_gt.le
  -- Pick a single large `N` where:
  -- (i) `m * |∫ x dν - ∫ x d(law N)| ≤ ε / 2` (via `ofReal_sq_integral_sub_le_transportCost`),
  -- (ii) `m' * (β * N) ≤ ∑ u`, `1 ≤ β * N`, `exp (-βN/2) ≤ δ`, `exp (-(m'/2-1)βN/2)/(m'/2-1) ≤ δ`.
  have hγ_top : Tendsto (fun N : ℕ => β * (N : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hβ0 tendsto_natCast_atTop_atTop
  have hexp_lim : Tendsto (fun N : ℕ => exp (-(β * (N : ℝ)) / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => -(β * (N : ℝ)) / 2) atTop atBot := by
      have := tendsto_neg_atTop_atBot.comp (Tendsto.atTop_div_const two_pos hγ_top)
      exact this.congr fun N => by dsimp only [Function.comp_apply]; ring
    exact tendsto_exp_atBot.comp h1
  have htail_lim : Tendsto (fun N : ℕ =>
      exp (-(m' / 2 - 1) * (β * (N : ℝ) / 2)) / (m' / 2 - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => -(m' / 2 - 1) * (β * (N : ℝ) / 2)) atTop atBot := by
      have hpos : 0 < m' / 2 - 1 := by linarith
      have := tendsto_neg_atTop_atBot.comp
        ((Tendsto.atTop_div_const two_pos hγ_top).const_mul_atTop hpos)
      exact this.congr fun N => by dsimp only [Function.comp_apply]; ring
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
  have hm'_le : m' * (β * (N : ℝ)) ≤ ∑ l : Fin (M N - 1 + 1), u (M N - 1) l :=
    (le_div_iff₀ hβN0).1 hratio.le
  have hQ_prob : IsProbabilityMeasure weightLaw[β * (N : ℝ)] :=
    isProbabilityMeasure_map_exp_neg_mul (β * (N : ℝ))
  have hfm : Measurable (fun a : Fin (M N - 1 + 1) → ℝ =>
      (∑ l : Fin (M N - 1 + 1), a l * u (M N - 1) l)⁻¹) := by fun_prop
  have hlaw_prob : IsProbabilityMeasure (law N) := ⟨by
    dsimp only [law]
    rw [Measure.map_apply hfm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨hint_N, hmom_N⟩ := integral_inv_sum_mul_weightLaw_le hγ1
    (fun l => (hu01 (M N - 1) l).1) (fun l => (hu01 (M N - 1) l).2)
    hm'_gt2 hm'_le hδ0 hδ1 hexp_δ.le htail_δ.le
  have hint_law : Integrable (fun x : ℝ => x) (law N) := by
    dsimp only [law]
    exact (integrable_map_measure aestronglyMeasurable_id hfm.aemeasurable).2 hint_N
  have hlaw_eq : ∫ x, x ∂(law N) =
      ∫ a, (∑ l : Fin (M N - 1 + 1), a l * u (M N - 1) l)⁻¹
        ∂(Measure.pi fun _ : Fin (M N - 1 + 1) => weightLaw[β * (N : ℝ)]) := by
    dsimp only [law]
    exact integral_map hfm.aemeasurable aestronglyMeasurable_id
  -- By (7.61) for `id` (1-Lipschitz), `(∫ x dν - ∫ x d(law N))² ≤ Δ(ν, law N) < (ε / (2 m))²`
  have hdiff_sq : (∫ x, x ∂ν - ∫ x, x ∂(law N)) ^ 2 ≤ (ε / (2 * m)) ^ 2 := by
    have h1 := ofReal_sq_integral_sub_le_transportCost (μ := ν) (ν := law N)
      LipschitzWith.id hν_int hint_law
    simp only [ENNReal.coe_one, one_pow, one_mul] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 (h1.trans hΔ_lt)
  have hdiff : ∫ x, x ∂ν - ∫ x, x ∂(law N) ≤ ε / (2 * m) := by
    have h1 : |∫ x, x ∂ν - ∫ x, x ∂(law N)| ≤ ε / (2 * m) := by
      have hsq : |∫ x, x ∂ν - ∫ x, x ∂(law N)| ^ 2 ≤ (ε / (2 * m)) ^ 2 := by
        rwa [sq_abs]
      nlinarith [abs_nonneg (∫ x, x ∂ν - ∫ x, x ∂(law N)),
        show (0 : ℝ) ≤ ε / (2 * m) by positivity]
    exact (le_abs_self _).trans h1
  have hmul_diff : m * ∫ x, x ∂ν ≤ m * ∫ x, x ∂(law N) + ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hdiff hm0.le
    have h2 : m * (ε / (2 * m)) = ε / 2 := by field_simp
    linarith
  have hmul_law : m * ∫ x, x ∂(law N) ≤ Φ m' δ := by
    rw [hlaw_eq]
    calc m * ∫ a, (∑ l : Fin (M N - 1 + 1), a l * u (M N - 1) l)⁻¹
            ∂(Measure.pi fun _ : Fin (M N - 1 + 1) => weightLaw[β * (N : ℝ)])
        = (m / m') * (m' * ∫ a, (∑ l : Fin (M N - 1 + 1), a l * u (M N - 1) l)⁻¹
            ∂(Measure.pi fun _ : Fin (M N - 1 + 1) => weightLaw[β * (N : ℝ)])) := by
          field_simp
      _ ≤ Φ m' δ := mul_le_mul_of_nonneg_left hmom_N (by positivity)
  linarith [hΦ_val]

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

end TelescopingAndCorrectedFormula

end SpinGlasses
