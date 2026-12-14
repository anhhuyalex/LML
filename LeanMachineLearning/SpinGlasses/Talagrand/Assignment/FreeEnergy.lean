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
import LeanMachineLearning.ForMathlib.Analysis.Cesaro
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CoordinateAverageBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.JensenLog

/-!
# Free energy of the assignment problem (Talagrand, Theorem 7.1.4 / Section 7.6)

We formalize milestone M10 of the Chapter 7 plan (gate G5; notes Section 1):

1. **Annealed upper bound (`eventually_freeEnergy_le_annealed_add`):**
   For every `α > 0` and `β > 0`, with `M(N) = ⌊N(1 + α)⌋` and `a(i, j) = exp (-β N c(i, j))`,
   `(1 / N) E log Z_{N, M(N)} ≤ A(α, β) + ε` eventually, for every `ε > 0`, where
   `A(α, β) = (1 + α) log (1 + α) - α log α - 1 - log β`. The proof is Jensen's inequality
   (`integral_log_embeddingSum_le`, through the exact mean `integral_embeddingSum_pi`) and an
   elementary bound on `log (M.descFactorial N)`.
2. **Refutation of the printed formula (7.13)**
   (`add_two_sub_mul_integral_le_neg_mul_integral_log_sub_integral_log`,
   `not_tendsto_freeEnergy_of_moment_le`): for every `α > 0`, `β > 0`, any probability measure `μ`
   on `(0, ∞)` with mean `p = α / (1 + α)` and any probability measure `ν` on `(0, ∞)`,
   `-(1 + α) ∫ log x dμ - ∫ log x dν ≥ A(α, β) + 2 - m * E_ν[x]` with `m = α / β`.
   For `β ≤ α / 4` (`m ≥ 4`), if `m * E_ν[x] ≤ 4/3 + m e^{-3m/4}/(m/2 - 1)` (notes
   Proposition 1), the printed right-hand side of (7.13) exceeds `A(α, β) + 1/8`, hence it is
   not the limit of `(1 / N) E log Z_{N, M(N)}` (notes Corollary 2).
3. **Exact row- and column-removal identities** (`integral_log_embeddingSum_sub_erase_row`,
   `integral_log_embeddingSum_sub_erase_col`): `E log Z(S, T) - E log Z(S - i, T)` is
   `-E log` of the row ratio and similarly for a column. The telescoping step
   `A_R - A_{R-1} = -E log w - ∑ E log u + D_R` of notes (1.1) combines them with the weight-scale
   shift `D_R` (which the book drops); it enters item 4 as the hypothesis `htel`.
4. **Corrected conditional free-energy formula (`tendsto_freeEnergy_of_cavity_limits`):**
   Under the explicit hypotheses (H1) (convergence of the row and column log-cavity expectations)
   and (H2) (convergence of the weight-scale shift `D_R → -e`),
   `(1 / N) E log Z_{N, M(N)} → -(1 + α) ∫ log x dμ - ∫ log x dν - e` (notes Proposition 3).
   The proof splits into the telescoping sum (`Finset.eq_sum_Icc_sub_of_eq_zero`), Cesàro averages
   (`Filter.Tendsto.inv_mul_sum_Icc_one`) and the uniformly small column blocks
   (`Filter.tendsto_inv_mul_sum_Icc_sum_range_of_abs_le`).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Theorem 7.1.4 and
  Section 7.6 (erratum: notes Section 1, finding F1).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped EmbeddingSum ENNReal

namespace SpinGlasses

local notation "weightLaw[" γ "]" =>
  Measure.map (fun x : ℝ => exp (-(γ * x))) (volume.restrict (Icc (0 : ℝ) 1))

local notation "weightMatrixLaw[" ι ", " κ ", " γ "]" =>
  (Measure.pi fun _ : ι => Measure.pi fun _ : κ => weightLaw[γ])

local notation "colRatio[" a "](" S ", " T ", " j ")" =>
  (Z[a](S, Finset.erase T j) / Z[a](S, T))

local notation "rowRatio[" a "](" S ", " T ", " i ")" =>
  (Z[a](Finset.erase S i, T) / Z[a](S, T))

/-! ### Section 1: Annealed upper bound -/

section AnnealedBound

/-- **Exact expectation of the rectangular permanent under i.i.d. weights:**
`E Z[a](S, T) = (|T|.descFactorial |S|) * (∫ x, x ∂ρ) ^ |S|`. -/
theorem integral_embeddingSum_pi {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun x : ℝ => x) ρ)
    (S : Finset ι) (T : Finset κ) :
    ∫ a : ι → κ → ℝ, Z[a](S, T)
      ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) =
    (T.card.descFactorial S.card : ℝ) * (∫ x, x ∂ρ) ^ S.card := by
  classical
  set Q := Measure.pi fun _ : κ => ρ
  set P := Measure.pi fun _ : ι => Q
  have hterm : ∀ σ : S ↪ T,
      Integrable (fun a : ι → κ → ℝ => ∏ i : S, a i.1 (σ i).1) P ∧
      ∫ a : ι → κ → ℝ, (∏ i : S, a i.1 (σ i).1) ∂P = (∫ x, x ∂ρ) ^ S.card := by
    intro σ
    let g : S → (κ → ℝ) → ℝ := fun i r => r (σ i).1
    have hg_int : ∀ i : S, Integrable (g i) Q := fun i => by
      have hmp := measurePreserving_eval (fun _ : κ => ρ) (σ i).1
      exact hmp.integrable_comp_of_integrable hρ
    have hg_eq : ∀ i : S, ∫ r, g i r ∂Q = ∫ x, x ∂ρ := fun i => by
      have hmp := measurePreserving_eval (fun _ : κ => ρ) (σ i).1
      have h := integral_map (μ := Q) hmp.measurable.aemeasurable (f := fun x : ℝ => x)
        measurable_id.aestronglyMeasurable
      rw [hmp.map_eq] at h
      exact h.symm
    let f : ι → (κ → ℝ) → ℝ := fun i r => if h : i ∈ S then r (σ ⟨i, h⟩).1 else 1
    have hprod_eq : ∀ a : ι → κ → ℝ, ∏ i : S, a i.1 (σ i).1 = ∏ i : ι, f i (a i) := fun a => by
      symm
      calc ∏ i : ι, f i (a i) = ∏ i ∈ S, f i (a i) :=
            (Finset.prod_subset (Finset.subset_univ S) fun i _ hi => by simp [f, hi]).symm
        _ = ∏ i : S, f i.1 (a i.1) := (Finset.prod_coe_sort S (fun i => f i (a i))).symm
        _ = ∏ i : S, a i.1 (σ i).1 := Finset.prod_congr rfl fun i _ => by simp [f, i.2]
    have hf_int : ∀ i : ι, Integrable (f i) Q := fun i => by
      by_cases hi : i ∈ S
      · simp only [f, dite_eq_left hi]; exact hg_int ⟨i, hi⟩
      · simp only [f, dite_eq_right hi]; exact integrable_const (1 : ℝ)
    simp_rw [hprod_eq]
    refine ⟨Integrable.fintype_prod (μ := fun _ : ι => Q) hf_int, ?_⟩
    rw [integral_fintype_prod_eq_prod (μ := fun _ : ι => Q) f]
    calc ∏ i : ι, ∫ r, f i r ∂Q = ∏ i ∈ S, ∫ r, f i r ∂Q :=
          (Finset.prod_subset (Finset.subset_univ S) fun i _ hi => by simp [f, hi]).symm
      _ = ∏ i : S, ∫ r, f i.1 r ∂Q := (Finset.prod_coe_sort S _).symm
      _ = ∏ _i : S, ∫ x, x ∂ρ := Finset.prod_congr rfl fun i _ => by
            simp only [f, dite_eq_left i.2]; exact hg_eq i
      _ = (∫ x, x ∂ρ) ^ S.card := by simp [Finset.prod_const]
  change ∫ a : ι → κ → ℝ, (∑ σ : S ↪ T, ∏ i : S, a i.1 (σ i).1) ∂P = _
  rw [integral_finsetSum _ fun σ _ => (hterm σ).1]
  simp_rw [(hterm _).2, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
    Fintype.card_coe, nsmul_eq_mul]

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
    let P := Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ
    ∫ a : ι → κ → ℝ, log (Z[a](S, T)) ∂P ≤
      log (T.card.descFactorial S.card : ℝ) + (S.card : ℝ) * log (∫ x, x ∂ρ) := by
  intro P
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
`A(α, β) = (1 + α) log (1 + α) - α log α - 1 - log β`! -/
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
    let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
    let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * ∫ a : Fin N → Fin (M N) → ℝ, log (Z[a](Finset.univ, Finset.univ)) ∂(P N) ≤
        ((1 + α) * log (1 + α) - α * log α - 1 - log β) + ε := by
  intro M P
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
    let A := (1 + α) * log (1 + α) - α * log α - 1 - log β
    A + 2 - (α / β) * (∫ x, x ∂ν) ≤
      -(1 + α) * (∫ x, log x ∂μ) - ∫ x, log x ∂ν := by
  intro A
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
    let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
    let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
    ¬ Tendsto (fun N : ℕ =>
        (N : ℝ)⁻¹ * ∫ a : Fin N → Fin (M N) → ℝ, log (Z[a](Finset.univ, Finset.univ)) ∂(P N))
      atTop (𝓝 (-(1 + α) * (∫ x, log x ∂μ) - ∫ x, log x ∂ν)) := by
  intro M P hlim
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

end RefutationOfPrintedFormula

/-! ### Section 3: Exact telescoping identity and conditional corrected formula (notes Prop 3) -/

section TelescopingAndCorrectedFormula

/-- **Exact single-step telescoping identity for the assignment free energy** (notes Section 1.4):
For any `R ≥ 1` and `m_prev ≤ m_curr` with `R ≤ m_curr` and `R - 1 ≤ m_prev`, writing
`G(n, m, γ) = ∫ a, log Z[a](Finset.univ, Finset.univ) ∂weightMatrixLaw[Fin n, Fin m, γ]`,
the difference `G(R, m_curr, γ_curr) - G(R - 1, m_prev, γ_prev)` splits into:
1. the row-removal term `-∫ log w_{R, m_curr}(last) ∂P(R, m_curr, γ_curr)`;
2. the column-removal telescoping sum from `m_curr` down to `m_prev` at fixed scale `γ_curr`;
3. the weight-scale-shift term `D = G(R - 1, m_prev, γ_curr) - G(R - 1, m_prev, γ_prev)`
   (which the book drops!).

We state the row-removal identity `G(R, m, γ) - G(R - 1, m, γ) = -E log w_{R, m}(last)` and the
column-removal identity `G(n, m + 1, γ) - G(n, m, γ) = -E log u_{n, m + 1}(last)` cleanly. -/
theorem integral_log_embeddingSum_sub_erase_row
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {c : ℝ} (hc : 0 < c) (hρ_lo : ∀ᵐ x ∂ρ, c ≤ x) (hρ_hi : ∀ᵐ x ∂ρ, x ≤ 1)
    {S : Finset ι} {T : Finset κ} {i : ι} (hST : S.card ≤ T.card) :
    let P := Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ
    (∫ a : ι → κ → ℝ, log (Z[a](S, T)) ∂P) -
        (∫ a : ι → κ → ℝ, log (Z[a](S.erase i, T)) ∂P) =
      -∫ a : ι → κ → ℝ, log (rowRatio[a](S, T, i)) ∂P := by
  intro P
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
    let P := Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ
    (∫ a : ι → κ → ℝ, log (Z[a](S, T)) ∂P) -
        (∫ a : ι → κ → ℝ, log (Z[a](S, T.erase j)) ∂P) =
      -∫ a : ι → κ → ℝ, log (colRatio[a](S, T, j)) ∂P := by
  intro P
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
    (htel : ∀ R ≥ 1,
      let M (n : ℕ) := ⌊(n : ℝ) * (1 + α)⌋₊
      A R - A (R - 1) = w_step R + (∑ j ∈ Finset.range (M R - M (R - 1)), u_step R j) + D R)
    (hH1a : Tendsto w_step atTop (𝓝 (-Iν)))
    (hH1b : ∀ ε > 0, ∀ᶠ R in atTop,
      let M (n : ℕ) := ⌊(n : ℝ) * (1 + α)⌋₊
      ∀ j < M R - M (R - 1), |u_step R j - (-Iμ)| ≤ ε)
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

end TelescopingAndCorrectedFormula

end SpinGlasses
