/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.CavityOperators
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.EmpiricalConcentration
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LintegralAverage
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpirical
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpiricalTransfer
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
import LeanMachineLearning.ForMathlib.Topology.SubseqTendsto
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.CavityRatioMonotonicity

/-!
# Fixed point and convergence of cavity laws (Talagrand, Section 7.6 and Theorem 7.1.2)

We formalize the main result of Chapter 7, Theorem 7.1.2, of Talagrand's *Mean Field Models for
Spin Glasses* (Volume I), together with the steps of Propositions 7.6.4 and 7.6.6 that its proof
uses:

1. **Step of Proposition 7.6.4 (`tendsto_transportCost_nuPrime_rowRatioLimitLaw_subseq`):** along a
   subsequence with `Δ(μ'_N, μ) → 0`, and given Theorem 7.5.1, `Δ(ν'_N, A(μ)) → 0`, via
   coupling (without Jensen's inequality for random measures). The printed (7.85), with
   `A(μ'_N)` in place of `A(μ)`, is proved in `OperatorConvergence.lean`.
2. **Step of Proposition 7.6.6 (`tendsto_transportCost_muPrime_columnRatioLimitLaw_subseq`):**
   the same for `Δ(μ'_N, B(ν)) → 0`; the printed (7.89) is proved in
   `OperatorConvergence.lean`.
3. **Theorem 7.1.2 (`existsUnique_assignment_fixedPoint_and_tendsto`):**
   For every `α > 0`, there exists `β₀ > 0` such that for every `β ∈ (0, β₀]`, there is a pair
   `(μ, ν)` of probability measures with `μ([0, 1]) = 1`, `∫ x dμ = α / (1 + α)`,
   `ν([0, ∞)) = 1`, `ν = A(μ)` and `μ = B(ν)` (characterized by the sampling-operator limits
   (7.82) and (7.87), gate G4), and every solution of these equations (7.11) is equal to `(μ, ν)`.
   Moreover `ν` has a finite second moment, and:
   * `Δ(μ'_N, μ) → 0` and `Δ(ν'_N, ν) → 0`,
   * `Δ(L(u_{N, M_N}(j)), μ) → 0` and `Δ(L(w_{N, M_N}(i)), ν) → 0` (7.12, in `Δ`, stronger than
     weak convergence).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.6,
  Propositions 7.6.4 and 7.6.6, and Theorem 7.1.2.
-/

@[expose] public section

open TauCeti.Probability

open TauCeti

open Finset MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped EmbeddingSum ENNReal SpinGlasses.Assignment

namespace SpinGlasses

/-! ### Section 2: Propositions 7.6.4 and 7.6.6 and Theorem 7.1.2 -/

section MainTheorem

/-- The mean `α / (1 + α)` of the limit law `μ` is above the threshold `α₀ / 4` of
Proposition 7.6.2, with `α₀ = min α 1`. -/
theorem min_one_div_four_lt_div_one_add {α : ℝ} (hα : 0 < α) : min α 1 / 4 < α / (1 + α) := by
  rw [div_lt_div_iff₀ four_pos (by positivity)]
  rcases le_total α 1 with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

/-! ### The laws of one column ratio and of one row ratio -/

/-- A quantity that is eventually at most `C / N` tends to `0`. -/
private lemma tendsto_zero_of_eventually_le_ofReal_div {f : ℕ → ℝ≥0∞} {C : ℝ}
    (h : ∀ᶠ N : ℕ in atTop, f N ≤ ENNReal.ofReal (C / N)) : Tendsto f atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => zero_le) h
  simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

section SingleRatio

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {γ s : ℝ}

/-- **The law of one column ratio and the law `μ'`**, for all sizes. The column ratio `u(j₀)` is
`(1 + ∑ₖ a(k, j₀) w(k))⁻¹`, where the row ratios `w(k)` are those of the matrix without the column
`j₀`. Lemma 7.5.3 compares it with the same expression for the full matrix, and (7.48) bounds
the mean square of the change of `w(k)`. -/
theorem transportCost_map_colRatio_muPrime_le [Nonempty ι] (hγ : 1 ≤ γ)
    (hs : s + 2 ≤ (Fintype.card κ - Fintype.card ι : ℕ)) (hγs : 24 * γ ≤ s) (j₀ : κ) :
    transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        (weightMatrixLaw[ι, κ, γ].map fun a => colRatio[a](Finset.univ, Finset.univ, j₀))
        muPrime[ι, κ, γ] ≤
      ENNReal.ofReal (((Fintype.card ι : ℝ) / (2 * γ) + ((Fintype.card ι : ℝ) / γ) ^ 2) *
        ((6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / s)) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hgap : 0 < Fintype.card κ - Fintype.card ι := Nat.cast_pos.1 (by linarith : (0 : ℝ) < _)
  have hcard : #((Finset.univ : Finset κ).erase j₀) = Fintype.card κ - 1 := by
    rw [card_erase_of_mem (Finset.mem_univ j₀), card_univ]
  have hST : #(Finset.univ : Finset ι) ≤ #((Finset.univ : Finset κ).erase j₀) := by
    rw [hcard, card_univ]; omega
  have hlaw := map_cavityU_insert_eq_map_inv_one_add (ι := ι) (ρ := weightLaw[γ])
    ((ae_map_exp_neg_mul hγ0.le).mono fun _ ht => ht.1) (notMem_erase j₀ Finset.univ) hST
  rw [insert_erase (Finset.mem_univ j₀)] at hlaw
  rw [hlaw]
  refine (transportCost_map_prod_le (measurable_edist.pow_const 2)
    (by fun_prop) (by fun_prop)).trans ?_
  refine (lintegral_mono_ae ((ae_forall_forall_pos_weightMatrixLaw hγ0.le).mono fun a ha =>
    lintegral_edist_sq_inv_one_add_uniformCost_le hγ0 (rowRatio_nonneg ha _ _)
      (rowRatio_nonneg ha _ _))).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
  gcongr
  refine lintegral_inv_card_mul_sum_le (fun k => Measurable.aemeasurable (by fun_prop)) fun k => ?_
  have hint := integrable_sq_sub_rowRatio_uniformCost hγ0.le (Finset.mem_univ k) (Finset.mem_univ k)
    (hST.trans (Finset.card_le_card (erase_subset j₀ _))) hST
  refine (lintegral_congr fun _ => congrArg (· ^ 2) (edist_comm _ _)).trans_le ?_
  rw [lintegral_edist_sq_eq_ofReal_integral hint]
  refine ENNReal.ofReal_le_ofReal (integral_sq_sub_cavityW_erase_le_uniformCost hγ
    (Finset.mem_univ k) (Finset.mem_univ j₀) (hs.trans_eq ?_) hγs)
  have := Fintype.card_pos (α := ι)
  rw [hcard, card_erase_of_mem (Finset.mem_univ k), card_univ]
  congr 1; omega

/-- **The law of one row ratio and the law `ν'`**, for all sizes. The row ratio `w(i₀)` is
`(∑ⱼ a(i₀, j) u(j))⁻¹`, where the column ratios `u(j)` are those of the matrix without the row
`i₀`. Adding the row decreases every `u(j)`, and `∑ⱼ u(j)` by exactly `1`, so Proposition 7.4.5
applies for almost every matrix. -/
theorem transportCost_map_rowRatio_nuPrime_le (hγ : 1 ≤ γ)
    (hs : s + 2 ≤ (Fintype.card κ - Fintype.card ι : ℕ)) (hγs : 24 * γ ≤ s) (i₀ : ι) :
    transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        (weightMatrixLaw[ι, κ, γ].map fun a => rowRatio[a](Finset.univ, Finset.univ, i₀))
        nuPrime[ι, κ, γ] ≤
      ENNReal.ofReal ((6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / s) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hgap : 0 < Fintype.card κ - Fintype.card ι := Nat.cast_pos.1 (by linarith : (0 : ℝ) < _)
  have hAT : #(Finset.univ : Finset ι) ≤ #(Finset.univ : Finset κ) := by
    rw [card_univ, card_univ]; omega
  have hle := Finset.card_le_card (erase_subset i₀ (Finset.univ : Finset ι))
  have hlaw := map_cavityW_insert_eq_map_inv_sum (κ := κ) (ρ := weightLaw[γ])
    ((ae_map_exp_neg_mul hγ0.le).mono fun _ ht => ht.1) (notMem_erase i₀ Finset.univ)
    (hle.trans hAT)
  rw [insert_erase (Finset.mem_univ i₀)] at hlaw
  rw [hlaw]
  refine (transportCost_map_prod_le (measurable_edist.pow_const 2)
    (by fun_prop) (by fun_prop)).trans ?_
  refine (lintegral_mono_ae ((ae_forall_forall_exp_neg_le_weightMatrixLaw hγ0.le).mono fun a ha =>
    ?_)).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  have hs' : s + 2 ≤ (#(Finset.univ : Finset κ) - #(Finset.univ : Finset ι) : ℕ) := by
    simpa only [card_univ] using hs
  refine (lintegral_congr fun _ => congrArg (· ^ 2) (edist_comm _ _)).trans_le ?_
  rw [lintegral_edist_sq_eq_ofReal_integral (integrable_sq_inv_sum_colRatio_sub_uniformCost hγ0.le
    (by linarith : 0 < s) hAT (hle.trans hAT) (by linarith)
    (by linarith [(Nat.cast_le (α := ℝ)).2 (Nat.sub_le_sub_left hle #(Finset.univ : Finset κ))])
    ha)]
  exact ENNReal.ofReal_le_ofReal (integral_sq_inv_sum_colRatio_sub_erase_row_le_uniformCost hγ
    (Finset.mem_univ i₀) hAT hs' hγs ha)

end SingleRatio

/-- **Coupling the law of a single column ratio `u_{N, M}(j)` to `μ'_N`** (for the last step of
Theorem 7.1.2, avoiding Jensen's inequality for random measures).
For `0 < β ≤ α / 80`, `β N ≥ 1`, `M = ⌊N(1 + α)⌋`, and `j : Fin M`,
`Δ(L(u_{N, M}(j)), μ'_N) → 0` as `N → ∞`.
Proof: `u_{N, M}(j) = (1 + ∑_k a(k, j) w_{N, M-1}(k))⁻¹`, while `μ'_N` is the law of
`(1 + ∑_k c(k) w_{N, M}(k))⁻¹` with `c` independent of `a`. Couple `c` with column `j` of `a`,
apply Lemma 7.5.3 (`lintegral_edist_sq_inv_one_add_uniformCost_le`), and bound
`E (w_{N, M}(k) - w_{N, M-1}(k))² ≤ K / N` by Theorem 7.4.7 (7.48). -/
theorem tendsto_transportCost_law_u_muPrime {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ80 : β ≤ α / 80) :
    let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
    ∀ (j : ∀ N, 0 < M N → Fin (M N)),
      Tendsto (fun N =>
        if hM : 0 < M N then
          transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
            (weightMatrixLaw[Fin N, Fin (M N), β * N].map fun a =>
              colRatio[a](Finset.univ, Finset.univ, j N hM)) muPrime[Fin N, Fin (M N), β * N]
        else 0) atTop (𝓝 0) := by
  intro M j
  let C : ℝ := (1 / (2 * β) + 1 / β ^ 2) *
    ((6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / (α / 2))
  refine tendsto_zero_of_eventually_le_ofReal_div (C := C) ?_
  filter_upwards [eventually_natFloor_mul_one_add_sizes hα hβ0] with N ⟨hγ, hN2, hMN, _, hgap, _⟩
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hM : 0 < M N := (Nat.succ_pos _).trans_le hMN
  rw [dite_eq_left hM]
  refine (transportCost_map_colRatio_muPrime_le (s := α * N / 2) hγ ?_ (by nlinarith)
    (j N hM)).trans_eq ?_
  · rw [Fintype.card_fin, Fintype.card_fin]; linarith
  · rw [Fintype.card_fin]; congr 1; simp only [C]; field_simp

/-- **Coupling the law of a single row ratio `w_{N, M}(i)` to `ν'_N`** (for the last step of
Theorem 7.1.2, avoiding Jensen's inequality for random measures).
For `0 < β ≤ α / 80`, `β N ≥ 1`, `M = ⌊N(1 + α)⌋`, and `i : Fin N`,
`Δ(L(w_{N, M}(i)), ν'_N) → 0` as `N → ∞`.
Proof: `w_{N, M}(i) = (∑_l a(i, l) u_{N-1, M}(l))⁻¹`, so by `map_cavityW_insert_eq_map_inv_sum`
its law equals the law of `(∑_l r(l) u_{N-1, M}(l))⁻¹` with `r` independent of `a`. Coupling on
`(P N).prod (Qw N)` with `ν'_N = L((∑_l r(l) u_{N, M}(l))⁻¹)` and applying Proposition 7.4.5
(`integral_sq_inv_sub_inv_le_of_sum_sub_eq_one`, since `u_{N-1, M} ≥ u_{N, M}` and
`∑ (u_{N-1, M} - u_{N, M}) = 1`) gives `Δ(L(w_{N, M}(i)), ν'_N) ≤ C / (α N / 2) → 0`. -/
theorem tendsto_transportCost_law_w_nuPrime {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ80 : β ≤ α / 80) :
    let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
    ∀ (i : ∀ N, 0 < N → Fin N),
      Tendsto (fun N =>
        if hN : 0 < N then
          transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
            (weightMatrixLaw[Fin N, Fin (M N), β * N].map fun a =>
              rowRatio[a](Finset.univ, Finset.univ, i N hN)) nuPrime[Fin N, Fin (M N), β * N]
        else 0) atTop (𝓝 0) := by
  intro M i
  refine tendsto_zero_of_eventually_le_ofReal_div
    (C := (6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / (α / 2)) ?_
  filter_upwards [eventually_natFloor_mul_one_add_sizes hα hβ0] with N ⟨hγ, hN2, _, _, hgap, _⟩
  have hN : 0 < N := by omega
  rw [dite_eq_left hN]
  refine (transportCost_map_rowRatio_nuPrime_le (s := α * N / 2) hγ ?_ (by nlinarith)
    (i N hN)).trans_eq ?_
  · rw [Fintype.card_fin, Fintype.card_fin]; linarith
  · congr 1; field_simp

/-- The mean of the column ratios of a positive `N × M` matrix is `(M - N) / M`. -/
private lemma inv_mul_sum_colRatio_eq {N M : ℕ} (hMN : N ≤ M) {a : Fin N → Fin M → ℝ}
    (ha : ∀ x y, 0 < a x y) :
    (M : ℝ)⁻¹ * ∑ j, colRatio[a](Finset.univ, Finset.univ, j) = ((M - N : ℕ) : ℝ) / M := by
  rw [sum_colRatio ha (by simpa using hMN), card_univ, card_univ, Fintype.card_fin,
    Fintype.card_fin, div_eq_inv_mul]

/-- The deterministic error of (7.82) for the column ratios of the `N × ⌊N(1 + α)⌋` matrix
tends to `0` when the limit law has the mean `α / (1 + α)`. -/
private lemma tendsto_rowRatio_error {α : ℝ} (hα : 0 < α) (K C : ℝ) :
    Tendsto (fun N : ℕ => ENNReal.ofReal
      (K * (1 / (N : ℝ) + |(⌊(N : ℝ) * (1 + α)⌋₊ : ℝ) / N - (1 + α)|) +
        C * (α / (1 + α) - ((⌊(N : ℝ) * (1 + α)⌋₊ - N : ℕ) : ℝ) / ⌊(N : ℝ) * (1 + α)⌋₊) ^ 2))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 := ((tendsto_natFloor_natCast_mul_div (by positivity : 0 ≤ 1 + α)).sub_const (1 + α)).abs
  have h3 := ((tendsto_natFloor_natCast_mul_one_add_sub_div hα.le).const_sub (α / (1 + α))).pow 2
  simpa using ENNReal.tendsto_ofReal (((h1.add h2).const_mul K).add (h3.const_mul C))

/-- **Step of Talagrand, Proposition 7.6.4 (subsequence form, not the printed (7.85)):**
along any subsequence `(ψ k)` along which `μ' (ψ k) → μ` in `Δ` and
`E Δ(μ_emp (ψ k), μ' (ψ k)) → 0`, if `Aμ` satisfies (7.82) for `μ` (with
`∫ x dμ = α / (1 + α)`), then `Δ(ν' (ψ k), Aμ) → 0`. -/
theorem tendsto_transportCost_nuPrime_rowRatioLimitLaw_subseq
    {α β K₁ L₁ L₂ : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ80 : β ≤ α / 80)
    {μ Aμ : Measure ℝ}
    (hμ_mean : ∫ x, x ∂μ = α / (1 + α))
    (hAμ : IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ μ Aμ)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (h751_u : Tendsto (fun N : ℕ => let M := ⌊(N : ℝ) * (1 + α)⌋₊
      ∫⁻ a, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) colRatioEmpirical[a]
        muPrime[Fin N, Fin M, β * N] ∂weightMatrixLaw[Fin N, Fin M, β * N]) atTop (𝓝 0))
    (hμ_lim : Tendsto (fun k =>
      let M := ⌊(ψ k : ℝ) * (1 + α)⌋₊
      transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) muPrime[Fin (ψ k), Fin M, β * (ψ k : ℕ)] μ)
      atTop (𝓝 0)) :
    Tendsto (fun k =>
      let M := ⌊(ψ k : ℝ) * (1 + α)⌋₊
      transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) nuPrime[Fin (ψ k), Fin M,
          β * (ψ k : ℕ)] Aμ)
      atTop (𝓝 0) := by
  let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
  let νbar (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
    (Measure.pi fun _ : Fin (M N) => weightLaw[β * N]).map fun r =>
      (∑ j : Fin (M N), r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹
  have hsizes := hψ.tendsto_atTop.eventually (eventually_natFloor_mul_one_add_sizes hα hβ0)
  have hνp : ∀ k a, IsProbabilityMeasure (νbar (ψ k) a) := fun k a => inferInstance
  refine tendsto_transportCost_of_empirical_coupling (bar := fun k => νbar (ψ k))
    (θ := fun k => muPrime[Fin (ψ k), Fin (M (ψ k)), β * (ψ k : ℕ)])
    (G := fun _ a => ∀ x y, 0 < a x y) (C₂ := ENNReal.ofReal (L₂ * β ^ 3))
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    ((tendsto_rowRatio_error hα K₁ (L₁ * β ^ 2)).comp hψ.tendsto_atTop)
    (h751_u.comp hψ.tendsto_atTop) hμ_lim
    (hsizes.mono fun k ⟨hγ, _, _, hMle, hs, _⟩ =>
      (ae_forall_forall_pos_weightMatrixLaw (by linarith)).and
        (ae_transportCost_edist_sq_nuBar_nuPrime_le hα hβ0 hβ80 hMle hγ (by linarith)))
    (hsizes.mono fun k ⟨hγ, _, hMN, hMle, _, hmean_lb⟩ a ha_pos _ => ?_)
  have hmean_eq := inv_mul_sum_colRatio_eq ((Nat.le_add_right _ 2).trans hMN) ha_pos
  have h782 := hAμ hγ ((Nat.le_add_right _ 2).trans hMN) hMle
    (u := fun j : Fin (M (ψ k)) => colRatio[a](Finset.univ, Finset.univ, j))
    (fun j => (colRatio_mem_Icc ha_pos _ _ j).1) (fun j => (colRatio_mem_Icc ha_pos _ _ j).2)
    (hmean_eq ▸ hmean_lb)
  rwa [hmean_eq, hμ_mean] at h782

/-- **Step of Talagrand, Proposition 7.6.6 (subsequence form, not the printed (7.89)):**
along any subsequence `(ψ k)` along which `ν' (ψ k) → ν` in `Δ` and
`E Δ(ν_emp (ψ k), ν' (ψ k)) → 0`, if `Bν` satisfies (7.87) for `ν` (with finite second
moment), then `Δ(μ' (ψ k), Bν) → 0`. -/
theorem tendsto_transportCost_muPrime_columnRatioLimitLaw_subseq
    {α β : ℝ} (hβ0 : 0 < β)
    {ν Bν : Measure ℝ} (hν_mom : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν ≠ ⊤)
    (hBν : IsColumnRatioLimitLaw β ν Bν)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (h751_w : Tendsto (fun N : ℕ => let M := ⌊(N : ℝ) * (1 + α)⌋₊
      ∫⁻ a, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) rowRatioEmpirical[a]
        nuPrime[Fin N, Fin M, β * N] ∂weightMatrixLaw[Fin N, Fin M, β * N]) atTop (𝓝 0))
    (hν_lim : Tendsto (fun k =>
      let M := ⌊(ψ k : ℝ) * (1 + α)⌋₊
      transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) nuPrime[Fin (ψ k), Fin M, β * (ψ k : ℕ)] ν)
      atTop (𝓝 0)) :
    Tendsto (fun k =>
      let M := ⌊(ψ k : ℝ) * (1 + α)⌋₊
      transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) muPrime[Fin (ψ k), Fin M,
          β * (ψ k : ℕ)] Bν)
      atTop (𝓝 0) := by
  let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
  let μbar (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
    (Measure.pi fun _ : Fin N => weightLaw[β * N]).map fun c =>
      (1 + ∑ i : Fin N, c i * rowRatio[a](Finset.univ, Finset.univ, i))⁻¹
  let M₂ : ℝ := 2 + 2 * (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν).toReal
  have hN_top : Tendsto (fun k => (ψ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  have hN_ev : ∀ᶠ k : ℕ in atTop, 1 ≤ β * (ψ k : ℝ) ∧ 1 ≤ ψ k :=
    ((hN_top.const_mul_atTop hβ0).eventually_ge_atTop 1).and
      (hψ.tendsto_atTop.eventually_ge_atTop 1)
  have hcoef : Tendsto (fun k =>
      (18 / (β ^ 2 * (ψ k : ℝ)) + 32 / (β ^ 4 * (ψ k : ℝ) ^ 2)) * M₂) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => 18 / (β ^ 2 * (ψ k : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hN_top.const_mul_atTop (sq_pos_of_pos hβ0))
    have h2 : Tendsto (fun k => 32 / (β ^ 4 * (ψ k : ℝ) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop two_ne_zero |>.comp hN_top).const_mul_atTop (by positivity : 0 < β ^ 4))
    simpa using (h1.add h2).mul_const M₂
  have hμp : ∀ k a, IsProbabilityMeasure (μbar (ψ k) a) := fun k a => inferInstance
  refine tendsto_transportCost_of_empirical_coupling (bar := fun k => μbar (ψ k))
    (θ := fun k => nuPrime[Fin (ψ k), Fin (M (ψ k)), β * (ψ k : ℕ)])
    (G := fun _ a => ∀ x y, 0 < a x y)
    (C₂ := ENNReal.ofReal (16 * (1 / (2 * β) + 1 / β ^ 2))) ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top
    (by simpa using ENNReal.tendsto_ofReal hcoef) (h751_w.comp hψ.tendsto_atTop) hν_lim
    (hN_ev.mono fun k ⟨hγ, hN1⟩ => (ae_forall_forall_pos_weightMatrixLaw (by linarith)).and
      (ae_transportCost_edist_sq_muBar_muPrime_le hβ0 hN1))
    (hN_ev.mono fun k ⟨hγ, hN1⟩ a ha_pos hΔ1 => ?_)
  have : Nonempty (Fin (ψ k)) := ⟨⟨0, hN1⟩⟩
  -- The second moment of the empirical measure is at most `M₂`, because `Δ(ν, ν_emp a) ≤ 1`.
  have hw2_le : (ψ k : ℝ)⁻¹ * ∑ i : Fin (ψ k), rowRatio[a](Finset.univ, Finset.univ, i) ^ 2 ≤
      M₂ := by
    simpa only [Fintype.card_fin] using inv_card_mul_sum_sq_le_of_transportCost_le_one hν_mom
      ((transportCost_edist_sq_comm _ _).trans_le hΔ1)
  refine (hBν hγ (w := fun i : Fin (ψ k) => rowRatio[a](Finset.univ, Finset.univ, i))
    (rowRatio_nonneg ha_pos _ _)).trans
    (add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  exact mul_le_mul_of_nonneg_left hw2_le (by positivity)

/-- **Uniqueness of fixed points** of the cavity operator pair `(A, B)` when
`128 L₂ β (β + 2) < 1` (Step 1 of Theorem 7.1.2). -/
private theorem eq_of_isRowRatioLimitLaw_and_isColumnRatioLimitLaw
    {α α₀ β K₁ L₁ L₂ : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ_contr : 128 * L₂ * β * (β + 2) < 1) (hα₀_mean : α₀ / 4 ≤ α / (1 + α))
    {p₁ p₂ : Measure ℝ × Measure ℝ}
    [IsProbabilityMeasure p₁.1] [IsProbabilityMeasure p₁.2]
    [IsProbabilityMeasure p₂.1] [IsProbabilityMeasure p₂.2]
    (hμ1s : p₁.1 (Icc (0 : ℝ) 1) = 1) (hμ1m : ∫ x, x ∂p₁.1 = α / (1 + α))
    (hν1s : p₁.2 (Ici (0 : ℝ)) = 1) (hν12 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂p₁.2 < ⊤)
    (hA1 : IsRowRatioLimitLaw α α₀ (1 + α) β K₁ L₁ L₂ p₁.1 p₁.2)
    (hB1 : IsColumnRatioLimitLaw β p₁.2 p₁.1)
    (hμ2s : p₂.1 (Icc (0 : ℝ) 1) = 1) (hμ2m : ∫ x, x ∂p₂.1 = α / (1 + α))
    (hA2 : IsRowRatioLimitLaw α α₀ (1 + α) β K₁ L₁ L₂ p₂.1 p₂.2)
    (hB2 : IsColumnRatioLimitLaw β p₂.2 p₂.1) :
    p₁ = p₂ := by
  rcases p₁ with ⟨μ₁, ν₁⟩
  rcases p₂ with ⟨μ₂, ν₂⟩
  have hΔν : transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) ν₁ ν₂ ≤
      ENNReal.ofReal (4 * L₂ * β ^ 3) *
        transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) μ₁ μ₂ := by
    have h := transportCost_edist_sq_le_of_isRowRatioLimitLaw hα le_rfl hβ0 hμ1s
      (hμ1m ▸ hα₀_mean) hA1 hA2
    simpa only [hμ1m, hμ2m, sub_self, zero_pow two_ne_zero, mul_zero, ENNReal.ofReal_zero,
      zero_add] using h
  have hΔμ : transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) μ₁ μ₂ ≤
      ENNReal.ofReal (64 * (1 / (2 * β) + 1 / β ^ 2)) *
        transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) ν₁ ν₂ :=
    transportCost_edist_sq_le_of_isColumnRatioLimitLaw hβ0 hν1s hν12.ne hB1 hB2
  have hcontr : transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) μ₁ μ₂ ≤
      ENNReal.ofReal (128 * L₂ * β * (β + 2)) *
        transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) μ₁ μ₂ := by
    refine hΔμ.trans ((mul_le_mul_right hΔν _).trans (le_of_eq ?_))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; field_simp; ring
  have hfin : transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) μ₁ μ₂ ≠ ⊤ := by
    have hmom (θ : Measure ℝ) [IsProbabilityMeasure θ] (hθ : θ (Icc (0 : ℝ) 1) = 1) :
        ∫⁻ x, edist x 0 ^ 2 ∂θ < ⊤ := by
      simpa only [edist_zero_right, ENNReal.rpow_two] using
        (lintegral_enorm_rpow_le_one_of_measure_Icc hθ zero_le_two).trans_lt ENNReal.one_lt_top
    exact ((transportCost_edist_sq_le_two_mul_lintegral_add μ₁ μ₂ 0).trans_lt
      (ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨hmom μ₁ hμ1s, hmom μ₂ hμ2s⟩))).ne
  have hμ0 : transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) μ₁ μ₂ = 0 :=
    eq_zero_of_le_mul_self hfin (ENNReal.ofReal_lt_one.2 hβ_contr) hcontr
  have hν0 : transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) ν₁ ν₂ = 0 := by
    rw [hμ0, mul_zero] at hΔν; exact le_antisymm hΔν zero_le
  exact Prod.ext (eq_of_transportCost_edist_sq_eq_zero hμ0)
    (eq_of_transportCost_edist_sq_eq_zero hν0)

/-- Support and probability properties of the auxiliary column-ratio law `μ'_N`. -/
theorem isProbabilityMeasure_and_support_muPrime {α β : ℝ} (hβ0 : 0 < β) (N : ℕ) :
    let μ' := muPrime[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N]
    IsProbabilityMeasure μ' ∧ μ' (Icc (0 : ℝ) 1) = 1 :=
  ⟨inferInstance, muPrime_Icc (by positivity)⟩

/-- Support and uniform fourth-moment bound for the auxiliary row-ratio law `ν'_N`. -/
theorem isProbabilityMeasure_and_moment_nuPrime {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ80 : β ≤ α / 80) {N : ℕ} (hγ : 1 ≤ β * (N : ℝ))
    (hs : α * (N : ℝ) / 2 + 2 ≤ ((⌊(N : ℝ) * (1 + α)⌋₊ - N : ℕ) : ℝ)) :
    let ν' := nuPrime[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N]
    IsProbabilityMeasure ν' ∧ ν' (Ici (0 : ℝ)) = 1 ∧
      ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂ν' ≤ ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) :=
  ⟨inferInstance, nuPrime_Ici (by linarith),
    lintegral_enorm_pow_four_nuPrime_natCast_le hα hβ0 hβ80 hγ hs⟩

/-- Mean identification for any `Δ`-limit `μ` of a subsequence `μ' (ψ k)`:
by Theorem 7.5.1 and (7.26), `∫ x d(μ_emp N) = (M N - N) / M N → α / (1 + α)`, so
`∫ x dμ = α / (1 + α)`. -/
private lemma integral_eq_div_one_add_of_tendsto_muPrime {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμs : μ (Icc (0 : ℝ) 1) = 1)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (h751_u : Tendsto (fun N : ℕ => let M := ⌊(N : ℝ) * (1 + α)⌋₊
      ∫⁻ a, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) colRatioEmpirical[a]
        muPrime[Fin N, Fin M, β * N] ∂weightMatrixLaw[Fin N, Fin M, β * N]) atTop (𝓝 0))
    (hμ_lim : Tendsto (fun k =>
      let M := ⌊(ψ k : ℝ) * (1 + α)⌋₊
      transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) muPrime[Fin (ψ k), Fin M, β * (ψ k : ℕ)] μ)
      atTop (𝓝 0)) :
    ∫ x, x ∂μ = α / (1 + α) := by
  let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
  have hlim := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞))
    ((h751_u.comp hψ.tendsto_atTop).add hμ_lim) (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
  rw [add_zero, mul_zero] at hlim
  have h0 := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le)
    (f := fun k => ENNReal.ofReal
      ((((M (ψ k) - ψ k : ℕ) : ℝ) / (M (ψ k) : ℝ) - ∫ x, x ∂μ) ^ 2)) (by
    filter_upwards [hψ.tendsto_atTop.eventually (eventually_natFloor_mul_one_add_sizes hα hβ0)]
      with k ⟨hγ, hN2, hMN, _⟩
    have : Nonempty (Fin (M (ψ k))) := ⟨⟨0, (Nat.succ_pos _).trans_le hMN⟩⟩
    have h := enorm_sub_integral_sq_le (c := ((M (ψ k) - ψ k : ℕ) : ℝ) / (M (ψ k) : ℝ))
      (θ := muPrime[Fin (ψ k), Fin (M (ψ k)),
          β * (ψ k : ℕ)]) (emp := fun a : Fin (ψ k) → Fin (M (ψ k)) → ℝ => colRatioEmpirical[a])
      LipschitzWith.id (integrable_id_of_measure_Icc hμs)
      ((ae_forall_forall_pos_weightMatrixLaw (zero_le_one.trans hγ)).mono fun a ha =>
        ⟨inferInstance, integrable_empiricalFiniteMeasure _,
          (integral_empiricalFiniteMeasure_of_measurableSingletonClass fun x => x).trans (by
            rw [Fintype.card_fin, smul_eq_mul]
            exact inv_mul_sum_colRatio_eq ((Nat.le_add_right _ 2).trans hMN) ha)⟩)
    rwa [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, ENNReal.coe_one,
      one_pow, one_mul] at h)
  have h1 := ENNReal.tendsto_ofReal ((((tendsto_natFloor_natCast_mul_one_add_sub_div hα.le).comp
    hψ.tendsto_atTop).sub_const (∫ x, x ∂μ)).pow 2)
  have h2 := ENNReal.ofReal_eq_zero.1 (tendsto_nhds_unique h1 h0)
  exact (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _)))).symm

/-- **Compactness for Theorem 7.1.2:** every strictly increasing sequence `ψ` has a subsequence
`ψ ∘ φ` along which `μ'` and `ν'` converge in `Δ`. The limits keep the supports of `μ'` and `ν'` and
the fourth-moment bound of `ν'`. -/
private lemma exists_subseq_tendsto_muPrime_nuPrime {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ80 : β ≤ α / 80) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∃ (φ : ℕ → ℕ) (μ ν : Measure ℝ), StrictMono φ ∧
      IsProbabilityMeasure μ ∧ μ (Icc (0 : ℝ) 1) = 1 ∧
      IsProbabilityMeasure ν ∧ ν (Ici (0 : ℝ)) = 1 ∧
      ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂ν ≤ ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) ∧
      Tendsto (fun k => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        muPrime[Fin (ψ (φ k)), Fin ⌊(ψ (φ k) : ℝ) * (1 + α)⌋₊, β * (ψ (φ k) : ℕ)] μ) atTop (𝓝 0) ∧
      Tendsto (fun k => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        nuPrime[Fin (ψ (φ k)), Fin ⌊(ψ (φ k) : ℝ) * (1 + α)⌋₊, β * (ψ (φ k) : ℕ)] ν)
        atTop (𝓝 0) := by
  let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
  let μ' (N : ℕ) : Measure ℝ := muPrime[Fin N, Fin (M N), β * N]
  let ν' (N : ℕ) : Measure ℝ := nuPrime[Fin N, Fin (M N), β * N]
  have hμ'_props : ∀ N, IsProbabilityMeasure (μ' N) ∧ (μ' N) (Icc (0 : ℝ) 1) = 1 := fun N =>
    isProbabilityMeasure_and_support_muPrime hβ0 N
  have hν'_props : ∀ᶠ N in atTop,
      IsProbabilityMeasure (ν' N) ∧ (ν' N) (Ici (0 : ℝ)) = 1 ∧
      ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(ν' N) ≤ ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) :=
    (eventually_natFloor_mul_one_add_sizes hα hβ0).mono fun N ⟨hγ, _, _, _, hs, _⟩ =>
      isProbabilityMeasure_and_moment_nuPrime hα hβ0 hβ80 hγ (by linarith)
  obtain ⟨k₀, hk₀'⟩ := eventually_atTop.1 (hψ.tendsto_atTop.eventually hν'_props)
  let ψ' : ℕ → ℕ := fun k => ψ (k + k₀)
  have hk₀ : ∀ k, IsProbabilityMeasure (ν' (ψ' k)) ∧ (ν' (ψ' k)) (Ici (0 : ℝ)) = 1 ∧
      ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(ν' (ψ' k)) ≤ ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) :=
    fun k => hk₀' (k + k₀) (Nat.le_add_left k₀ k)
  have hμ'_prob : ∀ k, IsProbabilityMeasure (μ' (ψ' k)) := fun k => (hμ'_props (ψ' k)).1
  have hν'_prob : ∀ k, IsProbabilityMeasure (ν' (ψ' k)) := fun k => (hk₀ k).1
  have hμ'_mom : ∀ k, ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(μ' (ψ' k)) ≤ 1 := fun k =>
    lintegral_enorm_rpow_le_one_of_measure_Icc (hμ'_props (ψ' k)).2 (by norm_num)
  obtain ⟨φ₁, μ, hφ₁, hμp, -, hμ_cl, hμ_lim⟩ :=
    exists_tendsto_transportCost_edist_sq_subseq (p := 4) (by norm_num) ENNReal.one_ne_top
      (fun k => μ' (ψ' k)) hμ'_mom
  obtain ⟨φ₂, ν, hφ₂, hνp, hν_mom, hν_cl, hν_lim⟩ :=
    exists_tendsto_transportCost_edist_sq_subseq (p := 4) (by norm_num) ENNReal.ofReal_ne_top
      (fun k => ν' (ψ' (φ₁ k))) (fun k => (hk₀ (φ₁ k)).2.2)
  let φ : ℕ → ℕ := fun k => φ₁ (φ₂ k) + k₀
  have hφ : StrictMono φ := (hφ₁.comp hφ₂).add_const k₀
  have hμ_lim' : Tendsto (fun k => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
      (μ' (ψ (φ k))) μ) atTop (𝓝 0) := hμ_lim.comp hφ₂.tendsto_atTop
  have hν_lim' : Tendsto (fun k => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
      (ν' (ψ (φ k))) ν) atTop (𝓝 0) := hν_lim
  have hμs : μ (Icc (0 : ℝ) 1) = 1 := hμ_cl (Icc 0 1) isClosed_Icc fun k => (hμ'_props (ψ' k)).2
  have hνs : ν (Ici (0 : ℝ)) = 1 := hν_cl (Ici 0) isClosed_Ici fun k => (hk₀ (φ₁ k)).2.1
  exact ⟨φ, μ, ν, hφ, hμp, hμs, hνp, hνs, hν_mom, hμ_lim', hν_lim'⟩

/-- Subsequence compactness and fixed-point identification for Theorem 7.1.2:
every strictly increasing subsequence `ψ` admits a further subsequence `ψ ∘ φ` along which
`μ'` and `ν'` converge in `Δ` to a fixed point `(μ, ν)` of `(A, B)`. -/
private lemma exists_subseq_fixedPoint_of_strictMono
    {α β K₁ L₁ L₂ C₄ : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ80 : β ≤ α / 80)
    (hOpA_ex : ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ],
      μ (Icc (0 : ℝ) 1) = 1 → min α 1 / 4 ≤ ∫ x, x ∂μ →
      ∃ Aμ : Measure ℝ, IsProbabilityMeasure Aμ ∧ Aμ (Ici (0 : ℝ)) = 1 ∧
        ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂Aμ ≤ ENNReal.ofReal C₄ ∧
        IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ μ Aμ)
    (hOpB_ex : ∀ {ν : Measure ℝ} [IsProbabilityMeasure ν],
      ν (Ici (0 : ℝ)) = 1 → ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν ≠ ⊤ →
      ∃ Bν : Measure ℝ, IsProbabilityMeasure Bν ∧ Bν (Icc (0 : ℝ) 1) = 1 ∧
        IsColumnRatioLimitLaw β ν Bν)
    (h751_u : Tendsto (fun N : ℕ => let M := ⌊(N : ℝ) * (1 + α)⌋₊
      ∫⁻ a, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) colRatioEmpirical[a]
        muPrime[Fin N, Fin M, β * N] ∂weightMatrixLaw[Fin N, Fin M, β * N]) atTop (𝓝 0))
    (h751_w : Tendsto (fun N : ℕ => let M := ⌊(N : ℝ) * (1 + α)⌋₊
      ∫⁻ a, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) rowRatioEmpirical[a]
        nuPrime[Fin N, Fin M, β * N] ∂weightMatrixLaw[Fin N, Fin M, β * N]) atTop (𝓝 0))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
    let μ' (N : ℕ) : Measure ℝ := muPrime[Fin N, Fin (M N), β * N]
    let ν' (N : ℕ) : Measure ℝ := nuPrime[Fin N, Fin (M N), β * N]
    ∃ (φ : ℕ → ℕ) (μ ν : Measure ℝ), StrictMono φ ∧
      IsProbabilityMeasure μ ∧ μ (Icc (0 : ℝ) 1) = 1 ∧ ∫ x, x ∂μ = α / (1 + α) ∧
      IsProbabilityMeasure ν ∧ ν (Ici (0 : ℝ)) = 1 ∧
      ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂ν ≤ ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) ∧
      IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ μ ν ∧
      IsColumnRatioLimitLaw β ν μ ∧
      Tendsto (fun k => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (μ' (ψ (φ k))) μ)
        atTop (𝓝 0) ∧
      Tendsto (fun k => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (ν' (ψ (φ k))) ν)
        atTop (𝓝 0) := by
  intro M μ' ν'
  have hα₀_mean := min_one_div_four_lt_div_one_add hα
  obtain ⟨φ, μ, ν, hφ, hμp, hμs, hνp, hνs, hν_mom, hμ_lim', hν_lim'⟩ :=
    exists_subseq_tendsto_muPrime_nuPrime hα hβ0 hβ80 hψ
  have hμ_mean : ∫ x, x ∂μ = α / (1 + α) :=
    integral_eq_div_one_add_of_tendsto_muPrime hα hβ0 hμs (hψ.comp hφ) h751_u hμ_lim'
  have hIsA : IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ μ ν := by
    obtain ⟨Aμ, hAμp, _, _, hAμ⟩ := hOpA_ex hμs (hμ_mean ▸ hα₀_mean.le)
    have hν'_Aμ := tendsto_transportCost_nuPrime_rowRatioLimitLaw_subseq hα hβ0 hβ80
      hμ_mean hAμ (hψ.comp hφ) h751_u hμ_lim'
    rw [eq_of_tendsto_transportCost_edist_sq hν_lim' hν'_Aμ]
    intro N m hN hNm hm u hu0 hu1 hmean
    exact hAμ hN hNm hm hu0 hu1 hmean
  have hν_mom2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν < ⊤ :=
    lintegral_rpow_lt_top_of_exponent_le zero_le_two (by norm_num)
      (hν_mom.trans_lt ENNReal.ofReal_lt_top)
  have hIsB : IsColumnRatioLimitLaw β ν μ := by
    obtain ⟨Bν, hBνp, _, hBν⟩ := hOpB_ex hνs hν_mom2.ne
    have hμ'_Bν := tendsto_transportCost_muPrime_columnRatioLimitLaw_subseq hβ0
      hν_mom2.ne hBν (hψ.comp hφ) h751_w hν_lim'
    rw [eq_of_tendsto_transportCost_edist_sq hμ_lim' hμ'_Bν]
    intro N hN w hw0
    exact hBν hN hw0
  exact ⟨φ, μ, ν, hφ, hμp, hμs, hμ_mean, hνp, hνs, hν_mom, hIsA, hIsB, hμ_lim', hν_lim'⟩

/-- The range of `β` for Theorem 7.1.2: below the threshold `β₁` of Theorem 7.5.1 and the
threshold of Proposition 7.6.2, and small enough for the contraction `128 L₂ β (β + 2) < 1`. -/
private lemma exists_threshold_fixedPoint {α β₁ L₂ : ℝ} (hα : 0 < α) (hβ₁ : 0 < β₁)
    (hL₂ : 0 ≤ L₂) :
    ∃ β₀ > 0, ∀ β ≤ β₀, 0 < β → β ≤ β₁ ∧ β ≤ min α 1 / 160 ∧ β ≤ α / 80 ∧
      128 * L₂ * β * (β + 2) < 1 := by
  refine ⟨min β₁ (min (min α 1 / 160) (1 / (512 * L₂ + 1))), by positivity, fun β hβ hβ0 => ?_⟩
  obtain ⟨h1, h2⟩ := le_min_iff.1 hβ
  obtain ⟨h2, h3⟩ := le_min_iff.1 h2
  have h4 : β * (512 * L₂ + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 h3
  refine ⟨h1, h2, by linarith [min_le_left α 1], ?_⟩
  have h5 : 128 * L₂ * β * (β + 2) ≤ 128 * L₂ * β * 4 := by
    gcongr; linarith [min_le_right α 1]
  linarith

/-- **Talagrand, Theorem 7.1.2 (existence, uniqueness, and `Δ`-convergence of the cavity laws).**
For every `α > 0`, there exists `β₀ > 0` such that for every `β ∈ (0, β₀]`, with
`M(N) = ⌊N(1 + α)⌋` and weights `a(i, j) = exp (-β N c(i, j))`:

1. There is a pair `(μ, ν)` of probability measures on `ℝ` that solves (7.11):
   * `μ` is supported on `[0, 1]` with mean `∫ x dμ = α / (1 + α)`, and `ν` on `[0, ∞)`;
   * `ν = A(μ)` (satisfying the sampling-operator approximation (7.82) of Proposition 7.6.2);
   * `μ = B(ν)` (satisfying the sampling-operator approximation (7.87) of Proposition 7.6.5).

   Moreover `ν` has a finite second moment. This follows from `ν = A(μ)`
   (`lintegral_enorm_sq_lt_top_of_isRowRatioLimitLaw`).
2. The solution of (7.11) is unique: if `μ₂` is a probability measure on `[0, 1]` with mean
   `α / (1 + α)` and `ν₂` a probability measure with `ν₂ = A(μ₂)` and `μ₂ = B(ν₂)`, then
   `(μ₂, ν₂) = (μ, ν)`. The relation `ν₂ = A(μ₂)` may hold with any constants in (7.82), and
   nothing is assumed about the support or the moments of `ν₂`.
3. The auxiliary laws converge in `Δ`: `Δ(μ'_N, μ) → 0` and `Δ(ν'_N, ν) → 0`.
4. The laws of the cavity ratios converge in `Δ` (stronger than weak convergence, (7.12)):
   * for any column selection `j N`, `Δ(L(u_{N, M(N)}(j N)), μ) → 0`;
   * for any row selection `i N`, `Δ(L(w_{N, M(N)}(i N)), ν) → 0`.

This formalizes Theorem 7.1.2 in the sampling-operator form of gate G4. The proof uses
Propositions 7.6.2 and 7.6.5 and the versions of Propositions 7.6.4 and 7.6.6 along subsequences.
It holds for all `α > 0` (removing the book's `α ≤ 1` restriction, gate G3). -/
theorem existsUnique_assignment_fixedPoint_and_tendsto {α : ℝ} (hα : 0 < α) :
    ∃ (K₁ L₁ L₂ : ℝ), 0 ≤ K₁ ∧ 0 ≤ L₁ ∧ 0 ≤ L₂ ∧
    ∃ β₀ > 0, ∀ β ∈ Set.Ioc 0 β₀,
      let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
      let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
      let μ' (N : ℕ) : Measure ℝ := muPrime[Fin N, Fin (M N), β * N]
      let ν' (N : ℕ) : Measure ℝ := nuPrime[Fin N, Fin (M N), β * N]
      ∃ μ ν : Measure ℝ,
        IsProbabilityMeasure μ ∧ μ (Icc (0 : ℝ) 1) = 1 ∧ ∫ x, x ∂μ = α / (1 + α) ∧
        IsProbabilityMeasure ν ∧ ν (Ici (0 : ℝ)) = 1 ∧
        ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν < ⊤ ∧
        IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ μ ν ∧
        IsColumnRatioLimitLaw β ν μ ∧
        (∀ (K L L' : ℝ) (μ₂ ν₂ : Measure ℝ), IsProbabilityMeasure μ₂ →
          μ₂ (Icc (0 : ℝ) 1) = 1 → ∫ x, x ∂μ₂ = α / (1 + α) → IsProbabilityMeasure ν₂ →
          IsRowRatioLimitLaw α (min α 1) (1 + α) β K L L' μ₂ ν₂ →
          IsColumnRatioLimitLaw β ν₂ μ₂ → μ₂ = μ ∧ ν₂ = ν) ∧
        Tendsto (fun N => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (μ' N) μ) atTop (𝓝 0) ∧
        Tendsto (fun N => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (ν' N) ν) atTop (𝓝 0) ∧
        (∀ (j : ∀ N, 0 < M N → Fin (M N)),
          Tendsto (fun N =>
            if hM : 0 < M N then
              transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
                ((P N).map fun a => colRatio[a](Finset.univ, Finset.univ, j N hM)) μ
            else 0) atTop (𝓝 0)) ∧
        (∀ (i : ∀ N, 0 < N → Fin N),
          Tendsto (fun N =>
            if hN : 0 < N then
              transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
                ((P N).map fun a => rowRatio[a](Finset.univ, Finset.univ, i N hN)) ν
            else 0) atTop (𝓝 0)) := by
  have hα₀_mean := (min_one_div_four_lt_div_one_add hα).le
  obtain ⟨K₁, L₁, L₂, C₄, hK₁, hL₁, hL₂, -, hOpA⟩ :=
    exists_isRowRatioLimitLaw α (min α 1) (1 + α) hα (lt_min hα one_pos) le_rfl
  obtain ⟨β₁, hβ₁, h751⟩ := tendsto_lintegral_transportCost_empirical_u_and_w hα
  obtain ⟨β₀, hβ₀, hβ_le⟩ := exists_threshold_fixedPoint hα hβ₁ hL₂
  refine ⟨K₁, L₁, L₂, hK₁, hL₁, hL₂, β₀, hβ₀, fun β ⟨hβ0, hβ⟩ => ?_⟩
  obtain ⟨hβ_751, hβ_160, hβ_80, hβ_contr⟩ := hβ_le β hβ hβ0
  intro M P μ' ν'
  obtain ⟨hOpA_ex, -⟩ := hOpA hβ0 hβ_160
  -- Every subsequence of `(μ', ν')` has a further subsequence that converges to a fixed point.
  have hsubseq := fun (ψ : ℕ → ℕ) (hψ : StrictMono ψ) =>
    exists_subseq_fixedPoint_of_strictMono hα hβ0 hβ_80 hOpA_ex
      (exists_isColumnRatioLimitLaw hβ0).1 (h751 β ⟨hβ0, hβ_751⟩).1 (h751 β ⟨hβ0, hβ_751⟩).2 hψ
  obtain ⟨_, μ, ν, -, hμp, hμs, hμm, hνp, hνs, -, hA, hB, -, -⟩ := hsubseq id strictMono_id
  have hν2 := lintegral_enorm_sq_lt_top_of_isRowRatioLimitLaw (lt_min hα one_pos)
    ((min_le_right α 1).trans (by norm_num)) (by linarith) hβ0 hβ_160 hμs hA
  -- The fixed point is unique, so all these subsequences have the same limit.
  have huniq : ∀ {μ₂ ν₂ : Measure ℝ}, IsProbabilityMeasure μ₂ → μ₂ (Icc (0 : ℝ) 1) = 1 →
      ∫ x, x ∂μ₂ = α / (1 + α) → IsProbabilityMeasure ν₂ →
      IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ μ₂ ν₂ →
      IsColumnRatioLimitLaw β ν₂ μ₂ → μ₂ = μ ∧ ν₂ = ν := fun {μ₂ ν₂} _ hs hm _ hA₂ hB₂ =>
    Prod.ext_iff.1 (eq_of_isRowRatioLimitLaw_and_isColumnRatioLimitLaw (p₁ := (μ, ν))
      (p₂ := (μ₂, ν₂)) hα hβ0 hβ_contr hα₀_mean hμs hμm hνs hν2 hA hB hs hm hA₂ hB₂).symm
  have hfull : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (μ' (ψ (φ k))) μ)
        atTop (𝓝 0) ∧
      Tendsto (fun k => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (ν' (ψ (φ k))) ν)
        atTop (𝓝 0) := fun ψ hψ => by
    obtain ⟨φ, μ₁, ν₁, hφ, hp, hs, hm, hp', -, -, hA₁, hB₁, h⟩ := hsubseq ψ hψ
    obtain ⟨rfl, rfl⟩ := huniq hp hs hm hp' hA₁ hB₁
    exact ⟨φ, hφ, h⟩
  have hμ'_lim : Tendsto (fun N => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (μ' N) μ)
      atTop (𝓝 0) := tendsto_of_forall_strictMono_exists_tendsto fun ψ hψ =>
    (hfull ψ hψ).imp fun _ h => ⟨h.1, h.2.1⟩
  have hν'_lim : Tendsto (fun N => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (ν' N) ν)
      atTop (𝓝 0) := tendsto_of_forall_strictMono_exists_tendsto fun ψ hψ =>
    (hfull ψ hψ).imp fun _ h => ⟨h.1, h.2.2⟩
  refine ⟨μ, ν, hμp, hμs, hμm, hνp, hνs, hν2, hA, hB, ?_, hμ'_lim, hν'_lim,
    fun j => tendsto_transportCost_dite_of_tendsto_mid
      ((tendsto_natFloor_natCast_mul_atTop (by positivity)).eventually_gt_atTop 0)
      (Eventually.of_forall fun _ => inferInstance)
      (tendsto_transportCost_law_u_muPrime hα hβ0 hβ_80 j) hμ'_lim,
    fun i => tendsto_transportCost_dite_of_tendsto_mid (eventually_gt_atTop 0)
      (Eventually.of_forall fun _ => inferInstance)
      (tendsto_transportCost_law_w_nuPrime hα hβ0 hβ_80 i) hν'_lim⟩
  intro K L L' μ₂ ν₂ hμ₂p hμ₂s hμ₂m hν₂p hA₂ hB₂
  -- The relation `ν₂ = A(μ₂)` does not depend on the constants.
  obtain ⟨ρ, hρp, -, -, hρ⟩ := hOpA_ex hμ₂s (hμ₂m ▸ hα₀_mean)
  obtain rfl := hA₂.eq hα le_rfl hβ0 hμ₂s (hμ₂m ▸ hα₀_mean) hρ
  exact huniq hμ₂p hμ₂s hμ₂m hν₂p hρ hB₂

end MainTheorem

end SpinGlasses
