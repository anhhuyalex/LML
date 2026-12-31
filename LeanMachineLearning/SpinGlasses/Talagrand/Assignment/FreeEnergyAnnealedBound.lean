/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.EmbeddingSum
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.UniformCostWeights
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.CoordinateAverageBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.JensenLog
import LeanMachineLearning.ForMathlib.Probability.EmbeddingSumMoments
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.MatrixExchangeability
import LeanMachineLearning.ForMathlib.Probability.Distributions.ExpNegUniformMoments

/-!
# The annealed upper bound for the free energy of the assignment problem

Let `Z[a](S, T)` be the sum of `∏ i, a i (σ i)` over the injections `σ : S ↪ T`, and let the entries
of `a` be i.i.d. Jensen's inequality gives `E log Z ≤ log E Z`, and `E Z` is the number of
injections times `(E a) ^ |S|`. For the weights `a i j = exp (-β N c i j)` with uniform costs
`c i j` and `M(N) = ⌊N(1 + α)⌋` columns this gives the bound
`A(α, β) = (1 + α) log (1 + α) - α log α - 1 - log β` for the limit of the free energy per row.

## Main statements

* `SpinGlasses.integrable_log_embeddingSum_pi`: `log Z` is integrable if the entries are in
  `[c, d]` with `c > 0`.
* `SpinGlasses.integral_log_embeddingSum_le`: Jensen's inequality for `log Z`.
* `SpinGlasses.freeEnergy_le_annealed`: the bound for `N ≤ M`, without a limit.
* `SpinGlasses.eventually_freeEnergy_le_annealed_add`: `(1 / N) E log Z ≤ A(α, β) + ε` eventually.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.6.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Filter Topology
open scoped EmbeddingSum SpinGlasses.Assignment

namespace SpinGlasses

section IIDEntries

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {S : Finset ι} {T : Finset κ}

/-- **`log Z` is integrable for i.i.d. entries in `[c, d]`, `c > 0`:** almost surely
`(|T|.descFactorial |S|) c ^ |S| ≤ Z(S, T) ≤ (|T|.descFactorial |S|) d ^ |S|`
(`Finset.embeddingSum_mem_Icc`), so `log Z(S, T)` is bounded. -/
theorem integrable_log_embeddingSum_pi (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {c d : ℝ}
    (hc : 0 < c) (hρ_lo : ∀ᵐ x ∂ρ, c ≤ x) (hρ_hi : ∀ᵐ x ∂ρ, x ≤ d) (hST : S.card ≤ T.card) :
    Integrable (fun a : ι → κ → ℝ => log (Z[a](S, T)))
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) := by
  have hlo : (0 : ℝ) < (T.card.descFactorial S.card : ℝ) * c ^ S.card :=
    mul_pos (Nat.cast_pos.2 (Nat.descFactorial_pos.2 hST)) (pow_pos hc _)
  refine Integrable.of_bound ((measurable_embeddingSum S T).log).aestronglyMeasurable
    (max |log ((T.card.descFactorial S.card : ℝ) * c ^ S.card)|
      |log ((T.card.descFactorial S.card : ℝ) * d ^ S.card)|)
    ((ae_forall_forall_pi_pi (hρ_lo.and hρ_hi)).mono fun a ha => ?_)
  obtain ⟨h1, h2⟩ := Finset.embeddingSum_mem_Icc (S := S) (T := T) hc.le fun x _ y _ => ha x y
  rw [Real.norm_eq_abs]
  exact abs_le_max_abs_abs (log_le_log hlo h1) (log_le_log (hlo.trans_le h1) h2)

/-- A law on `[c, d]` with `c > 0` has a finite positive mean. -/
private lemma integrable_id_and_integral_pos (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {c d : ℝ}
    (hc : 0 < c) (hρ_lo : ∀ᵐ x ∂ρ, c ≤ x) (hρ_hi : ∀ᵐ x ∂ρ, x ≤ d) :
    Integrable (fun x : ℝ => x) ρ ∧ 0 < ∫ x, x ∂ρ := by
  have hint : Integrable (fun x : ℝ => x) ρ :=
    Integrable.of_mem_Icc c d aemeasurable_id (hρ_lo.and hρ_hi)
  exact ⟨hint, hc.trans_le (by simpa using integral_mono_ae (integrable_const c) hint hρ_lo)⟩

/-- **Jensen's inequality for `log Z[a](S, T)`:**
`∫ a, log Z[a](S, T) ∂P ≤ log (|T|.descFactorial |S|) + |S| * log (∫ x, x ∂ρ)`. -/
theorem integral_log_embeddingSum_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {c d : ℝ}
    (hc : 0 < c) (hρ_lo : ∀ᵐ x ∂ρ, c ≤ x) (hρ_hi : ∀ᵐ x ∂ρ, x ≤ d) (hST : S.card ≤ T.card) :
    ∫ a : ι → κ → ℝ, log (Z[a](S, T)) ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) ≤
      log (T.card.descFactorial S.card : ℝ) + (S.card : ℝ) * log (∫ x, x ∂ρ) := by
  obtain ⟨hint, hmean⟩ := integrable_id_and_integral_pos ρ hc hρ_lo hρ_hi
  have hbox := ae_forall_forall_pi_pi (ι := ι) (κ := κ) (hρ_lo.and hρ_hi)
  have hZ : Integrable (fun a : ι → κ → ℝ => Z[a](S, T))
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) :=
    Integrable.of_mem_Icc _ _ (measurable_embeddingSum S T).aemeasurable
      (hbox.mono fun a ha => Finset.embeddingSum_mem_Icc hc.le fun x _ y _ => ha x y)
  have h := integral_log_le_log_integral_of_ae_pos
    (hbox.mono fun a ha => Finset.embeddingSum_pos (fun x _ y _ => hc.trans_le (ha x y).1) hST)
    hZ (integrable_log_embeddingSum_pi ρ hc hρ_lo hρ_hi hST)
  rwa [integral_embeddingSum_pi ρ hint S T, log_mul
    (Nat.cast_pos.2 (Nat.descFactorial_pos.2 hST)).ne' (pow_pos hmean _).ne', log_pow] at h

end IIDEntries

/-- `log k ≤ (k + 1) log (k + 1) - k log k - 1` for `k > 0`: the right-hand side is the integral of
`log` over `[k, k + 1]`. -/
private lemma log_le_mul_log_sub_mul_log_sub_one {k : ℝ} (hk : 0 < k) :
    log k ≤ (k + 1) * log (k + 1) - k * log k - 1 := by
  have h := log_le_sub_one_of_pos (div_pos hk (by linarith : 0 < k + 1))
  rw [log_div hk.ne' (by linarith)] at h
  have h' := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ k + 1)
  rw [show (k + 1) * (k / (k + 1) - 1) = -1 by field_simp; ring] at h'
  linarith

/-- **An elementary upper bound for a falling factorial:**
`log (M! / (M - N)!) ≤ (M + 1) log (M + 1) - (M - N + 1) log (M - N + 1) - N` for `N ≤ M`. -/
private lemma log_descFactorial_le {M N : ℕ} (hNM : N ≤ M) :
    log (M.descFactorial N : ℝ) ≤
      (M + 1 : ℝ) * log (M + 1 : ℝ) - (M - N + 1 : ℝ) * log (M - N + 1 : ℝ) - N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hk : (0 : ℝ) < M - N := sub_pos.2 (by exact_mod_cast hNM)
    have hd : (M.descFactorial N : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 (by omega)).ne'
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), log_mul hk.ne' hd]
    have h1 := ih (by omega)
    have h2 := log_le_mul_log_sub_mul_log_sub_one hk
    push_cast
    rw [show (M : ℝ) - (N + 1) + 1 = M - N by ring]
    linarith

/-- The upper bound sequence of the annealed bound: if `M(N) / N → 1 + α`, then
`((M + 1) / N) log ((M + 1) / N) - ((M - N + 1) / N) log ((M - N + 1) / N) - 1 - log β` tends to
`A(α, β) = (1 + α) log (1 + α) - α log α - 1 - log β`. -/
private lemma tendsto_annealed_entropy_bound {α : ℝ} (hα : 0 < α) (β : ℝ) {M : ℕ → ℝ}
    (hM : Tendsto (fun N : ℕ => M N / N) atTop (𝓝 (1 + α))) :
    Tendsto (fun N : ℕ => ((M N + 1) / N) * log ((M N + 1) / N) -
        ((M N - N + 1) / N) * log ((M N - N + 1) / N) - 1 - log β)
      atTop (𝓝 ((1 + α) * log (1 + α) - α * log α - 1 - log β)) := by
  have h1 : Tendsto (fun N : ℕ => (M N + 1 : ℝ) / (N : ℝ)) atTop (𝓝 (1 + α)) := by
    have h := hM.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h
    exact h.congr fun N => by rw [add_div]
  have h2 : Tendsto (fun N : ℕ => (M N - N + 1 : ℝ) / (N : ℝ)) atTop (𝓝 α) := by
    have h := h1.sub (tendsto_const_nhds (x := (1 : ℝ)))
    rw [add_sub_cancel_left] at h
    refine h.congr' ((eventually_ge_atTop 1).mono fun N hN => ?_)
    field_simp; ring
  exact (((h1.mul (h1.log (by positivity))).sub (h2.mul (h2.log hα.ne'))).sub
    tendsto_const_nhds).sub tendsto_const_nhds

/-- **The annealed bound at finite size:** for `0 < N ≤ M` and `β > 0`,
`(1 / N) E log Z_{N, M} ≤ ((M+1)/N) log ((M+1)/N) - ((M-N+1)/N) log ((M-N+1)/N) - 1 - log β`,
where the weights are `exp (-β N c i j)`. -/
theorem freeEnergy_le_annealed {β : ℝ} (hβ : 0 < β) {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) :
    (N : ℝ)⁻¹ * ∫ a : Fin N → Fin M → ℝ, log (Z[a](Finset.univ, Finset.univ))
        ∂weightMatrixLaw[Fin N, Fin M, β * N] ≤
      ((M + 1 : ℝ) / N) * log ((M + 1 : ℝ) / N) -
        ((M - N + 1 : ℝ) / N) * log ((M - N + 1 : ℝ) / N) - 1 - log β := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hγ : 0 < β * (N : ℝ) := mul_pos hβ hN0
  have hbox := ae_map_exp_neg_mul_mem_Icc hγ.le
  have hJ := integral_log_embeddingSum_le (S := (Finset.univ : Finset (Fin N)))
    (T := (Finset.univ : Finset (Fin M))) weightLaw[β * (N : ℝ)] (exp_pos _)
    (hbox.mono fun _ h => h.1) (hbox.mono fun _ h => h.2) (by simpa using hNM)
  have hmean : log (∫ x, x ∂weightLaw[β * (N : ℝ)]) ≤ -(log β + log N) := by
    have h := log_le_log (integrable_id_and_integral_pos weightLaw[β * (N : ℝ)] (exp_pos _)
      (hbox.mono fun _ h => h.1) (hbox.mono fun _ h => h.2)).2 (integral_map_exp_neg_mul_le hγ)
    rwa [one_div, log_inv, log_mul hβ.ne' hN0.ne'] at h
  have hmul := mul_le_mul_of_nonneg_left hmean hN0.le
  have hfac := log_descFactorial_le hNM
  simp only [Finset.card_univ, Fintype.card_fin] at hJ
  have hMN : (0 : ℝ) < M - N + 1 := by linarith [(Nat.cast_le (α := ℝ)).2 hNM]
  rw [← div_eq_inv_mul, div_le_iff₀' hN0, log_div (by positivity) hN0.ne', log_div hMN.ne' hN0.ne']
  refine (hJ.trans (add_le_add hfac hmul)).trans_eq ?_
  field_simp
  ring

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
  filter_upwards [eventually_gt_atTop 0, (tendsto_annealed_entropy_bound hα β
    (tendsto_natFloor_natCast_mul_div (by positivity : (0 : ℝ) ≤ 1 + α))).eventually
    (Iic_mem_nhds (lt_add_of_pos_right _ hε))] with N hN hU
  exact (freeEnergy_le_annealed hβ hN (Nat.le_floor
    (le_mul_of_one_le_right (Nat.cast_nonneg N) (by linarith)))).trans hU

end SpinGlasses
