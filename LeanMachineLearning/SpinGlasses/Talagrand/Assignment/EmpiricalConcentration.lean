/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostConcentration
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.EmpiricalMeasures
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.RowRatioDecoupling
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CoordinateAverageBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.Decoupling
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.UniformCostWeights

/-!
# Empirical-measure concentration for the assignment problem (Talagrand, Section 7.5)

We formalize Section 7.5 of Talagrand's *Mean Field Models for Spin Glasses* (Volume I),
culminating in Theorem 7.5.1: for `α > 0`, `M = ⌊N(1 + α)⌋` and sufficiently small `β ≤ β(α)`,
the empirical measures `μ_N = M⁻¹ ∑_{j ≤ M} δ_{u_{N,M}(j)}` and
`ν_N = N⁻¹ ∑_{i ≤ N} δ_{w_{N,M}(i)}` concentrate around the deterministic laws `μ'_N` and `ν'_N`
in the quadratic transport cost `Δ`:
* `∫⁻ a, Δ(μ_N a, μ'_N) ∂P_N → 0`,
* `∫⁻ a, Δ(ν_N a, ν'_N) ∂P_N → 0`.

## Main ingredients

1. **Fourth moment of the row ratio `w`:** `integral_pow_four_cavityW_le_uniformCost`, derived
   from (7.28) and Lemma 7.4.8 (`integral_rpow_neg_sum_mul_pi_le`), giving `E w^4 ≤ K(α)` uniformly
   in `β ≤ α/80` and `N`.
2. **Lemma 7.5.4 and Corollary 7.5.5:** `tendsto_integral_mul_sub_cavityU` and
   `tendsto_integral_sq_empirical_sub_bar_u`, showing that for every continuous `f : ℝ → ℝ`,
   `E (∫ f dμ_N - ∫ f dμ̄_N)² → 0`, and the analogous statement for the truncated `ν_{N,b}` and
   `ν̄_{N,b}`.
3. **Corollary 7.5.6:** `tendsto_lintegral_transportCost_empirical_u_bar`, obtained from
   Corollary 7.5.5 via the generic tent-function partition bound
   `tendsto_lintegral_transportCost_edist_sq_of_tendsto_integral_sq`.
4. **Propositions 7.5.9 and 7.5.10:** via the merged permutation coupling
   `lintegral_transportCost_edist_sq_map_le_of_perm_invariant`, Lemma 7.5.3, Lemma 7.5.11, and
   the truncation estimate `transportCost_edist_sq_map_min_le` (7.80).
5. **Theorem 7.5.1:** `tendsto_lintegral_transportCost_empirical_u_and_w`, combining
   Propositions 7.5.9 and 7.5.10 with `eq_zero_of_le_mul_self` when `16 L β / α⁶ < 1`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.5.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Filter Topology
open scoped EmbeddingSum SpinGlasses.Assignment ENNReal

namespace SpinGlasses

local notation "weightLaw[" γ "]" =>
  Measure.map (fun x : ℝ => exp (-(γ * x))) (volume.restrict (Set.Icc (0 : ℝ) 1))

local notation "weightMatrixLaw[" ι ", " κ ", " γ "]" =>
  (Measure.pi fun _ : ι => Measure.pi fun _ : κ => weightLaw[γ])

local notation "colRatio[" a "](" S ", " T ", " j ")" =>
  (Z[a](S, Finset.erase T j) / Z[a](S, T))

local notation "rowRatio[" a "](" S ", " T ", " i ")" =>
  (Z[a](Finset.erase S i, T) / Z[a](S, T))

/-! ### Section 1: Fourth moment of the row ratio `w` (used in (7.80)) -/

section FourthMoment

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]

omit [Fintype ι] in
/-- Conditional 4th-moment bound for `w_{S,T}(i)` when row `i` is resampled from a law `ρ`
satisfying (W0) and (W3). From (7.28) and Lemma 7.4.8 (`integral_rpow_neg_sum_mul_pi_le`). -/
theorem integral_pow_four_cavityW_update_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h01 : ∀ᵐ t ∂ρ, t ∈ Set.Icc (0 : ℝ) 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (hL : ∀ t, 1 ≤ t → ∫ x, exp (-(t * x)) ∂ρ ≤ t ^ (-θ))
    {S : Finset ι} {T : Finset κ} {i : ι} (hi : i ∈ S)
    (a : ι → κ → ℝ) (ha : ∀ x ∈ S.erase i, ∀ y ∈ T, 0 < a x y)
    {s : ℝ} (hs : s ≤ (T.card - (S.erase i).card : ℕ)) (hθs : 8 ≤ θ * s) :
    ∫ b, rowRatio[Function.update a i b](S, T, i) ^ 4 ∂(Measure.pi fun _ : κ => ρ) ≤
      2 * (exp 1 / (θ * s)) ^ 4 := by
  have hsp : 0 < s := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hθ h]
  have hcard : (S.erase i).card ≤ T.card := by
    by_contra! h
    have hzero : T.card - (S.erase i).card = 0 := Nat.sub_eq_zero_of_le h.le
    rw [hzero, Nat.cast_zero] at hs
    linarith
  have hZ : Z[a](S.erase i, T) ≠ 0 := (Finset.embeddingSum_pos ha hcard).ne'
  let u : κ → ℝ := fun j => if j ∈ T then Z[a](S.erase i, T.erase j) / Z[a](S.erase i, T) else 0
  have ha0 : ∀ x ∈ S.erase i, ∀ y ∈ T, 0 ≤ a x y := fun x hx y hy => (ha x hx y hy).le
  have hu01 : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1 := fun j => by
    by_cases hj : j ∈ T
    · simp only [u, ite_eq_left hj, Set.mem_Icc]
      exact ⟨embeddingSum_erase_div_nonneg ha0, embeddingSum_erase_div_le_one ha0⟩
    · simp [u, hj]
  have hsum_u : ∑ j, u j = (T.card - (S.erase i).card : ℕ) := by
    have : ∑ j, u j = ∑ j ∈ T, Z[a](S.erase i, T.erase j) / Z[a](S.erase i, T) := by
      simp only [u, ← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [this, sum_embeddingSum_erase_div a hZ]
  have hbox := ae_forall_mem_Icc_pi (ι := κ) h01
  have hEq : ∀ᵐ b ∂(Measure.pi fun _ : κ => ρ),
      rowRatio[Function.update a i b](S, T, i) ^ 4 = (∑ j, u j * b j) ^ (-(4 : ℝ)) := by
    filter_upwards [hbox] with b hb
    have hC (D : Finset κ) : Z[Function.update a i b](S.erase i, D) = Z[a](S.erase i, D) :=
      Finset.embeddingSum_congr _ fun x hx _ _ => congrFun (Function.update_of_ne
        (ne_of_mem_erase hx) b a) _
    rw [embeddingSum_erase_row_div_eq_inv _ hi (by rwa [hC])]
    have hsum : ∑ l ∈ T, Function.update a i b i l *
        (Z[Function.update a i b](S.erase i, T.erase l) /
          Z[Function.update a i b](S.erase i, T)) = ∑ j, u j * b j := by
      simp only [Function.update_self, hC]
      have : ∑ j, u j * b j = ∑ j ∈ T, (Z[a](S.erase i, T.erase j) / Z[a](S.erase i, T)) * b j := by
        simp only [u, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [this]
      exact sum_congr rfl fun j _ => mul_comm _ _
    have hnn : 0 ≤ ∑ j, u j * b j := sum_nonneg fun j _ => mul_nonneg (hu01 j).1 (hb j).1
    rw [hsum, rpow_neg hnn, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast, inv_pow]
  rw [integral_congr_ae hEq]
  have ⟨_, _, hle⟩ := integral_rpow_neg_sum_mul_pi_le h01 hθ hL
    (fun j => (hu01 j).1) (fun j => (hu01 j).2) (hsum_u ▸ hs) (q := 4) (by norm_num) (by linarith)
  simpa using hle

/-- Unconditional 4th-moment bound for `w_{S,T}(i)` for any weight law supported on `[c, 1]`
(`c > 0`) satisfying (W3). The bound is independent of `c`. -/
theorem integral_pow_four_cavityW_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {c : ℝ} (hc : 0 < c) (hbox : ∀ᵐ t ∂ρ, t ∈ Set.Icc c 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (hL : ∀ t, 1 ≤ t → ∫ x, exp (-(t * x)) ∂ρ ≤ t ^ (-θ))
    {S : Finset ι} {T : Finset κ} {i : ι} (hi : i ∈ S)
    {s : ℝ} (hs : s ≤ (T.card - (S.erase i).card : ℕ)) (hθs : 8 ≤ θ * s) :
    ∫ a, rowRatio[a](S, T, i) ^ 4 ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) ≤
      2 * (exp 1 / (θ * s)) ^ 4 := by
  have hsp : 0 < s := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hθ h]
  have hST : S.card ≤ T.card := by
    have hS := card_pos.2 ⟨i, hi⟩
    have hgap : 0 < T.card - (S.erase i).card := by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero] at hs
      linarith
    rw [card_erase_of_mem hi] at hgap
    omega
  let P := Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ
  have hlower : ∀ᵐ t ∂ρ, c ≤ t := hbox.mono fun _ ht => ht.1
  have hae := ae_forall_forall_pi_pi (ι := ι) (κ := κ) hlower
  have hm : Measurable (fun a : ι → κ → ℝ => rowRatio[a](S, T, i) ^ 4) :=
    ((measurable_embeddingSum (S.erase i) T).div (measurable_embeddingSum S T)).pow_const 4
  have hint : Integrable (fun a : ι → κ → ℝ => rowRatio[a](S, T, i) ^ 4) P :=
    Integrable.of_bound hm.aestronglyMeasurable ((c⁻¹) ^ 4) (hae.mono fun a ha => by
      have hZ := Finset.embeddingSum_pos (S := S.erase i) (T := T)
        (fun x _ y _ => hc.trans_le (ha x y)) ((card_le_card (erase_subset i S)).trans hST)
      have h0 : 0 ≤ rowRatio[a](S, T, i) := div_nonneg hZ.le
        (Finset.embeddingSum_nonneg fun x _ j _ => (hc.trans_le (ha x j)).le)
      have hle := embeddingSum_erase_row_div_le_inv_of_le hc hi hST
        (fun x _ j _ => (hc.trans_le (ha x j)).le) (fun j _ => ha i j) hZ.ne'
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 4)]
      exact pow_le_pow_left₀ h0 hle 4)
  change (∫ a, rowRatio[a](S, T, i) ^ 4 ∂P) ≤ _
  rw [integral_pi_eq_integral_update _ i hint]
  calc ∫ a, ∫ b, rowRatio[Function.update a i b](S, T, i) ^ 4 ∂(Measure.pi fun _ : κ => ρ) ∂P
      ≤ ∫ _ : ι → κ → ℝ, (2 * (exp 1 / (θ * s)) ^ 4) ∂P :=
        integral_mono_ae (integrable_update_pi _ i hint).integral_prod_left (integrable_const _)
          (hae.mono fun a ha => integral_pow_four_cavityW_update_le
            (hbox.mono fun _ ht => ⟨hc.le.trans ht.1, ht.2⟩) hθ hL hi a
            (fun x _ y _ => hc.trans_le (ha x y)) hs hθs)
    _ = 2 * (exp 1 / (θ * s)) ^ 4 := by simp

/-- **Uniform-cost 4th-moment bound for `w_{S,T}(i)`** (used in (7.80)). For `γ ≥ 1`,
`s ≤ |T| - |S - i|` and `16 γ ≤ s`, `E w_{S,T}(i)⁴ ≤ 2 (2 e γ / s)⁴ ≤ 2 (e / 8)⁴`. -/
theorem integral_pow_four_cavityW_le_uniformCost {γ : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} {T : Finset κ} {i : ι} (hi : i ∈ S)
    {s : ℝ} (hs : s ≤ (T.card - (S.erase i).card : ℕ)) (hγs : 16 * γ ≤ s) :
    ∫ a, rowRatio[a](S, T, i) ^ 4 ∂weightMatrixLaw[ι, κ, γ] ≤
      2 * (2 * exp 1 * γ / s) ^ 4 := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  let _ : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul γ
  have hθs : 8 ≤ (2 * γ)⁻¹ * s := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ (by positivity)).2 (by linarith)
  have h := integral_pow_four_cavityW_le (exp_pos (-γ)) (ae_map_exp_neg_mul_mem_Icc hγ0.le)
    (by positivity) (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht) hi hs hθs
  refine h.trans_eq ?_
  congr 2
  field_simp

/-- **Lintegral 4th-moment bound for `w_{S,T}(i)`**, convenient for the truncation estimate (7.80). -/
theorem lintegral_ofReal_pow_four_cavityW_le_uniformCost {γ : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} {T : Finset κ} {i : ι} (hi : i ∈ S)
    {s : ℝ} (hs : s ≤ (T.card - (S.erase i).card : ℕ)) (hγs : 16 * γ ≤ s) :
    ∫⁻ a, ENNReal.ofReal (rowRatio[a](S, T, i) ^ 4) ∂weightMatrixLaw[ι, κ, γ] ≤
      ENNReal.ofReal (2 * (2 * exp 1 * γ / s) ^ 4) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  let _ : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul γ
  have hST : S.card ≤ T.card := by
    have hS := card_pos.2 ⟨i, hi⟩
    have hgap : 0 < T.card - (S.erase i).card := by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero] at hs
      linarith
    rw [card_erase_of_mem hi] at hgap
    omega
  have hae := ae_forall_forall_pi_pi (ι := ι) (κ := κ)
    ((ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => ht.1)
  have hm : Measurable (fun a : ι → κ → ℝ => rowRatio[a](S, T, i) ^ 4) :=
    ((measurable_embeddingSum (S.erase i) T).div (measurable_embeddingSum S T)).pow_const 4
  have hint : Integrable (fun a : ι → κ → ℝ => rowRatio[a](S, T, i) ^ 4) weightMatrixLaw[ι, κ, γ] :=
    Integrable.of_bound hm.aestronglyMeasurable (((exp (-γ))⁻¹) ^ 4) (hae.mono fun a ha => by
      have hZ := Finset.embeddingSum_pos (S := S.erase i) (T := T)
        (fun x _ y _ => (exp_pos (-γ)).trans_le (ha x y))
        ((card_le_card (erase_subset i S)).trans hST)
      have h0 : 0 ≤ rowRatio[a](S, T, i) := div_nonneg hZ.le
        (Finset.embeddingSum_nonneg fun x _ j _ => ((exp_pos (-γ)).trans_le (ha x j)).le)
      have hle := embeddingSum_erase_row_div_le_inv_of_le (exp_pos (-γ)) hi hST
        (fun x _ j _ => ((exp_pos (-γ)).trans_le (ha x j)).le) (fun j _ => ha i j) hZ.ne'
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 4)]
      exact pow_le_pow_left₀ h0 hle 4)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun a => by positivity)]
  exact ENNReal.ofReal_le_ofReal (integral_pow_four_cavityW_le_uniformCost hγ hi hs hγs)

end FourthMoment

/-! ### Section 2: Lemma 7.5.3 and Lemma 7.5.11 in `ℝ≥0∞` form for uniform-cost weights -/

section UniformCostReciprocalBounds

variable {ι : Type*} [Fintype ι]

/-- **Lemma 7.5.3 (uniform-cost `ℝ≥0∞` form).** For `γ ≥ 1`, `β = γ / N` (`N = card ι > 0`),
`β ≤ 2`, and `w, w' ≥ 0`,
`∫⁻ a, edist (1 / (1 + ∑ k, a k * w k)) (1 / (1 + ∑ k, a k * w' k)) ^ 2 ∂ρ_γ^ι ≤
  ENNReal.ofReal (2 / β ^ 2) * ((card ι)⁻¹ * ∑ k, edist (w k) (w' k) ^ 2)`.
Here `β = γ / card ι`, so `2 / β ^ 2 = 2 * (card ι) ^ 2 / γ ^ 2`. -/
theorem lintegral_edist_sq_inv_one_add_le_uniformCost [Nonempty ι] {γ : ℝ} (hγ : 1 ≤ γ)
    (hβ : γ ≤ 2 * Fintype.card ι) {w w' : ι → ℝ} (hw : 0 ≤ w) (hw' : 0 ≤ w') :
    let Q := Measure.pi fun _ : ι => weightLaw[γ]
    ∫⁻ a, edist ((1 + ∑ k, a k * w k)⁻¹) ((1 + ∑ k, a k * w' k)⁻¹) ^ 2 ∂Q ≤
      ENNReal.ofReal (2 * (Fintype.card ι : ℝ) ^ 2 / γ ^ 2) *
        ((Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ k : ι, edist (w k) (w' k) ^ 2) := by
  intro Q
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hn0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  let _ : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul γ
  have h01 : ∀ᵐ t ∂weightLaw[γ], t ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => ⟨(exp_pos (-γ)).le.trans ht.1, ht.2⟩
  have hind : Pairwise fun k l : ι => IndepFun (fun a : ι → ℝ => a k) (fun a : ι → ℝ => a l) Q :=
    fun k l hkl => (iIndepFun_pi (μ := fun _ : ι => weightLaw[γ])
      (X := fun _ x => x) fun _ => aemeasurable_id).indepFun hkl
  have hL2 : ∀ k : ι, MemLp (fun a : ι → ℝ => a k) 2 Q := fun k =>
    MemLp.of_bound (measurable_pi_apply k).aestronglyMeasurable 1
      ((ae_forall_mem_Icc_pi (ι := ι) h01).mono fun a ha => by
        rw [Real.norm_eq_abs, abs_of_nonneg (ha k).1]; exact (ha k).2)
  have hε0 : ∀ k : ι, 0 ≤ᵐ[Q] (fun a : ι → ℝ => a k) := fun k =>
    (ae_forall_mem_Icc_pi (ι := ι) h01).mono fun a ha => (ha k).1
  set m := ∫ t, t ∂weightLaw[γ] with hm_def
  have hm_eq : ∀ k : ι, ∫ a, a k ∂Q = m := fun k => by
    have h := integral_map (μ := Q) (φ := fun a : ι → ℝ => a k)
      (measurable_pi_apply k).aemeasurable (f := id) aestronglyMeasurable_id
    rw [(measurePreserving_eval (fun _ : ι => weightLaw[γ]) k).map_eq] at h
    exact h.symm
  have hm_le : m ≤ 1 / γ := integral_map_exp_neg_mul_le hγ0
  have hm_nn : 0 ≤ m := integral_nonneg_of_ae (h01.mono fun _ ht => ht.1)
  have hv_le : ∀ k : ι, Var[fun a : ι → ℝ => a k; Q] ≤ 1 / (2 * γ) := fun k => by
    have hvar_eq : Var[fun a : ι → ℝ => a k; Q] = ∫ a, (a k - m) ^ 2 ∂Q := by
      rw [variance_eq_integral (hL2 k).aestronglyMeasurable.aemeasurable, hm_eq k]
    rw [hvar_eq]
    have hmap : ∫ a, (a k - m) ^ 2 ∂Q = ∫ t, (t - m) ^ 2 ∂weightLaw[γ] := by
      have h := integral_map (μ := Q) (φ := fun a : ι → ℝ => a k)
        (measurable_pi_apply k).aemeasurable (f := fun t => (t - m) ^ 2)
        (by fun_prop : Continuous fun t => (t - m) ^ 2).aestronglyMeasurable
      rw [(measurePreserving_eval (fun _ : ι => weightLaw[γ]) k).map_eq] at h
      exact h.symm
    rw [hmap]
    exact (integral_mem_Icc_and_integral_sq_sub_le h01).2.trans (integral_sq_map_exp_neg_mul_le hγ0)
  have h753 := integral_sq_inv_one_add_sub_le hind hL2 hε0 hm_eq hv_le hw hw'
  have hCS : (∑ k : ι, (w k - w' k)) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ k : ι, (w k - w' k) ^ 2 := by
    have := Finset.sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => w k - w' k)
    simpa using this
  have hconst : 1 / (2 * γ) + m ^ 2 * (Fintype.card ι : ℝ) ≤ 2 * (Fintype.card ι : ℝ) / γ ^ 2 := by
    have hm2 : m ^ 2 ≤ (1 / γ) ^ 2 := pow_le_pow_left₀ hm_nn hm_le 2
    have h1 : 1 / (2 * γ) + m ^ 2 * (Fintype.card ι : ℝ) ≤
        1 / (2 * γ) + (1 / γ) ^ 2 * (Fintype.card ι : ℝ) := by
      gcongr
    refine h1.trans ?_
    have h2 : 1 / (2 * γ) ≤ (Fintype.card ι : ℝ) / γ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h3 : (1 / γ) ^ 2 * (Fintype.card ι : ℝ) = (Fintype.card ι : ℝ) / γ ^ 2 := by ring
    have h4 : 2 * (Fintype.card ι : ℝ) / γ ^ 2 =
        (Fintype.card ι : ℝ) / γ ^ 2 + (Fintype.card ι : ℝ) / γ ^ 2 := by ring
    linarith
  have hreal : ∫ a, ((1 + ∑ k, a k * w k)⁻¹ - (1 + ∑ k, a k * w' k)⁻¹) ^ 2 ∂Q ≤
      2 * (Fintype.card ι : ℝ) / γ ^ 2 * ∑ k : ι, (w k - w' k) ^ 2 := by
    have h753' : ∫ a, ((1 + ∑ k, a k * w k)⁻¹ - (1 + ∑ k, a k * w' k)⁻¹) ^ 2 ∂Q ≤
        1 / (2 * γ) * ∑ k, (w k - w' k) ^ 2 + m ^ 2 * (∑ k, (w k - w' k)) ^ 2 := by
      simpa only [one_div] using h753
    refine h753'.trans ?_
    calc 1 / (2 * γ) * ∑ k, (w k - w' k) ^ 2 + m ^ 2 * (∑ k, (w k - w' k)) ^ 2
        ≤ 1 / (2 * γ) * ∑ k, (w k - w' k) ^ 2 +
            m ^ 2 * ((Fintype.card ι : ℝ) * ∑ k, (w k - w' k) ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hCS (sq_nonneg m))
      _ = (1 / (2 * γ) + m ^ 2 * (Fintype.card ι : ℝ)) * ∑ k, (w k - w' k) ^ 2 := by ring
      _ ≤ (2 * (Fintype.card ι : ℝ) / γ ^ 2) * ∑ k, (w k - w' k) ^ 2 :=
          mul_le_mul_of_nonneg_right hconst (sum_nonneg fun _ _ => sq_nonneg _)
  -- Convert real integral to lintegral of edist ^ 2
  have hint : Integrable (fun a : ι → ℝ =>
      ((1 + ∑ k, a k * w k)⁻¹ - (1 + ∑ k, a k * w' k)⁻¹) ^ 2) Q := by
    refine Integrable.of_bound (by fun_prop : Measurable fun a : ι → ℝ =>
      ((1 + ∑ k, a k * w k)⁻¹ - (1 + ∑ k, a k * w' k)⁻¹) ^ 2).aestronglyMeasurable 1 ?_
    filter_upwards [ae_forall_mem_Icc_pi (ι := ι) h01] with a ha
    have hA : 0 ≤ ∑ k, a k * w k := sum_nonneg fun k _ => mul_nonneg (ha k).1 (hw k)
    have hB : 0 ≤ ∑ k, a k * w' k := sum_nonneg fun k _ => mul_nonneg (ha k).1 (hw' k)
    have h1 : 0 ≤ (1 + ∑ k, a k * w k)⁻¹ := by positivity
    have h2 : (1 + ∑ k, a k * w k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h3 : 0 ≤ (1 + ∑ k, a k * w' k)⁻¹ := by positivity
    have h4 : (1 + ∑ k, a k * w' k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hLHS : ∫⁻ a, edist ((1 + ∑ k, a k * w k)⁻¹) ((1 + ∑ k, a k * w' k)⁻¹) ^ 2 ∂Q =
      ENNReal.ofReal (∫ a, ((1 + ∑ k, a k * w k)⁻¹ - (1 + ∑ k, a k * w' k)⁻¹) ^ 2 ∂Q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
    refine lintegral_congr fun a => ?_
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hRHS : ENNReal.ofReal (2 * (Fintype.card ι : ℝ) ^ 2 / γ ^ 2) *
        ((Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ k : ι, edist (w k) (w' k) ^ 2) =
      ENNReal.ofReal (2 * (Fintype.card ι : ℝ) / γ ^ 2 * ∑ k : ι, (w k - w' k) ^ 2) := by
    have hsum_eq : ∑ k : ι, edist (w k) (w' k) ^ 2 =
        ENNReal.ofReal (∑ k : ι, (w k - w' k) ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      refine sum_congr rfl fun k _ => ?_
      rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hsum_eq, ← ENNReal.ofReal_natCast (Fintype.card ι), ← ENNReal.ofReal_inv_of_pos hn0,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [hLHS, hRHS]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Lemma 7.5.11 (uniform-cost `ℝ≥0∞` form, equal-sum case).** For `γ ≥ 1`, `24 * γ ≤ s`,
and `u, u' : κ → ℝ` with `u, u' ∈ [0, 1]`, `∑ u = ∑ u'` and `s + 2 ≤ ∑ u`,
`∫⁻ a, edist ((∑ l, a l * u l)⁻¹) ((∑ l, a l * u' l)⁻¹) ^ 2 ∂ρ_γ^κ ≤
  ENNReal.ofReal (C_w * (γ / s) ^ 3 * (card κ / s) * (1 + card κ / s ^ 2 * (γ / s))) *
    ((card κ)⁻¹ * ∑ l, edist (u l) (u' l) ^ 2)`.
When `s = α N / 2`, `γ = β N` and `M = card κ = ⌊N(1+α)⌋`, this gives `L β³ / α⁶` (actually
`L (1 + α) β³ / α⁴` + `L (1 + α)² β⁴ / α⁶`). -/
theorem lintegral_edist_sq_inv_sum_le_uniformCost {κ : Type*} [Fintype κ] [Nonempty κ]
    {γ s : ℝ} (hγ : 1 ≤ γ) (hγs : 24 * γ ≤ s)
    {u u' : κ → ℝ} (hu : ∀ l, u l ∈ Set.Icc (0 : ℝ) 1) (hu' : ∀ l, u' l ∈ Set.Icc (0 : ℝ) 1)
    (heq : ∑ l, u l = ∑ l, u' l) (hs : s + 2 ≤ ∑ l, u l) :
    let Q := Measure.pi fun _ : κ => weightLaw[γ]
    ∫⁻ a, edist ((∑ l, a l * u l)⁻¹) ((∑ l, a l * u' l)⁻¹) ^ 2 ∂Q ≤
      ENNReal.ofReal ((2 * (2 * exp 1) ^ 4 * (Fintype.card κ : ℝ) * γ ^ 3 / s ^ 4 +
        80 * (2 * exp 1) ^ 6 * (Fintype.card κ : ℝ) ^ 2 * γ ^ 4 / s ^ 6)) *
        ((Fintype.card κ : ℝ≥0∞)⁻¹ * ∑ l : κ, edist (u l) (u' l) ^ 2) := by
  intro Q
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hs0 : 0 < s := by linarith
  have hm0 : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  let _ : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul γ
  have h01 : ∀ᵐ t ∂weightLaw[γ], t ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => ⟨(exp_pos (-γ)).le.trans ht.1, ht.2⟩
  have hθs : 12 ≤ (2 * γ)⁻¹ * s := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ (by positivity)).2 (by linarith)
  have h7511 := integral_sq_inv_sub_inv_le h01 (integral_map_exp_neg_mul_le hγ0)
    (integral_sq_map_exp_neg_mul_le hγ0) (by positivity)
    (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht)
    (fun l => (hu l).1) (fun l => (hu l).2) (fun l => (hu' l).1) (fun l => (hu' l).2)
    hs (heq ▸ hs) hθs
  have hdiff0 : ∑ l : κ, (u l - u' l) = 0 := by
    rw [sum_sub_distrib, heq, sub_self]
  have hCS : (∑ l : κ, |u l - u' l|) ^ 2 ≤ (Fintype.card κ : ℝ) * ∑ l : κ, (u l - u' l) ^ 2 := by
    have := Finset.sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l => |u l - u' l|)
    simpa [sq_abs] using this
  have hpow (k : ℕ) : (exp 1 / ((2 * γ)⁻¹ * s)) ^ k = (2 * exp 1) ^ k * (γ / s) ^ k := by
    rw [← mul_pow]; congr 1; field_simp
  have hreal : ∫ a, ((∑ l, a l * u l)⁻¹ - (∑ l, a l * u' l)⁻¹) ^ 2 ∂Q ≤
      (2 * (2 * exp 1) ^ 4 * γ ^ 3 / s ^ 4 +
        80 * (2 * exp 1) ^ 6 * (Fintype.card κ : ℝ) * γ ^ 4 / s ^ 6) *
        ∑ l : κ, (u l - u' l) ^ 2 := by
    have h7511' : ∫ a, ((∑ l, a l * u l)⁻¹ - (∑ l, a l * u' l)⁻¹) ^ 2 ∂Q ≤
        4 * (exp 1 / ((2 * γ)⁻¹ * s)) ^ 4 * ((1 / γ) ^ 2 * 0 ^ 2 + 1 / (2 * γ) *
          ∑ l, (u l - u' l) ^ 2) +
        80 * (1 / γ) ^ 2 * (exp 1 / ((2 * γ)⁻¹ * s)) ^ 6 * (∑ l, |u l - u' l|) ^ 2 := by
      have hcomm : ∀ a : κ → ℝ,
          ((∑ l, a l * u l)⁻¹ - (∑ l, a l * u' l)⁻¹) ^ 2 =
          (1 / ∑ l, u l * a l - 1 / ∑ l, u' l * a l) ^ 2 := fun a => by
        simp only [one_div]
        congr 3 <;> exact sum_congr rfl fun l _ => mul_comm _ _
      simp_rw [hcomm]
      rw [hdiff0] at h7511
      exact h7511
    refine h7511'.trans ?_
    have hterm1 : 4 * (exp 1 / ((2 * γ)⁻¹ * s)) ^ 4 *
        ((1 / γ) ^ 2 * 0 ^ 2 + 1 / (2 * γ) * ∑ l, (u l - u' l) ^ 2) =
        (2 * (2 * exp 1) ^ 4 * γ ^ 3 / s ^ 4) * ∑ l, (u l - u' l) ^ 2 := by
      rw [hpow 4]; field_simp; ring
    have hterm2 : 80 * (1 / γ) ^ 2 * (exp 1 / ((2 * γ)⁻¹ * s)) ^ 6 *
        (∑ l, |u l - u' l|) ^ 2 ≤
        (80 * (2 * exp 1) ^ 6 * (Fintype.card κ : ℝ) * γ ^ 4 / s ^ 6) *
          ∑ l, (u l - u' l) ^ 2 := by
      calc 80 * (1 / γ) ^ 2 * (exp 1 / ((2 * γ)⁻¹ * s)) ^ 6 * (∑ l, |u l - u' l|) ^ 2
          ≤ 80 * (1 / γ) ^ 2 * (exp 1 / ((2 * γ)⁻¹ * s)) ^ 6 *
              ((Fintype.card κ : ℝ) * ∑ l, (u l - u' l) ^ 2) :=
            mul_le_mul_of_nonneg_left hCS (by positivity)
        _ = (80 * (2 * exp 1) ^ 6 * (Fintype.card κ : ℝ) * γ ^ 4 / s ^ 6) *
              ∑ l, (u l - u' l) ^ 2 := by
            rw [hpow 6]; field_simp
    rw [hterm1, add_mul]
    exact add_le_add le_rfl hterm2
  -- Integrability of the squared difference (since a ≥ exp(-γ) > 0 a.e. and ∑ u ≥ s > 0)
  have hlower : ∀ᵐ a ∂Q, ∀ l, exp (-γ) ≤ a l :=
    ae_all_iff.2 fun l => (measurePreserving_eval (fun _ : κ => weightLaw[γ]) l).quasiMeasurePreserving.ae
      ((ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => ht.1)
  have hint : Integrable (fun a : κ → ℝ =>
      ((∑ l, a l * u l)⁻¹ - (∑ l, a l * u' l)⁻¹) ^ 2) Q := by
    refine Integrable.of_bound (by fun_prop : Measurable fun a : κ → ℝ =>
      ((∑ l, a l * u l)⁻¹ - (∑ l, a l * u' l)⁻¹) ^ 2).aestronglyMeasurable
      ((2 * (exp (-γ) * s)⁻¹) ^ 2) (hlower.mono fun a ha => ?_)
    have hSu : exp (-γ) * s ≤ ∑ l, a l * u l := calc
      exp (-γ) * s ≤ exp (-γ) * ∑ l, u l :=
        mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
      _ = ∑ l, exp (-γ) * u l := mul_sum _ _ _
      _ ≤ ∑ l, a l * u l := sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (ha l) (hu l).1
    have hSu' : exp (-γ) * s ≤ ∑ l, a l * u' l := calc
      exp (-γ) * s ≤ exp (-γ) * ∑ l, u' l :=
        mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
      _ = ∑ l, exp (-γ) * u' l := mul_sum _ _ _
      _ ≤ ∑ l, a l * u' l := sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (ha l) (hu' l).1
    have hpos : 0 < exp (-γ) * s := mul_pos (exp_pos _) hs0
    have h1 : (∑ l, a l * u l)⁻¹ ≤ (exp (-γ) * s)⁻¹ := inv_anti₀ hpos hSu
    have h2 : (∑ l, a l * u' l)⁻¹ ≤ (exp (-γ) * s)⁻¹ := inv_anti₀ hpos hSu'
    have h01' : 0 ≤ (∑ l, a l * u l)⁻¹ := inv_nonneg.2 (hpos.le.trans hSu)
    have h02' : 0 ≤ (∑ l, a l * u' l)⁻¹ := inv_nonneg.2 (hpos.le.trans hSu')
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hLHS : ∫⁻ a, edist ((∑ l, a l * u l)⁻¹) ((∑ l, a l * u' l)⁻¹) ^ 2 ∂Q =
      ENNReal.ofReal (∫ a, ((∑ l, a l * u l)⁻¹ - (∑ l, a l * u' l)⁻¹) ^ 2 ∂Q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
    refine lintegral_congr fun a => ?_
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hRHS : ENNReal.ofReal ((2 * (2 * exp 1) ^ 4 * (Fintype.card κ : ℝ) * γ ^ 3 / s ^ 4 +
        80 * (2 * exp 1) ^ 6 * (Fintype.card κ : ℝ) ^ 2 * γ ^ 4 / s ^ 6)) *
        ((Fintype.card κ : ℝ≥0∞)⁻¹ * ∑ l : κ, edist (u l) (u' l) ^ 2) =
      ENNReal.ofReal ((2 * (2 * exp 1) ^ 4 * γ ^ 3 / s ^ 4 +
        80 * (2 * exp 1) ^ 6 * (Fintype.card κ : ℝ) * γ ^ 4 / s ^ 6) *
        ∑ l : κ, (u l - u' l) ^ 2) := by
    have hsum_eq : ∑ l : κ, edist (u l) (u' l) ^ 2 =
        ENNReal.ofReal (∑ l : κ, (u l - u' l) ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      refine sum_congr rfl fun l _ => ?_
      rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hsum_eq, ← ENNReal.ofReal_natCast (Fintype.card κ), ← ENNReal.ofReal_inv_of_pos hm0,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [hLHS, hRHS]
  exact ENNReal.ofReal_le_ofReal hreal

end UniformCostReciprocalBounds

end SpinGlasses
