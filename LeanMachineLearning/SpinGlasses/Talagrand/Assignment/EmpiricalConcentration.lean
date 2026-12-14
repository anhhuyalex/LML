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

variable {ι κ : Type*} [DecidableEq ι] [Fintype ι] [Fintype κ]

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
  classical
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

/-- **Lintegral 4th-moment bound for `w_{S,T}(i)`**, convenient for the truncation estimate
  (7.80). -/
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
    have := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) (fun _ => (1 : ℝ))
      (fun k => w k - w' k)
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
    have := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) (fun _ => (1 : ℝ))
      (fun l => |u l - u' l|)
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
    ae_all_iff.2 fun l => (measurePreserving_eval (fun _ : κ =>
      weightLaw[γ]) l).quasiMeasurePreserving.ae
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

/-! ### Section 3: Lemma 7.5.4, Corollary 7.5.5 and Corollary 7.5.6 -/

section Lemma754

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]

/-- **Lipschitz-bounded difference helper for Lemma 7.5.4.**
If `U, U', U₀, U₀', B, B₀` are random variables with `f` `K`-Lipschitz and `|f| ≤ 1`,
`|B| ≤ 1`, `|B₀| ≤ 1`, and `E [(f(U₀) - B₀)(f(U₀') - B₀)] = 0`, then
`|E [(f(U) - B)(f(U') - B)]| ≤ 2 * (K * √(E(U - U₀)²) + K * √(E(U' - U₀')²) + 2 * √(E(B - B₀)²))`.
-/
private theorem abs_integral_mul_sub_le_of_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → ℝ} {K : NNReal} (hfK : LipschitzWith K f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {U U' U₀ U₀' B B₀ : Ω → ℝ}
    (hUm : Measurable U) (hU'm : Measurable U') (hU₀m : Measurable U₀) (hU₀'m : Measurable U₀')
    (hBm : Measurable B) (hB₀m : Measurable B₀)
    (hB : ∀ ω, 0 ≤ B ω ∧ B ω ≤ 1) (hB₀ : ∀ ω, 0 ≤ B₀ ω ∧ B₀ ω ≤ 1)
    (hzero : ∫ ω, (f (U₀ ω) - B₀ ω) * (f (U₀' ω) - B₀ ω) ∂P = 0)
    {ε₁ ε₂ ε₃ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hε₃ : 0 ≤ ε₃)
    (h1 : ∫ ω, (U ω - U₀ ω) ^ 2 ∂P ≤ ε₁)
    (h2 : ∫ ω, (U' ω - U₀' ω) ^ 2 ∂P ≤ ε₂)
    (h3 : ∫ ω, (B ω - B₀ ω) ^ 2 ∂P ≤ ε₃)
    (hint1 : Integrable (fun ω => (U ω - U₀ ω) ^ 2) P)
    (hint2 : Integrable (fun ω => (U' ω - U₀' ω) ^ 2) P) :
    |∫ ω, (f (U ω) - B ω) * (f (U' ω) - B ω) ∂P| ≤
      K * Real.sqrt ε₁ + K * Real.sqrt ε₂ + 2 * Real.sqrt ε₃ := by
  have hfm : Measurable f := hfK.continuous.measurable
  have hbd : ∀ (X Y : Ω → ℝ), (∀ ω, 0 ≤ X ω ∧ X ω ≤ 1) → (∀ ω, 0 ≤ Y ω ∧ Y ω ≤ 1) →
      ∀ ω, |X ω - Y ω| ≤ 1 := fun X Y hX hY ω =>
    abs_sub_le_iff.2 ⟨by linarith [(hX ω).2, (hY ω).1], by linarith [(hX ω).1, (hY ω).2]⟩
  have hL1_of_L2 : ∀ {G : Ω → ℝ} {ε : ℝ}, Measurable G → 0 ≤ ε →
      Integrable (fun ω => G ω ^ 2) P → (∫ ω, G ω ^ 2 ∂P ≤ ε) →
      ∫ ω, |G ω| ∂P ≤ Real.sqrt ε := by
    intro G ε hGm hε hG2 hle
    have hG1 : Integrable (fun ω => |G ω|) P :=
      (memLp_two_iff_integrable_sq hGm.aestronglyMeasurable |>.2 hG2 |>.integrable one_le_two).abs
    have hpow : (∫⁻ ω, ENNReal.ofReal |G ω| ∂P) ^ 2 ≤ ENNReal.ofReal ε := by
      refine (pow_lintegral_le_lintegral_pow
        (f := fun ω => ENNReal.ofReal |G ω|)
        (continuous_abs.measurable.comp hGm).ennreal_ofReal.aemeasurable two_ne_zero).trans ?_
      simp_rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [← ofReal_integral_eq_lintegral_ofReal hG2 (Eventually.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hle
    have hsqrt : ENNReal.ofReal (Real.sqrt ε) ^ 2 = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hε]
    rw [← hsqrt] at hpow
    have hle' := (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hpow
    rw [← ofReal_integral_eq_lintegral_ofReal hG1 (Eventually.of_forall fun _ =>
      abs_nonneg _)] at hle'
    exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 hle'
  have hint3 : Integrable (fun ω => (B ω - B₀ ω) ^ 2) P :=
    Integrable.of_bound ((hBm.sub hB₀m).pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (sq_le_one_iff_abs_le_one _).2 (hbd B B₀ hB hB₀ ω))
  have hL1_1 : ∫ ω, |U ω - U₀ ω| ∂P ≤ Real.sqrt ε₁ := hL1_of_L2 (hUm.sub hU₀m) hε₁ hint1 h1
  have hL1_2 : ∫ ω, |U' ω - U₀' ω| ∂P ≤ Real.sqrt ε₂ := hL1_of_L2 (hU'm.sub hU₀'m) hε₂ hint2 h2
  have hL1_3 : ∫ ω, |B ω - B₀ ω| ∂P ≤ Real.sqrt ε₃ := hL1_of_L2 (hBm.sub hB₀m) hε₃ hint3 h3
  have hint_lhs : Integrable (fun ω => (f (U ω) - B ω) * (f (U' ω) - B ω)) P :=
    Integrable.of_bound (((hfm.comp hUm).sub hBm).mul
      ((hfm.comp hU'm).sub hBm)).aestronglyMeasurable
      1 (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hbd (f ∘ U) B (fun x => hf01 _) hB ω)
          (hbd (f ∘ U') B (fun x => hf01 _) hB ω) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1))
  have hint_rhs : Integrable (fun ω => (f (U₀ ω) - B₀ ω) * (f (U₀' ω) - B₀ ω)) P :=
    Integrable.of_bound
      (((hfm.comp hU₀m).sub hB₀m).mul ((hfm.comp hU₀'m).sub hB₀m)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hbd (f ∘ U₀) B₀ (fun x => hf01 _) hB₀ ω)
          (hbd (f ∘ U₀') B₀ (fun x => hf01 _) hB₀ ω) (abs_nonneg _) zero_le_one).trans_eq
          (mul_one 1))
  have hdiff_eq : ∫ ω, (f (U ω) - B ω) * (f (U' ω) - B ω) ∂P =
      ∫ ω, ((f (U ω) - B ω) * (f (U' ω) - B ω) - (f (U₀ ω) - B₀ ω) * (f (U₀' ω) - B₀ ω)) ∂P := by
    rw [integral_sub hint_lhs hint_rhs, hzero, sub_zero]
  rw [hdiff_eq]
  have hpt : ∀ ω, |(f (U ω) - B ω) * (f (U' ω) - B ω) -
      (f (U₀ ω) - B₀ ω) * (f (U₀' ω) - B₀ ω)| ≤
      K * |U ω - U₀ ω| + K * |U' ω - U₀' ω| + 2 * |B ω - B₀ ω| := fun ω => by
    have hsplit : (f (U ω) - B ω) * (f (U' ω) - B ω) - (f (U₀ ω) - B₀ ω) * (f (U₀' ω) - B₀ ω) =
        ((f (U ω) - f (U₀ ω)) - (B ω - B₀ ω)) * (f (U' ω) - B ω) +
        (f (U₀ ω) - B₀ ω) * ((f (U' ω) - f (U₀' ω)) - (B ω - B₀ ω)) := by ring
    rw [hsplit]
    have hA : |f (U' ω) - B ω| ≤ 1 := hbd (f ∘ U') B (fun x => hf01 _) hB ω
    have hB' : |f (U₀ ω) - B₀ ω| ≤ 1 := hbd (f ∘ U₀) B₀ (fun x => hf01 _) hB₀ ω
    have hLip1 : |f (U ω) - f (U₀ ω)| ≤ K * |U ω - U₀ ω| := by
      simpa [Real.dist_eq] using hfK.dist_le_mul (U ω) (U₀ ω)
    have hLip2 : |f (U' ω) - f (U₀' ω)| ≤ K * |U' ω - U₀' ω| := by
      simpa [Real.dist_eq] using hfK.dist_le_mul (U' ω) (U₀' ω)
    calc |((f (U ω) - f (U₀ ω)) - (B ω - B₀ ω)) * (f (U' ω) - B ω) +
          (f (U₀ ω) - B₀ ω) * ((f (U' ω) - f (U₀' ω)) - (B ω - B₀ ω))|
        ≤ |((f (U ω) - f (U₀ ω)) - (B ω - B₀ ω)) * (f (U' ω) - B ω)| +
          |(f (U₀ ω) - B₀ ω) * ((f (U' ω) - f (U₀' ω)) - (B ω - B₀ ω))| := abs_add_le _ _
      _ = |((f (U ω) - f (U₀ ω)) - (B ω - B₀ ω))| * |f (U' ω) - B ω| +
          |f (U₀ ω) - B₀ ω| * |((f (U' ω) - f (U₀' ω)) - (B ω - B₀ ω))| := by
          rw [abs_mul, abs_mul]
      _ ≤ |((f (U ω) - f (U₀ ω)) - (B ω - B₀ ω))| * 1 +
          1 * |((f (U' ω) - f (U₀' ω)) - (B ω - B₀ ω))| :=
          add_le_add (mul_le_mul_of_nonneg_left hA (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hB' (abs_nonneg _))
      _ ≤ (|f (U ω) - f (U₀ ω)| + |B ω - B₀ ω|) + (|f (U' ω) - f (U₀' ω)| + |B ω - B₀ ω|) := by
          rw [mul_one, one_mul]
          exact add_le_add (abs_sub _ _) (abs_sub _ _)
      _ ≤ K * |U ω - U₀ ω| + K * |U' ω - U₀' ω| + 2 * |B ω - B₀ ω| := by linarith
  have hint_abs1 : Integrable (fun ω => |U ω - U₀ ω|) P :=
    (memLp_two_iff_integrable_sq (hUm.sub hU₀m).aestronglyMeasurable |>.2 hint1
      |>.integrable one_le_two).abs
  have hint_abs2 : Integrable (fun ω => |U' ω - U₀' ω|) P :=
    (memLp_two_iff_integrable_sq (hU'm.sub hU₀'m).aestronglyMeasurable |>.2 hint2
      |>.integrable one_le_two).abs
  have hint_abs3 : Integrable (fun ω => |B ω - B₀ ω|) P :=
    (memLp_two_iff_integrable_sq (hBm.sub hB₀m).aestronglyMeasurable |>.2 hint3
      |>.integrable one_le_two).abs
  calc |∫ ω, ((f (U ω) - B ω) * (f (U' ω) - B ω) - (f (U₀ ω) - B₀ ω) * (f (U₀' ω) - B₀ ω)) ∂P|
      ≤ ∫ ω, |(f (U ω) - B ω) * (f (U' ω) - B ω) - (f (U₀ ω) - B₀ ω) * (f (U₀' ω) - B₀ ω)| ∂P :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, (K * |U ω - U₀ ω| + K * |U' ω - U₀' ω| + 2 * |B ω - B₀ ω|) ∂P :=
        integral_mono (hint_lhs.sub hint_rhs).abs
          (((hint_abs1.const_mul (K : ℝ)).add (hint_abs2.const_mul (K : ℝ))).add
            (hint_abs3.const_mul 2)) hpt
    _ = K * (∫ ω, |U ω - U₀ ω| ∂P) + K * (∫ ω, |U' ω - U₀' ω| ∂P) +
          2 * (∫ ω, |B ω - B₀ ω| ∂P) := by
        have h12 : Integrable (fun ω => (K : ℝ) * |U ω - U₀ ω| + (K : ℝ) * |U' ω - U₀' ω|) P :=
          (hint_abs1.const_mul (K : ℝ)).add (hint_abs2.const_mul (K : ℝ))
        rw [integral_add h12 (hint_abs3.const_mul 2),
          integral_add (hint_abs1.const_mul (K : ℝ)) (hint_abs2.const_mul (K : ℝ)),
          integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ K * Real.sqrt ε₁ + K * Real.sqrt ε₂ + 2 * Real.sqrt ε₃ := by
        gcongr

omit [DecidableEq ι] in
/-- **Two-column independence factorization for an i.i.d. matrix.**
If `j₁ ≠ j₂` are distinct columns and `G₁, G₂` depend on the matrix only through the columns
outside `{j₁, j₂}` plus column `j₁` (resp. column `j₂`), and `B₀` depends only on the columns
outside `{j₁, j₂}`, with `E_{c₁} G₁ = B₀` and `E_{c₂} G₂ = B₀`, then
`E [(G₁ - B₀)(G₂ - B₀)] = 0`. -/
private theorem integral_mul_sub_eq_zero_of_two_columns
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {j₁ j₂ : κ} (hj : j₁ ≠ j₂)
    {φ₁ φ₂ : (ι → κ → ℝ) → (ι → ℝ) → ℝ} {B₀ : (ι → κ → ℝ) → ℝ}
    (hφ₁m : Measurable (Function.uncurry φ₁)) (hφ₂m : Measurable (Function.uncurry φ₂))
    (hB₀m : Measurable B₀)
    (hφ₁bd : ∀ g c, |φ₁ g c| ≤ 1) (hφ₂bd : ∀ g c, |φ₂ g c| ≤ 1) (hB₀bd : ∀ g, |B₀ g| ≤ 1)
    (hφ₁_ind : ∀ (g : ι → κ → ℝ) (c₁ c₂ c : ι → ℝ),
      φ₁ (fun i => Function.update (Function.update (g i) j₁ (c₁ i)) j₂ (c₂ i)) c = φ₁ g c)
    (hφ₂_ind : ∀ (g : ι → κ → ℝ) (c₁ c₂ c : ι → ℝ),
      φ₂ (fun i => Function.update (Function.update (g i) j₁ (c₁ i)) j₂ (c₂ i)) c = φ₂ g c)
    (hB₀_ind : ∀ (g : ι → κ → ℝ) (c₁ c₂ : ι → ℝ),
      B₀ (fun i => Function.update (Function.update (g i) j₁ (c₁ i)) j₂ (c₂ i)) = B₀ g)
    (hmean₁ : ∀ g, ∫ c, φ₁ g c ∂(Measure.pi fun _ : ι => ρ) = B₀ g) :
    ∫ g, (φ₁ g (fun i => g i j₁) - B₀ g) * (φ₂ g (fun i => g i j₂) - B₀ g)
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) = 0 := by
  let P := Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ
  let Q := Measure.pi fun _ : ι => ρ
  let H : (ι → κ → ℝ) → ℝ := fun g =>
    (φ₁ g (fun i => g i j₁) - B₀ g) * (φ₂ g (fun i => g i j₂) - B₀ g)
  have hHm : Measurable H :=
    ((hφ₁m.comp (measurable_id.prodMk (measurable_pi_iff.2 fun i =>
      (measurable_pi_apply j₁).comp (measurable_pi_apply i)))).sub hB₀m).mul
      ((hφ₂m.comp (measurable_id.prodMk (measurable_pi_iff.2 fun i =>
        (measurable_pi_apply j₂).comp (measurable_pi_apply i)))).sub hB₀m)
  have hHint : Integrable H P := Integrable.of_bound hHm.aestronglyMeasurable 4
    (Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |φ₁ g (fun i => g i j₁) - B₀ g| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [hφ₁bd g (fun i => g i j₁), hB₀bd g])
      have h2 : |φ₂ g (fun i => g i j₂) - B₀ g| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [hφ₂bd g (fun i => g i j₂), hB₀bd g])
      exact (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num))
  -- Resample column j₁ using measurePreserving_pi_pi_update_column
  have hmp₁ := measurePreserving_pi_pi_update_column (ι := ι) (κ := κ) ρ j₁
  let U₁ : (ι → κ → ℝ) × (ι → ℝ) → (ι → κ → ℝ) := fun z i => Function.update (z.1 i) j₁ (z.2 i)
  have hU₁_int : Integrable (fun z => H (U₁ z)) (P.prod Q) :=
    hmp₁.integrable_comp_of_integrable hHint
  change ∫ g, H g ∂P = 0
  have hcomp : ∫ z, H (U₁ z) ∂(P.prod Q) = ∫ g, H g ∂P := by
    rw [← integral_map hmp₁.measurable.aemeasurable
      (by rw [hmp₁.map_eq]; exact hHint.aestronglyMeasurable), hmp₁.map_eq]
  rw [← hcomp, integral_prod _ hU₁_int]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun g => ?_)
  have hU₁_eq : ∀ c : ι → ℝ, H (U₁ (g, c)) =
      (φ₁ g c - B₀ g) * (φ₂ g (fun i => g i j₂) - B₀ g) := fun c => by
    have hg_eq : ∀ g' : ι → κ → ℝ, U₁ (g', c) =
        fun i => Function.update (Function.update (g' i) j₁ (c i)) j₂ (g' i j₂) := fun g' => by
      ext i k
      by_cases hk2 : k = j₂
      · subst hk2; simp [U₁, hj.symm]
      · simp [U₁, hk2]
    dsimp only [H]
    rw [hg_eq g, hφ₁_ind g c (fun i => g i j₂), hφ₂_ind g c (fun i => g i j₂),
      hB₀_ind g c (fun i => g i j₂)]
    have hc1 : (fun i => Function.update (Function.update (g i) j₁ (c i)) j₂ (g i j₂) j₁) = c := by
      ext i; simp [hj]
    have hc2 : (fun i => Function.update (Function.update (g i) j₁ (c i)) j₂ (g i j₂) j₂) =
        fun i => g i j₂ := by
      ext i; simp
    rw [hc1, hc2]
  simp_rw [hU₁_eq]
  have hint_φ₁ : Integrable (fun c : ι → ℝ => φ₁ g c) Q :=
    Integrable.of_bound (hφ₁m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (Eventually.of_forall fun c => by rw [Real.norm_eq_abs]; exact hφ₁bd g c)
  rw [integral_mul_const, integral_sub hint_φ₁ (integrable_const _), hmean₁ g, integral_const]
  simp

omit [DecidableEq κ] in
/-- **Two-row independence factorization for an i.i.d. matrix.**
Symmetric to `integral_mul_sub_eq_zero_of_two_columns`, resampling row `i₁`. -/
private theorem integral_mul_sub_eq_zero_of_two_rows
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {i₁ i₂ : ι} (hi : i₁ ≠ i₂)
    {φ₁ φ₂ : (ι → κ → ℝ) → (κ → ℝ) → ℝ} {B₀ : (ι → κ → ℝ) → ℝ}
    (hφ₁m : Measurable (Function.uncurry φ₁)) (hφ₂m : Measurable (Function.uncurry φ₂))
    (hB₀m : Measurable B₀)
    (hφ₁bd : ∀ g r, |φ₁ g r| ≤ 1) (hφ₂bd : ∀ g r, |φ₂ g r| ≤ 1) (hB₀bd : ∀ g, |B₀ g| ≤ 1)
    (hφ₁_ind : ∀ g r₁ r₂ r,
      φ₁ (Function.update (Function.update g i₁ r₁) i₂ r₂) r = φ₁ g r)
    (hφ₂_ind : ∀ g r₁ r₂ r,
      φ₂ (Function.update (Function.update g i₁ r₁) i₂ r₂) r = φ₂ g r)
    (hB₀_ind : ∀ g r₁ r₂,
      B₀ (Function.update (Function.update g i₁ r₁) i₂ r₂) = B₀ g)
    (hmean₁ : ∀ g, ∫ r, φ₁ g r ∂(Measure.pi fun _ : κ => ρ) = B₀ g) :
    ∫ g, (φ₁ g (g i₁) - B₀ g) * (φ₂ g (g i₂) - B₀ g)
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) = 0 := by
  let P := Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ
  let Q := Measure.pi fun _ : κ => ρ
  let H : (ι → κ → ℝ) → ℝ := fun g => (φ₁ g (g i₁) - B₀ g) * (φ₂ g (g i₂) - B₀ g)
  have hHm : Measurable H :=
    ((hφ₁m.comp (measurable_id.prodMk (measurable_pi_apply i₁))).sub hB₀m).mul
      ((hφ₂m.comp (measurable_id.prodMk (measurable_pi_apply i₂))).sub hB₀m)
  have hHint : Integrable H P := Integrable.of_bound hHm.aestronglyMeasurable 4
    (Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |φ₁ g (g i₁) - B₀ g| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [hφ₁bd g (g i₁), hB₀bd g])
      have h2 : |φ₂ g (g i₂) - B₀ g| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [hφ₂bd g (g i₂), hB₀bd g])
      exact (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num))
  have hmp₁ := measurePreserving_update_pi (fun _ : ι => Q) i₁
  have hU₁_int : Integrable (fun z : (ι → κ → ℝ) × (κ → ℝ) => H (Function.update z.1 i₁ z.2))
      (P.prod Q) := hmp₁.integrable_comp_of_integrable hHint
  change ∫ g, H g ∂P = 0
  have hcomp : ∫ z : (ι → κ → ℝ) × (κ → ℝ), H (Function.update z.1 i₁ z.2) ∂(P.prod Q) =
      ∫ g, H g ∂P := by
    rw [← integral_map hmp₁.measurable.aemeasurable
      (by rw [hmp₁.map_eq]; exact hHint.aestronglyMeasurable), hmp₁.map_eq]
  rw [← hcomp, integral_prod _ hU₁_int]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun g => ?_)
  have hU₁_eq : ∀ r : κ → ℝ, H (Function.update g i₁ r) =
      (φ₁ g r - B₀ g) * (φ₂ g (g i₂) - B₀ g) := fun r => by
    have hg_eq : Function.update g i₁ r =
        Function.update (Function.update g i₁ r) i₂ (g i₂) := by
      ext i k
      by_cases hi2 : i = i₂
      · subst hi2; simp [hi.symm]
      · simp [hi2]
    dsimp only [H]
    rw [hg_eq, hφ₁_ind g r (g i₂), hφ₂_ind g r (g i₂), hB₀_ind g r (g i₂)]
    simp [hi]
  simp_rw [hU₁_eq]
  have hint_φ₁ : Integrable (fun r : κ → ℝ => φ₁ g r) Q :=
    Integrable.of_bound (hφ₁m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (Eventually.of_forall fun r => by rw [Real.norm_eq_abs]; exact hφ₁bd g r)
  rw [integral_mul_const, integral_sub hint_φ₁ (integrable_const _), hmean₁ g, integral_const]
  simp

/-- **Empirical-square variance expansion by exchangeability.**
For an exchangeable family `X : κ → Ω → ℝ` and a random variable `B : Ω → ℝ` invariant under
permuting the indices (or more simply, such that all diagonal terms `E(X j - B)²` are equal and
all off-diagonal terms `E(X j₁ - B)(X j₂ - B)` are equal),
`E (|T|⁻¹ ∑_{j ∈ T} X j - B)² = |T|⁻¹ E (X j₁ - B)² + (1 - |T|⁻¹) E (X j₁ - B)(X j₂ - B)`. -/
private theorem integral_sq_avg_sub_eq {Ω α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : Finset α} {j₁ j₂ : α}
    (hj₁ : j₁ ∈ T)
    {X : α → Ω → ℝ} {B : Ω → ℝ}
    (hint : ∀ j ∈ T, ∀ j' ∈ T, Integrable (fun ω => (X j ω - B ω) * (X j' ω - B ω)) P)
    (hdiag : ∀ j ∈ T, ∫ ω, (X j ω - B ω) ^ 2 ∂P = ∫ ω, (X j₁ ω - B ω) ^ 2 ∂P)
    (hoff : ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' →
      ∫ ω, (X j ω - B ω) * (X j' ω - B ω) ∂P =
        ∫ ω, (X j₁ ω - B ω) * (X j₂ ω - B ω) ∂P) :
    ∫ ω, ((#T : ℝ)⁻¹ * ∑ j ∈ T, X j ω - B ω) ^ 2 ∂P =
      (#T : ℝ)⁻¹ * ∫ ω, (X j₁ ω - B ω) ^ 2 ∂P +
        ((#T : ℝ) - 1) / (#T : ℝ) * ∫ ω, (X j₁ ω - B ω) * (X j₂ ω - B ω) ∂P := by
  classical
  have hTpos : (0 : ℝ) < #T := Nat.cast_pos.2 (card_pos.2 ⟨j₁, hj₁⟩)
  have hrewrite : ∀ ω, ((#T : ℝ)⁻¹ * ∑ j ∈ T, X j ω - B ω) ^ 2 =
      (#T : ℝ)⁻¹ ^ 2 * ∑ j ∈ T, ∑ j' ∈ T, (X j ω - B ω) * (X j' ω - B ω) := fun ω => by
    have havg : (#T : ℝ)⁻¹ * ∑ j ∈ T, X j ω - B ω = (#T : ℝ)⁻¹ * ∑ j ∈ T, (X j ω - B ω) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sub, ← mul_assoc,
        inv_mul_cancel₀ hTpos.ne', one_mul]
    rw [havg, mul_pow, sq (∑ j ∈ T, (X j ω - B ω)), sum_mul_sum]
  simp_rw [hrewrite]
  rw [integral_const_mul, integral_finsetSum T fun j hj =>
    integrable_finsetSum T fun j' hj' => hint j hj j' hj']
  have hinner : ∀ j ∈ T, ∫ ω, ∑ j' ∈ T, (X j ω - B ω) * (X j' ω - B ω) ∂P =
      ∫ ω, (X j₁ ω - B ω) ^ 2 ∂P +
        ((#T : ℝ) - 1) * ∫ ω, (X j₁ ω - B ω) * (X j₂ ω - B ω) ∂P := fun j hj => by
    rw [integral_finsetSum T fun j' hj' => hint j hj j' hj', ← add_sum_erase _ _ hj]
    have hd : ∫ ω, (X j ω - B ω) * (X j ω - B ω) ∂P = ∫ ω, (X j₁ ω - B ω) ^ 2 ∂P := by
      simp_rw [← sq]; exact hdiag j hj
    have ho : ∑ j' ∈ T.erase j, ∫ ω, (X j ω - B ω) * (X j' ω - B ω) ∂P =
        ((#T : ℝ) - 1) * ∫ ω, (X j₁ ω - B ω) * (X j₂ ω - B ω) ∂P := by
      rw [sum_congr rfl fun j' hj' =>
        hoff j hj j' (mem_of_mem_erase hj') (ne_of_mem_erase hj').symm,
        sum_const, nsmul_eq_mul, card_erase_of_mem hj,
        Nat.cast_sub (card_pos.2 ⟨j, hj⟩), Nat.cast_one]
    rw [hd, ho]
  rw [sum_congr rfl hinner, sum_const, nsmul_eq_mul]
  field_simp

omit [DecidableEq ι] [DecidableEq κ] in
/-- Helper: given two random row-ratio vectors `w₁, w₂` on `S`, integrating the squared difference
of `c ↦ (1 + ∑_{k ∈ S} c k * w k)⁻¹` over an independent fresh column `c` with uniform-cost weights
bounds the expectation by `2 |S|² / γ² * δ` whenever `E (w₁ k - w₂ k)² ≤ δ` for every `k ∈ S`. -/
private theorem integral_integral_sq_inv_one_add_sub_le_uniformCost {γ : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} (hS : S.Nonempty) (hβ : γ ≤ 2 * S.card)
    (w₁ w₂ : (ι → κ → ℝ) → ι → ℝ)
    (hm₁ : ∀ k ∈ S, Measurable (fun a => w₁ a k)) (hm₂ : ∀ k ∈ S, Measurable (fun a => w₂ a k))
    (hnn : ∀ᵐ a ∂weightMatrixLaw[ι, κ, γ], ∀ k ∈ S, 0 ≤ w₁ a k ∧ 0 ≤ w₂ a k)
    {δ : ℝ} (hδ : ∀ k ∈ S, ∫ a, (w₁ a k - w₂ a k) ^ 2 ∂weightMatrixLaw[ι, κ, γ] ≤ δ)
    (hint_w : ∀ k ∈ S, Integrable (fun a => (w₁ a k - w₂ a k) ^ 2) weightMatrixLaw[ι, κ, γ]) :
    let P := weightMatrixLaw[ι, κ, γ]
    let Q := Measure.pi fun _ : ι => weightLaw[γ]
    ∫ a, ∫ c, ((1 + ∑ k ∈ S, c k * w₁ a k)⁻¹ - (1 + ∑ k ∈ S, c k * w₂ a k)⁻¹) ^ 2 ∂Q ∂P ≤
      2 * (S.card : ℝ) ^ 2 / γ ^ 2 * δ := by
  intro P Q
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hSR : (0 : ℝ) < S.card := Nat.cast_pos.2 (card_pos.2 hS)
  let _ : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul γ
  let F_u (w : ι → ℝ) (c : ι → ℝ) : ℝ := (1 + ∑ k ∈ S, c k * w k)⁻¹
  have h01 : ∀ᵐ t ∂weightLaw[γ], t ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => ⟨(exp_pos (-γ)).le.trans ht.1, ht.2⟩
  have hinner : ∀ᵐ a ∂P, ∫ c, (F_u (w₁ a) c - F_u (w₂ a) c) ^ 2 ∂Q ≤
      2 * (S.card : ℝ) / γ ^ 2 * ∑ k ∈ S, (w₁ a k - w₂ a k) ^ 2 := by
    filter_upwards [hnn] with a ha
    have : Nonempty {k // k ∈ S} := ⟨⟨hS.choose, hS.choose_spec⟩⟩
    let QS := Measure.pi fun _ : {k // k ∈ S} => weightLaw[γ]
    have hmpS : MeasurePreserving (fun (c : ι → ℝ) (k : {k // k ∈ S}) => c k.1) Q QS :=
      measurePreserving_pi_comp_injective weightLaw[γ] Subtype.val_injective
    let G (v : {k // k ∈ S} → ℝ) : ℝ :=
      ((1 + ∑ k : {k // k ∈ S}, v k * w₁ a k.1)⁻¹ -
        (1 + ∑ k : {k // k ∈ S}, v k * w₂ a k.1)⁻¹) ^ 2
    have hG_eq : ∀ c : ι → ℝ, (F_u (w₁ a) c - F_u (w₂ a) c) ^ 2 = G (fun k => c k.1) := fun c => by
      simp only [F_u, G]
      rw [Finset.sum_coe_sort S (fun k => c k * w₁ a k),
        Finset.sum_coe_sort S (fun k => c k * w₂ a k)]
    have hG_meas : Measurable G := by fun_prop
    have hG_int : Integrable G QS := by
      refine Integrable.of_bound hG_meas.aestronglyMeasurable 1 ?_
      filter_upwards [ae_forall_mem_Icc_pi (ι := {k // k ∈ S}) h01] with v hv
      have hA : 0 ≤ ∑ k : {k // k ∈ S}, v k * w₁ a k.1 :=
        sum_nonneg fun k _ => mul_nonneg (hv k).1 (ha k.1 k.2).1
      have hB' : 0 ≤ ∑ k : {k // k ∈ S}, v k * w₂ a k.1 :=
        sum_nonneg fun k _ => mul_nonneg (hv k).1 (ha k.1 k.2).2
      have h1 : 0 ≤ (1 + ∑ k : {k // k ∈ S}, v k * w₁ a k.1)⁻¹ := by positivity
      have h2 : (1 + ∑ k : {k // k ∈ S}, v k * w₁ a k.1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith)
      have h3 : 0 ≤ (1 + ∑ k : {k // k ∈ S}, v k * w₂ a k.1)⁻¹ := by positivity
      have h4 : (1 + ∑ k : {k // k ∈ S}, v k * w₂ a k.1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith
    simp_rw [hG_eq]
    have hcomp : ∫ c, G (fun k => c k.1) ∂Q = ∫ v, G v ∂QS := by
      rw [← integral_map hmpS.measurable.aemeasurable
        (by rw [hmpS.map_eq]; exact hG_int.aestronglyMeasurable), hmpS.map_eq]
    rw [hcomp]
    have hlin : ∫⁻ v, edist ((1 + ∑ k : {k // k ∈ S}, v k * w₁ a k.1)⁻¹)
          ((1 + ∑ k : {k // k ∈ S}, v k * w₂ a k.1)⁻¹) ^ 2 ∂QS ≤
        ENNReal.ofReal (2 * (Fintype.card {k // k ∈ S} : ℝ) ^ 2 / γ ^ 2) *
          ((Fintype.card {k // k ∈ S} : ℝ≥0∞)⁻¹ *
            ∑ k : {k // k ∈ S}, edist (w₁ a k.1) (w₂ a k.1) ^ 2) :=
      lintegral_edist_sq_inv_one_add_le_uniformCost (ι := {k // k ∈ S}) hγ
        (by simpa [Fintype.card_coe] using hβ)
        (w := fun k => w₁ a k.1) (w' := fun k => w₂ a k.1)
        (fun k => (ha k.1 k.2).1) (fun k => (ha k.1 k.2).2)
    have hLHS' : ∫⁻ v, edist ((1 + ∑ k : {k // k ∈ S}, v k * w₁ a k.1)⁻¹)
          ((1 + ∑ k : {k // k ∈ S}, v k * w₂ a k.1)⁻¹) ^ 2 ∂QS =
        ENNReal.ofReal (∫ v, G v ∂QS) := by
      rw [ofReal_integral_eq_lintegral_ofReal hG_int (Eventually.of_forall fun _ => sq_nonneg _)]
      refine lintegral_congr fun v => ?_
      rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have hRHS' : ENNReal.ofReal (2 * (Fintype.card {k // k ∈ S} : ℝ) ^ 2 / γ ^ 2) *
          ((Fintype.card {k // k ∈ S} : ℝ≥0∞)⁻¹ *
            ∑ k : {k // k ∈ S}, edist (w₁ a k.1) (w₂ a k.1) ^ 2) =
        ENNReal.ofReal (2 * (S.card : ℝ) / γ ^ 2 * ∑ k ∈ S, (w₁ a k - w₂ a k) ^ 2) := by
      have hsum_eq : ∑ k : {k // k ∈ S}, edist (w₁ a k.1) (w₂ a k.1) ^ 2 =
          ENNReal.ofReal (∑ k ∈ S, (w₁ a k - w₂ a k) ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
          ← Finset.sum_coe_sort S (fun k => ENNReal.ofReal ((w₁ a k - w₂ a k) ^ 2))]
        refine sum_congr rfl fun k _ => ?_
        rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [hsum_eq, Fintype.card_coe, ← ENNReal.ofReal_natCast S.card,
        ← ENNReal.ofReal_inv_of_pos hSR, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
    rw [hLHS', hRHS'] at hlin
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hlin
  have hmeas_int : Measurable (fun a => ∫ c, (F_u (w₁ a) c - F_u (w₂ a) c) ^ 2 ∂Q) := by
    have hm : Measurable (fun p : (ι → κ → ℝ) × (ι → ℝ) =>
      (F_u (w₁ p.1) p.2 - F_u (w₂ p.1) p.2) ^ 2) := by
      have h1 : Measurable (fun p : (ι → κ → ℝ) × (ι → ℝ) => 1 + ∑ k ∈ S, p.2 k * w₁ p.1 k) :=
        measurable_const.add (Finset.measurable_sum S fun k hk =>
          ((measurable_pi_apply k).comp measurable_snd).mul ((hm₁ k hk).comp measurable_fst))
      have h2 : Measurable (fun p : (ι → κ → ℝ) × (ι → ℝ) => 1 + ∑ k ∈ S, p.2 k * w₂ p.1 k) :=
        measurable_const.add (Finset.measurable_sum S fun k hk =>
          ((measurable_pi_apply k).comp measurable_snd).mul ((hm₂ k hk).comp measurable_fst))
      exact (h1.inv.sub h2.inv).pow_const 2
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hint_lhs : Integrable (fun a => ∫ c, (F_u (w₁ a) c - F_u (w₂ a) c) ^ 2 ∂Q) P := by
    refine Integrable.of_bound hmeas_int.aestronglyMeasurable 1 (hnn.mono fun a ha => ?_)
    have h0 : 0 ≤ ∫ c, (F_u (w₁ a) c - F_u (w₂ a) c) ^ 2 ∂Q :=
      integral_nonneg fun _ => sq_nonneg _
    have hle1 : ∫ c, (F_u (w₁ a) c - F_u (w₂ a) c) ^ 2 ∂Q ≤ 1 := by
      calc ∫ c, (F_u (w₁ a) c - F_u (w₂ a) c) ^ 2 ∂Q ≤ ∫ _ : ι → ℝ, (1 : ℝ) ∂Q := by
            refine integral_mono_ae ?_ (integrable_const 1)
              ((ae_forall_mem_Icc_pi (ι := ι) h01).mono fun c hc => ?_)
            · have hm_c : Measurable (fun c : ι → ℝ => (F_u (w₁ a) c - F_u (w₂ a) c) ^ 2) := by
                have h1 : Measurable (fun c : ι → ℝ => 1 + ∑ k ∈ S, c k * w₁ a k) :=
                  measurable_const.add (Finset.measurable_sum S fun k _ =>
                    (measurable_pi_apply k).mul_const _)
                have h2 : Measurable (fun c : ι → ℝ => 1 + ∑ k ∈ S, c k * w₂ a k) :=
                  measurable_const.add (Finset.measurable_sum S fun k _ =>
                    (measurable_pi_apply k).mul_const _)
                exact (h1.inv.sub h2.inv).pow_const 2
              refine Integrable.of_bound hm_c.aestronglyMeasurable 1
                ((ae_forall_mem_Icc_pi (ι := ι) h01).mono fun c hc => ?_)
              have hA : 0 ≤ ∑ k ∈ S, c k * w₁ a k :=
                sum_nonneg fun k hk => mul_nonneg (hc k).1 (ha k hk).1
              have hB' : 0 ≤ ∑ k ∈ S, c k * w₂ a k :=
                sum_nonneg fun k hk => mul_nonneg (hc k).1 (ha k hk).2
              have h1 : 0 ≤ F_u (w₁ a) c := inv_nonneg.2 (by linarith)
              have h2 : F_u (w₁ a) c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
              have h3 : 0 ≤ F_u (w₂ a) c := inv_nonneg.2 (by linarith)
              have h4 : F_u (w₂ a) c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith
            · have hA : 0 ≤ ∑ k ∈ S, c k * w₁ a k :=
              sum_nonneg fun k hk => mul_nonneg (hc k).1 (ha k hk).1
              have hB' : 0 ≤ ∑ k ∈ S, c k * w₂ a k :=
                sum_nonneg fun k hk => mul_nonneg (hc k).1 (ha k hk).2
              have h1 : 0 ≤ F_u (w₁ a) c := inv_nonneg.2 (by linarith)
              have h2 : F_u (w₁ a) c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
              have h3 : 0 ≤ F_u (w₂ a) c := inv_nonneg.2 (by linarith)
              have h4 : F_u (w₂ a) c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
              nlinarith
        _ = 1 := by simp
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hle1
  calc ∫ a, ∫ c, (F_u (w₁ a) c - F_u (w₂ a) c) ^ 2 ∂Q ∂P
      ≤ ∫ a, (2 * (S.card : ℝ) / γ ^ 2 * ∑ k ∈ S, (w₁ a k - w₂ a k) ^ 2) ∂P :=
        integral_mono_ae hint_lhs ((integrable_finsetSum S hint_w).const_mul _) hinner
    _ = 2 * (S.card : ℝ) / γ ^ 2 * ∑ k ∈ S, ∫ a, (w₁ a k - w₂ a k) ^ 2 ∂P := by
        rw [integral_const_mul, integral_finsetSum S hint_w]
    _ ≤ 2 * (S.card : ℝ) / γ ^ 2 * ∑ _k ∈ S, δ :=
        mul_le_mul_of_nonneg_left (sum_le_sum hδ) (by positivity)
    _ = 2 * (S.card : ℝ) ^ 2 / γ ^ 2 * δ := by
        rw [sum_const, nsmul_eq_mul]; ring

/-- **Quantitative Lemma 7.5.4 for column ratios `u`.**
For `γ ≥ 1`, `γ ≤ 2 |S|`, `s + 2 ≤ |T| - 2 - (|S| - 1)`, `24 γ ≤ s`, distinct columns
`j₁, j₂ ∈ T`, and any `K`-Lipschitz `f : ℝ → ℝ` with values in `[0, 1]`,
`|E [(f(u(j₁)) - ∫ f dμ̄) (f(u(j₂)) - ∫ f dμ̄)]| ≤ 4 K √(8 |S|² C_w / (γ² s))`. -/
theorem abs_integral_mul_sub_bar_u_le_uniformCost {γ s : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} {T : Finset κ} (hS : S.Nonempty) (hβ : γ ≤ 2 * S.card)
    (hs : s + 2 ≤ ((T.card - 2) - (S.card - 1) : ℕ)) (hγs : 24 * γ ≤ s)
    {j₁ j₂ : κ} (hj₁ : j₁ ∈ T) (hj₂ : j₂ ∈ T) (hj : j₁ ≠ j₂)
    {f : ℝ → ℝ} {K : NNReal} (hfK : LipschitzWith K f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    let P := weightMatrixLaw[ι, κ, γ]
    let Q := Measure.pi fun _ : ι => weightLaw[γ]
    let B (a : ι → κ → ℝ) : ℝ :=
      ∫ c, f ((1 + ∑ k ∈ S, c k * rowRatio[a](S, T, k))⁻¹) ∂Q
    let Cw := 6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6
    |∫ a, (f (colRatio[a](S, T, j₁)) - B a) * (f (colRatio[a](S, T, j₂)) - B a) ∂P| ≤
      (2 * K + 2 * K) * Real.sqrt (8 * (S.card : ℝ) ^ 2 / γ ^ 2 * (Cw / s)) := by
  intro P Q B Cw
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hs0 : 0 < s := by linarith
  have hSpos : 0 < S.card := card_pos.2 hS
  have hSR : (0 : ℝ) < S.card := Nat.cast_pos.2 hSpos
  let _ : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul γ
  have hT2_card : ((T.erase j₁).erase j₂).card = T.card - 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hj.symm, hj₂⟩), card_erase_of_mem hj₁]
    omega
  have hST2 : S.card ≤ ((T.erase j₁).erase j₂).card := by
    have hgap : 0 < (T.card - 2) - (S.card - 1) := by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero] at hs
      linarith
    rw [hT2_card]; omega
  set T₂ := (T.erase j₁).erase j₂
  -- Define U, U', U₀, U₀', B₀
  let F_u (w : ι → ℝ) (c : ι → ℝ) : ℝ := (1 + ∑ k ∈ S, c k * w k)⁻¹
  let wFull (a : ι → κ → ℝ) (k : ι) : ℝ := rowRatio[a](S, T, k)
  let wTwo (a : ι → κ → ℝ) (k : ι) : ℝ := rowRatio[a](S, T₂, k)
  let U (a : ι → κ → ℝ) : ℝ := colRatio[a](S, T, j₁)
  let U' (a : ι → κ → ℝ) : ℝ := colRatio[a](S, T, j₂)
  let U₀ (a : ι → κ → ℝ) : ℝ := F_u (wTwo a) (fun i => a i j₁)
  let U₀' (a : ι → κ → ℝ) : ℝ := F_u (wTwo a) (fun i => a i j₂)
  let B₀ (a : ι → κ → ℝ) : ℝ := ∫ c, f (F_u (wTwo a) c) ∂Q
  -- Step 1: E [(f(U₀) - B₀)(f(U₀') - B₀)] = 0 by two-column independence
  have hF_meas : Measurable (fun p : (ι → κ → ℝ) × (ι → ℝ) => f (F_u (wTwo p.1) p.2)) := by
    have hm1 : Measurable (fun p : (ι → κ → ℝ) × (ι → ℝ) =>
        1 + ∑ k ∈ S, p.2 k * rowRatio[p.1](S, T₂, k)) :=
      measurable_const.add (Finset.measurable_sum S fun k _ =>
        ((measurable_pi_apply k).comp measurable_snd).mul
          (((measurable_embeddingSum (S.erase k) T₂).div (measurable_embeddingSum S T₂)).comp
            measurable_fst))
    exact hfK.continuous.measurable.comp hm1.inv
  have hB₀_meas : Measurable B₀ := hF_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hB_meas : Measurable B := by
    have hm : Measurable (fun p : (ι → κ → ℝ) × (ι → ℝ) => f (F_u (wFull p.1) p.2)) := by
      have hm1 : Measurable (fun p : (ι → κ → ℝ) × (ι → ℝ) =>
          1 + ∑ k ∈ S, p.2 k * rowRatio[p.1](S, T, k)) :=
        measurable_const.add (Finset.measurable_sum S fun k _ =>
          ((measurable_pi_apply k).comp measurable_snd).mul
            (((measurable_embeddingSum (S.erase k) T).div (measurable_embeddingSum S T)).comp
              measurable_fst))
      exact hfK.continuous.measurable.comp hm1.inv
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hZ_ind : ∀ (A : Finset ι) (g : ι → κ → ℝ) (c₁ c₂ : ι → ℝ),
      Z[fun i => Function.update (Function.update (g i) j₁ (c₁ i)) j₂ (c₂ i)](A, T₂) =
        Z[g](A, T₂) := fun A g c₁ c₂ =>
    Finset.embeddingSum_congr (S := A) (T := T₂)
      (a := fun i => Function.update (Function.update (g i) j₁ (c₁ i)) j₂ (c₂ i)) (b := g)
      fun i _ j hjT₂ => by
        have hne2 : j ≠ j₂ := ne_of_mem_erase hjT₂
        have hne1 : j ≠ j₁ := ne_of_mem_erase (mem_of_mem_erase hjT₂)
        rw [Function.update_of_ne hne2, Function.update_of_ne hne1]
  have hwTwo_ind : ∀ (g : ι → κ → ℝ) (c₁ c₂ : ι → ℝ),
      wTwo (fun i => Function.update (Function.update (g i) j₁ (c₁ i)) j₂ (c₂ i)) = wTwo g :=
    fun g c₁ c₂ => funext fun k => by simp only [wTwo, hZ_ind]
  have hzero : ∫ a, (f (U₀ a) - B₀ a) * (f (U₀' a) - B₀ a) ∂P = 0 :=
    integral_mul_sub_eq_zero_of_two_columns (ρ := weightLaw[γ]) hj
      (φ₁ := fun g c => f (F_u (wTwo g) c)) (φ₂ := fun g c => f (F_u (wTwo g) c))
      hF_meas hF_meas hB₀_meas
      (fun g c => by rw [abs_of_nonneg (hf01 _).1]; exact (hf01 _).2)
      (fun g c => by rw [abs_of_nonneg (hf01 _).1]; exact (hf01 _).2)
      (fun g => by
        have h0 : 0 ≤ B₀ g := integral_nonneg fun c => (hf01 _).1
        have h1 : B₀ g ≤ 1 := by
          calc B₀ g ≤ ∫ _ : ι → ℝ, (1 : ℝ) ∂Q := integral_mono
                (Integrable.of_bound (hF_meas.comp
                  (measurable_const.prodMk measurable_id)).aestronglyMeasurable
                  1 (Eventually.of_forall fun c => by
                    rw [Real.norm_eq_abs, abs_of_nonneg (hf01 _).1]; exact (hf01 _).2))
                (integrable_const 1) (fun c => (hf01 _).2)
            _ = 1 := by simp
        rw [abs_of_nonneg h0]; exact h1)
      (fun g c₁ c₂ c => by simp only [hwTwo_ind])
      (fun g c₁ c₂ c => by simp only [hwTwo_ind])
      (fun g c₁ c₂ => by simp only [B₀, hwTwo_ind])
      (fun g => rfl)
  -- Step 2: Bound E (w_{S,T}(k) - w_{S,T₂}(k))² ≤ 4 Cw / s
  -- and E (w_{S,T-j₁}(k) - w_{S,T₂}(k))² ≤ Cw / s
  have hbound_w1 : ∀ k ∈ S, ∫ a, (rowRatio[a](S, T.erase j₁, k) - rowRatio[a](S, T₂, k)) ^ 2 ∂P ≤
      Cw / s := fun k hk => by
    have hj₂' : j₂ ∈ T.erase j₁ := mem_erase.2 ⟨hj.symm, hj₂⟩
    have hs' : s + 2 ≤ (((T.erase j₁).erase j₂).card - (S.erase k).card : ℕ) := by
      rwa [hT2_card, card_erase_of_mem hk]
    exact integral_sq_sub_cavityW_erase_le_uniformCost hγ hk hj₂' hs' hγs
  have hbound_w2 : ∀ k ∈ S, ∫ a, (rowRatio[a](S, T, k) - rowRatio[a](S, T.erase j₁, k)) ^ 2 ∂P ≤
      Cw / s := fun k hk => by
    have hs' : s + 2 ≤ ((T.erase j₁).card - (S.erase k).card : ℕ) := by
      have h1 : (T.erase j₁).card = T.card - 1 := card_erase_of_mem hj₁
      have h2 : (S.erase k).card = S.card - 1 := card_erase_of_mem hk
      have hle : ((T.card - 2) - (S.card - 1) : ℕ) ≤
        ((T.erase j₁).card - (S.erase k).card : ℕ) := by
        rw [h1, h2]; omega
      exact hs.trans (Nat.cast_le.2 hle)
    exact integral_sq_sub_cavityW_erase_le_uniformCost hγ hk hj₁ hs' hγs
  have hF_diff := integral_integral_sq_inv_one_add_sub_le_uniformCost (ι := ι) (κ := κ) hγ hS hβ
  -- Now derive the three L2 bounds for (U, U₀), (U', U₀'), and (B, B₀)
  have hae_pos : ∀ᵐ a ∂P, ∀ x y, exp (-γ) ≤ a x y :=
    ae_forall_forall_pi_pi (ι := ι) (κ :=
      κ) ((ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => ht.1)
  have hU_U₀ : ∫ a, (U a - U₀ a) ^ 2 ∂P ≤ 2 * (S.card : ℝ) ^ 2 / γ ^ 2 * (Cw / s) := by
    -- Resample column j₁: U(update_col a j₁ c) = F_u (w_{S,T-j₁} a) c a.e.
    have hmp₁ := measurePreserving_pi_pi_update_column (ι := ι) (κ := κ) weightLaw[γ] j₁
    let U₁ : (ι → κ → ℝ) × (ι → ℝ) → (ι → κ → ℝ) := fun z i => Function.update (z.1 i) j₁ (z.2 i)
    have hUm : Measurable (fun a => (U a - U₀ a) ^ 2) := by
      have hm1 : Measurable U :=
        (measurable_embeddingSum S (T.erase j₁)).div (measurable_embeddingSum S T)
      have hm2 : Measurable U₀ := by
        refine (measurable_const.add (Finset.measurable_sum S fun k _ => ?_)).inv
        have hkj : Measurable (fun a : ι → κ → ℝ => a k j₁) :=
          (measurable_pi_apply j₁).comp (measurable_pi_apply k)
        exact hkj.mul ((measurable_embeddingSum (S.erase k) T₂).div (measurable_embeddingSum S T₂))
      exact (hm1.sub hm2).pow_const 2
    have hUint : Integrable (fun a => (U a - U₀ a) ^ 2) P :=
      Integrable.of_bound hUm.aestronglyMeasurable 1 (hae_pos.mono fun a ha => by
        have ha0 : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y := fun
          x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le
        have h1 := embeddingSum_erase_div_nonneg (j := j₁) ha0
        have h2 := embeddingSum_erase_div_le_one (j := j₁) ha0
        have hA : 0 ≤ ∑ k ∈ S, a k j₁ * wTwo a k := sum_nonneg fun k _ =>
          mul_nonneg ((exp_pos (-γ)).trans_le (ha k j₁)).le
            (div_nonneg (Finset.embeddingSum_nonneg fun x _ y _ =>
              ((exp_pos (-γ)).trans_le (ha x y)).le)
              (Finset.embeddingSum_nonneg fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le))
        have h3 : 0 ≤ U₀ a := inv_nonneg.2 (by linarith)
        have h4 : U₀ a ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith)
    have hcomp : ∫ a, (U a - U₀ a) ^ 2 ∂P =
      ∫ a, ∫ c, (U (U₁ (a, c)) - U₀ (U₁ (a, c))) ^ 2 ∂Q ∂P := by
      have hint_comp : Integrable (fun z : (ι → κ → ℝ) × (ι → ℝ) => (U (U₁ z) - U₀ (U₁ z)) ^ 2)
          (P.prod Q) := hmp₁.integrable_comp_of_integrable hUint
      rw [← integral_prod _ hint_comp]
      have hmap := integral_map hmp₁.measurable.aemeasurable
        (f := fun a : ι → κ → ℝ => (U a - U₀ a) ^ 2)
        (by rw [hmp₁.map_eq]; exact hUint.aestronglyMeasurable)
      rw [hmp₁.map_eq] at hmap
      exact hmap
    rw [hcomp]
    have hrewrite : ∫ a, ∫ c, (U (U₁ (a, c)) - U₀ (U₁ (a, c))) ^ 2 ∂Q ∂P =
        ∫ a, ∫ c, (F_u (fun k => rowRatio[a](S, T.erase j₁, k)) c - F_u (wTwo a) c) ^ 2 ∂Q ∂P := by
      refine integral_congr_ae (hae_pos.mono fun a ha => ?_)
      refine integral_congr_ae (Eventually.of_forall fun c => ?_)
      have hZ_er (A : Finset ι) : Z[U₁ (a, c)](A, T.erase j₁) = Z[a](A, T.erase j₁) :=
        Finset.embeddingSum_congr _ fun i _ j hj' => Function.update_of_ne (ne_of_mem_erase hj') _ _
      have hZ_T₂ (A : Finset ι) : Z[U₁ (a, c)](A, T₂) = Z[a](A, T₂) :=
        Finset.embeddingSum_congr _ fun i _ j hj' =>
          Function.update_of_ne (ne_of_mem_erase (mem_of_mem_erase hj')) _ _
      have hZ0 : Z[U₁ (a, c)](S, T.erase j₁) ≠ 0 := by
        rw [hZ_er]
        exact (Finset.embeddingSum_pos (fun x _ y _ => (exp_pos (-γ)).trans_le (ha x y))
          (hST2.trans (card_le_card (erase_subset _ _)))).ne'
      have hU_eq : U (U₁ (a, c)) = F_u (fun k => rowRatio[a](S, T.erase j₁, k)) c := by
        dsimp only [U, F_u]
        rw [embeddingSum_erase_div_eq_inv _ hj₁ hZ0]
        congr 2
        refine sum_congr rfl fun k _ => ?_
        simp only [U₁, Function.update_self, hZ_er]
      have hU₀_eq : U₀ (U₁ (a, c)) = F_u (wTwo a) c := by
        dsimp only [U₀, F_u, wTwo]
        congr 2
        refine sum_congr rfl fun k _ => ?_
        simp only [U₁, Function.update_self, hZ_T₂]
      dsimp only
      rw [hU_eq, hU₀_eq]
    rw [hrewrite]
    refine hF_diff (fun a k => rowRatio[a](S, T.erase j₁, k)) wTwo
      (fun k _ => (measurable_embeddingSum (S.erase k) (T.erase j₁)).div
        (measurable_embeddingSum S (T.erase j₁)))
      (fun k _ => (measurable_embeddingSum (S.erase k) T₂).div (measurable_embeddingSum S T₂))
      (hae_pos.mono fun a ha k _ => ⟨div_nonneg
        (Finset.embeddingSum_nonneg fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le)
        (Finset.embeddingSum_nonneg fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le),
        div_nonneg (Finset.embeddingSum_nonneg fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le)
        (Finset.embeddingSum_nonneg fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le)⟩)
      hbound_w1 (fun k hk => by
        refine Integrable.of_bound
          ((((measurable_embeddingSum (S.erase k) (T.erase j₁)).div
            (measurable_embeddingSum S (T.erase j₁))).sub
            ((measurable_embeddingSum (S.erase k) T₂).div
            (measurable_embeddingSum S T₂))).pow_const 2).aestronglyMeasurable
          ((2 * (exp (-γ))⁻¹) ^ 2) (hae_pos.mono fun a ha => ?_)
        have h1 : |rowRatio[a](S, T.erase j₁, k)| ≤ (exp (-γ))⁻¹ := by
          have hZ := Finset.embeddingSum_pos (S := S.erase k) (T := T.erase j₁)
            (fun x _ y _ => (exp_pos (-γ)).trans_le (ha x y))
            ((card_le_card (erase_subset k S)).trans (hST2.trans (card_le_card (erase_subset _ _))))
          rw [abs_of_nonneg (div_nonneg hZ.le (Finset.embeddingSum_nonneg fun x _ y _ =>
            ((exp_pos (-γ)).trans_le (ha x y)).le))]
          exact embeddingSum_erase_row_div_le_inv_of_le (exp_pos (-γ)) hk
            (hST2.trans (card_le_card (erase_subset _ _)))
            (fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le) (fun y _ => ha k y) hZ.ne'
        have h2 : |rowRatio[a](S, T₂, k)| ≤ (exp (-γ))⁻¹ := by
          have hZ := Finset.embeddingSum_pos (S := S.erase k) (T := T₂)
            (fun x _ y _ => (exp_pos (-γ)).trans_le (ha x y))
            ((card_le_card (erase_subset k S)).trans hST2)
          rw [abs_of_nonneg (div_nonneg hZ.le (Finset.embeddingSum_nonneg fun x _ y _ =>
            ((exp_pos (-γ)).trans_le (ha x y)).le))]
          exact embeddingSum_erase_row_div_le_inv_of_le (exp_pos (-γ)) hk hST2
            (fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le) (fun y _ => ha k y) hZ.ne'
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2)
  -- By swapping columns j₁ and j₂, E (U' - U₀')² = E (U - U₀)²
  have hU'_U₀' : ∫ a, (U' a - U₀' a) ^ 2 ∂P ≤ 2 * (S.card : ℝ) ^ 2 / γ ^ 2 * (Cw / s) := by
    have heq : ∫ a, (U' a - U₀' a) ^ 2 ∂P = ∫ a, (U a - U₀ a) ^ 2 ∂P := by
      let f := Equiv.swap j₁ j₂
      have hT_map : T.map f.toEmbedding = T := Finset.map_swap_of_mem hj₁ hj₂
      have hT_er : (T.erase j₁).map f.toEmbedding = T.erase j₂ := by
        rw [Finset.map_erase_swap hj₁ hj₂]
      have hT₂_map : T₂.map f.toEmbedding = T₂ := by
        ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_erase, T₂]
        constructor
        · rintro ⟨y, ⟨hy2, hy1, hyT⟩, rfl⟩
          refine ⟨?_, ?_, ?_⟩
          · intro h; exact hy1 (f.injective (h.trans (Equiv.swap_apply_left j₁ j₂).symm))
          · intro h; exact hy2 (f.injective (h.trans (Equiv.swap_apply_right j₁ j₂).symm))
          · exact hT_map ▸ Finset.mem_map.2 ⟨y, hyT, rfl⟩
        · rintro ⟨hx2, hx1, hxT⟩
          refine ⟨f x, ⟨?_, ?_, ?_⟩, f.apply_symm_apply x⟩
          · intro h; exact hx1 (f.injective (h.trans (Equiv.swap_apply_left j₁ j₂).symm))
          · intro h; exact hx2 (f.injective (h.trans (Equiv.swap_apply_right j₁ j₂).symm))
          · have : f x ∈ T.map f.toEmbedding := Finset.mem_map.2 ⟨x, hxT, rfl⟩
            rwa [hT_map] at this
      have hperm_eq : ∀ g : ι → κ → ℝ,
          (U (fun i j => g i (f j)) - U₀ (fun i j => g i (f j))) ^ 2 = (U' g - U₀' g) ^ 2 := by
        intro g
        have hZ1 : ∀ A : Finset ι, Z[fun i j => g i (f j)](A, T) = Z[g](A, T) := fun A => by
          have h := Finset.embeddingSum_comp (S := A) (T := T) (Equiv.refl ι).toEmbedding
            f.toEmbedding g
          rw [Equiv.refl_toEmbedding, Finset.map_refl, hT_map] at h
          exact h
        have hZ2 : Z[fun i j => g i (f j)](S, T.erase j₁) = Z[g](S, T.erase j₂) := by
          have h := Finset.embeddingSum_comp (S := S) (T := T.erase j₁) (Equiv.refl ι).toEmbedding
            f.toEmbedding g
          rw [Equiv.refl_toEmbedding, Finset.map_refl, hT_er] at h
          exact h
        have hZ3 : ∀ A : Finset ι, Z[fun i j => g i (f j)](A, T₂) = Z[g](A, T₂) := fun A => by
          have h := Finset.embeddingSum_comp (S := A) (T := T₂) (Equiv.refl ι).toEmbedding
            f.toEmbedding g
          rw [Equiv.refl_toEmbedding, Finset.map_refl, hT₂_map] at h
          exact h
        have hU_eq : U (fun i j => g i (f j)) = U' g := by simp only [U, U', hZ1, hZ2]
        have hU₀_eq : U₀ (fun i j => g i (f j)) = U₀' g := by
          simp only [U₀, U₀', F_u, wTwo, hZ3, f, Equiv.swap_apply_left]
        rw [hU_eq, hU₀_eq]
      have hinv := integral_pi_pi_comp_perm_perm (ι := ι) (κ := κ) weightLaw[γ] (Equiv.refl ι) f
        (fun g => (U g - U₀ g) ^ 2)
      simp only [Equiv.refl_apply] at hinv
      rw [← hinv]
      exact integral_congr_ae (Eventually.of_forall fun g => (hperm_eq g).symm)
    rw [heq]; exact hU_U₀
  have hB_bd : ∀ a, 0 ≤ B a ∧ B a ≤ 1 := fun a =>
    ⟨integral_nonneg fun _ => (hf01 _).1, by
      have hm_a : Measurable (fun c : ι → ℝ => f (F_u (wFull a) c)) :=
        hfK.continuous.measurable.comp (measurable_const.add (Finset.measurable_sum S fun k _ =>
          (measurable_pi_apply k).mul_const _)).inv
      have hint_a : Integrable (fun c => f (F_u (wFull a) c)) Q :=
        Integrable.of_bound hm_a.aestronglyMeasurable 1
          (Eventually.of_forall fun c => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hf01 _).1]; exact (hf01 _).2)
      calc B a ≤ ∫ _ : ι → ℝ, (1 : ℝ) ∂Q :=
            integral_mono hint_a (integrable_const 1) (fun _ => (hf01 _).2)
        _ = 1 := by simp⟩
  have hB₀_bd : ∀ a, 0 ≤ B₀ a ∧ B₀ a ≤ 1 := fun a =>
    ⟨integral_nonneg fun _ => (hf01 _).1, by
      have hm_a : Measurable (fun c : ι → ℝ => f (F_u (wTwo a) c)) :=
        hfK.continuous.measurable.comp (measurable_const.add (Finset.measurable_sum S fun k _ =>
          (measurable_pi_apply k).mul_const _)).inv
      have hint_a : Integrable (fun c => f (F_u (wTwo a) c)) Q :=
        Integrable.of_bound hm_a.aestronglyMeasurable 1
          (Eventually.of_forall fun c => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hf01 _).1]; exact (hf01 _).2)
      calc B₀ a ≤ ∫ _ : ι → ℝ, (1 : ℝ) ∂Q :=
            integral_mono hint_a (integrable_const 1) (fun _ => (hf01 _).2)
        _ = 1 := by simp⟩
  -- Step 3: Bound E (B - B₀)² ≤ K² * 8 |S|² / γ² * (Cw / s)
  have hB_B₀ : ∫ a, (B a - B₀ a) ^ 2 ∂P ≤
      (K : ℝ) ^ 2 * (8 * (S.card : ℝ) ^ 2 / γ ^ 2 * (Cw / s)) := by
    have h01 : ∀ᵐ t ∂weightLaw[γ], t ∈ Set.Icc (0 : ℝ) 1 :=
      (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => ⟨(exp_pos (-γ)).le.trans ht.1, ht.2⟩
    have hpt_ae : ∀ᵐ a ∂P, (B a - B₀ a) ^ 2 ≤
        (K : ℝ) ^ 2 * ∫ c, (F_u (wFull a) c - F_u (wTwo a) c) ^ 2 ∂Q := by
      filter_upwards [hae_pos] with a ha
      have ha0 : ∀ x y, 0 ≤ a x y := fun x y => ((exp_pos (-γ)).trans_le (ha x y)).le
      have hm_c1 : Measurable (fun c : ι → ℝ => f (F_u (wFull a) c)) :=
        hfK.continuous.measurable.comp (measurable_const.add (Finset.measurable_sum S fun k _ =>
          (measurable_pi_apply k).mul_const _)).inv
      have hm_c2 : Measurable (fun c : ι → ℝ => f (F_u (wTwo a) c)) :=
        hfK.continuous.measurable.comp (measurable_const.add (Finset.measurable_sum S fun k _ =>
          (measurable_pi_apply k).mul_const _)).inv
      have hint1 : Integrable (fun c => f (F_u (wFull a) c)) Q :=
        Integrable.of_bound hm_c1.aestronglyMeasurable 1
          (Eventually.of_forall fun c => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hf01 _).1]; exact (hf01 _).2)
      have hint2 : Integrable (fun c => f (F_u (wTwo a) c)) Q :=
        Integrable.of_bound hm_c2.aestronglyMeasurable 1
          (Eventually.of_forall fun c => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hf01 _).1]; exact (hf01 _).2)
      have hdiff : B a - B₀ a = ∫ c, (f (F_u (wFull a) c) - f (F_u (wTwo a) c)) ∂Q :=
        (integral_sub hint1 hint2).symm
      have hint_sq : Integrable (fun c => (f (F_u (wFull a) c) - f (F_u (wTwo a) c)) ^ 2) Q :=
        Integrable.of_bound ((hint1.sub hint2).aestronglyMeasurable.pow 2) 1
          (Eventually.of_forall fun c => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have hf1 := hf01 (F_u (wFull a) c)
            have hf2 := hf01 (F_u (wTwo a) c)
            exact (sq_le_one_iff_abs_le_one _).2 (abs_sub_le_iff.2
              ⟨by linarith [hf1.2, hf2.1], by linarith [hf1.1, hf2.2]⟩))
      have hsq : (∫ c, (f (F_u (wFull a) c) - f (F_u (wTwo a) c)) ∂Q) ^ 2 ≤
          ∫ c, (f (F_u (wFull a) c) - f (F_u (wTwo a) c)) ^ 2 ∂Q := by
        have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) := Even.convexOn_pow (by decide)
        exact hconv.map_integral_le (continuous_pow 2).continuousOn isClosed_univ
          (Eventually.of_forall fun _ => Set.mem_univ _) (hint1.sub hint2) hint_sq
      have hint_F : Integrable (fun c => (F_u (wFull a) c - F_u (wTwo a) c) ^ 2) Q := by
        have hmF : Measurable (fun c : ι → ℝ => (F_u (wFull a) c - F_u (wTwo a) c) ^ 2) := by
          have h1 : Measurable (fun c : ι → ℝ => 1 + ∑ k ∈ S, c k * wFull a k) :=
            measurable_const.add (Finset.measurable_sum S fun k _ =>
              (measurable_pi_apply k).mul_const _)
          have h2 : Measurable (fun c : ι → ℝ => 1 + ∑ k ∈ S, c k * wTwo a k) :=
            measurable_const.add (Finset.measurable_sum S fun k _ =>
              (measurable_pi_apply k).mul_const _)
          exact (h1.inv.sub h2.inv).pow_const 2
        refine Integrable.of_bound hmF.aestronglyMeasurable 1
          ((ae_forall_mem_Icc_pi (ι := ι) h01).mono fun c hc => ?_)
        have hw1 : ∀ k ∈ S, 0 ≤ wFull a k := fun k _ => div_nonneg
          (Finset.embeddingSum_nonneg fun x _ y _ => ha0 x y)
          (Finset.embeddingSum_nonneg fun x _ y _ => ha0 x y)
        have hw2 : ∀ k ∈ S, 0 ≤ wTwo a k := fun k _ => div_nonneg
          (Finset.embeddingSum_nonneg fun x _ y _ => ha0 x y)
          (Finset.embeddingSum_nonneg fun x _ y _ => ha0 x y)
        have hA : 0 ≤ ∑ k ∈ S, c k * wFull a k :=
          sum_nonneg fun k hk => mul_nonneg (hc k).1 (hw1 k hk)
        have hB' : 0 ≤ ∑ k ∈ S, c k * wTwo a k :=
          sum_nonneg fun k hk => mul_nonneg (hc k).1 (hw2 k hk)
        have h1 : 0 ≤ F_u (wFull a) c := inv_nonneg.2 (by linarith)
        have h2 : F_u (wFull a) c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have h3 : 0 ≤ F_u (wTwo a) c := inv_nonneg.2 (by linarith)
        have h4 : F_u (wTwo a) c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith
      rw [hdiff]
      refine hsq.trans ?_
      rw [← integral_const_mul]
      refine integral_mono hint_sq (hint_F.const_mul _) fun c => ?_
      have hLip : |f (F_u (wFull a) c) - f (F_u (wTwo a) c)| ≤
          K * |F_u (wFull a) c - F_u (wTwo a) c| := by
        simpa [Real.dist_eq] using hfK.dist_le_mul (F_u (wFull a) c) (F_u (wTwo a) c)
      rw [← sq_abs (f _ - f _), ← sq_abs (F_u _ _ - F_u _ _), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hLip 2
    -- Bound E (wFull k - wTwo k)² ≤ 4 Cw / s via (x + y)² ≤ 2 x² + 2 y²
    have hint_wFull : ∀ k ∈ S, Integrable (fun a => (wFull a k - wTwo a k) ^ 2) P := fun k hk => by
      refine Integrable.of_bound
        ((((measurable_embeddingSum (S.erase k) T).div (measurable_embeddingSum S T)).sub
          ((measurable_embeddingSum (S.erase k) T₂).div (measurable_embeddingSum S T₂))).pow_const
          2).aestronglyMeasurable ((2 * (exp (-γ))⁻¹) ^ 2) (hae_pos.mono fun a ha => ?_)
      have h1 : |wFull a k| ≤ (exp (-γ))⁻¹ := by
        have hST : S.card ≤ T.card :=
          hST2.trans (card_le_card ((erase_subset _ _).trans (erase_subset _ _)))
        have hZ := Finset.embeddingSum_pos (S := S.erase k) (T := T)
          (fun x _ y _ =>
            (exp_pos (-γ)).trans_le (ha x y)) ((card_le_card (erase_subset k S)).trans hST)
        rw [abs_of_nonneg (div_nonneg hZ.le (Finset.embeddingSum_nonneg fun x _ y _ =>
          ((exp_pos (-γ)).trans_le (ha x y)).le))]
        exact embeddingSum_erase_row_div_le_inv_of_le (exp_pos (-γ)) hk hST
          (fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le) (fun y _ => ha k y) hZ.ne'
      have h2 : |wTwo a k| ≤ (exp (-γ))⁻¹ := by
        have hZ := Finset.embeddingSum_pos (S := S.erase k) (T := T₂)
          (fun x _ y _ =>
            (exp_pos (-γ)).trans_le (ha x y)) ((card_le_card (erase_subset k S)).trans hST2)
        rw [abs_of_nonneg (div_nonneg hZ.le (Finset.embeddingSum_nonneg fun x _ y _ =>
          ((exp_pos (-γ)).trans_le (ha x y)).le))]
        exact embeddingSum_erase_row_div_le_inv_of_le (exp_pos (-γ)) hk hST2
          (fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le) (fun y _ => ha k y) hZ.ne'
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
    have hbound_wFull : ∀ k ∈ S, ∫ a, (wFull a k - wTwo a k) ^ 2 ∂P ≤ 4 * (Cw / s) := fun k hk => by
      have hint_a : Integrable (fun a =>
        (rowRatio[a](S, T, k) - rowRatio[a](S, T.erase j₁, k)) ^ 2) P := by
        refine Integrable.of_bound
          ((((measurable_embeddingSum (S.erase k) T).div (measurable_embeddingSum S T)).sub
            ((measurable_embeddingSum (S.erase k) (T.erase j₁)).div
              (measurable_embeddingSum S (T.erase j₁)))).pow_const 2).aestronglyMeasurable
          ((2 * (exp (-γ))⁻¹) ^ 2) (hae_pos.mono fun a ha => ?_)
        have hST1 : S.card ≤ (T.erase j₁).card := hST2.trans (card_le_card (erase_subset _ _))
        have hST : S.card ≤ T.card := hST1.trans (card_le_card (erase_subset _ _))
        have h1 : |rowRatio[a](S, T, k)| ≤ (exp (-γ))⁻¹ := by
          have hZ := Finset.embeddingSum_pos (S := S.erase k) (T := T)
            (fun x _ y _ =>
              (exp_pos (-γ)).trans_le (ha x y)) ((card_le_card (erase_subset k S)).trans hST)
          rw [abs_of_nonneg (div_nonneg hZ.le (Finset.embeddingSum_nonneg fun x _ y _ =>
            ((exp_pos (-γ)).trans_le (ha x y)).le))]
          exact embeddingSum_erase_row_div_le_inv_of_le (exp_pos (-γ)) hk hST
            (fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le) (fun y _ => ha k y) hZ.ne'
        have h2 : |rowRatio[a](S, T.erase j₁, k)| ≤ (exp (-γ))⁻¹ := by
          have hZ := Finset.embeddingSum_pos (S := S.erase k) (T := T.erase j₁)
            (fun x _ y _ =>
              (exp_pos (-γ)).trans_le (ha x y)) ((card_le_card (erase_subset k S)).trans hST1)
          rw [abs_of_nonneg (div_nonneg hZ.le (Finset.embeddingSum_nonneg fun x _ y _ =>
            ((exp_pos (-γ)).trans_le (ha x y)).le))]
          exact embeddingSum_erase_row_div_le_inv_of_le (exp_pos (-γ)) hk hST1
            (fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le) (fun y _ => ha k y) hZ.ne'
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
      have hint_b : Integrable (fun a =>
        (rowRatio[a](S, T.erase j₁, k) - rowRatio[a](S, T₂, k)) ^ 2) P := by
        refine Integrable.of_bound
          ((((measurable_embeddingSum (S.erase k) (T.erase j₁)).div
            (measurable_embeddingSum S (T.erase j₁))).sub
            ((measurable_embeddingSum (S.erase k) T₂).div (measurable_embeddingSum S T₂))).pow_const
            2).aestronglyMeasurable ((2 * (exp (-γ))⁻¹) ^ 2) (hae_pos.mono fun a ha => ?_)
        have hST1 : S.card ≤ (T.erase j₁).card := hST2.trans (card_le_card (erase_subset _ _))
        have h1 : |rowRatio[a](S, T.erase j₁, k)| ≤ (exp (-γ))⁻¹ := by
          have hZ := Finset.embeddingSum_pos (S := S.erase k) (T := T.erase j₁)
            (fun x _ y _ =>
              (exp_pos (-γ)).trans_le (ha x y)) ((card_le_card (erase_subset k S)).trans hST1)
          rw [abs_of_nonneg (div_nonneg hZ.le (Finset.embeddingSum_nonneg fun x _ y _ =>
            ((exp_pos (-γ)).trans_le (ha x y)).le))]
          exact embeddingSum_erase_row_div_le_inv_of_le (exp_pos (-γ)) hk hST1
            (fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le) (fun y _ => ha k y) hZ.ne'
        have h2 : |rowRatio[a](S, T₂, k)| ≤ (exp (-γ))⁻¹ := by
          have hZ := Finset.embeddingSum_pos (S := S.erase k) (T := T₂)
            (fun x _ y _ =>
              (exp_pos (-γ)).trans_le (ha x y)) ((card_le_card (erase_subset k S)).trans hST2)
          rw [abs_of_nonneg (div_nonneg hZ.le (Finset.embeddingSum_nonneg fun x _ y _ =>
            ((exp_pos (-γ)).trans_le (ha x y)).le))]
          exact embeddingSum_erase_row_div_le_inv_of_le (exp_pos (-γ)) hk hST2
            (fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le) (fun y _ => ha k y) hZ.ne'
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
      calc ∫ a, (wFull a k - wTwo a k) ^ 2 ∂P
          ≤ ∫ a, (2 * (rowRatio[a](S, T, k) - rowRatio[a](S, T.erase j₁, k)) ^ 2 +
              2 * (rowRatio[a](S, T.erase j₁, k) - rowRatio[a](S, T₂, k)) ^ 2) ∂P :=
            integral_mono (hint_wFull k hk) ((hint_a.const_mul 2).add
              (hint_b.const_mul 2)) fun a => by
              dsimp only [wFull, wTwo]
              nlinarith [sq_nonneg ((rowRatio[a](S, T, k) - rowRatio[a](S, T.erase j₁, k)) -
                (rowRatio[a](S, T.erase j₁, k) - rowRatio[a](S, T₂, k)))]
        _ = 2 * ∫ a, (rowRatio[a](S, T, k) - rowRatio[a](S, T.erase j₁, k)) ^ 2 ∂P +
              2 * ∫ a, (rowRatio[a](S, T.erase j₁, k) - rowRatio[a](S, T₂, k)) ^ 2 ∂P := by
            rw [integral_add (hint_a.const_mul 2) (hint_b.const_mul 2),
              integral_const_mul, integral_const_mul]
        _ ≤ 2 * (Cw / s) + 2 * (Cw / s) := add_le_add
            (mul_le_mul_of_nonneg_left (hbound_w2 k hk) (by norm_num))
            (mul_le_mul_of_nonneg_left (hbound_w1 k hk) (by norm_num))
        _ = 4 * (Cw / s) := by ring
    have hF_full := hF_diff wFull wTwo
      (fun k _ => (measurable_embeddingSum (S.erase k) T).div (measurable_embeddingSum S T))
      (fun k _ => (measurable_embeddingSum (S.erase k) T₂).div (measurable_embeddingSum S T₂))
      (hae_pos.mono fun a ha k _ => ⟨div_nonneg
        (Finset.embeddingSum_nonneg fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le)
        (Finset.embeddingSum_nonneg fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le),
        div_nonneg (Finset.embeddingSum_nonneg fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le)
        (Finset.embeddingSum_nonneg fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le)⟩)
      hbound_wFull hint_wFull
    have hmeas_F : Measurable (fun a => ∫ c, (F_u (wFull a) c - F_u (wTwo a) c) ^ 2 ∂Q) := by
      have hm : Measurable (fun p : (ι → κ → ℝ) × (ι → ℝ) =>
          (F_u (wFull p.1) p.2 - F_u (wTwo p.1) p.2) ^ 2) := by
        have h1 : Measurable (fun p : (ι → κ → ℝ) × (ι → ℝ) => 1 + ∑ k ∈ S, p.2 k * wFull p.1 k) :=
          measurable_const.add (Finset.measurable_sum S fun k _ =>
            ((measurable_pi_apply k).comp measurable_snd).mul
              (((measurable_embeddingSum (S.erase k) T).div (measurable_embeddingSum S T)).comp
                measurable_fst))
        have h2 : Measurable (fun p : (ι → κ → ℝ) × (ι → ℝ) => 1 + ∑ k ∈ S, p.2 k * wTwo p.1 k) :=
          measurable_const.add (Finset.measurable_sum S fun k _ =>
            ((measurable_pi_apply k).comp measurable_snd).mul
              (((measurable_embeddingSum (S.erase k) T₂).div (measurable_embeddingSum S T₂)).comp
                measurable_fst))
        exact (h1.inv.sub h2.inv).pow_const 2
      exact hm.stronglyMeasurable.integral_prod_right'.measurable
    have hint_rhs : Integrable (fun a => ∫ c, (F_u (wFull a) c - F_u (wTwo a) c) ^ 2 ∂Q) P := by
      refine Integrable.of_bound hmeas_F.aestronglyMeasurable 1 (hae_pos.mono fun a ha => ?_)
      have h0 : 0 ≤ ∫ c, (F_u (wFull a) c - F_u (wTwo a) c) ^ 2 ∂Q :=
        integral_nonneg fun _ => sq_nonneg _
      have ha0 : ∀ x y, 0 ≤ a x y := fun x y => ((exp_pos (-γ)).trans_le (ha x y)).le
      have hle1 : ∫ c, (F_u (wFull a) c - F_u (wTwo a) c) ^ 2 ∂Q ≤ 1 := by
        calc ∫ c, (F_u (wFull a) c - F_u (wTwo a) c) ^ 2 ∂Q ≤ ∫ _ : ι → ℝ, (1 : ℝ) ∂Q := by
              refine integral_mono_ae ?_ (integrable_const 1)
                ((ae_forall_mem_Icc_pi (ι := ι) h01).mono fun c hc => ?_)
              · have hmF : Measurable (fun c : ι → ℝ =>
                (F_u (wFull a) c - F_u (wTwo a) c) ^ 2) := by
                  have h1 : Measurable (fun c : ι → ℝ => 1 + ∑ k ∈ S, c k * wFull a k) :=
                    measurable_const.add (Finset.measurable_sum S fun k _ =>
                      (measurable_pi_apply k).mul_const _)
                  have h2 : Measurable (fun c : ι → ℝ => 1 + ∑ k ∈ S, c k * wTwo a k) :=
                    measurable_const.add (Finset.measurable_sum S fun k _ =>
                      (measurable_pi_apply k).mul_const _)
                  exact (h1.inv.sub h2.inv).pow_const 2
                refine Integrable.of_bound hmF.aestronglyMeasurable 1
                  ((ae_forall_mem_Icc_pi (ι := ι) h01).mono fun c hc => ?_)
                have hA : 0 ≤ ∑ k ∈ S, c k * wFull a k := sum_nonneg fun k _ =>
                  mul_nonneg (hc k).1 (div_nonneg (Finset.embeddingSum_nonneg fun x _ y _ =>
                    ha0 x y)
                    (Finset.embeddingSum_nonneg fun x _ y _ => ha0 x y))
                have hB' : 0 ≤ ∑ k ∈ S, c k * wTwo a k := sum_nonneg fun k _ =>
                  mul_nonneg (hc k).1 (div_nonneg (Finset.embeddingSum_nonneg fun x _ y _ =>
                    ha0 x y)
                    (Finset.embeddingSum_nonneg fun x _ y _ => ha0 x y))
                have h1 : 0 ≤ F_u (wFull a) c := inv_nonneg.2 (by linarith)
                have h2 : F_u (wFull a) c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
                have h3 : 0 ≤ F_u (wTwo a) c := inv_nonneg.2 (by linarith)
                have h4 : F_u (wTwo a) c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith
              · have hA : 0 ≤ ∑ k ∈ S, c k * wFull a k := sum_nonneg fun k _ =>
                  mul_nonneg (hc k).1 (div_nonneg (Finset.embeddingSum_nonneg fun x _ y _ =>
                    ha0 x y)
                    (Finset.embeddingSum_nonneg fun x _ y _ => ha0 x y))
                have hB' : 0 ≤ ∑ k ∈ S, c k * wTwo a k := sum_nonneg fun k _ =>
                  mul_nonneg (hc k).1 (div_nonneg (Finset.embeddingSum_nonneg fun x _ y _ =>
                    ha0 x y)
                    (Finset.embeddingSum_nonneg fun x _ y _ => ha0 x y))
                have h1 : 0 ≤ F_u (wFull a) c := inv_nonneg.2 (by linarith)
                have h2 : F_u (wFull a) c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
                have h3 : 0 ≤ F_u (wTwo a) c := inv_nonneg.2 (by linarith)
                have h4 : F_u (wTwo a) c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
                nlinarith
          _ = 1 := by simp
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hle1
    have hint_B : Integrable (fun a => (B a - B₀ a) ^ 2) P :=
      Integrable.of_bound ((hB_meas.sub hB₀_meas).pow_const 2).aestronglyMeasurable 1
        (Eventually.of_forall fun a => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact (sq_le_one_iff_abs_le_one _).2 (abs_sub_le_iff.2
            ⟨by linarith [(hB_bd a).2, (hB₀_bd a).1], by linarith [(hB_bd a).1, (hB₀_bd a).2]⟩))
    calc ∫ a, (B a - B₀ a) ^ 2 ∂P
        ≤ ∫ a, ((K : ℝ) ^ 2 * ∫ c, (F_u (wFull a) c - F_u (wTwo a) c) ^ 2 ∂Q) ∂P :=
          integral_mono_ae hint_B (hint_rhs.const_mul _) hpt_ae
      _ = (K : ℝ) ^ 2 * ∫ a, ∫ c, (F_u (wFull a) c - F_u (wTwo a) c) ^ 2 ∂Q ∂P :=
          integral_const_mul _ _
      _ ≤ (K : ℝ) ^ 2 * (2 * (S.card : ℝ) ^ 2 / γ ^ 2 * (4 * (Cw / s))) :=
          mul_le_mul_of_nonneg_left hF_full (sq_nonneg _)
      _ = (K : ℝ) ^ 2 * (8 * (S.card : ℝ) ^ 2 / γ ^ 2 * (Cw / s)) := by ring
  -- Step 4: Combine via abs_integral_mul_sub_le_of_zero
  have hUm : Measurable U :=
    (measurable_embeddingSum S (T.erase j₁)).div (measurable_embeddingSum S T)
  have hU'm : Measurable U' :=
    (measurable_embeddingSum S (T.erase j₂)).div (measurable_embeddingSum S T)
  have hU₀m : Measurable U₀ := by
    refine (measurable_const.add (Finset.measurable_sum S fun k _ => ?_)).inv
    have hkj : Measurable (fun a : ι → κ → ℝ => a k j₁) :=
      (measurable_pi_apply j₁).comp (measurable_pi_apply k)
    exact hkj.mul ((measurable_embeddingSum (S.erase k) T₂).div (measurable_embeddingSum S T₂))
  have hU₀'m : Measurable U₀' := by
    refine (measurable_const.add (Finset.measurable_sum S fun k _ => ?_)).inv
    have hkj : Measurable (fun a : ι → κ → ℝ => a k j₂) :=
      (measurable_pi_apply j₂).comp (measurable_pi_apply k)
    exact hkj.mul ((measurable_embeddingSum (S.erase k) T₂).div (measurable_embeddingSum S T₂))
  have hint_U1 : Integrable (fun a => (U a - U₀ a) ^ 2) P :=
    Integrable.of_bound ((hUm.sub hU₀m).pow_const 2).aestronglyMeasurable 1
      (hae_pos.mono fun a ha => by
      have ha0 : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y := fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le
      have h1 := embeddingSum_erase_div_nonneg (j := j₁) ha0
      have h2 := embeddingSum_erase_div_le_one (j := j₁) ha0
      have hA : 0 ≤ ∑ k ∈ S, a k j₁ * wTwo a k := sum_nonneg fun k _ =>
        mul_nonneg ((exp_pos (-γ)).trans_le (ha k j₁)).le
          (div_nonneg (Finset.embeddingSum_nonneg fun x _ y _ =>
            ((exp_pos (-γ)).trans_le (ha x y)).le)
            (Finset.embeddingSum_nonneg fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le))
      have h3 : 0 ≤ U₀ a := inv_nonneg.2 (by linarith)
      have h4 : U₀ a ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith)
  have hint_U2 : Integrable (fun a => (U' a - U₀' a) ^ 2) P :=
    Integrable.of_bound ((hU'm.sub hU₀'m).pow_const 2).aestronglyMeasurable 1
      (hae_pos.mono fun a ha => by
      have ha0 : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y := fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le
      have h1 := embeddingSum_erase_div_nonneg (j := j₂) ha0
      have h2 := embeddingSum_erase_div_le_one (j := j₂) ha0
      have hA : 0 ≤ ∑ k ∈ S, a k j₂ * wTwo a k := sum_nonneg fun k _ =>
        mul_nonneg ((exp_pos (-γ)).trans_le (ha k j₂)).le
          (div_nonneg (Finset.embeddingSum_nonneg fun x _ y _ =>
            ((exp_pos (-γ)).trans_le (ha x y)).le)
            (Finset.embeddingSum_nonneg fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le))
      have h3 : 0 ≤ U₀' a := inv_nonneg.2 (by linarith)
      have h4 : U₀' a ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith)
  have hCw_nn : 0 ≤ Cw := by dsimp only [Cw]; positivity
  have hnn : 0 ≤ (S.card : ℝ) ^ 2 / γ ^ 2 * (Cw / s) :=
    mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (div_nonneg hCw_nn hs0.le)
  have hE_nn : 0 ≤ 8 * (S.card : ℝ) ^ 2 / γ ^ 2 * (Cw / s) := by
    rw [mul_div_assoc, mul_assoc]; exact mul_nonneg (by norm_num) hnn
  have hE_le : 2 * (S.card : ℝ) ^ 2 / γ ^ 2 * (Cw / s) ≤
      8 * (S.card : ℝ) ^ 2 / γ ^ 2 * (Cw / s) := by
    rw [mul_div_assoc, mul_assoc, mul_div_assoc, mul_assoc]; linarith
  have hcomb := abs_integral_mul_sub_le_of_zero hfK hf01 hUm hU'm hU₀m hU₀'m hB_meas hB₀_meas
    hB_bd hB₀_bd hzero hE_nn hE_nn (mul_nonneg (sq_nonneg _) hE_nn)
    (hU_U₀.trans hE_le) (hU'_U₀'.trans hE_le) hB_B₀ hint_U1 hint_U2
  refine hcomb.trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg K)]
  ring

/-- **Quantitative Corollary 7.5.5 for column ratios `u`.**
For `γ ≥ 1`, `γ ≤ 2 |S|`, `s + 2 ≤ |T| - 2 - (|S| - 1)`, `24 γ ≤ s`, `2 ≤ |T|`, and any
`K`-Lipschitz `f : ℝ → ℝ` with values in `[0, 1]`,
`E (|T|⁻¹ ∑_{j ∈ T} f(u(j)) - ∫ f dμ̄)² ≤ |T|⁻¹ + 4 K √(8 |S|² C_w / (γ² s))`. -/
theorem integral_sq_empirical_sub_bar_u_le_uniformCost {γ s : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} {T : Finset κ} (hS : S.Nonempty) (hT2 : 2 ≤ T.card) (hβ : γ ≤ 2 * S.card)
    (hs : s + 2 ≤ ((T.card - 2) - (S.card - 1) : ℕ)) (hγs : 24 * γ ≤ s)
    {f : ℝ → ℝ} {K : NNReal} (hfK : LipschitzWith K f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    let P := weightMatrixLaw[ι, κ, γ]
    let Q := Measure.pi fun _ : ι => weightLaw[γ]
    let B (a : ι → κ → ℝ) : ℝ :=
      ∫ c, f ((1 + ∑ k ∈ S, c k * rowRatio[a](S, T, k))⁻¹) ∂Q
    let Cw := 6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6
    ∫ a, ((T.card : ℝ)⁻¹ * ∑ j ∈ T, f (colRatio[a](S, T, j)) - B a) ^ 2 ∂P ≤
      (T.card : ℝ)⁻¹ + (2 * K + 2 * K) * Real.sqrt (8 * (S.card : ℝ) ^ 2 / γ ^ 2 * (Cw / s)) := by
  intro P Q B Cw
  let _ : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul γ
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < T.card)
  have hB_meas : Measurable B := by
    have hm : Measurable (fun p : (ι → κ → ℝ) × (ι → ℝ) =>
        f ((1 + ∑ k ∈ S, p.2 k * rowRatio[p.1](S, T, k))⁻¹)) := by
      have hm1 : Measurable (fun p : (ι → κ → ℝ) × (ι → ℝ) =>
          1 + ∑ k ∈ S, p.2 k * rowRatio[p.1](S, T, k)) :=
        measurable_const.add (Finset.measurable_sum S fun k _ =>
          ((measurable_pi_apply k).comp measurable_snd).mul
            (((measurable_embeddingSum (S.erase k) T).div (measurable_embeddingSum S T)).comp
              measurable_fst))
      exact hfK.continuous.measurable.comp hm1.inv
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hB_bd : ∀ a, 0 ≤ B a ∧ B a ≤ 1 := fun a =>
    ⟨integral_nonneg fun _ => (hf01 _).1, by
      have hm_a : Measurable (fun c : ι → ℝ =>
          f ((1 + ∑ k ∈ S, c k * rowRatio[a](S, T, k))⁻¹)) :=
        hfK.continuous.measurable.comp (measurable_const.add (Finset.measurable_sum S fun k _ =>
          (measurable_pi_apply k).mul_const _)).inv
      have hint_a : Integrable (fun c => f ((1 + ∑ k ∈ S, c k * rowRatio[a](S, T, k))⁻¹)) Q :=
        Integrable.of_bound hm_a.aestronglyMeasurable 1
          (Eventually.of_forall fun c => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hf01 _).1]; exact (hf01 _).2)
      calc B a ≤ ∫ _ : ι → ℝ, (1 : ℝ) ∂Q :=
            integral_mono hint_a (integrable_const 1) (fun _ => (hf01 _).2)
        _ = 1 := by simp⟩
  have hB_perm : ∀ (σ : Equiv.Perm κ) (hTσ : T.map σ.toEmbedding = T) (g : ι → κ → ℝ),
      B (fun i j => g i (σ j)) = B g := fun σ hTσ g => by
    have hZ : ∀ A : Finset ι, Z[fun i j => g i (σ j)](A, T) = Z[g](A, T) := fun A => by
      have h := Finset.embeddingSum_comp (S := A) (T := T) (Equiv.refl ι).toEmbedding
        σ.toEmbedding g
      rw [Equiv.refl_toEmbedding, Finset.map_refl, hTσ] at h
      exact h
    dsimp only [B]
    refine integral_congr_ae (Eventually.of_forall fun c => ?_)
    dsimp only
    have hsum : ∑ k ∈ S, c k * rowRatio[fun i j => g i (σ j)](S, T, k) =
        ∑ k ∈ S, c k * rowRatio[g](S, T, k) :=
      sum_congr rfl fun k _ => by rw [hZ (S.erase k), hZ S]
    exact congrArg (fun x => f (1 + x)⁻¹) hsum
  have hint : ∀ j ∈ T, ∀ j' ∈ T, Integrable
      (fun a => (f (colRatio[a](S, T, j)) - B a) * (f (colRatio[a](S, T, j')) - B a)) P :=
    fun j _ j' _ =>
      Integrable.of_bound
        ((((hfK.continuous.measurable.comp ((measurable_embeddingSum S (T.erase j)).div
          (measurable_embeddingSum S T))).sub hB_meas).mul
          ((hfK.continuous.measurable.comp ((measurable_embeddingSum S (T.erase j')).div
          (measurable_embeddingSum S T))).sub hB_meas))).aestronglyMeasurable 1
        (Eventually.of_forall fun a => by
          have hf1 := hf01 (colRatio[a](S, T, j))
          have hf2 := hf01 (colRatio[a](S, T, j'))
          have h1 : |f (colRatio[a](S, T, j)) - B a| ≤ 1 := abs_sub_le_iff.2
            ⟨by linarith [hf1.2, (hB_bd a).1], by linarith [hf1.1, (hB_bd a).2]⟩
          have h2 : |f (colRatio[a](S, T, j')) - B a| ≤ 1 := abs_sub_le_iff.2
            ⟨by linarith [hf2.2, (hB_bd a).1], by linarith [hf2.1, (hB_bd a).2]⟩
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1))
  have hdiag : ∀ j ∈ T, ∫ a, (f (colRatio[a](S, T, j)) - B a) ^ 2 ∂P =
      ∫ a, (f (colRatio[a](S, T, j₁)) - B a) ^ 2 ∂P := fun j hj => by
    let σ := Equiv.swap j j₁
    have hTσ : T.map σ.toEmbedding = T := Finset.map_swap_of_mem hj hj₁
    have hTer : (T.erase j).map σ.toEmbedding = T.erase j₁ := Finset.map_erase_swap hj hj₁
    have hinv := integral_pi_pi_comp_perm_perm (ι := ι) (κ := κ) weightLaw[γ] (Equiv.refl ι) σ
      (fun g => (f (colRatio[g](S, T, j)) - B g) ^ 2)
    simp only [Equiv.refl_apply] at hinv
    rw [← hinv]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only
    have hZ1 : Z[fun i l => g i (σ l)](S, T) = Z[g](S, T) := by
      have h := Finset.embeddingSum_comp (S := S) (T := T) (Equiv.refl ι).toEmbedding
        σ.toEmbedding g
      rw [Equiv.refl_toEmbedding, Finset.map_refl, hTσ] at h; exact h
    have hZ2 : Z[fun i l => g i (σ l)](S, T.erase j) = Z[g](S, T.erase j₁) := by
      have h := Finset.embeddingSum_comp (S := S) (T := T.erase j) (Equiv.refl ι).toEmbedding
        σ.toEmbedding g
      rw [Equiv.refl_toEmbedding, Finset.map_refl, hTer] at h; exact h
    change (f (Z[fun i l => g i (σ l)](S, T.erase j) / Z[fun i l => g i (σ l)](S, T)) -
      B (fun i l => g i (σ l))) ^ 2 = _
    rw [hZ1, hZ2, hB_perm σ hTσ g]
  have hoff : ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' →
      ∫ a, (f (colRatio[a](S, T, j)) - B a) * (f (colRatio[a](S, T, j')) - B a) ∂P =
        ∫ a, (f (colRatio[a](S, T, j₁)) - B a) * (f (colRatio[a](S, T, j₂)) - B a) ∂P := by
    intro j hj j' hj' hjj'
    -- Use a two-step swap permutation sending j ↦ j₁ and j' ↦ j₂ while preserving T
    -- First swap j with j₁; then swap σ₁(j') with j₂.
    let σ₁ := Equiv.swap j j₁
    have hTσ₁ : T.map σ₁.toEmbedding = T := Finset.map_swap_of_mem hj hj₁
    have hj'_mem : σ₁ j' ∈ T := hTσ₁ ▸ Finset.mem_map.2 ⟨j', hj', rfl⟩
    have hj'_ne : σ₁ j' ≠ j₁ := by
      intro h; exact hjj'.symm (σ₁.injective (h.trans (Equiv.swap_apply_left j j₁).symm))
    let σ₂ := Equiv.swap (σ₁ j') j₂
    have hTσ₂ : T.map σ₂.toEmbedding = T := Finset.map_swap_of_mem hj'_mem hj₂
    let σ := σ₁.trans σ₂
    have hTσ : T.map σ.toEmbedding = T := by
      have hcomp : σ.toEmbedding = σ₁.toEmbedding.trans σ₂.toEmbedding := rfl
      rw [hcomp, ← Finset.map_map, hTσ₁, hTσ₂]
    have hσj : σ j = j₁ := by
      simp only [σ, Equiv.trans_apply, σ₁, Equiv.swap_apply_left, σ₂]
      exact Equiv.swap_apply_of_ne_of_ne hj'_ne.symm hne
    have hσj' : σ j' = j₂ := by
      simp only [σ, Equiv.trans_apply, σ₂, Equiv.swap_apply_left]
    have hTer1 : (T.erase j).map σ.toEmbedding = T.erase j₁ := by
      rw [Finset.map_erase, hTσ, Equiv.coe_toEmbedding, hσj]
    have hTer2 : (T.erase j').map σ.toEmbedding = T.erase j₂ := by
      rw [Finset.map_erase, hTσ, Equiv.coe_toEmbedding, hσj']
    have hinv := integral_pi_pi_comp_perm_perm (ι := ι) (κ := κ) weightLaw[γ] (Equiv.refl ι) σ
      (fun g => (f (colRatio[g](S, T, j)) - B g) * (f (colRatio[g](S, T, j')) - B g))
    simp only [Equiv.refl_apply] at hinv
    rw [← hinv]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only
    have hZ : Z[fun i l => g i (σ l)](S, T) = Z[g](S, T) := by
      have h := Finset.embeddingSum_comp (S := S) (T := T) (Equiv.refl ι).toEmbedding
        σ.toEmbedding g
      rw [Equiv.refl_toEmbedding, Finset.map_refl, hTσ] at h; exact h
    have hZ1 : Z[fun i l => g i (σ l)](S, T.erase j) = Z[g](S, T.erase j₁) := by
      have h := Finset.embeddingSum_comp (S := S) (T := T.erase j) (Equiv.refl ι).toEmbedding
        σ.toEmbedding g
      rw [Equiv.refl_toEmbedding, Finset.map_refl, hTer1] at h; exact h
    have hZ2 : Z[fun i l => g i (σ l)](S, T.erase j') = Z[g](S, T.erase j₂) := by
      have h := Finset.embeddingSum_comp (S := S) (T := T.erase j') (Equiv.refl ι).toEmbedding
        σ.toEmbedding g
      rw [Equiv.refl_toEmbedding, Finset.map_refl, hTer2] at h; exact h
    change (f (Z[fun i l => g i (σ l)](S, T.erase j) / Z[fun i l => g i (σ l)](S, T)) -
      B (fun i l => g i (σ l))) *
      (f (Z[fun i l => g i (σ l)](S, T.erase j') / Z[fun i l => g i (σ l)](S, T)) -
      B (fun i l => g i (σ l))) = _
    rw [hZ, hZ1, hZ2, hB_perm σ hTσ g]
  rw [integral_sq_avg_sub_eq hj₁ hint hdiag hoff]
  have hdiag_le : ∫ a, (f (colRatio[a](S, T, j₁)) - B a) ^ 2 ∂P ≤ 1 := by
    have h1 := hint j₁ hj₁ j₁ hj₁
    have h1' : Integrable (fun a => (f (colRatio[a](S, T, j₁)) - B a) ^ 2) P := by
      simpa only [sq] using h1
    calc ∫ a, (f (colRatio[a](S, T, j₁)) - B a) ^ 2 ∂P ≤ ∫ _ : ι → κ → ℝ, (1 : ℝ) ∂P :=
          integral_mono h1' (integrable_const 1) fun a => by
            have hf1 := hf01 (colRatio[a](S, T, j₁))
            exact (sq_le_one_iff_abs_le_one _).2 (abs_sub_le_iff.2
              ⟨by linarith [hf1.2, (hB_bd a).1], by linarith [hf1.1, (hB_bd a).2]⟩)
      _ = 1 := by simp
  have hTpos : (0 : ℝ) < T.card := Nat.cast_pos.2 (by omega)
  have hT2R : (2 : ℝ) ≤ T.card := by exact_mod_cast hT2
  have hcoeff_nn : 0 ≤ ((T.card : ℝ) - 1) / (T.card : ℝ) :=
    div_nonneg (by linarith) hTpos.le
  have hcoeff_le : ((T.card : ℝ) - 1) / (T.card : ℝ) ≤ 1 :=
    (div_le_one hTpos).2 (by linarith)
  have hoff_le := abs_integral_mul_sub_bar_u_le_uniformCost hγ hS hβ hs hγs hj₁ hj₂ hne hfK hf01
  have hoff_le' : ∫ a, (f (colRatio[a](S, T, j₁)) - B a) * (f (colRatio[a](S, T, j₂)) - B a) ∂P ≤
      (2 * K + 2 * K) * Real.sqrt (8 * (S.card : ℝ) ^ 2 / γ ^ 2 * (Cw / s)) :=
    (le_abs_self _).trans hoff_le
  have hpart1 : (T.card : ℝ)⁻¹ * ∫ a, (f (colRatio[a](S, T, j₁)) - B a) ^ 2 ∂P ≤ (T.card : ℝ)⁻¹ :=
    (mul_le_mul_of_nonneg_left hdiag_le (inv_nonneg.2 hTpos.le)).trans_eq (mul_one _)
  have hpart2 : ((T.card : ℝ) - 1) / (T.card : ℝ) *
      ∫ a, (f (colRatio[a](S, T, j₁)) - B a) * (f (colRatio[a](S, T, j₂)) - B a) ∂P ≤
      (2 * K + 2 * K) * Real.sqrt (8 * (S.card : ℝ) ^ 2 / γ ^ 2 * (Cw / s)) := by
    refine (mul_le_mul_of_nonneg_left hoff_le' hcoeff_nn).trans ?_
    exact (mul_le_mul_of_nonneg_right hcoeff_le (by positivity)).trans_eq (one_mul _)
  exact add_le_add hpart1 hpart2

end Lemma754

/-! ### Section 4: Row-ratio analogue of Lemma 7.5.4 and Corollary 7.5.5 (truncated at `b`) -/

section Lemma754Row

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Helper: given two random column-ratio vectors `u₁, u₂` on `T` taking values in `[0, 1]` with
`∑_{j ∈ T} u₁ j = ∑_{j ∈ T} u₂ j ≥ s + 2` a.s., integrating the squared difference of
`r ↦ (∑_{j ∈ T} r j * u j)⁻¹` over an independent fresh row `r` with uniform-cost weights bounds
the expectation by `C_u * |T| * δ` whenever `E (u₁ j - u₂ j)² ≤ δ` for every `j ∈ T`. -/
private theorem integral_integral_sq_inv_sum_sub_le_uniformCost {γ s : ℝ} (hγ : 1 ≤ γ)
    (hγs : 24 * γ ≤ s) {T : Finset κ} (hT : T.Nonempty)
    (u₁ u₂ : (ι → κ → ℝ) → κ → ℝ)
    (hm₁ : ∀ j ∈ T, Measurable (fun a => u₁ a j)) (hm₂ : ∀ j ∈ T, Measurable (fun a => u₂ a j))
    (hu : ∀ᵐ a ∂weightMatrixLaw[ι, κ, γ],
      (∀ j ∈ T, u₁ a j ∈ Set.Icc (0 : ℝ) 1 ∧ u₂ a j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ j ∈ T, u₁ a j = ∑ j ∈ T, u₂ a j) ∧ s + 2 ≤ ∑ j ∈ T, u₁ a j)
    {δ : ℝ} (hδ : ∀ j ∈ T, ∫ a, (u₁ a j - u₂ a j) ^ 2 ∂weightMatrixLaw[ι, κ, γ] ≤ δ)
    (hint_u : ∀ j ∈ T, Integrable (fun a => (u₁ a j - u₂ a j) ^ 2) weightMatrixLaw[ι, κ, γ]) :
    let P := weightMatrixLaw[ι, κ, γ]
    let Q := Measure.pi fun _ : κ => weightLaw[γ]
    let Cu := 2 * (2 * exp 1) ^ 4 * γ ^ 3 / s ^ 4 +
      80 * (2 * exp 1) ^ 6 * (T.card : ℝ) * γ ^ 4 / s ^ 6
    ∫ a, ∫ r, ((∑ j ∈ T, r j * u₁ a j)⁻¹ - (∑ j ∈ T, r j * u₂ a j)⁻¹) ^ 2 ∂Q ∂P ≤
      Cu * (T.card : ℝ) * δ := by
  intro P Q Cu
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hs0 : 0 < s := by linarith
  have hTR : (0 : ℝ) < T.card := Nat.cast_pos.2 (card_pos.2 hT)
  let _ : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul γ
  let F_w (u : κ → ℝ) (r : κ → ℝ) : ℝ := (∑ j ∈ T, r j * u j)⁻¹
  have hlower_r : ∀ᵐ r ∂Q, ∀ j : κ, exp (-γ) ≤ r j :=
    ae_all_iff.2 fun j => (measurePreserving_eval (fun _ : κ =>
      weightLaw[γ]) j).quasiMeasurePreserving.ae
      ((ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => ht.1)
  have hinner : ∀ᵐ a ∂P, ∫ r, (F_w (u₁ a) r - F_w (u₂ a) r) ^ 2 ∂Q ≤
      Cu * ∑ j ∈ T, (u₁ a j - u₂ a j) ^ 2 := by
    filter_upwards [hu] with a ⟨hu01, hueq, hus⟩
    have : Nonempty {j // j ∈ T} := ⟨⟨hT.choose, hT.choose_spec⟩⟩
    let QT := Measure.pi fun _ : {j // j ∈ T} => weightLaw[γ]
    have hmpT : MeasurePreserving (fun (r : κ → ℝ) (j : {j // j ∈ T}) => r j.1) Q QT :=
      measurePreserving_pi_comp_injective weightLaw[γ] Subtype.val_injective
    let G (v : {j // j ∈ T} → ℝ) : ℝ :=
      ((∑ j : {j // j ∈ T}, v j * u₁ a j.1)⁻¹ - (∑ j : {j // j ∈ T}, v j * u₂ a j.1)⁻¹) ^ 2
    have hG_eq : ∀ r : κ → ℝ, (F_w (u₁ a) r - F_w (u₂ a) r) ^ 2 = G (fun j => r j.1) := fun r => by
      simp only [F_w, G]
      rw [Finset.sum_coe_sort T (fun j => r j * u₁ a j),
        Finset.sum_coe_sort T (fun j => r j * u₂ a j)]
    have hG_meas : Measurable G := by fun_prop
    have hlower_v : ∀ᵐ v ∂QT, ∀ j : {j // j ∈ T}, exp (-γ) ≤ v j :=
      ae_all_iff.2 fun j => (measurePreserving_eval (fun _ : {j // j ∈ T} =>
        weightLaw[γ]) j).quasiMeasurePreserving.ae
        ((ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => ht.1)
    have hG_int : Integrable G QT := by
      refine Integrable.of_bound hG_meas.aestronglyMeasurable ((2 * (exp (-γ) * s)⁻¹) ^ 2)
        (hlower_v.mono fun v hv => ?_)
      have hS1 : exp (-γ) * s ≤ ∑ j : {j // j ∈ T}, v j * u₁ a j.1 := calc
        exp (-γ) * s ≤ exp (-γ) * ∑ j ∈ T, u₁ a j :=
          mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
        _ = ∑ j : {j // j ∈ T}, exp (-γ) * u₁ a j.1 := by
          rw [mul_sum, ← Finset.sum_coe_sort T (fun j => exp (-γ) * u₁ a j)]
        _ ≤ ∑ j : {j // j ∈ T}, v j * u₁ a j.1 :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hv j) (hu01 j.1 j.2).1.1
      have hS2 : exp (-γ) * s ≤ ∑ j : {j // j ∈ T}, v j * u₂ a j.1 := calc
        exp (-γ) * s ≤ exp (-γ) * ∑ j ∈ T, u₂ a j :=
          mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
        _ = ∑ j : {j // j ∈ T}, exp (-γ) * u₂ a j.1 := by
          rw [mul_sum, ← Finset.sum_coe_sort T (fun j => exp (-γ) * u₂ a j)]
        _ ≤ ∑ j : {j // j ∈ T}, v j * u₂ a j.1 :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hv j) (hu01 j.1 j.2).2.1
      have hpos : 0 < exp (-γ) * s := mul_pos (exp_pos _) hs0
      have h1 : (∑ j : {j // j ∈ T}, v j * u₁ a j.1)⁻¹ ≤ (exp (-γ) * s)⁻¹ := inv_anti₀ hpos hS1
      have h2 : (∑ j : {j // j ∈ T}, v j * u₂ a j.1)⁻¹ ≤ (exp (-γ) * s)⁻¹ := inv_anti₀ hpos hS2
      have h01 : 0 ≤ (∑ j : {j // j ∈ T}, v j * u₁ a j.1)⁻¹ := inv_nonneg.2 (hpos.le.trans hS1)
      have h02 : 0 ≤ (∑ j : {j // j ∈ T}, v j * u₂ a j.1)⁻¹ := inv_nonneg.2 (hpos.le.trans hS2)
      dsimp only [G]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩) 2
    simp_rw [hG_eq]
    have hcomp : ∫ r, G (fun j => r j.1) ∂Q = ∫ v, G v ∂QT := by
      rw [← integral_map hmpT.measurable.aemeasurable
        (by rw [hmpT.map_eq]; exact hG_int.aestronglyMeasurable), hmpT.map_eq]
    rw [hcomp]
    have hlin : ∫⁻ v, edist ((∑ j : {j // j ∈ T}, v j * u₁ a j.1)⁻¹)
          ((∑ j : {j // j ∈ T}, v j * u₂ a j.1)⁻¹) ^ 2 ∂QT ≤
        ENNReal.ofReal ((2 * (2 * exp 1) ^ 4 * (Fintype.card {j // j ∈ T} : ℝ) * γ ^ 3 / s ^ 4 +
          80 * (2 * exp 1) ^ 6 * (Fintype.card {j // j ∈ T} : ℝ) ^ 2 * γ ^ 4 / s ^ 6)) *
          ((Fintype.card {j // j ∈ T} : ℝ≥0∞)⁻¹ *
            ∑ j : {j // j ∈ T}, edist (u₁ a j.1) (u₂ a j.1) ^ 2) :=
      lintegral_edist_sq_inv_sum_le_uniformCost (κ := {j // j ∈ T}) hγ hγs
        (u := fun j => u₁ a j.1) (u' := fun j => u₂ a j.1)
        (fun j => (hu01 j.1 j.2).1) (fun j => (hu01 j.1 j.2).2)
        (by rw [Finset.sum_coe_sort T (u₁ a), Finset.sum_coe_sort T (u₂ a)]; exact hueq)
        (by rw [Finset.sum_coe_sort T (u₁ a)]; exact hus)
    have hLHS' : ∫⁻ v, edist ((∑ j : {j // j ∈ T}, v j * u₁ a j.1)⁻¹)
          ((∑ j : {j // j ∈ T}, v j * u₂ a j.1)⁻¹) ^ 2 ∂QT =
        ENNReal.ofReal (∫ v, G v ∂QT) := by
      rw [ofReal_integral_eq_lintegral_ofReal hG_int (Eventually.of_forall fun _ => sq_nonneg _)]
      refine lintegral_congr fun v => ?_
      rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have hRHS' : ENNReal.ofReal ((2 * (2 * exp 1) ^ 4 * (Fintype.card {j // j ∈ T} : ℝ) *
      γ ^ 3 / s ^ 4 +
          80 * (2 * exp 1) ^ 6 * (Fintype.card {j // j ∈ T} : ℝ) ^ 2 * γ ^ 4 / s ^ 6)) *
          ((Fintype.card {j // j ∈ T} : ℝ≥0∞)⁻¹ *
            ∑ j : {j // j ∈ T}, edist (u₁ a j.1) (u₂ a j.1) ^ 2) =
        ENNReal.ofReal (Cu * ∑ j ∈ T, (u₁ a j - u₂ a j) ^ 2) := by
      have hsum_eq : ∑ j : {j // j ∈ T}, edist (u₁ a j.1) (u₂ a j.1) ^ 2 =
          ENNReal.ofReal (∑ j ∈ T, (u₁ a j - u₂ a j) ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
          ← Finset.sum_coe_sort T (fun j => ENNReal.ofReal ((u₁ a j - u₂ a j) ^ 2))]
        refine sum_congr rfl fun j _ => ?_
        rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [hsum_eq, Fintype.card_coe, ← ENNReal.ofReal_natCast T.card,
        ← ENNReal.ofReal_inv_of_pos hTR, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp only [Cu]; field_simp
    rw [hLHS', hRHS'] at hlin
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hlin
  have hmeas_int : Measurable (fun a => ∫ r, (F_w (u₁ a) r - F_w (u₂ a) r) ^ 2 ∂Q) := by
    have hm : Measurable (fun p : (ι → κ → ℝ) × (κ → ℝ) =>
        (F_w (u₁ p.1) p.2 - F_w (u₂ p.1) p.2) ^ 2) := by
      have h1 : Measurable (fun p : (ι → κ → ℝ) × (κ → ℝ) => ∑ j ∈ T, p.2 j * u₁ p.1 j) :=
        Finset.measurable_sum T fun j hj =>
          ((measurable_pi_apply j).comp measurable_snd).mul ((hm₁ j hj).comp measurable_fst)
      have h2 : Measurable (fun p : (ι → κ → ℝ) × (κ → ℝ) => ∑ j ∈ T, p.2 j * u₂ p.1 j) :=
        Finset.measurable_sum T fun j hj =>
          ((measurable_pi_apply j).comp measurable_snd).mul ((hm₂ j hj).comp measurable_fst)
      exact (h1.inv.sub h2.inv).pow_const 2
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hCu_nn : 0 ≤ Cu := by dsimp only [Cu]; positivity
  have hint_lhs : Integrable (fun a => ∫ r, (F_w (u₁ a) r - F_w (u₂ a) r) ^ 2 ∂Q) P := by
    refine Integrable.mono' ((integrable_finsetSum T hint_u).const_mul Cu)
      hmeas_int.aestronglyMeasurable (hinner.mono fun a ha => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact ha
  calc ∫ a, ∫ r, (F_w (u₁ a) r - F_w (u₂ a) r) ^ 2 ∂Q ∂P
      ≤ ∫ a, (Cu * ∑ j ∈ T, (u₁ a j - u₂ a j) ^ 2) ∂P :=
        integral_mono_ae hint_lhs ((integrable_finsetSum T hint_u).const_mul Cu) hinner
    _ = Cu * ∑ j ∈ T, ∫ a, (u₁ a j - u₂ a j) ^ 2 ∂P := by
        rw [integral_const_mul, integral_finsetSum T hint_u]
    _ ≤ Cu * ∑ _j ∈ T, δ := mul_le_mul_of_nonneg_left (sum_le_sum hδ) hCu_nn
    _ = Cu * (T.card : ℝ) * δ := by rw [sum_const, nsmul_eq_mul]; ring

/-- **Quantitative row-ratio analogue of Lemma 7.5.4 (for truncated `w`).**
For `γ ≥ 1`, `s + 2 ≤ |T| - |S|`, `24 γ ≤ s`, distinct rows `i₁, i₂ ∈ S`, `b > 0`, and any
`K`-Lipschitz `f : ℝ → ℝ` with values in `[0, 1]`, writing `g x = f (min x b)` and
`B_w a = ∫ r, g ((∑ j ∈ T, r j * u_{S,T}(j))⁻¹) ∂Q`, we have
`|E [(g(w(i₁)) - B_w)(g(w(i₂)) - B_w)]| ≤ 4 K √(4 * (Cu * (1 + |T| / γ)) + 2 * ...)`
More precisely, using `integral_sq_inv_sub_inv_le_of_sum_sub_eq_one` for the 1-row and 2-row
shifts (where `∑(u_{S-i₁-i₂} - u_{S-i₁}) = 1` and `∑(u_{S-i₁-i₂} - u_S) = 2`):
`E (w(i₁) - w₀(i₁))² ≤ Cw / s` and `E (B_w - B_w0)² ≤ K² * 4 * Cw / s`!
Wait: the bound is even cleaner! `w(i₁) - w₀(i₁)` is literally `w_{S,T}(i₁) - w_{S-i₂,T}(i₁)`
which is bounded by `Cw / s` by (7.49) (`integral_sq_sub_cavityW_erase_row_le_uniformCost`)!
And `B_w - B_w0` is bounded by `K² * 4 * Cw / s` via `integral_sq_inv_sub_inv_le` applied to
`u_{S,T}` and `u_{S-i₁-i₂,T}` (which differ by `∑ = 2`, `∑ d² ≤ 4` by monotonicity)! -/
theorem abs_integral_mul_sub_bar_w_le_uniformCost {γ s : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} {T : Finset κ}
    (hs : s + 2 ≤ (T.card - S.card : ℕ)) (hγs : 24 * γ ≤ s)
    {i₁ i₂ : ι} (hi₁ : i₁ ∈ S) (hi₂ : i₂ ∈ S) (hi : i₁ ≠ i₂)
    {b : ℝ} {f : ℝ → ℝ} {K : NNReal} (hfK : LipschitzWith K f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    let P := weightMatrixLaw[ι, κ, γ]
    let Q := Measure.pi fun _ : κ => weightLaw[γ]
    let g : ℝ → ℝ := fun x => f (min x b)
    let B (a : ι → κ → ℝ) : ℝ :=
      ∫ r, g ((∑ j ∈ T, r j * colRatio[a](S, T, j))⁻¹) ∂Q
    let Cw := 6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6
    |∫ a, (g (rowRatio[a](S, T, i₁)) - B a) * (g (rowRatio[a](S, T, i₂)) - B a) ∂P| ≤
      (2 * K + 2 * K) * Real.sqrt (4 * (Cw / s)) := by
  intro P Q g B Cw
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hs0 : 0 < s := by linarith
  have hST : S.card ≤ T.card := by
    by_contra! h
    have hz : T.card - S.card = 0 := Nat.sub_eq_zero_of_le h.le
    rw [hz, Nat.cast_zero] at hs
    linarith
  let _ : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul γ
  have hgK : LipschitzWith K g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine (hfK.dist_le_mul (min x b) (min y b)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg K)
    rw [Real.dist_eq, Real.dist_eq]
    have hxy : x - y ≤ |x - y| := le_abs_self _
    have hyx : -(x - y) ≤ |x - y| := neg_le_abs _
    rcases le_total x b with hx | hx <;> rcases le_total y b with hy | hy
    · rw [min_eq_left hx, min_eq_left hy]
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right hx, min_eq_right hy, sub_self, abs_zero]; exact abs_nonneg _
  have hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x => hf01 (min x b)
  set S₂ := (S.erase i₁).erase i₂
  let F_w (u : κ → ℝ) (r : κ → ℝ) : ℝ := (∑ j ∈ T, r j * u j)⁻¹
  let uFull (a : ι → κ → ℝ) (j : κ) : ℝ := colRatio[a](S, T, j)
  let uTwo (a : ι → κ → ℝ) (j : κ) : ℝ := colRatio[a](S₂, T, j)
  let W (a : ι → κ → ℝ) : ℝ := rowRatio[a](S, T, i₁)
  let W' (a : ι → κ → ℝ) : ℝ := rowRatio[a](S, T, i₂)
  let W₀ (a : ι → κ → ℝ) : ℝ := F_w (uTwo a) (a i₁)
  let W₀' (a : ι → κ → ℝ) : ℝ := F_w (uTwo a) (a i₂)
  let B₀ (a : ι → κ → ℝ) : ℝ := ∫ r, g (F_w (uTwo a) r) ∂Q
  -- Step 1: E [(g(W₀) - B₀)(g(W₀') - B₀)] = 0 by two-row independence
  have hF_meas : Measurable (fun p : (ι → κ → ℝ) × (κ → ℝ) => g (F_w (uTwo p.1) p.2)) := by
    have hm1 : Measurable (fun p : (ι → κ → ℝ) × (κ → ℝ) =>
        ∑ j ∈ T, p.2 j * colRatio[p.1](S₂, T, j)) :=
      Finset.measurable_sum T fun j _ =>
        ((measurable_pi_apply j).comp measurable_snd).mul
          (((measurable_embeddingSum S₂ (T.erase j)).div (measurable_embeddingSum S₂ T)).comp
            measurable_fst)
    exact hgK.continuous.measurable.comp hm1.inv
  have hB₀_meas : Measurable B₀ := hF_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hB_meas : Measurable B := by
    have hm : Measurable (fun p : (ι → κ → ℝ) × (κ → ℝ) => g (F_w (uFull p.1) p.2)) := by
      have hm1 : Measurable (fun p : (ι → κ → ℝ) × (κ → ℝ) =>
          ∑ j ∈ T, p.2 j * colRatio[p.1](S, T, j)) :=
        Finset.measurable_sum T fun j _ =>
          ((measurable_pi_apply j).comp measurable_snd).mul
            (((measurable_embeddingSum S (T.erase j)).div (measurable_embeddingSum S T)).comp
              measurable_fst)
      exact hgK.continuous.measurable.comp hm1.inv
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hB_bd : ∀ a, 0 ≤ B a ∧ B a ≤ 1 := fun a =>
    ⟨integral_nonneg fun _ => (hg01 _).1, by
      have hm_a : Measurable (fun r : κ → ℝ => g (F_w (uFull a) r)) :=
        hgK.continuous.measurable.comp (Finset.measurable_sum T fun j _ =>
          (measurable_pi_apply j).mul_const _).inv
      have hint_a : Integrable (fun r => g (F_w (uFull a) r)) Q :=
        Integrable.of_bound hm_a.aestronglyMeasurable 1
          (Eventually.of_forall fun r => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hg01 _).1]; exact (hg01 _).2)
      calc B a ≤ ∫ _ : κ → ℝ, (1 : ℝ) ∂Q :=
            integral_mono hint_a (integrable_const 1) (fun _ => (hg01 _).2)
        _ = 1 := by simp⟩
  have hB₀_bd : ∀ a, 0 ≤ B₀ a ∧ B₀ a ≤ 1 := fun a =>
    ⟨integral_nonneg fun _ => (hg01 _).1, by
      have hm_a : Measurable (fun r : κ → ℝ => g (F_w (uTwo a) r)) :=
        hgK.continuous.measurable.comp (Finset.measurable_sum T fun j _ =>
          (measurable_pi_apply j).mul_const _).inv
      have hint_a : Integrable (fun r => g (F_w (uTwo a) r)) Q :=
        Integrable.of_bound hm_a.aestronglyMeasurable 1
          (Eventually.of_forall fun r => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hg01 _).1]; exact (hg01 _).2)
      calc B₀ a ≤ ∫ _ : κ → ℝ, (1 : ℝ) ∂Q :=
            integral_mono hint_a (integrable_const 1) (fun _ => (hg01 _).2)
        _ = 1 := by simp⟩
  have hZ_ind : ∀ (B' : Finset κ) (a : ι → κ → ℝ) (r₁ r₂ : κ → ℝ),
      Z[Function.update (Function.update a i₁ r₁) i₂ r₂](S₂, B') = Z[a](S₂, B') :=
    fun B' a r₁ r₂ =>
      Finset.embeddingSum_congr (S := S₂) (T := B')
        (a := Function.update (Function.update a i₁ r₁) i₂ r₂) (b := a)
        fun i hiS₂ j _ => by
          have hne2 : i ≠ i₂ := ne_of_mem_erase hiS₂
          have hne1 : i ≠ i₁ := ne_of_mem_erase (mem_of_mem_erase hiS₂)
          exact congrFun (by rw [Function.update_of_ne hne2, Function.update_of_ne hne1]) j
  have huTwo_ind : ∀ (a : ι → κ → ℝ) (r₁ r₂ : κ → ℝ),
      uTwo (Function.update (Function.update a i₁ r₁) i₂ r₂) = uTwo a :=
    fun a r₁ r₂ => funext fun j => by simp only [uTwo, hZ_ind]
  have hzero : ∫ a, (g (W₀ a) - B₀ a) * (g (W₀' a) - B₀ a) ∂P = 0 :=
    integral_mul_sub_eq_zero_of_two_rows (ρ := weightLaw[γ]) hi
      (φ₁ := fun a r => g (F_w (uTwo a) r)) (φ₂ := fun a r => g (F_w (uTwo a) r))
      hF_meas hF_meas hB₀_meas
      (fun a r => by rw [abs_of_nonneg (hg01 _).1]; exact (hg01 _).2)
      (fun a r => by rw [abs_of_nonneg (hg01 _).1]; exact (hg01 _).2)
      (fun a => by rw [abs_of_nonneg (hB₀_bd a).1]; exact (hB₀_bd a).2)
      (fun a r₁ r₂ r => by simp only [huTwo_ind])
      (fun a r₁ r₂ r => by simp only [huTwo_ind])
      (fun a r₁ r₂ => by simp only [B₀, huTwo_ind])
      (fun _ => rfl)
  -- Step 2: Notice W₀ a = rowRatio[a](S.erase i₂, T, i₁) a.e. (by (7.28)!)
  -- Therefore E (W - W₀)² = E (w_{S,T}(i₁) - w_{S-i₂,T}(i₁))² ≤ Cw / s by (7.49)!
  have hae_pos : ∀ᵐ a ∂P, ∀ x y, exp (-γ) ≤ a x y :=
    ae_forall_forall_pi_pi (ι := ι) (κ := κ)
      ((ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => ht.1)
  have hS₂_le : S₂.card ≤ T.card :=
    (card_le_card ((erase_subset _ _).trans (erase_subset _ _))).trans hST
  have hW₀_eq : ∀ᵐ a ∂P, W₀ a = rowRatio[a](S.erase i₂, T, i₁) := by
    filter_upwards [hae_pos] with a ha
    have hi₁' : i₁ ∈ S.erase i₂ := mem_erase.2 ⟨hi, hi₁⟩
    have hZ0 : Z[a]((S.erase i₂).erase i₁, T) ≠ 0 := by
      rw [erase_right_comm]
      exact (Finset.embeddingSum_pos (fun x _ y _ => (exp_pos (-γ)).trans_le (ha x y)) hS₂_le).ne'
    rw [embeddingSum_erase_row_div_eq_inv _ hi₁' hZ0]
    dsimp only [W₀, F_w, uTwo]
    rw [erase_right_comm]
  have hW_W₀ : ∫ a, (W a - W₀ a) ^ 2 ∂P ≤ Cw / s := by
    have hcongr : ∫ a, (W a - W₀ a) ^ 2 ∂P =
        ∫ a, (rowRatio[a](S, T, i₁) - rowRatio[a](S.erase i₂, T, i₁)) ^ 2 ∂P :=
      integral_congr_ae (hW₀_eq.mono fun a ha => by dsimp only; rw [ha])
    rw [hcongr]
    have hi₂' : i₂ ∈ S.erase i₁ := mem_erase.2 ⟨hi.symm, hi₂⟩
    have hs' : s + 2 ≤ (T.card - (S.erase i₁).card : ℕ) := by
      have hle : (T.card - S.card : ℕ) ≤ (T.card - (S.erase i₁).card : ℕ) := by
        have := card_erase_of_mem hi₁; omega
      exact hs.trans (Nat.cast_le.2 hle)
    exact integral_sq_sub_cavityW_erase_row_le_uniformCost hγ hi₁ hi₂' hs' hγs
  have hW'_W₀' : ∫ a, (W' a - W₀' a) ^ 2 ∂P ≤ Cw / s := by
    have hW₀'_eq : ∀ᵐ a ∂P, W₀' a = rowRatio[a](S.erase i₁, T, i₂) := by
      filter_upwards [hae_pos] with a ha
      have hi₂' : i₂ ∈ S.erase i₁ := mem_erase.2 ⟨hi.symm, hi₂⟩
      have hZ0 : Z[a]((S.erase i₁).erase i₂, T) ≠ 0 :=
        (Finset.embeddingSum_pos (fun x _ y _ => (exp_pos (-γ)).trans_le (ha x y)) hS₂_le).ne'
      rw [embeddingSum_erase_row_div_eq_inv _ hi₂' hZ0]
    have hcongr : ∫ a, (W' a - W₀' a) ^ 2 ∂P =
        ∫ a, (rowRatio[a](S, T, i₂) - rowRatio[a](S.erase i₁, T, i₂)) ^ 2 ∂P :=
      integral_congr_ae (hW₀'_eq.mono fun a ha => by dsimp only; rw [ha])
    rw [hcongr]
    have hi₁' : i₁ ∈ S.erase i₂ := mem_erase.2 ⟨hi, hi₁⟩
    have hs' : s + 2 ≤ (T.card - (S.erase i₂).card : ℕ) := by
      have hle : (T.card - S.card : ℕ) ≤ (T.card - (S.erase i₂).card : ℕ) := by
        have := card_erase_of_mem hi₂; omega
      exact hs.trans (Nat.cast_le.2 hle)
    exact integral_sq_sub_cavityW_erase_row_le_uniformCost hγ hi₂ hi₁' hs' hγs
  -- Step 3: Bound E (B - B₀)² ≤ K² * 4 * (Cw / s) via Jensen + triangle with u_{S-i₁,T}
  have hB_B₀ : ∫ a, (B a - B₀ a) ^ 2 ∂P ≤ (K : ℝ) ^ 2 * (4 * (Cw / s)) := by
    -- Pointwise a.e., for each a, ∫ r, (F_w (uFull a) r - F_w (uTwo a) r)² ∂Q ≤ 4 * (Cw / s)
    -- Proof: for a with positive entries, uFull ≤ uOne ≤ uTwo with ∑(uOne - uFull) = 1 and
    -- ∑(uTwo - uOne) = 1, so each step is ≤ Cw / s by integral_sq_inv_sub_inv_le_of_sum_sub_eq_one!
    let uOne (a : ι → κ → ℝ) (j : κ) : ℝ := colRatio[a](S.erase i₁, T, j)
    have hstep_rec : ∀ (A : Finset ι) (l : ι), l ∈ A → A.card ≤ T.card →
        s + 2 ≤ (T.card - A.card : ℕ) →
        ∀ a : ι → κ → ℝ, (∀ x y, exp (-γ) ≤ a x y) →
        ∫ r, (F_w (fun j => colRatio[a](A, T, j)) r -
          F_w (fun j => colRatio[a](A.erase l, T, j)) r) ^ 2 ∂Q ≤ Cw / s := by
      intro A l hl hAT hsA a ha
      have ha0 : ∀ x ∈ A, ∀ y ∈ T, 0 ≤ a x y := fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le
      have ha0' : ∀ x ∈ A.erase l, ∀ y ∈ T, 0 ≤ a x y := fun
        x _ y _ => ha0 x (mem_of_mem_erase ‹_›) y ‹_›
      have hZA : Z[a](A, T) ≠ 0 :=
        (Finset.embeddingSum_pos (fun x _ y _ => (exp_pos (-γ)).trans_le (ha x y)) hAT).ne'
      have hZA' : Z[a](A.erase l, T) ≠ 0 :=
        (Finset.embeddingSum_pos (fun x _ y _ => (exp_pos (-γ)).trans_le (ha x y))
          ((card_le_card (erase_subset _ _)).trans hAT)).ne'
      let uA : κ → ℝ := fun j => if j ∈ T then colRatio[a](A, T, j) else 0
      let uA' : κ → ℝ := fun j => if j ∈ T then colRatio[a](A.erase l, T, j) else 0
      have huA01 : ∀ j, uA j ∈ Set.Icc (0 : ℝ) 1 := fun j => by
        by_cases hj : j ∈ T
        · simp only [uA, ite_eq_left hj, Set.mem_Icc]
          exact ⟨embeddingSum_erase_div_nonneg ha0, embeddingSum_erase_div_le_one ha0⟩
        · simp [uA, hj]
      have huA'01 : ∀ j, uA' j ∈ Set.Icc (0 : ℝ) 1 := fun j => by
        by_cases hj : j ∈ T
        · simp only [uA', ite_eq_left hj, Set.mem_Icc]
          exact ⟨embeddingSum_erase_div_nonneg ha0', embeddingSum_erase_div_le_one ha0'⟩
        · simp [uA', hj]
      have hle_u : ∀ j, uA j ≤ uA' j := fun j => by
        by_cases hj : j ∈ T
        · simp only [uA, uA', ite_eq_left hj]
          exact embeddingSum_erase_div_le_erase_row_div ha0 l j
        · simp [uA, uA', hj]
      have hsum_A : ∑ j, uA j = (T.card - A.card : ℕ) := by
        have : ∑ j, uA j = ∑ j ∈ T, colRatio[a](A, T, j) := by
          simp only [uA, ← sum_filter, filter_mem_eq_inter, univ_inter]
        rw [this, sum_embeddingSum_erase_div a hZA]
      have hsum_diff : ∑ j, (uA' j - uA j) = 1 := by
        have : ∑ j, (uA' j - uA j) =
          ∑ j ∈ T, (colRatio[a](A.erase l, T, j) - colRatio[a](A, T, j)) := by
          have h1 : ∀ j, uA' j - uA j =
            if j ∈ T then colRatio[a](A.erase l, T, j) - colRatio[a](A, T, j) else 0 :=
            fun j => by by_cases hj : j ∈ T <;> simp [uA, uA', hj]
          simp_rw [h1, ← sum_filter, filter_mem_eq_inter, univ_inter]
        rw [this]
        exact sum_sub_embeddingSum_erase_row_div ha0 hl hZA
      have h01_w : ∀ᵐ t ∂weightLaw[γ], t ∈ Set.Icc (0 : ℝ) 1 :=
        (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => ⟨(exp_pos (-γ)).le.trans ht.1, ht.2⟩
      have hθs : 12 ≤ (2 * γ)⁻¹ * s := by
        rw [← div_eq_inv_mul]; exact (le_div_iff₀ (by positivity)).2 (by linarith)
      have hbound := integral_sq_inv_sub_inv_le_of_sum_sub_eq_one h01_w
        (integral_map_exp_neg_mul_le hγ0) (integral_sq_map_exp_neg_mul_le hγ0) (by positivity)
        (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht)
        huA'01 huA01 hle_u hsum_diff (hsum_A ▸ hsA) hθs
      have hEq : ∀ r : κ → ℝ, (F_w (fun j => colRatio[a](A, T, j)) r -
            F_w (fun j => colRatio[a](A.erase l, T, j)) r) ^ 2 =
          (1 / ∑ j, uA' j * r j - 1 / ∑ j, uA j * r j) ^ 2 := fun r => by
        have h1 : ∑ j ∈ T, r j * colRatio[a](A, T, j) = ∑ j, uA j * r j := by
          have : ∑ j, uA j * r j = ∑ j ∈ T, colRatio[a](A, T, j) * r j := by
            simp only [uA, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
          rw [this]; exact sum_congr rfl fun j _ => mul_comm _ _
        have h2 : ∑ j ∈ T, r j * colRatio[a](A.erase l, T, j) = ∑ j, uA' j * r j := by
          have : ∑ j, uA' j * r j = ∑ j ∈ T, colRatio[a](A.erase l, T, j) * r j := by
            simp only [uA', ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
          rw [this]; exact sum_congr rfl fun j _ => mul_comm _ _
        dsimp only [F_w]
        rw [h1, h2, one_div, one_div]
        ring
      simp_rw [hEq]
      refine hbound.trans ?_
      -- Same algebra as uniformCost_reciprocal_bound_le_div
      have hs1 : 1 ≤ s := by linarith
      have h1 : (1 / γ) ^ 2 ≤ 1 / γ := by
        have h := one_div_le_one_div_of_le zero_lt_one hγ
        simpa [pow_two] using mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1 / γ)
      have hm : (1 / γ) ^ 2 + 1 / (2 * γ) ≤ 3 / (2 * γ) := by
        calc _ ≤ 1 / γ + 1 / (2 * γ) := add_le_add h1 le_rfl
          _ = _ := by field_simp; ring
      have hpow (n : ℕ) : (exp 1 / ((2 * γ)⁻¹ * s)) ^ n = (2 * exp 1) ^ n * (γ / s) ^ n := by
        rw [← mul_pow]; congr 1; field_simp
      have hratio : γ / s ≤ 1 := (div_le_one₀ hs0).2 (by linarith)
      have hleft : 4 * (exp 1 / ((2 * γ)⁻¹ * s)) ^ 4 * ((1 / γ) ^ 2 + 1 / (2 * γ)) ≤
          (6 * (2 * exp 1) ^ 4 / s) * (γ / s) ^ 3 := by
        calc _ ≤ 4 * (exp 1 / ((2 * γ)⁻¹ * s)) ^ 4 * (3 / (2 * γ)) :=
              mul_le_mul_of_nonneg_left hm (by positivity)
          _ = _ := by rw [hpow]; field_simp; ring
      have hright : 80 * (1 / γ) ^ 2 * (exp 1 / ((2 * γ)⁻¹ * s)) ^ 6 ≤
          (80 * (2 * exp 1) ^ 6 / s) * (γ / s) ^ 3 := by
        calc _ = (80 * (2 * exp 1) ^ 6 / s) * ((γ / s) ^ 4 * (1 / s)) := by rw [hpow]; field_simp
          _ ≤ _ := by
            have hs' : 1 / s ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one hs1
            have hratio' : (γ / s) ^ 4 ≤ (γ / s) ^ 3 := by
              rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hratio
            exact mul_le_mul_of_nonneg_left
              ((mul_le_of_le_one_right (by positivity) hs').trans hratio') (by positivity)
      have hsum_le : 4 * (exp 1 / ((2 * γ)⁻¹ * s)) ^ 4 * ((1 / γ) ^ 2 + 1 / (2 * γ)) +
          80 * (1 / γ) ^ 2 * (exp 1 / ((2 * γ)⁻¹ * s)) ^ 6 ≤ (Cw / s) * (γ / s) ^ 3 := by
        dsimp only [Cw]; rw [add_div, add_mul]; exact add_le_add hleft hright
      refine hsum_le.trans (mul_le_of_le_one_right (by positivity) ?_)
      simpa using pow_le_pow_left₀ (by positivity : 0 ≤ γ / s) hratio 3
    -- Now pointwise a.e., (B a - B₀ a)² ≤ K² * 4 * (Cw / s)
    have hpt_ae : ∀ᵐ a ∂P, (B a - B₀ a) ^ 2 ≤ (K : ℝ) ^ 2 * (4 * (Cw / s)) := by
      filter_upwards [hae_pos] with a ha
      have hstep1 := hstep_rec S i₁ hi₁ hST hs a ha
      have hi₂' : i₂ ∈ S.erase i₁ := mem_erase.2 ⟨hi.symm, hi₂⟩
      have hS1_le : (S.erase i₁).card ≤ T.card := (card_le_card (erase_subset _ _)).trans hST
      have hs1 : s + 2 ≤ (T.card - (S.erase i₁).card : ℕ) := by
        have hle : (T.card - S.card : ℕ) ≤ (T.card - (S.erase i₁).card : ℕ) := by
          have := card_erase_of_mem hi₁; omega
        exact hs.trans (Nat.cast_le.2 hle)
      have hstep2 := hstep_rec (S.erase i₁) i₂ hi₂' hS1_le hs1 a ha
      -- Bound (B a - B₀ a)² ≤ K² (2 hstep1 + 2 hstep2)
      have hm1 : Measurable (fun r : κ → ℝ => g (F_w (uFull a) r)) :=
        hgK.continuous.measurable.comp (Finset.measurable_sum T fun j _ =>
          (measurable_pi_apply j).mul_const _).inv
      have hm2 : Measurable (fun r : κ → ℝ => g (F_w (uTwo a) r)) :=
        hgK.continuous.measurable.comp (Finset.measurable_sum T fun j _ =>
          (measurable_pi_apply j).mul_const _).inv
      have hint1 : Integrable (fun r => g (F_w (uFull a) r)) Q :=
        Integrable.of_bound hm1.aestronglyMeasurable 1 (Eventually.of_forall fun r => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg01 _).1]; exact (hg01 _).2)
      have hint2 : Integrable (fun r => g (F_w (uTwo a) r)) Q :=
        Integrable.of_bound hm2.aestronglyMeasurable 1 (Eventually.of_forall fun r => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg01 _).1]; exact (hg01 _).2)
      have hint_sq : Integrable (fun r => (g (F_w (uFull a) r) - g (F_w (uTwo a) r)) ^ 2) Q :=
        Integrable.of_bound ((hint1.sub hint2).aestronglyMeasurable.pow 2) 1
          (Eventually.of_forall fun r => by
            have h1 := hg01 (F_w (uFull a) r)
            have h2 := hg01 (F_w (uTwo a) r)
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact (sq_le_one_iff_abs_le_one _).2 (abs_sub_le_iff.2
              ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩))
      have hsq : (B a - B₀ a) ^ 2 ≤ ∫ r, (g (F_w (uFull a) r) - g (F_w (uTwo a) r)) ^ 2 ∂Q := by
        rw [show B a - B₀ a = ∫ r, (g (F_w (uFull a) r) - g (F_w (uTwo a) r)) ∂Q from
          (integral_sub hint1 hint2).symm]
        exact (Even.convexOn_pow (by decide)).map_integral_le (continuous_pow 2).continuousOn
          isClosed_univ (Eventually.of_forall fun _ => Set.mem_univ _) (hint1.sub hint2) hint_sq
      -- Integrability of the two step squares under Q
      have hlower_r : ∀ᵐ r ∂Q, ∀ j : κ, exp (-γ) ≤ r j :=
        ae_all_iff.2 fun j => (measurePreserving_eval (fun _ : κ =>
          weightLaw[γ]) j).quasiMeasurePreserving.ae
          ((ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => ht.1)
      have hint_F : ∀ (A B' : Finset ι), A.card ≤ T.card → B'.card ≤ T.card →
          s + 2 ≤ (T.card - A.card : ℕ) → s + 2 ≤ (T.card - B'.card : ℕ) →
          Integrable (fun r => (F_w (fun j => colRatio[a](A, T, j)) r -
            F_w (fun j => colRatio[a](B', T, j)) r) ^ 2) Q := fun A B' hAT hBT hsA hsB => by
        have hmF : Measurable (fun r : κ → ℝ => (F_w (fun j => colRatio[a](A, T, j)) r -
            F_w (fun j => colRatio[a](B', T, j)) r) ^ 2) :=
          ((Finset.measurable_sum T fun j _ => (measurable_pi_apply j).mul_const _).inv.sub
            (Finset.measurable_sum T fun j _ =>
              (measurable_pi_apply j).mul_const _).inv).pow_const 2
        refine Integrable.of_bound hmF.aestronglyMeasurable ((2 * (exp (-γ) * s)⁻¹) ^ 2)
          (hlower_r.mono fun r hr => ?_)
        have hZA : Z[a](A, T) ≠ 0 :=
          (Finset.embeddingSum_pos (fun x _ y _ => (exp_pos (-γ)).trans_le (ha x y)) hAT).ne'
        have hZB : Z[a](B', T) ≠ 0 :=
          (Finset.embeddingSum_pos (fun x _ y _ => (exp_pos (-γ)).trans_le (ha x y)) hBT).ne'
        have ha0 : ∀ x y, 0 ≤ a x y := fun x y => ((exp_pos (-γ)).trans_le (ha x y)).le
        have hS1 : exp (-γ) * s ≤ ∑ j ∈ T, r j * colRatio[a](A, T, j) := calc
          exp (-γ) * s ≤ exp (-γ) * (T.card - A.card : ℕ) :=
            mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
          _ = ∑ j ∈ T, exp (-γ) * colRatio[a](A, T, j) := by
            rw [← sum_embeddingSum_erase_div a hZA, mul_sum]
          _ ≤ ∑ j ∈ T, r j * colRatio[a](A, T, j) :=
            sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hr j)
              (embeddingSum_erase_div_nonneg fun x _ y _ => ha0 x y)
        have hS2 : exp (-γ) * s ≤ ∑ j ∈ T, r j * colRatio[a](B', T, j) := calc
          exp (-γ) * s ≤ exp (-γ) * (T.card - B'.card : ℕ) :=
            mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
          _ = ∑ j ∈ T, exp (-γ) * colRatio[a](B', T, j) := by
            rw [← sum_embeddingSum_erase_div a hZB, mul_sum]
          _ ≤ ∑ j ∈ T, r j * colRatio[a](B', T, j) :=
            sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hr j)
              (embeddingSum_erase_div_nonneg fun x _ y _ => ha0 x y)
        have hpos : 0 < exp (-γ) * s := mul_pos (exp_pos _) hs0
        have h1 : F_w (fun j => colRatio[a](A, T, j)) r ≤ (exp (-γ) * s)⁻¹ := inv_anti₀ hpos hS1
        have h2 : F_w (fun j => colRatio[a](B', T, j)) r ≤ (exp (-γ) * s)⁻¹ := inv_anti₀ hpos hS2
        have h01' : 0 ≤ F_w (fun j => colRatio[a](A, T, j)) r := inv_nonneg.2 (hpos.le.trans hS1)
        have h02' : 0 ≤ F_w (fun j => colRatio[a](B', T, j)) r := inv_nonneg.2 (hpos.le.trans hS2)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩) 2
      have hs2 : s + 2 ≤ (T.card - S₂.card : ℕ) := by
        have hle : (T.card - (S.erase i₁).card : ℕ) ≤ (T.card - S₂.card : ℕ) := by
          have hcard2 : S₂.card ≤ (S.erase i₁).card := card_le_card (erase_subset _ _)
          omega
        exact hs1.trans (Nat.cast_le.2 hle)
      have hint_s1 := hint_F S (S.erase i₁) hST hS1_le hs hs1
      have hint_s2 := hint_F (S.erase i₁) S₂ hS1_le hS₂_le hs1 hs2
      have hint_full := hint_F S S₂ hST hS₂_le hs hs2
      calc (B a - B₀ a) ^ 2
          ≤ ∫ r, (g (F_w (uFull a) r) - g (F_w (uTwo a) r)) ^ 2 ∂Q := hsq
        _ ≤ ∫ r, ((K : ℝ) ^ 2 * (F_w (uFull a) r - F_w (uTwo a) r) ^ 2) ∂Q :=
            integral_mono hint_sq (hint_full.const_mul _) fun r => by
              have hLip : |g (F_w (uFull a) r) - g (F_w (uTwo a) r)| ≤
                  K * |F_w (uFull a) r - F_w (uTwo a) r| := by
                simpa [Real.dist_eq] using hgK.dist_le_mul (F_w (uFull a) r) (F_w (uTwo a) r)
              rw [← sq_abs (g _ - g _), ← sq_abs (F_w _ _ - F_w _ _), ← mul_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) hLip 2
        _ = (K : ℝ) ^ 2 * ∫ r, (F_w (uFull a) r - F_w (uTwo a) r) ^ 2 ∂Q := integral_const_mul _ _
        _ ≤ (K : ℝ) ^ 2 * (2 * ∫ r, (F_w (uFull a) r - F_w (uOne a) r) ^ 2 ∂Q +
              2 * ∫ r, (F_w (uOne a) r - F_w (uTwo a) r) ^ 2 ∂Q) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            rw [← integral_const_mul, ← integral_const_mul,
              ← integral_add (hint_s1.const_mul 2) (hint_s2.const_mul 2)]
            refine integral_mono hint_full ((hint_s1.const_mul 2).add
              (hint_s2.const_mul 2)) fun r => by
              nlinarith [sq_nonneg ((F_w (uFull a) r - F_w (uOne a) r) -
                (F_w (uOne a) r - F_w (uTwo a) r))]
        _ ≤ (K : ℝ) ^ 2 * (2 * (Cw / s) + 2 * (Cw / s)) :=
            mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hstep1 (by norm_num))
              (mul_le_mul_of_nonneg_left hstep2 (by norm_num))) (sq_nonneg _)
        _ = (K : ℝ) ^ 2 * (4 * (Cw / s)) := by ring
    have hint_B : Integrable (fun a => (B a - B₀ a) ^ 2) P :=
      Integrable.of_bound ((hB_meas.sub hB₀_meas).pow_const 2).aestronglyMeasurable 1
        (Eventually.of_forall fun a => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact (sq_le_one_iff_abs_le_one _).2 (abs_sub_le_iff.2
            ⟨by linarith [(hB_bd a).2, (hB₀_bd a).1], by linarith [(hB_bd a).1, (hB₀_bd a).2]⟩))
    calc ∫ a, (B a - B₀ a) ^ 2 ∂P
        ≤ ∫ _ : ι → κ → ℝ, ((K : ℝ) ^ 2 * (4 * (Cw / s))) ∂P :=
          integral_mono_ae hint_B (integrable_const _) hpt_ae
      _ = (K : ℝ) ^ 2 * (4 * (Cw / s)) := by simp
  -- Step 4: Combine via abs_integral_mul_sub_le_of_zero
  have hWm : Measurable W :=
    (measurable_embeddingSum (S.erase i₁) T).div (measurable_embeddingSum S T)
  have hW'm : Measurable W' :=
    (measurable_embeddingSum (S.erase i₂) T).div (measurable_embeddingSum S T)
  have hW₀m : Measurable W₀ := by
    refine (Finset.measurable_sum T fun j _ => ?_).inv
    have hij : Measurable (fun a : ι → κ → ℝ => a i₁ j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply i₁)
    exact hij.mul ((measurable_embeddingSum S₂ (T.erase j)).div (measurable_embeddingSum S₂ T))
  have hW₀'m : Measurable W₀' := by
    refine (Finset.measurable_sum T fun j _ => ?_).inv
    have hij : Measurable (fun a : ι → κ → ℝ => a i₂ j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply i₂)
    exact hij.mul ((measurable_embeddingSum S₂ (T.erase j)).div (measurable_embeddingSum S₂ T))
  have hint_W1 : Integrable (fun a => (W a - W₀ a) ^ 2) P := by
    refine Integrable.of_bound ((hWm.sub hW₀m).pow_const 2).aestronglyMeasurable
      ((2 * (exp (-γ))⁻¹) ^ 2) ?_
    filter_upwards [hae_pos, hW₀_eq] with a ha hEq
    have h1 : |W a| ≤ (exp (-γ))⁻¹ := by
      have hZ := Finset.embeddingSum_pos (S := S.erase i₁) (T := T)
        (fun x _ y _ =>
          (exp_pos (-γ)).trans_le (ha x y)) ((card_le_card (erase_subset _ _)).trans hST)
      rw [abs_of_nonneg (div_nonneg hZ.le (Finset.embeddingSum_nonneg fun x _ y _ =>
        ((exp_pos (-γ)).trans_le (ha x y)).le))]
      exact embeddingSum_erase_row_div_le_inv_of_le (exp_pos (-γ)) hi₁ hST
        (fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le) (fun y _ => ha i₁ y) hZ.ne'
    have h2 : |W₀ a| ≤ (exp (-γ))⁻¹ := by
      rw [hEq]
      have hi₁' : i₁ ∈ S.erase i₂ := mem_erase.2 ⟨hi, hi₁⟩
      have hS'T : (S.erase i₂).card ≤ T.card := (card_le_card (erase_subset _ _)).trans hST
      have hZ := Finset.embeddingSum_pos (S := (S.erase i₂).erase i₁) (T := T)
        (fun x _ y _ =>
          (exp_pos (-γ)).trans_le (ha x y)) ((card_le_card (erase_subset _ _)).trans hS'T)
      rw [abs_of_nonneg (div_nonneg hZ.le (Finset.embeddingSum_nonneg fun x _ y _ =>
        ((exp_pos (-γ)).trans_le (ha x y)).le))]
      exact embeddingSum_erase_row_div_le_inv_of_le (exp_pos (-γ)) hi₁' hS'T
        (fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le) (fun y _ => ha i₁ y) hZ.ne'
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
  have hint_W2 : Integrable (fun a => (W' a - W₀' a) ^ 2) P := by
    have hW₀'_eq : ∀ᵐ a ∂P, W₀' a = rowRatio[a](S.erase i₁, T, i₂) := by
      filter_upwards [hae_pos] with a ha
      have hi₂' : i₂ ∈ S.erase i₁ := mem_erase.2 ⟨hi.symm, hi₂⟩
      have hZ0 : Z[a]((S.erase i₁).erase i₂, T) ≠ 0 :=
        (Finset.embeddingSum_pos (fun x _ y _ => (exp_pos (-γ)).trans_le (ha x y)) hS₂_le).ne'
      rw [embeddingSum_erase_row_div_eq_inv _ hi₂' hZ0]
    refine Integrable.of_bound ((hW'm.sub hW₀'m).pow_const 2).aestronglyMeasurable
      ((2 * (exp (-γ))⁻¹) ^ 2) ?_
    filter_upwards [hae_pos, hW₀'_eq] with a ha hEq
    have h1 : |W' a| ≤ (exp (-γ))⁻¹ := by
      have hZ := Finset.embeddingSum_pos (S := S.erase i₂) (T := T)
        (fun x _ y _ =>
          (exp_pos (-γ)).trans_le (ha x y)) ((card_le_card (erase_subset _ _)).trans hST)
      rw [abs_of_nonneg (div_nonneg hZ.le (Finset.embeddingSum_nonneg fun x _ y _ =>
        ((exp_pos (-γ)).trans_le (ha x y)).le))]
      exact embeddingSum_erase_row_div_le_inv_of_le (exp_pos (-γ)) hi₂ hST
        (fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le) (fun y _ => ha i₂ y) hZ.ne'
    have h2 : |W₀' a| ≤ (exp (-γ))⁻¹ := by
      rw [hEq]
      have hi₂' : i₂ ∈ S.erase i₁ := mem_erase.2 ⟨hi.symm, hi₂⟩
      have hS'T : (S.erase i₁).card ≤ T.card := (card_le_card (erase_subset _ _)).trans hST
      have hZ := Finset.embeddingSum_pos (S := (S.erase i₁).erase i₂) (T := T)
        (fun x _ y _ =>
          (exp_pos (-γ)).trans_le (ha x y)) ((card_le_card (erase_subset _ _)).trans hS'T)
      rw [abs_of_nonneg (div_nonneg hZ.le (Finset.embeddingSum_nonneg fun x _ y _ =>
        ((exp_pos (-γ)).trans_le (ha x y)).le))]
      exact embeddingSum_erase_row_div_le_inv_of_le (exp_pos (-γ)) hi₂' hS'T
        (fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le) (fun y _ => ha i₂ y) hZ.ne'
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
  have hCw_nn : 0 ≤ Cw := by dsimp only [Cw]; positivity
  have hE_nn : 0 ≤ 4 * (Cw / s) := mul_nonneg (by norm_num) (div_nonneg hCw_nn hs0.le)
  have hE_le : Cw / s ≤ 4 * (Cw / s) := by linarith [div_nonneg hCw_nn hs0.le]
  have hcomb := abs_integral_mul_sub_le_of_zero hgK hg01 hWm hW'm hW₀m hW₀'m hB_meas hB₀_meas
    hB_bd hB₀_bd hzero hE_nn hE_nn (mul_nonneg (sq_nonneg _) hE_nn)
    (hW_W₀.trans hE_le) (hW'_W₀'.trans hE_le) hB_B₀ hint_W1 hint_W2
  refine hcomb.trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg K)]
  ring

/-- **Quantitative row-ratio analogue of Corollary 7.5.5 (truncated at `b`).**
For `γ ≥ 1`, `2 ≤ |S|`, `s + 2 ≤ |T| - |S|`, `24 γ ≤ s`, `b : ℝ`, and any `K`-Lipschitz
`f : ℝ → ℝ` with values in `[0, 1]`, writing `g x = f (min x b)` and
`B_w a = ∫ r, g ((∑ j ∈ T, r j * u_{S,T}(j))⁻¹) ∂Q`, we have
`E (|S|⁻¹ ∑_{i ∈ S} g(w(i)) - B_w)² ≤ |S|⁻¹ + 4 K √(4 C_w / s)`. -/
theorem integral_sq_empirical_sub_bar_w_le_uniformCost {γ s : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} {T : Finset κ} (hS2 : 2 ≤ S.card)
    (hs : s + 2 ≤ (T.card - S.card : ℕ)) (hγs : 24 * γ ≤ s)
    {b : ℝ} {f : ℝ → ℝ} {K : NNReal} (hfK : LipschitzWith K f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    let P := weightMatrixLaw[ι, κ, γ]
    let Q := Measure.pi fun _ : κ => weightLaw[γ]
    let g : ℝ → ℝ := fun x => f (min x b)
    let B (a : ι → κ → ℝ) : ℝ :=
      ∫ r, g ((∑ j ∈ T, r j * colRatio[a](S, T, j))⁻¹) ∂Q
    let Cw := 6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6
    ∫ a, ((S.card : ℝ)⁻¹ * ∑ i ∈ S, g (rowRatio[a](S, T, i)) - B a) ^ 2 ∂P ≤
      (S.card : ℝ)⁻¹ + (2 * K + 2 * K) * Real.sqrt (4 * (Cw / s)) := by
  intro P Q g B Cw
  let _ : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul γ
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
  have hgK : LipschitzWith K g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine (hfK.dist_le_mul (min x b) (min y b)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg K)
    rw [Real.dist_eq, Real.dist_eq]
    have hxy : x - y ≤ |x - y| := le_abs_self _
    have hyx : -(x - y) ≤ |x - y| := neg_le_abs _
    rcases le_total x b with hx | hx <;> rcases le_total y b with hy | hy
    · rw [min_eq_left hx, min_eq_left hy]
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right hx, min_eq_right hy, sub_self, abs_zero]; exact abs_nonneg _
  have hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x => hf01 (min x b)
  have hB_meas : Measurable B := by
    have hm : Measurable (fun p : (ι → κ → ℝ) × (κ → ℝ) =>
        g ((∑ j ∈ T, p.2 j * colRatio[p.1](S, T, j))⁻¹)) := by
      have hm1 : Measurable (fun p : (ι → κ → ℝ) × (κ → ℝ) =>
          ∑ j ∈ T, p.2 j * colRatio[p.1](S, T, j)) :=
        Finset.measurable_sum T fun j _ =>
          ((measurable_pi_apply j).comp measurable_snd).mul
            (((measurable_embeddingSum S (T.erase j)).div (measurable_embeddingSum S T)).comp
              measurable_fst)
      exact hgK.continuous.measurable.comp hm1.inv
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hB_bd : ∀ a, 0 ≤ B a ∧ B a ≤ 1 := fun a =>
    ⟨integral_nonneg fun _ => (hg01 _).1, by
      have hm_a : Measurable (fun r : κ → ℝ => g ((∑ j ∈ T, r j * colRatio[a](S, T, j))⁻¹)) :=
        hgK.continuous.measurable.comp (Finset.measurable_sum T fun j _ =>
          (measurable_pi_apply j).mul_const _).inv
      have hint_a : Integrable (fun r => g ((∑ j ∈ T, r j * colRatio[a](S, T, j))⁻¹)) Q :=
        Integrable.of_bound hm_a.aestronglyMeasurable 1
          (Eventually.of_forall fun r => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hg01 _).1]; exact (hg01 _).2)
      calc B a ≤ ∫ _ : κ → ℝ, (1 : ℝ) ∂Q :=
            integral_mono hint_a (integrable_const 1) (fun _ => (hg01 _).2)
        _ = 1 := by simp⟩
  have hB_perm : ∀ (σ : Equiv.Perm ι) (hSσ : S.map σ.toEmbedding = S) (a : ι → κ → ℝ),
      B (fun i j => a (σ i) j) = B a := fun σ hSσ a => by
    have hZ : ∀ B' : Finset κ, Z[fun i j => a (σ i) j](S, B') = Z[a](S, B') := fun B' => by
      have h := Finset.embeddingSum_comp (S := S) (T := B') σ.toEmbedding
        (Equiv.refl κ).toEmbedding a
      rw [Equiv.refl_toEmbedding, Finset.map_refl, hSσ] at h
      exact h
    dsimp only [B]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp only
    have hsum : ∑ j ∈ T, r j * colRatio[fun i l => a (σ i) l](S, T, j) =
        ∑ j ∈ T, r j * colRatio[a](S, T, j) :=
      sum_congr rfl fun j _ => by rw [hZ (T.erase j), hZ T]
    exact congrArg (fun x => g x⁻¹) hsum
  have hint : ∀ i ∈ S, ∀ i' ∈ S, Integrable
      (fun a => (g (rowRatio[a](S, T, i)) - B a) * (g (rowRatio[a](S, T, i')) - B a)) P :=
    fun i _ i' _ =>
      Integrable.of_bound
        ((((hgK.continuous.measurable.comp ((measurable_embeddingSum (S.erase i) T).div
          (measurable_embeddingSum S T))).sub hB_meas).mul
          ((hgK.continuous.measurable.comp ((measurable_embeddingSum (S.erase i') T).div
          (measurable_embeddingSum S T))).sub hB_meas))).aestronglyMeasurable 1
        (Eventually.of_forall fun a => by
          have hg1 := hg01 (rowRatio[a](S, T, i))
          have hg2 := hg01 (rowRatio[a](S, T, i'))
          have h1 : |g (rowRatio[a](S, T, i)) - B a| ≤ 1 := abs_sub_le_iff.2
            ⟨by linarith [hg1.2, (hB_bd a).1], by linarith [hg1.1, (hB_bd a).2]⟩
          have h2 : |g (rowRatio[a](S, T, i')) - B a| ≤ 1 := abs_sub_le_iff.2
            ⟨by linarith [hg2.2, (hB_bd a).1], by linarith [hg2.1, (hB_bd a).2]⟩
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1))
  have hdiag : ∀ i ∈ S, ∫ a, (g (rowRatio[a](S, T, i)) - B a) ^ 2 ∂P =
      ∫ a, (g (rowRatio[a](S, T, i₁)) - B a) ^ 2 ∂P := fun i hi => by
    let σ := Equiv.swap i i₁
    have hSσ : S.map σ.toEmbedding = S := Finset.map_swap_of_mem hi hi₁
    have hSer : (S.erase i).map σ.toEmbedding = S.erase i₁ := Finset.map_erase_swap hi hi₁
    have hinv := integral_pi_pi_comp_perm_perm (ι := ι) (κ := κ) weightLaw[γ] σ (Equiv.refl κ)
      (fun a => (g (rowRatio[a](S, T, i)) - B a) ^ 2)
    simp only [Equiv.refl_apply] at hinv
    rw [← hinv]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    dsimp only
    have hZ1 : Z[fun k l => a (σ k) l](S, T) = Z[a](S, T) := by
      have h := Finset.embeddingSum_comp (S := S) (T := T) σ.toEmbedding
        (Equiv.refl κ).toEmbedding a
      rw [Equiv.refl_toEmbedding, Finset.map_refl, hSσ] at h; exact h
    have hZ2 : Z[fun k l => a (σ k) l](S.erase i, T) = Z[a](S.erase i₁, T) := by
      have h := Finset.embeddingSum_comp (S := S.erase i) (T := T) σ.toEmbedding
        (Equiv.refl κ).toEmbedding a
      rw [Equiv.refl_toEmbedding, Finset.map_refl, hSer] at h; exact h
    change (g (Z[fun k l => a (σ k) l](S.erase i, T) / Z[fun k l => a (σ k) l](S, T)) -
      B (fun k l => a (σ k) l)) ^ 2 = _
    rw [hZ1, hZ2, hB_perm σ hSσ a]
  have hoff : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' →
      ∫ a, (g (rowRatio[a](S, T, i)) - B a) * (g (rowRatio[a](S, T, i')) - B a) ∂P =
        ∫ a, (g (rowRatio[a](S, T, i₁)) - B a) * (g (rowRatio[a](S, T, i₂)) - B a) ∂P := by
    intro i hi i' hi' hii'
    let σ₁ := Equiv.swap i i₁
    have hSσ₁ : S.map σ₁.toEmbedding = S := Finset.map_swap_of_mem hi hi₁
    have hi'_mem : σ₁ i' ∈ S := hSσ₁ ▸ Finset.mem_map.2 ⟨i', hi', rfl⟩
    have hi'_ne : σ₁ i' ≠ i₁ := by
      intro h; exact hii'.symm (σ₁.injective (h.trans (Equiv.swap_apply_left i i₁).symm))
    let σ₂ := Equiv.swap (σ₁ i') i₂
    have hSσ₂ : S.map σ₂.toEmbedding = S := Finset.map_swap_of_mem hi'_mem hi₂
    let σ := σ₁.trans σ₂
    have hSσ : S.map σ.toEmbedding = S := by
      have hcomp : σ.toEmbedding = σ₁.toEmbedding.trans σ₂.toEmbedding := rfl
      rw [hcomp, ← Finset.map_map, hSσ₁, hSσ₂]
    have hσi : σ i = i₁ := by
      simp only [σ, Equiv.trans_apply, σ₁, Equiv.swap_apply_left, σ₂]
      exact Equiv.swap_apply_of_ne_of_ne hi'_ne.symm hne
    have hσi' : σ i' = i₂ := by
      simp only [σ, Equiv.trans_apply, σ₂, Equiv.swap_apply_left]
    have hSer1 : (S.erase i).map σ.toEmbedding = S.erase i₁ := by
      rw [Finset.map_erase, hSσ, Equiv.coe_toEmbedding, hσi]
    have hSer2 : (S.erase i').map σ.toEmbedding = S.erase i₂ := by
      rw [Finset.map_erase, hSσ, Equiv.coe_toEmbedding, hσi']
    have hinv := integral_pi_pi_comp_perm_perm (ι := ι) (κ := κ) weightLaw[γ] σ (Equiv.refl κ)
      (fun a => (g (rowRatio[a](S, T, i)) - B a) * (g (rowRatio[a](S, T, i')) - B a))
    simp only [Equiv.refl_apply] at hinv
    rw [← hinv]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    dsimp only
    have hZ : Z[fun k l => a (σ k) l](S, T) = Z[a](S, T) := by
      have h := Finset.embeddingSum_comp (S := S) (T := T) σ.toEmbedding
        (Equiv.refl κ).toEmbedding a
      rw [Equiv.refl_toEmbedding, Finset.map_refl, hSσ] at h; exact h
    have hZ1 : Z[fun k l => a (σ k) l](S.erase i, T) = Z[a](S.erase i₁, T) := by
      have h := Finset.embeddingSum_comp (S := S.erase i) (T := T) σ.toEmbedding
        (Equiv.refl κ).toEmbedding a
      rw [Equiv.refl_toEmbedding, Finset.map_refl, hSer1] at h; exact h
    have hZ2 : Z[fun k l => a (σ k) l](S.erase i', T) = Z[a](S.erase i₂, T) := by
      have h := Finset.embeddingSum_comp (S := S.erase i') (T := T) σ.toEmbedding
        (Equiv.refl κ).toEmbedding a
      rw [Equiv.refl_toEmbedding, Finset.map_refl, hSer2] at h; exact h
    change (g (Z[fun k l => a (σ k) l](S.erase i, T) / Z[fun k l => a (σ k) l](S, T)) -
      B (fun k l => a (σ k) l)) *
      (g (Z[fun k l => a (σ k) l](S.erase i', T) / Z[fun k l => a (σ k) l](S, T)) -
      B (fun k l => a (σ k) l)) = _
    rw [hZ, hZ1, hZ2, hB_perm σ hSσ a]
  rw [integral_sq_avg_sub_eq hi₁ hint hdiag hoff]
  have hdiag_le : ∫ a, (g (rowRatio[a](S, T, i₁)) - B a) ^ 2 ∂P ≤ 1 := by
    have h1 := hint i₁ hi₁ i₁ hi₁
    have h1' : Integrable (fun a => (g (rowRatio[a](S, T, i₁)) - B a) ^ 2) P := by
      simpa only [sq] using h1
    calc ∫ a, (g (rowRatio[a](S, T, i₁)) - B a) ^ 2 ∂P ≤ ∫ _ : ι → κ → ℝ, (1 : ℝ) ∂P :=
          integral_mono h1' (integrable_const 1) fun a => by
            have hg1 := hg01 (rowRatio[a](S, T, i₁))
            exact (sq_le_one_iff_abs_le_one _).2 (abs_sub_le_iff.2
              ⟨by linarith [hg1.2, (hB_bd a).1], by linarith [hg1.1, (hB_bd a).2]⟩)
      _ = 1 := by simp
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.2 (by omega)
  have hS2R : (2 : ℝ) ≤ S.card := by exact_mod_cast hS2
  have hcoeff_nn : 0 ≤ ((S.card : ℝ) - 1) / (S.card : ℝ) := div_nonneg (by linarith) hSpos.le
  have hcoeff_le : ((S.card : ℝ) - 1) / (S.card : ℝ) ≤ 1 := (div_le_one hSpos).2 (by linarith)
  have hoff_le := abs_integral_mul_sub_bar_w_le_uniformCost hγ hs hγs hi₁ hi₂ hne (b := b) hfK hf01
  have hoff_le' : ∫ a, (g (rowRatio[a](S, T, i₁)) - B a) * (g (rowRatio[a](S, T, i₂)) - B a) ∂P ≤
      (2 * K + 2 * K) * Real.sqrt (4 * (Cw / s)) := (le_abs_self _).trans hoff_le
  have hpart1 : (S.card : ℝ)⁻¹ * ∫ a, (g (rowRatio[a](S, T, i₁)) - B a) ^ 2 ∂P ≤ (S.card : ℝ)⁻¹ :=
    (mul_le_mul_of_nonneg_left hdiag_le (inv_nonneg.2 hSpos.le)).trans_eq (mul_one _)
  have hpart2 : ((S.card : ℝ) - 1) / (S.card : ℝ) *
      ∫ a, (g (rowRatio[a](S, T, i₁)) - B a) * (g (rowRatio[a](S, T, i₂)) - B a) ∂P ≤
      (2 * K + 2 * K) * Real.sqrt (4 * (Cw / s)) := by
    refine (mul_le_mul_of_nonneg_left hoff_le' hcoeff_nn).trans ?_
    exact (mul_le_mul_of_nonneg_right hcoeff_le (by positivity)).trans_eq (one_mul _)
  exact add_le_add hpart1 hpart2

end Lemma754Row

/-! ### Section 5: Propositions 7.5.9, 7.5.10 and Theorem 7.5.1 -/

section Theorem751

/-- Helper: `limsup (a_N + b_N) ≤ limsup a_N + limsup b_N` in `ℝ≥0∞` along `atTop`. -/
private theorem limsup_add_le_ennreal (a b : ℕ → ℝ≥0∞) :
    limsup (fun N => a N + b N) atTop ≤ limsup a atTop + limsup b atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  rcases eq_or_ne (limsup a atTop) ⊤ with ha | ha
  · rw [ha, top_add] at hc; exact (not_top_lt hc).elim
  rcases eq_or_ne (limsup b atTop) ⊤ with hb | hb
  · rw [hb, add_top] at hc; exact (not_top_lt hc).elim
  have hsum_ne : limsup a atTop + limsup b atTop ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ha, hb⟩
  set ε := c - (limsup a atTop + limsup b atTop)
  have hε0 : ε ≠ 0 := (tsub_pos_iff_lt.2 hc).ne'
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε0).ne'
  have h1 : ∀ᶠ N in atTop, a N < limsup a atTop + ε / 2 :=
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right ha hε2)
  have h2 : ∀ᶠ N in atTop, b N < limsup b atTop + ε / 2 :=
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right hb hε2)
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h1, h2] with N hN1 hN2
  calc a N + b N ≤ (limsup a atTop + ε / 2) + (limsup b atTop + ε / 2) :=
        add_le_add hN1.le hN2.le
    _ = limsup a atTop + limsup b atTop + (ε / 2 + ε / 2) := by ring
    _ = limsup a atTop + limsup b atTop + ε := by rw [ENNReal.add_halves]
    _ = c := add_tsub_cancel_of_le hc.le

/-- Helper: for `c ≠ ⊤` and `a : ℕ → ℝ≥0∞`, `limsup (c * a_N) ≤ c * limsup a_N`. -/
private theorem limsup_const_mul_le {c : ℝ≥0∞} (hc : c ≠ ⊤) (a : ℕ → ℝ≥0∞) :
    limsup (fun N => c * a N) atTop ≤ c * limsup a atTop := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  refine le_of_forall_gt_imp_ge_of_dense fun d hd => ?_
  rcases eq_or_ne (limsup a atTop) ⊤ with ha | ha
  · rw [ha, ENNReal.mul_top hc0] at hd; exact (not_top_lt hd).elim
  have hlt : limsup a atTop < d / c := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hc), mul_comm]
    exact hd
  have hev : ∀ᶠ N in atTop, a N < d / c := eventually_lt_of_limsup_lt hlt
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hev] with N hN
  exact (mul_le_mul_right hN.le c).trans ENNReal.mul_div_le

/-- Helper: `limsup (2 * (a_N + b_N)) ≤ 2 * limsup b_N` when `a_N → 0` in `ℝ≥0∞`. -/
private theorem limsup_two_mul_add_le_of_tendsto_zero {a b : ℕ → ℝ≥0∞}
    (ha : Tendsto a atTop (𝓝 0)) :
    limsup (fun N => 2 * (a N + b N)) atTop ≤ 2 * limsup b atTop := by
  have h1 : ∀ N, 2 * (a N + b N) = 2 * a N + 2 * b N := fun N => mul_add _ _ _
  simp_rw [h1]
  have ha2 : Tendsto (fun N => 2 * a N) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ha (Or.inr ENNReal.ofNat_ne_top)
  have hsum := limsup_add_le_ennreal (fun N => 2 * a N) (fun N => 2 * b N)
  rw [ha2.limsup_eq, zero_add] at hsum
  exact hsum.trans (limsup_const_mul_le ENNReal.ofNat_ne_top b)

/-- **Corollary 7.5.6 for `μ_N`, with a measurable upper envelope.**
For `α > 0` and `0 < β ≤ min (α / 80) 2`, with `M(N) = ⌊N(1 + α)⌋` and `γ(N) = β N`,
there exist measurable functions `g_N ≥ Δ(μ_N, μ̄_N)` a.e. (eventually) with `∫⁻ g_N ∂P_N → 0`. -/
theorem exists_measurable_ge_empirical_u_bar {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ : β ≤ α / 80) (hβ2 : β ≤ 2) :
    let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
    let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
    let Q (N : ℕ) := Measure.pi fun _ : Fin N => weightLaw[β * N]
    let μ (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
      empiricalMeasure (fun j : Fin (M N) => colRatio[a](Finset.univ, Finset.univ, j))
    let μbar (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
      (Q N).map (fun c => (1 + ∑ k : Fin N, c k * rowRatio[a](Finset.univ, Finset.univ, k))⁻¹)
    ∃ g : ∀ N, (Fin N → Fin (M N) → ℝ) → ℝ≥0∞,
      (∀ N, Measurable (g N)) ∧
      (∀ᶠ N in atTop, ∀ᵐ a ∂(P N),
        transportCost (fun x y : ℝ => edist x y ^ 2) (μ N a) (μbar N a) ≤ g N a) ∧
      Tendsto (fun N => ∫⁻ a, g N a ∂(P N)) atTop (𝓝 0) := by
  intro M P Q μ μbar
  -- Eventually N is large enough so that β N ≥ 1, M N ≥ 2, and s = α N / 2 satisfies all bounds
  have hN_ev : ∀ᶠ N : ℕ in atTop,
      1 ≤ β * (N : ℝ) ∧ 1 ≤ N ∧ 2 ≤ M N ∧
      α * (N : ℝ) / 2 + 2 ≤ ((M N - 2) - (N - 1) : ℕ) ∧
      24 * (β * (N : ℝ)) ≤ α * (N : ℝ) / 2 ∧
      β * (N : ℝ) ≤ 2 * (N : ℝ) := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (1 / β) (max 2 (8 / α)))
    filter_upwards [eventually_ge_atTop (max N₁ 2)] with N hN
    have hN_ge1 : (N₁ : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_left _ _) hN
    have hN_ge2 : 2 ≤ N := le_trans (le_max_right _ _) hN
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have h1β : 1 / β < N := lt_of_lt_of_le ((le_max_left _ _).trans_lt hN₁) hN_ge1
    have h8α : 8 / α < N := lt_of_lt_of_le
      ((le_max_right _ _).trans (le_max_right _ _) |>.trans_lt hN₁) hN_ge1
    have hγ : 1 ≤ β * (N : ℝ) := by
      have := (div_lt_iff₀ hβ0).1 h1β
      linarith
    have hM_ge : (N : ℝ) * (1 + α) - 1 < (M N : ℝ) := Nat.sub_one_lt_floor _
    have hαN : 8 < α * N := (div_lt_iff₀ hα).1 h8α |>.trans_eq (mul_comm _ _)
    have hM2 : 2 ≤ M N := by
      have : (2 : ℝ) ≤ (N : ℝ) * (1 + α) - 1 := by
        have hN2R : (2 : ℝ) ≤ N := by exact_mod_cast hN_ge2
        nlinarith
      exact_mod_cast (this.trans hM_ge.le)
    have hMN : N + 2 ≤ M N := by
      have : (N + 2 : ℝ) < (M N : ℝ) := by nlinarith
      have : ((N + 2 : ℕ) : ℝ) < (M N : ℝ) := by push_cast; linarith
      exact (Nat.cast_lt.1 this).le
    have hs : α * (N : ℝ) / 2 + 2 ≤ ((M N - 2) - (N - 1) : ℕ) := by
      have hsub : (((M N - 2) - (N - 1) : ℕ) : ℝ) = (M N : ℝ) - (N : ℝ) - 1 := by
        have h1 : M N - 2 - (N - 1) = M N - N - 1 := by omega
        rw [h1, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [hsub]
      nlinarith
    have hγs : 24 * (β * (N : ℝ)) ≤ α * (N : ℝ) / 2 := by nlinarith
    exact ⟨hγ, by omega, hM2, hs, hγs, by nlinarith⟩
  -- Apply `tendsto_lintegral_transportCost_edist_sq_of_tendsto_integral_sq` on [0, 1]
  -- Note: for small N where M N = 0, empiricalMeasure is 0, not a probability measure.
  -- So shift by N₀ (or use `tendsto_atTop_add_const_left`) where M (N + N₀) ≥ 2!
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hN_ev
  have hPprob : ∀ n, IsProbabilityMeasure (P (n + N₀)) := fun n => by
    let _ : IsProbabilityMeasure weightLaw[β * (n + N₀ : ℕ)] :=
      isProbabilityMeasure_map_exp_neg_mul _
    infer_instance
  have hQprob : ∀ n, IsProbabilityMeasure (Q (n + N₀)) := fun n => by
    let _ : IsProbabilityMeasure weightLaw[β * (n + N₀ : ℕ)] :=
      isProbabilityMeasure_map_exp_neg_mul _
    infer_instance
  have hMpos : ∀ n, Nonempty (Fin (M (n + N₀))) := fun n =>
    Fin.pos_iff_nonempty.1 (by have := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).2.2.1; omega)
  have hμprob : ∀ n a, IsProbabilityMeasure (μ (n + N₀) a) := fun n a => by
    have := hMpos n; infer_instance
  have hμbarprob : ∀ n a, IsProbabilityMeasure (μbar (n + N₀) a) := fun n a => by
    have := hQprob n
    have hm : Measurable (fun c : Fin (n + N₀) → ℝ =>
        (1 + ∑ k : Fin (n + N₀), c k * rowRatio[a](Finset.univ, Finset.univ, k))⁻¹) :=
      (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ =>
        (measurable_pi_apply k).mul_const _)).inv
    exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  suffices hshift : ∃ g : ∀ n, (Fin (n + N₀) → Fin (M (n + N₀)) → ℝ) → ℝ≥0∞,
      (∀ n, Measurable (g n)) ∧
      (∀ᶠ n in atTop, ∀ᵐ a ∂(P (n + N₀)),
        transportCost (fun x y : ℝ => edist x y ^ 2) (μ (n + N₀) a) (μbar (n + N₀) a) ≤ g n a) ∧
      Tendsto (fun n => ∫⁻ a, g n a ∂(P (n + N₀))) atTop (𝓝 0) by
    obtain ⟨g, hgm, hgle, hglim⟩ := hshift
    let G (N : ℕ) : (Fin N → Fin (M N) → ℝ) → ℝ≥0∞ := fun a =>
      if h : N₀ ≤ N then g (N - N₀) (fun i j => a (Fin.cast (Nat.sub_add_cancel h) i)
        (Fin.cast (congrArg M (Nat.sub_add_cancel h)) j)) else 0
    have hG_add : ∀ n a, G (n + N₀) a = g n a := fun n a => by
      have h : N₀ ≤ n + N₀ := Nat.le_add_left N₀ n
      simp only [G, dite_eq_left h]
      have hsub : n + N₀ - N₀ = n := Nat.add_sub_cancel n N₀
      generalize_proofs h1 h2
      revert h1 h2
      rw [hsub]
      intro h1 h2
      rfl
    refine ⟨G, fun N => ?_, ?_, ?_⟩
    · by_cases h : N₀ ≤ N
      · obtain ⟨n, rfl⟩ : ∃ n, N = n + N₀ := ⟨N - N₀, (Nat.sub_add_cancel h).symm⟩
        have hEq : G (n + N₀) = g n := funext (hG_add n)
        rw [hEq]; exact hgm n
      · have hEq : G N = fun _ => 0 := funext fun a => by simp [G, h]
        rw [hEq]; exact measurable_const
    · obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hgle
      filter_upwards [eventually_ge_atTop (n₁ + N₀)] with N hN
      have h : N₀ ≤ N := le_trans (Nat.le_add_left N₀ n₁) hN
      obtain ⟨n, rfl⟩ : ∃ n, N = n + N₀ := ⟨N - N₀, (Nat.sub_add_cancel h).symm⟩
      have hEq : G (n + N₀) = g n := funext (hG_add n)
      rw [hEq]
      exact hn₁ n (by omega)
    · rw [← tendsto_add_atTop_iff_nat N₀]
      refine hglim.congr fun n => ?_
      simp_rw [hG_add n]
  refine @exists_measurable_ge_transportCost_edist_sq_tendsto_zero
    (fun n => Fin (n + N₀) → Fin (M (n + N₀)) → ℝ) _ (fun n => P (n + N₀)) hPprob
    0 1 zero_lt_one (fun n a => μ (n + N₀) a) (fun n a => μbar (n + N₀) a)
    hμprob hμbarprob ?_ ?_ ?_ ?_
  · -- μ supported on [0, 1] a.s.
    filter_upwards with n
    have hγ := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1
    have hγ0 : 0 ≤ β * ((n + N₀ : ℕ) : ℝ) := by linarith
    have : IsProbabilityMeasure weightLaw[β * ((n + N₀ : ℕ) : ℝ)] :=
      isProbabilityMeasure_map_exp_neg_mul _
    have hae := ae_forall_forall_pi_pi (ι := Fin (n + N₀)) (κ := Fin (M (n + N₀)))
      ((ae_map_exp_neg_mul_mem_Icc hγ0).mono fun _ ht => (exp_pos _).le.trans ht.1)
    filter_upwards [hae] with a ha
    rw [empiricalMeasure_apply _ measurableSet_Icc.compl]
    have hsum0 : ∑ j : Fin (M (n + N₀)), (Set.Icc (0 : ℝ) 1)ᶜ.indicator (1 : ℝ → ℝ≥0∞)
        (colRatio[a](Finset.univ, Finset.univ, j)) = 0 := by
      refine sum_eq_zero fun j _ => ?_
      have h01 : colRatio[a](Finset.univ, Finset.univ, j) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨embeddingSum_erase_div_nonneg fun x _ y _ => ha x y,
         embeddingSum_erase_div_le_one fun x _ y _ => ha x y⟩
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 h01)]
    rw [hsum0, mul_zero]
  · -- μbar supported on [0, 1] a.s.
    filter_upwards with n
    have hγ := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1
    have hγ0 : 0 ≤ β * ((n + N₀ : ℕ) : ℝ) := by linarith
    have : IsProbabilityMeasure weightLaw[β * ((n + N₀ : ℕ) : ℝ)] :=
      isProbabilityMeasure_map_exp_neg_mul _
    have hae := ae_forall_forall_pi_pi (ι := Fin (n + N₀)) (κ := Fin (M (n + N₀)))
      ((ae_map_exp_neg_mul_mem_Icc hγ0).mono fun _ ht => (exp_pos _).le.trans ht.1)
    filter_upwards [hae] with a ha
    have hm : Measurable (fun c : Fin (n + N₀) → ℝ =>
        (1 + ∑ k : Fin (n + N₀), c k * rowRatio[a](Finset.univ, Finset.univ, k))⁻¹) :=
      (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ =>
        (measurable_pi_apply k).mul_const _)).inv
    rw [Measure.map_apply hm measurableSet_Icc.compl]
    have h01c : ∀ᵐ c ∂(Q (n + N₀)), ∀ k, 0 ≤ c k :=
      ae_all_iff.2 fun k => (measurePreserving_eval (fun _ : Fin (n + N₀) =>
        weightLaw[β * ((n + N₀ : ℕ) : ℝ)]) k).quasiMeasurePreserving.ae
        ((ae_map_exp_neg_mul_mem_Icc hγ0).mono fun _ ht => (exp_pos _).le.trans ht.1)
    refine measure_mono_null (t := {c : Fin (n + N₀) → ℝ | ¬ ∀ k, 0 ≤ c k}) (fun c hc => ?_) ?_
    · intro hnn
      have hS : 0 ≤ ∑ k : Fin (n + N₀), c k * rowRatio[a](Finset.univ, Finset.univ, k) :=
        sum_nonneg fun k _ => mul_nonneg (hnn k) (div_nonneg
          (Finset.embeddingSum_nonneg fun x _ y _ => ha x y)
          (Finset.embeddingSum_nonneg fun x _ y _ => ha x y))
      exact hc ⟨inv_nonneg.2 (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
    · exact ae_iff.1 h01c
  · -- Measurability of a ↦ ∫ f dμ_N a - ∫ f dμbar_N a
    intro f K hfK _ n
    have := hQprob n
    have := hMpos n
    have h1 : ∀ a, ∫ x, f x ∂(μ (n + N₀) a) =
        ((M (n + N₀) : ℕ) : ℝ)⁻¹ * ∑ j : Fin (M (n + N₀)),
          f (colRatio[a](Finset.univ, Finset.univ, j)) := fun a => by
      simpa [μ, Fintype.card_fin] using integral_empiricalMeasure
        (fun j : Fin (M (n + N₀)) => colRatio[a](Finset.univ, Finset.univ, j)) f
    have h2 : ∀ a, ∫ x, f x ∂(μbar (n + N₀) a) =
        ∫ c, f ((1 + ∑ k : Fin (n + N₀), c k * rowRatio[a](Finset.univ, Finset.univ, k))⁻¹)
          ∂(Q (n + N₀)) := fun a => by
      have hm : Measurable (fun c : Fin (n + N₀) → ℝ =>
          (1 + ∑ k : Fin (n + N₀), c k * rowRatio[a](Finset.univ, Finset.univ, k))⁻¹) :=
        (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ =>
          (measurable_pi_apply k).mul_const _)).inv
      exact integral_map hm.aemeasurable hfK.continuous.aestronglyMeasurable
    simp_rw [h1, h2]
    have hm1 : Measurable (fun a : Fin (n + N₀) → Fin (M (n + N₀)) → ℝ =>
        ((M (n + N₀) : ℕ) : ℝ)⁻¹ * ∑ j : Fin (M (n + N₀)),
          f (colRatio[a](Finset.univ, Finset.univ, j))) :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ =>
        hfK.continuous.measurable.comp ((measurable_embeddingSum _ _).div
          (measurable_embeddingSum _ _)))
    have hm2 : Measurable (fun a : Fin (n + N₀) → Fin (M (n + N₀)) → ℝ =>
        ∫ c, f ((1 + ∑ k : Fin (n + N₀), c k * rowRatio[a](Finset.univ, Finset.univ, k))⁻¹)
          ∂(Q (n + N₀))) := by
      have hm : Measurable (fun p : (Fin (n + N₀) → Fin (M (n + N₀)) → ℝ) × (Fin (n + N₀) → ℝ) =>
          f ((1 + ∑ k : Fin (n + N₀), p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)) :=
        hfK.continuous.measurable.comp (measurable_const.add
          (Finset.measurable_sum Finset.univ fun k _ =>
          ((measurable_pi_apply k).comp measurable_snd).mul
            (((measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)).comp
              measurable_fst))).inv
      exact hm.stronglyMeasurable.integral_prod_right'.measurable
    exact hm1.sub hm2
  · -- Convergence of E (∫ f dμ_N - ∫ f dμbar_N)² → 0 from Corollary 7.5.5
    intro f K hfK hf01
    let Cw := 6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6
    have hupper : Tendsto (fun n : ℕ =>
        ((M (n + N₀) : ℝ)⁻¹ +
          (2 * K + 2 * K) * Real.sqrt (8 * ((n + N₀ : ℕ) : ℝ) ^ 2 / (β * ((n + N₀ : ℕ) : ℝ)) ^ 2 *
            (Cw / (α * ((n + N₀ : ℕ) : ℝ) / 2))))) atTop (𝓝 0) := by
      have hM_atTop : Tendsto (fun n : ℕ => (M (n + N₀) : ℝ)) atTop atTop := by
        refine tendsto_atTop_mono (fun n => (Nat.sub_one_lt_floor _).le) ?_
        have h1 : Tendsto (fun n : ℕ => ((n + N₀ : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N₀)
        exact Tendsto.atTop_add (h1.atTop_mul_const (by linarith : (0 : ℝ) < 1 +
          α)) tendsto_const_nhds
      have h1 : Tendsto (fun n : ℕ => (M (n + N₀) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hM_atTop
      have h2 : Tendsto (fun n : ℕ => (2 * (K : ℝ) + 2 * K) * Real.sqrt
          (8 * ((n + N₀ : ℕ) : ℝ) ^ 2 / (β * ((n + N₀ : ℕ) : ℝ)) ^ 2 *
            (Cw / (α * ((n + N₀ : ℕ) : ℝ) / 2)))) atTop (𝓝 0) := by
        have heq : ∀ᶠ n : ℕ in atTop,
            8 * ((n + N₀ : ℕ) : ℝ) ^ 2 / (β * ((n + N₀ : ℕ) : ℝ)) ^ 2 *
              (Cw / (α * ((n + N₀ : ℕ) : ℝ) / 2)) =
            (16 * Cw / (β ^ 2 * α)) * ((n + N₀ : ℕ) : ℝ)⁻¹ := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hpos : ((n + N₀ : ℕ) : ℝ) ≠ 0 := by
            have : 0 < n + N₀ := by omega
            exact Nat.cast_ne_zero.2 this.ne'
          field_simp; ring
        have hinner : Tendsto (fun n : ℕ => (16 * Cw / (β ^ 2 * α)) * ((n + N₀ : ℕ) : ℝ)⁻¹)
            atTop (𝓝 0) := by
          have h := (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N₀))).const_mul
              (16 * Cw / (β ^ 2 * α))
          rw [mul_zero] at h
          simpa [Function.comp_def] using h
        have hsqrt : Tendsto (fun n : ℕ => Real.sqrt
            (8 * ((n + N₀ : ℕ) : ℝ) ^ 2 / (β * ((n + N₀ : ℕ) : ℝ)) ^ 2 *
              (Cw / (α * ((n + N₀ : ℕ) : ℝ) / 2)))) atTop (𝓝 0) := by
          simpa [Function.comp_def] using
            (Real.continuous_sqrt.tendsto 0).comp (hinner.congr' (heq.mono fun _ h => h.symm))
        simpa using hsqrt.const_mul (2 * (K : ℝ) + 2 * K)
      simpa using h1.add h2
    refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hupper
    have ⟨hγ, hN1, hM2, hs, hγs, hβN⟩ := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    have := hQprob n
    have := hMpos n
    have h1 : ∀ a, ∫ x, f x ∂(μ (n + N₀) a) =
        ((M (n + N₀) : ℕ) : ℝ)⁻¹ * ∑ j : Fin (M (n + N₀)),
          f (colRatio[a](Finset.univ, Finset.univ, j)) := fun a => by
      simpa [μ, Fintype.card_fin] using integral_empiricalMeasure
        (fun j : Fin (M (n + N₀)) => colRatio[a](Finset.univ, Finset.univ, j)) f
    have h2 : ∀ a, ∫ x, f x ∂(μbar (n + N₀) a) =
        ∫ c, f ((1 + ∑ k : Fin (n + N₀), c k * rowRatio[a](Finset.univ, Finset.univ, k))⁻¹)
          ∂(Q (n + N₀)) := fun a => by
      have hm : Measurable (fun c : Fin (n + N₀) → ℝ =>
          (1 + ∑ k : Fin (n + N₀), c k * rowRatio[a](Finset.univ, Finset.univ, k))⁻¹) :=
        (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ =>
          (measurable_pi_apply k).mul_const _)).inv
      exact integral_map hm.aemeasurable hfK.continuous.aestronglyMeasurable
    simp_rw [h1, h2]
    have hSne : (Finset.univ : Finset (Fin (n + N₀))).Nonempty :=
      Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 (by omega))
    have hcor := integral_sq_empirical_sub_bar_u_le_uniformCost
      (ι := Fin (n + N₀)) (κ := Fin (M (n + N₀))) (S := Finset.univ) (T := Finset.univ)
      (γ := β * ((n + N₀ : ℕ) : ℝ)) (s := α * ((n + N₀ : ℕ) : ℝ) / 2)
      hγ hSne (by simpa using hM2) (by simpa using hβN) (by simpa using hs) hγs hfK hf01
    simpa only [Finset.card_univ, Fintype.card_fin] using hcor

/-- **Corollary 7.5.6 for the column-ratio empirical measure `μ_N`.**
For `α > 0` and `0 < β ≤ min (α / 80) 2`, with `M(N) = ⌊N(1 + α)⌋` and `γ(N) = β N`,
`∫⁻ a, Δ(μ_N a, μ̄_N a) ∂P_N → 0` as `N → ∞`. -/
theorem tendsto_lintegral_transportCost_empirical_u_bar {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ : β ≤ α / 80) (hβ2 : β ≤ 2) :
    let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
    let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
    let Q (N : ℕ) := Measure.pi fun _ : Fin N => weightLaw[β * N]
    let μ (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
      empiricalMeasure (fun j : Fin (M N) => colRatio[a](Finset.univ, Finset.univ, j))
    let μbar (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
      (Q N).map (fun c => (1 + ∑ k : Fin N, c k * rowRatio[a](Finset.univ, Finset.univ, k))⁻¹)
    Tendsto (fun N => ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2) (μ N a) (μbar N a)
      ∂(P N)) atTop (𝓝 0) := by
  obtain ⟨g, _, hgle, hglim⟩ := exists_measurable_ge_empirical_u_bar hα hβ0 hβ hβ2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hglim
    (Eventually.of_forall fun _ => zero_le) (hgle.mono fun N hN => lintegral_mono_ae hN)

/-- **Truncated Corollary 7.5.6 for `ν_{N,b}`, with a measurable upper envelope.**
For `α > 0`, `0 < β ≤ α / 80`, `b > 0`, with `M(N) = ⌊N(1 + α)⌋` and `γ(N) = β N`,
there exist measurable functions `g_N ≥ Δ(ν_{N,b}, ν̄_{N,b})` a.e. (eventually) with
`∫⁻ g_N ∂P_N → 0`. -/
theorem exists_measurable_ge_empirical_w_bar_trunc {α β b : ℝ} (hα : 0 < α)
    (hβ0 : 0 < β) (hβ : β ≤ α / 80) (hb : 0 < b) :
    let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
    let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
    let Q (N : ℕ) := Measure.pi fun _ : Fin (M N) => weightLaw[β * N]
    let νb (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
      empiricalMeasure (fun i : Fin N => min (rowRatio[a](Finset.univ, Finset.univ, i)) b)
    let νbarb (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
      (Q N).map (fun r =>
        min ((∑ j : Fin (M N), r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹) b)
    ∃ g : ∀ N, (Fin N → Fin (M N) → ℝ) → ℝ≥0∞,
      (∀ N, Measurable (g N)) ∧
      (∀ᶠ N in atTop, ∀ᵐ a ∂(P N),
        transportCost (fun x y : ℝ => edist x y ^ 2) (νb N a) (νbarb N a) ≤ g N a) ∧
      Tendsto (fun N => ∫⁻ a, g N a ∂(P N)) atTop (𝓝 0) := by
  intro M P Q νb νbarb
  have hN_ev : ∀ᶠ N : ℕ in atTop,
      1 ≤ β * (N : ℝ) ∧ 2 ≤ N ∧
      α * (N : ℝ) / 2 + 2 ≤ (M N - N : ℕ) ∧
      24 * (β * (N : ℝ)) ≤ α * (N : ℝ) / 2 := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (1 / β) (max 2 (6 / α)))
    filter_upwards [eventually_ge_atTop (max N₁ 2)] with N hN
    have hN_ge1 : (N₁ : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_left _ _) hN
    have hN_ge2 : 2 ≤ N := le_trans (le_max_right _ _) hN
    have h1β : 1 / β < N := lt_of_lt_of_le ((le_max_left _ _).trans_lt hN₁) hN_ge1
    have h6α : 6 / α < N := lt_of_lt_of_le
      ((le_max_right _ _).trans (le_max_right _ _) |>.trans_lt hN₁) hN_ge1
    have hγ : 1 ≤ β * (N : ℝ) := by have := (div_lt_iff₀ hβ0).1 h1β; linarith
    have hM_ge : (N : ℝ) * (1 + α) - 1 < (M N : ℝ) := Nat.sub_one_lt_floor _
    have hαN : 6 < α * N := (div_lt_iff₀ hα).1 h6α |>.trans_eq (mul_comm _ _)
    have hMN : N ≤ M N := by
      have : (N : ℝ) < (M N : ℝ) := by nlinarith
      exact (Nat.cast_lt.1 this).le
    have hs : α * (N : ℝ) / 2 + 2 ≤ (M N - N : ℕ) := by
      rw [Nat.cast_sub hMN]; nlinarith
    exact ⟨hγ, hN_ge2, hs, by nlinarith⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hN_ev
  have hPprob : ∀ n, IsProbabilityMeasure (P (n + N₀)) := fun n => by
    let _ : IsProbabilityMeasure weightLaw[β * (n + N₀ : ℕ)] :=
      isProbabilityMeasure_map_exp_neg_mul _
    infer_instance
  have hQprob : ∀ n, IsProbabilityMeasure (Q (n + N₀)) := fun n => by
    let _ : IsProbabilityMeasure weightLaw[β * (n + N₀ : ℕ)] :=
      isProbabilityMeasure_map_exp_neg_mul _
    infer_instance
  have hNpos : ∀ n, Nonempty (Fin (n + N₀)) := fun n =>
    Fin.pos_iff_nonempty.1 (by have := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).2.1; omega)
  have hνprob : ∀ n a, IsProbabilityMeasure (νb (n + N₀) a) := fun n a => by
    have := hNpos n; infer_instance
  have hνbarprob : ∀ n a, IsProbabilityMeasure (νbarb (n + N₀) a) := fun n a => by
    have := hQprob n
    have hm : Measurable (fun r : Fin (M (n + N₀)) → ℝ =>
        min ((∑ j : Fin (M (n + N₀)), r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹) b) :=
      ((Finset.measurable_sum Finset.univ fun j _ =>
        (measurable_pi_apply j).mul_const _).inv).min measurable_const
    exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  suffices hshift : ∃ g : ∀ n, (Fin (n + N₀) → Fin (M (n + N₀)) → ℝ) → ℝ≥0∞,
      (∀ n, Measurable (g n)) ∧
      (∀ᶠ n in atTop, ∀ᵐ a ∂(P (n + N₀)),
        transportCost (fun x y : ℝ => edist x y ^ 2) (νb (n + N₀) a) (νbarb (n + N₀) a) ≤ g n a) ∧
      Tendsto (fun n => ∫⁻ a, g n a ∂(P (n + N₀))) atTop (𝓝 0) by
    obtain ⟨g, hgm, hgle, hglim⟩ := hshift
    let G (N : ℕ) : (Fin N → Fin (M N) → ℝ) → ℝ≥0∞ := fun a =>
      if h : N₀ ≤ N then g (N - N₀) (fun i j => a (Fin.cast (Nat.sub_add_cancel h) i)
        (Fin.cast (congrArg M (Nat.sub_add_cancel h)) j)) else 0
    have hG_add : ∀ n a, G (n + N₀) a = g n a := fun n a => by
      have h : N₀ ≤ n + N₀ := Nat.le_add_left N₀ n
      simp only [G, dite_eq_left h]
      have hsub : n + N₀ - N₀ = n := Nat.add_sub_cancel n N₀
      generalize_proofs h1 h2
      revert h1 h2
      rw [hsub]
      intro h1 h2
      rfl
    refine ⟨G, fun N => ?_, ?_, ?_⟩
    · by_cases h : N₀ ≤ N
      · obtain ⟨n, rfl⟩ : ∃ n, N = n + N₀ := ⟨N - N₀, (Nat.sub_add_cancel h).symm⟩
        have hEq : G (n + N₀) = g n := funext (hG_add n)
        rw [hEq]; exact hgm n
      · have hEq : G N = fun _ => 0 := funext fun a => by simp [G, h]
        rw [hEq]; exact measurable_const
    · obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hgle
      filter_upwards [eventually_ge_atTop (n₁ + N₀)] with N hN
      have h : N₀ ≤ N := le_trans (Nat.le_add_left N₀ n₁) hN
      obtain ⟨n, rfl⟩ : ∃ n, N = n + N₀ := ⟨N - N₀, (Nat.sub_add_cancel h).symm⟩
      have hEq : G (n + N₀) = g n := funext (hG_add n)
      rw [hEq]
      exact hn₁ n (by omega)
    · rw [← tendsto_add_atTop_iff_nat N₀]
      refine hglim.congr fun n => ?_
      simp_rw [hG_add n]
  refine @exists_measurable_ge_transportCost_edist_sq_tendsto_zero
    (fun n => Fin (n + N₀) → Fin (M (n + N₀)) → ℝ) _ (fun n => P (n + N₀)) hPprob
    0 b hb (fun n a => νb (n + N₀) a) (fun n a => νbarb (n + N₀) a)
    hνprob hνbarprob ?_ ?_ ?_ ?_
  · -- νb supported on [0, b] a.s.
    filter_upwards with n
    have hγ := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1
    have hγ0 : 0 ≤ β * ((n + N₀ : ℕ) : ℝ) := by linarith
    have : IsProbabilityMeasure weightLaw[β * ((n + N₀ : ℕ) : ℝ)] :=
      isProbabilityMeasure_map_exp_neg_mul _
    have hae := ae_forall_forall_pi_pi (ι := Fin (n + N₀)) (κ := Fin (M (n + N₀)))
      ((ae_map_exp_neg_mul_mem_Icc hγ0).mono fun _ ht => (exp_pos _).le.trans ht.1)
    filter_upwards [hae] with a ha
    rw [empiricalMeasure_apply _ measurableSet_Icc.compl]
    have hsum0 : ∑ i : Fin (n + N₀), (Set.Icc (0 : ℝ) b)ᶜ.indicator (1 : ℝ → ℝ≥0∞)
        (min (rowRatio[a](Finset.univ, Finset.univ, i)) b) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      have hnn : 0 ≤ rowRatio[a](Finset.univ, Finset.univ, i) := div_nonneg
        (Finset.embeddingSum_nonneg fun x _ y _ => ha x y)
        (Finset.embeddingSum_nonneg fun x _ y _ => ha x y)
      have h0b : min (rowRatio[a](Finset.univ, Finset.univ, i)) b ∈ Set.Icc (0 : ℝ) b :=
        ⟨le_min hnn hb.le, min_le_right _ _⟩
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 h0b)]
    rw [hsum0, mul_zero]
  · -- νbarb supported on [0, b] a.s.
    filter_upwards with n
    have hγ := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1
    have hγ0 : 0 ≤ β * ((n + N₀ : ℕ) : ℝ) := by linarith
    have : IsProbabilityMeasure weightLaw[β * ((n + N₀ : ℕ) : ℝ)] :=
      isProbabilityMeasure_map_exp_neg_mul _
    have hae := ae_forall_forall_pi_pi (ι := Fin (n + N₀)) (κ := Fin (M (n + N₀)))
      ((ae_map_exp_neg_mul_mem_Icc hγ0).mono fun _ ht => (exp_pos _).le.trans ht.1)
    filter_upwards [hae] with a ha
    have hm : Measurable (fun r : Fin (M (n + N₀)) → ℝ =>
        min ((∑ j : Fin (M (n + N₀)), r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹) b) :=
      ((Finset.measurable_sum Finset.univ fun j _ =>
        (measurable_pi_apply j).mul_const _).inv).min measurable_const
    rw [Measure.map_apply hm measurableSet_Icc.compl]
    have h01r : ∀ᵐ r ∂(Q (n + N₀)), ∀ j, 0 ≤ r j :=
      ae_all_iff.2 fun j => (measurePreserving_eval (fun _ : Fin (M (n + N₀)) =>
        weightLaw[β * ((n + N₀ : ℕ) : ℝ)]) j).quasiMeasurePreserving.ae
        ((ae_map_exp_neg_mul_mem_Icc hγ0).mono fun _ ht => (exp_pos _).le.trans ht.1)
    refine measure_mono_null (t := {r : Fin (M (n + N₀)) → ℝ | ¬ ∀ j, 0 ≤ r j}) (fun r hr => ?_) ?_
    · intro hnn
      have hS : 0 ≤ ∑ j : Fin (M (n + N₀)), r j * colRatio[a](Finset.univ, Finset.univ, j) :=
        sum_nonneg fun j _ => mul_nonneg (hnn j) (embeddingSum_erase_div_nonneg fun x _ y _ =>
          ha x y)
      exact hr ⟨le_min (inv_nonneg.2 hS) hb.le, min_le_right _ _⟩
    · exact ae_iff.1 h01r
  · -- Measurability
    intro f K hfK _ n
    have := hQprob n
    have := hNpos n
    have h1 : ∀ a, ∫ x, f x ∂(νb (n + N₀) a) =
        ((n + N₀ : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + N₀),
          f (min (rowRatio[a](Finset.univ, Finset.univ, i)) b) := fun a => by
      simpa [νb, Fintype.card_fin] using integral_empiricalMeasure
        (fun i : Fin (n + N₀) => min (rowRatio[a](Finset.univ, Finset.univ, i)) b) f
    have h2 : ∀ a, ∫ x, f x ∂(νbarb (n + N₀) a) =
        ∫ r, f (min ((∑ j : Fin (M (n + N₀)), r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹) b)
          ∂(Q (n + N₀)) := fun a => by
      have hm : Measurable (fun r : Fin (M (n + N₀)) → ℝ =>
          min ((∑ j : Fin (M (n + N₀)), r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹) b) :=
        ((Finset.measurable_sum Finset.univ fun j _ =>
          (measurable_pi_apply j).mul_const _).inv).min measurable_const
      exact integral_map hm.aemeasurable hfK.continuous.aestronglyMeasurable
    simp_rw [h1, h2]
    have hm1 : Measurable (fun a : Fin (n + N₀) → Fin (M (n + N₀)) → ℝ =>
        ((n + N₀ : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + N₀),
          f (min (rowRatio[a](Finset.univ, Finset.univ, i)) b)) :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
        hfK.continuous.measurable.comp
          (((measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)).min measurable_const))
    have hm2 : Measurable (fun a : Fin (n + N₀) → Fin (M (n + N₀)) → ℝ =>
        ∫ r, f (min ((∑ j : Fin (M (n + N₀)), r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹) b)
          ∂(Q (n + N₀))) := by
      have hm : Measurable (fun p : (Fin (n + N₀) → Fin (M (n + N₀)) → ℝ) × (Fin (M (n +
        N₀)) → ℝ) =>
          f (min ((∑ j : Fin (M (n +
            N₀)), p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹) b)) :=
        hfK.continuous.measurable.comp (((Finset.measurable_sum Finset.univ fun j _ =>
          ((measurable_pi_apply j).comp measurable_snd).mul
            (((measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)).comp
              measurable_fst)).inv).min measurable_const)
      exact hm.stronglyMeasurable.integral_prod_right'.measurable
    exact hm1.sub hm2
  · -- Convergence from truncated Corollary 7.5.5
    intro f K hfK hf01
    let Cw := 6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6
    have hupper : Tendsto (fun n : ℕ =>
        (((n + N₀ : ℕ) : ℝ)⁻¹ +
          (2 * K + 2 * K) * Real.sqrt (4 * (Cw / (α * ((n + N₀ : ℕ) : ℝ) / 2))))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n + N₀ : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N₀))
      have h2 : Tendsto (fun n : ℕ => (2 * (K : ℝ) + 2 * K) * Real.sqrt
          (4 * (Cw / (α * ((n + N₀ : ℕ) : ℝ) / 2)))) atTop (𝓝 0) := by
        have heq : ∀ n : ℕ, 4 * (Cw / (α * ((n + N₀ : ℕ) : ℝ) / 2)) =
            (8 * Cw / α) * ((n + N₀ : ℕ) : ℝ)⁻¹ := fun n => by ring
        have hinner : Tendsto (fun n : ℕ => (8 * Cw / α) * ((n + N₀ : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
          have h := h1.const_mul (8 * Cw / α)
          rw [mul_zero] at h; exact h
        have hsqrt : Tendsto (fun n : ℕ => Real.sqrt
            (4 * (Cw / (α * ((n + N₀ : ℕ) : ℝ) / 2)))) atTop (𝓝 0) := by
          simp_rw [heq]
          simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hinner
        simpa using hsqrt.const_mul (2 * (K : ℝ) + 2 * K)
      simpa using h1.add h2
    refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hupper
    have ⟨hγ, hN2, hs, hγs⟩ := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    have := hQprob n
    have := hNpos n
    have h1 : ∀ a, ∫ x, f x ∂(νb (n + N₀) a) =
        ((n + N₀ : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + N₀),
          f (min (rowRatio[a](Finset.univ, Finset.univ, i)) b) := fun a => by
      simpa [νb, Fintype.card_fin] using integral_empiricalMeasure
        (fun i : Fin (n + N₀) => min (rowRatio[a](Finset.univ, Finset.univ, i)) b) f
    have h2 : ∀ a, ∫ x, f x ∂(νbarb (n + N₀) a) =
        ∫ r, f (min ((∑ j : Fin (M (n + N₀)), r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹) b)
          ∂(Q (n + N₀)) := fun a => by
      have hm : Measurable (fun r : Fin (M (n + N₀)) → ℝ =>
          min ((∑ j : Fin (M (n + N₀)), r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹) b) :=
        ((Finset.measurable_sum Finset.univ fun j _ =>
          (measurable_pi_apply j).mul_const _).inv).min measurable_const
      exact integral_map hm.aemeasurable hfK.continuous.aestronglyMeasurable
    simp_rw [h1, h2]
    have hcor := integral_sq_empirical_sub_bar_w_le_uniformCost
      (ι := Fin (n + N₀)) (κ := Fin (M (n + N₀))) (S := Finset.univ) (T := Finset.univ)
      (γ := β * ((n + N₀ : ℕ) : ℝ)) (s := α * ((n + N₀ : ℕ) : ℝ) / 2)
      hγ (by simpa using hN2) (by simpa using hs) hγs (b := b) hfK hf01
    simpa only [Finset.card_univ, Fintype.card_fin] using hcor

/-- **Truncated Corollary 7.5.6 for the row-ratio empirical measure `ν_{N,b}`.**
For `α > 0`, `0 < β ≤ α / 80`, `b > 0`, with `M(N) = ⌊N(1 + α)⌋` and `γ(N) = β N`,
`∫⁻ a, Δ(ν_{N,b} a, ν̄_{N,b} a) ∂P_N → 0` as `N → ∞`. -/
theorem tendsto_lintegral_transportCost_empirical_w_bar_trunc {α β b : ℝ} (hα : 0 < α)
    (hβ0 : 0 < β) (hβ : β ≤ α / 80) (hb : 0 < b) :
    let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
    let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
    let Q (N : ℕ) := Measure.pi fun _ : Fin (M N) => weightLaw[β * N]
    let νb (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
      empiricalMeasure (fun i : Fin N => min (rowRatio[a](Finset.univ, Finset.univ, i)) b)
    let νbarb (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
      (Q N).map (fun r =>
        min ((∑ j : Fin (M N), r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹) b)
    Tendsto (fun N => ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2) (νb N a) (νbarb N a)
      ∂(P N)) atTop (𝓝 0) := by
  obtain ⟨g, _, hgle, hglim⟩ := exists_measurable_ge_empirical_w_bar_trunc hα hβ0 hβ hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hglim
    (Eventually.of_forall fun _ => zero_le) (hgle.mono fun N hN => lintegral_mono_ae hN)

/-- **Proposition 7.5.9.** For `α > 0` and `0 < β ≤ min (α / 80) 2`, with `M(N) = ⌊N(1 + α)⌋`
and `γ(N) = β N`:
1. `limsup_N E Δ(μ_N, μ'_N) ≤ (4 / β²) * limsup_N E Δ(ν_N, ν_N~)`.
2. `limsup_N E Δ(μ_N, μ_N~) ≤ (16 / β²) * limsup_N E Δ(ν_N, ν_N~)`. -/
theorem limsup_lintegral_transportCost_empirical_u_le {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ : β ≤ α / 80) (hβ2 : β ≤ 2) :
    let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
    let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
    let Q (N : ℕ) := Measure.pi fun _ : Fin N => weightLaw[β * N]
    let μ (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
      empiricalMeasure (fun j : Fin (M N) => colRatio[a](Finset.univ, Finset.univ, j))
    let μ' (N : ℕ) : Measure ℝ :=
      ((P N).prod (Q N)).map (fun p =>
        (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)
    let ν (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
      empiricalMeasure (fun i : Fin N => rowRatio[a](Finset.univ, Finset.univ, i))
    limsup (fun N => ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2) (μ N a) (μ' N) ∂(P N))
        atTop ≤
      ENNReal.ofReal (4 / β ^ 2) *
        limsup (fun N => ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2)
          (ν N p.1) (ν N p.2) ∂((P N).prod (P N))) atTop ∧
    limsup (fun N => ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2)
        (μ N p.1) (μ N p.2) ∂((P N).prod (P N))) atTop ≤
      ENNReal.ofReal (16 / β ^ 2) *
        limsup (fun N => ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2)
          (ν N p.1) (ν N p.2) ∂((P N).prod (P N))) atTop := by
  intro M P Q μ μ' ν
  let μbar (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
    (Q N).map (fun c => (1 + ∑ k : Fin N, c k * rowRatio[a](Finset.univ, Finset.univ, k))⁻¹)
  -- Measurable upper envelope `h_N a = (2/β²) ∫⁻ a', Δ(ν_N a, ν_N a') ∂P_N` for `Δ(μbar_N a, μ'_N)`
  let h_env (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (2 / β ^ 2) *
      ∫⁻ a', transportCost (fun x y : ℝ => edist x y ^ 2) (ν N a) (ν N a') ∂(P N)
  have h_env_meas : ∀ N, Measurable (h_env N) := fun N => by
    have hX : Measurable (fun a : Fin N → Fin (M N) → ℝ =>
        fun i : Fin N => rowRatio[a](Finset.univ, Finset.univ, i)) :=
      measurable_pi_iff.2 fun i => (measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)
    have hΔ : Measurable (fun p : (Fin N → Fin (M N) → ℝ) × (Fin N → Fin (M N) → ℝ) =>
        transportCost (fun x y : ℝ => edist x y ^ 2) (ν N p.1) (ν N p.2)) := by
      have hΔ_eq : (fun p : (Fin N → Fin (M N) → ℝ) × (Fin N → Fin (M N) → ℝ) =>
          transportCost (fun x y : ℝ => edist x y ^ 2) (ν N p.1) (ν N p.2)) =
          fun p => ⨅ σ : Equiv.Perm (Fin N), (Fintype.card (Fin N) : ℝ≥0∞)⁻¹ *
            ∑ k : Fin N, edist (rowRatio[p.1](Finset.univ, Finset.univ, k))
              (rowRatio[p.2](Finset.univ, Finset.univ, σ k)) ^ 2 := by
        ext p
        exact transportCost_empiricalMeasure_eq_iInf_perm (measurable_edist.pow_const 2) _ _
      rw [hΔ_eq]
      refine Measurable.iInf fun σ => measurable_const.mul (Finset.measurable_sum _ fun k _ => ?_)
      exact (measurable_edist.comp (((measurable_pi_apply k).comp (hX.comp measurable_fst)).prodMk
        ((measurable_pi_apply (σ k)).comp (hX.comp measurable_snd)))).pow_const 2
    exact measurable_const.mul hΔ.lintegral_prod_right'
  have h_env_int : ∀ N, ∫⁻ a, h_env N a ∂(P N) = ENNReal.ofReal (2 / β ^ 2) *
      ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2) (ν N p.1) (ν N p.2)
        ∂((P N).prod (P N)) := fun N => by
    have : IsProbabilityMeasure weightLaw[β * (N : ℝ)] := isProbabilityMeasure_map_exp_neg_mul _
    have hX : Measurable (fun a : Fin N → Fin (M N) → ℝ =>
        fun i : Fin N => rowRatio[a](Finset.univ, Finset.univ, i)) :=
      measurable_pi_iff.2 fun i => (measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)
    have hΔ : Measurable (fun p : (Fin N → Fin (M N) → ℝ) × (Fin N → Fin (M N) → ℝ) =>
        transportCost (fun x y : ℝ => edist x y ^ 2) (ν N p.1) (ν N p.2)) := by
      have hΔ_eq : (fun p : (Fin N → Fin (M N) → ℝ) × (Fin N → Fin (M N) → ℝ) =>
          transportCost (fun x y : ℝ => edist x y ^ 2) (ν N p.1) (ν N p.2)) =
          fun p => ⨅ σ : Equiv.Perm (Fin N), (Fintype.card (Fin N) : ℝ≥0∞)⁻¹ *
            ∑ k : Fin N, edist (rowRatio[p.1](Finset.univ, Finset.univ, k))
              (rowRatio[p.2](Finset.univ, Finset.univ, σ k)) ^ 2 := by
        ext p
        exact transportCost_empiricalMeasure_eq_iInf_perm (measurable_edist.pow_const 2) _ _
      rw [hΔ_eq]
      refine Measurable.iInf fun σ => measurable_const.mul (Finset.measurable_sum _ fun k _ => ?_)
      exact (measurable_edist.comp (((measurable_pi_apply k).comp (hX.comp measurable_fst)).prodMk
        ((measurable_pi_apply (σ k)).comp (hX.comp measurable_snd)))).pow_const 2
    dsimp only [h_env]
    rw [lintegral_const_mul _ hΔ.lintegral_prod_right', lintegral_prod _ hΔ.aemeasurable]
  -- Pointwise a.e. merged Lemmas 7.5.7 + 7.5.8
  have h7578_ae : ∀ᶠ N : ℕ in atTop, ∀ᵐ a ∂(P N),
      transportCost (fun x y : ℝ => edist x y ^ 2) (μbar N a) (μ' N) ≤ h_env N a := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (1 / β) 1)
    filter_upwards [eventually_ge_atTop (max N₁ 1)] with N hN
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hN_ge : (N₁ : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_left _ _) hN
    have hγ : 1 ≤ β * (N : ℝ) := by
      have h1β : 1 / β < N := lt_of_lt_of_le ((le_max_left _ _).trans_lt hN₁) hN_ge
      have := (div_lt_iff₀ hβ0).1 h1β
      linarith
    have hγ0 : 0 ≤ β * (N : ℝ) := by linarith
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have : IsProbabilityMeasure weightLaw[β * (N : ℝ)] := isProbabilityMeasure_map_exp_neg_mul _
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 (by omega)
    let X : (Fin N → Fin (M N) → ℝ) → Fin N → ℝ :=
      fun a i => rowRatio[a](Finset.univ, Finset.univ, i)
    let F : (Fin N → ℝ) → (Fin N → ℝ) → ℝ := fun c w => (1 + ∑ k : Fin N, c k * w k)⁻¹
    have hX : Measurable X := measurable_pi_iff.2 fun i =>
      (measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)
    have hF : Measurable (Function.uncurry F) :=
      (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ =>
        ((measurable_pi_apply k).comp measurable_fst).mul
          ((measurable_pi_apply k).comp measurable_snd))).inv
    have hperm : ∀ (τ : Equiv.Perm (Fin N)) (c w : Fin N → ℝ), F (c ∘ τ) w = F c (w ∘ τ.symm) := by
      intro τ c w
      dsimp only [F]
      congr 2
      exact Fintype.sum_equiv τ _ _ fun k => by simp
    let A : Set (Fin N → ℝ) := {w | ∀ k, 0 ≤ w k}
    have hAperm : ∀ (τ : Equiv.Perm (Fin N)) {w : Fin N → ℝ}, w ∈ A → w ∘ τ ∈ A :=
      fun τ _ hw k => hw (τ k)
    have hXA : ∀ᵐ a ∂(P N), X a ∈ A := by
      have hae := ae_forall_forall_pi_pi (ι := Fin N) (κ := Fin (M N))
        ((ae_map_exp_neg_mul_mem_Icc hγ0).mono fun _ ht => (exp_pos _).le.trans ht.1)
      filter_upwards [hae] with a ha k
      exact div_nonneg (Finset.embeddingSum_nonneg fun x _ y _ => ha x y)
        (Finset.embeddingSum_nonneg fun x _ y _ => ha x y)
    have hC : ∀ w ∈ A, ∀ w' ∈ A,
        ∫⁻ c, edist (F c w) (F c w') ^ 2 ∂(Q N) ≤
          ENNReal.ofReal (2 / β ^ 2) *
            ((Fintype.card (Fin N) : ℝ≥0∞)⁻¹ * ∑ k : Fin N, edist (w k) (w' k) ^ 2) := by
      intro w hw w' hw'
      have h753 := lintegral_edist_sq_inv_one_add_le_uniformCost (ι := Fin N) (γ := β * (N : ℝ))
        hγ (by simpa [Fintype.card_fin] using mul_le_mul_of_nonneg_right hβ2 hNpos.le)
        (w := w) (w' := w') hw hw'
      refine h753.trans_eq ?_
      congr 2
      rw [Fintype.card_fin]
      field_simp
    exact ae_transportCost_edist_sq_map_le_of_perm_invariant (P N) weightLaw[β * (N : ℝ)]
      X hX F hF hperm hAperm hXA hC
  -- Quasi-triangle inequality (7.72) + Corollary 7.5.6 gives part 1, using measurable `h_env`
  -- so `lintegral_add_right` applies cleanly without needing measurability of `Δ(μ_N, μbar_N)`!
  have hpart1 : limsup (fun N => ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2)
        (μ N a) (μ' N) ∂(P N)) atTop ≤
      ENNReal.ofReal (4 / β ^ 2) *
        limsup (fun N => ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2)
          (ν N p.1) (ν N p.2) ∂((P N).prod (P N))) atTop := by
    have htri : ∀ᶠ N in atTop,
        ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2) (μ N a) (μ' N) ∂(P N) ≤
        2 * (∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2) (μ N a) (μbar N a) ∂(P N) +
          ∫⁻ a, h_env N a ∂(P N)) := by
      filter_upwards [h7578_ae] with N hN_ae
      have : IsProbabilityMeasure weightLaw[β * (N : ℝ)] := isProbabilityMeasure_map_exp_neg_mul _
      have hμbar_fin : ∀ a, IsFiniteMeasure (μbar N a) := fun a => by
        have hm : Measurable (fun c : Fin N → ℝ =>
            (1 + ∑ k : Fin N, c k * rowRatio[a](Finset.univ, Finset.univ, k))⁻¹) :=
          (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ =>
            (measurable_pi_apply k).mul_const _)).inv
        exact ⟨by
          rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
          exact ENNReal.one_lt_top⟩
      calc ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2) (μ N a) (μ' N) ∂(P N)
          ≤ ∫⁻ a, (2 * transportCost (fun x y : ℝ => edist x y ^ 2) (μ N a) (μbar N a) +
              2 * h_env N a) ∂(P N) :=
            lintegral_mono_ae (hN_ae.mono fun a ha => by
              have := hμbar_fin a
              rw [← mul_add]
              exact (transportCost_edist_sq_le_two_mul_add (μ N a) (μbar N a) (μ' N)).trans
                (mul_le_mul_right (add_le_add le_rfl ha) 2))
        _ = ∫⁻ a, 2 * transportCost (fun x y : ℝ => edist x y ^ 2) (μ N a) (μbar N a) ∂(P N) +
              ∫⁻ a, 2 * h_env N a ∂(P N) :=
            lintegral_add_right _ (measurable_const.mul (h_env_meas N))
        _ = 2 * (∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2) (μ N a) (μbar N a) ∂(P N) +
              ∫⁻ a, h_env N a ∂(P N)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, mul_add]
    have hlim_bar := tendsto_lintegral_transportCost_empirical_u_bar hα hβ0 hβ hβ2
    have hstep1 : limsup (fun N => ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2)
          (μ N a) (μ' N) ∂(P N)) atTop ≤
        2 * limsup (fun N => ∫⁻ a, h_env N a ∂(P N)) atTop :=
      (limsup_le_limsup htri (by isBoundedDefault) (by isBoundedDefault)).trans
        (limsup_two_mul_add_le_of_tendsto_zero hlim_bar)
    simp_rw [h_env_int] at hstep1
    have hstep2 := limsup_const_mul_le (c := ENNReal.ofReal (2 / β ^ 2)) ENNReal.ofReal_ne_top
      (fun N => ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2) (ν N p.1) (ν N p.2)
        ∂((P N).prod (P N)))
    refine hstep1.trans ((mul_le_mul_right hstep2 2).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; ring
  -- Part 2: bound `Δ(μ N a, μ' N)` by the measurable envelope `G N a = 2 * (g N a + h_env N a)`.
  have hpart2 : limsup (fun N => ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2)
        (μ N p.1) (μ N p.2) ∂((P N).prod (P N))) atTop ≤
      ENNReal.ofReal (16 / β ^ 2) *
        limsup (fun N => ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2)
          (ν N p.1) (ν N p.2) ∂((P N).prod (P N))) atTop := by
    obtain ⟨g, hgm, hgle, hglim⟩ := exists_measurable_ge_empirical_u_bar hα hβ0 hβ hβ2
    -- Measurable envelope G N a = 2 * (g N a + h_env N a) ≥ Δ(μ N a, μ' N) a.e.
    let G (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : ℝ≥0∞ := 2 * (g N a + h_env N a)
    have hGm : ∀ N, Measurable (G N) := fun N =>
      measurable_const.mul ((hgm N).add (h_env_meas N))
    have hG_ge : ∀ᶠ N in atTop, ∀ᵐ a ∂(P N),
        transportCost (fun x y : ℝ => edist x y ^ 2) (μ N a) (μ' N) ≤ G N a := by
      filter_upwards [hgle, h7578_ae] with N hgN hhN
      have : IsProbabilityMeasure weightLaw[β * (N : ℝ)] := isProbabilityMeasure_map_exp_neg_mul _
      filter_upwards [hgN, hhN] with a hga hha
      have hμbar_fin : IsFiniteMeasure (μbar N a) := by
        have hm : Measurable (fun c : Fin N → ℝ =>
            (1 + ∑ k : Fin N, c k * rowRatio[a](Finset.univ, Finset.univ, k))⁻¹) :=
          (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ =>
            (measurable_pi_apply k).mul_const _)).inv
        exact ⟨by
          rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
          exact ENNReal.one_lt_top⟩
      exact (transportCost_edist_sq_le_two_mul_add (μ N a) (μbar N a) (μ' N)).trans
        (mul_le_mul_right (add_le_add hga hha) 2)
    have htri2 : ∀ᶠ N in atTop, ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2)
          (μ N p.1) (μ N p.2) ∂((P N).prod (P N)) ≤
        4 * (2 * (∫⁻ a, g N a ∂(P N) + ∫⁻ a, h_env N a ∂(P N))) := by
      filter_upwards [hG_ge] with N hGN
      have : IsProbabilityMeasure weightLaw[β * (N : ℝ)] := isProbabilityMeasure_map_exp_neg_mul _
      have hμ'_fin : IsFiniteMeasure (μ' N) := by
        have hm : Measurable (fun p : (Fin N → Fin (M N) → ℝ) × (Fin N → ℝ) =>
            (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹) :=
          (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ =>
            ((measurable_pi_apply k).comp measurable_snd).mul
              (((measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)).comp
                measurable_fst))).inv
        exact ⟨by
          rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
          exact ENNReal.one_lt_top⟩
      have hsymm : ∀ a, transportCost (fun x y : ℝ => edist x y ^ 2) (μ' N) (μ N a) =
          transportCost (fun x y : ℝ => edist x y ^ 2) (μ N a) (μ' N) := fun a => by
        have h := transportCost_swap (fun x y : ℝ => edist x y ^ 2) (μ N a) (μ' N)
        have hc : (fun x y : ℝ => edist y x ^ 2) = (fun x y : ℝ => edist x y ^ 2) := by
          ext x y; rw [edist_comm]
        rwa [hc] at h
      have hprod_ae : ∀ᵐ p ∂((P N).prod (P N)),
          transportCost (fun x y : ℝ => edist x y ^ 2) (μ N p.1) (μ' N) ≤ G N p.1 ∧
          transportCost (fun x y : ℝ => edist x y ^ 2) (μ N p.2) (μ' N) ≤ G N p.2 :=
        (Measure.quasiMeasurePreserving_fst.ae hGN).and (Measure.quasiMeasurePreserving_snd.ae hGN)
      have hG_int : ∫⁻ a, G N a ∂(P N) = 2 * (∫⁻ a, g N a ∂(P N) + ∫⁻ a, h_env N a ∂(P N)) := by
        dsimp only [G]
        rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left (hgm N)]
      calc ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2) (μ N p.1) (μ N p.2)
              ∂((P N).prod (P N))
          ≤ ∫⁻ p, (2 * G N p.1 + 2 * G N p.2) ∂((P N).prod (P N)) :=
            lintegral_mono_ae (hprod_ae.mono fun p ⟨h1, h2⟩ => by
              rw [← mul_add]
              refine (transportCost_edist_sq_le_two_mul_add (μ N p.1) (μ' N) (μ N p.2)).trans ?_
              rw [hsymm p.2]
              exact mul_le_mul_right (add_le_add h1 h2) 2)
        _ = ∫⁻ p, 2 * G N p.1 ∂((P N).prod (P N)) + ∫⁻ p, 2 * G N p.2 ∂((P N).prod (P N)) :=
            lintegral_add_left (measurable_const.mul ((hGm N).comp measurable_fst)) _
        _ = 2 * ∫⁻ p, G N p.1 ∂((P N).prod (P N)) + 2 * ∫⁻ p, G N p.2 ∂((P N).prod (P N)) := by
            congr 1
            · exact lintegral_const_mul' 2
                (fun p : (Fin N → Fin (M N) → ℝ) × (Fin N → Fin (M N) → ℝ) => G N p.1)
                ENNReal.ofNat_ne_top
            · exact lintegral_const_mul' 2
                (fun p : (Fin N → Fin (M N) → ℝ) × (Fin N → Fin (M N) → ℝ) => G N p.2)
                ENNReal.ofNat_ne_top
        _ = 2 * ∫⁻ a, G N a ∂(P N) + 2 * ∫⁻ a, G N a ∂(P N) := by
            have h1 : ∫⁻ p, G N p.1 ∂((P N).prod (P N)) = ∫⁻ a, G N a ∂(P N) := by
              rw [lintegral_prod (fun p => G N p.1) ((hGm N).comp measurable_fst).aemeasurable]
              simp [lintegral_const]
            have h2 : ∫⁻ p, G N p.2 ∂((P N).prod (P N)) = ∫⁻ a, G N a ∂(P N) := by
              rw [lintegral_prod (fun p => G N p.2) ((hGm N).comp measurable_snd).aemeasurable]
              simp [lintegral_const]
            rw [h1, h2]
        _ = 4 * (2 * (∫⁻ a, g N a ∂(P N) + ∫⁻ a, h_env N a ∂(P N))) := by
            rw [hG_int, ← add_mul]; norm_num
    have h1 := (limsup_le_limsup htri2 (by isBoundedDefault) (by isBoundedDefault)).trans
      (limsup_const_mul_le ENNReal.ofNat_ne_top _)
    have h2 : limsup (fun N => 2 * (∫⁻ a, g N a ∂(P N) + ∫⁻ a, h_env N a ∂(P N))) atTop ≤
        2 * limsup (fun N => ∫⁻ a, h_env N a ∂(P N)) atTop :=
      limsup_two_mul_add_le_of_tendsto_zero hglim
    have h3 : limsup (fun N => ∫⁻ a, h_env N a ∂(P N)) atTop ≤
        ENNReal.ofReal (2 / β ^ 2) *
          limsup (fun N => ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2) (ν N p.1) (ν N p.2)
            ∂((P N).prod (P N))) atTop := by
      simp_rw [h_env_int]
      exact limsup_const_mul_le (c := ENNReal.ofReal (2 / β ^ 2)) ENNReal.ofReal_ne_top _
    refine h1.trans ((mul_le_mul_right (h2.trans (mul_le_mul_right h3 2)) 4).trans_eq ?_)
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2; ring
  exact ⟨hpart1, hpart2⟩

/-- **Proposition 7.5.10.** For `α > 0` and `0 < β ≤ α / 80`, with `M(N) = ⌊N(1 + α)⌋`
and `γ(N) = β N`, writing
`C_ν(α, β) = 32 * (2 * (2e)⁴ * (1 + α) * β³ / (α/2)⁴ + 80 * (2e)⁶ * (1 + α)² * β⁴ / (α/2)⁶)`:
1. `limsup_N E Δ(ν_N, ν'_N) ≤ 8 * C_ν(α, β) * limsup_N E Δ(μ_N, μ_N~)` (with the factor `4` from
   two applications of (7.72) for truncation + `2` for `ν_b` to `ν'_b`).
2. `limsup_N E Δ(ν_N, ν_N~) ≤ 32 * C_ν(α, β) * limsup_N E Δ(μ_N, μ_N~)`.
Crucially, `C_ν(α, β) = O_α(β³)`, so `(16 / β²) * (32 * C_ν(α, β)) = O_α(β) < 1` for small `β`. -/
theorem limsup_lintegral_transportCost_empirical_w_le {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ : β ≤ α / 80) :
    let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
    let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
    let Q (N : ℕ) := Measure.pi fun _ : Fin (M N) => weightLaw[β * N]
    let μ (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
      empiricalMeasure (fun j : Fin (M N) => colRatio[a](Finset.univ, Finset.univ, j))
    let ν (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
      empiricalMeasure (fun i : Fin N => rowRatio[a](Finset.univ, Finset.univ, i))
    let ν' (N : ℕ) : Measure ℝ :=
      ((P N).prod (Q N)).map (fun p =>
        (∑ j : Fin (M N), p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹)
    let Cν : ℝ :=
      2 * (2 * exp 1) ^ 4 * (1 + α) * β ^ 3 / (α / 2) ^ 4 +
      80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 4 / (α / 2) ^ 6
    limsup (fun N => ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2) (ν N a) (ν' N) ∂(P N))
        atTop ≤
      ENNReal.ofReal (8 * Cν) *
        limsup (fun N => ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2)
          (μ N p.1) (μ N p.2) ∂((P N).prod (P N))) atTop ∧
    limsup (fun N => ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2)
        (ν N p.1) (ν N p.2) ∂((P N).prod (P N))) atTop ≤
      ENNReal.ofReal (32 * Cν) *
        limsup (fun N => ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2)
          (μ N p.1) (μ N p.2) ∂((P N).prod (P N))) atTop := by
  intro M P Q μ ν ν' Cν
  have hCν_nn : 0 ≤ Cν := by dsimp only [Cν]; positivity
  -- Uniform 4th-moment bound: eventually E w^4 ≤ M4 := 2 * (4 * e * β / α)^4
  let M4 : ℝ := 2 * (4 * exp 1 * β / α) ^ 4
  have hM4_nn : 0 ≤ M4 := by dsimp only [M4]; positivity
  -- Also uniform bound on `∫⁻ x, x^4 dν_N` and `∫⁻ x, x^4 dν'_N`
  have hN_ev : ∀ᶠ N : ℕ in atTop,
      1 ≤ β * (N : ℝ) ∧ 1 ≤ N ∧ 1 ≤ M N ∧
      α * (N : ℝ) / 2 + 2 ≤ (M N - N : ℕ) ∧
      24 * (β * (N : ℝ)) ≤ α * (N : ℝ) / 2 := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (1 / β) (max 2 (6 / α)))
    filter_upwards [eventually_ge_atTop (max N₁ 2)] with N hN
    have hN_ge1 : (N₁ : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_left _ _) hN
    have hN_ge2 : 2 ≤ N := le_trans (le_max_right _ _) hN
    have h1β : 1 / β < N := lt_of_lt_of_le ((le_max_left _ _).trans_lt hN₁) hN_ge1
    have h6α : 6 / α < N := lt_of_lt_of_le
      ((le_max_right _ _).trans (le_max_right _ _) |>.trans_lt hN₁) hN_ge1
    have hγ : 1 ≤ β * (N : ℝ) := by have := (div_lt_iff₀ hβ0).1 h1β; linarith
    have hM_ge : (N : ℝ) * (1 + α) - 1 < (M N : ℝ) := Nat.sub_one_lt_floor _
    have hαN : 6 < α * N := (div_lt_iff₀ hα).1 h6α |>.trans_eq (mul_comm _ _)
    have hMN : N ≤ M N := by
      have : (N : ℝ) < (M N : ℝ) := by nlinarith
      exact (Nat.cast_lt.1 this).le
    have hs : α * (N : ℝ) / 2 + 2 ≤ (M N - N : ℕ) := by
      rw [Nat.cast_sub hMN]; nlinarith
    exact ⟨hγ, by omega, by omega, hs, by nlinarith⟩
  -- Truncation bound for `ν_N` and `ν'_N`: for any `b > 0`, eventually
  -- `∫⁻ a, Δ(ν N a, (ν N a).map (min · b)) ∂P N ≤ M4 / b²` and
  -- `Δ(ν' N, (ν' N).map (min · b)) ≤ M4 / b²`.
  have htrunc_ν : ∀ {b : ℝ}, 0 < b → ∀ᶠ N in atTop,
      ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2)
        (ν N a) ((ν N a).map (min · b)) ∂(P N) ≤ ENNReal.ofReal (M4 / b ^ 2) := by
    intro b hb
    filter_upwards [hN_ev] with N ⟨hγ, hN1, hM1, hs, hγs⟩
    have : IsProbabilityMeasure weightLaw[β * (N : ℝ)] := isProbabilityMeasure_map_exp_neg_mul _
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    have hle_pt : ∀ a, transportCost (fun x y : ℝ => edist x y ^ 2)
        (ν N a) ((ν N a).map (min · b)) ≤
        ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
          ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ, i) ^ 4)) /
          ENNReal.ofReal (b ^ 2) := fun a => by
      refine (transportCost_edist_sq_map_min_le (ν N a) hb).trans_eq ?_
      congr 1
      dsimp only [ν]
      rw [lintegral_empiricalMeasure, Fintype.card_fin]
    refine (lintegral_mono hle_pt).trans ?_
    have hdiv : ∀ x : ℝ≥0∞, x / ENNReal.ofReal (b ^ 2) = (ENNReal.ofReal (b ^ 2))⁻¹ * x :=
      fun x => by rw [div_eq_mul_inv, mul_comm]
    simp_rw [hdiv]
    have hmeas_i : ∀ i : Fin N, Measurable (fun a : Fin N → Fin (M N) → ℝ =>
        ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ, i) ^ 4)) := fun i =>
      (((measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)).pow_const 4).ennreal_ofReal
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by positivity)).ne'),
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (by omega))),
      lintegral_finsetSum Finset.univ fun i _ => hmeas_i i]
    have h4 : ∀ i : Fin N, ∫⁻ a, ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ, i) ^ 4)
        ∂(P N) ≤ ENNReal.ofReal M4 := fun i => by
      have hs' : α * (N : ℝ) / 2 ≤ ((Finset.univ : Finset (Fin (M N))).card -
          ((Finset.univ : Finset (Fin N)).erase i).card : ℕ) := by
        simp only [Finset.card_univ, Fintype.card_fin, card_erase_of_mem (Finset.mem_univ i)]
        have hle : (M N - N : ℕ) ≤ (M N - (N - 1) : ℕ) := by omega
        exact (by linarith : α * (N : ℝ) / 2 ≤ α * (N : ℝ) / 2 + 2).trans
          (hs.trans (Nat.cast_le.2 hle))
      have hbd := lintegral_ofReal_pow_four_cavityW_le_uniformCost
        (ι := Fin N) (κ := Fin (M N)) (S := Finset.univ) (T := Finset.univ) (i := i)
        hγ (Finset.mem_univ i) hs' (by linarith)
      refine hbd.trans_eq ?_
      congr 1; dsimp only [M4]; field_simp; ring
    calc (ENNReal.ofReal (b ^ 2))⁻¹ * ((N : ℝ≥0∞)⁻¹ *
            ∑ i : Fin N, ∫⁻ a, ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ, i) ^ 4) ∂(P N))
        ≤ (ENNReal.ofReal (b ^ 2))⁻¹ * ((N : ℝ≥0∞)⁻¹ * ∑ _i : Fin N, ENNReal.ofReal M4) := by
          gcongr with i; exact h4 i
      _ = ENNReal.ofReal (M4 / b ^ 2) := by
          rw [sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc (N : ℝ≥0∞)⁻¹,
            ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (by omega)) (ENNReal.natCast_ne_top N),
            one_mul, mul_comm, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (by positivity)]
  have htrunc_ν' : ∀ {b : ℝ}, 0 < b → ∀ᶠ N in atTop,
      transportCost (fun x y : ℝ => edist x y ^ 2)
        (ν' N) ((ν' N).map (min · b)) ≤ ENNReal.ofReal (M4 / b ^ 2) := by
    intro b hb
    filter_upwards [hN_ev] with N ⟨hγ, hN1, hM1, hs, hγs⟩
    have : IsProbabilityMeasure weightLaw[β * (N : ℝ)] := isProbabilityMeasure_map_exp_neg_mul _
    have hγ0 : 0 < β * (N : ℝ) := zero_lt_one.trans_le hγ
    refine (transportCost_edist_sq_map_min_le (ν' N) hb).trans ?_
    have hm_map : Measurable (fun p : (Fin N → Fin (M N) → ℝ) × (Fin (M N) → ℝ) =>
        (∑ j : Fin (M N), p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹) :=
      (Finset.measurable_sum Finset.univ fun j _ =>
        ((measurable_pi_apply j).comp measurable_snd).mul
          (((measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)).comp
            measurable_fst)).inv
    have hint_ν' : ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(ν' N) ≤ ENNReal.ofReal M4 := by
      -- Identify ν' N with the law of rowRatio on Fin (N + 1) × Fin (M N), or apply
      -- integral_rpow_neg_sum_mul_pi_le directly conditional on a!
      dsimp only [ν']
      have hpow4 : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ 4)) :=
        (measurable_id.pow_const 4).ennreal_ofReal
      let f4 : (Fin N → Fin (M N) → ℝ) × (Fin (M N) → ℝ) → ℝ≥0∞ := fun p =>
        ENNReal.ofReal (((∑ j : Fin (M N), p.2 j *
          colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹) ^ 4)
      have hf4 : Measurable f4 := hpow4.comp hm_map
      rw [lintegral_map hpow4 hm_map, lintegral_prod f4 hf4.aemeasurable]
      have hae := ae_forall_forall_pi_pi (ι := Fin N) (κ := Fin (M N))
        ((ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => (exp_pos _).trans_le ht.1)
      have h01 : ∀ᵐ t ∂weightLaw[β * (N : ℝ)], t ∈ Set.Icc (0 : ℝ) 1 :=
        (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => ⟨(exp_pos _).le.trans ht.1, ht.2⟩
      have hinner : ∀ᵐ a ∂(P N),
          ∫⁻ r, ENNReal.ofReal (((∑ j : Fin (M N), r j *
            colRatio[a](Finset.univ, Finset.univ, j))⁻¹) ^ 4)
            ∂(Q N) ≤ ENNReal.ofReal M4 := by
        filter_upwards [hae] with a ha
        let u : Fin (M N) → ℝ := fun j => colRatio[a](Finset.univ, Finset.univ, j)
        have ha0 : ∀ x ∈ (Finset.univ : Finset (Fin N)),
            ∀ y ∈ (Finset.univ : Finset (Fin (M N))), 0 ≤ a x y := fun x _ y _ => (ha x y).le
        have hMN : N ≤ M N := by
          by_contra! h
          have hz : M N - N = 0 := Nat.sub_eq_zero_of_le h.le
          rw [hz, Nat.cast_zero] at hs
          linarith
        have hZ : Z[a]((Finset.univ : Finset (Fin N)), (Finset.univ : Finset (Fin (M N)))) ≠ 0 :=
          (Finset.embeddingSum_pos (fun x _ y _ => ha x y) (by simpa using hMN)).ne'
        have hsum_u : ∑ j : Fin (M N), u j = (M N - N : ℕ) := by
          simpa [u, Finset.card_univ, Fintype.card_fin] using sum_embeddingSum_erase_div a hZ
        have hθs : 8 ≤ (2 * (β * (N : ℝ)))⁻¹ * (α * (N : ℝ) / 2) := by
          rw [← div_eq_inv_mul]; exact (le_div_iff₀ (by positivity)).2 (by linarith)
        have ⟨hpos, hint4, hle4⟩ := integral_rpow_neg_sum_mul_pi_le h01 (by positivity)
          (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht)
          (v := u) (fun j => embeddingSum_erase_div_nonneg ha0)
          (fun j => embeddingSum_erase_div_le_one ha0)
          (s := α * (N : ℝ) / 2) (by rw [hsum_u]; linarith) (q := 4) (by norm_num) (by linarith)
        have hEq_ae : ∀ᵐ r ∂(Q N),
            ENNReal.ofReal (((∑ j : Fin (M N), r j * u j)⁻¹) ^ 4) =
            ENNReal.ofReal ((∑ j : Fin (M N), u j * r j) ^ (-(4 : ℝ))) := by
          filter_upwards [ae_forall_mem_Icc_pi (ι := Fin (M N)) h01] with r hr
          congr 1
          have hcomm : ∑ j : Fin (M N), r j * u j = ∑ j : Fin (M N), u j * r j :=
            sum_congr rfl fun j _ => mul_comm _ _
          have hnn : 0 ≤ ∑ j : Fin (M N), u j * r j :=
            sum_nonneg fun j _ => mul_nonneg (embeddingSum_erase_div_nonneg ha0) (hr j).1
          rw [hcomm, rpow_neg hnn, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast, inv_pow]
        rw [lintegral_congr_ae hEq_ae,
          ← ofReal_integral_eq_lintegral_ofReal hint4 (hpos.mono fun r hr => rpow_nonneg hr.le _)]
        refine ENNReal.ofReal_le_ofReal (hle4.trans_eq ?_)
        dsimp only [M4]
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
        congr 2; field_simp; ring
      calc ∫⁻ a, ∫⁻ r, ENNReal.ofReal (((∑ j, r j *
        colRatio[a](Finset.univ, Finset.univ, j))⁻¹) ^ 4)
              ∂(Q N) ∂(P N)
          ≤ ∫⁻ _a, ENNReal.ofReal M4 ∂(P N) := lintegral_mono_ae hinner
        _ = ENNReal.ofReal M4 := by simp
    calc (∫⁻ x, ENNReal.ofReal (x ^ 4) ∂ν' N) / ENNReal.ofReal (b ^ 2)
        ≤ ENNReal.ofReal M4 / ENNReal.ofReal (b ^ 2) := ENNReal.div_le_div_right hint_ν' _
      _ = ENNReal.ofReal (M4 / b ^ 2) := (ENNReal.ofReal_div_of_pos (by positivity)).symm
  -- Measurable upper envelope `h_env N a = Cν * ∫⁻ a', Δ(μ N a, μ N a') ∂P N`.
  let h_env (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal Cν *
      ∫⁻ a', transportCost (fun x y : ℝ => edist x y ^ 2) (μ N a) (μ N a') ∂(P N)
  have h_env_meas : ∀ N, Measurable (h_env N) := fun N => by
    have hX : Measurable (fun a : Fin N → Fin (M N) → ℝ =>
        fun j : Fin (M N) => colRatio[a](Finset.univ, Finset.univ, j)) :=
      measurable_pi_iff.2 fun j => (measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)
    have hΔ : Measurable (fun p : (Fin N → Fin (M N) → ℝ) × (Fin N → Fin (M N) → ℝ) =>
        transportCost (fun x y : ℝ => edist x y ^ 2) (μ N p.1) (μ N p.2)) := by
      have hΔ_eq : (fun p : (Fin N → Fin (M N) → ℝ) × (Fin N → Fin (M N) → ℝ) =>
          transportCost (fun x y : ℝ => edist x y ^ 2) (μ N p.1) (μ N p.2)) =
          fun p => ⨅ σ : Equiv.Perm (Fin (M N)), (Fintype.card (Fin (M N)) : ℝ≥0∞)⁻¹ *
            ∑ j : Fin (M N), edist (colRatio[p.1](Finset.univ, Finset.univ, j))
              (colRatio[p.2](Finset.univ, Finset.univ, σ j)) ^ 2 := by
        ext p
        exact transportCost_empiricalMeasure_eq_iInf_perm (measurable_edist.pow_const 2) _ _
      rw [hΔ_eq]
      refine Measurable.iInf fun σ => measurable_const.mul (Finset.measurable_sum _ fun j _ => ?_)
      exact (measurable_edist.comp (((measurable_pi_apply j).comp (hX.comp measurable_fst)).prodMk
        ((measurable_pi_apply (σ j)).comp (hX.comp measurable_snd)))).pow_const 2
    exact measurable_const.mul hΔ.lintegral_prod_right'
  have h_env_int : ∀ N, ∫⁻ a, h_env N a ∂(P N) = ENNReal.ofReal Cν *
      ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2) (μ N p.1) (μ N p.2)
        ∂((P N).prod (P N)) := fun N => by
    have : IsProbabilityMeasure weightLaw[β * (N : ℝ)] := isProbabilityMeasure_map_exp_neg_mul _
    have hX : Measurable (fun a : Fin N → Fin (M N) → ℝ =>
        fun j : Fin (M N) => colRatio[a](Finset.univ, Finset.univ, j)) :=
      measurable_pi_iff.2 fun j => (measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)
    have hΔ : Measurable (fun p : (Fin N → Fin (M N) → ℝ) × (Fin N → Fin (M N) → ℝ) =>
        transportCost (fun x y : ℝ => edist x y ^ 2) (μ N p.1) (μ N p.2)) := by
      have hΔ_eq : (fun p : (Fin N → Fin (M N) → ℝ) × (Fin N → Fin (M N) → ℝ) =>
          transportCost (fun x y : ℝ => edist x y ^ 2) (μ N p.1) (μ N p.2)) =
          fun p => ⨅ σ : Equiv.Perm (Fin (M N)), (Fintype.card (Fin (M N)) : ℝ≥0∞)⁻¹ *
            ∑ j : Fin (M N), edist (colRatio[p.1](Finset.univ, Finset.univ, j))
              (colRatio[p.2](Finset.univ, Finset.univ, σ j)) ^ 2 := by
        ext p
        exact transportCost_empiricalMeasure_eq_iInf_perm (measurable_edist.pow_const 2) _ _
      rw [hΔ_eq]
      refine Measurable.iInf fun σ => measurable_const.mul (Finset.measurable_sum _ fun j _ => ?_)
      exact (measurable_edist.comp (((measurable_pi_apply j).comp (hX.comp measurable_fst)).prodMk
        ((measurable_pi_apply (σ j)).comp (hX.comp measurable_snd)))).pow_const 2
    dsimp only [h_env]
    rw [lintegral_const_mul _ hΔ.lintegral_prod_right', lintegral_prod _ hΔ.aemeasurable]
  -- Pointwise a.e. Lemma 7.5.12 (for truncated νbarb, ν'b, since `|min x b - min y b| ≤ |x - y|`)
  have h7512_ae : ∀ (b : ℝ), ∀ᶠ N : ℕ in atTop, ∀ᵐ a ∂(P N),
      transportCost (fun x y : ℝ => edist x y ^ 2)
        ((Q N).map (fun r =>
          min ((∑ j : Fin (M N), r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹) b))
        (((P N).prod (Q N)).map (fun p =>
          min ((∑ j : Fin (M N), p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹) b)) ≤
      h_env N a := by
    intro b
    filter_upwards [hN_ev] with N ⟨hγ, hN1, hM1, hs, hγs⟩
    have hγ0 : 0 < β * (N : ℝ) := zero_lt_one.trans_le hγ
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    have : IsProbabilityMeasure weightLaw[β * (N : ℝ)] := isProbabilityMeasure_map_exp_neg_mul _
    have : Nonempty (Fin (M N)) := Fin.pos_iff_nonempty.1 (by omega)
    let X : (Fin N → Fin (M N) → ℝ) → Fin (M N) → ℝ :=
      fun a j => colRatio[a](Finset.univ, Finset.univ, j)
    let F : (Fin (M N) → ℝ) → (Fin (M N) → ℝ) → ℝ := fun
      r u => min ((∑ j : Fin (M N), r j * u j)⁻¹) b
    have hX : Measurable X := measurable_pi_iff.2 fun j =>
      (measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)
    have hF : Measurable (Function.uncurry F) :=
      ((Finset.measurable_sum Finset.univ fun j _ =>
        ((measurable_pi_apply j).comp measurable_fst).mul
          ((measurable_pi_apply j).comp measurable_snd)).inv).min measurable_const
    have hperm : ∀ (τ : Equiv.Perm (Fin (M N))) (r u : Fin (M N) → ℝ),
        F (r ∘ τ) u = F r (u ∘ τ.symm) := fun τ r u => by
      dsimp only [F]
      congr 2
      exact Fintype.sum_equiv τ _ _ fun j => by simp
    let A : Set (Fin (M N) → ℝ) :=
      {u | (∀ j, u j ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ j, u j = (M N - N : ℕ)}
    have hAperm : ∀ (τ : Equiv.Perm (Fin (M N))) {u : Fin (M N) → ℝ}, u ∈ A → u ∘ τ ∈ A :=
      fun τ u ⟨hu01, husum⟩ => ⟨fun j => hu01 (τ j),
        (Fintype.sum_equiv τ _ _ fun _ => rfl).trans husum⟩
    have hXA : ∀ᵐ a ∂(P N), X a ∈ A := by
      have hae := ae_forall_forall_pi_pi (ι := Fin N) (κ := Fin (M N))
        ((ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => (exp_pos _).trans_le ht.1)
      have hMN : N ≤ M N := by
        by_contra! h
        have hz : M N - N = 0 := Nat.sub_eq_zero_of_le h.le
        rw [hz, Nat.cast_zero] at hs; linarith
      filter_upwards [hae] with a ha
      have ha0 : ∀ x ∈ (Finset.univ : Finset (Fin N)),
          ∀ y ∈ (Finset.univ : Finset (Fin (M N))), 0 ≤ a x y := fun x _ y _ => (ha x y).le
      have hZ : Z[a]((Finset.univ : Finset (Fin N)), (Finset.univ : Finset (Fin (M N)))) ≠ 0 :=
        (Finset.embeddingSum_pos (fun x _ y _ => ha x y) (by simpa using hMN)).ne'
      exact ⟨fun j => ⟨embeddingSum_erase_div_nonneg ha0, embeddingSum_erase_div_le_one ha0⟩,
        by simpa [X, Finset.card_univ, Fintype.card_fin] using sum_embeddingSum_erase_div a hZ⟩
    have hC : ∀ u ∈ A, ∀ u' ∈ A,
        ∫⁻ r, edist (F r u) (F r u') ^ 2 ∂(Q N) ≤
          ENNReal.ofReal Cν *
            ((Fintype.card (Fin (M N)) : ℝ≥0∞)⁻¹ * ∑ j : Fin (M N), edist (u j) (u' j) ^ 2) := by
      intro u ⟨hu01, husum⟩ u' ⟨hu'01, hu'sum⟩
      have hmin_le : ∀ r, edist (F r u) (F r u') ^ 2 ≤
          edist ((∑ j : Fin (M N), r j * u j)⁻¹) ((∑ j : Fin (M N), r j * u' j)⁻¹) ^ 2 := fun
            r => by
        dsimp only [F]
        refine pow_le_pow_left₀ zero_le ?_ 2
        rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        set x := (∑ j : Fin (M N), r j * u j)⁻¹
        set y := (∑ j : Fin (M N), r j * u' j)⁻¹
        have hxy : x - y ≤ |x - y| := le_abs_self _
        have hyx : -(x - y) ≤ |x - y| := neg_le_abs _
        rcases le_total x b with hx | hx <;> rcases le_total y b with hy | hy
        · rw [min_eq_left hx, min_eq_left hy]
        · rw [min_eq_left hx, min_eq_right hy, abs_of_nonpos (by linarith)]; linarith
        · rw [min_eq_right hx, min_eq_left hy, abs_of_nonneg (by linarith)]; linarith
        · rw [min_eq_right hx, min_eq_right hy, sub_self, abs_zero]; exact abs_nonneg _
      refine (lintegral_mono hmin_le).trans ?_
      have h7511 := lintegral_edist_sq_inv_sum_le_uniformCost (κ := Fin (M N))
        (γ := β * (N : ℝ)) (s := α * (N : ℝ) / 2) hγ hγs hu01 hu'01
        (husum.trans hu'sum.symm) (husum ▸ hs)
      refine h7511.trans ?_
      gcongr
      -- Show `(M N) * (β N)³ / (α N / 2)⁴ ≤ (1 + α) * β³ / (α / 2)⁴` (since `M N ≤ N (1 + α)`)
      have hM_le : (M N : ℝ) ≤ (N : ℝ) * (1 + α) := Nat.floor_le (by positivity)
      rw [Fintype.card_fin]
      have h1 : 2 * (2 * exp 1) ^ 4 * (M N : ℝ) * (β * (N : ℝ)) ^ 3 / (α * (N : ℝ) / 2) ^ 4 ≤
          2 * (2 * exp 1) ^ 4 * (1 + α) * β ^ 3 / (α / 2) ^ 4 := by
        have heq : 2 * (2 * exp 1) ^ 4 * ((N : ℝ) * (1 + α)) * (β * (N : ℝ)) ^ 3 /
            (α * (N : ℝ) / 2) ^ 4 =
            2 * (2 * exp 1) ^ 4 * (1 + α) * β ^ 3 / (α / 2) ^ 4 := by
          field_simp
        rw [← heq]
        gcongr
      have h2 : 80 * (2 * exp 1) ^ 6 * (M N : ℝ) ^ 2 * (β * (N : ℝ)) ^ 4 / (α * (N : ℝ) / 2) ^ 6 ≤
          80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 4 / (α / 2) ^ 6 := by
        have heq : 80 * (2 * exp 1) ^ 6 * ((N : ℝ) * (1 + α)) ^ 2 * (β * (N : ℝ)) ^ 4 /
            (α * (N : ℝ) / 2) ^ 6 =
            80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 4 / (α / 2) ^ 6 := by
          field_simp
        rw [← heq]
        gcongr
      exact add_le_add h1 h2
    exact ae_transportCost_edist_sq_map_le_of_perm_invariant (P N) weightLaw[β * (N : ℝ)]
      X hX F hF hperm hAperm hXA hC
  -- For every b > 0, `limsup E Δ(ν_N, ν'_N) ≤ 8 * Cν * limsup E Δ(μ_N, μ_N~) + 6 * M4 / b²`
  have hpart1_b : ∀ b : ℝ, 0 < b →
      limsup (fun N => ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2) (ν N a) (ν' N) ∂(P N))
          atTop ≤
        ENNReal.ofReal (8 * Cν) *
          limsup (fun N => ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2)
            (μ N p.1) (μ N p.2) ∂((P N).prod (P N))) atTop +
        ENNReal.ofReal (6 * M4 / b ^ 2) := by
    intro b hb
    obtain ⟨g, hgm, hgle, hglim⟩ := exists_measurable_ge_empirical_w_bar_trunc hα hβ0 hβ hb
    -- Pointwise a.e., Δ(ν N a, ν' N) ≤ 2 Δ(ν, νb) + 4 Δ(νb, νbarb) + 8 Δ(νbarb, ν'b) + 8 Δ(ν'b, ν')
    -- Wait: let's do two steps:
    -- Step A: Δ(ν N a, ν' N) ≤ 2 Δ(ν N a, νb N a) + 2 Δ(νb N a, ν' N)
    -- Step B: Δ(νb N a, ν' N) ≤ 2 Δ(νb N a, ν'b N) + 2 Δ(ν'b N, ν' N)
    -- Step C: Δ(νb N a, ν'b N) ≤ 2 Δ(νb N a, νbarb N a) + 2 Δ(νbarb N a, ν'b N)
    -- Combined: Δ(ν, ν') ≤ 2 Δ(ν, νb) + 8 g + 8 h_env + 4 Δ(ν'b, ν')!
    -- Wait: 2 + 4 = 6 for the M4 / b² term, and 8 for h_env!
    have htri : ∀ᶠ N in atTop,
        ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2) (ν N a) (ν' N) ∂(P N) ≤
        ENNReal.ofReal (6 * M4 / b ^ 2) +
          8 * (∫⁻ a, g N a ∂(P N) + ∫⁻ a, h_env N a ∂(P N)) := by
      filter_upwards [hN_ev, htrunc_ν hb, htrunc_ν' hb, hgle, h7512_ae b] with
        N ⟨hγ, hN1, hM1, hs, hγs⟩ htν htν' hgb h7512
      have : IsProbabilityMeasure weightLaw[β * (N : ℝ)] := isProbabilityMeasure_map_exp_neg_mul _
      have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 (by omega)
      let νb (a : Fin N → Fin (M N) → ℝ) : Measure ℝ := (ν N a).map (min · b)
      let ν'b : Measure ℝ := (ν' N).map (min · b)
      let νbarb (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
        (Q N).map (fun r =>
          min ((∑ j : Fin (M N), r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹) b)
      have hmin_meas : Measurable (fun x : ℝ => min x b) := measurable_id.min measurable_const
      have hνb_eq : ∀ a, νb a =
          empiricalMeasure (fun i : Fin N => min (rowRatio[a](Finset.univ, Finset.univ, i)) b) :=
        fun a => map_empiricalMeasure _ hmin_meas
      have hν'b_eq : ν'b = ((P N).prod (Q N)).map (fun p =>
          min ((∑ j : Fin (M N), p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹) b) := by
        have hm_map : Measurable (fun p : (Fin N → Fin (M N) → ℝ) × (Fin (M N) → ℝ) =>
            (∑ j : Fin (M N), p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹) :=
          (Finset.measurable_sum Finset.univ fun j _ =>
            ((measurable_pi_apply j).comp measurable_snd).mul
              (((measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)).comp
                measurable_fst)).inv
        dsimp only [ν'b, ν']
        rw [Measure.map_map hmin_meas hm_map]
        rfl
      have hνb_fin : ∀ a, IsFiniteMeasure (νb a) := fun a => by rw [hνb_eq a]; infer_instance
      have hν'b_fin : IsFiniteMeasure ν'b := by
        rw [hν'b_eq]
        have hm : Measurable (fun p : (Fin N → Fin (M N) → ℝ) × (Fin (M N) → ℝ) =>
            min ((∑ j : Fin (M N), p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹) b) :=
          ((Finset.measurable_sum Finset.univ fun j _ =>
            ((measurable_pi_apply j).comp measurable_snd).mul
              (((measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)).comp
                measurable_fst)).inv).min measurable_const
        exact ⟨by
          rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
          exact ENNReal.one_lt_top⟩
      have hνbarb_fin : ∀ a, IsFiniteMeasure (νbarb a) := fun a => by
        have hm : Measurable (fun r : Fin (M N) → ℝ =>
            min ((∑ j : Fin (M N), r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹) b) :=
          ((Finset.measurable_sum Finset.univ fun j _ =>
            (measurable_pi_apply j).mul_const _).inv).min measurable_const
        exact ⟨by
          rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
          exact ENNReal.one_lt_top⟩
      have hsymm' : transportCost (fun x y : ℝ => edist x y ^ 2) ν'b (ν' N) =
          transportCost (fun x y : ℝ => edist x y ^ 2) (ν' N) ν'b := by
        have h := transportCost_swap (fun x y : ℝ => edist x y ^ 2) (ν' N) ν'b
        have hc : (fun x y : ℝ => edist y x ^ 2) = (fun x y : ℝ => edist x y ^ 2) := by
          ext x y; rw [edist_comm]
        rwa [hc] at h
      have hpt : ∀ᵐ a ∂(P N), transportCost (fun x y : ℝ => edist x y ^ 2) (ν N a) (ν' N) ≤
          2 * transportCost (fun x y : ℝ => edist x y ^ 2) (ν N a) (νb a) +
          (4 * ENNReal.ofReal (M4 / b ^ 2) + (8 * g N a + 8 * h_env N a)) := by
        filter_upwards [hgb, h7512] with a hga hha
        have := hνb_fin a
        have := hνbarb_fin a
        have h1 := transportCost_edist_sq_le_two_mul_add (ν N a) (νb a) (ν' N)
        have h2 := transportCost_edist_sq_le_two_mul_add (νb a) ν'b (ν' N)
        have h3 := transportCost_edist_sq_le_two_mul_add (νb a) (νbarb a) ν'b
        rw [hνb_eq a] at h3
        rw [hν'b_eq] at h3
        have h3' : transportCost (fun x y : ℝ => edist x y ^ 2) (νb a) ν'b ≤
            2 * (g N a + h_env N a) := by
          rw [hνb_eq a, hν'b_eq]
          exact h3.trans (mul_le_mul_right (add_le_add hga hha) 2)
        have h2' : transportCost (fun x y : ℝ => edist x y ^ 2) (νb a) (ν' N) ≤
            2 * (2 * (g N a + h_env N a) + ENNReal.ofReal (M4 / b ^ 2)) := by
          refine h2.trans (mul_le_mul_right (add_le_add h3' ?_) 2)
          rw [hsymm']; exact htν'
        refine h1.trans ((mul_le_mul_right (add_le_add le_rfl h2') 2).trans_eq ?_)
        ring
      have hm_rest : Measurable (fun a : Fin N → Fin (M N) → ℝ =>
          4 * ENNReal.ofReal (M4 / b ^ 2) + (8 * g N a + 8 * h_env N a)) :=
        measurable_const.add ((measurable_const.mul (hgm N)).add (measurable_const.mul
          (h_env_meas N)))
      calc ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2) (ν N a) (ν' N) ∂(P N)
          ≤ ∫⁻ a, (2 * transportCost (fun x y : ℝ => edist x y ^ 2) (ν N a) (νb a) +
              (4 * ENNReal.ofReal (M4 / b ^ 2) + (8 * g N a + 8 * h_env N a))) ∂(P N) :=
            lintegral_mono_ae hpt
        _ = ∫⁻ a, 2 * transportCost (fun x y : ℝ => edist x y ^ 2) (ν N a) (νb a) ∂(P N) +
              ∫⁻ a, (4 * ENNReal.ofReal (M4 / b ^ 2) + (8 * g N a + 8 * h_env N a)) ∂(P N) :=
            lintegral_add_right _ hm_rest
        _ = 2 * ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2) (ν N a) (νb a) ∂(P N) +
              (4 * ENNReal.ofReal (M4 / b ^ 2) +
                (8 * ∫⁻ a, g N a ∂(P N) + 8 * ∫⁻ a, h_env N a ∂(P N))) := by
            have h8g : Measurable (fun a : Fin N → Fin (M N) → ℝ => 8 * g N a) :=
              measurable_const.mul (hgm N)
            rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
              lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_add_left h8g,
              lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
        _ ≤ 2 * ENNReal.ofReal (M4 / b ^ 2) +
              (4 * ENNReal.ofReal (M4 / b ^ 2) +
                (8 * ∫⁻ a, g N a ∂(P N) + 8 * ∫⁻ a, h_env N a ∂(P N))) := by
            gcongr
        _ = ENNReal.ofReal (6 * M4 / b ^ 2) +
              8 * (∫⁻ a, g N a ∂(P N) + ∫⁻ a, h_env N a ∂(P N)) := by
            rw [← add_assoc, ← add_mul, show (2 : ℝ≥0∞) + 4 = ENNReal.ofReal 6 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num), mul_div_assoc', mul_add]
    have h1 := limsup_le_limsup htri (by isBoundedDefault) (by isBoundedDefault)
    have h2 := limsup_add_le_ennreal (fun _ => ENNReal.ofReal (6 * M4 / b ^ 2))
      (fun N => 8 * (∫⁻ a, g N a ∂(P N) + ∫⁻ a, h_env N a ∂(P N)))
    have h3 : limsup (fun N => 8 * (∫⁻ a, g N a ∂(P N) + ∫⁻ a, h_env N a ∂(P N))) atTop ≤
        8 * limsup (fun N => ∫⁻ a, h_env N a ∂(P N)) atTop := by
      have hmul := limsup_const_mul_le (c := 8) ENNReal.ofNat_ne_top
        (fun N => ∫⁻ a, g N a ∂(P N) + ∫⁻ a, h_env N a ∂(P N))
      have hadd := limsup_add_le_ennreal (fun N => ∫⁻ a, g N a ∂(P N))
        (fun N => ∫⁻ a, h_env N a ∂(P N))
      rw [hglim.limsup_eq, zero_add] at hadd
      exact hmul.trans (mul_le_mul_right hadd 8)
    have h4 : limsup (fun N => ∫⁻ a, h_env N a ∂(P N)) atTop ≤
        ENNReal.ofReal Cν *
          limsup (fun N => ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2) (μ N p.1) (μ N p.2)
            ∂((P N).prod (P N))) atTop := by
      simp_rw [h_env_int]
      exact limsup_const_mul_le ENNReal.ofReal_ne_top _
    refine (h1.trans h2).trans ?_
    rw [limsup_const, add_comm]
    refine add_le_add ?_ le_rfl
    refine (h3.trans (mul_le_mul_right h4 8)).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by positivity)]
  -- Let b → ∞ to drop `6 * M4 / b²`!
  have hpart1 : limsup (fun N => ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2) (ν N a) (ν' N)
        ∂(P N)) atTop ≤
      ENNReal.ofReal (8 * Cν) *
        limsup (fun N => ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2)
          (μ N p.1) (μ N p.2) ∂((P N).prod (P N))) atTop := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rcases eq_or_ne M4 0 with hM4_0 | hM4_ne
    · have h := hpart1_b 1 zero_lt_one
      simp only [hM4_0, mul_zero, zero_div, ENNReal.ofReal_zero, add_zero] at h
      exact h.trans le_self_add
    · have hM4_pos : 0 < M4 := lt_of_le_of_ne hM4_nn (Ne.symm hM4_ne)
      have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
      obtain ⟨b, hb_gt⟩ := exists_nat_gt (Real.sqrt (6 * M4 / (ε : ℝ)))
      have hb_pos : (0 : ℝ) < (b + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos b)
      have hle : 6 * M4 / ((b + 1 : ℕ) : ℝ) ^ 2 ≤ (ε : ℝ) := by
        have hlt : Real.sqrt (6 * M4 / (ε : ℝ)) < (b + 1 : ℕ) :=
          hb_gt.trans (by exact_mod_cast Nat.lt_succ_self b)
        have hsq : 6 * M4 / (ε : ℝ) < ((b + 1 : ℕ) : ℝ) ^ 2 := by
          have := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
          rwa [Real.sq_sqrt (by positivity)] at this
        exact ((div_le_iff₀ (by positivity)).2 ((div_lt_iff₀ hε_pos).1 hsq |>.le.trans_eq
          (mul_comm _ _)))
      refine (hpart1_b (b + 1 : ℕ) hb_pos).trans (add_le_add le_rfl ?_)
      calc ENNReal.ofReal (6 * M4 / ((b + 1 : ℕ) : ℝ) ^ 2)
          ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hle
        _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  -- Part 2: For every b > 0, `Δ(ν p.1, ν p.2) ≤ 4 * (Δ(ν, νb) + ...)` using measurable envelopes
  have hpart2 : limsup (fun N => ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2)
        (ν N p.1) (ν N p.2) ∂((P N).prod (P N))) atTop ≤
      ENNReal.ofReal (32 * Cν) *
        limsup (fun N => ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2)
          (μ N p.1) (μ N p.2) ∂((P N).prod (P N))) atTop := by
    -- Same truncation + measurable envelope `G_b N a = 2 L_b + 4 M4/b² + 8 g + 8 h_env`
    -- where `L_b N a = ((N : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (w(i)^4)) / b²` is measurable!
    have hpart2_b : ∀ b : ℝ, 0 < b →
        limsup (fun N => ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2)
            (ν N p.1) (ν N p.2) ∂((P N).prod (P N))) atTop ≤
          ENNReal.ofReal (32 * Cν) *
            limsup (fun N => ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2)
              (μ N p.1) (μ N p.2) ∂((P N).prod (P N))) atTop +
          ENNReal.ofReal (24 * M4 / b ^ 2) := by
      intro b hb
      obtain ⟨g, hgm, hgle, hglim⟩ := exists_measurable_ge_empirical_w_bar_trunc hα hβ0 hβ hb
      let L (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : ℝ≥0∞ :=
        ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
          ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ, i) ^ 4)) /
          ENNReal.ofReal (b ^ 2)
      let G (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : ℝ≥0∞ :=
        2 * L N a + (4 * ENNReal.ofReal (M4 / b ^ 2) + (8 * g N a + 8 * h_env N a))
      have hLm : ∀ N, Measurable (L N) := fun N =>
        (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
          (((measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)).pow_const
            4).ennreal_ofReal)).div_const _
      have hGm : ∀ N, Measurable (G N) := fun N =>
        (measurable_const.mul (hLm N)).add
          (measurable_const.add ((measurable_const.mul (hgm N)).add
            (measurable_const.mul (h_env_meas N))))
      have htri2 : ∀ᶠ N in atTop,
          ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2) (ν N p.1) (ν N p.2)
            ∂((P N).prod (P N)) ≤
          ENNReal.ofReal (24 * M4 / b ^ 2) +
            32 * (∫⁻ a, g N a ∂(P N) + ∫⁻ a, h_env N a ∂(P N)) := by
        filter_upwards [hN_ev, htrunc_ν' hb, hgle, h7512_ae b] with
          N ⟨hγ, hN1, hM1, hs, hγs⟩ htν' hgb h7512
        have : IsProbabilityMeasure weightLaw[β * (N : ℝ)] := isProbabilityMeasure_map_exp_neg_mul _
        have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 (by omega)
        let νb (a : Fin N → Fin (M N) → ℝ) : Measure ℝ := (ν N a).map (min · b)
        let ν'b : Measure ℝ := (ν' N).map (min · b)
        let νbarb (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
          (Q N).map (fun r =>
            min ((∑ j : Fin (M N), r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹) b)
        have hmin_meas : Measurable (fun x : ℝ => min x b) := measurable_id.min measurable_const
        have hνb_eq : ∀ a, νb a =
            empiricalMeasure (fun i : Fin N => min (rowRatio[a](Finset.univ, Finset.univ, i)) b) :=
          fun a => map_empiricalMeasure _ hmin_meas
        have hν'b_eq : ν'b = ((P N).prod (Q N)).map (fun p =>
            min ((∑ j : Fin (M N), p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹) b) := by
          have hm_map : Measurable (fun p : (Fin N → Fin (M N) → ℝ) × (Fin (M N) → ℝ) =>
              (∑ j : Fin (M N), p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹) :=
            (Finset.measurable_sum Finset.univ fun j _ =>
              ((measurable_pi_apply j).comp measurable_snd).mul
                (((measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)).comp
                  measurable_fst)).inv
          dsimp only [ν'b, ν']
          rw [Measure.map_map hmin_meas hm_map]
          rfl
        have hν'_fin : IsFiniteMeasure (ν' N) := by
          have hm : Measurable (fun p : (Fin N → Fin (M N) → ℝ) × (Fin (M N) → ℝ) =>
              (∑ j : Fin (M N), p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹) :=
            (Finset.measurable_sum Finset.univ fun j _ =>
              ((measurable_pi_apply j).comp measurable_snd).mul
                (((measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)).comp
                  measurable_fst)).inv
          exact ⟨by
          rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
          exact ENNReal.one_lt_top⟩
        have hνb_fin : ∀ a, IsFiniteMeasure (νb a) := fun a => by rw [hνb_eq a]; infer_instance
        have hν'b_fin : IsFiniteMeasure ν'b := by
          rw [hν'b_eq]
          have hm : Measurable (fun p : (Fin N → Fin (M N) → ℝ) × (Fin (M N) → ℝ) =>
              min ((∑ j : Fin (M N), p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹) b) :=
            ((Finset.measurable_sum Finset.univ fun j _ =>
              ((measurable_pi_apply j).comp measurable_snd).mul
                (((measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)).comp
                  measurable_fst)).inv).min measurable_const
          exact ⟨by
          rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
          exact ENNReal.one_lt_top⟩
        have hνbarb_fin : ∀ a, IsFiniteMeasure (νbarb a) := fun a => by
          have hm : Measurable (fun r : Fin (M N) → ℝ =>
              min ((∑ j : Fin (M N), r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹) b) :=
            ((Finset.measurable_sum Finset.univ fun j _ =>
              (measurable_pi_apply j).mul_const _).inv).min measurable_const
          exact ⟨by
          rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
          exact ENNReal.one_lt_top⟩
        have hsymm' : transportCost (fun x y : ℝ => edist x y ^ 2) ν'b (ν' N) =
            transportCost (fun x y : ℝ => edist x y ^ 2) (ν' N) ν'b := by
          have h := transportCost_swap (fun x y : ℝ => edist x y ^ 2) (ν' N) ν'b
          have hc : (fun x y : ℝ => edist y x ^ 2) = (fun x y : ℝ => edist x y ^ 2) := by
            ext x y; rw [edist_comm]
          rwa [hc] at h
        have hsymm_ν : ∀ a, transportCost (fun x y : ℝ => edist x y ^ 2) (ν' N) (ν N a) =
            transportCost (fun x y : ℝ => edist x y ^ 2) (ν N a) (ν' N) := fun a => by
          have h := transportCost_swap (fun x y : ℝ => edist x y ^ 2) (ν N a) (ν' N)
          have hc : (fun x y : ℝ => edist y x ^ 2) = (fun x y : ℝ => edist x y ^ 2) := by
            ext x y; rw [edist_comm]
          rwa [hc] at h
        have hG_ge : ∀ᵐ a ∂(P N), transportCost (fun x y : ℝ => edist x y ^ 2) (ν N a) (ν' N) ≤
            G N a := by
          filter_upwards [hgb, h7512] with a hga hha
          have := hνb_fin a
          have := hνbarb_fin a
          have hL_ge : transportCost (fun x y : ℝ => edist x y ^ 2) (ν N a) (νb a) ≤ L N a := by
            refine (transportCost_edist_sq_map_min_le (ν N a) hb).trans_eq ?_
            congr 1; dsimp only [ν]; rw [lintegral_empiricalMeasure, Fintype.card_fin]
          have h1 := transportCost_edist_sq_le_two_mul_add (ν N a) (νb a) (ν' N)
          have h2 := transportCost_edist_sq_le_two_mul_add (νb a) ν'b (ν' N)
          have h3 := transportCost_edist_sq_le_two_mul_add (νb a) (νbarb a) ν'b
          have h3' : transportCost (fun x y : ℝ => edist x y ^ 2) (νb a) ν'b ≤
              2 * (g N a + h_env N a) := by
            rw [hνb_eq a, hν'b_eq] at h3 ⊢
            exact h3.trans (mul_le_mul_right (add_le_add hga hha) 2)
          have h2' : transportCost (fun x y : ℝ => edist x y ^ 2) (νb a) (ν' N) ≤
              2 * (2 * (g N a + h_env N a) + ENNReal.ofReal (M4 / b ^ 2)) := by
            refine h2.trans (mul_le_mul_right (add_le_add h3' ?_) 2)
            rw [hsymm']; exact htν'
          refine h1.trans ((mul_le_mul_right (add_le_add hL_ge h2') 2).trans_eq ?_)
          dsimp only [G]; ring
        have hL_int : ∫⁻ a, L N a ∂(P N) ≤ ENNReal.ofReal (M4 / b ^ 2) := by
          have hdiv : ∀ x : ℝ≥0∞, x / ENNReal.ofReal (b ^ 2) = (ENNReal.ofReal (b ^ 2))⁻¹ * x :=
            fun x => by rw [div_eq_mul_inv, mul_comm]
          have hmeas_i : ∀ i : Fin N, Measurable (fun a : Fin N → Fin (M N) → ℝ =>
              ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ, i) ^ 4)) := fun i =>
            (((measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)).pow_const
              4).ennreal_ofReal
          dsimp only [L]; simp_rw [hdiv]
          rw [lintegral_const_mul' _ _
              (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by positivity)).ne'),
            lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (by omega))),
            lintegral_finsetSum Finset.univ fun i _ => hmeas_i i]
          have h4 : ∀ i : Fin N, ∫⁻ a, ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ, i) ^ 4)
              ∂(P N) ≤ ENNReal.ofReal M4 := fun i => by
            have hs' : α * (N : ℝ) / 2 ≤ ((Finset.univ : Finset (Fin (M N))).card -
                ((Finset.univ : Finset (Fin N)).erase i).card : ℕ) := by
              simp only [Finset.card_univ, Fintype.card_fin, card_erase_of_mem (Finset.mem_univ i)]
              have hle : (M N - N : ℕ) ≤ (M N - (N - 1) : ℕ) := by omega
              exact (by linarith : α * (N : ℝ) / 2 ≤ α * (N : ℝ) / 2 + 2).trans
                (hs.trans (Nat.cast_le.2 hle))
            have hbd := lintegral_ofReal_pow_four_cavityW_le_uniformCost
              (ι := Fin N) (κ := Fin (M N)) (S := Finset.univ) (T := Finset.univ) (i := i)
              hγ (Finset.mem_univ i) hs' (by linarith)
            refine hbd.trans_eq ?_
            congr 1; dsimp only [M4]; field_simp; ring
          calc (ENNReal.ofReal (b ^ 2))⁻¹ * ((N : ℝ≥0∞)⁻¹ *
                  ∑ i : Fin N, ∫⁻ a, ENNReal.ofReal
                    (rowRatio[a](Finset.univ, Finset.univ, i) ^ 4) ∂(P N))
              ≤ (ENNReal.ofReal (b ^ 2))⁻¹ * ((N : ℝ≥0∞)⁻¹ * ∑ _i : Fin N, ENNReal.ofReal M4) := by
                gcongr with i; exact h4 i
            _ = ENNReal.ofReal (M4 / b ^ 2) := by
                rw [sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  ← mul_assoc (N : ℝ≥0∞)⁻¹,
                  ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (by omega)) (ENNReal.natCast_ne_top N),
                  one_mul, mul_comm, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (by positivity)]
        have hG_int : ∫⁻ a, G N a ∂(P N) ≤ ENNReal.ofReal (6 * M4 / b ^ 2) +
            8 * (∫⁻ a, g N a ∂(P N) + ∫⁻ a, h_env N a ∂(P N)) := by
          dsimp only [G]
          have h2L : Measurable (fun a : Fin N → Fin (M N) → ℝ => 2 * L N a) :=
            measurable_const.mul (hLm N)
          have h8g : Measurable (fun a : Fin N → Fin (M N) → ℝ => 8 * g N a) :=
            measurable_const.mul (hgm N)
          rw [lintegral_add_left h2L, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_add_left h8g, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
          calc 2 * ∫⁻ a, L N a ∂(P N) + (4 * ENNReal.ofReal (M4 / b ^ 2) +
                  (8 * ∫⁻ a, g N a ∂(P N) + 8 * ∫⁻ a, h_env N a ∂(P N)))
              ≤ 2 * ENNReal.ofReal (M4 / b ^ 2) + (4 * ENNReal.ofReal (M4 / b ^ 2) +
                  (8 * ∫⁻ a, g N a ∂(P N) + 8 * ∫⁻ a, h_env N a ∂(P N))) := by gcongr
            _ = ENNReal.ofReal (6 * M4 / b ^ 2) +
                  8 * (∫⁻ a, g N a ∂(P N) + ∫⁻ a, h_env N a ∂(P N)) := by
                rw [← add_assoc, ← add_mul, show (2 : ℝ≥0∞) + 4 = ENNReal.ofReal 6 by norm_num,
                  ← ENNReal.ofReal_mul (by norm_num), mul_div_assoc', mul_add]
        have hprod_ae : ∀ᵐ p ∂((P N).prod (P N)),
            transportCost (fun x y : ℝ => edist x y ^ 2) (ν N p.1) (ν' N) ≤ G N p.1 ∧
            transportCost (fun x y : ℝ => edist x y ^ 2) (ν N p.2) (ν' N) ≤ G N p.2 :=
          (Measure.quasiMeasurePreserving_fst.ae hG_ge).and
            (Measure.quasiMeasurePreserving_snd.ae hG_ge)
        calc ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2) (ν N p.1) (ν N p.2)
                ∂((P N).prod (P N))
            ≤ ∫⁻ p, (2 * G N p.1 + 2 * G N p.2) ∂((P N).prod (P N)) :=
              lintegral_mono_ae (hprod_ae.mono fun p ⟨h1, h2⟩ => by
                rw [← mul_add]
                refine (transportCost_edist_sq_le_two_mul_add (ν N p.1) (ν' N) (ν N p.2)).trans ?_
                rw [hsymm_ν p.2]
                exact mul_le_mul_right (add_le_add h1 h2) 2)
          _ = ∫⁻ p, 2 * G N p.1 ∂((P N).prod (P N)) + ∫⁻ p, 2 * G N p.2 ∂((P N).prod (P N)) :=
              lintegral_add_left (measurable_const.mul ((hGm N).comp measurable_fst)) _
          _ = 2 * ∫⁻ p, G N p.1 ∂((P N).prod (P N)) + 2 * ∫⁻ p, G N p.2 ∂((P N).prod (P N)) := by
              congr 1
              · exact lintegral_const_mul' 2
                  (fun p : (Fin N → Fin (M N) → ℝ) × (Fin N → Fin (M N) → ℝ) => G N p.1)
                  ENNReal.ofNat_ne_top
              · exact lintegral_const_mul' 2
                  (fun p : (Fin N → Fin (M N) → ℝ) × (Fin N → Fin (M N) → ℝ) => G N p.2)
                  ENNReal.ofNat_ne_top
          _ = 4 * ∫⁻ a, G N a ∂(P N) := by
              have h1 : ∫⁻ p, G N p.1 ∂((P N).prod (P N)) = ∫⁻ a, G N a ∂(P N) := by
                rw [lintegral_prod (fun p => G N p.1) ((hGm N).comp measurable_fst).aemeasurable]
                simp [lintegral_const]
              have h2 : ∫⁻ p, G N p.2 ∂((P N).prod (P N)) = ∫⁻ a, G N a ∂(P N) := by
                rw [lintegral_prod (fun p => G N p.2) ((hGm N).comp measurable_snd).aemeasurable]
                simp [lintegral_const]
              rw [h1, h2, ← add_mul]; norm_num
          _ ≤ 4 * (ENNReal.ofReal (6 * M4 / b ^ 2) +
                8 * (∫⁻ a, g N a ∂(P N) + ∫⁻ a, h_env N a ∂(P N))) := mul_le_mul_right hG_int 4
          _ = ENNReal.ofReal (24 * M4 / b ^ 2) +
                32 * (∫⁻ a, g N a ∂(P N) + ∫⁻ a, h_env N a ∂(P N)) := by
              rw [mul_add]
              congr 1
              · rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
                congr 1; ring
              · rw [← mul_assoc]; congr 1; norm_num
      have h1 := limsup_le_limsup htri2 (by isBoundedDefault) (by isBoundedDefault)
      have h2 := limsup_add_le_ennreal (fun _ => ENNReal.ofReal (24 * M4 / b ^ 2))
        (fun N => 32 * (∫⁻ a, g N a ∂(P N) + ∫⁻ a, h_env N a ∂(P N)))
      have h3 : limsup (fun N => 32 * (∫⁻ a, g N a ∂(P N) + ∫⁻ a, h_env N a ∂(P N))) atTop ≤
          32 * limsup (fun N => ∫⁻ a, h_env N a ∂(P N)) atTop := by
        have hmul := limsup_const_mul_le (c := 32) ENNReal.ofNat_ne_top
          (fun N => ∫⁻ a, g N a ∂(P N) + ∫⁻ a, h_env N a ∂(P N))
        have hadd := limsup_add_le_ennreal (fun N => ∫⁻ a, g N a ∂(P N))
          (fun N => ∫⁻ a, h_env N a ∂(P N))
        rw [hglim.limsup_eq, zero_add] at hadd
        exact hmul.trans (mul_le_mul_right hadd 32)
      have h4 : limsup (fun N => ∫⁻ a, h_env N a ∂(P N)) atTop ≤
          ENNReal.ofReal Cν *
            limsup (fun N => ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2) (μ N p.1) (μ N p.2)
              ∂((P N).prod (P N))) atTop := by
        simp_rw [h_env_int]
        exact limsup_const_mul_le ENNReal.ofReal_ne_top _
      refine (h1.trans h2).trans ?_
      rw [limsup_const, add_comm]
      refine add_le_add ?_ le_rfl
      refine (h3.trans (mul_le_mul_right h4 32)).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_ofNat 32, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rcases eq_or_ne M4 0 with hM4_0 | hM4_ne
    · have h := hpart2_b 1 zero_lt_one
      simp only [hM4_0, mul_zero, zero_div, ENNReal.ofReal_zero, add_zero] at h
      exact h.trans le_self_add
    · have hM4_pos : 0 < M4 := lt_of_le_of_ne hM4_nn (Ne.symm hM4_ne)
      have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
      obtain ⟨b, hb_gt⟩ := exists_nat_gt (Real.sqrt (24 * M4 / (ε : ℝ)))
      have hb_pos : (0 : ℝ) < (b + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos b)
      have hle : 24 * M4 / ((b + 1 : ℕ) : ℝ) ^ 2 ≤ (ε : ℝ) := by
        have hlt : Real.sqrt (24 * M4 / (ε : ℝ)) < (b + 1 : ℕ) :=
          hb_gt.trans (by exact_mod_cast Nat.lt_succ_self b)
        have hsq : 24 * M4 / (ε : ℝ) < ((b + 1 : ℕ) : ℝ) ^ 2 := by
          have := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
          rwa [Real.sq_sqrt (by positivity)] at this
        exact ((div_le_iff₀ (by positivity)).2 ((div_lt_iff₀ hε_pos).1 hsq |>.le.trans_eq
          (mul_comm _ _)))
      refine (hpart2_b (b + 1 : ℕ) hb_pos).trans (add_le_add le_rfl ?_)
      calc ENNReal.ofReal (24 * M4 / ((b + 1 : ℕ) : ℝ) ^ 2)
          ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hle
        _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  exact ⟨hpart1, hpart2⟩

/-- **Talagrand, Theorem 7.5.1 (7.62): concentration of the empirical measures `μ_N` and `ν_N`.**
For every `α > 0`, there exists `β₀ > 0` such that for every `β ∈ (0, β₀]`, with
`M(N) = ⌊N(1 + α)⌋` and weight scale `γ(N) = β N`, the expected quadratic transport distances
`∫⁻ a, Δ(μ_N a, μ'_N) ∂P_N` and `∫⁻ a, Δ(ν_N a, ν'_N) ∂P_N` both converge to `0` as `N → ∞`.
(We also record the independent-copy limits `∫⁻ p, Δ(μ_N p.1, μ_N p.2) ∂(P_N × P_N) → 0` and
`∫⁻ p, Δ(ν_N p.1, ν_N p.2) ∂(P_N × P_N) → 0`.) -/
theorem tendsto_lintegral_transportCost_empirical_u_and_w {α : ℝ} (hα : 0 < α) :
    ∃ β₀ > 0, ∀ β ∈ Set.Ioc 0 β₀,
      let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
      let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
      let Qu (N : ℕ) := Measure.pi fun _ : Fin N => weightLaw[β * N]
      let Qw (N : ℕ) := Measure.pi fun _ : Fin (M N) => weightLaw[β * N]
      let μ (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
        empiricalMeasure (fun j : Fin (M N) => colRatio[a](Finset.univ, Finset.univ, j))
      let μ' (N : ℕ) : Measure ℝ :=
        ((P N).prod (Qu N)).map (fun p =>
          (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)
      let ν (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
        empiricalMeasure (fun i : Fin N => rowRatio[a](Finset.univ, Finset.univ, i))
      let ν' (N : ℕ) : Measure ℝ :=
        ((P N).prod (Qw N)).map (fun p =>
          (∑ j : Fin (M N), p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹)
      Tendsto (fun N => ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2) (μ N a) (μ' N) ∂(P N))
          atTop (𝓝 0) ∧
      Tendsto (fun N => ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2) (ν N a) (ν' N) ∂(P N))
          atTop (𝓝 0) := by
  let L₁ : ℝ := 512 * (2 * (2 * exp 1) ^ 4 * (1 + α) / (α / 2) ^ 4 +
    80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 / (α / 2) ^ 6)
  have hL₁_pos : 0 < L₁ := by dsimp only [L₁]; positivity
  let β₀ : ℝ := min (min (α / 80) 1) (1 / (2 * L₁))
  have hβ₀_pos : 0 < β₀ := lt_min (lt_min (by positivity) zero_lt_one) (by positivity)
  refine ⟨β₀, hβ₀_pos, fun β ⟨hβ0, hβ_le⟩ => ?_⟩
  intro M P Qu Qw μ μ' ν ν'
  have hβ80 : β ≤ α / 80 := hβ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hβ1 : β ≤ 1 := hβ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hβ2 : β ≤ 2 := hβ1.trans (by norm_num)
  have hβL : β ≤ 1 / (2 * L₁) := hβ_le.trans (min_le_right _ _)
  obtain ⟨h759_1, h759_2⟩ := limsup_lintegral_transportCost_empirical_u_le hα hβ0 hβ80 hβ2
  obtain ⟨h7510_1, h7510_2⟩ := limsup_lintegral_transportCost_empirical_w_le hα hβ0 hβ80
  let Cν : ℝ :=
    2 * (2 * exp 1) ^ 4 * (1 + α) * β ^ 3 / (α / 2) ^ 4 +
    80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 4 / (α / 2) ^ 6
  let X := limsup (fun N => ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2)
    (μ N p.1) (μ N p.2) ∂((P N).prod (P N))) atTop
  let Y := limsup (fun N => ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2)
    (ν N p.1) (ν N p.2) ∂((P N).prod (P N))) atTop
  -- Finiteness of X: μ N is supported on [0, 1] a.s., so Δ(μ N p.1, μ N p.2) ≤ 1 a.e.
  have hX_le_one : X ≤ 1 := by
    have hev : ∀ᶠ N in atTop, ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2)
        (μ N p.1) (μ N p.2) ∂((P N).prod (P N)) ≤ 1 := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hγ0 : 0 ≤ β * (N : ℝ) := by positivity
      have : IsProbabilityMeasure weightLaw[β * (N : ℝ)] := isProbabilityMeasure_map_exp_neg_mul _
      have hae : ∀ᵐ a ∂(P N), ∀ x y, 0 ≤ a x y :=
        ae_forall_forall_pi_pi (ι := Fin N) (κ := Fin (M N))
          ((ae_map_exp_neg_mul_mem_Icc hγ0).mono fun _ ht => (exp_pos _).le.trans ht.1)
      have hprod : ∀ᵐ p ∂((P N).prod (P N)), (∀ x y, 0 ≤ p.1 x y) ∧ (∀ x y, 0 ≤ p.2 x y) :=
        (Measure.quasiMeasurePreserving_fst.ae hae).and (Measure.quasiMeasurePreserving_snd.ae hae)
      have hpt : ∀ᵐ p ∂((P N).prod (P N)),
          transportCost (fun x y : ℝ => edist x y ^ 2) (μ N p.1) (μ N p.2) ≤ 1 := by
        filter_upwards [hprod] with p ⟨h1, h2⟩
        rw [transportCost_empiricalMeasure_eq_iInf_perm (measurable_edist.pow_const 2)]
        refine (iInf_le _ (Equiv.refl _)).trans ?_
        rcases eq_or_ne (M N) 0 with hM0 | hM0
        · simp [hM0]
        · calc (Fintype.card (Fin (M N)) : ℝ≥0∞)⁻¹ *
                ∑ j : Fin (M N), edist (colRatio[p.1](Finset.univ, Finset.univ, j))
                  (colRatio[p.2](Finset.univ, Finset.univ, j)) ^ 2
              ≤ (M N : ℝ≥0∞)⁻¹ * ∑ _j : Fin (M N), (1 : ℝ≥0∞) := by
                rw [Fintype.card_fin]
                gcongr with j
                have h10 : colRatio[p.1](Finset.univ, Finset.univ, j) ∈ Set.Icc (0 : ℝ) 1 :=
                  ⟨embeddingSum_erase_div_nonneg fun x _ y _ => h1 x y,
                   embeddingSum_erase_div_le_one fun x _ y _ => h1 x y⟩
                have h20 : colRatio[p.2](Finset.univ, Finset.univ, j) ∈ Set.Icc (0 : ℝ) 1 :=
                  ⟨embeddingSum_erase_div_nonneg fun x _ y _ => h2 x y,
                   embeddingSum_erase_div_le_one fun x _ y _ => h2 x y⟩
                rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _)]
                refine ENNReal.ofReal_le_one.2 ((sq_le_one_iff_abs_le_one _).2 ?_)
                rw [abs_abs]
                exact abs_sub_le_iff.2 ⟨by linarith [h10.2, h20.1], by linarith [h10.1, h20.2]⟩
            _ = 1 := by
                rw [sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
                  ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hM0) (ENNReal.natCast_ne_top _)]
      calc ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2) (μ N p.1) (μ N p.2)
              ∂((P N).prod (P N))
          ≤ ∫⁻ _p, (1 : ℝ≥0∞) ∂((P N).prod (P N)) := lintegral_mono_ae hpt
        _ = 1 := by simp
    exact limsup_le_of_le (by isBoundedDefault) hev
  have hX_ne_top : X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hX_le_one
  -- Contraction: X ≤ (16 / β²) * Y ≤ (16 / β²) * (32 * Cν) * X, and (16 / β²) * (32 * Cν) ≤ 1/2 < 1
  have hcontr : ENNReal.ofReal (16 / β ^ 2) * ENNReal.ofReal (32 * Cν) < 1 := by
    have hCν_nn : 0 ≤ Cν := by dsimp only [Cν]; positivity
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_lt_one.2 ?_
    have hprod_le : (16 / β ^ 2) * (32 * Cν) ≤ L₁ * β := by
      have hβ4 : β ^ 4 ≤ β ^ 3 := by
        rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hβ1
      have h1 : (16 / β ^ 2) * (32 * Cν) =
          512 * (2 * (2 * exp 1) ^ 4 * (1 + α) * β / (α / 2) ^ 4 +
            80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 2 / (α / 2) ^ 6) := by
        dsimp only [Cν]; field_simp; ring
      have hβ2_le : β ^ 2 ≤ β := by nlinarith
      rw [h1]
      dsimp only [L₁]
      have hterm : 80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 2 / (α / 2) ^ 6 ≤
          80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β / (α / 2) ^ 6 := by gcongr
      calc 512 * (2 * (2 * exp 1) ^ 4 * (1 + α) * β / (α / 2) ^ 4 +
              80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 2 / (α / 2) ^ 6)
          ≤ 512 * (2 * (2 * exp 1) ^ 4 * (1 + α) * β / (α / 2) ^ 4 +
              80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β / (α / 2) ^ 6) := by gcongr
        _ = 512 * (2 * (2 * exp 1) ^ 4 * (1 + α) / (α / 2) ^ 4 +
              80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 / (α / 2) ^ 6) * β := by ring
    have hhalf : L₁ * β ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hβL hL₁_pos.le
      refine this.trans_eq ?_
      field_simp
    linarith
  have hX_self : X ≤ (ENNReal.ofReal (16 / β ^ 2) * ENNReal.ofReal (32 * Cν)) * X := by
    calc X ≤ ENNReal.ofReal (16 / β ^ 2) * Y := h759_2
      _ ≤ ENNReal.ofReal (16 / β ^ 2) * (ENNReal.ofReal (32 * Cν) * X) :=
          mul_le_mul_right h7510_2 _
      _ = (ENNReal.ofReal (16 / β ^ 2) * ENNReal.ofReal (32 * Cν)) * X := (mul_assoc _ _ _).symm
  have hX0 : X = 0 := eq_zero_of_le_mul_self hX_ne_top hcontr hX_self
  have hY_le : Y ≤ ENNReal.ofReal (32 * Cν) * X := h7510_2
  have hY0 : Y = 0 := le_antisymm (hY_le.trans (by rw [hX0, mul_zero])) zero_le
  have hμ_le : limsup (fun N => ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2)
      (μ N a) (μ' N) ∂(P N)) atTop ≤ ENNReal.ofReal (4 / β ^ 2) * Y := h759_1
  have hμ_lim : limsup (fun N => ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2)
      (μ N a) (μ' N) ∂(P N)) atTop = 0 :=
    le_antisymm (hμ_le.trans (by rw [hY0, mul_zero])) zero_le
  have hν_le : limsup (fun N => ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2)
      (ν N a) (ν' N) ∂(P N)) atTop ≤ ENNReal.ofReal (8 * Cν) * X := h7510_1
  have hν_lim : limsup (fun N => ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2)
      (ν N a) (ν' N) ∂(P N)) atTop = 0 :=
    le_antisymm (hν_le.trans (by rw [hX0, mul_zero])) zero_le
  exact ⟨ENNReal.tendsto_nhds_zero.2 fun ε hε =>
      (eventually_lt_of_limsup_lt (hμ_lim.symm ▸ hε)).mono fun _ h => h.le,
    ENNReal.tendsto_nhds_zero.2 fun ε hε =>
      (eventually_lt_of_limsup_lt (hν_lim.symm ▸ hε)).mono fun _ h => h.le⟩

end Theorem751

end SpinGlasses
