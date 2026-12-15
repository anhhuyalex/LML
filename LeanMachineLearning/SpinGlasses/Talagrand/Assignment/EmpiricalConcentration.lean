/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostConcentration
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.EmpiricalMeasures
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.RowRatioDecoupling
import LeanMachineLearning.ForMathlib.Topology.Instances.ENNReal.Lemmas
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedMoments
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CoordinateAverageBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CovarianceDecoupling
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ExchangeableAverage
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostUniformContinuousOn
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionRemovedTerm
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.Decoupling
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.UniformCostWeights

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
2. **Lemma 7.5.4 and Corollary 7.5.5 for Lipschitz functions, with a rate:**
   `abs_integral_mul_sub_bar_u_le_uniformCost` and `integral_sq_empirical_sub_bar_u_le_uniformCost`
   for the column ratios, `abs_integral_mul_sub_bar_w_le_uniformCost` and
   `integral_sq_empirical_sub_bar_w_le_uniformCost` for the row ratios truncated at `b`. The second
   statement of each pair follows from the first one and an exact identity for exchangeable indices,
   `integral_sq_average_colRatio_sub_eq` and `integral_sq_average_rowRatio_sub_eq`.
3. **Corollary 7.5.6:** `tendsto_lintegral_transportCost_empirical_u_bar` and
   `tendsto_lintegral_transportCost_empirical_w_bar_trunc`, obtained from the Lipschitz bounds via
   the generic tent-function partition bound
   `tendsto_lintegral_transportCost_edist_sq_of_tendsto_integral_sq`.
4. **Lemma 7.5.4 and Corollary 7.5.5 for every continuous function, as in the book:**
   `eventually_abs_integral_mul_sub_bar_u_le` (7.66) and
   `tendsto_integral_sq_integral_empirical_u_sub_bar_u` (7.68), with the truncated row versions
   `eventually_abs_integral_mul_sub_bar_w_trunc_le` and
   `tendsto_integral_sq_integral_empirical_w_sub_bar_w_trunc`. They are deduced from
   Corollary 7.5.6, so they are not used in its proof.
5. **Propositions 7.5.9 and 7.5.10:** via the merged permutation coupling
   `lintegral_transportCost_edist_sq_map_le_of_perm_invariant`, Lemma 7.5.3, Lemma 7.5.11, and
   the truncation estimate `transportCost_edist_sq_map_min_le` (7.80).
6. **Theorem 7.5.1:** `tendsto_lintegral_transportCost_empirical_u_and_w`, combining
   Propositions 7.5.9 and 7.5.10 with `eq_zero_of_le_mul_self` when `16 L β / α⁶ < 1`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.5.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Filter Topology
open scoped EmbeddingSum SpinGlasses.Assignment ENNReal

namespace SpinGlasses

/-! ### Section 1: Fourth moment of the row ratio `w` (used in (7.80)) -/

/-- If `μ` is carried by `A`, `ν` by `B`, and the cost is at most `C` on `A × B`, then the transport
cost of `μ` and `ν` is at most `C`. -/
private theorem transportCost_le_of_ae_mem {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {c : α → β → ℝ≥0∞} {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {A : Set α} {B : Set β} (hA : ∀ᵐ x ∂μ, x ∈ A) (hB : ∀ᵐ y ∂ν, y ∈ B)
    {C : ℝ≥0∞} (hC : ∀ x ∈ A, ∀ y ∈ B, c x y ≤ C) : transportCost c μ ν ≤ C := by
  refine (transportCost_le (Measure.fst_prod (μ := μ) (ν := ν)) (by simp)).trans ?_
  calc ∫⁻ p, c p.1 p.2 ∂μ.prod ν ≤ ∫⁻ _, C ∂μ.prod ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hA,
          Measure.quasiMeasurePreserving_snd.ae hB] with p h1 h2 using hC _ h1 _ h2
    _ = C := by simp

/-- An empirical measure is carried by every measurable set that contains all its points. -/
private theorem ae_empiricalMeasure_mem {ι α : Type*} [Fintype ι]
    [MeasurableSpace α] {x : ι → α} {s : Set α} (hs : MeasurableSet s) (h : ∀ i, x i ∈ s) :
    ∀ᵐ y ∂empiricalMeasure x, y ∈ s := by
  change empiricalMeasure x sᶜ = 0
  rw [empiricalMeasure_apply _ hs.compl]
  simp [h]

/-- Almost every weight matrix has all its entries at least `exp (-γ)`. -/
private lemma ae_forall_forall_exp_neg_le_weightMatrixLaw {ι κ : Type*} [Fintype ι] [Fintype κ]
    {γ : ℝ} (hγ : 0 ≤ γ) : ∀ᵐ a ∂weightMatrixLaw[ι, κ, γ], ∀ x y, exp (-γ) ≤ a x y :=
  ae_forall_forall_pi_pi ((ae_map_exp_neg_mul_mem_Icc hγ).mono fun _ ht => ht.1)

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
    (measurable_rowRatio S T i).pow_const 4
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
  have hST : S.card ≤ T.card := by
    have hS := card_pos.2 ⟨i, hi⟩
    have hgap : 0 < T.card - (S.erase i).card := by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero] at hs
      linarith
    rw [card_erase_of_mem hi] at hgap
    omega
  have hae := ae_forall_forall_exp_neg_le_weightMatrixLaw (ι := ι) (κ := κ) hγ0.le
  have hm : Measurable (fun a : ι → κ → ℝ => rowRatio[a](S, T, i) ^ 4) :=
    (measurable_rowRatio S T i).pow_const 4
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
  have h01 : ∀ᵐ t ∂weightLaw[γ], t ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_exp_neg_mul hγ0.le).mono fun _ ht => Set.Ioc_subset_Icc_self ht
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
  have h01 : ∀ᵐ t ∂weightLaw[γ], t ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_exp_neg_mul hγ0.le).mono fun _ ht => Set.Ioc_subset_Icc_self ht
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

/-- If `f` is `K`-Lipschitz with values in `[0, 1]` and `X, Y` are measurable on a probability space
`(Ω, Q)`, then `(∫ f (X ω) ∂Q - ∫ f (Y ω) ∂Q)² ≤ K² * ∫ (X ω - Y ω)² ∂Q` whenever `(X - Y)²` is
integrable. -/
private lemma sq_integral_comp_sub_le_of_lipschitz {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    {f : ℝ → ℝ} {K : NNReal} (hfK : LipschitzWith K f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {X Y : Ω → ℝ} (hXm : Measurable X) (hYm : Measurable Y)
    (hint : Integrable (fun ω => (X ω - Y ω) ^ 2) Q) :
    (∫ ω, f (X ω) ∂Q - ∫ ω, f (Y ω) ∂Q) ^ 2 ≤ (K : ℝ) ^ 2 * ∫ ω, (X ω - Y ω) ^ 2 ∂Q := by
  have h1 : Integrable (fun ω => f (X ω)) Q :=
    Integrable.of_bound (hfK.continuous.measurable.comp hXm).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf01 _).1]; exact (hf01 _).2)
  have h2 : Integrable (fun ω => f (Y ω)) Q :=
    Integrable.of_bound (hfK.continuous.measurable.comp hYm).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf01 _).1]; exact (hf01 _).2)
  have hsq_int : Integrable (fun ω => (f (X ω) - f (Y ω)) ^ 2) Q :=
    Integrable.of_bound ((h1.sub h2).aestronglyMeasurable.pow 2) 1
      (Eventually.of_forall fun ω => by
        have hx := hf01 (X ω)
        have hy := hf01 (Y ω)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (sq_le_one_iff_abs_le_one _).2 (abs_sub_le_iff.2
          ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩))
  calc (∫ ω, f (X ω) ∂Q - ∫ ω, f (Y ω) ∂Q) ^ 2
      = (∫ ω, (f (X ω) - f (Y ω)) ∂Q) ^ 2 := by rw [integral_sub h1 h2]
    _ ≤ ∫ ω, (f (X ω) - f (Y ω)) ^ 2 ∂Q :=
        (Even.convexOn_pow (by decide)).map_integral_le (continuous_pow 2).continuousOn
          isClosed_univ (Eventually.of_forall fun _ => Set.mem_univ _) (h1.sub h2) hsq_int
    _ ≤ ∫ ω, ((K : ℝ) ^ 2 * (X ω - Y ω) ^ 2) ∂Q :=
        integral_mono hsq_int (hint.const_mul _) fun ω => by
          have hLip : |f (X ω) - f (Y ω)| ≤ K * |X ω - Y ω| := by
            simpa [Real.dist_eq] using hfK.dist_le_mul (X ω) (Y ω)
          rw [← sq_abs (f _ - f _), ← sq_abs (X ω - Y ω), ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) hLip 2
    _ = (K : ℝ) ^ 2 * ∫ ω, (X ω - Y ω) ^ 2 ∂Q := integral_const_mul _ _

/-- **Two averages of a Lipschitz function, mean square.** Let `B ω` and `B₀ ω` be the averages of
`f (F (v ω) c)` and `f (F (v₀ ω) c)` over an independent `c`. If `f` is `K`-Lipschitz with values in
`[0, 1]`, then `E (B - B₀)² ≤ K² E ∫ (F (v ω) c - F (v₀ ω) c)² dQ(c)`. -/
private theorem integral_sq_average_sub_average_le {Ω Λ V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Λ] [MeasurableSpace V] {P : Measure Ω} {Q : Measure Λ}
    [IsProbabilityMeasure Q] {F : V → Λ → ℝ} (hF : Measurable (Function.uncurry F)) (v v₀ : Ω → V)
    {f : ℝ → ℝ} {K : NNReal} (hfK : LipschitzWith K f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hae : ∀ᵐ ω ∂P, Integrable (fun c => (F (v ω) c - F (v₀ ω) c) ^ 2) Q)
    (hint : Integrable (fun ω => ∫ c, (F (v ω) c - F (v₀ ω) c) ^ 2 ∂Q) P) {δ : ℝ}
    (hδ : ∫ ω, ∫ c, (F (v ω) c - F (v₀ ω) c) ^ 2 ∂Q ∂P ≤ δ) :
    ∫ ω, (∫ c, f (F (v ω) c) ∂Q - ∫ c, f (F (v₀ ω) c) ∂Q) ^ 2 ∂P ≤ (K : ℝ) ^ 2 * δ := by
  have hFv : ∀ u, Measurable (F u) := fun u => hF.comp (measurable_const.prodMk measurable_id)
  calc ∫ ω, (∫ c, f (F (v ω) c) ∂Q - ∫ c, f (F (v₀ ω) c) ∂Q) ^ 2 ∂P
      ≤ ∫ ω, (K : ℝ) ^ 2 * ∫ c, (F (v ω) c - F (v₀ ω) c) ^ 2 ∂Q ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (hint.const_mul _)
          (hae.mono fun ω h => sq_integral_comp_sub_le_of_lipschitz hfK hf01 (hFv _) (hFv _) h)
    _ ≤ (K : ℝ) ^ 2 * δ := by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hδ (sq_nonneg _)

/-- **Lemma 7.5.4, common step for columns and rows.** The variables `U₁`, `U₂` are close in mean
square to `F (v₀ ω) (X₁ ω)` and `F (v₀ ω) (X₂ ω)`. The average `B ω` of `f (F (v ω) c)` over an
independent `c` is close to the average `B₀ ω` for `v₀`. If the centred variables
`f (F (v₀ ω) (X₁ ω)) - B₀ ω` and `f (F (v₀ ω) (X₂ ω)) - B₀ ω` have covariance zero, then
`|E (f U₁ - B) (f U₂ - B)| ≤ 4 K √δ`. -/
private theorem abs_integral_mul_sub_average_le {Ω Λ V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Λ] [MeasurableSpace V] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure Λ} [IsProbabilityMeasure Q] {F : V → Λ → ℝ} (hF : Measurable (Function.uncurry F))
    {v v₀ : Ω → V} (hv : Measurable v) (hv₀ : Measurable v₀) {X₁ X₂ : Ω → Λ} (hX₁ : Measurable X₁)
    (hX₂ : Measurable X₂) {U₁ U₂ : Ω → ℝ} (hU₁ : Measurable U₁) (hU₂ : Measurable U₂)
    {f : ℝ → ℝ} {K : NNReal} (hfK : LipschitzWith K f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hzero : ∫ ω, (f (F (v₀ ω) (X₁ ω)) - ∫ c, f (F (v₀ ω) c) ∂Q) *
      (f (F (v₀ ω) (X₂ ω)) - ∫ c, f (F (v₀ ω) c) ∂Q) ∂P = 0) {δ : ℝ}
    (hint₁ : Integrable (fun ω => (U₁ ω - F (v₀ ω) (X₁ ω)) ^ 2) P)
    (hint₂ : Integrable (fun ω => (U₂ ω - F (v₀ ω) (X₂ ω)) ^ 2) P)
    (h₁ : ∫ ω, (U₁ ω - F (v₀ ω) (X₁ ω)) ^ 2 ∂P ≤ δ) (h₂ : ∫ ω, (U₂ ω - F (v₀ ω) (X₂ ω)) ^ 2 ∂P ≤ δ)
    (hB : ∫ ω, (∫ c, f (F (v ω) c) ∂Q - ∫ c, f (F (v₀ ω) c) ∂Q) ^ 2 ∂P ≤ (K : ℝ) ^ 2 * δ) :
    |∫ ω, (f (U₁ ω) - ∫ c, f (F (v ω) c) ∂Q) * (f (U₂ ω) - ∫ c, f (F (v ω) c) ∂Q) ∂P| ≤
      (2 * K + 2 * K) * Real.sqrt δ := by
  have hfm : Measurable f := hfK.continuous.measurable
  have havg : ∀ {u : Ω → V}, Measurable u →
      Measurable fun ω => ∫ c, f (F (u ω) c) ∂Q := fun hu =>
    (hfm.comp (hF.comp ((hu.comp measurable_fst).prodMk
      measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
  have hFX : ∀ {X : Ω → Λ}, Measurable X → Measurable fun ω => F (v₀ ω) (X ω) := fun hX =>
    hF.comp (hv₀.prodMk hX)
  have hB01 : ∀ (u : Ω → V) ω, ∫ c, f (F (u ω) c) ∂Q ∈ Set.Icc (0 : ℝ) 1 := fun u ω =>
    integral_mem_Icc_of_ae_mem_Icc
      (hfm.comp (hF.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun _ => hf01 _)
  have hdiff : ∀ {x y : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → |x - y| ≤ 1 :=
    fun hx hy => abs_sub_le_iff.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
  -- the `L¹` norm of a variable is at most the square root of its second moment
  have hL1 : ∀ {G : Ω → ℝ} {ε : ℝ}, Measurable G → Integrable (fun ω => G ω ^ 2) P →
      ∫ ω, G ω ^ 2 ∂P ≤ ε → Integrable G P ∧ ∫ ω, |G ω| ∂P ≤ Real.sqrt ε := fun hG hG2 hle => by
    have h2 := (memLp_two_iff_integrable_sq hG.aestronglyMeasurable).2 hG2
    exact ⟨h2.integrable one_le_two,
      Real.le_sqrt_of_sq_le ((sq_integral_abs_le_integral_sq h2).trans hle)⟩
  obtain ⟨hBi, hBle⟩ := hL1 ((havg hv).sub (havg hv₀)) (Integrable.of_bound
    (((havg hv).sub (havg hv₀)).pow_const 2).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]
      exact hdiff (hB01 v ω) (hB01 v₀ ω))) hB
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg K)] at hBle
  -- each centred variable is close to its approximation in `L¹`
  have hclose : ∀ {U : Ω → ℝ} {X : Ω → Λ}, Measurable U → Measurable X →
      Integrable (fun ω => (U ω - F (v₀ ω) (X ω)) ^ 2) P →
      ∫ ω, (U ω - F (v₀ ω) (X ω)) ^ 2 ∂P ≤ δ →
      Integrable (fun ω => f (U ω) - ∫ c, f (F (v ω) c) ∂Q -
        (f (F (v₀ ω) (X ω)) - ∫ c, f (F (v₀ ω) c) ∂Q)) P ∧
      ∫ ω, |f (U ω) - ∫ c, f (F (v ω) c) ∂Q -
        (f (F (v₀ ω) (X ω)) - ∫ c, f (F (v₀ ω) c) ∂Q)| ∂P ≤ 2 * K * Real.sqrt δ :=
    fun {U X} hU hX hint hle => by
    obtain ⟨hUi, hUle⟩ := hL1 (hU.sub (hFX hX)) hint hle
    have hdom := (hUi.abs.const_mul (K : ℝ)).add hBi.abs
    have hpt : ∀ ω, |f (U ω) - ∫ c, f (F (v ω) c) ∂Q -
        (f (F (v₀ ω) (X ω)) - ∫ c, f (F (v₀ ω) c) ∂Q)| ≤
        K * |U ω - F (v₀ ω) (X ω)| + |∫ c, f (F (v ω) c) ∂Q - ∫ c, f (F (v₀ ω) c) ∂Q| :=
      fun ω => by
        rw [sub_sub_sub_comm]
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        simpa [Real.dist_eq] using hfK.dist_le_mul (U ω) (F (v₀ ω) (X ω))
    have hint' := hdom.mono' (((hfm.comp hU).sub (havg hv)).sub
      ((hfm.comp (hFX hX)).sub (havg hv₀))).aestronglyMeasurable (Eventually.of_forall hpt)
    refine ⟨hint', (integral_mono hint'.abs hdom hpt).trans ?_⟩
    refine (integral_add (hUi.abs.const_mul _) hBi.abs).trans_le ?_
    rw [integral_const_mul]
    nlinarith [mul_le_mul_of_nonneg_left hUle (NNReal.coe_nonneg K)]
  have hprod : ∀ {Y Z : Ω → ℝ}, Measurable Y → Measurable Z → (∀ ω, |Y ω| ≤ 1) →
      (∀ ω, |Z ω| ≤ 1) → Integrable (fun ω => Y ω * Z ω) P := fun hY hZ hY1 hZ1 =>
    Integrable.of_bound (hY.mul hZ).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hY1 ω) (hZ1 ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  obtain ⟨hi₁, hle₁⟩ := hclose hU₁ hX₁ hint₁ h₁
  obtain ⟨hi₂, hle₂⟩ := hclose hU₂ hX₂ hint₂ h₂
  refine (abs_integral_mul_le_of_integral_mul_eq_zero hzero
    (hprod ((hfm.comp hU₁).sub (havg hv)) ((hfm.comp hU₂).sub (havg hv))
      (fun ω => hdiff (hf01 _) (hB01 v ω)) fun ω => hdiff (hf01 _) (hB01 v ω))
    (hprod ((hfm.comp (hFX hX₁)).sub (havg hv₀)) ((hfm.comp (hFX hX₂)).sub (havg hv₀))
      (fun ω => hdiff (hf01 _) (hB01 v₀ ω)) fun ω => hdiff (hf01 _) (hB01 v₀ ω)) hi₁ hi₂
    (fun ω => hdiff (hf01 _) (hB01 v ω)) fun ω => hdiff (hf01 _) (hB01 v₀ ω)).trans ?_
  rw [one_mul, add_mul]
  exact add_le_add hle₁ hle₂

/-- **Mean square of an average of functions of exchangeable ratios.** Let `U j` be functions and
`W` a vector-valued function on a probability space, and let `B ω` be the mean of `f (Y (W ω) c)`
over an independent `c`. If every permutation of the indices in `T` is realized by a
measure-preserving map that permutes the `U j` and fixes `W`, the mean square of
`|T|⁻¹ ∑_{j ∈ T} f(U j) - B` is given by one diagonal and one off-diagonal
term. This is applied to the columns and to the rows. -/
private theorem integral_sq_average_comp_sub_eq {Ω Λ α V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Λ] [MeasurableSpace V] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure Λ} [IsProbabilityMeasure Q] {T : Finset α} {j₁ j₂ : α} (hj₁ : j₁ ∈ T)
    (hj₂ : j₂ ∈ T) (hne : j₁ ≠ j₂) {U : Ω → α → ℝ} {W : Ω → V} {Y : V → Λ → ℝ}
    (hU : ∀ j, Measurable fun ω => U ω j) (hW : Measurable W)
    (hY : Measurable (Function.uncurry Y)) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C)
    (hsymm : ∀ σ : Equiv.Perm α, T.map σ.toEmbedding = T → ∃ Φ : Ω → Ω, MeasurePreserving Φ P P ∧
      ∀ ω, W (Φ ω) = W ω ∧ ∀ j ∈ T, U (Φ ω) j = U ω (σ j)) :
    ∫ ω, ((#T : ℝ)⁻¹ * ∑ j ∈ T, f (U ω j) - ∫ c, f (Y (W ω) c) ∂Q) ^ 2 ∂P =
      (#T : ℝ)⁻¹ * ∫ ω, (f (U ω j₁) - ∫ c, f (Y (W ω) c) ∂Q) ^ 2 ∂P +
        ((#T : ℝ) - 1) / #T * ∫ ω, (f (U ω j₁) - ∫ c, f (Y (W ω) c) ∂Q) *
          (f (U ω j₂) - ∫ c, f (Y (W ω) c) ∂Q) ∂P := by
  have hBm : Measurable fun ω => ∫ c, f (Y (W ω) c) ∂Q :=
    (hf.comp (hY.comp ((hW.comp measurable_fst).prodMk
      measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
  have hBC : ∀ ω, |∫ c, f (Y (W ω) c) ∂Q| ≤ C := fun ω => by
    have h := norm_integral_le_of_norm_le_const (μ := Q) (f := fun c => f (Y (W ω) c)) (C := C)
      (Eventually.of_forall fun _ => hC _)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
  have hbd : ∀ j ω, |f (U ω j) - ∫ c, f (Y (W ω) c) ∂Q| ≤ C + C := fun j ω =>
    (abs_sub _ _).trans (add_le_add (hC _) (hBC ω))
  refine integral_sq_average_sub_eq_of_exchangeable hj₁ hj₂ hne (fun j _ j' _ =>
    Integrable.of_bound (((hf.comp (hU j)).sub hBm).mul
      ((hf.comp (hU j')).sub hBm)).aestronglyMeasurable ((C + C) * (C + C))
      (Eventually.of_forall fun ω => ?_)) fun σ hσ => ?_
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hbd j ω) (hbd j' ω) (abs_nonneg _) ((abs_nonneg _).trans (hbd j ω))
  · obtain ⟨Φ, hΦ, h⟩ := hsymm σ hσ
    exact ⟨Φ, hΦ, fun ω => ⟨by rw [(h ω).1], fun j hj => by rw [(h ω).2 j hj]⟩⟩

/-- If the mean square `A` of an average of `K` values has the form `K⁻¹ D + (1 - K⁻¹) O` with
diagonal term `D ≤ 1` and off-diagonal term `|O| ≤ c`, then `A ≤ K⁻¹ + c`. -/
private lemma le_inv_add_of_average_eq {K A D O c : ℝ} (hK : 1 ≤ K) (hD : D ≤ 1) (hO : |O| ≤ c)
    (h : A = K⁻¹ * D + (K - 1) / K * O) : A ≤ K⁻¹ + c := by
  have hK0 : 0 < K := by linarith
  have hc1 : (K - 1) / K ≤ 1 := (div_le_one hK0).2 (by linarith)
  rw [h]
  exact add_le_add (mul_le_of_le_one_right (inv_nonneg.2 hK0.le) hD)
    ((mul_le_mul_of_nonneg_left ((le_abs_self O).trans hO)
      (div_nonneg (by linarith) hK0.le)).trans
        (mul_le_of_le_one_left ((abs_nonneg O).trans hO) hc1))

/-- For `f` with values in `[0, 1]`, the mean square of the difference between `f U` and an average
of `f` is at most `1`. -/
private lemma integral_sq_sub_integral_le_one {Ω Λ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Λ] (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Λ)
    [IsProbabilityMeasure Q] {f : ℝ → ℝ} (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (U : Ω → ℝ)
    (Y : Ω → Λ → ℝ) : ∫ ω, (f (U ω) - ∫ c, f (Y ω c) ∂Q) ^ 2 ∂P ≤ 1 := by
  have hf1 : ∀ x, ‖f x‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf01 x).1]; exact (hf01 x).2
  have hB : ∀ ω, ∫ c, f (Y ω c) ∂Q ∈ Set.Icc (0 : ℝ) 1 := fun ω =>
    ⟨integral_nonneg fun _ => (hf01 _).1, by
      simpa using (le_abs_self _).trans (norm_integral_le_of_norm_le_const (μ := Q)
        (f := fun c => f (Y ω c)) (Eventually.of_forall fun _ => hf1 _))⟩
  simpa using (le_abs_self _).trans (norm_integral_le_of_norm_le_const (μ := P)
    (f := fun ω => (f (U ω) - ∫ c, f (Y ω c) ∂Q) ^ 2) (C := 1) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one, abs_sub_le_iff]
      exact ⟨by linarith [(hf01 (U ω)).2, (hB ω).1], by linarith [(hf01 (U ω)).1, (hB ω).2]⟩))

/-- **Mean square of the average over the columns.** For a bounded measurable `f` and
`B a = ∫ f dμ̄`, where `μ̄` is the law of `(1 + ∑ k ∈ S, c k * w(k))⁻¹` for fresh weights `c`, the
expectation of `(|T|⁻¹ ∑_{j ∈ T} f(u(j)) - B)²` is the combination of one diagonal and one
off-diagonal term given by the exchangeability of the columns. -/
theorem integral_sq_average_colRatio_sub_eq (γ : ℝ) {S : Finset ι} {T : Finset κ} {j₁ j₂ : κ}
    (hj₁ : j₁ ∈ T) (hj₂ : j₂ ∈ T) (hne : j₁ ≠ j₂) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) :
    let P := weightMatrixLaw[ι, κ, γ]
    let B (a : ι → κ → ℝ) : ℝ := ∫ c, f ((1 + ∑ k ∈ S, c k * rowRatio[a](S, T, k))⁻¹)
      ∂(Measure.pi fun _ : ι => weightLaw[γ])
    ∫ a, ((#T : ℝ)⁻¹ * ∑ j ∈ T, f (colRatio[a](S, T, j)) - B a) ^ 2 ∂P =
      (#T : ℝ)⁻¹ * ∫ a, (f (colRatio[a](S, T, j₁)) - B a) ^ 2 ∂P +
        ((#T : ℝ) - 1) / #T *
          ∫ a, (f (colRatio[a](S, T, j₁)) - B a) * (f (colRatio[a](S, T, j₂)) - B a) ∂P := by
  have hU : ∀ j, Measurable fun a : ι → κ → ℝ => colRatio[a](S, T, j) := measurable_colRatio S T
  have hW : Measurable fun (a : ι → κ → ℝ) k => rowRatio[a](S, T, k) :=
    measurable_pi_iff.2 (measurable_rowRatio S T)
  have hY : Measurable (Function.uncurry fun (w c : ι → ℝ) => (1 + ∑ k ∈ S, c k * w k)⁻¹) :=
    (measurable_const.add (Finset.measurable_sum S fun k _ =>
      ((measurable_pi_apply k).comp measurable_snd).mul
        ((measurable_pi_apply k).comp measurable_fst))).inv
  have hΦ : ∀ σ : Equiv.Perm κ, MeasurePreserving (fun (a : ι → κ → ℝ) i j => a i (σ j))
      weightMatrixLaw[ι, κ, γ] weightMatrixLaw[ι, κ, γ] := fun σ =>
    measurePreserving_pi _ _ fun _ => measurePreserving_pi_comp_injective _ σ.injective
  exact integral_sq_average_comp_sub_eq (P := weightMatrixLaw[ι, κ, γ])
    (Q := Measure.pi fun _ : ι => weightLaw[γ]) hj₁ hj₂ hne hU hW hY hf hC fun σ hσ =>
      ⟨_, hΦ σ, fun a => ⟨funext fun k => by
        rw [embeddingSum_comp_perm_cols, embeddingSum_comp_perm_cols, hσ], fun j _ => by
        rw [embeddingSum_comp_perm_cols, embeddingSum_comp_perm_cols, map_erase, hσ]; rfl⟩⟩

/-- **Mean square of the average over the rows**, the analogue of
`integral_sq_average_colRatio_sub_eq` for the row ratios `w(i)`. Here `B a` is the integral of `f`
for the law of `(∑ j ∈ T, r j * u(j))⁻¹` with fresh weights `r`. -/
theorem integral_sq_average_rowRatio_sub_eq (γ : ℝ) {S : Finset ι} {T : Finset κ} {i₁ i₂ : ι}
    (hi₁ : i₁ ∈ S) (hi₂ : i₂ ∈ S) (hne : i₁ ≠ i₂) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) :
    let P := weightMatrixLaw[ι, κ, γ]
    let B (a : ι → κ → ℝ) : ℝ := ∫ r, f ((∑ j ∈ T, r j * colRatio[a](S, T, j))⁻¹)
      ∂(Measure.pi fun _ : κ => weightLaw[γ])
    ∫ a, ((#S : ℝ)⁻¹ * ∑ i ∈ S, f (rowRatio[a](S, T, i)) - B a) ^ 2 ∂P =
      (#S : ℝ)⁻¹ * ∫ a, (f (rowRatio[a](S, T, i₁)) - B a) ^ 2 ∂P +
        ((#S : ℝ) - 1) / #S *
          ∫ a, (f (rowRatio[a](S, T, i₁)) - B a) * (f (rowRatio[a](S, T, i₂)) - B a) ∂P := by
  have hU : ∀ i, Measurable fun a : ι → κ → ℝ => rowRatio[a](S, T, i) := measurable_rowRatio S T
  have hW : Measurable fun (a : ι → κ → ℝ) j => colRatio[a](S, T, j) :=
    measurable_pi_iff.2 (measurable_colRatio S T)
  have hY : Measurable (Function.uncurry fun (u r : κ → ℝ) => (∑ j ∈ T, r j * u j)⁻¹) :=
    (Finset.measurable_sum T fun j _ => ((measurable_pi_apply j).comp measurable_snd).mul
      ((measurable_pi_apply j).comp measurable_fst)).inv
  have hΦ : ∀ σ : Equiv.Perm ι, MeasurePreserving (fun (a : ι → κ → ℝ) i j => a (σ i) j)
      weightMatrixLaw[ι, κ, γ] weightMatrixLaw[ι, κ, γ] := fun σ =>
    measurePreserving_pi_comp_injective _ σ.injective
  exact integral_sq_average_comp_sub_eq (P := weightMatrixLaw[ι, κ, γ])
    (Q := Measure.pi fun _ : κ => weightLaw[γ]) hi₁ hi₂ hne hU hW hY hf hC fun σ hσ =>
      ⟨_, hΦ σ, fun a => ⟨funext fun j => by
        rw [embeddingSum_comp_perm_rows, embeddingSum_comp_perm_rows, hσ], fun i _ => by
        rw [embeddingSum_comp_perm_rows, embeddingSum_comp_perm_rows, map_erase, hσ]; rfl⟩⟩

omit [DecidableEq ι] [DecidableEq κ] in
/-- Given two random row-ratio vectors `w₁, w₂` on `S`, integrating the squared difference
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
  let F_u (w : ι → ℝ) (c : ι → ℝ) : ℝ := (1 + ∑ k ∈ S, c k * w k)⁻¹
  have h01 : ∀ᵐ t ∂weightLaw[γ], t ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_exp_neg_mul hγ0.le).mono fun _ ht => Set.Ioc_subset_Icc_self ht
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

omit [DecidableEq κ] in
/-- Integrability of `(rowRatio[a](S, T₁, k) - rowRatio[a](S, T₂, k))²` under
`weightMatrixLaw[ι, κ, γ]` whenever `k ∈ S` and `|S| ≤ |T₁|, |T₂|`. -/
private theorem integrable_sq_sub_rowRatio_uniformCost {γ : ℝ} (hγ0 : 0 ≤ γ)
    {S : Finset ι} {T₁ T₂ : Finset κ} {k : ι} (hk : k ∈ S)
    (hST₁ : S.card ≤ T₁.card) (hST₂ : S.card ≤ T₂.card) :
    Integrable (fun a => (rowRatio[a](S, T₁, k) - rowRatio[a](S, T₂, k)) ^ 2)
      weightMatrixLaw[ι, κ, γ] := by
  have hae_pos : ∀ᵐ a ∂weightMatrixLaw[ι, κ, γ], ∀ x y, exp (-γ) ≤ a x y :=
    ae_forall_forall_exp_neg_le_weightMatrixLaw hγ0
  have hbd : ∀ (T' : Finset κ), S.card ≤ T'.card → ∀ a : ι → κ → ℝ,
      (∀ x y, exp (-γ) ≤ a x y) → |rowRatio[a](S, T', k)| ≤ (exp (-γ))⁻¹ := fun T' hST' a ha => by
    have hZ := Finset.embeddingSum_pos (S := S.erase k) (T := T')
      (fun x _ y _ => (exp_pos (-γ)).trans_le (ha x y))
      ((card_le_card (erase_subset k S)).trans hST')
    rw [abs_of_nonneg (div_nonneg hZ.le (Finset.embeddingSum_nonneg fun x _ y _ =>
      ((exp_pos (-γ)).trans_le (ha x y)).le))]
    exact embeddingSum_erase_row_div_le_inv_of_le (exp_pos (-γ)) hk hST'
      (fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le) (fun y _ => ha k y) hZ.ne'
  refine Integrable.of_bound
    (((measurable_rowRatio S T₁ k).sub
      (measurable_rowRatio S T₂ k)).pow_const
      2).aestronglyMeasurable ((2 * (exp (-γ))⁻¹) ^ 2) (hae_pos.mono fun a ha => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((abs_sub _ _).trans (by linarith [hbd T₁ hST₁ a ha, hbd T₂ hST₂ a ha])) 2

/-- **L² approximation of a column ratio `u_{S, T}(j₁)` by its two-column-decoupled version**
`(1 + ∑_{k ∈ S} a(k, j₁) w_{S, T \ {j₁, j₂}}(k))⁻¹` (Step 2 of Lemma 7.5.4 for `u`). -/
private theorem integral_sq_colRatio_sub_decoupled_le_uniformCost {γ s : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} {T : Finset κ} (hS : S.Nonempty) (hβ : γ ≤ 2 * S.card)
    (hs : s + 2 ≤ ((T.card - 2) - (S.card - 1) : ℕ)) (hγs : 24 * γ ≤ s)
    {j₁ j₂ : κ} (hj₁ : j₁ ∈ T) (hj₂ : j₂ ∈ T) (hj : j₁ ≠ j₂) :
    let P := weightMatrixLaw[ι, κ, γ]
    let T₂ := (T.erase j₁).erase j₂
    let Cw := 6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6
    ∫ a, (colRatio[a](S, T, j₁) -
        (1 + ∑ k ∈ S, a k j₁ * rowRatio[a](S, T₂, k))⁻¹) ^ 2 ∂P ≤
      2 * (S.card : ℝ) ^ 2 / γ ^ 2 * (Cw / s) := by
  intro P T₂ Cw
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hs0 : 0 < s := by linarith
  have hT2_card : T₂.card = T.card - 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hj.symm, hj₂⟩), card_erase_of_mem hj₁]; omega
  have hST2 : S.card ≤ T₂.card := by
    have hgap : 0 < (T.card - 2) - (S.card - 1) := by
      by_contra! hn; rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero] at hs; linarith
    rw [hT2_card]; omega
  set Q := Measure.pi fun _ : ι => weightLaw[γ]
  let F_u (w : ι → ℝ) (c : ι → ℝ) : ℝ := (1 + ∑ k ∈ S, c k * w k)⁻¹
  let wTwo (a : ι → κ → ℝ) (k : ι) : ℝ := rowRatio[a](S, T₂, k)
  let U (a : ι → κ → ℝ) : ℝ := colRatio[a](S, T, j₁)
  let U₀ (a : ι → κ → ℝ) : ℝ := F_u (wTwo a) (fun i => a i j₁)
  have hae_pos : ∀ᵐ a ∂P, ∀ x y, exp (-γ) ≤ a x y :=
    ae_forall_forall_exp_neg_le_weightMatrixLaw hγ0.le
  have hbound_w1 : ∀ k ∈ S, ∫ a, (rowRatio[a](S, T.erase j₁, k) - rowRatio[a](S, T₂, k)) ^ 2 ∂P ≤
      Cw / s := fun k hk => by
    have hj₂' : j₂ ∈ T.erase j₁ := mem_erase.2 ⟨hj.symm, hj₂⟩
    have hs' : s + 2 ≤ (((T.erase j₁).erase j₂).card - (S.erase k).card : ℕ) := by
      rwa [hT2_card, card_erase_of_mem hk]
    exact integral_sq_sub_cavityW_erase_le_uniformCost hγ hk hj₂' hs' hγs
  have hmp₁ := measurePreserving_pi_pi_update_column (ι := ι) (κ := κ) weightLaw[γ] j₁
  let U₁ : (ι → κ → ℝ) × (ι → ℝ) → (ι → κ → ℝ) := fun z i => Function.update (z.1 i) j₁ (z.2 i)
  have hUm : Measurable (fun a => (U a - U₀ a) ^ 2) := by
    have hm1 : Measurable U :=
      measurable_colRatio S T j₁
    have hm2 : Measurable U₀ := by
      refine (measurable_const.add (Finset.measurable_sum S fun k _ => ?_)).inv
      have hkj : Measurable (fun a : ι → κ → ℝ => a k j₁) :=
        (measurable_pi_apply j₁).comp (measurable_pi_apply k)
      exact hkj.mul (measurable_rowRatio S T₂ k)
    exact (hm1.sub hm2).pow_const 2
  have hUint : Integrable (fun a => (U a - U₀ a) ^ 2) P :=
    Integrable.of_bound hUm.aestronglyMeasurable 1 (hae_pos.mono fun a ha => by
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
  have hcomp : ∫ a, (U a - U₀ a) ^ 2 ∂P =
      ∫ a, ∫ c, (U (U₁ (a, c)) - U₀ (U₁ (a, c))) ^ 2 ∂Q ∂P := by
    have hint_comp : Integrable (fun z : (ι → κ → ℝ) × (ι → ℝ) => (U (U₁ z) - U₀ (U₁ z)) ^ 2)
        (P.prod Q) := hmp₁.integrable_comp_of_integrable hUint
    rw [← integral_prod _ hint_comp]
    have hmap := integral_map hmp₁.measurable.aemeasurable
      (f := fun a : ι → κ → ℝ => (U a - U₀ a) ^ 2)
      (by rw [hmp₁.map_eq]; exact hUint.aestronglyMeasurable)
    rw [hmp₁.map_eq] at hmap; exact hmap
  rw [hcomp]
  have hrewrite : ∫ a, ∫ c, (U (U₁ (a, c)) - U₀ (U₁ (a, c))) ^ 2 ∂Q ∂P =
      ∫ a, ∫ c, (F_u (fun k => rowRatio[a](S, T.erase j₁, k)) c - F_u (wTwo a) c) ^ 2 ∂Q ∂P := by
    refine integral_congr_ae (hae_pos.mono fun a ha => integral_congr_ae (Eventually.of_forall
      fun c => ?_))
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
      dsimp only [U, F_u]; rw [embeddingSum_erase_div_eq_inv _ hj₁ hZ0]
      congr 2; exact sum_congr rfl fun k _ => by simp only [U₁, Function.update_self, hZ_er]
    have hU₀_eq : U₀ (U₁ (a, c)) = F_u (wTwo a) c := by
      dsimp only [U₀, F_u, wTwo]
      congr 2; exact sum_congr rfl fun k _ => by simp only [U₁, Function.update_self, hZ_T₂]
    dsimp only; rw [hU_eq, hU₀_eq]
  rw [hrewrite]
  exact integral_integral_sq_inv_one_add_sub_le_uniformCost (ι := ι) (κ := κ) hγ hS hβ
    (fun a k => rowRatio[a](S, T.erase j₁, k)) wTwo
    (fun k _ => measurable_rowRatio S (T.erase j₁) k)
    (fun k _ => measurable_rowRatio S T₂ k)
    (hae_pos.mono fun a ha k _ => ⟨div_nonneg
      (Finset.embeddingSum_nonneg fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le)
      (Finset.embeddingSum_nonneg fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le),
      div_nonneg (Finset.embeddingSum_nonneg fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le)
      (Finset.embeddingSum_nonneg fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le)⟩)
    hbound_w1 (fun k hk => integrable_sq_sub_rowRatio_uniformCost hγ0.le hk
      (hST2.trans (card_le_card (erase_subset _ _))) hST2)

/-- Helper for Lemma 7.5.4 (column ratios): L² difference between the full cavity average `B`
and the two-column-removed cavity average `B₀`. -/
private theorem integral_sq_bar_u_sub_bar_u_erase_two_le_uniformCost {γ s : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} {T : Finset κ} (hS : S.Nonempty) (hβ : γ ≤ 2 * S.card)
    (hs : s + 2 ≤ ((T.card - 2) - (S.card - 1) : ℕ)) (hγs : 24 * γ ≤ s)
    {j₁ j₂ : κ} (hj₁ : j₁ ∈ T) (hj₂ : j₂ ∈ T) (hj : j₁ ≠ j₂)
    {f : ℝ → ℝ} {K : NNReal} (hfK : LipschitzWith K f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    let P := weightMatrixLaw[ι, κ, γ]
    let Q := Measure.pi fun _ : ι => weightLaw[γ]
    let T₂ := (T.erase j₁).erase j₂
    let Cw := 6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6
    ∫ a, ((∫ c, f ((1 + ∑ k ∈ S, c k * rowRatio[a](S, T, k))⁻¹) ∂Q) -
          (∫ c, f ((1 + ∑ k ∈ S, c k * rowRatio[a](S, T₂, k))⁻¹) ∂Q)) ^ 2 ∂P ≤
      (K : ℝ) ^ 2 * (8 * (S.card : ℝ) ^ 2 / γ ^ 2 * (Cw / s)) := by
  intro P Q T₂ Cw
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hs0 : 0 < s := by linarith
  have hT2_card : T₂.card = T.card - 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hj.symm, hj₂⟩), card_erase_of_mem hj₁]; omega
  have hST2 : S.card ≤ T₂.card := by
    have hgap : 0 < (T.card - 2) - (S.card - 1) := by
      by_contra! hn; rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero] at hs; linarith
    rw [hT2_card]; omega
  have hST1 : S.card ≤ (T.erase j₁).card := hST2.trans (card_le_card (erase_subset _ _))
  have hST : S.card ≤ T.card := hST1.trans (card_le_card (erase_subset _ _))
  let F_u (w : ι → ℝ) (c : ι → ℝ) : ℝ := (1 + ∑ k ∈ S, c k * w k)⁻¹
  let wFull (a : ι → κ → ℝ) (k : ι) : ℝ := rowRatio[a](S, T, k)
  let wTwo (a : ι → κ → ℝ) (k : ι) : ℝ := rowRatio[a](S, T₂, k)
  have hae_pos : ∀ᵐ a ∂P, ∀ x y, exp (-γ) ≤ a x y :=
    ae_forall_forall_exp_neg_le_weightMatrixLaw hγ0.le
  have h01 : ∀ᵐ t ∂weightLaw[γ], t ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_exp_neg_mul hγ0.le).mono fun _ ht => Set.Ioc_subset_Icc_self ht
  have hF_sq_le1 : ∀ a, (∀ x y, exp (-γ) ≤ a x y) →
      ∀ᵐ c ∂Q, (F_u (wFull a) c - F_u (wTwo a) c) ^ 2 ≤ 1 := fun a ha =>
    (ae_forall_mem_Icc_pi (ι := ι) h01).mono fun c hc => by
      have ha0 : ∀ x y, 0 ≤ a x y := fun x y => ((exp_pos (-γ)).trans_le (ha x y)).le
      have hA : 0 ≤ ∑ k ∈ S, c k * wFull a k := sum_nonneg fun k _ => mul_nonneg (hc k).1
        (div_nonneg (Finset.embeddingSum_nonneg fun x _ y _ => ha0 x y)
          (Finset.embeddingSum_nonneg fun x _ y _ => ha0 x y))
      have hB' : 0 ≤ ∑ k ∈ S, c k * wTwo a k := sum_nonneg fun k _ => mul_nonneg (hc k).1
        (div_nonneg (Finset.embeddingSum_nonneg fun x _ y _ => ha0 x y)
          (Finset.embeddingSum_nonneg fun x _ y _ => ha0 x y))
      have h1 : 0 ≤ F_u (wFull a) c := inv_nonneg.2 (by linarith)
      have h2 : F_u (wFull a) c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have h3 : 0 ≤ F_u (wTwo a) c := inv_nonneg.2 (by linarith)
      have h4 : F_u (wTwo a) c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      nlinarith
  have hint_F_a : ∀ a, (∀ x y, exp (-γ) ≤ a x y) →
      Integrable (fun c => (F_u (wFull a) c - F_u (wTwo a) c) ^ 2) Q := fun a ha =>
    Integrable.of_bound (by fun_prop) 1
      ((hF_sq_le1 a ha).mono fun c hc => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hc)
  have hbound_wFull : ∀ k ∈ S, ∫ a, (wFull a k - wTwo a k) ^ 2 ∂P ≤ 4 * (Cw / s) := fun k hk => by
    have hbound_w1 : ∫ a, (rowRatio[a](S, T.erase j₁, k) - rowRatio[a](S, T₂, k)) ^ 2 ∂P ≤ Cw / s :=
      integral_sq_sub_cavityW_erase_le_uniformCost hγ hk (mem_erase.2 ⟨hj.symm, hj₂⟩)
        (by rwa [hT2_card, card_erase_of_mem hk]) hγs
    have hbound_w2 : ∫ a, (rowRatio[a](S, T, k) - rowRatio[a](S, T.erase j₁, k)) ^ 2 ∂P ≤ Cw / s :=
      integral_sq_sub_cavityW_erase_le_uniformCost hγ hk hj₁ (by
        have h1 : (T.erase j₁).card = T.card - 1 := card_erase_of_mem hj₁
        have h2 : (S.erase k).card = S.card - 1 := card_erase_of_mem hk
        exact hs.trans (Nat.cast_le.2 (by rw [h1, h2]; omega))) hγs
    have hint_a := integrable_sq_sub_rowRatio_uniformCost hγ0.le hk hST hST1
    have hint_b := integrable_sq_sub_rowRatio_uniformCost hγ0.le hk hST1 hST2
    calc ∫ a, (wFull a k - wTwo a k) ^ 2 ∂P
        ≤ ∫ a, (2 * (rowRatio[a](S, T, k) - rowRatio[a](S, T.erase j₁, k)) ^ 2 +
            2 * (rowRatio[a](S, T.erase j₁, k) - rowRatio[a](S, T₂, k)) ^ 2) ∂P :=
          integral_mono (integrable_sq_sub_rowRatio_uniformCost hγ0.le hk hST hST2)
            ((hint_a.const_mul 2).add (hint_b.const_mul 2)) fun a => by
            dsimp only [wFull, wTwo]
            nlinarith [sq_nonneg ((rowRatio[a](S, T, k) - rowRatio[a](S, T.erase j₁, k)) -
              (rowRatio[a](S, T.erase j₁, k) - rowRatio[a](S, T₂, k)))]
      _ = 2 * ∫ a, (rowRatio[a](S, T, k) - rowRatio[a](S, T.erase j₁, k)) ^ 2 ∂P +
            2 * ∫ a, (rowRatio[a](S, T.erase j₁, k) - rowRatio[a](S, T₂, k)) ^ 2 ∂P := by
          rw [integral_add (hint_a.const_mul 2) (hint_b.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * (Cw / s) + 2 * (Cw / s) := by gcongr
      _ = 4 * (Cw / s) := by ring
  have hF_full := integral_integral_sq_inv_one_add_sub_le_uniformCost (ι := ι) (κ := κ) hγ hS hβ
    wFull wTwo
    (fun k _ => measurable_rowRatio S T k)
    (fun k _ => measurable_rowRatio S T₂ k)
    (hae_pos.mono fun a ha k _ => ⟨div_nonneg
      (Finset.embeddingSum_nonneg fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le)
      (Finset.embeddingSum_nonneg fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le),
      div_nonneg (Finset.embeddingSum_nonneg fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le)
      (Finset.embeddingSum_nonneg fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le)⟩)
    hbound_wFull (fun k hk => integrable_sq_sub_rowRatio_uniformCost hγ0.le hk hST hST2)
  have hmeas_F : Measurable (fun a => ∫ c, (F_u (wFull a) c - F_u (wTwo a) c) ^ 2 ∂Q) :=
    (by fun_prop : Measurable (fun p : (ι → κ → ℝ) × (ι → ℝ) =>
      (F_u (wFull p.1) p.2 -
        F_u (wTwo p.1) p.2) ^ 2)).stronglyMeasurable.integral_prod_right'.measurable
  have hint_rhs : Integrable (fun a => ∫ c, (F_u (wFull a) c - F_u (wTwo a) c) ^ 2 ∂Q) P := by
    refine Integrable.of_bound hmeas_F.aestronglyMeasurable 1 (hae_pos.mono fun a ha => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    calc ∫ c, (F_u (wFull a) c - F_u (wTwo a) c) ^ 2 ∂Q
        ≤ ∫ _ : ι → ℝ, (1 : ℝ) ∂Q :=
          integral_mono_ae (hint_F_a a ha) (integrable_const 1) (hF_sq_le1 a ha)
      _ = 1 := by simp
  have hF : Measurable (Function.uncurry F_u) := by fun_prop
  refine (integral_sq_average_sub_average_le hF wFull wTwo hfK hf01
    (hae_pos.mono fun a ha => hint_F_a a ha) hint_rhs hF_full).trans_eq ?_
  ring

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
  set T₂ := (T.erase j₁).erase j₂
  let F_u (w : ι → ℝ) (c : ι → ℝ) : ℝ := (1 + ∑ k ∈ S, c k * w k)⁻¹
  let wTwo (a : ι → κ → ℝ) (k : ι) : ℝ := rowRatio[a](S, T₂, k)
  have hF : Measurable (Function.uncurry F_u) := by fun_prop
  have hcol : ∀ j, Measurable fun (a : ι → κ → ℝ) i => a i j := fun j => by fun_prop
  -- Step 1: the ratios without the columns `j₁`, `j₂` do not depend on the column `j₁`
  have hwTwo : ∀ (g : ι → κ → ℝ) (c : ι → ℝ),
      wTwo (fun i => Function.update (g i) j₁ (c i)) = wTwo g := fun g c => funext fun k => by
    have hZ : ∀ A : Finset ι, Z[fun i => Function.update (g i) j₁ (c i)](A, T₂) = Z[g](A, T₂) :=
      fun A => Finset.embeddingSum_congr (a := fun i => Function.update (g i) j₁ (c i)) (b := g)
        fun i _ j hj' => Function.update_of_ne (ne_of_mem_erase (mem_of_mem_erase hj')) _ _
    simp only [wTwo, hZ]
  have hzero := integral_sub_integral_mul_eq_zero_of_update_column (μ := weightLaw[γ]) (j := j₁)
    (φ := fun a c => f (F_u (wTwo a) c))
    (ψ := fun a => f (F_u (wTwo a) fun i => a i j₂) - ∫ c, f (F_u (wTwo a) c) ∂Q)
    (fun g c => by rw [hwTwo]) fun g c => by simp only [hwTwo, Function.update_of_ne hj.symm]
  -- Step 2: the three mean square errors
  have hU : ∫ a, (colRatio[a](S, T, j₁) - F_u (wTwo a) fun i => a i j₁) ^ 2 ∂P ≤
      2 * (S.card : ℝ) ^ 2 / γ ^ 2 * (Cw / s) :=
    integral_sq_colRatio_sub_decoupled_le_uniformCost hγ hS hβ hs hγs hj₁ hj₂ hj
  have hU' : ∫ a, (colRatio[a](S, T, j₂) - F_u (wTwo a) fun i => a i j₂) ^ 2 ∂P ≤
      2 * (S.card : ℝ) ^ 2 / γ ^ 2 * (Cw / s) := by
    have h := integral_sq_colRatio_sub_decoupled_le_uniformCost hγ hS hβ hs hγs hj₂ hj₁ hj.symm
    rwa [show (T.erase j₂).erase j₁ = T₂ from erase_right_comm] at h
  have hae_pos : ∀ᵐ a ∂P, ∀ x y, exp (-γ) ≤ a x y :=
    ae_forall_forall_exp_neg_le_weightMatrixLaw hγ0.le
  have hint_sub : ∀ {j : κ}, j ∈ T →
      Integrable (fun a => (colRatio[a](S, T, j) - F_u (wTwo a) (fun i => a i j)) ^ 2) P :=
    fun {j} _ => Integrable.of_bound (by fun_prop) 1 (hae_pos.mono fun a ha => by
      have ha0 : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ a x y := fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le
      have h1 := embeddingSum_erase_div_nonneg (j := j) ha0
      have h2 := embeddingSum_erase_div_le_one (j := j) ha0
      have hA : 0 ≤ ∑ k ∈ S, a k j * wTwo a k := sum_nonneg fun k _ =>
        mul_nonneg ((exp_pos (-γ)).trans_le (ha k j)).le
          (div_nonneg (Finset.embeddingSum_nonneg fun x _ y _ =>
            ((exp_pos (-γ)).trans_le (ha x y)).le)
            (Finset.embeddingSum_nonneg fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le))
      have h3 : 0 ≤ F_u (wTwo a) (fun i => a i j) := inv_nonneg.2 (by linarith)
      have h4 : F_u (wTwo a) (fun i => a i j) ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith)
  have hE_le : 2 * (S.card : ℝ) ^ 2 / γ ^ 2 * (Cw / s) ≤
      8 * (S.card : ℝ) ^ 2 / γ ^ 2 * (Cw / s) := by
    have : 0 ≤ (S.card : ℝ) ^ 2 / γ ^ 2 * (Cw / s) := by dsimp only [Cw]; positivity
    rw [mul_div_assoc, mul_assoc, mul_div_assoc, mul_assoc]; linarith
  exact abs_integral_mul_sub_average_le hF (measurable_pi_iff.2 (measurable_rowRatio S T))
    (measurable_pi_iff.2 (measurable_rowRatio S T₂)) (hcol j₁) (hcol j₂)
    (measurable_colRatio S T j₁) (measurable_colRatio S T j₂) hfK hf01 hzero (hint_sub hj₁)
    (hint_sub hj₂) (hU.trans hE_le) (hU'.trans hE_le)
    (integral_sq_bar_u_sub_bar_u_erase_two_le_uniformCost hγ hS hβ hs hγs hj₁ hj₂ hj hfK hf01)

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
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < T.card)
  exact le_inv_add_of_average_eq (by exact_mod_cast (by omega : 1 ≤ T.card))
    (integral_sq_sub_integral_le_one P Q hf01 _ _)
    (abs_integral_mul_sub_bar_u_le_uniformCost hγ hS hβ hs hγs hj₁ hj₂ hne hfK hf01)
    (integral_sq_average_colRatio_sub_eq γ hj₁ hj₂ hne hfK.continuous.measurable (C := 1)
      fun x => by rw [abs_of_nonneg (hf01 x).1]; exact (hf01 x).2)

end Lemma754

/-! ### Section 4: Row-ratio analogue of Lemma 7.5.4 and Corollary 7.5.5 (truncated at `b`) -/

section Lemma754Row

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]

omit [Fintype ι] in
/-- Single-row-removal `L²` sensitivity of `(∑_{j ∈ T} r j * u_{A,T}(j))⁻¹` under a fresh
uniform-cost row `r`: removing one row `l ∈ A` shifts `u_{A,T}` monotonically by total mass `1`,
so Proposition 7.4.5 (`integral_sq_inv_sub_inv_le_of_sum_sub_eq_one`) bounds the squared difference
by `Cw / s`. -/
private theorem integral_sq_inv_sum_colRatio_sub_erase_row_le_uniformCost {γ s : ℝ} (hγ : 1 ≤ γ)
    {A : Finset ι} {T : Finset κ} {l : ι} (hl : l ∈ A) (hAT : A.card ≤ T.card)
    (hsA : s + 2 ≤ (T.card - A.card : ℕ)) (hγs : 24 * γ ≤ s)
    {a : ι → κ → ℝ} (ha : ∀ x y, exp (-γ) ≤ a x y) :
    ∫ r, ((∑ j ∈ T, r j * colRatio[a](A, T, j))⁻¹ -
        (∑ j ∈ T, r j * colRatio[a](A.erase l, T, j))⁻¹) ^ 2
        ∂(Measure.pi fun _ : κ => weightLaw[γ]) ≤
      (6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / s := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hs0 : 0 < s := by linarith
  have ha0 : ∀ x ∈ A, ∀ y ∈ T, 0 ≤ a x y := fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le
  have ha0' : ∀ x ∈ A.erase l, ∀ y ∈ T, 0 ≤ a x y := fun x hx y hy =>
    ha0 x (mem_of_mem_erase hx) y hy
  have hZA : Z[a](A, T) ≠ 0 :=
    (Finset.embeddingSum_pos (fun x _ y _ => (exp_pos (-γ)).trans_le (ha x y)) hAT).ne'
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
    (ae_map_exp_neg_mul hγ0.le).mono fun _ ht => Set.Ioc_subset_Icc_self ht
  have hθs : 12 ≤ (2 * γ)⁻¹ * s := by
    rw [← div_eq_inv_mul]; exact (le_div_iff₀ (by positivity)).2 (by linarith)
  have hbound := integral_sq_inv_sub_inv_le_of_sum_sub_eq_one h01_w
    (integral_map_exp_neg_mul_le hγ0) (integral_sq_map_exp_neg_mul_le hγ0) (by positivity)
    (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht)
    huA'01 huA01 hle_u hsum_diff (hsum_A ▸ hsA) hθs
  have hEq : ∀ r : κ → ℝ,
      ((∑ j ∈ T, r j * colRatio[a](A, T, j))⁻¹ -
          (∑ j ∈ T, r j * colRatio[a](A.erase l, T, j))⁻¹) ^ 2 =
        (1 / ∑ j, uA' j * r j - 1 / ∑ j, uA j * r j) ^ 2 := fun r => by
    have h1 : ∑ j ∈ T, r j * colRatio[a](A, T, j) = ∑ j, uA j * r j := by
      have : ∑ j, uA j * r j = ∑ j ∈ T, colRatio[a](A, T, j) * r j := by
        simp only [uA, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [this]; exact sum_congr rfl fun j _ => mul_comm _ _
    have h2 : ∑ j ∈ T, r j * colRatio[a](A.erase l, T, j) = ∑ j, uA' j * r j := by
      have : ∑ j, uA' j * r j = ∑ j ∈ T, colRatio[a](A.erase l, T, j) * r j := by
        simp only [uA', ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [this]; exact sum_congr rfl fun j _ => mul_comm _ _
    rw [h1, h2, one_div, one_div]; ring
  simp_rw [hEq]
  refine hbound.trans ?_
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
      80 * (1 / γ) ^ 2 * (exp 1 / ((2 * γ)⁻¹ * s)) ^ 6 ≤
      ((6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / s) * (γ / s) ^ 3 := by
    rw [add_div, add_mul]; exact add_le_add hleft hright
  refine hsum_le.trans (mul_le_of_le_one_right (by positivity) ?_)
  simpa using pow_le_pow_left₀ (by positivity : 0 ≤ γ / s) hratio 3

omit [DecidableEq ι] [Fintype ι] in
/-- Integrability of `r ↦ ((∑ j ∈ T, r j * u_{A,T}(j))⁻¹ - (∑ j ∈ T, r j * u_{B',T}(j))⁻¹)²`
under a fresh uniform-cost row `r`, whenever `a ≥ exp(-γ)` and `|T| - |A|, |T| - |B'| ≥ s`. -/
private theorem integrable_sq_inv_sum_colRatio_sub_uniformCost {γ s : ℝ} (hγ0 : 0 ≤ γ)
    (hs0 : 0 < s) {A B' : Finset ι} {T : Finset κ}
    (hAT : A.card ≤ T.card) (hBT : B'.card ≤ T.card)
    (hsA : s ≤ (T.card - A.card : ℕ)) (hsB : s ≤ (T.card - B'.card : ℕ))
    {a : ι → κ → ℝ} (ha : ∀ x y, exp (-γ) ≤ a x y) :
    Integrable (fun r : κ → ℝ => ((∑ j ∈ T, r j * colRatio[a](A, T, j))⁻¹ -
        (∑ j ∈ T, r j * colRatio[a](B', T, j))⁻¹) ^ 2)
      (Measure.pi fun _ : κ => weightLaw[γ]) := by
  have hlower_r : ∀ᵐ r ∂(Measure.pi fun _ : κ => weightLaw[γ]), ∀ j : κ, exp (-γ) ≤ r j :=
    ae_all_iff.2 fun j => (measurePreserving_eval (fun _ : κ =>
      weightLaw[γ]) j).quasiMeasurePreserving.ae
      ((ae_map_exp_neg_mul_mem_Icc hγ0).mono fun _ ht => ht.1)
  have hmF : Measurable (fun r : κ → ℝ => ((∑ j ∈ T, r j * colRatio[a](A, T, j))⁻¹ -
      (∑ j ∈ T, r j * colRatio[a](B', T, j))⁻¹) ^ 2) :=
    ((Finset.measurable_sum T fun j _ => (measurable_pi_apply j).mul_const _).inv.sub
      (Finset.measurable_sum T fun j _ => (measurable_pi_apply j).mul_const _).inv).pow_const 2
  refine Integrable.of_bound hmF.aestronglyMeasurable ((2 * (exp (-γ) * s)⁻¹) ^ 2)
    (hlower_r.mono fun r hr => ?_)
  have ha0 : ∀ x y, 0 ≤ a x y := fun x y => ((exp_pos (-γ)).trans_le (ha x y)).le
  have hS : ∀ (C : Finset ι), C.card ≤ T.card → s ≤ (T.card - C.card : ℕ) →
      exp (-γ) * s ≤ ∑ j ∈ T, r j * colRatio[a](C, T, j) := fun C hCT hsC => by
    have hZC : Z[a](C, T) ≠ 0 :=
      (Finset.embeddingSum_pos (fun x _ y _ => (exp_pos (-γ)).trans_le (ha x y)) hCT).ne'
    calc exp (-γ) * s ≤ exp (-γ) * (T.card - C.card : ℕ) :=
          mul_le_mul_of_nonneg_left hsC (exp_pos _).le
      _ = ∑ j ∈ T, exp (-γ) * colRatio[a](C, T, j) := by
          rw [← sum_embeddingSum_erase_div a hZC, mul_sum]
      _ ≤ ∑ j ∈ T, r j * colRatio[a](C, T, j) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hr j)
            (embeddingSum_erase_div_nonneg fun x _ y _ => ha0 x y)
  have hS1 := hS A hAT hsA
  have hS2 := hS B' hBT hsB
  have hpos : 0 < exp (-γ) * s := mul_pos (exp_pos _) hs0
  have h1 : (∑ j ∈ T, r j * colRatio[a](A, T, j))⁻¹ ≤ (exp (-γ) * s)⁻¹ := inv_anti₀ hpos hS1
  have h2 : (∑ j ∈ T, r j * colRatio[a](B', T, j))⁻¹ ≤ (exp (-γ) * s)⁻¹ := inv_anti₀ hpos hS2
  have h01' : 0 ≤ (∑ j ∈ T, r j * colRatio[a](A, T, j))⁻¹ := inv_nonneg.2 (hpos.le.trans hS1)
  have h02' : 0 ≤ (∑ j ∈ T, r j * colRatio[a](B', T, j))⁻¹ := inv_nonneg.2 (hpos.le.trans hS2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩) 2

omit [DecidableEq κ] in
/-- Integrability of `(rowRatio[a](S, T, i) - rowRatio[a](S.erase l, T, i))²` under
`weightMatrixLaw[ι, κ, γ]` whenever `i ∈ S`, `l ∈ S.erase i` and `|S| ≤ |T|`. -/
private theorem integrable_sq_sub_rowRatio_erase_row_uniformCost {γ : ℝ} (hγ0 : 0 ≤ γ)
    {S : Finset ι} {T : Finset κ} {i l : ι} (hi : i ∈ S) (hl : l ∈ S.erase i)
    (hST : S.card ≤ T.card) :
    Integrable (fun a => (rowRatio[a](S, T, i) - rowRatio[a](S.erase l, T, i)) ^ 2)
      weightMatrixLaw[ι, κ, γ] := by
  have hae_pos : ∀ᵐ a ∂weightMatrixLaw[ι, κ, γ], ∀ x y, exp (-γ) ≤ a x y :=
    ae_forall_forall_exp_neg_le_weightMatrixLaw hγ0
  have hbd : ∀ (A : Finset ι), i ∈ A → A.card ≤ T.card → ∀ a : ι → κ → ℝ,
      (∀ x y, exp (-γ) ≤ a x y) → |rowRatio[a](A, T, i)| ≤ (exp (-γ))⁻¹ := fun A hiA hAT a ha => by
    have hZ := Finset.embeddingSum_pos (S := A.erase i) (T := T)
      (fun x _ y _ => (exp_pos (-γ)).trans_le (ha x y))
      ((card_le_card (erase_subset i A)).trans hAT)
    rw [abs_of_nonneg (div_nonneg hZ.le (Finset.embeddingSum_nonneg fun x _ y _ =>
      ((exp_pos (-γ)).trans_le (ha x y)).le))]
    exact embeddingSum_erase_row_div_le_inv_of_le (exp_pos (-γ)) hiA hAT
      (fun x _ y _ => ((exp_pos (-γ)).trans_le (ha x y)).le) (fun y _ => ha i y) hZ.ne'
  have hm : Measurable (fun a : ι → κ → ℝ =>
      (rowRatio[a](S, T, i) - rowRatio[a](S.erase l, T, i)) ^ 2) :=
    ((measurable_rowRatio S T i).sub
      (measurable_rowRatio (S.erase l) T i)).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable ((2 * (exp (-γ))⁻¹) ^ 2)
    (hae_pos.mono fun a ha => ?_)
  have hi' : i ∈ S.erase l := mem_erase.2 ⟨(ne_of_mem_erase hl).symm, hi⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  have h1 := hbd S hi hST a ha
  have h2 := hbd (S.erase l) hi' ((card_le_card (erase_subset _ _)).trans hST) a ha
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2

/-- Truncation `x ↦ f (min x b)` preserves `K`-Lipschitz continuity. -/
private lemma lipschitzWith_comp_min {f : ℝ → ℝ} {K : NNReal} (hfK : LipschitzWith K f) (b : ℝ) :
    LipschitzWith K (fun x => f (min x b)) := by
  rw [← mul_one K]
  exact hfK.comp (LipschitzWith.id.min_const b)

/-- Helper for Lemma 7.5.4 (row ratios): L² difference between the full cavity average `B` and the
two-row-removed cavity average `B₀`. -/
private theorem integral_sq_bar_w_sub_bar_w_erase_two_le_uniformCost {γ s : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} {T : Finset κ}
    (hs : s + 2 ≤ (T.card - S.card : ℕ)) (hγs : 24 * γ ≤ s)
    {i₁ i₂ : ι} (hi₁ : i₁ ∈ S) (hi₂ : i₂ ∈ S) (hi : i₁ ≠ i₂)
    {g : ℝ → ℝ} {K : NNReal} (hgK : LipschitzWith K g) (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    let P := weightMatrixLaw[ι, κ, γ]
    let Q := Measure.pi fun _ : κ => weightLaw[γ]
    let S₂ := (S.erase i₁).erase i₂
    let Cw := 6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6
    ∫ a, ((∫ r, g ((∑ j ∈ T, r j * colRatio[a](S, T, j))⁻¹) ∂Q) -
          (∫ r, g ((∑ j ∈ T, r j * colRatio[a](S₂, T, j))⁻¹) ∂Q)) ^ 2 ∂P ≤
      (K : ℝ) ^ 2 * (4 * (Cw / s)) := by
  intro P Q S₂ Cw
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hs0 : 0 < s := by linarith
  have hST : S.card ≤ T.card := by
    by_contra! h; rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero] at hs; linarith
  let F_w (u : κ → ℝ) (r : κ → ℝ) : ℝ := (∑ j ∈ T, r j * u j)⁻¹
  let uFull (a : ι → κ → ℝ) (j : κ) : ℝ := colRatio[a](S, T, j)
  let uTwo (a : ι → κ → ℝ) (j : κ) : ℝ := colRatio[a](S₂, T, j)
  have hae_pos : ∀ᵐ a ∂P, ∀ x y, exp (-γ) ≤ a x y :=
    ae_forall_forall_exp_neg_le_weightMatrixLaw hγ0.le
  have hS1_le : (S.erase i₁).card ≤ T.card := (card_le_card (erase_subset _ _)).trans hST
  have hS₂_le : S₂.card ≤ T.card := (card_le_card (erase_subset _ _)).trans hS1_le
  have hs1 : s + 2 ≤ (T.card - (S.erase i₁).card : ℕ) :=
    hs.trans (Nat.cast_le.2 (by have := card_erase_of_mem hi₁; omega))
  have hs2 : s + 2 ≤ (T.card - S₂.card : ℕ) :=
    hs1.trans (Nat.cast_le.2 (by
      have : S₂.card ≤ (S.erase i₁).card := card_le_card (erase_subset _ _)
      omega))
  have hF : Measurable (Function.uncurry F_w) := by fun_prop
  -- the two sampling maps are close for almost every matrix
  have hpt : ∀ᵐ a ∂P,
      Integrable (fun r => (F_w (uFull a) r - F_w (uTwo a) r) ^ 2) Q ∧
      ∫ r, (F_w (uFull a) r - F_w (uTwo a) r) ^ 2 ∂Q ≤ 4 * (Cw / s) := by
    filter_upwards [hae_pos] with a ha
    have hstep1 := integral_sq_inv_sum_colRatio_sub_erase_row_le_uniformCost hγ hi₁ hST hs hγs ha
    have hstep2 := integral_sq_inv_sum_colRatio_sub_erase_row_le_uniformCost hγ
      (mem_erase.2 ⟨hi.symm, hi₂⟩) hS1_le hs1 hγs ha
    have hint_s1 := integrable_sq_inv_sum_colRatio_sub_uniformCost hγ0.le hs0 hST hS1_le
      (by linarith) (by linarith) ha
    have hint_s2 := integrable_sq_inv_sum_colRatio_sub_uniformCost hγ0.le hs0 hS1_le hS₂_le
      (by linarith) (by linarith) ha
    have hint_full := integrable_sq_inv_sum_colRatio_sub_uniformCost hγ0.le hs0 hST hS₂_le
      (by linarith) (by linarith) ha
    refine ⟨hint_full, ?_⟩
    calc ∫ r, (F_w (uFull a) r - F_w (uTwo a) r) ^ 2 ∂Q
        ≤ 2 * ∫ r, (F_w (uFull a) r - F_w (fun j => colRatio[a](S.erase i₁, T, j)) r) ^ 2 ∂Q +
            2 * ∫ r, (F_w (fun j => colRatio[a](S.erase i₁, T, j)) r - F_w (uTwo a) r) ^ 2 ∂Q := by
          rw [← integral_const_mul, ← integral_const_mul,
            ← integral_add (hint_s1.const_mul 2) (hint_s2.const_mul 2)]
          refine integral_mono hint_full
            ((hint_s1.const_mul 2).add (hint_s2.const_mul 2)) fun r => by
            nlinarith [sq_nonneg ((F_w (uFull a) r -
              F_w (fun j => colRatio[a](S.erase i₁, T, j)) r) -
              (F_w (fun j => colRatio[a](S.erase i₁, T, j)) r - F_w (uTwo a) r))]
      _ ≤ 2 * (Cw / s) + 2 * (Cw / s) := by gcongr
      _ = 4 * (Cw / s) := by ring
  have hmeas : Measurable fun a => ∫ r, (F_w (uFull a) r - F_w (uTwo a) r) ^ 2 ∂Q :=
    (by fun_prop : Measurable fun p : (ι → κ → ℝ) × (κ → ℝ) =>
      (F_w (uFull p.1) p.2 -
        F_w (uTwo p.1) p.2) ^ 2).stronglyMeasurable.integral_prod_right'.measurable
  have hint : Integrable (fun a => ∫ r, (F_w (uFull a) r - F_w (uTwo a) r) ^ 2 ∂Q) P :=
    Integrable.of_bound hmeas.aestronglyMeasurable _ (hpt.mono fun a ha => by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]; exact ha.2)
  refine integral_sq_average_sub_average_le hF uFull uTwo hgK hg01 (hpt.mono fun _ h => h.1) hint ?_
  simpa using integral_mono_ae hint (integrable_const (4 * (Cw / s))) (hpt.mono fun _ h => h.2)

/-- **Quantitative row-ratio analogue of Lemma 7.5.4 (for truncated `w`).**
For `γ ≥ 1`, `s + 2 ≤ |T| - |S|`, `24 γ ≤ s`, distinct rows `i₁, i₂ ∈ S`, `b > 0`, and any
`K`-Lipschitz `f : ℝ → ℝ` with values in `[0, 1]`, writing `g x = f (min x b)` and
`B_w a = ∫ r, g ((∑ j ∈ T, r j * u_{S,T}(j))⁻¹) ∂Q`, we have
`|E [(g(w(i₁)) - B_w)(g(w(i₂)) - B_w)]| ≤ 4 K √(4 Cw / s)` with
`Cw = 6 (2e)⁴ + 80 (2e)⁶`.
The proof compares with the system where row `i₂` (resp. `i₁`) is removed:
`E (w_{S,T}(i₁) - w_{S-i₂,T}(i₁))² ≤ Cw / s` is (7.49)
(`integral_sq_sub_cavityW_erase_row_le_uniformCost`), and the averages `B_w` for `u_{S,T}` and
`u_{S-i₁-i₂,T}` (which differ by total mass `2`) are compared through
`integral_sq_inv_sub_inv_le_of_sum_sub_eq_one`. -/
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
    by_contra! h; rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero] at hs; linarith
  have hgK : LipschitzWith K g := lipschitzWith_comp_min hfK b
  have hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x => hf01 (min x b)
  set S₂ := (S.erase i₁).erase i₂
  let F_w (u : κ → ℝ) (r : κ → ℝ) : ℝ := (∑ j ∈ T, r j * u j)⁻¹
  let uTwo (a : ι → κ → ℝ) (j : κ) : ℝ := colRatio[a](S₂, T, j)
  have hF : Measurable (Function.uncurry F_w) := by fun_prop
  -- Step 1: the ratios without the rows `i₁`, `i₂` do not depend on the row `i₁`
  have huTwo : ∀ (a : ι → κ → ℝ) (r : κ → ℝ), uTwo (Function.update a i₁ r) = uTwo a :=
    fun a r => funext fun j => by
      have hZ : ∀ B' : Finset κ, Z[Function.update a i₁ r](S₂, B') = Z[a](S₂, B') := fun B' =>
        Finset.embeddingSum_congr _ fun i hiS₂ j _ =>
          congrFun (Function.update_of_ne (ne_of_mem_erase (mem_of_mem_erase hiS₂)) _ _) j
      simp only [uTwo, hZ]
  have hzero := integral_sub_integral_mul_eq_zero_of_update
    (μ := fun _ : ι => Measure.pi fun _ : κ => weightLaw[γ]) (i := i₁)
    (φ := fun a r => g (F_w (uTwo a) r))
    (ψ := fun a => g (F_w (uTwo a) (a i₂)) - ∫ r, g (F_w (uTwo a) r) ∂Q)
    (fun a r => by rw [huTwo]) fun a r => by simp only [huTwo, Function.update_of_ne hi.symm]
  -- Step 2: `F_w (uTwo a) (a i₁)` is almost surely the ratio `w(i₁)` without the row `i₂`, so
  -- (7.49) bounds the mean square errors
  have hae_pos : ∀ᵐ a ∂P, ∀ x y, exp (-γ) ≤ a x y :=
    ae_forall_forall_exp_neg_le_weightMatrixLaw hγ0.le
  have hdec : ∀ {a₁ a₂ : ι} (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S) (hne : a₁ ≠ a₂),
      (∀ᵐ a ∂P, F_w (fun j => colRatio[a]((S.erase a₁).erase a₂, T, j)) (a a₁) =
          rowRatio[a](S.erase a₂, T, a₁)) ∧
      Integrable (fun a => (rowRatio[a](S, T, a₁) -
          F_w (fun j => colRatio[a]((S.erase a₁).erase a₂, T, j)) (a a₁)) ^ 2) P ∧
      ∫ a, (rowRatio[a](S, T, a₁) -
          F_w (fun j => colRatio[a]((S.erase a₁).erase a₂, T, j)) (a a₁)) ^ 2 ∂P ≤ Cw / s := by
    intro a₁ a₂ ha₁ ha₂ hne
    have hcard : ((S.erase a₁).erase a₂).card ≤ T.card :=
      (card_le_card ((erase_subset _ _).trans (erase_subset _ _))).trans hST
    have heq : ∀ᵐ a ∂P, F_w (fun j => colRatio[a]((S.erase a₁).erase a₂, T, j)) (a a₁) =
        rowRatio[a](S.erase a₂, T, a₁) := by
      filter_upwards [hae_pos] with a ha
      have hZ0 : Z[a]((S.erase a₂).erase a₁, T) ≠ 0 := by
        rw [erase_right_comm]
        exact (Finset.embeddingSum_pos (fun x _ y _ => (exp_pos (-γ)).trans_le (ha x y)) hcard).ne'
      rw [embeddingSum_erase_row_div_eq_inv _ (mem_erase.2 ⟨hne, ha₁⟩) hZ0]
      dsimp only [F_w]; rw [erase_right_comm]
    refine ⟨heq,
      (integrable_sq_sub_rowRatio_erase_row_uniformCost hγ0.le ha₁ (mem_erase.2 ⟨hne.symm, ha₂⟩)
        hST).congr (heq.mono fun a ha => by dsimp only; rw [ha]), ?_⟩
    have hcongr : ∫ a, (rowRatio[a](S, T, a₁) -
        F_w (fun j => colRatio[a]((S.erase a₁).erase a₂, T, j)) (a a₁)) ^ 2 ∂P =
        ∫ a, (rowRatio[a](S, T, a₁) - rowRatio[a](S.erase a₂, T, a₁)) ^ 2 ∂P :=
      integral_congr_ae (heq.mono fun a ha => by dsimp only; rw [ha])
    rw [hcongr]
    have hs' : s + 2 ≤ (T.card - (S.erase a₁).card : ℕ) :=
      hs.trans (Nat.cast_le.2 (by have := card_erase_of_mem ha₁; omega))
    exact integral_sq_sub_cavityW_erase_row_le_uniformCost hγ ha₁ (mem_erase.2 ⟨hne.symm, ha₂⟩)
      hs' hγs
  obtain ⟨_, hint₁, hW₁⟩ := hdec hi₁ hi₂ hi
  obtain ⟨_, hint₂, hW₂⟩ := hdec hi₂ hi₁ hi.symm
  rw [show (S.erase i₂).erase i₁ = S₂ from erase_right_comm] at hint₂ hW₂
  have hE_le : Cw / s ≤ 4 * (Cw / s) := by
    have : 0 ≤ Cw / s := by dsimp only [Cw]; positivity
    linarith
  exact abs_integral_mul_sub_average_le hF (measurable_pi_iff.2 (measurable_colRatio S T))
    (measurable_pi_iff.2 (measurable_colRatio S₂ T)) (measurable_pi_apply i₁)
    (measurable_pi_apply i₂) (measurable_rowRatio S T i₁) (measurable_rowRatio S T i₂) hgK hg01
    hzero hint₁ hint₂ (hW₁.trans hE_le) (hW₂.trans hE_le)
    (integral_sq_bar_w_sub_bar_w_erase_two_le_uniformCost hγ hs hγs hi₁ hi₂ hi hgK hg01)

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
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
  have hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x => hf01 (min x b)
  exact le_inv_add_of_average_eq (by exact_mod_cast (by omega : 1 ≤ S.card))
    (integral_sq_sub_integral_le_one P Q hg01 _ _)
    (abs_integral_mul_sub_bar_w_le_uniformCost hγ hs hγs hi₁ hi₂ hne hfK hf01)
    (integral_sq_average_rowRatio_sub_eq γ hi₁ hi₂ hne
      (lipschitzWith_comp_min hfK b).continuous.measurable (C := 1)
      fun x => by rw [abs_of_nonneg (hg01 x).1]; exact (hg01 x).2)

end Lemma754Row

/-! ### Section 5: Corollary 7.5.6 -/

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

/-- For `β ≤ α / 80` the gap `s = α N / 2` satisfies the condition `24 γ ≤ s` with `γ = β N`. -/
private lemma twentyfour_mul_natCast_le {α β : ℝ} (hα : 0 < α) (hβ : β ≤ α / 80) (N : ℕ) :
    24 * (β * (N : ℝ)) ≤ α * (N : ℝ) / 2 := by
  linarith [mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α := ℝ) N),
    mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) N)]

private lemma colRatio_mem_Icc {ι κ : Type*} [DecidableEq κ] {a : ι → κ → ℝ}
    (ha : ∀ i j, 0 < a i j) (S : Finset ι) (T : Finset κ) (j : κ) :
    colRatio[a](S, T, j) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨embeddingSum_erase_div_nonneg fun x _ y _ => (ha x y).le,
    embeddingSum_erase_div_le_one fun x _ y _ => (ha x y).le⟩

private lemma rowRatio_nonneg {ι κ : Type*} [DecidableEq ι] {a : ι → κ → ℝ}
    (ha : ∀ i j, 0 < a i j) (S : Finset ι) (T : Finset κ) (i : ι) :
    0 ≤ rowRatio[a](S, T, i) :=
  div_nonneg (embeddingSum_nonneg fun x _ y _ => (ha x y).le)
    (embeddingSum_nonneg fun x _ y _ => (ha x y).le)

private lemma ae_ratios_mem_Icc (N M : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ᵐ a ∂weightMatrixLaw[Fin N, Fin M, γ], (∀ j, colRatio[a](univ, univ, j) ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ᵐ c ∂(Measure.pi fun _ : Fin N => weightLaw[γ]),
        (1 + ∑ k : Fin N, c k * rowRatio[a](univ, univ, k))⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
  refine (ae_forall_forall_pos_weightMatrixLaw hγ).mono fun a ha =>
    ⟨colRatio_mem_Icc ha univ univ, (ae_forall_pos_pi_weightLaw hγ).mono fun c hc => ?_⟩
  have h : 0 ≤ ∑ k, c k * rowRatio[a](univ, univ, k) :=
    sum_nonneg fun k _ => mul_nonneg (hc k).le (rowRatio_nonneg ha univ univ k)
  exact ⟨inv_nonneg.2 (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩

private lemma tendsto_floor_mul_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun N : ℕ => ⌊(N : ℝ) * (1 + α)⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))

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

/-- **Common form of Corollary 7.5.6 for `u` on `[0, 1]` and for the truncated `w` on `[0, b]`.**
The points `X_N ω i`, `i < K N`, and the random variable `Y_N ω` take their values in `[0, b]`
almost surely. Suppose that for every Lipschitz function `f` with values in `[0, 1]` the mean
square of the difference between the average of `f (X_N ω i)` and `∫ f (Y_N ω ξ) dQ_N(ξ)` tends to
`0`. Then there are measurable functions `g_N` with `Δ(μ_N ω, ν_N ω) ≤ g_N ω` almost surely for large `N`
and `E g_N → 0`, where `μ_N ω` is the empirical measure of the points and `ν_N ω` the law of
`Y_N ω`. -/
private theorem exists_measurable_ge_empirical_map_of_tendsto_integral_sq
    {Ω Ξ : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] [∀ N, MeasurableSpace (Ξ N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {Q : ∀ N, Measure (Ξ N)} [∀ N, IsProbabilityMeasure (Q N)] {K : ℕ → ℕ}
    {X : ∀ N, Ω N → Fin (K N) → ℝ} {Y : ∀ N, Ω N → Ξ N → ℝ} {b : ℝ} (hb : 0 < b)
    (hK : ∀ᶠ N in atTop, 0 < K N) (hXm : ∀ N i, Measurable fun ω => X N ω i)
    (hYm : ∀ N, Measurable (Function.uncurry (Y N)))
    (hXb : ∀ N, ∀ᵐ ω ∂P N, ∀ i, X N ω i ∈ Set.Icc 0 b)
    (hYb : ∀ N, ∀ᵐ ω ∂P N, ∀ᵐ ξ ∂Q N, Y N ω ξ ∈ Set.Icc 0 b)
    (htend : ∀ {f : ℝ → ℝ} {L : NNReal}, LipschitzWith L f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      Tendsto (fun N => ∫ ω, ((K N : ℝ)⁻¹ * ∑ i, f (X N ω i) -
        ∫ ξ, f (Y N ω ξ) ∂Q N) ^ 2 ∂P N) atTop (𝓝 0)) :
    ∃ g : ∀ N, Ω N → ℝ≥0∞, (∀ N, Measurable (g N)) ∧
      (∀ᶠ N in atTop, ∀ᵐ ω ∂P N, transportCost (fun x y : ℝ => edist x y ^ 2)
        (empiricalMeasure (X N ω)) ((Q N).map (Y N ω)) ≤ g N ω) ∧
      Tendsto (fun N => ∫⁻ ω, g N ω ∂P N) atTop (𝓝 0) := by
  have hYma : ∀ N ω, Measurable (Y N ω) := fun N ω =>
    (hYm N).comp (measurable_const.prodMk measurable_id)
  -- for the finitely many `N` with `K N = 0` the empirical measure is replaced by `δ₀`
  let μ (N : ℕ) (ω : Ω N) : Measure ℝ :=
    if 0 < K N then empiricalMeasure (X N ω) else Measure.dirac 0
  have hμ : ∀ {N}, 0 < K N → ∀ ω, μ N ω = empiricalMeasure (X N ω) := fun h _ => ite_eq_left h
  have hμint : ∀ {N}, 0 < K N → ∀ (f : ℝ → ℝ) ω,
      ∫ x, f x ∂μ N ω = (K N : ℝ)⁻¹ * ∑ i, f (X N ω i) := fun {N} h f ω => by
    rw [hμ h, integral_empiricalMeasure, Fintype.card_fin, smul_eq_mul]
  have hνint : ∀ {f : ℝ → ℝ}, Continuous f → ∀ N ω,
      ∫ x, f x ∂(Q N).map (Y N ω) = ∫ ξ, f (Y N ω ξ) ∂Q N := fun hf N ω =>
    integral_map (hYma N ω).aemeasurable hf.aestronglyMeasurable
  have hμprob : ∀ N ω, IsProbabilityMeasure (μ N ω) := fun N ω => by
    rcases Nat.eq_zero_or_pos (K N) with h | h
    · simp only [μ, h, lt_irrefl, ite_false]; infer_instance
    · have : Nonempty (Fin (K N)) := Fin.pos_iff_nonempty.1 h
      rw [hμ h]; infer_instance
  have hμb : ∀ᶠ N in atTop, ∀ᵐ ω ∂P N, μ N ω (Set.Icc 0 b)ᶜ = 0 := by
    filter_upwards [hK] with N hKN
    refine (hXb N).mono fun ω hω => ?_
    rw [hμ hKN]
    exact ae_iff.1 (ae_empiricalMeasure_mem measurableSet_Icc hω)
  have hνb : ∀ᶠ N in atTop, ∀ᵐ ω ∂P N, (Q N).map (Y N ω) (Set.Icc 0 b)ᶜ = 0 :=
    Eventually.of_forall fun N => (hYb N).mono fun ω hω =>
      ae_iff.1 ((ae_map_iff (hYma N ω).aemeasurable measurableSet_Icc).2 hω)
  obtain ⟨g, hgm, hgle, hglim⟩ := exists_measurable_ge_transportCost_edist_sq_tendsto_zero (P := P)
    hb μ (fun N ω => (Q N).map (Y N ω)) hμprob (fun N ω => inferInstance) hμb hνb
    (fun f L hfL _ N => by
      simp only [hνint hfL.continuous]
      refine Measurable.sub ?_ (hfL.continuous.measurable.comp
        (hYm N)).stronglyMeasurable.integral_prod_right'.measurable
      rcases Nat.eq_zero_or_pos (K N) with h | h
      · simp only [μ, h, lt_irrefl, ite_false]; exact measurable_const
      · simp only [hμint h]
        exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
          hfL.continuous.measurable.comp (hXm N i)))
    fun f L hfL hf01 => (htend hfL hf01).congr' (hK.mono fun N hKN => by
      simp only [hμint hKN, hνint hfL.continuous])
  refine ⟨g, hgm, ?_, hglim⟩
  filter_upwards [hgle, hK] with N hN hKN
  exact hN.mono fun ω h => by rwa [hμ hKN] at h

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
  have hae := fun N : ℕ => ae_ratios_mem_Icc N (M N) (γ := β * N) (by positivity)
  have hsizes := eventually_natFloor_mul_one_add_sizes hα hβ0
  refine exists_measurable_ge_empirical_map_of_tendsto_integral_sq (P := P) (Q := Q) (K := M)
    (X := fun N a j => colRatio[a](Finset.univ, Finset.univ, j))
    (Y := fun N a c => (1 + ∑ k : Fin N, c k * rowRatio[a](Finset.univ, Finset.univ, k))⁻¹)
    zero_lt_one (hsizes.mono fun N h => (Nat.succ_pos _).trans_le h.2.2.1)
    (fun _ => measurable_colRatio _ _) (fun _ => by fun_prop)
    (fun N => (hae N).mono fun _ h => h.1) (fun N => (hae N).mono fun _ h => h.2)
    fun {f K} hfK hf01 => ?_
  let Cw := 6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6
  have hinv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt (16 * Cw / (β ^ 2 * α) * (N : ℝ)⁻¹))
      atTop (𝓝 0) := by
    simpa using (hinv.const_mul (16 * Cw / (β ^ 2 * α))).sqrt
  have hMinv : Tendsto (fun N => (M N : ℝ)⁻¹) atTop (𝓝 0) :=
    hinv.comp (tendsto_floor_mul_atTop hα)
  have hupper := hMinv.add (hsqrt.const_mul (2 * (K : ℝ) + 2 * K))
  rw [mul_zero, add_zero] at hupper
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
    hupper
  filter_upwards [hsizes]
    with N ⟨hγ, hN2, (hMN : N + 2 ≤ M N), _, (hs : _ ≤ ((M N - N : ℕ) : ℝ)), _⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have heq : 8 * (N : ℝ) ^ 2 / (β * N) ^ 2 * (Cw / (α * N / 2)) =
      16 * Cw / (β ^ 2 * α) * (N : ℝ)⁻¹ := by field_simp; ring
  have hs' : α * (N : ℝ) / 2 + 2 ≤ (((univ : Finset (Fin (M N))).card - 2) -
      ((univ : Finset (Fin N)).card - 1) : ℕ) := by
    rw [card_univ, card_univ, Fintype.card_fin, Fintype.card_fin,
      show M N - 2 - (N - 1) = (M N - N) - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  rw [← heq]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    integral_sq_empirical_sub_bar_u_le_uniformCost (S := (univ : Finset (Fin N)))
      (T := (univ : Finset (Fin (M N)))) hγ ⟨⟨0, by omega⟩, mem_univ _⟩
      (by rw [card_univ, Fintype.card_fin]; omega)
      (by rw [card_univ, Fintype.card_fin]; gcongr) hs' (twentyfour_mul_natCast_le hα hβ N) hfK hf01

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
  filter_upwards [eventually_natFloor_mul_one_add_sizes hα hβ0] with N ⟨hγ, hN2, hMN, _, hs, _⟩
  have heq : 4 * (Cw / (α * (N : ℝ) / 2)) = 8 * Cw / α * (N : ℝ)⁻¹ := by ring
  rw [← heq]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    integral_sq_empirical_sub_bar_w_le_uniformCost (S := (univ : Finset (Fin N)))
      (T := (univ : Finset (Fin (M N)))) hγ (by rwa [card_univ, Fintype.card_fin])
      (by rw [card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
          exact le_trans (by linarith) hs)
      (twentyfour_mul_natCast_le hα hβ N) (b := b) hfK hf01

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

end Corollary756

/-! ### Section 6: Lemma 7.5.4 and Corollary 7.5.5 for continuous test functions -/

section ContinuousTest

/-- If the mean square `A` of an average of `K ≥ 2` terms has the diagonal term `D ≤ c` and the
off-diagonal term `O`, then `|O| ≤ 2 A + 2 c / K`. -/
private lemma abs_offDiag_le_of_average_eq {K A D O c : ℝ} (hK : 2 ≤ K) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hDc : D ≤ c) (h : A = K⁻¹ * D + (K - 1) / K * O) : |O| ≤ 2 * A + 2 * c * K⁻¹ := by
  have hK0 : 0 < K := by linarith
  have h1 : (K - 1) * O = K * A - D := by rw [h]; field_simp; ring
  have h2 : (K - 1) * |O| ≤ K * A + c := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ K - 1), ← abs_mul, h1]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (mul_nonneg hK0.le hA), abs_of_nonneg hD]; linarith)
  have h3 : K * |O| ≤ K * (2 * A + 2 * c * K⁻¹) := by
    have h4 : K * (2 * A + 2 * c * K⁻¹) = 2 * (K * A + c) := by field_simp
    nlinarith [abs_nonneg O]
  exact le_of_mul_le_mul_left h3 hK0

variable {Ω Λ : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] [∀ N, MeasurableSpace (Λ N)]
  {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
  {Q : ∀ N, Measure (Λ N)} [∀ N, IsProbabilityMeasure (Q N)]
  {K : ℕ → ℕ} {U : ∀ N, Ω N → Fin (K N) → ℝ} {Y : ∀ N, Ω N → Λ N → ℝ} {b : ℝ}

/-- **Corollary 7.5.5 for continuous test functions, common form for rows and columns.** The random
measures `μ_N ω`, the empirical measure of the points `U N ω j`, and `ν_N ω`, the law of `Y N ω`,
are carried by `[0, b]`. If `E Δ(μ_N, ν_N) → 0`, then `E (∫ f dμ_N - ∫ f dν_N)² → 0` for every `f`
that is continuous on `[0, b]`. -/
private theorem tendsto_integral_sq_integral_sub_of_continuousOn (hK : Tendsto K atTop atTop)
    (hY : ∀ N ω, Measurable (Y N ω))
    (hUb : ∀ᶠ N in atTop, ∀ᵐ ω ∂P N, ∀ j, U N ω j ∈ Set.Icc 0 b)
    (hYb : ∀ᶠ N in atTop, ∀ᵐ ω ∂P N, ∀ᵐ c ∂Q N, Y N ω c ∈ Set.Icc 0 b)
    (hΔ : Tendsto (fun N => ∫⁻ ω, transportCost (fun x y : ℝ => edist x y ^ 2)
      (empiricalMeasure (U N ω)) ((Q N).map (Y N ω)) ∂P N) atTop (𝓝 0))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 b)) :
    Tendsto (fun N => ∫ ω, (∫ x, f x ∂empiricalMeasure (U N ω) -
      ∫ x, f x ∂(Q N).map (Y N ω)) ^ 2 ∂P N) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have h := (isCompact_Icc.uniformContinuousOn_of_continuous
    hf).tendsto_integral_sq_norm_integral_sub_of_tendsto_transportCost measurableSet_Icc
    (C := C.toNNReal) (fun x hx => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
      exact (hC x hx).trans (le_max_left _ _)) 2 (P := P)
    (μ := fun N ω => empiricalMeasure (U N ω)) (ν := fun N ω => (Q N).map (Y N ω))
    ?_ ?_ hΔ
  · simpa only [Real.norm_eq_abs, sq_abs] using h
  · filter_upwards [hUb, hK.eventually_ge_atTop 1] with N hN hK1
    have : Nonempty (Fin (K N)) := ⟨⟨0, hK1⟩⟩
    refine hN.mono fun ω hω => ⟨inferInstance, ?_⟩
    change empiricalMeasure (U N ω) (Set.Icc 0 b)ᶜ = 0
    rw [empiricalMeasure_apply _ measurableSet_Icc.compl]
    simp [hω]
  · filter_upwards [hYb] with N hN
    refine hN.mono fun ω hω => ⟨inferInstance, ?_⟩
    exact (ae_map_iff (hY N ω).aemeasurable measurableSet_Icc).2 hω

/-- **Lemma 7.5.4 for continuous test functions, common form for rows and columns.** In the setting
of `tendsto_integral_sq_integral_sub_of_continuousOn`, suppose that the mean square of the average
is the combination of a diagonal and an off-diagonal term given by exchangeability (`hexch`). Then
the off-diagonal terms tend to `0`, uniformly over the pairs of distinct indices. -/
private theorem eventually_abs_integral_mul_sub_le_of_continuousOn (hK : Tendsto K atTop atTop)
    (hb : 0 ≤ b) (hY : ∀ N ω, Measurable (Y N ω))
    (hUb : ∀ᶠ N in atTop, ∀ᵐ ω ∂P N, ∀ j, U N ω j ∈ Set.Icc 0 b)
    (hYb : ∀ᶠ N in atTop, ∀ᵐ ω ∂P N, ∀ᵐ c ∂Q N, Y N ω c ∈ Set.Icc 0 b)
    (hΔ : Tendsto (fun N => ∫⁻ ω, transportCost (fun x y : ℝ => edist x y ^ 2)
      (empiricalMeasure (U N ω)) ((Q N).map (Y N ω)) ∂P N) atTop (𝓝 0))
    (hexch : ∀ f : ℝ → ℝ, Measurable f → ∀ C : ℝ, (∀ x, |f x| ≤ C) → ∀ N (j₁ j₂ : Fin (K N)),
      j₁ ≠ j₂ → ∫ ω, ((K N : ℝ)⁻¹ * ∑ j, f (U N ω j) - ∫ c, f (Y N ω c) ∂Q N) ^ 2 ∂P N =
        (K N : ℝ)⁻¹ * ∫ ω, (f (U N ω j₁) - ∫ c, f (Y N ω c) ∂Q N) ^ 2 ∂P N +
          ((K N : ℝ) - 1) / K N * ∫ ω, (f (U N ω j₁) - ∫ c, f (Y N ω c) ∂Q N) *
            (f (U N ω j₂) - ∫ c, f (Y N ω c) ∂Q N) ∂P N)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 b)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ j₁ j₂ : Fin (K N), j₁ ≠ j₂ →
      |∫ ω, (f (U N ω j₁) - ∫ x, f x ∂(Q N).map (Y N ω)) *
        (f (U N ω j₂) - ∫ x, f x ∂(Q N).map (Y N ω)) ∂P N| ≤ ε := by
  -- replace `f` by a bounded continuous function that agrees with it on `[0, b]`
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let F : ℝ → ℝ := Set.IccExtend hb ((Set.Icc 0 b).domRestrict f)
  have hF : Continuous F := hf.domRestrict.Icc_extend'
  have hFC : ∀ x, |F x| ≤ C := fun x => hC _ (Set.projIcc 0 b hb x).2
  have hFf : ∀ x ∈ Set.Icc 0 b, F x = f x := fun x hx => Set.IccExtend_of_mem hb _ hx
  have hlim := (tendsto_integral_sq_integral_sub_of_continuousOn hK hY hUb hYb hΔ
    (f := F) hF.continuousOn).const_mul 2
  have hKinv : Tendsto (fun N => 2 * (C + C) ^ 2 * ((K N : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hK |>.const_mul (2 * (C + C) ^ 2)
  have hsum := hlim.add hKinv
  rw [mul_zero, add_zero] at hsum
  filter_upwards [hUb, hYb, hK.eventually_ge_atTop 2, hsum.eventually_le_const hε]
    with N hUN hYN hK2 hN j₁ j₂ hj
  have hmap : ∀ ω, ∫ x, F x ∂(Q N).map (Y N ω) = ∫ c, F (Y N ω c) ∂Q N := fun ω =>
    integral_map (hY N ω).aemeasurable hF.aestronglyMeasurable
  have hBC : ∀ ω, |∫ c, F (Y N ω c) ∂Q N| ≤ C := fun ω => by
    have h := norm_integral_le_of_norm_le_const (μ := Q N) (f := fun c => F (Y N ω c)) (C := C)
      (Eventually.of_forall fun _ => hFC _)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
  have hD : ∫ ω, (F (U N ω j₁) - ∫ c, F (Y N ω c) ∂Q N) ^ 2 ∂P N ≤ (C + C) ^ 2 := by
    refine (le_abs_self _).trans ?_
    have h := norm_integral_le_of_norm_le_const (μ := P N)
      (f := fun ω => (F (U N ω j₁) - ∫ c, F (Y N ω c) ∂Q N) ^ 2) (C := (C + C) ^ 2)
      (Eventually.of_forall fun ω => ?_)
    · rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
    · rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (hFC _) (hBC ω))) 2
  have hmean : ∀ ω, ∫ x, F x ∂empiricalMeasure (U N ω) = (K N : ℝ)⁻¹ * ∑ j, F (U N ω j) :=
    fun ω => by simpa [Fintype.card_fin] using integral_empiricalMeasure (U N ω) F
  simp only [hmap, hmean] at hN
  have hkey := abs_offDiag_le_of_average_eq (by exact_mod_cast hK2)
    (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _) hD
    (hexch F hF.measurable C hFC N j₁ j₂ hj)
  have hcongr : ∫ ω, (f (U N ω j₁) - ∫ x, f x ∂(Q N).map (Y N ω)) *
      (f (U N ω j₂) - ∫ x, f x ∂(Q N).map (Y N ω)) ∂P N =
      ∫ ω, (F (U N ω j₁) - ∫ c, F (Y N ω c) ∂Q N) *
        (F (U N ω j₂) - ∫ c, F (Y N ω c) ∂Q N) ∂P N := by
    refine integral_congr_ae ?_
    filter_upwards [hUN, hYN] with ω h1 h2
    have hfF : ∫ x, f x ∂(Q N).map (Y N ω) = ∫ x, F x ∂(Q N).map (Y N ω) :=
      integral_congr_ae (((ae_map_iff (hY N ω).aemeasurable measurableSet_Icc).2 h2).mono
        fun x hx => (hFf x hx).symm)
    rw [hfF, hmap, hFf _ (h1 j₁), hFf _ (h1 j₂)]
  rw [hcongr]
  exact hkey.trans hN

section Columns

variable {α β : ℝ}

private lemma measurable_inv_one_add_sum_mul {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    Measurable fun c : ι → ℝ => (1 + ∑ k, c k * w k)⁻¹ := by fun_prop

/-- **Talagrand, Corollary 7.5.5 (7.68), for continuous test functions.** For `α > 0` and
`0 < β ≤ min (α / 80) 2`, with `M(N) = ⌊N(1 + α)⌋` and weight scale `β N`, let `μ_N` be the
empirical measure of the column ratios and `μ̄_N` the law of `(1 + ∑ k, c k * w(k))⁻¹` for fresh
weights `c`. Then `E (∫ f dμ_N - ∫ f dμ̄_N)² → 0` for every `f` continuous on `[0, 1]`. -/
theorem tendsto_integral_sq_integral_empirical_u_sub_bar_u (hα : 0 < α) (hβ0 : 0 < β)
    (hβ : β ≤ α / 80) (hβ2 : β ≤ 2) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
    let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
    let Q (N : ℕ) := Measure.pi fun _ : Fin N => weightLaw[β * N]
    let μ (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
      empiricalMeasure (fun j : Fin (M N) => colRatio[a](Finset.univ, Finset.univ, j))
    let μbar (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
      (Q N).map (fun c => (1 + ∑ k : Fin N, c k * rowRatio[a](Finset.univ, Finset.univ, k))⁻¹)
    Tendsto (fun N => ∫ a, (∫ x, f x ∂μ N a - ∫ x, f x ∂μbar N a) ^ 2 ∂P N) atTop (𝓝 0) := by
  intro M P Q μ μbar
  have hae := fun N : ℕ => ae_ratios_mem_Icc N (M N) (γ := β * N) (by positivity)
  exact tendsto_integral_sq_integral_sub_of_continuousOn (P := P) (Q := Q)
    (tendsto_floor_mul_atTop hα) (fun _ _ => measurable_inv_one_add_sum_mul _)
    (Eventually.of_forall fun N => (hae N).mono fun _ h => h.1)
    (Eventually.of_forall fun N => (hae N).mono fun _ h => h.2)
    (tendsto_lintegral_transportCost_empirical_u_bar hα hβ0 hβ hβ2) hf

/-- **Talagrand, Lemma 7.5.4 (7.66), for continuous test functions.** In the setting of
`tendsto_integral_sq_integral_empirical_u_sub_bar_u`, the covariance
`E (f(u(j₁)) - ∫ f dμ̄_N) (f(u(j₂)) - ∫ f dμ̄_N)` tends to `0`, uniformly over the pairs of
different columns `j₁`, `j₂`. The book takes the last two columns. -/
theorem eventually_abs_integral_mul_sub_bar_u_le (hα : 0 < α) (hβ0 : 0 < β)
    (hβ : β ≤ α / 80) (hβ2 : β ≤ 2) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) {ε : ℝ}
    (hε : 0 < ε) :
    let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
    let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
    let Q (N : ℕ) := Measure.pi fun _ : Fin N => weightLaw[β * N]
    let μbar (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
      (Q N).map (fun c => (1 + ∑ k : Fin N, c k * rowRatio[a](Finset.univ, Finset.univ, k))⁻¹)
    ∀ᶠ N in atTop, ∀ j₁ j₂ : Fin (M N), j₁ ≠ j₂ →
      |∫ a, (f (colRatio[a](Finset.univ, Finset.univ, j₁)) - ∫ x, f x ∂μbar N a) *
        (f (colRatio[a](Finset.univ, Finset.univ, j₂)) - ∫ x, f x ∂μbar N a) ∂P N| ≤ ε := by
  intro M P Q μbar
  have hae := fun N : ℕ => ae_ratios_mem_Icc N (M N) (γ := β * N) (by positivity)
  refine eventually_abs_integral_mul_sub_le_of_continuousOn (P := P) (Q := Q)
    (U := fun N a j => colRatio[a](Finset.univ, Finset.univ, j))
    (tendsto_floor_mul_atTop hα) zero_le_one (fun _ _ => measurable_inv_one_add_sum_mul _)
    (Eventually.of_forall fun N => (hae N).mono fun _ h => h.1)
    (Eventually.of_forall fun N => (hae N).mono fun _ h => h.2)
    (tendsto_lintegral_transportCost_empirical_u_bar hα hβ0 hβ hβ2)
    (fun g hg C hC N j₁ j₂ hj => ?_) hf hε
  have h := integral_sq_average_colRatio_sub_eq (ι := Fin N) (β * N) (S := univ) (T := univ)
    (mem_univ j₁) (mem_univ j₂) hj hg hC
  rw [card_univ, Fintype.card_fin] at h
  exact h

end Columns

section Rows

variable {α β b : ℝ}

private lemma measurable_min_inv_sum_mul {κ : Type*} [Fintype κ] (u : κ → ℝ) (b : ℝ) :
    Measurable fun r : κ → ℝ => min (∑ j, r j * u j)⁻¹ b := by fun_prop

/-- **Corollary 7.5.5 for the truncated row ratios and continuous test functions.** For `α > 0`,
`0 < β ≤ α / 80` and a truncation level `b > 0`, let `ν_{N,b}` be the empirical measure of the
values `min (w(i)) b` and `ν̄_{N,b}` the law of `min ((∑ j, r j * u(j))⁻¹) b` for fresh weights `r`.
Then `E (∫ f dν_{N,b} - ∫ f dν̄_{N,b})² → 0` for every `f` continuous on `[0, b]`. -/
theorem tendsto_integral_sq_integral_empirical_w_sub_bar_w_trunc (hα : 0 < α) (hβ0 : 0 < β)
    (hβ : β ≤ α / 80) (hb : 0 < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 b)) :
    let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
    let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
    let Q (N : ℕ) := Measure.pi fun _ : Fin (M N) => weightLaw[β * N]
    let νb (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
      empiricalMeasure (fun i : Fin N => min (rowRatio[a](Finset.univ, Finset.univ, i)) b)
    let νbarb (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
      (Q N).map (fun r =>
        min ((∑ j : Fin (M N), r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹) b)
    Tendsto (fun N => ∫ a, (∫ x, f x ∂νb N a - ∫ x, f x ∂νbarb N a) ^ 2 ∂P N) atTop (𝓝 0) := by
  intro M P Q νb νbarb
  have hae := fun N : ℕ => ae_min_ratios_mem_Icc N (M N) (γ := β * N) (by positivity) hb.le
  exact tendsto_integral_sq_integral_sub_of_continuousOn (P := P) (Q := Q) tendsto_id
    (fun _ _ => measurable_min_inv_sum_mul _ b)
    (Eventually.of_forall fun N => (hae N).mono fun _ h => h.1)
    (Eventually.of_forall fun N => (hae N).mono fun _ h => h.2)
    (tendsto_lintegral_transportCost_empirical_w_bar_trunc hα hβ0 hβ hb) hf

/-- **Lemma 7.5.4 for the truncated row ratios and continuous test functions.** In the setting of
`tendsto_integral_sq_integral_empirical_w_sub_bar_w_trunc`, the covariance
`E (f(min (w(i₁)) b) - ∫ f dν̄_{N,b}) (f(min (w(i₂)) b) - ∫ f dν̄_{N,b})` tends to `0`, uniformly
over the pairs of different rows `i₁`, `i₂`. -/
theorem eventually_abs_integral_mul_sub_bar_w_trunc_le (hα : 0 < α) (hβ0 : 0 < β)
    (hβ : β ≤ α / 80) (hb : 0 < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 b)) {ε : ℝ}
    (hε : 0 < ε) :
    let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
    let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
    let Q (N : ℕ) := Measure.pi fun _ : Fin (M N) => weightLaw[β * N]
    let νbarb (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
      (Q N).map (fun r =>
        min ((∑ j : Fin (M N), r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹) b)
    ∀ᶠ N in atTop, ∀ i₁ i₂ : Fin N, i₁ ≠ i₂ →
      |∫ a, (f (min (rowRatio[a](Finset.univ, Finset.univ, i₁)) b) - ∫ x, f x ∂νbarb N a) *
        (f (min (rowRatio[a](Finset.univ, Finset.univ, i₂)) b) - ∫ x, f x ∂νbarb N a) ∂P N| ≤
        ε := by
  intro M P Q νbarb
  have hae := fun N : ℕ => ae_min_ratios_mem_Icc N (M N) (γ := β * N) (by positivity) hb.le
  refine eventually_abs_integral_mul_sub_le_of_continuousOn (P := P) (Q := Q) (K := id)
    (U := fun N a i => min (rowRatio[a](Finset.univ, Finset.univ, i)) b) tendsto_id hb.le
    (fun _ _ => measurable_min_inv_sum_mul _ b)
    (Eventually.of_forall fun N => (hae N).mono fun _ h => h.1)
    (Eventually.of_forall fun N => (hae N).mono fun _ h => h.2)
    (tendsto_lintegral_transportCost_empirical_w_bar_trunc hα hβ0 hβ hb)
    (fun g hg C hC N i₁ i₂ hi => ?_) hf hε
  have h := integral_sq_average_rowRatio_sub_eq (ι := Fin N) (κ := Fin (M N)) (β * N)
    (S := univ) (T := univ) (mem_univ i₁) (mem_univ i₂) hi
    (hg.comp (measurable_id.min measurable_const)) (f := fun x => g (min x b)) (fun x => hC _)
  rw [card_univ, Fintype.card_fin] at h
  exact h

end Rows

end ContinuousTest

/-! ### Section 7: Propositions 7.5.9, 7.5.10 and Theorem 7.5.1 -/

section Theorem751

/-- Independent-copy product bound from a measurable upper envelope `G`:
if `Δ(μ a, θ) ≤ G a` a.e. for a finite measure `θ`, then
`∫⁻ p, Δ(μ p.1, μ p.2) ∂(P × P) ≤ 4 * ∫⁻ a, G a ∂P`. -/
private lemma lintegral_prod_transportCost_le_four_mul_of_ae_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Ω → Measure ℝ} {θ : Measure ℝ}
    [IsFiniteMeasure θ] {G : Ω → ℝ≥0∞} (hGm : Measurable G)
    (hG : ∀ᵐ a ∂P, transportCost (fun x y : ℝ => edist x y ^ 2) (μ a) θ ≤ G a) :
    ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2) (μ p.1) (μ p.2) ∂(P.prod P) ≤
      4 * ∫⁻ a, G a ∂P := by
  have hprod_ae : ∀ᵐ p ∂(P.prod P),
      transportCost (fun x y : ℝ => edist x y ^ 2) (μ p.1) θ ≤ G p.1 ∧
      transportCost (fun x y : ℝ => edist x y ^ 2) (μ p.2) θ ≤ G p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hG).and (Measure.quasiMeasurePreserving_snd.ae hG)
  calc ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2) (μ p.1) (μ p.2) ∂(P.prod P)
      ≤ ∫⁻ p, (2 * G p.1 + 2 * G p.2) ∂(P.prod P) :=
        lintegral_mono_ae (hprod_ae.mono fun p ⟨h1, h2⟩ => by
          rw [← mul_add]
          refine (transportCost_edist_sq_le_two_mul_add (μ p.1) θ (μ p.2)).trans ?_
          rw [transportCost_edist_sq_comm θ]
          exact mul_le_mul_right (add_le_add h1 h2) 2)
    _ = ∫⁻ p, 2 * G p.1 ∂(P.prod P) + ∫⁻ p, 2 * G p.2 ∂(P.prod P) :=
        lintegral_add_left (measurable_const.mul (hGm.comp measurable_fst)) _
    _ = 2 * ∫⁻ p, G p.1 ∂(P.prod P) + 2 * ∫⁻ p, G p.2 ∂(P.prod P) := by
        rw [lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top,
          lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top]
    _ = 2 * ∫⁻ a, G a ∂P + 2 * ∫⁻ a, G a ∂P := by
        have h1 : ∫⁻ p, G p.1 ∂(P.prod P) = ∫⁻ a, G a ∂P := by
          rw [lintegral_prod (fun p => G p.1) (hGm.comp measurable_fst).aemeasurable]
          simp [lintegral_const]
        have h2 : ∫⁻ p, G p.2 ∂(P.prod P) = ∫⁻ a, G a ∂P := by
          rw [lintegral_prod (fun p => G p.2) (hGm.comp measurable_snd).aemeasurable]
          simp [lintegral_const]
        rw [h1, h2]
    _ = 4 * ∫⁻ a, G a ∂P := by rw [← add_mul]; norm_num

/-- Measurability of the pairwise quadratic transport distance between empirical row-ratio
measures. -/
private theorem measurable_transportCost_empirical_rowRatio (N M : ℕ) :
    Measurable (fun p : (Fin N → Fin M → ℝ) × (Fin N → Fin M → ℝ) =>
      transportCost (fun x y : ℝ => edist x y ^ 2)
        (empiricalMeasure (fun i : Fin N => rowRatio[p.1](Finset.univ, Finset.univ, i)))
        (empiricalMeasure (fun i : Fin N => rowRatio[p.2](Finset.univ, Finset.univ, i)))) := by
  have hX : Measurable fun (a : Fin N → Fin M → ℝ) (i : Fin N) => rowRatio[a](univ, univ, i) :=
    measurable_pi_iff.2 (measurable_rowRatio univ univ)
  have hc : Measurable (Function.uncurry fun x y : ℝ => edist x y ^ 2) :=
    measurable_edist.pow_const 2
  simpa only using measurable_prod_transportCost_empiricalMeasure hc hX hX

/-- Shared envelope-to-limsup step for Propositions 7.5.9 and 7.5.10: if eventually a.e.
`Δ(μ N a, θ N) ≤ G N a` for a measurable envelope `G N` with
`∫⁻ G N ≤ c + K * (∫⁻ g N + C * J N)` where `∫⁻ g N → 0`, then
`limsup E Δ(μ N, θ N) ≤ K C limsup J + c` and `limsup E Δ(μ N, μ N~) ≤ 4 K C limsup J + 4 c`. -/
private theorem limsup_lintegral_transportCost_and_prod_le_of_envelope
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {μ : ∀ N, Ω N → Measure ℝ} {θ : ℕ → Measure ℝ}
    (hθ_fin : ∀ᶠ N in atTop, IsFiniteMeasure (θ N))
    {G g : ∀ N, Ω N → ℝ≥0∞} (hGm : ∀ N, Measurable (G N))
    {J : ℕ → ℝ≥0∞} {c K C : ℝ≥0∞} (hK : K ≠ ⊤) (hC : C ≠ ⊤)
    (hG_ge : ∀ᶠ N in atTop, ∀ᵐ a ∂(P N),
      transportCost (fun x y : ℝ => edist x y ^ 2) (μ N a) (θ N) ≤ G N a)
    (hG_int : ∀ᶠ N in atTop,
      ∫⁻ a, G N a ∂(P N) ≤ c + K * (∫⁻ a, g N a ∂(P N) + C * J N))
    (hglim : Tendsto (fun N => ∫⁻ a, g N a ∂(P N)) atTop (𝓝 0)) :
    limsup (fun N => ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2) (μ N a) (θ N) ∂(P N))
        atTop ≤ (K * C) * limsup J atTop + c ∧
    limsup (fun N => ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2) (μ N p.1) (μ N p.2)
        ∂((P N).prod (P N))) atTop ≤
      (4 * (K * C)) * limsup J atTop + 4 * c := by
  have h1 : ∀ᶠ N in atTop,
      ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2) (μ N a) (θ N) ∂(P N) ≤
        c + K * (∫⁻ a, g N a ∂(P N) + C * J N) := by
    filter_upwards [hG_ge, hG_int] with _ hge hint
    exact (lintegral_mono_ae hge).trans hint
  have h2 : ∀ᶠ N in atTop,
      ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2) (μ N p.1) (μ N p.2)
          ∂((P N).prod (P N)) ≤
        4 * c + (4 * K) * (∫⁻ a, g N a ∂(P N) + C * J N) := by
    filter_upwards [hθ_fin, hG_ge, hG_int] with N hfin hge hint
    calc ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2) (μ N p.1) (μ N p.2)
            ∂((P N).prod (P N))
        ≤ 4 * ∫⁻ a, G N a ∂(P N) :=
          lintegral_prod_transportCost_le_four_mul_of_ae_le (hGm N) hge
      _ ≤ 4 * (c + K * (∫⁻ a, g N a ∂(P N) + C * J N)) := mul_le_mul_right hint 4
      _ = 4 * c + (4 * K) * (∫⁻ a, g N a ∂(P N) + C * J N) := by rw [mul_add, mul_assoc]
  have hlim_sum : limsup (fun N => ∫⁻ a, g N a ∂(P N) + C * J N) atTop ≤ C * limsup J atTop := by
    have hadd := ENNReal.limsup_add_le' (f := atTop) (fun N => ∫⁻ a, g N a ∂(P N))
      (fun N => C * J N)
    rw [hglim.limsup_eq, zero_add] at hadd
    exact hadd.trans (ENNReal.limsup_const_mul_of_ne_top hC).le
  have hstep : ∀ (u : ℕ → ℝ≥0∞) (c' K' : ℝ≥0∞), K' ≠ ⊤ →
      (∀ᶠ N in atTop, u N ≤ c' + K' * (∫⁻ a, g N a ∂(P N) + C * J N)) →
      limsup u atTop ≤ (K' * C) * limsup J atTop + c' := fun u c' K' hK' hu => by
    have ha := limsup_le_limsup hu (by isBoundedDefault) (by isBoundedDefault)
    have hb := ENNReal.limsup_add_le' (f := atTop) (fun _ => c')
      (fun N => K' * (∫⁻ a, g N a ∂(P N) + C * J N))
    have hc := (ENNReal.limsup_const_mul_of_ne_top hK').le.trans (mul_le_mul_right hlim_sum K')
    refine (ha.trans hb).trans ?_
    rw [limsup_const, add_comm, mul_assoc]
    exact add_le_add hc le_rfl
  exact ⟨hstep _ c K hK h1, (hstep _ (4 * c) (4 * K) (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hK)
    h2).trans_eq (by rw [mul_assoc 4 K C])⟩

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
  have h_env_meas : ∀ N, Measurable (h_env N) := fun N =>
    measurable_const.mul (measurable_transportCost_empirical_rowRatio N (M N)).lintegral_prod_right'
  have h_env_int : ∀ N, ∫⁻ a, h_env N a ∂(P N) = ENNReal.ofReal (2 / β ^ 2) *
      ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2) (ν N p.1) (ν N p.2)
        ∂((P N).prod (P N)) := fun N => by
    have hΔ := measurable_transportCost_empirical_rowRatio N (M N)
    dsimp only [h_env]
    rw [lintegral_const_mul _ hΔ.lintegral_prod_right', lintegral_prod _ hΔ.aemeasurable]
  -- Pointwise a.e. merged Lemmas 7.5.7 + 7.5.8
  have h7578_ae : ∀ᶠ N : ℕ in atTop, ∀ᵐ a ∂(P N),
      transportCost (fun x y : ℝ => edist x y ^ 2) (μbar N a) (μ' N) ≤ h_env N a := by
    filter_upwards [eventually_natFloor_mul_one_add_sizes hα hβ0] with N ⟨hγ, hN2, _⟩
    have hγ0 : 0 ≤ β * (N : ℝ) := by linarith
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 (by omega)
    let X : (Fin N → Fin (M N) → ℝ) → Fin N → ℝ :=
      fun a i => rowRatio[a](Finset.univ, Finset.univ, i)
    let F : (Fin N → ℝ) → (Fin N → ℝ) → ℝ := fun c w => (1 + ∑ k : Fin N, c k * w k)⁻¹
    have hX : Measurable X := measurable_pi_iff.2 (measurable_rowRatio univ univ)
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
      filter_upwards [ae_forall_forall_pos_weightMatrixLaw hγ0] with a ha k
      exact rowRatio_nonneg ha univ univ k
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
  -- Build the measurable envelope `G N a = 2 * (g N a + h_env N a) ≥ Δ(μ N a, μ' N)` a.e.
  obtain ⟨g, hgm, hgle, hglim⟩ := exists_measurable_ge_empirical_u_bar hα hβ0 hβ hβ2
  let G (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : ℝ≥0∞ := 2 * (g N a + h_env N a)
  have hGm : ∀ N, Measurable (G N) := fun N => measurable_const.mul ((hgm N).add (h_env_meas N))
  have hG_ge : ∀ᶠ N in atTop, ∀ᵐ a ∂(P N),
      transportCost (fun x y : ℝ => edist x y ^ 2) (μ N a) (μ' N) ≤ G N a := by
    filter_upwards [hgle, h7578_ae] with N hgN hhN
    filter_upwards [hgN, hhN] with a hga hha
    have hμbar_fin : IsFiniteMeasure (μbar N a) := inferInstance
    exact (transportCost_edist_sq_le_two_mul_add (μ N a) (μbar N a) (μ' N)).trans
      (mul_le_mul_right (add_le_add hga hha) 2)
  have hμ'_fin : ∀ᶠ N in atTop, IsFiniteMeasure (μ' N) := Eventually.of_forall fun N => by
    exact inferInstance
  have hG_int : ∀ᶠ N in atTop, ∫⁻ a, G N a ∂(P N) ≤
      0 + 2 * (∫⁻ a, g N a ∂(P N) + ENNReal.ofReal (2 / β ^ 2) *
        ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2) (ν N p.1) (ν N p.2)
          ∂((P N).prod (P N))) := Eventually.of_forall fun N => by
    dsimp only [G]
    rw [zero_add, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left (hgm N),
      h_env_int]
  have : ∀ N, IsProbabilityMeasure (P N) := fun N => inferInstance
  have ⟨h1, h2⟩ := limsup_lintegral_transportCost_and_prod_le_of_envelope (P := P) (μ := μ)
    (θ := μ') hμ'_fin hGm ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top hG_ge hG_int hglim
  have hc1 : (2 : ℝ≥0∞) * ENNReal.ofReal (2 / β ^ 2) = ENNReal.ofReal (4 / β ^ 2) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]; congr 1; ring
  have hc2 : (4 : ℝ≥0∞) * (2 * ENNReal.ofReal (2 / β ^ 2)) = ENNReal.ofReal (16 / β ^ 2) := by
    rw [hc1, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  exact ⟨by simpa [hc1] using h1, by simpa [hc2] using h2⟩

/-- If `a ≤ B + c / b²` for every `b > 0`, then `a ≤ B`. -/
private theorem le_of_forall_pos_le_add_ofReal_div_sq {a B : ℝ≥0∞} {c : ℝ}
    (h : ∀ b : ℝ, 0 < b → a ≤ B + ENNReal.ofReal (c / b ^ 2)) : a ≤ B := by
  have hlim := (ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := c)).div_atTop
    (tendsto_pow_atTop (α := ℝ) two_ne_zero))).const_add B
  rw [ENNReal.ofReal_zero, add_zero] at hlim
  exact ge_of_tendsto hlim ((eventually_gt_atTop 0).mono h)

/-- Average fourth-moment bound for the empirical row ratios `w_{N, M}(i)` under uniform costs. -/
private theorem lintegral_avg_pow_four_cavityW_le_uniformCost {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    {N M : ℕ} (hN1 : 1 ≤ N) (hγ : 1 ≤ β * (N : ℝ))
    (hs : α * (N : ℝ) / 2 + 2 ≤ (M - N : ℕ)) (hγs : 24 * (β * (N : ℝ)) ≤ α * (N : ℝ) / 2) :
    ∫⁻ a, ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
        ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ, i) ^ 4))
        ∂weightMatrixLaw[Fin N, Fin M, β * N] ≤
      ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hmeas_i : ∀ i : Fin N, Measurable (fun a : Fin N → Fin M → ℝ =>
      ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ, i) ^ 4)) := fun i =>
    (((measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)).pow_const 4).ennreal_ofReal
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (by omega))),
    lintegral_finsetSum Finset.univ fun i _ => hmeas_i i]
  have h4 : ∀ i : Fin N, ∫⁻ a, ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ, i) ^ 4)
      ∂weightMatrixLaw[Fin N, Fin M, β * N] ≤
      ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) := fun i => by
    have hs' : α * (N : ℝ) / 2 ≤ ((Finset.univ : Finset (Fin M)).card -
        ((Finset.univ : Finset (Fin N)).erase i).card : ℕ) := by
      simp only [Finset.card_univ, Fintype.card_fin, card_erase_of_mem (Finset.mem_univ i)]
      have hle : (M - N : ℕ) ≤ (M - (N - 1) : ℕ) := by omega
      exact (by linarith : α * (N : ℝ) / 2 ≤ α * (N : ℝ) / 2 + 2).trans
        (hs.trans (Nat.cast_le.2 hle))
    have hbd := lintegral_ofReal_pow_four_cavityW_le_uniformCost
      (ι := Fin N) (κ := Fin M) (S := Finset.univ) (T := Finset.univ) (i := i)
      hγ (Finset.mem_univ i) hs' (by linarith)
    refine hbd.trans_eq ?_
    congr 1; field_simp; ring
  calc (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
          ∫⁻ a, ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ, i) ^ 4)
            ∂weightMatrixLaw[Fin N, Fin M, β * N]
      ≤ (N : ℝ≥0∞)⁻¹ * ∑ _i : Fin N, ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) := by
        gcongr with i; exact h4 i
    _ = ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) := by
        rw [sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (by omega)) (ENNReal.natCast_ne_top N),
          one_mul]

/-- Truncation error bound for the auxiliary row-ratio law `ν'_N` (Talagrand (7.80)). -/
private theorem transportCost_edist_sq_nuPrime_map_min_le {α β b : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hb : 0 < b) {N M : ℕ} (hγ : 1 ≤ β * (N : ℝ))
    (hs : α * (N : ℝ) / 2 + 2 ≤ (M - N : ℕ)) (hγs : 24 * (β * (N : ℝ)) ≤ α * (N : ℝ) / 2) :
    let P := weightMatrixLaw[Fin N, Fin M, β * N]
    let Q := Measure.pi fun _ : Fin M => weightLaw[β * N]
    let ν' : Measure ℝ :=
      (P.prod Q).map (fun p =>
        (∑ j : Fin M, p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹)
    transportCost (fun x y : ℝ => edist x y ^ 2) ν' (ν'.map (min · b)) ≤
      ENNReal.ofReal ((2 * (4 * exp 1 * β / α) ^ 4) / b ^ 2) := by
  intro P Q ν'
  have hγ0 : 0 < β * (N : ℝ) := zero_lt_one.trans_le hγ
  have hNpos : (0 : ℝ) < N := by
    by_contra! h
    have hN0 : (N : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg N)
    rw [hN0, mul_zero] at hγ; linarith
  refine (transportCost_edist_sq_map_min_le ν' hb).trans ?_
  have hm_map : Measurable (fun p : (Fin N → Fin M → ℝ) × (Fin M → ℝ) =>
      (∑ j : Fin M, p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹) :=
    (Finset.measurable_sum Finset.univ fun j _ =>
      ((measurable_pi_apply j).comp measurable_snd).mul
        (((measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)).comp
          measurable_fst)).inv
  have hint_ν' : ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂ν' ≤
      ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) := by
    dsimp only [ν']
    have hpow4 : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ 4)) :=
      (measurable_id.pow_const 4).ennreal_ofReal
    let f4 : (Fin N → Fin M → ℝ) × (Fin M → ℝ) → ℝ≥0∞ := fun p =>
      ENNReal.ofReal (((∑ j : Fin M, p.2 j *
        colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹) ^ 4)
    have hf4 : Measurable f4 := hpow4.comp hm_map
    rw [lintegral_map hpow4 hm_map, lintegral_prod f4 hf4.aemeasurable]
    have hae := ae_forall_forall_pos_weightMatrixLaw (ι := Fin N) (κ := Fin M) hγ0.le
    have h01 : ∀ᵐ t ∂weightLaw[β * (N : ℝ)], t ∈ Set.Icc (0 : ℝ) 1 :=
      (ae_map_exp_neg_mul hγ0.le).mono fun _ ht => Set.Ioc_subset_Icc_self ht
    have hinner : ∀ᵐ a ∂P,
        ∫⁻ r, ENNReal.ofReal (((∑ j : Fin M, r j *
          colRatio[a](Finset.univ, Finset.univ, j))⁻¹) ^ 4)
          ∂Q ≤ ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) := by
      filter_upwards [hae] with a ha
      let u : Fin M → ℝ := fun j => colRatio[a](Finset.univ, Finset.univ, j)
      have ha0 : ∀ x ∈ (Finset.univ : Finset (Fin N)),
          ∀ y ∈ (Finset.univ : Finset (Fin M)), 0 ≤ a x y := fun x _ y _ => (ha x y).le
      have hMN : N ≤ M := by
        by_contra! h
        have hz : M - N = 0 := Nat.sub_eq_zero_of_le h.le
        rw [hz, Nat.cast_zero] at hs; linarith
      have hZ : Z[a]((Finset.univ : Finset (Fin N)), (Finset.univ : Finset (Fin M))) ≠ 0 :=
        (Finset.embeddingSum_pos (fun x _ y _ => ha x y) (by simpa using hMN)).ne'
      have hsum_u : ∑ j : Fin M, u j = (M - N : ℕ) := by
        simpa [u, Finset.card_univ, Fintype.card_fin] using sum_embeddingSum_erase_div a hZ
      have hθs : 8 ≤ (2 * (β * (N : ℝ)))⁻¹ * (α * (N : ℝ) / 2) := by
        rw [← div_eq_inv_mul]; exact (le_div_iff₀ (by positivity)).2 (by linarith)
      have ⟨hpos, hint4, hle4⟩ := integral_rpow_neg_sum_mul_pi_le h01 (by positivity)
        (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht)
        (v := u) (fun j => embeddingSum_erase_div_nonneg ha0)
        (fun j => embeddingSum_erase_div_le_one ha0)
        (s := α * (N : ℝ) / 2) (by rw [hsum_u]; linarith) (q := 4) (by norm_num) (by linarith)
      have hEq_ae : ∀ᵐ r ∂Q,
          ENNReal.ofReal (((∑ j : Fin M, r j * u j)⁻¹) ^ 4) =
          ENNReal.ofReal ((∑ j : Fin M, u j * r j) ^ (-(4 : ℝ))) := by
        filter_upwards [ae_forall_mem_Icc_pi (ι := Fin M) h01] with r hr
        congr 1
        have hcomm : ∑ j : Fin M, r j * u j = ∑ j : Fin M, u j * r j :=
          sum_congr rfl fun j _ => mul_comm _ _
        have hnn : 0 ≤ ∑ j : Fin M, u j * r j :=
          sum_nonneg fun j _ => mul_nonneg (embeddingSum_erase_div_nonneg ha0) (hr j).1
        rw [hcomm, rpow_neg hnn, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast, inv_pow]
      rw [lintegral_congr_ae hEq_ae,
        ← ofReal_integral_eq_lintegral_ofReal hint4 (hpos.mono fun r hr => rpow_nonneg hr.le _)]
      refine ENNReal.ofReal_le_ofReal (hle4.trans_eq ?_)
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
      congr 2; field_simp; ring
    calc ∫⁻ a, ∫⁻ r, ENNReal.ofReal (((∑ j, r j *
          colRatio[a](Finset.univ, Finset.univ, j))⁻¹) ^ 4) ∂Q ∂P
        ≤ ∫⁻ _a, ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) ∂P := lintegral_mono_ae hinner
      _ = ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) := by simp
  calc (∫⁻ x, ENNReal.ofReal (x ^ 4) ∂ν') / ENNReal.ofReal (b ^ 2)
      ≤ ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) / ENNReal.ofReal (b ^ 2) :=
        ENNReal.div_le_div_right hint_ν' _
    _ = ENNReal.ofReal ((2 * (4 * exp 1 * β / α) ^ 4) / b ^ 2) :=
        (ENNReal.ofReal_div_of_pos (by positivity)).symm

/-- Measurability of the pairwise quadratic transport distance between empirical column-ratio
measures. -/
private theorem measurable_transportCost_empirical_colRatio (N M : ℕ) :
    Measurable (fun p : (Fin N → Fin M → ℝ) × (Fin N → Fin M → ℝ) =>
      transportCost (fun x y : ℝ => edist x y ^ 2)
        (empiricalMeasure (fun j : Fin M => colRatio[p.1](Finset.univ, Finset.univ, j)))
        (empiricalMeasure (fun j : Fin M => colRatio[p.2](Finset.univ, Finset.univ, j)))) := by
  have hX : Measurable fun (a : Fin N → Fin M → ℝ) (j : Fin M) => colRatio[a](univ, univ, j) :=
    measurable_pi_iff.2 (measurable_colRatio univ univ)
  have hc : Measurable (Function.uncurry fun x y : ℝ => edist x y ^ 2) :=
    measurable_edist.pow_const 2
  simpa only using measurable_prod_transportCost_empiricalMeasure hc hX hX

/-- Pointwise a.e. Lemma 7.5.12 for the truncated row-ratio laws `ν̄_{N, b}` and `ν'_{N, b}`. -/
private theorem ae_transportCost_edist_sq_nuBar_trunc_le {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (b : ℝ) {N M : ℕ} (hN1 : 1 ≤ N) (hM1 : 1 ≤ M) (hM_le : (M : ℝ) ≤ (N : ℝ) * (1 + α))
    (hγ : 1 ≤ β * (N : ℝ)) (hs : α * (N : ℝ) / 2 + 2 ≤ (M - N : ℕ))
    (hγs : 24 * (β * (N : ℝ)) ≤ α * (N : ℝ) / 2) :
    let P := weightMatrixLaw[Fin N, Fin M, β * N]
    let Q := Measure.pi fun _ : Fin M => weightLaw[β * N]
    let μ (a : Fin N → Fin M → ℝ) : Measure ℝ :=
      empiricalMeasure (fun j : Fin M => colRatio[a](Finset.univ, Finset.univ, j))
    let Cν : ℝ :=
      2 * (2 * exp 1) ^ 4 * (1 + α) * β ^ 3 / (α / 2) ^ 4 +
      80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 4 / (α / 2) ^ 6
    ∀ᵐ a ∂P,
      transportCost (fun x y : ℝ => edist x y ^ 2)
        (Q.map (fun r =>
          min ((∑ j : Fin M, r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹) b))
        ((P.prod Q).map (fun p =>
          min ((∑ j : Fin M, p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹) b)) ≤
      ENNReal.ofReal Cν *
        ∫⁻ a', transportCost (fun x y : ℝ => edist x y ^ 2) (μ a) (μ a') ∂P := by
  intro P Q μ Cν
  have hγ0 : 0 < β * (N : ℝ) := zero_lt_one.trans_le hγ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.1 (by omega)
  let X : (Fin N → Fin M → ℝ) → Fin M → ℝ :=
    fun a j => colRatio[a](Finset.univ, Finset.univ, j)
  let F : (Fin M → ℝ) → (Fin M → ℝ) → ℝ := fun
    r u => min ((∑ j : Fin M, r j * u j)⁻¹) b
  have hX : Measurable X := measurable_pi_iff.2 fun j =>
    (measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)
  have hF : Measurable (Function.uncurry F) :=
    ((Finset.measurable_sum Finset.univ fun j _ =>
      ((measurable_pi_apply j).comp measurable_fst).mul
        ((measurable_pi_apply j).comp measurable_snd)).inv).min measurable_const
  have hperm : ∀ (τ : Equiv.Perm (Fin M)) (r u : Fin M → ℝ),
      F (r ∘ τ) u = F r (u ∘ τ.symm) := fun τ r u => by
    dsimp only [F]; congr 2; exact Fintype.sum_equiv τ _ _ fun j => by simp
  let A : Set (Fin M → ℝ) :=
    {u | (∀ j, u j ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ j, u j = (M - N : ℕ)}
  have hAperm : ∀ (τ : Equiv.Perm (Fin M)) {u : Fin M → ℝ}, u ∈ A → u ∘ τ ∈ A :=
    fun τ u ⟨hu01, husum⟩ => ⟨fun j => hu01 (τ j),
      (Fintype.sum_equiv τ _ _ fun _ => rfl).trans husum⟩
  have hXA : ∀ᵐ a ∂P, X a ∈ A := by
    have hae := ae_forall_forall_pos_weightMatrixLaw (ι := Fin N) (κ := Fin M) hγ0.le
    have hMN : N ≤ M := by
      by_contra! h
      have hz : M - N = 0 := Nat.sub_eq_zero_of_le h.le
      rw [hz, Nat.cast_zero] at hs; linarith
    filter_upwards [hae] with a ha
    have ha0 : ∀ x ∈ (Finset.univ : Finset (Fin N)),
        ∀ y ∈ (Finset.univ : Finset (Fin M)), 0 ≤ a x y := fun x _ y _ => (ha x y).le
    have hZ : Z[a]((Finset.univ : Finset (Fin N)), (Finset.univ : Finset (Fin M))) ≠ 0 :=
      (Finset.embeddingSum_pos (fun x _ y _ => ha x y) (by simpa using hMN)).ne'
    exact ⟨fun j => ⟨embeddingSum_erase_div_nonneg ha0, embeddingSum_erase_div_le_one ha0⟩,
      by simpa [X, Finset.card_univ, Fintype.card_fin] using sum_embeddingSum_erase_div a hZ⟩
  have hC : ∀ u ∈ A, ∀ u' ∈ A,
      ∫⁻ r, edist (F r u) (F r u') ^ 2 ∂Q ≤
        ENNReal.ofReal Cν *
          ((Fintype.card (Fin M) : ℝ≥0∞)⁻¹ * ∑ j : Fin M, edist (u j) (u' j) ^ 2) := by
    intro u ⟨hu01, husum⟩ u' ⟨hu'01, hu'sum⟩
    have hmin_le : ∀ r, edist (F r u) (F r u') ^ 2 ≤
        edist ((∑ j : Fin M, r j * u j)⁻¹) ((∑ j : Fin M, r j * u' j)⁻¹) ^ 2 := fun r => by
      dsimp only [F]
      gcongr
      simpa only [ENNReal.coe_one, one_mul, id] using
        (LipschitzWith.id.min_const b).edist_le_mul _ _
    refine (lintegral_mono hmin_le).trans ?_
    have h7511 := lintegral_edist_sq_inv_sum_le_uniformCost (κ := Fin M)
      (γ := β * (N : ℝ)) (s := α * (N : ℝ) / 2) hγ hγs hu01 hu'01
      (husum.trans hu'sum.symm) (husum ▸ hs)
    refine h7511.trans ?_
    gcongr
    rw [Fintype.card_fin]
    have h1 : 2 * (2 * exp 1) ^ 4 * (M : ℝ) * (β * (N : ℝ)) ^ 3 / (α * (N : ℝ) / 2) ^ 4 ≤
        2 * (2 * exp 1) ^ 4 * (1 + α) * β ^ 3 / (α / 2) ^ 4 := by
      have heq : 2 * (2 * exp 1) ^ 4 * ((N : ℝ) * (1 + α)) * (β * (N : ℝ)) ^ 3 /
          (α * (N : ℝ) / 2) ^ 4 =
          2 * (2 * exp 1) ^ 4 * (1 + α) * β ^ 3 / (α / 2) ^ 4 := by field_simp
      rw [← heq]; gcongr
    have h2 : 80 * (2 * exp 1) ^ 6 * (M : ℝ) ^ 2 * (β * (N : ℝ)) ^ 4 / (α * (N : ℝ) / 2) ^ 6 ≤
        80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 4 / (α / 2) ^ 6 := by
      have heq : 80 * (2 * exp 1) ^ 6 * ((N : ℝ) * (1 + α)) ^ 2 * (β * (N : ℝ)) ^ 4 /
          (α * (N : ℝ) / 2) ^ 6 =
          80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 4 / (α / 2) ^ 6 := by field_simp
      rw [← heq]; gcongr
    exact add_le_add h1 h2
  exact ae_transportCost_edist_sq_map_le_of_perm_invariant P weightLaw[β * (N : ℝ)]
    X hX F hF hperm hAperm hXA hC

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
  let M4 : ℝ := 2 * (4 * exp 1 * β / α) ^ 4
  have hM4_nn : 0 ≤ M4 := by dsimp only [M4]; positivity
  have hN_ev : ∀ᶠ N : ℕ in atTop,
      1 ≤ β * (N : ℝ) ∧ 1 ≤ N ∧ 1 ≤ M N ∧
      α * (N : ℝ) / 2 + 2 ≤ (M N - N : ℕ) ∧
      24 * (β * (N : ℝ)) ≤ α * (N : ℝ) / 2 := by
    dsimp only [M]
    filter_upwards [eventually_natFloor_mul_one_add_sizes hα hβ0] with N ⟨hγ, hN2, hMN, _, hs, _⟩
    exact ⟨hγ, by omega, by omega, by linarith, twentyfour_mul_natCast_le hα hβ N⟩
  let h_env (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal Cν *
      ∫⁻ a', transportCost (fun x y : ℝ => edist x y ^ 2) (μ N a) (μ N a') ∂(P N)
  have h_env_meas : ∀ N, Measurable (h_env N) := fun N =>
    measurable_const.mul (measurable_transportCost_empirical_colRatio N (M N)).lintegral_prod_right'
  have h_env_int : ∀ N, ∫⁻ a, h_env N a ∂(P N) = ENNReal.ofReal Cν *
      ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2) (μ N p.1) (μ N p.2)
        ∂((P N).prod (P N)) := fun N => by
    have hΔ := measurable_transportCost_empirical_colRatio N (M N)
    dsimp only [h_env]
    rw [lintegral_const_mul _ hΔ.lintegral_prod_right', lintegral_prod _ hΔ.aemeasurable]
  -- For every b > 0, construct one measurable envelope `G N a` dominating `Δ(ν N a, ν' N)` a.e.
  -- with `∫⁻ G ≤ 6 M4 / b² + 8 (∫⁻ g + ∫⁻ h_env)`. Both parts of Proposition 7.5.10 follow.
  have hbounds_b : ∀ b : ℝ, 0 < b →
      limsup (fun N => ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2) (ν N a) (ν' N) ∂(P N))
          atTop ≤
        ENNReal.ofReal (8 * Cν) *
          limsup (fun N => ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2)
            (μ N p.1) (μ N p.2) ∂((P N).prod (P N))) atTop +
        ENNReal.ofReal (6 * M4 / b ^ 2) ∧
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
    have hν'_fin : ∀ᶠ N in atTop, IsFiniteMeasure (ν' N) := Eventually.of_forall fun N => by
      exact inferInstance
    have hG_ge : ∀ᶠ N in atTop, ∀ᵐ a ∂(P N),
        transportCost (fun x y : ℝ => edist x y ^ 2) (ν N a) (ν' N) ≤ G N a := by
      filter_upwards [hN_ev, hgle] with N ⟨hγ, hN1, hM1, hs, hγs⟩ hgb
      have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 (by omega)
      have htν' := transportCost_edist_sq_nuPrime_map_min_le hα hβ0 hb hγ hs hγs
      have h7512 := ae_transportCost_edist_sq_nuBar_trunc_le hα hβ0 b hN1 hM1
        (Nat.floor_le (by positivity)) hγ hs hγs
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
        dsimp only [ν'b, ν']; rw [Measure.map_map hmin_meas (by fun_prop)]; rfl
      have hν'b_fin : IsFiniteMeasure ν'b := inferInstance
      filter_upwards [hgb, h7512] with a hga hha
      have : IsFiniteMeasure (νb a) := by rw [hνb_eq a]; infer_instance
      have : IsFiniteMeasure (νbarb a) := inferInstance
      have hL_ge : transportCost (fun x y : ℝ => edist x y ^ 2) (ν N a) (νb a) ≤ L N a := by
        refine (transportCost_edist_sq_map_min_le (ν N a) hb).trans_eq ?_
        congr 1; dsimp only [ν]; rw [lintegral_empiricalMeasure, Fintype.card_fin]
      have h3' : transportCost (fun x y : ℝ => edist x y ^ 2) (νb a) ν'b ≤
          2 * (g N a + h_env N a) := by
        have h3 := transportCost_edist_sq_le_two_mul_add (νb a) (νbarb a) ν'b
        rw [hνb_eq a, hν'b_eq] at h3 ⊢
        exact h3.trans (mul_le_mul_right (add_le_add hga hha) 2)
      have h2' : transportCost (fun x y : ℝ => edist x y ^ 2) (νb a) (ν' N) ≤
          2 * (2 * (g N a + h_env N a) + ENNReal.ofReal (M4 / b ^ 2)) := by
        refine (transportCost_edist_sq_le_two_mul_add (νb a) ν'b (ν' N)).trans
          (mul_le_mul_right (add_le_add h3' ?_) 2)
        rw [transportCost_edist_sq_comm]; exact htν'
      refine (transportCost_edist_sq_le_two_mul_add (ν N a) (νb a) (ν' N)).trans
        ((mul_le_mul_right (add_le_add hL_ge h2') 2).trans_eq ?_)
      dsimp only [G]; ring
    have hG_int : ∀ᶠ N in atTop, ∫⁻ a, G N a ∂(P N) ≤
        ENNReal.ofReal (6 * M4 / b ^ 2) +
          8 * (∫⁻ a, g N a ∂(P N) + ENNReal.ofReal Cν *
            ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2) (μ N p.1) (μ N p.2)
              ∂((P N).prod (P N))) := by
      filter_upwards [hN_ev] with N ⟨hγ, hN1, _, hs, hγs⟩
      have hL_int : ∫⁻ a, L N a ∂(P N) ≤ ENNReal.ofReal (M4 / b ^ 2) := by
        have hdiv : ∀ x : ℝ≥0∞, x / ENNReal.ofReal (b ^ 2) = (ENNReal.ofReal (b ^ 2))⁻¹ * x :=
          fun x => by rw [div_eq_mul_inv, mul_comm]
        dsimp only [L]; simp_rw [hdiv]
        rw [lintegral_const_mul' _ _
            (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by positivity)).ne')]
        calc (ENNReal.ofReal (b ^ 2))⁻¹ * ∫⁻ a, ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
                ENNReal.ofReal (rowRatio[a](Finset.univ, Finset.univ, i) ^ 4)) ∂(P N)
            ≤ (ENNReal.ofReal (b ^ 2))⁻¹ * ENNReal.ofReal M4 :=
              mul_le_mul_right (lintegral_avg_pow_four_cavityW_le_uniformCost hα hβ0 hN1 hγ hs hγs)
                _
          _ = ENNReal.ofReal (M4 / b ^ 2) := by
              rw [mul_comm, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (by positivity)]
      dsimp only [G]
      have h2L : Measurable (fun a : Fin N → Fin (M N) → ℝ => 2 * L N a) :=
        measurable_const.mul (hLm N)
      have h8g : Measurable (fun a : Fin N → Fin (M N) → ℝ => 8 * g N a) :=
        measurable_const.mul (hgm N)
      rw [lintegral_add_left h2L, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
        lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_add_left h8g, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, h_env_int]
      calc 2 * ∫⁻ a, L N a ∂(P N) + (4 * ENNReal.ofReal (M4 / b ^ 2) +
              (8 * ∫⁻ a, g N a ∂(P N) + 8 * (ENNReal.ofReal Cν *
                ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2) (μ N p.1) (μ N p.2)
                  ∂((P N).prod (P N)))))
          ≤ 2 * ENNReal.ofReal (M4 / b ^ 2) + (4 * ENNReal.ofReal (M4 / b ^ 2) +
              (8 * ∫⁻ a, g N a ∂(P N) + 8 * (ENNReal.ofReal Cν *
                ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2) (μ N p.1) (μ N p.2)
                  ∂((P N).prod (P N))))) := by gcongr
        _ = ENNReal.ofReal (6 * M4 / b ^ 2) +
              8 * (∫⁻ a, g N a ∂(P N) + ENNReal.ofReal Cν *
                ∫⁻ p, transportCost (fun x y : ℝ => edist x y ^ 2) (μ N p.1) (μ N p.2)
                  ∂((P N).prod (P N))) := by
            rw [← add_assoc, ← add_mul, show (2 : ℝ≥0∞) + 4 = ENNReal.ofReal 6 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num), mul_div_assoc', mul_add]
    have : ∀ N, IsProbabilityMeasure (P N) := fun N => inferInstance
    have ⟨h1, h2⟩ := limsup_lintegral_transportCost_and_prod_le_of_envelope (P := P) (μ := ν)
      (θ := ν') hν'_fin hGm ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top hG_ge hG_int hglim
    have hc1 : (8 : ℝ≥0∞) * ENNReal.ofReal Cν = ENNReal.ofReal (8 * Cν) := by
      rw [← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by positivity)]
    have hc2 : (4 : ℝ≥0∞) * (8 * ENNReal.ofReal Cν) = ENNReal.ofReal (32 * Cν) := by
      rw [hc1, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have hc3 : (4 : ℝ≥0∞) * ENNReal.ofReal (6 * M4 / b ^ 2) = ENNReal.ofReal (24 * M4 / b ^ 2) := by
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    rw [hc1] at h1
    rw [hc2, hc3] at h2
    exact ⟨h1, h2⟩
  exact ⟨le_of_forall_pos_le_add_ofReal_div_sq (fun b hb => (hbounds_b b hb).1),
    le_of_forall_pos_le_add_ofReal_div_sq (fun b hb => (hbounds_b b hb).2)⟩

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
      have hM1 : 1 ≤ M N := Nat.le_floor (by
        push_cast; nlinarith [(Nat.one_le_cast (α := ℝ)).2 hN, mul_pos (Nat.cast_pos.2 hN) hα])
      have : Nonempty (Fin (M N)) := ⟨⟨0, hM1⟩⟩
      have hae : ∀ᵐ a ∂P N, ∀ᵐ x ∂μ N a, x ∈ Set.Icc (0 : ℝ) 1 := by
        filter_upwards [ae_forall_forall_pos_weightMatrixLaw hγ0] with a ha
        exact ae_empiricalMeasure_mem measurableSet_Icc fun j => colRatio_mem_Icc ha univ univ j
      have hpt : ∀ᵐ p ∂((P N).prod (P N)),
          transportCost (fun x y : ℝ => edist x y ^ 2) (μ N p.1) (μ N p.2) ≤ 1 := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae,
          Measure.quasiMeasurePreserving_snd.ae hae] with p h1 h2
        refine transportCost_le_of_ae_mem h1 h2 fun x hx y hy => pow_le_one₀ zero_le ?_
        rw [edist_dist]
        exact ENNReal.ofReal_le_one.2 (Real.dist_le_of_mem_Icc_01 hx hy)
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
