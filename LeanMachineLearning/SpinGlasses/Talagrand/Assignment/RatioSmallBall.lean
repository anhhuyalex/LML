/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.EmpiricalConcentration
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.LintegralPowJensen
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MapEqOneOfAeMem
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostLog

/-!
# Small-ball bounds for the cavity ratios of the assignment problem (Talagrand, Section 7.6)

The free energy is a sum of expectations of `-log u` and `-log w`, where `u` is a column ratio and
`w` is a row ratio. To pass to the limit in these expectations one needs a bound on the probability
that a ratio is small. The inverse of a ratio is a sum of i.i.d. weights times other ratios, so its
mean is bounded, and Markov's inequality gives `P(u < t) ≤ K t` and `P(w < t) ≤ K t`.

## Main statements

* `SpinGlasses.lintegral_enorm_rowRatio_rpow_le`: moments of order at most `4` of a row ratio.
* `SpinGlasses.measure_colRatio_lt_le_of_slack`, `SpinGlasses.measure_colRatio_lt_le_uniformCost`:
  small-ball bounds for a column ratio.
* `SpinGlasses.measure_Icc_eq_one_and_integrable_log_of_tendsto_transportCost_colRatio`: the limit
  law of the column ratios is carried by `(0, 1]` and has an integrable logarithm.
* `SpinGlasses.measure_rowRatio_lt_le`, `SpinGlasses.measure_rowRatio_lt_le_uniformCost`: small-ball
  bounds for a row ratio.
* `SpinGlasses.tendsto_neg_integral_log_rowRatio_of_tendsto_transportCost`: `-E log w → -∫ log dν`
  if the laws of `w` converge to `ν` in `Δ`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.6.
-/

public section

open TauCeti

open Finset MeasureTheory ProbabilityTheory Real Filter Topology
open scoped EmbeddingSum ENNReal SpinGlasses.Assignment

namespace SpinGlasses

section General

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {γ : ℝ} {S : Finset ι} {T : Finset κ}

/-- **Moments of a row ratio.** If `16 γ ≤ |T| - |S - i|` and `γ ≥ 1`, the moments of order
`p ∈ [0, 4]` of `w(i)` are at most `3`. -/
theorem lintegral_enorm_rowRatio_rpow_le [DecidableEq ι] (hγ : 1 ≤ γ) {i : ι} (hi : i ∈ S)
    (hs : 16 * γ ≤ (T.card - (S.erase i).card : ℕ)) {p : ℝ} (hp0 : 0 ≤ p) (hp4 : p ≤ 4) :
    ∫⁻ a, ‖rowRatio[a](S, T, i)‖ₑ ^ p ∂weightMatrixLaw[ι, κ, γ] ≤ 3 := by
  have h4 := lintegral_ofReal_pow_four_cavityW_le_uniformCost hγ hi hs le_rfl
  have he : 2 * (2 * exp 1 * γ / (16 * γ)) ^ 4 ≤ 2 := by
    have h : 2 * exp 1 * γ / (16 * γ) = exp 1 / 8 := by field_simp; norm_num
    rw [h]
    have h1 : (exp 1 / 8) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) (by linarith [exp_one_lt_d9])
    linarith
  calc _ ≤ 1 + ∫⁻ a, ‖rowRatio[a](S, T, i)‖ₑ ^ (4 : ℝ) ∂weightMatrixLaw[ι, κ, γ] := by
        simpa only [measure_univ] using lintegral_rpow_le_measure_univ_add weightMatrixLaw[ι, κ, γ]
          (fun a => ‖rowRatio[a](S, T, i)‖ₑ) hp0 hp4
    _ = 1 + ∫⁻ a, ENNReal.ofReal (rowRatio[a](S, T, i) ^ 4) ∂weightMatrixLaw[ι, κ, γ] := by
        congr 2 with a
        rw [← Real.eNorm_of_nonneg (by positivity), eNorm_pow, ← ENNReal.rpow_natCast]
        norm_num
    _ ≤ 1 + ENNReal.ofReal 2 := by gcongr; exact h4.trans (ENNReal.ofReal_le_ofReal he)
    _ = 3 := by rw [ENNReal.ofReal_ofNat]; norm_num

/-- The mean of one weight at the scale `γ` is at most `1 / γ`. -/
private lemma lintegral_enorm_weightLaw_le (hγ : 0 < γ) :
    ∫⁻ t, ‖t‖ₑ ∂weightLaw[γ] ≤ ENNReal.ofReal (1 / γ) := by
  have h01 := (ae_map_exp_neg_mul hγ.le).mono fun t ht => (⟨ht.1.le, ht.2⟩ : t ∈ Set.Icc (0 : ℝ) 1)
  rw [lintegral_congr_ae (h01.mono fun t ht => Real.eNorm_of_nonneg ht.1),
    ← ofReal_integral_eq_lintegral_ofReal (f := fun t : ℝ => t)
      (Integrable.of_mem_Icc 0 1 aemeasurable_id h01) (h01.mono fun t ht => ht.1)]
  exact ENNReal.ofReal_le_ofReal (integral_map_exp_neg_mul_le hγ)

/-- If `x` is a row of weights independent of variables `w_k` with `E |w_k| ≤ c`, the mean of
`1 + ∑_{k ∈ S} x_k w_k` is at most `1 + c |S| / γ`. -/
private lemma lintegral_one_add_sum_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hγ : 0 < γ) {w : ι → Ω → ℝ} (hw : ∀ k, Measurable (w k)) {c : ℝ}
    (hc : 0 ≤ c) (hwc : ∀ k ∈ S, ∫⁻ ω, ‖w k ω‖ₑ ∂P ≤ ENNReal.ofReal c) :
    ∫⁻ z, ENNReal.ofReal (1 + ∑ k ∈ S, z.2 k * w k z.1)
        ∂(P.prod (Measure.pi fun _ : ι => weightLaw[γ])) ≤ ENNReal.ofReal (1 + c * S.card / γ) := by
  have hk {k : ι} (hk : k ∈ S) :
      ∫⁻ z, ‖w k z.1‖ₑ * ‖z.2 k‖ₑ ∂(P.prod (Measure.pi fun _ : ι => weightLaw[γ])) ≤
        ENNReal.ofReal (c / γ) := by
    rw [lintegral_prod_mul (f := fun ω => ‖w k ω‖ₑ) (g := fun x : ι → ℝ => ‖x k‖ₑ)
      (hw k).eNorm.aemeasurable (measurable_pi_apply k).eNorm.aemeasurable,
      (measurePreserving_eval (fun _ : ι => weightLaw[γ]) k).lintegral_comp measurable_eNorm,
      ← mul_one_div, ENNReal.ofReal_mul hc]
    exact mul_le_mul' (hwc k hk) (lintegral_enorm_weightLaw_le hγ)
  have hm (k : ι) : Measurable fun z : Ω × (ι → ℝ) => ‖w k z.1‖ₑ * ‖z.2 k‖ₑ :=
    ((hw k).comp measurable_fst).eNorm.mul ((measurable_pi_apply k).comp measurable_snd).eNorm
  calc _ ≤ ∫⁻ z, (1 + ∑ k ∈ S, ‖w k z.1‖ₑ * ‖z.2 k‖ₑ)
          ∂(P.prod (Measure.pi fun _ : ι => weightLaw[γ])) := by
        refine lintegral_mono fun z => (Real.ofReal_le_eNorm _).trans ((eNorm_add_le _ _).trans ?_)
        rw [eNorm_one]
        refine add_le_add le_rfl ((eNorm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => ?_))
        rw [eNorm_mul, mul_comm]
    _ ≤ 1 + ∑ _k ∈ S, ENNReal.ofReal (c / γ) := by
        rw [lintegral_add_left measurable_const, lintegral_one, measure_univ,
          lintegral_finsetSum _ fun k _ => hm k]
        gcongr with k hk'
        exact hk hk'
    _ = ENNReal.ofReal (1 + c * S.card / γ) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_add zero_le_one (by positivity),
          ENNReal.ofReal_one, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 2; ring

/-- **Small-ball bound for a column ratio** (Talagrand, Section 7.6). Let `16 γ ≤ |T| - |S|` and
`γ ≥ 1`. For every column `j ∈ T` and every `t > 0`,
`P(u_{S, T}(j) < t) ≤ (1 + 3 |S| / γ) t`. The ratio has the law of `(1 + ∑ x_k w_k)⁻¹` for a fresh
row `x` of weights and the row ratios `w` of `(S, T - j)`, whose means are at most `3`. -/
theorem measure_colRatio_lt_le_of_slack [DecidableEq κ] (hγ : 1 ≤ γ)
    (hs : 16 * γ ≤ (T.card - S.card : ℕ)) {j : κ} (hj : j ∈ T) {t : ℝ} (ht : 0 < t) :
    weightMatrixLaw[ι, κ, γ] {a | colRatio[a](S, T, j) < t} ≤
      ENNReal.ofReal ((1 + 3 * S.card / γ) * t) := by
  classical
  have hγ0 : 0 < γ := one_pos.trans_le hγ
  have hcard : S.card < T.card := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero] at hs
    linarith
  have hT : (T.erase j).card + 1 = T.card := card_erase_add_one hj
  have hlaw := map_cavityU_insert_eq_map_inv_one_add (ι := ι) (κ := κ) (ρ := weightLaw[γ])
    ((ae_map_exp_neg_mul hγ0.le).mono fun _ h => h.1) (S := S) (T := T.erase j) (notMem_erase j T)
    (by omega)
  rw [insert_erase hj] at hlaw
  have hm : Measurable fun z : (ι → κ → ℝ) × (ι → ℝ) =>
      1 + ∑ k ∈ S, z.2 k * rowRatio[z.1](S, T.erase j, k) :=
    measurable_const.add (Finset.measurable_sum _ fun k _ =>
      ((measurable_pi_apply k).comp measurable_snd).mul
        ((measurable_rowRatio S (T.erase j) k).comp measurable_fst))
  have hpos : ∀ᵐ z ∂(weightMatrixLaw[ι, κ, γ].prod (Measure.pi fun _ : ι => weightLaw[γ])),
      0 < 1 + ∑ k ∈ S, z.2 k * rowRatio[z.1](S, T.erase j, k) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_forall_forall_pos_weightMatrixLaw hγ0.le),
      Measure.quasiMeasurePreserving_snd.ae (ae_forall_pos_pi_weightLaw hγ0.le)] with z hz hx
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun k _ =>
      mul_nonneg (hx k).le (rowRatio_nonneg hz _ _ _))
  calc _ = (weightMatrixLaw[ι, κ, γ].map fun a => colRatio[a](S, T, j)) (Set.Iio t) :=
        (Measure.map_apply (measurable_colRatio S T j) measurableSet_Iio).symm
    _ = _ := by rw [hlaw]; exact Measure.map_apply hm.inv measurableSet_Iio
    _ ≤ ENNReal.ofReal t * _ := measure_inv_lt_le_mul_lintegral hm.aemeasurable hpos ht
    _ ≤ ENNReal.ofReal t * ENNReal.ofReal (1 + 3 * S.card / γ) := by
        gcongr
        refine lintegral_one_add_sum_mul_le hγ0 (fun k => measurable_rowRatio S (T.erase j) k)
          zero_le_three fun k hk => ?_
        have hk' := card_erase_of_mem hk
        simpa only [ENNReal.rpow_one, ENNReal.ofReal_ofNat] using
          lintegral_enorm_rowRatio_rpow_le hγ hk (T := T.erase j) (p := 1)
            (hs.trans (Nat.cast_le.2 (by have := card_pos.2 ⟨k, hk⟩; omega))) zero_le_one
            (by norm_num)
    _ = _ := by rw [← ENNReal.ofReal_mul ht.le, mul_comm]

/-- **Small-ball bound for a row ratio** (Talagrand, Section 7.6). Let `|S| ≤ |T|`, `i ∈ S` and
`γ > 0`. Then `P(w_{S, T}(i) < t) ≤ (|T| / γ) t` for every `t > 0`. The inverse of the ratio is
`∑_l a(i, l) u(l)` with ratios `u(l) ≤ 1`, so it is at most `∑_l a(i, l)`. -/
theorem measure_rowRatio_lt_le [DecidableEq ι] (hγ : 0 < γ) (hST : S.card ≤ T.card)
    {i : ι} (hi : i ∈ S) {t : ℝ} (ht : 0 < t) :
    weightMatrixLaw[ι, κ, γ] {a | rowRatio[a](S, T, i) < t} ≤
      ENNReal.ofReal (T.card / γ * t) := by
  classical
  have hpos := ae_forall_forall_pos_weightMatrixLaw (ι := ι) (κ := κ) hγ.le
  have hT : T.Nonempty := card_pos.1 ((card_pos.2 ⟨i, hi⟩).trans_le hST)
  have hle : ∀ᵐ a ∂weightMatrixLaw[ι, κ, γ], (∑ l ∈ T, a i l)⁻¹ ≤ rowRatio[a](S, T, i) := by
    filter_upwards [hpos] with a ha
    have hZ {T' : Finset κ} (h : (S.erase i).card ≤ T'.card) : 0 < Z[a](S.erase i, T') :=
      Finset.embeddingSum_pos (fun x _ y _ => ha x y) h
    have hS := card_erase_lt_of_mem hi
    rw [embeddingSum_erase_row_div_eq_inv a hi (hZ (by omega)).ne']
    refine inv_anti₀ (Finset.sum_pos (fun l hl => mul_pos (ha i l) (div_pos (hZ (by
      rw [card_erase_of_mem hl]; omega)) (hZ (by omega)))) hT) (Finset.sum_le_sum fun l _ => ?_)
    exact mul_le_of_le_one_right (ha i l).le (colRatio_mem_Icc ha _ _ _).2
  have hmean : ∫⁻ a, ENNReal.ofReal (∑ l ∈ T, a i l) ∂weightMatrixLaw[ι, κ, γ] ≤
      ENNReal.ofReal (T.card / γ) := by
    have hm (l : κ) : Measurable fun a : ι → κ → ℝ => ‖a i l‖ₑ := by fun_prop
    have hl (l : κ) : ∫⁻ a, ‖a i l‖ₑ ∂weightMatrixLaw[ι, κ, γ] ≤ ENNReal.ofReal (1 / γ) :=
      (((measurePreserving_eval (fun _ : κ => weightLaw[γ]) l).comp (measurePreserving_eval
        (fun _ : ι => Measure.pi fun _ : κ => weightLaw[γ]) i)).lintegral_comp
          measurable_eNorm).trans_le (lintegral_enorm_weightLaw_le hγ)
    calc _ ≤ ∫⁻ a, ∑ l ∈ T, ‖a i l‖ₑ ∂weightMatrixLaw[ι, κ, γ] :=
          lintegral_mono fun a => (Real.ofReal_le_eNorm _).trans (eNorm_sum_le _ _)
      _ ≤ ∑ _l ∈ T, ENNReal.ofReal (1 / γ) := by
          rw [lintegral_finsetSum _ fun l _ => hm l]
          exact Finset.sum_le_sum fun l _ => hl l
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div]
  calc _ ≤ weightMatrixLaw[ι, κ, γ] {a | (∑ l ∈ T, a i l)⁻¹ < t} :=
        measure_mono_ae (hle.mono fun a h h' => h.trans_lt h')
    _ ≤ ENNReal.ofReal t * _ := measure_inv_lt_le_mul_lintegral
        (Measurable.aemeasurable (by fun_prop)) (hpos.mono fun a ha => Finset.sum_pos
          (fun l _ => ha i l) hT) ht
    _ ≤ ENNReal.ofReal t * ENNReal.ofReal (T.card / γ) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul ht.le, mul_comm]

end General

/-! ### The sizes `M = ⌊N(1 + α)⌋` -/

variable {α β : ℝ}

/-- **Small-ball bound for a column ratio `u_{N, M}(j)`**: for `0 < β ≤ α / 32`,
`M = ⌊N(1 + α)⌋` and large `N`, `P(u_{N, M}(j) < t) ≤ (1 + 3 / β) t` for every column `j` and every
`t > 0`. -/
theorem measure_colRatio_lt_le_uniformCost (hα : 0 < α) (hβ0 : 0 < β) (hβ : β ≤ α / 32) :
    ∀ᶠ N : ℕ in atTop, ∀ (j : Fin ⌊(N : ℝ) * (1 + α)⌋₊) (t : ℝ), 0 < t →
      weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N]
        {a | colRatio[a](Finset.univ, Finset.univ, j) < t} ≤ ENNReal.ofReal ((1 + 3 / β) * t) := by
  filter_upwards [eventually_natFloor_mul_one_add_sizes hα hβ0] with N ⟨hγ, hN2, _, _, hgap, _⟩
    j t ht
  have hN0 : (0 : ℝ) < N := by positivity
  have h := measure_colRatio_lt_le_of_slack hγ (S := (Finset.univ : Finset (Fin N)))
    (T := (Finset.univ : Finset (Fin ⌊(N : ℝ) * (1 + α)⌋₊)))
    (by simp only [Finset.card_univ, Fintype.card_fin]; nlinarith) (Finset.mem_univ j) ht
  rwa [Finset.card_univ, Fintype.card_fin, mul_div_mul_right _ _ hN0.ne'] at h

/-- **The limit law of the column ratios** is carried by `(0, 1]`, and `log x` is integrable for
it, if `0 < β ≤ α / 32`. The small-ball bound for the column ratios passes to the limit in `Δ`. -/
theorem measure_Icc_eq_one_and_integrable_log_of_tendsto_transportCost_colRatio (hβ0 : 0 < β)
    (hβ : β ≤ α / 32) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hlim_u : ∀ (j : ∀ N : ℕ, 0 < ⌊(N : ℝ) * (1 + α)⌋₊ → Fin ⌊(N : ℝ) * (1 + α)⌋₊),
      Tendsto (fun N : ℕ =>
        if hM : 0 < ⌊(N : ℝ) * (1 + α)⌋₊ then
          transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
            (weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N].map
              fun a => colRatio[a](Finset.univ, Finset.univ, j N hM)) μ
        else 0) atTop (𝓝 0)) :
    μ (Set.Icc 0 1) = 1 ∧ (∀ᵐ x ∂μ, 0 < x) ∧ Integrable (fun x : ℝ => log x) μ := by
  have hα : 0 < α := by linarith
  have hM (n : ℕ) : 0 < ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ :=
    n.succ_pos.trans_le (Nat.le_floor (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)))
  have hm (n : ℕ) := measurable_colRatio (R := ℝ) (Finset.univ : Finset (Fin (n + 1)))
    Finset.univ (⟨0, hM n⟩ : Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊)
  have hlim : Tendsto (fun n : ℕ => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
      (weightMatrixLaw[Fin (n + 1), Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊, β * ((n + 1 : ℕ) : ℝ)].map
        fun a => colRatio[a](Finset.univ, Finset.univ,
          (⟨0, hM n⟩ : Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊))) μ) atTop (𝓝 0) :=
    ((hlim_u fun N hN => ⟨0, hN⟩).comp (tendsto_add_atTop_nat 1)).congr fun n => by
      rw [Function.comp_apply, dite_eq_left (hM n)]
  refine measure_Icc_eq_one_and_integrable_log_of_tendsto_transportCost hlim
    (K := 1 + 3 / β) (Eventually.of_forall fun n => ?_) fun t ht => ?_
  · exact map_eq_one_of_ae_mem (hm n).aemeasurable measurableSet_Icc
      ((ae_forall_forall_pos_weightMatrixLaw (by positivity)).mono fun a ha =>
        colRatio_mem_Icc ha _ _ _)
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually
      (measure_colRatio_lt_le_uniformCost hα hβ0 hβ)] with n hn
    rw [Measure.map_apply (hm n) measurableSet_Iio]
    exact hn _ t ht

/-- **Small-ball bound for a row ratio `w_{N, M}(i)`**: for `α ≥ 0`, `β > 0`, `M = ⌊N(1 + α)⌋` and
every `N`, `P(w_{N, M}(i) < t) ≤ ((1 + α) / β) t` for every row `i` and every `t > 0`. -/
theorem measure_rowRatio_lt_le_uniformCost (hα : 0 ≤ α) (hβ0 : 0 < β) {N : ℕ} (i : Fin N) {t : ℝ}
    (ht : 0 < t) :
    weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N]
      {a | rowRatio[a](Finset.univ, Finset.univ, i) < t} ≤ ENNReal.ofReal ((1 + α) / β * t) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 i.pos
  refine (measure_rowRatio_lt_le (mul_pos hβ0 hN0) ?_ (Finset.mem_univ i) ht).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ ht.le))
  · simpa using Nat.le_floor (le_mul_of_one_le_right hN0.le (by linarith))
  · rw [Finset.card_univ, Fintype.card_fin, div_le_div_iff₀ (mul_pos hβ0 hN0) hβ0]
    calc _ ≤ (N : ℝ) * (1 + α) * β := by gcongr; exact Nat.floor_le (by positivity)
      _ = _ := by ring

/-- **(H1a) from Theorem 7.1.2:** along `M(N) = ⌊N(1 + α)⌋` and for `0 < β ≤ α / 16`, if
`Δ(L(w_{N, M(N)}(i)), ν) → 0` for every row selection `i` (as proved by Theorem 7.1.2), then
`-∫ log w_{n + 1, M(n + 1)}(Fin.last n) → -∫ log x dν`. -/
theorem tendsto_neg_integral_log_rowRatio_of_tendsto_transportCost (hβ0 : 0 < β)
    (hβ : β ≤ α / 16) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hlim_w : ∀ (i : ∀ N : ℕ, 0 < N → Fin N),
      Tendsto (fun N : ℕ =>
        if hN : 0 < N then
          transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
            (weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N].map
              fun a => rowRatio[a](Finset.univ, Finset.univ, i N hN)) ν
        else 0) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
      -∫ a : Fin (n + 1) → Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ → ℝ,
        log (rowRatio[a](Finset.univ, Finset.univ, Fin.last n))
        ∂weightMatrixLaw[Fin (n + 1), Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊,
          β * ((n + 1 : ℕ) : ℝ)])
      atTop (𝓝 (-∫ x, log x ∂ν)) := by
  have hα : 0 < α := by linarith
  have hm (n : ℕ) := measurable_rowRatio (R := ℝ) (Finset.univ : Finset (Fin (n + 1)))
    (Finset.univ : Finset (Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊)) (Fin.last n)
  have hlim : Tendsto (fun n : ℕ => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
      (weightMatrixLaw[Fin (n + 1), Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊, β * ((n + 1 : ℕ) : ℝ)].map
        fun a => rowRatio[a](Finset.univ, Finset.univ, Fin.last n)) ν) atTop (𝓝 0) :=
    ((hlim_w fun N hN => ⟨N - 1, by omega⟩).comp (tendsto_add_atTop_nat 1)).congr
      fun n => by simp only [Function.comp_apply, Nat.succ_pos, dite_eq_left]; rfl
  refine (tendsto_integral_log_of_measure_Iio_le_mul (C₂ := 3) (K := (1 + α) / β)
    (Eventually.of_forall fun n => ?_) ?_ (by positivity)
    (Eventually.of_forall fun n t ht => ?_) hlim).neg.congr fun n => ?_
  · exact map_eq_one_of_ae_mem (hm n).aemeasurable measurableSet_Ici
      ((ae_forall_forall_pos_weightMatrixLaw (by positivity)).mono fun a ha =>
        rowRatio_nonneg ha _ _ _)
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually ((tendsto_natCast_atTop_atTop (R := ℝ)
      |>.const_mul_atTop hβ0).eventually_ge_atTop 1)] with n hn
    rw [ENNReal.ofReal_ofNat, lintegral_map (measurable_eNorm.pow_const _) (hm n)]
    refine lintegral_enorm_rowRatio_rpow_le hn (Finset.mem_univ _) ?_ zero_le_two (by norm_num)
    have hfl := Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * (1 + α))
    have hle : n ≤ ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ := Nat.le_floor (by push_cast; nlinarith)
    simp only [Finset.card_univ, Fintype.card_fin, card_erase_of_mem (Finset.mem_univ _),
      Nat.add_sub_cancel]
    rw [Nat.cast_sub hle]
    push_cast at hfl ⊢
    nlinarith
  · rw [Measure.map_apply (hm n) measurableSet_Iio]
    exact measure_rowRatio_lt_le_uniformCost hα.le hβ0 (Fin.last n) ht
  · rw [integral_map (hm n).aemeasurable measurable_log.aestronglyMeasurable]

end SpinGlasses
