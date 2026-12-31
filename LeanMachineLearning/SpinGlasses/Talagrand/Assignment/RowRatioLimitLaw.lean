/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.CavityOperators
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MapEqOneOfAeMem
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostLog
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.RowSumNegativeMoment
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpiricalApprox
import LeanMachineLearning.ForMathlib.Probability.Distributions.ExpNegUniformMoments

/-!
# Properties of the row-ratio limit law `ν = A(μ)`

Let `A` be the operator of Talagrand (7.9), in the form (7.82) (`IsRowRatioLimitLaw`), and let
`ν = A(μ)` for a probability measure `μ` on `[0, 1]` with mean `α / (1 + α)`. The law `ν` is the
limit in the quadratic transport cost `Δ` of the laws of `(∑ a l u l)⁻¹`, where the empirical
measure of `u` approximates `μ` (`exists_sampling_tendsto_of_isRowRatioLimitLaw`). Bounds for the
finite sums therefore give properties of `ν`, and nothing has to be assumed about `ν`.

## Main statements

* `SpinGlasses.ae_pos_and_integrable_of_isRowRatioLimitLaw`: for `β < α / 2` the law `ν` is carried
  by `(0, ∞)`, and `x` and `log x` are integrable for `ν`.
* `SpinGlasses.mul_integral_le_of_isRowRatioLimitLaw`: for `β < α / 2`, the mean of `ν` is at most
  `β / α` times `4/3 + m e^{-3m/4} / (m/2 - 1)`, where `m = α / β`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Proposition 7.6.2 and
  Theorem 7.1.4.
-/

public section

open TauCeti.Probability

open TauCeti

open Finset MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal SpinGlasses.Assignment

namespace SpinGlasses

variable {α α₀ κ β K₁ L₁ L₂ : ℝ} {μ ν : Measure ℝ}

/-- **Sampling laws for `ν = A(μ)`.** There are vectors `u N` with entries in `[0, 1]` such that
`∑ u N / (β N) → α / β` and the laws of `(∑ a l u l)⁻¹`, for i.i.d. weights `a l` at the scale
`β N`, converge to `ν` in `Δ`. The vector `u N` has about `N(1 + α)` entries, and its empirical
measure is close to `μ`. -/
private theorem exists_sampling_tendsto_of_isRowRatioLimitLaw (hα : 0 < α) (hβ0 : 0 < β)
    (hα₀ : α₀ / 4 < α / (1 + α)) (hκ : 1 + α ≤ κ) [IsProbabilityMeasure μ]
    (hμ_supp : μ (Set.Icc (0 : ℝ) 1) = 1) (hμ_mean : ∫ x, x ∂μ = α / (1 + α))
    (hA : IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ ν) :
    ∃ (m : ℕ → ℕ) (u : ∀ N, Fin (m N) → ℝ), (∀ N, 0 ≤ u N ∧ u N ≤ 1) ∧
      Tendsto (fun N : ℕ => (∑ l, u N l) / (β * N)) atTop (𝓝 (α / β)) ∧
      Tendsto (fun N : ℕ => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        ((Measure.pi fun _ : Fin (m N) => weightLaw[β * N]).map fun a => (∑ l, a l * u N l)⁻¹) ν)
        atTop (𝓝 0) := by
  obtain ⟨u, hu01, huΔ, humean⟩ := exists_empirical_approx_Icc hμ_supp
  have h1α : (0 : ℝ) < 1 + α := by linarith
  let M (N : ℕ) : ℕ := ⌊(N : ℝ) * (1 + α)⌋₊
  let m (N : ℕ) : ℕ := M N - 1 + 1
  have hM : Tendsto M atTop atTop := tendsto_natFloor_natCast_mul_atTop h1α
  have hsub : Tendsto (fun N => M N - 1) atTop atTop := (tendsto_sub_atTop_nat 1).comp hM
  have hm : ∀ᶠ N in atTop, m N = M N :=
    (hM.eventually_ge_atTop 1).mono fun N hN => Nat.sub_add_cancel hN
  have hratio : Tendsto (fun N : ℕ => (m N : ℝ) / N) atTop (𝓝 (1 + α)) :=
    (tendsto_natFloor_natCast_mul_div h1α.le).congr' (hm.mono fun N hN =>
      congrArg (fun k : ℕ => (k : ℝ) / N) hN.symm)
  have hmean : Tendsto (fun N => (m N : ℝ)⁻¹ * ∑ l, u (M N - 1) l) atTop (𝓝 (α / (1 + α))) := by
    rw [← hμ_mean]; exact humean.comp hsub
  have hΔ : Tendsto (fun N => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) μ
      (empiricalFiniteMeasure (u (M N - 1)))) atTop (𝓝 0) :=
    (huΔ.comp hsub).congr fun N => transportCost_edist_sq_comm _ _
  refine ⟨m, fun N => u (M N - 1), fun N => ⟨fun l => (hu01 _ l).1, fun l => (hu01 _ l).2⟩,
    ?_, ?_⟩
  · have h := (hratio.mul hmean).div_const β
    rw [mul_div_cancel₀ _ h1α.ne'] at h
    refine h.congr fun N => ?_
    have hm0 : (m N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    calc _ = ((m N : ℝ) * (m N : ℝ)⁻¹) * ((∑ l, u (M N - 1) l) / (β * N)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hm0, one_mul]
  have hreal : Tendsto (fun N : ℕ => K₁ * (1 / (N : ℝ) + |(m N : ℝ) / N - (1 + α)|) +
      L₁ * β ^ 2 * (∫ x, x ∂μ - (m N : ℝ)⁻¹ * ∑ l, u (M N - 1) l) ^ 2) atTop (𝓝 0) := by
    simpa [hμ_mean] using ((tendsto_one_div_atTop_nhds_zero_nat.add
      (hratio.sub_const (1 + α)).abs).const_mul K₁).add
        (((hmean.const_sub (∫ x, x ∂μ)).pow 2).const_mul (L₁ * β ^ 2))
  have hrhs := (ENNReal.tendsto_ofReal hreal).add
    (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (L₂ * β ^ 3)) hΔ (Or.inr ENNReal.ofReal_ne_top))
  rw [ENNReal.ofReal_zero, mul_zero, add_zero] at hrhs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hm, (tendsto_natCast_atTop_atTop.const_mul_atTop hβ0).eventually_ge_atTop 1,
    hmean.eventually (Ioi_mem_nhds hα₀)] with N hN hβN hmN
  rw [transportCost_edist_sq_comm]
  refine hA hβN ?_ ?_ (fun l => (hu01 _ l).1) (fun l => (hu01 _ l).2) (le_of_lt hmN)
  · rw [hN]; exact Nat.le_floor (le_mul_of_one_le_right (Nat.cast_nonneg N) (by linarith))
  · rw [hN]
    exact (Nat.floor_le (by positivity)).trans ((mul_comm _ _).trans_le (by gcongr))

/-- The mean of the weighted sum `∑ a l u l` is at most `(∑ u) / γ`. -/
private lemma lintegral_ofReal_sum_mul_le {κ : Type*} [Fintype κ] {γ : ℝ} (hγ : 0 < γ) {u : κ → ℝ}
    (hu0 : 0 ≤ u) :
    ∫⁻ a, ENNReal.ofReal (∑ l, a l * u l) ∂(Measure.pi fun _ : κ => weightLaw[γ]) ≤
      ENNReal.ofReal ((∑ l, u l) / γ) := by
  have h01 := (ae_map_exp_neg_mul hγ.le).mono fun t ht => (⟨ht.1.le, ht.2⟩ : t ∈ Set.Icc (0 : ℝ) 1)
  have hi (l : κ) : Integrable (fun a : κ → ℝ => a l * u l)
      (Measure.pi fun _ : κ => weightLaw[γ]) :=
    (integrable_comp_eval (μ := fun _ : κ => weightLaw[γ]) (f := fun t => t)
      (Integrable.of_mem_Icc 0 1 aemeasurable_id h01)).mul_const _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun l _ => hi l)
    ((ae_forall_pos_pi_weightLaw hγ.le).mono fun a ha =>
      Finset.sum_nonneg fun l _ => mul_nonneg (ha l).le (hu0 l)),
    integral_finsetSum _ fun l _ => hi l, Finset.sum_div]
  refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun l _ => ?_)
  rw [integral_mul_const, integral_comp_eval (μ := fun _ : κ => weightLaw[γ]) (f := fun t => t)
    aestronglyMeasurable_id]
  calc _ ≤ 1 / γ * u l := by gcongr; exacts [hu0 l, integral_map_exp_neg_mul_le hγ]
    _ = u l / γ := by ring

/-- **`ν = A(μ)` is carried by `(0, ∞)`, and `x` and `log x` are integrable for `ν`**, if
`0 < β < α / 2` and `μ` is a probability measure on `[0, 1]` with mean `α / (1 + α)`. The small-ball
bound is `ν (Iic t) ≤ (α / β + 1) t`. -/
theorem ae_pos_and_integrable_of_isRowRatioLimitLaw (hβ0 : 0 < β) (hβα : β < α / 2)
    (hα₀ : α₀ / 4 < α / (1 + α)) (hκ : 1 + α ≤ κ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_supp : μ (Set.Icc (0 : ℝ) 1) = 1) (hμ_mean : ∫ x, x ∂μ = α / (1 + α))
    (hA : IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ ν) :
    (∀ᵐ x ∂ν, 0 < x) ∧ Integrable (fun x : ℝ => x) ν ∧ Integrable (fun x : ℝ => log x) ν := by
  have hα : 0 < α := by linarith
  obtain ⟨m, u, hu, hratio, hΔ⟩ :=
    exists_sampling_tendsto_of_isRowRatioLimitLaw hα hβ0 hα₀ hκ hμ_supp hμ_mean hA
  let f (N : ℕ) (a : Fin (m N) → ℝ) : ℝ := (∑ l, a l * u N l)⁻¹
  have hf (N : ℕ) : Measurable (f N) := by fun_prop
  obtain ⟨c, hc2, hcm⟩ : ∃ c, 2 < c ∧ c < α / β :=
    exists_between (by rw [lt_div_iff₀ hβ0]; linarith)
  have hγ : ∀ᶠ N : ℕ in atTop, 1 ≤ β * (N : ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hβ0).eventually_ge_atTop 1
  have hev : ∀ᶠ N : ℕ in atTop, 1 ≤ β * (N : ℝ) ∧
      (∀ᵐ a ∂(Measure.pi fun _ : Fin (m N) => weightLaw[β * N]), 0 < ∑ l, a l * u N l) ∧
      Integrable (f N) (Measure.pi fun _ : Fin (m N) => weightLaw[β * N]) := by
    filter_upwards [hγ, hratio.eventually (Ioi_mem_nhds hcm)] with N hN1 hN
    exact ⟨hN1, ae_pos_and_integrable_inv_sum_mul_weightLaw hN1 (hu N).1 (hu N).2 hc2
      ((lt_div_iff₀ (one_pos.trans_le hN1)).1 hN).le⟩
  have hν_int : Integrable (fun x : ℝ => x) ν := by
    obtain ⟨N, ⟨-, -, hi⟩, hfin⟩ := (hev.and (hΔ.eventually (gt_mem_nhds one_pos))).exists
    refine integrable_id_of_transportCost_edist_sq_ne_top
      ((transportCost_edist_sq_comm _ _).trans_ne (hfin.trans ENNReal.one_lt_top).ne)
      ((integrable_map_measure aestronglyMeasurable_id (hf N).aemeasurable).2 hi)
  have hν_supp : ν (Set.Ici (0 : ℝ)) = 1 :=
    measure_eq_one_of_tendsto_transportCost_edist_sq hΔ isClosed_Ici (hev.mono fun N hN =>
      map_eq_one_of_ae_mem (hf N).aemeasurable measurableSet_Ici
        (hN.2.1.mono fun a ha => inv_nonneg.2 ha.le))
  have hball (t : ℝ) (ht : 0 < t) : ν (Set.Iic t) ≤ ENNReal.ofReal ((α / β + 1) * t) := by
    refine measure_Iic_le_of_tendsto_transportCost_edist_sq hΔ (fun t ht => ?_) ht
    filter_upwards [hev, hratio.eventually (Iic_mem_nhds (lt_add_one (α / β)))] with N hN hle
    rw [Measure.map_apply (hf N) measurableSet_Iio, mul_comm (α / β + 1), ENNReal.ofReal_mul ht.le]
    refine (measure_inv_lt_le_mul_lintegral (Measurable.aemeasurable (by fun_prop)) hN.2.1 ht).trans
      (mul_le_mul_right ?_ _)
    exact (lintegral_ofReal_sum_mul_le (one_pos.trans_le hN.1) (hu N).1).trans
      (ENNReal.ofReal_le_ofReal hle)
  obtain ⟨hpos, hlog⟩ := ae_pos_and_integrable_log_of_smallBall hν_supp hν_int hball
  exact ⟨hpos, hν_int, hlog⟩

/-- One bound for the mean of `ν = A(μ)` for every pair of parameters `c ∈ (2, α / β)` and
`δ ∈ (0, 1/4)`. -/
private lemma mul_integral_le_of_isRowRatioLimitLaw_of_lt (hα : 0 < α) (hβ0 : 0 < β)
    (hα₀ : α₀ / 4 < α / (1 + α)) (hκ : 1 + α ≤ κ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_supp : μ (Set.Icc (0 : ℝ) 1) = 1) (hμ_mean : ∫ x, x ∂μ = α / (1 + α))
    (hA : IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ ν) {c δ : ℝ} (hc2 : 2 < c) (hcm : c < α / β)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    c * ∫ x, x ∂ν ≤ 4 / (3 - 4 * δ) + c * exp (-(3 / 4 - δ) * c) / (c / 2 - 1) + c * δ := by
  obtain ⟨m, u, hu, hratio, hΔ⟩ :=
    exists_sampling_tendsto_of_isRowRatioLimitLaw hα hβ0 hα₀ hκ hμ_supp hμ_mean hA
  have hν := (ae_pos_and_integrable_of_isRowRatioLimitLaw hβ0
    (by rw [lt_div_iff₀ two_pos, mul_comm]; exact (lt_div_iff₀ hβ0).1 (hc2.trans hcm))
    hα₀ hκ hμ_supp hμ_mean hA).2.1
  have hγ : Tendsto (fun N : ℕ => β * (N : ℝ) / 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hβ0).atTop_div_const two_pos
  have h1 : Tendsto (fun N : ℕ => exp (-(β * (N : ℝ) / 2))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp hγ
  have h2 : Tendsto (fun N : ℕ => exp (-((c / 2 - 1) * (β * (N : ℝ) / 2))) / (c / 2 - 1)) atTop
      (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp
      (hγ.const_mul_atTop (by linarith : 0 < c / 2 - 1))).div_const (c / 2 - 1)
  obtain ⟨n, hn⟩ := eventually_atTop.1 (((tendsto_natCast_atTop_atTop.const_mul_atTop
    hβ0).eventually_ge_atTop 1).and ((hratio.eventually (Ioi_mem_nhds hcm)).and
      ((h1.eventually (Iic_mem_nhds hδ0)).and (h2.eventually (Iic_mem_nhds hδ0)))))
  have hm (N : ℕ) := (lt_div_iff₀ (one_pos.trans_le (hn (N + n) (by omega)).1)).1
    (hn (N + n) (by omega)).2.1
  have hf (N : ℕ) : Measurable fun a : Fin (m N) → ℝ => (∑ l, a l * u N l)⁻¹ := by fun_prop
  have hlim := tendsto_integral_of_tendsto_transportCost_edist_sq
    (hΔ.comp (tendsto_add_atTop_nat n)) LipschitzWith.id (fun N =>
      (integrable_map_measure aestronglyMeasurable_id (hf _).aemeasurable).2
        (ae_pos_and_integrable_inv_sum_mul_weightLaw (hn (N + n) (by omega)).1 (hu _).1 (hu _).2
          hc2 (hm N).le).2) hν
  refine le_of_tendsto (hlim.const_mul c) (Eventually.of_forall fun N => ?_)
  obtain ⟨hN1, -, hNδ, hNt⟩ := hn (N + n) (by omega)
  simp only [id]
  rw [integral_map (f := fun x : ℝ => x) (hf _).aemeasurable aestronglyMeasurable_id]
  exact mul_integral_inv_sum_mul_weightLaw_le hN1 (hu _).1 (hu _).2 hc2 (hm N).le hδ1
    (by rw [neg_div]; exact hNδ) (by rw [neg_mul]; exact hNt)

/-- **First-moment bound for the row-ratio limit law `ν = A(μ)` (notes Proposition 1 (c)):**
If `α > 0`, `0 < β < α / 2` (so `m = α / β > 2`), `μ` is a probability measure on `[0, 1]` with
mean `α / (1 + α)`, and `ν` satisfies `IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ ν` (with
`α₀ / 4 < α / (1 + α)` and `1 + α ≤ κ`), then
`(α / β) * ∫ x, x ∂ν ≤ 4 / 3 + (α / β) * exp (-(3 * (α / β) / 4)) / ((α / β) / 2 - 1)`. -/
theorem mul_integral_le_of_isRowRatioLimitLaw (hβ0 : 0 < β) (hβα : β < α / 2)
    (hα₀ : α₀ / 4 < α / (1 + α)) (hκ : 1 + α ≤ κ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_supp : μ (Set.Icc (0 : ℝ) 1) = 1) (hμ_mean : ∫ x, x ∂μ = α / (1 + α))
    (hA : IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ ν) :
    (α / β) * (∫ x, x ∂ν) ≤
      4 / 3 + (α / β) * exp (-(3 * (α / β) / 4)) / ((α / β) / 2 - 1) := by
  have hα : 0 < α := by linarith
  set m := α / β with hm
  have hm2 : 2 < m := by rw [hm, lt_div_iff₀ hβ0]; linarith
  have hle : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (m - δ) * ∫ x, x ∂ν ≤ 4 / (3 - 4 * δ) +
      (m - δ) * exp (-(3 / 4 - δ) * (m - δ)) / ((m - δ) / 2 - 1) + (m - δ) * δ := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.2 hm2) (by norm_num : (0 : ℝ) < 1 / 4))]
      with δ hδ
    exact mul_integral_le_of_isRowRatioLimitLaw_of_lt hα hβ0 hα₀ hκ hμ_supp hμ_mean hA
      (by linarith [hδ.2.trans_le (min_le_left _ _)]) (by linarith [hδ.1]) hδ.1
      (hδ.2.trans_le (min_le_right _ _))
  have hl : ContinuousAt (fun δ : ℝ => (m - δ) * ∫ x, x ∂ν) 0 := by fun_prop
  have hr : ContinuousAt (fun δ : ℝ => 4 / (3 - 4 * δ) +
      (m - δ) * exp (-(3 / 4 - δ) * (m - δ)) / ((m - δ) / 2 - 1) + (m - δ) * δ) 0 := by
    have h1 : (3 : ℝ) - 4 * 0 ≠ 0 := by norm_num
    have h2 : (m - 0) / 2 - 1 ≠ 0 := by linarith
    fun_prop (disch := assumption)
  have h := le_of_tendsto_of_tendsto (hl.mono_left nhdsWithin_le_nhds)
    (hr.mono_left nhdsWithin_le_nhds) hle
  simp only [sub_zero, mul_zero, add_zero] at h
  rwa [show -(3 / 4 : ℝ) * m = -(3 * m / 4) by ring] at h

end SpinGlasses
