/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.CavityEmpiricalComparison
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.RatioSmallBall
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MapEqOneOfAeMem
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostLog
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.CavityRatioMonotonicity
import TauCeti.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.CavityRatios
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.UniformCostWeights
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.LintegralPowJensen
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
import LeanMachineLearning.ForMathlib.Probability.Distributions.ExpNegUniformMoments
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.MatrixExchangeability

/-!
# The limit of `-E log u` for the column ratios of nearby systems (Talagrand, Section 7.6)

The free energy of the system with `n + 1` rows and `M(n + 1) = ⌊(n + 1)(1 + α)⌋` columns is reached
from the system with `n` rows and `M(n)` columns by adding columns one at a time and then one row.
All these systems have the weight scale `β (n + 1)`. Each of them is contained in the last one, so
its column ratios are close to those of the last one, whose laws converge by Theorem 7.1.2.

## Main statements

* `SpinGlasses.map_colRatio_eq`: the law of a column ratio does not depend on the column.
* `SpinGlasses.transportCost_map_colRatio_le_of_embedding`: the transport cost between the laws of
  the column ratios of a system and of a subsystem is at most `(r + s) / M'`, where `r` rows and `s`
  columns are removed and the subsystem has `M'` columns.
* `SpinGlasses.tendsto_neg_integral_log_colRatio_steps_of_tendsto_transportCost`:
  `-E log u → -∫ log dμ`, uniformly over the systems with `n` rows and between `M(n) + 1` and
  `M(n + 1)` columns, at the scale `β (n + 1)`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.6.
-/

public section

open TauCeti

open Finset MeasureTheory ProbabilityTheory Real Filter Topology
open scoped EmbeddingSum ENNReal SpinGlasses.Assignment

namespace SpinGlasses

/-- The law of a column ratio does not depend on the column. -/
theorem map_colRatio_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (γ : ℝ)
    {S : Finset ι} {T : Finset κ} {j j' : κ} (hj : j ∈ T) (hj' : j' ∈ T) :
    weightMatrixLaw[ι, κ, γ].map (fun a => colRatio[a](S, T, j)) =
      weightMatrixLaw[ι, κ, γ].map (fun a => colRatio[a](S, T, j')) := by
  exact (bind_empiricalMeasure_cavityU_eq_map weightLaw[γ] (φ := fun x : ℝ => x) measurable_id
    ⟨j, hj⟩).symm.trans (bind_empiricalMeasure_cavityU_eq_map weightLaw[γ] (φ := fun x : ℝ => x)
      measurable_id ⟨j', hj'⟩)

/-- **Laws of the column ratios of a system and of a subsystem.** Let a subsystem be given by
embeddings `e` of its rows and `f` of its columns, both systems having the weight scale `γ ≥ 0`. The
quadratic transport cost between the laws of a column ratio of the two systems is at most
`(r + s) / M'`, where `r` rows and `s` columns are removed and the subsystem has `M'` columns. -/
theorem transportCost_map_colRatio_le_of_embedding {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {γ : ℝ} (hγ : 0 ≤ γ) (e : ι' ↪ ι)
    (f : κ' ↪ κ) (h : Fintype.card ι ≤ Fintype.card κ) (h' : Fintype.card ι' ≤ Fintype.card κ')
    (l : κ) (j : κ') :
    transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        (weightMatrixLaw[ι, κ, γ].map fun a => colRatio[a](univ, univ, l))
        (weightMatrixLaw[ι', κ', γ].map fun a => colRatio[a](univ, univ, j)) ≤
      ((Fintype.card ι - Fintype.card ι' + (Fintype.card κ - Fintype.card κ') : ℕ) : ℝ≥0∞) /
        Fintype.card κ' := by
  set Δ := transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
    (weightMatrixLaw[ι, κ, γ].map fun a => colRatio[a](univ, univ, l))
    (weightMatrixLaw[ι', κ', γ].map fun a => colRatio[a](univ, univ, j))
  have hmp := measurePreserving_weightMatrixLaw_comp_embedding γ e f
  have hk (k : κ') : Δ ≤ ∫⁻ a, edist (colRatio[a](univ, univ, f k))
      (colRatio[a](univ.map e, univ.map f, f k)) ^ 2 ∂weightMatrixLaw[ι, κ, γ] := by
    refine transportCost_le_lintegral_of_hasLaw_of_hasLaw
      ⟨(measurable_colRatio _ _ _).aemeasurable, map_colRatio_eq γ (mem_univ _) (mem_univ _)⟩
      ⟨(measurable_colRatio _ _ _).aemeasurable, ?_⟩ (measurable_edist.pow_const 2)
    rw [map_colRatio_eq γ (mem_univ j) (mem_univ k), ← hmp.map_eq,
      Measure.map_map (measurable_colRatio _ _ _) hmp.measurable]
    exact congrArg (Measure.map · _) (funext fun a => (colRatio_comp_embedding a e f _ _ k).symm)
  have hsum : ∀ᵐ a ∂weightMatrixLaw[ι, κ, γ], ∑ k : κ', edist (colRatio[a](univ, univ, f k))
      (colRatio[a](univ.map e, univ.map f, f k)) ^ 2 ≤
        ((Fintype.card ι - Fintype.card ι' + (Fintype.card κ - Fintype.card κ') : ℕ) : ℝ≥0∞) := by
    filter_upwards [ae_forall_forall_pos_weightMatrixLaw hγ] with a ha
    have hsq := sum_sq_sub_colRatio_le_of_subset (fun x _ y _ => (ha x y).le)
      (subset_univ (univ.map e)) (subset_univ (univ.map f))
      (embeddingSum_pos (fun x _ y _ => ha x y) (by simpa using h)).ne'
      (embeddingSum_pos (fun x _ y _ => ha x y) (by simpa using h')).ne'
    rw [sum_map] at hsq
    simp only [card_univ, card_map] at hsq
    simp only [Real.edist_sq_eq_ofReal]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hsq
  have : Nonempty κ' := ⟨j⟩
  refine (ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _))).2 ?_
  calc Δ * Fintype.card κ' = ∑ _k : κ', Δ := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ k : κ', ∫⁻ a, edist (colRatio[a](univ, univ, f k))
          (colRatio[a](univ.map e, univ.map f, f k)) ^ 2 ∂weightMatrixLaw[ι, κ, γ] :=
        sum_le_sum fun k _ => hk k
    _ = ∫⁻ a, ∑ k : κ', edist (colRatio[a](univ, univ, f k))
          (colRatio[a](univ.map e, univ.map f, f k)) ^ 2 ∂weightMatrixLaw[ι, κ, γ] :=
        (lintegral_finsetSum _ fun k _ => ((measurable_colRatio _ _ _).edist
          (measurable_colRatio _ _ _)).pow_const 2).symm
    _ ≤ _ := (lintegral_mono_ae hsum).trans_eq (by rw [lintegral_const, measure_univ, mul_one])

/-! ### The systems between the sizes `n` and `n + 1` -/

variable {α β : ℝ}

/-- The system with `n` rows and `M(n) + j + 1 ≤ M(n + 1)` columns is a subsystem of the system with
`n + 1` rows and `M(n + 1)` columns, where `M(n) = ⌊n(1 + α)⌋`. At a common scale the laws of their
column ratios differ by at most `(1 + ⌈1 + α⌉) / (M(n) + j + 1)` in transport cost. -/
private lemma transportCost_map_colRatio_step_le (hα : 0 ≤ α) {γ : ℝ} (hγ : 0 ≤ γ) {n j : ℕ}
    (hj : j < ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ - ⌊(n : ℝ) * (1 + α)⌋₊)
    (l : Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊) :
    transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        (weightMatrixLaw[Fin n, Fin (⌊(n : ℝ) * (1 + α)⌋₊ + j + 1), γ].map
          fun a => colRatio[a](univ, univ, Fin.last (⌊(n : ℝ) * (1 + α)⌋₊ + j)))
        (weightMatrixLaw[Fin (n + 1), Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊, γ].map
          fun a => colRatio[a](univ, univ, l)) ≤
      ((1 + ⌈1 + α⌉₊ : ℕ) : ℝ≥0∞) / (⌊(n : ℝ) * (1 + α)⌋₊ : ℕ) := by
  have hle (k : ℕ) : k ≤ ⌊(k : ℝ) * (1 + α)⌋₊ :=
    Nat.le_floor (le_mul_of_one_le_right k.cast_nonneg (by linarith))
  have hM := Nat.floor_add_sub_floor_le_ceil (x := (n : ℝ) * (1 + α)) (y := 1 + α) (by positivity)
    (by positivity)
  rw [← add_one_mul, ← Nat.cast_add_one] at hM
  rw [transportCost_edist_sq_comm]
  refine (transportCost_map_colRatio_le_of_embedding hγ (Fin.castLEEmb n.le_succ)
    (Fin.castLEEmb (by omega)) (by simpa only [Fintype.card_fin] using hle (n + 1)) (by
      simpa only [Fintype.card_fin] using (hle n).trans (by omega)) l _).trans ?_
  simp only [Fintype.card_fin]
  gcongr <;> omega

/-- **Convergence of the laws of the column ratios of the systems between the sizes `n` and
`n + 1`**, along pairs `(n, j)` with `n → ∞` and `j < M(n + 1) - M(n)`. -/
private lemma tendsto_transportCost_map_colRatio_steps (hα : 0 ≤ α) (hβ0 : 0 ≤ β) {μ : Measure ℝ}
    {j : ∀ n : ℕ, Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊}
    (hlim_u : Tendsto (fun n : ℕ => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
      (weightMatrixLaw[Fin (n + 1), Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊, β * ((n + 1 : ℕ) : ℝ)].map
        fun a => colRatio[a](Finset.univ, Finset.univ, j n)) μ) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        (weightMatrixLaw[Fin p.1, Fin (⌊(p.1 : ℝ) * (1 + α)⌋₊ + p.2 + 1),
          β * ((p.1 + 1 : ℕ) : ℝ)].map
            fun a => colRatio[a](univ, univ, Fin.last (⌊(p.1 : ℝ) * (1 + α)⌋₊ + p.2))) μ)
      (comap Prod.fst atTop ⊓ 𝓟 {p : ℕ × ℕ |
        p.2 < ⌊((p.1 + 1 : ℕ) : ℝ) * (1 + α)⌋₊ - ⌊(p.1 : ℝ) * (1 + α)⌋₊}) (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ((1 + ⌈1 + α⌉₊ : ℕ) : ℝ≥0∞) / (⌊(n : ℝ) * (1 + α)⌋₊ : ℕ)) atTop
      (𝓝 0) := ENNReal.Tendsto.const_div (ENNReal.tendsto_nat_nhds_top.comp
        (tendsto_natFloor_natCast_mul_atTop (by positivity))) (Or.inr (ENNReal.natCast_ne_top _))
    |>.trans (by simp)
  have h3 := ENNReal.Tendsto.const_mul (h1.add hlim_u) (a := 2) (Or.inr ENNReal.ofNat_ne_top)
  rw [add_zero, mul_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((h3.comp tendsto_comap).mono_left inf_le_left) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with p hp
  exact (transportCost_edist_sq_le_two_mul_add _ _ _).trans (mul_le_mul_right (add_le_add
    (transportCost_map_colRatio_step_le hα (by positivity) hp (j p.1)) le_rfl) 2)

/-- **(H1b) from Theorem 7.1.2:** along `M(n) = ⌊n(1 + α)⌋` and for `0 < β ≤ α / 32`, if
`Δ(L(u_{N, M(N)}(j)), μ) → 0` for one column `j = j(N)` (part of Theorem 7.1.2), then
uniformly over the column steps `j < M(n + 1) - M(n)` at weight scale `β (n + 1)`,
`-E log u_{n, M(n) + j + 1}(last) → -∫ log x dμ`. -/
theorem tendsto_neg_integral_log_colRatio_steps_of_tendsto_transportCost (hβ0 : 0 < β)
    (hβ : β ≤ α / 32) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {j : ∀ n : ℕ, Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊}
    (hlim_u : Tendsto (fun n : ℕ => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
      (weightMatrixLaw[Fin (n + 1), Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊, β * ((n + 1 : ℕ) : ℝ)].map
        fun a => colRatio[a](Finset.univ, Finset.univ, j n)) μ) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ∀ j < ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ - ⌊(n : ℝ) * (1 + α)⌋₊,
        |(-∫ a : Fin n → Fin (⌊(n : ℝ) * (1 + α)⌋₊ + j + 1) → ℝ,
            log (colRatio[a](Finset.univ, Finset.univ,
              Fin.last (⌊(n : ℝ) * (1 + α)⌋₊ + j)))
            ∂weightMatrixLaw[Fin n,
              Fin (⌊(n : ℝ) * (1 + α)⌋₊ + j + 1), β * ((n + 1 : ℕ) : ℝ)]) -
          (-∫ x, log x ∂μ)| ≤ ε := by
  have hα : 0 < α := by linarith
  have hm (p : ℕ × ℕ) := measurable_colRatio (R := ℝ) (univ : Finset (Fin p.1)) univ
    (Fin.last (⌊(p.1 : ℝ) * (1 + α)⌋₊ + p.2))
  have hsupp (p : ℕ × ℕ) : (weightMatrixLaw[Fin p.1, Fin (⌊(p.1 : ℝ) * (1 + α)⌋₊ + p.2 + 1),
      β * ((p.1 + 1 : ℕ) : ℝ)].map fun a => colRatio[a](univ, univ,
        Fin.last (⌊(p.1 : ℝ) * (1 + α)⌋₊ + p.2))) (Set.Icc 0 1) = 1 :=
    map_eq_one_of_ae_mem (hm p).aemeasurable measurableSet_Icc
      ((ae_forall_forall_pos_weightMatrixLaw (by positivity)).mono fun a ha =>
        colRatio_mem_Icc ha _ _ _)
  have hlim := (tendsto_integral_log_of_measure_Iio_le_mul (C₂ := 1) (K := 1 + 3 / β)
    (Eventually.of_forall fun p => le_antisymm prob_le_one ((hsupp p).ge.trans
      (measure_mono Set.Icc_subset_Ici_self)))
    (Eventually.of_forall fun p => by
      simpa using lintegral_enorm_rpow_le_one_of_measure_Icc (hsupp p) zero_le_two)
    (by positivity) ?_ (tendsto_transportCost_map_colRatio_steps hα.le hβ0.le hlim_u)).neg
  · intro ε hε
    have h := hlim.eventually (Metric.closedBall_mem_nhds _ hε)
    rw [eventually_inf_principal, eventually_comap] at h
    filter_upwards [h] with n hn j hj
    have h := hn (n, j) rfl hj
    rwa [integral_map (hm (n, j)).aemeasurable measurable_log.aestronglyMeasurable,
      Real.dist_eq] at h
  · have hγ := (tendsto_natCast_atTop_atTop.const_mul_atTop hβ0).eventually_ge_atTop (1 : ℝ)
    refine Eventually.filter_mono inf_le_left (eventually_comap.2 ?_)
    filter_upwards [eventually_ge_atTop 1, hγ] with n hn hγ p hp t ht
    subst hp
    have hn' : (1 : ℝ) ≤ p.1 := Nat.one_le_cast.2 hn
    have hfl := Nat.lt_floor_add_one ((p.1 : ℝ) * (1 + α))
    have hle : p.1 ≤ ⌊(p.1 : ℝ) * (1 + α)⌋₊ :=
      Nat.le_floor (le_mul_of_one_le_right p.1.cast_nonneg (by linarith))
    rw [Measure.map_apply (hm p) measurableSet_Iio]
    refine (measure_colRatio_lt_le_of_slack (by push_cast; linarith) ?_ (mem_univ _) ht).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · simp only [card_univ, Fintype.card_fin]
      rw [Nat.cast_sub (by omega)]
      push_cast
      nlinarith [p.2.cast_nonneg (α := ℝ)]
    · rw [card_univ, Fintype.card_fin]
      refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) ht.le
      rw [div_le_div_iff₀ (by positivity) hβ0]
      push_cast
      nlinarith

end SpinGlasses
