/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.FixedPoint
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic

/-!
# The auxiliary laws and the cavity operators (Talagrand, Propositions 7.6.4 and 7.6.6)

Let `μ'_N` and `ν'_N` be the auxiliary laws of Section 7.5 of Talagrand's *Mean Field Models for
Spin Glasses* (Volume I), for `N` rows and `M = ⌊N(1 + α)⌋` columns. We prove, for small `β`:

* **(7.85), `tendsto_transportCost_nuPrime_rowRatioLimitLaw_muPrime`:** `Δ(ν'_N, A(μ'_N)) → 0`;
* **(7.89), `tendsto_transportCost_muPrime_columnRatioLimitLaw_nuPrime`:** `Δ(μ'_N, B(ν'_N)) → 0`.

Both statements include that the images `A(μ'_N)` and `B(ν'_N)` exist and are unique for all large
`N`. The operators are given by the relations `IsRowRatioLimitLaw` and `IsColumnRatioLimitLaw`.

The book proves (7.85) and (7.89) first and derives Theorem 7.1.2 from them. Here the order is
reversed: the proof of Theorem 7.1.2 in `FixedPoint.lean` uses the two statements along
subsequences only, and the full statements follow from `Δ(μ'_N, μ) → 0`, `Δ(ν'_N, ν) → 0` and the
continuity of the two operators (`tendsto_transportCost_of_isRowRatioLimitLaw`,
`tendsto_transportCost_of_isColumnRatioLimitLaw`).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.6,
  Propositions 7.6.4 and 7.6.6.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped EmbeddingSum ENNReal SpinGlasses.Assignment

namespace SpinGlasses

/-- The auxiliary law `μ'_N`: the law of `(1 + ∑ₖ a(k) w(k))⁻¹` for fresh weights `a`, where `w`
are the row ratios of an independent `N × ⌊N(1 + α)⌋` system at weight scale `β N`. -/
local macro "muPrime[" α:term ", " β:term ", " N:term "]" : term =>
  `((weightMatrixLaw[Fin $N, Fin ⌊($N : ℝ) * (1 + $α)⌋₊, $β * $N].prod
      (Measure.pi fun _ : Fin $N => weightLaw[$β * $N])).map
    fun p => (1 + ∑ k : Fin $N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)

/-- The auxiliary law `ν'_N`: the law of `(∑ⱼ a(j) u(j))⁻¹` for fresh weights `a`, where `u` are
the column ratios of an independent `N × ⌊N(1 + α)⌋` system at weight scale `β N`. -/
local macro "nuPrime[" α:term ", " β:term ", " N:term "]" : term =>
  `((weightMatrixLaw[Fin $N, Fin ⌊($N : ℝ) * (1 + $α)⌋₊, $β * $N].prod
      (Measure.pi fun _ : Fin ⌊($N : ℝ) * (1 + $α)⌋₊ => weightLaw[$β * $N])).map
    fun p => (∑ j : Fin ⌊($N : ℝ) * (1 + $α)⌋₊,
      p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹)

/-! ### Continuity of the operators `A` and `B` -/

/-- A probability measure on a bounded interval has an integrable first moment. -/
private lemma integrable_id_of_measure_Icc {θ : Measure ℝ} [IsProbabilityMeasure θ] {a b : ℝ}
    (hθ : θ (Icc a b) = 1) : Integrable (fun x : ℝ => x) θ :=
  Integrable.of_mem_Icc a b measurable_id.aemeasurable
    ((mem_ae_iff_prob_eq_one measurableSet_Icc).2 hθ)

/-- **The operator `A` is continuous for `Δ`.** Let `ν = A(μ)`, and `νs i = A(μs i)` for all large
`i`, where the two relations may hold with different constants. If `Δ(μs i, μ) → 0`, then
`Δ(νs i, ν) → 0`. This follows from the Lipschitz bound (7.83), since
`(∫ x dμ - ∫ x dμ')² ≤ Δ(μ, μ')`. -/
theorem tendsto_transportCost_of_isRowRatioLimitLaw {ι : Type*} {l : Filter ι}
    {α α₀ κ β K L L' K₁ L₁ L₂ : ℝ} (hα : 0 < α) (hα₀ : 0 < α₀) (hκ : 1 + α ≤ κ)
    (hβ0 : 0 < β) (hβ : β ≤ α₀ / 160) {μ ν : Measure ℝ} {μs νs : ι → Measure ℝ}
    [IsProbabilityMeasure μ] (hμs : μ (Icc (0 : ℝ) 1) = 1) (hμm : α₀ / 4 ≤ ∫ x, x ∂μ)
    (hν : IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ ν)
    (hμsp : ∀ᶠ i in l, IsProbabilityMeasure (μs i) ∧ μs i (Icc (0 : ℝ) 1) = 1)
    (hνs : ∀ᶠ i in l, IsRowRatioLimitLaw α α₀ κ β K L L' (μs i) (νs i))
    (hlim : Tendsto (fun i => transportCost (fun x y : ℝ => edist x y ^ 2) (μs i) μ) l (𝓝 0)) :
    Tendsto (fun i => transportCost (fun x y : ℝ => edist x y ^ 2) (νs i) ν) l (𝓝 0) := by
  let C₁ : ℝ≥0∞ := ENNReal.ofReal (2 * max (max L₁ L) 0 * β ^ 2)
  let C₂ : ℝ≥0∞ := ENNReal.ofReal (4 * max (max L₂ L') 0 * β ^ 3)
  have hbound : ∀ᶠ i in l, transportCost (fun x y : ℝ => edist x y ^ 2) (νs i) ν ≤
      (C₁ + C₂) * transportCost (fun x y : ℝ => edist x y ^ 2) (μs i) μ := by
    filter_upwards [hμsp, hνs] with i ⟨hp, hs⟩ hi
    have hmean := ofReal_sq_integral_sub_le_transportCost (g := fun x : ℝ => x) (μ := μ)
      (ν := μs i) LipschitzWith.id (integrable_id_of_measure_Icc hμs)
      (integrable_id_of_measure_Icc hs)
    rw [ENNReal.coe_one, one_pow, one_mul] at hmean
    rw [transportCost_edist_sq_comm (νs i), transportCost_edist_sq_comm (μs i)]
    refine (transportCost_edist_sq_le_of_isRowRatioLimitLaw hα hα₀ hκ hβ0 hβ (le_max_right _ 0)
      hμs hμm (hν.mono hβ0.le (le_max_left K₁ K) ((le_max_left L₁ L).trans (le_max_left _ 0))
        ((le_max_left L₂ L').trans (le_max_left _ _)))
      (hi.mono hβ0.le (le_max_right K₁ K) ((le_max_right L₁ L).trans (le_max_left _ _))
        ((le_max_right L₂ L').trans (le_max_left _ _)))).trans ?_
    rw [add_mul, ENNReal.ofReal_mul (by positivity)]
    gcongr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => zero_le) hbound
  simpa using ENNReal.Tendsto.const_mul (a := C₁ + C₂) hlim
    (Or.inr (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩))

/-- **The operator `B` is continuous for `Δ`.** Let `μ = B(ν)`, where `ν` has a finite second
moment, and `μs i = B(νs i)` for all large `i`. If `Δ(νs i, ν) → 0`, then `Δ(μs i, μ) → 0`. This
follows from the Lipschitz bound (7.88). -/
theorem tendsto_transportCost_of_isColumnRatioLimitLaw {ι : Type*} {l : Filter ι} {β : ℝ}
    (hβ0 : 0 < β) {μ ν : Measure ℝ} {μs νs : ι → Measure ℝ} [IsProbabilityMeasure ν]
    (hνs : ν (Ici (0 : ℝ)) = 1) (hν2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν ≠ ⊤)
    (hμ : IsColumnRatioLimitLaw β ν μ)
    (hμs : ∀ᶠ i in l, IsColumnRatioLimitLaw β (νs i) (μs i))
    (hlim : Tendsto (fun i => transportCost (fun x y : ℝ => edist x y ^ 2) (νs i) ν) l (𝓝 0)) :
    Tendsto (fun i => transportCost (fun x y : ℝ => edist x y ^ 2) (μs i) μ) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => zero_le)
    (h := fun i => ENNReal.ofReal (128 / β ^ 2) *
      transportCost (fun x y : ℝ => edist x y ^ 2) (νs i) ν) (hμs.mono fun i hi => ?_)
  · simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (128 / β ^ 2)) hlim
      (Or.inr ENNReal.ofReal_ne_top)
  · rw [transportCost_edist_sq_comm (μs i), transportCost_edist_sq_comm (νs i)]
    exact transportCost_edist_sq_le_of_isColumnRatioLimitLaw hβ0 hνs hν2 hμ hi

/-- Two families of laws with the same `Δ`-limit are asymptotically at `Δ`-distance zero. -/
theorem tendsto_transportCost_edist_sq_of_tendsto_of_tendsto {X ι : Type*} [MeasurableSpace X]
    [PseudoEMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    [Nonempty X] {l : Filter ι} {θs ρs : ι → Measure X} {η : Measure X} [IsFiniteMeasure η]
    (hθ : Tendsto (fun i => transportCost (fun x y : X => edist x y ^ 2) (θs i) η) l (𝓝 0))
    (hρ : Tendsto (fun i => transportCost (fun x y : X => edist x y ^ 2) (ρs i) η) l (𝓝 0)) :
    Tendsto (fun i => transportCost (fun x y : X => edist x y ^ 2) (θs i) (ρs i)) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
    fun i => transportCost_edist_sq_le_two_mul_add (θs i) η (ρs i)
  simp_rw [transportCost_edist_sq_comm η]
  simpa using ENNReal.Tendsto.const_mul (hθ.add hρ) (Or.inr (ENNReal.ofNat_ne_top (n := 2)))

/-! ### The limits (7.85) and (7.89) -/

/-- **Talagrand, Proposition 7.6.4: `Δ(ν'_N, A(μ'_N)) → 0` (7.85).** For every `α > 0` there are
constants `K₁, L₁, L₂` and `β₀ > 0` such that for every `β ∈ (0, β₀]`:

1. for all large `N` there is a probability measure `ρ` on `[0, ∞)` with `ρ = A(μ'_N)`, that is,
   with the property (7.82), and every probability measure `ρ₂` with `ρ₂ = A(μ'_N)`, for any
   constants in (7.82), is equal to `ρ`;
2. if `ρ N` is a probability measure with `ρ N = A(μ'_N)` for all large `N`, then
   `Δ(ν'_N, ρ N) → 0`. -/
theorem tendsto_transportCost_nuPrime_rowRatioLimitLaw_muPrime {α : ℝ} (hα : 0 < α) :
    ∃ K₁ L₁ L₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ L₁ ∧ 0 ≤ L₂ ∧ ∃ β₀ > 0, ∀ β ∈ Set.Ioc 0 β₀,
      (∀ᶠ N : ℕ in atTop, ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ (Ici (0 : ℝ)) = 1 ∧
        IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ muPrime[α, β, N] ρ ∧
        ∀ (K L L' : ℝ) (ρ₂ : Measure ℝ), IsProbabilityMeasure ρ₂ →
          IsRowRatioLimitLaw α (min α 1) (1 + α) β K L L' muPrime[α, β, N] ρ₂ → ρ₂ = ρ) ∧
      ∀ (K L L' : ℝ) (ρ : ℕ → Measure ℝ),
        (∀ᶠ N : ℕ in atTop,
          IsRowRatioLimitLaw α (min α 1) (1 + α) β K L L' muPrime[α, β, N] (ρ N)) →
        Tendsto (fun N : ℕ => transportCost (fun x y : ℝ => edist x y ^ 2)
          nuPrime[α, β, N] (ρ N)) atTop (𝓝 0) := by
  have hα₀ : 0 < min α 1 := lt_min hα one_pos
  have hα₀_mean := min_one_div_four_lt_div_one_add hα
  obtain ⟨_, _, _, -, -, -, β₁, hβ₁, hfix⟩ := existsUnique_assignment_fixedPoint_and_tendsto hα
  obtain ⟨K₁, L₁, L₂, _, hK₁, hL₁, hL₂, -, hA⟩ :=
    exists_isRowRatioLimitLaw α (min α 1) (1 + α) hα hα₀ le_rfl
  refine ⟨K₁, L₁, L₂, hK₁, hL₁, hL₂, min β₁ (min α 1 / 160), lt_min hβ₁ (by positivity),
    fun β ⟨hβ0, hβ⟩ => ?_⟩
  have hβ160 : β ≤ min α 1 / 160 := hβ.trans (min_le_right _ _)
  obtain ⟨μ, ν, hμp, hμs, hμm, hνp, -, -, hν, -, -, hμ'_lim, hν'_lim, -, -⟩ :=
    hfix β ⟨hβ0, hβ.trans (min_le_left _ _)⟩
  have hμ' (N : ℕ) : IsProbabilityMeasure muPrime[α, β, N] ∧
      muPrime[α, β, N] (Icc (0 : ℝ) 1) = 1 := isProbabilityMeasure_and_support_muPrime hβ0 N
  have hμ'p (N : ℕ) : IsProbabilityMeasure muPrime[α, β, N] := (hμ' N).1
  have hmean : ∀ᶠ N : ℕ in atTop, min α 1 / 4 ≤ ∫ x, x ∂muPrime[α, β, N] := by
    have h := tendsto_integral_of_tendsto_transportCost_edist_sq hμ'_lim
      (g := fun x : ℝ => x) LipschitzWith.id
      (fun N => integrable_id_of_measure_Icc (hμ' N).2) (integrable_id_of_measure_Icc hμs)
    rw [hμm] at h
    exact h.eventually (Ici_mem_nhds hα₀_mean)
  constructor
  · filter_upwards [hmean] with N hN
    obtain ⟨ρ, hρp, hρs, -, hρ⟩ := (hA hβ0 hβ160).1 (hμ' N).2 hN
    exact ⟨ρ, hρp, hρs, hρ, fun K L L' ρ₂ hρ₂p hρ₂ =>
      hρ₂.eq hα hα₀ le_rfl hβ0 hβ160 (hμ' N).2 hN hρ⟩
  · intro K L L' ρ hρ
    exact tendsto_transportCost_edist_sq_of_tendsto_of_tendsto hν'_lim
      (tendsto_transportCost_of_isRowRatioLimitLaw hα hα₀ le_rfl hβ0 hβ160 hμs
        (hμm ▸ hα₀_mean.le) hν (Eventually.of_forall hμ') hρ hμ'_lim)

/-- **Talagrand, Proposition 7.6.6: `Δ(μ'_N, B(ν'_N)) → 0` (7.89).** For every `α > 0` there is
`β₀ > 0` such that for every `β ∈ (0, β₀]`:

1. for all large `N` there is a probability measure `σ` on `[0, 1]` with `σ = B(ν'_N)`, that is,
   with the property (7.87), and it is the only probability measure with this property;
2. if `σ N = B(ν'_N)` for all large `N`, then `Δ(μ'_N, σ N) → 0`. -/
theorem tendsto_transportCost_muPrime_columnRatioLimitLaw_nuPrime {α : ℝ} (hα : 0 < α) :
    ∃ β₀ > 0, ∀ β ∈ Set.Ioc 0 β₀,
      (∀ᶠ N : ℕ in atTop, ∃ σ : Measure ℝ, IsProbabilityMeasure σ ∧ σ (Icc (0 : ℝ) 1) = 1 ∧
        IsColumnRatioLimitLaw β nuPrime[α, β, N] σ ∧
        ∀ σ₂ : Measure ℝ, IsProbabilityMeasure σ₂ →
          IsColumnRatioLimitLaw β nuPrime[α, β, N] σ₂ → σ₂ = σ) ∧
      ∀ σ : ℕ → Measure ℝ,
        (∀ᶠ N : ℕ in atTop, IsColumnRatioLimitLaw β nuPrime[α, β, N] (σ N)) →
        Tendsto (fun N : ℕ => transportCost (fun x y : ℝ => edist x y ^ 2)
          muPrime[α, β, N] (σ N)) atTop (𝓝 0) := by
  obtain ⟨_, _, _, -, -, -, β₁, hβ₁, hfix⟩ := existsUnique_assignment_fixedPoint_and_tendsto hα
  refine ⟨min β₁ (min (α / 80) 2), lt_min hβ₁ (lt_min (by positivity) two_pos),
    fun β ⟨hβ0, hβ⟩ => ?_⟩
  have hβ80 : β ≤ α / 80 := hβ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hβ2 : β ≤ 2 := hβ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨μ, ν, hμp, -, -, hνp, hνs, hν2, -, hμ, -, hμ'_lim, hν'_lim, -, -⟩ :=
    hfix β ⟨hβ0, hβ.trans (min_le_left _ _)⟩
  constructor
  · filter_upwards [eventually_assignment_sizes hα hβ0] with N ⟨hγ, _, hMN, _, hgap, _⟩
    obtain ⟨hν'p, hν's, hν'4⟩ :=
      isProbabilityMeasure_and_moment_nuPrime hα hβ0 hβ80 hγ (Nat.le_of_succ_le hMN) hgap
    have hν'2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂nuPrime[α, β, N] ≠ ⊤ :=
      (lintegral_rpow_lt_top_of_exponent_le zero_le_two (by norm_num)
        (hν'4.trans_lt ENNReal.ofReal_lt_top)).ne
    obtain ⟨σ, hσp, hσs, hσ⟩ := (exists_isColumnRatioLimitLaw hβ0 hβ2).1 hν's hν'2
    exact ⟨σ, hσp, hσs, hσ, fun σ₂ hσ₂p hσ₂ => hσ₂.eq hβ0 hν's hν'2 hσ⟩
  · intro σ hσ
    exact tendsto_transportCost_edist_sq_of_tendsto_of_tendsto hμ'_lim
      (tendsto_transportCost_of_isColumnRatioLimitLaw hβ0 hνs hν2.ne hμ hσ hν'_lim)

end SpinGlasses
