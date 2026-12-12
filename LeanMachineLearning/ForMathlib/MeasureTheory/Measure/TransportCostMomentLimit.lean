/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostWeakLimit
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ExtOfMomentsSeparating

/-!
# Weak asymptotic invariance and tightness give convergence of the transport cost

Let `Y` be a complete separable metric space of finite diameter and `T` a map of probability
measures that is sequentially continuous for the transport cost of the distance (for instance a
Lipschitz map). Let `μ N` be a tight sequence
of probability measures such that for a separating family `g f : Y → [-1, 1]` of 1-Lipschitz
functions every moment `∫ ∏_{s} g (f s) d(μ N) - ∫ ∏_{s} g (f s) d(T (μ N))` tends to `0`. Then
`W (μ N, T (μ N)) → 0` (`tendsto_transportCost_of_moments`). This is the proof of Talagrand's
Theorem 6.7.13: a subsequence along which the transport cost stays above `ε` has a further
subsequence converging for the transport cost to some `ν` (Prokhorov and
`exists_tendsto_transportCost_subseq`); `T ν` is the limit of `T (μ N)`; the moments of `ν` and
`T ν` agree, so `ν = T ν` (`ext_of_integral_prod_eq_of_isTight`), a contradiction.

## Main declarations

* `MeasureTheory.lipschitzWith_list_prod`: moments are Lipschitz.
* `MeasureTheory.tendsto_integral_of_tendsto_transportCost`.
* `MeasureTheory.tendsto_transportCost_of_moments`: the abstract theorem, for a sequentially
  continuous `T`.
* `MeasureTheory.tendsto_transportCost_of_moments_of_lipschitz`: the Lipschitz case.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MeasureTheory

variable {Y : Type*} [MetricSpace Y] {𝔉 : Type*}

/-- **Moments are Lipschitz.** A product of `n` functions bounded by `1` that are `1`-Lipschitz is
bounded by `1` and `n`-Lipschitz. -/
theorem lipschitzWith_list_prod (g : 𝔉 → Y → ℝ) (hg : ∀ f y, |g f y| ≤ 1)
    (hg1 : ∀ f, LipschitzWith 1 (g f)) (l : List 𝔉) :
    (∀ y, |(l.map fun f => g f y).prod| ≤ 1) ∧
      LipschitzWith l.length fun y => (l.map fun f => g f y).prod := by
  induction l with
  | nil => exact ⟨fun y => by simp, by simp⟩
  | cons f l ih =>
    obtain ⟨hb, hl⟩ := ih
    refine ⟨fun y => ?_, ?_⟩
    · simp only [List.map_cons, List.prod_cons, abs_mul]
      calc |g f y| * |(l.map fun f => g f y).prod| ≤ 1 * 1 :=
            mul_le_mul (hg f y) (hb y) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · refine LipschitzWith.of_dist_le_mul fun y y' => ?_
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, Real.dist_eq]
      have h1 : |g f y - g f y'| ≤ dist y y' := by
        simpa [Real.dist_eq] using (hg1 f).dist_le_mul y y'
      have h2 : |(l.map fun f => g f y).prod - (l.map fun f => g f y').prod| ≤
          l.length * dist y y' := by
        simpa [Real.dist_eq] using hl.dist_le_mul y y'
      calc |g f y * (l.map fun f => g f y).prod - g f y' * (l.map fun f => g f y').prod|
          = |g f y * ((l.map fun f => g f y).prod - (l.map fun f => g f y').prod) +
              (g f y - g f y') * (l.map fun f => g f y').prod| := by ring_nf
        _ ≤ |g f y| * |(l.map fun f => g f y).prod - (l.map fun f => g f y').prod| +
              |g f y - g f y'| * |(l.map fun f => g f y').prod| := by
              refine (abs_add_le _ _).trans_eq ?_
              rw [abs_mul, abs_mul]
        _ ≤ 1 * (l.length * dist y y') + dist y y' * 1 := by
              gcongr
              · exact hg f y
              · exact hb y'
        _ = (l.length + 1) * dist y y' := by ring

section Limit

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **Lipschitz functions are continuous for the transport cost.** If `W (ρ k, ρ) → 0` and `G` is
Lipschitz and bounded, then `∫ G dρ k → ∫ G dρ`. -/
theorem tendsto_integral_of_tendsto_transportCost {ι : Type*} {L : Filter ι} {K : ℝ≥0}
    {G : Y → ℝ} (hG : LipschitzWith K G) (hGb : ∀ y, |G y| ≤ 1) (ρs : ι → Measure Y)
    [∀ i, IsProbabilityMeasure (ρs i)] (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (h : Tendsto (fun i => transportCost (fun a b : Y => edist a b) (ρs i) ρ) L (𝓝 0)) :
    Tendsto (fun i => ∫ y, G y ∂ρs i) L (𝓝 (∫ y, G y ∂ρ)) := by
  have hint : ∀ ρ' : Measure Y, IsProbabilityMeasure ρ' → Integrable G ρ' := fun ρ' _ =>
    Integrable.of_bound hG.continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun y => by simpa using hGb y)
  have hK : LipschitzWith (max K 1) G := hG.weaken (le_max_left _ _)
  have hK0 : max K 1 ≠ 0 := by positivity
  have h1 : ∀ i, ENNReal.ofReal |∫ y, G y ∂ρs i - ∫ y, G y ∂ρ| ≤
      (max K 1 : ℝ≥0) * transportCost (fun a b : Y => edist a b) (ρs i) ρ := fun i =>
    ofReal_abs_integral_sub_le_transportCost hK0 hK (hint _ inferInstance) (hint _ inferInstance)
  have h2 : Tendsto (fun i => ENNReal.ofReal |∫ y, G y ∂ρs i - ∫ y, G y ∂ρ|) L (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by have := ENNReal.Tendsto.const_mul (a := ((max K 1 : ℝ≥0) : ℝ≥0∞)) h
            (Or.inr ENNReal.coe_ne_top)
          rwa [mul_zero] at this) (fun _ => zero_le) h1
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  simp only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero] at h3
  exact (tendsto_sub_nhds_zero_iff).1 (tendsto_zero_iff_abs_tendsto_zero _ |>.2 h3)

end Limit

section Main

variable [CompleteSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [StandardBorelSpace Y] [Nonempty Y]

/-- **Theorem 6.7.13, abstract form.** Let `Y` be a complete separable metric space of finite
diameter, `T` a map of probability measures that is sequentially continuous for the transport cost
`W` of the distance (`W (ρ k, ρ) → 0` implies `W (T (ρ k), T ρ) → 0`), `g f` a separating family of
`1`-Lipschitz functions with values in `[-1, 1]`, and `μ n` a tight sequence of probability
measures with `∫ ∏ g (f s) dμ n - ∫ ∏ g (f s) d(T (μ n)) → 0` for every finite list of indices.
Then `W (μ n, T (μ n)) → 0`. Neither uniqueness of a fixed point nor a contraction is used: only
the convergence of the images `T (μ (a k))` along the extracted subsequence. -/
theorem tendsto_transportCost_of_moments {D : ℝ≥0∞} (hD : ∀ x y : Y, edist x y ≤ D)
    (hDt : D ≠ ⊤) (T : Measure Y → Measure Y)
    (hT : ∀ ρ : Measure Y, IsProbabilityMeasure ρ → IsProbabilityMeasure (T ρ))
    (hTc : ∀ (ρs : ℕ → Measure Y) (ρ : Measure Y), (∀ k, IsProbabilityMeasure (ρs k)) →
      IsProbabilityMeasure ρ →
      Tendsto (fun k => transportCost (fun a b : Y => edist a b) (ρs k) ρ) atTop (𝓝 0) →
      Tendsto (fun k => transportCost (fun a b : Y => edist a b) (T (ρs k)) (T ρ)) atTop (𝓝 0))
    (g : 𝔉 → C(Y, ℝ)) (hg : ∀ f y, |g f y| ≤ 1) (hg1 : ∀ f, LipschitzWith 1 (g f))
    (hsep : ∀ y y', y ≠ y' → ∃ f, g f y ≠ g f y') (μ : ℕ → ProbabilityMeasure Y)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set Y, IsCompact K ∧ ∀ n, (μ n : Measure Y) Kᶜ ≤ ε)
    (hmom : ∀ l : List 𝔉, Tendsto (fun n => ∫ y, (l.map fun f => g f y).prod ∂(μ n : Measure Y) -
      ∫ y, (l.map fun f => g f y).prod ∂(T (μ n : Measure Y))) atTop (𝓝 0)) :
    Tendsto (fun n => transportCost (fun a b : Y => edist a b) (μ n : Measure Y)
      (T (μ n : Measure Y))) atTop (𝓝 0) := by
  by_contra hcon
  rw [ENNReal.tendsto_nhds_zero] at hcon
  push Not at hcon
  obtain ⟨ε, hε, hfreq⟩ := hcon
  obtain ⟨φ, hφ, hφε⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨ψ, ν, hψ, hlimw, hlimW⟩ := exists_tendsto_transportCost_subseq hD hDt
    (fun k => μ (φ k)) fun ε hε => (htight ε hε).imp fun K hK => ⟨hK.1, fun k => hK.2 _⟩
  set a : ℕ → ℕ := fun k => φ (ψ k) with ha
  have ha_mono : Tendsto a atTop atTop := (hφ.comp hψ).tendsto_atTop
  have hν : IsProbabilityMeasure (ν : Measure Y) := inferInstance
  have hTν : IsProbabilityMeasure (T (ν : Measure Y)) := hT _ hν
  have hTa : ∀ k, IsProbabilityMeasure (T (μ (a k) : Measure Y)) := fun k => hT _ inferInstance
  set W : Measure Y → Measure Y → ℝ≥0∞ := fun x y => transportCost (fun a b : Y => edist a b) x y
    with hW
  -- the images converge
  have hlimT : Tendsto (fun k => W (T (μ (a k) : Measure Y)) (T (ν : Measure Y))) atTop (𝓝 0) :=
    hTc (fun k => (μ (a k) : Measure Y)) ν (fun k => inferInstance) hν hlimW
  -- the moments of `ν` and `T ν` agree
  have hmomν : ∀ l : List 𝔉, ∫ y, (l.map fun f => g f y).prod ∂(ν : Measure Y) =
      ∫ y, (l.map fun f => g f y).prod ∂(T (ν : Measure Y)) := fun l => by
    obtain ⟨hb, hlip⟩ := lipschitzWith_list_prod (fun f y => g f y) hg hg1 l
    have h1 := tendsto_integral_of_tendsto_transportCost hlip hb
      (fun k => (μ (a k) : Measure Y)) (ν : Measure Y) hlimW
    have h2 := tendsto_integral_of_tendsto_transportCost hlip hb
      (fun k => T (μ (a k) : Measure Y)) (T (ν : Measure Y)) hlimT
    have h3 := (hmom l).comp ha_mono
    have := tendsto_nhds_unique (h1.sub h2) h3
    linarith
  have hνt : ∀ ρ : Measure Y, IsProbabilityMeasure ρ → ∀ ε : ℝ, 0 < ε →
      ∃ K : Set Y, IsCompact K ∧ (ρ Kᶜ).toReal ≤ ε := fun ρ hρ ε hε' => by
    have := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := ρ))) (ENNReal.ofReal ε) (by simpa using hε')
    obtain ⟨K, hK, hKρ⟩ := this
    exact ⟨K, hK, ENNReal.toReal_le_of_le_ofReal hε'.le (hKρ ρ rfl)⟩
  have hfix : (ν : Measure Y) = T (ν : Measure Y) :=
    ext_of_integral_prod_eq_of_isTight g hg hsep _ _ (hνt _ hν) (hνt _ hTν) hmomν
  -- the cost between `ν` and `T ν` is at least `ε`
  have hge : ε ≤ W (ν : Measure Y) (T (ν : Measure Y)) := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < ε - W (ν : Measure Y) (T (ν : Measure Y)) := tsub_pos_of_lt hlt
    have hsmall : Tendsto (fun k => W (μ (a k) : Measure Y) (ν : Measure Y) +
        W (T (μ (a k) : Measure Y)) (T (ν : Measure Y))) atTop (𝓝 0) := by
      simpa using hlimW.add hlimT
    obtain ⟨k, hk⟩ := (hsmall.eventually_lt_const hpos).exists
    have t1 := transportCost_edist_triangle (μ (a k) : Measure Y) (ν : Measure Y)
      (T (μ (a k) : Measure Y))
    have t2 := transportCost_edist_triangle (ν : Measure Y) (T (ν : Measure Y))
      (T (μ (a k) : Measure Y))
    rw [transportCost_edist_comm (T (ν : Measure Y))] at t2
    have h3 : ε < W (μ (a k) : Measure Y) (T (μ (a k) : Measure Y)) := hφε (ψ k)
    have h4 := ENNReal.add_lt_add_right (hlt.trans_le le_top).ne hk
    rw [tsub_add_cancel_of_le hlt.le] at h4
    have h5 : W (μ (a k) : Measure Y) (T (μ (a k) : Measure Y)) ≤
        W (μ (a k) : Measure Y) (ν : Measure Y) +
          W (T (μ (a k) : Measure Y)) (T (ν : Measure Y)) +
          W (ν : Measure Y) (T (ν : Measure Y)) := by
      calc _ ≤ W (μ (a k) : Measure Y) (ν : Measure Y) + W (ν : Measure Y) (T (μ (a k) : Measure Y))
            := t1
        _ ≤ W (μ (a k) : Measure Y) (ν : Measure Y) +
            (W (ν : Measure Y) (T (ν : Measure Y)) +
              W (T (μ (a k) : Measure Y)) (T (ν : Measure Y))) := add_le_add le_rfl t2
        _ = _ := by ring
    exact (h3.trans_le h5).not_ge (le_of_lt h4)
  rw [← hfix] at hge
  simp only [hW, transportCost_self, nonpos_iff_eq_zero] at hge
  exact hε.ne' hge

/-- A transport limit of approximate fixed points is a fixed point if the images converge
to the image of the limit. -/
theorem eq_of_tendsto_transportCost_and_tendsto_image {Y : Type*} [PseudoEMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [StandardBorelSpace Y] [Nonempty Y] {μ : ℕ → Measure Y} {ν : Measure Y}
    {T : Measure Y → Measure Y} [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    [∀ n, IsFiniteMeasure (T (μ n))] [IsFiniteMeasure (T ν)]
    (hμ : Tendsto (fun n => transportCost edist (μ n) ν) atTop (𝓝 0))
    (hT : Tendsto (fun n => transportCost edist (T (μ n)) (T ν)) atTop (𝓝 0))
    (hfix : Tendsto (fun n => transportCost edist (μ n) (T (μ n))) atTop (𝓝 0)) :
    T ν = ν := by
  apply eq_of_transportCost_edist_eq_zero
  rw [transportCost_edist_comm]
  apply le_antisymm _ bot_le
  have hlim := (hμ.add (hfix.add hT))
  simp only [add_zero] at hlim
  apply ge_of_tendsto' hlim
  intro n
  calc
    _ ≤ transportCost edist ν (μ n) + transportCost edist (μ n) (T ν) :=
      transportCost_edist_triangle ν (μ n) (T ν)
    _ ≤ _ := by
      rw [transportCost_edist_comm ν (μ n)]
      exact add_le_add le_rfl (transportCost_edist_triangle (μ n) (T (μ n)) (T ν))

/-- **Theorem 6.7.13 for a Lipschitz operator.** The case of `tendsto_transportCost_of_moments` in
which `T` is `Λ`-Lipschitz for the transport cost: Lipschitz maps are sequentially continuous. -/
theorem tendsto_transportCost_of_moments_of_lipschitz {D : ℝ≥0∞} (hD : ∀ x y : Y, edist x y ≤ D)
    (hDt : D ≠ ⊤) (T : Measure Y → Measure Y)
    (hT : ∀ ρ : Measure Y, IsProbabilityMeasure ρ → IsProbabilityMeasure (T ρ)) {Λ : ℝ≥0∞}
    (hΛ : Λ ≠ ⊤)
    (hTΛ : ∀ ρ ρ' : Measure Y, IsProbabilityMeasure ρ → IsProbabilityMeasure ρ' →
      transportCost (fun a b : Y => edist a b) (T ρ) (T ρ') ≤
        Λ * transportCost (fun a b : Y => edist a b) ρ ρ')
    (g : 𝔉 → C(Y, ℝ)) (hg : ∀ f y, |g f y| ≤ 1) (hg1 : ∀ f, LipschitzWith 1 (g f))
    (hsep : ∀ y y', y ≠ y' → ∃ f, g f y ≠ g f y') (μ : ℕ → ProbabilityMeasure Y)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set Y, IsCompact K ∧ ∀ n, (μ n : Measure Y) Kᶜ ≤ ε)
    (hmom : ∀ l : List 𝔉, Tendsto (fun n => ∫ y, (l.map fun f => g f y).prod ∂(μ n : Measure Y) -
      ∫ y, (l.map fun f => g f y).prod ∂(T (μ n : Measure Y))) atTop (𝓝 0)) :
    Tendsto (fun n => transportCost (fun a b : Y => edist a b) (μ n : Measure Y)
      (T (μ n : Measure Y))) atTop (𝓝 0) :=
  tendsto_transportCost_of_moments hD hDt T hT (fun ρs ρ hρs hρ h =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by have := ENNReal.Tendsto.const_mul (a := Λ) h (Or.inr hΛ)
          rwa [mul_zero] at this) (fun _ => zero_le) fun k => hTΛ _ _ (hρs k) hρ)
    g hg hg1 hsep μ htight hmom

end Main

end MeasureTheory
