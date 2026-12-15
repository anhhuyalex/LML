/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LintegralPowJensen
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Empirical
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# The quadratic transport cost

Talagrand's Chapter 7 measures the distance between laws on `ℝ` by the quadratic transport cost
`Δ(μ, ν) = inf E (X - Y)²` over couplings (Eq. (A.66) with the cost `d²`); here it is
`transportCost (fun x y => edist x y ^ 2)`. The book uses that `Δ^{1/2}` is a distance (Kantorovich
duality, Eq. (A.74)) only through the inequality (7.72), which we prove directly from the gluing
triangle inequality for general costs, together with the comparisons with the first-moment cost
`W₁ = transportCost edist`.

## Main declarations

* `MeasureTheory.transportCost_const_mul`, `MeasureTheory.transportCost_le_mul_add`: scaling, and
  the quasi-triangle inequality for costs with `c₃ x z ≤ K (c₁ x y + c₂ y z)`.
* `MeasureTheory.transportCost_pow_le`: Jensen, `(transportCost c)^n ≤ transportCost (c^n)` for
  probability measures.
* `MeasureTheory.transportCost_edist_sq_le_two_mul_add`: Talagrand (7.72),
  `Δ(μ, ρ) ≤ 2 (Δ(μ, ν) + Δ(ν, ρ))`.
* `MeasureTheory.eq_of_tendsto_transportCost_edist_sq`,
  `MeasureTheory.transportCost_edist_sq_le_two_mul_of_tendsto`: a `Δ`-limit is unique, and bounds
  pass to `Δ`-limits up to the factor `2` of (7.72).
* `MeasureTheory.transportCost_edist_sq_le`, `MeasureTheory.transportCost_edist_sq_le_mul`:
  `W₁² ≤ Δ`, and `Δ ≤ D W₁` on a space of diameter `D`.
* `MeasureTheory.ofReal_sq_integral_sub_le_transportCost`: Talagrand (7.61) for Lipschitz test
  functions, `(∫ g dμ - ∫ g dν)² ≤ K² Δ(μ, ν)`.
* `MeasureTheory.transportCost_edist_sq_map_min_le`: truncation at level `b` costs at most
  `∫ x⁴ / b²`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.5 and
  Appendix A.11.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

variable {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]

/-- Scaling the cost by a finite nonzero constant scales the transport cost. -/
theorem transportCost_const_mul {c : α → β → ℝ≥0∞} (hc : Measurable (Function.uncurry c))
    {a : ℝ≥0∞} (ha₀ : a ≠ 0) (ha : a ≠ ⊤) (μ : Measure α) (ν : Measure β) :
    transportCost (fun x y => a * c x y) μ ν = a * transportCost c μ ν := by
  simp only [transportCost, ENNReal.mul_iInf_of_ne ha₀ ha]
  refine iInf_congr fun π => iInf_congr fun _ => ?_
  exact lintegral_const_mul a hc

/-- **Quasi-triangle inequality.** If `c₃ x z ≤ K (c₁ x y + c₂ y z)` for all `x y z`, then the
transport costs satisfy the same inequality (`ν` finite, `ρ` on a standard Borel space). -/
theorem transportCost_le_mul_add [StandardBorelSpace γ] [Nonempty γ] {c₁ : α → β → ℝ≥0∞}
    {c₂ : β → γ → ℝ≥0∞} {c₃ : α → γ → ℝ≥0∞} (h₁ : Measurable (Function.uncurry c₁))
    (h₂ : Measurable (Function.uncurry c₂)) (h₃ : Measurable (Function.uncurry c₃))
    {K : ℝ≥0∞} (hK₀ : K ≠ 0) (hK : K ≠ ⊤) (h : ∀ x y z, c₃ x z ≤ K * (c₁ x y + c₂ y z))
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ) [IsFiniteMeasure ν] :
    transportCost c₃ μ ρ ≤ K * (transportCost c₁ μ ν + transportCost c₂ ν ρ) := by
  have := transportCost_le_add (c₁ := fun x y => K * c₁ x y) (c₂ := fun y z => K * c₂ y z)
    (h₁.const_mul K) (h₂.const_mul K) h₃ (fun x y z => (h x y z).trans_eq (mul_add _ _ _)) μ ν ρ
  rwa [transportCost_const_mul h₁ hK₀ hK, transportCost_const_mul h₂ hK₀ hK, ← mul_add] at this

/-- **Jensen for the transport cost.** For a probability measure `μ` and `n ≠ 0`, the `n`-th power
of the transport cost for `c` is at most the transport cost for `c ^ n`. -/
theorem transportCost_pow_le {c : α → β → ℝ≥0∞} (hc : Measurable (Function.uncurry c))
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) {n : ℕ} (hn : n ≠ 0) :
    transportCost c μ ν ^ n ≤ transportCost (fun x y => c x y ^ n) μ ν := by
  refine le_iInf₂ fun π hπ => ?_
  have : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ, hπ.1, measure_univ]⟩
  exact (pow_le_pow_left₀ zero_le (transportCost_le hπ.1 hπ.2) n).trans
    (pow_lintegral_le_lintegral_pow hc.aemeasurable hn)

section Quadratic

variable [PseudoEMetricSpace α] [BorelSpace α] [SecondCountableTopology α]

omit [BorelSpace α] [SecondCountableTopology α] in
/-- The quadratic transport cost is symmetric in its two measures. -/
theorem transportCost_edist_sq_comm (μ ν : Measure α) :
    transportCost (fun x y => edist x y ^ 2) μ ν =
      transportCost (fun x y => edist x y ^ 2) ν μ :=
  transportCost_comm (fun x y => by rw [edist_comm]) μ ν

/-- **Talagrand (7.72).** For the quadratic cost `edist ^ 2` on a second-countable standard Borel
space, `Δ(μ, ρ) ≤ 2 (Δ(μ, ν) + Δ(ν, ρ))`. This replaces the triangle inequality for `Δ^{1/2}`. -/
theorem transportCost_edist_sq_le_two_mul_add [StandardBorelSpace α] [Nonempty α]
    (μ ν ρ : Measure α) [IsFiniteMeasure ν] :
    transportCost (fun x y => edist x y ^ 2) μ ρ ≤
      2 * (transportCost (fun x y => edist x y ^ 2) μ ν +
        transportCost (fun x y => edist x y ^ 2) ν ρ) := by
  have hm : Measurable (Function.uncurry fun x y : α => edist x y ^ 2) :=
    measurable_edist.pow_const 2
  refine transportCost_le_mul_add hm hm hm two_ne_zero ENNReal.ofNat_ne_top (fun x y z => ?_) μ ν ρ
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow (edist x y) (edist y z) (p := 2) one_le_two
  norm_num [ENNReal.rpow_two] at h
  exact (pow_le_pow_left₀ zero_le (edist_triangle x y z) 2).trans h

/-- Three-step quadratic quasi-triangle inequality:
`Δ(μ, τ) ≤ 2 Δ(μ, ν) + 4 Δ(ν, ρ) + 4 Δ(τ, ρ)`, obtained by applying
`transportCost_edist_sq_le_two_mul_add` twice and `transportCost_edist_sq_comm`. -/
theorem transportCost_edist_sq_le_three_step [StandardBorelSpace α] [Nonempty α]
    (μ ν ρ τ : Measure α) [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    transportCost (fun x y => edist x y ^ 2) μ τ ≤
      2 * transportCost (fun x y => edist x y ^ 2) μ ν +
      4 * transportCost (fun x y => edist x y ^ 2) ν ρ +
      4 * transportCost (fun x y => edist x y ^ 2) τ ρ := by
  calc transportCost (fun x y => edist x y ^ 2) μ τ
      ≤ 2 * (transportCost (fun x y => edist x y ^ 2) μ ν +
          transportCost (fun x y => edist x y ^ 2) ν τ) :=
        transportCost_edist_sq_le_two_mul_add μ ν τ
    _ ≤ 2 * (transportCost (fun x y => edist x y ^ 2) μ ν +
          2 * (transportCost (fun x y => edist x y ^ 2) ν ρ +
            transportCost (fun x y => edist x y ^ 2) ρ τ)) := by
        gcongr; exact transportCost_edist_sq_le_two_mul_add ν ρ τ
    _ = 2 * transportCost (fun x y => edist x y ^ 2) μ ν +
          4 * transportCost (fun x y => edist x y ^ 2) ν ρ +
          4 * transportCost (fun x y => edist x y ^ 2) τ ρ := by
        rw [transportCost_edist_sq_comm ρ τ]; ring

/-- The first-moment cost is controlled by the quadratic one: `W₁(μ, ν)² ≤ Δ(μ, ν)` for
probability measures. -/
theorem transportCost_edist_sq_le (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure α) :
    transportCost (fun x y => edist x y) μ ν ^ 2 ≤
      transportCost (fun x y => edist x y ^ 2) μ ν :=
  transportCost_pow_le measurable_edist μ ν two_ne_zero

/-- On a space of diameter at most `D < ⊤`, the quadratic cost is at most `D` times the
first-moment cost: `Δ ≤ D W₁`. -/
theorem transportCost_edist_sq_le_mul {D : ℝ≥0∞} (hD : ∀ x y : α, edist x y ≤ D) (hD' : D ≠ ⊤)
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    transportCost (fun x y => edist x y ^ 2) μ ν ≤
      D * transportCost (fun x y => edist x y) μ ν := by
  rcases eq_or_ne D 0 with rfl | hD₀
  · refine (transportCost_le (π := μ.prod ν) Measure.fst_prod Measure.snd_prod).trans ?_
    simp [nonpos_iff_eq_zero.1 (hD _ _)]
  rw [← transportCost_const_mul measurable_edist hD₀ hD']
  exact transportCost_mono (fun x y => by rw [sq]; exact mul_le_mul_left (hD x y) _) μ ν

/-- **Talagrand (7.61), for Lipschitz test functions.** For probability measures and a
`K`-Lipschitz real function `g`, integrable against both,
`(∫ g dμ - ∫ g dν)² ≤ K² Δ(μ, ν)`. -/
theorem ofReal_sq_integral_sub_le_transportCost {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {g : α → ℝ} {K : NNReal} (hg : LipschitzWith K g)
    (hμ : Integrable g μ) (hν : Integrable g ν) :
    ENNReal.ofReal ((∫ x, g x ∂μ - ∫ x, g x ∂ν) ^ 2) ≤
      (K : ℝ≥0∞) ^ 2 * transportCost (fun x y => edist x y ^ 2) μ ν := by
  rcases eq_or_ne K 0 with rfl | hK
  · obtain ⟨x₀⟩ : Nonempty α := nonempty_of_isProbabilityMeasure μ
    have hc : ∀ x, g x = g x₀ := fun x => by simpa using hg.edist_le_mul x x₀
    simp [hc]
  calc ENNReal.ofReal ((∫ x, g x ∂μ - ∫ x, g x ∂ν) ^ 2)
      = ENNReal.ofReal |∫ x, g x ∂μ - ∫ x, g x ∂ν| ^ 2 := by
        rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    _ ≤ ((K : ℝ≥0∞) * transportCost (fun x y => edist x y) μ ν) ^ 2 :=
        pow_le_pow_left₀ zero_le (ofReal_abs_integral_sub_le_transportCost hK hg hμ hν) 2
    _ ≤ (K : ℝ≥0∞) ^ 2 * transportCost (fun x y => edist x y ^ 2) μ ν := by
        rw [mul_pow]; exact mul_le_mul_right (transportCost_edist_sq_le μ ν) _

/-- **Uniqueness of a `Δ`-limit.** If `Δ(θ k, ν₁) → 0` and `Δ(θ k, ν₂) → 0` for probability
measures, then `ν₁ = ν₂`. The proof uses only (7.72) and `W₁² ≤ Δ`, not the triangle inequality for
`Δ^{1/2}`. -/
theorem eq_of_tendsto_transportCost_edist_sq [StandardBorelSpace α] [Nonempty α]
    {θ : ℕ → Measure α} [∀ k, IsProbabilityMeasure (θ k)] {ν₁ ν₂ : Measure α}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : Tendsto (fun k => transportCost (fun x y => edist x y ^ 2) (θ k) ν₁) atTop (𝓝 0))
    (h₂ : Tendsto (fun k => transportCost (fun x y => edist x y ^ 2) (θ k) ν₂) atTop (𝓝 0)) :
    ν₁ = ν₂ := by
  have h0 : transportCost (fun x y => edist x y ^ 2) ν₁ ν₂ = 0 := by
    refine le_antisymm ?_ zero_le
    have hlim : Tendsto (fun k =>
        2 * (transportCost (fun x y => edist x y ^ 2) (θ k) ν₁ +
          transportCost (fun x y => edist x y ^ 2) (θ k) ν₂)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (h₁.add h₂) (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    refine ge_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    rw [transportCost_comm (fun x y => by rw [edist_comm]) (θ k) ν₁]
    exact transportCost_edist_sq_le_two_mul_add ν₁ (θ k) ν₂
  have hW1 : transportCost (fun x y => edist x y) ν₁ ν₂ = 0 := by
    have hsq := transportCost_edist_sq_le ν₁ ν₂
    rwa [h0, nonpos_iff_eq_zero, sq_eq_zero_iff] at hsq
  exact eq_of_transportCost_edist_eq_zero hW1

/-- **Passing to the limit in a `Δ` bound.** If `Δ(θ k, ν) → 0` and eventually
`Δ(θ k, ρ) ≤ c k` with `c k → C`, then `Δ(ν, ρ) ≤ 2 C`. The factor `2` comes from (7.72), which
replaces the triangle inequality for `Δ^{1/2}`. -/
theorem transportCost_edist_sq_le_two_mul_of_tendsto [StandardBorelSpace α] [Nonempty α]
    {θ : ℕ → Measure α} [∀ k, IsProbabilityMeasure (θ k)] {ν ρ : Measure α}
    (hθ : Tendsto (fun k => transportCost (fun x y => edist x y ^ 2) (θ k) ν) atTop (𝓝 0))
    {c : ℕ → ℝ≥0∞} {C : ℝ≥0∞} (hc : Tendsto c atTop (𝓝 C))
    (hle : ∀ᶠ k in atTop, transportCost (fun x y => edist x y ^ 2) (θ k) ρ ≤ c k) :
    transportCost (fun x y => edist x y ^ 2) ν ρ ≤ 2 * C := by
  have hlim : Tendsto (fun k =>
      2 * (transportCost (fun x y => edist x y ^ 2) (θ k) ν + c k)) atTop (𝓝 (2 * C)) := by
    simpa [zero_add] using
      ENNReal.Tendsto.const_mul (hθ.add hc) (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
  refine ge_of_tendsto hlim ?_
  filter_upwards [hle] with k hk
  rw [transportCost_comm (fun x y => by rw [edist_comm]) (θ k) ν]
  exact (transportCost_edist_sq_le_two_mul_add ν (θ k) ρ).trans (by gcongr)

end Quadratic

/-- **Truncation (Talagrand, proof of Lemma 7.6.3 and (7.80)).** Moving the mass of `θ` above
`b > 0` down to `b` costs at most `∫ x⁴ dθ / b²` in the quadratic cost. -/
theorem transportCost_edist_sq_map_min_le (θ : Measure ℝ) {b : ℝ} (hb : 0 < b) :
    transportCost (fun x y : ℝ => edist x y ^ 2) θ (θ.map (min · b)) ≤
      (∫⁻ x, ENNReal.ofReal (x ^ 4) ∂θ) / ENNReal.ofReal (b ^ 2) := by
  have hm : Measurable fun x : ℝ => min x b := measurable_id.min measurable_const
  refine (transportCost_le_lintegral (P := θ) (X := id) (Y := (min · b))
    ⟨measurable_id.aemeasurable, Measure.map_id⟩ ⟨hm.aemeasurable, rfl⟩
    (measurable_edist.pow_const 2)).trans ?_
  rw [div_eq_mul_inv, ← lintegral_mul_const' _ _ (by simp [hb.ne'])]
  refine lintegral_mono fun x => ?_
  rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (by positivity), id, edist_dist,
    Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_or_gt x b with hx | hx
  · rw [min_eq_left hx, sub_self, sq, mul_zero]; positivity
  · rw [min_eq_right hx.le, le_div_iff₀ (by positivity)]
    have h₁ : (x - b) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h₂ : b ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hb.le hx.le 2
    calc (x - b) ^ 2 * b ^ 2 ≤ x ^ 2 * x ^ 2 := mul_le_mul h₁ h₂ (sq_nonneg _) (sq_nonneg _)
      _ = x ^ 4 := by ring

/-- The quadratic transport cost from a probability measure `ν` to `Measure.dirac 0` is at most
the second moment `∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν`. -/
theorem transportCost_edist_sq_dirac_zero_le (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    transportCost (fun x y : ℝ => edist x y ^ 2) ν (Measure.dirac 0) ≤
      ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν := by
  refine (transportCost_le_lintegral (P := ν) (X := id) (Y := fun _ => 0)
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
    ⟨measurable_const.aemeasurable, by simp⟩
    (measurable_edist.pow_const 2)).trans (lintegral_mono fun x => ?_)
  rw [id_eq, edist_zero_right, ← ENNReal.rpow_natCast]
  norm_num

/-- The quadratic transport cost from `empiricalMeasure w` to `Measure.dirac 0` is the average
square `(card ι)⁻¹ ∑ (w i)²`. -/
theorem transportCost_edist_sq_empiricalMeasure_dirac_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) :
    transportCost (fun x y : ℝ => edist x y ^ 2) (empiricalMeasure w) (Measure.dirac 0) =
      ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, w i ^ 2) := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  refine le_antisymm ?_ ?_
  · refine (transportCost_le_lintegral (P := empiricalMeasure w) (X := id) (Y := fun _ => 0)
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
      ⟨measurable_const.aemeasurable, by simp⟩
      (measurable_edist.pow_const 2)).trans_eq ?_
    rw [lintegral_empiricalMeasure, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos hcard_pos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [id_eq, edist_dist, Real.dist_eq, sub_zero, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  · refine le_iInf₂ fun π hπ => ?_
    have hfst : ∀ᵐ p ∂π, p.2 = 0 := by
      have hnull : π (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) = 0 := by
        rw [← Measure.snd_apply (measurableSet_singleton 0).compl, hπ.2]
        simp
      exact ae_iff.2 (by simpa [Set.preimage] using hnull)
    have hEq : ∫⁻ p : ℝ × ℝ, edist p.1 p.2 ^ 2 ∂π =
        ∫⁻ x : ℝ, edist x 0 ^ 2 ∂(empiricalMeasure w) := by
      calc ∫⁻ p : ℝ × ℝ, edist p.1 p.2 ^ 2 ∂π
          = ∫⁻ p : ℝ × ℝ, edist p.1 0 ^ 2 ∂π :=
            lintegral_congr_ae (hfst.mono fun p hp => by simp [hp])
        _ = ∫⁻ x : ℝ, edist x 0 ^ 2 ∂π.fst := by
            rw [Measure.fst, lintegral_map (by fun_prop) measurable_fst]
        _ = ∫⁻ x : ℝ, edist x 0 ^ 2 ∂(empiricalMeasure w) := by rw [hπ.1]
    rw [hEq, lintegral_empiricalMeasure, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos hcard_pos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    refine le_of_eq (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
    rw [edist_dist, Real.dist_eq, sub_zero, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- **Empirical second moment controlled by quadratic transport distance:** for any finite
nonempty family `w : ι → ℝ` and any probability measure `ν` on `ℝ`,
`ofReal ((card ι)⁻¹ ∑ (w i)²) ≤ 2 Δ(empiricalMeasure w, ν) + 2 ∫⁻ ‖x‖ₑ² dν`. -/
theorem ofReal_avg_sq_le_two_mul_transportCost_add_secondMoment {ι : Type*} [Fintype ι]
    [Nonempty ι] {ν : Measure ℝ} [IsProbabilityMeasure ν] (w : ι → ℝ) :
    ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, w i ^ 2) ≤
      2 * transportCost (fun x y : ℝ => edist x y ^ 2) (empiricalMeasure w) ν +
        2 * ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν := by
  rw [← transportCost_edist_sq_empiricalMeasure_dirac_zero w]
  calc transportCost (fun x y : ℝ => edist x y ^ 2) (empiricalMeasure w) (Measure.dirac 0)
      ≤ 2 * (transportCost (fun x y : ℝ => edist x y ^ 2) (empiricalMeasure w) ν +
          transportCost (fun x y : ℝ => edist x y ^ 2) ν (Measure.dirac 0)) :=
        transportCost_edist_sq_le_two_mul_add _ ν _
    _ ≤ 2 * (transportCost (fun x y : ℝ => edist x y ^ 2) (empiricalMeasure w) ν +
          ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν) := by
        gcongr; exact transportCost_edist_sq_dirac_zero_le ν
    _ = 2 * transportCost (fun x y : ℝ => edist x y ^ 2) (empiricalMeasure w) ν +
          2 * ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν := mul_add _ _ _

end MeasureTheory
