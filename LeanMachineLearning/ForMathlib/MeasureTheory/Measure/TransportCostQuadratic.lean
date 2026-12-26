/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.LintegralPowJensen
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Empirical
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Portmanteau
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp

/-!
# The quadratic transport cost

Talagrand's Chapter 7 measures the distance between laws on `ℝ` by the quadratic transport cost
`Δ(μ, ν) = inf E (X - Y)²` over couplings (Eq. (A.66) with the cost `d²`); here it is
`transportCost (fun z => edist z.1 z.2 ^ 2)`. The book uses that `Δ^{1/2}` is a distance
(Kantorovich
duality, Eq. (A.74)) only through the inequality (7.72), which we prove directly from the gluing
triangle inequality for general costs, together with the comparisons with the first-moment cost
`W₁ = transportCost edist`.

## Main declarations

* `MeasureTheory.transportCost_le_mul_add`: the quasi-triangle inequality for costs with
  `c₃ (x, z) ≤ K (c₁ (x, y) + c₂ (y, z))`.
* `MeasureTheory.transportCost_pow_le`: Jensen, `(transportCost c)^n ≤ transportCost (c^n)` for
  probability measures.
* `Real.edist_sq_eq_ofReal`: on `ℝ` the cost `edist x y ^ 2` is `(x - y) ^ 2`.
* `MeasureTheory.transportCost_edist_sq_le_two_mul_add`: Talagrand (7.72),
  `Δ(μ, ρ) ≤ 2 (Δ(μ, ν) + Δ(ν, ρ))`.
* `MeasureTheory.eq_of_transportCost_edist_sq_eq_zero`: probability measures at `Δ`-distance zero
  are equal.
* `MeasureTheory.transportCost_edist_sq_le_two_mul_lintegral_add`: `Δ` is at most twice the sum of
  the second moments about any point.
* `MeasureTheory.eq_of_tendsto_transportCost_edist_sq`,
  `MeasureTheory.transportCost_edist_sq_le_two_mul_of_tendsto`: a `Δ`-limit is unique, and bounds
  pass to `Δ`-limits up to the factor `2` of (7.72).
* `MeasureTheory.transportCost_edist_sq_le`, `MeasureTheory.transportCost_edist_sq_le_mul`:
  `W₁² ≤ Δ`, and `Δ ≤ D W₁` on a space of diameter `D`.
* `MeasureTheory.ofReal_sq_integral_sub_le_transportCost`: Talagrand (7.61) for Lipschitz test
  functions, `(∫ g dμ - ∫ g dν)² ≤ K² Δ(μ, ν)`.
* `MeasureTheory.transportCost_edist_sq_map_le`: a `K`-Lipschitz map increases `Δ` by at most
  `K²`.
* `MeasureTheory.lintegral_edist_sq_le_two_mul_transportCost_add`: second moments are controlled by
  `Δ`, for arbitrary measures.
* `MeasureTheory.tendsto_integral_of_tendsto_transportCost_edist_sq`,
  `MeasureTheory.tendsto_probabilityMeasure_of_tendsto_transportCost_edist_sq`,
  `MeasureTheory.measure_le_of_tendsto_transportCost_edist_sq`: `Δ`-convergence implies convergence
  of Lipschitz integrals and weak convergence, and bounds on open sets pass to the limit.
* `MeasureTheory.transportCost_edist_sq_map_min_le`: truncation at level `b` costs at most
  `∫ x⁴ / b²`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.5 and
  Appendix A.11.
-/

@[expose] public section

open TauCeti.Probability

open TauCeti

open MeasureTheory Filter
open scoped ENNReal Topology

/-- The squared extended distance of two real numbers is their squared difference. -/
theorem Real.edist_sq_eq_ofReal (x y : ℝ) : edist x y ^ 2 = ENNReal.ofReal ((x - y) ^ 2) := by
  rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

namespace MeasureTheory

/-- The integral of `edist X Y ^ 2` is the Bochner integral of `‖X - Y‖ ^ 2`, for functions with
values in a seminormed group. Neither function needs to be measurable. -/
theorem lintegral_edist_sq_eq_ofReal_integral_norm_sub_sq {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω} {X Y : Ω → E}
    (h : Integrable (fun ω => ‖X ω - Y ω‖ ^ 2) P) :
    ∫⁻ ω, edist (X ω) (Y ω) ^ 2 ∂P = ENNReal.ofReal (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall fun _ => sq_nonneg _)]
  simp only [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- The integral of `edist X Y ^ 2` is the Bochner integral of `(X - Y) ^ 2`, for real functions. -/
theorem lintegral_edist_sq_eq_ofReal_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (h : Integrable (fun ω => (X ω - Y ω) ^ 2) P) :
    ∫⁻ ω, edist (X ω) (Y ω) ^ 2 ∂P = ENNReal.ofReal (∫ ω, (X ω - Y ω) ^ 2 ∂P) := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    lintegral_edist_sq_eq_ofReal_integral_norm_sub_sq (P := P) (X := X) (Y := Y)
      (by simpa only [Real.norm_eq_abs, sq_abs] using h)

variable {α : Type*} [MeasurableSpace α]

variable {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]

/-- **Quasi-triangle inequality.** If `c₃ (x, z) ≤ K (c₁ (x, y) + c₂ (y, z))` for all `x y z`, then
the transport costs satisfy the same inequality (`ν` finite, `ρ` on a standard Borel space). -/
theorem transportCost_le_mul_add [StandardBorelSpace γ] [Nonempty γ] {c₁ : α × β → ℝ≥0∞}
    {c₂ : β × γ → ℝ≥0∞} {c₃ : α × γ → ℝ≥0∞} (h₁ : Measurable c₁) (h₂ : Measurable c₂)
    (h₃ : Measurable c₃) {K : ℝ≥0∞} (hK₀ : K ≠ 0) (hK : K ≠ ⊤)
    (h : ∀ x y z, c₃ (x, z) ≤ K * (c₁ (x, y) + c₂ (y, z))) (μ : Measure α) (ν : Measure β)
    (ρ : Measure γ) [IsFiniteMeasure ν] :
    transportCost c₃ μ ρ ≤ K * (transportCost c₁ μ ν + transportCost c₂ ν ρ) := by
  have := transportCost_le_add (c₁ := fun z => K * c₁ z) (c₂ := fun z => K * c₂ z)
    (h₁.const_mul K) (h₂.const_mul K) h₃ (fun x y z => (h x y z).trans_eq (mul_add _ _ _)) μ ν ρ
  rwa [transportCost_const_mul hK₀ hK, transportCost_const_mul hK₀ hK, ← mul_add] at this

/-- **Jensen for the transport cost.** For a probability measure `μ` and `n ≠ 0`, the `n`-th power
of the transport cost for `c` is at most the transport cost for `c ^ n`. -/
theorem transportCost_pow_le {c : α × β → ℝ≥0∞} (hc : Measurable c) (μ : Measure α)
    [IsProbabilityMeasure μ] (ν : Measure β) {n : ℕ} (hn : n ≠ 0) :
    transportCost c μ ν ^ n ≤ transportCost (fun z => c z ^ n) μ ν := by
  refine le_transportCost fun π hπ => ?_
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  exact (pow_le_pow_left₀ zero_le (transportCost_le_lintegral hπ _) n).trans
    (pow_lintegral_le_lintegral_pow hc.aemeasurable hn)

/-- Two functions of the same pair of independent variables couple their laws. -/
theorem transportCost_map_prod_le {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {P : Measure Ω} {Q : Measure Λ} [SFinite Q] {c : α × β → ℝ≥0∞} (hc : Measurable c)
    {X : Ω × Λ → α} {Y : Ω × Λ → β} (hX : Measurable X) (hY : Measurable Y) :
    transportCost c ((P.prod Q).map X) ((P.prod Q).map Y) ≤
      ∫⁻ a, ∫⁻ b, c (X (a, b), Y (a, b)) ∂Q ∂P :=
  (transportCost_le_lintegral_of_hasLaw_of_hasLaw ⟨hX.aemeasurable, rfl⟩ ⟨hY.aemeasurable, rfl⟩
    hc).trans_eq (lintegral_prod _ (hc.comp (hX.prodMk hY)).aemeasurable)

section Quadratic

variable [PseudoEMetricSpace α] [BorelSpace α] [SecondCountableTopology α]

omit [SecondCountableTopology α] in
/-- A `K`-Lipschitz map increases the quadratic transport cost by at most the factor `K²`. -/
theorem transportCost_edist_sq_map_le [PseudoEMetricSpace β] [BorelSpace β]
    [SecondCountableTopology β] {K : NNReal} (hK : K ≠ 0) {φ : α → β}
    (hφ : LipschitzWith K φ) (μ ν : Measure α) :
    transportCost (fun z => edist z.1 z.2 ^ 2) (μ.map φ) (ν.map φ) ≤
      (K : ℝ≥0∞) ^ 2 * transportCost (fun z => edist z.1 z.2 ^ 2) μ ν := by
  have hm := hφ.continuous.measurable
  rw [← transportCost_const_mul (by simpa using hK) (by simp)]
  refine (transportCost_map_le hm hm (measurable_edist.pow_const 2) μ ν).trans
    (transportCost_mono fun z => ?_)
  dsimp only
  rw [← mul_pow]
  exact pow_le_pow_left₀ zero_le (hφ.edist_le_mul z.1 z.2) 2

omit [BorelSpace α] [SecondCountableTopology α] in
/-- The quadratic transport cost is symmetric in its two measures. -/
theorem transportCost_edist_sq_comm (μ ν : Measure α) :
    transportCost (fun z => edist z.1 z.2 ^ 2) μ ν =
      transportCost (fun z => edist z.1 z.2 ^ 2) ν μ :=
  transportCost_comm (fun x y => by rw [edist_comm]) μ ν

/-- **Talagrand (7.72).** For the quadratic cost `edist ^ 2` on a second-countable standard Borel
space, `Δ(μ, ρ) ≤ 2 (Δ(μ, ν) + Δ(ν, ρ))`. This replaces the triangle inequality for `Δ^{1/2}`. -/
theorem transportCost_edist_sq_le_two_mul_add [StandardBorelSpace α] [Nonempty α]
    (μ ν ρ : Measure α) [IsFiniteMeasure ν] :
    transportCost (fun z => edist z.1 z.2 ^ 2) μ ρ ≤
      2 * (transportCost (fun z => edist z.1 z.2 ^ 2) μ ν +
        transportCost (fun z => edist z.1 z.2 ^ 2) ν ρ) := by
  have hm : Measurable fun z : α × α => edist z.1 z.2 ^ 2 :=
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
    transportCost (fun z => edist z.1 z.2 ^ 2) μ τ ≤
      2 * transportCost (fun z => edist z.1 z.2 ^ 2) μ ν +
      4 * transportCost (fun z => edist z.1 z.2 ^ 2) ν ρ +
      4 * transportCost (fun z => edist z.1 z.2 ^ 2) τ ρ := by
  calc transportCost (fun z => edist z.1 z.2 ^ 2) μ τ
      ≤ 2 * (transportCost (fun z => edist z.1 z.2 ^ 2) μ ν +
          transportCost (fun z => edist z.1 z.2 ^ 2) ν τ) :=
        transportCost_edist_sq_le_two_mul_add μ ν τ
    _ ≤ 2 * (transportCost (fun z => edist z.1 z.2 ^ 2) μ ν +
          2 * (transportCost (fun z => edist z.1 z.2 ^ 2) ν ρ +
            transportCost (fun z => edist z.1 z.2 ^ 2) ρ τ)) := by
        gcongr; exact transportCost_edist_sq_le_two_mul_add ν ρ τ
    _ = 2 * transportCost (fun z => edist z.1 z.2 ^ 2) μ ν +
          4 * transportCost (fun z => edist z.1 z.2 ^ 2) ν ρ +
          4 * transportCost (fun z => edist z.1 z.2 ^ 2) τ ρ := by
        rw [transportCost_edist_sq_comm ρ τ]; ring

/-- The first-moment cost is controlled by the quadratic one: `W₁(μ, ν)² ≤ Δ(μ, ν)` for
probability measures. -/
theorem transportCost_edist_sq_le (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure α) :
    transportCost (fun z => edist z.1 z.2) μ ν ^ 2 ≤
      transportCost (fun z => edist z.1 z.2 ^ 2) μ ν :=
  transportCost_pow_le measurable_edist μ ν two_ne_zero

omit [BorelSpace α] [SecondCountableTopology α] in
/-- On a space of diameter at most `D < ⊤`, the quadratic cost is at most `D` times the
first-moment cost: `Δ ≤ D W₁`. -/
theorem transportCost_edist_sq_le_mul {D : ℝ≥0∞} (hD : ∀ x y : α, edist x y ≤ D) (hD' : D ≠ ⊤)
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    transportCost (fun z => edist z.1 z.2 ^ 2) μ ν ≤
      D * transportCost (fun z => edist z.1 z.2) μ ν := by
  rcases eq_or_ne D 0 with rfl | hD₀
  · refine (transportCost_le_lintegral (isCoupling_prod μ ν) _).trans ?_
    simp [nonpos_iff_eq_zero.1 (hD _ _)]
  rw [← transportCost_const_mul hD₀ hD']
  exact transportCost_mono fun z => by dsimp only; rw [sq]; exact mul_le_mul_left (hD z.1 z.2) _

/-- **Talagrand (7.61), for Lipschitz test functions with values in a normed space.** For
probability measures and a `K`-Lipschitz `g`, integrable against both,
`‖∫ g dμ - ∫ g dν‖² ≤ K² Δ(μ, ν)`. -/
theorem enorm_integral_sub_sq_le_transportCost {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {g : α → E} {K : NNReal}
    (hg : LipschitzWith K g) (hμ : Integrable g μ) (hν : Integrable g ν) :
    ‖∫ x, g x ∂μ - ∫ x, g x ∂ν‖ₑ ^ 2 ≤
      (K : ℝ≥0∞) ^ 2 * transportCost (fun z => edist z.1 z.2 ^ 2) μ ν := by
  by_cases hK : K = 0
  · obtain ⟨x₀⟩ : Nonempty α := nonempty_of_isProbabilityMeasure μ
    have hc : ∀ x, g x = g x₀ := fun x =>
      edist_le_zero.1 ((hg.edist_le_mul x x₀).trans_eq (by simp [hK]))
    by_cases hE : CompleteSpace E
    · simp [hc]
    · simp [integral_of_not_completeSpace hE]
  · refine (pow_le_pow_left₀ zero_le (enorm_integral_sub_le_transportCost hK hg hμ hν) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_right (transportCost_edist_sq_le μ ν) _

/-- **Talagrand (7.61), for Lipschitz test functions.** For probability measures and a
`K`-Lipschitz real function `g`, integrable against both,
`(∫ g dμ - ∫ g dν)² ≤ K² Δ(μ, ν)`. The real case of `enorm_integral_sub_sq_le_transportCost`. -/
theorem ofReal_sq_integral_sub_le_transportCost {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {g : α → ℝ} {K : NNReal} (hg : LipschitzWith K g)
    (hμ : Integrable g μ) (hν : Integrable g ν) :
    ENNReal.ofReal ((∫ x, g x ∂μ - ∫ x, g x ∂ν) ^ 2) ≤
      (K : ℝ≥0∞) ^ 2 * transportCost (fun z => edist z.1 z.2 ^ 2) μ ν := by
  rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
  exact enorm_integral_sub_sq_le_transportCost hg hμ hν

/-- Two probability measures at quadratic transport cost zero are equal. -/
theorem eq_of_transportCost_edist_sq_eq_zero {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : transportCost (fun z => edist z.1 z.2 ^ 2) μ ν = 0) : μ = ν := by
  have hW1 := transportCost_edist_sq_le μ ν
  rw [h, nonpos_iff_eq_zero, sq_eq_zero_iff] at hW1
  exact eq_of_transportCost_edist_eq_zero hW1

/-- **The quadratic transport cost is bounded by the second moments** about any point `a`:
`Δ(μ, ν) ≤ 2 (∫ d(x, a)² dμ + ∫ d(x, a)² dν)`. -/
theorem transportCost_edist_sq_le_two_mul_lintegral_add [StandardBorelSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (a : α) :
    transportCost (fun z => edist z.1 z.2 ^ 2) μ ν ≤
      2 * (∫⁻ x, edist x a ^ 2 ∂μ + ∫⁻ x, edist x a ^ 2 ∂ν) := by
  have : Nonempty α := ⟨a⟩
  have hm : Measurable fun z : α × α => edist z.1 z.2 ^ 2 :=
    measurable_edist.pow_const 2
  rw [← transportCost_dirac_right (μ := μ) hm a, ← transportCost_dirac_right (μ := ν) hm a,
    transportCost_edist_sq_comm ν]
  exact transportCost_edist_sq_le_two_mul_add μ (Measure.dirac a) ν

/-- **Convergence through a middle law, uniformly in a parameter.** If the quadratic transport cost
between `μs i k` and `νs i` tends to `0` uniformly in `k`, and the one between `νs i` and `ρs i`
tends to `0`, then the one between `μs i k` and `ρs i` tends to `0` uniformly in `k`. The type of
the parameter `k` can depend on `i`; the supremum over an empty type is `0`. -/
theorem tendsto_iSup_transportCost_edist_sq_trans [StandardBorelSpace α] [Nonempty α] {ι : Type*}
    {κ : ι → Sort*} {l : Filter ι} {μs : ∀ i, κ i → Measure α} {νs ρs : ι → Measure α}
    (hν : ∀ᶠ i in l, IsFiniteMeasure (νs i))
    (h₁ : Tendsto (fun i => ⨆ k, transportCost (fun z => edist z.1 z.2 ^ 2) (μs i k) (νs i)) l
      (𝓝 0))
    (h₂ : Tendsto (fun i => transportCost (fun z => edist z.1 z.2 ^ 2) (νs i) (ρs i)) l (𝓝 0)) :
    Tendsto (fun i => ⨆ k, transportCost (fun z => edist z.1 z.2 ^ 2) (μs i k) (ρs i)) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using
      ENNReal.Tendsto.const_mul (h₁.add h₂) (Or.inr (ENNReal.ofNat_ne_top (n := 2))))
    (Eventually.of_forall fun _ => zero_le)
    (hν.mono fun i _ => iSup_le fun k =>
      (transportCost_edist_sq_le_two_mul_add (μs i k) (νs i) (ρs i)).trans (mul_le_mul_right
        (add_le_add (le_iSup (fun k => transportCost _ (μs i k) (νs i)) k) le_rfl) 2))

/-- **Convergence through a middle law.** If `Δ(μs i, νs i) → 0` and `Δ(νs i, ρs i) → 0` along a
filter, then `Δ(μs i, ρs i) → 0`. The middle laws need to be finite only eventually. -/
theorem tendsto_transportCost_edist_sq_trans [StandardBorelSpace α] [Nonempty α] {ι : Type*}
    {l : Filter ι} {μs νs ρs : ι → Measure α} (hν : ∀ᶠ i in l, IsFiniteMeasure (νs i))
    (h₁ : Tendsto (fun i => transportCost (fun z => edist z.1 z.2 ^ 2) (μs i) (νs i)) l (𝓝 0))
    (h₂ : Tendsto (fun i => transportCost (fun z => edist z.1 z.2 ^ 2) (νs i) (ρs i)) l (𝓝 0)) :
    Tendsto (fun i => transportCost (fun z => edist z.1 z.2 ^ 2) (μs i) (ρs i)) l (𝓝 0) := by
  simpa only [iSup_const] using tendsto_iSup_transportCost_edist_sq_trans (κ := fun _ => Unit)
    (μs := fun i _ => μs i) hν (by simpa only [iSup_const] using h₁) h₂

/-- Two families of laws that are asymptotically at `Δ`-distance zero from the same family `ηs`, for
instance from a common limit, are asymptotically at `Δ`-distance zero from each other. -/
theorem tendsto_transportCost_edist_sq_of_tendsto_of_tendsto [StandardBorelSpace α] [Nonempty α]
    {ι : Type*} {l : Filter ι} {θs ρs ηs : ι → Measure α}
    (hη : ∀ᶠ i in l, IsFiniteMeasure (ηs i))
    (hθ : Tendsto (fun i => transportCost (fun z => edist z.1 z.2 ^ 2) (θs i) (ηs i)) l (𝓝 0))
    (hρ : Tendsto (fun i => transportCost (fun z => edist z.1 z.2 ^ 2) (ρs i) (ηs i)) l (𝓝 0)) :
    Tendsto (fun i => transportCost (fun z => edist z.1 z.2 ^ 2) (θs i) (ρs i)) l (𝓝 0) :=
  tendsto_transportCost_edist_sq_trans hη hθ
    (hρ.congr fun _ => transportCost_edist_sq_comm _ _)

/-- **Uniqueness of a `Δ`-limit.** If `Δ(θ i, ν₁) → 0` and `Δ(θ i, ν₂) → 0` along a nontrivial
filter, for probability measures `ν₁` and `ν₂`, then `ν₁ = ν₂`. The proof uses only (7.72) and
`W₁² ≤ Δ`, not the triangle inequality for `Δ^{1/2}`. -/
theorem eq_of_tendsto_transportCost_edist_sq [StandardBorelSpace α] [Nonempty α] {ι : Type*}
    {l : Filter ι} [l.NeBot] {θ : ι → Measure α} [∀ i, IsFiniteMeasure (θ i)] {ν₁ ν₂ : Measure α}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : Tendsto (fun i => transportCost (fun z => edist z.1 z.2 ^ 2) (θ i) ν₁) l (𝓝 0))
    (h₂ : Tendsto (fun i => transportCost (fun z => edist z.1 z.2 ^ 2) (θ i) ν₂) l (𝓝 0)) :
    ν₁ = ν₂ :=
  eq_of_transportCost_edist_sq_eq_zero (tendsto_nhds_unique tendsto_const_nhds
    (tendsto_transportCost_edist_sq_trans (Eventually.of_forall inferInstance)
      (h₁.congr fun _ => transportCost_edist_sq_comm _ _) h₂))

/-- **Passing to the limit in a `Δ` bound.** If `Δ(θ k, ν) → 0` and eventually
`Δ(θ k, ρ) ≤ c k` with `c k → C`, then `Δ(ν, ρ) ≤ 2 C`. The factor `2` comes from (7.72), which
replaces the triangle inequality for `Δ^{1/2}`. -/
theorem transportCost_edist_sq_le_two_mul_of_tendsto [StandardBorelSpace α] [Nonempty α]
    {θ : ℕ → Measure α} [∀ k, IsProbabilityMeasure (θ k)] {ν ρ : Measure α}
    (hθ : Tendsto (fun k => transportCost (fun z => edist z.1 z.2 ^ 2) (θ k) ν) atTop (𝓝 0))
    {c : ℕ → ℝ≥0∞} {C : ℝ≥0∞} (hc : Tendsto c atTop (𝓝 C))
    (hle : ∀ᶠ k in atTop, transportCost (fun z => edist z.1 z.2 ^ 2) (θ k) ρ ≤ c k) :
    transportCost (fun z => edist z.1 z.2 ^ 2) ν ρ ≤ 2 * C := by
  have hlim : Tendsto (fun k =>
      2 * (transportCost (fun z => edist z.1 z.2 ^ 2) (θ k) ν + c k)) atTop (𝓝 (2 * C)) := by
    simpa [zero_add] using
      ENNReal.Tendsto.const_mul (hθ.add hc) (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
  refine ge_of_tendsto hlim ?_
  filter_upwards [hle] with k hk
  rw [transportCost_comm (fun x y => by rw [edist_comm]) (θ k) ν]
  exact (transportCost_edist_sq_le_two_mul_add ν (θ k) ρ).trans (by gcongr)

omit [SecondCountableTopology α] in
/-- **Second moment controlled by the quadratic transport cost.** For any measures `μ`, `ν` and any
point `a`, `∫ d(x, a)² dμ ≤ 2 Δ(μ, ν) + 2 ∫ d(y, a)² dν`. -/
theorem lintegral_edist_sq_le_two_mul_transportCost_add (μ ν : Measure α) (a : α) :
    ∫⁻ x, edist x a ^ 2 ∂μ ≤
      2 * transportCost (fun z => edist z.1 z.2 ^ 2) μ ν + 2 * ∫⁻ y, edist y a ^ 2 ∂ν := by
  have hm : Measurable fun x : α => edist x a ^ 2 := by fun_prop
  have hsq (x y : α) : edist x a ^ 2 ≤ 2 * edist x y ^ 2 + 2 * edist y a ^ 2 := by
    have h := ENNReal.rpow_add_le_mul_rpow_add_rpow (edist x y) (edist y a) (p := 2) one_le_two
    norm_num [ENNReal.rpow_two] at h
    exact (pow_le_pow_left₀ zero_le (edist_triangle x y a) 2).trans (h.trans_eq (mul_add _ _ _))
  rw [transportCost_def, ENNReal.mul_iInf_of_ne two_ne_zero ENNReal.ofNat_ne_top, ENNReal.iInf_add]
  refine le_iInf fun π => ?_
  rw [ENNReal.mul_iInf_of_ne two_ne_zero ENNReal.ofNat_ne_top, ENNReal.iInf_add]
  refine le_iInf fun hπ => ?_
  calc ∫⁻ x, edist x a ^ 2 ∂μ = ∫⁻ p, edist p.1 a ^ 2 ∂π := by
        rw [← hπ.fst_eq, Measure.fst, lintegral_map hm measurable_fst]
    _ ≤ ∫⁻ p, (2 * edist p.1 p.2 ^ 2 + 2 * edist p.2 a ^ 2) ∂π :=
        lintegral_mono fun p => hsq p.1 p.2
    _ = 2 * ∫⁻ p, edist p.1 p.2 ^ 2 ∂π + 2 * ∫⁻ y, edist y a ^ 2 ∂ν := by
        rw [lintegral_add_right _ (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← hπ.snd_eq, Measure.snd,
          lintegral_map hm measurable_snd]

/-- **Lipschitz observables converge along the quadratic transport cost.** If `Δ(θs i, θ) → 0` then
`∫ g dθs i → ∫ g dθ` for every Lipschitz `g`, with values in a real normed space, that is integrable
against all the measures. -/
theorem tendsto_integral_of_tendsto_transportCost_edist_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} {L : Filter ι} {θs : ι → Measure α}
    [∀ i, IsProbabilityMeasure (θs i)] {θ : Measure α}
    (hθ : Tendsto (fun i => transportCost (fun z => edist z.1 z.2 ^ 2) (θs i) θ) L (𝓝 0))
    {g : α → E} {K : NNReal} (hg : LipschitzWith K g) (hgs : ∀ i, Integrable g (θs i))
    (hgθ : Integrable g θ) : Tendsto (fun i => ∫ x, g x ∂θs i) L (𝓝 (∫ x, g x ∂θ)) := by
  refine tendsto_integral_of_tendsto_transportCost ?_ hg hgs hgθ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hθ.ennrpow_const (2 : ℝ)⁻¹) (fun _ => zero_le) fun i => ?_
  rw [ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two]
  exact transportCost_edist_sq_le (θs i) θ

end Quadratic

section Weak

variable {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated] [PseudoMetricSpace α] [BorelSpace α]
  [SecondCountableTopology α]

/-- **The quadratic transport cost controls weak convergence**: if `Δ(θs i, θ) → 0` then
`θs i → θ` weakly. -/
theorem tendsto_probabilityMeasure_of_tendsto_transportCost_edist_sq
    {θs : ι → ProbabilityMeasure α} {θ : ProbabilityMeasure α}
    (hθ : Tendsto (fun i => transportCost (fun z => edist z.1 z.2 ^ 2) (θs i : Measure α) θ)
      L (𝓝 0)) : Tendsto θs L (𝓝 θ) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  intro f hfb ⟨K, hK⟩
  obtain ⟨C, hC⟩ := hfb
  obtain ⟨x₀⟩ : Nonempty α := nonempty_of_isProbabilityMeasure (θ : Measure α)
  have hint (ρ : Measure α) [IsProbabilityMeasure ρ] : Integrable f ρ :=
    Integrable.of_bound hK.continuous.aestronglyMeasurable (C + ‖f x₀‖)
      (ae_of_all _ fun x => by
        have h := hC x x₀
        rw [dist_eq_norm] at h
        linarith [norm_sub_norm_le (f x) (f x₀)])
  exact tendsto_integral_of_tendsto_transportCost_edist_sq hθ hK (fun i => hint _) (hint _)

/-- **Bounds on open sets pass to `Δ`-limits** (portmanteau): if `Δ(θs i, θ) → 0` and eventually
`θs i G ≤ c` for an open set `G`, then `θ G ≤ c`. -/
theorem measure_le_of_tendsto_transportCost_edist_sq [L.NeBot]
    {θs : ι → Measure α} [∀ i, IsProbabilityMeasure (θs i)] {θ : Measure α}
    [IsProbabilityMeasure θ]
    (hθ : Tendsto (fun i => transportCost (fun z => edist z.1 z.2 ^ 2) (θs i) θ) L (𝓝 0))
    {G : Set α} (hG : IsOpen G) {c : ℝ≥0∞} (hc : ∀ᶠ i in L, θs i G ≤ c) : θ G ≤ c := by
  have h := tendsto_probabilityMeasure_of_tendsto_transportCost_edist_sq
    (θs := fun i => ⟨θs i, inferInstance⟩) (θ := ⟨θ, inferInstance⟩) hθ
  exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG).trans
    (Filter.liminf_le_of_frequently_le' hc.frequently)

end Weak

/-- **Truncation (Talagrand, proof of Lemma 7.6.3 and (7.80)).** Moving the mass of `θ` above
`b > 0` down to `b` costs at most `∫ x⁴ dθ / b²` in the quadratic cost. -/
theorem transportCost_edist_sq_map_min_le (θ : Measure ℝ) {b : ℝ} (hb : 0 < b) :
    transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) θ (θ.map (min · b)) ≤
      (∫⁻ x, ENNReal.ofReal (x ^ 4) ∂θ) / ENNReal.ofReal (b ^ 2) := by
  have hm : Measurable fun x : ℝ => min x b := measurable_id.min measurable_const
  refine (transportCost_le_lintegral_of_hasLaw_of_hasLaw (P := θ) (X := id) (Y := (min · b))
    ⟨measurable_id.aemeasurable, Measure.map_id⟩ ⟨hm.aemeasurable, rfl⟩
    (measurable_edist.pow_const 2)).trans ?_
  rw [div_eq_mul_inv, ← lintegral_mul_const' _ _ (by simp [hb.ne'])]
  refine lintegral_mono fun x => ?_
  rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (by positivity), id, edist_dist,
    Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (x - min x b) ^ 2 = |min x b - x| ^ 2 := by rw [sq_abs]; ring
    _ ≤ (x ^ 2 / b) ^ 2 := by gcongr; exact abs_min_sub_le_sq_div x hb
    _ = x ^ 4 / b ^ 2 := by ring

/-- The second moment of an empirical measure about `a` is the average square
`(card ι)⁻¹ ∑ (w i - a)²`. -/
theorem lintegral_edist_sq_empiricalMeasure {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → ℝ)
    (a : ℝ) :
    ∫⁻ x, edist x a ^ 2 ∂(empiricalFiniteMeasure w : Measure _) =
      ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (w i - a) ^ 2) := by
  rw [lintegral_empiricalFiniteMeasure_of_measurableSingletonClass,
      ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => Real.edist_sq_eq_ofReal _ _)

/-- **Empirical second moment controlled by quadratic transport distance:** for any finite
nonempty family `w : ι → ℝ` and any measure `ν` on `ℝ`,
`ofReal ((card ι)⁻¹ ∑ (w i)²) ≤ 2 Δ(empiricalFiniteMeasure w, ν) + 2 ∫⁻ ‖x‖ₑ² dν`. -/
theorem ofReal_avg_sq_le_two_mul_transportCost_add_secondMoment {ι : Type*} [Fintype ι]
    [Nonempty ι] (ν : Measure ℝ) (w : ι → ℝ) :
    ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, w i ^ 2) ≤
      2 * transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (empiricalFiniteMeasure w) ν +
        2 * ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν := by
  have h := lintegral_edist_sq_le_two_mul_transportCost_add (empiricalFiniteMeasure w) ν 0
  rw [lintegral_edist_sq_empiricalMeasure] at h
  simpa only [sub_zero, edist_zero_right, ENNReal.rpow_two] using h

/-- A finite family whose empirical measure is within quadratic transport cost `1` of a measure `ν`
with finite second moment has average square at most `2 + 2 ∫ x² dν`. -/
theorem inv_card_mul_sum_sq_le_of_transportCost_le_one {ι : Type*} [Fintype ι]
    {ν : Measure ℝ} (hν : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν ≠ ⊤) {w : ι → ℝ}
    (hw : transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (empiricalFiniteMeasure w) ν ≤ 1) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, w i ^ 2 ≤ 2 + 2 * (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν).toReal := by
  cases isEmpty_or_nonempty ι
  · simpa using add_nonneg zero_le_two (mul_nonneg zero_le_two ENNReal.toReal_nonneg)
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    ((ofReal_avg_sq_le_two_mul_transportCost_add_secondMoment ν w).trans ?_)
  rw [ENNReal.ofReal_add zero_le_two (by positivity), ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_toReal hν, ENNReal.ofReal_ofNat]
  gcongr
  simpa using mul_le_mul_right hw 2

end MeasureTheory
