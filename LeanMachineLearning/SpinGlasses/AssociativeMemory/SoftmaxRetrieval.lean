/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.PointwiseDense
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProdSequenceSection
public import LeanMachineLearning.ForMathlib.Probability.IidCoordinates
public import LeanMachineLearning.ForMathlib.Probability.IidLogSumExpLargeDeviations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.StrongLaw
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# The retrieval threshold of a dense associative memory

A memory stores one pattern `x` and exponentially many other patterns `ξ μ`, `μ ∈ κ`. A query `σ`
is compared with all patterns. The softmax weight of the pattern `x` is
`exp (λ ⟨x, σ⟩) / (exp (λ ⟨x, σ⟩) + ∑ μ, exp (λ ⟨ξ μ, σ⟩))`. One step of the update of the memory
maps `σ` to the average of the patterns with their softmax weights. So the pattern is retrieved if
its weight is close to one.

The other patterns have independent coordinates with a law `η`, and `log |κ| / N → α`. For a fixed
query the numbers `⟨ξ μ, σ⟩ / N` are independent. So the sum over the other patterns is the
partition function of a random energy model (Lucibello and Mézard). Its scaled cumulant generating
function is `Λ θ = lim (1 / N) ∑ j, log ∫ exp (θ y σ j) dη(y)`. Let `m` be the
limit of `⟨x, σ⟩ / N`. Then

* the weight of `x` tends to one if `α < θ m - Λ θ` for some `θ ∈ (0, λ]`;
* it tends to zero if `α > θ m - Λ θ` for all `θ ∈ (0, λ]`.

So the threshold is `sup_{0 < θ ≤ λ} (θ m - Λ θ)`. Both statements have an exponential rate. For
patterns with uniform signs `Λ = log cosh`, for every query with signs. For Gaussian patterns and
the query `σ = x` it is `Λ θ = θ² / 2` and `m = 1`, so the threshold is `λ - λ² / 2` for `λ ≤ 1` and
`1 / 2` for `λ ≥ 1`.

## Main results

* `SpinGlasses.tendsto_measureReal_softmaxWeight_le`,
  `SpinGlasses.tendsto_measureReal_le_softmaxWeight`: a fixed sequence of patterns and
  queries.
* `SpinGlasses.tendsto_measureReal_softmaxWeight_le_of_iid`,
  `SpinGlasses.exists_tendsto_measureReal_le_softmaxWeight_of_iid`: a random pattern and a random
  query, which are functions `x (z j)` and `s (z j)` of independent variables `z j`.
* `SpinGlasses.tendsto_measureReal_softmaxWeight_le_rademacher`,
  `SpinGlasses.exists_tendsto_measureReal_le_softmaxWeight_rademacher`: patterns with signs.
* `SpinGlasses.tendsto_measureReal_softmaxWeight_le_gaussian`,
  `SpinGlasses.exists_tendsto_measureReal_le_softmaxWeight_gaussian`: Gaussian patterns.

## References

* C. Lucibello and M. Mézard, *Exponential capacity of dense associative memories*, Phys. Rev.
  Lett. 132 (2024), 077301.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter Real TauCeti.Probability
open scoped Topology

namespace SpinGlasses

section Law

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {η : Measure ℝ} [IsProbabilityMeasure η]

private theorem exp_sum_mul_eq_prod [Nonempty ι] (σ y : ι → ℝ) (t : ℝ) :
    exp (Fintype.card ι * t * ((Fintype.card ι : ℝ)⁻¹ * ∑ j, y j * σ j)) =
      ∏ j, exp (t * σ j * y j) := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [← exp_sum]
  congr 1
  rw [show (Fintype.card ι : ℝ) * t * ((Fintype.card ι : ℝ)⁻¹ * ∑ j, y j * σ j) =
    t * ∑ j, y j * σ j by field_simp, mul_sum]
  exact sum_congr rfl fun j _ => by ring

private theorem measurable_overlap (σ : ι → ℝ) :
    Measurable fun y : ι → ℝ => (Fintype.card ι : ℝ)⁻¹ * ∑ j, y j * σ j := by fun_prop

/-- The law of the overlap `⟨y, σ⟩ / N` of a pattern `y` with independent coordinates and a fixed
query `σ` has all exponential moments, if the coordinates have them. -/
theorem integrable_exp_mul_map_overlap [Nonempty ι] (hη : ∀ t, Integrable (fun y => exp (t * y)) η)
    (σ : ι → ℝ) (t : ℝ) :
    Integrable (fun x => exp (Fintype.card ι * t * x))
      ((Measure.pi fun _ : ι => η).map fun y => (Fintype.card ι : ℝ)⁻¹ * ∑ j, y j * σ j) := by
  rw [integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
    (measurable_overlap σ).aemeasurable]
  simp only [Function.comp_def, exp_sum_mul_eq_prod]
  exact Integrable.fintype_prod fun j => hη (t * σ j)

/-- The cumulant generating function of the overlap `⟨y, σ⟩ / N` of a pattern `y` with independent
coordinates and a fixed query `σ`. -/
theorem cgf_map_overlap [Nonempty ι] (hη : ∀ t, Integrable (fun y => exp (t * y)) η) (σ : ι → ℝ)
    (t : ℝ) :
    cgf id ((Measure.pi fun _ : ι => η).map fun y => (Fintype.card ι : ℝ)⁻¹ * ∑ j, y j * σ j)
        (Fintype.card ι * t) = ∑ j, cgf id η (t * σ j) := by
  rw [cgf, mgf, integral_map (measurable_overlap σ).aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  simp only [id, exp_sum_mul_eq_prod]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : ι => η) (fun j y => exp (t * σ j * y)),
    log_prod fun j _ => (integral_exp_pos (hη (t * σ j))).ne']
  rfl

/-- For a fixed query the event for the patterns is an event for independent overlaps. -/
private theorem measureReal_pi_pi_overlap (σ : ι → ℝ) {S : Set (κ → ℝ)} (hS : MeasurableSet S) :
    (Measure.pi fun _ : κ => Measure.pi fun _ : ι => η).real
        {ξ | (fun μ => (Fintype.card ι : ℝ)⁻¹ * ∑ j, ξ μ j * σ j) ∈ S} =
      (Measure.pi fun _ : κ => (Measure.pi fun _ : ι => η).map fun y =>
        (Fintype.card ι : ℝ)⁻¹ * ∑ j, y j * σ j).real S := by
  have hf := measurable_overlap σ
  rw [← Measure.pi_map_pi (μ := fun _ : κ => Measure.pi fun _ : ι => η) fun _ => hf.aemeasurable]
  exact (map_measureReal_apply (by fun_prop) hS).symm

private theorem softmaxWeight_eq [Nonempty ι] (lam : ℝ) (x σ : ι → ℝ) (ξ : κ → ι → ℝ) :
    exp (lam * ∑ j, x j * σ j) / (exp (lam * ∑ j, x j * σ j) + ∑ μ, exp (lam * ∑ j, ξ μ j * σ j)) =
      exp (Fintype.card ι * lam * ((Fintype.card ι : ℝ)⁻¹ * ∑ j, x j * σ j)) /
        (exp (Fintype.card ι * lam * ((Fintype.card ι : ℝ)⁻¹ * ∑ j, x j * σ j)) +
          ∑ μ, exp (Fintype.card ι * lam * ((Fintype.card ι : ℝ)⁻¹ * ∑ j, ξ μ j * σ j))) := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h (z : ℝ) : (Fintype.card ι : ℝ) * lam * ((Fintype.card ι : ℝ)⁻¹ * z) = lam * z := by
    field_simp
  simp only [h]

omit [IsProbabilityMeasure η] in
/-- The average of the cumulant generating functions over the coordinates of the query is
convex. -/
private theorem convexOn_inv_card_mul_sum_cgf (hη : ∀ t, Integrable (fun y => exp (t * y)) η)
    {D : Set ℝ} (hD : Convex ℝ D) (σ : ι → ℝ) :
    ConvexOn ℝ D fun θ => (Fintype.card ι : ℝ)⁻¹ * ∑ j, cgf id η (θ * σ j) := by
  have h := TauCeti.convexOn_cgf (μ := η) (X := id)
  rw [show integrableExpSet id η = Set.univ from Set.eq_univ_of_forall hη] at h
  refine ⟨hD, fun x _ y _ p q hp hq hpq => ?_⟩
  have h1 (j : ι) := h.2 (Set.mem_univ (x * σ j)) (Set.mem_univ (y * σ j)) hp hq hpq
  simp only [smul_eq_mul] at h1 ⊢
  calc (Fintype.card ι : ℝ)⁻¹ * ∑ j, cgf id η ((p * x + q * y) * σ j)
      ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ j, (p * cgf id η (x * σ j) + q * cgf id η (y * σ j)) := by
        gcongr with j
        refine le_trans (le_of_eq ?_) (h1 j)
        ring_nf
    _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        ring

/-- For a query with signs the scaled cumulant generating function is `log cosh`. -/
private theorem tendsto_inv_card_mul_sum_cgf_rademacherMeasure {β : Type*} {l : Filter β}
    {ι : β → Type*} [∀ n, Fintype (ι n)] (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop)
    {σ : ∀ n, ι n → ℝ} (hσ : ∀ n j, σ n j = 1 ∨ σ n j = -1) (θ : ℝ) :
    Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ j, cgf id rademacherMeasure (θ * σ n j)) l
      (𝓝 (log (cosh θ))) := by
  refine tendsto_const_nhds.congr' ((hN.eventually_gt_atTop 0).mono fun n hn => ?_)
  have h (j : ι n) : cgf id rademacherMeasure (θ * σ n j) = log (cosh θ) := by
    rw [cgf_id_rademacherMeasure]
    rcases hσ n j with h | h <;> simp [h]
  have hn' : (Fintype.card (ι n) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [h, sum_const, nsmul_eq_mul, card_univ, inv_mul_cancel_left₀ hn']

end Law

section Quenched

variable {β : Type*} {l : Filter β} {κ ι : β → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
  [∀ n, Fintype (ι n)] {η : Measure ℝ} [IsProbabilityMeasure η]
  {α lam : ℝ} {Λ : ℝ → ℝ} {x σ : ∀ n, ι n → ℝ} {m c : ℝ}

/-- **Retrieval below the threshold, for fixed patterns and queries.** Let `⟨x, σ⟩ / N → m` and
`α < θ m - Λ θ` for some `θ ∈ (0, λ]`. Then the softmax weight of the pattern `x` is larger than
`1 - exp (-c N)`, with probability tending to one, for every `c < λ m - (λ / θ) (α + Λ θ)`. -/
theorem tendsto_measureReal_softmaxWeight_le
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop)
    (hκ : Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * log (Fintype.card (κ n))) l (𝓝 α))
    (hη : ∀ t, Integrable (fun y => exp (t * y)) η) {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 lam)
    (hΛ : Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ j, cgf id η (θ * σ n j)) l (𝓝 (Λ θ)))
    (hm : Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ j, x n j * σ n j) l (𝓝 m))
    (hc : c < lam * m - lam / θ * (α + Λ θ)) :
    Tendsto (fun n => (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => η).real
      {ξ | exp (lam * ∑ j, x n j * σ n j) / (exp (lam * ∑ j, x n j * σ n j) +
        ∑ μ, exp (lam * ∑ j, ξ μ j * σ n j)) ≤ 1 - exp (-(c * Fintype.card (ι n)))})
      l (𝓝 0) := by
  have hne : ∀ᶠ n in l, Nonempty (ι n) :=
    (hN.eventually_gt_atTop 0).mono fun _ h => Fintype.card_pos_iff.1 h
  have h := tendsto_measureReal_exp_div_add_sum_exp_le (tendsto_natCast_atTop_atTop.comp hN) hκ hθ
    (hne.mono fun n _ => integrable_exp_mul_map_overlap hη (σ n) θ)
    (hΛ.congr' (hne.mono fun n _ => by simp only [Function.comp_apply, cgf_map_overlap hη])) hm hc
  refine h.congr' (hne.mono fun n _ => ?_)
  simp only [softmaxWeight_eq]
  exact (measureReal_pi_pi_overlap (σ n) (measurableSet_le (by fun_prop) (by fun_prop))).symm

/-- **No retrieval above the threshold, for fixed patterns and queries.** Let `⟨x, σ⟩ / N → m`. The
limit `Λ` exists and is differentiable on an open convex set that contains `[0, λ]`. Then the
softmax weight of the pattern `x` is less than `exp (-c N)`, with probability tending to one, for
every `c` such that `λ m + c < (λ / θ) (α + Λ θ)` for all `θ ∈ (0, λ]`. There is such a `c > 0`
if `θ m - Λ θ < α` for all `θ ∈ (0, λ]`, by `ProbabilityTheory.exists_pos_forall_mul_add_lt`. -/
theorem tendsto_measureReal_le_softmaxWeight
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) (hα : 0 < α) (hlam : 0 < lam)
    (hκ : Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * log (Fintype.card (κ n))) l (𝓝 α))
    (hη : ∀ t, Integrable (fun y => exp (t * y)) η) {D : Set ℝ} (hD : IsOpen D)
    (hDc : Convex ℝ D) (hsub : Set.Icc 0 lam ⊆ D)
    (hΛ : ∀ θ ∈ D,
      Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ j, cgf id η (θ * σ n j)) l (𝓝 (Λ θ)))
    (hd : DifferentiableOn ℝ Λ D) (h0 : Λ 0 = 0)
    (hm : Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ j, x n j * σ n j) l (𝓝 m))
    (hc : ∀ θ ∈ Set.Ioc 0 lam, lam * m + c < lam / θ * (α + Λ θ)) :
    Tendsto (fun n => (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => η).real
      {ξ | exp (-(c * Fintype.card (ι n))) ≤ exp (lam * ∑ j, x n j * σ n j) /
        (exp (lam * ∑ j, x n j * σ n j) + ∑ μ, exp (lam * ∑ j, ξ μ j * σ n j))}) l (𝓝 0) := by
  have hne : ∀ᶠ n in l, Nonempty (ι n) :=
    (hN.eventually_gt_atTop 0).mono fun _ h => Fintype.card_pos_iff.1 h
  have h := tendsto_measureReal_le_exp_div_add_sum_exp
    (tendsto_natCast_atTop_atTop.comp hN) hα hlam hκ hD hDc hsub
    (fun θ _ => hne.mono fun n _ => integrable_exp_mul_map_overlap hη (σ n) θ)
    (fun θ hθ => (hΛ θ hθ).congr' (hne.mono fun n _ => by
      simp only [Function.comp_apply, cgf_map_overlap hη])) hd h0 hm hc
  refine h.congr' (hne.mono fun n _ => ?_)
  simp only [softmaxWeight_eq]
  exact (measureReal_pi_pi_overlap (σ n) (measurableSet_le (by fun_prop) (by fun_prop))).symm

/-- **Retrieval of a sign pattern below the threshold.** The patterns have uniform signs, and
`log |κ| / N → α`. For every sequence of patterns and queries with signs and overlap `m`, the
softmax weight of the pattern tends to one, if `α < θ m - log cosh θ` for some `θ ∈ (0, λ]`. -/
theorem tendsto_measureReal_softmaxWeight_le_rademacher
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop)
    (hκ : Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * log (Fintype.card (κ n))) l (𝓝 α))
    {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 lam) (hσ : ∀ n j, σ n j = 1 ∨ σ n j = -1)
    (hm : Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ j, x n j * σ n j) l (𝓝 m))
    (hc : c < lam * m - lam / θ * (α + log (cosh θ))) :
    Tendsto (fun n => (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure).real
      {ξ | exp (lam * ∑ j, x n j * σ n j) / (exp (lam * ∑ j, x n j * σ n j) +
        ∑ μ, exp (lam * ∑ j, ξ μ j * σ n j)) ≤ 1 - exp (-(c * Fintype.card (ι n)))})
      l (𝓝 0) :=
  tendsto_measureReal_softmaxWeight_le (Λ := fun θ => log (cosh θ)) hN hκ
    integrable_exp_mul_id_rademacherMeasure hθ
    (tendsto_inv_card_mul_sum_cgf_rademacherMeasure hN hσ θ) hm hc

/-- **No retrieval of a sign pattern above the threshold.** The patterns have uniform signs, and
`log |κ| / N → α > 0`. For every sequence of patterns and queries with signs and overlap `m`, the
softmax weight of the pattern is exponentially small, if `θ m - log cosh θ < α` for all
`θ ∈ (0, λ]`. -/
theorem exists_tendsto_measureReal_le_softmaxWeight_rademacher
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) (hα : 0 < α) (hlam : 0 < lam)
    (hκ : Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * log (Fintype.card (κ n))) l (𝓝 α))
    (hσ : ∀ n j, σ n j = 1 ∨ σ n j = -1)
    (hm : Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ j, x n j * σ n j) l (𝓝 m))
    (hmα : ∀ θ ∈ Set.Ioc 0 lam, θ * m - log (cosh θ) < α) :
    ∃ c > 0, Tendsto (fun n =>
      (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure).real
      {ξ | exp (-(c * Fintype.card (ι n))) ≤ exp (lam * ∑ j, x n j * σ n j) /
        (exp (lam * ∑ j, x n j * σ n j) + ∑ μ, exp (lam * ∑ j, ξ μ j * σ n j))}) l (𝓝 0) := by
  have hd : Differentiable ℝ fun θ => log (cosh θ) :=
    differentiable_cosh.log fun θ => (cosh_pos θ).ne'
  obtain ⟨c, hc, h⟩ := exists_pos_forall_mul_add_lt hα hlam hd.continuous.continuousOn (by simp) hmα
  exact ⟨c, hc, tendsto_measureReal_le_softmaxWeight hN hα hlam hκ
    integrable_exp_mul_id_rademacherMeasure isOpen_univ convex_univ (Set.subset_univ _)
    (fun θ _ => tendsto_inv_card_mul_sum_cgf_rademacherMeasure hN hσ θ) hd.differentiableOn
    (by simp) hm h⟩

end Quenched

section Iid

variable {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)] {η : Measure ℝ}
  [IsProbabilityMeasure η] {E : Type*} [MeasurableSpace E] {ρ : Measure E}
  [IsProbabilityMeasure ρ] {x s : E → ℝ} {α lam : ℝ}

/-- The strong law of large numbers for the coordinates of a sequence with a product law. -/
private theorem ae_tendsto_inv_mul_sum_fin {f : E → ℝ} (hf : Measurable f)
    (hint : Integrable f ρ) :
    ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ => ρ), Tendsto
      (fun n : ℕ => (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ j : Fin n, f (z j)) atTop
        (𝓝 (∫ p, f p ∂ρ)) := by
  have hev := measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) 0
  have h := strong_law_ae_real (μ := Measure.infinitePi fun _ : ℕ => ρ) (fun j z => f (z j))
    (hev.integrable_comp_of_integrable hint)
    (fun i j hij => (iIndepFun_infinitePi (P := fun _ : ℕ => ρ) (X := fun _ => f)
      fun _ => hf).indepFun hij)
    fun j => identDistrib_comp_eval_infinitePi ρ hf j 0
  have hmean : ∫ z, f (z 0) ∂(Measure.infinitePi fun _ : ℕ => ρ) = ∫ p, f p ∂ρ := by
    have h1 := integral_map (μ := Measure.infinitePi fun _ : ℕ => ρ) hev.measurable.aemeasurable
      (f := f) hf.aestronglyMeasurable
    rw [hev.map_eq] at h1
    exact h1.symm
  filter_upwards [h] with z hz
  rw [hmean] at hz
  refine hz.congr fun n => ?_
  rw [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun j => f (z j)), div_eq_inv_mul]

omit [IsProbabilityMeasure η] in
private theorem continuous_cgf_id (hη : ∀ t, Integrable (fun y => exp (t * y)) η) :
    Continuous (cgf id η) := by
  have h := TauCeti.convexOn_cgf (μ := η) (X := id)
  rw [show integrableExpSet id η = Set.univ from Set.eq_univ_of_forall hη] at h
  exact continuousOn_univ.1 (h.continuousOn isOpen_univ)

private theorem cgf_id_gaussianReal_mul (θ y : ℝ) :
    cgf id (gaussianReal 0 1) (θ * y) = θ ^ 2 / 2 * y ^ 2 := by
  rw [cgf_gaussianReal (μ := 0) (v := 1) HasLaw.id, NNReal.coe_one]
  ring

/-- **Retrieval of a random pattern below the threshold.** The variables `z j` are independent
with the law `ρ` on any space. The pattern is `x (z j)` and the query is `s (z j)`, and the other
patterns have independent coordinates with the law `η`. Let `m = E x s` and
`Λ θ = E log ∫ exp (θ y s) dη(y)`, and let `log |κ n| / n → α`. If `α < θ m - Λ θ` for some
`θ ∈ (0, λ]`, then the softmax weight of the pattern is larger than `1 - exp (-c n)`, with
probability tending to one, for every `c < λ m - (λ / θ) (α + Λ θ)`. -/
theorem tendsto_measureReal_softmaxWeight_le_of_iid (hx : Measurable x) (hs : Measurable s)
    (hκ : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * log (Fintype.card (κ n))) atTop (𝓝 α))
    (hη : ∀ t, Integrable (fun y => exp (t * y)) η) (hρ : Integrable (fun p => x p * s p) ρ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 lam) (hθρ : Integrable (fun p => cgf id η (θ * s p)) ρ) {c : ℝ}
    (hc : c < lam * ∫ p, x p * s p ∂ρ - lam / θ * (α + ∫ p, cgf id η (θ * s p) ∂ρ)) :
    Tendsto (fun n : ℕ => ((Measure.pi fun _ : Fin n => ρ).prod
      (Measure.pi fun _ : κ n => Measure.pi fun _ : Fin n => η)).real
      {q | exp (lam * ∑ j, x (q.1 j) * s (q.1 j)) / (exp (lam * ∑ j, x (q.1 j) * s (q.1 j)) +
        ∑ μ, exp (lam * ∑ j, q.2 μ j * s (q.1 j))) ≤ 1 - exp (-(c * n))}) atTop (𝓝 0) := by
  refine tendsto_measureReal_pi_prod_of_ae_infinitePi ρ
    (fun n => measurableSet_le (by fun_prop) (by fun_prop)) ?_
  have hcm := (continuous_cgf_id hη).measurable
  filter_upwards [ae_tendsto_inv_mul_sum_fin (by fun_prop) hρ,
    ae_tendsto_inv_mul_sum_fin (by fun_prop) hθρ] with z hm hΛ
  have h := tendsto_measureReal_softmaxWeight_le (ι := fun n => Fin n) (l := atTop)
    (Λ := fun θ => ∫ p, cgf id η (θ * s p) ∂ρ) (x := fun n j => x (z j)) (σ := fun n j => s (z j))
    (by simpa only [Fintype.card_fin] using! tendsto_id)
    (by simpa only [Fintype.card_fin] using hκ) hη hθ hΛ hm hc
  refine h.congr fun n => ?_
  simp only [Fintype.card_fin]
  rfl

/-- **No retrieval of a random pattern above the threshold.** Under the assumptions of
`tendsto_measureReal_softmaxWeight_le_of_iid`, let `Λ` be differentiable on an open convex set that
contains `[0, λ]`. If `θ m - Λ θ < α` for all `θ ∈ (0, λ]`, then the softmax weight of the pattern
is exponentially small, with probability tending to one. -/
theorem exists_tendsto_measureReal_le_softmaxWeight_of_iid (hx : Measurable x)
    (hs : Measurable s) (hα : 0 < α) (hlam : 0 < lam)
    (hκ : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * log (Fintype.card (κ n))) atTop (𝓝 α))
    (hη : ∀ t, Integrable (fun y => exp (t * y)) η) (hρ : Integrable (fun p => x p * s p) ρ)
    {D : Set ℝ} (hD : IsOpen D) (hDc : Convex ℝ D) (hsub : Set.Icc 0 lam ⊆ D)
    (hΛρ : ∀ θ ∈ D, Integrable (fun p => cgf id η (θ * s p)) ρ)
    (hd : DifferentiableOn ℝ (fun θ => ∫ p, cgf id η (θ * s p) ∂ρ) D)
    (hmα : ∀ θ ∈ Set.Ioc 0 lam,
      θ * ∫ p, x p * s p ∂ρ - ∫ p, cgf id η (θ * s p) ∂ρ < α) :
    ∃ c > 0, Tendsto (fun n : ℕ => ((Measure.pi fun _ : Fin n => ρ).prod
      (Measure.pi fun _ : κ n => Measure.pi fun _ : Fin n => η)).real
      {q | exp (-(c * n)) ≤ exp (lam * ∑ j, x (q.1 j) * s (q.1 j)) /
        (exp (lam * ∑ j, x (q.1 j) * s (q.1 j)) + ∑ μ, exp (lam * ∑ j, q.2 μ j * s (q.1 j)))})
      atTop (𝓝 0) := by
  have h0 : ∫ p, cgf id η (0 * s p) ∂ρ = 0 := by simp [cgf_zero]
  obtain ⟨c, hc, hgap⟩ := exists_pos_forall_mul_add_lt hα hlam (hd.continuousOn.mono hsub) h0 hmα
  refine ⟨c, hc, tendsto_measureReal_pi_prod_of_ae_infinitePi ρ
    (fun n => measurableSet_le (by fun_prop) (by fun_prop)) ?_⟩
  have hcc := continuous_cgf_id hη
  have hcm := hcc.measurable
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ
  have hae : ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ => ρ), ∀ θ ∈ D ∩ S, Tendsto
      (fun n : ℕ => (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ j : Fin n, cgf id η (θ * s (z j))) atTop
        (𝓝 (∫ p, cgf id η (θ * s p) ∂ρ)) :=
    (ae_ball_iff (hSc.mono Set.inter_subset_right)).2 fun θ hθ =>
      ae_tendsto_inv_mul_sum_fin (by fun_prop) (hΛρ θ hθ.1)
  filter_upwards [ae_tendsto_inv_mul_sum_fin (by fun_prop) hρ, hae] with z hm hΛ
  have hconv (n : ℕ) : ConvexOn ℝ D fun θ =>
      (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ j : Fin n, cgf id η (θ * s (z j)) :=
    convexOn_inv_card_mul_sum_cgf hη hDc _
  have h := tendsto_measureReal_le_softmaxWeight (ι := fun n => Fin n) (l := atTop)
    (Λ := fun θ => ∫ p, cgf id η (θ * s p) ∂ρ) (x := fun n j => x (z j)) (σ := fun n j => s (z j))
    (by simpa only [Fintype.card_fin] using! tendsto_id) hα hlam
    (by simpa only [Fintype.card_fin] using hκ) hη hD hDc hsub
    (fun θ hθ => ConvexOn.tendsto_of_forall_mem_dense hD (.of_forall hconv) hd.continuousOn hSd hΛ
      hθ) hd h0 hm hgap
  refine h.congr fun n => ?_
  simp only [Fintype.card_fin]
  rfl

/-- **Retrieval of a Gaussian pattern below the threshold.** The other patterns have standard
Gaussian coordinates. The pattern `x (z j)` and the query `s (z j)` are functions of independent
variables `z j` with a law `ρ`. Let `m = E x s` and `v = E s²`. If `α < θ m - θ² v / 2` for some
`θ ∈ (0, λ]`, then the softmax weight of the pattern tends to one. For the query `s = x` with a
standard Gaussian `x` one has `m = v = 1`, and the condition is `α < λ - λ² / 2` for `λ ≤ 1` and
`α < 1 / 2` for `λ ≥ 1`. -/
theorem tendsto_measureReal_softmaxWeight_le_gaussian (hx : Measurable x) (hs : Measurable s)
    (hκ : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * log (Fintype.card (κ n))) atTop (𝓝 α))
    (hρ : Integrable (fun p => x p * s p) ρ) (hρ2 : Integrable (fun p => s p ^ 2) ρ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 lam) {c : ℝ}
    (hc : c < lam * ∫ p, x p * s p ∂ρ - lam / θ * (α + θ ^ 2 / 2 * ∫ p, s p ^ 2 ∂ρ)) :
    Tendsto (fun n : ℕ => ((Measure.pi fun _ : Fin n => ρ).prod
      (Measure.pi fun _ : κ n => Measure.pi fun _ : Fin n => gaussianReal 0 1)).real
      {q | exp (lam * ∑ j, x (q.1 j) * s (q.1 j)) / (exp (lam * ∑ j, x (q.1 j) * s (q.1 j)) +
        ∑ μ, exp (lam * ∑ j, q.2 μ j * s (q.1 j))) ≤ 1 - exp (-(c * n))}) atTop (𝓝 0) := by
  refine tendsto_measureReal_softmaxWeight_le_of_iid hx hs hκ
    (fun t => integrable_exp_mul_gaussianReal t) hρ hθ ?_ ?_
  · simpa only [cgf_id_gaussianReal_mul] using hρ2.const_mul (θ ^ 2 / 2)
  · simpa only [cgf_id_gaussianReal_mul, integral_const_mul] using hc

/-- **No retrieval of a Gaussian pattern above the threshold.** Under the assumptions of
`tendsto_measureReal_softmaxWeight_le_gaussian`, if `θ m - θ² v / 2 < α` for all `θ ∈ (0, λ]`, then
the softmax weight of the pattern is exponentially small, with probability tending to one. -/
theorem exists_tendsto_measureReal_le_softmaxWeight_gaussian (hx : Measurable x)
    (hs : Measurable s) (hα : 0 < α) (hlam : 0 < lam)
    (hκ : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * log (Fintype.card (κ n))) atTop (𝓝 α))
    (hρ : Integrable (fun p => x p * s p) ρ) (hρ2 : Integrable (fun p => s p ^ 2) ρ)
    (hmα : ∀ θ ∈ Set.Ioc 0 lam,
      θ * ∫ p, x p * s p ∂ρ - θ ^ 2 / 2 * ∫ p, s p ^ 2 ∂ρ < α) :
    ∃ c > 0, Tendsto (fun n : ℕ => ((Measure.pi fun _ : Fin n => ρ).prod
      (Measure.pi fun _ : κ n => Measure.pi fun _ : Fin n => gaussianReal 0 1)).real
      {q | exp (-(c * n)) ≤ exp (lam * ∑ j, x (q.1 j) * s (q.1 j)) /
        (exp (lam * ∑ j, x (q.1 j) * s (q.1 j)) + ∑ μ, exp (lam * ∑ j, q.2 μ j * s (q.1 j)))})
      atTop (𝓝 0) := by
  refine exists_tendsto_measureReal_le_softmaxWeight_of_iid hx hs hα hlam hκ
    (fun t => integrable_exp_mul_gaussianReal t) hρ isOpen_univ convex_univ (Set.subset_univ _)
    (fun θ _ => ?_) ?_ ?_
  · simpa only [cgf_id_gaussianReal_mul] using hρ2.const_mul (θ ^ 2 / 2)
  · simp only [cgf_id_gaussianReal_mul, integral_const_mul]
    fun_prop
  · simpa only [cgf_id_gaussianReal_mul, integral_const_mul] using hmα

end Iid

end SpinGlasses
