/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.BipartiteChannelConcentration
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.BipartiteChannelEndpoints
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannelMutualInfo
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.Basic
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannel
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeModel
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Analysis.Convex.MonotoneFamilySupInf
import LeanMachineLearning.ForMathlib.Order.SupInfExchange
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannelProduct

/-!
# The free entropy of the spiked Wishart model

Let `Y = √(lam / n) u v^T + Z` be an `m × n` matrix, where `u` has i.i.d. entries with law `μ₁`, `v`
has i.i.d. entries with law `μ₂`, and `Z` is a standard Gaussian matrix. For bounded priors the
free entropy per `n` has the replica-symmetric limit
`sup_{q₂} inf_{q₁} (ψ₂(lam α q₁) + α ψ₁(lam q₂) - lam α q₁ q₂ / 2)`, where `α = lim m / n`, the
functions `ψ₁` and `ψ₂` are the free entropies of the scalar channels, and `q₁`, `q₂` range over
`[0, E u²]` and `[0, E v²]`.

The proof is the adaptive interpolation method, with one adaptive and one constant slope.

## Main definitions

* `ProbabilityTheory.spikeWishartRSFreeEntropy`: the sup-inf formula.

## Main results

* `ProbabilityTheory.spikeWishartRSFreeEntropy_eq_iSup_iInf_swap`: the formula with the supremum
  over the other overlap.
* `ProbabilityTheory.tendsto_freeEntropy_sub_spikeWishart`: the free entropy minus the formula at
  the aspect ratio `m / n` tends to zero, for bounded aspect ratios.
* `ProbabilityTheory.tendsto_freeEntropy_spikeWishart`: the limit for `m / n → α`.
* `ProbabilityTheory.tendsto_gaussianChannelMutualInfo_spikeWishart`: the limit of the mutual
  information.

## References

* L. Miolane, *Fundamental limits of low-rank matrix estimation: the non-symmetric case*,
  arXiv:1702.00473.
* J. Barbier and N. Macris, *The adaptive interpolation method: a simple scheme to prove replica
  formulas in Bayesian inference*, arXiv:1705.02780.
-/

@[expose] public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

/-- The replica-symmetric free entropy of the spiked Wishart model with the priors `μ₁`, `μ₂`, the
signal-to-noise ratio `lam` and the aspect ratio `α`. -/
noncomputable def spikeWishartRSFreeEntropy (μ₁ μ₂ : Measure ℝ) (lam α : ℝ) : ℝ :=
  ⨆ q₂ : Icc 0 (∫ x, x ^ 2 ∂μ₂), ⨅ q₁ : Icc 0 (∫ x, x ^ 2 ∂μ₁),
    (scalarChannelFreeEntropy μ₂ (lam * α * q₁) + α * scalarChannelFreeEntropy μ₁ (lam * q₂) -
      lam * α * q₁ * q₂ / 2)

theorem spikeWishartRSFreeEntropy_def (μ₁ μ₂ : Measure ℝ) (lam α : ℝ) :
    spikeWishartRSFreeEntropy μ₁ μ₂ lam α =
      ⨆ q₂ : Icc 0 (∫ x, x ^ 2 ∂μ₂), ⨅ q₁ : Icc 0 (∫ x, x ^ 2 ∂μ₁),
        (scalarChannelFreeEntropy μ₂ (lam * α * q₁) + α * scalarChannelFreeEntropy μ₁ (lam * q₂) -
          lam * α * q₁ * q₂ / 2) := (rfl)

variable {μ₁ μ₂ : Measure ℝ} {lam : ℝ}

/-- The free entropy of a scalar channel is continuous in the signal-to-noise ratio. -/
theorem continuous_scalarChannelFreeEntropy_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : Integrable (fun x => x ^ 2) μ) {c X : ℝ} (hc : 0 ≤ c) :
    Continuous fun q : Icc 0 X => scalarChannelFreeEntropy μ (c * q) :=
  (continuousOn_scalarChannelFreeEntropy h).comp_continuous (by fun_prop)
    fun q => mul_nonneg hc q.property.1

/-- The potential of the replica-symmetric formula is bounded below in the inner variable. -/
theorem bddBelow_spikeWishart_row [IsProbabilityMeasure μ₂] (h₂ : Integrable (fun x => x ^ 2) μ₂)
    {α X : ℝ} (hlam : 0 ≤ lam) (hα : 0 ≤ α) (q : ℝ) :
    BddBelow (range fun q₁ : Icc 0 X => scalarChannelFreeEntropy μ₂ (lam * α * q₁) +
      α * scalarChannelFreeEntropy μ₁ (lam * q) - lam * α * q₁ * q / 2) := by
  have h := continuous_scalarChannelFreeEntropy_mul (X := X) h₂ (mul_nonneg hlam hα)
  exact (isCompact_range (by fun_prop)).bddBelow

/-- **The two overlaps play the same role in the replica-symmetric formula** of the spiked Wishart
model: the supremum can be over either of them, with the infimum over the other one. -/
theorem spikeWishartRSFreeEntropy_eq_iSup_iInf_swap [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (h₁ : Integrable (fun x => x ^ 2) μ₁)
    (h₂ : Integrable (fun x => x ^ 2) μ₂)
    {α : ℝ} (hlam : 0 ≤ lam) (hα : 0 ≤ α) :
    spikeWishartRSFreeEntropy μ₁ μ₂ lam α =
      ⨆ q₁ : Icc 0 (∫ x, x ^ 2 ∂μ₁), ⨅ q₂ : Icc 0 (∫ x, x ^ 2 ∂μ₂),
        (scalarChannelFreeEntropy μ₂ (lam * α * q₁) + α * scalarChannelFreeEntropy μ₁ (lam * q₂) -
          lam * α * q₁ * q₂ / 2) := by
  have hla := mul_nonneg hlam hα
  have c1 := continuous_scalarChannelFreeEntropy_mul (X := ∫ x, x ^ 2 ∂μ₂) h₁ hlam
  rw [spikeWishartRSFreeEntropy_def]
  refine ciSup_ciInf_eq_ciSup_ciInf_of_forall_exists (fun q₂ => ?_) (fun q₁ => ?_) (fun q₂ => ?_)
    fun q₁ => ?_
  · exact bddBelow_spikeWishart_row h₂ hlam hα _
  · exact (isCompact_range (by fun_prop)).bddBelow
  · have hq := mul_nonneg hlam q₂.property.1
    refine ⟨⟨_, scalarChannelOverlap_nonneg μ₁ (lam * q₂), scalarChannelOverlap_le h₁ hq⟩,
      fun q => ?_⟩
    have h := mul_le_mul_of_nonneg_left
      (scalarChannelFreeEntropy_add_mul_sub_le h₁ hq (mul_nonneg hlam q.property.1)) hα
    dsimp only
    linarith
  · have hq := mul_nonneg hla q₁.property.1
    refine ⟨⟨_, scalarChannelOverlap_nonneg μ₂ (lam * α * q₁), scalarChannelOverlap_le h₂ hq⟩,
      fun q => ?_⟩
    have h := scalarChannelFreeEntropy_add_mul_sub_le h₂ hq (mul_nonneg hla q.property.1)
    dsimp only
    linarith

/-- The formula in the variable `r = lam * q₂` of the adaptive interpolation method. -/
private theorem spikeWishartRSFreeEntropy_eq_iSup_mul (hlam : 0 ≤ lam) (α : ℝ) :
    spikeWishartRSFreeEntropy μ₁ μ₂ lam α =
      ⨆ r : Icc 0 (lam * ∫ x, x ^ 2 ∂μ₂), ⨅ q₁ : Icc 0 (∫ x, x ^ 2 ∂μ₁),
        (scalarChannelFreeEntropy μ₂ (lam * α * q₁) + α * scalarChannelFreeEntropy μ₁ r -
          α / 2 * r * q₁) := by
  have hρ : 0 ≤ ∫ x, x ^ 2 ∂μ₂ := integral_nonneg fun _ => sq_nonneg _
  have hsurj : Function.Surjective fun q₂ : Icc 0 (∫ x, x ^ 2 ∂μ₂) =>
      (⟨lam * q₂, mul_nonneg hlam q₂.property.1, mul_le_mul_of_nonneg_left q₂.property.2 hlam⟩ :
        Icc 0 (lam * ∫ x, x ^ 2 ∂μ₂)) := by
    rintro ⟨r, hr0, hr⟩
    rcases hlam.eq_or_lt with h | h
    · exact ⟨⟨0, le_rfl, hρ⟩, Subtype.ext (by simp only [← h, zero_mul] at hr ⊢; linarith)⟩
    · exact ⟨⟨r / lam, div_nonneg hr0 hlam, (div_le_iff₀' h).2 hr⟩,
        Subtype.ext (mul_div_cancel₀ r h.ne')⟩
  rw [← hsurj.iSup_comp, spikeWishartRSFreeEntropy_def]
  exact iSup_congr fun q₂ => iInf_congr fun q₁ => by ring

variable [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

/-- The formula is Lipschitz in the aspect ratio. -/
theorem exists_forall_abs_spikeWishartRSFreeEntropy_sub_le (h₁ : Integrable (fun x => x ^ 2) μ₁)
    (h₂ : Integrable (fun x => x ^ 2) μ₂) (hlam : 0 ≤ lam) : ∃ C, ∀ α ≥ 0, ∀ β ≥ 0,
      |spikeWishartRSFreeEntropy μ₁ μ₂ lam α - spikeWishartRSFreeEntropy μ₁ μ₂ lam β| ≤
        C * |α - β| := by
  set ρ₁ := ∫ x, x ^ 2 ∂μ₁
  set ρ₂ := ∫ x, x ^ 2 ∂μ₂
  have hρ₁ : 0 ≤ ρ₁ := integral_nonneg fun _ => sq_nonneg _
  have hρ₂ : 0 ≤ ρ₂ := integral_nonneg fun _ => sq_nonneg _
  have : Nonempty (Icc 0 ρ₁) := ⟨⟨0, le_rfl, hρ₁⟩⟩
  have : Nonempty (Icc 0 ρ₂) := ⟨⟨0, le_rfl, hρ₂⟩⟩
  refine ⟨ρ₂ / 2 * (lam * ρ₁) + (|scalarChannelFreeEntropy μ₁ 0| + ρ₁ / 2 * (lam * ρ₂)) +
    lam * ρ₁ * ρ₂ / 2, fun α hα β hβ => ?_⟩
  simp only [spikeWishartRSFreeEntropy_def]
  refine abs_iSup_iInf_sub_iSup_iInf_le fun ⟨q₂, hq₂⟩ ⟨q₁, hq₁⟩ => ?_
  have hd := abs_nonneg (α - β)
  have e1 : |scalarChannelFreeEntropy μ₂ (lam * α * q₁) -
      scalarChannelFreeEntropy μ₂ (lam * β * q₁)| ≤ ρ₂ / 2 * (lam * ρ₁) * |α - β| := by
    have h := (lipschitzOnWith_scalarChannelFreeEntropy h₂).dist_le_mul (lam * α * q₁)
      (mul_nonneg (mul_nonneg hlam hα) hq₁.1) (lam * β * q₁) (mul_nonneg (mul_nonneg hlam hβ) hq₁.1)
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity), ← sub_mul, ← mul_sub,
      abs_mul, abs_mul, abs_of_nonneg hlam, abs_of_nonneg hq₁.1] at h
    refine h.trans ?_
    rw [mul_assoc (ρ₂ / 2), mul_right_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq₁.2 hlam) hd) (by positivity)
  have e2 : |α * scalarChannelFreeEntropy μ₁ (lam * q₂) -
      β * scalarChannelFreeEntropy μ₁ (lam * q₂)| ≤
      (|scalarChannelFreeEntropy μ₁ 0| + ρ₁ / 2 * (lam * ρ₂)) * |α - β| := by
    have h := (lipschitzOnWith_scalarChannelFreeEntropy h₁).dist_le_mul (lam * q₂)
      (mul_nonneg hlam hq₂.1) 0 self_mem_Ici
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity), sub_zero,
      abs_of_nonneg (mul_nonneg hlam hq₂.1)] at h
    rw [← sub_mul, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hd
    have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq₂.2 hlam)
      (show 0 ≤ ρ₁ / 2 by positivity)
    linarith [abs_sub_abs_le_abs_sub (scalarChannelFreeEntropy μ₁ (lam * q₂))
      (scalarChannelFreeEntropy μ₁ 0)]
  have e3 : |lam * α * q₁ * q₂ / 2 - lam * β * q₁ * q₂ / 2| ≤ lam * ρ₁ * ρ₂ / 2 * |α - β| := by
    rw [show lam * α * q₁ * q₂ / 2 - lam * β * q₁ * q₂ / 2 = lam * q₁ * q₂ / 2 * (α - β) by ring,
      abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg hlam hq₁.1) hq₂.1) zero_le_two)]
    gcongr
    exacts [hq₂.1, hq₁.2, hq₂.2]
  calc _ = |(scalarChannelFreeEntropy μ₂ (lam * α * q₁) -
          scalarChannelFreeEntropy μ₂ (lam * β * q₁)) +
          (α * scalarChannelFreeEntropy μ₁ (lam * q₂) -
            β * scalarChannelFreeEntropy μ₁ (lam * q₂)) -
          (lam * α * q₁ * q₂ / 2 - lam * β * q₁ * q₂ / 2)| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add e1 e2)) e3)
    _ = _ := by ring

variable {κ : Type*} {l : Filter κ} {ι₁ ι₂ : κ → Type*} [∀ i, Fintype (ι₁ i)]
  [∀ i, Fintype (ι₂ i)] {R : ℝ}

/-- The hypothesis on the end values in the adaptive interpolation method: small starting ratios of
the side channels change the free entropy little. -/
private theorem exists_forall_eventually_abs_bipartiteFreeEntropy_sub_le [∀ i, Nonempty (ι₂ i)]
    {f : ℝ → ℝ} {B A : ℝ} (hf : Measurable f) (hB : 1 ≤ B) (hfb : ∀ x, |f x| ≤ B)
    (hμ₁ : ∀ᵐ x ∂μ₁, f x = x) (hμ₂ : ∀ᵐ x ∂μ₂, f x = x) (hlam : 0 ≤ lam)
    (hA : ∀ᶠ i in l, (Fintype.card (ι₁ i) : ℝ) / Fintype.card (ι₂ i) ≤ A)
    (hcard : Tendsto (fun i => Fintype.card (ι₁ i)) l atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s > 0, ∀ᶠ i in l, ∀ a₀ ∈ Icc s (2 * s), ∀ b₀ ∈ Icc s (2 * s),
      |bipartiteFreeEntropy (Measure.pi (Sum.elim (fun _ : ι₁ i => μ₁) fun _ : ι₂ i => μ₂))
          (fun j x => f (x (.inl j))) (fun k x => f (x (.inr k))) lam (0, a₀, b₀) -
        bipartiteFreeEntropy (Measure.pi (Sum.elim (fun _ : ι₁ i => μ₁) fun _ : ι₂ i => μ₂))
          (fun j x => f (x (.inl j))) (fun k x => f (x (.inr k))) lam (0, 0, 0)| ≤ δ ∧
      ∀ x ≥ 0, ∀ r ≥ 0,
        |bipartiteFreeEntropy (Measure.pi (Sum.elim (fun _ : ι₁ i => μ₁) fun _ : ι₂ i => μ₂))
            (fun j x => f (x (.inl j))) (fun k x => f (x (.inr k))) lam (1, a₀ + x, b₀ + r) -
          (scalarChannelFreeEntropy μ₂
              (lam * (Fintype.card (ι₁ i) / Fintype.card (ι₂ i)) * x) +
            Fintype.card (ι₁ i) / Fintype.card (ι₂ i) * scalarChannelFreeEntropy μ₁ r)| ≤ δ := by
  have hC : 0 < |A| * ((lam + 1) * B ^ 4) + 1 := by positivity
  refine ⟨δ / (|A| * ((lam + 1) * B ^ 4) + 1), div_pos hδ hC, ?_⟩
  set s := δ / (|A| * ((lam + 1) * B ^ 4) + 1) with hs
  have hs0 : 0 < s := div_pos hδ hC
  filter_upwards [hA, hcard.eventually_gt_atTop 0] with i hAi hi a₀ ha₀ b₀ hb₀
  have : Nonempty (ι₁ i) := Fintype.card_pos_iff.1 hi
  have (k : ι₁ i ⊕ ι₂ i) : IsProbabilityMeasure (Sum.elim (fun _ => μ₁) (fun _ => μ₂) k) := by
    cases k <;> simpa using ‹_›
  have hshift {t x r : ℝ} (ht : t ≤ 1) (hx : 0 ≤ x) (hr : 0 ≤ r) :
      |bipartiteFreeEntropy (Measure.pi (Sum.elim (fun _ : ι₁ i => μ₁) fun _ : ι₂ i => μ₂))
          (fun j x => f (x (.inl j))) (fun k x => f (x (.inr k))) lam (t, a₀ + x, b₀ + r) -
        bipartiteFreeEntropy (Measure.pi (Sum.elim (fun _ : ι₁ i => μ₁) fun _ : ι₂ i => μ₂))
          (fun j x => f (x (.inl j))) (fun k x => f (x (.inr k))) lam (t, x, r)| ≤ δ := by
    have h := bipartiteFreeEntropy_sub_mem_Icc
      (ν := Measure.pi (Sum.elim (fun _ : ι₁ i => μ₁) fun _ : ι₂ i => μ₂))
      (v₁ := fun j x => f (x (.inl j))) (v₂ := fun k x => f (x (.inr k)))
      (fun j => hf.comp (measurable_pi_apply _)) (fun k => hf.comp (measurable_pi_apply _)) hB
      (fun _ _ => hfb _) (fun _ _ => hfb _) hlam ht hx hr
      (le_add_of_nonneg_left (hs0.le.trans ha₀.1)) (le_add_of_nonneg_left (hs0.le.trans hb₀.1))
    rw [abs_of_nonneg h.1]
    refine h.2.trans ?_
    rw [add_sub_cancel_right, add_sub_cancel_right]
    have h1 : (lam * a₀ + b₀) * B ^ 4 / 2 ≤ (lam + 1) * B ^ 4 * s := by
      have := mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left ha₀.2 hlam) hb₀.2)
        (show 0 ≤ B ^ 4 / 2 by positivity)
      linarith
    calc _ ≤ |A| * ((lam + 1) * B ^ 4 * s) := mul_le_mul (hAi.trans (le_abs_self A)) h1
          (div_nonneg (mul_nonneg (add_nonneg (mul_nonneg hlam (hs0.le.trans ha₀.1))
            (hs0.le.trans hb₀.1)) (by positivity)) zero_le_two) (abs_nonneg A)
      _ ≤ (|A| * ((lam + 1) * B ^ 4) + 1) * s := by linarith
      _ = δ := by rw [hs, mul_div_cancel₀ _ hC.ne']
  refine ⟨by simpa using hshift zero_le_one le_rfl le_rfl, fun x hx r hr => ?_⟩
  rw [← bipartiteFreeEntropy_one hf hfb hμ₁ hμ₂ hlam hx hr]
  exact hshift le_rfl hx hr

omit [IsProbabilityMeasure μ₁] in
/-- The slopes of the function `x ↦ ψ₂(k x)` of the adaptive interpolation method. -/
private theorem mul_scalarChannelOverlap_mem_Icc (h₂ : Integrable (fun x => x ^ 2) μ₂) {k t : ℝ}
    (hk : 0 ≤ k) (ht : 0 ≤ t) :
    k * (scalarChannelOverlap μ₂ t / 2) ∈ Icc 0 (k * ((∫ x, x ^ 2 ∂μ₂) / 2)) :=
  ⟨mul_nonneg hk (div_nonneg (scalarChannelOverlap_nonneg _ _) zero_le_two),
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (scalarChannelOverlap_le h₂ ht) zero_le_two) hk⟩

/-- The function `r ↦ k ψ₁(r)` of the adaptive interpolation method is Lipschitz. -/
private theorem lipschitzOnWith_const_mul_scalarChannelFreeEntropy
    (h₁ : Integrable (fun x => x ^ 2) μ₁) {k A : ℝ} (hk : 0 ≤ k) (hkA : k ≤ A) (r₁ : ℝ) :
    LipschitzOnWith (A.toNNReal * ((∫ x, x ^ 2 ∂μ₁) / 2).toNNReal)
      (fun r => k * scalarChannelFreeEntropy μ₁ r) (Icc 0 r₁) :=
  .of_dist_le_mul fun r hr r' hr' => by
    have h := (lipschitzOnWith_scalarChannelFreeEntropy h₁).dist_le_mul r hr.1 r' hr'.1
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hk, NNReal.coe_mul, mul_assoc]
    exact mul_le_mul (hkA.trans (le_coe_toNNReal A)) h (abs_nonneg _) (NNReal.coe_nonneg _)

/-- The second moment of a coordinate, for a feature `f` that is the identity on the support. -/
private theorem integral_sq_comp_eval_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {f : ℝ → ℝ}
    (hf : Measurable f) (hf₁ : ∀ᵐ x ∂μ₁, f x = x) (j : ι₁) : ∫ x, f (x (.inl j)) ^ 2
      ∂Measure.pi (Sum.elim (fun _ : ι₁ => μ₁) fun _ : ι₂ => μ₂) ≤ ∫ x, x ^ 2 ∂μ₁ := by
  have (k : ι₁ ⊕ ι₂) : IsProbabilityMeasure (Sum.elim (fun _ => μ₁) (fun _ => μ₂) k) := by
    cases k <;> simpa using ‹_›
  refine (integral_comp_eval (μ := Sum.elim (fun _ : ι₁ => μ₁) fun _ : ι₂ => μ₂)
    (i := .inl j) (f := fun x => f x ^ 2) (hf.pow_const 2).aestronglyMeasurable).trans_le ?_
  exact (integral_congr_ae (hf₁.mono fun x hx => by simp only [hx])).le

/-- The points that the paths can reach at a time `t ≤ 1` are in a fixed square. -/
private theorem setLIntegral_reachable_le (h : ℝ × ℝ → ENNReal) {s t X Y : ℝ} (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (ht : t ≤ 1) : ∫⁻ p in Icc s (2 * s + t * X) ×ˢ Icc s (2 * s + t * Y), h p ≤
      ∫⁻ p in Icc s (2 * s + max X Y) ×ˢ Icc s (2 * s + max X Y), h p := by
  have hle {Z : ℝ} (hZ : 0 ≤ Z) (hZm : Z ≤ max X Y) :
      Icc s (2 * s + t * Z) ⊆ Icc s (2 * s + max X Y) :=
    Icc_subset_Icc_right (by linarith [mul_le_of_le_one_left hZ ht])
  exact lintegral_mono_set (Set.prod_mono (hle hX (le_max_left _ _)) (hle hY (le_max_right _ _)))

/-- The adaptive interpolation method for bounded features `f` which are the identity on the
supports of the priors. -/
private theorem tendsto_bipartiteFreeEntropy_zero_sub [∀ i, Nonempty (ι₂ i)] {f : ℝ → ℝ} {B : ℝ}
    (hf : Measurable f) (hB : 1 ≤ B) (hfb : ∀ x, |f x| ≤ B) (hf₁ : ∀ᵐ x ∂μ₁, f x = x)
    (hf₂ : ∀ᵐ x ∂μ₂, f x = x) (h₁ : Integrable (fun x => x ^ 2) μ₁)
    (h₂ : Integrable (fun x => x ^ 2) μ₂) (hlam : 0 ≤ lam) {A : ℝ}
    (hA : ∀ᶠ i in l, (Fintype.card (ι₁ i) : ℝ) / Fintype.card (ι₂ i) ≤ A)
    (hcard : Tendsto (fun i => Fintype.card (ι₁ i)) l atTop) :
    Tendsto (fun i => bipartiteFreeEntropy
        (Measure.pi (Sum.elim (fun _ : ι₁ i => μ₁) fun _ : ι₂ i => μ₂))
        (fun j x => f (x (.inl j))) (fun k x => f (x (.inr k))) lam (0, 0, 0) -
      spikeWishartRSFreeEntropy μ₁ μ₂ lam (Fintype.card (ι₁ i) / Fintype.card (ι₂ i))) l
      (𝓝 0) := by
  have (i : κ) (k : ι₁ i ⊕ ι₂ i) :
      IsProbabilityMeasure (Sum.elim (fun _ => μ₁) (fun _ => μ₂) k) := by
    cases k <;> simpa using ‹_›
  have hv₁ (i : κ) (j : ι₁ i) : Measurable fun x : ι₁ i ⊕ ι₂ i → ℝ => f (x (.inl j)) :=
    hf.comp (measurable_pi_apply _)
  have hv₂ (i : κ) (j : ι₂ i) : Measurable fun x : ι₁ i ⊕ ι₂ i → ℝ => f (x (.inr j)) :=
    hf.comp (measurable_pi_apply _)
  have hρ₁ : 0 ≤ ∫ x, x ^ 2 ∂μ₁ := integral_nonneg fun _ => sq_nonneg _
  have hρ₂ : 0 ≤ ∫ x, x ^ 2 ∂μ₂ := integral_nonneg fun _ => sq_nonneg _
  have hk (i : κ) : 0 ≤ lam * ((Fintype.card (ι₁ i) : ℝ) / Fintype.card (ι₂ i)) := by positivity
  have key := tendsto_sub_iSup_iInf_of_isAdaptiveInterpolation (l := l)
    (c := fun i => (Fintype.card (ι₁ i) : ℝ) / (2 * Fintype.card (ι₂ i)))
    (A := fun i x => scalarChannelFreeEntropy μ₂
      (lam * (Fintype.card (ι₁ i) / Fintype.card (ι₂ i)) * x))
    (a := fun i x => lam * (Fintype.card (ι₁ i) / Fintype.card (ι₂ i)) * (scalarChannelOverlap μ₂
      (lam * (Fintype.card (ι₁ i) / Fintype.card (ι₂ i)) * x) / 2))
    (B := fun i r => Fintype.card (ι₁ i) / Fintype.card (ι₂ i) * scalarChannelFreeEntropy μ₁ r)
    (mul_nonneg hlam hρ₂) (fun i => by positivity)
    (fun s hs i => isAdaptiveInterpolation_bipartite (hv₁ i) (hv₂ i) hB (fun _ _ => hfb _)
      (fun _ _ => hfb _) hlam hρ₁ (fun j => integral_sq_comp_eval_le hf hf₁ j) _ hs)
    (fun s i => ((continuous_bipartiteAverage_sq_sub (hv₁ i) (hv₂ i) hB (fun _ _ => hfb _)
      (fun _ _ => hfb _) (measurable_meanOverlap (hv₁ i)) (abs_meanOverlap_le
        fun _ _ => hfb _)).sqrt.const_mul _).measurable)
    (fun s i θ => by positivity)
    (fun s _ => .of_forall fun i θ _ r _ => abs_bipartiteDeriv_sub_le (hv₁ i) (hv₂ i)
      (fun _ _ => hfb _) (fun _ _ => hfb _) hlam θ r)
    (fun s hs η hη => by
      obtain ⟨n₀, hn₀⟩ := exists_forall_lintegral_bipartiteError_le (A := A) hB hlam hs
        (2 * s + max (∫ x, x ^ 2 ∂μ₁) (lam * ∫ x, x ^ 2 ∂μ₂)) hη
      filter_upwards [hA, hcard.eventually_ge_atTop n₀] with i hAi hi t ht
      exact (setLIntegral_reachable_le _ hρ₁ (mul_nonneg hlam hρ₂) ht.2).trans
        (hn₀ ℝ (ι₁ i) (ι₂ i) (Sum.elim (fun _ => μ₁) fun _ => μ₂) (fun _ => f) hi
          ((div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)).1 hAi) (fun _ => hf) (fun _ => hfb)
          t ht))
    (fun δ hδ => by
      obtain ⟨s, hs, h⟩ := exists_forall_eventually_abs_bipartiteFreeEntropy_sub_le hf hB hfb
        hf₁ hf₂ hlam hA hcard hδ
      exact ⟨s, hs, h.mono fun i hi a₀ ha₀ b₀ hb₀ => ⟨(hi a₀ ha₀ b₀ hb₀).1,
        fun x hx r hr => (hi a₀ ha₀ b₀ hb₀).2 x hx.1 r hr.1⟩⟩)
    (.of_forall fun i x hx y hy => by
      have h := scalarChannelFreeEntropy_add_mul_sub_le h₂ (mul_nonneg (hk i) hx.1)
        (mul_nonneg (hk i) hy.1)
      linarith)
    (.of_forall fun i x hx =>
      have h := mul_scalarChannelOverlap_mem_Icc h₂ (hk i) (mul_nonneg (hk i) hx.1)
      ⟨h.1, h.2.trans_eq (by field_simp)⟩)
    (hA.mono fun i hi => lipschitzOnWith_const_mul_scalarChannelFreeEntropy h₁ (by positivity) hi _)
  refine key.congr fun i => ?_
  rw [spikeWishartRSFreeEntropy_eq_iSup_mul hlam]
  exact congrArg (_ - ·) (iSup_congr fun r => iInf_congr fun q => by ring)

/-- **The free entropy of the spiked Wishart model.** Let `ι₁ i` and `ι₂ i` be finite index sets
with `|ι₁ i| → ∞` and bounded aspect ratio `|ι₁ i| / |ι₂ i|`. For bounded priors the free entropy
per `|ι₂ i|` minus the replica-symmetric formula at this aspect ratio tends to zero. -/
theorem tendsto_freeEntropy_sub_spikeWishart [∀ i, Nonempty (ι₂ i)] (hμ₁ : ∀ᵐ x ∂μ₁, |x| ≤ R)
    (hμ₂ : ∀ᵐ x ∂μ₂, |x| ≤ R) (hlam : 0 ≤ lam) {A : ℝ}
    (hA : ∀ᶠ i in l, (Fintype.card (ι₁ i) : ℝ) / Fintype.card (ι₂ i) ≤ A)
    (hcard : Tendsto (fun i => Fintype.card (ι₁ i)) l atTop) :
    Tendsto (fun i => separableFreeEntropy
        ((Measure.pi fun _ : ι₁ i => μ₁).prod (Measure.pi fun _ : ι₂ i => μ₂)) (fun _ => 1)
        (fun k x => spikeWishartSignal lam x k) / Fintype.card (ι₂ i) -
      spikeWishartRSFreeEntropy μ₁ μ₂ lam (Fintype.card (ι₁ i) / Fintype.card (ι₂ i))) l
      (𝓝 0) := by
  set B := max R 1
  have hB : 1 ≤ B := le_max_right _ _
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  set f : ℝ → ℝ := fun x => max (-B) (min B x)
  have hf : Measurable f := measurable_const.max (measurable_const.min measurable_id)
  have hfb (x : ℝ) : |f x| ≤ B := abs_max_neg_min_left_le hB0 x
  have hf₁ : ∀ᵐ x ∂μ₁, f x = x := hμ₁.mono fun x hx =>
    TauCeti.max_neg_min_eq_self_of_abs_le (hx.trans (le_max_left _ _))
  have hf₂ : ∀ᵐ x ∂μ₂, f x = x := hμ₂.mono fun x hx =>
    TauCeti.max_neg_min_eq_self_of_abs_le (hx.trans (le_max_left _ _))
  refine (tendsto_bipartiteFreeEntropy_zero_sub hf hB hfb hf₁ hf₂ (integrable_sq_of_ae_abs_le hμ₁)
    (integrable_sq_of_ae_abs_le hμ₂) hlam hA hcard).congr fun i => ?_
  rw [bipartiteFreeEntropy_zero hf hf₁ hf₂]
  refine congrArg (· / _ - _) (separableFreeEntropy_congr_mul _ fun k x => ?_)
  rw [spikeWishartSignal_def, one_mul, mul_assoc]

/-- **The limit of the free entropy of the spiked Wishart model.** For bounded priors and index sets
with `|ι₁ i| → ∞` and `|ι₁ i| / |ι₂ i| → α`, the free entropy per `|ι₂ i|` tends to
`sup_{q₂} inf_{q₁} (ψ₂(lam α q₁) + α ψ₁(lam q₂) - lam α q₁ q₂ / 2)`. -/
theorem tendsto_freeEntropy_spikeWishart [∀ i, Nonempty (ι₂ i)] (hμ₁ : ∀ᵐ x ∂μ₁, |x| ≤ R)
    (hμ₂ : ∀ᵐ x ∂μ₂, |x| ≤ R) (hlam : 0 ≤ lam) {α : ℝ}
    (hα : Tendsto (fun i => (Fintype.card (ι₁ i) : ℝ) / Fintype.card (ι₂ i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι₁ i)) l atTop) :
    Tendsto (fun i => separableFreeEntropy
        ((Measure.pi fun _ : ι₁ i => μ₁).prod (Measure.pi fun _ : ι₂ i => μ₂)) (fun _ => 1)
        (fun k x => spikeWishartSignal lam x k) / Fintype.card (ι₂ i)) l
      (𝓝 (spikeWishartRSFreeEntropy μ₁ μ₂ lam α)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  obtain ⟨C, hC⟩ := exists_forall_abs_spikeWishartRSFreeEntropy_sub_le
    (integrable_sq_of_ae_abs_le hμ₁) (integrable_sq_of_ae_abs_le hμ₂) hlam
  have hα0 : 0 ≤ α := ge_of_tendsto' hα fun i => by positivity
  have h1 := tendsto_freeEntropy_sub_spikeWishart hμ₁ hμ₂ hlam
    (hα.eventually_le_const (lt_add_one α)) hcard
  have h2 : Tendsto (fun i => spikeWishartRSFreeEntropy μ₁ μ₂ lam
      (Fintype.card (ι₁ i) / Fintype.card (ι₂ i))) l (𝓝 (spikeWishartRSFreeEntropy μ₁ μ₂ lam α)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun i => hC _ (by positivity) α hα0)
      (by simpa using ((hα.sub_const α).abs.const_mul C)))
  simpa using h1.add h2

/-- The second moment of a product of two independent coordinates. -/
theorem integral_sq_mul_prod_pi {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (j : ι₁) (k : ι₂) :
    ∫ x, (x.1 j * x.2 k) ^ 2 ∂(Measure.pi fun _ : ι₁ => μ₁).prod (Measure.pi fun _ : ι₂ => μ₂) =
      (∫ x, x ^ 2 ∂μ₁) * ∫ x, x ^ 2 ∂μ₂ := by
  simp only [mul_pow]
  rw [integral_prod_mul (fun x : ι₁ → ℝ => x j ^ 2) fun x : ι₂ → ℝ => x k ^ 2,
    integral_comp_eval (μ := fun _ : ι₁ => μ₁) (f := fun x => x ^ 2) (by fun_prop),
    integral_comp_eval (μ := fun _ : ι₂ => μ₂) (f := fun x => x ^ 2) (by fun_prop)]

omit [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] in
/-- The products of two coordinates are bounded, for priors with bounded support. -/
theorem ae_abs_mul_le_prod_pi {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (hμ₁ : ∀ᵐ x ∂μ₁, |x| ≤ R) (hμ₂ : ∀ᵐ x ∂μ₂, |x| ≤ R) :
    ∀ᵐ x ∂(Measure.pi fun _ : ι₁ => μ₁).prod (Measure.pi fun _ : ι₂ => μ₂),
      ∀ p : ι₁ × ι₂, |x.1 p.1 * x.2 p.2| ≤ R * R := by
  have h₁ := (Measure.quasiMeasurePreserving_fst (ν := Measure.pi fun _ : ι₂ => μ₂)).ae
    (Measure.ae_pi_of_ae (ι := ι₁) fun _ => hμ₁)
  have h₂ := (Measure.quasiMeasurePreserving_snd (μ := Measure.pi fun _ : ι₁ => μ₁)).ae
    (Measure.ae_pi_of_ae (ι := ι₂) fun _ => hμ₂)
  exact (h₁.and h₂).mono fun x hx p => abs_mul_le_mul_of_abs_le (hx.1 p.1) (hx.2 p.2)

/-- The second moment of one entry of the rank-one signal. -/
private theorem integral_sq_spikeWishartSignal {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (p : ι₁ × ι₂) : ∫ x, spikeWishartSignal 1 x p ^ 2
      ∂(Measure.pi fun _ : ι₁ => μ₁).prod (Measure.pi fun _ : ι₂ => μ₂) =
        (∫ x, x ^ 2 ∂μ₁) * (∫ x, x ^ 2 ∂μ₂) / Fintype.card ι₂ := by
  simp only [spikeWishartSignal_def, mul_assoc, mul_pow (√_)]
  rw [integral_const_mul, integral_sq_mul_prod_pi, sq_sqrt (by positivity), one_div_mul_eq_div]

/-- The rank-one signal of bounded priors has second moments. -/
private theorem memLp_two_spikeWishartSignal {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (hμ₁ : ∀ᵐ x ∂μ₁, |x| ≤ R) (hμ₂ : ∀ᵐ x ∂μ₂, |x| ≤ R) (p : ι₁ × ι₂) :
    MemLp (fun x => spikeWishartSignal 1 x p) 2
      ((Measure.pi fun _ : ι₁ => μ₁).prod (Measure.pi fun _ : ι₂ => μ₂)) := by
  refine .of_bound (by simp only [spikeWishartSignal_def]; fun_prop)
    (√(1 / Fintype.card ι₂) * (R * R)) ((ae_abs_mul_le_prod_pi hμ₁ hμ₂).mono fun x hx => ?_)
  rw [spikeWishartSignal_def, mul_assoc, norm_mul, norm_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hx p) (sqrt_nonneg _)

/-- **The limit of the mutual information of the spiked Wishart model.** The mutual information
between the rank-one signal and the observation, per `|ι₂ i|`, tends to
`lam α E[u²] E[v²] / 2` minus the limit of the free entropy. -/
theorem tendsto_gaussianChannelMutualInfo_spikeWishart [∀ i, Nonempty (ι₂ i)]
    [∀ i, DecidableEq (ι₁ i)] [∀ i, DecidableEq (ι₂ i)] (hμ₁ : ∀ᵐ x ∂μ₁, |x| ≤ R)
    (hμ₂ : ∀ᵐ x ∂μ₂, |x| ≤ R) (hlam : 0 < lam) {α : ℝ}
    (hα : Tendsto (fun i => (Fintype.card (ι₁ i) : ℝ) / Fintype.card (ι₂ i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι₁ i)) l atTop) :
    Tendsto (fun i => gaussianChannelMutualInfo
        (((Measure.pi fun _ : ι₁ i => μ₁).prod (Measure.pi fun _ : ι₂ i => μ₂)).map
          fun x => WithLp.toLp 2 (spikeWishartSignal 1 x)) lam / Fintype.card (ι₂ i)) l
      (𝓝 (lam * α * (∫ x, x ^ 2 ∂μ₁) * (∫ x, x ^ 2 ∂μ₂) / 2 -
        spikeWishartRSFreeEntropy μ₁ μ₂ lam α)) := by
  refine (((((hα.const_mul lam).mul_const _).mul_const _).div_const 2).sub
    (tendsto_freeEntropy_spikeWishart hμ₁ hμ₂ hlam.le hα hcard)).congr fun i => Eq.symm ?_
  have hn : (Fintype.card (ι₂ i) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine (congrArg (· / _) (gaussianChannelMutualInfo_map_toLp
    (fun p => by simp only [spikeWishartSignal_def]; fun_prop)
    (memLp_two_spikeWishartSignal hμ₁ hμ₂) hlam)).trans ?_
  simp only [integral_sq_spikeWishartSignal, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
  rw [sub_div, separableFreeEntropy_congr_mul _ (a' := fun _ => 1)
    (u' := fun k x => spikeWishartSignal lam x k) fun k x => by
      rw [spikeWishartSignal_def, spikeWishartSignal_def, div_eq_mul_one_div lam,
        sqrt_mul hlam.le]
      ring]
  congr 1
  field_simp

end ProbabilityTheory
