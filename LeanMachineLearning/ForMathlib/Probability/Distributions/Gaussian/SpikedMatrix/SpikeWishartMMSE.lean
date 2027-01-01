/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeWishartLimit
import LeanMachineLearning.ForMathlib.Algebra.Order.MonotoneFixedPointProduct
import LeanMachineLearning.ForMathlib.Analysis.Convex.BoundedSupportingSlope
import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivLimitSupremum
import LeanMachineLearning.ForMathlib.Analysis.Convex.QuadraticPerturbation
import LeanMachineLearning.ForMathlib.Analysis.Convex.Subgradient.ContinuousSelection
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannelProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableMMSELimit

/-!
# The optimal error in the spiked Wishart model

Let `Y = √(lam / n) u v^T + Z` be the `m × n` observation of the spiked Wishart model, with
`m / n → α > 0`. This file computes the limit of the minimum mean square error of the matrix
`u v^T` for all but countably many signal-to-noise ratios `lam`. The limit is
`E[u²] E[v²] - q₁ q₂`, where `(q₁, q₂)` solves the fixed-point equations of state evolution
`q₁ = Q₁(lam q₂)` and `q₂ = Q₂(lam α q₁)` and attains the value of the replica-symmetric formula.
Here `Q₁` and `Q₂` are the overlaps of the scalar channels with the two priors.

The error is a derivative of the free entropy in `lam`. The free entropies are convex in `lam`, so
it is enough to differentiate the limit. Every solution of the fixed-point equations gives a convex
function of `lam` below the formula, and there is a solution for which the two functions touch.

## Main results

* `ProbabilityTheory.IsOptimalSpikeWishartOverlap`: solutions of the fixed-point equations that
  attain the formula; `ProbabilityTheory.exists_isOptimalSpikeWishartOverlap`: they exist.
* `ProbabilityTheory.isGreatest_spikeWishartRSFreeEntropy`: the formula is the maximum of the
  potential over these solutions.
* `ProbabilityTheory.convexOn_spikeWishartRSFreeEntropy`: the formula is convex in `lam`, and
  `ProbabilityTheory.countable_not_differentiableAt_spikeWishartRSFreeEntropy`.
* `ProbabilityTheory.deriv_spikeWishartRSFreeEntropy`: its derivative is `α q₁ q₂ / 2`.
* `ProbabilityTheory.differentiableAt_spikeWishartRSFreeEntropy_iff`: it is differentiable exactly
  where the optimal overlaps are unique.
* `ProbabilityTheory.tendsto_mmse_spikeWishart`: the limit of the optimal error.

## References

* L. Miolane, *Fundamental limits of low-rank matrix estimation: the non-symmetric case*,
  arXiv:1702.00473, Theorem 1 and Proposition 2.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

variable {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {lam α : ℝ}

/-! ### Fixed points of the replica-symmetric formula -/

/-- **The optimal overlaps of the spiked Wishart model.** The pair `(q₁, q₂)` solves the fixed-point
equations of state evolution, `q₁ = Q₁(lam q₂)` and `q₂ = Q₂(lam α q₁)`, and the potential at
`(q₁, q₂)` is the replica-symmetric formula. Here `Q₁` and `Q₂` are the overlaps of the scalar
channels with the priors `μ₁` and `μ₂`. -/
structure IsOptimalSpikeWishartOverlap (μ₁ μ₂ : Measure ℝ) (lam α q₁ q₂ : ℝ) : Prop where
  /-- The first fixed-point equation. -/
  left_eq : q₁ = scalarChannelOverlap μ₁ (lam * q₂)
  /-- The second fixed-point equation. -/
  right_eq : q₂ = scalarChannelOverlap μ₂ (lam * α * q₁)
  /-- The potential at the pair is the replica-symmetric formula. -/
  formula_eq : spikeWishartRSFreeEntropy μ₁ μ₂ lam α = scalarChannelFreeEntropy μ₂ (lam * α * q₁) +
    α * scalarChannelFreeEntropy μ₁ (lam * q₂) - lam * α * q₁ * q₂ / 2

namespace IsOptimalSpikeWishartOverlap

variable {q₁ q₂ : ℝ}

omit [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] in
theorem left_nonneg (h : IsOptimalSpikeWishartOverlap μ₁ μ₂ lam α q₁ q₂) : 0 ≤ q₁ :=
  h.left_eq ▸ scalarChannelOverlap_nonneg _ _

omit [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] in
theorem right_nonneg (h : IsOptimalSpikeWishartOverlap μ₁ μ₂ lam α q₁ q₂) : 0 ≤ q₂ :=
  h.right_eq ▸ scalarChannelOverlap_nonneg _ _

/-- The overlaps are at most the second moments of the priors. -/
theorem mem_Icc_prod_Icc (h : IsOptimalSpikeWishartOverlap μ₁ μ₂ lam α q₁ q₂)
    (h₁ : Integrable (fun x => x ^ 2) μ₁) (h₂ : Integrable (fun x => x ^ 2) μ₂) (hlam : 0 ≤ lam)
    (hα : 0 ≤ α) : (q₁, q₂) ∈ Icc 0 (∫ x, x ^ 2 ∂μ₁) ×ˢ Icc 0 (∫ x, x ^ 2 ∂μ₂) :=
  ⟨⟨h.left_nonneg, h.left_eq.trans_le
      (scalarChannelOverlap_le h₁ (mul_nonneg hlam h.right_nonneg))⟩,
    ⟨h.right_nonneg, h.right_eq.trans_le
      (scalarChannelOverlap_le h₂ (mul_nonneg (mul_nonneg hlam hα) h.left_nonneg))⟩⟩

end IsOptimalSpikeWishartOverlap

section Formula

variable (h₁ : Integrable (fun x => x ^ 2) μ₁) (h₂ : Integrable (fun x => x ^ 2) μ₂)
include h₁ h₂

/-- **A lower bound of the formula for every signal-to-noise ratio.** Let `q₂ = Q₂ s` be the overlap
of the scalar channel with the prior `μ₂` at some `s ≥ 0`. Then
`α ψ₁(lam q₂) + ψ₂(s) - s q₂ / 2` is at most the formula. The last two terms do not depend on
`lam`. -/
theorem add_sub_le_spikeWishartRSFreeEntropy (hlam : 0 ≤ lam) (hα : 0 ≤ α) {s : ℝ} (hs : 0 ≤ s) :
    α * scalarChannelFreeEntropy μ₁ (lam * scalarChannelOverlap μ₂ s) +
      (scalarChannelFreeEntropy μ₂ s - s * scalarChannelOverlap μ₂ s / 2) ≤
        spikeWishartRSFreeEntropy μ₁ μ₂ lam α := by
  have hρ : 0 ≤ ∫ x, x ^ 2 ∂μ₁ := integral_nonneg fun _ => sq_nonneg _
  have : Nonempty (Icc 0 (∫ x, x ^ 2 ∂μ₁)) := ⟨⟨0, le_rfl, hρ⟩⟩
  have hq := scalarChannelOverlap_le h₂ hs
  rw [spikeWishartRSFreeEntropy_def]
  have hbdd : BddAbove (range fun q₂ : Icc 0 (∫ x, x ^ 2 ∂μ₂) => ⨅ q₁ : Icc 0 (∫ x, x ^ 2 ∂μ₁),
      (scalarChannelFreeEntropy μ₂ (lam * α * q₁) + α * scalarChannelFreeEntropy μ₁ (lam * q₂) -
        lam * α * q₁ * q₂ / 2)) := by
    obtain ⟨M, hM⟩ := (isCompact_range (continuous_scalarChannelFreeEntropy_mul
      (X := ∫ x, x ^ 2 ∂μ₂) h₁ hlam)).bddAbove
    refine ⟨scalarChannelFreeEntropy μ₂ 0 + α * M, forall_mem_range.2 fun q₂ =>
      (ciInf_le (bddBelow_spikeWishart_row h₂ hlam hα _) ⟨0, le_rfl, hρ⟩).trans ?_⟩
    have h := mul_le_mul_of_nonneg_left (hM (mem_range_self q₂)) hα
    simp only [mul_zero, zero_mul, zero_div, sub_zero]
    linarith
  refine le_trans (le_ciInf fun q₁ => ?_) (le_ciSup hbdd ⟨_, scalarChannelOverlap_nonneg μ₂ s, hq⟩)
  have h := scalarChannelFreeEntropy_add_mul_sub_le h₂ hs
    (mul_nonneg (mul_nonneg hlam hα) q₁.property.1)
  dsimp only
  linarith

/-- **Optimal overlaps exist**: a solution of the fixed-point equations attains the
replica-symmetric formula. -/
theorem exists_isOptimalSpikeWishartOverlap (hlam : 0 ≤ lam) (hα : 0 ≤ α) :
    ∃ q₁ q₂, IsOptimalSpikeWishartOverlap μ₁ μ₂ lam α q₁ q₂ := by
  have hρ₁ : 0 ≤ ∫ x, x ^ 2 ∂μ₁ := integral_nonneg fun _ => sq_nonneg _
  have hρ₂ : 0 ≤ ∫ x, x ^ 2 ∂μ₂ := integral_nonneg fun _ => sq_nonneg _
  have c1 := continuous_scalarChannelFreeEntropy_mul (X := ∫ x, x ^ 2 ∂μ₂) h₁ hlam
  have hb := bddBelow_spikeWishart_row (μ₁ := μ₁) (X := ∫ x, x ^ 2 ∂μ₁) h₂ hlam hα
  have : Nonempty (Icc 0 (∫ x, x ^ 2 ∂μ₁)) := ⟨⟨0, le_rfl, hρ₁⟩⟩
  have : Nonempty (Icc 0 (∫ x, x ^ 2 ∂μ₂)) := ⟨⟨0, le_rfl, hρ₂⟩⟩
  rcases hα.eq_or_lt with rfl | hα0
  · refine ⟨_, scalarChannelOverlap μ₂ 0, rfl, by simp, ?_⟩
    simp [spikeWishartRSFreeEntropy_def]
  have hla := mul_nonneg hlam hα
  -- a maximizer `a` of the outer supremum, the minimizer `b` for it, and the overlap `a'` at `b`
  obtain ⟨a, -, ha⟩ := UpperSemicontinuousOn.exists_isMaxOn univ_nonempty isCompact_univ
    ((upperSemicontinuous_ciInf (fun q₂ : Icc 0 (∫ x, x ^ 2 ∂μ₂) => hb q₂) fun q₁ =>
      (by fun_prop : Continuous fun q₂ : Icc 0 (∫ x, x ^ 2 ∂μ₂) =>
        scalarChannelFreeEntropy μ₂ (lam * α * q₁) + α * scalarChannelFreeEntropy μ₁ (lam * q₂) -
          lam * α * q₁ * q₂ / 2).upperSemicontinuous).upperSemicontinuousOn univ)
  have hval : spikeWishartRSFreeEntropy μ₁ μ₂ lam α = ⨅ q₁ : Icc 0 (∫ x, x ^ 2 ∂μ₁),
      (scalarChannelFreeEntropy μ₂ (lam * α * q₁) + α * scalarChannelFreeEntropy μ₁ (lam * a) -
        lam * α * q₁ * a / 2) := by
    rw [spikeWishartRSFreeEntropy_def]
    exact le_antisymm (ciSup_le fun q => ha (mem_univ q))
      (le_ciSup (f := fun q₂ : Icc 0 (∫ x, x ^ 2 ∂μ₂) => ⨅ q₁ : Icc 0 (∫ x, x ^ 2 ∂μ₁),
        (scalarChannelFreeEntropy μ₂ (lam * α * q₁) + α * scalarChannelFreeEntropy μ₁ (lam * q₂) -
          lam * α * q₁ * q₂ / 2)) ⟨_, forall_mem_range.2 fun q => ha (mem_univ q)⟩ a)
  have hla0 := mul_nonneg hlam a.property.1
  obtain ⟨b, hbdef⟩ : ∃ b, b = scalarChannelOverlap μ₁ (lam * a) := ⟨_, rfl⟩
  have hb0 : b ∈ Icc 0 (∫ x, x ^ 2 ∂μ₁) :=
    hbdef ▸ ⟨scalarChannelOverlap_nonneg _ _, scalarChannelOverlap_le h₁ hla0⟩
  have hs := mul_nonneg hla hb0.1
  obtain ⟨a', ha'def⟩ : ∃ a', a' = scalarChannelOverlap μ₂ (lam * α * b) := ⟨_, rfl⟩
  have ha0 := mul_nonneg hlam (ha'def ▸ scalarChannelOverlap_nonneg μ₂ (lam * α * b))
  have e1 := hval.trans_le (ciInf_le (hb a) ⟨b, hb0⟩)
  have e2 := mul_le_mul_of_nonneg_left (scalarChannelFreeEntropy_add_mul_sub_le h₁ hla0 ha0) hα
  have e3 := add_sub_le_spikeWishartRSFreeEntropy h₁ h₂ hlam hα hs
  rw [← hbdef] at e2
  rw [← ha'def] at e3
  have e4 : scalarChannelFreeEntropy μ₁ (lam * a) +
      scalarChannelOverlap μ₁ (lam * a) / 2 * (lam * a' - lam * a) =
        scalarChannelFreeEntropy μ₁ (lam * a') := by
    rw [← hbdef]
    refine mul_left_cancel₀ hα0.ne' (e2.antisymm ?_)
    dsimp only at e1
    linarith
  have e5 := eq_of_add_mul_sub_eq_of_forall_add_mul_sub_le (convex_Ici 0)
    (d := fun t => scalarChannelOverlap μ₁ t / 2)
    (fun x hx y hy => scalarChannelFreeEntropy_add_mul_sub_le h₁ hx hy)
    ((continuousOn_scalarChannelOverlap h₁).div_const 2) ha0 hla0 e4
  refine ⟨b, a', by linarith, ha'def, le_antisymm ?_ (by linarith)⟩
  dsimp only at e1
  linarith

/-- **The replica-symmetric formula is a maximum over fixed points.** It is the greatest value of
the potential at the solutions `(q₁, q₂)` of the fixed-point equations. -/
theorem isGreatest_spikeWishartRSFreeEntropy (hlam : 0 ≤ lam) (hα : 0 ≤ α) :
    IsGreatest ((fun q : ℝ × ℝ => scalarChannelFreeEntropy μ₂ (lam * α * q.1) +
      α * scalarChannelFreeEntropy μ₁ (lam * q.2) - lam * α * q.1 * q.2 / 2) ''
        {q | q.1 = scalarChannelOverlap μ₁ (lam * q.2) ∧
          q.2 = scalarChannelOverlap μ₂ (lam * α * q.1)})
      (spikeWishartRSFreeEntropy μ₁ μ₂ lam α) := by
  obtain ⟨q₁, q₂, hq⟩ := exists_isOptimalSpikeWishartOverlap h₁ h₂ hlam hα
  refine ⟨⟨(q₁, q₂), ⟨hq.left_eq, hq.right_eq⟩, hq.formula_eq.symm⟩,
    forall_mem_image.2 fun q ⟨h, h'⟩ => ?_⟩
  have h3 := add_sub_le_spikeWishartRSFreeEntropy h₁ h₂ hlam hα
    (mul_nonneg (mul_nonneg hlam hα) (h ▸ scalarChannelOverlap_nonneg _ _ : 0 ≤ q.1))
  rw [← h'] at h3
  linarith

/-- **A supporting line of the formula.** The line through the value at `lam` with the slope
`α q₁ q₂ / 2` lies below the formula on `[0, ∞)`, for all optimal overlaps `(q₁, q₂)` at `lam`. -/
theorem spikeWishartRSFreeEntropy_add_mul_sub_le (hlam : 0 ≤ lam) (hα : 0 ≤ α) {q₁ q₂ : ℝ}
    (hq : IsOptimalSpikeWishartOverlap μ₁ μ₂ lam α q₁ q₂) {x : ℝ} (hx : 0 ≤ x) :
    spikeWishartRSFreeEntropy μ₁ μ₂ lam α + α * q₁ * q₂ / 2 * (x - lam) ≤
      spikeWishartRSFreeEntropy μ₁ μ₂ x α := by
  have h := add_sub_le_spikeWishartRSFreeEntropy h₁ h₂ hx hα
    (mul_nonneg (mul_nonneg hlam hα) hq.left_nonneg)
  have h' := mul_le_mul_of_nonneg_left (scalarChannelFreeEntropy_add_mul_sub_le h₁
    (mul_nonneg hlam hq.right_nonneg) (mul_nonneg hx hq.right_nonneg)) hα
  rw [← hq.left_eq] at h'
  rw [← hq.right_eq] at h
  rw [hq.formula_eq]
  linarith

/-- **The replica-symmetric formula is convex in the signal-to-noise ratio.** -/
theorem convexOn_spikeWishartRSFreeEntropy (hα : 0 ≤ α) :
    ConvexOn ℝ (Ici 0) fun lam => spikeWishartRSFreeEntropy μ₁ μ₂ lam α :=
  convexOn_of_forall_exists_add_mul_sub_le (convex_Ici 0) fun _ hlam =>
    let ⟨_, _, hq⟩ := exists_isOptimalSpikeWishartOverlap h₁ h₂ hlam hα
    ⟨_, fun _ hx => spikeWishartRSFreeEntropy_add_mul_sub_le h₁ h₂ hlam hα hq hx⟩

/-- **The formula is differentiable for all but countably many signal-to-noise ratios.** -/
theorem countable_not_differentiableAt_spikeWishartRSFreeEntropy (hα : 0 ≤ α) :
    {lam ∈ Ioi (0 : ℝ) | ¬DifferentiableAt ℝ
      (fun lam => spikeWishartRSFreeEntropy μ₁ μ₂ lam α) lam}.Countable := by
  simpa only [interior_Ici] using
    (convexOn_spikeWishartRSFreeEntropy h₁ h₂ hα).countable_not_differentiableAt

/-- **The derivative of the replica-symmetric formula in the signal-to-noise ratio.** If the formula
is differentiable at `lam > 0`, then its derivative is `α q₁ q₂ / 2`, for all optimal overlaps. -/
theorem deriv_spikeWishartRSFreeEntropy (hlam : 0 < lam) (hα : 0 ≤ α) {q₁ q₂ : ℝ}
    (hdiff : DifferentiableAt ℝ (fun lam => spikeWishartRSFreeEntropy μ₁ μ₂ lam α) lam)
    (hq : IsOptimalSpikeWishartOverlap μ₁ μ₂ lam α q₁ q₂) :
    deriv (fun lam => spikeWishartRSFreeEntropy μ₁ μ₂ lam α) lam = α * q₁ * q₂ / 2 := by
  have hmin : IsLocalMin (fun x => spikeWishartRSFreeEntropy μ₁ μ₂ x α -
      α * q₁ * q₂ / 2 * (x - lam)) lam := by
    filter_upwards [Ioi_mem_nhds hlam] with x hx
    linarith [spikeWishartRSFreeEntropy_add_mul_sub_le h₁ h₂ hlam.le hα hq (le_of_lt hx)]
  have h := hmin.hasDerivAt_eq_zero
    (hdiff.hasDerivAt.sub (((hasDerivAt_id' lam).sub_const lam).const_mul _))
  linarith

omit [IsProbabilityMeasure μ₂] h₂ in
/-- Two optimal pairs of overlaps with the same product are equal. -/
theorem IsOptimalSpikeWishartOverlap.eq_of_mul_eq_mul (hlam : 0 ≤ lam) {q₁ q₂ q₁' q₂' : ℝ}
    (hq : IsOptimalSpikeWishartOverlap μ₁ μ₂ lam α q₁ q₂)
    (hq' : IsOptimalSpikeWishartOverlap μ₁ μ₂ lam α q₁' q₂') (h : q₁ * q₂ = q₁' * q₂') :
    q₁ = q₁' ∧ q₂ = q₂' :=
  eq_of_mul_eq_mul_of_monotoneOn (f := fun q => scalarChannelOverlap μ₁ (lam * q))
    (g := fun q => scalarChannelOverlap μ₂ (lam * α * q))
    (fun _ hx _ hy hxy => monotoneOn_scalarChannelOverlap_Ici h₁ (mul_nonneg hlam hx)
      (mul_nonneg hlam hy) (mul_le_mul_of_nonneg_left hxy hlam))
    hq.left_nonneg hq.right_nonneg hq'.left_nonneg hq'.right_nonneg hq.left_eq hq.right_eq
    hq'.left_eq hq'.right_eq h

/-- **A limit of optimal overlaps is optimal.** Let `x i → lam > 0`, and let `(q₁ i, q₂ i)` be
optimal overlaps at `x i` that converge. Then the limits are optimal overlaps at `lam`. -/
theorem isOptimalSpikeWishartOverlap_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    (hlam : 0 < lam) (hα : 0 ≤ α) {x q₁ q₂ : ι → ℝ} {p₁ p₂ : ℝ} (hx : Tendsto x l (𝓝 lam))
    (hq : ∀ᶠ i in l, IsOptimalSpikeWishartOverlap μ₁ μ₂ (x i) α (q₁ i) (q₂ i))
    (t₁ : Tendsto q₁ l (𝓝 p₁)) (t₂ : Tendsto q₂ l (𝓝 p₂)) :
    IsOptimalSpikeWishartOverlap μ₁ μ₂ lam α p₁ p₂ := by
  have hx0 : ∀ᶠ i in l, 0 ≤ x i := (hx.eventually_const_lt hlam).mono fun _ h => h.le
  have hp₁ := ge_of_tendsto t₁ (hq.mono fun _ h => h.left_nonneg)
  have hp₂ := ge_of_tendsto t₂ (hq.mono fun _ h => h.right_nonneg)
  -- a function that is continuous on `[0, ∞)` respects limits of nonnegative arguments
  have key {g a : _ → ℝ} {t : ℝ} (hg : ContinuousOn g (Ici 0)) (h0 : 0 ≤ t)
      (ha : ∀ᶠ i in l, 0 ≤ a i) (hat : Tendsto a l (𝓝 t)) :
      Tendsto (fun i => g (a i)) l (𝓝 (g t)) :=
    (hg t h0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hat, ha⟩)
  have s₁ := hx.mul t₂
  have s₂ := (hx.mul_const α).mul t₁
  have a₁ : ∀ᶠ i in l, 0 ≤ x i * q₂ i := by
    filter_upwards [hx0, hq] with i h h' using mul_nonneg h h'.right_nonneg
  have a₂ : ∀ᶠ i in l, 0 ≤ x i * α * q₁ i := by
    filter_upwards [hx0, hq] with i h h' using mul_nonneg (mul_nonneg h hα) h'.left_nonneg
  have n₁ := mul_nonneg hlam.le hp₂
  have n₂ := mul_nonneg (mul_nonneg hlam.le hα) hp₁
  refine ⟨tendsto_nhds_unique t₁ ((key (continuousOn_scalarChannelOverlap h₁) n₁ a₁ s₁).congr'
      (hq.mono fun i h => h.left_eq.symm)),
    tendsto_nhds_unique t₂ ((key (continuousOn_scalarChannelOverlap h₂) n₂ a₂ s₂).congr'
      (hq.mono fun i h => h.right_eq.symm)), ?_⟩
  have hc := (convexOn_spikeWishartRSFreeEntropy h₁ h₂ hα).continuousOn_interior.continuousAt
    (isOpen_interior.mem_nhds (by simpa using hlam : lam ∈ interior (Ici 0)))
  refine tendsto_nhds_unique (hc.tendsto.comp hx)
    (Tendsto.congr' (hq.mono fun i h => h.formula_eq.symm) ?_)
  exact ((key (continuousOn_scalarChannelFreeEntropy h₂) n₂ a₂ s₂).add
    ((key (continuousOn_scalarChannelFreeEntropy h₁) n₁ a₁ s₁).const_mul α)).sub
      ((s₂.mul t₂).div_const 2)

/-- **The formula is differentiable exactly where the optimal overlaps are unique.** -/
theorem differentiableAt_spikeWishartRSFreeEntropy_iff (hlam : 0 < lam) (hα : 0 < α) :
    DifferentiableAt ℝ (fun lam => spikeWishartRSFreeEntropy μ₁ μ₂ lam α) lam ↔
      ∃! q : ℝ × ℝ, IsOptimalSpikeWishartOverlap μ₁ μ₂ lam α q.1 q.2 := by
  constructor
  · intro hdiff
    obtain ⟨q₁, q₂, hq⟩ := exists_isOptimalSpikeWishartOverlap h₁ h₂ hlam.le hα.le
    refine ⟨(q₁, q₂), hq, fun q hq' => Prod.ext_iff.2 (hq'.eq_of_mul_eq_mul h₁ hlam.le hq ?_)⟩
    have hd := (deriv_spikeWishartRSFreeEntropy h₁ h₂ hlam hα.le hdiff hq).symm.trans
      (deriv_spikeWishartRSFreeEntropy h₁ h₂ hlam hα.le hdiff hq')
    exact mul_left_cancel₀ hα.ne' (by linarith)
  · rintro ⟨q, -, huniq⟩
    choose! q₁ q₂ hq using fun x (hx : 0 ≤ x) =>
      exists_isOptimalSpikeWishartOverlap h₁ h₂ hx hα.le
    have hpos : ∀ᶠ x in 𝓝 lam, 0 ≤ x := (lt_mem_nhds hlam).mono fun x hx => le_of_lt hx
    have ht : Tendsto (fun x => (q₁ x, q₂ x)) (𝓝 lam) (𝓝 q) := by
      refine (isCompact_Icc.prod isCompact_Icc).tendsto_nhds_of_unique_mapClusterPt
        (hpos.mono fun x hx => (hq x hx).mem_Icc_prod_Icc h₁ h₂ hx hα.le)
        fun p _ hcl => huniq p ?_
      obtain ⟨U, hU, hp⟩ := mapClusterPt_iff_ultrafilter.1 hcl
      exact isOptimalSpikeWishartOverlap_of_tendsto h₁ h₂ hlam hα.le hU ((hpos.mono hq).filter_mono
        hU) ((continuous_fst.tendsto p).comp hp) ((continuous_snd.tendsto p).comp hp)
    rw [← huniq (q₁ lam, q₂ lam) (hq lam hlam.le)] at ht
    refine (hasDerivAt_of_continuousAt_of_le (g := fun x => α * q₁ x * q₂ x / 2) (s := Ici 0)
      (Ici_mem_nhds hlam) (fun x hx y hy => spikeWishartRSFreeEntropy_add_mul_sub_le h₁ h₂ hx hα.le
        (hq x hx) hy) ?_).differentiableAt
    exact ((((continuous_fst.tendsto _).comp ht).const_mul α).mul
      ((continuous_snd.tendsto _).comp ht)).div_const 2

end Formula

/-! ### The optimal error -/

section Error

variable {κ : Type*} {l : Filter κ} {ι₁ ι₂ : κ → Type*} [∀ i, Fintype (ι₁ i)]
  [∀ i, Fintype (ι₂ i)] {R : ℝ}

/-- **The optimal error in the spiked Wishart model.** For bounded priors let `|ι₁ i| → ∞` and
`|ι₁ i| / |ι₂ i| → α > 0`, and let the replica-symmetric formula be differentiable at `lam > 0`. Let
`(q₁, q₂)` be the optimal overlaps. Then the mean square
error per entry of the posterior mean of the matrix `u v^T` tends to `E[u²] E[v²] - q₁ q₂`. -/
theorem tendsto_mmse_spikeWishart [∀ i, Nonempty (ι₂ i)] (hμ₁ : ∀ᵐ x ∂μ₁, |x| ≤ R)
    (hμ₂ : ∀ᵐ x ∂μ₂, |x| ≤ R) (hlam : 0 < lam) (hα : 0 < α)
    (hlim : Tendsto (fun i => (Fintype.card (ι₁ i) : ℝ) / Fintype.card (ι₂ i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι₁ i)) l atTop) {q₁ q₂ : ℝ}
    (hdiff : DifferentiableAt ℝ (fun lam => spikeWishartRSFreeEntropy μ₁ μ₂ lam α) lam)
    (hq : IsOptimalSpikeWishartOverlap μ₁ μ₂ lam α q₁ q₂) :
    Tendsto (fun i => ((Fintype.card (ι₁ i) : ℝ) * Fintype.card (ι₂ i))⁻¹ * ∑ k : ι₁ i × ι₂ i,
      ∫ p, (p.1.1 k.1 * p.1.2 k.2 - separableMean
          ((Measure.pi fun _ : ι₁ i => μ₁).prod (Measure.pi fun _ : ι₂ i => μ₂))
          (fun _ => √(lam / Fintype.card (ι₂ i))) (fun k x => x.1 k.1 * x.2 k.2) p.1 p.2 k) ^ 2
        ∂((Measure.pi fun _ : ι₁ i => μ₁).prod (Measure.pi fun _ : ι₂ i => μ₂)).prod
          (Measure.pi fun _ => gaussianReal 0 1)) l
      (𝓝 ((∫ x, x ^ 2 ∂μ₁) * (∫ x, x ^ 2 ∂μ₂) - q₁ * q₂)) := by
  have h₁ := integrable_sq_of_ae_abs_le hμ₁
  have h₂ := integrable_sq_of_ae_abs_le hμ₂
  have h := tendsto_mul_sum_integral_sq_sub_separableMean (l := l)
    (ν := fun i => (Measure.pi fun _ : ι₁ i => μ₁).prod (Measure.pi fun _ : ι₂ i => μ₂))
    (u := fun i (k : ι₁ i × ι₂ i) x => x.1 k.1 * x.2 k.2) (B := fun _ => R * R)
    (c := fun i _ => √(1 / Fintype.card (ι₂ i))) (r := fun i => (Fintype.card (ι₁ i) : ℝ)⁻¹)
    (fun i k => by fun_prop) (fun i => ae_abs_mul_le_prod_pi hμ₁ hμ₂) (fun i k => sqrt_nonneg _)
    (fun i => by positivity) le_rfl ⟨hlam, lt_add_one lam⟩
    (g := fun y => α⁻¹ * spikeWishartRSFreeEntropy μ₁ μ₂ y α) (fun y hy => ?_)
    (hdiff.const_mul α⁻¹) (s := (∫ x, x ^ 2 ∂μ₁) * ∫ x, x ^ 2 ∂μ₂) ?_
  · rw [deriv_const_mul _ hdiff, deriv_spikeWishartRSFreeEntropy h₁ h₂ hlam hα.le hdiff hq]
      at h
    convert h using 2 with i
    · simp only [sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / Fintype.card (ι₂ i)), ← Finset.mul_sum,
        ← sqrt_mul hlam.le, mul_one_div]
      rw [mul_inv, one_div, mul_assoc]
    · field_simp
  · refine ((hlim.inv₀ hα.ne').mul
      (tendsto_freeEntropy_spikeWishart hμ₁ hμ₂ hy.1.le hlim hcard)).congr fun i => ?_
    have hn : (Fintype.card (ι₂ i) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [separableFreeEntropy_congr_mul _ (a' := fun _ => √y * √(1 / Fintype.card (ι₂ i)))
      (u' := fun k x => x.1 k.1 * x.2 k.2) fun k x => by
        rw [spikeWishartSignal_def, ← sqrt_mul hy.1.le]
        ring_nf]
    field_simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hcard.eventually_gt_atTop 0] with i hi
    have hm : (Fintype.card (ι₁ i) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hi.ne'
    have hn : (Fintype.card (ι₂ i) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [integral_sq_mul_prod_pi, sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / Fintype.card (ι₂ i)),
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    field_simp

end Error

end ProbabilityTheory
