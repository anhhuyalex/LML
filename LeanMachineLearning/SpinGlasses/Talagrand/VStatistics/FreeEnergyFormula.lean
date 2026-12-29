/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointRS
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyDensity
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyDerivativeQ
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointContinuity

/-!
# Section 5.5: the pressure `p*_{N,M}` in terms of `r(α, q)`, given the pair-product estimate

The `q`-derivative (5.101) of `p*_{N,M}` (`FreeEnergyDerivativeQ`) is `-1/2` times the average of
the two-replica pair product.  This file integrates it against the book's (5.102), the estimate
that this average is `r(α, q) = α r*(q, γ_{α,q})` up to an error `ε`, taken as a hypothesis
`hpair`, and integrates it from `q` to `1` using the value (5.103) of `p*_{N,M}(1)`.

## Main declarations

* `SpinGlasses.PairPotentialTwo.continuousOn_rAQ`: `x ↦ r(α, x)` is continuous on `[0, 1]`.
* `SpinGlasses.exists_hasDerivAt_pStar_q_add_le_of_pairProduct`: `∂_q p* = -r/2` up to `ε/2`.
* `SpinGlasses.PairPotentialTwo.abs_pStar_sub_integral_rAQ_le`:
  `|p*(q) - (p*(1) + (1/2) ∫_q^1 r(α, x) dx)| ≤ ε/2`.
* `SpinGlasses.PairPotentialTwo.hasDerivAt_Wfun_q_of_eq`: (5.93), `∂W/∂q = -r(α, q)/2`, given the
  formula for `W`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal BoundedContinuousFunction SpinGlasses.FreeEnergyNotation
  SpinGlasses.FieldEnergyNotation SpinGlasses.StdGaussianNotation

namespace SpinGlasses

/-- **`x ↦ r(α, x) = α r*(x, γ_{α,x})` is continuous on `[0, 1]`**, for a two-body potential with
bounded second derivatives and `4 e⁴ α D ≤ 1`: the fixed points `γ_{α,x}` depend continuously
on `x` in the sup norm, and so does `γ'_{α,x}`. -/
theorem PairPotentialTwo.continuousOn_rAQ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) {α : ℝ} (hα : 0 ≤ α)
    (hαD : 4 * Real.exp 4 * α * D ≤ 1) :
    ContinuousOn (fun x : ℝ => rAQ[u, α, x]) (Icc 0 1) := by
  have hm : ∀ q : ℝ, Measurable fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2 := fun q => by
    fun_prop
  have hP := hu.toPairPotential
  obtain ⟨g, hg1, hg, hgc⟩ := hP.exists_continuousOn_gaussian_fixedPoint hα hαD
  have hWc : ∀ t, Continuous fun x => w x t := fun t =>
    continuous_iff_continuousAt.2 fun x => (hu.hasDerivAt_partial x t).continuousAt
  have hcont : ∀ q, Continuous (tiltedFieldOperator γ γ
      (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α (fun t x => w x t) (g q)) := fun q =>
    continuous_tiltedFieldOperator (hm q) (fun t x => hu.abs_partial_le x t)
      hu.measurable_partial_snd hWc (g q).continuous.measurable
  let g' : ℝ → ℝ →ᵇ ℝ := fun q => BoundedContinuousFunction.ofNormedAddCommGroup _ (hcont q)
    (α * D) fun x => by
      rw [Real.norm_eq_abs]
      exact abs_tiltedFieldOperator_le hα (fun t x => hu.abs_partial_le x t) _ x
  have hg'q : ∀ q x, g' q x = tiltedFieldOperator γ γ
      (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α (fun t x => w x t) (g q) x :=
    fun q x => rfl
  have hderiv : ∀ q x, deriv (g q) x = g' q x := fun q x =>
    (hasDerivAt_of_tiltedFieldOperator_fixedPoint_pairPotential
      (μ := γ) (ν := γ) hP (hm q) (hg q) x).deriv
  have hrc : ContinuousOn (fun q => α * ∫ z, (∫ ξ, deriv (g q) (√q * z + √(1 - q) * ξ)
      ∂(Measure.tilted γ fun ξ => g q (√q * z + √(1 - q) * ξ))) ^ 2 ∂γ) (Icc 0 1) := by
    simp_rw [hderiv]
    exact continuousOn_mul_integral_sq_integral_tilted_gaussian (L := D.toNNReal)
      (L' := D.toNNReal) (D' := D) (W := fun t x => w x t) hu.abs_le hP.lipschitzWith_fst hα hαD
      (fun t x => hu.abs_partial_le x t) hu.lipschitzWith_snd_w (fun q _ => hg1 q)
      (fun q _ => hg q) (fun q _ => hg'q q)
  refine hrc.congr fun q _ => ?_
  obtain ⟨hmf, hf1, hf⟩ := fieldFixedPoint_spec hu.abs_le hP.measurable_fst hP.continuous_snd hα hαD
    q
  have heq : fieldFixedPoint u α q = ⇑(g q) :=
    eq_of_tiltedFieldOperator_fixedPoint (hm q) hu.abs_le hP.measurable_fst hα hαD hmf
      (g q).continuous.measurable hf1
      (fun y => (Real.norm_eq_abs _).symm.trans_le (((g q).norm_coe_le_norm y).trans (hg1 q)))
      hf (hg q)
  simp only [heq]

/-- **The `q`-derivative of the pressure is `-r(α, q)/2` up to the pair-product error**: if the
two-replica pair product of (5.101) is within `ε` of `r(α, q)`, then `p*_{N,M}` has a derivative
`d` at `q ∈ (0, 1)` with `|d + r(α, q)/2| ≤ ε / 2`. -/
theorem exists_hasDerivAt_pStar_q_add_le_of_pairProduct {u w w₁ : ℝ → ℝ → ℝ} {D α ε : ℝ}
    (hu : PairPotential u w w₁ D) {N M : ℕ} {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hpair : |𝔼ξ₂⟨decoupledPairProduct N M w q z τ⟩[z, τ : Fin M;
      pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q] - rAQ[u, α, q]| ≤ ε) :
    ∃ d : ℝ, HasDerivAt (fun q' : ℝ => pStar[N, M, u, q']) d q ∧
      |d + rAQ[u, α, q] / 2| ≤ ε / 2 := by
  refine ⟨_, hasDerivAt_pStar_q hu hq, ?_⟩
  have e : -(1 / 2) * 𝔼ξ₂⟨decoupledPairProduct N M w q z τ⟩[z, τ : Fin M;
      pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q] + rAQ[u, α, q] / 2 =
      -(1 / 2) * (𝔼ξ₂⟨decoupledPairProduct N M w q z τ⟩[z, τ : Fin M;
      pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q] - rAQ[u, α, q]) := by ring
  rw [e, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- **(5.102) integrated, in terms of the pair product.** If the two-replica pair product of
(5.101) is within `ε` of `r(α, x)` for every `x ∈ (0, 1)`, then `p*_{N,M}(q)` is within `ε / 2` of
`p*_{N,M}(1) + (1/2) ∫_q^1 r(α, x) dx` for `q ∈ [0, 1]`.  The value at `q = 1` is (5.103). -/
theorem PairPotentialTwo.abs_pStar_sub_integral_rAQ_le {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ}
    {D : ℝ} (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) {α : ℝ} (hα : 0 ≤ α)
    (hαD : 4 * Real.exp 4 * α * D ≤ 1) {N M : ℕ} {ε : ℝ}
    (hpair : ∀ x ∈ Ioo (0 : ℝ) 1,
      |𝔼ξ₂⟨decoupledPairProduct N M w x z τ⟩[z, τ : Fin M;
        pairFieldEnergy (1 / ((N : ℝ) + 1)) u, x] - rAQ[u, α, x]| ≤ ε)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    |pStar[N, M, u, q] - (pStar[N, M, u, 1] + 1 / 2 * ∫ x in q..1, rAQ[u, α, x])| ≤ ε / 2 := by
  have hP := hu.toPairPotential
  have huc : Continuous (uncurry u) := continuous_iff_continuousAt.2 fun p =>
    (hP.hasFDerivAt p.1 p.2).continuousAt
  have hcr := hu.continuousOn_rAQ hα hαD
  have hint : IntervalIntegrable (fun x : ℝ => rAQ[u, α, x]) volume 0 1 :=
    (hcr.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  set G : ℝ → ℝ := fun x => pStar[N, M, u, x] - 1 / 2 * ∫ t in x..1, rAQ[u, α, t] with hG
  have hGc : ContinuousOn G (Icc 0 1) := by
    refine (continuous_pStar_q (N := N) (M := M) hP.abs_le huc).continuousOn.sub ?_
    refine continuousOn_const.mul ?_
    have h := intervalIntegral.continuousOn_primitive_interval' hint
      (a := 1) (by simp)
    rw [uIcc_of_le zero_le_one] at h
    refine (h.neg).congr fun x _ => ?_
    exact intervalIntegral.integral_symm 1 x
  have hGd : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ d, HasDerivAt G d x ∧ |d| ≤ ε / 2 := by
    intro x hx
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_pStar_q_add_le_of_pairProduct hu.toPairPotential hx
      (hpair x hx)
    have hcq : ContinuousAt (fun t : ℝ => rAQ[u, α, t]) x :=
      hcr.continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hint' : IntervalIntegrable (fun t : ℝ => rAQ[u, α, t]) volume x 1 := by
      refine (hcr.mono ?_).intervalIntegrable
      rw [uIcc_of_le hx.2.le]
      exact Icc_subset_Icc hx.1.le le_rfl
    have hsm : StronglyMeasurableAtFilter (fun t : ℝ => rAQ[u, α, t]) (nhds x) volume :=
      (hcr.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
    have hI := intervalIntegral.integral_hasDerivAt_left hint' hsm hcq
    refine ⟨d - 1 / 2 * -rAQ[u, α, x], hd.sub (hI.const_mul (1 / 2)), ?_⟩
    have e : d - 1 / 2 * -rAQ[u, α, x] = d + rAQ[u, α, x] / 2 := by ring
    rw [e]
    exact hd'
  have hmv := norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo hGc hGd hq
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
  have habs : |(1 : ℝ) - q| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.2 hq.2)]; linarith [hq.1]
  have hε : 0 ≤ ε / 2 := by
    obtain ⟨x, hx⟩ : (Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num, by norm_num⟩
    exact div_nonneg ((abs_nonneg _).trans (hpair x hx)) (by norm_num)
  have h2 : |G q - G 1| ≤ ε / 2 := by
    rw [abs_sub_comm]
    exact hmv.trans (mul_le_of_le_one_right hε habs)
  have e : pStar[N, M, u, q] - (pStar[N, M, u, 1] + 1 / 2 * ∫ x in q..1, rAQ[u, α, x]) =
      G q - G 1 := by
    simp only [hG, intervalIntegral.integral_same, mul_zero, sub_zero]
    ring
  rw [e]
  exact h2

/-- **(5.93), given the formula for `W`.** If
`W(α, x) = (α²/2) E u(z, z') + (1/2) ∫_x^1 r(α, x') dx'` on a neighbourhood of `q ∈ (0, 1)`,
then `∂W/∂q = -r(α, q)/2` at `q`.  The formula for `W` is the end of the proof of
Proposition 5.5.6, obtained from (5.91) and the integrated (5.102). -/
theorem PairPotentialTwo.hasDerivAt_Wfun_q_of_eq {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) {α : ℝ} (hα : 0 ≤ α)
    (hαD : 4 * Real.exp 4 * α * D ≤ 1) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hW : ∀ x ∈ Icc (0 : ℝ) 1, Wfun[u, α, x] =
      α ^ 2 / 2 * ∫ z : ℝ, ∫ z' : ℝ, u z z' ∂γ ∂γ + 1 / 2 * ∫ t in x..1, rAQ[u, α, t]) :
    HasDerivAt (fun q' : ℝ => Wfun[u, α, q']) (-(rAQ[u, α, q] / 2)) q := by
  have hcr := hu.continuousOn_rAQ hα hαD
  have hev : (fun q' : ℝ => Wfun[u, α, q']) =ᶠ[nhds q] fun q' : ℝ =>
      α ^ 2 / 2 * ∫ z : ℝ, ∫ z' : ℝ, u z z' ∂γ ∂γ + 1 / 2 * ∫ t in q'..1, rAQ[u, α, t] :=
    Filter.eventually_of_mem (Icc_mem_nhds hq.1 hq.2) fun q' hq' => hW q' hq'
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hcq : ContinuousAt (fun x : ℝ => rAQ[u, α, x]) q :=
    hcr.continuousAt (Icc_mem_nhds hq.1 hq.2)
  have hint : IntervalIntegrable (fun x : ℝ => rAQ[u, α, x]) volume q 1 := by
    refine (hcr.mono ?_).intervalIntegrable
    rw [uIcc_of_le hq.2.le]
    exact Icc_subset_Icc hq.1.le le_rfl
  have hsm : StronglyMeasurableAtFilter (fun x : ℝ => rAQ[u, α, x]) (nhds q) volume :=
    (hcr.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo q hq
  have hd := intervalIntegral.integral_hasDerivAt_left hint hsm hcq
  have h2 := (hd.const_mul (1 / 2 : ℝ)).const_add
    (α ^ 2 / 2 * ∫ z : ℝ, ∫ z' : ℝ, u z z' ∂γ ∂γ)
  convert h2 using 1
  ring

end SpinGlasses
