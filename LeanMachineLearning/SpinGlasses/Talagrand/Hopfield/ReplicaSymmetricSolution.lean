/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ReplicaSymmetricMap
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The solution of the replica-symmetric equations of the Hopfield model

For `m = tanh (β m + h) > 0`, the replica-symmetric equations of the Hopfield model at load `α`,
`μ = 𝔼 tanh Y`, `q = 𝔼 tanh² Y`, `r = α q / (1 - β (1 - q))²` with `Y = β √r z + β μ + h`,
have exactly one solution with `|q - m²| ≤ m² / (2 β²)` and `|μ - m| ≤ m / 40`, in the admissible
region of Talagrand's Volume II (Theorem 10.2.1). The solution is the fixed point of the
contraction `hopfieldRSMap` of the previous file, so it is stable: a point of the rectangle which
solves the equations up to `ε` is within `4 ε / m²` of the solution.

## Main results

* `SpinGlasses.IsHopfieldRSSolution`: the equations together with the neighbourhood of `(m², m)`.
* `SpinGlasses.exists_const_existsUnique_isHopfieldRSSolution`: existence and uniqueness.
* `SpinGlasses.IsHopfieldRSContraction.dist_le_of_isFixedPt`: stability.
* `SpinGlasses.IsHopfieldRSContraction.tendsto_of_tendsto_load`: continuity in the load.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Theorem 10.2.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology NNReal

namespace SpinGlasses

/-- **The replica-symmetric equations of the Hopfield model** at load `α`, inverse temperature `β`
and field `h`, near the root `m` of `m = tanh (β m + h)`: the magnetization `μ`, the overlap `q` and
the variance `r` solve (10.3)-(10.5) of Talagrand's Volume II, and `(q, μ)` lies in the
neighbourhood (10.6) of `(m², m)`. -/
structure IsHopfieldRSSolution (α β h m μ q r : ℝ) : Prop where
  /-- `μ = 𝔼 tanh Y` with `Y = β √r z + β μ + h`. -/
  magnetization_eq : ∫ z, Real.tanh (β * √r * z + (β * μ + h)) ∂gaussianReal 0 1 = μ
  /-- `q = 𝔼 tanh² Y`. -/
  overlap_eq : ∫ z, Real.tanh (β * √r * z + (β * μ + h)) ^ 2 ∂gaussianReal 0 1 = q
  /-- `r = α q / (1 - β (1 - q))²`. -/
  variance_eq : r = α * q / (1 - β * (1 - q)) ^ 2
  /-- The overlap is close to `m²`. -/
  abs_overlap_sub_le : |q - m ^ 2| ≤ m ^ 2 / (2 * β ^ 2)
  /-- The magnetization is close to `m`. -/
  abs_magnetization_sub_le : |μ - m| ≤ m / 40

variable {α β h m τ μ q r : ℝ}

namespace IsHopfieldRSSolution

/-- The overlap of a solution lies in `[0, 1]`. -/
theorem overlap_mem_Icc (hS : IsHopfieldRSSolution α β h m μ q r) : q ∈ Icc 0 1 := by
  have h1 : 0 ≤ ∫ z, (1 - Real.tanh (β * √r * z + (β * μ + h)) ^ 2) ∂gaussianReal 0 1 :=
    integral_nonneg fun z => sub_nonneg.2 (abs_le.1 (Real.abs_tanh_sq_le_one _)).2
  rw [integral_one_sub_tanh_sq_mul_add_gaussianReal, hS.overlap_eq] at h1
  exact ⟨hS.overlap_eq ▸ integral_nonneg fun z => sq_nonneg _, by linarith⟩

/-- The variance of a solution is nonnegative. -/
theorem variance_nonneg (hS : IsHopfieldRSSolution α β h m μ q r) (hα : 0 ≤ α) : 0 ≤ r := by
  rw [hS.variance_eq]
  exact div_nonneg (mul_nonneg hα hS.overlap_mem_Icc.1) (sq_nonneg _)

/-- **The random field has standard deviation `β √r`, not `β √q`.** At load `α = 0` the equations
force `r = 0` and `q = μ²`. With `β √q` in the place of `β √r`, as printed after (10.6) of
Talagrand's Volume II, `𝔼 tanh Y = μ` and `𝔼 tanh² Y = q` would then give `tanh Y` variance zero,
which is false for `q ≠ 0`. -/
theorem not_eq_of_sqrt_overlap (hS : IsHopfieldRSSolution 0 β h m μ q r) (hβ : β ≠ 0)
    (hq : q ≠ 0) :
    ¬ (∫ z, Real.tanh (β * √q * z + (β * μ + h)) ∂gaussianReal 0 1 = μ ∧
      ∫ z, Real.tanh (β * √q * z + (β * μ + h)) ^ 2 ∂gaussianReal 0 1 = q) := by
  rintro ⟨h1, h2⟩
  have hr : r = 0 := by simpa using hS.variance_eq
  have hμ := hS.magnetization_eq
  have hq' := hS.overlap_eq
  simp only [hr, Real.sqrt_zero, mul_zero, zero_mul, zero_add, integral_const, probReal_univ,
    one_smul] at hμ hq'
  have hs : √q ≠ 0 := (Real.sqrt_pos.2 (hS.overlap_mem_Icc.1.lt_of_ne' hq)).ne'
  have h3 := sq_integral_tanh_lt_integral_tanh_sq_gaussianReal (mul_ne_zero hβ hs) (β * μ + h)
  rw [h1, h2, ← hq', hμ] at h3
  exact lt_irrefl _ h3

end IsHopfieldRSSolution

namespace IsHopfieldRSContraction

/-- A solution of the replica-symmetric equations gives a fixed point of the map in the
rectangle. -/
theorem isFixedPt_of_isHopfieldRSSolution (hC : IsHopfieldRSContraction α β h m τ) (hβ : 0 ≤ β)
    (hS : IsHopfieldRSSolution α β h m μ q r) :
    (μ, β * √r) ∈ Icc (m - m / 40, 0) (m + m / 40, τ) ∧
      IsFixedPt (hopfieldRSMap α β h) (μ, β * √r) := by
  obtain ⟨hD, ht⟩ := hC.sqrt_div_lt q hS.abs_overlap_sub_le
  have hr : β * √r = β * √(α * q) / (1 - β * (1 - q)) := by
    rw [hS.variance_eq, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hD.le, mul_div_assoc]
  have hμ := abs_le.1 hS.abs_magnetization_sub_le
  refine ⟨⟨⟨by linarith, by positivity⟩, by linarith, (hr.trans_lt ht).le⟩, ?_⟩
  rw [IsFixedPt, hopfieldRSMap_def]
  simp only [hS.magnetization_eq, hS.overlap_eq]
  rw [← hr]

/-- A fixed point of the map in the rectangle gives a solution of the replica-symmetric
equations. -/
theorem isHopfieldRSSolution_of_isFixedPt (hC : IsHopfieldRSContraction α β h m τ)
    {p : ℝ × ℝ} (hp : p ∈ Icc (m - m / 40, 0) (m + m / 40, τ))
    (hfix : IsFixedPt (hopfieldRSMap α β h) p) :
    ∃ q r, IsHopfieldRSSolution α β h m p.1 q r ∧ β * √r = p.2 := by
  have hQ := hC.abs_overlap_sub_le p hp
  have hD := (hC.sqrt_div_lt _ hQ).1
  rw [IsFixedPt, hopfieldRSMap_def] at hfix
  have h₁ := congrArg Prod.fst hfix
  have h₂ := congrArg Prod.snd hfix
  simp only at h₁ h₂
  refine ⟨∫ z, Real.tanh (p.2 * z + (β * p.1 + h)) ^ 2 ∂gaussianReal 0 1, _,
    ⟨?_, ?_, rfl, hQ, abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.2.1]⟩⟩, ?_⟩
  all_goals
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hD.le, ← mul_div_assoc, h₂]
  exact h₁

/-- **Stability of the replica-symmetric solution.** A point of the rectangle which the map moves by
`ε` is within `4 ε / m²` of the fixed point. -/
theorem dist_le_of_isFixedPt (hC : IsHopfieldRSContraction α β h m τ) (hm : 0 < m) {p p' : ℝ × ℝ}
    (hp : p ∈ Icc (m - m / 40, 0) (m + m / 40, τ)) (hp' : p' ∈ Icc (m - m / 40, 0) (m + m / 40, τ))
    (hfix : IsFixedPt (hopfieldRSMap α β h) p') :
    dist p p' ≤ 4 / m ^ 2 * dist p (hopfieldRSMap α β h p) := by
  have h1 := hC.dist_le p hp p' hp'
  rw [hfix.eq] at h1
  have h2 := dist_triangle p (hopfieldRSMap α β h p) p'
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- **The replica-symmetric equations have exactly one solution near `(m², m)`** whenever the map
contracts. -/
theorem existsUnique_isHopfieldRSSolution (hC : IsHopfieldRSContraction α β h m τ) (hβ : 0 < β)
    (hm : 0 < m) (hm1 : m ≤ 1) (hτ : 0 ≤ τ) :
    ∃! x : ℝ × ℝ × ℝ, IsHopfieldRSSolution α β h m x.1 x.2.1 x.2.2 := by
  have hm2 : m ^ 2 ≤ 1 := pow_le_one₀ hm.le hm1
  have hne : (Icc (m - m / 40, 0) (m + m / 40, τ) : Set (ℝ × ℝ)).Nonempty :=
    nonempty_Icc.2 ⟨by simp only; linarith, hτ⟩
  obtain ⟨K, hKm⟩ : ∃ K : ℝ≥0, (K : ℝ) = 1 - m ^ 2 / 4 := ⟨⟨_, by linarith⟩, rfl⟩
  have hK : ContractingWith K (hC.mapsTo.restrict _ _ _) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun x x' => ?_⟩
    · rw [← NNReal.coe_lt_coe, hKm, NNReal.coe_one]
      linarith [pow_pos hm 2]
    · rw [hKm]
      exact hC.dist_le x x.property x' x'.property
  obtain ⟨y, hmem, hfix, -⟩ := hK.exists_fixedPoint' isCompact_Icc.isComplete hC.mapsTo
    hne.some_mem (edist_ne_top _ _)
  obtain ⟨q, r, hS, hr⟩ := hC.isHopfieldRSSolution_of_isFixedPt hmem hfix
  refine ⟨(y.1, q, r), hS, ?_⟩
  rintro ⟨μ', q', r'⟩ hS'
  replace hS' : IsHopfieldRSSolution α β h m μ' q' r' := hS'
  obtain ⟨hmem', hfix'⟩ := hC.isFixedPt_of_isHopfieldRSSolution hβ.le hS'
  have hy' : (μ', β * √r') = y := by
    have := hC.dist_le_of_isFixedPt hm hmem' hmem hfix
    rw [hfix'.eq, dist_self, mul_zero] at this
    exact dist_le_zero.1 this
  have hμ : μ' = y.1 := congrArg Prod.fst hy'
  have hr' : β * √r' = β * √r := (congrArg Prod.snd hy').trans hr.symm
  have hq : q' = q := by rw [← hS'.overlap_eq, ← hS.overlap_eq, hr', hμ]
  simp only [Prod.mk.injEq]
  exact ⟨hμ, hq, by rw [hS'.variance_eq, hS.variance_eq, hq]⟩

/-- **Continuity of the solution in the load.** If the map contracts on one rectangle at the loads
`a i` and at their limit `α`, then the solutions at `a i` converge to the solution at `α`. -/
theorem tendsto_of_tendsto_load {I : Type*} {l : Filter I} (hβ : 0 ≤ β) (hm : 0 < m) {a : I → ℝ}
    {x : I → ℝ × ℝ × ℝ} (ha : Tendsto a l (𝓝 α)) (hC : IsHopfieldRSContraction α β h m τ)
    (hCa : ∀ᶠ i in l, IsHopfieldRSContraction (a i) β h m τ)
    (hx : ∀ᶠ i in l, IsHopfieldRSSolution (a i) β h m (x i).1 (x i).2.1 (x i).2.2)
    (hS : IsHopfieldRSSolution α β h m μ q r) :
    Tendsto (fun i => ((x i).1, β * √(x i).2.2)) l (𝓝 (μ, β * √r)) := by
  obtain ⟨hmem, hfix⟩ := hC.isFixedPt_of_isHopfieldRSSolution hβ hS
  have hlim : Tendsto (fun i => 4 / m ^ 2 * dist (μ, β * √r) (hopfieldRSMap (a i) β h (μ, β * √r)))
      l (𝓝 0) := by
    have h1 : Tendsto (fun i => hopfieldRSMap (a i) β h (μ, β * √r)) l (𝓝 (μ, β * √r)) := by
      conv_rhs => rw [← hfix.eq]
      simp only [hopfieldRSMap_def]
      exact tendsto_const_nhds.prodMk_nhds
        ((((ha.mul_const _).sqrt).const_mul β).div_const _)
    have h2 := (Tendsto.dist (tendsto_const_nhds (x := (μ, β * √r))) h1).const_mul (4 / m ^ 2)
    rwa [dist_self, mul_zero] at h2
  refine tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim)
  filter_upwards [hCa, hx] with i hCi hxi
  obtain ⟨hmem', hfix'⟩ := hCi.isFixedPt_of_isHopfieldRSSolution hβ hxi
  rw [dist_comm]
  exact hCi.dist_le_of_isFixedPt hm hmem hmem' hfix'

end IsHopfieldRSContraction

/-- **Theorem 10.2.1 (Talagrand, Volume II): the replica-symmetric equations of the Hopfield model
have exactly one solution near `(m², m)`.** There is a universal constant `Λ` such that, if `β > 1`,
`h ≥ 0`, `m = tanh (β m + h) > 0` and the load `α ≥ 0` satisfies `α ≤ m⁴ / Λ` when `β ≤ 2` and
`α ≤ 1 / (Λ log β)` when `β ≥ 2`, then the equations have exactly one solution `(μ, q, r)` with
`|q - m²| ≤ m² / (2 β²)` and `|μ - m| ≤ m / 40`. The book assumes `h > 0`; here `h = 0` is allowed,
`m` being then the positive root. -/
theorem exists_const_existsUnique_isHopfieldRSSolution :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ α β h m : ℝ, 1 < β → 0 ≤ h → 0 < m → Real.tanh (β * m + h) = m → 0 ≤ α →
      (β ≤ 2 ∧ α ≤ m ^ 4 / Λ ∨ 2 ≤ β ∧ α ≤ 1 / (Λ * Real.log β)) →
        ∃! x : ℝ × ℝ × ℝ, IsHopfieldRSSolution α β h m x.1 x.2.1 x.2.2 := by
  obtain ⟨Λ, hΛ, τ, -, H⟩ := exists_const_hopfieldRSMap_contraction
  refine ⟨Λ, hΛ, fun α β h m hβ hh hm hroot hα hadm => ?_⟩
  obtain ⟨hτ, -, hC⟩ := H β h m hβ hh hm hroot
  exact (hC α hα hadm).existsUnique_isHopfieldRSSolution (by linarith) hm
    (hroot ▸ (Real.tanh_lt_one _).le) (le_trans (by positivity) hτ)

end SpinGlasses
