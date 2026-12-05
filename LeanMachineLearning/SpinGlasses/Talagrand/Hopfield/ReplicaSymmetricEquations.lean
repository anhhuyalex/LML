/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CavityGibbsRelations
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CavityOverlapBounds
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SiteSymmetry
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ReplicaSymmetricAlgebra

/-!
# The replica-symmetric equations hold with error `K N^{-1/4}` (Talagrand, Section 4.6)

Talagrand, *Spin Glasses*, Section 4.6, the claim stated before Proposition 4.6.1 and proved at
the end of the section: under the hypotheses of Section 4.5 (`β > 1`, `h > 0`, the positive root
`m = th(βm + h)` and load `M ≤ m⁴ N / (L β)`), the quantities `μ, ρ, r, q` of (4.163)–(4.166)
satisfy (4.167)–(4.168) with error `K N^{-1/4}`:
`μ ≃ E th Y`, `q ≃ E th² Y` with `Y = β z √r + β μ + h`, `(ρ - r)(1 - β(1 - q)) ≃ α (1 - q)` and
`r (1 - β(1 - q))² ≃ α q`, where `α = M / N`.

The sites are `Option ι`, the last site `none` is the cavity, and `N = card ι + 1`. The proof
combines
* the four cavity relations under the disorder average with (4.204)
  (`abs_integral_integral_pi_hopfieldGibbs_option_sub_le_of_card_le`),
* the bounds on the deviations of the cavity overlaps (`exists_const_integral_cavityOverlap_sub_le`,
  from Proposition 4.6.1),
* Lemma 4.6.2 (`SiteSymmetry.lean`) at the site `none`, and
* the replica-symmetric algebra (`abs_replicaSymmetric_sub_le_of_cavity`).

* `exists_const_replicaSymmetric_equations`: the main result.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

universe u v w

/-- **Talagrand, Section 4.6: the replica-symmetric equations with error `K N^{-1/4}`.** There is
a universal `L ≥ 1` such that for `β > 1`, `h > 0` and the positive root `m = th(βm + h)` there is
`K > 0` with the following property. For the pivot pattern array on `Option ι × κ` (pattern `k₀`
all ones, the other entries independent uniform signs) with `M ≤ m⁴ N / (L β)`, where
`N = card ι + 1` and `M = card κ`, the quantities `μ = ν(m_{k₀})`, `ρ = ν(∑_{k ≠ k₀} m_k²)`,
`r = ν(∑_{k ≠ k₀} m_k(σ¹) m_k(σ²))` and `q = ν(R_{1,2})` of (4.163)–(4.166) satisfy
(4.167)–(4.168) up to `K N^{-1/4}`, with `α = M / N` and `Y = β z √r + β μ + h`. -/
theorem exists_const_replicaSymmetric_equations :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : Option ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : Option ι × κ // p.2 ≠ k₀}) => ζ q.1) P →
      (∀ q : {p : Option ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P) →
      (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * (Fintype.card ι + 1) →
      let N : ℝ := Fintype.card ι + 1
      let G : Ω → Measure (Option ι → ℤˣ) := fun ω => Measure.count.tilted fun σ =>
        -hopfieldHamiltonian β (fun _ => h) (fun i l => ζ (i, l) ω) σ
      let mag : Ω → (Option ι → ℤˣ) → EuclideanSpace ℝ κ := fun ω =>
        hopfieldMagnetization fun i l => ζ (i, l) ω
      let s : Finset κ := Finset.univ.filter (· ≠ k₀)
      let μ := ∫ ω, ∫ σ, mag ω σ k₀ ∂G ω ∂P
      let ρ := ∫ ω, ∫ σ, ∑ j ∈ s, mag ω σ j ^ 2 ∂G ω ∂P
      let r := ∫ ω, ∫ x, ∑ j ∈ s, mag ω x.1 j * mag ω x.2 j ∂(G ω).prod (G ω) ∂P
      let q := ∫ ω, ∫ x, N⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ) ∂(G ω).prod (G ω) ∂P
      let α : ℝ := Fintype.card κ / N
      let Y : ℝ → ℝ := fun z => β * √r * z + (β * μ + h)
      |μ - ∫ z, Real.tanh (Y z) ∂(gaussianReal 0 1)| ≤ K * N ^ (-(1 / 4 : ℝ)) ∧
      |q - ∫ z, Real.tanh (Y z) ^ 2 ∂(gaussianReal 0 1)| ≤ K * N ^ (-(1 / 4 : ℝ)) ∧
      |(ρ - r) * (1 - β * (1 - q)) - α * (1 - q)| ≤ K * N ^ (-(1 / 4 : ℝ)) ∧
      |r * (1 - β * (1 - q)) ^ 2 - α * q| ≤ K * N ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨L, hL, h5⟩ := exists_const_integral_cavityOverlap_sub_le.{u, v, w}
  refine ⟨L, hL, fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K₅, hK₅, h5'⟩ := h5 hβ hh hm hroot
  sorry

end SpinGlasses
