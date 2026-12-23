/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RestrictedPartition
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Notation for the Gibbs measure and the averaged overlaps of the Hopfield model

Let `ζ : ι × κ → Ω → ℤˣ` be the random pattern matrix, with rows `ι` (sites) and columns `κ`
(patterns), let `β` be the inverse temperature and `h : ι → ℝ` the external field. Talagrand writes
`ν(f) = 𝔼 ⟨f⟩`. These are notations and not definitions, so a statement that uses them is
syntactically the same as the statement with the integrals written out.

* `hopfieldGibbs[β, h, η]`: the Gibbs measure for the pattern matrix `η : ι → κ → ℤˣ`.
* `patternRows[ζ, ω]`: the rows of the pattern matrix of the disorder `ω`, as vectors of
  `EuclideanSpace ℝ κ`.
* `hopfieldBall[L, β, m; k₀]`: the ball of radius `m / (L √β)` around `m e_{k₀}`.
* `hopfieldRestrictedGibbs[ι, β, h, B; ζ, ω]`: the law `G*` of Section 4.5 on the set `B`.
* `hopfieldMeanMagnetization[P, β, h, ζ; k₀]`: `μ_N = ν(m_{k₀})`.
* `hopfieldMeanOverlap[P, β, h, ζ; N]`: `q_N = ν(R_{1,2})`, where `N` is the number of sites.
* `hopfieldMeanNoiseSq[P, β, h, ζ; k₀]`: `ρ_N = ν(∑_{k ≠ k₀} m_k²)`.
* `hopfieldMeanNoiseOverlap[P, β, h, ζ; k₀]`: `r_N = ν(∑_{k ≠ k₀} m_k(σ¹) m_k(σ²))`.
* `hopfieldCavityOverlap[ι; ζ, ω; σ, k]`: the overlap `n_k(σ)` without the site `none`.

They are activated by `open scoped SpinGlasses`, and inside the namespace `SpinGlasses`.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Sections 4.1 and 4.6.
-/

public section

open MeasureTheory

namespace SpinGlasses

/-- The Gibbs measure of the Hopfield model at inverse temperature `β`, external field `h` and
pattern matrix `η`. -/
scoped notation "hopfieldGibbs[" β ", " h ", " η "]" =>
  Measure.tilted Measure.count fun σ => -hopfieldHamiltonian β h η σ

/-- The rows of the pattern matrix of the disorder `ω`. -/
scoped notation "patternRows[" ζ ", " ω "]" => fun i =>
  (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ _)

/-- The ball of radius `m / (L √β)` around `m e_{k₀}`, Talagrand (4.125). -/
scoped notation "hopfieldBall[" L ", " β ", " m "; " k₀ "]" =>
  Metric.closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) (m / (L * √β))

/-- The law `G*` of Section 4.5: the smoothed Gibbs measure with sites `ι` for the disorder `ω`,
restricted to the set `B`. -/
scoped notation "hopfieldRestrictedGibbs[" ι ", " β ", " h ", " B "; " ζ ", " ω "]" =>
  Measure.tilted (Measure.restrict volume B) fun z => ∑ i : ι, Real.log (Real.cosh
    (β * inner ℝ (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ _) z + h)) -
    β * Fintype.card ι / 2 * ‖z‖ ^ 2

/-- The mean magnetization `ν(m_{k₀})` along the pattern `k₀`. -/
scoped notation "hopfieldMeanMagnetization[" P ", " β ", " h ", " ζ "; " k₀ "]" =>
  ∫ ω, ∫ σ, hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k₀
    ∂hopfieldGibbs[β, h, fun i k => ζ (i, k) ω] ∂P

/-- The mean overlap `ν(R_{1,2})` of two replicas, for `N` sites. -/
scoped notation "hopfieldMeanOverlap[" P ", " β ", " h ", " ζ "; " N "]" =>
  ∫ ω, ∫ x, N⁻¹ * ∑ i, ((Prod.fst x i : ℤ) : ℝ) * ((Prod.snd x i : ℤ) : ℝ)
    ∂(Measure.prod hopfieldGibbs[β, h, fun i k => ζ (i, k) ω]
      hopfieldGibbs[β, h, fun i k => ζ (i, k) ω]) ∂P

/-- The mean square sum `ν(∑_{k ≠ k₀} m_k²)` of the magnetizations along the other patterns. -/
scoped notation "hopfieldMeanNoiseSq[" P ", " β ", " h ", " ζ "; " k₀ "]" =>
  ∫ ω, ∫ σ, ∑ k ∈ Finset.univ.filter (· ≠ k₀),
      hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k ^ 2
    ∂hopfieldGibbs[β, h, fun i k => ζ (i, k) ω] ∂P

/-- The mean overlap `ν(∑_{k ≠ k₀} m_k(σ¹) m_k(σ²))` of the magnetizations of two replicas along the
other patterns. -/
scoped notation "hopfieldMeanNoiseOverlap[" P ", " β ", " h ", " ζ "; " k₀ "]" =>
  ∫ ω, ∫ x, ∑ k ∈ Finset.univ.filter (· ≠ k₀),
      hopfieldMagnetization (fun i k => ζ (i, k) ω) (Prod.fst x) k *
        hopfieldMagnetization (fun i k => ζ (i, k) ω) (Prod.snd x) k
    ∂(Measure.prod hopfieldGibbs[β, h, fun i k => ζ (i, k) ω]
      hopfieldGibbs[β, h, fun i k => ζ (i, k) ω]) ∂P

/-- The cavity overlap `n_k(σ) = N⁻¹ ∑_{i ∈ ι} η_{i, k} σ_i` of the sites `Option ι` without the
site `none`, for the disorder `ω` and `N = card ι + 1`. -/
scoped notation "hopfieldCavityOverlap[" ι "; " ζ ", " ω "; " σ ", " k "]" =>
  (Fintype.card ι + 1 : ℝ)⁻¹ * ∑ i : ι, ((ζ (Option.some i, k) ω : ℤ) : ℝ) *
    ((σ (Option.some i) : ℤ) : ℝ)

end SpinGlasses
