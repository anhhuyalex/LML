/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.OverlapFourthMoments
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.OverlapSecondMoments
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RandomMeasureNoiseEquations
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ReplicaSymmetricAlgebra
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.AveragedOverlaps
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PivotSignArray
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RestrictedPartition
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LoadCondition
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PatternConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SiteSymmetry

/-!
# The equations for the noise overlaps of the Hopfield model, with error `K / N`

Let the coordinates `k ≠ k₀` of the rows of the pattern matrix be multiplied by `s ∈ [0, 1]`, and
let `b = β s²` be the inverse temperature of these patterns. Let `q`, `ρ` and `r` be the means of
`R_{1,2}`, of `∑_{k ≠ k₀} m_k²` and of `∑_{k ≠ k₀} m_k(σ¹) m_k(σ²)`, let `N` be the number of sites
and `M` the number of patterns. The general theorem for random measures
(`RandomMeasureNoiseEquations.lean`) and the moments of the overlaps give
`ρ = M / N + b (ρ - q r)` and `r = (M / N) q + b (r + q ρ - 2 q r)` up to `K / N`, where `K` does
not depend on `s`. This linear system for `ρ` and `r` is equivalent to the replica-symmetric
equations for these two numbers.

The variances of the two noise overlaps are at most `K / (s⁴ N)`, and the fourth moments of the
`m_k` are at most `K / (s⁴ N²)`. These powers of `s` are cancelled by `b²`.

## Main results

* `SpinGlasses.abs_noise_overlap_sub_le`: the equations for every `β` and `s`, if bounds for the
  second and fourth moments are given.
* `SpinGlasses.exists_const_abs_scaled_noise_equations_le`: the equations for `β > 1` and
  `M ≤ m⁴ N / (L β)`, uniformly in `s ∈ [0, 1]`.
* `SpinGlasses.exists_const_abs_noise_equations_le`: the case `s = 1`, the Hopfield model.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Equations (10.5) and (10.98). The
  book adds one pattern to the system.
-/

public section

open MeasureTheory ProbabilityTheory Function
open Submodule (orthogonalScaling)

namespace SpinGlasses

universe u v w

section General

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
  [Fintype κ]

/-- **The equations for the noise overlaps, general form.** Let the coordinates `k ≠ k₀` of the rows
of the pattern matrix be multiplied by `s`, and let `b = β s²`. Let `D / N` be a bound for the
variance of `R_{1,2}` and for `b²` times the variances of the two noise overlaps, let
`b² 𝔼 ⟨m_k⁴⟩ ≤ D / N²` for `k ≠ k₀`, and let `M ≤ N`. Then, with a constant that depends only on
`b` and `D`, the means `ρ` of `∑_{k ≠ k₀} m_k²`, `r` of `∑_{k ≠ k₀} m_k(σ¹) m_k(σ²)` and `q` of
`R_{1,2}` satisfy `ρ = M / N + b (ρ - q r)` and `r = (M / N) q + b (r + q ρ - 2 q r)` up to
`K / N`. The case `s = 1` is the Hopfield model. -/
theorem abs_noise_overlap_sub_le [DecidableEq κ] (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hζ : IsPivotSignArray k₀ ζ P)
    (β h s : ℝ) (hN : 0 < Fintype.card ι) (hMN : Fintype.card κ ≤ Fintype.card ι)
    {b D q ρ r : ℝ} (hb : b = β * s ^ 2)
    {S : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ}
    (hSeq : S = orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s)
    (hq : ∫ ω, ∫ x, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ)
      ∂(hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]].prod
        hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]]) ∂P = q)
    (hρ : ∫ ω, ∫ σ, ∑ k ∈ Finset.univ.filter (· ≠ k₀),
        hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k ^ 2
      ∂hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]] ∂P = ρ)
    (hr : ∫ ω, ∫ x, ∑ k ∈ Finset.univ.filter (· ≠ k₀),
        hopfieldMagnetization (fun i k => ζ (i, k) ω) x.1 k *
          hopfieldMagnetization (fun i k => ζ (i, k) ω) x.2 k
      ∂(hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]].prod
        hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]]) ∂P = r)
    (hR : ∫ ω, ∫ x, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ) - q) ^ 2
      ∂(hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]].prod
        hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]]) ∂P ≤ D / Fintype.card ι)
    (hF : b ^ 2 * ∫ ω, ∫ σ, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
        hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k ^ 2 - ρ) ^ 2
      ∂hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]] ∂P ≤ D / Fintype.card ι)
    (hT : b ^ 2 * ∫ ω, ∫ x, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
        hopfieldMagnetization (fun i k => ζ (i, k) ω) x.1 k *
          hopfieldMagnetization (fun i k => ζ (i, k) ω) x.2 k - r) ^ 2
      ∂(hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]].prod
        hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]]) ∂P ≤ D / Fintype.card ι)
    (h4 : ∀ k ≠ k₀, b ^ 2 * ∫ ω, ∫ σ, hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k ^ 4
      ∂hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]] ∂P ≤ D / Fintype.card ι ^ 2) :
    |ρ - (Fintype.card κ / Fintype.card ι + b * (ρ - q * r))| ≤
      (7 * 2 ^ 7 * |b| * Real.exp (4 * |b|) * (8 * (D + b ^ 2)) + 1 + D) / Fintype.card ι ∧
    |r - (Fintype.card κ / Fintype.card ι * q + b * (r + q * ρ - 2 * (q * r)))| ≤
      (7 * 3 ^ 7 * |b| * Real.exp (4 * |b|) * (8 * (D + b ^ 2)) +
        2 * (7 * (3 ^ 7 + 4 ^ 7) * b ^ 2 * Real.exp (4 * |b|) + 26) * (8 * D + 9 * b ^ 2) +
          1 + 3 * D) / Fintype.card ι := by
  subst hSeq
  classical
  have hA := aemeasurable_pivot_array k₀ hζ.apply_pivot hζ.aemeasurable
  have hprobQ : IsProbabilityMeasure (P.map fun ω p => ζ p ω) :=
    (Measure.isProbabilityMeasure_map_iff hA).2 inferInstance
  have hprob (a : ι × κ → ℤˣ) : IsProbabilityMeasure
      hopfieldRowGibbs[ι, β, fun _ : ι => h, fun i =>
        orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
        (WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ)] :=
    isProbabilityMeasure_tilted .of_finite
  have hGk (i₀ : ι) (k) (hk : k ≠ k₀) (a) :=
    exists_hopfieldRowGibbs_update_eq_tilted β (fun _ => h) s hk i₀ a
  rw [← hb] at hGk
  have key := abs_randomMeasure_noise_overlap_sub_le (Q := P.map fun ω p => ζ p ω)
    (G := fun a => hopfieldRowGibbs[ι, β, fun _ : ι => h, fun i =>
      orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
      (WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ)]) k₀
    (measurePreserving_rowPerm_map_pivot_array k₀ hζ)
    (fun i₀ k hk F => by
      rw [integral_map hA .of_discrete, integral_map hA .of_discrete]
      exact integral_integral_update_comp_pivot_array hζ F i₀ hk)
    (fun π a => hopfieldRowGibbs_rowPerm β (fun _ => h) (fun i =>
      orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
      (WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ)) π) hGk hN hMN (D := D)
    ((integral_map hA .of_discrete).trans hq) ((integral_map hA .of_discrete).trans hρ)
    ((integral_map hA .of_discrete).trans hr)
  simp only [integral_map hA Measurable.of_discrete.aestronglyMeasurable] at key
  exact key hR hF hT h4

end General

/-- The constants of `abs_noise_overlap_sub_le` increase with `|b|`. The sum of both constants is
therefore at most its value at `β`, for `0 ≤ b ≤ β`. -/
private theorem noise_const_le {b β D : ℝ} (hb : 0 ≤ b) (hbβ : b ≤ β) (hD : 0 ≤ D) :
    7 * 2 ^ 7 * |b| * Real.exp (4 * |b|) * (8 * (D + b ^ 2)) + 1 + D ≤
        7 * 3 ^ 7 * β * Real.exp (4 * β) * (8 * (D + β ^ 2)) +
          2 * (7 * (3 ^ 7 + 4 ^ 7) * β ^ 2 * Real.exp (4 * β) + 26) * (8 * D + 9 * β ^ 2) +
            1 + 3 * D ∧
      7 * 3 ^ 7 * |b| * Real.exp (4 * |b|) * (8 * (D + b ^ 2)) +
          2 * (7 * (3 ^ 7 + 4 ^ 7) * b ^ 2 * Real.exp (4 * |b|) + 26) * (8 * D + 9 * b ^ 2) +
            1 + 3 * D ≤
        7 * 3 ^ 7 * β * Real.exp (4 * β) * (8 * (D + β ^ 2)) +
          2 * (7 * (3 ^ 7 + 4 ^ 7) * β ^ 2 * Real.exp (4 * β) + 26) * (8 * D + 9 * β ^ 2) +
            1 + 3 * D := by
  have hβ : 0 ≤ β := hb.trans hbβ
  rw [abs_of_nonneg hb]
  constructor
  · have h1 : 7 * 2 ^ 7 * b * Real.exp (4 * b) * (8 * (D + b ^ 2)) ≤
        7 * 3 ^ 7 * β * Real.exp (4 * β) * (8 * (D + β ^ 2)) := by
      gcongr
      norm_num
    have h2 : 0 ≤ 2 * (7 * (3 ^ 7 + 4 ^ 7) * β ^ 2 * Real.exp (4 * β) + 26) *
      (8 * D + 9 * β ^ 2) := by positivity
    linarith only [h1, h2, hD]
  · gcongr

/-- **The equations for the noise overlaps, with error `K / N`, uniformly in the scaling.** There is
`L ≥ 1` such that for `β > 1`, `h > 0` and the positive root `m = tanh (β m + h)` there is `K` with
the following property. Let the pattern `k₀` be identically one and the other entries of the `M`
patterns independent uniform signs, let `N ≥ 1` be the number of sites and `M ≤ m⁴ N / (L β)`. Let
`0 ≤ s ≤ 1` and `b = β s²`, and consider the Gibbs measure in which the coordinates `k ≠ k₀` of the
rows of the pattern matrix are multiplied by `s`. With the means `q` of the overlap `R_{1,2}`,
`ρ` of `∑_{k ≠ k₀} m_k²` and `r` of `∑_{k ≠ k₀} m_k(σ¹) m_k(σ²)`,
`(ρ - r) (1 - b (1 - q)) = (M / N) (1 - q)` and `r (1 - b (1 - q))² = (M / N) q` hold up to `K / N`.
The number `K` does not depend on `s`. -/
theorem exists_const_abs_scaled_noise_equations_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∀ {S : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ},
        S = orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s →
          ∀ {b q ρ r : ℝ}, b = β * s ^ 2 →
      ∫ ω, ∫ x, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ)
        ∂(hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]].prod
          hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]]) ∂P = q →
      ∫ ω, ∫ σ, ∑ k ∈ Finset.univ.filter (· ≠ k₀),
          hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k ^ 2
        ∂hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]] ∂P = ρ →
      ∫ ω, ∫ x, ∑ k ∈ Finset.univ.filter (· ≠ k₀),
          hopfieldMagnetization (fun i k => ζ (i, k) ω) x.1 k *
            hopfieldMagnetization (fun i k => ζ (i, k) ω) x.2 k
        ∂(hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]].prod
          hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]]) ∂P = r →
      |(ρ - r) * (1 - b * (1 - q)) - Fintype.card κ / Fintype.card ι * (1 - q)| ≤
        K / Fintype.card ι ∧
      |r * (1 - b * (1 - q)) ^ 2 - Fintype.card κ / Fintype.card ι * q| ≤
        K / Fintype.card ι := by
  obtain ⟨L₁, hL₁, H₁⟩ := exists_const_scaledHopfieldGibbs_overlap_fluctuation_le.{u, v, w}
  obtain ⟨L₂, hL₂, H₂⟩ := exists_const_scaledHopfieldGibbs_magnetization_pow_four_le.{u, v, w}
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K₁, hK₁, H₁⟩ := H₁ hβ hh hm hroot
  obtain ⟨K₂, hK₂, H₂⟩ := H₂ hβ hh hm hroot
  have hβ0 : 0 < β := one_pos.trans hβ
  obtain ⟨D, hD, hD₁, hD₂⟩ : ∃ D : ℝ, 0 ≤ D ∧ β ^ 2 * K₁ ≤ D ∧ β ^ 2 * K₂ ≤ D :=
    ⟨β ^ 2 * K₁ + β ^ 2 * K₂, by positivity, le_add_of_nonneg_right (by positivity),
      le_add_of_nonneg_left (by positivity)⟩
  set E := 7 * 3 ^ 7 * β * Real.exp (4 * β) * (8 * (D + β ^ 2)) +
    2 * (7 * (3 ^ 7 + 4 ^ 7) * β ^ 2 * Real.exp (4 * β) + 26) * (8 * D + 9 * β ^ 2) + 1 + 3 * D
  have hE : 0 < E := by positivity
  refine ⟨2 * ((1 + 4 * β) * E), by positivity, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hζ hN hM s hs0 hs1 S hSeq b q ρ r hb hq hρ hr
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have hM1 := hopfield_load_mono (by linarith) (le_max_left L₁ L₂) hβ0 hNr.le hM
  have hMN : Fintype.card κ ≤ Fintype.card ι := by
    exact_mod_cast le_of_hopfield_load hL₁ hβ.le hm.le (hroot ▸ Real.tanh_lt_one _).le hNr.le hM1
  obtain ⟨-, hF, hT, hR⟩ := H₁ k₀ hζ hN hM1 hs0 hs1 hSeq
  obtain ⟨-, h4⟩ := H₂ k₀ hζ hN
    (hopfield_load_mono (by linarith) (le_max_right L₁ L₂) hβ0 hNr.le hM) hs0 hs1 hSeq
  rw [hq] at hR
  rw [hρ] at hF
  rw [hr] at hT
  have hb0 : 0 ≤ b := hb ▸ by positivity
  have hbβ : b ≤ β := hb ▸ mul_le_of_le_one_right hβ0.le (pow_le_one₀ hs0 hs1)
  have hscale {x c K : ℝ} (hc : 0 ≤ c) (hK : β ^ 2 * K ≤ D) (hx : s ^ 4 * x ≤ K / c) :
      b ^ 2 * x ≤ D / c := by
    calc b ^ 2 * x = β ^ 2 * (s ^ 4 * x) := by rw [hb]; ring
      _ ≤ β ^ 2 * (K / c) := by gcongr
      _ = β ^ 2 * K / c := (mul_div_assoc _ _ _).symm
      _ ≤ D / c := by gcongr
  obtain ⟨e1, e2⟩ := abs_noise_overlap_sub_le k₀ hζ β h s hN hMN hb hSeq hq hρ hr
    (hR.trans (by gcongr; exact (le_mul_of_one_le_left hK₁.le (one_le_pow₀ hβ.le)).trans hD₁))
    (hscale hNr.le hD₁ hF) (hscale hNr.le hD₁ hT)
    fun k hk => hscale (by positivity) hD₂ (h4 k hk)
  have hprob (x : ι → EuclideanSpace ℝ κ) : IsProbabilityMeasure
      hopfieldRowGibbs[ι, β, fun _ => h, x] := isProbabilityMeasure_tilted .of_finite
  have hq1 : |q| ≤ 1 := hq ▸ abs_integral_integral_overlap_le_one P
    fun ω => hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]]
  obtain ⟨c1, c2⟩ := noise_const_le hb0 hbβ hD
  obtain ⟨f1, f2⟩ := abs_replicaSymmetric_sub_le (ε := E / Fintype.card ι) (β := b)
    (α := (Fintype.card κ : ℝ) / Fintype.card ι) (ρ := ρ) (r := r) hb0 hq1
    (by convert e1.trans (div_le_div_of_nonneg_right c1 hNr.le) using 2; ring)
    (by convert e2.trans (div_le_div_of_nonneg_right c2 hNr.le) using 2; ring)
  have hE0 : 0 < E / (Fintype.card ι : ℝ) := by positivity
  have h1 := mul_le_mul_of_nonneg_right hbβ hE0.le
  have h2 := mul_pos hβ0 hE0
  rw [mul_div_assoc, mul_div_assoc]
  exact ⟨f1.trans (by linarith only [h2]), f2.trans (by linarith only [h1, h2, hE0])⟩

/-- **The equations for the noise overlaps, with error `K / N`.** There is `L ≥ 1` such that for
`β > 1`, `h > 0` and the positive root `m = tanh (β m + h)` there is `K` with the following
property. Let the pattern `k₀` be identically one and the other entries of the `M` patterns
independent uniform signs, let `N ≥ 1` be the number of sites and `M ≤ m⁴ N / (L β)`. With the means
`q` of the overlap `R_{1,2}`, `ρ` of `∑_{k ≠ k₀} m_k²` and `r` of `∑_{k ≠ k₀} m_k(σ¹) m_k(σ²)`,
`(ρ - r) (1 - β (1 - q)) = (M / N) (1 - q)` and `r (1 - β (1 - q))² = (M / N) q` hold up to `K / N`.
This is `exists_const_abs_scaled_noise_equations_le` for `s = 1`. -/
theorem exists_const_abs_noise_equations_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      |(hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀] -
            hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]) *
          (1 - β * (1 - hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)])) -
          Fintype.card κ / Fintype.card ι *
            (1 - hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)])| ≤
        K / Fintype.card ι ∧
      |hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀] *
          (1 - β * (1 - hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)])) ^ 2 -
          Fintype.card κ / Fintype.card ι *
            hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)]| ≤
        K / Fintype.card ι := by
  obtain ⟨L, hL, H⟩ := exists_const_abs_scaled_noise_equations_le.{u, v, w}
  refine ⟨L, hL, fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K, hK, H⟩ := H hβ hh hm hroot
  refine ⟨K, hK, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hζ hN hM
  have h1 := H k₀ hζ hN hM zero_le_one le_rfl rfl (b := β) (by ring) rfl rfl rfl
  simp only [Submodule.orthogonalScaling_one, ContinuousLinearMap.id_apply] at h1
  simpa only [tilted_neg_hopfieldHamiltonian_eq_rowGibbs _ _ _ hN] using h1

end SpinGlasses
