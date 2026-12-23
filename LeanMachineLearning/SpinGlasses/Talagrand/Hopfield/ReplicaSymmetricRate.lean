/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CavityMeanSpinRate
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizedMeans

/-!
# The equations for the mean magnetization and the mean spin overlap, with error `K / N`

Let `μ`, `q` and `r` be the means of `m_{k₀}`, of `R_{1,2}` and of `∑_{k ≠ k₀} m_k(σ¹) m_k(σ²)` for
the Hopfield model with load `M ≤ m⁴ N / (L β)`. Then `μ = 𝔼 tanh (β (μ + √r g) + h)` and
`q = 𝔼 tanh (β (μ + √r g) + h)²` up to `K / N`, where `g` is a standard Gaussian variable.

## Main results

* `SpinGlasses.hopfieldMeanNoiseOverlap_nonneg`: `r` is nonnegative.
* `SpinGlasses.exists_const_abs_mean_sub_integral_tanh_le`: the two equations.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Equations (10.3) and (10.4).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SpinGlasses

universe u v w

/-- The mean overlap off the pattern `k₀` of two replicas is nonnegative. -/
theorem hopfieldMeanNoiseOverlap_nonneg {Ω ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace Ω] (P : Measure Ω) (β : ℝ) (h : ι → ℝ) (ζ : ι × κ → Ω → ℤˣ) (k₀ : κ) :
    0 ≤ hopfieldMeanNoiseOverlap[P, β, h, ζ; k₀] := by
  refine integral_nonneg fun ω => ?_
  have hprob : IsProbabilityMeasure hopfieldGibbs[β, h, fun i k => ζ (i, k) ω] :=
    isProbabilityMeasure_tilted .of_finite
  refine le_of_le_of_eq (Finset.sum_nonneg fun k _ => sq_nonneg _)
    (integral_prod_sum_mul_eq_sum_sq_integral_of_integrable
      hopfieldGibbs[β, h, fun i k => ζ (i, k) ω] (Finset.univ.filter (· ≠ k₀))
      (fun k σ => hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k) fun k _ => .of_finite).symm

/-- **The equations for the mean magnetization and for the mean spin overlap, with error `K / N`.**
There is `L ≥ 1` such that for `β > 1`, `h > 0` and the positive root `m = tanh (β m + h)` there is
`K` with the following property. Let the pattern `k₀` be identically one and the other entries of
the `M` patterns independent uniform signs, let `N ≥ 1` be the number of sites and
`M ≤ m⁴ N / (L β)`. Then the means `μ` of `m_{k₀}`, `q` of `R_{1,2}` and `r` of the overlap of the
other magnetizations satisfy `μ = 𝔼 tanh (β μ + h + β √r g)` and `q = 𝔼 tanh (β μ + h + β √r g)²` up
to `K / N`. -/
theorem exists_const_abs_mean_sub_integral_tanh_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      |hopfieldMeanMagnetization[P, β, fun _ => h, ζ; k₀] -
          ∫ g, Real.tanh (β * hopfieldMeanMagnetization[P, β, fun _ => h, ζ; k₀] + h +
            √(β ^ 2 * hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]) * g) ∂gaussianReal 0 1| ≤
        K / Fintype.card ι ∧
      |hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)] -
          ∫ g, Real.tanh (β * hopfieldMeanMagnetization[P, β, fun _ => h, ζ; k₀] + h +
            √(β ^ 2 * hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]) * g) ^ 2
            ∂gaussianReal 0 1| ≤ K / Fintype.card ι := by
  classical
  obtain ⟨L₀, hL₀, H₀⟩ := exists_const_abs_overlap_means_sub_localizedGibbs_le.{u, v, w}
  obtain ⟨L₁, hL₁, H₁⟩ := exists_const_abs_integral_localizedGibbs_tanh_pow_sub_le_div.{u, v}
  refine ⟨L₀ * L₁ ^ 2, one_le_mul_of_one_le_of_one_le hL₀ (one_le_pow₀ hL₁), fun {β h m} hβ hh hm
      hroot => ?_⟩
  obtain ⟨K₀, hK₀, H₀⟩ := H₀ hL₁ hβ.le hh hm hroot
  obtain ⟨K₁, hK₁, H₁⟩ := H₁ L₁ le_rfl β hβ h m hh.le hm hroot K₀ hK₀.le
  refine ⟨K₀ + K₁, by positivity, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hpiv hind hlaw hN hM
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  obtain ⟨hl1, hl2⟩ := hopfield_load_of_sq hL₀ le_rfl hL₁ le_rfl (one_pos.trans hβ) hNr.le hM
  have hl4 := le_of_hopfield_load hL₁ hβ.le hm.le hm1.le hNr.le hl1
  obtain ⟨a1, a2, a3, a4, a5⟩ := H₀ k₀ hpiv hind hlaw hN hl2 (by exact_mod_cast hl4)
  have H₁ := H₁ ι κ k₀ hN hl1 _ _ (hopfieldMeanNoiseOverlap_nonneg P β (fun _ => h) ζ k₀) a1 a2 a3
  have havg {x : ι → ℝ} {y t : ℝ} (hy : |y - (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i| ≤
      K₀ / Fintype.card ι) (hx : ∀ i, |x i - t| ≤ K₁ / Fintype.card ι) :
      |y - t| ≤ (K₀ + K₁) / Fintype.card ι := by
    have h1 : (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i - t = (Fintype.card ι : ℝ)⁻¹ * ∑ i, (x i - t) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    have h2 : |(Fintype.card ι : ℝ)⁻¹ * ∑ i, x i - t| ≤ K₁ / Fintype.card ι := by
      rw [h1, abs_mul, abs_of_pos (inv_pos.2 hNr), inv_mul_le_iff₀ hNr]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hx i).trans_eq ?_)
      simp
    rw [add_div]
    exact (abs_sub_le _ _ _).trans (add_le_add hy h2)
  refine ⟨havg a4 fun i => ?_, havg a5 fun i => H₁ i 2 (.inr rfl)⟩
  simpa only [pow_one] using H₁ i 1 (.inl rfl)

end SpinGlasses
