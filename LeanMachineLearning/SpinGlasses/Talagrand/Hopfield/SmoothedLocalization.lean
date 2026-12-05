/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ExternalFieldSelection

/-!
# The smoothed Gibbs measure near the selected state (Talagrand (4.125))

Talagrand, *Spin Glasses*, start of Section 4.5. With a positive external field, Theorem 4.4.4 puts
the magnetization law `G'` in the ball of radius `ρ₀` around `m e₁`, and (4.55) puts the Gaussian
`γ` of variance `1 / (β N)` in the ball of radius `ρ₀` around `0`. So `Ḡ = G' ∗ γ` lies in the ball
of radius `2 ρ₀` around `m e₁`, outside an exponentially small expected mass.

* `SpinGlasses.exists_const_integral_measureReal_smoothedGibbs_notNear_le`: the step before (4.125),
  for any radius `2 ρ₀` with `0 < ρ₀ ≤ m` and load `M ≤ N ρ₀² m² / L`.
* `SpinGlasses.exists_const_integral_measureReal_smoothedGibbs_notNear_div_sqrt_le`: (4.125), the
  radius `m / (L √β)` for any given `L ≥ 1`, under the load `M ≤ N m⁴ / (L₀ L² β)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace

namespace SpinGlasses

universe u v w

/-- **The smoothed Gibbs measure near `m e_{k₀}` (Talagrand, the step before (4.125)).** There is a
universal `L ≥ 1` such that for `0 < ρ₀ ≤ m`, `β ≥ 1`,
`h > 0` and the positive root `m = tanh (β m + h)` there is `K > 0` with the following property.
With the first pattern identically one, the other entries independent uniform signs, `N ≥ 1` and
the load `M ≤ N ρ₀² m² / L`, the smoothed Gibbs measure `Ḡ = G' ∗ γ` gives expected mass at most
`K exp (-N / K)` to the set at distance at least `2 ρ₀` from `m e_{k₀}`. -/
theorem exists_const_integral_measureReal_smoothedGibbs_notNear_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {m ρ₀ : ℝ}, 0 < m → 0 < ρ₀ → ρ₀ ≤ m → ∀ {β h : ℝ}, 1 ≤ β → 0 < h →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} {_ : MeasurableSpace Ω}
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ p, Measurable (ζ p)) → (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * ρ₀ ^ 2 * m ^ 2 / L →
      ∫ ω, (hopfieldSmoothedGibbs β (fun _ => h)
          (fun i => (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))).real
          {z | 2 * ρ₀ ≤ dist z (m • EuclideanSpace.single k₀ (1 : ℝ))} ∂P ≤
        K * Real.exp (-(Fintype.card ι / K)) := by
  obtain ⟨L₀, hL₀1, hL₀⟩ :=
    exists_const_integral_measureReal_magnetizationGibbs_notNear_le.{u, v, w}
  refine ⟨max L₀ 4, le_trans hL₀1 (le_max_left _ _), fun {m ρ₀} hm hρ₀ hρm {β h} hβ hh hroot => ?_⟩
  obtain ⟨K₁, hK₁0, hK₁⟩ := hL₀ hm hρ₀ hρm hβ hh hroot
  obtain ⟨K, hK0, hK⟩ := Real.exists_mul_exp_neg_div_ge_add (C₁ := K₁) (C₂ := 1)
    (θ₁ := 1 / K₁) (θ₂ := ρ₀ ^ 2 / 8) hK₁0.le zero_le_one (by positivity) (by positivity)
  refine ⟨K, hK0, ?_⟩
  intro Ω ι κ mΩ P _ _ _ _ k₀ ζ hζ hpiv hind hlaw hN hload
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set M : ℝ := (Fintype.card κ : ℝ) with hMdef
  have hNr : 0 < N := Nat.cast_pos.2 hN
  have hm1 : m ≤ 1 := (hroot ▸ Real.tanh_lt_one _).le
  have hL₀ : L₀ ≤ max L₀ 4 := le_max_left _ _
  have hL4 : (4 : ℝ) ≤ max L₀ 4 := le_max_right _ _
  have hLpos : 0 < max L₀ 4 := by linarith
  have hload₀ : M ≤ N * ρ₀ ^ 2 * m ^ 2 / L₀ :=
    hload.trans (div_le_div_of_nonneg_left (by positivity) (by linarith) hL₀)
  have hA : 0 ≤ N * ρ₀ ^ 2 := by positivity
  have hMρ : M ≤ β * N * ρ₀ ^ 2 / 4 := by
    refine hload.trans ?_
    rw [div_le_div_iff₀ hLpos (by norm_num)]
    have hm2 : m ^ 2 ≤ 1 := pow_le_one₀ hm.le hm1
    calc N * ρ₀ ^ 2 * m ^ 2 * 4 ≤ N * ρ₀ ^ 2 * 1 * 4 := by gcongr
      _ ≤ β * N * ρ₀ ^ 2 * max L₀ 4 := by
        nlinarith [mul_le_mul hβ hL4 (by norm_num) (by linarith)]
  -- the Gaussian tail (4.55), and `Ḡ = G' ∗ γ` concentrates on the sum of the two balls
  set c : EuclideanSpace ℝ κ := m • EuclideanSpace.single k₀ (1 : ℝ) with hc
  set γ : Measure (EuclideanSpace ℝ κ) :=
    (stdGaussian (EuclideanSpace ℝ κ)).map fun g => (Real.sqrt (β * N))⁻¹ • g with hγ
  have hγtail : γ.real {y | ρ₀ ≤ ‖y‖} ≤ Real.exp (-(N * (ρ₀ ^ 2 / 8))) := by
    refine (measureReal_scaled_stdGaussian_norm_ge_le_exp (by positivity) hρ₀.le
      (by rwa [finrank_euclideanSpace])).trans (Real.exp_le_exp.2 ?_)
    nlinarith [mul_le_mul_of_nonneg_right hβ hA]
  have hpt : ∀ ω, (hopfieldSmoothedGibbs β (fun _ => h)
      (fun i => (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))).real
        {z | 2 * ρ₀ ≤ dist z c} ≤
      (hopfieldMagnetizationGibbs β (fun _ => h)
        (fun i => (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))).real
          {z | ρ₀ ≤ dist z c} + γ.real {y | ρ₀ ≤ ‖y‖} := fun ω => by
    rw [hopfieldSmoothedGibbs_def, two_mul]
    exact Measure.measureReal_conv_dist_ge_le _ γ c ρ₀ ρ₀
  -- integrate over the disorder
  have hint : ∀ (S : Set (EuclideanSpace ℝ κ)), Integrable (fun ω =>
      (hopfieldMagnetizationGibbs β (fun _ => h) (fun i =>
        (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))).real S) P :=
    fun S => integrable_comp_of_finite_discrete (P := P) (ζ := fun ω (p : ι × κ) => ζ p ω)
      (measurable_pi_iff.2 hζ) (fun a : ι × κ → ℤˣ => (hopfieldMagnetizationGibbs β (fun _ => h)
        (fun i => (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ) : EuclideanSpace ℝ κ))).real S)
  have hfar := hK₁ k₀ hζ hpiv hind hlaw hN hload₀
  calc _ ≤ ∫ ω, ((hopfieldMagnetizationGibbs β (fun _ => h)
        (fun i => (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))).real
          {z | ρ₀ ≤ dist z c} + γ.real {y | ρ₀ ≤ ‖y‖}) ∂P :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => measureReal_nonneg)
          ((hint _).add (integrable_const _)) (Filter.Eventually.of_forall hpt)
    _ = (∫ ω, (hopfieldMagnetizationGibbs β (fun _ => h)
        (fun i => (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))).real
          {z | ρ₀ ≤ dist z c} ∂P) + γ.real {y | ρ₀ ≤ ‖y‖} := by
        rw [integral_add (hint _) (integrable_const _), integral_const]; simp
    _ ≤ K₁ * Real.exp (-(N * (1 / K₁))) + 1 * Real.exp (-(N * (ρ₀ ^ 2 / 8))) := by
        have e : N * (1 / K₁) = N / K₁ := by ring
        rw [e, one_mul]; exact add_le_add hfar hγtail
    _ ≤ _ := hK N hNr.le

/-- **Talagrand (4.125).** There is a universal `L₀ ≥ 1` such that for every `L ≥ 1`, `β ≥ 1`,
`h > 0` and the positive root `m = tanh (β m + h)` there is `K > 0` with the following property.
With the first pattern identically one, the other entries independent uniform signs, `N ≥ 1` and
the load `M ≤ N m⁴ / (L₀ L² β)`, the smoothed Gibbs measure `Ḡ` gives expected mass at most
`K exp (-N / K)` to the set at distance at least `m / (L √β)` from `m e_{k₀}`. The radius
denominator `L` is chosen first, as Section 4.5 needs it small enough for the curvature theorem. -/
theorem exists_const_integral_measureReal_smoothedGibbs_notNear_div_sqrt_le :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {β h m : ℝ}, 1 ≤ β → 0 < h → 0 < m →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} {_ : MeasurableSpace Ω}
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ p, Measurable (ζ p)) → (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * m ^ 4 / (L₀ * L ^ 2 * β) →
      ∫ ω, (hopfieldSmoothedGibbs β (fun _ => h)
          (fun i => (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))).real
          {z | m / (L * Real.sqrt β) ≤ dist z (m • EuclideanSpace.single k₀ (1 : ℝ))} ∂P ≤
        K * Real.exp (-(Fintype.card ι / K)) := by
  obtain ⟨L₁, hL₁1, hL₁⟩ := exists_const_integral_measureReal_smoothedGibbs_notNear_le.{u, v, w}
  refine ⟨4 * L₁, by linarith, fun {L} hL {β h m} hβ hh hm hroot => ?_⟩
  have hsβ : 1 ≤ Real.sqrt β := Real.one_le_sqrt.2 hβ
  have hLs : 0 < L * Real.sqrt β := by positivity
  set ρ₀ : ℝ := m / (2 * (L * Real.sqrt β)) with hρ₀
  have hρ₀0 : 0 < ρ₀ := by positivity
  have hρm : ρ₀ ≤ m := by
    rw [hρ₀, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul hL hsβ zero_le_one (by linarith)]
  obtain ⟨K, hK0, hK⟩ := hL₁ hm hρ₀0 hρm hβ hh hroot
  refine ⟨K, hK0, ?_⟩
  intro Ω ι κ mΩ P _ _ _ _ k₀ ζ hζ hpiv hind hlaw hN hload
  have h2ρ : 2 * ρ₀ = m / (L * Real.sqrt β) := by rw [hρ₀]; field_simp
  rw [← h2ρ]
  refine hK k₀ hζ hpiv hind hlaw hN (hload.trans (le_of_eq ?_))
  have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt (by linarith)
  rw [hρ₀, div_pow, mul_pow, mul_pow, hsq]
  field_simp
  ring

end SpinGlasses
