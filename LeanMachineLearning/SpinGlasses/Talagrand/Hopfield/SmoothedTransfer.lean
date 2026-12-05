/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.ConditionalTransfer
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SmoothedLocalization

/-!
# Transfer from `G*` to `Ḡ` (Talagrand (4.146))

Talagrand, *Spin Glasses*, Section 4.5, (4.146). The smoothed Gibbs measure `Ḡ` is
`volume.tilted ψ` (`hopfield_gibbs_map_conv_gaussian_eq_withDensity`), so its conditioning on the
ball `B` of (4.125) is the restricted law `G* = (volume.restrict B).tilted ψ` used in
Corollary 4.5.3 and Propositions 4.5.4–4.5.6 (`MeasureTheory.Measure.cond_tilted`). For `f ≥ 0`,
`E ⟨f⟩⁻ ≤ E ⟨f⟩* + √(E Ḡ(Bᶜ)) √(E ⟨f²⟩⁻)`, and (4.125) bounds `E Ḡ(Bᶜ)` by `K e^{-N/K}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set
open scoped RealInnerProductSpace

namespace SpinGlasses

universe u v w

/-- **The smoothed Gibbs measure conditioned on a set.** For `β > 0` and `N > 0`,
`Ḡ[|B] = (volume.restrict B).tilted ψ` with `ψ z = ∑ i, log cosh (β ⟪η i, z⟫ + h i) - β N / 2 ‖z‖²`:
the restricted law `G*` of Section 4.5. -/
theorem hopfieldSmoothedGibbs_cond_eq_tilted {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (η : ι → E) {β : ℝ} (hβ : 0 < β) (hN : 0 < Fintype.card ι) (h : ι → ℝ) {B : Set E}
    (hB : MeasurableSet B) :
    (hopfieldSmoothedGibbs β h η)[|B] = (volume.restrict B).tilted fun z =>
      ∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) - β * Fintype.card ι / 2 * ‖z‖ ^ 2 := by
  classical
  have hψ : (fun z => ∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) -
      β * Fintype.card ι / 2 * ‖z‖ ^ 2) = fun z => ∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) -
      β * Fintype.card ι * ‖z‖ ^ 2 / 2 := funext fun z => by ring
  rw [hopfield_gibbs_map_conv_gaussian_eq_withDensity η hβ hN h, hψ]
  exact Measure.cond_tilted (integrable_exp_and_sum_exp_eq_integral η hβ hN h).1 hB

/-- **Talagrand (4.146).** With `L₀` from (4.125), for every `L ≥ 1`, `β ≥ 1`, `h > 0` and the
positive root `m = tanh (β m + h)` there is `K > 0` with the following property. For the pivot
pattern array, `N ≥ 1` and the load `M ≤ N m⁴ / (L₀ L² β)`, let `B` be the ball of radius
`m / (L √β)` about `m e_{k₀}`, `Ḡ` the smoothed Gibbs measure and `G* = Ḡ[|B]` (the restricted
law of Section 4.5). For every `f ≥ 0` in `L²(Ḡ)`,
`E ⟨f⟩⁻ ≤ E ⟨f⟩* + K e^{-N/K} (E ⟨f²⟩⁻)^{1/2}`. -/
theorem exists_const_integral_smoothedGibbs_le_integral_restricted_add :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {β h m : ℝ}, 1 ≤ β → 0 < h → 0 < m →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 1 ≤ K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} {_ : MeasurableSpace Ω}
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ p, Measurable (ζ p)) → (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * m ^ 4 / (L₀ * L ^ 2 * β) →
      ∀ f : EuclideanSpace ℝ κ → ℝ, (∀ z, 0 ≤ f z) →
      let η : Ω → ι → EuclideanSpace ℝ κ := fun ω i => WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ)
      let B : Set (EuclideanSpace ℝ κ) :=
        closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) (m / (L * Real.sqrt β))
      (∀ ω, MemLp f 2 (hopfieldSmoothedGibbs β (fun _ => h) (η ω))) →
      ∫ ω, ∫ z, f z ∂hopfieldSmoothedGibbs β (fun _ => h) (η ω) ∂P ≤
        ∫ ω, ∫ z, f z ∂(volume.restrict B).tilted (fun z =>
          ∑ i, Real.log (Real.cosh (β * ⟪η ω i, z⟫ + h)) - β * Fintype.card ι / 2 * ‖z‖ ^ 2) ∂P +
        K * Real.exp (-(Fintype.card ι / K)) *
          √(∫ ω, ∫ z, f z ^ 2 ∂hopfieldSmoothedGibbs β (fun _ => h) (η ω) ∂P) := by
  obtain ⟨L₀, hL₀, hloc⟩ :=
    exists_const_integral_measureReal_smoothedGibbs_notNear_div_sqrt_le.{u, v, w}
  refine ⟨L₀, hL₀, fun {L} hL {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K₀, hK₀, hK⟩ := hloc hL hβ hh hm hroot
  refine ⟨2 * K₀ + 1, by linarith, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hmeas hpiv hind hlaw hN hload f hf0 η B hf2
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hNpos : 0 < N := Nat.cast_pos.2 hN
  set c : EuclideanSpace ℝ κ := m • EuclideanSpace.single k₀ (1 : ℝ)
  set r : ℝ := m / (L * Real.sqrt β)
  have hBm : MeasurableSet B := isClosed_closedBall.measurableSet
  -- every disorder function is a function of the finite sign array
  let A : Ω → (ι × κ → ℤˣ) := fun ω p => ζ p ω
  have hA : Measurable A := Measurable.of_eval hmeas
  have hfin : ∀ Φ : (ι × κ → ℤˣ) → ℝ, Integrable (fun ω => Φ (A ω)) P := fun Φ =>
    (Integrable.of_finite (μ := P.map A)).comp_measurable hA
  let rows : (ι × κ → ℤˣ) → ι → EuclideanSpace ℝ κ := fun a i =>
    WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ)
  have key := integral_integral_le_integral_integral_cond_add_sqrt_mul_sqrt
    (P := P) (fun ω => hopfieldSmoothedGibbs β (fun _ => h) (η ω)) hBm hf0 hf2
    (hfin fun a => ∫ z, f z ∂(hopfieldSmoothedGibbs β (fun _ => h) (rows a))[|B])
    (hfin fun a => (hopfieldSmoothedGibbs β (fun _ => h) (rows a)).real Bᶜ)
    (hfin fun a => ∫ z, f z ^ 2 ∂hopfieldSmoothedGibbs β (fun _ => h) (rows a))
  simp only [hopfieldSmoothedGibbs_cond_eq_tilted _ hβ0 hN _ hBm] at key
  refine key.trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) _)
  -- the mass outside `B`, by (4.125)
  have hout : ∫ ω, (hopfieldSmoothedGibbs β (fun _ => h) (η ω)).real Bᶜ ∂P ≤
      K₀ * Real.exp (-(N / K₀)) := by
    refine (integral_mono (hfin fun a => (hopfieldSmoothedGibbs β (fun _ => h) (rows a)).real Bᶜ)
      (hfin fun a => (hopfieldSmoothedGibbs β (fun _ => h) (rows a)).real
        {z | r ≤ dist z c}) fun ω => measureReal_mono (fun z hz => ?_)).trans
      (hK k₀ hmeas hpiv hind hlaw hN hload)
    simp only [B, mem_compl_iff, mem_closedBall, not_le] at hz
    exact hz.le
  calc √(∫ ω, (hopfieldSmoothedGibbs β (fun _ => h) (η ω)).real Bᶜ ∂P)
      ≤ √(K₀ * Real.exp (-(N / K₀))) := Real.sqrt_le_sqrt hout
    _ = √K₀ * Real.exp (-(N / (2 * K₀))) := by
        rw [Real.sqrt_mul hK₀.le, ← Real.exp_half]
        congr 2
        ring
    _ ≤ (2 * K₀ + 1) * Real.exp (-(N / (2 * K₀ + 1))) := by
        gcongr
        · nlinarith [Real.sq_sqrt hK₀.le, Real.sqrt_nonneg K₀]
        · linarith

end SpinGlasses
