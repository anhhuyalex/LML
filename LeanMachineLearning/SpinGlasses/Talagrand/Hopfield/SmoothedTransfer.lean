/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProdBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedProd
public import LeanMachineLearning.ForMathlib.Probability.Moments.ConditionalTransfer
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.AveragedOverlaps
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizedGibbs
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SmoothedLocalization

/-!
# Transfer from `G*` to `Ḡ` (Talagrand (4.146))

Talagrand, *Spin Glasses*, Section 4.5, (4.146). The smoothed Gibbs measure `Ḡ` is
`volume.tilted ψ` (`hopfield_gibbs_map_conv_gaussian_eq_withDensity`), so its conditioning on the
ball `B` of (4.125) is the restricted law `G* = (volume.restrict B).tilted ψ` used in
Corollary 4.5.3 and Propositions 4.5.4–4.5.6 (`MeasureTheory.Measure.cond_tilted`). For `f ≥ 0`,
`E ⟨f⟩⁻ ≤ E ⟨f⟩* + √(E Ḡ(Bᶜ)) √(E ⟨f²⟩⁻)`, and (4.125) bounds `E Ḡ(Bᶜ)` by `K e^{-N/K}`.

* `exists_const_integral_smoothedGibbs_le_integral_restricted_add`: one replica.
* `exists_const_integral_smoothedGibbs_prod_le_integral_restricted_prod_add`: two replicas, where
  `(Ḡ ⊗ Ḡ)[|B × B] = G* ⊗ G*` and `(Ḡ ⊗ Ḡ)((B × B)ᶜ) ≤ 2 Ḡ(Bᶜ)`.

Both are stated for the patterns in which every column except `k₀` is multiplied by `s ∈ [0, 1]`,
with constants that do not depend on `s`; the book is the case `s = 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set
open scoped RealInnerProductSpace

namespace SpinGlasses

universe u v w

/-- The smoothed Gibbs measure `Ḡ` for the constant field `h` and the rows `S (η i)`, where `S`
fixes `e_{k₀}` and multiplies the other coordinates by `s`. -/
scoped notation "scaledSmoothedGibbs[" β ", " h ", " k₀ ", " s "; " ζ ", " ω "]" =>
  hopfieldSmoothedGibbs β (fun _ => h) scaledPatternRows[k₀, s; ζ, ω]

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
`E ⟨f⟩⁻ ≤ E ⟨f⟩* + K e^{-N/K} (E ⟨f²⟩⁻)^{1/2}`. The rows are `S (η i)`, where `S` fixes `e_{k₀}` and
multiplies the other coordinates by `s ∈ [0, 1]`; `K` does not depend on `s`. The book has
`s = 1`. -/
theorem exists_const_integral_smoothedGibbs_le_integral_restricted_add :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {β h m : ℝ}, 1 ≤ β → 0 < h → 0 < m →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 1 ≤ K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * m ^ 4 / (L₀ * L ^ 2 * β) →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∀ f : (ι → EuclideanSpace ℝ κ) → EuclideanSpace ℝ κ → ℝ, (∀ x z, 0 ≤ f x z) →
      (∀ ω, MemLp (f scaledPatternRows[k₀, s; ζ, ω]) 2 scaledSmoothedGibbs[β, h, k₀, s; ζ, ω]) →
      ∫ ω, ∫ z, f scaledPatternRows[k₀, s; ζ, ω] z ∂scaledSmoothedGibbs[β, h, k₀, s; ζ, ω] ∂P ≤
        ∫ ω, ∫ z, f scaledPatternRows[k₀, s; ζ, ω] z
          ∂localizedGibbs hopfieldBall[L, β, m; k₀] β (β * Fintype.card ι) h Finset.univ
            scaledPatternRows[k₀, s; ζ, ω] ∂P +
        K * Real.exp (-(Fintype.card ι / K)) * √(∫ ω, ∫ z, f scaledPatternRows[k₀, s; ζ, ω] z ^ 2
          ∂scaledSmoothedGibbs[β, h, k₀, s; ζ, ω] ∂P) := by
  obtain ⟨L₀, hL₀, hloc⟩ :=
    exists_const_integral_measureReal_smoothedGibbs_notNear_div_sqrt_le.{u, v, w}
  refine ⟨L₀, hL₀, fun {L} hL {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K, hK, hloc⟩ := hloc hL hβ hh hm hroot
  refine ⟨2 * K + 1, by linarith, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hpiv hind hlaw hN hload s hs0 hs1 f hf0 hf
  have hloc₁ := hloc k₀ hpiv hind hlaw hN hload hs0 hs1
  -- every disorder function is a function of the finite sign array
  have hfin : ∀ Φ : (ι × κ → ℤˣ) → ℝ, Integrable (fun ω => Φ fun p => ζ p ω) P :=
    integrable_comp_pivot_array k₀ hpiv fun q => (hlaw q).aemeasurable
  let x : (ι × κ → ℤˣ) → ι → EuclideanSpace ℝ κ := fun a i =>
    axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ))
  let ν : (ι × κ → ℤˣ) → Measure (EuclideanSpace ℝ κ) := fun a =>
    hopfieldSmoothedGibbs β (fun _ => h) (x a)
  have hB : MeasurableSet hopfieldBall[L, β, m; k₀] := measurableSet_closedBall
  have key := integral_integral_le_integral_integral_cond_add_exp_mul_sqrt (P := P)
    (fun ω => ν fun p => ζ p ω) hB (fun ω => hf0 scaledPatternRows[k₀, s; ζ, ω]) hf
    (hfin fun a => ∫ z, f (x a) z ∂(ν a)[|_])
    (hfin fun a => (ν a).real _)
    (hfin fun a => ∫ z, f (x a) z ^ 2 ∂ν a)
    hK (Nat.cast_nonneg (Fintype.card ι)) ?_
  · simpa only [ν, x, localizedGibbs_def,
      hopfieldSmoothedGibbs_cond_eq_tilted _ (one_pos.trans_le hβ) hN _ hB] using key
  · refine (integral_mono (hfin fun a => (ν a).real _) (hfin fun a => (ν a).real _) fun ω =>
      measureReal_mono fun z hz => ?_).trans hloc₁
    exact (not_le.1 fun h => hz (mem_closedBall.2 h)).le

/-- **Talagrand (4.146) for two replicas.** With `L₀` from (4.125), for every `L ≥ 1`, `β ≥ 1`,
`h > 0` and the positive root `m = tanh (β m + h)` there is `K ≥ 1` with the following property.
For the pivot pattern array, `N ≥ 1` and the load `M ≤ N m⁴ / (L₀ L² β)`, let `B` be the ball of
radius `m / (L √β)` about `m e_{k₀}`, `Ḡ` the smoothed Gibbs measure and `G* = Ḡ[|B]`. For every
`f ≥ 0` on pairs of configurations with `f ∈ L²(Ḡ ⊗ Ḡ)`,
`E ⟨f⟩⁻ ≤ E ⟨f⟩* + K e^{-N/K} (E ⟨f²⟩⁻)^{1/2}`, the averages being over `Ḡ ⊗ Ḡ` and `G* ⊗ G*`.
The rows are as in `exists_const_integral_smoothedGibbs_le_integral_restricted_add`. -/
theorem exists_const_integral_smoothedGibbs_prod_le_integral_restricted_prod_add :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {β h m : ℝ}, 1 ≤ β → 0 < h → 0 < m →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 1 ≤ K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * m ^ 4 / (L₀ * L ^ 2 * β) →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∀ f : (ι → EuclideanSpace ℝ κ) → EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ,
      (∀ x z, 0 ≤ f x z) →
      (∀ ω, MemLp (f scaledPatternRows[k₀, s; ζ, ω]) 2
        (scaledSmoothedGibbs[β, h, k₀, s; ζ, ω].prod scaledSmoothedGibbs[β, h, k₀, s; ζ, ω])) →
      ∫ ω, ∫ z, f scaledPatternRows[k₀, s; ζ, ω] z
          ∂(scaledSmoothedGibbs[β, h, k₀, s; ζ, ω].prod scaledSmoothedGibbs[β, h, k₀, s; ζ, ω]) ∂P ≤
        ∫ ω, ∫ z, f scaledPatternRows[k₀, s; ζ, ω] z
          ∂((localizedGibbs hopfieldBall[L, β, m; k₀] β (β * Fintype.card ι) h Finset.univ
            scaledPatternRows[k₀, s; ζ, ω]).prod
              (localizedGibbs hopfieldBall[L, β, m; k₀] β (β * Fintype.card ι) h Finset.univ
                scaledPatternRows[k₀, s; ζ, ω])) ∂P +
        K * Real.exp (-(Fintype.card ι / K)) * √(∫ ω, ∫ z, f scaledPatternRows[k₀, s; ζ, ω] z ^ 2
          ∂(scaledSmoothedGibbs[β, h, k₀, s; ζ, ω].prod
            scaledSmoothedGibbs[β, h, k₀, s; ζ, ω]) ∂P) := by
  obtain ⟨L₀, hL₀, hloc⟩ :=
    exists_const_integral_measureReal_smoothedGibbs_notNear_div_sqrt_le.{u, v, w}
  refine ⟨L₀, hL₀, fun {L} hL {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K, hK, hloc⟩ := hloc hL hβ hh hm hroot
  refine ⟨2 * (2 * K) + 1, by linarith, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hpiv hind hlaw hN hload s hs0 hs1 f hf0 hf
  have hloc₁ := hloc k₀ hpiv hind hlaw hN hload hs0 hs1
  -- every disorder function is a function of the finite sign array
  have hfin : ∀ Φ : (ι × κ → ℤˣ) → ℝ, Integrable (fun ω => Φ fun p => ζ p ω) P :=
    integrable_comp_pivot_array k₀ hpiv fun q => (hlaw q).aemeasurable
  let x : (ι × κ → ℤˣ) → ι → EuclideanSpace ℝ κ := fun a i =>
    axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ))
  let ν : (ι × κ → ℤˣ) → Measure (EuclideanSpace ℝ κ) := fun a =>
    hopfieldSmoothedGibbs β (fun _ => h) (x a)
  have hB : MeasurableSet hopfieldBall[L, β, m; k₀] := measurableSet_closedBall
  have key := integral_integral_le_integral_integral_cond_add_exp_mul_sqrt (P := P)
    (fun ω => (ν fun p => ζ p ω).prod (ν fun p => ζ p ω)) (hB.prod hB)
    (fun ω => hf0 scaledPatternRows[k₀, s; ζ, ω]) hf
    (hfin fun a => ∫ z, f (x a) z
      ∂((ν a).prod (ν a))[|_])
    (hfin fun a => ((ν a).prod (ν a)).real _)
    (hfin fun a => ∫ z, f (x a) z ^ 2
      ∂(ν a).prod (ν a)) (C := 2 * K) (by positivity) (Nat.cast_nonneg (Fintype.card ι)) ?_
  · simpa only [ν, x, localizedGibbs_def, Measure.cond_prod,
      hopfieldSmoothedGibbs_cond_eq_tilted _ (one_pos.trans_le hβ) hN _ hB] using key
  · -- the mass outside `B × B` is at most twice the mass outside `B`
    let far : Set (EuclideanSpace ℝ κ) :=
      {z | m / (L * √β) ≤ dist z (m • EuclideanSpace.single k₀ 1)}
    have hcompl (a : ι × κ → ℤˣ) :
        ((ν a).prod (ν a)).real (hopfieldBall[L, β, m; k₀] ×ˢ hopfieldBall[L, β, m; k₀])ᶜ ≤
          2 * (ν a).real far := by
      have h1 : (ν a).real (hopfieldBall[L, β, m; k₀])ᶜ ≤ (ν a).real far :=
        measureReal_mono fun z hz => (not_le.1 fun h => hz (mem_closedBall.2 h)).le
      linarith [measureReal_prod_compl_le (ν a) (ν a) hopfieldBall[L, β, m; k₀]
        hopfieldBall[L, β, m; k₀]]
    refine (integral_mono (hfin fun a => ((ν a).prod (ν a)).real
        (hopfieldBall[L, β, m; k₀] ×ˢ hopfieldBall[L, β, m; k₀])ᶜ)
      ((hfin fun a => (ν a).real far).const_mul 2) fun ω => hcompl fun p => ζ p ω).trans ?_
    rw [integral_const_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hloc₁.trans ?_) zero_le_two
    gcongr
    linarith

end SpinGlasses
