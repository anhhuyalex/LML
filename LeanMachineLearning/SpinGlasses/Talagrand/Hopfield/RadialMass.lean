/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.QuadraticTilt
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalConvexity
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LogWeightUpperBounds
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PartitionLowerBounds

/-!
# The mass of the smoothed Hopfield Gibbs measure outside the ball of radius `2 m`

Talagrand, Section 4.3, Proposition 4.3.6. With
`ψ z = ∑ i, log cosh (β ⟪η i, z⟫ + h) - β N ‖z‖² / 2`, `N = card ι`, `a = 1 - β (1 - m²)` and
`b = log cosh (β m + h) - β m² / 2` for a positive root `m = tanh (β m + h)`:

* `SpinGlasses.integral_exp_far_le_of_gram`: on the event (4.76) that the row Gram form is at most
  `(1 + a / 8) N ‖z‖²`, `∫_{‖z‖ ≥ 2 m} exp ψ ≤ exp (N (b - β a m² / 8)) (32 π / (N β a)) ^ (d / 2)`
  (4.79);
* `SpinGlasses.exists_const_integral_exp_far_le`: with the partition lower bound (4.71) and a small
  load `d ≤ N m⁴ / L`, `∫_{‖z‖ ≥ 2 m} exp ψ ≤ exp (-N m⁴ / 24) ∫ exp ψ`;
* `SpinGlasses.exists_const_measureReal_far_mass_gt_le`: **Proposition 4.3.6** for the smoothed
  Gibbs measure of the Hopfield model with independent sign patterns: the mass of `{‖z‖ ≥ 2 m}`
  exceeds `exp (-N m⁴ / 24)` with probability at most `4 exp (-6 N (m² / 15360)²)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module Set
open scoped RealInnerProductSpace

universe u v w

namespace SpinGlasses

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι]

/-- **The far-region integral (4.79).** Let `β > 0`, `h ≥ 0`, `m = tanh (β m + h) > 0`,
`a = 1 - β (1 - m²)`, `b = log cosh (β m + h) - β m² / 2`, `N = card ι > 0`, and suppose the rows
satisfy `∑ i, ⟪η i, z⟫² ≤ (1 + a / 8) N ‖z‖²` for every `z`. Then
`∫_{‖z‖ ≥ 2 m} exp ψ ≤ exp (N (b - β a m² / 8)) (32 π / (N β a)) ^ (d / 2)`, `d = dim E`. -/
theorem integral_exp_far_le_of_gram (η : ι → E) {β h m : ℝ} (hβ : 0 < β) (hh : 0 ≤ h)
    (hm : 0 < m) (hroot : Real.tanh (β * m + h) = m) (hN : 0 < Fintype.card ι)
    (hgram : ∀ z : E, ∑ i, ⟪η i, z⟫ ^ 2 ≤
      (1 + (1 - β * (1 - m ^ 2)) / 8) * Fintype.card ι * ‖z‖ ^ 2) :
    ∫ z in {z : E | 2 * m ≤ ‖z‖}, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h)) -
        β * Fintype.card ι * ‖z‖ ^ 2 / 2) ≤
      Real.exp (Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2 -
          β * (1 - β * (1 - m ^ 2)) * m ^ 2 / 8)) *
        (32 * Real.pi / (Fintype.card ι * β * (1 - β * (1 - m ^ 2)))) ^ ((finrank ℝ E : ℝ) / 2) := by
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  set a : ℝ := 1 - β * (1 - m ^ 2) with ha
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity)
    (Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ hh hm hroot)
  set c : ℝ := Fintype.card ι * β * a / 32 with hc
  have hc0 : 0 < c := by positivity
  set C : ℝ := Real.exp (Fintype.card ι * (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2 -
    β * a * m ^ 2 / 8)) with hC
  have hmeas : MeasurableSet {z : E | 2 * m ≤ ‖z‖} := isClosed_le continuous_const
    continuous_norm |>.measurableSet
  have hint : Integrable (fun z : E => C * Real.exp (-c * ‖z‖ ^ 2)) := by
    have := integrable_exp_neg_mul_sq_norm_add_inner (E := E) hc0 0
    simpa using this.const_mul C
  rw [← integral_indicator hmeas]
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => ?_) hint (ae_of_all _ fun z => ?_)).trans ?_
  · exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) z
  · by_cases hz : z ∈ {z : E | 2 * m ≤ ‖z‖}
    · rw [Set.indicator_of_mem hz]
      have hz' : 2 * m ≤ ‖z‖ := hz
      have hp := sum_log_cosh_sub_le_of_root_of_two_mul_le_norm η hβ hh hm hroot hN hz'
        (hgram z)
      show _ ≤ C * Real.exp (-c * ‖z‖ ^ 2)
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h4m : 4 * m ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
      have hNba : 0 ≤ Fintype.card ι * β * a := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h4m hNba]
    · rw [Set.indicator_of_notMem hz]
      positivity
  · rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hc0, hC]
    refine le_of_eq ?_
    congr 2
    rw [hc]
    field_simp

/-- Numerics of the far-mass bound: `a ≥ 2 m² / 3`, `β ≥ 1`, `12 ℓ ≤ L` and `d L ≤ N m⁴` give
`-(N β a m² / 8) + (d / 2) ℓ ≤ -(N m⁴ / 24)`. -/
private theorem neg_mul_add_le_neg_div {N m β a d L ℓ : ℝ} (hN : 0 ≤ N) (hβ : 1 ≤ β)
    (ha : 2 / 3 * m ^ 2 ≤ a) (hℓ : 0 ≤ ℓ) (hd : 0 ≤ d) (hℓL : 12 * ℓ ≤ L)
    (hdL : d * L ≤ N * m ^ 4) :
    -(N * β * a * m ^ 2 / 8) + d / 2 * ℓ ≤ -(N * m ^ 4 / 24) := by
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  have hβa : 2 / 3 * m ^ 2 ≤ β * a := by nlinarith [mul_nonneg (sub_nonneg.2 hβ) ha0]
  have h2 := mul_le_mul_of_nonneg_left hβa (by positivity : 0 ≤ N * m ^ 2)
  have h3 := mul_le_mul_of_nonneg_left hℓL hd
  linarith

/-- **The far mass is exponentially small (Proposition 4.3.6, deterministic part).** There is a
universal `L ≥ 1` such that for `β ≥ 1`, `h ≥ 0`, a root `m = tanh (β m + h) > 0`, rows with a
common unit direction `e` (`⟪η i, e⟫ = 1`), `N d ≤ ∑ ‖η i‖²`, `∑ ‖η i‖⁴ ≤ N d²`, the small load
`d ≤ N m⁴ / L`, and the Gram bound (4.76) `∑ i, ⟪η i, z⟫² ≤ (1 + a / 8) N ‖z‖²` for all `z`,
`∫_{‖z‖ ≥ 2 m} exp ψ ≤ exp (-N m⁴ / 24) ∫ exp ψ`, where `a = 1 - β (1 - m²)`. -/
theorem exists_const_integral_exp_far_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {ι : Type u} {E : Type v} [Fintype ι] [DecidableEq ι]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (η : ι → E) {β : ℝ}, 1 ≤ β → 0 < Fintype.card ι →
      ∀ {h m : ℝ}, 0 ≤ h → 0 < m → ∀ {e : E}, ‖e‖ = 1 → (∀ i, ⟪η i, e⟫ = 1) →
      Real.tanh (β * m + h) = m →
      Fintype.card ι * (finrank ℝ E : ℝ) ≤ ∑ i, ‖η i‖ ^ 2 →
      ∑ i, ‖η i‖ ^ 4 ≤ Fintype.card ι * (finrank ℝ E : ℝ) ^ 2 →
      (finrank ℝ E : ℝ) ≤ Fintype.card ι * m ^ 4 / L →
      (∀ z : E, ∑ i, ⟪η i, z⟫ ^ 2 ≤
        (1 + (1 - β * (1 - m ^ 2)) / 8) * Fintype.card ι * ‖z‖ ^ 2) →
      ∫ z in {z : E | 2 * m ≤ ‖z‖}, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h)) -
          β * Fintype.card ι * ‖z‖ ^ 2 / 2) ≤
        Real.exp (-(Fintype.card ι * m ^ 4 / 24)) *
          ∫ z, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h)) -
            β * Fintype.card ι * ‖z‖ ^ 2 / 2) := by
  obtain ⟨L₀, hL₀, hL₀h⟩ := exists_const_rpow_mul_exp_le_inv_two_pow_mul_sum_exp
  set ℓ : ℝ := max 0 (Real.log (16 * L₀)) with hℓ
  refine ⟨max 1 (12 * ℓ), le_max_left _ _, ?_⟩
  intro ι E _ _ _ _ _ _ _ η β hβ hN h m hh hm e he hηe hroot hrow2 hrow4 hα hgram
  have hβ0 : 0 < β := by linarith
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set d : ℝ := (finrank ℝ E : ℝ) with hd
  set a : ℝ := 1 - β * (1 - m ^ 2) with ha
  have ha23 : 2 / 3 * m ^ 2 ≤ a :=
    Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ0 hh hm hroot
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha23
  set L : ℝ := max 1 (12 * ℓ) with hL
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL0 : 0 < L := by linarith
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hα' : d ≤ N * m ^ 4 := by
    refine hα.trans ?_
    rw [div_le_iff₀ hL0]
    nlinarith [mul_nonneg hNr.le (pow_nonneg hm.le 4)]
  have h71 := hL₀h η hβ0 hN hh hm he hηe hroot hrow2 hrow4 hα'
  rw [inv_two_pow_mul_sum_exp_eq η hβ0 hN (fun _ => h)] at h71
  have hfar := integral_exp_far_le_of_gram η hβ0 hh hm hroot hN hgram
  set I : ℝ := ∫ z, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h)) -
    β * Fintype.card ι * ‖z‖ ^ 2 / 2) with hI
  set b : ℝ := Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2 with hb
  set p : ℝ := d / 2 with hp
  set q' : ℝ := β * N / (2 * Real.pi) with hq'
  have hq'0 : 0 < q' := by positivity
  have hX : (16 * L₀) ^ p * (L₀ * a) ^ (-p) / q' ^ p = (32 * Real.pi / (N * β * a)) ^ p := by
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      ← Real.div_rpow (by positivity) (by positivity),
      ← Real.div_rpow (by positivity) (by positivity)]
    congr 1
    rw [hq']
    field_simp
    ring
  have hIlow : (L₀ * a) ^ (-p) * Real.exp (N * b) / q' ^ p ≤ I := by
    rw [div_le_iff₀ (by positivity)]
    simpa [mul_comm] using h71
  have hsplit : Real.exp (N * (b - β * a * m ^ 2 / 8)) =
      Real.exp (-(N * β * a * m ^ 2 / 8)) * Real.exp (N * b) := by
    rw [← Real.exp_add]; congr 1; ring
  have hstep : ∫ z in {z : E | 2 * m ≤ ‖z‖}, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h)) -
      β * Fintype.card ι * ‖z‖ ^ 2 / 2) ≤
      Real.exp (-(N * β * a * m ^ 2 / 8)) * (16 * L₀) ^ p * I := by
    refine hfar.trans ?_
    rw [← hX, hsplit]
    calc Real.exp (-(N * β * a * m ^ 2 / 8)) * Real.exp (N * b) *
          ((16 * L₀) ^ p * (L₀ * a) ^ (-p) / q' ^ p)
        = Real.exp (-(N * β * a * m ^ 2 / 8)) * (16 * L₀) ^ p *
          ((L₀ * a) ^ (-p) * Real.exp (N * b) / q' ^ p) := by ring
      _ ≤ _ := by gcongr
  refine hstep.trans ?_
  have hlow0 : (0 : ℝ) ≤ (L₀ * a) ^ (-p) * Real.exp (N * b) / q' ^ p := by positivity
  have hIpos : 0 ≤ I := hlow0.trans hIlow
  refine mul_le_mul_of_nonneg_right ?_ hIpos
  have hpow : (16 * L₀) ^ p ≤ Real.exp (p * ℓ) := by
    rw [Real.rpow_def_of_pos (by positivity)]
    exact Real.exp_le_exp.2 (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_max_right 0 _) (by positivity : (0 : ℝ) ≤ p))
  have hdL : d * L ≤ N * m ^ 4 := by
    rwa [le_div_iff₀ hL0] at hα
  have hnum := neg_mul_add_le_neg_div hNr.le hβ ha23 (le_max_left _ _) hd0 (le_max_right _ _) hdL
  calc Real.exp (-(N * β * a * m ^ 2 / 8)) * (16 * L₀) ^ p
      ≤ Real.exp (-(N * β * a * m ^ 2 / 8)) * Real.exp (p * ℓ) := by gcongr
    _ = Real.exp (-(N * β * a * m ^ 2 / 8) + p * ℓ) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(N * m ^ 4 / 24)) := Real.exp_le_exp.2 hnum

/-- **Proposition 4.3.6 (tail form).** There is a universal `L ≥ 1` such that the following holds.
Let `ζ : ι × κ → Ω → ℤˣ` have the first pattern `k₀` identically one and the other entries
independent uniform signs, with rows `η i ω = (ζ (i, k))ₖ`. Let `β ≥ 1`, `h ≥ 0` and
`m = tanh (β m + h) > 0`, and suppose `M ≤ N m⁴ / L` (`N = |ι|`, `M = |κ|`). Then the smoothed Gibbs
measure of `{z | 2 m ≤ ‖z‖}` exceeds `exp (-N m⁴ / 24)` with probability at most
`4 exp (-6 N (m² / 15360)²)`. -/
theorem exists_const_measureReal_far_mass_gt_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {Ω : Type w} {ι : Type u} {κ : Type v} {mΩ : MeasurableSpace Ω}
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P) →
      ∀ {β h m : ℝ}, 1 ≤ β → 0 ≤ h → 0 < m → Real.tanh (β * m + h) = m →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * m ^ 4 / L →
      P.real {ω | Real.exp (-(Fintype.card ι * m ^ 4 / 24)) <
        (hopfieldSmoothedGibbs β (fun _ => h) (fun i k => ζ (i, k) ω)).real
          {z | 2 * m ≤ ‖z‖}} ≤
        4 * Real.exp (-(6 * (Fintype.card ι * (m ^ 2 / 15360) ^ 2))) := by
  obtain ⟨L₁, hL₁1, hL₁⟩ := exists_const_integral_exp_far_le.{u, v}
  refine ⟨max L₁ (15360 ^ 2), hL₁1.trans (le_max_left _ _), ?_⟩
  intro Ω ι κ mΩ P _ _ _ k₀ ζ hpiv hind hlaw β h m hβ hh hm hroot hN hload
  classical
  have hβ0 : 0 < β := by linarith
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set a' : ℝ := m ^ 2 / 15360 with ha'
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have ha'0 : 0 < a' := by positivity
  have ha'1 : a' ≤ 1 := by rw [ha']; nlinarith
  have hL₁0 : 0 < L₁ := by linarith
  have hL₁' : (Fintype.card κ : ℝ) ≤ N * m ^ 4 / L₁ :=
    hload.trans (div_le_div_of_nonneg_left (by positivity) hL₁0 (le_max_left _ _))
  have hL₂ : (Fintype.card κ : ℝ) ≤ N * a' ^ 2 := by
    refine hload.trans ?_
    rw [ha', div_pow, ← mul_div_assoc, show (m ^ 2) ^ 2 = m ^ 4 by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (le_max_right _ _)
  have hA55 := measureReal_opNorm_sum_rankOne_sub_id_gt_le_of_load k₀ hpiv hind hlaw ha'0 ha'1 hL₂
  refine le_trans (measureReal_mono ?_) hA55
  intro ω hω
  by_contra hnot
  simp only [Set.mem_setOf_eq, not_lt] at hnot
  set rows : ι → EuclideanSpace ℝ κ := fun i => WithLp.toLp 2 fun k => (((ζ (i, k) ω : ℤˣ) : ℤ) : ℝ)
    with hrows
  have ha23 : 2 / 3 * m ^ 2 ≤ 1 - β * (1 - m ^ 2) :=
    Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ0 hh hm hroot
  have hcoef : 1280 * (N * a') ≤ N * (1 - β * (1 - m ^ 2)) / 8 := by
    rw [ha']
    nlinarith [mul_le_mul_of_nonneg_left ha23 hNr.le]
  have hgram : ∀ z : EuclideanSpace ℝ κ, ∑ i, ⟪rows i, z⟫ ^ 2 ≤
      (1 + (1 - β * (1 - m ^ 2)) / 8) * N * ‖z‖ ^ 2 := fun z => by
    have h1 := ProbabilityTheory.sum_sq_inner_le_of_norm_sum_rankOne_sub_id_le rows Finset.univ
      (t := 1280 * (N * a')) hnot z
    rw [Finset.card_univ] at h1
    refine h1.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖z‖)]
  have hnorm : ∀ i, ‖rows i‖ ^ 2 = Fintype.card κ := fun i => norm_sq_sign_row _
  have hrow2 : N * (finrank ℝ (EuclideanSpace ℝ κ) : ℝ) ≤ ∑ i, ‖rows i‖ ^ 2 := by
    simp only [finrank_euclideanSpace, hnorm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_rfl
  have hrow4 : ∑ i, ‖rows i‖ ^ 4 ≤ N * (finrank ℝ (EuclideanSpace ℝ κ) : ℝ) ^ 2 := by
    have : ∀ i, ‖rows i‖ ^ 4 = (Fintype.card κ : ℝ) ^ 2 := fun i => by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hnorm i]
    simp only [finrank_euclideanSpace, this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_rfl
  have hηe : ∀ i, ⟪rows i, EuclideanSpace.single k₀ (1 : ℝ)⟫ = 1 := fun i => by
    simp [hrows, EuclideanSpace.inner_single_right, hpiv]
  have hfar := hL₁ rows hβ hN hh hm (e := EuclideanSpace.single k₀ (1 : ℝ))
    (by simp) hηe hroot hrow2 hrow4 (by rwa [finrank_euclideanSpace]) hgram
  have hmeas : MeasurableSet {z : EuclideanSpace ℝ κ | 2 * m ≤ ‖z‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hint := (integrable_exp_and_sum_exp_eq_integral rows hβ0 hN (fun _ => h)).1
  have hIpos := integral_exp_pos hint
  have hmassEq := measureReal_hopfield_gibbs_map_conv_gaussian (fun i k => ζ (i, k) ω) hβ0 hN
    (fun _ => h) hmeas
  have hω' : _ < _ := hω
  rw [hmassEq] at hω'
  exact absurd hω' (not_lt.2 ((div_le_iff₀ hIpos).2 hfar))

/-- **Proposition 4.3.6 (expected-mass form, `E Ḡ(A) ≤ K exp (-N / K)`).** In the setting of
`exists_const_measureReal_far_mass_gt_le`, if moreover every `ζ p` is measurable, the expected
smoothed Gibbs mass of `{z | 2 m ≤ ‖z‖}` is at most
`4 exp (-6 N (m² / 15360)²) + exp (-N m⁴ / 24)`. -/
theorem exists_const_integral_measureReal_far_mass_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {Ω : Type w} {ι : Type u} {κ : Type v} {mΩ : MeasurableSpace Ω}
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ p, Measurable (ζ p)) → (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P) →
      ∀ {β h m : ℝ}, 1 ≤ β → 0 ≤ h → 0 < m → Real.tanh (β * m + h) = m →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * m ^ 4 / L →
      ∫ ω, (hopfieldSmoothedGibbs β (fun _ => h) (fun i k => ζ (i, k) ω)).real
          {z | 2 * m ≤ ‖z‖} ∂P ≤
        4 * Real.exp (-(6 * (Fintype.card ι * (m ^ 2 / 15360) ^ 2))) +
          Real.exp (-(Fintype.card ι * m ^ 4 / 24)) := by
  obtain ⟨L, hL1, hL⟩ := exists_const_measureReal_far_mass_gt_le.{u, v, w}
  refine ⟨L, hL1, ?_⟩
  intro Ω ι κ mΩ P _ _ _ k₀ ζ hζ hpiv hind hlaw β h m hβ hh hm hroot hN hload
  classical
  have hβ0 : 0 < β := by linarith
  have htail := hL k₀ hpiv hind hlaw hβ hh hm hroot hN hload
  have hmeas : MeasurableSet {z : EuclideanSpace ℝ κ | 2 * m ≤ ‖z‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  set f : Ω → ℝ := fun ω => (hopfieldSmoothedGibbs β (fun _ => h) (fun i k => ζ (i, k) ω)).real
    {z | 2 * m ≤ ‖z‖} with hf
  have hfm : Measurable f := by
    have hF : Measurable fun a : ι × κ → ℤˣ =>
        (hopfieldSmoothedGibbs β (fun _ => h) (fun i k => a (i, k))).real
          {z : EuclideanSpace ℝ κ | 2 * m ≤ ‖z‖} := measurable_of_finite _
    exact hF.comp (measurable_pi_lambda _ hζ)
  have hf01 : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1 := fun ω => by
    have hint := (integrable_exp_and_sum_exp_eq_integral (fun i => (WithLp.toLp 2 fun k =>
      (((ζ (i, k) ω : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ)) hβ0 hN (fun _ => h)).1
    have hI0 := integral_exp_pos hint
    have hmass := measureReal_hopfield_gibbs_map_conv_gaussian (fun i k => ζ (i, k) ω) hβ0 hN
      (fun _ => h) hmeas
    refine ⟨measureReal_nonneg, ?_⟩
    change (hopfieldSmoothedGibbs β (fun _ => h) (fun i k => ζ (i, k) ω)).real _ ≤ 1
    rw [hmass, div_le_one hI0]
    exact setIntegral_le_integral hint (ae_of_all _ fun z => (Real.exp_pos _).le)
  have hfi : Integrable f P :=
    (integrable_const (1 : ℝ)).mono' hfm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf01 ω).1]; exact (hf01 ω).2)
  have hδ : (0 : ℝ) ≤ Real.exp (-(Fintype.card ι * m ^ 4 / 24)) := (Real.exp_pos _).le
  have := (measureReal_le_integral_le_measureReal_add hfi (ae_of_all _ fun ω => (hf01 ω).1)
    (ae_of_all _ fun ω => (hf01 ω).2) (s := ∅)
    (t := {ω | Real.exp (-(Fintype.card ι * m ^ 4 / 24)) < f ω})
    (measurableSet_lt measurable_const hfm) (fun x hx => absurd hx (Set.notMem_empty x)) hδ
    (fun x hx => not_lt.1 hx)).2.2
  rw [probReal_univ, mul_one] at this
  exact this.trans (add_le_add_left (by exact htail) _ |>.trans' le_rfl |> fun h => by linarith)

end SpinGlasses
