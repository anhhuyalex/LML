/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.NTK.Foundations.IIDAverage
public import LeanMachineLearning.Optimization.Renormalization.Activation
public import TauCeti.Statistics.Learning.Rademacher.KernelBall
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Logic.Equiv.Bool

/-!
# ReLU networks near initialization that represent a transport map

Let `ν` be a law of weights on a real inner product space `H` and let `v : H → H` be a bounded
measurable map. This file shows that the random feature function
`x ↦ E_w[1(⟪w, x⟫ ≥ 0) ⟪v w, x⟫]` is approximated, uniformly on a totally bounded set of inputs,
by shallow ReLU networks `m^{-1/2} ∑ⱼ aⱼ relu ⟪Wⱼ, x⟫` whose weights `W` have a distance from the
random initial weights that does not depend on the width `m`.

## Main results

* `NTK.exists_signs_measureReal_relu_sum_le` : for suitable outer signs, the ReLU network at
  initialization is bounded on the unit ball with high probability, uniformly in the width.
* `NTK.eventually_exists_network_near_init` : the approximation theorem.

## References

* M. Telgarsky, *Deep learning theory lecture notes* (2021), Section 4.3, the discussion after
  Theorem 4.1, which leaves these steps as homework.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped RealInnerProductSpace BigOperators

namespace NTK

open NeuralNetwork (relu threshold)
open TauCeti (labelSign)

/-! ### Pointwise bounds -/

/-- The linearization error of the ReLU at `a` is at most `|b|`, and it vanishes if `|b| < |a|`. -/
lemma abs_relu_add_sub_le (a b : ℝ) :
    |relu (a + b) - relu a - threshold a * b| ≤ |b| * {c : ℝ | |c| ≤ |b|}.indicator 1 a := by
  by_cases h : |a| ≤ |b|
  · rw [Set.indicator_of_mem (by exact h)]
    simp only [relu, threshold, Pi.one_apply, mul_one]
    grind
  · rw [Set.indicator_of_notMem (by exact h), mul_zero, abs_nonpos_iff]
    simp only [relu, threshold]
    grind

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `x` is within `η` of `y`, `|⟪w, x⟫| ≤ η` implies `|⟪w, y⟫| ≤ η (1 + ‖w‖)`. -/
lemma abs_inner_le_of_abs_inner_le {w x y : H} {η : ℝ} (hxy : ‖x - y‖ ≤ η)
    (h : |⟪w, x⟫| ≤ η) : |⟪w, y⟫| ≤ η * (1 + ‖w‖) := by
  have h1 : |⟪w, x - y⟫| ≤ ‖w‖ * η :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hxy (norm_nonneg _))
  rw [inner_sub_right] at h1
  linarith [abs_sub_abs_le_abs_sub ⟪w, y⟫ ⟪w, x⟫, abs_sub_comm ⟪w, y⟫ ⟪w, x⟫]

/-- The feature `x ↦ 1(⟪w, x⟫ ≥ 0) ⟪u, x⟫` changes by at most `V η` between points of distance `η`,
unless `y` is almost orthogonal to `w`. -/
lemma abs_threshold_mul_inner_sub_le {w u x y : H} {η V : ℝ} (hu : ‖u‖ ≤ V) (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) (hxy : ‖x - y‖ ≤ η) :
    |threshold ⟪w, x⟫ * ⟪u, x⟫ - threshold ⟪w, y⟫ * ⟪u, y⟫| ≤
      V * η + V * {w | |⟪w, y⟫| ≤ η * (1 + ‖w‖)}.indicator 1 w := by
  have hη : 0 ≤ η := (norm_nonneg _).trans hxy
  have hV : 0 ≤ V := (norm_nonneg _).trans hu
  have h1 : |⟪u, x⟫ - ⟪u, y⟫| ≤ V * η := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hu hxy (norm_nonneg _) hV)
  have h2 : ∀ z : H, ‖z‖ ≤ 1 → |⟪u, z⟫| ≤ V := fun z hz =>
    (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg z, norm_nonneg u])
  have h3 : |⟪w, x⟫ - ⟪w, y⟫| ≤ η * ‖w‖ := by
    rw [← inner_sub_right, mul_comm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hxy (norm_nonneg _))
  have hVη : 0 ≤ V * η := mul_nonneg hV hη
  by_cases h : |⟪w, y⟫| ≤ η * (1 + ‖w‖)
  · rw [Set.indicator_of_mem (by exact h), Pi.one_apply, mul_one]
    have := h2 x hx
    have := h2 y hy
    simp only [threshold]
    split_ifs <;> simp only [one_mul, zero_mul, sub_zero, zero_sub, abs_neg, sub_self, abs_zero] <;>
      linarith
  · rw [Set.indicator_of_notMem (by exact h), mul_zero, add_zero]
    have hs : (0 ≤ ⟪w, x⟫) ↔ 0 ≤ ⟪w, y⟫ := by
      have : η * ‖w‖ < |⟪w, y⟫| := by linarith [not_le.1 h]
      grind
    simp only [threshold, hs]
    split_ifs
    · simpa using h1
    · simpa using hVη

/-! ### The network at initialization -/

/-- The sum over all signs of the supremum over the unit ball of the signed ReLU sums is at most
`2 ^ m √(∑ⱼ ‖wⱼ‖²)`. -/
lemma sum_iSup_labelSign_mul_relu_le {m : ℕ} (w : Fin m → H) :
    ∑ σ : Fin m → Bool, ⨆ x : Metric.closedBall (0 : H) 1,
        ((∑ j, labelSign (σ j) * relu ⟪w j, x⟫ : ℝ) : EReal) ≤
      ((2 ^ m * √(∑ j, ‖w j‖ ^ 2) : ℝ) : EReal) := by
  have h1 := TauCeti.sum_iSup_sum_labelSign_mul_le
    (fun (x : Metric.closedBall (0 : H) 1) j => relu ⟪w j, (x : H)⟫) (fun x j => ⟪w j, (x : H)⟫)
    fun j x y => by
      simp only [relu]
      exact (le_abs_self _).trans (abs_max_sub_max_le_abs _ _ _)
  have h2 (σ : Fin m → Bool) : ⨆ x : Metric.closedBall (0 : H) 1,
      ((∑ j, labelSign (σ j) * ⟪w j, x⟫ : ℝ) : EReal) ≤ (‖∑ j, labelSign (σ j) • w j‖ : ℝ) := by
    refine iSup_le fun x => EReal.coe_le_coe_iff.2 ?_
    have : ∑ j, labelSign (σ j) * ⟪w j, (x : H)⟫ = ⟪∑ j, labelSign (σ j) • w j, (x : H)⟫ := by
      simp [sum_inner, real_inner_smul_left]
    rw [this]
    refine (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    exact mem_closedBall_zero_iff.1 x.property
  have h3 := TauCeti.expect_norm_sum_labelSign_smul_le w
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity)] at h3
  refine h1.trans ((sum_le_sum fun σ _ => h2 σ).trans ?_)
  rw [← EReal.coe_finsetSum, EReal.coe_le_coe_iff]
  simpa [mul_comm] using h3

/-- There is a measurable version `r σ w ≥ 0` of the supremum over the unit ball of the signed ReLU
sum, with values in `ℝ`. -/
lemma exists_measurable_sup_relu [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (m : ℕ) : ∃ r : (Fin m → Bool) → (Fin m → H) → ℝ,
      (∀ σ, Measurable (r σ)) ∧ (∀ σ w, 0 ≤ r σ w) ∧
      (∀ σ w x, ‖x‖ ≤ 1 → ∑ j, labelSign (σ j) * relu ⟪w j, x⟫ ≤ r σ w) ∧
      ∀ w, ∑ σ, r σ w ≤ 2 ^ m * √(∑ j, ‖w j‖ ^ 2) := by
  let S (σ : Fin m → Bool) (w : Fin m → H) : EReal := ⨆ x : Metric.closedBall (0 : H) 1,
    ((∑ j, labelSign (σ j) * relu ⟪w j, x⟫ : ℝ) : EReal)
  have hS0 (σ w) : 0 ≤ S σ w := by
    refine le_iSup_of_le (⟨0, by simp⟩ : Metric.closedBall (0 : H) 1) ?_
    simp [relu]
  have hStop (σ w) : S σ w ≠ ⊤ := by
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _)
      ((single_le_sum (f := fun σ => S σ w) (fun σ _ => hS0 σ w) (mem_univ σ)).trans
        (sum_iSup_labelSign_mul_relu_le w))
  have hcoe (σ w) : ((S σ w).toReal : EReal) = S σ w :=
    EReal.coe_toReal (hStop σ w) (ne_bot_of_le_ne_bot EReal.zero_ne_bot (hS0 σ w))
  refine ⟨fun σ w => (S σ w).toReal, fun σ => ?_, fun σ w => EReal.toReal_nonneg (hS0 σ w),
    fun σ w x hx => ?_, fun w => ?_⟩
  · refine measurable_ereal_toReal.comp (LowerSemicontinuous.measurable ?_)
    refine lowerSemicontinuous_iSup fun x => Continuous.lowerSemicontinuous ?_
    refine continuous_coe_real_ereal.comp ?_
    simp only [relu]
    fun_prop
  · rw [← EReal.coe_le_coe_iff, hcoe]
    exact le_iSup (fun x : Metric.closedBall (0 : H) 1 =>
      ((∑ j, labelSign (σ j) * relu ⟪w j, x⟫ : ℝ) : EReal)) ⟨x, by simpa using hx⟩
  · rw [← EReal.coe_le_coe_iff, EReal.coe_finsetSum]
    simp only [hcoe]
    exact sum_iSup_labelSign_mul_relu_le w

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [InnerProductSpace ℝ H] [BorelSpace H] [SecondCountableTopology H] in
/-- A family `r` indexed by the signs with `0 ≤ r` and `∑_σ r σ w ≤ 2 ^ m √(∑ⱼ ‖wⱼ‖²)` is
integrable, and its integrals sum to at most `2 ^ m √m (E‖w‖² + 1) / 2`. -/
lemma sum_integral_signs_le (ν : Measure H) [IsProbabilityMeasure ν]
    (hν : Integrable (fun w => ‖w‖ ^ 2) ν) {m : ℕ} (hm : 0 < m)
    {r : (Fin m → Bool) → (Fin m → H) → ℝ} (hr : ∀ σ, Measurable (r σ)) (hr0 : ∀ σ w, 0 ≤ r σ w)
    (hrs : ∀ w, ∑ σ, r σ w ≤ 2 ^ m * √(∑ j, ‖w j‖ ^ 2)) :
    (∀ σ, Integrable (r σ) (Measure.pi fun _ : Fin m => ν)) ∧
      ∑ σ, ∫ w, r σ w ∂(Measure.pi fun _ : Fin m => ν) ≤
        2 ^ m * (√m * (∫ w, ‖w‖ ^ 2 ∂ν + 1) / 2) := by
  set P := Measure.pi fun _ : Fin m => ν
  have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hm)
  -- The dominating function `q w = 2 ^ m (∑ⱼ ‖wⱼ‖² / √m + √m) / 2`.
  have hint (j : Fin m) : Integrable (fun w : Fin m → H => ‖w j‖ ^ 2) P :=
    (measurePreserving_eval (fun _ => ν) j).integrable_comp_of_integrable hν
  have hval (j : Fin m) : ∫ w : Fin m → H, ‖w j‖ ^ 2 ∂P = ∫ w, ‖w‖ ^ 2 ∂ν :=
    integral_comp_eval (μ := fun _ : Fin m => ν) (i := j) hν.aestronglyMeasurable
  let q (w : Fin m → H) : ℝ := 2 ^ m * (((√m)⁻¹ * ∑ j, ‖w j‖ ^ 2 + √m) / 2)
  have hq : Integrable q P :=
    ((((integrable_finsetSum _ fun j _ => hint j).const_mul _).add
      (integrable_const _)).div_const 2).const_mul _
  have hqval : ∫ w, q w ∂P = 2 ^ m * (√m * (∫ w, ‖w‖ ^ 2 ∂ν + 1) / 2) := by
    simp only [q]
    rw [integral_const_mul, integral_div, integral_add
      ((integrable_finsetSum _ fun j _ => hint j).const_mul _) (integrable_const _),
      integral_const_mul, integral_finsetSum _ fun j _ => hint j]
    simp only [hval, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const,
      probReal_univ, one_smul]
    congr 2
    field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg m)]
    ring
  have hrq (w) : ∑ σ, r σ w ≤ q w := by
    refine (hrs w).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hA : 0 ≤ ∑ j, ‖w j‖ ^ 2 := by positivity
    set A := ∑ j, ‖w j‖ ^ 2
    have : (√A - √m) ^ 2 * (√m)⁻¹ = (√m)⁻¹ * A + √m - 2 * √A := by
      rw [sub_sq, Real.sq_sqrt hA]
      field_simp
      ring
    have : 0 ≤ (√A - √m) ^ 2 * (√m)⁻¹ := by positivity
    linarith
  have hri (σ) : Integrable (r σ) P := by
    refine hq.mono' (hr σ).aestronglyMeasurable (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (hr0 σ w)]
    exact (single_le_sum (f := fun σ => r σ w) (fun σ _ => hr0 σ w) (mem_univ σ)).trans (hrq w)
  refine ⟨hri, ?_⟩
  rw [← integral_finsetSum _ fun σ _ => hri σ, ← hqval]
  exact integral_mono (integrable_finsetSum _ fun σ _ => hri σ) hq hrq

/-- For every width `m > 0` there are outer signs such that the ReLU network with these signs and
independent weights of law `ν` exceeds `K` somewhere on the unit ball with probability at most
`(E‖w‖² + 1) / K`. -/
theorem exists_signs_measureReal_relu_sum_le (ν : Measure H) [IsProbabilityMeasure ν]
    (hν : Integrable (fun w => ‖w‖ ^ 2) ν) {m : ℕ} (hm : 0 < m) {K : ℝ} (hK : 0 < K) :
    ∃ σ : Fin m → Bool, (Measure.pi fun _ : Fin m => ν).real
      {w | ∃ x, ‖x‖ ≤ 1 ∧ K * √m < |∑ j, labelSign (σ j) * relu ⟪w j, x⟫|} ≤
        (∫ w, ‖w‖ ^ 2 ∂ν + 1) / K := by
  set P := Measure.pi fun _ : Fin m => ν
  obtain ⟨r, hr, hr0, hrx, hrs⟩ := exists_measurable_sup_relu (H := H) m
  have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hm)
  obtain ⟨hri, hsum⟩ := sum_integral_signs_le ν hν hm hr hr0 hrs
  let e : (Fin m → Bool) ≃ (Fin m → Bool) := Equiv.piCongrRight fun _ => Equiv.boolNot
  have hesum : ∑ σ, ∫ w, r (e σ) w ∂P = ∑ σ, ∫ w, r σ w ∂P :=
    e.sum_comp fun σ => ∫ w, r σ w ∂P
  obtain ⟨σ, -, hσ⟩ := exists_le_of_sum_le (s := (univ : Finset (Fin m → Bool)))
    (f := fun σ => ∫ w, r σ w ∂P + ∫ w, r (e σ) w ∂P)
    (g := fun _ => √m * (∫ w, ‖w‖ ^ 2 ∂ν + 1)) univ_nonempty (by
      rw [sum_add_distrib, hesum]
      simp only [sum_const, card_univ, Fintype.card_pi, Fintype.card_bool, prod_const,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      linarith)
  refine ⟨σ, ?_⟩
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun w => r σ w + r (e σ) w)
    (.of_forall fun w => add_nonneg (hr0 _ _) (hr0 _ _)) ((hri σ).add (hri (e σ))) (K * √m)
  rw [integral_add (hri σ) (hri (e σ))] at hmarkov
  rw [le_div_iff₀ hK]
  have hsub : P.real {w | ∃ x, ‖x‖ ≤ 1 ∧ K * √m < |∑ j, labelSign (σ j) * relu ⟪w j, x⟫|} ≤
      P.real {w | K * √m ≤ r σ w + r (e σ) w} := by
    refine measureReal_mono fun w ⟨x, hx, h⟩ => h.le.trans (abs_le'.2 ⟨?_, ?_⟩)
    · linarith [hrx σ w x hx, hr0 (e σ) w]
    · have h1 := hrx (e σ) w x hx
      have h2 : ∑ j, labelSign (e σ j) * relu ⟪w j, x⟫ =
          -∑ j, labelSign (σ j) * relu ⟪w j, x⟫ := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun j _ => ?_
        cases h : σ j <;> simp [e, h]
      linarith [hr0 σ w]
  refine le_of_mul_le_mul_left ?_ hs
  calc √m * (P.real _ * K) ≤ √m * (P.real {w | K * √m ≤ r σ w + r (e σ) w} * K) := by gcongr
    _ = K * √m * P.real {w | K * √m ≤ r σ w + r (e σ) w} := by ring
    _ ≤ _ := hmarkov.trans hσ

/-! ### The network that realizes the transport map -/

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
/-- Moving the weight `wⱼ` by `v wⱼ / (κ sⱼ √m)` changes the network with outer weights `κ sⱼ` by
the average of the features `1(⟪wⱼ, x⟫ ≥ 0) ⟪v wⱼ, x⟫`, up to the frequency of the weights that are
almost orthogonal to a point `y` near `x`. -/
lemma abs_transport_network_sub_le {m : ℕ} (hm : 0 < m) {κ : ℝ} (hκ : 0 < κ) {s : Fin m → ℝ}
    (hs : ∀ j, |s j| = 1) {v : H → H} {V : ℝ} (hv : ∀ w, ‖v w‖ ≤ V) {x y : H} {η : ℝ}
    (hx : ‖x‖ ≤ 1) (hxy : ‖x - y‖ ≤ η) (hη : V / (κ * √m) ≤ η) (w : Fin m → H) :
    |(√m)⁻¹ * ∑ j, κ * s j * relu ⟪w j + (κ * s j * √m)⁻¹ • v (w j), x⟫ -
        (√m)⁻¹ * ∑ j, κ * s j * relu ⟪w j, x⟫ -
        (m : ℝ)⁻¹ * ∑ j, threshold ⟪w j, x⟫ * ⟪v (w j), x⟫| ≤
      V * ((m : ℝ)⁻¹ * ∑ j, {w | |⟪w, y⟫| ≤ η * (1 + ‖w‖)}.indicator 1 (w j)) := by
  have hq : 0 < √(m : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hm)
  have hqq : (√(m : ℝ))⁻¹ * (√m)⁻¹ = (m : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m)]
  have hV : 0 ≤ V := (norm_nonneg _).trans (hv 0)
  simp only [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have hsj : s j ≠ 0 := fun h => by simpa [h] using hs j
  have hvx : |⟪v (w j), x⟫| ≤ V := (abs_real_inner_le_norm _ _).trans <|
    (mul_le_of_le_one_right (norm_nonneg _) hx).trans (hv _)
  set b := (κ * s j * √m)⁻¹ * ⟪v (w j), x⟫ with hb
  have hcb : (√m)⁻¹ * (κ * s j) * b = (m : ℝ)⁻¹ * ⟪v (w j), x⟫ := by
    rw [hb, ← hqq]
    field_simp
  have habs : |(κ * s j * √m)⁻¹| = (κ * √m)⁻¹ := by
    rw [abs_inv, abs_mul, abs_mul, hs, abs_of_pos hκ, abs_of_pos hq, mul_one]
  have hbη : |b| ≤ η := by
    rw [hb, abs_mul, habs, inv_mul_eq_div]
    exact (div_le_div_of_nonneg_right hvx (by positivity)).trans hη
  have hind : {c : ℝ | |c| ≤ |b|}.indicator (1 : ℝ → ℝ) ⟪w j, x⟫ ≤
      {w | |⟪w, y⟫| ≤ η * (1 + ‖w‖)}.indicator 1 (w j) := by
    by_cases h : |⟪w j, x⟫| ≤ |b|
    · rw [Set.indicator_of_mem (by exact h),
        Set.indicator_of_mem (by exact abs_inner_le_of_abs_inner_le hxy (h.trans hbη))]
      rfl
    · rw [Set.indicator_of_notMem (by exact h)]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have heq : (√m)⁻¹ * (κ * s j * relu ⟪w j + (κ * s j * √m)⁻¹ • v (w j), x⟫) -
      (√m)⁻¹ * (κ * s j * relu ⟪w j, x⟫) - (m : ℝ)⁻¹ * (threshold ⟪w j, x⟫ * ⟪v (w j), x⟫) =
      (√m)⁻¹ * (κ * s j) * (relu (⟪w j, x⟫ + b) - relu ⟪w j, x⟫ - threshold ⟪w j, x⟫ * b) := by
    rw [inner_add_left, real_inner_smul_left, ← hb]
    linear_combination threshold ⟪w j, x⟫ * hcb
  rw [heq, abs_mul]
  calc _ ≤ |(√m)⁻¹ * (κ * s j)| * (|b| * {c : ℝ | |c| ≤ |b|}.indicator 1 ⟪w j, x⟫) :=
        mul_le_mul_of_nonneg_left (abs_relu_add_sub_le _ _) (abs_nonneg _)
    _ = (m : ℝ)⁻¹ * |⟪v (w j), x⟫| * {c : ℝ | |c| ≤ |b|}.indicator 1 ⟪w j, x⟫ := by
        rw [← mul_assoc, ← abs_mul, hcb, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ)⁻¹)]
    _ ≤ (m : ℝ)⁻¹ * V * {w | |⟪w, y⟫| ≤ η * (1 + ‖w‖)}.indicator 1 (w j) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hvx (by positivity)) hind
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (by positivity)
    _ = _ := by ring

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
/-- The transported weights have distance at most `V / κ` from the initial weights. -/
lemma sqrt_sum_norm_transport_sub_le {m : ℕ} (hm : 0 < m) {κ : ℝ} (hκ : 0 < κ) {s : Fin m → ℝ}
    (hs : ∀ j, |s j| = 1) {v : H → H} {V : ℝ} (hv : ∀ w, ‖v w‖ ≤ V) (w : Fin m → H) :
    √(∑ j, ‖w j + (κ * s j * √m)⁻¹ • v (w j) - w j‖ ^ 2) ≤ V / κ := by
  have hV : 0 ≤ V := (norm_nonneg _).trans (hv 0)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h (j) : ‖w j + (κ * s j * √m)⁻¹ • v (w j) - w j‖ ^ 2 ≤ (V / κ) ^ 2 / m := by
    rw [add_sub_cancel_left, norm_smul, norm_inv, Real.norm_eq_abs, abs_mul, abs_mul, hs,
      abs_of_pos hκ, abs_of_nonneg (Real.sqrt_nonneg _), mul_one, mul_pow, inv_pow, mul_pow,
      Real.sq_sqrt hm'.le, inv_mul_eq_div, div_pow, div_div]
    gcongr
    exact hv _
  refine (sum_le_sum fun j _ => h j).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [BorelSpace H] [SecondCountableTopology H] in
/-- Chebyshev's inequality for the averages of finitely many functions bounded by `C`. -/
lemma measureReal_exists_average_ge_le (ν : Measure H) [IsProbabilityMeasure ν] {m : ℕ}
    (hm : 0 < m) (t : Finset H) {F : H → H → ℝ} (hF : ∀ y, Measurable (F y)) {C : ℝ}
    (hC : ∀ y ∈ t, ∀ w, |F y w| ≤ C) {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin m => ν).real
      {w | ∃ y ∈ t, c ≤ |(m : ℝ)⁻¹ * ∑ j, F y (w j) - ∫ w, F y w ∂ν|} ≤
        #t * (C ^ 2 / (m * c ^ 2)) := by
  have hset : {w : Fin m → H | ∃ y ∈ t, c ≤ |(m : ℝ)⁻¹ * ∑ j, F y (w j) - ∫ w, F y w ∂ν|} =
      ⋃ y ∈ t, {w | c ≤ |(m : ℝ)⁻¹ * ∑ j, F y (w j) - ∫ w, F y w ∂ν|} := by
    ext
    simp
  rw [hset, ← nsmul_eq_mul]
  refine (measureReal_biUnion_finset_le _ _).trans (sum_le_card_nsmul _ _ _ fun y hy => ?_)
  have hmem : MemLp (F y) 2 ν := .of_bound (hF y).aestronglyMeasurable C (.of_forall (hC y hy))
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (chebyshev_average_pi_le_second_moment ν hm (F y) hmem hc)).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  gcongr
  refine (integral_mono hmem.integrable_sq (integrable_const (C ^ 2)) fun w =>
    sq_le_sq' (neg_le_of_abs_le (hC y hy w)) (le_of_abs_le (hC y hy w))).trans_eq ?_
  simp

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
lemma abs_threshold_mul_inner_le {w u : H} {V : ℝ} (hu : ‖u‖ ≤ V) (z : H) :
    |threshold ⟪w, z⟫ * ⟪u, z⟫| ≤ V * ‖z‖ := by
  have h := (abs_real_inner_le_norm u z).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg z))
  have h0 := (abs_nonneg _).trans h
  simp only [threshold]
  split_ifs <;> simpa

omit [SecondCountableTopology H] in
lemma measurable_threshold_mul_inner {v : H → H} (hv : Measurable v) (z : H) :
    Measurable fun w => threshold ⟪w, z⟫ * ⟪v w, z⟫ :=
  (Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const
    measurable_const).mul (by fun_prop)

omit [SecondCountableTopology H] in
/-- The random feature function `x ↦ E_w[1(⟪w, x⟫ ≥ 0) ⟪v w, x⟫]` changes by at most
`V η + V p` between points of distance `η`, if `p` bounds the probability of the weights that are
almost orthogonal to `y`. -/
lemma abs_integral_feature_sub_le (ν : Measure H) [IsProbabilityMeasure ν] {v : H → H}
    (hvm : Measurable v) {V : ℝ} (hv : ∀ w, ‖v w‖ ≤ V) {x y : H} {η p : ℝ} (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) (hxy : ‖x - y‖ ≤ η) (hp : ν.real {w | |⟪w, y⟫| ≤ η * (1 + ‖w‖)} ≤ p) :
    |∫ w, threshold ⟪w, x⟫ * ⟪v w, x⟫ ∂ν - ∫ w, threshold ⟪w, y⟫ * ⟪v w, y⟫ ∂ν| ≤
      V * η + V * p := by
  have hV : 0 ≤ V := (norm_nonneg _).trans (hv 0)
  have hmeas : MeasurableSet {w : H | |⟪w, y⟫| ≤ η * (1 + ‖w‖)} := by measurability
  have hint (z : H) : Integrable (fun w => threshold ⟪w, z⟫ * ⟪v w, z⟫) ν :=
    .of_bound (measurable_threshold_mul_inner hvm z).aestronglyMeasurable (V * ‖z‖)
      (.of_forall fun w => abs_threshold_mul_inner_le (hv w) z)
  rw [← integral_sub (hint x) (hint y)]
  refine (abs_integral_le_integral_abs).trans ((integral_mono ((hint x).sub (hint y)).abs
    ((integrable_const (V * η)).add
      (((integrable_const (1 : ℝ)).indicator hmeas).const_mul V)) fun w =>
        abs_threshold_mul_inner_sub_le (hv w) hx hy hxy).trans ?_)
  rw [integral_add' (integrable_const _) (((integrable_const (1 : ℝ)).indicator hmeas).const_mul V)]
  rw [integral_const_mul V ({w : H | |⟪w, y⟫| ≤ η * (1 + ‖w‖)}.indicator fun _ => (1 : ℝ)),
    integral_indicator_const _ hmeas]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul]
  gcongr

omit [SecondCountableTopology H] in
/-- The error bound for the transported network, for initial weights `w` such that the network at
initialization is at most `ε'` at `x`, the average of the features at a point `y` near `x` is within
`ε'` of its mean, and the frequency of the weights almost orthogonal to `y` is within `ε'` of its
probability. -/
lemma abs_transport_network_sub_integral_le (ν : Measure H) [IsProbabilityMeasure ν] {v : H → H}
    (hvm : Measurable v) {V : ℝ} (hv : ∀ w, ‖v w‖ ≤ V) {m : ℕ} (hm : 0 < m) {κ : ℝ} (hκ : 0 < κ)
    {s : Fin m → ℝ} (hs : ∀ j, |s j| = 1) {x y : H} {η ε' : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hxy : ‖x - y‖ ≤ η) (hη : V / (κ * √m) ≤ η) (hηε : η ≤ ε')
    (hp : ν.real {w | |⟪w, y⟫| ≤ η * (1 + ‖w‖)} ≤ ε') {w : Fin m → H}
    (h0 : |(√m)⁻¹ * ∑ j, κ * s j * relu ⟪w j, x⟫| ≤ ε')
    (h1 : |(m : ℝ)⁻¹ * ∑ j, threshold ⟪w j, y⟫ * ⟪v (w j), y⟫ -
      ∫ w, threshold ⟪w, y⟫ * ⟪v w, y⟫ ∂ν| ≤ ε')
    (h2 : (m : ℝ)⁻¹ * ∑ j, {w | |⟪w, y⟫| ≤ η * (1 + ‖w‖)}.indicator 1 (w j) ≤ 2 * ε') :
    |(√m)⁻¹ * ∑ j, κ * s j * relu ⟪w j + (κ * s j * √m)⁻¹ • v (w j), x⟫ -
      ∫ w, threshold ⟪w, x⟫ * ⟪v w, x⟫ ∂ν| ≤ 8 * (V + 1) * ε' := by
  have hV : 0 ≤ V := (norm_nonneg _).trans (hv 0)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have a1 := abs_transport_network_sub_le hm hκ hs hv hx hxy hη w
  have a2 := abs_integral_feature_sub_le ν hvm hv hx hy hxy hp
  have a3 : |(m : ℝ)⁻¹ * ∑ j, threshold ⟪w j, x⟫ * ⟪v (w j), x⟫ -
      (m : ℝ)⁻¹ * ∑ j, threshold ⟪w j, y⟫ * ⟪v (w j), y⟫| ≤
      V * η + V * ((m : ℝ)⁻¹ * ∑ j, {w | |⟪w, y⟫| ≤ η * (1 + ‖w‖)}.indicator 1 (w j)) := by
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ)⁻¹)]
    calc _ ≤ (m : ℝ)⁻¹ * ∑ j, (V * η +
          V * {w | |⟪w, y⟫| ≤ η * (1 + ‖w‖)}.indicator 1 (w j)) :=
        mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
          abs_threshold_mul_inner_sub_le (hv (w j)) hx hy hxy)) (by positivity)
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_sum]
        field_simp
  have b1 := mul_le_mul_of_nonneg_left h2 hV
  have b2 := mul_le_mul_of_nonneg_left hηε hV
  have hε : 0 ≤ ε' := (abs_nonneg _).trans h0
  have hVε : 0 ≤ V * ε' := mul_nonneg hV hε
  rw [abs_le] at *
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, h0.1, h0.2, h1.1, h1.2]

omit [SecondCountableTopology H] in
/-- If the initial weights avoid three events of small probability, the error bound of
`abs_transport_network_sub_integral_le` holds on `D`. The events are that the network at
initialization is large, and that one of the two averages at a point of the net `t` is far from its
mean. -/
lemma measureReal_transport_network_ge (ν : Measure H) [IsProbabilityMeasure ν] {v : H → H}
    (hvm : Measurable v) {V : ℝ} (hv : ∀ w, ‖v w‖ ≤ V) {m : ℕ} (hm : 0 < m) {κ : ℝ} (hκ : 0 < κ)
    {s : Fin m → ℝ} (hs : ∀ j, |s j| = 1) {η ε' K δ : ℝ} (hη : V / (κ * √m) ≤ η) (hηε : η ≤ ε')
    (hε : 0 < ε') (hκK : κ * K ≤ ε') {D : Set H} (hD1 : ∀ x ∈ D, ‖x‖ ≤ 1)
    (hp : ∀ y ∈ D, ν.real {w | |⟪w, y⟫| ≤ η * (1 + ‖w‖)} ≤ ε') {t : Finset H} (htD : ↑t ⊆ D)
    (ht : ∀ x ∈ D, ∃ y ∈ t, ‖x - y‖ ≤ η)
    (hK : (Measure.pi fun _ : Fin m => ν).real
      {w | ∃ x, ‖x‖ ≤ 1 ∧ K * √m < |∑ j, s j * relu ⟪w j, x⟫|} ≤ δ / 2)
    (hδ : 2 * (#t * ((V + 1) ^ 2 / (m * ε' ^ 2))) ≤ δ / 2) :
    1 - δ ≤ (Measure.pi fun _ : Fin m => ν).real {w | ∀ x ∈ D,
      |(√m)⁻¹ * ∑ j, κ * s j * relu ⟪w j + (κ * s j * √m)⁻¹ • v (w j), x⟫ -
        ∫ w, threshold ⟪w, x⟫ * ⟪v w, x⟫ ∂ν| ≤ 8 * (V + 1) * ε'} := by
  set P := Measure.pi fun _ : Fin m => ν
  have hV : 0 ≤ V := (norm_nonneg _).trans (hv 0)
  have hsq : 0 < √(m : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hm)
  have hmeas (y : H) : MeasurableSet {w : H | |⟪w, y⟫| ≤ η * (1 + ‖w‖)} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have h1 := measureReal_exists_average_ge_le ν hm t (F := fun y w => threshold ⟪w, y⟫ * ⟪v w, y⟫)
    (measurable_threshold_mul_inner hvm) (C := V + 1) (fun y hy w =>
      (abs_threshold_mul_inner_le (hv w) y).trans (by
        linarith [mul_le_of_le_one_right hV (hD1 y (htD hy))])) hε
  have h2 := measureReal_exists_average_ge_le ν hm t
    (F := fun y => {w | |⟪w, y⟫| ≤ η * (1 + ‖w‖)}.indicator 1)
    (fun y => measurable_one.indicator (hmeas y)) (C := V + 1) (fun y _ w => by
      by_cases h : w ∈ {w | |⟪w, y⟫| ≤ η * (1 + ‖w‖)}
      · simp [Set.indicator_of_mem h, hV]
      · rw [Set.indicator_of_notMem h, abs_zero]; positivity) hε
  set G := {w : Fin m → H | ∀ x ∈ D,
    |(√m)⁻¹ * ∑ j, κ * s j * relu ⟪w j + (κ * s j * √m)⁻¹ • v (w j), x⟫ -
      ∫ w, threshold ⟪w, x⟫ * ⟪v w, x⟫ ∂ν| ≤ 8 * (V + 1) * ε'}
  set B0 := {w : Fin m → H | ∃ x, ‖x‖ ≤ 1 ∧ K * √m < |∑ j, s j * relu ⟪w j, x⟫|}
  set B1 := {w : Fin m → H | ∃ y ∈ t, ε' ≤ |(m : ℝ)⁻¹ * ∑ j, threshold ⟪w j, y⟫ * ⟪v (w j), y⟫ -
    ∫ w, threshold ⟪w, y⟫ * ⟪v w, y⟫ ∂ν|}
  set B2 := {w : Fin m → H | ∃ y ∈ t, ε' ≤ |(m : ℝ)⁻¹ * ∑ j,
    {w | |⟪w, y⟫| ≤ η * (1 + ‖w‖)}.indicator (1 : H → ℝ) (w j) -
      ∫ w, {w | |⟪w, y⟫| ≤ η * (1 + ‖w‖)}.indicator (1 : H → ℝ) w ∂ν|}
  have hcover : Set.univ ⊆ G ∪ (B0 ∪ (B1 ∪ B2)) := by
    intro w _
    by_contra hw
    simp only [Set.mem_union, not_or] at hw
    obtain ⟨hG, h0, h1, h2⟩ := hw
    refine hG fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := ht x hx
    have h2y := lt_of_not_ge fun h => h2 ⟨y, hy, h⟩
    rw [integral_indicator_one (hmeas y)] at h2y
    refine abs_transport_network_sub_integral_le ν hvm hv hm hκ hs (hD1 x hx) (hD1 y (htD hy)) hxy
      hη hηε (hp y (htD hy)) ?_ (le_of_not_ge fun h => h1 ⟨y, hy, h⟩) ?_
    · have h0x := le_of_not_gt fun h => h0 ⟨x, hD1 x hx, h⟩
      simp only [mul_assoc, ← mul_sum]
      rw [abs_mul, abs_mul, abs_of_pos hκ, abs_of_pos (inv_pos.2 hsq), inv_mul_le_iff₀ hsq]
      linarith [mul_le_mul_of_nonneg_left h0x hκ.le, mul_le_mul_of_nonneg_right hκK hsq.le]
    · linarith [(abs_lt.1 h2y).2, hp y (htD hy)]
  have hone : 1 ≤ P.real (G ∪ (B0 ∪ (B1 ∪ B2))) := by
    rw [← probReal_univ (μ := P)]
    exact measureReal_mono hcover
  linarith [measureReal_union_le (μ := P) G (B0 ∪ (B1 ∪ B2)),
    measureReal_union_le (μ := P) B0 (B1 ∪ B2), measureReal_union_le (μ := P) B1 B2]

/-- **Networks near initialization approximate transported random features.** Let the weights have a
law `ν` with a second moment, let `v` be measurable with `‖v‖ ≤ V`, and let `D` be a totally bounded
subset of the unit ball such that `|⟪w, y⟫| ≤ η (1 + ‖w‖)` has a small probability for small `η`,
uniformly in `y ∈ D`. Then there is a radius `B` such that for all large widths `m` there are outer
weights `|aⱼ| ≤ 1` with the following property. With probability at least `1 - δ` over the initial
weights `w`, some weights `W` within distance `B` of `w` give a network within `ε` of
`x ↦ E_w[1(⟪w, x⟫ ≥ 0) ⟪v w, x⟫]` on `D`. The radius does not depend on `m`. -/
theorem eventually_exists_network_near_init (ν : Measure H) [IsProbabilityMeasure ν]
    (hν : Integrable (fun w => ‖w‖ ^ 2) ν) {v : H → H} (hvm : Measurable v) {V : ℝ}
    (hv : ∀ w, ‖v w‖ ≤ V) {D : Set H} (hD : TotallyBounded D) (hD1 : ∀ x ∈ D, ‖x‖ ≤ 1)
    (hsmall : ∀ p > 0, ∃ η > 0, ∀ y ∈ D, ν.real {w | |⟪w, y⟫| ≤ η * (1 + ‖w‖)} ≤ p)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ m : ℕ in atTop, ∃ a : Fin m → ℝ, (∀ j, |a j| ≤ 1) ∧
      1 - δ ≤ (Measure.pi fun _ : Fin m => ν).real {w | ∃ W : Fin m → H,
        √(∑ j, ‖W j - w j‖ ^ 2) ≤ B ∧ ∀ x ∈ D, |(√m)⁻¹ * ∑ j, a j * relu ⟪W j, x⟫ -
          ∫ w, threshold ⟪w, x⟫ * ⟪v w, x⟫ ∂ν| ≤ ε} := by
  have hV : 0 ≤ V := (norm_nonneg _).trans (hv 0)
  set ε' := ε / (8 * (V + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hεε' : 8 * (V + 1) * ε' = ε := by rw [hε']; field_simp
  have hM : 0 ≤ ∫ w, ‖w‖ ^ 2 ∂ν := integral_nonneg fun _ => by positivity
  set K := 2 * (∫ w, ‖w‖ ^ 2 ∂ν + 1) / δ with hKdef
  have hK : 0 < K := by positivity
  set κ := min 1 (ε' / K)
  have hκ : 0 < κ := lt_min one_pos (by positivity)
  have hκK : κ * K ≤ ε' := (le_div_iff₀ hK).1 (min_le_right _ _)
  obtain ⟨η₀, hη₀, hη₀D⟩ := hsmall ε' hε'0
  set η := min η₀ ε'
  have hη : 0 < η := lt_min hη₀ hε'0
  have hηD : ∀ y ∈ D, ν.real {w | |⟪w, y⟫| ≤ η * (1 + ‖w‖)} ≤ ε' := fun y hy =>
    (measureReal_mono (Set.ofPred_subset_ofPred.2 fun w hw => hw.trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))).trans (hη₀D y hy)
  obtain ⟨t, htD, htfin, htcov⟩ := Metric.finite_approx_of_totallyBounded hD η hη
  lift t to Finset H using htfin
  have hlim : Tendsto (fun m : ℕ => V / (κ * √(m : ℝ))) atTop (nhds 0) :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      hκ).const_div_atTop V
  have hlim2 : Tendsto (fun m : ℕ => 2 * (#t * ((V + 1) ^ 2 / (m * ε' ^ 2)))) atTop (nhds 0) := by
    have := ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
      (by positivity : 0 < ε' ^ 2)).const_div_atTop ((V + 1) ^ 2)
    simpa using (this.const_mul (#t : ℝ)).const_mul 2
  refine ⟨V / κ, by positivity, ?_⟩
  filter_upwards [hlim.eventually_le_const hη, hlim2.eventually_le_const (half_pos hδ),
    eventually_gt_atTop 0] with m hm1 hm2 hm
  obtain ⟨σ, hσ⟩ := exists_signs_measureReal_relu_sum_le ν hν hm hK
  have hs (j) : |labelSign (σ j)| = 1 := by cases σ j <;> simp
  refine ⟨fun j => κ * labelSign (σ j), fun j => ?_, ?_⟩
  · rw [abs_mul, hs, mul_one, abs_of_pos hκ]
    exact min_le_left _ _
  have hσ' : (∫ w, ‖w‖ ^ 2 ∂ν + 1) / K = δ / 2 := by
    rw [hKdef]
    field_simp
  refine (measureReal_transport_network_ge ν hvm hv hm hκ hs hm1 (min_le_right _ _) hε'0 hκK hD1 hηD
    htD (fun x hx => ?_) (hσ.trans_eq hσ') hm2).trans (measureReal_mono fun w hw =>
      ⟨fun j => w j + (κ * labelSign (σ j) * √m)⁻¹ • v (w j), ?_, fun x hx =>
        (hw x hx).trans_eq hεε'⟩)
  · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (htcov hx)
    exact ⟨y, hy, (mem_ball_iff_norm.1 hxy).le⟩
  · exact sqrt_sum_norm_transport_sub_le hm hκ hs hv w

omit [InnerProductSpace ℝ H] [BorelSpace H] [SecondCountableTopology H] in
/-- If every event `|φ y w| ≤ τ`, `y ∈ D`, has probability at most `C τ`, the events
`|φ y w| ≤ η (1 + ‖w‖)` have a small probability for small `η`, uniformly in `y ∈ D`. -/
lemma exists_pos_forall_measureReal_abs_le_mul_le {ι : Type*} (ν : Measure H)
    [IsProbabilityMeasure ν] (hν : Integrable (fun w => ‖w‖ ^ 2) ν) {D : Set ι} {φ : ι → H → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ y ∈ D, ∀ τ > 0, ν.real {w | |φ y w| ≤ τ} ≤ C * τ) {p : ℝ}
    (hp : 0 < p) : ∃ η > 0, ∀ y ∈ D, ν.real {w | |φ y w| ≤ η * (1 + ‖w‖)} ≤ p := by
  have hA : 0 ≤ ∫ w, ‖w‖ ^ 2 ∂ν := integral_nonneg fun _ => by positivity
  set A := ∫ w, ‖w‖ ^ 2 ∂ν
  set M := √(2 * (A + 1) / p)
  have hM : M ^ 2 = 2 * (A + 1) / p := Real.sq_sqrt (by positivity)
  have hM0 : 0 < M := Real.sqrt_pos.2 (by positivity)
  refine ⟨p / (2 * (C + 1) * (1 + M)), by positivity, fun y hy => ?_⟩
  set η := p / (2 * (C + 1) * (1 + M)) with hη
  have hη0 : 0 < η := by positivity
  have h1 : ν.real {w | |φ y w| ≤ η * (1 + M)} ≤ p / 2 := by
    refine (h y hy _ (by positivity)).trans ?_
    have : C * (η * (1 + M)) = C / (C + 1) * (p / 2) := by rw [hη]; field_simp
    rw [this]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have h2 : ν.real {w | M ^ 2 ≤ ‖w‖ ^ 2} ≤ p / 2 := by
    have := mul_meas_ge_le_integral_of_nonneg (μ := ν) (.of_forall fun w => sq_nonneg ‖w‖) hν
      (M ^ 2)
    rw [← le_div_iff₀' (by positivity), hM] at this
    rw [hM]
    refine this.trans ?_
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hsub : {w | |φ y w| ≤ η * (1 + ‖w‖)} ⊆
      {w | |φ y w| ≤ η * (1 + M)} ∪ {w | M ^ 2 ≤ ‖w‖ ^ 2} := by
    intro w hw
    rcases le_total ‖w‖ M with hwM | hwM
    · exact .inl (le_trans hw (mul_le_mul_of_nonneg_left (by linarith) hη0.le))
    · exact .inr (pow_le_pow_left₀ hM0.le hwM 2)
  linarith [measureReal_mono (μ := ν) hsub,
    measureReal_union_le (μ := ν) {w | |φ y w| ≤ η * (1 + M)} {w | M ^ 2 ≤ ‖w‖ ^ 2}]

end NTK

end
