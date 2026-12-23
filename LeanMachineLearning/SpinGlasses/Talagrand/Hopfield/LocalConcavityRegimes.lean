/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialRate
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.MulExpNegBound
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalConcavity

/-!
# The two regimes of Theorem 4.2.2

Talagrand, Section 4.2, proof of Theorem 4.2.2, for patterns with first pattern `k₀` equal to one.
Write `ψ_κ z = ∑ i, log cosh (β ⟪η i, z⟫ + h) - (β N / 2) ‖z‖ ^ 2 + κ N ‖z‖ ^ 2` for the smoothed
log-weight with the quadratic correction.

* `SpinGlasses.measureReal_not_concaveOn_closedBall_le_of_large_beta`: for large `β` the weights of
  the rows with `|⟪η i, w⟫| < m / 2` are exponentially small (4.43).
* `SpinGlasses.measureReal_not_concaveOn_closedBall_le_of_moderate_beta`: for `β ≤ β₀` the weights
  are at most `1 - m² + 2 β c m²` on the rows with `|⟪η i, w⟫| < c m` (4.46), using
  `1 - β (1 - m²) ≥ 2 m² / 3` (4.38).
* `SpinGlasses.exists_const_not_concaveOn_closedBall_le`: **Theorem 4.2.2**, the two regimes
  combined with `β₀ = max 2 (64 / m₂²)`, universal `L`, `κ'` independent of `h`, and `K` from
  `Real.exists_mul_exp_neg_div_ge_add`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace SpinGlasses

/-- **Theorem 4.2.2 for large `β`.** Let `m₂ > 0` be a root of `m = tanh (2 m)`. If
`β ≥ 64 / m₂ ^ 2` (which forces `β ≥ 64`), `h ≥ 0`, `m > 0` is a root of `m = tanh (β m + h)` and
`M ≤ N / (819200 β)`, then `ψ_{β/4}` fails to be concave on the closed ball of radius
`m / (2000 (1 + log β))` around `m e_{k₀}` with probability at most
`204800 exp (-N / 204800) + 4 exp (-N / (3204 β))`. -/
theorem measureReal_not_concaveOn_closedBall_le_of_large_beta {Ω ι κ : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ]
    [DecidableEq κ] (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    {β h m m₂ : ℝ} (hm₂ : 0 < m₂) (hroot₂ : Real.tanh (2 * m₂ + 0) = m₂)
    (hβ : 64 / m₂ ^ 2 ≤ β) (hh : 0 ≤ h) (hm : 0 < m)
    (hroot : Real.tanh (β * m + h) = m)
    (hload : (Fintype.card κ : ℝ) ≤ Fintype.card ι / (819200 * β)) :
    P.real {ω | ¬ ConcaveOn ℝ
        (Metric.closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) (m / (2000 * (1 + Real.log β))))
        fun z : EuclideanSpace ℝ κ =>
          ∑ i, Real.log (Real.cosh (β * ⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) :
              EuclideanSpace ℝ κ), z⟫ + h)) - β * Fintype.card ι / 2 * ‖z‖ ^ 2 +
            β / 4 * Fintype.card ι * ‖z‖ ^ 2} ≤
      204800 * Real.exp (-((Fintype.card ι : ℝ) / 204800)) +
        4 * Real.exp (-((Fintype.card ι : ℝ) / (3204 * β))) := by
  have hm₂1 : m₂ < 1 := hroot₂ ▸ Real.tanh_lt_one _
  have hβ2 : 2 ≤ β := by
    have : 64 ≤ 64 / m₂ ^ 2 :=
      (le_div_iff₀ (by positivity)).2 (by nlinarith [mul_pos hm₂ hm₂])
    linarith
  have hβ0 : 0 < β := by linarith
  have h3204 : (0 : ℝ) < 3204 * β := by positivity
  have hsq : Real.sqrt (3204 * β) ^ 2 = 3204 * β := Real.sq_sqrt h3204.le
  have hsqpos : 0 < Real.sqrt (3204 * β) := Real.sqrt_pos.2 h3204
  set a : ℝ := 1 / Real.sqrt (3204 * β) with ha
  have ha0 : 0 < a := by positivity
  have ha2 : a ^ 2 = 1 / (3204 * β) := by rw [ha, div_pow, hsq, one_pow]
  have ha1 : a < 1 := by
    rw [ha, div_lt_one hsqpos]; nlinarith
  have hmm₂ : m₂ ≤ m := Real.le_of_tanh_root_of_le (β := 2) (β' := β) (h := 0) (h' := h)
    hβ2 le_rfl hh hm₂ hm hroot₂ hroot
  have hexp : 32 * β * Real.exp (-(β * m₂)) ≤ 1 :=
    Real.thirty_two_mul_mul_exp_neg_le_one hm₂ ((div_le_iff₀ (by positivity)).1 hβ)
  -- the constant `b` and the radius
  have hlogβ : 0 ≤ Real.log β := Real.log_nonneg (by linarith)
  have hlog3204 : Real.log 3204 ≤ 9 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    calc (3204 : ℝ) ≤ 2.7 ^ 9 := by norm_num
      _ ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) h1.le 9
      _ = Real.exp 9 := by rw [← Real.exp_natCast_mul]; norm_num
  have hy : Real.log (2 / a) = Real.log 2 + (Real.log 3204 + Real.log β) / 2 := by
    rw [ha, div_div_eq_mul_div, div_one, Real.log_mul (by norm_num) hsqpos.ne',
      Real.log_sqrt h3204.le, Real.log_mul (by norm_num) hβ0.ne']
  have hy1 : 1 ≤ Real.log (2 / a) := by
    rw [hy]
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≤ 3204)]
  have hyle : Real.log (2 / a) ≤ 6 + Real.log β / 2 := by
    rw [hy]; linarith [Real.log_two_lt_d9]
  have hb : 100 * Real.sqrt (Real.log (2 / a)) ≤ 1000 * (1 + Real.log β) := by
    have : Real.sqrt (Real.log (2 / a)) ≤ Real.log (2 / a) :=
      Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    linarith
  have hbr : 100 * Real.sqrt (Real.log (2 / a)) * (m / (2000 * (1 + Real.log β))) ≤ m / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hb hm.le]
  have hbridge := measureReal_not_concaveOn_closedBall_le k₀ hpiv hind hlaw (β := β) (h := h)
    (m := m) (d := 4 * Real.exp (-(β * m₂))) (e' := 1) (s := m / 2)
    (b := 100 * Real.sqrt (Real.log (2 / a))) (ρ := 1) (a := a) (κ' := β / 4)
    (r := m / (2000 * (1 + Real.log β))) (by positivity) hbr
    (fun x hx => ?_) (fun x => ?_) (by positivity) zero_le_one one_pos le_rfl ha0 ha1 le_rfl
    ?_ ?_ ?_
  · refine hbridge.trans_eq ?_
    simp only [ha2, one_pow, div_one, mul_one, mul_one_div]
  · have hy : β * m / 2 ≤ β * (m + x) + h := by
      have := (abs_lt.1 hx).1
      nlinarith
    refine (Real.one_sub_tanh_sq_le_four_mul_exp_neg _).trans ?_
    have : β * m₂ ≤ 2 * (β * (m + x) + h) := by linarith [mul_le_mul_of_nonneg_left hmm₂ hβ0.le]
    have := Real.exp_le_exp.2 (show -(2 * (β * (m + x) + h)) ≤ -(β * m₂) by linarith)
    linarith
  · have := Real.exp_pos (-(β * m₂))
    linarith [sq_nonneg (Real.tanh (β * (m + x) + h))]
  · rw [ha2]
    have h8 : 8 * β ^ 2 * Real.exp (-(β * m₂)) ≤ β / 4 := by
      linarith [mul_le_mul_of_nonneg_left hexp hβ0.le]
    have hN : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have : β ^ 2 * (4 * Real.exp (-(β * m₂)) * (1 + 1) * Fintype.card ι +
        1 * (801 * (Fintype.card ι * (1 / (3204 * β))))) =
        (8 * β ^ 2 * Real.exp (-(β * m₂)) + β / 4) * Fintype.card ι := by
      field_simp; ring
    rw [this]
    linarith [mul_le_mul_of_nonneg_right h8 hN]
  · have : (Fintype.card ι : ℝ) / (819200 * β) ≤ 1 ^ 2 / 819200 * Fintype.card ι := by
      rw [one_pow, div_mul_eq_mul_div, one_mul]
      gcongr
      linarith
    exact hload.trans this
  · have : (Fintype.card ι : ℝ) / (819200 * β) ≤ Fintype.card ι * a ^ 2 := by
      rw [ha2, mul_one_div]
      gcongr
      norm_num
    exact hload.trans this

/-- **Scalar estimate behind Theorem 4.2.2 for moderate `β`.** If `0 < β ≤ β₀`, `m` is a root of
`m = tanh (β m + h)`, and `t = 1 / β₀`, then with `d = 1 - m² + 2 β c m²`, `c = t² / 24`,
`ρ = m² t / 12` and `a² = t / 9612` one has
`β² (d (1 + ρ) + m² (801 a²)) ≤ β - 5 β m² / 12`. -/
theorem sq_mul_add_le_of_moderate_beta {β β₀ h m a : ℝ} (hβ : 0 < β) (hββ₀ : β ≤ β₀)
    (hβ₀ : 1 ≤ β₀) (hh : 0 ≤ h) (hm : 0 < m)
    (hroot : Real.tanh (β * m + h) = m) (ha2 : a ^ 2 = 1 / (9612 * β₀)) :
    β ^ 2 * ((1 - m ^ 2 + 2 * β * (1 / (24 * β₀ ^ 2)) * m ^ 2) * (1 + m ^ 2 / (12 * β₀)) +
      m ^ 2 * (801 * a ^ 2)) ≤ β - 5 * β * m ^ 2 / 12 := by
  have hβ₀0 : 0 < β₀ := by linarith
  have h23 := Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ hh hm hroot
  -- `u = β / β₀ ≤ 1`
  obtain ⟨u, hu0, hu1, hu⟩ : ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ β = u * β₀ :=
    ⟨β / β₀, by positivity, (div_le_one hβ₀0).2 hββ₀, by field_simp⟩
  subst hu
  have hd : u * β₀ * (1 - m ^ 2 + 2 * (u * β₀) * (1 / (24 * β₀ ^ 2)) * m ^ 2) ≤
      1 - 7 * m ^ 2 / 12 := by
    have : 2 * (u * β₀) * (1 / (24 * β₀ ^ 2)) * m ^ 2 * (u * β₀) = u ^ 2 * m ^ 2 / 12 := by
      field_simp; ring
    nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.2 (pow_le_one₀ hu0 hu1 (n := 2)))]
  have hρ : m ^ 2 / (12 * β₀) ≤ m ^ 2 / 12 := by
    gcongr; linarith
  have hρ0 : 0 ≤ m ^ 2 / (12 * β₀) := by positivity
  have hB : 1 - 7 * m ^ 2 / 12 ≤ 1 := by nlinarith [sq_nonneg m]
  have ha : 801 * a ^ 2 = 801 / (9612 * β₀) := by rw [ha2]; ring
  have hsel : (u * β₀) ^ 2 * (m ^ 2 * (801 * a ^ 2)) ≤ u * β₀ * (m ^ 2 / 12) := by
    rw [ha]
    have : (u * β₀) ^ 2 * (m ^ 2 * (801 / (9612 * β₀))) = u ^ 2 * β₀ * m ^ 2 / 12 := by
      field_simp; ring
    rw [this]
    nlinarith [mul_nonneg (mul_nonneg hβ₀0.le (sq_nonneg m)) (sub_nonneg.2 hu1), mul_nonneg
      (mul_nonneg hβ₀0.le (sq_nonneg m)) (mul_nonneg hu0 (sub_nonneg.2 hu1))]
  have hβ0 : 0 < u * β₀ := by linarith
  calc (u * β₀) ^ 2 * ((1 - m ^ 2 + 2 * (u * β₀) * (1 / (24 * β₀ ^ 2)) * m ^ 2) *
          (1 + m ^ 2 / (12 * β₀)) + m ^ 2 * (801 * a ^ 2))
      = (u * β₀) * ((u * β₀) * (1 - m ^ 2 + 2 * (u * β₀) * (1 / (24 * β₀ ^ 2)) * m ^ 2)) *
          (1 + m ^ 2 / (12 * β₀)) + (u * β₀) ^ 2 * (m ^ 2 * (801 * a ^ 2)) := by ring
    _ ≤ (u * β₀) * (1 - 7 * m ^ 2 / 12) * (1 + m ^ 2 / (12 * β₀)) +
          u * β₀ * (m ^ 2 / 12) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hβ0.le)
          (by positivity)) hsel
    _ = (u * β₀) * ((1 - 7 * m ^ 2 / 12) * (1 + m ^ 2 / (12 * β₀))) +
          u * β₀ * (m ^ 2 / 12) := by ring
    _ ≤ (u * β₀) * (1 - 7 * m ^ 2 / 12 + m ^ 2 / 12) + u * β₀ * (m ^ 2 / 12) :=
        add_le_add_left (mul_le_mul_of_nonneg_left
          (by nlinarith [mul_nonneg (sub_nonneg.2 hB) hρ0]) hβ0.le) _
    _ = u * β₀ - 5 * (u * β₀) * m ^ 2 / 12 := by ring
    _ ≤ _ := le_rfl

/-- **Theorem 4.2.2 for moderate `β`.** Let `0 < β ≤ β₀` with `β₀ ≥ 1`, `h ≥ 0`, `m > 0` a root of
`m = tanh (β m + h)` and `m₀ > 0` a root of `m₀ = tanh (β m₀)`. Let `a > 0` satisfy
`a² = 1 / (9612 β₀)` and `b ≥ 100 √(log (2 / a))`. If `b r ≤ m / (24 β₀²)` and
`M ≤ m⁴ N / (144 · 819200 β₀²)`, then `ψ_κ` with `κ = 5 β m₀² / 24` fails to be concave on the
closed ball of radius `r` around `m e_{k₀}` with probability at most
`(204800 / ρ²) exp (-N ρ² / 204800) + 4 exp (-N a²)`, where `ρ = m² / (12 β₀)`. -/
theorem measureReal_not_concaveOn_closedBall_le_of_moderate_beta {Ω ι κ : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ]
    [DecidableEq κ] (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    {β β₀ h m m₀ a b r : ℝ} (hβ : 0 < β) (hββ₀ : β ≤ β₀) (hβ₀ : 1 ≤ β₀) (hh : 0 ≤ h)
    (hm : 0 < m) (hroot : Real.tanh (β * m + h) = m) (hm₀ : 0 < m₀)
    (hroot₀ : Real.tanh (β * m₀ + 0) = m₀) (ha0 : 0 < a) (ha2 : a ^ 2 = 1 / (9612 * β₀))
    (hb : 100 * Real.sqrt (Real.log (2 / a)) ≤ b) (hbr : b * r ≤ m / (24 * β₀ ^ 2))
    (hload : (Fintype.card κ : ℝ) ≤ m ^ 4 / (144 * 819200 * β₀ ^ 2) * Fintype.card ι) :
    P.real {ω | ¬ ConcaveOn ℝ (Metric.closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) r)
        fun z : EuclideanSpace ℝ κ =>
          ∑ i, Real.log (Real.cosh (β * ⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) :
              EuclideanSpace ℝ κ), z⟫ + h)) - β * Fintype.card ι / 2 * ‖z‖ ^ 2 +
            5 * β * m₀ ^ 2 / 24 * Fintype.card ι * ‖z‖ ^ 2} ≤
      204800 / (m ^ 2 / (12 * β₀)) ^ 2 *
          Real.exp (-((Fintype.card ι : ℝ) * (m ^ 2 / (12 * β₀)) ^ 2 / 204800)) +
        4 * Real.exp (-(Fintype.card ι * a ^ 2)) := by
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have hmm₀ : m₀ ≤ m := Real.le_of_tanh_root_of_le le_rfl le_rfl hh hm₀ hm hroot₀ hroot
  have hρ0 : 0 < m ^ 2 / (12 * β₀) := by positivity
  have hρ1 : m ^ 2 / (12 * β₀) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : m ^ 2 ≤ 1 := pow_le_one₀ hm.le hm1.le
    linarith
  have hc1 : 1 / (24 * β₀ ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : 1 ≤ β₀ ^ 2 := one_le_pow₀ hβ₀
    linarith
  have hc0 : 0 < 1 / (24 * β₀ ^ 2) := by positivity
  have hN : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hm4 : m ^ 4 ≤ 1 := pow_le_one₀ hm.le hm1.le
  have ha1 : a < 1 := by
    have : a ^ 2 < 1 := by
      rw [ha2, div_lt_one (by positivity)]; linarith
    exact (pow_lt_one_iff_of_nonneg ha0.le two_ne_zero).1 this
  refine measureReal_not_concaveOn_closedBall_le k₀ hpiv hind hlaw (β := β) (h := h) (m := m)
    (d := 1 - m ^ 2 + 2 * β * (1 / (24 * β₀ ^ 2)) * m ^ 2) (e' := m ^ 2)
    (s := 1 / (24 * β₀ ^ 2) * m) (b := b) (ρ := m ^ 2 / (12 * β₀)) (a := a)
    (κ' := 5 * β * m₀ ^ 2 / 24) (r := r) (by positivity) (hbr.trans_eq (by ring))
    (fun x hx => ?_) (fun x => ?_)
    (by linarith [mul_pos (mul_pos hβ hc0) (sq_pos_of_pos hm), pow_le_one₀ (n := 2) hm.le hm1.le])
    (sq_nonneg m) hρ0 hρ1 ha0 ha1 hb
    ?_ ?_ ?_
  · exact Real.one_sub_tanh_sq_le_of_abs_lt hβ hh hm hroot hc1 hx
  · have := sq_nonneg (Real.tanh (β * (m + x) + h))
    linarith [mul_pos (mul_pos hβ hc0) (sq_pos_of_pos hm)]
  · have key := sq_mul_add_le_of_moderate_beta hβ hββ₀ hβ₀ hh hm hroot ha2
    have hκ : 5 * β * m₀ ^ 2 / 24 ≤ 5 * β * m ^ 2 / 24 := by
      gcongr
    have h1 : β ^ 2 * ((1 - m ^ 2 + 2 * β * (1 / (24 * β₀ ^ 2)) * m ^ 2) *
        (1 + m ^ 2 / (12 * β₀)) * Fintype.card ι +
        m ^ 2 * (801 * (Fintype.card ι * a ^ 2))) =
        (β ^ 2 * ((1 - m ^ 2 + 2 * β * (1 / (24 * β₀ ^ 2)) * m ^ 2) *
          (1 + m ^ 2 / (12 * β₀)) + m ^ 2 * (801 * a ^ 2))) * Fintype.card ι := by ring
    rw [h1]
    linarith [mul_le_mul_of_nonneg_right key hN, mul_le_mul_of_nonneg_left hκ hN]
  · refine hload.trans (le_of_eq ?_)
    congr 1
    field_simp
    ring
  · have : m ^ 4 / (144 * 819200 * β₀ ^ 2) ≤ a ^ 2 := by
      rw [ha2, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hm4 (by positivity : (0 : ℝ) ≤ 9612 * β₀),
        le_self_pow₀ hβ₀ two_ne_zero]
    exact hload.trans ((mul_le_mul_of_nonneg_right this hN).trans_eq (mul_comm _ _))

/-- A random function that is concave on a set `s` is concave on every convex subset `s' ⊆ s`;
hence the probability of non-concavity decreases when the set shrinks. -/
theorem measureReal_not_concaveOn_mono {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] [AddCommMonoid E] [Module ℝ E] {s s' : Set E} (hs' : Convex ℝ s')
    (hss' : s' ⊆ s) (f : Ω → E → ℝ) :
    P.real {ω | ¬ ConcaveOn ℝ s' (f ω)} ≤ P.real {ω | ¬ ConcaveOn ℝ s (f ω)} :=
  measureReal_mono fun _ hω hconc => hω (hconc.subset hss' hs')

universe u v w

/-- **Theorem 4.2.2 (local concavity of the Hopfield log-weight, `β > 1`).** There is `L > 0`
such that for every `β > 1` there is `κ' > 0` (independent of the field `h`) such that, for every
`h ≥ 0` and every root `m > 0` of `m = tanh (β m + h)`, there is `K > 0` with the following
property. For patterns `ζ` with first pattern `k₀` equal to one and the other entries independent
uniform signs, `N` and `M` numbers of rows and columns with `M ≤ m⁴ N / (L β)`, the function
`z ↦ ∑ i, log cosh (β ⟪η i, z⟫ + h) - (β N / 2) ‖z‖² + κ' N ‖z‖²` fails to be concave on the closed
ball of radius `m / (L (1 + log β))` around `m e_{k₀}` with probability at most
`K exp (-N / K)`. -/
theorem exists_const_not_concaveOn_closedBall_le : ∃ L : ℝ, 0 < L ∧ ∀ β : ℝ, 1 < β →
    ∃ κ' : ℝ, 0 < κ' ∧ ∀ h m : ℝ, 0 ≤ h → 0 < m → Real.tanh (β * m + h) = m →
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ι : Type v) (κ : Type w) [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      (ζ : ι × κ → Ω → ℤˣ), (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      P.real {ω | ¬ ConcaveOn ℝ
          (Metric.closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) (m / (L * (1 + Real.log β))))
          fun z : EuclideanSpace ℝ κ =>
            ∑ i, Real.log (Real.cosh (β * ⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) :
                EuclideanSpace ℝ κ), z⟫ + h)) - β * Fintype.card ι / 2 * ‖z‖ ^ 2 +
              κ' * Fintype.card ι * ‖z‖ ^ 2} ≤ K * Real.exp (-((Fintype.card ι : ℝ) / K)) := by
  obtain ⟨m₂, hm₂, -, hroot₂⟩ := Real.exists_pos_tanh_mul_add_eq_self (β := 2) (h := 0)
    (Or.inr ⟨rfl, by norm_num⟩)
  have hroot₂' : Real.tanh (2 * m₂ + 0) = m₂ := hroot₂
  set β₀ : ℝ := max 2 (64 / m₂ ^ 2) with hβ₀def
  have hβ₀2 : 2 ≤ β₀ := le_max_left _ _
  obtain ⟨a, ha0, ha2⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = 1 / (9612 * β₀) :=
    ⟨Real.sqrt (1 / (9612 * β₀)), Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
  set b : ℝ := 100 * Real.sqrt (Real.log (2 / a)) with hbdef
  have hb0 : 0 ≤ b := by positivity
  set L : ℝ := 144 * 819200 * β₀ ^ 2 + 24 * β₀ ^ 2 * b with hLdef
  have hL1 : 144 * 819200 * β₀ ^ 2 ≤ L := by
    have : 0 ≤ 24 * β₀ ^ 2 * b := by positivity
    linarith
  have hL2 : 24 * β₀ ^ 2 * b ≤ L := by
    have : 0 ≤ 144 * 819200 * β₀ ^ 2 := by positivity
    linarith
  have hL0 : 819200 ≤ L := hL1.trans' (by nlinarith)
  refine ⟨L, by linarith, fun β hβ => ?_⟩
  have hβ0 : 0 < β := by linarith
  have hlog : 0 ≤ Real.log β := Real.log_nonneg hβ.le
  by_cases hlarge : β₀ ≤ β
  · -- large `β`
    refine ⟨β / 4, by positivity, fun h m hh hm hroot => ?_⟩
    obtain ⟨K, hK0, hK⟩ := Real.exists_mul_exp_neg_div_ge_add (C₁ := 204800) (C₂ := 4)
      (θ₁ := 1 / 204800) (θ₂ := 1 / (3204 * β)) (by norm_num) (by norm_num) (by norm_num)
      (by positivity)
    refine ⟨K, hK0, fun Ω _ P _ ι κ _ _ _ k₀ ζ hpiv hind hlaw hload => ?_⟩
    have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
    have hβ64 : 64 / m₂ ^ 2 ≤ β := (le_max_right _ _).trans hlarge
    refine (measureReal_not_concaveOn_mono (convex_closedBall _ _)
      (Metric.closedBall_subset_closedBall (ε₁ := m / (L * (1 + Real.log β)))
        (ε₂ := m / (2000 * (1 + Real.log β))) ?_) _).trans ?_
    · gcongr
      linarith
    refine (measureReal_not_concaveOn_closedBall_le_of_large_beta k₀ hpiv hind hlaw hm₂ hroot₂'
      hβ64 hh hm hroot ?_).trans ?_
    · refine hload.trans ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : m ^ 4 ≤ 1 := pow_le_one₀ hm.le hm1.le
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι), mul_nonneg hβ0.le
        (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
    · have := hK (Fintype.card ι) (Nat.cast_nonneg _)
      simpa only [div_eq_mul_one_div (Fintype.card ι : ℝ)] using this
  · -- moderate `β`
    rw [not_le] at hlarge
    obtain ⟨m₀, hm₀, -, hroot₀⟩ := Real.exists_pos_tanh_mul_add_eq_self (β := β) (h := 0)
      (Or.inr ⟨rfl, hβ⟩)
    have hroot₀' : Real.tanh (β * m₀ + 0) = m₀ := hroot₀
    refine ⟨5 * β * m₀ ^ 2 / 24, by positivity, fun h m hh hm hroot => ?_⟩
    obtain ⟨K, hK0, hK⟩ := Real.exists_mul_exp_neg_div_ge_add
      (C₁ := 204800 / (m ^ 2 / (12 * β₀)) ^ 2) (C₂ := 4) (θ₁ := (m ^ 2 / (12 * β₀)) ^ 2 / 204800)
      (θ₂ := a ^ 2) (by positivity) (by norm_num) (by positivity) (by positivity)
    refine ⟨K, hK0, fun Ω _ P _ ι κ _ _ _ k₀ ζ hpiv hind hlaw hload => ?_⟩
    have hLβ : 144 * 819200 * β₀ ^ 2 ≤ L * β := by nlinarith
    refine (measureReal_not_concaveOn_closedBall_le_of_moderate_beta k₀ hpiv hind hlaw hβ0
      hlarge.le (by linarith) hh hm hroot hm₀ hroot₀' ha0 ha2 (b := b)
      (r := m / (L * (1 + Real.log β))) le_rfl ?_ ?_).trans ?_
    · rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hL2 hm.le, mul_nonneg hb0 hm.le,
        mul_nonneg (mul_nonneg hb0 hm.le) hlog]
    · refine hload.trans ?_
      gcongr
    · have := hK (Fintype.card ι) (Nat.cast_nonneg _)
      simpa only [mul_div_assoc] using this

end SpinGlasses
