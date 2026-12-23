/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LipschitzBounds
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ExpMoment
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MulAddBound
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.AveragedOverlaps
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ExternalFieldSelection
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ReplicaSymmetricSolution
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.NoiseEquationsRate
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ReplicaSymmetricRate

/-!
# Convergence of the overlaps of the Hopfield model to the replica-symmetric solution

Under the hypotheses of Sections 4.5 and 4.6 of Talagrand's book (`β > 1`, `h > 0`,
`m = tanh (β m + h) > 0` and `M ≤ m⁴ N / (L β)`), the magnetization `μ_N`, the overlap `q_N` and the
noise overlap `r_N` satisfy the replica-symmetric equations with error `K / N`
(`exists_const_abs_mean_sub_integral_tanh_le`, `exists_const_abs_noise_equations_le`). Those
equations have exactly one solution near
`(m², m)`, and the solution is stable, so `(μ_N, q_N, r_N)` is close to the solution as soon as it
lies in the rectangle where the map contracts. Theorem 4.4.4 of the book puts it there for large
`N`.

## Main results

* `SpinGlasses.IsHopfieldRSContraction.exists_const_abs_sub_le`: an approximate solution of the
  equations is close to the exact one.
* `SpinGlasses.exists_const_abs_magnetization_sub_le_and_noise_le`: the first localization of the
  averages.
* `SpinGlasses.exists_const_abs_overlap_sub_replicaSymmetric_le`: `(μ_N, q_N, r_N)` is within
  `K / N` of the solution at load `M / N`.
* `SpinGlasses.exists_const_tendsto_overlap_replicaSymmetric`: the limit when `N → ∞` and
  `M / N → α`.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Sections 4.4-4.6.
* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Section 10.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped Topology

namespace SpinGlasses

universe u v w

/-- If `r (1 - β (1 - q))² = α q` and `q = Q` hold up to `ε`, then
`r = α Q / (1 - β (1 - Q))²` holds up to a multiple of `ε`. -/
private theorem abs_sub_mul_div_sq_le {α β q r Q D₁ ε : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ : 0 ≤ β) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hq : |q| ≤ 1) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1)
    (hD₁ : 0 < D₁) (hD : D₁ ≤ 1 - β * (1 - Q)) (h1 : |q - Q| ≤ ε)
    (h2 : |r * (1 - β * (1 - q)) ^ 2 - α * q| ≤ ε) :
    |r - α * Q / (1 - β * (1 - Q)) ^ 2| ≤ (2 + 2 * β + 4 * β ^ 2) / D₁ ^ 2 * ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans h1
  set D := 1 - β * (1 - Q) with hDdef
  have hDpos : 0 < D := hD₁.trans_le hD
  have hq' := abs_le.1 hq
  have hsum : |(1 - β * (1 - q)) + D| ≤ 2 + 4 * β := by
    have e1 : β * (1 - q) ≤ β * 2 := by gcongr; linarith
    have e2 : 0 ≤ β * (1 - q) := mul_nonneg hβ (by linarith)
    have e3 : β * (1 - Q) ≤ β * 1 := by gcongr; linarith
    have e4 : 0 ≤ β * (1 - Q) := mul_nonneg hβ (by linarith)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h3 : |r * D ^ 2 - α * Q| ≤ (2 + 2 * β + 4 * β ^ 2) * ε := by
    have hid : r * D ^ 2 - α * Q = (r * (1 - β * (1 - q)) ^ 2 - α * q) +
        α * (q - Q) - r * (β * (q - Q)) * ((1 - β * (1 - q)) + D) := by
      rw [hDdef]
      ring
    rw [hid]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hr, abs_of_nonneg hβ]
    calc _ ≤ ε + 1 * ε + 1 * (β * ε) * (2 + 4 * β) := by gcongr
      _ = _ := by ring
  have hid : r - α * Q / D ^ 2 = (r * D ^ 2 - α * Q) / D ^ 2 := by field_simp
  rw [hid, abs_div, abs_of_pos (by positivity : 0 < D ^ 2)]
  calc _ ≤ (2 + 2 * β + 4 * β ^ 2) * ε / D₁ ^ 2 := by gcongr
    _ = _ := by ring

/-- The means of `tanh` and of `tanh²` of a Gaussian field are Lipschitz in the variance. -/
private theorem exists_const_abs_integral_tanh_pow_sqrt_sub_le :
    ∃ K : ℝ, 0 < K ∧ ∀ j, (j = 1 ∨ j = 2) → ∀ {β a r r' : ℝ}, 0 ≤ β → 0 ≤ r → 0 ≤ r' →
      |∫ z, Real.tanh (β * √r' * z + a) ^ j ∂gaussianReal 0 1 -
        ∫ z, Real.tanh (β * √r * z + a) ^ j ∂gaussianReal 0 1| ≤ K * β ^ 2 * |r' - r| := by
  obtain ⟨K, hK, H⟩ := Real.exists_const_forall_iteratedDeriv_tanh_pow_le 2
  refine ⟨K / 2, by positivity, fun j hj {β a r r'} hβ hr hr' => ?_⟩
  have h := abs_integral_comp_sqrt_sub_le (H j hj).1 (H j hj).2 a
    (mul_nonneg (sq_nonneg β) hr) (mul_nonneg (sq_nonneg β) hr')
  have e : ∀ x z : ℝ, a + √(β ^ 2 * x) * z = β * √x * z + a := fun x z => by
    rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ, add_comm]
  simp only [e] at h
  refine h.trans_eq ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg β)]
  ring

/-- `𝔼 tanh²` is `2 β + 2 τ`-Lipschitz on the rectangle of the replica-symmetric map. -/
private theorem abs_overlap_sub_overlap_le {β h τ : ℝ} (hβ : 0 ≤ β) {p p' : ℝ × ℝ}
    (hp : p.2 ∈ Icc 0 τ) (hp' : p'.2 ∈ Icc 0 τ) :
    |∫ z, Real.tanh (p'.2 * z + (β * p'.1 + h)) ^ 2 ∂gaussianReal 0 1 -
      ∫ z, Real.tanh (p.2 * z + (β * p.1 + h)) ^ 2 ∂gaussianReal 0 1| ≤
      (2 * β + 2 * τ) * dist p' p := by
  have h1 := (abs_integral_tanh_pow_mul_add_gaussianReal_sub_le (a := β * p.1 + h)
    (a' := β * p'.1 + h) hp hp').2
  have hτ : 0 ≤ τ := hp.1.trans hp.2
  have e1 : |β * p'.1 + h - (β * p.1 + h)| ≤ β * dist p' p := by
    rw [show β * p'.1 + h - (β * p.1 + h) = β * (p'.1 - p.1) by ring, abs_mul, abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hβ
  have e2 : |p'.2 - p.2| ≤ dist p' p := le_max_right _ _
  calc _ ≤ _ := h1
    _ ≤ 2 * (β * dist p' p) + 2 * τ * dist p' p := by gcongr
    _ = _ := by ring

/-- A point `(μ', β √r')` of the rectangle at distance at most `x` from the solution, together with
`q'` within `ε` of its overlap, is close to the solution in the coordinates `μ`, `q`, `r`. -/
private theorem abs_sub_le_of_dist_le {α β h m τ μ q r μ' q' r' x ε : ℝ} (hβ : 1 < β)
    (hτβ : τ ≤ β) (hα : 0 ≤ α) (hC : IsHopfieldRSContraction α β h m τ)
    (hS : IsHopfieldRSSolution α β h m μ q r) (hr' : 0 ≤ r')
    (hp : (μ', β * √r') ∈ Icc (m - m / 40, 0) (m + m / 40, τ))
    (e2 : |q' - ∫ z, Real.tanh (β * √r' * z + (β * μ' + h)) ^ 2 ∂gaussianReal 0 1| ≤ ε)
    (hd : dist (μ', β * √r') (μ, β * √r) ≤ x) :
    |μ' - μ| ≤ x ∧ |q' - q| ≤ ε + 4 * β * x ∧ |r' - r| ≤ 2 * x := by
  have hβ0 : 0 < β := by linarith
  have hx : 0 ≤ x := dist_nonneg.trans hd
  obtain ⟨hp₀, -⟩ := hC.isFixedPt_of_isHopfieldRSSolution hβ0.le hS
  have hsr {y : ℝ} (hy : β * √y ≤ τ) : √y ≤ 1 := by
    by_contra! h1
    linarith [mul_lt_mul_of_pos_left h1 hβ0]
  refine ⟨(le_max_left _ _).trans hd, ?_, ?_⟩
  · have h1 := abs_overlap_sub_overlap_le (h := h) hβ0.le (p := (μ, β * √r))
      (p' := (μ', β * √r')) ⟨hp₀.1.2, hp₀.2.2⟩ ⟨hp.1.2, hp.2.2⟩
    simp only [hS.overlap_eq] at h1
    have h2 : (2 * β + 2 * τ) * dist (μ', β * √r') (μ, β * √r) ≤ 4 * β * x :=
      mul_le_mul (by linarith) hd dist_nonneg (by positivity)
    linarith [abs_sub_le q' (∫ z, Real.tanh (β * √r' * z + (β * μ' + h)) ^ 2 ∂gaussianReal 0 1) q]
  · have h1 : |β * √r' - β * √r| ≤ x := (le_max_right _ _).trans hd
    rw [← mul_sub, abs_mul, abs_of_pos hβ0] at h1
    have h2 : |√r' - √r| ≤ β * |√r' - √r| := le_mul_of_one_le_left (abs_nonneg _) hβ.le
    have h3 : r' - r = (√r' - √r) * (√r' + √r) := by
      linear_combination -(Real.sq_sqrt hr') + Real.sq_sqrt (hS.variance_nonneg hα)
    rw [h3, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √r' + √r)]
    calc _ ≤ x * (1 + 1) := by
          gcongr
          exacts [h2.trans h1, hsr hp.2.2, hsr hp₀.2.2]
      _ = _ := by ring

/-- The overlap of a point of the rectangle is between `(m / 2)²` and `1`, and the denominator of
the third replica-symmetric equation is bounded below. -/
private theorem IsHopfieldRSContraction.overlap_mem_and_le {α β h m τ : ℝ} (hβ : 1 < β)
    (hC : IsHopfieldRSContraction α β h m τ) {p : ℝ × ℝ}
    (hp : p ∈ Icc (m - m / 40, 0) (m + m / 40, τ)) :
    (m / 2) ^ 2 ≤ ∫ z, Real.tanh (p.2 * z + (β * p.1 + h)) ^ 2 ∂gaussianReal 0 1 ∧
      ∫ z, Real.tanh (p.2 * z + (β * p.1 + h)) ^ 2 ∂gaussianReal 0 1 ≤ 1 ^ 2 ∧
      1 - β * (1 - (m ^ 2 - m ^ 2 / (2 * β ^ 2))) ≤
        1 - β * (1 - ∫ z, Real.tanh (p.2 * z + (β * p.1 + h)) ^ 2 ∂gaussianReal 0 1) := by
  have h1 := (abs_le.1 (hC.abs_overlap_sub_le _ hp)).1
  have h2 : m ^ 2 / (2 * β ^ 2) ≤ m ^ 2 / 2 := by
    gcongr
    nlinarith
  have h3 : 0 ≤ ∫ z, (1 - Real.tanh (p.2 * z + (β * p.1 + h)) ^ 2) ∂gaussianReal 0 1 :=
    integral_nonneg fun z => sub_nonneg.2 (abs_le.1 (Real.abs_tanh_sq_le_one _)).2
  rw [integral_one_sub_tanh_sq_mul_add_gaussianReal] at h3
  refine ⟨by nlinarith, by linarith, ?_⟩
  linarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ β)]

/-- The standard deviation `β √(α q) / (1 - β (1 - q))` is Lipschitz in the overlap `q`, away from
`q = 0` and from the zero of the denominator. -/
private theorem abs_mul_sqrt_mul_div_sub_le {α β m D₁ Q R δ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ : 0 ≤ β) (hm : 0 < m) (hD₁ : 0 < D₁) (hQ0 : (m / 2) ^ 2 ≤ Q) (hR0 : (m / 2) ^ 2 ≤ R)
    (hR1 : R ≤ 1 ^ 2) (hQ : D₁ ≤ 1 - β * (1 - Q)) (hR : D₁ ≤ 1 - β * (1 - R))
    (hQR : |Q - R| ≤ δ) :
    |β * √(α * Q) / (1 - β * (1 - Q)) - β * √(α * R) / (1 - β * (1 - R))| ≤
      β * (1 / (2 * (m / 2) * D₁) + 1 * β / D₁ ^ 2) * δ := by
  have hsq (q : ℝ) :
      β * √(α * q) / (1 - β * (1 - q)) = β * √α * (√q / (1 - β * (1 - q))) := by
    rw [Real.sqrt_mul hα]
    ring
  rw [hsq, hsq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), mul_assoc β (_ + _)]
  have h1 := abs_sqrt_div_sub_sqrt_div_le hβ (half_pos hm) zero_le_one hD₁ hQ0 hR0 hR1 hQ hR
  exact mul_le_mul (mul_le_of_le_one_right hβ (Real.sqrt_le_one.mpr hα1))
    (h1.trans (by gcongr)) (abs_nonneg _) hβ

/-- **An approximate solution of the replica-symmetric equations is close to the exact one.** The
constant `C` depends on `β` and `m` only, not on the load `α ∈ [0, 1]`. If `(μ', q', r')` lies in
the rectangle and solves the equations up to `ε`, its distance to the solution is at most `C ε`.

The proof replaces `r'` by the value `r₁` that the third equation gives for the overlap of
`(μ', r')`. The equations are Lipschitz in the variance `β² r'`, so `(μ', r₁)` is still an
approximate solution, and `β √r₁` is a smooth function of an overlap that is bounded away from `0`.
This avoids the square root of `r'`, which may vanish. -/
theorem IsHopfieldRSContraction.exists_const_abs_sub_le {β h m τ : ℝ} (hβ : 1 < β) (hm : 0 < m)
    (hτβ : τ ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α μ q r : ℝ}, 0 ≤ α → α ≤ 1 → IsHopfieldRSContraction α β h m τ →
      IsHopfieldRSSolution α β h m μ q r → ∀ {μ' q' r' ε : ℝ}, 0 ≤ r' → |q'| ≤ 1 →
      (μ', β * √r') ∈ Icc (m - m / 40, 0) (m + m / 40, τ) →
      |μ' - ∫ z, Real.tanh (β * √r' * z + (β * μ' + h)) ∂gaussianReal 0 1| ≤ ε →
      |q' - ∫ z, Real.tanh (β * √r' * z + (β * μ' + h)) ^ 2 ∂gaussianReal 0 1| ≤ ε →
      |r' * (1 - β * (1 - q')) ^ 2 - α * q'| ≤ ε →
      |μ' - μ| ≤ C * ε ∧ |q' - q| ≤ C * ε ∧ |r' - r| ≤ C * ε := by
  have hβ0 : 0 < β := by linarith
  obtain ⟨K, hK, hKtanh⟩ := exists_const_abs_integral_tanh_pow_sqrt_sub_le
  set D₁ := 1 - β * (1 - (m ^ 2 - m ^ 2 / (2 * β ^ 2))) with hD₁def
  set A₁ := (2 + 2 * β + 4 * β ^ 2) / D₁ ^ 2 with hA₁
  set A₂ := K * β ^ 2 * A₁ with hA₂
  set Λ := 1 / (2 * (m / 2) * |D₁|) + 1 * β / |D₁| ^ 2 with hΛ
  set X := 4 / m ^ 2 * (1 + A₂ + β * Λ * A₂) with hX
  refine ⟨1 + A₂ + A₁ + 4 * β * X, by positivity, ?_⟩
  intro α μ q r hα hα1 hC hS μ' q' r' ε hr' hq' hp e1 e2 e3
  have hε : 0 ≤ ε := (abs_nonneg _).trans e1
  obtain ⟨hp₀, hfix⟩ := hC.isFixedPt_of_isHopfieldRSSolution hβ0.le hS
  have hD₁ : 0 < D₁ := (hC.sqrt_div_lt _ (by
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)])).1
  set Q := ∫ z, Real.tanh (β * √r' * z + (β * μ' + h)) ^ 2 ∂gaussianReal 0 1 with hQ
  obtain ⟨hQ0, hQ1, hD⟩ := hC.overlap_mem_and_le hβ hp
  simp only [← hQ] at hQ0 hQ1 hD
  have hDpos := hD₁.trans_le hD
  have hsr {x : ℝ} (hx : β * √x ≤ τ) : √x ≤ 1 := by
    by_contra! h1
    linarith [mul_lt_mul_of_pos_left h1 hβ0]
  have hr1 : r' ≤ 1 := by simpa using hsr hp.2.2
  have hQnn : 0 ≤ Q := (sq_nonneg _).trans hQ0
  -- the corrected value of `r'`
  set r₁ := α * Q / (1 - β * (1 - Q)) ^ 2 with hr₁
  have hr₁0 : 0 ≤ r₁ := by positivity
  have e4 : |r' - r₁| ≤ A₁ * ε := abs_sub_mul_div_sq_le hα hα1 hβ0.le hr' hr1 hq' hQnn
    (by linarith) hD₁ hD e2 e3
  have ht : β * √r₁ = β * √(α * Q) / (1 - β * (1 - Q)) := by
    rw [hr₁, Real.sqrt_div (by positivity), Real.sqrt_sq hDpos.le, mul_div_assoc]
  have hp₁ : (μ', β * √r₁) ∈ Icc (m - m / 40, 0) (m + m / 40, τ) := by
    refine ⟨⟨hp.1.1, by positivity⟩, hp.2.1, ?_⟩
    simp only [ht]
    exact (hC.sqrt_div_lt _ (hC.abs_overlap_sub_le _ hp)).2.le
  have hvar : ∀ j, (j = 1 ∨ j = 2) →
      |∫ z, Real.tanh (β * √r' * z + (β * μ' + h)) ^ j ∂gaussianReal 0 1 -
        ∫ z, Real.tanh (β * √r₁ * z + (β * μ' + h)) ^ j ∂gaussianReal 0 1| ≤ A₂ * ε :=
    fun j hj => (hKtanh j hj hβ0.le hr₁0 hr').trans (by
      rw [hA₂, mul_assoc _ A₁]; gcongr)
  have e5 : |μ' - ∫ z, Real.tanh (β * √r₁ * z + (β * μ' + h)) ∂gaussianReal 0 1| ≤
      (1 + A₂) * ε := by
    have := hvar 1 (.inl rfl)
    simp only [pow_one] at this
    rw [add_mul, one_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add e1 this)
  have e6 : |q' - ∫ z, Real.tanh (β * √r₁ * z + (β * μ' + h)) ^ 2 ∂gaussianReal 0 1| ≤
      (1 + A₂) * ε := by
    rw [add_mul, one_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add e2 (hvar 2 (.inr rfl)))
  obtain ⟨hR0, hR1, hR⟩ := hC.overlap_mem_and_le hβ hp₁
  have e7 := hvar 2 (.inr rfl)
  set R := ∫ z, Real.tanh (β * √r₁ * z + (β * μ' + h)) ^ 2 ∂gaussianReal 0 1 with hRdef
  -- the distance to the fixed point
  have hd : dist (μ', β * √r₁) (μ, β * √r) ≤ X * ε := by
    refine (hC.dist_le_of_isFixedPt hm hp₁ hp₀ hfix).trans ?_
    rw [hX, mul_assoc]
    refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by positivity)
    · rw [hopfieldRSMap_def, Real.dist_eq]
      exact e5.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hε)
    · rw [hopfieldRSMap_def, Real.dist_eq]
      simp only [← hRdef]
      rw [ht]
      refine (abs_mul_sqrt_mul_div_sub_le hα hα1 hβ0.le hm hD₁ hQ0 hR0 hR1 hD hR e7).trans ?_
      rw [abs_of_pos hD₁] at hΛ
      rw [← hΛ, ← mul_assoc]
      gcongr
      exact le_add_of_nonneg_left (by positivity)
  have hX0 : 0 ≤ X * ε := by positivity
  have hXβ : X * ε ≤ β * (X * ε) := le_mul_of_one_le_left hX0 hβ.le
  have hA₁ε : 0 ≤ A₁ * ε := by positivity
  have hA₂ε : 0 ≤ A₂ * ε := by positivity
  obtain ⟨s1, s2, s3⟩ := abs_sub_le_of_dist_le hβ hτβ hα hC hS hr₁0 hp₁ e6 hd
  refine ⟨by linarith, by linarith, ?_⟩
  linarith [abs_sub_le r' r₁ r]

/-- Outside the event `ρ₀ ≤ dist (m(σ)) (m e_{k₀})`, the magnetization along `k₀` is within `ρ₀` of
`m` and the other coordinates have square sum at most `ρ₀²`; on the event, trivial bounds hold. -/
private theorem magnetization_bounds {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (k₀ : κ) {m ρ₀ : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hρ₀ : 0 ≤ ρ₀)
    (η : ι → κ → ℤˣ) (σ : ι → ℤˣ) :
    |hopfieldMagnetization η σ k₀ - m| ≤ ρ₀ + 2 * {σ | ρ₀ ≤ dist (hopfieldMagnetization η σ)
        (m • EuclideanSpace.single k₀ (1 : ℝ))}.indicator 1 σ ∧
      ∑ k ∈ Finset.univ.filter (· ≠ k₀), hopfieldMagnetization η σ k ^ 2 ≤
        ρ₀ ^ 2 + Fintype.card κ * {σ | ρ₀ ≤ dist (hopfieldMagnetization η σ)
          (m • EuclideanSpace.single k₀ (1 : ℝ))}.indicator 1 σ := by
  set A := {σ | ρ₀ ≤ dist (hopfieldMagnetization η σ) (m • EuclideanSpace.single k₀ (1 : ℝ))}
  have h1 (k : κ) := abs_hopfieldMagnetization_apply_le_one η σ k
  by_cases hA : σ ∈ A
  · simp only [Set.indicator_of_mem hA, Pi.one_apply, mul_one]
    refine ⟨?_, ?_⟩
    · have := abs_le.1 (h1 k₀)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · calc _ ≤ ∑ k ∈ Finset.univ.filter (· ≠ k₀), (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => (sq_le_one_iff_abs_le_one _).2 (h1 k)
        _ ≤ Fintype.card κ := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast Finset.card_le_univ _
        _ ≤ _ := le_add_of_nonneg_left (sq_nonneg _)
  · simp only [Set.indicator_of_notMem hA, mul_zero, add_zero]
    have hlt : ‖hopfieldMagnetization η σ - m • EuclideanSpace.single k₀ (1 : ℝ)‖ ≤ ρ₀ := by
      rw [← dist_eq_norm]
      exact (not_le.1 hA).le
    refine ⟨?_, ?_⟩
    · have h2 := (PiLp.norm_apply_le (hopfieldMagnetization η σ -
        m • EuclideanSpace.single k₀ (1 : ℝ)) k₀).trans hlt
      simpa [Real.norm_eq_abs] using h2
    · refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hlt 2)
      rw [EuclideanSpace.real_norm_sq_eq]
      refine (Finset.sum_le_sum fun k hk => ?_).trans
        (Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _)
      simp [(Finset.mem_filter.1 hk).2]

/-- For random probability measures `G ω`, `|𝔼 ∫ f ω ∂(G ω) - m| ≤ 𝔼 ∫ |f ω - m| ∂(G ω)`. -/
private theorem abs_integral_integral_sub_le {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → Measure X} [∀ ω, IsProbabilityMeasure (G ω)]
    {f : Ω → X → ℝ} {m : ℝ} (hf : ∀ ω, Integrable (f ω) (G ω))
    (hF : Integrable (fun ω => ∫ σ, f ω σ ∂G ω) P)
    (hm : Integrable (fun ω => ∫ σ, |f ω σ - m| ∂G ω) P) :
    |∫ ω, ∫ σ, f ω σ ∂G ω ∂P - m| ≤ ∫ ω, ∫ σ, |f ω σ - m| ∂G ω ∂P := by
  have h1 (ω : Ω) : ∫ σ, (f ω σ - m) ∂G ω = ∫ σ, f ω σ ∂G ω - m := by
    rw [integral_sub (hf ω) (integrable_const _)]
    simp
  have h2 : ∫ ω, ∫ σ, f ω σ ∂G ω ∂P - m = ∫ ω, ∫ σ, (f ω σ - m) ∂G ω ∂P := by
    simp only [h1]
    rw [integral_sub hF (integrable_const _)]
    simp
  rw [h2]
  exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) hm (ae_of_all _ fun ω => abs_integral_le_integral_abs))

/-- The load `M ≤ N a b / L` with `a, b ≤ 1 ≤ L` gives `M ≤ N`. -/
private theorem card_le_of_le_mul_div {M N a b L : ℝ} (hN : 0 ≤ N) (hL : 1 ≤ L) (ha : a ≤ 1)
    (hb0 : 0 ≤ b) (hb : b ≤ 1) (h : M ≤ N * a * b / L) : M ≤ N := by
  refine h.trans ((div_le_iff₀ (by linarith)).2 ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hb0 ha).trans (hb.trans hL)) hN

/-- **First localization of the averages.** For `0 < ρ₀ ≤ m` and a load `M ≤ N ρ₀² m² / L`, the mean
magnetization along the first pattern is within `ρ₀ + K / N` of `m`, and the mean square sum of the
other overlaps is at most `ρ₀² + K / N`. This is Theorem 4.4.4 of Talagrand's book, averaged. -/
theorem exists_const_abs_magnetization_sub_le_and_noise_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {m ρ₀ : ℝ}, 0 < m → 0 < ρ₀ → ρ₀ ≤ m → ∀ {β h : ℝ}, 1 ≤ β → 0 < h →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * ρ₀ ^ 2 * m ^ 2 / L →
      |hopfieldMeanMagnetization[P, β, fun _ => h, ζ; k₀] - m| ≤ ρ₀ + K / Fintype.card ι ∧
      hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀] ≤ ρ₀ ^ 2 + K / Fintype.card ι := by
  obtain ⟨L, hL, H⟩ := exists_const_integral_measureReal_spin_notNear_le.{u, v, w}
  refine ⟨L, hL, fun {m ρ₀} hm hρ₀ hρm {β h} hβ hh hroot => ?_⟩
  obtain ⟨K, hK, H⟩ := H hm hρ₀ hρm hβ hh hroot
  refine ⟨8 * K ^ 3, by positivity, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hpiv hind hlaw hN hload
  let G : Ω → Measure (ι → ℤˣ) := fun ω => hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω]
  let mag : Ω → (ι → ℤˣ) → EuclideanSpace ℝ κ := fun ω =>
    hopfieldMagnetization fun i k => ζ (i, k) ω
  have hm1 : m ≤ 1 := hroot ▸ (Real.tanh_lt_one _).le
  have hN1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
  have hA := H k₀ hpiv hind hlaw hN hload
  set A : Ω → Set (ι → ℤˣ) := fun ω =>
    {σ | ρ₀ ≤ dist (mag ω σ) (m • EuclideanSpace.single k₀ (1 : ℝ))} with hAdef
  have hI (F : (ι × κ → ℤˣ) → (ι → ℤˣ) → ℝ) :
      Integrable (fun ω => ∫ σ, F (fun p => ζ p ω) σ ∂G ω) P :=
    integrable_comp_pivot_array k₀ hpiv (fun q => (hlaw q).aemeasurable) fun a =>
      ∫ σ, F a σ ∂(Measure.count.tilted fun σ =>
        -hopfieldHamiltonian β (fun _ => h) (fun i l => a (i, l)) σ)
  have hAi : Integrable (fun ω => (G ω).real (A ω)) P :=
    integrable_comp_pivot_array k₀ hpiv (fun q => (hlaw q).aemeasurable) fun a =>
      (Measure.count.tilted fun σ =>
        -hopfieldHamiltonian β (fun _ => h) (fun i l => a (i, l)) σ).real
          {σ | ρ₀ ≤ dist (hopfieldMagnetization (fun i l => a (i, l)) σ)
            (m • EuclideanSpace.single k₀ (1 : ℝ))}
  have hG0 : 0 ≤ ∫ ω, (G ω).real (A ω) ∂P := integral_nonneg fun ω => measureReal_nonneg
  have hNA : Fintype.card ι * ∫ ω, (G ω).real (A ω) ∂P ≤ 4 * K ^ 3 / Fintype.card ι := by
    refine (mul_le_mul_of_nonneg_left (hA.trans (mul_le_mul_of_nonneg_left
      (Real.exp_neg_le_natCast_div_pow (by positivity) 2) hK.le)) (Nat.cast_nonneg _)).trans_eq ?_
    field_simp
    norm_num
  obtain ⟨h2N, h0⟩ : 2 * (4 * K ^ 3 / Fintype.card ι) = 8 * K ^ 3 / Fintype.card ι ∧
    0 ≤ 4 * K ^ 3 / Fintype.card ι := ⟨by ring, by positivity⟩
  have hmean {f : Ω → (ι → ℤˣ) → ℝ} {a b : ℝ} := integral_integral_le_add_mul_measureReal
    (f := f) (a := a) (b := b) (fun ω => (Set.toFinite (A ω)).measurableSet.nullMeasurableSet) hAi
  have hb (ω : Ω) := magnetization_bounds k₀ hm hm1 hρ₀.le fun i l => ζ (i, l) ω
  constructor
  · refine (abs_integral_integral_sub_le (fun _ => .of_finite)
      (hI fun a σ => hopfieldMagnetization (fun i l => a (i, l)) σ k₀)
      (hI fun a σ => |hopfieldMagnetization (fun i l => a (i, l)) σ k₀ - m|)).trans
      ((hmean (fun _ _ => abs_nonneg _) fun ω σ => (hb ω σ).1).trans ?_)
    linarith [mul_le_mul_of_nonneg_right hN1 hG0]
  · refine (hmean (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      fun ω σ => (hb ω σ).2).trans ?_
    have hκ := card_le_of_le_mul_div (by linarith) hL (pow_le_one₀ hρ₀.le (hρm.trans hm1))
      (sq_nonneg m) (pow_le_one₀ hm.le hm1) hload
    linarith [mul_le_mul_of_nonneg_right hκ hG0]

/-- The choice of the radius `ρ₀ = m / √(C₀ β)`, `C₀ = 6400 + 2 Λ`, in the first localization: the
rectangle of height `τ ≥ √(β / Λ) m` contains the averages as soon as `K / N ≤ δ`. -/
private theorem exists_radius {Λ β m τ : ℝ} (hΛ : 1 ≤ Λ) (hβ : 1 < β) (hm : 0 < m)
    (hτ : √(β / Λ) * m ≤ τ) :
    ∃ ρ₀ δ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ m ∧ ρ₀ ^ 2 = m ^ 2 / ((6400 + 2 * Λ) * β) ∧ 0 < δ ∧
      ρ₀ + δ ≤ m / 40 ∧ ∀ r, r ≤ ρ₀ ^ 2 + δ → β * √r ≤ τ := by
  have hβ0 : 0 < β := by linarith
  have hsq : (m / √((6400 + 2 * Λ) * β)) ^ 2 = m ^ 2 / ((6400 + 2 * Λ) * β) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have h80 : 80 ≤ √((6400 + 2 * Λ) * β) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := mul_le_mul_of_nonneg_left hβ.le (by positivity : 0 ≤ 6400 + 2 * Λ)
    linarith
  have hρ : m / √((6400 + 2 * Λ) * β) ≤ m / 80 := by gcongr
  refine ⟨m / √((6400 + 2 * Λ) * β), min (m / 80) (m ^ 2 / (2 * Λ * β)),
    div_pos hm (by linarith), by linarith, hsq, by positivity, ?_, fun r hr => ?_⟩
  · linarith [min_le_left (m / 80) (m ^ 2 / (2 * Λ * β))]
  · have hle : r ≤ m ^ 2 / (Λ * β) := by
      refine hr.trans ?_
      have e1 : m ^ 2 / ((6400 + 2 * Λ) * β) ≤ m ^ 2 / (2 * Λ * β) := by
        gcongr
        linarith
      have e2 : m ^ 2 / (2 * Λ * β) + m ^ 2 / (2 * Λ * β) = m ^ 2 / (Λ * β) := by
        field_simp
        norm_num
      rw [hsq]
      linarith [min_le_right (m / 80) (m ^ 2 / (2 * Λ * β))]
    refine le_trans ?_ hτ
    calc β * √r ≤ β * √(m ^ 2 / (Λ * β)) := by gcongr
      _ = √(β ^ 2 * (m ^ 2 / (Λ * β))) := by
          rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ0.le]
      _ = √(β / Λ * m ^ 2) := by
          congr 1
          field_simp
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hm.le]

/-- Trivial bounds for the distance to the solution, for small systems. -/
private theorem abs_sub_le_two_add {α β h m τ μ q r μ' q' r' ρ₀ x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hm1 : m ≤ 1) (hτβ : τ ≤ β) (hC : IsHopfieldRSContraction α β h m τ)
    (hS : IsHopfieldRSSolution α β h m μ q r) (hρ₀ : 0 ≤ ρ₀) (hρ₁ : ρ₀ ≤ 1 / 40)
    (hμ : |μ' - m| ≤ ρ₀ + x) (hq : |q'| ≤ 1) (hr₀ : 0 ≤ r') (hr₁ : r' ≤ ρ₀ ^ 2 + x)
    (hx : 0 ≤ x) : |μ' - μ| ≤ 2 + x ∧ |q' - q| ≤ 2 + x ∧ |r' - r| ≤ 2 + x := by
  have h1 := abs_le.1 hS.abs_magnetization_sub_le
  have h2 := abs_le.1 hμ
  have h3 := abs_le.1 hq
  have h4 := hS.overlap_mem_Icc
  have h5 := hS.variance_nonneg hα
  have h6 : r ≤ 1 := by
    have h7 : β * √r ≤ β * 1 := by
      rw [mul_one]
      exact (hC.isFixedPt_of_isHopfieldRSSolution hβ.le hS).1.2.2.trans hτβ
    simpa using le_of_mul_le_mul_left h7 hβ
  have h8 : ρ₀ ^ 2 ≤ 1 := pow_le_one₀ hρ₀ (by linarith)
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith [h4.2], by linarith [h4.1]⟩,
    abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **The overlaps of the Hopfield model are within `K / N` of the replica-symmetric solution.**
There is a universal `L ≥ 1` such that, for `β > 1`, `h > 0` and the positive root
`m = tanh (β m + h)`, the replica-symmetric equations have exactly one solution near `(m², m)` at
every load `α ∈ [0, m⁴ / (L β)]`, and there is `K > 0` with the following property. For the pattern
array on `ι × κ` (pattern `k₀` all ones, the other entries independent uniform signs) with
`M ≤ m⁴ N / (L β)`, `N = card ι ≥ 1` and `M = card κ`, the magnetization `μ_N = ν(m_{k₀})`, the
overlap `q_N = ν(R_{1,2})` and the noise overlap `r_N = ν(∑_{k ≠ k₀} m_k(σ¹) m_k(σ²))` are within
`K / N` of the solution `(μ, q, r)` at load `M / N`. -/
theorem exists_const_abs_overlap_sub_replicaSymmetric_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      (∀ α : ℝ, 0 ≤ α → α ≤ m ^ 4 / (L * β) →
        ∃! x : ℝ × ℝ × ℝ, IsHopfieldRSSolution α β h m x.1 x.2.1 x.2.2) ∧
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ {μ q r : ℝ}, IsHopfieldRSSolution (Fintype.card κ / Fintype.card ι) β h m μ q r →
      |hopfieldMeanMagnetization[P, β, fun _ => h, ζ; k₀] - μ| ≤ K / Fintype.card ι ∧
      |hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)] - q| ≤ K / Fintype.card ι ∧
      |hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀] - r| ≤ K / Fintype.card ι := by
  obtain ⟨L₀, hL₀, H₀⟩ := exists_const_abs_mean_sub_integral_tanh_le.{u, v, w}
  obtain ⟨L₁, hL₁, H₁⟩ := exists_const_abs_noise_equations_le.{u, v, w}
  obtain ⟨L₂, hL₂, H₂⟩ := exists_const_abs_magnetization_sub_le_and_noise_le.{u, v, w}
  obtain ⟨Λ, hΛ, τ, -, H₃⟩ := exists_const_hopfieldRSMap_contraction
  have hp : 0 ≤ (6400 + 2 * Λ) * L₂ := by positivity
  have hΛL : Λ ≤ L₀ + L₁ + (6400 + 2 * Λ) * L₂ := by
    linarith [mul_le_mul_of_nonneg_left hL₂ (by positivity : 0 ≤ 6400 + 2 * Λ)]
  refine ⟨L₀ + L₁ + (6400 + 2 * Λ) * L₂, by linarith, fun {β h m} hβ hh hm hroot => ?_⟩
  have hβ0 : 0 < β := by linarith
  have hm1 : m ≤ 1 := hroot ▸ (Real.tanh_lt_one _).le
  obtain ⟨hτ, hτβ, hC⟩ := H₃ β h m hβ hh.le hm hroot
  have hadm {α : ℝ} (hα : α ≤ m ^ 4 / ((L₀ + L₁ + (6400 + 2 * Λ) * L₂) * β)) :=
    hopfield_load_admissible_of_le_div hΛ hΛL hβ hm hm1 hα
  refine ⟨fun α hα hα' => (hC α hα (hadm hα').2).existsUnique_isHopfieldRSSolution hβ0 hm hm1
    (le_trans (by positivity) hτ), ?_⟩
  obtain ⟨ρ₀, δ, hρ₀, hρm, hρsq, hδ, hρδ, hrad⟩ := exists_radius hΛ hβ hm hτ
  obtain ⟨K₀, hK₀, H₀⟩ := H₀ hβ hh hm hroot
  obtain ⟨K₁, hK₁, H₁⟩ := H₁ hβ hh hm hroot
  obtain ⟨K₂, hK₂, H₂⟩ := H₂ hm hρ₀ hρm hβ.le hh hroot
  obtain ⟨C, hCpos, hstab⟩ := IsHopfieldRSContraction.exists_const_abs_sub_le (h := h) hβ hm hτβ
  refine ⟨C * (K₀ + K₁) + (2 + K₂) * (K₂ / δ), by positivity, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hpiv hind hlaw hN hload μ q r hS
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have hN1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
  have hload' : ∀ L : ℝ, 0 < L → L ≤ L₀ + L₁ + (6400 + 2 * Λ) * L₂ →
      (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι := fun L hL hle =>
    hload.trans (by gcongr)
  obtain ⟨hα1, hreg⟩ := hadm ((div_le_iff₀ hNr).2 hload)
  have hCα := hC _ (by positivity) hreg
  obtain ⟨e1, e2⟩ := H₀ k₀ hpiv hind hlaw hN (hload' L₀ (by linarith) (by linarith))
  obtain ⟨-, e4⟩ := H₁ k₀ hpiv hind hlaw hN (hload' L₁ (by linarith) (by linarith))
  obtain ⟨f1, f2⟩ := H₂ k₀ hpiv hind hlaw hN (by
    rw [hρsq]
    refine (hload' ((6400 + 2 * Λ) * L₂) (by positivity) (by linarith)).trans_eq ?_
    field_simp)
  obtain ⟨g1, g2, g3⟩ := hopfieldGibbs_overlap_parameters_le k₀ hpiv
    (fun q => (hlaw q).aemeasurable) β h (Finset.univ.filter (· ≠ k₀))
  rcases le_or_gt (K₂ / (Fintype.card ι : ℝ)) δ with hle | hlt
  · have hmem := abs_le.1 (f1.trans (by linarith : ρ₀ + K₂ / Fintype.card ι ≤ m / 40))
    have hfield : ∀ x z : ℝ, β * x + h + √(β ^ 2 *
        hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]) * z =
        β * √hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀] * z + (β * x + h) := fun x z => by
      rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ0.le, add_comm]
    simp only [hfield] at e1 e2
    have hK01 : ∀ x : ℝ, x ≤ K₀ / Fintype.card ι ∨ x ≤ K₁ / Fintype.card ι →
        x ≤ (K₀ + K₁) / Fintype.card ι := fun x hx => hx.elim
      (fun h => h.trans (div_le_div_of_nonneg_right (by linarith) hNr.le))
      fun h => h.trans (div_le_div_of_nonneg_right (by linarith) hNr.le)
    obtain ⟨s1, s2, s3⟩ := hstab (by positivity) hα1 hCα hS g1 g3
      ⟨⟨by linarith, by positivity⟩, by linarith, hrad _ (g2.trans (f2.trans (by linarith)))⟩
      (hK01 _ (.inl e1)) (hK01 _ (.inl e2)) (hK01 _ (.inr e4))
    have hfin : C * ((K₀ + K₁) / Fintype.card ι) ≤
        (C * (K₀ + K₁) + (2 + K₂) * (K₂ / δ)) / Fintype.card ι := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hNr.le
    exact ⟨s1.trans hfin, s2.trans hfin, s3.trans hfin⟩
  · obtain ⟨s1, s2, s3⟩ := abs_sub_le_two_add (by positivity) hβ0 hm1 hτβ hCα hS hρ₀.le
      (by linarith) f1 g3 g1 (g2.trans f2) (by positivity)
    have hfin : 2 + K₂ / Fintype.card ι ≤
        (C * (K₀ + K₁) + (2 + K₂) * (K₂ / δ)) / Fintype.card ι := by
      have h1 : 1 ≤ K₂ / δ / Fintype.card ι := by
        rw [div_right_comm, one_le_div hδ]; exact hlt.le
      have h2 : K₂ / (Fintype.card ι : ℝ) ≤ K₂ := div_le_self hK₂.le hN1
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 + K₂)
      have h4 : 0 ≤ C * (K₀ + K₁) / Fintype.card ι := by positivity
      rw [add_div, mul_div_assoc (2 + K₂)]
      linarith
    exact ⟨s1.trans hfin, s2.trans hfin, s3.trans hfin⟩

/-- If the pairs `(μ, β √r)` of solutions converge, then so do the solutions. -/
private theorem tendsto_solution_of_tendsto_pair {β h m μ q r : ℝ} (hβ : 0 < β) {I : Type*}
    {l : Filter I} {a : I → ℝ} {α : ℝ} {x : I → ℝ × ℝ × ℝ} (hα : 0 ≤ α)
    (ha : ∀ᶠ i in l, 0 ≤ a i)
    (hx : ∀ᶠ i in l, IsHopfieldRSSolution (a i) β h m (x i).1 (x i).2.1 (x i).2.2)
    (hS : IsHopfieldRSSolution α β h m μ q r)
    (hlim : Tendsto (fun i => ((x i).1, β * √(x i).2.2)) l (𝓝 (μ, β * √r))) :
    Tendsto (fun i => (x i).1) l (𝓝 μ) ∧ Tendsto (fun i => (x i).2.1) l (𝓝 q) ∧
      Tendsto (fun i => (x i).2.2) l (𝓝 r) := by
  have h2 : Tendsto (fun i => β * √(x i).2.2) l (𝓝 (β * √r)) := hlim.snd_nhds
  refine ⟨hlim.fst_nhds, ?_, ?_⟩
  · have hbd : ∀ᶠ i in l, β * √(x i).2.2 ≤ β * √r + 1 :=
      (h2.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ => le_of_lt
    have h0 := (tendsto_iff_dist_tendsto_zero.1 hlim).const_mul (2 * β + 2 * (β * √r + 1))
    rw [mul_zero] at h0
    refine tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0)
    filter_upwards [hx, hbd] with i hi hb
    have := abs_overlap_sub_overlap_le (h := h) hβ.le (p := (μ, β * √r))
      (p' := ((x i).1, β * √(x i).2.2)) (τ := β * √r + 1) ⟨by positivity, by linarith⟩
      ⟨by positivity, hb⟩
    simpa only [hS.overlap_eq, hi.overlap_eq, ← Real.dist_eq] using this
  · have h3 := ((h2.div_const β).pow 2)
    have hr0 := hS.variance_nonneg hα
    simp only [mul_div_cancel_left₀ _ hβ.ne', Real.sq_sqrt hr0] at h3
    refine h3.congr' ?_
    filter_upwards [hx, ha] with i hi hai
    exact Real.sq_sqrt (hi.variance_nonneg hai)

/-- **The limits of the overlaps of the Hopfield model.** For `β > 1`, `h > 0`, the positive root
`m = tanh (β m + h)` and a load `0 ≤ α < m⁴ / (L β)`, consider any family of systems with
`N = card ι → ∞` and `M / N → α`. Then the magnetization `ν(m_{k₀})`, the overlap `ν(R_{1,2})`
and the noise overlap `ν(∑_{k ≠ k₀} m_k(σ¹) m_k(σ²))` converge to the solution `(μ, q, r)` of the
replica-symmetric equations at load `α`. -/
theorem exists_const_tendsto_overlap_replicaSymmetric :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∀ {α : ℝ}, 0 ≤ α → α < m ^ 4 / (L * β) → ∀ {μ q r : ℝ}, IsHopfieldRSSolution α β h m μ q r →
      ∀ {I : Type*} {l : Filter I} {Ω : I → Type w} {ι : I → Type u} {κ : I → Type v}
      [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
      [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (k₀ : ∀ i, κ i)
      {ζ : ∀ i, ι i × κ i → Ω i → ℤˣ}, (∀ i j ω, ζ i (j, k₀ i) ω = 1) →
      (∀ i, iIndepFun (fun (q : {p : ι i × κ i // p.2 ≠ k₀ i}) => ζ i q.val) (P i)) →
      (∀ i, ∀ q : {p : ι i × κ i // p.2 ≠ k₀ i},
        HasLaw (ζ i q.val) (uniformOn (Set.univ : Set ℤˣ)) (P i)) →
      Tendsto (fun i => (Fintype.card (ι i) : ℝ)) l atTop →
      Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α) →
      Tendsto (fun i => hopfieldMeanMagnetization[P i, β, fun _ => h, ζ i; k₀ i]) l (𝓝 μ) ∧
      Tendsto (fun i => hopfieldMeanOverlap[P i, β, fun _ => h, ζ i;
        (Fintype.card (ι i) : ℝ)]) l (𝓝 q) ∧
      Tendsto (fun i => hopfieldMeanNoiseOverlap[P i, β, fun _ => h, ζ i; k₀ i]) l (𝓝 r) := by
  obtain ⟨L, hL, H⟩ := exists_const_abs_overlap_sub_replicaSymmetric_le.{u, v, w}
  obtain ⟨Λ, hΛ, τ, -, H₃⟩ := exists_const_hopfieldRSMap_contraction
  refine ⟨L + Λ, by linarith, fun {β h m} hβ hh hm hroot {α} hα hαlt {μ q r} hS => ?_⟩
  intro I l Ω ι κ _ P _ _ _ _ k₀ ζ hpiv hind hlaw hN hload
  have hβ0 : 0 < β := by linarith
  have hm1 : m ≤ 1 := hroot ▸ (Real.tanh_lt_one _).le
  obtain ⟨hex, K, hK, H⟩ := H hβ hh hm hroot
  obtain ⟨-, -, hC⟩ := H₃ β h m hβ hh.le hm hroot
  have hLle : m ^ 4 / ((L + Λ) * β) ≤ m ^ 4 / (L * β) := by
    gcongr
    linarith
  have hadm {a : ℝ} (h0 : 0 ≤ a) (ha : a ≤ m ^ 4 / ((L + Λ) * β)) :
      IsHopfieldRSContraction a β h m (τ β m) :=
    hC a h0 (hopfield_load_admissible_of_le_div hΛ (by linarith) hβ hm hm1 ha).2
  set a : I → ℝ := fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i) with haeq
  have ha0 (i : I) : 0 ≤ a i := by positivity
  have hle : ∀ᶠ i in l, a i ≤ m ^ 4 / ((L + Λ) * β) :=
    (hload.eventually (gt_mem_nhds hαlt)).mono fun _ => le_of_lt
  have hchoice (i : I) : ∃ x : ℝ × ℝ × ℝ, a i ≤ m ^ 4 / ((L + Λ) * β) →
      IsHopfieldRSSolution (a i) β h m x.1 x.2.1 x.2.2 := by
    by_cases hi : a i ≤ m ^ 4 / ((L + Λ) * β)
    · obtain ⟨x, hx, -⟩ := hex (a i) (ha0 i) (hi.trans hLle)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose x hx using hchoice
  have hx' := hle.mono hx
  obtain ⟨t1, t2, t3⟩ := tendsto_solution_of_tendsto_pair hβ0 hα (Eventually.of_forall ha0) hx' hS
    ((hadm hα hαlt.le).tendsto_of_tendsto_load hβ0.le hm hload
      (hle.mono fun i hi => hadm (ha0 i) hi) hx' hS)
  have hzero : Tendsto (fun i => K / Fintype.card (ι i)) l (𝓝 0) :=
    hN.const_div_atTop K
  have hfin {f : I → ℝ} {g : I → ℝ} {c : ℝ} (hg : Tendsto g l (𝓝 c))
      (hfg : ∀ᶠ i in l, |f i - g i| ≤ K / Fintype.card (ι i)) :
      Tendsto f l (𝓝 c) := by
    have h1 := (squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hfg) hzero).add hg
    simpa using h1
  have hall : ∀ᶠ i in l, _ := (hle.and (hN.eventually_gt_atTop 0)).mono fun i hi =>
    H (k₀ i) (hpiv i) (hind i) (hlaw i) (Nat.cast_pos.1 hi.2)
      ((div_le_iff₀ hi.2).1 (hi.1.trans hLle)) (hx i hi.1)
  exact ⟨hfin t1 (hall.mono fun i hi => hi.1), hfin t2 (hall.mono fun i hi => hi.2.1),
    hfin t3 (hall.mono fun i hi => hi.2.2)⟩

end SpinGlasses
