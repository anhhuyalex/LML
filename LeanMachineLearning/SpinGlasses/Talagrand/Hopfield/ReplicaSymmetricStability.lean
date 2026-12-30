/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LipschitzBounds
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhPolynomial
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianShiftVarianceTaylor
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ReplicaSymmetricSolution
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianTanhAverage
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingTaylor

/-!
# Stability of the replica-symmetric equations of the Hopfield model

If `(μ', q', r')` solves the replica-symmetric equations up to `ε` and lies in the rectangle where
the map contracts, then it is within `C ε` of the exact solution. The same holds for the mean `ρ'`
of `∑_{k ≠ k₀} m_k²`, which satisfies `(ρ - r) (1 - b (1 - q)) = α (1 - q)`.

The constant `C` depends only on `β` and on the root `m`. It does not depend on the coupling
`b ∈ [0, β]` of the patterns other than the first one. For small `b` this needs some care, because
the equations of the spins contain only `b² r`, and a bound of `b² r` gives no bound of `r`. For
small `b` the bound of `r` comes from the equation for `r`, in which the factor `1 - b (1 - q)` is
then at least `1 / 2`.

## Main results

* `SpinGlasses.IsHopfieldRSContraction.exists_const_abs_sub_le`: the stability of the equations.
* `SpinGlasses.IsHopfieldRSSolution.variance_le`: bounds of `r` and `ρ` at the solution.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Sections 10.2 and 10.7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function

namespace SpinGlasses

/-- A number `y ≥ 0` with `b √y ≤ β` and `y (1 - b (1 - q)) ^ n ≤ c`, `n ≤ 2`, is at most
`16 β² + 4 c`: for `b ≤ 1 / 4` the factor is at least `1 / 4`, and for `b ≥ 1 / 4` the first
condition is enough. -/
private theorem le_of_mul_sqrt_le_of_mul_pow_le {β b q y c : ℝ} {n : ℕ} (hn : n ≤ 2) (hy : 0 ≤ y)
    (hby : b * √y ≤ β) (hq : |q| ≤ 1) (hc : 0 ≤ c)
    (h : y * (1 - b * (1 - q)) ^ n ≤ c) : y ≤ 16 * β ^ 2 + 4 * c := by
  obtain ⟨hq0, hq1⟩ := abs_le.1 hq
  rcases le_total b (1 / 4) with hb | hb
  · have h1 : 1 / 2 ≤ 1 - b * (1 - q) := by
      linarith [mul_le_mul hb (by linarith : 1 - q ≤ 2) (by linarith) (by norm_num)]
    have h2 : (1 / 4 : ℝ) ≤ (1 - b * (1 - q)) ^ n :=
      calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
        _ ≤ (1 / 2) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) h1 n
    linarith [mul_le_mul_of_nonneg_left h2 hy, sq_nonneg β]
  · have h1 : √y ≤ 4 * β := by linarith [mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg y)]
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg y) h1 2
    rw [Real.sq_sqrt hy] at h2
    linarith

/-- If `r (1 - b (1 - q))² = α q` and `q = Q` hold up to `ε`, then
`r = α Q / (1 - b (1 - Q))²` holds up to a multiple of `ε`, uniformly in `b ≤ β`. -/
private theorem abs_sub_mul_div_sq_le {α β b q r Q D₁ ε : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hb0 : 0 ≤ b) (hb : b ≤ β) (hr : 0 ≤ r) (hbr : b * √r ≤ β) (hq : |q| ≤ 1) (hQ0 : 0 ≤ Q)
    (hQ1 : Q ≤ 1) (hD₁ : 0 < D₁) (hD : D₁ ≤ 1 - b * (1 - Q)) (h1 : |q - Q| ≤ ε)
    (h2 : |r * (1 - b * (1 - q)) ^ 2 - α * q| ≤ ε) :
    |r - α * Q / (1 - b * (1 - Q)) ^ 2| ≤
      ((2 + (16 * β ^ 2 + 8) * (β * (2 + 4 * β))) / D₁ ^ 2 + (16 * β ^ 2 + 8)) * ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans h1
  have hβ : 0 ≤ β := hb0.trans hb
  have hq' := abs_le.1 hq
  set D := 1 - b * (1 - Q) with hDdef
  set B := 16 * β ^ 2 + 8 with hB
  have hB0 : 0 ≤ B := by positivity
  have hDpos : 0 < D := hD₁.trans_le hD
  have hαq : α * q ≤ 1 := (mul_le_mul_of_nonneg_left hq'.2 hα).trans (by linarith)
  have hrB := le_of_mul_sqrt_le_of_mul_pow_le le_rfl hr hbr hq (by linarith : 0 ≤ 1 + ε)
    (by linarith [(abs_le.1 h2).2])
  rw [add_mul]
  rcases le_total ε 1 with hε1 | hε1
  · have hrB' : r ≤ B := by linarith
    have hsum : |(1 - b * (1 - q)) + D| ≤ 2 + 4 * β := by
      have e1 : b * (1 - q) ≤ β * 2 := mul_le_mul hb (by linarith) (by linarith) hβ
      have e2 : 0 ≤ b * (1 - q) := mul_nonneg hb0 (by linarith)
      have e3 : b * (1 - Q) ≤ β * 1 := mul_le_mul hb (by linarith) (by linarith) hβ
      have e4 : 0 ≤ b * (1 - Q) := mul_nonneg hb0 (by linarith)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h3 : |r * D ^ 2 - α * Q| ≤ (2 + B * (β * (2 + 4 * β))) * ε := by
      have hid : r * D ^ 2 - α * Q = (r * (1 - b * (1 - q)) ^ 2 - α * q) +
          α * (q - Q) - r * (b * (q - Q)) * ((1 - b * (1 - q)) + D) := by
        rw [hDdef]
        ring
      rw [hid]
      refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      simp only [abs_mul, abs_of_nonneg hα, abs_of_nonneg hr, abs_of_nonneg hb0]
      calc _ ≤ ε + 1 * ε + B * (β * ε) * (2 + 4 * β) := by gcongr
        _ = _ := by ring
    have hid : r - α * Q / D ^ 2 = (r * D ^ 2 - α * Q) / D ^ 2 := by field_simp
    rw [hid, abs_div, abs_of_pos (by positivity : 0 < D ^ 2), div_mul_eq_mul_div]
    exact (div_le_div₀ (by positivity) h3 (by positivity)
      (pow_le_pow_left₀ hD₁.le hD 2)).trans (le_add_of_nonneg_right (by positivity))
  · have h3 : α * Q / D ^ 2 ≤ (2 + B * (β * (2 + 4 * β))) / D₁ ^ 2 * ε := by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hε1)
      have h4 : α * Q ≤ 1 := (mul_le_of_le_one_left hQ0 hα1).trans hQ1
      have h5 : 0 ≤ B * (β * (2 + 4 * β)) := by positivity
      exact div_le_div₀ (by positivity) (by linarith) (by positivity)
        (pow_le_pow_left₀ hD₁.le hD 2)
    have h4 : r ≤ B * ε := by
      have := mul_le_mul_of_nonneg_left hε1 (by positivity : 0 ≤ 16 * β ^ 2)
      linarith [(by rw [hB]; ring : B * ε = 16 * β ^ 2 * ε + 8 * ε)]
    have h5 : 0 ≤ α * Q / D ^ 2 := by positivity
    have h6 : 0 ≤ B * ε := by positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- If `x (1 - b (1 - q')) = α (1 - q')` holds up to `ε`, and `q'` is within `C ε` of `q`, then `x`
is within a multiple of `ε` of `α (1 - q) / (1 - b (1 - q))`, uniformly in `b ≤ β`. -/
private theorem abs_sub_mul_div_le {α β b q q' x D₁ C ε : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hb0 : 0 ≤ b) (hb : b ≤ β) (hx : 0 ≤ x) (hbx : b * √x ≤ β) (hq' : |q'| ≤ 1) (hq : q ∈ Icc 0 1)
    (hD₁ : 0 < D₁) (hD : D₁ ≤ 1 - b * (1 - q)) (hC : 0 ≤ C) (h1 : |q' - q| ≤ C * ε)
    (h2 : |x * (1 - b * (1 - q')) - α * (1 - q')| ≤ ε) :
    |x - α * (1 - q) / (1 - b * (1 - q))| ≤
      ((1 + ((16 * β ^ 2 + 12) * β + 1) * C) / D₁ + (16 * β ^ 2 + 12)) * ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans h2
  have hβ : 0 ≤ β := hb0.trans hb
  have hDpos := hD₁.trans_le hD
  have hq1 := abs_le.1 hq'
  set B := 16 * β ^ 2 + 12 with hB
  have hB0 : 0 ≤ B := by positivity
  have hαq : α * (1 - q') ≤ 2 := (mul_le_mul hα1 (by linarith) (by linarith) one_pos.le).trans_eq
    (one_mul 2)
  have hxB := le_of_mul_sqrt_le_of_mul_pow_le one_le_two hx hbx hq'
    (by linarith : 0 ≤ 2 + ε) (by rw [pow_one]; linarith [(abs_le.1 h2).2])
  have hq0 : 0 ≤ 1 - q := by linarith [hq.2]
  rw [add_mul]
  rcases le_total ε 1 with hε1 | hε1
  · have h3 : |x * (1 - b * (1 - q)) - α * (1 - q)| ≤ (1 + (B * β + 1) * C) * ε := by
      have e : x * (1 - b * (1 - q)) - α * (1 - q) =
          (x * (1 - b * (1 - q')) - α * (1 - q')) - (x * b + α) * (q' - q) := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x * b + α)]
      calc _ ≤ ε + (B * β + 1) * (C * ε) := by
            gcongr
            linarith
        _ = _ := by ring
    rw [sub_div' hDpos.ne', abs_div, abs_of_pos hDpos, div_mul_eq_mul_div]
    exact (div_le_div₀ (by positivity) h3 hD₁ hD).trans (le_add_of_nonneg_right (by positivity))
  · have h3 : α * (1 - q) / (1 - b * (1 - q)) ≤ (1 + (B * β + 1) * C) / D₁ * ε := by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hε1)
      have h4 : α * (1 - q) ≤ 1 := (mul_le_of_le_one_left hq0 hα1).trans (by linarith [hq.1])
      have h5 : 0 ≤ (B * β + 1) * C := by positivity
      exact div_le_div₀ (by positivity) (by linarith) hD₁ hD
    have h4 : x ≤ B * ε := by
      have := mul_le_mul_of_nonneg_left hε1 (by positivity : 0 ≤ 16 * β ^ 2)
      linarith [(by rw [hB]; ring : B * ε = 16 * β ^ 2 * ε + 12 * ε)]
    have h5 : 0 ≤ α * (1 - q) / (1 - b * (1 - q)) := by positivity
    have h6 : 0 ≤ B * ε := by positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The means of `tanh` and of `tanh²` of a Gaussian field are Lipschitz in the variance. -/
private theorem exists_const_abs_integral_tanh_pow_sqrt_sub_le :
    ∃ K : ℝ, 0 < K ∧ ∀ j, (j = 1 ∨ j = 2) → ∀ {b a r r' : ℝ}, 0 ≤ b → 0 ≤ r → 0 ≤ r' →
      |∫ z, Real.tanh (b * √r' * z + a) ^ j ∂gaussianReal 0 1 -
        ∫ z, Real.tanh (b * √r * z + a) ^ j ∂gaussianReal 0 1| ≤ K * b ^ 2 * |r' - r| := by
  obtain ⟨K, hK, H⟩ := Real.exists_const_forall_iteratedDeriv_tanh_pow_le 2
  refine ⟨K / 2, by positivity, fun j hj {b a r r'} hb hr hr' => ?_⟩
  have hd (i : ℕ) (hi : i < 2) := (H j hj).1.hasDerivAt_iteratedDeriv (r := i) (mod_cast hi)
  have h := abs_integral_comp_sqrt_mul_gaussianReal_sub_le (hd 0 two_pos) (hd 1 one_lt_two)
    ((H j hj).2 2 le_rfl) (mul_nonneg (sq_nonneg b) hr) (mul_nonneg (sq_nonneg b) hr') a
  rw [iteratedDeriv_zero] at h
  have e : ∀ x z : ℝ, a + √(b ^ 2 * x) * z = b * √x * z + a := fun x z => by
    rw [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb, add_comm]
  simp only [e] at h
  refine h.trans_eq ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg b)]
  ring

/-- `𝔼 tanh²` is `2 β + 2 τ`-Lipschitz on the rectangle of the replica-symmetric map. -/
theorem abs_integral_tanh_sq_sub_le_mul_dist {β h τ : ℝ} (hβ : 0 ≤ β) {p p' : ℝ × ℝ}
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

/-- The denominator `1 - b (1 - q)`, for an overlap `q ≤ 1` that is close to `m²`, is bounded below
by a number that does not depend on the coupling `b ≤ β`. -/
theorem le_one_sub_mul_of_abs_sub_sq_le {β b m q : ℝ} (hβ : 0 ≤ β) (hb : b ≤ β) (hq1 : q ≤ 1)
    (hq : |q - m ^ 2| ≤ m ^ 2 / (2 * β ^ 2)) :
    1 - β * (1 - (m ^ 2 - m ^ 2 / (2 * β ^ 2))) ≤ 1 - b * (1 - q) := by
  have h1 := mul_le_mul_of_nonneg_right hb (sub_nonneg.2 hq1)
  linarith [mul_le_mul_of_nonneg_left (abs_le.1 hq).1 hβ]

/-- The lower bound of the denominator is positive as soon as the map contracts. -/
theorem IsHopfieldRSContraction.zero_lt_one_sub_mul {α β b h m τ : ℝ}
    (hC : IsHopfieldRSContraction α β b h m τ) :
    0 < 1 - β * (1 - (m ^ 2 - m ^ 2 / (2 * β ^ 2))) :=
  (hC.sqrt_div_lt _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)])).1

/-- **Bounds of `r` and `ρ` at the solution**, uniform in the load `α ≤ 1` and in the coupling
`b ≤ β`. -/
theorem IsHopfieldRSSolution.variance_le {α β b h m τ μ q r : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hC : IsHopfieldRSContraction α β b h m τ) (hS : IsHopfieldRSSolution α β b h m μ q r) :
    r ≤ 1 / (1 - β * (1 - (m ^ 2 - m ^ 2 / (2 * β ^ 2)))) ^ 2 ∧
      0 ≤ α * (1 - b * (1 - q) ^ 2) / (1 - b * (1 - q)) ^ 2 ∧
      α * (1 - b * (1 - q) ^ 2) / (1 - b * (1 - q)) ^ 2 ≤
        1 / (1 - β * (1 - (m ^ 2 - m ^ 2 / (2 * β ^ 2)))) ^ 2 := by
  have hD₁ := hC.zero_lt_one_sub_mul
  obtain ⟨hb0, hb⟩ := hC.coupling_mem
  obtain ⟨hq0, hq1⟩ := hS.overlap_mem_Icc
  have hD := le_one_sub_mul_of_abs_sub_sq_le (hb0.trans hb) hb hq1 hS.abs_overlap_sub_le
  have h1 : (1 - q) ^ 2 ≤ 1 - q := by
    rw [sq]
    exact mul_le_of_le_one_left (by linarith) (by linarith)
  have h2 : 0 ≤ 1 - b * (1 - q) ^ 2 := by linarith [mul_le_mul_of_nonneg_left h1 hb0]
  have h3 : 1 - b * (1 - q) ^ 2 ≤ 1 := by linarith [mul_nonneg hb0 (sq_nonneg (1 - q))]
  have h4 := pow_le_pow_left₀ hD₁.le hD 2
  refine ⟨?_, by positivity, div_le_div₀ zero_le_one ((mul_le_of_le_one_left h2 hα1).trans h3)
    (by positivity) h4⟩
  rw [hS.variance_eq]
  exact div_le_div₀ zero_le_one ((mul_le_of_le_one_left hq0 hα1).trans hq1) (by positivity) h4

/-- The overlap of a point of the rectangle is between `(m / 2)²` and `1`, and the denominator of
the third replica-symmetric equation is bounded below, uniformly in the coupling `b`. -/
private theorem IsHopfieldRSContraction.overlap_mem_and_le {α β b h m τ : ℝ} (hβ : 1 < β)
    (hC : IsHopfieldRSContraction α β b h m τ) {p : ℝ × ℝ}
    (hp : p ∈ Icc (m - m / 40, 0) (m + m / 40, τ)) :
    (m / 2) ^ 2 ≤ ∫ z, Real.tanh (p.2 * z + (β * p.1 + h)) ^ 2 ∂gaussianReal 0 1 ∧
      ∫ z, Real.tanh (p.2 * z + (β * p.1 + h)) ^ 2 ∂gaussianReal 0 1 ≤ 1 ^ 2 ∧
      1 - β * (1 - (m ^ 2 - m ^ 2 / (2 * β ^ 2))) ≤
        1 - b * (1 - ∫ z, Real.tanh (p.2 * z + (β * p.1 + h)) ^ 2 ∂gaussianReal 0 1) := by
  have h0 := hC.abs_overlap_sub_le _ hp
  have h1 := (abs_le.1 h0).1
  have h2 : m ^ 2 / (2 * β ^ 2) ≤ m ^ 2 / 2 := by
    gcongr
    nlinarith
  have h3 : 0 ≤ ∫ z, (1 - Real.tanh (p.2 * z + (β * p.1 + h)) ^ 2) ∂gaussianReal 0 1 :=
    integral_nonneg fun z => sub_nonneg.2 (abs_le.1 (Real.abs_tanh_sq_le_one _)).2
  rw [integral_one_sub_tanh_sq_mul_add_gaussianReal] at h3
  exact ⟨by nlinarith, by linarith,
    le_one_sub_mul_of_abs_sub_sq_le (by linarith) hC.coupling_mem.2 (by linarith) h0⟩

/-- **Approximate fixed points of the replica-symmetric map.** Let the point `(μ', t)` of the
rectangle have the standard deviation `t = b √(α Q) / (1 - b (1 - Q))`, and let `μ' = 𝔼 tanh Y` and
`Q = 𝔼 tanh² Y` hold up to `δ` for `Y = t z + β μ' + h`. Then `μ'` and `Q` are within a multiple of
`δ` of the solution. -/
private theorem IsHopfieldRSContraction.abs_sub_le_of_abs_sub_map_le {α β b h m τ μ q r μ' t Q : ℝ}
    {D₁ δ : ℝ} (hβ : 1 < β) (hm : 0 < m) (hτβ : τ ≤ β) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hC : IsHopfieldRSContraction α β b h m τ) (hS : IsHopfieldRSSolution α β b h m μ q r)
    (hD₁ : D₁ = 1 - β * (1 - (m ^ 2 - m ^ 2 / (2 * β ^ 2))))
    (hp : (μ', t) ∈ Icc (m - m / 40, 0) (m + m / 40, τ)) (hQ : (m / 2) ^ 2 ≤ Q)
    (hD : D₁ ≤ 1 - b * (1 - Q)) (ht : t = b * √(α * Q) / (1 - b * (1 - Q)))
    (h1 : |μ' - ∫ z, Real.tanh (t * z + (β * μ' + h)) ∂gaussianReal 0 1| ≤ δ)
    (h2 : |Q - ∫ z, Real.tanh (t * z + (β * μ' + h)) ^ 2 ∂gaussianReal 0 1| ≤ δ) :
    |μ' - μ| ≤ 4 / m ^ 2 * (1 + β * (1 / (2 * (m / 2) * D₁) + 1 * β / D₁ ^ 2)) * δ ∧
      |Q - q| ≤
        (1 + 4 * β * (4 / m ^ 2 * (1 + β * (1 / (2 * (m / 2) * D₁) + 1 * β / D₁ ^ 2)))) * δ := by
  have hβ0 : 0 < β := by linarith
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h1
  have hD₁0 : 0 < D₁ := hD₁ ▸ hC.zero_lt_one_sub_mul
  obtain ⟨hb0, hb⟩ := hC.coupling_mem
  obtain ⟨hp₀, hfix⟩ := hC.isFixedPt_of_isHopfieldRSSolution hS
  obtain ⟨hR0, hR1, hR⟩ := hC.overlap_mem_and_le hβ hp
  rw [← hD₁] at hR
  set Λ := 1 / (2 * (m / 2) * D₁) + 1 * β / D₁ ^ 2 with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set R := ∫ z, Real.tanh (t * z + (β * μ' + h)) ^ 2 ∂gaussianReal 0 1 with hRdef
  have hd : dist (μ', t) (μ, b * √r) ≤ 4 / m ^ 2 * (1 + β * Λ) * δ := by
    refine (hC.dist_le_of_isFixedPt hm hp hp₀ hfix).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by positivity)
    · rw [hopfieldRSMap_def, Real.dist_eq]
      exact h1.trans (le_mul_of_one_le_left hδ (le_add_of_nonneg_right (by positivity)))
    · rw [hopfieldRSMap_def, Real.dist_eq]
      simp only [← hRdef]
      rw [ht]
      have h3 : β * √α ≤ β := mul_le_of_le_one_right hβ0.le (Real.sqrt_le_one.mpr hα1)
      calc _ ≤ _ := abs_mul_sqrt_mul_div_sub_le hα hb0 hb (half_pos hm) zero_le_one hD₁0 hQ hR0
            hR1 hD hR
        _ ≤ β * Λ * δ := by rw [← hΛ]; gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hδ
  have hov := abs_integral_tanh_sq_sub_le_mul_dist (h := h) hβ0.le (p := (μ, b * √r))
    (p' := (μ', t)) ⟨hp₀.1.2, hp₀.2.2⟩ ⟨hp.1.2, hp.2.2⟩
  simp only [hS.overlap_eq, ← hRdef] at hov
  have h3 : (2 * β + 2 * τ) * dist (μ', t) (μ, b * √r) ≤
      4 * β * (4 / m ^ 2 * (1 + β * Λ) * δ) :=
    mul_le_mul (by linarith) hd dist_nonneg (by positivity)
  exact ⟨(le_max_left _ _).trans hd, (abs_sub_le _ _ _).trans
    ((add_le_add h2 (hov.trans h3)).trans_eq (by ring))⟩

/-- Let `(μ', b √r')` lie in the rectangle, let `μ' = 𝔼 tanh Y` hold up to `ε`, and let `r'` be
within `A ε` of the value `r₁ = α Q / (1 - b (1 - Q))²` given by the overlap `Q = 𝔼 tanh² Y`. Then
`μ'` and `Q` are within a multiple of `ε` of the solution.

The proof replaces `r'` by `r₁`. The equations are Lipschitz in the variance `b² r'`, so `(μ', r₁)`
is still an approximate solution, and `b √r₁` is a smooth function of an overlap that is bounded
away from `0`. This avoids the square root of `r'`, which may vanish. -/
private theorem IsHopfieldRSContraction.exists_const_abs_magnetization_sub_le {β h m τ : ℝ}
    (hβ : 1 < β) (hm : 0 < m) (hτβ : τ ≤ β) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α b μ q r : ℝ}, 0 ≤ α → α ≤ 1 → IsHopfieldRSContraction α β b h m τ →
      IsHopfieldRSSolution α β b h m μ q r → ∀ {μ' r' Q ε : ℝ}, 0 ≤ r' →
      (μ', b * √r') ∈ Icc (m - m / 40, 0) (m + m / 40, τ) →
      |μ' - ∫ z, Real.tanh (b * √r' * z + (β * μ' + h)) ∂gaussianReal 0 1| ≤ ε →
      ∫ z, Real.tanh (b * √r' * z + (β * μ' + h)) ^ 2 ∂gaussianReal 0 1 = Q →
      |r' - α * Q / (1 - b * (1 - Q)) ^ 2| ≤ A * ε →
      |μ' - μ| ≤ C * ε ∧ |Q - q| ≤ C * ε := by
  have hβ0 : 0 < β := by linarith
  obtain ⟨K, hK, hKtanh⟩ := exists_const_abs_integral_tanh_pow_sqrt_sub_le
  obtain ⟨D₁, hD₁⟩ : ∃ D₁, D₁ = 1 - β * (1 - (m ^ 2 - m ^ 2 / (2 * β ^ 2))) := ⟨_, rfl⟩
  set A₂ := K * β ^ 2 * A with hA₂
  have hA₂0 : 0 ≤ A₂ := by positivity
  set X := 4 / m ^ 2 * (1 + β * (1 / (2 * (m / 2) * |D₁|) + 1 * β / |D₁| ^ 2)) with hX
  refine ⟨(X + (1 + 4 * β * X)) * (1 + A₂), by positivity, ?_⟩
  intro α b μ q r hα hα1 hC hS μ' r' Q ε hr' hp e1 hQ e4
  obtain ⟨hb0, hb⟩ := hC.coupling_mem
  have hε : 0 ≤ ε := (abs_nonneg _).trans e1
  have hD₁0 : 0 < D₁ := hD₁ ▸ hC.zero_lt_one_sub_mul
  obtain ⟨hQ0, -, hD⟩ := hC.overlap_mem_and_le hβ hp
  have hadm := (hC.sqrt_div_lt _ (hC.abs_overlap_sub_le _ hp)).2.le
  simp only [hQ, ← hD₁] at hQ0 hD hadm
  have hQnn : 0 ≤ Q := (sq_nonneg _).trans hQ0
  -- the corrected value of `r'`
  set r₁ := α * Q / (1 - b * (1 - Q)) ^ 2 with hr₁
  have hr₁0 : 0 ≤ r₁ := by positivity
  have ht : b * √r₁ = b * √(α * Q) / (1 - b * (1 - Q)) := by
    rw [hr₁, Real.sqrt_div (by positivity), Real.sqrt_sq (hD₁0.trans_le hD).le, mul_div_assoc]
  have hvar : ∀ j, (j = 1 ∨ j = 2) →
      |∫ z, Real.tanh (b * √r' * z + (β * μ' + h)) ^ j ∂gaussianReal 0 1 -
        ∫ z, Real.tanh (b * √r₁ * z + (β * μ' + h)) ^ j ∂gaussianReal 0 1| ≤ A₂ * ε :=
    fun j hj => (hKtanh j hj hb0 hr₁0 hr').trans (by rw [hA₂, mul_assoc _ A]; gcongr)
  have e5 := hvar 1 (.inl rfl)
  have e7 := hvar 2 (.inr rfl)
  rw [hQ] at e7
  simp only [pow_one] at e5
  obtain ⟨s1, s2⟩ := hC.abs_sub_le_of_abs_sub_map_le hβ hm hτβ hα hα1 hS hD₁ (t := b * √r₁)
    (δ := (1 + A₂) * ε) ⟨⟨hp.1.1, by positivity⟩, hp.2.1, ht.trans_le hadm⟩ hQ0 hD ht
    (((abs_sub_le _ _ _).trans (add_le_add e1 e5)).trans_eq (by ring))
    (e7.trans (mul_le_mul_of_nonneg_right (by linarith) hε))
  rw [abs_of_pos hD₁0] at hX
  rw [← hX] at s1 s2
  have hX0 : 0 ≤ X := by positivity
  rw [mul_assoc]
  exact ⟨s1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (by positivity)), s2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hX0)
    (by positivity))⟩

/-- The value `ρ = α (1 - b (1 - q)²) / (1 - b (1 - q))²` is the sum of `r` and of
`α (1 - q) / (1 - b (1 - q))`. -/
private theorem sub_variance_eq {α b q r x y : ℝ} (hr : r = α * q / (1 - b * (1 - q)) ^ 2)
    (hD : 1 - b * (1 - q) ≠ 0) : x - α * (1 - b * (1 - q) ^ 2) / (1 - b * (1 - q)) ^ 2 =
      (y - r) + (x - y - α * (1 - q) / (1 - b * (1 - q))) := by
  rw [hr]
  field_simp
  ring

/-- **An approximate solution of the replica-symmetric equations is close to the exact one.** The
constant `C` depends on `β`, `h` and `m` only, not on the load `α ∈ [0, 1]` or on the coupling
`b ∈ [0, β]` of the patterns other than the first one. If `(μ', b √r')` lies in the rectangle,
`b √ρ' ≤ β`, and `(μ', q', ρ', r')` solves the four equations up to `ε`, then its distance to the
solution is at most `C ε`; here `ρ = α (1 - b (1 - q)²) / (1 - b (1 - q))²`. -/
theorem IsHopfieldRSContraction.exists_const_abs_sub_le {β h m τ : ℝ} (hβ : 1 < β) (hm : 0 < m)
    (hτβ : τ ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α b μ q r : ℝ}, 0 ≤ α → α ≤ 1 → IsHopfieldRSContraction α β b h m τ →
      IsHopfieldRSSolution α β b h m μ q r → ∀ {μ' q' ρ' r' ε : ℝ}, 0 ≤ r' → r' ≤ ρ' → |q'| ≤ 1 →
      (μ', b * √r') ∈ Icc (m - m / 40, 0) (m + m / 40, τ) → b * √ρ' ≤ β →
      |μ' - ∫ z, Real.tanh (b * √r' * z + (β * μ' + h)) ∂gaussianReal 0 1| ≤ ε →
      |q' - ∫ z, Real.tanh (b * √r' * z + (β * μ' + h)) ^ 2 ∂gaussianReal 0 1| ≤ ε →
      |(ρ' - r') * (1 - b * (1 - q')) - α * (1 - q')| ≤ ε →
      |r' * (1 - b * (1 - q')) ^ 2 - α * q'| ≤ ε →
      |μ' - μ| ≤ C * ε ∧ |q' - q| ≤ C * ε ∧
        |ρ' - α * (1 - b * (1 - q) ^ 2) / (1 - b * (1 - q)) ^ 2| ≤ C * ε ∧ |r' - r| ≤ C * ε := by
  have hβ0 : 0 < β := by linarith
  set D₁ := 1 - β * (1 - (m ^ 2 - m ^ 2 / (2 * β ^ 2))) with hD₁def
  set A := (2 + (16 * β ^ 2 + 8) * (β * (2 + 4 * β))) / D₁ ^ 2 + (16 * β ^ 2 + 8) with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨C, hC0, H⟩ := exists_const_abs_magnetization_sub_le (h := h) hβ hm hτβ hA0.le
  set A₃ := (1 + ((16 * β ^ 2 + 12) * β + 1) * (1 + C)) / |D₁| + (16 * β ^ 2 + 12) with hA₃
  refine ⟨1 + C + A + A * C + A₃, by positivity, ?_⟩
  intro α b μ q r hα hα1 hC hS μ' q' ρ' r' ε hr' hrρ hq' hp hbρ e1 e2 e3 e4
  obtain ⟨hb0, hb⟩ := hC.coupling_mem
  have hε : 0 ≤ ε := (abs_nonneg _).trans e1
  have hD₁ : 0 < D₁ := hC.zero_lt_one_sub_mul
  obtain ⟨hQ0, hQ1, hD⟩ := hC.overlap_mem_and_le hβ hp
  set Q := ∫ z, Real.tanh (b * √r' * z + (β * μ' + h)) ^ 2 ∂gaussianReal 0 1 with hQ
  have hQ0' : 0 ≤ Q := (sq_nonneg _).trans hQ0
  rw [one_pow] at hQ1
  have hr'Q := abs_sub_mul_div_sq_le hα hα1 hb0 hb hr' (hp.2.2.trans hτβ) hq' hQ0' hQ1 hD₁ hD e2 e4
  obtain ⟨s1, s2⟩ := H hα hα1 hC hS hr' hp e1 hQ.symm hr'Q
  have hq := hS.overlap_mem_Icc
  have hDq : D₁ ≤ 1 - b * (1 - q) :=
    le_one_sub_mul_of_abs_sub_sq_le hβ0.le hb hq.2 hS.abs_overlap_sub_le
  have hq'q : |q' - q| ≤ (1 + C) * ε := by
    rw [add_mul, one_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add e2 s2)
  -- the overlap `q` of the solution and `Q` give close values of the variance
  have hr : |r - α * Q / (1 - b * (1 - Q)) ^ 2| ≤ A * (C * ε) :=
    abs_sub_mul_div_sq_le hα hα1 hb0 hb (hS.variance_nonneg hα)
      ((hC.isFixedPt_of_isHopfieldRSSolution hS).1.2.2.trans hτβ)
      (abs_le.2 ⟨by linarith [hq.1], hq.2⟩) hQ0' hQ1 hD₁ hD (abs_sub_comm q Q ▸ s2) (by
        rw [hS.variance_eq, div_mul_cancel₀ _ (pow_ne_zero 2 (hD₁.trans_le hDq).ne'), sub_self,
          abs_zero]
        positivity)
  have hr'r : |r' - r| ≤ (A + A * C) * ε := by
    rw [abs_sub_comm] at hr
    exact ((abs_sub_le _ _ _).trans (add_le_add hr'Q hr)).trans_eq (by ring)
  have hx := abs_sub_mul_div_le hα hα1 hb0 hb (sub_nonneg.2 hrρ)
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_self _ hr')) hb0).trans hbρ) hq' hq hD₁
    hDq (by positivity) hq'q e3
  rw [← abs_of_pos hD₁, ← hA₃] at hx
  have hle {a : ℝ} (ha : a ≤ 1 + C + A + A * C + A₃) : a * ε ≤ (1 + C + A + A * C + A₃) * ε :=
    mul_le_mul_of_nonneg_right ha hε
  have hAC : 0 < A * C := by positivity
  have hA₃0 : 0 < A₃ := by positivity
  refine ⟨s1.trans (hle (by linarith)), hq'q.trans (hle (by linarith)), ?_,
    hr'r.trans (hle (by linarith))⟩
  rw [sub_variance_eq hS.variance_eq (hD₁.trans_le hDq).ne' (y := r')]
  refine (abs_add_le _ _).trans ((add_le_add hr'r hx).trans ?_)
  rw [← add_mul]
  exact hle (by linarith)

end SpinGlasses
