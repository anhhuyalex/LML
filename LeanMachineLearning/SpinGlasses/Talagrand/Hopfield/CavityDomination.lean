/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CavityPathDerivative
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteReplicaTiltedUnits
public import LeanMachineLearning.ForMathlib.Probability.Moments.SignExpMoment
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.MaxMagnetization

/-!
# Talagrand, Lemma 4.6.5: from the cavity path back to the Gibbs measure

In the approximate integration by parts of Section 4.6 the error terms are averages under the
cavity path `hopfieldCavityPath` at an interior time `t`, while the final estimates are stated for
the Gibbs measure. This file proves Talagrand's Lemma 4.6.5 at a fixed value of the cavity
disorder: the cavity configurations `ρ` carry the Gibbs weight `count.tilted A` of the system with
`N - 1` spins, the last spin is `ε`, and the averages `E₀` are over the signs `η_k` and the
Gaussian `z` that drive the cavity field.

## Main results

* `integral_integral_prod_exp_abs_hopfieldCavityField_le`: the exponential moment (4.206) of the
  cavity field, `E₀ ∏_r e^{c |Y(ρ_r)|} ≤ 2^{|R|} exp(K T)`, with some coordinates of `η` frozen.
* `integral_integral_integral_pi_hopfieldCavityPath_le`: the upper bound (4.205)–(4.207),
  `E₀ ν_t(f) ≤ K ⟨(E₀ (∑_ε f)²)^{1/2}⟩_-`.
* `integral_pi_count_tilted_le_integral_integral_pi_hopfieldCavityPath_one`: the lower bound
  `⟨F⟩_- ≤ K E₀ ⟨F⟩` comparing the cavity average with the Gibbs average (the path at `t = 1`).
* `integral_integral_integral_pi_hopfieldCavityPath_le_gibbs`: their combination, (4.202) at
  fixed cavity disorder, with constant `exp(C₀ + C₁ T)`.
* `integral_le_of_le_exp_mul_iSup_norm_sq_hopfieldMagnetization`: (4.204), the removal of
  `exp(C₁ T⁻)` under the cavity disorder.

## Differences with the book

* The book bounds `E₀ ∏_{ℓ ≤ n} ch² Y_ℓ` through Hölder's inequality and `n ≤ 3`. Here
  `∏_r e^{|y_r|} ≤ ∑_σ e^{∑_r σ_r y_r}` (`prod_exp_abs_le_sum_exp_sum_units_mul`) reduces the
  product to sign and Gaussian moment generating functions, so any number of replicas works.
* The book's `ξ^ℓ` (the last spins) are summed over explicitly: the observable is a function of
  `(ρ_r, ε_r)` and `∑_ε` appears inside the square root.
* The signs `η_k` for `k` in a finite set `J` may be frozen at values in `[-1, 1]`, which is how
  they appear after the approximate integration by parts of Lemma 4.6.4.
* The book's step `E₀ (1 / X) ≥ 1 / E₀ X` is the tangent-line bound `1 / X ≥ 2 / M - X / M²`.
* The constants are explicit, with `T` any bound for `sup_ρ ∑_{k ∈ s} u_k(ρ)²` (the book's
  `T⁻`).
* In (4.204) the book chooses `L` large; here `L = 28`, and the tail term keeps an explicit
  constant `exp(C₀ + 4 C₁ (3 + 4 C₁))` in front of `e^{-N}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

variable {α κ : Type*}

/-- **Exponential moment of the cavity field** (Talagrand, (4.206)). Let `e` be uniform signs with
the coordinates in `J` frozen at values `x_k ∈ [-1, 1]`, let `z` be standard Gaussian, and let
`Y(ρ) = β (√t ∑_{k ∈ s} η_k u_k(ρ) + √(1-t) a z + t w(ρ) + (1-t) μ) + h` be the cavity field for
`t ∈ [0, 1]`. For configurations `ρ_r`, `r ∈ R`, with `|w(ρ_r)| ≤ C_w` and
`∑_{k ∈ s} u_k(ρ_r)² ≤ T`, and `c ≥ 0`, `E ∏_r e^{c |Y(ρ_r)|}` is at most `2^{|R|}` times
`exp(c |R| (|β| (C_w + |μ|) + |h|) + |J| / 2 + (|J| + 1) c² β² |R|² T / 2 + c² β² a² |R|² / 2)`.
The book uses Hölder's inequality over the replicas; here `∏_r e^{|y_r|}` is expanded over signs
(`prod_exp_abs_le_sum_exp_sum_units_mul`), so no restriction on `|R|` is needed. -/
theorem integral_integral_prod_exp_abs_hopfieldCavityField_le [Fintype κ] [DecidableEq κ]
    {R : Type*} [Fintype R] (u : κ → α → ℝ) (w : α → ℝ) (s : Finset κ)
    (β h μ a : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (J : Finset κ) (x : κ → ℝ)
    (hx : ∀ k ∈ J, |x k| ≤ 1) {c Cw T : ℝ} (hc : 0 ≤ c) (ρ : R → α)
    (hw : ∀ r, |w (ρ r)| ≤ Cw) (hT : ∀ r, ∑ k ∈ s, u k (ρ r) ^ 2 ≤ T) :
    ∫ e, ∫ z, ∏ r, Real.exp (c * |β * (√t * ∑ k ∈ s, (if k ∈ J then x k else ((e k : ℤ) : ℝ)) *
        u k (ρ r) + √(1 - t) * a * z + t * w (ρ r) + (1 - t) * μ) + h|)
        ∂(gaussianReal 0 1) ∂(Measure.pi fun _ : κ => uniformOn (Set.univ : Set ℤˣ)) ≤
      2 ^ Fintype.card R * Real.exp (c * Fintype.card R * (|β| * (Cw + |μ|) + |h|) +
        J.card / 2 + (J.card + 1) * (c ^ 2 * β ^ 2 * Fintype.card R ^ 2 * T) / 2 +
        c ^ 2 * β ^ 2 * a ^ 2 * Fintype.card R ^ 2 / 2) := by
  classical
  set n : ℝ := (Fintype.card R : ℝ) with hn
  set L : Measure (κ → ℤˣ) := Measure.pi fun _ : κ => uniformOn (Set.univ : Set ℤˣ)
  let η : (κ → ℤˣ) → κ → ℝ := fun e k => if k ∈ J then x k else ((e k : ℤ) : ℝ)
  let Y : (κ → ℤˣ) → ℝ → R → ℝ := fun e z r => β * (√t * ∑ k ∈ s, η e k * u k (ρ r) +
    √(1 - t) * a * z + t * w (ρ r) + (1 - t) * μ) + h
  let b : (R → ℤˣ) → κ → ℝ := fun σ k =>
    if k ∈ s then c * β * √t * ∑ r, ((σ r : ℤ) : ℝ) * u k (ρ r) else 0
  let l : (R → ℤˣ) → ℝ := fun σ => c * β * √(1 - t) * a * ∑ r, ((σ r : ℤ) : ℝ)
  let D : (R → ℤˣ) → ℝ := fun σ =>
    c * ∑ r, ((σ r : ℤ) : ℝ) * (β * (t * w (ρ r) + (1 - t) * μ) + h)
  set B : ℝ := c ^ 2 * β ^ 2 * n ^ 2 * T with hB
  set E : ℝ := c * n * (|β| * (Cw + |μ|) + |h|) + J.card / 2 + (J.card + 1) * B / 2 +
    c ^ 2 * β ^ 2 * a ^ 2 * n ^ 2 / 2 with hE
  have hsq : ∀ σ : R → ℤˣ, ∀ r, ((σ r : ℤ) : ℝ) ^ 2 = 1 := fun σ r => Int.units_cast_sq _
  -- the exponent splits into a sign part, a Gaussian part and a constant
  have hdec : ∀ σ e z, ∑ r, ((σ r : ℤ) : ℝ) * (c * Y e z r) =
      (∑ k, η e k * b σ k) + l σ * z + D σ := by
    intro σ e z
    have hb : ∑ k, η e k * b σ k =
        ∑ k ∈ s, η e k * (c * β * √t * ∑ r, ((σ r : ℤ) : ℝ) * u k (ρ r)) := by
      simp only [b, mul_ite, mul_zero]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hr : ∀ r, ((σ r : ℤ) : ℝ) * (c * Y e z r) =
        ∑ k ∈ s, η e k * (c * β * √t * (((σ r : ℤ) : ℝ) * u k (ρ r))) +
          c * β * √(1 - t) * a * ((σ r : ℤ) : ℝ) * z +
          c * (((σ r : ℤ) : ℝ) * (β * (t * w (ρ r) + (1 - t) * μ) + h)) := fun r => by
      have : ∑ k ∈ s, η e k * (c * β * √t * (((σ r : ℤ) : ℝ) * u k (ρ r))) =
          c * β * √t * ((σ r : ℤ) : ℝ) * ∑ k ∈ s, η e k * u k (ρ r) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this]
      simp only [Y]
      ring
    rw [Finset.sum_congr rfl fun r _ => hr r, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_comm, hb]
    simp only [l, D, ← Finset.mul_sum, ← Finset.sum_mul]
  have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  -- a sum of signs times numbers, squared, is at most `n` times the sum of the squares
  have hcs : ∀ (σ : R → ℤˣ) (y : R → ℝ), (∑ r, ((σ r : ℤ) : ℝ) * y r) ^ 2 ≤ n * ∑ r, y r ^ 2 :=
    fun σ y => by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun r => ((σ r : ℤ) : ℝ) * y r)
      simpa only [mul_pow, hsq, one_mul, Finset.card_univ, hn] using this
  have hbsq : ∀ σ, ∑ k, b σ k ^ 2 ≤ B := fun σ => by
    have e1 : ∑ k, b σ k ^ 2 = c ^ 2 * β ^ 2 * t *
        ∑ k ∈ s, (∑ r, ((σ r : ℤ) : ℝ) * u k (ρ r)) ^ 2 := by
      simp only [b, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ht.1]
    have e2 : ∑ k ∈ s, (∑ r, ((σ r : ℤ) : ℝ) * u k (ρ r)) ^ 2 ≤ n * (n * T) := by
      calc ∑ k ∈ s, (∑ r, ((σ r : ℤ) : ℝ) * u k (ρ r)) ^ 2
          ≤ ∑ k ∈ s, n * ∑ r, u k (ρ r) ^ 2 := Finset.sum_le_sum fun k _ => hcs σ _
        _ = n * ∑ r, ∑ k ∈ s, u k (ρ r) ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ n * ∑ _r : R, T := by gcongr with r; exact hT r
        _ = n * (n * T) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [e1, hB]
    calc c ^ 2 * β ^ 2 * t * ∑ k ∈ s, (∑ r, ((σ r : ℤ) : ℝ) * u k (ρ r)) ^ 2
        ≤ c ^ 2 * β ^ 2 * 1 * (n * (n * T)) := by gcongr; exact ht.2
      _ = c ^ 2 * β ^ 2 * n ^ 2 * T := by ring
  have hl : ∀ σ, l σ ^ 2 ≤ c ^ 2 * β ^ 2 * a ^ 2 * n ^ 2 := fun σ => by
    have h1 := hcs σ fun _ => 1
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn] at h1
    simp only [l]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt ht1]
    calc c ^ 2 * β ^ 2 * (1 - t) * a ^ 2 * (∑ r, ((σ r : ℤ) : ℝ)) ^ 2
        ≤ c ^ 2 * β ^ 2 * 1 * a ^ 2 * (n * n) := by gcongr; linarith [ht.1]
      _ = _ := by ring
  have hD : ∀ σ, D σ ≤ c * n * (|β| * (Cw + |μ|) + |h|) := fun σ => by
    have hterm : ∀ r, ((σ r : ℤ) : ℝ) * (β * (t * w (ρ r) + (1 - t) * μ) + h) ≤
        |β| * (Cw + |μ|) + |h| := fun r => by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_unit_intCast, one_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg ht1]
      have := hw r
      nlinarith [abs_nonneg (w (ρ r)), abs_nonneg μ, ht.1, ht.2]
    simp only [D]
    calc c * ∑ r, ((σ r : ℤ) : ℝ) * (β * (t * w (ρ r) + (1 - t) * μ) + h)
        ≤ c * ∑ _r : R, (|β| * (Cw + |μ|) + |h|) := by gcongr with r; exact hterm r
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]; ring
  have hJ : ∀ σ, ∑ k ∈ J, |b σ k| ≤ J.card / 2 + J.card * B / 2 := fun σ => by
    have hk : ∀ k, |b σ k| ≤ (1 + B) / 2 := fun k => by
      have h1 : b σ k ^ 2 ≤ B := (Finset.single_le_sum (fun k _ => sq_nonneg (b σ k))
        (Finset.mem_univ k)).trans (hbsq σ)
      linarith [sq_nonneg (|b σ k| - 1), sq_abs (b σ k)]
    calc ∑ k ∈ J, |b σ k| ≤ ∑ _k ∈ J, (1 + B) / 2 := Finset.sum_le_sum fun k _ => hk k
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- the integrals
  have hpt : ∀ e z, ∏ r, Real.exp (c * |Y e z r|) ≤
      ∑ σ : R → ℤˣ, Real.exp ((∑ k, η e k * b σ k) + l σ * z + D σ) := fun e z => by
    have := prod_exp_abs_le_sum_exp_sum_units_mul (fun r => c * Y e z r)
    simp only [abs_mul, abs_of_nonneg hc] at this
    simpa only [hdec] using this
  have hexp : ∀ e σ z, Real.exp ((∑ k, η e k * b σ k) + l σ * z + D σ) =
      Real.exp ((∑ k, η e k * b σ k) + D σ) * Real.exp (l σ * z) := fun e σ z => by
    rw [← Real.exp_add]
    congr 1
    ring
  have hzint : ∀ e σ, Integrable (fun z => Real.exp ((∑ k, η e k * b σ k) + l σ * z + D σ))
      (gaussianReal 0 1) := fun e σ => by
    simp only [hexp]
    exact (integrable_exp_mul_gaussianReal (l σ)).const_mul _
  have hz : ∀ e σ, ∫ z, Real.exp ((∑ k, η e k * b σ k) + l σ * z + D σ) ∂(gaussianReal 0 1) =
      Real.exp (D σ) * Real.exp (l σ ^ 2 / 2) * Real.exp (∑ k, η e k * b σ k) := fun e σ => by
    simp only [hexp]
    rw [integral_const_mul, integral_exp_mul_gaussianReal_zero_one, Real.exp_add]
    ring
  calc ∫ e, ∫ z, ∏ r, Real.exp (c * |Y e z r|) ∂(gaussianReal 0 1) ∂L
      ≤ ∫ e, ∑ σ : R → ℤˣ, Real.exp (D σ) * Real.exp (l σ ^ 2 / 2) *
          Real.exp (∑ k, η e k * b σ k) ∂L := by
        refine integral_mono Integrable.of_finite Integrable.of_finite fun e => ?_
        refine (integral_mono_of_nonneg (ae_of_all _ fun z =>
          Finset.prod_nonneg fun r _ => (Real.exp_pos _).le)
          (integrable_finsetSum _ fun σ _ => hzint e σ) (ae_of_all _ fun z => hpt e z)).trans_eq ?_
        rw [integral_finsetSum _ fun σ _ => hzint e σ]
        exact Finset.sum_congr rfl fun σ _ => hz e σ
    _ = ∑ σ : R → ℤˣ, Real.exp (D σ) * Real.exp (l σ ^ 2 / 2) *
          ∫ e, Real.exp (∑ k, η e k * b σ k) ∂L := by
        rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
        exact Finset.sum_congr rfl fun σ _ => integral_const_mul _ _
    _ ≤ ∑ σ : R → ℤˣ, Real.exp (D σ) * Real.exp (l σ ^ 2 / 2) *
          Real.exp (∑ k ∈ J, |b σ k| + ∑ k, b σ k ^ 2 / 2) :=
        Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
          (integral_pi_uniformOn_exp_sum_mul_le J x (b σ) hx) (by positivity)
    _ ≤ ∑ _σ : R → ℤˣ, Real.exp E := Finset.sum_le_sum fun σ _ => by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h2 : ∑ k, b σ k ^ 2 / 2 = (∑ k, b σ k ^ 2) / 2 := by rw [Finset.sum_div]
        rw [h2, hE]
        linarith [hD σ, hl σ, hJ σ, hbsq σ]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_units_int,
          nsmul_eq_mul, hE, hB, hn]
        push_cast
        ring

/-- A product of exponentials of absolute values of affine functions of a standard Gaussian is
integrable. -/
theorem integrable_prod_exp_abs_add_mul_gaussianReal {R : Type*} [Fintype R] {c : ℝ}
    (hc : 0 ≤ c) (L m : R → ℝ) :
    Integrable (fun z => ∏ r, Real.exp (c * |L r + m r * z|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_abs_gaussianReal (c * ∑ r, |m r|)).const_mul
    (Real.exp (c * ∑ r, |L r|))).mono'
    (continuous_finsetProd _ fun r _ => by fun_prop).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun r _ => (Real.exp_pos _).le), ← Real.exp_sum,
    ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  calc c * |L r + m r * z| ≤ c * (|L r| + |m r| * |z|) := by
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans_eq ?_) hc
        rw [abs_mul]
    _ = _ := by ring

/-- **Talagrand (4.205)–(4.206) at fixed cavity disorder.** Let the signs be uniform with the
coordinates in `J` frozen at `x_k ∈ [-1, 1]` and let `z` be standard Gaussian. For a nonnegative
observable `f(e, z, σ)` of `|R|` replicas, square integrable in `z`, the average of `f` under the
cavity path is at most `√(K / 4^{|R|})` times the cavity average (under `count.tilted A`) of
`(E_{e,z} (∑_ε f(e, z, (ρ, ε)))²)^{1/2}`, where `K` is the exponential moment bound of
`integral_integral_prod_exp_abs_hopfieldCavityField_le` with `c = 2`; `C_w` bounds `|w|` and
`T` bounds `∑_{k ∈ s} u_k²` (the book's `T⁻`). -/
theorem integral_integral_integral_pi_hopfieldCavityPath_le [Fintype κ] [DecidableEq κ]
    [MeasurableSpace α] [Finite α] [MeasurableSingletonClass α] [Nonempty α]
    {R : Type*} [Fintype R] [DecidableEq R] (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ)
    (s : Finset κ) (β h μ a : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (J : Finset κ)
    (x : κ → ℝ) (hx : ∀ k ∈ J, |x k| ≤ 1) {Cw T : ℝ} (hw : ∀ y, |w y| ≤ Cw)
    (hT : ∀ y, ∑ k ∈ s, u k y ^ 2 ≤ T) {f : (κ → ℤˣ) → ℝ → (R → α × ℤˣ) → ℝ}
    (hf : ∀ e z σ, 0 ≤ f e z σ) (hf2 : ∀ e σ, MemLp (fun z => f e z σ) 2 (gaussianReal 0 1))
    {η : (κ → ℤˣ) → κ → ℝ} (hη : η = fun e k => if k ∈ J then x k else ((e k : ℤ) : ℝ))
    {L : Measure (κ → ℤˣ)} (hL : L = Measure.pi fun _ : κ => uniformOn (Set.univ : Set ℤˣ)) :
    ∫ e, ∫ z, ∫ σ, f e z σ
        ∂(Measure.pi fun _ : R => hopfieldCavityPath A u w s β h μ a t (η e) z)
        ∂(gaussianReal 0 1) ∂L ≤
      √(2 ^ Fintype.card R * Real.exp (2 * Fintype.card R * (|β| * (Cw + |μ|) + |h|) +
          J.card / 2 + (J.card + 1) * (2 ^ 2 * β ^ 2 * Fintype.card R ^ 2 * T) / 2 +
          2 ^ 2 * β ^ 2 * a ^ 2 * Fintype.card R ^ 2 / 2) / 4 ^ Fintype.card R) *
      ∫ ρ, √(∫ e, ∫ z, (∑ ε : R → ℤˣ, f e z fun r => (ρ r, ε r)) ^ 2 ∂(gaussianReal 0 1) ∂L)
        ∂(Measure.pi fun _ : R => Measure.count.tilted A) := by
  subst hL hη
  set η : (κ → ℤˣ) → κ → ℝ := fun e k => if k ∈ J then x k else ((e k : ℤ) : ℝ)
  set L : Measure (κ → ℤˣ) := Measure.pi fun _ : κ => uniformOn (Set.univ : Set ℤˣ)
  have := Fintype.ofFinite α
  set K : ℝ := 2 ^ Fintype.card R * Real.exp (2 * Fintype.card R * (|β| * (Cw + |μ|) + |h|) +
    J.card / 2 + (J.card + 1) * (2 ^ 2 * β ^ 2 * Fintype.card R ^ 2 * T) / 2 +
    2 ^ 2 * β ^ 2 * a ^ 2 * Fintype.card R ^ 2 / 2) with hK
  let Y : (κ → ℤˣ) → ℝ → α → ℝ := fun e z y => β * (√t * ∑ k ∈ s, η e k * u k y +
    √(1 - t) * a * z + t * w y + (1 - t) * μ) + h
  let G : (κ → ℤˣ) → ℝ → (R → α) → ℝ := fun e z ρ => ∑ ε : R → ℤˣ, f e z fun r => (ρ r, ε r)
  let W : (κ → ℤˣ) → ℝ → (R → α) → ℝ := fun e z ρ => ∏ r, (Real.exp |Y e z (ρ r)| / 2)
  have h1 : ∀ e z, ∫ σ, f e z σ
      ∂(Measure.pi fun _ : R => hopfieldCavityPath A u w s β h μ a t (η e) z) ≤
      ∫ ρ, G e z ρ * W e z ρ ∂(Measure.pi fun _ : R => Measure.count.tilted A) := fun e z =>
    integral_pi_count_tilted_units_le A (Y e z) (hf e z)
  have hW2 : ∀ e z ρ, W e z ρ ^ 2 = (∏ r, Real.exp (2 * |Y e z (ρ r)|)) / 4 ^ Fintype.card R :=
    fun e z ρ => by
      simp only [W]
      rw [← Finset.prod_pow, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [div_pow, sq (Real.exp _), ← Real.exp_add, two_mul]
      norm_num
  have hWint : ∀ e (ρ : R → α), Integrable (fun z => ∏ r, Real.exp (2 * |Y e z (ρ r)|))
      (gaussianReal 0 1) := fun e ρ => by
    refine (integrable_prod_exp_abs_add_mul_gaussianReal (c := 2) zero_le_two
      (fun r => β * (√t * ∑ k ∈ s, η e k * u k (ρ r) + t * w (ρ r) + (1 - t) * μ) + h)
      (fun _ => β * √(1 - t) * a)).congr (ae_of_all _ fun z => ?_)
    simp only [Y]
    congr 1
    funext r
    ring_nf
  have hWm : ∀ e ρ, MemLp (fun z => W e z ρ) 2 (gaussianReal 0 1) := fun e ρ => by
    refine (memLp_two_iff_integrable_sq (continuous_finsetProd _ fun r _ => by
      fun_prop).aestronglyMeasurable).2 ?_
    exact ((hWint e ρ).div_const _).congr (ae_of_all _ fun z => (hW2 e z ρ).symm)
  have hWb : ∀ ρ, ∫ e, ∫ z, W e z ρ ^ 2 ∂(gaussianReal 0 1) ∂L ≤ K / 4 ^ Fintype.card R :=
    fun ρ => by
      simp only [hW2, integral_div]
      gcongr
      exact integral_integral_prod_exp_abs_hopfieldCavityField_le u w s β h μ a ht J x hx
        zero_le_two ρ (fun r => hw _) (fun r => hT _)
  have hGm : ∀ e ρ, MemLp (fun z => G e z ρ) 2 (gaussianReal 0 1) := fun e ρ =>
    memLp_finsetSum _ fun ε _ => hf2 e _
  have h2 : ∀ ρ, ∫ e, ∫ z, G e z ρ * W e z ρ ∂(gaussianReal 0 1) ∂L ≤
      √(∫ e, ∫ z, G e z ρ ^ 2 ∂(gaussianReal 0 1) ∂L) * √(K / 4 ^ Fintype.card R) := fun ρ =>
    (le_abs_self _).trans (abs_integral_integral_mul_le_of_integral_sq_le (P := L)
      (μ := fun _ => gaussianReal 0 1) (U := fun e z => G e z ρ) (V := fun e z => W e z ρ)
      (fun e => hGm e ρ) (fun e => hWm e ρ) Integrable.of_finite.aestronglyMeasurable
      Integrable.of_finite Integrable.of_finite (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (Real.sq_sqrt (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)).ge
      (by
        rw [Real.sq_sqrt (div_nonneg (by positivity) (by positivity))]
        exact hWb ρ)).2
  have hfin : ∀ F : (R → α) → ℝ, ∫ ρ, F ρ ∂(Measure.pi fun _ : R => Measure.count.tilted A) =
      ∑ ρ, (Measure.pi fun _ : R => Measure.count.tilted A).real {ρ} * F ρ := fun F => by
    rw [integral_fintype Integrable.of_finite]
    rfl
  have hGW : ∀ e ρ, Integrable (fun z => G e z ρ * W e z ρ) (gaussianReal 0 1) := fun e ρ =>
    (hGm e ρ).integrable_mul (hWm e ρ)
  calc ∫ e, ∫ z, ∫ σ, f e z σ
        ∂(Measure.pi fun _ : R => hopfieldCavityPath A u w s β h μ a t (η e) z)
        ∂(gaussianReal 0 1) ∂L
      ≤ ∫ e, ∫ z, ∑ ρ, (Measure.pi fun _ : R => Measure.count.tilted A).real {ρ} *
          (G e z ρ * W e z ρ) ∂(gaussianReal 0 1) ∂L := by
        refine integral_mono Integrable.of_finite Integrable.of_finite fun e => ?_
        refine integral_mono_of_nonneg (ae_of_all _ fun z => integral_nonneg fun σ => hf e z σ)
          (integrable_finsetSum _ fun ρ _ => (hGW e ρ).const_mul _)
          (ae_of_all _ fun z => ?_)
        exact (h1 e z).trans_eq (hfin _)
    _ = ∑ ρ, (Measure.pi fun _ : R => Measure.count.tilted A).real {ρ} *
          ∫ e, ∫ z, G e z ρ * W e z ρ ∂(gaussianReal 0 1) ∂L := by
        have hz : ∀ e, ∫ z, ∑ ρ, (Measure.pi fun _ : R => Measure.count.tilted A).real {ρ} *
            (G e z ρ * W e z ρ) ∂(gaussianReal 0 1) =
            ∑ ρ, (Measure.pi fun _ : R => Measure.count.tilted A).real {ρ} *
              ∫ z, G e z ρ * W e z ρ ∂(gaussianReal 0 1) := fun e => by
          rw [integral_finsetSum _ fun ρ _ => (hGW e ρ).const_mul _]
          simp only [integral_const_mul]
        rw [integral_congr_ae (ae_of_all _ hz),
          integral_finsetSum _ fun _ _ => Integrable.of_finite]
        simp only [integral_const_mul]
    _ ≤ ∑ ρ, (Measure.pi fun _ : R => Measure.count.tilted A).real {ρ} *
          (√(∫ e, ∫ z, G e z ρ ^ 2 ∂(gaussianReal 0 1) ∂L) * √(K / 4 ^ Fintype.card R)) :=
        Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (h2 ρ) measureReal_nonneg
    _ = _ := by
        rw [hfin, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ρ _ => by ring

/-- **Talagrand, proof of Lemma 4.6.5, the lower bound at fixed cavity disorder.** For a
nonnegative function `F` of the configurations of `|R|` replicas, its cavity average is at most
`2^{|R|} exp(|R| (|β| (C_w + |μ|) + |h|) + β² |R|² (T + a²) / 2)` times its average under the
cavity path at `t = 1` (the Gibbs measure) with uniform signs. The book's step
`E₀ (1 / X) ≥ 1 / E₀ X` is the tangent-line bound `1 / X ≥ 2 / M - X / M²` with `M = E₀ X`. -/
theorem integral_pi_count_tilted_le_integral_integral_pi_hopfieldCavityPath_one [Fintype κ]
    [MeasurableSpace α] [Finite α] [MeasurableSingletonClass α] [Nonempty α]
    {R : Type*} [Fintype R] (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ)
    (s : Finset κ) (β h μ a : ℝ) {Cw T : ℝ} (hw : ∀ y, |w y| ≤ Cw)
    (hT : ∀ y, ∑ k ∈ s, u k y ^ 2 ≤ T) {F : (R → α) → ℝ} (hF : ∀ ρ, 0 ≤ F ρ) :
    ∫ ρ, F ρ ∂(Measure.pi fun _ : R => Measure.count.tilted A) ≤
      2 ^ Fintype.card R * Real.exp (Fintype.card R * (|β| * (Cw + |μ|) + |h|) +
        β ^ 2 * Fintype.card R ^ 2 * (T + a ^ 2) / 2) *
      ∫ e, ∫ σ, F (fun r => (σ r).1) ∂(Measure.pi fun _ : R =>
        hopfieldCavityPath A u w s β h μ a 1 (fun k => ((e k : ℤ) : ℝ)) 0)
        ∂(Measure.pi fun _ : κ => uniformOn (Set.univ : Set ℤˣ)) := by
  classical
  have := Fintype.ofFinite α
  set L : Measure (κ → ℤˣ) := Measure.pi fun _ : κ => uniformOn (Set.univ : Set ℤˣ)
  set K : ℝ := 2 ^ Fintype.card R * Real.exp (Fintype.card R * (|β| * (Cw + |μ|) + |h|) +
    β ^ 2 * Fintype.card R ^ 2 * (T + a ^ 2) / 2) with hK
  let Y : (κ → ℤˣ) → α → ℝ := fun e y => β * (√1 * ∑ k ∈ s, ((e k : ℤ) : ℝ) * u k y +
    √(1 - 1) * a * 0 + 1 * w y + (1 - 1) * μ) + h
  let X : (κ → ℤˣ) → ℝ := fun e =>
    (∫ y, Real.cosh (Y e y) ∂(Measure.count.tilted A)) ^ Fintype.card R
  let m : (κ → ℤˣ) → ℝ := fun e => ∫ σ, F (fun r => (σ r).1) ∂(Measure.pi fun _ : R =>
    hopfieldCavityPath A u w s β h μ a 1 (fun k => ((e k : ℤ) : ℝ)) 0)
  set Fb : ℝ := ∫ ρ, F ρ ∂(Measure.pi fun _ : R => Measure.count.tilted A) with hFb
  have hX1 : ∀ e, 1 ≤ X e := fun e => one_le_pow₀ (one_le_integral_cosh _ _)
  have hle : ∀ e, Fb ≤ X e * m e := fun e => integral_pi_count_tilted_le_units A (Y e) hF
  -- the exponential moment at `t = 1`
  have hXK : ∫ e, X e ∂L ≤ K := by
    have hXe : ∀ e, X e = ∫ ρ, ∏ r, Real.cosh (Y e (ρ r))
        ∂(Measure.pi fun _ : R => Measure.count.tilted A) := fun e => by
      rw [integral_fintype_prod_eq_prod (f := fun _ y => Real.cosh (Y e y)), Finset.prod_const,
        Finset.card_univ]
    simp only [hXe]
    rw [integral_integral_swap Integrable.of_finite]
    refine (integral_mono Integrable.of_finite (integrable_const K) fun ρ => ?_).trans_eq
      (by simp)
    have hD2 := integral_integral_prod_exp_abs_hopfieldCavityField_le (R := R) u w s β h μ a
      (t := 1) ⟨zero_le_one, le_rfl⟩ ∅ 0 (by simp) (c := 1) zero_le_one ρ (fun r => hw _)
      (fun r => hT _)
    refine le_trans ?_ (hD2.trans_eq ?_)
    · refine integral_mono Integrable.of_finite Integrable.of_finite fun e => ?_
      have hconst : ∀ z, ∏ r, Real.exp (1 * |β * (√1 * ∑ k ∈ s,
          (if k ∈ (∅ : Finset κ) then (0 : κ → ℝ) k else ((e k : ℤ) : ℝ)) * u k (ρ r) +
          √(1 - 1) * a * z + 1 * w (ρ r) + (1 - 1) * μ) + h|) = ∏ r, Real.exp |Y e (ρ r)| :=
        fun z => by simp [Y]
      simp only [hconst, integral_const, probReal_univ, one_smul]
      exact Finset.prod_le_prod₀ (fun r _ => (Real.cosh_pos _).le) fun r _ => Real.cosh_le_exp_abs _
    · rw [hK]
      congr 2
      simp only [Finset.card_empty, Nat.cast_zero, one_pow, one_mul, zero_div, zero_add]
      ring
  -- Jensen's inequality for `1 / X`
  have hM1 : 1 ≤ ∫ e, X e ∂L := by
    simpa using integral_mono (μ := L) (integrable_const (1 : ℝ)) Integrable.of_finite hX1
  set M : ℝ := ∫ e, X e ∂L with hM
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hFb0 : 0 ≤ Fb := integral_nonneg hF
  have htan : ∀ e, Fb * (2 / M - X e / M ^ 2) ≤ m e := fun e => by
    have hXe := hX1 e
    have h1 : 2 / M - X e / M ^ 2 ≤ 1 / X e := by
      rw [div_sub_div _ _ hM0.ne' (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith [mul_nonneg hM0.le (sq_nonneg (X e - M))]
    calc Fb * (2 / M - X e / M ^ 2) ≤ Fb * (1 / X e) := mul_le_mul_of_nonneg_left h1 hFb0
      _ ≤ m e := by
        rw [mul_one_div, div_le_iff₀ (by linarith)]
        linarith [hle e]
  have hint := integral_mono (μ := L) Integrable.of_finite Integrable.of_finite htan
  have hlhs : ∫ e, Fb * (2 / M - X e / M ^ 2) ∂L = Fb / M := by
    rw [integral_const_mul, integral_sub (integrable_const _) Integrable.of_finite,
      integral_const, integral_div, ← hM]
    simp only [probReal_univ, one_smul]
    field_simp
    ring
  rw [hlhs, div_le_iff₀ hM0] at hint
  calc Fb ≤ M * ∫ e, m e ∂L := by linarith
    _ ≤ K * ∫ e, m e ∂L := mul_le_mul_of_nonneg_right hXK
        (integral_nonneg fun e => integral_nonneg fun σ => hF _)

/-- **Talagrand, Lemma 4.6.5, (4.202) at fixed cavity disorder.** For a nonnegative observable
`f(e, z, σ)` of `n = |R|` replicas, square integrable in `z`, the average of `f` under the cavity
path at time `t ∈ [0, 1]` (with the signs in `J` frozen at `x_k ∈ [-1, 1]`) is at most
`exp(C₀ + C₁ T)` times the Gibbs average (the cavity path at `t = 1`) of
`(E₀ (∑_ε f)²)^{1/2}`, where `T` bounds `∑_{k ∈ s} u_k²` (the book's `T⁻`),
`C₁ = (|J| + 3/2) β² n²` and `C₀ = n + 2 n (|β| (C_w + |μ|) + |h|) + |J| / 4 + 3 β² a² n² / 2`. -/
theorem integral_integral_integral_pi_hopfieldCavityPath_le_gibbs [Fintype κ] [DecidableEq κ]
    [MeasurableSpace α] [Finite α] [MeasurableSingletonClass α] [Nonempty α]
    {R : Type*} [Fintype R] [DecidableEq R] (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ)
    (s : Finset κ) (β h μ a : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (J : Finset κ)
    (x : κ → ℝ) (hx : ∀ k ∈ J, |x k| ≤ 1) {Cw T : ℝ} (hw : ∀ y, |w y| ≤ Cw)
    (hT : ∀ y, ∑ k ∈ s, u k y ^ 2 ≤ T) {f : (κ → ℤˣ) → ℝ → (R → α × ℤˣ) → ℝ}
    (hf : ∀ e z σ, 0 ≤ f e z σ) (hf2 : ∀ e σ, MemLp (fun z => f e z σ) 2 (gaussianReal 0 1))
    {η : (κ → ℤˣ) → κ → ℝ} (hη : η = fun e k => if k ∈ J then x k else ((e k : ℤ) : ℝ))
    {L : Measure (κ → ℤˣ)} (hL : L = Measure.pi fun _ : κ => uniformOn (Set.univ : Set ℤˣ)) :
    ∫ e, ∫ z, ∫ σ, f e z σ
        ∂(Measure.pi fun _ : R => hopfieldCavityPath A u w s β h μ a t (η e) z)
        ∂(gaussianReal 0 1) ∂L ≤
      Real.exp (Fintype.card R + 2 * Fintype.card R * (|β| * (Cw + |μ|) + |h|) + J.card / 4 +
          3 * β ^ 2 * a ^ 2 * Fintype.card R ^ 2 / 2 +
          (J.card + 3 / 2) * β ^ 2 * Fintype.card R ^ 2 * T) *
      ∫ e', ∫ σ, √(∫ e, ∫ z, (∑ ε : R → ℤˣ, f e z fun r => ((σ r).1, ε r)) ^ 2
          ∂(gaussianReal 0 1) ∂L)
        ∂(Measure.pi fun _ : R =>
          hopfieldCavityPath A u w s β h μ a 1 (fun k => ((e' k : ℤ) : ℝ)) 0) ∂L := by
  subst hL hη
  set L : Measure (κ → ℤˣ) := Measure.pi fun _ : κ => uniformOn (Set.univ : Set ℤˣ)
  have hup := integral_integral_integral_pi_hopfieldCavityPath_le A u w s β h μ a ht J x hx hw hT
    hf hf2 rfl rfl
  have hlow := integral_pi_count_tilted_le_integral_integral_pi_hopfieldCavityPath_one
    (R := R) A u w s β h μ a hw hT (F := fun ρ =>
      √(∫ e, ∫ z, (∑ ε : R → ℤˣ, f e z fun r => (ρ r, ε r)) ^ 2 ∂(gaussianReal 0 1) ∂L))
    fun _ => Real.sqrt_nonneg _
  refine hup.trans ((mul_le_mul_of_nonneg_left hlow (Real.sqrt_nonneg _)).trans ?_)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ =>
    integral_nonneg fun _ => Real.sqrt_nonneg _)
  set n : ℝ := (Fintype.card R : ℝ)
  set B : ℝ := |β| * (Cw + |μ|) + |h|
  set E₂ : ℝ := 2 * n * B + J.card / 2 + (J.card + 1) * (2 ^ 2 * β ^ 2 * n ^ 2 * T) / 2 +
    2 ^ 2 * β ^ 2 * a ^ 2 * n ^ 2 / 2 with hE₂
  have h2n : (1 : ℝ) ≤ 2 ^ Fintype.card R := one_le_pow₀ one_le_two
  have h2e : (2 : ℝ) ^ Fintype.card R ≤ Real.exp n := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  have h1 : √(2 ^ Fintype.card R * Real.exp E₂ / 4 ^ Fintype.card R) ≤ Real.exp (E₂ / 2) := by
    rw [Real.exp_half]
    refine Real.sqrt_le_sqrt ?_
    rw [show (4 : ℝ) ^ Fintype.card R = 2 ^ Fintype.card R * 2 ^ Fintype.card R by
      rw [← mul_pow]; norm_num, mul_div_mul_left _ _ (by positivity)]
    exact div_le_self (Real.exp_pos _).le h2n
  calc √(2 ^ Fintype.card R * Real.exp E₂ / 4 ^ Fintype.card R) *
        (2 ^ Fintype.card R * Real.exp (n * B + β ^ 2 * n ^ 2 * (T + a ^ 2) / 2))
      ≤ Real.exp (E₂ / 2) * (Real.exp n * Real.exp (n * B + β ^ 2 * n ^ 2 * (T + a ^ 2) / 2)) := by
        gcongr
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [hE₂]
        ring

end SpinGlasses

namespace SpinGlasses

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Talagrand, Lemma 4.6.5, (4.204): removing `exp K T⁻` under the cavity disorder.** Let the
cavity disorder be a pivot array `ζ` on `ι × κ` (pattern `k₀` all ones, the other entries
independent uniform signs, `M = |κ| ≤ N = |ι|`), and let `T = max_σ ‖m(σ)‖²` (4.147), which bounds
the book's `T⁻`. If `0 ≤ Φ ≤ exp(C₀ + C₁ T) Γ` with `C₁ ≥ 0`, `Γ ≥ 0` and `Γ² ≤ Γ₂`, then
`E Φ ≤ exp(C₀ + 28 C₁) E Γ + exp(C₀ + 4 C₁ (3 + 4 C₁) - N) (E Γ₂)^{1/2}`.
In the application `Φ = E₀ ν_t(f)` at fixed cavity disorder,
`Γ = E_η ⟨(E₀ (∑_ε f)²)^{1/2}⟩` and `Γ₂ = E_η ⟨E₀ (∑_ε f)²⟩`, and the hypothesis on `Φ` is
`integral_integral_integral_pi_hopfieldCavityPath_le_gibbs`. The rare event `{T ≥ 28}` is split
off by `integral_mul_le_mul_integral_add_sqrt_sqrt_mul`; its probability is at most `e^{-4N}` by
(4.150) and Markov's inequality, and `E e^{4 C₁ T}` is bounded by Corollary 4.5.8. -/
theorem integral_le_of_le_exp_mul_iSup_norm_sq_hopfieldMagnetization {κ : Type*} [Fintype ι]
    [Fintype κ] [IsProbabilityMeasure P] (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hN : 0 < Fintype.card ι) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (hM : Fintype.card κ ≤ Fintype.card ι) {C₀ C₁ : ℝ} (hC₁ : 0 ≤ C₁) {Φ Γ Γ₂ : Ω → ℝ}
    (hΦ0 : ∀ ω, 0 ≤ Φ ω) (hΦm : AEStronglyMeasurable Φ P)
    (hΦ : ∀ ω, Φ ω ≤ Real.exp (C₀ + C₁ *
      ⨆ σ : ι → ℤˣ, ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2) * Γ ω)
    (hΓ0 : ∀ ω, 0 ≤ Γ ω) (hΓm : AEStronglyMeasurable Γ P) (hΓ₂ : ∀ ω, Γ ω ^ 2 ≤ Γ₂ ω)
    (hΓ₂i : Integrable Γ₂ P) :
    Integrable Φ P ∧ ∫ ω, Φ ω ∂P ≤ Real.exp (C₀ + 28 * C₁) * ∫ ω, Γ ω ∂P +
      Real.exp (C₀ + 4 * C₁ * (3 + 4 * C₁) - Fintype.card ι) * √(∫ ω, Γ₂ ω ∂P) := by
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set T : Ω → ℝ := fun ω =>
    ⨆ σ : ι → ℤˣ, ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) σ‖ ^ 2 with hTdef
  have hNpos : 0 < N := Nat.cast_pos.2 hN
  have hMN : (Fintype.card κ : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hM
  obtain ⟨hX1i, -⟩ := integral_exp_mul_iSup_norm_sq_hopfieldMagnetization_le_of_card_le k₀ hN hpiv
    hind hlaw hM hC₁
  obtain ⟨hX4i, hX4b⟩ := integral_exp_mul_iSup_norm_sq_hopfieldMagnetization_le_of_card_le k₀ hN
    hpiv hind hlaw hM (by positivity : (0 : ℝ) ≤ 4 * C₁)
  obtain ⟨hYi, hYb⟩ := integral_exp_mul_iSup_norm_sq_hopfieldMagnetization_le k₀ hN hpiv hind hlaw
  set X : Ω → ℝ := fun ω => Real.exp (C₁ * T ω) with hX
  set F : Ω → ℝ := fun ω => Real.exp C₀ * Γ ω with hF
  set χ : Ω → ℝ := fun ω => min 1 (Real.exp (-(7 * N)) * Real.exp (N * T ω / 4)) with hχ
  have hX4 : ∀ ω, X ω ^ 4 = Real.exp (4 * C₁ * T ω) := fun ω => by
    rw [hX, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hXm : MemLp X 4 P := by
    have hm : AEStronglyMeasurable X P := hX1i.aestronglyMeasurable
    rw [← integrable_norm_rpow_iff hm (by norm_num) (by norm_num)]
    refine hX4i.congr (ae_of_all _ fun ω => ?_)
    change Real.exp (4 * C₁ * T ω) = ‖X ω‖ ^ ((4 : ENNReal).toReal)
    rw [← hX4, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ X ω from (Real.exp_pos _).le),
      ENNReal.toReal_ofNat, ← Real.rpow_natCast]
    norm_num
  have hΓ2i : Integrable (fun ω => Γ ω ^ 2) P :=
    hΓ₂i.mono' (hΓm.pow 2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hΓ₂ ω)
  have hFm : MemLp F 2 P :=
    ((memLp_two_iff_integrable_sq hΓm).2 hΓ2i).const_mul _
  have hχm : AEStronglyMeasurable χ P :=
    aestronglyMeasurable_const.inf (aestronglyMeasurable_const.mul hYi.aestronglyMeasurable)
  have hXχ : ∀ ω, χ ω < 1 → X ω ≤ Real.exp (28 * C₁) := fun ω hω => by
    have h1 : Real.exp (-(7 * N)) * Real.exp (N * T ω / 4) < 1 := by
      simpa [hχ] using hω
    rw [← Real.exp_add] at h1
    have h2 := Real.exp_lt_exp.1 (h1.trans_eq Real.exp_zero.symm)
    have hT : T ω ≤ 28 := by nlinarith
    exact Real.exp_le_exp.2 (by nlinarith)
  have htr := integral_mul_le_mul_integral_add_sqrt_sqrt_mul (μ := P) (F := F) (X := X) (χ := χ)
    (fun ω => mul_nonneg (Real.exp_pos _).le (hΓ0 ω)) (fun ω => (Real.exp_pos _).le)
    (fun ω => le_min zero_le_one (by positivity)) (fun ω => min_le_left _ _)
    (Real.exp_pos _).le hXχ hFm hXm hχm
  -- the three factors of the tail term
  have hχb : √(√(∫ ω, χ ω ∂P)) ≤ Real.exp (-N) := by
    have h1 : ∫ ω, χ ω ∂P ≤ Real.exp (-N) ^ 4 := by
      calc ∫ ω, χ ω ∂P ≤ ∫ ω, Real.exp (-(7 * N)) * Real.exp (N * T ω / 4) ∂P :=
            integral_mono_of_nonneg (ae_of_all _ fun ω => le_min zero_le_one (by positivity))
              (hYi.const_mul _) (ae_of_all _ fun ω => min_le_right _ _)
        _ ≤ Real.exp (-(7 * N)) * 2 ^ (Fintype.card ι + Fintype.card κ) := by
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left hYb (Real.exp_pos _).le
        _ ≤ Real.exp (-(7 * N)) * Real.exp (3 * N) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            calc (2 : ℝ) ^ (Fintype.card ι + Fintype.card κ)
                ≤ Real.exp 1 ^ (Fintype.card ι + Fintype.card κ) :=
                  pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
              _ = Real.exp (N + Fintype.card κ) := by
                  rw [Real.exp_one_pow, hNdef]; push_cast; ring_nf
              _ ≤ Real.exp (3 * N) := Real.exp_le_exp.2 (by linarith)
        _ = Real.exp (-N) ^ 4 := by
            rw [← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have h4 : Real.exp (-N) ^ 4 = (Real.exp (-N) ^ 2) ^ 2 := by ring
    rw [h4] at h1
    calc √(√(∫ ω, χ ω ∂P)) ≤ √(√((Real.exp (-N) ^ 2) ^ 2)) :=
          Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h1)
      _ = Real.exp (-N) := by
          rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  have hX4b' : √(√(∫ ω, X ω ^ 4 ∂P)) ≤ Real.exp (4 * C₁ * (3 + 4 * C₁)) := by
    have h1 : ∫ ω, X ω ^ 4 ∂P ≤ (Real.exp (4 * C₁ * (3 + 4 * C₁)) ^ 2) ^ 2 := by
      simp only [hX4]
      refine hX4b.trans_eq ?_
      rw [← pow_mul, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    calc √(√(∫ ω, X ω ^ 4 ∂P)) ≤ √(√((Real.exp (4 * C₁ * (3 + 4 * C₁)) ^ 2) ^ 2)) :=
          Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h1)
      _ = _ := by rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  have hF2b : √(∫ ω, F ω ^ 2 ∂P) ≤ Real.exp C₀ * √(∫ ω, Γ₂ ω ∂P) := by
    have : ∫ ω, F ω ^ 2 ∂P ≤ Real.exp C₀ ^ 2 * ∫ ω, Γ₂ ω ∂P := by
      simp only [hF, mul_pow]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_mono hΓ2i hΓ₂i hΓ₂) (by positivity)
    calc √(∫ ω, F ω ^ 2 ∂P) ≤ √(Real.exp C₀ ^ 2 * ∫ ω, Γ₂ ω ∂P) := Real.sqrt_le_sqrt this
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hFX : ∀ ω, Φ ω ≤ F ω * X ω := fun ω => by
    refine (hΦ ω).trans_eq ?_
    simp only [hF, hX, Real.exp_add]
    ring
  have hFXi : Integrable (fun ω => F ω * X ω) P :=
    hFm.integrable_mul (hXm.mono_exponent (p := 2) (by norm_num))
  have hΦi : Integrable Φ P := hFXi.mono' hΦm (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hΦ0 ω)]; exact hFX ω)
  refine ⟨hΦi, (integral_mono hΦi hFXi hFX).trans (htr.trans ?_)⟩
  have hfirst : Real.exp (28 * C₁) * ∫ ω, F ω ∂P = Real.exp (C₀ + 28 * C₁) * ∫ ω, Γ ω ∂P := by
    simp only [hF]
    rw [integral_const_mul, Real.exp_add]
    ring
  rw [hfirst]
  refine add_le_add_right ?_ _
  calc √(√(∫ ω, χ ω ∂P)) * √(√(∫ ω, X ω ^ 4 ∂P)) * √(∫ ω, F ω ^ 2 ∂P)
      ≤ Real.exp (-N) * Real.exp (4 * C₁ * (3 + 4 * C₁)) * (Real.exp C₀ * √(∫ ω, Γ₂ ω ∂P)) := by
        gcongr
    _ = _ := by
        rw [show C₀ + 4 * C₁ * (3 + 4 * C₁) - N = -N + 4 * C₁ * (3 + 4 * C₁) + C₀ by ring,
          Real.exp_add, Real.exp_add]
        ring

end SpinGlasses
