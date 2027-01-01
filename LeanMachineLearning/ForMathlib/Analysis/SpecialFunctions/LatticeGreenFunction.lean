/-
Copyright (c) 2027 Alex Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Nguyen
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
import LeanMachineLearning.ForMathlib.Analysis.Fourier.TorusWalkMoments
import LeanMachineLearning.ForMathlib.Combinatorics.ClosedWalkCount
import LeanMachineLearning.ForMathlib.Combinatorics.DombRecurrence
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Bounds for the Green function of the simple random walk on `ℤ ^ d`

The Green function at the origin is `∫ dθ / λ(θ)` over the unit cube, where
`λ(θ) = ∑_i (2 - 2 cos (2 π θ_i))`. It is the sum over `m` of the return probabilities
`p_{2m} = ∫ (∑_i cos (2 π θ_i) / d) ^ (2 m)`, divided by `2 d`. For `d = 3` it is Watson's
integral divided by `6`, about `0.252731`, and we prove that it is at most `0.2528`: the first `200`
terms are computed exactly from the recurrence of the cubic lattice walk numbers, and the others
are bounded by `p_{2m} ≤ 2 g(m / d) ^ d`, where `g(t) = ∫_0^1 exp (-2 t (1 - cos (2 π x)))`.

## Main results

* `Real.integral_exp_neg_mul_one_sub_cos_le`: `g(t) ≤ (1 + 1 / (10 t)) / √(4 π t)` for `t ≥ 64`.
* `Real.integral_sum_cos_div_pow_le`: `p_{2m} ≤ 2 g(m / d) ^ d`.
* `Real.lintegral_inv_eigenvalue_le_tsum`: the series bound.
* `Real.lintegral_inv_eigenvalue_three_le`: the Green function of `ℤ ^ 3` is at most `0.2528`.

## References

* G. N. Watson, *Three triple integrals*, Quart. J. Math. Oxford 10 (1939), 266-276.
-/

public section

open MeasureTheory Finset Set
open scoped ENNReal

namespace Real

variable {ι : Type*} [Fintype ι]

set_option quotPrecheck false in
/-- Lebesgue measure on the unit cube `(0, 1] ^ ι`. -/
local notation "μ□" =>
  Measure.pi fun _ : ι ↦ (volume : Measure ℝ).restrict (Set.Ioc 0 1)

/-- The one dimensional factor `g(t)`, the scaled Bessel function `e^{-2t} I_0(2t)`. -/
local notation "g[" t "]" => ∫ x in Set.Ioc (0 : ℝ) 1, exp (-(2 * t) * (1 - cos (2 * π * x)))

/-- `1 / cos ≤ 1 + (2 / 3) sin²` on `[0, π / 6]`. -/
private lemma one_le_cos_mul {u : ℝ} (hc : 0 ≤ cos u) (hs : sin u ^ 2 ≤ 1 / 4) :
    1 ≤ (1 + 2 / 3 * sin u ^ 2) * cos u := by
  have h := sin_sq_add_cos_sq u
  have h0 := sq_nonneg (sin u)
  have hsq : 1 ≤ ((1 + 2 / 3 * sin u ^ 2) * cos u) ^ 2 := by
    rw [mul_pow, show cos u ^ 2 = 1 - sin u ^ 2 by linarith]
    nlinarith [mul_nonneg h0 (sub_nonneg.2 hs), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 hs)]
  exact (one_le_sq_iff₀ (mul_nonneg (by positivity) hc)).1 hsq

/-- The Gaussian integral with the correction `(2 / 3) s²`. -/
private lemma integral_Ioi_one_add_mul_exp {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s ↦ (1 + 2 / 3 * s ^ 2) * exp (-(4 * t) * s ^ 2)) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), (1 + 2 / 3 * s ^ 2) * exp (-(4 * t) * s ^ 2) =
        √π / (4 * √t) * (1 + 1 / (12 * t)) := by
  have hb : 0 < 4 * t := by positivity
  have h0 : IntegrableOn (fun s ↦ exp (-(4 * t) * s ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq hb).integrableOn
  have h2 : IntegrableOn (fun s ↦ s ^ 2 * exp (-(4 * t) * s ^ 2)) (Ioi 0) := by
    simpa only [rpow_two] using
      (integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)).integrableOn
  have hsplit : (fun s ↦ (1 + 2 / 3 * s ^ 2) * exp (-(4 * t) * s ^ 2)) =
      fun s ↦ exp (-(4 * t) * s ^ 2) + 2 / 3 * (s ^ 2 * exp (-(4 * t) * s ^ 2)) :=
    funext fun s ↦ by ring
  rw [hsplit]
  refine ⟨h0.add (h2.const_mul _), ?_⟩
  have hI2 : ∫ s in Ioi (0 : ℝ), s ^ 2 * exp (-(4 * t) * s ^ 2) =
      (4 * t) ^ (-(3 / 2) : ℝ) * (1 / 2) * (√π / 2) := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) two_pos (by norm_num) hb
    simp only [rpow_two] at h
    rw [h, show -(2 + 1 : ℝ) / 2 = -(3 / 2) by norm_num,
      show (2 + 1 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_one_half_eq]
    ring
  have h4 : √(4 * t) = 2 * √t := by
    rw [sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq two_pos.le]
  have hpow : (4 * t) ^ (-(3 / 2) : ℝ) = (4 * t * (2 * √t))⁻¹ := by
    rw [rpow_neg hb.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hb, rpow_one,
      ← sqrt_eq_rpow, h4]
  rw [integral_add h0 (h2.const_mul _), integral_const_mul, integral_gaussian_Ioi, hI2, hpow,
    sqrt_div' _ hb.le, h4]
  field_simp
  ring

/-- The part of `g` near the saddle point, by the substitution `s = sin (π x)`. -/
private lemma integral_saddle_le {t : ℝ} (ht : 0 < t) :
    ∫ x in (0 : ℝ)..1 / 6, exp (-(4 * t) * sin (π * x) ^ 2) ≤
      √π / (4 * √t) * (1 + 1 / (12 * t)) / π := by
  set G : ℝ → ℝ := fun s ↦ (1 + 2 / 3 * s ^ 2) * exp (-(4 * t) * s ^ 2) with hG
  have hGc : Continuous G := by fun_prop
  have hsubst : ∫ x in (0 : ℝ)..1 / 6, G (sin (π * x)) * (cos (π * x) * π) =
      ∫ s in (0 : ℝ)..1 / 2, G s := by
    have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1 / 6)
      (f := fun x ↦ sin (π * x)) (f' := fun x ↦ cos (π * x) * π) (g := G)
      (fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul π).sin) (by fun_prop) hGc
    have hs : sin (π * (1 / 6)) = 1 / 2 := by rw [mul_one_div, sin_pi_div_six]
    rw [mul_zero, sin_zero, hs] at h
    exact h
  have hpt : ∀ x ∈ Icc (0 : ℝ) (1 / 6),
      exp (-(4 * t) * sin (π * x) ^ 2) * π ≤ G (sin (π * x)) * (cos (π * x) * π) := by
    intro x hx
    have hu0 : 0 ≤ π * x := mul_nonneg pi_pos.le hx.1
    have hu : π * x ≤ π / 6 := by nlinarith [hx.2, pi_pos]
    have hc : 0 ≤ cos (π * x) :=
      cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    have hs0 : 0 ≤ sin (π * x) := sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [pi_pos])
    have hs : sin (π * x) ≤ 1 / 2 := sin_pi_div_six ▸
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) hu
    have h1 := one_le_cos_mul hc (by nlinarith : sin (π * x) ^ 2 ≤ 1 / 4)
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (exp_pos (-(4 * t) * sin (π * x) ^ 2)).le pi_pos.le)
    rw [mul_one] at h2
    exact h2.trans_eq (by rw [hG]; ring)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 6)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) hpt
  rw [intervalIntegral.integral_mul_const, hsubst] at hmono
  obtain ⟨hint, hval⟩ := integral_Ioi_one_add_mul_exp ht
  rw [le_div_iff₀ pi_pos, ← hval]
  refine hmono.trans ?_
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact setIntegral_mono_set hint (.of_forall fun s ↦ by positivity)
    (.of_forall fun x hx ↦ Ioc_subset_Ioi_self hx)

/-- The exponentially small remainder is absorbed in the correction term. -/
private lemma exp_neg_le {t : ℝ} (ht : 64 ≤ t) :
    2 / 3 * exp (-t) ≤ 1 / (60 * t) / √(4 * π * t) := by
  have ht0 : 0 < t := by linarith
  have h1 : √(4 * π * t) ≤ t / 2 := by
    rw [sqrt_le_left (by positivity)]
    nlinarith [pi_le_four, pi_pos]
  have h2 : 20 * t ^ 2 ≤ exp t := by
    refine le_trans ?_ (pow_div_factorial_le_exp t ht0.le 4)
    rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial], le_div_iff₀ (by norm_num)]
    have : 480 ≤ t ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg t)]
  have hs : 0 < √(4 * π * t) := sqrt_pos.2 (by positivity)
  rw [exp_neg, le_div_iff₀ hs, le_div_iff₀ (by positivity : (0 : ℝ) < 60 * t),
    show 2 / 3 * (exp t)⁻¹ * √(4 * π * t) * (60 * t) = 40 * t * √(4 * π * t) / exp t by ring,
    div_le_one (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq_of_le (by ring) h2)

/-- **The Laplace bound** for `g(t) = e^{-2t} I_0(2t)`: for `t ≥ 64` it exceeds its leading
asymptotics `1 / √(4 π t)` by a factor of at most `1 + 1 / (10 t)`. -/
theorem integral_exp_neg_mul_one_sub_cos_le {t : ℝ} (ht : 64 ≤ t) :
    g[t] ≤ (1 + 1 / (10 * t)) / √(4 * π * t) := by
  have ht0 : 0 < t := by linarith
  set f : ℝ → ℝ := fun x ↦ exp (-(4 * t) * sin (π * x) ^ 2) with hf
  have hfc : Continuous f := by fun_prop
  have hfi (a b : ℝ) : IntervalIntegrable f volume a b := hfc.intervalIntegrable a b
  have h1 : g[t] = ∫ x in (0 : ℝ)..1, f x := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae (.of_forall fun x ↦ congrArg exp ?_)
    rw [show 2 * π * x = 2 * (π * x) by ring, cos_two_mul, cos_sq']
    ring
  have hsymm : ∫ x in (1 / 2 : ℝ)..1, f x = ∫ x in (0 : ℝ)..1 / 2, f x := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1 / 2) f 1
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [hf, show π * (1 - x) = π - π * x by ring, sin_pi_sub]
  have hfar : ∫ x in (1 / 6 : ℝ)..1 / 2, f x ≤ 1 / 3 * exp (-t) := by
    refine (intervalIntegral.integral_mono_on (μ := volume) (by norm_num) (hfi _ _)
      (intervalIntegrable_const (c := exp (-t))) fun x hx ↦ exp_le_exp.2 ?_).trans_eq ?_
    · have hs : 1 / 2 ≤ sin (π * x) := sin_pi_div_six ▸
        sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
          (by nlinarith [hx.2, pi_pos]) (by nlinarith [hx.1, pi_pos])
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hs 2)
        (by positivity : (0 : ℝ) ≤ 4 * t)]
    · rw [intervalIntegral.integral_const, smul_eq_mul]
      norm_num
  have hnear := integral_saddle_le ht0
  have hmain : √π / (4 * √t) * (1 + 1 / (12 * t)) / π =
      (1 + 1 / (12 * t)) / √(4 * π * t) / 2 := by
    have h4 : √(4 * π * t) = 2 * √π * √t := by
      rw [sqrt_mul (by positivity), sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq two_pos.le]
    have hπ : √π ^ 2 = π := sq_sqrt pi_pos.le
    have hπ0 : 0 < √π := sqrt_pos.2 pi_pos
    rw [h4]
    field_simp
    rw [hπ]
    ring
  have hsum : (1 + 1 / (12 * t)) / √(4 * π * t) + 1 / (60 * t) / √(4 * π * t) =
      (1 + 1 / (10 * t)) / √(4 * π * t) := by
    rw [← add_div]
    congr 1
    field_simp
    ring
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hfi 0 (1 / 2)) (hfi _ _), hsymm,
    ← intervalIntegral.integral_add_adjacent_intervals (hfi 0 (1 / 6)) (hfi _ (1 / 2))]
  rw [hmain] at hnear
  linarith [exp_neg_le ht]

/-- By periodicity the saddle point at `x = 1 / 2` contributes the same as the one at `0`. -/
private lemma integral_exp_neg_mul_one_add_cos (t : ℝ) :
    ∫ x in Ioc (0 : ℝ) 1, exp (-(2 * t) * (1 + cos (2 * π * x))) = g[t] := by
  set f : ℝ → ℝ := fun x ↦ exp (-(2 * t) * (1 - cos (2 * π * x))) with hf
  have hper : Function.Periodic f 1 := fun x ↦ by
    simp only [hf, mul_add, mul_one, cos_add_two_pi]
  have hshift (x : ℝ) : exp (-(2 * t) * (1 + cos (2 * π * x))) = f (x + 1 / 2) := by
    simp only [hf, show 2 * π * (x + 1 / 2) = 2 * π * x + π by ring, cos_add_pi, sub_neg_eq_add]
  simp only [hshift]
  rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right f, zero_add, add_comm (1 : ℝ)]
  have h := hper.intervalIntegral_add_eq (1 / 2) 0
  rw [zero_add] at h
  exact h

/-- Integrability of continuous functions on the unit cube. -/
private lemma integrable_cube {F : (ι → ℝ) → ℝ} (hF : Continuous F) : Integrable F μ□ := by
  rw [← Measure.restrict_pi_pi, ← volume_pi]
  exact (hF.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
    (pi_mono fun _ _ ↦ Ioc_subset_Icc_self)

/-- **The return probabilities are bounded by the Bessel factor**: `p_{2m} ≤ 2 g(m / d) ^ d`. -/
theorem integral_sum_cos_div_pow_le [Nonempty ι] (m : ℕ) :
    ∫ θ, ((∑ i, cos (2 * π * θ i)) / Fintype.card ι) ^ (2 * m) ∂μ□ ≤
      2 * g[(m / Fintype.card ι : ℝ)] ^ Fintype.card ι := by
  set d := Fintype.card ι with hd
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 Fintype.card_pos
  set F : ℝ → (ι → ℝ) → ℝ := fun σ θ ↦
    ∏ i, exp (-(2 * (m / d : ℝ)) * (1 - σ * cos (2 * π * θ i))) with hF
  have hFi (σ : ℝ) : Integrable (F σ) μ□ := integrable_cube (by fun_prop)
  have hpt (θ : ι → ℝ) :
      ((∑ i, cos (2 * π * θ i)) / d) ^ (2 * m) ≤ F 1 θ + F (-1) θ := by
    set c := (∑ i, cos (2 * π * θ i)) / d with hc
    have hFc (σ : ℝ) : F σ θ = exp (-(2 * m) * (1 - σ * c)) := by
      simp only [hF, ← exp_sum, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
        mul_one, ← hd]
      refine congrArg exp ?_
      rw [hc]
      field_simp
    have habs : |c| ^ (2 * m) ≤ exp (-(2 * m) * (1 - |c|)) := by
      have h1 : |c| ≤ exp (-(1 - |c|)) := by linarith [add_one_le_exp (-(1 - |c|))]
      refine (pow_le_pow_left₀ (abs_nonneg _) h1 _).trans_eq ?_
      rw [← exp_natCast_mul]
      push_cast
      ring_nf
    rw [(even_two_mul m).pow_abs] at habs
    rw [hFc, hFc, one_mul, neg_one_mul]
    refine habs.trans ?_
    rcases abs_cases c with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact le_add_of_nonneg_right (exp_pos _).le
    · exact le_add_of_nonneg_left (exp_pos _).le
  have hint (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : ∫ θ, F σ θ ∂μ□ = g[(m / d : ℝ)] ^ d := by
    simp only [hF]
    rw [integral_fintype_prod_eq_prod
      fun _ (x : ℝ) ↦ exp (-(2 * (m / d : ℝ)) * (1 - σ * cos (2 * π * x))), prod_const,
      card_univ, ← hd]
    refine congrArg (· ^ d) ?_
    rcases hσ with rfl | rfl
    · simp only [one_mul]
    · simp only [neg_one_mul, sub_neg_eq_add]
      exact integral_exp_neg_mul_one_add_cos _
  refine (integral_mono (integrable_cube (by fun_prop)) ((hFi 1).add (hFi (-1))) hpt).trans_eq ?_
  rw [integral_add' (hFi 1) (hFi (-1)), hint 1 (.inl rfl), hint (-1) (.inr rfl)]
  ring

set_option quotPrecheck false in
/-- The steps of the lattice `ℤ ^ ι`: `true` goes backwards. -/
local notation "step[" ι "]" =>
  (fun p : ι × Bool ↦ if p.2 then -(Pi.single p.1 1 : ι → ℤ) else Pi.single p.1 1)

/-- The moments of `2 ∑_i cos (2 π θ_i)` count the closed walks of `ℤ ^ ι`. -/
theorem integral_two_mul_sum_cos_pow [DecidableEq ι] (n : ℕ) :
    ∫ θ, (2 * ∑ i, cos (2 * π * θ i)) ^ n ∂μ□ =
      #{w : Fin n → ι × Bool | ∑ j, step[ι] (w j) = 0} := by
  have h := integral_sum_exp_pow (ι := ι) step[ι] n
  have hsum (θ : ι → ℝ) : ∑ p : ι × Bool,
      Complex.exp (2 * π * Complex.I * ∑ i, (step[ι] p i : ℂ) * θ i) =
        ((2 * ∑ i, cos (2 * π * θ i) : ℝ) : ℂ) := by
    rw [Fintype.sum_prod_type, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have h1 (s : ℤ) : ∑ j, (((Pi.single i s : ι → ℤ) j : ℤ) : ℂ) * θ j = s * θ i := by
      rw [Fintype.sum_eq_single i fun j hj ↦ by simp [hj]]
      simp
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, ← Pi.single_neg, h1]
    rw [Complex.ofReal_cos, Complex.cos]
    push_cast
    ring_nf
  simp only [hsum, ← Complex.ofReal_pow, integral_complex_ofReal] at h
  exact_mod_cast h

/-- A closed walk has even length. -/
private lemma card_closed_eq_zero_of_odd [DecidableEq ι] {n : ℕ} (hn : Odd n) :
    #{w : Fin n → ι × Bool | ∑ j, step[ι] (w j) = 0} = 0 := by
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun w _ h ↦ ?_)
  have h2 : ((∑ i, (∑ j, step[ι] (w j)) i : ℤ) : ZMod 2) = (n : ZMod 2) := by
    have h1 (p : ι × Bool) : ∑ i, ((step[ι] p i : ℤ) : ZMod 2) = 1 := by
      rw [Fintype.sum_eq_single p.1 fun j hj ↦ by dsimp only; split_ifs <;> simp [hj]]
      dsimp only
      split_ifs <;> simp [ZMod.neg_eq_self_mod_two]
    simp only [Finset.sum_apply, Int.cast_sum]
    rw [sum_comm]
    simp only [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [h] at h2
  simp only [Pi.zero_apply, sum_const_zero, Int.cast_zero] at h2
  exact Nat.not_even_iff_odd.2 hn ((ZMod.natCast_eq_zero_iff_even).1 h2.symm)

/-- The sum of cosines vanishes `-card` times only on a null set. -/
private lemma ae_sum_cos_div_card_ne_neg_one [Nonempty ι] :
    ∀ᵐ θ ∂μ□, (∑ i, cos (2 * π * θ i)) / Fintype.card ι ≠ -1 := by
  have hd0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨i⟩ := ‹Nonempty ι›
  have : ∀ᵐ θ ∂μ□, θ i ≠ 1 / 2 :=
    (Measure.quasiMeasurePreserving_eval (μ := fun _ : ι ↦
      (volume : Measure ℝ).restrict (Ioc 0 1)) i).ae (Measure.ae_ne _ _)
  have hmem : ∀ᵐ θ ∂μ□, θ i ∈ Ioc (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_eval (μ := fun _ : ι ↦
      (volume : Measure ℝ).restrict (Ioc 0 1)) i).ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [this, hmem] with θ h1 h2 h
  have hsum : ∑ j, (1 + cos (2 * π * θ j)) = 0 := by
    rw [div_eq_iff hd0.ne', neg_one_mul] at h
    rw [sum_add_distrib, h, sum_const, card_univ, nsmul_eq_mul, mul_one, add_neg_cancel]
  have h0 := (sum_eq_zero_iff_of_nonneg fun j _ ↦ by
    linarith [neg_one_le_cos (2 * π * θ j)]).1 hsum i (mem_univ _)
  have hcos : cos (2 * π * θ i - π) = 1 := by
    rw [cos_sub_pi]
    linarith
  have h4 := (cos_eq_one_iff_of_lt_of_lt (by nlinarith [h2.1, pi_pos])
    (by nlinarith [h2.2, pi_pos])).1 hcos
  exact h1 (mul_left_cancel₀ two_pi_pos.ne' (by linarith))

/-- `(1 - c)⁻¹ = ∑ m, c ^ (2 m) (1 + c)` for `-1 < c ≤ 1`, both sides being infinite at `c = 1`. -/
private lemma inv_ofReal_one_sub_le_tsum {c : ℝ} (hc : |c| ≤ 1) (hc' : c ≠ -1) :
    (ENNReal.ofReal (1 - c))⁻¹ ≤ ∑' m : ℕ, ENNReal.ofReal (c ^ (2 * m) * (1 + c)) := by
  rcases eq_or_lt_of_le (abs_le.1 hc).2 with h1 | h1
  · simp only [h1, one_pow, one_mul]
    rw [ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)]
    exact le_top
  have h0 : -1 < c := lt_of_le_of_ne (abs_le.1 hc).1 hc'.symm
  have h2 : c ^ 2 < 1 := by nlinarith
  have hs : HasSum (fun m ↦ c ^ (2 * m) * (1 + c)) (1 - c)⁻¹ := by
    have h := (hasSum_geometric_of_lt_one (sq_nonneg _) h2).mul_right (1 + c)
    simp only [← pow_mul] at h
    have h3 : 1 + c ≠ 0 := by linarith
    rwa [show 1 - c ^ 2 = (1 - c) * (1 + c) by ring, mul_inv, inv_mul_cancel_right₀ h3] at h
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ mul_nonneg ((even_two_mul m).pow_nonneg _) (by linarith)) hs.summable,
    hs.tsum_eq, ENNReal.ofReal_inv_of_pos (sub_pos.2 h1)]

/-- The odd moments of the sum of cosines vanish, so the factor `1 + c` can be dropped. -/
private lemma lintegral_sum_cos_div_card_pow_mul [Nonempty ι] (m : ℕ) :
    ∫⁻ θ, ENNReal.ofReal (((∑ i, cos (2 * π * θ i)) / Fintype.card ι) ^ (2 * m) *
        (1 + (∑ i, cos (2 * π * θ i)) / Fintype.card ι)) ∂μ□ =
      ENNReal.ofReal (∫ θ, ((∑ i, cos (2 * π * θ i)) / Fintype.card ι) ^ (2 * m) ∂μ□) := by
  classical
  have hd0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hnn (θ : ι → ℝ) : 0 ≤ 1 + (∑ i, cos (2 * π * θ i)) / Fintype.card ι := by
    have : -(Fintype.card ι : ℝ) ≤ ∑ i, cos (2 * π * θ i) := by
      refine le_trans ?_ (sum_le_sum fun i _ ↦ neg_one_le_cos (2 * π * θ i))
      simp
    rw [← neg_le_iff_add_nonneg', le_div_iff₀ hd0]
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_cube (by fun_prop))
    (.of_forall fun θ ↦ mul_nonneg ((even_two_mul m).pow_nonneg _) (hnn θ))]
  refine congrArg ENNReal.ofReal ?_
  have hodd : ∫ θ, ((∑ i : ι, cos (2 * π * θ i)) / Fintype.card ι) ^ (2 * m + 1) ∂μ□ = 0 := by
    have h (θ : ι → ℝ) : ((∑ i, cos (2 * π * θ i)) / Fintype.card ι) ^ (2 * m + 1) =
        (2 * ∑ i, cos (2 * π * θ i)) ^ (2 * m + 1) /
          (2 * Fintype.card ι) ^ (2 * m + 1) := by
      rw [← div_pow, mul_div_mul_left _ _ two_ne_zero]
    simp only [h, integral_div, integral_two_mul_sum_cos_pow,
      card_closed_eq_zero_of_odd (odd_two_mul_add_one m), Nat.cast_zero, zero_div]
  simp only [mul_add, mul_one, ← pow_succ]
  rw [integral_add (integrable_cube (by fun_prop)) (integrable_cube (by fun_prop)), hodd,
    add_zero]

/-- **The Green function as a series of return probabilities** (upper bound). -/
theorem lintegral_inv_eigenvalue_le_tsum [Nonempty ι] :
    ∫⁻ θ, (ENNReal.ofReal (∑ i, (2 - 2 * cos (2 * π * θ i))))⁻¹ ∂μ□ ≤
      (ENNReal.ofReal (2 * Fintype.card ι))⁻¹ * ∑' m : ℕ, ENNReal.ofReal
        (∫ θ, ((∑ i, cos (2 * π * θ i)) / Fintype.card ι) ^ (2 * m) ∂μ□) := by
  have hd0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  set c : (ι → ℝ) → ℝ := fun θ ↦ (∑ i, cos (2 * π * θ i)) / Fintype.card ι with hc
  have hc1 (θ : ι → ℝ) : |c θ| ≤ 1 := by
    rw [hc, abs_div, abs_of_pos hd0, div_le_one hd0]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ ↦ abs_cos_le_one _).trans_eq ?_)
    simp
  have hlam (θ : ι → ℝ) :
      ∑ i, (2 - 2 * cos (2 * π * θ i)) = 2 * Fintype.card ι * (1 - c θ) := by
    rw [sum_sub_distrib, sum_const, card_univ, ← mul_sum, hc, nsmul_eq_mul]
    field_simp
  have hpt : ∀ᵐ θ ∂μ□, (ENNReal.ofReal (∑ i, (2 - 2 * cos (2 * π * θ i))))⁻¹ ≤
      (ENNReal.ofReal (2 * Fintype.card ι))⁻¹ *
        ∑' m : ℕ, ENNReal.ofReal (c θ ^ (2 * m) * (1 + c θ)) := by
    filter_upwards [ae_sum_cos_div_card_ne_neg_one] with θ hθ
    rw [hlam, ENNReal.ofReal_mul (by positivity),
      ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top) (.inl ENNReal.ofReal_ne_top)]
    exact mul_le_mul' le_rfl (inv_ofReal_one_sub_le_tsum (hc1 θ) hθ)
  refine (lintegral_mono_ae hpt).trans_eq ?_
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by positivity)).ne'),
    lintegral_tsum fun m ↦ (by fun_prop : Continuous fun θ ↦
      c θ ^ (2 * m) * (1 + c θ)).measurable.ennreal_ofReal.aemeasurable]
  simp only [hc, lintegral_sum_cos_div_card_pow_mul]

/-! ### The cubic lattice -/

/-- The cubic lattice walk numbers `b n = ∑ k, (n choose k)² (2k choose k)`. -/
local notation "b[" n "]" => ∑ k ∈ range (n + 1), Nat.choose n k ^ 2 * Nat.centralBinom k

/-- One step of the computation: from `(b m, b (m + 1), (2m choose m), S)` to the same at `m + 1`,
where `S` adds the return probabilities, scaled by `10 ^ 9` and rounded up. -/
private def cubicStep (s : ℕ × ℕ × ℕ × ℕ) (m : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (s.2.1, ((10 * m ^ 2 + 30 * m + 23) * s.2.1 - 9 * (m + 1) ^ 2 * s.1) / (m + 2) ^ 2,
    2 * (2 * m + 1) * s.2.2.1 / (m + 1), s.2.2.2 + (s.2.2.1 * s.1 * 10 ^ 9 / 36 ^ m + 1))

private lemma foldl_cubicStep (n : ℕ) :
    (List.range n).foldl cubicStep (1, 3, 1, 0) = (b[n], b[n + 1], n.centralBinom,
      ∑ m ∈ range n, (m.centralBinom * b[m] * 10 ^ 9 / 36 ^ m + 1)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, cubicStep]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
    · have h := Nat.sum_choose_sq_mul_centralBinom_recurrence n
      dsimp only
      rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by positivity)]
    · dsimp only
      rw [← Nat.succ_mul_centralBinom_succ, Nat.mul_div_cancel_left _ n.succ_pos]
    · exact (sum_range_succ _ _).symm

/-- The first `200` terms of the series, computed by the kernel. -/
private lemma sum_cubic_head_le :
    ∑ m ∈ range 200, (m.centralBinom * b[m] * 10 ^ 9 / 36 ^ m + 1) ≤ 1483608000 := by
  have h : ((List.range 200).foldl cubicStep (1, 3, 1, 0)).2.2.2 ≤ 1483608000 := by
    decide +kernel
  rwa [foldl_cubicStep] at h

/-- The return probabilities of the cubic lattice walk. -/
private lemma integral_sum_cos_div_three_pow (m : ℕ) :
    ∫ θ, ((∑ i : Fin 3, cos (2 * π * θ i)) / (3 : ℕ)) ^ (2 * m)
        ∂Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ).restrict (Set.Ioc 0 1)) =
      (m.centralBinom * b[m] : ℕ) / (36 : ℝ) ^ m := by
  have h (θ : Fin 3 → ℝ) : ((∑ i, cos (2 * π * θ i)) / (3 : ℕ)) ^ (2 * m) =
      (2 * ∑ i, cos (2 * π * θ i)) ^ (2 * m) / (36 : ℝ) ^ m := by
    rw [show (36 : ℝ) ^ m = 6 ^ (2 * m) by rw [pow_mul]; norm_num, ← div_pow]
    congr 1
    push_cast
    ring
  simp only [h, integral_div, integral_two_mul_sum_cos_pow, Nat.card_closedWalks_three]

private lemma sum_head_ofReal_le :
    ∑ m ∈ range 200, ENNReal.ofReal ((m.centralBinom * b[m] : ℕ) / (36 : ℝ) ^ m) ≤
      ENNReal.ofReal 1.483608 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  have h (m : ℕ) : ((m.centralBinom * b[m] : ℕ) : ℝ) / 36 ^ m ≤
      ((m.centralBinom * b[m] * 10 ^ 9 / 36 ^ m + 1 : ℕ) : ℝ) / 10 ^ 9 := by
    have h1 : m.centralBinom * b[m] * 10 ^ 9 <
        (m.centralBinom * b[m] * 10 ^ 9 / 36 ^ m + 1) * 36 ^ m :=
      (Nat.div_lt_iff_lt_mul (by positivity)).1 (Nat.lt_succ_self _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast h1.le
  refine (sum_le_sum fun m _ ↦ h m).trans ?_
  rw [← sum_div, ← Nat.cast_sum, div_le_iff₀ (by positivity)]
  refine (Nat.cast_le.2 sum_cubic_head_le).trans_eq ?_
  norm_num

/-- `m ^ (-3/2)` is at most a difference of `2 / √(m ∓ 1/2)`, by convexity. -/
private lemma inv_mul_sqrt_le {m : ℝ} (hm : 1 ≤ m) :
    1 / (m * √m) ≤ 2 / √(m - 1 / 2) - 2 / √(m + 1 / 2) := by
  set u := √(m - 1 / 2) with hu
  set v := √(m + 1 / 2) with hv
  have hu0 : 0 < u := sqrt_pos.2 (by linarith)
  have hv0 : 0 < v := sqrt_pos.2 (by linarith)
  have hu2 : u ^ 2 = m - 1 / 2 := sq_sqrt (by linarith)
  have hv2 : v ^ 2 = m + 1 / 2 := sq_sqrt (by linarith)
  have hs : 0 < √m := sqrt_pos.2 (by linarith)
  have hs2 : √m ^ 2 = m := sq_sqrt (by linarith)
  have huv : u * v ≤ m := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by linarith) ?_
    rw [mul_pow, hu2, hv2]
    nlinarith
  have hsum : u + v ≤ 2 * √m := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, hs2, add_sq, hu2, hv2]
    nlinarith
  have hdiff : 2 / u - 2 / v = 2 / (u * v * (u + v)) := by
    rw [div_sub_div _ _ hu0.ne' hv0.ne', div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (2 * (u * v)) * (hv2 - hu2)
  rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  nlinarith [mul_le_mul huv hsum (by positivity) (by linarith)]

/-- The bound for the terms beyond `200`. -/
private lemma two_mul_bessel_pow_three_le {m : ℝ} (hm : 200 ≤ m) :
    2 * ((1 + 1 / (10 * (m / 3))) / √(4 * π * (m / 3))) ^ 3 ≤
      0.23437 * (2 / √(m - 1 / 2) - 2 / √(m + 1 / 2)) := by
  have hm0 : 0 < m := by linarith
  have hs : 0 < √m := sqrt_pos.2 hm0
  have h1 : 1 + 1 / (10 * (m / 3)) ≤ 1.0015 := by
    have : 1 / (10 * (m / 3)) ≤ 0.0015 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have h2 : 1 / √(4 * π * (m / 3)) ≤ 0.48862 / √m := by
    rw [div_le_div_iff₀ (sqrt_pos.2 (by positivity)) hs, one_mul,
      show 4 * π * (m / 3) = 4 * π / 3 * m by ring, sqrt_mul (by positivity), ← mul_assoc]
    refine le_mul_of_one_le_left hs.le ?_
    have : 1 / 0.48862 ≤ √(4 * π / 3) := by
      refine le_sqrt_of_sq_le ?_
      nlinarith [pi_gt_d4]
    rw [div_le_iff₀ (by norm_num)] at this
    linarith
  have h3 : (1 + 1 / (10 * (m / 3))) / √(4 * π * (m / 3)) ≤ 1.0015 * (0.48862 / √m) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul h1 h2 (by positivity) (by norm_num)
  have h4 : (1 : ℝ) / √m ^ 3 = 1 / (m * √m) := by
    rw [pow_succ, sq_sqrt hm0.le]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 3) two_pos.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (h4 ▸ inv_mul_sqrt_le (by linarith : (1 : ℝ) ≤ m)) (by norm_num))
  rw [mul_pow, div_pow, mul_one_div, ← mul_assoc, mul_div_assoc']
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- The tail of the series. -/
private lemma tsum_tail_le :
    ∑' k : ℕ, ENNReal.ofReal (((k + 200).centralBinom * b[k + 200] : ℕ) / (36 : ℝ) ^ (k + 200)) ≤
      ENNReal.ofReal (0.23437 * (2 * 0.0708)) := by
  set F : ℕ → ℝ := fun k ↦ 2 / √((k + 200 : ℝ) - 1 / 2) with hF
  have hterm (k : ℕ) : (((k + 200).centralBinom * b[k + 200] : ℕ) : ℝ) / 36 ^ (k + 200) ≤
      0.23437 * (F k - F (k + 1)) := by
    have hm : (200 : ℝ) ≤ (k + 200 : ℕ) := by exact_mod_cast Nat.le_add_left 200 k
    have h64 : (64 : ℝ) ≤ ((k + 200 : ℕ) : ℝ) / 3 := by linarith
    have h1 := integral_sum_cos_div_pow_le (ι := Fin 3) (k + 200)
    rw [Fintype.card_fin, integral_sum_cos_div_three_pow] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (integral_nonneg fun _ ↦ (exp_pos _).le)
      (integral_exp_neg_mul_one_sub_cos_le h64) 3) two_pos.le).trans ?_)
    refine (two_mul_bessel_pow_three_le hm).trans_eq ?_
    simp only [hF]
    push_cast
    ring_nf
  have hF0 : F 0 ≤ 2 * 0.0708 := by
    have : 1 / 0.0708 ≤ √((200 : ℝ) - 1 / 2) := by
      refine le_sqrt_of_sq_le ?_
      norm_num
    simp only [hF, Nat.cast_zero, zero_add]
    rw [div_le_iff₀ (sqrt_pos.2 (by norm_num))]
    rw [div_le_iff₀ (by norm_num)] at this
    linarith
  refine ENNReal.tsum_le_of_sum_range_le fun n ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ by positivity]
  refine ENNReal.ofReal_le_ofReal ((sum_le_sum fun k _ ↦ hterm k).trans ?_)
  rw [← mul_sum, sum_range_sub']
  refine mul_le_mul_of_nonneg_left ((sub_le_self _ ?_).trans hF0) (by norm_num)
  positivity

/-- **The Green function of `ℤ ^ 3`** is at most `0.2528`. Its value, Watson's integral divided by
`6`, is about `0.252731`. -/
theorem lintegral_inv_eigenvalue_three_le :
    ∫⁻ θ, (ENNReal.ofReal (∑ i : Fin 3, (2 - 2 * cos (2 * π * θ i))))⁻¹
        ∂Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ).restrict (Set.Ioc 0 1)) ≤
      ENNReal.ofReal 0.2528 := by
  refine (lintegral_inv_eigenvalue_le_tsum (ι := Fin 3)).trans ?_
  simp only [Fintype.card_fin, integral_sum_cos_div_three_pow]
  rw [← Summable.sum_add_tsum_nat_add' (k := 200)
    (f := fun m : ℕ ↦ ENNReal.ofReal ((m.centralBinom * b[m] : ℕ) / (36 : ℝ) ^ m))
    CompleteLattice.summable]
  refine (mul_le_mul' le_rfl (add_le_add sum_head_ofReal_le tsum_tail_le)).trans ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end Real
