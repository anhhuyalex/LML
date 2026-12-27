/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.MarkovChain.LogSobolev.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpNormInterpolation
import LeanMachineLearning.ForMathlib.Probability.LogSobolevMoments
import LeanMachineLearning.ForMathlib.Probability.MarkovChain.L1L2Inequality
import TauCeti.MeasureTheory.Measure.Bool
import TauCeti.Probability.MarkovChain.LogSobolev.TwoPoint
import TauCeti.Probability.MarkovChain.Product.LogSobolev

/-!
# Moments from the logarithmic Sobolev inequality of a reversible chain

A finite reversible chain with `c Ent (g²) ≤ E g` satisfies the `L^q` Poincaré inequalities
`‖f - E f‖_q² ≤ (q - 1) / (2 c) ‖Γ f‖_q²`, `q ≥ 2`, where
`(Γ f x)² = ∑ y, κ(x, y) (f x - f y)²`. The chain that redraws one coordinate gives the inequality
on finite product spaces, and in particular on the cube, with constants that do not depend on the
number of coordinates.

## Main results

* `ProbabilityTheory.Kernel.IsReversible.lpNorm_sq_le`:
  `‖f‖_q² ≤ ‖f‖_2² + (q - 2) / (2 c) ‖Γ f‖_q²`.
* `ProbabilityTheory.Kernel.IsReversible.lpNorm_sub_integral_sq_le`: the `L^q` Poincaré inequality.
* `ProbabilityTheory.lpNorm_sub_integral_pi_sq_le`: finite product spaces.
* `ProbabilityTheory.lpNorm_sub_integral_pi_bool_sq_le`: the uniform measure on the cube.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 8.5(d).
-/

public section

open MeasureTheory Set Filter Topology Finset Function
open Real (exp log exp_pos exp_add exp_mul exp_log exp_natCast_mul exp_le_one_iff
  sq_sqrt sqrt_nonneg norm_eq_abs)
open scoped ENNReal

namespace ProbabilityTheory

private theorem sq_exp_half_mul (p a : ℝ) : exp (p / 2 * a) ^ 2 = exp (p * a) := by
  rw [← exp_natCast_mul]
  push_cast
  ring_nf

/-- The substitute for the chain rule: `(e^{pa/2} - e^{pb/2})² ≤ (p/2)² e^{(p-2)a} (e^a - e^b)²`
for `b ≤ a` and `p ≥ 2`. -/
private theorem sq_exp_sub_exp_le {p a b : ℝ} (hp : 2 ≤ p) (hab : b ≤ a) :
    (exp (p / 2 * a) - exp (p / 2 * b)) ^ 2 ≤
      p ^ 2 / 4 * (exp ((p - 2) * a) * (exp a - exp b) ^ 2) := by
  have h1 : 1 - exp (p / 2 * (b - a)) ≤ p / 2 * (1 - exp (b - a)) := by
    have := one_add_mul_self_le_rpow_one_add (s := exp (b - a) - 1) (p := p / 2)
      (by linarith [exp_pos (b - a)]) (by linarith)
    rw [add_sub_cancel, ← exp_mul, mul_comm (b - a)] at this
    linarith
  have h2 : exp (p / 2 * a) - exp (p / 2 * b) =
      exp (p / 2 * a) * (1 - exp (p / 2 * (b - a))) := by
    rw [mul_sub, mul_one, ← exp_add]
    ring_nf
  have h3 : exp a - exp b = exp a * (1 - exp (b - a)) := by
    rw [mul_sub, mul_one, ← exp_add, add_sub_cancel]
  have h4 : exp ((p - 2) * a) * exp a ^ 2 = exp (p / 2 * a) ^ 2 := by
    rw [sq_exp_half_mul, ← exp_natCast_mul, ← exp_add]
    push_cast
    ring_nf
  have h5 : 0 ≤ 1 - exp (p / 2 * (b - a)) :=
    sub_nonneg.2 (exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)))
  calc _ = exp (p / 2 * a) ^ 2 * (1 - exp (p / 2 * (b - a))) ^ 2 := by rw [h2, mul_pow]
    _ ≤ exp (p / 2 * a) ^ 2 * (p / 2 * (1 - exp (b - a))) ^ 2 := by gcongr
    _ = _ := by
      rw [h3, ← h4]
      ring

namespace Kernel

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} {π : Measure S} [IsProbabilityMeasure π] {c q : ℝ}

/-- For a reversible chain, the energy of `exp (p X / 2)` is controlled by the increments of
`exp X`, evaluated at the larger of the two values. -/
private theorem dirichletForm_exp_le (hrev : κ.IsReversible π) (X : S → ℝ) {p : ℝ} (hp : 2 ≤ p) :
    κ.dirichletForm π (fun x => exp (p / 2 * X x)) ≤ p ^ 2 / 4 *
      ∫ x, exp ((p - 2) * X x) * ∑ y, (κ x).real {y} * (exp (X x) - exp (X y)) ^ 2 ∂π := by
  let Q (x y : S) : ℝ := π.real {x} * (κ x).real {y}
  have hQ (x y : S) : Q x y = Q y x := by
    have := congrArg ENNReal.toReal (isReversible_iff_singleton.1 hrev x y)
    simpa [Q, measureReal_def] using this
  have hQ0 (x y : S) : 0 ≤ Q x y := by positivity
  let H (x y : S) : ℝ := p ^ 2 / 4 * (exp ((p - 2) * X x) * (exp (X x) - exp (X y)) ^ 2)
  have hH0 (x y : S) : 0 ≤ H x y := by positivity
  have hH (x y : S) : (exp (p / 2 * X x) - exp (p / 2 * X y)) ^ 2 ≤ H x y + H y x := by
    rcases le_total (X y) (X x) with h | h
    · exact (sq_exp_sub_exp_le hp h).trans (le_add_of_nonneg_right (hH0 _ _))
    · rw [← neg_sq, neg_sub]
      exact (sq_exp_sub_exp_le hp h).trans (le_add_of_nonneg_left (hH0 _ _))
  have h1 : ∑ x, ∑ y, Q x y * H y x = ∑ x, ∑ y, Q x y * H x y := by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hQ]
  have h2 := κ.sum_sum_mul_sub_sq_eq_two_mul_dirichletForm π fun x => exp (p / 2 * X x)
  have h3 : ∑ x, ∑ y, Q x y * (exp (p / 2 * X x) - exp (p / 2 * X y)) ^ 2 ≤
      ∑ x, ∑ y, (Q x y * H x y + Q x y * H y x) :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hH x y) (hQ0 x y)
  simp only [sum_add_distrib, h1] at h3
  rw [integral_fintype Integrable.of_finite, mul_sum]
  have h4 : ∑ x, ∑ y, Q x y * H x y = ∑ x, p ^ 2 / 4 * (π.real {x} • (exp ((p - 2) * X x) *
      ∑ y, (κ x).real {y} * (exp (X x) - exp (X y)) ^ 2)) := by
    refine sum_congr rfl fun x _ => ?_
    simp only [smul_eq_mul, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  linarith

/-- **Moments from the logarithmic Sobolev inequality of a finite reversible chain.** Let
`c Ent (g²) ≤ E g` for all `g`, with `c > 0`. Then for `q ≥ 2` and all `f`
`‖f‖_q² ≤ ‖f‖_2² + (q - 2) / (2 c) ‖Γ f‖_q²`, where `(Γ f x)² = ∑ y, κ(x, y) (f x - f y)²`. -/
theorem IsReversible.lpNorm_sq_le (hrev : κ.IsReversible π) (hc0 : 0 < c)
    (hc : ∀ g : S → ℝ, c * π.entropy (fun x => g x ^ 2) ≤ κ.dirichletForm π g) (hq : 2 ≤ q)
    (f : S → ℝ) :
    lpNorm f (ENNReal.ofReal q) π ^ 2 ≤ lpNorm f 2 π ^ 2 + (q - 2) / (2 * c) *
      lpNorm (fun x => √(∑ y, (κ x).real {y} * (f x - f y) ^ 2)) (ENNReal.ofReal q) π ^ 2 := by
  let W : S → ℝ := fun x => √(∑ y, (κ x).real {y} * (f x - f y) ^ 2)
  have hW (x : S) : W x ^ 2 = ∑ y, (κ x).real {y} * (f x - f y) ^ 2 :=
    sq_sqrt (sum_nonneg fun y _ => by positivity)
  have key {δ : ℝ} (hδ : 0 < δ) : lpNorm f (ENNReal.ofReal q) π ^ 2 ≤
      (lpNorm f 2 π + δ) ^ 2 + (q - 2) / (2 * c) * lpNorm W (ENNReal.ofReal q) π ^ 2 := by
    have hpos (x : S) : 0 < |f x| + δ := by positivity
    let X : S → ℝ := fun x => log (|f x| + δ)
    have hX (x : S) : exp (X x) = |f x| + δ := exp_log (hpos x)
    obtain ⟨B, hB⟩ : ∃ B, ∀ x, |X x| ≤ B :=
      ⟨∑ x, |X x|, fun x => single_le_sum (fun y _ => abs_nonneg (X y)) (mem_univ x)⟩
    have hinc (x y : S) : (exp (X x) - exp (X y)) ^ 2 ≤ (f x - f y) ^ 2 := by
      rw [hX, hX, add_sub_add_right_eq_sub]
      exact sq_le_sq.2 (abs_abs_sub_abs_le _ _)
    have hmain := lpNorm_exp_sq_le_of_entropy_le (μ := π) (X := X) (W := W) hq
      (C := 1 / (2 * c)) (by positivity) Measurable.of_discrete.aemeasurable hB
      (fun x => sqrt_nonneg _) .of_discrete fun p hp => by
        have h1 := (hc fun x => exp (p / 2 * X x)).trans (dirichletForm_exp_le hrev X hp.1.le)
        simp only [sq_exp_half_mul] at h1
        have h2 : ∫ x, exp ((p - 2) * X x) * ∑ y, (κ x).real {y} * (exp (X x) - exp (X y)) ^ 2 ∂π ≤
            ∫ x, exp ((p - 2) * X x) * W x ^ 2 ∂π := by
          refine integral_mono .of_finite .of_finite fun x => ?_
          simp only [hW]
          exact mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (hinc x y) measureReal_nonneg) (exp_pos _).le
        have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        rw [← le_div_iff₀' hc0] at h3
        refine h3.trans_eq ?_
        field_simp
        ring
    have h1 : lpNorm f (ENNReal.ofReal q) π ≤
        lpNorm (fun x => exp (X x)) (ENNReal.ofReal q) π :=
      lpNorm_mono_real .of_discrete fun x => by
        rw [hX, norm_eq_abs]
        linarith
    have h2 : lpNorm (fun x => exp (X x)) 2 π ≤ lpNorm f 2 π + δ := by
      have h3 := lpNorm_add_le (f := fun x => |f x|) (g := fun _ : S => δ) (μ := π) (p := 2)
        .of_discrete one_le_two
      rw [lpNorm_fun_abs .of_discrete, lpNorm_const two_ne_zero (IsProbabilityMeasure.ne_zero π)]
        at h3
      simpa [hX, abs_of_pos hδ, Pi.add_def] using h3
    calc _ ≤ _ := pow_le_pow_left₀ lpNorm_nonneg h1 2
      _ ≤ _ := hmain
      _ ≤ _ := add_le_add (pow_le_pow_left₀ lpNorm_nonneg h2 2) (le_of_eq (by ring))
  have hlim : Tendsto (fun δ : ℝ => (lpNorm f 2 π + δ) ^ 2 +
      (q - 2) / (2 * c) * lpNorm W (ENNReal.ofReal q) π ^ 2) (𝓝[>] 0)
      (𝓝 ((lpNorm f 2 π + 0) ^ 2 + (q - 2) / (2 * c) * lpNorm W (ENNReal.ofReal q) π ^ 2)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun δ hδ => key hδ)

/-- **The `L^q` Poincaré inequality of a finite reversible chain.** If `c Ent (g²) ≤ E g` for all
`g`, with `c > 0`, then `‖f - E f‖_q² ≤ (q - 1) / (2 c) ‖Γ f‖_q²` for `q ≥ 2` and all `f`, where
`(Γ f x)² = ∑ y, κ(x, y) (f x - f y)²`. -/
theorem IsReversible.lpNorm_sub_integral_sq_le (hrev : κ.IsReversible π) (hc0 : 0 < c)
    (hc : ∀ g : S → ℝ, c * π.entropy (fun x => g x ^ 2) ≤ κ.dirichletForm π g) (hq : 2 ≤ q)
    (f : S → ℝ) :
    lpNorm (fun x => f x - ∫ y, f y ∂π) (ENNReal.ofReal q) π ^ 2 ≤ (q - 1) / (2 * c) *
      lpNorm (fun x => √(∑ y, (κ x).real {y} * (f x - f y) ^ 2)) (ENNReal.ofReal q) π ^ 2 := by
  let W : S → ℝ := fun x => √(∑ y, (κ x).real {y} * (f x - f y) ^ 2)
  have h1 := hrev.lpNorm_sq_le hc0 hc hq fun x => f x - ∫ y, f y ∂π
  simp only [sub_sub_sub_cancel_right] at h1
  have h2 := κ.two_mul_mul_variance_le_dirichletForm_of_entropy_sq_le π (fun g _ => hc g) f
  have h3 : lpNorm W 2 π ^ 2 = 2 * κ.dirichletForm π f := by
    rw [sq_lpNorm_two_eq_integral_norm_sq .of_discrete, integral_fintype .of_finite,
      ← sum_sum_mul_sub_sq_eq_two_mul_dirichletForm]
    refine sum_congr rfl fun x _ => ?_
    rw [norm_eq_abs, sq_abs, sq_sqrt (sum_nonneg fun y _ => by positivity)]
    simp only [smul_eq_mul, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  have h4 : lpNorm (fun x => f x - ∫ y, f y ∂π) 2 π ^ 2 = Var[f; π] := by
    rw [sq_lpNorm_two_eq_integral_norm_sq .of_discrete,
      variance_eq_integral Measurable.of_discrete.aemeasurable]
    simp only [norm_eq_abs, sq_abs]
  have h5 : lpNorm W 2 π ^ 2 ≤ lpNorm W (ENNReal.ofReal q) π ^ 2 :=
    pow_le_pow_left₀ lpNorm_nonneg (ENNReal.toReal_mono (MemLp.of_discrete).eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by simpa using ENNReal.ofReal_le_ofReal hq))) 2
  have h6 : Var[f; π] ≤ 1 / (2 * c) * lpNorm W (ENNReal.ofReal q) π ^ 2 := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith [κ.dirichletForm_nonneg π f]
  rw [h4] at h1
  calc _ ≤ _ := h1
    _ ≤ 1 / (2 * c) * lpNorm W (ENNReal.ofReal q) π ^ 2 +
        (q - 2) / (2 * c) * lpNorm W (ENNReal.ofReal q) π ^ 2 := by gcongr
    _ = _ := by ring

end Kernel

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*} [∀ i, MeasurableSpace (T i)]
  [∀ i, MeasurableSingletonClass (T i)] [∀ i, Fintype (T i)]

omit [∀ i, Fintype (T i)] in
/-- **The `L^q` Poincaré inequality of a finite product space.** If `c Ent (g²) ≤ Var g` for all
functions `g` of one coordinate, with `c > 0`, then
`‖f - E f‖_q² ≤ (q - 1) / (2 c) ‖Γ f‖_q²` for `q ≥ 2` and all `f`, where `(Γ f x)²` is the sum over
the coordinates `i` of the mean of `(f x - f x')²`, and `x'` is `x` with the coordinate `i` redrawn.
The constant does not depend on the number of coordinates. -/
theorem lpNorm_sub_integral_pi_sq_le [∀ i, Finite (T i)] (π : ∀ i, Measure (T i))
    [∀ i, IsProbabilityMeasure (π i)] {c q : ℝ} (hc0 : 0 < c)
    (hc : ∀ i (g : T i → ℝ), c * (π i).entropy (fun x => g x ^ 2) ≤ Var[g; π i]) (hq : 2 ≤ q)
    (f : (∀ i, T i) → ℝ) :
    lpNorm (fun x => f x - ∫ y, f y ∂Measure.pi π) (ENNReal.ofReal q) (Measure.pi π) ^ 2 ≤
      (q - 1) / (2 * c) * lpNorm (fun x => √(∑ i, ∫ y, (f x - f (update x i y)) ^ 2 ∂π i))
        (ENNReal.ofReal q) (Measure.pi π) ^ 2 := by
  have (i : ι) := Fintype.ofFinite (T i)
  have h := (Kernel.isReversible_coordinateKernel_const π fun _ => 1).lpNorm_sub_integral_sq_le hc0
    (Kernel.mul_entropy_sq_le_dirichletForm_coordinateKernel _ _ π fun i g => by
      simpa [Kernel.dirichletForm_const_kernel] using hc i g) hq f
  have h1 (x : ∀ i, T i) : ∑ y, (Kernel.coordinateKernel (fun _ => 1)
      (fun i => Kernel.const (T i) (π i)) x).real {y} * (f x - f y) ^ 2 =
        ∑ i, ∫ y, (f x - f (update x i y)) ^ 2 ∂π i := by
    have h2 := Kernel.integral_coordinateKernel_const π (fun _ => 1) (fun y => (f x - f y) ^ 2) x
    rw [integral_fintype Integrable.of_finite] at h2
    simpa using h2
  simpa only [h1] using h

/-- **The `L^q` Poincaré inequality of the uniform measure on the cube**:
`‖f - E f‖_q² ≤ (q - 1) / 2 · ‖(∑ i, (Dᵢ f)²)^{1/2}‖_q²` for `q ≥ 2`, where `Dᵢ f` is the
difference of the values of `f` with the coordinate `i` set to `true` and to `false`. -/
theorem lpNorm_sub_integral_pi_bool_sq_le (π : ι → Measure Bool) [∀ i, IsProbabilityMeasure (π i)]
    (hπ : ∀ i, (π i).real {false} = 1 / 2) {q : ℝ} (hq : 2 ≤ q) (f : (ι → Bool) → ℝ) :
    lpNorm (fun x => f x - ∫ y, f y ∂Measure.pi π) (ENNReal.ofReal q) (Measure.pi π) ^ 2 ≤
      (q - 1) / 2 * lpNorm (fun x => √(∑ i, (f (update x i true) - f (update x i false)) ^ 2))
        (ENNReal.ofReal q) (Measure.pi π) ^ 2 := by
  have h := lpNorm_sub_integral_pi_sq_le π one_half_pos (fun i g => by
    have := (π i).twoPointConstant_mul_entropy_sq_le_variance g
    rwa [hπ, Real.twoPointConstant_half] at this) hq f
  have hπ' (i : ι) : (π i).real {true} = 1 / 2 := by
    rw [probReal_singleton_true_eq_one_sub, hπ]
    norm_num
  have h1 (x : ι → Bool) : √(∑ i, ∫ y, (f x - f (update x i y)) ^ 2 ∂π i) =
      √(1 / 2) * √(∑ i, (f (update x i true) - f (update x i false)) ^ 2) := by
    rw [← Real.sqrt_mul (by norm_num), mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [integral_fintype Integrable.of_finite]
    simp only [Fintype.sum_bool, hπ, hπ', smul_eq_mul]
    rcases hx : x i with _ | _
    · rw [show f x = f (update x i false) by rw [← hx, update_eq_self]]
      ring
    · rw [show f x = f (update x i true) by rw [← hx, update_eq_self]]
      ring
  simp only [h1] at h
  refine h.trans_eq ?_
  rw [show (fun x => √(1 / 2) * √(∑ i, (f (update x i true) - f (update x i false)) ^ 2)) =
      √(1 / 2) • fun x => √(∑ i, (f (update x i true) - f (update x i false)) ^ 2) from rfl,
    lpNorm_const_smul]
  simp only [mul_pow, coe_nnNorm, norm_eq_abs, sq_abs, sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring

end Pi

end ProbabilityTheory
