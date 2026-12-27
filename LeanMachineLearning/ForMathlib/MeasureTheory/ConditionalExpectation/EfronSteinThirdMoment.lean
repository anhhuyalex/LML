/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.EfronStein
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.FiniteProduct
public import Mathlib.Data.Matrix.Mul
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate

/-!
# The third absolute central moment of a function of independent variables

Let `φ` be a function on a finite product of probability spaces, and let the reset of the
coordinate `i` to a fixed point change `φ` by at most `D i (ω i)`. The Efron-Stein inequality bounds
the variance of `φ` by `S ^ 2 = ∑ i, 𝔼 (D i) ^ 2`. This file shows that the third absolute central
moment is at most `9 S ^ 3 + 2 ∑ i, 𝔼 (D i) ^ 3`. The increments need no exponential moments.

The proof applies the Efron-Stein inequality a second time, to the power `|φ - 𝔼 φ| ^ (3 / 2)`.

## Main results

* `MeasureTheory.integrable_pi_mul_of_update_eq`: a function of the coordinate `i` and a function
  that does not depend on this coordinate have an integrable product.
* `MeasureTheory.integral_abs_sub_integral_pow_three_le`: the third absolute central moment.
* `MeasureTheory.integral_abs_dotProduct_pow_three_le`: the third absolute moment of a linear form
  of independent centered variables.
-/

public section

open MeasureTheory ProbabilityTheory Function

/-- The difference of the powers `|a| ^ (3 / 2)` and `|b| ^ (3 / 2)`, written with square roots. -/
theorem Real.sq_sqrt_abs_pow_three_sub_le {a b d : ℝ} (h : |a - b| ≤ d) :
    (√|a| ^ 3 - √|b| ^ 3) ^ 2 ≤ 4 * (d ^ 2 * |b|) + 2 * d ^ 3 := by
  have hd := (abs_nonneg _).trans h
  have hu := Real.sqrt_nonneg |a|
  have hv := Real.sqrt_nonneg |b|
  have hu2 := Real.sq_sqrt (abs_nonneg a)
  have hv2 := Real.sq_sqrt (abs_nonneg b)
  have h0 := abs_le.1 ((abs_abs_sub_abs_le a b).trans h)
  have h1 : (|a| - |b|) ^ 2 ≤ d ^ 2 := sq_le_sq' h0.1 h0.2
  have h2 : |a| ≤ |b| + d := by linarith [h0.2]
  set u := √|a|
  set v := √|b|
  have h3 : (u ^ 2 + u * v + v ^ 2) ^ 2 ≤ (u + v) ^ 2 * (2 * (u ^ 2 + v ^ 2)) := by
    nlinarith [mul_nonneg hu hv, sq_nonneg (u - v), sq_nonneg (u + v), sq_nonneg (u ^ 2 - v ^ 2),
      mul_nonneg (mul_nonneg hu hv) (sq_nonneg (u - v)), sq_nonneg (u * v)]
  calc (u ^ 3 - v ^ 3) ^ 2 = (u - v) ^ 2 * (u ^ 2 + u * v + v ^ 2) ^ 2 := by ring
    _ ≤ (u - v) ^ 2 * ((u + v) ^ 2 * (2 * (u ^ 2 + v ^ 2))) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = (|a| - |b|) ^ 2 * (2 * (|a| + |b|)) := by rw [← hu2, ← hv2]; ring
    _ ≤ d ^ 2 * (2 * (|b| + d + |b|)) := by gcongr
    _ = _ := by ring

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- **A function of the coordinate `i` and a function that does not depend on it** have an
integrable product, if both are integrable. The integral of the product is
`MeasureTheory.integral_pi_mul_of_update_eq`. -/
theorem integrable_pi_mul_of_update_eq {𝕜 : Type*} [RCLike 𝕜] (i : ι) {f : Ω i → 𝕜}
    {g : (∀ i, Ω i) → 𝕜} (hf : Integrable f (μ i)) (hg : Integrable g (Measure.pi μ))
    (hgi : ∀ ω t, g (update ω i t) = g ω) :
    Integrable (fun ω => f (ω i) * g ω) (Measure.pi μ) := by
  have hm : AEStronglyMeasurable (fun ω => f (ω i) * g ω) (Measure.pi μ) :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_eval μ i).quasiMeasurePreserving).mul hg.aestronglyMeasurable
  refine ((measurePreserving_update_pi μ i).integrable_comp hm).1 ?_
  refine (hg.mul_prod hf).congr (.of_forall fun p => ?_)
  simp only [comp_apply, update_self, hgi]
  ring

/-- The mean absolute value is at most the square root of a bound for the second moment. -/
private theorem integral_abs_le_of_integral_sq_le {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] {f : X → ℝ} (hf : MemLp f 2 P) {S : ℝ} (hS : 0 ≤ S)
    (h : ∫ x, f x ^ 2 ∂P ≤ S ^ 2) : ∫ x, |f x| ∂P ≤ S := by
  have h1 := (le_abs_self _).trans (abs_integral_mul_le_of_integral_sq_le (X := fun x => |f x|)
    (Y := fun _ => 1) hf.abs (memLp_const 1) hS zero_le_one (by simpa only [sq_abs] using h)
      (by simp))
  simpa only [mul_one] using h1

/-- The square root of a power `|f| ^ 3` is square integrable if `f` has a third moment. -/
private theorem memLp_two_sqrt_abs_pow_three {X : Type*} [MeasurableSpace X] {P : Measure X}
    {f : X → ℝ} (hf : MemLp f 3 P) : MemLp (fun x => √|f x| ^ 3) 2 P := by
  have hc : Continuous fun y : ℝ => √|y| ^ 3 := by fun_prop
  refine (memLp_two_iff_integrable_sq (hc.comp_aestronglyMeasurable hf.aestronglyMeasurable)).2 ?_
  refine (hf.integrable_norm_pow (by norm_num)).congr (.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs]
  rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt (abs_nonneg _)]

/-- **The Efron-Stein inequality for the power `|H| ^ (3 / 2)`,** if the reset of the coordinate `i`
changes `H` by at most `D i (ω i)`, and `𝔼 |H|` and all `𝔼 D i` are at most `S`. -/
private theorem integral_sq_sqrt_abs_pow_three_sub_le {H : (∀ i, Ω i) → ℝ} (hHm : Measurable H)
    (hH3 : MemLp H 3 (Measure.pi μ)) (c : ∀ i, Ω i) {D : ∀ i, Ω i → ℝ}
    (hDi : ∀ i ω, |H ω - H (update ω i (c i))| ≤ D i (ω i)) (hD3 : ∀ i, MemLp (D i) 3 (μ i))
    (hD0 : ∀ i t, 0 ≤ D i t) {S : ℝ} (hH1 : ∫ ω, |H ω| ∂Measure.pi μ ≤ S)
    (hD1 : ∀ i, ∫ t, D i t ∂μ i ≤ S) :
    ∫ ω, (√|H ω| ^ 3 - ∫ x, √|H x| ^ 3 ∂Measure.pi μ) ^ 2 ∂Measure.pi μ ≤
      8 * ((∑ i, ∫ t, D i t ^ 2 ∂μ i) * S) + 2 * ∑ i, ∫ t, D i t ^ 3 ∂μ i := by
  set P := Measure.pi μ with hP
  have hev (i : ι) := measurePreserving_eval μ i
  have hD2 (i : ι) : MemLp (D i) 2 (μ i) := (hD3 i).mono_exponent (by norm_num)
  -- the functions with a reset coordinate
  have hR (i : ι) : MemLp (fun ω => H (update ω i (c i))) 3 P :=
    (hH3.sub (((hD3 i).comp_measurePreserving (hev i)).mono' (hHm.sub
      (hHm.comp measurable_update_left)).aestronglyMeasurable (.of_forall fun ω => hDi i ω))).ae_eq
        (.of_forall fun ω => sub_sub_cancel _ _)
  have hR1 (i : ι) : ∫ ω, |H (update ω i (c i))| ∂P ≤ 2 * S := by
    have hDe := (hev i).integrable_comp_of_integrable ((hD2 i).integrable one_le_two)
    refine (integral_mono ((hR i).integrable (by norm_num)).abs
      ((hH3.integrable (by norm_num)).abs.add hDe) fun ω => ?_).trans ?_
    · have h := abs_sub_abs_le_abs_sub (H (update ω i (c i))) (H ω)
      rw [abs_sub_comm (H (update ω i (c i)))] at h
      simp only [Pi.add_apply, comp_apply, eval]
      linarith [hDi i ω]
    · rw [integral_add' (hH3.integrable (by norm_num)).abs hDe]
      have e := integral_comp_eval (μ := μ) (i := i) (hD2 i).aestronglyMeasurable
      simp only [comp_def, eval]
      linarith [hD1 i]
  have hF := memLp_two_sqrt_abs_pow_three hH3
  have hsm : Measurable fun ω => √|H ω| := (continuous_abs.measurable.comp hHm).sqrt
  have hFm : Measurable fun ω => √|H ω| ^ 3 := hsm.pow_const 3
  refine (integral_sq_sub_integral_le_sum_of_update_eq μ hF
    (ψ := fun i ω => √|H (update ω i (c i))| ^ 3) (fun i => memLp_two_sqrt_abs_pow_three (hR i))
    fun i ω t => by rw [update_idem]).trans ?_
  rw [show 8 * ((∑ i, ∫ t, D i t ^ 2 ∂μ i) * S) = ∑ i, 4 * ((∫ t, D i t ^ 2 ∂μ i) * (2 * S)) by
    rw [← Finset.mul_sum, ← Finset.sum_mul]; ring, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hD3i : Integrable (fun t => D i t ^ 3) (μ i) :=
    ((hD3 i).integrable_norm_pow (by norm_num)).congr (.of_forall fun t => by
      simp [abs_of_nonneg (hD0 i t)])
  have hup (ω : ∀ i, Ω i) (t : Ω i) :
      |H (update (update ω i t) i (c i))| = |H (update ω i (c i))| := by rw [update_idem]
  have h2 := integrable_pi_mul_of_update_eq μ i (hD2 i).integrable_sq
    ((hR i).integrable (by norm_num)).abs hup
  have h3 := integral_pi_mul_of_update_eq μ i (fun t => D i t ^ 2)
    (g := fun ω => |H (update ω i (c i))|) hup
  have hD3e := (hev i).integrable_comp_of_integrable hD3i
  refine (integral_mono_of_nonneg (.of_forall fun ω => sq_nonneg _)
    ((h2.const_mul 4).add (hD3e.const_mul 2)) (.of_forall fun ω =>
      Real.sq_sqrt_abs_pow_three_sub_le (hDi i ω))).trans ?_
  rw [integral_add' (h2.const_mul 4) (hD3e.const_mul 2), integral_const_mul, integral_const_mul,
    h3]
  have e := integral_comp_eval (μ := μ) (i := i) hD3i.aestronglyMeasurable
  simp only [comp_def, eval, e]
  have h0 : 0 ≤ ∫ t, D i t ^ 2 ∂μ i := integral_nonneg fun t => sq_nonneg (D i t)
  gcongr
  exact hR1 i

/-- **The third absolute central moment of a function of independent variables.** Let the reset of
the coordinate `i` to the point `c i` change `φ` by at most `D i (ω i)`. With
`S ^ 2 = ∑ i, 𝔼 (D i) ^ 2`, the third absolute central moment of `φ` is at most
`9 S ^ 3 + 2 ∑ i, 𝔼 (D i) ^ 3`. -/
theorem integral_abs_sub_integral_pow_three_le {φ : (∀ i, Ω i) → ℝ} (hφ : Measurable φ)
    (hφ3 : MemLp φ 3 (Measure.pi μ)) (c : ∀ i, Ω i) {D : ∀ i, Ω i → ℝ}
    (hD : ∀ i ω, |φ ω - φ (update ω i (c i))| ≤ D i (ω i)) (hD3 : ∀ i, MemLp (D i) 3 (μ i)) :
    ∫ ω, |φ ω - ∫ x, φ x ∂Measure.pi μ| ^ 3 ∂Measure.pi μ ≤
      9 * √(∑ i, ∫ t, D i t ^ 2 ∂μ i) ^ 3 + 2 * ∑ i, ∫ t, D i t ^ 3 ∂μ i := by
  set P := Measure.pi μ with hP
  set S := √(∑ i, ∫ t, D i t ^ 2 ∂μ i) with hS
  set H : (∀ i, Ω i) → ℝ := fun ω => φ ω - ∫ x, φ x ∂P with hH
  have hD0 (i : ι) (t : Ω i) : 0 ≤ D i t := by
    simpa using (abs_nonneg _).trans (hD i (update c i t))
  have hD2 (i : ι) : MemLp (D i) 2 (μ i) := (hD3 i).mono_exponent (by norm_num)
  have hS2 : S ^ 2 = ∑ i, ∫ t, D i t ^ 2 ∂μ i := Real.sq_sqrt
    (Finset.sum_nonneg fun i _ => integral_nonneg fun t => sq_nonneg _)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hSi (i : ι) : ∫ t, D i t ^ 2 ∂μ i ≤ S ^ 2 := hS2 ▸
    Finset.single_le_sum (f := fun i => ∫ t, D i t ^ 2 ∂μ i)
      (fun i _ => integral_nonneg fun t => sq_nonneg _) (Finset.mem_univ i)
  have hHm : Measurable H := hφ.sub_const _
  have hH3 : MemLp H 3 P := hφ3.sub (memLp_const _)
  have hH2 : MemLp H 2 P := hH3.mono_exponent (by norm_num)
  have hDi (i : ι) (ω : ∀ i, Ω i) : |H ω - H (update ω i (c i))| ≤ D i (ω i) := by
    simpa only [hH, sub_sub_sub_cancel_right] using hD i ω
  have hHs : ∫ ω, H ω ^ 2 ∂P ≤ S ^ 2 := hS2 ▸ integral_sq_sub_integral_le_sum_of_abs_sub_update_le
    μ hφ (hφ3.mono_exponent (by norm_num)) c hD hD2
  have hH1 := integral_abs_le_of_integral_sq_le hH2 hS0 hHs
  have hF := memLp_two_sqrt_abs_pow_three hH3
  have hsm : Measurable fun ω => √|H ω| := (continuous_abs.measurable.comp hHm).sqrt
  have hFm : Measurable fun ω => √|H ω| ^ 3 := hsm.pow_const 3
  have h1 := integral_sq_sqrt_abs_pow_three_sub_le μ hHm hH3 c hDi hD3 hD0 hH1 fun i => by
    simpa only [abs_of_nonneg (hD0 i _)] using
      integral_abs_le_of_integral_sq_le (hD2 i) hS0 (hSi i)
  rw [← hS2, show S ^ 2 * S = S ^ 3 by ring] at h1
  -- the mean of the power
  have h4 : (∫ ω, √|H ω| ^ 3 ∂P) ^ 2 ≤ S ^ 3 := by
    have hs : MemLp (fun ω => √|H ω|) 2 P :=
      (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).2
        ((hH3.integrable (by norm_num)).abs.congr (.of_forall fun ω =>
          (Real.sq_sqrt (abs_nonneg _)).symm))
    have h := abs_integral_mul_le_of_integral_sq_le hs hH2.abs (Real.sqrt_nonneg S) hS0
      (by simpa only [Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt hS0] using hH1)
      (by simpa only [Pi.abs_apply, sq_abs] using hHs)
    have e (ω : ∀ i, Ω i) : √|H ω| * |H ω| = √|H ω| ^ 3 := by
      nth_rewrite 2 [← Real.sq_sqrt (abs_nonneg (H ω))]
      ring
    simp only [Pi.abs_apply, e] at h
    calc _ ≤ (√S * S) ^ 2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
      _ = S ^ 3 := by rw [mul_pow, Real.sq_sqrt hS0]; ring
  have h5 : ∫ ω, (√|H ω| ^ 3 - ∫ x, √|H x| ^ 3 ∂P) ^ 2 ∂P =
      ∫ ω, (√|H ω| ^ 3) ^ 2 ∂P - (∫ ω, √|H ω| ^ 3 ∂P) ^ 2 :=
    (variance_eq_integral hFm.aemeasurable).symm.trans (variance_eq_sub hF)
  have e (ω : ∀ i, Ω i) : |H ω| ^ 3 = (√|H ω| ^ 3) ^ 2 := by
    rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt (abs_nonneg _)]
  rw [integral_congr_ae (.of_forall e)]
  linarith

open scoped Matrix in
/-- **The third absolute moment of a linear form** of independent variables with mean `0`, second
moment at most `1` and third absolute moment at most `m`. It is at most `(9 + 2 m) |x| ^ 3`. -/
theorem integral_abs_dotProduct_pow_three_le {ι : Type*} [Fintype ι] {κ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (κ i)] {x : ι → ℝ} {d m : ℝ} (hx : x ⬝ᵥ x ≤ d) (hm : 0 ≤ m)
    (hκ : ∀ i, MemLp (fun z => z) 3 (κ i)) (hκ1 : ∀ i, ∫ z, z ∂κ i = 0)
    (hκ2 : ∀ i, ∫ z, z ^ 2 ∂κ i ≤ 1) (hκ3 : ∀ i, ∫ z, |z| ^ 3 ∂κ i ≤ m) :
    ∫ z, |x ⬝ᵥ z| ^ 3 ∂Measure.pi κ ≤ (9 + 2 * m) * √d ^ 3 := by
  classical
  have hx0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hxi (i : ι) : |x i| ≤ √d := Real.abs_le_sqrt ((sq (x i)).trans_le ((Finset.single_le_sum
    (f := fun j => x j * x j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)).trans hx))
  have hL (i : ι) : MemLp (fun z : ι → ℝ => x i * z i) 3 (Measure.pi κ) :=
    ((hκ i).comp_measurePreserving (measurePreserving_eval κ i)).const_mul (x i)
  have h0 : ∫ z, x ⬝ᵥ z ∂Measure.pi κ = 0 := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun i _ => (hL i).integrable (by norm_num)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := integral_comp_eval (μ := κ) (i := i) (f := fun z : ℝ => z) aestronglyMeasurable_id
    rw [integral_const_mul, h, hκ1, mul_zero]
  have key := integral_abs_sub_integral_pow_three_le κ (φ := fun z => x ⬝ᵥ z)
    (by simp only [dotProduct]; fun_prop)
    (memLp_finsetSum _ fun i _ => hL i) (fun _ => 0) (D := fun i t => |x i| * |t|)
    (fun i z => le_of_eq ?_) fun i => (hκ i).abs.const_mul |x i|
  · simp only [h0, sub_zero, mul_pow, sq_abs, integral_const_mul] at key
    have h2 : ∑ i, x i ^ 2 * ∫ z, z ^ 2 ∂κ i ≤ d :=
      (Finset.sum_le_sum fun i _ => (mul_le_of_le_one_right (sq_nonneg _) (hκ2 i)).trans_eq
        (sq _)).trans hx
    have h3 : ∑ i, |x i| ^ 3 * ∫ z, |z| ^ 3 ∂κ i ≤ √d ^ 3 * m := by
      calc _ ≤ ∑ i, √d * m * (x i * x i) := Finset.sum_le_sum fun i _ => by
            refine (mul_le_mul_of_nonneg_left (hκ3 i) (by positivity)).trans ?_
            have e : |x i| ^ 3 = |x i| * (x i * x i) := by rw [← abs_mul_abs_self (x i)]; ring
            rw [e]
            linarith [mul_le_mul_of_nonneg_left (hxi i) (mul_nonneg hm (mul_self_nonneg (x i)))]
        _ ≤ √d * m * d := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left hx (by positivity)
        _ = √d ^ 3 * m := by linear_combination -(√d * m) * Real.sq_sqrt (hx0.trans hx)
    have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h2) 3
    linarith
  · rw [← dotProduct_sub, dotProduct, Finset.sum_eq_single i (fun j _ hj => by simp [hj])
      (by simp), ← abs_mul]
    simp

end MeasureTheory
