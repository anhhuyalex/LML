/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# Additional API for `AbsolutelyContinuousOnInterval`

* `absolutelyContinuousOnInterval_const`, `absolutelyContinuousOnInterval_sum`: constants (in any
  pseudometric space) and finite sums (in any seminormed group) are absolutely continuous.
* `absolutelyContinuousOnInterval_apply`: coordinates of an absolutely continuous curve in
  `EuclideanSpace ℝ n` are absolutely continuous.
* `bound_of_deriv_bound`: comparison of two absolutely continuous functions from their a.e.
  derivatives.
* `absolutelyContinuousOnInterval_inner`: the inner product of two absolutely continuous curves in
  a real inner product space is absolutely continuous.
* `intervalIntegrable_max_zero_neg_deriv_of_ac`, `intervalIntegrable_max_zero_deriv_of_ac`: the
  negative and the positive part of the derivative of an absolutely continuous function are
  interval integrable.

These were used for the lasso path analysis (`Optimization/Lasso`), but nothing here depends on the
lasso model.
-/

@[expose] public section

open MeasureTheory

/--
An integration step using the Mean Value Theorem.
If `F` and `G` have `F' ≤ G'` and `F(0) = G(0) = 0`, then `F(s) ≤ G(s)`.
-/
lemma bound_of_deriv_bound {F G : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (h_deriv : ∀ᵐ τ ∂volume, τ ∈ Set.Icc 0 s → deriv F τ ≤ deriv G τ)
    (hF0 : F 0 = 0) (hG0 : G 0 = 0)
    (hF_ac : AbsolutelyContinuousOnInterval F 0 s)
    (hG_ac : AbsolutelyContinuousOnInterval G 0 s) :
    F s ≤ G s := by
  have hF_int : ∫ τ in 0..s, deriv F τ = F s - F 0 :=
    AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hF_ac
  have hG_int : ∫ τ in 0..s, deriv G τ = G s - G 0 :=
    AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hG_ac
  have h_mono : ∫ τ in 0..s, deriv F τ ≤ ∫ τ in 0..s, deriv G τ := by
    rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs]
    apply setIntegral_mono_ae_restrict
    · have hF_int_on := AbsolutelyContinuousOnInterval.intervalIntegrable_deriv hF_ac
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs] at hF_int_on
      exact hF_int_on
    · have hG_int_on := AbsolutelyContinuousOnInterval.intervalIntegrable_deriv hG_ac
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs] at hG_int_on
      exact hG_int_on
    · exact ae_restrict_of_ae_restrict_of_subset
        Set.Ioc_subset_Icc_self ((ae_restrict_iff' measurableSet_Icc).2 h_deriv)
  rw [hF_int, hG_int, hF0, hG0] at h_mono
  linarith

/--
Constant functions, with values in any pseudometric space, are absolutely continuous (Lipschitz
with constant `0`).
-/
lemma absolutelyContinuousOnInterval_const {X : Type*} [PseudoMetricSpace X] (c : X) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ : ℝ => c) a b := by
  have hK : LipschitzOnWith 0 (fun _ : ℝ => c) (Set.uIcc a b) := fun x _ y _ => by simp
  exact hK.absolutelyContinuousOnInterval

/--
A finite sum of absolutely continuous functions is absolutely continuous.
Not provided by `Mathlib.MeasureTheory.Function.AbsolutelyContinuous`, which only closes
`AbsolutelyContinuousOnInterval` under binary `add`/`sub`/`neg`/`smul`/`mul`; this extends
that closure to `Finset.sum` via `Finset.sum_induction`, reusing the `add` case and the
zero case (`absolutelyContinuousOnInterval_const`).
-/
lemma absolutelyContinuousOnInterval_sum {κ F : Type*} [SeminormedAddCommGroup F] (t : Finset κ)
    (f : κ → ℝ → F) (a b : ℝ)
    (h : ∀ i ∈ t, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun x => ∑ i ∈ t, f i x) a b := by
  rw [show (fun x => ∑ i ∈ t, f i x) = ∑ i ∈ t, f i from (Finset.sum_fn t f).symm]
  exact Finset.sum_induction f (fun g => AbsolutelyContinuousOnInterval g a b)
    (fun _ _ h1 h2 => h1.add h2) (absolutelyContinuousOnInterval_const (0 : F) a b) h


/--
If `f : ℝ → ℝ` is absolutely continuous on `[a,b]`, then `max 0 (-deriv f)` is interval
integrable on `[a,b]`. General scalar-valued reusable version of the algebraic identity
`max 0 (-x) = (|x| - x)/2` combined with `AbsolutelyContinuousOnInterval.intervalIntegrable_deriv`;
used for the deviation-from-monotonicity integrals of the lasso path.
-/
lemma intervalIntegrable_max_zero_neg_deriv_of_ac
    {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    IntervalIntegrable (fun u => max 0 (-deriv f u)) volume a b := by
  have h_int_deriv : IntervalIntegrable (deriv f) volume a b :=
    AbsolutelyContinuousOnInterval.intervalIntegrable_deriv hf
  have h_eq : (fun u => max 0 (-deriv f u)) = fun u => (|deriv f u| - deriv f u) / 2 := by
    funext u
    rcases le_total 0 (deriv f u) with hu | hu
    · rw [abs_of_nonneg hu, max_eq_left (neg_nonpos.mpr hu)]; ring
    · rw [abs_of_nonpos hu, max_eq_right (neg_nonneg.mpr hu)]; ring
  rw [h_eq]
  exact (h_int_deriv.abs.sub h_int_deriv).div_const 2

/-- If `f : ℝ → ℝ` is absolutely continuous on `[a,b]`, then `max 0 (deriv f)` is interval
integrable on `[a,b]`. -/
lemma intervalIntegrable_max_zero_deriv_of_ac
    {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    IntervalIntegrable (fun u => max 0 (deriv f u)) volume a b := by
  simpa [deriv.fun_neg] using intervalIntegrable_max_zero_neg_deriv_of_ac hf.neg

/-- The inner product of two absolutely continuous curves in a real inner product space is
absolutely continuous, by polarization. -/
lemma absolutelyContinuousOnInterval_inner {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F G : ℝ → E} {a b : ℝ} (hF : AbsolutelyContinuousOnInterval F a b)
    (hG : AbsolutelyContinuousOnInterval G a b) :
    AbsolutelyContinuousOnInterval (fun t => inner ℝ (F t) (G t)) a b := by
  have hadd := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval (hF.add hG)
  have hsub := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval (hF.sub hG)
  have h := ((hadd.mul hadd).sub (hsub.mul hsub)).const_mul (1 / 4 : ℝ)
  convert h using 2 with t
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Function.comp_apply]
  linarith [norm_add_sq_real (F t) (G t), norm_sub_sq_real (F t) (G t)]

/--
A coordinate projection of an absolutely continuous `EuclideanSpace`-valued curve is
absolutely continuous, since coordinate projection is `1`-Lipschitz
(`LipschitzWith.comp_absolutelyContinuousOnInterval`).
-/
lemma absolutelyContinuousOnInterval_apply
    {n : Type*} [Fintype n] {F : ℝ → EuclideanSpace ℝ n} {a b : ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b) (j : n) :
    AbsolutelyContinuousOnInterval (fun u => F u j) a b := by
  have h_lip : LipschitzWith 1 (fun x : EuclideanSpace ℝ n => x j) :=
    LipschitzWith.of_dist_le_mul (fun x y => by
      simpa [dist_eq_norm] using PiLp.norm_apply_le (x - y) j)
  exact h_lip.comp_absolutelyContinuousOnInterval hF
