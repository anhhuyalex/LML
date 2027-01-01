/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Additional API for `AbsolutelyContinuousOnInterval`

* `absolutelyContinuousOnInterval_const`, `absolutelyContinuousOnInterval_sum`: constants (in any
  pseudometric space) and finite sums (in any seminormed group) are absolutely continuous.
* `absolutelyContinuousOnInterval_apply`: coordinates of an absolutely continuous curve in
  `EuclideanSpace ℝ n` are absolutely continuous.
* `LocallyLipschitz.comp_absolutelyContinuousOnInterval`: locally Lipschitz maps take absolutely
  continuous curves to absolutely continuous curves.
* `AbsolutelyContinuousOnInterval.monotoneOn_of_ae_nonneg`: an absolutely continuous function with a
  nonnegative derivative almost everywhere is nondecreasing. The Cantor function shows that
  continuity is not enough.
* `AbsolutelyContinuousOnInterval.monotoneOn_div_rpow_of_ae`: if `c * (g' / g) ≤ f' / f` almost
  everywhere, then `f / g ^ c` is nondecreasing.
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

/-- A locally Lipschitz map takes absolutely continuous curves to absolutely continuous curves. -/
theorem LocallyLipschitz.comp_absolutelyContinuousOnInterval {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : LocallyLipschitz f) {w : ℝ → X} {a b : ℝ}
    (hw : AbsolutelyContinuousOnInterval w a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ f (w t)) a b := by
  have hwc : ContinuousOn w (Set.uIcc a b) := hw.continuousOn'
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hwc) hf.locallyLipschitzOn
  exact hK.comp_absolutelyContinuousOnInterval (Set.mapsTo_image w _) hw

namespace AbsolutelyContinuousOnInterval

variable {f g : ℝ → ℝ} {a b c : ℝ}

/-- **Monotonicity from the derivative.** If `f` is absolutely continuous on the interval and has a
nonnegative derivative at almost every point of it, then `f` is nondecreasing there. -/
theorem monotoneOn_of_ae_nonneg (hf : AbsolutelyContinuousOnInterval f a b)
    (h : ∀ᵐ t, t ∈ Set.uIcc a b → 0 ≤ deriv f t) : MonotoneOn f (Set.uIcc a b) := by
  intro s hs t ht hst
  have hsub : Set.uIcc s t ⊆ Set.uIcc a b := Set.uIcc_subset_uIcc hs ht
  rw [← sub_nonneg, ← (hf.mono hsub).integral_deriv_eq_sub]
  refine intervalIntegral.integral_nonneg_of_ae_restrict hst ?_
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_Icc] with r hr hmem
  exact hr (hsub (Set.Icc_subset_uIcc hmem))

/-- **Comparison of logarithmic derivatives.** Let `f` and `g` be absolutely continuous and positive
on the interval. Suppose that at almost every point of it both are differentiable, with
`c * (g' / g) ≤ f' / f`. Then `f / g ^ c` is nondecreasing there. -/
theorem monotoneOn_div_rpow_of_ae (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) (hf0 : ∀ t ∈ Set.uIcc a b, 0 < f t)
    (hg0 : ∀ t ∈ Set.uIcc a b, 0 < g t)
    (h : ∀ᵐ t, t ∈ Set.uIcc a b → DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ g t ∧
      c * (deriv g t / g t) ≤ deriv f t / f t) :
    MonotoneOn (fun t ↦ f t / g t ^ c) (Set.uIcc a b) := by
  have hlog : MonotoneOn (fun t ↦ Real.log (f t) - c * Real.log (g t)) (Set.uIcc a b) := by
    refine ((hf.log fun t ht ↦ (hf0 t ht).ne').sub
      ((hg.log fun t ht ↦ (hg0 t ht).ne').const_mul c)).monotoneOn_of_ae_nonneg ?_
    filter_upwards [h] with t ht hmem
    obtain ⟨hft, hgt, hle⟩ := ht hmem
    have hd := (hft.hasDerivAt.log (hf0 t hmem).ne').sub
      ((hgt.hasDerivAt.log (hg0 t hmem).ne').const_mul c)
    exact (sub_nonneg.2 hle).trans_eq hd.deriv.symm
  have hexp (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      f t / g t ^ c = Real.exp (Real.log (f t) - c * Real.log (g t)) := by
    rw [Real.exp_sub, Real.exp_log (hf0 t ht), Real.rpow_def_of_pos (hg0 t ht), mul_comm c]
  intro s hs t ht hst
  simp only [hexp s hs, hexp t ht]
  exact Real.exp_le_exp.2 (hlog hs ht hst)

end AbsolutelyContinuousOnInterval

/-- If `F` and `G` are absolutely continuous on `[0, s]` with `F' ≤ G'` almost everywhere and
`F 0 = G 0 = 0`, then `F s ≤ G s`. -/
lemma bound_of_deriv_bound {F G : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (h_deriv : ∀ᵐ τ ∂volume, τ ∈ Set.Icc 0 s → deriv F τ ≤ deriv G τ)
    (hF0 : F 0 = 0) (hG0 : G 0 = 0)
    (hF_ac : AbsolutelyContinuousOnInterval F 0 s)
    (hG_ac : AbsolutelyContinuousOnInterval G 0 s) :
    F s ≤ G s := by
  have h : MonotoneOn (G - F) (Set.uIcc 0 s) := by
    refine (hG_ac.sub hF_ac).monotoneOn_of_ae_nonneg ?_
    filter_upwards [h_deriv, hF_ac.ae_differentiableAt, hG_ac.ae_differentiableAt]
      with t ht hF hG hmem
    rw [deriv_sub (hG hmem) (hF hmem), sub_nonneg]
    exact ht (Set.uIcc_of_le hs ▸ hmem)
  simpa [hF0, hG0] using h Set.left_mem_uIcc Set.right_mem_uIcc hs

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
