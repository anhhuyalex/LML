/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import TauCeti.Probability.MarkovChain.HeatSemigroup
public import TauCeti.Probability.MarkovChain.Product.Coordinate.Kernel
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpNormInterpolation
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
import LeanMachineLearning.ForMathlib.Probability.MarkovChain.Hypercontractivity
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Probability.MarkovChain.Product.LogSobolev
import TauCeti.Probability.MarkovChain.Product.SpectralGap

/-!
# Talagrand's `L¹`–`L²` inequality on finite spaces

Let `H_t` be the semigroup of a reversible chain on a finite space, with stationary law `π` and
Dirichlet form `E`, and let `c Ent (g²) ≤ E g` for all `g`. If `E (H_t f) ≤ ∑ᵢ ‖H_t gᵢ‖₂²` for all
`t > 0`, then `Var f ≤ (4 / c) ∑ᵢ ‖gᵢ‖₂² / (1 + log (‖gᵢ‖₂ / ‖gᵢ‖₁))`. The variance decays along the
semigroup, so it is at most `4 ∫₀ᵀ E (H_t f) dt` for the time `T = log 2 / (4 c)`, and
hypercontractivity bounds the integrand.

For a product `π = ⨂ᵢ πᵢ` of probability measures on finite spaces, write
`δᵢ f x = f x - ∫ f (update x i y) dπᵢ y`. If every factor satisfies
`α Ent (g²) ≤ Var g`, then
`Var f ≤ (2 / α) ∑ᵢ ‖δᵢ f‖₂² / (1 + log (‖δᵢ f‖₂ / ‖δᵢ f‖₁))`.
This improves on the Efron–Stein (Poincaré) inequality `Var f ≤ ∑ᵢ ‖δᵢ f‖₂²` when `δᵢ f` is
much smaller in `L¹` than in `L²`.

The proof for products uses the semigroup that redraws each coordinate at rate one: the variance is
the time integral of `2 ∑ᵢ ‖H_t δᵢ f‖₂²`; the spectral gap gains a factor `exp (-t)` on the second
half of the time interval, and hypercontractivity controls the first half. The constant is half of
the one that the general theorem gives.

## Main results

* `ProbabilityTheory.Kernel.IsReversible.variance_le_sum_lpNorm_sq_div_log`: the inequality for a
  reversible chain, and `variance_le_sum_lpNorm_sq_div_log_of_abs_le`, its form for operators `Γᵢ`
  with `|Γᵢ (H_t f)| ≤ A H_t |Γᵢ f|`.
* `ProbabilityTheory.variance_pi_le_sum_lpNorm_sq_div_log`: the `L¹`–`L²` inequality for a
  finite product.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Theorem 8.17 and
  Corollary 8.19.
* M. Talagrand, *On Russo's approximate zero-one law*, Annals of Probability 22 (1994),
  1576–1587.
* D. Cordero-Erausquin and M. Ledoux, *Hypercontractive measures, Talagrand's inequality, and
  influences*, 2012.
-/

public section

open Finset Function Matrix MeasureTheory Set
open Real (exp log)
open scoped ENNReal NNReal

namespace ProbabilityTheory

section ReversibleChain

variable {S ι : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Fintype ι] {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π] {c : ℝ}

/-- **The `L¹`–`L²` inequality for a reversible chain** (van Handel, Theorem 8.17). Let `H_t` be
the semigroup, and let `c Ent (g²) ≤ E g` for all `g`, with `c > 0`. If
`E (H_t f) ≤ ∑ᵢ ‖H_t gᵢ‖₂²` for all `t > 0`, then
`Var f ≤ (4 / c) ∑ᵢ ‖gᵢ‖₂² / (1 + log (‖gᵢ‖₂ / ‖gᵢ‖₁))`. -/
theorem Kernel.IsReversible.variance_le_sum_lpNorm_sq_div_log (hrev : κ.IsReversible π)
    (hc0 : 0 < c) (hc : ∀ g : S → ℝ, c * π.entropy (fun x => g x ^ 2) ≤ κ.dirichletForm π g)
    {f : S → ℝ} {g : ι → S → ℝ} (h : ∀ t, 0 < t → κ.dirichletForm π (κ.heatSemigroup t *ᵥ f) ≤
      ∑ i, lpNorm (κ.heatSemigroup t *ᵥ g i) 2 π ^ 2) :
    Var[f; π] ≤ 4 / c * ∑ i,
      lpNorm (g i) 2 π ^ 2 / (1 + log (lpNorm (g i) 2 π / lpNorm (g i) 1 π)) := by
  have hπ := hrev.invariant
  have hb : 0 < 4 * c := by positivity
  -- at the time `T` the variance has halved
  set T : ℝ := log 2 / (4 * c) with hT
  have hT0 : 0 ≤ T := div_nonneg (Real.log_nonneg one_le_two) hb.le
  have hbT : 4 * c * T = log 2 := mul_div_cancel₀ _ hb.ne'
  have hhalf : Var[κ.heatSemigroup T *ᵥ f; π] ≤ 2⁻¹ * Var[f; π] := by
    refine (hπ.variance_heatSemigroup_mulVec_le_of_forall_mul_variance_le
      (κ.two_mul_mul_variance_le_dirichletForm_of_entropy_sq_le π fun g _ => hc g) f
      hT0).trans_eq ?_
    rw [show 2 * (2 * c) * T = log 2 by rw [← hbT]; ring, Real.exp_neg, Real.exp_log two_pos]
  have hE : Continuous fun t => -2 * κ.dirichletForm π (κ.heatSemigroup t *ᵥ f) :=
    continuous_const.mul ((κ.continuous_dirichletForm π).comp (continuous_iff_continuousAt.2
      fun t => (κ.hasDerivAt_heatSemigroup_mulVec f t).continuousAt))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hπ.hasDerivAt_variance_heatSemigroup_mulVec f t) (hE.intervalIntegrable 0 T)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hT0,
    κ.heatSemigroup_zero, one_mulVec] at hint
  have hGi (i : ι) : IntegrableOn (fun t => lpNorm (κ.heatSemigroup t *ᵥ g i) 2 π ^ 2)
      (Ioc 0 T) := (continuous_sq_lpNorm_two_heatSemigroup_mulVec (g i)).integrableOn_Ioc
  have hle : ∫ t in Ioc 0 T, κ.dirichletForm π (κ.heatSemigroup t *ᵥ f) ≤
      ∑ i, ∫ t in Ioc 0 T, lpNorm (κ.heatSemigroup t *ᵥ g i) 2 π ^ 2 := by
    rw [← integral_finsetSum _ fun i _ => hGi i]
    refine setIntegral_mono_on ?_ (integrable_finsetSum _ fun i _ => hGi i) measurableSet_Ioc
      fun t ht => h t ht.1
    simpa using (hE.const_mul (-2)⁻¹).integrableOn_Ioc (a := 0) (b := T)
  have hterm (i : ι) := integral_Ioc_le_lpNorm_two_sq_div_log (MemLp.of_discrete (f := g i)) hb
    (hGi i) (fun t _ => sq_nonneg _) fun t ht => by
      have hG := hrev.lpNorm_heatSemigroup_mulVec_le hc
        (le_add_of_nonneg_right (Real.exp_pos (-(4 * c * t))).le) ht.1.le (g i)
      rw [show 1 + (1 + exp (-(4 * c * t)) - 1) * exp (4 * c * t) = 2 by
        simp [← Real.exp_add, one_add_one_eq_two], ENNReal.ofReal_ofNat] at hG
      exact pow_le_pow_left₀ lpNorm_nonneg hG 2
  have hsum := hle.trans (sum_le_sum fun i _ => hterm i)
  rw [← mul_sum, hbT, Real.exp_log two_pos] at hsum
  rw [show 4 / c = 4 * (2 * 2 / (4 * c)) by field_simp; norm_num, mul_assoc]
  linarith

/-- **The abstract `L¹`–`L²` inequality** (van Handel, Theorem 8.17): let
`E g ≤ ∑ᵢ ∫ Γᵢ(g)² dπ` for all `g`, let `|Γᵢ (H_t f)| ≤ A H_t |Γᵢ f|` for all `t > 0`, and let
`c Ent (g²) ≤ E g` for all `g`, with `c > 0`. Then
`Var f ≤ (4 A² / c) ∑ᵢ ‖Γᵢ f‖₂² / (1 + log (‖Γᵢ f‖₂ / ‖Γᵢ f‖₁))`. The operators `Γᵢ` are arbitrary
functions. -/
theorem Kernel.IsReversible.variance_le_sum_lpNorm_sq_div_log_of_abs_le (hrev : κ.IsReversible π)
    (hc0 : 0 < c) (hc : ∀ g : S → ℝ, c * π.entropy (fun x => g x ^ 2) ≤ κ.dirichletForm π g)
    {Γ : ι → (S → ℝ) → S → ℝ} (hΓ : ∀ g, κ.dirichletForm π g ≤ ∑ i, ∫ x, Γ i g x ^ 2 ∂π)
    {A : ℝ} {f : S → ℝ} (h : ∀ t, 0 < t → ∀ i x,
      |Γ i (κ.heatSemigroup t *ᵥ f) x| ≤ A * (κ.heatSemigroup t *ᵥ fun y => |Γ i f y|) x) :
    Var[f; π] ≤ 4 * A ^ 2 / c * ∑ i,
      lpNorm (Γ i f) 2 π ^ 2 / (1 + log (lpNorm (Γ i f) 2 π / lpNorm (Γ i f) 1 π)) := by
  have hn (i : ι) (p : ℝ≥0∞) : lpNorm (A • fun y => |Γ i f y|) p π = |A| * lpNorm (Γ i f) p π := by
    rw [lpNorm_const_smul, lpNorm_fun_abs .of_discrete]
    simp
  refine (hrev.variance_le_sum_lpNorm_sq_div_log hc0 hc (f := f)
    (g := fun i => A • fun y => |Γ i f y|) fun t ht => (hΓ _).trans ?_).trans_eq ?_
  · refine sum_le_sum fun i _ => ?_
    rw [sq_lpNorm_two_eq_integral_norm_sq .of_discrete]
    refine integral_mono .of_finite .of_finite fun x => ?_
    rw [mulVec_smul]
    exact sq_le_sq.2 ((h t ht i x).trans ((le_abs_self _).trans (by simp)))
  · rcases eq_or_ne A 0 with rfl | hA
    · simp
    simp only [hn, mul_div_mul_left _ _ (abs_ne_zero.2 hA), mul_pow, sq_abs, mul_div_assoc,
      ← mul_sum]
    ring

end ReversibleChain

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*} [∀ i, MeasurableSpace (T i)]
  [∀ i, MeasurableSingletonClass (T i)] [∀ i, Fintype (T i)]
  (π : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (π i)]

/-- The average of `g` over the coordinate `i`. -/
private noncomputable def coordAverage (i : ι) : ((∀ i, T i) → ℝ) →ₗ[ℝ] ((∀ i, T i) → ℝ) where
  toFun g x := ∫ y, g (update x i y) ∂π i
  map_add' _ _ := funext fun _ => integral_add Integrable.of_finite Integrable.of_finite
  map_smul' c g := funext fun x => integral_const_mul c fun y => g (update x i y)

omit [Fintype ι] in
private theorem coordAverage_apply (i : ι) (g : (∀ i, T i) → ℝ) (x : ∀ i, T i) :
    coordAverage π i g x = ∫ y, g (update x i y) ∂π i := rfl

omit [Fintype ι] in
/-- Averages over two coordinates commute. -/
private theorem coordAverage_comm (i j : ι) (g : (∀ i, T i) → ℝ) :
    coordAverage π i (coordAverage π j g) = coordAverage π j (coordAverage π i g) := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  funext x
  simp only [coordAverage_apply]
  rw [integral_integral_swap Integrable.of_finite]
  simp only [update_comm hij]

/-- The average over a coordinate has the same integral as the function. -/
private theorem integral_coordAverage (i : ι) (g : (∀ i, T i) → ℝ) :
    ∫ x, coordAverage π i g x ∂Measure.pi π = ∫ x, g x ∂Measure.pi π :=
  (integral_pi_eq_integral_update π i Integrable.of_finite).symm

/-- The squared `L²` distance from `g` to its average over the coordinate `i` is the mean of the
variance of `g` in that coordinate. -/
private theorem integral_sub_coordAverage_sq (i : ι) (g : (∀ i, T i) → ℝ) :
    ∫ x, (g x - coordAverage π i g x) ^ 2 ∂Measure.pi π =
      ∫ x, Var[fun y => g (update x i y); π i] ∂Measure.pi π := by
  rw [integral_pi_eq_integral_update π i Integrable.of_finite]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [coordAverage_apply, update_idem]
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable]

omit [∀ i, Fintype (T i)] in
/-- The chain that redraws a coordinate from its law is reversible for the product measure. -/
theorem Kernel.isReversible_coordinateKernel_const [∀ i, Countable (T i)] (w : ι → ℝ≥0) :
    (Kernel.coordinateKernel w fun i => Kernel.const (T i) (π i)).IsReversible
      (Measure.pi π) := by
  classical
  refine Kernel.isReversible_iff_singleton.2 fun x y => ?_
  simp only [Kernel.coordinateKernel_apply, Kernel.const_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, mul_left_comm (Measure.pi π {y})]
  congr 1
  have hpre (a b : ∀ i, T i) : (π i).map (update a i) {b} =
      if ∀ j ≠ i, a j = b j then π i {b i} else 0 := by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton b)]
    split_ifs with h
    · congr 1
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, update_eq_iff]
      exact and_iff_left h
    · refine measure_mono_null (t := ∅) (fun z hz => h ?_) measure_empty
      exact (update_eq_iff.1 hz).2
  rw [hpre, hpre]
  by_cases h : ∀ j ≠ i, x j = y j
  · rw [ite_eq_left h, ite_eq_left fun j hj => (h j hj).symm, Measure.pi_singleton,
      Measure.pi_singleton]
    rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul univ (fun j => π j {y j}) (mem_univ i),
      prod_congr rfl fun j hj => by rw [h j (ne_of_mem_erase hj)]]
    ring
  · rw [ite_eq_right h, ite_eq_right fun h' => h fun j hj => (h' j hj).symm, mul_zero,
      mul_zero]

omit [∀ i, Fintype (T i)] in
/-- The mean of `g` after one step of the redraw chain: the coordinate `i` is redrawn at the
rate `w i`. -/
theorem Kernel.integral_coordinateKernel_const [∀ i, Finite (T i)] (w : ι → ℝ≥0)
    (g : (∀ i, T i) → ℝ) (x : ∀ i, T i) :
    ∫ y, g y ∂Kernel.coordinateKernel w (fun i => Kernel.const (T i) (π i)) x =
      ∑ i, w i * ∫ y, g (update x i y) ∂π i := by
  rw [Kernel.coordinateKernel_apply, integral_finsetSum_measure
    fun i _ => Integrable.of_finite.smul_measure ENNReal.coe_ne_top]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, Kernel.const_apply,
    integral_map Measurable.of_discrete.aemeasurable
      MeasureTheory.AEStronglyMeasurable.of_discrete]
  rfl

/-- The transition matrix of the redraw chain averages over a random coordinate. -/
private theorem transitionMatrix_coordinateKernel_const_mulVec (w : ι → ℝ≥0)
    (g : (∀ i, T i) → ℝ) :
    (Kernel.coordinateKernel w fun i => Kernel.const (T i) (π i)).transitionMatrix *ᵥ g =
      ∑ i, (w i : ℝ) • coordAverage π i g := by
  rw [Kernel.transitionMatrix_mulVec]
  funext x
  rw [Kernel.integral_coordinateKernel_const, Finset.sum_apply]
  rfl

/-- The redraw semigroup commutes with `g ↦ g - (average of g over the coordinate i)`. -/
private theorem heatSemigroup_mulVec_sub_coordAverage [DecidableEq (∀ i, T i)] (w : ι → ℝ≥0)
    (i : ι) (t : ℝ)
    (g : (∀ i, T i) → ℝ) :
    (Kernel.coordinateKernel w fun i => Kernel.const (T i) (π i)).heatSemigroup t *ᵥ
        (g - coordAverage π i g) =
      (Kernel.coordinateKernel w fun i => Kernel.const (T i) (π i)).heatSemigroup t *ᵥ g -
        coordAverage π i
          ((Kernel.coordinateKernel w fun i => Kernel.const (T i) (π i)).heatSemigroup t *ᵥ g)
    := by
  set κ := Kernel.coordinateKernel w fun i => Kernel.const (T i) (π i) with hκ
  set D := LinearMap.toMatrix' (LinearMap.id - coordAverage π i) with hD
  have hDv (h : (∀ i, T i) → ℝ) : D *ᵥ h = h - coordAverage π i h := by
    rw [hD, LinearMap.toMatrix'_mulVec]
    rfl
  have hPv (h : (∀ i, T i) → ℝ) :
      κ.transitionMatrix *ᵥ h = ∑ j, (w j : ℝ) • coordAverage π j h :=
    transitionMatrix_coordinateKernel_const_mulVec π w h
  have hcomm : κ.transitionMatrix * D = D * κ.transitionMatrix := by
    refine Matrix.ext_of_mulVec_single fun z => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, hDv]
    rw [hDv, hPv, hPv]
    simp only [map_sub, map_sum, map_smul, smul_sub, sum_sub_distrib]
    simp only [coordAverage_comm π i]
  have h : (κ.transitionMatrix - 1) * D = D * (κ.transitionMatrix - 1) := by
    rw [sub_mul, mul_sub, one_mul]
    rw [mul_one, hcomm]
  have he := exp_smul_mul_eq_mul_exp_smul_of_mul_eq_mul h t
  rw [← κ.heatSemigroup_def] at he
  rw [← hDv, ← hDv, mulVec_mulVec]
  rw [mulVec_mulVec, he]

/-- The Dirichlet form of the redraw chain sums the squared distances of `g` to its
averages over the coordinates. -/
private theorem dirichletForm_coordinateKernel_const (w : ι → ℝ≥0) (g : (∀ i, T i) → ℝ) :
    (Kernel.coordinateKernel w fun i => Kernel.const (T i) (π i)).dirichletForm
        (Measure.pi π) g =
      ∑ i, w i * lpNorm (g - coordAverage π i g) 2 (Measure.pi π) ^ 2 := by
  rw [Kernel.dirichletForm_coordinateKernel]
  refine sum_congr rfl fun i _ => ?_
  rw [sq_lpNorm_two_eq_integral_norm_sq MeasureTheory.AEStronglyMeasurable.of_discrete]
  simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs, Kernel.dirichletForm_const_kernel]
  rw [integral_sub_coordAverage_sq, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]

/-- The Poincaré (Efron–Stein) inequality of the redraw chain with equal rates. -/
private theorem mul_variance_le_dirichletForm_redraw {w : ι → ℝ≥0} {r : ℝ}
    (hw : ∀ i, (w i : ℝ) = r) (g : (∀ i, T i) → ℝ) :
    r * Var[g; Measure.pi π] ≤
      (Kernel.coordinateKernel w fun i => Kernel.const (T i) (π i)).dirichletForm
        (Measure.pi π) g := by
  refine Kernel.mul_variance_le_dirichletForm_coordinateKernel w _ π (fun i u => ?_) g
  rw [Kernel.dirichletForm_const_kernel, hw i]

/-- The variance as a time integral along the redraw semigroup with total rate one. -/
private theorem variance_pi_eq_sum_integral [Nonempty ι] [DecidableEq (∀ i, T i)]
    {w : ι → ℝ≥0} (hw : ∀ i, (w i : ℝ) = (Fintype.card ι : ℝ)⁻¹)
    [IsMarkovKernel (Kernel.coordinateKernel w fun i => Kernel.const (T i) (π i))]
    (f : (∀ i, T i) → ℝ) :
    let F : ι → ℝ → ℝ := fun i t => lpNorm
      ((Kernel.coordinateKernel w fun i => Kernel.const (T i) (π i)).heatSemigroup
        (Fintype.card ι * t) *ᵥ (f - coordAverage π i f)) 2 (Measure.pi π) ^ 2
    (∀ i, IntegrableOn (F i) (Ioi 0)) ∧
      Var[f; Measure.pi π] = ∑ i, 2 * ∫ t in Ioi 0, F i t := by
  intro F
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set κ := Kernel.coordinateKernel w fun i => Kernel.const (T i) (π i) with hκ
  set P := Measure.pi π with hP
  have hinv : κ.Invariant P := (Kernel.isReversible_coordinateKernel_const π w).invariant
  have hgap := mul_variance_le_dirichletForm_redraw π hw
  have hint (i : ι) : IntegrableOn (F i) (Ioi 0) := by
    have hdom : IntegrableOn (fun t => exp (-t) * lpNorm (f - coordAverage π i f) 2 P ^ 2)
        (Ioi 0) := (integrableOn_exp_neg_Ioi 0).mul_const _
    have hcont : Continuous (F i) :=
      (κ.continuous_sq_lpNorm_two_heatSemigroup_mulVec _).comp (continuous_const.mul
        continuous_id)
    refine hdom.mono' hcont.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hmean : ∫ x, (f - coordAverage π i f) x ∂P = 0 := by
      simp only [Pi.sub_apply]
      rw [integral_sub Integrable.of_finite Integrable.of_finite, hP, integral_coordAverage,
        sub_self]
    refine (hinv.sq_lpNorm_two_heatSemigroup_mulVec_le hgap hmean
      (mul_nonneg hn0.le ht.le)).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [show 2 * n⁻¹ * (n * t) = 2 * t by field_simp]
    exact Real.exp_le_exp.2 (by linarith)
  refine ⟨hint, ?_⟩
  have hid := (hinv.integral_two_mul_dirichletForm_heatSemigroup_mulVec (inv_pos.2 hn0)
    hgap f).2
  have hsub := integral_comp_mul_left_Ioi
    (fun s => 2 * κ.dirichletForm P (κ.heatSemigroup s *ᵥ f)) 0 hn0
  rw [mul_zero, hid, smul_eq_mul] at hsub
  have hpt (t : ℝ) : 2 * κ.dirichletForm P (κ.heatSemigroup (n * t) *ᵥ f) =
      n⁻¹ * ∑ i, 2 * F i t := by
    rw [hκ, hP, dirichletForm_coordinateKernel_const, ← hP]
    rw [← hκ, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [F, hκ, hw i, heatSemigroup_mulVec_sub_coordAverage]
    ring
  simp only [hpt] at hsub
  rw [integral_const_mul, integral_finsetSum _ fun i _ => (hint i).const_mul 2] at hsub
  simp only [integral_const_mul] at hsub
  exact (mul_left_cancel₀ (inv_ne_zero hn0.ne') hsub).symm

/-- The `L¹`–`L²` inequality when `α ≤ 1 / 2` and there is at least one coordinate. -/
private theorem variance_pi_le_sum_of_le_half [Nonempty ι] {α : ℝ} (hα : 0 < α)
    (hα2 : α ≤ 1 / 2)
    (h : ∀ i (g : T i → ℝ), α * (π i).entropy (fun x => g x ^ 2) ≤ Var[g; π i])
    (f : (∀ i, T i) → ℝ) :
    Var[f; Measure.pi π] ≤ ∑ i,
      2 * (lpNorm (f - coordAverage π i f) 2 (Measure.pi π) ^ 2 /
        (α * (1 + log (lpNorm (f - coordAverage π i f) 2 (Measure.pi π) /
          lpNorm (f - coordAverage π i f) 1 (Measure.pi π))))) := by
  classical
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set w : ι → ℝ≥0 := fun _ => (Fintype.card ι : ℝ≥0)⁻¹ with hw
  have hwn (i : ι) : (w i : ℝ) = n⁻¹ := by simp [hw, hn]
  have hw1 : ∑ i, w i = 1 := by
    rw [hw, sum_const, card_univ]
    rw [nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  set κ := Kernel.coordinateKernel w fun i => Kernel.const (T i) (π i) with hκ
  have : IsMarkovKernel κ := Kernel.isMarkovKernel_coordinateKernel w _ hw1
  obtain ⟨-, hsum⟩ := variance_pi_eq_sum_integral π hwn f
  rw [hsum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ zero_le_two
  refine integral_Ioi_le_lpNorm_two_sq_div_log MemLp.of_discrete hα hα2
    (fun t _ => sq_nonneg _) fun t (ht : 0 < t) => ?_
  have hLS (g : (∀ i, T i) → ℝ) :
      α / n * (Measure.pi π).entropy (fun x => g x ^ 2) ≤
        κ.dirichletForm (Measure.pi π) g := by
    refine Kernel.mul_entropy_sq_le_dirichletForm_coordinateKernel w _ π (fun i u => ?_) g
    rw [Kernel.dirichletForm_const_kernel, hwn i, div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h i u) (inv_nonneg.2 hn0.le)
  have hmean : ∫ x, (f - coordAverage π i f) x ∂Measure.pi π = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_coordAverage, sub_self]
  have hmain :=
    (Kernel.isReversible_coordinateKernel_const π w).sq_lpNorm_two_heatSemigroup_mulVec_le
    (mul_variance_le_dirichletForm_redraw π hwn) hLS hmean (mul_nonneg hn0.le ht.le)
  rwa [show n⁻¹ * (n * t) = t by field_simp,
    show 2 * (α / n) * (n * t) = 2 * α * t by field_simp] at hmain

omit [∀ i, Fintype (T i)] in
/-- **Talagrand's `L¹`–`L²` inequality** (van Handel, Theorem 8.17 and Corollary 8.19): if every
factor satisfies `α Ent (g²) ≤ Var g` with `α > 0`, then
`Var f ≤ (2 / α) ∑ᵢ ‖δᵢ f‖₂² / (1 + log (‖δᵢ f‖₂ / ‖δᵢ f‖₁))`, where
`δᵢ f x = f x - ∫ f (update x i y) dπᵢ y`. -/
theorem variance_pi_le_sum_lpNorm_sq_div_log [∀ i, Finite (T i)] {α : ℝ} (hα : 0 < α)
    (h : ∀ i (g : T i → ℝ), α * (π i).entropy (fun x => g x ^ 2) ≤ Var[g; π i])
    (f : (∀ i, T i) → ℝ) :
    Var[f; Measure.pi π] ≤ 2 / α * ∑ i,
      lpNorm (fun x => f x - ∫ y, f (update x i y) ∂π i) 2 (Measure.pi π) ^ 2 /
        (1 + log (lpNorm (fun x => f x - ∫ y, f (update x i y) ∂π i) 2 (Measure.pi π) /
          lpNorm (fun x => f x - ∫ y, f (update x i y) ∂π i) 1 (Measure.pi π))) := by
  have := fun i => Fintype.ofFinite (T i)
  change Var[f; Measure.pi π] ≤ 2 / α * ∑ i,
    lpNorm (f - coordAverage π i f) 2 (Measure.pi π) ^ 2 /
      (1 + log (lpNorm (f - coordAverage π i f) 2 (Measure.pi π) /
        lpNorm (f - coordAverage π i f) 1 (Measure.pi π)))
  have hterm (i : ι) : 0 ≤ lpNorm (f - coordAverage π i f) 2 (Measure.pi π) ^ 2 /
      (1 + log (lpNorm (f - coordAverage π i f) 2 (Measure.pi π) /
        lpNorm (f - coordAverage π i f) 1 (Measure.pi π))) := by
    exact div_nonneg (sq_nonneg _)
      (add_nonneg zero_le_one (log_lpNorm_two_div_lpNorm_one_nonneg MemLp.of_discrete))
  have hsum0 := sum_nonneg fun i (_ : i ∈ Finset.univ) => hterm i
  have hRHS := mul_nonneg (div_nonneg zero_le_two hα.le) hsum0
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hf : f = fun _ => f isEmptyElim := funext fun x => congrArg f (Subsingleton.elim _ _)
    refine le_of_eq_of_le ?_ hRHS
    rw [hf, variance_eq_sub (memLp_const _)]
    simp
  rcases le_or_gt α (1 / 2) with hα2 | hα2
  · refine (variance_pi_le_sum_of_le_half π hα hα2 h f).trans_eq ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    field_simp
  -- If `α > 1 / 2`, every factor is concentrated at a point.
  have hzero (i : ι) (g : T i → ℝ) : Var[g; π i] = 0 := by
    have h2 := (Kernel.const (T i) (π i)).two_mul_mul_variance_le_dirichletForm_of_entropy_sq_le
      (π i) (c := α) (fun u _ => by rw [Kernel.dirichletForm_const_kernel]; exact h i u) g
    rw [Kernel.dirichletForm_const_kernel] at h2
    refine le_antisymm ?_ (variance_nonneg _ _)
    nlinarith [variance_nonneg g (π i)]
  refine le_trans ?_ hRHS
  have h2 := Kernel.mul_variance_le_dirichletForm_coordinateKernel (c := 1) 0
    (fun i => Kernel.const (T i) (π i)) π (fun i u => by simp [hzero]) f
  rwa [Kernel.dirichletForm_coordinateKernel, one_mul, sum_eq_zero fun i _ => ?_] at h2
  simp

end ProbabilityTheory
