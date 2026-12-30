/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Probability.Distributions.Gaussian.IsoperimetricProfile
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Analysis.Calculus.SmoothApproximation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.DerivativeTensorization
import LeanMachineLearning.ForMathlib.Probability.CubeIsoperimetry
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianPoincareRademacher
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.LipschitzCutoff
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Probability.Distributions.Gaussian.NullSets

/-!
# Bobkov's Gaussian isoperimetric inequality

Let `Φ` be the distribution function of the standard Gaussian law and let `I = φ ∘ Φ⁻¹` be the
Gaussian isoperimetric function. Bobkov's inequality states that
`I (E f(X)) ≤ E √(I (f(X)) ^ 2 + ‖∇ f(X)‖ ^ 2)` for a function `f` with values in `[0, 1]` and a
standard Gaussian vector `X`. Applied to approximations of the indicator of a set, it gives the
Gaussian isoperimetric theorem.

## The proof

The inequality on the discrete cube gives an inequality for independent random signs. For a function
of the normalized sum of `n` signs, a change of one sign moves the argument by `2 / √n`. We bound
the difference by the supremum of the derivative over a small interval, let `n` tend to infinity in
the central limit theorem, and then let the length of the interval tend to zero. No second
derivative is needed. The inequality tensorizes, so it holds on every Euclidean space for
continuously differentiable functions with a bounded gradient. Mollification extends it to
Lipschitz functions, and cutoff functions extend it to locally Lipschitz functions.

## Main results

* `ProbabilityTheory.gaussianIsoperimetricProfile_integral_pi_rademacherMeasure_le`: the inequality
  for random signs.
* `ProbabilityTheory.gaussianIsoperimetricProfile_integral_gaussianReal_le`: the inequality on the
  line.
* `ProbabilityTheory.gaussianIsoperimetricProfile_integral_stdGaussian_le`: the inequality for
  locally Lipschitz functions on a Euclidean space.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 10.13.
* S. G. Bobkov, *An isoperimetric inequality on the discrete cube, and an elementary proof of the
  isoperimetric inequality in Gauss space*, Ann. Probab. 25 (1997), 206–214.
-/

public section

open MeasureTheory Filter Set Function TauCeti.Probability
open scoped NNReal Topology

namespace ProbabilityTheory

/-- The integrand of Bobkov's inequality is bounded if the gradient is. -/
private lemma norm_sqrt_sq_gaussianIsoperimetricProfile_add_sq_le {u g K : ℝ} (hg : |g| ≤ K) :
    ‖√(gaussianIsoperimetricProfile u ^ 2 + g ^ 2)‖ ≤ √(gaussianPDFReal 0 1 0 ^ 2 + K ^ 2) := by
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), ← sq_abs g]
  gcongr
  · exact gaussianIsoperimetricProfile_nonneg _
  · exact gaussianIsoperimetricProfile_le _

/-- **Bobkov's inequality for random signs.** For a vector `X` of independent random signs and a
function `f` with values in `[0, 1]`, `I (E f(X)) ≤ E √(I (f(X)) ^ 2 + ‖∇ f(X)‖ ^ 2)`, where the
component `i` of `∇ f(x)` is half of the difference between `f x` and the value of `f` after a
change of the sign `x i`. -/
theorem gaussianIsoperimetricProfile_integral_pi_rademacherMeasure_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : (ι → ℝ) → ℝ} (hfm : Measurable f) (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    gaussianIsoperimetricProfile (∫ x, f x ∂Measure.pi fun _ : ι => rademacherMeasure) ≤
      ∫ x, √(gaussianIsoperimetricProfile (f x) ^ 2 +
        ∑ i, ((f x - f (update x i (-x i))) / 2) ^ 2)
          ∂Measure.pi fun _ : ι => rademacherMeasure := by
  let p : unitInterval := ⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩
  let s : Bool → ℝ := fun b => if b then 1 else -1
  have hs : MeasurePreserving s Ber(false, true, p) rademacherMeasure :=
    ⟨.of_discrete, by
      have h : Ber(false, true, p).map s = Ber(-1, 1, p) := by simp [s, map_bernoulliMeasure]
      rw [h, rademacherMeasure_eq, bernoulliMeasure_def]
      congr 2; ext; norm_num [p]⟩
  have hp := measurePreserving_pi (fun _ : ι => Ber(false, true, p))
    (fun _ : ι => rademacherMeasure) (f := fun _ => s) fun _ => hs
  have h := gaussianIsoperimetricProfile_integral_pi_bool_le_of_uniform
    (fun _ : ι => Ber(false, true, p)) (fun i => by norm_num [p])
    (f := fun x => f fun i => s (x i)) fun x => hf _
  have hu (x : ι → Bool) (i : ι) : (fun j => s (update x i (!(x i)) j)) =
      update (fun j => s (x j)) i (-s (x i)) := by
    ext j
    by_cases hj : j = i
    · subst hj; cases x j <;> simp [s]
    · simp [hj]
  have hm : Measurable fun x : ι → ℝ => √(gaussianIsoperimetricProfile (f x) ^ 2 +
      ∑ i, ((f x - f (update x i (-x i))) / 2) ^ 2) := by
    have := continuous_gaussianIsoperimetricProfile.measurable
    have hup (i : ι) : Measurable fun x : ι → ℝ => update x i (-x i) :=
      measurable_update'.comp (measurable_id.prodMk (measurable_pi_apply i).neg)
    fun_prop
  rw [← hp.map_eq, integral_map hp.aemeasurable hfm.aestronglyMeasurable,
    integral_map hp.aemeasurable hm.aestronglyMeasurable]
  simpa only [hu] using h

/-- The change of a function of a scaled sum after a change of one sign. -/
private lemma sq_sub_comp_update_div_two_le {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) {h δ g : ℝ} (hh : 0 < h) (hδ : 2 * h ≤ δ) {x : ι → ℝ} {i : ι}
    (hxi : |x i| = 1) (hG : ∀ t, |t - h * ∑ j, x j| ≤ δ → |deriv f t| ≤ g) :
    ((f (h * ∑ j, x j) - f (h * ∑ j, update x i (-x i) j)) / 2) ^ 2 ≤ h ^ 2 * g ^ 2 := by
  have hsum : h * ∑ j, update x i (-x i) j = h * ∑ j, x j - 2 * h * x i := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ i),
      Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) x]
    ring
  set u := h * ∑ j, x j
  have hd : |u - (u - 2 * h * x i)| = 2 * h := by
    simp [abs_mul, hxi, abs_of_pos hh]
  have hmv : |f u - f (u - 2 * h * x i)| ≤ g * (2 * h) := by
    refine (Real.norm_eq_abs _).symm.trans_le ?_
    refine LE.le.trans_eq (b := g * ‖u - (u - 2 * h * x i)‖) ?_ (by
      rw [Real.norm_eq_abs, hd])
    refine (convex_uIcc (u - 2 * h * x i) u).norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℝ) (fun t _ => hf t) (fun t ht => hG t ?_) left_mem_uIcc right_mem_uIcc
    rw [abs_sub_comm]
    exact ((abs_sub_right_of_mem_uIcc ht).trans_eq hd).trans hδ
  rw [hsum, ← mul_pow]
  refine sq_le_sq.2 (le_trans ?_ (le_abs_self _))
  rw [abs_div, abs_two]
  linarith

/-- The inequality for a normalized sum of `n` random signs, where the derivative is replaced by a
bound `G` on the derivative in a neighbourhood. -/
private lemma gaussianIsoperimetricProfile_integral_comp_sum_rademacherMeasure_le
    {f G : ℝ → ℝ} (hf : Differentiable ℝ f) (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hGm : Measurable G)
    {K δ : ℝ} (hGK : ∀ x, G x ≤ K) (hG : ∀ x t, |t - x| ≤ δ → |deriv f t| ≤ G x) {n : ℕ}
    (hn : n ≠ 0) (hδ : 2 * (√(n : ℝ))⁻¹ ≤ δ) :
    gaussianIsoperimetricProfile (∫ ω, f ((√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ω k)
      ∂Measure.infinitePi fun _ : ℕ => rademacherMeasure) ≤
    ∫ ω, √(gaussianIsoperimetricProfile (f ((√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ω k)) ^ 2 +
      G ((√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ω k) ^ 2)
      ∂Measure.infinitePi fun _ : ℕ => rademacherMeasure := by
  set h : ℝ := (√(n : ℝ))⁻¹
  have hh : 0 < h := by positivity
  have hnh : n * h ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt n.cast_nonneg, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn)]
  have hfm := hf.continuous.measurable
  have hIm := continuous_gaussianIsoperimetricProfile.measurable
  have hp := Measure.measurePreserving_prefixMap rademacherMeasure n
  have key := gaussianIsoperimetricProfile_integral_pi_rademacherMeasure_le (ι := Fin n)
    (f := fun x => f (h * ∑ i, x i)) (by fun_prop) fun x => h01 _
  have hle : ∫ x, √(gaussianIsoperimetricProfile (f (h * ∑ i, x i)) ^ 2 + ∑ i : Fin n,
      ((f (h * ∑ i, x i) - f (h * ∑ j, update x i (-x i) j)) / 2) ^ 2)
        ∂(Measure.pi fun _ : Fin n => rademacherMeasure) ≤
      ∫ x, √(gaussianIsoperimetricProfile (f (h * ∑ i, x i)) ^ 2 + G (h * ∑ i, x i) ^ 2)
        ∂(Measure.pi fun _ : Fin n => rademacherMeasure) := by
    have hG0 (x : ℝ) : 0 ≤ G x := (abs_nonneg _).trans (hG x x (by
      simpa using (by positivity : 0 ≤ 2 * h).trans hδ))
    refine integral_mono_of_nonneg (.of_forall fun _ => Real.sqrt_nonneg _)
      (.of_bound (Measurable.aestronglyMeasurable (by fun_prop))
        (√(gaussianPDFReal 0 1 0 ^ 2 + K ^ 2))
        (.of_forall fun x => norm_sqrt_sq_gaussianIsoperimetricProfile_add_sq_le
          ((abs_of_nonneg (hG0 _)).trans_le (hGK _)))) ?_
    · filter_upwards [ae_eq_one_or_eq_neg_one_pi_rademacherMeasure (ι := Fin n)] with x hx
      refine Real.sqrt_le_sqrt (add_le_add_right ?_ _)
      have hi (i : Fin n) := sq_sub_comp_update_div_two_le hf hh hδ (x := x) (i := i)
        (by rcases hx i with h | h <;> simp [h]) (hG (h * ∑ i, x i))
      refine (Finset.sum_le_sum fun i _ => hi i).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, hnh, one_mul]
  have h2 := key.trans hle
  rw [← hp.map_eq, integral_map hp.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
    integral_map hp.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))] at h2
  simpa only [Fin.sum_univ_eq_sum_range] using h2

/-- The Gaussian inequality with a bound `G` on the derivative in a neighbourhood. -/
private lemma gaussianIsoperimetricProfile_integral_gaussianReal_le_of_bound
    {f G : ℝ → ℝ} (hf : Differentiable ℝ f) (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hGc : Continuous G)
    {K δ : ℝ} (hδ : 0 < δ) (hGK : ∀ x, G x ≤ K) (hG : ∀ x t, |t - x| ≤ δ → |deriv f t| ≤ G x) :
    gaussianIsoperimetricProfile (∫ x, f x ∂gaussianReal 0 1) ≤
      ∫ x, √(gaussianIsoperimetricProfile (f x) ^ 2 + G x ^ 2) ∂gaussianReal 0 1 := by
  have hIc := continuous_gaussianIsoperimetricProfile
  have hfc := hf.continuous
  have hG0 (x : ℝ) : 0 ≤ G x := (abs_nonneg _).trans (hG x x (by simpa using hδ.le))
  have h1 := tendsto_integral_comp_inv_sqrt_mul_sum_rademacherMeasure hfc (C := 1) fun x =>
    abs_le.2 ⟨by linarith [(h01 x).1], (h01 x).2⟩
  have h2 := tendsto_integral_comp_inv_sqrt_mul_sum_rademacherMeasure
    (g := fun x => √(gaussianIsoperimetricProfile (f x) ^ 2 + G x ^ 2)) (by fun_prop)
    (C := √(gaussianPDFReal 0 1 0 ^ 2 + K ^ 2)) fun x =>
      norm_sqrt_sq_gaussianIsoperimetricProfile_add_sq_le ((abs_of_nonneg (hG0 x)).trans_le (hGK x))
  have h3 : Tendsto (fun n : ℕ => 2 * (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      |>.const_mul 2
  refine le_of_tendsto_of_tendsto ((hIc.tendsto _).comp h1) h2 ?_
  filter_upwards [h3.eventually_le_const hδ, eventually_ne_atTop 0] with n hn hn0
  exact gaussianIsoperimetricProfile_integral_comp_sum_rademacherMeasure_le hf h01 hGc.measurable
    hGK hG hn0 hn

/-- **Bobkov's inequality on the line** (Boucheron, Lugosi and Massart, Theorem 10.13 for `n = 1`):
if `f` is continuously differentiable with values in `[0, 1]` and with a bounded derivative, then
`I (E f(X)) ≤ E √(I (f(X)) ^ 2 + f'(X) ^ 2)` for a standard Gaussian variable `X`. -/
theorem gaussianIsoperimetricProfile_integral_gaussianReal_le {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) {K : ℝ} (hK : ∀ x, |deriv f x| ≤ K) :
    gaussianIsoperimetricProfile (∫ x, f x ∂gaussianReal 0 1) ≤
      ∫ x, √(gaussianIsoperimetricProfile (f x) ^ 2 + deriv f x ^ 2) ∂gaussianReal 0 1 := by
  have hf' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hIc := continuous_gaussianIsoperimetricProfile
  have hfc := hf.continuous
  let G (m : ℕ) (x : ℝ) : ℝ :=
    sSup ((fun u => |deriv f (x + u)|) '' Icc (-(m + 1 : ℝ)⁻¹) (m + 1 : ℝ)⁻¹)
  have hδ (m : ℕ) : 0 < (m + 1 : ℝ)⁻¹ := by positivity
  have hne (m : ℕ) (x : ℝ) :
      ((fun u => |deriv f (x + u)|) '' Icc (-(m + 1 : ℝ)⁻¹) (m + 1 : ℝ)⁻¹).Nonempty :=
    (nonempty_Icc.2 (by linarith [hδ m])).image _
  have hbdd (m : ℕ) (x : ℝ) :
      BddAbove ((fun u => |deriv f (x + u)|) '' Icc (-(m + 1 : ℝ)⁻¹) (m + 1 : ℝ)⁻¹) :=
    ⟨K, forall_mem_image.2 fun u _ => hK _⟩
  have hGc (m : ℕ) : Continuous (G m) :=
    isCompact_Icc.continuous_sSup (f := fun x u => |deriv f (x + u)|) (by fun_prop)
  have hGK (m : ℕ) (x : ℝ) : G m x ≤ K := csSup_le (hne m x) (forall_mem_image.2 fun u _ => hK _)
  have hG (m : ℕ) (x t : ℝ) (h : |t - x| ≤ (m + 1 : ℝ)⁻¹) : |deriv f t| ≤ G m x :=
    le_csSup (hbdd m x) ⟨t - x, abs_le.1 h, by simp⟩
  have hG0 (m : ℕ) (x : ℝ) : |deriv f x| ≤ G m x := hG m x x (by simpa using (hδ m).le)
  have hlim (x : ℝ) : Tendsto (fun m => G m x) atTop (𝓝 |deriv f x|) := by
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun m => ha.trans_le (hG0 m x), fun a ha => ?_⟩
    obtain ⟨b, hb, hba⟩ := exists_between ha
    obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1
      (hf'.abs.continuousAt.eventually_lt continuousAt_const hb)
    filter_upwards [(tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (1 : ℝ)
      tendsto_natCast_atTop_atTop)).eventually_lt_const hε] with m hm
    refine (csSup_le (hne m x) (forall_mem_image.2 fun u hu => (hεb ?_).le)).trans_lt hba
    rw [Real.dist_eq, add_sub_cancel_left]
    exact (abs_le.2 hu).trans_lt hm
  refine ge_of_tendsto' (f := fun m => ∫ x, √(gaussianIsoperimetricProfile (f x) ^ 2 + G m x ^ 2)
    ∂gaussianReal 0 1) (x := atTop) ?_ fun m =>
      gaussianIsoperimetricProfile_integral_gaussianReal_le_of_bound
        (hf.differentiable one_ne_zero) h01 (hGc m) (hδ m) (hGK m) (hG m)
  refine tendsto_integral_of_dominated_convergence (fun _ => √(gaussianPDFReal 0 1 0 ^ 2 + K ^ 2))
    (fun m => (Continuous.aestronglyMeasurable (by have := hGc m; fun_prop)))
    (integrable_const _) (fun m => .of_forall fun x => ?_) (.of_forall fun x => ?_)
  · exact norm_sqrt_sq_gaussianIsoperimetricProfile_add_sq_le
      ((abs_of_nonneg ((abs_nonneg _).trans (hG0 m x))).trans_le (hGK m x))
  · simpa only [sq_abs] using (((hlim x).pow 2).const_add _).sqrt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}

/-- Bobkov's inequality for a continuously differentiable function with a bounded derivative. -/
private lemma gaussianIsoperimetricProfile_integral_stdGaussian_le_of_contDiff
    (hf : ContDiff ℝ 1 f) (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) {K : ℝ} (hK : ∀ x, ‖fderiv ℝ f x‖ ≤ K) :
    gaussianIsoperimetricProfile (∫ x, f x ∂stdGaussian E) ≤
      ∫ x, √(gaussianIsoperimetricProfile (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂stdGaussian E := by
  let b := stdOrthonormalBasis ℝ E
  let T : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E :=
    ∑ i, (ContinuousLinearMap.proj i).smulRight (b i)
  have hT : ⇑T = fun x => ∑ i, x i • b i := by ext x; simp [T]
  have hTs (i) : T (Pi.single i 1) = b i := by simp [hT, Pi.single_apply, ite_smul]
  have hd (x) : fderiv ℝ (f ∘ T) x = (fderiv ℝ f (T x)).comp T :=
    ((hf.differentiable one_ne_zero _).hasFDerivAt.comp x T.hasFDerivAt).fderiv
  have hn (x i) : ‖(fderiv ℝ (f ∘ T) x).comp (.single ℝ (fun _ => ℝ) i)‖ =
      ‖fderiv ℝ f (T x) (b i)‖ := by
    rw [← ContinuousLinearMap.norm_toSpanSingleton (𝕜 := ℝ) (fderiv ℝ f (T x) (b i))]
    congr 1
    ext
    simp [hd, hTs]
  have h1 := apply_integral_pi_le_of_contDiff (α := gaussianIsoperimetricProfile)
    continuous_gaussianIsoperimetricProfile.measurable gaussianIsoperimetricProfile_nonneg
    (fun x _ => gaussianIsoperimetricProfile_le x) (K := K) (fun _ => gaussianReal 0 1)
    (fun _ g hg hg01 hgK => by
      simpa only [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs, sq_abs] using
        gaussianIsoperimetricProfile_integral_gaussianReal_le hg hg01 (K := K) fun y => by
          simpa only [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs] using hgK y)
    (hf.comp T.contDiff) (fun x => h01 _) fun i x => by
      rw [hn]
      exact ((fderiv ℝ f (T x)).le_opNorm _).trans (by rw [b.norm_eq_one, mul_one]; exact hK _)
  simp only [hn, b.sum_sq_norm_apply_eq_norm_sq, comp_apply] at h1
  have hc := continuous_gaussianIsoperimetricProfile
  have hfc := hf.continuous
  have hdc := hf.continuous_fderiv one_ne_zero
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, ← hT, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  exact h1

/-- **Bobkov's Gaussian inequality** for a Lipschitz function with values in `[0, 1]`. -/
theorem gaussianIsoperimetricProfile_integral_stdGaussian_le_of_lipschitzWith {K : ℝ≥0}
    (hf : LipschitzWith K f) (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    gaussianIsoperimetricProfile (∫ x, f x ∂stdGaussian E) ≤
      ∫ x, √(gaussianIsoperimetricProfile (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂stdGaussian E := by
  obtain ⟨g, hgC, hgL, hgs, hg, hg'⟩ := hf.exists_seq_contDiff_tendsto (volume : Measure E)
  have hg01 := hgs _ (convex_Icc 0 1) isClosed_Icc h01
  have hIc := continuous_gaussianIsoperimetricProfile
  have hgK (n x) : ‖fderiv ℝ (g n) x‖ ≤ K := norm_fderiv_le_of_lipschitz ℝ (hgL n)
  refine le_of_tendsto_of_tendsto' ((hIc.tendsto _).comp
    (tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hgC n).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun x => ?_) (.of_forall hg)))
    (tendsto_integral_of_dominated_convergence (fun _ => √(gaussianPDFReal 0 1 0 ^ 2 + K ^ 2))
      (fun n => ?_) (integrable_const _) (fun n => .of_forall fun x => ?_) ?_)
    fun n => gaussianIsoperimetricProfile_integral_stdGaussian_le_of_contDiff
      ((hgC n).of_le (by simp)) (hg01 n) (hgK n)
  · rw [Real.norm_of_nonneg (hg01 n x).1]
    exact (hg01 n x).2
  · have h1 := (hgC n).continuous
    have h2 := (hgC n).continuous_fderiv (by simp)
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact norm_sqrt_sq_gaussianIsoperimetricProfile_add_sq_le ((abs_norm _).trans_le (hgK n x))
  · filter_upwards [stdGaussian_absolutelyContinuous_volume.ae_le hg'] with x hx
    exact ((((hIc.tendsto _).comp (hg x)).pow 2).add (hx.norm.pow 2)).sqrt

/-- **Bobkov's Gaussian inequality** (Boucheron, Lugosi and Massart, Theorem 10.13). Let `f` be a
locally Lipschitz function on a Euclidean space with values in `[0, 1]`, and let `X` be a standard
Gaussian vector. If `‖∇ f(X)‖` is integrable, then
`I (E f(X)) ≤ E √(I (f(X)) ^ 2 + ‖∇ f(X)‖ ^ 2)`. The gradient exists almost everywhere by
Rademacher's theorem. If `‖∇ f(X)‖` is not integrable, the right side of the inequality is infinite,
but the Bochner integral is zero. -/
theorem gaussianIsoperimetricProfile_integral_stdGaussian_le (hf : LocallyLipschitz f)
    (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hi : Integrable (fun x => ‖fderiv ℝ f x‖) (stdGaussian E)) :
    gaussianIsoperimetricProfile (∫ x, f x ∂stdGaussian E) ≤
      ∫ x, √(gaussianIsoperimetricProfile (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂stdGaussian E := by
  obtain ⟨φ, hφ, hφc, hφ1, hφe⟩ := exists_seq_lipschitzWith_hasCompactSupport_eventuallyEq_one E
  have hIc := continuous_gaussianIsoperimetricProfile
  have hF (n) : ∃ K, LipschitzWith K fun x => φ n x • f x :=
    hf.exists_lipschitzWith_smul (hφ n).locallyLipschitz (hφc n)
  have hF01 (n x) : φ n x • f x ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hφ1 n x).1 (h01 x).1,
      (mul_le_of_le_one_left (h01 x).1 (hφ1 n x).2).trans (h01 x).2⟩
  have hFc (n) : Continuous fun x => φ n x • f x := (hφ n).continuous.smul hf.continuous
  have he (x) : ∀ᶠ n in atTop, (fun x => φ n x • f x) =ᶠ[𝓝 x] f :=
    (hφe x).mono fun n h => h.mono fun y hy => by simp [hy]
  have hD : ∀ᵐ x ∂stdGaussian E, DifferentiableAt ℝ f x ∧ ∀ n, DifferentiableAt ℝ (φ n) x :=
    stdGaussian_absolutelyContinuous_volume.ae_le ((hf.locallyLipschitzOn.ae_differentiableAt_of_mem
      isOpen_univ |>.mono fun x h => h (mem_univ x)).and
        (ae_all_iff.2 fun n => (hφ n).ae_differentiableAt))
  refine le_of_tendsto_of_tendsto' ((hIc.tendsto _).comp
    (tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hFc n).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun x => ?_)
      (.of_forall fun x => tendsto_nhds_of_eventually_eq ((he x).mono fun n h => h.eq_of_nhds))))
    (tendsto_integral_of_dominated_convergence
      (fun x => gaussianPDFReal 0 1 0 + (‖fderiv ℝ f x‖ + 1)) (fun n => ?_)
      ((integrable_const _).add (hi.add (integrable_const _))) (fun n => ?_)
      (.of_forall fun x => tendsto_nhds_of_eventually_eq
        ((he x).mono fun n h => by rw [h.eq_of_nhds, h.fderiv_eq])))
    fun n => gaussianIsoperimetricProfile_integral_stdGaussian_le_of_lipschitzWith
      (hF n).choose_spec (hF01 n)
  · rw [Real.norm_of_nonneg (hF01 n x).1]
    exact (hF01 n x).2
  · have h1 := (hFc n).measurable
    have h2 := (measurable_fderiv ℝ fun x => φ n x • f x).norm
    have h3 := hIc.measurable
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [hD] with x hx
    have h : ‖fderiv ℝ (fun x => φ n x • f x) x‖ ≤ ‖fderiv ℝ f x‖ + 1 := by
      rw [fderiv_fun_smul (hx.2 n) hx.1]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (hφ1 n x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hφ1 n x).2
      · rw [ContinuousLinearMap.norm_smulRight_apply, Real.norm_of_nonneg (h01 x).1]
        exact (mul_le_of_le_one_left (h01 x).1 (norm_fderiv_le_of_lipschitz ℝ (hφ n))).trans
          (h01 x).2
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (Real.sqrt_add_le_add_sqrt _ _).trans ?_
    rw [Real.sqrt_sq (gaussianIsoperimetricProfile_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    exact add_le_add (gaussianIsoperimetricProfile_le _) h

end ProbabilityTheory
