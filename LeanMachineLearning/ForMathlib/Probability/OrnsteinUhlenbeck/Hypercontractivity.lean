/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.OrnsteinUhlenbeck.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpNormDerivative
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpNormInterpolation
import LeanMachineLearning.ForMathlib.Probability.Kernel.HypercontractiveExtension
import LeanMachineLearning.ForMathlib.Probability.OrnsteinUhlenbeck.Smoothing
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.OrnsteinUhlenbeck.Commutation
import TauCeti.Probability.OrnsteinUhlenbeck.DirichletForm

/-!
# Nelson's hypercontractivity theorem

Let `γ` be the standard Gaussian law and `P_t` the Ornstein–Uhlenbeck semigroup. If `p ≥ 1` and
`q ≤ 1 + (p - 1) e^(2t)`, then `‖P_t f‖_q ≤ ‖f‖_p` for every `f`: averaging over time improves the
integrability of a function. Tau Ceti proves that the exponent cannot be improved.

The proof is that of Gross. For a smooth function with values in a compact subinterval of `(0, ∞)`,
the derivative of `t ↦ ‖P_t f‖_{q(t)}` with `q(t) = 1 + (p - 1) e^(2t)` is nonpositive, by the
logarithmic Sobolev inequality for powers of `P_t f`. The smoothness is removed by the semigroup
itself, and the bounds by truncation.

## Main results

* `ProbabilityTheory.eLpNorm_integral_ouKernel_le_eLpNorm`: the theorem for functions with values in
  a normed space.
* `ProbabilityTheory.eLpNorm_ouSemigroup_le_eLpNorm_of_le`: the theorem for real functions.

## References

* R. van Handel, *Probability in High Dimension*, Theorem 8.9 and Example 8.13.
-/

public section

open MeasureTheory Real Filter Set TauCeti.Probability
open scoped Topology ContDiff Gradient RealInnerProductSpace ENNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] {F : EuclideanSpace ℝ ι → ℝ} {m M B₁ B₂ p q : ℝ}

/-- For a smooth function `F ≥ m > 0` with bounded derivatives,
`∫ F ^ (q - 1) L F dγ = -(q - 1) ∫ F ^ (q - 2) ‖∇ F‖² dγ`. -/
private theorem integral_rpow_mul_ouGenerator (hF : ContDiff ℝ ∞ F) (hm : 0 < m)
    (hFI : ∀ x, F x ∈ Icc m M) (h₁ : ∀ x, ‖fderiv ℝ F x‖ ≤ B₁)
    (h₂ : ∀ x, ‖iteratedFDeriv ℝ 2 F x‖ ≤ B₂) (q : ℝ) :
    ∫ x, F x ^ (q - 1) * ouGenerator F x ∂stdGaussian (EuclideanSpace ℝ ι) =
      -((q - 1) * ∫ x, F x ^ (q - 2) * ‖fderiv ℝ F x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)) := by
  have hpos (x : EuclideanSpace ℝ ι) : 0 < F x := hm.trans_le (hFI x).1
  have hd (x : EuclideanSpace ℝ ι) : HasFDerivAt F (fderiv ℝ F x) x :=
    (hF.differentiable (by simp) x).hasFDerivAt
  have hd' (x : EuclideanSpace ℝ ι) : HasFDerivAt (fun x ↦ F x ^ (q - 1))
      (((q - 1) * F x ^ (q - 2)) • fderiv ℝ F x) x := by
    convert (hd x).rpow_const (.inl (hpos x).ne') using 3
    ring_nf
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := m) (b := M)).exists_bound_of_continuousOn
    (f := fun u ↦ (q - 1) * u ^ (q - 2))
    (continuousOn_const.mul (continuousOn_id.rpow_const fun u hu ↦ .inl (hm.trans_le hu.1).ne'))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ (hFI 0))
  rw [integral_mul_ouGenerator (m₁ := 0) (m₂ := 0) (C₁ := C * B₁) (C₂ := B₂)
    (fun x ↦ (hd' x).differentiableAt) (fun x ↦ ?_)
    ((hF.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) (by simpa using h₂),
    ← integral_const_mul]
  · congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [gradient, (hd' x).fderiv, map_smul, inner_smul_left, real_inner_self_eq_norm_sq,
      LinearIsometryEquiv.norm_map, RCLike.conj_to_real]
    ring
  · rw [(hd' x).fderiv, norm_smul, pow_zero, mul_one]
    exact mul_le_mul (hC _ (hFI x)) (h₁ x) (norm_nonneg _) hC0

/-- **The logarithmic Sobolev inequality for powers.** For a smooth function `F ≥ m > 0` with
bounded derivatives, `Ent(F ^ q) ≤ (q² / 2) ∫ F ^ (q - 2) ‖∇ F‖² dγ`. -/
private theorem entropy_rpow_le (hF : ContDiff ℝ ∞ F) (hm : 0 < m) (hFI : ∀ x, F x ∈ Icc m M)
    (h₁ : ∀ x, ‖fderiv ℝ F x‖ ≤ B₁) (q : ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).entropy (fun x ↦ F x ^ q) ≤
      q ^ 2 / 2 * ∫ x, F x ^ (q - 2) * ‖fderiv ℝ F x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) := by
  have hpos (x : EuclideanSpace ℝ ι) : 0 < F x := hm.trans_le (hFI x).1
  have hbdd {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc m M)) : ∃ C, ∀ x, ‖φ (F x)‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
    exact ⟨C, fun x ↦ hC _ (hFI x)⟩
  have hpow (r : ℝ) : ContinuousOn (fun u : ℝ ↦ u ^ r) (Icc m M) :=
    continuousOn_id.rpow_const fun u hu ↦ .inl (hm.trans_le hu.1).ne'
  have hc (r : ℝ) : ContDiff ℝ ∞ fun x ↦ F x ^ r := hF.rpow_const_of_ne fun x ↦ (hpos x).ne'
  have hsq (x : EuclideanSpace ℝ ι) : (F x ^ (q / 2)) ^ 2 = F x ^ q := by
    rw [← rpow_mul_natCast (hpos x).le]
    norm_num
  have hd (x : EuclideanSpace ℝ ι) : ‖fderiv ℝ (fun x ↦ F x ^ (q / 2)) x‖ ^ 2 =
      q ^ 2 / 4 * (F x ^ (q - 2) * ‖fderiv ℝ F x‖ ^ 2) := by
    rw [((hF.differentiable (by simp) x).hasFDerivAt.rpow_const (.inl (hpos x).ne')).fderiv]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← rpow_mul_natCast (hpos x).le]
    ring_nf
  obtain ⟨C₀, h₀⟩ := hbdd (hpow (q / 2))
  obtain ⟨C₁, hC₁⟩ := hbdd (hpow q)
  obtain ⟨C₂, hC₂⟩ := hbdd ((hpow q).mul
    ((hpow q).log fun u hu ↦ (rpow_pos_of_pos (hm.trans_le hu.1) q).ne'))
  obtain ⟨C₃, hC₃⟩ := hbdd (hpow (q - 2))
  have hC₃0 : 0 ≤ C₃ := (norm_nonneg _).trans (hC₃ 0)
  have hlog := (logSobolevInequality_stdGaussian (EuclideanSpace ℝ ι)).apply _ (hc (q / 2)) ?_ ?_ ?_
  · simp only [hsq, hd, integral_const_mul] at hlog
    linarith
  · have hcd : Continuous fun x ↦ ‖fderiv ℝ (fun x ↦ F x ^ (q / 2)) x‖ :=
      ((hc _).continuous_fderiv (by simp)).norm
    refine .of_bound hcd.aestronglyMeasurable √(q ^ 2 / 4 * (C₃ * B₁ ^ 2)) (.of_forall fun x ↦ ?_)
    rw [norm_norm]
    refine Real.le_sqrt_of_sq_le ?_
    rw [hd]
    have h3 := (le_abs_self _).trans (hC₃ x)
    have h4 := h₁ x
    gcongr
  · simp only [hsq]
    exact .of_bound (hc q).continuous.aestronglyMeasurable C₁ (.of_forall hC₁)
  · simp only [hsq]
    exact .of_bound ((hc q).continuous.mul ((hc q).continuous.log fun x ↦
      (rpow_pos_of_pos (hpos x) q).ne')).aestronglyMeasurable C₂ (.of_forall hC₂)

/-- The semigroup preserves the bounds of a function. -/
private theorem ouSemigroup_mem_Icc (hFm : StronglyMeasurable F) (hFI : ∀ x, F x ∈ Icc m M)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : ouSemigroup t F x ∈ Icc m M := by
  have hi : Integrable F (ouKernel t x) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := m) (b := M)).exists_bound_of_continuousOn continuousOn_id
    exact .of_bound hFm.aestronglyMeasurable C (.of_forall fun y ↦ hC _ (hFI y))
  rw [ouSemigroup_def]
  constructor
  · simpa using integral_mono (integrable_const m) hi fun y ↦ (hFI y).1
  · simpa using integral_mono hi (integrable_const M) fun y ↦ (hFI y).2

/-- **The entropy inequality behind hypercontractivity.** For `r ≥ 1`,
`2 (r - 1) / r² Ent(F ^ r) + ∫ F ^ (r - 1) L F dγ ≤ 0`. -/
private theorem entropy_add_integral_ouGenerator_nonpos (hF : ContDiff ℝ ∞ F) (hm : 0 < m)
    (hFI : ∀ x, F x ∈ Icc m M) (h₁ : ∀ x, ‖fderiv ℝ F x‖ ≤ B₁)
    (h₂ : ∀ x, ‖iteratedFDeriv ℝ 2 F x‖ ≤ B₂) {r : ℝ} (hr : 1 ≤ r) :
    2 * (r - 1) / r ^ 2 * (stdGaussian (EuclideanSpace ℝ ι)).entropy (fun x ↦ F x ^ r) +
      ∫ x, F x ^ (r - 1) * ouGenerator F x ∂stdGaussian (EuclideanSpace ℝ ι) ≤ 0 := by
  have hr0 : 0 < r := by linarith
  have h := mul_le_mul_of_nonneg_left (entropy_rpow_le hF hm hFI h₁ r)
    (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 hr)) (sq_nonneg r))
  rw [integral_rpow_mul_ouGenerator hF hm hFI h₁ h₂ r]
  refine (add_le_add_left h _).trans_eq ?_
  field_simp
  ring

/-- The semigroup keeps bounded smooth functions with bounded derivatives in the same class. -/
private theorem exists_bounds_ouSemigroup (hF : ContDiff ℝ ∞ F) (hFI : ∀ x, F x ∈ Icc m M)
    (h₁ : ∀ x, ‖fderiv ℝ F x‖ ≤ B₁) (h₂ : ∀ x, ‖iteratedFDeriv ℝ 2 F x‖ ≤ B₂) {t : ℝ}
    (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (ouSemigroup t F) ∧ ∃ D₁ D₂, (∀ x, ‖fderiv ℝ (ouSemigroup t F) x‖ ≤ D₁) ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 (ouSemigroup t F) x‖ ≤ D₂ := by
  obtain rfl | ht := ht.eq_or_lt
  · rw [ouSemigroup_zero]
    exact ⟨hF, B₁, B₂, h₁, h₂⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := m) (b := M)).exists_bound_of_continuousOn continuousOn_id
  have hFm := hF.continuous.stronglyMeasurable
  have hFC (y : EuclideanSpace ℝ ι) : ‖F y‖ ≤ C * (1 + ‖y‖) ^ 0 := by simpa using hC _ (hFI y)
  obtain ⟨D₁, hD₁⟩ := exists_norm_fderiv_ouSemigroup_le hFm hFC ht
  obtain ⟨D₂, hD₂⟩ := exists_norm_iteratedFDeriv_two_ouSemigroup_le hFm hFC ht
  exact ⟨contDiff_ouSemigroup hFm hFC ht, D₁, D₂, by simpa using hD₁, by simpa using hD₂⟩

/-- For a smooth function with bounded derivatives, `t ↦ P_t F x` is Lipschitz on `[0, ∞)`, with a
constant growing linearly in `x`. -/
private theorem exists_abs_ouSemigroup_sub_le (hF : ContDiff ℝ ∞ F)
    (h₁ : ∀ x, ‖fderiv ℝ F x‖ ≤ B₁) (h₂ : ∀ x, ‖iteratedFDeriv ℝ 2 F x‖ ≤ B₂) :
    ∃ K, ∀ x, ∀ r ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
      |ouSemigroup r F x - ouSemigroup t F x| ≤ K * (2 + ‖x‖) * |r - t| := by
  set C := Fintype.card ι * B₂ + B₁
  have hL (y : EuclideanSpace ℝ ι) : ‖ouGenerator F y‖ ≤ C * (1 + ‖y‖) := by
    simpa using norm_ouGenerator_le (m₁ := 0) (m₂ := 0) (by simpa using h₁) (by simpa using h₂) y
  refine ⟨C * ∫ z, (1 + ‖z‖) ^ 1 ∂stdGaussian (EuclideanSpace ℝ ι), fun x r hr t ht ↦ ?_⟩
  refine (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s ↦ ouSemigroup s F x) (fun s hs ↦ hasDerivWithinAt_ouSemigroup
      (hF.of_le (by simp)) (m := 0) (by simpa using h₂) hs x) (fun s hs ↦ ?_) ht hr
  rw [ouSemigroup_def]
  simpa only [pow_one] using norm_integral_ouKernel_le_of_growth (m := 1) (by simpa using hL) hs x

/-- **Nelson's theorem for smooth functions.** If `F` is smooth with bounded derivatives and values
in `[m, M]`, `m > 0`, then `‖P_t F‖_{1 + (p - 1) e^(2t)}` is nonincreasing in `t ≥ 0`. -/
private theorem antitoneOn_lpNorm_ouSemigroup (hF : ContDiff ℝ ∞ F) (hm : 0 < m)
    (hFI : ∀ x, F x ∈ Icc m M) (h₁ : ∀ x, ‖fderiv ℝ F x‖ ≤ B₁)
    (h₂ : ∀ x, ‖iteratedFDeriv ℝ 2 F x‖ ≤ B₂) (hp : 1 ≤ p) :
    AntitoneOn (fun t ↦ lpNorm (ouSemigroup t F) (ENNReal.ofReal (1 + (p - 1) * exp (2 * t)))
      (stdGaussian (EuclideanSpace ℝ ι))) (Ici 0) := by
  obtain ⟨K, hK⟩ := exists_abs_ouSemigroup_sub_le hF h₁ h₂
  have hFm := hF.continuous.stronglyMeasurable
  have hd (t : ℝ) : HasDerivAt (fun s ↦ 1 + (p - 1) * exp (2 * s))
      (2 * ((1 + (p - 1) * exp (2 * t)) - 1)) t := by
    convert (((hasDerivAt_id' t).const_mul 2).exp.const_mul (p - 1)).const_add 1 using 1
    ring
  have hq (t : ℝ) : 1 ≤ 1 + (p - 1) * exp (2 * t) :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hp) (exp_pos _).le)
  have hi : Integrable (fun x : EuclideanSpace ℝ ι ↦ K * (2 + ‖x‖)) (stdGaussian _) := by
    refine .const_mul (((integrable_const 1).add (IsGaussian.integrable_one_add_norm_pow
      (μ := stdGaussian (EuclideanSpace ℝ ι)) 1)).congr (.of_forall fun x ↦ ?_)) K
    simp only [Pi.add_apply, pow_one]
    ring
  refine antitoneOn_lpNorm_ofReal (convex_Ici 0) (g' := fun t ↦ ouGenerator (ouSemigroup t F)) hm
    (fun t ht ↦ (exists_bounds_ouSemigroup hF hFI h₁ h₂ ht).1.continuous.aestronglyMeasurable)
    (fun t _ ↦ .of_forall (ouSemigroup_mem_Icc hFm hFI t))
    (fun r hr t ht ↦ .of_forall fun x ↦ hK x r hr t ht) hi (fun t ht ↦ .of_forall fun x ↦ ?_)
    (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t _ ↦ one_pos.trans_le (hq t)) (fun t ht ↦ ?_)
  · rw [ouGenerator_ouSemigroup (hF.differentiable (by simp))
      ((hF.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) (m := 0)
      (by simpa using h₂) ht]
    exact hasDerivWithinAt_ouSemigroup (hF.of_le (by simp)) (m := 0) (by simpa using h₂) ht x
  · obtain ⟨hc, D₁, D₂, hD₁, hD₂⟩ := exists_bounds_ouSemigroup hF hFI h₁ h₂ ht
    exact entropy_add_integral_ouGenerator_nonpos hc hm (ouSemigroup_mem_Icc hFm hFI t) hD₁ hD₂
      (hq t)

/-- Nelson's theorem for measurable functions with values in `[m, M]`, `m > 0`, by smoothing. -/
private theorem eLpNorm_ouSemigroup_le_of_mem_Icc (hFm : StronglyMeasurable F) (hm : 0 < m)
    (hFI : ∀ x, F x ∈ Icc m M) (hp : 1 ≤ p) {t : ℝ} (ht : 0 < t) :
    eLpNorm (ouSemigroup t F) (ENNReal.ofReal (1 + (p - 1) * exp (2 * t)))
      (stdGaussian (EuclideanSpace ℝ ι)) ≤
        eLpNorm F (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := m) (b := M)).exists_bound_of_continuousOn continuousOn_id
  have hFC (y : EuclideanSpace ℝ ι) : ‖F y‖ ≤ C := hC _ (hFI y)
  have hFC' (y : EuclideanSpace ℝ ι) : ‖F y‖ ≤ C * (1 + ‖y‖) ^ 0 := by simpa using hFC y
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hs (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hmem {s : ℝ} (hs : 0 < s) (r : ℝ≥0∞) :
      MemLp (ouSemigroup s F) r (stdGaussian (EuclideanSpace ℝ ι)) :=
    .of_bound (differentiable_ouSemigroup_of_growth hFm hFC' hs).continuous.aestronglyMeasurable C
      (.of_forall fun x ↦ hC _ (ouSemigroup_mem_Icc hFm hFI s x))
  have hle (n : ℕ) : eLpNorm (ouSemigroup (1 / ((n : ℝ) + 1) + t) F)
      (ENNReal.ofReal (1 + (p - 1) * exp (2 * t))) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        eLpNorm F (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := by
    obtain ⟨D₁, hD₁⟩ := exists_norm_fderiv_ouSemigroup_le hFm hFC' (hs n)
    obtain ⟨D₂, hD₂⟩ := exists_norm_iteratedFDeriv_two_ouSemigroup_le hFm hFC' (hs n)
    have h := antitoneOn_lpNorm_ouSemigroup (contDiff_ouSemigroup hFm hFC' (hs n)) hm
      (ouSemigroup_mem_Icc hFm hFI _) (by simpa using hD₁) (by simpa using hD₂) hp
      self_mem_Ici ht.le ht.le
    have hcomp : ouSemigroup t (ouSemigroup (1 / ((n : ℝ) + 1)) F) =
        ouSemigroup (1 / ((n : ℝ) + 1) + t) F := funext fun x ↦
      ouSemigroup_ouSemigroup (hs n).le ht.le
        (.of_bound hFm.aestronglyMeasurable C (.of_forall hFC))
    simp only [ouSemigroup_zero, mul_zero, exp_zero, mul_one, add_sub_cancel, hcomp] at h
    rw [← ofReal_lpNorm (hmem (add_pos (hs n) ht) _)]
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    rw [ofReal_lpNorm (hmem (hs n) _)]
    exact eLpNorm_ouSemigroup_le_eLpNorm (hs n).le F hp1
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n ↦ (hmem (add_pos (hs n) ht) 1).aestronglyMeasurable) _
    (hmem ht 1).aestronglyMeasurable (.of_forall fun x ↦ ?_)).trans
    (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_)
  · refine (hasDerivAt_ouSemigroup_of_growth hFm hFC' ht x).continuousAt.tendsto.comp ?_
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add_const t
  · obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans (hle n)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Nelson's hypercontractivity theorem**, for functions with values in a normed space. If
`t ≥ 0`, `p ≥ 1` and `q - 1 ≤ e^(2t) (p - 1)`, the average `x ↦ ∫ f d(ouKernel t x)` satisfies
`‖∫ f d(ouKernel t ·)‖_q ≤ ‖f‖_p` under the standard Gaussian law. -/
theorem eLpNorm_integral_ouKernel_le_eLpNorm {t : ℝ} (ht : 0 ≤ t) (hp : 1 ≤ p)
    (hpq : q - 1 ≤ exp (2 * t) * (p - 1)) (f : EuclideanSpace ℝ ι → E) :
    eLpNorm (fun x ↦ ∫ y, f y ∂ouKernel t x) (ENNReal.ofReal q)
      (stdGaussian (EuclideanSpace ℝ ι)) ≤
        eLpNorm f (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hq : ENNReal.ofReal q ≤ ENNReal.ofReal (1 + (p - 1) * exp (2 * t)) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  refine (eLpNorm_le_eLpNorm_of_exponent_le hq).trans ?_
  obtain rfl | ht := ht.eq_or_lt
  · simpa only [mul_zero, exp_zero, mul_one, add_sub_cancel] using
      (invariant_ouKernel le_rfl).eLpNorm_integral_le_eLpNorm (f := f) hp1
  · refine (invariant_ouKernel ht.le).eLpNorm_integral_le_of_forall_mem_Icc hp1
      (fun g m M hg hm hgI ↦ ?_) f
    simp_rw [← ouSemigroup_def]
    exact eLpNorm_ouSemigroup_le_of_mem_Icc hg hm hgI hp ht

/-- **Nelson's hypercontractivity theorem** (van Handel, Theorem 8.9 with Example 8.13): if
`t ≥ 0`, `p ≥ 1` and `q - 1 ≤ e^(2t) (p - 1)`, then `‖P_t f‖_q ≤ ‖f‖_p` for every `f`. The exponent
is optimal, by `TauCeti.Probability.exists_eLpNorm_ouSemigroup_gt`. -/
theorem eLpNorm_ouSemigroup_le_eLpNorm_of_le {t : ℝ} (ht : 0 ≤ t) (hp : 1 ≤ p)
    (hpq : q - 1 ≤ exp (2 * t) * (p - 1)) (f : EuclideanSpace ℝ ι → ℝ) :
    eLpNorm (ouSemigroup t f) (ENNReal.ofReal q) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      eLpNorm f (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := by
  simpa only [← ouSemigroup_def] using eLpNorm_integral_ouKernel_le_eLpNorm ht hp hpq f

/-- **Hypercontractivity between `1 + e^(-2t)` and `2`:** `∫ (P_t f)² dγ ≤ ‖f‖²_{1 + e^(-2t)}` for a
square integrable `f`. -/
theorem integral_sq_ouSemigroup_le_sq_lpNorm {f : EuclideanSpace ℝ ι → ℝ}
    (hf : MemLp f 2 (stdGaussian (EuclideanSpace ℝ ι))) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, ouSemigroup t f x ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      lpNorm f (ENNReal.ofReal (1 + exp (-(2 * t)))) (stdGaussian (EuclideanSpace ℝ ι)) ^ 2 := by
  have h := eLpNorm_ouSemigroup_le_eLpNorm_of_le (p := 1 + exp (-(2 * t))) (q := 2) ht
    (le_add_of_nonneg_right (exp_nonneg _)) (by rw [add_sub_cancel_left, ← exp_add]; norm_num) f
  rw [ENNReal.ofReal_ofNat] at h
  have h1 : ENNReal.ofReal (1 + exp (-(2 * t))) ≤ 2 := by
    have h2 : exp (-(2 * t)) ≤ 1 := exp_le_one_iff.2 (by linarith only [ht])
    exact ENNReal.ofReal_le_ofNat.2 (by linarith only [h2])
  have h2 := memLp_ouSemigroup ht one_le_two hf
  have h3 : ∫ x, ouSemigroup t f x ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) =
      lpNorm (ouSemigroup t f) 2 (stdGaussian (EuclideanSpace ℝ ι)) ^ 2 := by
    simp [sq_lpNorm_two_eq_integral_norm_sq h2.aestronglyMeasurable]
  rw [h3]
  exact pow_le_pow_left₀ lpNorm_nonneg
    (ENNReal.toReal_mono (hf.mono_exponent h1).eLpNorm_ne_top h) 2

end ProbabilityTheory
