/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelRemainder
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelContinuity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOverlapTerm
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelScore
import LeanMachineLearning.ForMathlib.Probability.Moments.ProductScore
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The free entropy of a generalized linear model is Lipschitz in the variances

The interpolating model has a known noise of variance `a`, a hidden noise of variance `e`, and a
side channel of strength `b`. A change of these numbers changes the free entropy by at most a
constant times the number of observations and of coordinates of the signal, uniformly in the
design. The derivative in the total variance of the noise contains `log Z`. Since the scores have
the mean zero, only the variance of `log Z` enters in the bound.

This estimate controls both ends of the adaptive interpolation, where the variances differ from
those of the original model and of the scalar channels by small numbers.

## Main results

* `ProbabilityTheory.abs_integral_integral_glmEntropyDeriv_zero_le`: the bound of the derivative.
* `ProbabilityTheory.abs_integral_integral_mul_log_glm_sub_le`: the Lipschitz bound.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Section 4.1, Lemma 1 and Eq. (102).
-/

public section

open MeasureTheory Real Set
open scoped Topology
namespace ProbabilityTheory

variable {κ ι Y : Type*} [Fintype κ] [Fintype ι] [MeasurableSpace Y] {ν : Measure Y}
  [SigmaFinite ν] {f : Y → ℝ → ℝ} {C m M : Y → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {B : ℝ}

local notation "γ" => Measure.pi fun _ : (κ × ι) ⊕ κ ⊕ ι => gaussianReal 0 1

/-- If `|F| ≤ K * H`, then the square of the integral of `F` is at most `(K * ∫ H) ^ 2`. -/
private theorem sq_integral_le_of_abs_le {X : Type*} [MeasurableSpace X] {P : Measure X}
    {F H : X → ℝ} {K : ℝ} (hH : Integrable H P) (hF : ∀ᵐ x ∂P, |F x| ≤ K * H x) :
    (∫ x, F x ∂P) ^ 2 ≤ K ^ 2 * (∫ x, H x ∂P) ^ 2 := by
  have h := norm_integral_le_of_norm_le (f := F) (hH.const_mul K) hF
  rw [integral_const_mul] at h
  rw [← mul_pow]
  exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2

omit [MeasurableSpace Y] in
/-- The first part of the derivative of the free entropy, without a change of the design, is at most
a function of the observations times the partition function. The numbers `a` and `b` are half the
derivatives of the variances of the known noise and of the side channel. -/
theorem abs_glmEntropyDeriv_zero_neg_le [DecidableEq κ] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (H : ∀ y, HasLogBoundedDerivs (f y) (C y)) (hm : ∀ y, 0 < m y)
    (hf : ∀ y s, f y s ∈ Icc (m y) (M y)) (a b : ℝ) (y : κ → Y)
    (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) :
    |glmEntropyDeriv μ (glmProductLikelihood f y) 0 a b (-a) p| ≤
      (|a| * ∑ k, C (y k) ^ 2 + |b| * (Fintype.card ι * B ^ 2)) *
        glmPartition μ (glmProductLikelihood f y) p := by
  have hM (y : Y) : 0 < M y := (hm y).trans_le ((hf y 0).1.trans (hf y 0).2)
  have hh := glmProductLikelihood_mem_Icc (κ := κ) hm hf y
  have hB0 : 0 ≤ B := hB.exists.elim fun x hx => (abs_nonneg x).trans hx
  have hm' : 0 < ∏ k, m (y k) := Finset.prod_pos fun k _ => hm _
  have hM' : 0 ≤ ∏ k, M (y k) := Finset.prod_nonneg fun k _ => (hM _).le
  have hc : Continuous (glmProductLikelihood f y) :=
    (hasLogBoundedDerivs_prod_mul_exp fun k => H (y k)).contDiff.continuous
  have hhi := integrable_comp_glmStatistic (κ := κ) (ι := ι) hB hc hm'.le hM' hh p
  have hz : 0 < glmPartition μ (glmProductLikelihood f y) p :=
    (mul_pos hm' (exp_pos _)).trans_le (glmPartition_mem_Icc hB hc hm'.le hM' hh p).1
  have h0 (u) : 0 ≤ glmProductLikelihood f y u :=
    (mul_nonneg hm'.le (exp_pos _).le).trans (hh u).1
  have k1 (k : κ) := sq_integral_le_of_abs_le hhi (K := C (y k))
    (F := fun ξ => fderiv ℝ (glmProductLikelihood f y) (glmStatistic ξ.1 ξ.2 p) (Pi.single k 1, 0))
    (.of_forall fun ξ => by
      rw [fderiv_glmProductLikelihood_single (fun k => (H (y k)).contDiff.differentiable
        two_ne_zero) _ k ((H _).pos _).ne']
      simp only [abs_mul, abs_div, abs_of_nonneg (h0 _), abs_of_pos ((H (y k)).pos _)]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ ((H _).pos _)).2 ((H (y k)).abs_deriv_le _))
        (h0 _))
  have k2 (i : ι) := sq_integral_le_of_abs_le hhi (K := B)
    (F := fun ξ => ξ.1 i * glmProductLikelihood f y (glmStatistic ξ.1 ξ.2 p))
    ((ae_forall_abs_eval_fst_le hB).mono fun ξ h => by
      rw [abs_mul, abs_of_nonneg (h0 _)]
      exact mul_le_mul_of_nonneg_right (h i) (h0 _))
  simp only [← glmPartition_def] at k1 k2
  have e1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => k1 k
  have e2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => k2 i
  rw [← Finset.sum_mul] at e1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e2
  rw [glmEntropyDeriv_def]
  simp only [zero_mul, zero_add, add_neg_cancel, integral_zero, mul_zero, add_zero]
  rw [abs_div, abs_of_pos hz, div_le_iff₀ hz]
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add
    ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left ((abs_of_nonneg
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_le e1) (abs_nonneg a)))
    ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left ((abs_of_nonneg
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_le e2) (abs_nonneg b)))).trans_eq (by ring)

/-- The second part of the derivative of the free entropy, without a change of the design. -/
private theorem glmEntropyDeriv_zero_sub_zero_neg [DecidableEq κ] (μ : Measure ℝ)
    (h : (κ → ℝ) × ℝ → ℝ) (a b e : ℝ) (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) :
    glmEntropyDeriv μ h 0 a b e p - glmEntropyDeriv μ h 0 a b (-a) p =
      (log (glmPartition μ h p) + 1) * ∫ ξ, (a + e) *
        ∑ k, fderiv ℝ (fderiv ℝ h) (glmStatistic ξ.1 ξ.2 p) (Pi.single k 1, 0) (Pi.single k 1, 0)
          ∂(Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  rw [glmEntropyDeriv_def, glmEntropyDeriv_def]
  simp only [zero_mul, zero_add, add_neg_cancel, integral_zero, mul_zero, add_zero]
  ring

/-- The mean over the observations of a sum of functions of one observation. -/
theorem integrable_and_integral_sum_mul_glmProductLikelihood_le {w : Y → ℝ} (hw : Measurable w)
    (hw0 : ∀ y, 0 ≤ w y) (hfm : Measurable (Function.uncurry f)) (hm : ∀ y, 0 < m y)
    (hf : ∀ y s, f y s ∈ Icc (m y) (M y)) (h1 : ∀ s, ∫ y, f y s ∂ν = 1) (hM : Integrable M ν)
    (hi : Integrable (fun y => w y * M y) ν) (a : ℝ) :
    Integrable (fun y : κ → Y => (∑ k, w (y k) + a) * ∏ k, M (y k)) (Measure.pi fun _ => ν) ∧
    ∀ u : (κ → ℝ) × ℝ, ∫ y, (∑ k, w (y k) + a) * glmProductLikelihood f y u
        ∂Measure.pi (fun _ => ν) ≤
      (Fintype.card κ * ∫ y, w y * M y ∂ν + a) * exp u.2 := by
  classical
  have key (g : κ → Y → ℝ) (hg : ∀ k, Integrable (g k) ν)
      (hw : ∀ k, Integrable (fun y => w y * g k y) ν) :=
    integrable_and_integral_sum_add_mul_prod (ν := fun _ : κ => ν) (w := fun _ => w) hg hw a
  refine ⟨(key (fun _ => M) (fun _ => hM) fun _ => hi).1, fun u => ?_⟩
  have hfi (k : κ) : Integrable (fun y => w y * f y (u.1 k)) ν :=
    hi.mono' (hw.mul hfm.of_uncurry_right).aestronglyMeasurable (.of_forall fun y => by
      rw [norm_of_nonneg (mul_nonneg (hw0 y) ((hm y).le.trans (hf y _).1))]
      exact mul_le_mul_of_nonneg_left (hf y _).2 (hw0 y))
  have h2 := (key (fun k y => f y (u.1 k)) (fun k => .of_integral_ne_zero (by simp [h1])) hfi).2
  simp only [glmProductLikelihood_def, ← mul_assoc, integral_mul_const, h2, h1,
    Finset.prod_const_one, mul_one]
  have h3 := Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => integral_mono (hfi k) hi
    fun y => mul_le_mul_of_nonneg_left (hf y (u.1 k)).2 (hw0 y)
  rw [Finset.card_univ, nsmul_eq_mul] at h3
  exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

/-- The bound of an integral from a splitting of the integrand into a part with a dominating
function and a part with a bound of the square of its integral. -/
private theorem abs_integral_integral_le_add_sqrt {A X : Type*} [MeasurableSpace A]
    [MeasurableSpace X] {P : Measure A} {Q : Measure X} [SFinite P] [SFinite Q]
    {F F₀ G : A → X → ℝ} {K₀ K : ℝ} (iF : Integrable (fun z : A × X => F z.1 z.2) (P.prod Q))
    (i₀ : Integrable (fun z : A × X => F₀ z.1 z.2) (P.prod Q))
    (iG : Integrable (fun z : A × X => G z.1 z.2) (P.prod Q)) (h₀ : ∀ a x, |F₀ a x| ≤ G a x)
    (hG : ∫ a, ∫ x, G a x ∂Q ∂P ≤ K₀) (hK : (∫ a, ∫ x, (F a x - F₀ a x) ∂Q ∂P) ^ 2 ≤ K) :
    |∫ a, ∫ x, F a x ∂Q ∂P| ≤ K₀ + √K := by
  have i₁ : Integrable (fun z : A × X => F z.1 z.2 - F₀ z.1 z.2) (P.prod Q) := iF.sub i₀
  rw [← integral_prod _ i₁] at hK
  rw [← integral_prod _ iG] at hG
  rw [← integral_prod _ iF]
  have e : ∫ z : A × X, F z.1 z.2 ∂P.prod Q = ∫ z : A × X, F₀ z.1 z.2 ∂P.prod Q +
      ∫ z : A × X, (F z.1 z.2 - F₀ z.1 z.2) ∂P.prod Q := by
    rw [← integral_add i₀ i₁]
    simp
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add ((norm_integral_le_of_norm_le
    (f := fun z : A × X => F₀ z.1 z.2) iG (.of_forall fun z => h₀ z.1 z.2)).trans hG)
    (abs_le_sqrt hK))

/-- **The derivative of the free entropy in the three variances.** -/
theorem abs_integral_integral_glmEntropyDeriv_zero_le [DecidableEq κ] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (hfm : Measurable (Function.uncurry f)) (hCm : Measurable C) (hMm : Measurable M)
    (H : ∀ y, HasLogBoundedDerivs (f y) (C y)) (hm : ∀ y, 0 < m y)
    (hf : ∀ y s, f y s ∈ Icc (m y) (M y)) (h1 : ∀ s, ∫ y, f y s ∂ν = 1)
    (hi : Integrable (fun y => (1 + C y) ^ 2 * (M y * (1 + |log (m y)| + |log (M y)|))) ν)
    (φ c d σ a b e : ℝ)
    (hL : MemLp (fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
      log (glmPartition μ (glmProductLikelihood f z.2) (glmParam φ c d σ z.1.1))) 2
        (glmJointLaw ν f μ φ c d σ)) :
    |∫ y : κ → Y, ∫ g, glmEntropyDeriv μ (glmProductLikelihood f y) 0 a b e (glmParam φ c d σ g) ∂γ
        ∂Measure.pi fun _ => ν| ≤
      |a| * (Fintype.card κ * ∫ y, C y ^ 2 * M y ∂ν) + |b| * (Fintype.card ι * B ^ 2) +
        |a + e| * √((Fintype.card κ * ∫ y, (1 + C y) ^ 2 * M y ∂ν) *
          Var[fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
            log (glmPartition μ (glmProductLikelihood f z.2) (glmParam φ c d σ z.1.1));
            glmJointLaw ν f μ φ c d σ]) := by
  have hM0 (y : Y) : 0 < M y := (hm y).trans_le ((hf y 0).1.trans (hf y 0).2)
  have hC (y : Y) := (H y).nonneg
  have hh := glmProductLikelihood_mem_Icc (κ := κ) hm hf
  have hhm := measurable_glmProductLikelihood (κ := κ) hfm
  have hm' (y : κ → Y) : 0 < ∏ k, m (y k) := Finset.prod_pos fun k _ => hm _
  have H' (y : κ → Y) : HasLogBoundedDerivs (glmProductLikelihood f y)
      ((5 * ∏ k, (1 + 4 * C (y k)) - 1) / 2) := hasLogBoundedDerivs_prod_mul_exp fun k => H (y k)
  obtain ⟨hM, hC2, hJ, -⟩ := integrable_glm_bounds hCm hMm hC (fun y => (hM0 y).le) hi
  set Ψ : (κ → Y) → ℝ := fun y => |a| * (∑ k, C (y k) ^ 2) + |b| * (Fintype.card ι * B ^ 2)
  have hΨm : Measurable Ψ := by fun_prop
  have hΨ := integrable_and_integral_sum_mul_glmProductLikelihood_le (κ := κ)
    (w := fun y => |a| * C y ^ 2) ((hCm.pow_const 2).const_mul _) (fun y => by positivity) hfm hm hf
    h1 hM ((hC2.const_mul |a|).congr (.of_forall fun y => (mul_assoc _ _ _).symm))
    (|b| * (Fintype.card ι * B ^ 2))
  simp only [mul_assoc, integral_const_mul, ← Finset.mul_sum] at hΨ
  have hI (e : ℝ) := integrable_glmEntropyDeriv_glmParam (ι := ι) hB hhm H' hm' hh
    (glm_product_bound_le hC hm hM0)
    ((Integrable.fintype_prod fun _ => hi.const_mul 16).const_mul 25) 0 a b e φ c d σ
  have iG := integrable_mul_glmPartition_glmParam (ι := ι) hB hhm
    (fun y => (H' y).contDiff.continuous) hm' hh hΨm hΨ.1 φ c d σ
  have hG := integral_mul_integral_glmPartition_le (ι := ι) (μ := μ) hhm
    (fun y u => (mul_nonneg (hm' y).le (exp_pos _).le).trans (hh y u).1) (fun y u => (hh y u).2)
    hΨm hΨ.1 hΨ.2 φ c d σ
  have hT := sq_integral_log_glmPartition_add_one_mul_le (μ := μ) (ι := ι) hfm H
    (fun y s => (hf y s).2) h1 hJ (a := fun _ => a + e) measurable_const (integrable_const _)
    φ c d σ hL
  simp only [← integral_const_mul] at hG
  have key := abs_integral_integral_le_add_sqrt
    (F := fun (y : κ → Y) (g : (κ × ι) ⊕ κ ⊕ ι → ℝ) =>
      glmEntropyDeriv μ (glmProductLikelihood f y) 0 a b e (glmParam φ c d σ g))
    (F₀ := fun (y : κ → Y) (g : (κ × ι) ⊕ κ ⊕ ι → ℝ) =>
      glmEntropyDeriv μ (glmProductLikelihood f y) 0 a b (-a) (glmParam φ c d σ g))
    (G := fun (y : κ → Y) (g : (κ × ι) ⊕ κ ⊕ ι → ℝ) =>
      Ψ y * glmPartition μ (glmProductLikelihood f y) (glmParam φ c d σ g)) (hI e) (hI (-a)) iG
    (fun y g => abs_glmEntropyDeriv_zero_neg_le hB H hm hf a b y _) hG (by
      simp only [glmEntropyDeriv_zero_sub_zero_neg]
      exact hT)
  refine key.trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]
  rw [mul_right_comm, sqrt_mul' _ (sq_nonneg _),
    sqrt_sq_eq_abs]
  simp only [integral_const_mul]
  ring

/-- The square root along a segment of nonnegative numbers has a continuous derivative inside the
segment, also if the segment is the point zero. -/
private theorem hasDerivAt_sqrt_segment {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∀ᶠ s in 𝓝 t, HasDerivAt (fun s => √(x + s * (y - x)))
      ((y - x) / (2 * √(x + s * (y - x)))) s) ∧
    (∀ᶠ s in 𝓝 t, ContinuousAt (fun s => (y - x) / (2 * √(x + s * (y - x)))) s) ∧
    (y - x) / (2 * √(x + t * (y - x))) * √(x + t * (y - x)) = (y - x) / 2 := by
  rcases (add_nonneg hx hy).eq_or_lt' with h | h
  · obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg_left hx hy).1 h
    simp [hasDerivAt_const, continuousAt_const]
  have hp (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < x + s * (y - x) := by
    rcases hx.eq_or_lt' with rfl | hx'
    · simpa using mul_pos hs.1 (by simpa using h)
    · nlinarith [mul_nonneg hs.1.le hy, mul_pos (sub_pos.2 hs.2) hx']
  have hn := isOpen_Ioo.mem_nhds ht
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hn] with s hs
    have h : HasDerivAt (fun s => x + s * (y - x)) (y - x) s := by
      simpa using ((hasDerivAt_id s).mul_const (y - x)).const_add x
    exact h.sqrt (hp s hs).ne'
  · filter_upwards [hn] with s hs
    have := (sqrt_pos.2 (hp s hs)).ne'
    fun_prop (disch := positivity)
  · have h := (sqrt_pos.2 (hp t ht)).ne'
    generalize √(x + t * (y - x)) = r at h
    field_simp

/-- **The free entropy is Lipschitz in the variances** of the known noise, of the side channel and
of the hidden noise. -/
theorem abs_integral_integral_mul_log_glm_sub_le (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (hfm : Measurable (Function.uncurry f)) (hCm : Measurable C) (hMm : Measurable M)
    (H : ∀ y, HasLogBoundedDerivs (f y) (C y)) (hm : ∀ y, 0 < m y)
    (hf : ∀ y s, f y s ∈ Icc (m y) (M y)) (h1 : ∀ s, ∫ y, f y s ∂ν = 1)
    (hi : Integrable (fun y => (1 + C y) ^ 2 * (M y * (1 + |log (m y)| + |log (M y)|))) ν)
    {φ D V : ℝ} (hV : ∀ c d σ, d ^ 2 ≤ D →
      MemLp (fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
        log (glmPartition μ (glmProductLikelihood f z.2) (glmParam φ c d σ z.1.1))) 2
          (glmJointLaw ν f μ φ c d σ) ∧
      Var[fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
        log (glmPartition μ (glmProductLikelihood f z.2) (glmParam φ c d σ z.1.1));
          glmJointLaw ν f μ φ c d σ] ≤ V)
    {a a' b b' e e' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : b ∈ Icc 0 D) (hb' : b' ∈ Icc 0 D)
    (he : 0 ≤ e) (he' : 0 ≤ e') :
    |∫ y : κ → Y, ∫ g, glmPartition μ (glmProductLikelihood f y) (glmParam φ √a' √b' √e' g) *
          log (glmPartition μ (glmProductLikelihood f y) (glmParam φ √a' √b' √e' g)) ∂γ
          ∂Measure.pi (fun _ => ν) -
        ∫ y : κ → Y, ∫ g, glmPartition μ (glmProductLikelihood f y) (glmParam φ √a √b √e g) *
          log (glmPartition μ (glmProductLikelihood f y) (glmParam φ √a √b √e g)) ∂γ
          ∂Measure.pi (fun _ => ν)| ≤
      (|a' - a| * (Fintype.card κ * ∫ y, C y ^ 2 * M y ∂ν) +
        |b' - b| * (Fintype.card ι * B ^ 2) +
        |(a' + e') - (a + e)| * √((Fintype.card κ * ∫ y, (1 + C y) ^ 2 * M y ∂ν) * V)) / 2 := by
  classical
  have hM0 (y : Y) : 0 < M y := (hm y).trans_le ((hf y 0).1.trans (hf y 0).2)
  have hi' := (integrable_glm_bounds hCm hMm (fun y => (H y).nonneg) (fun y => (hM0 y).le)
    hi).2.2.2
  have hc := continuous_integral_integral_mul_log_glm (κ := κ) (ι := ι) hB
    (measurable_glmProductLikelihood (κ := κ) hfm)
    (fun y => (hasLogBoundedDerivs_prod_mul_exp fun k => H (y k)).contDiff.continuous)
    (fun y => Finset.prod_pos fun k _ => hm (y k)) (glmProductLikelihood_mem_Icc (κ := κ) hm hf)
    (prod_mul_one_add_abs_log_le hm hM0) (.fintype_prod fun _ => hi')
  have hs : Continuous fun t : ℝ => (φ, √(a + t * (a' - a)), √(b + t * (b' - b)),
    √(e + t * (e' - e))) := by fun_prop
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :=
    hasDerivAt_integral_integral_mul_log_glm_product (κ := κ) (ι := ι) hB hfm H hm hf hi
      (.of_forall fun s => hasDerivAt_const s φ) (.of_forall fun _ => continuousAt_const)
      (hasDerivAt_sqrt_segment ha ha' ht).1 (hasDerivAt_sqrt_segment ha ha' ht).2.1
      (hasDerivAt_sqrt_segment hb.1 hb'.1 ht).1 (hasDerivAt_sqrt_segment hb.1 hb'.1 ht).2.1
      (hasDerivAt_sqrt_segment he he' ht).1 (hasDerivAt_sqrt_segment he he' ht).2.1
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope _ _ one_pos (hc.comp hs).continuousOn hd
  simp only [Function.comp_def, sub_zero, div_one, one_mul, zero_mul, add_zero,
    add_sub_cancel, (hasDerivAt_sqrt_segment ha ha' ht).2.2,
    (hasDerivAt_sqrt_segment hb.1 hb'.1 ht).2.2, (hasDerivAt_sqrt_segment he he' ht).2.2] at h
  rw [← h]
  have hbt : √(b + t * (b' - b)) ^ 2 ≤ D := by
    have h0 : b + t * (b' - b) ∈ Icc 0 D :=
      (convex_Icc 0 D).add_smul_sub_mem hb hb' ⟨ht.1.le, ht.2.le⟩
    rw [sq_sqrt h0.1]
    exact h0.2
  obtain ⟨hL, hV⟩ := hV √(a + t * (a' - a)) _ √(e + t * (e' - e)) hbt
  refine (abs_integral_integral_glmEntropyDeriv_zero_le hB hfm hCm hMm H hm hf h1 hi _ _ _ _ _ _ _
    hL).trans ?_
  have hJ : (0 : ℝ) ≤ Fintype.card κ * ∫ y, (1 + C y) ^ 2 * M y ∂ν :=
    mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun y =>
      mul_nonneg (sq_nonneg _) (hM0 y).le)
  have h3 := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hV hJ))
    (abs_nonneg ((a' + e') - (a + e)))
  rw [← add_div, show a' - a + (e' - e) = (a' + e') - (a + e) by ring]
  simp only [abs_div, abs_two]
  linarith

end ProbabilityTheory
