/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.PerturbedContraction
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensingSoftThreshold
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LinearImagePair
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SoftThresholdIncrement

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SmoothedPosPart

/-!
# Convergence of the iterates of the lasso iteration

If the thresholds and the variances of state evolution converge, and the limit map of state
evolution contracts, then two successive iterates become close.

## Main results

* `ProbabilityTheory.csStateCovariance_increment`: the variance of the difference of two noises.
* `ProbabilityTheory.tendsto_integral_softThreshold_increment`: the increments of the lasso
  iteration vanish in state evolution.
* `ProbabilityTheory.eventually_tendsto_measureReal_csAmp_increment`: the iterates of the lasso
  iteration on large random instances stop moving.

## References

* M. Bayati and A. Montanari, *The LASSO risk for Gaussian matrices*, IEEE Trans. Inform. Theory
  58 (2012), Lemma 4.3 and Lemma 5.7. Their proof computes a Jacobian at the fixed point and uses
  the monotonicity of Gaussian two-point probabilities (Lemma C.1); here the contraction of the
  stationary map for all correlations, from the Gaussian Poincaré inequality, replaces both.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Matrix TauCeti
open scoped NNReal

namespace ProbabilityTheory

/-- The law of two independent standard Gaussians. -/
local notation "𝐆" => Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)

section Covariance

variable {μx : Measure ℝ} [IsProbabilityMeasure μx] {η : ℕ → ℝ → ℝ} {L : ℕ → ℝ≥0} {R v α : ℝ}

/-- **The variance of the difference of two noises** is `α` times the mean squared difference of
the estimates which produce them. -/
theorem csStateCovariance_increment (hμx : ∀ᵐ x ∂μx, |x| ≤ R)
    (hη : ∀ t, LipschitzWith (L t) (η t)) (hv : 0 ≤ v) (hα : 0 ≤ α) (s t : ℕ) :
    csStateEvolution μx v α η (s + 1) - 2 * csStateCovariance μx v α η (s + 2) (t + 2) +
        csStateEvolution μx v α η (t + 1) =
      α * ∫ q, (η s (q.1 + q.2 0) - η t (q.1 + q.2 1)) ^ 2 ∂μx.prod
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
          !![csStateEvolution μx v α η s, csStateCovariance μx v α η (s + 1) (t + 1);
            csStateCovariance μx v α η (s + 1) (t + 1), csStateEvolution μx v α η t]) := by
  set c := csStateCovariance μx v α η (s + 1) (t + 1) with hc
  set Γ : Matrix (Fin 2) (Fin 2) ℝ :=
    !![csStateEvolution μx v α η s, c; c, csStateEvolution μx v α η t] with hΓ
  have hPSD : Γ.PosSemidef := by
    have h := posSemidef_of_csStateCovariance hμx hη hv hα ![s + 1, t + 1]
    convert h using 1
    ext i j
    fin_cases i <;> fin_cases j
    exacts [(csStateCovariance_self hμx hη hv hα s).symm, rfl,
      csStateCovariance_comm .., (csStateCovariance_self hμx hη hv hα t).symm]
  set m := μx.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) Γ) with hm
  set e0 := fun q : ℝ × EuclideanSpace ℝ (Fin 2) => η s (q.1 + q.2 0) - q.1
  set e1 := fun q : ℝ × EuclideanSpace ℝ (Fin 2) => η t (q.1 + q.2 1) - q.1
  have hx : MemLp (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => q.1) 2 m :=
    (MemLp.of_bound measurable_id.aestronglyMeasurable R hμx).comp_fst _
  have hmem (u : ℕ) (i : Fin 2) : MemLp (fun q => η u (q.1 + q.2 i) - q.1) 2 m := by
    have hz : MemLp (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => q.2 i) 2 m :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp'
        (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 Γ))).comp_snd μx)
    have h0 : LipschitzWith (L u) fun p => η u p - η u 0 :=
      LipschitzWith.of_dist_le_mul fun a b => by
        rw [dist_sub_right]
        exact (hη u).dist_le_mul a b
    refine (((h0.comp_memLp (by simp) (hx.add hz)).add (memLp_const (η u 0))).ae_eq
      (ae_of_all _ fun q => ?_)).sub hx
    simp
  have hdiag (u : ℕ) (i : Fin 2) (hi : Γ i i = csStateEvolution μx v α η u) :
      csStateEvolution μx v α η (u + 1) =
        v + α * ∫ q, (η u (q.1 + q.2 i) - q.1) * (η u (q.1 + q.2 i) - q.1) ∂m := by
    have hmeas := (hη u).continuous.measurable
    have h := integral_prod_multivariateGaussian_eval (μx := μx) hPSD i
      (F := fun p : ℝ × ℝ => (η u (p.1 + p.2) - p.1) * (η u (p.1 + p.2) - p.1)) (by fun_prop)
    rw [csStateEvolution_succ, h, hi]
    simp only [sq]
  have h01 : csStateCovariance μx v α η (s + 2) (t + 2) = v + α * ∫ q, e0 q * e1 q ∂m := by
    rw [csStateCovariance_succ_succ]
    simp only [csAmpError, ← hc, ← hΓ, ← hm, e0, e1]
  rw [hdiag s 0 rfl, hdiag t 1 rfl, h01]
  have i00 : Integrable (fun q => e0 q * e0 q) m := (hmem s 0).integrable_mul (hmem s 0)
  have i01 : Integrable (fun q => e0 q * e1 q) m := (hmem s 0).integrable_mul (hmem t 1)
  have i11 : Integrable (fun q => e1 q * e1 q) m := (hmem t 1).integrable_mul (hmem t 1)
  have hsq : ∫ q, (η s (q.1 + q.2 0) - η t (q.1 + q.2 1)) ^ 2 ∂m =
      ∫ q, e0 q * e0 q ∂m - 2 * ∫ q, e0 q * e1 q ∂m + ∫ q, e1 q * e1 q ∂m := by
    rw [← integral_const_mul, ← integral_sub i00 (i01.const_mul 2),
      ← integral_add (f := fun q => e0 q * e0 q - 2 * (e0 q * e1 q))
        (i00.sub (i01.const_mul 2)) i11]
    exact integral_congr_ae (ae_of_all _ fun q => by simp only [e0, e1]; ring)
  rw [hsq]
  ring

end Covariance

/-- Soft thresholding is Lipschitz in the point and in the threshold together. -/
private theorem abs_softThreshold_sub_softThreshold_le {l θ : ℝ} (hl : 0 ≤ l) (hθ : 0 ≤ θ)
    (s t : ℝ) : |softThreshold l s - softThreshold θ t| ≤ |s - t| + 2 * |l - θ| := by
  have h1 : |softThreshold l s - softThreshold l t| ≤ |s - t| := by
    simpa [Real.dist_eq] using (lipschitzWith_softThreshold hl).dist_le_mul s t
  have h2 : |softThreshold l t - softThreshold θ t| ≤ 2 * |l - θ| := by
    rw [softThreshold_eq_max_sub_max hl, softThreshold_eq_max_sub_max hθ]
    have a := abs_max_sub_max_le_abs (t - l) (t - θ) 0
    have b := abs_max_sub_max_le_abs (-t - l) (-t - θ) 0
    rw [show t - l - (t - θ) = -(l - θ) by ring, abs_neg] at a
    rw [show -t - l - (-t - θ) = -(l - θ) by ring, abs_neg] at b
    rw [abs_le] at a b ⊢
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  linarith [abs_sub_le (softThreshold l s) (softThreshold l t) (softThreshold θ t)]

/-- A weighted bound for a square of a sum. -/
private theorem sq_add_le_one_add_mul {κ x y : ℝ} (hκ : 0 < κ) :
    (x + y) ^ 2 ≤ (1 + κ) * x ^ 2 + (1 + κ⁻¹) * y ^ 2 := by
  have h : 0 ≤ κ⁻¹ * (κ * x - y) ^ 2 := by positivity
  have e : κ⁻¹ * (κ * x - y) ^ 2 = κ * x ^ 2 - 2 * x * y + κ⁻¹ * y ^ 2 := by
    field_simp
    ring
  nlinarith

/-- Replacing threshold and scales by their limits changes a soft thresholding increment by at
most the errors, linearly in the two Gaussians. -/
private theorem sq_softThreshold_increment_le_add {l0 l1 θ a b τ p q κ : ℝ} (hl0 : 0 ≤ l0)
    (hl1 : 0 ≤ l1) (hθ : 0 ≤ θ) (hp : |p| ≤ 1) (hq : |q| ≤ 1) (hκ : 0 < κ) (x u w : ℝ) :
    (softThreshold l1 (x + b * (p * u + q * w)) - softThreshold l0 (x + a * (p * u - q * w))) ^ 2 ≤
      (1 + κ) * (softThreshold θ (x + (τ * p * u + τ * q * w)) -
          softThreshold θ (x + (τ * p * u - τ * q * w))) ^ 2 +
        (1 + κ⁻¹) * (2 * |l1 - θ| + 2 * |l0 - θ| + |b - τ| + |a - τ|) ^ 2 *
          (1 + |u| + |w|) ^ 2 := by
  set D := softThreshold θ (x + (τ * p * u + τ * q * w)) -
    softThreshold θ (x + (τ * p * u - τ * q * w)) with hD
  set E := softThreshold l1 (x + b * (p * u + q * w)) -
    softThreshold l0 (x + a * (p * u - q * w)) - D with hE
  set ε := 2 * |l1 - θ| + 2 * |l0 - θ| + |b - τ| + |a - τ| with hε
  have hW (r : ℝ) (hr : |r| ≤ 1) : |p * u + r * w| ≤ |u| + |w| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_of_le_one_left (abs_nonneg _) hp
    · exact mul_le_of_le_one_left (abs_nonneg _) hr
  have hb (l c c' r : ℝ) (hl : 0 ≤ l) (hr : |r| ≤ 1) (hc : c' = τ * p * u + τ * r * w)
      (hcc : c = p * u + r * w) (d : ℝ) :
      |softThreshold l (x + d * c) - softThreshold θ (x + c')| ≤
        |d - τ| * (|u| + |w|) + 2 * |l - θ| := by
    refine (abs_softThreshold_sub_softThreshold_le hl hθ _ _).trans (add_le_add_left ?_ _)
    rw [show x + d * c - (x + c') = (d - τ) * (p * u + r * w) by rw [hc, hcc]; ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (hW r hr) (abs_nonneg _)
  have h1 := hb l1 _ _ q hl1 hq rfl rfl b
  have h0 := hb l0 (p * u - q * w) (τ * p * u - τ * q * w) (-q) hl0 (by rwa [abs_neg])
    (by ring) (by ring) a
  have hEle : |E| ≤ ε * (1 + |u| + |w|) := by
    have h : |E| ≤ (|b - τ| * (|u| + |w|) + 2 * |l1 - θ|) +
        (|a - τ| * (|u| + |w|) + 2 * |l0 - θ|) := by
      refine le_trans (le_of_eq (congrArg _ ?_)) ((abs_sub _ _).trans (add_le_add h1 h0))
      simp only [hE, hD]
      ring
    have hn : 0 ≤ |u| + |w| := by positivity
    refine h.trans ?_
    simp only [hε]
    nlinarith [abs_nonneg (l1 - θ), abs_nonneg (l0 - θ), abs_nonneg (b - τ), abs_nonneg (a - τ),
      mul_nonneg (abs_nonneg (l1 - θ)) hn, mul_nonneg (abs_nonneg (l0 - θ)) hn]
  have hE2 : E ^ 2 ≤ ε ^ 2 * (1 + |u| + |w|) ^ 2 := by
    rw [← mul_pow, ← sq_abs E]
    exact pow_le_pow_left₀ (abs_nonneg _) hEle 2
  have h := sq_add_le_one_add_mul (x := D) (y := E) hκ
  rw [show D + E = softThreshold l1 (x + b * (p * u + q * w)) -
    softThreshold l0 (x + a * (p * u - q * w)) by simp only [hE]; ring] at h
  refine h.trans (add_le_add_right ?_ _)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hE2 (by positivity)

/-- The integrable weight controlling the errors. -/
private theorem integrable_one_add_abs_add_abs_sq :
    Integrable (fun z : ℝ × ℝ => (1 + |z.1| + |z.2|) ^ 2) 𝐆 := by
  have h : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := IsGaussian.memLp_two_id
  have h1 : MemLp (fun z : ℝ × ℝ => |z.1|) 2 𝐆 := (h.comp_fst _).norm
  have h2 : MemLp (fun z : ℝ × ℝ => |z.2|) 2 𝐆 := (h.comp_snd _).norm
  exact (((memLp_const 1).add h1).add h2).integrable_sq

/-- The squared increment of soft thresholding between noises of scales `a` and `b` is at most
`(1 + κ)` times the stationary contraction bound, plus the errors. -/
private theorem integral_softThreshold_increment_le_add {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {l0 l1 θ a b τ p q κ : ℝ} (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hθ : 0 ≤ θ)
    (hpq : p ^ 2 + q ^ 2 = 1) (hκ : 0 < κ) :
    ∫ w, (softThreshold l1 (w.1 + b * (p * w.2.1 + q * w.2.2)) -
          softThreshold l0 (w.1 + a * (p * w.2.1 - q * w.2.2))) ^ 2 ∂μ.prod 𝐆 ≤
      (1 + κ) * (4 * (τ * q) ^ 2 * ∫ x, (gaussianReal 0 1).real {z | θ < |x + τ * z|} ∂μ) +
        (1 + κ⁻¹) * (2 * |l1 - θ| + 2 * |l0 - θ| + |b - τ| + |a - τ|) ^ 2 *
          ∫ z, (1 + |z.1| + |z.2|) ^ 2 ∂𝐆 := by
  have hp : |p| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg q])
  have hq : |q| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg p])
  set F := fun w : ℝ × (ℝ × ℝ) =>
    (softThreshold θ (w.1 + (τ * p * w.2.1 + τ * q * w.2.2)) -
      softThreshold θ (w.1 + (τ * p * w.2.1 - τ * q * w.2.2))) ^ 2 with hF
  have hlip := lipschitzWith_softThreshold hθ
  have hFm : Measurable F := by
    have := hlip.continuous.measurable
    fun_prop
  have hFi : Integrable F (μ.prod 𝐆) := by
    have h2 : Integrable (fun w : ℝ × (ℝ × ℝ) => (2 * τ * q * w.2.2) ^ 2) (μ.prod 𝐆) :=
      ((((IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).comp_snd (gaussianReal 0 1)).comp_snd
        μ).const_mul (2 * τ * q)).integrable_sq
    refine h2.mono' hFm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    have h := hlip.dist_le_mul (w.1 + (τ * p * w.2.1 + τ * q * w.2.2))
      (w.1 + (τ * p * w.2.1 - τ * q * w.2.2))
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
      show w.1 + (τ * p * w.2.1 + τ * q * w.2.2) - (w.1 + (τ * p * w.2.1 - τ * q * w.2.2)) =
        2 * τ * q * w.2.2 by ring] at h
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.2 h
  have hmain : ∫ w, F w ∂μ.prod 𝐆 ≤
      4 * (τ * q) ^ 2 * ∫ x, (gaussianReal 0 1).real {z | θ < |x + τ * z|} ∂μ := by
    have hP : Integrable (fun x => (gaussianReal 0 1).real {z | θ < |x + τ * z|}) μ := by
      refine Integrable.of_bound (measurable_measureReal_lt_abs_add (gaussianReal 0 1) θ
        measurable_id (measurable_const_mul τ)).aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    rw [integral_prod F hFi, ← integral_const_mul]
    refine integral_mono hFi.integral_prod_left (hP.const_mul _) fun x => ?_
    refine (integral_sq_softThreshold_increment_le hθ x (τ * p) (τ * q)).trans_eq ?_
    have hs : MeasurableSet {t : ℝ | θ < |x + t|} :=
      measurableSet_lt measurable_const (by fun_prop)
    have h := congrArg (fun m : Measure ℝ => m.real {t | θ < |x + t|})
      (map_mul_add_mul_prod_gaussianReal (a := τ * p) (b := τ * q) (c := τ)
        (show τ ^ 2 = (τ * p) ^ 2 + (τ * q) ^ 2 by linear_combination -τ ^ 2 * hpq))
    simp only [map_measureReal_apply (show Measurable fun z : ℝ × ℝ =>
      τ * p * z.1 + τ * q * z.2 by fun_prop) hs,
      map_measureReal_apply (measurable_const_mul τ) hs] at h
    exact congrArg _ h
  set ε := 2 * |l1 - θ| + 2 * |l0 - θ| + |b - τ| + |a - τ|
  have hW := (integrable_one_add_abs_add_abs_sq.comp_snd μ).const_mul ((1 + κ⁻¹) * ε ^ 2)
  refine (integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _)
    ((hFi.const_mul (1 + κ)).add hW) (ae_of_all _ fun w => ?_)).trans ?_
  · exact sq_softThreshold_increment_le_add hl0 hl1 hθ hp hq hκ w.1 w.2.1 w.2.2
  simp only [Pi.add_apply]
  rw [integral_add (hFi.const_mul _) hW, integral_const_mul, integral_const_mul,
    integral_fun_snd (fun z : ℝ × ℝ => (1 + |z.1| + |z.2|) ^ 2), probReal_univ, one_smul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hmain (by positivity)) _

/-- A centered Gaussian pair with variances `B`, `A` and covariance `c` is read on two independent
standard Gaussians in the form used by the contraction, with `c = √A √B (1 - 2 q²)`. -/
private theorem exists_measurePreserving_prod_gaussianReal {A B c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hPSD : (!![B, c; c, A]).PosSemidef) :
    ∃ p q : ℝ, p ^ 2 + q ^ 2 = 1 ∧ c = √A * √B * (1 - 2 * q ^ 2) ∧
      MeasurePreserving (fun z : ℝ × ℝ => !₂[√B * p * z.1 + √B * q * z.2,
        √A * p * z.1 + -(√A * q) * z.2]) 𝐆 (multivariateGaussian 0 !![B, c; c, A]) := by
  set a := √A with ha
  set b := √B with hb
  have ha2 : a ^ 2 = A := Real.sq_sqrt hA
  have hb2 : b ^ 2 = B := Real.sq_sqrt hB
  have hc2 : c ^ 2 ≤ (a * b) ^ 2 := by
    have h := hPSD.det_nonneg
    rw [det_fin_two_of] at h
    rw [mul_pow, ha2, hb2]
    nlinarith
  have hab : 0 ≤ a * b := by positivity
  have hcab : |c| ≤ a * b := abs_le_of_sq_le_sq hc2 hab
  set ρ := c / (a * b) with hρ
  have hρ1 : |ρ| ≤ 1 := by
    rw [hρ, abs_div, abs_of_nonneg hab]
    exact div_le_one_of_le₀ hcab hab
  have hρc : a * b * ρ = c := by
    rcases eq_or_ne (a * b) 0 with h0 | h0
    · rw [h0] at hcab
      rw [h0, zero_mul, abs_nonpos_iff.1 hcab]
    · exact mul_div_cancel₀ c h0
  rw [abs_le] at hρ1
  set p := √((1 + ρ) / 2) with hp
  set q := √((1 - ρ) / 2) with hq
  have hp2 : p ^ 2 = (1 + ρ) / 2 := Real.sq_sqrt (by linarith)
  have hq2 : q ^ 2 = (1 - ρ) / 2 := Real.sq_sqrt (by linarith)
  have hpq : p ^ 2 + q ^ 2 = 1 := by rw [hp2, hq2]; ring
  refine ⟨p, q, hpq, by linear_combination 2 * a * b * hq2 - hρc, by fun_prop, ?_⟩
  have hmap := map_prod_gaussianReal_linear_eq_multivariateGaussian (b * p) (b * q) (a * p)
    (-(a * q))
  have hmat : !![(b * p) ^ 2 + (b * q) ^ 2, b * p * (a * p) + b * q * -(a * q);
      b * p * (a * p) + b * q * -(a * q), (a * p) ^ 2 + (-(a * q)) ^ 2] = !![B, c; c, A] := by
    have h1 : (b * p) ^ 2 + (b * q) ^ 2 = B := by
      linear_combination b ^ 2 * hpq + hb2
    have h2 : b * p * (a * p) + b * q * -(a * q) = c := by
      linear_combination a * b * hp2 - a * b * hq2 + hρc
    have h3 : (a * p) ^ 2 + (-(a * q)) ^ 2 = A := by
      linear_combination a ^ 2 * hpq + ha2
    rw [h1, h2, h3]
  rwa [hmat] at hmap

/-- A two-time pair of state evolution, written through two independent standard Gaussians. -/
private theorem integral_prod_multivariateGaussian_sq_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {l0 l1 θ A B c τ κ : ℝ} (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hθ : 0 ≤ θ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hPSD : (!![B, c; c, A]).PosSemidef) (hκ : 0 < κ) :
    ∫ q, (softThreshold l1 (q.1 + q.2 0) - softThreshold l0 (q.1 + q.2 1)) ^ 2
        ∂μ.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) !![B, c; c, A]) ≤
      (1 + κ) * ((B - 2 * c + A + 4 * |τ ^ 2 - √A * √B|) *
          ∫ x, (gaussianReal 0 1).real {z | θ < |x + τ * z|} ∂μ) +
        (1 + κ⁻¹) * (2 * |l1 - θ| + 2 * |l0 - θ| + |√B - τ| + |√A - τ|) ^ 2 *
          ∫ z, (1 + |z.1| + |z.2|) ^ 2 ∂𝐆 := by
  obtain ⟨p, q, hpq, hc, hm⟩ := exists_measurePreserving_prod_gaussianReal hA hB hPSD
  set a := √A with ha
  set b := √B with hb
  have ha2 : a ^ 2 = A := Real.sq_sqrt hA
  have hb2 : b ^ 2 = B := Real.sq_sqrt hB
  have h := (MeasurePreserving.id μ).prod hm
  have hF : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
      (softThreshold l1 (q.1 + q.2 0) - softThreshold l0 (q.1 + q.2 1)) ^ 2 := by
    have h1 := (lipschitzWith_softThreshold hl1).continuous.measurable
    have h0 := (lipschitzWith_softThreshold hl0).continuous.measurable
    fun_prop
  have hint := integral_map (μ := μ.prod 𝐆) h.measurable.aemeasurable
    (f := fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
      (softThreshold l1 (q.1 + q.2 0) - softThreshold l0 (q.1 + q.2 1)) ^ 2)
    hF.aestronglyMeasurable
  rw [h.map_eq] at hint
  have e : ∫ q, (softThreshold l1 (q.1 + q.2 0) - softThreshold l0 (q.1 + q.2 1)) ^ 2
        ∂μ.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) !![B, c; c, A]) =
      ∫ w, (softThreshold l1 (w.1 + b * (p * w.2.1 + q * w.2.2)) -
          softThreshold l0 (w.1 + a * (p * w.2.1 - q * w.2.2))) ^ 2 ∂μ.prod 𝐆 := by
    refine hint.trans (integral_congr_ae (ae_of_all _ fun w => ?_))
    simp only [Prod.map_fst, Prod.map_snd, id_eq, cons_val_zero, cons_val_one, cons_val_fin_one]
    ring_nf
  rw [e]
  refine (integral_softThreshold_increment_le_add (τ := τ) hl0 hl1 hθ hpq hκ).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
      (integral_nonneg fun x => measureReal_nonneg)) (by linarith)) _)
  have hq1 : q ^ 2 ≤ 1 := by linarith [sq_nonneg p]
  have hy : B - 2 * c + A = (b - a) ^ 2 + 4 * (a * b) * q ^ 2 := by
    linear_combination -(hb2) - ha2 - 2 * hc
  have h4 : (τ ^ 2 - a * b) * q ^ 2 ≤ |τ ^ 2 - a * b| :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg q)).trans
      (mul_le_of_le_one_right (abs_nonneg _) hq1)
  rw [hy]
  nlinarith [sq_nonneg (b - a)]

/-- The errors made by replacing thresholds and scales by their limits vanish. -/
private theorem tendsto_errors_increment {T lam : ℕ → ℝ} {θ τ : ℝ} (hτ : 0 ≤ τ)
    (hlamθ : Tendsto lam atTop (𝓝 θ)) (hT : Tendsto T atTop (𝓝 (τ ^ 2))) :
    Tendsto (fun t => 4 * |τ ^ 2 - √(T t) * √(T (t + 1))|) atTop (𝓝 0) ∧
      Tendsto (fun t => 2 * |lam (t + 1) - θ| + 2 * |lam t - θ| + |√(T (t + 1)) - τ| +
        |√(T t) - τ|) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun t => √(T t)) atTop (𝓝 τ) := by
    simpa only [Real.sqrt_sq hτ] using hT.sqrt
  have hsqrt1 := hsqrt.comp (tendsto_add_atTop_nat 1)
  constructor
  · have h := ((tendsto_const_nhds (x := τ ^ 2)).sub (hsqrt.mul hsqrt1)).abs.const_mul 4
    rwa [show 4 * |τ ^ 2 - τ * τ| = 0 by rw [sq, sub_self, abs_zero, mul_zero]] at h
  have h1 := (hlamθ.comp (tendsto_add_atTop_nat 1)).sub_const θ |>.abs.const_mul 2
  have h2 := (hlamθ.sub_const θ).abs.const_mul 2
  simpa [Function.comp_def] using
    ((h1.add h2).add (hsqrt1.sub_const τ).abs).add (hsqrt.sub_const τ).abs

/-- If `y (t + 1) = α D t` and `D t` is at most `(1 + κ) P (y t + δ t)` up to a vanishing error,
with `α P < 1` and `κ = (1 - α P) / 2`, then `D` vanishes. -/
private theorem tendsto_zero_of_coupled_contraction {y D δ e : ℕ → ℝ} {α P κ : ℝ} (hα : 0 ≤ α)
    (hP : 0 ≤ P) (hcontr : α * P < 1) (hκ : κ = (1 - α * P) / 2) (hD : ∀ t, 0 ≤ D t)
    (hy : ∀ t, 0 ≤ y t) (hy1 : ∀ t, y (t + 1) = α * D t)
    (hbound : ∀ t, D t ≤ (1 + κ) * ((y t + δ t) * P) + e t) (hδ : Tendsto δ atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0)) : Tendsto D atTop (𝓝 0) := by
  have hr : 0 ≤ α * P := mul_nonneg hα hP
  have hκ0 : 0 ≤ κ := by rw [hκ]; linarith
  have hytend : Tendsto y atTop (𝓝 0) := by
    refine Real.tendsto_zero_of_le_mul_add (q := (1 + κ) * (α * P))
      (e := fun t => (1 + κ) * (α * P) * δ t + α * e t) hy (mul_nonneg (by linarith) hr) ?_
      (Eventually.of_forall fun t => ?_) ?_
    · rw [hκ]
      nlinarith [mul_pos (sub_pos.2 hcontr) (show 0 < 2 - α * P by linarith)]
    · rw [hy1]
      refine (mul_le_mul_of_nonneg_left (hbound t) hα).trans_eq ?_
      ring
    · simpa using (hδ.const_mul ((1 + κ) * (α * P))).add (he.const_mul α)
  refine squeeze_zero hD hbound ?_
  simpa using (((hytend.add hδ).mul_const P).const_mul (1 + κ)).add he

/-- **The increments of the lasso iteration vanish** (Bayati and Montanari, Lemma 4.3). Suppose
that the thresholds tend to `θ`, the variances of state evolution tend to `τ ^ 2`, and
`α 𝔼 P(θ < |X + τ Z|) < 1`, which holds at a calibrated threshold. Then the mean squared
difference of the estimates at two successive times tends to `0`. -/
theorem tendsto_integral_softThreshold_increment {μx : Measure ℝ} [IsProbabilityMeasure μx]
    {R v α θ τ : ℝ} {lam : ℕ → ℝ} (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hv : 0 ≤ v) (hα : 0 ≤ α)
    (hθ : 0 ≤ θ) (hτ : 0 ≤ τ) (hlam : ∀ t, 0 ≤ lam t) (hlamθ : Tendsto lam atTop (𝓝 θ))
    (hT : Tendsto (csStateEvolution μx v α fun t => softThreshold (lam t)) atTop (𝓝 (τ ^ 2)))
    (hcontr : α * ∫ x, (gaussianReal 0 1).real {z | θ < |x + τ * z|} ∂μx < 1) :
    Tendsto (fun t =>
      ∫ q, (softThreshold (lam (t + 1)) (q.1 + q.2 0) - softThreshold (lam t) (q.1 + q.2 1)) ^ 2
        ∂μx.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
          (letI η := fun t => softThreshold (lam t)
          !![csStateEvolution μx v α η (t + 1), csStateCovariance μx v α η (t + 2) (t + 1);
            csStateCovariance μx v α η (t + 2) (t + 1), csStateEvolution μx v α η t])))
      atTop (𝓝 0) := by
  set η := fun t => softThreshold (lam t) with hηdef
  set T := csStateEvolution μx v α η with hTdef
  set C := fun t => csStateCovariance μx v α η (t + 2) (t + 1) with hC
  set D := fun t => ∫ q, (softThreshold (lam (t + 1)) (q.1 + q.2 0) -
      softThreshold (lam t) (q.1 + q.2 1)) ^ 2 ∂μx.prod
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) !![T (t + 1), C t; C t, T t]) with hD
  set y := fun t => T (t + 1) - 2 * C t + T t with hy
  set P := ∫ x, (gaussianReal 0 1).real {z | θ < |x + τ * z|} ∂μx with hP
  set M := ∫ z, (1 + |z.1| + |z.2|) ^ 2 ∂𝐆 with hM
  have hη (t : ℕ) : LipschitzWith 1 (η t) := lipschitzWith_softThreshold (hlam t)
  have hT0 (t : ℕ) : 0 ≤ T t := csStateEvolution_nonneg μx hv hα η t
  have hy1 (t : ℕ) : y (t + 1) = α * D t :=
    csStateCovariance_increment hμx hη hv hα (t + 1) t
  have hD0 (t : ℕ) : 0 ≤ D t := integral_nonneg fun q => sq_nonneg _
  have hPSD (t : ℕ) : (!![T (t + 1), C t; C t, T t]).PosSemidef := by
    have h := posSemidef_of_csStateCovariance hμx hη hv hα ![t + 2, t + 1]
    convert h using 1
    ext i j
    fin_cases i <;> fin_cases j
    exacts [(csStateCovariance_self hμx hη hv hα (t + 1)).symm, rfl,
      csStateCovariance_comm .., (csStateCovariance_self hμx hη hv hα t).symm]
  have hy0 (t : ℕ) : 0 ≤ y t := by
    have h := (hPSD t).dotProduct_mulVec_nonneg ![1, -1]
    simp only [star_trivial, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val',
      cons_val_zero, cons_val_one, empty_val', cons_val_fin_one] at h
    simp only [hy]
    linarith
  have hP0 : 0 ≤ P := integral_nonneg fun x => measureReal_nonneg
  set κ := (1 - α * P) / 2 with hκdef
  have hκ : 0 < κ := by rw [hκdef]; linarith
  set δ := fun t => 4 * |τ ^ 2 - √(T t) * √(T (t + 1))| with hδ
  set ε := fun t => 2 * |lam (t + 1) - θ| + 2 * |lam t - θ| + |√(T (t + 1)) - τ| +
    |√(T t) - τ| with hε
  have hbound (t : ℕ) : D t ≤ (1 + κ) * ((y t + δ t) * P) + (1 + κ⁻¹) * ε t ^ 2 * M :=
    integral_prod_multivariateGaussian_sq_le (hlam t) (hlam (t + 1)) hθ (hT0 t) (hT0 (t + 1))
      (hPSD t) hκ
  obtain ⟨hδ0, hε0⟩ := tendsto_errors_increment hτ hlamθ hT
  have herr : Tendsto (fun t => (1 + κ⁻¹) * ε t ^ 2 * M) atTop (𝓝 0) := by
    simpa using ((hε0.pow 2).const_mul (1 + κ⁻¹)).mul_const M
  exact tendsto_zero_of_coupled_contraction (κ := κ) hα hP0 hcontr rfl hD0 hy0 hy1 hbound hδ0 herr

/-- **The lasso iteration stops moving** (Bayati and Montanari, Lemma 4.3). Under the hypotheses
of `tendsto_integral_softThreshold_increment` with positive noise, for every `ε > 0` and every
large enough time `t`, the probability that `d⁻¹ ‖x^(t+2) - x^(t+1)‖² ≥ ε` tends to `0` as the
size of the instance grows. -/
theorem eventually_tendsto_measureReal_csAmp_increment {μx μw : Measure ℝ}
    [IsProbabilityMeasure μx] [IsProbabilityMeasure μw] {α R θ τ : ℝ} (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R) (hw : 0 < ∫ x, x ^ 2 ∂μw)
    (hθ : 0 ≤ θ) (hτ : 0 ≤ τ) {lam : ℕ → ℝ} (hlam : ∀ t, 0 ≤ lam t)
    (hlamθ : Tendsto lam atTop (𝓝 θ))
    (hT : Tendsto (csStateEvolution μx (∫ x, x ^ 2 ∂μw) α fun t => softThreshold (lam t))
      atTop (𝓝 (τ ^ 2)))
    (hcontr : α * ∫ x, (gaussianReal 0 1).real {z | θ < |x + τ * z|} ∂μx < 1)
    {ε : ℝ} (hε : 0 < ε) :
    letI η := fun t => softThreshold (lam t)
    letI η' := fun t (x : ℝ) => if lam t < |x| then (1 : ℝ) else 0
    letI W := fun (N : ℕ) (ξ : EuclideanSpace ℝ (ι N × κ N)) =>
      Matrix.of fun i j => ξ (i, j) / √(Fintype.card (ι N))
    ∀ᶠ t in atTop, Tendsto (fun N => (((Measure.pi fun _ : ι N => μw).prod
        (Measure.pi fun _ : κ N => μx)).prod
          (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ε ≤ (Fintype.card (κ N) : ℝ)⁻¹ *
          ∑ j, ((csAmp (W N p.2) (W N p.2 *ᵥ p.1.2 + p.1.1) η η' (t + 2)).1 j -
            (csAmp (W N p.2) (W N p.2 *ᵥ p.1.2 + p.1.1) η η' (t + 1)).1 j) ^ 2}) atTop (𝓝 0) := by
  have h := tendsto_integral_softThreshold_increment hμx hw.le hα.le hθ hτ hlam hlamθ hT hcontr
  filter_upwards [h.eventually_lt_const (half_pos hε)] with t ht
  have hpos (u : ℕ) : 0 < csStateEvolution μx (∫ x, x ^ 2 ∂μw) α
      (fun t => softThreshold (lam t)) u :=
    hw.trans_le (le_csStateEvolution μx _ hα.le _ u)
  have hη (t : ℕ) : LipschitzWith 1 (softThreshold (lam t)) := lipschitzWith_softThreshold (hlam t)
  have hΓ : (Matrix.of fun a a' : Fin 2 => csStateCovariance μx (∫ x, x ^ 2 ∂μw) α
      (fun t => softThreshold (lam t)) (![t + 1, t] a + 1) (![t + 1, t] a' + 1)) =
      !![csStateEvolution μx (∫ x, x ^ 2 ∂μw) α (fun t => softThreshold (lam t)) (t + 1),
        csStateCovariance μx (∫ x, x ^ 2 ∂μw) α (fun t => softThreshold (lam t)) (t + 2) (t + 1);
        csStateCovariance μx (∫ x, x ^ 2 ∂μw) α (fun t => softThreshold (lam t)) (t + 2) (t + 1),
        csStateEvolution μx (∫ x, x ^ 2 ∂μw) α (fun t => softThreshold (lam t)) t] := by
    ext i j
    fin_cases i <;> fin_cases j
    exacts [csStateCovariance_self hμx hη hw.le hα.le (t + 1), rfl,
      csStateCovariance_comm .., csStateCovariance_self hμx hη hw.le hα.le t]
  have key := tendsto_measureReal_csAmp_increment_softThreshold hα hn hmn hμx hμw hlam (t + 1) t
    (fun u _ => hpos u) (half_pos hε)
  rw [hΓ] at key
  refine squeeze_zero (fun N => measureReal_nonneg) (fun N => measureReal_mono fun p hp => ?_) key
  rw [Set.mem_ofPred_eq] at hp ⊢
  refine le_trans ?_ (le_abs_self _)
  linarith

end ProbabilityTheory
