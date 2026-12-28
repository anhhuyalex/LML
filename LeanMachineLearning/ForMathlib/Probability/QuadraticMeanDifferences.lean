/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import LeanMachineLearning.ForMathlib.Probability.Moments.EntropyExpBounds
import LeanMachineLearning.ForMathlib.Probability.OneSidedEfronStein
import TauCeti.MeasureTheory.Integral.Entropy.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.EntropyMethod.BoundedDifferences
import TauCeti.Probability.Concentration.EntropyMethod.Herbst

/-!
# Bounded differences in quadratic mean, with the optimal constant

Let `f` be a function on a finite product of probability spaces, and let `a i ≤ f ≤ b i`, where `a
i` and `b i` do not depend on the coordinate `i`. So `b i - a i` bounds the oscillation of `f` in
the coordinate `i`, at the given values of the other coordinates. McDiarmid's inequality uses the
sum of the squared suprema of these oscillations. Here only the supremum of the sum of their squares
enters, with the same constant `1 / 4`.

By the subadditivity of the entropy it is enough to bound the entropy of `exp f` in one coordinate,
which is `ProbabilityTheory.entropy_exp_le_of_mem_Icc`. Herbst's argument then gives the moment
generating function. `TauCeti.entropy_exp_le_integral_mul_of_sum_sq_le` is the one-sided version. It
needs only the lower bounds `a i`, has the constant `1 / 2` and controls only the upper tail.

## Main results

* `ProbabilityTheory.entropy_exp_pi_le_integral_of_mem_Icc`: if `∑ (b i - a i)² ≤ V`, then
  `Ent (exp f) ≤ E[V exp f] / 8`.
* `ProbabilityTheory.hasSubgaussianMGF_sub_integral_pi_of_mem_Icc`: if `∑ (b i - a i)² ≤ 4 v`, then
  `f` is sub-Gaussian about its mean with variance proxy `v`.

## References

* R. van Handel, *Probability in High Dimension*, Problem 3.13.
-/

open MeasureTheory Function Real Set
open scoped NNReal ENNReal

public section

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)] {f V : (∀ i, α i) → ℝ}
  {a b : ι → (∀ i, α i) → ℝ}

/-- One coordinate of the entropy bound: Hoeffding's lemma on the section. -/
private theorem lintegral_entropyAlong_exp_le (hf : Measurable f) {i : ι} {a b : (∀ i, α i) → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hai : ∀ x y, a (update x i y) = a x)
    (hbi : ∀ x y, b (update x i y) = b x) (h : ∀ᵐ x ∂Measure.pi P, f x ∈ Icc (a x) (b x)) :
    ∫⁻ x, ENNReal.ofReal (TauCeti.entropyAlong P (fun x ↦ exp (f x)) i x) ∂Measure.pi P ≤
      ∫⁻ x, ENNReal.ofReal ((b x - a x) ^ 2 / 8 * exp (f x)) ∂Measure.pi P := by
  have hm : Measurable fun x ↦ ENNReal.ofReal ((b x - a x) ^ 2 / 8 * exp (f x)) := by fun_prop
  rw [← TauCeti.lintegral_pi_update P hm i]
  refine lintegral_mono_ae ?_
  filter_upwards [TauCeti.ae_ae_pi_update P i h] with x hx
  simp only [hai, hbi] at hx ⊢
  have hfx : Measurable fun y ↦ f (update x i y) := hf.comp (measurable_update x)
  rw [TauCeti.entropyAlong_def]
  refine (ENNReal.ofReal_le_ofReal (entropy_exp_le_of_mem_Icc hfx.aemeasurable hx)).trans ?_
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal]
  · refine Integrable.const_mul (Integrable.of_bound hfx.exp.aestronglyMeasurable (exp (b x))
      (hx.mono fun y hy ↦ ?_)) _
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.2 hy.2
  · exact ae_of_all _ fun y ↦ by positivity

/-- **Modified logarithmic Sobolev inequality for two-sided differences.** On a finite product of
probability spaces, let `a i ≤ f ≤ b i` almost everywhere, where `a i` and `b i` do not depend on
the coordinate `i`, and let `∑ i, (b i - a i)² ≤ V`. Then `Ent (exp f) ≤ E[V exp f] / 8`. -/
theorem entropy_exp_pi_le_integral_of_mem_Icc (hf : Measurable f) (ha : ∀ i, Measurable (a i))
    (hb : ∀ i, Measurable (b i)) (hai : ∀ i x y, a i (update x i y) = a i x)
    (hbi : ∀ i x y, b i (update x i y) = b i x)
    (h : ∀ i, ∀ᵐ x ∂Measure.pi P, f x ∈ Icc (a i x) (b i x))
    (hV : ∀ᵐ x ∂Measure.pi P, ∑ i, (b i x - a i x) ^ 2 ≤ V x)
    (hfe : Integrable (fun x ↦ f x * exp (f x)) (Measure.pi P))
    (hVe : Integrable (fun x ↦ V x * exp (f x)) (Measure.pi P)) :
    (Measure.pi P).entropy (fun x ↦ exp (f x)) ≤ 1 / 8 * ∫ x, V x * exp (f x) ∂Measure.pi P := by
  have hV0 : 0 ≤ᵐ[Measure.pi P] fun x ↦ 1 / 8 * (V x * exp (f x)) := hV.mono fun x hx ↦
    mul_nonneg (by norm_num)
      (mul_nonneg ((Finset.sum_nonneg fun i _ ↦ sq_nonneg _).trans hx) (exp_pos _).le)
  rw [← integral_const_mul, ← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hV0),
    ofReal_integral_eq_lintegral_ofReal (hVe.const_mul _) hV0]
  refine (TauCeti.entropy_pi_le P (ae_of_all _ fun x ↦ (exp_pos _).le)
    hf.exp.aestronglyMeasurable (hfe.congr (ae_of_all _ fun x ↦ by simp only [log_exp, mul_comm]))
    ).trans ((Finset.sum_le_sum fun i _ ↦
      lintegral_entropyAlong_exp_le hf (ha i) (hb i) (hai i) (hbi i) (h i)).trans ?_)
  rw [← lintegral_finsetSum _ fun i _ ↦ by fun_prop]
  refine lintegral_mono_ae (hV.mono fun x hx ↦ ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity, ← Finset.sum_mul, ← Finset.sum_div]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [mul_le_mul_of_nonneg_right hx (exp_pos (f x)).le]

/-- Under a bound on the sum of the squared oscillations, `f` is square integrable. -/
private theorem memLp_two_of_sum_sq_sub_le (hf : Measurable f)
    (hai : ∀ i x y, a i (update x i y) = a i x)
    (h : ∀ i, ∀ᵐ x ∂Measure.pi P, f x ∈ Icc (a i x) (b i x)) {v : ℝ}
    (hv : ∀ᵐ x ∂Measure.pi P, ∑ i, (b i x - a i x) ^ 2 ≤ v) : MemLp f 2 (Measure.pi P) := by
  refine (memLp_and_variance_pi_le_integral_of_sum_sq_max_le (V := fun _ ↦ v) hf
    (integrable_const _) ?_).1
  filter_upwards [hv, ae_all_iff.2 h, ae_all_iff.2 fun i ↦ TauCeti.ae_ae_pi_update P i (h i)]
    with x hx h1 h2
  filter_upwards [ae_all_iff.2 fun i ↦
    (Measure.quasiMeasurePreserving_eval P i).ae (h2 i)] with y hy
  refine (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (le_max_right _ _) ?_ 2).trans hx
  have h3 := (hy i).1
  simp only [eval, hai] at h3
  exact max_le (by linarith [(h1 i).2]) (sub_nonneg.2 ((h1 i).1.trans (h1 i).2))

/-- The upper half of the sub-Gaussian bound. -/
private theorem hasSubgammaMGF_sub_integral_pi_of_mem_Icc (hf : Measurable f)
    (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    (hai : ∀ i x y, a i (update x i y) = a i x) (hbi : ∀ i x y, b i (update x i y) = b i x)
    (h : ∀ i, ∀ᵐ x ∂Measure.pi P, f x ∈ Icc (a i x) (b i x)) {v : ℝ≥0}
    (hv : ∀ᵐ x ∂Measure.pi P, ∑ i, (b i x - a i x) ^ 2 ≤ 4 * v) :
    TauCeti.HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi P) v 0 (Measure.pi P) := by
  have hfi := (memLp_two_of_sum_sq_sub_le hf hai h hv).integrable one_le_two
  -- The one-sided theorem with a larger constant gives the exponential moments.
  have hG := TauCeti.hasSubgammaMGF_of_sum_sq_le hfi ha hai
    ((ae_all_iff.2 h).mono fun x hx i ↦ (hx i).1) (v := 4 * v) (by
      filter_upwards [hv, ae_all_iff.2 h] with x hx h1
      push_cast
      exact (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (sub_nonneg.2 (h1 i).1)
        (sub_le_sub_right (h1 i).2 _) 2).trans hx)
  have hi (s : ℝ) (hs : 0 < s) : Integrable (fun x ↦ exp (s * f x)) (Measure.pi P) := by
    refine ((hG.integrable_exp_mul hs.le (by simp)).const_mul
      (exp (s * ∫ y, f y ∂Measure.pi P))).congr (ae_of_all _ fun x ↦ ?_)
    simp only [← exp_add]
    ring_nf
  refine TauCeti.hasSubgammaMGF_zero_of_entropy_le hfi hi fun s hs ↦ ?_
  have hs' : s ∈ interior (integrableExpSet f (Measure.pi P)) :=
    interior_mono (s := Ioi 0) (fun r hr ↦ hi r hr) (by rwa [isOpen_Ioi.interior_eq])
  have hfe : Integrable (fun x ↦ f x * exp (s * f x)) (Measure.pi P) := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet hs' 1
  refine (entropy_exp_pi_le_integral_of_mem_Icc (f := fun x ↦ s * f x)
    (a := fun i x ↦ s * a i x) (b := fun i x ↦ s * b i x) (V := fun _ ↦ s ^ 2 * (4 * v))
    (hf.const_mul s) (fun i ↦ (ha i).const_mul s) (fun i ↦ (hb i).const_mul s)
    (fun i x y ↦ by simp only [hai]) (fun i x y ↦ by simp only [hbi])
    (fun i ↦ (h i).mono fun x hx ↦ ⟨mul_le_mul_of_nonneg_left hx.1 hs.le,
      mul_le_mul_of_nonneg_left hx.2 hs.le⟩) (hv.mono fun x hx ↦ ?_)
    ((hfe.const_mul s).congr (ae_of_all _ fun x ↦ (mul_assoc _ _ _).symm))
    ((hi s hs).const_mul _)).trans_eq ?_
  · simp only [← mul_sub, mul_pow, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg s)
  · rw [integral_const_mul]
    ring

/-- **Bounded differences in quadratic mean.** On a finite product of probability spaces, let
`a i ≤ f ≤ b i` almost everywhere, where `a i` and `b i` do not depend on the coordinate `i`. If
`∑ i, (b i - a i)² ≤ 4 v` almost everywhere, then `f` is sub-Gaussian about its mean with variance
proxy `v`. McDiarmid's inequality is the case of constant oscillations `b i - a i`. -/
theorem hasSubgaussianMGF_sub_integral_pi_of_mem_Icc (hf : Measurable f)
    (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    (hai : ∀ i x y, a i (update x i y) = a i x) (hbi : ∀ i x y, b i (update x i y) = b i x)
    (h : ∀ i, ∀ᵐ x ∂Measure.pi P, f x ∈ Icc (a i x) (b i x)) {v : ℝ≥0}
    (hv : ∀ᵐ x ∂Measure.pi P, ∑ i, (b i x - a i x) ^ 2 ≤ 4 * v) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi P) v (Measure.pi P) := by
  refine TauCeti.hasSubgaussianMGF_iff_hasSubgammaMGF.2
    ⟨hasSubgammaMGF_sub_integral_pi_of_mem_Icc hf ha hb hai hbi h hv, ?_⟩
  have h2 := hasSubgammaMGF_sub_integral_pi_of_mem_Icc (f := fun x ↦ -f x)
    (a := fun i x ↦ -b i x) (b := fun i x ↦ -a i x) (v := v) hf.neg (fun i ↦ (hb i).neg)
    (fun i ↦ (ha i).neg) (fun i x y ↦ by simp only [hbi]) (fun i x y ↦ by simp only [hai])
    (fun i ↦ (h i).mono fun x hx ↦ ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩)
    (by simpa only [neg_sub_neg] using hv)
  convert h2 using 2 with x
  simp only [Pi.neg_apply, integral_neg]
  ring

end ProbabilityTheory
