/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.LogSumExp
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry

/-!
# Sub-Gaussian log-sum-exp of sums of independent bounded coordinates

For i.i.d. bounded coordinates, a sum of single-coordinate functions is sub-Gaussian (Hoeffding),
and the expected log-sum-exp of finitely many such sums is bounded by the largest mean up to a
`log |κ| / t` term and a fluctuation term.

## Main results

* `ProbabilityTheory.hasSubgaussianMGF_sum_comp_pi`: Hoeffding for a sum over the coordinates of a
  product measure.
* `ProbabilityTheory.integral_log_sum_exp_sum_comp_le`: the expected log-sum-exp bound.
* `ProbabilityTheory.integrable_log_sum_exp_sum_comp`: integrability of that log-sum-exp.

## References

Krzakala and Zdeborová, *Statistical physics of inference*, Section 8.4.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal

namespace ProbabilityTheory

/-- **Sums of independent bounded coordinates are sub-Gaussian (Hoeffding).** -/
theorem hasSubgaussianMGF_sum_comp_pi {ι : Type*} [Fintype ι] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {ψ : ℝ → ℝ} (hψ : Measurable ψ) {lo hi : ℝ}
    (hb : ∀ᵐ x ∂μ, ψ x ∈ Icc lo hi) :
    HasSubgaussianMGF (fun x : ι → ℝ => ∑ i, ψ (x i) - Fintype.card ι * ∫ y, ψ y ∂μ)
      (Fintype.card ι * (‖hi - lo‖₊ / 2) ^ 2) (Measure.pi fun _ : ι => μ) := by
  set m := ∫ y, ψ y ∂μ with hm
  have hind := (iIndepFun_pi (μ := fun _ : ι => μ) (X := fun _ => ψ)
    (fun _ => hψ.aemeasurable)).comp (fun _ y => y - m) fun _ => by fun_prop
  have hmean (i : ι) : ∫ x, ψ (x i) ∂Measure.pi (fun _ : ι => μ) = m :=
    (measurePreserving_eval (fun _ : ι => μ) i).integral_comp_of_aestronglyMeasurable
      (g := ψ) hψ.aestronglyMeasurable
  have hsub (i : ι) : HasSubgaussianMGF (fun x : ι → ℝ => ψ (x i) - m)
      ((‖hi - lo‖₊ / 2) ^ 2) (Measure.pi fun _ : ι => μ) := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := Measure.pi fun _ : ι => μ)
      (X := fun x : ι → ℝ => ψ (x i)) (hψ.comp (measurable_pi_apply i)).aemeasurable
      ((measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae hb)
    simpa only [hmean i] using h
  have := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) hind
    (c := fun _ => (‖hi - lo‖₊ / 2) ^ 2) fun i _ => hsub i
  simpa [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this

/-- **Expected log-sum-exp of sums of bounded coordinates.** For finitely many bounded
single-coordinate functions `ψ b`, `∫ log ∑_b exp (∑_i ψ b (x i) + d b)` over the product measure
is at most the largest mean `B`, up to `log |κ| / t` and a Hoeffding fluctuation term. -/
theorem integral_log_sum_exp_sum_comp_le {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {ψ : κ → ℝ → ℝ} (hψ : ∀ b, Measurable (ψ b))
    {lo hi : ℝ} (hb : ∀ b, ∀ᵐ x ∂μ, ψ b x ∈ Icc lo hi) (d : κ → ℝ) {B : ℝ}
    (hB : ∀ b, Fintype.card ι * ∫ y, ψ b y ∂μ + d b ≤ B) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ x : ι → ℝ, Real.log (∑ b, Real.exp (∑ i, ψ b (x i) + d b)) ∂Measure.pi (fun _ : ι => μ) ≤
      B + (Real.log (Fintype.card κ) / t +
        ((Fintype.card ι : ℝ≥0) * (‖hi - lo‖₊ / 2) ^ 2 : ℝ≥0) * t / 2) := by
  have hint (b : κ) (i : ι) : Integrable (fun x : ι → ℝ => ψ b (x i))
      (Measure.pi fun _ : ι => μ) :=
    Integrable.of_mem_Icc lo hi ((hψ b).comp (measurable_pi_apply i)).aemeasurable
      ((measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae (hb b))
  have hmean (b : κ) : ∫ x : ι → ℝ, (∑ i, ψ b (x i) + d b) ∂Measure.pi (fun _ : ι => μ) =
      Fintype.card ι * ∫ y, ψ b y ∂μ + d b := by
    rw [integral_add (integrable_finsetSum _ fun i _ => hint b i) (integrable_const _),
      integral_finsetSum _ fun i _ => hint b i, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    congr 1
    rw [Finset.sum_congr rfl fun i _ =>
      (measurePreserving_eval (fun _ : ι => μ) i).integral_comp_of_aestronglyMeasurable
        (g := ψ b) (hψ b).aestronglyMeasurable]
    simp
  refine integral_log_sum_exp_le_of_hasSubgaussianMGF_sub_integral
    (Y := fun (b : κ) (x : ι → ℝ) => ∑ i, ψ b (x i) + d b) (fun b => ?_) (fun b => ?_) ht0 ht1
  · refine (hasSubgaussianMGF_sum_comp_pi μ (hψ b) (hb b)).congr (ae_of_all _ fun x => ?_)
    simp only [hmean b]
    ring
  · rw [hmean b]
    exact hB b

/-- The pointwise bound for `log ∑_b exp (a_b)` from `|a_b| ≤ C`. -/
private theorem abs_log_sum_exp_le {κ : Type*} [Fintype κ] [Nonempty κ] {a : κ → ℝ} {C : ℝ}
    (ha : ∀ b, |a b| ≤ C) : |Real.log (∑ b, Real.exp (a b))| ≤ |Real.log (Fintype.card κ)| + C := by
  have hpos : 0 < ∑ b, Real.exp (a b) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  obtain ⟨b₀⟩ := ‹Nonempty κ›
  rw [abs_le]
  constructor
  · have h0 : Real.exp (-C) ≤ ∑ b, Real.exp (a b) :=
      (Real.exp_le_exp.2 (abs_le.1 (ha b₀)).1).trans
        (Finset.single_le_sum (f := fun b => Real.exp (a b)) (fun b _ => (Real.exp_pos _).le)
          (Finset.mem_univ b₀))
    have hl := Real.log_le_log (Real.exp_pos _) h0
    rw [Real.log_exp] at hl
    linarith [abs_nonneg (Real.log (Fintype.card κ))]
  · have h1 : ∑ b, Real.exp (a b) ≤ (Fintype.card κ : ℝ) * Real.exp C := by
      calc _ ≤ ∑ _b : κ, Real.exp C :=
            Finset.sum_le_sum fun b _ => Real.exp_le_exp.2 (abs_le.1 (ha b)).2
        _ = _ := by simp
    have hl := Real.log_le_log hpos h1
    rw [Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Real.exp_pos _).ne',
      Real.log_exp] at hl
    linarith [le_abs_self (Real.log (Fintype.card κ))]

/-- **Integrability of the log-sum-exp of sums of bounded coordinates.** If each `ψ b` is bounded
by `M` almost everywhere, then `x ↦ log ∑_b exp (∑_i ψ b (x i) + d b)` is integrable for the
product measure. -/
theorem integrable_log_sum_exp_sum_comp {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {ψ : κ → ℝ → ℝ} (hψ : ∀ b, Measurable (ψ b))
    {M : ℝ} (hb : ∀ b, ∀ᵐ x ∂μ, |ψ b x| ≤ M) (d : κ → ℝ) :
    Integrable (fun x : ι → ℝ => Real.log (∑ b, Real.exp (∑ i, ψ b (x i) + d b)))
      (Measure.pi fun _ : ι => μ) := by
  have hae : ∀ᵐ x ∂Measure.pi (fun _ : ι => μ), ∀ b i, |ψ b (x i)| ≤ M := by
    simp only [ae_all_iff]
    exact fun b i => (measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae (hb b)
  have hm (b : κ) : Measurable fun x : ι → ℝ => ∑ i, ψ b (x i) + d b :=
    (Finset.measurable_sum Finset.univ fun i _ => (hψ b).comp (measurable_pi_apply i)).add
      measurable_const
  refine (integrable_const (|Real.log (Fintype.card κ)| + Fintype.card ι * M +
    ∑ b, |d b|)).mono' ?_ ?_
  · exact (Finset.measurable_sum Finset.univ fun b _ => (hm b).exp).log.aestronglyMeasurable
  · filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, add_assoc]
    refine abs_log_sum_exp_le (C := Fintype.card ι * M + ∑ b, |d b|) fun b => ?_
    refine (abs_add_le _ _).trans (add_le_add ?_ (Finset.single_le_sum
      (f := fun b' => |d b'|) (fun b' _ => abs_nonneg _) (Finset.mem_univ b)))
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => hx b i).trans_eq (by simp))

/-- **Expected log-sum-exp of sums of coordinates bounded in absolute value.** If `|ψ b| ≤ M`
almost everywhere, the Hoeffding fluctuation term of `integral_log_sum_exp_sum_comp_le` is
`|ι| M² t / 2`. -/
theorem integral_log_sum_exp_sum_comp_le_of_abs_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty κ] (μ : Measure ℝ) [IsProbabilityMeasure μ] {ψ : κ → ℝ → ℝ}
    (hψ : ∀ b, Measurable (ψ b)) {M : ℝ} (hb : ∀ b, ∀ᵐ x ∂μ, |ψ b x| ≤ M) (d : κ → ℝ) {B : ℝ}
    (hB : ∀ b, Fintype.card ι * ∫ y, ψ b y ∂μ + d b ≤ B) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ x : ι → ℝ, Real.log (∑ b, Real.exp (∑ i, ψ b (x i) + d b)) ∂Measure.pi (fun _ : ι => μ) ≤
      B + (Real.log (Fintype.card κ) / t + Fintype.card ι * M ^ 2 * t / 2) := by
  obtain ⟨b₀⟩ := ‹Nonempty κ›
  have hM0 : 0 ≤ M := by obtain ⟨x, hx⟩ := (hb b₀).exists; exact (abs_nonneg _).trans hx
  have h := integral_log_sum_exp_sum_comp_le (ι := ι) μ hψ (lo := -M) (hi := M)
    (fun b => (hb b).mono fun x hx => abs_le.1 hx) d hB ht0 ht1
  have hnn : (‖M - (-M)‖₊ / 2 : ℝ≥0) = M.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal M hM0, sub_neg_eq_add,
      ← two_mul, abs_of_nonneg (by positivity)]
    simp
  rw [hnn] at h
  have hreal : ((Fintype.card ι : ℝ≥0) * M.toNNReal ^ 2 : ℝ≥0) * t / 2 =
      Fintype.card ι * M ^ 2 * t / 2 := by
    push_cast
    rw [Real.coe_toNNReal M hM0]
  rwa [hreal] at h

end ProbabilityTheory
