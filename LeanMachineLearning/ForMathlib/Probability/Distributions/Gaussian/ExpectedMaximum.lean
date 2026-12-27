/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Maximum
import TauCeti.Probability.Distributions.Relations
import TauCeti.Probability.HasLaw

/-!
# Lower bounds for the expected maximum of independent variables

Let `X i`, `i ∈ ι`, be independent with the common law `μ`, and let `δ ≥ 0`. The maximum is larger
than `δ` with probability at least `1 - exp (-|ι| μ (δ, ∞))`, and it is always at least `X i` for a
fixed `i`. Hence `E max X ≥ δ (1 - exp (-|ι| μ (δ, ∞))) - ∫ x⁻ dμ`.

For standard Gaussian variables the choice `δ = √(log |ι|)` gives `E max X ≥ √(log |ι|) / 4`. The
best possible constant is smaller than `0.68`, because of the case `|ι| = 2`, in which the
expectation is `1 / √π`.

## Main results

* `ProbabilityTheory.iIndepFun.mul_one_sub_exp_sub_integral_negPart_le_integral_sup'`: the bound for
  a general law.
* `ProbabilityTheory.iIndepFun.sqrt_log_card_div_four_le_integral_sup'`: the Gaussian case.

## References

* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University, 2016,
  Lemma 6.4.
-/

open MeasureTheory Set
open Real (exp log)

public section

namespace ProbabilityTheory

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → ℝ}

/-- **The expected maximum of independent variables with a common law `μ`** (the proof of van
Handel, Lemma 6.4) is at least `δ (1 - exp (-|ι| μ (δ, ∞))) - ∫ x⁻ dμ`, for every `δ ≥ 0`. -/
theorem iIndepFun.mul_one_sub_exp_sub_integral_negPart_le_integral_sup' {μ : Measure ℝ}
    (hX : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) (hμ : Integrable id μ) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    δ * (1 - exp (-(Fintype.card ι * μ.real (Ioi δ)))) - ∫ x, x⁻ ∂μ ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω) ∂P := by
  have := hX.isProbabilityMeasure
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set M : Ω → ℝ := fun ω => Finset.univ.sup' Finset.univ_nonempty fun i => X i ω with hM
  have hint (i : ι) : Integrable (X i) P := (hlaw i).integrable hμ
  have hX₀ : Integrable (fun ω => (X i₀ ω)⁻) P := (hint i₀).neg_part
  have hMint : Integrable M P := integrable_finset_sup' _ fun i _ => hint i
  have hneg : ∫ ω, (X i₀ ω)⁻ ∂P = ∫ x, x⁻ ∂μ :=
    (hlaw i₀).integral_comp (f := fun x : ℝ => x⁻) (by fun_prop)
  have hset : NullMeasurableSet {ω | M ω ≤ δ} P :=
    nullMeasurableSet_le hMint.aemeasurable aemeasurable_const
  have hle (ω : Ω) : {ω | M ω ≤ δ}ᶜ.indicator (fun _ => δ) ω - (X i₀ ω)⁻ ≤ M ω := by
    have h1 : X i₀ ω ≤ M ω := Finset.le_sup' (fun i => X i ω) (Finset.mem_univ i₀)
    have h2 := negPart_nonneg (X i₀ ω)
    have h3 := neg_le_negPart (X i₀ ω)
    by_cases h : M ω ≤ δ
    · simp only [mem_compl_iff, mem_ofPred_eq, h, not_true_eq_false, not_false_eq_true,
        indicator_of_notMem]
      linarith
    · rw [indicator_of_mem (show ω ∈ {ω | M ω ≤ δ}ᶜ from h)]
      linarith [not_le.1 h]
  have hind : Integrable ({ω | M ω ≤ δ}ᶜ.indicator fun _ => δ) P :=
    (integrable_const δ).indicator₀ hset.compl
  calc _ ≤ δ * P.real {ω | M ω ≤ δ}ᶜ - ∫ ω, (X i₀ ω)⁻ ∂P := by
        rw [hneg, probReal_compl_eq_one_sub₀ hset]
        gcongr
        exact hX.measureReal_setOf_max_le_iid_le_exp hlaw δ
    _ = ∫ ω, ({ω | M ω ≤ δ}ᶜ.indicator (fun _ => δ) ω - (X i₀ ω)⁻) ∂P := by
        rw [integral_sub hind hX₀, integral_indicator₀ hset.compl]
        simp [mul_comm]
    _ ≤ _ := integral_mono (hind.sub hX₀) hMint hle

/-- The mean negative part of a standard Gaussian variable is the density at `0`. -/
theorem integral_negPart_gaussianReal : ∫ x, x⁻ ∂(gaussianReal 0 1) = gaussianPDFReal 0 1 0 := by
  have h1 : ∫ x : ℝ, x⁺ ∂(gaussianReal 0 1) = gaussianPDFReal 0 1 0 := by
    rw [← setIntegral_Ici_id_gaussianReal, ← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : 0 ≤ x
    · simp [hx]
    · simp [hx, (not_le.1 hx).le]
  have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) := IsGaussian.integrable_id
  have hp : Integrable (fun x : ℝ => x⁺) (gaussianReal 0 1) := hid.pos_part
  have hn : Integrable (fun x : ℝ => x⁻) (gaussianReal 0 1) := hid.neg_part
  have h2 : ∫ x : ℝ, (x⁺ - x⁻) ∂(gaussianReal 0 1) = 0 := by
    simp [posPart_sub_negPart]
  rw [integral_sub hp hn, h1] at h2
  linarith

/-- For `l ≥ 9 / 4`, a standard Gaussian variable is larger than `l` with probability at least
`(9 / 10) exp (-l²)`. -/
private lemma nine_div_ten_le_exp_sq_mul {l : ℝ} (hl : 9 / 4 ≤ l) :
    9 / 10 ≤ exp (l ^ 2) * (gaussianReal 0 1).real (Ici l) := by
  have hπ : √(2 * Real.pi) ≤ 251 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [Real.pi_lt_d2]
  have hpdf : exp (l ^ 2 / 2) ≤ 251 / 100 * (exp (l ^ 2) * gaussianPDFReal 0 1 l) := by
    have h : exp (l ^ 2) * gaussianPDFReal 0 1 l = (√(2 * Real.pi))⁻¹ * exp (l ^ 2 / 2) := by
      rw [gaussianPDFReal, mul_left_comm, ← Real.exp_add]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      ring_nf
    rw [h, ← mul_assoc]
    refine le_mul_of_one_le_left (Real.exp_pos _).le ?_
    rwa [← div_eq_mul_inv, one_le_div (Real.sqrt_pos.2 Real.two_pi_pos)]
  have hmills := mul_le_mul_of_nonneg_left (mul_gaussianPDFReal_le_one_add_sq_mul l)
    (Real.exp_pos (l ^ 2)).le
  have hquad := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ l ^ 2 / 2)
  have hl2 : 81 / 16 ≤ l ^ 2 := by nlinarith
  have hpoly : 251 / 100 * (9 / 10) * (1 + l ^ 2) ≤ l * (1 + l ^ 2 / 2 + (l ^ 2 / 2) ^ 2 / 2) := by
    have h : 251 / 100 * (9 / 10) * (1 + l ^ 2) ≤
        9 / 4 * (1 + l ^ 2 / 2 + (l ^ 2 / 2) ^ 2 / 2) := by nlinarith
    exact h.trans (by gcongr)
  have h1 := hpoly.trans ((mul_le_mul_of_nonneg_left hquad (by linarith)).trans
    (mul_le_mul_of_nonneg_left hpdf (by linarith : 0 ≤ l)))
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 251 / 100 * (1 + l ^ 2))
  linarith

/-- The expected maximum of two or more independent standard Gaussian variables is at least
`1 / √π`: Tau Ceti's bound, for variables on any probability space. -/
private lemma iIndepFun.inv_sqrt_pi_le_integral_sup' [Nontrivial ι] (hX : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) :
    (√Real.pi)⁻¹ ≤ ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω) ∂P := by
  have h := TauCeti.Probability.inv_sqrt_pi_le_integral_sup'_stdGaussian (ι := ι)
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop)
    (Continuous.aestronglyMeasurable (by fun_prop))] at h
  have h2 : HasLaw (fun ω i => X i ω) (Measure.pi fun _ : ι => gaussianReal 0 1) P :=
    TauCeti.Probability.hasLaw_pi_iff.2 ⟨hX, hlaw⟩
  exact h.trans_eq (h2.integral_comp
    (f := fun x : ι → ℝ => Finset.univ.sup' Finset.univ_nonempty fun i => x i)
    (Continuous.aestronglyMeasurable (by fun_prop))).symm

/-- **The expected maximum of independent standard Gaussian variables** (van Handel, Lemma 6.4) is
at least `√(log |ι|) / 4`. Tau Ceti's `sqrt_log_card_div_le_integral_sup'_stdGaussian` has `1 / 110`
in place of `1 / 4`. -/
theorem iIndepFun.sqrt_log_card_div_four_le_integral_sup' (hX : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) :
    √(log (Fintype.card ι)) / 4 ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω) ∂P := by
  have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) := IsGaussian.integrable_id
  rcases subsingleton_or_nontrivial ι with hι | hι
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hcard : Fintype.card ι = 1 := Fintype.card_eq_one_iff_nonempty_unique.2
      ⟨⟨⟨i₀⟩, fun i => Subsingleton.elim _ _⟩⟩
    have h0 : ∫ ω, X i₀ ω ∂P = 0 := by simpa using (hlaw i₀).integral_eq
    have hM (ω : Ω) : Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω) = X i₀ ω :=
      le_antisymm (Finset.sup'_le _ _ fun i _ => (congrArg (X · ω) (Subsingleton.elim i i₀)).le)
        (Finset.le_sup' (fun i => X i ω) (Finset.mem_univ i₀))
    simp [hcard, hM, h0]
  set l := √(log (Fintype.card ι)) with hl
  have hcard0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rcases le_total l (9 / 4) with h | h
  · refine le_trans ?_ (hX.inv_sqrt_pi_le_integral_sup' hlaw)
    have h1 : √Real.pi ≤ 16 / 9 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith [Real.pi_lt_d2]
    calc l / 4 ≤ (16 / 9)⁻¹ := by linarith
      _ ≤ _ := inv_anti₀ (Real.sqrt_pos.2 Real.pi_pos) h1
  have hsq : exp (l ^ 2) = Fintype.card ι := by
    rw [hl, Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)),
      Real.exp_log hcard0]
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have htail := nine_div_ten_le_exp_sq_mul h
  rw [hsq, ← measureReal_congr Ioi_ae_eq_Ici] at htail
  have hmain := hX.mul_one_sub_exp_sub_integral_negPart_le_integral_sup' hlaw hid
    (Real.sqrt_nonneg _ : 0 ≤ l)
  have hexp : exp (-(Fintype.card ι * (gaussianReal 0 1).real (Ioi l))) ≤ 10 / 19 := by
    refine (Real.exp_le_exp.2 (neg_le_neg htail)).trans ?_
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (9 / 10 : ℝ)]
  have hpdf : gaussianPDFReal 0 1 0 ≤ 2 / 5 := by
    have h1 : 5 / 2 ≤ √(2 * Real.pi) := Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_d2])
    simpa [gaussianPDFReal] using inv_anti₀ (by norm_num) h1
  rw [integral_negPart_gaussianReal] at hmain
  nlinarith [mul_le_mul_of_nonneg_left hexp (by linarith : 0 ≤ l)]

end ProbabilityTheory
