/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.WeightedExpTsum
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FullTreeDisorder
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TsumNonneg
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianExp
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum

/-!
# Summability of the leaf weights on the full tree

The partition function of the enriched model with a full cascade is the series
`∑_α v_α ∑_σ exp (fullLeafEnergy … (σ, α))` over all leaves `α : Fin r → ℕ`. The fields at different
leaves have variances with a common bound, so the exponential moments have a common bound and the
series converges for almost every disorder.

* `SpinGlasses.fullLeafEnergy_le`: the energy with `n` patterns is at most a constant plus the
  Gaussian field;
* `SpinGlasses.ae_forall_summable_mul_exp_fullLeafEnergy`: for summable weights, the
  series over configurations and leaves converges for almost every Gaussian disorder, for all
  pattern sequences and all numbers of patterns at once;
* `SpinGlasses.integrable_fullCascade_leafWeights`: integrability of the terms and of the logarithm
  of one term, the hypotheses of the limit theorems for `log ∑'`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

variable {r N : ℕ} {𝒳 : Type*}

/-- **The energy with `n` patterns is at most a constant plus the Gaussian field** when `f ≤ C`
and the weights `m₀` of the spin configurations are probabilities. -/
theorem fullLeafEnergy_le {f : (Fin N → ℤˣ) → 𝒳 → ℝ} {C : ℝ} (hC : ∀ σ y, f σ y ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ} (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) (h : Fin (r + 1) → ℝ)
    (b u : ℕ × ℕ → ℝ) (n : ℕ)
    (ω : (FullFieldDisorder r N × FullPerturbDisorder r N) × (ℕ → 𝒳))
    (x : (Fin N → ℤˣ) × (Fin r → ℕ)) :
    fullLeafEnergy f m₀ h b u n ω x ≤
      -(N * h (Fin.last r) / 2) + n * C + fullRandomField h b u ω.1 x := by
  have hs := Finset.sum_le_card_nsmul (range n) (fun j => f x.1 (ω.2 j)) C fun j _ => hC _ _
  rw [Finset.card_range, nsmul_eq_mul] at hs
  have hlog : Real.log (m₀ x.1) ≤ 0 := Real.log_nonpos (hm₀.1 _).le
    ((Finset.single_le_sum (fun σ _ => (hm₀.1 σ).le) (Finset.mem_univ x.1)).trans_eq hm₀.2)
  rw [fullLeafEnergy]
  linarith only [hs, hlog]

/-- The exponential of the full-tree field is integrable, and its mean has a bound that does not
depend on the configuration and the leaf. -/
theorem integrable_exp_fullRandomField_and_integral_le (hN : N ≠ 0) {h : Fin (r + 1) → ℝ}
    (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {K : ℝ} (hu : ∀ p, |u p| ≤ K) (x : (Fin N → ℤˣ) × (Fin r → ℕ)) :
    Integrable (fun ω => Real.exp (fullRandomField h b u ω x)) fullDisorderLaw[r, N] ∧
    ∫ ω, Real.exp (fullRandomField h b u ω x) ∂fullDisorderLaw[r, N] ≤
      Real.exp (√(N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2) +
        (N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2) / 2) := by
  obtain ⟨hG, -, hV⟩ := hasGaussianLaw_fullRandomField hN h0 hm hb hb0 hu x
  exact ⟨by simpa using hG.integrable_exp_mul_gaussianReal 1, hG.integral_exp_le hV⟩

/-- **Almost sure convergence of the full-tree partition function**: for summable nonnegative leaf
weights `v` and `f ≤ C`, for almost every Gaussian disorder the series
`∑_{(σ, α)} v_α exp (fullLeafEnergy … (σ, α))` converges for every number `n` and every sequence of
patterns. -/
theorem ae_forall_summable_mul_exp_fullLeafEnergy (hN : N ≠ 0)
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} {C : ℝ} (hC : ∀ σ y, f σ y ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ} (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {v : (Fin r → ℕ) → ℝ} (hv0 : ∀ α, 0 ≤ v α) (hv : Summable v) :
    ∀ᵐ ω₁ ∂fullDisorderLaw[r, N], ∀ (n : ℕ) (g : ℕ → 𝒳),
      Summable fun x : (Fin N → ℤˣ) × (Fin r → ℕ) =>
        v x.2 * Real.exp (fullLeafEnergy f m₀ h b u n (ω₁, g) x) := by
  have hexp := integrable_exp_fullRandomField_and_integral_le hN h0 hm hb hb0 hu
  have hvs : Summable fun x : (Fin N → ℤˣ) × (Fin r → ℕ) => ‖v x.2‖ := by
    refine (summable_prod_of_nonneg fun _ => norm_nonneg _).2
      ⟨fun _ => hv.norm, (hasSum_fintype _).summable⟩
  have hsum := ae_summable_norm_of_summable_integral_norm
    (fun x => (hexp x).1.smul (v x.2)) (summable_integral_norm_smul_of_integral_norm_le hvs
      fun x => by simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using (hexp x).2)
  filter_upwards [hsum] with ω₁ hω₁ n g
  refine .of_nonneg_of_le (fun x => mul_nonneg (hv0 _) (Real.exp_pos _).le) (fun x => ?_)
    (hω₁.of_norm.mul_left (Real.exp (-(N * h (Fin.last r) / 2) + n * C)))
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (fullLeafEnergy_le hC hm₀ h b u n (ω₁, g) x))
    (hv0 _)

variable [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]

/-- The Boltzmann weight of a configuration and a leaf is integrable, and its mean has a bound that
does not depend on the configuration and the leaf. -/
theorem integrable_exp_fullLeafEnergy_and_integral_le (hN : N ≠ 0)
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (n : ℕ) (x : (Fin N → ℤˣ) × (Fin r → ℕ)) :
    Integrable (fun ω => Real.exp (fullLeafEnergy f m₀ h b u n ω x)) fullEnrichedLaw[r, N, ρ] ∧
    ∫ ω, Real.exp (fullLeafEnergy f m₀ h b u n ω x) ∂fullEnrichedLaw[r, N, ρ] ≤
      Real.exp (-(N * h (Fin.last r) / 2) + n * (C : ℝ)) *
        Real.exp (√(N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2) +
          (N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2) / 2) := by
  obtain ⟨hint, hle⟩ := integrable_exp_fullRandomField_and_integral_le hN h0 hm hb hb0 hu x
  have hdom := (hint.comp_fst patternSeqLaw[ρ]).const_mul
    (Real.exp (-(N * h (Fin.last r) / 2) + n * (C : ℝ)))
  have hE : ∀ ω, Real.exp (fullLeafEnergy f m₀ h b u n ω x) ≤
      Real.exp (-(N * h (Fin.last r) / 2) + n * (C : ℝ)) *
        Real.exp (fullRandomField h b u ω.1 x) := fun ω => by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (fullLeafEnergy_le (fun σ y => (le_abs_self _).trans (hC σ y)) hm₀ ..)
  have hi : Integrable (fun ω => Real.exp (fullLeafEnergy f m₀ h b u n ω x))
      fullEnrichedLaw[r, N, ρ] :=
    hdom.mono' (Real.measurable_exp.comp (measurable_fullLeafEnergy hf m₀ h b u n x)
      ).aestronglyMeasurable (ae_of_all _ fun ω =>
        (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le (hE ω))
  refine ⟨hi, (integral_mono hi hdom hE).trans ?_⟩
  rw [integral_const_mul, integral_fun_fst (fun ω => Real.exp (fullRandomField h b u ω x)),
    probReal_univ, one_smul]
  exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/-- **Integrability of the full-cascade leaf weights** `v_α ∑_σ exp (fullLeafEnergy … (σ, α))` with
`n` patterns: each weight is integrable, their means are summable, and the logarithm of the weight
of the leaf `0` is integrable. -/
theorem integrable_fullCascade_leafWeights
    (hN : N ≠ 0) {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0}
    (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞} (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α))
    (hsum : HasSum (fun α : Fin r → ℕ => cascadeWeight(r, u_c; α)) 1) (n : ℕ) :
    (∀ α : Fin r → ℕ, Integrable (fun ω => cascadeWeight(r, u_c; α) *
      ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u n ω (σ, α))) fullEnrichedLaw[r, N, ρ]) ∧
    Summable (fun α : Fin r → ℕ => ∫ ω, cascadeWeight(r, u_c; α) *
      ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u n ω (σ, α)) ∂fullEnrichedLaw[r, N, ρ]) ∧
    Integrable (fun ω => Real.log (cascadeWeight(r, u_c; fun _ => 0) *
      ∑ σ : Fin N → ℤˣ, Real.exp (fullLeafEnergy f m₀ h b u n ω (σ, fun _ => 0))))
      fullEnrichedLaw[r, N, ρ] := by
  refine integrable_and_summable_integral_mul_sum_exp (P := fullEnrichedLaw[r, N, ρ])
    (H := fun α σ ω => fullLeafEnergy f m₀ h b u n ω (σ, α))
    (fun α σ => (integrable_exp_fullLeafEnergy_and_integral_le hN hf hC hm₀ h0 hm hb hb0 hu n _).1)
    (fun α σ => (integrable_exp_fullLeafEnergy_and_integral_le hN hf hC hm₀ h0 hm hb hb0 hu n _).2)
    (fun α => (hpos α).le) hsum.summable (hpos _) fun σ => ?_
  refine ((integrable_const _).add ((hasGaussianLaw_fullRandomField hN h0 hm hb hb0 hu
    (σ, fun _ => 0)).1.integrable.comp_fst _)).add (Integrable.of_bound
      (Measurable.aestronglyMeasurable (by fun_prop)) (n * (C : ℝ)) (ae_of_all _ fun ω => ?_))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (C : ℝ) fun j _ =>
    hC _ _).trans_eq ?_)
  rw [Finset.card_range, nsmul_eq_mul]

end SpinGlasses
