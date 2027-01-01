/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.Entropy
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.ModifiedLogSobolev
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Group.Convolution.Nat
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.SizeBias

/-!
# Scaled Fisher information and the relative entropy from a Poisson law

Let `P` be a probability measure on `ℕ` with the masses `p k` and a finite mean `m`. Its score is
`s k = (k + 1) p (k + 1) / p k - m`.
It is `0` for the Poisson law with the mean `m`. We prove two inequalities.

* The relative entropy of `P` from the Poisson law with the same mean is at most `𝔼 s² / m`.
* The second moment of the score is subadditive under convolution: `J(P ∗ Q) ≤ J(P) + J(Q)` for
  `J(P) = 𝔼 s²`. The score of `P ∗ Q` is the conditional mean of the sum of the two scores, given
  the sum of the two variables.

So the relative entropy of a sum of independent variables `X i` from the Poisson law with the same
mean is at most `(∑ i, J(X i)) / ∑ i, 𝔼 X i`. The scaled Fisher information of I. Kontoyiannis,
P. Harremoës and O. Johnson is `K = J / m`. The function `J` is easier to use, because its
subadditivity has no weights.

Both inequalities need that the support has no gaps: `p k = 0` implies `p (k + 1) = 0`. If
`p k = 0 < p (k + 1)`, the score does not see the mass at `k + 1`, and the first inequality fails.

## Main definitions

* `ProbabilityTheory.poissonScore`: the score.

## Main results

* `ProbabilityTheory.klDiv_poissonMeasure_le`: the bound for the relative entropy.
* `ProbabilityTheory.lintegral_poissonScore_sq_conv_le`: the subadditivity for two laws.
* `ProbabilityTheory.klDiv_map_sum_poissonMeasure_le`: the bound for a sum of independent variables.

The sum of independent Bernoulli variables and a counterexample for a law with a gap are in the file
`EntropicRareEvents`.

## References

* I. Kontoyiannis, P. Harremoës and O. Johnson, *Entropy and the law of small numbers*, IEEE
  Transactions on Information Theory 51 (2005), 466–472.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 6.13.
-/

public section

open MeasureTheory Real TauCeti.Probability InformationTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-- The score of a law `P` on `ℕ` relative to the Poisson law with the same mean `m`:
`(k + 1) P {k + 1} / P {k} - m`. -/
noncomputable def poissonScore (P : Measure ℕ) (k : ℕ) : ℝ :=
  (k + 1) * P.real {k + 1} / P.real {k} - ∫ j, (j : ℝ) ∂P

theorem poissonScore_def (P : Measure ℕ) (k : ℕ) :
    poissonScore P k = (k + 1) * P.real {k + 1} / P.real {k} - ∫ j, (j : ℝ) ∂P := (rfl)

variable {P Q : Measure ℕ}

/-- If the support has no gaps, the score determines the mass at the next point. -/
private theorem poissonScore_add_mul (hP : ∀ k, P.real {k} = 0 → P.real {k + 1} = 0) (k : ℕ) :
    (poissonScore P k + ∫ j, (j : ℝ) ∂P) * P.real {k} = (k + 1) * P.real {k + 1} := by
  rw [poissonScore_def, sub_add_cancel]
  rcases eq_or_ne (P.real {k}) 0 with h | h
  · rw [h, hP k h]; simp
  · exact div_mul_cancel₀ _ h

/-- **The mean of the score is `0`.** -/
theorem integral_poissonScore [IsProbabilityMeasure P]
    (hP : ∀ k, P.real {k} = 0 → P.real {k + 1} = 0) (hm : Integrable (fun k : ℕ ↦ (k : ℝ)) P)
    (hs : Integrable (poissonScore P) P) : ∫ k, poissonScore P k ∂P = 0 := by
  have h1 : Summable fun k : ℕ ↦ P.real {k} • (k : ℝ) := by
    simpa [smul_eq_mul] using summable_measureReal_mul_norm_of_integrable hm
  have h2 := integral_countable (hs.add (integrable_const (∫ j, (j : ℝ) ∂P)))
  simp only [Pi.add_apply, smul_eq_mul, mul_comm (P.real _), poissonScore_add_mul hP] at h2
  have h3 := h1.tsum_eq_zero_add
  rw [← integral_countable hm] at h3
  simp only [smul_eq_mul, Nat.cast_zero, Nat.cast_add, Nat.cast_one, mul_comm (P.real _),
    zero_mul, zero_add] at h3
  rw [← h3, integral_add hs (integrable_const _), integral_const] at h2
  simp only [probReal_univ, one_smul] at h2
  linarith

section Convolution

/-- The mean of a convolution of two laws on `ℕ`. -/
private theorem integrable_and_integral_natCast_conv [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hmP : Integrable (fun k : ℕ ↦ (k : ℝ)) P)
    (hmQ : Integrable (fun k : ℕ ↦ (k : ℝ)) Q) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (P ∗ Q) ∧
      ∫ k, (k : ℝ) ∂(P ∗ Q) = ∫ k, (k : ℝ) ∂P + ∫ k, (k : ℝ) ∂Q := by
  have h := (hmP.comp_fst Q).add (hmQ.comp_snd P)
  have he : ((fun k : ℕ ↦ (k : ℝ)) ∘ fun z : ℕ × ℕ ↦ z.1 + z.2) =
      (fun z ↦ (z.1 : ℝ)) + fun z ↦ (z.2 : ℝ) := by ext z; simp
  refine ⟨?_, ?_⟩
  · rw [Measure.conv, integrable_map_measure .of_discrete (by fun_prop), he]
    exact h
  · rw [Measure.conv, integral_map (by fun_prop) .of_discrete]
    simp only [Nat.cast_add]
    rw [integral_add (hmP.comp_fst Q) (hmQ.comp_snd P), integral_fun_fst (fun k : ℕ ↦ (k : ℝ)),
      integral_fun_snd (fun k : ℕ ↦ (k : ℝ))]
    simp only [probReal_univ, one_smul]

private theorem conv_real_singleton_eq_sum_antidiagonal [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (n : ℕ) :
    (P ∗ Q).real {n} = ∑ z ∈ Finset.antidiagonal n, P.real {z.1} * Q.real {z.2} := by
  rw [Measure.conv_real_singleton_nat,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦ P.real {i} * Q.real {j}]

/-- The sum of the two scores over the decompositions of `n`, in terms of the masses of the
convolution. -/
private theorem sum_antidiagonal_mul_poissonScore_add [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : ∀ k, P.real {k} = 0 → P.real {k + 1} = 0)
    (hQ : ∀ k, Q.real {k} = 0 → Q.real {k + 1} = 0) (n : ℕ) :
    ∑ z ∈ Finset.antidiagonal n, P.real {z.1} * Q.real {z.2} *
        (poissonScore P z.1 + poissonScore Q z.2) =
      (n + 1) * (P ∗ Q).real {n + 1} -
        (∫ k, (k : ℝ) ∂P + ∫ k, (k : ℝ) ∂Q) * (P ∗ Q).real {n} := by
  have h1 : ((n : ℝ) + 1) * (P ∗ Q).real {n + 1} =
      ∑ z ∈ Finset.antidiagonal (n + 1), (z.1 : ℝ) * (P.real {z.1} * Q.real {z.2}) +
        ∑ z ∈ Finset.antidiagonal (n + 1), (z.2 : ℝ) * (P.real {z.1} * Q.real {z.2}) := by
    rw [conv_real_singleton_eq_sum_antidiagonal, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have h : (z.1 : ℝ) + z.2 = n + 1 := mod_cast Finset.mem_antidiagonal.1 hz
    rw [← h]
    ring
  rw [h1, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  rw [conv_real_singleton_eq_sum_antidiagonal, Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  linear_combination Q.real {z.2} * poissonScore_add_mul hP z.1 +
    P.real {z.1} * poissonScore_add_mul hQ z.2

/-- The support of a convolution has no gaps if the two supports have no gaps. -/
theorem measureReal_conv_singleton_succ_eq_zero [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ k, P.real {k} = 0 → P.real {k + 1} = 0)
    (hQ : ∀ k, Q.real {k} = 0 → Q.real {k + 1} = 0) (n : ℕ) (h : (P ∗ Q).real {n} = 0) :
    (P ∗ Q).real {n + 1} = 0 := by
  have key := sum_antidiagonal_mul_poissonScore_add hP hQ n
  rw [h, mul_zero, sub_zero, Finset.sum_eq_zero] at key
  · exact (mul_eq_zero.1 key.symm).resolve_left (by positivity)
  · intro z hz
    rw [conv_real_singleton_eq_sum_antidiagonal,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity] at h
    rw [h z hz, zero_mul]

/-- The square of the score of a convolution is at most the conditional mean of the square of the
sum of the two scores. -/
private theorem poissonScore_conv_sq_mul_le [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ k, P.real {k} = 0 → P.real {k + 1} = 0)
    (hQ : ∀ k, Q.real {k} = 0 → Q.real {k + 1} = 0) (hmP : Integrable (fun k : ℕ ↦ (k : ℝ)) P)
    (hmQ : Integrable (fun k : ℕ ↦ (k : ℝ)) Q) (n : ℕ) :
    poissonScore (P ∗ Q) n ^ 2 * (P ∗ Q).real {n} ≤
      ∑ z ∈ Finset.antidiagonal n, (poissonScore P z.1 + poissonScore Q z.2) ^ 2 *
        (P.real {z.1} * Q.real {z.2}) := by
  have h0 : 0 ≤ ∑ z ∈ Finset.antidiagonal n, (poissonScore P z.1 + poissonScore Q z.2) ^ 2 *
      (P.real {z.1} * Q.real {z.2}) := Finset.sum_nonneg fun _ _ ↦ by positivity
  rcases (measureReal_nonneg (μ := P ∗ Q) (s := {n})).eq_or_lt with h | h
  · rwa [← h, mul_zero]
  have key := sum_antidiagonal_mul_poissonScore_add hP hQ n
  rw [← (integrable_and_integral_natCast_conv hmP hmQ).2, ← poissonScore_add_mul
    (measureReal_conv_singleton_succ_eq_zero hP hQ), ← sub_mul, add_sub_cancel_right] at key
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.antidiagonal n)
    (f := fun z ↦ P.real {z.1} * Q.real {z.2})
    (g := fun z ↦ (poissonScore P z.1 + poissonScore Q z.2) ^ 2 * (P.real {z.1} * Q.real {z.2}))
    (r := fun z ↦ P.real {z.1} * Q.real {z.2} * (poissonScore P z.1 + poissonScore Q z.2))
    (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity) fun _ _ ↦ le_of_eq (by ring)
  rw [key, ← conv_real_singleton_eq_sum_antidiagonal] at hcs
  refine le_of_mul_le_mul_left ?_ h
  linarith

/-- The second moment of a sum of two independent functions, one of which is centered. -/
private theorem lintegral_add_sq_prod_le [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f g : ℕ → ℝ} (hf : Integrable f P → ∫ k, f k ∂P = 0) :
    ∫⁻ z, ENNReal.ofReal ((f z.1 + g z.2) ^ 2) ∂P.prod Q ≤
      ∫⁻ k, ENNReal.ofReal (f k ^ 2) ∂P + ∫⁻ k, ENNReal.ofReal (g k ^ 2) ∂Q := by
  rcases eq_or_ne (∫⁻ k, ENNReal.ofReal (f k ^ 2) ∂P) ∞ with h1 | h1
  · simp [h1]
  rcases eq_or_ne (∫⁻ k, ENNReal.ofReal (g k ^ 2) ∂Q) ∞ with h2 | h2
  · simp [h2]
  have hfi : Integrable (fun k ↦ f k ^ 2) P :=
    (lintegral_ofReal_ne_top_iff_integrable .of_discrete (ae_of_all _ fun _ ↦ sq_nonneg _)).1 h1
  have hgi : Integrable (fun k ↦ g k ^ 2) Q :=
    (lintegral_ofReal_ne_top_iff_integrable .of_discrete (ae_of_all _ fun _ ↦ sq_nonneg _)).1 h2
  have hf1 := ((memLp_two_iff_integrable_sq .of_discrete).2 hfi).integrable one_le_two
  have hg1 := ((memLp_two_iff_integrable_sq .of_discrete).2 hgi).integrable one_le_two
  have hi2 : Integrable (fun z : ℕ × ℕ ↦ 2 * (f z.1 * g z.2) + g z.2 ^ 2) (P.prod Q) :=
    ((hf1.mul_prod hg1).const_mul 2).add (hgi.comp_snd P)
  have he (z : ℕ × ℕ) : (f z.1 + g z.2) ^ 2 =
      f z.1 ^ 2 + (2 * (f z.1 * g z.2) + g z.2 ^ 2) := by ring
  have hi' : Integrable (fun z : ℕ × ℕ ↦ (f z.1 + g z.2) ^ 2) (P.prod Q) :=
    ((hfi.comp_fst Q).add hi2).congr (ae_of_all _ fun z ↦ (he z).symm)
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ fun _ ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hfi
    (ae_of_all _ fun _ ↦ sq_nonneg _), ← ofReal_integral_eq_lintegral_ofReal hgi
    (ae_of_all _ fun _ ↦ sq_nonneg _), ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)]
  refine (congrArg ENNReal.ofReal ?_).le
  simp only [he]
  rw [integral_add (hfi.comp_fst Q) hi2,
    integral_add ((hf1.mul_prod hg1).const_mul 2) (hgi.comp_snd P), integral_const_mul]
  rw [integral_prod_mul, hf hf1, integral_fun_fst (fun k ↦ f k ^ 2),
    integral_fun_snd (fun k ↦ g k ^ 2)]
  simp

/-- **The second moment of the score is subadditive under convolution.** -/
theorem lintegral_poissonScore_sq_conv_le [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ k, P.real {k} = 0 → P.real {k + 1} = 0)
    (hQ : ∀ k, Q.real {k} = 0 → Q.real {k + 1} = 0) (hmP : Integrable (fun k : ℕ ↦ (k : ℝ)) P)
    (hmQ : Integrable (fun k : ℕ ↦ (k : ℝ)) Q) :
    ∫⁻ k, ENNReal.ofReal (poissonScore (P ∗ Q) k ^ 2) ∂(P ∗ Q) ≤
      ∫⁻ k, ENNReal.ofReal (poissonScore P k ^ 2) ∂P +
        ∫⁻ k, ENNReal.ofReal (poissonScore Q k ^ 2) ∂Q := by
  refine le_trans ?_ (lintegral_add_sq_prod_le (integral_poissonScore hP hmP))
  have hprod (z : ℕ × ℕ) : (P.prod Q) {z} = ENNReal.ofReal (P.real {z.1} * Q.real {z.2}) := by
    rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ofReal_measureReal]
    rw [← Measure.prod_prod, Set.singleton_prod_singleton]
  rw [lintegral_countable', lintegral_countable',
    ← Equiv.tsum_eq (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)), tsum_sigma']
  refine tsum_le_tsum fun n ↦ ?_
  simp only [Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply, hprod,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  rw [Finset.tsum_subtype (Finset.antidiagonal n) fun z : ℕ × ℕ ↦ ENNReal.ofReal
      ((poissonScore P z.1 + poissonScore Q z.2) ^ 2 * (P.real {z.1} * Q.real {z.2})),
    ← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ mul_nonneg (sq_nonneg _)
      (mul_nonneg measureReal_nonneg measureReal_nonneg), ← ofReal_measureReal (μ := P ∗ Q),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (poissonScore_conv_sq_mul_le hP hQ hmP hmQ n)

end Convolution

section RelativeEntropy

/-- The integrand of the Poisson logarithmic Sobolev inequality for the density `f` of `P` is a
multiple of the squared score. -/
private theorem sq_sub_div_mul_poissonMeasure_eq {m : ℝ} (hm : 0 < m) {f : ℕ → ℝ}
    (hf0 : ∀ k, 0 ≤ f k) (hmdef : m = ∫ k, (k : ℝ) ∂P)
    (hfν : ∀ k, f k * (poissonMeasure m.toNNReal).real {k} = P.real {k}) (k : ℕ) :
    (f (k + 1) - f k) ^ 2 / f k * (poissonMeasure m.toNNReal).real {k} =
      (m ^ 2)⁻¹ * (poissonScore P k ^ 2 * P.real {k}) := by
  have h1 : f (k + 1) * (m * (poissonMeasure m.toNNReal).real {k}) = (k + 1) * P.real {k + 1} := by
    have h2 := add_one_mul_poissonMeasure_real_singleton_add_one m.toNNReal k
    rw [Real.coe_toNNReal _ hm.le] at h2
    rw [← h2, mul_left_comm, hfν]
  rcases (hf0 k).eq_or_lt with h | h
  · have h2 := hfν k
    rw [← h, zero_mul] at h2
    simp [← h, ← h2]
  · have h2 : poissonScore P k = m * (f (k + 1) / f k - 1) := by
      rw [poissonScore_def, ← h1, ← hfν k, ← hmdef]
      have := (poissonMeasure_real_singleton_pos k (Real.toNNReal_pos.2 hm)).ne'
      field_simp
    rw [h2, ← hfν k]
    field_simp

/-- **The relative entropy from the Poisson law with the same mean is at most the scaled Fisher
information** `𝔼 s² / m`, for a law whose support has no gaps. -/
theorem klDiv_poissonMeasure_le [IsProbabilityMeasure P]
    (hP : ∀ k, P.real {k} = 0 → P.real {k + 1} = 0) (hm : Integrable (fun k : ℕ ↦ (k : ℝ)) P) :
    klDiv P (poissonMeasure (∫ k, (k : ℝ) ∂P).toNNReal) ≤
      (∫⁻ k, ENNReal.ofReal (poissonScore P k ^ 2) ∂P) / ENNReal.ofReal (∫ k, (k : ℝ) ∂P) := by
  set m := ∫ k, (k : ℝ) ∂P with hmdef
  have hm0 : 0 ≤ m := integral_nonneg fun k ↦ k.cast_nonneg
  rcases hm0.eq_or_lt with h0 | h0
  · have h1 := (integral_eq_zero_iff_of_nonneg (fun k : ℕ ↦ (k.cast_nonneg : (0 : ℝ) ≤ k)) hm).1
      (hmdef ▸ h0.symm)
    have h2 : P = Measure.dirac 0 := by
      have h3 : P.map id = P.map fun _ ↦ 0 :=
        Measure.map_congr (h1.mono fun k hk ↦ by simpa using hk)
      simpa using h3
    simp only [← h0, Real.toNNReal_zero, poissonMeasure_zero, h2, klDiv_self]
    exact zero_le
  rcases eq_or_ne (∫⁻ k, ENNReal.ofReal (poissonScore P k ^ 2) ∂P) ∞ with hJ | hJ
  · rw [hJ, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact le_top
  set ν := poissonMeasure m.toNNReal with hν
  have hνpos (k : ℕ) : 0 < ν.real {k} :=
    poissonMeasure_real_singleton_pos k (Real.toNNReal_pos.2 h0)
  let f : ℕ → ℝ := fun k ↦ P.real {k} / ν.real {k}
  have hf0 (k : ℕ) : 0 ≤ f k := div_nonneg measureReal_nonneg measureReal_nonneg
  have hfν (k : ℕ) : f k * ν.real {k} = P.real {k} := div_mul_cancel₀ _ (hνpos k).ne'
  have hPν : P = ν.withDensity fun k ↦ ENNReal.ofReal (f k) := by
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [withDensity_apply_singleton .of_discrete, ← ofReal_measureReal (μ := ν)]
    rw [← ENNReal.ofReal_mul (hf0 k), hfν, ofReal_measureReal]
  have hlin : ∫⁻ k, ENNReal.ofReal ((f (k + 1) - f k) ^ 2 / f k) ∂ν =
      ENNReal.ofReal (m ^ 2)⁻¹ * ∫⁻ k, ENNReal.ofReal (poissonScore P k ^ 2) ∂P := by
    rw [lintegral_countable', lintegral_countable', ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [← ofReal_measureReal (μ := ν), ← ofReal_measureReal (μ := P),
      ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (hf0 k))]
    rw [sq_sub_div_mul_poissonMeasure_eq h0 hf0 hmdef hfν,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (sq_nonneg _)]
  have hq0 (k : ℕ) : 0 ≤ (f (k + 1) - f k) ^ 2 / f k := div_nonneg (sq_nonneg _) (hf0 k)
  have hi : Integrable (fun k ↦ (f (k + 1) - f k) ^ 2 / f k) ν :=
    (lintegral_ofReal_ne_top_iff_integrable .of_discrete (ae_of_all _ hq0)).1
      (hlin ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ)
  have hgap (k : ℕ) (hk : f k = 0) : f (k + 1) = 0 :=
    div_eq_zero_iff.2 (.inl (hP k (by rw [← hfν, hk, zero_mul])))
  obtain ⟨hfi, hflog, hent⟩ := integrable_and_entropy_poissonMeasure_le_integral_sq_div hf0 hgap hi
  have hf1 : ∫ k, f k ∂ν = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) .of_discrete, ← setLIntegral_univ]
    rw [← withDensity_apply _ .univ, ← hPν, measure_univ, ENNReal.toReal_one]
  have hkl := Measure.klDiv_withDensity_ofReal_eq_ofReal_entropy ν (ae_of_all _ hf0) hf1 hflog
  rw [← hPν] at hkl
  refine hkl.trans_le ((ENNReal.ofReal_le_ofReal hent).trans_eq ?_)
  rw [Real.coe_toNNReal _ hm0, ENNReal.ofReal_mul hm0,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hq0), hlin]
  rw [← mul_assoc, ← ENNReal.ofReal_mul hm0, ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos h0]
  congr 2
  field_simp

/-- The score of a sum of independent variables: the support has no gaps, and the second moment is
at most the sum of the second moments. -/
private theorem lintegral_poissonScore_sq_map_sum_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℕ} (hX : ∀ i, AEMeasurable (X i) μ) (h : iIndepFun X μ)
    (hgap : ∀ i k, (μ.map (X i)).real {k} = 0 → (μ.map (X i)).real {k + 1} = 0)
    (hm : ∀ i, Integrable (fun ω ↦ (X i ω : ℝ)) μ) (s : Finset ι) :
    (∀ k, (μ.map (∑ i ∈ s, X i)).real {k} = 0 → (μ.map (∑ i ∈ s, X i)).real {k + 1} = 0) ∧
      ∫⁻ k, ENNReal.ofReal (poissonScore (μ.map (∑ i ∈ s, X i)) k ^ 2) ∂μ.map (∑ i ∈ s, X i) ≤
        ∑ i ∈ s, ∫⁻ k, ENNReal.ofReal (poissonScore (μ.map (X i)) k ^ 2) ∂μ.map (X i) := by
  classical
  have := h.isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty =>
    have h0 : μ.map (∑ i ∈ (∅ : Finset ι), X i) = Measure.dirac 0 := by
      simp only [Finset.sum_empty, Pi.zero_def, Measure.map_const, measure_univ, one_smul]
    rw [h0]
    refine ⟨fun k _ ↦ by simp [measureReal_def], ?_⟩
    simp [poissonScore_def, measureReal_def]
  | insert i s hi ih =>
    have hS : AEMeasurable (∑ j ∈ s, X j) μ := Finset.aemeasurable_sum _ fun j _ ↦ hX j
    have := (Measure.isProbabilityMeasure_map_iff (hX i)).2 ‹_›
    have := (Measure.isProbabilityMeasure_map_iff hS).2 ‹_›
    have hconv : μ.map (∑ j ∈ insert i s, X j) = μ.map (X i) ∗ μ.map (∑ j ∈ s, X j) := by
      rw [Finset.sum_insert hi]
      exact (h.indepFun_finsetSum_of_notMem₀ hX hi).symm.map_add_eq_map_conv_map₀ (hX i) hS
    have hmS : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ.map (∑ j ∈ s, X j)) := by
      rw [integrable_map_measure .of_discrete hS]
      simpa [Function.comp_def] using integrable_finsetSum s fun j _ ↦ hm j
    have hmi : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ.map (X i)) :=
      (integrable_map_measure .of_discrete (hX i)).2 (hm i)
    rw [hconv, Finset.sum_insert hi]
    exact ⟨measureReal_conv_singleton_succ_eq_zero (hgap i) ih.1,
      (lintegral_poissonScore_sq_conv_le (hgap i) ih.1 hmi hmS).trans (add_le_add_right ih.2 _)⟩

/-- **The entropic law of rare events.** Let `X i` be independent variables with values in `ℕ` and
finite means, whose supports have no gaps. The relative entropy of their sum from the Poisson law
with the same mean is at most `(∑ i, 𝔼 (s i)²) / ∑ i, 𝔼 X i`, where `s i` is the score of `X i`. -/
theorem klDiv_map_sum_poissonMeasure_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : ι → Ω → ℕ} (hX : ∀ i, AEMeasurable (X i) μ) (h : iIndepFun X μ)
    (hgap : ∀ i k, (μ.map (X i)).real {k} = 0 → (μ.map (X i)).real {k + 1} = 0)
    (hm : ∀ i, Integrable (fun ω ↦ (X i ω : ℝ)) μ) (s : Finset ι) :
    klDiv (μ.map (∑ i ∈ s, X i)) (poissonMeasure (∑ i ∈ s, ∫ ω, (X i ω : ℝ) ∂μ).toNNReal) ≤
      (∑ i ∈ s, ∫⁻ k, ENNReal.ofReal (poissonScore (μ.map (X i)) k ^ 2) ∂μ.map (X i)) /
        ENNReal.ofReal (∑ i ∈ s, ∫ ω, (X i ω : ℝ) ∂μ) := by
  have := h.isProbabilityMeasure
  have hS : AEMeasurable (∑ i ∈ s, X i) μ := Finset.aemeasurable_sum _ fun i _ ↦ hX i
  have := (Measure.isProbabilityMeasure_map_iff hS).2 ‹_›
  have key := lintegral_poissonScore_sq_map_sum_le hX h hgap hm s
  have hi : Integrable (fun ω ↦ (((∑ i ∈ s, X i) ω : ℕ) : ℝ)) μ := by
    simpa using integrable_finsetSum s fun i _ ↦ hm i
  have hmean : ∫ k, (k : ℝ) ∂μ.map (∑ i ∈ s, X i) = ∑ i ∈ s, ∫ ω, (X i ω : ℝ) ∂μ := by
    rw [integral_map hS .of_discrete, ← integral_finsetSum s fun i _ ↦ hm i]
    simp
  have h1 := klDiv_poissonMeasure_le key.1 ((integrable_map_measure .of_discrete hS).2 hi)
  rw [hmean] at h1
  exact h1.trans (ENNReal.div_le_div_right key.2 _)

end RelativeEntropy

end ProbabilityTheory
