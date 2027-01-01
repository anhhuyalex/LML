/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import TauCeti.Probability.Moments.Poisson.MGF
import TauCeti.Probability.Moments.Poisson.Tail

/-!
# Tails of Poisson type far above the mean

A variable whose exponential moments are at most those of a Poisson variable with mean `m` has
exponential tails at the levels `(1 + c) m + t`, with a rate that depends only on `c`.

## Main results

* `TauCeti.Probability.HasPoissonUpperMGF.measureReal_one_add_mul_add_le`: the general bound.
* `ProbabilityTheory.iIndepFun.measureReal_two_mul_sum_integral_add_le`: sums of independent
  variables with values in `[0, 1]` above twice the mean.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 7.17.
-/

open InformationTheory MeasureTheory Real

public section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **The far upper tail.** If `S` has the upper Poisson moment bound with parameter `m`, then
`P (S ≥ (1 + c) m + t) ≤ exp (-(klFun (1 + c) / c) (c m + t))` for `c > 0` and `t ≥ 0`. The function
`klFun (1 + c) / c` increases with `c`. -/
theorem TauCeti.Probability.HasPoissonUpperMGF.measureReal_one_add_mul_add_le {S : Ω → ℝ} {m : ℝ}
    (h : HasPoissonUpperMGF S m μ) (hm : 0 ≤ m) {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    μ.real {ω | (1 + c) * m + t ≤ S ω} ≤ exp (-(klFun (1 + c) / c * (c * m + t))) := by
  have := h.isFiniteMeasure
  rcases hm.eq_or_lt with rfl | hm
  · rcases ht.eq_or_lt with rfl | ht
    · simpa using (measureReal_mono (Set.subset_univ _)).trans h.measureReal_univ_le_one
    · rw [mul_zero, zero_add, h.measureReal_ge_eq_zero le_rfl ht]
      exact exp_nonneg _
  have hd : 0 < c + t / m := by positivity
  have h1 := h.measureReal_ge_le_exp_neg_mul_klFun hd.le
  have h2 : (1 + (c + t / m)) * m = (1 + c) * m + t := by field
  rw [h2] at h1
  refine h1.trans (exp_le_exp.2 (neg_le_neg ?_))
  have h3 := convexOn_klFun.2 (Set.mem_Ici.2 zero_le_one)
    (Set.mem_Ici.2 (by positivity : 0 ≤ 1 + (c + t / m)))
    (by positivity : 0 ≤ t / m / (c + t / m)) (by positivity : 0 ≤ c / (c + t / m)) (by field)
  have h4 : (t / m / (c + t / m)) • (1 : ℝ) + (c / (c + t / m)) • (1 + (c + t / m)) = 1 + c := by
    simp only [smul_eq_mul]
    field
  rw [h4] at h3
  simp only [klFun_one, smul_zero, zero_add, smul_eq_mul] at h3
  calc klFun (1 + c) / c * (c * m + t)
      ≤ c / (c + t / m) * klFun (1 + (c + t / m)) / c * (c * m + t) := by gcongr
    _ = m * klFun (1 + (c + t / m)) := by field

/-- **Sums of independent variables far above the mean.** Let `S` be a sum of independent variables
with values in `[0, 1]`. Then `P (S ≥ 2 E S + t) ≤ exp (-(2 log 2 - 1) (E S + t))` for `t ≥ 0`. The
constant is larger than `3 / 8`. -/
theorem ProbabilityTheory.iIndepFun.measureReal_two_mul_sum_integral_add_le {ι : Type*}
    {X : ι → Ω → ℝ} (hi : iIndepFun X μ) {s : Finset ι} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 2 * (∑ i ∈ s, ∫ ω, X i ω ∂μ) + t ≤ ∑ i ∈ s, X i ω} ≤
      exp (-((2 * log 2 - 1) * (∑ i ∈ s, ∫ ω, X i ω ∂μ + t))) := by
  have hm : 0 ≤ ∑ i ∈ s, ∫ ω, X i ω ∂μ :=
    Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ h ↦ h.1)
  have h := ((hi.mgf_sum_le_prod_of_mem_Icc hX h01).2.1 _ le_rfl).measureReal_one_add_mul_add_le hm
    one_pos ht
  have h1 : klFun (1 + 1) = 2 * log 2 - 1 := by
    rw [klFun_apply]
    norm_num
    ring
  rwa [h1, div_one, one_mul, one_add_one_eq_two] at h
