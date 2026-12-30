/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SparseVectorDenoising
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian

/-!
# Sparse vector denoising: exponential decay and the replicated moment

This file formalizes Appendices 7.A and 7.B of Krzakala--Zdeborová, *Statistical physics of
inference*, for the model of
`LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SparseVectorDenoising`.

## Main results

* `ProbabilityTheory.mul_sparseVectorFreeEntropy_le_exp_neg`: exponential decay of the total KL
  divergence `c * Φ_N(Δ)` for **all** `Δ > Δ_c` (Appendix 7.A, Lemma 10, fixing the printed proof
  bug in (7.75)--(7.77) which only worked for `Δ > 3 / (2 log 2)`).
* `ProbabilityTheory.integral_pow_sparseVectorPartition`: exact replicated moment identity
  (Appendix 7.B, Eq. (7.89)) for every `n : ℕ`.

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 7, Appendices 7.A
  and 7.B.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Topology Finset
open scoped NNReal

namespace ProbabilityTheory

section Definitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Appendix 7.A: Exponential decay of the KL divergence for all `Δ > Δ_c` -/

/-- The upper Gaussian tail moment `∫_{t}^{∞} z dN(0, 1) = (2π)^{-1/2} exp (-t² / 2)`. -/
private theorem setIntegral_Ioi_id_gaussianReal (t : ℝ) :
    ∫ z in Set.Ioi t, z ∂gaussianReal 0 1 = (1 / √(2 * π)) * exp (-(t ^ 2 / 2)) := by
  have hderiv : ∀ z : ℝ, HasDerivAt (fun u : ℝ => -(gaussianPDFReal 0 1 u))
      (z * gaussianPDFReal 0 1 z) z := fun z => by
    have h := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z).fun_neg
    simpa [neg_neg, div_one] using h
  have htend : Tendsto (fun u : ℝ => -(gaussianPDFReal 0 1 u)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => -(u ^ 2) / 2) atTop atBot :=
      ((tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))).atBot_div_const
        two_pos
    have h2 : Tendsto (fun u : ℝ => (√(2 * π))⁻¹ * exp (-(u ^ 2) / 2)) atTop (𝓝 0) := by
      simpa using (tendsto_exp_atBot.comp h1).const_mul (√(2 * π))⁻¹
    simpa [gaussianPDFReal, NNReal.coe_one, mul_one] using h2.neg
  have hI : ∫ z in Set.Ioi t, z ∂gaussianReal 0 1 =
      ∫ z in Set.Ioi t, z * gaussianPDFReal 0 1 z := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, restrict_withDensity measurableSet_Ioi,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (.of_forall fun _ => gaussianPDF_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
    simp [toReal_gaussianPDF, mul_comm]
  have hint : IntegrableOn (fun z : ℝ => z * gaussianPDFReal 0 1 z) (Set.Ioi t) := by
    have h : Integrable (fun z : ℝ => z) (gaussianReal 0 1) := IsGaussian.integrable_id
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero] at h
    exact (h.congr (.of_forall fun z => by simp [mul_comm])).integrableOn
  rw [hI, integral_Ioi_of_hasDerivAt_of_tendsto' (fun z _ => hderiv z) hint htend]
  simp [gaussianPDFReal, NNReal.coe_one, mul_one, one_div, neg_div]

/-- **Lower Gaussian tail of `log (1 + exp)`:** for `a ≥ 0`,
`∫_{z ≤ t} log (1 + exp (u + a z)) dN(0, 1) ≤ exp (u + a t)`, using `log (1 + e^v) ≤ e^v`. -/
theorem integral_Iic_log_one_add_exp_le (u t : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ z in Set.Iic t, log (1 + exp (u + a * z)) ∂gaussianReal 0 1 ≤ exp (u + a * t) := by
  set γ₁ := gaussianReal (0 : ℝ) 1
  have hlog_int := integrable_log_one_add_exp_add_mul_gaussianReal u ha
  have hpt : ∀ z ∈ Set.Iic t, log (1 + exp (u + a * z)) ≤ exp (u + a * t) := fun z hz =>
    (by linarith [log_le_sub_one_of_pos (by positivity : 0 < 1 + exp (u + a * z))] :
      log (1 + exp (u + a * z)) ≤ exp (u + a * z)).trans
      (exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left hz ha]))
  have hmeas_le_one : γ₁.real (Set.Iic t) ≤ 1 := by
    have h := measureReal_mono (μ := γ₁) (Set.subset_univ (Set.Iic t))
    rwa [probReal_univ] at h
  calc ∫ z in Set.Iic t, log (1 + exp (u + a * z)) ∂γ₁
      ≤ ∫ _z in Set.Iic t, exp (u + a * t) ∂γ₁ :=
        setIntegral_mono_on hlog_int.integrableOn (integrable_const _).integrableOn
          measurableSet_Iic hpt
    _ = γ₁.real (Set.Iic t) * exp (u + a * t) := by simp
    _ ≤ 1 * exp (u + a * t) := mul_le_mul_of_nonneg_right hmeas_le_one (exp_pos _).le
    _ = exp (u + a * t) := one_mul _

/-- **Upper Gaussian tail of `log (1 + exp)`:** for `u ≤ 0`, `a ≥ 0`, `t ≥ 0`,
`∫_{z > t} log (1 + exp (u + a z)) dN(0, 1) ≤ (a / √(2 π) + log 2) exp (-t² / 2)`, using
`log (1 + e^v) ≤ v + log 2` for `v ≥ 0` and the Gaussian tail bound. -/
theorem integral_Ioi_log_one_add_exp_le {u a t : ℝ} (hu : u ≤ 0) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    ∫ z in Set.Ioi t, log (1 + exp (u + a * z)) ∂gaussianReal 0 1 ≤
      (a * (1 / √(2 * π)) + log 2) * exp (-(t ^ 2 / 2)) := by
  set γ₁ := gaussianReal (0 : ℝ) 1
  have hlog_int := integrable_log_one_add_exp_add_mul_gaussianReal u ha
  have hpt : ∀ z ∈ Set.Ioi t, log (1 + exp (u + a * z)) ≤ a * z + log 2 := fun z hz => by
    have h1 : log (1 + exp (u + a * z)) ≤ log (1 + exp (a * z)) := by
      gcongr; linarith
    have h2 : log (1 + exp (a * z)) ≤ log 2 + a * z := by
      have := log_one_add_exp_add_le 0 (mul_nonneg ha (ht.trans hz.le))
      simpa [exp_zero, show (1 : ℝ) + 1 = 2 by norm_num] using this
    linarith
  have hid_int : Integrable (fun z : ℝ => z) γ₁ := IsGaussian.integrable_id
  have hdom_int : IntegrableOn (fun z : ℝ => a * z + log 2) (Set.Ioi t) γ₁ :=
    ((hid_int.const_mul _).add (integrable_const _)).integrableOn
  have hmono := setIntegral_mono_on hlog_int.integrableOn hdom_int measurableSet_Ioi hpt
  rw [integral_add (hid_int.const_mul _).integrableOn (integrable_const _).integrableOn,
    integral_const_mul, setIntegral_const, smul_eq_mul, setIntegral_Ioi_id_gaussianReal t]
    at hmono
  have hprob : γ₁.real (Set.Ioi t) ≤ exp (-(t ^ 2 / 2)) := by
    simpa [neg_div] using
      (measureReal_mono Set.Ioi_subset_Ici_self).trans (measureReal_Ici_gaussianReal_le 1 ht)
  calc ∫ z in Set.Ioi t, log (1 + exp (u + a * z)) ∂γ₁
      ≤ a * ((1 / √(2 * π)) * exp (-(t ^ 2 / 2))) + γ₁.real (Set.Ioi t) * log 2 := hmono
    _ ≤ a * ((1 / √(2 * π)) * exp (-(t ^ 2 / 2))) + exp (-(t ^ 2 / 2)) * log 2 := by
        gcongr
    _ = (a * (1 / √(2 * π)) + log 2) * exp (-(t ^ 2 / 2)) := by ring

/-- **Exponential decay of the total KL divergence** (Krzakala--Zdeborová, Appendix 7.A, Lemma 10,
fixing the printed proof bug in (7.75)--(7.77) which assumed `√(N Δ) f (1 - ε) - √(N / Δ) > 0`):
for **every** `Δ > 0` with `f := log d / c - 1 / (2 Δ) > 0`, splitting at `t = √(c Δ) * f / 2`
and using `log (1 + e^u) ≤ e^u` below `t` and `log (1 + e^u) ≤ u + log 2` above `t` gives
`c * Φ_N(Δ) ≤ exp (-c * f / 2) + (√(c / Δ) / √(2 π) + log 2) * exp (-c * Δ * f² / 8)`. -/
theorem mul_sparseVectorFreeEntropy_le_exp_neg [Nonempty ι] (i₀ : ι) {c Δ : ℝ}
    (hc : 0 < c) (hΔ : 0 < Δ) (hf : 0 < log (Fintype.card ι) / c - 1 / (2 * Δ)) :
    c * sparseVectorFreeEntropy i₀ c Δ ≤
      exp (-(c * (log (Fintype.card ι) / c - 1 / (2 * Δ)) / 2)) +
        (√(c / Δ) * (1 / √(2 * π)) + log 2) *
          exp (-(c * Δ * (log (Fintype.card ι) / c - 1 / (2 * Δ)) ^ 2 / 8)) := by
  set f := log (Fintype.card ι) / c - 1 / (2 * Δ)
  set γ₁ := gaussianReal (0 : ℝ) 1
  set t : ℝ := √(c * Δ) * f / 2
  have ht_pos : 0 < t := by positivity
  have hst : √(c / Δ) * t = c * f / 2 := by
    have : √(c / Δ) * √(c * Δ) = c := by
      rw [← sqrt_mul (div_nonneg hc.le hΔ.le), show c / Δ * (c * Δ) = c ^ 2 by field_simp,
        sqrt_sq hc.le]
    calc √(c / Δ) * (√(c * Δ) * f / 2) = √(c / Δ) * √(c * Δ) * f / 2 := by ring
      _ = c * f / 2 := by rw [this]
  have ht2 : t ^ 2 / 2 = c * Δ * f ^ 2 / 8 := by
    simp only [t]; rw [div_pow, mul_pow, sq_sqrt (mul_nonneg hc.le hΔ.le)]; ring
  have hstep1 : c * sparseVectorFreeEntropy i₀ c Δ ≤
      ∫ z : ℝ, log (1 + exp (-(c * f) + √(c / Δ) * z)) ∂γ₁ := by
    have h := mul_le_mul_of_nonneg_left
      (sparseVectorFreeEntropy_le_integral_log_one_add_exp i₀ hc hΔ) hc.le
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul,
      show c * (1 / (2 * Δ) - log (Fintype.card ι) / c) = -(c * f) by simp only [f]; ring] at h
    exact h
  have hlog_int := integrable_log_one_add_exp_add_mul_gaussianReal (-(c * f)) (sqrt_nonneg (c / Δ))
  have hsplit : ∫ z : ℝ, log (1 + exp (-(c * f) + √(c / Δ) * z)) ∂γ₁ =
      (∫ z in Set.Iic t, log (1 + exp (-(c * f) + √(c / Δ) * z)) ∂γ₁) +
      (∫ z in Set.Ioi t, log (1 + exp (-(c * f) + √(c / Δ) * z)) ∂γ₁) := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hlog_int.integrableOn hlog_int.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  have hI1 := integral_Iic_log_one_add_exp_le (-(c * f)) t (sqrt_nonneg (c / Δ))
  have hI2 := integral_Ioi_log_one_add_exp_le (u := -(c * f)) (neg_nonpos.2 (mul_pos hc hf).le)
    (sqrt_nonneg (c / Δ)) ht_pos.le
  rw [show -(c * f) + √(c / Δ) * t = -(c * f / 2) by linarith [hst]] at hI1
  rw [ht2] at hI2
  linarith

/-! ### Appendix 7.B: Exact replicated moment identity -/

/-- The moment generating function of i.i.d. standard Gaussian coordinates factorizes:
`𝔼 ∏ j, exp (t j * z j) = ∏ j, exp (t j ^ 2 / 2)`. -/
theorem integral_prod_exp_mul_pi_gaussianReal {κ : Type*} [Fintype κ] (t : κ → ℝ) :
    ∫ z : κ → ℝ, ∏ j : κ, exp (t j * z j) ∂Measure.pi (fun _ : κ => gaussianReal 0 1) =
      ∏ j : κ, exp (t j ^ 2 / 2) := by
  rw [integral_fintype_prod_eq_prod (f := fun j x => exp (t j * x))]
  refine Finset.prod_congr rfl fun j _ => ?_
  simpa using TauCeti.Probability.integral_exp_mul_gaussianReal 0 1 (t j)

/-- **Fiberwise count of equal pairs:** for a map `f : α → ι` of finite types, the sum over `j` of
the squared fibre cardinalities counts the pairs `(a, b)` with `f a = f b`. -/
theorem sum_card_filter_eq_sq_eq_card_filter_eq {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq ι] (f : α → ι) :
    ∑ j : ι, ((Finset.univ.filter fun a : α => f a = j).card : ℝ) ^ 2 =
      ((Finset.univ.filter fun p : α × α => f p.1 = f p.2).card : ℝ) := by
  classical
  norm_cast
  calc ∑ j : ι, (Finset.univ.filter fun a : α => f a = j).card ^ 2
      = ∑ j : ι, ((Finset.univ.filter fun a : α => f a = j) ×ˢ
          (Finset.univ.filter fun b : α => f b = j)).card := by
        refine Finset.sum_congr rfl fun j _ => by rw [Finset.card_product, sq]
    _ = (Finset.univ.biUnion fun j : ι =>
          (Finset.univ.filter fun a : α => f a = j) ×ˢ
            (Finset.univ.filter fun b : α => f b = j)).card := by
        rw [Finset.card_biUnion]
        intro j₁ _ j₂ _ hne
        refine Finset.disjoint_left.2 fun p hp1 hp2 => hne ?_
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact hp1.1.symm.trans hp2.1
    _ = (Finset.univ.filter fun p : α × α => f p.1 = f p.2).card := by
        congr 1; ext ⟨a, b⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_filter]
        exact ⟨fun ⟨j, ha, hb⟩ => ha.trans hb.symm, fun h => ⟨f b, h, rfl⟩⟩


/-- **Multinomial expansion of `Z ^ n`:** `Z ^ n` is the sum over assignments `f : Fin n → ι` of
replicas to coordinates of a deterministic weight times the product of exponentials of the noise. -/
private theorem sparseVectorPartition_pow_eq [Nonempty ι] (i₀ : ι) (c Δ : ℝ) (n : ℕ)
    (z : ι → ℝ) :
    sparseVectorPartition i₀ c Δ z ^ n =
      exp (-(n : ℝ) * (log (Fintype.card ι) + c / (2 * Δ))) *
        ∑ f : Fin n → ι,
          exp ((c / Δ) * ((Finset.univ.filter fun a : Fin n => f a = i₀).card : ℝ)) *
            ∏ j : ι, exp (√(c / Δ) * ((Finset.univ.filter fun a : Fin n => f a = j).card : ℝ) *
              z j) := by
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hpre : (Fintype.card ι : ℝ)⁻¹ ^ n * exp (-(n : ℝ) * (c / (2 * Δ))) =
      exp (-(n : ℝ) * (log (Fintype.card ι) + c / (2 * Δ))) := by
    rw [mul_add, exp_add, show -(n : ℝ) * log (Fintype.card ι) = log ((Fintype.card ι : ℝ)⁻¹ ^ n)
      by rw [log_pow, log_inv]; ring, exp_log (pow_pos (inv_pos.2 hd) n)]
  rw [sparseVectorPartition_def, mul_pow, ← hpre]
  have hpow : (∑ i : ι, exp (-(c / (2 * Δ)) + (if i = i₀ then c / Δ else 0) +
        √(c / Δ) * z i)) ^ n =
      ∑ f : Fin n → ι, ∏ a : Fin n,
        exp (-(c / (2 * Δ)) + (if f a = i₀ then c / Δ else 0) + √(c / Δ) * z (f a)) := by
    have h := Finset.prod_univ_sum (t := fun _ : Fin n => (Finset.univ : Finset ι))
      (f := fun (_ : Fin n) (i : ι) =>
        exp (-(c / (2 * Δ)) + (if i = i₀ then c / Δ else 0) + √(c / Δ) * z i))
    simpa [Finset.prod_const, Fintype.card_fin, Fintype.piFinset_univ] using h
  rw [hpow, mul_assoc]
  refine congrArg ((Fintype.card ι : ℝ)⁻¹ ^ n * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← exp_sum, ← exp_sum, ← exp_add, ← exp_add]
  congr 1
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite]
  have hcount : ∑ a : Fin n, √(c / Δ) * z (f a) =
      ∑ j : ι, √(c / Δ) * ((Finset.univ.filter fun a : Fin n => f a = j).card : ℝ) * z j := by
    calc ∑ a : Fin n, √(c / Δ) * z (f a)
        = ∑ a : Fin n, ∑ j : ι, if f a = j then √(c / Δ) * z j else 0 := by
          refine Finset.sum_congr rfl fun a _ => by simp
      _ = ∑ j : ι, ∑ a : Fin n, if f a = j then √(c / Δ) * z j else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hcount]; ring

/-- **Exact replicated partition function identity** (Krzakala--Zdeborová, Appendix 7.B,
Eq. (7.89)): for any finite coordinate set `ι`, any `n : ℕ`, `c ≥ 0`, `Δ > 0`,
`𝔼[Z^n] = exp (-n (log d + c / (2 Δ))) ∑_{f : Fin n → ι}
  exp ((c / Δ) (|{a | f a = i₀}| + ½ |{(a,b) | f a = f b}|))`. -/
theorem integral_pow_sparseVectorPartition [Nonempty ι] (i₀ : ι) {c Δ : ℝ}
    (hc : 0 ≤ c) (hΔ : 0 < Δ) (n : ℕ) :
    ∫ z : ι → ℝ, sparseVectorPartition i₀ c Δ z ^ n
        ∂Measure.pi (fun _ : ι => gaussianReal 0 1) =
      exp (-(n : ℝ) * (log (Fintype.card ι) + c / (2 * Δ))) *
        ∑ f : Fin n → ι, exp ((c / Δ) *
          (((Finset.univ.filter fun a : Fin n => f a = i₀).card : ℝ) +
            ((Finset.univ.filter fun p : Fin n × Fin n => f p.1 = f p.2).card : ℝ) / 2)) := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hexpand := sparseVectorPartition_pow_eq (ι := ι) i₀ c Δ n
  simp_rw [hexpand]
  rw [integral_const_mul]
  congr 1
  have hprod_int (f : Fin n → ι) :
      Integrable (fun z : ι → ℝ =>
        ∏ j : ι,
          exp (√(c / Δ) * ((Finset.univ.filter fun a : Fin n => f a = j).card : ℝ) * z j)) γ :=
    Integrable.fintype_prod fun j => integrable_exp_mul_gaussianReal _
  rw [integral_finsetSum Finset.univ fun f _ => (hprod_int f).const_mul _]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [integral_const_mul]
  have hmgf := integral_prod_exp_mul_pi_gaussianReal
    (fun j : ι => √(c / Δ) * ((Finset.univ.filter fun a : Fin n => f a = j).card : ℝ))
  rw [hmgf, ← exp_sum, ← exp_add]
  congr 1
  have hov := sum_card_filter_eq_sq_eq_card_filter_eq f
  simp_rw [mul_pow, sq_sqrt (div_nonneg hc hΔ.le)]
  rw [← Finset.sum_div, ← Finset.mul_sum, hov]
  ring


end Definitions

end ProbabilityTheory
