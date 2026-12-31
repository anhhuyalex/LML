/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.ExpNegUniformMoments
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.RandomWeightedSum
import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import Mathlib.Probability.CDF
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Relations
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Quantile
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# The minimum coupling of uniform random variables

Let `X_i`, `i ∈ ι`, be independent real random variables whose laws `μ i` have no atoms, with
distribution functions `F_i`, and let `m = min_i X_i`. Then `1 - ∏ i, (1 - F_i m)` is uniform on
`[0, 1]` (`map_one_sub_prod_one_sub_cdf_min`). For `R` uniform variables this is the variable
`V = 1 - (1 - m) ^ R` (`map_one_sub_pow_min_unif`).

Coupling `exp (-γ V)` with `∑ i, exp (-γ R X_i)` on the same `X` shows that a weight `exp (-γ X)`
and the sum of `R` weights at scale `γ R` are close in `L¹` and `L²`
(`map_exp_neg_min_coupling_and_integral_abs_sub_le`). Both variables are at least
`exp (-γ R m)`, and the moments of the three variables are explicit. Two variables with a common
lower bound are compared in `integral_abs_sub_le_of_ae_le` and `integral_sq_sub_le_of_ae_le`.

This is Lemma 7.6.9 of Talagrand's *Mean Field Models for Spin Glasses* (Vol. I), with explicit
constants and for every `γ > 0` (the book needs `γ ≥ 2` and uses a quantile coupling).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 7.6.9.
-/

@[expose] public section

open Finset MeasureTheory Real Set

namespace ProbabilityTheory

local notation "unifLaw" => (volume.restrict (Icc (0 : ℝ) 1))

local notation "weightLaw[" γ "]" =>
  Measure.map (fun x : ℝ => exp (-(γ * x))) (volume.restrict (Icc (0 : ℝ) 1))

variable {ι : Type*} [Fintype ι]

/-! ### The law of the minimum -/

/-- **The probability integral transform of a minimum.** Let `X_i` be independent with atomless laws
`μ i` and distribution functions `F_i`. Then `1 - ∏ i, (1 - F_i (min_j X_j))` is uniform on
`[0, 1]`. -/
theorem map_one_sub_prod_one_sub_cdf_min [Nonempty ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NullSingletonClass (μ i)] :
    (Measure.pi μ).map (fun x => 1 - ∏ i, (1 - cdf (μ i) (univ.inf' univ_nonempty x))) =
      unifLaw := by
  have hmin : Measurable fun x : ι → ℝ => univ.inf' univ_nonempty x := measurable_min
  set ν := (Measure.pi μ).map fun x => univ.inf' univ_nonempty x
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmin.aemeasurable).2 inferInstance
  have hcdf : ⇑(cdf ν) = fun t => 1 - ∏ i, (1 - cdf (μ i) t) :=
    funext (TauCeti.Probability.cdf_map_min_pi μ)
  have : NullSingletonClass ν := (Measure.continuous_cdf_iff ν).1 <| by
    rw [hcdf]
    exact continuous_const.sub <| continuous_finsetProd _ fun i _ =>
      continuous_const.sub ((Measure.continuous_cdf_iff (μ i)).2 inferInstance)
  rw [← Measure.cdf_map_eq_volume_restrict ν, Measure.map_map (cdf ν).mono.measurable hmin, hcdf]
  rfl

/-- The coordinates of a point drawn from the uniform law on `[0, 1]^ι` lie in `[0, 1]`. -/
private theorem ae_forall_mem_Icc_pi_unif :
    ∀ᵐ x ∂Measure.pi fun _ : ι => unifLaw, ∀ i, x i ∈ Icc (0 : ℝ) 1 := by
  have : IsProbabilityMeasure unifLaw := ⟨by simp⟩
  exact ae_all_iff.2 fun i => (measurePreserving_eval (fun _ : ι => unifLaw) i)
    |>.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc)

/-- The minimum of a point of `[0, 1]^ι` lies in `[0, 1]`. -/
private theorem inf'_mem_Icc [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) :
    univ.inf' univ_nonempty x ∈ Icc (0 : ℝ) 1 :=
  ⟨(le_inf'_iff _ _).2 fun i _ => (hx i).1,
    (inf'_le _ (Finset.mem_univ (Classical.arbitrary ι))).trans (hx _).2⟩

/-- For i.i.d. uniform `[0, 1]` coordinates `x_i`, `i ∈ ι`, and `R = |ι| ≥ 1`, the variable
`V(x) = 1 - (1 - min_i x_i) ^ R` is uniform on `[0, 1]`. -/
theorem map_one_sub_pow_min_unif [Nonempty ι] :
    (Measure.pi fun _ : ι => unifLaw).map
      (fun x => 1 - (1 - univ.inf' univ_nonempty x) ^ Fintype.card ι) = unifLaw := by
  have : IsProbabilityMeasure unifLaw := ⟨by simp⟩
  refine (Measure.map_congr (ae_forall_mem_Icc_pi_unif.mono fun x hx => ?_)).trans
    (map_one_sub_prod_one_sub_cdf_min fun _ : ι => unifLaw)
  simp only [TauCeti.Probability.cdf_volume_restrict_Icc_zero_one (inf'_mem_Icc hx), prod_const,
    card_univ]

/-! ### Two variables with a common lower bound -/

section CommonLowerBound

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y b : Ω → ℝ}

/-- **First moment of a difference, by a common lower bound.** If `b ≤ X` and `b ≤ Y`, then
`E |X - Y| ≤ (E X - E b) + (E Y - E b)`. -/
theorem integral_abs_sub_le_of_ae_le (hX : Integrable X P) (hY : Integrable Y P)
    (hb : Integrable b P) (hbX : b ≤ᵐ[P] X) (hbY : b ≤ᵐ[P] Y) :
    ∫ ω, |X ω - Y ω| ∂P ≤ (∫ ω, X ω ∂P - ∫ ω, b ω ∂P) + (∫ ω, Y ω ∂P - ∫ ω, b ω ∂P) := by
  rw [← integral_sub' hX hb, ← integral_sub' hY hb, ← integral_add' (hX.sub hb) (hY.sub hb)]
  refine integral_mono_ae (hX.sub hY).abs ((hX.sub hb).add (hY.sub hb)) ?_
  filter_upwards [hbX, hbY] with ω h1 h2
  simp only [Pi.add_apply, Pi.sub_apply]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Second moment of a difference, by a common lower bound.** If `0 ≤ b ≤ X ≤ 1` and `b ≤ Y`,
then `E (X - Y)² ≤ (E X - E b) + (E Y² - E b²)`. -/
theorem integral_sq_sub_le_of_ae_le (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hb : MemLp b 2 P)
    (hX1 : Integrable X P) (hb1 : Integrable b P) (hb0 : 0 ≤ᵐ[P] b) (hbX : b ≤ᵐ[P] X)
    (hXle : ∀ᵐ ω ∂P, X ω ≤ 1) (hbY : b ≤ᵐ[P] Y) :
    ∫ ω, (X ω - Y ω) ^ 2 ∂P ≤
      (∫ ω, X ω ∂P - ∫ ω, b ω ∂P) + (∫ ω, Y ω ^ 2 ∂P - ∫ ω, b ω ^ 2 ∂P) := by
  have hY2 := hY.integrable_sq
  have hb2 := hb.integrable_sq
  rw [← integral_sub' hX1 hb1, ← integral_sub' hY2 hb2,
    ← integral_add' (hX1.sub hb1) (hY2.sub hb2)]
  refine integral_mono_ae (hX.sub hY).integrable_sq ((hX1.sub hb1).add (hY2.sub hb2)) ?_
  filter_upwards [hb0, hbX, hXle, hbY] with ω (h0 : 0 ≤ b ω) h1 h2 h3
  have hsq : (X ω - b ω) ^ 2 ≤ X ω - b ω :=
    pow_le_of_le_one (sub_nonneg.2 h1) (by linarith) two_ne_zero
  have hcross := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3)
  have hbY' := mul_nonneg h0 (sub_nonneg.2 h3)
  simp only [Pi.add_apply, Pi.sub_apply]
  linarith

end CommonLowerBound

/-! ### The three variables of the coupling -/

/-- `exp (-γ n m) ≤ exp (-γ (1 - (1 - m) ^ n))` for `m ≤ 1` and `γ ≥ 0`, by Bernoulli's
inequality. -/
private theorem exp_neg_mul_le_exp_neg_one_sub_pow {γ m : ℝ} (hγ : 0 ≤ γ) (hm : m ≤ 1) (n : ℕ) :
    exp (-(γ * n * m)) ≤ exp (-(γ * (1 - (1 - m) ^ n))) := by
  have hbern : 1 + n * -m ≤ (1 + -m) ^ n := one_add_mul_le_pow (by linarith) n
  rw [← sub_eq_add_neg] at hbern
  rw [exp_le_exp, neg_le_neg_iff, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hγ

/-- `((1 - m) ^ n) ^ γ ≤ exp (-γ n m)` for `m ≤ 1` and `γ ≥ 0`. -/
private theorem one_sub_pow_rpow_le_exp_neg {γ m : ℝ} (hγ : 0 ≤ γ) (hm : m ≤ 1) (n : ℕ) :
    ((1 - m) ^ n) ^ γ ≤ exp (-(γ * n * m)) := by
  have h0 : 0 ≤ 1 - m := sub_nonneg.2 hm
  calc ((1 - m) ^ n) ^ γ ≤ (exp (-m) ^ n) ^ γ :=
        rpow_le_rpow (pow_nonneg h0 n) (pow_le_pow_left₀ h0 (one_sub_le_exp_neg m) n) hγ
    _ = exp (-(γ * n * m)) := by rw [← exp_natCast_mul, ← exp_mul]; ring_nf

/-- `E (1 - U) ^ γ = 1 / (γ + 1)` for `U` uniform on `[0, 1]` and `γ > -1`. -/
theorem integral_one_sub_rpow_unif {γ : ℝ} (hγ : -1 < γ) :
    ∫ u, (1 - u) ^ γ ∂unifLaw = 1 / (γ + 1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun u => u ^ γ) 1, integral_rpow (Or.inl hγ)]
  simp [zero_rpow (by linarith : γ + 1 ≠ 0)]

/-- For the minimum `m` of `R = |ι|` independent uniform variables,
`1 / (γ + 1) ≤ E exp (-γ R m)`. -/
theorem one_div_add_one_le_integral_exp_neg_min [Nonempty ι] {γ : ℝ} (hγ : 0 ≤ γ) :
    1 / (γ + 1) ≤ ∫ x, exp (-(γ * Fintype.card ι * univ.inf' univ_nonempty x))
      ∂Measure.pi fun _ : ι => unifLaw := by
  have : IsProbabilityMeasure unifLaw := ⟨by simp⟩
  have hmin : Measurable fun x : ι → ℝ => univ.inf' univ_nonempty x := measurable_min
  have hV := integral_map (μ := Measure.pi fun _ : ι => unifLaw)
    (φ := fun x => 1 - (1 - univ.inf' univ_nonempty x) ^ Fintype.card ι)
    (f := fun u : ℝ => (1 - u) ^ γ) (by fun_prop) (by fun_prop)
  rw [map_one_sub_pow_min_unif, integral_one_sub_rpow_unif (by linarith)] at hV
  simp only [hV, sub_sub_cancel]
  refine integral_mono_of_nonneg ?_ (Integrable.of_bound (by fun_prop) 1 ?_) ?_
  all_goals filter_upwards [ae_forall_mem_Icc_pi_unif] with x hx
  · exact rpow_nonneg (pow_nonneg (sub_nonneg.2 (inf'_mem_Icc hx).2) _) _
  · rw [Real.norm_of_nonneg (exp_pos _).le]
    have := (inf'_mem_Icc hx).1
    exact exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  · exact one_sub_pow_rpow_le_exp_neg hγ (inf'_mem_Icc hx).2 _

/-- `E exp (-t U) ≤ 1 / t` for `U` uniform on `[0, 1]` and `t > 0`. -/
private theorem setIntegral_exp_neg_mul_le {t : ℝ} (ht : 0 < t) :
    ∫ u, exp (-(t * u)) ∂unifLaw ≤ 1 / t := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact TauCeti.integral_exp_neg_mul_le ht 1

/-- `exp (-t U)` is square integrable for `U` uniform on `[0, 1]` and `t ≥ 0`. -/
private theorem memLp_exp_neg_mul_unif {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun u : ℝ => exp (-(t * u))) 2 unifLaw :=
  MemLp.of_bound (by fun_prop) 1 <| (ae_restrict_mem measurableSet_Icc).mono fun u hu => by
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ht hu.1))

/-- For `R = |ι|` independent uniform variables, `S = ∑ i, exp (-γ R X_i)` satisfies
`E S ≤ 1 / γ` and `E S² ≤ 1 / (2 γ) + 1 / γ²`. -/
private theorem integral_sum_exp_neg_unif_le [Nonempty ι] {γ : ℝ} (hγ : 0 < γ) :
    ∫ x, ∑ i, exp (-(γ * Fintype.card ι * x i)) ∂(Measure.pi fun _ : ι => unifLaw) ≤ 1 / γ ∧
      ∫ x, (∑ i, exp (-(γ * Fintype.card ι * x i))) ^ 2 ∂(Measure.pi fun _ : ι => unifLaw) ≤
        1 / (2 * γ) + 1 / γ ^ 2 := by
  have : IsProbabilityMeasure unifLaw := ⟨by simp⟩
  have hR : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hf := memLp_exp_neg_mul_unif (mul_pos hγ hR).le
  have h1 : ∫ t, exp (-(γ * Fintype.card ι * t)) ∂unifLaw ≤ 1 / (γ * Fintype.card ι) :=
    setIntegral_exp_neg_mul_le (mul_pos hγ hR)
  have h2 : ∫ t, exp (-(γ * Fintype.card ι * t)) ^ 2 ∂unifLaw ≤
      1 / (2 * (γ * Fintype.card ι)) := by
    simpa only [← exp_natCast_mul, Nat.cast_ofNat, mul_neg, mul_assoc] using
      setIntegral_exp_neg_mul_le (mul_pos two_pos (mul_pos hγ hR))
  have h0 : 0 ≤ ∫ t, exp (-(γ * Fintype.card ι * t)) ∂unifLaw :=
    integral_nonneg fun _ => (exp_pos _).le
  constructor
  · rw [integral_sum_comp_eval_pi (hf.integrable one_le_two)]
    calc _ ≤ (Fintype.card ι : ℝ) * (1 / (γ * Fintype.card ι)) := by gcongr
      _ = 1 / γ := by field_simp
  · have h := integral_sq_sum_comp_mul_le hf ((abs_of_nonneg h0).trans_le h1) h2 fun _ : ι => 1
    simp only [mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul] at h
    exact h.trans_eq (by field_simp)

/-! ### The coupling -/

/-- `minWeight[ι, γ, x] = exp (-γ V(x))` with `V(x) = 1 - (1 - min_i x_i) ^ |ι|`. -/
local notation "minWeight[" ι ", " γ ", " x "]" =>
  exp (-(γ * (1 - (1 - univ.inf' univ_nonempty x) ^ Fintype.card ι)))

/-- `sumWeights[ι, γ, x] = ∑ i, exp (-γ |ι| x_i)`. -/
local notation "sumWeights[" ι ", " γ ", " x "]" => ∑ i : ι, exp (-(γ * Fintype.card ι * x i))

/-- `lowerBound[ι, γ, x] = exp (-γ |ι| min_i x_i)`, a lower bound of the two weights. -/
local notation "lowerBound[" ι ", " γ ", " x "]" =>
  exp (-(γ * Fintype.card ι * univ.inf' univ_nonempty x))

/-- Almost surely `exp (-γ R m) ≤ exp (-γ V) ≤ 1`. -/
private theorem ae_lowerBound_le_minWeight_le_one [Nonempty ι] {γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ᵐ x ∂Measure.pi fun _ : ι => unifLaw,
      lowerBound[ι, γ, x] ≤ minWeight[ι, γ, x] ∧ minWeight[ι, γ, x] ≤ 1 := by
  filter_upwards [ae_forall_mem_Icc_pi_unif] with x hx
  have hm := inf'_mem_Icc hx
  exact ⟨exp_neg_mul_le_exp_neg_one_sub_pow hγ hm.2 _,
    exp_le_one_iff.2 <| neg_nonpos.2 <| mul_nonneg hγ <| sub_nonneg.2 <|
      pow_le_one₀ (sub_nonneg.2 hm.2) (by linarith [hm.1])⟩

/-- `exp (-γ R m) ≤ ∑ i, exp (-γ R x_i)`, because the minimum `m` is one of the `x_i`. -/
private theorem lowerBound_le_sumWeights [Nonempty ι] (γ : ℝ) (x : ι → ℝ) :
    lowerBound[ι, γ, x] ≤ sumWeights[ι, γ, x] := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' univ_nonempty x
  rw [hi]
  exact single_le_sum (f := fun j => exp (-(γ * Fintype.card ι * x j)))
    (fun _ _ => (exp_pos _).le) (Finset.mem_univ i)

/-- The law of `exp (-γ V)` is the law of `exp (-γ X)` for `X` uniform on `[0, 1]`. -/
private theorem map_minWeight [Nonempty ι] (γ : ℝ) :
    (Measure.pi fun _ : ι => unifLaw).map (fun x => minWeight[ι, γ, x]) = weightLaw[γ] := by
  have hmin : Measurable fun x : ι → ℝ => univ.inf' univ_nonempty x := measurable_min
  conv_rhs => rw [← map_one_sub_pow_min_unif (ι := ι)]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- **The minimum coupling (Talagrand, Lemma 7.6.9).**
Let `X_i`, `i ∈ ι`, be i.i.d. uniform on `[0, 1]`, `R = |ι| ≥ 1` and `γ > 0`. Let
`m(x) = min_i x_i`, `Y(x) = exp (-γ (1 - (1 - m(x)) ^ R))` and `Y'(x) = ∑ i, exp (-γ R x_i)`. Then:
1. `Y` has the law `weightLaw[γ]` of `exp (-γ X)`;
2. `E |Y - Y'| ≤ 2 / (γ (γ + 1))` (hence `≤ 2 / γ²`);
3. `E (Y - Y')² ≤ 9 / (4 γ²)`.

This holds for every `γ > 0` and `R ≥ 1` (the book requires `γ ≥ 2`), with explicit constants,
and avoids the quantile coupling and area-exchange argument. -/
theorem map_exp_neg_min_coupling_and_integral_abs_sub_le [Nonempty ι] {γ : ℝ} (hγ : 0 < γ) :
    (Measure.pi fun _ : ι => unifLaw).map (fun x => minWeight[ι, γ, x]) = weightLaw[γ] ∧
      Integrable (fun x => |minWeight[ι, γ, x] - sumWeights[ι, γ, x]|)
        (Measure.pi fun _ => unifLaw) ∧
      ∫ x, |minWeight[ι, γ, x] - sumWeights[ι, γ, x]| ∂(Measure.pi fun _ => unifLaw) ≤
        2 / (γ * (γ + 1)) ∧
      Integrable (fun x => (minWeight[ι, γ, x] - sumWeights[ι, γ, x]) ^ 2)
        (Measure.pi fun _ => unifLaw) ∧
      ∫ x, (minWeight[ι, γ, x] - sumWeights[ι, γ, x]) ^ 2 ∂(Measure.pi fun _ => unifLaw) ≤
        9 / (4 * γ ^ 2) := by
  have : IsProbabilityMeasure unifLaw := ⟨by simp⟩
  have hmin : Measurable fun x : ι → ℝ => univ.inf' univ_nonempty x := measurable_min
  have hbY := ae_lowerBound_le_minWeight_le_one (ι := ι) hγ.le
  have hYL : MemLp (fun x => minWeight[ι, γ, x]) 2 (Measure.pi fun _ : ι => unifLaw) :=
    MemLp.of_bound (by fun_prop) 1 <| hbY.mono fun x h => by
      rw [Real.norm_of_nonneg (exp_pos _).le]; exact h.2
  have hbL : MemLp (fun x => lowerBound[ι, γ, x]) 2 (Measure.pi fun _ : ι => unifLaw) :=
    MemLp.of_bound (by fun_prop) 1 <| hbY.mono fun x h => by
      rw [Real.norm_of_nonneg (exp_pos _).le]; exact h.1.trans h.2
  have hY'L : MemLp (fun x => sumWeights[ι, γ, x]) 2 (Measure.pi fun _ : ι => unifLaw) :=
    memLp_finsetSum _ fun i _ => (memLp_exp_neg_mul_unif (by positivity)).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι => unifLaw) i)
  have hY1 := hYL.integrable one_le_two
  have hb1 := hbL.integrable one_le_two
  have hY'1 := hY'L.integrable one_le_two
  -- The moments of the three variables
  have hEY : ∫ x : ι → ℝ, minWeight[ι, γ, x] ∂(Measure.pi fun _ => unifLaw) ≤ 1 / γ := by
    have h := integral_map_exp_neg_mul_le hγ
    rwa [← map_minWeight (ι := ι), integral_map (by fun_prop) (by fun_prop)] at h
  have hEb := one_div_add_one_le_integral_exp_neg_min (ι := ι) hγ.le
  have hEb2 : 1 / (2 * γ + 1) ≤
      ∫ x : ι → ℝ, lowerBound[ι, γ, x] ^ 2 ∂(Measure.pi fun _ => unifLaw) := by
    simpa only [← exp_natCast_mul, Nat.cast_ofNat, mul_neg, mul_assoc] using
      one_div_add_one_le_integral_exp_neg_min (ι := ι) (mul_nonneg zero_le_two hγ.le)
  obtain ⟨hEY', hEY'2⟩ := integral_sum_exp_neg_unif_le (ι := ι) hγ
  refine ⟨map_minWeight γ, (hY1.sub hY'1).abs, ?_, (hYL.sub hY'L).integrable_sq, ?_⟩
  · refine (integral_abs_sub_le_of_ae_le hY1 hY'1 hb1 (hbY.mono fun _ h => h.1)
      (.of_forall (lowerBound_le_sumWeights (ι := ι) γ))).trans ?_
    calc _ ≤ (1 / γ - 1 / (γ + 1)) + (1 / γ - 1 / (γ + 1)) := by gcongr
      _ = 2 / (γ * (γ + 1)) := by field_simp; ring
  · refine (integral_sq_sub_le_of_ae_le hYL hY'L hbL hY1 hb1 (.of_forall fun _ => (exp_pos _).le)
      (hbY.mono fun _ h => h.1) (hbY.mono fun _ h => h.2)
      (.of_forall (lowerBound_le_sumWeights (ι := ι) γ))).trans ?_
    calc _ ≤ (1 / γ - 1 / (γ + 1)) + (1 / (2 * γ) + 1 / γ ^ 2 - 1 / (2 * γ + 1)) := by gcongr
      _ = 1 / (γ * (γ + 1)) + (1 / (2 * γ * (2 * γ + 1)) + 1 / γ ^ 2) := by field_simp; ring
      _ ≤ 1 / (γ * γ) + (1 / (2 * γ * (2 * γ)) + 1 / γ ^ 2) := by gcongr <;> linarith
      _ = 9 / (4 * γ ^ 2) := by field_simp; ring

end ProbabilityTheory
