/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannel
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.EntropyMixtureSideInformation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GaussianOutputEntropy
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SignalPlusNoiseLaw
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Comparison of two models with bounded densities and a Gaussian side channel

A hidden variable `ω` has the law `P`, and a known variable `t`, for example a design, has the law
`τ`. There are two kinds of observations. The observations `y k` are independent given `t` and `ω`,
with the bounded densities `a k t · ω`. The observations `s j` are the signals `V j (t, ω)` plus
independent standard Gaussian noise. They form a side channel. The density of all data is
`Z = ∫ (∏ k, a k t (y k) ω) * exp (∑ j, (s j * V j (t, ω) - V j (t, ω) ^ 2 / 2)) ∂P`.

This file compares the integrals of `Z * log Z` for two such models. The densities enter through
their distance in `L¹`, and the signals of the side channel through their distance in `L²`. The
densities can be zero and the signals can be unbounded. First the densities are changed, and the
side channel is a part of the side information. Then the signals are changed, and the density of the
observations `y` is a weight of the joint law of the known and the hidden variables.

## Main results

* `ProbabilityTheory.integrable_mul_log_integral_prod_mul_exp`: `Z * log Z` is integrable.
* `ProbabilityTheory.abs_integral_integral_prod_mul_exp_mul_log_sub_le`: the comparison.

## References

* No source found for these statements.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {T Ω κ J : Type*} [MeasurableSpace T] [MeasurableSpace Ω] [Fintype κ] [Fintype J]
  {E : κ → Type*} [∀ k, MeasurableSpace (E k)] {ρ : ∀ k, Measure (E k)} [∀ k, IsFiniteMeasure (ρ k)]
  {τ : Measure T} {P : Measure Ω} {a b : ∀ k, T → E k → Ω → ℝ} {V V' : J → T × Ω → ℝ} {K : ℝ}

/-- The density of the observations `y k` is measurable in all variables. -/
private theorem measurable_prod_density
    (ham : ∀ k, Measurable fun p : (T × E k) × Ω => a k p.1.1 p.1.2 p.2) :
    Measurable fun q : (T × (∀ k, E k)) × Ω => ∏ k, a k q.1.1 (q.1.2 k) q.2 :=
  Finset.measurable_fun_prod _ fun k _ => (ham k).comp
    (f := fun q : (T × (∀ k, E k)) × Ω => ((q.1.1, q.1.2 k), q.2)) (by fun_prop)

omit [MeasurableSpace T] [MeasurableSpace Ω] [∀ k, MeasurableSpace (E k)] in
/-- The density of the observations `y k` is at most `K ^ card κ`. -/
private theorem prod_density_mem_Icc (ha : ∀ k t y ω, a k t y ω ∈ Icc 0 K) (t : T) (y : ∀ k, E k)
    (ω : Ω) : ∏ k, a k t (y k) ω ∈ Icc 0 (K ^ Fintype.card κ) :=
  ⟨Finset.prod_nonneg fun _ _ => (ha _ _ _ _).1, (Finset.prod_le_prod₀
    (fun _ _ => (ha _ _ _ _).1) fun _ _ => (ha _ _ _ _).2).trans_eq (by simp)⟩

variable [IsProbabilityMeasure τ] [IsProbabilityMeasure P]

/-- A function of `t` and `ω` has the same mean for the joint law of all variables `t`, `y`, `ω`. -/
private theorem integrable_and_integral_prod_density_mul
    (ham : ∀ k, Measurable fun p : (T × E k) × Ω => a k p.1.1 p.1.2 p.2)
    (ha : ∀ k t y ω, a k t y ω ∈ Icc 0 K) (ha1 : ∀ k t ω, ∫ y, a k t y ω ∂ρ k = 1) {D : T × Ω → ℝ}
    (hD : Integrable D (τ.prod P)) :
    Integrable (fun q : (T × (∀ k, E k)) × Ω => (∏ k, a k q.1.1 (q.1.2 k) q.2) * D (q.1.1, q.2))
      ((τ.prod (Measure.pi ρ)).prod P) ∧
    ∫ q : (T × (∀ k, E k)) × Ω, (∏ k, a k q.1.1 (q.1.2 k) q.2) * D (q.1.1, q.2)
      ∂(τ.prod (Measure.pi ρ)).prod P = ∫ p, D p ∂τ.prod P := by
  have hr := measurePreserving_prodRightComm τ P (Measure.pi ρ)
  have hi : Integrable (fun q : (T × (∀ k, E k)) × Ω =>
      (∏ k, a k q.1.1 (q.1.2 k) q.2) * D (q.1.1, q.2)) ((τ.prod (Measure.pi ρ)).prod P) :=
    ((measurePreserving_prodRightComm τ (Measure.pi ρ) P).integrable_comp_of_integrable
      (hD.comp_fst (Measure.pi ρ))).bdd_mul (c := K ^ Fintype.card κ)
        (measurable_prod_density ham).aestronglyMeasurable (.of_forall fun q =>
          (norm_of_nonneg (prod_density_mem_Icc ha _ _ _).1).trans_le
            (prod_density_mem_Icc ha _ _ _).2)
  refine ⟨hi, (hr.integral_comp_of_aestronglyMeasurable hi.aestronglyMeasurable).symm.trans ?_⟩
  refine (integral_prod _ (hr.integrable_comp_of_integrable hi)).trans
    (integral_congr_ae (.of_forall fun p => ?_))
  have h (p : T × Ω) : ∫ y : (∀ k, E k), ∏ k, a k p.1 (y k) p.2 ∂Measure.pi ρ = 1 := by
    rw [integral_fintype_prod_eq_prod (μ := ρ) fun k y => a k p.1 y p.2]
    simp [ha1]
  exact (integral_mul_const (D p) _).trans (by rw [h p, one_mul])

/-- **The integrand `Z * log Z` is integrable** if the densities of the observations `y k` are
bounded and the signals of the side channel are square-integrable. -/
theorem integrable_mul_log_integral_prod_mul_exp
    (ham : ∀ k, Measurable fun p : (T × E k) × Ω => a k p.1.1 p.1.2 p.2)
    (ha : ∀ k t y ω, a k t y ω ∈ Icc 0 K) (ha1 : ∀ k t ω, ∫ y, a k t y ω ∂ρ k = 1)
    (hV : ∀ j, Measurable (V j)) (h2 : ∀ j, MemLp (V j) 2 (τ.prod P)) :
    Integrable (fun p : (T × (∀ k, E k)) × (J → ℝ) =>
      (∫ ω, (∏ k, a k p.1.1 (p.1.2 k) ω) *
        exp (∑ j, (p.2 j * V j (p.1.1, ω) - V j (p.1.1, ω) ^ 2 / 2)) ∂P) *
      log (∫ ω, (∏ k, a k p.1.1 (p.1.2 k) ω) *
        exp (∑ j, (p.2 j * V j (p.1.1, ω) - V j (p.1.1, ω) ^ 2 / 2)) ∂P))
      ((τ.prod (Measure.pi ρ)).prod (Measure.pi fun _ => gaussianReal 0 1)) := by
  have hm := measurable_prod_density ham
  have h := integrable_and_integral_prod_density_mul ham ha ha1 (τ := τ) (P := P)
    (integrable_const 1)
  simp only [mul_one] at h
  refine integrable_mul_log_integral_weight_mul_exp (τ := τ.prod (Measure.pi ρ)) (P := P)
    (W := fun q => ∏ k, a k q.1.1 (q.1.2 k) q.2) (V := fun j q => V j (q.1.1, q.2)) hm
    (fun q => (prod_density_mem_Icc ha _ _ _).1) h.1
    (.of_bound (hm.mul hm.log).aestronglyMeasurable (1 + (K ^ Fintype.card κ) ^ 2)
      (.of_forall fun q => ?_)) (fun j => (hV j).comp (by fun_prop)) fun j =>
        (integrable_and_integral_prod_density_mul ham ha ha1 (h2 j).integrable_sq).1
  obtain ⟨h0, h1⟩ := prod_density_mem_Icc ha q.1.1 q.1.2 q.2
  exact (abs_mul_log_le_one_add_sq _).trans (add_le_add_right (pow_le_pow_left₀ h0 h1 2) 1)

/-- The comparison of two models with the same densities of the observations `y k`. -/
private theorem abs_integral_integral_sub_le_of_signal
    (ham : ∀ k, Measurable fun p : (T × E k) × Ω => a k p.1.1 p.1.2 p.2)
    (ha : ∀ k t y ω, a k t y ω ∈ Icc 0 K) (ha1 : ∀ k t ω, ∫ y, a k t y ω ∂ρ k = 1)
    (hV : ∀ j, Measurable (V j)) (hV' : ∀ j, Measurable (V' j))
    (h2 : ∀ j, MemLp (V j) 2 (τ.prod P)) (h2' : ∀ j, MemLp (V' j) 2 (τ.prod P)) :
    |∫ p : T × (J → ℝ), ∫ y : (∀ k, E k), (∫ ω, (∏ k, a k p.1 (y k) ω) *
          exp (∑ j, (p.2 j * V j (p.1, ω) - V j (p.1, ω) ^ 2 / 2)) ∂P) *
        log (∫ ω, (∏ k, a k p.1 (y k) ω) *
          exp (∑ j, (p.2 j * V j (p.1, ω) - V j (p.1, ω) ^ 2 / 2)) ∂P) ∂(Measure.pi ρ)
            ∂τ.prod (Measure.pi fun _ => gaussianReal 0 1) -
      ∫ p : T × (J → ℝ), ∫ y : (∀ k, E k), (∫ ω, (∏ k, a k p.1 (y k) ω) *
          exp (∑ j, (p.2 j * V' j (p.1, ω) - V' j (p.1, ω) ^ 2 / 2)) ∂P) *
        log (∫ ω, (∏ k, a k p.1 (y k) ω) *
          exp (∑ j, (p.2 j * V' j (p.1, ω) - V' j (p.1, ω) ^ 2 / 2)) ∂P) ∂(Measure.pi ρ)
            ∂τ.prod (Measure.pi fun _ => gaussianReal 0 1)| ≤
      √(∑ j, ∫ p, V j p ^ 2 ∂τ.prod P + ∑ j, ∫ p, V' j p ^ 2 ∂τ.prod P) *
        √(∑ j, ∫ p, (V j p - V' j p) ^ 2 ∂τ.prod P) := by
  have hm := measurable_prod_density ham
  have h1 := integrable_and_integral_prod_density_mul ham ha ha1 (τ := τ) (P := P)
    (integrable_const 1)
  simp only [mul_one] at h1
  have hr := measurePreserving_prodRightComm τ (Measure.pi fun _ : J => gaussianReal 0 1)
    (Measure.pi ρ)
  -- the order of the integrals over `y` and over the side channel
  have h3 {U : J → T × Ω → ℝ} (hU : ∀ j, Measurable (U j)) (hU2 : ∀ j, MemLp (U j) 2 (τ.prod P)) :=
    have hi := integrable_mul_log_integral_prod_mul_exp ham ha ha1 hU hU2
    ((integral_prod _ (hr.integrable_comp_of_integrable hi)).symm.trans
      (hr.integral_comp_of_aestronglyMeasurable hi.aestronglyMeasurable)).trans (integral_prod _ hi)
  have h4 {U : J → T × Ω → ℝ} (hU2 : ∀ j, MemLp (U j) 2 (τ.prod P)) (j : J) :=
    integrable_and_integral_prod_density_mul ham ha ha1 (hU2 j).integrable_sq
  have h := abs_integral_integral_weight_mul_log_sub_le (τ := τ.prod (Measure.pi ρ)) (P := P)
    (W := fun q => ∏ k, a k q.1.1 (q.1.2 k) q.2) (V := fun j q => V j (q.1.1, q.2))
    (V' := fun j q => V' j (q.1.1, q.2)) hm
    (fun q => (prod_density_mem_Icc ha _ _ _).1) h1.1
    (.of_bound (hm.mul hm.log).aestronglyMeasurable (1 + (K ^ Fintype.card κ) ^ 2)
      (.of_forall fun q => (abs_mul_log_le_one_add_sq _).trans (add_le_add_right (pow_le_pow_left₀
        (prod_density_mem_Icc ha _ _ _).1 (prod_density_mem_Icc ha _ _ _).2 2) 1)))
    (fun j => (hV j).comp (by fun_prop)) (fun j => (hV' j).comp (by fun_prop))
    (fun j => (h4 h2 j).1) fun j => (h4 h2' j).1
  have h5 (j : J) := (h4 (U := fun j p => V j p - V' j p) (fun j => (h2 j).sub (h2' j)) j).2
  simp only [fun j => (h4 h2 j).2, fun j => (h4 h2' j).2, h5] at h
  rw [← h3 hV h2, ← h3 hV' h2'] at h
  exact h

/-- **Comparison of two models with bounded densities and a Gaussian side channel.** In the first
model the observations `y k` have the densities `a k t · ω`, and the side channel has the signals
`V j (t, ω)`. In the second model these are `b k t · ω` and `V' j (t, ω)`. The densities are at most
`K` with respect to finite measures `ρ k`, and the signals are square-integrable. The integrals of
`Z * log Z` for the densities `Z` of all data differ by at most the sum of two terms. The first is a
constant times the sum over `k` of the square roots of the mean distances of `a k` and `b k` in
`L¹`. The second is the square root of the sum of the second moments of all signals times the
distance of the signals in `L²`. -/
theorem abs_integral_integral_prod_mul_exp_mul_log_sub_le (hK : 1 ≤ K)
    (ham : ∀ k, Measurable fun p : (T × E k) × Ω => a k p.1.1 p.1.2 p.2)
    (hbm : ∀ k, Measurable fun p : (T × E k) × Ω => b k p.1.1 p.1.2 p.2)
    (ha : ∀ k t y ω, a k t y ω ∈ Icc 0 K) (hb : ∀ k t y ω, b k t y ω ∈ Icc 0 K)
    (ha1 : ∀ k t ω, ∫ y, a k t y ω ∂ρ k = 1) (hb1 : ∀ k t ω, ∫ y, b k t y ω ∂ρ k = 1)
    (hV : ∀ j, Measurable (V j)) (hV' : ∀ j, Measurable (V' j))
    (h2 : ∀ j, MemLp (V j) 2 (τ.prod P)) (h2' : ∀ j, MemLp (V' j) 2 (τ.prod P)) :
    |∫ p : T × (J → ℝ), ∫ y : (∀ k, E k), (∫ ω, (∏ k, a k p.1 (y k) ω) *
          exp (∑ j, (p.2 j * V j (p.1, ω) - V j (p.1, ω) ^ 2 / 2)) ∂P) *
        log (∫ ω, (∏ k, a k p.1 (y k) ω) *
          exp (∑ j, (p.2 j * V j (p.1, ω) - V j (p.1, ω) ^ 2 / 2)) ∂P) ∂(Measure.pi ρ)
            ∂τ.prod (Measure.pi fun _ => gaussianReal 0 1) -
      ∫ p : T × (J → ℝ), ∫ y : (∀ k, E k), (∫ ω, (∏ k, b k p.1 (y k) ω) *
          exp (∑ j, (p.2 j * V' j (p.1, ω) - V' j (p.1, ω) ^ 2 / 2)) ∂P) *
        log (∫ ω, (∏ k, b k p.1 (y k) ω) *
          exp (∑ j, (p.2 j * V' j (p.1, ω) - V' j (p.1, ω) ^ 2 / 2)) ∂P) ∂(Measure.pi ρ)
            ∂τ.prod (Measure.pi fun _ => gaussianReal 0 1)| ≤
      (1 + √K * (1 + log K)) * ∑ k, √((ρ k).real univ) *
          √(∫ p : T × Ω, ∫ y, |a k p.1 y p.2 - b k p.1 y p.2| ∂ρ k ∂τ.prod P) +
        √(∑ j, ∫ p, V j p ^ 2 ∂τ.prod P + ∑ j, ∫ p, V' j p ^ 2 ∂τ.prod P) *
          √(∑ j, ∫ p, (V j p - V' j p) ^ 2 ∂τ.prod P) := by
  refine (abs_sub_le _ _ _).trans (add_le_add ?_
    (abs_integral_integral_sub_le_of_signal hbm hb hb1 hV hV' h2 h2'))
  have hVm : Measurable fun p j => V j p := .of_eval hV
  have hs : MeasurePreserving (fun q : (T × (J → ℝ)) × Ω => (q.1.2, (q.1.1, q.2)))
      ((τ.prod (Measure.pi fun _ => gaussianReal 0 1)).prod P)
      ((Measure.pi fun _ => gaussianReal 0 1).prod (τ.prod P)) :=
    (measurePreserving_prodAssoc _ _ _).comp (Measure.measurePreserving_swap.prod (.id P))
  -- the side channel has the mean one
  have hR {D : T × Ω → ℝ} (hD : Integrable D (τ.prod P)) :
      Integrable (fun q : (T × (J → ℝ)) × Ω => D (q.1.1, q.2) *
        exp (∑ j, (q.1.2 j * V j (q.1.1, q.2) - V j (q.1.1, q.2) ^ 2 / 2)))
          ((τ.prod (Measure.pi fun _ => gaussianReal 0 1)).prod P) ∧
      ∫ p : T × (J → ℝ), ∫ ω, exp (∑ j, (p.2 j * V j (p.1, ω) - V j (p.1, ω) ^ 2 / 2)) * D (p.1, ω)
        ∂P ∂τ.prod (Measure.pi fun _ => gaussianReal 0 1) = ∫ p, D p ∂τ.prod P := by
    have h := integrable_and_integral_mul_exp_signal_pi_gaussianReal hVm hD
    have hi := hs.integrable_comp_of_integrable h.1
    refine ⟨hi, ?_⟩
    simp only [mul_comm (exp _)]
    exact (integral_prod _ hi).symm.trans
      ((hs.integral_comp_of_aestronglyMeasurable h.1.aestronglyMeasurable).trans h.2)
  have h1 := hR (integrable_const 1)
  simp only [one_mul, mul_one, integral_const, probReal_univ, smul_eq_mul] at h1
  have h := abs_integral_integral_pi_mixture_mul_log_sub_le (ρ := ρ)
    (τ := τ.prod (Measure.pi fun _ : J => gaussianReal 0 1)) (μ := P)
    (a := fun k p y ω => a k p.1 y ω) (b := fun k p y ω => b k p.1 y ω)
    (R := fun p ω => exp (∑ j, (p.2 j * V j (p.1, ω) - V j (p.1, ω) ^ 2 / 2))) hK
    (fun k => (ham k).comp (f := fun q : ((T × (J → ℝ)) × E k) × Ω => ((q.1.1.1, q.1.2), q.2))
      (by fun_prop))
    (fun k => (hbm k).comp (f := fun q : ((T × (J → ℝ)) × E k) × Ω => ((q.1.1.1, q.1.2), q.2))
      (by fun_prop))
    (fun _ _ _ _ => ha _ _ _ _) (fun _ _ _ _ => hb _ _ _ _) (fun _ _ _ => ha1 _ _ _)
    (fun _ _ _ => hb1 _ _ _) (by fun_prop) (fun _ _ => (exp_pos _).le) h1.1
  refine h.trans_eq (congrArg _ (Finset.sum_congr rfl fun k _ => congrArg _ ?_))
  have hr : Measurable fun q : (T × Ω) × E k => ((q.1.1, q.2), q.1.2) := by fun_prop
  have hD : Integrable (fun p : T × Ω => ∫ y, |a k p.1 y p.2 - b k p.1 y p.2| ∂ρ k) (τ.prod P) :=
    .of_bound (((ham k).comp hr).sub
      ((hbm k).comp hr)).stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      (K * (ρ k).real univ) (.of_forall fun p => norm_integral_le_of_norm_le_const
        (.of_forall fun y => (abs_abs _).trans_le (abs_sub_le_of_nonneg_of_le (ha _ _ _ _).1
          (ha _ _ _ _).2 (hb _ _ _ _).1 (hb _ _ _ _).2)))
  rw [h1.2, sqrt_one, one_mul, (hR hD).2]

end ProbabilityTheory
