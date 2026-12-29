/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.AddedSpinLimit
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Hyperbolic
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiNeg
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.MonotoneLawConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianMomentBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingCavityIdentity
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProbabilityMeasureLimit
import TauCeti.Probability.ProductMeasure
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPattern
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula

/-!
# One more spin needs the Ghirlanda–Guerra identities

`SpinGlasses.exists_tendsto_stepPathConjugate_eq_of_added_spin` computes the free energy of an added
spin for general finite systems. It assumes that the limit law of the overlaps has the
Ghirlanda–Guerra identities. This file shows that the other assumptions are not enough.

The systems have two states of equal weight. The configurations are the pairs `(a, j)` with `a ∈ {0,
1}` and `j ≤ n`, and the energy is `0`. The overlap is `1` for equal configurations, `q` for
different configurations of the same state, and `0` for different states. The field on the new spin
is `10 t a` in the state `a`, for independent standard Gaussian variables `t 0`, `t 1`. The number
`q` is determined by the assumption that the new spin is exchangeable with the old spins. The
formula would give a negative number for the Ising entropy, which is nonnegative.

## Main results

* `SpinGlasses.exists_added_spin_formula_lt_isingEntropy`: the counterexample.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction Topology

namespace SpinGlasses

/-- The Gaussian law of the two fields. -/
local notation "γ₂" => Measure.pi fun _ : Fin 2 => gaussianReal 0 1

/-- The configurations: a state and a point in it. -/
local notation "Conf[" n "]" => Fin 2 × Fin (n + 1)

/-- The value `d₁` for equal configurations, `d` for different configurations of the same state, and
`d₀` for different states. The overlap has the values `1`, `q`, `0`. -/
local notation "pairValue[" d₁ ", " d ", " d₀ ", " s ", " s' "]" =>
  ite (Prod.fst s = Prod.fst s') (ite (s = s') (d₁ : ℝ) d) d₀

/-- The vector of the field on the new spin. -/
local notation "fieldVec[" s "]" => (Pi.single (Prod.fst s) (10 : ℝ) : Fin 2 → ℝ)

section Averages

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Two replicas in a system without energy after an Ising spin with the field `L` is added. -/
private theorem integral_pi_added_spin (L : α → ℝ) (g : α → α → ℝ) :
    ∫ σ : Fin 2 → α × ℤˣ, g (σ 0).1 (σ 1).1 * ((((σ 0).2 : ℤ) : ℝ) * (((σ 1).2 : ℤ) : ℝ))
        ∂(Measure.pi fun _ => Measure.count.tilted fun x : α × ℤˣ => ((x.2 : ℤ) : ℝ) * L x.1) =
      (∑ a, ∑ b, g a b * (Real.sinh (L a) * Real.sinh (L b))) / (∑ a, Real.cosh (L a)) ^ 2 ∧
    ∫ σ : Fin 2 → α × ℤˣ, g (σ 0).1 (σ 1).1
        ∂(Measure.pi fun _ => Measure.count.tilted fun x : α × ℤˣ => ((x.2 : ℤ) : ℝ) * L x.1) =
      (∑ a, ∑ b, g a b * (Real.cosh (L a) * Real.cosh (L b))) / (∑ a, Real.cosh (L a)) ^ 2 := by
  have hc (a : α) : Real.exp (L a) + Real.exp (-L a) = 2 * Real.cosh (L a) := by
    rw [Real.cosh_eq]; ring
  have hZ : 0 < ∑ a, Real.cosh (L a) :=
    Finset.sum_pos (fun a _ => Real.cosh_pos _) Finset.univ_nonempty
  constructor
  · rw [integral_pi_fin_two_count_tilted (fun x : α × ℤˣ => ((x.2 : ℤ) : ℝ) * L x.1)
      fun x y => g x.1 y.1 * (((x.2 : ℤ) : ℝ) * ((y.2 : ℤ) : ℝ))]
    simp only [Fintype.sum_prod_type, sum_units_int, Units.val_one, Units.val_neg, Int.cast_one,
      Int.cast_neg, one_mul, neg_mul, hc, ← Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Real.sinh_eq, Real.sinh_eq]
    field_simp
    ring
  · rw [integral_pi_fin_two_count_tilted (fun x : α × ℤˣ => ((x.2 : ℤ) : ℝ) * L x.1)
      fun x y => g x.1 y.1]
    simp only [Fintype.sum_prod_type, sum_units_int, Units.val_one, Units.val_neg, Int.cast_one,
      Int.cast_neg, one_mul, neg_mul, hc, ← Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Real.cosh_eq, Real.cosh_eq]
    field_simp

end Averages

/-- A double sum over the configurations. -/
private theorem sum_pairValue (n : ℕ) (d₁ d d₀ : ℝ) (c : Fin 2 → ℝ) :
    ∑ s : Conf[n], ∑ s' : Conf[n], pairValue[d₁, d, d₀, s, s'] * (c s.1 * c s'.1) =
      (n + 1) * (d₁ + n * d) * (c 0 ^ 2 + c 1 ^ 2) + 2 * (n + 1) ^ 2 * d₀ * (c 0 * c 1) := by
  have h (j : Fin (n + 1)) : ∑ j' : Fin (n + 1), ite (j = j') d₁ d = d₁ + n * d := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sum_congr rfl fun j' hj' =>
      ite_eq_right (Finset.ne_of_mem_erase hj').symm]
    simp
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Prod.mk.injEq, true_and, ite_true,
    ← Finset.sum_mul, h]
  simp
  ring

/-- The Gaussian mean of `sinh (10 t₀) sinh (10 t₁) / (cosh (10 t₀) + cosh (10 t₁))²` is `0`. -/
private theorem integral_sinh_mul_sinh_div_eq_zero :
    ∫ t, Real.sinh (10 * t 0) * Real.sinh (10 * t 1) /
      (Real.cosh (10 * t 0) + Real.cosh (10 * t 1)) ^ 2 ∂γ₂ = 0 := by
  have h := (measurePreserving_units_zsmul_pi (fun _ : Fin 2 => gaussianReal 0 1)
    ![-1, 1]).integral_comp (MeasurableEquiv.measurableEmbedding
      (MeasurableEquiv.piCongrRight fun i => MeasurableEquiv.smul (![-1, 1] i : ℤˣ)))
      fun t => Real.sinh (10 * t 0) * Real.sinh (10 * t 1) /
        (Real.cosh (10 * t 0) + Real.cosh (10 * t 1)) ^ 2
  simp [integral_neg, neg_div] at h
  linarith

/-- The mean of `(f(10 t₀)² + f(10 t₁)²) / (cosh (10 t₀) + cosh (10 t₁))²`. -/
local notation "stateMean[" f "]" => ∫ t, ((f : ℝ → ℝ) (10 * t 0) ^ 2 + f (10 * t 1) ^ 2) /
  (Real.cosh (10 * t 0) + Real.cosh (10 * t 1)) ^ 2 ∂γ₂

private theorem integrable_div_cosh_sq {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g)
    (h : ∀ t, |g t| ≤ (Real.cosh (10 * t 0) + Real.cosh (10 * t 1)) ^ 2) :
    Integrable (fun t => g t / (Real.cosh (10 * t 0) + Real.cosh (10 * t 1)) ^ 2) γ₂ := by
  have hp (t : Fin 2 → ℝ) : 0 < (Real.cosh (10 * t 0) + Real.cosh (10 * t 1)) ^ 2 :=
    pow_pos (add_pos (Real.cosh_pos _) (Real.cosh_pos _)) 2
  have hc : Continuous fun t : Fin 2 → ℝ => (Real.cosh (10 * t 0) + Real.cosh (10 * t 1)) ^ 2 :=
    ((Real.continuous_cosh.comp (by fun_prop)).add (Real.continuous_cosh.comp (by fun_prop))).pow 2
  refine .of_bound (hg.div hc fun t => (hp t).ne').aestronglyMeasurable 1 (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hp t)]
  exact (div_le_one (hp t)).2 (h t)

private theorem abs_sinh_mul_sinh_le (x y : ℝ) :
    |Real.sinh x * Real.sinh y| ≤ (Real.cosh x + Real.cosh y) ^ 2 := by
  have hx := Real.cosh_pos x
  have hy := Real.cosh_pos y
  rw [abs_mul]
  exact (mul_le_mul (Real.abs_sinh_le_cosh x) (Real.abs_sinh_le_cosh y) (abs_nonneg _) hx.le).trans
    (by nlinarith)

private theorem integrable_stateMean {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ x, |f x| ≤ Real.cosh x) :
    Integrable (fun t => (f (10 * t 0) ^ 2 + f (10 * t 1) ^ 2) /
      (Real.cosh (10 * t 0) + Real.cosh (10 * t 1)) ^ 2) γ₂ := by
  refine integrable_div_cosh_sq (((hf.comp (by fun_prop)).pow 2).add
    ((hf.comp (by fun_prop)).pow 2)) fun t => ?_
  have h2 (x : ℝ) : f x ^ 2 ≤ Real.cosh x ^ 2 := sq_le_sq' (abs_le.1 (h x)).1 (abs_le.1 (h x)).2
  rw [abs_of_nonneg (by positivity)]
  nlinarith [h2 (10 * t 0), h2 (10 * t 1), Real.cosh_pos (10 * t 0), Real.cosh_pos (10 * t 1)]

private theorem stateMean_bounds :
    0 < stateMean[Real.sinh] ∧ stateMean[Real.sinh] ≤ stateMean[Real.cosh] := by
  have hi := integrable_stateMean Real.continuous_sinh Real.abs_sinh_le_cosh
  have hp (t : Fin 2 → ℝ) : 0 < (Real.cosh (10 * t 0) + Real.cosh (10 * t 1)) ^ 2 :=
    pow_pos (add_pos (Real.cosh_pos _) (Real.cosh_pos _)) 2
  refine ⟨?_, integral_mono hi (integrable_stateMean Real.continuous_cosh fun x =>
    (abs_of_pos (Real.cosh_pos x)).le) fun t => ?_⟩
  · refine (integral_pos_iff_support_of_nonneg (fun t => by positivity) hi).2 ?_
    have hz : γ₂ {t | t 0 = 0} = 0 := by
      have h := (measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) 0).measure_preimage
        (measurableSet_singleton (0 : ℝ)).nullMeasurableSet
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      rwa [measure_singleton] at h
    have h1 : γ₂ {t | t 0 = 0}ᶜ = 1 := by
      rw [prob_compl_eq_one_sub (measurableSet_eq_fun (by fun_prop) (by fun_prop)), hz, tsub_zero]
    have h2 : 0 < γ₂ {t | t 0 = 0}ᶜ := h1 ▸ one_pos
    refine h2.trans_le (measure_mono fun t ht => ?_)
    have hs : Real.sinh (10 * t 0) ≠ 0 := Real.sinh_ne_zero.2 (mul_ne_zero (by norm_num) ht)
    exact (div_pos (by positivity) (hp t)).ne'
  · have h2 (x : ℝ) : Real.sinh x ^ 2 ≤ Real.cosh x ^ 2 := by rw [Real.cosh_sq]; linarith
    exact div_le_div_of_nonneg_right (add_le_add (h2 _) (h2 _)) (hp t).le

/-- The two averages in the exchange condition differ by a multiple of `1 / (n + 1)`, if `q` is the
quotient of the two means `stateMean`. -/
private theorem exchange_sub_eq {q : ℝ} (hq : stateMean[Real.sinh] = q * stateMean[Real.cosh])
    (d₁ d d₀ : ℝ) (n : ℕ) :
    ∫ t, ∫ σ : Fin 2 → Conf[n] × ℤˣ, pairValue[d₁, d, d₀, (σ 0).1, (σ 1).1] *
          ((((σ 0).2 : ℤ) : ℝ) * (((σ 1).2 : ℤ) : ℝ))
        ∂(Measure.pi fun _ => Measure.count.tilted fun x : Conf[n] × ℤˣ =>
          ((x.2 : ℤ) : ℝ) * (10 * t x.1.1)) ∂γ₂ -
      ∫ t, ∫ σ : Fin 2 → Conf[n] × ℤˣ, pairValue[d₁, d * q, 0, (σ 0).1, (σ 1).1]
        ∂(Measure.pi fun _ => Measure.count.tilted fun x : Conf[n] × ℤˣ =>
          ((x.2 : ℤ) : ℝ) * (10 * t x.1.1)) ∂γ₂ =
      d₁ * (stateMean[Real.sinh] - stateMean[Real.cosh]) * (1 / ((n : ℝ) + 1)) := by
  have hZ (t : Fin 2 → ℝ) : ∑ s : Conf[n], Real.cosh (10 * t s.1) =
      (n + 1) * (Real.cosh (10 * t 0) + Real.cosh (10 * t 1)) := by
    simp [Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  have hi1 := integrable_stateMean Real.continuous_sinh Real.abs_sinh_le_cosh
  have hi3 := integrable_div_cosh_sq (g := fun t => Real.sinh (10 * t 0) * Real.sinh (10 * t 1))
    ((Real.continuous_sinh.comp (by fun_prop)).mul (Real.continuous_sinh.comp (by fun_prop)))
    fun t => abs_sinh_mul_sinh_le _ _
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have e1 (t : Fin 2 → ℝ) := (integral_pi_added_spin (fun s : Conf[n] => 10 * t s.1)
    fun s s' => pairValue[d₁, d, d₀, s, s']).1.trans (congrArg₂ (· / ·)
      (sum_pairValue n d₁ d d₀ fun a => Real.sinh (10 * t a)) (congrArg (· ^ 2) (hZ t)))
  have e2 (t : Fin 2 → ℝ) := (integral_pi_added_spin (fun s : Conf[n] => 10 * t s.1)
    fun s s' => pairValue[d₁, d * q, 0, s, s']).2.trans (congrArg₂ (· / ·)
      (sum_pairValue n d₁ (d * q) 0 fun a => Real.cosh (10 * t a)) (congrArg (· ^ 2) (hZ t)))
  have hp (t : Fin 2 → ℝ) : Real.cosh (10 * t 0) + Real.cosh (10 * t 1) ≠ 0 :=
    (add_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne'
  have e3 (t : Fin 2 → ℝ) (x y : ℝ) :
      ((n + 1) * (d₁ + n * d) * x + 2 * (n + 1) ^ 2 * d₀ * y) /
        ((n + 1) * (Real.cosh (10 * t 0) + Real.cosh (10 * t 1))) ^ 2 =
      (d₁ + n * d) / (n + 1) * (x / (Real.cosh (10 * t 0) + Real.cosh (10 * t 1)) ^ 2) +
        2 * d₀ * (y / (Real.cosh (10 * t 0) + Real.cosh (10 * t 1)) ^ 2) := by
    have := hp t
    field_simp
  have e4 (t : Fin 2 → ℝ) (x y : ℝ) :
      ((n + 1) * (d₁ + n * (d * q)) * x + 2 * (n + 1) ^ 2 * 0 * y) /
        ((n + 1) * (Real.cosh (10 * t 0) + Real.cosh (10 * t 1))) ^ 2 =
      (d₁ + n * (d * q)) / (n + 1) *
        (x / (Real.cosh (10 * t 0) + Real.cosh (10 * t 1)) ^ 2) := by
    have := hp t
    field_simp
    ring
  simp only [e1, e2, e3, e4]
  rw [integral_add (hi1.const_mul _) (hi3.const_mul _)]
  simp only [integral_const_mul, integral_sinh_mul_sinh_div_eq_zero, hq]
  field_simp
  ring

/-- **The new spin is asymptotically exchangeable with the old spins,** if `q` is the quotient of
the two means `stateMean`. -/
private theorem tendsto_exchange {q : ℝ} (hq : stateMean[Real.sinh] = q * stateMean[Real.cosh])
    (d₁ d d₀ : ℝ) :
    Tendsto (fun n : ℕ =>
      ∫ t, ∫ σ : Fin 2 → Conf[n] × ℤˣ, pairValue[d₁, d, d₀, (σ 0).1, (σ 1).1] *
          ((((σ 0).2 : ℤ) : ℝ) * (((σ 1).2 : ℤ) : ℝ))
        ∂(Measure.pi fun _ => Measure.count.tilted fun x : Conf[n] × ℤˣ =>
          ((x.2 : ℤ) : ℝ) * (10 * t x.1.1)) ∂γ₂ -
      ∫ t, ∫ σ : Fin 2 → Conf[n] × ℤˣ, pairValue[d₁, d * q, 0, (σ 0).1, (σ 1).1]
        ∂(Measure.pi fun _ => Measure.count.tilted fun x : Conf[n] × ℤˣ =>
          ((x.2 : ℤ) : ℝ) * (10 * t x.1.1)) ∂γ₂) atTop (𝓝 0) := by
  simp only [exchange_sub_eq hq]
  simpa only [mul_zero] using
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
      (d₁ * (stateMean[Real.sinh] - stateMean[Real.cosh]))

/-- The mean of the logarithm of the average of `cosh (10 t a)` is at most `20`. -/
private theorem integral_log_integral_cosh_le (n : ℕ) :
    ∫ t, Real.log (∫ s : Conf[n], Real.cosh (fieldVec[s] ⬝ᵥ t)
      ∂Measure.count.tilted fun _ => 0) ∂γ₂ ≤ 20 := by
  have : IsProbabilityMeasure ((Measure.count : Measure Conf[n]).tilted fun _ => 0) :=
    isProbabilityMeasure_tilted .of_finite
  have hi (a : Fin 2) : Integrable (fun t : Fin 2 → ℝ => |t a|) γ₂ :=
    ((measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) a).integrable_comp_of_integrable
      ((memLp_id_gaussianReal 1).integrable le_rfl)).abs
  have he (a : Fin 2) : ∫ t : Fin 2 → ℝ, |t a| ∂γ₂ ≤ 1 := by
    rw [integral_comp_eval (μ := fun _ : Fin 2 => gaussianReal 0 1) (i := a) (f := fun x => |x|)
      (by fun_prop)]
    exact integral_abs_gaussianReal_le_one
  have h1 (t : Fin 2 → ℝ) : 1 ≤ ∫ s : Conf[n], Real.cosh (fieldVec[s] ⬝ᵥ t)
      ∂Measure.count.tilted fun _ => 0 := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (μ := (Measure.count : Measure Conf[n]).tilted fun _ => 0)
      (.of_finite) (.of_finite) fun s => Real.one_le_cosh (fieldVec[s] ⬝ᵥ t)
  calc _ ≤ ∫ t : Fin 2 → ℝ, (10 * |t 0| + 10 * |t 1|) ∂γ₂ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun t => Real.log_nonneg (h1 t))
          (((hi 0).const_mul 10).add ((hi 1).const_mul 10)) (ae_of_all _ fun t => ?_)
        refine (Real.log_le_iff_le_exp (one_pos.trans_le (h1 t))).2 ?_
        refine (integral_mono (μ := (Measure.count : Measure Conf[n]).tilted fun _ => 0)
          (.of_finite) (integrable_const (Real.exp (10 * |t 0| + 10 * |t 1|))) fun s => ?_).trans
            (by rw [integral_const, probReal_univ, one_smul])
        refine (Real.cosh_le_exp_abs _).trans (Real.exp_le_exp.2 ?_)
        rw [single_dotProduct, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
        obtain ⟨a, j⟩ := s
        have h0 := abs_nonneg (t 0)
        have h1 := abs_nonneg (t 1)
        fin_cases a <;> simp
    _ ≤ 20 := by
        rw [integral_add ((hi 0).const_mul 10) ((hi 1).const_mul 10), integral_const_mul,
          integral_const_mul]
        linarith [he 0, he 1]

/-- The products of two field vectors are `100` for equal states and `0` for different states. -/
private theorem fieldVec_dotProduct {n : ℕ} (s s' : Conf[n]) :
    fieldVec[s] ⬝ᵥ fieldVec[s'] = pairValue[100, 100, 0, s, s'] := by
  rw [single_dotProduct, Pi.single_apply]
  split_ifs <;> norm_num

/-- Two replicas have the same state with probability `1 / 2`. -/
private theorem integral_infinitePi_pairValue (n : ℕ) :
    ∫ σ : ℕ → Conf[n], pairValue[100, 100, 0, σ 0, σ 1]
      ∂(Measure.infinitePi fun _ => Measure.count.tilted fun _ => 0) = 50 := by
  have : IsProbabilityMeasure ((Measure.count : Measure Conf[n]).tilted fun _ => 0) :=
    isProbabilityMeasure_tilted .of_finite
  have h := TauCeti.measurePreserving_infinitePi_pi_comp_of_injective
    (fun _ : ℕ => (Measure.count : Measure Conf[n]).tilted fun _ => 0)
    (Fin.val_injective (n := 2))
  calc _ = ∫ σ : Fin 2 → Conf[n], pairValue[100, 100, 0, σ 0, σ 1]
        ∂(Measure.pi fun _ => Measure.count.tilted fun _ => 0) := by
        rw [← h.map_eq, integral_map h.measurable.aemeasurable (by fun_prop)]
        rfl
    _ = _ := by
        have hs := sum_pairValue n 100 100 0 fun _ => 1
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        rw [integral_pi_fin_two_count_tilted (fun _ : Conf[n] => 0)
          fun x y => pairValue[100, 100, 0, x, y]]
        simp only [mul_one] at hs
        simp only [← Finset.mul_sum, hs, Real.exp_zero, Finset.sum_const, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_add,
          Nat.cast_ofNat, Nat.cast_one]
        field_simp
        ring

/-- The arrays of the pairs of the overlap and the product of the fields: `(1, 100)` on the
diagonal, and one of the three possible pairs elsewhere. -/
local notation "arrays[" q "]" => Set.pi (univ : Set ℕ) fun k => Set.pi (univ : Set ℕ) fun k' =>
  ite (k = k') {((1 : ℝ), (100 : ℝ))}
    {((1 : ℝ), (100 : ℝ)), ((q : ℝ), (100 : ℝ)), ((0 : ℝ), (0 : ℝ))}

private theorem isCompact_arrays (q : ℝ) : IsCompact (arrays[q] : Set (ℕ → ℕ → ℝ × ℝ)) :=
  isCompact_univ_pi fun k => isCompact_univ_pi fun k' => by
    split_ifs
    exacts [isCompact_singleton, (toFinite _).isCompact]

private theorem mem_arrays {n : ℕ} (q : ℝ) (σ : ℕ → Conf[n]) :
    (fun k k' => (pairValue[1, q, 0, σ k, σ k'], fieldVec[σ k] ⬝ᵥ fieldVec[σ k'])) ∈
      (arrays[q] : Set (ℕ → ℕ → ℝ × ℝ)) := by
  intro k _ k' _
  simp only [fieldVec_dotProduct]
  by_cases h : k = k'
  · simp [h]
  · split_ifs <;> simp

/-- The product of the fields as a function of the overlap. -/
local notation "fieldOf[" q "]" => fun x : ℝ => max 0 (min 100 (100 * x / q))

private theorem fieldOf_one {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) : fieldOf[q] 1 = 100 := by
  have : 100 ≤ 100 * 1 / q := (le_div_iff₀ hq.1).2 (by linarith [hq.2])
  simp only [min_eq_left this]
  norm_num

private theorem eq_fieldOf_of_mem_arrays {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) {X : ℕ → ℕ → ℝ × ℝ}
    (hX : X ∈ (arrays[q] : Set (ℕ → ℕ → ℝ × ℝ))) (k k' : ℕ) :
    (X k k').2 = fieldOf[q] (X k k').1 ∧ (X k k').1 ∈ Icc (0 : ℝ) 1 ∧
      (X k k').2 ∈ Icc (0 : ℝ) 100 ∧ (X k k).1 = 1 := by
  have hqq : fieldOf[q] q = 100 := by
    simp only [mul_div_cancel_right₀ _ hq.1.ne']
    norm_num
  have hd : (X k k).1 = 1 := by
    have := hX k trivial k trivial
    simp only [ite_true, mem_singleton_iff] at this
    rw [this]
  have h : X k k' ∈ ({((1 : ℝ), (100 : ℝ)), (q, (100 : ℝ)), ((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) := by
    have := hX k trivial k' trivial
    simp only at this
    split_ifs at this
    exacts [.inl this, this]
  obtain h | h | h := h <;> rw [h]
  · exact ⟨(fieldOf_one hq).symm, by norm_num, by norm_num, hd⟩
  · exact ⟨hqq.symm, ⟨hq.1.le, hq.2⟩, by norm_num, hd⟩
  · exact ⟨by simp, by norm_num, by norm_num, hd⟩

/-- **The laws of the overlaps have a limit point,** and under the limit law the product of the
fields has the mean `50` for two replicas. -/
private theorem exists_tendsto_overlap_law (q : ℝ) :
    ∃ (φ : ℕ → ℕ) (Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ))
      (Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)), StrictMono φ ∧
      (∀ i, (Λ i : Measure (ℕ → ℕ → ℝ × ℝ)) =
        (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun _ : Conf[φ i] => 0).map
          fun σ k k' => (pairValue[1, q, 0, σ k, σ k'], fieldVec[σ k] ⬝ᵥ fieldVec[σ k'])) ∧
      Tendsto Λ atTop (𝓝 Λ') ∧ (∀ᵐ X ∂(Λ' : Measure (ℕ → ℕ → ℝ × ℝ)), X ∈ arrays[q]) ∧
      ∫ X, max 0 (min 100 (X 0 1).2) ∂(Λ' : Measure (ℕ → ℕ → ℝ × ℝ)) = 50 := by
  have hP (n : ℕ) : IsProbabilityMeasure ((Measure.count : Measure Conf[n]).tilted fun _ => 0) :=
    isProbabilityMeasure_tilted .of_finite
  have hm (n : ℕ) : Measurable fun (σ : ℕ → Conf[n]) (k k' : ℕ) =>
      (pairValue[1, q, 0, σ k, σ k'], fieldVec[σ k] ⬝ᵥ fieldVec[σ k']) := by
    refine .of_eval fun k => .of_eval fun k' => ?_
    have h : Measurable fun x : Conf[n] × Conf[n] =>
      (pairValue[1, q, 0, x.1, x.2], fieldVec[x.1] ⬝ᵥ fieldVec[x.2]) := .of_discrete
    exact h.comp (by fun_prop : Measurable fun σ : ℕ → Conf[n] => (σ k, σ k'))
  let Λ (n : ℕ) : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ) :=
    ⟨(Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun _ : Conf[n] => 0).map
      fun σ k k' => (pairValue[1, q, 0, σ k, σ k'], fieldVec[σ k] ⬝ᵥ fieldVec[σ k']),
      inferInstance⟩
  have hK := (isCompact_arrays q).isClosed.measurableSet
  obtain ⟨φ, Λ', hφ, h1, hlim⟩ := ProbabilityMeasure.exists_tendsto_subseq_of_measure_eq_one
    (isCompact_arrays q) Λ fun n => by
      refine (Measure.map_apply (hm n) hK).trans ?_
      rw [show _ ⁻¹' _ = univ from eq_univ_of_forall (mem_arrays q), measure_univ]
  refine ⟨φ, Λ ∘ φ, Λ', hφ, fun i => rfl, hlim, (mem_ae_iff_prob_eq_one hK).2 h1, ?_⟩
  let F : (ℕ → ℕ → ℝ × ℝ) →ᵇ ℝ := .ofNormedAddCommGroup
    (fun X => max 0 (min 100 (X 0 1).2)) (by fun_prop) 100 fun X => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le (by norm_num) (min_le_left _ _)
  refine tendsto_nhds_unique (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim F)
    (tendsto_const_nhds.congr fun i => ?_)
  refine ((integral_map (hm (φ i)).aemeasurable (by fun_prop)).trans ?_).symm
  refine (integral_congr_ae (.of_forall fun σ => ?_)).trans (integral_infinitePi_pairValue (φ i))
  simp only [F, BoundedContinuousFunction.coe_ofNormedAddCommGroup, fieldVec_dotProduct]
  split_ifs <;> norm_num

/-- **The formula for one more spin needs the Ghirlanda–Guerra identities.** There are finite
systems without energy for which the overlaps and the fields satisfy every assumption of
`SpinGlasses.exists_tendsto_stepPathConjugate_eq_of_added_spin` with `e = b = m = 0`, except the
Ghirlanda–Guerra identities of the limit law of the overlaps, and for which the formula is false.
The configurations are the pairs of a state in `Fin 2` and a point in `Fin (φ i + 1)`. The overlap
is `1` for equal configurations, `q` for different configurations of the same state and `0` for
different states, and the field in the state `a` is `10 t a`. The path `p` is the quantile path of
the limit law `Γ` of the overlap. The right side of the formula is negative for every limit `L` of
the free energies of the added spin. The left side is the Ising entropy of `p`, which is
nonnegative. The mean of the added spin is `0` by `SpinGlasses.integral_added_spin_eq_zero`. -/
theorem exists_added_spin_formula_lt_isingEntropy :
    ∃ (q : ℝ) (a : ℝ → ℝ) (φ : ℕ → ℕ) (Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ))
      (Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)) (Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)) (p : ℝ → ℝ),
      q ∈ Ioc (0 : ℝ) 1 ∧ Monotone a ∧ 0 ≤ a 0 ∧ StrictMono φ ∧
      (∀ i, (Λ i : Measure (ℕ → ℕ → ℝ × ℝ)) =
        (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun _ : Conf[φ i] => 0).map
          fun σ k k' => (pairValue[1, q, 0, σ k, σ k'], fieldVec[σ k] ⬝ᵥ fieldVec[σ k'])) ∧
      Tendsto Λ atTop (𝓝 Λ') ∧
      (Λ' : Measure (ℕ → ℕ → ℝ × ℝ)).map (fun X k k' => (X k k').1) = Γ ∧
      (∀ᵐ X ∂(Λ' : Measure (ℕ → ℕ → ℝ × ℝ)), ∀ k,
        (∀ k', k ≠ k' → (X k k').2 = a (X k k').1) ∧ (X k k).2 = a 1) ∧
      (∀ D E : ℝ →ᵇ ℝ, (∀ x ∈ Icc (-1 : ℝ) 1, E x = D x * x) →
        Tendsto (fun i => ∫ t, ∫ σ : Fin 2 → Conf[φ i] × ℤˣ,
              D pairValue[1, q, 0, (σ 0).1, (σ 1).1] *
                ((((σ 0).2 : ℤ) : ℝ) * (((σ 1).2 : ℤ) : ℝ))
            ∂(Measure.pi fun _ => Measure.count.tilted fun x : Conf[φ i] × ℤˣ =>
              ((x.2 : ℤ) : ℝ) * fieldVec[x.1] ⬝ᵥ t) ∂γ₂ -
          ∫ t, ∫ σ : Fin 2 → Conf[φ i] × ℤˣ, E pairValue[1, q, 0, (σ 0).1, (σ 1).1]
            ∂(Measure.pi fun _ => Measure.count.tilted fun x : Conf[φ i] × ℤˣ =>
              ((x.2 : ℤ) : ℝ) * fieldVec[x.1] ⬝ᵥ t) ∂γ₂) atTop (𝓝 0)) ∧
      IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p ∧
      ∀ L : ℝ, Tendsto (fun i => ∫ t, Real.log (∫ s : Conf[φ i], Real.cosh (fieldVec[s] ⬝ᵥ t)
          ∂Measure.count.tilted fun _ => 0) ∂γ₂) atTop (𝓝 L) →
        ((L + (∫ R, R 0 1 * a (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ)) - a 1) / 2 : ℝ) : EReal) <
          isingEntropy p := by
  obtain ⟨hU, hUV⟩ := stateMean_bounds
  have hV := hU.trans_le hUV
  obtain ⟨q, hq, hqV⟩ : ∃ q ∈ Ioc (0 : ℝ) 1, stateMean[Real.sinh] = q * stateMean[Real.cosh] :=
    ⟨_, ⟨div_pos hU hV, (div_le_one hV).2 hUV⟩, (div_mul_cancel₀ _ hV.ne').symm⟩
  obtain ⟨φ, Λ, Λ', hφ, hΛ, hlim, hK, h50⟩ := exists_tendsto_overlap_law q
  have hf : Measurable fun (X : ℕ → ℕ → ℝ × ℝ) (k k' : ℕ) => (X k k').1 := by fun_prop
  let Γ : ProbabilityMeasure (ℕ → ℕ → ℝ) := Λ'.map fun X k k' => (X k k').1
  have hΓ : (Λ' : Measure (ℕ → ℕ → ℝ × ℝ)).map (fun X k k' => (X k k').1) = Γ := rfl
  have ha : Monotone fieldOf[q] := fun x y h => max_le_max le_rfl (min_le_min le_rfl
    (div_le_div_of_nonneg_right (by linarith) hq.1.le))
  have hm : Measurable fun R : ℕ → ℕ → ℝ => R 0 1 := by fun_prop
  obtain ⟨p, hp, hpI, hpΓ⟩ := exists_monotoneOn_map_restrict_Ioo_eq
    (ν := (Γ : Measure (ℕ → ℕ → ℝ)).map fun R => R 0 1) (a := 0) (b := 1) (by
      refine (ae_map_iff hm.aemeasurable measurableSet_Icc).2 ?_
      refine (ae_map_iff hf.aemeasurable (hm measurableSet_Icc)).2 ?_
      exact hK.mono fun X hX => (eq_fieldOf_of_mem_arrays hq hX 0 1).2.1)
  refine ⟨q, fieldOf[q], φ, Λ, Λ', Γ, p, hq, ha, le_max_left _ _, hφ, hΛ, hlim, hΓ,
    hK.mono fun X hX k => ⟨fun k' _ => (eq_fieldOf_of_mem_arrays hq hX k k').1, ?_⟩,
    fun D E hDE => ?_, ⟨⟨hp, hpI⟩, hpΓ⟩, fun L hL => ?_⟩
  · have h := eq_fieldOf_of_mem_arrays hq hX k k
    rw [h.1, h.2.2.2]
  · have h1 := hDE 1 (by norm_num)
    have h2 := hDE q ⟨by linarith [hq.1], hq.2⟩
    have h3 := hDE 0 (by norm_num)
    simp only [single_dotProduct, apply_ite D, apply_ite E, h1, h2, h3, mul_one, mul_zero]
    exact (tendsto_exchange hqV (D 1) (D q) (D 0)).comp hφ.tendsto_atTop
  · refine lt_of_lt_of_le ?_ (isingEntropy_nonneg p)
    have hL20 := le_of_tendsto' hL fun i => integral_log_integral_cosh_le (φ i)
    have hI : ∫ R, R 0 1 * fieldOf[q] (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ)) ≤ 50 := by
      rw [← hΓ, integral_map hf.aemeasurable (by fun_prop), ← h50]
      refine integral_mono_of_nonneg (hK.mono fun X hX => ?_) (.of_bound
        (Continuous.aestronglyMeasurable (by fun_prop)) 100
        (.of_forall fun X => ?_)) (hK.mono fun X hX => ?_)
      · exact mul_nonneg (eq_fieldOf_of_mem_arrays hq hX 0 1).2.1.1 (le_max_left _ _)
      · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        exact max_le (by norm_num) (min_le_left _ _)
      · obtain ⟨h, hx, hy, -⟩ := eq_fieldOf_of_mem_arrays hq hX 0 1
        simp only at h ⊢
        rw [← h, min_eq_right hy.2, max_eq_right hy.1]
        exact mul_le_of_le_one_left hy.1 hx.2
    rw [fieldOf_one hq]
    exact_mod_cast (by linarith : L + (_ - 100) / 2 < 0)

end SpinGlasses
