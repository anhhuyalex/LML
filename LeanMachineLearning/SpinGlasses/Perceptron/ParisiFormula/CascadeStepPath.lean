/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.GuerraBound
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFunctional
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.GhirlandaGuerra
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldFunctionalConcavity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRecursion
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.BolthausenSznitman
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LipschitzIntegrable

/-!
# Step paths and Ruelle cascades

The overlap of two samples from a Ruelle cascade with the weights `0 < ζ 0 < … < ζ (r - 1) < 1` and
the overlaps `0 = q 0 ≤ … ≤ q r` has the value `q p` with the probability `ζ p - ζ (p - 1)`, where
`ζ (-1) = 0` and `ζ r = 1`. The quantile function of this law is the step path with the value `q p`
on `[ζ (p - 1), ζ p)`. The value of the pattern recursion at this path is the mean free energy of
the cascade for a Gaussian field with the covariance `q (α ∧ β)`.

In this description the last overlap `q r` is also the variance of the field. So two samples from
the same leaf have the same field, and no independent noise on the samples is needed. The paper uses
such a noise; it corresponds to the last level of the recursion.

## Main results

* `SpinGlasses.IsStepPath.map_stepPath`: the law of a step path at a uniform point.
* `SpinGlasses.isStepPath_cascade`: the step path of the parameters of a cascade.
* `SpinGlasses.stepPathRecursion_cascade`: its value, as a recursion with `r` levels.
* `SpinGlasses.integral_integral_log_integral_exp_cascade`: its value, as a mean free energy.
* `SpinGlasses.integrable_and_integral_log_tsum_cascadeWeight_mul_siteField_add`: the enriched model
  at `t = 0` without perturbation (Eq. (5.4)), with an external field at every site.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Lemmas 4.6 and 4.8.
* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Sections 2.3 and 3.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Matrix

namespace SpinGlasses

variable {f : ℝ → ℝ} {r k : ℕ} {ζ q : ℕ → ℝ}

/-- **The law of a step path at a uniform point** gives the mass `ζ (i + 1) - ζ i` to the value
`q (i + 1)`. -/
theorem IsStepPath.map_stepPath (h : IsStepPath k ζ q) :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (stepPath k ζ q) =
      ∑ i ∈ Finset.range k, ENNReal.ofReal (ζ (i + 1) - ζ i) • Measure.dirac (q (i + 1)) := by
  have hm := measurable_stepPath k ζ q
  have key : ∀ m ≤ k, (volume.restrict (Ico (0 : ℝ) (ζ m))).map (stepPath k ζ q) =
      ∑ i ∈ Finset.range m, ENNReal.ofReal (ζ (i + 1) - ζ i) • Measure.dirac (q (i + 1)) := by
    intro m
    induction m with
    | zero => intro _; simp [h.weight_zero]
    | succ m ih =>
      intro hmk
      have hmk' : m < k := hmk
      have hle : ζ m ≤ ζ (m + 1) :=
        h.strictMonoOn_weight.monotoneOn (mem_Iic.2 hmk'.le) (mem_Iic.2 hmk) m.le_succ
      have hI : (volume.restrict (Ico (ζ m) (ζ (m + 1)))).map (stepPath k ζ q) =
          ENNReal.ofReal (ζ (m + 1) - ζ m) • Measure.dirac (q (m + 1)) := by
        rw [Measure.map_congr (g := fun _ => q (m + 1)) ((ae_restrict_iff' measurableSet_Ico).2
          (ae_of_all _ fun u hu => h.stepPath_of_mem_Ico hmk' hu)), Measure.map_const]
        simp
      rw [← Ico_union_Ico_eq_Ico (h.weight_nonneg hmk'.le) hle,
        Measure.restrict_union (Ico_disjoint_Ico_same) measurableSet_Ico, Measure.map_add _ _ hm]
      rw [ih hmk'.le, hI, Finset.sum_range_succ]
  rw [← key k le_rfl, h.weight_last]
  exact congrArg (Measure.map _) (Measure.restrict_congr_set Ioo_ae_eq_Ico)

/-- The partition `0, ζ 0, …, ζ (r - 1), 1` of a cascade with the parameters `ζ`, extended by
`1` after the index `r`: the weights of the step path of the cascade. -/
scoped notation "cascadePartition[" r ", " ζ "]" =>
  (fun i => ite (i = 0) 0 (ite (i ≤ r) (ζ (i - 1)) 1))

/-- **The step path of the parameters of a cascade.** Its partition is `0`, then
`ζ 0, …, ζ (r - 1)`, then `1`, and it has the value `q p` on `[ζ (p - 1), ζ p)`. -/
theorem isStepPath_cascade (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Iio r)) (hq : MonotoneOn q (Iic r)) (hq0 : q 0 = 0) :
    IsStepPath (r + 1) cascadePartition[r, ζ]
      fun i => q (i - 1) where
  weight_zero := by simp
  weight_last := by simp
  value_zero := hq0
  monotoneOn_value := fun i hi j hj hij => by
    rw [mem_Iic] at hi hj
    exact hq (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega)
  strictMonoOn_weight := fun i hi j hj hij => by
    rw [mem_Iic] at hi hj
    have hj0 : j ≠ 0 := by omega
    simp only [hj0, ite_false]
    rcases eq_or_ne i 0 with rfl | hi0
    · simp only [reduceIte]
      split_ifs with h1
      · exact hζ0 _ (by omega)
      · exact one_pos
    · have hi1 : i ≤ r := by omega
      simp only [hi0, hi1, ite_false, ite_true]
      split_ifs with h1
      · exact hmono (mem_Iio.2 (by omega)) (mem_Iio.2 (by omega)) (by omega)
      · exact hζ1 _ (by omega)

/-- **The value of the step path of a cascade** is the value at `0` of the recursion with the
weights `ζ` and the variances `q (p + 1) - q p`. The first and the last level of the step path have
the variance `0`. -/
theorem stepPathRecursion_cascade (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Iio r))
    (hq : MonotoneOn q (Iic r)) (hq0 : q 0 = 0) :
    stepPathRecursion f (q r) (r + 1) cascadePartition[r, ζ]
        (fun i => q (i - 1)) =
      parisiRecursion f r ζ (fun p => √(q (p + 1) - q p)) 0 := by
  rw [stepPathRecursion_def]
  refine congrFun (parisiRecursion_eq_of_forall_sum_eq hf hO
    (isStepPath_cascade hζ0 hζ1 hmono hq hq0).strictMonoOn_weight_Iio hmono fun u => ?_) 0
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have h0 : Function.update (fun i => q (i - 1)) (r + 1 + 1) (q r) (0 + 1) - q (0 - 1) = 0 := by
    rw [Function.update_of_ne (by omega)]
    simp
  have h1 : Function.update (fun i => q (i - 1)) (r + 1 + 1) (q r) (r + 1 + 1) - q (r + 1 - 1) =
      0 := by simp
  simp only [h0, h1, Real.sqrt_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    ite_self, add_zero]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p + 1 ≤ r := Finset.mem_range.1 hp
  rw [Function.update_of_ne (by omega)]
  simp [hp']

/-- **The value of the step path of a cascade is a mean free energy.** Let `G` be the random measure
with the normalized weights of the cascade with the parameters `ζ`. For a Lipschitz function `f`,
the value is `𝔼 log ∫ exp f(g α) dG(α)`, where `g` is the Gaussian field on the leaves with the
increments of variance `q (p + 1) - q p` along the branches. -/
theorem integral_integral_log_integral_exp_cascade (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Iio r)) (hq : MonotoneOn q (Iic r))
    (hq0 : q 0 = 0) {K : ℝ≥0} (hf : LipschitzWith K f)
    {G : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) → Measure (Fin r → ℕ)}
    [∀ u, IsProbabilityMeasure (G u)]
    (hG : ∀ᵐ u ∂cascadeLaw(ζ), ∀ α, G u {α} = (∏ i, leafLabel u α i) / ∑' β : Fin r → ℕ,
      ∏ i, leafLabel u β i) :
    ∫ u, ∫ ℓ, Real.log (∫ α, Real.exp (f (∑ i : Fin r, √(q (i + 1) - q i) *
        leafLabel ℓ α i)) ∂G u) ∂labelLaw(fun _ => gaussianReal 0 1) ∂cascadeLaw(ζ) =
      stepPathRecursion f (q r) (r + 1)
        cascadePartition[r, ζ]
        fun i => q (i - 1) := by
  have h := integral_log_tsum_cascadeWeight_mul_exp hζ0 hζ1 hmono hf (fun p => √(q (p + 1) - q p))
    (HasLaw.id (μ := cascadeLaw(ζ).prod labelLaw(fun _ => gaussianReal 0 1))) 0
  have hsum : ∀ᵐ u ∂cascadeLaw(ζ), ∀ F : (Fin r → ℕ) → ℝ,
      ∫ α, F α ∂G u = ∑' α, cascadeWeight(r, u; α) * F α := hG.mono fun u hu F => by
    rw [← Measure.sum_smul_dirac (G u), integral_sum_dirac fun _ => measure_ne_top _ _]
    simp only [hu, smul_eq_mul]
  rw [stepPathRecursion_cascade hf.continuous.measurable hf.isBigO_one_add_abs hζ0 hζ1 hmono hq hq0,
    ← h.2, integral_prod _ h.1]
  simp only [zero_add]
  exact integral_congr_ae (hsum.mono fun u hu => by simp only [hu])

/-- **The recursion of a field path for a spin with the external field** `e`, as a recursion with
`k` levels. -/
theorem stepPathRecursion_log_cosh_add_sub (hh : IsStepPath k ζ q) (e : ℝ) :
    stepPathRecursion (fun x => Real.log (Real.cosh (x + e)) - q k / 2) (q k) k ζ q =
      parisiRecursion (fun x => Real.log (Real.cosh (x + e))) k ζ (fun p => √(q (p + 1) - q p)) 0 -
        q k / 2 := by
  have hL : LipschitzWith 1 fun x => Real.log (Real.cosh (x + e)) :=
    .of_dist_le_mul fun x y => by
      simpa using Real.lipschitzWith_log_cosh.dist_le_mul (x + e) (y + e)
  rw [stepPathRecursion_eq_parisiRecursion _ _ hh, sub_eq_add_neg (parisiRecursion _ _ _ _ _),
    ← parisiRecursion_add_const hL.continuous.measurable hL.isBigO_one_add_abs]
  simp [sub_eq_add_neg]

/-- **The enriched model at `t = 0` without perturbation** (OpenAI, Eq. (5.4), with an external
field `e i` at every site). For a depth-`r` Ruelle cascade with weights `0 < ζ 0 < … < ζ (r - 1) <
1` and a nondecreasing field path `0 = h 0 ≤ h 1 ≤ … ≤ h (r + 1)`, take Ising spins with the energy
`z(γ) · σ + e · σ`, where `z` is the hierarchical Gaussian field. The mean of the logarithm of the
partition function minus `log 2 + h (r + 1) / 2` for every site is the sum over the sites of the
recursions of the path `h` that start from `log cosh (x + e i) - h (r + 1) / 2`. For `e = 0` every
term is the field functional `isingFieldFunctional`. -/
theorem integrable_and_integral_log_tsum_cascadeWeight_mul_siteField_add
    {ι : Type*} [Fintype ι] [DecidableEq ι] {h : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Iio r)) (hh : MonotoneOn h (Iic (r + 1)))
    (hh0 : h 0 = 0) (e : ι → ℝ) :
    Integrable (fun u => ∫ z, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u; α) *
        ∑ σ : ι → ℤˣ, Real.exp ((√(h 1) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ z.1 +
          ∑ i : Fin r, (√(h (i + 2) - h (i + 1)) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ
            leafLabel z.2 α i + ∑ i, e i * ((σ i : ℤ) : ℝ)))
      ∂((Measure.pi fun _ : ι => gaussianReal 0 1).prod
        labelLaw(fun _ => Measure.pi fun _ : ι => gaussianReal 0 1))) cascadeLaw(ζ) ∧
    (∫ u, ∫ z, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u; α) *
        ∑ σ : ι → ℤˣ, Real.exp ((√(h 1) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ z.1 +
          ∑ i : Fin r, (√(h (i + 2) - h (i + 1)) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ
            leafLabel z.2 α i + ∑ i, e i * ((σ i : ℤ) : ℝ)))
      ∂((Measure.pi fun _ : ι => gaussianReal 0 1).prod
        labelLaw(fun _ => Measure.pi fun _ : ι => gaussianReal 0 1)) ∂cascadeLaw(ζ)) -
        Fintype.card ι * (Real.log 2 + h (r + 1) / 2) =
      ∑ i, stepPathRecursion (fun x => Real.log (Real.cosh (x + e i)) - h (r + 1) / 2) (h (r + 1))
        (r + 1) cascadePartition[r, ζ] h := by
  obtain ⟨hi, heq⟩ := integral_log_tsum_cascadeWeight_mul_sum_exp_siteField_add hζ0 hζ1 hmono
    √(h 1) (fun p => √(h (p + 2) - h (p + 1))) e
  refine ⟨hi, ?_⟩
  have hstep : IsStepPath (r + 1) cascadePartition[r, ζ] h :=
    { isStepPath_cascade (q := fun _ => 0) hζ0 hζ1 hmono (fun _ _ _ _ _ => le_rfl) rfl with
      value_zero := hh0
      monotoneOn_value := hh }
  have hterm (i : ι) : ∫ x, parisiRecursion (fun y => Real.log (2 * Real.cosh (y + e i))) r ζ
      (fun p => √(h (p + 2) - h (p + 1))) (√(h 1) * x) ∂gaussianReal 0 1 =
      stepPathRecursion (fun x => Real.log (Real.cosh (x + e i)) - h (r + 1) / 2) (h (r + 1))
        (r + 1) cascadePartition[r, ζ] h + (Real.log 2 + h (r + 1) / 2) := by
    have hL : LipschitzWith 1 fun x => Real.log (Real.cosh (x + e i)) :=
      .of_dist_le_mul fun x y => by
        simpa using Real.lipschitzWith_log_cosh.dist_le_mul (x + e i) (y + e i)
    have hlog : (fun y => Real.log (2 * Real.cosh (y + e i))) =
        fun y => Real.log (Real.cosh (y + e i)) + Real.log 2 := funext fun y => by
      rw [Real.log_mul two_ne_zero (Real.cosh_pos _).ne', add_comm]
    have hint : Integrable (fun x => parisiRecursion (fun y => Real.log (Real.cosh (y + e i))) r ζ
        (fun p => √(h (p + 2) - h (p + 1))) (√(h 1) * x)) (gaussianReal 0 1) :=
      (lipschitzWith_parisiRecursion hL r ζ _).integrable_comp
        (((memLp_id_gaussianReal 1).integrable le_rfl).const_mul _)
    simp only [hlog, parisiRecursion_add_const hL.continuous.measurable hL.isBigO_one_add_abs]
    rw [integral_add hint (integrable_const _), stepPathRecursion_log_cosh_add_sub hstep,
      parisiRecursion_succ]
    simp only [integral_const, probReal_univ, one_smul, reduceIte, logMeanExp_zero, zero_add, hh0,
      sub_zero]
    rw [show ∀ a b c : ℝ, a - b + (c + b) = a + c by intros; ring]
    refine congrArg (· + _) (integral_congr_ae (ae_of_all _ fun x => ?_))
    refine congrFun (parisiRecursion_congr _ (fun p hp => ?_) fun _ _ => rfl) _
    simp [Nat.succ_le_iff.2 hp]
  rw [heq, Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_sub_cancel_right]

end SpinGlasses
