/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFunctional
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.GhirlandaGuerra
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRecursion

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
* `SpinGlasses.cascadePathWeight`: the weights of the step path of a cascade.
* `SpinGlasses.isStepPath_cascade`: the step path of the parameters of a cascade.
* `SpinGlasses.stepPathRecursion_cascade`: its value, as a recursion with `r` levels.
* `SpinGlasses.integral_integral_log_integral_exp_cascade`: its value, as a mean free energy.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Lemmas 4.6 and 4.8.
* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Sections 2.3 and 3.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal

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
        Measure.restrict_union (Ico_disjoint_Ico_same) measurableSet_Ico, Measure.map_add _ _ hm,
        ih hmk'.le, hI, Finset.sum_range_succ]
  rw [← key k le_rfl, h.weight_last]
  exact congrArg (Measure.map _) (Measure.restrict_congr_set Ioo_ae_eq_Ico)

/-- The weights of the step path of a cascade: `0`, then `ζ 0, …, ζ (r - 1)`, then `1`. -/
noncomputable def cascadePathWeight (r : ℕ) (ζ : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else if i ≤ r then ζ (i - 1) else 1

theorem cascadePathWeight_def (r : ℕ) (ζ : ℕ → ℝ) (i : ℕ) :
    cascadePathWeight r ζ i = if i = 0 then 0 else if i ≤ r then ζ (i - 1) else 1 := rfl

/-- **The step path of the parameters of a cascade.** It has the value `q p` on
`[ζ (p - 1), ζ p)`. -/
theorem isStepPath_cascade (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Iio r)) (hq : MonotoneOn q (Iic r)) (hq0 : q 0 = 0) :
    IsStepPath (r + 1) (cascadePathWeight r ζ) fun i => q (i - 1) where
  weight_zero := by simp [cascadePathWeight_def]
  weight_last := by simp [cascadePathWeight_def]
  value_zero := hq0
  monotoneOn_value := fun i hi j hj hij => by
    rw [mem_Iic] at hi hj
    exact hq (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega)
  strictMonoOn_weight := fun i hi j hj hij => by
    rw [mem_Iic] at hi hj
    have hj0 : j ≠ 0 := by omega
    simp only [cascadePathWeight_def, hj0, ite_false]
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
    stepPathRecursion f (q r) (r + 1) (cascadePathWeight r ζ) (fun i => q (i - 1)) =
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
  simp [cascadePathWeight_def, hp']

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
      stepPathRecursion f (q r) (r + 1) (cascadePathWeight r ζ) fun i => q (i - 1) := by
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

end SpinGlasses
