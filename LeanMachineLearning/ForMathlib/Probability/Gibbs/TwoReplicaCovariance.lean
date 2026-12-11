/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaGibbsRatio
public import Mathlib.Probability.Moments.Covariance

/-!
# The covariance of two observables through two replicas

* `integral_pi_fin_two_mul_sub_eq_covariance`: for a measure `G` that is zero or a probability
  measure and square-integrable `a`, `b`, the average over two independent copies `τ 0`, `τ 1` of
  `a (τ 0) * (b (τ 0) - b (τ 1))` is `cov[a, b; G]`.
* `integral_pi_fin_two_mul_exp_sum_div_eq_covariance`: the same for the Gibbs measure
  `μ.tilted E`, written as a ratio of two-replica integrals against the base measure. For
  `a = σ_i`, `b = σ_j` this is Talagrand's rewriting
  `⟨σ_i σ_j⟩ - ⟨σ_i⟩⟨σ_j⟩ = ⟨σ_i¹ (σ_j¹ - σ_j²)⟩`, (6.7).

No integrability or non-vanishing hypothesis on the energy is needed: when `exp E` is not
integrable, the Gibbs measure is `0` and both sides vanish.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-- **Covariance through two independent copies.** For a measure `G` that is zero or a
probability measure (for instance a Gibbs measure `μ.tilted E`) and square-integrable `a`, `b`,
the average over two independent copies `τ 0`, `τ 1` of `a (τ 0) * (b (τ 0) - b (τ 1))` is
`cov[a, b; G]`. -/
theorem integral_pi_fin_two_mul_sub_eq_covariance {α : Type*} [MeasurableSpace α]
    (G : Measure α) [IsZeroOrProbabilityMeasure G] {a b : α → ℝ} (ha : MemLp a 2 G)
    (hb : MemLp b 2 G) :
    ∫ τ : Fin 2 → α, a (τ 0) * (b (τ 0) - b (τ 1)) ∂(Measure.pi fun _ => G) =
      cov[a, b; G] := by
  rcases eq_zero_or_isProbabilityMeasure G with rfl | hG
  · have : Measure.pi (fun _ : Fin 2 => (0 : Measure α)) = 0 :=
      Measure.measure_univ_eq_zero.mp (by simp [Measure.pi_univ])
    simp [this]
  have hab : Integrable (fun x => a x * b x) G := ha.integrable_mul hb
  rw [integral_pi_pair_eq_prod_of_aestronglyMeasurable (x := 0) (y := 1) G (by decide)
    (fun x y => a x * (b x - b y))
    (ha.aestronglyMeasurable.comp_fst.mul
      (hb.aestronglyMeasurable.comp_fst.sub hb.aestronglyMeasurable.comp_snd)),
    covariance_eq_sub ha hb]
  simp_rw [mul_sub]
  rw [integral_sub, integral_prod_mul]
  · rw [integral_fun_fst (fun x => a x * b x)]
    simp
  · exact hab.comp_fst G
  · exact (ha.integrable one_le_two).mul_prod (hb.integrable one_le_two)

/-- **The two-replica Gibbs ratio is a covariance.** For a σ-finite base measure `μ`, an energy
`E` and observables `a`, `b` that are square-integrable for the Gibbs measure `μ.tilted E`, the
ratio of the two-replica integrals of `a (τ 0) * (b (τ 0) - b (τ 1))` and of `1`, both weighted by
`exp (E (τ 0) + E (τ 1))`, is `cov[a, b; μ.tilted E]`. -/
theorem integral_pi_fin_two_mul_exp_sum_div_eq_covariance {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] (E : α → ℝ) {a b : α → ℝ} (ha : MemLp a 2 (μ.tilted E))
    (hb : MemLp b 2 (μ.tilted E)) :
    (∫ τ : Fin 2 → α, a (τ 0) * (b (τ 0) - b (τ 1)) * Real.exp (∑ l, E (τ l))
        ∂(Measure.pi fun _ => μ)) / ∫ τ : Fin 2 → α, Real.exp (∑ l, E (τ l))
        ∂(Measure.pi fun _ => μ) = cov[a, b; μ.tilted E] := by
  by_cases hZ : ∫ x, Real.exp (E x) ∂μ = 0
  · have h0 : μ.tilted E = 0 := by simp [Measure.tilted, hZ]
    rw [integral_pi_exp_sum E, hZ, h0]
    simp
  have hi : Integrable (fun x => Real.exp (E x)) μ := by
    by_contra h
    exact hZ (integral_undef h)
  have : NeZero μ := ⟨fun h => hZ (by simp [h])⟩
  have := isProbabilityMeasure_tilted hi
  have h := integral_pi_mul_exp_sum_div_eq_div_integral_pi_tilted (κ := Fin 2) E hZ
    (fun τ => a (τ 0) * (b (τ 0) - b (τ 1))) (fun _ => 1)
  simp only [one_mul, integral_const, smul_eq_mul] at h
  rw [h, integral_pi_fin_two_mul_sub_eq_covariance _ ha hb]
  simp

end MeasureTheory
