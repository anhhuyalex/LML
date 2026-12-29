/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Cavity.OverlapConcentration
public import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.FixedPoint.Existence
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Cavity.Overlap
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.FixedPoint.Bounds
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.FixedPoint.PosSemidef

/-!
# The concrete probability space of Theorem 1.12.1

The vector SK model with `N + 1` sites lives on `Ω = (FinPairs (N+1) → ℝ) × (Fin d → ℝ)` with the
product of i.i.d. standard Gaussian couplings and the Gaussian field `Y` of covariance `β² q`.  On
this space the hypotheses of `sum_overlap_variances_le` (joint Gaussianity with the right
covariances, independence of `Y` from the couplings, site-invariance of the coupling law) hold.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Matrix
namespace SpinGlasses

variable {α : Type*} [MeasurableSpace α]

/-- The Gaussian field of covariance `β² q` is centered. -/
theorem integral_skVectorGaussianLaw_coord {d : ℕ} (β : ℝ) (Q : Fin d → Fin d → ℝ) (u : Fin d) :
    ∫ y, y u ∂(skVectorGaussianLaw β Q) = 0 := by
  simp only [skVectorGaussianLaw_def]
  have h := integral_map (μ := multivariateGaussian 0 (β ^ 2 • Matrix.of Q))
    (φ := fun z : EuclideanSpace ℝ (Fin d) => z.ofLp) (f := fun y : Fin d → ℝ => y u)
    (by fun_prop) (measurable_pi_apply u).aestronglyMeasurable
  rw [h]
  exact TauCeti.Probability.integral_eval_multivariateGaussian 0 _ u

/-- Second moments of the Gaussian field of covariance `β² q`. -/
theorem integral_skVectorGaussianLaw_mul {d : ℕ} (β : ℝ) (Q : Fin d → Fin d → ℝ)
    (hQ : (Matrix.of Q).PosSemidef) (u v : Fin d) :
    ∫ y, y u * y v ∂(skVectorGaussianLaw β Q) = β ^ 2 * Q u v := by
  simp only [skVectorGaussianLaw_def]
  have h := integral_map (μ := multivariateGaussian 0 (β ^ 2 • Matrix.of Q))
    (φ := fun z : EuclideanSpace ℝ (Fin d) => z.ofLp) (f := fun y : Fin d → ℝ => y u * y v)
    (by fun_prop) (((measurable_pi_apply u).mul (measurable_pi_apply v)).aestronglyMeasurable)
  rw [h]
  have := integral_mul_eval_multivariateGaussian (hQ.smul (sq_nonneg β)) u v
  simpa using this

/-- The probability law of the concrete model: i.i.d. standard Gaussian couplings on the pairs of
`N + 1` sites, independent of the Gaussian field of covariance `β² q`. -/
noncomputable def skVectorDisorderLaw (N : ℕ) {d : ℕ} (β : ℝ) (q : Fin d → Fin d → ℝ) :
    Measure ((FinPairs (N + 1) → ℝ) × (Fin d → ℝ)) :=
  (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1).prod (skVectorGaussianLaw β q)

/-- The defining formula of `skVectorDisorderLaw`, for rewriting. -/
theorem skVectorDisorderLaw_def (N : ℕ) {d : ℕ} (β : ℝ) (q : Fin d → Fin d → ℝ) :
    skVectorDisorderLaw N β q =
      (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1).prod (skVectorGaussianLaw β q) :=
        rfl

instance (N : ℕ) {d : ℕ} (β : ℝ) (q : Fin d → Fin d → ℝ) :
    IsProbabilityMeasure (skVectorDisorderLaw N β q) := by
  simp only [skVectorDisorderLaw_def]; infer_instance

/-- **The concrete model satisfies the Gaussian-noise hypotheses of the cavity path.** -/
theorem skVectorCavityGaussianData_disorderLaw (N : ℕ) {d : ℕ} (β : ℝ) (q : Fin d → Fin d → ℝ)
    (hq : (Matrix.of q).PosSemidef) :
    SKVectorCavityGaussianData (skVectorDisorderLaw N β q) N β q
      (fun p ω => ω.1 (finPairsSuccEquiv N (Sum.inl p)))
      (fun i ω => ω.1 (finPairsSuccEquiv N (Sum.inr i))) (fun u ω => ω.2 u) := by
  have hZ : MeasurePreserving (fun ω : (FinPairs (N + 1) → ℝ) × (Fin d → ℝ) => ω.2)
      (skVectorDisorderLaw N β q) (skVectorGaussianLaw β q) := measurePreserving_snd
  have hG := isGaussian_skVectorGaussianLaw β q
  have hc : (fun ω : (FinPairs (N + 1) → ℝ) × (Fin d → ℝ) =>
      Sum.elim (fun p => ω.1 (finPairsSuccEquiv N (.inl p)))
        fun i => ω.1 (finPairsSuccEquiv N (.inr i))) =
      (fun x => x ∘ finPairsSuccEquiv N) ∘ Prod.fst := by
    ext ω (p | i) <;> rfl
  refine .of_indepFun ?_ ⟨hZ.aemeasurable, by rw [hZ.map_eq]; infer_instance⟩
    (fun u => by fun_prop) (fun u => ?_) (fun u v => ?_) ?_
  · rw [hc]
    exact (measurePreserving_comp_equiv_symm _ (finPairsSuccEquiv N).symm).comp
      measurePreserving_fst
  · exact (hZ.integral_comp_of_aestronglyMeasurable
      (measurable_pi_apply u).aestronglyMeasurable).trans (integral_skVectorGaussianLaw_coord β q u)
  · exact (hZ.integral_comp_of_aestronglyMeasurable ((measurable_pi_apply u).mul
      (measurable_pi_apply v)).aestronglyMeasurable).trans
        (integral_skVectorGaussianLaw_mul β q hq u v)
  · rw [hc]
    exact indepFun_prod (X := fun x : FinPairs (N + 1) → ℝ => x ∘ finPairsSuccEquiv N)
      (Y := fun y : Fin d → ℝ => y) (by fun_prop) measurable_id

/-- **Theorem 1.12.1 on the concrete model for a given fixed point.**  If `x = (q, ρ)` lies in the
cone and satisfies `T x = x`, and `β² d² ≤ 1/200`, the overlap bound
`A + B ≤ (8 d⁴ + 2 d²)/(N + 1)` holds for the vector SK model with i.i.d. standard Gaussian
couplings. -/
theorem sum_overlap_variances_le_of_fixedPoint {d : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → Fin d → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u))
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (β : ℝ) (hβ' : β ^ 2 * (d : ℝ) ^ 2 ≤ 1 / 200) (N : ℕ)
    {x : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)} (hx : x ∈ skVectorFixedPointCone d)
    (hxf : skVectorFixedPointMap μ ξ β x = x) :
    skVectorCavityAverage μ ξ N β x.2 x.1 (skVectorDisorderLaw N β x.1)
          (fun p ω => ω.1 (finPairsSuccEquiv N (Sum.inl p)))
          (fun i ω => ω.1 (finPairsSuccEquiv N (Sum.inr i))) (fun u ω => ω.2 u) 1
          (fun σ : Option (Option (Fin 2)) → Fin (N + 1) → α => ∑ u, ∑ v,
            skVectorOverlapDeviation ξ N 0 1 x.1 u v (fun c => σ (some (some c))) ^ 2) +
        skVectorCavityAverage μ ξ N β x.2 x.1 (skVectorDisorderLaw N β x.1)
          (fun p ω => ω.1 (finPairsSuccEquiv N (Sum.inl p)))
          (fun i ω => ω.1 (finPairsSuccEquiv N (Sum.inr i))) (fun u ω => ω.2 u) 1
          (fun σ : Option (Option (Fin 2)) → Fin (N + 1) → α => ∑ u, ∑ v,
            skVectorOverlapDeviation ξ N 0 0 x.2 u v (fun c => σ (some (some c))) ^ 2) ≤
        (8 * (d : ℝ) ^ 4 + 2 * (d : ℝ) ^ 2) / ((N : ℝ) + 1) := by
  have hn := skVectorCavityGaussianData_disorderLaw N β x.1 hx.1
  have hgt : ∀ p : FinPairs (N + 1), Measurable fun ω : (FinPairs (N + 1) → ℝ) × (Fin d → ℝ) =>
      ω.1 p := fun p => by fun_prop
  have hlaw : Measure.map (fun ω : (FinPairs (N + 1) → ℝ) × (Fin d → ℝ) =>
      fun p => ω.1 p) (skVectorDisorderLaw N β x.1) =
      Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1 := by
    simp only [skVectorDisorderLaw_def]
    exact Measure.map_fst_prod.trans (by simp)
  have hind : IndepFun (fun (ω : (FinPairs (N + 1) → ℝ) × (Fin d → ℝ)) (p : FinPairs N) =>
      ω.1 (finPairsSuccEquiv N (Sum.inl p))) (fun ω u => ω.2 u) (skVectorDisorderLaw N β x.1) :=
    indepFun_prod (X := fun g : FinPairs (N + 1) → ℝ => fun p : FinPairs N =>
      g (finPairsSuccEquiv N (Sum.inl p))) (Y := fun y : Fin d → ℝ => y) (by fun_prop) measurable_id
  have hYg : HasGaussianLaw (fun (ω : (FinPairs (N + 1) → ℝ) × (Fin d → ℝ)) (u : Fin d) =>
      ω.2 u) (skVectorDisorderLaw N β x.1) := hn.hasGaussianLaw.reindex Sum.inr
  obtain ⟨hq, hρ⟩ := (skVectorFixedPointMap_eq_iff_equations μ ξ hξ hbound β x hYg
    hn.measurable_field
    hn.integral_field hn.integral_field_mul_field).1 hxf
  exact sum_overlap_variances_le μ ξ hξ hbound β x.2 x.1 hβ' hq hρ hn (fun _ _ => rfl)
    (fun _ _ => rfl) hgt (fun π => map_comp_pairPerm_eq_of_iid hgt hlaw π) hind

/-- **Theorem 1.12.1 on the concrete model** (unconditional apart from the smallness): for
`18 β² d² < 1` and `β² d² ≤ 1/200` the fixed point `(q, ρ)` of Theorem 1.12.2 satisfies the overlap
bound `A + B ≤ (8 d⁴ + 2 d²)/(N + 1)` for the vector SK model with i.i.d. standard Gaussian
couplings. -/
theorem exists_fixedPoint_sum_overlap_variances_le {d : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → Fin d → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u))
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (β : ℝ)
    (hβ' : β ^ 2 * (d : ℝ) ^ 2 ≤ 1 / 200) (N : ℕ) :
    ∃ x ∈ skVectorFixedPointCone d, skVectorFixedPointMap μ ξ β x = x ∧
      skVectorCavityAverage μ ξ N β x.2 x.1 (skVectorDisorderLaw N β x.1)
          (fun p ω => ω.1 (finPairsSuccEquiv N (Sum.inl p)))
          (fun i ω => ω.1 (finPairsSuccEquiv N (Sum.inr i))) (fun u ω => ω.2 u) 1
          (fun σ : Option (Option (Fin 2)) → Fin (N + 1) → α => ∑ u, ∑ v,
            skVectorOverlapDeviation ξ N 0 1 x.1 u v (fun c => σ (some (some c))) ^ 2) +
        skVectorCavityAverage μ ξ N β x.2 x.1 (skVectorDisorderLaw N β x.1)
          (fun p ω => ω.1 (finPairsSuccEquiv N (Sum.inl p)))
          (fun i ω => ω.1 (finPairsSuccEquiv N (Sum.inr i))) (fun u ω => ω.2 u) 1
          (fun σ : Option (Option (Fin 2)) → Fin (N + 1) → α => ∑ u, ∑ v,
            skVectorOverlapDeviation ξ N 0 0 x.2 u v (fun c => σ (some (some c))) ^ 2) ≤
        (8 * (d : ℝ) ^ 4 + 2 * (d : ℝ) ^ 2) / ((N : ℝ) + 1) := by
  have hβ : 18 * β ^ 2 * (d : ℝ) ^ 2 < 1 := by linarith
  obtain ⟨x, hx, hxf⟩ := exists_skVectorFixedPoint μ ξ hξ hbound β hβ
  exact ⟨x, hx, hxf, sum_overlap_variances_le_of_fixedPoint μ ξ hξ hbound β hβ' N hx hxf⟩

/-- **The fixed point has Frobenius norm at most `d`** (Eq. (1.382)): `‖q‖_F² ≤ d²` and
`‖ρ‖_F² ≤ d²` for every fixed point of `T` in the cone. -/
theorem skVectorFixedPoint_sum_sq_le {d : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → Fin d → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u))
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (β : ℝ)
    {x : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)} (hx : x ∈ skVectorFixedPointCone d)
    (hxf : skVectorFixedPointMap μ ξ β x = x) :
    (∑ u, ∑ v, x.1 u v ^ 2 ≤ (d : ℝ) ^ 2) ∧ (∑ u, ∑ v, x.2 u v ^ 2 ≤ (d : ℝ) ^ 2) := by
  have hn := skVectorCavityGaussianData_disorderLaw 0 β x.1 hx.1
  have hYg : HasGaussianLaw (fun (ω : (FinPairs (0 + 1) → ℝ) × (Fin d → ℝ)) (u : Fin d) =>
      ω.2 u) (skVectorDisorderLaw 0 β x.1) := hn.hasGaussianLaw.reindex Sum.inr
  obtain ⟨hq, hρ⟩ := (skVectorFixedPointMap_eq_iff_equations μ ξ hξ hbound β x hYg
    hn.measurable_field
    hn.integral_field hn.integral_field_mul_field).1 hxf
  have := sum_sq_skVectorFixedPoint_field_le μ ξ hξ hbound β x.1 x.2 hn.measurable_field hρ hq
  exact ⟨this.1, this.2⟩

end SpinGlasses
