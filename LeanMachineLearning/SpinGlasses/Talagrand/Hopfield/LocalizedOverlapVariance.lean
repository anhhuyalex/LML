/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizedDisorderVariance
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizedGibbs
import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.EfronStein
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.GramKernel

/-!
# The total fluctuations of the overlaps for the localized Gibbs measure

The rows `r (ω j)` are independent copies of a random vector and `⟨·⟩` is the average for the
localized Gibbs measure on a compact convex set `B`. The total fluctuation of an observable around
its mean `𝔼 ⟨·⟩` is the sum of the fluctuation for the Gibbs measure, which the strong concavity of
the exponent bounds, and of the fluctuation of the average with the rows, which the Efron--Stein
inequality bounds through `LocalizedDisorderVariance.lean`.

The bounds are explicit. If the margin `κ` is of order `N = card ι` and the exceptional event has a
probability of order `N⁻²`, they are of order `N⁻¹`.

## Main results

* `SpinGlasses.integral_integral_sq_sub_mean_localizedGibbs_le`: a Lipschitz function of one
  replica.
* `SpinGlasses.integral_integral_sq_inner_sub_mean_localizedGibbs_le`: the overlap
  `⟪T z¹, T z²⟫` of two replicas for a Lipschitz map `T`.
* `SpinGlasses.integral_integral_sq_sum_tanh_sub_mean_localizedGibbs_le`: the overlap
  `∑ j, tanh (β ⟪x j, z¹⟫ + h) tanh (β ⟪x j, z²⟫ + h)`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Theorem 10.7.1.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SpinGlasses

variable {ι E X : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Finite X] [MeasurableSpace X]
  [MeasurableSingletonClass X] {ν : Measure X} [IsProbabilityMeasure ν] {r : X → E}
  {B : Set E} {β a h κ R : ℝ}

omit [DecidableEq ι] in
/-- **The total fluctuation of a Lipschitz function.** Let `F` be `A`-Lipschitz on `B` with
`|F| ≤ D` there. The mean square distance of `F` to its total mean is at most `32 A² / κ` plus `N`
times `(32 A / κ)² rowMomentBound β h R`, up to the probability that the exponent plus `κ ‖z‖²` is
not concave on `B`. -/
theorem integral_integral_sq_sub_mean_localizedGibbs_le
    (hr : ∀ u, ∫ e, Real.exp ⟪r e, u⟫ ∂ν ≤ Real.exp (‖u‖ + ‖u‖ ^ 2 / 2))
    (hB : IsCompact B) (hB0 : volume B ≠ 0) (hBR : ∀ z ∈ B, ‖z‖ ≤ R) (hκ : 0 < κ)
    {F : E → ℝ} (hF : Continuous F) {A D : ℝ} (hA : 0 ≤ A)
    (hlip : ∀ y ∈ B, ∀ z ∈ B, |F y - F z| ≤ A * ‖y - z‖) (hD : ∀ z ∈ B, |F z| ≤ D) :
    ∫ ω, ∫ z, (F z - ∫ ω', ∫ z, F z ∂localizedGibbs B β a h Finset.univ (fun j => r (ω' j))
          ∂Measure.pi (fun _ : ι => ν)) ^ 2
        ∂localizedGibbs B β a h Finset.univ (fun j => r (ω j)) ∂Measure.pi (fun _ : ι => ν) ≤
      32 / κ * A ^ 2 + Fintype.card ι * ((32 * A / κ) ^ 2 * rowMomentBound β h R) +
        (1 + 4 * Fintype.card ι) * D ^ 2 *
          (Measure.pi fun _ : ι => ν).real {ω | ¬ ConcaveOn ℝ B fun z =>
          ∑ j, Real.log (Real.cosh (β * ⟪r (ω j), z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2} := by
  classical
  have := fun ω : ι → X => isProbabilityMeasure_localizedGibbs (β := β) (a := a) (h := h)
    (s := Finset.univ) (x := fun j => r (ω j)) hB hB0
  refine (integral_integral_sq_sub_mean_le_of_update (fun _ : ι => ν)
    (G := fun ω => localizedGibbs B β a h Finset.univ (fun j => r (ω j))) (f := fun _ => F)
    (fun _ => hF.aestronglyMeasurable) (fun ω => (ae_mem_localizedGibbs hB).mono hD)
    .of_discrete .of_discrete
    (S := {ω | ConcaveOn ℝ B fun z =>
      ∑ j, Real.log (Real.cosh (β * ⟪r (ω j), z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2})
    (Set.toFinite _).measurableSet (by positivity)
    (fun ω hω => variance_localizedGibbs_le hB hκ hω F A hA hlip)
    (ψ := fun i ω => ∫ z, F z ∂localizedGibbs B β a h (Finset.univ.erase i) (fun j => r (ω j)))
    (fun _ => .of_discrete) fun i ω c => ?_).trans ?_
  · rw [localizedGibbs_congr fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  · refine (add_le_add_right (Finset.sum_le_sum fun i _ =>
      integral_sq_localizedGibbs_univ_sub_erase_le hr hB hB0 hBR hκ hF hA hlip hD i) _).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Set.compl_ofPred]
    exact le_of_eq (by ring)

/-- The common part of the two bounds for replicas. The map `T ω` may depend on the rows. On the
event `S` the exponent plus `κ ‖z‖²` is concave on `B` and `T ω` is `A`-Lipschitz there; `ψ i` is a
leave-one-out approximation of `‖⟨T ω⟩‖²`. -/
private theorem integral_integral_sq_inner_sub_mean_le_of_update {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hB : IsCompact B) (hB0 : volume B ≠ 0) (hκ : 0 < κ) {T : (ι → X) → E → H}
    (hT : ∀ ω, Continuous (T ω)) {A D c : ℝ} (hA : 0 ≤ A) (hD : ∀ ω, ∀ z ∈ B, ‖T ω z‖ ≤ D)
    {S : Set (ι → X)} (hS : ∀ ω ∈ S, (ConcaveOn ℝ B fun z =>
      ∑ j, Real.log (Real.cosh (β * ⟪r (ω j), z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2) ∧
      ∀ y ∈ B, ∀ z ∈ B, ‖T ω y - T ω z‖ ≤ A * ‖y - z‖) {ψ : ι → (ι → X) → ℝ}
    (hψi : ∀ i ω e, ψ i (Function.update ω i e) = ψ i ω)
    (hψ : ∀ i, ∫ ω, (‖∫ z, T ω z ∂localizedGibbs B β a h Finset.univ (fun j => r (ω j))‖ ^ 2 -
      ψ i ω) ^ 2 ∂Measure.pi (fun _ : ι => ν) ≤ c) :
    ∫ ω, ∫ p, (⟪T ω p.1, T ω p.2⟫ - ∫ ω', ∫ p, ⟪T ω' p.1, T ω' p.2⟫
            ∂(localizedGibbs B β a h Finset.univ (fun j => r (ω' j))).prod
              (localizedGibbs B β a h Finset.univ (fun j => r (ω' j)))
          ∂Measure.pi (fun _ : ι => ν)) ^ 2
        ∂(localizedGibbs B β a h Finset.univ (fun j => r (ω j))).prod
          (localizedGibbs B β a h Finset.univ (fun j => r (ω j))) ∂Measure.pi (fun _ : ι => ν) ≤
      64 / κ * A ^ 2 * D ^ 2 + D ^ 4 * (Measure.pi fun _ : ι => ν).real Sᶜ +
        Fintype.card ι * c := by
  have hprob := fun ω : ι → X => isProbabilityMeasure_localizedGibbs (β := β) (a := a) (h := h)
    (s := Finset.univ) (x := fun j => r (ω j)) hB hB0
  have hae := fun ω : ι → X => ae_mem_localizedGibbs (β := β) (a := a) (h := h)
    (s := Finset.univ) (x := fun j => r (ω j)) hB
  have hmean : ∀ ω : ι → X, ∫ p, ⟪T ω p.1, T ω p.2⟫
      ∂(localizedGibbs B β a h Finset.univ (fun j => r (ω j))).prod
        (localizedGibbs B β a h Finset.univ (fun j => r (ω j))) =
      ‖∫ z, T ω z ∂localizedGibbs B β a h Finset.univ (fun j => r (ω j))‖ ^ 2 := fun ω =>
    integral_prod_inner_eq_norm_integral_sq (𝕜 := ℝ)
      (memLp_one_iff_integrable.1 (memLp_localizedGibbs hB hB0 (hT ω) 1))
  refine (integral_integral_sq_sub_mean_le_of_update (fun _ : ι => ν) (D := D ^ 2)
    (G := fun ω => (localizedGibbs B β a h Finset.univ (fun j => r (ω j))).prod
      (localizedGibbs B β a h Finset.univ (fun j => r (ω j))))
    (f := fun ω p => ⟪T ω p.1, T ω p.2⟫) (fun ω => ?_) (fun ω => ?_) .of_discrete .of_discrete
    (Set.toFinite S).measurableSet (V := 2 * (32 / κ * A ^ 2 * D ^ 2)) (by positivity)
    (fun ω hω => ?_) (ψ := ψ) (fun _ => .of_discrete) hψi).trans ?_
  · exact ((hT ω).comp continuous_fst |>.inner ((hT ω).comp continuous_snd)).aestronglyMeasurable
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hae ω),
      Measure.quasiMeasurePreserving_snd.ae (hae ω)] with p h1 h2
    calc |⟪T ω p.1, T ω p.2⟫| ≤ ‖T ω p.1‖ * ‖T ω p.2‖ := abs_real_inner_le_norm _ _
      _ ≤ D * D := mul_le_mul (hD ω _ h1) (hD ω _ h2) (norm_nonneg _)
          ((norm_nonneg _).trans (hD ω _ h1))
      _ = D ^ 2 := (sq D).symm
  · refine variance_prod_inner_le (hT ω).aestronglyMeasurable (by positivity)
      ((hae ω).mono (hD ω)) fun v => ?_
    refine (variance_localizedGibbs_le hB hκ (hS ω hω).1 _ (‖v‖ * A) (by positivity)
      fun y hy z hz => ?_).trans_eq (by ring)
    rw [← inner_sub_right, mul_assoc]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((hS ω hω).2 y hy z hz) (norm_nonneg _))
  · simp only [hmean]
    refine (add_le_add_right (Finset.sum_le_sum fun i _ => hψ i) _).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

omit [DecidableEq ι] in
/-- **The total fluctuation of the overlap of two replicas.** Let `T` be `A`-Lipschitz on `B` with
values in an inner product space and `‖T‖ ≤ D` there. The mean square distance of
`⟪T z¹, T z²⟫` to its total mean is at most `64 A² D² / κ` plus `N` times
`(32 / κ)² (8 A² D² + 2 A⁴) rowMomentBound β h R`, up to the probability that the exponent plus
`κ ‖z‖²` is not concave on `B`. -/
theorem integral_integral_sq_inner_sub_mean_localizedGibbs_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (hr : ∀ u, ∫ e, Real.exp ⟪r e, u⟫ ∂ν ≤ Real.exp (‖u‖ + ‖u‖ ^ 2 / 2))
    (hB : IsCompact B) (hB0 : volume B ≠ 0) (hBR : ∀ z ∈ B, ‖z‖ ≤ R) (hκ : 0 < κ)
    {T : E → H} (hT : Continuous T) {A D : ℝ} (hA : 0 ≤ A)
    (hlip : ∀ y ∈ B, ∀ z ∈ B, ‖T y - T z‖ ≤ A * ‖y - z‖) (hD : ∀ z ∈ B, ‖T z‖ ≤ D) :
    ∫ ω, ∫ p, (⟪T p.1, T p.2⟫ - ∫ ω', ∫ p, ⟪T p.1, T p.2⟫
            ∂(localizedGibbs B β a h Finset.univ (fun j => r (ω' j))).prod
              (localizedGibbs B β a h Finset.univ (fun j => r (ω' j)))
          ∂Measure.pi (fun _ : ι => ν)) ^ 2
        ∂(localizedGibbs B β a h Finset.univ (fun j => r (ω j))).prod
          (localizedGibbs B β a h Finset.univ (fun j => r (ω j))) ∂Measure.pi (fun _ : ι => ν) ≤
      64 / κ * A ^ 2 * D ^ 2 +
        Fintype.card ι * ((32 / κ) ^ 2 * (8 * A ^ 2 * D ^ 2 + 2 * A ^ 4) * rowMomentBound β h R) +
        (1 + Fintype.card ι) * D ^ 4 *
          (Measure.pi fun _ : ι => ν).real {ω | ¬ ConcaveOn ℝ B fun z =>
          ∑ j, Real.log (Real.cosh (β * ⟪r (ω j), z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2} := by
  classical
  refine (integral_integral_sq_inner_sub_mean_le_of_update hB hB0 hκ (T := fun _ => T)
    (fun _ => hT) hA (fun _ => hD) (S := {ω | ConcaveOn ℝ B fun z =>
      ∑ j, Real.log (Real.cosh (β * ⟪r (ω j), z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2})
    (fun ω hω => ⟨hω, hlip⟩)
    (ψ := fun i ω =>
      ‖∫ z, T z ∂localizedGibbs B β a h (Finset.univ.erase i) (fun j => r (ω j))‖ ^ 2)
    (fun i ω c => ?_) fun i =>
      integral_sq_norm_sq_localizedGibbs_univ_sub_erase_le hr hB hB0 hBR hκ hT hA hlip hD
        i).trans ?_
  · rw [localizedGibbs_congr fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  · rw [Set.compl_ofPred]
    exact le_of_eq (by ring)

omit [DecidableEq ι] in
/-- **The total fluctuation of the overlap of the sites.** The mean square distance of
`∑ j, tanh (β ⟪x j, z¹⟫ + h) tanh (β ⟪x j, z²⟫ + h)` to its total mean is at most
`64 β² Λ N / κ` plus `N` times a constant that only depends on `β² Λ / κ` and `N / κ`, up to the
probability of an exceptional event. On the complement of this event the exponent plus `κ ‖z‖²` is
concave on `B` and `∑ j, ⟪x j, v⟫² ≤ Λ ‖v‖²` for every `v`. -/
theorem integral_integral_sq_sum_tanh_sub_mean_localizedGibbs_le
    (hr : ∀ u, ∫ e, Real.exp ⟪r e, u⟫ ∂ν ≤ Real.exp (‖u‖ + ‖u‖ ^ 2 / 2))
    (hB : IsCompact B) (hB0 : volume B ≠ 0) (hBR : ∀ z ∈ B, ‖z‖ ≤ R) (hκ : 0 < κ) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) :
    ∫ ω, ∫ p, (∑ j, Real.tanh (β * ⟪r (ω j), p.1⟫ + h) * Real.tanh (β * ⟪r (ω j), p.2⟫ + h) -
          ∫ ω', ∫ p, ∑ j, Real.tanh (β * ⟪r (ω' j), p.1⟫ + h) *
              Real.tanh (β * ⟪r (ω' j), p.2⟫ + h)
            ∂(localizedGibbs B β a h Finset.univ (fun j => r (ω' j))).prod
              (localizedGibbs B β a h Finset.univ (fun j => r (ω' j)))
          ∂Measure.pi (fun _ : ι => ν)) ^ 2
        ∂(localizedGibbs B β a h Finset.univ (fun j => r (ω j))).prod
          (localizedGibbs B β a h Finset.univ (fun j => r (ω j))) ∂Measure.pi (fun _ : ι => ν) ≤
      64 / κ * (β ^ 2 * Λ) * Fintype.card ι +
        Fintype.card ι * (2 * ((32 / κ) ^ 2 * (8 * (β ^ 2 * Λ) * Fintype.card ι +
          2 * (β ^ 2 * Λ) ^ 2) * rowMomentBound β h R) + 2) +
        (1 + Fintype.card ι) * (Fintype.card ι : ℝ) ^ 2 *
          (Measure.pi fun _ : ι => ν).real {ω | ¬ ((ConcaveOn ℝ B fun z =>
          ∑ j, Real.log (Real.cosh (β * ⟪r (ω j), z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2) ∧
          ∀ v, ∑ j, ⟪r (ω j), v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2)} := by
  classical
  have hinner : ∀ (ω : ι → X) (y z : E), ⟪tanhVector β h Finset.univ (fun j => r (ω j)) y,
      tanhVector β h Finset.univ (fun j => r (ω j)) z⟫ =
      ∑ j, Real.tanh (β * ⟪r (ω j), y⟫ + h) * Real.tanh (β * ⟪r (ω j), z⟫ + h) := fun ω y z => by
    simp [PiLp.inner_apply, mul_comm]
  have hone := integral_sq_sum_sq_tanh_localizedGibbs_sub_erase_le (ι := ι) (β := β) (a := a)
    (h := h) hr hB hB0 hBR hκ hΛ
  simp only [← norm_sq_integral_tanhVector hB hB0 (s := Finset.univ)] at hone
  simp only [← hinner]
  refine (integral_integral_sq_inner_sub_mean_le_of_update hB hB0 hκ
    (T := fun ω => tanhVector β h Finset.univ fun j => r (ω j))
    (fun ω => continuous_tanhVector) (Real.sqrt_nonneg (β ^ 2 * Λ))
    (fun ω z _ => norm_tanhVector_le z)
    (S := {ω | (ConcaveOn ℝ B fun z =>
      ∑ j, Real.log (Real.cosh (β * ⟪r (ω j), z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2) ∧
      ∀ v, ∑ j, ⟪r (ω j), v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2})
    (fun ω hω => ⟨hω.1, fun y _ z _ => norm_tanhVector_sub_le hω.2 y z⟩)
    (ψ := fun i ω => ∑ j ∈ Finset.univ.erase i, (∫ z, Real.tanh (β * ⟪r (ω j), z⟫ + h)
      ∂localizedGibbs B β a h (Finset.univ.erase i) (fun j => r (ω j))) ^ 2)
    (fun i ω c => ?_) hone).trans ?_
  · have hj : ∀ j ∈ Finset.univ.erase i, r (Function.update ω i c j) = r (ω j) := fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [localizedGibbs_congr hj]
    exact Finset.sum_congr rfl fun j hj' => by rw [hj j hj']
  · have h4 : √(Fintype.card ι : ℝ) ^ 4 = (Fintype.card ι : ℝ) ^ 2 := by
      rw [show √(Fintype.card ι : ℝ) ^ 4 = (√(Fintype.card ι : ℝ) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [Set.compl_ofPred, Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg _), h4]
    exact le_of_eq (by ring)

end SpinGlasses
