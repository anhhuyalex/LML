/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
public import LeanMachineLearning.ForMathlib.Probability.UniformOn
public import Mathlib.Probability.Independence.Integration
public import TauCeti.Probability.Moments.SubGaussian.ExponentialMoments
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

/-!
# Square-exponential moments of sums of independent signs

Let `ε i` be independent uniform signs, and let `σ, τ` be fixed sign vectors with `n` coordinates
and overlap `R = n⁻¹ ∑ i, σ i τ i`.

* `ProbabilityTheory.integral_exp_mul_sq_sum_units_le`:
  `𝔼 exp (s (∑ i ∈ S, ε i σ i)²) ≤ (1 - 2 |S| s)^(-1/2)`.
* `ProbabilityTheory.integral_exp_mul_add_sq_sum_units_le`: for `b (1 + |R|) < 1`,
  `𝔼 exp (b ((∑ i, ε i σ i)² + (∑ i, ε i τ i)²) / (2 n)) ≤ ((1 - b)² - b² R²)^(-1/2)`.

Both bounds are the values for Gaussian variables with the same covariances. The second one follows
from the first one, because the two sums are `A + B` and `A - B`, where `A` is the sum over the
coordinates with `σ i = τ i` and `B` the sum over the others.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- **Square-exponential moment of a sum of signs**, with the constant of the Gaussian case. -/
theorem integral_exp_mul_sq_sum_units_le (S : Finset ι) (σ : ι → ℤˣ) {s : ℝ} (hs : 0 ≤ s)
    (h1 : 2 * (S.card : ℝ) * s < 1) :
    ∫ ε : ι → ℤˣ, Real.exp (s * (∑ i ∈ S, ((ε i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ^ 2)
        ∂(Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)) ≤
      (√(1 - 2 * (S.card : ℝ) * s))⁻¹ := by
  have hcast : Measurable fun u : ℤˣ => ((u : ℤ) : ℝ) := measurable_of_finite _
  have hind : iIndepFun (fun (i : ι) (ε : ι → ℤˣ) => ((ε i : ℤ) : ℝ))
      (Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)) :=
    iIndepFun_pi (X := fun _ (u : ℤˣ) => ((u : ℤ) : ℝ)) fun _ => hcast.aemeasurable
  have hsub := hasSubgaussianMGF_sum_const_mul_of_mem_Icc_of_integral_eq_zero hind (s := S)
    (fun i => ((σ i : ℤ) : ℝ)) (fun i _ => (hcast.comp (measurable_pi_apply i)).aemeasurable)
    (fun i _ => ae_of_all _ fun ε => abs_le.1 (abs_unit_intCast _).le) fun i _ => by
      rw [integral_comp_eval (μ := fun _ : ι => uniformOn (Set.univ : Set ℤˣ))
        (f := fun u : ℤˣ => ((u : ℤ) : ℝ)) hcast.aestronglyMeasurable, integral_units_uniformOn_eq]
      simp
  have hvar : ((∑ i ∈ S, (((σ i : ℤ) : ℝ) ^ 2).toNNReal : NNReal) : ℝ) = S.card := by
    simp
  have h2 := hsub.integral_exp_mul_sq_le (s := s) hs (by rwa [hvar])
  rw [hvar, neg_div, Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow] at h2
  simpa only [mul_comm ((σ _ : ℤ) : ℝ)] using h2

/-- For independent signs, the sums over two disjoint sets of coordinates are independent. -/
theorem indepFun_sum_units_of_disjoint (S T : Finset ι) (hST : Disjoint S T) (σ : ι → ℤˣ) :
    IndepFun (fun ε : ι → ℤˣ => ∑ i ∈ S, ((ε i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ))
      (fun ε : ι → ℤˣ => ∑ i ∈ T, ((ε i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ))
      (Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)) := by
  have hind : iIndepFun (fun (i : ι) (ε : ι → ℤˣ) => ε i)
      (Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)) :=
    iIndepFun_pi (X := fun _ (u : ℤˣ) => u) fun _ => measurable_id.aemeasurable
  have h := (hind.indepFun_finset S T hST fun i => measurable_pi_apply i).comp
    (φ := fun u : S → ℤˣ => ∑ i, ((u i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ))
    (ψ := fun u : T → ℤˣ => ∑ i, ((u i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ))
    (measurable_of_finite _) (measurable_of_finite _)
  convert h using 1 <;> funext ε <;> exact (Finset.sum_coe_sort _ _).symm

/-- **Two sign sums in terms of two sums over disjoint sets.** Let `S` be the set of the coordinates
with `σ i = τ i` and `T` its complement. Then `∑ ε σ = A + B` and `∑ ε τ = A - B`, where `A` and `B`
are the sums of `ε i σ i` over `S` and `T`. The sizes of `S` and `T` are determined by
`∑ i, σ i τ i`. -/
theorem sum_units_eq_add_and_sub_and_card (σ τ : ι → ℤˣ) :
    (∀ ε : ι → ℤˣ, ∑ i, ((ε i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ) =
      ∑ i with σ i = τ i, ((ε i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ) +
        ∑ i with σ i ≠ τ i, ((ε i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ∧
    (∀ ε : ι → ℤˣ, ∑ i, ((ε i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ) =
      ∑ i with σ i = τ i, ((ε i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ) -
        ∑ i with σ i ≠ τ i, ((ε i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ∧
    2 * ((Finset.univ.filter fun i => σ i = τ i).card : ℝ) =
      Fintype.card ι + ∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ) ∧
    2 * ((Finset.univ.filter fun i => σ i ≠ τ i).card : ℝ) =
      Fintype.card ι - ∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ) := by
  have hneg {i : ι} (hi : σ i ≠ τ i) : ((τ i : ℤ) : ℝ) = -((σ i : ℤ) : ℝ) := by
    rcases Int.units_eq_one_or (σ i) with h | h <;>
      rcases Int.units_eq_one_or (τ i) with h' | h' <;> simp_all
  have hτ (ε : ι → ℤˣ) : ∑ i, ((ε i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ) =
      ∑ i with σ i = τ i, ((ε i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ) -
        ∑ i with σ i ≠ τ i, ((ε i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => σ i = τ i), sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i hi => ?_)
    · rw [(Finset.mem_filter.1 hi).2]
    · rw [hneg (Finset.mem_filter.1 hi).2, mul_neg]
  have hcard : ((Finset.univ.filter fun i => σ i = τ i).card : ℝ) +
      (Finset.univ.filter fun i => σ i ≠ τ i).card = Fintype.card ι := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => σ i = τ i
  have hover := hτ σ
  simp only [← sq, Int.units_cast_sq, Finset.sum_const, nsmul_eq_mul, mul_one] at hover
  exact ⟨fun ε => (Finset.sum_filter_add_sum_filter_not _ _ _).symm, hτ, by linarith, by linarith⟩

/-- **Square-exponential moment of two sums of signs with overlap `R`**, with the constant of the
Gaussian case. -/
theorem integral_exp_mul_add_sq_sum_units_le (σ τ : ι → ℤˣ) (hn : 0 < Fintype.card ι) {b R : ℝ}
    (hR : (Fintype.card ι : ℝ) * R = ∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)) (hb : 0 ≤ b)
    (h1 : b * (1 + R) < 1) (h2 : b * (1 - R) < 1) :
    ∫ ε : ι → ℤˣ, Real.exp (b / (2 * Fintype.card ι) *
        ((∑ i, ((ε i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ^ 2 +
          (∑ i, ((ε i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)) ^ 2))
        ∂(Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)) ≤
      (√((1 - b) ^ 2 - b ^ 2 * R ^ 2))⁻¹ := by
  have hnr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hn
  obtain ⟨hσ, hτ, hS, hT⟩ := sum_units_eq_add_and_sub_and_card σ τ
  set S := Finset.univ.filter fun i => σ i = τ i
  set T := Finset.univ.filter fun i => σ i ≠ τ i
  have hdisj : Disjoint S T := Finset.disjoint_filter_filter_not _ _ _
  have hS' : 2 * (S.card : ℝ) * (b / Fintype.card ι) = b * (1 + R) := by
    rw [hS, ← hR]
    field_simp
  have hT' : 2 * (T.card : ℝ) * (b / Fintype.card ι) = b * (1 - R) := by
    rw [hT, ← hR]
    field_simp
  set A : (ι → ℤˣ) → ℝ := fun ε => ∑ i ∈ S, ((ε i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)
  set B : (ι → ℤˣ) → ℝ := fun ε => ∑ i ∈ T, ((ε i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)
  have hprod (ε : ι → ℤˣ) : Real.exp (b / (2 * Fintype.card ι) *
      ((∑ i, ((ε i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ^ 2 +
        (∑ i, ((ε i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)) ^ 2)) =
      Real.exp (b / Fintype.card ι * A ε ^ 2) * Real.exp (b / Fintype.card ι * B ε ^ 2) := by
    rw [hσ, hτ, ← Real.exp_add]
    congr 1
    field_simp
    ring
  simp only [hprod]
  rw [IndepFun.integral_fun_comp_mul_comp (f := fun x => Real.exp (b / Fintype.card ι * x ^ 2))
    (g := fun x => Real.exp (b / Fintype.card ι * x ^ 2))
    (indepFun_sum_units_of_disjoint S T hdisj σ) (measurable_of_finite A).aemeasurable
    (measurable_of_finite B).aemeasurable (by fun_prop) (by fun_prop)]
  have e1 := integral_exp_mul_sq_sum_units_le S σ (s := b / Fintype.card ι) (by positivity)
    (by rwa [hS'])
  have e2 := integral_exp_mul_sq_sum_units_le T σ (s := b / Fintype.card ι) (by positivity)
    (by rwa [hT'])
  rw [hS'] at e1
  rw [hT'] at e2
  refine (mul_le_mul e1 e2 (integral_nonneg fun _ => (Real.exp_pos _).le) (by positivity)).trans
    (le_of_eq ?_)
  rw [← mul_inv, ← Real.sqrt_mul (by linarith)]
  congr 2
  ring

end ProbabilityTheory
