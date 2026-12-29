/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaAffineDerivative
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplica
import LeanMachineLearning.ForMathlib.Probability.Moments.FourthMoment
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Integration by parts in a sign that tilts a Gibbs measure, with a fourth-moment error

Let `α` be a finite set of configurations, let `⟨·⟩_u` be the Gibbs average of finitely many
replicas for the energy `f₀ + u U`, and let `u` be a uniform random sign. For a function `Ψ` of the
replicas, integration by parts in `u` replaces `𝔼 u ⟨Ψ⟩_u` by `𝔼 ⟨Ψ V⟩_u`, where
`V = ∑_r U(σ_r) - |R| ⟨U⟩_u`. If a nonnegative function `g` dominates `Ψ` and `U`, the error is at
most a constant times `𝔼 ⟨g⁴⟩_u`, which is small when `g` is small in `L⁴`.

## Main results

* `MeasureTheory.abs_integral_units_mul_integral_pi_count_tilted_sub_le`: the integration by parts.
* `MeasureTheory.abs_integral_pi_mul_sum_sub_le`: the main term is at most `2 |R|² b ⟨g²⟩`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume I, Section 4.6.
-/

public section

open ProbabilityTheory Set

namespace MeasureTheory

variable {α R : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Finite α] [Fintype R]

/-- **The covariance with a centred sum over the replicas.** If `|Ψ| ≤ ∑_r g(σ_r)` and
`|U| ≤ b g`, then `|⟨Ψ (∑_r U(σ_r) - |R| ⟨U⟩)⟩| ≤ 2 |R|² b ⟨g²⟩`. -/
theorem abs_integral_pi_mul_sum_sub_le (ν : Measure α) [IsProbabilityMeasure ν] {U g : α → ℝ}
    {Ψ : (R → α) → ℝ} {b : ℝ} (hb : 0 ≤ b) (hU : ∀ a, |U a| ≤ b * g a)
    (hΨ : ∀ σ, |Ψ σ| ≤ ∑ r, g (σ r)) :
    |∫ σ, Ψ σ * (∑ r, U (σ r) - Fintype.card R * ∫ a, U a ∂ν) ∂Measure.pi fun _ : R => ν| ≤
      2 * Fintype.card R ^ 2 * b * ∫ a, g a ^ 2 ∂ν := by
  set n : ℝ := (Fintype.card R : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hm : |∫ a, U a ∂ν| ≤ b * ∫ a, |g a| ∂ν := by
    rw [← integral_const_mul]
    exact (abs_integral_le_integral_abs).trans (integral_mono .of_finite .of_finite fun a =>
      (hU a).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hb))
  have hg2 : (∫ a, |g a| ∂ν) ^ 2 ≤ ∫ a, g a ^ 2 ∂ν := by
    simpa only [sq_abs] using
      pow_integral_le_integral_pow_of_even even_two (P := ν) (f := fun a => |g a|)
        .of_finite
  set ℓ := ∫ a, |g a| ∂ν
  have hpt : ∀ σ : R → α, ‖Ψ σ * (∑ r, U (σ r) - n * ∫ a, U a ∂ν)‖ ≤
      b * (3 / 2 * n * ∑ r, g (σ r) ^ 2 + 1 / 2 * n ^ 2 * ℓ ^ 2) := fun σ => by
    have hS2 : (∑ r, g (σ r)) ^ 2 ≤ n * ∑ r, g (σ r) ^ 2 := by
      simpa [hn] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun r => g (σ r))
    have hS0 : 0 ≤ ∑ r, g (σ r) := (abs_nonneg _).trans (hΨ σ)
    have hV : |∑ r, U (σ r) - n * ∫ a, U a ∂ν| ≤ b * (∑ r, g (σ r) + n * ℓ) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hn0, mul_add, Finset.mul_sum]
      refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun r _ => hU _)) ?_
      calc n * |∫ a, U a ∂ν| ≤ n * (b * ℓ) := mul_le_mul_of_nonneg_left hm hn0
        _ = b * (n * ℓ) := by ring
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ (∑ r, g (σ r)) * (b * (∑ r, g (σ r) + n * ℓ)) :=
          mul_le_mul (hΨ σ) hV (abs_nonneg _) hS0
      _ = b * ((∑ r, g (σ r)) ^ 2 + (∑ r, g (σ r)) * (n * ℓ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
          linarith only [hS2, sq_nonneg (∑ r, g (σ r) - n * ℓ)]) hb
  refine (norm_integral_le_of_norm_le Integrable.of_finite (.of_forall hpt)).trans ?_
  rw [integral_const_mul, integral_add_const_of_isProbabilityMeasure _ _ _ .of_finite,
    integral_const_mul, integral_finsetSum _ fun _ _ => .of_finite]
  have he : ∀ r : R, ∫ σ : R → α, g (σ r) ^ 2 ∂Measure.pi (fun _ : R => ν) =
      ∫ a, g a ^ 2 ∂ν := fun r =>
    integral_pi_eval ν r (fun a => g a ^ 2)
      (measurable_of_finite _).aestronglyMeasurable
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]
  calc _ ≤ b * (3 / 2 * n * (n * ∫ a, g a ^ 2 ∂ν) + 1 / 2 * n ^ 2 * ∫ a, g a ^ 2 ∂ν) := by gcongr
    _ = _ := by ring

omit [MeasurableSpace α] [MeasurableSingletonClass α] [Finite α] in
/-- The pointwise bound in `integral_pi_third_cumulant_le`: the numbers `m`, `c₂` and `c₃` are the
mean and the centred moments of `U`, and `ℓ` is the fourth root of the fourth moment `q` of `g`. -/
private theorem abs_mul_third_cumulant_le {U g : α → ℝ} {Ψ : (R → α) → ℝ} {b m c₂ c₃ ℓ q : ℝ}
    (hg : ∀ a, 0 ≤ g a) (hb : 0 ≤ b) (hU : ∀ a, |U a| ≤ b * g a) (hΨ : ∀ σ, |Ψ σ| ≤ ∑ r, g (σ r))
    (hℓ0 : 0 ≤ ℓ) (hℓ4 : ℓ ^ 4 = q) (hm : |m| ≤ b * ℓ) (hc2 : c₂ ≤ (b * ℓ) ^ 2)
    (hc3 : |c₃| ≤ 8 * (b * ℓ) ^ 3) (hc20 : 0 ≤ c₂) (σ : R → α) :
    |Ψ σ| * (|∑ r, U (σ r) - Fintype.card R * m| ^ 3 +
        3 * Fintype.card R * c₂ * |∑ r, U (σ r) - Fintype.card R * m| + Fintype.card R * |c₃|) ≤
      20 * (Fintype.card R + 1) ^ 6 * b ^ 3 * (∑ r, g (σ r) ^ 4 + q) := by
  set n : ℝ := (Fintype.card R : ℝ)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set S := ∑ r, g (σ r) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun r _ => hg _
  set D := S + ℓ with hD
  have hD0 : 0 ≤ D := add_nonneg hS0 hℓ0
  have hℓD : b * ℓ ≤ b * D := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hS0) hb
  have hbℓ : 0 ≤ b * ℓ := mul_nonneg hb hℓ0
  have hV : |∑ r, U (σ r) - n * m| ≤ (n + 1) * (b * D) := by
    refine (abs_sub _ _).trans ?_
    have h1 : |∑ r, U (σ r)| ≤ b * S := by
      rw [hS, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => hU _)
    have h2 : |n * m| ≤ n * (b * D) := by
      rw [abs_mul, abs_of_nonneg hn0]
      exact mul_le_mul_of_nonneg_left (hm.trans hℓD) hn0
    have h3 : b * S ≤ b * D := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hℓ0) hb
    linarith only [h1, h2, h3]
  have h2 := hc2.trans (pow_le_pow_left₀ hbℓ hℓD 2)
  have h3 := hc3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbℓ hℓD 3) (by norm_num))
  have hbD : 0 ≤ b * D := mul_nonneg hb hD0
  have hD4 : D ^ 4 ≤ (n + 1) ^ 3 * (∑ r, g (σ r) ^ 4 + q) := by
    have h := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Option R)))
      (f := fun o => o.elim ℓ fun r => g (σ r)) (fun o _ => by cases o <;> simp [hℓ0, hg]) 3
    simp only [Fintype.sum_option, Option.elim, Finset.card_univ, Fintype.card_option,
      Nat.cast_add, Nat.cast_one, Nat.reduceAdd, hℓ4] at h
    rw [hD, add_comm S ℓ, add_comm _ q]
    exact h
  calc _ ≤ D * (((n + 1) * (b * D)) ^ 3 + 3 * n * (b * D) ^ 2 * ((n + 1) * (b * D)) +
        n * (8 * (b * D) ^ 3)) := by
        gcongr
        exact (hΨ σ).trans (le_add_of_nonneg_right hℓ0)
    _ = ((n + 1) ^ 3 + 3 * n * (n + 1) + 8 * n) * b ^ 3 * D ^ 4 := by ring
    _ ≤ 20 * (n + 1) ^ 3 * b ^ 3 * D ^ 4 := by
        gcongr
        nlinarith only [hn0, mul_nonneg hn0 hn0, mul_nonneg (mul_nonneg hn0 hn0) hn0]
    _ ≤ 20 * (n + 1) ^ 3 * b ^ 3 * ((n + 1) ^ 3 * (∑ r, g (σ r) ^ 4 + q)) := by gcongr
    _ = _ := by ring

/-- The third derivative of a replica average along the tilt, bounded by a fourth moment. -/
private theorem integral_pi_third_cumulant_le (ν : Measure α) [IsProbabilityMeasure ν]
    {U g : α → ℝ} {Ψ : (R → α) → ℝ} {b : ℝ} (hg : ∀ a, 0 ≤ g a) (hb : 0 ≤ b)
    (hU : ∀ a, |U a| ≤ b * g a) (hΨ : ∀ σ, |Ψ σ| ≤ ∑ r, g (σ r)) :
    ∫ σ, |Ψ σ| * (|∑ r, U (σ r) - Fintype.card R * ∫ a, U a ∂ν| ^ 3 +
        3 * Fintype.card R * (∫ a, (U a - ∫ a, U a ∂ν) ^ 2 ∂ν) *
          |∑ r, U (σ r) - Fintype.card R * ∫ a, U a ∂ν| +
        Fintype.card R * |∫ a, (U a - ∫ a, U a ∂ν) ^ 3 ∂ν|) ∂(Measure.pi fun _ : R => ν) ≤
      20 * (Fintype.card R + 1) ^ 7 * b ^ 3 * ∫ a, g a ^ 4 ∂ν := by
  set n : ℝ := (Fintype.card R : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set m := ∫ a, U a ∂ν
  set q := ∫ a, g a ^ 4 ∂ν with hq
  have hq0 : 0 ≤ q := integral_nonneg fun a => pow_nonneg (hg a) 4
  set ℓ : ℝ := q ^ (4⁻¹ : ℝ) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.rpow_nonneg hq0 _
  have hℓ4 : ℓ ^ 4 = q := by
    have h := Real.rpow_inv_natCast_pow hq0 (n := 4) (by norm_num)
    rwa [Nat.cast_ofNat] at h
  have hUℓ : (∫ a, |U a| ^ 4 ∂ν) ^ (4⁻¹ : ℝ) ≤ b * ℓ := by
    have h : ∫ a, |U a| ^ 4 ∂ν ≤ (b * ℓ) ^ 4 := by
      rw [mul_pow, hℓ4, hq, ← integral_const_mul]
      exact integral_mono .of_finite .of_finite fun a => by
        simpa only [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hU a) 4
    refine (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h (by norm_num)).trans_eq ?_
    have h := Real.pow_rpow_inv_natCast (mul_nonneg hb hℓ0) (n := 4) (by norm_num)
    rwa [Nat.cast_ofNat] at h
  have hU0 : 0 ≤ (∫ a, |U a| ^ 4 ∂ν) ^ (4⁻¹ : ℝ) :=
    Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  have hm : |m| ≤ b * ℓ := (abs_integral_le_rpow_integral_abs_pow_four .of_finite).trans hUℓ
  have hc2 : ∫ a, (U a - m) ^ 2 ∂ν ≤ (b * ℓ) ^ 2 :=
    (integral_sub_integral_sq_le_rpow_integral_abs_pow_four .of_discrete).trans
      (pow_le_pow_left₀ hU0 hUℓ 2)
  have hc3 : |∫ a, (U a - m) ^ 3 ∂ν| ≤ 8 * (b * ℓ) ^ 3 :=
    (abs_integral_sub_integral_pow_three_le_rpow_integral_abs_pow_four .of_discrete).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU0 hUℓ 3) (by norm_num))
  have hc20 : 0 ≤ ∫ a, (U a - m) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  set c₂ := ∫ a, (U a - m) ^ 2 ∂ν
  set c₃ := ∫ a, (U a - m) ^ 3 ∂ν
  have hpt := abs_mul_third_cumulant_le hg hb hU hΨ hℓ0 hℓ4 hm hc2 hc3 hc20
  refine (integral_mono .of_finite .of_finite hpt).trans_eq ?_
  have he : ∀ r : R, ∫ σ : R → α, g (σ r) ^ 4 ∂Measure.pi (fun _ : R => ν) = q := fun r =>
    integral_pi_eval ν r (fun a => g a ^ 4)
      (measurable_of_finite _).aestronglyMeasurable
  rw [integral_const_mul, integral_add_const_of_isProbabilityMeasure _ _ _ .of_finite,
    integral_finsetSum _ fun _ _ => .of_finite]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]
  ring

/-- **Integration by parts in a sign, with a fourth-moment error.** Let `⟨·⟩_u` be the average over
the replicas `σ_r`, `r ∈ R`, for the energy `f₀ + u U` on a finite set. Let `|Ψ| ≤ ∑_r g(σ_r)`,
`|U| ≤ b g` and `|U| ≤ B`. For a uniform sign `u`, the difference between `𝔼 u ⟨Ψ⟩_u` and
`𝔼 ⟨Ψ (∑_r U(σ_r) - |R| ⟨U⟩_u)⟩_u` is at most `7 (|R| + 1)⁷ b³ exp (4 B) 𝔼 ⟨g⁴⟩_u`. -/
theorem abs_integral_units_mul_integral_pi_count_tilted_sub_le [Nonempty α] (f₀ : α → ℝ)
    {U g : α → ℝ}
    {Ψ : (R → α) → ℝ} {b B : ℝ} (hg : ∀ a, 0 ≤ g a) (hb : 0 ≤ b) (hB : ∀ a, |U a| ≤ B)
    (hU : ∀ a, |U a| ≤ b * g a) (hΨ : ∀ σ, |Ψ σ| ≤ ∑ r, g (σ r)) :
    |∫ u, ((u : ℤ) : ℝ) * ∫ σ, Ψ σ
          ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => f₀ a + ((u : ℤ) : ℝ) * U a)
          ∂(uniformOn (univ : Set ℤˣ)) -
        ∫ u, ∫ σ, Ψ σ * (∑ r, U (σ r) - Fintype.card R *
            ∫ a, U a ∂Measure.count.tilted fun a => f₀ a + ((u : ℤ) : ℝ) * U a)
          ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => f₀ a + ((u : ℤ) : ℝ) * U a)
          ∂(uniformOn (univ : Set ℤˣ))| ≤
      7 * (Fintype.card R + 1) ^ 7 * b ^ 3 * Real.exp (4 * B) *
        ∫ u, ∫ a, g a ^ 4 ∂(Measure.count.tilted fun a => f₀ a + ((u : ℤ) : ℝ) * U a)
          ∂(uniformOn (univ : Set ℤˣ)) := by
  set J := ∫ u, ∫ a, g a ^ 4 ∂(Measure.count.tilted fun a => f₀ a + ((u : ℤ) : ℝ) * U a)
    ∂(uniformOn (univ : Set ℤˣ)) with hJ
  have hprob : ∀ x : ℝ, IsProbabilityMeasure (Measure.count.tilted fun a => f₀ a + x * U a) :=
    fun x => isProbabilityMeasure_tilted .of_finite
  have hx4 : ∀ x ∈ Icc (-1 : ℝ) 1,
      ∫ a, g a ^ 4 ∂(Measure.count.tilted fun a => f₀ a + x * U a) ≤ Real.exp (4 * B) * J := by
    intro x hx
    have hu : ∀ u : ℤˣ, ∫ a, g a ^ 4 ∂(Measure.count.tilted fun a => f₀ a + x * U a) ≤
        Real.exp (4 * B) *
          ∫ a, g a ^ 4 ∂(Measure.count.tilted fun a => f₀ a + ((u : ℤ) : ℝ) * U a) := fun u => by
      refine (integral_tilted_le_exp_mul_of_abs_sub_le (C := 2 * B) .of_finite
        (measurable_of_finite _) (fun a => ?_) (fun a => pow_nonneg (hg a) 4)
        .of_finite).trans_eq (by ring_nf)
      have h1 : |x - ((u : ℤ) : ℝ)| ≤ 2 := by
        have := abs_sub x ((u : ℤ) : ℝ)
        rw [abs_unit_intCast] at this
        linarith only [this, abs_le.2 hx]
      calc _ = |x - ((u : ℤ) : ℝ)| * |U a| := by rw [← abs_mul]; ring_nf
        _ ≤ 2 * B := mul_le_mul h1 (hB a) (abs_nonneg _) (by norm_num)
    have h := integral_mono (μ := uniformOn (univ : Set ℤˣ)) .of_finite .of_finite hu
    rwa [integral_const, probReal_univ, one_smul, integral_const_mul] at h
  have h := abs_integral_units_mul_integral_pi_count_tilted_affine_sub_le f₀ U Ψ (fun _ => 0)
    (C := 20 * (Fintype.card R + 1) ^ 7 * b ^ 3 * (Real.exp (4 * B) * J)) (fun x hx => ?_)
  · simp only [mul_zero, add_zero] at h
    refine h.trans ?_
    have h0 : 0 ≤ (Fintype.card R + 1 : ℝ) ^ 7 * b ^ 3 * (Real.exp (4 * B) * J) := by
      have : 0 ≤ J := integral_nonneg fun u => integral_nonneg fun a => pow_nonneg (hg a) 4
      positivity
    linarith only [h0]
  · simp only [mul_zero, add_zero, abs_zero, zero_mul]
    refine (integral_pi_third_cumulant_le (Measure.count.tilted fun a => f₀ a + x * U a)
      hg hb hU hΨ).trans ?_
    gcongr
    exact hx4 x hx

end MeasureTheory
