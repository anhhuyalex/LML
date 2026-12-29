/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.ProductDensityL1
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# `L¹` contraction to the marginals of a product measure

Integrating out all the coordinates but one is a contraction of `L¹`
(`MeasureTheory.integral_abs_integral_update_sub_le`). For a probability density `f` on `L → Y` and
a product density `g = ∏ U_ℓ(ε_ℓ)`, the product of the marginals of `f` is at `L¹` distance at most
`(1 + |L|)` times the distance of `f` to `g` from `f`
(`MeasureTheory.integral_abs_sub_prod_integral_update_le`), by the tensor inequality
`MeasureTheory.integral_abs_prod_sub_prod_le_sum`; this is Talagrand's (6.159)-(6.164).
-/

@[expose] public section

open Finset MeasureTheory Function

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (j : ι) [IsProbabilityMeasure (μ j)]

/-- **`L¹` contraction to a one-coordinate marginal.** For two integrable functions `f, g` on a
product of spaces, the `L¹(μ j)` distance of their one-coordinate marginals
`t ↦ ∫ f (update x j t) dπ(x)` is at most their `L¹(π)` distance. -/
theorem integral_abs_integral_update_sub_le {f g : (∀ i, X i) → ℝ}
    (hf : Integrable f (Measure.pi μ)) (hg : Integrable g (Measure.pi μ)) :
    ∫ t, |∫ x, f (update x j t) ∂Measure.pi μ - ∫ x, g (update x j t) ∂Measure.pi μ| ∂μ j ≤
      ∫ x, |f x - g x| ∂Measure.pi μ := by
  have hh : Integrable (fun x => f x - g x) (Measure.pi μ) := hf.sub hg
  have hP : Integrable (fun p : (∀ i, X i) × X j => |f (update p.1 j p.2) - g (update p.1 j p.2)|)
      ((Measure.pi μ).prod (μ j)) := (integrable_update_pi μ j hh).abs
  have hfs := integrable_update_pi μ j hf
  have hgs := integrable_update_pi μ j hg
  calc ∫ t, |∫ x, f (update x j t) ∂Measure.pi μ - ∫ x, g (update x j t) ∂Measure.pi μ| ∂μ j
      ≤ ∫ t, ∫ x, |f (update x j t) - g (update x j t)| ∂Measure.pi μ ∂μ j := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hP.integral_prod_right
          ?_
        filter_upwards [hfs.prod_left_ae, hgs.prod_left_ae] with t h1 h2
        rw [← integral_sub h1 h2]
        exact abs_integral_le_integral_abs
    _ = ∫ x, |f x - g x| ∂Measure.pi μ := by
        rw [integral_integral_swap (f := fun t x => |f (update x j t) - g (update x j t)|)
          (by exact hP.swap),
          integral_pi_eq_integral_update μ j hh.abs]

variable {L Y : Type*} [Fintype L] [LinearOrder L] [DecidableEq L] [MeasurableSpace Y]
  (η : Measure Y)
  [IsProbabilityMeasure η]

omit [LinearOrder L] in
/-- The one-coordinate marginal of a product density is the factor. -/
theorem integral_prod_update_eq (U : L → Y → ℝ) (hU : ∀ m, ∫ y, U m y ∂η = 1) (ℓ : L) (y : Y) :
    ∫ ε, ∏ m, U m (update ε ℓ y m) ∂(Measure.pi fun _ : L => η) = U ℓ y := by
  have h : ∀ ε : L → Y, ∏ m, U m (update ε ℓ y m) =
      ∏ m, (if m = ℓ then fun _ => U ℓ y else U m) (ε m) := fun ε =>
    Finset.prod_congr rfl fun m _ => by
      by_cases hm : m = ℓ
      · subst hm; simp
      · simp [hm]
  simp_rw [h]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : L => η)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ)]
  have : ∏ m ∈ Finset.univ.erase ℓ, ∫ y', (if m = ℓ then fun _ => U ℓ y else U m) y' ∂η = 1 :=
    Finset.prod_eq_one fun m hm => by
      simp [Finset.ne_of_mem_erase hm, hU m]
  rw [this]
  simp

omit [LinearOrder L] in
/-- The one-coordinate marginals `V_ℓ(y) = ∫ f (update ε ℓ y)` of a probability density `f` are
probability densities. -/
theorem marginal_density_nonneg_integrable_integral_eq_one {f : (L → Y) → ℝ} (hf0 : ∀ ε, 0 ≤ f ε)
    (hf : Integrable f (Measure.pi fun _ : L => η))
    
    (hf1 : ∫ ε, f ε ∂(Measure.pi fun _ : L => η) = 1) (ℓ : L) :
    (∀ y, 0 ≤ ∫ ε', f (update ε' ℓ y) ∂(Measure.pi fun _ : L => η)) ∧
    Integrable (fun y => ∫ ε', f (update ε' ℓ y) ∂(Measure.pi fun _ : L => η)) η ∧
    ∫ y, ∫ ε', f (update ε' ℓ y) ∂(Measure.pi fun _ : L => η) ∂η = 1 := by
  have hP : Integrable (fun p : (L → Y) × Y => f (update p.1 ℓ p.2))
      ((Measure.pi fun _ : L => η).prod η) := integrable_update_pi (fun _ : L => η) ℓ hf
  refine ⟨fun y => integral_nonneg fun _ => hf0 _, hP.integral_prod_right, ?_⟩
  rw [integral_integral_swap (f := fun y x => f (update x ℓ y)) (by exact hP.swap),
    ← integral_pi_eq_integral_update (fun _ : L => η) ℓ hf, hf1]

omit [LinearOrder L] in
/-- A probability density is at `L¹` distance at most `2` from the product of its marginals. -/
theorem integral_abs_sub_prod_integral_update_le_two {f : (L → Y) → ℝ} (hf0 : ∀ ε, 0 ≤ f ε)
    (hf : Integrable f (Measure.pi fun _ : L => η))
    (hf1 : ∫ ε, f ε ∂(Measure.pi fun _ : L => η) = 1) :
    ∫ ε, |f ε - ∏ ℓ, ∫ ε', f (update ε' ℓ (ε ℓ)) ∂(Measure.pi fun _ : L => η)|
        ∂(Measure.pi fun _ : L => η) ≤ 2 := by
  set π : Measure (L → Y) := Measure.pi fun _ : L => η with hπ
  set V : L → Y → ℝ := fun ℓ y => ∫ ε', f (update ε' ℓ y) ∂π with hV
  have hfacts := fun ℓ => marginal_density_nonneg_integrable_integral_eq_one η hf0 hf hf1 ℓ
  have hVp : Integrable (fun ε : L → Y => ∏ ℓ, V ℓ (ε ℓ)) π :=
    Integrable.fintype_prod fun ℓ => (hfacts ℓ).2.1
  have hVp0 : ∀ ε : L → Y, 0 ≤ ∏ ℓ, V ℓ (ε ℓ) := fun ε =>
    Finset.prod_nonneg fun ℓ _ => (hfacts ℓ).1 _
  have hVp1 : ∫ ε, ∏ ℓ, V ℓ (ε ℓ) ∂π = 1 := by
    rw [integral_fintype_prod_eq_prod (μ := fun _ : L => η)]
    exact Finset.prod_eq_one fun ℓ _ => (hfacts ℓ).2.2
  calc ∫ ε, |f ε - ∏ ℓ, V ℓ (ε ℓ)| ∂π ≤ ∫ ε, (f ε + ∏ ℓ, V ℓ (ε ℓ)) ∂π :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hf.add hVp)
          (ae_of_all _ fun ε => by
            have := hf0 ε; have := hVp0 ε
            rw [abs_le]; constructor <;> linarith)
    _ = 2 := by rw [integral_add hf hVp, hf1, hVp1]; norm_num

omit [LinearOrder L] in
/-- On an empty index type the only probability density is `1`, the empty product of its
marginals. -/
theorem integral_abs_sub_prod_integral_update_of_isEmpty [IsEmpty L] {f : (L → Y) → ℝ}
    (hf1 : ∫ ε, f ε ∂(Measure.pi fun _ : L => η) = 1) :
    ∫ ε, |f ε - ∏ ℓ, ∫ ε', f (update ε' ℓ (ε ℓ)) ∂(Measure.pi fun _ : L => η)|
        ∂(Measure.pi fun _ : L => η) = 0 := by
  have hc (ε : L → Y) : f ε = 1 := by
    rw [← hf1, integral_congr_ae (ae_of_all _ fun ε' => congrArg f (Subsingleton.elim ε' ε)),
      integral_const]
    simp
  simp [hc]

/-- **(6.164) with the marginals of a density.** Let `f` be a probability density on `L → Y` for
`η^{⊗ L}` and `g = ∏_ℓ U_ℓ(ε_ℓ)` a product of probability densities. The product of the
one-coordinate marginals `V_ℓ(y) = ∫ f (update ε ℓ y)` of `f` is at `L¹` distance from `f` at most
`(1 + |L|)` times the `L¹` distance of `f` to `g`. -/
theorem integral_abs_sub_prod_integral_update_le {f : (L → Y) → ℝ} (hf0 : ∀ ε, 0 ≤ f ε)
    (hf : Integrable f (Measure.pi fun _ : L => η))
    (hf1 : ∫ ε, f ε ∂(Measure.pi fun _ : L => η) = 1)
    {U : L → Y → ℝ} (hU0 : ∀ m y, 0 ≤ U m y) (hUi : ∀ m, Integrable (U m) η)
    (hU1 : ∀ m, ∫ y, U m y ∂η = 1) :
    ∫ ε, |f ε - ∏ ℓ, ∫ ε', f (update ε' ℓ (ε ℓ)) ∂(Measure.pi fun _ : L => η)|
        ∂(Measure.pi fun _ : L => η) ≤
      (1 + Fintype.card L) * ∫ ε, |f ε - ∏ ℓ, U ℓ (ε ℓ)| ∂(Measure.pi fun _ : L => η) := by
  set π : Measure (L → Y) := Measure.pi fun _ : L => η with hπ
  set V : L → Y → ℝ := fun ℓ y => ∫ ε', f (update ε' ℓ y) ∂π with hV
  have hg : Integrable (fun ε : L → Y => ∏ ℓ, U ℓ (ε ℓ)) π := Integrable.fintype_prod hUi
  have hV0 : ∀ ℓ y, 0 ≤ V ℓ y := fun ℓ y => integral_nonneg fun _ => hf0 _
  have hP : ∀ ℓ, Integrable (fun p : (L → Y) × Y => f (update p.1 ℓ p.2)) (π.prod η) := fun ℓ =>
    integrable_update_pi (fun _ : L => η) ℓ hf
  have hVi : ∀ ℓ, Integrable (V ℓ) η := fun ℓ => (hP ℓ).integral_prod_right
  have hV1 : ∀ ℓ, ∫ y, V ℓ y ∂η = 1 := fun ℓ => by
    simp only [hV]
    rw [integral_integral_swap (f := fun y x => f (update x ℓ y)) (by exact (hP ℓ).swap),
      ← integral_pi_eq_integral_update (fun _ : L => η) ℓ hf, hf1]
  -- the marginals of the product density `g` are the factors, and are close to those of `f`
  have hVg : ∀ ℓ, ∫ y, |V ℓ y - U ℓ y| ∂η ≤ ∫ ε, |f ε - ∏ m, U m (ε m)| ∂π := fun ℓ => by
    have h := integral_abs_integral_update_sub_le (fun _ : L => η) ℓ hf hg
    simp only [integral_prod_update_eq η U hU1 ℓ] at h
    exact h
  have hVprod : ∫ ε, |∏ ℓ, U ℓ (ε ℓ) - ∏ ℓ, V ℓ (ε ℓ)| ∂π ≤
      ∑ ℓ, ∫ y, |U ℓ y - V ℓ y| ∂η :=
    integral_abs_prod_sub_prod_le_sum (μ := fun _ : L => η) hU0 hV0 hUi hVi hU1 hV1
  have hVp : Integrable (fun ε : L → Y => ∏ ℓ, V ℓ (ε ℓ)) π := Integrable.fintype_prod hVi
  calc ∫ ε, |f ε - ∏ ℓ, V ℓ (ε ℓ)| ∂π
      ≤ ∫ ε, (|f ε - ∏ ℓ, U ℓ (ε ℓ)| + |∏ ℓ, U ℓ (ε ℓ) - ∏ ℓ, V ℓ (ε ℓ)|) ∂π :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          ((hf.sub hg).abs.add (hg.sub hVp).abs) (ae_of_all _ fun ε => by
            have := abs_sub_le (f ε) (∏ ℓ, U ℓ (ε ℓ)) (∏ ℓ, V ℓ (ε ℓ))
            exact this)
    _ = ∫ ε, |f ε - ∏ ℓ, U ℓ (ε ℓ)| ∂π + ∫ ε, |∏ ℓ, U ℓ (ε ℓ) - ∏ ℓ, V ℓ (ε ℓ)| ∂π :=
        integral_add (hf.sub hg).abs (hg.sub hVp).abs
    _ ≤ ∫ ε, |f ε - ∏ ℓ, U ℓ (ε ℓ)| ∂π + ∑ ℓ : L, ∫ ε, |f ε - ∏ m, U m (ε m)| ∂π := by
        refine add_le_add le_rfl (hVprod.trans (sum_le_sum fun ℓ _ => ?_))
        simpa only [abs_sub_comm] using hVg ℓ
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end MeasureTheory
