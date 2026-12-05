/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.GibbsReplicaDiffDerivative
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianStein

/-!
# Gaussian integration by parts for replica differences

Let `μ` be a finite measure on any measurable space `α` and let `z ↦ E z` be a path of energies,
uniformly bounded above, with a uniformly bounded derivative `E' z`. For a bounded replica
observable `F` and a path of bounded one-replica observables `h z` with bounded derivative `h' z`,
the replica difference `G z = replicaDiff (μ.tilted (E z)) F (h z)` is bounded with a bounded
derivative (`hasDerivAt_replicaDiff_tilted_moving_replicaDiff`). Stein's lemma for a centred
Gaussian `z ~ 𝒩(0, v)` then gives
`𝔼[z G(z)] = v 𝔼[replicaDiff F (h' z) + replicaDiffWith (replicaDiff · (E' z)) F (h z)]`.

This is the one-coordinate step of every quenched Gaussian integration by parts along a smart
path: the base law is arbitrary (finite spins or continuous auxiliary coordinates), and the
energy may depend on the coordinate in any smooth way, not only through a scalar field.

## Main statements

* `MeasureTheory.abs_replicaDiffWith_replicaDiff_le`: the covariance term is bounded.
* `MeasureTheory.integral_mul_replicaDiff_tilted_gaussianReal`: the Stein identity above.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal

namespace MeasureTheory

/-- The covariance term `replicaDiffWith (replicaDiff ν · e) F h` of the derivative of a replica
difference is bounded by `2|R| · C H · 2(|R| + 1) D` when `|F| ≤ C`, `|h| ≤ H`, `|e| ≤ D`. -/
theorem abs_replicaDiffWith_replicaDiff_le {α R : Type*} [MeasurableSpace α] [Fintype R]
    (ν : Measure α) [IsProbabilityMeasure ν] {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ}
    (hFb : ∀ σ, |F σ| ≤ C) {h : α → ℝ} (hh : Measurable h) {H : ℝ} (hhb : ∀ a, |h a| ≤ H)
    {e : α → ℝ} (he : Measurable e) {D : ℝ} (heb : ∀ a, |e a| ≤ D) :
    |replicaDiffWith (fun G => replicaDiff ν G e) F h| ≤
      2 * (Fintype.card R : ℝ) * (C * H * (2 * ((Fintype.card R : ℝ) + 1) * D)) := by
  have hT (i : Option R) : |replicaDiff ν (fun σ : Option R → α =>
      F (fun j => σ (some j)) * h (σ i)) e| ≤
      C * H * (2 * ((Fintype.card R : ℝ) + 1) * D) := by
    have := abs_replicaDiff_le ν (fun σ : Option R → α => F (fun j => σ (some j)) * h (σ i))
      ((hF.comp (by fun_prop)).mul (hh.comp (measurable_pi_apply i))) (C := C * H)
      (fun σ => by
        rw [abs_mul]
        exact mul_le_mul (hFb _) (hhb _) (abs_nonneg _)
          ((abs_nonneg _).trans (hFb fun j => σ (some j)))) e he heb
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one] at this
    linarith
  rw [replicaDiffWith]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, Nat.abs_cast]
  have h1 := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := (Finset.univ : Finset R)) fun i _ => hT (some i))
  have h2 := mul_le_mul_of_nonneg_left (hT none) (Nat.cast_nonneg (Fintype.card R))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  linarith

/-- **Gaussian integration by parts for a replica difference.** For a path of energies `E z`
bounded above by `B` with derivative `|E' z| ≤ D`, a bounded measurable replica observable `F`
and a path of one-replica observables `|h z| ≤ H` with derivative `|h' z| ≤ H'`, for
`z ~ 𝒩(0, v)`:
`𝔼[z · replicaDiff_z F (h z)] =
v 𝔼[replicaDiff_z F (h' z) + replicaDiffWith (replicaDiff_z · (E' z)) F (h z)]`, where
`replicaDiff_z` is taken under `μ.tilted (E z)`. -/
theorem integral_mul_replicaDiff_tilted_gaussianReal {α R : Type*} [MeasurableSpace α]
    [Fintype R] {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ] (v : ℝ≥0)
    {E E' : ℝ → α → ℝ} (hE : ∀ z, Measurable (E z)) (hE' : ∀ z, Measurable (E' z))
    {B D : ℝ} (hEb : ∀ z a, E z a ≤ B) (hE'b : ∀ z a, |E' z a| ≤ D)
    (hd : ∀ a z, HasDerivAt (fun q => E q a) (E' z a) z)
    {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    {h h' : ℝ → α → ℝ} (hh : ∀ z, Measurable (h z)) (hh' : ∀ z, Measurable (h' z))
    {H H' : ℝ} (hhb : ∀ z a, |h z a| ≤ H) (hh'b : ∀ z a, |h' z a| ≤ H')
    (hhd : ∀ a z, HasDerivAt (fun q => h q a) (h' z a) z) :
    ∫ z, z * replicaDiff (μ.tilted (E z)) F (h z) ∂gaussianReal 0 v =
      v * ∫ z, (replicaDiff (μ.tilted (E z)) F (h' z) +
        replicaDiffWith (fun G => replicaDiff (μ.tilted (E z)) G (E' z)) F (h z))
        ∂gaussianReal 0 v := by
  have hν (z : ℝ) : IsProbabilityMeasure (μ.tilted (E z)) :=
    isProbabilityMeasure_tilted_of_ae_le (hE z).aemeasurable (ae_of_all _ (hEb z))
  have hI (z : ℝ) : Integrable (E' z) (μ.tilted (E z)) :=
    integrable_of_measurable_bound (hE' z) (hE'b z)
  refine integral_id_mul_gaussianReal_eq_of_abs_deriv_le v (fun z =>
    hasDerivAt_replicaDiff_tilted_moving_replicaDiff (s := Set.univ) Filter.univ_mem
      (fun r _ => hE r) (hE' z) (fun r _ => hEb r) (integrable_const D)
      (fun r _ => hE'b r) (fun a r _ => hd a r) hF hFb (fun r _ => hh r) (hh' z)
      (fun r _ => hhb r) (fun r _ => hh'b r) (fun a r _ => hhd a r) (hI z))
    (C' := C * ((Fintype.card R : ℝ) * H' + (Fintype.card R : ℝ) * H') +
      2 * (Fintype.card R : ℝ) * (C * H * (2 * ((Fintype.card R : ℝ) + 1) * D))) (fun z => ?_)
  exact (abs_add_le _ _).trans (add_le_add (abs_replicaDiff_le _ F hF hFb _ (hh' z) (hh'b z))
    (abs_replicaDiffWith_replicaDiff_le _ hF hFb (hh z) (hhb z) (hE' z) (hE'b z)))

end MeasureTheory
