/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted

/-!
# Derivative of the replica difference along a parameter

For a path of energies `E r` on a finite base measure `μ`, the replica difference of a fixed
bounded observable `h` against a bounded replica observable `F`,
`r ↦ replicaDiff (μ.tilted (E r)) F h`, is differentiable. Its derivative is the sum over the
`|R| + 1` replicas of the covariances of `F h(σ_i)` (respectively `F h(σ_*)`) with the sum of the
energy derivatives, i.e. `replicaDiffWith` of the covariance functional. It is obtained from
`hasDerivAt_integral_pi_tilted_of_dominated` for the `Option R`-indexed product. Only a uniform
upper bound on the energy and an integrable bound on its derivative are assumed.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped Topology

namespace MeasureTheory

/-- **Derivative of a replica difference along a parameter path, moving observable.** Both the
energy `E r` and the one-spin observable `h r` depend on the parameter. The derivative is the
replica difference of `∂_r h` plus `replicaDiffWith` of the covariance with the energy derivative.
-/
theorem hasDerivAt_replicaDiff_tilted_moving {α R : Type*} [MeasurableSpace α] [Fintype R]
    {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]
    {E E' : ℝ → α → ℝ} {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hE : ∀ r ∈ s, Measurable (E r))
    {B : ℝ} (hEb : ∀ r ∈ s, ∀ a, E r a ≤ B)
    {b : α → ℝ} (hb : Integrable b μ) (hdb : ∀ r ∈ s, ∀ a, |E' r a| ≤ b a)
    (hd : ∀ a, ∀ r ∈ s, HasDerivAt (fun q => E q a) (E' r a) r)
    {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    {h h' : ℝ → α → ℝ} (hh : ∀ r ∈ s, Measurable (h r))
    {H H' : ℝ} (hhb : ∀ r ∈ s, ∀ a, |h r a| ≤ H) (hh'b : ∀ r ∈ s, ∀ a, |h' r a| ≤ H')
    (hhd : ∀ a, ∀ r ∈ s, HasDerivAt (fun q => h q a) (h' r a) r) :
    HasDerivAt (fun r => replicaDiff (μ.tilted (E r)) F (h r))
      (replicaDiff (μ.tilted (E t)) F (h' t) +
        replicaDiffWith (fun G => (∫ σ : Option R → α, G σ * (∑ k, E' t (σ k))
            ∂(Measure.pi fun _ : Option R => μ.tilted (E t))) -
          (∫ σ : Option R → α, G σ ∂(Measure.pi fun _ : Option R => μ.tilted (E t))) *
            ∫ σ : Option R → α, (∑ k, E' t (σ k))
              ∂(Measure.pi fun _ : Option R => μ.tilted (E t))) F (h t)) t := by
  have hFo : Measurable fun σ : Option R → α => F (fun j => σ (some j)) :=
    hF.comp (by fun_prop)
  have hG (i : Option R) := hasDerivAt_integral_pi_tilted_moving (R := Option R) hs hE hEb hb
    hdb hd (Ψ := fun r σ => F (fun j => σ (some j)) * h r (σ i))
    (Ψ' := fun r σ => F (fun j => σ (some j)) * h' r (σ i))
    (fun r hr => hFo.mul ((hh r hr).comp (measurable_pi_apply i)))
    (C := C * H) (C' := C * H')
    (fun r hr σ =>
      abs_mul_le_mul_of_abs_le (hFb _) (hhb r hr _))
    (fun r hr σ =>
      abs_mul_le_mul_of_abs_le (hFb _) (hh'b r hr _))
    (fun σ r hr => (hhd (σ i) r hr).const_mul _)
  have hsum := (HasDerivAt.fun_sum (u := (Finset.univ : Finset R)) fun i _ => hG (some i)).sub
    ((hG none).const_mul (Fintype.card R : ℝ))
  refine hsum.congr_deriv ?_
  simp only [replicaDiffWith, replicaDiff, Finset.sum_add_distrib, mul_add]
  ring

/-- **Derivative of a replica difference along a parameter path.** -/
theorem hasDerivAt_replicaDiff_tilted {α R : Type*} [MeasurableSpace α] [Fintype R]
    {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]
    {E E' : ℝ → α → ℝ} {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hE : ∀ r ∈ s, Measurable (E r))
    {B : ℝ} (hEb : ∀ r ∈ s, ∀ a, E r a ≤ B)
    {b : α → ℝ} (hb : Integrable b μ) (hdb : ∀ r ∈ s, ∀ a, |E' r a| ≤ b a)
    (hd : ∀ a, ∀ r ∈ s, HasDerivAt (fun q => E q a) (E' r a) r)
    {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    {h : α → ℝ} (hh : Measurable h) {H : ℝ} (hhb : ∀ a, |h a| ≤ H) :
    HasDerivAt (fun r => replicaDiff (μ.tilted (E r)) F h)
      (replicaDiffWith (fun G => (∫ σ : Option R → α, G σ * (∑ k, E' t (σ k))
          ∂(Measure.pi fun _ : Option R => μ.tilted (E t))) -
        (∫ σ : Option R → α, G σ ∂(Measure.pi fun _ : Option R => μ.tilted (E t))) *
          ∫ σ : Option R → α, (∑ k, E' t (σ k))
            ∂(Measure.pi fun _ : Option R => μ.tilted (E t))) F h) t := by
  have := hasDerivAt_replicaDiff_tilted_moving hs hE hEb hb hdb hd hF hFb (h := fun _ => h)
    (h' := fun _ _ => 0) (fun _ _ => hh) (H := H) (H' := 0)
    (fun _ _ a => hhb a) (fun _ _ _ => by simp) (fun a r _ => hasDerivAt_const r (h a))
  refine this.congr_deriv ?_
  rw [show (fun _ : α => (0 : ℝ)) = 0 from rfl, replicaDiff_zero, zero_add]

/-- The covariance functional of the derivative is `replicaDiff` for the `Option R` replicas
(`integral_pi_cov_sum_eq_sum_sub_fresh`): for a probability measure `ν`, a bounded measurable
replica observable `F`, a bounded measurable `h` and an integrable `e'`. -/
theorem replicaDiffWith_cov_eq_replicaDiffWith {α R : Type*} [MeasurableSpace α] [Fintype R]
    (ν : Measure α) [IsProbabilityMeasure ν] {e' : α → ℝ} (hI : Integrable e' ν)
    {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    {h : α → ℝ} (hh : Measurable h) {H : ℝ} (hhb : ∀ a, |h a| ≤ H) :
    replicaDiffWith (fun G => (∫ σ : Option R → α, G σ * (∑ k, e' (σ k))
        ∂(Measure.pi fun _ : Option R => ν)) -
      (∫ σ : Option R → α, G σ ∂(Measure.pi fun _ : Option R => ν)) *
        ∫ σ : Option R → α, (∑ k, e' (σ k)) ∂(Measure.pi fun _ : Option R => ν)) F h =
      replicaDiffWith (fun G => replicaDiff ν G e') F h := by
  have hL (i : Option R) :
      ((∫ σ : Option R → α, F (fun j => σ (some j)) * h (σ i) * (∑ k, e' (σ k))
          ∂(Measure.pi fun _ : Option R => ν)) -
        (∫ σ : Option R → α, F (fun j => σ (some j)) * h (σ i)
          ∂(Measure.pi fun _ : Option R => ν)) *
          ∫ σ : Option R → α, (∑ k, e' (σ k)) ∂(Measure.pi fun _ : Option R => ν)) =
      replicaDiff ν (fun σ : Option R → α => F (fun j => σ (some j)) * h (σ i)) e' := by
    refine integral_pi_cov_sum_eq_sum_sub_fresh (R := Option R) ν
      (fun σ : Option R → α => F (fun j => σ (some j)) * h (σ i)) ?_ (C := C * H) ?_ e' hI
    · exact ((hF.comp (by fun_prop)).mul (hh.comp (measurable_pi_apply i))).aestronglyMeasurable
    · intro σ
      exact abs_mul_le_mul_of_abs_le (hFb _) (hhb _)
  simp only [replicaDiffWith]
  rw [Finset.sum_congr rfl fun i _ => hL (some i), hL none]

/-- **The derivative of a replica difference is a replica difference of replica differences.**
The covariance functional of
`hasDerivAt_replicaDiff_tilted` is `replicaDiff` for the `Option R` replicas. That `μ.tilted (E t)`
is a probability measure follows from the bound `E t ≤ B`. -/
theorem hasDerivAt_replicaDiff_tilted_replicaDiff {α R : Type*} [MeasurableSpace α] [Fintype R]
    {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]
    {E E' : ℝ → α → ℝ} {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hE : ∀ r ∈ s, Measurable (E r))
    {B : ℝ} (hEb : ∀ r ∈ s, ∀ a, E r a ≤ B)
    {b : α → ℝ} (hb : Integrable b μ) (hdb : ∀ r ∈ s, ∀ a, |E' r a| ≤ b a)
    (hd : ∀ a, ∀ r ∈ s, HasDerivAt (fun q => E q a) (E' r a) r)
    {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    {h : α → ℝ} (hh : Measurable h) {H : ℝ} (hhb : ∀ a, |h a| ≤ H) :
    HasDerivAt (fun r => replicaDiff (μ.tilted (E r)) F h)
      (replicaDiffWith (fun G => replicaDiff (μ.tilted (E t)) G (E' t)) F h) t := by
  have ht : t ∈ s := mem_of_mem_nhds hs
  have : IsProbabilityMeasure (μ.tilted (E t)) :=
    isProbabilityMeasure_tilted_of_ae_le (hE t ht).aemeasurable (ae_of_all _ (hEb t ht))
  have hI : Integrable (E' t) (μ.tilted (E t)) :=
    integrable_tilted_of_hasDerivAt (Filter.eventually_of_mem hs fun r hr =>
      (hE r hr).aestronglyMeasurable) (ae_of_all _ (hEb t ht)) hb (ae_of_all _ (hdb t ht))
      (ae_of_all _ fun a => hd a t ht)
  rw [← replicaDiffWith_cov_eq_replicaDiffWith (μ.tilted (E t)) hI hF hFb hh hhb]
  exact hasDerivAt_replicaDiff_tilted hs hE hEb hb hdb hd hF hFb hh hhb

/-- **Moving observable, covariance as a replica difference.** Both the energy and the one-spin
observable move; the derivative is `replicaDiff` of `∂_r h` plus `replicaDiffWith` of the
replica difference against the energy derivative. -/
theorem hasDerivAt_replicaDiff_tilted_moving_replicaDiff {α R : Type*} [MeasurableSpace α]
    [Fintype R] {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]
    {E E' : ℝ → α → ℝ} {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hE : ∀ r ∈ s, Measurable (E r))
    {B : ℝ} (hEb : ∀ r ∈ s, ∀ a, E r a ≤ B)
    {b : α → ℝ} (hb : Integrable b μ) (hdb : ∀ r ∈ s, ∀ a, |E' r a| ≤ b a)
    (hd : ∀ a, ∀ r ∈ s, HasDerivAt (fun q => E q a) (E' r a) r)
    {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    {h h' : ℝ → α → ℝ} (hh : ∀ r ∈ s, Measurable (h r))
    {H H' : ℝ} (hhb : ∀ r ∈ s, ∀ a, |h r a| ≤ H) (hh'b : ∀ r ∈ s, ∀ a, |h' r a| ≤ H')
    (hhd : ∀ a, ∀ r ∈ s, HasDerivAt (fun q => h q a) (h' r a) r) :
    HasDerivAt (fun r => replicaDiff (μ.tilted (E r)) F (h r))
      (replicaDiff (μ.tilted (E t)) F (h' t) +
        replicaDiffWith (fun G => replicaDiff (μ.tilted (E t)) G (E' t)) F (h t)) t := by
  have ht : t ∈ s := mem_of_mem_nhds hs
  have : IsProbabilityMeasure (μ.tilted (E t)) :=
    isProbabilityMeasure_tilted_of_ae_le (hE t ht).aemeasurable (ae_of_all _ (hEb t ht))
  have hI : Integrable (E' t) (μ.tilted (E t)) :=
    integrable_tilted_of_hasDerivAt (Filter.eventually_of_mem hs fun r hr =>
      (hE r hr).aestronglyMeasurable) (ae_of_all _ (hEb t ht)) hb (ae_of_all _ (hdb t ht))
      (ae_of_all _ fun a => hd a t ht)
  rw [← replicaDiffWith_cov_eq_replicaDiffWith (μ.tilted (E t)) hI hF hFb (hh t ht) (hhb t ht)]
  exact hasDerivAt_replicaDiff_tilted_moving hs hE hEb hb hdb hd hF hFb hh hhb hh'b hhd

end MeasureTheory
