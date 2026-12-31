/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTiltedShift
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProdFactorization
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import Statlib.ForMathlib.MeasureTheory.Measure.Prod
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ProductTiltedMarginal

/-!
# Replica averages of fiber observables under a tilted product measure

For a Gibbs law `(μ ⊗ ν).tilted E` on a product `A × B` whose energy is bounded above, the law of
the `A`-marginal is the Gibbs law of the effective energy `a ↦ log ∫ exp (E (a, b)) dν(b)`, and
conditionally on `a` the `B`-coordinate has law `ν.tilted E(a, ·)`.  This is the integrating-out
of an auxiliary coordinate (for example the auxiliary spins of the interpolating system).

## Main declarations

* `integral_pi_tilted_prod_prod_mul`: the replica average of an `A`-observable times a product of
  fiber observables, one for each replica, is the average of the `A`-observable times the product of
  the fiber means under the effective Gibbs law;
* `integral_pi_tilted_prod_fiber_mul`: its case of two fiber observables of distinct replicas;
* `replicaPairAverage_congr_of_forall_ne`: two pair averages agree if their terms agree;
* `replicaPairAverage_tilted_prod_fiber_mul`: the fiber lemma for the pair average of a product
  kernel;
* `replicaPairAverage_tilted_prod_add_fiber_mul`: the same for an energy `D(a) + W(a, b)`, whose
  fiber laws and effective energy are those of `W` alone (up to the term `D(a)`).
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- **Fiber lemma for a product of observables.** Given the `A`-coordinates, the `B`-coordinates of
the replicas are independent, so the average of `(∏ r, g r (x r)) Φ(a)` under the product Gibbs law
is the average of the product of the fiber means and `Φ(a)` under the effective Gibbs law of
`a ↦ log ∫ exp E(a, b) dν(b)`. -/
theorem integral_pi_tilted_prod_prod_mul {R : Type*} [Fintype R]
    {μ : Measure A} [IsFiniteMeasure μ] {ν : Measure B} [IsProbabilityMeasure ν]
    {E : A × B → ℝ} (hE : Measurable E) {C : ℝ} (hC : ∀ x, E x ≤ C) {Φ : (R → A) → ℝ}
    (hΦ : Measurable Φ) {CΦ : ℝ} (hΦb : ∀ a, |Φ a| ≤ CΦ) {g : R → A × B → ℝ}
    (hg : ∀ r, Measurable (g r)) {H : ℝ} (hb : ∀ r x, |g r x| ≤ H) :
    ∫ x : R → A × B, (∏ r, g r (x r)) * Φ (fun r => (x r).1)
        ∂(Measure.pi fun _ => (μ.prod ν).tilted E) =
      ∫ a : R → A, (∏ r, ∫ b, g r (a r, b) ∂ν.tilted fun b => E (a r, b)) * Φ a
        ∂(Measure.pi fun _ => μ.tilted fun a => Real.log (∫ b, Real.exp (E (a, b)) ∂ν)) := by
  have hi : Integrable (fun σ : R → A × B =>
      (∏ r, (g r (σ r) * Real.exp (E (σ r)))) • Φ (fun r => (σ r).1))
      (Measure.pi fun _ : R => μ.prod ν) := by
    refine integrable_of_measurable_bound (M := (H * Real.exp C) ^ Fintype.card R * CΦ)
      ((by fun_prop : Measurable fun σ : R → A × B => ∏ r, (g r (σ r) * Real.exp (E (σ r)))).smul
        (hΦ.comp (by fun_prop : Measurable fun (σ : R → A × B) r => (σ r).1))) fun σ => ?_
    rw [smul_eq_mul]
    refine abs_mul_le_mul_of_abs_le ?_ (hΦb _)
    refine (Finset.abs_prod_le_pow_card Finset.univ (C := H * Real.exp C) fun r _ =>
      abs_mul_le_mul_of_abs_le (hb r _) ?_).trans_eq (by simp)
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (hC _)
  have key := integral_pi_tilted_prod_mul_prod_eq_integral_fst (μ := μ) (ν := ν)
    (integrable_exp_of_ae_le hE.aemeasurable (ae_of_all _ hC)) (f := Φ) (g := g) hi
  simpa only [integral_tilted_eq_div, smul_eq_mul] using key

/-- **Two-replica fiber lemma.** For distinct replicas `i ≠ j`, the `(i, j)` fibers are
conditionally independent given the `A`-coordinates, so the joint expectation of
`Φ(a) h₁(x_i) h₂(x_j)` under the product Gibbs law equals the expectation of `Φ(a)` times the
two fiber means under the effective Gibbs law of `a ↦ log ∫ exp E(a, b) dν(b)`. -/
theorem integral_pi_tilted_prod_fiber_mul {R : Type*} [Fintype R]
    {μ : Measure A} [IsFiniteMeasure μ] {ν : Measure B} [IsProbabilityMeasure ν]
    {E : A × B → ℝ} (hE : Measurable E) {C : ℝ} (hC : ∀ x, E x ≤ C)
    {i j : R} (hij : i ≠ j) {Φ : (R → A) → ℝ} (hΦ : Measurable Φ) {CΦ : ℝ}
    (hΦb : ∀ a, |Φ a| ≤ CΦ) {h₁ h₂ : A × B → ℝ} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    {H : ℝ} (hb₁ : ∀ x, |h₁ x| ≤ H) (hb₂ : ∀ x, |h₂ x| ≤ H) :
    ∫ x : R → A × B, Φ (fun r => (x r).1) * (h₁ (x i) * h₂ (x j))
        ∂(Measure.pi fun _ => (μ.prod ν).tilted E) =
      ∫ a : R → A, Φ a * ((∫ b, h₁ (a i, b) ∂ν.tilted fun b => E (a i, b)) *
          ∫ b, h₂ (a j, b) ∂ν.tilted fun b => E (a j, b))
        ∂(Measure.pi fun _ => μ.tilted fun a => Real.log (∫ b, Real.exp (E (a, b)) ∂ν)) := by
  classical
  have hprob (a : A) : IsProbabilityMeasure (ν.tilted fun b => E (a, b)) :=
    isProbabilityMeasure_tilted_of_ae_le (hE.comp measurable_prodMk_left).aemeasurable
      (ae_of_all _ fun b => hC _)
  obtain ⟨g, hgi, hgj, hg⟩ : ∃ g : R → A × B → ℝ, g i = h₁ ∧ g j = h₂ ∧
      ∀ r, r ≠ i ∧ r ≠ j → g r = 1 :=
    ⟨fun r => if r = i then h₁ else if r = j then h₂ else 1, by simp, by simp [hij.symm],
      fun r hr => by simp [hr.1, hr.2]⟩
  have hr (r : R) : Measurable (g r) ∧ ∀ x, |g r x| ≤ max H 1 := by
    by_cases hri : r = i
    · subst hri; exact hgi ▸ ⟨hh₁, fun x => (hb₁ x).trans (le_max_left _ _)⟩
    by_cases hrj : r = j
    · subst hrj; exact hgj ▸ ⟨hh₂, fun x => (hb₂ x).trans (le_max_left _ _)⟩
    · exact hg r ⟨hri, hrj⟩ ▸ ⟨measurable_const, fun x => by simp⟩
  have key := integral_pi_tilted_prod_prod_mul (μ := μ) (ν := ν) hE hC hΦ hΦb
    (fun r => (hr r).1) fun r => (hr r).2
  have h1 (x : R → A × B) : ∏ r, g r (x r) = h₁ (x i) * h₂ (x j) := by
    rw [Fintype.prod_eq_mul i j hij fun r hr => by rw [hg r hr, Pi.one_apply], hgi, hgj]
  have h2 (a : R → A) : ∏ r, ∫ b, g r (a r, b) ∂ν.tilted (fun b => E (a r, b)) =
      (∫ b, h₁ (a i, b) ∂ν.tilted fun b => E (a i, b)) *
        ∫ b, h₂ (a j, b) ∂ν.tilted fun b => E (a j, b) := by
    rw [Fintype.prod_eq_mul i j hij fun r hr => by simp [hg r hr], hgi, hgj]
  simpa only [h1, h2, mul_comm (Φ _)] using key

/-- The fiber average `a ↦ ∫ h(a, b) dν_a(b)` over the Gibbs laws of `E(a, ·)` is measurable. -/
theorem measurable_integral_tilted_prod_right {ν : Measure B} [IsProbabilityMeasure ν]
    {E : A × B → ℝ} (hE : Measurable E) {h : A × B → ℝ} (hh : Measurable h) :
    Measurable fun a => ∫ b, h (a, b) ∂ν.tilted fun b => E (a, b) := by
  have e : ∀ a, ∫ b, h (a, b) ∂ν.tilted (fun b => E (a, b)) =
      (∫ b, Real.exp (E (a, b)) * h (a, b) ∂ν) / ∫ b, Real.exp (E (a, b)) ∂ν := fun a => by
    rw [integral_tilted, ← integral_div]
    simp only [smul_eq_mul, div_mul_eq_mul_div]
  simp_rw [e]
  exact ((((Real.measurable_exp.comp hE).mul hh).stronglyMeasurable.integral_prod_right'
    (ν := ν)).measurable).div
    ((Real.measurable_exp.comp hE).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

/-- **Two pair averages agree if their terms agree.** The average `replicaPairAverage` is a linear
combination of the integrals of `f(τ) U(τ i, τ j)` with `i ≠ j`, so two of them are equal, also on
different spaces, if these integrals are. -/
theorem replicaPairAverage_congr_of_forall_ne {α β R : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Fintype R] [LinearOrder R] {G : Measure α} {G' : Measure β}
    {f : (R → α) → ℝ} {f' : (R → β) → ℝ} {U : α → α → ℝ} {U' : β → β → ℝ}
    (hi : ∀ i j, i ≠ j → Integrable (fun τ : Option (Option R) → α =>
      f (fun r => τ (some (some r))) * U (τ i) (τ j)) (Measure.pi fun _ => G))
    (hi' : ∀ i j, i ≠ j → Integrable (fun τ : Option (Option R) → β =>
      f' (fun r => τ (some (some r))) * U' (τ i) (τ j)) (Measure.pi fun _ => G'))
    (h : ∀ i j, i ≠ j →
      ∫ τ : Option (Option R) → α, f (fun r => τ (some (some r))) * U (τ i) (τ j)
        ∂(Measure.pi fun _ => G) =
      ∫ τ : Option (Option R) → β, f' (fun r => τ (some (some r))) * U' (τ i) (τ j)
        ∂(Measure.pi fun _ => G')) :
    replicaPairAverage G f U = replicaPairAverage G' f' U' := by
  have hlt (p : R × R) (hp : p ∈ Finset.univ.filter fun p : R × R => p.1 < p.2) :=
    h (some (some p.1)) (some (some p.2)) (by simpa using (Finset.mem_filter.1 hp).2.ne)
  have hnew (r : R) := h (some (some r)) (some none) (by simp)
  simp only [replicaPairAverage_eq_combination _ _ _ hi,
    replicaPairAverage_eq_combination _ _ _ hi', replicaPairCombination_eq, id]
  rw [Finset.sum_congr rfl hlt, Finset.sum_congr rfl fun r _ => hnew r,
    h (some none) none (by simp)]

/-- **Pair averages of fiber observables.** For a kernel `H₁(x) H₂(y)` of the extended states
(spin state and auxiliary coordinate) and an observable of the first coordinates only, the pair
average under the tilted product measure equals the pair average under the marginal Gibbs law of
the kernel `m₁(a) m₂(b)` of the fiber averages `m(a) = ∫ H(a, b) dν_a(b)`, `ν_a` the Gibbs law
of `E(a, ·)`. -/
theorem replicaPairAverage_tilted_prod_fiber_mul {R : Type*} [Fintype R] [LinearOrder R]
    {μ : Measure A} [IsFiniteMeasure μ] [NeZero μ] {ν : Measure B} [IsProbabilityMeasure ν]
    {E : A × B → ℝ} (hE : Measurable E) {C : ℝ} (hC : ∀ x, E x ≤ C)
    {f : (R → A) → ℝ} (hf : Measurable f) {Cf : ℝ} (hfb : ∀ a, |f a| ≤ Cf)
    {H₁ H₂ : A × B → ℝ} (hH₁ : Measurable H₁) (hH₂ : Measurable H₂) {H : ℝ}
    (hb₁ : ∀ x, |H₁ x| ≤ H) (hb₂ : ∀ x, |H₂ x| ≤ H) :
    replicaPairAverage ((μ.prod ν).tilted E) (fun σ : R → A × B => f (fun r => (σ r).1))
        (fun X Y => H₁ X * H₂ Y) =
      replicaPairAverage (μ.tilted fun a => Real.log (∫ b, Real.exp (E (a, b)) ∂ν)) f
        (fun a a' => (∫ b, H₁ (a, b) ∂ν.tilted fun b => E (a, b)) *
          ∫ b, H₂ (a', b) ∂ν.tilted fun b => E (a', b)) := by
  have hi := integrable_exp_of_ae_le (μ := μ.prod ν) hE.aemeasurable (ae_of_all _ hC)
  have hprod₁ : IsProbabilityMeasure ((μ.prod ν).tilted E) := isProbabilityMeasure_tilted hi
  -- the tilt of `μ` is a probability measure
  have hmap := map_fst_tilted_prod hi
  have hprod₂ : IsProbabilityMeasure
      (μ.tilted fun a => Real.log (∫ b, Real.exp (E (a, b)) ∂ν)) :=
    hmap ▸ inferInstance
  have hprobν (a : A) : IsProbabilityMeasure (ν.tilted fun b => E (a, b)) :=
    isProbabilityMeasure_tilted_of_ae_le (hE.comp measurable_prodMk_left).aemeasurable
      (ae_of_all _ fun b => hC _)
  have hm₁ := measurable_integral_tilted_prod_right (ν := ν) hE hH₁
  have hm₂ := measurable_integral_tilted_prod_right (ν := ν) hE hH₂
  have hfm : Measurable fun a : Option (Option R) → A => f (fun r => a (some (some r))) :=
    hf.comp (by fun_prop)
  refine replicaPairAverage_congr_of_forall_ne (fun i j _ => ?_) (fun i j _ => ?_) fun i j hij =>
    integral_pi_tilted_prod_fiber_mul hE hC hij hfm (fun a => hfb _) hH₁ hH₂ hb₁ hb₂
  · exact integrable_of_measurable_bound (M := Cf * (H * H))
      ((hfm.comp (g := fun a : Option (Option R) → A => f (fun r => a (some (some r))))
        (f := fun τ : Option (Option R) → A × B => fun o => (τ o).1) (by fun_prop)).mul
        ((hH₁.comp (measurable_pi_apply i)).mul (hH₂.comp (measurable_pi_apply j)))) fun τ =>
      abs_mul_le_mul_of_abs_le (hfb _) (abs_mul_le_mul_of_abs_le (hb₁ _) (hb₂ _))
  · exact integrable_of_measurable_bound (M := Cf * (H * H))
      (hfm.mul ((hm₁.comp (measurable_pi_apply i)).mul (hm₂.comp (measurable_pi_apply j))))
      fun τ => abs_mul_le_mul_of_abs_le (hfb _) (abs_mul_le_mul_of_abs_le
        (abs_integral_le_of_forall_abs_le _ fun b => hb₁ _)
        (abs_integral_le_of_forall_abs_le _ fun b => hb₂ _))

/-- **Pair averages of fiber observables, additively split energy.** For the energy
`D(a) + W(a, b)` on `A × B`, with `D` and `W` bounded above, the pair average of the product
kernel `H₁(x) H₂(y)` under the tilted product measure, against an observable of the first
coordinates, is the pair average under the Gibbs law of `D(a) + log ∫ exp W(a, b) dν(b)` of the
product kernel of the fiber means `∫ H(a, b) d(ν.tilted W(a, ·))`. -/
theorem replicaPairAverage_tilted_prod_add_fiber_mul {R : Type*} [Fintype R] [LinearOrder R]
    {μ : Measure A} [IsFiniteMeasure μ] [NeZero μ] {ν : Measure B} [IsProbabilityMeasure ν]
    {D : A → ℝ} (hD : Measurable D) {M₀ : ℝ} (hDM : ∀ a, D a ≤ M₀) {W : A × B → ℝ}
    (hW : Measurable W) {C : ℝ} (hC : ∀ x, W x ≤ C) {f : (R → A) → ℝ} (hf : Measurable f)
    {Cf : ℝ} (hfb : ∀ a, |f a| ≤ Cf) {H₁ H₂ : A × B → ℝ} (hH₁ : Measurable H₁)
    (hH₂ : Measurable H₂) {H : ℝ} (hb₁ : ∀ x, |H₁ x| ≤ H) (hb₂ : ∀ x, |H₂ x| ≤ H) :
    replicaPairAverage ((μ.prod ν).tilted fun x => D x.1 + W x)
        (fun σ : R → A × B => f (fun r => (σ r).1)) (fun X Y => H₁ X * H₂ Y) =
      replicaPairAverage (μ.tilted fun a => D a + Real.log (∫ b, Real.exp (W (a, b)) ∂ν)) f
        (fun a a' => (∫ b, H₁ (a, b) ∂ν.tilted fun b => W (a, b)) *
          ∫ b, H₂ (a', b) ∂ν.tilted fun b => W (a', b)) := by
  have hWa : ∀ a, Measurable fun b => W (a, b) := fun a => hW.comp measurable_prodMk_left
  have hlog (a : A) : Real.log (∫ b, Real.exp (D a + W (a, b)) ∂ν) =
      D a + Real.log (∫ b, Real.exp (W (a, b)) ∂ν) := by
    simp_rw [Real.exp_add]
    rw [integral_const_mul, Real.log_mul (Real.exp_pos _).ne'
      (integral_exp_pos_of_ae_le (hWa a).aemeasurable (ae_of_all _ fun b => hC (a, b))).ne',
      Real.log_exp]
  have hfib (a : A) : ν.tilted (fun b => D a + W (a, b)) = ν.tilted fun b => W (a, b) := by
    simp_rw [add_comm (D a)]
    exact Measure.tilted_add_const ν _ _
  have h := replicaPairAverage_tilted_prod_fiber_mul (μ := μ) (ν := ν)
    (E := fun x => D x.1 + W x) ((hD.comp measurable_fst).add hW) (C := M₀ + C)
    (fun x => add_le_add (hDM _) (hC _)) hf hfb hH₁ hH₂ hb₁ hb₂
  simp only [hlog, hfib] at h
  exact h

end MeasureTheory
