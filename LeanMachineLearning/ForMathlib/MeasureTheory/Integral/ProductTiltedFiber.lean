/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteReplicaTiltedShift
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProdFactorization
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct

/-!
# Replica averages of fiber observables under a tilted product measure

For a Gibbs law `(μ ⊗ ν).tilted E` on a product `A × B` whose energy is bounded above, the law of
the `A`-marginal is the Gibbs law of the effective energy `a ↦ log ∫ exp (E (a, b)) dν(b)`, and
conditionally on `a` the `B`-coordinate has law `ν.tilted E(a, ·)`.  This is the integrating-out
of an auxiliary coordinate (for example the auxiliary spins of the interpolating system).

## Main declarations

* `integral_tilted_fiber_mul`: the exponential weight times an observable integrates to the
  partition function times the Gibbs mean.
* `integral_pi_tilted_prod_fiber_mul`: for two distinct replicas, an `A`-observable times a
  product of two fiber observables has the same replica integral as the `A`-observable times the
  product of the two fiber means under the effective Gibbs law (the case of the weights
  `(if r = i then h₁ else 1) * (if r = j then h₂ else 1)` of
  `integral_pi_tilted_prod_mul_prod_eq_integral_fst`).
* `replicaPairAverage_tilted_prod_fiber_mul`: the same for the pair average of a product kernel;
* `replicaPairAverage_tilted_prod_add_fiber_mul`: the same for an energy `D(a) + W(a, b)`, whose
  fiber laws and effective energy are those of `W` alone (up to the term `D(a)`).
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- **The exponential weight times an observable integrates to the partition function times the
Gibbs mean.** For every measure `ν` and every energy `E` with nonzero partition function
`∫ exp E dν` (no integrability, measurability or probability hypothesis is needed). -/
theorem integral_tilted_fiber_mul {ν : Measure B} {E : B → ℝ}
    (hZ : ∫ b, Real.exp (E b) ∂ν ≠ 0) (h : B → ℝ) :
    ∫ b, Real.exp (E b) * h b ∂ν =
      (∫ b, Real.exp (E b) ∂ν) * ∫ b, h b ∂ν.tilted E := by
  rw [integral_tilted]
  simp only [smul_eq_mul, div_eq_inv_mul, mul_assoc]
  rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hZ, one_mul]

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
  obtain ⟨Z, hZdef⟩ : ∃ Z : A → ℝ, Z = fun a => ∫ b, Real.exp (E (a, b)) ∂ν := ⟨_, rfl⟩
  have hEa : ∀ a, Measurable fun b => E (a, b) := fun a => hE.comp measurable_prodMk_left
  have hZpos : ∀ a, 0 < Z a := fun a => by
    rw [hZdef]
    exact integral_exp_pos_of_ae_le (hEa a).aemeasurable (ae_of_all _ fun b => hC _)
  obtain ⟨m₁, hm₁def⟩ : ∃ m : A → ℝ,
      m = fun a => ∫ b, h₁ (a, b) ∂ν.tilted fun b => E (a, b) := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂def⟩ : ∃ m : A → ℝ,
      m = fun a => ∫ b, h₂ (a, b) ∂ν.tilted fun b => E (a, b) := ⟨_, rfl⟩
  have hm₁ : ∀ a, ∫ b, h₁ (a, b) * Real.exp (E (a, b)) ∂ν = Z a * m₁ a := fun a => by
    simp_rw [mul_comm (h₁ _)]
    rw [hZdef, hm₁def]
    exact integral_tilted_fiber_mul (integral_exp_pos_of_ae_le (hEa a).aemeasurable
      (ae_of_all _ fun b => hC _)).ne' (fun b => h₁ (a, b))
  have hm₂ : ∀ a, ∫ b, h₂ (a, b) * Real.exp (E (a, b)) ∂ν = Z a * m₂ a := fun a => by
    simp_rw [mul_comm (h₂ _)]
    rw [hZdef, hm₂def]
    exact integral_tilted_fiber_mul (integral_exp_pos_of_ae_le (hEa a).aemeasurable
      (ae_of_all _ fun b => hC _)).ne' (fun b => h₂ (a, b))
  -- the weights `g r = (if r = i then h₁ else 1) * (if r = j then h₂ else 1)`
  obtain ⟨g, hgdef⟩ : ∃ g : R → A × B → ℝ, g = fun r x =>
      (if r = i then h₁ x else 1) * (if r = j then h₂ x else 1) := ⟨_, rfl⟩
  have hprod : ∀ σ : R → A × B, ∏ r, g r (σ r) = h₁ (σ i) * h₂ (σ j) := fun σ => by
    rw [hgdef]
    simp only
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i (fun r => h₁ (σ r)),
      Finset.prod_ite_eq' Finset.univ j (fun r => h₂ (σ r))]
    simp
  have hgm : ∀ r, Measurable (g r) := fun r => by
    rw [hgdef]
    by_cases hri : r = i <;> by_cases hrj : r = j <;> simp only [hri, hrj, ite_true, ite_false] <;>
      fun_prop
  have hgb : ∀ r x, |g r x| ≤ max H 1 * max H 1 := fun r x => by
    have h1 : |if r = i then h₁ x else 1| ≤ max H 1 := by
      split_ifs
      · exact (hb₁ x).trans (le_max_left _ _)
      · simp
    have h2 : |if r = j then h₂ x else 1| ≤ max H 1 := by
      split_ifs
      · exact (hb₂ x).trans (le_max_left _ _)
      · simp
    rw [hgdef, abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have hE' : Integrable (fun p => Real.exp (E p)) (μ.prod ν) :=
    integrable_exp_of_ae_le hE.aemeasurable (ae_of_all _ hC)
  have hi : Integrable (fun σ : R → A × B =>
      (∏ r, (g r (σ r) * Real.exp (E (σ r)))) • Φ (fun r => (σ r).1))
      (Measure.pi fun _ : R => μ.prod ν) := by
    refine integrable_of_measurable_bound (M := (max H 1 * max H 1 * Real.exp C) ^ Fintype.card R *
      CΦ) ?_ fun σ => ?_
    · exact (Finset.measurable_prod _ fun r _ => ((hgm r).mul (Real.measurable_exp.comp hE)).comp
        (measurable_pi_apply r)).smul (hΦ.comp (measurable_pi_iff.2 fun r =>
          measurable_fst.comp (measurable_pi_apply r)))
    · rw [smul_eq_mul, abs_mul]
      refine mul_le_mul ?_ (hΦb _) (abs_nonneg _) (by positivity)
      refine (Finset.abs_prod_le_pow_card Finset.univ
        (C := max H 1 * max H 1 * Real.exp C) fun r _ => ?_).trans_eq (by simp)
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hgb r _) (Real.exp_le_exp.2 (hC _)) (Real.exp_pos _).le (by positivity)
  have key := integral_pi_tilted_prod_mul_prod_eq_integral_fst (μ := μ) (ν := ν) hE' (f := Φ)
    (g := g) hi
  simp only [hprod, smul_eq_mul] at key
  rw [show (fun σ : R → A × B => Φ (fun r => (σ r).1) * (h₁ (σ i) * h₂ (σ j))) =
    fun σ => h₁ (σ i) * h₂ (σ j) * Φ (fun r => (σ r).1) from funext fun σ => mul_comm _ _]
  refine key.trans (integral_congr_ae (ae_of_all _ fun a => ?_))
  have hZ1 : ∀ a, ∫ b, Real.exp (E (a, b)) ∂ν = Z a := fun a => by rw [hZdef]
  have hG : ∀ r, (∫ b, g r (a r, b) * Real.exp (E (a r, b)) ∂ν) / ∫ b, Real.exp (E (a r, b)) ∂ν =
      (if r = i then m₁ (a r) else 1) * (if r = j then m₂ (a r) else 1) := fun r => by
    rw [hZ1, div_eq_iff (hZpos _).ne']
    by_cases hri : r = i
    · subst hri
      simp only [hgdef, ite_true, hij, ite_false, mul_one]
      rw [hm₁, mul_comm]
    · by_cases hrj : r = j
      · subst hrj
        simp only [hgdef, hri, ite_true, ite_false, one_mul]
        rw [hm₂, mul_comm]
      · simp only [hgdef, hri, hrj, ite_false, one_mul, mul_one]
        exact hZ1 _
  simp only [hG, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  rw [mul_comm, hm₁def, hm₂def]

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
  have hi : Integrable (fun x => Real.exp (E x)) (μ.prod ν) :=
    integrable_exp_of_ae_le hE.aemeasurable (ae_of_all _ hC)
  have hprod₁ : IsProbabilityMeasure ((μ.prod ν).tilted E) := isProbabilityMeasure_tilted hi
  have hmap := map_fst_tilted_prod hi
  have hprod₂ : IsProbabilityMeasure
      (μ.tilted fun a => Real.log (∫ b, Real.exp (E (a, b)) ∂ν)) := by
    rw [← hmap]
    infer_instance
  have hmeas₁ (i j : Option (Option R)) : Measurable fun τ : Option (Option R) → A × B =>
      f (fun r => (τ (some (some r))).1) * (H₁ (τ i) * H₂ (τ j)) :=
    (hf.comp (measurable_pi_iff.2 fun r =>
      measurable_fst.comp (measurable_pi_apply (some (some r))))).mul
      ((hH₁.comp (measurable_pi_apply i)).mul (hH₂.comp (measurable_pi_apply j)))
  have hm₁ := measurable_integral_tilted_prod_right (ν := ν) hE hH₁
  have hm₂ := measurable_integral_tilted_prod_right (ν := ν) hE hH₂
  have hmeas₂ (i j : Option (Option R)) : Measurable fun τ : Option (Option R) → A =>
      f (fun r => τ (some (some r))) * ((∫ b, H₁ (τ i, b) ∂ν.tilted (fun b => E (τ i, b))) *
        ∫ b, H₂ (τ j, b) ∂ν.tilted (fun b => E (τ j, b))) :=
    (hf.comp (measurable_pi_iff.2 fun r => measurable_pi_apply (some (some r)))).mul
      ((hm₁.comp (measurable_pi_apply i)).mul (hm₂.comp (measurable_pi_apply j)))
  have hprobν (a : A) : IsProbabilityMeasure (ν.tilted fun b => E (a, b)) :=
    isProbabilityMeasure_tilted_of_ae_le (hE.comp measurable_prodMk_left).aemeasurable
      (ae_of_all _ fun b => hC _)
  have hbm₁ (a : A) : |∫ b, H₁ (a, b) ∂ν.tilted fun b => E (a, b)| ≤ H :=
    abs_integral_le_of_forall_abs_le _ fun b => hb₁ _
  have hbm₂ (a : A) : |∫ b, H₂ (a, b) ∂ν.tilted fun b => E (a, b)| ≤ H :=
    abs_integral_le_of_forall_abs_le _ fun b => hb₂ _
  have hbdd : ∀ {x y z : ℝ}, |x| ≤ Cf → |y| ≤ H → |z| ≤ H → |x * (y * z)| ≤ Cf * (H * H) :=
    fun hx hy hz => by
      rw [abs_mul, abs_mul]
      exact mul_le_mul hx (mul_le_mul hy hz (abs_nonneg _) ((abs_nonneg _).trans hy))
        (by positivity) ((abs_nonneg _).trans hx)
  have T1 := integral_replicaPairAverage_eq_combination (Ω := Unit) (R := R)
    (Measure.dirac ()) (fun _ => (μ.prod ν).tilted E)
    (fun σ : R → A × B => f (fun r => (σ r).1)) (fun _ X Y => H₁ X * H₂ Y)
    (fun i j _ => integrable_of_measurable_bound (hmeas₁ i j) (M := Cf * (H * H)) fun τ =>
      hbdd (hfb _) (hb₁ _) (hb₂ _))
    (fun i j => Integrable.of_finite)
  have T2 := integral_replicaPairAverage_eq_combination (Ω := Unit) (R := R)
    (Measure.dirac ()) (fun _ => μ.tilted fun a => Real.log (∫ b, Real.exp (E (a, b)) ∂ν)) f
    (fun _ a a' => (∫ b, H₁ (a, b) ∂ν.tilted fun b => E (a, b)) *
          ∫ b, H₂ (a', b) ∂ν.tilted fun b => E (a', b))
    (fun i j _ => integrable_of_measurable_bound (hmeas₂ i j) (M := Cf * (H * H)) fun τ =>
      hbdd (hfb _) (hbm₁ _) (hbm₂ _))
    (fun i j => Integrable.of_finite)
  simp only [integral_dirac] at T1 T2
  have hT : ∀ i j : Option (Option R), i ≠ j →
      ∫ τ : Option (Option R) → A × B, f (fun r => (τ (some (some r))).1) * (H₁ (τ i) * H₂ (τ j))
        ∂(Measure.pi fun _ => (μ.prod ν).tilted E) =
      ∫ τ : Option (Option R) → A, f (fun r => τ (some (some r))) *
        ((∫ b, H₁ (τ i, b) ∂ν.tilted fun b => E (τ i, b)) *
          ∫ b, H₂ (τ j, b) ∂ν.tilted fun b => E (τ j, b))
        ∂(Measure.pi fun _ => μ.tilted fun a => Real.log (∫ b, Real.exp (E (a, b)) ∂ν)) :=
    fun i j hij => integral_pi_tilted_prod_fiber_mul hE hC hij
      (Φ := fun a => f (fun r => a (some (some r))))
      (hf.comp (measurable_pi_iff.2 fun r => measurable_pi_apply (some (some r))))
      (CΦ := Cf) (fun a => hfb _) hH₁ hH₂ hb₁ hb₂
  rw [T1, T2]
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (Finset.sum_congr rfl fun p hp => hT _ _ ?_)
    (congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun r _ => hT _ _ ?_)))
    (congrArg₂ (· * ·) rfl (hT _ _ ?_))
  · intro h
    exact (ne_of_lt (Finset.mem_filter.1 hp).2)
      (Option.some_injective _ (Option.some_injective _ h))
  · simp
  · simp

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
    exact tilted_add_const_exponent ν _ _
  have h := replicaPairAverage_tilted_prod_fiber_mul (μ := μ) (ν := ν)
    (E := fun x => D x.1 + W x) ((hD.comp measurable_fst).add hW) (C := M₀ + C)
    (fun x => add_le_add (hDM _) (hC _)) hf hfb hH₁ hH₂ hb₁ hb₂
  simp only [hlog, hfib] at h
  exact h

end MeasureTheory
