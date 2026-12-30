/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentEnergyTerms
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionExpansion
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.LindebergReplacement
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticTaylor
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiMixture

/-!
# Universality of the free energy for smooth functions of linear forms

Let the energy of a configuration `s` be `h s + ∑ p, u (∑ i, w s i * x p i)`, where the entries
`x p i` are independent and `u` has three bounded derivatives. If the weights `w s i` are small, the
mean of `log ∑ s, exp` depends on the law of the entries only through its first two moments, up to
a small error. The proof is the Lindeberg replacement method. The second-order expansion in one
entry is the expansion of a log-partition function whose energy is a smooth function of a real
parameter.

The case of energies that are linear in the entries is in `LogPartitionUniversality.lean`.

## Main results

* `ProbabilityTheory.exists_forall_abs_log_integral_exp_sub_quadratic_le`: the expansion of
  `y ↦ log ∫ exp (g y a) dη` up to the second order.
* `ProbabilityTheory.abs_integral_log_integral_exp_sub_le_of_hasDerivAt`: the comparison of two
  families of laws of the entries, for any energy on a finite measure space that has three bounded
  derivatives in every entry.
* `ProbabilityTheory.abs_integral_log_integral_exp_comp_linear_sub_le`: the case of smooth functions
  of linear forms, for any space of configurations.
* `ProbabilityTheory.abs_integral_log_sum_exp_comp_linear_sub_le`: the same for finitely many
  configurations.

## References

* [S. Chatterjee, *A generalization of the Lindeberg principle*, Ann. Probab. 34, 2006].
* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 8.3.
-/

@[expose] public section

open MeasureTheory Filter Topology Function Finset

namespace ProbabilityTheory

section Expansion

variable {α : Type*} [MeasurableSpace α] {η : Measure α} [IsFiniteMeasure η] [NeZero η]

/-- **Second-order expansion of a log-partition function in a parameter.** Let the energy `g y a`
have three derivatives in `y`, bounded by `D₁`, `D₂` and `D₃`. Then `y ↦ log ∫ exp (g y a) dη` is a
quadratic polynomial up to an error of at most `(D₃ + 6 D₁ D₂ + 6 D₁ ^ 3) / 6 * |y| ^ 3`.

This is not a case of `MeasureTheory.exists_forall_abs_log_integral_exp_sub_quadratic_le_of_moment`:
the error bound there does not become small when the derivatives are small, and the replacement of
many entries needs this. -/
theorem exists_forall_abs_log_integral_exp_sub_quadratic_le {g g₁ g₂ g₃ : ℝ → α → ℝ}
    (hm : ∀ t, Measurable (g t)) (hg : ∀ a t, HasDerivAt (fun r => g r a) (g₁ t a) t)
    (hg₁ : ∀ a t, HasDerivAt (fun r => g₁ r a) (g₂ t a) t)
    (hg₂ : ∀ a t, HasDerivAt (fun r => g₂ r a) (g₃ t a) t) {A D₁ D₂ D₃ : ℝ}
    (hA : ∀ a, g 0 a ≤ A) (hD₁ : ∀ t a, |g₁ t a| ≤ D₁) (hD₂ : ∀ t a, |g₂ t a| ≤ D₂)
    (hD₃ : ∀ t a, |g₃ t a| ≤ D₃) :
    ∃ b c, ∀ y, |Real.log (∫ a, Real.exp (g y a) ∂η) -
      (Real.log (∫ a, Real.exp (g 0 a) ∂η) + y * b + y ^ 2 * c)| ≤
        (D₃ + 6 * (D₁ * D₂) + 6 * D₁ ^ 3) / 6 * |y| ^ 3 := by
  obtain ⟨a₀⟩ : Nonempty α := η.nonempty_of_neZero
  have h1 : 0 ≤ D₁ := (abs_nonneg _).trans (hD₁ 0 a₀)
  have h2 : 0 ≤ D₂ := (abs_nonneg _).trans (hD₂ 0 a₀)
  -- the energy is bounded above, locally uniformly in the parameter
  have hup (t : ℝ) (a : α) : g t a ≤ A + D₁ * |t| := by
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (hg a r).hasDerivWithinAt) (fun r _ => hD₁ r a) (Set.mem_univ 0) (Set.mem_univ t)
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
    linarith [le_abs_self (g t a - g 0 a), hA a]
  -- one constant that dominates the three derivatives
  obtain ⟨G, hG1, hGD⟩ : ∃ G, 1 ≤ G ∧ D₁ ≤ G ∧ D₂ ≤ G ∧ D₃ ≤ G :=
    ⟨max 1 (max D₁ (max D₂ D₃)), by simp⟩
  have hG2 : G ≤ G ^ 2 := le_self_pow₀ hG1 two_ne_zero
  have hG3 : G ≤ G ^ 3 := le_self_pow₀ hG1 three_ne_zero
  have hD (t : ℝ) := hasDerivAt_log_integral_exp_and_cumulants (η := η) hm hg hg₁ hg₂
    (G := fun _ => G) (fun t a => (hD₁ t a).trans hGD.1)
    (fun t a => ((hD₂ t a).trans hGD.2.1).trans hG2)
    (fun t a => ((hD₃ t a).trans hGD.2.2).trans hG3)
    (fun t => ⟨fun _ => (1 + G ^ 3) * Real.exp (A + D₁ * (|t| + 1)), integrable_const _,
      fun r hr a => by
        have h := abs_sub_abs_le_abs_sub r t
        rw [Metric.mem_ball, Real.dist_eq] at hr
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ((hup r a).trans ?_)) (by positivity)
        gcongr
        linarith⟩) t
  have hbd (t : ℝ) {F : α → ℝ} {C : ℝ} (hC : ∀ a, |F a| ≤ C) :
      |∫ a, F a ∂η.tilted (g t)| ≤ C := by
    have : IsProbabilityMeasure (η.tilted (g t)) := isProbabilityMeasure_tilted
      (.of_bound (hm t).exp.aestronglyMeasurable (Real.exp (A + D₁ * |t|)) (ae_of_all _ fun a => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 (hup t a)))
    simpa using norm_integral_le_of_norm_le_const (μ := η.tilted (g t)) (f := F) (C := C)
      (ae_of_all _ hC)
  have hr (z a b c y : ℝ) : z - (a + y * b + y ^ 2 * (c / 2)) =
      z - a - (y - 0) • b - ((y - 0) ^ 2 / 2) • c := by simp only [sub_zero, smul_eq_mul]; ring
  refine ⟨_, _, fun y => ((congrArg abs (hr _ _ _ _ y)).trans_le
    (norm_sub_sub_smul_sub_smul_le_of_norm_deriv_le (x₀ := 0) (x := y)
      (fun t _ => (hD t).1.hasDerivWithinAt) (fun t _ => (hD t).2.1.hasDerivWithinAt)
      (fun t _ => (hD t).2.2.hasDerivWithinAt) fun t _ => ?_)).trans_eq (by rw [sub_zero])⟩
  have p (n : ℕ) (a : α) : |g₁ t a ^ n| ≤ D₁ ^ n := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hD₁ t a) n
  have p3 (a : α) : |3 * (g₁ t a * g₂ t a)| ≤ 3 * (D₁ * D₂) := by
    rw [abs_mul, abs_mul, abs_of_pos (three_pos : (0 : ℝ) < 3)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hD₁ t a) (hD₂ t a) (abs_nonneg _) h1) three_pos.le
  have e1 := hbd t (hD₁ t)
  have e2 := hbd t fun a => (abs_add_le _ _).trans (add_le_add (hD₂ t a) (p 2 a))
  have e3 := hbd t fun a => (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (hD₃ t a) (p3 a))) (p 3 a))
  exact (abs_third_cumulant_le e1 e2 e3).trans_eq (by ring)

end Expansion

section Replacement

variable {α K : Type*} [MeasurableSpace α] {η : Measure α} [IsFiniteMeasure η] [NeZero η]
  [Fintype K] [DecidableEq K]

/-- **Universality of the free energy for an energy that is smooth in every entry.** Let the energy
`H x a` depend on independent real entries `x k`, with three bounded derivatives in every entry. If
the entries have the same first two moments under two families of laws, then the means of
`log ∫ exp (H x a) dη` differ by at most the sum over the entries of
`(D₃ k + 6 D₁ k D₂ k + 6 D₁ k ^ 3) / 6` times the sum of the third absolute moments. -/
theorem abs_integral_log_integral_exp_sub_le_of_hasDerivAt {μ ν : K → Measure ℝ}
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)]
    (hμ : ∀ k, Integrable (fun x => |x| ^ 3) (μ k)) (hν : ∀ k, Integrable (fun x => |x| ^ 3) (ν k))
    (h1 : ∀ k, ∫ x, x ∂μ k = ∫ x, x ∂ν k) (h2 : ∀ k, ∫ x, x ^ 2 ∂μ k = ∫ x, x ^ 2 ∂ν k)
    {H : (K → ℝ) → α → ℝ} {H₁ H₂ H₃ : K → (K → ℝ) → α → ℝ} (hm : ∀ x, Measurable (H x))
    (hH : ∀ k x a t, HasDerivAt (fun y => H (update x k y) a) (H₁ k (update x k t) a) t)
    (hH₁ : ∀ k x a t, HasDerivAt (fun y => H₁ k (update x k y) a) (H₂ k (update x k t) a) t)
    (hH₂ : ∀ k x a t, HasDerivAt (fun y => H₂ k (update x k y) a) (H₃ k (update x k t) a) t)
    {A : (K → ℝ) → ℝ} (hA : ∀ x a, H x a ≤ A x) {D₁ D₂ D₃ : K → ℝ}
    (hD₁ : ∀ k x a, |H₁ k x a| ≤ D₁ k) (hD₂ : ∀ k x a, |H₂ k x a| ≤ D₂ k)
    (hD₃ : ∀ k x a, |H₃ k x a| ≤ D₃ k)
    (hi : ∀ s : Finset K, Integrable (fun x => Real.log (∫ a, Real.exp (H x a) ∂η))
      (Measure.pi (s.piecewise μ ν))) :
    |(∫ x, Real.log (∫ a, Real.exp (H x a) ∂η) ∂Measure.pi μ) -
      ∫ x, Real.log (∫ a, Real.exp (H x a) ∂η) ∂Measure.pi ν| ≤
      ∑ k, (D₃ k + 6 * (D₁ k * D₂ k) + 6 * D₁ k ^ 3) / 6 *
        ((∫ x, |x| ^ 3 ∂μ k) + ∫ x, |x| ^ 3 ∂ν k) := by
  refine norm_integral_pi_sub_integral_pi_le_of_norm_sub_quadratic_le hμ hν
    (fun k => (integral_clm_eq_and_integral_clm_apply_self_eq (h1 k) (h2 k)).1)
    (fun k => (integral_clm_eq_and_integral_clm_apply_self_eq (h1 k) (h2 k)).2) hi fun k x => ?_
  obtain ⟨b, c, h⟩ := exists_forall_abs_log_integral_exp_sub_quadratic_le (η := η)
    (g := fun y => H (update x k y)) (g₁ := fun y => H₁ k (update x k y))
    (g₂ := fun y => H₂ k (update x k y)) (g₃ := fun y => H₃ k (update x k y)) (fun _ => hm _)
    (hH k x) (hH₁ k x) (hH₂ k x)
    (hA _) (fun _ => hD₁ k _) (fun _ => hD₂ k _) fun _ => hD₃ k _
  exact exists_clm_of_norm_sub_quadratic_le h

end Replacement

variable {T S P I : Type*} [MeasurableSpace T] [Fintype S] [Nonempty S] [Fintype P] [Fintype I]

/-- The free energy is integrable, because `u` has linear growth and the entries have a mean. -/
private theorem integrable_log_integral_exp_comp_linear {η : Measure T} [IsFiniteMeasure η]
    [NeZero η] {κ : P × I → Measure ℝ} [∀ k, IsProbabilityMeasure (κ k)]
    (hκ : ∀ k, Integrable (fun x => |x| ^ 3) (κ k)) {u u₁ : P → ℝ → ℝ}
    (hu : ∀ p t, HasDerivAt (u p) (u₁ p t) t) {D : ℝ} (hD : ∀ p t, |u₁ p t| ≤ D) {h : T → ℝ}
    (hh : Measurable h) {B : ℝ} (hB : ∀ s, |h s| ≤ B) {w : T → I → ℝ} (hwm : Measurable w)
    {δ : ℝ} (hw : ∀ s i, |w s i| ≤ δ) :
    Integrable (fun x : P × I → ℝ =>
      Real.log (∫ s, Real.exp (h s + ∑ p, u p (∑ i, w s i * x (p, i))) ∂η)) (Measure.pi κ) := by
  have hum (p : P) : Measurable (u p) :=
    (continuous_iff_continuousAt.2 fun t => (hu p t).continuousAt).measurable
  have hgrow (p : P) (t : ℝ) : |u p t| ≤ |u p 0| + D * |t| :=
    norm_le_norm_zero_add_of_norm_deriv_le (fun t => (hu p t).differentiableAt)
      (fun t => by rw [(hu p t).deriv]; exact hD p t) t
  have hE : Measurable fun z : (P × I → ℝ) × T =>
      h z.2 + ∑ p, u p (∑ i, w z.2 i * z.1 (p, i)) := by fun_prop
  have h1 (k : P × I) : Integrable (fun x : P × I → ℝ => |x k|) (Measure.pi κ) := by
    refine integrable_comp_eval (E := ℝ) (μ := κ) (f := fun x : ℝ => |x|) ?_
    simpa using integrable_norm_pow_of_le (f := fun x : ℝ => x) aestronglyMeasurable_id
      (by norm_num : 1 ≤ 3) (hκ k)
  refine Integrable.mono' (g := fun x => |Real.log (η.real Set.univ)| +
    (B + ∑ p, (|u p 0| + D * ∑ i, δ * |x (p, i)|)))
    ((integrable_const _).add ((integrable_const _).add
      (integrable_finsetSum _ fun p _ => (integrable_const _).add ((integrable_finsetSum _
        fun i _ => (h1 (p, i)).const_mul δ).const_mul D))))
    hE.exp.stronglyMeasurable.integral_prod_right'.measurable.log.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  refine sub_le_iff_le_add'.1 ((abs_sub_abs_le_abs_sub _ _).trans
    (abs_log_integral_exp_sub_log_measureReal_le (hE.comp measurable_prodMk_left).aemeasurable
      (ae_of_all _ fun s => ?_)))
  refine (abs_add_le _ _).trans (add_le_add (hB s) ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun p _ => (hgrow p _).trans ?_)))
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD p 0)
  gcongr
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hw s i) (abs_nonneg _)

omit [Fintype P] in
/-- The linear form of the vector `p` as a function of the entry `(p, i)`. -/
private theorem hasDerivAt_linear_update [DecidableEq P] [DecidableEq I] (w : I → ℝ) (k : P × I)
    (x : P × I → ℝ) (q : P) (t : ℝ) :
    HasDerivAt (fun y => ∑ j, w j * update x k y (q, j)) (if q = k.1 then w k.2 else 0) t := by
  have h (j : I) : HasDerivAt (fun y => w j * update x k y (q, j))
      (w j * if (q, j) = k then 1 else 0) t := by
    refine HasDerivAt.const_mul _ ?_
    by_cases hq : (q, j) = k
    · subst hq; simpa using hasDerivAt_id' t
    · simpa [update_of_ne hq, hq] using hasDerivAt_const t (x (q, j))
  refine (HasDerivAt.fun_sum fun j _ => h j).congr_deriv ?_
  obtain ⟨p, i⟩ := k
  by_cases hq : q = p <;> simp [hq, Prod.mk.injEq]

/-- **Universality of the free energy for a smooth function of linear forms,** for any finite
measure `η` on the configurations. Let the energy of `s` be `h s + ∑ p, u p (∑ i, w s i * x p i)`
with independent entries `x p i`, where `h` is bounded, `|w s i| ≤ δ` and the functions `u p` have
three derivatives with common bounds. If two laws of the entry `(p, i)` have the same first two
moments, for all `p` and `i`, then the mean free energies differ by at most `L δ ^ 3 / 6` times the
sum of all third absolute moments, where `L = D₃ + 6 D₁ D₂ + 6 D₁ ^ 3`. -/
theorem abs_integral_log_integral_exp_comp_linear_sub_le {η : Measure T} [IsFiniteMeasure η]
    [NeZero η] {μ ν : P × I → Measure ℝ} [∀ k, IsProbabilityMeasure (μ k)]
    [∀ k, IsProbabilityMeasure (ν k)] (hμ : ∀ k, Integrable (fun x => |x| ^ 3) (μ k))
    (hν : ∀ k, Integrable (fun x => |x| ^ 3) (ν k)) (h1 : ∀ k, ∫ x, x ∂μ k = ∫ x, x ∂ν k)
    (h2 : ∀ k, ∫ x, x ^ 2 ∂μ k = ∫ x, x ^ 2 ∂ν k) {u u₁ u₂ u₃ : P → ℝ → ℝ}
    (hu : ∀ p t, HasDerivAt (u p) (u₁ p t) t) (hu₁ : ∀ p t, HasDerivAt (u₁ p) (u₂ p t) t)
    (hu₂ : ∀ p t, HasDerivAt (u₂ p) (u₃ p t) t) {D₁ D₂ D₃ : ℝ}
    (hD₁ : ∀ p t, |u₁ p t| ≤ D₁) (hD₂ : ∀ p t, |u₂ p t| ≤ D₂) (hD₃ : ∀ p t, |u₃ p t| ≤ D₃)
    {h : T → ℝ} (hh : Measurable h) {B : ℝ} (hB : ∀ s, |h s| ≤ B) {w : T → I → ℝ}
    (hwm : Measurable w) {δ : ℝ} (hw : ∀ s i, |w s i| ≤ δ) :
    |(∫ x, Real.log (∫ s, Real.exp (h s + ∑ p, u p (∑ i, w s i * x (p, i))) ∂η) ∂Measure.pi μ) -
      ∫ x, Real.log (∫ s, Real.exp (h s + ∑ p, u p (∑ i, w s i * x (p, i))) ∂η) ∂Measure.pi ν| ≤
      ∑ k, (D₃ + 6 * (D₁ * D₂) + 6 * D₁ ^ 3) / 6 * δ ^ 3 *
        ((∫ x, |x| ^ 3 ∂μ k) + ∫ x, |x| ^ 3 ∂ν k) := by
  classical
  have hgrow (p : P) (t : ℝ) : |u p t| ≤ |u p 0| + D₁ * |t| :=
    norm_le_norm_zero_add_of_norm_deriv_le (fun t => (hu p t).differentiableAt)
      (fun t => by rw [(hu p t).deriv]; exact hD₁ p t) t
  have hum (p : P) : Measurable (u p) :=
    (continuous_iff_continuousAt.2 fun t => (hu p t).continuousAt).measurable
  have hpow (s : T) (i : I) (n : ℕ) {z D : ℝ} (hz : |z| ≤ D) : |w s i ^ n * z| ≤ δ ^ n * D := by
    have hδ : 0 ≤ δ := (abs_nonneg _).trans (hw s i)
    rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hw s i) n) hz (abs_nonneg _) (by positivity)
  -- the derivatives in the entry `(p, i)` involve only the term `p`
  have hder {v v' : ℝ → ℝ} (hv : ∀ t, HasDerivAt v (v' t) t) {n m : ℕ} (hn : n + 1 = m)
      (k : P × I) (x : P × I → ℝ) (s : T) (t : ℝ) :
      HasDerivAt (fun y => w s k.2 ^ n * v (∑ j, w s j * update x k y (k.1, j)))
        (w s k.2 ^ m * v' (∑ j, w s j * update x k t (k.1, j))) t :=
    (((hv _).comp t (hasDerivAt_linear_update (w s) k x k.1 t)).const_mul _).congr_deriv (by
      rw [ite_eq_left rfl, ← hn]; ring)
  refine (abs_integral_log_integral_exp_sub_le_of_hasDerivAt (η := η) hμ hν h1 h2
    (H := fun x s => h s + ∑ p, u p (∑ i, w s i * x (p, i)))
    (H₁ := fun k x s => w s k.2 ^ 1 * u₁ k.1 (∑ i, w s i * x (k.1, i)))
    (H₂ := fun k x s => w s k.2 ^ 2 * u₂ k.1 (∑ i, w s i * x (k.1, i)))
    (H₃ := fun k x s => w s k.2 ^ 3 * u₃ k.1 (∑ i, w s i * x (k.1, i)))
    (fun _ => by fun_prop) (fun k x s t => ?_)
    (fun k => hder (hu₁ k.1) one_add_one_eq_two k)
    (fun k => hder (hu₂ k.1) two_add_one_eq_three k)
    (A := fun x => B + ∑ p, (|u p 0| + D₁ * ∑ i, δ * |x (p, i)|)) (fun x s => ?_)
    (fun k x s => hpow s k.2 1 (hD₁ _ _)) (fun k x s => hpow s k.2 2 (hD₂ _ _))
    (fun k x s => hpow s k.2 3 (hD₃ _ _)) (fun s => ?_)).trans_eq ?_
  · refine ((HasDerivAt.fun_sum fun p _ =>
      (hu p _).comp t (hasDerivAt_linear_update (w s) k x p t)).const_add (h s)).congr_deriv ?_
    simp [mul_comm]
  · refine add_le_add ((le_abs_self _).trans (hB s)) (sum_le_sum fun p _ =>
      (le_abs_self _).trans ((hgrow p _).trans ?_))
    have hD0 : 0 ≤ D₁ := (abs_nonneg _).trans (hD₁ p 0)
    gcongr
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hw s i) (abs_nonneg _)
  · have := isProbabilityMeasure_piecewise (μ := μ) (ν := ν) s
    refine integrable_log_integral_exp_comp_linear (fun k => ?_) hu hD₁ hh hB hwm hw
    by_cases hk : k ∈ s
    · simpa only [piecewise_eq_of_mem _ _ _ hk] using hμ k
    · simpa only [piecewise_eq_of_notMem _ _ _ hk] using hν k
  · exact sum_congr rfl fun k _ => by ring

/-- **Universality of the free energy for a smooth function of linear forms.** Let the energy of
`s` be `h s + ∑ p, u p (∑ i, w s i * x p i)` with independent entries `x p i`, where `|w s i| ≤ δ`
and the functions `u p` have three derivatives with common bounds. If two laws of the entry `x p i`
have the same first two moments, for all `p` and `i`, then the mean free energies differ by at most
`L δ ^ 3 / 6` times the sum of all third absolute moments, where `L = D₃ + 6 D₁ D₂ + 6 D₁ ^ 3`. -/
theorem abs_integral_log_sum_exp_comp_linear_sub_le {μ ν : P → I → Measure ℝ}
    [∀ p i, IsProbabilityMeasure (μ p i)] [∀ p i, IsProbabilityMeasure (ν p i)]
    (hμ : ∀ p i, Integrable (fun x => |x| ^ 3) (μ p i))
    (hν : ∀ p i, Integrable (fun x => |x| ^ 3) (ν p i))
    (h1 : ∀ p i, ∫ x, x ∂μ p i = ∫ x, x ∂ν p i)
    (h2 : ∀ p i, ∫ x, x ^ 2 ∂μ p i = ∫ x, x ^ 2 ∂ν p i) {u u₁ u₂ u₃ : P → ℝ → ℝ}
    (hu : ∀ p t, HasDerivAt (u p) (u₁ p t) t) (hu₁ : ∀ p t, HasDerivAt (u₁ p) (u₂ p t) t)
    (hu₂ : ∀ p t, HasDerivAt (u₂ p) (u₃ p t) t) {D₁ D₂ D₃ : ℝ} (hD₁ : ∀ p t, |u₁ p t| ≤ D₁)
    (hD₂ : ∀ p t, |u₂ p t| ≤ D₂) (hD₃ : ∀ p t, |u₃ p t| ≤ D₃) (h : S → ℝ)
    {w : S → I → ℝ} {δ : ℝ} (hw : ∀ s i, |w s i| ≤ δ) :
    |(∫ x, Real.log (∑ s, Real.exp (h s + ∑ p, u p (∑ i, w s i * x p i)))
        ∂(Measure.pi fun p => Measure.pi (μ p))) -
      ∫ x, Real.log (∑ s, Real.exp (h s + ∑ p, u p (∑ i, w s i * x p i)))
        ∂(Measure.pi fun p => Measure.pi (ν p))| ≤
      ∑ p, ∑ i, (D₃ + 6 * (D₁ * D₂) + 6 * D₁ ^ 3) / 6 * δ ^ 3 *
        ((∫ x, |x| ^ 3 ∂μ p i) + ∫ x, |x| ^ 3 ∂ν p i) := by
  let _ : MeasurableSpace S := ⊤
  have hcurry (κ : P → I → Measure ℝ) [∀ p i, IsProbabilityMeasure (κ p i)] :
      ∫ x, Real.log (∑ s, Real.exp (h s + ∑ p, u p (∑ i, w s i * x p i)))
        ∂(Measure.pi fun p => Measure.pi (κ p)) =
      ∫ x, Real.log (∑ s, Real.exp (h s + ∑ p, u p (∑ i, w s i * x (p, i))))
        ∂(Measure.pi fun k : P × I => κ k.1 k.2) :=
    (measurePreserving_curry_symm (ι := P) (κ := I) κ).integral_comp'
      (g := fun x => Real.log (∑ s, Real.exp (h s + ∑ p, u p (∑ i, w s i * x (p, i)))))
  have hL := abs_integral_log_integral_exp_comp_linear_sub_le (η := (Measure.count : Measure S))
    (μ := fun k : P × I => μ k.1 k.2) (ν := fun k => ν k.1 k.2) (fun k => hμ k.1 k.2)
    (fun k => hν k.1 k.2) (fun k => h1 k.1 k.2) (fun k => h2 k.1 k.2) hu hu₁ hu₂ hD₁ hD₂ hD₃
    (h := h) measurable_from_top (B := ∑ s, |h s|)
    (fun s => single_le_sum (f := fun s => |h s|) (fun _ _ => abs_nonneg _) (mem_univ s))
    (w := w) measurable_from_top hw
  simp only [integral_count, Fintype.sum_prod_type] at hL
  rw [hcurry μ, hcurry ν]
  exact hL

end ProbabilityTheory
